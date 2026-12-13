#!/usr/bin/env python3
"""Check audit disposition, local imports, and optional compiled coverage.

Run this script before `lake build`, then again with `--require-built` after
the build succeeds. Requires Python 3.11 or newer; no third-party packages.
"""

from __future__ import annotations

import argparse
import csv
from pathlib import Path
import re
import sys
import tomllib


ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "audit" / "ModuleDisposition.csv"
DISPOSITIONS = {"retain", "retain_cleaned", "retire", "new_verified"}


def mask_comments_and_strings(source: str) -> str:
    """Preserve line numbers while hiding Lean comments and string literals."""
    result = list(source)
    depth = 0
    in_string = False
    i = 0
    while i < len(source):
        if depth:
            if source.startswith("/-", i):
                depth += 1
                result[i : i + 2] = "  "
                i += 2
            elif source.startswith("-/", i):
                depth -= 1
                result[i : i + 2] = "  "
                i += 2
            else:
                if source[i] != "\n":
                    result[i] = " "
                i += 1
        elif in_string:
            if source[i] == "\\" and i + 1 < len(source):
                result[i : i + 2] = "  "
                i += 2
            else:
                in_string = source[i] != '"'
                if source[i] != "\n":
                    result[i] = " "
                i += 1
        elif source.startswith("/-", i):
            depth = 1
            result[i : i + 2] = "  "
            i += 2
        elif source.startswith("--", i):
            end = source.find("\n", i)
            end = len(source) if end == -1 else end
            result[i:end] = " " * (end - i)
            i = end
        elif source[i] == '"':
            in_string = True
            result[i] = " "
            i += 1
        else:
            i += 1
    return "".join(result)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--require-built",
        action="store_true",
        help="also require a compiled .olean for the root and every active module",
    )
    args = parser.parse_args()
    errors: list[str] = []

    try:
        with MANIFEST.open(newline="", encoding="utf-8") as handle:
            reader = csv.DictReader(handle)
            required = {"module", "verdict", "recommended_action", "disposition", "reason"}
            if not required.issubset(reader.fieldnames or []):
                raise ValueError("manifest is missing required columns")
            records = list(reader)
        config = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    except (OSError, ValueError) as error:
        print(f"Retained corpus check failed: {error}", file=sys.stderr)
        return 1

    dispositions: dict[str, str] = {}
    for record in records:
        name = record["module"]
        disposition = record["disposition"]
        if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*", name):
            errors.append(f"invalid module name in manifest: {name!r}")
        if name in dispositions:
            errors.append(f"duplicate module in manifest: {name}")
        if disposition not in DISPOSITIONS:
            errors.append(f"unknown disposition for {name}: {disposition!r}")
        dispositions[name] = disposition

    expected = {
        Path("KTLean") / Path(*name.split(".")).with_suffix(".lean")
        for name, disposition in dispositions.items()
        if disposition != "retire"
    }
    active = {path.relative_to(ROOT) for path in (ROOT / "KTLean").rglob("*.lean")}
    for path in sorted(expected - active):
        errors.append(f"retained source is missing: {path}")
    for path in sorted(active - expected):
        errors.append(f"active source lacks a retained disposition: {path}")

    libraries = [lib for lib in config.get("lean_lib", []) if lib.get("name") == "KTLean"]
    if "KTLean" not in config.get("defaultTargets", []):
        errors.append("lakefile.toml must include KTLean in defaultTargets")
    if len(libraries) != 1 or libraries[0].get("globs") != ["KTLean.*"]:
        errors.append('the KTLean library must use globs = ["KTLean.*"]')

    sources = sorted(active | {Path("KTLean.lean")})
    module_names = {".".join(path.with_suffix("").parts) for path in sources}
    import_pattern = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(.+)$")
    local_import_count = 0
    for path in sources:
        try:
            source = mask_comments_and_strings((ROOT / path).read_text(encoding="utf-8"))
        except OSError as error:
            errors.append(str(error))
            continue
        for line_number, line in enumerate(source.splitlines(), 1):
            match = import_pattern.match(line)
            if not match:
                continue
            for imported in match[1].split():
                if imported == "KTLean" or imported.startswith("KTLean."):
                    local_import_count += 1
                    if imported not in module_names:
                        errors.append(f"{path}:{line_number}: missing local import {imported}")

    if args.require_built:
        for path in sources:
            artifact = ROOT / ".lake" / "build" / "lib" / "lean" / path.with_suffix(".olean")
            if not artifact.is_file():
                errors.append(f"compiled module is missing: {artifact.relative_to(ROOT)}")

    if errors:
        for error in errors:
            print(f"ERROR: {error}", file=sys.stderr)
        return 1

    retired = sum(disposition == "retire" for disposition in dispositions.values())
    print(f"Audit inventory: {len(active)} retained modules; {retired} retired modules absent.")
    print(f"Local import closure: {local_import_count} imports checked.")
    print(f"Default build selects all {len(sources)} modules, including the KTLean root.")
    if args.require_built:
        print(f"Compiled coverage: all {len(sources)} expected .olean files are present.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
