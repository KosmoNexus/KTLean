-- The package root stays minimal; import individual components as needed.
-- `globs = ["KTLean.*"]` in lakefile.toml makes `lake build` compile this root
-- and every retained source file, including modules not imported here.
import KTLean.Basic
