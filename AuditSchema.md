# KTLean audit records

The audit records separate three questions: which sources are maintained,
which formal propositions compile, and what those propositions establish
about the intended model.

## Module inventory

`audit/ModuleDisposition.csv` records one row per audited module, the six
later octonion/Euler modules, and the consolidated packet example. Its fields
are `module`, `verdict`, `recommended_action`, `disposition`, and `reason`.
The spreadsheet's original records are preserved in `audit/SourceAudit.json`
with its SHA-256 digest and the source commit.

`retire` means the source is absent from the maintained build. `retain`
means it remains; `retain_cleaned` means it remains with the cleanup described
in the pruning report. `new_verified` identifies the six verified additions
after the spreadsheet audit. Every retained source has exactly one inventory
row. `scripts/check_retained_corpus.py` enforces this correspondence and local
import closure.

## Definition provenance

`DefinitionLedger.csv` is a selected, nonexhaustive ledger. Each row records
the Lean declaration, module, input or construction status, what is supplied,
and the resulting scope. A formula being defined does not show that the
theory uniquely selects that formula. Source interpretation is recorded as
unproved when no correspondence theorem is available.

## Theorem verification

`KTLean/AxiomAudit.lean` is the executable list of selected theorem dependency
queries. `AxiomAuditOutput.txt` is the captured Lean output.
`VerificationManifest.csv` indexes those results, their source module, the
toolchain, and the verification date. This is a sample of theorem dependencies;
the default build separately checks every retained source module.

The records must report `native_decide` dependencies when present. Standard
logical axioms, supplied theorem hypotheses, and empirical or physical
interpretations are different kinds of evidence and must not be conflated.
`CriticalTheoremAudit.md` describes the scope of the selected results.

## Changes to the corpus

Any source addition or retirement must update the module inventory. Changes
to audited declarations must regenerate their dependency output and manifest.
Retired files are recoverable from the base commit recorded in the pruning
report; they are not kept on the active Lean import path.
