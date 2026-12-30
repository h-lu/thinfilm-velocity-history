# Lean formalization

This project formalizes sixteen selected mathematical statements in
[Velocity history and finite edge data in the critical thin-film equation](https://github.com/h-lu/thinfilm-velocity-history/blob/857066c7cc808b3f66143d5f77afb41cb434b103/edge-memory.pdf).
The principal result constructs two smooth speed histories with a common
initial Airy wave, equal displacement, identical finite samples, and opposite
prescribed intercepts at a fresh time; their terminal film profiles remain
separated. The supporting statements cover wave normalization, well-posedness,
trace and response, finite-sampling interpolation and continuous observations.

The original audited Challenge and all Solution source files are preserved
unchanged. Each CI group retains the original full definition context and its
one exact frozen theorem; other unrelated theorem obligations are omitted.
Each Solution entry is the actual owner module together with its transitive
imports, not an artificial result or modified statement. See the
[statement map](STATEMENT-MAP.tsv) and [group configurations](comparators/).
The complete original Challenge (sixteen intentionally unproved obligations)
is also available at Challenge.lean; the Solution has no such placeholders.

**Verification status:** the sixteen Solution targets all compiled locally,
matched the frozen statement types, and passed the permitted-axiom audit
(propext, Classical.choice, Quot.sound). The clean module build and
per-module import-based LeanChecker records passed locally. The statement
semantics were independently reviewed. Complete independent protected
verification is pending; these local records do not establish official CI,
Palomar registry acceptance, or an independent external theorem review.

The [official CI workflow](../.github/workflows/lean.yml) uses a pinned
PalomarSubmission workflow and the standard hosted-runner profile, with
sixteen distinct groups. Each group independently compiles and verifies the
exact target's dependency closure with its own time and memory budget.
The lean-toolchain and manifest pin Lean 4.36.0 and Mathlib.

For ordinary local elaboration, with the original locked dependency versions
installed, use lake build Solution from this directory. The frozen paper
and its reproduction materials are unchanged by this formalization update.
Checksums in [SHA256SUMS](SHA256SUMS) cover redistributed formalization files.

See [licensing scope](../LICENSE-SCOPE.md), [attribution notices](NOTICE) and
the original upstream notices. The formalization was developed with extensive
AI assistance.
