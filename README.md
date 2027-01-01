# Velocity history in the critical thin-film equation

[![Lean formal verification](https://github.com/h-lu/thinfilm-velocity-history/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/thinfilm-velocity-history/actions/runs/52650342784)

**Formalization scope:** Theorem 1.1, Corollary 6.2 and 14 related results listed in the theorem correspondence table below: 16/16 selected targets passed official verification. [official run](https://github.com/h-lu/thinfilm-velocity-history/actions/runs/52650342784).

**Haibo Lu · Shanghai Institute of Technology**

[Read the paper (PDF)](edge-memory.pdf) · [Download the LaTeX and reproduction package](edge-memory-source.zip)

## The question

Suppose a liquid film has receded a known distance and its contact line is
now moving at a fixed speed. Can finitely many readings taken at its edge
reveal the effect of the earlier motion?

## Main theorem

The paper studies a no-slip thin-film equation with cubic mobility on a
finite interval moving with its dry edge. Starting from the same traveling
wave, it constructs two arbitrarily close, smooth speed histories that give
the **same displacement and the same values at any prescribed finite set of
edge readings**. The two films nevertheless have different height profiles
at the end of the speed perturbation. At any additional time chosen in the
observation window, their edge readings have opposite, nonzero signs.

The leading near-edge behavior is already fixed by the current speed.
The result concerns the first correction: its dependence on past speed
varies with the time at which it is measured. That is why agreeing at a
finite list of times does not force agreement at the next one.

## Lean formalization



[Lean source, theorem correspondence, provenance and verification instructions](formalization/README.md).
The formalization covers these sixteen selected results (Lean 4.36.0), including the paper's principal theorem and continuous-observation corollary:

| Lean declaration | Paper result |
| --- | --- |
| `ThinFilm.reference_wave` | §2.1, (1.3), (2.1), scale shift |
| `ThinFilm.graph_bound` | Lemma 2.1, (2.11) |
| `ThinFilm.form_domain` | §2.2, (2.4), (2.6)–(2.9) |
| `ThinFilm.maximal_regularity` | Lemma 3.2 |
| `ThinFilm.prescribed_speed` | Proposition 3.3, (3.6)–(3.7) |
| `ThinFilm.edge_intercept` | Proposition 4.1, (4.1) |
| `ThinFilm.coordinate_fidelity` | Representation of (2.4), (3.2), Proposition 4.1 |
| `ThinFilm.linear_trace` | Lemma 4.2, (4.6)–(4.7) |
| `ThinFilm.singular_input` | Lemma 5.1, (5.3), also (2.10) |
| `ThinFilm.history_response` | Proposition 5.2, (5.4)–(5.6) |
| `ThinFilm.logarithmic_singularity` | Lemma 5.3 |
| `ThinFilm.independent_translates` | §1, proof of Proposition 6.1 |
| `ThinFilm.local_inverse` | Proposition 6.1, (6.1) |
| `ThinFilm.finite_sampling` | Theorem 1.1, (1.5)–(1.7) |
| `ThinFilm.terminal_redistribution` | Discussion after Theorem 1.1 |
| `ThinFilm.continuous_observations` | Corollary 6.2 |

The workflow badge reflects the official independent verification run on the main branch; GitHub Actions provides its detailed logs.
