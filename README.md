# Velocity history in the critical thin-film equation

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
All sixteen selected statements have closed local Lean proofs and exact
statement/type and permitted-axiom checks. Official independent CI is pending;
no official acceptance or Palomar registry inclusion is claimed.
