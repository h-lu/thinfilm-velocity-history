module

public import Mathlib

/-!
# Velocity history and finite edge data in the critical thin-film equation

Haibo Lu, frozen paper 857066c7cc808b3f66143d5f77afb41cb434b103.
Independent Challenge. Each theorem below is an open proof obligation.
Time is the first argument of a field. All endpoint derivatives are taken
within the indicated interval. The common wave is defined before any data
are quantified. See the final section for Theorem 1.1 and Corollary 6.2.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm

/-! ## The fixed wave (1.3) and §2.1 -/

/-- Term of the Airy series with initial monomial xʲ, j = 0 or 1. -/
def airyTerm (j : ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  x ^ (3 * n + j) / ∏ k ∈ Finset.range n,
    ((3 * (k : ℝ) + j + 3) * (3 * (k : ℝ) + j + 2))

/-- Real Ai with the value and slope at zero in DLMF 9.2.3–4. -/
def Ai (x : ℝ) : ℝ :=
  (∑' n, airyTerm 0 x n) / (3 ^ (2 / 3 : ℝ) * Real.Gamma (2 / 3)) -
  (∑' n, airyTerm 1 x n) / (3 ^ (1 / 3 : ℝ) * Real.Gamma (1 / 3))

/-- Real Bi with the value and slope at zero in DLMF 9.2.5–6. -/
def Bi (x : ℝ) : ℝ :=
  (∑' n, airyTerm 0 x n) / (3 ^ (1 / 6 : ℝ) * Real.Gamma (2 / 3)) +
  (∑' n, airyTerm 1 x n) * 3 ^ (1 / 6 : ℝ) / Real.Gamma (1 / 3)

/-- Spatial parameter z(ξ), used only for ξ ≥ 1. -/
def airyZ (ξ : ℝ) : ℝ := Real.pi * Ai ξ / Bi ξ

/-- Length of the translating interval. -/
def R : ℝ := airyZ 1

/-- The unit-speed wave, extended by zero off (0,R]. Only the left trace is used at R. -/
def H (z : ℝ) : ℝ :=
  if z ∈ Ioc 0 R then 2 ^ (-1 / 3 : ℝ) / Bi (Function.invFunOn airyZ (Ici 1) z) ^ 2
  else 0

/-- Edge factor (3 log(1/z))^(1/3), used for small positive z. -/
def K (z : ℝ) : ℝ := (3 * Real.log (1 / z)) ^ (1 / 3 : ℝ)

/-- Spatial derivative on the closed film interval, of the order supplied. -/
def dz {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (j : ℕ) (f : ℝ → F) :=
  iteratedDerivWithin j f (Icc 0 R)

/-- Pointwise wave data, including existence of the inverse used in H. -/
def Reference : Prop :=
  0 < R ∧ BijOn airyZ (Ici 1) (Ioc 0 R) ∧ H 0 = 0 ∧ ContinuousOn H (Icc 0 R) ∧
  (∀ ξ ∈ Ici (1 : ℝ), 0 < Bi ξ ∧ H (airyZ ξ) = 2 ^ (-1 / 3 : ℝ) / Bi ξ ^ 2) ∧
  ContDiffOn ℝ ∞ H (Ioc 0 R) ∧
  ∀ z ∈ Ioc 0 R, 0 < H z ∧ 0 < dz 1 H z ∧ H z ^ 2 * dz 3 H z = 1

/-- §2.1. Airy normalization, the wave, all four equivalents (2.1) and the scale shift. -/
theorem reference_wave :
    (∀ x, Summable (airyTerm 0 x) ∧ Summable (airyTerm 1 x)) ∧
    (∀ f ∈ ({Ai, Bi} : Set (ℝ → ℝ)), ContDiff ℝ ∞ f ∧
      ∀ x, iteratedDeriv 2 f x = x * f x) ∧
    (∀ x, Ai x * deriv Bi x - deriv Ai x * Bi x = 1 / Real.pi) ∧ Reference ∧
    Tendsto (fun z => H z / (z * K z)) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun z => dz 1 H z / K z) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun z => -dz 2 H z * z * K z ^ 2) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun z => (H z - z * dz 1 H z) * K z ^ 2 / z) (𝓝[>] 0) (𝓝 1) ∧
    ∀ β : ℝ, Tendsto (fun z =>
      ((Real.exp β * H (Real.exp (-β) * z)) ^ 3 - H z ^ 3) / (3 * z ^ 3))
      (𝓝[>] 0) (𝓝 β) := by
  sorry

/-! ## Sobolev representatives, (2.4) and (2.8) -/

/-- Lebesgue measure on the open interval. -/
def dx (a b : ℝ) : Measure ℝ := volume.restrict (Ioo a b)

/-- L² class with a total fallback. Membership is separately required on admissible data. -/
def squareClass {F : Type} [NormedAddCommGroup F] (μ : Measure ℝ) (f : ℝ → F) :
    Lp F 2 μ := by
  classical
  exact if h : MemLp f 2 μ then h.toLp f else 0

/-- One-dimensional Hⁿ in its continuous representative for n ≥ 1. Lower
derivatives are absolutely continuous, with the highest derivative taken a.e. -/
def Sobolev {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) (a b : ℝ) (f : ℝ → F) : Prop :=
  (∀ j < n, AbsolutelyContinuousOnInterval (iteratedDerivWithin j f (Icc a b)) a b) ∧
  (∀ j < n, j + 1 < n → ∀ z ∈ Icc a b,
    HasDerivWithinAt (iteratedDerivWithin j f (Icc a b))
      (iteratedDerivWithin (j+1) f (Icc a b) z) (Icc a b) z) ∧
  (∀ j < n, ∀ᵐ z ∂dx a b, HasDerivAt (iteratedDerivWithin j f (Icc a b))
      (iteratedDerivWithin (j+1) f (Icc a b) z) z) ∧
  ∀ j ≤ n, MemLp (iteratedDerivWithin j f (Icc a b)) 2 (dx a b)

/-- The Hⁿ norm topology via the tuple of L² derivative classes through order n. -/
def sobolevJet (n : ℕ) (a b : ℝ) (f : ℝ → ℝ) : Fin (n+1) → Lp ℝ 2 (dx a b) :=
  fun j => squareClass (dx a b) (iteratedDerivWithin j.val f (Icc a b))

/-- Singular pivot measure H⁻³ dz. -/
def weight : Measure ℝ := (dx 0 R).withDensity fun z => ENNReal.ofReal (H z ^ 3)⁻¹

/-- Complex weighted L² space X. -/
abbrev X := ↥(Lp ℂ 2 weight)

/-- A complex-valued profile or time function, according to its argument. -/
abbrev Profile := ℝ → ℂ

/-- A time-dependent complex spatial representative. -/
abbrev Field := ℝ → Profile

/-- Passage to X, always paired with weighted square integrability. -/
def inX (f : Profile) : X := squareClass weight f

/-- Form domain V of (2.4), with its three homogeneous boundary values. -/
def InV (y : Profile) : Prop :=
  Sobolev 2 0 R y ∧ y 0 = 0 ∧ dz 1 y 0 = 0 ∧ y R = 0

/-- Second derivative coordinates for V, with the norm in (2.4). -/
def second (y : Profile) := squareClass (dx 0 R) (dz 2 y)

/-- The differential expression of B, defined almost everywhere in the interior. -/
def Bexpr (y : Profile) (z : ℝ) : ℂ :=
  (H z : ℂ) ^ 3 * dz 4 y z + 2 * dz 1 y z

/-- Graph domain (2.8). Local H⁴ up to R implements the distributional sum as in (2.9). -/
def InD (y : Profile) : Prop :=
  InV y ∧ (∀ a ∈ Ioo 0 R, Sobolev 4 a R y) ∧ dz 2 y R = 0 ∧ MemLp (Bexpr y) 2 weight

/-- B on a graph-domain representative. -/
def B (y : Profile) : X := inX (Bexpr y)

/-- Lemma 2.1, with one bound independent of the point and graph-domain element. -/
theorem graph_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ y, InD y → ∀ z ∈ Ioc 0 R, ‖dz 1 y z‖ / z ≤ C * ‖B y‖ := by
  sorry

/-- The form (2.6), linear in y. -/
def form (y v : Profile) : ℂ :=
  (∫ z in Ioo 0 R, dz 2 y z * conj (dz 2 v z)) +
  2 * ∫ z in Ioo 0 R, dz 1 y z * conj (v z) / (H z : ℂ) ^ 3

/-- §2.2. Pivot embedding, coercivity, graph identification and invertibility.
Lean conjugates the first argument of the inner product, so the test is first. -/
theorem form_domain :
    (∃ C : ℝ, 0 < C ∧ ∀ y, InV y → MemLp y 2 weight ∧ ‖inX y‖ ≤ C * ‖second y‖) ∧
    Dense (inX '' {y | InV y}) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ y v, InV y → InV v → ‖form y v‖ ≤ C * ‖second y‖ * ‖second v‖) ∧
    (∀ y v, InV y → InV v →
      IntegrableOn (fun z => dz 2 y z * conj (dz 2 v z)) (Ioo 0 R) ∧
      IntegrableOn (fun z => dz 1 y z * conj (v z) / (H z : ℂ) ^ 3) (Ioo 0 R)) ∧
    (∀ y, InV y →
      IntegrableOn (fun z => dz 1 H z * ‖y z‖ ^ 2 / H z ^ 4) (Ioo 0 R) ∧
      (form y y).re = ‖second y‖ ^ 2 +
        3 * (∫ z in Ioo 0 R, dz 1 H z * ‖y z‖ ^ 2 / H z ^ 4) ∧
      ‖second y‖ ^ 2 ≤ (form y y).re) ∧
    (∀ y f, (InV y ∧ ∀ v, InV v → form y v = inner ℂ (inX v) f) ↔
      InD y ∧ B y = f) ∧
    ∀ f : X, ∃ y, InD y ∧ B y = f ∧ ∀ v, InD v → B v = f → EqOn v y (Icc 0 R) := by
  sorry

/-! ## Time intervals and Hölder norms -/

/-- I = (a,b) is the driving interval. T ends the perturbation stage and τ ends observation. -/
structure Window where
  T : ℝ
  a : ℝ
  b : ℝ
  τ : ℝ

/-- A nonempty open interval compactly contained in (0,T), with T < τ. -/
def Window.Valid (w : Window) : Prop :=
  0 < w.T ∧ 0 < w.a ∧ w.a < w.b ∧ w.b < w.T ∧ w.T < w.τ

/-- The full closed time interval. -/
def Window.times (w : Window) := Icc 0 w.τ

/-- The closed trace interval. Samples use the half-open delay range instead. -/
def Window.observe (w : Window) := Icc w.T w.τ

/-- Auxiliary choices for the local theory, quantified independently of controls. -/
structure Setting where
  w : Window
  α : ℝ
  χ : ℝ → ℝ

/-- §3.1 allows any 0 < α < 1 and a smooth real cutoff with the two constant germs. -/
def Setting.Valid (p : Setting) : Prop :=
  p.w.Valid ∧ p.α ∈ Ioo 0 1 ∧ ContDiffOn ℝ ∞ p.χ (Icc 0 R) ∧
  (∀ᶠ z in 𝓝[Icc 0 R] 0, p.χ z = 1) ∧ (∀ᶠ z in 𝓝[Icc 0 R] R, p.χ z = 0)

/-- Indices for derivatives through order n and pairs of times. -/
abbrev Index (n : ℕ) := Fin (n + 1) × ℝ × ℝ

/-- Bounded arrays with sup norm, two slots for values and Hölder quotients. -/
abbrev Jet (n : ℕ) (F : Type) [NormedAddCommGroup F] :=
  ↥(lp (fun _ : Index n => F × F) ⊤)

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Entries outside J and difference quotients on the diagonal are zero. -/
def jetData (n : ℕ) (α : ℝ) (J : Set ℝ) (f : ℝ → F) (i : Index n) : F × F := by
  classical
  let s := i.2.1
  let t := i.2.2
  let top := iteratedDerivWithin n f J
  exact (if s ∈ J then iteratedDerivWithin i.1.val f J s else 0,
    if s ∈ J ∧ t ∈ J ∧ s ≠ t then (|s - t| ^ α)⁻¹ • (top s - top t) else 0)

/-- C^(n+α) in the ordinary (big) Hölder space on a closed interval J. -/
def HolderPath (n : ℕ) (α : ℝ) (J : Set ℝ) (f : ℝ → F) : Prop :=
  ContDiffOn ℝ n f J ∧ Memℓp (jetData n α J f) ⊤

/-- The isometric coordinate map for the maximum of the derivative and Hölder bounds.
Only its restriction to HolderPath is used. -/
def jet (n : ℕ) (α : ℝ) (J : Set ℝ) (f : ℝ → F) : Jet n F := by
  classical
  exact if h : Memℓp (jetData n α J f) ⊤ then ⟨jetData n α J f, h⟩ else 0

end

/-- The complex input space (3.2) as zero-extended representatives. -/
def Input (p : Setting) (u : Profile) : Prop :=
  HolderPath 2 p.α p.w.times u ∧ tsupport u ⊆ Icc p.w.a p.w.b

/-- U in normed coordinates. The set being spanned is already a linear subspace. -/
def U (p : Setting) : Submodule ℂ (Jet 2 ℂ) :=
  Submodule.span ℂ (jet 2 p.α p.w.times '' {u | Input p u})

/-- The input in U. The fallback is excluded whenever used as the coordinates of an input. -/
def control (p : Setting) (u : Profile) : U p := by
  classical
  exact if h : Input p u then
    ⟨jet 2 p.α p.w.times u, Submodule.subset_span ⟨u, h, rfl⟩⟩ else 0

/-- Time path of the remainder in the weighted pivot. -/
def pivot (W : Field) (t : ℝ) : X := inX (W t)

/-- Closed graph coordinates, retaining both W and BW. -/
def graph (W : Field) (t : ℝ) : X × X := (pivot W t, B (W t))

/-- The intersection E of Definition 3.1, before any initial conditions. -/
def InE (p : Setting) (W : Field) : Prop :=
  (∀ t ∈ p.w.times, InD (W t) ∧ MemLp (W t) 2 weight) ∧
  HolderPath 1 p.α p.w.times (graph W) ∧ HolderPath 2 p.α p.w.times (pivot W)

/-- Normed coordinates of the two factors of E. -/
abbrev EJets := Jet 1 (X × X) × Jet 2 X

/-- The two full Hölder jets of W. -/
def eJet (p : Setting) (W : Field) : EJets :=
  (jet 1 p.α p.w.times (graph W), jet 2 p.α p.w.times (pivot W))

/-- Sum norm used for neighborhoods and bounds in E. -/
def eNorm (p : Setting) (W : Field) := ‖(eJet p W).1‖ + ‖(eJet p W).2‖

/-- Compatibility subspace E₀. The first two zero conditions are graph equalities. -/
def InE₀ (p : Setting) (W : Field) : Prop :=
  InE p W ∧ graph W 0 = 0 ∧ derivWithin (graph W) p.w.times 0 = 0 ∧
  iteratedDerivWithin 2 (pivot W) p.w.times 0 = 0

/-- G₀ consists of C^(1+α) forcings in X with zero value and derivative initially. -/
def InG₀ (p : Setting) (f : ℝ → X) : Prop :=
  HolderPath 1 p.α p.w.times f ∧ f 0 = 0 ∧ derivWithin f p.w.times 0 = 0

/-- The linear time operator ∂ₜ+B on the actual weighted paths. -/
def parabolic (p : Setting) (W : Field) (t : ℝ) : X :=
  derivWithin (pivot W) p.w.times t + B (W t)

/-- Lemma 3.2. Bounded isomorphism, written as forward and inverse bounds,
linearity, and unique solvability on the closed interval. -/
theorem maximal_regularity (p : Setting) (hp : p.Valid) :
    ∃ C : ℝ, 0 < C ∧
    (∀ W, InE₀ p W → InG₀ p (parabolic p W) ∧
      ‖jet 1 p.α p.w.times (parabolic p W)‖ ≤ C * eNorm p W) ∧
    (∀ W Z, InE₀ p W → InE₀ p Z → ∀ a : ℂ,
      InE₀ p (a • W + Z) ∧ EqOn (parabolic p (a • W + Z))
        (a • parabolic p W + parabolic p Z) p.w.times) ∧
    ∀ f, InG₀ p f → ∃ W, InE₀ p W ∧ EqOn (parabolic p W) f p.w.times ∧
      eNorm p W ≤ C * ‖jet 1 p.α p.w.times f‖ ∧
      ∀ Z, InE₀ p Z → EqOn (parabolic p Z) f p.w.times →
        ∀ t ∈ p.w.times, EqOn (Z t) (W t) (Icc 0 R) := by
  sorry

/-! ## Definition 3.1 and the physical film -/

/-- Principal cube root of 1+u, analytic near u = 0 and equal to one there. -/
def speedRoot (u : Profile) (t : ℝ) : ℂ := (1 + u t) ^ (1 / 3 : ℂ)

/-- The cutoff primitive P of (3.1). -/
def liftP (p : Setting) (z : ℝ) : ℂ := ↑(p.χ z * ∫ y in (0 : ℝ)..z, H y)

/-- Excess mass (3.1) in terms of its remainder. -/
def excess (p : Setting) (u : Profile) (W : Field) (t z : ℝ) : ℂ :=
  (speedRoot u t - 1) * liftP p z + W t z

/-- Height reconstructed from the excess mass. -/
def height (p : Setting) (u : Profile) (W : Field) (t z : ℝ) : ℂ :=
  H z + dz 1 (excess p u W t) z

/-- The actual nonlinear relative flux Q of (3.3). -/
def flux (u : Profile) (h : Field) (t z : ℝ) : ℂ :=
  h t z ^ 3 * dz 3 (h t) z - (1 + u t) * h t z

/-- Remainder equation in X at every time. Competing solutions need only be
in E with W(0)=0. Compatibility, positivity and the trace are not imposed. -/
def Solves (p : Setting) (u : Profile) (W : Field) : Prop :=
  InE p W ∧ EqOn (W 0) 0 (Icc 0 R) ∧ ∀ t ∈ p.w.times,
    MemLp (flux u (height p u W) t) 2 weight ∧
    derivWithin (pivot W) p.w.times t +
      derivWithin (speedRoot u) p.w.times t • inX (liftP p) +
      inX (flux u (height p u W) t) = 0

/-- (2.2) for the actual solution. Y and its first derivative vanish at the
dry edge. At the moving cut Y and its second derivative vanish. -/
def ExcessLaw (p : Setting) (u : Profile) (W q : Field) : Prop :=
  let Y := excess p u W
  let h := height p u W
  EqOn (Y 0) 0 (Icc 0 R) ∧
  ∀ t ∈ p.w.times, InV (Y t) ∧ dz 2 (Y t) R = 0 ∧
    ∀ z ∈ Icc 0 R, Y t z = (∫ r in (0 : ℝ)..z, h t r - H r) ∧
      HasDerivWithinAt (fun s => Y s z) (-q t z) p.w.times t

/-- Real driving histories are included by scalar extension. -/
def complexify (u : ℝ → ℝ) (t : ℝ) : ℂ := u t

/-- The edge position in laboratory coordinates. The right endpoint is s(t)+R. -/
def position (u : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, 1 + u s

/-- A real scalar field of time and distance from the translating dry edge. -/
abbrev RealField := ℝ → ℝ → ℝ

/-- Theorem 1.1 regularity. Norm continuity and differentiability refer to
all spatial derivative classes, in addition to the pointwise representative conditions. -/
def RegularFilm (w : Window) (h q : RealField) : Prop :=
  (∀ t ∈ w.times, Sobolev 1 0 R (h t) ∧ Sobolev 2 0 R (q t)) ∧
  ContDiffOn ℝ 1 (fun t => sobolevJet 1 0 R (h t)) w.times ∧
  ContinuousOn (fun t => sobolevJet 2 0 R (q t)) w.times ∧
  ∀ a ∈ Ioo 0 R, (∀ t ∈ w.times, Sobolev 5 a R (h t)) ∧
    ContinuousOn (fun t => sobolevJet 5 a R (h t)) w.times

/-- (1.1)–(1.3) in z=x−s(t), including the moving cut, initial condition,
fixed slope, and trace values of relative flux. The PDE is pointwise inside. -/
def Film (w : Window) (u : ℝ → ℝ) (h q : RealField) : Prop :=
  RegularFilm w h q ∧ EqOn (h 0) H (Icc 0 R) ∧ position u 0 = 0 ∧
  ∀ t ∈ w.times, 0 < 1 + u t ∧ HasDerivAt (position u) (1 + u t) t ∧
    HasDerivAt (fun r => position u r + R) (1 + u t) t ∧
    h t 0 = 0 ∧ q t 0 = 0 ∧ q t R = 0 ∧
    HasDerivWithinAt (h t) (dz 1 H R) (Icc 0 R) R ∧
    (∀ z ∈ Icc 0 R, H z / 2 ≤ h t z) ∧
    (∀ z ∈ Ioc 0 R, q t z = h t z ^ 3 * dz 3 (h t) z - (1 + u t) * h t z) ∧
    ∀ z ∈ Ioo 0 R, HasDerivAt (q t) (dz 1 (q t) z) z ∧
      HasDerivWithinAt (fun r => h r z) (-dz 1 (q t) z) w.times t

/-- Section balance, total mass conservation and the divergent laboratory
dissipation integral in the proof of Proposition 3.3, at every time. -/
def Balance (w : Window) (u : ℝ → ℝ) (h q : RealField) : Prop :=
  ∀ t ∈ w.times,
    (∀ z ∈ Ioc 0 R, HasDerivWithinAt (fun r => ∫ y in (0 : ℝ)..z, h r y)
      (-q t z) w.times t) ∧
    (∫ z in (0 : ℝ)..R, h t z) = (∫ z in (0 : ℝ)..R, H z) ∧
    Tendsto (fun a => ∫ z in a..R, (q t z + (1 + u t) * h t z) ^ 2 / h t z ^ 3)
      (𝓝[>] 0) atTop

/-- The bounds (3.6), uniform in time. -/
def EdgeBehavior (w : Window) (u : Profile) (h q : Field) : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ t ∈ w.times,
    ‖q t z‖ ≤ C * z ^ (3 / 2 : ℝ)) ∧
  TendstoUniformlyOn (fun z t => h t z / H z) (speedRoot u) (𝓝[>] 0) w.times ∧
  TendstoUniformlyOn (fun z t => h t z ^ 2 * dz 3 (h t) z)
    (fun t => 1 + u t) (𝓝[>] 0) w.times

/-- Witnesses for a solution map, including two fixed radii and the map in E coordinates. -/
structure Branch (p : Setting) where
  radius : ℝ
  bound : ℝ
  W : Profile → Field
  q : Profile → Field
  analyticW : U p → EJets

variable {p : Setting}

/-- The same open input ball for every member of a branch. -/
def Small (A : Branch p) (u : Profile) : Prop :=
  Input p u ∧ ‖control p u‖ < A.radius

/-- The branch's reconstructed complex film. -/
def filmC (A : Branch p) (u : Profile) := height p u (A.W u)

/-- Height for a real history. Reality itself is required in RealSolution. -/
def filmH (A : Branch p) (u : ℝ → ℝ) : RealField :=
  fun t z => (filmC A (complexify u) t z).re

/-- Real relative flux of the same film. -/
def filmQ (A : Branch p) (u : ℝ → ℝ) : RealField :=
  fun t z => (A.q (complexify u) t z).re

/-- Real data give real fields satisfying the full height problem and the leading edge law. -/
def RealSolution (A : Branch p) (u : ℝ → ℝ) : Prop :=
  (∀ t ∈ p.w.times, ∀ z ∈ Icc 0 R,
    filmC A (complexify u) t z = (filmH A u t z : ℂ) ∧
    A.q (complexify u) t z = (filmQ A u t z : ℂ)) ∧
  Film p.w u (filmH A u) (filmQ A u) ∧ Balance p.w u (filmH A u) (filmQ A u) ∧
  TendstoUniformlyOn (fun z t => filmH A u t z /
    (z * (3 * (1 + u t) * Real.log (1 / z)) ^ (1 / 3 : ℝ)))
    (fun _ => 1) (𝓝[>] 0) p.w.times

/-- Proposition 3.3. Analytic local well-posedness in exactly the lifted class.
Uniqueness compares all competitors in the fixed E ball. Continuation compares
possibly different histories that agree in height at T. -/
def LocalSolution (A : Branch p) : Prop :=
  Input p 0 ∧ control p 0 = 0 ∧ 0 < A.radius ∧ A.radius < 1 ∧ 0 < A.bound ∧
  InV (liftP p) ∧ MemLp (liftP p) 2 weight ∧
  (∀ t ∈ p.w.times, EqOn (A.W 0 t) 0 (Icc 0 R) ∧ position 0 t = t ∧
    EqOn (filmH A 0 t) H (Icc 0 R) ∧ EqOn (filmQ A 0 t) 0 (Icc 0 R)) ∧
  (∀ u, Small A u →
    ContDiffOn ℝ 2 (speedRoot u) p.w.times ∧
    Solves p u (A.W u) ∧ InE₀ p (A.W u) ∧ eNorm p (A.W u) < A.bound ∧
    (∀ Z, Solves p u Z → eNorm p Z < A.bound →
      ∀ t ∈ p.w.times, EqOn (Z t) (A.W u t) (Icc 0 R)) ∧
    AnalyticAt ℂ A.analyticW (control p u) ∧ A.analyticW (control p u) = eJet p (A.W u) ∧
    ExcessLaw p u (A.W u) (A.q u) ∧
    HolderPath 0 p.α p.w.times (fun t => second (A.q u t)) ∧
    (∀ t ∈ p.w.times, InV (A.q u t) ∧
      EqOn (A.q u t) (flux u (filmC A u) t) (Ioc 0 R) ∧
      ∀ z ∈ Ioc 0 R, ‖filmC A u t z / H z - 1‖ ≤ 1 / 2) ∧
    EdgeBehavior p.w u (filmC A u) (A.q u)) ∧
  (∀ u, Small A (complexify u) → RealSolution A u) ∧
  ∀ u v, Small A u → Small A v → EqOn (filmC A u p.w.T) (filmC A v p.w.T) (Icc 0 R) →
    ∀ t ∈ p.w.observe, EqOn (filmC A u t) (filmC A v t) (Icc 0 R)

/-- Proposition 3.3, including existence on the whole prescribed time interval. -/
theorem prescribed_speed (p : Setting) (hp : p.Valid) : ∃ A : Branch p, LocalSolution A := by
  sorry

/-! ## The nonlinear edge trace and the linear trace functional -/

/-- The signed cubic quotient of (1.4), before passing to the right limit. -/
def quotient (A : Branch p) (u : Profile) (z t : ℝ) : ℂ :=
  (filmC A u t z ^ 3 - (H z : ℂ) ^ 3) / (3 * (z : ℂ) ^ 3)

/-- Values of Θ, its coordinates in C^α, and its derivative at zero in raw time coordinates. -/
structure TraceMap (p : Setting) where
  θ : Profile → Profile
  analyticΘ : U p → Jet 0 ℂ
  linear : Profile → Profile

/-- Real reading used in the experiment. -/
def reading (L : TraceMap p) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  (L.θ (complexify u) t).re

/-- (1.4) as a real one-sided limit at every observation time, with its
equivalent relative height expansion. -/
def RealTrace (A : Branch p) (L : TraceMap p) (u : ℝ → ℝ) : Prop :=
  ∀ t ∈ p.w.observe, L.θ (complexify u) t = (reading L u t : ℂ) ∧
    Tendsto (fun z => (filmH A u t z ^ 3 - H z ^ 3) / (3 * z ^ 3))
      (𝓝[>] 0) (𝓝 (reading L u t)) ∧
    Tendsto (fun z => (filmH A u t z - H z) * K z ^ 2 / z)
      (𝓝[>] 0) (𝓝 (reading L u t))

/-- Linearization of the lifted excess mass at zero in direction η. -/
def linearMass (p : Setting) (η : Profile) (Z : Field) (t z : ℝ) : ℂ :=
  η t * liftP p z / 3 + Z t z

/-- Proposition 4.1. Convergence in the time Hölder norm, complex analyticity,
and (4.1) for every direction in U, with derivatives of both actual maps. -/
def EdgeTrace (A : Branch p) (L : TraceMap p) : Prop :=
  EqOn (L.θ 0) 0 p.w.observe ∧
  (∀ u, Small A u →
    HolderPath 0 p.α p.w.observe (L.θ u) ∧
    (∀ z ∈ Ioc 0 R, HolderPath 0 p.α p.w.observe (quotient A u z)) ∧
    Tendsto (fun z => jet 0 p.α p.w.observe (quotient A u z)) (𝓝[>] 0)
      (𝓝 (jet 0 p.α p.w.observe (L.θ u))) ∧
    AnalyticAt ℂ L.analyticΘ (control p u) ∧
    L.analyticΘ (control p u) = jet 0 p.α p.w.observe (L.θ u)) ∧
  TendstoUniformlyOn (fun z u => jet 0 p.α p.w.observe (quotient A u z))
    (fun u => jet 0 p.α p.w.observe (L.θ u)) (𝓝[>] 0) {u | Small A u} ∧
  (∀ u, Small A (complexify u) → RealTrace A L u) ∧
  ∀ η, Input p η →
    HolderPath 0 p.α p.w.observe (L.linear η) ∧
    fderiv ℂ L.analyticΘ 0 (control p η) = jet 0 p.α p.w.observe (L.linear η) ∧
    ∃ Z, InE₀ p Z ∧ fderiv ℂ A.analyticW 0 (control p η) = eJet p Z ∧
      ∀ t ∈ p.w.observe, Tendsto (fun z =>
        (H z : ℂ) ^ 2 * dz 1 (linearMass p η Z t) z / (z : ℂ) ^ 3)
        (𝓝[>] 0) (𝓝 (L.linear η t))

/-- Proposition 4.1 for the local branch of Proposition 3.3, with both witnesses supplied. -/
theorem edge_intercept (p : Setting) (hp : p.Valid) :
    ∃ (A : Branch p) (L : TraceMap p), LocalSolution A ∧ EdgeTrace A L := by
  sorry

/-- V as a subspace of unweighted L² in the isometric second derivative coordinates. -/
def V : Submodule ℂ (Lp ℂ 2 (dx 0 R)) :=
  Submodule.span ℂ (second '' {y | InV y})

/-- Coordinates of a form-domain element. Only applied to members of V. -/
def inV (y : Profile) : V := by
  classical
  exact if h : InV y then ⟨second y, Submodule.subset_span ⟨y, h, rfl⟩⟩ else 0

/-- Representation obligation for (2.4), (3.2) and Proposition 4.1. The span
and ambient normed spaces contribute no spurious inputs, tests or limits.
Representatives in space and time are compared only on the physical intervals. -/
theorem coordinate_fidelity (p : Setting) (hp : p.Valid) :
    IsClosed (U p : Set (Jet 2 ℂ)) ∧
    (∀ x : U p, ∃! u, Input p u ∧ control p u = x) ∧
    (∀ u v, Input p u → Input p v → ∀ c : ℂ,
      Input p (c • u + v) ∧ control p (c • u + v) = c • control p u + control p v) ∧
    IsClosed (V : Set (Lp ℂ 2 (dx 0 R))) ∧
    (∀ x : V, ∃ v, InV v ∧ inV v = x ∧
      ∀ y, InV y → inV y = x → EqOn y v (Icc 0 R)) ∧
    IsClosed (eJet p '' {W | InE p W}) ∧
    (∀ W Z, InE p W → InE p Z →
      (eJet p W = eJet p Z ↔ ∀ t ∈ p.w.times, EqOn (W t) (Z t) (Icc 0 R))) ∧
    IsClosed (jet 0 p.α p.w.observe '' {f : Profile | HolderPath 0 p.α p.w.observe f}) := by
  sorry

/-- Ψ = m₂ in (4.5). -/
def ψ (z : ℝ) : ℝ := H z * (dz 1 H z - z * dz 2 H z)

/-- Singular integrand of (4.7). -/
def traceIntegrand (f : Profile) (z : ℝ) : ℂ := ψ z * f z / (H z : ℂ) ^ 3

/-- Lemma 4.2. Bounded trace on V via B⁻¹, and decomposition at any sufficiently
small fixed z₀ with a bounded functional on X and the cutoff estimate. -/
def LinearTrace (ℓ : V →L[ℂ] ℂ) : Prop :=
  (∀ f, InV f → ∃ y, InD y ∧ B y = inX f ∧
    Tendsto (fun z => (H z : ℂ) ^ 2 * dz 1 y z / (z : ℂ) ^ 3) (𝓝[>] 0) (𝓝 (ℓ (inV f)))) ∧
  ∀ᶠ z₀ in 𝓝[>] (0 : ℝ), z₀ < R ∧ ∃ (b₀ : X →L[ℂ] ℂ) (C : ℝ), 0 < C ∧
    ∀ f, InV f → IntegrableOn (traceIntegrand f) (Ioo 0 z₀) ∧
      ℓ (inV f) = b₀ (inX f) + (∫ z in Ioo 0 z₀, traceIntegrand f z) ∧
      ∀ δ ∈ Ioo 0 z₀, (∫ z in Ioo 0 δ, ‖traceIntegrand f z‖) ≤
        C * Real.sqrt δ / K δ * ‖second f‖

/-- Lemma 4.2. Construction of the functional on the whole form domain. -/
theorem linear_trace : ∃ ℓ : V →L[ℂ] ℂ, LinearTrace ℓ := by
  sorry

/-! ## Singular input and response -/

/-- A family of bounded complex linear maps on the pivot. -/
abbrev Evolution := ℝ → X →L[ℂ] X

/-- Strongly continuous semigroup with generator exactly −B, analytic at positive times. -/
def Generated (S : Evolution) : Prop :=
  S 0 = ContinuousLinearMap.id ℂ X ∧
  (∀ t ≥ 0, ∀ s ≥ 0, S (t+s) = (S t).comp (S s)) ∧
  (∀ x : X, ContinuousOn (fun t => S t x) (Ici 0)) ∧
  AnalyticOnNhd ℝ S (Ioi 0) ∧
  ∀ x v : X, HasDerivWithinAt (fun t => S t x) v (Ici 0) 0 ↔
    ∃ y, InD y ∧ inX y = x ∧ -B y = v

/-- §2.2, including (2.10). Holomorphic extension on a sector about the
positive time axis, exponential decay, and small-time estimates in X and V.
The V norm of each representative is measured by its second derivative. -/
def Smoothing (S : Evolution) : Prop :=
  (∃ (δ : ℝ) (E : ℂ → X →L[ℂ] X), 0 < δ ∧
    AnalyticOnNhd ℂ E {z | |z.im| < δ * z.re} ∧ ∀ t : ℝ, 0 < t → E (t : ℂ) = S t) ∧
  (∃ rate : ℝ, 0 < rate ∧ ∀ t ≥ 0, ‖S t‖ ≤ Real.exp (-rate * t)) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : X, ∃ y v,
    InD y ∧ InV v ∧ inX y = S t x ∧ inX v = (S t).adjoint x ∧
    t * ‖B y‖ ≤ C * ‖x‖ ∧ Real.sqrt t * (‖second y‖ + ‖second v‖) ≤ C * ‖x‖

/-- Anti-dual pairing of the singular input H with a form-domain test v. -/
def wavePair (v : Profile) : ℂ := ∫ z in Ioo 0 R, conj (v z) / (H z : ℂ) ^ 2

/-- Equation (5.2) and the evolution of J. Each adjoint orbit has its V
representative. The pairing is imposed for every such representative. -/
def SingularOrbit (S : Evolution) (J : Field) : Prop :=
  Generated S ∧ ¬ MemLp (complexify H) 2 weight ∧
  (∃ C : ℝ, 0 < C ∧ ∀ v, InV v →
    IntegrableOn (fun z => conj (v z) / (H z : ℂ) ^ 2) (Ioo 0 R) ∧
    ‖wavePair v‖ ≤ C * ‖second v‖) ∧
  AnalyticOnNhd ℝ (pivot J) (Ioi 0) ∧
  ∀ t > 0, InD (J t) ∧ HasDerivAt (pivot J) (-B (J t)) t ∧
    ∀ x : X, (∃ v, InV v ∧ inX v = (S t).adjoint x) ∧
      ∀ v, InV v → inX v = (S t).adjoint x → inner ℂ x (pivot J t) = wavePair v

/-- Lemma 5.1. The dual norm bound is written by testing every v in V. -/
def OrbitBound (J : Field) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
    ‖pivot J t‖ + Real.sqrt t * ‖second (J t)‖ ≤ C * K t ∧
    ∀ v, InV v → ‖inner ℂ (inX v) (pivot J t) - wavePair v‖ ≤
      C * Real.sqrt t * K t * ‖second v‖

/-- Lemma 5.1 with the actual evolution and the singular input supplied. -/
theorem singular_input : ∃ S J, SingularOrbit S J ∧ Smoothing S ∧ OrbitBound J := by
  sorry

/-- The specific real functions k=ℓ(J) and g=−k′ on all positive lags. -/
def KernelData (J : Field) (ℓ : V →L[ℂ] ℂ) (k g : ℝ → ℝ) : Prop :=
  (∃ S, SingularOrbit S J) ∧ OrbitBound J ∧ LinearTrace ℓ ∧
  (∀ t > 0, (k t : ℂ) = ℓ (inV (J t))) ∧
  AnalyticOnNhd ℝ k (Ioi 0) ∧ AnalyticOnNhd ℝ g (Ioi 0) ∧
  ∀ t > 0, g t = -deriv k t

/-- Existence of this particular orbit and functional for a scalar kernel. -/
def Kernel (k g : ℝ → ℝ) : Prop := ∃ J ℓ, KernelData J ℓ k g

/-- (5.5) in V* tested against every v in V, with the derivative taken in X.
The same excess variation is used for the observation and for the evolution. -/
def LinearLaw (p : Setting) (η : Profile) (y : Field) : Prop :=
  EqOn (y 0) 0 (Icc 0 R) ∧
  ∀ t ∈ p.w.times, InV (y t) ∧ MemLp (y t) 2 weight ∧
    ∃ f : X, HasDerivWithinAt (pivot y) f p.w.times t ∧
      ∀ v, InV v → inner ℂ (inX v) f + form (y t) v = η t * wavePair v

/-- A point y of D(B²) together with a D(B) representative f of By. -/
def DoubleGraph (y f : Profile) : Prop := InD y ∧ InD f ∧ B y = inX f

/-- (5.6) in the three graph coordinates y, By, B²y, plus the resulting linear trace. -/
def Duhamel (A : Branch p) (L : TraceMap p) (J : Field) (ℓ : V →L[ℂ] ℂ) : Prop :=
  ∃ F : Field, (∀ t > 0, DoubleGraph (J t) (F t)) ∧
    ∀ η, Input p η → ∃ Z, InE₀ p Z ∧ fderiv ℂ A.analyticW 0 (control p η) = eJet p Z ∧
      let y := linearMass p η Z
      LinearLaw p η y ∧
      ∀ t ∈ p.w.observe, ∃ f, DoubleGraph (y t) f ∧ L.linear η t = ℓ (inV f) ∧
        let integrand := fun s => η s • (pivot J (t-s), graph F (t-s))
        IntegrableOn integrand (Ioo p.w.a p.w.b) ∧
        (pivot y t, inX f, B f) = ∫ s in Ioo p.w.a p.w.b, integrand s

/-- Proposition 5.2, equation (5.4). The control may be complex and t may equal τ. -/
def Response (L : TraceMap p) (g : ℝ → ℝ) : Prop :=
  ∀ η, Input p η → ∀ t ∈ p.w.observe,
    L.linear η t = ∫ s in Ioo p.w.a p.w.b, (g (t-s) : ℂ) * η s

/-- Proposition 5.2. A single response kernel works for all observation windows. -/
theorem history_response :
    ∃ J ℓ k g, KernelData J ℓ k g ∧ ∀ p : Setting, p.Valid →
      ∃ (A : Branch p) (L : TraceMap p), LocalSolution A ∧ EdgeTrace A L ∧
        Duhamel A L J ℓ ∧ Response L g := by
  sorry

/-- Lemma 5.3. The error concerns the primitive k. No derivative asymptotic is assumed. -/
theorem logarithmic_singularity (k g : ℝ → ℝ) (h : Kernel k g) :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |k t - Real.log (1 / t)| ≤ C * Real.sqrt (Real.log (1 / t))) ∧
    ∀ b > 0, ∀ M : ℝ, ∃ t ∈ Ioo 0 b, M < |g t| := by
  sorry

/-! ## Prescribing the data and separating the films -/

/-- Every member is a delay with observation strictly before τ. Zero is permitted. -/
def Delays (w : Window) (D : Finset ℝ) : Prop :=
  ∀ d ∈ D, d ∈ Ico 0 (w.τ - w.T)

/-- The linear independence in §1 and the proof of Proposition 6.1, on each subinterval. -/
theorem independent_translates (k g : ℝ → ℝ) (hk : Kernel k g)
    (w : Window) (hw : w.Valid) (D : Finset ℝ) (hD : Delays w D)
    (a b : ℝ) (hab : a < b) (hsub : Ioo a b ⊆ Ioo w.a w.b)
    (c : ℝ) (v : ↥D → ℝ)
    (h : ∀ s ∈ Ioo a b, c + ∑ d : ↥D, v d * g (w.T + d.val - s) = 0) :
    c = 0 ∧ v = 0 := by
  sorry

/-- Real smooth perturbations compactly supported inside the open interval I. -/
def SmoothInput (w : Window) (u : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ioo w.a w.b

/-- One displacement coordinate and one coordinate per distinct delay. -/
abbrev Data (D : Finset ℝ) := ℝ × (↥D → ℝ)

/-- The nonlinear map (6.1), evaluated from a branch's trace. -/
def dataMap (L : TraceMap p) (D : Finset ℝ) (u : ℝ → ℝ) : Data D :=
  ((∫ s in (0 : ℝ)..p.w.T, u s), fun d => reading L u (p.w.T + d.val))

/-- Real coordinates for U₀ and an analytic local inverse in those coordinates.
Every forward value is the true displacement perturbation and the prescribed traces. -/
def Interpolation (A : Branch p) (L : TraceMap p) (D : Finset ℝ) : Prop :=
  ∃ (basis : Data D →ₗ[ℝ] (ℝ → ℝ)) (e : OpenPartialHomeomorph (Data D) (Data D)),
    Function.Injective basis ∧ Module.finrank ℝ basis.range = 1 + D.card ∧
    (∀ x, SmoothInput p.w (basis x)) ∧
    0 ∈ e.source ∧ 0 ∈ e.target ∧ e 0 = 0 ∧
    AnalyticOnNhd ℝ e e.source ∧ AnalyticOnNhd ℝ e.symm e.target ∧
    ∀ x ∈ e.source, Small A (complexify (basis x)) ∧ e x = dataMap L D (basis x)

/-- Proposition 6.1. The branch and its observation map are constructed along with the charts. -/
theorem local_inverse (p : Setting) (hp : p.Valid) :
    ∃ (A : Branch p) (L : TraceMap p), LocalSolution A ∧ EdgeTrace A L ∧
      ∀ D : Finset ℝ, D.Nonempty → Delays p.w D → Interpolation A L D := by
  sorry

/-- Smallness in every derivative through order k, including the function itself. -/
def CkSmall (u : ℝ → ℝ) (k : ℕ) (δ : ℝ) : Prop :=
  ∀ j ≤ k, ∀ t : ℝ, |iteratedDeriv j u t| < δ

/-- A single family tends to zero in every Cᵏ norm as ε decreases to zero. -/
def VanishesSmoothly (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), CkSmall (u ε) k δ

/-- One physical run with (1.5), compact support in F, the actual PDE solution and
right-hand readings. Position agrees with the reference from the end of I onwards. -/
def Run (A : Branch p) (L : TraceMap p) (F : Set ℝ) (u : ℝ → ℝ) : Prop :=
  SmoothInput p.w u ∧ tsupport u ⊆ F ∧ Small A (complexify u) ∧
  (∀ t, 0 < 1 + u t) ∧ (∫ t in (0 : ℝ)..p.w.T, u t) = 0 ∧
  position u p.w.T = p.w.T ∧ (∀ t ≥ p.w.b, u t = 0 ∧ position u t = t) ∧
  RealSolution A u ∧ RealTrace A L u

/-- Pointwise difference of the two terminal profiles on the same moving interval. -/
def difference (A : Branch p) (u v : ℝ → ℝ) (z : ℝ) : ℝ :=
  filmH A u p.w.T z - filmH A v p.w.T z

/-- (1.7) in the unweighted spatial L² norm, with an interior witness. -/
def Separated (A : Branch p) (u v : ℝ → ℝ) (r : ℝ) : Prop :=
  MemLp (difference A u v) 2 (dx 0 R) ∧
  r ≤ ‖squareClass (dx 0 R) (difference A u v)‖ ∧
  ∃ z ∈ Ioo 0 R, difference A u v z ≠ 0

/-- Theorem 1.1. The extra time is fixed in advance, even for D empty or d★ = 0.
The local branch, its trace, positive constants, common support and both
complete families are witnesses. -/
theorem finite_sampling (w : Window) (hw : w.Valid) (D : Finset ℝ) (hD : Delays w D)
    (dStar : ℝ) (hStar : dStar ∈ Ico 0 (w.τ - w.T)) (hfresh : dStar ∉ D) :
    Reference ∧ ∃ (p : Setting) (A : Branch p) (L : TraceMap p),
      p.w = w ∧ p.Valid ∧ LocalSolution A ∧ EdgeTrace A L ∧
      ∃ (c ε₀ : ℝ) (F : Set ℝ) (plus minus : ℝ → ℝ → ℝ),
        0 < c ∧ 0 < ε₀ ∧ IsCompact F ∧ F ⊆ Ioo w.a w.b ∧
        VanishesSmoothly plus ∧ VanishesSmoothly minus ∧
        ∀ ε ∈ Ioo 0 ε₀,
          Run A L F (plus ε) ∧ Run A L F (minus ε) ∧
          (∃ t ∈ Ioo w.a w.b, plus ε t ≠ minus ε t) ∧
          (∀ d ∈ D, reading L (plus ε) (w.T + d) = 0 ∧
            reading L (minus ε) (w.T + d) = 0) ∧
          reading L (plus ε) (w.T + dStar) = ε ∧
          reading L (minus ε) (w.T + dStar) = -ε ∧
          Separated A (plus ε) (minus ε) (c * ε) := by
  sorry

/-- Discussion following Theorem 1.1. If both initial observation readings vanish,
the terminal difference is smaller than the intercept scale, yet has both signs. -/
theorem terminal_redistribution {p : Setting} (hp : p.Valid) (href : Reference)
    (A : Branch p) (L : TraceMap p) (hA : LocalSolution A) (hL : EdgeTrace A L)
    (F : Set ℝ) (u v : ℝ → ℝ) (hu : Run A L F u) (hv : Run A L F v)
    (hu₀ : reading L u p.w.T = 0) (hv₀ : reading L v p.w.T = 0)
    (r : ℝ) (hr : 0 < r) (hdiff : Separated A u v r) :
    Tendsto (fun z => difference A u v z * K z ^ 2 / z) (𝓝[>] 0) (𝓝 0) ∧
    (∫ z in (0 : ℝ)..R, difference A u v z) = 0 ∧
    (∃ z ∈ Ioo 0 R, 0 < difference A u v z) ∧
    (∃ z ∈ Ioo 0 R, difference A u v z < 0) := by
  sorry

/-- Real part of U with the relative C^(2+α) topology. -/
def realPart (p : Setting) : Set (U p) :=
  {x | ∃ u : ℝ → ℝ, Input p (complexify u) ∧ x = control p (complexify u)}

/-- Corollary 6.2. Any continuous observation on a relative neighborhood of zero.
The common value and the separating delay are free. The delays are strictly positive.
Smallness is simultaneous in U and in any prescribed finite set of smooth seminorms. -/
theorem continuous_observations (p : Setting) (hp : p.Valid) (m : ℕ) (hm : 1 ≤ m)
    (Ω : Set (U p)) (hΩ : Ω ⊆ realPart p) (hneigh : Ω ∈ 𝓝[realPart p] 0)
    (M : U p → (Fin m → ℝ)) (hM : ContinuousOn M Ω)
    (D : Finset ℝ) (hcard : D.card = m + 1)
    (hD : ∀ d ∈ D, d ∈ Ioo 0 (p.w.τ - p.w.T)) :
    Reference ∧ ∃ (A : Branch p) (L : TraceMap p) (F : Set ℝ),
      LocalSolution A ∧ EdgeTrace A L ∧ IsCompact F ∧ F ⊆ Ioo p.w.a p.w.b ∧
      ∀ δ > 0, ∀ k : ℕ, ∃ u v : ℝ → ℝ,
        Run A L F u ∧ Run A L F v ∧ (∃ t ∈ Ioo p.w.a p.w.b, u t ≠ v t) ∧
        control p (complexify u) ∈ Ω ∧ control p (complexify v) ∈ Ω ∧
        ‖control p (complexify u)‖ < δ ∧ ‖control p (complexify v)‖ < δ ∧
        CkSmall u k δ ∧ CkSmall v k δ ∧
        M (control p (complexify u)) = M (control p (complexify v)) ∧
        (∃ z ∈ Ioo 0 R, difference A u v z ≠ 0) ∧
        ∃ d ∈ D, reading L u (p.w.T + d) ≠ reading L v (p.w.T + d) := by
  sorry

end ThinFilm
