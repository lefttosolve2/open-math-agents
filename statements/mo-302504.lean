import Mathlib

/-!
# Brownian realization of a flow driven by two marginal entropies

Source: https://mathoverflow.net/questions/302504 (Miskel).
Credit: @SimonkingCat

Equation (*) fixes the sign. In R^d × R^d the diffusion coefficient is
sqrt(2) times the identity. Its forward probability current is ρ b − grad ρ.
We identify the drift with the required current and prove equivalence of the
time-integrated weak equations. For bounded globally Lipschitz drift, we
construct a continuous, nonanticipating solution map on driving paths. The
characteristic function of independent Brownian coordinates at sqrt(2) scale
fixes the diffusion coefficient. A correlated Gaussian distinguishes the two
drifts. Positive smooth densities and
marginals specify the classical meaning of the logarithms. No regularity of
an arbitrary density and no existence of a nonlinear evolution from arbitrary
initial data are implicit. The general martingale superposition theorem for
prescribed time marginals is external to this formalization (Trevisan,
Theorem 2.5, https://arxiv.org/abs/1507.01357).
-/

namespace OMA.S_mo_302504

open Filter Set MeasureTheory
open scoped NNReal Topology BigOperators

noncomputable section

abbrev V (d : ℕ) := Fin d → ℝ
abbrev X (d : ℕ) := V d × V d
abbrev I (d : ℕ) := Fin d ⊕ Fin d

def ax {d : ℕ} : I d → X d
  | .inl i => (Pi.single i 1, 0)
  | .inr j => (0, Pi.single j 1)

def compo {d : ℕ} (v : X d) : I d → ℝ
  | .inl i => v.1 i
  | .inr j => v.2 j

def pack {d : ℕ} (v : I d → ℝ) : X d := (fun i => v (.inl i), fun j => v (.inr j))

def D {d : ℕ} (i : I d) (f : X d → ℝ) (z : X d) : ℝ := fderiv ℝ f z (ax i)

def margA {d : ℕ} (p : X d → ℝ) (x : V d) : ℝ := ∫ y : V d, p (x,y)
def margB {d : ℕ} (p : X d → ℝ) (y : V d) : ℝ := ∫ x : V d, p (x,y)

def potential {d : ℕ} (c p : X d → ℝ) (a b : V d → ℝ) (z : X d) : ℝ :=
  c z + Real.log (margA p z.1 / a z.1) + Real.log (margB p z.2 / b z.2)

def bare {d : ℕ} (c : X d → ℝ) (a b : V d → ℝ) (z : X d) : ℝ :=
  c z - Real.log (a z.1) - Real.log (b z.2)

def dependence {d : ℕ} (p : X d → ℝ) (z : X d) : ℝ :=
  Real.log (p z) - Real.log (margA p z.1) - Real.log (margB p z.2)

def drift {d : ℕ} (c p : X d → ℝ) (a b : V d → ℝ) (z : X d) : X d :=
  pack (fun i => -D i (bare c a b) z + D i (dependence p) z)

def forwardOp {d : ℕ} (p : X d → ℝ) (v : X d → X d) (z : X d) : ℝ :=
  ∑ i : I d, D i (fun y => D i p y - p y * compo (v y) i) z

def requestedOp {d : ℕ} (p U : X d → ℝ) (z : X d) : ℝ :=
  ∑ i : I d, D i (fun y => p y * D i U y) z

def generator {d : ℕ} (v : X d → X d) (f : X d → ℝ) (z : X d) : ℝ :=
  ∑ i : I d, (compo (v z) i * D i f z + D i (D i f) z)

/-- An actual positive, normalized correlated Gaussian on two scalar coordinates.
Completing the square gives marginal density proportional to exp(-3*x^2/4). -/
def gMarg (x : ℝ) : ℝ := ProbabilityTheory.gaussianPDFReal 0 (2/3) x
def gJoint (x y : ℝ) : ℝ := gMarg x * ProbabilityTheory.gaussianPDFReal (x/2) (1/2) y

/-- The bare independent Langevin drift in this Gaussian example is (-3x/2,-3y/2). -/
def scalarForward (p bx byy : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun u => deriv (fun w => p w y) u - p u y * bx u y) x +
  deriv (fun v => deriv (fun w => p x w) v - p x v * byy x v) y


/-- Continuous driving paths on the finite time interval. -/
abbrev Paths (d : ℕ) (T : ℝ) := C(Icc (0:ℝ) T, X d)

/-- Extend by the endpoint values so ordinary interval integrals accept a real time argument. -/
def extendPath {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (w : Paths d T) (t : ℝ) : X d :=
  w (projIcc 0 T hT t)

theorem main :
    (∀ (d : ℕ) (c p : X d → ℝ) (a b : V d → ℝ),
      (∀ z, 0 < p z) → (∫ z, p z = 1) →
      (∀ x, 0 < margA p x) → (∀ y, 0 < margB p y) →
      (∀ x, 0 < a x) → (∀ y, 0 < b y) →
      ContDiff ℝ 2 p → ContDiff ℝ 2 c → ContDiff ℝ 2 (margA p) →
      ContDiff ℝ 2 (margB p) → ContDiff ℝ 2 a → ContDiff ℝ 2 b →
      let v := drift c p a b
      let U := potential c p a b
      (∀ z i, p z * compo (v z) i - D i p z = -p z * D i U z) ∧
      (∀ z, forwardOp p v z = requestedOp p U z) ∧
      (∀ f : X d → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
        (∫ z, p z * generator v f z) =
          -(∑ i : I d, ∫ z, p z * D i U z * D i f z))) ∧
    (∀ (d : ℕ) (T : ℝ) (p : ℝ → X d → ℝ) (c : X d → ℝ) (a b : V d → ℝ),
      (∀ x, 0 < a x) → (∀ y, 0 < b y) → ContDiff ℝ 2 c → ContDiff ℝ 2 a → ContDiff ℝ 2 b →
      (∀ s ∈ Icc (0:ℝ) T, (∀ z, 0 < p s z) ∧ (∫ z, p s z = 1) ∧
        (∀ x, 0 < margA (p s) x) ∧ (∀ y, 0 < margB (p s) y) ∧ ContDiff ℝ 2 (p s) ∧
        ContDiff ℝ 2 (margA (p s)) ∧ ContDiff ℝ 2 (margB (p s))) →
      ∀ t ∈ Icc (0:ℝ) T, ∀ f : X d → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
        (((∫ z, p t z * f z) - (∫ z, p 0 z * f z) =
          ∫ s in (0:ℝ)..t, -(∑ i : I d, ∫ z, p s z * D i (potential c (p s) a b) z * D i f z)) ↔
        ((∫ z, p t z * f z) - (∫ z, p 0 z * f z) =
          ∫ s in (0:ℝ)..t, ∫ z, p s z * generator (drift c (p s) a b) f z))) ∧
    (∀ (d : ℕ) (v : ℝ → X d → X d) (L K : ℝ≥0), Continuous (Function.uncurry v) →
      (∀ t, LipschitzWith K (v t)) → (∀ t z, ‖v t z‖ ≤ L) →
      ∀ (T : ℝ) (hT : 0 ≤ T) (z₀ : X d),
      ∃ S : Paths d T → Paths d T, Continuous S ∧
        (∀ w (t : Icc (0:ℝ) T), S w t = z₀ +
          (∫ s in (0:ℝ)..t, v s (extendPath hT (S w) s)) + Real.sqrt 2 • w t) ∧
        (∀ w u (t : Icc (0:ℝ) T), (∀ s : Icc (0:ℝ) T, s ≤ t → w s = u s) →
          S w t = S u t)) ∧
    (∀ (d : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : I d → ℝ≥0 → Ω → ℝ), (∀ i, ProbabilityTheory.IsBrownianReal (W i) P) →
      (∀ h, ProbabilityTheory.iIndepFun (fun i => W i h) P) →
      ∀ (h : ℝ≥0) (k : I d → ℝ),
        charFun (P.map (fun ω => WithLp.toLp 2 (fun i => W i h ω)))
          (WithLp.toLp 2 (fun i => Real.sqrt 2 * k i)) =
          Complex.exp (-(h:ℂ) * ∑ i, (k i : ℂ)^2)) ∧
    ((∀ x, ∫ y, gJoint x y = gMarg x) ∧ (∀ y, ∫ x, gJoint x y = gMarg y) ∧
      (∫ x, gMarg x = 1) ∧
      (∀ x y, scalarForward gJoint (fun u v => -2*u+v) (fun u v => u-2*v) x y = 0) ∧
      scalarForward gJoint (fun u _ => -3*u/2) (fun _ v => -3*v/2) 0 0 < 0) := by
  sorry


end
end OMA.S_mo_302504
