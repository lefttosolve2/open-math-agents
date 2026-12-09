import Mathlib

/-!
# Green's formula and traces in weighted Sobolev spaces

Let `B_1 = {x ∈ ℝ^d : |x| < 1}` (`d ≥ 1`), let `ρ(x) = 1 - |x|`, and fix `σ > 0`. Let `L²_α`
denote the weighted Lebesgue space `L²(B_1, ρ(x)^α dx)`, and consider the weighted Sobolev spaces
`H¹ = L²_σ ∩ Ḣ¹_{σ+1}` and `H² = L²_σ ∩ Ḣ¹_{σ+1} ∩ Ḣ²_{σ+2}` on `B_1`.

For every `u ∈ H²` and `v ∈ H¹`, does the weighted Green's formula
`∫_{B_1} (∇u · ∇v) ρ^{σ+1} dx = -∫_{B_1} ∇·(ρ^{σ+1} ∇u) v dx`
hold, with vanishing normal boundary trace `ρ^{σ+1} ∇u · ν = 0` on `∂B_1` in the `H(div; B_1)`
trace sense `ρ^{σ+1} ∇u ∈ H_0(div; B_1)`?

Source: https://mathoverflow.net/questions/324403
-/

namespace OMA.S_mo_324403

/-- Standard `d`-dimensional Euclidean space `ℝ^d` with Euclidean norm and Lebesgue measure. -/
abbrev Eucl (d : ℕ) : Type :=
  EuclideanSpace ℝ (Fin d)

/-- The open unit ball `B_1 = {x ∈ ℝ^d : |x| < 1}`. -/
def unitBall (d : ℕ) : Set (Eucl d) :=
  Metric.ball 0 1

/-- The boundary-distance weight `ρ(x) = 1 - |x|` on `B_1`. -/
noncomputable def rho {d : ℕ} (x : Eucl d) : ℝ :=
  1 - ‖x‖

/-- The `i`-th standard orthonormal basis vector of `ℝ^d`. -/
noncomputable def eBasis {d : ℕ} (i : Fin d) : Eucl d :=
  EuclideanSpace.single i 1

/-- A smooth compactly supported test function `φ ∈ C^∞_c(B_1)`. -/
def IsTestFunction {d : ℕ} (φ : Eucl d → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ unitBall d

/-- Distributional `i`-th partial derivative `∂_i u = g` in `L^1_loc(B_1)`. -/
def HasWeakPartial {d : ℕ} (u g : Eucl d → ℝ) (i : Fin d) : Prop :=
  MeasureTheory.LocallyIntegrableOn u (unitBall d) MeasureTheory.volume ∧
    MeasureTheory.LocallyIntegrableOn g (unitBall d) MeasureTheory.volume ∧
    ∀ φ : Eucl d → ℝ, IsTestFunction φ →
      (∫ x in unitBall d, u x * fderiv ℝ φ x (eBasis i)) =
        -∫ x in unitBall d, g x * φ x

/-- Distributional gradient `∇u = du` in `L^1_loc(B_1; ℝ^d)`. -/
def HasWeakGrad {d : ℕ} (u : Eucl d → ℝ) (du : Fin d → Eucl d → ℝ) : Prop :=
  ∀ i : Fin d, HasWeakPartial u (du i) i

/-- Distributional first and second partial derivatives `∇u = du`, `D²u = d2u` in `L^1_loc(B_1)`. -/
def HasWeakHessian {d : ℕ} (u : Eucl d → ℝ) (du : Fin d → Eucl d → ℝ)
    (d2u : Fin d → Fin d → Eucl d → ℝ) : Prop :=
  HasWeakGrad u du ∧ ∀ i j : Fin d, HasWeakPartial (du i) (d2u i j) j

/-- Distributional divergence `∇ · F = divF` in `L^1_loc(B_1)`. -/
def HasWeakDiv {d : ℕ} (F : Fin d → Eucl d → ℝ) (divF : Eucl d → ℝ) : Prop :=
  (∀ i : Fin d, MeasureTheory.LocallyIntegrableOn (F i) (unitBall d) MeasureTheory.volume) ∧
    MeasureTheory.LocallyIntegrableOn divF (unitBall d) MeasureTheory.volume ∧
    ∀ φ : Eucl d → ℝ, IsTestFunction φ →
      (∫ x in unitBall d, ∑ i : Fin d, F i x * fderiv ℝ φ x (eBasis i)) =
        -∫ x in unitBall d, divF x * φ x

/-- Membership in the weighted Lebesgue space `L²_α = L²(B_1, ρ(x)^α dx)`. -/
def InWeightedL2 {d : ℕ} (α : ℝ) (f : Eucl d → ℝ) : Prop :=
  MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (unitBall d)) ∧
    MeasureTheory.IntegrableOn (fun x => rho x ^ α * (f x) ^ 2) (unitBall d) MeasureTheory.volume

/-- Membership in the weighted Sobolev space `H¹ = L²_σ ∩ Ḣ¹_{σ+1}` on `B_1` (the completion
of `C^∞(cl B_1)` under `‖u‖_1² = ∫_{B_1} ρ^σ |u|² dx + ∑_i ∫_{B_1} ρ^{σ+1} |∂_i u|² dx`). -/
def InWeightedH1 {d : ℕ} (σ : ℝ) (u : Eucl d → ℝ) (du : Fin d → Eucl d → ℝ) : Prop :=
  HasWeakGrad u du ∧ InWeightedL2 σ u ∧ ∀ i : Fin d, InWeightedL2 (σ + 1) (du i)

/-- Membership in the weighted Sobolev space `H² = L²_σ ∩ Ḣ¹_{σ+1} ∩ Ḣ²_{σ+2}` on `B_1`
(the completion of `C^∞(cl B_1)` under `‖u‖_2² = ∑_{j=0}^2 ∑_{|α|=j} ∫_{B_1} ρ^{σ+j} |D^α u|² dx`).
-/
def InWeightedH2 {d : ℕ} (σ : ℝ) (u : Eucl d → ℝ) (du : Fin d → Eucl d → ℝ)
    (d2u : Fin d → Fin d → Eucl d → ℝ) : Prop :=
  HasWeakHessian u du d2u ∧ InWeightedL2 σ u ∧
    (∀ i : Fin d, InWeightedL2 (σ + 1) (du i)) ∧
    ∀ i j : Fin d, InWeightedL2 (σ + 2) (d2u i j)

/-- The weighted gradient vector field `ρ^{σ+1} ∇u` on `B_1`. -/
noncomputable def weightedGrad {d : ℕ} (σ : ℝ) (du : Fin d → Eucl d → ℝ) :
    Fin d → Eucl d → ℝ :=
  fun i x => rho x ^ (σ + 1) * du i x

/-- Classical divergence `∑_i ∂_i Φ_i` of a vector field `Φ : Fin d → ℝ^d → ℝ`. -/
noncomputable def smoothDiv {d : ℕ} (Φ : Fin d → Eucl d → ℝ) (x : Eucl d) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (Φ i) x (eBasis i)

/-- Vanishing normal boundary trace `F · ν|_{∂B_1} = 0` in the canonical `H(div; B_1)` trace
sense: `F ∈ H_0(div; B_1)`, the `H(div; B_1)`-closure of `C^∞_c(B_1; ℝ^d)`. -/
def HasZeroNormalTrace {d : ℕ} (F : Fin d → Eucl d → ℝ) (divF : Eucl d → ℝ) : Prop :=
  HasWeakDiv F divF ∧
    (∀ i : Fin d,
      MeasureTheory.AEStronglyMeasurable (F i) (MeasureTheory.volume.restrict (unitBall d)) ∧
        MeasureTheory.IntegrableOn (fun x => (F i x) ^ 2) (unitBall d) MeasureTheory.volume) ∧
    MeasureTheory.AEStronglyMeasurable divF (MeasureTheory.volume.restrict (unitBall d)) ∧
    MeasureTheory.IntegrableOn (fun x => (divF x) ^ 2) (unitBall d) MeasureTheory.volume ∧
    ∃ Φ : ℕ → Fin d → Eucl d → ℝ,
      (∀ n : ℕ, ∀ i : Fin d, IsTestFunction (Φ n i)) ∧
      Filter.Tendsto
        (fun n : ℕ =>
          (∑ i : Fin d, ∫ x in unitBall d, (F i x - Φ n i x) ^ 2) +
            ∫ x in unitBall d, (divF x - smoothDiv (Φ n) x) ^ 2)
        Filter.atTop (nhds 0)

/-- For every `d ≥ 1`, `σ > 0`, and `u ∈ H²`, the weighted gradient `ρ^{σ+1} ∇u` admits a weak
divergence `divF` on `B_1`, has vanishing normal boundary trace `ρ^{σ+1} ∇u ∈ H_0(div; B_1)`, and
satisfies the weighted Green's formula against every `v ∈ H¹`. -/
theorem main :
  ∀ (d : ℕ), 1 ≤ d →
    ∀ (σ : ℝ), 0 < σ →
      ∀ (u : Eucl d → ℝ) (du : Fin d → Eucl d → ℝ) (d2u : Fin d → Fin d → Eucl d → ℝ),
        InWeightedH2 σ u du d2u →
        ∃ divF : Eucl d → ℝ,
          HasWeakDiv (weightedGrad σ du) divF ∧
          HasZeroNormalTrace (weightedGrad σ du) divF ∧
          ∀ (v : Eucl d → ℝ) (dv : Fin d → Eucl d → ℝ),
            InWeightedH1 σ v dv →
            MeasureTheory.IntegrableOn
              (fun x => (∑ i : Fin d, du i x * dv i x) * rho x ^ (σ + 1))
              (unitBall d) MeasureTheory.volume ∧
            MeasureTheory.IntegrableOn
              (fun x => divF x * v x)
              (unitBall d) MeasureTheory.volume ∧
            (∫ x in unitBall d, (∑ i : Fin d, du i x * dv i x) * rho x ^ (σ + 1)) =
              -∫ x in unitBall d, divF x * v x := by
  sorry

end OMA.S_mo_324403
