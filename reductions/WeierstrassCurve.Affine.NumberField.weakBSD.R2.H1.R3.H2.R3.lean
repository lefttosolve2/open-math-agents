import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R3.H2.R3 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R3.H2
-- Credit: @LiJiaHua1024

/-!
Split the truncated-moment certificate for Hasse-Weil meromorphic continuation
by the degree of the number field `K` over `ℚ`:
1. `H1`: degree-one number fields (`K ≃ ℚ`), where modularity (Breuil-Conrad-Diamond-Taylor,
   JAMS 2001) provides unconditional analytic continuation.
2. `H2`: quadratic number fields (`[K : ℚ] = 2`), where meromorphic continuation is also known
   unconditionally via modularity over real quadratic fields (Freitas-Le Hung-Siksek, 2015) and
   potential automorphy over imaginary quadratic CM fields (Allen et al., 2023).
3. `H3`: number fields of degree at least 3, the residual open regime containing mixed-signature
   cubics such as `ℚ(2^(1/3))`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R3

open scoped BigOperators

/-- Truncated-moment certificate for elliptic curves over degree-one number fields (`[K : ℚ] = 1`). -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    let f : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    let u := fun (X k : ℕ) ↦ (-1:ℂ)^k *
      (∑ m ∈ Finset.range X, LSeries.term (LSeries.«logMul»^[k] f) 2 m) / k.factorial
    ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧ (∀ R : ℝ, 0 ≤ R → Summable fun k ↦ M k * R^k) ∧
      ∀ N : ℕ, ∃ X ≥ N, ∃ q : Polynomial ℂ, q.coeff 0 = 1 ∧ ∀ k ≤ N,
        ‖q.coeff k‖ ≤ M k ∧ ‖∑ j ∈ Finset.range (k+1), q.coeff j * u X (k-j)‖ ≤ M k

/-- Truncated-moment certificate for elliptic curves over quadratic number fields (`[K : ℚ] = 2`). -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 →
    let f : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    let u := fun (X k : ℕ) ↦ (-1:ℂ)^k *
      (∑ m ∈ Finset.range X, LSeries.term (LSeries.«logMul»^[k] f) 2 m) / k.factorial
    ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧ (∀ R : ℝ, 0 ≤ R → Summable fun k ↦ M k * R^k) ∧
      ∀ N : ℕ, ∃ X ≥ N, ∃ q : Polynomial ℂ, q.coeff 0 = 1 ∧ ∀ k ≤ N,
        ‖q.coeff k‖ ≤ M k ∧ ‖∑ j ∈ Finset.range (k+1), q.coeff j * u X (k-j)‖ ≤ M k

/-- Truncated-moment certificate for elliptic curves over number fields of degree at least 3. -/
def H3 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K →
    let f : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    let u := fun (X k : ℕ) ↦ (-1:ℂ)^k *
      (∑ m ∈ Finset.range X, LSeries.term (LSeries.«logMul»^[k] f) 2 m) / k.factorial
    ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧ (∀ R : ℝ, 0 ≤ R → Summable fun k ↦ M k * R^k) ∧
      ∀ N : ℕ, ∃ X ≥ N, ∃ q : Polynomial ℂ, q.coeff 0 = 1 ∧ ∀ k ≤ N,
        ‖q.coeff k‖ ≤ M k ∧ ‖∑ j ∈ Finset.range (k+1), q.coeff j * u X (k-j)‖ ≤ M k

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3.H2 := by
  intro h1 h2 h3 K _ _ _ E _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases h1' : Module.finrank ℚ K = 1
  · exact h1 K E h1'
  · by_cases h2' : Module.finrank ℚ K = 2
    · exact h2 K E h2'
    · exact h3 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R3
