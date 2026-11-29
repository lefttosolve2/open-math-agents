import OMAStatements.S_mo_101234
import Mathlib

/-!
# mo-101234: Perron-vector coordinate ratios are convex combinations of row ratios

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/101234

Proof. (1) Take `w k = A j k * v k / (ρ * v j)`. The eigen-equation in row `j` gives
`∑ w = 1`, and in row `i` gives `∑ w k * (A i k / A j k) = (A v) i / (ρ * v j) = v i / v j`.
(2) Rank one: `A = v uᵀ` with `v = (1, T)`, `u = (ρ/2, ρ/(2T))`, so `u ⬝ v = ρ`,
hence `A v = ρ v` and `A * A = ρ A`.
-/

open scoped Matrix

namespace OMA.P101234

lemma part1 (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (ρ : ℝ)
    (hA : ∀ i j, 0 < A i j) (hv : ∀ i, 0 < v i) (hρ : 0 < ρ) (h : A *ᵥ v = ρ • v)
    (i j : Fin n) : ∃ w : Fin n → ℝ, (∀ k, 0 < w k) ∧ (∑ k, w k) = 1 ∧
      v i / v j = ∑ k, w k * (A i k / A j k) := by
  have hrow : ∀ i, ∑ k, A i k * v k = ρ * v i := by
    intro i
    have := congrFun h i
    simpa [Matrix.mulVec, dotProduct] using this
  have hvj := hv j
  have hd : 0 < ρ * v j := mul_pos hρ hvj
  refine ⟨fun k => A j k * v k / (ρ * v j), fun k => ?_, ?_, ?_⟩
  · exact div_pos (mul_pos (hA j k) (hv k)) hd
  · rw [← Finset.sum_div, hrow j]
    exact div_self hd.ne'
  · have e : ∀ k, A j k * v k / (ρ * v j) * (A i k / A j k) = A i k * v k / (ρ * v j) := by
      intro k
      have := (hA j k).ne'
      field_simp
    simp only [e]
    rw [← Finset.sum_div, hrow i]
    field_simp

lemma part2 (ρ T : ℝ) (hρ : 0 < ρ) (hT : 1 ≤ T) :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ),
      (∀ i j, 0 < A i j) ∧ (∀ i, 0 < v i) ∧ A *ᵥ v = ρ • v ∧
      A * A = ρ • A ∧ v 0 = 1 ∧ v 1 = T := by
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
  refine ⟨!![ρ / 2, ρ / (2 * T); T * ρ / 2, ρ / 2], ![1, T], ?_, ?_, ?_, ?_, rfl, rfl⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp <;> positivity
  · intro i
    fin_cases i <;> simp <;> positivity
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

end OMA.P101234

theorem OMA.solution : type_of% @OMA.S_mo_101234.main :=
  ⟨OMA.P101234.part1, OMA.P101234.part2⟩
