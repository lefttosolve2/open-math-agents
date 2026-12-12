import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1_H2_R1_H2_R1
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
Complete the collocation matrix by adding one column for the other component
of the meridional force. A row relation would give too many meridional
equilibria of a signed collinear configuration.
-/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1_H2_R1_H2_R1_H2_R1

open scoped BigOperators Matrix

/-- Nonneutral collinear sources have fewer than the specified number of positive-height meridional equilibria. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (t c : Fin (2 * m) → ℝ), Function.Injective t →
    (∃ k, c k ≠ 0) → (∑ k, c k) ≠ 0 →
    ({v : ℝ × ℝ | 0 < v.2 ∧
      (∑ k, c k * (t k - v.1) / (Real.sqrt ((t k - v.1) ^ 2 + v.2)) ^ 3) = 0 ∧
      (∑ k, c k / (Real.sqrt ((t k - v.1) ^ 2 + v.2)) ^ 3) = 0}).encard < (m : ℕ∞)

/-- Neutral collinear sources have fewer than the specified number of positive-height meridional equilibria. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (t c : Fin (2 * m) → ℝ), Function.Injective t →
    (∃ k, c k ≠ 0) → (∑ k, c k) = 0 →
    ({v : ℝ × ℝ | 0 < v.2 ∧
      (∑ k, c k * (t k - v.1) / (Real.sqrt ((t k - v.1) ^ 2 + v.2)) ^ 3) = 0 ∧
      (∑ k, c k / (Real.sqrt ((t k - v.1) ^ 2 + v.2)) ^ 3) = 0}).encard < (m : ℕ∞)

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1_H2_R1_H2_R1.H2 := by
  classical
  intro hNonneutral hNeutral m hm p b hb hdistinct t ht c hEval
  let J := Fin m ⊕ Fin m
  have hCard : Fintype.card J = 2 * m := by
    simp [J, two_mul]
  let e := Fintype.equivFinOfCardEq hCard
  let D (s : ℝ) (j : Fin m) := (Real.sqrt ((s - p j) ^ 2 + b j)) ^ 3
  let M : Matrix J J ℝ := fun k =>
    Sum.elim (fun j => (t (e k) - p j) / D (t (e k)) j)
      (fun j => 1 / D (t (e k)) j)
  have hdet : M.det ≠ 0 := by
    intro hz
    obtain ⟨u, hu, hMu⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hz
    let a (k : Fin (2 * m)) := u (e.symm k)
    have hanonzero : ∃ k, a k ≠ 0 := by
      by_contra! hzero
      apply hu
      funext k
      simpa [a] using hzero (e k)
    have hPair (j : Fin m) :
        (∑ k, a k * (t k - p j) / (Real.sqrt ((t k - p j) ^ 2 + b j)) ^ 3) = 0 ∧
        (∑ k, a k / (Real.sqrt ((t k - p j) ^ 2 + b j)) ^ 3) = 0 := by
      constructor
      · have hl := congr_fun hMu (Sum.inl j)
        change (∑ k : J, u k * ((t (e k) - p j) / D (t (e k)) j)) = 0 at hl
        have hcomp := e.sum_comp (fun k => a k * ((t k - p j) / D (t k) j))
        simp only [a, e.symm_apply_apply] at hcomp
        rw [hcomp] at hl
        simpa only [D, mul_div_assoc] using hl
      · have hr := congr_fun hMu (Sum.inr j)
        change (∑ k : J, u k * (1 / D (t (e k)) j)) = 0 at hr
        have hcomp := e.sum_comp (fun k => a k * (1 / D (t k) j))
        simp only [a, e.symm_apply_apply] at hcomp
        rw [hcomp] at hr
        simpa only [D, ← mul_div_assoc, mul_one] using hr
    have hTooMany :
        ({v : ℝ × ℝ | 0 < v.2 ∧
          (∑ k, a k * (t k - v.1) / (Real.sqrt ((t k - v.1) ^ 2 + v.2)) ^ 3) = 0 ∧
          (∑ k, a k / (Real.sqrt ((t k - v.1) ^ 2 + v.2)) ^ 3) = 0}).encard < (m : ℕ∞) := by
      by_cases htotal : (∑ k, a k) = 0
      · exact hNeutral m hm t a ht hanonzero htotal
      · exact hNonneutral m hm t a ht hanonzero htotal
    have hsubset : Set.range (fun j => (p j, b j)) ⊆
      {v : ℝ × ℝ | 0 < v.2 ∧
        (∑ k, a k * (t k - v.1) / (Real.sqrt ((t k - v.1) ^ 2 + v.2)) ^ 3) = 0 ∧
        (∑ k, a k / (Real.sqrt ((t k - v.1) ^ 2 + v.2)) ^ 3) = 0} := by
      rintro _ ⟨j, rfl⟩
      exact ⟨hb j, hPair j⟩
    have hcount := hdistinct.encard_range.trans (Set.encard_le_encard hsubset)
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hcount
    exact (not_lt_of_ge hcount) hTooMany
  let v : J → ℝ := Sum.elim c (fun _ => 0)
  have hMv : M *ᵥ v = 0 := by
    funext k
    change (∑ j : Fin m ⊕ Fin m, M k j * v j) = 0
    rw [Fintype.sum_sum_type]
    change (∑ j : Fin m, ((t (e k) - p j) / D (t (e k)) j) * c j) +
      (∑ j : Fin m, (1 / D (t (e k)) j) * 0) = 0
    simp only [mul_zero, Finset.sum_const_zero, add_zero]
    simpa only [D, div_mul_eq_mul_div, mul_comm (t (e k) - p _)] using hEval (e k)
  have hv := Matrix.eq_zero_of_mulVec_eq_zero hdet hMv
  intro j
  exact congr_fun hv (Sum.inl j)

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1_H2_R1_H2_R1_H2_R1
