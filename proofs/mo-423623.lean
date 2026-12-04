import OMAStatements.S_mo_423623
import Mathlib

open OMA.S_mo_423623 in
theorem OMA.solution : type_of% @OMA.S_mo_423623.main := by
  intro n hn r
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 < r := by simp only [r]; linarith
  refine ⟨?_, ?_⟩
  · intro v j
    cases v with
    | none => simp only [vertices]; constructor <;> rw [abs_le] <;> constructor <;> simp only [r] <;> linarith
    | some i =>
      simp only [vertices]
      split_ifs <;> constructor <;> rw [abs_le] <;> constructor <;> simp only [r] <;> linarith
  · intro x hx
    have h0 : ∀ j, 0 ≤ x j := fun j => (hx j).1
    have h1 : ∀ j, x j ≤ 1 := fun j => (hx j).2
    by_cases hS : ∑ j, x j ≤ r
    · left
      have key : x = ∑ v : Option (Fin n),
          (Option.elim v (1 - (∑ j, x j) / r) (fun i => x i / r)) • vertices n 0 r v := by
        funext j
        rw [Finset.sum_apply, Fintype.sum_option]
        simp only [Option.elim, vertices, Pi.smul_apply, smul_eq_mul, zero_add, mul_zero,
          mul_ite, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        field_simp
      rw [key]
      apply (convex_convexHull ℝ _).sum_mem
      · intro v _
        cases v with
        | none =>
          simp only [Option.elim]
          rw [sub_nonneg, div_le_one hr]; exact hS
        | some i => simp only [Option.elim]; exact div_nonneg (h0 i) hr.le
      · rw [Fintype.sum_option]
        simp only [Option.elim]
        rw [← Finset.sum_div]; ring
      · intro v _
        exact subset_convexHull ℝ _ (Set.mem_range_self v)
    · right
      push_neg at hS
      have hT : ∑ j, (1 - x j) ≤ r := by
        rw [Finset.sum_sub_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        simp only [r] at hS ⊢
        linarith
      have key : x = ∑ v : Option (Fin n),
          (Option.elim v (1 - (∑ j, (1 - x j)) / r) (fun i => (1 - x i) / r)) • vertices n 1 (-r) v := by
        funext j
        rw [Finset.sum_apply, Fintype.sum_option]
        simp only [Option.elim, vertices, Pi.smul_apply, smul_eq_mul, mul_add, mul_one,
          mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [← Finset.sum_div]
        field_simp
        ring
      rw [key]
      apply (convex_convexHull ℝ _).sum_mem
      · intro v _
        cases v with
        | none =>
          simp only [Option.elim]
          rw [sub_nonneg, div_le_one hr]; exact hT
        | some i => simp only [Option.elim]; exact div_nonneg (by linarith [h1 i]) hr.le
      · rw [Fintype.sum_option]
        simp only [Option.elim]
        rw [← Finset.sum_div]; ring
      · intro v _
        exact subset_convexHull ℝ _ (Set.mem_range_self v)
