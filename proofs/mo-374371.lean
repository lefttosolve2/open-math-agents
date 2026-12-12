import OMAStatements.S_mo_374371
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_374371.main := by
  intro n x
  constructor
  · intro h i
    by_contra hneg
    push_neg at hneg
    set s : Multiset ℝ := Finset.univ.val.map x with hs
    have hcard : Multiset.card s = n := by simp [s]
    set t : ℝ := -x i with ht
    have htpos : 0 < t := by rw [ht]; linarith
    have key := congrArg (Polynomial.eval t) (Multiset.prod_X_add_C_eq_sum_esymm s)
    have hL : Polynomial.eval t (s.map fun r => X + C r).prod = 0 := by
      rw [Polynomial.eval_multiset_prod]
      apply Multiset.prod_eq_zero
      rw [Multiset.mem_map]
      refine ⟨X + C (x i), Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)), ?_⟩
      simp [ht]
    have hR : 0 < Polynomial.eval t (∑ j ∈ Finset.range (Multiset.card s + 1),
        (C (s.esymm j) * X ^ (Multiset.card s - j))) := by
      rw [Polynomial.eval_finset_sum]
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      rw [Finset.sum_range_succ']
      apply add_pos_of_nonneg_of_pos
      · apply Finset.sum_nonneg
        intro j hj
        rw [Finset.mem_range] at hj
        exact mul_nonneg (h (j+1) (by omega) (by omega)) (pow_nonneg htpos.le _)
      · simp [Multiset.esymm, Multiset.powersetCard_zero_left]
        positivity
    rw [key] at hL
    linarith
  · intro h j _ _
    unfold Multiset.esymm
    apply Multiset.sum_nonneg
    intro y hy
    rw [Multiset.mem_map] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    apply Multiset.prod_nonneg
    intro a ha
    have := Multiset.mem_of_le (Multiset.mem_powersetCard.mp hu).1 ha
    rw [Multiset.mem_map] at this
    obtain ⟨k, -, rfl⟩ := this
    exact h k
