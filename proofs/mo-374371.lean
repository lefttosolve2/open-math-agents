import OMAStatements.S_mo_374371
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_374371.main := by
  intro n x
  constructor
  · intro h i
    by_contra hneg
    push_neg at hneg
    have hc : Multiset.card (Finset.univ.val.map x) = n := by simp
    have h0 : ∀ j ∈ Finset.range (Multiset.card (Finset.univ.val.map x) + 1),
        0 ≤ (Finset.univ.val.map x).esymm j := by
      intro j hj
      rw [Finset.mem_range, hc] at hj
      rcases Nat.eq_zero_or_pos j with hj0 | hj0
      · subst hj0
        simp [Multiset.esymm]
      · exact h j hj0 (by omega)
    have key := congrArg (Polynomial.eval (-x i))
      (Multiset.prod_X_add_C_eq_sum_esymm (Finset.univ.val.map x))
    have hL : ((Finset.univ.val.map x).map fun r => X + C r).prod.eval (-x i) = 0 := by
      rw [Polynomial.eval_multiset_prod]
      apply Multiset.prod_eq_zero
      rw [Multiset.map_map, Multiset.mem_map]
      exact ⟨x i, Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, rfl⟩, by simp⟩
    have hR : 0 < (∑ j ∈ Finset.range (Multiset.card (Finset.univ.val.map x) + 1),
        (C ((Finset.univ.val.map x).esymm j) *
          X ^ (Multiset.card (Finset.univ.val.map x) - j))).eval (-x i) := by
      rw [Polynomial.eval_finset_sum]
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      apply Finset.sum_pos'
      · intro j hj
        exact mul_nonneg (h0 j hj) (pow_nonneg (by linarith) _)
      · refine ⟨0, Finset.mem_range.2 (Nat.succ_pos _), ?_⟩
        have : (Finset.univ.val.map x).esymm 0 = 1 := by simp [Multiset.esymm]
        rw [this, one_mul]
        exact pow_pos (by linarith) _
    rw [key] at hL
    linarith
  · intro h j _ _
    unfold Multiset.esymm
    apply Multiset.sum_nonneg
    intro y hy
    rw [Multiset.mem_map] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    apply Multiset.prod_nonneg
    intro z hz
    have hz' := Multiset.mem_of_le (Multiset.mem_powersetCard.1 ht).1 hz
    rw [Multiset.mem_map] at hz'
    obtain ⟨k, _, rfl⟩ := hz'
    exact h k
