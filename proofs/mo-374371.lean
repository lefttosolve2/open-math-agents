import OMAStatements.S_mo_374371
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_374371.main := by
  intro n x
  constructor
  · intro h i
    by_contra hneg
    push Not at hneg
    set s := (Finset.univ : Finset (Fin n)).val.map x with hs
    have hcard : Multiset.card s = n := by simp [hs]
    have hid := Multiset.prod_X_add_C_eq_sum_esymm s
    have he := congrArg (Polynomial.eval (-x i)) hid
    rw [Polynomial.eval_multiset_prod, Polynomial.eval_finset_sum] at he
    have hl : (Multiset.map (Polynomial.eval (-x i)) (s.map fun r => X + C r)).prod = 0 := by
      apply Multiset.prod_eq_zero
      rw [Multiset.map_map, Multiset.mem_map]
      refine ⟨x i, ?_, by simp⟩
      rw [hs]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)
    rw [hl] at he
    have ht : 0 < -x i := by linarith
    have hterm : ∀ j ∈ Finset.range (Multiset.card s + 1),
        0 ≤ Polynomial.eval (-x i) (C (s.esymm j) * X ^ (Multiset.card s - j)) := by
      intro j hj
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp [Multiset.esymm, Multiset.powersetCard_zero_left]
        positivity
      · have hjn : j ≤ n := by rw [Finset.mem_range, hcard] at hj; omega
        exact mul_nonneg (h j hj0 hjn) (pow_nonneg ht.le _)
    have h0 : 0 < Polynomial.eval (-x i) (C (s.esymm 0) * X ^ (Multiset.card s - 0)) := by
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      simp [Multiset.esymm, Multiset.powersetCard_zero_left]
      positivity
    have : 0 < ∑ j ∈ Finset.range (Multiset.card s + 1),
        Polynomial.eval (-x i) (C (s.esymm j) * X ^ (Multiset.card s - j)) := by
      calc (0 : ℝ) < Polynomial.eval (-x i) (C (s.esymm 0) * X ^ (Multiset.card s - 0)) := h0
        _ ≤ _ := Finset.single_le_sum hterm (by simp)
    linarith
  · intro h j _ _
    unfold Multiset.esymm
    apply Multiset.sum_nonneg
    intro a ha
    rw [Multiset.mem_map] at ha
    obtain ⟨t, ht, rfl⟩ := ha
    apply Multiset.prod_nonneg
    intro b hb
    have hb' := Multiset.mem_of_le (Multiset.mem_powersetCard.1 ht).1 hb
    rw [Multiset.mem_map] at hb'
    obtain ⟨k, _, rfl⟩ := hb'
    exact h k
