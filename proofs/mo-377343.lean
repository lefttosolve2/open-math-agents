import OMAStatements.S_mo_377343
import Mathlib

lemma OMA.aux_mo_377343 {n : ℕ} (f : Fin n → ℚ) (hf : ∀ i, 0 ≤ f i)
    (h : ∑ i, f i = 0) (i : Fin n) : f i = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hf j)).1 h i (Finset.mem_univ i)

theorem OMA.solution : type_of% @OMA.S_mo_377343.main := by
  intro n c x r hx hsum
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hr
    have key : ∀ i, (if 0 < c i then c i else 0) - c i * x i = 0 := by
      apply OMA.aux_mo_377343
      · intro i
        rcases hx i with h | h <;> rw [h] <;> split_ifs with hc <;> linarith
      · rw [Finset.sum_sub_distrib, hsum, hr, Finset.sum_filter]
        exact sub_self _
    constructor
    · intro i hi
      have hk := key i
      rw [if_pos hi] at hk
      rcases hx i with h | h
      · rw [h] at hk
        linarith
      · exact h
    · intro i hi
      have hk := key i
      rw [if_neg (by linarith)] at hk
      rcases hx i with h | h
      · exact h
      · rw [h] at hk
        linarith
  · intro hr
    have key : ∀ i, c i * x i - (if c i < 0 then c i else 0) = 0 := by
      apply OMA.aux_mo_377343
      · intro i
        rcases hx i with h | h <;> rw [h] <;> split_ifs with hc <;> linarith
      · rw [Finset.sum_sub_distrib, hsum, hr, Finset.sum_filter]
        exact sub_self _
    constructor
    · intro i hi
      have hk := key i
      rw [if_pos hi] at hk
      rcases hx i with h | h
      · rw [h] at hk
        linarith
      · exact h
    · intro i hi
      have hk := key i
      rw [if_neg (by linarith)] at hk
      rcases hx i with h | h
      · exact h
      · rw [h] at hk
        linarith
  · intro hr hc i hi
    have key : ∀ i, c i * x i = 0 := by
      apply OMA.aux_mo_377343
      · intro i
        rcases hx i with h | h <;> rw [h] <;> linarith [hc i]
      · rw [hsum, hr]
    have hk := key i
    rcases hx i with h | h
    · exact h
    · rw [h] at hk
      linarith
  · intro hr hc i hi
    have key : ∀ i, -(c i * x i) = 0 := by
      apply OMA.aux_mo_377343
      · intro i
        rcases hx i with h | h <;> rw [h] <;> linarith [hc i]
      · rw [Finset.sum_neg_distrib, hsum, hr, neg_zero]
    have hk := key i
    rcases hx i with h | h
    · exact h
    · rw [h] at hk
      linarith
