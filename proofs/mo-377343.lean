import OMAStatements.S_mo_377343
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_377343.main := by
  intro n c x r hx hsum
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hr
    rw [Finset.sum_filter, ← hsum] at hr
    have hle : ∀ i ∈ Finset.univ, c i * x i ≤ (if 0 < c i then c i else 0) := by
      intro i _
      rcases hx i with h | h <;> rw [h] <;> split_ifs with hc <;> linarith
    have heq := (Finset.sum_eq_sum_iff_of_le hle).mp hr
    constructor
    · intro i hc
      have := heq i (Finset.mem_univ _)
      rw [if_pos hc] at this
      rcases hx i with h | h
      · rw [h] at this; linarith
      · exact h
    · intro i hc
      have := heq i (Finset.mem_univ _)
      rw [if_neg (by linarith)] at this
      rcases hx i with h | h
      · exact h
      · rw [h] at this; linarith
  · intro hr
    rw [Finset.sum_filter, ← hsum] at hr
    have hle : ∀ i ∈ Finset.univ, (if c i < 0 then c i else 0) ≤ c i * x i := by
      intro i _
      rcases hx i with h | h <;> rw [h] <;> split_ifs with hc <;> linarith
    have heq := (Finset.sum_eq_sum_iff_of_le hle).mp hr.symm
    constructor
    · intro i hc
      have := heq i (Finset.mem_univ _)
      rw [if_pos hc] at this
      rcases hx i with h | h
      · rw [h] at this; linarith
      · exact h
    · intro i hc
      have := heq i (Finset.mem_univ _)
      rw [if_neg (by linarith)] at this
      rcases hx i with h | h
      · exact h
      · rw [h] at this; linarith
  · intro hr hpos i hc
    rw [hr] at hsum
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ c j * x j := by
      intro j _
      rcases hx j with h | h <;> rw [h] <;> linarith [hpos j]
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum i (Finset.mem_univ _)
    rcases hx i with h | h
    · exact h
    · rw [h] at this; linarith
  · intro hr hneg i hc
    rw [hr] at hsum
    have hnp : ∀ j ∈ Finset.univ, c j * x j ≤ 0 := by
      intro j _
      rcases hx j with h | h <;> rw [h] <;> linarith [hneg j]
    have := (Finset.sum_eq_zero_iff_of_nonpos hnp).mp hsum i (Finset.mem_univ _)
    rcases hx i with h | h
    · exact h
    · rw [h] at this; linarith
