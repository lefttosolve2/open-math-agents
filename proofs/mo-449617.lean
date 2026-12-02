import OMAStatements.S_mo_449617
import Mathlib

open OMA.S_mo_449617 in
theorem OMA.solution : type_of% @OMA.S_mo_449617.main := by
  intro n m hn hm
  refine ⟨Formula.imp (Formula.imp (Formula.var ⟨0, by omega⟩) Formula.bot) Formula.bot,
    fun t w => w.1 ≤ n - 3 ∨ (w.1 = n - 2 ∧ w.2.testBit t.val = true), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hv
    have hmem : ((n - 1, 0) : ℕ × ℕ) ∈ lanternSet n m := by
      simp [lanternSet]
    have h := hv (fun _ _ => False) (by intro a w _ w' _ _ h; exact h) _ hmem
    simp only [forces] at h
    exact h _ hmem (Or.inl rfl) (fun w' _ _ h' => h') 
  · intro a w _ w' _ hle hv
    rcases hle with h | h
    · subst h; exact hv
    · left; rcases hv with h1 | ⟨h1, _⟩ <;> omega
  · intro x y hx hy hxy
    have hx' : x < 2 ^ m := by have := Nat.one_le_two_pow (n := m); omega
    have hy' : y < 2 ^ m := by have := Nat.one_le_two_pow (n := m); omega
    have : ∃ i, x.testBit i ≠ y.testBit i := by
      by_contra hc
      push_neg at hc
      exact hxy (Nat.eq_of_testBit_eq hc)
    obtain ⟨i, hi⟩ := this
    have him : i < m := by
      by_contra hc
      push_neg at hc
      have h1 : x.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hx' (Nat.pow_le_pow_right (by norm_num) hc))
      have h2 : y.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hy' (Nat.pow_le_pow_right (by norm_num) hc))
      exact hi (h1.trans h2.symm)
    refine ⟨⟨i, him⟩, ?_⟩
    have hlt : ¬ (n - 2 ≤ n - 3) := by omega
    simp only [hlt, false_or, true_and]
    cases hx2 : x.testBit i <;> cases hy2 : y.testBit i <;> simp_all
  · intro i j _ hi t
    exact Or.inl hi
  · intro t h
    rcases h with h | ⟨h, _⟩ <;> simp at h <;> omega
  · intro w _
    simp only [forces]
    intro w' hw' _ h
    by_cases h0 : w'.1 = 0
    · exact h w' hw' (Or.inl rfl) (Or.inl (by omega))
    · have hmem : ((0, 0) : ℕ × ℕ) ∈ lanternSet n m := by
        simp [lanternSet]
      exact h (0, 0) hmem (Or.inr (by simp; omega)) (Or.inl (by simp))
