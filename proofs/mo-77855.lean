import OMAStatements.S_mo_77855
import Mathlib

/-!
The rank fold dominates `rank j + 1` for every member `j`, and a member `j` of `x` satisfies
`j < x`; this gives strict monotonicity. A set of rank at most `r + 1` has all its members
below `rankBound r`, so all its bits are below that position and it is below
`2 ^ rankBound r`. Replacement over a set codomain is an induction on the codomain bound.
Excluded middle holds classically, and Scott's trick works classically: a minimal-rank
preimage exists by `Nat.find`, and every element of a fiber of the Scott subclass has rank
at most the rank of one fixed preimage, hence is bounded by `rankBound`. The Kripke model:
`A false = {1}`, `A true = {0, 1}`, constant map; `0` has smaller rank than `1`.
-/

open OMA.S_mo_77855 in
theorem OMA.solution : type_of% @OMA.S_mo_77855.main := by
  classical
  have auxA : ∀ x k, ∀ (r : (j : ℕ) → j < k → ℕ) (j : ℕ) (hj : j < k),
      memHF j x = true → r j hj + 1 ≤ rankHFAux x k r := by
    intro x k
    induction k with
    | zero => intro r j hj; exact absurd hj (Nat.not_lt_zero _)
    | succ k ih =>
      intro r j hj hm
      simp only [rankHFAux]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hlt | heq
      · have := ih (fun i hi => r i (Nat.lt_succ_of_lt hi)) j hlt hm
        by_cases hk : memHF k x = true
        · rw [if_pos hk]
          exact le_trans this (Nat.le_max_left _ _)
        · rw [if_neg hk]
          exact this
      · subst heq
        rw [if_pos hm]
        exact Nat.le_max_right _ _
  have hmono : ∀ y x : ℕ, memHF y x = true → rankHF y < rankHF x := by
    intro y x h
    have hyx : y < x := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.ge_two_pow_of_testBit h)
    have := auxA x x (fun j _ => rankHF j) y hyx h
    have e : rankHF x = rankHFAux x x (fun j _ => rankHF j) := by rw [rankHF]
    rw [e]
    exact this
  have hbound : ∀ r x : ℕ, rankHF x ≤ r → x < rankBound r := by
    intro r
    induction r with
    | zero =>
      intro x hx
      show x < 2 ^ 0
      apply Nat.lt_pow_two_of_testBit
      intro i _
      rcases Bool.eq_false_or_eq_true (x.testBit i) with h | h
      · have := hmono i x h
        omega
      · exact h
    | succ r ih =>
      intro x hx
      show x < 2 ^ rankBound r
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      rcases Bool.eq_false_or_eq_true (x.testBit i) with h | h
      · have h1 := hmono i x h
        have h2 := ih i (by omega)
        omega
      · exact h
  refine ⟨⟨hmono, hbound⟩, ?_, ?_, ?_, ?_⟩
  · intro bSet C f hC
    constructor
    · rintro ⟨N, hN⟩ b _
      exact ⟨N, fun a ha => hN a ha.1⟩
    · intro h
      have step : ∀ n, ∃ N, ∀ a, C a → f a < n → a < N := by
        intro n
        induction n with
        | zero => exact ⟨0, fun _ _ h0 => absurd h0 (Nat.not_lt_zero _)⟩
        | succ n ih =>
          obtain ⟨N, hN⟩ := ih
          by_cases hn : memHF n bSet = true
          · obtain ⟨N', hN'⟩ := h n hn
            refine ⟨max N N', fun a ha hlt => ?_⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hlt) with hl | he
            · exact lt_of_lt_of_le (hN a ha hl) (le_max_left _ _)
            · exact lt_of_lt_of_le (hN' a ⟨ha, he⟩) (le_max_right _ _)
          · refine ⟨N, fun a ha hlt => ?_⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hlt) with hl | he
            · exact hN a ha hl
            · exact absurd (he ▸ hC a ha : memHF n bSet = true) hn
      obtain ⟨N, hN⟩ := step bSet
      exact ⟨N, fun a ha =>
        hN a ha (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.ge_two_pow_of_testBit (hC a ha)))⟩
  · constructor
    · intro _ A B f hsurj
      constructor
      · intro b hb
        obtain ⟨a0, ha0, hfa0⟩ := hsurj b hb
        have hex : ∃ r, ∃ a, A a ∧ f a = b ∧ rankHF a = r := ⟨_, a0, ha0, hfa0, rfl⟩
        obtain ⟨a, ha, hfa, hra⟩ := Nat.find_spec hex
        refine ⟨a, ⟨ha, fun a' ha' hfa' => ?_⟩, hfa⟩
        rw [hra]
        exact Nat.find_min' hex ⟨a', ha', hfa'.trans hfa, rfl⟩
      · intro b hb
        obtain ⟨a0, ha0, hfa0⟩ := hsurj b hb
        exact ⟨rankBound (rankHF a0), fun a ha =>
          hbound _ a (ha.1.2 a0 ha0 (hfa0.trans ha.2.symm))⟩
    · intro _ P
      exact Classical.em P
  · refine ⟨fun w a => (w = true ∧ a = 0) ∨ a = 1, fun _ b => b = 0, fun _ => 0,
      ?_, ?_, rfl, ?_⟩
    · intro w w' a hle h
      rcases h with ⟨hw, ha⟩ | ha
      · rcases hle with h1 | h1
        · rw [hw] at h1
          exact absurd h1 (by decide)
        · exact Or.inl ⟨h1, ha⟩
      · exact Or.inr ha
    · intro w b hb
      exact ⟨1, Or.inr rfl, hb.symm⟩
    · rintro a ⟨ha, hmin⟩
      rcases ha with ⟨h, _⟩ | rfl
      · exact absurd h (by decide)
      · have h1 := hmin true (Or.inl rfl) 0 (Or.inl ⟨rfl, rfl⟩) rfl
        have h2 := hmono 0 1 (by decide)
        omega
  · intro z h
    exact absurd (h (z - 1)) (by omega)
