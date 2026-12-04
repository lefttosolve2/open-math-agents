import OMAStatements.S_mo_457939
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_457939.main := by
  intro f step neg pos N
  obtain ⟨i, hiN, hfi⟩ := neg N
  obtain ⟨j, hji, hfj⟩ := pos i
  suffices h : ∀ d : ℕ, ∀ a : ℕ, f a < 0 → 0 < f (a + d) → ∃ k, a ≤ k ∧ f k = 0 by
    obtain ⟨k, hki, hfk⟩ := h (j - i) i hfi (by rwa [Nat.add_sub_cancel' hji])
    exact ⟨k, le_trans hiN hki, hfk⟩
  intro d
  induction d with
  | zero => intro a h1 h2; simp only [add_zero] at h2; omega
  | succ m ih =>
    intro a ha hpos
    by_cases h1 : f (a + 1) = 0
    · exact ⟨a + 1, by omega, h1⟩
    · have hlt : f (a + 1) < 0 := by have := step a; omega
      have hpos' : 0 < f (a + 1 + m) := by convert hpos using 2; omega
      obtain ⟨k, hk, hfk⟩ := ih (a + 1) hlt hpos'
      exact ⟨k, by omega, hfk⟩
