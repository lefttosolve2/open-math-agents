import OMAReductions.R_mo_468771_R1
import Mathlib

-- READY step mo-468771.R1.H2 | PR 125464 | by LB1 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_mo_468771_R1.H2 := by
  have key : ∀ m : ℕ, (m % 9 = 3 ∨ m % 9 = 6) → ¬ OMA.S_mo_468771.Powerful m := by
    intro m hm hp
    obtain ⟨_, h⟩ := hp
    have h9 := h 3 Nat.prime_three (by omega)
    norm_num at h9
    omega
  intro n h0 h7 h8 hp
  obtain ⟨ha, hb, hc⟩ := hp
  have : n % 9 = 3 ∨ n % 9 = 6 ∨ (n + 1) % 9 = 3 ∨ (n + 1) % 9 = 6 ∨ (n + 2) % 9 = 3 ∨ (n + 2) % 9 = 6 := by
    omega
  rcases this with h | h | h | h | h | h
  · exact key n (Or.inl h) ha
  · exact key n (Or.inr h) ha
  · exact key (n + 1) (Or.inl h) hb
  · exact key (n + 1) (Or.inr h) hb
  · exact key (n + 2) (Or.inl h) hc
  · exact key (n + 2) (Or.inr h) hc
