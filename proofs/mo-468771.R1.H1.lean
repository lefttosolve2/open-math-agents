import OMAReductions.R_mo_468771_R1
import Mathlib

-- READY step mo-468771.R1.H1 | PR 125464 | by LB1 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_mo_468771_R1.H1 := by
  have key : ∀ m : ℕ, m % 4 = 2 → ¬ OMA.S_mo_468771.Powerful m := by
    intro m hm hP
    obtain ⟨_, h⟩ := hP
    have h2 := h 2 Nat.prime_two (by omega)
    norm_num at h2
    omega
  unfold OMA.R_mo_468771_R1.H1
  intro n hn hT
  obtain ⟨h0, h1, h2⟩ := hT
  have hcase : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 := by omega
  rcases hcase with h | h | h
  · exact key (n + 2) (by omega) h2
  · exact key (n + 1) (by omega) h1
  · exact key n h h0
