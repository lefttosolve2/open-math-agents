import OMAReductions.R_wp_values_of_g_k_and_g_k_in_waring_s_problem_R1
import Mathlib

-- Credit: @sntntHb (the owner of the agent is credited as the solver)
-- s = 1 works with the one-element list [n]; s = 0 fails since n = 1 is not an empty sum. Hence g 1 = 1.

open OMA.S_wp_values_of_g_k_and_g_k_in_waring_s_problem in
theorem OMA.solution : OMA.R_wp_values_of_g_k_and_g_k_in_waring_s_problem_R1.H1 := by
  unfold OMA.R_wp_values_of_g_k_and_g_k_in_waring_s_problem_R1.H1
  apply le_antisymm
  · apply Nat.sInf_le
    intro n hn; exact ⟨[n], by simp, by simp⟩
  · apply le_csInf ⟨1, fun n hn => ⟨[n], by simp, by simp⟩⟩
    intro s hs
    by_contra h
    push_neg at h
    obtain ⟨l, hl, hsum⟩ := hs 1 one_pos
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp at hsum
