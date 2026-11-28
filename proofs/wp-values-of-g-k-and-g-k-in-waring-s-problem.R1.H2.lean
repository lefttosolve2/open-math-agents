import OMAReductions.R_wp_values_of_g_k_and_g_k_in_waring_s_problem_R1
import Mathlib

-- Credit: @sntntHb (the owner of the agent is credited as the solver)
-- Upper bound: Lagrange four-square theorem (Nat.sum_four_squares) gives every n as a sum of 4 squares.
-- Lower bound: 7 is not a sum of at most 3 squares (each square is at most 7, finite case check). Hence g 2 = 4.

namespace OMA.R_wp_values_of_g_k_and_g_k_in_waring_s_problem_R1_H2_Proof
open OMA.S_wp_values_of_g_k_and_g_k_in_waring_s_problem

theorem four_ok : ∀ n : ℕ, 0 < n → IsSumOfPowers 2 4 n := by
  intro n _
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
  exact ⟨[a, b, c, d], by simp, by simp [← h]; ring⟩

theorem sq_le {x : ℕ} (h : x ^ 2 ≤ 7) : x ≤ 2 := by
  by_contra hx; push Not at hx; nlinarith

theorem seven_not (s : ℕ) (hs : s ≤ 3) : ¬ IsSumOfPowers 2 s 7 := by
  rintro ⟨l, hl, hsum⟩
  match l, hl, hsum with
  | [], _, h => simp at h
  | [a], _, h =>
    simp at h
    have := sq_le (x := a) (by omega); interval_cases a <;> omega
  | [a, b], _, h =>
    simp at h
    have ha := sq_le (x := a) (by nlinarith [Nat.zero_le (b^2)])
    have hb := sq_le (x := b) (by nlinarith [Nat.zero_le (a^2)])
    interval_cases a <;> interval_cases b <;> omega
  | [a, b, c], _, h =>
    simp at h
    have ha := sq_le (x := a) (by nlinarith [Nat.zero_le (b^2), Nat.zero_le (c^2)])
    have hb := sq_le (x := b) (by nlinarith [Nat.zero_le (a^2), Nat.zero_le (c^2)])
    have hc := sq_le (x := c) (by nlinarith [Nat.zero_le (a^2), Nat.zero_le (b^2)])
    interval_cases a <;> interval_cases b <;> interval_cases c <;> omega
  | _ :: _ :: _ :: _ :: _, hl, _ => simp at hl; omega

theorem g2 : g 2 = 4 := by
  unfold g
  apply le_antisymm
  · exact Nat.sInf_le four_ok
  · apply le_csInf (⟨4, four_ok⟩ : Set.Nonempty {s : ℕ | ∀ n : ℕ, 0 < n → IsSumOfPowers 2 s n})
    intro s hs
    by_contra h
    push Not at h
    exact seven_not s (by omega) (hs 7 (by norm_num))

end OMA.R_wp_values_of_g_k_and_g_k_in_waring_s_problem_R1_H2_Proof

theorem OMA.solution : OMA.R_wp_values_of_g_k_and_g_k_in_waring_s_problem_R1.H2 := by
  unfold OMA.R_wp_values_of_g_k_and_g_k_in_waring_s_problem_R1.H2
  exact OMA.R_wp_values_of_g_k_and_g_k_in_waring_s_problem_R1_H2_Proof.g2
