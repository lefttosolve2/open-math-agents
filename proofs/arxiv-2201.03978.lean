import OMAStatements.S_arxiv_2201_03978
import Mathlib

open scoped RealInnerProductSpace
open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_03978.main := by
  intro X H G D _ _ _ _ _ _ _ _ velocity gradient divergence u transport force dualNorm k ν hk hν
    ε hε M hskew hdual hstep
  have hE : ∀ n ∈ range M,
      ‖velocity (u (n + 1)) - velocity (u n)‖ ^ 2 / 2 + k * ν * ‖gradient (u (n + 1))‖ ^ 2 +
        k / ε (n + 1) * ‖divergence (u (n + 1))‖ ^ 2 =
      k * force (n + 1) (u (n + 1)) -
        (‖velocity (u (n + 1))‖ ^ 2 / 2 - ‖velocity (u n)‖ ^ 2 / 2) := by
    intro n hn
    have hs := hstep n (mem_range.1 hn) (u (n + 1))
    rw [hskew, add_zero, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hs
    have hin : ⟪velocity (u (n + 1)) - velocity (u n), velocity (u (n + 1))⟫ =
        (‖velocity (u (n + 1))‖ ^ 2 - ‖velocity (u n)‖ ^ 2 +
          ‖velocity (u (n + 1)) - velocity (u n)‖ ^ 2) / 2 := by
      rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm]
      ring
    rw [hin] at hs
    have hεn := hε (n + 1)
    have hk' : k * force (n + 1) (u (n + 1)) =
        (‖velocity (u (n + 1))‖ ^ 2 - ‖velocity (u n)‖ ^ 2 +
          ‖velocity (u (n + 1)) - velocity (u n)‖ ^ 2) / 2 +
        k * ν * ‖gradient (u (n + 1))‖ ^ 2 +
        k / ε (n + 1) * ‖divergence (u (n + 1))‖ ^ 2 := by
      rw [← hs]
      field_simp
    linarith
  have tel := sum_range_sub (fun n => ‖velocity (u n)‖ ^ 2 / 2) M
  try simp only at tel
  have part1 : ‖velocity (u M)‖ ^ 2 / 2 +
      (∑ n ∈ range M, (‖velocity (u (n + 1)) - velocity (u n)‖ ^ 2 / 2 +
        k * ν * ‖gradient (u (n + 1))‖ ^ 2 +
        k / ε (n + 1) * ‖divergence (u (n + 1))‖ ^ 2)) =
      ‖velocity (u 0)‖ ^ 2 / 2 + (∑ n ∈ range M, k * force (n + 1) (u (n + 1))) := by
    rw [sum_congr rfl hE, sum_sub_distrib, tel]
    ring
  refine ⟨part1, ?_⟩
  have hsplit : (∑ n ∈ range M, (‖velocity (u (n + 1)) - velocity (u n)‖ ^ 2 / 2 +
        k * ν / 2 * ‖gradient (u (n + 1))‖ ^ 2 +
        k / ε (n + 1) * ‖divergence (u (n + 1))‖ ^ 2)) =
      (∑ n ∈ range M, (‖velocity (u (n + 1)) - velocity (u n)‖ ^ 2 / 2 +
        k * ν * ‖gradient (u (n + 1))‖ ^ 2 +
        k / ε (n + 1) * ‖divergence (u (n + 1))‖ ^ 2)) -
      ∑ n ∈ range M, k * ν / 2 * ‖gradient (u (n + 1))‖ ^ 2 := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    ring
  have hineq : ∑ n ∈ range M, (k * force (n + 1) (u (n + 1)) -
      k * ν / 2 * ‖gradient (u (n + 1))‖ ^ 2) ≤
      ∑ n ∈ range M, k / (2 * ν) * dualNorm (n + 1) ^ 2 := by
    apply sum_le_sum
    intro n _
    have hb := (hdual (n + 1)).1.2 (u (n + 1))
    have hF : force (n + 1) (u (n + 1)) ≤ dualNorm (n + 1) * ‖gradient (u (n + 1))‖ :=
      le_trans (le_abs_self _) hb
    have key : dualNorm (n + 1) ^ 2 / (2 * ν) + ν / 2 * ‖gradient (u (n + 1))‖ ^ 2 -
        dualNorm (n + 1) * ‖gradient (u (n + 1))‖ =
        (dualNorm (n + 1) - ν * ‖gradient (u (n + 1))‖) ^ 2 / (2 * ν) := by
      field_simp
      ring
    have hpos : 0 ≤ (dualNorm (n + 1) - ν * ‖gradient (u (n + 1))‖) ^ 2 / (2 * ν) := by
      positivity
    have h2 : force (n + 1) (u (n + 1)) ≤
        dualNorm (n + 1) ^ 2 / (2 * ν) + ν / 2 * ‖gradient (u (n + 1))‖ ^ 2 := by
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hk.le
    have e : k / (2 * ν) * dualNorm (n + 1) ^ 2 =
        k * (dualNorm (n + 1) ^ 2 / (2 * ν)) := by ring
    rw [e]
    nlinarith
  rw [sum_sub_distrib] at hineq
  linarith
