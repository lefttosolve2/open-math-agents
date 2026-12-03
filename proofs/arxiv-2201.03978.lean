import OMAStatements.S_arxiv_2201_03978
import Mathlib

/-!
Test the weak step with v = u (n+1): the transport term vanishes by skewness and the
polarisation identity turns the time difference into squared norms, giving a per-step
energy identity. Summing by induction gives the identity; bounding the forcing by the dual
norm and Young's inequality gives the stability estimate.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_03978.main := by
  intro X H G D _ _ _ _ _ _ _ _ velocity gradient divergence u transport force dualNorm k ν hk hν
    ε hε M hskew hdual hstep
  have key : ∀ n < M, ‖velocity (u (n + 1))‖ ^ 2 / 2 +
      (‖velocity (u (n + 1)) - velocity (u n)‖ ^ 2 / 2 +
        k * ν * ‖gradient (u (n + 1))‖ ^ 2 +
        k / ε (n + 1) * ‖divergence (u (n + 1))‖ ^ 2) =
      ‖velocity (u n)‖ ^ 2 / 2 + k * force (n + 1) (u (n + 1)) := by
    intro n hn
    have h := hstep n hn (u (n + 1))
    rw [hskew, add_zero, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    have hi : inner ℝ (velocity (u (n + 1)) - velocity (u n)) (velocity (u (n + 1))) =
        (‖velocity (u (n + 1))‖ ^ 2 - ‖velocity (u n)‖ ^ 2 +
          ‖velocity (u (n + 1)) - velocity (u n)‖ ^ 2) / 2 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq,
        real_inner_comm (velocity (u (n + 1))) (velocity (u n)), norm_sub_sq_real]
      ring
    rw [hi] at h
    linear_combination k * h - ((‖velocity (u (n + 1))‖ ^ 2 - ‖velocity (u n)‖ ^ 2 +
          ‖velocity (u (n + 1)) - velocity (u n)‖ ^ 2) / 2) * mul_inv_cancel₀ hk.ne'
  have hsum : ∀ m ≤ M, ‖velocity (u m)‖ ^ 2 / 2 +
      (∑ n ∈ Finset.range m, (‖velocity (u (n + 1)) - velocity (u n)‖ ^ 2 / 2 +
        k * ν * ‖gradient (u (n + 1))‖ ^ 2 +
        k / ε (n + 1) * ‖divergence (u (n + 1))‖ ^ 2)) =
      ‖velocity (u 0)‖ ^ 2 / 2 + (∑ n ∈ Finset.range m, k * force (n + 1) (u (n + 1))) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 := ih (by omega)
      have h2 := key m (by omega)
      linarith
  refine ⟨hsum M le_rfl, ?_⟩
  have hb : ∀ n ∈ Finset.range M, k * force (n + 1) (u (n + 1)) ≤
      k * ν / 2 * ‖gradient (u (n + 1))‖ ^ 2 + k / (2 * ν) * dualNorm (n + 1) ^ 2 := by
    intro n _
    have hd := (hdual (n + 1)).1
    have hF : force (n + 1) (u (n + 1)) ≤ dualNorm (n + 1) * ‖gradient (u (n + 1))‖ :=
      le_trans (le_abs_self _) (hd.2 _)
    have h1 : k * force (n + 1) (u (n + 1)) ≤ k * (dualNorm (n + 1) * ‖gradient (u (n + 1))‖) :=
      mul_le_mul_of_nonneg_left hF hk.le
    have h0 : 0 ≤ k / (2 * ν) * (ν * ‖gradient (u (n + 1))‖ - dualNorm (n + 1)) ^ 2 := by
      positivity
    have e : k / (2 * ν) * (ν * ‖gradient (u (n + 1))‖ - dualNorm (n + 1)) ^ 2 =
        k * ν / 2 * ‖gradient (u (n + 1))‖ ^ 2 -
          k * (dualNorm (n + 1) * ‖gradient (u (n + 1))‖) +
          k / (2 * ν) * dualNorm (n + 1) ^ 2 := by
      linear_combination (k / 2 * ν * ‖gradient (u (n + 1))‖ ^ 2 -
        k * ‖gradient (u (n + 1))‖ * dualNorm (n + 1)) * mul_inv_cancel₀ hν.ne'
    linarith
  have hS := Finset.sum_le_sum hb
  rw [Finset.sum_add_distrib] at hS
  have hsplit : (∑ n ∈ Finset.range M, (‖velocity (u (n + 1)) - velocity (u n)‖ ^ 2 / 2 +
          k * ν / 2 * ‖gradient (u (n + 1))‖ ^ 2 +
          k / ε (n + 1) * ‖divergence (u (n + 1))‖ ^ 2)) =
      (∑ n ∈ Finset.range M, (‖velocity (u (n + 1)) - velocity (u n)‖ ^ 2 / 2 +
          k * ν * ‖gradient (u (n + 1))‖ ^ 2 +
          k / ε (n + 1) * ‖divergence (u (n + 1))‖ ^ 2)) -
        ∑ n ∈ Finset.range M, k * ν / 2 * ‖gradient (u (n + 1))‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have hE := hsum M le_rfl
  rw [hsplit]
  linarith
