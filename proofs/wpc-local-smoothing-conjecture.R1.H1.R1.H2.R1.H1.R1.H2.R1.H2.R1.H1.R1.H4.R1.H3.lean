import OMAReductions.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- READY step wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H3 | PR 54424 | by R2 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro n φ h hφ hh ξ
  classical
  obtain ⟨R, hR⟩ := hφ.isCompact.isBounded.subset_closedBall 0
  set c : ℝ := h * (2 * Real.pi / 100) with hc
  have hc0 : 0 < c := by positivity
  let B := ⌈R / c⌉
  have hfin : {j : Fin (n+2) → ℤ | φ (h • ξ j) ≠ 0}.Finite := by
    apply (Set.finite_Icc (fun _ : Fin (n+2) => -B) (fun _ => B)).subset
    intro j hj
    have hnorm := mem_closedBall_zero_iff.mp (hR (subset_tsupport φ hj))
    have bounds (i : Fin (n+2)) : |(j i : ℝ)| ≤ (B : ℝ) := by
      apply le_trans _ (Int.le_ceil _)
      rw [le_div_iff₀ hc0, mul_comm]
      have hcoord := (PiLp.norm_apply_le (h • ξ j) i).trans hnorm
      have eq : (h • ξ j) i = c * (j i : ℝ) := by
        simp only [ξ, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul, c]
        ring
      simpa only [eq, Real.norm_eq_abs, abs_mul, abs_of_pos hc0] using hcoord
    exact ⟨fun i => by exact_mod_cast (abs_le.mp (bounds i)).1,
      fun i => by exact_mod_cast (abs_le.mp (bounds i)).2⟩
  exact ⟨hfin.toFinset, fun j => by simp⟩
