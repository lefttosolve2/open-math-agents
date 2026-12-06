import OMAStatements.S_mo_467738
import Mathlib

/-!
# Proof of mo-467738

Proves the residual-preservation and horizontal-slope error bound for
algebraic-to-ODE continuation using the Mean Value Theorem (`exists_hasDerivAt_eq_slope`)
along both the trajectory in time and the terminal horizontal fiber.
-/

namespace OMA.P_mo_467738

open OMA.S_mo_467738 Set

private lemma hasDerivAt_traj {F : ℝ × ℝ → ℝ} {D : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)}
    (hF : ∀ p, HasFDerivAt F (D p) p) {x v : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (v t) t) :
    HasDerivAt (fun s => F (x s, s)) (residualDefect D x v t) t := by
  have hxy : HasDerivAt (fun s => (x s, s)) (v t, 1) t := hx.prodMk (hasDerivAt_id t)
  exact HasFDerivAt.comp_hasDerivAt (f := fun s => (x s, s)) t (hF (x t, t)) hxy

private lemma hasDerivAt_horiz {F : ℝ × ℝ → ℝ} {D : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)}
    (hF : ∀ p, HasFDerivAt F (D p) p) (T z : ℝ) :
    HasDerivAt (fun u => F (u, T)) (horizontalSlope D z T) z := by
  have hu : HasDerivAt (fun u => (u, T)) (1, 0) z := (hasDerivAt_id z).prodMk (hasDerivAt_const z T)
  exact HasFDerivAt.comp_hasDerivAt (f := fun u => (u, T)) z (hF (z, T)) hu

/-- Mean Value Theorem along `(x t, t)`, `(y t, t)`, and the terminal horizontal
segment `z ↦ F (z, T)` establishes the error bound. -/
private theorem main_proof : type_of% @OMA.S_mo_467738.main := by
  intro F D hF x v y w T ε m hT hε hm hx hy hresX hresY hslope
  have hFT_bound : |F (y T, T) - F (x T, T)| ≤ |F (y 0, 0) - F (x 0, 0)| + ε * T := by
    rcases eq_or_lt_of_le hT with rfl | hTpos
    · simp [mul_zero, add_zero]
    · have hx_cont : ContinuousOn (fun s => F (x s, s)) (Icc 0 T) := fun s hs =>
        (hasDerivAt_traj hF (hx s hs)).continuousAt.continuousWithinAt
      have hx_deriv : ∀ s ∈ Ioo 0 T,
          HasDerivAt (fun u => F (x u, u)) (residualDefect D x v s) s := fun s hs =>
        hasDerivAt_traj hF (hx s (Ioo_subset_Icc_self hs))
      obtain ⟨cx, hcx, hslopeX⟩ :=
        exists_hasDerivAt_eq_slope (fun u => F (x u, u)) (residualDefect D x v) hTpos
          hx_cont hx_deriv
      have hresX_cx : residualDefect D x v cx = 0 := hresX cx (Ioo_subset_Icc_self hcx)
      have hx_eq : F (x T, T) = F (x 0, 0) := by
        rw [hresX_cx, eq_comm, div_eq_zero_iff] at hslopeX
        rcases hslopeX with hnum | hden
        · linarith
        · linarith
      have hy_cont : ContinuousOn (fun s => F (y s, s)) (Icc 0 T) := fun s hs =>
        (hasDerivAt_traj hF (hy s hs)).continuousAt.continuousWithinAt
      have hy_deriv : ∀ s ∈ Ioo 0 T,
          HasDerivAt (fun u => F (y u, u)) (residualDefect D y w s) s := fun s hs =>
        hasDerivAt_traj hF (hy s (Ioo_subset_Icc_self hs))
      obtain ⟨cy, hcy, hslopeY⟩ :=
        exists_hasDerivAt_eq_slope (fun u => F (y u, u)) (residualDefect D y w) hTpos
          hy_cont hy_deriv
      have hy_diff : F (y T, T) - F (y 0, 0) = residualDefect D y w cy * T := by
        have hTne : T - 0 ≠ 0 := by linarith
        field_simp [hTne] at hslopeY
        linarith
      have hy_bound : |F (y T, T) - F (y 0, 0)| ≤ ε * T := by
        rw [hy_diff, abs_mul, abs_of_pos hTpos]
        exact mul_le_mul_of_nonneg_right (hresY cy (Ioo_subset_Icc_self hcy)) hTpos.le
      calc |F (y T, T) - F (x T, T)|
          = |(F (y T, T) - F (y 0, 0)) + (F (y 0, 0) - F (x 0, 0))| := by rw [hx_eq]; ring_nf
        _ ≤ |F (y T, T) - F (y 0, 0)| + |F (y 0, 0) - F (x 0, 0)| := abs_add_le _ _
        _ ≤ |F (y 0, 0) - F (x 0, 0)| + ε * T := by linarith
  have hhoriz_bound : m * |y T - x T| ≤ |F (y T, T) - F (x T, T)| := by
    have hg_cont : ∀ a b : ℝ, ContinuousOn (fun u => F (u, T)) (Icc a b) := fun a b z _ =>
      (hasDerivAt_horiz hF T z).continuousAt.continuousWithinAt
    have hg_deriv : ∀ a b : ℝ, ∀ z ∈ Ioo a b,
        HasDerivAt (fun u => F (u, T)) (horizontalSlope D z T) z := fun _ _ z _ =>
      hasDerivAt_horiz hF T z
    rcases lt_trichotomy (x T) (y T) with hlt | heq | hgt
    · obtain ⟨c, hc, hc_slope⟩ :=
        exists_hasDerivAt_eq_slope (fun u => F (u, T)) (fun z => horizontalSlope D z T) hlt
          (hg_cont (x T) (y T)) (hg_deriv (x T) (y T))
      have hsub : F (y T, T) - F (x T, T) = horizontalSlope D c T * (y T - x T) := by
        have hne : y T - x T ≠ 0 := sub_ne_zero.mpr hlt.ne'
        field_simp [hne] at hc_slope
        linarith
      have hc_mem : c ∈ uIcc (x T) (y T) := Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hc)
      rw [hsub, abs_mul]
      exact mul_le_mul_of_nonneg_right (hslope c hc_mem) (abs_nonneg _)
    · rw [heq, sub_self, abs_zero, mul_zero]
      exact abs_nonneg _
    · obtain ⟨c, hc, hc_slope⟩ :=
        exists_hasDerivAt_eq_slope (fun u => F (u, T)) (fun z => horizontalSlope D z T) hgt
          (hg_cont (y T) (x T)) (hg_deriv (y T) (x T))
      have hsub : F (x T, T) - F (y T, T) = horizontalSlope D c T * (x T - y T) := by
        have hne : x T - y T ≠ 0 := sub_ne_zero.mpr hgt.ne'
        field_simp [hne] at hc_slope
        linarith
      have hc_mem : c ∈ uIcc (x T) (y T) := Set.Icc_subset_uIcc' (Set.Ioo_subset_Icc_self hc)
      calc m * |y T - x T|
          = m * |x T - y T| := by rw [abs_sub_comm]
        _ ≤ |horizontalSlope D c T| * |x T - y T| :=
            mul_le_mul_of_nonneg_right (hslope c hc_mem) (abs_nonneg _)
        _ = |horizontalSlope D c T * (x T - y T)| := (abs_mul _ _).symm
        _ = |F (x T, T) - F (y T, T)| := by rw [hsub]
        _ = |F (y T, T) - F (x T, T)| := abs_sub_comm _ _
  exact hhoriz_bound.trans hFT_bound

end OMA.P_mo_467738

theorem OMA.solution : type_of% @OMA.S_mo_467738.main := OMA.P_mo_467738.main_proof
