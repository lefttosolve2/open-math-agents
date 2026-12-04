import OMAStatements.S_mo_206861
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_206861.main := by
  intro p hp1 hp2 n A hA hsub hdisj
  have hp0 : 0 < p := by linarith
  refine ⟨LinearMap.pi (fun k => ((volume (A k)).toReal ^ (1 / p)) • LinearMap.proj k), ?_⟩
  intro c
  have hpt : ∀ x, |∑ k, c k * (A k).indicator (fun _ => (1 : ℝ)) x| ^ p
      = ∑ k, (A k).indicator (fun _ => |c k| ^ p) x := by
    intro x
    by_cases h : ∃ k0, x ∈ A k0
    · obtain ⟨k0, hk0⟩ := h
      have hne : ∀ k, k ≠ k0 → x ∉ A k := fun k hk hx =>
        (Set.disjoint_left.mp (hdisj k k0 hk)) hx hk0
      rw [Finset.sum_eq_single k0, Finset.sum_eq_single k0]
      · simp [hk0]
      · intro k _ hk; simp [hne k hk]
      · simp
      · intro k _ hk; simp [hne k hk]
      · simp
    · have h' : ∀ k, x ∉ A k := fun k hk => h ⟨k, hk⟩
      simp [h', Real.zero_rpow hp0.ne']
  simp_rw [hpt]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [integral_indicator (hA k), Measure.restrict_restrict (hA k),
      Set.inter_eq_left.mpr (hsub k), setIntegral_const]
    have hm : 0 ≤ (volume (A k)).toReal := ENNReal.toReal_nonneg
    simp only [LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg hm _), ← Real.rpow_mul hm]
    have : 1 / p * p = 1 := by field_simp
    rw [this, Real.rpow_one]
    rfl
  · intro k _
    exact (integrable_const _).indicator (hA k)
