import OMAReductions.R_InvariantSubspaceProblem_Invariant_subspace_problem_R1_H2_R1
import Mathlib

/-!
An operator satisfying the spectral hypothesis is nonzero (it is injective on a nonzero space),
so it can be rescaled to norm one. The hypothesis is invariant under nonzero rescaling, and a
subspace invariant under the rescaled operator is invariant under the original one.
-/

open scoped lp in
theorem OMA.solution : OMA.R_InvariantSubspaceProblem_Invariant_subspace_problem_R1_H2_R1.H1 := by
  intro h T hT
  have hT0 : T ≠ 0 := by
    rintro rfl
    have hinj := (hT 0).1
    have hv : lp.single 2 (0 : ℕ) (1 : ℂ) = (0 : ℓ²(ℕ, ℂ)) := hinj (by simp)
    have h1 := congrArg (fun w : ℓ²(ℕ, ℂ) => w 0) hv
    simp at h1
  have hc : 0 < ‖T‖ := norm_pos_iff.mpr hT0
  set a : ℂ := ((‖T‖⁻¹ : ℝ) : ℂ) with ha
  have ha0 : a ≠ 0 := by
    rw [ha]
    exact_mod_cast (inv_ne_zero hc.ne')
  have hS : ‖a • T‖ = 1 := by
    rw [norm_smul, ha, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
      inv_mul_cancel₀ hc.ne']
  have hrew : ∀ z : ℂ, a • T - z • ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ) =
      a • (T - (a⁻¹ * z) • ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ)) := by
    intro z
    rw [smul_sub, smul_smul, mul_inv_cancel_left₀ ha0]
  obtain ⟨W⟩ := h (a • T) hS (fun z => by
    rw [hrew z]
    obtain ⟨hi, hd⟩ := hT (a⁻¹ * z)
    refine ⟨?_, ?_⟩
    · intro x y hxy
      apply hi
      have h3 : a • ((T - (a⁻¹ * z) • ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ)) x) =
          a • ((T - (a⁻¹ * z) • ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ)) y) := hxy
      exact smul_right_injective _ ha0 h3
    · have hsurj : Function.Surjective (fun x : ℓ²(ℕ, ℂ) => a • x) :=
        fun y => ⟨a⁻¹ • y, by simp [smul_smul, ha0]⟩
      exact hsurj.denseRange.comp hd (continuous_const_smul a))
  refine ⟨⟨W.toSubspace, W.ne_bot, W.ne_top, W.is_closed, ?_⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 : (a • T) x ∈ W.toSubspace := W.is_fixed ⟨x, hx, rfl⟩
  have h2 : T x = a⁻¹ • ((a • T) x) := by simp [smul_smul, ha0]
  show T x ∈ W.toSubspace
  rw [h2]
  exact W.toSubspace.smul_mem _ h1
