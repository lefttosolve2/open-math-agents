import OMAStatements.S_mo_369372
import Mathlib.Analysis.Fourier.PoissonSummation

-- Problem: When is the periodisation of a function continuous?
-- Upstream: formal-conjectures statements/mo-369372.lean:0 (declaration OMA.S_mo_369372.main)
-- Credit: @kenja-b (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Filter Asymptotics TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_369372.main := by
  intro T hT f hf p hp C hC
  let g : C(ℝ, ℝ) := ⟨fun x => f (-T * x), hf.comp (continuous_const.mul continuous_id)⟩
  have hg : (g : ℝ → ℝ) =O[cocompact ℝ] fun x : ℝ => |x| ^ (-p) := by
    refine IsBigO.of_bound (C * T ^ (-p)) ?_
    have hne : ∀ᶠ x : ℝ in cocompact ℝ, x ≠ 0 := by
      simpa using (isCompact_singleton (x := (0:ℝ))).compl_mem_cocompact
    filter_upwards [hne] with x hx
    have h1 := hC (-T * x)
    have hpos : 0 < |x| := abs_pos.mpr hx
    have habs : |-T * x| = T * |x| := by
      rw [abs_mul, abs_neg, abs_of_pos hT]
    rw [habs, Real.mul_rpow hT.le hpos.le] at h1
    have hTp : 0 < T ^ p := Real.rpow_pos_of_pos hT p
    have hxp : 0 < |x| ^ p := Real.rpow_pos_of_pos hpos p
    show |f (-T * x)| ≤ C * T ^ (-p) * ‖|x| ^ (-p)‖
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le _),
      Real.rpow_neg hT.le, Real.rpow_neg hpos.le]
    rw [mul_assoc, ← mul_inv, le_mul_inv_iff₀ (mul_pos hTp hxp)]
    linarith [mul_comm (T ^ p * |x| ^ p) |f (-T * x)|]
  have hsum : ∀ K : Compacts ℝ,
      Summable fun n : ℤ => ‖(g.comp (ContinuousMap.addRight (n : ℝ))).restrict K‖ :=
    fun K => summable_of_isBigO (Real.summable_abs_int_rpow hp)
      ((isBigO_norm_restrict_cocompact g (zero_lt_one.trans hp) hg K).comp_tendsto
        Int.tendsto_coe_cofinite)
  have hS := ContinuousMap.summable_of_locally_summable_norm hsum
  have hcont : Continuous fun s : ℝ => ∑' n : ℤ, g (s + n) := by
    have : (fun s : ℝ => ∑' n : ℤ, g (s + n)) =
        ⇑(∑' n : ℤ, g.comp (ContinuousMap.addRight (n : ℝ))) := by
      funext s
      rw [← ContinuousMap.tsum_apply hS]
      rfl
    rw [this]
    exact ContinuousMap.continuous _
  have key : (fun t : ℝ => ∑' n : ℤ, f (t - n * T)) =
      fun t => ∑' n : ℤ, g (-t / T + n) := by
    funext t
    congr 1
    funext n
    show f (t - n * T) = f (-T * (-t / T + n))
    congr 1
    field_simp
    ring
  rw [key]
  exact hcont.comp (continuous_neg.div_const T)
