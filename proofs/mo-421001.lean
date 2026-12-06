import OMAStatements.S_mo_421001
import Mathlib

/-!
Proof of the deterministic Riccati ODE satisfied by
`X(t) = exp(C A(t)) / (C ∫_t^T exp(C A(s)) ds)` and its left-limit blowup at `T`.
-/

open MeasureTheory Filter Topology OMA.S_mo_421001

theorem OMA.solution : type_of% @OMA.S_mo_421001.main := by
  intro C T a hC ha
  let g : ℝ → ℝ := fun s => Real.exp (C * A a s)
  have hA_deriv : ∀ s, HasDerivAt (A a) (a s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 s)
      ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
  have hA_cont : Continuous (A a) :=
    continuous_iff_continuousAt.mpr fun s => (hA_deriv s).continuousAt
  have hg_cont : Continuous g := Real.continuous_exp.comp (continuous_const.mul hA_cont)
  have hg_deriv : ∀ s, HasDerivAt g (Real.exp (C * A a s) * (C * a s)) s := fun s =>
    ((hA_deriv s).const_mul C).exp
  have hF_eq : F C T a = fun t => - ∫ s in T..t, g s := by
    ext t
    exact intervalIntegral.integral_symm T t
  have hF_deriv : ∀ t, HasDerivAt (F C T a) (-g t) t := by
    intro t
    rw [hF_eq]
    exact (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable T t)
      hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt).neg
  have hF_cont : Continuous (F C T a) :=
    continuous_iff_continuousAt.mpr fun t => (hF_deriv t).continuousAt
  have hF_pos : ∀ t, t < T → 0 < F C T a t := by
    intro t ht
    obtain ⟨m, -, hm⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr ht.le) hg_cont.continuousOn
    have hmono : ∫ _ in t..T, g m ≤ ∫ s in t..T, g s :=
      intervalIntegral.integral_mono_on ht.le intervalIntegrable_const
        (hg_cont.intervalIntegrable t T) hm
    have hconst : ∫ _ in t..T, g m = (T - t) * g m := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
    have hpos_const : 0 < (T - t) * g m := mul_pos (sub_pos.mpr ht) (Real.exp_pos _)
    change 0 < ∫ s in t..T, g s
    linarith
  refine ⟨?_, ?_⟩
  · intro t ht
    have hCF_ne : C * F C T a t ≠ 0 := mul_ne_zero hC.ne' (hF_pos t ht).ne'
    have hdiv := (hg_deriv t).div ((hF_deriv t).const_mul C) hCF_ne
    refine hdiv.congr_deriv ?_
    change (Real.exp (C * A a t) * (C * a t) * (C * F C T a t) -
        g t * (C * (-g t))) / (C * F C T a t) ^ 2 =
      C * X C T a t * (a t + X C T a t)
    dsimp only [g, X]
    field_simp [hC.ne', (hF_pos t ht).ne']
    ring
  · have hg_tend : Tendsto g (𝓝[<] T) (𝓝 (g T)) :=
      hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hCF_zero : Tendsto (fun t => C * F C T a t) (𝓝[<] T) (𝓝 0) := by
      have hT : C * F C T a T = 0 := by simp [F]
      rw [← hT]
      exact (continuous_const.mul hF_cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hCF_gt : Tendsto (fun t => C * F C T a t) (𝓝[<] T) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hCF_zero
        (eventually_nhdsWithin_of_forall fun t (ht : t < T) => mul_pos hC (hF_pos t ht))
    have hinv : Tendsto (fun t => (C * F C T a t)⁻¹) (𝓝[<] T) atTop :=
      tendsto_inv_nhdsGT_zero.comp hCF_gt
    have hmul : Tendsto (fun t => g t * (C * F C T a t)⁻¹) (𝓝[<] T) atTop :=
      hg_tend.pos_mul_atTop (Real.exp_pos _) hinv
    have hX_eq : X C T a = fun t => g t * (C * F C T a t)⁻¹ := by
      ext t
      simp [X, g, div_eq_mul_inv]
    rw [hX_eq]
    exact hmul
