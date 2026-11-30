import OMAStatements.S_mo_129392
import Mathlib

open MeasureTheory OMA.S_mo_129392

theorem OMA.P129392.fixed_zero (x : L2Z) (h : U x = x) : x = 0 := by
  have hstep : ∀ n : ℤ, x (n - 1) = x n := by
    intro n
    have := congrArg (fun y : L2Z => (y : ℤ → ℂ) n) h
    simpa [U] using this
  have hconst : ∀ n : ℤ, x n = x 0 := by
    intro n
    induction n using Int.induction_on with
    | zero => rfl
    | succ k ih =>
      have := hstep (k + 1)
      simp only [add_sub_cancel_right] at this
      rw [← this, ih]
    | pred k ih =>
      have := hstep (-k)
      rw [this, ih]
  have hs := lp.memℓp x
  rw [memℓp_gen_iff (by norm_num)] at hs
  have hs' : Summable (fun _ : ℤ => ‖x 0‖ ^ ((2 : ENNReal).toReal)) := by
    refine hs.congr ?_
    intro n
    rw [hconst n]
  rw [summable_const_iff] at hs'
  have h0 : ‖x 0‖ = 0 := by
    have h2 : ((2 : ENNReal).toReal) ≠ 0 := by norm_num
    exact (Real.rpow_eq_zero (norm_nonneg _) h2).1 hs'
  ext n
  rw [hconst n]
  simpa using h0

theorem OMA.solution : type_of% @OMA.S_mo_129392.main := by
  rintro α _ ⟨W, hW⟩
  set c : L2T := Lp.const 2 (volume : Measure (AddCircle (1 : ℝ))) (1 : ℂ) with hcdef
  have hVc : V α c = c := by
    apply Lp.ext
    have hmp := measurePreserving_add_right (volume : Measure (AddCircle (1 : ℝ))) (α : AddCircle (1 : ℝ))
    have h1 := Lp.coeFn_compMeasurePreserving c hmp
    have h2 : (c : AddCircle (1 : ℝ) → ℂ) =ᵐ[volume] Function.const _ (1 : ℂ) := Lp.coeFn_const _ _ _
    have h3 : ((c : AddCircle (1 : ℝ) → ℂ) ∘ fun t => t + (α : AddCircle (1 : ℝ))) =ᵐ[volume]
        (Function.const _ (1 : ℂ) ∘ fun t => t + (α : AddCircle (1 : ℝ))) :=
      hmp.quasiMeasurePreserving.ae_eq_comp h2
    exact h1.trans (h3.trans h2.symm)
  have hc : c ≠ 0 := by
    intro h
    have hn := Lp.norm_const' (μ := (volume : Measure (AddCircle (1 : ℝ)))) (p := 2) (1 : ℂ)
      (by norm_num) (by norm_num)
    rw [← hcdef, h, norm_zero] at hn
    simp [measureReal_def, AddCircle.measure_univ] at hn
  have hfix : U (W.symm c) = W.symm c := by
    apply W.injective
    rw [hW, LinearIsometryEquiv.apply_symm_apply, hVc]
  have := OMA.P129392.fixed_zero _ hfix
  apply hc
  have h' := congrArg W this
  simpa using h'
