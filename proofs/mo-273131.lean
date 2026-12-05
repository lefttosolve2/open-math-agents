import OMAStatements.S_mo_273131
import Mathlib

/-!
Part 1: the constant function 1 is a section of the trivial bundle.
Part 2: the multipliers a m n = (-1)^m admit the continuous frame exp (π i Re z), but an entire
equivariant f has |f| periodic, hence bounded (bounded on the unit square), hence constant by
Liouville, and f (z+1) = - f z forces f = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_273131.main := by
  refine ⟨⟨fun _ => 1, differentiable_const _, fun _ _ _ => by simp,
    fun h => one_ne_zero (congrFun h 0)⟩, fun m _ => (-1 : ℂ) ^ m,
    fun m _ p _ => zpow_add₀ (by norm_num) m p,
    ⟨fun z => Complex.exp (Real.pi * Complex.I * (z.re : ℂ)),
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp Complex.continuous_re)),
      fun _ => Complex.exp_ne_zero _, ?_⟩, ?_⟩
  · intro z m n
    show Complex.exp (Real.pi * Complex.I * ((z + m + n * Complex.I).re : ℂ))
      = (-1 : ℂ) ^ m * Complex.exp (Real.pi * Complex.I * (z.re : ℂ))
    have hre : (z + m + n * Complex.I).re = z.re + m := by simp
    have hm : Complex.exp (Real.pi * Complex.I * (m : ℂ)) = (-1) ^ m := by
      rw [show (Real.pi : ℂ) * Complex.I * (m : ℂ) = (m : ℂ) * (Real.pi * Complex.I) by ring,
        Complex.exp_int_mul, Complex.exp_pi_mul_I]
    rw [hre]
    push_cast
    rw [mul_add, Complex.exp_add, hm]
    exact mul_comm _ _
  · rintro ⟨f, hf, he, hne⟩
    have hbound : ∃ C, ∀ z, ‖f z‖ ≤ C := by
      obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
          IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
        (f := fun p : ℝ × ℝ => f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
        (hf.continuous.comp ((Complex.continuous_ofReal.comp continuous_fst).add
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))).continuousOn
      refine ⟨C, fun z => ?_⟩
      have hz : z = (((Int.fract z.re : ℝ) : ℂ) + ((Int.fract z.im : ℝ) : ℂ) * Complex.I)
          + ((⌊z.re⌋ : ℤ) : ℂ) + ((⌊z.im⌋ : ℤ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      have h1 := he (((Int.fract z.re : ℝ) : ℂ) + ((Int.fract z.im : ℝ) : ℂ) * Complex.I) ⌊z.re⌋ ⌊z.im⌋
      rw [← hz] at h1
      rw [h1, norm_mul]
      simp only [norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
      exact hC (Int.fract z.re, Int.fract z.im)
        ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
          ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩
    obtain ⟨C, hC⟩ := hbound
    have hb : Bornology.IsBounded (Set.range f) :=
      isBounded_iff_forall_norm_le.2 ⟨C, by rintro _ ⟨z, rfl⟩; exact hC z⟩
    have hconst : ∀ z, f z = f 0 := fun z => hf.apply_eq_apply_of_bounded hb z 0
    have h0 : f 0 = 0 := by
      have h1 := (hconst _).symm.trans (he 0 1 0)
      simp only [zpow_one] at h1
      linear_combination h1 / 2
    exact hne (funext fun z => (hconst z).trans h0)
