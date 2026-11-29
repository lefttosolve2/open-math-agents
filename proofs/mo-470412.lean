import OMAStatements.S_mo_470412
import Mathlib

open OMA.S_mo_470412

open Complex

theorem OMA.solution : type_of% @OMA.S_mo_470412.main := by
  intro k _
  constructor
  · rintro ⟨a, -, hne, ha⟩
    have key : ∀ z w : ℂ, 0 < z.im → a z = w * a z → w = 1 := by
      intro z w hz h
      have h2 : (w - 1) * a z = 0 := by linear_combination -h
      rcases mul_eq_zero.mp h2 with h3 | h3
      · linear_combination h3
      · exact absurd h3 (hne z hz)
    have h4 : (4 : ℤ) ∣ k := by
      have h := ha ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩ Complex.I (by simp)
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one] at h
      have e : ((((0 : ℤ) : ℂ) * Complex.I + ((-1 : ℤ) : ℂ)) /
          (((1 : ℤ) : ℂ) * Complex.I + ((0 : ℤ) : ℂ))) = Complex.I := by
        push_cast; field_simp; simp
      have h1 : (((1 : ℤ) : ℂ) * Complex.I + ((0 : ℤ) : ℂ)) = Complex.I := by push_cast; ring
      rw [e, h1] at h
      have hI : Complex.I ^ k = 1 := key _ _ (by simp) h
      exact_mod_cast (isPrimitiveRoot_I.zpow_eq_one_iff_dvd k).mp hI
    have h6 : (6 : ℤ) ∣ k := by
      have hζ : IsPrimitiveRoot (exp (2 * Real.pi * Complex.I / ((6 : ℕ) : ℂ))) 6 :=
        isPrimitiveRoot_exp 6 (by norm_num)
      set ζ : ℂ := exp (2 * Real.pi * Complex.I / ((6 : ℕ) : ℂ)) with hζdef
      have h3 : ζ ^ 3 = -1 := by
        have hne3 : ζ ^ 3 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
        have hsq : (ζ ^ 3 - 1) * (ζ ^ 3 + 1) = 0 := by
          have : ζ ^ 6 = 1 := hζ.pow_eq_one
          linear_combination this
        rcases mul_eq_zero.mp hsq with h | h
        · exact absurd (by linear_combination h) hne3
        · linear_combination h
      have hne2 : ζ ^ 2 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
      have hz0 : ζ ≠ 0 := hζ.ne_zero (by norm_num)
      have hq : ζ ^ 2 - ζ + 1 = 0 := by
        have h' : (ζ + 1) * (ζ ^ 2 - ζ + 1) = 0 := by linear_combination h3
        rcases mul_eq_zero.mp h' with h | h
        · exact absurd (by linear_combination (ζ - 1) * h) hne2
        · exact h
      have him : 0 < ζ.im := by
        rw [hζdef, Complex.exp_im]
        have : (2 * (Real.pi : ℂ) * Complex.I / ((6 : ℕ) : ℂ)) = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
        simp only [Complex.I_re, Complex.I_im, mul_zero, mul_one, Real.exp_zero, one_mul]
        exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
      have h := ha ⟨!![0, -1; 1, 1], by simp [Matrix.det_fin_two]⟩ (ζ - 1) (by simpa using him)
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one] at h
      have e : ((((0 : ℤ) : ℂ) * (ζ - 1) + ((-1 : ℤ) : ℂ)) /
          (((1 : ℤ) : ℂ) * (ζ - 1) + ((1 : ℤ) : ℂ))) = ζ - 1 := by
        have : (((1 : ℤ) : ℂ) * (ζ - 1) + ((1 : ℤ) : ℂ)) = ζ := by push_cast; ring
        rw [this, div_eq_iff hz0]; push_cast; linear_combination -hq
      have h1 : (((1 : ℤ) : ℂ) * (ζ - 1) + ((1 : ℤ) : ℂ)) = ζ := by push_cast; ring
      rw [e, h1] at h
      have hk : ζ ^ k = 1 := key _ _ (by simpa using him) h
      exact_mod_cast (hζ.zpow_eq_one_iff_dvd k).mp hk
    omega
  · rintro ⟨m, rfl⟩
    refine ⟨fun z => (ModularForm.discriminant (UpperHalfPlane.ofComplex z)) ^ m, ?_, ?_, ?_⟩
    · have h := (CuspForm.discriminant).holo'
      rw [UpperHalfPlane.mdifferentiable_iff] at h
      exact h.zpow (Or.inl fun x _ => ModularForm.discriminant_ne_zero _)
    · intro z _
      exact zpow_ne_zero _ (ModularForm.discriminant_ne_zero _)
    · intro g z hz
      set τ : UpperHalfPlane := ⟨z, hz⟩
      have e1 : UpperHalfPlane.ofComplex z = τ := UpperHalfPlane.ofComplex_apply_of_im_pos hz
      have e2 : UpperHalfPlane.ofComplex ((((g 0 0 : ℤ) : ℂ) * z + ((g 0 1 : ℤ) : ℂ)) /
              (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ))) = g • τ := by
        have : ((((g 0 0 : ℤ) : ℂ) * z + ((g 0 1 : ℤ) : ℂ)) /
              (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ))) = ((g • τ : UpperHalfPlane) : ℂ) := by
          rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [τ]
        rw [this, UpperHalfPlane.ofComplex_apply]
      have e3 : ModularForm.discriminant (g • τ) =
          (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) ^ (12 : ℤ) * ModularForm.discriminant τ := by
        have h := SlashInvariantForm.slash_action_eqn'
          (Γ := (Matrix.SpecialLinearGroup.mapGL ℝ : Matrix.SpecialLinearGroup (Fin 2) ℤ →*
            GL (Fin 2) ℝ).range) CuspForm.discriminant
          (γ := Matrix.SpecialLinearGroup.mapGL ℝ g) (MonoidHom.mem_range.mpr ⟨g, rfl⟩) τ
        rw [CuspForm.coe_discriminant] at h
        have hs : g • τ = Matrix.SpecialLinearGroup.mapGL ℝ g • τ := rfl
        rw [hs]
        simpa [τ] using h
      simp only
      rw [e1, e2, e3, mul_zpow, ← zpow_mul]
