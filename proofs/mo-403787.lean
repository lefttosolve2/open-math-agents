import OMAStatements.S_mo_403787
import Mathlib

/-!
Over `ℂ`, `(p + i q) (p - i q) = p ^ 2 + q ^ 2 = 1`, so both factors are units of the
polynomial ring over a reduced ring, hence constants; then `p` and `q` are constants too.
Over `ℝ`, map to `ℂ`: the images are constants, and comparing constant coefficients with
the injectivity of `MvPolynomial.map` gives `p = C (p.coeff 0)` and likewise for `q`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_403787.main := by
  have hC : ∀ (n : ℕ) (p q : MvPolynomial (Fin n) ℂ), p ^ 2 + q ^ 2 = 1 →
      (∃ a, p = MvPolynomial.C a) ∧ (∃ b, q = MvPolynomial.C b) := by
    intro n p q h
    have hI : (MvPolynomial.C Complex.I : MvPolynomial (Fin n) ℂ) ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    have h2 : (MvPolynomial.C (1 / 2 : ℂ) : MvPolynomial (Fin n) ℂ) * 2 = 1 := by
      rw [← map_ofNat MvPolynomial.C 2, ← map_mul]
      norm_num
    have huw : (p + MvPolynomial.C Complex.I * q) * (p - MvPolynomial.C Complex.I * q) = 1 := by
      linear_combination h - q ^ 2 * hI
    obtain ⟨a, -, ha⟩ :=
      (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 (IsUnit.of_mul_eq_one _ huw)
    obtain ⟨b, -, hb⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1
      (IsUnit.of_mul_eq_one_right _ huw)
    refine ⟨⟨(a + b) * (1 / 2), ?_⟩, ⟨(a - b) * (-Complex.I) * (1 / 2), ?_⟩⟩
    · rw [map_mul, map_add, ← ha, ← hb]
      linear_combination (-p) * h2
    · rw [map_mul, map_mul, map_sub, map_neg, ← ha, ← hb]
      linear_combination (2 * q * MvPolynomial.C (1 / 2 : ℂ)) * hI - q * h2
  refine ⟨?_, ?_⟩
  · intro n p q h
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hC n p q h
    refine ⟨?_, ?_⟩
    · rw [ha, MvPolynomial.coeff_zero_C]
    · rw [hb, MvPolynomial.coeff_zero_C]
  · intro n p q h
    have hm : MvPolynomial.map (algebraMap ℝ ℂ) p ^ 2 + MvPolynomial.map (algebraMap ℝ ℂ) q ^ 2
        = 1 := by
      rw [← map_pow, ← map_pow, ← map_add, h, map_one]
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hC n _ _ hm
    have inj := MvPolynomial.map_injective (σ := Fin n) (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
    refine ⟨?_, ?_⟩
    · apply inj
      rw [MvPolynomial.map_C, ← MvPolynomial.coeff_map, ha, MvPolynomial.coeff_zero_C]
    · apply inj
      rw [MvPolynomial.map_C, ← MvPolynomial.coeff_map, hb, MvPolynomial.coeff_zero_C]
