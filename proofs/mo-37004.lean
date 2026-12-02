import OMAStatements.S_mo_37004
import Mathlib

namespace OMA.W206

open MvPolynomial

noncomputable def uu : PowerSeries ℂ := (1 - PowerSeries.X ^ 3)⁻¹

theorem uu_mul : uu * (1 - PowerSeries.X ^ 3) = 1 := by
  unfold uu
  apply PowerSeries.inv_mul_cancel
  simp

noncomputable def θ : OMA.S_mo_37004.A →ₐ[ℂ] PowerSeries ℂ :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![uu, PowerSeries.X * uu]) (by
    intro a ha
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨c, rfl⟩ := ha
    rw [map_mul]
    apply mul_eq_zero_of_left
    simp only [map_sub, map_mul, map_pow, MvPolynomial.aeval_X, map_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (-uu ^ 2) * uu_mul)

theorem a_ne : (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) PowerSeries.X) ≠ 0 := by
  intro h
  have := (IsFractionRing.injective (PowerSeries ℂ) (LaurentSeries ℂ))
    (h.trans (map_zero _).symm)
  exact PowerSeries.X_ne_zero this

noncomputable def LU : LaurentSeries ℂ := algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) uu
noncomputable def LX : LaurentSeries ℂ :=
  algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) PowerSeries.X

theorem LX_ne : LX ≠ 0 := a_ne

theorem LU_mul : LU * (1 - LX ^ 3) = 1 := by
  have hu := congrArg (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)) uu_mul
  simp only [map_mul, map_sub, map_one, map_pow] at hu
  exact hu

noncomputable def ψ : OMA.S_mo_37004.B →ₐ[ℂ] LaurentSeries ℂ :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![LU, LX * LU, LX⁻¹]) (by
    intro a ha
    have hne := LX_ne
    have hU1 : LU - 1 = LX ^ 3 * LU := by linear_combination LU_mul
    have h1 : (MvPolynomial.aeval ![LU, LX * LU, LX⁻¹])
        (X 0 - X 1 * X 2 : MvPolynomial (Fin 3) ℂ) = 0 := by
      simp only [map_sub, map_mul, MvPolynomial.aeval_X]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      field_simp
      ring
    have h2 : (MvPolynomial.aeval ![LU, LX * LU, LX⁻¹])
        (X 1 - X 2 ^ 2 * (X 0 - 1) : MvPolynomial (Fin 3) ℂ) = 0 := by
      simp only [map_sub, map_mul, map_pow, map_one, MvPolynomial.aeval_X]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [hU1]
      field_simp
      ring
    rw [Ideal.mem_span_pair] at ha
    obtain ⟨c, d, rfl⟩ := ha
    rw [map_add, map_mul, map_mul, h1, h2]
    ring)

noncomputable def φ0 : OMA.S_mo_37004.A →ₐ[ℂ] OMA.S_mo_37004.B :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval
    ![Ideal.Quotient.mk _ (X 0), Ideal.Quotient.mk _ (X 1)]) (by
    intro a ha
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨c, rfl⟩ := ha
    rw [map_mul]
    apply mul_eq_zero_of_left
    simp only [map_sub, map_mul, map_pow, MvPolynomial.aeval_X, map_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← map_pow, ← map_pow, ← map_one (Ideal.Quotient.mk _), ← map_sub, ← map_mul, ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_pair]
    exact ⟨-((X 1 * X 2 + X 0) * (X 0 - 1)), X 1 ^ 2, by ring⟩)

theorem φ0_X (i : Fin 2) : φ0 (Ideal.Quotient.mk _ (X i)) =
    Ideal.Quotient.mk _ (X (Fin.castSucc i)) := by
  rw [φ0, Ideal.Quotient.liftₐ_apply]
  erw [Ideal.Quotient.lift_mk]
  fin_cases i <;> simp

theorem ψ_X (i : Fin 3) : ψ (Ideal.Quotient.mk _ (X i)) = ![LU, LX * LU, LX⁻¹] i := by
  rw [ψ, Ideal.Quotient.liftₐ_apply]
  erw [Ideal.Quotient.lift_mk]
  simp

theorem θ_X (i : Fin 2) : θ (Ideal.Quotient.mk _ (X i)) = ![uu, PowerSeries.X * uu] i := by
  rw [θ, Ideal.Quotient.liftₐ_apply]
  erw [Ideal.Quotient.lift_mk]
  simp

theorem comp_eq : (ψ : OMA.S_mo_37004.B →+* LaurentSeries ℂ).comp
      (φ0 : OMA.S_mo_37004.A →+* OMA.S_mo_37004.B) =
      (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)).comp
        (θ : OMA.S_mo_37004.A →+* PowerSeries ℂ) := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    have e1 : (Ideal.Quotient.mk _ (C c) : OMA.S_mo_37004.A) = algebraMap ℂ _ c := rfl
    simp only [RingHom.comp_apply, RingHom.coe_coe, e1, AlgHom.commutes]
    rw [LaurentSeries.coe_algebraMap, LaurentSeries.algebraMap_apply,
      ← HahnSeries.ofPowerSeries_C]
    rfl
  · intro i
    fin_cases i
    · simp only [RingHom.comp_apply, RingHom.coe_coe]
      rw [φ0_X, θ_X]
      exact ψ_X 0
    · simp only [RingHom.comp_apply, RingHom.coe_coe]
      rw [φ0_X, θ_X]
      refine (ψ_X 1).trans ?_
      simp [LU, LX]

end OMA.W206

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_37004.main) := by
  intro hmain
  obtain ⟨p, hp, hev⟩ := hmain OMA.W206.φ0 (OMA.W206.φ0_X 0) (OMA.W206.φ0_X 1)
  have h0 := congrArg (OMA.W206.ψ : OMA.S_mo_37004.B →+* LaurentSeries ℂ) hev
  rw [Polynomial.hom_eval₂, map_zero] at h0
  have hs : (OMA.W206.ψ : OMA.S_mo_37004.B →+* LaurentSeries ℂ)
      (Ideal.Quotient.mk _ (MvPolynomial.X 2)) = OMA.W206.LX⁻¹ := by
    exact OMA.W206.ψ_X 2
  have hc : (OMA.W206.ψ : OMA.S_mo_37004.B →+* LaurentSeries ℂ).comp
      (OMA.W206.φ0 : OMA.S_mo_37004.A →+* OMA.S_mo_37004.B) =
      (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)).comp
        (OMA.W206.θ : OMA.S_mo_37004.A →+* PowerSeries ℂ) := by
    exact OMA.W206.comp_eq
  rw [hs, hc, ← Polynomial.eval₂_map] at h0
  have hint : IsIntegral (PowerSeries ℂ) OMA.W206.LX⁻¹ :=
    ⟨p.map (OMA.W206.θ : OMA.S_mo_37004.A →+* PowerSeries ℂ), hp.map _, h0⟩
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (K := LaurentSeries ℂ)).mp hint
  have h1 : algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) (y * PowerSeries.X) =
      algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) 1 := by
    rw [map_mul, hy, map_one]
    exact inv_mul_cancel₀ OMA.W206.LX_ne
  have h2 := IsFractionRing.injective (PowerSeries ℂ) (LaurentSeries ℂ) h1
  have h3 := congrArg PowerSeries.constantCoeff h2
  simp at h3
