import OMAStatements.S_mo_177195

open NumberField TensorProduct Polynomial

namespace OMA.X_mo_177195

abbrev K := CyclotomicField 4 ℚ
abbrev D := DualNumber (ZMod 2)

instance cycInst : IsCyclotomicExtension {4} ℚ K := CyclotomicField.isCyclotomicExtension 4 ℚ

theorem hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta 4 ℚ K) 4 :=
  IsCyclotomicExtension.zeta_spec 4 ℚ K

theorem cyc4 : cyclotomic 4 ℤ = X ^ 2 + 1 := by
  have : (4 : ℕ) = 2 ^ (1 + 1) := by norm_num
  rw [this, cyclotomic_prime_pow_eq_geom_sum (R := ℤ) Nat.prime_two]
  simp [Finset.sum_range_succ]
  ring

theorem minpoly_gen : minpoly ℤ hζ.integralPowerBasis.gen = X ^ 2 + 1 := by
  rw [IsPrimitiveRoot.integralPowerBasis_gen]
  rw [← minpoly.algebraMap_eq (IsFractionRing.injective (𝓞 K) K)]
  rw [show algebraMap (𝓞 K) K hζ.toInteger = IsCyclotomicExtension.zeta 4 ℚ K from rfl]
  rw [← cyc4, cyclotomic_eq_minpoly hζ (by norm_num)]
  rfl

noncomputable def liftD : 𝓞 K →ₐ[ℤ] D :=
  hζ.integralPowerBasis.lift (1 + DualNumber.eps) (by
    rw [minpoly_gen]
    simp only [map_add, map_pow, aeval_X, map_one]
    ext <;> simp [add_sq] <;> decide)

theorem liftD_gen : liftD hζ.toInteger = 1 + DualNumber.eps := by
  have hg : hζ.integralPowerBasis.gen = hζ.toInteger := IsPrimitiveRoot.integralPowerBasis_gen hζ
  rw [← hg]
  exact hζ.integralPowerBasis.lift_gen (S' := D) (1 + DualNumber.eps) _

noncomputable abbrev A := (∅ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).integer K

noncomputable def eA : A ≃ₐ[𝓞 K] 𝓞 K :=
  (Subalgebra.equivOfEq _ _ (IsDedekindDomain.integer_empty (𝓞 K) K)).trans
    (Algebra.botEquivOfInjective (IsFractionRing.injective (𝓞 K) K))

theorem zeta_sq : (IsCyclotomicExtension.zeta 4 ℚ K) ^ 2 = -1 := by
  have h4 := hζ.pow_eq_one
  have hne : (IsCyclotomicExtension.zeta 4 ℚ K) ^ 2 ≠ 1 :=
    hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have : ((IsCyclotomicExtension.zeta 4 ℚ K) ^ 2 - 1) * ((IsCyclotomicExtension.zeta 4 ℚ K) ^ 2 + 1) = 0 := by
    ring_nf; rw [h4]; ring
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (sub_eq_zero.mp h) hne
  · exact eq_neg_of_add_eq_zero_left h

theorem toInteger_sq : hζ.toInteger ^ 2 = -1 := by
  apply RingOfIntegers.ext
  simp only [map_pow, map_neg, map_one]
  exact zeta_sq

end OMA.X_mo_177195

open OMA.X_mo_177195 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_177195.main) := by
  intro h
  let ψ : A →+* D := liftD.toRingHom.comp eA.toRingEquiv.toRingHom
  let π : D →+* ZMod 2 := TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (ZMod 2)
  let _ : Algebra A (ZMod 2) := (π.comp ψ).toAlgebra
  obtain ⟨m, -, ⟨e⟩⟩ := h K ∅ Set.finite_empty (ZMod 2)
  let ι : A := eA.symm hζ.toInteger
  have hψι : ψ ι = 1 + DualNumber.eps := by
    simp only [ψ, ι, RingHom.comp_apply]
    simp [liftD_gen]
  have hι2 : ι ^ 2 = -1 := by
    simp only [ι, ← map_pow, toInteger_sq, map_neg, map_one]
  let x : A ⊗[ℤ] ZMod 2 := (1 + ι) ⊗ₜ 1
  have hx2 : x * x = 0 := by
    simp only [x, Algebra.TensorProduct.tmul_mul_tmul]
    have : (1 + ι) * (1 + ι) = (2 : ℤ) • ι := by
      rw [zsmul_eq_mul]; push_cast; linear_combination hι2
    rw [this, TensorProduct.smul_tmul]
    have : ((2 : ℤ) • ((1 : ZMod 2) * 1)) = 0 := by decide
    rw [this, TensorProduct.tmul_zero]
  let μ : A ⊗[ℤ] ZMod 2 →ₐ[ℤ] D :=
    Algebra.TensorProduct.lift { ψ with commutes' := fun r => by simp }
      { (algebraMap (ZMod 2) D) with commutes' := fun r => by simp }
      (fun _ _ => Commute.all _ _)
  have hμ : μ x = DualNumber.eps := by
    simp only [μ, x, Algebra.TensorProduct.lift_tmul]
    change ψ (1 + ι) * algebraMap (ZMod 2) D 1 = DualNumber.eps
    rw [map_add, map_one, map_one, mul_one, hψι, ← add_assoc]
    have : (1 : D) + 1 = 0 := by ext <;> simp <;> decide
    rw [this, zero_add]
  have hex : e x = 0 := by
    have h2 : (e x) ^ 2 = 0 := by rw [sq, ← map_mul, hx2, map_zero]
    exact IsReduced.eq_zero _ ⟨2, h2⟩
  have hx0 : x = 0 := e.injective (by rw [hex, map_zero])
  have := congrArg μ hx0
  rw [hμ, map_zero] at this
  have h2 := congrArg TrivSqZeroExt.snd this
  simp at h2
