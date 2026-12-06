import OMAStatements.S_mo_53075

open scoped BigOperators NumberField
open OMA.S_mo_53075

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_53075.main) := by
  intro congruence
  have hp : Nat.Prime 3 := by decide
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hK : IsCyclotomicExtension {2} ℚ ℚ :=
    (IsCyclotomicExtension.iff_singleton 2 ℚ ℚ).2
      ⟨⟨-1, IsPrimitiveRoot.neg_one 0 (by decide)⟩,
        fun x => Subalgebra.algebraMap_mem _ x⟩
  let M := CyclotomicField 3 ℚ
  have hM : IsCyclotomicExtension {3} ℚ M := CyclotomicField.isCyclotomicExtension 3 ℚ
  let ζ : M := IsCyclotomicExtension.zeta 3 ℚ M
  have hζ : IsPrimitiveRoot ζ 3 := IsCyclotomicExtension.zeta_spec 3 ℚ M
  let z : 𝓞 M := hζ.toInteger
  let Q : Ideal (𝓞 M) := Ideal.span {z - 1}
  have hQ : Q.IsPrime := IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one' 3 hζ
  let reduce : 𝓞 ℚ →+* ZMod 3 := (Int.castRingHom _).comp Rat.ringOfIntegersEquiv.toRingHom
  let P := RingHom.ker reduce
  have hP : P.IsPrime := RingHom.ker_isPrime reduce
  have h3 : (3 : 𝓞 ℚ) ∈ P := by
    rw [RingHom.mem_ker, map_ofNat]
    decide
  have hQP : Q.comap (algebraMap (𝓞 ℚ) (𝓞 M)) = P := by
    ext x
    obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective x
    change algebraMap (𝓞 ℚ) (𝓞 M) (Rat.ringOfIntegersEquiv.symm n) ∈ Q ↔
      (Rat.ringOfIntegersEquiv (Rat.ringOfIntegersEquiv.symm n) : ZMod 3) = 0
    have hn : Rat.ringOfIntegersEquiv.symm n = (n : 𝓞 ℚ) := by
      simpa only [Int.cast_id] using map_intCast Rat.ringOfIntegersEquiv.symm n
    rw [RingEquiv.apply_symm_apply, hn, map_intCast,
      Ideal.mem_span_singleton, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact IsCyclotomicExtension.Rat.zeta_sub_one_dvd_intCast_iff' 3 hζ
  have hreduce : Function.Surjective reduce :=
    ZMod.intCast_surjective.comp Rat.ringOfIntegersEquiv.surjective
  have hr : orderOf (3 : ZMod 2) = 1 := orderOf_eq_one_iff.mpr (by decide)
  let χ : ZMod 3 → 𝓞 ℚ := fun x => if x = 1 then 1 else -1
  have hχ : ∀ x ≠ 0, χ x ^ 2 = 1 ∧
      reduce (χ x) = x ^ ((3 ^ orderOf (3 : ZMod 2) - 1) / 2) := by
    have cases : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = -1 := by decide
    have negOne : (-1 : ZMod 3) ≠ 1 := by decide
    intro x hx
    rw [hr, show (3 ^ 1 - 1) / 2 = 1 by decide, pow_one]
    rcases cases x hx with rfl | rfl
    · simp [χ]
    · simp [χ, negOne]
  have h := @congruence 2 3 (by decide) hp (by decide) ℚ M
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    hK hM ζ hζ
    P hP h3 Q hQ hQP (ZMod 3) inferInstance inferInstance inferInstance reduce hreduce rfl χ hχ 1
  have digitOne : digit 2 3 1 0 = 1 := by decide
  have exponentOne : ((- (1 : ℤ)) % (2 : ℤ)).toNat = 1 := by decide
  dsimp only at h
  simp only [Nat.cast_ofNat, hr, Finset.sum_range_one, Finset.prod_range_one, digitOne, exponentOne,
    Nat.factorial_one, Nat.cast_one, one_mul, pow_one, Algebra.trace_self_apply] at h
  let summand : ZMod 3 → 𝓞 M := fun x =>
    if x = 0 then 0 else
      algebraMap (𝓞 ℚ) (𝓞 M) (χ x) * z ^ x.val
  have hmem : (∑ x, summand x) - (z - 1) ∈ Q ^ 2 := by
    simpa only [summand, z, inferInstance, Nat.reduceAdd] using h
  have hsum : (∑ x, summand x) = z - z ^ 2 := by
    calc
      _ = summand 0 + summand 1 + summand 2 := Fin.sum_univ_three summand
      _ = _ := by
        simp [summand, χ, show (1 : ZMod 3) ≠ 0 by decide,
          show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide,
          show (1 : ZMod 3).val = 1 by decide, show (2 : ZMod 3).val = 2 by decide,
          sub_eq_add_neg]
  rw [hsum, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  obtain ⟨u, hu⟩ := hmem
  have hz : z - 1 ≠ 0 := by
    exact sub_ne_zero.mpr (hζ.toInteger_isPrimitiveRoot.ne_one (by decide))
  have hcancel : -(z + 1) = (z - 1) * u := by
    apply mul_left_cancel₀ hz
    calc
      (z - 1) * -(z + 1) = z - z ^ 2 - (z - 1) := by ring
      _ = (z - 1) ^ 2 * u := hu
      _ = (z - 1) * ((z - 1) * u) := by ring
  have hdvd : z - 1 ∣ z + 1 := dvd_neg.mp ⟨u, hcancel⟩
  have htwo : z - 1 ∣ (2 : 𝓞 M) := by
    convert dvd_sub hdvd (dvd_refl (z - 1)) using 1
    ring
  exact IsCyclotomicExtension.Rat.two_not_mem_span_zeta_sub_one' 3 hζ (by decide)
    (Ideal.mem_span_singleton.mpr htwo)
