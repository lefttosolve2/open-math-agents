import OMAStatements.S_mo_383048

open PadicInt

namespace MO383048

lemma no_sol3 (n : ℕ) : ∀ (d : ℤ), d.natAbs ≤ n → d ≠ 0 → ∀ y : ℤ_[3], y ^ 2 + 7 * (d : ℤ_[3]) ^ 2 ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro d hd hd0 y hy
    by_cases h3 : (3 : ℤ) ∣ d
    · obtain ⟨d', rfl⟩ := h3
      have h1 : PadicInt.toZMod y ^ 2 = 0 := by
        have := congrArg PadicInt.toZMod hy
        simp only [map_add, map_mul, map_pow, map_intCast, map_zero, map_ofNat, Int.cast_mul] at this
        have h30 : ((3 : ℤ) : ZMod 3) = 0 := by decide
        rw [h30] at this
        simpa using this
      have hy0 : y ∈ IsLocalRing.maximalIdeal ℤ_[3] := by
        rw [← PadicInt.ker_toZMod, RingHom.mem_ker]
        exact pow_eq_zero_iff (by norm_num) |>.mp h1
      rw [PadicInt.maximalIdeal_eq_span_p] at hy0
      obtain ⟨y', rfl⟩ := Ideal.mem_span_singleton'.mp hy0
      have h9 : (9 : ℤ_[3]) * (y' ^ 2 + 7 * (d' : ℤ_[3]) ^ 2) = 0 := by
        push_cast at hy
        linear_combination hy
      have h9' : (9 : ℤ_[3]) ≠ 0 := by norm_num
      have hd' : d' ≠ 0 := by rintro rfl; simp at hd0
      have hlt : d'.natAbs < n := by
        have : (3 * d').natAbs = 3 * d'.natAbs := by rw [Int.natAbs_mul]; rfl
        have : 0 < d'.natAbs := Int.natAbs_pos.mpr hd'
        omega
      exact ih d'.natAbs hlt d' le_rfl hd' y' ((mul_eq_zero.mp h9).resolve_left h9')
    · have h1 := congrArg PadicInt.toZMod hy
      simp only [map_add, map_mul, map_pow, map_intCast, map_zero, map_ofNat] at h1
      have h2 : (d : ZMod 3) ≠ 0 := by
        rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      generalize PadicInt.toZMod y = a at h1
      generalize (d : ZMod 3) = b at h1 h2
      revert a b; decide

lemma sq2 : ∃ z : ℤ_[2], z ^ 2 + 7 = 0 := by
  have h := hensels_lemma (p := 2) (F := (Polynomial.X ^ 2 + Polynomial.C 7 : Polynomial ℤ)) (a := 1) ?_
  · obtain ⟨z, hz, -⟩ := h
    refine ⟨z, ?_⟩
    simpa [map_ofNat] using hz
  · have e1 : Polynomial.aeval (1 : ℤ_[2]) (Polynomial.X ^ 2 + Polynomial.C 7 : Polynomial ℤ) = ((2 : ℕ) : ℤ_[2]) ^ 3 := by
      simp [map_ofNat]; norm_num
    have e2 : Polynomial.aeval (1 : ℤ_[2]) (Polynomial.derivative (Polynomial.X ^ 2 + Polynomial.C 7 : Polynomial ℤ)) = ((2 : ℕ) : ℤ_[2]) := by
      simp [map_ofNat]
    rw [e1, e2, PadicInt.norm_p_pow, PadicInt.norm_p]
    norm_num

theorem sol : type_of% @OMA.S_mo_383048.main := by
  rintro ⟨S, _, _, hS⟩
  obtain ⟨e2⟩ := @hS 2 ⟨Nat.prime_two⟩
  obtain ⟨e3⟩ := @hS 3 ⟨Nat.prime_three⟩
  obtain ⟨z, hz⟩ := sq2
  set M2 := (OMA.S_mo_383048.denominators 2).map (Int.castRingHom S) with hM2
  set M3 := (OMA.S_mo_383048.denominators 3).map (Int.castRingHom S) with hM3
  obtain ⟨⟨s, d⟩, hsd⟩ := IsLocalization.mk'_surjective M2 (e2.symm z)
  have h : (IsLocalization.mk' (Localization M2) s d) ^ 2 + 7 = 0 := by
    have hsd' : IsLocalization.mk' (Localization M2) s d = e2.symm z := hsd
    rw [hsd']; apply e2.injective; simp [map_ofNat e2 7, hz]
  have h' : algebraMap S (Localization M2) (s ^ 2 + 7 * (d : S) ^ 2) = 0 := by
    have hd := IsLocalization.mk'_spec (Localization M2) s d
    have : algebraMap S (Localization M2) (s ^ 2 + 7 * (d : S) ^ 2)
        = (algebraMap S (Localization M2) (d : S)) ^ 2 * ((IsLocalization.mk' (Localization M2) s d) ^ 2 + 7) := by
      rw [map_add, map_mul, map_pow, map_pow, map_ofNat, ← hd]; ring
    rw [this, h, mul_zero]
  obtain ⟨⟨c, hc⟩, hc0⟩ := (IsLocalization.map_eq_zero_iff M2 _ _).mp h'
  obtain ⟨k, hk, rfl⟩ := Submonoid.mem_map.mp hc
  obtain ⟨k', hk', hd⟩ := Submonoid.mem_map.mp d.2
  have hc0' : (k : S) * (s ^ 2 + 7 * (k' : S) ^ 2) = 0 := by
    have := hc0
    rw [← hd] at this
    simpa using this
  let f3 : S →+* ℤ_[3] := e3.toRingHom.comp (algebraMap S (Localization M3))
  have := congrArg f3 hc0'
  simp only [map_mul, map_add, map_pow, map_zero, map_intCast, map_ofNat] at this
  have hkne : (k : ℤ_[3]) ≠ 0 := by
    rw [Ne, Int.cast_eq_zero]
    rintro rfl
    rw [OMA.S_mo_383048.denominators, Submonoid.mem_comap, IsUnit.mem_submonoid_iff] at hk
    simp at hk
  have hk'ne : k' ≠ 0 := by
    rintro rfl
    rw [OMA.S_mo_383048.denominators, Submonoid.mem_comap, IsUnit.mem_submonoid_iff] at hk'
    simp at hk'
  exact no_sol3 k'.natAbs k' le_rfl hk'ne (f3 s) ((mul_eq_zero.mp this).resolve_left hkne)

end MO383048

theorem OMA.solution : type_of% @OMA.S_mo_383048.main := MO383048.sol
