import OMAStatements.S_mo_383048
import Mathlib

namespace OMAProof383048

instance fact7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩

lemma exists_sq_two : ∃ z : ℤ_[7], z ^ 2 = 2 := by
  have h1 : Polynomial.aeval (3 : ℤ_[7]) (Polynomial.X ^ 2 - Polynomial.C 2 : Polynomial ℤ_[7])
      = ((7 : ℕ) : ℤ_[7]) := by
    simp; norm_num
  have h2 : Polynomial.aeval (3 : ℤ_[7])
      (Polynomial.derivative (Polynomial.X ^ 2 - Polynomial.C 2 : Polynomial ℤ_[7]))
      = ((6 : ℕ) : ℤ_[7]) := by
    simp; norm_num
  have hn : ‖Polynomial.aeval (3 : ℤ_[7]) (Polynomial.X ^ 2 - Polynomial.C 2 : Polynomial ℤ_[7])‖
      < ‖Polynomial.aeval (3 : ℤ_[7])
        (Polynomial.derivative (Polynomial.X ^ 2 - Polynomial.C 2 : Polynomial ℤ_[7]))‖ ^ 2 := by
    rw [h1, h2, PadicInt.norm_p, PadicInt.norm_natCast_eq_one_iff.mpr (by norm_num)]
    norm_num
  obtain ⟨z, hz, -⟩ := hensels_lemma hn
  refine ⟨z, ?_⟩
  simp at hz
  linear_combination hz

lemma no_sq_two (y : ℤ_[2]) (a : ℤ) (ha : a ≠ 0) : y ^ 2 ≠ 2 * (a : ℤ_[2]) ^ 2 := by
  intro h
  have ha' : (a : ℤ_[2]) ≠ 0 := by exact_mod_cast ha
  have h2 : (2 : ℤ_[2]) ≠ 0 := by norm_num
  have hv := congrArg PadicInt.valuation h
  have h2v : PadicInt.valuation (2 : ℤ_[2]) = 1 := by
    have := PadicInt.valuation_p (p := 2)
    simpa using this
  rw [PadicInt.valuation_pow, PadicInt.valuation_mul h2 (pow_ne_zero 2 ha'),
    PadicInt.valuation_pow, h2v] at hv
  omega

lemma den_ne_zero (p : ℕ) [Fact p.Prime] {a : ℤ} (ha : a ∈ OMA.S_mo_383048.denominators p) :
    a ≠ 0 := by
  rintro rfl
  simp [OMA.S_mo_383048.denominators, IsUnit.mem_submonoid_iff] at ha

end OMAProof383048

theorem OMA.solution : type_of% @OMA.S_mo_383048.main := by
  rintro ⟨S, _, _, hS⟩
  obtain ⟨e7⟩ := hS 7
  obtain ⟨e2⟩ := hS 2
  obtain ⟨z, hz⟩ := OMAProof383048.exists_sq_two
  obtain ⟨⟨s, m⟩, hsm⟩ := IsLocalization.surj
    ((OMA.S_mo_383048.denominators 7).map (Int.castRingHom S)) (e7.symm z)
  simp only at hsm
  have hx : (e7.symm z) ^ 2 = 2 := by
    rw [← map_pow, hz, map_ofNat]
  have h1 : algebraMap S (Localization ((OMA.S_mo_383048.denominators 7).map (Int.castRingHom S)))
      (s ^ 2 - 2 * (m : S) ^ 2) = 0 := by
    rw [map_sub, map_pow, map_mul, map_pow, ← hsm, map_ofNat]
    linear_combination (algebraMap S
      (Localization ((OMA.S_mo_383048.denominators 7).map (Int.castRingHom S))) m) ^ 2 * hx
  obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff
    ((OMA.S_mo_383048.denominators 7).map (Int.castRingHom S)) _ _).mp h1
  obtain ⟨a, ha, ha'⟩ := m.2
  obtain ⟨b, hb, hb'⟩ := t.2
  have ha0 : a ≠ 0 := OMAProof383048.den_ne_zero 7 ha
  have hb0 : b ≠ 0 := OMAProof383048.den_ne_zero 7 hb
  have h2 := congrArg ((e2 : _ →+* ℤ_[2]).comp (algebraMap S
    (Localization ((OMA.S_mo_383048.denominators 2).map (Int.castRingHom S))))) ht
  rw [← ha', ← hb'] at h2
  simp only [map_mul, map_sub, map_pow, map_ofNat, map_zero, eq_intCast, map_intCast,
    mul_eq_zero] at h2
  rcases h2 with h2 | h2
  · exact hb0 (by exact_mod_cast h2)
  · have h3 : ((e2 : _ →+* ℤ_[2]).comp (algebraMap S
        (Localization ((OMA.S_mo_383048.denominators 2).map (Int.castRingHom S)))) s) ^ 2
        = 2 * (a : ℤ_[2]) ^ 2 := by
      linear_combination h2
    exact OMAProof383048.no_sq_two _ a ha0 h3
