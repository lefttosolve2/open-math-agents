import OMAStatements.S_mo_383048
import Mathlib

namespace OMA.X_mo_383048

open OMA.S_mo_383048 Polynomial

instance fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- No square root of `-2` up to an integer denominator in the 5-adic integers. -/
theorem no_sqrt (k : ℕ) : ∀ t : ℤ_[5], t ^ 2 = -2 * (k : ℤ_[5]) ^ 2 → k = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro t ht
    by_contra hk
    have h1 := congrArg (PadicInt.toZMod (p := 5)) ht
    simp only [map_pow, map_mul, map_neg, map_natCast, map_ofNat] at h1
    have key : ∀ a b : ZMod 5, a ^ 2 = -2 * b ^ 2 → a = 0 ∧ b = 0 := by decide
    obtain ⟨ha, hb⟩ := key _ _ h1
    rw [ZMod.natCast_eq_zero_iff] at hb
    obtain ⟨k', rfl⟩ := hb
    have ht' : t ∈ Ideal.span {(5 : ℤ_[5])} := by
      have h5 : ((5 : ℕ) : ℤ_[5]) = 5 := by norm_num
      rw [← h5, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
      exact ha
    obtain ⟨t', rfl⟩ := Ideal.mem_span_singleton'.1 ht'
    have h25 : (25 : ℤ_[5]) ≠ 0 := by norm_num
    have h2 : t' ^ 2 = -2 * (k' : ℤ_[5]) ^ 2 := by
      apply mul_left_cancel₀ h25
      push_cast at ht
      linear_combination ht
    have := ih k' (by omega) t' h2
    omega

/-- A square root of `-2` in the 3-adic integers. -/
theorem exists_sqrt : ∃ y : ℤ_[3], y ^ 2 = -2 := by
  have h2 : ‖(2 : ℤ_[3])‖ = 1 := by
    have hle : ‖(2 : ℤ_[3])‖ ≤ 1 := PadicInt.norm_le_one _
    have hnl : ¬ ‖((2 : ℤ) : ℤ_[3])‖ < 1 := by
      rw [PadicInt.norm_int_lt_one_iff_dvd]; norm_num
    have h2' : ((2 : ℤ) : ℤ_[3]) = 2 := by norm_num
    rw [h2'] at hnl
    exact le_antisymm hle (not_lt.1 hnl)
  have h3 : ‖(3 : ℤ_[3])‖ < 1 := by
    have : ‖((3 : ℤ) : ℤ_[3])‖ < 1 := by
      rw [PadicInt.norm_int_lt_one_iff_dvd]; norm_num
    simpa using this
  have hH := hensels_lemma (p := 3) (R := ℤ) (F := (X ^ 2 + C 2 : ℤ[X])) (a := (1 : ℤ_[3]))
    (by
      have e1 : (aeval (1 : ℤ_[3])) (X ^ 2 + C 2 : ℤ[X]) = 3 := by
        simp [map_ofNat]; norm_num
      have e2 : (aeval (1 : ℤ_[3])) (derivative (X ^ 2 + C 2 : ℤ[X])) = 2 := by
        simp [map_ofNat]
      rw [e1, e2, h2]; simpa using h3)
  obtain ⟨z, hz, -⟩ := hH
  refine ⟨z, ?_⟩
  have : z ^ 2 + 2 = 0 := by simpa [map_ofNat] using hz
  linear_combination this

theorem den_ne_zero (p : ℕ) [Fact p.Prime] {j : ℤ} (hj : j ∈ denominators p) : j ≠ 0 := by
  rintro rfl
  have h : IsUnit ((Int.castRingHom (ZMod p)) 0) := hj
  simp at h

end OMA.X_mo_383048

open OMA.S_mo_383048 OMA.X_mo_383048 in
theorem OMA.solution : type_of% @OMA.S_mo_383048.main := by
  rintro ⟨S, instS, -, hG⟩
  obtain ⟨e3⟩ := hG 3
  obtain ⟨e5⟩ := hG 5
  obtain ⟨y, hy⟩ := exists_sqrt
  let f3 : S →+* ℤ_[3] := e3.toRingHom.comp (algebraMap S _)
  let f5 : S →+* ℤ_[5] := e5.toRingHom.comp (algebraMap S _)
  -- write y as a fraction
  obtain ⟨⟨s, m⟩, hsm⟩ := IsLocalization.surj
    ((denominators 3).map (Int.castRingHom S)) (e3.symm y)
  obtain ⟨k, hk, hkm⟩ := m.2
  have hk0 : k ≠ 0 := den_ne_zero 3 hk
  simp only at hsm
  have h1 : y * f3 ((Int.castRingHom S) k) = f3 s := by
    have h := congrArg e3 hsm
    rw [map_mul, RingEquiv.apply_symm_apply, ← hkm] at h
    exact h
  have h1' : y * (k : ℤ_[3]) = f3 s := by
    rw [← h1]; simp
  have hzero : f3 (s ^ 2 + 2 * (k : S) ^ 2) = 0 := by
    simp only [map_add, map_mul, map_pow, map_ofNat, map_intCast]
    rw [← h1']
    linear_combination (k : ℤ_[3]) ^ 2 * hy
  have hzero' : algebraMap S (Localization ((denominators 3).map (Int.castRingHom S)))
      (s ^ 2 + 2 * (k : S) ^ 2) = 0 := by
    apply e3.injective
    rw [map_zero]
    exact hzero
  rw [IsLocalization.map_eq_zero_iff ((denominators 3).map (Int.castRingHom S))] at hzero'
  obtain ⟨m', hm'⟩ := hzero'
  obtain ⟨j, hj, hjm⟩ := m'.2
  have hj0 : j ≠ 0 := den_ne_zero 3 hj
  rw [← hjm] at hm'
  have h5 := congrArg f5 hm'
  simp only [map_add, map_mul, map_pow, map_ofNat, map_intCast, map_zero, eq_intCast] at h5
  have hj5 : (j : ℤ_[5]) ≠ 0 := by exact_mod_cast hj0
  have h6 : f5 s ^ 2 + 2 * (k : ℤ_[5]) ^ 2 = 0 := by
    rcases mul_eq_zero.1 h5 with h | h
    · exact absurd h hj5
    · exact h
  have h7 : ((k.natAbs : ℕ) : ℤ_[5]) ^ 2 = (k : ℤ_[5]) ^ 2 := by
    have h := Int.natAbs_sq k
    have h' := congrArg (Int.cast : ℤ → ℤ_[5]) h
    simpa only [Int.cast_pow, Int.cast_natCast] using h'
  have h8 := no_sqrt k.natAbs (f5 s) (by rw [h7]; linear_combination h6)
  exact hk0 (Int.natAbs_eq_zero.1 h8)
