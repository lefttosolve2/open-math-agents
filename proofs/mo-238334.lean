import OMAStatements.S_mo_238334
import Mathlib

/-!
1. Localisation of the exact sequence: well-definedness by applying `iStar`,
   injectivity by lifting the kernel element through `j` and killing it with an
   element of `S`, surjectivity by killing `δ y` and lifting through `iStar`.
2-3. Coefficient computations in `ℤ[X]`, using that `p ≥ 2` does not divide `1`.
4-5. Bezout (resp. invertibility of `p`) forces `x * y = 0` (resp. `x = 0`),
   so `0 ∈ S` and every module is killed by `0`.
-/

open OMA.S_mo_238334 in
theorem OMA.solution : type_of% @OMA.S_mo_238334.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R H_rel H_X H_F H_rel' _ _ _ _ _ _ _ _ _ S j iStar δ hexact₁ hexact₂ hloc₁ hloc₂
    unfold isLocZero at hloc₁ hloc₂
    unfold locRel locMap
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨m₁, s₁⟩ ⟨m₂, s₂⟩ ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have h := congrArg iStar ht
      simpa using h
    · rintro ⟨m₁, s₁⟩ ⟨m₂, s₂⟩ ⟨t, ht⟩
      have hw : iStar ((t : R) • ((s₂ : R) • m₁ - (s₁ : R) • m₂)) = 0 := by simpa using ht
      obtain ⟨u, hu⟩ := (hexact₁ _).1 hw
      obtain ⟨s', hs'⟩ := hloc₁ u
      refine ⟨s' * t, ?_⟩
      have h2 : (s' : R) • ((t : R) • ((s₂ : R) • m₁ - (s₁ : R) • m₂)) = 0 := by
        rw [← hu, ← map_smul j, hs', map_zero]
      rw [Submonoid.coe_mul, mul_smul]
      exact h2
    · rintro ⟨y, sy⟩
      obtain ⟨s, hs⟩ := hloc₂ (δ y)
      have hδ : δ ((s : R) • y) = 0 := by rw [map_smul, hs]
      obtain ⟨x, hx⟩ := (hexact₂ _).1 hδ
      refine ⟨(x, s * sy), 1, ?_⟩
      simp only [Submonoid.coe_one, one_smul, Submonoid.coe_mul, hx]
      rw [mul_comm, mul_smul, sub_self]
  · intro p hp
    unfold zpRel
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨h0, -⟩
      simp at h0
      omega
    · rintro ⟨-, h1⟩
      have h := h1 1 le_rfl
      rw [Polynomial.coeff_X_one, Polynomial.coeff_zero, sub_zero] at h
      have := Int.eq_one_of_dvd_one (by positivity) h
      omega
    · refine ⟨?_, ?_⟩
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero, Polynomial.coeff_zero]
      · intro n _
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero, sub_zero]
        exact dvd_mul_right _ _
  · intro p hp
    unfold zpRel
    refine ⟨?_, ?_⟩
    · intro s hs
      refine ⟨?_, ?_⟩
      · rw [Polynomial.coeff_C_mul, hs, mul_zero, Polynomial.coeff_zero]
      · intro n _
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero, sub_zero]
        exact dvd_mul_right _ _
    · intro k
      rintro ⟨h0, h1⟩
      rcases k with _ | k
      · simp at h0
      · have h := h1 (k + 1) (by omega)
        rw [Polynomial.coeff_X_pow_self, Polynomial.coeff_zero, sub_zero] at h
        have := Int.eq_one_of_dvd_one (by positivity) h
        omega
  · intro R _ p q a b hcop x y hpx hqy S hxS hyS
    obtain ⟨r₁, h₁⟩ := hxS
    obtain ⟨r₂, h₂⟩ := hyS
    have hxy : x * y = 0 := by
      have e : ((a * p + b * q : ℤ) : R) = 1 := by rw [hcop, Int.cast_one]
      have e2 : x * y = (a : R) * ((p : R) * x) * y + (b : R) * x * ((q : R) * y) := by
        calc x * y = ((a * p + b * q : ℤ) : R) * (x * y) := by rw [e, one_mul]
          _ = _ := by push_cast; ring
      rw [e2, hpx, hqy]
      ring
    have h0 : (0 : R) ∈ S := by
      have := S.mul_mem h₁ h₂
      rwa [mul_mul_mul_comm, hxy, mul_zero] at this
    refine ⟨h0, ?_⟩
    intro M _ _ m
    exact ⟨⟨0, h0⟩, zero_smul R m⟩
  · intro R _ p u hpu x hpx S hxS
    have hx : x = 0 := by
      calc x = u * p * x := by rw [hpu, one_mul]
        _ = u * (p * x) := mul_assoc _ _ _
        _ = 0 := by rw [hpx, mul_zero]
    obtain ⟨r, hr⟩ := hxS
    have h0 : (0 : R) ∈ S := by rwa [hx, mul_zero] at hr
    refine ⟨hx, h0, ?_⟩
    intro M _ _ m
    exact ⟨⟨0, h0⟩, zero_smul R m⟩
