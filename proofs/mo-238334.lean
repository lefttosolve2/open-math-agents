import OMAStatements.S_mo_238334
import Mathlib.Tactic
/-- Direct algebra: torsion kernels/cokernels die after localization; coefficient checks for the ℤ[X] examples; coprimality forces 0 ∈ S. -/
theorem OMA.solution : type_of% @OMA.S_mo_238334.main := by
  open OMA.S_mo_238334 in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R H_rel H_X H_F H_rel' _ _ _ _ _ _ _ _ _ S j iStar δ hexact₁ hexact₂ hloc₁ hloc₂
    refine ⟨?_, ?_, ?_⟩
    · rintro a b ⟨t, ht⟩
      refine ⟨t, ?_⟩
      simp only [locMap]
      rw [← map_smul, ← map_smul, ← map_sub, ← map_smul, ht, map_zero]
    · rintro a b ⟨t, ht⟩
      simp only [locMap] at ht
      rw [← map_smul, ← map_smul, ← map_sub, ← map_smul] at ht
      obtain ⟨u, hu⟩ := (hexact₁ _).1 ht
      obtain ⟨s, hs⟩ := hloc₁ u
      refine ⟨s * t, ?_⟩
      rw [Submonoid.coe_mul, mul_smul, ← hu, ← map_smul, hs, map_zero]
    · rintro ⟨y, s0⟩
      obtain ⟨s, hs⟩ := hloc₂ (δ y)
      rw [← map_smul] at hs
      obtain ⟨x, hx⟩ := (hexact₂ _).1 hs
      refine ⟨(x, s0 * s), 1, ?_⟩
      simp only [locMap, OneMemClass.coe_one, one_smul, Submonoid.coe_mul, hx]
      rw [smul_smul, mul_comm, sub_self]
  · intro p hp
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨h0, -⟩
      simp at h0
      omega
    · rintro ⟨-, h1⟩
      have := h1 1 le_rfl
      simp at this
      have := Int.eq_one_of_dvd_one (by positivity) this
      omega
    · refine ⟨by simp, fun n _ => ?_⟩
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_zero, sub_zero]
      exact Dvd.intro _ rfl
  · intro p hp
    refine ⟨fun s hs => ⟨by simp [hs], fun n _ => ?_⟩, fun k => ?_⟩
    · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_zero, sub_zero]
      exact Dvd.intro _ rfl
    · rintro ⟨h0, h1⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at h0
      · have := h1 k hk
        simp at this
        have := Int.eq_one_of_dvd_one (by positivity) this
        omega
  · intro R _ p q a b hcop x y hpx hqy S ⟨r₁, h₁⟩ ⟨r₂, h₂⟩
    have h0 : (r₁ * x) * (r₂ * y) = 0 := by
      have : (r₁ * x) * (r₂ * y) = (r₁ * x) * (r₂ * y) * ((a : R) * p + (b : R) * q) := by
        have := congrArg (fun z : ℤ => (z : R)) hcop
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] at this
        rw [this, mul_one]
      rw [this]
      linear_combination (r₁ * r₂ * a * y) * hpx + (r₁ * r₂ * b * x) * hqy
    have hS : (0 : R) ∈ S := h0 ▸ S.mul_mem h₁ h₂
    exact ⟨hS, fun {M} _ _ m => ⟨⟨0, hS⟩, zero_smul R m⟩⟩
  · intro R _ p u hpu x hpx S ⟨r, hr⟩
    have hx : x = 0 := by
      calc x = (u * p) * x := by rw [hpu, one_mul]
        _ = 0 := by rw [mul_assoc, hpx, mul_zero]
    have hS : (0 : R) ∈ S := by simpa [hx] using hr
    exact ⟨hx, hS, fun {M} _ _ m => ⟨⟨0, hS⟩, zero_smul R m⟩⟩
