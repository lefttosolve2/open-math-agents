import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1_H2_R1
import Mathlib

/-! Step Erdos366.erdos_366.variants.weaker.R3.H1.R1.H2.R1.H1:
for coprime cube bases the canonical Bezout coefficients are positive and solve
the Thue equation `a*x^3 + 1 = b*y^3`. -/



theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1_H2_R1.H1 := by
  refine (show ∀ x y : ℕ, 1 < x → 1 < y → Nat.Coprime x y →
    let b := (((y^3 : ℕ) : ZMod (x^3))⁻¹).val
    let a := b*y^3 / x^3
    0 < a ∧ 0 < b ∧ a*x^3+1=b*y^3 from ?_)
  intro x y hx hy hxy
  intro b a
  haveI : NeZero (x^3) := ⟨by positivity⟩
  have hx2 : 2 ≤ x := by omega
  have hx31 : 1 < x^3 := by
    have h := Nat.pow_le_pow_left hx2 3
    omega
  have hcop : Nat.Coprime (y^3) (x^3) := (hxy.pow 3 3).symm
  set u : ZMod (x^3) := ((y^3 : ℕ) : ZMod (x^3)) with hu
  have hunit : IsUnit u := by
    rw [hu]
    exact (ZMod.isUnit_iff_coprime (y^3) (x^3)).mpr hcop
  obtain ⟨v, hv⟩ := hunit
  have huval : ((v * v⁻¹ : (ZMod (x^3))ˣ) : ZMod (x^3)) = 1 := by simp
  have huu : u * u⁻¹ = 1 := by
    rw [← hv, ZMod.inv_coe_unit v, ← Units.val_mul]
    exact huval
  have huuinv : u⁻¹ * u = 1 := by rw [mul_comm]; exact huu
  have hbcast : ((b : ℕ) : ZMod (x^3)) = u⁻¹ := ZMod.natCast_zmod_val _
  have hmul : b * y^3 ≡ 1 [MOD x^3] := by
    have hcast : ((b * y^3 : ℕ) : ZMod (x^3)) = ((1 : ℕ) : ZMod (x^3)) := by
      rw [Nat.cast_mul, Nat.cast_one, hbcast, ← hu]
      exact huuinv
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  have hmod : (b * y^3) % x^3 = 1 := by
    have h2 : (b * y^3) % x^3 = 1 % x^3 := hmul
    rwa [Nat.mod_eq_of_lt hx31] at h2
  have hdiv : a * x^3 + 1 = b * y^3 := by
    have h := Nat.div_add_mod (b * y^3) (x^3)
    rw [hmod] at h
    rw [mul_comm (x^3) ((b * y^3) / x^3)] at h
    exact h
  have hbpos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h, Nat.zero_mul] at hdiv
      omega
    · exact h
  have hapos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · exfalso
      rw [h, Nat.zero_mul, Nat.zero_add] at hdiv
      have hy2 : 2 ≤ y := by omega
      have hy8 : 8 ≤ y^3 := by
        have hh := Nat.pow_le_pow_left hy2 3
        simpa using hh
      nlinarith [hbpos, hy8]
    · exact h
  exact ⟨hapos, hbpos, hdiv⟩


