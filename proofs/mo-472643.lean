import OMAStatements.S_mo_472643

namespace OMA.S_mo_472643

lemma freyCurve_discriminant (a b : ℤ) (p : ℕ) :
    (freyCurve a b p).Δ = 16 * (a ^ p) ^ 2 * (b ^ p) ^ 2 * (a ^ p + b ^ p) ^ 2 := by
  simp only [freyCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma freyCurve_c₄ (a b : ℤ) (p : ℕ) :
    (freyCurve a b p).c₄ = 16 * ((a ^ p) ^ 2 + a ^ p * b ^ p + (b ^ p) ^ 2) := by
  simp only [freyCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

end OMA.S_mo_472643

open OMA.S_mo_472643

theorem OMA.solution : type_of% @OMA.S_mo_472643.main := by
  intro a b c p ℓ hp _ hℓ hℓ₂ ⟨hab, hac, _⟩ hsum
  let : Fact (Nat.Prime ℓ) := ⟨hℓ⟩
  have hp0 : p ≠ 0 := hp.ne_zero
  have htwo : (2 : ZMod ℓ) ≠ 0 := by
    intro h
    have hdvd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp h
    exact hℓ₂ ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp hdvd)
  have hsixteen : (16 : ZMod ℓ) ≠ 0 := by
    have h : (16 : ZMod ℓ) = 2 ^ 4 := by norm_num
    rw [h]
    exact pow_ne_zero 4 htwo
  have hsum' : (a : ZMod ℓ) ^ p + (b : ZMod ℓ) ^ p + (c : ZMod ℓ) ^ p = 0 := by
    simpa only [Int.cast_add, Int.cast_pow, Int.cast_zero] using
      congrArg (fun n : ℤ => (n : ZMod ℓ)) hsum
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, freyCurve_discriminant, freyCurve_c₄,
    Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_ofNat]
  constructor
  · intro hprod
    obtain ⟨habne, hc⟩ := mul_ne_zero_iff.mp hprod
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp habne
    have hneg : (a : ZMod ℓ) ^ p + (b : ZMod ℓ) ^ p = -((c : ZMod ℓ) ^ p) := by
      linear_combination hsum'
    rw [hneg]
    have hA := pow_ne_zero 2 (pow_ne_zero p ha)
    have hB := pow_ne_zero 2 (pow_ne_zero p hb)
    have hC := pow_ne_zero 2 (neg_ne_zero.mpr (pow_ne_zero p hc))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hsixteen hA) hB) hC
  · intro hprod
    have hab' : IsCoprime (a : ZMod ℓ) (b : ZMod ℓ) := hab.intCast
    have hac' : IsCoprime (a : ZMod ℓ) (c : ZMod ℓ) := hac.intCast
    apply mul_ne_zero hsixteen
    rcases mul_eq_zero.mp hprod with hab0 | hc0
    · rcases mul_eq_zero.mp hab0 with ha0 | hb0
      · have hb := hab'.ne_zero_or_ne_zero.resolve_left (fun ha => ha ha0)
        simpa [ha0, hp0] using pow_ne_zero 2 (pow_ne_zero p hb)
      · have ha := hab'.ne_zero_or_ne_zero.resolve_right (fun hb => hb hb0)
        simpa [hb0, hp0] using pow_ne_zero 2 (pow_ne_zero p ha)
    · have ha := hac'.ne_zero_or_ne_zero.resolve_right (fun hc => hc hc0)
      have habsum : (a : ZMod ℓ) ^ p + (b : ZMod ℓ) ^ p = 0 := by
        simpa only [hc0, zero_pow hp0, add_zero] using hsum'
      have hquad :
          ((a : ZMod ℓ) ^ p) ^ 2 + (a : ZMod ℓ) ^ p * (b : ZMod ℓ) ^ p +
            ((b : ZMod ℓ) ^ p) ^ 2 = ((a : ZMod ℓ) ^ p) ^ 2 := by
        linear_combination (b : ZMod ℓ) ^ p * habsum
      rw [hquad]
      exact pow_ne_zero 2 (pow_ne_zero p ha)
