import OMAStatements.S_mo_472643

open OMA.S_mo_472643 WeierstrassCurve

namespace OMA.FreyReduction

private lemma discr (a b : ℤ) (p : ℕ) : (freyCurve a b p).Δ =
    2^4 * (a^p * b^p * (a^p + b^p))^2 := by
  unfold Δ b₂ b₄ b₆ b₈ freyCurve
  ring

private lemma invariant (a b : ℤ) (p : ℕ) : (freyCurve a b p).c₄ =
    2^4 * ((a^p)^2 + a^p*b^p + (b^p)^2) := by
  unfold c₄ b₂ b₄ freyCurve
  ring

end OMA.FreyReduction

theorem OMA.solution : type_of% @OMA.S_mo_472643.main := by
  intro a b c p ℓ hp _ hℓ hodd habc he
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  haveI : NeZero (2 : ZMod ℓ) := by
    constructor
    change ((2 : ℕ) : ZMod ℓ) ≠ 0
    intro hz
    have h := (ZMod.natCast_eq_zero_iff 2 ℓ).mp hz
    exact hodd ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hℓ.ne_one)
  let A := (a : ZMod ℓ)^p
  let B := (b : ZMod ℓ)^p
  let C := (c : ZMod ℓ)^p
  have he' : A + B + C = 0 := by
    simpa only [A, B, C, Int.cast_add, Int.cast_pow, Int.cast_zero] using
      congrArg (fun v : ℤ => (v : ZMod ℓ)) he
  have pair : A ≠ 0 ∨ B ≠ 0 := by
    by_contra! h
    obtain ⟨u,v,hu⟩ := habc.1.map (Int.castRingHom (ZMod ℓ))
    have ha : (a : ZMod ℓ) = 0 := (pow_eq_zero_iff hp.ne_zero).mp h.1
    have hb : (b : ZMod ℓ) = 0 := (pow_eq_zero_iff hp.ne_zero).mp h.2
    change u * (a : ZMod ℓ) + v * (b : ZMod ℓ) = 1 at hu
    simp [ha,hb] at hu
  rw [FreyReduction.discr, FreyReduction.invariant]
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, Int.cast_pow,
    Int.cast_add, Int.cast_ofNat]
  change ((a : ZMod ℓ) * b * c ≠ 0 → 2^4 * (A*B*(A+B))^2 ≠ 0) ∧
    ((a : ZMod ℓ) * b * c = 0 → 2^4 * (A^2 + A*B + B^2) ≠ 0)
  have hab : A+B = -C := by linear_combination he'
  constructor
  · intro h
    simp only [mul_ne_zero_iff] at h
    rw [hab]
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero)
      (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h.1.1)
        (pow_ne_zero _ h.1.2)) (neg_ne_zero.mpr (pow_ne_zero _ h.2))))
  · intro h
    apply mul_ne_zero (pow_ne_zero _ two_ne_zero)
    rcases (mul_eq_zero.mp h) with h | hc
    · rcases mul_eq_zero.mp h with ha | hb
      · have hA : A = 0 := by simp [A, ha, hp.ne_zero]
        simpa [hA] using pow_ne_zero 2 (pair.resolve_left (not_not_intro hA))
      · have hB : B = 0 := by simp [B, hb, hp.ne_zero]
        simpa [hB] using pow_ne_zero 2 (pair.resolve_right (not_not_intro hB))
    · have hC : C = 0 := by simp [C, hc, hp.ne_zero]
      have hB : B = -A := by linear_combination he' - hC
      have hn : A ≠ 0 := by simpa [hB] using pair
      have id : A^2 + A*B + B^2 = A^2 := by rw [hB]; ring
      rw [id]
      exact pow_ne_zero _ hn
