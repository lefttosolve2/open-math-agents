import OMAReductions.R_mo_393993_R1_H1_R1

-- Uses the corrected factorial and CRT argument from reductions/mo-393993.R1.lean, Apache-2.0.

private abbrev modulus : ℕ := 5 ^ 256
private abbrev half : ℕ := (modulus + 1) / 2

private lemma half_cast : (half : ZMod modulus) = (2 : ZMod modulus)⁻¹ :=
  (ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide +kernel)).symm

private abbrev corrected (a : ℕ) : ZMod modulus :=
  ((a / 5 ^ padicValNat 5 a : ℕ) : ZMod modulus) * (2 : ZMod modulus)⁻¹ ^ padicValNat 5 a

private lemma reorder {M : Type*} [CommMonoid M] (a b c d : M) :
    a * (b * c * d) = c * d * (a * b) := by ac_rfl

theorem OMA.solution : OMA.R_mo_393993_R1_H1_R1.H1 := by
  intro r initial step n hn
  have invariant (i : ℕ) : (2 : ZMod modulus) ^ 256 * (r i : ZMod modulus) =
      corrected i.factorial := by
    induction i with
    | zero =>
      rw [initial]
      change (2 : ZMod modulus) ^ 256 * ↑(half ^ 256 % modulus) = corrected 1
      rw [ZMod.natCast_mod, Nat.cast_pow, half_cast, ← mul_pow,
        ZMod.mul_inv_of_unit _ (Fact393.two_unit 256), one_pow]
      exact (Fact393.corrected_one 256).symm
    | succ i ih =>
      rw [Nat.factorial_succ, show corrected ((i+1) * i.factorial) =
        corrected (i+1) * corrected i.factorial from
          Fact393.corrected_mul 256 (Nat.succ_ne_zero i) (Nat.factorial_ne_zero i), step i]
      change (2 : ZMod modulus) ^ 256 * ↑(r i * ((i+1) / 5 ^ padicValNat 5 (i+1)) *
        (half ^ padicValNat 5 (i+1) % modulus) % modulus) = _
      simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, half_cast]
      rw [← ih]
      exact reorder ..
  let X := n.factorial / 10 ^ padicValNat 10 n.factorial
  have five : X ≡ 2^256 * r n [MOD 5^256] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact (Fact393.corrected_factorial_eq 256 n).symm.trans (invariant n).symm
  have two : X ≡ 2^256 * r n [MOD 2^256] :=
    (Nat.modEq_zero_iff_dvd.mpr (Fact393.stripped_divisible (by omega : 4*(256+1) ≤ n))).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  have both := (Nat.modEq_and_modEq_iff_modEq_mul
    ((show Nat.Coprime 2 5 by decide).pow 256 256)).mp ⟨two, five⟩
  have bound : r n < modulus := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [step]
    exact Nat.mod_lt _ (by decide)
  rw [← mul_pow, show 2 * 5 = 10 by decide] at both
  apply Eq.trans both
  apply Nat.mod_eq_of_lt
  rw [show (10:ℕ) = 2 * 5 by decide, mul_pow]
  exact Nat.mul_lt_mul_of_pos_left bound (by positivity)
