import OMAStatements.S_oeis_a007310

private def P {R : Type*} [CommRing R] (x : R) : R :=
  (x + 1) * (2 * x + 1) *
    (3*x^12 + 18*x^11 + 24*x^10 - 45*x^9 - 81*x^8 + 144*x^7 + 182*x^6 -
      345*x^5 - 217*x^4 + 498*x^3 + 44*x^2 - 315*x + 105)

private lemma powerSum (n : ℕ) :
    90 * ((∑ k ∈ Finset.Icc 1 n, k^14 : ℕ) : ℤ) = n * P (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_add, mul_add, ih]
    push_cast
    unfold P
    ring

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a007310.main := by
  intro n hn
  have h : ∀ a : ZMod 90, (a.val % 6 = 1 ∨ a.val % 6 = 5) ↔ P a = 0 := by
    decide
  have e : ((n : ZMod 90)).val % 6 = n % 6 := by rw [ZMod.val_natCast]; omega
  have hn' : (n : ℤ) ≠ 0 := by positivity
  rw [← e, h, ← Int.natCast_dvd_natCast,
    ← mul_dvd_mul_iff_left (by decide : (90 : ℤ) ≠ 0), powerSum, mul_comm 90 (n : ℤ),
    mul_dvd_mul_iff_left hn', show (90 : ℤ) = ((90 : ℕ) : ℤ) by rfl,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast [P]
  rfl
