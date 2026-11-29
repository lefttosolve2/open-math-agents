import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.GroupTheory.OrderOfElement

-- A prime congruent to 31 mod 32 is 7 mod 8, so 2 is a square modulo it and the
-- multiplicative order of 2 is odd. A prime divisor of 2^a + 1 would have even order.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1.H1 := by
  intro q a hq h32 hdiv
  have hq2 : q ≠ 2 := by
    rintro rfl
    simp at h32
  have : Fact q.Prime := ⟨hq⟩
  have h32m : q % 32 = 31 := by
    have : (q + 1) % 32 = 0 := (Nat.dvd_iff_mod_eq_zero).mp (by simpa [Nat.add_comm] using h32)
    omega
  have h8 : q % 8 = 7 := by omega
  have h2 : q % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hq).mpr hq2
  have hleg : legendreSym q 2 = 1 := by
    rw [legendreSym.at_two hq2, ZMod.χ₈_nat_eq_if_mod_eight,
      if_neg (by rw [h2]; decide), if_pos (Or.inr h8)]
  have hpow : (2 : ZMod q) ^ (q / 2) = 1 := by
    have eqp := (legendreSym.eq_pow (p := q) (2 : ℤ)).symm
    rw [hleg] at eqp
    simpa using eqp
  have hord : orderOf (2 : ZMod q) ∣ q / 2 := orderOf_dvd_of_pow_eq_one hpow
  have hoddHalf : Odd (q / 2) := by
    have hdecomp : q = q % 32 + 32 * (q / 32) := (Nat.mod_add_div q 32).symm
    rw [h32m] at hdecomp
    have : q / 2 = 15 + 16 * (q / 32) := by omega
    rw [this]
    exact ⟨8 * (q / 32) + 7, by ring⟩
  have hodd : Odd (orderOf (2 : ZMod q)) := by
    rw [← Nat.not_even_iff_odd]
    intro he
    have : 2 ∣ q / 2 := dvd_trans (even_iff_two_dvd.mp he) hord
    exact hoddHalf.not_two_dvd_nat this
  have hneg : (2 : ZMod q) ^ a = -1 := by
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff (2 ^ a + 1) q).2 hdiv
    have : (2 : ZMod q) ^ a + 1 = 0 := by simpa [Nat.cast_add, Nat.cast_pow] using h0
    exact eq_neg_of_add_eq_zero_left this
  have hsq : (2 : ZMod q) ^ (2 * a) = 1 := by
    rw [mul_comm, pow_mul, hneg, neg_one_sq]
  have hdiva : orderOf (2 : ZMod q) ∣ a :=
    (hodd.coprime_two_right.dvd_mul_left).1 (orderOf_dvd_of_pow_eq_one hsq)
  have hone : (2 : ZMod q) ^ a = 1 := (orderOf_dvd_iff_pow_eq_one).1 hdiva
  have heq : (-1 : ZMod q) = 1 := by simpa [hneg] using hone
  have h20 : (2 : ZMod q) = 0 := by
    calc (2 : ZMod q) = 1 + 1 := by ring
      _ = (-1) + 1 := by rw [heq]
      _ = 0 := by ring
  have hq2dvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).1 h20
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 hq2dvd)
