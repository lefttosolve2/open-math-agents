import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.SumTwoSquares

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1

/-- On odd source exponents the source prime is a shifted multiple of the receiver. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) →
    ∀ p d : ℕ, p.Prime → Odd (n.factorization p) →
      p * d - 1 ∈ n.primeFactors → Odd (n.factorization (p * d - 1)) →
      padicValNat 3 (p + 1) ≤ B

/-- For an even source exponent, test the two Gaussian roots by linear congruences. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) →
    ∀ q ∈ n.primeFactors, ∀ j m : ℕ, Odd m → n.factorization q = 2 ^ (j+1) * m →
    ∀ a b : ℕ, let p := a^2 + b^2
    p.Prime → Odd (n.factorization p) → (b : ZMod p) ≠ 0 →
    ((q : ZMod p) ^ (2^j) * b = a ∨ (q : ZMod p) ^ (2^j) * b = - (a : ZMod p)) →
    padicValNat 3 (a^2 + b^2 + 1) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hr q hq k m hm he p hp ho hd
  cases k with
  | zero =>
    simp only [pow_zero, pow_one] at hd
    obtain ⟨d, hd⟩ := hd
    have hq' : p*d-1 = q := by omega
    exact le_trans (hA n hn hr p d hp ho (by simpa only [hq'] using hq) (by simpa [hq', he] using hm)) (le_max_left _ _)
  | succ j =>
    letI : Fact p.Prime := ⟨hp⟩
    let x := (q : ZMod p) ^ (2^j)
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    have hx : x^2 + 1 = 0 := by
      simpa only [x, Nat.cast_add, Nat.cast_pow, Nat.cast_one, pow_succ 2 j, pow_mul] using hz
    have hs : IsSquare (-1 : ZMod p) := ⟨x, by linear_combination -hx⟩
    obtain ⟨a,b,hab⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one hs
    have hab' : (a : ZMod p)^2 + (b : ZMod p)^2 = 0 := by
      exact_mod_cast (show ((a^2+b^2 : ℕ) : ZMod p) = 0 by rw [← hab]; simp)
    have hbpos : 0 < b := by
      by_contra! hb
      have hpow : p = a^2 := by simpa [show b = 0 by omega] using hab
      exact hp.prime.not_isSquare ⟨a, by simpa [pow_two] using hpow⟩
    have hblt : b < p := by
      by_contra! h
      nlinarith [hp.two_le, Nat.mul_self_le_mul_self h]
    have hb : (b : ZMod p) ≠ 0 := fun h =>
      (Nat.not_dvd_of_pos_of_lt hbpos hblt) ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have hsq : (x * b)^2 = (a : ZMod p)^2 := by
      linear_combination (b : ZMod p)^2 * hx - hab'
    have hlin := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    apply le_trans _ (le_max_right A B)
    subst p
    exact hB n hn hr q hq j m hm he a b hp ho hb hlin

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1
