import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4

-- Reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R4.H1.R1 of step Erdos1052.erdos_1052.R2.H1.R2.H1.R4.H1
-- Credit: @LiJiaHua1024

/-!
# Quadratic-reciprocity classification of repeated odd primes dividing `1 + 2 ^ v_2(n)`

Suppose `n` is a unitary perfect number and `q` is an odd prime with `n.factorization q ≠ 1`
(hence `2 ≤ n.factorization q`) dividing `1 + 2 ^ a`, where `a = n.factorization 2`.
Since `q` is an odd prime, `a ≠ 0` (otherwise `q ∣ 2`), and working in `ZMod q` gives
`(2 : ZMod q) ^ a = -1`:
- If `a` is even (`a = 2k`, so `2 ≤ a`), then `((2 : ZMod q) ^ k) ^ 2 = -1`, so `-1` is a
  square modulo `q`; by the first supplement to quadratic reciprocity, `q ≡ 1 (mod 4)`.
- If `a` is odd (`a = 2k + 1`), then `(2 * (2 : ZMod q) ^ k) ^ 2 = -2`, so `-2` is a square
  modulo `q`. Combining the first and second supplements to quadratic reciprocity rules out
  both `q ≡ 5 (mod 8)` and `q ≡ 7 (mod 8)`, leaving only `q ≡ 3 (mod 8)` or `q ≡ 1 (mod 8)`.

In particular, `q ≡ 7 (mod 8)` is impossible in all cases, and the parent bound reduces to:
- `H1`: `Even (n.factorization 2)` (with `2 ≤ n.factorization 2`) and `q % 4 = 1`;
- `H2`: `Odd (n.factorization 2)` and `q % 8 = 3`;
- `H3`: `Odd (n.factorization 2)` and `q % 8 = 1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H1_R1

/-- Bound the largest repeated odd prime `q ∣ 1 + 2 ^ v_2(n)` when `v_2(n)` is even
(hence `2 ≤ v_2(n)`) and `q ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      (∀ t ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), t ≤ q) →
      q ∣ 1 + 2 ^ n.factorization 2 →
      2 ≤ n.factorization q →
      Even (n.factorization 2) →
      2 ≤ n.factorization 2 →
      q % 4 = 1 →
      q ≤ A

/-- Bound the largest repeated odd prime `q ∣ 1 + 2 ^ v_2(n)` when `v_2(n)` is odd
and `q ≡ 3 (mod 8)`. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      (∀ t ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), t ≤ q) →
      q ∣ 1 + 2 ^ n.factorization 2 →
      2 ≤ n.factorization q →
      Odd (n.factorization 2) →
      q % 8 = 3 →
      q ≤ B

/-- Bound the largest repeated odd prime `q ∣ 1 + 2 ^ v_2(n)` when `v_2(n)` is odd
and `q ≡ 1 (mod 8)`. -/
def H3 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      (∀ t ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), t ≤ q) →
      q ∣ 1 + 2 ^ n.factorization 2 →
      2 ≤ n.factorization q →
      Odd (n.factorization 2) →
      q % 8 = 1 →
      q ≤ C

/-- An odd prime divisor of `1 + 2 ^ a` forces `1 ≤ a`. -/
lemma one_le_of_odd_prime_dvd_one_add_two_pow {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 1 + 2 ^ a) : 1 ≤ a := by
  by_contra h
  have ha0 : a = 0 := by omega
  subst ha0
  have hd2 : q ∣ 2 := by simpa using hd
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd2)

/-- An odd prime dividing `1 + 2 ^ a` with `a` even satisfies `q ≡ 1 (mod 4)`. -/
lemma mod_four_eq_one_of_even_dvd {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (ha : Even a) (hd : q ∣ 1 + 2 ^ a) : q % 4 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨k, rfl⟩ := ha
  have h0 : ((1 + 2 ^ (k + k) : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h0
  have hpow : (2 : ZMod q) ^ (k + k) = -1 := eq_neg_of_add_eq_zero_right h0
  have hsq : IsSquare (-1 : ZMod q) :=
    ⟨(2 : ZMod q) ^ k, by rw [← pow_add, hpow]⟩
  have hne3 : q % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := q)).mp hsq
  have hodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
  omega

/-- An odd prime dividing `1 + 2 ^ a` with `a` odd satisfies `q ≡ 3 (mod 8)` or `q ≡ 1 (mod 8)`,
ruling out both `q ≡ 5 (mod 8)` and `q ≡ 7 (mod 8)`. -/
lemma mod_eight_of_odd_dvd {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (ha : Odd a) (hd : q ∣ 1 + 2 ^ a) : q % 8 = 3 ∨ q % 8 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨k, rfl⟩ := ha
  have h0 : ((1 + 2 ^ (2 * k + 1) : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h0
  have hpow : (2 : ZMod q) ^ (2 * k + 1) = -1 := eq_neg_of_add_eq_zero_right h0
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd2)
  let v : ZMod q := 2 * (2 : ZMod q) ^ k
  have hv : v * v = -2 := by
    calc
      v * v = 2 * ((2 : ZMod q) ^ (2 * k + 1)) := by
        dsimp [v]
        rw [pow_succ, two_mul k, pow_add]
        ring
      _ = 2 * (-1) := by rw [hpow]
      _ = -2 := by ring
  have hne7 : q % 8 ≠ 7 := by
    intro h7
    obtain ⟨u, hu⟩ := (ZMod.exists_sq_eq_two_iff (p := q) hq2).mpr (Or.inr h7)
    have hneg1 : IsSquare (-1 : ZMod q) := by
      refine ⟨v * u⁻¹, ?_⟩
      calc
        (-1 : ZMod q) = (-2) * (2 : ZMod q)⁻¹ := by rw [neg_mul, mul_inv_cancel₀ h2ne]
        _ = (v * v) * (u * u)⁻¹ := by rw [hv, ← hu]
        _ = (v * u⁻¹) * (v * u⁻¹) := by rw [mul_inv]; ring
    have hne3 : q % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := q)).mp hneg1
    omega
  have hne5 : q % 8 ≠ 5 := by
    intro h5
    obtain ⟨i, hi⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := q)).mpr (by omega)
    have hsq2 : IsSquare (2 : ZMod q) := by
      refine ⟨v * i⁻¹, ?_⟩
      calc
        (2 : ZMod q) = (-2) * (-1 : ZMod q)⁻¹ := by simp
        _ = (v * v) * (i * i)⁻¹ := by rw [hv, ← hi]
        _ = (v * i⁻¹) * (v * i⁻¹) := by rw [mul_inv]; ring
    have h17 := (ZMod.exists_sq_eq_two_iff (p := q) hq2).mp hsq2
    omega
  have hodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
  omega

/-- Every prime in the repeated odd prime filter has factorization exponent at least `2`. -/
lemma two_le_factorization_of_mem_repeated {n q : ℕ}
    (hq : q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)) :
    2 ≤ n.factorization q := by
  rcases Finset.mem_filter.mp hq with ⟨hq_pf, -, hq_ne1⟩
  rcases Nat.mem_primeFactors.mp hq_pf with ⟨hq_prime, hq_dvd, hn0⟩
  have hpos : 0 < n.factorization q := hq_prime.factorization_pos_of_dvd hn0 hq_dvd
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), fun n hn hcard q hq hqmax hd => ?_⟩
  rcases Finset.mem_filter.mp hq with ⟨hq_pf, hq2, -⟩
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
  have hqexp : 2 ≤ n.factorization q := two_le_factorization_of_mem_repeated hq
  have ha1 : 1 ≤ n.factorization 2 := one_le_of_odd_prime_dvd_one_add_two_pow hqp hq2 hd
  rcases Nat.even_or_odd (n.factorization 2) with heven | hodd
  · have ha2 : 2 ≤ n.factorization 2 := by
      rcases heven with ⟨k, hk⟩
      omega
    have hmod4 : q % 4 = 1 := mod_four_eq_one_of_even_dvd hqp hq2 heven hd
    have hqA := hA n hn hcard q hq hqmax hd hqexp heven ha2 hmod4
    omega
  · rcases mod_eight_of_odd_dvd hqp hq2 hodd hd with hmod3 | hmod1
    · have hqB := hB n hn hcard q hq hqmax hd hqexp hodd hmod3
      omega
    · have hqC := hC n hn hcard q hq hqmax hd hqexp hodd hmod1
      omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H1_R1
