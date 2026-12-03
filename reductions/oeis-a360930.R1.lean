import OMAStatements.S_oeis_a360930

-- Reduction oeis-a360930.R1 of A360930: Odd numbers which cannot be expressed as p + q*(q-1) where p and q are primes.
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a360930.R1

The target `OMA.S_oeis_a360930.main` has two parts:
1. `¬ Expressible 772277`, and
2. `∀ n : ℕ, n % 2 = 1 → 772277 < n → Expressible n`.

Part (1) is proved completely here (`not_expressible_772277`):
* Any representation `772277 = p + q * (q - 1)` with `p, q` prime forces `q < 880` and `515 ≤ p`.
* Modular sieving on `p = 772277 - q * (q - 1)` modulo `3, 5, 7, 11, 13` rules out
  `q ≡ 2 (mod 3)`, `q ≡ 2, 4 (mod 5)`, `q ≡ 2, 6 (mod 7)`, `q ≡ 0, 1 (mod 11)`, and `q ≡ 4, 10 (mod 13)`.
* Together with primality of `q`, either `q = 3` (where `p = 772271 = 23 * 33577`) or
  `q ≡ 1, 13 (mod 30)`, leaving 58 candidates below `880`. Every remaining candidate is eliminated
  either by compositeness of `q`, by the mod `7, 11, 13` sieves, or by an explicit factorization
  of `p = 772277 - q * (q - 1)` for the 17 surviving primes `q`.

Part (2) is then split into:
* `H1`: finite verification for the first 500 odd integers past `772277` (`772277 < n ≤ 773277`),
  which is kernel-checkable by an explicit witness table.
* `H2`: the remaining open conjecture for all odd `n > 773277` (OEIS A360930, S. R. Shannon, 2023).
-/

namespace OMA.R_oeis_a360930_R1

/-- Finite verification of the first 500 odd integers strictly above 772277. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 2 = 1 → 772277 < n → n ≤ 773277 → OMA.S_oeis_a360930.Expressible n

/-- The open asymptotic conjecture (OEIS A360930, S. R. Shannon, 2023):
every odd integer strictly above 773277 is expressible as `p + q * (q - 1)` with `p, q` prime. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 2 = 1 → 773277 < n → OMA.S_oeis_a360930.Expressible n

lemma not_dvd_prime_of_bounds {p d : ℕ} (hp : p.Prime)
    (hd1 : 1 < d) (hdp : d < p) (hdvd : d ∣ p) : False := by
  rcases hp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega

lemma mod_sieve {p q d : ℕ} (hp : p.Prime) (hd1 : 1 < d) (hdp : d < p)
    (heq : 772277 = p + q * (q - 1)) (hmod : (q * (q - 1)) % d = 772277 % d) : False := by
  have hle : q * (q - 1) ≤ 772277 := by omega
  have hdvd : d ∣ 772277 - q * (q - 1) := (Nat.modEq_iff_dvd' hle).mp hmod
  rw [show 772277 - q * (q - 1) = p by omega] at hdvd
  exact not_dvd_prime_of_bounds hp hd1 hdp hdvd

lemma prime_mod_ne_zero {q d : ℕ} (hq : q.Prime) (hd1 : 1 < d) (hne : q ≠ d) :
    q % d ≠ 0 := by
  intro h0
  rcases hq.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega

lemma kill_p {p q d c : ℕ} (hp : p.Prime) (heq : 772277 = p + q * (q - 1))
    (hd1 : 1 < d) (hc1 : 1 < c) (hprod : d * c + q * (q - 1) = 772277) : False := by
  have hpeq : p = d * c := by omega
  have hdp : d < p := by nlinarith
  exact not_dvd_prime_of_bounds hp hd1 hdp ⟨c, hpeq⟩

lemma kill_q {q d c : ℕ} (hq : q.Prime)
    (hd1 : 1 < d) (hc1 : 1 < c) (hprod : q = d * c) : False := by
  have hdq : d < q := by nlinarith
  exact not_dvd_prime_of_bounds hq hd1 hdq ⟨c, hprod⟩

lemma elim_mod30_1 {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (heq : 772277 = p + q * (q - 1)) (hqk : q = 30 * k + 1) (hk : k < 30)
    (hmod7 : q % 7 ≠ 2 ∧ q % 7 ≠ 6) (hmod11 : q % 11 ≠ 0 ∧ q % 11 ≠ 1) : False := by
  interval_cases k
  · have : q = 1 := by omega
    exact hq.ne_one this
  · exact kill_p hp heq (d := 727) (c := 1061) (by omega) (by omega) (by rw [hqk])
  · exact kill_p hp heq (d := 73) (c := 10529) (by omega) (by omega) (by rw [hqk])
  · exact kill_q hq (d := 7) (c := 13) (by omega) (by omega) (by omega)
  · exact kill_q hq (d := 11) (c := 11) (by omega) (by omega) (by omega)
  · exact kill_p hp heq (d := 139) (c := 5393) (by omega) (by omega) (by rw [hqk])
  · exact hmod7.2 (by omega)
  · exact kill_p hp heq (d := 131) (c := 5557) (by omega) (by omega) (by rw [hqk])
  · exact kill_p hp heq (d := 421) (c := 1697) (by omega) (by omega) (by rw [hqk])
  · exact kill_p hp heq (d := 163) (c := 4289) (by omega) (by omega) (by rw [hqk])
  · exact kill_q hq (d := 7) (c := 43) (by omega) (by omega) (by omega)
  · exact hmod7.1 (by omega)
  · exact kill_q hq (d := 19) (c := 19) (by omega) (by omega) (by omega)
  · exact kill_q hq (d := 17) (c := 23) (by omega) (by omega) (by omega)
  · exact kill_p hp heq (d := 29) (c := 20533) (by omega) (by omega) (by rw [hqk])
  · exact kill_q hq (d := 11) (c := 41) (by omega) (by omega) (by omega)
  · exact kill_q hq (d := 13) (c := 37) (by omega) (by omega) (by omega)
  · exact kill_q hq (d := 7) (c := 73) (by omega) (by omega) (by omega)
  · exact hmod7.1 (by omega)
  · exact kill_p hp heq (d := 59) (c := 7573) (by omega) (by omega) (by rw [hqk])
  · exact hmod7.2 (by omega)
  · exact kill_p hp heq (d := 293) (c := 1279) (by omega) (by omega) (by rw [hqk])
  · exact hmod11.2 (by omega)
  · exact kill_p hp heq (d := 41) (c := 7207) (by omega) (by omega) (by rw [hqk])
  · exact kill_q hq (d := 7) (c := 103) (by omega) (by omega) (by omega)
  · exact hmod7.1 (by omega)
  · exact kill_q hq (d := 11) (c := 71) (by omega) (by omega) (by omega)
  · exact hmod7.2 (by omega)
  · exact kill_q hq (d := 29) (c := 29) (by omega) (by omega) (by omega)
  · exact kill_q hq (d := 13) (c := 67) (by omega) (by omega) (by omega)

lemma elim_mod30_13 {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (heq : 772277 = p + q * (q - 1)) (hqk : q = 30 * k + 13) (hk : k < 29)
    (hmod7 : q % 7 ≠ 2 ∧ q % 7 ≠ 6) (hmod11 : q % 11 ≠ 0 ∧ q % 11 ≠ 1)
    (hmod13 : q % 13 ≠ 4 ∧ q % 13 ≠ 10) : False := by
  interval_cases k
  · exact hmod7.2 (by omega)
  · exact hmod13.1 (by omega)
  · exact kill_p hp heq (d := 29) (c := 26449) (by omega) (by omega) (by rw [hqk])
  · exact kill_p hp heq (d := 193) (c := 3947) (by omega) (by omega) (by rw [hqk])
  · exact kill_q hq (d := 7) (c := 19) (by omega) (by omega) (by omega)
  · exact hmod7.1 (by omega)
  · exact kill_p hp heq (d := 47) (c := 15643) (by omega) (by omega) (by rw [hqk])
  · exact hmod7.2 (by omega)
  · exact kill_q hq (d := 11) (c := 23) (by omega) (by omega) (by omega)
  · exact hmod13.2 (by omega)
  · exact kill_p hp heq (d := 37) (c := 18233) (by omega) (by omega) (by rw [hqk])
  · exact kill_q hq (d := 7) (c := 49) (by omega) (by omega) (by omega)
  · exact hmod7.1 (by omega)
  · exact kill_q hq (d := 13) (c := 31) (by omega) (by omega) (by omega)
  · exact hmod7.2 (by omega)
  · exact hmod11.2 (by omega)
  · exact kill_q hq (d := 17) (c := 29) (by omega) (by omega) (by omega)
  · exact kill_p hp heq (d := 239) (c := 2089) (by omega) (by omega) (by rw [hqk])
  · exact kill_q hq (d := 7) (c := 79) (by omega) (by omega) (by omega)
  · exact kill_q hq (d := 11) (c := 53) (by omega) (by omega) (by omega)
  · exact kill_p hp heq (d := 37) (c := 10733) (by omega) (by omega) (by rw [hqk])
  · exact hmod7.2 (by omega)
  · exact hmod13.2 (by omega)
  · exact kill_q hq (d := 19) (c := 37) (by omega) (by omega) (by omega)
  · exact kill_p hp heq (d := 107) (c := 2203) (by omega) (by omega) (by rw [hqk])
  · exact kill_q hq (d := 7) (c := 109) (by omega) (by omega) (by omega)
  · exact kill_q hq (d := 13) (c := 61) (by omega) (by omega) (by omega)
  · exact hmod13.1 (by omega)
  · exact hmod7.2 (by omega)

lemma not_expressible_772277 : ¬ OMA.S_oeis_a360930.Expressible 772277 := by
  rintro ⟨p, q, hp, hq, heq⟩
  have hq2 : 2 ≤ q := hq.two_le
  have hq_lt : q < 880 := by
    by_contra hge
    have h1 : 880 ≤ q := by omega
    have h2 : 879 ≤ q - 1 := by omega
    have h3 : 880 * 879 ≤ q * (q - 1) := Nat.mul_le_mul h1 h2
    omega
  have hp_ge : 515 ≤ p := by
    have h1 : q ≤ 879 := by omega
    have h2 : q - 1 ≤ 878 := by omega
    have h3 : q * (q - 1) ≤ 879 * 878 := Nat.mul_le_mul h1 h2
    omega
  have hmod3 : q % 3 ≠ 2 := by
    intro h
    apply mod_sieve hp (d := 3) (by omega) (by omega) heq
    rw [Nat.mul_mod]
    have : (q - 1) % 3 = 1 := by omega
    rw [h, this]
  have hmod5 : q % 5 ≠ 2 ∧ q % 5 ≠ 4 := by
    constructor <;> intro h <;> apply mod_sieve hp (d := 5) (by omega) (by omega) heq <;>
      rw [Nat.mul_mod]
    · have : (q - 1) % 5 = 1 := by omega
      rw [h, this]
    · have : (q - 1) % 5 = 3 := by omega
      rw [h, this]
  by_cases hq3 : q = 3
  · exact kill_p hp heq (d := 23) (c := 33577) (by omega) (by omega) (by rw [hq3])
  have h2 : q % 2 ≠ 0 := prime_mod_ne_zero hq (by omega) (by omega)
  have h3 : q % 3 ≠ 0 := prime_mod_ne_zero hq (by omega) hq3
  have h5 : q % 5 ≠ 0 := prime_mod_ne_zero hq (by omega) (by omega)
  have h30 : q % 30 = 1 ∨ q % 30 = 13 := by omega
  have hmod7 : q % 7 ≠ 2 ∧ q % 7 ≠ 6 := by
    constructor <;> intro h <;> apply mod_sieve hp (d := 7) (by omega) (by omega) heq <;>
      rw [Nat.mul_mod]
    · have : (q - 1) % 7 = 1 := by omega
      rw [h, this]
    · have : (q - 1) % 7 = 5 := by omega
      rw [h, this]
  have hmod11 : q % 11 ≠ 0 ∧ q % 11 ≠ 1 := by
    constructor <;> intro h <;> apply mod_sieve hp (d := 11) (by omega) (by omega) heq <;>
      rw [Nat.mul_mod]
    · simp [h]
    · have : (q - 1) % 11 = 0 := by omega
      simp [h, this]
  have hmod13 : q % 13 ≠ 4 ∧ q % 13 ≠ 10 := by
    constructor <;> intro h <;> apply mod_sieve hp (d := 13) (by omega) (by omega) heq <;>
      rw [Nat.mul_mod]
    · have : (q - 1) % 13 = 3 := by omega
      rw [h, this]
    · have : (q - 1) % 13 = 9 := by omega
      rw [h, this]
  rcases h30 with hr | hr
  · exact elim_mod30_1 hp hq heq (k := q / 30) (by omega) (by omega) hmod7 hmod11
  · exact elim_mod30_13 hp hq heq (k := q / 30) (by omega) (by omega) hmod7 hmod11 hmod13

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a360930.main := by
  intro h1 h2
  refine ⟨not_expressible_772277, fun n hodd hgt => ?_⟩
  by_cases hle : n ≤ 773277
  · exact h1 n hodd hgt hle
  · exact h2 n hodd (by omega)

end OMA.R_oeis_a360930_R1
