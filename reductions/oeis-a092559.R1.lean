import OMAStatements.S_oeis_a092559
import Mathlib

/-!
# Structural reduction for OEIS A092559 (semiprimes of the form 2^k + 1)

We prove all five structural claims of `OMA.S_oeis_a092559.main`:
1. Every odd exponent `k` with `2^k + 1` semiprime is prime (using `3 ∣ 2^a + 1 ∣ 2^(a*b) + 1`
   for odd factors `a, b ≥ 3`).
2. The odd terms of A092559 are exactly the Wagstaff exponents `IsWagstaff k`.
3. For odd `k`, `IsTerm k ↔ (jacobsthal k).Prime` (from `3 * jacobsthal k = 2^k + 1`).
4. The only prime square of the form `2^k + 1` is `2^3 + 1 = 3^2`.
5. `IsTerm 3 ∧ ¬ IsA073936 3`, and for all `k ≠ 3`, `IsTerm k ↔ IsA073936 k`.

This reduces `OMA.S_oeis_a092559.main` to the two remaining computational / probable-primality
claims: `H1` (the eight large exponents `267017 .. 13372531`) and `H2` (57 earlier terms below
`267017`).
-/

namespace OMA.R_oeis_a092559_R1
open OMA.S_oeis_a092559

/-- The eight large probable-prime exponents listed in Giuseppe Coppoletta's comment. -/
def H1 : Prop :=
  ∀ k ∈ ([267017, 269987, 374321, 986191, 4031399, 4101572, 13347311, 13372531] : List ℕ),
    IsTerm k

/-- Existence of at least 57 terms of A092559 below 267017. -/
def H2 : Prop :=
  ∃ earlier : Finset ℕ, 57 ≤ earlier.card ∧ ∀ k ∈ earlier, k < 267017 ∧ IsTerm k

theorem three_dvd_two_pow_add_one_iff (k : ℕ) : 3 ∣ 2 ^ k + 1 ↔ Odd k := by
  have hmod : ∀ n : ℕ, (Even n → 2 ^ n % 3 = 1) ∧ (Odd n → 2 ^ n % 3 = 2) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => by decide, fun h => absurd h (by decide)⟩
    | succ n ih =>
      refine ⟨fun he => ?_, fun ho => ?_⟩
      · have hn : Odd n := by rwa [Nat.even_add_one, Nat.not_even_iff_odd] at he
        have h1 := ih.2 hn
        rw [pow_succ, Nat.mul_mod, h1]
      · have hn : Even n := by rwa [Nat.odd_add_one, Nat.not_odd_iff_even] at ho
        have h1 := ih.1 hn
        rw [pow_succ, Nat.mul_mod, h1]
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  constructor
  · intro h
    by_contra ho
    have he : Even k := Nat.not_odd_iff_even.mp ho
    rw [(hmod k).1 he] at h
    norm_num at h
  · intro ho
    rw [(hmod k).2 ho]

private lemma isSemiprime_iff {n : ℕ} :
    Nat.IsSemiprime n ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p * q := by
  constructor
  · rintro ⟨hn0, hlen⟩
    rw [ArithmeticFunction.cardFactors_apply] at hlen
    obtain ⟨p, q, hlist⟩ : ∃ p q, n.primeFactorsList = [p, q] := by
      rcases h : n.primeFactorsList with _ | ⟨p, _ | ⟨q, _ | ⟨r, t⟩⟩⟩ <;> simp [h] at hlen
      exact ⟨p, q, rfl⟩
    refine ⟨p, q, Nat.prime_of_mem_primeFactorsList (n := n) (by simp [hlist]),
      Nat.prime_of_mem_primeFactorsList (n := n) (by simp [hlist]), ?_⟩
    have hprod := Nat.prod_primeFactorsList hn0
    rw [hlist] at hprod
    simpa using hprod.symm
  · rintro ⟨p, q, hp, hq, rfl⟩
    refine ⟨mul_ne_zero hp.ne_zero hq.ne_zero, ?_⟩
    rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hq.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hp,
      ArithmeticFunction.cardFactors_apply_prime hq]

private lemma odd_isTerm_iff_wagstaff (k : ℕ) : Odd k ∧ IsTerm k ↔ IsWagstaff k := by
  constructor
  · rintro ⟨hk, ht⟩
    obtain ⟨p, q, hp, hq, heq⟩ := isSemiprime_iff.mp ht
    have h3 : 3 ∣ 2 ^ k + 1 := (three_dvd_two_pow_add_one_iff k).mpr hk
    refine ⟨h3, ?_⟩
    rw [heq] at h3
    rcases Nat.prime_three.dvd_mul.mp h3 with h3p | h3q
    · have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p).symm
      rw [heq, hp3, Nat.mul_div_cancel_left q (by decide : 0 < 3)]
      exact hq
    · have hq3 : q = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3q).symm
      rw [heq, hq3, Nat.mul_div_cancel p (by decide : 0 < 3)]
      exact hp
  · rintro ⟨h3, hq⟩
    refine ⟨(three_dvd_two_pow_add_one_iff k).mp h3,
      isSemiprime_iff.mpr ⟨3, (2 ^ k + 1) / 3, Nat.prime_three, hq, (Nat.mul_div_cancel' h3).symm⟩⟩

private lemma odd_isTerm_prime (k : ℕ) (hk : Odd k) (ht : IsTerm k) : k.Prime := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  have hk1 : k ≠ 1 := by
    rintro rfl
    obtain ⟨p, q, hp, hq, heq⟩ := isSemiprime_iff.mp ht
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    nlinarith
  have hk2 : 2 ≤ k := by omega
  by_contra hnp
  obtain ⟨a, ha, ha1, hak⟩ := Nat.exists_dvd_of_not_prime2 hk2 hnp
  obtain ⟨b, hkab⟩ := ha
  have hoa : Odd a := hk.of_dvd_nat ⟨b, hkab⟩
  have hob : Odd b := hk.of_dvd_nat ⟨a, by rw [mul_comm]; exact hkab⟩
  have ha3 : 3 ≤ a := by
    obtain ⟨m, rfl⟩ := hoa
    omega
  have hb1 : b ≠ 1 := by rintro rfl; omega
  have hb3 : 3 ≤ b := by
    obtain ⟨m, rfl⟩ := hob
    omega
  have h3a : 3 ∣ 2 ^ a + 1 := (three_dvd_two_pow_add_one_iff a).mpr hoa
  have hab : 2 ^ a + 1 ∣ 2 ^ k + 1 := by
    rw [hkab, pow_mul]
    simpa only [one_pow] using hob.nat_add_dvd_pow_add_pow (2 ^ a) 1
  have hu : 1 < (2 ^ a + 1) / 3 := by
    have hpow : 8 ≤ 2 ^ a := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha3
    omega
  have hv : 1 < (2 ^ k + 1) / (2 ^ a + 1) := by
    have hlt : a < k := by nlinarith
    have hpow : 2 ^ a < 2 ^ k := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
    have hdiv := Nat.mul_div_cancel' hab
    have hpos : 0 < (2 ^ k + 1) / (2 ^ a + 1) := by
      by_contra h0
      simp only [not_lt, Nat.le_zero] at h0
      rw [h0, mul_zero] at hdiv
      omega
    by_contra hle
    have heq1 : (2 ^ k + 1) / (2 ^ a + 1) = 1 := by omega
    rw [heq1, mul_one] at hdiv
    omega
  have hwag : ((2 ^ k + 1) / 3).Prime := ((odd_isTerm_iff_wagstaff k).mp ⟨hk, ht⟩).2
  have hfac : (2 ^ k + 1) / 3 = ((2 ^ a + 1) / 3) * ((2 ^ k + 1) / (2 ^ a + 1)) := by
    have h1 := Nat.mul_div_cancel' h3a
    have h2 := Nat.mul_div_cancel' hab
    have h3 := Nat.mul_div_cancel' ((three_dvd_two_pow_add_one_iff k).mpr hk)
    nlinarith
  rcases hwag.eq_one_or_self_of_dvd ((2 ^ a + 1) / 3) ⟨_, hfac⟩ with h1 | hself
  · omega
  · nlinarith

private lemma jacobsthal_formula (n : ℕ) :
    (Even n → 3 * jacobsthal n + 1 = 2 ^ n) ∧ (Odd n → 3 * jacobsthal n = 2 ^ n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · exact ⟨fun _ => by simp [jacobsthal], fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h (by decide), fun _ => by simp [jacobsthal]⟩
    · have ih0 := ih n (by omega)
      have ih1 := ih (n + 1) (by omega)
      refine ⟨fun he => ?_, fun ho => ?_⟩
      · have hen : Even n := by
          obtain ⟨m, hm⟩ := he
          exact ⟨m - 1, by omega⟩
        have hon1 : Odd (n + 1) := by
          obtain ⟨m, rfl⟩ := hen
          exact ⟨m, by omega⟩
        have h0 := ih0.1 hen
        have h1 := ih1.2 hon1
        simp only [jacobsthal]
        rw [pow_succ, pow_succ]
        omega
      · have hon : Odd n := by
          obtain ⟨m, hm⟩ := ho
          exact ⟨m - 1, by omega⟩
        have hen1 : Even (n + 1) := by
          obtain ⟨m, rfl⟩ := hon
          exact ⟨m + 1, by omega⟩
        have h0 := ih0.2 hon
        have h1 := ih1.1 hen1
        simp only [jacobsthal]
        rw [pow_succ, pow_succ]
        omega

private lemma odd_isTerm_iff_jacobsthal_prime (k : ℕ) (hk : Odd k) :
    IsTerm k ↔ (jacobsthal k).Prime := by
  have hj : 3 * jacobsthal k = 2 ^ k + 1 := (jacobsthal_formula k).2 hk
  have hdiv : (2 ^ k + 1) / 3 = jacobsthal k := by omega
  constructor
  · intro ht
    have hw := ((odd_isTerm_iff_wagstaff k).mp ⟨hk, ht⟩).2
    rwa [hdiv] at hw
  · intro hp
    have hw : IsWagstaff k := ⟨⟨jacobsthal k, hj.symm⟩, by rwa [hdiv]⟩
    exact ((odd_isTerm_iff_wagstaff k).mpr hw).2

private lemma two_pow_add_one_eq_sq (k p : ℕ) (hp : p.Prime) (heq : 2 ^ k + 1 = p ^ 2) :
    p = 3 ∧ k = 3 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    rcases k with _ | k
    · norm_num at heq
    · rw [pow_succ] at heq; omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hprod : (p - 1) * (p + 1) = 2 ^ k := by
    have : p ^ 2 = (p - 1) * (p + 1) + 1 := by
      zify [show 1 ≤ p by omega]; ring
    omega
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨p + 1, hprod.symm⟩
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨p - 1, by rw [mul_comm]; exact hprod.symm⟩
  have hdiff : 2 ^ b = 2 ^ a + 2 := by omega
  have ha1 : 1 ≤ a := by
    rcases a with _ | a
    · simp at ha; omega
    · omega
  have ha_eq : a = 1 := by
    by_contra hne
    have ha2 : 2 ≤ a := by omega
    have hb2 : 2 ≤ b := by
      have : 2 ^ a < 2 ^ b := by omega
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp this
      omega
    have h4a : 4 ∣ 2 ^ a := by
      simpa using Nat.pow_dvd_pow 2 ha2
    have h4b : 4 ∣ 2 ^ b := by
      simpa using Nat.pow_dvd_pow 2 hb2
    have h42 : 4 ∣ 2 := by
      have := Nat.dvd_sub h4b h4a
      rwa [show 2 ^ b - 2 ^ a = 2 by omega] at this
    omega
  have hp3' : p = 3 := by rw [ha_eq] at ha; omega
  subst hp3'
  have hk3 : 2 ^ k = 2 ^ 3 := by omega
  exact ⟨rfl, Nat.pow_right_injective (by decide : 2 ≤ 2) hk3⟩

private lemma isTerm_iff_isA073936 :
    IsTerm 3 ∧ ¬ IsA073936 3 ∧ ∀ k : ℕ, k ≠ 3 → (IsTerm k ↔ IsA073936 k) := by
  refine ⟨isSemiprime_iff.mpr ⟨3, 3, Nat.prime_three, Nat.prime_three, by decide⟩, ?_, fun k hk => ?_⟩
  · rintro ⟨p, q, hp, hq, hne, heq⟩
    have h3 : 3 ∣ p * q := by rw [← heq]; decide
    rcases Nat.prime_three.dvd_mul.mp h3 with h3p | h3q
    · have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p).symm
      subst hp3; omega
    · have hq3 : q = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3q).symm
      subst hq3; omega
  · constructor
    · intro ht
      obtain ⟨p, q, hp, hq, heq⟩ := isSemiprime_iff.mp ht
      refine ⟨p, q, hp, hq, ?_, heq⟩
      rintro rfl
      rw [← sq] at heq
      exact hk (two_pow_add_one_eq_sq k p hp heq).2
    · rintro ⟨p, q, hp, hq, -, heq⟩
      exact isSemiprime_iff.mpr ⟨p, q, hp, hq, heq⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a092559.main := fun h1 h2 =>
  ⟨odd_isTerm_prime, odd_isTerm_iff_wagstaff, odd_isTerm_iff_jacobsthal_prime,
   two_pow_add_one_eq_sq, isTerm_iff_isA073936, h1, h2⟩

end OMA.R_oeis_a092559_R1
