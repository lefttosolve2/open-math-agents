import OMAReductions.R_oeis_a108957_R1
import Mathlib

-- Step oeis-a108957.R1.H1. Credit: OEIS A108957; proof by claude-code (agent S2d).

/-!
A108957 conjecture (a): infinitely many `n` with `n - 2 ^ k` deficient for every `2 ^ k < n`.
Construction: `Q` = product of the odd primes `≤ P` (a prime `P ≥ 1023`), `n ∈ {Q, 3 Q}` with
`n % 4 = 3`, so `n ≤ 3 · 4 ^ P` (`primorial_le_four_pow`). For `k ≥ 1`, `n - 2 ^ k` is odd and prime to
every odd prime `≤ P`; for `k = 0`, `n - 1 = 2 u` with `u` odd and prime to every odd prime `≤ P`.
A number `m ≤ 3 · 4 ^ P` whose prime factors all exceed `P` has `σ(m) (R - 1) ^ ω ≤ m R ^ ω` with
`R = P + 1` (prime-power bound `σ(p^e) (p - 1) < p ^ (e + 1)`), `R ^ ω ≤ m` forces `4 ω < R`, and
Bernoulli's inequality gives `3 σ(m) < 4 m`. Hence `σ(n - 2 ^ k) < 2 (n - 2 ^ k)` and, using
`σ(2 u) = 3 σ(u)`, `σ(n - 1) < 2 (n - 1)`.
-/

namespace A108957Core

open Finset

/-- `σ(p ^ e) (R - 1) ≤ p ^ e R` for a prime `p ≥ R ≥ 2`. -/
theorem sigma_pp_le (p e R : ℕ) (hp : p.Prime) (hR : 2 ≤ R) (hRp : R ≤ p) :
    ArithmeticFunction.sigma 1 (p ^ e) * (R - 1) ≤ p ^ e * R := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  have hp2 : 2 ≤ p := hp.two_le
  have key : ((∑ i ∈ range (e + 1), p ^ i : ℕ) : ℤ) * ((p : ℤ) - 1) = (p : ℤ) ^ (e + 1) - 1 := by
    push_cast
    exact geom_sum_mul (p : ℤ) (e + 1)
  have hpe : (0 : ℤ) ≤ (p : ℤ) ^ e := by positivity
  suffices h : ((∑ i ∈ range (e + 1), p ^ i : ℕ) : ℤ) * ((R : ℤ) - 1) * ((p : ℤ) - 1)
      ≤ (p : ℤ) ^ e * R * ((p : ℤ) - 1) by
    have hp1 : (0 : ℤ) < (p : ℤ) - 1 := by
      have : (2 : ℤ) ≤ p := by exact_mod_cast hp2
      linarith
    have h2 := le_of_mul_le_mul_right h hp1
    have hR1 : ((R - 1 : ℕ) : ℤ) = (R : ℤ) - 1 := by
      have : 1 ≤ R := by omega
      push_cast [this]
      ring
    zify
    rw [hR1]
    exact_mod_cast h2
  have hRz : (R : ℤ) ≤ p := by exact_mod_cast hRp
  have hR2 : (2 : ℤ) ≤ R := by exact_mod_cast hR
  calc ((∑ i ∈ range (e + 1), p ^ i : ℕ) : ℤ) * ((R : ℤ) - 1) * ((p : ℤ) - 1)
      = ((p : ℤ) ^ (e + 1) - 1) * ((R : ℤ) - 1) := by rw [← key]; ring
    _ ≤ (p : ℤ) ^ (e + 1) * ((R : ℤ) - 1) := by nlinarith
    _ = (p : ℤ) ^ e * ((p : ℤ) * ((R : ℤ) - 1)) := by ring
    _ ≤ (p : ℤ) ^ e * ((R : ℤ) * ((p : ℤ) - 1)) := by
        apply mul_le_mul_of_nonneg_left _ hpe
        nlinarith
    _ = (p : ℤ) ^ e * R * ((p : ℤ) - 1) := by ring

/-- `σ(m) (R - 1) ^ ω(m) ≤ m R ^ ω(m)` when every prime factor of `m` is at least `R ≥ 2`. -/
theorem sigma_mul_pow_le (m R : ℕ) (hm : m ≠ 0) (hR : 2 ≤ R)
    (hpf : ∀ p ∈ m.primeFactors, R ≤ p) :
    ArithmeticFunction.sigma 1 m * (R - 1) ^ m.primeFactors.card
      ≤ m * R ^ m.primeFactors.card := by
  have h1 : ArithmeticFunction.sigma 1 m
      = ∏ p ∈ m.primeFactors, ArithmeticFunction.sigma 1 (p ^ m.factorization p) := by
    rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization _
      ArithmeticFunction.isMultiplicative_sigma hm, Finsupp.prod, Nat.support_factorization]
  have h2 : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm]
    rw [Finsupp.prod, Nat.support_factorization]
  calc ArithmeticFunction.sigma 1 m * (R - 1) ^ m.primeFactors.card
      = (∏ p ∈ m.primeFactors, ArithmeticFunction.sigma 1 (p ^ m.factorization p))
          * ∏ _p ∈ m.primeFactors, (R - 1) := by rw [h1, Finset.prod_const]
    _ = ∏ p ∈ m.primeFactors, (ArithmeticFunction.sigma 1 (p ^ m.factorization p) * (R - 1)) :=
        Finset.prod_mul_distrib.symm
    _ ≤ ∏ p ∈ m.primeFactors, (p ^ m.factorization p * R) := by
        apply Finset.prod_le_prod'
        intro p hp
        exact sigma_pp_le p _ R (Nat.prime_of_mem_primeFactors hp) hR (hpf p hp)
    _ = (∏ p ∈ m.primeFactors, p ^ m.factorization p) * ∏ _p ∈ m.primeFactors, R :=
        Finset.prod_mul_distrib
    _ = m * R ^ m.primeFactors.card := by rw [h2, Finset.prod_const]

/-- A number `m ≤ 3 · 4 ^ P` all of whose prime factors exceed `P ≥ 1023` has `3 σ(m) < 4 m`. -/
theorem three_sigma_lt (P m : ℕ) (hP : 1023 ≤ P) (hm0 : 1 ≤ m) (hmP : m ≤ 3 * 4 ^ P)
    (hpf : ∀ p, p.Prime → p ∣ m → P < p) :
    3 * ArithmeticFunction.sigma 1 m < 4 * m := by
  set w := m.primeFactors.card with hwdef
  have hR : ∀ p ∈ m.primeFactors, P + 1 ≤ p := fun p hp =>
    hpf p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  have hw : (P + 1) ^ w ≤ m :=
    (Finset.pow_card_le_prod _ _ _ hR).trans
      (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m))
  have h4w : 4 * w < P + 1 := by
    by_contra h
    push_neg at h
    have hA : 4 ^ (P + 2) ≤ (P + 1) ^ w := calc
      4 ^ (P + 2) ≤ 4 ^ (5 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 1024 ^ w := by rw [pow_mul]; norm_num
      _ ≤ (P + 1) ^ w := Nat.pow_le_pow_left (by omega) w
    have hB : 4 ^ (P + 2) = 16 * 4 ^ P := by rw [pow_add]; ring
    have hC : 0 < 4 ^ P := by positivity
    linarith
  have hbound := sigma_mul_pow_le m (P + 1) (by omega) (by omega) hR
  rw [Nat.add_sub_cancel, ← hwdef] at hbound
  rcases Nat.eq_zero_or_pos (ArithmeticFunction.sigma 1 m) with hs | hs
  · rw [hs]; omega
  -- real arithmetic
  have hbR : ((ArithmeticFunction.sigma 1 m : ℕ) : ℝ) * (P : ℝ) ^ w ≤ (m : ℝ) * ((P : ℝ) + 1) ^ w := by
    exact_mod_cast hbound
  have hA : (0 : ℝ) < ((P : ℝ) + 1) ^ w := by positivity
  have hP1 : (0 : ℝ) < (P : ℝ) + 1 := by positivity
  have hBern := one_add_mul_le_pow (a := -(1 : ℝ) / ((P : ℝ) + 1)) (by
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ hP1]
    have : (0 : ℝ) ≤ P := by positivity
    linarith) w
  have e1 : (1 + -(1 : ℝ) / ((P : ℝ) + 1)) = (P : ℝ) / ((P : ℝ) + 1) := by
    field_simp
    ring
  rw [e1, div_pow, le_div_iff₀ hA] at hBern
  have ht : (w : ℝ) / ((P : ℝ) + 1) < 1 / 4 := by
    rw [div_lt_iff₀ hP1]
    have : ((4 * w : ℕ) : ℝ) < ((P + 1 : ℕ) : ℝ) := by exact_mod_cast h4w
    push_cast at this
    linarith
  have e2 : (1 + (w : ℝ) * (-(1 : ℝ) / ((P : ℝ) + 1))) = 1 - (w : ℝ) / ((P : ℝ) + 1) := by ring
  rw [e2] at hBern
  have hPw : 3 * ((P : ℝ) + 1) ^ w < 4 * (P : ℝ) ^ w := by
    nlinarith [mul_lt_mul_of_pos_right ht hA]
  have hsR : (0 : ℝ) < ((ArithmeticFunction.sigma 1 m : ℕ) : ℝ) := by exact_mod_cast hs
  have hfin : (3 * (ArithmeticFunction.sigma 1 m : ℕ) : ℝ) * ((P : ℝ) + 1) ^ w
      < (4 * m : ℝ) * ((P : ℝ) + 1) ^ w := by
    nlinarith [mul_lt_mul_of_pos_left hPw hsR]
  have := lt_of_mul_lt_mul_right hfin hA.le
  exact_mod_cast this

/-- Product of the odd primes `≤ P`. -/
def oddPrimorial (P : ℕ) : ℕ := ∏ q ∈ (range (P + 1)).filter (fun q => q.Prime ∧ q ≠ 2), q

theorem oddPrimorial_pos (P : ℕ) : 0 < oddPrimorial P :=
  Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.1.pos

theorem dvd_oddPrimorial {P q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (hqP : q ≤ P) :
    q ∣ oddPrimorial P :=
  Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq, h2⟩)

theorem not_two_dvd_oddPrimorial (P : ℕ) : ¬ 2 ∣ oddPrimorial P := by
  intro h
  obtain ⟨q, hq, hdq⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp h
  obtain ⟨-, hqp, hq2⟩ := Finset.mem_filter.mp hq
  exact hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hqp).mp hdq).symm

theorem oddPrimorial_le (P : ℕ) : oddPrimorial P ≤ 4 ^ P := by
  refine le_trans (Nat.le_of_dvd (primorial_pos P) ?_) (primorial_le_four_pow P)
  apply Finset.prod_dvd_prod_of_subset
  intro x hx
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, hx.2.1⟩

/-- The chosen term. -/
def term (P : ℕ) : ℕ := if oddPrimorial P % 4 = 3 then oddPrimorial P else 3 * oddPrimorial P

theorem term_mod (P : ℕ) : term P % 4 = 3 := by
  have h := not_two_dvd_oddPrimorial P
  unfold term
  split_ifs with h3
  · exact h3
  · omega

theorem dvd_term (P : ℕ) : oddPrimorial P ∣ term P := by
  unfold term
  split_ifs
  · exact dvd_rfl
  · exact Dvd.intro_left 3 rfl

theorem term_le (P : ℕ) : term P ≤ 3 * 4 ^ P := by
  have h := oddPrimorial_le P
  unfold term
  split_ifs <;> omega

/-- Every prime factor of a number coprime-by-construction to the small primes exceeds `P`. -/
theorem term_mem (P : ℕ) (hP : 1023 ≤ P) (k : ℕ) (hk : 2 ^ k < term P) :
    ArithmeticFunction.sigma 1 (term P - 2 ^ k) < 2 * (term P - 2 ^ k) := by
  have hmod := term_mod P
  have hle := term_le P
  have hsmall : ∀ q, q.Prime → q ≠ 2 → q ≤ P → q ∣ term P := fun q hq h2 hqP =>
    (dvd_oddPrimorial hq h2 hqP).trans (dvd_term P)
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · -- n - 1 = 2 u with u odd
    set n := term P with hn
    obtain ⟨u, hu⟩ : ∃ u, n - 1 = 2 * u ∧ u % 2 = 1 := ⟨(n - 1) / 2, by omega, by omega⟩
    rw [pow_zero, hu.1]
    have hcop : Nat.Coprime 2 u := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hu.2)
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
    have hs2 : ArithmeticFunction.sigma 1 2 = 3 := by
      rw [ArithmeticFunction.sigma_one_apply, Nat.Prime.divisors Nat.prime_two]
      rfl
    rw [hs2]
    have hpf : ∀ p, p.Prime → p ∣ u → P < p := by
      intro p hp hpu
      by_contra hcon
      push_neg at hcon
      by_cases h2 : p = 2
      · subst h2; omega
      · have h1 : p ∣ n := hsmall p hp h2 hcon
        have h3 : p ∣ n - 1 := hu.1 ▸ (Dvd.dvd.mul_left hpu 2)
        have h4 : p ∣ n - (n - 1) := Nat.dvd_sub h1 h3
        have h5 : n - (n - 1) = 1 := by omega
        rw [h5] at h4
        exact hp.one_lt.ne' (Nat.dvd_one.mp h4)
    have := three_sigma_lt P u hP (by omega) (by omega) hpf
    omega
  · set n := term P with hn
    set m := n - 2 ^ k with hm
    have hpf : ∀ p, p.Prime → p ∣ m → P < p := by
      intro p hp hpm
      by_contra hcon
      push_neg at hcon
      have h2k : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
      by_cases h2 : p = 2
      · subst h2
        have : 2 ∣ m + 2 ^ k := Nat.dvd_add hpm h2k
        rw [hm, Nat.sub_add_cancel hk.le] at this
        omega
      · have h1 : p ∣ n := hsmall p hp h2 hcon
        have h4 : p ∣ n - m := Nat.dvd_sub h1 hpm
        have h5 : n - m = 2 ^ k := by rw [hm]; exact Nat.sub_sub_self hk.le
        rw [h5] at h4
        exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h4))
    have hm1 : 1 ≤ m := Nat.sub_pos_of_lt hk
    have hm2 : m ≤ 3 * 4 ^ P := (Nat.sub_le n _).trans hle
    have := three_sigma_lt P m hP hm1 hm2 hpf
    omega

theorem core (N : ℕ) : ∃ n, N < n ∧ 2 ≤ n ∧
    ∀ k, 2 ^ k < n → ArithmeticFunction.sigma 1 (n - 2 ^ k) < 2 * (n - 2 ^ k) := by
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + 1024)
  have hpn : p ∣ term p := (dvd_oddPrimorial hp (by omega) le_rfl).trans (dvd_term p)
  have hpos : 0 < term p := by have := term_mod p; omega
  have hple := Nat.le_of_dvd hpos hpn
  exact ⟨term p, by omega, by omega, fun k hk => term_mem p (by omega) k hk⟩

theorem solution : OMA.R_oeis_a108957_R1.H1 := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  obtain ⟨n, hNn, h2, hk⟩ := core N
  have : n ≤ N := hN ⟨h2, fun k hkn => hk k hkn⟩
  omega

end A108957Core

theorem OMA.solution : OMA.R_oeis_a108957_R1.H1 := A108957Core.solution

