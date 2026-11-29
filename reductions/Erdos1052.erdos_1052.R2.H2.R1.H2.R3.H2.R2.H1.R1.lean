import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R2
import Mathlib

/-!
# Order-Mod-4 Elimination, Sharpened Threshold-Filtered Graham Ceiling, and Forced-Leaf Sieve for Even Exponents

We reduce `OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R2.H1` (the even-exponent `q % 4 = 1`
residual finiteness step) by combining six unconditional mechanisms:
1. Order-mod-4 divisibility: for odd prime `q` and even `a` with `q ∣ 2 ^ a + 1`, the quotient
   `k = 2 * a / orderOf (2 : ZMod q)` is odd while `4 ∣ 2 * a`, forcing `4 ∣ orderOf (2 : ZMod q)`.
   This eliminates every `q % 4 = 1` whose multiplicative order of `2` is not divisible by `4`
   (e.g. `q = 73, 89, 233, 281`) and locks `a = d * m` with `d = orderOf (2 : ZMod q) / 2` even
   and `m` odd.
2. Lifting the Exponent (LTE) at odd prime `q` and permanent base cofactor `D₀ = ordCompl[q] (2 ^ d + 1)`:
   `(2 ^ (d * m) + 1).factorization q = v₀ + m.factorization q` (eliminating `j < v₀`),
   `Squarefree D₀` (eliminating e.g. `q = 41, 61` for every `(k₀, j)`),
   `∏ r ∈ D₀.primeFactors, (1 + 1 / r) < R = q ^ j / 2 ^ (k₀ - 1)`, and the no-parent lock
   `∀ r ∈ D₀.primeFactors, r ∈ S' ∧ ∀ p ∈ S', ¬ r ∣ 1 + p`.
3. Sharpened threshold-filtered Graham weight ceiling: using a custom `path_bound` weight `β`
   (`β 3 = 8 / 5` when `q = 5` else `16 / 9`, `β 5 = 4 / 3`, `β 7 = 96 / 77`, `β 13 = 12 / 11`,
   `β 31 = 256 / 243`, `β 61 = 248 / 243`, `β 103 = 78 / 77`, `β 127 = 96 / 95`, tail `2048 / 2047`)
   together with threshold pruning `1 + 1 / p < R`, the `3`-free Mersenne ceiling drops to
   `536870912 / 404292735 ≈ 1.32793 < 4 / 3` and the `{3, 7}`-free ceiling drops to
   `16777216 / 15751665 ≈ 1.06511 < 8 / 7`. This closes all `R > M₀(q, R) * Wq` and all threshold
   gap windows `(1.32793 * Wq, 4 / 3]`, `(1.06511 * Wq, 8 / 7]`, `(1.01102 * Wq, 32 / 31]`, and
   `(1.00049 * Wq, 128 / 127]`.
4. Forced Mersenne-leaf sieve with `mod 4 = 3` parent locking: whenever `3 ∉ S'` (or `7 ∉ S'`
   below `4 / 3`) puts the Graham ceiling strictly below `R`, that sub-set is finite; on the
   remaining set, `3 % 4 = 3` and `7 % 4 = 3` forbid dividing `2 ^ a + 1`, forcing a shift parent
   `p ∈ S'` with `3 ∣ 1 + p` (or `7 ∣ 1 + p`). At the boundary `v₀ = j`, `4 / 3 < R` forces
   `3 ∈ S'` with zero gap and `8 / 7 < R ≤ 4 / 3` forces `3 ∉ S' ∧ 7 ∈ S'` with zero gap.
5. Egyptian-product cardinality equivalence: converts finiteness in `a` to a uniform bound
   `S'.card ≤ M`.
6. Boundary vs positive-budget split: `H1` isolates the pure `q`-free boundary `v₀ = j`
   (`¬ q ∣ m`, `∀ p ∈ S', ¬ q ∣ 1 + p`, `Wq = 1`) and `H2` isolates `v₀ < j` with exact `q`-budget
   `m.factorization q + ∑ p ∈ S', (1 + p).factorization q = j - v₀`.
-/

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2_H2_R1.Graham1052

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R2_H1_R1

/-- Boundary even-exponent cardinality finiteness (`v₀ = j`, pure `q`-free shifts, zero-gap `3`/`7` forcing). -/
def H1 : Prop :=
  ∀ q k₀ j : ℕ, q.Prime → q % 4 = 1 → 2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < q ^ j →
    4 ∣ orderOf (2 : ZMod q) →
    let d := orderOf (2 : ZMod q) / 2
    let D₀ := ordCompl[q] (2 ^ d + 1)
    let R : ℚ := (q ^ j : ℚ) / 2 ^ (k₀ - 1)
    let M₀ : ℚ :=
      (if (4 : ℚ) / 3 < R then (if q = 5 then (8 : ℚ) / 5 else 16 / 9) else 1) *
      (if (8 : ℚ) / 7 < R then (96 : ℚ) / 77 else 1) *
      (if (32 : ℚ) / 31 < R then (256 : ℚ) / 243 else 1) *
      (if (128 : ℚ) / 127 < R then (96 : ℚ) / 95 else 1) *
      (2048 / 2047)
    (2 ^ d + 1).factorization q = j →
    Squarefree D₀ →
    (∏ r ∈ D₀.primeFactors, (1 + 1 / (r : ℚ))) < R →
    R ≤ M₀ →
    ∃ M : ℕ, ∀ m : ℕ, Odd m → ¬ q ∣ m → k₀ ≤ d * m →
      Squarefree (ordCompl[q] (2 ^ (d * m) + 1)) →
      (∀ r : ℕ, r.Prime → r ∣ ordCompl[q] (2 ^ (d * m) + 1) → r % 4 = 1) →
      ∀ S' : Finset ℕ, 1 ≤ S'.card → S'.card ≤ d * m + 1 - k₀ →
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ 1 + 1 / (p : ℚ) < R ∧ ¬ q ∣ 1 + p) →
        (∀ r ∈ D₀.primeFactors, r ∈ S' ∧ ∀ p ∈ S', ¬ r ∣ 1 + p) →
        ((4 : ℚ) / 3 < R → 3 ∈ S' ∧ ∃ p ∈ S', 3 ∣ 1 + p) →
        ((8 : ℚ) / 7 < R → R ≤ 4 / 3 → 3 ∉ S' ∧ 7 ∈ S' ∧ ∃ p ∈ S', 7 ∣ 1 + p) →
        ordCompl[q] (2 ^ (d * m) + 1) ∣ ∏ p ∈ S', p →
        (∏ p ∈ S', (1 + p)).factorization 2 = d * m + 1 - k₀ →
        (2 ^ (d * m) + 1) * (∏ p ∈ S', (1 + p)) =
          2 ^ (d * m + 1 - k₀) * q ^ j * ∏ p ∈ S', p →
        S'.card ≤ M

/-- Positive `q`-budget even-exponent cardinality finiteness (`v₀ < j`) with exact `q`-budget and forced-leaf sieve. -/
def H2 : Prop :=
  ∀ q k₀ j : ℕ, q.Prime → q % 4 = 1 → 2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < q ^ j →
    4 ∣ orderOf (2 : ZMod q) →
    let d := orderOf (2 : ZMod q) / 2
    let v₀ := (2 ^ d + 1).factorization q
    let D₀ := ordCompl[q] (2 ^ d + 1)
    let R : ℚ := (q ^ j : ℚ) / 2 ^ (k₀ - 1)
    let M₀ : ℚ :=
      (if (4 : ℚ) / 3 < R then (if q = 5 then (8 : ℚ) / 5 else 16 / 9) else 1) *
      (if (8 : ℚ) / 7 < R then (96 : ℚ) / 77 else 1) *
      (if (32 : ℚ) / 31 < R then (256 : ℚ) / 243 else 1) *
      (if (128 : ℚ) / 127 < R then (96 : ℚ) / 95 else 1) *
      (2048 / 2047)
    let Wq : ℚ :=
      min (((q : ℚ) / ((q : ℚ) - 1)) ^ (j - v₀))
        (∏ t ∈ Finset.Icc 1 (j - v₀), ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2)))
    v₀ < j →
    Squarefree D₀ →
    (∏ r ∈ D₀.primeFactors, (1 + 1 / (r : ℚ))) < R →
    R ≤ M₀ * Wq →
    ∃ M : ℕ, ∀ m : ℕ, Odd m → k₀ ≤ d * m → m.factorization q ≤ j - v₀ →
      Squarefree (ordCompl[q] (2 ^ (d * m) + 1)) →
      (∀ r : ℕ, r.Prime → r ∣ ordCompl[q] (2 ^ (d * m) + 1) → r % 4 = 1) →
      ∀ S' : Finset ℕ, 1 ≤ S'.card → S'.card ≤ d * m + 1 - k₀ →
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ 1 + 1 / (p : ℚ) < R) →
        (∀ r ∈ D₀.primeFactors, r ∈ S' ∧ ∀ p ∈ S', ¬ r ∣ 1 + p) →
        m.factorization q + ∑ p ∈ S', (1 + p).factorization q = j - v₀ →
        ((536870912 : ℚ) / 404292735 * Wq < R → 3 ∈ S' ∧ ∃ p ∈ S', 3 ∣ 1 + p) →
        (R ≤ 4 / 3 → (16777216 : ℚ) / 15751665 * Wq < R →
          3 ∉ S' ∧ 7 ∈ S' ∧ ∃ p ∈ S', 7 ∣ 1 + p) →
        ordCompl[q] (2 ^ (d * m) + 1) ∣ ∏ p ∈ S', p →
        (∏ p ∈ S', (1 + p)).factorization 2 = d * m + 1 - k₀ →
        (2 ^ (d * m) + 1) * (∏ p ∈ S', (1 + p)) =
          2 ^ (d * m + 1 - k₀) * q ^ j * ∏ p ∈ S', p →
        S'.card ≤ M

section Helpers

/- ### Section 1: Order-mod-4 divisibility and even-exponent parametrization -/

private lemma two_ne_zero_zmod {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : (2 : ZMod q) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod q) = 0 := by simpa using h
  have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)

private lemma two_le_orderOf_two {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    2 ≤ orderOf (2 : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 := two_ne_zero_zmod hq hq2
  have hpos : 0 < orderOf (2 : ZMod q) := by
    refine orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨q - 1, ?_, ?_⟩)
    · have := hq.two_le; omega
    · exact ZMod.pow_card_sub_one_eq_one h2ne
  have hne1 : orderOf (2 : ZMod q) ≠ 1 := by
    intro h1
    have h21 : (2 : ZMod q) = 1 := orderOf_eq_one_iff.mp h1
    have hq1 : q ∣ 1 := by
      have : ((1 : ℕ) : ZMod q) = 0 := by
        have hsub : (2 : ZMod q) - 1 = 0 := sub_eq_zero.mpr h21
        have h1eq : (2 : ZMod q) - 1 = 1 := by ring
        rw [h1eq] at hsub
        exact_mod_cast hsub
      exact (ZMod.natCast_eq_zero_iff 1 q).mp this
    exact hq.not_dvd_one hq1
  omega

private lemma dvd_two_pow_add_one_iff_zmod {q a : ℕ} :
    q ∣ 2 ^ a + 1 ↔ (2 : ZMod q) ^ a = -1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact ⟨fun h => eq_neg_of_add_eq_zero_left h, fun h => by rw [h, neg_add_cancel]⟩

private lemma orderOf_dvd_two_mul_and_not_dvd {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hdvd : q ∣ 2 ^ a + 1) :
    orderOf (2 : ZMod q) ∣ 2 * a ∧ ¬ orderOf (2 : ZMod q) ∣ a := by
  have hz : (2 : ZMod q) ^ a = -1 := dvd_two_pow_add_one_iff_zmod.mp hdvd
  have h2a : (2 : ZMod q) ^ (2 * a) = 1 := by
    rw [Nat.mul_comm, pow_mul, hz]
    ring
  refine ⟨orderOf_dvd_of_pow_eq_one h2a, fun hdiv => ?_⟩
  have ha1 : (2 : ZMod q) ^ a = 1 := orderOf_dvd_iff_pow_eq_one.mp hdiv
  have h20 : (2 : ZMod q) = 0 := by
    have : (-1 : ZMod q) = 1 := hz.symm.trans ha1
    linear_combination -this
  exact two_ne_zero_zmod hq hq2 h20

private lemma four_dvd_orderOf_of_even_dvd {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hev : Even a) (hdvd : q ∣ 2 ^ a + 1) :
    4 ∣ orderOf (2 : ZMod q) := by
  obtain ⟨hdiv2, hndiv⟩ := orderOf_dvd_two_mul_and_not_dvd hq hq2 hdvd
  obtain ⟨k, hk⟩ := hdiv2
  have hodd_k : Odd k := by
    refine Nat.not_even_iff_odd.mp fun hek => hndiv ?_
    obtain ⟨t, ht⟩ := hek
    have hmul : 2 * a = 2 * (orderOf (2 : ZMod q) * t) := by
      rw [hk, ht]
      ring
    exact ⟨t, by omega⟩
  have h4 : 4 ∣ orderOf (2 : ZMod q) * k := by
    obtain ⟨b, hb⟩ := hev
    rw [← hk]
    exact ⟨b, by omega⟩
  have hcop : Nat.Coprime 4 k := by
    have h2 : Nat.Coprime 2 k := Nat.coprime_two_left.mpr hodd_k
    simpa [show (2 : ℕ) ^ 2 = 4 by decide] using h2.pow_left 2
  exact hcop.dvd_of_dvd_mul_right h4

private lemma dvd_two_pow_half_orderOf_add_one {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (heven : Even (orderOf (2 : ZMod q))) :
    q ∣ 2 ^ (orderOf (2 : ZMod q) / 2) + 1 := by
  have : Fact q.Prime := ⟨hq⟩
  set o := orderOf (2 : ZMod q)
  set d := o / 2
  have ho2 : 2 ≤ o := two_le_orderOf_two hq hq2
  have h2d : 2 * d = o := by
    obtain ⟨t, ht⟩ := heven
    omega
  have hsq : ((2 : ZMod q) ^ d) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, h2d]
    exact pow_orderOf_eq_one (2 : ZMod q)
  have hne1 : (2 : ZMod q) ^ d ≠ 1 := by
    intro h1
    have hdiv : o ∣ d := orderOf_dvd_of_pow_eq_one h1
    have hle : o ≤ d := Nat.le_of_dvd (by omega) hdiv
    omega
  have hfac : ((2 : ZMod q) ^ d - 1) * ((2 : ZMod q) ^ d + 1) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact absurd (sub_eq_zero.mp h1) hne1
  · exact dvd_two_pow_add_one_iff_zmod.mpr (eq_neg_of_add_eq_zero_left h2)

private lemma exists_odd_mul_of_dvd_two_pow_add_one {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (heven : Even (orderOf (2 : ZMod q))) (hdvd : q ∣ 2 ^ a + 1) :
    ∃ m : ℕ, Odd m ∧ a = (orderOf (2 : ZMod q) / 2) * m := by
  set o := orderOf (2 : ZMod q)
  set d := o / 2
  have h2d : 2 * d = o := by
    obtain ⟨t, ht⟩ := heven
    omega
  obtain ⟨hdiv2, hndiv⟩ := orderOf_dvd_two_mul_and_not_dvd hq hq2 hdvd
  obtain ⟨m, hm⟩ := hdiv2
  have ha : a = d * m := by
    have : 2 * a = 2 * (d * m) := by
      calc 2 * a = o * m := hm
        _ = (2 * d) * m := by rw [h2d]
        _ = 2 * (d * m) := by ring
    omega
  refine ⟨m, ?_, ha⟩
  refine Nat.not_even_iff_odd.mp fun hem => hndiv ?_
  obtain ⟨k, hk⟩ := hem
  refine ⟨k, ?_⟩
  calc a = d * m := ha
    _ = d * (k + k) := by rw [hk]
    _ = (2 * d) * k := by ring
    _ = o * k := by rw [h2d]

/- ### Section 2: Lifting the Exponent (LTE) for odd powers and cofactor divisibility -/

private lemma odd_pow_add_one_factor {x n : ℕ} (hn : Odd n) :
    ∃ Q : ℕ, (x + 1) * Q = x ^ n + 1 ∧ (Q : ℤ) = ∑ i ∈ Finset.range n, (-(x : ℤ)) ^ i := by
  let QZ : ℤ := ∑ i ∈ Finset.range n, (-(x : ℤ)) ^ i
  have hgeom : QZ * (-(x : ℤ) - 1) = (-(x : ℤ)) ^ n - 1 := geom_sum_mul (-(x : ℤ)) n
  rw [hn.neg_pow] at hgeom
  have hmulZ : ((x : ℤ) + 1) * QZ = (x : ℤ) ^ n + 1 := by linarith
  have hQZ_nonneg : 0 ≤ QZ := by
    have hx1 : (0 : ℤ) < (x : ℤ) + 1 := by positivity
    have hxn : (0 : ℤ) < (x : ℤ) ^ n + 1 := by positivity
    nlinarith
  refine ⟨QZ.toNat, ?_, Int.toNat_of_nonneg hQZ_nonneg⟩
  have hcast : (QZ.toNat : ℤ) = QZ := Int.toNat_of_nonneg hQZ_nonneg
  have heqZ : (((x + 1) * QZ.toNat : ℕ) : ℤ) = ((x ^ n + 1 : ℕ) : ℤ) := by
    push_cast
    rw [hcast]
    exact hmulZ
  exact Int.ofNat.inj heqZ

private lemma lte_coprime {q x n : ℕ} (hx : q ∣ x + 1) (hn : Odd n) (hnd : ¬ q ∣ n) :
    (x ^ n + 1).factorization q = (x + 1).factorization q := by
  obtain ⟨Q, hQmul, hQZ⟩ := odd_pow_add_one_factor (x := x) hn
  have hQpos : 0 < Q := by
    by_contra! h0
    have hQ0 : Q = 0 := by omega
    rw [hQ0, mul_zero] at hQmul
    omega
  have hxz : (x : ZMod q) = -1 := by
    have h0 : ((x + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (x + 1) q).mpr hx
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hQmod : (Q : ZMod q) = (n : ZMod q) := by
    have h1 : ((Q : ℤ) : ZMod q) = ((∑ i ∈ Finset.range n, (-(x : ℤ)) ^ i : ℤ) : ZMod q) :=
      congrArg (Int.cast : ℤ → ZMod q) hQZ
    rw [Int.cast_natCast] at h1
    rw [h1, Int.cast_sum]
    have hterm : ∀ i ∈ Finset.range n, (((-(x : ℤ)) ^ i : ℤ) : ZMod q) = 1 := by
      intro i _
      push_cast
      rw [hxz, neg_neg, one_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hnotqQ : ¬ q ∣ Q := by
    intro hqQ
    have hQ0 : (Q : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff Q q).mpr hqQ
    rw [hQmod] at hQ0
    exact hnd ((ZMod.natCast_eq_zero_iff n q).mp hQ0)
  rw [← hQmul, Nat.factorization_mul (by omega) hQpos.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnotqQ, add_zero]

private lemma lte_prime_step {q x : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hx : q ∣ x + 1) :
    (x ^ q + 1).factorization q = (x + 1).factorization q + 1 := by
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  obtain ⟨Q, hQmul, hQZ⟩ := odd_pow_add_one_factor (x := x) hqodd
  have hQpos : 0 < Q := by
    by_contra! h0
    have hQ0 : Q = 0 := by omega
    rw [hQ0, mul_zero] at hQmul
    omega
  set w : ℕ := x + 1
  have hqw : (q : ℤ) ∣ (w : ℤ) := Int.natCast_dvd_natCast.mpr hx
  have hqw2 : (q : ℤ) ^ 2 ∣ (w : ℤ) ^ 2 := pow_dvd_pow_of_dvd hqw 2
  have hnegx : -(x : ℤ) = 1 - (w : ℤ) := by
    dsimp only [w]
    push_cast
    ring
  have hterm : ∀ i : ℕ, (q : ℤ) ^ 2 ∣ ((1 - (w : ℤ)) ^ i - (1 - (i : ℤ) * (w : ℤ))) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hid : (1 - (w : ℤ)) ^ (i + 1) - (1 - ((i + 1 : ℕ) : ℤ) * (w : ℤ)) =
          ((1 - (w : ℤ)) ^ i - (1 - (i : ℤ) * (w : ℤ))) * (1 - (w : ℤ)) +
            (i : ℤ) * (w : ℤ) ^ 2 := by
        push_cast
        ring
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_right hqw2 _)
  have hsum_dvd : (q : ℤ) ^ 2 ∣ (Q : ℤ) - ∑ i ∈ Finset.range q, (1 - (i : ℤ) * (w : ℤ)) := by
    rw [hQZ, hnegx, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun i _ => hterm i
  have hsum_id : ∑ i ∈ Finset.range q, (1 - (i : ℤ) * (w : ℤ)) =
      (q : ℤ) - ((∑ i ∈ Finset.range q, i : ℕ) : ℤ) * (w : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← Finset.sum_mul, Nat.cast_sum]
  have htri_dvd : (q : ℤ) ^ 2 ∣ ((∑ i ∈ Finset.range q, i : ℕ) : ℤ) * (w : ℤ) := by
    obtain ⟨r, hr⟩ := hqodd
    have htri : ∑ i ∈ Finset.range q, i = q * r := by
      have h2 := Finset.sum_range_id_mul_two q
      have hqsub : q - 1 = 2 * r := by omega
      rw [hqsub] at h2
      have hmul2 : (∑ i ∈ Finset.range q, i) * 2 = (q * r) * 2 := by
        rw [h2]
        ring
      exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hmul2
    have hqd : (q : ℤ) ∣ ((∑ i ∈ Finset.range q, i : ℕ) : ℤ) := by
      rw [htri]
      exact ⟨(r : ℤ), by push_cast; ring⟩
    have hmul := mul_dvd_mul hqd hqw
    simpa [sq] using hmul
  have hQq : (q : ℤ) ^ 2 ∣ (Q : ℤ) - (q : ℤ) := by
    rw [hsum_id] at hsum_dvd
    have hid : (Q : ℤ) - (q : ℤ) =
        ((Q : ℤ) - ((q : ℤ) - ((∑ i ∈ Finset.range q, i : ℕ) : ℤ) * (w : ℤ))) -
          ((∑ i ∈ Finset.range q, i : ℕ) : ℤ) * (w : ℤ) := by ring
    rw [hid]
    exact dvd_sub hsum_dvd htri_dvd
  have hqQ : q ∣ Q := by
    have h1 : (q : ℤ) ∣ (Q : ℤ) - (q : ℤ) :=
      (dvd_pow_self (q : ℤ) (by decide : 2 ≠ 0)).trans hQq
    have h2 : (q : ℤ) ∣ (Q : ℤ) := by
      have := dvd_add h1 (dvd_refl (q : ℤ))
      simpa using this
    exact Int.natCast_dvd_natCast.mp h2
  have hnotq2Q : ¬ q ^ 2 ∣ Q := by
    intro hq2Q
    have h1 : (q : ℤ) ^ 2 ∣ (Q : ℤ) := by
      have := Int.natCast_dvd_natCast.mpr hq2Q
      simpa using this
    have h2 : (q : ℤ) ^ 2 ∣ (q : ℤ) := by
      have := dvd_sub h1 hQq
      simpa using this
    have h3 : q ^ 2 ∣ q := Int.natCast_dvd_natCast.mp (by simpa using h2)
    have hle : q ^ 2 ≤ q := Nat.le_of_dvd hq.pos h3
    have := hq.two_le
    nlinarith
  have hQfac : Q.factorization q = 1 := by
    have hge1 : 1 ≤ Q.factorization q := (hq.dvd_iff_one_le_factorization hQpos.ne').mp hqQ
    have hlt2 : Q.factorization q < 2 := by
      by_contra! hge2
      exact hnotq2Q ((hq.pow_dvd_iff_le_factorization hQpos.ne').mpr hge2)
    omega
  rw [← hQmul, Nat.factorization_mul (by omega) hQpos.ne', Finsupp.add_apply, hQfac]

private lemma lte_prime_pow {q x : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hx : q ∣ x + 1) :
    ∀ e : ℕ, q ∣ x ^ (q ^ e) + 1 ∧ (x ^ (q ^ e) + 1).factorization q = (x + 1).factorization q + e := by
  intro e
  induction e with
  | zero => simp [hx]
  | succ e ih =>
    have hpow : x ^ (q ^ (e + 1)) + 1 = (x ^ (q ^ e)) ^ q + 1 := by rw [pow_succ, pow_mul]
    rw [hpow]
    have hstep := lte_prime_step hq hq2 ih.1
    have hqd : q ∣ (x ^ (q ^ e)) ^ q + 1 := by
      obtain ⟨Q, hQmul, _⟩ := odd_pow_add_one_factor (x := x ^ (q ^ e)) (hq.odd_of_ne_two hq2)
      exact ih.1.trans ⟨Q, hQmul.symm⟩
    exact ⟨hqd, by omega⟩

private lemma lte_two_pow_mul {q d m : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ 2 ^ d + 1)
    (hm : Odd m) :
    (2 ^ (d * m) + 1).factorization q = (2 ^ d + 1).factorization q + m.factorization q := by
  rw [pow_mul]
  have hm0 : m ≠ 0 := hm.pos.ne'
  set e := m.factorization q
  set r := ordCompl[q] m
  have hsplit : q ^ e * r = m := Nat.ordProj_mul_ordCompl_eq_self m q
  have hr_odd : Odd r := hm.of_dvd_nat (Nat.ordCompl_dvd m q)
  have hr_nd : ¬ q ∣ r := Nat.not_dvd_ordCompl hq hm0
  have hpe := lte_prime_pow hq hq2 hd e
  have hpow : (2 ^ d) ^ m + 1 = ((2 ^ d) ^ (q ^ e)) ^ r + 1 := by
    conv_rhs => rw [← pow_mul, hsplit]
  rw [hpow, lte_coprime hpe.1 hr_odd hr_nd, hpe.2]

private lemma ordCompl_dvd_of_odd_mul {q d m : ℕ} (hq : q.Prime) (hm : Odd m) :
    ordCompl[q] (2 ^ d + 1) ∣ ordCompl[q] (2 ^ (d * m) + 1) := by
  obtain ⟨Q, hQmul, _⟩ := odd_pow_add_one_factor (x := 2 ^ d) hm
  have hdvd : 2 ^ d + 1 ∣ 2 ^ (d * m) + 1 := ⟨Q, by rw [pow_mul, hQmul]⟩
  have h1 : ordCompl[q] (2 ^ d + 1) ∣
      q ^ (2 ^ (d * m) + 1).factorization q * ordCompl[q] (2 ^ (d * m) + 1) := by
    rw [Nat.ordProj_mul_ordCompl_eq_self]
    exact (Nat.ordCompl_dvd (2 ^ d + 1) q).trans hdvd
  have hcop : Nat.Coprime (ordCompl[q] (2 ^ d + 1)) (q ^ (2 ^ (d * m) + 1).factorization q) :=
    ((hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hq (by positivity))).symm).pow_right _
  exact hcop.dvd_of_dvd_mul_left h1

/- ### Section 3: Balance invariants, no-parent cofactor lock, and `mod 4 = 3` parent forcing -/

private lemma mem_S'_of_dvd {q k₀ j a c : ℕ} {S' : Finset ℕ} (hq : q.Prime)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcq : c ≠ q)
    (hd : c ∣ (2 ^ a + 1) * ∏ p ∈ S', (1 + p)) : c ∈ S' := by
  rw [hbal] at hd
  rcases hc.dvd_mul.mp hd with h2q | hprod
  · rcases hc.dvd_mul.mp h2q with h2 | hqpow
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h2)) hc2
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc hq).mp (hc.dvd_of_dvd_pow hqpow)) hcq
  · obtain ⟨p, hpS, hcp⟩ := (hc.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp hprod
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hS' p hpS).1).mp hcp]

private lemma not_sq_dvd_lhs {q k₀ j a c : ℕ} {S' : Finset ℕ} (hq : q.Prime)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcq : c ≠ q) :
    ¬ c * c ∣ (2 ^ a + 1) * ∏ p ∈ S', (1 + p) := by
  intro hd
  have hcS : c ∈ S' := mem_S'_of_dvd hq hS' hbal hc hc2 hcq ((dvd_mul_right c c).trans hd)
  rw [hbal, ← Finset.mul_prod_erase S' (fun p => p) hcS, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S'.erase c, p :=
    Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases hc.dvd_mul.mp h1 with h2q | hprod
  · rcases hc.dvd_mul.mp h2q with h2 | hqpow
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h2)) hc2
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc hq).mp (hc.dvd_of_dvd_pow hqpow)) hcq
  · obtain ⟨p, hpS, hcp⟩ := (hc.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp hprod
    have heq := (Nat.prime_dvd_prime_iff_eq hc (hS' p (Finset.mem_of_mem_erase hpS)).1).mp hcp
    exact (Finset.ne_of_mem_erase hpS) heq.symm

private lemma shift_dvd_inj {q k₀ j a c p p' : ℕ} {S' : Finset ℕ} (hq : q.Prime)
    (hS' : ∀ x ∈ S', x.Prime ∧ x ≠ 2 ∧ x ≠ q)
    (hbal : (2 ^ a + 1) * (∏ x ∈ S', (1 + x)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ x ∈ S', x)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcq : c ≠ q)
    (hp : p ∈ S') (hp' : p' ∈ S') (hd : c ∣ 1 + p) (hd' : c ∣ 1 + p') : p = p' := by
  by_contra hne
  apply not_sq_dvd_lhs hq hS' hbal hc hc2 hcq
  have hsub : ({p, p'} : Finset ℕ) ⊆ S' := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp
    · rw [Finset.mem_singleton.mp hx]; exact hp'
  have h1 : (1 + p) * (1 + p') ∣ ∏ x ∈ S', (1 + x) := by
    have := Finset.prod_dvd_prod_of_subset _ _ (fun x => 1 + x) hsub
    rwa [Finset.prod_pair hne] at this
  exact dvd_mul_of_dvd_right ((mul_dvd_mul hd hd').trans h1) _

private lemma factorization_q_balance {q k₀ j a : ℕ} {S' : Finset ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p) :
    (2 ^ a + 1).factorization q + ∑ p ∈ S', (1 + p).factorization q = j := by
  have h1p_ne : ∀ p ∈ S', 1 + p ≠ 0 := fun _ _ => by omega
  have hp_ne : ∀ p ∈ S', p ≠ 0 := fun p hp => (hS' p hp).1.ne_zero
  have hprod1_ne : ∏ p ∈ S', (1 + p) ≠ 0 := Finset.prod_ne_zero_iff.mpr h1p_ne
  have hprod_ne : ∏ p ∈ S', p ≠ 0 := Finset.prod_ne_zero_iff.mpr hp_ne
  have hfac := congrArg (fun n : ℕ => n.factorization q) hbal
  try dsimp only at hfac
  rw [Nat.factorization_mul (by positivity) hprod1_ne, Finsupp.add_apply,
    Nat.factorization_prod h1p_ne, Finsupp.finsetSum_apply] at hfac
  rw [Nat.factorization_mul (mul_ne_zero (by positivity) (pow_ne_zero j hq.ne_zero)) hprod_ne,
    Nat.factorization_mul (by positivity) (pow_ne_zero j hq.ne_zero),
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.prime_two.factorization_pow, hq.factorization_pow,
    Finsupp.single_eq_of_ne hq2, Finsupp.single_eq_same,
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3.factorization_prod_primes
      (fun p hp => (hS' p hp).1) q] at hfac
  have hqnS : q ∉ S' := fun h => (hS' q h).2.2 rfl
  simpa [hqnS] using hfac

private lemma rat_balance_eq {q k₀ j a : ℕ} {S' : Finset ℕ} (ha : k₀ ≤ a) (hk₀ : 2 ≤ k₀)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p) :
    (1 + 1 / (2 : ℚ) ^ a) * ∏ p ∈ S', (1 + 1 / (p : ℚ)) = (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) := by
  have hpos : ∀ p ∈ S', (0 : ℚ) < (p : ℚ) := fun p hp => by exact_mod_cast (hS' p hp).1.pos
  have hprod_pos : (0 : ℚ) < ∏ p ∈ S', (p : ℚ) := Finset.prod_pos hpos
  have h2a_pos : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  have h2k_pos : (0 : ℚ) < (2 : ℚ) ^ (k₀ - 1) := by positivity
  have h2split : (2 : ℚ) ^ a = (2 : ℚ) ^ (a + 1 - k₀) * (2 : ℚ) ^ (k₀ - 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hcast : ((2 : ℚ) ^ a + 1) * ∏ p ∈ S', (1 + (p : ℚ)) =
      (2 : ℚ) ^ (a + 1 - k₀) * (q : ℚ) ^ j * ∏ p ∈ S', (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) hbal
    push_cast at h
    exact h
  have hprod_eq : ∏ p ∈ S', (1 + 1 / (p : ℚ)) =
      (∏ p ∈ S', (1 + (p : ℚ))) / ∏ p ∈ S', (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℚ) ≠ 0 := (hpos p hp).ne'
    field_simp
    ring
  rw [hprod_eq]
  have h1 : (1 + 1 / (2 : ℚ) ^ a) = ((2 : ℚ) ^ a + 1) / (2 : ℚ) ^ a := by
    field_simp
  rw [h1, div_mul_div_comm, div_eq_div_iff (mul_pos h2a_pos hprod_pos).ne' h2k_pos.ne']
  calc
    ((2 : ℚ) ^ a + 1) * (∏ p ∈ S', (1 + (p : ℚ))) * (2 : ℚ) ^ (k₀ - 1)
        = (2 : ℚ) ^ (a + 1 - k₀) * (q : ℚ) ^ j * (∏ p ∈ S', (p : ℚ)) * (2 : ℚ) ^ (k₀ - 1) := by
          rw [hcast]
    _ = (q : ℚ) ^ j * (((2 : ℚ) ^ (a + 1 - k₀) * (2 : ℚ) ^ (k₀ - 1)) * ∏ p ∈ S', (p : ℚ)) := by
          ring
    _ = (q : ℚ) ^ j * ((2 : ℚ) ^ a * ∏ p ∈ S', (p : ℚ)) := by rw [← h2split]

private lemma prod_lt_R {q k₀ j a : ℕ} {S' : Finset ℕ} (ha : k₀ ≤ a) (hk₀ : 2 ≤ k₀)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p) :
    ∏ p ∈ S', (1 + 1 / (p : ℚ)) < (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) := by
  have hrat := rat_balance_eq ha hk₀ hS' hbal
  have hprod_pos : (0 : ℚ) < ∏ p ∈ S', (1 + 1 / (p : ℚ)) :=
    Finset.prod_pos fun p hp => by
      have : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (hS' p hp).1.pos
      positivity
  have hfac_gt1 : (1 : ℚ) < 1 + 1 / (2 : ℚ) ^ a := by
    have : (0 : ℚ) < 1 / (2 : ℚ) ^ a := by positivity
    linarith
  nlinarith

private lemma one_add_inv_lt_R {q k₀ j a p : ℕ} {S' : Finset ℕ} (ha : k₀ ≤ a) (hk₀ : 2 ≤ k₀)
    (hS' : ∀ x ∈ S', x.Prime ∧ x ≠ 2 ∧ x ≠ q)
    (hbal : (2 ^ a + 1) * (∏ x ∈ S', (1 + x)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ x ∈ S', x)
    (hp : p ∈ S') :
    1 + 1 / (p : ℚ) < (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) := by
  have hlt := prod_lt_R ha hk₀ hS' hbal
  have hge1 : ∀ x ∈ S', (1 : ℚ) ≤ 1 + 1 / (x : ℚ) := fun x _ => by
    have : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  have hle : 1 + 1 / (p : ℚ) ≤ ∏ x ∈ S', (1 + 1 / (x : ℚ)) := by
    rw [← Finset.mul_prod_erase S' (fun x : ℕ => 1 + 1 / (x : ℚ)) hp]
    have hrest : (1 : ℚ) ≤ ∏ x ∈ S'.erase p, (1 + 1 / (x : ℚ)) :=
      Finset.one_le_prod fun x hx => hge1 x (Finset.mem_of_mem_erase hx)
    have hp0 : (0 : ℚ) ≤ 1 + 1 / (p : ℚ) := by positivity
    nlinarith
  linarith

private lemma mem_S'_and_no_parent_of_D0 {q k₀ j d m r : ℕ} {S' : Finset ℕ}
    (hq : q.Prime) (hd1 : 1 ≤ d) (hm : Odd m)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ (d * m) + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (d * m + 1 - k₀) * q ^ j * ∏ p ∈ S', p)
    (hr : r ∈ (ordCompl[q] (2 ^ d + 1)).primeFactors) :
    r ∈ S' ∧ ∀ p ∈ S', ¬ r ∣ 1 + p := by
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hrdD0 : r ∣ ordCompl[q] (2 ^ d + 1) := Nat.dvd_of_mem_primeFactors hr
  have hrd2 : r ∣ 2 ^ (d * m) + 1 :=
    (hrdD0.trans (ordCompl_dvd_of_odd_mul hq hm)).trans (Nat.ordCompl_dvd _ q)
  have hr2 : r ≠ 2 := by
    rintro rfl
    have hodd : Odd (2 ^ d + 1) := (even_two.pow_of_ne_zero (by omega)).add_odd odd_one
    have h2 : 2 ∣ 2 ^ d + 1 := hrdD0.trans (Nat.ordCompl_dvd _ q)
    exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h2)
  have hrq : r ≠ q := by
    rintro rfl
    exact Nat.not_dvd_ordCompl hq (by positivity) hrdD0
  refine ⟨mem_S'_of_dvd hq hS' hbal hrp hr2 hrq (dvd_mul_of_dvd_left hrd2 _), ?_⟩
  intro p hp hdp
  apply not_sq_dvd_lhs hq hS' hbal hrp hr2 hrq
  exact mul_dvd_mul hrd2 (hdp.trans (Finset.dvd_prod_of_mem _ hp))

private lemma exists_parent_of_mod_four_eq_three {q k₀ j a c : ℕ} {S' : Finset ℕ}
    (hq : q.Prime) (hq4 : q % 4 = 1)
    (hmod4 : ∀ r : ℕ, r.Prime → r ∣ ordCompl[q] (2 ^ a + 1) → r % 4 = 1)
    (hbal : (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p)
    (hc : c.Prime) (hc4 : c % 4 = 3) (hcS : c ∈ S') :
    ∃ p ∈ S', c ∣ 1 + p := by
  have hcq : c ≠ q := by omega
  have hc_ndvd_ord : ¬ c ∣ ordCompl[q] (2 ^ a + 1) := fun h => by
    have := hmod4 c hc h
    omega
  have hc_ndvd_pow : ¬ c ∣ 2 ^ a + 1 := by
    intro hd
    rw [← Nat.ordProj_mul_ordCompl_eq_self (2 ^ a + 1) q] at hd
    rcases hc.dvd_mul.mp hd with hqp | hord
    · exact hcq ((Nat.prime_dvd_prime_iff_eq hc hq).mp (hc.dvd_of_dvd_pow hqp))
    · exact hc_ndvd_ord hord
  have hc_dvd_lhs : c ∣ (2 ^ a + 1) * ∏ p ∈ S', (1 + p) := by
    rw [hbal]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hcS) _
  rcases hc.dvd_mul.mp hc_dvd_lhs with h1 | h2
  · exact absurd h1 hc_ndvd_pow
  · exact (hc.prime.dvd_finsetProd_iff (fun p : ℕ => 1 + p)).mp h2

/- ### Section 4: Sharpened `β`-weighted Graham ceiling -/

private lemma B_ge_one {x : ℕ} (hx : 2 ≤ x) : (1 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
  have hx' : (2 : ℚ) ≤ x := by exact_mod_cast hx
  rw [le_div_iff₀ (by linarith)]
  linarith

private lemma prod_q_leaves_le {q jrem : ℕ} {Lq : Finset ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hLq : ∀ l ∈ Lq, l.Prime ∧ l ≠ 2 ∧ q ∣ l + 1 ∧
      ∃ e, l + 1 = 2 ^ e * q ^ ((l + 1).factorization q))
    (hsum : ∑ l ∈ Lq, (l + 1).factorization q ≤ jrem) :
    ∏ l ∈ Lq, (((l : ℚ) + 1) / ((l : ℚ) - 1)) ≤
      min (((q : ℚ) / ((q : ℚ) - 1)) ^ jrem)
        (∏ t ∈ Finset.Icc 1 jrem, ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2))) := by
  let B : ℕ → ℚ := fun x => ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hq' : (3 : ℚ) ≤ q := by exact_mod_cast hq3
  have hB0 : ∀ l ∈ Lq, 0 ≤ B l := fun l hl => by linarith [B_ge_one (hLq l hl).1.two_le]
  refine le_min ?_ ?_
  · have hbound : ∀ l ∈ Lq, B l ≤ (q : ℚ) / ((q : ℚ) - 1) := by
      intro l hl
      have h2q : 2 * q ≤ l + 1 :=
        two_mul_le hq hq2 (hLq l hl).1 (hLq l hl).2.1 (hLq l hl).2.2.1
      have hba : B l ≤ B (2 * q - 1) := B_anti (by omega) (by omega)
      have heq : B (2 * q - 1) = (q : ℚ) / ((q : ℚ) - 1) := by
        dsimp only [B]
        have hcast : ((2 * q - 1 : ℕ) : ℚ) = 2 * (q : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega)]
          push_cast
          ring
        rw [hcast, div_eq_div_iff (by linarith) (by linarith)]
        ring
      exact heq ▸ hba
    have hcard_le : Lq.card ≤ jrem := by
      have h1 : Lq.card = ∑ _l ∈ Lq, (1 : ℕ) := by simp
      have h2 : ∑ _l ∈ Lq, (1 : ℕ) ≤ ∑ l ∈ Lq, (l + 1).factorization q :=
        Finset.sum_le_sum fun l hl =>
          (hq.dvd_iff_one_le_factorization (by omega)).mp (hLq l hl).2.2.1
      omega
    have hbase_ge1 : (1 : ℚ) ≤ (q : ℚ) / ((q : ℚ) - 1) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    calc
      ∏ l ∈ Lq, B l ≤ ∏ _l ∈ Lq, ((q : ℚ) / ((q : ℚ) - 1)) := Finset.prod_le_prod hB0 hbound
      _ = ((q : ℚ) / ((q : ℚ) - 1)) ^ Lq.card := Finset.prod_const _
      _ ≤ ((q : ℚ) / ((q : ℚ) - 1)) ^ jrem := pow_le_pow_right₀ hbase_ge1 hcard_le
  · have hmaps : ∀ l ∈ Lq, (l + 1).factorization q ∈ Finset.Icc 1 jrem := by
      intro l hl
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · exact (hq.dvd_iff_one_le_factorization (by omega)).mp (hLq l hl).2.2.1
      · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hl).trans hsum
    rw [← Finset.prod_fiberwise_of_maps_to hmaps B]
    refine Finset.prod_le_prod
      (fun t _ => Finset.prod_nonneg fun l hl => hB0 l (Finset.mem_filter.mp hl).1)
      fun t ht => ?_
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hqt3 : 3 ≤ q ^ t := calc
      3 ≤ q := hq3
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ t := Nat.pow_le_pow_right (by omega) ht1
    have htb := tail_bound _ (Lq.filter (fun l => (l + 1).factorization q = t))
      (2 * q ^ t - 1) rfl (by omega)
      (fun l hl => by
        obtain ⟨hlL, hteq⟩ := Finset.mem_filter.mp hl
        obtain ⟨e, he⟩ := (hLq l hlL).2.2.2
        rw [hteq] at he
        have he1 : 1 ≤ e := by
          by_contra! he0
          have h0 : e = 0 := by omega
          rw [h0, pow_zero, one_mul] at he
          have hodd_qt : Odd (q ^ t) := (hq.odd_of_ne_two hq2).pow
          have hev_l1 : Even (l + 1) := ((hLq l hlL).1.odd_of_ne_two (hLq l hlL).2.1).add_one
          rw [he] at hev_l1
          obtain ⟨u, hu⟩ := hodd_qt
          obtain ⟨v, hv⟩ := hev_l1
          omega
        have h2e : 2 ≤ 2 ^ e := calc
          2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he1
        have hmul : 2 * q ^ t ≤ 2 ^ e * q ^ t := Nat.mul_le_mul_right (q ^ t) h2e
        omega)
      (fun l hl l' hl' hlt => by
        obtain ⟨hlL, hteq⟩ := Finset.mem_filter.mp hl
        obtain ⟨hlL', hteq'⟩ := Finset.mem_filter.mp hl'
        obtain ⟨e, he⟩ := (hLq l hlL).2.2.2
        obtain ⟨e', he'⟩ := (hLq l' hlL').2.2.2
        rw [hteq] at he
        rw [hteq'] at he'
        have hee : e < e' := by
          by_contra hcon
          have hpow : 2 ^ e' ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
          have hmul : 2 ^ e' * q ^ t ≤ 2 ^ e * q ^ t := Nat.mul_le_mul_right (q ^ t) hpow
          omega
        have hpow : 2 ^ (e + 1) ≤ 2 ^ e' := Nat.pow_le_pow_right (by decide) (by omega)
        have hmul : 2 ^ (e + 1) * q ^ t ≤ 2 ^ e' * q ^ t := Nat.mul_le_mul_right (q ^ t) hpow
        have hmul2 : 2 * (2 ^ e * q ^ t) ≤ 2 ^ e' * q ^ t :=
          le_trans (le_of_eq (by ring)) hmul
        omega)
    have heq : (((2 * q ^ t - 1 : ℕ) : ℚ) + 1) / (((2 * q ^ t - 1 : ℕ) : ℚ) - 3) =
        (q : ℚ) ^ t / ((q : ℚ) ^ t - 2) := by
      have hcast : ((2 * q ^ t - 1 : ℕ) : ℚ) = 2 * (q : ℚ) ^ t - 1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      have hqt' : (3 : ℚ) ≤ (q : ℚ) ^ t := by exact_mod_cast hqt3
      rw [hcast, div_eq_div_iff (by linarith) (by linarith)]
      ring
    exact heq ▸ htb

private lemma beta_le_B (q x : ℕ) :
    (if x = 3 then (if q = 5 then (8 : ℚ) / 5 else 16 / 9)
     else if x = 5 then (4 : ℚ) / 3
     else if x = 7 then (96 : ℚ) / 77
     else if x = 13 then (12 : ℚ) / 11
     else if x = 31 then (256 : ℚ) / 243
     else if x = 61 then (248 : ℚ) / 243
     else if x = 103 then (78 : ℚ) / 77
     else if x = 127 then (96 : ℚ) / 95
     else ((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
  split_ifs with h3 hq5 h5 h7 h13 h31 h61 h103 h127
  · subst h3; norm_num
  · subst h3; norm_num
  · subst h5; norm_num
  · subst h7; norm_num
  · subst h13; norm_num
  · subst h31; norm_num
  · subst h61; norm_num
  · subst h103; norm_num
  · subst h127; norm_num
  · exact le_rfl

private lemma one_add_le_beta (q x : ℕ) (hx : 2 ≤ x) :
    1 + 1 / (x : ℚ) ≤
    (if x = 3 then (if q = 5 then (8 : ℚ) / 5 else 16 / 9)
     else if x = 5 then (4 : ℚ) / 3
     else if x = 7 then (96 : ℚ) / 77
     else if x = 13 then (12 : ℚ) / 11
     else if x = 31 then (256 : ℚ) / 243
     else if x = 61 then (248 : ℚ) / 243
     else if x = 103 then (78 : ℚ) / 77
     else if x = 127 then (96 : ℚ) / 95
     else ((x : ℚ) + 1) / ((x : ℚ) - 1)) := by
  split_ifs with h3 hq5 h5 h7 h13 h31 h61 h103 h127
  · subst h3; norm_num
  · subst h3; norm_num
  · subst h5; norm_num
  · subst h7; norm_num
  · subst h13; norm_num
  · subst h31; norm_num
  · subst h61; norm_num
  · subst h103; norm_num
  · subst h127; norm_num
  · exact one_add_le_B hx

private lemma beta_step {q p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpq : p ≠ q)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p + 1) :
    (1 + 1 / (c : ℚ)) *
      (if p = 3 then (if q = 5 then (8 : ℚ) / 5 else 16 / 9)
       else if p = 5 then (4 : ℚ) / 3
       else if p = 7 then (96 : ℚ) / 77
       else if p = 13 then (12 : ℚ) / 11
       else if p = 31 then (256 : ℚ) / 243
       else if p = 61 then (248 : ℚ) / 243
       else if p = 103 then (78 : ℚ) / 77
       else if p = 127 then (96 : ℚ) / 95
       else ((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
    (if c = 3 then (if q = 5 then (8 : ℚ) / 5 else 16 / 9)
     else if c = 5 then (4 : ℚ) / 3
     else if c = 7 then (96 : ℚ) / 77
     else if c = 13 then (12 : ℚ) / 11
     else if c = 31 then (256 : ℚ) / 243
     else if c = 61 then (248 : ℚ) / 243
     else if c = 103 then (78 : ℚ) / 77
     else if c = 127 then (96 : ℚ) / 95
     else ((c : ℚ) + 1) / ((c : ℚ) - 1)) := by
  have h2dvd : 2 ∣ p + 1 := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp2
    exact ⟨t + 1, by omega⟩
  have h2c : 2 * c ∣ p + 1 :=
    (Nat.coprime_two_left.mpr (hc.odd_of_ne_two hc2)).mul_dvd_of_dvd_of_dvd h2dvd hd
  obtain ⟨k, hk⟩ := h2c
  have hk1 : 1 ≤ k := by
    by_contra! hk0
    have : k = 0 := by omega
    rw [this, mul_zero] at hk
    omega
  have hleB : ∀ m : ℕ, 2 ≤ m → m ≤ p →
      (1 + 1 / (c : ℚ)) *
        (if p = 3 then (if q = 5 then (8 : ℚ) / 5 else 16 / 9)
         else if p = 5 then (4 : ℚ) / 3
         else if p = 7 then (96 : ℚ) / 77
         else if p = 13 then (12 : ℚ) / 11
         else if p = 31 then (256 : ℚ) / 243
         else if p = 61 then (248 : ℚ) / 243
         else if p = 103 then (78 : ℚ) / 77
         else if p = 127 then (96 : ℚ) / 95
         else ((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
      (1 + 1 / (c : ℚ)) * (((m : ℚ) + 1) / ((m : ℚ) - 1)) := fun m hm hmp =>
    mul_le_mul_of_nonneg_left ((beta_le_B q p).trans (B_anti hm hmp)) (by positivity)
  by_cases hspec : c ∈ ({3, 5, 7, 13, 31, 61, 103, 127} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hspec
    rcases hspec with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · by_cases hk_1 : k = 1
      · have hp5 : p = 5 := by omega
        subst hp5
        have hq5 : q ≠ 5 := fun h => hpq h.symm
        rw [if_pos rfl, if_neg hq5, if_neg (by decide), if_pos rfl]
        norm_num
      · have hp11 : 11 ≤ p := by omega
        refine (hleB 11 (by decide) hp11).trans ?_
        rw [if_pos rfl]
        split_ifs <;> norm_num
    · have hk2 : 2 ≤ k := by
        by_contra! hklt
        have := hp.eq_one_or_self_of_dvd 3 ⟨3, by omega⟩; omega
      have hp19 : 19 ≤ p := by omega
      exact (hleB 19 (by decide) hp19).trans (by norm_num)
    · by_cases hk_1 : k = 1
      · have hp13 : p = 13 := by omega
        subst hp13
        norm_num
      · have hk3 : 3 ≤ k := by
          by_contra! hklt
          have := hp.eq_one_or_self_of_dvd 3 ⟨9, by omega⟩; omega
        have hp41 : 41 ≤ p := by omega
        exact (hleB 41 (by decide) hp41).trans (by norm_num)
    · by_cases hk_4 : k = 4
      · have hp103 : p = 103 := by omega
        subst hp103
        norm_num
      · have hk7 : 7 ≤ k := by
          by_contra! hklt
          have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 6 := by omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl
          · have := hp.eq_one_or_self_of_dvd 5 ⟨5, by omega⟩; omega
          · have := hp.eq_one_or_self_of_dvd 3 ⟨17, by omega⟩; omega
          · have := hp.eq_one_or_self_of_dvd 7 ⟨11, by omega⟩; omega
          · have := hp.eq_one_or_self_of_dvd 3 ⟨43, by omega⟩; omega
          · have := hp.eq_one_or_self_of_dvd 5 ⟨31, by omega⟩; omega
        have hp181 : 181 ≤ p := by omega
        exact (hleB 181 (by decide) hp181).trans (by norm_num)
    · by_cases hk_1 : k = 1
      · have hp61 : p = 61 := by omega
        subst hp61
        norm_num
      · have hk3 : 3 ≤ k := by
          by_contra! hklt
          have := hp.eq_one_or_self_of_dvd 3 ⟨41, by omega⟩; omega
        have hp185 : 185 ≤ p := by omega
        exact (hleB 185 (by decide) hp185).trans (by norm_num)
    · have hk4 : 4 ≤ k := by
        by_contra! hklt
        have hcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hcases with rfl | rfl | rfl
        · have := hp.eq_one_or_self_of_dvd 11 ⟨11, by omega⟩; omega
        · have := hp.eq_one_or_self_of_dvd 3 ⟨81, by omega⟩; omega
        · have := hp.eq_one_or_self_of_dvd 5 ⟨73, by omega⟩; omega
      have hp487 : 487 ≤ p := by omega
      exact (hleB 487 (by decide) hp487).trans (by norm_num)
    · have hk3 : 3 ≤ k := by
        by_contra! hklt
        have hcases : k = 1 ∨ k = 2 := by omega
        rcases hcases with rfl | rfl
        · have := hp.eq_one_or_self_of_dvd 5 ⟨41, by omega⟩; omega
        · have := hp.eq_one_or_self_of_dvd 3 ⟨137, by omega⟩; omega
      have hp617 : 617 ≤ p := by omega
      exact (hleB 617 (by decide) hp617).trans (by norm_num)
    · have hk3 : 3 ≤ k := by
        by_contra! hklt
        have hcases : k = 1 ∨ k = 2 := by omega
        rcases hcases with rfl | rfl
        · have := hp.eq_one_or_self_of_dvd 11 ⟨23, by omega⟩; omega
        · have := hp.eq_one_or_self_of_dvd 3 ⟨169, by omega⟩; omega
      have hp761 : 761 ≤ p := by omega
      exact (hleB 761 (by decide) hp761).trans (by norm_num)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hspec
    rcases hspec with ⟨hc3, hc5, hc7, hc13, hc31, hc61, hc103, hc127⟩
    simp only [hc3, hc5, hc7, hc13, hc31, hc61, hc103, hc127, ↓reduceIte]
    exact (mul_le_mul_of_nonneg_left (beta_le_B q p) (by positivity)).trans
      (B_step hc.two_le (two_mul_le hc hc2 hp hp2 hd))

private lemma graham_beta_ceiling {q k₀ j a v₀ : ℕ} {S' : Finset ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hv₀ : v₀ ≤ (2 ^ a + 1).factorization q)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p) :
    ∏ p ∈ S', (1 + 1 / (p : ℚ)) ≤
      ((if 3 ∈ S' then (if q = 5 then (8 : ℚ) / 5 else 16 / 9) else 1) *
       (if 7 ∈ S' then (96 : ℚ) / 77 else 1) *
       (if 31 ∈ S' then (256 : ℚ) / 243 else 1) *
       (if 127 ∈ S' then (96 : ℚ) / 95 else 1) *
       (2048 / 2047)) *
      min (((q : ℚ) / ((q : ℚ) - 1)) ^ (j - v₀))
        (∏ t ∈ Finset.Icc 1 (j - v₀), ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2))) := by
  let g : ℕ → ℕ := fun p => Nat.minFac (ordCompl[q] (ordCompl[2] (p + 1)))
  let B : ℕ → ℚ := fun x => ((x : ℚ) + 1) / ((x : ℚ) - 1)
  let β : ℕ → ℚ := fun x =>
    if x = 3 then (if q = 5 then (8 : ℚ) / 5 else 16 / 9)
    else if x = 5 then (4 : ℚ) / 3
    else if x = 7 then (96 : ℚ) / 77
    else if x = 13 then (12 : ℚ) / 11
    else if x = 31 then (256 : ℚ) / 243
    else if x = 61 then (248 : ℚ) / 243
    else if x = 103 then (78 : ℚ) / 77
    else if x = 127 then (96 : ℚ) / 95
    else B x
  have hβ_le_B : ∀ x : ℕ, 2 ≤ x → β x ≤ B x := fun x _ => beta_le_B q x
  have hone_le_β : ∀ x : ℕ, 2 ≤ x → 1 + 1 / (x : ℚ) ≤ β x := fun x hx => one_add_le_beta q x hx
  have hβ_ge_one : ∀ x : ℕ, 2 ≤ x → (1 : ℚ) ≤ β x := fun x hx => by
    have h0 : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith [hone_le_β x hx]
  have hβ_step : ∀ p c : ℕ, p.Prime → p ≠ 2 → p ≠ q → c.Prime → c ≠ 2 → c ∣ p + 1 →
      (1 + 1 / (c : ℚ)) * β p ≤ β c := fun p c hp hp2 hpq hc hc2 hd =>
    beta_step hp hp2 hpq hc hc2 hd
  have hg_dvd : ∀ p : ℕ, g p ∣ p + 1 := fun p =>
    (Nat.minFac_dvd _).trans ((Nat.ordCompl_dvd _ q).trans (Nat.ordCompl_dvd _ 2))
  have hg_eq_one : ∀ p : ℕ, g p = 1 → ∃ e, p + 1 = 2 ^ e * q ^ ((p + 1).factorization q) := by
    intro p h1
    set m := ordCompl[2] (p + 1)
    have hcomp1 : ordCompl[q] m = 1 := Nat.minFac_eq_one_iff.mp h1
    have hsplit2 : 2 ^ (p + 1).factorization 2 * m = p + 1 :=
      Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
    have hsplitq : q ^ m.factorization q * ordCompl[q] m = m :=
      Nat.ordProj_mul_ordCompl_eq_self m q
    rw [hcomp1, mul_one] at hsplitq
    have hm_pos : m ≠ 0 := (Nat.ordCompl_pos 2 (by omega)).ne'
    have hfacq : m.factorization q = (p + 1).factorization q := by
      have hf := congrArg (fun n : ℕ => n.factorization q) hsplit2
      try dsimp only at hf
      rw [Nat.factorization_mul (by positivity) hm_pos, Finsupp.add_apply,
        Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hq2, zero_add] at hf
      exact hf
    refine ⟨(p + 1).factorization 2, ?_⟩
    have hqm : q ^ (p + 1).factorization q = m := by rw [← hfacq]; exact hsplitq
    rw [hqm]
    exact hsplit2.symm
  have hg_ne_one : ∀ p : ℕ, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ q := by
    intro p hne
    have ho1 : ordCompl[q] (ordCompl[2] (p + 1)) ≠ 1 :=
      fun h => hne (Nat.minFac_eq_one_iff.mpr h)
    refine ⟨Nat.minFac_prime ho1, ?_, ?_⟩
    · intro h2
      have h3 : g p ∣ ordCompl[q] (ordCompl[2] (p + 1)) := Nat.minFac_dvd _
      rw [h2] at h3
      have hd : 2 ∣ ordCompl[2] (p + 1) := h3.trans (Nat.ordCompl_dvd _ q)
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega) hd
    · intro hqeq
      have h3 : g p ∣ ordCompl[q] (ordCompl[2] (p + 1)) := Nat.minFac_dvd _
      rw [hqeq] at h3
      exact Nat.not_dvd_ordCompl hq (Nat.ordCompl_pos 2 (by omega)).ne' h3
  have hg_mem_of_ne_one : ∀ p ∈ S', g p ≠ 1 → g p ∈ S' := by
    intro p hp hne
    obtain ⟨hgp, hg2, hgq⟩ := hg_ne_one p hne
    have hd1 : g p ∣ 1 + p := by rw [add_comm]; exact hg_dvd p
    exact mem_S'_of_dvd hq hS' hbal hgp hg2 hgq
      (dvd_mul_of_dvd_right (hd1.trans (Finset.dvd_prod_of_mem _ hp)) _)
  have hg_ne_one_of_mem : ∀ p ∈ S', g p ∈ S' → g p ≠ 1 := by
    intro p _ hmem h1
    have hprime := (hS' (g p) hmem).1
    rw [h1] at hprime
    exact Nat.not_prime_one hprime
  have hpath : ∏ p ∈ S', (1 + 1 / (p : ℚ)) ≤ ∏ l ∈ S'.filter (fun l => g l ∉ S'), β l := by
    refine path_bound g β S'.card S' rfl
      (fun p hp => (hS' p hp).1.pos)
      (fun p hp hgmem => by
        obtain ⟨hgp, hg2, _⟩ := hg_ne_one p (hg_ne_one_of_mem p hp hgmem)
        have h2m := two_mul_le hgp hg2 (hS' p hp).1 (hS' p hp).2.1 (hg_dvd p)
        have := hgp.two_le
        omega)
      (fun p hp p' hp' hgmem heq => by
        obtain ⟨hgp, hg2, hgq⟩ := hg_ne_one p (hg_ne_one_of_mem p hp hgmem)
        have hd1 : g p ∣ 1 + p := by rw [add_comm]; exact hg_dvd p
        have hd2 : g p ∣ 1 + p' := by rw [heq, add_comm]; exact hg_dvd p'
        exact shift_dvd_inj hq hS' hbal hgp hg2 hgq hp hp' hd1 hd2)
      (fun p hp => hone_le_β p (hS' p hp).1.two_le)
      (fun p hp hgmem => by
        obtain ⟨hgp, hg2, _⟩ := hg_ne_one p (hg_ne_one_of_mem p hp hgmem)
        exact hβ_step p (g p) (hS' p hp).1 (hS' p hp).2.1 (hS' p hp).2.2 hgp hg2 (hg_dvd p))
  set L := S'.filter (fun l => g l ∉ S')
  have hleaf_form : ∀ l ∈ L, ∃ e, l + 1 = 2 ^ e * q ^ ((l + 1).factorization q) := by
    intro l hl
    obtain ⟨hlS, hgl⟩ := Finset.mem_filter.mp hl
    by_cases h1 : g l = 1
    · exact hg_eq_one l h1
    · exact absurd (hg_mem_of_ne_one l hlS h1) hgl
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun l => q ∣ l + 1) β
  set Lq := L.filter (fun l => q ∣ l + 1)
  set L₀ := L.filter (fun l => ¬ q ∣ l + 1)
  have hL0_mers : ∀ l ∈ L₀, l.Prime ∧ l ∈ S' ∧ ∃ e, l + 1 = 2 ^ e := by
    intro l hl
    obtain ⟨hlL, hnq⟩ := Finset.mem_filter.mp hl
    have hlS : l ∈ S' := (Finset.mem_filter.mp hlL).1
    obtain ⟨e, he⟩ := hleaf_form l hlL
    rw [Nat.factorization_eq_zero_of_not_dvd hnq, pow_zero, mul_one] at he
    exact ⟨(hS' l hlS).1, hlS, e, he⟩
  have hL0_split := Finset.prod_filter_mul_prod_filter_not L₀ (fun l => l < 8191) β
  have hL0_tail : ∏ l ∈ L₀.filter (fun l => ¬ l < 8191), β l ≤ 2048 / 2047 := by
    have hleB : ∏ l ∈ L₀.filter (fun l => ¬ l < 8191), β l ≤
        ∏ l ∈ L₀.filter (fun l => ¬ l < 8191), B l :=
      Finset.prod_le_prod
        (fun l hl => by linarith [hβ_ge_one l (hL0_mers l (Finset.mem_filter.mp hl).1).1.two_le])
        (fun l hl => hβ_le_B l (hL0_mers l (Finset.mem_filter.mp hl).1).1.two_le)
    have htb := tail_bound _ (L₀.filter (fun l => ¬ l < 8191)) 8191 rfl (by norm_num)
      (fun l hl => by have := (Finset.mem_filter.mp hl).2; omega)
      (fun l hl l' hl' hlt => by
        obtain ⟨e, he⟩ := (hL0_mers l (Finset.mem_filter.mp hl).1).2.2
        obtain ⟨e', he'⟩ := (hL0_mers l' (Finset.mem_filter.mp hl').1).2.2
        have hee : e < e' := by
          by_contra hcon
          have : 2 ^ e' ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (e + 1) ≤ 2 ^ e' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    exact hleB.trans (htb.trans (by norm_num))
  have hL0_small : ∏ l ∈ L₀.filter (fun l => l < 8191), β l ≤
      (if 3 ∈ S' then (if q = 5 then (8 : ℚ) / 5 else 16 / 9) else 1) *
      (if 7 ∈ S' then (96 : ℚ) / 77 else 1) *
      (if 31 ∈ S' then (256 : ℚ) / 243 else 1) *
      (if 127 ∈ S' then (96 : ℚ) / 95 else 1) := by
    let f : ℕ → ℚ := fun x => if x ∈ S' then β x else 1
    have heq_f : ∏ l ∈ L₀.filter (fun l => l < 8191), β l =
        ∏ l ∈ L₀.filter (fun l => l < 8191), f l :=
      Finset.prod_congr rfl fun l hl => by
        dsimp only [f]
        rw [if_pos (hL0_mers l (Finset.mem_filter.mp hl).1).2.1]
    have hsub : L₀.filter (fun l => l < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro l hl
      obtain ⟨hl0, hlt⟩ := Finset.mem_filter.mp hl
      obtain ⟨hlp, _, e, he⟩ := hL0_mers l hl0
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact mersenne_small hlp he hlt
    have hf1 : ∀ x ∈ ({3, 7, 31, 127} : Finset ℕ), (1 : ℚ) ≤ f x := by
      intro x hx
      dsimp only [f]
      split_ifs
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> exact hβ_ge_one _ (by decide)
      · exact le_rfl
    have hle := Finset.prod_le_prod_of_subset_of_one_le (f := f) hsub
      (fun i hi => by linarith [hf1 i (hsub hi)])
      (fun i hi _ => hf1 i hi)
    have heval : ∏ l ∈ ({3, 7, 31, 127} : Finset ℕ), f l =
        (if 3 ∈ S' then (if q = 5 then (8 : ℚ) / 5 else 16 / 9) else 1) *
        (if 7 ∈ S' then (96 : ℚ) / 77 else 1) *
        (if 31 ∈ S' then (256 : ℚ) / 243 else 1) *
        (if 127 ∈ S' then (96 : ℚ) / 95 else 1) := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      dsimp only [f, β]
      norm_num
    rw [heq_f]
    exact hle.trans (le_of_eq heval)
  have hL0_le : ∏ l ∈ L₀, β l ≤
      (if 3 ∈ S' then (if q = 5 then (8 : ℚ) / 5 else 16 / 9) else 1) *
      (if 7 ∈ S' then (96 : ℚ) / 77 else 1) *
      (if 31 ∈ S' then (256 : ℚ) / 243 else 1) *
      (if 127 ∈ S' then (96 : ℚ) / 95 else 1) *
      (2048 / 2047) := by
    rw [← hL0_split]
    have htail0 : 0 ≤ ∏ l ∈ L₀.filter (fun l => ¬ l < 8191), β l :=
      Finset.prod_nonneg fun l hl => by
        linarith [hβ_ge_one l (hL0_mers l (Finset.mem_filter.mp hl).1).1.two_le]
    have hsm0 : (0 : ℚ) ≤
        (if 3 ∈ S' then (if q = 5 then (8 : ℚ) / 5 else 16 / 9) else 1) *
        (if 7 ∈ S' then (96 : ℚ) / 77 else 1) *
        (if 31 ∈ S' then (256 : ℚ) / 243 else 1) *
        (if 127 ∈ S' then (96 : ℚ) / 95 else 1) := by
      refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_ <;> (split_ifs <;> norm_num)
    exact mul_le_mul hL0_small hL0_tail htail0 hsm0
  have hLq_sum : ∑ l ∈ Lq, (l + 1).factorization q ≤ j - v₀ := by
    have hsub : Lq ⊆ S' := fun l hl => (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1
    have hsum1 : ∑ l ∈ Lq, (l + 1).factorization q ≤ ∑ p ∈ S', (1 + p).factorization q := by
      have hcongr : ∑ l ∈ Lq, (l + 1).factorization q = ∑ l ∈ Lq, (1 + l).factorization q :=
        Finset.sum_congr rfl fun l _ => by rw [add_comm]
      rw [hcongr]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    have hbalq := factorization_q_balance hq hq2 hS' hbal
    omega
  have hLq_le : ∏ l ∈ Lq, β l ≤
      min (((q : ℚ) / ((q : ℚ) - 1)) ^ (j - v₀))
        (∏ t ∈ Finset.Icc 1 (j - v₀), ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2))) := by
    have hleB : ∏ l ∈ Lq, β l ≤ ∏ l ∈ Lq, B l :=
      Finset.prod_le_prod
        (fun l hl => by
          have hlS := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1
          linarith [hβ_ge_one l (hS' l hlS).1.two_le])
        (fun l hl => by
          have hlS := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1
          exact hβ_le_B l (hS' l hlS).1.two_le)
    refine hleB.trans (prod_q_leaves_le hq hq2 (fun l hl => ?_) hLq_sum)
    obtain ⟨hlL, hqd⟩ := Finset.mem_filter.mp hl
    have hlS : l ∈ S' := (Finset.mem_filter.mp hlL).1
    exact ⟨(hS' l hlS).1, (hS' l hlS).2.1, hqd, hleaf_form l hlL⟩
  have hLq0 : 0 ≤ ∏ l ∈ Lq, β l := Finset.prod_nonneg fun l hl => by
    have hlS := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1
    linarith [hβ_ge_one l (hS' l hlS).1.two_le]
  have hM0_nn : (0 : ℚ) ≤
      (if 3 ∈ S' then (if q = 5 then (8 : ℚ) / 5 else 16 / 9) else 1) *
      (if 7 ∈ S' then (96 : ℚ) / 77 else 1) *
      (if 31 ∈ S' then (256 : ℚ) / 243 else 1) *
      (if 127 ∈ S' then (96 : ℚ) / 95 else 1) *
      (2048 / 2047) := by
    refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) (by norm_num) <;>
      (split_ifs <;> norm_num)
  calc
    ∏ p ∈ S', (1 + 1 / (p : ℚ)) ≤ ∏ l ∈ L, β l := hpath
    _ = (∏ l ∈ L₀, β l) * (∏ l ∈ Lq, β l) := by rw [← hsplit, mul_comm]
    _ ≤ _ := mul_le_mul hL0_le hLq_le hLq0 hM0_nn

/- ### Section 5: Weight-gap finiteness and Egyptian-product cardinality equivalence -/

private lemma nat_lt_two_pow : ∀ n : ℕ, n < 2 ^ n := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

private lemma finite_of_weight_lt {q k₀ j : ℕ} {A : Set ℕ} {W : ℚ}
    (hk₀ : 2 ≤ k₀) (hW_lt : W < (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1))
    (hA : ∀ a ∈ A, k₀ ≤ a ∧ ∃ S' : Finset ℕ,
      (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
      (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p ∧
      ∏ p ∈ S', (1 + 1 / (p : ℚ)) ≤ W) :
    A.Finite := by
  set R : ℚ := (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1)
  set N : ℕ := Nat.ceil (W / (R - W)) + 1
  refine (Finset.range N).finite_toSet.subset ?_
  intro a ha
  obtain ⟨hka, S', hS', hbal, hprod_le⟩ := hA a ha
  have hrat : (1 + 1 / (2 : ℚ) ^ a) * ∏ p ∈ S', (1 + 1 / (p : ℚ)) = R :=
    rat_balance_eq hka hk₀ hS' hbal
  have hR_le : R ≤ (1 + 1 / (2 : ℚ) ^ a) * W := by
    rw [← hrat]
    exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
  have h2a_pos : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  have hRW_pos : (0 : ℚ) < R - W := by linarith
  have h2a_le : (2 : ℚ) ^ a ≤ W / (R - W) := by
    have h1 : R - W ≤ W / (2 : ℚ) ^ a := by
      linarith [show (1 + 1 / (2 : ℚ) ^ a) * W = W + W / (2 : ℚ) ^ a by ring]
    have h2 : (R - W) * (2 : ℚ) ^ a ≤ W := (le_div_iff₀ h2a_pos).mp h1
    rw [le_div_iff₀ hRW_pos]
    linarith
  have ha_lt : (a : ℚ) < (2 : ℚ) ^ a := by exact_mod_cast nat_lt_two_pow a
  have hceil : W / (R - W) ≤ (Nat.ceil (W / (R - W)) : ℚ) := Nat.le_ceil _
  have ha_lt_N : (a : ℚ) < (N : ℚ) := by
    dsimp only [N]
    push_cast
    linarith
  have haN : a < N := by exact_mod_cast ha_lt_N
  exact Finset.mem_coe.mpr (Finset.mem_range.mpr haN)

private lemma one_add_inv_pow_le (m n : ℕ) (hm : 1 ≤ m) :
    (1 + 1 / (m : ℚ)) ^ n ≤ 1 + ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm' : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    have hm_pos : (0 : ℚ) < (m : ℚ) := by linarith
    have h1m : (0 : ℚ) ≤ 1 + 1 / (m : ℚ) := by positivity
    have h2n : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    have hcast : ((2 ^ (n + 1) - 1 : ℕ) : ℚ) = 2 * ((2 ^ n - 1 : ℕ) : ℚ) + 1 := by
      have h2n1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow (n + 1) 2 (by decide)
      rw [Nat.cast_sub h2n1, Nat.cast_sub h2n]
      push_cast
      rw [pow_succ]
      ring
    have hc0 : (0 : ℚ) ≤ ((2 ^ n - 1 : ℕ) : ℚ) := by positivity
    have hstep : (1 + ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ)) * (1 + 1 / (m : ℚ)) ≤
        1 + (2 * ((2 ^ n - 1 : ℕ) : ℚ) + 1) / (m : ℚ) := by
      have hsq : ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ) * (1 / (m : ℚ)) ≤
          ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ) := by
        have hdiv1 : 1 / (m : ℚ) ≤ 1 := by
          rw [div_le_one hm_pos]
          exact hm'
        calc
          ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ) * (1 / (m : ℚ))
              ≤ ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ) * 1 :=
                mul_le_mul_of_nonneg_left hdiv1 (div_nonneg hc0 hm_pos.le)
          _ = ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ) := mul_one _
      linarith [
        show (1 + ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ)) * (1 + 1 / (m : ℚ)) =
          1 + ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ) + 1 / (m : ℚ) +
            ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ) * (1 / (m : ℚ)) by ring,
        show 1 + (2 * ((2 ^ n - 1 : ℕ) : ℚ) + 1) / (m : ℚ) =
          1 + ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ) + 1 / (m : ℚ) +
            ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ) by ring]
    rw [pow_succ, hcast]
    exact (mul_le_mul_of_nonneg_right ih h1m).trans hstep

private lemma finite_of_prod_one_add_inv_eq :
    ∀ M : ℕ, ∀ R : ℚ, 1 < R →
      {T : Finset ℕ | T.card ≤ M ∧ (∀ x ∈ T, 0 < x) ∧
        ∏ x ∈ T, (1 + 1 / (x : ℚ)) = R}.Finite := by
  intro M
  induction M with
  | zero =>
    intro R hR
    have hempty : {T : Finset ℕ | T.card ≤ 0 ∧ (∀ x ∈ T, 0 < x) ∧
        ∏ x ∈ T, (1 + 1 / (x : ℚ)) = R} = ∅ := by
      ext T
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hcard, _, hprod⟩
      have hT0 : T = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hT0, Finset.prod_empty] at hprod
      linarith
    rw [hempty]
    exact Set.finite_empty
  | succ M ih =>
    intro R hR
    set B : ℕ := Nat.ceil (((2 ^ (M + 1) - 1 : ℕ) : ℚ) / (R - 1))
    have hfin : (⋃ m ∈ (Finset.Icc 1 B : Set ℕ),
        if 1 < R / (1 + 1 / (m : ℚ)) then
          (insert m) '' {T' : Finset ℕ | T'.card ≤ M ∧ (∀ x ∈ T', 0 < x) ∧
            ∏ x ∈ T', (1 + 1 / (x : ℚ)) = R / (1 + 1 / (m : ℚ))}
        else {({m} : Finset ℕ)}).Finite := by
      refine (Finset.Icc 1 B).finite_toSet.biUnion fun m _ => ?_
      split_ifs with h
      · exact (ih (R / (1 + 1 / (m : ℚ))) h).image (insert m)
      · exact Set.finite_singleton _
    refine hfin.subset ?_
    rintro T ⟨hcard, hpos, hprod⟩
    have hTne : T.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.prod_empty] at hprod
      linarith
    set m := T.min' hTne
    have hmT : m ∈ T := Finset.min'_mem T hTne
    have hm1 : 1 ≤ m := hpos m hmT
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm1
    have hR_le : R ≤ 1 + ((2 ^ (M + 1) - 1 : ℕ) : ℚ) / (m : ℚ) := by
      calc
        R = ∏ x ∈ T, (1 + 1 / (x : ℚ)) := hprod.symm
        _ ≤ ∏ _x ∈ T, (1 + 1 / (m : ℚ)) := by
            refine Finset.prod_le_prod (fun _ _ => by positivity) fun x hx => ?_
            have hmx : (m : ℚ) ≤ (x : ℚ) := by exact_mod_cast Finset.min'_le T x hx
            linarith [one_div_le_one_div_of_le hm_pos hmx]
        _ = (1 + 1 / (m : ℚ)) ^ T.card := Finset.prod_const _
        _ ≤ (1 + 1 / (m : ℚ)) ^ (M + 1) := by
            have h0 : (0 : ℚ) ≤ 1 / (m : ℚ) := by positivity
            exact pow_le_pow_right₀ (by linarith) hcard
        _ ≤ 1 + ((2 ^ (M + 1) - 1 : ℕ) : ℚ) / (m : ℚ) := one_add_inv_pow_le m (M + 1) hm1
    have hmB : m ≤ B := by
      have hR1 : (0 : ℚ) < R - 1 := by linarith
      have h1 : (R - 1) * (m : ℚ) ≤ ((2 ^ (M + 1) - 1 : ℕ) : ℚ) :=
        (le_div_iff₀ hm_pos).mp (by linarith)
      have h2 : (m : ℚ) ≤ ((2 ^ (M + 1) - 1 : ℕ) : ℚ) / (R - 1) := by
        rw [le_div_iff₀ hR1]
        linarith
      have h3 : (m : ℚ) ≤ (B : ℚ) := h2.trans (Nat.le_ceil _)
      exact_mod_cast h3
    refine Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hm1, hmB⟩)) ?_
    set T' := T.erase m
    have hT'_card : T'.card ≤ M := by
      have h : T'.card = T.card - 1 := Finset.card_erase_of_mem hmT
      omega
    have hT'_pos : ∀ x ∈ T', 0 < x := fun x hx => hpos x (Finset.mem_of_mem_erase hx)
    have h1m_pos : (0 : ℚ) < 1 + 1 / (m : ℚ) := by positivity
    have hT'_prod : ∏ x ∈ T', (1 + 1 / (x : ℚ)) = R / (1 + 1 / (m : ℚ)) := by
      have hmul := Finset.mul_prod_erase T (fun x : ℕ => 1 + 1 / (x : ℚ)) hmT
      rw [hprod] at hmul
      rw [eq_div_iff h1m_pos.ne']
      linarith
    split_ifs with hRm
    · exact ⟨T', ⟨hT'_card, hT'_pos, hT'_prod⟩, Finset.insert_erase hmT⟩
    · have hT'_empty : T' = ∅ := by
        by_contra hne
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hx_pos : (0 : ℚ) < (x : ℚ) := by exact_mod_cast hT'_pos x hx
        have hx_gt1 : (1 : ℚ) < 1 + 1 / (x : ℚ) := by
          have : (0 : ℚ) < 1 / (x : ℚ) := by positivity
          linarith
        have hrest_ge1 : (1 : ℚ) ≤ ∏ y ∈ T'.erase x, (1 + 1 / (y : ℚ)) :=
          Finset.one_le_prod fun y _ => by
            have : (0 : ℚ) ≤ 1 / (y : ℚ) := by positivity
            linarith
        have hprod_gt1 : (1 : ℚ) < ∏ y ∈ T', (1 + 1 / (y : ℚ)) := by
          rw [← Finset.mul_prod_erase T' (fun y : ℕ => 1 + 1 / (y : ℚ)) hx]
          nlinarith
        rw [hT'_prod] at hprod_gt1
        exact hRm hprod_gt1
      have hTeq : T = {m} := by
        have h := Finset.insert_erase hmT
        have h0 : T.erase m = ∅ := hT'_empty
        rw [h0] at h
        simpa using h.symm
      exact Set.mem_singleton_iff.mpr hTeq

private lemma finite_of_uniform_card_bound {q k₀ j M : ℕ} {A : Set ℕ}
    (hk₀ : 2 ≤ k₀) (hlt : 2 ^ (k₀ - 1) < q ^ j)
    (hA : ∀ a ∈ A, k₀ ≤ a ∧ ∃ S' : Finset ℕ, S'.card ≤ M ∧
      (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
      (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p) :
    A.Finite := by
  set R : ℚ := (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1)
  have hR : 1 < R := by
    have h2k : (0 : ℚ) < (2 : ℚ) ^ (k₀ - 1) := by positivity
    rw [one_lt_div h2k]
    exact_mod_cast hlt
  have hF := finite_of_prod_one_add_inv_eq (M + 1) R hR
  have hU : (⋃ T ∈ {T : Finset ℕ | T.card ≤ M + 1 ∧ (∀ x ∈ T, 0 < x) ∧
      ∏ x ∈ T, (1 + 1 / (x : ℚ)) = R}, (T : Set ℕ)).Finite :=
    hF.biUnion fun T _ => T.finite_toSet
  have hinj : Function.Injective (fun a : ℕ => 2 ^ a) := by
    intro x y hxy
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd hxy (ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) h))
    · exact absurd hxy (ne_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) h))
  refine (hU.preimage hinj.injOn).subset ?_
  intro a ha
  obtain ⟨hka, S', hScard, hS', hbal⟩ := hA a ha
  have h2a_notin : 2 ^ a ∉ S' := by
    intro hmem
    have hodd : Odd (2 ^ a) := (hS' (2 ^ a) hmem).1.odd_of_ne_two (hS' (2 ^ a) hmem).2.1
    have hev : Even (2 ^ a) := even_two.pow_of_ne_zero (by omega)
    obtain ⟨u, hu⟩ := hodd
    obtain ⟨v, hv⟩ := hev
    omega
  refine Set.mem_preimage.mpr (Set.mem_biUnion (x := insert (2 ^ a) S') ?_ ?_)
  · refine ⟨?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem h2a_notin]
      omega
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · positivity
      · exact (hS' x hxS).1.pos
    · rw [Finset.prod_insert h2a_notin]
      push_cast
      exact rat_balance_eq hka hk₀ hS' hbal
  · exact Finset.mem_coe.mpr (Finset.mem_insert_self (2 ^ a) S')

end Helpers

/- ### Section 6: Main reduction theorem -/

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R2.H1 := by
  classical
  intro h1 h2 q k₀ j hq hq4 hk₀ hj hlt
  have hq2 : q ≠ 2 := by omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  set A := {a : ℕ | k₀ ≤ a ∧ Even a ∧ q ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization q ≤ j ∧
    Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
    (∀ r : ℕ, r.Prime → r ∣ ordCompl[q] (2 ^ a + 1) → r % 4 = 1) ∧
    ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
      (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
      ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
      (∏ p ∈ S', (1 + p)).factorization 2 = a + 1 - k₀ ∧
      (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p}
  -- Step 1: Order-mod-4 divisibility eliminates every q with ¬ 4 ∣ orderOf (2 : ZMod q).
  by_cases h4o : 4 ∣ orderOf (2 : ZMod q)
  · set d := orderOf (2 : ZMod q) / 2
    set v₀ := (2 ^ d + 1).factorization q
    set D₀ := ordCompl[q] (2 ^ d + 1)
    set R : ℚ := (q ^ j : ℚ) / 2 ^ (k₀ - 1)
    set M₀ : ℚ :=
      (if (4 : ℚ) / 3 < R then (if q = 5 then (8 : ℚ) / 5 else 16 / 9) else 1) *
      (if (8 : ℚ) / 7 < R then (96 : ℚ) / 77 else 1) *
      (if (32 : ℚ) / 31 < R then (256 : ℚ) / 243 else 1) *
      (if (128 : ℚ) / 127 < R then (96 : ℚ) / 95 else 1) *
      (2048 / 2047)
    set Wq : ℚ :=
      min (((q : ℚ) / ((q : ℚ) - 1)) ^ (j - v₀))
        (∏ t ∈ Finset.Icc 1 (j - v₀), ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2)))
    have hWq_nn : 0 ≤ Wq := by
      refine le_min ?_ ?_
      · have hq3' : (3 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq3
        exact pow_nonneg (div_nonneg (by linarith) (by linarith)) _
      · refine Finset.prod_nonneg fun t ht => ?_
        have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
        have hqt3 : 3 ≤ q ^ t := calc
          3 ≤ q := hq3
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ t := Nat.pow_le_pow_right (by omega) ht1
        have hqt' : (3 : ℚ) ≤ (q : ℚ) ^ t := by exact_mod_cast hqt3
        exact div_nonneg (by linarith) (by linarith)
    have ho_even : Even (orderOf (2 : ZMod q)) := by
      obtain ⟨t, ht⟩ := h4o
      exact ⟨2 * t, by omega⟩
    have ho2 : 2 ≤ orderOf (2 : ZMod q) := two_le_orderOf_two hq hq2
    have hd1 : 1 ≤ d := by
      obtain ⟨t, ht⟩ := h4o
      have : 0 < t := by omega
      omega
    have hqd : q ∣ 2 ^ d + 1 := dvd_two_pow_half_orderOf_add_one hq hq2 ho_even
    -- Helper: every a ∈ A has a = d * m with Odd m and LTE factorization.
    have hparam : ∀ a ∈ A, ∃ m : ℕ, Odd m ∧ a = d * m ∧
        (2 ^ (d * m) + 1).factorization q = v₀ + m.factorization q := by
      intro a ha
      obtain ⟨_, _, hqa, _⟩ := ha
      obtain ⟨m, hm, rfl⟩ := exists_odd_mul_of_dvd_two_pow_add_one hq hq2 ho_even hqa
      exact ⟨m, hm, rfl, lte_two_pow_mul hq hq2 hqd hm⟩
    -- Step 2: Eliminate j < v₀.
    by_cases hv₀_le : v₀ ≤ j
    · -- Step 3: Eliminate ¬ Squarefree D₀.
      by_cases hsqD0 : Squarefree D₀
      · -- Step 4: Eliminate R ≤ ∏ r ∈ D₀.primeFactors, (1 + 1 / r).
        by_cases hD0_lt : (∏ r ∈ D₀.primeFactors, (1 + 1 / (r : ℚ))) < R
        · -- Helper: threshold-filtered Graham weight ceiling on every a ∈ A.
          have hW_bound : ∀ a ∈ A, ∀ S' : Finset ℕ,
              (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
              (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p →
              ∏ p ∈ S', (1 + 1 / (p : ℚ)) ≤ M₀ * Wq := by
            intro a ha S' hS' hbal
            obtain ⟨m, _, rfl, hlte⟩ := hparam a ha
            have hv₀_a : v₀ ≤ (2 ^ (d * m) + 1).factorization q := by omega
            have hgb := graham_beta_ceiling hq hq2 hv₀_a hS' hbal
            have h3 : (if 3 ∈ S' then (if q = 5 then (8 : ℚ) / 5 else 16 / 9) else 1) ≤
                (if (4 : ℚ) / 3 < R then (if q = 5 then (8 : ℚ) / 5 else 16 / 9) else 1) := by
              by_cases h3S : 3 ∈ S'
              · have hlt3 := one_add_inv_lt_R ha.1 hk₀ hS' hbal h3S
                have h4R : (4 : ℚ) / 3 < R := by
                  have : (1 : ℚ) + 1 / ((3 : ℕ) : ℚ) = 4 / 3 := by norm_num
                  linarith
                rw [if_pos h3S, if_pos h4R]
              · rw [if_neg h3S]
                split_ifs <;> norm_num
            have h7 : (if 7 ∈ S' then (96 : ℚ) / 77 else 1) ≤
                (if (8 : ℚ) / 7 < R then (96 : ℚ) / 77 else 1) := by
              by_cases h7S : 7 ∈ S'
              · have hlt7 := one_add_inv_lt_R ha.1 hk₀ hS' hbal h7S
                have h8R : (8 : ℚ) / 7 < R := by
                  have : (1 : ℚ) + 1 / ((7 : ℕ) : ℚ) = 8 / 7 := by norm_num
                  linarith
                rw [if_pos h7S, if_pos h8R]
              · rw [if_neg h7S]
                split_ifs <;> norm_num
            have h31 : (if 31 ∈ S' then (256 : ℚ) / 243 else 1) ≤
                (if (32 : ℚ) / 31 < R then (256 : ℚ) / 243 else 1) := by
              by_cases h31S : 31 ∈ S'
              · have hlt31 := one_add_inv_lt_R ha.1 hk₀ hS' hbal h31S
                have h32R : (32 : ℚ) / 31 < R := by
                  have : (1 : ℚ) + 1 / ((31 : ℕ) : ℚ) = 32 / 31 := by norm_num
                  linarith
                rw [if_pos h31S, if_pos h32R]
              · rw [if_neg h31S]
                split_ifs <;> norm_num
            have h127 : (if 127 ∈ S' then (96 : ℚ) / 95 else 1) ≤
                (if (128 : ℚ) / 127 < R then (96 : ℚ) / 95 else 1) := by
              by_cases h127S : 127 ∈ S'
              · have hlt127 := one_add_inv_lt_R ha.1 hk₀ hS' hbal h127S
                have h128R : (128 : ℚ) / 127 < R := by
                  have : (1 : ℚ) + 1 / ((127 : ℕ) : ℚ) = 128 / 127 := by norm_num
                  linarith
                rw [if_pos h127S, if_pos h128R]
              · rw [if_neg h127S]
                split_ifs <;> norm_num
            have hMle :
                ((if 3 ∈ S' then (if q = 5 then (8 : ℚ) / 5 else 16 / 9) else 1) *
                 (if 7 ∈ S' then (96 : ℚ) / 77 else 1) *
                 (if 31 ∈ S' then (256 : ℚ) / 243 else 1) *
                 (if 127 ∈ S' then (96 : ℚ) / 95 else 1) *
                 (2048 / 2047)) ≤ M₀ := by
              dsimp only [M₀]
              gcongr
            exact hgb.trans (mul_le_mul_of_nonneg_right hMle hWq_nn)
          -- Step 5: Eliminate M₀ * Wq < R unconditionally.
          by_cases hR_le : R ≤ M₀ * Wq
          · -- Helper: forced-3 and forced-7 finiteness sieves on A.
            have hfin_no3 : (536870912 : ℚ) / 404292735 * Wq < R →
                {a ∈ A | ∃ S' : Finset ℕ, 3 ∉ S' ∧
                  (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
                  (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) =
                    2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p}.Finite := by
              intro hlt3
              refine finite_of_weight_lt hk₀ hlt3 ?_
              rintro a ⟨ha, S', h3n, hS', hbal⟩
              refine ⟨ha.1, S', hS', hbal, ?_⟩
              obtain ⟨m, _, rfl, hlte⟩ := hparam a ha
              have hv₀_a : v₀ ≤ (2 ^ (d * m) + 1).factorization q := by omega
              have hgb := graham_beta_ceiling hq hq2 hv₀_a hS' hbal
              have hcoef :
                  ((if 3 ∈ S' then (if q = 5 then (8 : ℚ) / 5 else 16 / 9) else 1) *
                   (if 7 ∈ S' then (96 : ℚ) / 77 else 1) *
                   (if 31 ∈ S' then (256 : ℚ) / 243 else 1) *
                   (if 127 ∈ S' then (96 : ℚ) / 95 else 1) *
                   (2048 / 2047)) ≤ 536870912 / 404292735 := by
                rw [if_neg h3n, one_mul]
                have h7le : (if 7 ∈ S' then (96 : ℚ) / 77 else 1) ≤ 96 / 77 := by
                  split_ifs <;> norm_num
                have h31le : (if 31 ∈ S' then (256 : ℚ) / 243 else 1) ≤ 256 / 243 := by
                  split_ifs <;> norm_num
                have h127le : (if 127 ∈ S' then (96 : ℚ) / 95 else 1) ≤ 96 / 95 := by
                  split_ifs <;> norm_num
                calc
                  (if 7 ∈ S' then (96 : ℚ) / 77 else 1) *
                      (if 31 ∈ S' then (256 : ℚ) / 243 else 1) *
                      (if 127 ∈ S' then (96 : ℚ) / 95 else 1) * (2048 / 2047)
                      ≤ (96 / 77) * (256 / 243) * (96 / 95) * (2048 / 2047) := by
                        gcongr
                  _ = 536870912 / 404292735 := by norm_num
              exact hgb.trans (mul_le_mul_of_nonneg_right hcoef hWq_nn)
            have hfin_no37 : (16777216 : ℚ) / 15751665 * Wq < R →
                {a ∈ A | ∃ S' : Finset ℕ, 3 ∉ S' ∧ 7 ∉ S' ∧
                  (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
                  (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) =
                    2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p}.Finite := by
              intro hlt37
              refine finite_of_weight_lt hk₀ hlt37 ?_
              rintro a ⟨ha, S', h3n, h7n, hS', hbal⟩
              refine ⟨ha.1, S', hS', hbal, ?_⟩
              obtain ⟨m, _, rfl, hlte⟩ := hparam a ha
              have hv₀_a : v₀ ≤ (2 ^ (d * m) + 1).factorization q := by omega
              have hgb := graham_beta_ceiling hq hq2 hv₀_a hS' hbal
              have hcoef :
                  ((if 3 ∈ S' then (if q = 5 then (8 : ℚ) / 5 else 16 / 9) else 1) *
                   (if 7 ∈ S' then (96 : ℚ) / 77 else 1) *
                   (if 31 ∈ S' then (256 : ℚ) / 243 else 1) *
                   (if 127 ∈ S' then (96 : ℚ) / 95 else 1) *
                   (2048 / 2047)) ≤ 16777216 / 15751665 := by
                rw [if_neg h3n, if_neg h7n, one_mul, one_mul]
                have h31le : (if 31 ∈ S' then (256 : ℚ) / 243 else 1) ≤ 256 / 243 := by
                  split_ifs <;> norm_num
                have h127le : (if 127 ∈ S' then (96 : ℚ) / 95 else 1) ≤ 96 / 95 := by
                  split_ifs <;> norm_num
                calc
                  (if 31 ∈ S' then (256 : ℚ) / 243 else 1) *
                      (if 127 ∈ S' then (96 : ℚ) / 95 else 1) * (2048 / 2047)
                      ≤ (256 / 243) * (96 / 95) * (2048 / 2047) := by
                        gcongr
                  _ = 16777216 / 15751665 := by norm_num
              exact hgb.trans (mul_le_mul_of_nonneg_right hcoef hWq_nn)
            -- Step 6: Split into boundary v₀ = j (H1) vs positive q-budget v₀ < j (H2).
            by_cases hv₀_eq : v₀ = j
            · have hWq1 : Wq = 1 := by
                dsimp only [Wq]
                have hjv : j - v₀ = 0 := by omega
                rw [hjv, pow_zero]
                have hemp : Finset.Icc 1 0 = ∅ := by decide
                rw [hemp, Finset.prod_empty, min_self]
              have hRM0 : R ≤ M₀ := by
                rw [hWq1, mul_one] at hR_le
                exact hR_le
              obtain ⟨M, hM⟩ := h1 q k₀ j hq hq4 hk₀ hj hlt h4o hv₀_eq hsqD0 hD0_lt hRM0
              -- Split off the finite exception sets where 3 ∉ S' (for R > 4/3) or 7 ∉ S' (for 8/7 < R ≤ 4/3).
              set B3 := if (4 : ℚ) / 3 < R then
                {a ∈ A | ∃ S' : Finset ℕ, 3 ∉ S' ∧
                  (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
                  (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p}
                else ∅
              set B7 := if (8 : ℚ) / 7 < R ∧ R ≤ 4 / 3 then
                {a ∈ A | ∃ S' : Finset ℕ, 3 ∉ S' ∧ 7 ∉ S' ∧
                  (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
                  (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p}
                else ∅
              have hB3_fin : B3.Finite := by
                dsimp only [B3]
                split_ifs with h4R
                · refine hfin_no3 ?_
                  rw [hWq1, mul_one]
                  linarith [show (536870912 : ℚ) / 404292735 < 4 / 3 by norm_num]
                · exact Set.finite_empty
              have hB7_fin : B7.Finite := by
                dsimp only [B7]
                split_ifs with h8R
                · refine hfin_no37 ?_
                  rw [hWq1, mul_one]
                  linarith [show (16777216 : ℚ) / 15751665 < 8 / 7 by norm_num]
                · exact Set.finite_empty
              have hrest_fin : (A \ (B3 ∪ B7)).Finite := by
                refine finite_of_uniform_card_bound hk₀ hlt (M := M) ?_
                rintro a ⟨ha, hnotB⟩
                have hnotB3 : a ∉ B3 := fun h => hnotB (Or.inl h)
                have hnotB7 : a ∉ B7 := fun h => hnotB (Or.inr h)
                obtain ⟨m, hm, rfl, hlte⟩ := hparam a ha
                have ha' := ha
                obtain ⟨hka, _, _, hfq, hsqa, hmod4, S', hc1, hc2, hS', hdvdS, hf2, hbal⟩ := ha'
                have hmfq0 : m.factorization q = 0 := by omega
                have hnqm : ¬ q ∣ m := fun hqdiv => by
                  have := (hq.dvd_iff_one_le_factorization hm.pos.ne').mp hqdiv
                  omega
                have hqbal := factorization_q_balance hq hq2 hS' hbal
                have hsum0 : ∑ p ∈ S', (1 + p).factorization q = 0 := by omega
                have hnq1p : ∀ p ∈ S', ¬ q ∣ 1 + p := by
                  intro p hp hqd1
                  have hge1 : 1 ≤ (1 + p).factorization q :=
                    (hq.dvd_iff_one_le_factorization (by omega)).mp hqd1
                  have hle0 : (1 + p).factorization q ≤ 0 := by
                    rw [← hsum0]
                    exact Finset.single_le_sum (f := fun x => (1 + x).factorization q)
                      (fun _ _ => Nat.zero_le _) hp
                  omega
                have hS'_ext : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧
                    1 + 1 / (p : ℚ) < R ∧ ¬ q ∣ 1 + p := fun p hp =>
                  ⟨(hS' p hp).1, (hS' p hp).2.1, (hS' p hp).2.2,
                    one_add_inv_lt_R hka hk₀ hS' hbal hp, hnq1p p hp⟩
                have hD0_lock : ∀ r ∈ D₀.primeFactors, r ∈ S' ∧ ∀ p ∈ S', ¬ r ∣ 1 + p :=
                  fun r hr => mem_S'_and_no_parent_of_D0 hq hd1 hm hS' hbal hr
                have hforce3 : (4 : ℚ) / 3 < R → 3 ∈ S' ∧ ∃ p ∈ S', 3 ∣ 1 + p := by
                  intro h4R
                  have h3S : 3 ∈ S' := by
                    by_contra h3n
                    apply hnotB3
                    dsimp only [B3]
                    rw [if_pos h4R]
                    exact ⟨ha, S', h3n, hS', hbal⟩
                  exact ⟨h3S, exists_parent_of_mod_four_eq_three hq hq4 hmod4 hbal
                    Nat.prime_three (by decide) h3S⟩
                have hforce7 : (8 : ℚ) / 7 < R → R ≤ 4 / 3 →
                    3 ∉ S' ∧ 7 ∈ S' ∧ ∃ p ∈ S', 7 ∣ 1 + p := by
                  intro h8R hR4
                  have h3n : 3 ∉ S' := by
                    intro h3S
                    have hlt3 := one_add_inv_lt_R hka hk₀ hS' hbal h3S
                    have : (1 : ℚ) + 1 / ((3 : ℕ) : ℚ) = 4 / 3 := by norm_num
                    linarith
                  have h7S : 7 ∈ S' := by
                    by_contra h7n
                    apply hnotB7
                    dsimp only [B7]
                    rw [if_pos ⟨h8R, hR4⟩]
                    exact ⟨ha, S', h3n, h7n, hS', hbal⟩
                  exact ⟨h3n, h7S, exists_parent_of_mod_four_eq_three hq hq4 hmod4 hbal
                    (by decide) (by decide) h7S⟩
                have hScard : S'.card ≤ M :=
                  hM m hm hnqm hka hsqa hmod4 S' hc1 hc2 hS'_ext hD0_lock hforce3 hforce7
                    hdvdS hf2 hbal
                exact ⟨hka, S', hScard, hS', hbal⟩
              have hcov : A ⊆ (B3 ∪ B7) ∪ (A \ (B3 ∪ B7)) := fun a ha => by
                by_cases h : a ∈ B3 ∪ B7
                · exact Or.inl h
                · exact Or.inr ⟨ha, h⟩
              exact ((hB3_fin.union hB7_fin).union hrest_fin).subset hcov
            · -- Positive q-budget case: v₀ < j (H2).
              have hv₀_lt : v₀ < j := by omega
              obtain ⟨M, hM⟩ := h2 q k₀ j hq hq4 hk₀ hj hlt h4o hv₀_lt hsqD0 hD0_lt hR_le
              set B3 := if (536870912 : ℚ) / 404292735 * Wq < R then
                {a ∈ A | ∃ S' : Finset ℕ, 3 ∉ S' ∧
                  (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
                  (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p}
                else ∅
              set B7 := if R ≤ 4 / 3 ∧ (16777216 : ℚ) / 15751665 * Wq < R then
                {a ∈ A | ∃ S' : Finset ℕ, 3 ∉ S' ∧ 7 ∉ S' ∧
                  (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
                  (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p}
                else ∅
              have hB3_fin : B3.Finite := by
                dsimp only [B3]
                split_ifs with h3R
                · exact hfin_no3 h3R
                · exact Set.finite_empty
              have hB7_fin : B7.Finite := by
                dsimp only [B7]
                split_ifs with h7R
                · exact hfin_no37 h7R.2
                · exact Set.finite_empty
              have hrest_fin : (A \ (B3 ∪ B7)).Finite := by
                refine finite_of_uniform_card_bound hk₀ hlt (M := M) ?_
                rintro a ⟨ha, hnotB⟩
                have hnotB3 : a ∉ B3 := fun h => hnotB (Or.inl h)
                have hnotB7 : a ∉ B7 := fun h => hnotB (Or.inr h)
                obtain ⟨m, hm, rfl, hlte⟩ := hparam a ha
                have ha' := ha
                obtain ⟨hka, _, _, hfq, hsqa, hmod4, S', hc1, hc2, hS', hdvdS, hf2, hbal⟩ := ha'
                have hqbal := factorization_q_balance hq hq2 hS' hbal
                have hbudg : m.factorization q + ∑ p ∈ S', (1 + p).factorization q = j - v₀ := by
                  omega
                have hmfq : m.factorization q ≤ j - v₀ := by omega
                have hS'_ext : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ 1 + 1 / (p : ℚ) < R :=
                  fun p hp => ⟨(hS' p hp).1, (hS' p hp).2.1, (hS' p hp).2.2,
                    one_add_inv_lt_R hka hk₀ hS' hbal hp⟩
                have hD0_lock : ∀ r ∈ D₀.primeFactors, r ∈ S' ∧ ∀ p ∈ S', ¬ r ∣ 1 + p :=
                  fun r hr => mem_S'_and_no_parent_of_D0 hq hd1 hm hS' hbal hr
                have hforce3 : (536870912 : ℚ) / 404292735 * Wq < R →
                    3 ∈ S' ∧ ∃ p ∈ S', 3 ∣ 1 + p := by
                  intro h3R
                  have h3S : 3 ∈ S' := by
                    by_contra h3n
                    apply hnotB3
                    dsimp only [B3]
                    rw [if_pos h3R]
                    exact ⟨ha, S', h3n, hS', hbal⟩
                  exact ⟨h3S, exists_parent_of_mod_four_eq_three hq hq4 hmod4 hbal
                    Nat.prime_three (by decide) h3S⟩
                have hforce7 : R ≤ 4 / 3 → (16777216 : ℚ) / 15751665 * Wq < R →
                    3 ∉ S' ∧ 7 ∈ S' ∧ ∃ p ∈ S', 7 ∣ 1 + p := by
                  intro hR4 h7R
                  have h3n : 3 ∉ S' := by
                    intro h3S
                    have hlt3 := one_add_inv_lt_R hka hk₀ hS' hbal h3S
                    have : (1 : ℚ) + 1 / ((3 : ℕ) : ℚ) = 4 / 3 := by norm_num
                    linarith
                  have h7S : 7 ∈ S' := by
                    by_contra h7n
                    apply hnotB7
                    dsimp only [B7]
                    rw [if_pos ⟨hR4, h7R⟩]
                    exact ⟨ha, S', h3n, h7n, hS', hbal⟩
                  exact ⟨h3n, h7S, exists_parent_of_mod_four_eq_three hq hq4 hmod4 hbal
                    (by decide) (by decide) h7S⟩
                have hScard : S'.card ≤ M :=
                  hM m hm hka hmfq hsqa hmod4 S' hc1 hc2 hS'_ext hD0_lock hbudg
                    hforce3 hforce7 hdvdS hf2 hbal
                exact ⟨hka, S', hScard, hS', hbal⟩
              have hcov : A ⊆ (B3 ∪ B7) ∪ (A \ (B3 ∪ B7)) := fun a ha => by
                by_cases h : a ∈ B3 ∪ B7
                · exact Or.inl h
                · exact Or.inr ⟨ha, h⟩
              exact ((hB3_fin.union hB7_fin).union hrest_fin).subset hcov
          · -- Weight ceiling strictly below R: unconditionally finite!
            push Not at hR_le
            refine finite_of_weight_lt hk₀ hR_le ?_
            intro a ha
            have ha' := ha
            obtain ⟨hka, _, _, _, _, _, S', _, _, hS', _, _, hbal⟩ := ha'
            exact ⟨hka, S', hS', hbal, hW_bound a ha S' hS' hbal⟩
        · -- R ≤ ∏ r ∈ D₀.primeFactors, (1 + 1 / r): A is empty!
          refine Set.finite_empty.subset ?_
          intro a ha
          obtain ⟨m, hm, rfl, _⟩ := hparam a ha
          obtain ⟨hka, _, _, _, _, _, S', _, _, hS', _, _, hbal⟩ := ha
          have hsub : D₀.primeFactors ⊆ S' := fun r hr =>
            (mem_S'_and_no_parent_of_D0 hq hd1 hm hS' hbal hr).1
          have hle_prod : ∏ r ∈ D₀.primeFactors, (1 + 1 / (r : ℚ)) ≤
              ∏ p ∈ S', (1 + 1 / (p : ℚ)) :=
            Finset.prod_le_prod_of_subset_of_one_le hsub
              (fun _ _ => by positivity)
              (fun x _ _ => by
                have h0 : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
                linarith)
          have hlt_R := prod_lt_R hka hk₀ hS' hbal
          exact hD0_lt (lt_of_le_of_lt hle_prod hlt_R)
      · -- ¬ Squarefree D₀: A is empty!
        refine Set.finite_empty.subset ?_
        intro a ha
        obtain ⟨m, hm, rfl, _⟩ := hparam a ha
        exact hsqD0 (ha.2.2.2.2.1.squarefree_of_dvd (ordCompl_dvd_of_odd_mul hq hm))
    · -- j < v₀: A is empty!
      refine Set.finite_empty.subset ?_
      intro a ha
      obtain ⟨m, _, rfl, hlte⟩ := hparam a ha
      have hfq := ha.2.2.2.1
      omega
  · -- ¬ 4 ∣ orderOf (2 : ZMod q): A is empty!
    refine Set.finite_empty.subset ?_
    rintro a ⟨_, hev, hqa, _⟩
    exact h4o (four_dvd_orderOf_of_even_dvd hq hq2 hev hqa)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R2_H1_R1
