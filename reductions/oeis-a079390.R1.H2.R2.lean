import OMAReductions.R_oeis_a079390_R1

/-!
# A079390, odd records

The finite interval ends at (⌊∛(P(P+2))⌋ + 2)² - 2, with P = 40883037 · 2^23456 - 1.
The other two steps isolate an arithmetic question about the primes near a
single composite endpoint. Only the finite step and the structural step refer
to records. The final comparison concerns products of least prime factors.
-/

namespace OMA.R_oeis_a079390_R1_H2_R2

open OMA.S_oeis_a079390

/-- Squaring the score gives a bound that accounts for the smaller endpoint. -/
theorem oddNonTwinEndpointBound {n : ℕ} (hn : 2 < n) (hodd : n % 2 = 1)
    (hnontwin : ¬ (n.Prime ∧ (n + 2).Prime)) : a n ^ 2 ≤ 4 * (n * (n + 2) ^ 2) := by
  have hmid : (n + 1).minFac = 2 := (Nat.minFac_eq_two_iff _).2 (by omega)
  have hscore : a n ^ 2 = 4 * (n.minFac ^ 2 * (n + 2).minFac ^ 2) := by
    rw [a, hmid]
    ring
  rw [hscore]
  apply Nat.mul_le_mul_left
  by_cases hp : n.Prime
  · have hl := Nat.pow_le_pow_left (Nat.minFac_le (show 0 < n by omega)) 2
    have hr := Nat.minFac_sq_le_self (by omega : 0 < n + 2) (fun hq => hnontwin ⟨hp, hq⟩)
    calc
      _ ≤ n ^ 2 * (n + 2) := Nat.mul_le_mul hl hr
      _ = (n * (n + 2)) * n := by ring
      _ ≤ (n * (n + 2)) * (n + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = n * (n + 2) ^ 2 := by ring
  · exact Nat.mul_le_mul (Nat.minFac_sq_le_self (by omega) hp)
      (Nat.pow_le_pow_left (Nat.minFac_le (by omega)) 2)

theorem twinScore {p : ℕ} (hp : 2 < p) (hl : p.Prime) (hr : (p + 2).Prime) :
    a p = 2 * p * (p + 2) := by
  have hodd := hl.eq_two_or_odd
  have hmid : (p + 1).minFac = 2 := (Nat.minFac_eq_two_iff _).2 (by omega)
  rw [a, hl.minFac_eq, hmid, hr.minFac_eq, Nat.mul_comm p 2]

theorem oddScore {n : ℕ} (ho : n % 2 = 1) :
    a n = 2 * (n.minFac * (n + 2).minFac) := by
  rw [a, (Nat.minFac_eq_two_iff (n + 1)).2 (by omega)]
  ring

/-- The strict record inequality forces every earlier twin start below a power bound. -/
theorem earlierTwinBoundOfRecord {n p : ℕ} (hn : 2 < n) (ho : n % 2 = 1)
    (hnt : ¬ (n.Prime ∧ (n + 2).Prime)) (hp : 2 < p) (hpn : p < n)
    (hl : p.Prime) (hr : (p + 2).Prime) (hrec : ∀ m, 1 ≤ m → m < n → a m < a n) :
    (p * (p + 2)) ^ 2 < n * (n + 2) ^ 2 := by
  have hlt := Nat.pow_lt_pow_left (hrec p (by omega) hpn) (by decide : 2 ≠ 0)
  have hpScore : a p ^ 2 = 4 * (p * (p + 2)) ^ 2 := by rw [twinScore hp hl hr]; ring
  rw [hpScore] at hlt
  have hbound := oddNonTwinEndpointBound hn ho hnt
  omega

/-- Odd records through the explicit bound are twin starts. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n →
    n ≤ (Nat.nthRoot 3 ((40883037 * 2 ^ 23456 - 1) * (40883037 * 2 ^ 23456 + 1)) + 2) ^ 2 - 2 →
    n % 2 = 1 → (∀ m, 1 ≤ m → m < n → a m < a n) → n.Prime ∧ (n + 2).Prime

/-- A large exceptional record would have one prime endpoint, a fixed residue
and a restriction on all earlier twin starts. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ^ 21 < n → n % 2 = 1 → (∀ m, 1 ≤ m → m < n → a m < a n) →
    ¬ (n.Prime ∧ (n + 2).Prime) →
    n % 6 = 5 ∧ ((n.Prime ∧ ¬ (n + 2).Prime) ∨ (¬ n.Prime ∧ (n + 2).Prime)) ∧
      ∀ p : ℕ, 2 < p → p < n → p.Prime → (p + 2).Prime →
        (p * (p + 2)) ^ 2 < n * (n + 2) ^ 2

/-- Remaining comparison in the gaps between twin starts. A single earlier
twin whose product dominates the endpoint factors suffices. -/
def H3 : Prop :=
  ∀ n : ℕ,
    (Nat.nthRoot 3 ((40883037 * 2 ^ 23456 - 1) * (40883037 * 2 ^ 23456 + 1)) + 2) ^ 2 - 2 < n →
    n % 6 = 5 → ((n.Prime ∧ ¬ (n + 2).Prime) ∨ (¬ n.Prime ∧ (n + 2).Prime)) →
    (∀ p : ℕ, 2 < p → p < n → p.Prime → (p + 2).Prime →
      (p * (p + 2)) ^ 2 < n * (n + 2) ^ 2) →
    ∃ p : ℕ, 2 < p ∧ p < n ∧ p.Prime ∧ (p + 2).Prime ∧
      n.minFac * (n + 2).minFac ≤ p * (p + 2)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a079390_R1.H2 := by
  intro hfinite hstructure hcompare n hn ho hrec
  let y := Nat.nthRoot 3 ((40883037 * 2 ^ 23456 - 1) * (40883037 * 2 ^ 23456 + 1))
  by_cases hsmall : n ≤ (y + 2) ^ 2 - 2
  · exact hfinite n hn hsmall ho hrec
  have hy : 10 ^ 11 ≤ y := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).2 (by decide +kernel)
  have hlarge : 10 ^ 21 < n :=
    lt_of_le_of_lt (Nat.le_sub_of_add_le
      ((show 10 ^ 21 + 2 ≤ (10 ^ 11 + 2) ^ 2 by decide).trans
        (Nat.pow_le_pow_left (Nat.add_le_add_right hy 2) 2))) (lt_of_not_ge hsmall)
  by_contra hnt
  obtain ⟨hmod, hone, hgap⟩ := hstructure n hlarge ho hrec hnt
  obtain ⟨p, hp, hpn, hl, hr, hle⟩ := hcompare n (lt_of_not_ge hsmall) hmod hone hgap
  have hlt := hrec p (Nat.le_trans (by decide : 1 ≤ 2) hp.le) hpn
  rw [twinScore hp hl hr, Nat.mul_assoc, oddScore ho] at hlt
  exact (not_lt_of_ge (Nat.mul_le_mul_left 2 hle)) hlt

end OMA.R_oeis_a079390_R1_H2_R2
