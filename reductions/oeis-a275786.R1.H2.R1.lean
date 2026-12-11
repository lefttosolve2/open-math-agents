import OMAReductions.R_oeis_a275786_R1

/-!
# Reduction R1 of step oeis-a275786.R1.H2

Step H2 of `reductions/oeis-a275786.R1.lean` says: if `a m = a n` with `m, n ≥ 1` and one of them
bigger than 25, then `m = n`, where `a n = ∏_{d ∣ n} T d` and `T x = x (x + 1) / 2`.

Proved here (no hypothesis needed):
* `T x ∣ a x`, and every prime factor `p` of `a m` satisfies `p ≤ m + 1`
  (`p` divides some `T d = d (d + 1) / 2` with `d ∣ m`).
* Hence, if `a m = a n` and `m < n`, every prime factor of `n (n + 1)` is at most `m + 1`
  (`2` trivially, an odd prime through `T n ∣ a n = a m`): `n (n + 1)` is `(m + 1)`-smooth.
* So `n + 1` is not prime (it would be a prime factor `> m + 1`).
* And `n` is not prime: otherwise `m = n - 1`, `a n = T n`, and `T (n - 1) ∣ a (n - 1) = T n`
  forces `T (n - 1) ∣ n`, impossible for `n > 3`.

What is left is the collision `a m = a n`, `m < n`, `n > 25`, with `n` and `n + 1` composite and
`n (n + 1)` being `(m + 1)`-smooth. It is split by the size of the smaller index:
* H1: `2 m ≤ n` (the smaller index is at most half of the larger one);
* H2: `n < 2 m` (the two indices are close).
Each hypothesis carries the proved necessary conditions as assumptions, so each is strictly
weaker than the corresponding branch of the step.
Credit: @ytako6706-max
-/

namespace OMA.R_oeis_a275786_R1_H2_R1

open OMA.S_oeis_a275786

/-- Collisions with the smaller index at most half of the larger one. -/
def H1 : Prop :=
  ∀ m n : ℕ, 1 ≤ m → m < n → 25 < n → 2 * m ≤ n → ¬ n.Prime → ¬ (n + 1).Prime →
    (∀ p : ℕ, p.Prime → p ∣ n * (n + 1) → p ≤ m + 1) → a m ≠ a n

/-- Collisions with the two indices close: `n / 2 < m < n`. -/
def H2 : Prop :=
  ∀ m n : ℕ, 1 ≤ m → m < n → 25 < n → n < 2 * m → ¬ n.Prime → ¬ (n + 1).Prime →
    (∀ p : ℕ, p.Prime → p ∣ n * (n + 1) → p ≤ m + 1) → a m ≠ a n

theorem T_two_mul (x : ℕ) : 2 * T x = x * (x + 1) := by
  unfold T
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self x).two_dvd

theorem T_succ (k : ℕ) : T (k + 1) = T k + (k + 1) := by
  have h : 2 * T (k + 1) = 2 * T k + 2 * (k + 1) := by
    rw [T_two_mul, T_two_mul]; ring
  omega

theorem T_dvd_a {n : ℕ} (hn : 1 ≤ n) : T n ∣ a n := by
  unfold a
  exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors_self n (by omega))

theorem prime_le_of_dvd_a {p m : ℕ} (hp : p.Prime) (h : p ∣ a m) : p ≤ m + 1 := by
  unfold a at h
  obtain ⟨d, hd, hpd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
  have hdm : d ≤ m := Nat.divisor_le hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have h2 : p ∣ d * (d + 1) := by
    rw [← T_two_mul]; exact Dvd.dvd.mul_left hpd 2
  rcases (Nat.Prime.dvd_mul hp).mp h2 with h3 | h3
  · have := Nat.le_of_dvd hd0 h3; omega
  · have := Nat.le_of_dvd (by omega) h3; omega

theorem prime_dvd_T {p x : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h : p ∣ x * (x + 1)) : p ∣ T x := by
  rw [← T_two_mul] at h
  exact ((Nat.coprime_primes hp Nat.prime_two).mpr h2).dvd_of_dvd_mul_left h

/-- If `a m = a n`, then `n (n + 1)` has no prime factor bigger than `m + 1`. -/
theorem smooth_of_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (h : a m = a n) {p : ℕ} (hp : p.Prime)
    (hpn : p ∣ n * (n + 1)) : p ≤ m + 1 := by
  by_cases h2 : p = 2
  · omega
  · have hpa : p ∣ a n := (prime_dvd_T hp h2 hpn).trans (T_dvd_a hn)
    rw [← h] at hpa
    exact prime_le_of_dvd_a hp hpa

theorem a_prime {p : ℕ} (hp : p.Prime) : a p = T p := by
  unfold a
  rw [Nat.Prime.divisors hp, Finset.prod_pair (Nat.Prime.one_lt hp).ne]
  have : T 1 = 1 := rfl
  rw [this, one_mul]

theorem no_collision (H1' : H1) (H2' : H2) {m n : ℕ} (hm : 1 ≤ m) (hlt : m < n) (hbig : 25 < n)
    (heq : a m = a n) : False := by
  have hn1 : 1 ≤ n := by omega
  have hs : ∀ p : ℕ, p.Prime → p ∣ n * (n + 1) → p ≤ m + 1 :=
    fun p hp hpn => smooth_of_eq hm hn1 heq hp hpn
  have hnp : ¬ (n + 1).Prime := fun hp => by
    have := hs (n + 1) hp (dvd_mul_left _ _); omega
  have hnn : ¬ n.Prime := by
    intro hp
    have := hs n hp (dvd_mul_right _ _)
    have hmn : n = m + 1 := by omega
    have h1 : T m ∣ T (m + 1) := by
      have := T_dvd_a hm
      rw [heq, a_prime hp, hmn] at this
      exact this
    rw [T_succ] at h1
    have h2 : T m ∣ m + 1 := (Nat.dvd_add_right (dvd_refl _)).mp h1
    have h3 : T m ≤ m + 1 := Nat.le_of_dvd (by omega) h2
    have h4 := T_two_mul m
    nlinarith
  rcases le_or_gt (2 * m) n with h | h
  · exact H1' m n hm hlt hbig h hnn hnp hs heq
  · exact H2' m n hm hlt hbig h hnn hnp hs heq

theorem main : H1 → H2 → OMA.R_oeis_a275786_R1.H2 := by
  intro H1' H2' m n hm hn hbig heq
  rcases lt_trichotomy m n with hlt | hmn | hgt
  · exact (no_collision H1' H2' hm hlt (by omega) heq).elim
  · exact hmn
  · exact (no_collision H1' H2' hn hgt (by omega) heq.symm).elim

end OMA.R_oeis_a275786_R1_H2_R1
