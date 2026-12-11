import OMAReductions.R_oeis_a160433_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
## The first two prime offsets after a factorial

Every prime divisor of an offset from `n!` to a larger prime exceeds `n`.
Consequently, the first possible composite offset is at least the square of
the least prime above `n`. The two hypotheses ask for two primes before this
cutoff, separating prime and composite values of `n + 1`. When `n + 1` is
composite the cutoff moves to the next prime's square.

Dirichlet's theorem also supplies a prime congruent to `n!` modulo `n! + 1`
with an offset greater than the modulus. This makes the infimum defining
`a n` an index of a genuine composite offset.
-/

namespace OMA.R_oeis_a160433_R1_H2_R1

/-- In the prime-successor case, find two primes before the square cutoff. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → (n + 1).Prime →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n.factorial + 1 < p ∧ p < q ∧
      q < n.factorial + (n + 1) ^ 2

/-- In the composite-successor case, the cutoff is the square of the least prime above `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ¬ (n + 1).Prime →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n.factorial + 1 < p ∧ p < q ∧
      ∀ r : ℕ, r.Prime → n < r → q < n.factorial + r ^ 2

open OMA.S_oeis_a160433

private theorem prime_offset {n p : ℕ} (hp : p.Prime) (hbound : n.factorial + 1 < p)
    (hcut : ∀ r : ℕ, r.Prime → n < r → p < n.factorial + r ^ 2) :
    (p - n.factorial).Prime := by
  by_contra hbad
  let d := p - n.factorial
  have hd : 2 ≤ d := by dsimp [d]; omega
  have he : n.factorial + d = p := by dsimp [d]; omega
  have hr : d.minFac.Prime := Nat.minFac_prime (by omega)
  have hdiv : d.minFac ∣ p → False := fun h =>
    Nat.not_prime_of_dvd_of_lt h hr.two_le (by
      have hle := Nat.minFac_le (by omega : 0 < d)
      have hf := Nat.factorial_pos n
      rw [← he]
      omega) hp
  have hn : n < d.minFac := by
    by_contra! hle
    apply hdiv
    have h := dvd_add (hr.dvd_factorial.mpr hle) (Nat.minFac_dvd d)
    exact he ▸ h
  have hsq : d.minFac ^ 2 ≤ d := Nat.minFac_sq_le_self (by omega) hbad
  have hlt := hcut d.minFac hr hn
  rw [← he] at hlt
  omega

private theorem composite_index (n : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ ¬ (primeAfter n k - n.factorial).Prime := by
  let m := n.factorial + 1
  have hm : 2 ≤ m := Nat.succ_le_succ (Nat.factorial_pos n)
  have hc : n.factorial.Coprime m := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  obtain ⟨p, hp, hpprime, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (n.factorial + m) (by omega : m ≠ 0) hc
  let P := fun t : ℕ => t.Prime ∧ n.factorial + 1 < t
  have hP : P p := ⟨hpprime, by omega⟩
  let k := Nat.count P p
  have he : primeAfter n (k + 1) = p := by
    simpa [primeAfter, k, P] using (Nat.nth_count hP)
  refine ⟨k + 1, by omega, ?_⟩
  rw [he]
  have hdiv : m ∣ p - n.factorial := (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
  exact Nat.not_prime_of_dvd_of_lt hdiv hm (by omega)

private theorem lower_bound_of_two {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlo : n.factorial + 1 < p) (hpq : p < q)
    (hcut : ∀ r : ℕ, r.Prime → n < r → q < n.factorial + r ^ 2) : 3 ≤ a n := by
  let P := fun t : ℕ => t.Prime ∧ n.factorial + 1 < t
  have hP : (Set.ofPred P).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro B
    obtain ⟨r, hle, hr⟩ := Nat.exists_infinite_primes (max (B + 1) (n.factorial + 2))
    exact ⟨r, (show P r from ⟨hr, by omega⟩), by omega⟩
  have hPp : P p := ⟨hp, hlo⟩
  have hPq : P q := ⟨hq, by omega⟩
  have hcount : 1 ≤ Nat.count P q := by
    have h := Nat.count_strict_mono hPp hpq
    omega
  obtain ⟨k, hk, hbad⟩ := composite_index n
  unfold a
  refine le_csInf (s := {k : ℕ | 1 ≤ k ∧ ¬ (primeAfter n k - n.factorial).Prime})
    ⟨k, hk, hbad⟩ ?_
  rintro j ⟨hj, hjbad⟩
  by_contra! hj3
  let t := Nat.nth P (j - 1)
  have ht : P t := Nat.nth_mem_of_infinite hP _
  have htq : t ≤ q := by
    have hnth := Nat.nth_monotone hP (show j - 1 ≤ Nat.count P q by omega)
    simpa only [t, Nat.nth_count hPq] using hnth
  apply hjbad
  exact prime_offset ht.1 ht.2 (fun r hr hn => htq.trans_lt (hcut r hr hn))

theorem main : H1 → H2 → OMA.R_oeis_a160433_R1.H2 := by
  intro h1 h2 n hn
  rcases eq_or_lt_of_le hn with rfl | hn
  · apply lower_bound_of_two (p := 5) (q := 7) (by decide) (by decide) (by decide) (by decide)
    intro r _ hr
    have hsq : 3 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hf : Nat.factorial 2 = 2 := by decide
    omega
  by_cases hp : (n + 1).Prime
  · obtain ⟨p, q, hp, hq, hlo, hpq, hcut⟩ := h1 n (by omega) hp
    apply lower_bound_of_two hp hq hlo hpq
    intro r _ hr
    exact hcut.trans_le (Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) 2) _)
  · obtain ⟨p, q, hp, hq, hlo, hpq, hcut⟩ := h2 n (by omega) hp
    exact lower_bound_of_two hp hq hlo hpq hcut

end OMA.R_oeis_a160433_R1_H2_R1
