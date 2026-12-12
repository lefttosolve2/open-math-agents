import FormalConjectures.OEIS.«34694»

-- Reduction OeisA34694.conjecture.R2 of Smallest prime $\equiv 1 \pmod n$
-- Credit: @vovakirdan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
For k in [1,n) call nk+1 rough if every prime divisor has cube greater than n².
All primes survive. A surviving composite must have exactly two prime factors,
counting multiplicity. We count it by its unique pair p ≤ q, including p = q.
This gives a sieve problem in k and a separate bilinear upper bound in p,q.

The common threshold is 4 n² / (5 φ(n) floor(log₂ n)). The constants are selected
to lie between the two heuristic counts and are not asserted to be optimal.
For example the prime number theorem heuristic gives the prime contribution
n² / (2 φ(n) log n), and the ordered-by-size semiprime contribution has an
additional factor ∫[1/3,1/2] dt/(t(1-t)) = log 2. Neither estimate below follows
from this heuristic. Direct sieving supports both for 60 ≤ n ≤ 17000, and the
small range is separately certified here (the lower bound fails at 59).
-/

namespace OMA.R_OeisA34694_conjecture_R2

open Finset

/-- A lower bound on survivors of trial division through the cube root of n². -/
def H1 : Prop :=
  ∀ n : ℕ, 60 ≤ n → 4 * n ^ 2 ≤ 5 * n.log2 * n.totient *
    ((Ico 1 n).filter fun k => n ^ 2 < (n * k + 1).minFac ^ 3).card

/-- An upper bound for pairs of primes in a hyperbolic region with pq ≡ 1 mod n. -/
def H2 : Prop :=
  ∀ n : ℕ, 60 ≤ n → 5 * n.log2 * n.totient *
    (((range n) ×ˢ (range (n ^ 2))).filter fun z =>
      z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ n ^ 2 < z.1 ^ 3 ∧
        z.1 * z.2 < n ^ 2 ∧ n ∣ z.1 * z.2 - 1).card < 4 * n ^ 2

lemma below_square {n k : ℕ} (hn : 1 < n) (hk : k < n) : n * k + 1 < n ^ 2 := by
  have h := Nat.mul_le_mul_left n (show k + 1 ≤ n from hk)
  rw [Nat.mul_add, Nat.mul_one] at h
  rw [sq]
  omega

lemma rough_factors {m n : ℕ} (hm : 1 < m) (hlt : m < n ^ 2)
    (hr : n ^ 2 < m.minFac ^ 3) (hc : ¬ m.Prime) :
    m.minFac.Prime ∧ (m / m.minFac).Prime ∧ m.minFac ≤ m / m.minFac := by
  have hp := Nat.minFac_prime hm.ne'
  have hle := Nat.minFac_le_div (by omega : 0 < m) hc
  refine ⟨hp, ?_, hle⟩
  have hq : 2 ≤ m / m.minFac := hp.two_le.trans hle
  by_contra hnq
  have hd : (m / m.minFac).minFac ∣ m :=
    dvd_trans (Nat.minFac_dvd _) (Nat.div_dvd_of_dvd (Nat.minFac_dvd m))
  have hl := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : m / m.minFac ≠ 1)).two_le hd
  have hs := (Nat.pow_le_pow_left hl 2).trans (Nat.minFac_sq_le_self (by omega) hnq)
  have he := Nat.mul_le_mul_left m.minFac hs
  rw [Nat.mul_div_cancel' (Nat.minFac_dvd m), ← pow_succ'] at he
  exact (hlt.trans hr).not_ge he

lemma min_factor_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≤ q) :
    (p * q).minFac = p := by
  have htwo := Nat.mul_le_mul hp.two_le hq.two_le
  have hr := Nat.minFac_prime (by omega : p * q ≠ 1)
  apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right _ _))
  rcases hr.dvd_mul.mp (Nat.minFac_dvd _) with ha | ha
  · exact (Nat.prime_dvd_prime_iff_eq hr hp |>.mp ha).ge
  · exact h.trans (Nat.prime_dvd_prime_iff_eq hr hq |>.mp ha).ge

/-- Exact composite term, with neither an overcount for distinct factors nor
an omitted contribution from squares. -/
lemma composite_identity (n : ℕ) (hn : 1 < n) :
    (((Ico 1 n).filter fun k => n ^ 2 < (n * k + 1).minFac ^ 3).filter
      fun k => ¬ (n * k + 1).Prime).card =
    (((range n) ×ˢ (range (n ^ 2))).filter fun z =>
      z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ n ^ 2 < z.1 ^ 3 ∧
        z.1 * z.2 < n ^ 2 ∧ n ∣ z.1 * z.2 - 1).card := by
  refine card_bij (fun k _ => ((n * k + 1).minFac, (n * k + 1) / (n * k + 1).minFac))
    ?_ ?_ ?_
  · intro k hk
    simp only [mem_filter, mem_Ico] at hk
    obtain ⟨⟨⟨hk, hkn⟩, hr⟩, hc⟩ := hk
    have hm : 1 < n * k + 1 := Nat.succ_lt_succ (Nat.mul_pos (by omega) hk)
    have hlt := below_square hn hkn
    obtain ⟨hp, hq, hpq⟩ := rough_factors hm hlt hr hc
    have he := Nat.mul_div_cancel' (Nat.minFac_dvd (n * k + 1))
    have hpn : (n * k + 1).minFac < n := by
      by_contra! h
      have hh := Nat.mul_le_mul h (h.trans hpq)
      rw [he, ← sq] at hh
      exact hlt.not_ge hh
    have hqn := (Nat.div_le_self (n * k + 1) (n * k + 1).minFac).trans_lt hlt
    simp only [mem_filter, mem_product, mem_range, he, Nat.add_sub_cancel]
    exact ⟨⟨hpn, hqn⟩, hp, hq, hpq, hr, hlt, dvd_mul_right _ _⟩
  · intro i _ j _ h
    have he := congrArg (fun z : ℕ × ℕ => z.1 * z.2) h
    dsimp only at he
    rw [Nat.mul_div_cancel' (Nat.minFac_dvd _), Nat.mul_div_cancel' (Nat.minFac_dvd _)] at he
    exact Nat.mul_left_cancel (by omega : 0 < n) (Nat.add_right_cancel he)
  · rintro ⟨p, q⟩ hz
    simp only [mem_filter] at hz
    obtain ⟨_, hp, hq, hpq, hr, hlt, k, hk⟩ := hz
    have hfour := Nat.mul_le_mul hp.two_le hq.two_le
    have he : n * k + 1 = p * q := by omega
    have hkp : 1 ≤ k := by
      by_contra! h
      rw [show k = 0 by omega, mul_zero] at he
      omega
    have hkn : k < n := by
      rw [sq] at hlt
      exact Nat.lt_of_mul_lt_mul_left (by omega : n * k < n * n)
    have hmin := min_factor_pair hp hq hpq
    refine ⟨k, ?_, ?_⟩
    · simp only [mem_filter, mem_Ico, he, hmin]
      exact ⟨⟨⟨hkp, hkn⟩, hr⟩, Nat.not_prime_mul hp.ne_one hq.ne_one⟩
    · rw [he, hmin, Nat.mul_div_cancel_left _ hp.pos]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem finite_witnesses :
    ∀ i : Fin 60, 1 < i.val → ∃ k : Fin 13,
      0 < k.val ∧ k.val < i.val ∧ Nat.Prime (i.val * k.val + 1) := by
  decide +kernel

lemma prime_candidate {n k : ℕ} (hn : 1 < n) (hk : k < n)
    (hp : (n * k + 1).Prime) : OeisA34694.a n < n ^ 2 := by
  apply lt_of_le_of_lt _ (below_square hn hk)
  exact Nat.sInf_le (s := {p : ℕ | Nat.Prime p ∧ n ∣ (p - 1)})
    ⟨hp, by rw [Nat.add_sub_cancel]; exact dvd_mul_right _ _⟩

theorem main : H1 → H2 → type_of% @OeisA34694.conjecture := by
  intro hlo hhi n hn
  by_cases hn' : 60 ≤ n
  · let S := (Ico 1 n).filter fun k => n ^ 2 < (n * k + 1).minFac ^ 3
    have hc := hhi n hn'
    rw [← composite_identity n hn] at hc
    by_contra hb
    have he : (S.filter fun k => ¬ (n * k + 1).Prime) = S := by
      refine filter_eq_self.mpr fun k hk hp => hb (prime_candidate hn ?_ hp)
      exact (mem_Ico.mp (mem_filter.mp hk).1).2
    rw [he] at hc
    exact hc.not_ge (hlo n hn')
  · obtain ⟨k, _, hk, hp⟩ := finite_witnesses ⟨n, by omega⟩ hn
    exact prime_candidate hn hk hp

end OMA.R_OeisA34694_conjecture_R2
