import OMAReductions.R_mse_3587363_R1_H2_R1

/-!
A counterexample survives passage to any prime divisor of the exponent.
The resulting base factor `d` is odd. At exponent two, the full odd prime
part of `n! / c²` divides one of `d-1` and `d+1`. At an odd prime exponent
`b`, a prime divisor of the geometric factor is at most `n` and is either
`b` or congruent to one modulo `b`. Each other prime part of `n! / c^b`
therefore divides `d-1`, including the full two-power contribution.
-/

namespace OMA.R_mse_3587363_R1_H2_R1_H2_R1

open Finset

private theorem factorial_split {n c d b : ℕ} (hc : 3 < c ^ b) (hn : c ^ b < n)
    (he : n.factorial + c ^ b = (c * d) ^ b) :
    1 < d ∧ Odd d ∧ n.factorial = c ^ b * (d ^ b - 1) := by
  have hc0 : 0 < c ^ b := by omega
  have hd : 1 < d := by
    by_contra! hd
    have hle := Nat.pow_le_pow_left hd b
    rw [one_pow] at hle
    have hle' := Nat.mul_le_mul_left (c ^ b) hle
    rw [mul_pow] at he
    have := Nat.factorial_pos n
    omega
  have hdpos : 0 < d ^ b := pow_pos (by omega) _
  have hf : n.factorial = c ^ b * (d ^ b - 1) := by
    rw [mul_pow] at he
    rw [Nat.mul_sub, mul_one]
    omega
  have hfac : (c ^ b).factorial = c ^ b * (c ^ b - 1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel hc0, Nat.factorial_succ]
    rw [Nat.sub_add_cancel hc0]
  have htwodvd : c ^ b * 2 ∣ n.factorial := by
    apply dvd_trans _ (Nat.factorial_dvd_factorial hn.le : (c ^ b).factorial ∣ n.factorial)
    rw [hfac]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_factorial (by decide) (by omega))
  obtain ⟨t, ht⟩ := htwodvd
  have hquot : d ^ b - 1 = 2 * t := by
    apply Nat.eq_of_mul_eq_mul_left hc0
    rw [← hf, ht, mul_assoc]
  have hdodd : Odd d := by
    have hodd : Odd (d ^ b) := Nat.odd_iff.mpr (by omega)
    have hb0 : b ≠ 0 := by rintro rfl; simp at hc
    exact (Nat.odd_pow_iff hb0).mp hodd
  exact ⟨hd, hdodd, hf⟩

private theorem factorial_valuation {n c d b u v q : ℕ} (hc : 3 < c ^ b)
    (hu : u ≠ 0) (hv : v ≠ 0) (hf : n.factorial = c ^ b * (d ^ b - 1))
    (hgeom : d ^ b - 1 = u * v) :
    n.factorial.factorization q - b * c.factorization q = u.factorization q + v.factorization q := by
  have he := congrArg (fun m : ℕ => m.factorization q) (hf.trans (congrArg (c ^ b * ·) hgeom))
  rw [Nat.factorization_mul (by omega : c ^ b ≠ 0) (mul_ne_zero hu hv),
    Nat.factorization_mul hu hv, Nat.factorization_pow] at he
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at he
  rw [he, Nat.add_sub_cancel_left]

private theorem square_prime_parts {n c d : ℕ} (hc : 3 < c ^ 2) (hd : 1 < d)
    (hf : n.factorial = c ^ 2 * (d ^ 2 - 1)) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    q ^ (n.factorial.factorization q - 2 * c.factorization q) ∣ d - 1 ∨
    q ^ (n.factorial.factorization q - 2 * c.factorization q) ∣ d + 1 := by
  have hgeom : d ^ 2 - 1 = (d - 1) * (d + 1) := by
    simpa [sum_range_succ, add_comm, mul_comm] using
      (geom_sum_mul_of_one_le (x := d) (by omega : 1 ≤ d) 2).symm
  rw [factorial_valuation hc (by omega) (by omega) hf hgeom]
  by_cases h : q ∣ d - 1
  · left
    have hnot : ¬ q ∣ d + 1 := by
      intro h'
      have := Nat.dvd_sub h' h
      have htwo : (d + 1) - (d - 1) = 2 := by omega
      rw [htwo] at this
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)
    rw [Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]
    exact Nat.ordProj_dvd _ _
  · right
    rw [Nat.factorization_eq_zero_of_not_dvd h, zero_add]
    exact Nat.ordProj_dvd _ _

private theorem geometric_prime_support {d b q : ℕ} (hb : b.Prime) (hq : q.Prime)
    (hqd : q ∣ ∑ i ∈ range b, d ^ i) : q = b ∨ b ∣ q - 1 := by
  let : Fact b.Prime := ⟨hb⟩
  let : Fact q.Prime := ⟨hq⟩
  have hs : ∑ i ∈ range b, (d : ZMod q) ^ i = 0 := by
    have hz := (ZMod.natCast_eq_zero_iff _ q).mpr hqd
    push_cast at hz
    exact hz
  have hpow : (d : ZMod q) ^ b = 1 := by
    have h := geom_sum_mul (d : ZMod q) b
    rw [hs, zero_mul] at h
    exact sub_eq_zero.mp h.symm
  by_cases h : (d : ZMod q) = 1
  · left
    rw [h] at hs
    have hz : (b : ZMod q) = 0 := by simpa using hs
    exact (Nat.prime_dvd_prime_iff_eq hq hb).mp ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  · right
    have hd0 : (d : ZMod q) ≠ 0 := by
      intro h0
      rw [h0, zero_pow hb.ne_zero] at hpow
      exact zero_ne_one hpow
    simpa [orderOf_eq_prime hpow h] using ZMod.orderOf_dvd_card_sub_one hd0

private theorem odd_prime_parts {n c d b : ℕ} (hc : 3 < c ^ b) (hd : 1 < d)
    (hb : b.Prime) (hf : n.factorial = c ^ b * (d ^ b - 1)) :
    (∀ q : ℕ, q.Prime → q ∣ (∑ i ∈ range b, d ^ i) → q ≤ n ∧ (q = b ∨ b ∣ q - 1)) ∧
    (∀ q : ℕ, q.Prime → q ≠ b → ¬ b ∣ q - 1 →
      q ^ (n.factorial.factorization q - b * c.factorization q) ∣ d - 1) := by
  let s := ∑ i ∈ range b, d ^ i
  have hgeom : d ^ b - 1 = (d - 1) * s := by
    simpa [s, mul_comm] using (geom_sum_mul_of_one_le (x := d) (by omega : 1 ≤ d) b).symm
  have hs : s ≠ 0 := by
    have h1 : 1 ≤ s := by
      simpa [s] using (single_le_sum (f := fun i => d ^ i) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr hb.pos) : d ^ 0 ≤ s)
    omega
  constructor
  · intro q hq hqs
    have hqf : q ∣ n.factorial := by
      rw [hf, hgeom, ← mul_assoc]
      exact dvd_mul_of_dvd_right hqs _
    exact ⟨(hq.dvd_factorial.mp hqf), geometric_prime_support hb hq hqs⟩
  · intro q hq hqb hqres
    have hnot : ¬ q ∣ s := fun h => (geometric_prime_support hb hq h).elim hqb hqres
    rw [factorial_valuation hc (by omega) hs hf hgeom, Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]
    exact Nat.ordProj_dvd _ _

/-- The square case with the full odd prime parts in the two adjacent factors. -/
def H1 : Prop := ∀ n c d : ℕ, 3 < c ^ 2 → c ^ 2 < n → Odd d →
  (∀ q : ℕ, q.Prime → q ≠ 2 →
    q ^ (n.factorial.factorization q - 2 * c.factorization q) ∣ d - 1 ∨
    q ^ (n.factorial.factorization q - 2 * c.factorization q) ∣ d + 1) →
  n.factorial + c ^ 2 ≠ (c * d) ^ 2

/-- The odd prime exponent case with the geometric support and the valuation restrictions. -/
def H2 : Prop := ∀ n c d b : ℕ, b.Prime → 2 < b → 3 < c ^ b → c ^ b < n → Odd d →
  (∀ q : ℕ, q.Prime → q ∣ (∑ i ∈ range b, d ^ i) → q ≤ n ∧ (q = b ∨ b ∣ q - 1)) →
  (∀ q : ℕ, q.Prime → q ≠ b → ¬ b ∣ q - 1 →
    q ^ (n.factorial.factorization q - b * c.factorization q) ∣ d - 1) →
  n.factorial + c ^ b ≠ (c * d) ^ b

theorem main : H1 → H2 → OMA.R_mse_3587363_R1_H2_R1.H2 := by
  intro hsq hodd n c d b hb hc hn he
  obtain ⟨q, hq, t, ht⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
  have hcp : (c ^ t) ^ q = c ^ b := by rw [← pow_mul, ht, mul_comm]
  have he' : n.factorial + (c ^ t) ^ q = (c ^ t * d ^ t) ^ q := by
    rw [hcp, ← mul_pow, ← pow_mul, mul_comm t q, ← ht]
    exact he
  rw [← hcp] at hc hn
  obtain ⟨hd, hdo, hf⟩ := factorial_split hc hn he'
  by_cases hq2 : q = 2
  · subst q
    exact hsq n (c ^ t) (d ^ t) hc hn hdo (fun _ hq' hq2' => square_prime_parts hc hd hf hq' hq2') he'
  · obtain ⟨hs, hv⟩ := odd_prime_parts hc hd hq hf
    exact hodd n (c ^ t) (d ^ t) q hq (by have := hq.two_le; omega) hc hn hdo hs hv he'

end OMA.R_mse_3587363_R1_H2_R1_H2_R1
