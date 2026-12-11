import OMAReductions.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R1_H2_R1

-- Reduction FeitThompsonPrimeConjecture.feit_thompson_primes.R1.H3.R1.H2.R1.H2.R1 of step FeitThompsonPrimeConjecture.feit_thompson_primes.R1.H3.R1.H2.R1.H2
-- Credit: @magnusbjorklof

namespace OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R1_H2_R1_H2_R1

open Finset

/-- Prime cyclotomic values passing every p-power residue test. At k=1, Theorem 1.4 of
Hirakawa–Kashio–Sekigawa–Takada–Yamamoto (arXiv:2504.11666) gives a
criterion modulo p² for this residue, with their (q,n,m) = (p,q,1). -/
def H1 : Prop := ∀ p q : ℕ, 3 ≤ p → p.Prime → q.Prime → p < q → q % p ≠ 1 →
    ¬ (p % 4 = 3 ∧ q % 4 = 1) →
    let s := ∑ i ∈ range p, q ^ i
    s.Prime → (∀ k : ℕ, ∃ x : ZMod s, x ^ (p^k) = (p : ZMod s)) →
    ¬ s ∣ ∑ i ∈ range q, p ^ i

/-- Composite cyclotomic values have at most p-2 prime factors with multiplicity.
In particular, this branch starts at p=5. -/
def H2 : Prop := ∀ p q : ℕ, 5 ≤ p → p.Prime → q.Prime → p < q → q % p ≠ 1 →
    ¬ (p % 4 = 3 ∧ q % 4 = 1) →
    let s := ∑ i ∈ range p, q ^ i
    ¬ s.Prime → 2 ≤ s.primeFactorsList.length → s.primeFactorsList.length ≤ p-2 →
    (∀ r : ℕ, r.Prime → r ∣ s → q ∣ r-1) →
    ¬ s ∣ ∑ i ∈ range q, p ^ i

private theorem residue_of_dvd {p q s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) (hd : s ∣ ∑ i ∈ range q, p ^ i) (k : ℕ) : ∃ x : ZMod s, x ^ (p^k) = p := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hg := geom_sum_mul (p : ZMod s) q
  rw [hz, zero_mul] at hg
  have hpow : (p : ZMod s) ^ q = 1 := sub_eq_zero.mp hg.symm
  obtain ⟨m, _, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    (((Nat.coprime_primes hp hq).mpr hlt.ne).pow_left k) hq.one_lt
  have hmod : m*(p^k) ≡ 1 [MOD q] := by
    change m*(p^k) % q = 1 % q
    rwa [mul_comm m (p^k), Nat.mod_eq_of_lt hq.one_lt]
  exact ⟨(p : ZMod s)^m, by rw [← pow_mul, pow_eq_pow_of_modEq hmod hpow, pow_one]⟩

private theorem geom_lt_pow (q : ℕ) (hq : 0 < q) (k : ℕ) :
    ∑ i ∈ range (k+3), q^i < (q+1)^(k+2) := by
  induction k with
  | zero =>
    simp [sum_range_succ]
    nlinarith
  | succ k ih =>
    rw [show k+1+3 = (k+3)+1 by omega, geom_sum_succ, pow_succ]
    have hpos : 0 < (q+1)^(k+2) := by positivity
    nlinarith [Nat.mul_lt_mul_of_pos_left ih hq]

private theorem pow_length_le_prod (b : ℕ) (xs : List ℕ) (h : ∀ r ∈ xs, b ≤ r) :
    b^xs.length ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (h r (by simp)) (ih (fun t ht => h t (by simp [ht])))

theorem main : H1 → H2 → OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R1_H2_R1.H2 := by
  intro hprime hcomp p q hp3 hp hq hpq hm h4 hall hd
  let s := ∑ i ∈ range p, q^i
  by_cases hs : s.Prime
  · exact hprime p q hp3 hp hq hpq hm h4 hs (residue_of_dvd hp hq hpq hd) hd
  have hbig : 1 < s := by
    have H := single_le_sum (f := fun i : ℕ => q^i) (fun _ _ => Nat.zero_le _)
      (show 1 ∈ range p by simp; omega)
    simpa [s] using lt_of_lt_of_le hq.one_lt (by simpa using H : q ≤ s)
  have hlo : 2 ≤ s.primeFactorsList.length := by
    have hprod := Nat.prod_primeFactorsList (n:=s) (by omega)
    have hpr := @Nat.prime_of_mem_primeFactorsList s
    cases he : s.primeFactorsList with
    | nil => simp [he] at hprod; omega
    | cons r rs =>
      cases rs with
      | nil =>
        have hr := hpr (show r ∈ s.primeFactorsList by simp [he])
        simp [he] at hprod
        exact (hs (hprod ▸ hr)).elim
      | cons t ts => simp
  have hlower : (q+1)^s.primeFactorsList.length ≤ s := by
    calc _ ≤ s.primeFactorsList.prod := pow_length_le_prod _ _ (by
          intro r hr
          have hrp := Nat.prime_of_mem_primeFactorsList hr
          have hrd := Nat.dvd_of_mem_primeFactorsList hr
          have hle := Nat.le_of_dvd (show 0 < r-1 by have := hrp.one_lt; omega) (hall r hrp hrd)
          omega)
         _ = s := Nat.prod_primeFactorsList (by omega)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p = k+3 := ⟨p-3, by omega⟩
  have hupper : s < (q+1)^(k+2) := by simpa [s, hk] using geom_lt_pow q hq.pos k
  have hlen : s.primeFactorsList.length ≤ p-2 := by
    by_contra! h
    have hle : k+2 ≤ s.primeFactorsList.length := by omega
    exact (not_lt_of_ge (Nat.pow_le_pow_right (by omega : 0 < q+1) hle)) (lt_of_le_of_lt hlower hupper)
  have hp5 : 5 ≤ p := by
    have hp4 : p ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hp)
    omega
  exact hcomp p q hp5 hp hq hpq hm h4 hs hlo hlen hall hd

end OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R1_H2_R1_H2_R1
