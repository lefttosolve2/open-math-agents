import OMAStatements.S_three_consecutive_integral_fibonacci_means

/-!
# Fibonacci mean triples via half-indices and a local test

H1 factors the numerator of a mean into a Fibonacci number and a Lucas
number. H2 is an exact local screen, using gcd(m,120) in place of m.
It refines the necessary restriction modulo 24 in Theorem 1.24 of
https://arxiv.org/abs/2611.32519 using the additional divisor 5.

H3 is the remaining existence question on eight progressions. It uses
only the complementary quotients after removing the part tested in H2.
The theorem below gives the reverse implication as well, so the local
restriction loses no solutions, including when 120 and m/120 share primes.
-/

namespace OMA.R_three_consecutive_integral_fibonacci_means_R1

open Nat Finset OMA.S_three_consecutive_integral_fibonacci_means

def H1 : Prop := ∀ m : ℕ,
    let a := m/2 + if m%4 = 0 then 0 else if m%4 = 3 then 1 else 2
    let b := m + 2 - a
    (∑ j ∈ Icc 1 m, fib j) = fib a * (2 * fib (b+1) - fib b)

def H2 : Prop := ∀ n : ℕ,
    (∀ i : Fin 3, Nat.gcd (n+i.val) 120 ∣ ∑ j ∈ Icc 1 (n+i.val), fib j) ↔
      n%120 ∈ ({0,37,47,61,71,72,96,119} : Finset ℕ)

def H3 : Prop := ∃ n : ℕ, 0 < n ∧ n%120 ∈ ({0,37,47,61,71,72,96,119} : Finset ℕ) ∧
    ∀ i : Fin 3, let m := n+i.val
                 let a := m/2 + if m%4 = 0 then 0 else if m%4 = 3 then 1 else 2
                 let b := m + 2 - a
                 m / Nat.gcd m 120 ∣ (fib a * (2 * fib (b+1) - fib b)) / Nat.gcd m 120

private lemma cancel (m S : ℕ) (hm : 0 < m) :
    m ∣ S ↔ Nat.gcd m 120 ∣ S ∧ m / Nat.gcd m 120 ∣ S / Nat.gcd m 120 := by
  have hd := Nat.gcd_dvd_left m 120
  have hg : 0 < Nat.gcd m 120 := Nat.gcd_pos_of_pos_left 120 hm
  constructor
  · intro h
    refine ⟨hd.trans h, ?_⟩
    apply (mul_dvd_mul_iff_left hg.ne').mp
    rw [Nat.mul_div_cancel' hd, Nat.mul_div_cancel' (hd.trans h)]
    exact h
  · rintro ⟨h,hr⟩
    have h' := Nat.mul_dvd_mul_left (Nat.gcd m 120) hr
    rwa [Nat.mul_div_cancel' hd, Nat.mul_div_cancel' h] at h'

theorem criterion (prod : H1) (test : H2) :
    (∃ n : ℕ, 0 < n ∧ HasIntegralFibonacciMean n ∧ HasIntegralFibonacciMean (n+1) ∧
      HasIntegralFibonacciMean (n+2)) ↔ H3 := by
  constructor
  · rintro ⟨n,hn,h0,h1,h2⟩
    have h (i : Fin 3) : HasIntegralFibonacciMean (n+i.val) := by
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    have divided (i : Fin 3) := (cancel _ _ (h i).1).mp (h i).2
    refine ⟨n,hn,(test n).mp (fun i => (divided i).1),?_⟩
    intro i
    have t := (divided i).2
    rw [prod] at t
    exact t
  · rintro ⟨n,hn,h,r⟩
    have one (i : Fin 3) : HasIntegralFibonacciMean (n+i.val) := by
      refine ⟨by omega,(cancel _ _ (by omega)).mpr ⟨(test n).mpr h i,?_⟩⟩
      rw [prod]
      exact r i
    exact ⟨n,hn,one 0,one 1,one 2⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_three_consecutive_integral_fibonacci_means.main := by
  intro prod test
  exact (criterion prod test).mpr

end OMA.R_three_consecutive_integral_fibonacci_means_R1
