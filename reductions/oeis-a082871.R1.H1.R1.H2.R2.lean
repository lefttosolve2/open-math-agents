import OMAReductions.R_oeis_a082871_R1_H1_R1
import Mathlib

-- Credit: @billylubanski

/-
# A concrete radical bound and a primorial estimate for Brocard's equation

This criterion applies even without the successor and Wilson-gap restrictions.
H1 is a proposed explicit abc-type estimate for consecutive integers, not an
appeal to the qualitative abc conjecture. H2 asks for a Chebyshev-type bound.
At a square successor the second radical is at most its square root. Cancelling
two powers forces n! + 1 ≤ 10^100 · 81^n, impossible starting at n=512.
The smaller range is checked directly by the kernel.
-/

namespace OMA.R_oeis_a082871_R1_H1_R1_H2_R2

/-- A uniform effective radical estimate for consecutive positive integers. -/
def H1 : Prop :=
  ∀ a : ℕ, 0 < a →
    (a+1)^3 ≤ 10^100 * (∏ p ∈ a.primeFactors, p)^4 *
      (∏ p ∈ (a+1).primeFactors, p)^4

/-- A bound for the product of all primes through n. -/
def H2 : Prop :=
  ∀ n : ℕ, 512 ≤ n → primorial n ≤ 3^n

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
lemma initial : ∀ a : Fin 512, 7 < a.val → ¬ IsSquare (1+a.val.factorial) := by
  decide +kernel

set_option maxRecDepth 7000 in
lemma growth {n : ℕ} (hn : 512 ≤ n) : 10^100 * (3^n)^4 < n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    rw [Nat.factorial_succ, pow_succ 3 n, mul_pow, ← mul_assoc]
    calc
      _ < n.factorial * 3^4 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ ≤ n.factorial * (n+1) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := Nat.mul_comm _ _

lemma radical_factorial (n : ℕ) :
    (∏ p ∈ n.factorial.primeFactors, p) = primorial n := by
  have he : n.factorial.primeFactors = (Finset.range (n+1)).filter Nat.Prime := by
    ext p
    rw [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hp,hd,_⟩
      exact ⟨Nat.lt_succ_of_le (hp.dvd_factorial.mp hd),hp⟩
    · rintro ⟨h,hp⟩
      exact ⟨hp,hp.dvd_factorial.mpr (Nat.le_of_lt_succ h),(Nat.factorial_pos _).ne'⟩
  rw [he]
  rfl

lemma square_radical {a : ℕ} (ha : a ≠ 0) (hs : IsSquare a) :
    (∏ p ∈ a.primeFactors, p)^4 ≤ a^2 := by
  obtain ⟨x,rfl⟩ := hs
  have hx : x ≠ 0 := by intro h; simp [h] at ha
  rw [← pow_two, Nat.primeFactors_pow x (by decide : 2 ≠ 0), ← pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hx) (Nat.prod_primeFactors_dvd x)) 4

lemma nonsquare (habc : H1) (hprime : H2) (n : ℕ) (hn : 7 < n) :
    ¬ IsSquare (1+n.factorial) := by
  by_cases hsmall : n < 512
  · exact initial ⟨n,hsmall⟩ hn
  intro hs
  rw [add_comm] at hs
  have h := habc n.factorial (Nat.factorial_pos _)
  rw [radical_factorial] at h
  have hbound : (n.factorial+1)^3 ≤ 10^100 * (3^n)^4 * (n.factorial+1)^2 :=
    h.trans (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hprime n (by omega)) _))
      (square_radical (by omega) hs))
  rw [pow_succ (n.factorial+1) 2, mul_comm _ (n.factorial+1)] at hbound
  have bad : n.factorial+1 ≤ 10^100 * (3^n)^4 := Nat.le_of_mul_le_mul_right hbound (by positivity)
  have := growth (n := n) (by omega)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a082871_R1_H1_R1.H2 := by
  intro h1 h2 n hn _ _
  by_contra no
  let m := 1 + n.factorial
  have hpos : m ≠ 0 := by unfold m; omega
  apply nonsquare h1 h2 n hn
  change IsSquare m
  let y := ∏ p ∈ m.primeFactors, p^(m.factorization p / 2)
  refine ⟨y, ?_⟩
  rw [← pow_two]
  unfold y
  rw [← Finset.prod_pow]
  refine (Nat.prod_primeFactors_pow_factorization hpos).trans ?_
  apply Finset.prod_congr rfl
  intro p hp
  obtain ⟨hpp,hpm,_⟩ := Nat.mem_primeFactors.mp hp
  have hnp : n < p := by
    by_contra! hle
    have hfac := hpp.dvd_factorial.mpr hle
    have h1 : p ∣ 1 := (Nat.dvd_add_left hfac).mp hpm
    exact hpp.not_dvd_one h1
  have he : Even (m.factorization p) :=
    Nat.not_odd_iff_even.mp (fun ho => no ⟨p,hpp,hnp,ho⟩)
  rw [← pow_mul]
  congr 1
  obtain ⟨k, hk⟩ := he
  omega

end OMA.R_oeis_a082871_R1_H1_R1_H2_R2
