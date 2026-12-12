import OMAReductions.R_three_consecutive_integral_fibonacci_means_R3

/-!
Use the prime congruence for Lucas numbers directly. At odd p,
L(p)^2 - 1 = 5 F(p-1) F(p+1), by Cassini.
-/

namespace FibLucasPrime

open Nat

private abbrev R := QuadraticAlgebra ℤ 1 1
private def x : R := QuadraticAlgebra.omega

private lemma powers (z : R) (hz : z^2=z+1) (k : ℕ) :
    z^(k+1) = fib k + (fib (k+1):R)*z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [_root_.pow_succ,ih,fib_add_two (n:=k)]
    push_cast
    linear_combination (fib (k+1):R)*hz

private lemma trace (p : ℕ) (hp : p.Prime) :
    (p:ℤ) ∣ 1 - (2 * (fib (p-1):ℤ) + fib p) := by
  have hx : x^2 = x+1 := by
    rw [pow_two]
    unfold x
    rw [QuadraticAlgebra.omega_mul_omega_eq_add]
    simp [add_comm]
  have hy : (1-x)^2 = (1-x)+1 := by linear_combination hx
  have q : p-1+1 = p := by have := hp.pos;omega
  have a := powers x hx (p-1)
  have b := powers (1-x) hy (p-1)
  rw [q] at a b
  obtain ⟨v,h⟩ := exists_add_pow_prime_eq hp x (1-x)
  rw [show x+(1-x)=1 by ring,one_pow,a,b] at h
  have hd : algebraMap ℤ R (p:ℤ) ∣ algebraMap ℤ R (1 - (2 * (fib (p-1):ℤ) + fib p)) := by
    refine ⟨x*(1-x)*v,?_⟩
    rw [two_mul]
    push_cast
    linear_combination h
  exact QuadraticAlgebra.algebraMap_dvd_iff_dvd.mp hd

private lemma cassini (k : ℕ) :
    fib (2*k+1)^2 = fib (2*k)*(fib (2*k)+fib (2*k+1)) + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+2 by omega, show 2*k+2+1 = 2*k+1+2 by omega,
      fib_add_two (n:=2*k+1), fib_add_two (n:=2*k)]
    nlinarith only [ih]

private lemma identity (p : ℕ) (ho : Odd p) :
    (2 * (fib (p-1):ℤ) + fib p)^2 = 1 + 5*fib (p-1)*fib (p+1) := by
  obtain ⟨k,rfl⟩ := ho
  rw [Nat.add_sub_cancel,fib_add_two (n:=2*k)]
  push_cast
  have h : (fib (2*k+1):ℤ)^2 = fib (2*k)*((fib (2*k):ℤ)+fib (2*k+1))+1 := by
    exact_mod_cast cassini k
  linear_combination h

end FibLucasPrime

open Nat FibLucasPrime

theorem OMA.solution : OMA.R_three_consecutive_integral_fibonacci_means_R3.H1 := by
  intro p hp hl
  have h := sub_dvd_pow_sub_pow (1:ℤ) (2*fib (p-1)+fib p) 2
  rw [one_pow,FibLucasPrime.identity p (hp.odd_of_ne_two (by omega)), sub_add_cancel_left] at h
  have d := dvd_neg.mp ((FibLucasPrime.trace p hp).trans h)
  have e : p ∣ 5 * fib (p-1) * fib (p+1) := by exact_mod_cast d
  rw [mul_assoc] at e
  exact hp.dvd_mul.mp ((hp.dvd_mul.mp e).resolve_left
    (Nat.not_dvd_of_pos_of_lt (by decide) hl))
