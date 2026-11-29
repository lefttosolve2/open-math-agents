import OMAStatements.S_mo_464360
import Mathlib

open OMA.S_mo_464360

namespace BinaryProduct

private lemma separated {u e : ℕ} (hu : u < 2^e) (he : 0 < e) :
    CarryFree u (2^e+1) := by
  have small (i : ℕ) (hi : u.testBit i = true) : i < e := by
    by_contra! h
    have h' := Nat.testBit_lt_two_pow (hu.trans_le (Nat.pow_le_pow_right (by decide) h))
    simp [hi] at h'
  have ends (j : ℕ) (hj : (2^e+1).testBit j = true) : j = 0 ∨ j = e := by
    rcases lt_trichotomy j e with h | h | h
    · rw [Nat.testBit_two_pow_add_gt h] at hj
      exact Or.inl (Nat.testBit_one_eq_true_iff_self_eq_zero.mp hj)
    · exact Or.inr h
    · have hpow := Nat.pow_le_pow_right (n := 2) (by decide) (show e+1 ≤ j by omega)
      rw [pow_succ] at hpow
      have hgt := Nat.one_lt_two_pow (n := e) (by omega)
      have hf := Nat.testBit_lt_two_pow (show 2^e+1 < 2^j by omega)
      simp [hj] at hf
  intro i j p q hi hj hp hq hsum
  have := small i hi
  have := small p hp
  rcases ends j hj with hj | hj <;> rcases ends q hq with hq | hq <;> omega

private lemma lastStep (n x : ℕ) (hlt : x < 2*n) (h : step n x = 2*n+1) :
    ∃ u v : ℕ, 1 < u ∧ 1 < v ∧ u*v = 2*n+1 ∧ CarryFree u v := by
  let e := x.factorization 2
  let u := x / 2^e
  have hx : 2^e*u = x := Nat.ordProj_mul_ordCompl_eq_self x 2
  change (if x < 2*n then x + min (2^e) u else x) = _ at h
  rw [if_pos hlt] at h
  by_cases hs : 2^e ≤ u
  · rw [min_eq_left hs] at h
    cases he : e with
    | zero => simp [he] at h; omega
    | succ t =>
      rw [he,pow_succ] at hx h
      have hx' : x = 2*(2^t*u) := by rw [← hx]; ring
      omega
  · have hu : u < 2^e := by omega
    rw [min_eq_right hu.le] at h
    have hlarge : 1 < u := by omega
    have he : 0 < e := by by_contra! he; simp [show e=0 by omega] at hu; omega
    refine ⟨u, 2^e+1, hlarge, by have := Nat.two_pow_pos e; omega, ?_, separated hu he⟩
    rw [← h, ← hx]
    ring

end BinaryProduct

theorem OMA.solution : type_of% @OMA.S_mo_464360.main := by
  rintro n ⟨s,hs⟩
  induction s with
  | zero => change n = 2*n+1 at hs; omega
  | succ s ih =>
    rw [Function.iterate_succ_apply'] at hs
    by_cases h : (step n)^[s] n < 2*n
    · exact BinaryProduct.lastStep n _ h hs
    · rw [step, if_neg h] at hs
      exact ih hs
