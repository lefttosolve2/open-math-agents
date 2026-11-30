import OMAReductions.R_oeis_a380609_R1
import Mathlib

/-! Orbit of 2: 2, 5, 11, 23, 47, 19, 13, 3 (seven steps). -/

namespace A380609Two

open OMA.S_oeis_a380609

private theorem gpf_prime {p : ℕ} (hp : p.Prime) : gpf p = p := by
  simp [gpf, hp.primeFactors]

private theorem gpf_95 : gpf 95 = 19 := by
  have h : (95 : ℕ) = 5 * 19 := rfl
  rw [gpf, h, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
  rfl

private theorem gpf_39 : gpf 39 = 13 := by
  have h : (39 : ℕ) = 3 * 13 := rfl
  rw [gpf, h, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
  rfl

private theorem gpf_27 : gpf 27 = 3 := by
  have h : (27 : ℕ) = 3 ^ 3 := rfl
  rw [gpf, h, Nat.primeFactors_prime_pow (by norm_num) (by norm_num)]
  rfl

theorem reach : ∃ k : ℕ, f^[k] 2 = 3 := by
  refine ⟨7, ?_⟩
  have e1 : f 2 = 5 := gpf_prime (by norm_num)
  have e2 : f 5 = 11 := gpf_prime (by norm_num)
  have e3 : f 11 = 23 := gpf_prime (by norm_num)
  have e4 : f 23 = 47 := gpf_prime (by norm_num)
  have e5 : f 47 = 19 := gpf_95
  have e6 : f 19 = 13 := gpf_39
  have e7 : f 13 = 3 := gpf_27
  simp only [Function.iterate_succ, Function.comp, Function.iterate_zero, id, e1, e2, e3, e4, e5,
    e6, e7]

end A380609Two

theorem OMA.solution : OMA.R_oeis_a380609_R1.H1 := A380609Two.reach
