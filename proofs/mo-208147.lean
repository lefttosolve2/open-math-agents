import OMAStatements.S_mo_208147
import Mathlib

/-!
# Proof of mo-208147

Proves the two-variable linear Diophantine solvability criterion
`(∃ x y : ℤ, a * x + b * y = n) ↔ a.gcd b ∣ n` via Bezout's identity
`Int.gcd_eq_gcd_ab`.
-/

open OMA.S_mo_208147

theorem OMA.solution : type_of% @OMA.S_mo_208147.main := by
  intro a b n
  constructor
  · rintro ⟨x, y, hxy⟩
    have h1 : (a.gcd b : ℤ) ∣ a := Int.gcd_dvd_left a b
    have h2 : (a.gcd b : ℤ) ∣ b := Int.gcd_dvd_right a b
    have h3 : (a.gcd b : ℤ) ∣ (n : ℤ) := by
      rw [← hxy]
      exact dvd_add (dvd_mul_of_dvd_left h1 x) (dvd_mul_of_dvd_left h2 y)
    exact Int.ofNat_dvd.mp h3
  · rintro ⟨k, hk⟩
    refine ⟨Int.gcdA a b * k, Int.gcdB a b * k, ?_⟩
    have hbez : (a.gcd b : ℤ) = a * Int.gcdA a b + b * Int.gcdB a b := Int.gcd_eq_gcd_ab a b
    have hn : (n : ℤ) = (a.gcd b : ℤ) * (k : ℤ) := by exact_mod_cast hk
    rw [hn, hbez]
    ring
