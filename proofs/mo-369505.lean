import OMAStatements.S_mo_369505
import Mathlib

/-!
# Proof for MO 369505 (Representing iteration of `2^y` on `R₊`)

We construct `g : ℤ[X] → ℤ[X]` explicitly by `g p = 2 ^ (p.coeff 0).toNat` when `p.natDegree = 0`
and `g p = 0` when `p.natDegree ≠ 0`. Every constant polynomial in `Rplus` has nonnegative constant
term, and adding `1` keeps `natDegree = 0` while incrementing `coeff 0`, whereas `p + 1` preserves
`natDegree ≠ 0` for non-constant polynomials.
-/

open Polynomial

/-- Explicit solution witnessing `OMA.S_mo_369505.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_369505.main := by
  let g : ℤ[X] → ℤ[X] := fun p =>
    if p.natDegree = 0 then (2 : ℤ[X]) ^ (p.coeff 0).toNat else 0
  refine ⟨g, ?_, ?_, ?_⟩
  · intro p _
    dsimp [g]
    split_ifs with hdeg
    · right
      have hpow : (2 : ℤ[X]) ^ (p.coeff 0).toNat = C ((2 : ℤ) ^ (p.coeff 0).toNat) := by
        rw [show (2 : ℤ[X]) = C (2 : ℤ) from by simp, ← C_pow]
      rw [hpow, leadingCoeff_C]
      positivity
    · left
      rfl
  · simp [g]
  · intro p hp
    by_cases hdeg : p.natDegree = 0
    · have hp0 : 0 ≤ p.coeff 0 := by
        rcases hp with rfl | hlc
        · simp
        · have hlead : p.leadingCoeff = p.coeff 0 := by
            rw [Polynomial.leadingCoeff, hdeg]
          rw [← hlead]
          exact le_of_lt hlc
      obtain ⟨k, hk⟩ : ∃ k : ℕ, p.coeff 0 = k := ⟨(p.coeff 0).toNat, (Int.toNat_of_nonneg hp0).symm⟩
      have hpC : p = C (k : ℤ) := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, hk]
      have hp1 : p + 1 = C ((k + 1 : ℕ) : ℤ) := by
        rw [hpC, Nat.cast_add, Nat.cast_one, C_add, C_1]
      have hdeg1 : (p + 1).natDegree = 0 := by
        rw [hp1, Polynomial.natDegree_C]
      have hc1 : (p + 1).coeff 0 = ((k + 1 : ℕ) : ℤ) := by
        rw [hp1, Polynomial.coeff_C_zero]
      dsimp [g]
      rw [if_pos hdeg1, if_pos hdeg, hc1, hk, Int.toNat_natCast, Int.toNat_natCast, pow_succ']
    · have hlt : (1 : ℤ[X]).natDegree < p.natDegree := by
        rw [Polynomial.natDegree_one]
        exact Nat.pos_of_ne_zero hdeg
      have hdeg1 : (p + 1).natDegree ≠ 0 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt]
        exact hdeg
      dsimp [g]
      rw [if_neg hdeg1, if_neg hdeg, mul_zero]
