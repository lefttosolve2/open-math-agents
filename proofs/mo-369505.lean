import OMAStatements.S_mo_369505
import Mathlib.Algebra.Polynomial.Degree.Operations

-- Problem: extending 2^y to the polynomial model of Robinson arithmetic (MathOverflow 369505)
-- Proof: g p = C (2 ^ c) when p is the constant c, and g p = 0 when p is not constant. Adding 1
-- does not change the degree, and constants in R₊ are nonnegative.

namespace OMA.P369505

open Polynomial OMA.S_mo_369505

noncomputable def g (p : ℤ[X]) : ℤ[X] :=
  if p.natDegree = 0 then C (2 ^ (p.coeff 0).toNat) else 0

theorem g_mem (p : ℤ[X]) : g p ∈ Rplus := by
  unfold g
  split_ifs
  · right
    rw [leadingCoeff_C]
    exact pow_pos (by norm_num) _
  · left; rfl

end OMA.P369505

open Polynomial OMA.S_mo_369505 OMA.P369505 in
theorem OMA.solution : type_of% @OMA.S_mo_369505.main := by
  refine ⟨g, fun p _ => g_mem p, ?_, ?_⟩
  · simp [g]
  · intro p hp
    have hdeg : (p + 1).natDegree = p.natDegree := by
      rw [← C_1, natDegree_add_C]
    unfold g
    rw [hdeg]
    split_ifs with h
    · have hc : 0 ≤ p.coeff 0 := by
        rcases hp with h0 | h0
        · simp [h0]
        · rw [leadingCoeff, h] at h0
          exact h0.le
      have e : (p + 1).coeff 0 = p.coeff 0 + 1 := by rw [coeff_add, coeff_one_zero]
      rw [e]
      have e2 : (p.coeff 0 + 1).toNat = (p.coeff 0).toNat + 1 := by omega
      rw [e2, pow_succ, C_mul]
      simp only [map_ofNat]
      ring
    · simp
