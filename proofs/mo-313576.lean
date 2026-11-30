import OMAStatements.S_mo_313576
import Mathlib.FieldTheory.Separable
import Mathlib.Analysis.Complex.Polynomial.Basic

-- Problem: x ↦ z x^d + x is an isomorphism at z = 0 but d-to-1 for z ≠ 0 (MathOverflow 313576)
-- Upstream: formal-conjectures statements/mo-313576.lean (declaration OMA.S_mo_313576.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- For z ≠ 0, p = z X^d + X has degree d, so every fibre (roots of p - y) has at most d points.
-- p is separable: X p' - d p = (1 - d) X, so X and then 1 = p' - d z X^(d-1) lie in (p, p').
-- A separable polynomial over ℂ has exactly natDegree roots.

namespace OMA.P313576

open Polynomial

noncomputable def P (z : ℂ) (k : ℕ) : ℂ[X] := C z * X ^ (k + 2) + X

theorem natDeg (z : ℂ) (hz : z ≠ 0) (k : ℕ) (y : ℂ) : (P z k - C y).natDegree = k + 2 := by
  have h1 : (C z * X ^ (k + 2) : ℂ[X]).natDegree = k + 2 := natDegree_C_mul_X_pow _ _ hz
  have h2 : (X - C y : ℂ[X]).natDegree < k + 2 := by rw [natDegree_X_sub_C]; omega
  rw [P, add_sub_assoc, natDegree_add_eq_left_of_natDegree_lt (by rw [h1]; exact h2), h1]

theorem ne_zero (z : ℂ) (hz : z ≠ 0) (k : ℕ) (y : ℂ) : P z k - C y ≠ 0 := by
  intro h
  have := natDeg z hz k y
  rw [h, natDegree_zero] at this
  omega

theorem fibre_eq (z : ℂ) (hz : z ≠ 0) (k : ℕ) (y : ℂ) :
    {x : ℂ | z * x ^ (k + 2) + x = y} = ((P z k - C y).rootSet ℂ : Set ℂ) := by
  ext x
  rw [Set.mem_setOf_eq, mem_rootSet, and_iff_right (ne_zero z hz k y)]
  simp [P, sub_eq_zero]

theorem sep (z : ℂ) (k : ℕ) : (P z k).Separable := by
  rw [separable_def]
  set c : ℂ := (1 - ((k : ℂ) + 2))⁻¹ with hcdef
  have hc : c * (1 - ((k : ℂ) + 2)) = 1 := by
    apply inv_mul_cancel₀
    intro h
    have : (k : ℂ) = -1 := by linear_combination -h
    have h' : ((k : ℝ) : ℂ) = ((-1 : ℝ) : ℂ) := by push_cast; exact this
    have h'' := Complex.ofReal_injective h'
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hcC : C c * (1 - ((k : ℂ[X]) + 2)) = 1 := by
    have := congrArg C hc
    rw [map_mul, map_sub, map_one, map_add, map_natCast, map_ofNat] at this
    exact this
  have hder : derivative (P z k) = C z * ((k : ℂ[X]) + 2) * X ^ (k + 1) + 1 := by
    simp [P]
    ring
  rw [hder]
  refine ⟨C (((k : ℂ) + 2) ^ 2 * z * c) * X ^ k, 1 - C (((k : ℂ) + 2) * z * c) * X ^ (k + 1), ?_⟩
  simp only [P, map_mul, map_pow, map_add, map_natCast, map_ofNat]
  linear_combination (-(((k : ℂ[X]) + 2) * C z * X ^ (k + 1))) * hcC

end OMA.P313576

open OMA.P313576 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_313576.main := by
  intro d hd
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  refine ⟨?_, fun z hz => ⟨fun y => ?_, ?_⟩⟩
  · simp only [zero_mul, zero_add]
    exact Function.bijective_id
  · classical
    rw [fibre_eq z hz k y, rootSet_def, Set.ncard_coe_finset]
    calc ((P z k - C y).aroots ℂ).toFinset.card ≤ Multiset.card ((P z k - C y).aroots ℂ) :=
          Multiset.toFinset_card_le _
      _ ≤ ((P z k - C y).map (algebraMap ℂ ℂ)).natDegree := card_roots' _
      _ = k + 2 := by simp only [Algebra.algebraMap_self, Polynomial.map_id]; exact natDeg z hz k y
  · have e := fibre_eq z hz k 0
    simp only [map_zero, sub_zero] at e
    rw [e, Set.ncard_eq_toFinset_card', Set.toFinset_card]
    rw [card_rootSet_eq_natDegree (sep z k) (IsAlgClosed.splits _)]
    have := natDeg z hz k 0
    simpa using this
