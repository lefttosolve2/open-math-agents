import OMAStatements.S_mo_504267
import Mathlib

open Polynomial

theorem OMA.mo504267_split (p : ℕ) [Fact p.Prime] (hp : p % 4 ≠ 3) :
    ¬ Irreducible (X ^ 2 + 1 : (ZMod p)[X]) := by
  obtain ⟨a, ha⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr hp
  have hC : C a * C a = (-1 : (ZMod p)[X]) := by
    rw [← C_mul, ← ha, C_neg, C_1]
  have hfac : (X ^ 2 + 1 : (ZMod p)[X]) = (X - C a) * (X - C (-a)) := by
    rw [C_neg]
    linear_combination hC
  intro h
  rw [hfac] at h
  rcases h.isUnit_or_isUnit rfl with h1 | h1
  · exact not_isUnit_X_sub_C a h1
  · exact not_isUnit_X_sub_C (-a) h1

theorem OMA.mo504267_irr (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    Irreducible (X ^ 2 + 1 : (ZMod p)[X]) := by
  have hdeg : (X ^ 2 + 1 : (ZMod p)[X]).natDegree = 2 := by
    rw [show (X ^ 2 + 1 : (ZMod p)[X]) = X ^ 2 + C 1 by rw [C_1], natDegree_X_pow_add_C]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [hdeg]
    decide
  · intro x hx
    have hx' : x ^ 2 + 1 = 0 := by simpa using hx
    have hsq : IsSquare (-1 : ZMod p) := ⟨x, by linear_combination -hx'⟩
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp

theorem OMA.solution : type_of% @OMA.S_mo_504267.main := by
  refine ⟨?_, ?_⟩
  · apply Set.infinite_of_forall_exists_gt
    intro n
    obtain ⟨p, hp, hnp, hmod⟩ := Nat.exists_prime_gt_modEq_one n (k := 4) (by norm_num)
    haveI := Fact.mk hp
    have h4 : p % 4 = 1 := hmod
    exact ⟨p, ⟨hp, OMA.mo504267_split p (by omega)⟩, hnp⟩
  · apply Set.infinite_of_forall_exists_gt
    intro n
    have hu : IsUnit (3 : ZMod 4) := ⟨⟨3, 3, by decide, by decide⟩, rfl⟩
    obtain ⟨p, hnp, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu n
    haveI := Fact.mk hp
    have h4 : p % 4 = 3 := by
      have : ((p : ℕ) : ZMod 4) = ((3 : ℕ) : ZMod 4) := by exact_mod_cast hmod
      rw [ZMod.natCast_eq_natCast_iff'] at this
      simpa using this
    exact ⟨p, ⟨hp, OMA.mo504267_irr p h4⟩, hnp⟩
