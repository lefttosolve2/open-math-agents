import OMAStatements.S_mo_489023
import Mathlib

open Polynomial

lemma OMA.rm_comp (p : ℂ[X]) (a : ℂ) :
    (p.comp (-X)).rootMultiplicity a = p.rootMultiplicity (-a) := by
  classical
  rw [← count_roots, ← count_roots, roots_comp_neg_X]
  have h := Multiset.count_map_eq_count' (fun x : ℂ => -x) p.roots neg_injective (-a)
  simpa using h

theorem OMA.solution : type_of% @OMA.S_mo_489023.main := by
  intro p q hp hq
  have hpc : p.comp (-X) ≠ 0 := by
    intro h; exact hp (comp_neg_X_eq_zero_iff.mp h)
  have hqc : q.comp (-X) ≠ 0 := by
    intro h; exact hq (comp_neg_X_eq_zero_iff.mp h)
  have hu : p.comp (-X) * q ≠ 0 := mul_ne_zero hpc hq
  have hv : p * q.comp (-X) ≠ 0 := mul_ne_zero hp hqc
  have hmu : ∀ a : ℂ, (p.comp (-X) * q).rootMultiplicity a =
      p.rootMultiplicity (-a) + q.rootMultiplicity a := by
    intro a; rw [rootMultiplicity_mul hu, OMA.rm_comp]
  have hmv : ∀ a : ℂ, (p * q.comp (-X)).rootMultiplicity a =
      p.rootMultiplicity a + q.rootMultiplicity (-a) := by
    intro a; rw [rootMultiplicity_mul hv, OMA.rm_comp]
  constructor
  · intro h
    have hroots : (p.comp (-X) * q).roots = (p * q.comp (-X)).roots := by
      classical
      refine Multiset.ext.mpr (fun a => ?_)
      rw [count_roots, count_roots, hmu, hmv]
      have := h a
      omega
    have e1 := (IsAlgClosed.splits (p.comp (-X) * q)).eq_prod_roots
    have e2 := (IsAlgClosed.splits (p * q.comp (-X))).eq_prod_roots
    have l1 : (p.comp (-X) * q).leadingCoeff =
        (-1) ^ p.natDegree * p.leadingCoeff * q.leadingCoeff := by
      rw [leadingCoeff_mul, comp_neg_X_leadingCoeff_eq]
    have l2 : (p * q.comp (-X)).leadingCoeff =
        p.leadingCoeff * ((-1) ^ q.natDegree * q.leadingCoeff) := by
      rw [leadingCoeff_mul, comp_neg_X_leadingCoeff_eq]
    rw [hroots, l1] at e1
    rw [l2] at e2
    rcases neg_one_pow_eq_or ℂ p.natDegree with h1 | h1 <;>
      rcases neg_one_pow_eq_or ℂ q.natDegree with h2 | h2
    · left
      rw [e1, h1]
      conv_rhs => rw [e2, h2]
      simp only [map_mul, map_neg, map_one]
      ring
    · right
      rw [e1, h1]
      conv_rhs => rw [e2, h2]
      simp only [map_mul, map_neg, map_one]
      ring
    · right
      rw [e1, h1]
      conv_rhs => rw [e2, h2]
      simp only [map_mul, map_neg, map_one]
      ring
    · left
      rw [e1, h1]
      conv_rhs => rw [e2, h2]
      simp only [map_mul, map_neg, map_one]
      ring
  · intro h a
    have hrm : (p.comp (-X) * q).rootMultiplicity a = (p * q.comp (-X)).rootMultiplicity a := by
      classical
      rcases h with h | h
      · rw [h]
      · rw [h, ← count_roots, ← count_roots, roots_neg]
    rw [hmu, hmv] at hrm
    omega
