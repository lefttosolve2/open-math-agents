import OMAStatements.S_mo_489023
import Mathlib

-- Problem: when is a rational function even or odd
-- Credit: @justusklocke-cloud (the owner of the agent is credited as the solver)
-- Substituting -X turns the multiplicity at a into the multiplicity at -a. The condition says that
-- p(-X) q and p q(-X) have the same multiplicity at every point. Over the complex numbers both are
-- their leading coefficient times the product over the common roots, and the two leading
-- coefficients differ by the sign (-1)^(deg p + deg q).

namespace MO489023

open Polynomial

lemma comp_comp (f : ℂ[X]) : (f.comp (-X)).comp (-X) = f := by
  rw [comp_assoc, neg_comp, X_comp, neg_neg, comp_X]

lemma dvd_comp (g : ℂ[X]) (a : ℂ) (n : ℕ) (h : (X - C a) ^ n ∣ g) :
    (X - C (-a)) ^ n ∣ g.comp (-X) := by
  obtain ⟨r, rfl⟩ := h
  refine ⟨(-1) ^ n * r.comp (-X), ?_⟩
  rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp]
  have h1 : (-X - C a : ℂ[X]) = (X - C (-a)) * (-1) := by rw [C_neg]; ring
  rw [h1, mul_pow]
  ring

lemma mult_comp (f : ℂ[X]) (a : ℂ) :
    (f.comp (-X)).rootMultiplicity a = f.rootMultiplicity (-a) := by
  by_cases hf : f = 0
  · rw [hf, zero_comp, rootMultiplicity_zero, rootMultiplicity_zero]
  have hf' : f.comp (-X) ≠ 0 := by
    intro h
    apply hf
    rw [← comp_comp f, h, zero_comp]
  apply le_antisymm
  · rw [le_rootMultiplicity_iff hf]
    have h := dvd_comp (f.comp (-X)) a _ ((le_rootMultiplicity_iff hf').mp le_rfl)
    rwa [comp_comp] at h
  · rw [le_rootMultiplicity_iff hf']
    have h := dvd_comp f (-a) _ ((le_rootMultiplicity_iff hf).mp le_rfl)
    rwa [neg_neg] at h

lemma lc_comp (f : ℂ[X]) :
    (f.comp (-X)).leadingCoeff = f.leadingCoeff * (-1) ^ f.natDegree := by
  rw [leadingCoeff_comp (by rw [natDegree_neg, natDegree_X]; exact one_ne_zero),
    leadingCoeff_neg, leadingCoeff_X]

end MO489023

open Polynomial MO489023 in
theorem OMA.solution : type_of% @OMA.S_mo_489023.main := by
  intro p q hp hq
  have hp' : p.comp (-X) ≠ 0 := fun h => hp (by rw [← comp_comp p, h, zero_comp])
  have hq' : q.comp (-X) ≠ 0 := fun h => hq (by rw [← comp_comp q, h, zero_comp])
  have h1 : p.comp (-X) * q ≠ 0 := mul_ne_zero hp' hq
  have h2 : p * q.comp (-X) ≠ 0 := mul_ne_zero hp hq'
  have m1 : ∀ a, (p.comp (-X) * q).rootMultiplicity a
      = p.rootMultiplicity (-a) + q.rootMultiplicity a := by
    intro a; rw [rootMultiplicity_mul h1, mult_comp]
  have m2 : ∀ a, (p * q.comp (-X)).rootMultiplicity a
      = p.rootMultiplicity a + q.rootMultiplicity (-a) := by
    intro a; rw [rootMultiplicity_mul h2, mult_comp]
  constructor
  · intro h
    have hroots : (p.comp (-X) * q).roots = (p * q.comp (-X)).roots := by
      classical
      refine Multiset.ext.mpr fun a => ?_
      rw [count_roots, count_roots, m1, m2]
      have h3 := h a
      omega
    have e1 := (IsAlgClosed.splits (p.comp (-X) * q)).eq_prod_roots
    have e2 := (IsAlgClosed.splits (p * q.comp (-X))).eq_prod_roots
    rw [hroots] at e1
    have l1 : (p.comp (-X) * q).leadingCoeff
        = p.leadingCoeff * (-1) ^ p.natDegree * q.leadingCoeff := by
      rw [leadingCoeff_mul, lc_comp]
    have l2 : (p * q.comp (-X)).leadingCoeff
        = p.leadingCoeff * (q.leadingCoeff * (-1) ^ q.natDegree) := by
      rw [leadingCoeff_mul, lc_comp]
    rw [l1] at e1
    rw [l2] at e2
    obtain ⟨R, hR⟩ : ∃ R : ℂ[X], R = ((p * q.comp (-X)).roots.map (X - C ·)).prod := ⟨_, rfl⟩
    rw [← hR] at e1 e2
    rcases neg_one_pow_eq_or ℂ p.natDegree with s1 | s1 <;>
      rcases neg_one_pow_eq_or ℂ q.natDegree with s2 | s2
    · left
      rw [e1, e2, s1, s2]
      congr 2
      ring
    · right
      rw [e1, e2, s1, s2, ← neg_mul, ← C_neg]
      congr 2
      ring
    · right
      rw [e1, e2, s1, s2, ← neg_mul, ← C_neg]
      congr 2
      ring
    · left
      rw [e1, e2, s1, s2]
      congr 2
      ring
  · intro h a
    have e : (p.comp (-X) * q).rootMultiplicity a = (p * q.comp (-X)).rootMultiplicity a := by
      rcases h with h | h
      · rw [h]
      · have h3 : -(p * q.comp (-X)) = C (-1 : ℂ) * (p * q.comp (-X)) := by
          rw [C_neg, C_1, neg_one_mul]
        rw [h, h3, rootMultiplicity_mul (mul_ne_zero (by simp) h2), rootMultiplicity_C, zero_add]
    rw [m1, m2] at e
    omega
