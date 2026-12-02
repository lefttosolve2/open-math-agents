import OMAStatements.S_mo_489023
import Mathlib

open Polynomial

theorem OMA.count489023 (p : ℂ[X]) (a : ℂ) :
    (p.comp (-X)).roots.count a = p.roots.count (-a) := by
  rw [roots_comp_neg_X]
  have h := Multiset.count_map_eq_count' (fun x : ℂ => -x) p.roots neg_injective (-a)
  rw [neg_neg] at h
  exact h

theorem OMA.solution : type_of% @OMA.S_mo_489023.main := by
  intro p q hp hq
  have hp' : p.comp (-X) ≠ 0 := fun h => hp (comp_neg_X_eq_zero_iff.1 h)
  have hq' : q.comp (-X) ≠ 0 := fun h => hq (comp_neg_X_eq_zero_iff.1 h)
  have hU : p.comp (-X) * q ≠ 0 := mul_ne_zero hp' hq
  have hW : p * q.comp (-X) ≠ 0 := mul_ne_zero hp hq'
  have hroots : (∀ a : ℂ, (p.rootMultiplicity a : ℤ) - q.rootMultiplicity a
        = (p.rootMultiplicity (-a) : ℤ) - q.rootMultiplicity (-a))
      ↔ (p.comp (-X) * q).roots = (p * q.comp (-X)).roots := by
    rw [roots_mul hU, roots_mul hW, Multiset.ext]
    refine forall_congr' fun a => ?_
    rw [Multiset.count_add, Multiset.count_add, OMA.count489023, OMA.count489023, count_roots,
      count_roots, count_roots, count_roots]
    omega
  rw [hroots]
  constructor
  · intro h
    have hsU := (IsAlgClosed.splits (p.comp (-X) * q)).eq_prod_roots
    have hsW := (IsAlgClosed.splits (p * q.comp (-X))).eq_prod_roots
    rw [h] at hsU
    have hlU : (p.comp (-X) * q).leadingCoeff
        = (-1) ^ p.natDegree * (p.leadingCoeff * q.leadingCoeff) := by
      rw [leadingCoeff_mul, comp_neg_X_leadingCoeff_eq]
      ring
    have hlW : (p * q.comp (-X)).leadingCoeff
        = (-1) ^ q.natDegree * (p.leadingCoeff * q.leadingCoeff) := by
      rw [leadingCoeff_mul, comp_neg_X_leadingCoeff_eq]
      ring
    rw [hlU] at hsU
    rw [hlW] at hsW
    rcases neg_one_pow_eq_or ℂ p.natDegree with e1 | e1 <;>
      rcases neg_one_pow_eq_or ℂ q.natDegree with e2 | e2 <;>
      rw [e1] at hsU <;> rw [e2] at hsW
    · left
      exact hsU.trans hsW.symm
    · right
      refine hsU.trans ?_
      refine Eq.trans ?_ (congrArg Neg.neg hsW).symm
      simp
    · right
      refine hsU.trans ?_
      refine Eq.trans ?_ (congrArg Neg.neg hsW).symm
      simp
    · left
      exact hsU.trans hsW.symm
  · intro h
    rcases h with h | h
    · rw [h]
    · rw [h, roots_neg]
