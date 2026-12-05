import OMAStatements.S_mo_489023
open Polynomial
open OMA.S_mo_489023
namespace OMAAux_S_mo_489023

theorem main_aux :
    ∀ p q : ℂ[X], p ≠ 0 → q ≠ 0 →
      ((∀ a : ℂ, (p.rootMultiplicity a : ℤ) - q.rootMultiplicity a =
          (p.rootMultiplicity (-a) : ℤ) - q.rootMultiplicity (-a)) ↔
        (p.comp (-X) * q = p * q.comp (-X) ∨ p.comp (-X) * q = -(p * q.comp (-X))))  := by
  intro p q hp hq
  have hneg : (-X : ℂ[X]).natDegree = 1 := by rw [natDegree_neg, natDegree_X]
  have hlneg : (-X : ℂ[X]).leadingCoeff = -1 := by rw [leadingCoeff_neg, leadingCoeff_X]
  have hlc : ∀ r : ℂ[X], (r.comp (-X)).leadingCoeff = r.leadingCoeff * (-1) ^ r.natDegree := by
    intro r
    rw [leadingCoeff_comp (by omega), hlneg]
  have hcomp : ∀ r : ℂ[X], r ≠ 0 → r.comp (-X) ≠ 0 := by
    intro r hr h0
    have := hlc r
    rw [h0, leadingCoeff_zero] at this
    exact (mul_ne_zero (leadingCoeff_ne_zero.mpr hr) (pow_ne_zero _ (by norm_num))) this.symm
  have hmult : ∀ (r : ℂ[X]) (a : ℂ), (r.comp (-X)).rootMultiplicity a = r.rootMultiplicity (-a) := by
    intro r a
    rw [← count_roots, ← count_roots, roots_comp_neg_X]
    have h := Multiset.count_map_eq_count' (fun x : ℂ => -x) r.roots neg_injective (-a)
    rw [neg_neg] at h
    exact h
  have hg : p.comp (-X) * q ≠ 0 := mul_ne_zero (hcomp p hp) hq
  have hf : p * q.comp (-X) ≠ 0 := mul_ne_zero hp (hcomp q hq)
  have key : (∀ a : ℂ, (p.rootMultiplicity a : ℤ) - q.rootMultiplicity a =
        (p.rootMultiplicity (-a) : ℤ) - q.rootMultiplicity (-a)) ↔
      (p.comp (-X) * q).roots = (p * q.comp (-X)).roots := by
    rw [Multiset.ext]
    apply forall_congr'
    intro a
    rw [count_roots, count_roots, rootMultiplicity_mul hg, rootMultiplicity_mul hf, hmult, hmult]
    omega
  rw [key]
  constructor
  · intro h
    have split : ∀ r : ℂ[X], C r.leadingCoeff * (r.roots.map fun a => X - C a).prod = r := fun r =>
      C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
    have hl : (p.comp (-X) * q).leadingCoeff =
        (-1) ^ (p.natDegree + q.natDegree) * (p * q.comp (-X)).leadingCoeff := by
      rw [leadingCoeff_mul, leadingCoeff_mul, hlc, hlc]
      have sq : ((-1 : ℂ) ^ q.natDegree) * ((-1 : ℂ) ^ q.natDegree) = 1 := by
        rw [← mul_pow]; norm_num
      rw [pow_add]
      linear_combination (-(p.leadingCoeff * q.leadingCoeff * (-1) ^ p.natDegree)) * sq
    have e : p.comp (-X) * q = C ((-1 : ℂ) ^ (p.natDegree + q.natDegree)) * (p * q.comp (-X)) := by
      conv_lhs => rw [← split (p.comp (-X) * q), hl, h]
      conv_rhs => rw [← split (p * q.comp (-X))]
      rw [C_mul, mul_assoc]
    rcases neg_one_pow_eq_or ℂ (p.natDegree + q.natDegree) with h1 | h1
    · left
      rw [e, h1, C_1, one_mul]
    · right
      rw [e, h1, C_neg, C_1, neg_one_mul]
  · rintro (h | h)
    · rw [h]
    · rw [h, roots_neg]
end OMAAux_S_mo_489023

theorem OMA.solution : type_of% @OMA.S_mo_489023.main := by exact @OMAAux_S_mo_489023.main_aux
