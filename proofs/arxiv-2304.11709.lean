import OMAStatements.S_arxiv_2304_11709

open Polynomial

namespace OMA.S_arxiv_2304_11709

lemma derivative_factor (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ((m + (p - 1)).descFactorial (p - 1) : ZMod p) =
      if p ∣ m then -1 else 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  by_cases hm : p ∣ m
  · rw [if_pos hm, ← ZMod.wilsons_lemma p, ← Nat.descFactorial_self (p - 1)]
    simp only [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hsub : m + (p - 1) - i = m + (p - 1 - i) := by omega
    rw [hsub, Nat.cast_add, (ZMod.natCast_eq_zero_iff m p).mpr hm, zero_add]
  · rw [if_neg hm, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    have hr : m % p ≠ 0 := fun h => hm (Nat.dvd_of_mod_eq_zero h)
    have hlt := Nat.mod_lt m hp
    refine Finset.prod_eq_zero (i := m % p - 1) (Finset.mem_range.mpr (by omega)) ?_
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    refine ⟨m / p + 1, ?_⟩
    rw [Nat.mul_add, Nat.mul_one]
    have hmod := Nat.mod_add_div m p
    omega

end OMA.S_arxiv_2304_11709

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_11709.main := by
  intro p _ f
  have hp : p.Prime := Fact.out
  rw [← map_frobenius_expand p, ZMod.frobenius_zmod, Polynomial.map_id]
  apply Polynomial.ext
  intro m
  rw [coeff_expand hp.pos, coeff_neg, coeff_iterate_derivative, nsmul_eq_mul,
    OMA.S_arxiv_2304_11709.derivative_factor p m]
  by_cases hm : p ∣ m
  · simp only [if_pos hm, neg_mul, one_mul, neg_neg]
    have hindex : (m / p + 1) * p = (m + (p - 1)) + 1 := by
      rw [Nat.add_mul, Nat.div_mul_cancel hm, one_mul]
      have := hp.pos
      omega
    rw [OMA.S_arxiv_2304_11709.cartier, coeff_divX, coeff_contract hp.ne_zero, hindex,
      coeff_X_mul]
  · simp [hm]
