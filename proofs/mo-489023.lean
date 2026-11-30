import OMAStatements.S_mo_489023

-- P = p(-X) q and Q = p q(-X) have multiplicities m_p(-a) + m_q(a) and m_p(a) + m_q(-a), so the
-- divisor condition says P and Q have the same roots. Over ℂ they are then their leading
-- coefficients times the same product, and these coefficients are ±1 times lc p * lc q.

namespace OMA.P489023

open Polynomial

theorem mult_comp (r : ℂ[X]) (a : ℂ) :
    rootMultiplicity a (r.comp (-X)) = rootMultiplicity (-a) r := by
  classical
  rw [← count_roots, ← count_roots, roots_comp_neg_X]
  simpa using Multiset.count_map_eq_count' (fun x : ℂ => -x) r.roots neg_injective (-a)

theorem eq_of_roots (P : ℂ[X]) :
    C P.leadingCoeff * (P.roots.map fun a => X - C a).prod = P :=
  C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree

end OMA.P489023

open Polynomial OMA.P489023 in
theorem OMA.solution : type_of% @OMA.S_mo_489023.main := by
  intro p q hp hq
  classical
  set P := p.comp (-X) * q with hPdef
  set Q := p * q.comp (-X) with hQdef
  have hP0 : P ≠ 0 := mul_ne_zero (by rwa [Ne, comp_neg_X_eq_zero_iff]) hq
  have hQ0 : Q ≠ 0 := mul_ne_zero hp (by rwa [Ne, comp_neg_X_eq_zero_iff])
  have hPa : ∀ a, rootMultiplicity a P = rootMultiplicity (-a) p + rootMultiplicity a q := by
    intro a; rw [hPdef, rootMultiplicity_mul hP0, mult_comp]
  have hQa : ∀ a, rootMultiplicity a Q = rootMultiplicity a p + rootMultiplicity (-a) q := by
    intro a; rw [hQdef, rootMultiplicity_mul hQ0, mult_comp]
  constructor
  · intro h
    have hroots : P.roots = Q.roots := by
      ext a
      rw [count_roots, count_roots, hPa, hQa]
      have := h a
      omega
    have hlP : P.leadingCoeff = (-1) ^ p.natDegree * (p.leadingCoeff * q.leadingCoeff) := by
      rw [hPdef, leadingCoeff_mul, comp_neg_X_leadingCoeff_eq]; ring
    have hlQ : Q.leadingCoeff = (-1) ^ q.natDegree * (p.leadingCoeff * q.leadingCoeff) := by
      rw [hQdef, leadingCoeff_mul, comp_neg_X_leadingCoeff_eq]; ring
    have eP := eq_of_roots P
    have eQ := eq_of_roots Q
    rw [hroots, hlP] at eP
    rw [hlQ] at eQ
    generalize (Multiset.map (fun a => X - C a) Q.roots).prod = M at eP eQ
    rcases neg_one_pow_eq_or ℂ p.natDegree with h1 | h1 <;>
      rcases neg_one_pow_eq_or ℂ q.natDegree with h2 | h2 <;>
      rw [h1] at eP <;> rw [h2] at eQ
    · left; rw [← eP, ← eQ]
    · right; rw [← eP, ← eQ]; simp
    · right; rw [← eP, ← eQ]; simp
    · left; rw [← eP, ← eQ]
  · intro h a
    have hc : rootMultiplicity a P = rootMultiplicity a Q := by
      rcases h with h | h
      · rw [h]
      · rw [← count_roots, ← count_roots, h, roots_neg]
    rw [hPa, hQa] at hc
    omega
