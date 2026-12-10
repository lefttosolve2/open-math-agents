import OMAStatements.S_mo_151399
import Mathlib

open MvPolynomial OMA.S_mo_151399 in
theorem OMA.solution : type_of% @OMA.S_mo_151399.main := by
  intro n r
  classical
  rw [Finset.prod_add]
  simp only [Finset.prod_const_one, mul_one]
  rw [coeff_sum]
  have key : ∀ t : Finset (Finset (Fin n)),
      (∏ e ∈ t, (monomial (incidence e) 1 : MvPolynomial (Fin n) ℕ)) = monomial (∑ e ∈ t, incidence e) 1 := by
    intro t
    rw [MvPolynomial.monomial_sum_one]
  simp only [key, coeff_monomial]
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  have iff : (∀ v : Fin n, (t.filter fun e => v ∈ e).card = r) ↔
      (∑ e ∈ t, incidence e) = Finsupp.equivFunOnFinite.symm (fun _ : Fin n => r) := by
    have hv : ∀ v : Fin n, (∑ e ∈ t, incidence e) v = (t.filter fun e => v ∈ e).card := by
      intro v
      rw [Finsupp.finset_sum_apply, Finset.card_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp [incidence]
    constructor
    · intro h; ext v; rw [hv, h]; simp
    · intro h v; rw [← hv, h]; simp
  by_cases h : ∀ v : Fin n, (t.filter fun e => v ∈ e).card = r
  · rw [if_pos h, if_pos (iff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (iff.mpr h'))]
