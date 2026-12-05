import OMAStatements.S_mo_436975
import Mathlib

open Polynomial in
theorem OMA.mo436975_poly {n : ℕ} (c : Fin n → ℂ) (k : ℕ) :
    (∀ j < k, (∏ i, (X - C (c i))).coeff j = 0) ↔ k ≤ (Finset.univ.filter (fun i => c i = 0)).card := by
  classical
  set m := (Finset.univ.filter (fun i => c i = 0)).card
  set q : ℂ[X] := ∏ i ∈ Finset.univ.filter (fun i => c i ≠ 0), (X - C (c i))
  have hsplit : (∏ i, (X - C (c i))) = X ^ m * q := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => c i = 0)]
    congr 1
    rw [Finset.prod_congr rfl (g := fun _ => (X : ℂ[X])) (by
      intro i hi
      simp only [Finset.mem_filter] at hi
      simp [hi.2])]
    rw [Finset.prod_const]
  have hq0 : q.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero, eval_prod, Finset.prod_ne_zero_iff]
    intro i hi
    simp only [Finset.mem_filter] at hi
    simpa using hi.2
  rw [hsplit]
  constructor
  · intro h
    by_contra hk
    push Not at hk
    have := h m hk
    rw [coeff_X_pow_mul'] at this
    simp at this
    exact hq0 this
  · intro hk j hj
    rw [coeff_X_pow_mul']
    rw [if_neg (by omega)]

theorem OMA.solution : type_of% @OMA.S_mo_436975.main := by
  intro n r A hA
  rw [hA.rank_eq_card_non_zero_eigs, hA.charpoly_eq]
  refine Iff.trans ?_ (OMA.mo436975_poly _ (n - r)).symm
  rw [Fintype.card_subtype]
  have h5 : (Finset.univ.filter (fun i => hA.eigenvalues i ≠ 0)).card +
      (Finset.univ.filter (fun i => hA.eigenvalues i = 0)).card = n := by
    rw [add_comm]
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i => hA.eigenvalues i = 0)
    simpa using this
  simp only [RCLike.ofReal_eq_zero]
  omega
