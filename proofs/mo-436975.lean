import OMAStatements.S_mo_436975

open OMA.S_mo_436975

namespace OMA.P_mo_436975
end OMA.P_mo_436975

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_436975.main := by
  intro n r A hA
  classical
  rw [← Polynomial.X_pow_dvd_iff]
  have hp0 : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  have h1 : (X : ℂ[X]) ^ (n - r) ∣ A.charpoly ↔ n - r ≤ rootMultiplicity 0 A.charpoly := by
    rw [le_rootMultiplicity_iff hp0]; simp
  have h2 : rootMultiplicity 0 A.charpoly =
      (Finset.univ.filter fun i => hA.eigenvalues i = 0).card := by
    rw [← count_roots, hA.roots_charpoly_eq_eigenvalues, Multiset.count_map,
      Finset.card_def, Finset.filter_val]
    congr 1
    apply Multiset.filter_congr
    intro i _
    simp only [Function.comp_apply]
    constructor <;> intro h
    · have h' := h.symm
      simpa using h'
    · rw [h]; simp
  have h3 : A.rank + (Finset.univ.filter fun i => hA.eigenvalues i = 0).card = n := by
    rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i => hA.eigenvalues i ≠ 0)
    simpa using this
  rw [h1, h2]; omega
