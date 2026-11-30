import OMAStatements.S_mo_436975

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_436975.main := by
  classical
  intro n r A hA
  have hcount : A.charpoly.rootMultiplicity 0 = (Finset.univ.filter
      (fun i => hA.eigenvalues i = 0)).card := by
    rw [← count_roots, hA.roots_charpoly_eq_eigenvalues, Multiset.count_map]
    congr 1
    apply Multiset.filter_congr
    intro i _
    change (0 : ℂ) = (hA.eigenvalues i : ℂ) ↔ hA.eigenvalues i = 0
    constructor
    · intro h
      simpa using (congrArg Complex.re h).symm
    · intro h
      simp [h]
  have hrank : A.rank = (Finset.univ.filter (fun i => hA.eigenvalues i ≠ 0)).card := by
    rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have htotal := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => hA.eigenvalues i = 0)
  rw [Finset.card_univ, Fintype.card_fin, ← hrank] at htotal
  rw [← X_pow_dvd_iff, ← sub_zero (X : ℂ[X]), ← C_0,
    ← le_rootMultiplicity_iff A.charpoly_monic.ne_zero, hcount]
  omega
