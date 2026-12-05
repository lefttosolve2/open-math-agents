import OMAStatements.S_mo_436975
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_436975.main := by
  intro n r A hA
  classical
  -- z = number of zero eigenvalues; rank + z = n
  have hrank : A.rank + (Finset.univ.filter (fun i => hA.eigenvalues i = 0)).card = n := by
    rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i => hA.eigenvalues i = 0)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    simp only [ne_eq]
    rw [add_comm] at h1
    convert h1 using 2
  -- the multiplicity of the root 0 of the characteristic polynomial is z
  have hmult : Polynomial.rootMultiplicity (0 : ℂ) A.charpoly
      = (Finset.univ.filter (fun i => hA.eigenvalues i = 0)).card := by
    rw [← Polynomial.count_roots, hA.roots_charpoly_eq_eigenvalues, Multiset.count_map,
      Finset.card_def, Finset.filter_val]
    congr 1
    apply Multiset.filter_congr
    intro i _
    simp only [Function.comp_apply]
    exact eq_comm.trans RCLike.ofReal_eq_zero
  have hkey : ∀ m, (∀ j < m, A.charpoly.coeff j = 0)
      ↔ m ≤ (Finset.univ.filter (fun i => hA.eigenvalues i = 0)).card := by
    intro m
    rw [← Polynomial.X_pow_dvd_iff, ← hmult,
      Polynomial.le_rootMultiplicity_iff (Matrix.charpoly_monic A).ne_zero]
    simp
  rw [hkey]
  omega
