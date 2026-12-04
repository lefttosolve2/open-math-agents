import OMAStatements.S_mo_478461

open CategoryTheory SimplexCategory Simplicial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478461.main) := by
  intro conjecture
  let c : ⦋1⦌ ⟶ ⦋1⦌ := SimplexCategory.const ⦋1⦌ ⦋1⦌ 0
  let collapse : ⦋1⦌ ⟶ ⦋0⦌ := SimplexCategory.const ⦋1⦌ ⦋0⦌ 0
  let vertex : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.const ⦋0⦌ ⦋1⦌ 0
  have hSection : vertex ≫ collapse = 𝟙 ⦋0⦌ := hom_zero_zero _
  have hFactor : collapse ≫ vertex = c := (const_fac_thru_zero ⦋1⦌ ⦋1⦌ 0).symm
  have relative := (conjecture ⦋1⦌ ⦋1⦌ ⦋1⦌ ⦋1⦌ c c c c rfl).mp rfl
  have : IsIso collapse :=
    relative.2.1 ⦋0⦌ collapse vertex vertex (epi_of_epi_fac hSection) hFactor hFactor
  exact Nat.one_ne_zero (len_eq_of_isIso collapse)
