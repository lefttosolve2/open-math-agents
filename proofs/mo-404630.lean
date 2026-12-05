import OMAStatements.S_mo_404630
open OMA.S_mo_404630
open CategoryTheory
namespace OMAAux_S_mo_404630
open CategoryTheory
theorem main_aux : ¬ ∃ m : Families, (coyoneda.obj (Opposite.op m)).Faithful ∧
  Function.Surjective (coproductComparison m)  := by
  rintro ⟨m, hF, hS⟩
  classical
  obtain ⟨f, hf⟩ := hS (fun i => 𝟙 (m i))
  have id0 : ∀ i, i ∉ f.support → 𝟙 (m i) = 0 := by
    intro i hi
    have := congrFun hf i
    change f i = 𝟙 (m i) at this
    rw [← this]
    exact DFinsupp.notMem_support_iff.mp hi
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset f.support
  let Q : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
  let X : OMA.S_mo_404630.Families := fun j => if j = i then Q else ModuleCat.of ℚ PUnit
  have Xi : X i = Q := if_pos rfl
  have homs : ∀ u v : m ⟶ X, u = v := by
    intro u v
    funext j
    by_cases h : j = i
    · subst h
      have z := id0 j hi
      rw [← Category.id_comp (u j), ← Category.id_comp (v j), z, Limits.zero_comp, Limits.zero_comp]
    · have : Limits.IsZero (X j) := by
        simp only [X, if_neg h]
        exact ModuleCat.isZero_of_subsingleton _
      exact this.eq_of_tgt _ _
  have two : (𝟙 X : X ⟶ X) = (fun _ => 0) := by
    apply (coyoneda.obj (Opposite.op m)).map_injective
    refine ConcreteCategory.hom_ext _ _ fun u => ?_
    exact homs _ _
  have e := congrFun two i
  change 𝟙 (X i) = 0 at e
  have z : Limits.IsZero Q := Xi ▸ (Limits.IsZero.iff_id_eq_zero _).mpr e
  have : Subsingleton Q := ModuleCat.subsingleton_of_isZero z
  exact one_ne_zero (α := ℚ) (Subsingleton.elim (α := Q) _ _)
end OMAAux_S_mo_404630

theorem OMA.solution : type_of% @OMA.S_mo_404630.main := by exact @OMAAux_S_mo_404630.main_aux
