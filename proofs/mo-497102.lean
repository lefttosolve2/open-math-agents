import OMAStatements.S_mo_497102

open OMA.S_mo_497102

namespace OMA.P_mo_497102

open CategoryTheory CategoryTheory.Limits

universe u

theorem aux : ¬ (∀ (k A : Type u) [Field k] [Ring A] [Algebra k A] [Module.Finite k A]
      [CategoryTheory.HasExt.{u} (ModuleCat.{u} A)],
      FirstTachikawa k A ∧ SecondTachikawa A ∧ StrongNakayama A ∧
        GeneralisedNakayama A ∧ ExtremeNoLoop A) := by
  intro h
  obtain ⟨-, -, hS, -⟩ := h (ULift.{u} ℚ) (ULift.{u} ℚ)
  apply hS (ModuleCat.of (ULift.{u} ℚ) PUnit.{u+1})
  unfold OMA.S_mo_497102.grade
  have hz : IsZero (ModuleCat.of (ULift.{u} ℚ) PUnit.{u+1}) :=
    ModuleCat.isZero_of_subsingleton _
  have hempty : {(n : WithTop ℕ) | ∃ i : ℕ, n = i ∧
      ¬ Subsingleton (CategoryTheory.Abelian.Ext.{u}
        (ModuleCat.of (ULift.{u} ℚ) PUnit.{u+1}) (regularModule (ULift.{u} ℚ)) i)} = ∅ := by
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨i, -, hi⟩
    apply hi
    refine subsingleton_of_forall_eq 0 (fun e => ?_)
    rw [← Abelian.Ext.mk₀_id_comp e, hz.eq_of_src (𝟙 _) 0, Abelian.Ext.mk₀_zero,
      Abelian.Ext.zero_comp]
  rw [hempty, WithTop.sInf_empty]

end OMA.P_mo_497102

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497102.main) :=
  fun h => OMA.P_mo_497102.aux h.1
