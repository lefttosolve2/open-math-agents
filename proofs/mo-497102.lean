import OMAStatements.S_mo_497102
import Mathlib

open CategoryTheory

universe u

/-- A zero module has all Ext groups into the regular module trivial, so its grade is top. -/
theorem OMA.grade_of_isZero (A : Type u) [Ring A] [CategoryTheory.HasExt.{u} (ModuleCat.{u} A)]
    (M : ModuleCat.{u} A) (hM : Limits.IsZero M) : OMA.S_mo_497102.grade A M = ⊤ := by
  unfold OMA.S_mo_497102.grade
  have hempty : {(n : WithTop ℕ) | ∃ i : ℕ, n = i ∧
      ¬ Subsingleton (CategoryTheory.Abelian.Ext.{u} M
        (OMA.S_mo_497102.regularModule A) i)} = ∅ := by
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨i, -, hi⟩
    apply hi
    have hz : (𝟙 M : M ⟶ M) = 0 := hM.eq_of_src _ _
    have key : ∀ z : Abelian.Ext.{u} M (OMA.S_mo_497102.regularModule A) i, z = 0 := by
      intro z
      rw [← Abelian.Ext.mk₀_id_comp z, hz, Abelian.Ext.mk₀_zero, Abelian.Ext.zero_comp]
    exact ⟨fun x y => by rw [key x, key y]⟩
  rw [hempty, sInf_empty]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497102.main) := by
  intro h
  obtain ⟨h1, -, -⟩ := h
  obtain ⟨-, -, hSN, -, -⟩ := h1 (ULift ℚ) (ULift ℚ)
  exact hSN (ModuleCat.of _ PUnit)
    (OMA.grade_of_isZero _ _ (ModuleCat.isZero_of_subsingleton _))
