import OMAStatements.S_mo_497102
import Mathlib

open CategoryTheory CategoryTheory.Limits

universe w v u

private theorem ext_zero_of_isZero {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    {X Y : C} (hX : IsZero X) {i : ℕ} (x : Abelian.Ext.{w} X Y i) : x = 0 := by
  rw [← Abelian.Ext.mk₀_id_comp x, hX.eq_of_src (𝟙 X) 0, Abelian.Ext.mk₀_zero,
    Abelian.Ext.zero_comp]

private theorem hasExtAux (R : Type u) [Ring R] : HasExt.{u} (ModuleCat.{u} R) := by
  first
    | infer_instance
    | exact hasExt_of_enoughProjectives _
    | exact hasExt_of_enoughProjectives

private theorem not_strong (A : Type u) [Ring A] [HasExt.{u} (ModuleCat.{u} A)] :
    ¬ OMA.S_mo_497102.StrongNakayama A := by
  intro h
  apply h (ModuleCat.of A PUnit.{u+1})
  have hX : IsZero (ModuleCat.of A PUnit.{u+1}) := ModuleCat.isZero_of_subsingleton _
  unfold OMA.S_mo_497102.grade
  refine (congrArg sInf (?_ : _ = (∅ : Set (WithTop ℕ)))).trans WithTop.sInf_empty
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨i, -, hi⟩
  exact hi ⟨fun x y => (ext_zero_of_isZero hX x).trans (ext_zero_of_isZero hX y).symm⟩

private theorem not_all (K : Type u) [Field K] :
    ¬ ∀ (k A : Type u) [Field k] [Ring A] [Algebra k A] [Module.Finite k A]
      [HasExt.{u} (ModuleCat.{u} A)], OMA.S_mo_497102.StrongNakayama A := by
  intro h
  have := hasExtAux K
  exact not_strong K (h K K)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497102.main) := by
  intro h
  exact not_all (ULift ℚ) (fun k A _ _ _ _ _ => (h.1 k A).2.2.1)
