import OMAStatements.S_mo_451068
import Mathlib

open CategoryTheory OMA.S_mo_451068

private def compare {C : Type} [Category C] (F : C ⥤ ModuleCat ℂ) :
    natural F →ₐ[ℂ] limit F where
  toFun a := ⟨fun s => ⟨evaluate F s a.val, ⟨a.val, a.property, rfl⟩⟩,
    fun _ _ _ _ => rfl⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

private theorem comparison_bijective {C : Type} [Category C] (F : C ⥤ ModuleCat ℂ) :
    Function.Bijective (compare F) := by
  classical
  constructor
  · intro a b h
    apply Subtype.ext
    funext X
    exact congrArg (fun c : limit F => (c.val {X}).val ⟨X, Finset.mem_singleton_self X⟩) h
  · intro b
    let a (X : C) := (b.val {X}).val ⟨X, Finset.mem_singleton_self X⟩
    have hcoord (s : Finset C) (X : s) : (b.val s).val X = a X := by
      have hs : ({X.val} : Finset C) ⊆ s := Finset.singleton_subset_iff.mpr X.property
      exact b.property s {X.val} hs ⟨X.val, Finset.mem_singleton_self _⟩
    have hnat : a ∈ natural F := by
      intro X Y f x
      let s : Finset C := {X, Y}
      have hX : X ∈ s := by simp [s]
      have hY : Y ∈ s := by simp [s]
      obtain ⟨a', ha', he⟩ := (b.val s).property
      have heX : a' X = a X := by
        exact (congrFun he ⟨X, hX⟩).trans (hcoord s ⟨X, hX⟩)
      have heY : a' Y = a Y := by
        exact (congrFun he ⟨Y, hY⟩).trans (hcoord s ⟨Y, hY⟩)
      rw [← heX, ← heY]
      exact ha' f x
    refine ⟨⟨a, hnat⟩, ?_⟩
    apply Subtype.ext
    funext s
    apply Subtype.ext
    funext X
    exact (hcoord s X).symm

theorem OMA.solution : type_of% @OMA.S_mo_451068.main := by
  intro C _ F hF
  let (X : C) : FiniteDimensional ℂ (F.obj X) := hF X
  constructor
  · intro s
    exact Module.Finite.of_injective (image F s).val.toLinearMap Subtype.val_injective
  · exact ⟨AlgEquiv.ofBijective (compare F) (comparison_bijective F), fun _ _ _ => rfl⟩
