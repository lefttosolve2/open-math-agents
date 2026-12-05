import OMAStatements.S_mo_307462
import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite

lemma OMA.end_triv307462 (k : Discrete Bool)
    (α : (evaluation (Discrete Bool) Type).obj k ⟶ (evaluation (Discrete Bool) Type).obj k) :
    α = 𝟙 _ := by
  apply NatTrans.ext
  funext X
  apply ConcreteCategory.hom_ext
  intro x
  have h1 : (coyonedaEquiv.symm x : coyoneda.obj (op k) ⟶ X).app k (𝟙 k) = x := by
    rw [← coyonedaEquiv_apply]
    exact Equiv.apply_symm_apply _ _
  have h2 : α.app (coyoneda.obj (op k)) (𝟙 k) = 𝟙 k :=
    @Subsingleton.elim (k ⟶ k) inferInstance _ _
  have h3 := NatTrans.naturality_apply α (coyonedaEquiv.symm x : coyoneda.obj (op k) ⟶ X) (𝟙 k)
  calc α.app X x
      = α.app X ((coyonedaEquiv.symm x : coyoneda.obj (op k) ⟶ X).app k (𝟙 k)) := by rw [h1]
    _ = (coyonedaEquiv.symm x : coyoneda.obj (op k) ⟶ X).app k
          (α.app (coyoneda.obj (op k)) (𝟙 k)) := h3
    _ = (coyonedaEquiv.symm x : coyoneda.obj (op k) ⟶ X).app k (𝟙 k) := by rw [h2]
    _ = x := h1

theorem OMA.solution : type_of% @OMA.S_mo_307462.main := by
  refine ⟨Discrete Bool ⥤ Type, inferInstance, (evaluation (Discrete Bool) Type).obj ⟨true⟩,
    (evaluation (Discrete Bool) Type).obj ⟨false⟩, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · have u1 : Unique (End ((evaluation (Discrete Bool) Type).obj ⟨true⟩)) :=
      ⟨⟨𝟙 _⟩, fun α => OMA.end_triv307462 _ α⟩
    have u2 : Unique (End ((evaluation (Discrete Bool) Type).obj ⟨false⟩)) :=
      ⟨⟨𝟙 _⟩, fun α => OMA.end_triv307462 _ α⟩
    exact ⟨MulEquiv.ofUnique⟩
  · refine ⟨fun e => ?_⟩
    have y : ((⟨true⟩ : Discrete Bool) ⟶ ⟨false⟩) :=
      e.hom.app (coyoneda.obj (op (⟨true⟩ : Discrete Bool))) (𝟙 (⟨true⟩ : Discrete Bool))
    have h : true = false := Discrete.eq_of_hom y
    exact absurd h (by decide)
