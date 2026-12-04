import OMAStatements.S_mo_270904

open OMA.S_mo_270904
open CategoryTheory

universe u

lemma mo270904_not_locallySmall :
    ¬ LocallySmall.{u} (SingleObj (FreeGroup (Type u))) := by
  intro h
  let x := SingleObj.star (FreeGroup (Type u))
  letI : Small.{u} (FreeGroup (Type u)) :=
    @LocallySmall.hom_small _ _ h x x
  exact not_small_type.{u, 0}
    (small_of_injective (FreeGroup.of_injective (α := Type u)))

theorem OMA.solution : type_of% @OMA.S_mo_270904.main := by
  refine ⟨SingleObj (FreeGroup (Type _)), SingleObj.category _,
    mo270904_not_locallySmall, ?_⟩
  refine ⟨(Functor.const _).obj (PUnit : Type _), ?_⟩
  constructor
  intros
  infer_instance
