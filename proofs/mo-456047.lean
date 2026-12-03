import OMAStatements.S_mo_456047
import Mathlib

open CategoryTheory CategoryTheory.Limits Topology OMA.S_mo_456047

universe u

private lemma smallObj (X : LindelofHausdorff.{u} 3) : Cardinal.mk X.obj < 3 := by
  haveI : T2Space X.obj := X.property.2
  by_contra! h
  have he : Cardinal.mk (ULift.{u} (Fin 3)) ≤ Cardinal.mk X.obj := by simpa using h
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp he
  let U (i : ULift.{u} (Fin 3)) : Set X.obj := (e '' ({i}ᶜ : Set (ULift.{u} (Fin 3))))ᶜ
  have ho (i) : IsOpen (U i) := (Set.toFinite _).image e |>.isClosed |>.isOpen_compl
  have hc : Set.univ ⊆ ⋃ i, U i := by
    intro x _
    by_cases hx : ∃ j, e j = x
    · obtain ⟨j,rfl⟩ := hx
      exact Set.mem_iUnion.mpr ⟨j, by simpa [U, Set.mem_image, e.injective.eq_iff]⟩
    · exact Set.mem_iUnion.mpr ⟨⟨0⟩, fun ⟨j,_,hj⟩ => hx ⟨j,hj⟩⟩
  obtain ⟨s,hs,hh⟩ := X.property.1 U ho hc
  have hall : s = Set.univ := Set.eq_univ_of_forall fun j => by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hh (Set.mem_univ (e j)))
    obtain ⟨his,hit⟩ := Set.mem_iUnion.mp hi
    by_contra hn
    exact hit ⟨j, fun hj => hn (hj ▸ his), rfl⟩
  simp [hall] at hs

private def twoObj : LindelofHausdorff.{u} 3 := by

  refine ⟨TopCat.of (ULift.{u} Bool), ?_, inferInstance⟩
  intro ι U _ hc
  choose f hf using fun b : ULift.{u} Bool => Set.mem_iUnion.mp (hc (Set.mem_univ b))
  refine ⟨Set.range f, lt_of_le_of_lt (Cardinal.mk_range_le (f := f)) (by norm_num [Cardinal.mk_fintype]), ?_⟩
  intro b _
  exact Set.mem_iUnion.mpr ⟨f b, Set.mem_iUnion.mpr ⟨⟨b,rfl⟩,hf b⟩⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456047.main) := by
  intro H
  haveI : HasColimits (LindelofHausdorff 3)ᵒᵖ := (H 3).2.1
  haveI : HasLimits (LindelofHausdorff 3) := hasLimits_of_hasColimits_op
  let P := Limits.prod twoObj twoObj
  let c (b : Bool) : twoObj ⟶ twoObj := ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const _ (ULift.up b)))
  let f (p : ULift (Bool × Bool)) := (Limits.prod.lift (c p.down.1) (c p.down.2)).hom ⟨false⟩
  have hf : Function.Injective f := by
    rintro ⟨a⟩ ⟨b⟩ h
    congr 1
    apply Prod.ext
    · have hh := congrArg (fun x => (Limits.prod.fst : P ⟶ twoObj).hom x) h
      change ((Limits.prod.lift (c a.1) (c a.2) ≫ Limits.prod.fst).hom ⟨false⟩) = ((Limits.prod.lift (c b.1) (c b.2) ≫ Limits.prod.fst).hom ⟨false⟩) at hh
      simp only [Limits.prod.lift_fst] at hh
      exact congrArg ULift.down hh
    · have hh := congrArg (fun x => (Limits.prod.snd : P ⟶ twoObj).hom x) h
      change ((Limits.prod.lift (c a.1) (c a.2) ≫ Limits.prod.snd).hom ⟨false⟩) = ((Limits.prod.lift (c b.1) (c b.2) ≫ Limits.prod.snd).hom ⟨false⟩) at hh
      simp only [Limits.prod.lift_snd] at hh
      exact congrArg ULift.down hh
  have := lt_of_le_of_lt (Cardinal.mk_le_of_injective hf) (smallObj P)
  norm_num at this
