import OMAStatements.S_mo_319153

open CategoryTheory CategoryTheory.Limits

namespace SingularCounterexample

open Topology Set Opposite Simplicial

/-- The disjoint union of the two closed halves of the unit interval. -/
abbrev Halves :=
  {x : unitInterval // (x : ℝ) ≤ 1 / 2} ⊕ {x : unitInterval // 1 / 2 ≤ (x : ℝ)}

def glue : TopCat.of Halves ⟶ TopCat.of unitInterval :=
  TopCat.ofHom ⟨Sum.elim Subtype.val Subtype.val,
    continuous_sumElim.mpr ⟨continuous_subtype_val, continuous_subtype_val⟩⟩

lemma glueQuotient : IsQuotientMap glue := by
  have : CompactSpace {x : unitInterval // (x : ℝ) ≤ 1 / 2} :=
    isCompact_iff_compactSpace.mp (isClosed_le continuous_subtype_val continuous_const).isCompact
  have : CompactSpace {x : unitInterval // 1 / 2 ≤ (x : ℝ)} :=
    isCompact_iff_compactSpace.mp (isClosed_le continuous_const continuous_subtype_val).isCompact
  exact glue.hom.continuous.isClosedMap.isQuotientMap glue.hom.continuous (fun x ↦ by
    rcases le_total (x : ℝ) (1 / 2) with h | h
    · exact ⟨Sum.inl ⟨x, h⟩, rfl⟩
    · exact ⟨Sum.inr ⟨x, h⟩, rfl⟩)

abbrev FiberRelation {X Y : TopCat.{0}} (q : X ⟶ Y) :=
  {p : X × X // q p.1 = q p.2}

def left {X Y : TopCat.{0}} (q : X ⟶ Y) : TopCat.of (FiberRelation q) ⟶ X :=
  TopCat.ofHom ⟨fun p ↦ p.val.1, continuous_fst.comp continuous_subtype_val⟩

def right {X Y : TopCat.{0}} (q : X ⟶ Y) : TopCat.of (FiberRelation q) ⟶ X :=
  TopCat.ofHom ⟨fun p ↦ p.val.2, continuous_snd.comp continuous_subtype_val⟩

lemma reflexive {X Y : TopCat.{0}} (q : X ⟶ Y) : IsReflexivePair (left q) (right q) := by
  let s : X ⟶ TopCat.of (FiberRelation q) :=
    TopCat.ofHom ⟨fun x ↦ ⟨(x, x), rfl⟩,
      (continuous_id.prodMk continuous_id).subtype_mk _⟩
  exact IsReflexivePair.mk' s rfl rfl

lemma relationCondition {X Y : TopCat.{0}} (q : X ⟶ Y) : left q ≫ q = right q ≫ q := by
  apply TopCat.hom_ext
  ext p
  exact p.property

noncomputable def quotientCofork {X Y : TopCat.{0}} (q : X ⟶ Y) (hq : IsQuotientMap q) :
    IsColimit (Cofork.ofπ q (relationCondition q)) := by
  let g : ∀ s : Cofork (left q) (right q), Y → s.pt :=
    fun s y ↦ s.π (Function.surjInv hq.surjective y)
  have hg (s : Cofork (left q) (right q)) (x : X) : g s (q x) = s.π x := by
    exact ConcreteCategory.congr_hom s.condition
      (⟨(Function.surjInv hq.surjective (q x), x), Function.surjInv_eq hq.surjective _⟩ :
        FiberRelation q)
  let lift (s : Cofork (left q) (right q)) : Y ⟶ s.pt :=
    TopCat.ofHom ⟨g s, hq.continuous_iff.mpr (by
      have he : g s ∘ q = s.π := funext (hg s)
      rw [he]
      exact s.π.hom.continuous)⟩
  refine Cofork.IsColimit.mk _ lift ?_ ?_
  · intro s
    apply TopCat.hom_ext
    ext x
    exact hg s x
  · intro s m hm
    apply TopCat.hom_ext
    ext y
    obtain ⟨x, rfl⟩ := hq.surjective y
    exact (ConcreteCategory.congr_hom hm x).trans (hg s x).symm

lemma noLift (f : C(unitInterval, Halves)) : ¬ ∀ x, glue (f x) = x := by
  intro h
  have hr : _root_.IsPreconnected (range f) := isPreconnected_range f.continuous
  cases hzero : f 0 with
  | inl a =>
    have hsub : range f ⊆ range (Sum.inl : _ → Halves) :=
      hr.subset_isClopen isClopen_range_inl ⟨f 0, mem_range_self _, a, hzero.symm⟩
    obtain ⟨b, hb⟩ := hsub (mem_range_self (f := f) 1)
    have hbad := b.property
    have he : b.val = (1 : unitInterval) := calc
      b.val = glue (.inl b) := rfl
      _ = 1 := by rw [hb, h 1]
    rw [he] at hbad
    norm_num at hbad
  | inr a =>
    have hsub : range f ⊆ range (Sum.inr : _ → Halves) :=
      hr.subset_isClopen isClopen_range_inr ⟨f 0, mem_range_self _, a, hzero.symm⟩
    obtain ⟨b, hb⟩ := hsub (mem_range_self (f := f) 0)
    have hbad := b.property
    have he : b.val = (0 : unitInterval) := calc
      b.val = glue (.inr b) := rfl
      _ = 0 := by rw [hb, h 0]
    rw [he] at hbad
    norm_num at hbad

lemma singularNotEpi : ¬ Epi (TopCat.toSSet.map glue) := by
  intro h
  have hs := ((NatTrans.epi_iff_epi_app _).mp h) (op ⦋1⦌)
  have hsurj := (epi_iff_surjective _).mp hs
  let e : stdSimplex ℝ (Fin 2) ≃ₜ unitInterval := stdSimplexHomeomorphUnitInterval
  let i := (TopCat.of unitInterval).toSSetObjEquiv (op ⦋1⦌)
  obtain ⟨g, hg⟩ := hsurj (i.symm ⟨e, e.continuous⟩)
  let f := (TopCat.of Halves).toSSetObjEquiv (op ⦋1⦌) g
  apply noLift (f.comp ⟨e.symm, e.symm.continuous⟩)
  intro x
  have hh := congrArg (fun a ↦ i a (e.symm x)) hg
  change glue (f (e.symm x)) = i (i.symm ⟨e, e.continuous⟩) (e.symm x) at hh
  simpa [i, e] using hh

end SingularCounterexample

open SingularCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319153.main) := by
  intro h
  have := h _ _ (left glue) (right glue) (reflexive glue)
  exact singularNotEpi (epi_of_isColimit_cofork
    (isColimitCoforkMapOfIsColimit TopCat.toSSet (relationCondition glue)
      (quotientCofork glue glueQuotient)))
