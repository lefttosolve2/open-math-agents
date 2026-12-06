import OMAStatements.S_mo_73171

open Set Filter TopologicalSpace
open scoped OnePoint Topology

namespace MO73171Plank

abbrev D := WithDiscreteTopology (Set ℕ)
abbrev Y := OnePoint D × OnePoint ℕ

def axes : Set Y := {p | p.1 = ∞ ∨ p.2 = ∞}

abbrev X := ↥axes

theorem isClosed_axes : IsClosed axes :=
  (OnePoint.isClosed_infty.preimage continuous_fst).union
    (OnePoint.isClosed_infty.preimage continuous_snd)

instance : CompactSpace X :=
  isCompact_iff_compactSpace.mp isClosed_axes.isCompact

theorem closedEmbedding_axes : Topology.IsClosedEmbedding (fun p : X => p.val) :=
  isClosed_axes.isClosedEmbedding_subtypeVal

def A : Opens X :=
  ⟨{p | p.val.1 ≠ ∞},
    OnePoint.isClosed_infty.isOpen_compl.preimage
      (continuous_fst.comp continuous_subtype_val)⟩

def B : Opens X :=
  ⟨{p | p.val.2 ≠ ∞},
    OnePoint.isClosed_infty.isOpen_compl.preimage
      (continuous_snd.comp continuous_subtype_val)⟩

theorem disjoint_AB : Disjoint A B := by
  apply Opens.coe_disjoint.mp
  rw [Set.disjoint_left]
  intro p hA hB
  rcases p.property with h | h
  · exact hA h
  · exact hB h

private theorem D_uncountable : Uncountable D := by
  have h : Uncountable (Set ℕ) :=
    uncountable_iff_forall_not_surjective.mpr Function.cantor_surjective
  exact (WithTopology.equiv (Set ℕ) ⊥).uncountable_iff.mpr h

private theorem bad_finite {T : Type*} [TopologicalSpace T] [DiscreteTopology T]
    {W : Set (OnePoint T)} (hW : IsOpen W) (hInf : ∞ ∈ W) :
    {a : T | (a : OnePoint T) ∉ W}.Finite := by
  rcases OnePoint.hasBasis_nhds_infty.mem_iff.mp (hW.mem_nhds hInf) with ⟨K, hK, hKW⟩
  apply (isCompact_iff_finite.mp hK.2).subset
  intro a ha
  by_contra haK
  exact ha (hKW (Or.inl ⟨a, haK, rfl⟩))

theorem neighborhoods_intersect (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V)
    (hA : Subtype.val '' (A : Set X) ⊆ U)
    (hB : Subtype.val '' (B : Set X) ⊆ V) : ¬ Disjoint U V := by
  classical
  let Bad (n : ℕ) : Set D := {d | ((d : OnePoint D), (n : OnePoint ℕ)) ∉ V}
  have hBad (n : ℕ) : (Bad n).Finite := by
    let slice : OnePoint D → Y := fun d => (d, (n : OnePoint ℕ))
    have hs : IsOpen (slice ⁻¹' V) := hV.preimage (continuous_id.prodMk continuous_const)
    have hm : (∞ : OnePoint D) ∈ slice ⁻¹' V := by
      exact hB ⟨⟨slice ∞, Or.inl rfl⟩, OnePoint.coe_ne_infty n, rfl⟩
    exact bad_finite hs hm
  let _ : Uncountable D := D_uncountable
  have hproper : (⋃ n, Bad n) ≠ (univ : Set D) := by
    intro heq
    apply Set.not_countable_univ (α := D)
    rw [← heq]
    exact Set.countable_iUnion (fun n => (hBad n).countable)
  obtain ⟨d, hd⟩ : ∃ d, d ∉ ⋃ n, Bad n := by
    by_contra! h
    exact hproper (Set.eq_univ_of_forall h)
  let slice : OnePoint ℕ → Y := fun n => ((d : OnePoint D), n)
  have hs : IsOpen (slice ⁻¹' U) := hU.preimage (continuous_const.prodMk continuous_id)
  have hm : (∞ : OnePoint ℕ) ∈ slice ⁻¹' U := by
    exact hA ⟨⟨slice ∞, Or.inr rfl⟩, OnePoint.coe_ne_infty d, rfl⟩
  obtain ⟨n, hn⟩ := (bad_finite hs hm).exists_notMem
  have hnU : ((d : OnePoint D), (n : OnePoint ℕ)) ∈ U := by
    simpa only [Set.mem_ofPred_eq, Set.mem_preimage, not_not, slice] using hn
  have hnV : ((d : OnePoint D), (n : OnePoint ℕ)) ∈ V := by
    by_contra hnV
    exact hd (Set.mem_iUnion_of_mem n hnV)
  exact fun hUV => Set.disjoint_left.mp hUV hnU hnV

end MO73171Plank

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry

namespace MO73171

universe u

variable {X Y : TopCat.{u}}

noncomputable abbrev germPresheaf (f : X ⟶ Y) (T : TopCat.{u}) : X.Presheaf (Type u) :=
  (TopCat.Presheaf.pullback (Type u) f).obj (TopCat.presheafToTop Y T)

noncomputable def ofSection (f : X ⟶ Y) (T : TopCat.{u}) {U : Opens X} {V : Opens Y}
    (h : U ≤ (Opens.map f).obj V) (s : (Opens.toTopCat Y).obj V ⟶ T) :
    (germPresheaf f T).obj (op U) :=
  ((germPresheaf f T).map (homOfLE h).op)
    (((TopCat.Presheaf.pullbackPushforwardAdjunction (Type u) f).unit.app
      (TopCat.presheafToTop Y T)).app (op V) s)

theorem exists_rep (f : X ⟶ Y) (T : TopCat.{u}) (U : Opens X)
    (s : (germPresheaf f T).obj (op U)) :
    ∃ (V : Opens Y) (h : U ≤ (Opens.map f).obj V)
      (g : (Opens.toTopCat Y).obj V ⟶ T), ofSection f T h g = s := by
  obtain ⟨⟨⟨V⟩, ⟨⟩, ⟨b⟩⟩, g, hg⟩ := Types.jointly_surjective_of_isColimit
    ((Opens.map f).op.isPointwiseLeftKanExtensionLeftKanExtensionUnit
      (TopCat.presheafToTop Y T) (op U)) s
  refine ⟨V, leOfHom b, g, ?_⟩
  simpa [ofSection, Functor.LeftExtension.coconeAt,
    TopCat.Presheaf.pullbackPushforwardAdjunction, Functor.lanAdjunction_unit] using! hg

private def stalkEvalCocone (Y T : TopCat.{u}) (y : Y) :
    Cocone ((OpenNhds.inclusion y).op ⋙ TopCat.presheafToTop Y T) where
  pt := T
  ι :=
    { app := fun U => ↾fun g =>
        (show (Opens.toTopCat Y).obj U.unop.1 ⟶ T from g) ⟨y, U.unop.2⟩
      naturality := fun _ _ _ => rfl }

noncomputable def stalkEval (Y T : TopCat.{u}) (y : Y) :
    (TopCat.presheafToTop Y T).stalk y ⟶ T :=
  colimit.desc _ (stalkEvalCocone Y T y)

@[simp]
theorem stalkEval_germ (T : TopCat.{u}) (V : Opens Y) (y : Y) (hy : y ∈ V)
    (g : (Opens.toTopCat Y).obj V ⟶ T) :
    stalkEval Y T y ((TopCat.presheafToTop Y T).germ V y hy g) = g ⟨y, hy⟩ := by
  exact types_congr_hom (colimit.ι_desc (stalkEvalCocone Y T y) (op ⟨V, hy⟩)) g

noncomputable def evalSection (f : X ⟶ Y) (T : TopCat.{u}) (U : Opens X) (x : U)
    (s : (germPresheaf f T).obj (op U)) : T :=
  stalkEval Y T (f x) (TopCat.Presheaf.germToPullbackStalk (Type u) f
    (TopCat.presheafToTop Y T) U x x.2 s)

@[simp]
theorem eval_ofSection (f : X ⟶ Y) (T : TopCat.{u}) {U : Opens X} {V : Opens Y}
    (h : U ≤ (Opens.map f).obj V) (x : U) (g : (Opens.toTopCat Y).obj V ⟶ T) :
    evalSection f T U x (ofSection f T h g) = g ⟨f x, h x.2⟩ := by
  have eq := TopCat.Presheaf.pullbackPushforwardAdjunction_unit_pullback_map_germToPullbackStalk
    (Type u) f (TopCat.presheafToTop Y T) U (x : X) x.2 V h
  have heval : TopCat.Presheaf.germToPullbackStalk (Type u) f
      (TopCat.presheafToTop Y T) U x x.2 (ofSection f T h g) =
      (TopCat.presheafToTop Y T).germ V (f x) (h x.2) g :=
    types_congr_hom eq g
  exact (congrArg (fun t => stalkEval Y T (f x) t) heval).trans
    (stalkEval_germ T V (f x) (h x.2) g)

@[simp]
theorem restrict_ofSection (f : X ⟶ Y) (T : TopCat.{u}) {U W : Opens X} {V : Opens Y}
    (hUW : U ≤ W) (hWV : W ≤ (Opens.map f).obj V) (g : (Opens.toTopCat Y).obj V ⟶ T) :
    (germPresheaf f T).map (homOfLE hUW).op (ofSection f T hWV g) =
      ofSection f T (hUW.trans hWV) g := by
  unfold ofSection
  rw [show (homOfLE (hUW.trans hWV)).op =
    (homOfLE hWV).op ≫ (homOfLE hUW).op from Subsingleton.elim _ _, Functor.map_comp]
  rfl

@[simp]
theorem eval_restrict (f : X ⟶ Y) (T : TopCat.{u}) {U W : Opens X} (h : U ≤ W) (x : U)
    (s : (germPresheaf f T).obj (op W)) :
    evalSection f T U x ((germPresheaf f T).map (homOfLE h).op s) =
      evalSection f T W ⟨x, h x.2⟩ s := by
  obtain ⟨V, hV, g, rfl⟩ := exists_rep f T W s
  simp only [restrict_ofSection, eval_ofSection]

theorem germ_bot_subsingleton (f : X ⟶ Y) (T : TopCat.{u}) :
    Subsingleton ((germPresheaf f T).obj (op (⊥ : Opens X))) := by
  have h : IsOpen (f '' ((⊥ : Opens X) : Set X)) := by simp
  let e := TopCat.Presheaf.pullbackObjObjOfImageOpen f (TopCat.presheafToTop Y T) ⊥ h
  refine ⟨fun a b => e.toEquiv.injective ?_⟩
  let V : Opens Y := ⟨f '' ((⊥ : Opens X) : Set X), h⟩
  let ga : (Opens.toTopCat Y).obj V ⟶ T := e.hom a
  let gb : (Opens.toTopCat Y).obj V ⟶ T := e.hom b
  change ga = gb
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  have hx : x.val ∈ f '' ((⊥ : Opens X) : Set X) := x.property
  exfalso
  simpa using hx

end MO73171

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace MO73171

noncomputable section

private instance neighborhoodsFiltered {X Y : TopCat} (f : X ⟶ Y) (U : Opens X) :
    IsFiltered (CostructuredArrow (Opens.map f).op (op U)) where
  nonempty := ⟨CostructuredArrow.mk (Y := op (⊤ : Opens Y)) (T := op U) (S := (Opens.map f).op)
    (homOfLE (show U ≤ (Opens.map f).obj ⊤ by simp)).op⟩
  cocone_objs j k := by
    let V : Opens Y := j.left.unop ⊓ k.left.unop
    have hV : U ≤ (Opens.map f).obj V := by
      intro x hx
      exact ⟨j.hom.unop.le hx, k.hom.unop.le hx⟩
    let l : CostructuredArrow (Opens.map f).op (op U) :=
      CostructuredArrow.mk (homOfLE hV).op
    refine ⟨l, CostructuredArrow.homMk ?_, CostructuredArrow.homMk ?_, trivial⟩
    · exact (homOfLE (show V ≤ j.left.unop from inf_le_left)).op
    · exact (homOfLE (show V ≤ k.left.unop from inf_le_right)).op
  cocone_maps i j a b := by
    refine ⟨j, 𝟙 _, ?_⟩
    apply CostructuredArrow.hom_ext
    exact Subsingleton.elim _ _

private def additiveGroupOfRing : CommRingCat.{0} ⥤ AddCommGrpCat.{0} where
  obj R := AddCommGrpCat.of R
  map a := AddCommGrpCat.ofHom a.hom.toAddMonoidHom
  map_id R := by ext; rfl
  map_comp a b := by ext; rfl

private def additiveFunctions (X : TopCat) : X.Presheaf AddCommGrpCat :=
  X.presheafToTopCommRing (TopCommRingCat.of ℤ) ⋙ additiveGroupOfRing

private theorem additiveFunctions_isSheaf (X : TopCat) : (additiveFunctions X).IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat) _).2
  exact (X.sheafToTop (TopCat.of ℤ)).property

private def germAdditiveIso {X Y : TopCat} (f : X ⟶ Y) :
    ((TopCat.Presheaf.pullback AddCommGrpCat f).obj (additiveFunctions Y)) ⋙
      forget AddCommGrpCat ≅
    (TopCat.Presheaf.pullback (Type _) f).obj (Y.presheafToTop (TopCat.of ℤ)) := by
  let L := (Opens.map f).op
  let F := additiveFunctions Y
  let G := forget AddCommGrpCat
  letI : G.PreservesPointwiseLeftKanExtension F L := fun c => by
    let : IsFiltered (CostructuredArrow L c) := neighborhoodsFiltered f c.unop
    infer_instance
  exact G.leftKanExtensionCompIsoOfPreserves F L

end

end MO73171

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace MO73171

noncomputable section

private def twoOpens {X : TopCat} (A B : Opens X) : Bool → Opens X
  | false => A
  | true => B

private def twoValues : Bool → ℤ
  | false => 0
  | true => 1

theorem not_sheaf_of_not_separated {X Y : TopCat} (f : X ⟶ Y)
    (A B : Opens X) (hAB : Disjoint A B)
    (hns : ∀ U V : Set Y, IsOpen U → IsOpen V →
      f '' (A : Set X) ⊆ U → f '' (B : Set X) ⊆ V → ¬ Disjoint U V) :
    ¬ (germPresheaf f (TopCat.of ℤ)).IsSheaf := by
  let T := TopCat.of ℤ
  let P := germPresheaf f T
  let W := twoOpens A B
  let sf (i : Bool) : P.obj (op (W i)) :=
    ofSection f T (V := ⊤) (by simp) (TopCat.const (twoValues i : T))
  intro hsheaf
  have hcompatible : P.IsCompatible W sf := by
    intro i j
    cases i <;> cases j
    · congr 1
    · have hb : W false ⊓ W true = ⊥ := hAB.eq_bot
      have hs : Subsingleton (P.obj (op (W false ⊓ W true))) := by
        rw [hb]
        exact germ_bot_subsingleton f T
      exact Subsingleton.elim _ _
    · have hb : W true ⊓ W false = ⊥ := hAB.symm.eq_bot
      have hs : Subsingleton (P.obj (op (W true ⊓ W false))) := by
        rw [hb]
        exact germ_bot_subsingleton f T
      exact Subsingleton.elim _ _
    · congr 1
  obtain ⟨s, hs, -⟩ := hsheaf.isSheafUniqueGluing_types sf hcompatible
  obtain ⟨N, hN, g, hrep⟩ := exists_rep f T (iSup W) s
  have hg (i : Bool) (x : X) (hx : x ∈ W i) :
      g ⟨f x, hN ((le_iSup W i) hx)⟩ = (twoValues i : T) := by
    have hval := congrArg (evalSection f T (W i) ⟨x, hx⟩) (hs i)
    change evalSection f T (W i) ⟨x, hx⟩
        ((germPresheaf f T).map (homOfLE (le_iSup W i)).op s) =
        evalSection f T (W i) ⟨x, hx⟩
          (ofSection f T (V := ⊤) (by simp) (TopCat.const (twoValues i : T))) at hval
    rw [← hrep, eval_restrict] at hval
    have hleft := eval_ofSection f T hN ⟨x, (le_iSup W i) hx⟩ g
    have hright := eval_ofSection f T (V := ⊤) (by simp : W i ≤ (Opens.map f).obj ⊤)
      ⟨x, hx⟩ (TopCat.const (twoValues i : T))
    exact hleft.symm.trans (hval.trans hright)
  let S (v : T) : Set N := g ⁻¹' {v}
  have hsopen (v : T) : IsOpen (S v) :=
    g.hom.continuous.isOpen_preimage _ (isOpen_discrete _)
  refine hns _ _ (N.2.isOpenMap_subtype_val _ (hsopen (0 : ℤ)))
    (N.2.isOpenMap_subtype_val _ (hsopen (1 : ℤ))) ?_ ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨f x, hN ((le_iSup W false) hx)⟩, hg false x hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨f x, hN ((le_iSup W true) hx)⟩, hg true x hx, rfl⟩
  · refine Set.disjoint_left.mpr ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
    have he : v = u := Subtype.ext huv
    change g u = (0 : ℤ) at hu
    change g v = (1 : ℤ) at hv
    rw [he, hu] at hv
    exact zero_ne_one hv

end

end MO73171

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_73171.main := by
  let X := TopCat.of MO73171Plank.X
  let Y := TopCat.of MO73171Plank.Y
  let f : X ⟶ Y := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let F : Y.Sheaf AddCommGrpCat :=
    ⟨MO73171.additiveFunctions Y, MO73171.additiveFunctions_isSheaf Y⟩
  refine ⟨X, Y, f, F, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, MO73171Plank.closedEmbedding_axes, ?_⟩
  intro h
  have htypes := (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat) _).1 h
  exact MO73171.not_sheaf_of_not_separated f MO73171Plank.A MO73171Plank.B
    MO73171Plank.disjoint_AB MO73171Plank.neighborhoods_intersect
    (TopCat.Presheaf.isSheaf_of_iso (MO73171.germAdditiveIso f) htypes)
