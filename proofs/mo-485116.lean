import OMAStatements.S_mo_485116

namespace OMA.S_mo_485116

open Bundle CategoryTheory Opposite TopologicalSpace TopologicalSpace.Opens Set
open scoped Manifold ContDiff

noncomputable section

variable {B F EB EF HB HF : Type} [TopologicalSpace B] [TopologicalSpace F]
    [TopologicalSpace HB] [TopologicalSpace HF] [NormedAddCommGroup EB]
    [NormedSpace ℝ EB] [NormedAddCommGroup EF] [NormedSpace ℝ EF]
    [ChartedSpace HB B] [ChartedSpace HF F]
    (IB : ModelWithCorners ℝ EB HB) (IF : ModelWithCorners ℝ EF HF)

@[simp] lemma res_refl (S : PlainSheaf B) (U : Opens B) (s : SSec S U) :
    res S (le_refl U) s = s := by
  unfold res
  rw [show (homOfLE (le_refl U)).op = 𝟙 (op U) by rfl]
  exact ConcreteCategory.congr_hom (S.presheaf.map_id (op U)) s

lemma res_comp (S : PlainSheaf B) {U V W : Opens B} (hv : V ≤ U) (hw : W ≤ V)
    (s : SSec S U) :
    res S hw (res S hv s) = res S (hw.trans hv) s := by
  unfold res
  rw [show (homOfLE (hw.trans hv)).op = (homOfLE hv).op ≫ (homOfLE hw).op by rfl,
    Functor.map_comp]
  rfl

@[simp] lemma constV_apply (U : Opens B) (v : F) (x : U) :
    constV IB IF U v x = v := rfl

@[simp] lemma restrictV_apply {U V : Opens B} (h : V ≤ U) (f : CV (F := F) IB IF U) (x : V) :
    restrictV IB IF h f x = f (Set.inclusion h x) := rfl

variable {IB IF}

variable {S : PlainSheaf B} (L : LocalCoordinates (F := F) S IB IF)

lemma change_self (hp : PointwiseCompatible L) (i : L.Index) {x : B} (hx : x ∈ L.U i) (a : F) :
    chartChange L i i x a = a := by
  let s := (L.chart i (L.U i) (le_refl _)).symm (constV IB IF _ a)
  have h := hp i i (L.U i) (le_refl _) (le_refl _) s ⟨x,hx⟩
  simpa only [s, Equiv.apply_symm_apply, constV_apply] using h.symm

lemma change_comp (hp : PointwiseCompatible L) (i j k : L.Index) {x : B}
    (hx : x ∈ ((L.U i : Set B) ∩ L.U j ∩ L.U k)) (a : F) :
    chartChange L j k x (chartChange L i j x a) = chartChange L i k x a := by
  let V := (L.U i ⊓ L.U j) ⊓ L.U k
  have hi : V ≤ L.U i := inf_le_left.trans inf_le_left
  have hj : V ≤ L.U j := inf_le_left.trans inf_le_right
  have hk : V ≤ L.U k := inf_le_right
  let s := (L.chart i V hi).symm (constV IB IF V a)
  let z : V := ⟨x,hx⟩
  have hij := hp i j V hi hj s z
  have hik := hp i k V hi hk s z
  have hjk := hp j k V hj hk s z
  rw [hij] at hjk
  simpa only [s, Equiv.apply_symm_apply, constV_apply] using hjk.symm.trans hik

def indexAt (x : B) : L.Index := (L.cover x).choose
lemma mem_indexAt (x : B) : x ∈ L.U (indexAt L x) := (L.cover x).choose_spec

abbrev core (hp : PointwiseCompatible L) (hs : SmoothChanges L) :
    FiberBundleCore L.Index B F where
  baseSet i := L.U i
  isOpen_baseSet i := (L.U i).isOpen
  indexAt := indexAt L
  mem_baseSet_at := mem_indexAt L
  coordChange := chartChange L
  coordChange_self i x hx v := change_self L hp i (x := x) hx v
  continuousOn_coordChange i j := (hs i j).continuousOn
  coordChange_comp i j k x hx v := change_comp L hp i j k (x := x) hx v


section Bundle
variable {ι : Type} (Z : FiberBundleCore ι B F)

def goodChanges (IB : ModelWithCorners ℝ EB HB) (IF : ModelWithCorners ℝ EF HF) : Prop :=
  ∀ i j, ContMDiffOn (IB.prod IF) IF ∞ (fun p : B × F ↦ Z.coordChange i j p.1 p.2)
    ((Z.baseSet i ∩ Z.baseSet j) ×ˢ univ)

abbrev chartOpen (i : ι) : Opens B := ⟨Z.baseSet i, Z.isOpen_baseSet i⟩

def fiberCoord (i : ι) (x : B) (v : Z.Fiber x) : F :=
  (Z.localTriv i ⟨x,v⟩).2

lemma fiberCoord_def (i : ι) (x : B) (v : Z.Fiber x) :
    fiberCoord Z i x v = Z.coordChange (Z.indexAt x) i x v := rfl

lemma fiberCoord_change (i j : ι) (x : B) (hi : x ∈ chartOpen Z i) (hj : x ∈ chartOpen Z j)
    (v : Z.Fiber x) :
    Z.coordChange i j x (fiberCoord Z i x v) = fiberCoord Z j x v :=
  Z.coordChange_comp _ _ _ x ⟨⟨Z.mem_baseSet_at x,hi⟩,hj⟩ v

abbrev FiberSec (IB : ModelWithCorners ℝ EB HB) (IF : ModelWithCorners ℝ EF HF)
    (U : Opens B) :=
  {s : ∀ x : U, Z.Fiber x.1 //
    ∀ (i : ι) (V : Opens B) (hV : V ≤ U), V ≤ chartOpen Z i →
      ContMDiff IB IF ∞ (fun x : V ↦ fiberCoord Z i x.1 (s ⟨x.1,hV x.2⟩))}

def resB {U V : Opens B} (h : V ≤ U) (s : FiberSec Z IB IF U) : FiberSec Z IB IF V :=
  ⟨fun x ↦ s.1 ⟨x.1,h x.2⟩,fun i W hW hi ↦ s.2 i W (hW.trans h) hi⟩

def coordsB (i : ι) {U V : Opens B} (hV : V ≤ U) (hi : V ≤ chartOpen Z i)
    (s : FiberSec Z IB IF U) : CV (F := F) IB IF V :=
  ⟨fun x ↦ fiberCoord Z i x.1 (s.1 ⟨x.1,hV x.2⟩), s.2 i V hV hi⟩

@[simp] lemma coordsB_eval (i : ι) {U V : Opens B} (hV : V ≤ U) (hi : V ≤ chartOpen Z i)
    (s : FiberSec Z IB IF U) (x : V) :
    coordsB Z i hV hi s x = fiberCoord Z i x.1 (s.1 ⟨x.1,hV x.2⟩) := rfl

def fromCoords (hz : goodChanges Z IB IF) (i : ι) {U : Opens B} (hi : U ≤ chartOpen Z i)
    (f : CV (F := F) IB IF U) : FiberSec Z IB IF U := by
  refine ⟨fun x ↦ Z.coordChange i (Z.indexAt x.1) x.1 (f x),?_⟩
  intro j V hV hj
  have eq : (fun x : V ↦ fiberCoord Z j x.1 (Z.coordChange i (Z.indexAt x.1) x.1 (f ⟨x.1,hV x.2⟩))) =
      fun x : V ↦ Z.coordChange i j x.1 (f ⟨x.1,hV x.2⟩) := by
    funext x
    exact Z.coordChange_comp _ _ _ x.1 ⟨⟨hi (hV x.2),Z.mem_baseSet_at _⟩,hj x.2⟩ _
  rw [eq]
  have hf : ContMDiff IB IF ∞ (fun x : V ↦ f ⟨x.1,hV x.2⟩) :=
    f.contMDiff.comp (contMDiff_inclusion hV)
  have hparam : ContMDiff IB (IB.prod IF) ∞ (fun x : V ↦ (x.1,f ⟨x.1,hV x.2⟩)) :=
    (contMDiff_subtype_val : ContMDiff IB IB ∞ ((↑) : V → B)).prodMk hf
  exact (hz i j).comp_contMDiff hparam (fun x ↦ ⟨⟨hi (hV x.2),hj x.2⟩,trivial⟩)

def localEquiv (hz : goodChanges Z IB IF) (i : ι) {U : Opens B} (hi : U ≤ chartOpen Z i) :
    FiberSec Z IB IF U ≃ CV (F := F) IB IF U where
  toFun := coordsB Z i (le_refl U) hi
  invFun := fromCoords Z hz i hi
  left_inv s := by
    apply Subtype.ext
    funext x
    let v : F := s.1 x
    change Z.coordChange i (Z.indexAt x.1) x.1 (Z.coordChange (Z.indexAt x.1) i x.1 v) = v
    exact (Z.coordChange_comp _ _ _ x.1 ⟨⟨Z.mem_baseSet_at _,hi x.2⟩,Z.mem_baseSet_at _⟩ v).trans
      (Z.coordChange_self _ _ (Z.mem_baseSet_at _) v)
  right_inv f := by
    ext x
    change Z.coordChange (Z.indexAt x.1) i x.1 (Z.coordChange i (Z.indexAt x.1) x.1 (f x)) = f x
    rw [Z.coordChange_comp _ _ _ x.1 ⟨⟨hi x.2,Z.mem_baseSet_at _⟩,hi x.2⟩,
      Z.coordChange_self _ _ (hi x.2)]

def bundlePresheaf (IB : ModelWithCorners ℝ EB HB) (IF : ModelWithCorners ℝ EF HF) :
    TopCat.Presheaf (Type) (TopCat.of B) where
  obj U := FiberSec Z IB IF (unop U)
  map f := ↾(resB (IB := IB) (IF := IF) Z (leOfHom f.unop))
  map_id _ := by ext s; rfl
  map_comp f g := by ext s; rfl

end Bundle

section FromCoordinates

variable (hp : PointwiseCompatible L) (hs : SmoothChanges L)

lemma core_good : goodChanges (core L hp hs) IB IF := hs

def sectionValue {U : Opens B} (s : SSec S U) (x : U) : F :=
  let i := indexAt L x.1
  L.chart i (U ⊓ L.U i) inf_le_right (res S inf_le_left s) ⟨x.1,⟨x.2,mem_indexAt L x.1⟩⟩

lemma chart_sectionValue (hp : PointwiseCompatible L) {U V : Opens B} (hV : V ≤ U) (j : L.Index) (hj : V ≤ L.U j)
    (s : SSec S U) (x : V) :
    chartChange L (indexAt L x.1) j x.1 (sectionValue L s ⟨x.1,hV x.2⟩) =
      L.chart j V hj (res S hV s) x := by
  let i := indexAt L x.1
  let W := V ⊓ L.U i
  have hi : W ≤ L.U i := inf_le_right
  have hW : W ≤ V := inf_le_left
  have hX : W ≤ U ⊓ L.U i := le_inf (hW.trans hV) hi
  let w : W := ⟨x.1,⟨x.2,mem_indexAt L x.1⟩⟩
  have hi' := congrArg (fun f : CV (F := F) IB IF W ↦ f w)
    (L.natural i (V := U ⊓ L.U i) (W := W) inf_le_right hX (res S inf_le_left s))
  have hj' := congrArg (fun f : CV (F := F) IB IF W ↦ f w) (L.natural j hj hW (res S hV s))
  rw [res_comp] at hi' hj'
  have he := hp i j W hi (hW.trans hj) (res S (hW.trans hV) s) w
  rw [hi', hj'] at he
  exact he.symm

def toBundleSec {U : Opens B} (s : SSec S U) : FiberSec (core L hp hs) IB IF U := by
  refine ⟨(fun x : U ↦ sectionValue (F := F) L s x),?_⟩
  intro i V hV hi
  have he : (fun x : V ↦ fiberCoord (F := F) (core L hp hs) i x.1 (sectionValue (F := F) L s ⟨x.1,hV x.2⟩)) =
      (fun x : V ↦ L.chart i V hi (res S hV s) x) := by
    funext x
    exact chart_sectionValue L hp hV i hi s x
  rw [he]
  exact (L.chart i V hi (res S hV s)).contMDiff

lemma coords_toBundleSec {U V : Opens B} (hV : V ≤ U) (i : L.Index) (hi : V ≤ L.U i)
    (s : SSec S U) :
    coordsB (core L hp hs) i hV hi (toBundleSec L hp hs s) =
      L.chart i V hi (res S hV s) := by
  ext x
  rw [coordsB_eval, fiberCoord_def]
  exact chart_sectionValue L hp hV i hi s x

abbrev coverInside (U : Opens B) (i : L.Index) : Opens B := U ⊓ L.U i

lemma iSup_coverInside (U : Opens B) : iSup (coverInside L U) = U := by
  refine le_antisymm (iSup_le (fun _ ↦ inf_le_left)) ?_
  intro x hx
  obtain ⟨i, hi⟩ := L.cover x
  exact Opens.mem_iSup.2 ⟨i, hx, hi⟩

lemma glueAux (W : L.Index → Opens B) {U : Opens B} (hU : iSup W = U)
    (hw : ∀ i, W i ≤ U) (t : ∀ i, SSec S (W i))
    (hc : S.presheaf.IsCompatible W t) :
    ∃! s : SSec S U, ∀ i, res S (hw i) s = t i := by
  subst U
  exact (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types S.presheaf).1 S.property W t hc

lemma injective_toBundle {U : Opens B} : Function.Injective (toBundleSec L hp hs (U := U)) := by
  intro s t eq
  let W := coverInside L U
  have hw (i : L.Index) : W i ≤ U := inf_le_left
  have hcoord (i : L.Index) :
      res S (hw i) s = res S (hw i) t := by
    apply (L.chart i (W i) inf_le_right).injective
    have e := congrArg (coordsB (IB := IB) (IF := IF) (core L hp hs) i (hw i) inf_le_right) eq
    exact (coords_toBundleSec L hp hs (hw i) i (by exact inf_le_right) s).symm.trans
      (e.trans (coords_toBundleSec L hp hs (hw i) i (by exact inf_le_right) t))
  have hc : S.presheaf.IsCompatible W (fun i ↦ res S (hw i) s) := by
    intro i j
    change res S inf_le_left (res S (hw i) s) = res S inf_le_right (res S (hw j) s)
    rw [res_comp, res_comp]
  obtain ⟨q, _, hq⟩ := glueAux L W (iSup_coverInside L U) hw _ hc
  exact (hq s (fun _ ↦ rfl)).trans (hq t (fun i ↦ (hcoord i).symm)).symm

def localFrom {U : Opens B} (t : FiberSec (core L hp hs) IB IF U) (i : L.Index) :
    SSec S (coverInside L U i) :=
  (L.chart i _ inf_le_right).symm
    (coordsB (core L hp hs) i inf_le_left inf_le_right t)

lemma localFrom_chart {U : Opens B} (t : FiberSec (core L hp hs) IB IF U)
    (i : L.Index) (x : coverInside L U i) :
    L.chart i _ inf_le_right (localFrom L hp hs t i) x =
      fiberCoord (core L hp hs) i x.1 (t.1 ⟨x.1,x.2.1⟩) := by
  unfold localFrom
  rw [Equiv.apply_symm_apply]
  rfl

lemma compatible_localFrom {U : Opens B} (t : FiberSec (core L hp hs) IB IF U) :
    S.presheaf.IsCompatible (coverInside L U) (localFrom L hp hs t) := by
  intro i j
  let V := coverInside L U i ⊓ coverInside L U j
  have hi : V ≤ coverInside L U i := inf_le_left
  have hj : V ≤ coverInside L U j := inf_le_right
  change res S hi (localFrom L hp hs t i) = res S hj (localFrom L hp hs t j)
  apply (L.chart j V (hj.trans inf_le_right)).injective
  ext x
  have eh := hp i j V (hi.trans inf_le_right) (hj.trans inf_le_right)
    (res S hi (localFrom L hp hs t i)) x
  rw [eh, L.natural i inf_le_right hi, L.natural j inf_le_right hj, restrictV_apply, restrictV_apply,
    localFrom_chart, localFrom_chart]
  exact fiberCoord_change (core L hp hs) i j x.1
    ((hi.trans inf_le_right) x.2) ((hj.trans inf_le_right) x.2) _

lemma surjective_toBundle {U : Opens B} : Function.Surjective (toBundleSec L hp hs (U := U)) := by
  intro t
  obtain ⟨s, he, _⟩ := glueAux L (coverInside L U) (iSup_coverInside L U)
    (fun _ ↦ inf_le_left) (localFrom L hp hs t) (compatible_localFrom L hp hs t)
  refine ⟨s, Subtype.ext (funext fun x ↦ ?_)⟩
  let i := indexAt L x.1
  let y : coverInside L U i := ⟨x.1,x.2,mem_indexAt L x.1⟩
  let v : F := t.1 x
  change sectionValue L s x = v
  change L.chart i (coverInside L U i) inf_le_right (res S inf_le_left s) y = v
  rw [he i, localFrom_chart, fiberCoord_def]
  exact (core L hp hs).coordChange_self _ _ (mem_indexAt L x.1) _

lemma natural_toBundle {U V : Opens B} (hV : V ≤ U) (s : SSec S U) :
    resB (core L hp hs) hV (toBundleSec L hp hs s) =
      toBundleSec L hp hs (res S hV s) := by
  apply Subtype.ext
  funext x
  let i := indexAt L x.1
  let y : ↑(V ⊓ L.U i : Opens B) := ⟨x.1, x.2, mem_indexAt L x.1⟩
  have h : (V ⊓ L.U i : Opens B) ≤ U ⊓ L.U i := le_inf (inf_le_left.trans hV) inf_le_right
  have hn := congrArg (fun f : CV (F := F) IB IF (V ⊓ L.U i) ↦ f y)
    (L.natural i inf_le_right h (res S inf_le_left s))
  rw [res_comp] at hn
  change L.chart i _ inf_le_right (res S inf_le_left s) (Set.inclusion h y) =
    L.chart i _ inf_le_right (res S inf_le_left (res S hV s)) y
  rw [res_comp]
  exact hn.symm

def recognize : S.presheaf ≅ bundlePresheaf (core L hp hs) IB IF := by
  let e (U : Opens B) : SSec S U ≃ FiberSec (core L hp hs) IB IF U :=
    Equiv.ofBijective (toBundleSec L hp hs) ⟨injective_toBundle L hp hs, surjective_toBundle L hp hs⟩
  refine NatIso.ofComponents (fun U ↦ (e (unop U)).toIso) ?_
  intro U V f
  ext s
  exact (natural_toBundle L hp hs (leOfHom f.unop) s).symm

end FromCoordinates

section FromBundle

variable {ι : Type} (Z : FiberBundleCore ι B F) (hz : goodChanges Z IB IF)
  (e : S.presheaf ≅ bundlePresheaf Z IB IF)

abbrev bundleCoordinates : LocalCoordinates (F := F) S IB IF where
  Index := ι
  U := chartOpen Z
  chart i V hV := (e.app (op V)).toEquiv.trans (localEquiv Z hz i hV)
  cover x := ⟨Z.indexAt x,Z.mem_baseSet_at x⟩
  natural i V W hV hW s := by
    ext x
    have ee := ConcreteCategory.congr_hom (e.hom.naturality (homOfLE hW).op) s
    exact congrArg (fun t : FiberSec Z IB IF W ↦ fiberCoord Z i x.1 (t.1 x)) ee

lemma bundleCoordinates_eval (i : ι) {V : Opens B} (hi : V ≤ chartOpen Z i)
    (s : SSec S V) (x : V) :
    (bundleCoordinates Z hz e).chart i V hi s x =
      fiberCoord Z i x.1 ((e.hom.app (op V) s).1 x) := rfl

lemma bundleCoordinates_change (i j : ι) {x : B}
    (hx : x ∈ chartOpen Z i ⊓ chartOpen Z j) (v : F) :
    chartChange (bundleCoordinates Z hz e) i j x v = Z.coordChange i j x v := by
  let L' := bundleCoordinates Z hz e
  let V := chartOpen Z i ⊓ chartOpen Z j
  let z : ↑V := ⟨x,hx⟩
  let s := (L'.chart i V inf_le_left).symm (constV IB IF V v)
  have a : L'.chart i V inf_le_left s z = v := by
    simp only [s, Equiv.apply_symm_apply, constV_apply]
  have b : fiberCoord Z i x ((e.hom.app (op V) s).1 z) = v := a
  unfold chartChange
  rw [dif_pos hx]
  change fiberCoord Z j x ((e.hom.app (op V) s).1 z) = Z.coordChange i j x v
  rw [← b]
  exact (fiberCoord_change Z i j x hx.1 hx.2 _).symm

lemma bundleCoordinates_pointwise : PointwiseCompatible (bundleCoordinates Z hz e) := by
  intro i j V hi hj s x
  rw [bundleCoordinates_eval, bundleCoordinates_eval, bundleCoordinates_change Z hz e i j
    (show x.1 ∈ chartOpen Z i ⊓ chartOpen Z j from ⟨hi x.2,hj x.2⟩)]
  exact (fiberCoord_change Z i j x.1 (hi x.2) (hj x.2) _).symm

lemma bundleCoordinates_smooth : SmoothChanges (bundleCoordinates Z hz e) := by
  intro i j
  exact (hz i j).congr (fun p hp ↦ bundleCoordinates_change Z hz e i j hp.1 p.2)

end FromBundle

/-- The local order-zero criterion characterizes sheaves of smooth sections. A locally
trivial bundle is presented by its standard `FiberBundleCore` and smooth overlap maps.
The presheaf on the right uses its actual trivializations and projection. -/
theorem coreResult (S : PlainSheaf B) (IB : ModelWithCorners ℝ EB HB) (IF : ModelWithCorners ℝ EF HF) :
    (∃ L : LocalCoordinates (F := F) S IB IF, PointwiseCompatible L ∧ SmoothChanges L) ↔
      ∃ (ι : Type) (Z : FiberBundleCore ι B F), goodChanges Z IB IF ∧
        Nonempty (S.presheaf ≅ bundlePresheaf Z IB IF) := by
  constructor
  · rintro ⟨L, hp, hs⟩
    exact ⟨L.Index, core L hp hs, core_good L hp hs, ⟨recognize L hp hs⟩⟩
  · rintro ⟨ι, Z, hz, ⟨e⟩⟩
    exact ⟨bundleCoordinates Z hz e, bundleCoordinates_pointwise Z hz e, bundleCoordinates_smooth Z hz e⟩



section ActualBundle

variable {E : B → Type} [TopologicalSpace (TotalSpace F E)]
  (A : SmoothBundleAtlas (F := F) E IB IF)

/-- The section as a map to the given total space, commuting with its projection. -/
def toTotalSection {U : Opens B} (s : ActualSec A U) (x : U) : TotalSpace F E := ⟨x.1,s.1 x⟩

lemma projection_toTotalSection {U : Opens B} (s : ActualSec A U) (x : U) :
    (toTotalSection A s x).proj = x.1 := rfl

abbrev atlasIndex (x : B) : A.Index := (A.cover x).choose

lemma mem_atlasIndex (x : B) : x ∈ (A.chart (atlasIndex A x)).baseSet :=
  (A.cover x).choose_spec

abbrev coreOfAtlas : FiberBundleCore A.Index B F where
  baseSet i := (A.chart i).baseSet
  isOpen_baseSet i := (A.chart i).open_baseSet
  indexAt := atlasIndex A
  mem_baseSet_at := mem_atlasIndex A
  coordChange i j := (A.chart i).coordChange (A.chart j)
  coordChange_self i x hx v := (A.chart i).coordChange_same_apply (b := x) hx v
  continuousOn_coordChange i j := (A.smooth i j).continuousOn
  coordChange_comp i j k x hx v :=
    (A.chart i).coordChange_coordChange (A.chart j) (A.chart k) (b := x) hx.1.1 hx.1.2 v

def fiberFromChart (x : B) (v : F) : E x :=
  let e := A.chart (atlasIndex A x)
  cast (congrArg E (e.symm_coe_proj (mem_atlasIndex A x)))
    (e.toOpenPartialHomeomorph.symm (x,v)).2

lemma mk_fiberFromChart (x : B) (v : F) :
    TotalSpace.mk x (fiberFromChart A x v) =
      (A.chart (atlasIndex A x)).toOpenPartialHomeomorph.symm (x,v) := by
  let e := A.chart (atlasIndex A x)
  let z := e.toOpenPartialHomeomorph.symm (x,v)
  exact (TotalSpace.mk_cast (F := F) (e.symm_coe_proj (mem_atlasIndex A x)) z.2).trans z.eta

def identFiber (x : B) : (coreOfAtlas A).Fiber x ≃ E x where
  toFun := fiberFromChart A x
  invFun v := (A.chart (atlasIndex A x) ⟨x,v⟩).2
  left_inv v := by
    let a : F := v
    change (A.chart (atlasIndex A x) ⟨x,fiberFromChart A x a⟩).2 = a
    rw [mk_fiberFromChart, (A.chart (atlasIndex A x)).apply_symm_apply' (mem_atlasIndex A x)]
  right_inv v := by
    apply TotalSpace.mk_injective (F := F) x
    let e := A.chart (atlasIndex A x)
    let p : TotalSpace F E := ⟨x,v⟩
    change TotalSpace.mk x (fiberFromChart A x (e p).2) = p
    have he : (x, (e p).2) = e p := e.mk_proj_snd' (x := p) (mem_atlasIndex A x)
    rw [mk_fiberFromChart]
    exact (congrArg e.toOpenPartialHomeomorph.symm he).trans
      (e.symm_apply_apply (e.mem_source.2 (mem_atlasIndex A x)))

lemma identFiber_coord (i : A.Index) (x : B) (v : (coreOfAtlas A).Fiber x) :
    (A.chart i ⟨x, identFiber A x v⟩).2 = fiberCoord (coreOfAtlas A) i x v := by
  let a : F := v
  change (A.chart i (TotalSpace.mk x (fiberFromChart A x a))).2 = _
  rw [mk_fiberFromChart]
  rfl

def actualEquiv (U : Opens B) : FiberSec (coreOfAtlas A) IB IF U ≃ ActualSec A U where
  toFun s := ⟨fun x ↦ identFiber A x.1 (s.1 x), by
    intro i V hV hi
    simpa only [identFiber_coord] using s.2 i V hV hi⟩
  invFun s := ⟨fun x ↦ (identFiber A x.1).symm (s.1 x), by
    intro i V hV hi
    simpa only [← identFiber_coord, Equiv.apply_symm_apply] using s.2 i V hV hi⟩
  left_inv s := Subtype.ext (funext fun x ↦ (identFiber A x.1).symm_apply_apply (s.1 x))
  right_inv s := Subtype.ext (funext fun x ↦ (identFiber A x.1).apply_symm_apply (s.1 x))

def actualIso : bundlePresheaf (coreOfAtlas A) IB IF ≅ smoothSectionPresheaf A :=
  NatIso.ofComponents (fun U ↦ (actualEquiv A (unop U)).toIso) (by
    intro U V f
    ext s
    rfl)

end ActualBundle

section CoreAtlas

variable {ι : Type} (Z : FiberBundleCore ι B F) (hz : goodChanges Z IB IF)

lemma core_coordChange_agrees (i j : ι) (x : B) (hx : x ∈ Z.baseSet i ∩ Z.baseSet j)
    (v : F) : (Z.localTriv i).coordChange (Z.localTriv j) x v = Z.coordChange i j x v := by
  let a : Z.Fiber x := Z.coordChange i (Z.indexAt x) x v
  let p : Z.TotalSpace := ⟨x,a⟩
  have hi : (Z.localTriv i p).2 = v := by
    change Z.coordChange (Z.indexAt x) i x (Z.coordChange i (Z.indexAt x) x v) = v
    exact (Z.coordChange_comp _ _ _ x ⟨⟨hx.1,Z.mem_baseSet_at x⟩,hx.1⟩ v).trans
      (Z.coordChange_self _ _ hx.1 v)
  calc
    _ = (Z.localTriv i).coordChange (Z.localTriv j) x (Z.localTriv i p).2 :=
      congrArg ((Z.localTriv i).coordChange (Z.localTriv j) x) hi.symm
    _ = (Z.localTriv j p).2 :=
      (Z.localTriv i).coordChange_apply_snd (Z.localTriv j) (p := p) hx.1
    _ = _ := Z.coordChange_comp _ _ _ x ⟨⟨hx.1,Z.mem_baseSet_at x⟩,hx.2⟩ v

abbrev atlasOfCore : SmoothBundleAtlas (F := F) Z.Fiber IB IF where
  Index := ι
  chart := Z.localTriv
  cover x := ⟨Z.indexAt x,Z.mem_baseSet_at x⟩
  smooth i j := (hz i j).congr (fun p hp ↦ core_coordChange_agrees Z i j p.1 hp.1 p.2)

end CoreAtlas

/-- Characterization for plain set-valued sheaves and smooth locally trivial
bundles over a smooth manifold, with fixed typical fiber `F`. -/
theorem result (S : PlainSheaf B) (IB : ModelWithCorners ℝ EB HB) (IF : ModelWithCorners ℝ EF HF)
    [IsManifold IB ∞ B] [IsManifold IF ∞ F] :
    (∃ L : LocalCoordinates (F := F) S IB IF, PointwiseCompatible L ∧ SmoothChanges L) ↔
      ∃ (E : B → Type) (T : TopologicalSpace (TotalSpace F E)),
        letI := T
        ∃ A : SmoothBundleAtlas (F := F) E IB IF, Nonempty (S.presheaf ≅ smoothSectionPresheaf A) := by
  constructor
  · intro h
    obtain ⟨ι,Z,hz,⟨e⟩⟩ := (coreResult S IB IF).1 h
    exact ⟨Z.Fiber, inferInstance, atlasOfCore Z hz, ⟨e⟩⟩
  · rintro ⟨E,T,A,⟨e⟩⟩
    let _ := T
    exact (coreResult S IB IF).2 ⟨A.Index, coreOfAtlas A, A.smooth, ⟨e ≪≫ (actualIso A).symm⟩⟩

end
end OMA.S_mo_485116

theorem OMA.solution : type_of% @OMA.S_mo_485116.main := OMA.S_mo_485116.result
