import OMAStatements.S_mo_386868

/- Crux: For all types M, ι and κ, every topology on M, every two open families
U : ι → Opens M and V : κ → Opens M with V covering M, every integral Čech
one-cocycle c on U, and every r : κ → ι with hr : ∀ a, V a ≤ U (r a), if there
are locally constant b a : V a → ZMod 2 such that for every a d : κ and x : M
in both V a and V d the reduction of c (r a) (r d) at x equals b d x - b a x,
then there are locally constant B i : U i → ZMod 2 such that for every i j : ι
and x : M in both U i and U j the reduction of c i j at x equals B j x - B i x. -/

open Set TopologicalSpace OMA.S_mo_386868

universe u v

private theorem descend_refinement
    {M ι κ : Type*} [TopologicalSpace M] {U : ι → Opens M} {V : κ → Opens M}
    (hV : IsOpenCover V) (c : CechOneCocycle U ℤ)
    (r : κ → ι) (hr : ∀ a, V a ≤ U (r a))
    (b : ∀ a, LocallyConstant ↥(V a) (ZMod 2))
    (hb : ∀ (a d : κ) (x : M) (ha : x ∈ V a) (hd : x ∈ V d),
      (c.value (r a) (r d) ⟨x, ⟨hr a ha, hr d hd⟩⟩ : ZMod 2) =
        b d ⟨x, hd⟩ - b a ⟨x, ha⟩) :
    ∃ B : ∀ i, LocallyConstant ↥(U i) (ZMod 2),
      ∀ (i j : ι) (x : M) (hi : x ∈ U i) (hj : x ∈ U j),
        (c.value i j ⟨x, ⟨hi, hj⟩⟩ : ZMod 2) = B j ⟨x, hj⟩ - B i ⟨x, hi⟩ := by
  classical
  choose s hs using hV.exists_mem
  let γ (i j : ι) (x : M) (hi : x ∈ U i) (hj : x ∈ U j) : ZMod 2 :=
    (c.value i j ⟨x, ⟨hi, hj⟩⟩ : ℤ)
  have hγ (i j k : ι) (x : M) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
      γ i j x hi hj + γ j k x hj hk = γ i k x hi hk := by
    simpa only [γ, Int.cast_add] using
      congrArg (fun z : ℤ => (z : ZMod 2)) (c.cocycle i j k x hi hj hk)
  let f (i : ι) (x : U i) : ZMod 2 :=
    b (s x) ⟨x, hs x⟩ + γ (r (s x)) i x (hr _ (hs x)) x.property
  have hrep (i : ι) (x : U i) (a : κ) (ha : (x : M) ∈ V a) :
      f i x = b a ⟨x, ha⟩ + γ (r a) i x (hr a ha) x.property := by
    have h := hγ (r (s x)) (r a) i x (hr _ (hs x)) (hr a ha) x.property
    have h' : γ (r (s x)) (r a) x (hr _ (hs x)) (hr a ha) =
        b a ⟨x, ha⟩ - b (s x) ⟨x, hs x⟩ := hb (s x) a x (hs x) ha
    rw [h'] at h
    dsimp [f]
    rw [← h]
    abel
  have hf (i : ι) : IsLocallyConstant (f i) := by
    apply (IsLocallyConstant.iff_exists_open _).2
    intro x
    let a := s x
    have ha : (x : M) ∈ V a := hs x
    obtain ⟨P, hP, hxP, hPb⟩ := (b a).isLocallyConstant.exists_open ⟨x, ha⟩
    obtain ⟨Q, hQ, hxQ, hQc⟩ :=
      (c.value (r a) i).isLocallyConstant.exists_open ⟨x, ⟨hr a ha, x.property⟩⟩
    have hQ' : IsOpen ((U (r a) ⊓ U i : Opens M) : Set M) :=
      (U (r a) ⊓ U i).isOpen
    refine ⟨Subtype.val ⁻¹' ((Subtype.val '' P) ∩ (Subtype.val '' Q)), ?_, ?_, ?_⟩
    · exact ((V a).isOpen.isOpenMap_subtype_val P hP |>.inter
        (hQ'.isOpenMap_subtype_val Q hQ)).preimage continuous_subtype_val
    · exact ⟨⟨_, hxP, rfl⟩, ⟨_, hxQ, rfl⟩⟩
    · rintro y ⟨⟨⟨z, hzV⟩, hzP, hz⟩, ⟨⟨w, hwU⟩, hwQ, hw⟩⟩
      change z = (y : M) at hz
      change w = (y : M) at hw
      subst z
      subst w
      have hb' : b a ⟨y, hzV⟩ = b a ⟨x, ha⟩ := hPb _ hzP
      rw [hrep i y a hzV, hrep i x a ha, hb']
      exact congrArg (fun t : ℤ => b a ⟨x, ha⟩ + (t : ZMod 2)) (hQc _ hwQ)
  refine ⟨fun i => ⟨f i, hf i⟩, ?_⟩
  intro i j x hi hj
  have h := hγ (r (s x)) i j x (hr _ (hs x)) hi hj
  change γ i j x hi hj = f j ⟨x, hj⟩ - f i ⟨x, hi⟩
  rw [hrep j ⟨x, hj⟩ (s x) (hs x), hrep i ⟨x, hi⟩ (s x) (hs x), ← h]
  abel

private abbrev CircleOne := AddCircle (1 : ℝ)

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private noncomputable def cut (i : Bool) : ℝ := if i then 1 / 2 else 0

private noncomputable def arcChart (i : Bool) : OpenPartialHomeomorph CircleOne ℝ :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (cut i)).symm

private noncomputable def arc (i : ULift.{v} Bool) : Opens (ULift.{u} CircleOne) :=
  ⟨ULift.down ⁻¹' (arcChart i.down).source,
    (arcChart i.down).open_source.preimage Homeomorph.ulift.continuous⟩

private theorem mem_arc (i : ULift.{v} Bool) (x : ULift.{u} CircleOne) :
    x ∈ arc i ↔ x.down ≠ (cut i.down : CircleOne) :=
  Iff.rfl

private theorem arc_cover :
    IsOpenCover (arc : ULift.{v} Bool → Opens (ULift.{u} CircleOne)) := by
  apply IsOpenCover.mk
  apply top_unique
  intro x _
  apply Opens.mem_iSup.mpr
  by_cases hx : x.down = ((0 : ℝ) : CircleOne)
  · refine ⟨⟨true⟩, (mem_arc _ _).2 ?_⟩
    rw [hx]
    change ((0 : ℝ) : CircleOne) ≠ ((1 / 2 : ℝ) : CircleOne)
    have h0 : (0 : ℝ) ∈ Ico 0 (0 + 1) := by norm_num
    have hhalf : (1 / 2 : ℝ) ∈ Ico 0 (0 + 1) := by norm_num
    intro h
    have h' := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) h0 hhalf).1 h
    norm_num at h'
  · exact ⟨⟨false⟩, (mem_arc _ _).2 hx⟩

private theorem arc_preconnected (i : ULift.{v} Bool) :
    PreconnectedSpace (arc i : Opens (ULift.{u} CircleOne)) := by
  apply isPreconnected_iff_preconnectedSpace.mp
  change IsPreconnected ((Homeomorph.ulift : ULift.{u} CircleOne ≃ₜ CircleOne) ⁻¹'
    (arcChart i.down).source)
  apply Homeomorph.ulift.isPreconnected_preimage.mpr
  rw [← (arcChart i.down).symm_image_target_eq_source]
  exact isPreconnected_Ioo.image _ (arcChart i.down).continuousOn_symm

private noncomputable def modelChart (i : ULift.{0} Bool) :
    OpenPartialHomeomorph (ULift.{u} CircleOne) (EuclideanSpace ℝ (Fin 1)) :=
  (Homeomorph.ulift.toOpenPartialHomeomorph.trans (arcChart i.down)).trans
    (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm.toHomeomorph.toOpenPartialHomeomorph

noncomputable local instance circleCharts :
    ChartedSpace (EuclideanSpace ℝ (Fin 1)) (ULift.{u} CircleOne) := by
  classical
  have hU : IsOpenCover (arc : ULift.{0} Bool → Opens (ULift.{u} CircleOne)) := arc_cover
  choose i hi using hU.exists_mem
  refine ⟨range modelChart, fun x => modelChart (i x), ?_, ?_⟩
  · intro x
    simp [modelChart]
    change x.down ∈ (arcChart (i x).down).source
    exact hi x
  · exact fun x => mem_range_self (i x)

private noncomputable def arcLift (i : ULift.{v} Bool) (x : ↥(arc i : Opens (ULift.{u} CircleOne))) : ℝ :=
  arcChart i.down x.val.down

private theorem arcLift_continuous (i : ULift.{v} Bool) :
    Continuous (arcLift i : ↥(arc i : Opens (ULift.{u} CircleOne)) → ℝ) :=
  (arcChart i.down).continuousOn.comp_continuous
    (Homeomorph.ulift.continuous.comp continuous_subtype_val) (fun x => x.property)

private theorem arcLift_cast (i : ULift.{v} Bool) (x : ↥(arc i : Opens (ULift.{u} CircleOne))) :
    (arcLift i x : CircleOne) = x.val.down :=
  (arcChart i.down).left_inv x.property

private theorem arcLift_rep (i : ULift.{v} Bool) (x : ULift.{u} CircleOne) (q : ℝ)
    (hq : q ∈ Ioo (cut i.down) (cut i.down + 1)) (heq : (q : CircleOne) = x.down) :
    ∃ hx : x ∈ arc i, arcLift i ⟨x, hx⟩ = q := by
  let e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) (cut i.down)
  have hx : x ∈ arc i := by
    change x.down ∈ e.target
    rw [← heq]
    exact e.map_source hq
  refine ⟨hx, ?_⟩
  change e.symm x.down = q
  rw [← heq]
  exact e.left_inv hq

private noncomputable def circleTransition (i j : ULift.{v} Bool)
    (x : ↥(arc i ⊓ arc j : Opens (ULift.{u} CircleOne))) : ℤ :=
  ⌊arcLift j ⟨x, x.property.2⟩ - arcLift i ⟨x, x.property.1⟩⌋

private theorem circleTransition_cast (i j : ULift.{v} Bool)
    (x : ↥(arc i ⊓ arc j : Opens (ULift.{u} CircleOne))) :
    (circleTransition i j x : ℝ) = arcLift j ⟨x, x.property.2⟩ - arcLift i ⟨x, x.property.1⟩ := by
  have hz : ((arcLift j ⟨x, x.property.2⟩ - arcLift i ⟨x, x.property.1⟩ : ℝ) : CircleOne) = 0 := by
    rw [AddCircle.coe_sub, arcLift_cast, arcLift_cast, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
  have h : (k : ℝ) = arcLift j ⟨x, x.property.2⟩ - arcLift i ⟨x, x.property.1⟩ := by
    simpa [zsmul_eq_mul] using hk
  rw [circleTransition, ← h, Int.floor_intCast]

private noncomputable def circleCocycle :
    CechOneCocycle (arc : ULift.{v} Bool → Opens (ULift.{u} CircleOne)) ℤ where
  value i j := ⟨circleTransition i j, by
    apply (IsLocallyConstant.iff_continuous _).mpr
    apply Real.isClosedEmbedding_intCast.isEmbedding.continuous_iff.mpr
    change Continuous (fun x => (circleTransition i j x : ℝ))
    simp_rw [circleTransition_cast]
    exact ((arcLift_continuous j).comp (continuous_subtype_val.subtype_mk _)).sub
      ((arcLift_continuous i).comp (continuous_subtype_val.subtype_mk _))⟩
  cocycle i j k x hi hj hk := by
    change circleTransition i j ⟨x, ⟨hi, hj⟩⟩ + circleTransition j k ⟨x, ⟨hj, hk⟩⟩ =
      circleTransition i k ⟨x, ⟨hi, hk⟩⟩
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_add, circleTransition_cast, circleTransition_cast, circleTransition_cast]
    abel

private theorem circle_no_primitive
    (B : ∀ i : ULift.{v} Bool, LocallyConstant ↥(arc i : Opens (ULift.{u} CircleOne)) (ZMod 2))
    (hB : ∀ (i j : ULift.{v} Bool) (x : ULift.{u} CircleOne) (hi : x ∈ arc i) (hj : x ∈ arc j),
      (circleCocycle.value i j ⟨x, ⟨hi, hj⟩⟩ : ZMod 2) = B j ⟨x, hj⟩ - B i ⟨x, hi⟩) :
    False := by
  let i : ULift.{v} Bool := ⟨false⟩
  let j : ULift.{v} Bool := ⟨true⟩
  let x : ULift.{u} CircleOne := ⟨((1 / 4 : ℝ) : CircleOne)⟩
  let y : ULift.{u} CircleOne := ⟨((3 / 4 : ℝ) : CircleOne)⟩
  obtain ⟨hxi, lxi⟩ := arcLift_rep i x (1 / 4) (by norm_num [cut, i]) rfl
  obtain ⟨hxj, lxj⟩ := arcLift_rep j x (1 / 4 + 1) (by norm_num [cut, j])
    (AddCircle.coe_add_period (1 : ℝ) (1 / 4))
  obtain ⟨hyi, lyi⟩ := arcLift_rep i y (3 / 4) (by norm_num [cut, i]) rfl
  obtain ⟨hyj, lyj⟩ := arcLift_rep j y (3 / 4) (by norm_num [cut, j]) rfl
  have hcx : circleTransition i j ⟨x, ⟨hxi, hxj⟩⟩ = 1 := by
    apply Int.cast_injective (α := ℝ)
    rw [circleTransition_cast, lxj, lxi]
    norm_num
  have hcy : circleTransition i j ⟨y, ⟨hyi, hyj⟩⟩ = 0 := by
    apply Int.cast_injective (α := ℝ)
    rw [circleTransition_cast, lyj, lyi]
    norm_num
  have heq (a : ULift.{v} Bool) (p q : ↥(arc a : Opens (ULift.{u} CircleOne))) :
      B a p = B a q := by
    let : PreconnectedSpace ↥(arc a : Opens (ULift.{u} CircleOne)) := arc_preconnected a
    exact (B a).isLocallyConstant.apply_eq_of_preconnectedSpace p q
  have hx := hB i j x hxi hxj
  have hy := hB i j y hyi hyj
  change (circleTransition i j ⟨x, ⟨hxi, hxj⟩⟩ : ZMod 2) = _ at hx
  change (circleTransition i j ⟨y, ⟨hyi, hyj⟩⟩ : ZMod 2) = _ at hy
  rw [hcx, Int.cast_one, heq j ⟨x, hxj⟩ ⟨y, hyj⟩, heq i ⟨x, hxi⟩ ⟨y, hyi⟩] at hx
  rw [hcy, Int.cast_zero] at hy
  exact one_ne_zero (hx.trans hy.symm)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_386868.main) := by
  intro h
  obtain ⟨κ, V, hV, r, hr, b, hb⟩ :=
    @h 1 (ULift CircleOne) inferInstance inferInstance
      Homeomorph.ulift.secondCountableTopology inferInstance circleCharts
      (ULift Bool) arc arc_cover circleCocycle
  obtain ⟨B, hB⟩ := descend_refinement hV circleCocycle r hr b hb
  exact circle_no_primitive B hB
