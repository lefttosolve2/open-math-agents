import OMAStatements.S_mo_510865

-- Reduction mo-510865.R1 of For compact manifolds, is the space of homeomorphisms homotopy equivalent to a CW complex?
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_510865_R1

open Set Metric Topology OMA.S_mo_510865

universe u

/-- The identity isotopy class is open in the boundary-fixing homeomorphism space. -/
def H1 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (LocalModel n) X],
    let B := manifoldBoundary X n
    let e : BoundaryFixingHomeomorphs X B := ⟨Homeomorph.refl X, by simp⟩
    IsOpen (pathComponent e)

/-- Only the identity isotopy class needs a CW homotopy model. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (LocalModel n) X],
    let B := manifoldBoundary X n
    let e : BoundaryFixingHomeomorphs X B := ⟨Homeomorph.refl X, by simp⟩
    ∃ (Y : Type) (t : TopologicalSpace Y),
      letI := t
      T2Space Y ∧ Nonempty (CWComplex.{0} (Set.univ : Set Y)) ∧
        Nonempty (ContinuousMap.HomotopyEquiv (pathComponent e) Y)

/-- A disjoint family of copies of a CW complex has the componentwise CW structure. -/
theorem discreteCopiesCW {ι : Type u} {Y : Type} [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace Y] (cw : CWComplex.{0} (Set.univ : Set Y)) :
    Nonempty (CWComplex.{u} (Set.univ : Set (ι × Y))) := by
  classical
  let cellMap (n : ℕ) (ij : ι × cw.cell n) : PartialEquiv (Fin n → ℝ) (ι × Y) :=
    { toFun := fun x => (ij.1, cw.map n ij.2 x)
      invFun := fun y => (cw.map n ij.2).symm y.2
      source := (cw.map n ij.2).source
      target := {ij.1} ×ˢ (cw.map n ij.2).target
      map_source' := fun {_} hx => ⟨mem_singleton _, (cw.map n ij.2).map_source hx⟩
      map_target' := fun {_} hy => (cw.map n ij.2).map_target hy.2
      left_inv' := fun {_} hx => (cw.map n ij.2).left_inv hx
      right_inv' := fun {_} hy => Prod.ext (mem_singleton_iff.mp hy.1).symm
        ((cw.map n ij.2).right_inv hy.2) }
  refine ⟨{ cell := fun n => ι × cw.cell n
            map := cellMap
            source_eq := fun n ij => cw.source_eq n ij.2
            continuousOn := fun n ij => continuousOn_const.prodMk (cw.continuousOn n ij.2)
            continuousOn_symm := ?_
            pairwiseDisjoint' := ?_
            mapsTo' := ?_
            closed' := ?_
            union' := ?_ }⟩
  · intro n ij
    exact (cw.continuousOn_symm n ij.2).comp continuous_snd.continuousOn (fun _ h => h.2)
  · intro p _ q _ hpq
    change Disjoint (cellMap p.1 p.2 '' ball 0 1) (cellMap q.1 q.2 '' ball 0 1)
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    change (q.2.1, cw.map q.1 q.2.2 y) = (p.2.1, cw.map p.1 p.2.2 x) at he
    let p' : Σ n, cw.cell n := ⟨p.1, p.2.2⟩
    let q' : Σ n, cw.cell n := ⟨q.1, q.2.2⟩
    have hne : p' ≠ q' := by
      intro h
      apply hpq
      have h' := congrArg (fun r : Σ n, cw.cell n =>
        (⟨r.1, p.2.1, r.2⟩ : Σ n, ι × cw.cell n)) h
      calc
        p = ⟨q.1, p.2.1, q.2.2⟩ := by simpa only [p', q', Prod.eta, Sigma.eta] using h'
        _ = q := by rw [← congrArg Prod.fst he]
    exact (Set.disjoint_left.mp (cw.pairwiseDisjoint' (mem_univ p') (mem_univ q') hne))
      ⟨x, hx, rfl⟩ ⟨y, hy, congrArg Prod.snd he⟩
  · intro n ij
    obtain ⟨I, hI⟩ := cw.mapsTo' n ij.2
    let emb (m : ℕ) : cw.cell m ↪ ι × cw.cell m :=
      ⟨fun j => (ij.1, j), fun _ _ h => congrArg Prod.snd h⟩
    refine ⟨fun m => (I m).map (emb m), ?_⟩
    intro x hx
    have h := hI hx
    simp only [mem_iUnion] at h ⊢
    obtain ⟨m, hm, j, hj, y, hy, hxy⟩ := h
    exact ⟨m, hm, emb m j, Finset.mem_map.mpr ⟨j, hj, rfl⟩, y, hy,
      Prod.ext rfl hxy⟩
  · intro A _ hA
    have hSlice (i : ι) : IsClosed ((fun y : Y => (i, y)) ⁻¹' A) := by
      apply cw.closed' _ (subset_univ _)
      intro n j
      have hincl : Continuous (fun y : Y => (i, y)) := continuous_const.prodMk continuous_id
      have h := (hA n (i, j)).preimage hincl
      convert h using 1
      ext y
      change (_ ∧ y ∈ cw.map n j '' closedBall 0 1) ↔
        (_ ∧ (i, y) ∈ cellMap n (i, j) '' closedBall 0 1)
      simp [cellMap]
    rw [← isOpen_compl_iff, isOpen_prod_iff]
    intro i y hy
    refine ⟨{i}, ((fun z : Y => (i, z)) ⁻¹' A)ᶜ, isOpen_discrete _,
      (hSlice i).isOpen_compl, mem_singleton _, hy, ?_⟩
    rintro ⟨k, z⟩ ⟨hk, hz⟩
    obtain rfl : k = i := mem_singleton_iff.mp hk
    exact hz
  · apply eq_univ_of_forall
    rintro ⟨i, y⟩
    have hy : y ∈ ⋃ (n : ℕ) (j : cw.cell n), cw.map n j '' closedBall 0 1 :=
      cw.union'.symm ▸ mem_univ y
    simp only [mem_iUnion] at hy ⊢
    obtain ⟨n, j, x, hx, hxy⟩ := hy
    exact ⟨n, (i, j), x, hx, Prod.ext rfl hxy⟩

/-- Fixed postcomposition is a homeomorphism for the induced compact-open topology. -/
theorem translateBoundaryFixing {X : Type u} [TopologicalSpace X] {B : Set X}
    (p : BoundaryFixingHomeomorphs X B) :
    ∃ T : BoundaryFixingHomeomorphs X B ≃ₜ BoundaryFixingHomeomorphs X B,
      T ⟨Homeomorph.refl X, by simp⟩ = p := by
  let E := BoundaryFixingHomeomorphs X B
  have hp (x : X) (hx : x ∈ B) : p.val.symm x = x :=
    p.val.injective (by rw [p.val.apply_symm_apply, p.property x hx])
  let post (e : E) : E := ⟨e.val.trans p.val, fun x hx => by
    change p.val (e.val x) = x
    rw [e.property x hx, p.property x hx]⟩
  let pre (e : E) : E := ⟨e.val.trans p.val.symm, fun x hx => by
    change p.val.symm (e.val x) = x
    rw [e.property x hx, hp x hx]⟩
  let forget (e : E) : C(X, X) := ⟨e.val, e.val.continuous⟩
  have hforget : Continuous forget := continuous_induced_dom
  let T : E ≃ₜ E :=
    { toFun := post
      invFun := pre
      left_inv := fun e => Subtype.ext (Homeomorph.ext fun x => p.val.symm_apply_apply _)
      right_inv := fun e => Subtype.ext (Homeomorph.ext fun x => p.val.apply_symm_apply _)
      continuous_toFun := continuous_induced_rng.mpr
        ((ContinuousMap.continuous_postcomp (forget p)).comp hforget)
      continuous_invFun := continuous_induced_rng.mpr
        ((ContinuousMap.continuous_postcomp ⟨p.val.symm, p.val.symm.continuous⟩).comp hforget) }
  exact ⟨T, Subtype.ext (Homeomorph.ext fun _ => rfl)⟩

/-- In a homogeneous space, an open path component yields a discrete decomposition. -/
theorem copiesOfOpenComponent {E : Type u} [TopologicalSpace E] (e : E)
    (hOpen : IsOpen (pathComponent e)) (hTrans : ∀ p : E, ∃ T : E ≃ₜ E, T e = p) :
    ∃ (ι : Type u) (t : TopologicalSpace ι),
      letI := t
      DiscreteTopology ι ∧ Nonempty ((ι × pathComponent e) ≃ₜ E) := by
  classical
  let ι := ZerothHomotopy E
  let _ : TopologicalSpace ι := ⊥
  let _ : DiscreteTopology ι := discreteTopology_bot _
  let cls : E → ι := ZerothHomotopy.mk
  have hsurj : Function.Surjective cls := ZerothHomotopy.mk_surjective
  choose rep hrep using hsurj
  choose T hT using hTrans
  have hMem (p x : E) : T p x ∈ pathComponent p ↔ x ∈ pathComponent e := by
    change Joined p (T p x) ↔ Joined e x
    have start : Joined p (T p x) ↔ Joined (T p e) (T p x) := by
      conv_rhs => rw [hT p]
    rw [start]
    constructor
    · intro h
      simpa only [Homeomorph.symm_apply_apply] using h.map (T p).symm.continuous
    · intro h
      exact h.map (T p).continuous
  have hCls (p x : E) : cls x = cls p ↔ x ∈ pathComponent p := by
    change x ∈ ZerothHomotopy.mk ⁻¹' {ZerothHomotopy.mk p} ↔ _
    rw [ZerothHomotopy.preimage_singleton_eq_pathComponent]
  let f (z : ι × pathComponent e) : E := T (rep z.1) z.2
  have hfCls (i : ι) (x : pathComponent e) : cls (f (i, x)) = i := by
    exact ((hCls (rep i) (f (i, x))).2 ((hMem (rep i) x).2 x.property)).trans (hrep i)
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i, x⟩ ⟨j, y⟩ h
      have hij : i = j := by simpa only [hfCls] using congrArg cls h
      subst j
      exact Prod.ext rfl (Subtype.ext ((T (rep i)).injective h))
    · intro x
      let i := cls x
      have hx : x ∈ pathComponent (rep i) := (hCls _ _).1 (hrep i).symm
      have hx' : (T (rep i)).symm x ∈ pathComponent e :=
        (hMem (rep i) ((T (rep i)).symm x)).1 (by simpa only [Homeomorph.apply_symm_apply] using hx)
      exact ⟨(i, ⟨(T (rep i)).symm x, hx'⟩), (T (rep i)).apply_symm_apply x⟩
  refine ⟨ι, ⊥, inferInstance, ⟨(Equiv.ofBijective f hf).toHomeomorphOfContinuousOpen ?_ ?_⟩⟩
  · exact continuous_prod_of_discrete_left.mpr fun i =>
      (T (rep i)).continuous.comp continuous_subtype_val
  · exact isOpenMap_prod_of_discrete_left.mpr fun i =>
      (T (rep i)).isOpenMap.comp hOpen.isOpenEmbedding_subtypeVal.isOpenMap

/-- Conjugation transports the boundary-fixing spaces and their compact-open topologies. -/
theorem conjugateBoundaryFixing {X : Type u} {N : Type} [TopologicalSpace X] [TopologicalSpace N]
    {B : Set X} {D : Set N} (q : X ≃ₜ N) (hq : ∀ x, x ∈ B ↔ q x ∈ D) :
    Nonempty (BoundaryFixingHomeomorphs X B ≃ₜ BoundaryFixingHomeomorphs N D) := by
  let fromX (f : BoundaryFixingHomeomorphs X B) : BoundaryFixingHomeomorphs N D :=
    ⟨(q.symm.trans f.val).trans q, fun y hy => by
      have hx : q.symm y ∈ B := (hq _).2 (by rwa [q.apply_symm_apply])
      change q (f.val (q.symm y)) = y
      rw [f.property _ hx, q.apply_symm_apply]⟩
  let fromN (f : BoundaryFixingHomeomorphs N D) : BoundaryFixingHomeomorphs X B :=
    ⟨(q.trans f.val).trans q.symm, fun x hx => by
      change q.symm (f.val (q x)) = x
      rw [f.property _ ((hq _).1 hx), q.symm_apply_apply]⟩
  let forgetX (f : BoundaryFixingHomeomorphs X B) : C(X, X) := ⟨f.val, f.val.continuous⟩
  let forgetN (f : BoundaryFixingHomeomorphs N D) : C(N, N) := ⟨f.val, f.val.continuous⟩
  have hX : Continuous forgetX := continuous_induced_dom
  have hN : Continuous forgetN := continuous_induced_dom
  refine ⟨{ toFun := fromX
            invFun := fromN
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := continuous_induced_rng.mpr ((q.arrowCongr q).continuous.comp hX)
            continuous_invFun := continuous_induced_rng.mpr ((q.symm.arrowCongr q.symm).continuous.comp hN) }⟩
  · intro f
    apply Subtype.ext (Homeomorph.ext fun x => ?_)
    change q.symm (q (f.val (q.symm (q x)))) = f.val x
    simp only [Homeomorph.symm_apply_apply]
  · intro f
    apply Subtype.ext (Homeomorph.ext fun y => ?_)
    change q (q.symm (f.val (q (q.symm y)))) = f.val y
    simp only [Homeomorph.apply_symm_apply]

/-- The transported atlas preserves the boundary because its preferred charts agree pointwise. -/
theorem smallChartedModel (n : ℕ) (X : Type u) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (LocalModel n) X] :
    ∃ (N : Type) (t : TopologicalSpace N) (q : @Homeomorph X N ‹_› t),
      letI := t
      ∃ (_ : T2Space N) (_ : CompactSpace N) (_ : ChartedSpace (LocalModel n) N),
        ∀ x, x ∈ manifoldBoundary X n ↔ q x ∈ manifoldBoundary N n := by
  classical
  let _ : SecondCountableTopology (LocalModel n) := by
    cases n with
    | zero => exact inferInstanceAs (SecondCountableTopology (EuclideanSpace ℝ (Fin 0)))
    | succ k => exact (modelWithCornersEuclideanHalfSpace (k + 1)).secondCountableTopology
  let _ : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (LocalModel n) X
  let _ : TopologicalSpace.MetrizableSpace X := inferInstance
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨F, hF⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := X)
  let N := Set.range F
  let q : X ≃ₜ N := hF.toHomeomorph
  let charts (n : ℕ) [ChartedSpace (LocalModel n) X] : ChartedSpace (LocalModel n) N :=
    { atlas := q.symm.transOpenPartialHomeomorph '' atlas (LocalModel n) X
      chartAt y := q.symm.transOpenPartialHomeomorph (chartAt (LocalModel n) (q.symm y))
      mem_chart_source y := mem_chart_source (LocalModel n) (q.symm y)
      chart_mem_atlas y := ⟨_, chart_mem_atlas (LocalModel n) (q.symm y), rfl⟩ }
  refine ⟨N, inferInstance, q, inferInstance, q.compactSpace, charts n, ?_⟩
  intro x
  cases n with
  | zero => rfl
  | succ k =>
    let I := modelWithCornersEuclideanHalfSpace (k + 1)
    change I (chartAt (LocalModel (k + 1)) x x) ∈ frontier (range I) ↔
      I (chartAt (LocalModel (k + 1)) (q.symm (q x)) (q.symm (q x))) ∈ frontier (range I)
    rw [q.symm_apply_apply]

theorem assembleCWModel : H1 → H2 → type_of% @OMA.S_mo_510865.main.{u} := by
  intro hOpen hModel n X _ _ _ _
  obtain ⟨N, tN, q, hNT2, hNCompact, hCharts, hBoundary⟩ := smallChartedModel n X
  let _ : TopologicalSpace N := tN
  let _ : T2Space N := hNT2
  let _ : CompactSpace N := hNCompact
  let _ : ChartedSpace (LocalModel n) N := hCharts
  let B := manifoldBoundary N n
  let E := BoundaryFixingHomeomorphs N B
  let e : E := ⟨Homeomorph.refl N, by simp⟩
  obtain ⟨conjugate⟩ := conjugateBoundaryFixing q hBoundary
  have hO : IsOpen (pathComponent e) := hOpen n N
  obtain ⟨Y, tY, hY, ⟨cw⟩, ⟨h⟩⟩ := hModel n N
  let _ : TopologicalSpace Y := tY
  let _ : T2Space Y := hY
  obtain ⟨ι, tι, hι, ⟨decomp⟩⟩ :=
    copiesOfOpenComponent e hO (fun p => translateBoundaryFixing p)
  let _ : TopologicalSpace ι := tι
  let _ : DiscreteTopology ι := hι
  let lift : (ULift.{u} ι × Y) ≃ₜ (ι × Y) := Homeomorph.ulift.prodCongr (Homeomorph.refl Y)
  refine ⟨ULift.{u} ι × Y, inferInstance, inferInstance, discreteCopiesCW cw, ?_⟩
  exact ⟨conjugate.toHomotopyEquiv.trans (decomp.symm.toHomotopyEquiv.trans
    (((ContinuousMap.HomotopyEquiv.refl ι).prodCongr h).trans lift.symm.toHomotopyEquiv))⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_510865.main := by
  exact assembleCWModel

end OMA.R_mo_510865_R1
