import OMAReductions.R_wp_connellys_blooming_conjecture_R1

-- Reduction wp-connellys-blooming-conjecture.R1.H2.R1 of step wp-connellys-blooming-conjecture.R1.H2
-- Credit: @ordinarybob
-- The facet-aligned cover and its supporting-face lemmas are by @pRizz,
-- Left to Solve desk notes 1097849, 1097851, 1097853, and 1097854.

/-!
# Recovering a flat component from approximate planar projections

It suffices to approximate just two relative coordinates in the folded
component. Rigidity bounds squared height differences within each plate by
four times its horizontal span times the error in its edge vectors. The
height image of the connected material disk is an interval, covered by the
height strips for the finitely many triangles. After translating one material
point into place, arbitrarily accurate projections therefore approximate
the entire flat placement in the uniform metric. Its legal component is closed.
-/
namespace OMA.R_wp_connellys_blooming_conjecture_R1_H2_R1
open OMA.S_wp_connellys_blooming_conjecture Set Metric MeasureTheory
private theorem triangle_into_exposed (P : Set Space) (hP : Convex ℝ P)
    (hClosed : IsClosed P) (hInterior : (interior P).Nonempty)
    (v : Fin 3 → Paper) (hI : (interior (triangle v)).Nonempty)
    (A : Paper →ᵃ[ℝ] Space) (hFrontier : MapsTo A (triangle v) (frontier P)) :
    ∃ F : Set Space, IsExposed ℝ P F ∧ F ⊆ frontier P ∧ MapsTo A (triangle v) F := by
  obtain ⟨w,hw⟩ := hI
  have hAw := hFrontier (interior_subset hw)
  have hNot : A w ∉ interior P := hAw.2
  obtain ⟨l,hlne,hl⟩ := geometric_hahn_banach_of_nonempty_interior_point hP hNot hInterior
  let F := l.toExposed P
  have hPm : ∀ x ∈ triangle v, A x ∈ P := by
    intro x hx
    have h := hFrontier hx
    exact hClosed.closure_eq ▸ h.1
  have hEq (x : Paper) (hx : x ∈ triangle v) : l (A x) = l (A w) := by
    apply le_antisymm (hl _ (hPm x hx))
    by_contra! h
    let γ : ℝ → Paper := fun t => AffineMap.lineMap w x t
    have hc : Continuous γ := by
      simp only [γ, AffineMap.lineMap_apply_module']
      fun_prop
    have hO : IsOpen (γ ⁻¹' interior (triangle v)) := isOpen_interior.preimage hc
    have h0 : (0:ℝ) ∈ γ ⁻¹' interior (triangle v) := by
      change AffineMap.lineMap w x 0 ∈ interior (triangle v)
      simpa only [AffineMap.lineMap_apply_zero] using hw
    obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp hO 0 h0
    let t := -ε/2
    have ht : t < 0 := by dsimp only [t]; linarith
    have htb : t ∈ Metric.ball (0:ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg ht]
      dsimp only [t]
      linarith
    have hp := hl _ (hPm (γ t) (interior_subset (hBall htb)))
    have hγ : l (A (γ t)) = (1-t) * l (A w) + t * l (A x) := by
      dsimp only [γ]
      rw [A.apply_lineMap, AffineMap.lineMap_apply_module]
      simp only [map_add, map_smul, smul_eq_mul]
    have hpos := mul_pos_of_neg_of_neg ht (sub_neg.mpr h)
    nlinarith only [hp,hγ,hpos]
  refine ⟨F, ContinuousLinearMap.toExposed.isExposed, ?_, ?_⟩
  · intro x hx
    have hFx : x ∈ P ∧ ∀ y ∈ P, l y ≤ l x := hx
    refine ⟨subset_closure hFx.1, ?_⟩
    intro hi
    have hnz : ∃ z : Space, l z ≠ 0 := by
      by_contra! hz
      apply hlne
      ext z
      exact hz z
    obtain ⟨z,hz⟩ := hnz
    let z' := if 0 < l z then z else -z
    have hz' : 0 < l z' := by
      dsimp only [z']
      split
      · assumption
      · rw [map_neg]
        linarith [lt_of_le_of_ne (le_of_not_gt (by assumption : ¬ 0 < l z)) hz]
    let γ : ℝ → Space := fun t => x + t • z'
    have hc : Continuous γ := by unfold γ; fun_prop
    have ho : IsOpen (γ ⁻¹' interior P) := isOpen_interior.preimage hc
    have h0 : (0:ℝ) ∈ γ ⁻¹' interior P := by simpa [γ] using hi
    obtain ⟨ε,hε,hh⟩ := Metric.isOpen_iff.mp ho 0 h0
    let t := ε/2
    have ht : 0 < t := by dsimp only [t]; linarith
    have htball : t ∈ Metric.ball (0:ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
      dsimp only [t]
      linarith
    have H := hFx.2 (γ t) (interior_subset (hh htball))
    dsimp only [γ] at H
    rw [map_add, map_smul, smul_eq_mul] at H
    linarith only [H,mul_pos ht hz']
  · intro x hx
    refine ⟨hPm x hx, ?_⟩
    intro y hy
    rw [hEq x hx]
    exact hl y hy

/-- An affine map which is injective on a nonempty open set has trivial linear kernel. -/
private theorem affine_injective_of_injOn_open (A : Paper →ᵃ[ℝ] Space) {U : Set Paper}
    (hU : IsOpen U) (hU0 : U.Nonempty) (hA : Set.InjOn A U) : Function.Injective A := by
  apply A.linear_injective_iff.mp
  intro x y hxy
  obtain ⟨c,hc⟩ := hU0
  let γ : ℝ → Paper := fun t => c + t • (x-y)
  have hγ : Continuous γ := by unfold γ; fun_prop
  have hOpen : IsOpen (γ ⁻¹' U) := hU.preimage hγ
  have h0 : (0:ℝ) ∈ γ ⁻¹' U := by simpa [γ] using hc
  obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp hOpen (0:ℝ) h0
  let t := ε/2
  have ht : 0 < t := by dsimp [t]; positivity
  have htBall : t ∈ Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.le]
    dsimp [t]
    linarith
  have hlin : A.linear (x-y) = 0 := by rw [map_sub, hxy, sub_self]
  have heq : A (γ t) = A c := by
    have hstep : γ t = (t • (x-y)) +ᵥ c := by simp [γ, vadd_eq_add, add_comm]
    rw [hstep, A.map_vadd, map_smul, hlin, smul_zero, zero_vadd]
  have hpoints := hA (hBall htBall) hc heq
  have hz : t • (x-y) = 0 := by
    apply add_left_cancel (a := c)
    simpa only [γ, add_zero] using hpoints
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left ht.ne')

private theorem exposed_direction_upper {P F : Set Space}
    (hP : (interior P).Nonempty) (hF : IsExposed ℝ P F)
    (hNE : F.Nonempty) (hFrontier : F ⊆ frontier P) :
    Module.finrank ℝ (vectorSpan ℝ F) ≤ 2 := by
  obtain ⟨l,hl⟩ := hF hNE
  have hlne : l ≠ 0 := by
    intro hz
    obtain ⟨z,hz'⟩ := hP
    have hzF : z ∈ F := by
      rw [hl,hz]
      exact ⟨interior_subset hz', fun _ _ => le_rfl⟩
    exact (hFrontier hzF).2 hz'
  have hspan : vectorSpan ℝ F ≤ l.toLinearMap.ker := by
    rw [vectorSpan_def]
    apply Submodule.span_le.mpr
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_vsub.mp hz
    rw [hl] at hx hy
    apply LinearMap.mem_ker.mpr
    change l (x-y) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (le_antisymm (hy.2 _ hx.1) (hx.2 _ hy.1))
  have hker : l.toLinearMap.ker < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro hz
    apply hlne
    have h0 := LinearMap.ker_eq_top.mp hz
    ext z
    change l.toLinearMap z = 0
    rw [h0, LinearMap.zero_apply]
  have hdim := Submodule.finrank_lt_finrank_of_lt hker
  rw [finrank_top, finrank_euclideanSpace_fin] at hdim
  exact (Submodule.finrank_mono hspan).trans (by omega)

/-- An injectively folded material triangle on the boundary maps its interior
into the intrinsic interior of a two-dimensional exposed face. -/
private theorem triangle_into_facet_interior (P : Set Space) (hP : Convex ℝ P)
    (hClosed : IsClosed P) (hInterior : (interior P).Nonempty)
    (v : Fin 3 → Paper) (hI : (interior (triangle v)).Nonempty)
    (A : Paper →ᵃ[ℝ] Space) (hA : Function.Injective A)
    (hFrontier : MapsTo A (triangle v) (frontier P)) :
    ∃ F : Set Space, IsExposed ℝ P F ∧ Module.finrank ℝ (vectorSpan ℝ F) = 2 ∧
      MapsTo A (interior (triangle v)) (intrinsicInterior ℝ F) := by
  obtain ⟨F,hF,hFfront,hMap⟩ := triangle_into_exposed P hP hClosed hInterior v hI A hFrontier
  obtain ⟨w,hw⟩ := hI
  have hDimHigh := exposed_direction_upper hInterior hF ⟨A w,hMap (interior_subset hw)⟩ hFfront
  let E := affineSpan ℝ F
  have hpSpan : affineSpan ℝ (triangle v) = ⊤ := by
    rw [triangle, affineSpan_convexHull]
    exact affineSpan_eq_top_of_nonempty_interior ⟨w,hw⟩
  have hMapSpan : (affineSpan ℝ (triangle v)).map A ≤ E := by
    rw [AffineSubspace.map_span]
    exact affineSpan_mono ℝ (Set.image_subset_iff.mpr hMap)
  have hRange (x : Paper) : A x ∈ E := by
    have hx : x ∈ affineSpan ℝ (triangle v) := by rw [hpSpan]; trivial
    exact hMapSpan (AffineSubspace.mem_map.mpr ⟨x,hx,rfl⟩)
  let _ : Nonempty E := ⟨⟨A 0,hRange 0⟩⟩
  let B : Paper →ᵃ[ℝ] E :=
    ⟨fun x => ⟨A x,hRange x⟩,
      A.linear.codRestrict E.direction (fun u => by
        have he : A u -ᵥ A 0 = A.linear u := by rw [← A.linearMap_vsub, vsub_eq_sub, sub_zero]
        rw [← he]
        exact E.vsub_mem_direction (hRange u) (hRange 0)),
      by
        intro x u
        apply Subtype.ext
        exact A.map_vadd x u⟩
  have hB : Function.Injective B := by
    intro x y h
    apply hA
    exact congrArg Subtype.val h
  have hLin := B.linear_injective_iff.mpr hB
  have hRank : Module.finrank ℝ B.linear.range = 2 :=
    (LinearMap.finrank_range_of_inj hLin).trans finrank_euclideanSpace_fin
  have hLow : 2 ≤ Module.finrank ℝ E.direction := by
    rw [← hRank]
    exact Submodule.finrank_le _
  have hDir : E.direction = vectorSpan ℝ F := by
    unfold E
    rw [direction_affineSpan]
  have hDim : Module.finrank ℝ E.direction = 2 := le_antisymm (by rwa [hDir]) hLow
  have hBsurj : Function.Surjective B := B.linear_surjective_iff.mp <|
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (hRank.trans hDim.symm))
  let e : Paper ≃ₜ E :=
    (AffineEquiv.ofBijective (φ := B) ⟨hB,hBsurj⟩).toContinuousAffineEquiv.toHomeomorph
  have he (x : Paper) : (e x : Space) = A x := rfl
  have hSub : e '' triangle v ⊆ (Subtype.val ⁻¹' F : Set E) := by
    rintro _ ⟨x,hx,rfl⟩
    change (e x : Space) ∈ F
    rw [he]
    exact hMap hx
  rw [hDir] at hDim
  refine ⟨F,hF,hDim,?_⟩
  intro x hx
  have hEx : e x ∈ e '' interior (triangle v) := mem_image_of_mem _ hx
  rw [e.image_interior] at hEx
  exact mem_intrinsicInterior.mpr ⟨e x, interior_mono hSub hEx, he x⟩

/-- The triangles in the given cut disk already form a facet-aligned cover. -/
private theorem facet_aligned_cover (vertices : Finset Space) :
    let P := convexHull ℝ (vertices : Set Space)
    (interior P).Nonempty → ∀ (D : Set Paper) (folded flat : Paper → Space),
      IsNet P D folded flat →
      ∃ cells : Finset (Fin 3 → Paper), D = ⋃ v ∈ cells, triangle v ∧
        ∀ v ∈ cells, (interior (triangle v)).Nonempty ∧
          (∃ A : Paper →ᵃ[ℝ] Space, EqOn folded A (triangle v)) ∧
          ∃ F : Set Space, IsExposed ℝ P F ∧ Module.finrank ℝ (vectorSpan ℝ F) = 2 ∧
            MapsTo folded (interior (triangle v)) (intrinsicInterior ℝ F) := by
  intro P hInterior D folded flat net
  obtain ⟨hDisk,hFrontier,hOverlap,_,_,_,_⟩ := net
  obtain ⟨_,_,cells,hD,hCells⟩ := hDisk
  refine ⟨cells,hD,?_⟩
  intro v hv
  obtain ⟨hI,A,hA⟩ := hCells v hv
  have hTD : triangle v ⊆ D := by
    intro x hx
    rw [hD]
    exact Set.mem_iUnion₂.mpr ⟨v,hv,hx⟩
  have hAi : Set.InjOn A (interior (triangle v)) := by
    intro x hx y hy hEq
    apply hOverlap x (interior_mono hTD hx) y (hTD (interior_subset hy))
    rwa [hA (interior_subset hx), hA (interior_subset hy)]
  have hFrontA : MapsTo A (triangle v) (frontier P) := by
    intro x hx
    rw [← hA hx, ← hFrontier]
    exact mem_image_of_mem _ (hTD hx)
  have hP : Convex ℝ P := convex_convexHull ℝ _
  have hPc : IsClosed P := vertices.finite_toSet.isClosed_convexHull (𝕜 := ℝ)
  obtain ⟨F,hF,hDim,hFMap⟩ := triangle_into_facet_interior P hP hPc hInterior
    v hI A (affine_injective_of_injOn_open A isOpen_interior hI hAi) hFrontA
  refine ⟨hI,⟨A,hA⟩,F,hF,hDim,?_⟩
  intro x hx
  rw [hA (interior_subset hx)]
  exact hFMap hx


private def configs (P : Set Space) (D : Set Paper) (folded : Paper→Space) : Set C(D,Space) :=
  {f | ∃ pos : Paper→Space,(∀x : D,pos x=f x) ∧ RigidOnPlates P D folded pos ∧ WithoutOverlap D pos}


private theorem extend_pair {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {D J T : Set X} (JT : J⊆T) (TD : T⊆D) (dense : T⊆closure J)
    {f g : X→Y} (cf : ContinuousOn f D) (cg : ContinuousOn g D)
    (same : ∀x∈J,∀y∈J,dist (f x) (f y)=dist (g x) (g y)) :
    ∀x∈T,∀y∈T,dist (f x) (f y)=dist (g x) (g y) := by
  have first (u : X) (hu : u∈J) : EqOn (fun y => dist (f u) (f y)) (fun y => dist (g u) (g y)) T := by
    have h : EqOn (fun y => dist (f u) (f y)) (fun y => dist (g u) (g y)) J := fun _ hy => same u hu _ hy
    exact h.of_subset_closure (fun z hz => tendsto_const_nhds.dist ((cf.mono TD) z hz))
      (fun z hz => tendsto_const_nhds.dist ((cg.mono TD) z hz)) JT dense
  intro u hu v hv
  have h : EqOn (fun x => dist (f x) (f v)) (fun x => dist (g x) (g v)) J := fun x hx => first x hx hv
  exact h.of_subset_closure (fun z hz => ((cf.mono TD) z hz).dist tendsto_const_nhds)
    (fun z hz => ((cg.mono TD) z hz).dist tendsto_const_nhds) JT dense hu

set_option maxHeartbeats 500000 in
private theorem covered_rigid {P : Set Space} {D : Set Paper} {folded : Paper→Space}
    (hfc : ContinuousOn folded D) (f : configs P D folded) {v : Fin 3→Paper}
    (sub : triangle v⊆D) (full : (interior (triangle v)).Nonempty)
    {F : Set Space} (face : IsExposed ℝ P F) (dim : Module.finrank ℝ (vectorSpan ℝ F)=2)
    (inside : MapsTo folded (interior (triangle v)) (intrinsicInterior ℝ F))
    (x y : D) (hx : x.val∈triangle v) (hy : y.val∈triangle v) :
    dist (f.val x) (f.val y)=dist (folded x) (folded y) := by
  obtain ⟨pos,agree,rigid,_⟩ := f.property
  have cp : ContinuousOn pos D := continuousOn_iff_continuous_domRestrict.mpr (f.val.continuous.congr fun x => (agree x).symm)
  have cv : Convex ℝ (triangle v) := convex_convexHull _ _
  let T := triangle v
  let J := interior T
  have topo : T⊆closure J := subset_closure.trans_eq (cv.closure_interior_eq_closure_of_nonempty_interior full).symm
  have agreeAll := extend_pair (J:=J) (T:=T) (D:=D) interior_subset sub topo cp hfc
    (fun u hu w hw => rigid F face dim J cv.interior.isPreconnected (interior_mono sub) inside u hu w hw)
  exact (congrArg₂ dist (agree x) (agree y)).symm.trans (agreeAll x hx y hy)

private def drift {P : Set Space} {D : Set Paper} {folded : Paper→Space} (f : configs P D folded) (s : Space) :
    configs P D folded := by
  let F : C(D,Space) := ⟨fun x => f.val x+s,f.val.continuous.add continuous_const⟩
  refine ⟨F,?_⟩
  obtain ⟨pos,agree,rigid,free⟩ := f.property
  refine ⟨fun x => pos x+s,fun x => congrArg (·+s) (agree x),?_,?_⟩
  · intro A face dim U con inside map x hx y hy
    rw [dist_add_right]
    exact rigid A face dim U con inside map x hx y hy
  · intro x hx y hy eq
    exact free x hx y hy (add_right_cancel eq)

private theorem drift_val {P : Set Space} {D : Set Paper} {folded : Paper→Space} (f : configs P D folded) (s : Space) (x : D) :
    (drift f s).val x=f.val x+s := rfl

/-- Ambient translations are realized within the same legal component. -/
theorem drift_mem {P : Set Space} {D : Set Paper} {folded : Paper→Space} (f : configs P D folded) (s : Space) :
    drift f s∈connectedComponent f := by
  let path (t : ℝ) := drift f (t • s)
  have cm : Continuous (fun t : ℝ => (path t).val) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : ℝ×D => f.val z.2+z.1 • s)
    exact (f.val.continuous.comp continuous_snd).add (continuous_fst.smul continuous_const)
  have ct : Continuous path := cm.subtype_mk _
  have zero : path 0=f := Subtype.ext (ContinuousMap.ext fun x => by simp [path,drift_val])
  have one : path 1=drift f s := Subtype.ext (ContinuousMap.ext fun x => by simp [path,drift_val])
  exact (isPreconnected_range ct).subset_connectedComponent ⟨0,zero⟩ ⟨1,one⟩

private theorem dist_sq3 (a b : Space) :
    dist a b^2=(a 0-b 0)^2+(a 1-b 1)^2+(a 2-b 2)^2 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  simp [Real.dist_eq,sq_abs]

/-- Rigidity controls the unobserved squared height using only the first
two coordinates of the two endpoints. -/
theorem height_squared {a b p q : Space} {M e : ℝ}
    (rigid : dist p q=dist a b) (flat : a 2=b 2)
    (span : ∀j : Fin 2, |a j.castSucc-b j.castSucc|≤M)
    (horizontal : ∀j : Fin 2, |(p j.castSucc-q j.castSucc)-(a j.castSucc-b j.castSucc)|≤e) :
    (p 2-q 2)^2 ≤ 4*M*e := by
  have key (A B : ℝ) (hA : |A|≤M) (hB : |B-A|≤e) : A^2-B^2 ≤ 2*M*e := by
    have low := neg_abs_le (A*(B-A))
    rw [abs_mul] at low
    have upper := mul_le_mul hA hB (abs_nonneg _) ((abs_nonneg _).trans hA)
    nlinarith [sq_nonneg (B-A)]
  have eq := congrArg (fun t : ℝ => t^2) rigid
  rw [dist_sq3,dist_sq3,flat,sub_self,zero_pow (by decide : 2≠0),add_zero] at eq
  have u := key _ _ (span 0) (horizontal 0)
  have v := key _ _ (span 1) (horizontal 1)
  change (a 0-b 0)^2-(p 0-q 0)^2≤2*M*e at u
  change (a 1-b 1)^2-(p 1-q 1)^2≤2*M*e at v
  linarith

/-- A continuous height over a connected material disk cannot oscillate
by more than the sum of the widths of the finitely many covering strips. -/
theorem strip_bound {X I : Type*} [TopologicalSpace X] {D : Set X} (connected : IsPreconnected D)
    (h : X→ℝ) (cont : ContinuousOn h D) (cells : Finset I) (mid : I→ℝ) (r : ℝ) (pos : 0≤r)
    (cover : ∀x∈D,∃i∈cells,|h x-mid i|≤r) :
    ∀x∈D,∀y∈D,|h x-h y|≤(cells.card:ℝ)*(2*r) := by
  intro x hx y hy
  have rangeCover : h '' D ⊆ ⋃i∈cells,Icc (mid i-r) (mid i+r) := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨i,hi,eq⟩ := cover z hz
    exact mem_iUnion₂.mpr ⟨i,hi,by have ha := abs_le.mp eq;exact ⟨by linarith [ha.1],by linarith [ha.2]⟩⟩
  have one (u v : ℝ) (hu : u∈h '' D) (hv : v∈h '' D) : v-u≤(cells.card:ℝ)*(2*r) := by
    have inc := ((connected.image h cont).Icc_subset hu hv).trans rangeCover
    have bound := (measure_mono (μ:=volume) inc).trans (measure_biUnion_finset_le (μ:=volume) cells (fun i => Icc (mid i-r) (mid i+r)))
    simp only [Real.volume_Icc,show ∀i,mid i+r-(mid i-r)=2*r by intro i;ring,Finset.sum_const,nsmul_eq_mul] at bound
    have rhs : ENNReal.ofReal ((cells.card:ℝ)*(2*r))=(cells.card:ENNReal)*ENNReal.ofReal (2*r) := by
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
    rw [←rhs] at bound
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp bound
  exact abs_le.mpr ⟨by linarith [one _ _ (mem_image_of_mem h hx) (mem_image_of_mem h hy)],
    one _ _ (mem_image_of_mem h hy) (mem_image_of_mem h hx)⟩

private def approximate {P : Set Space} {D : Set Paper} {folded : Paper→Space}
    (a b : configs P D folded) : Prop := ∃o : D, ∀e : ℝ, 0<e →
    ∃c∈connectedComponent a,∀x : D,∀ j : Fin 2,
      |(c.val x j.castSucc-c.val o j.castSucc)-(b.val x j.castSucc-b.val o j.castSucc)|≤e

private theorem coord_near {u v : Space} {r : ℝ} (hr : 0<r)
    (h0 : |u 0-v 0|≤r/2) (h1 : |u 1-v 1|≤r/2) (h2 : |u 2-v 2|≤r/2) : dist u v<r := by
  have sq (x : ℝ) (h : |x|≤r/2) : x^2≤(r/2)^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have a := sq _ h0
  have b := sq _ h1
  have c := sq _ h2
  nlinarith [dist_sq3 u v,dist_nonneg (x:=u) (y:=v),sq_pos_of_pos hr]

set_option maxHeartbeats 1400000 in
/-- Horizontal approximation relative to a single material label is enough
to determine membership of an exactly flat endpoint in a closed component. -/
theorem projection_suffices (vertices : Finset Space) (D : Set Paper) (folded flat : Paper→Space)
    (full : (interior (convexHull ℝ (vertices : Set Space))).Nonempty)
    (net : IsNet (convexHull ℝ (vertices : Set Space)) D folded flat)
    (a b : configs (convexHull ℝ (vertices : Set Space)) D folded)
    (endpt : ∀x : D,b.val x=flat x) (ap : approximate a b) :
    connectedComponent a=connectedComponent b := by
  classical
  let P := convexHull ℝ (vertices : Set Space)
  obtain ⟨o,approx⟩ := ap
  obtain ⟨homeo⟩ := net.1.1
  letI : CompactSpace D := homeo.symm.compactSpace
  letI : ConnectedSpace (closedBall (0 : Paper) 1) := Subtype.connectedSpace (isConnected_closedBall (by norm_num : (0:ℝ)≤1))
  letI : ConnectedSpace D := homeo.symm.surjective.connectedSpace homeo.symm.continuous
  obtain ⟨cells,cover,info⟩ := facet_aligned_cover vertices full D folded flat net
  have sub (v : Fin 3→Paper) (hv : v∈cells) : triangle v⊆D := by
    intro x hx;rw [cover];exact mem_iUnion₂.mpr ⟨v,hv,hx⟩
  have same (v : Fin 3→Paper) (hv : v∈cells) (f : configs P D folded) (x y : D)
      (hx : x.val∈triangle v) (hy : y.val∈triangle v) :
      dist (f.val x) (f.val y)=dist (b.val x) (b.val y) := by
    obtain ⟨inside,_,face,ex,dim,image⟩ := info v hv
    have both (F : configs P D folded) := covered_rigid net.1.2.1 F (sub v hv) inside ex dim image x y hx hy
    exact (both f).trans (both b).symm
  have bz (x : D) : b.val x 2=0 := by rw [endpt x];exact net.2.2.2.2.2.2 x x.property
  apply connectedComponent_eq
  rw [←isClosed_connectedComponent.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro r hr
  let K : ℝ := cells.card
  let M : ℝ := 2*‖b.val‖
  let s : ℝ := r/(8*(K+1))
  let e : ℝ := min s (s^2/(8*(M+1)))
  have kpos : 0≤K := by dsimp [K];positivity
  have mpos : 0≤M := by dsimp [M];positivity
  have spos : 0<s := by dsimp [s];positivity
  have ep : 0<e := lt_min spos (by dsimp [s];positivity)
  have es : e≤ s := min_le_left _ _
  have es2 : 8*(M+1)*e≤ s^2 := by
    have h := (le_div_iff₀ (by positivity : 0<8*(M+1))).mp (min_le_right s (s^2/(8*(M+1))))
    simpa only [mul_comm e, e] using h
  have epsBound : s≤r/2 := by
    have h : s*(8*(K+1))=r := div_mul_cancel₀ r (by positivity : (8*(K+1):ℝ)≠0)
    nlinarith [mul_nonneg kpos spos.le]
  have globalBound : K*(2*s)≤r/2 := by
    have h : s*(8*(K+1))=r := div_mul_cancel₀ r (by positivity : (8*(K+1):ℝ)≠0)
    nlinarith [mul_nonneg kpos spos.le]
  obtain ⟨c,ca,horiz⟩ := approx e ep
  let f := drift c (b.val o-c.val o)
  have fa : f∈connectedComponent a := (connectedComponent_eq ca).symm ▸ drift_mem c (b.val o-c.val o)
  have fo : f.val o=b.val o := by rw [drift_val];abel
  have point (x : D) (j : Fin 2) : |f.val x j.castSucc-b.val x j.castSucc|≤e := by
    have h := horiz x j
    change |c.val x j.castSucc+(b.val o j.castSucc-c.val o j.castSucc)-b.val x j.castSucc|≤e
    rwa [show c.val x j.castSucc+(b.val o j.castSucc-c.val o j.castSucc)-b.val x j.castSucc=
      (c.val x j.castSucc-c.val o j.castSucc)-(b.val x j.castSucc-b.val o j.castSucc) by ring]
  have edge (v : Fin 3→Paper) (hv : v∈cells) (x y : D)
      (hx : x.val∈triangle v) (hy : y.val∈triangle v) : |f.val x 2-f.val y 2|≤ s := by
    have span (j : Fin 2) : |b.val x j.castSucc-b.val y j.castSucc|≤M :=
      (show |b.val x j.castSucc-b.val y j.castSucc|≤dist (b.val x) (b.val y) by
        simpa only [Real.dist_eq] using PiLp.dist_apply_le (p:=2) (b.val x) (b.val y) j.castSucc).trans (b.val.dist_le_two_norm x y)
    have hh (j : Fin 2) : |(f.val x j.castSucc-f.val y j.castSucc)-(b.val x j.castSucc-b.val y j.castSucc)|≤2*e := by
      have A := abs_le.mp (point x j)
      have B := abs_le.mp (point y j)
      exact abs_le.mpr ⟨by linarith [A.1,B.2],by linarith [A.2,B.1]⟩
    have sq := height_squared (same v hv f x y hx hy) ((bz x).trans (bz y).symm) span hh
    rw [←sq_abs] at sq
    nlinarith [abs_nonneg (f.val x 2-f.val y 2)]
  let mid (v : Fin 3→Paper) : ℝ := if hv : v∈cells then
    f.val ⟨v 0,sub v hv (subset_convexHull ℝ (range v) (mem_range_self 0))⟩ 2 else 0
  have strip (x : D) (_ : x∈(univ : Set D)) : ∃v∈cells,|f.val x 2-mid v|≤ s := by
    have xm : (x:Paper)∈⋃v∈cells,triangle v := cover.le x.property
    obtain ⟨v,hv,xv⟩ := mem_iUnion₂.mp xm
    refine ⟨v,hv,?_⟩
    simp only [mid,dif_pos hv]
    exact edge v hv x _ xv (subset_convexHull ℝ (range v) (mem_range_self 0))
  have hc : Continuous (fun x : D => f.val x 2) := (PiLp.continuous_apply 2 _ (2:Fin 3)).comp f.val.continuous
  have ht := strip_bound isPreconnected_univ (fun x : D => f.val x 2) hc.continuousOn cells mid s spos.le strip
  refine ⟨f,fa,?_⟩
  change dist b.val f.val<r
  rw [dist_comm]
  apply (ContinuousMap.dist_lt_iff hr).mpr
  intro x
  have h := ht x (mem_univ _) o (mem_univ _)
  rw [fo,bz o,sub_zero] at h
  exact coord_near hr ((point x 0).trans (es.trans epsBound)) ((point x 1).trans (es.trans epsBound))
    (by rw [bz x,sub_zero];exact h.trans globalBound)

private def edgeCuts (P : Set Space) (D : Set Paper) (folded : Paper→Space) : Prop :=
  ∀x∈frontier D,∀F : Set Space,IsExposed ℝ P F → Module.finrank ℝ (vectorSpan ℝ F)=2 →
    folded x∉intrinsicInterior ℝ F

private def projectionCase (edgeOnly : Bool) : Prop :=
  ∀vertices : Finset Space,let P := convexHull ℝ (vertices : Set Space)
    (interior P).Nonempty → ∀(D : Set Paper) (folded flat : Paper→Space),IsNet P D folded flat →
    (if edgeOnly then edgeCuts P D folded else ¬edgeCuts P D folded) →
    ∀a b : configs P D folded,(∀x : D,a.val x=folded x) → (∀x : D,b.val x=flat x) → approximate a b

/-- For boundary cuts following the original edges, approximate the target
horizontal coordinates relative to one material point in the folded component. -/
def H1 : Prop := projectionCase true

/-- The same two-coordinate approximation when a cut meets a facet interior. -/
def H2 : Prop := projectionCase false

theorem exact_converse (orig : OMA.R_wp_connellys_blooming_conjecture_R1.H2) : H1 ∧ H2 := by
  have all (kind : Bool) : projectionCase kind := by
    intro vertices P full D folded flat net _ a b start finish
    obtain ⟨homeo⟩ := net.1.1
    let o : D := homeo.symm ⟨0,by simp⟩
    have cc : connectedComponent a=connectedComponent b := orig vertices full D folded flat net a b start finish
    refine ⟨o,fun e ep => ⟨b,?_,?_⟩⟩
    · exact connectedComponent_eq_iff_mem.mp cc.symm
    · intro x j;simp [ep.le]
  exact ⟨all true,all false⟩

theorem main : H1 → H2 → OMA.R_wp_connellys_blooming_conjecture_R1.H2 := by
  intro edge facet vertices P full D folded flat net S a b start finish
  apply projection_suffices vertices D folded flat full net a b finish
  by_cases cuts : edgeCuts P D folded
  · exact edge vertices full D folded flat net (by simpa using cuts) a b start finish
  · exact facet vertices full D folded flat net (by simpa using cuts) a b start finish

end OMA.R_wp_connellys_blooming_conjecture_R1_H2_R1
