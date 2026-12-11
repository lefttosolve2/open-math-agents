import OMAReductions.R_wp_connellys_blooming_conjecture_R1

-- Reduction wp-connellys-blooming-conjecture.R1.H1.R1 of step wp-connellys-blooming-conjecture.R1.H1
-- Credit: @j-k01

namespace OMA.R_wp_connellys_blooming_conjecture_R1_H1_R1

/-!
Local topology of a net via finite coordinates and real algebraic geometry.
The cover and vertex estimates are from the sibling reduction for global
connectedness. Here they yield a scalar coordinate model for every net.
Two general facts about real definable sets then suffice for the local step.
The last topological argument only uses finite covers and accessibility.
-/

open Set Filter Topology Metric OMA.S_wp_connellys_blooming_conjecture

-- Facet cover by @connoranderson, for the statement of @pRizz.
-- Geometric conventions from Demaine et al., https://arxiv.org/abs/0906.2461.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/df2f84311089e48341b6b83fdcdb3197eba3479e/proofs/wp-connellys-blooming-conjecture.R1.H2.R1.H1.lean#L16-L34 (via LTS Wiki)
namespace FoldedFacet

private lemma injective_of_interior (A : Paper →ᵃ[ℝ] Space) {T : Set Paper}
    (hT : (interior T).Nonempty) (hinj : InjOn A (interior T)) : Function.Injective A := by
  obtain ⟨p, hp⟩ := hT
  apply A.linear_injective_iff.mp
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  have hlim : Tendsto (fun t : ℝ => t • v + p) (𝓝[>] 0) (𝓝 p) := by
    have hc : Continuous (fun t : ℝ => t • v + p) := by fun_prop
    simpa using hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, ht'⟩ := (hpos.and (hlim.eventually (isOpen_interior.mem_nhds hp))).exists
  have hEq : A (t • v + p) = A p := by
    change A ((t • v) +ᵥ p) = A p
    rw [A.map_vadd, map_smul, show A.linear v = 0 from hv, smul_zero, zero_vadd]
  have hs : t • v = 0 := by
    exact add_right_cancel (show t • v + p = 0 + p by simpa only [zero_add] using hinj ht' hp hEq)
  exact (smul_eq_zero.mp hs).resolve_left (ne_of_gt ht)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/df2f84311089e48341b6b83fdcdb3197eba3479e/proofs/wp-connellys-blooming-conjecture.R1.H2.R1.H1.lean#L36-L63 (via LTS Wiki)
private lemma support {P : Set Space} (hPc : Convex ℝ P) (hPclosed : IsClosed P)
    (hPi : (interior P).Nonempty) {T : Set Paper} (hT : Convex ℝ T) (hTne : T.Nonempty)
    (A : Paper →ᵃ[ℝ] Space) (hmap : A '' T ⊆ frontier P) :
    ∃ F : Set Space, IsExposed ℝ P F ∧ A '' T ⊆ F ∧ (interior F) = ∅ := by
  have hdis : Disjoint (interior P) (A '' T) := by
    apply Set.disjoint_left.mpr
    intro y hy hym
    exact (hmap hym).2 hy
  obtain ⟨L, r, hi, ht⟩ := geometric_hahn_banach_open hPc.interior isOpen_interior
    (hT.affine_image A) hdis
  have hbound : ∀ y ∈ P, L y ≤ r := by
    have hclosed : IsClosed {y : Space | L y ≤ r} := isClosed_le L.continuous continuous_const
    have h : closure (interior P) ⊆ {y : Space | L y ≤ r} :=
      closure_minimal (fun y hy => (hi y hy).le) hclosed
    rw [hPc.closure_interior_eq_closure_of_nonempty_interior hPi, hPclosed.closure_eq] at h
    exact fun _ hy => h hy
  have hs : A '' T ⊆ L.toExposed P := by
    intro y hy
    refine ⟨?_, fun w hw => (hbound w hw).trans (ht y hy)⟩
    simpa [hPclosed.closure_eq] using (hmap hy).1
  have hExp : IsExposed ℝ P (L.toExposed P) := ContinuousLinearMap.toExposed.isExposed
  refine ⟨_, hExp, hs, ?_⟩
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  have hyp : y ∈ interior P := interior_mono hExp.subset hy
  obtain ⟨p, hp⟩ := hTne
  have hm := (interior_subset hy).2 (A p) (hs (mem_image_of_mem A hp)).1
  exact (hi y hyp).not_ge ((ht _ (mem_image_of_mem A hp)).trans hm)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/df2f84311089e48341b6b83fdcdb3197eba3479e/proofs/wp-connellys-blooming-conjecture.R1.H2.R1.H1.lean#L65-L109 (via LTS Wiki)
private lemma full_plane {P F : Set Space} {T : Set Paper}
    (hP : Convex ℝ P) (hF : IsExposed ℝ P F) (hFi : interior F = ∅)
    (hTi : (interior T).Nonempty) (A : Paper →ᵃ[ℝ] Space) (hinj : Function.Injective A)
    (hsub : A '' T ⊆ F) :
    Module.finrank ℝ (vectorSpan ℝ F) = 2 ∧ MapsTo A (interior T) (intrinsicInterior ℝ F) := by
  classical
  let E := (⊤ : AffineSubspace ℝ Paper).map A
  let S := affineSpan ℝ F
  let e : Paper ≃ᵃ[ℝ] E := (AffineSubspace.topEquiv ℝ Paper Paper).symm.trans
    ((⊤ : AffineSubspace ℝ Paper).equivMapOfInjective A hinj)
  have hEdim : Module.finrank ℝ E.direction = 2 := by
    rw [← e.linear.finrank_eq]
    simp [Paper]
  have hES : E ≤ S := by
    change (⊤ : AffineSubspace ℝ Paper).map A ≤ affineSpan ℝ F
    have ht : affineSpan ℝ T = ⊤ := top_unique <|
      (isOpen_interior.affineSpan_eq_top hTi).symm.trans_le (affineSpan_mono ℝ interior_subset)
    rw [← ht, AffineSubspace.map_span]
    exact affineSpan_mono _ hsub
  have hEn : (E : Set Space).Nonempty := ⟨_, (e 0).property⟩
  have hSn : (S : Set Space).Nonempty := hEn.mono hES
  have hSne : S ≠ ⊤ := by
    intro hs
    have hn := (hF.convex hP).interior_nonempty_iff_affineSpan_eq_top.mpr hs
    simp [hFi] at hn
  have hSd : Module.finrank ℝ S.direction = 2 := by
    have hmax : Module.finrank ℝ S.direction < 3 :=
      (Submodule.finrank_lt ((AffineSubspace.direction_eq_top_iff_of_nonempty hSn).not.mpr hSne)).trans_eq
        (by simp [Space])
    exact Nat.le_antisymm (by omega) (hEdim ▸ Submodule.finrank_mono (AffineSubspace.direction_le hES))
  have heq := AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
    (Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hES) (hEdim.trans hSd.symm))
    hEn hES
  refine ⟨?_, ?_⟩
  · rw [← direction_affineSpan ℝ F]
    exact hSd
  intro x hx
  have hopen : IsOpen (e '' interior T) := e.toContinuousAffineEquiv.toHomeomorph.isOpenMap _ isOpen_interior
  have hinc : e '' interior T ⊆ (Subtype.val : E → Space) ⁻¹' F := by
    rintro _ ⟨y, hy, rfl⟩
    exact hsub (mem_image_of_mem A (interior_subset hy))
  have hmem := interior_mono hinc (hopen.interior_eq.symm ▸ mem_image_of_mem e hx)
  change A x ∈ (Subtype.val : S → Space) '' interior (Subtype.val ⁻¹' F)
  rw [← heq]
  exact ⟨e x, hmem, rfl⟩

end FoldedFacet

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/df2f84311089e48341b6b83fdcdb3197eba3479e/proofs/wp-connellys-blooming-conjecture.R1.H2.R1.H1.lean#L113-L142 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/df2f84311089e48341b6b83fdcdb3197eba3479e/reductions/wp-connellys-blooming-conjecture.R1.H2.R1.lean#L190-L198 (via LTS Wiki)
open FoldedFacet in
theorem facet_cover :
  ∀ (vertices : Finset Space), let P := convexHull ℝ (vertices : Set Space)
    (interior P).Nonempty → ∀ (D : Set Paper) (folded flat : Paper → Space),
      IsNet P D folded flat →
      ∃ cells : Finset (Fin 3 → Paper), D = ⋃ v ∈ cells, triangle v ∧
        ∀ v ∈ cells, (interior (triangle v)).Nonempty ∧
          (∃ A : Paper →ᵃ[ℝ] Space, EqOn folded A (triangle v)) ∧
          ∃ F : Set Space, IsExposed ℝ P F ∧ Module.finrank ℝ (vectorSpan ℝ F) = 2 ∧
            MapsTo folded (interior (triangle v)) (intrinsicInterior ℝ F) := by
  intro vertices
  dsimp only
  let P := convexHull ℝ (vertices : Set Space)
  intro hP D folded flat hn
  change (interior P).Nonempty at hP
  change IsNet P D folded flat at hn
  obtain ⟨cells, hc, hcells⟩ := hn.1.2.2
  refine ⟨cells, hc, ?_⟩
  intro v hv
  obtain ⟨hint, A, hA⟩ := hcells v hv
  have hsub : triangle v ⊆ D := by
    rw [hc]
    exact fun x hx => mem_iUnion₂.mpr ⟨v, hv, hx⟩
  have hi : InjOn A (interior (triangle v)) := by
    intro x hx y hy he
    apply hn.2.2.1 x (interior_mono hsub hx) y (hsub (interior_subset hy))
    simpa only [hA (interior_subset hx), hA (interior_subset hy)] using he
  have hfront : A '' triangle v ⊆ frontier P := by
    rintro _ ⟨x,hx,rfl⟩
    rw [← hA hx, ← hn.2.1]
    exact mem_image_of_mem _ (hsub hx)
  have hclosed : IsClosed P := (vertices.finite_toSet.isCompact_convexHull ℝ).isClosed
  obtain ⟨F,hF,hsubF,hFi⟩ := support (convex_convexHull ℝ _) hclosed hP
    (convex_convexHull ℝ _) (hint.mono interior_subset) A hfront
  obtain ⟨hd,hm⟩ := full_plane (convex_convexHull ℝ _) hF hFi hint A
    (injective_of_interior A hint hi) hsubF
  refine ⟨hint, ⟨A, hA⟩, F, hF, hd, ?_⟩
  exact fun x hx => hA (interior_subset hx) ▸ hm hx

-- The vertex estimates and isometry are due to @pRizz.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/df2f84311089e48341b6b83fdcdb3197eba3479e/reductions/wp-connellys-blooming-conjecture.R1.H2.R1.lean#L17-L34 (via LTS Wiki)
private theorem triangle_vertex (v : Fin 3 → Paper) (i : Fin 3) : v i ∈ triangle v :=
  subset_convexHull ℝ (Set.range v) (Set.mem_range_self i)

private theorem triangle_in_disk {D : Set Paper} {cells : Finset (Fin 3 → Paper)}
    (hD : D = ⋃ v ∈ cells, triangle v) {v : Fin 3 → Paper} (hv : v ∈ cells) :
    triangle v ⊆ D := by
  intro x hx
  rw [hD]
  exact Set.mem_iUnion₂.mpr ⟨v, hv, hx⟩

private theorem closed_triangle_from_interior (v : Fin 3 → Paper)
    (hI : (interior (triangle v)).Nonempty) :
    closure (interior (triangle v)) = triangle v := by
  have hc := (Set.finite_range v).isClosed_convexHull (𝕜 := ℝ)
  unfold triangle at hI ⊢
  rw [(convex_convexHull ℝ (Set.range v)).closure_interior_eq_closure_of_nonempty_interior hI]
  exact hc.closure_eq

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/df2f84311089e48341b6b83fdcdb3197eba3479e/reductions/wp-connellys-blooming-conjecture.R1.H2.R1.lean#L36-L65 (via LTS Wiki)
/-- Continuity carries the interior plate rigidity to the closed triangle. -/
theorem distances_on_triangle {P : Set Space} {D : Set Paper} {folded pos : Paper → Space}
    {v : Fin 3 → Paper} (hD : triangle v ⊆ D)
    (hI : (interior (triangle v)).Nonempty) (hF : ContinuousOn folded D)
    (hP : ContinuousOn pos D) (hRig : RigidOnPlates P D folded pos)
    (hplate : ∃ F : Set Space, IsExposed ℝ P F ∧ Module.finrank ℝ (vectorSpan ℝ F) = 2 ∧
      MapsTo folded (interior (triangle v)) (intrinsicInterior ℝ F)) :
    ∀ x ∈ triangle v, ∀ y ∈ triangle v, dist (pos x) (pos y) = dist (folded x) (folded y) := by
  obtain ⟨F,hFface,hFdim,hMap⟩ := hplate
  have hConv := (convex_convexHull ℝ (Set.range v)).interior
  have hInterior : ∀ x ∈ interior (triangle v), ∀ y ∈ interior (triangle v),
      dist (pos x) (pos y) = dist (folded x) (folded y) :=
    hRig F hFface hFdim _ hConv.isPreconnected (interior_mono hD) hMap
  have hClosure : triangle v ⊆ closure (interior (triangle v)) := by
    rw [closed_triangle_from_interior v hI]
  have hFixedY (y : Paper) (hy : y ∈ interior (triangle v)) :
      EqOn (fun x => dist (pos x) (pos y)) (fun x => dist (folded x) (folded y)) (triangle v) :=
    (show EqOn (fun x => dist (pos x) (pos y)) (fun x => dist (folded x) (folded y))
      (interior (triangle v)) from fun x hx => hInterior x hx y hy).of_subset_closure
      (continuous_dist.comp_continuousOn ((hP.mono hD).prodMk continuousOn_const))
      (continuous_dist.comp_continuousOn ((hF.mono hD).prodMk continuousOn_const))
      interior_subset hClosure
  intro x hx y hy
  have hFixedX : EqOn (fun z => dist (pos x) (pos z)) (fun z => dist (folded x) (folded z))
      (triangle v) :=
    (show EqOn (fun z => dist (pos x) (pos z)) (fun z => dist (folded x) (folded z))
      (interior (triangle v)) from fun z hz => hFixedY z hz hx).of_subset_closure
      (continuous_dist.comp_continuousOn (continuousOn_const.prodMk (hP.mono hD)))
      (continuous_dist.comp_continuousOn (continuousOn_const.prodMk (hF.mono hD)))
      interior_subset hClosure
  exact hFixedX hy

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/df2f84311089e48341b6b83fdcdb3197eba3479e/reductions/wp-connellys-blooming-conjecture.R1.H2.R1.lean#L67-L87 (via LTS Wiki)
private theorem preserves_combination {T : Set Paper} (hT : Convex ℝ T)
    {pos folded : Paper → Space} {A : Paper →ᵃ[ℝ] Space} (hA : EqOn folded A T)
    (hDist : ∀ x ∈ T, ∀ y ∈ T, dist (pos x) (pos y) = dist (folded x) (folded y))
    {x y : Paper} (hx : x ∈ T) (hy : y ∈ T) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    pos (a • x + b • y) = a • pos x + b • pos y := by
  let w := a • x + b • y
  have hw : w ∈ T := hT hx hy ha hb hab
  have ha' : a = 1-b := by linarith
  have hwLine : w = AffineMap.lineMap x y b := by
    rw [AffineMap.lineMap_apply_module, ← ha']
  have hAline : A w = AffineMap.lineMap (A x) (A y) b := by
    rw [hwLine, A.apply_lineMap]
  have hl : dist (pos x) (pos w) = b * dist (pos x) (pos y) := by
    rw [hDist x hx w hw, hDist x hx y hy, hA hx, hA hw, hA hy, hAline]
    simpa only [Real.norm_of_nonneg hb] using dist_left_lineMap (A x) (A y) b
  have hr : dist (pos w) (pos y) = (1-b) * dist (pos x) (pos y) := by
    rw [hDist w hw y hy, hDist x hx y hy, hA hx, hA hw, hA hy, hAline]
    simpa only [Real.norm_of_nonneg (sub_nonneg.mpr (by linarith : b ≤ 1))] using dist_lineMap_right (A x) (A y) b
  have he := eq_lineMap_of_dist_eq_mul_of_dist_eq_mul hl hr
  simpa only [AffineMap.lineMap_apply_module, ← ha'] using he

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/df2f84311089e48341b6b83fdcdb3197eba3479e/reductions/wp-connellys-blooming-conjecture.R1.H2.R1.lean#L91-L121 (via LTS Wiki)
/-- The uniform displacement on a material triangle is bounded by the
largest of the displacements at its vertices. -/
theorem triangle_dist_bound (v : Fin 3 → Paper) (folded f g : Paper → Space)
    (A : Paper →ᵃ[ℝ] Space) (hA : EqOn folded A (triangle v))
    (hf : ∀ x ∈ triangle v, ∀ y ∈ triangle v, dist (f x) (f y) = dist (folded x) (folded y))
    (hg : ∀ x ∈ triangle v, ∀ y ∈ triangle v, dist (g x) (g y) = dist (folded x) (folded y))
    {R : ℝ} (hV : ∀ i, dist (f (v i)) (g (v i)) ≤ R) :
    ∀ x ∈ triangle v, dist (f x) (g x) ≤ R := by
  let good := {x ∈ triangle v | dist (f x) (g x) ≤ R}
  have hConv : Convex ℝ (triangle v) := convex_convexHull ℝ _
  have hGood : Convex ℝ good := by
    intro x hx y hy a b ha hb hab
    have hxT : x ∈ triangle v := hx.1
    have hyT : y ∈ triangle v := hy.1
    refine ⟨hConv hxT hyT ha hb hab, ?_⟩
    rw [preserves_combination hConv hA hf hxT hyT ha hb hab,
      preserves_combination hConv hA hg hxT hyT ha hb hab, dist_eq_norm]
    change ‖(a • f x + b • f y) - (a • g x + b • g y)‖ ≤ R
    have hEq : (a • f x + b • f y) - (a • g x + b • g y) =
        a • (f x - g x) + b • (f y - g y) := by simp only [smul_sub]; abel
    rw [hEq]
    calc
      ‖a • (f x - g x) + b • (f y - g y)‖ ≤ a * dist (f x) (g x) + b * dist (f y) (g y) := by
        simpa only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, ← dist_eq_norm]
          using norm_add_le (a • (f x - g x)) (b • (f y - g y))
      _ ≤ a*R + b*R := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
        (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = R := by rw [← add_mul, hab, one_mul]
  have hRange : Set.range v ⊆ good := by
    rintro _ ⟨i,rfl⟩
    exact ⟨triangle_vertex v i, hV i⟩
  intro x hx
  exact (convexHull_min hRange hGood hx).2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/df2f84311089e48341b6b83fdcdb3197eba3479e/reductions/wp-connellys-blooming-conjecture.R1.H2.R1.lean#L125-L169 (via LTS Wiki)
/-- On a facet-aligned triangular cover, evaluation at its vertices is an
isometry for the compact-open metric on legal placements. -/
theorem anchors_isometry {D : Set Paper} [CompactSpace D] {P : Set Space}
    (folded : Paper → Space) (hfold : ContinuousOn folded D)
    (cells : Finset (Fin 3 → Paper)) (hD : D = ⋃ v ∈ cells, triangle v)
    (hcover : ∀ v ∈ cells, (interior (triangle v)).Nonempty ∧
      (∃ A : Paper →ᵃ[ℝ] Space, EqOn folded A (triangle v)) ∧
      (∃ F : Set Space, IsExposed ℝ P F ∧ Module.finrank ℝ (vectorSpan ℝ F) = 2 ∧
        MapsTo folded (interior (triangle v)) (intrinsicInterior ℝ F)))
    (anchor : ↥cells × Fin 3 → D)
    (hanchor : ∀ i, (anchor i).val = i.1.val i.2)
    (S : Set C(D,Space))
    (hLegal : ∀ f : S, ∃ pos : Paper → Space, (∀ x : D, pos x = f.val x) ∧
      RigidOnPlates P D folded pos) :
    Isometry (fun f : S => fun i => f.val (anchor i)) := by
  apply Isometry.of_dist_eq
  intro f g
  let valF := fun i => f.val (anchor i)
  let valG := fun i => g.val (anchor i)
  change dist valF valG = dist f.val g.val
  apply le_antisymm
  · exact (dist_pi_le_iff dist_nonneg).mpr (fun i =>
      ContinuousMap.dist_apply_le_dist (anchor i))
  · apply (ContinuousMap.dist_le dist_nonneg).mpr
    intro x
    have hxUnion : x.val ∈ ⋃ v ∈ cells, triangle v := by
      rw [← hD]
      exact x.property
    obtain ⟨v,hv,hx⟩ := Set.mem_iUnion₂.mp hxUnion
    obtain ⟨hI,⟨A,hA⟩,hFace⟩ := hcover v hv
    obtain ⟨posF,hposF,hRigF⟩ := hLegal f
    obtain ⟨posG,hposG,hRigG⟩ := hLegal g
    have hpF : ContinuousOn posF D := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact f.val.continuous.congr (fun z => (hposF z).symm)
    have hpG : ContinuousOn posG D := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact g.val.continuous.congr (fun z => (hposG z).symm)
    have hTD := triangle_in_disk hD hv
    have hdF := distances_on_triangle hTD hI hfold hpF hRigF hFace
    have hdG := distances_on_triangle hTD hI hfold hpG hRigG hFace
    have hVertex (i : Fin 3) : dist (posF (v i)) (posG (v i)) ≤ dist valF valG := by
      let b : ↥cells × Fin 3 := (⟨v,hv⟩,i)
      rw [show v i = (anchor b).val from (hanchor b).symm, hposF, hposG]
      exact (dist_pi_le_iff dist_nonneg).mp (le_rfl : dist valF valG ≤ dist valF valG) b
    rw [← hposF x, ← hposG x]
    exact triangle_dist_bound v folded posF posG A hA hdF hdG hVertex x hx

/-- A finite cover by accessible pieces in each ball suffices. Pieces whose
closures miss the centre stay away from it simultaneously. No piece has to be
open or closed, and the pieces need not form a partition. -/
theorem local_of_accessible_pieces {X : Type*} [MetricSpace X] (s : Set X)
    (h : ∀ (a : X) (r : ℝ), 0 < r → ∃ pieces : Finset (Set X),
      s ∩ ball a r = ⋃ T ∈ pieces, T ∧
      ∀ T ∈ pieces, ∀ z ∈ closure T, IsPathConnected (insert z T)) :
    LocallyPathConnectedSpace s := by
  constructor
  intro x
  rw [Filter.hasBasis_self]
  intro U hU
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨pieces, hunion, hpc⟩ := h x.val r hr
  have good : ∀ᶠ y in 𝓝 x.val, ∀ T ∈ pieces, y ∈ T → x.val ∈ closure T := by
    refine (Filter.eventually_all_finset pieces).mpr ?_
    intro T _
    by_cases hx : x.val ∈ closure T
    · exact Filter.Eventually.of_forall (fun _ _ => hx)
    · have hnear : (closure T)ᶜ ∈ 𝓝 x.val := isClosed_closure.isOpen_compl.mem_nhds hx
      filter_upwards [hnear] with y hy hyT
      exact (hy (subset_closure hyT)).elim
  have good' : ∀ᶠ y in 𝓝 x, ∀ T ∈ pieces, y.val ∈ T → x.val ∈ closure T :=
    (continuous_subtype_val.tendsto x).eventually good
  refine ⟨pathComponentIn U x, ?_, isPathConnected_pathComponentIn (mem_of_mem_nhds hU),
    pathComponentIn_subset⟩
  filter_upwards [Metric.ball_mem_nhds x hr, good'] with y hy hg
  have hyb : y.val ∈ s ∩ ball x.val r := ⟨y.property, hy⟩
  rw [hunion] at hyb
  obtain ⟨T, hT, hyT⟩ := mem_iUnion₂.mp hyb
  have hinc : insert x.val T ⊆ s ∩ ball x.val r := by
    refine Set.insert_subset ⟨x.property, mem_ball_self hr⟩ ?_
    rw [hunion]
    exact fun z hz => mem_iUnion₂.mpr ⟨T, hT, hz⟩
  have hW : IsPathConnected ((Subtype.val : s → X) ⁻¹' insert x.val T) :=
    (hpc T hT x.val (hg T hT hyT)).preimage_coe (hinc.trans inter_subset_left)
  have hxW : x ∈ (Subtype.val : s → X) ⁻¹' insert x.val T := Set.mem_insert _ _
  have hyW : y ∈ (Subtype.val : s → X) ⁻¹' insert x.val T := Set.mem_insert_of_mem _ hyT
  exact hW.subset_pathComponentIn hxW (fun _ hz => hsub (hinc hz).2) hyW

/-- Curve selection only needs to reach one point of a path-connected piece. -/
theorem attach_point {X : Type*} [TopologicalSpace X] {T : Set X} {z : X}
    (hpc : IsPathConnected T) (h : ∃ y ∈ T, JoinedIn (insert z T) z y) :
    IsPathConnected (insert z T) := by
  obtain ⟨y, hy, hzy⟩ := h
  refine ⟨z, Set.mem_insert _ _, ?_⟩
  intro w hw
  rcases Set.mem_insert_iff.mp hw with rfl | hw
  · exact JoinedIn.refl (Set.mem_insert _ _)
  · exact hzy.trans ((hpc.joinedIn y hy w hw).mono (Set.subset_insert _ _))

/-- The three real coordinates of each spatial sample give the product topology. -/
theorem scalar_embedding (ι : Type) :
    Topology.IsEmbedding (fun v : ι → Space => fun q : ι × Fin 3 => v q.1 q.2) := by
  let e : (ι → Space) ≃ₜ (ι × Fin 3 → ℝ) :=
    { toFun := fun v q => v q.1 q.2
      invFun := fun z i => (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun j => z (i, j))
      left_inv := by
        intro v
        funext i
        exact (EuclideanSpace.equiv (Fin 3) ℝ).symm_apply_apply (v i)
      right_inv := by
        intro z
        funext q
        rcases q with ⟨i, j⟩
        exact congrFun ((EuclideanSpace.equiv (Fin 3) ℝ).apply_symm_apply
          (fun k => z (i, k))) j
      continuous_toFun := continuous_pi fun q =>
        (EuclideanSpace.proj q.2 : Space →L[ℝ] ℝ).continuous.comp (continuous_apply q.1)
      continuous_invFun := continuous_pi fun i =>
        (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
          (continuous_pi fun j => continuous_apply (i, j)) }
  exact e.isEmbedding

/-- Every net admits a finite list of material points which embeds its whole
configuration space in a real coordinate space. Its image is characterized
using placements on the paper, independently of the compact-open topology. -/
theorem finite_model (vertices : Finset Space) :
    let P := convexHull ℝ (vertices : Set Space)
    (interior P).Nonempty → ∀ (D : Set Paper) (folded flat : Paper → Space),
      IsNet P D folded flat →
      let S : Set C(D, Space) := {f | ∃ pos : Paper → Space,
        (∀ x : D, pos x = f x) ∧ RigidOnPlates P D folded pos ∧ WithoutOverlap D pos}
      ∃ (ι : Type) (_ : Fintype ι) (p : ι → D),
        let coord : S → (ι × Fin 3 → ℝ) := fun f q => f.val (p q.1) q.2
        Topology.IsEmbedding coord ∧
        Set.range coord = {z : ι × Fin 3 → ℝ | ∃ pos : Paper → Space, ContinuousOn pos D ∧
          RigidOnPlates P D folded pos ∧ WithoutOverlap D pos ∧
          ∀ i j, pos (p i) j = z (i, j)} := by
  intro P hInterior D folded flat hNet S
  obtain ⟨cells, hD, hplates⟩ := facet_cover vertices hInterior D folded flat hNet
  -- Vertex selection adapted from @pRizz.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/df2f84311089e48341b6b83fdcdb3197eba3479e/reductions/wp-connellys-blooming-conjecture.R1.H2.R1.lean#L221-L232 (via LTS Wiki)
  have hDisk := hNet.1
  obtain ⟨homeo⟩ := hDisk.1
  let : CompactSpace D := homeo.symm.compactSpace
  let anchor (i : ↥cells × Fin 3) : D :=
    ⟨i.1.val i.2, triangle_in_disk hD i.1.property (triangle_vertex _ _)⟩
  have hAnchor (i : ↥cells × Fin 3) : (anchor i).val = i.1.val i.2 := rfl
  have hLegal (f : S) : ∃ pos : Paper → Space, (∀ x : D, pos x = f.val x) ∧
      RigidOnPlates P D folded pos := by
    obtain ⟨pos, hagree, hRigid, _⟩ := f.property
    exact ⟨pos, hagree, hRigid⟩
  have hIso := anchors_isometry folded hDisk.2.1 cells hD hplates anchor hAnchor S hLegal
  refine ⟨↥cells × Fin 3, inferInstance, anchor, ?_, ?_⟩
  · exact (scalar_embedding _).comp hIso.isEmbedding
  ext z
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨pos, agree, rig, free⟩ := f.property
    have hc : ContinuousOn pos D := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact f.val.continuous.congr (fun x => (agree x).symm)
    refine ⟨pos, hc, rig, free, ?_⟩
    intro i j
    exact congrArg (fun v : Space => v j) (agree (anchor i))
  · rintro ⟨pos, hc, rig, free, hval⟩
    let f : C(D, Space) := ⟨D.domRestrict pos, continuousOn_iff_continuous_domRestrict.mp hc⟩
    have hf : f ∈ S := ⟨pos, fun _ => rfl, rig, free⟩
    refine ⟨⟨f, hf⟩, ?_⟩
    funext q
    exact hval q.1 q.2

/-- Algebraic encoding of finite samples of a legal placement. The ring
language allows parameters for the fixed geometry and the sample points. -/
def H1 : Prop :=
  letI := FirstOrder.Ring.compatibleRingOfRing ℝ
  ∀ (vertices : Finset Space), let P := convexHull ℝ (vertices : Set Space)
    (interior P).Nonempty → ∀ (D : Set Paper) (folded flat : Paper → Space),
      IsNet P D folded flat →
      ∀ (ι : Type) [Fintype ι] (p : ι → D),
        Set.Definable (Set.univ : Set ℝ) FirstOrder.Language.ring
          {z : ι × Fin 3 → ℝ | ∃ pos : Paper → Space, ContinuousOn pos D ∧
            RigidOnPlates P D folded pos ∧ WithoutOverlap D pos ∧
            ∀ i j, pos (p i) j = z (i, j)}

/-- Finite decomposition into definable path-connected pieces in a box.
The product metric on real tuples is the maximum metric. -/
def H2 : Prop :=
  letI := FirstOrder.Ring.compatibleRingOfRing ℝ
  ∀ (ι : Type) [Fintype ι] (E : Set (ι → ℝ)),
    Set.Definable (Set.univ : Set ℝ) FirstOrder.Language.ring E →
    ∀ (a : ι → ℝ) (r : ℝ), 0 < r → ∃ pieces : Finset (Set (ι → ℝ)),
      E ∩ ball a r = ⋃ T ∈ pieces, T ∧
      ∀ T ∈ pieces, Set.Definable (Set.univ : Set ℝ) FirstOrder.Language.ring T ∧
        IsPathConnected T

/-- The endpoint consequence of real semialgebraic curve selection. -/
def H3 : Prop :=
  letI := FirstOrder.Ring.compatibleRingOfRing ℝ
  ∀ (ι : Type) [Fintype ι] (T : Set (ι → ℝ)),
    Set.Definable (Set.univ : Set ℝ) FirstOrder.Language.ring T →
    ∀ z ∈ closure T, ∃ y ∈ T, JoinedIn (insert z T) z y

theorem main : H1 → H2 → H3 → OMA.R_wp_connellys_blooming_conjecture_R1.H1 := by
  intro encode decompose selectCurve vertices P hInterior D folded flat hNet S
  letI := FirstOrder.Ring.compatibleRingOfRing ℝ
  obtain ⟨ι, inst, p, he, hrange⟩ := finite_model vertices hInterior D folded flat hNet
  letI : Fintype ι := inst
  let coord : S → (ι × Fin 3 → ℝ) := fun f q => f.val (p q.1) q.2
  have hdef : Set.Definable (Set.univ : Set ℝ) FirstOrder.Language.ring (Set.range coord) := by
    rw [show Set.range coord = _ from hrange]
    exact encode vertices hInterior D folded flat hNet ι p
  letI : LocallyPathConnectedSpace (Set.range coord) := by
    apply local_of_accessible_pieces
    intro a r hr
    obtain ⟨pieces, hcov, hpieces⟩ := decompose _ _ hdef a r hr
    refine ⟨pieces, hcov, ?_⟩
    intro T hT z hz
    obtain ⟨hTdef, hTpc⟩ := hpieces T hT
    exact attach_point hTpc (selectCurve _ T hTdef z hz)
  have hem : Topology.IsEmbedding coord := he
  exact hem.toHomeomorph.symm.isQuotientMap.locallyPathConnectedSpace

end OMA.R_wp_connellys_blooming_conjecture_R1_H1_R1
