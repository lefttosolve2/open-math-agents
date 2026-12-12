import OMAReductions.R_wp_connellys_blooming_conjecture_R1_H2_R2

/-!
# A distance table criterion for a polyhedral net

Credit: @thehalvo

A single distance table can have two classes of placements distinguished by
orientation. Consequently a continuous choice of coordinates is an unnecessary
burden. We work with all realizations at once and use the planar endpoint to
rule out a separation between them. No coordinates have to agree between
different samples.

The finite embedding criterion in H1 is the case of dimension three of
Menger's theorem. See John C. Bowers and Philip L. Bowers, A Menger Redux,
Theorem 1. The formulation allows zero distances between different labels.
-/

namespace OMA.R_wp_connellys_blooming_conjecture_R1_H2_R2_H1_R1

open Set Metric Filter Topology Submodule OMA.S_wp_connellys_blooming_conjecture

/-- Match one vector at a time. Reflection perpendicular to the difference
fixes every vector already matched because its two inner products agree. -/
lemma matchSamples {I : Type} [Fintype I] (u v : I → Space)
    (h : ∀ i j, inner ℝ (u i) (u j) = inner ℝ (v i) (v j)) :
    ∃ L : Space ≃ₗᵢ[ℝ] Space, ∀ i, L (u i) = v i := by
  classical
  suffices ∀ s : Finset I, ∃ L : Space ≃ₗᵢ[ℝ] Space, ∀ i ∈ s, L (u i) = v i by
    obtain ⟨L,hL⟩ := this Finset.univ
    exact ⟨L,fun i => hL i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨L,hL⟩ := ih
    have hn : ‖L (u i)‖ = ‖v i‖ := by
      rw [L.norm_map]
      have hsq := h i i
      rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hsq
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    refine ⟨L.trans (ℝ ∙ (L (u i) - v i))ᗮ.reflection, ?_⟩
    intro j hj
    rw [LinearIsometryEquiv.trans_apply]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact reflection_sub hn
    change (ℝ ∙ (L (u i) - v i))ᗮ.reflection (L (u j)) = v j
    rw [hL _ hj]
    apply reflection_mem_subspace_eq_self
    rw [mem_orthogonal_singleton_iff_inner_right, inner_sub_left, ← hL _ hj,
      L.inner_map_map, h, hL _ hj, sub_self]

lemma matchCentered {I : Type} [Fintype I] (u v : I → Space) (o : I)
    (hu : u o = 0) (hv : v o = 0)
    (h : ∀ i j, dist (u i) (u j) = dist (v i) (v j)) :
    ∃ L : Space ≃ₗᵢ[ℝ] Space, ∀ i, L (u i) = v i := by
  have hn (i : I) : ‖u i‖ = ‖v i‖ := by
    simpa only [hu,hv,dist_zero_right] using h i o
  refine matchSamples u v ?_
  intro i j
  simp only [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    hn, ← dist_eq_norm, h]

/-- For a planar configuration, reflection in its own plane acts trivially.
Vary the normal through nonzero vectors to connect any other reflection
to this one. Append one reflection at a time to cover the orthogonal orbit. -/
lemma planarOrbit {I : Type} (v : I → Space) (h : ∀ i, v i 2 = 0) :
    IsPreconnected (range fun L : Space ≃ₗᵢ[ℝ] Space => fun i => L (v i)) := by
  let N : Set Space := {0}ᶜ
  let n : Space := EuclideanSpace.single 2 1
  have hn : n ∈ N := by
    change n ≠ 0
    have hnorm : ‖n‖ = 1 := by simp [n]
    intro e
    simp [e] at hnorm
  have hc : IsPreconnected N :=
    (isConnected_compl_singleton_of_one_lt_rank
      (Module.one_lt_rank_of_one_lt_finrank (by simp [Space])) (0 : Space)).isPreconnected
  let R (x : Space) := (ℝ ∙ x)ᗮ.reflection
  have fix (i : I) : R n (v i) = v i := by
    apply reflection_mem_subspace_eq_self
    rw [mem_orthogonal_singleton_iff_inner_right]
    simp [n,EuclideanSpace.inner_single_left,h i]
  have hr (i : I) : ContinuousOn (fun x => R x (v i)) N := by
    simp only [R,reflection_orthogonal_apply,reflection_singleton_apply,RCLike.ofReal_real_eq_id,
      id_eq]
    have hd : ContinuousOn (fun x : Space => inner ℝ x (v i) / ‖x‖ ^ 2) N :=
      (continuous_id.inner continuous_const).continuousOn.div
        (continuous_id.norm.pow 2).continuousOn
        (fun x hx => pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
    exact ((continuousOn_const.smul (hd.smul continuousOn_id)).sub continuousOn_const).neg
  apply isPreconnected_of_forall v
  rintro _ ⟨L,rfl⟩
  obtain ⟨l,hlen,rfl⟩ := L.reflections_generate_dim
  clear hlen
  induction l using List.reverseRecOn with
  | nil => exact ⟨{v},singleton_subset_iff.mpr ⟨1,rfl⟩,rfl,rfl,isPreconnected_singleton⟩
  | append_singleton l x ih =>
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    let A := (l.map R).prod
    obtain ⟨t,ht,hv,ha,htc⟩ := ih
    by_cases hx : x = 0
    · have eq : ∀ i, R x (v i) = v i := by
        intro i
        apply reflection_mem_subspace_eq_self
        rw [mem_orthogonal_singleton_iff_inner_right, hx, inner_zero_left]
      refine ⟨t,ht,hv,?_,htc⟩
      change (fun i => A (R x (v i))) ∈ t
      simp only [eq]
      exact ha
    let g (y : Space) := fun i => A (R y (v i))
    have hg : IsPreconnected (g '' N) :=
      hc.image g (continuousOn_pi.mpr fun i => A.continuous.comp_continuousOn (hr i))
    have ha' : (fun i => A (v i)) ∈ g '' N :=
      ⟨n,hn,funext fun i => congrArg A (fix i)⟩
    refine ⟨t ∪ g '' N, union_subset ht ?_, Or.inl hv,
      Or.inr ⟨x,hx,rfl⟩, IsPreconnected.union _ ha ha' htc hg⟩
    rintro _ ⟨y,_,rfl⟩
    exact ⟨A * R y,rfl⟩

/-- For a compact family with symmetries acting transitively on each fibre,
the image of every clopen set is clopen. One preconnected fibre then forces
the whole family to be preconnected. -/
lemma saturatedLift {X Y : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [PreconnectedSpace Y]
    (f : X → Y) (hc : Continuous f) (hs : Function.Surjective f)
    (trans : ∀ x y, f x = f y → ∃ g : C(X,X), g x = y ∧ ∀ z, f (g z) = f z)
    (b : X) (base : IsPreconnected (f ⁻¹' {f b})) : PreconnectedSpace X := by
  have ho : IsOpenMap f := by
    intro U hU
    apply (hc.isClosedMap.isQuotientMap hc hs).isCoinducing.isOpen_preimage.mp
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨y,hy,e⟩
    obtain ⟨g,hg,hfg⟩ := trans x y e.symm
    have h : g ⁻¹' U ∈ 𝓝 x := g.continuous.continuousAt (hU.mem_nhds (hg.symm ▸ hy))
    exact mem_of_superset h fun z hz => ⟨g z,hz,hfg z⟩
  have meets (U : Set X) (hU : IsClopen U) (hu : U.Nonempty) :
      (f ⁻¹' {f b} ∩ U).Nonempty := by
    have hV : IsClopen (f '' U) := ⟨hc.isClosedMap U hU.isClosed,ho U hU.isOpen⟩
    have hb : f b ∈ f '' U := (hV.eq_univ (hu.image f)).symm ▸ mem_univ _
    obtain ⟨x,hx,eq⟩ := hb
    exact ⟨x,eq,hx⟩
  rw [preconnectedSpace_iff_clopen]
  intro U hU
  by_cases h : U.Nonempty
  · right
    by_contra hne
    obtain ⟨x,hb,hx⟩ := meets _ hU.compl (nonempty_compl.mpr hne)
    exact hx (base.subset_isClopen hU (meets U hU h) hb)
  · exact Or.inl (not_nonempty_iff_eq_empty.mp h)

/-- With one label at the origin the distance map has compact domain.
The fibre over the planar table is the orbit treated above. -/
lemma liftTables {I : Type} [Fintype I] (o : I) (v : I → Space)
    (h0 : v o = 0) (hp : ∀ i, v i 2 = 0)
    (S : Set (I → I → ℝ)) (hc : IsCompact S) (hs : IsPreconnected S)
    (hv : (fun i j => dist (v i) (v j)) ∈ S)
    (M : ℝ) (bound : ∀ d ∈ S, ∀ i j, d i j ≤ M)
    (realize : ∀ d ∈ S, ∃ u : I → Space, ∀ i j, dist (u i) (u j) = d i j) :
    let K := {u : I → Space | u o = 0 ∧ (fun i j => dist (u i) (u j)) ∈ S}
    IsCompact K ∧ IsPreconnected K := by
  let D (u : I → Space) := fun i j => dist (u i) (u j)
  have hd : Continuous D := continuous_pi fun i =>
    continuous_pi fun j => (continuous_apply i).dist (continuous_apply j)
  let K := {u : I → Space | u o = 0 ∧ D u ∈ S}
  have hk : IsCompact K := by
    have hu : IsClosed K :=
      (isClosed_eq (continuous_apply o) continuous_const).inter (hc.isClosed.preimage hd)
    apply (isCompact_univ_pi (fun _ : I => isCompact_closedBall (0 : Space) M)).of_isClosed_subset hu
    intro u h i _
    exact mem_closedBall.mpr (by rw [← h.1]; exact bound (D u) h.2 i o)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hs
  let f (x : K) : S := ⟨D x,x.property.2⟩
  have hf : Continuous f := (hd.comp continuous_subtype_val).subtype_mk _
  have onto : Function.Surjective f := by
    intro d
    obtain ⟨u,hu⟩ := realize d d.property
    have he : D (fun i => u i - u o) = d.val := by
      funext i j
      exact (dist_sub_right _ _ _).trans (hu i j)
    exact ⟨⟨_, sub_self (u o), he.symm ▸ d.property⟩, Subtype.ext he⟩
  let act (L : Space ≃ₗᵢ[ℝ] Space) (x : K) : K :=
    ⟨fun i => L (x.val i), by simp only [x.property.1,map_zero], by
      simpa only [D,L.isometry.dist_eq] using x.property.2⟩
  have heq (L : Space ≃ₗᵢ[ℝ] Space) (x : K) : f (act L x) = f x :=
    Subtype.ext (funext fun i => funext fun j => L.isometry.dist_eq _ _)
  have matchK (x y : K) (e : f x = f y) : ∃ L, act L x = y := by
    obtain ⟨L,hL⟩ := matchCentered x.val y.val o x.property.1 y.property.1
      (fun i j => congrFun (congrFun (congrArg Subtype.val e) i) j)
    exact ⟨L,Subtype.ext (funext hL)⟩
  let b : K := ⟨v,h0,hv⟩
  refine ⟨hk,?_⟩
  apply isPreconnected_iff_preconnectedSpace.mpr
  apply saturatedLift f hf onto _ b
  · apply IsInducing.subtypeVal.isPreconnected_image.mp
    have e : Subtype.val '' (f ⁻¹' {f b}) =
        range (fun L : Space ≃ₗᵢ[ℝ] Space => fun i => L (v i)) := by
      ext u
      constructor
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨L,rfl⟩ := matchK b x (Eq.symm hx)
        exact ⟨L,rfl⟩
      · rintro ⟨L,rfl⟩
        exact ⟨act L b,heq L b,rfl⟩
    rw [e]
    exact planarOrbit v hp
  · intro x y h
    obtain ⟨L,e⟩ := matchK x y h
    have ha : Continuous (act L) := (continuous_pi fun i =>
      L.continuous.comp ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _
    exact ⟨⟨act L,ha⟩,e,heq L⟩

/-- Restore the position of the chosen label using a separate translation
parameter. Apply the existing rounding theorem to all labels of the sample. -/
lemma tablesCut {I : Type} [MetricSpace I] [Fintype I] (o : I)
    {r M : ℝ} (lo hi : I → I → ℝ)
    (A B : I → closedBall (0 : Space) (M + r))
    (ha : (A o).val ∈ closedBall (0 : Space) r)
    (hb : (B o).val ∈ closedBall (0 : Space) r)
    (hp : ∀ i, (B i).val 2 = 0)
    (S : Set (I → I → ℝ)) (hc : IsCompact S) (hs : IsPreconnected S)
    (hA : (fun i j => dist (A i) (A j)) ∈ S)
    (hB : (fun i j => dist (B i) (B j)) ∈ S)
    (bound : ∀ d ∈ S, ∀ i j, (lo i j ≤ d i j ∧ d i j ≤ hi i j) ∧ d i j ≤ M)
    (realize : ∀ d ∈ S, ∃ u : I → Space, ∀ i j, dist (u i) (u j) = d i j) :
    ∀ ε : ℝ, 0 < ε → ∀ V : Finset (closedBall (0 : Space) (M + r)),
      (∀ y, ∃ v ∈ V, dist y v ≤ ε / 4) →
      ∀ ends : ∀ i : I, A i ∈ V ∧ B i ∈ V,
      let ok := fun f : I → V => ∀ i j,
        lo i j ≤ dist (f i) (f j) + ε ∧ dist (f i) (f j) ≤ hi i j + ε
      ∀ c : (I → V) → Prop, c (fun i => ⟨A i,(ends i).1⟩) →
        ¬ c (fun i => ⟨B i,(ends i).2⟩) →
        ∃ f g : I → V, c f ∧ ¬ c g ∧ ok f ∧ ok g ∧ ∀ i, dist (f i) (g i) ≤ ε := by
  classical
  let Y := closedBall (0 : Space) (M + r)
  let D (u : I → Space) := fun i j => dist (u i) (u j)
  let K := {u : I → Space | u o = 0 ∧ D u ∈ S}
  let center (f : I → Y) := fun i => (f i).val - (f o).val
  have mem (f : I → Y) (hf : (fun i j => dist (f i) (f j)) ∈ S) : center f ∈ K := by
    refine ⟨sub_self _,?_⟩
    simpa only [D,center,dist_sub_right] using! hf
  obtain ⟨hk,hp'⟩ := liftTables o (center B) (mem B hB).1
    (by intro i; simp [center,hp]) S hc hs (mem B hB).2 M
    (fun d hd i j => (bound d hd i j).2) realize
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hp'
  let C := closedBall (0 : Space) r
  let : CompactSpace C := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp isPreconnected_closedBall
  let Z := K × C
  let a : Z := (⟨center A,mem A hA⟩,⟨_,ha⟩)
  let b : Z := (⟨center B,mem B hB⟩,⟨_,hb⟩)
  have radius (z : Z) (i : I) : z.1.val i + z.2.val ∈ Y := by
    have h := (bound (D z.1.val) z.1.property.2 i o).2
    change dist (z.1.val i) (z.1.val o) ≤ M at h
    rw [z.1.property.1,dist_zero_right] at h
    exact mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans
      (add_le_add h (mem_closedBall_zero_iff.mp z.2.property)))
  let u (z : Z) (i : I) : Y := ⟨_,radius z i⟩
  have cont : Continuous (fun p : Z × I => u p.1 p.2) := by
    apply continuous_prod_of_discrete_right.mpr
    intro i
    exact (((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).add
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have good (z : Z) (i j : I) :
      lo i j ≤ dist (u z i) (u z j) ∧ dist (u z i) (u z j) ≤ hi i j := by
    change lo i j ≤ dist (z.1.val i + z.2.val) (z.1.val j + z.2.val) ∧
      dist (z.1.val i + z.2.val) (z.1.val j + z.2.val) ≤ hi i j
    rw [dist_add_right]
    exact (bound (D z.1.val) z.1.property.2 i j).1
  have ea : u a = A := funext fun i => Subtype.ext (sub_add_cancel _ _)
  have eb : u b = B := funext fun i => Subtype.ext (sub_add_cancel _ _)
  have cut := OMA.R_wp_connellys_blooming_conjecture_R1_H2_R2.round_family
    lo hi u cont good a b (Finset.univ : Finset I)
  rw [ea,eb] at cut
  intro ε hε V cover ends ok c ca cb
  let e (i : I) : (Finset.univ : Finset I) := ⟨i,Finset.mem_univ i⟩
  obtain ⟨f,g,hf,hg,of',og,close⟩ := cut ε hε V cover (fun i => ends i.val)
    (fun f => c (f ∘ e)) ca cb
  exact ⟨f ∘ e,g ∘ e,hf,hg,fun i j => of' (e i) (e j),
    fun i j => og (e i) (e j),fun i => close (e i)⟩

/-- Menger's criterion for finite distance tables in Euclidean space of dimension three.
Coincident labels are allowed, so this applies to points on opposite banks of a cut. -/
def H1 : Prop :=
  ∀ (I : Type) [Fintype I] (d : I → I → ℝ),
    (∀ U : Finset I, U.card ≤ 6 →
      ∃ p : I → Space, ∀ i ∈ U, ∀ j ∈ U, dist (p i) (p j) = d i j) →
    ∃ p : I → Space, ∀ i j, dist (p i) (p j) = d i j

/-- For each sample, connect the endpoint distance tables inside the prescribed
intervals. Each six labels can use its own coordinates at each table. -/
def H2 : Prop :=
  ∀ (vertices : Finset Space), let P := convexHull ℝ (vertices : Set Space)
    (interior P).Nonempty → ∀ (D : Set Paper) (folded flat : Paper → Space),
    IsNet P D folded flat → InjOn flat D →
    ∃ (M : ℝ) (lo hi : D → D → ℝ), 0 ≤ M ∧
      (∀ x, Tendsto (hi x) (𝓝 x) (𝓝 0)) ∧
      (∀ x y : D, x.val ∈ interior D → x ≠ y → 0 < lo x y) ∧
      (∀ F : Set Space, IsExposed ℝ P F → Module.finrank ℝ (vectorSpan ℝ F) = 2 →
        ∀ U : Set Paper, IsPreconnected U → U ⊆ interior D →
          MapsTo folded U (intrinsicInterior ℝ F) →
          ∀ x y : D, x.val ∈ U → y.val ∈ U →
            lo x y = dist (folded x) (folded y) ∧ hi x y = lo x y) ∧
      ∀ T : Finset D, ∃ S : Set (T → T → ℝ),
        IsCompact S ∧ IsPreconnected S ∧
        (fun i j : T => dist (folded i) (folded j)) ∈ S ∧
        (fun i j : T => dist (flat i) (flat j)) ∈ S ∧
        (∀ d ∈ S, ∀ i j : T, (lo i j ≤ d i j ∧ d i j ≤ hi i j) ∧ d i j ≤ M) ∧
        ∀ d ∈ S, ∀ U : Finset T, U.card ≤ 6 →
          ∃ p : T → Space, ∀ i ∈ U, ∀ j ∈ U, dist (p i) (p j) = d i j

theorem main : H1 → H2 → OMA.R_wp_connellys_blooming_conjecture_R1_H2_R2.H1 := by
  classical
  intro menger tables vertices P full D folded flat net inj
  obtain ⟨M,lo,hi,hM,hd,hsep,hrigid,hs⟩ := tables vertices full D folded flat net inj
  obtain ⟨homeo⟩ := net.1.1
  have hD : IsCompact D := isCompact_iff_compactSpace.mpr homeo.symm.compactSpace
  have hbound := ((hD.image_of_continuousOn net.1.2.1).union
    (hD.image_of_continuousOn net.2.2.2.1)).isBounded
  obtain ⟨r,hr⟩ := (isBounded_iff_subset_closedBall (0 : Space)).mp hbound
  have ha (x : D) : folded x ∈ closedBall (0 : Space) r :=
    hr (Or.inl (mem_image_of_mem _ x.property))
  have hb (x : D) : flat x ∈ closedBall (0 : Space) r :=
    hr (Or.inr (mem_image_of_mem _ x.property))
  have le : r ≤ M + r := le_add_of_nonneg_left hM
  let A (x : D) : closedBall (0 : Space) (M + r) := ⟨_,closedBall_subset_closedBall le (ha x)⟩
  let B (x : D) : closedBall (0 : Space) (M + r) := ⟨_,closedBall_subset_closedBall le (hb x)⟩
  refine ⟨M + r,lo,hi,A,B,fun _ => ⟨rfl,rfl⟩,hd,hsep,hrigid,?_,?_⟩
  · intro x y
    let T : Finset D := {x,y}
    let i : T := ⟨x,by simp [T]⟩
    let j : T := ⟨y,by simp [T]⟩
    obtain ⟨S,_,_,hA,hB,bound,_⟩ := hs T
    exact ⟨(bound _ hA i j).1,(bound _ hB i j).1⟩
  · intro T
    by_cases ht : T.Nonempty
    · obtain ⟨o,ho⟩ := ht
      obtain ⟨S,hc,hp,hA,hB,bound,hsmall⟩ := hs T
      exact tablesCut (⟨o,ho⟩ : T) (fun i j => lo i j) (fun i j => hi i j)
        (fun i => A i) (fun i => B i) (ha o) (hb o)
        (fun i => net.2.2.2.2.2.2 i i.val.property) S hc hp hA hB bound
        (fun d h => menger T d (hsmall d h))
    · intro ε _ V _ ends _ c h₁ h₂
      apply False.elim
      apply h₂
      have e : (fun x : T => (⟨A x,(ends x).1⟩ : V)) =
          (fun x : T => (⟨B x,(ends x).2⟩ : V)) :=
        funext fun x => (ht ⟨x.val,x.property⟩).elim
      exact e ▸ h₁

end OMA.R_wp_connellys_blooming_conjecture_R1_H2_R2_H1_R1
