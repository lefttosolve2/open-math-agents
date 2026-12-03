import OMAReductions.R_oeis_a290653_R1_H1_R1

/-!
The common-frame proof below is reused from @csjune's merged
`proofs/oeis-a290653.R2.H1.lean`, together with the distance, scaling and
diameter lemmas from `reductions/oeis-a290653.R2.lean`. The area, lower-bound
and barycentric feasibility arguments follow that construction.
-/
open Set MeasureTheory OMA.S_oeis_a290653

namespace FrameGeometry
theorem scaled_distance (k : ℝ) (v x y : Plane) :
    dist (k • x + v) (k • y + v) = |k| * dist x y := by
  rw [dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, dist_eq_norm]

theorem scaled_triangle {L : ℝ} {S : Set Plane} (outer : IsEquilateralTriangle L S)
    {k : ℝ} (hk : k ≠ 0) (v : Plane) :
    IsEquilateralTriangle (|k| * L) ((fun x => k • x + v) '' S) := by
  obtain ⟨hs,p,q,r,pq,qr,rp,rfl⟩ := outer
  let F : Plane →ᵃ[ℝ] Plane :=
    (LinearMap.lsmul ℝ Plane k).toAffineMap + AffineMap.const ℝ Plane v
  refine ⟨mul_pos (abs_pos.mpr hk) hs, k • p+v,k • q+v,k • r+v,
    by rw [scaled_distance,pq],by rw [scaled_distance,qr],by rw [scaled_distance,rp],?_⟩
  have image := F.image_convexHull {p,q,r}
  simp only [Set.image_insert_eq,Set.image_singleton] at image
  exact image

theorem triangle_diameter {L : ℝ} {S : Set Plane} (outer : IsEquilateralTriangle L S) :
    Metric.diam S = L := by
  obtain ⟨pos,p,q,r,pq,qr,rp,rfl⟩ := outer
  rw [convexHull_diam]
  refine le_antisymm (Metric.diam_le_of_forall_dist_le pos.le ?_) ?_
  · intro x hx y hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
    rcases hx with (rfl|rfl|rfl) <;> rcases hy with (rfl|rfl|rfl) <;> grind [dist_comm,dist_self]
  · rw [← pq]
    exact Metric.dist_le_diam_of_mem (Set.toFinite _).isBounded (by simp) (by simp)

end FrameGeometry

open Set MeasureTheory OMA.S_oeis_a290653

namespace TriangleContacts

private lemma proper_line (x y : Plane) : line[ℝ,x,y] ≠ ⊤ := by
  intro h
  have dim := (collinear_pair ℝ x y).finrank_le_one
  rw [← direction_affineSpan, h] at dim
  rw [AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at dim
  omega

/-- Any two points of an open convex planar set avoiding a given finite set
can be joined inside the set by a broken line avoiding those points. -/
theorem joined_away {U : Set Plane} (ho : IsOpen U) (hc : Convex ℝ U)
    (V : Finset Plane) {x y : Plane} (hx : x ∈ U \ (V : Set Plane))
    (hy : y ∈ U \ (V : Set Plane)) : JoinedIn (U \ (V : Set Plane)) x y := by
  classical
  let blocked (t : Plane) : Set Plane := ⋃ v : (V : Set Plane), (line[ℝ,t,v.val] : Set Plane)
  have null (t : Plane) : volume (blocked t) = 0 := measure_iUnion_null fun v =>
    Measure.addHaar_affineSubspace volume _ (proper_line t v.val)
  have pos := ho.measure_pos volume (Set.nonempty_of_mem hx.1)
  have outside : ¬ U ⊆ blocked x ∪ blocked y := fun h => pos.ne'
    (measure_mono_null h (measure_union_null (null x) (null y)))
  obtain ⟨z, hz, havoid⟩ := Set.not_subset.mp outside
  have path (t : Plane) (ht : t ∈ U \ (V : Set Plane)) (good : z ∉ blocked t) :
      JoinedIn (U \ (V : Set Plane)) t z := by
    apply JoinedIn.of_segment_subset
    intro v hv
    refine ⟨hc.segment_subset ht.1 hz hv, ?_⟩
    intro hvV
    have col := (mem_segment_iff_wbtw.mp hv).collinear
    have ne : t ≠ v := fun eq => ht.2 (eq ▸ hvV)
    have hit : z ∈ line[ℝ,t,v] :=
      col.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) ne
    exact good (Set.mem_iUnion.mpr ⟨⟨v,hvV⟩,hit⟩)
  exact (path x hx fun h => havoid (Or.inl h)).trans (path y hy fun h => havoid (Or.inr h)).symm

/-- A property passed across every nonvertex contact propagates to all members
of a finite closed cover, provided each one meets the punctured region. -/
theorem propagate {ι : Type*} [Finite ι] {U : Set Plane} (ho : IsOpen U) (hc : Convex ℝ U)
    (V : Finset Plane) (T : ι → Set Plane) (closed : ∀ i, IsClosed (T i))
    (cover : U ⊆ ⋃ i, T i) (meets : ∀ i, ((U \ (V : Set Plane)) ∩ T i).Nonempty)
    (P : ι → Prop) (step : ∀ i j, ∀ z ∈ U \ (V : Set Plane), z ∈ T i → z ∈ T j → P i → P j)
    {i j : ι} (hi : P i) : P j := by
  classical
  by_contra hj
  let D := U \ (V : Set Plane)
  obtain ⟨x, hx, hxi⟩ := meets i
  obtain ⟨y, hy, hyj⟩ := meets j
  have connected : IsPathConnected D := ⟨x,hx,fun t ht => joined_away ho hc V hx ht⟩
  let yes := ⋃ k : {k // P k}, T k.val
  let no := ⋃ k : {k // ¬ P k}, T k.val
  have left : IsClosed yes := isClosed_iUnion_of_finite fun k => closed k.val
  have right : IsClosed no := isClosed_iUnion_of_finite fun k => closed k.val
  have covered : D ⊆ yes ∪ no := by
    intro z hz
    obtain ⟨k, ht⟩ := Set.mem_iUnion.mp (cover hz.1)
    by_cases hk : P k
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨k,hk⟩,ht⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨k,hk⟩,ht⟩)
  obtain ⟨z, hz, za, zb⟩ := isPreconnected_closed_iff.mp connected.isConnected.isPreconnected
    yes no left right covered ⟨x,hx,Set.mem_iUnion.mpr ⟨⟨i,hi⟩,hxi⟩⟩
      ⟨y,hy,Set.mem_iUnion.mpr ⟨⟨j,hj⟩,hyj⟩⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp za
  obtain ⟨b, hb⟩ := Set.mem_iUnion.mp zb
  exact b.prop (step a.val b.val z hz ha hb a.prop)

/-- Positive side length forces full affine dimension, including for real vertices. -/
theorem triangle_facts {s : ℝ} {T : Set Plane} (h : IsEquilateralTriangle s T) :
    IsClosed T ∧ Convex ℝ T ∧ (interior T).Nonempty := by
  obtain ⟨hs,p,q,r,hpq,hqr,hrp,rfl⟩ := h
  refine ⟨(Set.toFinite _).isClosed_convexHull ℝ,convex_convexHull _ _,?_⟩
  have hi : AffineIndependent ℝ ![p,q,r] := affineIndependent_iff_not_collinear_set.mpr (by
    intro col
    have hpr := (dist_comm p r).trans hrp
    have hqp := (dist_comm q p).trans hpq
    have hrq := (dist_comm r q).trans hqr
    rcases col.wbtw_or_wbtw_or_wbtw with w|w|w <;>
      have eq := dist_add_dist_eq_iff.mpr w <;> linarith)
  have span := hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
  simp_rw [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq] at span
  exact span

/-- For an actual dissection the graph joining tiles at nonvertex contacts in
the outer interior is connected.  The finite exceptional set may be chosen freely. -/
theorem dissection_propagate {n : ℕ} {L : ℝ} {S : Set Plane} {s : Fin n → ℕ}
    {T : Fin n → Set Plane} (outer : IsEquilateralTriangle L S)
    (tiles : ∀ i, IsEquilateralTriangle (s i : ℝ) (T i)) (union_eq : ⋃ i, T i = S)
    (V : Finset Plane) (P : Fin n → Prop)
    (step : ∀ i j, ∀ z ∈ interior S \ (V : Set Plane), z ∈ T i → z ∈ T j → P i → P j)
    {i j : Fin n} (hi : P i) : P j := by
  classical
  have incl (k : Fin n) : T k ⊆ S := union_eq ▸ Set.subset_iUnion T k
  apply propagate isOpen_interior (triangle_facts outer).2.1.interior V T
    (fun k => (triangle_facts (tiles k)).1) (union_eq.symm ▸ interior_subset) _ P step hi
  intro k
  have pos := isOpen_interior.measure_pos volume (triangle_facts (tiles k)).2.2
  have outside : ¬ interior (T k) ⊆ (V : Set Plane) := fun h => pos.ne'
    (measure_mono_null h (V.finite_toSet.measure_zero _))
  obtain ⟨z,hz,hv⟩ := Set.not_subset.mp outside
  exact ⟨z,⟨interior_mono (incl k) hz,hv⟩,interior_subset hz⟩

/-- A nonvertex maximizer in a polytope forces two distinct vertices on its
supporting hyperplane.  No generic-position assumption is needed. -/
theorem exposed_vertices {A : Set Plane} {z : Plane} (hz : z ∈ convexHull ℝ A)
    (nonvertex : z ∉ A) (f : StrongDual ℝ Plane) (bound : ∀ x ∈ A, f x ≤ f z) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ f x = f z ∧ f y = f z := by
  classical
  have reaches : ∃ u ∈ A, f u = f z := by
    by_contra! none
    have low : Convex ℝ {x : Plane | f x < f z} := (convex_Iio _).linear_preimage f.toLinearMap
    have hzlow := convexHull_min (fun x hx => (bound x hx).lt_of_ne (none x hx)) low hz
    exact (lt_irrefl (f z)) hzlow
  obtain ⟨u,hu,hfu⟩ := reaches
  by_contra! one
  let K : Set Plane := {x | f x < f z ∨ x = u}
  have convexK : Convex ℝ K := by
    apply convex_iff_openSegment_subset.mpr
    rintro x (hx|rfl) y (hy|rfl) _ ⟨a,b,ha,hb,hab,rfl⟩
    · left
      simp only [map_add, map_smul, smul_eq_mul]
      nlinarith [congrArg (fun t : ℝ => t * f z) hab, mul_pos ha (sub_pos.mpr hx),
        mul_pos hb (sub_pos.mpr hy)]
    · left
      simp only [map_add, map_smul, smul_eq_mul, hfu]
      nlinarith [congrArg (fun t : ℝ => t * f z) hab, mul_pos ha (sub_pos.mpr hx)]
    · left
      simp only [map_add, map_smul, smul_eq_mul, hfu]
      nlinarith [congrArg (fun t : ℝ => t * f z) hab, mul_pos hb (sub_pos.mpr hy)]
    · right
      rw [← add_smul,hab,one_smul]
  have sub : A ⊆ K := by
    intro x hx
    rcases (bound x hx).lt_or_eq with lt|eq
    · exact Or.inl lt
    · exact Or.inr (by
        by_contra h
        exact one u hu x hx (Ne.symm h) hfu eq)
  rcases convexHull_min sub convexK hz with lt|eq
  · exact (lt_irrefl _) lt
  · exact nonvertex (eq ▸ hu)

/-- Nonzero functionals constant on a line between distinct vertices.
For a triangle these encode precisely its three unoriented edge directions. -/
def edgeNormals (V : Set Plane) : Set (StrongDual ℝ Plane) :=
  {f | f ≠ 0 ∧ ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ f x = f y}

/-- Distinct tiles meeting away from both vertex sets have parallel edges. -/
theorem contact_normal {A B VA VB : Set Plane} {z : Plane}
    (ha : A = convexHull ℝ VA) (hb : B = convexHull ℝ VB)
    (ia : (interior A).Nonempty) (ib : (interior B).Nonempty)
    (dis : Disjoint (interior A) (interior B)) (za : z ∈ A) (zb : z ∈ B)
    (nva : z ∉ VA) (nvb : z ∉ VB) : (edgeNormals VA ∩ edgeNormals VB).Nonempty := by
  have ca : Convex ℝ A := ha ▸ convex_convexHull ℝ VA
  have cb : Convex ℝ B := hb ▸ convex_convexHull ℝ VB
  have sub : interior B ⊆ (interior A)ᶜ := fun x h hx => Set.disjoint_left.mp dis hx h
  have cls : closure (interior B) ⊆ (interior A)ᶜ := closure_minimal sub isOpen_interior.isClosed_compl
  rw [cb.closure_interior_eq_closure_of_nonempty_interior ib] at cls
  have sep : Disjoint (interior A) B :=
    Set.disjoint_left.mpr fun _ hx hy => cls (subset_closure hy) hx
  obtain ⟨f,c,hn,lo,up⟩ := geometric_hahn_banach_of_nonempty_interior ca cb sep ia ⟨z,zb⟩
  have eq := le_antisymm (lo z za) (up z zb)
  obtain ⟨p,hp,q,hq,hpq,ep,eq'⟩ := exposed_vertices (ha ▸ za) nva f (by
    intro x hx
    rw [eq]
    exact lo x (ha ▸ subset_convexHull ℝ VA hx))
  obtain ⟨u,hu,v,hv,huv,eu,ev⟩ := exposed_vertices (hb ▸ zb) nvb (-f) (by
    intro x hx
    change -f x ≤ -f z
    rw [eq]
    exact neg_le_neg (up x (hb ▸ subset_convexHull ℝ VB hx)))
  refine ⟨f,⟨hn,p,hp,q,hq,hpq,ep.trans eq'.symm⟩,hn,u,hu,v,hv,huv,?_⟩
  exact neg_injective (eu.trans ev.symm)

/-- In every geometric dissection, any two tiles can be joined by a chain
of tiles with shared unoriented edge directions. -/
theorem edge_chain {n : ℕ} {L : ℝ} {S : Set Plane} {s : Fin n → ℕ}
    {T : Fin n → Set Plane} (outer : IsEquilateralTriangle L S)
    (tiles : ∀ i, IsEquilateralTriangle (s i : ℝ) (T i)) (union_eq : ⋃ i, T i = S)
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (V : Fin n → Finset Plane) (hull : ∀ i, T i = convexHull ℝ (V i : Set Plane))
    (i j : Fin n) :
    Relation.ReflTransGen (fun a b => (edgeNormals (V a) ∩ edgeNormals (V b)).Nonempty) i j := by
  classical
  let allV := Finset.univ.biUnion V
  have avoids {z : Plane} (hz : z ∉ (allV : Set Plane)) (k : Fin n) : z ∉ (V k : Set Plane) :=
    fun h => hz (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ k,h⟩)
  apply dissection_propagate outer tiles union_eq allV _ _ (Relation.ReflTransGen.refl (a := i))
  intro a b z hz za zb path
  by_cases eq : a = b
  · exact eq ▸ path
  · exact path.tail (contact_normal (hull a) (hull b) (triangle_facts (tiles a)).2.2
      (triangle_facts (tiles b)).2.2 (dis a b eq) za zb (avoids hz.2 a) (avoids hz.2 b))

/-- Two finite vertex configurations are related by a translation and a
nonzero signed scalar dilation. -/
def Homothetic (A B : Set Plane) : Prop :=
  ∃ (k : ℝ) (_ : k ≠ 0) (v : Plane), B = (fun x => k • x + v) '' A

theorem Homothetic.refl (A : Set Plane) : Homothetic A A :=
  ⟨1,one_ne_zero,0,by simp⟩

theorem Homothetic.trans {A B C : Set Plane} (h : Homothetic A B) (g : Homothetic B C) :
    Homothetic A C := by
  obtain ⟨k,hk,v,rfl⟩ := h
  obtain ⟨l,hl,w,rfl⟩ := g
  refine ⟨l*k,mul_ne_zero hl hk,l • v+w,?_⟩
  simp [Set.image_image, smul_add, smul_smul, add_assoc]

private theorem along_kernel (f : StrongDual ℝ Plane) (hn : f ≠ 0) {a b d e : Plane}
    (hab : a ≠ b) (hde : d ≠ e) (ha : f a = f b) (hd : f d = f e) :
    ∃ k : ℝ, k ≠ 0 ∧ k • (b-a) = e-d := by
  have hn' : f.toLinearMap ≠ 0 := fun h => hn (by ext x; exact LinearMap.congr_fun h x)
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero hn'
  rw [finrank_euclideanSpace_fin] at dim
  let v : f.toLinearMap.ker := ⟨b-a,by change f (b-a) = 0; rw [map_sub,ha,sub_self]⟩
  let w : f.toLinearMap.ker := ⟨e-d,by change f (e-d) = 0; rw [map_sub,hd,sub_self]⟩
  have nz : v ≠ 0 := fun eq => hab ((sub_eq_zero.mp (congrArg Subtype.val eq)).symm)
  obtain ⟨k,hk⟩ := (finrank_eq_one_iff_of_nonzero' (K := ℝ) v nz).mp (by omega) w
  have raw : k • (b-a) = e-d := congrArg Subtype.val hk
  exact ⟨k,fun zero => hde (sub_eq_zero.mp (by simpa [zero] using raw.symm)).symm,raw⟩

/-- A parallel pair of sides fixes the whole unoriented equilateral frame.
Once the first two vertices match, the third lies at one of two circle
intersections, interchanged by central reflection about the side midpoint. -/
theorem parallel_triangles {a b c d e t : Plane} (hab : a ≠ b) (hde : d ≠ e)
    (ca : dist c a = dist a b) (cb : dist c b = dist a b)
    (td : dist t d = dist d e) (te : dist t e = dist d e)
    (f : StrongDual ℝ Plane) (hf : f ≠ 0) (fab : f a = f b) (fde : f d = f e) :
    Homothetic {a,b,c} {d,e,t} := by
  obtain ⟨k,hk,parallel⟩ := along_kernel f hf hab hde fab fde
  let v := d - k • a
  let w := k • c + v
  have fa : k • a + v = d := by dsimp [v]; abel
  have fb : k • b + v = e := by rw [smul_sub] at parallel; dsimp [v]; rw [← sub_add_cancel e d,← parallel]; abel
  have len : dist d e = |k| * dist a b := by simpa only [fa,fb] using FrameGeometry.scaled_distance k v a b
  have wd : dist w d = dist d e := by simpa only [w,fa,ca,← len] using FrameGeometry.scaled_distance k v c a
  have we : dist w e = dist d e := by simpa only [w,fb,cb,← len] using FrameGeometry.scaled_distance k v c b
  let w' := d+e-w
  have wd' : dist w' d = dist d e := by
    rw [← we, dist_comm w e, dist_eq_norm, dist_eq_norm]
    congr 1
    dsimp [w']; abel
  have we' : dist w' e = dist d e := by
    rw [← wd, dist_comm w d, dist_eq_norm, dist_eq_norm]
    congr 1
    dsimp [w']; abel
  have different : w ≠ w' := by
    intro eq
    have sum : d+e = w+w := sub_eq_iff_eq_add.mp eq.symm
    have mid : midpoint ℝ d e = w := by
      rw [midpoint_eq_smul_add, sum, ← two_smul ℝ w, smul_smul]
      norm_num
    have len' := dist_midpoint_left (𝕜 := ℝ) d e
    rw [mid,wd,Real.norm_two] at len'
    linarith [dist_pos.mpr hde]
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin
    hde different wd wd' td we we' te with h|h
  · refine ⟨k,hk,v,?_⟩
    simp only [Set.image_insert_eq,Set.image_singleton,fa,fb,h,w]
  · let v' := d+e-v
    have ga : -k • a+v' = e := by rw [neg_smul]; dsimp [v']; rw [← fa]; abel
    have gb : -k • b+v' = d := by rw [neg_smul]; dsimp [v']; rw [← fb]; abel
    have gc : -k • c+v' = w' := by rw [neg_smul]; dsimp [v',w',w]; abel
    refine ⟨-k,neg_ne_zero.mpr hk,v',?_⟩
    simp only [Set.image_insert_eq,Set.image_singleton,ga,gb,gc,h]
    exact Set.insert_comm _ _ _

def Regular (V : Set Plane) : Prop :=
  ∃ (s : ℝ) (p q r : Plane), 0 < s ∧ V = {p,q,r} ∧
    dist p q = s ∧ dist q r = s ∧ dist r p = s

private theorem edge_vertices {V : Set Plane} (regular : Regular V) {f : StrongDual ℝ Plane}
    (edge : f ∈ edgeNormals V) : ∃ a b c : Plane, V = {a,b,c} ∧ a ≠ b ∧ f a = f b ∧
    dist c a = dist a b ∧ dist c b = dist a b := by
  obtain ⟨s,p,q,r,hs,rfl,pq,qr,rp⟩ := regular
  obtain ⟨_,a,ha,b,hb,hab,ef⟩ := edge
  have qp := (dist_comm q p).trans pq
  have rq := (dist_comm r q).trans qr
  have pr := (dist_comm p r).trans rp
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
  rcases ha with (rfl|rfl|rfl) <;> rcases hb with (rfl|rfl|rfl) <;> try contradiction
  all_goals first
    | exact ⟨_,_,p,(by ext x; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto),
        hab,ef,(by grind),(by grind)⟩
    | exact ⟨_,_,q,(by ext x; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto),
        hab,ef,(by grind),(by grind)⟩
    | exact ⟨_,_,r,(by ext x; simp only [Set.mem_insert_iff,Set.mem_singleton_iff] <;> tauto),
        hab,ef,(by grind),(by grind)⟩

theorem edge_rigidity {A B : Set Plane} (ra : Regular A) (rb : Regular B)
    (h : (edgeNormals A ∩ edgeNormals B).Nonempty) : Homothetic A B := by
  obtain ⟨f,ha,hb⟩ := h
  obtain ⟨a,b,c,va,ab,fa,ca,cb⟩ := edge_vertices ra ha
  obtain ⟨d,e,t,vb,de,fd,td,te⟩ := edge_vertices rb hb
  rw [va,vb]
  exact parallel_triangles ab de ca cb td te f ha.1 fa fd

theorem Homothetic.hull {A B : Set Plane} (h : Homothetic A B) :
    Homothetic (convexHull ℝ A) (convexHull ℝ B) := by
  obtain ⟨k,hk,v,rfl⟩ := h
  let F : Plane →ᵃ[ℝ] Plane :=
    (LinearMap.lsmul ℝ Plane k).toAffineMap + AffineMap.const ℝ Plane v
  exact ⟨k,hk,v,(F.image_convexHull A).symm⟩

private theorem regular_vertices {s : ℝ} {T : Set Plane} (tile : IsEquilateralTriangle s T) :
    ∃ V : Finset Plane, Regular (V : Set Plane) ∧ T = convexHull ℝ (V : Set Plane) := by
  classical
  obtain ⟨hs,p,q,r,pq,qr,rp,h⟩ := tile
  refine ⟨{p,q,r},⟨s,p,q,r,hs,by simp,pq,qr,rp⟩,?_⟩
  simpa using h

/-- All tiles of a dissection are translates of signed dilates of any chosen
tile, even with arbitrary real vertices and non-edge-to-edge contacts. -/
theorem tile_homothety {n : ℕ} {L : ℝ} {S : Set Plane} {s : Fin n → ℕ}
    {T : Fin n → Set Plane} (outer : IsEquilateralTriangle L S)
    (tiles : ∀ i, IsEquilateralTriangle (s i : ℝ) (T i)) (union_eq : ⋃ i, T i = S)
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) (i j : Fin n) :
    Homothetic (T i) (T j) := by
  classical
  choose V reg hull using fun k => regular_vertices (tiles k)
  have chain := edge_chain outer tiles union_eq dis V hull i j
  have same : Homothetic (V i) (V j) := by
    induction chain with
    | refl => exact .refl _
    | tail _ next ih => exact ih.trans (edge_rigidity (reg _) (reg _) next)
  rw [hull i,hull j]
  exact same.hull

private theorem side_support {a b : Plane} (ab : a ≠ b) (c : Plane) :
    ∃ f : StrongDual ℝ Plane, f ≠ 0 ∧ f a = f b ∧ f c ≤ f a := by
  let line := Submodule.span ℝ ({b-a} : Set Plane)
  have rank : Module.finrank ℝ line = 1 := finrank_span_singleton (sub_ne_zero.mpr ab.symm)
  have proper : line < ⊤ := lt_top_iff_ne_top.mpr (by
    intro eq
    rw [eq,finrank_top,finrank_euclideanSpace_fin] at rank
    contradiction)
  obtain ⟨g,hg,sub⟩ := line.exists_le_ker_of_lt_top proper
  let f : StrongDual ℝ Plane := ⟨g,g.continuous_of_finiteDimensional⟩
  have nz : f ≠ 0 := fun h => hg (by ext x; exact DFunLike.congr_fun h x)
  have z : g (b-a) = 0 := sub (Submodule.subset_span (Set.mem_singleton _))
  have ef : f a = f b := (sub_eq_zero.mp ((g.map_sub b a).symm.trans z)).symm
  rcases le_total (f c) (f a) with le|le
  · exact ⟨f,nz,ef,le⟩
  · exact ⟨-f,neg_ne_zero.mpr nz,congrArg Neg.neg ef,neg_le_neg le⟩

/-- The frame of the outer triangle coincides with the frame of every tile.
The outer side has infinitely many points, so one of its points avoids every
tile vertex and exposes an actual tile edge on that side. -/
theorem outer_homothety {n : ℕ} {L : ℝ} {S : Set Plane} {s : Fin n → ℕ}
    {T : Fin n → Set Plane} (outer : IsEquilateralTriangle L S)
    (tiles : ∀ i, IsEquilateralTriangle (s i : ℝ) (T i)) (union_eq : ⋃ i, T i = S)
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) (j : Fin n) :
    Homothetic S (T j) := by
  classical
  choose V reg hull using fun k => regular_vertices (tiles k)
  obtain ⟨pos,a,b,c,ab,bc,ca,hs⟩ := outer
  have ne : a ≠ b := dist_pos.mp (ab.symm ▸ pos)
  obtain ⟨f,fn,fe,fc⟩ := side_support ne c
  have bound : S ⊆ {x | f x ≤ f a} := by
    rw [hs]
    refine convexHull_min ?_ ((convex_Iic _).linear_preimage f.toLinearMap)
    intro x hx
    change f x ≤ f a
    rcases hx with rfl|rfl|eq
    · exact le_rfl
    · exact fe.ge
    · exact eq ▸ fc
  have inf : (segment ℝ a b).Infinite := by
    rw [segment_eq_image_lineMap]
    exact Set.Infinite.image (AffineMap.lineMap_injective ℝ ne).injOn (Set.Icc_infinite zero_lt_one)
  obtain ⟨z,hz,avoid⟩ := inf.exists_notMem_finset (Finset.univ.biUnion V)
  have zs : z ∈ S := by
    rw [hs]
    apply (convex_convexHull ℝ _).segment_subset _ _ hz <;> apply subset_convexHull <;> simp
  have fz : f z = f a := by
    obtain ⟨u,v,_,_,h,rfl⟩ := hz
    simp only [map_add,map_smul,smul_eq_mul,← fe,← add_mul,h,one_mul]
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (union_eq.symm ▸ zs)
  have incl : T k ⊆ S := union_eq ▸ Set.subset_iUnion T k
  obtain ⟨x,hx,y,hy,xy,ex,ey⟩ := exposed_vertices (hull k ▸ hk)
    (fun h => avoid (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ k,h⟩)) f (by
      intro p hp
      rw [fz]
      exact bound (incl (hull k ▸ subset_convexHull ℝ (V k : Set Plane) hp)))
  have hframe := edge_rigidity (A := {a,b,c}) (B := (V k : Set Plane))
    ⟨L,a,b,c,pos,rfl,ab,bc,ca⟩ (reg k)
    ⟨f,⟨fn,a,by simp,b,by simp,ne,fe⟩,fn,x,hx,y,hy,xy,ex.trans ey.symm⟩
  have seed : Homothetic S (T k) := by rw [hs,hull k]; exact hframe.hull
  exact seed.trans (tile_homothety ⟨pos,a,b,c,ab,bc,ca,hs⟩ tiles union_eq dis k j)

end TriangleContacts

private theorem common_frame : ∀ (n : ℕ) (L : ℝ) (S : Set Plane) (s : Fin n → ℕ) (T : Fin n → Set Plane),
  IsEquilateralTriangle L S → (∀ i, IsEquilateralTriangle (s i : ℝ) (T i)) →
  (⋃ i, T i) = S → (∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) →
  ∀ i, ∃ (d : ℤ) (v : Plane), d.natAbs = s i ∧ T i = (fun x => ((d : ℝ) / L) • x + v) '' S := by
  intro n L S s T outer tiles cover dis i
  obtain ⟨k,hk,v,place⟩ := TriangleContacts.outer_homothety outer tiles cover dis i
  have scaled := FrameGeometry.scaled_triangle outer hk v
  rw [← place] at scaled
  have len := (FrameGeometry.triangle_diameter scaled).symm.trans
    (FrameGeometry.triangle_diameter (tiles i))
  rcases le_or_gt 0 k with h|h
  · refine ⟨(s i : ℤ),v,by simp,?_⟩
    have ratio : (s i : ℝ) / L = k := (div_eq_iff outer.1.ne').mpr (by simpa [abs_of_nonneg h] using len.symm)
    simpa only [Int.cast_natCast,ratio] using place
  · refine ⟨-(s i : ℤ),v,by simp,?_⟩
    have ratio : -(s i : ℝ) / L = k := (div_eq_iff outer.1.ne').mpr (by
      rw [abs_of_neg h,neg_mul] at len
      linarith)
    simpa only [Int.cast_neg,Int.cast_natCast,ratio] using place


open Set MeasureTheory OMA.S_oeis_a290653
open scoped Pointwise ENNReal

namespace DissectionArea

private theorem compact_triangle {s : ℝ} {T : Set Plane} (h : IsEquilateralTriangle s T) : IsCompact T := by
  obtain ⟨_,p,q,r,_,_,_,rfl⟩ := h
  exact (Set.toFinite _).isCompact_convexHull ℝ

/-- Finite coverings of triangles are additive in area when the interiors are pairwise disjoint. -/
theorem area_additive {n : ℕ} {S : Set Plane} {s : Fin n → ℝ} {T : Fin n → Set Plane}
    (tiles : ∀ i, IsEquilateralTriangle (s i) (T i)) (cover : (⋃ i, T i) = S)
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) :
    volume.real S = ∑ i, volume.real (T i) := by
  have interior_eq (i : Fin n) : interior (T i) =ᵐ[volume] T i :=
    interior_ae_eq_of_null_frontier ((TriangleContacts.triangle_facts (tiles i)).2.1.addHaar_frontier volume)
  have unions : (⋃ i, interior (T i)) =ᵐ[volume] ⋃ i, T i := by
    filter_upwards [ae_all_iff.mpr interior_eq] with x hx
    change (x ∈ ⋃ i, interior (T i)) = (x ∈ ⋃ i, T i)
    simp only [mem_iUnion]
    exact propext (exists_congr (fun i => Iff.of_eq (hx i)))
  have areas := measureReal_biUnion_finset (μ := volume) (s := Finset.univ)
    (f := fun i => interior (T i)) (fun i _ j _ ne => dis i j ne)
    (fun _ _ => isOpen_interior.measurableSet)
    (fun i _ => ne_of_lt (lt_of_le_of_lt (measure_mono interior_subset) (compact_triangle (tiles i)).measure_lt_top))
  rw [← cover, ← measureReal_congr unions]
  simpa [fun i => measureReal_congr (interior_eq i)] using areas

/-- The signed tile lengths of every common-frame dissection satisfy the squared-area identity. -/
theorem sum_squared_sides {n : ℕ} {L : ℝ} {S : Set Plane} {d : Fin n → ℤ} {v : Fin n → Plane}
    (outer : IsEquilateralTriangle L S) (nz : ∀ i, d i ≠ 0)
    (cover : (⋃ i, (fun x => ((d i : ℝ) / L) • x + v i) '' S) = S)
    (dis : ∀ i j, i ≠ j → Disjoint (interior ((fun x => ((d i : ℝ) / L) • x + v i) '' S))
      (interior ((fun x => ((d j : ℝ) / L) • x + v j) '' S))) :
    (∑ i, (d i : ℝ)^2) = L^2 := by
  let T (i : Fin n) := (fun x => ((d i : ℝ) / L) • x + v i) '' S
  have hn (i : Fin n) : (d i : ℝ) / L ≠ 0 := div_ne_zero (by exact_mod_cast nz i) outer.1.ne'
  have tiles (i : Fin n) := FrameGeometry.scaled_triangle outer (hn i) (v i)
  have factor (i : Fin n) : volume.real (T i) = ((d i : ℝ) / L)^2 * volume.real S := by
    have eq : T i = (fun y => y + v i) '' ((((d i : ℝ) / L) • S) : Set Plane) := by
      rw [← image_smul, image_image]
    simp only [Measure.real, eq, image_add_right, measure_preimage_add_right, Measure.addHaar_smul,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, abs_of_nonneg (sq_nonneg ((d i : ℝ)/L)), ENNReal.toReal_ofReal (sq_nonneg ((d i : ℝ)/L))]
  have total : volume.real S = ∑ i, volume.real (T i) := area_additive (T := T) tiles cover dis
  have hpos : 0 < volume.real S := ENNReal.toReal_pos
    (ne_of_gt (lt_of_lt_of_le (isOpen_interior.measure_pos volume (TriangleContacts.triangle_facts outer).2.2) (measure_mono interior_subset)))
    (compact_triangle outer).measure_ne_top
  simp_rw [factor, div_pow] at total
  rw [← Finset.sum_mul, ← Finset.sum_div] at total
  have one : (∑ i, (d i : ℝ)^2) / L^2 = 1 := by nlinarith
  exact (div_eq_one_iff_eq (pow_ne_zero _ outer.1.ne')).mp one

/-- Each tile of a nontrivial positive-area dissection has strictly smaller side. -/
theorem side_lt_outer {n : ℕ} (hn : 2 ≤ n) {L : ℝ} (pos : 0 < L) {s : Fin n → ℝ}
    (hpos : ∀ i, 0 < s i) (area : (∑ i, s i ^ 2) = L ^ 2) (i : Fin n) : s i < L := by
  classical
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j, hji⟩ := exists_ne i
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩
  have positive : 0 < ∑ l ∈ Finset.univ.erase i, s l ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos (hpos j)) (Finset.single_le_sum (fun l _ => sq_nonneg (s l)) hj)
  have add := Finset.sum_erase_add Finset.univ (fun l => s l ^ 2) (Finset.mem_univ i)
  nlinarith [hpos i]

/-- The three extreme vertices require three different smaller tiles. -/
theorem three_corners {n : ℕ} {L : ℝ} {S : Set Plane} {s : Fin n → ℝ} {T : Fin n → Set Plane}
    (outer : IsEquilateralTriangle L S) (tiles : ∀ i, IsEquilateralTriangle (s i) (T i))
    (cover : (⋃ i, T i) = S) (small : ∀ i, s i < L) : 3 ≤ n := by
  classical
  obtain ⟨pos,p,q,r,pq,qr,rp,hull⟩ := outer
  let corner : Fin 3 → Plane := ![p,q,r]
  have hc (i : Fin 3) : corner i ∈ S := by
    rw [hull]
    apply subset_convexHull ℝ _
    fin_cases i <;> simp [corner]
  have dist_corner (i j : Fin 3) (ne : i ≠ j) : dist (corner i) (corner j) = L := by
    fin_cases i <;> fin_cases j <;> simp_all [corner, dist_comm p r, dist_comm q p, dist_comm r q]
  have exists_tile (i : Fin 3) : ∃ j, corner i ∈ T j := Set.mem_iUnion.mp (cover ▸ hc i)
  choose tile belongs using exists_tile
  have injective : Function.Injective tile := by
    intro i j eq
    by_contra ne
    have di := Metric.dist_le_diam_of_mem (compact_triangle (tiles (tile j))).isBounded (eq ▸ belongs i) (belongs j)
    rw [dist_corner i j ne, FrameGeometry.triangle_diameter (tiles (tile j))] at di
    exact (not_lt_of_ge di) (small (tile j))
  simpa using Fintype.card_le_of_injective tile injective

/-- In particular the two-tile case is impossible in the common frame. -/
theorem three_le_size {n : ℕ} (hn : 2 ≤ n) {L : ℝ} {S : Set Plane} {d : Fin n → ℤ} {v : Fin n → Plane}
    (outer : IsEquilateralTriangle L S) (nz : ∀ i, d i ≠ 0)
    (cover : (⋃ i, (fun x => ((d i : ℝ) / L) • x + v i) '' S) = S)
    (dis : ∀ i j, i ≠ j → Disjoint (interior ((fun x => ((d i : ℝ) / L) • x + v i) '' S))
      (interior ((fun x => ((d j : ℝ) / L) • x + v j) '' S))) : 3 ≤ n := by
  have area := sum_squared_sides outer nz cover dis
  have tiles (i : Fin n) : IsEquilateralTriangle |(d i : ℝ)| ((fun x => ((d i : ℝ) / L) • x + v i) '' S) := by
    have hi : (d i : ℝ) ≠ 0 := by exact_mod_cast nz i
    simpa [abs_div, abs_of_pos outer.1, outer.1.ne'] using FrameGeometry.scaled_triangle outer (div_ne_zero hi outer.1.ne') (v i)
  refine three_corners outer tiles cover (fun i => side_lt_outer hn outer.1 (fun j => (tiles j).1) ?_ i)
  simpa only [sq_abs] using area

private theorem corner_basis {S : Set Plane} {L : ℝ} (outer : IsEquilateralTriangle L S) :
    ∃ b : AffineBasis (Fin 3) ℝ Plane, S = convexHull ℝ (range b) ∧
      ∀ i j, i ≠ j → dist (b i) (b j) = L := by
  obtain ⟨pos,p,q,r,pq,qr,rp,hull⟩ := outer
  have hi : AffineIndependent ℝ ![p,q,r] := affineIndependent_iff_not_collinear_set.mpr (by
    intro col
    have hpr := (dist_comm p r).trans rp
    have hqp := (dist_comm q p).trans pq
    have hrq := (dist_comm r q).trans qr
    rcases col.wbtw_or_wbtw_or_wbtw with w|w|w <;>
      have eq := dist_add_dist_eq_iff.mpr w <;> linarith)
  let b : AffineBasis (Fin 3) ℝ Plane := ⟨![p,q,r], hi,
    hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])⟩
  refine ⟨b, ?_, ?_⟩
  · change S = convexHull ℝ (range ![p,q,r])
    simpa only [Matrix.range_cons, Matrix.range_empty, singleton_union, insert_empty_eq] using hull
  · intro i j ne
    change dist (![p,q,r] i) (![p,q,r] j) = L
    fin_cases i <;> fin_cases j <;> simp_all [dist_comm p r, dist_comm q p, dist_comm r q]

private theorem coord_range (b : AffineBasis (Fin 3) ℝ Plane) {x : Plane}
    (hx : x ∈ convexHull ℝ (range b)) (i : Fin 3) : 0 ≤ b.coord i x ∧ b.coord i x ≤ 1 := by
  have nn : ∀ j, 0 ≤ b.coord j x := by simpa only [b.convexHull_eq_nonneg_coord, Set.mem_ofPred_eq] using hx
  exact ⟨nn i, (Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ i)).trans_eq (b.sum_coord_apply_eq_one x)⟩

private theorem coord_difference (f : Plane →ᵃ[ℝ] ℝ) (t : ℝ) (u w v : Plane) :
    f (t • u + v) - f (t • w + v) = t * (f u - f w) := by
  rw [f.decomp]
  simp [map_add, map_smul, smul_eq_mul]
  ring

/-- A tile containing a vertex stays within its relative side length of coordinate one at that vertex. -/
private theorem corner_coordinate (b : AffineBasis (Fin 3) ℝ Plane) (i : Fin 3)
    (t : ℝ) (v x : Plane) (corner : b i ∈ (fun z => t • z + v) '' convexHull ℝ (range b))
    (hx : x ∈ (fun z => t • z + v) '' convexHull ℝ (range b)) :
    1 - |t| ≤ b.coord i x := by
  obtain ⟨y,hy,hyc⟩ := corner
  obtain ⟨z,hz,rfl⟩ := hx
  have boundsY := coord_range b hy i
  have boundsZ := coord_range b hz i
  have hd := coord_difference (b.coord i) t y z v
  change t • y + v = b i at hyc
  change 1 - |t| ≤ b.coord i (t • z + v)
  rw [hyc, b.coord_apply_eq] at hd
  have hb : |b.coord i y - b.coord i z| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have bound := mul_le_mul_of_nonneg_left hb (abs_nonneg t)
  rw [← abs_mul, ← hd, mul_one] at bound
  linarith [le_abs_self (1 - b.coord i (t • z + v))]

/-- Three homothetic corner tiles with squared relative lengths summing to one leave a gap. -/
theorem three_corner_gap (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ) (v : Fin 3 → Plane)
    (corner : ∀ i, b i ∈ (fun z => t i • z + v i) '' convexHull ℝ (range b))
    (small : ∀ i, |t i| < 1) (squares : (∑ i, t i ^ 2) = 1) :
    ∃ x ∈ convexHull ℝ (range b), ∀ i, x ∉ (fun z => t i • z + v i) '' convexHull ℝ (range b) := by
  let u (i : Fin 3) := |t i|
  have eq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by simpa [u, Fin.sum_univ_three, add_assoc] using squares
  have lt : u 0 + u 1 + u 2 < 2 := by
    by_contra! h
    nlinarith [sq_nonneg (u 0-u 1), sq_nonneg (u 1-u 2), sq_nonneg (u 2-u 0),
      mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 2) h]
  let C := ∑ i, (1 - u i)
  have Cgt : 1 < C := by dsimp [C]; rw [Fin.sum_univ_three]; linarith
  let w (i : Fin 3) := (1 - u i)/C
  have weights : ∑ i, w i = 1 := by simp only [w, ← Finset.sum_div]; exact div_self (by linarith : C ≠ 0)
  let x := Finset.univ.affineCombination ℝ b w
  have coord (i : Fin 3) : b.coord i x = w i := b.coord_apply_combination_of_mem (Finset.mem_univ i) weights
  refine ⟨x, ?_, ?_⟩
  · rw [b.convexHull_eq_nonneg_coord]
    intro i
    rw [coord]
    exact div_nonneg (sub_nonneg.mpr (small i).le) (by linarith)
  · intro i hx
    have lo := corner_coordinate b i (t i) (v i) x (corner i) hx
    rw [coord] at lo
    have pos : 0 < 1 - u i := sub_pos.mpr (small i)
    exact (not_le_of_gt (div_lt_self pos Cgt)) lo

/-- Every nontrivial common-frame dissection of an equilateral triangle needs at least four tiles. -/
theorem four_le_size {n : ℕ} (hn : 2 ≤ n) {L : ℝ} {S : Set Plane} {d : Fin n → ℤ} {v : Fin n → Plane}
    (outer : IsEquilateralTriangle L S) (nz : ∀ i, d i ≠ 0)
    (cover : (⋃ i, (fun x => ((d i : ℝ) / L) • x + v i) '' S) = S)
    (dis : ∀ i j, i ≠ j → Disjoint (interior ((fun x => ((d i : ℝ) / L) • x + v i) '' S))
      (interior ((fun x => ((d j : ℝ) / L) • x + v j) '' S))) : 4 ≤ n := by
  classical
  have three := three_le_size hn outer nz cover dis
  by_contra! fewer
  obtain rfl : n = 3 := by omega
  let t (i : Fin 3) := (d i : ℝ)/L
  let T (i : Fin 3) := (fun x => t i • x + v i) '' S
  have tiles (i : Fin 3) : IsEquilateralTriangle |(d i : ℝ)| (T i) := by
    have hi : (d i : ℝ) ≠ 0 := by exact_mod_cast nz i
    simpa [T,t,abs_div,abs_of_pos outer.1,outer.1.ne'] using FrameGeometry.scaled_triangle outer (div_ne_zero hi outer.1.ne') (v i)
  have area := sum_squared_sides outer nz cover dis
  have small (i : Fin 3) : |(d i : ℝ)| < L := side_lt_outer hn outer.1 (fun j => (tiles j).1) (by simpa only [sq_abs] using area) i
  obtain ⟨b, hull, distances⟩ := corner_basis outer
  have inS (i : Fin 3) : b i ∈ S := hull ▸ subset_convexHull ℝ _ (mem_range_self i)
  have exists_tile (i : Fin 3) : ∃ j, b i ∈ T j := mem_iUnion.mp (cover ▸ inS i)
  choose g bg using exists_tile
  have inj : Function.Injective g := by
    intro i j eq
    by_contra ne
    have di := Metric.dist_le_diam_of_mem (compact_triangle (tiles (g j))).isBounded (eq ▸ bg i) (bg j)
    rw [distances i j ne, FrameGeometry.triangle_diameter (tiles (g j))] at di
    exact (not_lt_of_ge di) (small (g j))
  let e := Equiv.ofBijective g ⟨inj, Finite.surjective_of_injective inj⟩
  have ratios : (∑ i, t (e i)^2) = 1 := by
    rw [e.sum_comp (fun j => t j ^ 2)]
    simp only [t, div_pow, ← Finset.sum_div, area, div_self (pow_ne_zero 2 outer.1.ne')]
  have strict (i : Fin 3) : |t (e i)| < 1 := by
    change |(d (e i) : ℝ) / L| < 1
    rw [abs_div,abs_of_pos outer.1,div_lt_one outer.1]
    exact small _
  have at_corner (i : Fin 3) : b i ∈ (fun z => t (e i) • z + v (e i)) '' convexHull ℝ (range b) := by
    rw [← hull]; exact bg i
  obtain ⟨x,hx,miss⟩ := three_corner_gap b (fun i => t (e i)) (fun i => v (e i)) at_corner strict ratios
  have hx' : x ∈ S := hull ▸ hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp (cover ▸ hx')
  apply miss (e.symm j)
  simpa only [Equiv.apply_symm_apply, ← hull] using hj

private theorem coord_homothety (f : Plane →ᵃ[ℝ] ℝ) (t : ℝ) (v y : Plane) :
    f (t • y + v) = t * f y + (f v - t * f 0) := by
  rw [f.decomp]
  simp [smul_eq_mul]
  ring

end DissectionArea

open DissectionArea

private theorem preliminary : ∀ n : ℕ, 2 ≤ n → HasPerfectDissection n → 4 ≤ n ∧
  ∃ (t : Fin n → ℝ) (w : Fin n → Fin 3 → ℝ),
    (∀ i, t i ≠ 0) ∧ Function.Injective t ∧ (∑ i, t i ^ 2) = 1 ∧
    (∀ i, (∑ j, w i j) = 1 - t i) ∧
    (∀ i j, 0 ≤ w i j ∧ 0 ≤ w i j + t i) ∧
    (∀ x : Fin 3 → ℝ, (∑ j, x j) = 1 → (∀ j, 0 ≤ x j) →
      ∃ i, ∀ j, 0 ≤ t i * (x j - w i j)) ∧
    (∀ i k, i ≠ k → ∀ x : Fin 3 → ℝ, (∑ j, x j) = 1 →
      (∀ j, 0 < t i * (x j - w i j)) → ¬ ∀ j, 0 < t k * (x j - w k j)) := by
  classical
  intro n two h
  obtain ⟨L,S,s,T,outer,tiles,cover,dis,perfect⟩ := h
  choose d v size place using common_frame n L S s T outer tiles cover dis
  have nz (i : Fin n) : d i ≠ 0 := by
    intro zero
    have pos := (tiles i).1
    simp [← size i,zero] at pos
  let t (i : Fin n) := (d i : ℝ)/L
  have tn (i : Fin n) : t i ≠ 0 := div_ne_zero (by exact_mod_cast nz i) outer.1.ne'
  have inj : Function.Injective t := by
    intro i j eq
    by_contra ne
    apply perfect i j ne (v j - v i)
    change (d i : ℝ)/L = (d j : ℝ)/L at eq
    rw [place j,place i,image_image,eq]
    congr 1; funext z; abel
  have owned : (⋃ i, (fun z => t i • z + v i) '' S) = S := by simpa only [t, ← place] using cover
  have apart : ∀ i j, i ≠ j → Disjoint (interior ((fun z => t i • z + v i) '' S))
      (interior ((fun z => t j • z + v j) '' S)) := by simpa only [t, ← place] using dis
  have area := sum_squared_sides outer nz owned apart
  obtain ⟨b,hull,distances⟩ := DissectionArea.corner_basis outer
  let w (i : Fin n) (j : Fin 3) := b.coord j (v i) - t i * b.coord j 0
  have tr (i : Fin n) (j : Fin 3) (y : Plane) : b.coord j (t i • y + v i) = t i * b.coord j y + w i j :=
    DissectionArea.coord_homothety (b.coord j) (t i) (v i) y
  have vertex (j : Fin 3) : b j ∈ S := hull ▸ subset_convexHull ℝ _ (mem_range_self j)
  have in_tile (i : Fin n) (z : Plane) (hz : z ∈ S) : t i • z + v i ∈ S := by
    rw [← cover]
    exact mem_iUnion_of_mem i (place i ▸ mem_image_of_mem _ hz)
  have inside (z : Plane) (hz : z ∈ S) (j : Fin 3) : 0 ≤ b.coord j z := by
    rw [hull,b.convexHull_eq_nonneg_coord] at hz
    exact hz j
  have coord_point (x : Fin 3 → ℝ) (hsum : (∑ j, x j) = 1) (j : Fin 3) :
      b.coord j (Finset.univ.affineCombination ℝ b x) = x j :=
    b.coord_apply_combination_of_mem (Finset.mem_univ j) hsum
  have strict_inside (i : Fin n) (z : Plane) (hs : ∀ j, 0 < t i * (b.coord j z - w i j)) : z ∈ interior (T i) := by
    let y := (t i)⁻¹ • (z - v i)
    have rebuild : t i • y + v i = z := by simp [y, smul_smul, tn]
    have hy : y ∈ interior S := by
      rw [hull,b.interior_convexHull]
      intro j
      have hh := hs j
      rw [← rebuild, tr, add_sub_cancel_right, ← mul_assoc] at hh
      exact pos_of_mul_pos_right hh (mul_self_nonneg _)
    have isopen : IsOpenMap (fun y : Plane => t i • y + v i) :=
      (isOpenMap_add_right (v i)).comp ((isUnit_iff_ne_zero.mpr (tn i)).isOpenMap_smul)
    rw [place i, ← rebuild]
    exact isopen.image_interior_subset _ (mem_image_of_mem _ hy)
  refine ⟨four_le_size two outer nz owned apart,t,w,tn,inj,?_,?_,?_,?_,?_⟩
  · simp only [t,div_pow,← Finset.sum_div,area,div_self (pow_ne_zero 2 outer.1.ne')]
  · intro i
    simp [w,Finset.sum_sub_distrib,← Finset.mul_sum]
  · intro i j
    obtain ⟨l,hl⟩ := exists_ne j
    have low := inside _ (in_tile i _ (vertex l)) j
    have high := inside _ (in_tile i _ (vertex j)) j
    rw [tr,b.coord_apply_ne hl.symm,mul_zero,zero_add] at low
    rw [tr,b.coord_apply_eq,mul_one] at high
    exact ⟨low,by linarith⟩
  · intro x hsum nonneg
    let z := Finset.univ.affineCombination ℝ b x
    have hz : z ∈ S := by rw [hull,b.convexHull_eq_nonneg_coord]; intro j; simpa only [z,coord_point x hsum] using nonneg j
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cover ▸ hz)
    rw [place i] at hi
    obtain ⟨y,hy,hyz⟩ := hi
    change t i • y + v i = z at hyz
    refine ⟨i,fun j => ?_⟩
    have eq := tr i j y
    rw [hyz,show b.coord j z = x j from coord_point x hsum j] at eq
    rw [eq,add_sub_cancel_right,← mul_assoc]
    exact mul_nonneg (mul_self_nonneg _) (inside _ hy j)
  · intro i k ne x hsum hi hk
    let z := Finset.univ.affineCombination ℝ b x
    exact Set.disjoint_left.mp (dis i k ne) (strict_inside i z (by simpa only [z,coord_point x hsum] using hi))
      (strict_inside k z (by simpa only [z,coord_point x hsum] using hk))


namespace FourDissection

private abbrev Vec := Fin 3 → ℝ
private def corner (i : Fin 3) : Vec := fun j => if j = i then 1 else 0
private def closedTile (t : ℝ) (w x : Vec) : Prop := ∀ j, 0 ≤ t * (x j - w j)
private def openTile (t : ℝ) (w x : Vec) : Prop := ∀ j, 0 < t * (x j - w j)
private def offset (i : Fin 3) (t : ℝ) : Vec := fun l => if l = i then 1 - t else 0
private def pt (i j : Fin 3) (a b c : ℝ) : Vec := fun l => if l=i then a else if l=j then b else c

private lemma pt_sum {i j : Fin 3} (hij : i≠j) (a b c : ℝ) : (∑ l, pt i j a b c l) = a+b+c := by
  fin_cases i <;> fin_cases j <;> simp_all [pt,Fin.sum_univ_three] <;> ring

private lemma pt_values {i j k : Fin 3} (h : i≠j) (hki : k≠i) (hkj : k≠j) (a b c : ℝ) :
    pt i j a b c i = a ∧ pt i j a b c j = b ∧ pt i j a b c k = c := by simp [pt,h.symm,hki,hkj]

private lemma all_three {i j k : Fin 3} (hij : i≠j) (hik : i≠k) (hjk : j≠k) : ∀ l, l=i ∨ l=j ∨ l=k := by
  revert i j k; decide

private lemma sum_three {i j k : Fin 3} (hij : i≠j) (hik : i≠k) (hjk : j≠k) (w : Vec) : (∑ l, w l) = w i + w j + w k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [Fin.sum_univ_three] <;> ring

private lemma anchored {i : Fin 3} {t : ℝ} {w : Vec} (tn : t≠0) (ws : (∑ l, w l) = 1-t)
    (wb : ∀ j, 0≤w j ∧ 0≤w j+t) (hc : closedTile t w (corner i)) : 0<t ∧ w = offset i t := by
  have positive : 0<t := by
    by_contra! ht
    have neg : t<0 := lt_of_le_of_ne ht tn
    have at_i := nonpos_of_mul_nonneg_right (hc i) neg
    simp [corner] at at_i
    have b0 := (wb 0).2
    have b1 := (wb 1).2
    have b2 := (wb 2).2
    rw [Fin.sum_univ_three] at ws
    fin_cases i <;> dsimp at at_i <;> linarith
  have off (j : Fin 3) (ne : j≠i) : w j = 0 := by
    have h := nonneg_of_mul_nonneg_right (hc j) positive
    simp [corner,ne] at h
    linarith [(wb j).1]
  have at_i : w i = 1-t := by
    rw [← ws]
    symm
    apply Finset.sum_eq_single i
    · exact fun j _ ne => off j ne
    · simp
  refine ⟨positive, funext (fun j => ?_)⟩
  by_cases h : j=i
  · subst j; simpa [offset] using at_i
  · simpa [offset,h] using off j h

private lemma corner_overlap {i : Fin 3} {t u : ℝ} (ht : 0<t) (hu : 0<u) :
    ∃ x : Vec, (∑ j, x j)=1 ∧ openTile t (offset i t) x ∧ openTile u (offset i u) x := by
  let ε := min t u / 4
  let x : Vec := fun l => if l=i then 1-2*ε else ε
  have ep : 0<ε := by dsimp [ε]; positivity
  have et : 2*ε<t := by have := min_le_left t u; dsimp [ε]; linarith
  have eu : 2*ε<u := by have := min_le_right t u; dsimp [ε]; linarith
  have yes (r : ℝ) (hr : 0<r) (bound : 2*ε<r) : openTile r (offset i r) x := by
    intro l
    apply mul_pos hr
    by_cases same : l=i <;> simp [x,offset,same] <;> linarith
  refine ⟨x,?_,yes t ht et,yes u hu eu⟩
  fin_cases i <;> simp [x,Fin.sum_univ_three] <;> ring

private lemma sides_fit {i j k : Fin 3} {a b : ℝ} (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (ha : 0<a) (hb : 0<b) (sa : a<1) (sb : b<1)
    (dis : ∀ x : Vec, (∑ l, x l)=1 → openTile a (offset i a) x → ¬openTile b (offset j b) x) :
    a+b≤1 := by
  by_contra! total
  let ε := (a+b-1)/3
  have ep : 0<ε := by dsimp [ε]; linarith
  let x := pt i j (1-a+ε) (1-b+ε) ε
  have ⟨xi,xj,xk⟩ := pt_values hij hik.symm hjk.symm (1-a+ε) (1-b+ε) ε
  have xs : (∑ l, x l)=1 := by rw [show x = _ from rfl,pt_sum hij]; dsimp [ε]; ring
  apply dis x xs
  · intro l
    apply mul_pos ha
    rcases all_three hij hik hjk l with h|h|h <;> subst l <;> simp [x,pt,offset,hij.symm,hik.symm,hjk.symm] <;> linarith
  · intro l
    apply mul_pos hb
    rcases all_three hij hik hjk l with h|h|h <;> subst l <;> simp [x,pt,offset,hij,hij.symm,hik.symm,hjk.symm] <;> linarith

/-- When the two corner tiles leave part of an outer edge exposed, the fourth tile must place a whole side on that edge. -/
private lemma along_gap {i j k : Fin 3} {a b c d : ℝ} {w : Vec}
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) (ha : 0<a) (hb : 0<b) (hc : 0<c) (sc : c<1)
    (gap : a+b<1) (dn : d≠0) (ws : (∑ l, w l)=1-d) (wb : ∀ l, 0≤w l ∧ 0≤w l+d)
    (cover : ∀ x : Vec, (∑ l, x l)=1 → (∀ l, 0≤x l) →
      closedTile a (offset i a) x ∨ closedTile b (offset j b) x ∨ closedTile c (offset k c) x ∨ closedTile d w x) :
    0<d ∧ w k=0 := by
  let ε := (1-a-b)/3
  have ep : 0<ε := by dsimp [ε]; linarith
  have fourth (u : ℝ) (hu : b<u) (hu' : u<1-a) : closedTile d w (pt i j u (1-u) 0) := by
    have ⟨xi,xj,xk⟩ := pt_values hij hik.symm hjk.symm u (1-u) 0
    have xs : (∑ l, pt i j u (1-u) 0 l) = 1 := by rw [pt_sum hij]; ring
    have xn (l) : 0≤pt i j u (1-u) 0 l := by
      rcases all_three hij hik hjk l with h|h|h <;> subst l <;> simp only [xi,xj,xk] <;> linarith
    rcases cover _ xs xn with h|h|h|h
    · have bad := nonneg_of_mul_nonneg_right (h i) ha
      rw [xi] at bad; simp [offset] at bad; linarith
    · have bad := nonneg_of_mul_nonneg_right (h j) hb
      rw [xj] at bad; simp [offset] at bad; linarith
    · have bad := nonneg_of_mul_nonneg_right (h k) hc
      rw [xk] at bad; simp [offset] at bad; linarith
    · exact h
  have f1 := fourth (b+ε) (by linarith) (by dsimp [ε]; linarith)
  have f2 := fourth (b+2*ε) (by linarith) (by dsimp [ε]; linarith)
  rcases lt_or_gt_of_ne dn with neg|pos
  · have l := nonpos_of_mul_nonneg_right (f2 i) neg
    have r := nonpos_of_mul_nonneg_right (f1 j) neg
    simp [pt,hij.symm] at l r
    rw [sum_three hij hik hjk] at ws
    linarith [(wb k).2]
  · have top := nonneg_of_mul_nonneg_right (f1 k) pos
    simp [pt,hik.symm,hjk.symm] at top
    exact ⟨pos,le_antisymm top (wb k).1⟩

private lemma increasing_labels (s : Fin 3 → ℝ) (inj : Function.Injective s) :
    ∃ i j k, i≠j ∧ i≠k ∧ j≠k ∧ s i<s j ∧ s j<s k := by
  have h01 := inj.ne (by decide : (0:Fin 3)≠1)
  have h02 := inj.ne (by decide : (0:Fin 3)≠2)
  have h12 := inj.ne (by decide : (1:Fin 3)≠2)
  rcases lt_or_gt_of_ne h01 with a|a <;> rcases lt_or_gt_of_ne h02 with b|b <;> rcases lt_or_gt_of_ne h12 with c|c
  all_goals first
    | exact ⟨0,1,2,by decide,by decide,by decide,a,c⟩
    | exact ⟨0,2,1,by decide,by decide,by decide,b,c⟩
    | exact ⟨1,0,2,by decide,by decide,by decide,a,b⟩
    | exact ⟨1,2,0,by decide,by decide,by decide,c,b⟩
    | exact ⟨2,0,1,by decide,by decide,by decide,b,a⟩
    | exact ⟨2,1,0,by decide,by decide,by decide,c,a⟩

private lemma remaining_label : ∀ a b c : Fin 4, a≠b → a≠c → b≠c →
    ∃ e, e≠a ∧ e≠b ∧ e≠c ∧ ∀ j, j=a ∨ j=b ∨ j=c ∨ j=e := by decide

theorem no_four (t : Fin 4 → ℝ) (w : Fin 4 → Fin 3 → ℝ)
    (nz : ∀ i, t i ≠ 0) (inj : Function.Injective t) (area : (∑ i, t i ^ 2) = 1)
    (sums : ∀ i, (∑ j, w i j) = 1 - t i) (bounds : ∀ i j, 0 ≤ w i j ∧ 0 ≤ w i j + t i)
    (cover : ∀ x : Fin 3 → ℝ, (∑ j, x j) = 1 → (∀ j, 0 ≤ x j) → ∃ i, ∀ j, 0 ≤ t i * (x j - w i j))
    (dis : ∀ i k, i ≠ k → ∀ x : Fin 3 → ℝ, (∑ j, x j) = 1 → (∀ j, 0 < t i * (x j - w i j)) → ¬ ∀ j, 0 < t k * (x j - w k j)) : False := by
  classical
  have small (i : Fin 4) : t i < 1 := by
    obtain ⟨j,hji⟩ := exists_ne i
    have sub := Finset.single_le_sum (s := Finset.univ.erase i) (f := fun l => t l ^ 2)
      (fun l _ => sq_nonneg (t l)) (Finset.mem_erase.mpr ⟨hji,Finset.mem_univ j⟩)
    have whole := Finset.sum_erase_add Finset.univ (fun l => t l ^ 2) (Finset.mem_univ i)
    nlinarith [sq_pos_of_ne_zero (nz j),sq_nonneg (t i-1)]
  have covered (i : Fin 3) : ∃ g, closedTile (t g) (w g) (corner i) := by
    apply cover
    · fin_cases i <;> simp [corner]
    · intro j; simp [corner]; split <;> norm_num
  choose g cg using covered
  have anc (i : Fin 3) := anchored (nz (g i)) (sums (g i)) (bounds (g i)) (cg i)
  have pos (i) := (anc i).1
  have loc (i) := (anc i).2
  have gi : Function.Injective g := by
    intro i j same
    by_contra ne
    have hh := cg j i
    rw [←same,loc] at hh
    have hbad := nonneg_of_mul_nonneg_right hh (pos i)
    simp [corner,offset,ne] at hbad
    linarith [small (g i)]
  obtain ⟨i,j,k,hij,hik,hjk,h₁,h₂⟩ := increasing_labels (fun l => t (g l)) (inj.comp gi)
  obtain ⟨e,hei,hej,hek,all⟩ := remaining_label (g i) (g j) (g k) (gi.ne hij) (gi.ne hik) (gi.ne hjk)
  have bigsum : t (g j) + t (g k) ≤ 1 := by
    apply sides_fit hjk hij.symm hik.symm (pos j) (pos k) (small _) (small _)
    simpa only [openTile, ← loc] using dis (g j) (g k) (gi.ne hjk)
  have covering (x : Vec) (hxs : (∑ l, x l)=1) (hxn : ∀ l, 0≤x l) :
      closedTile (t (g i)) (offset i (t (g i))) x ∨ closedTile (t (g j)) (offset j (t (g j))) x ∨
      closedTile (t (g k)) (offset k (t (g k))) x ∨ closedTile (t e) (w e) x := by
    obtain ⟨m,hm⟩ := cover x hxs hxn
    change closedTile _ _ _ at hm
    rcases all m with h|h|h|h <;> subst m
    · exact Or.inl (loc i ▸ hm)
    · exact Or.inr (Or.inl (loc j ▸ hm))
    · exact Or.inr (Or.inr (Or.inl (loc k ▸ hm)))
    · exact Or.inr (Or.inr (Or.inr hm))
  have gap₁ : t (g i)+t (g j)<1 := by linarith
  have gap₂ : t (g i)+t (g k)<1 := by linarith
  obtain ⟨pe,zk⟩ := along_gap hij hik hjk (pos i) (pos j) (pos k) (small _) gap₁ (nz e) (sums e) (bounds e) covering
  obtain ⟨_,zj⟩ := along_gap hik hij hjk.symm (pos i) (pos k) (pos j) (small _) gap₂ (nz e) (sums e) (bounds e)
    (fun x hx hnn => by rcases covering x hx hnn with h|h|h|h <;> tauto)
  have ew : w e = offset i (t e) := by
    have eq := sums e
    rw [sum_three hij hik hjk,zj,zk,add_zero,add_zero] at eq
    funext l
    rcases all_three hij hik hjk l with h|h|h <;> subst l <;> simp [offset,eq,zj,zk,hij.symm,hik.symm]
  obtain ⟨x,hx,hg,he⟩ := corner_overlap (i := i) (pos i) pe
  exact dis (g i) e hei.symm x hx (loc i ▸ hg) (ew ▸ he)

end FourDissection

/-- Distinct signed side lengths exclude the remaining four-tile case. -/
theorem OMA.solution : OMA.R_oeis_a290653_R1_H1_R1.H1 := by
  intro n two tiling
  obtain ⟨four, data⟩ := preliminary n two tiling
  refine ⟨?_, data⟩
  by_contra! small
  obtain rfl : n = 4 := by omega
  obtain ⟨t,w,nz,inj,area,sums,bounds,cover,dis⟩ := data
  exact FourDissection.no_four t w nz inj area sums bounds cover dis
