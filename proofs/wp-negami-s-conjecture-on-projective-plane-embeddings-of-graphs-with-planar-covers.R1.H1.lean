import OMAReductions.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R1
import Mathlib

open Set Topology Metric Function
open scoped RealInnerProductSpace
open OMA.S_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers

private abbrev q : Sphere → ProjectivePlane := Quotient.mk' (s := antipodal)
private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private lemma q_eq (x y : Sphere) : q x = q y ↔ x = y ∨ x = -y := by
  change Quotient.mk' (s := antipodal) x = Quotient.mk' (s := antipodal) y ↔ _
  rw [Quotient.eq']
  change ((x : Space) = y ∨ (x : Space) = -(y : Space)) ↔ x = y ∨ x = -y
  change ((x : Space) = y ∨ (x : Space) = ((-y : Sphere) : Space)) ↔ _
  rw [← Subtype.ext_iff, ← Subtype.ext_iff]

private lemma q_neg (x : Sphere) : q (-x) = q x := (q_eq ..).2 (Or.inr rfl)

private lemma sphere_ne_neg (x : Sphere) : x ≠ -x := by
  exact ne_neg_of_mem_unit_sphere ℝ x

private lemma continuous_sphere_neg : Continuous (fun x : Sphere => -x) := by
  exact continuous_subtype_val.neg.subtype_mk _

private lemma q_open : IsOpenMap q := by
  intro U hU
  rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
  have h : q ⁻¹' (q '' U) = U ∪ (fun x : Sphere => -x) ⁻¹' U := by
    ext x
    show (∃ y ∈ U, q y = q x) ↔ x ∈ U ∨ -x ∈ U
    simp_rw [q_eq]
    constructor
    · rintro ⟨y, hy, rfl | rfl⟩
      · exact Or.inl hy
      · exact Or.inr hy
    · rintro (h | h)
      · exact ⟨x,h,Or.inl rfl⟩
      · exact ⟨-x,h,Or.inr rfl⟩
  rw [h]
  exact hU.union (hU.preimage continuous_sphere_neg)

set_option maxHeartbeats 1000000 in
/-- The image of an open hemisphere is evenly covered by it and its opposite. -/
private lemma q_cover : IsCoveringMap q := by
  intro z
  obtain ⟨x, rfl⟩ := isQuotientMap_quotient_mk'.surjective z
  let B (y : Sphere) : ℝ := ⟪(x : Space), (y : Space)⟫
  have hBcont : Continuous B := continuous_const.inner continuous_subtype_val
  have hneg (y : Sphere) : B (-y) = -B y := by simp [B]
  let U (b : Bool) : Set Sphere := if b then {y | 0 < B y} else {y | B y < 0}
  have hU (b : Bool) : IsOpen (U b) := by
    cases b
    · exact isOpen_lt hBcont continuous_const
    · exact isOpen_lt continuous_const hBcont
  let V := q '' (U true)
  have hz : q x ∈ V := ⟨x, real_inner_self_pos.mpr (ne_zero_of_mem_unit_sphere x), rfl⟩
  have hj (b : Bool) : (U b).InjOn q := by
    intro y hy y' hy' h
    rcases (q_eq ..).mp h with h | h
    · exact h
    · cases b
      · change B y < 0 at hy
        change B y' < 0 at hy'
        rw [h, hneg] at hy
        linarith
      · change 0 < B y at hy
        change 0 < B y' at hy'
        rw [h, hneg] at hy
        linarith
  have hs (b : Bool) : (U b).SurjOn q V := by
    rintro _ ⟨y, hy, rfl⟩
    cases b
    · refine ⟨-y, ?_, q_neg y⟩
      change B (-y) < 0
      change 0 < B y at hy
      rw [hneg]
      linarith
    · exact ⟨y, hy, rfl⟩
  have hdis : Pairwise (Disjoint on U) := by
    intro b b' hne
    change Disjoint (U b) (U b')
    rw [Set.disjoint_left]
    intro y hy hy'
    cases b <;> cases b'
    · exact hne rfl
    · change B y < 0 at hy
      change 0 < B y at hy'
      linarith
    · change 0 < B y at hy
      change B y < 0 at hy'
      linarith
    · exact hne rfl
  have htot : q ⁻¹' V ⊆ ⋃ b, U b := by
    intro y hy
    obtain ⟨y', hy', h⟩ := hy
    change 0 < B y' at hy'
    rcases (q_eq ..).mp h with rfl | h
    · exact mem_iUnion.mpr ⟨true, hy'⟩
    · refine mem_iUnion.mpr ⟨false, ?_⟩
      change B y < 0
      rw [h, hneg] at hy'
      linarith
  letI : Nonempty (ProjectivePlane → Sphere) := ⟨fun _ => x⟩
  have hOpen (i : Bool) {W : Set ProjectivePlane} (hWV : W ⊆ V) :
      IsOpen W ↔ IsOpen (q ⁻¹' W ∩ U i) := by
    constructor
    · intro h
      exact (h.preimage isQuotientMap_quotient_mk'.continuous).inter (hU i)
    · intro h
      have hh : q '' (q ⁻¹' W ∩ U i) = W := by
        apply subset_antisymm
        · rintro _ ⟨x,hx,rfl⟩; exact hx.1
        · intro x hx
          obtain ⟨y,hy,hxy⟩ := hs i (hWV hx)
          exact ⟨y, ⟨show q y ∈ W from hxy.symm ▸ hx, hy⟩, hxy⟩
      rw [← hh]
      exact q_open _ h
  refine (IsEvenlyCovered.of_trivialization
    (t := (q_open _ (hU true)).trivializationDiscrete U V (fun i _ hWV => hOpen i hWV) hj hs hdis htot)
    ?_).to_isEvenlyCovered_preimage
  simpa using hz

private lemma sphere_finrank : Module.finrank ℝ Space = 2 + 1 := by simp [Space]

private lemma sphere_vertex_compl {K : Set Sphere} (hK : K.Finite) (a : Sphere) :
    IsConnected (K ∪ {a})ᶜ := by
  letI : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨sphere_finrank⟩
  let φ := stereographic' 2 a
  have ht : φ.target = univ := stereographic'_target a
  have hs : φ.source = {a}ᶜ := stereographic'_source a
  have hrank : 1 < Module.rank ℝ Plane := by
    rw [← Module.finrank_eq_rank ℝ Plane]
    norm_num [Plane, finrank_euclideanSpace_fin]
  have hc : IsConnected ((φ '' (K ∩ φ.source))ᶜ) :=
    (hK.inter_of_left _ |>.image φ |>.countable).isConnected_compl_of_one_lt_rank hrank
  have hsub : ((φ '' (K ∩ φ.source))ᶜ) ⊆ φ.target := by rw [ht]; exact subset_univ _
  have heq : φ.symm '' ((φ '' (K ∩ φ.source))ᶜ) = (K ∪ {a})ᶜ := by
    rw [φ.symm_image_eq_source_inter_preimage hsub, hs]
    ext x
    constructor
    · intro hx
      exact fun h => h.elim (fun hKx => hx.2 ⟨x, ⟨hKx, hs.symm ▸ hx.1⟩, rfl⟩) hx.1
    · intro hx
      have hxa : x ∈ ({a} : Set Sphere)ᶜ := fun h => hx (Or.inr h)
      refine ⟨hxa, ?_⟩
      rintro ⟨y, hy, hxy⟩
      exact hx (Or.inl ((φ.injOn (hs.symm ▸ hy.2) (hs.symm ▸ hxa) hxy) ▸ hy.1))
  rw [← heq]
  exact hc.image φ.symm (φ.continuousOn_invFun.mono hsub)

set_option maxHeartbeats 2000000 in
/-- A finite embedded graph misses a sphere point. Otherwise, deleting its vertices
leaves a closed separation by the edges (or, for a single edge, by its two halves
after deleting the midpoint). Projection from a missing point then preserves the drawing. -/
private lemma plane_of_sphere {W : Type} [Finite W] (H : SimpleGraph W) (h : Embeds (X := Sphere) H) :
    Embeds (X := Plane) H := by
  classical
  obtain ⟨p, arc, ha, hd⟩ := h
  let mid : Interval := ⟨(1 : ℝ) / 2, by constructor <;> norm_num⟩
  have hml : mid ≠ leftEnd := by
    intro h'; have := congrArg Subtype.val h'; norm_num [mid, leftEnd] at this
  have hmr : mid ≠ rightEnd := by
    intro h'; have := congrArg Subtype.val h'; norm_num [mid, rightEnd] at this
  have hm (e : H.edgeSet) : arc e mid ∉ range p := by
    intro h'
    have hv := (ha e).2.2.2 (show arc e mid ∈ range (arc e) ∩ range p from ⟨⟨mid, rfl⟩, h'⟩)
    rw [← (ha e).2.2.1] at hv
    rcases hv with hl | hr
    · exact hml ((ha e).2.1 hl)
    · exact hmr ((ha e).2.1 (mem_singleton_iff.mp hr))
  have hclosed (e : H.edgeSet) : IsClosed (range (arc e)) :=
    (isCompact_range (ha e).1).isClosed
  have hmissing : ∃ a : Sphere, a ∉ range p ∧ ∀ e : H.edgeSet, a ∉ range (arc e) := by
    by_cases hnone : IsEmpty H.edgeSet
    · let a : Sphere := ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
      obtain ⟨x, hx⟩ := (sphere_vertex_compl (finite_range p) a).nonempty
      exact ⟨x, fun hp => hx (Or.inl hp), fun e => isEmptyElim e⟩
    · letI : Nonempty H.edgeSet := not_isEmpty_iff.mp hnone
      let e : H.edgeSet := Classical.arbitrary _
      by_cases he : ∃ f : H.edgeSet, f ≠ e
      · obtain ⟨f, hfe⟩ := he
        by_contra! hcov
        have hl : arc e leftEnd ∈ range p := by
          have h' : arc e leftEnd ∈ ({arc e leftEnd, arc e rightEnd} : Set Sphere) := Or.inl rfl
          rw [(ha e).2.2.1] at h'
          exact (image_subset_range _ _) h'
        have hcon : IsPreconnected (range p)ᶜ := by
          convert (sphere_vertex_compl (finite_range p) (arc e leftEnd)).isPreconnected using 1
          rw [union_eq_left.mpr (singleton_subset_iff.mpr hl)]
        let U := range (arc e)
        let T := ⋃ f : {f : H.edgeSet // f ≠ e}, range (arc f)
        have hT : IsClosed T := isClosed_iUnion_of_finite fun f => hclosed f
        have huT : (range p)ᶜ ⊆ U ∪ T := by
          intro x hx
          obtain ⟨f, hf⟩ := hcov x hx
          by_cases heq : f = e
          · exact Or.inl (by subst f; exact hf)
          · exact Or.inr (mem_iUnion.mpr ⟨⟨f,heq⟩, hf⟩)
        obtain ⟨x,hx,hxe,hxT⟩ := isPreconnected_closed_iff.mp hcon U T (hclosed e) hT huT
          ⟨arc e mid, hm e, ⟨mid, rfl⟩⟩
          ⟨arc f mid, hm f, mem_iUnion.mpr ⟨⟨f,hfe⟩, ⟨mid, rfl⟩⟩⟩
        obtain ⟨f, hf⟩ := mem_iUnion.mp hxT
        exact hx (image_subset_range _ _ (hd e f (Ne.symm f.2) ⟨hxe, hf⟩))
      · by_contra! hcov
        let a := arc e mid
        have hcon := (sphere_vertex_compl (finite_range p) a).isPreconnected
        let L := arc e '' {t : Interval | (t : ℝ) ≤ 1/2}
        let R := arc e '' {t : Interval | 1/2 ≤ (t : ℝ)}
        have hL : IsClosed L := (IsClosed.isCompact (isClosed_le continuous_subtype_val continuous_const)).image (ha e).1 |>.isClosed
        have hR : IsClosed R := (IsClosed.isCompact (isClosed_le continuous_const continuous_subtype_val)).image (ha e).1 |>.isClosed
        have hLR : (range p ∪ {a})ᶜ ⊆ L ∪ R := by
          intro x hx
          obtain ⟨f, t, rfl⟩ := hcov x (fun hp => hx (Or.inl hp))
          have hfe : f = e := not_ne_iff.mp (fun hh => he ⟨f, hh⟩)
          subst f
          rcases le_total (t : ℝ) (1/2) with h | h
          · exact Or.inl ⟨t,h,rfl⟩
          · exact Or.inr ⟨t,h,rfl⟩
        let tl : Interval := ⟨(1 : ℝ) / 4, by constructor <;> norm_num⟩
        let tr : Interval := ⟨(3 : ℝ) / 4, by constructor <;> norm_num⟩
        have hpoint (t : Interval) (hl : t ≠ leftEnd) (hr : t ≠ rightEnd) (hm' : t ≠ mid) :
            arc e t ∈ (range p ∪ {a})ᶜ := by
          intro hh
          rcases hh with h | h
          · have hv := (ha e).2.2.2 (show arc e t ∈ range (arc e) ∩ range p from ⟨⟨t,rfl⟩,h⟩)
            rw [← (ha e).2.2.1] at hv
            rcases hv with h | h
            · exact hl ((ha e).2.1 h)
            · exact hr ((ha e).2.1 (mem_singleton_iff.mp h))
          · exact hm' ((ha e).2.1 (mem_singleton_iff.mp h))
        have htl : arc e tl ∈ (range p ∪ {a})ᶜ := by
          apply hpoint <;> intro h' <;> have hh := congrArg Subtype.val h' <;> norm_num [tl,leftEnd,rightEnd,mid] at hh
        have htr : arc e tr ∈ (range p ∪ {a})ᶜ := by
          apply hpoint <;> intro h' <;> have hh := congrArg Subtype.val h' <;> norm_num [tr,leftEnd,rightEnd,mid] at hh
        obtain ⟨x,hx,⟨t,ht,htx⟩,⟨u,hu,hux⟩⟩ := isPreconnected_closed_iff.mp hcon L R hL hR hLR
          ⟨arc e tl, htl, ⟨tl, by norm_num [tl], rfl⟩⟩
          ⟨arc e tr, htr, ⟨tr, by norm_num [tr], rfl⟩⟩
        have htu := (ha e).2.1 (htx.trans hux.symm)
        subst u
        have ht' : t = mid := Subtype.ext (le_antisymm ht hu)
        exact hx (Or.inr (htx.symm.trans (congrArg (arc e) ht')))
  obtain ⟨a, hp0, ha0⟩ := hmissing
  letI : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨sphere_finrank⟩
  let φ := stereographic' 2 a
  have hp (w : W) : p w ∈ φ.source := by
    rw [stereographic'_source]
    exact fun he => hp0 ⟨w, mem_singleton_iff.mp he⟩
  have harc (e : H.edgeSet) (t : Interval) : arc e t ∈ φ.source := by
    rw [stereographic'_source]
    exact fun he => ha0 e ⟨t, mem_singleton_iff.mp he⟩
  refine ⟨⟨φ ∘ p, fun x y h => p.injective (φ.injOn (hp x) (hp y) h)⟩,
    fun e => φ ∘ arc e, ?_, ?_⟩
  · intro e
    refine ⟨φ.continuousOn_toFun.comp_continuous (ha e).1 (harc e),
      fun x y h => (ha e).2.1 (φ.injOn (harc e x) (harc e y) h), ?_, ?_⟩
    · change {φ (arc e leftEnd), φ (arc e rightEnd)} = (φ ∘ p) '' {v | v ∈ e.val}
      rw [image_comp, ← (ha e).2.2.1, image_pair]
    · rintro _ ⟨⟨t, rfl⟩, ⟨w, hw⟩⟩
      have hw' := φ.injOn (hp w) (harc e t) hw
      obtain ⟨v, hv, hv'⟩ := (ha e).2.2.2 ⟨⟨t, rfl⟩, ⟨w, hw'⟩⟩
      exact ⟨v, hv, congrArg φ hv'⟩
  · intro e f hef
    rintro _ ⟨⟨t, rfl⟩, ⟨u, hu⟩⟩
    have hu' := φ.injOn (harc f u) (harc e t) hu
    obtain ⟨w, hw, hw'⟩ := hd e f hef ⟨⟨t, rfl⟩, ⟨u, hu'⟩⟩
    exact ⟨w, hw, congrArg φ hw'⟩

private lemma left_ne_right : leftEnd ≠ rightEnd := by
  intro h
  have h' := congrArg Subtype.val h
  norm_num [leftEnd, rightEnd] at h'

private lemma q_fiber (z : ProjectivePlane) : (q ⁻¹' {z}).Finite := by
  obtain ⟨x, rfl⟩ := isQuotientMap_quotient_mk'.surjective z
  refine (finite_singleton (-x) |>.insert x).subset ?_
  intro y hy
  exact (q_eq y x).mp hy

set_option maxHeartbeats 6000000 in
/-- Vertices are the fibers of the drawn vertices; each base edge lifts once for
each starting point. Uniqueness of lifts gives both local bijectivity and disjoint
different lifts of the same base edge. -/
private lemma sphere_graph_pullback {V : Type} [Finite V] (G : SimpleGraph V)
    (h : Embeds (X := ProjectivePlane) G) :
    ∃ (W : Type) (_ : Finite W) (H : SimpleGraph W) (proj : W → V),
      Embeds (X := Sphere) H ∧ Function.Surjective proj ∧
        ∀ w, BijOn proj (H.neighborSet w) (G.neighborSet (proj w)) := by
  classical
  obtain ⟨p, arc, ha, hd⟩ := h
  have hend (e : G.edgeSet) : ∃ u v : V, p u = arc e leftEnd ∧ p v = arc e rightEnd ∧
      e.val = s(u,v) ∧ u ≠ v := by
    have hl : arc e leftEnd ∈ p '' {v | v ∈ e.val} := (ha e).2.2.1 ▸ Or.inl rfl
    have hr : arc e rightEnd ∈ p '' {v | v ∈ e.val} := (ha e).2.2.1 ▸ Or.inr rfl
    obtain ⟨u, hu, hul⟩ := hl
    obtain ⟨v, hv, hvr⟩ := hr
    have huv : u ≠ v := fun huv => left_ne_right ((ha e).2.1 (hul.symm.trans (huv ▸ hvr)))
    exact ⟨u,v,hul,hvr,(Sym2.mem_and_mem_iff huv).mp ⟨hu,hv⟩,huv⟩
  choose u v hu hv he hn using hend
  have hvertex (e : G.edgeSet) {w : V} {t : Interval} (h : arc e t = p w) :
      t = leftEnd ∨ t = rightEnd := by
    have hx := (ha e).2.2.2 (show arc e t ∈ range (arc e) ∩ range p from ⟨⟨t,rfl⟩,⟨w,h.symm⟩⟩)
    rw [← (ha e).2.2.1] at hx
    rcases hx with hl | hr
    · exact Or.inl ((ha e).2.1 hl)
    · exact Or.inr ((ha e).2.1 (mem_singleton_iff.mp hr))
  let W := {w : V × Sphere // q w.2 = p w.1}
  let proj (w : W) : V := w.val.1
  let X (w : W) : Sphere := w.val.2
  have Xq (w : W) : q (X w) = p (proj w) := w.property
  have Xinj : Function.Injective X := by
    intro a b hab
    apply Subtype.ext
    exact Prod.ext (p.injective ((Xq a).symm.trans ((congrArg q hab).trans (Xq b)))) hab
  have fiW : Finite W := by
    let K : Set (V × Sphere) := {w | q w.2 = p w.1}
    have hK : K.Finite := by
      apply Set.Finite.of_finite_fibers Prod.fst (s := K) (toFinite _)
      intro a _
      refine ((finite_singleton a).prod (q_fiber (p a))).subset ?_
      rintro ⟨b,x⟩ ⟨h₁,h₂⟩
      change b = a at h₂
      subst b
      exact ⟨rfl,h₁⟩
    exact hK.to_subtype
  have psur : Function.Surjective proj := by
    intro w
    obtain ⟨x, hx⟩ := isQuotientMap_quotient_mk'.surjective (p w)
    exact ⟨⟨(w,x),hx⟩,rfl⟩
  let L := {z : G.edgeSet × Sphere // q z.2 = arc z.1 leftEnd}
  let b (l : L) : G.edgeSet := l.val.1
  let path (l : L) : C(Interval, Sphere) :=
    q_cover.liftPath ⟨arc (b l), (ha _).1⟩ l.val.2 l.property.symm
  have lq (l : L) (t : Interval) : q (path l t) = arc (b l) t := by
    exact congrFun (q_cover.liftPath_lifts ⟨arc (b l), (ha _).1⟩ l.val.2 l.property.symm) t
  have lzero (l : L) : path l leftEnd = l.val.2 := q_cover.liftPath_zero ..
  have linj (l : L) : Function.Injective (path l) := fun t t' h =>
    (ha _).2.1 ((lq l t).symm.trans ((congrArg q h).trans (lq l t')))
  let src (l : L) : W := ⟨(u (b l), path l leftEnd), (lq l _).trans (hu _).symm⟩
  let dst (l : L) : W := ⟨(v (b l), path l rightEnd), (lq l _).trans (hv _).symm⟩
  have hsd (l : L) : src l ≠ dst l := fun h => hn _ (congrArg proj h)
  have nagree {l m : L} (hb : b l = b m) (t : Interval) (ht : path l t = path m t) : l = m := by
    have heq : (path l : Interval → Sphere) = path m :=
      q_cover.eq_of_comp_eq (path l).continuous (path m).continuous
        (funext fun t => (lq l t).trans (hb ▸ (lq m t).symm)) t ht
    exact Subtype.ext (Prod.ext hb ((lzero l).symm.trans ((congrFun heq leftEnd).trans (lzero m))))
  have start (e : G.edgeSet) (w : W) (h : proj w = u e) : ∃ l : L, b l = e ∧ src l = w := by
    let l : L := ⟨(e, X w), (Xq w).trans ((congrArg p h).trans (hu e))⟩
    exact ⟨l,rfl,Xinj (lzero l)⟩
  have finish (e : G.edgeSet) (w : W) (h : proj w = v e) : ∃ l : L, b l = e ∧ dst l = w := by
    obtain ⟨x, hx⟩ := isQuotientMap_quotient_mk'.surjective (arc e leftEnd)
    let l : L := ⟨(e,x),hx⟩
    have hr : q (path l rightEnd) = q (X w) := (lq l _).trans ((hv e).symm.trans
      ((congrArg p h).symm.trans (Xq w).symm))
    rcases (q_eq ..).mp hr with h' | h'
    · exact ⟨l,rfl,Xinj h'⟩
    · let m : L := ⟨(e,-x), (q_neg x).trans hx⟩
      have hpath : (path m : Interval → Sphere) = fun t => -path l t :=
        q_cover.eq_of_comp_eq (path m).continuous (continuous_sphere_neg.comp (path l).continuous)
          (funext fun t => (lq m t).trans ((q_neg (path l t)).trans (lq l t)).symm) leftEnd
          ((lzero m).trans (congrArg Neg.neg (lzero l).symm))
      exact ⟨m,rfl,Xinj ((congrFun hpath rightEnd).trans (by rw [h',neg_neg]))⟩
  let E (l : L) : Sym2 W := s(src l, dst l)
  have Ebase (l : L) : Sym2.map proj (E l) = (b l).val := (he _).symm
  have Einj : Function.Injective E := by
    intro l m heq
    have hb : b l = b m := Subtype.ext ((Ebase l).symm.trans ((congrArg (Sym2.map proj) heq).trans (Ebase m)))
    rcases Sym2.eq_iff.mp heq with hh | hh
    · exact nagree hb leftEnd (congrArg X hh.1)
    · have hproj : u (b l) = v (b m) := congrArg proj hh.1
      rw [← hb] at hproj
      exact (hn _ hproj).elim
  let H := SimpleGraph.fromEdgeSet (range E)
  have HE : H.edgeSet = range E := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    constructor
    · exact And.left
    · rintro ⟨l, rfl⟩
      exact ⟨⟨l,rfl⟩, by simpa [E] using hsd l⟩
  have adj (w z : W) : H.Adj w z ↔ ∃ l : L, (src l = w ∧ dst l = z) ∨ (src l = z ∧ dst l = w) := by
    rw [← SimpleGraph.mem_edgeSet, HE]
    exact exists_congr fun l => Sym2.eq_iff
  have hNbr (w z : W) (h : H.Adj w z) : G.Adj (proj w) (proj z) := by
    obtain ⟨l,h⟩ := (adj w z).mp h
    have hp' : G.Adj (u (b l)) (v (b l)) := (SimpleGraph.mem_edgeSet G).mp ((he _).symm ▸ (b l).property)
    rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact (congrArg proj h1) ▸ (congrArg proj h2) ▸ hp'
    · exact (congrArg proj h1) ▸ (congrArg proj h2) ▸ hp'.symm
  refine ⟨W, fiW, H, proj, ?_, psur, ?_⟩
  · let liftIdx (e : H.edgeSet) : L := (show e.val ∈ range E from HE ▸ e.property).choose
    have li (e : H.edgeSet) : E (liftIdx e) = e.val :=
      (show e.val ∈ range E from HE ▸ e.property).choose_spec
    have ep (e : H.edgeSet) (w : W) : w ∈ e.val ↔ w = src (liftIdx e) ∨ w = dst (liftIdx e) := by
      rw [← li]; exact Sym2.mem_iff
    have hlvertex (e : H.edgeSet) (t : Interval) (w : W) (h : path (liftIdx e) t = X w) : w ∈ e.val := by
      have ht := hvertex _ ((lq _ t).symm.trans ((congrArg q h).trans (Xq w)))
      rcases ht with rfl | rfl
      · exact (ep e w).mpr (Or.inl (Xinj h.symm))
      · exact (ep e w).mpr (Or.inr (Xinj h.symm))
    refine ⟨⟨X, Xinj⟩, fun e => path (liftIdx e), ?_, ?_⟩
    · intro e
      refine ⟨(path _).continuous, linj _, ?_, ?_⟩
      · ext x
        change x ∈ ({X (src (liftIdx e)), X (dst (liftIdx e))} : Set Sphere) ↔
          x ∈ X '' {w | w ∈ e.val}
        constructor
        · rintro (rfl | h')
          · exact ⟨_, (ep e _).mpr (Or.inl rfl), rfl⟩
          · obtain rfl := mem_singleton_iff.mp h'
            exact ⟨_, (ep e _).mpr (Or.inr rfl), rfl⟩
        · rintro ⟨w,hw,rfl⟩
          rcases (ep e w).mp hw with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
      · rintro _ ⟨⟨t,rfl⟩,⟨w,hw⟩⟩
        exact ⟨w,hlvertex e t w hw.symm,hw⟩
    · intro e f hef
      rintro _ ⟨⟨t,rfl⟩,⟨t',ht⟩⟩
      let l := liftIdx e
      let m := liftIdx f
      change path m t' = path l t at ht
      have hqq : arc (b l) t = arc (b m) t' :=
        (lq l t).symm.trans ((congrArg q ht.symm).trans (lq m t'))
      have hbm : b l ≠ b m := by
        intro h
        have htt' : t = t' := (ha (b l)).2.1 (h ▸ hqq)
        subst t'
        have hlm := nagree h t ht.symm
        exact hef (Subtype.ext ((li e).symm.trans ((congrArg E hlm).trans (li f))))
      obtain ⟨w, _, hw⟩ := hd _ _ hbm ⟨⟨t,rfl⟩, ⟨t',hqq.symm⟩⟩
      let z : W := ⟨(w, path l t), (lq l t).trans hw.symm⟩
      exact ⟨z, ⟨hlvertex e t z rfl, hlvertex f t' z ht⟩, rfl⟩
  · intro w
    refine ⟨fun x hx => hNbr w x hx, ?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨l,hl⟩ := (adj w x).mp hx
      obtain ⟨m,hm⟩ := (adj w y).mp hy
      have hb (j : L) (z : W) (hj : (src j = w ∧ dst j = z) ∨ (src j = z ∧ dst j = w)) :
          (b j).val = s(proj w, proj z) := by
        rw [← Ebase]
        change s(proj (src j), proj (dst j)) = _
        rcases hj with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rw [h1,h2]
        exact Sym2.eq_swap
      have hbm : b l = b m := Subtype.ext ((hb l x hl).trans (hxy ▸ (hb m y hm).symm))
      rcases hl with ⟨hl1,hl2⟩ | ⟨hl1,hl2⟩ <;> rcases hm with ⟨hm1,hm2⟩ | ⟨hm1,hm2⟩
      · have he' := nagree hbm leftEnd (congrArg X (hl1.trans hm1.symm))
        exact hl2.symm.trans (he' ▸ hm2)
      · have h' : u (b l) = v (b m) := congrArg proj (hl1.trans hm2.symm)
        rw [← hbm] at h'
        exact (hn _ h').elim
      · have h' : u (b m) = v (b l) := congrArg proj (hm1.trans hl2.symm)
        rw [hbm] at h'
        exact (hn _ h').elim
      · have he' := nagree hbm rightEnd (congrArg X (hl2.trans hm2.symm))
        exact hl1.symm.trans (he' ▸ hm1)
    · intro z hz
      let e : G.edgeSet := ⟨s(proj w,z),(SimpleGraph.mem_edgeSet G).mpr hz⟩
      have hs : s(u e, v e) = s(proj w,z) := (he e).symm
      rcases Sym2.eq_iff.mp hs with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · obtain ⟨l,hl,hw⟩ := start e w h₁.symm
        exact ⟨dst l,(adj ..).mpr ⟨l,Or.inl ⟨hw,rfl⟩⟩,(congrArg v hl).trans h₂⟩
      · obtain ⟨l,hl,hw⟩ := finish e w h₂.symm
        exact ⟨src l,(adj ..).mpr ⟨l,Or.inr ⟨rfl,hw⟩⟩,(congrArg u hl).trans h₁⟩

theorem OMA.solution : OMA.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R1.H1 := by
  intro V inst G h
  obtain ⟨W, hW, H, proj, hH, hp, hcov⟩ := sphere_graph_pullback G h
  exact ⟨W,hW,H,proj,plane_of_sphere H hH,hp,hcov⟩
