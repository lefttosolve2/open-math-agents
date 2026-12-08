import OMAStatements.S_mo_392596
open Set OMA.S_mo_392596
namespace TC
abbrev Hull := convexHull ℝ (E := Plane)
abbrev B3 := AffineBasis (Fin 3) ℝ Plane
lemma segsplit {a b c x : Plane} (hc : c ∈ segment ℝ a b) (hx : x ∈ segment ℝ a b) : x ∈ segment ℝ a c ∨ x ∈ segment ℝ c b := by
  rw [segment_eq_image_lineMap] at hc hx
  obtain ⟨t, ht, rfl⟩ := hc
  obtain ⟨s, hs, rfl⟩ := hx
  let f : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap a b
  have h₀ : f 0 = a := by simp [f]
  have h₁ : f 1 = b := by simp [f]
  rcases le_total s t with h | h
  · left
    change f s ∈ segment ℝ a (f t)
    rw [← h₀, ← image_segment]
    exact mem_image_of_mem f ((segment_eq_Icc ht.1).symm ▸ ⟨hs.1, h⟩)
  · right
    change f s ∈ segment ℝ (f t) b
    rw [← h₁, ← image_segment]
    exact mem_image_of_mem f ((segment_eq_Icc ht.2).symm ▸ ⟨h, hs.2⟩)
lemma extreme_chord {P : Set Plane} {a b x : Plane} (ha : a ∈ P.extremePoints ℝ) (hb : b ∈ P.extremePoints ℝ) (hx : x ∈ P) (hab : a ≠ b) (hc : Collinear ℝ ({a,x,b} : Set Plane)) : x ∈ segment ℝ a b := by
  rcases hc.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact mem_segment_iff_wbtw.mpr h
  · rcases (mem_extremePoints_iff_forall_segment.mp hb).2 x hx a (extremePoints_subset ha) (mem_segment_iff_wbtw.mpr h) with h' | h'
    · simpa [h'] using right_mem_segment ℝ a b
    · exact (hab h').elim
  · rcases (mem_extremePoints_iff_forall_segment.mp ha).2 b (extremePoints_subset hb) x hx (mem_segment_iff_wbtw.mpr h) with h' | h'
    · exact (hab h'.symm).elim
    · simpa [h'] using left_mem_segment ℝ a b
lemma half_disjoint (f : Plane → ℝ) (ho : IsOpenMap f) {L R : Set Plane} (hl : L ⊆ f ⁻¹' Iic 0) (hr : R ⊆ f ⁻¹' Ici 0) : Disjoint (interior L) (interior R) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have h := ho.interior_preimage_subset_preimage_interior (interior_mono hl hx)
  have h' := ho.interior_preimage_subset_preimage_interior (interior_mono hr hy)
  simp only [interior_Iic, interior_Ici, mem_preimage, mem_Iio, mem_Ioi] at h h'
  exact lt_asymm h h'
lemma cut (f : Plane →ᵃ[ℝ] ℝ) {L R : Set Plane} (hL : L.Nonempty) (hR : R.Nonempty) (hl : L ⊆ f ⁻¹' Iic 0) (hr : R ⊆ f ⁻¹' Ici 0) (h0 : ∀ x ∈ Hull (L ∪ R), f x = 0 → x ∈ Hull L ∩ Hull R) : Hull L ∪ Hull R = Hull (L ∪ R) := by
  apply subset_antisymm (union_subset (convexHull_mono subset_union_left) (convexHull_mono subset_union_right))
  intro x hx
  change x ∈ convexHull ℝ (L ∪ R) at hx
  rw [convexHull_union hL hR, mem_convexJoin] at hx
  obtain ⟨a,ha,b,hb,hx⟩ := hx
  have hf₁ : f a ≤ 0 := convexHull_min hl ((convex_Iic _).affine_preimage f) ha
  have hf₂ : 0 ≤ f b := convexHull_min hr ((convex_Ici _).affine_preimage f) hb
  have hf : (0 : ℝ) ∈ f '' segment ℝ a b := by
    rw [image_segment, segment_eq_Icc (hf₁.trans hf₂)]
    exact ⟨hf₁,hf₂⟩
  obtain ⟨c,hc,hfc⟩ := hf
  have hcp : c ∈ Hull (L ∪ R) := (convex_convexHull ℝ _).segment_subset (convexHull_mono subset_union_left ha) (convexHull_mono subset_union_right hb) hc
  have hc' := h0 c hcp hfc
  exact (segsplit hc hx).imp (fun hz => (convex_convexHull ℝ _).segment_subset ha hc'.1 hz) (fun hz => (convex_convexHull ℝ _).segment_subset hc'.2 hb hz)
lemma bzero (b : B3) {p : Plane} (h : b.coord 0 p = 0) : Collinear ℝ ({b 1,p,b 2} : Set Plane) := by
  have h₁ := b.sum_coord_apply_eq_one p
  have h₂ := b.linear_combination_coord_eq_self p
  simp only [Fin.sum_univ_three, h, zero_add, zero_smul] at h₁ h₂
  have eq : AffineMap.lineMap (b 1) (b 2) (b.coord 2 p) = p := by
    rw [AffineMap.lineMap_apply_module, show 1 - b.coord 2 p = b.coord 1 p by linarith]
    exact h₂
  rw [Set.insert_comm]
  apply collinear_insert_of_mem_affineSpan_pair
  rw [← eq]
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
lemma ext_basis {s : Finset Plane} (h : 3 ≤ s.card) (P : Set Plane) (he : (s : Set Plane) ⊆ P.extremePoints ℝ) : ∃ b : B3, range b ⊆ s := by
  classical
  obtain ⟨t,ht,hc⟩ := Finset.exists_subset_card_eq h
  obtain ⟨a, b, c, hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hc
  have hsub : ({a,b,c} : Set Plane) ⊆ P.extremePoints ℝ := by
    intro x hx
    apply he (ht _)
    simpa using hx
  have ha := hsub (show a ∈ ({a,b,c} : Set Plane) by simp)
  have hb := hsub (show b ∈ ({a,b,c} : Set Plane) by simp)
  have hc := hsub (show c ∈ ({a,b,c} : Set Plane) by simp)
  have hind : AffineIndependent ℝ ![a,b,c] := by
    rw [affineIndependent_iff_not_collinear_set]
    intro hc'
    rcases hc'.wbtw_or_wbtw_or_wbtw with H | H | H
    · have := (mem_extremePoints_iff_forall_segment.mp hb).2 _ (extremePoints_subset ha) _ (extremePoints_subset hc) (mem_segment_iff_wbtw.mpr H)
      tauto
    · have := (mem_extremePoints_iff_forall_segment.mp hc).2 _ (extremePoints_subset hb) _ (extremePoints_subset ha) (mem_segment_iff_wbtw.mpr H)
      tauto
    · have := (mem_extremePoints_iff_forall_segment.mp ha).2 _ (extremePoints_subset hc) _ (extremePoints_subset hb) (mem_segment_iff_wbtw.mpr H)
      tauto
  refine ⟨⟨_, hind, hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Plane])⟩, ?_⟩
  change range ![a,b,c] ⊆ _
  rintro _ ⟨i,rfl⟩
  apply ht
  fin_cases i <;> simp
lemma split_basis (s : Finset Plane) (b : B3) (h : range b ⊆ s) (P : Set Plane) (hp : Convex ℝ P) (he : (s : Set Plane) ⊆ P.extremePoints ℝ) (hne : (s : Set Plane) ≠ range b) : ∃ (c : B3) (x : Plane), range c ⊆ s ∧ x ∈ s ∧ c.coord 0 x < 0 := by
  classical
  obtain ⟨x,hx,hn⟩ := Set.not_subset.mp (fun H => hne (Subset.antisymm H h))
  have hs : Hull (range b) ⊆ P := convexHull_min (h.trans (he.trans extremePoints_subset)) hp
  have ho : x ∉ Hull (range b) := fun H => hn (extremePoints_convexHull_subset (inter_extremePoints_subset_extremePoints_of_subset hs ⟨H,he hx⟩))
  change x ∉ convexHull ℝ (range b) at ho
  rw [b.convexHull_eq_nonneg_coord] at ho
  simp only [mem_setOf_eq,not_forall,not_le] at ho
  obtain ⟨i,hi⟩ := ho
  let c := b.reindex (Equiv.swap 0 i)
  exact ⟨c,x,by rintro _ ⟨j,rfl⟩; exact h (mem_range_self _),hx,by simpa [c] using hi⟩
lemma poly_reduce (G : Set Plane → Prop) (htri : ∀ t : B3, G (Hull (range t))) (hunion : ∀ L R, Disjoint (interior L) (interior R) → G L → G R → G (L ∪ R)) {P : Set Plane} (hP : Convex ℝ P) {s : Finset Plane} (hs : (s : Set Plane) ⊆ P.extremePoints ℝ) (hc : 3 ≤ s.card) : G (Hull s) := by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  obtain ⟨b,hbs⟩ := ext_basis hc P hs
  by_cases he : (s : Set Plane) = range b
  · rw [he]; apply htri
  obtain ⟨b,x,hbs,hx,hx'⟩ := split_basis s b hbs P hP hs he
  let f := b.coord 0
  let L := s.filter (fun y => f y ≤ 0)
  let R := s.filter (fun y => 0 ≤ f y)
  have hh (i : Fin 3) : b i ∈ s := hbs (mem_range_self i)
  have h1 : f (b 1) = 0 := by simp [f]
  have h2 : f (b 2) = 0 := by simp [f]
  have h0 : f (b 0) = 1 := by simp [f]
  have hL : (L : Set Plane) ⊆ f ⁻¹' Iic 0 := fun _ hy => (Finset.mem_filter.mp hy).2
  have hR : (R : Set Plane) ⊆ f ⁻¹' Ici 0 := fun _ hy => (Finset.mem_filter.mp hy).2
  have heq : (L : Set Plane) ∪ R = s := by ext y; simp [L,R]; grind
  have la : b 1 ∈ L := Finset.mem_filter.mpr ⟨hh _, h1.le⟩
  have lb : b 2 ∈ L := Finset.mem_filter.mpr ⟨hh _, h2.le⟩
  have ra : b 1 ∈ R := Finset.mem_filter.mpr ⟨hh _, h1.ge⟩
  have rb : b 2 ∈ R := Finset.mem_filter.mpr ⟨hh _, h2.ge⟩
  have lx : x ∈ L := Finset.mem_filter.mpr ⟨hx,hx'.le⟩
  have r0 : b 0 ∈ R := Finset.mem_filter.mpr ⟨hh _,by rw [h0]; norm_num⟩
  have card3 {a c d : Plane} {F : Finset Plane} (ha : a ∈ F) (hc : c ∈ F) (hd : d ∈ F) (h : a ≠ c) (h' : a ≠ d) (h'' : c ≠ d) : 3 ≤ F.card := by
    have H : ({a,c,d} : Finset Plane) ⊆ F := by intro y hy; simp only [Finset.mem_insert,Finset.mem_singleton] at hy; rcases hy with rfl|rfl|rfl <;> assumption
    simpa [h,h',h''] using Finset.card_le_card H
  have hij : Function.Injective b := b.ind.injective
  have h12 : b 1 ≠ b 2 := hij.ne (by decide)
  have hn1 : x ≠ b 1 := by rintro rfl; exact hx'.ne h1
  have hn2 : x ≠ b 2 := by rintro rfl; exact hx'.ne h2
  have hl : L ⊂ s := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
    intro eq
    have H := hL (eq.symm ▸ hh 0)
    change f (b 0) ≤ 0 at H
    linarith
  have hr : R ⊂ s := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
    intro eq
    exact hx'.not_ge (hR (eq.symm ▸ hx))
  have hue : Hull L ∪ Hull R = Hull s := by
    rw [← heq]
    apply cut f ⟨_,la⟩ ⟨_,ra⟩ hL hR
    intro y hy hfy
    rw [heq] at hy
    have H := extreme_chord (hs (hh 1)) (hs (hh 2)) (convexHull_min (hs.trans extremePoints_subset) hP hy) h12 (bzero b hfy)
    exact ⟨segment_subset_convexHull (s := (L : Set Plane)) la lb H, segment_subset_convexHull (s := (R : Set Plane)) ra rb H⟩
  rw [← hue]
  apply hunion
  · exact half_disjoint f (isOpenMap_barycentric_coord b 0) (convexHull_min hL ((convex_Iic _).affine_preimage f)) (convexHull_min hR ((convex_Ici _).affine_preimage f))
  · exact ih L hl (fun _ hx => hs (hl.le hx)) (card3 lx la lb hn1 hn2 h12)
  · exact ih R hr (fun _ hx => hs (hr.le hx)) (card3 r0 ra rb (hij.ne (by decide)) (hij.ne (by decide)) h12)

open AffineMap Metric
abbrev Triangle := Affine.Triangle ℝ Plane
abbrev Ind (a b c : Plane) := AffineIndependent ℝ ![a,b,c]
abbrev Tri (a b c : Plane) := convexHull ℝ ({a,b,c} : Set Plane)
def basis {a b c : Plane} (h : Ind a b c) : B3 := ⟨_, h, h.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Plane])⟩
lemma rangetri (v : Fin 3 → Plane) : range v = {v 0, v 1, v 2} := by ext x; simp [Fin.exists_fin_succ,eq_comm]
lemma vi (b : B3) : Ind (b 0) (b 1) (b 2) := by
  apply affineIndependent_iff_not_collinear_set.mpr
  rw [← rangetri]; exact affineIndependent_iff_not_collinear.mp b.ind

def Tiled (d : ℝ) (P : Set Plane) := ∃ S : Set Triangle, S.Finite ∧ (∀ x, x ∈ P ↔ ∃ t ∈ S, x ∈ t.closedInterior) ∧ S.Pairwise (fun t u => Disjoint (interior t.closedInterior) (interior u.closedInterior)) ∧ ∀ t ∈ S, diam t.closedInterior = d
lemma single (t : Triangle) : Tiled (diam t.closedInterior) t.closedInterior := ⟨{t},finite_singleton _,by simp,by simp,by simp⟩
lemma paste {ι : Type} [Finite ι] {d : ℝ} (P : ι → Set Plane) (h : ∀ i, Tiled d (P i)) (hd : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) : Tiled d (⋃ i, P i) := by
  classical
  choose S hS hu hp hD using h
  refine ⟨⋃ i, S i,finite_iUnion hS,?_,?_,?_⟩
  · intro x; simp only [mem_iUnion,hu]; aesop
  · intro t ht u hU hne
    obtain ⟨i,hi⟩ := mem_iUnion.mp ht
    obtain ⟨j,hj⟩ := mem_iUnion.mp hU
    by_cases hij : i = j
    · exact hp i hi (hij ▸ hj) hne
    · have sub {v : Triangle} {k : ι} (hv : v ∈ S k) : v.closedInterior ⊆ P k := fun x hx => (hu k x).2 ⟨v,hv,hx⟩
      exact (hd hij).mono (interior_mono (sub hi)) (interior_mono (sub hj))
  · intro t ht; obtain ⟨i,hi⟩ := mem_iUnion.mp ht; exact hD i t hi
lemma merge {d : ℝ} {L R : Set Plane} (hd : Disjoint (interior L) (interior R)) (hl : Tiled d L) (hr : Tiled d R) : Tiled d (L ∪ R) := by
  let p : Bool → Set Plane := fun i => if i then L else R
  have ha : ∀ i, Tiled d (p i) := by rintro (_|_) <;> assumption
  have h := paste p ha (by rintro (_|_) (_|_) hn <;> first | contradiction | exact hd | exact hd.symm)
  have he : (⋃ i, p i) = L ∪ R := by ext; simp [p,Bool.exists_bool,or_comm]
  exact he ▸ h
abbrev Good (P : Set Plane) := ∃ e : ℝ, 0 < e ∧ ∀ d, 0 < d → d < e → Tiled d P
lemma goodMerge {L R : Set Plane} (hD : Disjoint (interior L) (interior R)) (hL : Good L) (hR : Good R) : Good (L ∪ R) := by
  obtain ⟨l,hl,h₁⟩ := hL; obtain ⟨r,hr,h₂⟩ := hR
  exact ⟨min l r,lt_min hl hr,fun d hd hs => merge hD (h₁ _ hd (lt_min_iff.mp hs).1) (h₂ _ hd (lt_min_iff.mp hs).2)⟩
lemma get {d : ℝ} {P : Set Plane} (h : Tiled d P) : ∃ k : ℕ, ∃ T : Fin k → Triangle, IsEqualDiameterPartition P T := by
  classical
  obtain ⟨S,hS,hu,hp,hd⟩ := h
  letI := hS.fintype
  let e := (Fintype.equivFin S).symm
  let T : Fin (Fintype.card S) → Triangle := fun i => (e i).val
  refine ⟨_,T,?_,?_,d,fun i => hd _ (e i).2⟩
  · ext x
    rw [mem_iUnion,hu]
    exact ⟨fun ⟨i,hi⟩ => ⟨_,(e i).2,hi⟩,fun ⟨t,ht,hxt⟩ => ⟨e.symm ⟨t,ht⟩,by simpa [T] using hxt⟩⟩
  · intro i j hij
    exact hp (e i).2 (e j).2 (fun he => hij (e.injective (Subtype.ext he)))

lemma diam3 {a b c : Plane} (h1 : dist a c ≤ dist a b) (h2 : dist b c ≤ dist a b) : diam (Tri a b c) = dist a b := by
  let s : Set Plane := {a,b,c}
  have hs : s.Finite := by simp [s]
  have hh : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ dist a b := by
    intro x hx y hy
    simp [s] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all [dist_comm]
  have hball (x : Plane) (hx : x ∈ s) : convexHull ℝ s ⊆ closedBall x (dist a b) := convexHull_min (fun y hy => hh y hy x hx) (convex_closedBall _ _)
  have hball' (z : Plane) (hz : z ∈ convexHull ℝ s) : convexHull ℝ s ⊆ closedBall z (dist a b) := by
    apply convexHull_min _ (convex_closedBall _ _)
    intro x hx
    exact (dist_comm _ _).trans_le (hball x hx hz)
  apply le_antisymm (diam_le_of_forall_dist_le dist_nonneg (fun x hx y hy => hball' y hy hx))
  exact dist_le_diam_of_mem (hs.isCompact_convexHull (𝕜 := ℝ)).isBounded (subset_convexHull ℝ s (by simp [s])) (subset_convexHull ℝ s (by simp [s]))
lemma leaf {a b c : Plane} {d : ℝ} (hi : Ind a b c) (hab : dist a b = d) (hac : dist a c ≤ d) (hbc : dist b c ≤ d) : Tiled d (Tri a b c) := by
  let T : Triangle := ⟨_,hi⟩
  have H : T.closedInterior = Tri a b c := by rw [← T.convexHull_eq_closedInterior,rangetri]; rfl
  have hh := single T
  rwa [H,diam3 (hab ▸ hac) (hab ▸ hbc),hab] at hh
lemma child_ind {a b c : Plane} (hi : Ind a b c) {t : ℝ} (ht : t ≠ 0) : Ind a b (lineMap b c t) := by
  let u : ℝˣ := Units.mk0 t ht
  have H := hi.units_lineMap 1 (fun j => if j = 2 then u else 1)
  convert H using 1
  funext i
  fin_cases i <;> simp [u]
lemma cuttri {a b c : Plane} (hi : Ind a b c) {t : ℝ} (ht : t ∈ Ioo 0 1) : let p := lineMap b c t; Ind a b p ∧ Ind a c p ∧ Tri a b p ∪ Tri a c p = Tri a b c ∧ Disjoint (interior (Tri a b p)) (interior (Tri a c p)) := by
  let p := lineMap b c t
  have hind := child_ind hi ht.1.ne'
  refine ⟨hind,?_,?_,?_⟩
  · have hs : Ind a c b := by simpa [Ind,affineIndependent_iff_not_collinear_set,Set.pair_comm] using hi
    simpa [AffineMap.lineMap_apply_module,add_comm] using child_ind hs (sub_ne_zero.mpr ht.2.ne')
  · change Tri a b p ∪ Tri a c p = _
    have h : p ∈ segment ℝ b c := lineMap_mem_segment ℝ _ _ ⟨ht.1.le,ht.2.le⟩
    have hs : Convex ℝ (segment ℝ b c) := by rw [← convexHull_pair]; exact convex_convexHull _ _
    have eq : segment ℝ b p ∪ segment ℝ c p = segment ℝ b c := by
      apply subset_antisymm
      · exact union_subset (hs.segment_subset (left_mem_segment _ _ _) h) (hs.segment_subset (right_mem_segment _ _ _) h)
      · intro x hx; rw [segment_symm ℝ c p]; exact segsplit h hx
    simp only [Tri,convexHull_insert (insert_nonempty _ _),convexHull_pair,← convexJoin_union_right,eq]
  · let B := basis hind
    let f := B.coord 1
    have ha : f a = 0 := B.coord_apply_ne (j := 0) (by decide)
    have hb : f b = 1 := B.coord_apply_eq 1
    have hp : f (lineMap b c t) = 0 := B.coord_apply_ne (j := 2) (by decide)
    have H := hp
    rw [AffineMap.apply_lineMap,AffineMap.lineMap_apply_module,smul_eq_mul,smul_eq_mul,hb] at H
    have hc : f c ≤ 0 := by nlinarith [ht.1,ht.2]
    apply Disjoint.symm
    apply half_disjoint f (isOpenMap_barycentric_coord B 1)
    · apply convexHull_min _ ((convex_Iic _).affine_preimage f)
      rintro y (rfl | rfl | hy)
      · exact ha.le
      · exact hc
      · exact (mem_singleton_iff.mp hy) ▸ hp.le
    · apply convexHull_min _ ((convex_Ici _).affine_preimage f)
      rintro y (rfl | rfl | hy)
      · exact ha.ge
      · exact hb.ge.trans' zero_le_one
      · exact (mem_singleton_iff.mp hy) ▸ hp.ge
lemma cutpoint {a b c : Plane} {d : ℝ} (h1 : dist a b < d) (h2 : d < dist a c) : ∃ t ∈ Ioo (0:ℝ) 1, dist a (lineMap b c t) = d := by
  let f : ℝ → ℝ := fun t => dist a (lineMap b c t)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have h₁ : f 0 < d := by simpa [f] using h1
  have h₂ : d < f 1 := by simpa [f] using h2
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) hf.continuousOn (show d ∈ Icc (f 0) (f 1) from ⟨h₁.le,h₂.le⟩)
  exact ⟨t,⟨lt_of_le_of_ne ht.1 (fun eq => h₁.ne (eq.symm ▸ he)),lt_of_le_of_ne ht.2 (fun eq => h₂.ne (eq ▸ he.symm))⟩,he⟩
lemma smallthird {a b c : Plane} {d : ℝ} (hab : d < dist a b) (hac : dist a c < d) (hbc : dist b c < d) (hd : dist a b / 2 < d) : ∃ t ∈ Ioo (0:ℝ) 1, ∃ u ∈ Ioo (0:ℝ) 1, let x := lineMap b a t; let y := lineMap c a u; dist a x = d ∧ dist b y = d ∧ dist x b ≤ d ∧ dist a y ≤ d ∧ dist y c ≤ d ∧ dist x y ≤ d := by
  obtain ⟨u,hu,hy⟩ := cutpoint hbc (show d < dist b a by rwa [dist_comm])
  let t := 1 - d / dist a b
  have hd0 : 0 < d := dist_nonneg.trans_lt hac
  have hp : 0 < dist a b := hd0.trans hab
  have ht : t ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr ((div_lt_one hp).mpr hab), sub_lt_self _ (div_pos hd0 hp)⟩
  let x := lineMap b a t
  let y := lineMap c a u
  have hx : x ∈ segment ℝ b a := lineMap_mem_segment ℝ _ _ ⟨ht.1.le,ht.2.le⟩
  have hym : y ∈ segment ℝ c a := lineMap_mem_segment ℝ _ _ ⟨hu.1.le,hu.2.le⟩
  have hax : dist a x = d := by
    rw [dist_comm,show x = lineMap b a t by rfl, dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2.le), dist_comm b a]
    dsimp [t]; field_simp; ring
  have hxb : dist x b ≤ d := by
    rw [show x = lineMap b a t by rfl, dist_lineMap_left,Real.norm_eq_abs,abs_of_nonneg ht.1.le, dist_comm b a]
    dsimp [t]; field_simp; nlinarith
  have hxc : dist x c ≤ d := (convex_closedBall c d).segment_subset hbc.le hac.le hx
  have hya : dist y a ≤ d := (convex_closedBall a d).segment_subset ((dist_comm c a).trans_le hac.le) ((dist_self a).trans_le hd0.le) hym
  have hyc : dist y c ≤ d := (convex_closedBall c d).segment_subset ((dist_self c).trans_le hd0.le) hac.le hym
  have hyx : dist y x ≤ d := (convex_closedBall x d).segment_subset ((dist_comm c x).trans_le hxc) hax.le hym
  exact ⟨t,ht,u,hu,hax,hy,hxb,(dist_comm _ _).trans_le hya,hyc,(dist_comm _ _).trans_le hyx⟩
lemma rot (a b c : Plane) : ({a,b,c} : Set Plane) = {b,c,a} := by ext; simp only [mem_insert_iff,mem_singleton_iff]; tauto
lemma loc {a b c : Plane} {d : ℝ} (h : Ind a b c) (hab : d < dist a b) (hac : dist a c < d) (hbc : dist b c < d) (hd : dist a b / 2 < d) : Tiled d (Tri a b c) := by
  obtain ⟨t,ht,u,hu,hax,hby,hxb,hay,hyc,hxy⟩ := smallthird hab hac hbc hd
  let x := lineMap b a t; let y := lineMap c a u
  have h' : Ind b c a := by simpa only [Ind,affineIndependent_iff_not_collinear_set,rot a b c] using h
  obtain ⟨hc,ha,hU,hD⟩ := cuttri h' hu
  have ha' : Ind y b a := by simpa only [Ind,affineIndependent_iff_not_collinear_set,rot y b a] using ha
  obtain ⟨hb,hy,hU',hD'⟩ := cuttri ha' ht
  have g1 := leaf (a := b) (b := y) (c := c) (by simpa only [Ind,affineIndependent_iff_not_collinear_set,Set.pair_comm y c] using hc) hby hbc.le hyc
  have g2 := leaf (a := y) (b := b) (c := x) hb ((dist_comm _ _).trans hby) ((dist_comm _ _).trans_le hxy) ((dist_comm _ _).trans_le hxb)
  have g3 := leaf (a := a) (b := x) (c := y) (by simpa only [Ind,affineIndependent_iff_not_collinear_set,rot y a x,x] using hy) hax hay hxy
  have gy : Tiled d (Tri y b a) := by
    rw [← hU']; apply merge hD' g2
    simpa only [Tri,← rot y a x,x] using g3
  have gb : Tiled d (Tri b c a) := by
    rw [← hU]; apply merge hD
    · simpa only [Tri,Set.pair_comm y c,y] using g1
    · simpa only [Tri,rot y b a,y] using gy
  simpa only [Tri,rot a b c] using gb

lemma coord_ws (b : B3) (w : Fin 3 → ℝ) (hw : ∑ i, w i = 1) (i : Fin 3) : b.coord i (∑ j, w j • b j) = w i := by
  rw [← Finset.univ.affineCombination_eq_linear_combination _ _ hw]
  exact b.coord_apply_combination_of_mem (Finset.mem_univ _) hw
lemma coord1 (b : B3) {x : Plane} (h : x ∈ Hull (range b)) (i : Fin 3) : b.coord i x ∈ Icc (0:ℝ) 1 := by
  change x ∈ convexHull ℝ (range b) at h
  rw [b.convexHull_eq_nonneg_coord] at h
  change ∀ j, 0 ≤ b.coord j x at h
  exact ⟨h i, b.sum_coord_apply_eq_one x ▸ Finset.single_le_sum (f := fun j => b.coord j x) (fun j _ => h j) (Finset.mem_univ i)⟩
lemma shift (b : B3) (w : Fin 3 → ℝ) {r : ℝ} (hr : r ≠ 0) (hw : (∑ i, w i) + r = 1) : ∃ f : Plane →ᵃ[ℝ] Plane, Function.Bijective f ∧ (∀ i x, b.coord i (f x) = w i + r * b.coord i x) ∧ ∀ x y, dist (f x) (f y) = |r| * dist x y := by
  let a := ∑ i, w i • b i
  let f : Plane →ᵃ[ℝ] Plane := AffineMap.const ℝ Plane a + r • AffineMap.id ℝ Plane
  have hf (x : Plane) : f x = a + r • x := rfl
  have hd (x y : Plane) : dist (f x) (f y) = |r| * dist x y := by simp only [hf,dist_add_left,dist_smul₀,Real.norm_eq_abs]
  refine ⟨f,⟨fun x y h => ?_,fun y => ⟨r⁻¹ • (y - a),?_⟩⟩,?_,hd⟩
  · exact dist_eq_zero.mp (by have h' := hd x y; rw [h,dist_self] at h'; exact (mul_eq_zero.mp h'.symm).resolve_left (abs_ne_zero.mpr hr))
  · rw [hf,smul_smul,mul_inv_cancel₀ hr,one_smul]; abel
  · intro i x
    let v j := w j + r * b.coord j x
    have hv : ∑ j, v j = 1 := by simp [v,Finset.sum_add_distrib,← Finset.mul_sum,hw]
    have eq : (∑ j, v j • b j) = f x := by simp only [v,add_smul,Finset.sum_add_distrib,mul_smul,← Finset.smul_sum,b.linear_combination_coord_eq_self,hf,a]
    rw [← eq]; exact coord_ws b v hv i
abbrev Cell (b : B3) (n : ℕ) (q : Fin 3 → ℕ) := {x : Plane | ∀ i, (q i : ℝ) ≤ (n : ℝ) * b.coord i x ∧ (n : ℝ) * b.coord i x ≤ q i + 1}
lemma mkcell (b : B3) (n : ℕ) (hn : 0 < n) (q : Fin 3 → ℕ) {k : ℝ} (hk : k = 0 ∨ k = 1) (hs : (∑ i, (q i : ℝ)) + k + 1 = n) : ∃ c : B3, Hull (range c) = Cell b n q ∧ ∀ i j, dist (c i) (c j) = dist (b i) (b j) / n := by
  let r : ℝ := (1-2*k) / n
  let w i : ℝ := ((q i : ℝ) + k) / n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hr : r ≠ 0 := by rcases hk with rfl|rfl <;> norm_num [r,hn'.ne']
  have hw : (∑ i, w i) + r = 1 := by
    simp only [w,r,Fin.sum_univ_three] at *
    field_simp; linarith
  obtain ⟨f,hf,hfc,hfd⟩ := shift b w hr hw
  let p := f ∘ b
  have hi : AffineIndependent ℝ p := b.ind.map' f hf.1
  let c : B3 := ⟨p,hi,hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Plane])⟩
  have hc : ∀ x i, (n:ℝ) * b.coord i (f x) = q i + k + (1-2*k) * b.coord i x := by
    intro x i; rw [hfc]; dsimp [w,r]; field_simp
  refine ⟨c, ?_, ?_⟩
  · change convexHull ℝ (range (f ∘ b)) = _
    rw [Set.range_comp,← f.image_convexHull]
    ext y
    obtain ⟨x,rfl⟩ := hf.2 y
    rw [hf.1.mem_set_image]
    constructor
    · intro hx i
      have H := coord1 b hx i
      rw [hc]; rcases hk with rfl|rfl <;> constructor <;> linarith [H.1,H.2]
    · intro hx
      rw [b.convexHull_eq_nonneg_coord]; intro i
      have H := hx i
      rw [hc] at H
      rcases hk with rfl|rfl <;> linarith [H.1,H.2]
  · intro i j
    change dist (f (b i)) (f (b j)) = _
    rw [hfd]; rcases hk with rfl|rfl <;> norm_num [r,abs_of_pos hn',div_eq_inv_mul]
lemma boxes (v : Fin 3 → ℝ) (hv : ∀ i, 0 ≤ v i) {n : ℕ} (hn : 0 < n) (hs : ∑ i, v i = n) : ∃ q : Fin 3 → ℕ, ((∑ i, q i) + 1 = n ∨ (∑ i, q i) + 2 = n) ∧ ∀ i, (q i : ℝ) ≤ v i ∧ v i ≤ (q i : ℝ) + 1 := by
  let f i := ⌊v i⌋₊
  have hlo (i : Fin 3) : (f i : ℝ) ≤ v i := Nat.floor_le (hv _)
  have hhi (i : Fin 3) : v i < (f i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hl : (∑ i, f i) ≤ n := by exact_mod_cast (show (∑ i, (f i : ℝ)) ≤ (n : ℝ) from hs ▸ Finset.sum_le_sum (fun i _ => hlo i))
  have hu : n < (∑ i, f i) + 3 := by
    have H : (n : ℝ) < (∑ i, (f i : ℝ)) + 3 := by
      simp only [Fin.sum_univ_three] at *
      linarith [hhi 0,hhi 1,hhi 2]
    exact_mod_cast H
  by_cases e : (∑ i, f i) = n
  · have hEq (i : Fin 3) : v i = f i := by
      have he : (∑ i, (f i : ℝ)) = n := by exact_mod_cast e
      simp only [Fin.sum_univ_three] at hs he
      fin_cases i <;> dsimp <;> linarith [hlo 0,hlo 1,hlo 2]
    obtain ⟨j,hj⟩ : ∃ j, f j ≠ 0 := by by_contra! h; simp [h] at e; omega
    let q i := if i = j then f i - 1 else f i
    refine ⟨q,Or.inl ?_,?_⟩
    · simp only [Fin.sum_univ_three] at *
      fin_cases j <;> simp [q] at * <;> omega
    · intro i
      rw [hEq i]
      by_cases H : i = j
      · subst i; simp [q, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hj)]
      · simp [q,H]
  · exact ⟨f,by omega,fun i => ⟨hlo i,(hhi i).le⟩⟩
lemma grid (b : B3) {n : ℕ} (hn : 0 < n) (d : ℝ) (ht : ∀ c : B3, (∀ i j, dist (c i) (c j) = dist (b i) (b j) / n) → Tiled d (Hull (range c))) : Tiled d (Hull (range b)) := by
  classical
  let I := {q : Fin 3 → Fin (n+1) // (∑ i, (q i).val) + 1 = n ∨ (∑ i, (q i).val) + 2 = n}
  let q (j : I) (i : Fin 3) := (j.val i).val
  let C (j : I) := Cell b n (q j)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hu : (⋃ j, C j) = Hull (range b) := by
    ext x
    change x ∈ (⋃ j, C j) ↔ x ∈ convexHull ℝ (range b)
    rw [mem_iUnion,b.convexHull_eq_nonneg_coord]
    change (∃ j, x ∈ C j) ↔ ∀ i, 0 ≤ b.coord i x
    constructor
    · rintro ⟨j,hx⟩ i
      have H := (hx i).1
      exact nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans H) hn'
    · intro hx
      obtain ⟨p,hs,hp⟩ := boxes (fun i => n * b.coord i x) (fun i => mul_nonneg hn'.le (hx i)) hn (by rw [← Finset.mul_sum,b.sum_coord_apply_eq_one,mul_one])
      have hle (i : Fin 3) : p i < n+1 := by
        have h := Finset.single_le_sum (f := p) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      exact ⟨⟨fun i => ⟨p i,hle i⟩,hs⟩,hp⟩
  rw [← hu]
  apply paste
  · intro j
    have hs : (∑ i, q j i) + 1 = n ∨ (∑ i, q j i) + 2 = n := j.property
    have hk : ∃ k : ℝ, (k = 0 ∨ k = 1) ∧ (∑ i, (q j i : ℝ)) + k + 1 = n := by
      rcases hs with h|h
      · refine ⟨0,Or.inl rfl,?_⟩; rw [add_zero]; exact_mod_cast h
      · refine ⟨1,Or.inr rfl,?_⟩; rw [add_assoc]; norm_num; exact_mod_cast h
    obtain ⟨k,hk,hsum⟩ := hk
    obtain ⟨c,he,hc⟩ := mkcell b n hn (q j) hk hsum
    change Tiled d (Cell b n (q j))
    rw [← he]; exact ht c hc
  · intro j l hjl
    obtain ⟨i,hi⟩ : ∃ i, q j i ≠ q l i := by
      by_contra! H
      exact hjl (Subtype.ext (funext (fun i => Fin.ext (H i))))
    have strict {z : Plane} {j : I} (hz : z ∈ interior (C j)) : (q j i : ℝ) < n * b.coord i z ∧ n * b.coord i z < q j i + 1 := by
      have sub : C j ⊆ b.coord i ⁻¹' Icc ((q j i : ℝ)/n) ((q j i + 1:ℝ)/n) := by
        intro y hy
        exact ⟨(div_le_iff₀ hn').2 (mul_comm (b.coord i y) _ ▸ (hy i).1), (le_div_iff₀ hn').2 (mul_comm (b.coord i y) _ ▸ (hy i).2)⟩
      have H := (isOpenMap_barycentric_coord b i).interior_preimage_subset_preimage_interior (interior_mono sub hz)
      rw [interior_Icc] at H
      simpa only [mul_comm (b.coord i z)] using And.intro ((div_lt_iff₀ hn').1 H.1) ((lt_div_iff₀ hn').1 H.2)
    rw [Set.disjoint_left]
    intro z hj hl
    have H := strict hj; have H' := strict hl
    rcases lt_or_gt_of_ne hi with h|h
    · have e : (q j i : ℝ) + 1 ≤ q l i := by exact_mod_cast h
      linarith [H.2,H'.1]
    · have e : (q l i : ℝ) + 1 ≤ q j i := by exact_mod_cast h
      linarith [H.1,H'.2]
lemma nice {a b c : Plane} (hi : Ind a b c) (h₁ : dist a c < dist a b) (h₂ : dist b c < dist a b) : Good (Tri a b c) := by
  let M := max (max (dist a c) (dist b c)) (dist a b/2)
  have hM : M < dist a b := max_lt (max_lt h₁ h₂) (by linarith [dist_nonneg (x := a) (y := c)])
  refine ⟨_, sub_pos.mpr hM, ?_⟩
  intro d hd hsmall
  let n := ⌊M / d⌋₊ + 1
  have hn : 0 < n := Nat.succ_pos _
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hmax : 0 ≤ M := le_trans dist_nonneg ((le_max_left _ _).trans (le_max_left _ _))
  have hnlo : M < (n:ℝ) * d := by
    apply (div_lt_iff₀ hd).mp
    simpa only [n,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (M / d)
  have hnhi : (n:ℝ) * d < dist a b := by
    have H := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hmax hd.le))
    simp only [n,Nat.cast_add,Nat.cast_one,add_mul,one_mul]; linarith
  let B := basis hi
  have eq : Hull (range B) = Tri a b c := by rw [rangetri]; rfl
  rw [← eq]
  apply grid B hn d
  intro C hC
  rw [rangetri]
  apply loc (vi C)
  · rw [hC]; exact (lt_div_iff₀ hn').mpr (mul_comm (n:ℝ) d ▸ hnhi)
  · rw [hC]; apply (div_lt_iff₀ hn').mpr
    change dist a c < _
    linarith [(le_max_left (dist a c) (dist b c)).trans (le_max_left _ (dist a b/2))]
  · rw [hC]; apply (div_lt_iff₀ hn').mpr
    change dist b c < _
    linarith [(le_max_right (dist a c) (dist b c)).trans (le_max_left _ (dist a b/2))]
  · rw [hC,div_div]; change dist a b / _ < _
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [le_max_right (max (dist a c) (dist b c)) (dist a b / 2)]
lemma allTri {a b c : Plane} (h : Ind a b c) : Good (Tri a b c) := by
  have iso {a b c : Plane} (hi : Ind a b c) (eq : dist a b = dist a c) (hle : dist b c ≤ dist a b) : Good (Tri a b c) := by
    let t := (1/2 : ℝ)
    have ht : t ∈ Ioo 0 1 := by constructor <;> norm_num [t]
    let p := lineMap b c t
    obtain ⟨h1,h2,he,hd⟩ := cuttri hi ht
    have hbc : b ≠ c := hi.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
    have hab : a ≠ b := hi.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
    have hpos := dist_pos.mpr hab
    have hball : p ∈ ball a (dist a b) := openSegment_subset_ball_of_ne (x := b) (y := c) (by simp [mem_closedBall,dist_comm]) (by simpa [mem_closedBall,dist_comm] using eq.ge) hbc (lineMap_mem_openSegment ℝ b c ht)
    have hpa : dist a p < dist a b := (dist_comm _ _).trans_lt hball
    have hpb : dist b p < dist a b := by rw [dist_comm,show p = lineMap b c t by rfl,dist_lineMap_left]; norm_num [t,Real.norm_eq_abs]; linarith
    have hpc : dist c p < dist a b := by rw [dist_comm,show p = lineMap b c t by rfl,dist_lineMap_right]; norm_num [t,Real.norm_eq_abs]; linarith
    rw [← he]; exact goodMerge hd (nice h1 hpa hpb) (nice h2 (eq ▸ hpa) (eq ▸ hpc))
  have longest {a b c : Plane} (hi : Ind a b c) (h1 : dist a c ≤ dist a b) (h2 : dist b c ≤ dist a b) : Good (Tri a b c) := by
    rcases h1.lt_or_eq with h1|h1
    · rcases h2.lt_or_eq with h2|h2
      · exact nice hi h1 h2
      · have H := iso (a := b) (b := a) (c := c) (by simpa only [Ind,affineIndependent_iff_not_collinear_set,Set.insert_comm a b] using hi) (by simpa [dist_comm] using h2.symm) (by simpa [dist_comm] using h1.le)
        simpa only [Tri,Set.insert_comm a b] using H
    · exact iso hi h1.symm h2
  rcases le_total (dist a c) (dist a b) with H|H
  · rcases le_total (dist b c) (dist a b) with H'|H'
    · exact longest h H H'
    · have q := longest (a := b) (b := c) (c := a) (by simpa only [Ind,affineIndependent_iff_not_collinear_set,rot a b c] using h) (by simpa [dist_comm] using H') (by simpa [dist_comm] using H.trans H')
      simpa only [Tri,rot a b c] using q
  · rcases le_total (dist b c) (dist a c) with H'|H'
    · have q := longest (a := a) (b := c) (c := b) (by simpa only [Ind,affineIndependent_iff_not_collinear_set,Set.pair_comm b c] using h) H (by simpa [dist_comm] using H')
      simpa only [Tri,Set.pair_comm b c] using q
    · have q := longest (a := b) (b := c) (c := a) (by simpa only [Ind,affineIndependent_iff_not_collinear_set,rot a b c] using h) (by simpa [dist_comm] using H.trans H') (by simpa [dist_comm] using H')
      simpa only [Tri,rot a b c] using q
lemma existence {n : ℕ} (hn : 3 ≤ n) {P : Set Plane} (hP : IsConvexPolygon n P) : ∃ k : ℕ, ∃ T : Fin k → Triangle, IsEqualDiameterPartition P T := by
  classical
  obtain ⟨v,rfl,he,-⟩ := hP
  let s := Finset.univ.map v
  have eq : (s : Set Plane) = range v := by simp [s]
  have hc : 3 ≤ s.card := by simpa [s] using hn
  have hh : ∀ b : B3, Good (Hull (range b)) := by intro b; rw [rangetri]; exact allTri (vi b)
  obtain ⟨e,he',h⟩ := poly_reduce Good hh (fun _ _ => goodMerge) (convex_convexHull ℝ (range v)) (s := s) (by simp [he,eq]) hc
  apply get (d := e/2)
  exact eq ▸ h (e/2) (by linarith) (by linarith)
lemma piece_bound {n k : ℕ} {P : Set Plane} (hP : IsConvexPolygon n P) {T : Fin k → Triangle} (hT : IsEqualDiameterPartition P T) : n ≤ 3 * k := by
  classical
  obtain ⟨v, -, he, -⟩ := hP
  obtain ⟨hu, -, -⟩ := hT
  let f : Fin k × Fin 3 → Plane := fun p => (T p.1).points p.2
  have h (i : Fin n) : ∃ j, f j = v i := by
    have hv : v i ∈ P.extremePoints ℝ := he.symm ▸ mem_range_self i
    have hi := extremePoints_subset hv
    rw [← hu, mem_iUnion] at hi
    obtain ⟨j, hj⟩ := hi
    have hs : (T j).closedInterior ⊆ P := hu ▸ subset_iUnion (fun j => (T j).closedInterior) j
    have hx := inter_extremePoints_subset_extremePoints_of_subset hs ⟨hj, hv⟩
    rw [← (T j).convexHull_eq_closedInterior] at hx
    obtain ⟨a, ha⟩ := extremePoints_convexHull_subset hx
    exact ⟨(j, a), ha⟩
  choose g hg using h
  have hginj : Function.Injective g := fun i j hij => v.injective ((hg i).symm.trans ((congrArg f hij).trans (hg j)))
  simpa [Nat.mul_comm] using Fintype.card_le_of_injective g hginj
end TC

theorem OMA.solution : type_of% @OMA.S_mo_392596.main := by
  classical
  refine ⟨fun n => (n + 2) / 3, ?_⟩
  intro n hn P hP
  have h := TC.existence hn hP
  refine ⟨Nat.find h, ⟨Nat.find_spec h, fun k hk => Nat.find_min' h hk⟩, ?_⟩
  obtain ⟨T, hT⟩ := Nat.find_spec h
  have hb := TC.piece_bound hP hT
  change (n + 2) / 3 ≤ Nat.find h
  omega