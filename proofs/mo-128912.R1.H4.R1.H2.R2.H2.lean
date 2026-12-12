import OMAReductions.R_mo_128912_R1_H4_R1_H2_R2

/-!
Two perpendicular long crossings depend on disjoint inputs once their central
overlap is resampled. A single-cell loss forces two separated Gilbert paths.
Local thinning, a surrounding circuit and Palm recentering transfer this
loss to the measurable Delaunay detour. The rectangle scale is arbitrary.

The plane arc and Jordan-crosscut lemmas are from the TJK formalization
project led by Micah Warren, copyright the TJK formalization project, under
Apache 2.0. TJK/Defs.lean and TJK/Plane/Arc.lean, JordanCrosscut.lean,
Basic.lean and Crosscut.lean are used at revision
f1836ae5f3cafb467a3553fe0848f2494ba1978a of
https://github.com/micah541/kaczynski-mathematical-works .
The last two modules are excerpts. Imports and section boundaries have
been adapted for this single-file distribution. The license follows below.
-/

/- Module BichromaticEdge -/
section
/-! A local strict empty disk between differently coloured finite point sets in the
Euclidean plane. No general-position or stochastic assumption is needed. -/

namespace ContinuumGeometry

open Set Metric Filter
open scoped Topology Convex RealInnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- At some point of the anchor segment, the two nearest-colour distances coincide. -/
theorem exists_equidistant_on_anchor_segment (A B : Set Plane) {a b : Plane}
    (ha : a ∈ A) (hb : b ∈ B) :
    ∃ x ∈ segment ℝ a b, infDist x A = infDist x B ∧
      infDist x A ≤ dist a b / 2 := by
  have hA : infDist a A = 0 := infDist_zero_of_mem ha
  have hB : infDist b B = 0 := infDist_zero_of_mem hb
  obtain ⟨x, hx, he⟩ := (convex_segment (𝕜 := ℝ) a b).isPreconnected.intermediate_value₂
    (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
    (continuous_infDist_pt (s := A)).continuousOn
    (continuous_infDist_pt (s := B)).continuousOn
    (hA ▸ infDist_nonneg) (hB ▸ infDist_nonneg)
  refine ⟨x, hx, he, ?_⟩
  have ha' : infDist x A ≤ dist x a := infDist_le_dist_of_mem ha
  have hb' : infDist x B ≤ dist x b := infDist_le_dist_of_mem hb
  have hsum := dist_add_dist_of_mem_segment hx
  rw [dist_comm a x] at hsum
  linarith

/-- If the opposite endpoint is at least one chord-length away, every other
point is strictly further from the chord midpoint than that endpoint's partner. -/
theorem half_chord_lt_dist_midpoint {u v z : Plane} (hzu : z ≠ u) (hzv : z ≠ v)
    (hfar : dist u v ≤ dist z u ∨ dist u v ≤ dist z v) :
    dist u v / 2 < dist z (midpoint ℝ u v) := by
  have hh := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq z u v
  have hzu' := dist_pos.mpr hzu
  have hzv' := dist_pos.mpr hzv
  have hn := dist_nonneg (x := z) (y := midpoint ℝ u v)
  have hc := dist_nonneg (x := u) (y := v)
  rcases hfar with h | h
  · have hs := sq_le_sq' (by linarith : - dist z u ≤ dist u v) h
    nlinarith [sq_pos_of_pos hzv']
  · have hs := sq_le_sq' (by linarith : - dist z v ≤ dist u v) h
    nlinarith [sq_pos_of_pos hzu']

/-- Squared-distance differences are affine in the disk centre. -/
theorem sq_dist_diff_lineMap (x m u z : Plane) (t : ℝ) :
    dist (AffineMap.lineMap x m t) z ^ 2 - dist (AffineMap.lineMap x m t) u ^ 2 =
      (1 - t) * (dist x z ^ 2 - dist x u ^ 2) + t * (dist m z ^ 2 - dist m u ^ 2) := by
  simp only [dist_eq_norm, norm_sub_sq_real, AffineMap.lineMap_apply_module,
    inner_add_left, real_inner_smul_left]
  ring

/-- Among tied nearest sites choose a shortest bichromatic chord. Its midpoint
strictly separates both endpoints from every other tied site, even when four
or more points lie on the same circle. -/
theorem shortest_bichromatic_chord (A B : Finset Plane) {x : Plane} {d : ℝ}
    (hA : ∃ u ∈ A, dist x u = d) (hB : ∃ v ∈ B, dist x v = d) :
    ∃ u ∈ A, ∃ v ∈ B, dist x u = d ∧ dist x v = d ∧
      ∀ z ∈ A ∪ B, dist x z = d → z ≠ u → z ≠ v →
        dist (midpoint ℝ u v) u < dist (midpoint ℝ u v) z := by
  classical
  let T := A.filter (fun z => dist x z = d)
  let U := B.filter (fun z => dist x z = d)
  have hT : T.Nonempty := by
    obtain ⟨u, hu, hd⟩ := hA
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, hd⟩⟩
  have hU : U.Nonempty := by
    obtain ⟨v, hv, hd⟩ := hB
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hd⟩⟩
  obtain ⟨⟨u, v⟩, hp, hmin⟩ := (T ×ˢ U).exists_min_image
    (fun q : Plane × Plane => dist q.1 q.2) (hT.product hU)
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp hp
  obtain ⟨hua, hud⟩ := Finset.mem_filter.mp hu
  obtain ⟨hvb, hvd⟩ := Finset.mem_filter.mp hv
  refine ⟨u, hua, v, hvb, hud, hvd, ?_⟩
  intro z hz hzd hzu hzv
  have hfar : dist u v ≤ dist z u ∨ dist u v ≤ dist z v := by
    rcases Finset.mem_union.mp hz with hza | hzb
    · right
      exact hmin (z, v) (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hza, hzd⟩, hv⟩)
    · left
      rw [dist_comm z u]
      exact hmin (u, z) (Finset.mem_product.mpr ⟨hu, Finset.mem_filter.mpr ⟨hzb, hzd⟩⟩)
  rw [dist_midpoint_left, Real.norm_two, dist_comm (midpoint ℝ u v) z]
  simpa [div_eq_inv_mul] using half_chord_lt_dist_midpoint hzu hzv hfar

/-- Move the centre a positive distance towards the selected chord's midpoint.
Finite strict inequalities persist, and a squared distance comparison is exactly
affine along this motion. -/
theorem strict_disk_by_perturbation (F : Finset Plane) {x u v : Plane}
    (htie : dist x u = dist x v)
    (hmin : ∀ z ∈ F, dist x u ≤ dist x z)
    (hchord : ∀ z ∈ F, dist x z = dist x u → z ≠ u → z ≠ v →
      dist (midpoint ℝ u v) u < dist (midpoint ℝ u v) z) :
    ∃ c ∈ segment ℝ x (midpoint ℝ u v), dist c u = dist c v ∧
      ∀ z ∈ F, z ≠ u → z ≠ v → dist c u < dist c z := by
  let m := midpoint ℝ u v
  let gain (z : Plane) (t : ℝ) :=
    (1 - t) * (dist x z ^ 2 - dist x u ^ 2) + t * (dist m z ^ 2 - dist m u ^ 2)
  have hevent : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ F, z ≠ u → z ≠ v → 0 < gain z t := by
    apply (F.eventually_all).2
    intro z hz
    by_cases hzu : z = u
    · exact Filter.Eventually.of_forall (fun _ h _ => (h hzu).elim)
    by_cases hzv : z = v
    · exact Filter.Eventually.of_forall (fun _ _ h => (h hzv).elim)
    rcases (hmin z hz).eq_or_lt with he | hs
    · have hm := hchord z hz he.symm hzu hzv
      have hsq := (sq_lt_sq₀ dist_nonneg dist_nonneg).mpr hm
      filter_upwards [self_mem_nhdsWithin] with t ht _ _
      have ht' : (0 : ℝ) < t := ht
      simpa [gain, he, m] using
        (mul_pos ht' (sub_pos.mpr hsq))
    · have h0 : 0 < gain z 0 := by
        simpa [gain] using sub_pos.mpr ((sq_lt_sq₀ dist_nonneg dist_nonneg).mpr hs)
      have hcont : Continuous (gain z) := by unfold gain; fun_prop
      have hnb : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < gain z t :=
        continuous_const.continuousAt.eventually_lt hcont.continuousAt h0
      exact (hnb.filter_mono nhdsWithin_le_nhds).mono (fun _ h _ _ => h)
  have hI : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, hall, ht⟩ := (hevent.and hI).exists
  let c := AffineMap.lineMap x m t
  refine ⟨c, lineMap_mem_segment ℝ x m ⟨ht.1.le, ht.2.le⟩, ?_, ?_⟩
  · have hm : dist m v = dist m u := by simp [m, dist_midpoint_right, dist_midpoint_left]
    have hh := sq_dist_diff_lineMap x m u v t
    rw [← htie, hm] at hh
    dsimp [c]
    nlinarith [dist_nonneg (x := AffineMap.lineMap x m t) (y := u),
      dist_nonneg (x := AffineMap.lineMap x m t) (y := v)]
  · intro z hz hzu hzv
    have hs := hall z hz hzu hzv
    have heq := sq_dist_diff_lineMap x m u z t
    apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
    change dist (AffineMap.lineMap x m t) u ^ 2 < dist (AffineMap.lineMap x m t) z ^ 2
    change 0 < (1 - t) * _ + t * _ at hs
    linarith

/-- A strictly empty witness disk for two sites of an arbitrary point configuration. -/
def StrictEmptyDisk (S : Set Plane) (c u v : Plane) : Prop :=
  u ∈ S ∧ v ∈ S ∧ u ≠ v ∧ dist c u = dist c v ∧
    ∀ z ∈ S, z ≠ u → z ≠ v → dist c u < dist c z

/-- Arbitrary sites outside the disk of radius 3L do not affect the conclusion.
The two colours are represented within distance L of the window centre and cover
all sites within distance 3L. The extracted sites are within 2L of the centre,
the edge length is at most 2L, and the whole witness disk fits in the window. -/
theorem exists_bichromatic_edge_in_window (S : Set Plane) (A B : Finset Plane)
    (hdisjoint : Disjoint A B) (hA : ∀ u ∈ A, u ∈ S) (hB : ∀ v ∈ B, v ∈ S)
    {a b o : Plane} {L : ℝ} (ha : a ∈ A) (hb : b ∈ B)
    (haL : dist a o ≤ L) (hbL : dist b o ≤ L)
    (hcover : ∀ z ∈ S, z ∈ closedBall o (3 * L) → z ∈ A ∪ B) :
    ∃ u ∈ A, ∃ v ∈ B, ∃ c : Plane, StrictEmptyDisk S c u v ∧
      dist u o ≤ 2 * L ∧ dist v o ≤ 2 * L ∧ dist u v ≤ 2 * L ∧
      dist c u ≤ L ∧ closedBall c (dist c u) ⊆ closedBall o (3 * L) := by
  classical
  obtain ⟨x, hx, he, hd⟩ := exists_equidistant_on_anchor_segment
    (A : Set Plane) (B : Set Plane) ha hb
  let d := infDist x (A : Set Plane)
  have hdL : d ≤ L := by
    have h := dist_triangle a o b
    rw [dist_comm o b] at h
    dsimp [d]
    linarith
  have hxL : dist x o ≤ L := (convex_closedBall o L).segment_subset haL hbL hx
  have hL : 0 ≤ L := dist_nonneg.trans haL
  obtain ⟨ua, hua, hae⟩ := A.finite_toSet.isCompact.exists_infDist_eq_dist ⟨a, ha⟩ x
  obtain ⟨vb, hvb, hbe⟩ := B.finite_toSet.isCompact.exists_infDist_eq_dist ⟨b, hb⟩ x
  obtain ⟨u, hu, v, hv, hdu, hdv, hchord⟩ := shortest_bichromatic_chord A B
    (d := d) ⟨ua, hua, hae.symm⟩ ⟨vb, hvb, hbe.symm.trans he.symm⟩
  have hmin : ∀ z ∈ A ∪ B, d ≤ dist x z := by
    intro z hz
    rcases Finset.mem_union.mp hz with hza | hzb
    · exact infDist_le_dist_of_mem (show z ∈ (A : Set Plane) from hza)
    · exact he.le.trans (infDist_le_dist_of_mem (show z ∈ (B : Set Plane) from hzb))
  obtain ⟨c, hcmem, hceq, hcstrict⟩ := strict_disk_by_perturbation (A ∪ B)
    (htie := hdu.trans hdv.symm) (by simpa only [hdu] using hmin)
    (by simpa only [hdu] using hchord)
  have hbound (q : Plane) (hq : dist x q = d) : dist q o ≤ 2 * L := by
    have htri := dist_triangle q x o
    rw [dist_comm q x, hq] at htri
    linarith
  have huwin := hbound u hdu
  have hvwin := hbound v hdv
  have hdiam : dist u v ≤ 2 * d := by
    have htri := dist_triangle u x v
    rw [dist_comm u x, hdu, hdv] at htri
    linarith
  have hmul : dist (midpoint ℝ u v) u ≤ d := by
    rw [dist_midpoint_left, Real.norm_two]
    linarith
  have hcrad : dist c u ≤ d :=
    (convex_closedBall u d).segment_subset hdu.le hmul hcmem
  have hmwin : midpoint ℝ u v ∈ closedBall o (2 * L) :=
    (convex_closedBall o (2 * L)).midpoint_mem huwin hvwin
  have hxwin : dist x o ≤ 2 * L := by linarith
  have hcwin : dist c o ≤ 2 * L :=
    (convex_closedBall o (2 * L)).segment_subset hxwin hmwin hcmem
  have hins : closedBall c (dist c u) ⊆ closedBall o (3 * L) := by
    intro z hz
    change dist z c ≤ dist c u at hz
    change dist z o ≤ 3 * L
    linarith [dist_triangle z c o]
  refine ⟨u, hu, v, hv, c, ⟨hA u hu, hB v hv, ?_, hceq, ?_⟩, huwin, hvwin,
    by linarith, hcrad.trans hdL, hins⟩
  · intro huv
    exact (Finset.disjoint_left.mp hdisjoint) hu (huv ▸ hv)
  · intro z hz hzu hzv
    by_contra! hle
    have hzwin := hins (show z ∈ closedBall c (dist c u) by
      simpa only [mem_closedBall, dist_comm z c] using hle)
    exact (hcstrict z (hcover z hz hzwin) hzu hzv).not_ge hle

end ContinuumGeometry
end

/- Module GilbertDetour -/
section
namespace OMA.S_mo_128912.Geometry

open Set Metric

/-- Euclidean path length is bounded by hop count in the official Gilbert graph. -/
theorem straight_dist_le_walk_length {s : Set Plane} {u v : vertices s}
    (w : (gilbert s).Walk u v) : dist (u : Plane) (v : Plane) ≤ (w.length : ℝ) := by
  induction w with
  | nil => simp
  | @cons a b c hab p ih =>
    have hstep : dist (a : Plane) (b : Plane) < 1 := hab.2
    have htri := dist_triangle (a : Plane) (b : Plane) (c : Plane)
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Every visited vertex is within the total hop count of the first vertex. -/
theorem dist_to_visited_le_walk_length {s : Set Plane} {u v z : vertices s}
    (w : (gilbert s).Walk u v) (hz : z ∈ w.support) :
    dist (u : Plane) (z : Plane) ≤ (w.length : ℝ) := by
  classical
  exact (straight_dist_le_walk_length (w.takeUntil z hz)).trans
    (by exact_mod_cast w.length_takeUntil_le_length hz)

/-- Connected vertices in different components of the graph induced on the closed
disk force a detour to radius strictly larger than R, even for a shortest path. -/
theorem shortest_detour_of_induced_disconnection {s : Set Plane} {u v : vertices s}
    {center : Plane} {R r : ℝ}
    (hu : dist (u : Plane) center ≤ r)
    (huR : dist (u : Plane) center ≤ R) (hvR : dist (v : Plane) center ≤ R)
    (global : (gilbert s).Reachable u v)
    (local_separation : ¬ ((gilbert s).induce
      {w : vertices s | dist (w : Plane) center ≤ R}).Reachable ⟨u, huR⟩ ⟨v, hvR⟩) :
    R - r < ((gilbert s).dist u v : ℝ) := by
  obtain ⟨w, hlen⟩ := global.exists_walk_length_eq_dist
  have hout : ∃ z ∈ w.support, R < dist (z : Plane) center := by
    by_contra! hin
    exact local_separation ⟨w.induce {q : vertices s | dist (q : Plane) center ≤ R} hin⟩
  obtain ⟨z, hz, houter⟩ := hout
  have hbound := dist_to_visited_le_walk_length w hz
  have htri := dist_triangle (z : Plane) (u : Plane) center
  rw [dist_comm (z : Plane) (u : Plane)] at htri
  rw [← hlen]
  linarith

/-- A form on the exact truncated hop variable in the problem after moving the
start point to the origin. The observation window can have arbitrary centre. -/
theorem hops_toNat_gt_of_induced_disconnection {s : Set Plane} {y center : Plane}
    {R r : ℝ} (hy : y ∈ vertices s)
    (hu : dist (0 : Plane) center ≤ r)
    (huR : dist (0 : Plane) center ≤ R) (hyR : dist y center ≤ R)
    (hconn : hops s y ≠ ⊤)
    (hlocal : ¬ ((gilbert s).induce {q : vertices s | dist (q : Plane) center ≤ R}).Reachable
      ⟨⟨0, Set.mem_insert 0 s⟩, huR⟩ ⟨⟨y, hy⟩, hyR⟩) :
    R - r < ((hops s y).toNat : ℝ) := by
  classical
  simp only [hops, dif_pos hy] at hconn ⊢
  exact shortest_detour_of_induced_disconnection hu huR hyR
    (SimpleGraph.reachable_of_edist_ne_top hconn) hlocal

end OMA.S_mo_128912.Geometry
end

/- Module Recentered -/
section
/-! Relate a witness found in the stationary configuration with the problem's
origin-rooted definitions. The configuration before recentering has no artificially
inserted point. -/

namespace OMA.S_mo_128912.Geometry

open Set Metric

/-- The remaining sites after placing a point u of S at the origin. -/
def recenteredSites (S : Set Plane) (u : Plane) : Set Plane :=
  {x | x + u ∈ S ∧ x ≠ 0}

/-- On these actual points, no deterministic origin has been inserted. -/
def unrootedGilbert (S : Set Plane) : SimpleGraph S where
  Adj x y := x ≠ y ∧ dist (x : Plane) (y : Plane) < 1
  symm := ⟨fun x y h => ⟨h.1.symm, (dist_comm (x : Plane) y) ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem translate_dist (a b u : Plane) : dist (a - u) (b - u) = dist a b := by
  simp only [dist_eq_norm]
  congr 1
  abel

theorem translated_dist_zero (a u : Plane) : dist (a - u) 0 = dist a u := by
  simpa only [sub_self] using translate_dist a u u

theorem mem_recentered_vertices {S : Set Plane} {u q : Plane} (hu : u ∈ S) :
    q ∈ vertices (recenteredSites S u) ↔ q + u ∈ S := by
  change q = 0 ∨ q + u ∈ S ∧ q ≠ 0 ↔ _
  by_cases hq : q = 0 <;> simp [hq, hu]

/-- Translate both the disk and all of its witnesses, reaching the official
strict Delaunay predicate for the remaining sites. -/
theorem recentered_DelaunayNeighbor {S : Set Plane} {c u v : Plane}
    (h : ContinuumGeometry.StrictEmptyDisk S c u v) :
    DelaunayNeighbor (recenteredSites S u) (v - u) := by
  rcases h with ⟨hu, hv, huv, hceq, hstrict⟩
  have hne : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  refine ⟨⟨by simpa using hv, hne⟩, hne, c - u, ?_, ?_⟩
  · simpa only [translated_dist_zero, translate_dist] using hceq
  · intro y hy _ hyn
    have hsu : y + u ≠ u := by simpa using hy.2
    have hsv : y + u ≠ v := by
      intro h
      apply hyn
      exact eq_sub_iff_add_eq.mpr h
    have hs := hstrict (y + u) hy.1 hsu hsv
    rw [translated_dist_zero, ← translate_dist c (y + u) u] at *
    simpa using hs

/-- Translation by −u identifies the original Gilbert graph with the rooted
one in the question. -/
def recenterIso {S : Set Plane} (u : S) :
    unrootedGilbert S ≃g gilbert (recenteredSites S (u : Plane)) where
  toFun x := ⟨(x : Plane) - u, (mem_recentered_vertices u.property).2
    (by simp [x.property])⟩
  invFun x := ⟨(x : Plane) + u, (mem_recentered_vertices u.property).1 x.property⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv x := by apply Subtype.ext; simp
  map_rel_iff' := by
    intro a b
    change (_ ≠ _ ∧ dist ((a : Plane) - u) ((b : Plane) - u) < 1) ↔
      (a ≠ b ∧ dist (a : Plane) (b : Plane) < 1)
    rw [translate_dist]
    apply and_congr_left
    intro _
    change ¬ _ = _ ↔ ¬ a = b
    exact not_congr (Equiv.apply_eq_iff_eq _)

theorem edist_le_under_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (a b : V) : H.edist (f a) (f b) ≤ G.edist a b := by
  apply le_iInf
  intro w
  simpa using (w.map f).edist_le

theorem iso_preserves_edist {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (a b : V) : H.edist (f a) (f b) = G.edist a b := by
  apply le_antisymm (edist_le_under_hom f.toHom a b)
  simpa using edist_le_under_hom f.symm.toHom (f a) (f b)

/-- The distance before shifting is exactly the question's extended hop count
after shifting. This includes disconnected point pairs. -/
theorem recentered_hops {S : Set Plane} (u v : S) :
    hops (recenteredSites S (u : Plane)) ((v : Plane) - u) =
      (unrootedGilbert S).edist u v := by
  classical
  have hv : (v : Plane) - u ∈ vertices (recenteredSites S u) := (recenterIso u v).property
  simp only [hops, dif_pos hv]
  have he := iso_preserves_edist (recenterIso u) u v
  have hzero : recenterIso u u = ⟨0, Set.mem_insert 0 _⟩ := by
    apply Subtype.ext
    exact sub_self _
  rwa [hzero] at he

end OMA.S_mo_128912.Geometry
end

/- Module GeometricWindowWitness -/
section
/-! Stable finite-window witnesses and exact recentering of local disconnection. -/

namespace OMA.S_mo_128912.Geometry

open Set Metric

/-- Resampling any exterior sites preserves the very same strict witness disk. -/
theorem stable_empty_disk {S T W : Set Plane} {c u v : Plane}
    (h : ContinuumGeometry.StrictEmptyDisk S c u v)
    (hdisk : closedBall c (dist c u) ⊆ W)
    (agree : ∀ z ∈ W, z ∈ S ↔ z ∈ T) : ContinuumGeometry.StrictEmptyDisk T c u v := by
  rcases h with ⟨hu, hv, huv, heq, he⟩
  have huW : u ∈ W := hdisk (by simp [mem_closedBall, dist_comm u c])
  have hvW : v ∈ W := hdisk (by simp [mem_closedBall, dist_comm v c, heq])
  refine ⟨(agree u huW).1 hu, (agree v hvW).1 hv, huv, heq, ?_⟩
  intro z hz hzu hzv
  by_contra! hnear
  have hzw : z ∈ W := hdisk (by simpa only [mem_closedBall, dist_comm z c] using hnear)
  exact (he z ((agree z hzw).2 hz) hzu hzv).not_ge hnear

/-- A walk connecting unrooted sites u,v only outside the source disk yields a
lower bound on the original problem's hop count after shifting u to zero. -/
theorem recentered_hops_of_window_disconnection {S : Set Plane} (u v : S)
    {o : Plane} {r R : ℝ}
    (hur : dist (u : Plane) o ≤ r) (huR : dist (u : Plane) o ≤ R)
    (hvR : dist (v : Plane) o ≤ R) (hconn : (unrootedGilbert S).Reachable u v)
    (hloc : ¬ ((unrootedGilbert S).induce {q : S | dist (q : Plane) o ≤ R}).Reachable
      ⟨u, huR⟩ ⟨v, hvR⟩) :
    R - r < ((hops (recenteredSites S (u : Plane)) ((v : Plane) - u)).toNat : ℝ) := by
  let S' := recenteredSites S (u : Plane)
  let o' := o - (u : Plane)
  have hu0 : dist (0 : Plane) o' = dist (u : Plane) o := by
    simpa only [sub_self] using translate_dist (u : Plane) o (u : Plane)
  have hv0 : dist ((v : Plane) - u) o' = dist (v : Plane) o := translate_dist _ _ _
  have hy : (v : Plane) - u ∈ vertices S' := (recenterIso u v).property
  have hfinite : hops S' ((v : Plane) - u) ≠ ⊤ := by
    rw [recentered_hops]
    exact SimpleGraph.edist_ne_top_iff_reachable.mpr hconn
  apply hops_toNat_gt_of_induced_disconnection hy (hu0.le.trans hur)
    (hu0.le.trans huR) (hv0.le.trans hvR) hfinite
  intro h
  let D : Set (vertices S') := {q | dist (q : Plane) o' ≤ R}
  let W : Set S := {q | dist (q : Plane) o ≤ R}
  have hm : MapsTo (recenterIso u).symm.toHom D W := by
    intro q hq
    change dist ((q : Plane) + u) o ≤ R
    have he := translate_dist ((q : Plane) + u) o (u : Plane)
    rw [add_sub_cancel_right] at he
    exact he.ge.trans hq
  let f := SimpleGraph.induceHom (recenterIso u).symm.toHom hm
  apply hloc
  have ht := h.map f
  convert ht using 1 <;> apply Subtype.ext <;> apply Subtype.ext <;>
    change _ = _ + (u : Plane) <;> simp

end OMA.S_mo_128912.Geometry
end

/- Module GeometricSurgery -/
section
namespace OMA.S_mo_128912.Geometry

open Set Metric

/-- Prescribe which sites survive in a bounded window, keeping the exterior. -/
def trimWindow (S W : Set Plane) (A B : Finset Plane) : Set Plane :=
  (S \ W) ∪ ((A : Set Plane) ∪ (B : Set Plane))

/-- Delete the unselected points of W. Two different components of a clipped
Gilbert graph then generate a true Delaunay edge of the trimmed configuration.
A connection made outside the observation disk has to make the full detour.
All assumptions involve either original sites, their original graph, or the
locations of the two anchors. -/
theorem window_surgery_gives_detour (S F W : Set Plane) (A B : Finset Plane)
    (hFS : F ⊆ S) (hdis : Disjoint A B) (hAF : ∀ w ∈ A, w ∈ F) (hBF : ∀ w ∈ B, w ∈ F)
    {a b o : Plane} {L R : ℝ} (ha : a ∈ A) (hb : b ∈ B)
    (haL : dist a o ≤ L) (hbL : dist b o ≤ L) (hR : 2*L ≤ R)
    (hW : closedBall o (3*L) ⊆ W)
    (hext : ∀ z ∈ S, z ∉ W → dist z o ≤ R → z ∈ F)
    (hAconn : ∀ u (hu : u ∈ A), (unrootedGilbert F).Reachable ⟨a, hAF a ha⟩ ⟨u, hAF u hu⟩)
    (hBconn : ∀ v (hv : v ∈ B), (unrootedGilbert F).Reachable ⟨v, hBF v hv⟩ ⟨b, hBF b hb⟩)
    (hsep : ¬ (unrootedGilbert F).Reachable ⟨a, hAF a ha⟩ ⟨b, hBF b hb⟩) :
    let T := trimWindow S W A B
    T ⊆ S ∧ ∃ u ∈ A, ∃ v ∈ B, ∃ (huT : u ∈ T) (hvT : v ∈ T) (c : Plane),
      ContinuumGeometry.StrictEmptyDisk T c u v ∧ dist u o ≤ 2*L ∧ dist v o ≤ 2*L ∧
      dist u v ≤ 2*L ∧ dist c u ≤ L ∧ closedBall c (dist c u) ⊆ closedBall o (3*L) ∧
      DelaunayNeighbor (recenteredSites T u) (v-u) ∧
      ((unrootedGilbert T).Reachable ⟨u, huT⟩ ⟨v, hvT⟩ →
        R - 2*L < ((hops (recenteredSites T u) (v-u)).toNat : ℝ)) := by
  classical
  let T := trimWindow S W A B
  have hAT (u : Plane) (hu : u ∈ A) : u ∈ T := Or.inr (Or.inl hu)
  have hBT (v : Plane) (hv : v ∈ B) : v ∈ T := Or.inr (Or.inr hv)
  have hcover (z : Plane) (hz : z ∈ T) (hin : z ∈ closedBall o (3*L)) : z ∈ A ∪ B := by
    rcases hz with he | hcol
    · exact (he.2 (hW hin)).elim
    · exact Finset.mem_union.mpr hcol
  obtain ⟨u, hu, v, hv, c, hD, hur, hvr, hlen, hrad, hw⟩ :=
    ContinuumGeometry.exists_bichromatic_edge_in_window T A B hdis hAT hBT ha hb haL hbL hcover
  constructor
  · rintro z (hz | (hz | hz))
    · exact hz.1
    · exact hFS (hAF _ hz)
    · exact hFS (hBF _ hz)
  refine ⟨u, hu, v, hv, hAT u hu, hBT v hv, c, hD, hur, hvr, hlen, hrad, hw,
    recentered_DelaunayNeighbor hD, ?_⟩
  intro hconn
  apply recentered_hops_of_window_disconnection (⟨u, hAT u hu⟩ : T) ⟨v, hBT v hv⟩
    hur (hur.trans hR) (hvr.trans hR) hconn
  let U := {w : T | dist (w : Plane) o ≤ R}
  have hm (z : U) : (z.val : Plane) ∈ F := by
    rcases z.val.property with he | (hA | hB)
    · exact hext _ he.1 he.2 z.property
    · exact hAF _ hA
    · exact hBF _ hB
  let f : (unrootedGilbert T).induce U →g unrootedGilbert F :=
    { toFun := fun z => ⟨z.val, hm z⟩
      map_rel' := by
        intro x y h
        refine ⟨?_, h.2⟩
        intro e
        apply h.1
        exact Subtype.ext (congrArg (fun q : F => (q : Plane)) e) }
  intro hlocal
  exact hsep ((hAconn u hu).trans ((hlocal.map f).trans (hBconn v hv)))

end OMA.S_mo_128912.Geometry
end

/- Module OccupiedChains -/
section
/-! Conversions between continuous occupied arms and discrete Gilbert paths.
Open disks give the exact strict connection rule. Closed disks in a finite window
also give that rule as soon as no pair of centres lies at distance exactly one. -/

namespace OMA.S_mo_128912.Geometry

open Set Metric

/-- Union of open grains in the fixed-radius Boolean model. -/
def openOccupied (S : Set Plane) : Set Plane := ⋃ w : S, ball (w : Plane) (1/2)

/-- Union of closed grains in the common closed-disk convention. -/
def closedOccupied (S : Set Plane) : Set Plane := ⋃ w : S, closedBall (w : Plane) (1/2)

private def regions {S : Set Plane} (D : S → Set Plane) (P : S → Prop) : Set Plane :=
  ⋃ w : {q : S // P q}, D w.val

private theorem mem_regions {S : Set Plane} {D : S → Set Plane} {P : S → Prop} {p : Plane} :
    p ∈ regions D P ↔ ∃ w : S, P w ∧ p ∈ D w := by
  simp [regions]

/-- A preconnected arm meeting two grains cannot split across graph components.
The argument applies with the open and finite closed separation criteria. -/
private theorem reachable_of_grain_cover {S K : Set Plane} (D : S → Set Plane)
    {u v : S} (hcover : K ⊆ ⋃ w : S, D w)
    (hsep : ∀ P : S → Prop,
      K ⊆ regions D P ∪ regions D (fun w => ¬ P w) →
      (K ∩ regions D P).Nonempty → (K ∩ regions D (fun w => ¬ P w)).Nonempty →
      (K ∩ (regions D P ∩ regions D (fun w => ¬ P w))).Nonempty)
    (hoverlap : ∀ r b : S, (D r ∩ D b).Nonempty → (unrootedGilbert S).Reachable r b)
    (hKu : (K ∩ D u).Nonempty) (hKv : (K ∩ D v).Nonempty) :
    (unrootedGilbert S).Reachable u v := by
  classical
  by_contra hbad
  let P (q : S) := (unrootedGilbert S).Reachable u q
  have hcov : K ⊆ regions D P ∪ regions D (fun w => ¬ P w) := by
    intro p hp
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp (hcover hp)
    by_cases h : P w
    · exact Or.inl (mem_regions.mpr ⟨w, h, hw⟩)
    · exact Or.inr (mem_regions.mpr ⟨w, h, hw⟩)
  obtain ⟨x, hx, hxu⟩ := hKu
  obtain ⟨y, hy, hyv⟩ := hKv
  obtain ⟨p, _, hpr, hpb⟩ := hsep P hcov
    ⟨x, hx, mem_regions.mpr ⟨u, .rfl, hxu⟩⟩
    ⟨y, hy, mem_regions.mpr ⟨v, hbad, hyv⟩⟩
  obtain ⟨r, hr, hgr⟩ := mem_regions.mp hpr
  obtain ⟨b, hb, hgb⟩ := mem_regions.mp hpb
  exact hb (hr.trans (hoverlap r b ⟨p, hgr, hgb⟩))

theorem reachable_of_dist_lt_one {S : Set Plane} {u v : S}
    (hd : dist (u : Plane) (v : Plane) < 1) : (unrootedGilbert S).Reachable u v := by
  by_cases he : u = v
  · subst v
    exact .rfl
  · exact (show (unrootedGilbert S).Adj u v from ⟨he, hd⟩).reachable

/-- Any connected subset of the open occupied region meeting two disks
produces a finite Gilbert chain between the two disk centres. -/
theorem reachable_of_open_occupied_arm {S K : Set Plane} {u v : S}
    (hK : IsPreconnected K) (hcover : K ⊆ openOccupied S)
    (hu : (K ∩ ball (u : Plane) (1/2)).Nonempty)
    (hv : (K ∩ ball (v : Plane) (1/2)).Nonempty) :
    (unrootedGilbert S).Reachable u v := by
  apply reachable_of_grain_cover (fun w : S => ball (w : Plane) (1/2)) hcover _ _ hu hv
  · intro P
    apply hK
    · exact isOpen_iUnion (fun _ => isOpen_ball)
    · exact isOpen_iUnion (fun _ => isOpen_ball)
  · intro r b
    rintro ⟨z, hr, hb⟩
    apply reachable_of_dist_lt_one
    change dist z (r : Plane) < 1/2 at hr
    change dist z (b : Plane) < 1/2 at hb
    have ht := dist_triangle (r : Plane) z (b : Plane)
    rw [dist_comm (r : Plane) z] at ht
    linarith

/-- The closed-grain version for finite configurations with no tangent pair of disks. -/
theorem reachable_of_closed_occupied_arm {S K : Set Plane} {u v : S}
    (hfinite : S.Finite) (hnotangent : ∀ a b : S, dist (a : Plane) (b : Plane) ≠ 1)
    (hK : IsPreconnected K) (hcover : K ⊆ closedOccupied S)
    (hu : (K ∩ closedBall (u : Plane) (1/2)).Nonempty)
    (hv : (K ∩ closedBall (v : Plane) (1/2)).Nonempty) :
    (unrootedGilbert S).Reachable u v := by
  classical
  let := hfinite.fintype
  apply reachable_of_grain_cover (fun w : S => closedBall (w : Plane) (1/2)) hcover _ _ hu hv
  · intro P
    apply (isPreconnected_closed_iff.mp hK)
    · exact isClosed_iUnion_of_finite (fun _ => isClosed_closedBall)
    · exact isClosed_iUnion_of_finite (fun _ => isClosed_closedBall)
  · intro r b
    rintro ⟨z, hr, hb⟩
    apply reachable_of_dist_lt_one
    apply lt_of_le_of_ne _ (hnotangent r b)
    change dist z (r : Plane) ≤ 1/2 at hr
    change dist z (b : Plane) ≤ 1/2 at hb
    have ht := dist_triangle (r : Plane) z (b : Plane)
    rw [dist_comm (r : Plane) z] at ht
    linarith

/-- Conversely, every Gilbert connection gives a continuous path inside the
open occupied region, with the very same two centres as endpoints. -/
theorem joinedIn_openOccupied_of_reachable {S : Set Plane} {u v : S}
    (h : (unrootedGilbert S).Reachable u v) :
    JoinedIn (openOccupied S) (u : Plane) (v : Plane) := by
  have hrad : (0 : ℝ) < 1/2 := by norm_num
  have hsub (q : S) : ball (q : Plane) (1/2) ⊆ openOccupied S :=
    subset_iUnion (fun w : S => ball (w : Plane) (1/2)) q
  obtain ⟨w⟩ := h
  induction w with
  | @nil a =>
    exact JoinedIn.refl (hsub a (mem_ball_self hrad))
  | @cons a b c hab walk ih =>
    have ha : dist (midpoint ℝ (a : Plane) (b : Plane)) (a : Plane) < 1/2 := by
      rw [dist_midpoint_left, Real.norm_two]
      linarith [hab.2]
    have hb : dist (midpoint ℝ (a : Plane) (b : Plane)) (b : Plane) < 1/2 := by
      rw [dist_midpoint_right, Real.norm_two]
      linarith [hab.2]
    have h1 := JoinedIn.of_segment_subset <|
      (convex_ball (a : Plane) (1/2)).segment_subset (mem_ball_self hrad) ha
    have h2 := JoinedIn.of_segment_subset <|
      (convex_ball (b : Plane) (1/2)).segment_subset hb (mem_ball_self hrad)
    exact ((h1.mono (hsub a)).trans (h2.mono (hsub b))).trans ih

theorem reachable_iff_occupied_path {S : Set Plane} {u v : S} :
    (unrootedGilbert S).Reachable u v ↔
      JoinedIn (openOccupied S) (u : Plane) (v : Plane) := by
  refine ⟨joinedIn_openOccupied_of_reachable, ?_⟩
  intro h
  have hr : (0 : ℝ) < 1/2 := by norm_num
  apply reachable_of_open_occupied_arm (K := range h.somePath)
    (isPreconnected_range h.somePath.continuous)
  · rintro _ ⟨t, rfl⟩
    exact h.somePath_mem t
  · exact ⟨u, ⟨0, h.somePath.source⟩, mem_ball_self hr⟩
  · exact ⟨v, ⟨1, h.somePath.target⟩, mem_ball_self hr⟩

/-- A connected arm crossing from the interior of a region to the exterior of
its closure must meet its boundary. -/
theorem connected_arm_meets_frontier {K U : Set Plane} (hK : IsPreconnected K)
    (hin : (K ∩ interior U).Nonempty) (hout : (K ∩ interior Uᶜ).Nonempty) :
    (K ∩ frontier U).Nonempty := by
  classical
  by_contra hmiss
  have hcov : K ⊆ interior U ∪ interior Uᶜ := by
    intro x hx
    by_cases h : x ∈ interior U
    · exact Or.inl h
    · right
      rw [interior_compl]
      intro hcl
      exact hmiss ⟨x, hx, hcl, h⟩
  obtain ⟨x, _, hi, ho⟩ := hK _ _ isOpen_interior isOpen_interior hcov hin hout
  exact (interior_subset ho) (interior_subset hi)

private theorem circuit_glues_connected_arms {A B C U : Set Plane}
    (hA : IsPreconnected A) (hB : IsPreconnected B) (hC : IsPreconnected C)
    (hboundary : frontier U ⊆ C)
    (hAi : (A ∩ interior U).Nonempty) (hAo : (A ∩ interior Uᶜ).Nonempty)
    (hBi : (B ∩ interior U).Nonempty) (hBo : (B ∩ interior Uᶜ).Nonempty) :
    IsPreconnected (A ∪ C ∪ B) := by
  obtain ⟨x, hxA, hxF⟩ := connected_arm_meets_frontier hA hAi hAo
  obtain ⟨y, hyB, hyF⟩ := connected_arm_meets_frontier hB hBi hBo
  exact (hA.union x hxA (hboundary hxF) hC).union y (Or.inr (hboundary hyF)) hyB hB

/-- A connected occupied circuit containing the boundary of a region joins
two crossing occupied arms in the actual Gilbert graph. The geometric
hypotheses describe the separating curve without assuming path connectivity
of the centres being joined. -/
theorem circuit_connects_occupied_arms {S A B C U : Set Plane} {u v : S}
    (hA : IsPreconnected A) (hB : IsPreconnected B) (hC : IsPreconnected C)
    (hboundary : frontier U ⊆ C)
    (hAi : (A ∩ interior U).Nonempty) (hAo : (A ∩ interior Uᶜ).Nonempty)
    (hBi : (B ∩ interior U).Nonempty) (hBo : (B ∩ interior Uᶜ).Nonempty)
    (hocc : A ∪ C ∪ B ⊆ openOccupied S)
    (hu : (A ∩ ball (u : Plane) (1/2)).Nonempty)
    (hv : (B ∩ ball (v : Plane) (1/2)).Nonempty) :
    (unrootedGilbert S).Reachable u v := by
  apply reachable_of_open_occupied_arm
    (circuit_glues_connected_arms hA hB hC hboundary hAi hAo hBi hBo) hocc
  · obtain ⟨p, ha, hball⟩ := hu
    exact ⟨p, Or.inl (Or.inl ha), hball⟩
  · obtain ⟨p, hb, hball⟩ := hv
    exact ⟨p, Or.inr hb, hball⟩

/-- An occupied circuit remains a valid connector when all open grains have
radius ρ and their overlaps induce only edges already present in the Gilbert graph. -/
theorem circuit_connects_stable_arms {S A B C U : Set Plane} {u v : S} {ρ : ℝ}
    (hgap : ∀ a b : S, dist (a : Plane) (b : Plane) < 2*ρ → dist (a : Plane) (b : Plane) < 1)
    (hA : IsPreconnected A) (hB : IsPreconnected B) (hC : IsPreconnected C)
    (hboundary : frontier U ⊆ C)
    (hAi : (A ∩ interior U).Nonempty) (hAo : (A ∩ interior Uᶜ).Nonempty)
    (hBi : (B ∩ interior U).Nonempty) (hBo : (B ∩ interior Uᶜ).Nonempty)
    (hocc : A ∪ C ∪ B ⊆ ⋃ w : S, ball (w : Plane) ρ)
    (hu : (A ∩ ball (u : Plane) ρ).Nonempty)
    (hv : (B ∩ ball (v : Plane) ρ).Nonempty) : (unrootedGilbert S).Reachable u v := by
  apply reachable_of_grain_cover (K := A ∪ C ∪ B) (fun w : S => ball (w : Plane) ρ) hocc
  · intro P
    apply circuit_glues_connected_arms hA hB hC hboundary hAi hAo hBi hBo
    · exact isOpen_iUnion (fun _ => isOpen_ball)
    · exact isOpen_iUnion (fun _ => isOpen_ball)
  · rintro a b ⟨z,ha,hb⟩
    apply reachable_of_dist_lt_one (hgap a b ?_)
    change dist z (a:Plane) < ρ at ha
    change dist z (b:Plane) < ρ at hb
    linarith [dist_triangle_left (a:Plane) (b:Plane) z,dist_comm z (a:Plane),dist_comm z (b:Plane)]
  · obtain ⟨w,ha,hw⟩ := hu
    exact ⟨w,Or.inl (Or.inl ha),hw⟩
  · obtain ⟨w,hb,hw⟩ := hv
    exact ⟨w,Or.inr hb,hw⟩

end OMA.S_mo_128912.Geometry
end

/- Module TwoArmCandidate -/
section
/-! The finite supports of two separated arm walks already suffice for the
local deletion. This avoids selection of entire finite graph components. -/

namespace OMA.S_mo_128912.Geometry

open Set Metric SimpleGraph

def gilbertInclusion {S T : Set Plane} (h : S ⊆ T) : unrootedGilbert S →g unrootedGilbert T where
  toFun x := ⟨x, h x.property⟩
  map_rel' := by
    intro x y he
    exact ⟨fun heq => he.1 (Subtype.ext (congrArg (fun w : T => (w : Plane)) heq)),he.2⟩

noncomputable def walkSites {S : Set Plane} {u v : S} (p : (unrootedGilbert S).Walk u v) :
    Finset Plane := by
  classical
  exact (p.support.map Subtype.val).toFinset

theorem mem_walkSites {S : Set Plane} {u v : S} (p : (unrootedGilbert S).Walk u v) (x : Plane) :
    x ∈ walkSites p ↔ ∃ w : S, w ∈ p.support ∧ (w : Plane) = x := by
  classical
  simp [walkSites]

theorem walkSites_subset {S : Set Plane} {u v : S} (p : (unrootedGilbert S).Walk u v) :
    (walkSites p : Set Plane) ⊆ S := by
  intro x hx
  obtain ⟨w, _, rfl⟩ := (mem_walkSites p x).mp hx
  exact w.property

/-- Every pair of retained vertices on one arm is connected even after
discarding all other sites in the configuration. -/
theorem reachable_on_retained_walk {S T : Set Plane} {u v : S} (p : (unrootedGilbert S).Walk u v)
    (hkeep : (walkSites p : Set Plane) ⊆ T) {x y : Plane}
    (hx : x ∈ walkSites p) (hy : y ∈ walkSites p) :
    (unrootedGilbert T).Reachable ⟨x, hkeep hx⟩ ⟨y, hkeep hy⟩ := by
  obtain ⟨a, ha, rfl⟩ := (mem_walkSites p x).mp hx
  obtain ⟨b, hb, rfl⟩ := (mem_walkSites p y).mp hy
  let U : Set S := {w | w ∈ p.support}
  let f : (unrootedGilbert S).induce U →g unrootedGilbert T :=
    { toFun := fun z => ⟨z.val,hkeep ((mem_walkSites p _).2 ⟨z.val,z.property,rfl⟩)⟩
      map_rel' := by
        intro z w h
        refine ⟨?_,h.2⟩
        intro e
        exact h.1 (Subtype.ext (congrArg (fun v : T => (v : Plane)) e)) }
  exact (p.connected_induce_support.preconnected ⟨a,ha⟩ ⟨b,hb⟩).map f

/-- No Gilbert walk using only the indicated disk can join the given sites.
This predicate is unchanged when the configurations agree on the disk. -/
def separatedInside (T : Set Plane) (o : Plane) (R : ℝ) (u v : Plane) : Prop :=
  ¬ ∃ (hu : u ∈ T ∩ closedBall o R) (hv : v ∈ T ∩ closedBall o R),
    (unrootedGilbert (T ∩ closedBall o R)).Reachable ⟨u,hu⟩ ⟨v,hv⟩

theorem separatedInside_congr {S T : Set Plane} {o u v : Plane} {R : ℝ}
    (agree : S ∩ closedBall o R = T ∩ closedBall o R) :
    separatedInside S o R u v ↔ separatedInside T o R u v := by
  unfold separatedInside
  rw [agree]

theorem hops_of_separatedInside {T : Set Plane} {o : Plane} {L R : ℝ}
    (u v : T) (hul : dist (u : Plane) o ≤ L) (hur : dist (u : Plane) o ≤ R)
    (hvr : dist (v : Plane) o ≤ R) (hsep : separatedInside T o R u v)
    (hconn : (unrootedGilbert T).Reachable u v) :
    R-L < ((hops (recenteredSites T u) ((v : Plane)-u)).toNat : ℝ) := by
  apply recentered_hops_of_window_disconnection u v hul hur hvr hconn
  intro hi
  let D := T ∩ closedBall o R
  let f : (unrootedGilbert T).induce {x : T | dist (x : Plane) o ≤ R} →g unrootedGilbert D :=
    { toFun := fun z => ⟨z.val, z.val.property,z.property⟩
      map_rel' := by
        intro a b h
        exact ⟨fun e => h.1 (Subtype.ext (congrArg (fun v : D => (v : Plane)) e)),h.2⟩ }
  exact hsep ⟨⟨u.property,hur⟩,⟨v.property,hvr⟩,hi.map f⟩

/-- Candidate before forming the remote circuit. The two selected points carry
a stable strict disk, separate arms to distances greater than H, and an actual
local-disconnection certificate. -/
def twoArmCandidate (T : Set Plane) (o : Plane) (L R H : ℝ) : Prop :=
  ∃ (u v : T) (c : Plane),
    ContinuumGeometry.StrictEmptyDisk T c u v ∧ dist (u : Plane) o ≤ 2*L ∧
    dist (v : Plane) o ≤ 2*L ∧ dist (u : Plane) (v : Plane) ≤ 2*L ∧
    closedBall c (dist c u) ⊆ closedBall o (3*L) ∧ separatedInside T o R u v ∧
    ∃ x y : T, H < dist (x : Plane) o ∧ H < dist (y : Plane) o ∧
      (unrootedGilbert T).Reachable u x ∧ (unrootedGilbert T).Reachable v y

theorem two_walks_force_candidate {S F W : Set Plane} {o : Plane} {L R H : ℝ}
    (hFS : F ⊆ S) (hW : closedBall o (3*L) ⊆ W)
    (hext : ∀ z ∈ S, z ∉ W → dist z o ≤ R → z ∈ F)
    {a b x y : F} (p : (unrootedGilbert F).Walk a x) (q : (unrootedGilbert F).Walk b y)
    (ha : dist (a : Plane) o ≤ L) (hb : dist (b : Plane) o ≤ L)
    (hx : H < dist (x : Plane) o) (hy : H < dist (y : Plane) o)
    (hsep : ¬ (unrootedGilbert F).Reachable a b) :
    ∃ K : Finset Plane, (K : Set Plane) ⊆ S ∧ twoArmCandidate ((S \ W) ∪ (K : Set Plane)) o L R H := by
  classical
  let A := walkSites p
  let B := walkSites q
  have haA : (a : Plane) ∈ A := (mem_walkSites p _).2 ⟨a,p.start_mem_support,rfl⟩
  have hbB : (b : Plane) ∈ B := (mem_walkSites q _).2 ⟨b,q.start_mem_support,rfl⟩
  have hxA : (x : Plane) ∈ A := (mem_walkSites p _).2 ⟨x,p.end_mem_support,rfl⟩
  have hyB : (y : Plane) ∈ B := (mem_walkSites q _).2 ⟨y,q.end_mem_support,rfl⟩
  have hAF : (A : Set Plane) ⊆ F := walkSites_subset p
  have hBF : (B : Set Plane) ⊆ F := walkSites_subset q
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro w hw₁ hw₂
    exact hsep ((reachable_on_retained_walk p hAF haA hw₁).trans
      (reachable_on_retained_walk q hBF hw₂ hbB))
  let T := (S \ W) ∪ ((A ∪ B : Finset Plane) : Set Plane)
  have hAT : (A : Set Plane) ⊆ T := fun u hu => Or.inr (Finset.mem_union_left _ hu)
  have hBT : (B : Set Plane) ⊆ T := fun v hv => Or.inr (Finset.mem_union_right _ hv)
  have hcover (z : Plane) (hz : z ∈ T) (hin : z ∈ closedBall o (3*L)) : z ∈ A ∪ B :=
    hz.elim (fun h => (h.2 (hW hin)).elim) id
  obtain ⟨u,hu,v,hv,c,hD,hur,hvr,hlen,_,hwindow⟩ :=
    ContinuumGeometry.exists_bichromatic_edge_in_window T A B hd
      (fun _ hu => hAT hu) (fun _ hv => hBT hv) haA hbB ha hb hcover
  refine ⟨A ∪ B, ?_, ⟨u,hAT hu⟩, ⟨v,hBT hv⟩, c, hD, hur, hvr, hlen, hwindow, ?_,
    ⟨x,hAT hxA⟩,⟨y,hBT hyB⟩,hx,hy,
    reachable_on_retained_walk p hAT hu hxA,reachable_on_retained_walk q hBT hv hyB⟩
  · intro z hz
    exact hFS ((Finset.mem_union.mp hz).elim (fun h => hAF h) (fun h => hBF h))
  · rintro ⟨huR,hvR,hlocal⟩
    have hTF : T ∩ closedBall o R ⊆ F := by
      rintro z ⟨hzin,hzR⟩
      rcases hzin with hz | hw
      · exact hext z hz.1 hz.2 hzR
      · exact (Finset.mem_union.mp hw).elim (fun h => hAF h) (fun h => hBF h)
    exact hsep ((reachable_on_retained_walk p hAF haA hu).trans
      ((hlocal.map (gilbertInclusion hTF)).trans (reachable_on_retained_walk q hBF hv hbB)))


/-- Adding sites outside the observation disk preserves every named arm,
the strict disk, and the disconnection witnessed inside the observation disk. -/
theorem candidate_mono_outside {S T : Set Plane} {o : Plane} {L R H : ℝ}
    (hst : S ⊆ T) (agree : S ∩ closedBall o R = T ∩ closedBall o R) (hR : 3*L ≤ R)
    (h : twoArmCandidate S o L R H) : twoArmCandidate T o L R H := by
  obtain ⟨u,v,c,hD,hu,hv,hlen,hw,hsep,x,y,hx,hy,hux,hvy⟩ := h
  let f := gilbertInclusion hst
  refine ⟨f u,f v,c,?_,hu,hv,hlen,hw,(separatedInside_congr agree).mp hsep,
    f x,f y,hx,hy,hux.map f,hvy.map f⟩
  apply stable_empty_disk hD (hw.trans (closedBall_subset_closedBall hR))
  intro z hz
  have he := Set.ext_iff.mp agree z
  simpa only [mem_inter_iff, hz, and_true] using he

/-- An occupied connected circuit separating a neighborhood of the anchors
from all remote tips connects the two candidates. This produces the actual
Delaunay and finite-hop witnesses after recentering. -/
theorem circuit_finishes_candidate {T C U : Set Plane} {o : Plane} {L R H : ℝ}
    (h : twoArmCandidate T o L R H) (hR : 2*L ≤ R)
    (hC : IsPreconnected C) (hfront : frontier U ⊆ C) (hocc : C ⊆ openOccupied T)
    (hinner : closedBall o (2*L) ⊆ interior U)
    (houter : ∀ w : Plane, H < dist w o → w ∈ interior Uᶜ) :
    ∃ (u v : T), dist (u : Plane) o ≤ 2*L ∧ dist (u : Plane) (v : Plane) ≤ 2*L ∧
      DelaunayNeighbor (recenteredSites T u) ((v : Plane)-u) ∧
      hops (recenteredSites T u) ((v : Plane)-u) ≠ ⊤ ∧
      R-2*L < ((hops (recenteredSites T u) ((v : Plane)-u)).toNat : ℝ) := by
  obtain ⟨u,v,c,hD,hu,hv,hlen,_,hsep,x,y,hx,hy,hux,hvy⟩ := h
  obtain ⟨γ,hγ⟩ := joinedIn_openOccupied_of_reachable hux
  obtain ⟨δ,hδ⟩ := joinedIn_openOccupied_of_reachable hvy
  have hγs : Set.range γ ⊆ openOccupied T := by rintro _ ⟨t,rfl⟩; exact hγ t
  have hδs : Set.range δ ⊆ openOccupied T := by rintro _ ⟨t,rfl⟩; exact hδ t
  have hconn : (unrootedGilbert T).Reachable u v :=
    circuit_connects_occupied_arms (isPreconnected_range γ.continuous)
      (isPreconnected_range δ.continuous) hC hfront
      ⟨u,γ.source_mem_range,hinner hu⟩ ⟨x,γ.target_mem_range,houter x hx⟩
      ⟨v,δ.source_mem_range,hinner hv⟩ ⟨y,δ.target_mem_range,houter y hy⟩
      (union_subset (union_subset hγs hocc) hδs)
      ⟨u,γ.source_mem_range,mem_ball_self (by norm_num)⟩
      ⟨v,δ.source_mem_range,mem_ball_self (by norm_num)⟩
  refine ⟨u,v,hu,hlen,recentered_DelaunayNeighbor hD,?_,
    hops_of_separatedInside u v hu (hu.trans hR) (hv.trans hR) hsep hconn⟩
  rw [recentered_hops]
  exact edist_ne_top_iff_reachable.mpr hconn

end OMA.S_mo_128912.Geometry
end

/- Module HopMeasurability -/
section
namespace OMA.S_mo_128912

open MeasureTheory
open scoped ENNReal NNReal unitInterval

/-- A countable enumeration of the inserted origin and all retained labels.
Inactive labels represent the origin, so every label always denotes a vertex. -/
abbrev VertexLabel := Option (Cell × ℕ)

noncomputable def labelPoint : VertexLabel → Sample → Plane
  | none, _ => 0
  | some (z, j), ω => if j < (ω z).1 then position z ((ω z).2 j) else 0

lemma measurable_position (z : Cell) : Measurable (position z) := by
  apply (WithLp.measurable_toLp 2 _).comp
  apply measurable_pi_lambda
  intro i
  fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop

lemma measurable_labelPoint (i : VertexLabel) : Measurable (labelPoint i) := by
  rcases i with _ | ⟨z,j⟩
  · exact measurable_const
  · change Measurable (fun ω : Sample => if j < (ω z).1 then position z ((ω z).2 j) else 0)
    apply Measurable.ite
    · exact measurableSet_lt measurable_const ((measurable_pi_apply z).fst)
    · exact (measurable_position z).comp ((measurable_pi_apply j).comp (measurable_pi_apply z).snd)
    · exact measurable_const

lemma labelPoint_mem (i : VertexLabel) (ω : Sample) : labelPoint i ω ∈ vertices (sites ω) := by
  rcases i with _ | ⟨z,j⟩
  · exact Set.mem_insert _ _
  · by_cases h : j < (ω z).1
    · exact Set.mem_insert_of_mem _ ⟨z, j, h, by simp [labelPoint, h]⟩
    · simp [labelPoint, h, vertices]

lemma exists_labelPoint_iff (ω : Sample) (x : Plane) :
    (∃ i, labelPoint i ω = x) ↔ x ∈ vertices (sites ω) := by
  constructor
  · rintro ⟨i, rfl⟩
    exact labelPoint_mem i ω
  · rintro (rfl | ⟨z,j,h,rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some (z,j), by simp [labelPoint, h]⟩

/-- A bounded walk in an arbitrary graph can start with a genuine edge or an idle step. -/
private lemma edist_le_succ_iff_step {V : Type*} (G : SimpleGraph V) (u v : V) (n : ℕ) :
    G.edist u v ≤ ((n + 1 : ℕ) : ℕ∞) ↔
      ∃ z, (G.Adj u z ∨ u = z) ∧ G.edist z v ≤ (n : ℕ∞) := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h)
    have hl : p.length ≤ n + 1 := by
      exact_mod_cast (show (p.length : ℕ∞) ≤ ↑(n + 1) from hp.trans_le h)
    cases p with
    | nil => exact ⟨_, Or.inr rfl, by simp⟩
    | @cons u z v huz p =>
      refine ⟨z, Or.inl huz, p.edist_le.trans ?_⟩
      exact_mod_cast (show p.length ≤ n by simpa using hl)
  · rintro ⟨z, h, hz⟩
    calc
      G.edist u v ≤ G.edist u z + G.edist z v := G.edist_triangle
      _ ≤ 1 + (n : ℕ∞) := add_le_add (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr h) hz
      _ = ↑(n + 1) := by simp [add_comm]

/-- Measurable finite-chain recursion. Equality can pad a chain to any larger length. -/
def labelReach (ω : Sample) : ℕ → VertexLabel → Prop
  | 0, i => labelPoint i ω = 0
  | n + 1, i => ∃ j, dist (labelPoint i ω) (labelPoint j ω) < 1 ∧ labelReach ω n j

lemma measurableSet_labelReach (n : ℕ) (i : VertexLabel) :
    MeasurableSet {ω | labelReach ω n i} := by
  induction n generalizing i with
  | zero => exact measurableSet_eq_fun (measurable_labelPoint i) measurable_const
  | succ n ih =>
    change MeasurableSet {ω | ∃ j, dist (labelPoint i ω) (labelPoint j ω) < 1 ∧ labelReach ω n j}
    rw [Set.ofPred_exists]
    exact .iUnion fun j => (measurableSet_lt ((measurable_labelPoint i).dist (measurable_labelPoint j))
      measurable_const).inter (ih j)

noncomputable def labelVertex (ω : Sample) (i : VertexLabel) : vertices (sites ω) :=
  ⟨labelPoint i ω, labelPoint_mem i ω⟩

lemma labelReach_iff_edist (ω : Sample) (n : ℕ) (i : VertexLabel) :
    labelReach ω n i ↔ (gilbert (sites ω)).edist (labelVertex ω i) (labelVertex ω none) ≤ ↑n := by
  induction n generalizing i with
  | zero => simp [labelReach, labelVertex, labelPoint, Subtype.ext_iff]
  | succ n ih =>
    rw [edist_le_succ_iff_step]
    constructor
    · rintro ⟨j, hd, hj⟩
      refine ⟨labelVertex ω j, ?_, (ih j).mp hj⟩
      by_cases he : labelVertex ω i = labelVertex ω j
      · exact Or.inr he
      · exact Or.inl ⟨he, hd⟩
    · rintro ⟨z, hz, hd⟩
      obtain ⟨j, hj⟩ := (exists_labelPoint_iff ω z.val).mpr z.property
      have he : labelVertex ω j = z := Subtype.ext hj
      refine ⟨j, ?_, (ih j).mpr (he ▸ hd)⟩
      rcases hz with h | h
      · simpa only [hj] using (show dist (labelPoint i ω) z.val < 1 from h.2)
      · have huv : labelPoint i ω = labelPoint j ω := congrArg Subtype.val (h.trans he.symm)
        simp [huv]

/-- Every finite bound on the original extended graph distance is a countable-chain event. -/
lemma hops_le_iff_labelReach (ω : Sample) (y : Plane) (n : ℕ) :
    hops (sites ω) y ≤ ↑n ↔ ∃ i, labelPoint i ω = y ∧ labelReach ω n i := by
  classical
  by_cases hy : y ∈ vertices (sites ω)
  · obtain ⟨i, rfl⟩ := (exists_labelPoint_iff ω y).mpr hy
    rw [hops, dif_pos hy, SimpleGraph.edist_comm]
    change (gilbert (sites ω)).edist (labelVertex ω i) (labelVertex ω none) ≤ ↑n ↔ _
    constructor
    · exact fun h => ⟨i, rfl, (labelReach_iff_edist ω n i).mpr h⟩
    · rintro ⟨j, hj, hh⟩
      have he : labelVertex ω j = labelVertex ω i := Subtype.ext hj
      simpa only [← he] using (labelReach_iff_edist ω n j).mp hh
  · rw [hops, dif_neg hy]
    constructor
    · simp
    · rintro ⟨i, hi, _⟩
      exact (hy ((exists_labelPoint_iff ω y).mp ⟨i, hi⟩)).elim

lemma measurableSet_hops_le (y : Sample → Plane) (hy : Measurable y) (n : ℕ) :
    MeasurableSet {ω | hops (sites ω) (y ω) ≤ ↑n} := by
  simp only [hops_le_iff_labelReach, Set.ofPred_exists]
  exact .iUnion fun i => (measurableSet_eq_fun (measurable_labelPoint i) hy).inter
    (measurableSet_labelReach n i)

private lemma enat_eq_succ_iff (d : ℕ∞) (n : ℕ) :
    d = ↑(n + 1) ↔ d ≤ ↑(n + 1) ∧ ¬ d ≤ ↑n := by
  have hs : d < ↑(n + 1) ↔ d ≤ ↑n := by
    simpa only [Nat.cast_add, Nat.cast_one] using (ENat.lt_natCast_add_one_iff (m := d) (n := n))
  rw [le_antisymm_iff, ← hs, not_lt]

/-- The original graph distance to any measurable random point is measurable, including infinity. -/
theorem measurable_hops (y : Sample → Plane) (hy : Measurable y) :
    Measurable (fun ω => hops (sites ω) (y ω)) := by
  apply ENat.measurable_iff.mpr
  intro n
  change MeasurableSet {ω | hops (sites ω) (y ω) = ↑n}
  cases n with
  | zero => simpa using measurableSet_hops_le y hy 0
  | succ n =>
    simp only [enat_eq_succ_iff]
    exact (measurableSet_hops_le y hy (n+1)).diff (measurableSet_hops_le y hy n)

theorem measurableSet_hops_ne_top (y : Sample → Plane) (hy : Measurable y) :
    MeasurableSet {ω | hops (sites ω) (y ω) ≠ ⊤} :=
  (measurableSet_eq_fun (measurable_hops y hy) measurable_const).compl

theorem measurableSet_connectionEvent (choose : Set Plane → Plane)
    (hc : Measurable (fun ω => choose (sites ω))) : MeasurableSet (connectionEvent choose) :=
  measurableSet_hops_ne_top _ hc

/-- A cluster is infinite precisely when it meets the complement of the points named
by every finite set of labels. This remains valid for coincident marks and cell-boundary marks. -/
theorem mem_percolationEvent_iff_labels (ω : Sample) :
    ω ∈ percolationEvent ↔ ∀ F : Finset VertexLabel, ∃ i,
      hops (sites ω) (labelPoint i ω) ≠ ⊤ ∧ ∀ j ∈ F, labelPoint i ω ≠ labelPoint j ω := by
  classical
  let f (i : VertexLabel) := labelPoint i ω
  let C : Set Plane := {x | hops (sites ω) x ≠ ⊤}
  change C.Infinite ↔ ∀ F : Finset VertexLabel, ∃ i, f i ∈ C ∧ ∀ j ∈ F, f i ≠ f j
  have hsub : C ⊆ f '' Set.univ := by
    intro x hx
    have hv : x ∈ vertices (sites ω) := by
      by_contra hn
      exact hx (by simp [hops, hn])
    obtain ⟨i, hi⟩ := (exists_labelPoint_iff ω x).mpr hv
    exact ⟨i, Set.mem_univ _, hi⟩
  constructor
  · intro h F
    obtain ⟨x,hx,hF⟩ := h.exists_notMem_finset (F.image f)
    obtain ⟨i,-,rfl⟩ := hsub hx
    exact ⟨i, hx, fun j hj he => hF (Finset.mem_image.mpr ⟨j, hj, he.symm⟩)⟩
  · intro h hfin
    obtain ⟨t, -, ht, hcov⟩ := hfin.exists_subset_finite_image_eq hsub
    obtain ⟨i, hi, hneq⟩ := h ht.toFinset
    have hmem : f i ∈ f '' t := by rw [hcov]; exact hi
    obtain ⟨j, hj, he⟩ := hmem
    exact hneq j (ht.mem_toFinset.mpr hj) he.symm

theorem measurableSet_percolationEvent : MeasurableSet percolationEvent := by
  change MeasurableSet {ω | ω ∈ percolationEvent}
  simp only [mem_percolationEvent_iff_labels, Set.ofPred_forall, Set.ofPred_exists]
  refine .iInter fun F => .iUnion fun i => (measurableSet_hops_ne_top _ (measurable_labelPoint i)).inter ?_
  change MeasurableSet {ω | ∀ j ∈ F, labelPoint i ω ≠ labelPoint j ω}
  rw [Set.ofPred_forall]
  refine .iInter fun j => ?_
  by_cases hj : j ∈ F
  · simp only [hj, true_implies]
    exact (measurableSet_eq_fun (measurable_labelPoint i) (measurable_labelPoint j)).compl
  · simp [hj]


end OMA.S_mo_128912
end

/- Module WindowRoutes -/
section
/-! Measurability and finite observation of paths in arbitrary Borel windows. -/

namespace OMA.S_mo_128912.Geometry

open MeasureTheory Set Metric SimpleGraph

def RawReach (S : Set Plane) (a b : Plane) : Prop :=
  ∃ (ha : a ∈ S) (hb : b ∈ S), (unrootedGilbert S).Reachable ⟨a,ha⟩ ⟨b,hb⟩

theorem RawReach.mono {S T : Set Plane} {a b : Plane} (h : RawReach S a b) (hst : S ⊆ T) :
    RawReach T a b := by
  obtain ⟨ha,hb,hr⟩ := h
  exact ⟨hst ha,hst hb,hr.map (gilbertInclusion hst)⟩

abbrev SiteIndex := Cell × ℕ
def siteAt (i : SiteIndex) (ω : Sample) := position i.1 ((ω i.1).2 i.2)
def present (i : SiteIndex) (ω : Sample) : Prop := i.2 < (ω i.1).1
def presentIn (U : Set Plane) (i : SiteIndex) (ω : Sample) : Prop := present i ω ∧ siteAt i ω ∈ U

theorem measurable_siteAt (i : SiteIndex) : Measurable (siteAt i) :=
  (measurable_position i.1).comp ((measurable_pi_apply i.2).comp (measurable_pi_apply i.1).snd)

theorem measurable_present (i : SiteIndex) : MeasurableSet {ω | present i ω} :=
  measurableSet_lt measurable_const (measurable_pi_apply i.1).fst

theorem measurable_presentIn {U : Set Plane} (hU : MeasurableSet U) (i : SiteIndex) :
    MeasurableSet {ω | presentIn U i ω} := (measurable_present i).inter (measurable_siteAt i hU)

theorem mem_site_iff (ω : Sample) (x : Plane) : x ∈ sites ω ↔ ∃ i : SiteIndex, present i ω ∧ siteAt i ω = x := by
  constructor
  · rintro ⟨z,j,hj,rfl⟩
    exact ⟨(z,j),hj,rfl⟩
  · rintro ⟨⟨z,j⟩,hj,rfl⟩
    exact ⟨z,j,hj,rfl⟩

theorem measurable_mem_sites (a : Sample → Plane) (ha : Measurable a) :
    MeasurableSet {ω | a ω ∈ sites ω} := by
  simp only [mem_site_iff, Set.ofPred_exists]
  exact .iUnion fun i => (measurable_present i).inter (measurableSet_eq_fun (measurable_siteAt i) ha)

/-- Existence of an exact length-n sequence of labels with consecutive
distance less than one. Repeated positions are allowed. -/
def route (U : Set Plane) (ω : Sample) : ℕ → Plane → Plane → Prop
  | 0, a,b => a=b
  | n+1,a,b => ∃ i, presentIn U i ω ∧ dist a (siteAt i ω) < 1 ∧ route U ω n (siteAt i ω) b

theorem measurable_route {U : Set Plane} (hU : MeasurableSet U) (n : ℕ)
    (a b : Sample → Plane) (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {ω | route U ω n (a ω) (b ω)} := by
  induction n generalizing a with
  | zero => exact measurableSet_eq_fun ha hb
  | succ n ih =>
    simp only [route,Set.ofPred_exists]
    exact .iUnion fun i => (measurable_presentIn hU i).inter
      ((measurableSet_lt (ha.dist (measurable_siteAt i)) measurable_const).inter (ih _ (measurable_siteAt i)))

theorem rawReach_iff_route (U : Set Plane) (ω : Sample) (a b : Plane) :
    RawReach (sites ω ∩ U) a b ↔ a ∈ sites ω ∩ U ∧ b ∈ sites ω ∩ U ∧ ∃ n, route U ω n a b := by
  constructor
  · rintro ⟨ha,hb,⟨p⟩⟩
    refine ⟨ha,hb,?_⟩
    have walkRoute {u v : ↥(sites ω ∩ U)} (q : (unrootedGilbert (sites ω ∩ U)).Walk u v) :
        route U ω q.length u v := by
      induction q with
      | nil => rfl
      | @cons x y z he q ih =>
        obtain ⟨i,hi,hip⟩ := (mem_site_iff ω y).mp y.property.1
        exact ⟨i,⟨hi,hip ▸ y.property.2⟩,hip ▸ he.2,hip ▸ ih⟩
    exact ⟨p.length,walkRoute p⟩
  · rintro ⟨ha,hb,n,hn⟩
    refine ⟨ha,hb,?_⟩
    induction n generalizing a with
    | zero =>
      change a=b at hn
      subst b
      exact .refl _
    | succ n ih =>
      obtain ⟨i,hi,hd,hr⟩ := hn
      have hmem : siteAt i ω ∈ sites ω ∩ U := ⟨(mem_site_iff ω _).2 ⟨i,hi.1,rfl⟩,hi.2⟩
      exact (reachable_of_dist_lt_one (u := ⟨a,ha⟩) (v := ⟨siteAt i ω,hmem⟩) hd).trans (ih _ hmem hr)

theorem measurable_rawReach {U : Set Plane} (hU : MeasurableSet U)
    (a b : Sample → Plane) (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {ω | RawReach (sites ω ∩ U) (a ω) (b ω)} := by
  simp only [rawReach_iff_route]
  exact ((measurable_mem_sites a ha).inter (ha hU)).inter
    (((measurable_mem_sites b hb).inter (hb hU)).inter (by
      change MeasurableSet {ω | ∃ n, route U ω n (a ω) (b ω)}
      rw [Set.ofPred_exists]
      exact .iUnion fun n => measurable_route hU n a b ha hb))

/-- Truncate the walk at its first vertex outside radius H. Its endpoint and
all earlier vertices belong to the closed radius-(H+1) observation disk. -/
theorem first_exit_in_bounded_window {S : Set Plane} {o : Plane} {H : ℝ}
    {a x : S} (p : (unrootedGilbert S).Walk a x) (ha : dist (a : Plane) o ≤ H) (hx : H < dist (x : Plane) o) :
    ∃ w : Plane, H < dist w o ∧ RawReach (S ∩ closedBall o (H+1)) a w := by
  induction p with
  | nil => exact (not_lt_of_ge ha hx).elim
  | @cons a b x he p ih =>
    have hra : (a : Plane) ∈ S ∩ closedBall o (H+1) := ⟨a.property,by change dist (a : Plane) o ≤ H+1; linarith⟩
    have hrb : (b : Plane) ∈ S ∩ closedBall o (H+1) := by
      refine ⟨b.property,?_⟩
      change dist (b : Plane) o ≤ H+1
      have hstep := he.2
      have ht := dist_triangle (b : Plane) (a : Plane) o
      rw [dist_comm (b : Plane) (a : Plane)] at ht
      linarith
    have hab := reachable_of_dist_lt_one (u := ⟨a,hra⟩) (v := ⟨b,hrb⟩) he.2
    by_cases hb : dist (b : Plane) o ≤ H
    · obtain ⟨w,hw,_,hm,hc⟩ := ih hb hx
      exact ⟨w,hw,hra,hm,hab.trans hc⟩
    · exact ⟨b,lt_of_not_ge hb,hra,hrb,hab⟩

end OMA.S_mo_128912.Geometry
end

/- Module DelaunayMeasurability -/
section
namespace OMA.S_mo_128912

open MeasureTheory Filter TopologicalSpace
open scoped Topology InnerProductSpace unitInterval

private lemma cell_coord_bounds {N k : ℤ} (a : unitInterval)
    (h : |(k : ℝ) + a| ≤ (N : ℝ)) : -N - 1 ≤ k ∧ k ≤ N := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  constructor
  · exact_mod_cast (show -(N : ℝ) - 1 ≤ (k : ℝ) by linarith [a.2.2])
  · exact_mod_cast (show (k : ℝ) ≤ (N : ℝ) by linarith [a.2.1])

/-- Every sample, including exceptional boundary configurations, is finite in every closed ball. -/
theorem finite_sites_inter_closedBall_zero (ω : Sample) (R : ℝ) :
    (sites ω ∩ Metric.closedBall 0 R).Finite := by
  classical
  obtain ⟨N, hN⟩ := exists_int_ge R
  let coordRange := Finset.Icc (-N-1) N
  let cells := coordRange.product coordRange
  let F : Finset Plane := cells.biUnion fun z =>
    (Finset.range (ω z).1).image (fun j => position z ((ω z).2 j))
  refine F.finite_toSet.subset ?_
  rintro x ⟨⟨z,j,hj,rfl⟩, hR⟩
  have hx : ‖position z ((ω z).2 j)‖ ≤ (N : ℝ) := by
    exact (show ‖position z ((ω z).2 j)‖ ≤ R by simpa [Metric.mem_closedBall] using hR).trans hN
  have h0 := (PiLp.norm_apply_le (position z ((ω z).2 j)) (0 : Fin 2)).trans hx
  have h1 := (PiLp.norm_apply_le (position z ((ω z).2 j)) (1 : Fin 2)).trans hx
  have hI0 : z.1 ∈ coordRange := Finset.mem_Icc.mpr (cell_coord_bounds ((ω z).2 j).1
    (by simpa [position, Real.norm_eq_abs] using h0))
  have hI1 : z.2 ∈ coordRange := Finset.mem_Icc.mpr (cell_coord_bounds ((ω z).2 j).2
    (by simpa [position, Real.norm_eq_abs] using h1))
  exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_product.mpr ⟨hI0,hI1⟩,
    Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩⟩

theorem finite_sites_inter_closedBall (ω : Sample) (c : Plane) (R : ℝ) :
    (sites ω ∩ Metric.closedBall c R).Finite := by
  refine (finite_sites_inter_closedBall_zero ω (R + dist c 0)).subset ?_
  rintro x ⟨hx, hc⟩
  exact ⟨hx, (dist_triangle x c 0).trans (add_le_add (Metric.mem_closedBall.mp hc) le_rfl)⟩

/-- Explicit orthogonal projection onto the equal-distance line of zero and `y` when `y ≠ 0`.
The formula is measurable also at the exceptional input `y = 0`. -/
noncomputable def bisectorPoint (y q : Plane) : Plane :=
  q + ((‖y‖ ^ 2 / 2 - inner ℝ q y) / ‖y‖ ^ 2) • y

private lemma equidist_iff_inner (c y : Plane) :
    dist c 0 = dist c y ↔ inner ℝ c y = ‖y‖ ^ 2 / 2 := by
  rw [← AffineSubspace.mem_perpBisector_iff_dist_eq, AffineSubspace.mem_perpBisector_iff_inner_eq]
  simp

lemma bisectorPoint_dist (y q : Plane) (hy : y ≠ 0) :
    dist (bisectorPoint y q) 0 = dist (bisectorPoint y q) y := by
  rw [equidist_iff_inner, bisectorPoint, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  field_simp [norm_ne_zero_iff.mpr hy]
  ring

lemma bisectorPoint_of_equidist {y c : Plane} (hc : dist c 0 = dist c y) : bisectorPoint y c = c := by
  simp [bisectorPoint, (equidist_iff_inner c y).mp hc]

lemma continuous_bisectorPoint (y : Plane) : Continuous (bisectorPoint y) := by
  unfold bisectorPoint
  fun_prop

lemma measurable_bisectorPoint (y : Sample → Plane) (hy : Measurable y) (q : Plane) :
    Measurable (fun ω => bisectorPoint (y ω) q) := by
  unfold bisectorPoint
  fun_prop

/-- A strict empty-circle witness continues to exclude all competing centers' sites under small
center perturbations. Only finitely many sites affect that local assertion. -/
private lemma eventually_strict_empty {ω : Sample} {c y : Plane}
    (h : ∀ z ∈ sites ω, z ≠ 0 → z ≠ y → dist c 0 < dist c z) :
    ∀ᶠ q in 𝓝 c, ∀ z ∈ sites ω, z ≠ 0 → z ≠ y → dist q 0 < dist q z := by
  let T := sites ω ∩ Metric.closedBall 0 (2 * dist c 0 + 2)
  have ht : T.Finite := finite_sites_inter_closedBall_zero ω _
  have hnear : ∀ᶠ q in 𝓝 c, ∀ z ∈ T, z ≠ 0 → z ≠ y → dist q 0 < dist q z := by
    apply (eventually_all_finite ht).mpr
    intro z hz
    by_cases h0 : z = 0
    · simp [h0]
    by_cases hy : z = y
    · simp [hy]
    have hc : dist c 0 < dist c z := h z hz.1 h0 hy
    have hlt : ∀ᶠ q in 𝓝 c, dist q 0 < dist q z :=
      (isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)).mem_nhds hc
    exact hlt.mono fun _ hq _ _ => hq
  filter_upwards [hnear, Metric.ball_mem_nhds c (show (0:ℝ) < 1 by norm_num)] with q hq hqc
  intro z hz h0 hy
  by_cases hzB : z ∈ Metric.closedBall (0 : Plane) (2 * dist c 0 + 2)
  · exact hq z ⟨hz,hzB⟩ h0 hy
  · have hzfar : 2 * dist c 0 + 2 < dist z 0 := lt_of_not_ge (fun hle => hzB (Metric.mem_closedBall.mpr hle))
    have hqd : dist q c < 1 := Metric.mem_ball.mp hqc
    have hq0 := dist_triangle q c (0 : Plane)
    have hz0 := dist_triangle z q (0 : Plane)
    rw [dist_comm z q] at hz0
    linarith

/-- An exact countable family of tests for the empty-circle criterion on every sampled configuration. -/
theorem delaunayNeighbor_iff_labels (ω : Sample) (y : Plane) :
    DelaunayNeighbor (sites ω) y ↔ (∃ i, labelPoint i ω = y) ∧ y ≠ 0 ∧
      ∃ n : ℕ, ∀ i : VertexLabel, labelPoint i ω = 0 ∨ labelPoint i ω = y ∨
        dist (bisectorPoint y (denseSeq Plane n)) 0 < dist (bisectorPoint y (denseSeq Plane n)) (labelPoint i ω) := by
  classical
  constructor
  · rintro ⟨hy, h0, c, heq, hlt⟩
    refine ⟨(exists_labelPoint_iff ω y).mpr (Set.mem_insert_of_mem _ hy), h0, ?_⟩
    have hc := bisectorPoint_of_equidist heq
    have ht : Tendsto (bisectorPoint y) (𝓝 c) (𝓝 c) := by
      simpa only [hc] using (continuous_bisectorPoint y).tendsto c
    obtain ⟨q, ⟨n,rfl⟩, hq⟩ := (denseRange_denseSeq Plane).inter_nhds_nonempty (ht.eventually (eventually_strict_empty hlt))
    refine ⟨n, fun i => ?_⟩
    by_cases hi : labelPoint i ω = 0
    · exact Or.inl hi
    by_cases hiy : labelPoint i ω = y
    · exact Or.inr (Or.inl hiy)
    have hsite : labelPoint i ω ∈ sites ω := (labelPoint_mem i ω).resolve_left hi
    exact Or.inr (Or.inr (hq _ hsite hi hiy))
  · rintro ⟨hi, hy, n, hn⟩
    have hsite : y ∈ sites ω := ((exists_labelPoint_iff ω y).mp hi).resolve_left hy
    refine ⟨hsite, hy, bisectorPoint y (denseSeq Plane n), bisectorPoint_dist _ _ hy, ?_⟩
    intro z hz h0 hzy
    obtain ⟨i, rfl⟩ := (exists_labelPoint_iff ω z).mpr (Set.mem_insert_of_mem _ hz)
    exact ((hn i).resolve_left h0).resolve_left hzy

theorem measurableSet_delaunayNeighbor (y : Sample → Plane) (hy : Measurable y) :
    MeasurableSet {ω | DelaunayNeighbor (sites ω) (y ω)} := by
  simp only [delaunayNeighbor_iff_labels]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · change MeasurableSet {ω | ∃ i, labelPoint i ω = y ω}
    rw [Set.ofPred_exists]
    exact .iUnion fun i => measurableSet_eq_fun (measurable_labelPoint i) hy
  · exact (measurableSet_eq_fun hy measurable_const).compl
  · change MeasurableSet {ω | ∃ n : ℕ, ∀ i : VertexLabel, labelPoint i ω = 0 ∨ labelPoint i ω = y ω ∨
        dist (bisectorPoint (y ω) (denseSeq Plane n)) 0 < dist (bisectorPoint (y ω) (denseSeq Plane n)) (labelPoint i ω)}
    simp only [Set.ofPred_exists, Set.ofPred_forall]
    refine .iUnion fun n => .iInter fun i => ?_
    have hb := measurable_bisectorPoint y hy (denseSeq Plane n)
    have hi := measurable_labelPoint i
    exact (measurableSet_eq_fun hi measurable_const).union ((measurableSet_eq_fun hi hy).union
      (measurableSet_lt (hb.dist measurable_const) (hb.dist hi)))


end OMA.S_mo_128912
end

/- Module WindowDisk -/
section
namespace OMA.S_mo_128912.Geometry

open MeasureTheory Set Metric Filter TopologicalSpace
open scoped Topology

/-- The sum of the center's distance to zero and its radius is bounded by the
radius of any zero-centered disk containing the whole disk. -/
theorem center_margin_of_ball_subset {c u : Plane} {R : ℝ}
    (hw : closedBall c (dist c u) ⊆ closedBall 0 R) : dist c 0 + dist c u ≤ R := by
  by_cases hc : c = 0
  · subst c
    have hu := hw (show u ∈ closedBall 0 (dist 0 u) by rw [mem_closedBall,dist_comm u 0])
    change dist u 0 ≤ R at hu
    simpa only [dist_self,zero_add,dist_comm 0 u] using hu
  · let r := dist c u
    have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hr : 0 ≤ r := dist_nonneg
    let t := r / ‖c‖
    have ht : 0 ≤ t := div_nonneg hr hn.le
    have htn : t * ‖c‖ = r := div_mul_cancel₀ _ hn.ne'
    let w := (1+t) • c
    have he : w - c = t • c := by simp [w,add_smul]
    have hwc : w ∈ closedBall c r := by
      rw [mem_closedBall,dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,htn]
    have hwr := hw hwc
    change dist w 0 ≤ R at hwr
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ 1+t),add_mul,one_mul,htn] at hwr
    simpa only [dist_zero_right] using hwr

noncomputable def projectedCenter (u v q : Plane) : Plane := bisectorPoint (v-u) q + u

theorem center_equidistant (u v q : Plane) (hne : u ≠ v) :
    dist (projectedCenter u v q) u = dist (projectedCenter u v q) v := by
  let b := bisectorPoint (v-u) q
  have ho : v-u ≠ 0 := sub_ne_zero.mpr hne.symm
  have h1 := translate_dist (b+u) u u
  have h2 := translate_dist (b+u) v u
  simp only [add_sub_cancel_right,sub_self] at h1 h2
  exact h1.symm.trans ((bisectorPoint_dist (v-u) q ho).trans h2)

theorem projectedCenter_self {u v c : Plane} (h : dist c u = dist c v) :
    projectedCenter u v (c-u) = c := by
  have he : dist (c-u) 0 = dist (c-u) (v-u) := by
    simpa only [sub_self] using (translate_dist c u u).trans (h.trans (translate_dist c v u).symm)
  simp only [projectedCenter,bisectorPoint_of_equidist he,sub_add_cancel]

noncomputable def certCenter (u v : Plane) (j : ℕ) := projectedCenter u v (denseSeq Plane j)

/-- A countably indexed bounded strict empty-disk test. Its outcome depends
only on sites in the fixed radius-40 disk. -/
def diskTest (S : Set Plane) (u v : Plane) (j : ℕ) : Prop :=
  u ≠ v ∧ dist (certCenter u v j) 0 + dist (certCenter u v j) u < 40 ∧
    ∀ z ∈ S ∩ closedBall 0 40, z ≠ u → z ≠ v → dist (certCenter u v j) u < dist (certCenter u v j) z

theorem diskTest_of_witness {S : Set Plane} (hfin : (S ∩ closedBall 0 40).Finite) {c u v : Plane}
    (hD : ContinuumGeometry.StrictEmptyDisk S c u v)
    (hw : closedBall c (dist c u) ⊆ closedBall 0 39) : ∃ j, diskTest S u v j := by
  let f := projectedCenter u v
  have hf : Continuous f := (continuous_bisectorPoint (v-u)).add continuous_const
  have he : f (c-u) = c := projectedCenter_self hD.2.2.2.1
  have hlim : Tendsto f (𝓝 (c-u)) (𝓝 c) := by simpa only [he] using hf.tendsto (c-u)
  have hnear : ∀ᶠ a in 𝓝 c, ∀ z ∈ S ∩ closedBall 0 40, z ≠ u → z ≠ v → dist a u < dist a z := by
    apply (eventually_all_finite hfin).mpr
    intro z hz
    by_cases hu : z=u
    · simp [hu]
    by_cases hv : z=v
    · simp [hv]
    have hlt : ∀ᶠ k in 𝓝 c, dist k u < dist k z := (isOpen_lt (continuous_id.dist (continuous_const (y := u))) (continuous_id.dist (continuous_const (y := z)))).mem_nhds
      (hD.2.2.2.2 z hz.1 hu hv)
    exact hlt.mono (fun _ ha _ _ => ha)
  have hmarg : ∀ᶠ a in 𝓝 c, dist a 0 + dist a u < 40 := by
    apply (isOpen_lt ((continuous_id.dist continuous_const).add (continuous_id.dist continuous_const)) continuous_const).mem_nhds
    change dist c 0 + dist c u < 40
    linarith [center_margin_of_ball_subset hw]
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := (denseRange_denseSeq Plane).inter_nhds_nonempty (hlim.eventually (hmarg.and hnear))
  exact ⟨j,hD.2.2.1,hj.1,hj.2⟩

theorem diskTest_global {S : Set Plane} {u v : Plane} {j : ℕ} (hu : u ∈ S) (hv : v ∈ S)
    (h : diskTest S u v j) :
    ContinuumGeometry.StrictEmptyDisk S (certCenter u v j) u v ∧
    closedBall (certCenter u v j) (dist (certCenter u v j) u) ⊆ closedBall 0 40 := by
  let c := certCenter u v j
  obtain ⟨hne,hm,ht⟩ := h
  change dist c 0 + dist c u < 40 at hm
  have hcover : closedBall c (dist c u) ⊆ closedBall 0 40 := by
    intro w hw
    change dist w c ≤ dist c u at hw
    exact (dist_triangle w c 0).trans (by linarith)
  refine ⟨⟨hu,hv,hne,center_equidistant u v _ hne,fun z hz hzu hzv => ?_⟩,hcover⟩
  by_cases hin : z ∈ closedBall 0 40
  · exact ht z ⟨hz,hin⟩ hzu hzv
  · by_contra! hle
    exact hin (hcover (by simpa only [mem_closedBall,dist_comm z c] using hle))

theorem measurable_diskTest (u v : Sample → Plane) (hu : Measurable u) (hv : Measurable v) (j : ℕ) :
    MeasurableSet {ω | diskTest (sites ω) (u ω) (v ω) j} := by
  let c (ω : Sample) := certCenter (u ω) (v ω) j
  have hc : Measurable c := by unfold c certCenter projectedCenter bisectorPoint; fun_prop
  have hf : MeasurableSet {ω | ∀ z ∈ sites ω ∩ closedBall 0 40, z ≠ u ω → z ≠ v ω → dist (c ω) (u ω) < dist (c ω) z} := by
    have heq : {ω | ∀ z ∈ sites ω ∩ closedBall 0 40, z ≠ u ω → z ≠ v ω → dist (c ω) (u ω) < dist (c ω) z} =
        {ω | ∀ i : SiteIndex, ¬ presentIn (closedBall 0 40) i ω ∨ siteAt i ω = u ω ∨ siteAt i ω = v ω ∨ dist (c ω) (u ω) < dist (c ω) (siteAt i ω)} := by
      ext ω
      constructor
      · intro h i
        by_cases hi : presentIn (closedBall 0 40) i ω
        · by_cases h1 : siteAt i ω = u ω
          · exact Or.inr (Or.inl h1)
          by_cases h2 : siteAt i ω = v ω
          · exact Or.inr (Or.inr (Or.inl h2))
          exact Or.inr (Or.inr (Or.inr (h _ ⟨(mem_site_iff ω _).2 ⟨i,hi.1,rfl⟩,hi.2⟩ h1 h2)))
        · exact Or.inl hi
      · rintro h z ⟨hz,hb⟩ hzu hzv
        obtain ⟨i,hi,rfl⟩ := (mem_site_iff ω z).mp hz
        exact (((h i).resolve_left (not_not.mpr ⟨hi,hb⟩)).resolve_left hzu).resolve_left hzv
    rw [heq,Set.ofPred_forall]
    refine .iInter fun i => (measurable_presentIn isClosed_closedBall.measurableSet i).compl.union ?_
    exact (measurableSet_eq_fun (measurable_siteAt i) hu).union
      ((measurableSet_eq_fun (measurable_siteAt i) hv).union (measurableSet_lt (hc.dist hu) (hc.dist (measurable_siteAt i))))
  exact (measurableSet_eq_fun hu hv).compl.inter ((measurableSet_lt ((hc.dist measurable_const).add (hc.dist hu)) measurable_const).inter hf)

end OMA.S_mo_128912.Geometry
end

/- Module TJK.Defs -/
section
/-
Copyright: the TJK formalization project.

Trusted definitions for the formalization of the mathematical works of T. J. Kaczynski.
Every declaration in this file is pinned (see `blueprint/pinned.json`); the blueprint is
`paper/main.tex`.
-/

open Set Filter Topology

namespace TJK

universe u v

/-! ## Classes of sets (blueprint `def:borel-classes`) -/

section Sets
variable {X : Type u} [TopologicalSpace X]

/-- A set is `F_σ` if it is a countable union of closed sets. -/
def IsFσ (s : Set X) : Prop :=
  ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ s = ⋃ n, F n

/-- A set is `F_σδ` if it is a countable intersection of `F_σ` sets. -/
def IsFσδ (s : Set X) : Prop :=
  ∃ A : ℕ → Set X, (∀ n, IsFσ (A n)) ∧ s = ⋂ n, A n

/-- A set is ambiguous if it is both `F_σ` and `G_δ`. -/
def IsAmbiguous (s : Set X) : Prop :=
  IsFσ s ∧ IsGδ s

end Sets

/-! ## Classes of functions (blueprint `def:fn-classes`) -/

section Functions
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- `f` is of class `F_σ`: preimages of open sets are `F_σ`. -/
def IsFσMeasurable (f : X → Y) : Prop :=
  ∀ U : Set Y, IsOpen U → IsFσ (f ⁻¹' U)

/-- `f` is of Baire class `≤ 1`: a pointwise limit of continuous functions. -/
def IsBaireOne (f : X → Y) : Prop :=
  ∃ F : ℕ → X → Y, (∀ n, Continuous (F n)) ∧ ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))

/-- `f` is of honorary Baire class `≤ 2`: it agrees with a Baire-one function off a countable
set. -/
def IsHonoraryBaireTwo (f : X → Y) : Prop :=
  ∃ N : Set X, N.Countable ∧ ∃ g : X → Y, IsBaireOne g ∧ ∀ x ∉ N, f x = g x

/-- Baire classes of all orders: class `0` is the continuous functions; for `ξ > 0`, class `ξ`
consists of pointwise limits of sequences of functions of classes `η n < ξ`. -/
inductive BaireClass : Ordinal.{0} → (X → Y) → Prop
  | zero {f : X → Y} : Continuous f → BaireClass 0 f
  | lim {ξ : Ordinal.{0}} {f : X → Y} (η : ℕ → Ordinal.{0}) (F : ℕ → X → Y) :
      0 < ξ → (∀ n, η n < ξ) → (∀ n, BaireClass (η n) (F n)) →
      (∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) → BaireClass ξ f

end Functions

/-! ## Arcs and curvilinear limits (blueprint `def:arcs`, `def:ccset`) -/

section Arcs
variable {E : Type u} [TopologicalSpace E] {Y : Type v} [TopologicalSpace Y]

/-- `γ` is a simple arc from `a` to `b`: the image of an injective path from `a` to `b`. -/
def IsArc (γ : Set E) (a b : E) : Prop :=
  ∃ p : Path a b, Function.Injective p ∧ range p = γ

/-- `γ` is an arc at `x` in `Ω`: a simple arc with one endpoint `x` and all other points in `Ω`. -/
def IsArcAt (Ω : Set E) (x : E) (γ : Set E) : Prop :=
  ∃ b, IsArc γ x b ∧ γ \ {x} ⊆ Ω

/-- `γ` is a crosscut of `Ω` with ends in `B`: a simple arc with two distinct endpoints in `B` and
all other points in `Ω`. -/
def IsCrosscut (Ω B : Set E) (γ : Set E) : Prop :=
  ∃ a b, a ≠ b ∧ a ∈ B ∧ b ∈ B ∧ IsArc γ a b ∧ γ \ {a, b} ⊆ Ω

/-- The set of curvilinear convergence of `f` in `Ω`, relative to the boundary set `B`: the points
`x ∈ B` with an arc at `x` along which `f` has a limit. -/
def curvConvSet (Ω B : Set E) (f : E → Y) : Set E :=
  {x | x ∈ B ∧ ∃ γ, IsArcAt Ω x γ ∧ ∃ q, Tendsto f (𝓝[γ \ {x}] x) (𝓝 q)}

/-- `φ` is a boundary function for `f` on `S`: at each `x ∈ S`, `f → φ x` along some arc at `x`. -/
def IsBoundaryFunction (Ω : Set E) (f : E → Y) (S : Set E) (φ : E → Y) : Prop :=
  ∀ x ∈ S, ∃ γ, IsArcAt Ω x γ ∧ Tendsto f (𝓝[γ \ {x}] x) (𝓝 (φ x))

/-- The cluster set of `f` along `γ` at `x`. -/
def clusterSet (f : E → Y) (γ : Set E) (x : E) : Set Y :=
  {q | MapClusterPt q (𝓝[γ \ {x}] x) f}

end Arcs

/-! ## The model domains -/

/-- The open unit disk `𝔻 ⊆ ℂ`. -/
abbrev disc : Set ℂ := Metric.ball 0 1

/-- The unit circle `C ⊆ ℂ`. -/
abbrev circle : Set ℂ := Metric.sphere 0 1

/-- The open upper half-plane `ℍ ⊆ ℂ`. -/
abbrev upper : Set ℂ := {z | 0 < z.im}

/-- The real axis, the boundary of `ℍ`. -/
abbrev realAxis : Set ℂ := {z | z.im = 0}

/-- The Riemann sphere, as the unit sphere of `ℝ³`. -/
abbrev Sphere2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

end TJK
end

/- Module TJK.Plane.Arc -/
section
/-!
# Paths contain arcs (`fact:tietze-arc`)

`exists_arc_in_path'`: in a Hausdorff space, the image of a path `g` from `a` to `b ≠ a` contains a
simple arc from `a` to `b`.

Proof.
1. (Brouwer reduction.) Call a closed set `S ⊆ [0,1]` containing `0, 1` *admissible* if
   `g x = g y` for every gap `(x, y)` of `S` (`x < y` in `S`, `(x, y) ∩ S = ∅`). The intersection of
   a chain of admissible sets is admissible (compactness), so by Zorn there is a minimal admissible
   `m`. Minimality gives: if `x < y` in `m` and `g x = g y`, then `(x, y)` is a gap of `m`.
2. With `r t = sup (m ∩ (-∞, t])`, the map `f = g ∘ r : [0,1] → X` is continuous, has image in
   `g([0,1])`, `f 0 = a`, `f 1 = b`, and its fibres are intervals.
3. A continuous `f : [0,1] → X` with interval fibres admits a continuous monotone `h : [0,1] → ℝ`
   with exactly the same fibres: a weighted sum of the running maxima of countably many Urysohn
   functions on the compact Hausdorff space `f([0,1])`.
4. Then `f` factors through the closed quotient map `h`, giving an injective path.
-/

namespace TJK

open _root_.Set Filter Topology Function unitInterval

namespace ArcAux

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-! ### Step 4: from a monotone separating function to an injective path -/

omit [T2Space X] in
theorem exists_injective_path_of_monotone (f : I → X) (hf : Continuous f) (h : I → ℝ)
    (hh : Continuous h) (hmono : Monotone h) (hfh : ∀ x y, h x = h y ↔ f x = f y)
    (h01 : f 0 ≠ f 1) :
    ∃ q : Path (f 0) (f 1), Injective q ∧ range q ⊆ range f := by
  have hlt : h 0 < h 1 :=
    lt_of_le_of_ne (hmono (zero_le_one)) fun e => h01 ((hfh 0 1).1 e)
  set c := h 1 - h 0 with hc
  have hcpos : 0 < c := sub_pos.2 hlt
  have hmem : ∀ t, (h t - h 0) / c ∈ Icc (0 : ℝ) 1 := by
    intro t
    have h0t := hmono (show (0 : I) ≤ t from unitInterval.nonneg')
    have ht1 := hmono (show t ≤ (1 : I) from unitInterval.le_one')
    constructor
    · exact div_nonneg (sub_nonneg.2 h0t) hcpos.le
    · rw [div_le_one hcpos]; linarith
  let k : I → I := fun t => ⟨(h t - h 0) / c, hmem t⟩
  have hk : Continuous k :=
    Continuous.subtype_mk ((hh.sub continuous_const).div_const c) _
  have hks : Surjective k := by
    intro τ
    have hτ : (τ : ℝ) * c + h 0 ∈ Icc (h 0) (h 1) := by
      have h1 := τ.2.1
      have h2 := τ.2.2
      constructor <;> nlinarith
    obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hh hτ
    refine ⟨t, Subtype.ext ?_⟩
    simp only [k, ht]
    field_simp
    ring
  have hkq : IsQuotientMap k := hk.isClosedMap.isQuotientMap hk hks
  have hkeq : ∀ s t, k s = k t ↔ f s = f t := by
    intro s t
    rw [← hfh, Subtype.ext_iff]
    simp only [k]
    rw [div_left_inj' hcpos.ne', sub_left_inj]
  let sec := surjInv hks
  let q : I → X := fun τ => f (sec τ)
  have hqk : q ∘ k = f := funext fun t => (hkeq _ _).1 (surjInv_eq hks (k t))
  have hq : Continuous q := hkq.continuous_iff.2 (hqk ▸ hf)
  have hk0 : k 0 = 0 := Subtype.ext (by simp [k])
  have hk1 : k 1 = 1 := Subtype.ext (by simp only [k]; exact div_self hcpos.ne')
  have hq0 : q 0 = f 0 := by
    calc q 0 = q (k 0) := by rw [hk0]
      _ = f 0 := congrFun hqk 0
  have hq1 : q 1 = f 1 := by
    calc q 1 = q (k 1) := by rw [hk1]
      _ = f 1 := congrFun hqk 1
  refine ⟨⟨⟨q, hq⟩, hq0, hq1⟩, ?_, ?_⟩
  · intro τ τ' e
    have := (hkeq _ _).2 e
    rwa [surjInv_eq hks, surjInv_eq hks] at this
  · rintro _ ⟨τ, rfl⟩
    exact ⟨sec τ, rfl⟩

/-! ### Step 3: a monotone function with the same fibres -/

theorem exists_sep (f : I → X) (hf : Continuous f)
    (hconv : ∀ x w y : I, x ≤ w → w ≤ y → f x = f y → f w = f x) (p p' : ℝ) :
    ∃ φ : I → ℝ, Continuous φ ∧ Monotone φ ∧ (∀ t, φ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ x y, f x = f y → φ x = φ y) ∧
      (Disjoint (f '' {s | (s : ℝ) ≤ p}) (f '' {s | p' ≤ (s : ℝ)}) →
        (∀ t : I, (t : ℝ) ≤ p → φ t = 0) ∧ (∀ t : I, p' ≤ (t : ℝ) → φ t = 1)) := by
  by_cases hd : Disjoint (f '' {s | (s : ℝ) ≤ p}) (f '' {s | p' ≤ (s : ℝ)})
  swap
  · exact ⟨fun _ => 0, continuous_const, monotone_const, fun _ => ⟨le_rfl, zero_le_one⟩,
      fun _ _ _ => rfl, fun h => absurd h hd⟩
  have : CompactSpace (range f) := isCompact_iff_compactSpace.mp (isCompact_range hf)
  let F : I → range f := rangeFactorization f
  have hF : Continuous F := hf.subtype_mk _
  have hK : IsClosed (F '' {s | (s : ℝ) ≤ p}) :=
    ((isClosed_le continuous_subtype_val continuous_const).isCompact.image hF).isClosed
  have hL : IsClosed (F '' {s | p' ≤ (s : ℝ)}) :=
    ((isClosed_le continuous_const continuous_subtype_val).isCompact.image hF).isClosed
  have hKL : Disjoint (F '' {s | (s : ℝ) ≤ p}) (F '' {s | p' ≤ (s : ℝ)}) := by
    rw [_root_.Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', he⟩
    exact _root_.Set.disjoint_left.1 hd ⟨s, hs, rfl⟩ ⟨s', hs', congrArg Subtype.val he⟩
  obtain ⟨u, hu0, hu1, hu⟩ := exists_continuous_zero_one_of_isClosed hK hL hKL
  let w : I → ℝ := fun s => u (F s)
  have hw : Continuous w := u.continuous.comp hF
  have hwf : ∀ s s', f s = f s' → w s = w s' := fun s s' e => by
    simp only [w]; congr 1; exact Subtype.ext e
  have hw01 : ∀ s, w s ∈ Icc (0 : ℝ) 1 := fun s => hu _
  let φ : I → ℝ := fun t => sSup ((fun s => w (min s t)) '' univ)
  have hbdd : ∀ t, BddAbove ((fun s => w (min s t)) '' univ) := fun t =>
    ⟨1, by rintro _ ⟨s, -, rfl⟩; exact (hw01 _).2⟩
  have hle : ∀ t s, w (min s t) ≤ φ t := fun t s => le_csSup (hbdd t) ⟨s, trivial, rfl⟩
  have hge : ∀ t c, (∀ s, w (min s t) ≤ c) → φ t ≤ c := fun t c hc =>
    csSup_le (image_nonempty.2 univ_nonempty) (by rintro _ ⟨s, -, rfl⟩; exact hc s)
  have hwt : ∀ t, w t ≤ φ t := fun t => by simpa using hle t t
  have hmono : Monotone φ := fun t t' htt' => hge t _ fun s => by
    have := hle t' (min s t)
    rwa [min_assoc, min_eq_left htt'] at this
  refine ⟨φ, ?_, hmono, ?_, ?_, ?_⟩
  · have := isCompact_univ.continuous_sSup (f := fun t s => w (min s t))
      (hw.comp (continuous_min.comp continuous_swap))
    exact this
  · intro t
    exact ⟨(hw01 t).1.trans (hwt t), hge t 1 fun s => (hw01 _).2⟩
  · have key : ∀ x y, x ≤ y → f x = f y → φ y ≤ φ x := by
      intro x y hxy e
      refine hge y _ fun s => ?_
      rcases le_total s x with hsx | hxs
      · rw [min_eq_left (hsx.trans hxy)]
        have := hle x s
        rwa [min_eq_left hsx] at this
      · have : f (min s y) = f x := hconv x (min s y) y (le_min hxs hxy) (min_le_right _ _) e
        rw [hwf _ _ this]
        exact hwt x
    intro x y e
    rcases le_total x y with h | h
    · exact le_antisymm (hmono h) (key x y h e)
    · exact le_antisymm (key y x h e.symm) (hmono h)
  · intro _
    refine ⟨fun t ht => le_antisymm (hge t 0 fun s => ?_) ((hw01 t).1.trans (hwt t)),
      fun t ht => le_antisymm (hge t 1 fun s => (hw01 _).2) ?_⟩
    · have hst : ((min s t : I) : ℝ) ≤ p := le_trans (min_le_right s t) ht
      have : w (min s t) = 0 := by simpa using hu0 ⟨min s t, hst, rfl⟩
      exact this.le
    · have : w t = 1 := by simpa using hu1 ⟨t, ht, rfl⟩
      rw [← this]
      exact hwt t

theorem exists_separating_monotone (f : I → X) (hf : Continuous f)
    (hconv : ∀ x w y : I, x ≤ w → w ≤ y → f x = f y → f w = f x) :
    ∃ h : I → ℝ, Continuous h ∧ Monotone h ∧ ∀ x y, h x = h y ↔ f x = f y := by
  choose Φ hΦc hΦm hΦ01 hΦf hΦs using
    fun pq : ℚ × ℚ => exists_sep f hf hconv (pq.1 : ℝ) (pq.2 : ℝ)
  obtain ⟨e, he⟩ := exists_surjective_nat (ℚ × ℚ)
  let h : I → ℝ := fun t => ∑' n : ℕ, (1 / 2 : ℝ) ^ n * Φ (e n) t
  have hterm : ∀ n t, 0 ≤ (1 / 2 : ℝ) ^ n * Φ (e n) t ∧ (1 / 2 : ℝ) ^ n * Φ (e n) t ≤ (1 / 2) ^ n :=
    fun n t => ⟨mul_nonneg (by positivity) (hΦ01 _ t).1,
      mul_le_of_le_one_right (by positivity) (hΦ01 _ t).2⟩
  have hsum : ∀ t, Summable fun n => (1 / 2 : ℝ) ^ n * Φ (e n) t := fun t =>
    summable_geometric_two.of_nonneg_of_le (fun n => (hterm n t).1) (fun n => (hterm n t).2)
  have main : ∀ x y : I, x < y → f x ≠ f y → h x < h y := by
    intro x y hxy hne
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hne
    obtain ⟨ε₁, hε₁, hU'⟩ := Metric.isOpen_iff.1 (hU.preimage hf) x hxU
    obtain ⟨ε₂, hε₂, hV'⟩ := Metric.isOpen_iff.1 (hV.preimage hf) y hyV
    have hxy' : (x : ℝ) < y := hxy
    set η := min (min ε₁ ε₂) (((y : ℝ) - x) / 2) with hη
    have hηpos : 0 < η := lt_min (lt_min hε₁ hε₂) (by linarith)
    have hη1 : η ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hη2 : η ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hη3 : η ≤ ((y : ℝ) - x) / 2 := min_le_right _ _
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show (x : ℝ) < x + η by linarith)
    obtain ⟨p', hp'1, hp'2⟩ := exists_rat_btwn (show (y : ℝ) - η < y by linarith)
    have hx0 := x.2.1
    have hy1 := y.2.2
    let P : I := ⟨p, by linarith, by linarith⟩
    let P' : I := ⟨p', by linarith, by linarith⟩
    have hPU : f P ∈ U := hU' (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      constructor <;> simp only [P] <;> linarith)
    have hP'V : f P' ∈ V := hV' (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      constructor <;> simp only [P'] <;> linarith)
    have hdisj : Disjoint (f '' {s | (s : ℝ) ≤ (p : ℝ)}) (f '' {s | ((p' : ℚ) : ℝ) ≤ (s : ℝ)}) := by
      rw [_root_.Set.disjoint_left]
      rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', he⟩
      have h1 : f P = f s := hconv s P s' hs (show (P : ℝ) ≤ s' by
        simp only [P] at *; simp only [mem_ofPred_eq] at hs'; linarith) he.symm
      have h2 : f P' = f s := hconv s P' s' (show (s : ℝ) ≤ P' by
        simp only [P'] at *; simp only [mem_ofPred_eq] at hs; linarith) hs' he.symm
      exact _root_.Set.disjoint_left.1 hUV hPU (by rw [h1, ← h2]; exact hP'V)
    obtain ⟨n, hen⟩ := he (p, p')
    have hx : Φ (e n) x = 0 := by
      rw [hen]; exact (hΦs (p, p') hdisj).1 x (by simp only; linarith)
    have hy : Φ (e n) y = 1 := by
      rw [hen]; exact (hΦs (p, p') hdisj).2 y (by simp only; linarith)
    refine Summable.tsum_lt_tsum (i := n) (fun m => ?_) ?_ (hsum x) (hsum y)
    · exact mul_le_mul_of_nonneg_left (hΦm _ hxy.le) (by positivity)
    · rw [hx, hy, mul_zero, mul_one]
      positivity
  refine ⟨h, ?_, ?_, ?_⟩
  · refine continuous_tsum (fun n => continuous_const.mul (hΦc _)) summable_geometric_two
      fun n t => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hterm n t).1]
    exact (hterm n t).2
  · intro x y hxy
    exact Summable.tsum_le_tsum
      (fun n => mul_le_mul_of_nonneg_left (hΦm _ hxy) (by positivity)) (hsum x) (hsum y)
  · intro x y
    constructor
    · intro hxy
      by_contra hne
      rcases lt_trichotomy x y with hl | rfl | hl
      · exact (main x y hl hne).ne hxy
      · exact hne rfl
      · exact (main y x hl (Ne.symm hne)).ne hxy.symm
    · intro hxy
      exact tsum_congr fun n => by rw [hΦf _ x y hxy]

/-! ### Step 1: Brouwer reduction -/

/-- `S` is an admissible set of cut parameters for `g`: a closed subset of `[0,1]` containing `0`
and `1` such that `g` takes equal values at the ends of every gap of `S`. -/
def Admissible (g : ℝ → X) (S : Set ℝ) : Prop :=
  IsClosed S ∧ S ⊆ Icc 0 1 ∧ (0 : ℝ) ∈ S ∧ (1 : ℝ) ∈ S ∧
    ∀ x ∈ S, ∀ y ∈ S, x < y → (∀ z ∈ S, z ≤ x ∨ y ≤ z) → g x = g y

omit [TopologicalSpace X] [T2Space X] in
theorem admissible_Icc (g : ℝ → X) : Admissible g (Icc 0 1) := by
  refine ⟨isClosed_Icc, subset_rfl, ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, ?_⟩
  intro x hx y hy hxy hgap
  rcases hgap ((x + y) / 2) ⟨by linarith [hx.1], by linarith [hy.2]⟩ with h | h <;>
    linarith

theorem admissible_sInter (g : ℝ → X) (hg : Continuous g) (c : Set (Set ℝ))
    (hc : c ⊆ {S | Admissible g S}) (hch : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
    Admissible g (⋂₀ c) := by
  obtain ⟨S₀, hS₀⟩ := hne
  refine ⟨isClosed_sInter fun S hS => (hc hS).1, (sInter_subset_of_mem hS₀).trans (hc hS₀).2.1,
    mem_sInter.2 fun S hS => (hc hS).2.2.1, mem_sInter.2 fun S hS => (hc hS).2.2.2.1, ?_⟩
  intro x hx y hy hxy hgap
  by_contra hne
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hne
  obtain ⟨ε₁, hε₁, hU'⟩ := Metric.isOpen_iff.1 (hU.preimage hg) x hxU
  obtain ⟨ε₂, hε₂, hV'⟩ := Metric.isOpen_iff.1 (hV.preimage hg) y hyV
  set ε := min (min ε₁ ε₂) ((y - x) / 2) with hε
  have hεpos : 0 < ε := lt_min (lt_min hε₁ hε₂) (by linarith)
  have hε1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ (y - x) / 2 := min_le_right _ _
  -- some member of the chain misses `[x + ε/2, y - ε/2]`
  have : Nonempty c := ⟨⟨S₀, hS₀⟩⟩
  obtain ⟨⟨S, hSc⟩, hSK⟩ :=
    (isCompact_Icc (a := x + ε / 2) (b := y - ε / 2)).elim_directed_family_closed
    (fun i : c => (i : Set ℝ)) (fun i => (hc i.2).1)
    (by
      ext z
      simp only [mem_inter_iff, mem_iInter, mem_empty_iff_false, iff_false, not_and]
      intro hz hzc
      have : z ∈ ⋂₀ c := mem_sInter.2 fun S hS => hzc ⟨S, hS⟩
      rcases hgap z this with h | h <;> linarith [hz.1, hz.2])
    (by
      intro i j
      rcases hch.total i.2 j.2 with h | h
      · exact ⟨i, le_rfl, h⟩
      · exact ⟨j, h, le_rfl⟩)
  have hS := hc hSc
  have hxS : x ∈ S := mem_sInter.1 hx S hSc
  have hyS : y ∈ S := mem_sInter.1 hy S hSc
  set m := (x + y) / 2 with hmdef
  set α := sSup (S ∩ Icc x m)
  set β := sInf (S ∩ Icc m y)
  have hbα : BddAbove (S ∩ Icc x m) := bddAbove_Icc.mono inter_subset_right
  have hbβ : BddBelow (S ∩ Icc m y) := bddBelow_Icc.mono inter_subset_right
  have hα : α ∈ S ∩ Icc x m := (hS.1.inter isClosed_Icc).csSup_mem
    ⟨x, hxS, le_rfl, by linarith⟩ hbα
  have hβ : β ∈ S ∩ Icc m y := (hS.1.inter isClosed_Icc).csInf_mem
    ⟨y, hyS, by linarith, le_rfl⟩ hbβ
  have hgα : g α = g β := by
    rcases eq_or_lt_of_le (hα.2.2.trans hβ.2.1) with h | h
    · rw [h]
    · refine hS.2.2.2.2 α hα.1 β hβ.1 h fun z hz => ?_
      rcases le_total z m with hzm | hzm
      · left
        rcases lt_or_ge z x with hzx | hzx
        · exact hzx.le.trans hα.2.1
        · exact le_csSup hbα ⟨hz, hzx, hzm⟩
      · right
        rcases le_or_gt z y with hzy | hzy
        · exact csInf_le hbβ ⟨hz, hzm, hzy⟩
        · exact hβ.2.2.trans hzy.le
  have hαlt : α < x + ε / 2 := by
    by_contra h
    push Not at h
    have : α ∈ Icc (x + ε / 2) (y - ε / 2) ∩ S := ⟨⟨h, by linarith [hα.2.2]⟩, hα.1⟩
    rw [hSK] at this
    exact this
  have hβgt : y - ε / 2 < β := by
    by_contra h
    push Not at h
    have : β ∈ Icc (x + ε / 2) (y - ε / 2) ∩ S := ⟨⟨by linarith [hβ.2.1], h⟩, hβ.1⟩
    rw [hSK] at this
    exact this
  have hαU : g α ∈ U := hU' (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hα.2.1])
  have hβV : g β ∈ V := hV' (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hβ.2.2])
  exact _root_.Set.disjoint_left.1 hUV hαU (hgα ▸ hβV)

theorem exists_minimal_admissible (g : ℝ → X) (hg : Continuous g) :
    ∃ m, Admissible g m ∧ ∀ S, Admissible g S → S ⊆ m → m ⊆ S := by
  obtain ⟨m, hm⟩ := zorn_superset {S | Admissible g S} fun c hc hch => by
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨Icc 0 1, admissible_Icc g, fun s hs => absurd hs (notMem_empty s)⟩
    · exact ⟨⋂₀ c, admissible_sInter g hg c hc hch hne, fun s hs => sInter_subset_of_mem hs⟩
  exact ⟨m, hm.1, fun S hS hSm => hm.2 hS hSm⟩

omit [TopologicalSpace X] [T2Space X] in
/-- In a minimal admissible set, two parameters with equal values bound a gap. -/
theorem gap_of_minimal {g : ℝ → X} {m : Set ℝ} (hm : Admissible g m)
    (hmin : ∀ S, Admissible g S → S ⊆ m → m ⊆ S) {x y : ℝ} (hx : x ∈ m) (hy : y ∈ m)
    (hxy : x < y) (he : g x = g y) : ∀ z ∈ m, z ≤ x ∨ y ≤ z := by
  have hx01 := hm.2.1 hx
  have hy01 := hm.2.1 hy
  have hS' : Admissible g (m \ Ioo x y) := by
    refine ⟨hm.1.sdiff isOpen_Ioo, sdiff_subset.trans hm.2.1,
      ⟨hm.2.2.1, fun h => by linarith [h.1, hx01.1]⟩,
      ⟨hm.2.2.2.1, fun h => by linarith [h.2, hy01.2]⟩, ?_⟩
    intro u hu v hv huv hgap
    by_cases hall : ∀ z ∈ m, z ≤ u ∨ v ≤ z
    · exact hm.2.2.2.2 u hu.1 v hv.1 huv hall
    push Not at hall
    obtain ⟨z, hz, hzu, hzv⟩ := hall
    have hzI : z ∈ Ioo x y := by
      by_contra h
      rcases hgap z ⟨hz, h⟩ with h' | h' <;> linarith
    have hxS : x ∈ m \ Ioo x y := ⟨hx, fun h => lt_irrefl _ h.1⟩
    have hyS : y ∈ m \ Ioo x y := ⟨hy, fun h => lt_irrefl _ h.2⟩
    have hu' : u ∉ Ioo x y := hu.2
    have hv' : v ∉ Ioo x y := hv.2
    simp only [mem_Ioo, not_and, not_lt] at hu' hv'
    have h1 := hgap x hxS
    have h2 := hgap y hyS
    have hux : u = x := by
      rcases h1 with h1 | h1
      · rcases le_or_gt u x with h | h
        · exact le_antisymm h h1
        · linarith [hu' h, hzI.2]
      · linarith [hzI.1]
    have hvy : v = y := by
      rcases h2 with h2 | h2
      · linarith [hzI.2]
      · rcases le_or_gt y v with h | h
        · exact le_antisymm h2 h
        · linarith [hv' (by linarith [hzI.1]), hzI.1]
    rw [hux, hvy]
    exact he
  have hsub := hmin _ hS' sdiff_subset
  intro z hz
  by_contra h
  push Not at h
  exact (hsub hz).2 ⟨h.1, h.2⟩

/-! ### Step 2: collapsing the gaps -/

/-- The last point of `m` before `t`. -/
noncomputable def lastBefore (m : Set ℝ) (t : ℝ) : ℝ := sSup (m ∩ Iic t)

/-- The first point of `m` after `t`. -/
noncomputable def firstAfter (m : Set ℝ) (t : ℝ) : ℝ := sInf (m ∩ Ici t)

section Collapse

variable {m : Set ℝ} (hmc : IsClosed m) (h0 : (0 : ℝ) ∈ m) (h1 : (1 : ℝ) ∈ m)
include hmc

include h0 in
theorem lastBefore_mem {t : ℝ} (ht : 0 ≤ t) : lastBefore m t ∈ m ∩ Iic t :=
  (hmc.inter isClosed_Iic).csSup_mem ⟨0, h0, ht⟩ ⟨t, fun _ hz => hz.2⟩

omit hmc in
theorem le_lastBefore {t z : ℝ} (hz : z ∈ m) (hzt : z ≤ t) : z ≤ lastBefore m t :=
  le_csSup ⟨t, fun _ hz => hz.2⟩ ⟨hz, hzt⟩

include h1 in
theorem firstAfter_mem {t : ℝ} (ht : t ≤ 1) : firstAfter m t ∈ m ∩ Ici t :=
  (hmc.inter isClosed_Ici).csInf_mem ⟨1, h1, ht⟩ ⟨t, fun _ hz => hz.2⟩

omit hmc in
theorem firstAfter_le {t z : ℝ} (hz : z ∈ m) (htz : t ≤ z) : firstAfter m t ≤ z :=
  csInf_le ⟨t, fun _ hz => hz.2⟩ ⟨hz, htz⟩

include h0 in
theorem continuousWithinAt_lastBefore {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt (lastBefore m) (Ici t) t := by
  by_cases htm : t ∈ m
  · have hrt : lastBefore m t = t :=
      le_antisymm (lastBefore_mem hmc h0 ht).2 (le_lastBefore htm le_rfl)
    rw [ContinuousWithinAt, hrt]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) ?_ ?_
    · exact eventually_nhdsWithin_of_forall fun s (hs : t ≤ s) =>
        le_lastBefore htm hs
    · exact eventually_nhdsWithin_of_forall fun s (hs : t ≤ s) =>
        (lastBefore_mem hmc h0 (ht.trans hs)).2
  · obtain ⟨l, u, ⟨hlt, htu⟩, hsub⟩ :=
      mem_nhds_iff_exists_Ioo_subset.1 (hmc.isOpen_compl.mem_nhds htm)
    refine tendsto_const_nhds.congr' (Filter.mem_of_superset (Ico_mem_nhdsGE htu) ?_)
    intro s hs
    show lastBefore m t = lastBefore m s
    unfold lastBefore
    congr 1
    ext z
    simp only [mem_inter_iff, mem_Iic]
    constructor
    · rintro ⟨hz, hzt⟩
      exact ⟨hz, hzt.trans hs.1⟩
    · rintro ⟨hz, hzs⟩
      refine ⟨hz, ?_⟩
      by_contra hzt
      push Not at hzt
      exact hsub ⟨by linarith, by linarith [hs.2]⟩ hz

include h1 in
theorem continuousWithinAt_firstAfter {t : ℝ} (ht : t ≤ 1) :
    ContinuousWithinAt (firstAfter m) (Iic t) t := by
  by_cases htm : t ∈ m
  · have hrt : firstAfter m t = t :=
      le_antisymm (firstAfter_le htm le_rfl) (firstAfter_mem hmc h1 ht).2
    rw [ContinuousWithinAt, hrt]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) tendsto_const_nhds ?_ ?_
    · exact eventually_nhdsWithin_of_forall fun s (hs : s ≤ t) =>
        (firstAfter_mem hmc h1 (hs.trans ht)).2
    · exact eventually_nhdsWithin_of_forall fun s (hs : s ≤ t) =>
        firstAfter_le htm hs
  · obtain ⟨l, u, ⟨hlt, htu⟩, hsub⟩ :=
      mem_nhds_iff_exists_Ioo_subset.1 (hmc.isOpen_compl.mem_nhds htm)
    refine tendsto_const_nhds.congr' (Filter.mem_of_superset (Ioc_mem_nhdsLE hlt) ?_)
    intro s hs
    show firstAfter m t = firstAfter m s
    unfold firstAfter
    congr 1
    ext z
    simp only [mem_inter_iff, mem_Ici]
    constructor
    · rintro ⟨hz, hzt⟩
      exact ⟨hz, hs.2.trans hzt⟩
    · rintro ⟨hz, hzs⟩
      refine ⟨hz, ?_⟩
      by_contra hzt
      push Not at hzt
      exact hsub ⟨by linarith [hs.1], by linarith⟩ hz

end Collapse

omit [T2Space X] in
/-- The collapsed path `t ↦ g (lastBefore m t)` on `[0,1]`. -/
theorem collapse_properties {g : ℝ → X} (hg : Continuous g) {m : Set ℝ} (hm : Admissible g m)
    (hmin : ∀ S, Admissible g S → S ⊆ m → m ⊆ S) :
    Continuous (fun t : I => g (lastBefore m t)) ∧
      (∀ x w y : I, x ≤ w → w ≤ y → g (lastBefore m x) = g (lastBefore m y) →
        g (lastBefore m w) = g (lastBefore m x)) ∧
      g (lastBefore m 0) = g 0 ∧ g (lastBefore m 1) = g 1 := by
  obtain ⟨hmc, hm01, h0, h1, hgap⟩ := hm
  have hmem : ∀ t : I, lastBefore m t ∈ m ∩ Iic (t : ℝ) := fun t =>
    lastBefore_mem hmc h0 t.2.1
  have key : ∀ t ∈ Icc (0 : ℝ) 1, g (lastBefore m t) = g (firstAfter m t) := by
    intro t ht
    have hr := lastBefore_mem hmc h0 ht.1
    have hr' := firstAfter_mem hmc h1 ht.2
    rcases eq_or_lt_of_le ((mem_Iic.1 hr.2).trans (mem_Ici.1 hr'.2)) with h | h
    · rw [h]
    · refine hgap _ hr.1 _ hr'.1 h fun z hz => ?_
      rcases le_total z t with hzt | hzt
      · exact Or.inl (le_lastBefore hz hzt)
      · exact Or.inr (firstAfter_le hz hzt)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcont : ContinuousOn (fun t => g (lastBefore m t)) (Icc 0 1) := by
      intro t ht
      rw [continuousWithinAt_iff_continuous_left_right]
      constructor
      · have := (hg.continuousAt (x := firstAfter m t)).comp_continuousWithinAt
          (continuousWithinAt_firstAfter hmc h1 ht.2)
        exact (this.mono inter_subset_right).congr (fun s hs => key s hs.1) (key t ht)
      · exact ((hg.continuousAt).comp_continuousWithinAt
          (continuousWithinAt_lastBefore hmc h0 ht.1)).mono inter_subset_right
    exact hcont.domRestrict
  · intro x w y hxw hwy he
    have hrx := hmem x
    have hry := hmem y
    have hrw := hmem w
    have hxw' : lastBefore m x ≤ lastBefore m w := le_lastBefore hrx.1 (hrx.2.trans hxw)
    have hwy' : lastBefore m w ≤ lastBefore m y := le_lastBefore hrw.1 (hrw.2.trans hwy)
    rcases eq_or_lt_of_le (hxw'.trans hwy') with h | h
    · rw [le_antisymm hxw' (h ▸ hwy')]
    · rcases gap_of_minimal ⟨hmc, hm01, h0, h1, hgap⟩ hmin hrx.1 hry.1 h he _ hrw.1 with
        h' | h'
      · rw [le_antisymm h' hxw']
      · rw [le_antisymm hwy' h', he]
  · congr 1
    exact le_antisymm (lastBefore_mem hmc h0 le_rfl).2 (le_lastBefore h0 le_rfl)
  · congr 1
    exact le_antisymm (lastBefore_mem hmc h0 zero_le_one).2 (le_lastBefore h1 le_rfl)

end ArcAux

open ArcAux in
/-- `fact:tietze-arc`: in a Hausdorff space, the image of a path from `a` to `b ≠ a` contains a
simple arc from `a` to `b`. -/
theorem exists_arc_in_path' {E : Type*} [TopologicalSpace E] [T2Space E] {a b : E}
    (g : Path a b) (hab : a ≠ b) : ∃ γ ⊆ range g, IsArc γ a b := by
  obtain ⟨m, hm, hmin⟩ := exists_minimal_admissible g.extend g.continuous_extend
  obtain ⟨hf, hconv, hf0, hf1⟩ := collapse_properties g.continuous_extend hm hmin
  set f : I → E := fun t => g.extend (lastBefore m t) with hfdef
  rw [Path.extend_zero] at hf0
  rw [Path.extend_one] at hf1
  replace hf0 : f 0 = a := by
    show g.extend (lastBefore m ((0 : I) : ℝ)) = a
    rw [Set.Icc.coe_zero]; exact hf0
  replace hf1 : f 1 = b := by
    show g.extend (lastBefore m ((1 : I) : ℝ)) = b
    rw [Set.Icc.coe_one]; exact hf1
  have hfg : range f ⊆ range g := by
    rw [← Path.extend_range]
    rintro _ ⟨t, rfl⟩
    exact ⟨_, rfl⟩
  obtain ⟨h, hh, hmono, hfh⟩ := exists_separating_monotone f hf hconv
  obtain ⟨q, hq, hqr⟩ := exists_injective_path_of_monotone f hf h hh hmono hfh
    (by rw [hf0, hf1]; exact hab)
  exact ⟨range q, hqr.trans hfg, q.cast hf0.symm hf1.symm, hq, rfl⟩

end TJK
end

/- Module TJK.Plane.JordanCrosscut -/
section
/-!
# The crosscut theorem (`fact:crosscut`), towards a proof

Goal: `crosscut_theorem'`, with exactly the statement of `TJK.crosscut_theorem` in
`TJK/Plane/Basic.lean`. This file must not import `TJK.Plane.Basic` (Basic will import it), so it
uses local copies `expI'`, `circleArc'` of `TJK.expI`, `TJK.circleArc` with *identical* bodies;
the two statements are therefore definitionally equal and Basic can close
`crosscut_theorem` by `exact JordanCrosscut.crosscut_theorem' hℓ hℓ' hσ hσD`.

## Route: Eilenberg's criterion via continuous logarithms

Everything is phrased with `HasLogOn g K` ("`g` has a continuous logarithm on `K`"); no winding
numbers, no homology, no Brouwer. The only deep Mathlib input is homotopy lifting for the covering
map `exp : ℂ → ℂ \ {0}` (`IsCoveringMap.liftHomotopy`, `Complex.isCoveringMap_exp`) and continuous
logarithms on simply connected open sets (`Complex.exists_continuousOn_eqOn_exp_comp`).

Analytic core (§1):
* `HasLogOn.of_homotopy`: logarithms persist along homotopies through nonvanishing maps;
* `not_hasLogOn_sub_sphere`: `w ↦ w - c` has no logarithm on a circle around `c`;
* `admitsLogs_of_isArc`: every nonvanishing continuous function on an arc has a logarithm;
* `HasLogOn.union_of_inter_eq_singleton`: gluing;
* `mem_connectedComponentIn_of_hasLogOn` (Eilenberg): if `(w - z)/(w - z')` has a logarithm on a
  compact `K`, then `z, z'` lie in the same component of `Kᶜ` (Tietze + global logarithm on `ℂ`).

Topological consequences (§2): an arc does not separate the plane; `𝔻` minus two disjoint arcs,
each ending on `C`, is connected.

The crosscut (§3), with `a = e^{iθ}`, `b = e^{i(θ+ℓ)}`, `Aᵢ` the closed and `Aᵢ°` the open arcs:
* (Q) all points of `𝔻` near `A₁°` lie in one component `W₁` of `𝔻 \ σ`; similarly `W₂` for `A₂°`;
* (P1) every component of `𝔻 \ σ` has a point of `C \ {a, b}` in its closure (otherwise it would
  be clopen in `ℂ \ σ`, which is connected) — so every component is `W₁` or `W₂`;
* (P3) `W₁ ≠ W₂`: otherwise a point `z ∈ W₁` and a point `z'` outside `𝔻̄` would be joined in
  `ℂ \ (σ ∪ A₁)` and in `ℂ \ (σ ∪ A₂)`, so `(w - z)/(w - z')` would have logarithms on both, which
  glue along the connected `σ` to a logarithm on `C`: impossible as `|z| < 1 < |z'|`;
* (P4) `σ ⊆ closure Wᵢ`: if `p ∈ σ°` were not in `closure W₁`, removing a small open subarc
  around `p` from `σ` leaves two arcs `β₁ ∋ a`, `β₂ ∋ b`; `W₁` would be clopen in the connected set
  `𝔻 \ (β₁ ∪ β₂)`, hence contain `W₂`;
* the frontier description then follows (`frontier_component_eq`).
-/

namespace TJK

namespace JordanCrosscut

open _root_.Set Filter Topology Metric Function Complex

open scoped Real

/-- Local copy of `TJK.expI` (identical body). -/
noncomputable def expI' (t : ℝ) : ℂ := Complex.exp (t * I)

/-- Local copy of `TJK.circleArc` (identical body). -/
def circleArc' (θ ℓ : ℝ) : Set ℂ := expI' '' Icc θ (θ + ℓ)

/-- Local copy of `TJK.circleArcOpen` (identical body). -/
def circleArcOpen' (θ ℓ : ℝ) : Set ℂ := expI' '' Ioo θ (θ + ℓ)

/-! ## §0. Small facts on arcs and on the circle -/

section Basics

theorem arc_left_mem {γ : Set ℂ} {a b : ℂ} (h : IsArc γ a b) : a ∈ γ := by
  obtain ⟨p, -, rfl⟩ := h; exact ⟨0, p.source⟩

theorem arc_right_mem {γ : Set ℂ} {a b : ℂ} (h : IsArc γ a b) : b ∈ γ := by
  obtain ⟨p, -, rfl⟩ := h; exact ⟨1, p.target⟩

theorem arc_isCompact {γ : Set ℂ} {a b : ℂ} (h : IsArc γ a b) : IsCompact γ := by
  obtain ⟨p, -, rfl⟩ := h; exact isCompact_range p.continuous

theorem expI'_mem_circle (t : ℝ) : expI' t ∈ circle := by
  rw [mem_sphere_zero_iff_norm, expI', Complex.norm_exp_ofReal_mul_I]

theorem circleArc'_subset_circle (θ ℓ : ℝ) : circleArc' θ ℓ ⊆ circle := by
  rintro _ ⟨t, -, rfl⟩; exact expI'_mem_circle t

theorem circleArcOpen'_subset (θ ℓ : ℝ) : circleArcOpen' θ ℓ ⊆ circleArc' θ ℓ :=
  image_mono Ioo_subset_Icc_self

theorem expI'_add_two_pi (t : ℝ) : expI' (t + 2 * π) = expI' t := by
  rw [expI', expI', show ((t + 2 * π : ℝ) : ℂ) * I = t * I + 2 * π * I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem expI'_eq_expI' {s t : ℝ} (h : expI' s = expI' t) : ∃ n : ℤ, s = t + n * (2 * π) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simpa using this

theorem expI'_add_int_mul (t : ℝ) (k : ℤ) : expI' (t + k * (2 * π)) = expI' t := by
  rw [expI', expI', show ((t + k * (2 * π) : ℝ) : ℂ) * I = t * I + k * (2 * π * I) by
    push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem exists_expI'_Ico (θ : ℝ) {w : ℂ} (hw : w ∈ circle) :
    ∃ t ∈ Ico θ (θ + 2 * π), expI' t = w := by
  have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
  have harg : expI' (arg w) = w := by
    have := Complex.norm_mul_exp_arg_mul_I w
    rwa [hw1, ofReal_one, one_mul] at this
  have hk := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos θ (arg w)
  rw [zsmul_eq_mul] at hk
  refine ⟨toIcoMod Real.two_pi_pos θ (arg w), toIcoMod_mem_Ico _ _ _, ?_⟩
  calc expI' (toIcoMod Real.two_pi_pos θ (arg w))
      = expI' (toIcoMod Real.two_pi_pos θ (arg w) +
          (toIcoDiv Real.two_pi_pos θ (arg w) : ℝ) * (2 * π)) := (expI'_add_int_mul _ _).symm
    _ = expI' (arg w) := by rw [hk]
    _ = w := harg

/-- The endpoints of an open arc of length `≤ 2π` are not on it. -/
theorem endpoints_not_mem_circleArcOpen' {θ ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ ≤ 2 * π) :
    expI' θ ∉ circleArcOpen' θ ℓ ∧ expI' (θ + ℓ) ∉ circleArcOpen' θ ℓ := by
  have key : ∀ u, (u = θ ∨ u = θ + ℓ) → expI' u ∉ circleArcOpen' θ ℓ := by
    rintro u hu ⟨t, ht, htu⟩
    obtain ⟨n, hn⟩ := expI'_eq_expI' htu
    have hπ := Real.pi_pos
    rcases hu with rfl | rfl
    · have h1 : (0 : ℝ) < n * (2 * π) := by linarith [ht.1]
      have h2 : (n : ℝ) * (2 * π) < 2 * π := by linarith [ht.2]
      have h1' : (0 : ℝ) < n := by nlinarith
      have h2' : (n : ℝ) < 1 := by nlinarith
      have : (0 : ℤ) < n := by exact_mod_cast h1'
      have : n < (1 : ℤ) := by exact_mod_cast h2'
      omega
    · have h1 : (-2 * π : ℝ) < n * (2 * π) := by linarith [ht.1]
      have h2 : (n : ℝ) * (2 * π) < 0 := by linarith [ht.2]
      have h1' : (-1 : ℝ) < n := by nlinarith
      have h2' : (n : ℝ) < 0 := by nlinarith
      have : (-1 : ℤ) < n := by exact_mod_cast h1'
      have : n < (0 : ℤ) := by exact_mod_cast h2'
      omega
  exact ⟨key θ (Or.inl rfl), key (θ + ℓ) (Or.inr rfl)⟩

/-- `C \ {a, b} ⊆ A₁° ∪ A₂°`. -/
theorem circle_diff_subset {θ ℓ : ℝ} (_hℓ : 0 < ℓ) (_hℓ' : ℓ < 2 * π) :
    circle \ {expI' θ, expI' (θ + ℓ)} ⊆
      circleArcOpen' θ ℓ ∪ circleArcOpen' (θ + ℓ) (2 * π - ℓ) := by
  rintro w ⟨hw, hwab⟩
  obtain ⟨t, ht, rfl⟩ := exists_expI'_Ico θ hw
  rcases ht.1.eq_or_lt with h | h
  · exact absurd (by rw [← h]; exact Or.inl rfl) hwab
  rcases lt_trichotomy t (θ + ℓ) with h' | h' | h'
  · exact Or.inl ⟨t, ⟨h, h'⟩, rfl⟩
  · exact absurd (by rw [h']; exact Or.inr rfl) hwab
  · exact Or.inr ⟨t, ⟨h', by linarith [ht.2]⟩, rfl⟩

/-- A closed arc is in the closure of the open one. -/
theorem circleArc'_subset_closure {θ ℓ : ℝ} (hℓ : 0 < ℓ) :
    circleArc' θ ℓ ⊆ closure (circleArcOpen' θ ℓ) := by
  have hc : Continuous expI' := by unfold expI'; fun_prop
  rw [circleArc', circleArcOpen', ← closure_Ioo (by linarith : θ ≠ θ + ℓ)]
  exact image_closure_subset_closure_image hc

/-- A point of `C` is a limit of points of `𝔻` in any ball around it. -/
theorem mem_closure_ball_inter_disc {p : ℂ} (hp : p ∈ circle) {r : ℝ} (hr : 0 < r) :
    p ∈ closure (ball p r ∩ disc) := by
  have hp1 : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 hp
  rw [Metric.mem_closure_iff]
  intro ε hε
  set δ : ℝ := min ε (min r 1) / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδε : δ < ε := by
    have := min_le_left ε (min r 1); linarith
  have hδr : δ < r := by
    have := min_le_left r 1; have := min_le_right ε (min r 1); linarith
  have hδ1 : δ < 1 := by
    have := min_le_right r 1; have := min_le_right ε (min r 1); linarith
  have hdist : dist p ((1 - δ : ℝ) • p) = δ := by
    rw [dist_eq_norm, show p - (1 - δ : ℝ) • p = (δ : ℝ) • p by
      rw [sub_smul, one_smul]; abel, norm_smul, hp1, mul_one, Real.norm_of_nonneg hδ0.le]
  refine ⟨(1 - δ : ℝ) • p, ⟨?_, ?_⟩, by rw [hdist]; exact hδε⟩
  · rw [mem_ball, dist_comm, hdist]; exact hδr
  · rw [mem_ball_zero_iff, norm_smul, hp1, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith

end Basics

/-! ## §1. Continuous logarithms -/

section Log

/-- `g` has a continuous logarithm on `K`. -/
def HasLogOn (g : ℂ → ℂ) (K : Set ℂ) : Prop :=
  ∃ f : ℂ → ℂ, ContinuousOn f K ∧ ∀ w ∈ K, exp (f w) = g w

/-- Every continuous nonvanishing function on `K` has a continuous logarithm on `K`. -/
def AdmitsLogs (K : Set ℂ) : Prop :=
  ∀ g : ℂ → ℂ, ContinuousOn g K → (∀ w ∈ K, g w ≠ 0) → HasLogOn g K

theorem HasLogOn.mono {g : ℂ → ℂ} {K L : Set ℂ} (h : HasLogOn g K) (hLK : L ⊆ K) :
    HasLogOn g L := by
  obtain ⟨f, hf, hfg⟩ := h
  exact ⟨f, hf.mono hLK, fun w hw => hfg w (hLK hw)⟩

theorem HasLogOn.congr {g g' : ℂ → ℂ} {K : Set ℂ} (h : HasLogOn g K) (hgg' : EqOn g g' K) :
    HasLogOn g' K := by
  obtain ⟨f, hf, hfg⟩ := h
  exact ⟨f, hf, fun w hw => (hfg w hw).trans (hgg' hw)⟩

theorem HasLogOn.mul {g h : ℂ → ℂ} {K : Set ℂ} (hg : HasLogOn g K) (hh : HasLogOn h K) :
    HasLogOn (fun w => g w * h w) K := by
  obtain ⟨f, hf, hfg⟩ := hg
  obtain ⟨k, hk, hkh⟩ := hh
  exact ⟨fun w => f w + k w, hf.add hk, fun w hw => by rw [exp_add, hfg w hw, hkh w hw]⟩

theorem HasLogOn.inv {g : ℂ → ℂ} {K : Set ℂ} (hg : HasLogOn g K) :
    HasLogOn (fun w => (g w)⁻¹) K := by
  obtain ⟨f, hf, hfg⟩ := hg
  exact ⟨fun w => -f w, hf.neg, fun w hw => by rw [exp_neg, hfg w hw]⟩

theorem hasLogOn_const {c : ℂ} (hc : c ≠ 0) (K : Set ℂ) : HasLogOn (fun _ => c) K :=
  ⟨fun _ => log c, continuousOn_const, fun _ _ => exp_log hc⟩

theorem hasLogOn_of_mem_slitPlane {g : ℂ → ℂ} {K : Set ℂ} (hg : ContinuousOn g K)
    (hK : ∀ w ∈ K, g w ∈ slitPlane) : HasLogOn g K :=
  ⟨fun w => log (g w), hg.clog hK, fun w hw => exp_log (slitPlane_ne_zero (hK w hw))⟩

/-- Homotopy lifting through `exp`: a logarithm of `H 0` on `K` deforms to one of `H 1` along a
homotopy through nonvanishing maps. Proof: `IsCoveringMap.liftHomotopy` for
`Complex.isCoveringMap_exp`, with `A = K` (subtype), then extend the lift at time `1` by `0` off
`K` (`continuousOn_iff_continuous_domRestrict`). -/
theorem HasLogOn.of_homotopy {K : Set ℂ} {H : ℝ → ℂ → ℂ}
    (hH : ContinuousOn (fun x : ℝ × ℂ => H x.1 x.2) (Icc 0 1 ×ˢ K))
    (hH0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ K, H s w ≠ 0) (h0 : HasLogOn (H 0) K) :
    HasLogOn (H 1) K := by
  classical
  obtain ⟨f, hf, hfg⟩ := h0
  have hc : Continuous fun x : unitInterval × K => ((x.1 : ℝ), (x.2 : ℂ)) := by fun_prop
  let Hc : C(unitInterval × K, {z : ℂ // z ≠ 0}) :=
    ⟨fun x => ⟨H x.1 x.2, hH0 x.1 x.1.2 x.2 x.2.2⟩,
      (hH.comp_continuous hc fun x => ⟨x.1.2, x.2.2⟩).subtype_mk _⟩
  let f0 : C(K, ℂ) := ⟨K.domRestrict f, (continuousOn_iff_continuous_domRestrict).1 hf⟩
  have H_0 : ∀ a, Hc (0, a) = (fun z : ℂ ↦ (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) (f0 a) := by
    intro a; ext; exact (hfg a a.2).symm
  set L := isCoveringMap_exp.liftHomotopy Hc f0 H_0
  have hL := isCoveringMap_exp.liftHomotopy_lifts Hc f0 H_0
  refine ⟨fun w => if h : w ∈ K then L (1, ⟨w, h⟩) else 0, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : K.domRestrict (fun w => if h : w ∈ K then L (1, ⟨w, h⟩) else 0) =
        fun a => L (1, a) := by
      ext a; simp only [Set.domRestrict_apply, dif_pos a.2]
    rw [this]; fun_prop
  · intro w hw
    have := congrArg Subtype.val (congrFun hL (1, ⟨w, hw⟩))
    simp only [dif_pos hw]
    exact this

/-- A continuous function with `exp ∘ h = 1` on a preconnected set is constant there (its values
lie in the discrete group `2πiℤ`). -/
theorem eq_of_exp_eq_one {α : Type*} [TopologicalSpace α] {S : Set α} (hS : IsPreconnected S)
    {h : α → ℂ} (hc : ContinuousOn h S) (h1 : ∀ x ∈ S, exp (h x) = 1) {x y : α} (hx : x ∈ S)
    (hy : y ∈ S) : h x = h y := by
  refine hS.constant_of_mapsTo (T := (AddSubgroup.zmultiples (2 * π * I) : Set ℂ))
    (isDiscrete_iff_discreteTopology.2 (NormedSpace.discreteTopology_zmultiples _)) hc
    (fun x hx => ?_) hx hy
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 (h1 x hx)
  exact ⟨n, by simp only [hn, zsmul_eq_mul]⟩

/-- `w ↦ w - c` has no continuous logarithm on a circle centred at `c`. Proof: with
`g(t) = f(c + r e^{it}) - log r - it`, `exp ∘ g = 1`, so `g` is constant on `[0, 2π]` (connected,
values in `2πiℤ`), but `g(2π) = g(0) - 2πi`. -/
theorem not_hasLogOn_sub_sphere (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ¬ HasLogOn (fun w => w - c) (sphere c r) := by
  rintro ⟨f, hf, hfg⟩
  set γ : ℝ → ℂ := fun t => c + r * exp (t * I)
  have hγ : Continuous γ := by fun_prop
  have hγS : ∀ t, γ t ∈ sphere c r := fun t => by
    rw [mem_sphere_iff_norm, show γ t - c = r * exp (t * I) by simp [γ], norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have key := eq_of_exp_eq_one isPreconnected_univ
    (h := fun t : ℝ => f (γ t) - (t * I + log r))
    ((hf.comp_continuous hγ hγS).sub (by fun_prop)).continuousOn
    (fun t _ => by
      rw [exp_sub, hfg _ (hγS t), exp_add, exp_log hr0]
      simp only [γ, add_sub_cancel_left]
      field_simp)
    (mem_univ 0) (mem_univ (2 * π))
  have hγ2 : γ (2 * π) = γ 0 := by
    simp only [γ]; congr 2
    rw [show ((2 * π : ℝ) : ℂ) * I = 2 * π * I by push_cast; ring, exp_two_pi_mul_I]; simp
  simp only [hγ2] at key
  have : ((2 * π : ℝ) : ℂ) * I = 0 := by
    push_cast at key ⊢
    linear_combination key
  simp [Real.pi_ne_zero, I_ne_zero] at this

/-- Same for the image of a compact interval under a map continuous and injective on it (the
subarcs of an arc used in (P4)). Proof: `γ` is a homeomorphism of `[s, t]` onto its image
(compact to Hausdorff); contract along `H u w = g (γ (s + u (γ⁻¹ w - s)))` and apply
`HasLogOn.of_homotopy` from the constant `g (γ s)`. -/
theorem admitsLogs_image_Icc {γ : ℝ → ℂ} {s t : ℝ} (hγ : ContinuousOn γ (Icc s t))
    (hinj : InjOn γ (Icc s t)) : AdmitsLogs (γ '' Icc s t) := by
  classical
  intro g hg hg0
  set K := γ '' Icc s t
  rcases (Icc s t).eq_empty_or_nonempty with he | ⟨s₀, hs₀⟩
  · rw [show K = ∅ by simp [K, he]]
    exact ⟨fun _ => 0, continuousOn_empty _, fun w hw => hw.elim⟩
  have hst : s ≤ t := hs₀.1.trans hs₀.2
  -- the inverse of `γ` on `K` is continuous (compact to Hausdorff)
  have : CompactSpace (Icc s t) := isCompact_iff_compactSpace.1 isCompact_Icc
  let e : Icc s t → K := fun x => ⟨γ x, mem_image_of_mem _ x.2⟩
  have he_cont : Continuous e :=
    ((continuousOn_iff_continuous_domRestrict.1 hγ)).subtype_mk _
  have he_bij : Bijective e := by
    refine ⟨fun x y hxy => Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val hxy)), ?_⟩
    rintro ⟨w, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  set E := Equiv.ofBijective e he_bij
  have hE : Continuous E.symm := he_cont.continuous_symm_of_equiv_compact_to_t2 (f := E)
  set ψ : ℂ → ℝ := fun w => if h : w ∈ K then (E.symm ⟨w, h⟩ : ℝ) else s
  have hψK : ∀ w ∈ K, ψ w ∈ Icc s t := fun w hw => by
    simp only [ψ, dif_pos hw]; exact (E.symm ⟨w, hw⟩).2
  have hγψ : ∀ w ∈ K, γ (ψ w) = w := fun w hw => by
    simp only [ψ, dif_pos hw]
    exact congrArg Subtype.val (E.apply_symm_apply ⟨w, hw⟩)
  have hψ : ContinuousOn ψ K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : K.domRestrict ψ = fun w => (E.symm w : ℝ) := by
      ext w; simp only [Set.domRestrict_apply, ψ, dif_pos w.2]
    rw [this]; fun_prop
  -- contract `K` onto `γ s` along `γ`
  set H : ℝ → ℂ → ℂ := fun u w => g (γ (s + u * (ψ w - s)))
  have hmem : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ K, s + x.1 * (ψ x.2 - s) ∈ Icc s t := by
    rintro ⟨u, w⟩ ⟨hu, hw⟩
    have h1 := hψK w hw
    have h2 : 0 ≤ u * (ψ w - s) := mul_nonneg hu.1 (by linarith [h1.1])
    have h3 : u * (ψ w - s) ≤ 1 * (ψ w - s) :=
      mul_le_mul_of_nonneg_right hu.2 (by linarith [h1.1])
    constructor <;> simp only at h2 h3 ⊢ <;> linarith [h1.2]
  have hH : ContinuousOn (fun x : ℝ × ℂ => H x.1 x.2) (Icc 0 1 ×ˢ K) := by
    have hlin : ContinuousOn (fun x : ℝ × ℂ => s + x.1 * (ψ x.2 - s)) (Icc 0 1 ×ˢ K) :=
      continuousOn_const.add (continuousOn_fst.mul
        ((hψ.comp continuousOn_snd fun x hx => hx.2).sub continuousOn_const))
    exact hg.comp (hγ.comp hlin hmem) fun x hx => mem_image_of_mem _ (hmem x hx)
  have hH0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ K, H u w ≠ 0 := fun u hu w hw =>
    hg0 _ (mem_image_of_mem _ (hmem (u, w) ⟨hu, hw⟩))
  have hstart : HasLogOn (H 0) K := by
    refine (hasLogOn_const (c := g (γ s)) (hg0 _ (mem_image_of_mem _ ⟨le_rfl, hst⟩)) K).congr ?_
    intro w _; simp [H]
  refine (HasLogOn.of_homotopy hH hH0 hstart).congr fun w hw => ?_
  simp only [H, one_mul, add_sub_cancel, hγψ w hw]

/-- Every continuous nonvanishing function on an arc has a continuous logarithm. Proof: the
parametrization `p.extend` is continuous and injective on `[0, 1]`; apply
`admitsLogs_image_Icc`. -/
theorem admitsLogs_of_isArc {σ : Set ℂ} {a b : ℂ} (hσ : IsArc σ a b) : AdmitsLogs σ := by
  obtain ⟨p, hinj, rfl⟩ := hσ
  rw [← p.image_extend_of_subset subset_rfl]
  refine admitsLogs_image_Icc p.continuous_extend.continuousOn fun x hx y hy hxy => ?_
  rw [Path.extend_apply _ hx, Path.extend_apply _ hy] at hxy
  exact congrArg Subtype.val (hinj hxy)

/-- Gluing logarithms across a single common point. -/
theorem HasLogOn.union_of_inter_eq_singleton {g : ℂ → ℂ} {K L : Set ℂ} {p : ℂ}
    (hK : IsClosed K) (hL : IsClosed L) (hKL : K ∩ L = {p}) (h₁ : HasLogOn g K)
    (h₂ : HasLogOn g L) : HasLogOn g (K ∪ L) := by
  classical
  obtain ⟨f₁, hf₁, hfg₁⟩ := h₁
  obtain ⟨f₂, hf₂, hfg₂⟩ := h₂
  have hpK : p ∈ K := (hKL.symm ▸ mem_singleton p : p ∈ K ∩ L).1
  have hpL : p ∈ L := (hKL.symm ▸ mem_singleton p : p ∈ K ∩ L).2
  set c := f₁ p - f₂ p
  have hc : exp c = 1 := by
    have h0 : g p ≠ 0 := by rw [← hfg₁ p hpK]; exact exp_ne_zero _
    rw [exp_sub, hfg₁ p hpK, hfg₂ p hpL, div_self h0]
  set F : ℂ → ℂ := fun w => if w ∈ K then f₁ w else f₂ w + c
  have hFK : EqOn F f₁ K := fun w hw => by simp [F, hw]
  have hFL : EqOn F (fun w => f₂ w + c) L := by
    intro w hw
    by_cases hwK : w ∈ K
    · have : w = p := by
        have : w ∈ K ∩ L := ⟨hwK, hw⟩
        rwa [hKL, mem_singleton_iff] at this
      subst this; simp [F, hwK, c]
    · simp [F, hwK]
  refine ⟨F, ?_, ?_⟩
  · exact ContinuousOn.union_of_isClosed (hf₁.congr hFK)
      ((hf₂.add continuousOn_const).congr hFL) hK hL
  · rintro w (hw | hw)
    · rw [hFK hw, hfg₁ w hw]
    · rw [hFL hw, exp_add, hc, mul_one, hfg₂ w hw]

/-- Two logarithms of the same function on a preconnected set differ by a constant (values in
`2πiℤ`, `eq_of_exp_eq_one`). -/
theorem HasLogOn.sub_eq_const {g f₁ f₂ : ℂ → ℂ} {S : Set ℂ} (hS : IsPreconnected S)
    (hf₁ : ContinuousOn f₁ S) (hf₂ : ContinuousOn f₂ S)
    (h₁ : ∀ w ∈ S, exp (f₁ w) = g w) (h₂ : ∀ w ∈ S, exp (f₂ w) = g w) {x y : ℂ}
    (hx : x ∈ S) (hy : y ∈ S) : f₁ x - f₂ x = f₁ y - f₂ y := by
  refine eq_of_exp_eq_one hS (h := fun w => f₁ w - f₂ w) (hf₁.sub hf₂) (fun w hw => ?_) hx hy
  have h0 : g w ≠ 0 := by rw [← h₁ w hw]; exact exp_ne_zero _
  rw [exp_sub, h₁ w hw, h₂ w hw, div_self h0]

/-- A path in `Kᶜ` from `z'` to `z` gives a logarithm of `(w - z)/(w - z')` on `K`
(`HasLogOn.of_homotopy` with `H s w = (w - γ s)/(w - z')`, starting from the constant `1`). -/
theorem hasLogOn_div_of_joinedIn {K : Set ℂ} {z z' : ℂ} (h : JoinedIn Kᶜ z' z) :
    HasLogOn (fun w => (w - z) / (w - z')) K := by
  set γ := h.somePath
  have hγK : ∀ u ∈ Icc (0 : ℝ) 1, γ.extend u ∉ K := fun u hu => by
    rw [Path.extend_apply _ hu]; exact h.somePath_mem _
  have hz'K : z' ∉ K := by simpa using hγK 0 ⟨le_rfl, zero_le_one⟩
  have hne : ∀ w ∈ K, w - z' ≠ 0 := fun w hw => sub_ne_zero.2 fun h => hz'K (h ▸ hw)
  set H : ℝ → ℂ → ℂ := fun u w => (w - γ.extend u) / (w - z')
  have hH : ContinuousOn (fun x : ℝ × ℂ => H x.1 x.2) (Icc 0 1 ×ˢ K) := by
    refine ContinuousOn.div (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) fun x hx => hne x.2 hx.2
  have hH0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ K, H u w ≠ 0 := fun u hu w hw =>
    div_ne_zero (sub_ne_zero.2 fun h => hγK u hu (h ▸ hw)) (hne w hw)
  have hstart : HasLogOn (H 0) K :=
    (hasLogOn_const one_ne_zero K).congr fun w hw => by
      simp only [H, Path.extend_zero, div_self (hne w hw)]
  exact (HasLogOn.of_homotopy hH hH0 hstart).congr fun w _ => by simp [H]

/-- Eilenberg's criterion when the component `U` of `z` in `Kᶜ` is bounded. If `z' ∉ U`, glue
`exp F · (w - z')` on `U` (`F` a Tietze extension of the logarithm) with `w - z` off `U`; they
agree on `frontier U ⊆ K`. The result is continuous and nonvanishing on `ℂ`, so (contracting `ℂ`
to `z`) it has a logarithm on a large circle around `z`, where it equals `w - z`. -/
theorem mem_connectedComponentIn_of_hasLogOn_aux {K : Set ℂ} (hK : IsCompact K) {z z' : ℂ}
    (hz : z ∉ K) (hz' : z' ∉ K) (h : HasLogOn (fun w => (w - z) / (w - z')) K) {R : ℝ}
    (hR : connectedComponentIn Kᶜ z ⊆ closedBall 0 R) :
    z' ∈ connectedComponentIn Kᶜ z := by
  classical
  by_contra hz'U
  set U := connectedComponentIn Kᶜ z with hUdef
  have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have hUo : IsOpen U := hKo.connectedComponentIn
  obtain ⟨f, hf, hfg⟩ := h
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq hK.isClosed
    (⟨K.domRestrict f, hf.domRestrict⟩ : C(K, ℂ))
  have hFK : ∀ w ∈ K, F w = f w := fun w hw => by
    have := congrArg (fun g : C(K, ℂ) => g ⟨w, hw⟩) hF
    exact this
  have hfr : frontier U ⊆ K := by
    intro a ha
    by_contra haK
    rw [hUo.frontier_eq] at ha
    obtain ⟨x, hx1, hx2⟩ := mem_closure_iff.1 ha.1 _ hKo.connectedComponentIn
      (mem_connectedComponentIn (F := Kᶜ) haK)
    apply ha.2
    rw [hUdef, connectedComponentIn_eq hx2, ← connectedComponentIn_eq hx1]
    exact mem_connectedComponentIn haK
  set φ : ℂ → ℂ := fun w => if w ∈ U then exp (F w) * (w - z') else w - z
  have hφ : Continuous φ := by
    refine Continuous.if (fun a ha => ?_) (by fun_prop) (by fun_prop)
    have haK : a ∈ K := hfr ha
    rw [hFK a haK, hfg a haK, div_mul_cancel₀ _ (sub_ne_zero.2 fun e : a = z' => hz' (e ▸ haK))]
  have hφ0 : ∀ w, φ w ≠ 0 := by
    intro w
    by_cases hw : w ∈ U
    · simp only [φ, if_pos hw]
      exact mul_ne_zero (exp_ne_zero _) (sub_ne_zero.2 fun e => hz'U (e ▸ hw))
    · simp only [φ, if_neg hw]
      exact sub_ne_zero.2 fun e => hw (e ▸ mem_connectedComponentIn (F := Kᶜ) hz)
  set r : ℝ := |R| + ‖z‖ + 1
  have hr : 0 < r := by positivity
  have hsph : ∀ w ∈ sphere z r, w ∉ U := fun w hw hwU => by
    have h1 := mem_closedBall_zero_iff.1 (hR hwU)
    have h2 := mem_sphere_iff_norm.1 hw
    have h3 := norm_sub_le w z
    linarith [le_abs_self R]
  set H : ℝ → ℂ → ℂ := fun s w => φ (z + s * (w - z))
  have hlog := HasLogOn.of_homotopy (K := sphere z r) (H := H)
    (Continuous.continuousOn (by fun_prop)) (fun s _ w _ => hφ0 _)
    ((hasLogOn_const (hφ0 z) _).congr fun w _ => by simp [H])
  exact not_hasLogOn_sub_sphere z hr (hlog.congr fun w hw => by
    simp only [H, ofReal_one, one_mul, add_sub_cancel, φ, if_neg (hsph w hw)])

/-- **Eilenberg's criterion** (the hard direction). If `(w - z)/(w - z')` has a continuous
logarithm on the compact set `K`, then `z` and `z'` lie in the same component of `Kᶜ`.

Proof. Let `U` be the component of `z`; suppose `z' ∉ U`. WLOG `U` is bounded (at most one
component of `Kᶜ` is unbounded, since `ℂ \ closedBall 0 R` is connected; otherwise swap `z, z'` and
use `-f`). Extend `f` to `F : ℂ → ℂ` by Tietze (`ContinuousMap.exists_restrict_eq`). Put
`φ = exp F · (w - z')` on `closure U` and `φ = w - z` off `U`; they agree on
`frontier U ⊆ K`, so `φ` is continuous, and nonvanishing on `ℂ`. Then `φ = exp h` globally
(`Complex.exists_continuousOn_eqOn_exp_comp` on `univ`), so `w - z` has a logarithm on a large
circle around `z`, contradicting `not_hasLogOn_sub_sphere`. (In Lean: the bounded case is
`mem_connectedComponentIn_of_hasLogOn_aux`, which contracts `ℂ` to `z` instead of taking a global
logarithm; `exp '' {Re > log ρ}` is a preconnected subset of `Kᶜ` containing all `|w| > ρ`.) -/
theorem mem_connectedComponentIn_of_hasLogOn {K : Set ℂ} (hK : IsCompact K) {z z' : ℂ}
    (hz : z ∉ K) (hz' : z' ∉ K) (h : HasLogOn (fun w => (w - z) / (w - z')) K) :
    z' ∈ connectedComponentIn Kᶜ z := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  set ρ : ℝ := |R| + 1
  have hρ : 0 < ρ := by positivity
  -- the outside of a large disc, as a preconnected subset of `Kᶜ`
  set S : Set ℂ := exp '' {x : ℂ | Real.log ρ < x.re}
  have hSc : IsPreconnected S :=
    (convex_halfSpace_re_gt _).isPreconnected.image _ continuous_exp.continuousOn
  have hSK : S ⊆ Kᶜ := by
    rintro _ ⟨x, hx, rfl⟩ hxK
    have h1 := mem_closedBall_zero_iff.1 (hR hxK)
    rw [norm_exp] at h1
    have h2 : Real.exp (Real.log ρ) < Real.exp x.re := Real.exp_lt_exp.2 hx
    rw [Real.exp_log hρ] at h2
    linarith [le_abs_self R]
  have hbig : ∀ w : ℂ, ρ < ‖w‖ → w ∈ S := fun w hw => by
    have hw0 : w ≠ 0 := by rintro rfl; rw [norm_zero] at hw; linarith
    exact ⟨log w, by
      show Real.log ρ < (log w).re
      rw [log_re]; exact Real.log_lt_log hρ hw,
      exp_log hw0⟩
  -- each component of `Kᶜ` is bounded or contains `S`
  have hdich : ∀ y, y ∉ K → connectedComponentIn Kᶜ y ⊆ closedBall 0 ρ ∨
      ∀ w ∈ S, w ∈ connectedComponentIn Kᶜ y := by
    intro y _
    by_cases hsub : connectedComponentIn Kᶜ y ⊆ closedBall 0 ρ
    · exact Or.inl hsub
    · right
      obtain ⟨w, hw, hwρ⟩ := not_subset.1 hsub
      have hwS : w ∈ S := hbig w (by simpa using hwρ)
      intro v hv
      rw [connectedComponentIn_eq hw]
      exact hSc.subset_connectedComponentIn hwS hSK hv
  have hp : ((ρ + 1 : ℝ) : ℂ) ∈ S := hbig _ (by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith)
  rcases hdich z hz with h1 | h1
  · exact mem_connectedComponentIn_of_hasLogOn_aux hK hz hz' h h1
  rcases hdich z' hz' with h2 | h2
  · have := mem_connectedComponentIn_of_hasLogOn_aux hK hz' hz
      (h.inv.congr fun w _ => by simp only [inv_div]) h2
    rw [← connectedComponentIn_eq this]
    exact mem_connectedComponentIn hz'
  · rw [connectedComponentIn_eq (h1 _ hp), ← connectedComponentIn_eq (h2 _ hp)]
    exact mem_connectedComponentIn hz'

/-- If `|z| < 1 < |z'|`, `(w - z)/(w - z')` has no logarithm on `C`. Proof: `w - z'` has one
(`-z'(1 - w/z')`, principal branch), hence so would `w - z`, and then `w` (homotopy
`w - (1 - s) z`), contradicting `not_hasLogOn_sub_sphere 0`. -/
theorem not_hasLogOn_circle_div {z z' : ℂ} (hz : z ∈ disc) (hz' : 1 < ‖z'‖) :
    ¬ HasLogOn (fun w => (w - z) / (w - z')) circle := by
  intro hlog
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hz'0 : z' ≠ 0 := by rintro rfl; norm_num at hz'
  have hz'n : 0 < ‖z'‖ := by linarith
  have hne : ∀ w ∈ circle, w - z' ≠ 0 := fun w hw h => by
    rw [sub_eq_zero] at h
    have := mem_sphere_zero_iff_norm.1 hw
    rw [h] at this; linarith
  -- `w - z'` has a logarithm on `C`: `w - z' = -z' (1 - w/z')`, principal branch
  have hw' : HasLogOn (fun w => w - z') circle := by
    refine ((hasLogOn_const (neg_ne_zero.2 hz'0) circle).mul
      (hasLogOn_of_mem_slitPlane (g := fun w => 1 + -(w / z')) (by fun_prop)
        fun w hw => mem_slitPlane_of_norm_lt_one ?_)).congr fun w _ => ?_
    · rw [norm_neg, norm_div, mem_sphere_zero_iff_norm.1 hw, div_lt_one hz'n]; exact hz'
    · simp only; field_simp; ring
  have hsub : HasLogOn (fun w => w - z) circle :=
    (hlog.mul hw').congr fun w hw => by simp only; exact div_mul_cancel₀ _ (hne w hw)
  -- deform `w - z` to `w` through `w - (1 - u) z`
  set H : ℝ → ℂ → ℂ := fun u w => w - (1 - u) * z
  have hH : ContinuousOn (fun x : ℝ × ℂ => H x.1 x.2) (Icc 0 1 ×ˢ circle) :=
    Continuous.continuousOn (by fun_prop)
  have hH0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ circle, H u w ≠ 0 := fun u hu w hw h => by
    rw [sub_eq_zero] at h
    have h1 := mem_sphere_zero_iff_norm.1 hw
    have h2 : ‖((1 - u : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hu.2])]; linarith [hu.1]
    have h3 : ‖((1 - u : ℝ) : ℂ) * z‖ < 1 := by
      rw [norm_mul]
      calc ‖((1 - u : ℝ) : ℂ)‖ * ‖z‖ ≤ 1 * ‖z‖ :=
            mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hz1
    push_cast at h3
    rw [h] at h1; linarith
  have hend := HasLogOn.of_homotopy hH hH0 (hsub.congr fun w _ => by simp [H])
  exact not_hasLogOn_sub_sphere 0 one_pos (hend.congr fun w _ => by simp [H])

end Log

/-! ## §2. Non-separation -/

section NonSeparation

/-- A set `S ⊆ Kᶜ`, clopen in `Kᶜ`, on which every `(w - z)/(w - z')` has a logarithm on `K`,
is preconnected (from Eilenberg's criterion). -/
theorem isPreconnected_of_hasLogOn {K S : Set ℂ} (hK : IsCompact K) (hSK : S ⊆ Kᶜ)
    (hSo : IsOpen S) (hScl : closure S ∩ Kᶜ ⊆ S)
    (h : ∀ z ∈ S, ∀ z' ∈ S, HasLogOn (fun w => (w - z) / (w - z')) K) : IsPreconnected S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact isPreconnected_empty
  refine isPreconnected_of_forall x fun y hy => ⟨connectedComponentIn Kᶜ x, ?_,
    mem_connectedComponentIn (hSK hx),
    mem_connectedComponentIn_of_hasLogOn hK (hSK hx) (hSK hy) (h x hx y hy),
    isPreconnected_connectedComponentIn⟩
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hSo
    ⟨x, mem_connectedComponentIn (hSK hx), hx⟩ ?_
  exact fun w ⟨hw, hwc⟩ => hScl ⟨hw, connectedComponentIn_subset _ _ hwc⟩

/-- An arc does not separate the plane. -/
theorem isPreconnected_compl_arc {σ : Set ℂ} {a b : ℂ} (hσ : IsArc σ a b) :
    IsPreconnected σᶜ := by
  have hK := arc_isCompact hσ
  refine isPreconnected_of_hasLogOn hK subset_rfl hK.isClosed.isOpen_compl
    (fun w hw => hw.2) fun z hz z' hz' => ?_
  refine admitsLogs_of_isArc hσ _ ?_ fun w hw => ?_
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => ?_
    exact sub_ne_zero.2 fun h => hz' (h ▸ hw)
  · exact div_ne_zero (sub_ne_zero.2 fun h => hz (h ▸ hw))
      (sub_ne_zero.2 fun h => hz' (h ▸ hw))

/-- `𝔻` minus two disjoint compact sets admitting logarithms, each meeting `C` in one point and
otherwise inside `𝔻`, is preconnected. (Used for (P4) with the two pieces of `σ` left after
removing a small open subarc.) -/
theorem isPreconnected_disc_diff {β₁ β₂ : Set ℂ} {a b : ℂ} (hc₁ : IsCompact β₁)
    (hc₂ : IsCompact β₂) (hl₁ : AdmitsLogs β₁) (hl₂ : AdmitsLogs β₂) (ha : a ∈ β₁)
    (hb : b ∈ β₂) (haC : a ∈ circle) (hbC : b ∈ circle) (h₁D : β₁ \ {a} ⊆ disc)
    (h₂D : β₂ \ {b} ⊆ disc) (h₁₂ : Disjoint β₁ β₂) : IsPreconnected (disc \ (β₁ ∪ β₂)) := by
  have hdC : ∀ w, w ∈ disc → w ∉ circle := fun w h1 h2 => by
    have h1' : ‖w‖ < 1 := mem_ball_zero_iff.1 h1
    have h2' : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 h2
    linarith
  have hiC₁ : circle ∩ β₁ = {a} := by
    ext w; constructor
    · rintro ⟨hwC, hw⟩
      by_contra hwa
      exact hdC w (h₁D ⟨hw, hwa⟩) hwC
    · rintro rfl; exact ⟨haC, ha⟩
  have hiC₂ : (circle ∪ β₁) ∩ β₂ = {b} := by
    ext w; constructor
    · rintro ⟨hw | hw, hw₂⟩
      · by_contra hwb
        exact hdC w (h₂D ⟨hw₂, hwb⟩) hw
      · exact absurd hw₂ (disjoint_left.1 h₁₂ hw)
    · rintro rfl; exact ⟨Or.inl hbC, hb⟩
  set K := (circle ∪ β₁) ∪ β₂ with hKdef
  have hK : IsCompact K := ((isCompact_sphere 0 1).union hc₁).union hc₂
  have hS : disc \ (β₁ ∪ β₂) = disc ∩ Kᶜ := by
    ext w
    simp only [K, Set.mem_sdiff, mem_inter_iff, mem_compl_iff, mem_union]
    constructor
    · rintro ⟨hw, hw'⟩
      refine ⟨hw, ?_⟩
      rintro ((h | h) | h)
      · exact hdC w hw h
      · exact hw' (Or.inl h)
      · exact hw' (Or.inr h)
    · rintro ⟨hw, hw'⟩
      exact ⟨hw, fun h => hw' (h.elim (fun h => Or.inl (Or.inr h)) Or.inr)⟩
  rw [hS]
  refine isPreconnected_of_hasLogOn hK inter_subset_right
    (isOpen_ball.inter hK.isClosed.isOpen_compl) ?_ fun z hz z' hz' => ?_
  · rintro w ⟨hw, hwK⟩
    refine ⟨?_, hwK⟩
    have : w ∈ closedBall (0 : ℂ) 1 := by
      rw [← closure_ball (0 : ℂ) one_ne_zero]; exact closure_mono inter_subset_left hw
    rcases (mem_closedBall_zero_iff.1 this).lt_or_eq with h | h
    · exact mem_ball_zero_iff.2 h
    · exact absurd (Or.inl (Or.inl (mem_sphere_zero_iff_norm.2 h))) hwK
  · have hg : ∀ L : Set ℂ, L ⊆ K → ContinuousOn (fun w => (w - z) / (w - z')) L ∧
        ∀ w ∈ L, (w - z) / (w - z') ≠ 0 := fun L hL => by
      refine ⟨ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => ?_, fun w hw => ?_⟩
      · exact sub_ne_zero.2 fun h => hz'.2 (h ▸ hL hw)
      · exact div_ne_zero (sub_ne_zero.2 fun h => hz.2 (h ▸ hL hw))
          (sub_ne_zero.2 fun h => hz'.2 (h ▸ hL hw))
    have hC : HasLogOn (fun w => (w - z) / (w - z')) circle := by
      refine hasLogOn_div_of_joinedIn ?_
      refine ((convex_ball (0 : ℂ) 1).isPathConnected ⟨z, hz.1⟩).joinedIn z' hz'.1 z hz.1
        |>.mono fun w hw => hdC w hw
    have h1 := hl₁ _ (hg β₁ (by intro w hw; exact Or.inl (Or.inr hw))).1
      (hg β₁ (by intro w hw; exact Or.inl (Or.inr hw))).2
    have h2 := hl₂ _ (hg β₂ (by intro w hw; exact Or.inr hw)).1
      (hg β₂ (by intro w hw; exact Or.inr hw)).2
    exact (hC.union_of_inter_eq_singleton isClosed_sphere hc₁.isClosed hiC₁ h1)
      |>.union_of_inter_eq_singleton (isClosed_sphere.union hc₁.isClosed) hc₂.isClosed hiC₂ h2

end NonSeparation

/-! ## §3. The crosscut -/

section Crosscut

theorem disc_diff_isOpen {σ : Set ℂ} (hσ : IsClosed σ) : IsOpen (disc \ σ) :=
  isOpen_ball.sdiff hσ

/-- A point of `𝔻 \ σ` in the closure of a component of `𝔻 \ σ` lies in it. -/
theorem mem_component_of_mem_closure {σ : Set ℂ} (hσ : IsClosed σ) {z y : ℂ}
    (hy : y ∈ closure (connectedComponentIn (disc \ σ) z)) (hyD : y ∈ disc \ σ) :
    y ∈ connectedComponentIn (disc \ σ) z := by
  obtain ⟨x, hx1, hx2⟩ := mem_closure_iff.1 hy _ ((disc_diff_isOpen hσ).connectedComponentIn)
    (mem_connectedComponentIn hyD)
  rw [connectedComponentIn_eq hx2, ← connectedComponentIn_eq hx1]
  exact mem_connectedComponentIn hyD

/-- If `ball p r ∩ 𝔻 ⊆ W₀` (a component) and `p ∈ closure W`, `W` another component, then
`W = W₀`. -/
theorem component_eq_of_mem_closure {σ : Set ℂ} {z z₀ p : ℂ} {r : ℝ}
    (hp : p ∈ closure (connectedComponentIn (disc \ σ) z)) (hr : 0 < r)
    (hsub : ball p r ∩ disc ⊆ connectedComponentIn (disc \ σ) z₀) :
    connectedComponentIn (disc \ σ) z = connectedComponentIn (disc \ σ) z₀ := by
  obtain ⟨y, hy, hyz⟩ := mem_closure_iff.1 hp _ isOpen_ball (mem_ball_self hr)
  have hyD : y ∈ disc := (connectedComponentIn_subset _ _ hyz).1
  rw [connectedComponentIn_eq hyz, ← connectedComponentIn_eq (hsub ⟨hy, hyD⟩)]

/-- If `z₂ ∉ W(z₁)`, the components of `z₁` and `z₂` are disjoint. -/
theorem component_disjoint {F : Set ℂ} {z₁ z₂ : ℂ} (hz₂ : z₂ ∈ F)
    (hne : z₂ ∉ connectedComponentIn F z₁) :
    Disjoint (connectedComponentIn F z₁) (connectedComponentIn F z₂) := by
  refine disjoint_left.2 fun y hy1 hy2 => hne ?_
  rw [connectedComponentIn_eq hy1, ← connectedComponentIn_eq hy2]
  exact mem_connectedComponentIn hz₂

/-- (Q) All points of `𝔻` near the open arc `A°` (disjoint from the closed set `σ`) lie in one
component of `𝔻 \ σ`. Proof: for `p, q ∈ A°`, the compact sub-arc between them has distance
`ρ > 0` from `σ`; join `z ∈ ball p r ∩ 𝔻` to `z' ∈ ball q r ∩ 𝔻` by segments to `(1 - ε)p`,
`(1 - ε)q` and the arc `t ↦ (1 - ε) e^{it}` (`ε < ρ`). (In Lean: chain the convex sets
`ball p₀ δ ∩ 𝔻`, the arc `(1 - ε/2) e^{i[t₀, t]}`, and `ball p ε ∩ 𝔻`.) -/
theorem exists_component_near_arc {σ : Set ℂ} (hσc : IsClosed σ) {θ ℓ : ℝ} (hℓ : 0 < ℓ)
    (hdisj : Disjoint σ (circleArcOpen' θ ℓ)) :
    ∃ z₀ ∈ disc \ σ, ∀ p ∈ circleArcOpen' θ ℓ, ∃ r > 0,
      ball p r ∩ disc ⊆ connectedComponentIn (disc \ σ) z₀ := by
  have hc : Continuous expI' := by unfold expI'; fun_prop
  -- `(1 - ε/2) q` lies in `ball q ε ∩ 𝔻` for `|q| = 1`
  have hscale : ∀ {q : ℂ}, ‖q‖ = 1 → ∀ {ε : ℝ}, 0 < ε → ε < 2 →
      ((1 - ε / 2 : ℝ) : ℂ) * q ∈ ball q ε ∩ disc := by
    intro q hq ε hε hε2
    constructor
    · rw [mem_ball, dist_eq_norm, show ((1 - ε / 2 : ℝ) : ℂ) * q - q = ((-(ε / 2) : ℝ) : ℂ) * q by
        push_cast; ring, norm_mul, Complex.norm_real, hq, mul_one, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by linarith)]
      linarith
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, hq, mul_one,
        Real.norm_of_nonneg (by linarith)]
      linarith
  have hnorm : ∀ s, ‖expI' s‖ = 1 := fun s => mem_sphere_zero_iff_norm.1 (expI'_mem_circle s)
  have hconv : ∀ q ε, IsPreconnected (ball q ε ∩ disc) := fun q ε =>
    ((convex_ball q ε).inter (convex_ball 0 1)).isPreconnected
  have ht₀ : θ + ℓ / 2 ∈ Ioo θ (θ + ℓ) := ⟨by linarith, by linarith⟩
  set t₀ := θ + ℓ / 2
  have hp₀σ : expI' t₀ ∉ σ := fun h => disjoint_left.1 hdisj h ⟨t₀, ht₀, rfl⟩
  obtain ⟨δ, hδ, hδσ⟩ := Metric.isOpen_iff.1 hσc.isOpen_compl _ hp₀σ
  set δ' := min δ 1
  have hδ' : 0 < δ' := lt_min hδ one_pos
  have hδ'1 : δ' ≤ 1 := min_le_right _ _
  set z₀ := ((1 - δ' / 2 : ℝ) : ℂ) * expI' t₀
  have hz₀ := hscale (hnorm t₀) hδ' (by linarith)
  have hB0 : ball (expI' t₀) δ' ∩ disc ⊆ connectedComponentIn (disc \ σ) z₀ :=
    (hconv _ _).subset_connectedComponentIn hz₀
      fun w hw => ⟨hw.2, hδσ (ball_subset_ball (min_le_left _ _) hw.1)⟩
  refine ⟨z₀, ⟨hz₀.2, hδσ (ball_subset_ball (min_le_left _ _) hz₀.1)⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have hIsub : uIcc t₀ t ⊆ Ioo θ (θ + ℓ) := ordConnected_Ioo.uIcc_subset ht₀ ht
  obtain ⟨ρ, hρ, hρσ⟩ := (isCompact_uIcc.image hc).exists_thickening_subset_open
    hσc.isOpen_compl (by
      rintro _ ⟨s, hs, rfl⟩ h
      exact disjoint_left.1 hdisj h ⟨s, hIsub hs, rfl⟩)
  set ε := min ρ δ'
  have hε : 0 < ε := lt_min hρ hδ'
  have hε2 : ε < 2 := by have := min_le_right ρ δ'; linarith
  have hball : ∀ s ∈ uIcc t₀ t, ball (expI' s) ε ⊆ σᶜ := fun s hs =>
    (ball_subset_ball (min_le_left _ _)).trans
      ((ball_subset_thickening (mem_image_of_mem _ hs) _).trans hρσ)
  have hq₀ : ((1 - ε / 2 : ℝ) : ℂ) * expI' t₀ ∈ connectedComponentIn (disc \ σ) z₀ := by
    have := hscale (hnorm t₀) hε hε2
    exact hB0 ⟨ball_subset_ball (min_le_right _ _) this.1, this.2⟩
  have hT : (fun s => ((1 - ε / 2 : ℝ) : ℂ) * expI' s) '' uIcc t₀ t ⊆
      connectedComponentIn (disc \ σ) z₀ := by
    rw [connectedComponentIn_eq hq₀]
    refine (isPreconnected_uIcc.image _ (continuous_const.mul hc).continuousOn)
      |>.subset_connectedComponentIn ⟨t₀, left_mem_uIcc, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    have := hscale (hnorm s) hε hε2
    exact ⟨this.2, hball s hs this.1⟩
  have hq := hT ⟨t, right_mem_uIcc, rfl⟩
  refine ⟨ε, hε, ?_⟩
  rw [connectedComponentIn_eq hq]
  exact (hconv _ _).subset_connectedComponentIn (hscale (hnorm t) hε hε2)
    fun w hw => ⟨hw.2, hball t right_mem_uIcc hw.1⟩

/-- `σ` misses both open arcs. -/
theorem disjoint_arcOpen {σ : Set ℂ} {θ ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2 * π)
    (hσD : σ \ {expI' θ, expI' (θ + ℓ)} ⊆ disc) :
    Disjoint σ (circleArcOpen' θ ℓ) ∧ Disjoint σ (circleArcOpen' (θ + ℓ) (2 * π - ℓ)) := by
  have h₁ := endpoints_not_mem_circleArcOpen' (θ := θ) hℓ hℓ'.le
  have h₂ := endpoints_not_mem_circleArcOpen' (θ := θ + ℓ) (by linarith : 0 < 2 * π - ℓ)
    (by linarith)
  rw [show θ + ℓ + (2 * π - ℓ) = θ + 2 * π by ring, expI'_add_two_pi] at h₂
  have key : ∀ A : Set ℂ, A ⊆ circle → expI' θ ∉ A → expI' (θ + ℓ) ∉ A → Disjoint σ A := by
    intro A hAC ha hb
    refine disjoint_left.2 fun w hw hwA => ?_
    by_cases hab : w = expI' θ ∨ w = expI' (θ + ℓ)
    · rcases hab with rfl | rfl
      · exact ha hwA
      · exact hb hwA
    · push Not at hab
      have h1 : ‖w‖ < 1 := mem_ball_zero_iff.1 (hσD ⟨hw, by simp [hab.1, hab.2]⟩)
      have h2 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 (hAC hwA)
      linarith
  exact ⟨key _ ((circleArcOpen'_subset θ ℓ).trans (circleArc'_subset_circle θ ℓ)) h₁.1 h₁.2,
    key _ ((circleArcOpen'_subset _ _).trans (circleArc'_subset_circle _ _)) h₂.2 h₂.1⟩

/-- (P1) The closure of every component of `𝔻 \ σ` meets `C \ {a, b}`: otherwise the component
would be clopen in `ℂ \ σ`, which is connected (`isPreconnected_compl_arc`). -/
theorem closure_component_meets_circle {σ : Set ℂ} {a b : ℂ} (hσ : IsArc σ a b)
    (haC : a ∈ circle) (hbC : b ∈ circle) (hσD : σ \ {a, b} ⊆ disc) {z : ℂ} (hz : z ∈ disc \ σ) :
    ∃ p ∈ closure (connectedComponentIn (disc \ σ) z), p ∈ circle ∧ p ∉ ({a, b} : Set ℂ) := by
  have hσc : IsClosed σ := (arc_isCompact hσ).isClosed
  set V := connectedComponentIn (disc \ σ) z
  have hVD : V ⊆ disc \ σ := connectedComponentIn_subset _ _
  by_contra hcon
  push Not at hcon
  have hsub : σᶜ ⊆ V := by
    refine (isPreconnected_compl_arc hσ).subset_of_closure_inter_subset
      (disc_diff_isOpen hσc).connectedComponentIn ⟨z, hz.2, mem_connectedComponentIn hz⟩ ?_
    rintro y ⟨hy, hyσ⟩
    have hyB : y ∈ closedBall (0 : ℂ) 1 := by
      rw [← closure_ball (0 : ℂ) one_ne_zero]
      exact closure_mono (fun w hw => (hVD hw).1) hy
    rcases (mem_closedBall_zero_iff.1 hyB).lt_or_eq with h | h
    · exact mem_component_of_mem_closure hσc hy ⟨mem_ball_zero_iff.2 h, hyσ⟩
    · have := hcon y hy (mem_sphere_zero_iff_norm.2 h)
      rcases this with rfl | rfl
      · exact absurd (arc_left_mem hσ) hyσ
      · exact absurd (arc_right_mem hσ) hyσ
  have h2 : (2 : ℂ) ∉ σ := by
    intro h2σ
    by_cases h : (2 : ℂ) = a ∨ (2 : ℂ) = b
    · rcases h with h | h
      · have := mem_sphere_zero_iff_norm.1 (h ▸ haC); norm_num at this
      · have := mem_sphere_zero_iff_norm.1 (h ▸ hbC); norm_num at this
    · push Not at h
      have := mem_ball_zero_iff.1 (hσD ⟨h2σ, by simp [h.1, h.2]⟩)
      norm_num at this
  have := (hVD (hsub h2)).1
  rw [mem_ball_zero_iff] at this
  norm_num at this

/-- The two closed arcs meet only at the endpoints. -/
theorem circleArc'_inter_subset {θ ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2 * π) :
    circleArc' θ ℓ ∩ circleArc' (θ + ℓ) (2 * π - ℓ) ⊆ {expI' θ, expI' (θ + ℓ)} := by
  rintro _ ⟨⟨t, ht, rfl⟩, ⟨s, hs, hst⟩⟩
  obtain ⟨n, hn⟩ := expI'_eq_expI' hst
  have hπ := Real.pi_pos
  have h1 : (0 : ℝ) ≤ n * (2 * π) := by linarith [ht.2, hs.1]
  have h2 : (n : ℝ) * (2 * π) ≤ 2 * π := by linarith [ht.1, hs.2]
  have h1' : (0 : ℝ) ≤ n := by nlinarith
  have h2' : (n : ℝ) ≤ 1 := by nlinarith
  have h1'' : (0 : ℤ) ≤ n := by exact_mod_cast h1'
  have h2'' : n ≤ (1 : ℤ) := by exact_mod_cast h2'
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · have : t = θ + ℓ := by
      simp only [Int.cast_zero, zero_mul, add_zero] at hn; linarith [ht.2, hs.1]
    rw [this]; exact Or.inr rfl
  · have : t = θ := by
      simp only [Int.cast_one, one_mul] at hn; linarith [ht.1, hs.2]
    rw [this]; exact Or.inl rfl

/-- Near a point `p ∈ C \ K`, `K ⊆ 𝔻̄` closed, every point is joined to `2` in `Kᶜ`. -/
theorem exists_joinedIn_two {K : Set ℂ} (hK : IsClosed K) (hKB : K ⊆ closedBall 0 1) {p : ℂ}
    (hpC : p ∈ circle) (hpK : p ∉ K) : ∃ ρ > 0, ∀ z ∈ ball p ρ, JoinedIn Kᶜ z 2 := by
  obtain ⟨ρ, hρ, hρK⟩ := Metric.isOpen_iff.1 hK.isOpen_compl p hpK
  have hp1 : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 hpC
  set ρ' := min ρ 1
  have hρ' : 0 < ρ' := lt_min hρ one_pos
  set u : ℂ := ((1 + ρ' / 2 : ℝ) : ℂ) * p
  have hu1 : 1 < ‖u‖ := by
    rw [norm_mul, Complex.norm_real, hp1, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith
  have huB : u ∈ ball p ρ := by
    rw [mem_ball, dist_eq_norm, show u - p = ((ρ' / 2 : ℝ) : ℂ) * p by
      simp only [u]; push_cast; ring, norm_mul, Complex.norm_real, hp1, mul_one,
      Real.norm_of_nonneg (by positivity)]
    have := min_le_left ρ 1; linarith
  set S : Set ℂ := exp '' {x : ℂ | 0 < x.re}
  have hSc : IsPathConnected S :=
    ((convex_halfSpace_re_gt 0).isPathConnected ⟨1, by simp⟩).image continuous_exp
  have hbig : ∀ w : ℂ, 1 < ‖w‖ → w ∈ S := fun w hw => by
    have hw0 : w ≠ 0 := by rintro rfl; rw [norm_zero] at hw; linarith
    exact ⟨log w, by show 0 < (log w).re; rw [log_re]; exact Real.log_pos hw, exp_log hw0⟩
  have hSK : S ⊆ Kᶜ := by
    rintro _ ⟨x, hx, rfl⟩ hxK
    have h1 := mem_closedBall_zero_iff.1 (hKB hxK)
    rw [norm_exp] at h1
    have h2 := Real.exp_lt_exp.2 (show (0 : ℝ) < x.re from hx)
    rw [Real.exp_zero] at h2
    linarith
  refine ⟨ρ, hρ, fun z hz => ?_⟩
  have h1 : JoinedIn Kᶜ z u :=
    (((convex_ball p ρ).isPathConnected ⟨p, mem_ball_self hρ⟩).joinedIn z hz u huB).mono hρK
  have h2 : JoinedIn Kᶜ u 2 :=
    (hSc.joinedIn u (hbig u hu1) 2 (hbig 2 (by norm_num))).mono hSK
  exact h1.trans h2

/-- Points of one component of an open set are joined inside it. -/
theorem joinedIn_of_mem_component {U : Set ℂ} (hU : IsOpen U) {x y : ℂ} (hx : x ∈ U)
    (hy : y ∈ connectedComponentIn U x) : JoinedIn (connectedComponentIn U x) x y :=
  (hU.connectedComponentIn.isConnected_iff_isPathConnected.1
    (isConnected_connectedComponentIn_iff.2 hx)).joinedIn x (mem_connectedComponentIn hx) y hy

/-- (P3) The two sides differ. Proof: suppose `z₂ ∈ W(z₁)`. Pick `p ∈ A₁°`, and points
`z ∈ ball p r ∩ 𝔻` and `z_out = (1 + ε) p`; they are joined in `ℂ \ (σ ∪ A₂)` (through `p`), so
`(w - z)/(w - z_out)` has a logarithm on `σ ∪ A₂` (`hasLogOn_div_of_joinedIn`). Symmetrically,
`z` is joined to `z₂` in `𝔻 \ σ` and `z₂` to `z_out` in `ℂ \ (σ ∪ A₁)` (via `A₂°` and
`ℂ \ 𝔻̄`), so it has one on `σ ∪ A₁`. The two logarithms differ by a constant on the connected `σ`
(`HasLogOn.sub_eq_const`), so they glue on `A₁ ∪ A₂ = C`, contradicting `not_hasLogOn_circle_div`.
(In Lean the outside point is `2`, reached through `ℂ \ 𝔻̄` by `exists_joinedIn_two`.) -/
theorem not_mem_component_of_sides {σ : Set ℂ} {θ ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2 * π)
    (hσ : IsArc σ (expI' θ) (expI' (θ + ℓ))) (hσD : σ \ {expI' θ, expI' (θ + ℓ)} ⊆ disc)
    {z₁ z₂ : ℂ} (_hz₁ : z₁ ∈ disc \ σ) (_hz₂ : z₂ ∈ disc \ σ)
    (h₁ : ∀ p ∈ circleArcOpen' θ ℓ, ∃ r > 0,
      ball p r ∩ disc ⊆ connectedComponentIn (disc \ σ) z₁)
    (h₂ : ∀ p ∈ circleArcOpen' (θ + ℓ) (2 * π - ℓ), ∃ r > 0,
      ball p r ∩ disc ⊆ connectedComponentIn (disc \ σ) z₂) :
    z₂ ∉ connectedComponentIn (disc \ σ) z₁ := by
  classical
  intro hz₂W
  have hσc : IsClosed σ := (arc_isCompact hσ).isClosed
  obtain ⟨hd₁, hd₂⟩ := disjoint_arcOpen hℓ hℓ' hσD
  have hc : Continuous expI' := by unfold expI'; fun_prop
  set A₁ := circleArc' θ ℓ with hA₁def
  set A₂ := circleArc' (θ + ℓ) (2 * π - ℓ) with hA₂def
  have hA₁c : IsClosed A₁ := (isCompact_Icc.image hc).isClosed
  have hA₂c : IsClosed A₂ := (isCompact_Icc.image hc).isClosed
  have hA₁C : A₁ ⊆ circle := circleArc'_subset_circle _ _
  have hA₂C : A₂ ⊆ circle := circleArc'_subset_circle _ _
  have hinter := circleArc'_inter_subset (θ := θ) hℓ hℓ'
  have hCB : circle ⊆ closedBall (0 : ℂ) 1 := sphere_subset_closedBall
  have hσB : σ ⊆ closedBall 0 1 := by
    intro w hw
    by_cases hwab : w ∈ ({expI' θ, expI' (θ + ℓ)} : Set ℂ)
    · simp only [mem_insert_iff, mem_singleton_iff] at hwab
      rcases hwab with h | h <;> rw [h] <;> exact hCB (expI'_mem_circle _)
    · exact ball_subset_closedBall (hσD ⟨hw, hwab⟩)
  have hdC : ∀ w, w ∈ disc → w ∉ circle := fun w h1 h2 => by
    have h1' : ‖w‖ < 1 := mem_ball_zero_iff.1 h1
    have h2' : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 h2
    linarith
  have he₁ := endpoints_not_mem_circleArcOpen' (θ := θ) hℓ hℓ'.le
  have he₂ := endpoints_not_mem_circleArcOpen' (θ := θ + ℓ) (by linarith : 0 < 2 * π - ℓ)
    (by linarith)
  rw [show θ + ℓ + (2 * π - ℓ) = θ + 2 * π by ring, expI'_add_two_pi] at he₂
  have hp : expI' (θ + ℓ / 2) ∈ circleArcOpen' θ ℓ :=
    ⟨θ + ℓ / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hq : expI' (θ + ℓ + (2 * π - ℓ) / 2) ∈ circleArcOpen' (θ + ℓ) (2 * π - ℓ) :=
    ⟨θ + ℓ + (2 * π - ℓ) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  set p := expI' (θ + ℓ / 2)
  set q := expI' (θ + ℓ + (2 * π - ℓ) / 2)
  have hpK₂ : p ∉ σ ∪ A₂ := by
    rintro (h | h)
    · exact disjoint_left.1 hd₁ h hp
    · have h' := hinter ⟨circleArcOpen'_subset _ _ hp, h⟩
      simp only [mem_insert_iff, mem_singleton_iff] at h'
      rcases h' with h' | h'
      · exact he₁.1 (h' ▸ hp)
      · exact he₁.2 (h' ▸ hp)
  have hqK₁ : q ∉ σ ∪ A₁ := by
    rintro (h | h)
    · exact disjoint_left.1 hd₂ h hq
    · have h' := hinter ⟨h, circleArcOpen'_subset _ _ hq⟩
      simp only [mem_insert_iff, mem_singleton_iff] at h'
      rcases h' with h' | h'
      · exact he₂.2 (h' ▸ hq)
      · exact he₂.1 (h' ▸ hq)
  obtain ⟨r₁, hr₁, hsub₁⟩ := h₁ p hp
  obtain ⟨r₂, hr₂, hsub₂⟩ := h₂ q hq
  obtain ⟨ρ₁, hρ₁, hJ₁⟩ := exists_joinedIn_two (hσc.union hA₂c)
    (union_subset hσB (hA₂C.trans hCB)) (expI'_mem_circle _) hpK₂
  obtain ⟨ρ₂, hρ₂, hJ₂⟩ := exists_joinedIn_two (hσc.union hA₁c)
    (union_subset hσB (hA₁C.trans hCB)) (expI'_mem_circle _) hqK₁
  obtain ⟨z, hzB, hzD⟩ : (ball p (min r₁ ρ₁) ∩ disc).Nonempty :=
    closure_nonempty_iff.1 ⟨p, mem_closure_ball_inter_disc (expI'_mem_circle _) (lt_min hr₁ hρ₁)⟩
  obtain ⟨z', hz'B, hz'D⟩ : (ball q (min r₂ ρ₂) ∩ disc).Nonempty :=
    closure_nonempty_iff.1 ⟨q, mem_closure_ball_inter_disc (expI'_mem_circle _) (lt_min hr₂ hρ₂)⟩
  have hzW : z ∈ connectedComponentIn (disc \ σ) z₁ :=
    hsub₁ ⟨ball_subset_ball (min_le_left _ _) hzB, hzD⟩
  have hz'W : z' ∈ connectedComponentIn (disc \ σ) z₁ := by
    rw [connectedComponentIn_eq hz₂W]
    exact hsub₂ ⟨ball_subset_ball (min_le_left _ _) hz'B, hz'D⟩
  -- a logarithm on `σ ∪ A₂`
  have hL₂ : HasLogOn (fun w => (w - z) / (w - 2)) (σ ∪ A₂) :=
    hasLogOn_div_of_joinedIn (hJ₁ z (ball_subset_ball (min_le_right _ _) hzB)).symm
  -- a logarithm on `σ ∪ A₁`
  have hWK : ∀ x, connectedComponentIn (disc \ σ) x ⊆ (σ ∪ A₁)ᶜ := fun x w hw => by
    have := connectedComponentIn_subset _ _ hw
    rintro (h | h)
    · exact this.2 h
    · exact hdC w this.1 (hA₁C h)
  have hzz' : JoinedIn (σ ∪ A₁)ᶜ z z' := by
    have := joinedIn_of_mem_component (disc_diff_isOpen hσc)
      (connectedComponentIn_subset _ _ hzW) (y := z')
      (by rw [← connectedComponentIn_eq hzW]; exact hz'W)
    exact this.mono (hWK z)
  have hL₁ : HasLogOn (fun w => (w - z) / (w - 2)) (σ ∪ A₁) :=
    hasLogOn_div_of_joinedIn
      (hzz'.trans (hJ₂ z' (ball_subset_ball (min_le_right _ _) hz'B))).symm
  -- glue along `σ`
  obtain ⟨F₁, hF₁, hFg₁⟩ := hL₁
  obtain ⟨F₂, hF₂, hFg₂⟩ := hL₂
  have hσpc : IsPreconnected σ := by
    obtain ⟨γ, -, hγ⟩ := hσ
    rw [← hγ]; exact (isConnected_range γ.continuous).isPreconnected
  have ha : expI' θ ∈ σ := arc_left_mem hσ
  set c := F₂ (expI' θ) - F₁ (expI' θ) with hcdef
  have hcσ : ∀ w ∈ σ, F₂ w - F₁ w = c := fun w hw =>
    HasLogOn.sub_eq_const hσpc (hF₂.mono subset_union_left) (hF₁.mono subset_union_left)
      (fun w hw => hFg₂ w (Or.inl hw)) (fun w hw => hFg₁ w (Or.inl hw)) hw ha
  have hc1 : exp c = 1 := by
    have h0 : (expI' θ - z) / (expI' θ - 2) ≠ 0 := by
      exact fun h => exp_ne_zero (F₁ (expI' θ)) ((hFg₁ _ (Or.inl ha)).trans h)
    rw [hcdef, exp_sub, hFg₂ _ (Or.inl ha), hFg₁ _ (Or.inl ha)]
    exact div_self h0
  set H : ℂ → ℂ := fun w => if w ∈ A₂ then F₂ w else F₁ w + c
  have hH₂ : EqOn H F₂ A₂ := fun w hw => by simp only [H, if_pos hw]
  have hH₁ : EqOn H (fun w => F₁ w + c) A₁ := by
    intro w hw
    by_cases hw₂ : w ∈ A₂
    · have hwσ : w ∈ σ := by
        have h' := hinter ⟨hw, hw₂⟩
        simp only [mem_insert_iff, mem_singleton_iff] at h'
        rcases h' with h | h
        · rw [h]; exact arc_left_mem hσ
        · rw [h]; exact arc_right_mem hσ
      simp only [H, if_pos hw₂]
      have := hcσ w hwσ
      linear_combination this
    · simp only [H, if_neg hw₂]
  have hlog : HasLogOn (fun w => (w - z) / (w - 2)) (A₁ ∪ A₂) := by
    refine ⟨H, ContinuousOn.union_of_isClosed
      (((hF₁.mono subset_union_right).add continuousOn_const).congr hH₁)
      ((hF₂.mono subset_union_right).congr hH₂) hA₁c hA₂c, ?_⟩
    rintro w (hw | hw)
    · rw [hH₁ hw, exp_add, hc1, mul_one, hFg₁ w (Or.inr hw)]
    · rw [hH₂ hw, hFg₂ w (Or.inr hw)]
  have hcirc : circle ⊆ A₁ ∪ A₂ := by
    intro w hw
    by_cases hwab : w ∈ ({expI' θ, expI' (θ + ℓ)} : Set ℂ)
    · left
      simp only [mem_insert_iff, mem_singleton_iff] at hwab
      rcases hwab with h | h
      · rw [h]; exact ⟨θ, ⟨le_rfl, by linarith⟩, rfl⟩
      · rw [h]; exact ⟨θ + ℓ, ⟨by linarith, le_rfl⟩, rfl⟩
    · rcases circle_diff_subset hℓ hℓ' ⟨hw, hwab⟩ with h | h
      · exact Or.inl (circleArcOpen'_subset _ _ h)
      · exact Or.inr (circleArcOpen'_subset _ _ h)
  exact not_hasLogOn_circle_div hzD (by norm_num) (hlog.mono hcirc)

/-- (P4) If `𝔻 \ σ` has a point `y` outside the component `W` of `z`, every interior point of `σ`
is in `closure W`. Proof: if `p = γ(t₀) ∉ closure W`, pick `δ` with `γ([t₀ - δ, t₀ + δ])` in a ball
missing `closure W`; with `β₁ = γ([0, t₀ - δ])`, `β₂ = γ([t₀ + δ, 1])` (`admitsLogs_image_Icc`),
`W` is clopen in `𝔻 \ (β₁ ∪ β₂)`, which is preconnected (`isPreconnected_disc_diff`); so
`W ⊇ 𝔻 \ σ ∋ y`. -/
theorem diff_subset_closure_component {σ : Set ℂ} {a b : ℂ} (hσ : IsArc σ a b)
    (haC : a ∈ circle) (hbC : b ∈ circle) (hσD : σ \ {a, b} ⊆ disc) {z y : ℂ}
    (hz : z ∈ disc \ σ) (hy : y ∈ disc \ σ) (hyz : y ∉ connectedComponentIn (disc \ σ) z) :
    σ \ {a, b} ⊆ closure (connectedComponentIn (disc \ σ) z) := by
  classical
  have hσc : IsClosed σ := (arc_isCompact hσ).isClosed
  obtain ⟨p, hinj, rfl⟩ := hσ
  set W := connectedComponentIn (disc \ range p) z with hW
  have hWo : IsOpen W := (disc_diff_isOpen hσc).connectedComponentIn
  rintro w ⟨⟨u, rfl⟩, hwab⟩
  by_contra hwW
  have hu0 : (u : ℝ) ≠ 0 := fun h => hwab (Or.inl (by
    rw [show u = 0 from Subtype.ext h, p.source]))
  have hu1 : (u : ℝ) ≠ 1 := fun h => hwab (Or.inr (by
    rw [show u = 1 from Subtype.ext h, p.target]; rfl))
  set t₀ : ℝ := (u : ℝ) with ht₀def
  have ht₀ : 0 < t₀ ∧ t₀ < 1 := ⟨lt_of_le_of_ne u.2.1 (Ne.symm hu0), lt_of_le_of_ne u.2.2 hu1⟩
  have hO : IsOpen (p.extend ⁻¹' (closure W)ᶜ) :=
    isClosed_closure.isOpen_compl.preimage p.continuous_extend
  have ht₀O : t₀ ∈ p.extend ⁻¹' (closure W)ᶜ := by
    show p.extend u ∉ closure W
    rw [Path.extend_extends']; exact hwW
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 hO t₀ ht₀O
  set δ' := min δ (min t₀ (1 - t₀)) / 2 with hδ'def
  have hm : 0 < min δ (min t₀ (1 - t₀)) := lt_min hδ (lt_min ht₀.1 (by linarith))
  have hδ'0 : 0 < δ' := by positivity
  have hδ'δ : δ' < δ := by have := min_le_left δ (min t₀ (1 - t₀)); linarith
  have hδ't : δ' < t₀ := by
    have := min_le_right δ (min t₀ (1 - t₀)); have := min_le_left t₀ (1 - t₀); linarith
  have hδ't' : δ' < 1 - t₀ := by
    have := min_le_right δ (min t₀ (1 - t₀)); have := min_le_right t₀ (1 - t₀); linarith
  set β₁ := p.extend '' Icc 0 (t₀ - δ')
  set β₂ := p.extend '' Icc (t₀ + δ') 1
  have hinjE : InjOn p.extend (Icc 0 1) := fun x hx y hy hxy => by
    rw [Path.extend_apply _ hx, Path.extend_apply _ hy] at hxy
    exact congrArg Subtype.val (hinj hxy)
  have hsub₁ : Icc 0 (t₀ - δ') ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl (by linarith)
  have hsub₂ : Icc (t₀ + δ') 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (by linarith) le_rfl
  have hl₁ := admitsLogs_image_Icc p.continuous_extend.continuousOn (hinjE.mono hsub₁)
  have hl₂ := admitsLogs_image_Icc p.continuous_extend.continuousOn (hinjE.mono hsub₂)
  have hc₁ : IsCompact β₁ := isCompact_Icc.image p.continuous_extend
  have hc₂ : IsCompact β₂ := isCompact_Icc.image p.continuous_extend
  have ha : a ∈ β₁ := ⟨0, ⟨le_rfl, by linarith⟩, p.extend_zero⟩
  have hb : b ∈ β₂ := ⟨1, ⟨by linarith, le_rfl⟩, p.extend_one⟩
  have hβσ : ∀ s ∈ Icc (0 : ℝ) 1, p.extend s ∈ range p := fun s hs =>
    ⟨⟨s, hs⟩, (Path.extend_apply _ hs).symm⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h₁D : β₁ \ {a} ⊆ disc := by
    rintro _ ⟨⟨s, hs, rfl⟩, hsa⟩
    refine hσD ⟨hβσ s (hsub₁ hs), ?_⟩
    rintro (h | h)
    · exact hsa h
    · have := hinjE (hsub₁ hs) h11 (h.trans p.extend_one.symm)
      linarith [hs.2]
  have h₂D : β₂ \ {b} ⊆ disc := by
    rintro _ ⟨⟨s, hs, rfl⟩, hsb⟩
    refine hσD ⟨hβσ s (hsub₂ hs), ?_⟩
    rintro (h | h)
    · have := hinjE (hsub₂ hs) h01 (h.trans p.extend_zero.symm)
      linarith [hs.1]
    · exact hsb h
  have h₁₂ : Disjoint β₁ β₂ := by
    rw [disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', hss'⟩
    have := hinjE (hsub₂ hs') (hsub₁ hs) hss'
    linarith [hs.2, hs'.1]
  have hβ : β₁ ∪ β₂ ⊆ range p := by
    rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact hβσ s (hsub₁ hs)
    · exact hβσ s (hsub₂ hs)
  have hpre := isPreconnected_disc_diff hc₁ hc₂ hl₁ hl₂ ha hb haC hbC h₁D h₂D h₁₂
  have hsubW := hpre.subset_of_closure_inter_subset hWo
    ⟨z, ⟨hz.1, fun h => hz.2 (hβ h)⟩, mem_connectedComponentIn hz⟩ ?_
  · exact hyz (hsubW ⟨hy.1, fun h => hy.2 (hβ h)⟩)
  rintro x ⟨hxcl, hxD, hxβ⟩
  by_cases hxσ : x ∈ range p
  · exfalso
    obtain ⟨v, rfl⟩ := hxσ
    have hxe : p.extend v = p v := Path.extend_extends' _ _
    rcases le_or_gt (v : ℝ) (t₀ - δ') with h | h
    · exact hxβ (Or.inl ⟨v, ⟨v.2.1, h⟩, hxe⟩)
    rcases le_or_gt (t₀ + δ') v with h' | h'
    · exact hxβ (Or.inr ⟨v, ⟨h', v.2.2⟩, hxe⟩)
    have hv : (v : ℝ) ∈ ball t₀ δ := by
      rw [Real.ball_eq_Ioo]; constructor <;> linarith
    exact hδO hv (hxe.symm ▸ hxcl)
  · exact mem_component_of_mem_closure hσc hxcl ⟨hxD, hxσ⟩

/-- The frontier of a side. -/
theorem frontier_component_eq {σ A Ao Bo : Set ℂ} (hσc : IsClosed σ) {z₀ z₂ : ℂ}
    (h₀ : ∀ p ∈ Ao, ∃ r > 0, ball p r ∩ disc ⊆ connectedComponentIn (disc \ σ) z₀)
    (h₂ : ∀ p ∈ Bo, ∃ r > 0, ball p r ∩ disc ⊆ connectedComponentIn (disc \ σ) z₂)
    (hdisj : Disjoint (connectedComponentIn (disc \ σ) z₀) (connectedComponentIn (disc \ σ) z₂))
    (hcirc : circle ⊆ A ∪ Bo) (hAC : A ⊆ circle) (hAoC : Ao ⊆ circle) (hAcl : A ⊆ closure Ao)
    (hσcl : σ ⊆ closure (connectedComponentIn (disc \ σ) z₀)) :
    frontier (connectedComponentIn (disc \ σ) z₀) = σ ∪ A := by
  set V := connectedComponentIn (disc \ σ) z₀
  have hVD : V ⊆ disc \ σ := connectedComponentIn_subset _ _
  have hdC : ∀ w, w ∈ disc → w ∉ circle := fun w h1 h2 => by
    have h1' : ‖w‖ < 1 := mem_ball_zero_iff.1 h1
    have h2' : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 h2
    linarith
  rw [(disc_diff_isOpen hσc).connectedComponentIn.frontier_eq]
  ext x
  constructor
  · rintro ⟨hxcl, hxV⟩
    by_cases hxσ : x ∈ σ
    · exact Or.inl hxσ
    have hxB : x ∈ closedBall (0 : ℂ) 1 := by
      rw [← closure_ball (0 : ℂ) one_ne_zero]
      exact closure_mono (fun w hw => (hVD hw).1) hxcl
    rcases (mem_closedBall_zero_iff.1 hxB).lt_or_eq with h | h
    · exact absurd (mem_component_of_mem_closure hσc hxcl ⟨mem_ball_zero_iff.2 h, hxσ⟩) hxV
    rcases hcirc (mem_sphere_zero_iff_norm.2 h) with hxA | hxB'
    · exact Or.inr hxA
    obtain ⟨r, hr, hsub⟩ := h₂ x hxB'
    obtain ⟨y, hy, hyV⟩ := mem_closure_iff.1 hxcl _ isOpen_ball (mem_ball_self hr)
    exact absurd (hsub ⟨hy, (hVD hyV).1⟩) (disjoint_left.1 hdisj hyV)
  · have hAocl : Ao ⊆ closure V := fun p hp => by
      obtain ⟨r, hr, hsub⟩ := h₀ p hp
      exact closure_mono hsub (mem_closure_ball_inter_disc (hAoC hp) hr)
    rintro (hx | hx)
    · exact ⟨hσcl hx, fun h => (hVD h).2 hx⟩
    · refine ⟨closure_minimal hAocl isClosed_closure (hAcl hx), fun h => ?_⟩
      exact hdC x (hVD h).1 (hAC hx)

/-- **`fact:crosscut`** (θ-curve theorem for crosscuts of `𝔻`), with exactly the statement of
`TJK.crosscut_theorem`. -/
theorem crosscut_theorem' {σ : Set ℂ} {θ ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2 * π)
    (hσ : IsArc σ (expI' θ) (expI' (θ + ℓ))) (hσD : σ \ {expI' θ, expI' (θ + ℓ)} ⊆ disc) :
    ∃ z₁ ∈ disc \ σ, ∃ z₂ ∈ disc \ σ,
      Disjoint (connectedComponentIn (disc \ σ) z₁) (connectedComponentIn (disc \ σ) z₂) ∧
      (∀ z ∈ disc \ σ, connectedComponentIn (disc \ σ) z = connectedComponentIn (disc \ σ) z₁ ∨
        connectedComponentIn (disc \ σ) z = connectedComponentIn (disc \ σ) z₂) ∧
      frontier (connectedComponentIn (disc \ σ) z₁) = σ ∪ circleArc' θ ℓ ∧
      frontier (connectedComponentIn (disc \ σ) z₂) = σ ∪ circleArc' (θ + ℓ) (2 * π - ℓ) := by
  have hσc : IsClosed σ := (arc_isCompact hσ).isClosed
  have hℓ₂ : 0 < 2 * π - ℓ := by linarith
  have haC := expI'_mem_circle θ
  have hbC := expI'_mem_circle (θ + ℓ)
  have hend : θ + ℓ + (2 * π - ℓ) = θ + 2 * π := by ring
  obtain ⟨hd₁, hd₂⟩ := disjoint_arcOpen hℓ hℓ' hσD
  obtain ⟨z₁, hz₁, h₁⟩ := exists_component_near_arc hσc hℓ hd₁
  obtain ⟨z₂, hz₂, h₂⟩ := exists_component_near_arc hσc hℓ₂ hd₂
  have hne := not_mem_component_of_sides hℓ hℓ' hσ hσD hz₁ hz₂ h₁ h₂
  have hdisj := component_disjoint hz₂ hne
  have hne' : z₁ ∉ connectedComponentIn (disc \ σ) z₂ := fun h =>
    disjoint_left.1 hdisj (mem_connectedComponentIn hz₁) h
  have hcirc := circle_diff_subset (θ := θ) hℓ hℓ'
  -- the closed arcs are in the closures of the sides
  have hAcl : ∀ {θ' ℓ' : ℝ} {z₀ : ℂ}, 0 < ℓ' →
      (∀ p ∈ circleArcOpen' θ' ℓ', ∃ r > 0,
        ball p r ∩ disc ⊆ connectedComponentIn (disc \ σ) z₀) →
      circleArc' θ' ℓ' ⊆ closure (connectedComponentIn (disc \ σ) z₀) := by
    intro θ' ℓ' z₀ hl h p hp
    refine closure_minimal (fun q hq => ?_) isClosed_closure (circleArc'_subset_closure hl hp)
    obtain ⟨r, hr, hsub⟩ := h q hq
    exact closure_mono hsub (mem_closure_ball_inter_disc
      ((circleArcOpen'_subset _ _).trans (circleArc'_subset_circle _ _) hq) hr)
  have hab₁ : ({expI' θ, expI' (θ + ℓ)} : Set ℂ) ⊆ circleArc' θ ℓ := by
    rintro _ (rfl | rfl)
    · exact ⟨θ, ⟨le_rfl, by linarith⟩, rfl⟩
    · exact ⟨θ + ℓ, ⟨by linarith, le_rfl⟩, rfl⟩
  have hab₂ : ({expI' θ, expI' (θ + ℓ)} : Set ℂ) ⊆ circleArc' (θ + ℓ) (2 * π - ℓ) := by
    rintro _ (rfl | rfl)
    · exact ⟨θ + 2 * π, ⟨by linarith, by linarith⟩, expI'_add_two_pi θ⟩
    · exact ⟨θ + ℓ, ⟨le_rfl, by linarith⟩, rfl⟩
  have hσcl : ∀ {z₀ y : ℂ} (A : Set ℂ), z₀ ∈ disc \ σ → y ∈ disc \ σ →
      y ∉ connectedComponentIn (disc \ σ) z₀ → ({expI' θ, expI' (θ + ℓ)} : Set ℂ) ⊆ A →
      A ⊆ closure (connectedComponentIn (disc \ σ) z₀) →
      σ ⊆ closure (connectedComponentIn (disc \ σ) z₀) := by
    intro z₀ y A hz₀ hy hyz habA hA w hw
    by_cases hwab : w ∈ ({expI' θ, expI' (θ + ℓ)} : Set ℂ)
    · exact hA (habA hwab)
    · exact diff_subset_closure_component hσ haC hbC hσD hz₀ hy hyz ⟨hw, hwab⟩
  refine ⟨z₁, hz₁, z₂, hz₂, hdisj, fun z hz => ?_, ?_, ?_⟩
  · obtain ⟨p, hpcl, hpC, hpab⟩ := closure_component_meets_circle hσ haC hbC hσD hz
    rcases hcirc ⟨hpC, hpab⟩ with hp | hp
    · obtain ⟨r, hr, hsub⟩ := h₁ p hp
      exact Or.inl (component_eq_of_mem_closure hpcl hr hsub)
    · obtain ⟨r, hr, hsub⟩ := h₂ p hp
      exact Or.inr (component_eq_of_mem_closure hpcl hr hsub)
  · refine frontier_component_eq hσc h₁ h₂ hdisj ?_ (circleArc'_subset_circle _ _)
      ((circleArcOpen'_subset _ _).trans (circleArc'_subset_circle _ _))
      (circleArc'_subset_closure hℓ)
      (hσcl _ hz₁ hz₂ hne hab₁ (hAcl hℓ h₁))
    intro w hw
    by_cases hwab : w ∈ ({expI' θ, expI' (θ + ℓ)} : Set ℂ)
    · exact Or.inl (hab₁ hwab)
    · rcases hcirc ⟨hw, hwab⟩ with h | h
      · exact Or.inl (circleArcOpen'_subset _ _ h)
      · exact Or.inr h
  · refine frontier_component_eq hσc h₂ h₁ hdisj.symm ?_ (circleArc'_subset_circle _ _)
      ((circleArcOpen'_subset _ _).trans (circleArc'_subset_circle _ _))
      (circleArc'_subset_closure hℓ₂)
      (hσcl _ hz₂ hz₁ hne' hab₂ (hAcl hℓ₂ h₂))
    intro w hw
    by_cases hwab : w ∈ ({expI' θ, expI' (θ + ℓ)} : Set ℂ)
    · exact Or.inl (hab₂ hwab)
    · rcases hcirc ⟨hw, hwab⟩ with h | h
      · exact Or.inr h
      · exact Or.inl (circleArcOpen'_subset _ _ h)

end Crosscut

end JordanCrosscut

end TJK
end

/- Module TJK.Plane.Basic -/
section
namespace TJK
open _root_.Set Filter Topology Metric Function
section
variable {E : Type*} [TopologicalSpace E]
theorem IsArc.isCompact {γ : Set E} {a b : E} (h : IsArc γ a b) : IsCompact γ := by
  obtain ⟨q, -, rfl⟩ := h
  exact isCompact_range q.continuous
end
section DiscGeometry

open Complex MeasureTheory

open scoped Real

/-- The point `e^{it}` of the unit circle. -/
noncomputable def expI (t : ℝ) : ℂ := Complex.exp (t * I)

theorem norm_expI (t : ℝ) : ‖expI t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

theorem expI_mem_circle (t : ℝ) : expI t ∈ circle := mem_sphere_zero_iff_norm.2 (norm_expI t)

theorem expI_add (s t : ℝ) : expI (s + t) = expI s * expI t := by
  rw [expI, expI, expI, ← Complex.exp_add]; push_cast; ring_nf

theorem expI_add_int_mul (t : ℝ) (k : ℤ) : expI (t + k * (2 * π)) = expI t := by
  have : expI (k * (2 * π)) = 1 := by
    rw [expI, show ((k * (2 * π) : ℝ) : ℂ) * I = k * (2 * π * I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  rw [expI_add, this, mul_one]

theorem expI_arg {x : ℂ} (hx : ‖x‖ = 1) : expI (arg x) = x := by
  have := Complex.norm_mul_exp_arg_mul_I x
  rwa [hx, ofReal_one, one_mul] at this

/-- The closed arc of `C` from `e^{iθ}` counterclockwise to `e^{i(θ + ℓ)}`. -/
def circleArc (θ ℓ : ℝ) : Set ℂ := expI '' Icc θ (θ + ℓ)

/-- The open arc of `C` from `e^{iθ}` to `e^{i(θ + ℓ)}` (the relative interior of `circleArc θ ℓ`
when `0 < ℓ < 2π`). -/
def circleArcOpen (θ ℓ : ℝ) : Set ℂ := expI '' Ioo θ (θ + ℓ)

theorem circleArc_subset_circle (θ ℓ : ℝ) : circleArc θ ℓ ⊆ circle := by
  rintro _ ⟨t, -, rfl⟩; exact expI_mem_circle t

theorem left_mem_circleArc {θ ℓ : ℝ} (hℓ : 0 ≤ ℓ) : expI θ ∈ circleArc θ ℓ :=
  ⟨θ, ⟨le_rfl, by linarith⟩, rfl⟩

theorem right_mem_circleArc {θ ℓ : ℝ} (hℓ : 0 ≤ ℓ) : expI (θ + ℓ) ∈ circleArc θ ℓ :=
  ⟨θ + ℓ, ⟨by linarith, le_rfl⟩, rfl⟩

end DiscGeometry
section Crosscut

open scoped Real

/-- `fact:crosscut` (Jordan curve theorem; Newman, *Elements*, Theorem 11.8, the θ-curve
theorem). Let `σ` be a crosscut of `𝔻` from `a = e^{iθ}` to `b = e^{i(θ + ℓ)}`, `0 < ℓ < 2π`, and
let `A₁ = circleArc θ ℓ`, `A₂ = circleArc (θ + ℓ) (2π - ℓ)` be the two closed arcs of `C` with
endpoints `a, b`. Then `𝔻 \ σ` has exactly two components `U₁, U₂`, and the frontier of `Uᵢ` is
`σ ∪ Aᵢ`. Proved in `TJK.Plane.JordanCrosscut`. -/
theorem crosscut_theorem {σ : Set ℂ} {θ ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2 * π)
    (hσ : IsArc σ (expI θ) (expI (θ + ℓ))) (hσD : σ \ {expI θ, expI (θ + ℓ)} ⊆ disc) :
    ∃ z₁ ∈ disc \ σ, ∃ z₂ ∈ disc \ σ,
      Disjoint (connectedComponentIn (disc \ σ) z₁) (connectedComponentIn (disc \ σ) z₂) ∧
      (∀ z ∈ disc \ σ, connectedComponentIn (disc \ σ) z = connectedComponentIn (disc \ σ) z₁ ∨
        connectedComponentIn (disc \ σ) z = connectedComponentIn (disc \ σ) z₂) ∧
      frontier (connectedComponentIn (disc \ σ) z₁) = σ ∪ circleArc θ ℓ ∧
      frontier (connectedComponentIn (disc \ σ) z₂) = σ ∪ circleArc (θ + ℓ) (2 * π - ℓ) :=
  JordanCrosscut.crosscut_theorem' hℓ hℓ' hσ hσD

/-- The consequences of `fact:crosscut` for the closures of the two components:
`closure U ∩ C = A` and `σ ⊆ closure U`, when `frontier U = σ ∪ A` for a component `U` of
`𝔻 \ σ`. -/
theorem closure_inter_circle_of_frontier {σ U : Set ℂ} {θ ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hσD : σ \ {expI θ, expI (θ + ℓ)} ⊆ disc) (hU : U ⊆ disc)
    (hfr : frontier U = σ ∪ circleArc θ ℓ) :
    closure U ∩ circle = circleArc θ ℓ ∧ σ ⊆ closure U := by
  have hcl : closure U = interior U ∪ frontier U := by
    rw [frontier, union_sdiff_cancel interior_subset_closure]
  have hdc : Disjoint disc circle := disjoint_left.2 fun z h1 h2 => by
    have h1' : ‖z‖ < 1 := mem_ball_zero_iff.1 h1
    have h2' : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 h2
    linarith
  refine ⟨?_, fun z hz => hcl ▸ Or.inr (hfr ▸ Or.inl hz)⟩
  ext z
  constructor
  · rintro ⟨hz, hzC⟩
    rw [hcl] at hz
    rcases hz with hz | hz
    · exact absurd hzC (disjoint_left.1 hdc (hU (interior_subset hz)))
    · rw [hfr] at hz
      rcases hz with hz | hz
      · by_cases hab : z = expI θ ∨ z = expI (θ + ℓ)
        · rcases hab with rfl | rfl
          · exact left_mem_circleArc hℓ
          · exact right_mem_circleArc hℓ
        · push Not at hab
          exact absurd hzC (disjoint_left.1 hdc (hσD ⟨hz, by simp [hab.1, hab.2]⟩))
      · exact hz
  · intro hz
    exact ⟨hcl ▸ Or.inr (hfr ▸ Or.inr hz), circleArc_subset_circle θ ℓ hz⟩
end Crosscut
end TJK
end

/- Module TJK.Plane.Crosscut -/
section
namespace TJK
open _root_.Set Filter Topology Metric Function Complex
open scoped Real
theorem expI_eq_expI_iff {s t : ℝ} : expI s = expI t ↔ ∃ k : ℤ, s = t + k * (2 * π) := by
  rw [expI, expI, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have := congrArg Complex.im hk
    simp at this
    linarith
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

theorem int_eq_zero_of_mul_two_pi_mem {k : ℤ} (h1 : -(2 * π) < k * (2 * π))
    (h2 : k * (2 * π) < 2 * π) : k = 0 := by
  have hp := Real.two_pi_pos
  have a1 : (k : ℝ) < 1 := by nlinarith
  have a2 : (-1 : ℝ) < k := by nlinarith
  have b1 : k < 1 := by exact_mod_cast a1
  have b2 : -1 < k := by exact_mod_cast a2
  omega

/-- `t ↦ e^{it}` is injective on any half-open interval of length `2π`. -/
theorem expI_injOn_Ico (c : ℝ) : InjOn expI (Ico c (c + 2 * π)) := by
  intro s hs t ht hst
  obtain ⟨k, hk⟩ := expI_eq_expI_iff.1 hst
  have : k = 0 := int_eq_zero_of_mul_two_pi_mem (by linarith [hs.1, ht.2]) (by linarith [hs.2, ht.1])
  rw [hk, this]; simp

/-! ### The crosscut theorem with open components -/

/-- `fact:crosscut`, in the form used below: for a crosscut `σ` of `𝔻` from `e^{iθ}` to
`e^{i(θ+ℓ)}`, `𝔻 \ σ` is the union of two disjoint connected open sets `U, V` with
`closure U ∩ C = circleArc θ ℓ`, `closure V ∩ C = circleArc (θ + ℓ) (2π - ℓ)`, and
`σ ⊆ closure U ∩ closure V`. -/
theorem crosscut_components {σ : Set ℂ} {θ ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2 * π)
    (hσ : IsArc σ (expI θ) (expI (θ + ℓ))) (hσD : σ \ {expI θ, expI (θ + ℓ)} ⊆ disc) :
    ∃ U V : Set ℂ, IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧ Disjoint U V ∧
      disc \ σ = U ∪ V ∧ closure U ∩ circle = circleArc θ ℓ ∧
      closure V ∩ circle = circleArc (θ + ℓ) (2 * π - ℓ) ∧ σ ⊆ closure U ∧ σ ⊆ closure V := by
  obtain ⟨z₁, hz₁, z₂, hz₂, hdisj, hcov, hfr₁, hfr₂⟩ := crosscut_theorem hℓ hℓ' hσ hσD
  have ho : IsOpen (disc \ σ) := isOpen_ball.sdiff hσ.isCompact.isClosed
  have hsub : ∀ z, connectedComponentIn (disc \ σ) z ⊆ disc := fun z =>
    (connectedComponentIn_subset _ _).trans sdiff_subset
  obtain ⟨h1, h1'⟩ := closure_inter_circle_of_frontier hℓ.le hσD (hsub z₁) hfr₁
  have hσD' : σ \ {expI (θ + ℓ), expI (θ + ℓ + (2 * π - ℓ))} ⊆ disc := by
    have : expI (θ + ℓ + (2 * π - ℓ)) = expI θ := by
      rw [show θ + ℓ + (2 * π - ℓ) = θ + ((1 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
        expI_add_int_mul]
    rw [this, pair_comm]; exact hσD
  obtain ⟨h2, h2'⟩ := closure_inter_circle_of_frontier (by linarith) hσD' (hsub z₂) hfr₂
  refine ⟨_, _, ho.connectedComponentIn, ho.connectedComponentIn,
    isConnected_connectedComponentIn_iff.2 hz₁, isConnected_connectedComponentIn_iff.2 hz₂, hdisj,
    ?_, h1, h2, h1', h2'⟩
  ext z
  constructor
  · intro hz
    rcases hcov z hz with h | h
    · exact Or.inl (h ▸ mem_connectedComponentIn hz)
    · exact Or.inr (h ▸ mem_connectedComponentIn hz)
  · rintro (h | h) <;> exact connectedComponentIn_subset _ _ h
end TJK
end

/- Module AnnularSeparation -/
section
/-! Deterministic alternating-arm separation. In the unit disk we join the two
vacant radial arms across the inner hole to make a crosscut. The endpoint order
on the outer circle then excludes every connected occupied bridge in the annulus. -/

namespace OMA.S_mo_128912.Geometry

open Set Metric TJK
open scoped Convex

/-- A connected subset of the open unit disk whose closure reaches the two
opposite boundary arcs must meet any path across the disk between their endpoints. -/
theorem crosscut_meets_opposite_boundary_traces {θ ℓ : ℝ} (hℓ : 0 < ℓ)
    (hℓ' : ℓ < 2 * Real.pi)
    (δ : Path (expI θ) (expI (θ + ℓ)))
    (hδ : range δ \ {expI θ, expI (θ+ℓ)} ⊆ disc)
    {K : Set ℂ} (hK : IsPreconnected K) (hKD : K ⊆ disc) {p q : ℂ}
    (hp : p ∈ closure K) (hq : q ∈ closure K) (hpC : p ∈ circle) (hqC : q ∈ circle)
    (hpopp : p ∉ circleArc (θ+ℓ) (2*Real.pi-ℓ)) (hqopp : q ∉ circleArc θ ℓ) :
    (K ∩ range δ).Nonempty := by
  classical
  have hne : expI θ ≠ expI (θ+ℓ) := by
    intro e
    have h := expI_injOn_Ico θ
      (show θ ∈ Ico θ (θ + 2*Real.pi) from ⟨le_rfl, by linarith [Real.pi_pos]⟩)
      (show θ+ℓ ∈ Ico θ (θ + 2*Real.pi) from ⟨by linarith, by linarith⟩) e
    linarith
  obtain ⟨σ, hs, harc⟩ := TJK.exists_arc_in_path' δ hne
  have hsD : σ \ {expI θ, expI (θ+ℓ)} ⊆ disc := fun _ h => hδ ⟨hs h.1, h.2⟩
  obtain ⟨U, V, hU, hV, _, _, hd, huv, hUc, hVc, _, _⟩ :=
    TJK.crosscut_components hℓ hℓ' harc hsD
  by_contra hmiss
  have hcov : K ⊆ U ∪ V := by
    rw [← huv]
    exact fun z hz => ⟨hKD hz, fun hσ => hmiss ⟨z, hz, hs hσ⟩⟩
  rcases hK.subset_or_subset hU hV hd hcov with hleft | hright
  · apply hqopp
    rw [← hUc]
    exact ⟨closure_mono hleft hq, hqC⟩
  · apply hpopp
    rw [← hVc]
    exact ⟨closure_mono hright hp, hpC⟩

/-- Two vacant arms are joined by their inner diameter chord. The chord lies
strictly inside the inner disk except at its two endpoints. All other points
of the two arms lie in the open outer disk after first-hitting truncation. -/
theorem alternating_arms_exclude_bridge {θ ℓ r : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2*Real.pi)
    (hr : r < 1) {i₁ i₂ : ℂ}
    (hi₁ : i₁ ∈ closedBall (0:ℂ) r) (hi₂ : i₂ ∈ closedBall (0:ℂ) r) (hi : i₁ ≠ i₂)
    (δ₁ : Path (expI θ) i₁) (δ₂ : Path i₂ (expI (θ+ℓ)))
    (h₁ : range δ₁ \ {expI θ} ⊆ disc) (h₂ : range δ₂ \ {expI (θ+ℓ)} ⊆ disc)
    {O A B : Set ℂ} (hv : Disjoint O (range δ₁ ∪ range δ₂))
    (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hAr : A ⊆ O ∩ (disc \ ball 0 r)) (hBr : B ⊆ O ∩ (disc \ ball 0 r))
    {p q : ℂ} (hp : p ∈ closure A) (hq : q ∈ closure B) (hpC : p ∈ circle) (hqC : q ∈ circle)
    (hpopp : p ∉ circleArc (θ+ℓ) (2*Real.pi-ℓ)) (hqopp : q ∉ circleArc θ ℓ)
    {Q : Set ℂ} (hQ : IsPreconnected Q) (hQr : Q ⊆ O ∩ (disc \ ball 0 r)) :
    ¬ ((A ∩ Q).Nonempty ∧ (B ∩ Q).Nonempty) := by
  rintro ⟨⟨a, ha, haQ⟩, ⟨b, hb, hbQ⟩⟩
  let K := A ∪ Q ∪ B
  have hK : IsPreconnected K := (hA.union a ha haQ hQ).union b (Or.inr hbQ) hb hB
  have hKr : K ⊆ O ∩ (disc \ ball 0 r) := union_subset (union_subset hAr hQr) hBr
  let δ := (δ₁.trans (Path.segment i₁ i₂)).trans δ₂
  have hrange : range δ = (range δ₁ ∪ segment ℝ i₁ i₂) ∪ range δ₂ := by
    simp only [δ, Path.trans_range, Path.range_segment]
  have hchord : segment ℝ i₁ i₂ ⊆ closedBall 0 r := (convex_closedBall _ _).segment_subset hi₁ hi₂
  have hδ : range δ \ {expI θ, expI (θ+ℓ)} ⊆ disc := by
    intro z hz
    obtain ⟨hz, hne⟩ := hz
    rw [hrange] at hz
    rcases hz with (h | h) | h
    · exact h₁ ⟨h, fun hh => hne (Or.inl (Set.mem_singleton_iff.mp hh))⟩
    · exact (hchord h).trans_lt hr
    · exact h₂ ⟨h, fun hh => hne (Or.inr hh)⟩
  obtain ⟨z, hzK, hzδ⟩ := crosscut_meets_opposite_boundary_traces hℓ hℓ' δ hδ hK
    (fun _ h => (hKr h).2.1)
    (closure_mono (show A ⊆ K from fun _ h => Or.inl (Or.inl h)) hp)
    (closure_mono (show B ⊆ K from fun _ h => Or.inr h) hq) hpC hqC hpopp hqopp
  have hnot := Set.disjoint_left.mp hv (hKr hzK).1
  rw [hrange] at hzδ
  rcases hzδ with (h | h) | h
  · exact hnot (Or.inl h)
  · have hne₁ : i₁ ≠ z := by rintro rfl; exact hnot (Or.inl δ₁.target_mem_range)
    have hne₂ : i₂ ≠ z := by rintro rfl; exact hnot (Or.inr δ₂.source_mem_range)
    exact (hKr hzK).2.2 (openSegment_subset_ball_of_ne hi₁ hi₂ hi
      (mem_openSegment_of_ne_left_right hne₁ hne₂ h))
  · exact hnot (Or.inr h)

end OMA.S_mo_128912.Geometry
end

/- Module ArmClipping -/
section
/-! Extract an occupied arm between two intermediate radii and a chain of
Gilbert centres whose radii are controlled to within one grain radius. -/

namespace OMA.S_mo_128912.Geometry

open Set Metric
open scoped unitInterval

/-- First hit the upper level, then take the last hit of the lower level before
that time. Every intermediate value is inside the closed level band. -/
theorem clip_continuous_levels (g : unitInterval → ℝ) (hg : Continuous g)
    {r R : ℝ} (hr : g 0 ≤ r) (hgap : r < R) (hR : R ≤ g 1) :
    ∃ a b : unitInterval, a < b ∧ g a = r ∧ g b = R ∧
      ∀ t ∈ Icc a b, r ≤ g t ∧ g t ≤ R := by
  let T := {t : unitInterval | g t = R}
  have hT : IsCompact T := (isClosed_eq hg continuous_const).isCompact
  have hnT : T.Nonempty := by
    obtain ⟨z, hz⟩ := intermediate_value_univ (0 : unitInterval) 1 hg
      (show R ∈ Icc (g 0) (g 1) from ⟨hr.trans hgap.le, hR⟩)
    exact ⟨z, hz⟩
  obtain ⟨b, hbT, hfirst⟩ := hT.exists_isLeast hnT
  change g b = R at hbT
  let U := Icc (0 : unitInterval) b ∩ {t | g t = r}
  have hU : IsCompact U := isCompact_Icc.inter_right (isClosed_eq hg continuous_const)
  have hnU : U.Nonempty := by
    have hm : r ∈ Icc (g 0) (g b) := ⟨hr, hbT ▸ hgap.le⟩
    obtain ⟨a, ha, he⟩ := intermediate_value_Icc (show (0 : unitInterval) ≤ b from bot_le)
      hg.continuousOn hm
    exact ⟨a, ha, he⟩
  obtain ⟨a, ha, hlast⟩ := hU.exists_isGreatest hnU
  obtain ⟨haI, har⟩ := ha
  have hab : a < b := haI.2.lt_of_ne (fun h => by subst a; change g b = r at har; linarith)
  refine ⟨a, b, hab, har, hbT, ?_⟩
  intro t ht
  constructor
  · by_contra! hlt
    have hm : r ∈ Icc (g t) (g b) := ⟨hlt.le, hbT ▸ hgap.le⟩
    obtain ⟨z, hz, hez⟩ := intermediate_value_Icc ht.2 hg.continuousOn hm
    have hza := hlast (show z ∈ U from ⟨⟨bot_le, hz.2⟩, hez⟩)
    have hta : t = a := le_antisymm (hz.1.trans hza) ht.1
    rw [hta] at hlt
    change g a = r at har
    linarith
  · by_contra! hgt
    have hm : R ∈ Icc (g 0) (g t) := ⟨hr.trans hgap.le, hgt.le⟩
    obtain ⟨z, hz, hez⟩ := intermediate_value_Icc (show (0 : unitInterval) ≤ t from bot_le)
      hg.continuousOn hm
    have hbz := hfirst (show z ∈ T from hez)
    have htb : t = b := le_antisymm ht.2 (hbz.trans hz.2)
    rw [htb, hbT] at hgt
    exact lt_irrefl _ hgt

/-- The part of an open occupied arm with radii in [r,R] is already covered
by sites in the enlarged centre annulus (r−1/2,R+1/2). -/
theorem clipped_arm_gives_marked_gilbert_chain {S : Set Plane} {a b o : Plane}
    (γ : Path a b) (hocc : range γ ⊆ openOccupied S)
    {r R : ℝ} (ha : dist a o ≤ r) (hgap : r < R) (hb : R ≤ dist b o) :
    let F := {z : Plane | z ∈ S ∧ r - 1/2 < dist z o ∧ dist z o < R + 1/2}
    ∃ u v : F, dist (u : Plane) o < r + 1/2 ∧ R - 1/2 < dist (v : Plane) o ∧
      (unrootedGilbert F).Reachable u v ∧
      ∃ t : unitInterval, t < 1 ∧ dist (γ t) (u : Plane) < 1/2 := by
  let F := {z : Plane | z ∈ S ∧ r - 1/2 < dist z o ∧ dist z o < R + 1/2}
  change ∃ u v : F, _ ∧ _ ∧ _
  let g (t : unitInterval) := dist (γ t) o
  have hg : Continuous g := γ.continuous.dist continuous_const
  obtain ⟨i, j, hij, hi, hj, hband⟩ := clip_continuous_levels g hg (by simpa [g] using ha)
    hgap (by simpa [g] using hb)
  let K := γ '' Icc i j
  have hK : IsPreconnected K := isPreconnected_Icc.image _ γ.continuous.continuousOn
  have hG (t : unitInterval) (ht : t ∈ Icc i j) :
      ∃ u : F, dist (γ t) (u : Plane) < 1/2 := by
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp (hocc (Set.mem_range_self t))
    change dist (γ t) (w : Plane) < 1/2 at hw
    have hbd := hband t ht
    change r ≤ dist (γ t) o ∧ dist (γ t) o ≤ R at hbd
    have htri := dist_triangle (γ t) (w : Plane) o
    have htri' := dist_triangle (w : Plane) (γ t) o
    rw [dist_comm (w : Plane) (γ t)] at htri'
    exact ⟨⟨w, w.property, by linarith, by linarith⟩, hw⟩
  have hiI : i ∈ Icc i j := left_mem_Icc.mpr hij.le
  have hjI : j ∈ Icc i j := right_mem_Icc.mpr hij.le
  obtain ⟨u, hu⟩ := hG i hiI
  obtain ⟨v, hv⟩ := hG j hjI
  have hcover : K ⊆ openOccupied F := by
    rintro _ ⟨t, ht, rfl⟩
    exact Set.mem_iUnion.mpr (hG t ht)
  change dist (γ i) o = r at hi
  change dist (γ j) o = R at hj
  refine ⟨u, v, ?_, ?_, reachable_of_open_occupied_arm hK hcover
    ⟨γ i, ⟨i, hiI, rfl⟩, hu⟩ ⟨γ j, ⟨j, hjI, rfl⟩, hv⟩,
    i, lt_of_lt_of_le hij le_top, hu⟩
  · have htri := dist_triangle (u : Plane) (γ i) o
    rw [dist_comm (u : Plane) (γ i)] at htri
    linarith
  · linarith [dist_triangle (γ j) (v : Plane) o]

theorem clipped_arm_gives_local_gilbert_chain {S : Set Plane} {a b o : Plane}
    (γ : Path a b) (hocc : range γ ⊆ openOccupied S)
    {r R : ℝ} (ha : dist a o ≤ r) (hgap : r < R) (hb : R ≤ dist b o) :
    let F := {z : Plane | z ∈ S ∧ r - 1/2 < dist z o ∧ dist z o < R + 1/2}
    ∃ u v : F, dist (u : Plane) o < r + 1/2 ∧ R - 1/2 < dist (v : Plane) o ∧
      (unrootedGilbert F).Reachable u v := by
  obtain ⟨u,v,hu,hv,hr,_⟩ := clipped_arm_gives_marked_gilbert_chain γ hocc ha hgap hb
  exact ⟨u,v,hu,hv,hr⟩

end OMA.S_mo_128912.Geometry
end

/- Module PoissonPaths -/
section
/-! An elementary geometric tail in the actual independent-cell Poisson process.
A simple path visiting a cell r times forces at least r marks in that cell. -/

namespace OMA.S_mo_128912.PoissonPaths

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

private instance (lam : ℝ≥0) : IsProbabilityMeasure (cellLaw lam) := by
  unfold cellLaw
  infer_instance

/-- Dropping the first r factors of the Poisson factorial costs at most λ^r. -/
theorem poisson_tail_le (lam : ℝ≥0) (r : ℕ) :
    poissonMeasure lam (Ici r) ≤ (lam : ℝ≥0∞) ^ r := by
  have sets : Ici r = ⋃ j : ℕ, ({j + r} : Set ℕ) := by
    ext k
    simp only [mem_Ici, mem_iUnion, mem_singleton_iff]
    constructor
    · exact fun hk => ⟨k-r, by omega⟩
    · rintro ⟨j, rfl⟩
      omega
  have allNat : (⋃ j : ℕ, ({j} : Set ℕ)) = Set.univ := by ext k; simp
  have mass : (∑' j : ℕ, poissonMeasure lam {j}) = 1 := by
    calc
      _ = poissonMeasure lam (⋃ j : ℕ, ({j} : Set ℕ)) :=
        (measure_iUnion (fun i j h => Set.disjoint_singleton.mpr h) (fun j => measurableSet_singleton j)).symm
      _ = 1 := by rw [allNat, measure_univ]
  calc
    poissonMeasure lam (Ici r) ≤ ∑' j : ℕ, poissonMeasure lam {j + r} := by
      rw [sets]
      apply measure_iUnion_le
    _ ≤ ∑' j : ℕ, (lam : ℝ≥0∞)^r * poissonMeasure lam {j} := by
      apply ENNReal.tsum_le_tsum
      intro j
      rw [poissonMeasure_singleton, poissonMeasure_singleton,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [pow_add]
      have fac : (j.factorial : ℝ) ≤ ((j + r).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_add_right _ _)
      calc
        _ ≤ Real.exp (-(lam : ℝ)) * ((lam : ℝ)^j * (lam : ℝ)^r) / j.factorial := by
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) fac
        _ = _ := by ring
    _ = _ := by rw [ENNReal.tsum_mul_left, mass, mul_one]

/-- Demands the available number of Poisson marks on each visited unit cell. -/
def demand {n : ℕ} (c : Fin n → Cell) : Set Sample :=
  ((Finset.univ.image c : Finset Cell) : Set Cell).pi (fun z =>
    {u : CellSample | (Finset.univ.filter fun i => c i = z).card ≤ u.1})

theorem cellLaw_count (lam : ℝ≥0) (k : ℕ) :
    cellLaw lam {u : CellSample | k ≤ u.1} = poissonMeasure lam (Ici k) := by
  change cellLaw lam (Prod.fst ⁻¹' (Ici k)) = _
  rw [← Set.prod_univ, cellLaw, Measure.prod_prod, measure_univ, mul_one]

/-- Exact void probability on any finite collection of the original unit cells. -/
theorem empty_cells_probability (lam : ℝ≥0) (F : Finset Cell) :
    processLaw lam {ω | ∀ z ∈ F, (ω z).1 = 0} =
      (ENNReal.ofReal (Real.exp (-(lam : ℝ))))^F.card := by
  let U : Set CellSample := Prod.fst ⁻¹' ({0} : Set ℕ)
  have hU : MeasurableSet U := measurable_fst (measurableSet_singleton _)
  have hval : cellLaw lam U = ENNReal.ofReal (Real.exp (-(lam : ℝ))) := by
    dsimp only [U]
    rw [← Set.prod_univ, cellLaw, Measure.prod_prod, measure_univ, mul_one, poissonMeasure_singleton]
    simp
  change (Measure.infinitePi (fun _ : Cell => cellLaw lam)) ((F : Set Cell).pi (fun _ => U)) = _
  rw [Measure.infinitePi_pi (fun _ : Cell => cellLaw lam) (s := F) (t := fun _ => U) (fun _ _ => hU)]
  simp [hval]

/-- Every prescribed itinerary of n marks has probability at most λ^n, including
itineraries returning to previously visited cells. -/
theorem measure_demand_le (lam : ℝ≥0) {n : ℕ} (c : Fin n → Cell) :
    processLaw lam (demand c) ≤ (lam : ℝ≥0∞)^n := by
  classical
  let S := Finset.univ.image c
  let count := fun z => (Finset.univ.filter fun i => c i = z).card
  have total : ∑ z ∈ S, count z = n := by
    simpa [S, count] using
      (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n)))
        (t := S) (g := c) (fun i _ => Finset.mem_image_of_mem c (Finset.mem_univ i))
        (fun _ => (1 : ℕ)))
  let U := fun z => {u : CellSample | count z ≤ u.1}
  have hU (z : Cell) : MeasurableSet (U z) :=
    measurable_fst (measurableSet_Ici (a := count z))
  change (Measure.infinitePi (fun _ : Cell => cellLaw lam)) ((S : Set Cell).pi U) ≤ _
  rw [Measure.infinitePi_pi (fun _ : Cell => cellLaw lam) (s := S) (t := U) (fun z _ => hU z)]
  calc
    _ ≤ ∏ z ∈ S, (lam : ℝ≥0∞)^(count z) := by
      apply Finset.prod_le_prod'
      intro z _
      change cellLaw lam {u : CellSample | count z ≤ u.1} ≤ _
      rw [cellLaw_count]
      exact poisson_tail_le _ _
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum, total]

/-- At most nine cells can follow a unit-distance edge (the present cell is included). -/
noncomputable def steps (z : Cell) : Finset Cell :=
  (Finset.Icc (z.1-1) (z.1+1)) ×ˢ (Finset.Icc (z.2-1) (z.2+1))

@[simp] theorem card_steps (z : Cell) : (steps z).card = 9 := by
  simp only [steps, Finset.card_product, Int.card_Icc]
  have h (a : ℤ) : a + 1 + 1 - (a - 1) = 3 := by ring
  rw [h, h]
  decide

private def prependCell {n : ℕ} (a : Cell) (c : Fin n → Cell) : Fin (n+1) → Cell := Fin.cons a c

/-- All length-n cell itineraries beginning immediately after a vertex of cell z. -/
noncomputable def traceFamily : (n : ℕ) → Cell → Finset (Fin n → Cell)
  | 0, _ => {fun i => Fin.elim0 i}
  | n+1, z => (steps z).biUnion (fun a => (traceFamily n a).image (prependCell a))

noncomputable abbrev traces (z : Cell) (n : ℕ) := traceFamily n z

theorem card_traces_le (z : Cell) (n : ℕ) : (traces z n).card ≤ 9^n := by
  induction n generalizing z with
  | zero => simp [traces, traceFamily]
  | succ n ih =>
    calc
      (traces z (n+1)).card ≤ ∑ a ∈ steps z, ((traces a n).image (prependCell a)).card := by
        exact (Finset.card_biUnion_le (s := steps z)
          (t := fun a => (traces a n).image (prependCell a)))
      _ ≤ ∑ _a ∈ steps z, 9 ^ n :=
        Finset.sum_le_sum (fun _ _ => Finset.card_image_le.trans (ih _))
      _ = _ := by simp [pow_succ, Nat.mul_comm]

theorem mem_traces_of_steps {n : ℕ} (c : Fin (n+1) → Cell)
    (hc : ∀ i : Fin n, c i.succ ∈ steps (c i.castSucc)) :
    Fin.tail c ∈ traces (c 0) n := by
  induction n with
  | zero =>
    simp only [traces, traceFamily, Finset.mem_singleton]
    exact Subsingleton.elim _ _
  | succ n ih =>
    simp only [traces, traceFamily, Finset.mem_biUnion, Finset.mem_image]
    refine ⟨c 1, hc 0, Fin.tail (Fin.tail c), ih (Fin.tail c) (fun i => hc i.succ), ?_⟩
    exact Fin.cons_self_tail (Fin.tail c)

/-- Closed unit squares suffice, since the graph edge cutoff is strict. -/
def InCell (x : Plane) (z : Cell) : Prop :=
  (z.1 : ℝ) ≤ x 0 ∧ x 0 ≤ (z.1 : ℝ) + 1 ∧
  (z.2 : ℝ) ≤ x 1 ∧ x 1 ≤ (z.2 : ℝ) + 1

theorem position_inCell (z : Cell) (u : Mark) : InCell (position z u) z := by
  change ((z.1 : ℝ) ≤ z.1 + (u.1 : ℝ)) ∧
    (z.1 + (u.1 : ℝ) ≤ z.1 + 1) ∧ ((z.2 : ℝ) ≤ z.2 + (u.2 : ℝ)) ∧
    (z.2 + (u.2 : ℝ) ≤ z.2 + 1)
  exact ⟨le_add_of_nonneg_right u.1.2.1, add_le_add_right u.1.2.2 _,
    le_add_of_nonneg_right u.2.2.1, add_le_add_right u.2.2.2 _⟩

private theorem coord_step {a b : ℤ} {x y : ℝ} (hx : (a : ℝ) ≤ x)
    (hx' : x ≤ (a : ℝ) + 1) (hy : (b : ℝ) ≤ y) (hy' : y ≤ (b : ℝ) + 1)
    (hd : |x-y| < 1) : a-1 ≤ b ∧ b ≤ a+1 := by
  rcases abs_lt.mp hd with ⟨hl, hu⟩
  have h1 : (a : ℝ) - 2 < b := by linarith
  have h2 : (b : ℝ) < a + 2 := by linarith
  have h3 : a - 2 < b := by exact_mod_cast h1
  have h4 : b < a + 2 := by exact_mod_cast h2
  omega

theorem cell_step_of_dist {x y : Plane} {a b : Cell} (hx : InCell x a)
    (hy : InCell y b) (hd : dist x y < 1) : b ∈ steps a := by
  have h (i : Fin 2) : |x i - y i| < 1 := by
    rw [← Real.dist_eq]
    exact (PiLp.dist_apply_le x y i).trans_lt hd
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (coord_step hx.1 hx.2.1 hy.1 hy.2.1 (h 0)),
    Finset.mem_Icc.mpr (coord_step hx.2.2.1 hx.2.2.2 hy.2.2.1 hy.2.2.2 (h 1))⟩

/-- A path of distinct points supplies distinct mark indices for every repeated cell. -/
theorem trace_of_points {n : ℕ} (ω : Sample) (v : Fin (n+1) → Plane)
    (hzero : v 0 = 0) (hinj : Function.Injective v)
    (hs : ∀ i : Fin n, v i.succ ∈ sites ω)
    (hd : ∀ i : Fin n, dist (v i.castSucc) (v i.succ) < 1) :
    ∃ c ∈ traces (0,0) n, ω ∈ demand c := by
  classical
  choose c j hj hp using hs
  let C : Fin (n+1) → Cell := Fin.cons (0,0) c
  have hc (i : Fin (n+1)) : InCell (v i) (C i) := by
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [hzero, C, InCell]
    · rw [hp k]
      simpa [C] using position_inCell (c k) ((ω (c k)).2 (j k))
  refine ⟨c, ?_, ?_⟩
  · simpa [C] using mem_traces_of_steps C (fun i => cell_step_of_dist (hc _) (hc _) (hd i))
  · intro z _
    change (Finset.univ.filter fun i => c i = z).card ≤ (ω z).1
    rw [← Finset.card_range ((ω z).1)]
    apply Finset.card_le_card_of_injOn j
    · intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      apply Finset.mem_range.mpr
      simpa [hi'] using hj i
    · intro i hi k hk hij
      have hi' := (Finset.mem_filter.mp hi).2
      have hk' := (Finset.mem_filter.mp hk).2
      apply Fin.succ_injective
      apply hinj
      rw [hp i, hp k, hi', hk', hij]

/-- The unconditioned event allows every possible endpoint, not only a Delaunay selection. -/
def longHop (n : ℕ) : Set Sample := {ω | ∃ y, n ≤ (hops (sites ω) y).toNat}

theorem longHop_subset_cylinders (n : ℕ) (hn : 0 < n) :
    longHop n ⊆ ⋃ c ∈ traces (0,0) n, demand c := by
  rintro ω ⟨y, hy⟩
  have hv : y ∈ vertices (sites ω) := by
    by_contra h
    simp [hops, h] at hy
    omega
  let a : vertices (sites ω) := ⟨0, Set.mem_insert _ _⟩
  let b : vertices (sites ω) := ⟨y, hv⟩
  have hd : n ≤ (gilbert (sites ω)).dist a b := by
    simpa [SimpleGraph.dist, hops, a, b, hv] using hy
  obtain ⟨p, hp, hlen⟩ := (SimpleGraph.Reachable.of_dist_ne_zero (by omega :
    (gilbert (sites ω)).dist a b ≠ 0)).exists_path_of_dist
  have hnlen : n ≤ p.length := hlen ▸ hd
  let v : Fin (n+1) → Plane := fun i => (p.getVert i.val).val
  have hzero : v 0 = 0 := by simp [v, a]
  have hi : Function.Injective v := by
    intro i j h
    apply Fin.ext
    apply hp.getVert_injOn (show (i : ℕ) ≤ p.length by omega)
      (show (j : ℕ) ≤ p.length by omega)
    exact Subtype.ext h
  have hsites (i : Fin n) : v i.succ ∈ sites ω := by
    have hv' : v i.succ ∈ vertices (sites ω) := (p.getVert i.succ.val).property
    rcases Set.mem_insert_iff.mp hv' with h|h
    · have he : i.succ = 0 := hi (h.trans hzero.symm)
      exact (Fin.succ_ne_zero _ he).elim
    · exact h
  have hstep (i : Fin n) : dist (v i.castSucc) (v i.succ) < 1 :=
    (p.adj_getVert_succ (show i.val < p.length by omega)).2
  obtain ⟨c, hmem, hc⟩ := trace_of_points ω v hzero hi hsites hstep
  exact Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨hmem, hc⟩⟩

/-- Exponential upper tail for the maximum finite hop distance in the origin cluster.
For λ < 1/9 this decays geometrically with n. -/
theorem measure_longHop_le (lam : ℝ≥0) (n : ℕ) :
    processLaw lam (longHop n) ≤ (9 * (lam : ℝ≥0∞))^n := by
  classical
  rcases n.eq_zero_or_pos with rfl|hn
  · simpa using (prob_le_one (μ := processLaw lam) (s := longHop 0))
  let T := traces (0,0) n
  calc
    _ ≤ processLaw lam (⋃ c ∈ T, demand c) := measure_mono (longHop_subset_cylinders n hn)
    _ ≤ ∑ c ∈ T, processLaw lam (demand c) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _c ∈ T, (lam : ℝ≥0∞)^n := Finset.sum_le_sum (fun c _ => measure_demand_le lam c)
    _ = (T.card : ℝ≥0∞) * (lam : ℝ≥0∞)^n := by simp
    _ ≤ (9 : ℝ≥0∞)^n * (lam : ℝ≥0∞)^n := by
      gcongr
      exact_mod_cast card_traces_le (0,0) n
    _ = _ := (mul_pow _ _ _).symm

theorem measure_chosen_hops_le (lam : ℝ≥0) (Y : Sample → Plane) (n : ℕ) :
    processLaw lam {ω | n ≤ (hops (sites ω) (Y ω)).toNat} ≤ (9 * (lam : ℝ≥0∞))^n :=
  (measure_mono (fun ω (h : n ≤ (hops (sites ω) (Y ω)).toNat) =>
    (show ω ∈ longHop n from ⟨Y ω, h⟩))).trans (measure_longHop_le lam n)

end OMA.S_mo_128912.PoissonPaths
end

/- Module CellMecke -/
section
/-! First-order insertion identities for the genuine independent marked Poisson cells. -/
namespace OMA.S_mo_128912.Mecke

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

noncomputable abbrev markLaw : Measure Mark := (volume : Measure unitInterval).prod volume
noncomputable abbrev sequenceLaw : Measure (ℕ → Mark) := Measure.infinitePi (fun _ : ℕ => markLaw)

private instance (lam : ℝ≥0) : IsProbabilityMeasure (cellLaw lam) := by
  unfold cellLaw
  infer_instance

/-- Replacing one coordinate in a product with an independent copy preserves the joint
law, even for observables depending on infinitely many of the other coordinates. -/
theorem resample_preserving {ι α : Type*} [DecidableEq ι] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (i : ι) :
    MeasurePreserving (fun p : (ι → α) × α => Function.update p.1 i p.2)
      ((Measure.infinitePi (fun _ : ι => μ)).prod μ)
      (Measure.infinitePi (fun _ : ι => μ)) := by
  have hm : Measurable (fun p : (ι → α) × α => Function.update p.1 i p.2) :=
    measurable_update'
  refine ⟨hm, Measure.eq_infinitePi _ (fun S T hT => ?_)⟩
  rw [Measure.map_apply hm (.pi S.countable_toSet (fun k _ => hT k))]
  let U := (↑(S.erase i) : Set ι).pi T
  let V := if i ∈ S then T i else Set.univ
  have hbox : (fun p : (ι → α) × α => Function.update p.1 i p.2) ⁻¹' ((S : Set ι).pi T)
      = U ×ˢ V := by
    ext p
    change (∀ j ∈ S, Function.update p.1 i p.2 j ∈ T j) ↔
      (∀ j ∈ S.erase i, p.1 j ∈ T j) ∧ p.2 ∈ V
    constructor
    · intro h
      refine ⟨fun j hj => ?_, ?_⟩
      · simpa only [Function.update_of_ne (Finset.mem_erase.mp hj).1] using h j (Finset.mem_erase.mp hj).2
      · by_cases hi : i ∈ S
        · simpa [V, hi] using h i hi
        · simp [V, hi]
    · rintro ⟨hr, hi⟩ j hj
      by_cases he : j = i
      · subst j
        simpa [V, hj] using hi
      · rw [Function.update_of_ne he]
        exact hr j (Finset.mem_erase.mpr ⟨he, hj⟩)
  rw [hbox, Measure.prod_prod, show Measure.infinitePi (fun _ : ι => μ) U =
    ∏ j ∈ S.erase i, μ (T j) from Measure.infinitePi_pi _ (fun j hj =>
      hT j)]
  by_cases hi : i ∈ S
  · simpa [V, hi, mul_comm] using (Finset.mul_prod_erase S (fun j => μ (T j)) hi)
  · simp [V, hi]

/-- IID mark sequences are invariant under exchanging two specified indices. -/
theorem swap_marks_preserving (j n : ℕ) :
    MeasurePreserving (fun m : ℕ → Mark => fun k => m (Equiv.swap j n k)) sequenceLaw sequenceLaw := by
  let e := Equiv.swap j n
  have he := Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => markLaw) e
  refine ⟨by fun_prop, ?_⟩
  convert! he using 2
  funext m k
  simpa [e] using (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ℕ => Mark)
    e m (e k)).symm

/-- Set of points if the given cell is supplied separately from its environment. -/
abbrev configuration (ω : Sample) (z : Cell) (n : ℕ) (m : ℕ → Mark) : Set Plane :=
  sites (Function.update ω z (n,m))

theorem mem_configuration (ω : Sample) (z : Cell) (n : ℕ) (m : ℕ → Mark) (x : Plane) :
    x ∈ configuration ω z n m ↔
      (∃ j < n, x = position z (m j)) ∨
      ∃ a ≠ z, ∃ j < (ω a).1, x = position a ((ω a).2 j) := by
  constructor
  · rintro ⟨a,j,hj,hx⟩
    by_cases ha : a = z
    · subst a
      exact Or.inl ⟨j, by simpa using hj, by simpa using hx⟩
    · exact Or.inr ⟨a,ha,j, by simpa [Function.update_of_ne ha] using hj,
        by simpa [Function.update_of_ne ha] using hx⟩
  · rintro (⟨j,hj,hx⟩|⟨a,ha,j,hj,hx⟩)
    · exact ⟨z,j, by simpa using hj, by simpa using hx⟩
    · exact ⟨a,j, by simpa [Function.update_of_ne ha] using hj,
        by simpa [Function.update_of_ne ha] using hx⟩

theorem configuration_swap (ω : Sample) (z : Cell) (n j : ℕ) (hj : j ≤ n) (m : ℕ → Mark) :
    configuration ω z (n+1) (fun k => m (Equiv.swap j n k)) =
      configuration ω z (n+1) m := by
  have hbound (k : ℕ) (hk : k < n+1) : Equiv.swap j n k < n+1 := by
    by_cases h1 : k = j
    · subst k; simp
    by_cases h2 : k = n
    · subst k; simpa using Nat.lt_succ_of_le hj
    simpa [Equiv.swap_apply_of_ne_of_ne h1 h2] using hk
  ext x
  rw [mem_configuration, mem_configuration]
  apply or_congr_left
  constructor
  · rintro ⟨k, hk, hx⟩
    exact ⟨_, hbound k hk, hx⟩
  · rintro ⟨k, hk, hx⟩
    exact ⟨_, hbound k hk, by simpa using hx⟩

theorem configuration_insert (ω : Sample) (z : Cell) (n : ℕ) (m : ℕ → Mark) (u : Mark) :
    configuration ω z (n+1) (Function.update m n u) =
      insert (position z u) (configuration ω z n m) := by
  ext x
  rw [Set.mem_insert_iff, mem_configuration, mem_configuration]
  constructor
  · rintro (⟨k,hk,hx⟩|hr)
    · by_cases he : k = n
      · subst k
        exact Or.inl (by simpa using hx)
      · exact Or.inr (Or.inl ⟨k, by omega, by simpa [Function.update_of_ne he] using hx⟩)
    · exact Or.inr (Or.inr hr)
  · rintro (h|⟨k,hk,hx⟩|hr)
    · exact Or.inl ⟨n,by omega,by simpa using h⟩
    · exact Or.inl ⟨k,by omega,by simpa [Function.update_of_ne (Nat.ne_of_lt hk)] using hx⟩
    · exact Or.inr hr

/-- The elementary Poisson size-bias identity in the measure used by the problem. -/
theorem poisson_size_bias (lam : ℝ≥0) (n : ℕ) :
    (((n+1 : ℕ) : ℝ≥0∞) * poissonMeasure lam {n+1}) =
      (lam : ℝ≥0∞) * poissonMeasure lam {n} := by
  rw [poissonMeasure_singleton, poissonMeasure_singleton,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  rw [← ENNReal.ofReal_natCast (n+1),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

private theorem measurable_fixed (z : Cell) (ω : Sample) (n j : ℕ)
    (F : Mark → Set Plane → ℝ≥0∞)
    (hF : Measurable (fun q : Mark × Sample => F q.1 (sites q.2))) :
    Measurable (fun m : ℕ → Mark => F (m j) (configuration ω z n m)) :=
  hF.comp (show Measurable (fun m : ℕ → Mark => (m j, Function.update ω z (n,m))) by fun_prop)

private theorem measurable_insert_fixed (z : Cell) (ω : Sample) (n : ℕ)
    (F : Mark → Set Plane → ℝ≥0∞)
    (hF : Measurable (fun q : Mark × Sample => F q.1 (sites q.2))) :
    Measurable (fun p : (ℕ → Mark) × Mark =>
      F p.2 (insert (position z p.2) (configuration ω z n p.1))) := by
  have hm := hF.comp (show Measurable (fun p : (ℕ → Mark) × Mark =>
    (p.2, Function.update ω z (n+1, Function.update p.1 n p.2))) by fun_prop)
  change Measurable (fun p : (ℕ → Mark) × Mark => F p.2 (configuration ω z (n+1) (Function.update p.1 n p.2))) at hm
  simpa only [configuration_insert] using hm

/-- Pointed expectation at exactly n+1 points, with all cells outside z arbitrary. -/
theorem fixed_count_insertion (z : Cell) (ω : Sample) (n : ℕ)
    (F : Mark → Set Plane → ℝ≥0∞)
    (hF : Measurable (fun q : Mark × Sample => F q.1 (sites q.2))) :
    (∫⁻ m, ∑ j ∈ Finset.range (n+1), F (m j) (configuration ω z (n+1) m) ∂sequenceLaw)
    = ((n+1 : ℕ) : ℝ≥0∞) * ∫⁻ m, ∫⁻ u, F u (insert (position z u) (configuration ω z n m))
      ∂markLaw ∂sequenceLaw := by
  let f := fun j (m : ℕ → Mark) => F (m j) (configuration ω z (n+1) m)
  have hm (j) : Measurable (f j) := measurable_fixed z ω _ j F hF
  have hswap (j) (hj : j ≤ n) :
      (∫⁻ m, f j m ∂sequenceLaw) = ∫⁻ m, f n m ∂sequenceLaw := by
    rw [← (swap_marks_preserving j n).lintegral_comp (hm j)]
    apply lintegral_congr
    intro m
    simp [f, configuration_swap ω z n j hj]
  have hlast : (∫⁻ m, f n m ∂sequenceLaw) = ∫⁻ m, ∫⁻ u,
      F u (insert (position z u) (configuration ω z n m)) ∂markLaw ∂sequenceLaw := by
    rw [← (resample_preserving markLaw n).lintegral_comp (hm n),
      lintegral_prod (fun p : (ℕ → Mark) × Mark => f n (Function.update p.1 n p.2))
        ((hm n).comp (measurable_update' (a := n))).aemeasurable]
    apply lintegral_congr
    intro m
    apply lintegral_congr
    intro u
    simp [f, configuration_insert]
  change (∫⁻ m, ∑ j ∈ Finset.range (n+1), f j m ∂sequenceLaw) = _
  rw [lintegral_finsetSum _ (fun j _ => hm j)]
  calc
    _ = ∑ _j ∈ Finset.range (n+1), ∫⁻ m, f n m ∂sequenceLaw :=
      Finset.sum_congr rfl (fun j hj => hswap j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    _ = _ := by simp [hlast]

/-- A single Poisson cell in a fixed, unrestricted outside configuration. -/
theorem fixed_environment_insertion (lam : ℝ≥0) (z : Cell) (ω : Sample)
    (F : Mark → Set Plane → ℝ≥0∞)
    (hF : Measurable (fun q : Mark × Sample => F q.1 (sites q.2))) :
    (∫⁻ q : CellSample, ∑ j ∈ Finset.range q.1, F (q.2 j) (configuration ω z q.1 q.2) ∂cellLaw lam)
    = (lam : ℝ≥0∞) * ∫⁻ q : CellSample, ∫⁻ u, F u (insert (position z u) (configuration ω z q.1 q.2))
      ∂markLaw ∂cellLaw lam := by
  let A := fun q : CellSample => ∑ j ∈ Finset.range q.1, F (q.2 j) (configuration ω z q.1 q.2)
  let B := fun q : CellSample => ∫⁻ u, F u (insert (position z u) (configuration ω z q.1 q.2)) ∂markLaw
  have hA : Measurable A := measurable_from_prod_countable_right (fun n =>
    Finset.measurable_fun_sum (Finset.range n) (fun j _ => measurable_fixed z ω n j F hF))
  have hB : Measurable B := measurable_from_prod_countable_right
    (fun n => (measurable_insert_fixed z ω n F hF).lintegral_prod_right')
  change (∫⁻ q, A q ∂(poissonMeasure lam).prod sequenceLaw) =
    (lam : ℝ≥0∞) * ∫⁻ q, B q ∂(poissonMeasure lam).prod sequenceLaw
  rw [lintegral_prod _ hA.aemeasurable, lintegral_prod _ hB.aemeasurable,
    lintegral_countable', lintegral_countable']
  let a := fun n : ℕ => (∫⁻ m, A (n,m) ∂sequenceLaw) * poissonMeasure lam {n}
  let b := fun n : ℕ => (∫⁻ m, B (n,m) ∂sequenceLaw) * poissonMeasure lam {n}
  change ∑' n, a n = (lam : ℝ≥0∞) * ∑' n, b n
  calc
    _ = ∑' n, a (n+1) := by
      calc
        _ = a 0 + ∑' n, a (n+1) := tsum_eq_zero_add' ENNReal.summable
        _ = _ := by simp [a, A]
    _ = ∑' n, (lam : ℝ≥0∞) * b n := by
      apply tsum_congr
      intro n
      dsimp only [a, b, A, B]
      rw [fixed_count_insertion z ω n F hF]
      calc
        _ = ((((n+1 : ℕ) : ℝ≥0∞) * poissonMeasure lam {n+1}) *
          ∫⁻ m, ∫⁻ u, F u (insert (position z u) (configuration ω z n m)) ∂markLaw ∂sequenceLaw) := by ac_rfl
        _ = _ := by rw [poisson_size_bias]; ac_rfl
    _ = _ := ENNReal.tsum_mul_left

end OMA.S_mo_128912.Mecke
end

/- Module WindowMecke -/
section
/-! The first-order Mecke formula for finite windows of the original process.
The test function can inspect the whole configuration. -/
namespace OMA.S_mo_128912.Mecke

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

private instance (lam : ℝ≥0) : IsProbabilityMeasure (cellLaw lam) := by
  unfold cellLaw
  infer_instance

/-- Add an independent mark as the next retained mark in its own unit cell. -/
def addSample (z : Cell) (ω : Sample) (u : Mark) : Sample :=
  Function.update ω z ((ω z).1 + 1, Function.update (ω z).2 (ω z).1 u)

theorem measurable_addSample (z : Cell) :
    Measurable (fun p : Sample × Mark => addSample z p.1 p.2) := by
  let g := fun q : ℕ × (Sample × Mark) =>
    Function.update q.2.1 z (q.1+1, Function.update (q.2.1 z).2 q.1 q.2.2)
  have hm : Measurable g := by
    apply measurable_from_prod_countable_right
    intro n
    dsimp [g]
    fun_prop
  exact hm.comp (show Measurable (fun p : Sample × Mark => ((p.1 z).1,p)) by fun_prop)

@[simp] theorem sites_addSample (z : Cell) (ω : Sample) (u : Mark) :
    sites (addSample z ω u) = insert (position z u) (sites ω) := by
  simpa [configuration, addSample, Function.update_eq_self] using
    (configuration_insert ω z (ω z).1 (ω z).2 u)

noncomputable def cellSum (z : Cell) (F : Mark → Set Plane → ℝ≥0∞) (ω : Sample) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (ω z).1, F ((ω z).2 j) (sites ω)

theorem measurable_cellSum (z : Cell) (F : Mark → Set Plane → ℝ≥0∞)
    (hF : Measurable (fun p : Mark × Sample => F p.1 (sites p.2))) :
    Measurable (cellSum z F) := by
  let g := fun q : ℕ × Sample => ∑ j ∈ Finset.range q.1, F ((q.2 z).2 j) (sites q.2)
  have hg : Measurable g := by
    apply measurable_from_prod_countable_right
    intro n
    exact Finset.measurable_fun_sum (Finset.range n) (fun j _ => hF.comp
      (show Measurable (fun ω : Sample => ((ω z).2 j, ω)) by fun_prop))
  exact hg.comp (show Measurable (fun ω : Sample => ((ω z).1,ω)) by fun_prop)

theorem measurable_palm (z : Cell) (F : Mark → Set Plane → ℝ≥0∞)
    (hF : Measurable (fun p : Mark × Sample => F p.1 (sites p.2))) :
    Measurable (fun p : Sample × Mark => F p.2 (insert (position z p.2) (sites p.1))) := by
  have h := hF.comp (measurable_snd.prodMk (measurable_addSample z))
  simpa only [Function.comp_def, sites_addSample] using h

/-- Mecke insertion in one specified cell of the infinite planar sample. -/
theorem cell_mecke (lam : ℝ≥0) (z : Cell) (F : Mark → Set Plane → ℝ≥0∞)
    (hF : Measurable (fun p : Mark × Sample => F p.1 (sites p.2))) :
    (∫⁻ ω, cellSum z F ω ∂processLaw lam) =
      (lam : ℝ≥0∞) * ∫⁻ u, ∫⁻ ω, F u (insert (position z u) (sites ω)) ∂processLaw lam ∂markLaw := by
  let R := fun ω : Sample => ∫⁻ u, F u (insert (position z u) (sites ω)) ∂markLaw
  have hp := measurable_palm z F hF
  have hR : Measurable R := hp.lintegral_prod_right'
  have resample (g : Sample → ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ ω, g ω ∂processLaw lam) =
        ∫⁻ ω, ∫⁻ q, g (Function.update ω z q) ∂cellLaw lam ∂processLaw lam := by
    calc
      _ = ∫⁻ p : Sample × CellSample, g (Function.update p.1 z p.2)
          ∂(processLaw lam).prod (cellLaw lam) :=
        ((resample_preserving (cellLaw lam) z).lintegral_comp hg).symm
      _ = _ := lintegral_prod _ (hg.comp (measurable_update' (a := z))).aemeasurable
  have hfix (ω : Sample) :
      (∫⁻ q, cellSum z F (Function.update ω z q) ∂cellLaw lam) =
        (lam : ℝ≥0∞) * ∫⁻ q, R (Function.update ω z q) ∂cellLaw lam := by
    simpa [cellSum, R, configuration] using fixed_environment_insertion lam z ω F hF
  calc
    _ = ∫⁻ ω, ∫⁻ q, cellSum z F (Function.update ω z q) ∂cellLaw lam ∂processLaw lam :=
      resample _ (measurable_cellSum z F hF)
    _ = ∫⁻ ω, (lam : ℝ≥0∞) * ∫⁻ q, R (Function.update ω z q) ∂cellLaw lam ∂processLaw lam :=
      lintegral_congr hfix
    _ = (lam : ℝ≥0∞) * ∫⁻ ω, R ω ∂processLaw lam := by
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← resample _ hR]
    _ = _ := congrArg ((lam : ℝ≥0∞) * ·) (lintegral_lintegral_swap hp.aemeasurable)

/-- Finite unions of cells, with a genuinely configuration-dependent global test.
The left side counts marks and the right side integrates the location of an inserted point. -/
theorem finite_window_mecke (lam : ℝ≥0) (S : Finset Cell) (F : Plane → Set Plane → ℝ≥0∞)
    (hF : ∀ z ∈ S, Measurable (fun p : Mark × Sample => F (position z p.1) (sites p.2))) :
    (∫⁻ ω, ∑ z ∈ S, cellSum z (fun u s => F (position z u) s) ω ∂processLaw lam) =
      (lam : ℝ≥0∞) * ∑ z ∈ S, ∫⁻ u, ∫⁻ ω,
        F (position z u) (insert (position z u) (sites ω)) ∂processLaw lam ∂markLaw := by
  rw [lintegral_finsetSum _ (fun z hz => measurable_cellSum z _ (hF z hz)), Finset.mul_sum]
  exact Finset.sum_congr rfl (fun z hz => cell_mecke lam z _ (hF z hz))

end OMA.S_mo_128912.Mecke
end

/- Module PalmArea -/
section
/-! The intensity appearing in the insertion formula is Euclidean area. -/
namespace OMA.S_mo_128912.Mecke

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

def cellSquare (z : Cell) : Set Plane := {x | PoissonPaths.InCell x z}

theorem measurableSet_cellSquare (z : Cell) : MeasurableSet (cellSquare z) := by
  have h (i : Fin 2) : Measurable (fun x : Plane => x i) :=
    (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)
  exact (measurableSet_le measurable_const (h 0)).inter
    ((measurableSet_le (h 0) measurable_const).inter
      ((measurableSet_le measurable_const (h 1)).inter (measurableSet_le (h 1) measurable_const)))

/-- A cell's uniform mark is pushed forward by the exact official position map to
Lebesgue area restricted to the corresponding closed unit square. -/
theorem position_preserving_area (z : Cell) :
    MeasurePreserving (position z) markLaw (volume.restrict (cellSquare z)) := by
  let g := fun p : ℝ × ℝ => (!₂[(z.1 : ℝ) + p.1, (z.2 : ℝ) + p.2] : Plane)
  let U : Set (ℝ × ℝ) := (Icc 0 1) ×ˢ (Icc 0 1)
  have hg : MeasurePreserving g volume volume := by
    have hadd := (measurePreserving_add_left (volume : Measure ℝ) (z.1 : ℝ)).prod
      (measurePreserving_add_left (volume : Measure ℝ) (z.2 : ℝ))
    have hh := (PiLp.volume_preserving_toLp (Fin 2)).comp
      ((volume_preserving_finTwoArrow ℝ).symm.comp hadd)
    convert! hh using 1
  have hpre : g ⁻¹' cellSquare z = U := by
    ext p
    change (((z.1 : ℝ) ≤ z.1+p.1 ∧ z.1+p.1 ≤ z.1+1 ∧
      (z.2 : ℝ) ≤ z.2+p.2 ∧ z.2+p.2 ≤ z.2+1) ↔
      (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ 1)
    simp [and_assoc]
  have hR := hg.restrict_preimage (measurableSet_cellSquare z)
  rw [hpre] at hR
  have hu : MeasurePreserving (fun u : Mark => ((u.1 : ℝ),(u.2 : ℝ))) markLaw
      ((volume : Measure (ℝ × ℝ)).restrict U) := by
    have hi := unitInterval.measurePreserving_coe.prod unitInterval.measurePreserving_coe
    rw [Measure.prod_restrict] at hi
    exact hi
  exact hR.comp hu

/-- Finite-window Mecke in geometric coordinates with planar volume on the right. -/
theorem finite_window_mecke_area (lam : ℝ≥0) (S : Finset Cell) (F : Plane → Set Plane → ℝ≥0∞)
    (hF : ∀ z ∈ S, Measurable (fun p : Mark × Sample => F (position z p.1) (sites p.2)))
    (hG : Measurable (fun x : Plane => ∫⁻ ω, F x (insert x (sites ω)) ∂processLaw lam)) :
    (∫⁻ ω, ∑ z ∈ S, cellSum z (fun u s => F (position z u) s) ω ∂processLaw lam) =
      (lam : ℝ≥0∞) * ∑ z ∈ S, ∫⁻ x in cellSquare z,
        ∫⁻ ω, F x (insert x (sites ω)) ∂processLaw lam ∂volume := by
  rw [finite_window_mecke lam S F hF]
  apply congrArg ((lam : ℝ≥0∞)* ·)
  exact Finset.sum_congr rfl (fun z _ => (position_preserving_area z).lintegral_comp hG)

end OMA.S_mo_128912.Mecke
end

/- Module WindowWitness -/
section
/-! A union bound over random points from the proved insertion formula. -/
namespace OMA.S_mo_128912.Mecke

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

/-- Some retained mark in the finite cell window has the specified full-configuration property. -/
def witnessed (S : Finset Cell) (B : Plane → Set Plane → Prop) : Set Sample :=
  {ω | ∃ z ∈ S, ∃ j < (ω z).1, B (position z ((ω z).2 j)) (sites ω)}

/-- A two-point bound for each inserted location yields a union bound in the true
unconditioned process, with cost λ times the number of unit cells in the window. -/
theorem measure_witnessed_le_ae (lam : ℝ≥0) (S : Finset Cell) (B : Plane → Set Plane → Prop)
    (hB : ∀ z ∈ S, MeasurableSet {p : Mark × Sample | B (position z p.1) (sites p.2)})
    (q : ℝ≥0∞)
    (hpalm : ∀ z ∈ S, ∀ᵐ u : Mark ∂markLaw, processLaw lam
      {ω | B (position z u) (insert (position z u) (sites ω))} ≤ q) :
    processLaw lam (witnessed S B) ≤ (lam : ℝ≥0∞) * S.card * q := by
  classical
  let F := fun x s => if B x s then (1 : ℝ≥0∞) else 0
  have hF z (hz : z ∈ S) : Measurable (fun p : Mark × Sample => F (position z p.1) (sites p.2)) :=
    Measurable.ite (hB z hz) measurable_const measurable_const
  let X := fun ω => ∑ z ∈ S, cellSum z (fun u s => F (position z u) s) ω
  have hX : Measurable X := Finset.measurable_fun_sum _ (fun z hz => measurable_cellSum z _ (hF z hz))
  have hle (ω : Sample) (hω : ω ∈ witnessed S B) : 1 ≤ X ω := by
    obtain ⟨z,hz,j,hj,h⟩ := hω
    have h1 : 1 ≤ cellSum z (fun u s => F (position z u) s) ω := by
      unfold cellSum
      have hsingle := Finset.single_le_sum (s := Finset.range (ω z).1)
        (f := fun k => F (position z ((ω z).2 k)) (sites ω))
        (fun _ _ => zero_le) (Finset.mem_range.mpr hj)
      simpa only [F, if_pos h] using hsingle
    exact h1.trans (Finset.single_le_sum (f := fun a => cellSum a (fun u s => F (position a u) s) ω) (fun _ _ => zero_le) hz)
  have hpoint z (hz : z ∈ S) : ∀ᵐ u : Mark ∂markLaw, (∫⁻ ω,
      F (position z u) (insert (position z u) (sites ω)) ∂processLaw lam) ≤ q := by
    filter_upwards [hpalm z hz] with u hu
    apply le_trans _ hu
    apply lintegral_le_meas
    · intro ω
      by_cases h : B (position z u) (insert (position z u) (sites ω)) <;> simp [F, h]
    · intro ω h
      exact if_neg h
  calc
    _ ≤ ∫⁻ ω, X ω ∂processLaw lam := meas_le_lintegral₀ hX.aemeasurable hle
    _ = (lam : ℝ≥0∞) * ∑ z ∈ S, ∫⁻ u, ∫⁻ ω,
        F (position z u) (insert (position z u) (sites ω)) ∂processLaw lam ∂markLaw :=
      finite_window_mecke lam S F hF
    _ ≤ (lam : ℝ≥0∞) * ∑ _z ∈ S, q := by
      gcongr with z hz
      exact (lintegral_mono_ae (hpoint z hz)).trans_eq (by simp)
    _ = _ := by simp [mul_assoc]

theorem measure_witnessed_le (lam : ℝ≥0) (S : Finset Cell) (B : Plane → Set Plane → Prop)
    (hB : ∀ z ∈ S, MeasurableSet {p : Mark × Sample | B (position z p.1) (sites p.2)})
    (q : ℝ≥0∞) (hpalm : ∀ z ∈ S, ∀ u : Mark, processLaw lam
      {ω | B (position z u) (insert (position z u) (sites ω))} ≤ q) :
    processLaw lam (witnessed S B) ≤ (lam : ℝ≥0∞) * S.card * q :=
  measure_witnessed_le_ae lam S B hB q (fun z hz => Filter.Eventually.of_forall (hpalm z hz))

/-- Unit cells whose closed square can meet the radius-N disk. -/
noncomputable def cellBox (N : ℕ) : Finset Cell :=
  (Finset.Icc (-(N : ℤ)-1) (N : ℤ)) ×ˢ (Finset.Icc (-(N : ℤ)-1) (N : ℤ))

@[simp] theorem card_cellBox (N : ℕ) : (cellBox N).card = (2*N+2)^2 := by
  simp only [cellBox, Finset.card_product, Int.card_Icc, pow_two]
  have h : ((N : ℤ) + 1 - (-((N : ℤ))-1)).toNat = 2*N+2 := by omega
  rw [h]

theorem cellBox_of_near (N : ℕ) (z : Cell) (u : Mark) (h : dist 0 (position z u) ≤ (N : ℝ)) :
    z ∈ cellBox N := by
  let y := position z u
  have hwithin := PoissonPaths.position_inCell z u
  have hc (i : Fin 2) : |y i| ≤ (N : ℝ) := by
    have h0 := (PiLp.dist_apply_le (0 : Plane) y i).trans h
    simpa [Real.dist_eq] using h0
  have bound {k : ℤ} {x : ℝ} (h1 : (k : ℝ) ≤ x) (h2 : x ≤ k+1) (h3 : |x| ≤ (N : ℝ)) :
      k ∈ Finset.Icc (-(N : ℤ)-1) (N : ℤ) := by
    obtain ⟨hl, hu⟩ := abs_le.mp h3
    have hlo : -(N : ℝ)-1 ≤ k := by linarith
    have hhi : (k : ℝ) ≤ N := by linarith
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  exact Finset.mem_product.mpr ⟨bound hwithin.1 hwithin.2.1 (hc 0),
    bound hwithin.2.2.1 hwithin.2.2.2 (hc 1)⟩

end OMA.S_mo_128912.Mecke
end

/- Module NoTangent -/
section
namespace OMA.S_mo_128912.Geometry

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal

private theorem label_position_law (lam : ℝ≥0) (z : Cell) (j : ℕ) :
    MeasurePreserving (fun ω : Sample => position z ((ω z).2 j)) (processLaw lam)
      (volume.restrict (Mecke.cellSquare z)) := by
  let _ : IsProbabilityMeasure (cellLaw lam) := by unfold cellLaw; infer_instance
  have hc : MeasurePreserving (fun ω : Sample => ω z) (processLaw lam) (cellLaw lam) :=
    measurePreserving_eval_infinitePi _ _
  have hm : MeasurePreserving (Prod.snd : CellSample → (ℕ → Mark)) (cellLaw lam) Mecke.sequenceLaw :=
    measurePreserving_snd
  have he : MeasurePreserving (fun f : ℕ → Mark => f j) Mecke.sequenceLaw Mecke.markLaw :=
    measurePreserving_eval_infinitePi _ _
  exact ((Mecke.position_preserving_area z).comp he).comp (hm.comp hc)

/-- No sampled site is on the unit circle centered at any fixed point. -/
theorem ae_sites_avoid_unit_sphere (lam : ℝ≥0) (o : Plane) :
    ∀ᵐ ω ∂processLaw lam, ∀ y ∈ sites ω, dist o y ≠ 1 := by
  have each (z : Cell) (j : ℕ) : ∀ᵐ ω ∂processLaw lam, position z ((ω z).2 j) ∉ sphere o 1 := by
    rw [ae_iff]
    simp only [not_not]
    change processLaw lam ((fun ω => position z ((ω z).2 j)) ⁻¹' (sphere o 1)) = 0
    rw [(label_position_law lam z j).measure_preimage isClosed_sphere.measurableSet.nullMeasurableSet]
    exact (Measure.restrict_le_self (μ := volume) (s := Mecke.cellSquare z) (sphere o 1)).trans_eq
      (Measure.addHaar_sphere (volume : Measure Plane) o 1) |>.antisymm zero_le
  filter_upwards [ae_all_iff.2 (fun z => ae_all_iff.2 (each z))] with ω h
  rintro _ ⟨z,j,_,rfl⟩
  simpa only [mem_sphere, dist_comm o] using h z j

private def hasUnitNeighbor (x : Plane) (S : Set Plane) : Prop := ∃ y ∈ S, dist x y = 1

private theorem measurable_unit_pair (z : Cell) :
    MeasurableSet {p : Mark × Sample | hasUnitNeighbor (position z p.1) (sites p.2)} := by
  have heq : {p : Mark × Sample | hasUnitNeighbor (position z p.1) (sites p.2)} =
    {p : Mark × Sample | ∃ w j, j < (p.2 w).1 ∧ dist (position z p.1) (position w ((p.2 w).2 j)) = 1} := by
    ext p
    constructor
    · rintro ⟨_,⟨w,j,hj,rfl⟩,h⟩
      exact ⟨w,j,hj,h⟩
    · rintro ⟨w,j,hj,h⟩
      exact ⟨_,⟨w,j,hj,rfl⟩,h⟩
  rw [heq]
  simp only [Set.ofPred_exists]
  refine .iUnion fun w => .iUnion fun j => MeasurableSet.inter ?_ ?_
  · have hw : Measurable (fun v : Mark × Sample => v.2 w) :=
      (measurable_pi_apply w).comp measurable_snd
    exact measurableSet_lt measurable_const hw.fst
  · have hpos (w : Cell) := (Mecke.position_preserving_area w).measurable
    apply measurableSet_eq_fun _ measurable_const
    exact (hpos z |>.comp measurable_fst).dist ((hpos w).comp
      ((measurable_pi_apply j).comp ((measurable_pi_apply w).comp measurable_snd).snd))

/-- The actual homogeneous Poisson sample almost surely has no pair of sites
at distance exactly one. This allows the closed-grain formulation of the
Boolean four-arm event to use the strict edge convention of the problem. -/
theorem ae_no_tangent_sites (lam : ℝ≥0) :
    ∀ᵐ ω ∂processLaw lam, ∀ x ∈ sites ω, ∀ y ∈ sites ω, dist x y ≠ 1 := by
  have each (z : Cell) : ∀ᵐ ω ∂processLaw lam, ω ∉ Mecke.witnessed {z} hasUnitNeighbor := by
    rw [ae_iff]
    simp only [not_not]
    change processLaw lam (Mecke.witnessed {z} hasUnitNeighbor) = 0
    apply le_antisymm _ zero_le
    have h := Mecke.measure_witnessed_le lam {z} hasUnitNeighbor
      (fun w _ => measurable_unit_pair w) 0 (fun w _ u => ?_)
    · simpa using h
    · apply le_of_eq
      apply measure_mono_null (t := {ω | ¬ ∀ y ∈ sites ω, dist (position w u) y ≠ 1})
      · rintro ω ⟨y,hy,hd⟩ havoid
        rcases hy with hself | hsite
        · simp [hself] at hd
        · exact havoid _ hsite hd
      · exact ae_iff.mp (ae_sites_avoid_unit_sphere lam (position w u))
  filter_upwards [ae_all_iff.2 each] with ω h
  rintro x ⟨z,j,hj,rfl⟩ y hy hd
  exact h z ⟨z,by simp,j,hj,y,hy,hd⟩

end OMA.S_mo_128912.Geometry
end

/- Module LocalThinning -/
section
/-! Exact costs of adaptive deletion on a bounded cell window, and exponential
moments of the number of labels in that window under the given Poisson law. -/

namespace OMA.S_mo_128912.Geometry

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

abbrev Label := Cell × ℕ
abbrev Coins := Label → Bool

noncomputable def fairBits : Measure Coins :=
  Measure.infinitePi (fun _ : Label => uniformOn (Set.univ : Set Bool))

private instance : IsProbabilityMeasure fairBits := by unfold fairBits; infer_instance

/-- An arbitrary prescribed decision for each of N distinct labels has probability 2⁻ᴺ. -/
theorem prescribed_retention_probability (F : Finset Label) (keep : Label → Bool) :
    fairBits {b | ∀ i ∈ F, b i = keep i} = (2 : ℝ≥0∞)⁻¹ ^ F.card := by
  change fairBits ((F : Set Label).pi (fun i => {keep i})) = _
  rw [fairBits, Measure.infinitePi_pi (fun _ : Label => uniformOn (Set.univ : Set Bool))
    (s := F) (t := fun i => {keep i}) (fun _ _ => measurableSet_singleton _)]
  have hm (i : Label) : uniformOn (Set.univ : Set Bool) {keep i} = (2 : ℝ≥0∞)⁻¹ := by
    rw [uniformOn_univ]
    simp
  simp only [hm, Finset.prod_const]

/-- The chosen pattern, including the set of labels that need to be fixed, can
depend on the whole original configuration. No measurable particular pattern
selector is required, since the estimate is fibrewise. -/
theorem adaptive_surgery_cost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    {A : Set Ω} (hA : MeasurableSet A) {E : Set (Ω × Coins)} (hE : MeasurableSet E)
    (N : Ω → ℕ)
    (force : ∀ ω ∈ A, ∃ (F : Finset Label) (keep : Label → Bool), F.card ≤ N ω ∧
      {b | ∀ i ∈ F, b i = keep i} ⊆ Prod.mk ω ⁻¹' E) :
    ∫⁻ ω in A, (2 : ℝ≥0∞)⁻¹ ^ N ω ∂μ ≤ (μ.prod fairBits) E := by
  rw [Measure.prod_apply hE]
  apply (setLIntegral_mono' hA ?_).trans (setLIntegral_le_lintegral A _)
  intro ω hω
  obtain ⟨F, keep, hcard, hf⟩ := force ω hω
  calc
    (2 : ℝ≥0∞)⁻¹ ^ N ω ≤ (2 : ℝ≥0∞)⁻¹ ^ F.card :=
      pow_le_pow_right_of_le_one' (by norm_num) hcard
    _ = fairBits {b | ∀ i ∈ F, b i = keep i} := (prescribed_retention_probability F keep).symm
    _ ≤ _ := measure_mono hf

/-- Sum of the actual Poisson counts in a finite collection of unit cells. -/
def windowCount (F : Finset Cell) (ω : Sample) : ℕ := ∑ z ∈ F, (ω z).1

theorem measurable_windowCount (F : Finset Cell) : Measurable (windowCount F) := by
  unfold windowCount
  fun_prop

private instance (lam : ℝ≥0) : IsProbabilityMeasure (cellLaw lam) := by
  unfold cellLaw
  infer_instance

/-- Exact exponential tilt of a Poisson singleton between intensities λ and tλ. -/
theorem poisson_tilt_singleton (lam t : ℝ≥0) (n : ℕ) :
    (t : ℝ≥0∞)^n * poissonMeasure lam {n} =
      ENNReal.ofReal (Real.exp (((t : ℝ) - 1) * (lam : ℝ))) * poissonMeasure (t * lam) {n} := by
  rw [poissonMeasure_singleton, poissonMeasure_singleton, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  rw [mul_pow]
  have hpow := Real.exp_add (((t : ℝ) - 1) * (lam : ℝ)) (-((t : ℝ) * (lam : ℝ)))
  have he : Real.exp (((t : ℝ) - 1) * (lam : ℝ)) * Real.exp (-((t : ℝ) * (lam : ℝ))) =
      Real.exp (-(lam : ℝ)) := by rw [← hpow]; congr 1; ring
  rw [← he]
  ring

theorem poisson_probability_generating_function (lam t : ℝ≥0) :
    ∫⁻ n : ℕ, (t : ℝ≥0∞)^n ∂poissonMeasure lam =
      ENNReal.ofReal (Real.exp (((t : ℝ) - 1) * (lam : ℝ))) := by
  rw [lintegral_countable']
  simp_rw [poisson_tilt_singleton]
  rw [ENNReal.tsum_mul_left]
  have hm : ∑' n : ℕ, poissonMeasure (t * lam) {n} = 1 := by
    simpa using (lintegral_countable' (μ := poissonMeasure (t * lam))
      (fun _ : ℕ => (1 : ℝ≥0∞))).symm
  rw [hm, mul_one]

theorem window_probability_generating_function (lam t : ℝ≥0) (F : Finset Cell) :
    ∫⁻ ω, (t : ℝ≥0∞)^(windowCount F ω) ∂processLaw lam =
      (ENNReal.ofReal (Real.exp (((t : ℝ) - 1) * (lam : ℝ)))) ^ F.card := by
  classical
  let D (c : CellSample) := (t : ℝ≥0∞)^c.1
  have hD : Measurable D :=
    (Measurable.of_discrete : Measurable (fun n : ℕ => (t : ℝ≥0∞)^n)).comp measurable_fst
  have hsingle : ∫⁻ c, D c ∂cellLaw lam =
      ENNReal.ofReal (Real.exp (((t : ℝ) - 1) * (lam : ℝ))) := by
    calc
      _ = ∫⁻ n : ℕ, (t : ℝ≥0∞)^n ∂poissonMeasure lam :=
        (measurePreserving_fst (μ := poissonMeasure lam)
          (ν := Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval).prod volume))).lintegral_comp
            (Measurable.of_discrete)
      _ = _ := poisson_probability_generating_function lam t
  let Y (f : F → CellSample) := ∏ i : F, D (f i)
  have hY : Measurable Y := by unfold Y; fun_prop
  have hrestrict (ω : Sample) : (t : ℝ≥0∞)^windowCount F ω = Y (F.restrict ω) := by
    symm
    change ∏ i : F, (t : ℝ≥0∞) ^ (ω i).1 = _
    rw [Finset.prod_coe_sort F (fun z : Cell => (t : ℝ≥0∞)^((ω z).1)), Finset.prod_pow_eq_pow_sum]
    rfl
  simp_rw [hrestrict]
  change (∫⁻ ω, Y (F.restrict ω) ∂Measure.infinitePi (fun _ : Cell => cellLaw lam)) = _
  rw [lintegral_restrict_infinitePi (fun _ : Cell => cellLaw lam) hY]
  change (∫⁻ f : F → CellSample, ∏ i ∈ Finset.univ, D (f i) ∂Measure.pi
    (fun _ : F => cellLaw lam)) = _
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun i (f : F → CellSample) => D (f i))
    (iIndepFun_pi (fun _ : F => hD.aemeasurable))
    (fun i => hD.comp (measurable_pi_apply i))]
  have each (i : F) : ∫⁻ f : F → CellSample, D (f i) ∂Measure.pi (fun _ : F => cellLaw lam) =
      ENNReal.ofReal (Real.exp (((t : ℝ) - 1) * (lam : ℝ))) :=
    ((measurePreserving_eval (fun _ : F => cellLaw lam) i).lintegral_comp hD).trans hsingle
  simp [each]

/-- Hölder's inequality controls the loss on an arbitrary event, without any
independence between the event and the number of points that need to be fixed. -/
theorem holder_surgery_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Set Ω) (N : Ω → ℕ) (hN : Measurable N) {p q : ℝ} (hpq : p.HolderConjugate q) :
    μ A ≤ (∫⁻ ω in A, (2 : ℝ≥0∞)⁻¹ ^ N ω ∂μ)^(1 / p) *
      (∫⁻ ω, ((2 : ℝ≥0∞)^(q / p))^(N ω) ∂μ)^(1 / q) := by
  let f (n : ℕ) := (2 : ℝ≥0∞) ^ (-(1 / p) * (n : ℝ))
  let g (n : ℕ) := (2 : ℝ≥0∞) ^ ((1 / p) * (n : ℝ))
  have hfg (n : ℕ) : f n * g n = 1 := by
    dsimp [f, g]
    rw [← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
    ring_nf
    simp
  have hf (n : ℕ) : (f n)^p = (2 : ℝ≥0∞)⁻¹ ^ n := by
    dsimp [f]
    rw [← ENNReal.rpow_mul]
    have h : -(1 / p) * (n : ℝ) * p = -(n : ℝ) := by field_simp [hpq.ne_zero]
    rw [h, ENNReal.rpow_neg, ENNReal.rpow_natCast, ENNReal.inv_pow]
  have hg (n : ℕ) : (g n)^q = ((2 : ℝ≥0∞)^(q / p))^n := by
    dsimp [g]
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 1
    ring
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict A) hpq
    ((Measurable.of_discrete (f := f)).comp hN).aemeasurable
    ((Measurable.of_discrete (f := g)).comp hN).aemeasurable
  change (∫⁻ ω in A, f (N ω) * g (N ω) ∂μ) ≤
    (∫⁻ ω in A, (f (N ω))^p ∂μ)^(1/p) * (∫⁻ ω in A, (g (N ω))^q ∂μ)^(1/q) at hH
  simp_rw [hfg, hf, hg] at hH
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul] at hH
  apply hH.trans
  exact mul_le_mul_right (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral A _) (div_nonneg zero_le_one hpq.symm.nonneg)) _

/-- The Holder estimate needs only an upper bound on the integrated section
cost. It therefore also applies to a measurable cover of an arbitrary arm set. -/
theorem finite_window_cost_bound (lam : ℝ≥0) (F : Finset Cell) (A : Set Sample)
    {p q : ℝ} (hpq : p.HolderConjugate q) (w : ℝ≥0∞)
    (hc : (∫⁻ ω in A, (2 : ℝ≥0∞)⁻¹ ^ windowCount F ω ∂processLaw lam) ≤ w) :
    (processLaw lam A)^p ≤ w *
      ((ENNReal.ofReal (Real.exp ((((2 : ℝ)^(q / p)) - 1) * (lam : ℝ))))^F.card)^(p / q) := by
  have hqp : 0 ≤ q / p := div_nonneg hpq.symm.nonneg hpq.nonneg
  let t : ℝ≥0 := (2 : ℝ≥0)^(q / p)
  have ht : (t : ℝ≥0∞) = (2 : ℝ≥0∞)^(q / p) := ENNReal.coe_rpow_of_nonneg _ hqp
  have htr : (t : ℝ) = (2 : ℝ)^(q / p) := NNReal.coe_rpow _ _
  let M := (ENNReal.ofReal (Real.exp ((((2 : ℝ)^(q / p)) - 1) * (lam : ℝ))))^F.card
  have hm : (∫⁻ ω, ((2 : ℝ≥0∞)^(q / p))^(windowCount F ω) ∂processLaw lam) = M := by
    rw [← ht, window_probability_generating_function, htr]
  have hh := holder_surgery_bound (processLaw lam) A (windowCount F) (measurable_windowCount F) hpq
  rw [hm] at hh
  have hs := hh.trans (mul_le_mul_left (ENNReal.rpow_le_rpow hc (div_nonneg zero_le_one hpq.nonneg)) _)
  have hpow := ENNReal.rpow_le_rpow hs hpq.nonneg
  rw [ENNReal.mul_rpow_of_nonneg _ _ hpq.nonneg, ← ENNReal.rpow_mul,
    one_div_mul_cancel hpq.ne_zero, ENNReal.rpow_one, ← ENNReal.rpow_mul] at hpow
  have he : 1 / q * p = p / q := by ring
  rw [he] at hpow
  exact hpow

/-- An event obtained by a configuration-dependent deletion keeps every exponent
up to an arbitrarily small multiplicative loss p>1. The constant is the exact
moment of the true finite-window Poisson count. -/
theorem finite_window_surgery_bound (lam : ℝ≥0) (F : Finset Cell)
    {A : Set Sample} (hA : MeasurableSet A) {E : Set (Sample × Coins)} (hE : MeasurableSet E)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    (force : ∀ ω ∈ A, ∃ (J : Finset Label) (keep : Label → Bool), J.card ≤ windowCount F ω ∧
      {b | ∀ i ∈ J, b i = keep i} ⊆ Prod.mk ω ⁻¹' E) :
    (processLaw lam A)^p ≤ ((processLaw lam).prod fairBits) E *
      ((ENNReal.ofReal (Real.exp ((((2 : ℝ)^(q / p)) - 1) * (lam : ℝ))))^F.card)^(p / q) := by
  exact finite_window_cost_bound lam F A hpq _
    (adaptive_surgery_cost (processLaw lam) hA hE (windowCount F) force)

end OMA.S_mo_128912.Geometry
end

/- Module CoinCounts -/
section
namespace OMA.S_mo_128912.Geometry

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal BigOperators

def retained (F : Finset Label) (b : Coins) : Finset Label := F.filter (fun i => b i = true)

private theorem retained_eq_pattern (F J : Finset Label) (hJ : J ⊆ F) :
    {b | retained F b = J} = {b | ∀ i ∈ F, b i = decide (i ∈ J)} := by
  classical
  ext b
  constructor
  · intro h i hi
    have hset : retained F b = J := h
    have he : b i = true ↔ i ∈ J := by rw [← hset]; simp [retained, hi]
    cases hb : b i <;> by_cases hj : i ∈ J <;> simp_all
  · intro h
    apply Finset.ext
    intro i
    by_cases hi : i ∈ F
    · simp [retained, hi, h i hi]
    · have hj : i ∉ J := fun hm => hi (hJ hm)
      simp [retained, hi, hj]

theorem retained_set_probability (F J : Finset Label) (hJ : J ⊆ F) :
    fairBits {b | retained F b = J} = (2 : ℝ≥0∞)⁻¹ ^ F.card := by
  rw [retained_eq_pattern F J hJ]
  exact prescribed_retention_probability F _

theorem retained_card_probability (F : Finset Label) (k : ℕ) :
    fairBits {b | (retained F b).card = k} = (F.card.choose k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ F.card := by
  classical
  let T := F.powersetCard k
  have hsets : {b | (retained F b).card = k} = ⋃ J : T, {b | retained F b = J.val} := by
    ext b
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro h
      exact ⟨⟨retained F b, Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, h⟩⟩, rfl⟩
    · rintro ⟨J, h⟩
      rw [h]
      exact (Finset.mem_powersetCard.mp J.property).2
  have hm (J : T) : MeasurableSet {b | retained F b = J.val} := by
    rw [retained_eq_pattern F J.val (Finset.mem_powersetCard.mp J.property).1]
    exact .pi F.countable_toSet (fun i _ => measurableSet_singleton (decide (i ∈ J.val)))
  have hdis : Pairwise (Disjoint on fun J : T => {b | retained F b = J.val}) := by
    intro i j hij
    exact Set.disjoint_left.mpr (fun _ hi hj => hij (Subtype.ext (hi.symm.trans hj)))
  rw [hsets, measure_iUnion hdis hm, tsum_fintype]
  have each (J : T) := retained_set_probability F J.val (Finset.mem_powersetCard.mp J.property).1
  simp only [each, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_coe]
  rw [Finset.card_powersetCard]

/-- Marking r+b local Poisson points by independent fair coins factorises
the joint count mass into two independent half-intensity Poisson masses. -/
theorem split_count_mass (lam : ℝ≥0) (r b : ℕ) :
    poissonMeasure lam {r+b} * ((r+b).choose r : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹^(r+b) =
      poissonMeasure (lam/2) {r} * poissonMeasure (lam/2) {b} := by
  have hrb : ((r+b).choose r : ℝ) * (r.factorial : ℝ) * (b.factorial : ℝ) =
      (r+b).factorial := by
        rw [Nat.choose_symm_add]
        exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial r b
  have hpow : Real.exp (-(lam : ℝ) / 2) * Real.exp (-(lam : ℝ) / 2) =
      Real.exp (-(lam : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  rw [poissonMeasure_singleton, poissonMeasure_singleton, poissonMeasure_singleton]
  have hzero : 0 ≤ (2 : ℝ)⁻¹ := by norm_num
  have hcoef : ENNReal.ofReal ((2 : ℝ)⁻¹^(r+b)) = (2 : ℝ≥0∞)⁻¹^(r+b) := by
    rw [ENNReal.ofReal_pow hzero, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [← hcoef, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  rw [← hrb, ← hpow, pow_add, pow_add, div_pow, div_pow]
  have hc : (0 : ℝ) < (r+b).choose r := by exact_mod_cast Nat.choose_pos (Nat.le_add_right r b)
  have hrf : (0 : ℝ) < r.factorial := by positivity
  have hbf : (0 : ℝ) < b.factorial := by positivity
  rw [neg_div] at *
  field_simp [div_pow]
  simp only [one_div, inv_pow]
  field_simp

/-- Integrating the conditional binomial split over the actual Poisson count
gives the Poisson mass at half intensity, for every retained count k. -/
theorem mixed_retained_count (lam : ℝ≥0) (k : ℕ) :
    (∑' n : ℕ, poissonMeasure lam {n} * (n.choose k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹^n) =
      poissonMeasure (lam/2) {k} := by
  let f (n : ℕ) := poissonMeasure lam {n} * (n.choose k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹^n
  change ∑' n, f n = _
  rw [← (ENNReal.summable : Summable (fun j : ℕ => f (j+k))).sum_add_tsum_nat_add' (f := f) (k := k)]
  have hpre : ∑ n ∈ Finset.range k, f n = 0 := Finset.sum_eq_zero (fun n hn => by
    simp [f, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hn)])
  rw [hpre, zero_add]
  have hsplit (j : ℕ) : f (j+k) = poissonMeasure (lam/2) {k} * poissonMeasure (lam/2) {j} := by
    simpa [f, Nat.add_comm j k] using split_count_mass lam k j
  simp_rw [hsplit]
  rw [ENNReal.tsum_mul_left]
  have hm : ∑' n : ℕ, poissonMeasure (lam/2) {n} = 1 := by
    simpa using (lintegral_countable' (μ := poissonMeasure (lam/2)) (fun _ : ℕ => (1 : ℝ≥0∞))).symm
  rw [hm, mul_one]

end OMA.S_mo_128912.Geometry
end

/- Module RetainedMarks -/
section
/-! Re-indexing the actual independent mark stream after a finite deletion. -/

namespace OMA.S_mo_128912.Geometry

open MeasureTheory ProbabilityTheory Set Function

/-- Every injective deterministic subsequence of independent identically distributed
coordinates has exactly the same infinite product law. -/
theorem iid_injective_precomp {I J X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (e : I → J) (he : Injective e) :
    MeasurePreserving (fun f : J → X => fun i => f (e i))
      (Measure.infinitePi fun _ : J => μ) (Measure.infinitePi fun _ : I => μ) := by
  let M := Measure.infinitePi fun _ : J => μ
  have hind : iIndepFun (fun i (f : J → X) => f i) M := by
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)).2
    change M.map id = _
    rw [Measure.map_id]
    unfold M
    congr 1
    funext i
    exact (Measure.infinitePi_map_eval (fun _ : J => μ) i).symm
  have hsub := iIndepFun.precomp he hind
  refine ⟨by fun_prop, ?_⟩
  have h := hsub.map_fun_eq_infinitePi_map (fun i => measurable_pi_apply (e i))
  change (M.map (fun f i => f (e i))) = _ at h
  rw [h]
  congr 1
  funext i
  exact Measure.infinitePi_map_eval (fun _ : J => μ) (e i)

/-- List the retained first-n indices in increasing order, then use the original
tail n,n+1,… to pad the infinite stream. -/
noncomputable def survivingIndex (n : ℕ) (J : Finset ℕ) (j : ℕ) : ℕ :=
  if hj : j < J.card then J.orderEmbOfFin rfl ⟨j, hj⟩ else n + (j - J.card)

theorem survivingIndex_injective {n : ℕ} {J : Finset ℕ} (hJ : J ⊆ Finset.range n) :
    Injective (survivingIndex n J) := by
  intro i j he
  have hlt (k : ℕ) (hk : k < J.card) : J.orderEmbOfFin rfl ⟨k, hk⟩ < n :=
    Finset.mem_range.mp (hJ ((J.orderIsoOfFin rfl) ⟨k, hk⟩).property)
  by_cases hi : i < J.card <;> by_cases hj : j < J.card
  · simp only [survivingIndex, dif_pos hi, dif_pos hj] at he
    exact congrArg Fin.val ((J.orderEmbOfFin rfl).injective he)
  · simp only [survivingIndex, dif_pos hi, dif_neg hj] at he
    have h := hlt i hi
    omega
  · simp only [survivingIndex, dif_neg hi, dif_pos hj] at he
    have h := hlt j hj
    omega
  · simp only [survivingIndex, dif_neg hi, dif_neg hj] at he
    omega

theorem retained_prefix {n : ℕ} (J : Finset ℕ) :
    (survivingIndex n J) '' (Iio J.card : Set ℕ) = (J : Set ℕ) := by
  ext k
  constructor
  · rintro ⟨i, hi, rfl⟩
    change i < J.card at hi
    change survivingIndex n J i ∈ J
    rw [survivingIndex, dif_pos hi]
    exact ((J.orderIsoOfFin rfl) ⟨i, hi⟩).property
  · intro hk
    let j := (J.orderIsoOfFin rfl).symm ⟨k, hk⟩
    refine ⟨j.val, j.isLt, ?_⟩
    rw [survivingIndex, dif_pos j.isLt]
    exact congrArg Subtype.val ((J.orderIsoOfFin rfl).apply_symm_apply ⟨k, hk⟩)

/-- Retaining any prescribed index subset of the sampled marks cannot bias the
sequence of surviving positions. The subset may depend on independent coin
data and on the count before conditioning on it. -/
theorem surviving_mark_stream_law (n : ℕ) (J : Finset ℕ) (hJ : J ⊆ Finset.range n) :
    let m : Measure Mark := (volume : Measure unitInterval).prod volume
    MeasurePreserving (fun f : ℕ → Mark => fun i => f (survivingIndex n J i))
      (Measure.infinitePi fun _ : ℕ => m) (Measure.infinitePi fun _ : ℕ => m) :=
  iid_injective_precomp _ _ (survivingIndex_injective hJ)

end OMA.S_mo_128912.Geometry
end

/- Module CellThinning -/
section
/-! The concrete fair-coin operation on the count and marks of one unit cell. -/

namespace OMA.S_mo_128912.Geometry

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal BigOperators

abbrev BitStream := ℕ → Bool
noncomputable abbrev bitLaw : Measure BitStream :=
  Measure.infinitePi fun _ : ℕ => uniformOn (Set.univ : Set Bool)
noncomputable abbrev markLaw : Measure (ℕ → Mark) :=
  Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval).prod volume

def localBits (z : Cell) (b : Coins) (j : ℕ) : Bool := b (z,j)

theorem localBits_law (z : Cell) : MeasurePreserving (localBits z) fairBits bitLaw :=
  iid_injective_precomp _ (fun j => (z,j)) (fun _ _ h => congrArg Prod.snd h)

/-- Positions of all retained indices among 0,…,n−1. -/
def selectedIndices (n : ℕ) (b : BitStream) : Finset ℕ :=
  (Finset.range n).filter fun i => b i = true

theorem measurable_selectedIndices : Measurable fun p : ℕ × BitStream => selectedIndices p.1 p.2 := by
  apply measurable_from_prod_countable_right
  intro n
  apply measurable_finset_iff.mpr
  intro j
  by_cases hj : j < n
  · simpa [selectedIndices, hj] using
      ((measurable_pi_apply (X := fun _ : ℕ => Bool) j).eq (measurable_const (a := true)))
  · simp [selectedIndices, hj, measurable_const]

theorem selected_count_probability (n k : ℕ) :
    bitLaw {b | (selectedIndices n b).card = k} =
      (n.choose k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ n := by
  let z : Cell := (0,0)
  let e : ℕ ↪ Label := ⟨fun j => (z,j), fun _ _ h => congrArg Prod.snd h⟩
  let F := (Finset.range n).map e
  have meass : Measurable (fun b : BitStream => (selectedIndices n b).card) :=
    (measurable_of_countable (fun J : Finset ℕ => J.card)).comp
      (measurable_selectedIndices.comp (measurable_const.prodMk measurable_id))
  have hm : MeasurableSet {b : BitStream | (selectedIndices n b).card = k} :=
    meass (measurableSet_singleton k)
  have he (b : Coins) : retained F b = (selectedIndices n (localBits z b)).map e := by
    apply Finset.filter_map
  have h := retained_card_probability F k
  rw [← (localBits_law z).map_eq, Measure.map_apply (localBits_law z).measurable hm]
  change fairBits {b | (selectedIndices n (localBits z b)).card = k} = _
  simpa only [he, Finset.card_map, F, Finset.card_range] using h

/-- Encode the retained sites by moving the selected mark indices to the head of
the stream and padding it with the unused independent tail. -/
noncomputable def thinCell (b : BitStream) (s : CellSample) : CellSample :=
  let J := selectedIndices s.1 b
  (J.card, fun j => s.2 (survivingIndex s.1 J j))

theorem measurable_thinCell : Measurable (fun p : CellSample × BitStream => thinCell p.2 p.1) := by
  have hm : Measurable fun p : CellSample × BitStream => selectedIndices p.1.1 p.2 :=
    measurable_selectedIndices.comp (measurable_fst.fst.prodMk measurable_snd)
  apply Measurable.prodMk
  · exact (measurable_of_countable (fun J : Finset ℕ => J.card)).comp hm
  · apply measurable_pi_lambda
    intro j
    have hi : Measurable fun p : CellSample × BitStream => survivingIndex p.1.1 (selectedIndices p.1.1 p.2) j :=
      (measurable_of_countable (fun v : ℕ × Finset ℕ => survivingIndex v.1 v.2 j)).comp
        (measurable_fst.fst.prodMk hm)
    have heval : Measurable fun v : (ℕ → Mark) × ℕ => v.1 v.2 :=
      measurable_from_prod_countable_left fun i => measurable_pi_apply i
    exact heval.comp (measurable_fst.snd.prodMk hi)

theorem thinCell_realizes (b : BitStream) (s : CellSample) (z : Cell) :
    {x : Plane | ∃ j < (thinCell b s).1, x = position z ((thinCell b s).2 j)} =
      {x : Plane | ∃ j < s.1, b j = true ∧ x = position z (s.2 j)} := by
  let J := selectedIndices s.1 b
  have hset := retained_prefix (n := s.1) J
  ext x
  constructor
  · rintro ⟨i, hi, hx⟩
    have hmem : survivingIndex s.1 J i ∈ (J : Set ℕ) :=
      hset ▸ Set.mem_image_of_mem _ (show i ∈ Iio J.card from hi)
    obtain ⟨hk, hb⟩ := Finset.mem_filter.mp hmem
    exact ⟨_, Finset.mem_range.mp hk, hb, hx⟩
  · rintro ⟨j, hj, hb, hx⟩
    have hmem : j ∈ (J : Set ℕ) := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hb⟩
    obtain ⟨i, hi, he⟩ := hset ▸ hmem
    exact ⟨i, hi, hx.trans (congrArg (fun k => position z (s.2 k)) he).symm⟩


theorem mixed_selected_law (lam : ℝ≥0) :
    MeasurePreserving (fun q : ℕ × BitStream => (selectedIndices q.1 q.2).card)
      ((poissonMeasure lam).prod bitLaw) (poissonMeasure (lam/2)) := by
  have hm : Measurable (fun p : ℕ × BitStream => (selectedIndices p.1 p.2).card) :=
    (measurable_of_countable (fun J : Finset ℕ => J.card)).comp measurable_selectedIndices
  refine ⟨hm, Measure.ext_of_singleton (fun k => ?_)⟩
  rw [Measure.map_apply hm (measurableSet_singleton k),
    Measure.prod_apply (hm (measurableSet_singleton k))]
  change (∫⁻ n, bitLaw {b | (selectedIndices n b).card = k} ∂poissonMeasure lam) = _
  simp_rw [selected_count_probability]
  rw [lintegral_countable', ← mixed_retained_count lam k]
  apply tsum_congr
  intro n
  ring

/-- Thinning the actual Poisson count and the actual infinite i.i.d. mark stream
has exactly the original cell law at half intensity. -/
theorem thinCell_law (lam : ℝ≥0) :
    MeasurePreserving (fun p : CellSample × BitStream => thinCell p.2 p.1)
      ((cellLaw lam).prod bitLaw) (cellLaw (lam/2)) := by
  let _ : IsProbabilityMeasure (cellLaw lam) := by unfold cellLaw; infer_instance
  refine ⟨measurable_thinCell, Measure.ext_of_lintegral _ (fun H hH => ?_)⟩
  let G (k : ℕ) := ∫⁻ x, H (k,x) ∂markLaw
  have hmG : Measurable G := measurable_of_countable _
  have hmHC : Measurable fun p : CellSample × BitStream => H (thinCell p.2 p.1) :=
    hH.comp measurable_thinCell
  rw [lintegral_map hH measurable_thinCell, lintegral_prod_symm' _ hmHC]
  calc
    _ = ∫⁻ b, ∫⁻ n, G (selectedIndices n b).card ∂poissonMeasure lam ∂bitLaw := by
      apply lintegral_congr
      intro b
      have hmfix : Measurable fun s : CellSample => H (thinCell b s) :=
        hmHC.comp (measurable_id.prodMk measurable_const)
      change ∫⁻ s, H (thinCell b s) ∂(poissonMeasure lam).prod markLaw = _
      rw [lintegral_prod _ hmfix.aemeasurable]
      apply lintegral_congr
      intro n
      let J := selectedIndices n b
      have hJH : Measurable (fun x : ℕ → Mark => H (J.card, x)) :=
        hH.comp (measurable_const.prodMk measurable_id)
      exact (surviving_mark_stream_law n J (Finset.filter_subset _ _)).lintegral_comp hJH
    _ = ∫⁻ q : ℕ × BitStream, G (selectedIndices q.1 q.2).card ∂(poissonMeasure lam).prod bitLaw :=
      (lintegral_prod_symm' _ (hmG.comp (mixed_selected_law lam).measurable)).symm
    _ = ∫⁻ k, G k ∂poissonMeasure (lam/2) := (mixed_selected_law lam).lintegral_comp hmG
    _ = ∫⁻ c, H c ∂cellLaw (lam/2) := (lintegral_prod _ hH.aemeasurable).symm

end OMA.S_mo_128912.Geometry
end

/- Module WindowLaw -/
section
/-! Comparison of the law with half intensity on a finite block of entire unit
cells against the original law, for events that may involve cells arbitrarily
far from the block. -/

namespace OMA.S_mo_128912.Geometry

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal BigOperators

private instance (lam : ℝ≥0) : IsProbabilityMeasure (cellLaw lam) := by
  unfold cellLaw
  infer_instance

/-- Resampling one coordinate in an infinite product only changes that marginal. -/
theorem refresh_one_law {ι X : Type*} [DecidableEq ι] [MeasurableSpace X]
    (P : ι → Measure X) [∀ i, IsProbabilityMeasure (P i)] (i : ι)
    (ν : Measure X) [IsProbabilityMeasure ν] :
    ((Measure.infinitePi P).prod ν).map (fun a : (ι → X) × X => Function.update a.1 i a.2) =
      Measure.infinitePi (Function.update P i ν) := by
  let inst (j : ι) : IsProbabilityMeasure (Function.update P i ν j) := by
    by_cases h : j = i
    · subst j
      simpa using (inferInstance : IsProbabilityMeasure ν)
    · simpa [Function.update_of_ne h] using (inferInstance : IsProbabilityMeasure (P j))
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply (by fun_prop) (.pi s.countable_toSet (fun j _ => ht j))]
  by_cases hi : i ∈ s
  · have hset : (fun a : (ι → X) × X => Function.update a.1 i a.2) ⁻¹' (s : Set ι).pi t =
        ((s.erase i : Finset ι) : Set ι).pi t ×ˢ t i := by
      ext ⟨x,y⟩
      constructor
      · intro h
        refine ⟨?_, by simpa using h i hi⟩
        intro j hj
        have he := Finset.mem_erase.mp hj
        simpa [Function.update_of_ne he.1] using h j he.2
      · rintro ⟨hx, hy⟩ j hj
        by_cases hji : j = i
        · subst j
          simpa using hy
        · simpa [Function.update_of_ne hji] using hx j (Finset.mem_erase.mpr ⟨hji, hj⟩)
    rw [hset, Measure.prod_prod, Measure.infinitePi_pi P (fun j _ => ht j)]
    rw [← s.prod_erase_mul (fun j => Function.update P i ν j (t j)) hi, Function.update_self]
    congr 1
    exact Finset.prod_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])
  · have hset : (fun a : (ι → X) × X => Function.update a.1 i a.2) ⁻¹' (s : Set ι).pi t =
        ((s : Set ι).pi t) ×ˢ (Set.univ : Set X) := by
      ext ⟨x,y⟩
      constructor
      · intro h
        refine ⟨?_, trivial⟩
        intro j hj
        have hn : j ≠ i := fun he => hi (he ▸ hj)
        simpa [Function.update_of_ne hn] using h j hj
      · rintro ⟨h, _⟩ j hj
        have hn : j ≠ i := fun he => hi (he ▸ hj)
        simpa [Function.update_of_ne hn] using h j hj
    rw [hset, Measure.prod_prod, Measure.infinitePi_pi P (fun j _ => ht j), measure_univ, mul_one]
    exact Finset.prod_congr rfl (fun j hj => by
      rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))])

/-- Any pointwise one-coordinate domination lifts to the infinite product. -/
theorem refreshed_law_le {ι X : Type*} [DecidableEq ι] [MeasurableSpace X]
    (P : ι → Measure X) [∀ i, IsProbabilityMeasure (P i)] (i : ι)
    (ν : Measure X) [IsProbabilityMeasure ν] (c : ℝ≥0∞) (h : ν ≤ c • P i) :
    Measure.infinitePi (Function.update P i ν) ≤ c • Measure.infinitePi P := by
  let f (a : (ι → X) × X) := Function.update a.1 i a.2
  have hf : Measurable f := by unfold f; fun_prop
  have base : ((Measure.infinitePi P).prod (P i)).map f = Measure.infinitePi P := by
    simpa only [Function.update_eq_self] using refresh_one_law P i (P i)
  rw [← refresh_one_law P i ν]
  change ((Measure.infinitePi P).prod ν).map f ≤ _
  calc
    _ ≤ ((Measure.infinitePi P).prod (c • P i)).map f :=
      Measure.map_mono (Measure.prod_mono le_rfl h) hf
    _ = _ := by rw [Measure.prod_smul_right, Measure.map_smul, base]

/-- The single-cell half-intensity law is bounded by exp(λ/2) times the original,
including arbitrary dependence of the measurable test on all mark coordinates. -/
theorem cell_half_law_le (lam : ℝ≥0) :
    cellLaw (lam / 2) ≤ ENNReal.ofReal (Real.exp ((lam : ℝ) / 2)) • cellLaw lam := by
  let C := ENNReal.ofReal (Real.exp ((lam : ℝ) / 2))
  have hp : poissonMeasure (lam / 2) ≤ C • poissonMeasure lam := by
    apply Measure.le_iff.2
    intro S hS
    change poissonMeasure (lam/2) (id ⁻¹' S) ≤ (C • poissonMeasure lam) (id ⁻¹' S)
    rw [← tsum_measure_preimage_singleton (μ := poissonMeasure (lam/2))
      (f := id) S.to_countable (fun i _ => measurableSet_singleton i),
      ← tsum_measure_preimage_singleton (μ := C • poissonMeasure lam)
      (f := id) S.to_countable (fun i _ => measurableSet_singleton i)]
    apply ENNReal.tsum_le_tsum
    intro i
    change poissonMeasure (lam/2) {(i : ℕ)} ≤ C * poissonMeasure lam {(i : ℕ)}
    have ht := poisson_tilt_singleton (lam/2) 2 (i : ℕ)
    have hh : (2 : ℝ≥0) * (lam / 2) = lam := by ring
    rw [hh] at ht
    norm_num [C] at ht ⊢
    calc
      _ = 1 * poissonMeasure (lam/2) {(i : ℕ)} := (one_mul _).symm
      _ ≤ 2^(i : ℕ) * poissonMeasure (lam/2) {(i : ℕ)} :=
        mul_le_mul_left (one_le_pow₀ (by norm_num)) _
      _ = _ := ht
  unfold cellLaw
  rw [← Measure.prod_smul_left]
  exact (Measure.prod_mono hp
    (show Measure.infinitePi (fun _ : ℕ =>
      (volume : Measure unitInterval).prod volume) ≤ _ from le_rfl))

/-- Equal cell laws outside the chosen block and half intensity inside it. -/
noncomputable def halfWindowLaw (lam : ℝ≥0) (F : Finset Cell) : Measure Sample :=
  Measure.infinitePi (fun z : Cell => if z ∈ F then cellLaw (lam/2) else cellLaw lam)

/-- Changing to half intensity on |F| unit cells costs a factor at most
exp(λ/2)^|F| when comparing any measurable event on the whole infinite sample. -/
theorem half_window_law_le (lam : ℝ≥0) (F : Finset Cell) :
    halfWindowLaw lam F ≤ (ENNReal.ofReal (Real.exp ((lam : ℝ) / 2))) ^ F.card • processLaw lam := by
  classical
  let C := ENNReal.ofReal (Real.exp ((lam : ℝ) / 2))
  change halfWindowLaw lam F ≤ C ^ F.card • processLaw lam
  induction F using Finset.induction_on with
  | empty => simp [halfWindowLaw, processLaw]
  | @insert i s hi ih =>
    let P (z : Cell) := if z ∈ s then cellLaw (lam/2) else cellLaw lam
    let inst (z : Cell) : IsProbabilityMeasure (P z) := by
      unfold P
      split <;> infer_instance
    have hpi : P i = cellLaw lam := if_neg hi
    have hupdate : (fun z : Cell => if z ∈ insert i s then cellLaw (lam/2) else cellLaw lam) =
        Function.update P i (cellLaw (lam/2)) := by
      funext z
      by_cases hz : z = i
      · subst z
        simp
      · simp [hz, P]
    change Measure.infinitePi _ ≤ _
    rw [hupdate]
    have hlocal : cellLaw (lam/2) ≤ C • P i := by rw [hpi]; exact cell_half_law_le lam
    apply (refreshed_law_le P i _ C hlocal).trans
    change C • halfWindowLaw lam s ≤ C ^ (insert i s).card • processLaw lam
    rw [Finset.card_insert_of_notMem hi, pow_succ', ← smul_smul]
    exact smul_le_smul_left C ih

end OMA.S_mo_128912.Geometry
end

/- Module ProcessThinning -/
section
/-! The pointwise fair-coin operation on any finite window of cells, applied
to the actual whole-plane sample, including events depending on its exterior. -/

namespace OMA.S_mo_128912.Geometry

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal BigOperators

/-- Regroup two independent product arrays by coordinate. -/
theorem zip_infinite_law {I X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : I → Measure X) (Q : I → Measure Y)
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] :
    MeasurePreserving (fun v : (I → X) × (I → Y) => fun i => (v.1 i, v.2 i))
      ((Measure.infinitePi P).prod (Measure.infinitePi Q))
      (Measure.infinitePi fun i => (P i).prod (Q i)) := by
  classical
  refine ⟨by fun_prop, Measure.eq_infinitePi _ (fun F T hT => ?_)⟩
  have hrestrictP : MeasurePreserving F.restrict (Measure.infinitePi P) (Measure.pi fun i : F => P i) :=
    ⟨measurable_restrict _, Measure.infinitePi_map_restrict P⟩
  have hrestrictQ : MeasurePreserving F.restrict (Measure.infinitePi Q) (Measure.pi fun i : F => Q i) :=
    ⟨measurable_restrict _, Measure.infinitePi_map_restrict Q⟩
  have hzip := (measurePreserving_arrowProdEquivProdArrow X Y F
    (fun i : F => P i) (fun i : F => Q i)).symm
  have hfin : MeasurePreserving (fun v : (I → X) × (I → Y) => fun i : F => (v.1 i, v.2 i))
      ((Measure.infinitePi P).prod (Measure.infinitePi Q)) (Measure.pi fun i : F => (P i).prod (Q i)) :=
    hzip.comp (hrestrictP.prod hrestrictQ)
  let B : Set (F → X × Y) := Set.univ.pi fun i : F => T i
  have hB : MeasurableSet B := .univ_pi fun i => hT i
  rw [Measure.map_apply (by fun_prop) (.pi F.countable_toSet (fun i _ => hT i))]
  have hset : (fun v : (I → X) × (I → Y) => fun i => (v.1 i, v.2 i)) ⁻¹' (F : Set I).pi T =
      (fun v : (I → X) × (I → Y) => fun i : F => (v.1 i, v.2 i)) ⁻¹' B := by
    ext v
    simp [B, mem_pi]
  rw [hset, hfin.measure_preimage hB.nullMeasurableSet]
  dsimp only [B]
  rw [Measure.pi_pi]
  rw [Finset.univ_eq_attach, Finset.prod_attach F (fun i => (P i).prod (Q i) (T i))]

/-- The independently marked process, coded by one mark array and one coin
array per cell. Its whole-plane distribution is the product of the cell laws. -/
theorem marked_cells_law (lam : ℝ≥0) :
    MeasurePreserving (fun w : Sample × Coins => fun z => (w.1 z, localBits z w.2))
      ((processLaw lam).prod fairBits)
      (Measure.infinitePi fun _ : Cell => (cellLaw lam).prod bitLaw) := by
  let _ : IsProbabilityMeasure (cellLaw lam) := by unfold cellLaw; infer_instance
  let _ : IsProbabilityMeasure fairBits := by unfold fairBits; infer_instance
  have hc : MeasurePreserving (fun b : Coins => fun z => localBits z b) fairBits
      (Measure.infinitePi fun _ : Cell => bitLaw) := by
    refine ⟨by unfold localBits; fun_prop, ?_⟩
    exact Measure.infinitePi_map_curry (fun (_ : Cell) (_ : ℕ) => uniformOn (Set.univ : Set Bool))
  exact (zip_infinite_law (fun _ : Cell => cellLaw lam) (fun _ : Cell => bitLaw)).comp
    ((MeasurePreserving.id (processLaw lam)).prod hc)

noncomputable def thinWindow (F : Finset Cell) (w : Sample × Coins) : Sample :=
  fun z => if z ∈ F then thinCell (localBits z w.2) (w.1 z) else w.1 z

/-- The actual whole-plane sample after deletion has the half-intensity law
in F and the unchanged intensity on its complement. -/
theorem thinWindow_law (lam : ℝ≥0) (F : Finset Cell) :
    MeasurePreserving (thinWindow F) ((processLaw lam).prod fairBits) (halfWindowLaw lam F) := by
  let _ : IsProbabilityMeasure (cellLaw lam) := by unfold cellLaw; infer_instance
  let f (z : Cell) (v : CellSample × BitStream) := if z ∈ F then thinCell v.2 v.1 else v.1
  have hm (z : Cell) : Measurable (f z) := by
    by_cases hz : z ∈ F
    · simpa [f,hz] using measurable_thinCell
    · simpa [f,hz] using (measurable_fst (β := BitStream) (α := CellSample))
  have hmap (z : Cell) : ((cellLaw lam).prod bitLaw).map (f z) =
        if z ∈ F then cellLaw (lam/2) else cellLaw lam := by
    by_cases hz : z ∈ F
    · simpa [f,hz] using (thinCell_law lam).map_eq
    · simp [f,hz]
  have h : MeasurePreserving (fun v : Cell → CellSample × BitStream => fun z => f z (v z))
      (Measure.infinitePi fun _ : Cell => (cellLaw lam).prod bitLaw) (halfWindowLaw lam F) := by
    refine ⟨measurable_pi_lambda _ (fun z => (hm z).comp (measurable_pi_apply z)), ?_⟩
    rw [Measure.infinitePi_map_pi _ hm]
    simp_rw [hmap]
    rfl
  exact h.comp (marked_cells_law lam)

theorem sites_thinWindow (F : Finset Cell) (w : Sample × Coins) :
    sites (thinWindow F w) =
      {x | ∃ z j, j < (w.1 z).1 ∧ (z ∈ F → w.2 (z,j) = true) ∧ x = position z ((w.1 z).2 j)} := by
  ext x
  constructor
  · rintro ⟨z, i, hi, hx⟩
    by_cases hz : z ∈ F
    · have hh : x ∈ {x : Plane | ∃ j < (thinCell (localBits z w.2) (w.1 z)).1,
            x = position z ((thinCell (localBits z w.2) (w.1 z)).2 j)} := by
        exact ⟨i, by simpa [thinWindow,hz] using hi, by simpa [thinWindow,hz] using hx⟩
      rw [thinCell_realizes] at hh
      obtain ⟨j,hj,hb,he⟩ := hh
      exact ⟨z,j,hj,fun _ => hb,he⟩
    · exact ⟨z,i,by simpa [thinWindow,hz] using hi,fun h => (hz h).elim,
        by simpa [thinWindow,hz] using hx⟩
  · rintro ⟨z,j,hj,hb,he⟩
    by_cases hz : z ∈ F
    · have hh : x ∈ {x : Plane | ∃ i < (w.1 z).1, (localBits z w.2) i = true ∧
          x = position z ((w.1 z).2 i)} := ⟨j,hj,hb hz,he⟩
      rw [← thinCell_realizes] at hh
      obtain ⟨i,hi,hx⟩ := hh
      exact ⟨z,i,by simpa [thinWindow,hz] using hi,by simpa [thinWindow,hz] using hx⟩
    · exact ⟨z,j,by simpa [thinWindow,hz] using hj,by simpa [thinWindow,hz] using he⟩

end OMA.S_mo_128912.Geometry
end

/- Module SpatialDeletion -/
section
/-! Finite-energy comparison of an event with its full, configuration-dependent
spatial deletion, for the specific count-and-marks model of the problem. -/

namespace OMA.S_mo_128912.Geometry

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal BigOperators

def activeLabels (F : Finset Cell) (ω : Sample) : Finset Label :=
  (F.sigma fun z => Finset.range (ω z).1).map (Equiv.sigmaEquivProd Cell ℕ).toEmbedding

theorem card_activeLabels (F : Finset Cell) (ω : Sample) :
    (activeLabels F ω).card = windowCount F ω := by
  simp [activeLabels, Finset.card_sigma, windowCount]

theorem mem_activeLabels (F : Finset Cell) (ω : Sample) (z : Cell) (i : ℕ) :
    (z,i) ∈ activeLabels F ω ↔ z ∈ F ∧ i < (ω z).1 := by
  change (Equiv.sigmaEquivProd Cell ℕ).toEmbedding ⟨z,i⟩ ∈
      (F.sigma fun z => Finset.range (ω z).1).map (Equiv.sigmaEquivProd Cell ℕ).toEmbedding ↔ _
  simp

/-- A single finite pattern on all actual site indices in the block realizes
the desired spatial deletion exactly, including when several labels happen
to have the same position. -/
theorem force_spatial_deletion (F : Finset Cell) (ω : Sample) (W K : Set Plane)
    (hK : K ⊆ sites ω)
    (hW : ∀ z j, j < (ω z).1 → position z ((ω z).2 j) ∈ W → z ∈ F) :
    ∃ keep : Label → Bool, ∀ b : Coins,
      (∀ i ∈ activeLabels F ω, b i = keep i) →
        sites (thinWindow F (ω,b)) = (sites ω \ W) ∪ K := by
  classical
  let pt (i : Label) := position i.1 ((ω i.1).2 i.2)
  let keep (i : Label) := decide (pt i ∉ W ∨ pt i ∈ K)
  refine ⟨keep, fun b hb => ?_⟩
  rw [sites_thinWindow]
  ext x
  constructor
  · rintro ⟨z,j,hj,hbit,rfl⟩
    by_cases hx : pt (z,j) ∈ W
    · have hz := hW z j hj hx
      have he := hb (z,j) ((mem_activeLabels F ω z j).mpr ⟨hz,hj⟩)
      have ht : keep (z,j) = true := he.symm.trans (hbit hz)
      exact Or.inr ((of_decide_eq_true ht).resolve_left (not_not.mpr hx))
    · exact Or.inl ⟨⟨z,j,hj,rfl⟩,hx⟩
  · intro hx
    have hsite : x ∈ sites ω := hx.elim And.left (fun hk => hK hk)
    obtain ⟨z,j,hj,rfl⟩ := hsite
    refine ⟨z,j,hj,fun hz => ?_,rfl⟩
    change b (z,j) = true
    rw [hb (z,j) ((mem_activeLabels F ω z j).mpr ⟨hz,hj⟩)]
    exact decide_eq_true (hx.elim (fun h => Or.inl h.2) Or.inr)

/-- A measurable event A can force a measurable event B by retaining a
configuration-dependent subset K in a region W covered by a fixed finite
block F. This yields a comparison under the SAME original whole-plane law.
Neither W nor K requires a measurable selector. -/
theorem spatial_deletion_probability (lam : ℝ≥0) (F : Finset Cell)
    {A B : Set Sample} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    (hgeom : ∀ ω ∈ A, ∃ W K : Set Plane, K ⊆ sites ω ∧
      (∀ z j, j < (ω z).1 → position z ((ω z).2 j) ∈ W → z ∈ F) ∧
      ∀ ω' : Sample, sites ω' = (sites ω \ W) ∪ K → ω' ∈ B) :
    (processLaw lam A)^p ≤ processLaw lam B *
      ((ENNReal.ofReal (Real.exp ((lam : ℝ)/2)))^F.card *
      ((ENNReal.ofReal (Real.exp ((((2 : ℝ)^(q/p))-1)*(lam : ℝ))))^F.card)^(p/q)) := by
  let E := thinWindow F ⁻¹' B
  have hwin := thinWindow_law lam F
  have hE : MeasurableSet E := hwin.measurable hB
  have hforce (ω : Sample) (hω : ω ∈ A) : ∃ (J : Finset Label) (keep : Label → Bool),
      J.card ≤ windowCount F ω ∧ {b | ∀ i ∈ J, b i = keep i} ⊆ Prod.mk ω ⁻¹' E := by
    obtain ⟨W,K,hK,hW,hd⟩ := hgeom ω hω
    obtain ⟨keep,hp⟩ := force_spatial_deletion F ω W K hK hW
    exact ⟨activeLabels F ω,keep,(card_activeLabels F ω).le,fun b hb => hd _ (hp b hb)⟩
  have hc := finite_window_surgery_bound lam F hA hE hpq hforce
  have hhalf : ((processLaw lam).prod fairBits) E = halfWindowLaw lam F B :=
    hwin.measure_preimage hB.nullMeasurableSet
  rw [hhalf] at hc
  have hdom := half_window_law_le lam F B
  rw [Measure.smul_apply, smul_eq_mul] at hdom
  let M := ((ENNReal.ofReal (Real.exp ((((2 : ℝ)^(q/p))-1)*(lam : ℝ))))^F.card)^(p/q)
  let C := (ENNReal.ofReal (Real.exp ((lam : ℝ)/2)))^F.card
  apply hc.trans
  change halfWindowLaw lam F B * M ≤ processLaw lam B * (C * M)
  calc
    halfWindowLaw lam F B * M ≤ (C * processLaw lam B) * M := mul_le_mul_left hdom M
    _ = _ := by ac_rfl

end OMA.S_mo_128912.Geometry
end

/- Module OuterSurgery -/
section
/-! A section estimate extends spatial deletion to outer measures, without
assuming a measurable choice of paths or components. -/

namespace OMA.S_mo_128912.Geometry

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

/-- A strictly positive finite constant independent of the outer arm radius. -/
noncomputable def deletionConstant (lam : ℝ≥0) (F : Finset Cell) (p q : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (Real.exp ((lam : ℝ)/2)))^F.card *
    ((ENNReal.ofReal (Real.exp ((((2 : ℝ)^(q/p))-1)*(lam : ℝ))))^F.card)^(p/q)

theorem deletionConstant_pos (lam : ℝ≥0) (F : Finset Cell) {p q : ℝ} (hpq : p.HolderConjugate q) :
    0 < deletionConstant lam F p q := by
  unfold deletionConstant
  exact ENNReal.mul_pos (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') (by
    apply ne_of_gt
    exact ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr
      (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'))
      (div_nonneg hpq.nonneg hpq.symm.nonneg))

theorem deletionConstant_ne_top (lam : ℝ≥0) (F : Finset Cell) {p q : ℝ} (hpq : p.HolderConjugate q) :
    deletionConstant lam F p q ≠ ⊤ := by
  unfold deletionConstant
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (div_nonneg hpq.nonneg hpq.symm.nonneg)
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))

/-- The probabilities here are outer measures if A or B is not measurable.
The comparison holds for arbitrary sets. -/
theorem outer_spatial_deletion (lam : ℝ≥0) (F : Finset Cell) (A B : Set Sample)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    (hgeom : ∀ ω ∈ A, ∃ W K : Set Plane, K ⊆ sites ω ∧
      (∀ z j, j < (ω z).1 → position z ((ω z).2 j) ∈ W → z ∈ F) ∧
      ∀ ω' : Sample, sites ω' = (sites ω \ W) ∪ K → ω' ∈ B) :
    (processLaw lam A)^p ≤ processLaw lam B * deletionConstant lam F p q := by
  let _ : IsProbabilityMeasure fairBits := by unfold fairBits; infer_instance
  let P := processLaw lam
  let D := toMeasurable P B
  let E := thinWindow F ⁻¹' D
  let cost (ω : Sample) := (2 : ℝ≥0∞)⁻¹ ^ windowCount F ω
  let sec (ω : Sample) := fairBits (Prod.mk ω ⁻¹' E)
  let good := {ω : Sample | cost ω ≤ sec ω}
  have hD : MeasurableSet D := measurableSet_toMeasurable P B
  have hwin := thinWindow_law lam F
  have hE : MeasurableSet E := hwin.measurable hD
  have hg : MeasurableSet good := measurableSet_le
    ((measurable_of_countable (fun n : ℕ => (2 : ℝ≥0∞)⁻¹ ^ n)).comp (measurable_windowCount F))
    (measurable_measure_prodMk_left (ν := fairBits) hE)
  have hsub : A ⊆ good := by
    intro ω hω
    obtain ⟨W,K,hK,hW,hb⟩ := hgeom ω hω
    obtain ⟨keep,hkeep⟩ := force_spatial_deletion F ω W K hK hW
    change (2 : ℝ≥0∞)⁻¹ ^ windowCount F ω ≤ fairBits (Prod.mk ω ⁻¹' E)
    rw [← card_activeLabels F ω, ← prescribed_retention_probability (activeLabels F ω) keep]
    exact measure_mono fun b h => subset_toMeasurable P B (hb _ (hkeep b h))
  have hcost : (∫⁻ ω in good, cost ω ∂P) ≤ (P.prod fairBits) E := by
    rw [Measure.prod_apply hE]
    exact (setLIntegral_mono' hg (show ∀ ω ∈ good, cost ω ≤ sec ω from fun _ h => h)).trans
      (setLIntegral_le_lintegral good sec)
  have hc := finite_window_cost_bound lam F good hpq _ hcost
  have hhalf : (P.prod fairBits) E = halfWindowLaw lam F D := hwin.measure_preimage hD.nullMeasurableSet
  rw [hhalf] at hc
  have hdom := half_window_law_le lam F D
  rw [Measure.smul_apply, smul_eq_mul] at hdom
  change halfWindowLaw lam F D ≤ _ * P (toMeasurable P B) at hdom
  rw [measure_toMeasurable] at hdom
  let M := ((ENNReal.ofReal (Real.exp ((((2 : ℝ)^(q/p))-1)*(lam : ℝ))))^F.card)^(p/q)
  let C := (ENNReal.ofReal (Real.exp ((lam : ℝ)/2)))^F.card
  apply (ENNReal.rpow_le_rpow (measure_mono hsub) hpq.nonneg).trans
  apply hc.trans
  change halfWindowLaw lam F D * M ≤ P B * (C*M)
  calc
    _ ≤ (C * P B) * M := mul_le_mul_left hdom M
    _ = _ := by ac_rfl

end OMA.S_mo_128912.Geometry
end

/- Module SparseThreshold -/
section
/-! The lower bound on the critical intensity follows from the actual process
and its geometric hop tail, for every sample of locally finite marks. -/

namespace OMA.S_mo_128912.PoissonPaths

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- A finite Euclidean window meets finitely many of the augmented sites for
every sample, including samples having repeated positions on cell boundaries. -/
theorem finite_window (ω : Sample) (N : ℕ) :
    {x : Plane | x ∈ vertices (sites ω) ∧ dist 0 x ≤ (N : ℝ)}.Finite := by
  classical
  let I := Finset.Icc (-(N : ℤ) - 1) (N : ℤ)
  let Z : Finset Cell := I ×ˢ I
  let V := Z.biUnion fun z => (Finset.range (ω z).1).image
    (fun j => position z ((ω z).2 j))
  apply (V.finite_toSet.insert 0).subset
  rintro x ⟨hx, hd⟩
  rcases Set.mem_insert_iff.mp hx with rfl|h
  · exact Set.mem_insert _ _
  · obtain ⟨z, j, hj, rfl⟩ := h
    let y := position z ((ω z).2 j)
    have hwithin : InCell y z := position_inCell z _
    have hc (i : Fin 2) : |y i| ≤ (N : ℝ) := by
      have h0 := (PiLp.dist_apply_le (0 : Plane) y i).trans hd
      simpa [Real.dist_eq] using h0
    have memI {k : ℤ} {x : ℝ} (h1 : (k : ℝ) ≤ x) (h2 : x ≤ k + 1)
        (h3 : |x| ≤ (N : ℝ)) : k ∈ I := by
      obtain ⟨hl,hu⟩ := abs_le.mp h3
      have hlo : -(N : ℝ) - 1 ≤ k := by linarith
      have hhi : (k : ℝ) ≤ N := by linarith
      apply Finset.mem_Icc.mpr
      exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    apply Set.mem_insert_of_mem
    apply Finset.mem_biUnion.mpr
    refine ⟨z, Finset.mem_product.mpr ⟨memI hwithin.1 hwithin.2.1 (hc 0),
      memI hwithin.2.2.1 hwithin.2.2.2 (hc 1)⟩, ?_⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)

/-- Infinite origin clusters have finite connected vertices at arbitrarily many hops. -/
theorem percolation_subset_longHop (n : ℕ) : percolationEvent ⊆ longHop n := by
  intro ω hinf
  by_contra hlong
  have hshort (y : Plane) : (hops (sites ω) y).toNat < n :=
    lt_of_not_ge (fun hy => hlong ⟨y,hy⟩)
  apply hinf
  apply (finite_window ω n).subset
  intro y hy
  change hops (sites ω) y ≠ ⊤ at hy
  have hv : y ∈ vertices (sites ω) := by
    by_contra h
    simp [hops, h] at hy
  let a : vertices (sites ω) := ⟨0, Set.mem_insert _ _⟩
  let b : vertices (sites ω) := ⟨y, hv⟩
  have hconn : (gilbert (sites ω)).Reachable a b :=
    SimpleGraph.reachable_of_edist_ne_top (by simpa [hops, hv, a, b] using hy)
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist
  have hl : w.length ≤ n := by
    rw [hw]
    simpa [SimpleGraph.dist, hops, hv, a, b] using (hshort y).le
  exact ⟨hv, (Geometry.straight_dist_le_walk_length w).trans (by exact_mod_cast hl)⟩

theorem percolation_null_of_sparse {lam : ℝ≥0} (h : 9 * (lam : ℝ≥0∞) < 1) :
    processLaw lam percolationEvent = 0 := by
  apply le_antisymm _ bot_le
  apply ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h)
  intro n
  exact (measure_mono (percolation_subset_longHop n)).trans (measure_longHop_le lam n)

/-- The critical intensity as defined by the infimum in the problem is at least 1/9. -/
theorem one_ninth_le_criticalIntensity : (1/9 : ℝ≥0∞) ≤ criticalIntensity := by
  apply le_sInf
  rintro t ⟨lam, rfl, hp⟩
  by_contra! hlt
  have h' : (lam : ℝ) < 1/9 := by
    simpa [ENNReal.toReal_div] using (ENNReal.toReal_lt_toReal (ENNReal.coe_ne_top (r := lam))
      (by norm_num : (1/9 : ℝ≥0∞) ≠ ⊤)).2 hlt
  have h9 : (9 : ℝ) * (lam : ℝ) < 1 := by linarith
  have h9' : 9 * (lam : ℝ≥0∞) < 1 := by exact_mod_cast h9
  exact hp.ne' (percolation_null_of_sparse h9')

end OMA.S_mo_128912.PoissonPaths
end

/- Module ClosedDiskCrossing -/
section
/-! Opposite boundary paths in a closed Euclidean disk must meet, even when
both paths visit the outer boundary repeatedly. -/

namespace OMA.S_mo_128912.Geometry

open Set Metric TJK
open scoped unitInterval

private noncomputable def moveInside {a b : ℂ} (γ : Path a b) (e : ℝ) : Path a b where
  toFun t := (1-e*(t:ℝ)*(1-(t:ℝ))) • γ t
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

private theorem pull_bounds {a b : ℂ} (γ : Path a b) {e : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hD : range γ ⊆ closedBall 0 1) (t : unitInterval) :
    dist (moveInside γ e t) (γ t) ≤ e ∧
      (t ∈ Ioo 0 1 → moveInside γ e t ∈ disc) := by
  let f := e*(t:ℝ)*(1-(t:ℝ))
  have ht : 0 ≤ (t:ℝ) := t.property.1
  have ht' : (t:ℝ) ≤ 1 := t.property.2
  have hf₀ : 0 ≤ f := mul_nonneg (mul_nonneg he.le ht) (sub_nonneg.mpr ht')
  have hfe : f ≤ e := by
    change e*(t:ℝ)*(1-(t:ℝ)) ≤ e
    calc
      _ ≤ e * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left ht' he.le) (by linarith) (by linarith) (by positivity)
      _ = e := by ring
  have hf1 : f ≤ 1 := hfe.trans he1
  have hs : ‖γ t‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hD (mem_range_self t)
  change dist ((1-f) • γ t) (γ t) ≤ e ∧ _
  constructor
  · have hh : (1-f) • γ t - γ t = (-f) • γ t := by rw [sub_smul,one_smul,neg_smul]; abel
    rw [dist_eq_norm,hh,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg hf₀]
    exact (mul_le_mul_of_nonneg_left hs hf₀).trans (by simpa using hfe)
  · intro h
    have ht0 : (0:ℝ) < (t:ℝ) := h.1
    have ht1 : (t:ℝ) < 1 := h.2
    have hf : 0 < f := mul_pos (mul_pos he ht0) (sub_pos.mpr ht1)
    change dist ((1-f) • γ t) 0 < 1
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hf1)]
    exact (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hf1)).trans_lt (by linarith)

/-- Planar crossing for unrestricted continuous paths in the CLOSED disk.
The angular assumptions say that p and q lie strictly between opposite pairs
of vacant landing points, in alternating cyclic order. -/
theorem intersect_paths_closed_disk {θ ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2*Real.pi)
    {p q : ℂ} (hpC : p ∈ circle) (hqC : q ∈ circle)
    (hpopp : p ∉ circleArc (θ+ℓ) (2*Real.pi-ℓ)) (hqopp : q ∉ circleArc θ ℓ)
    (γ : Path p q) (δ : Path (expI θ) (expI (θ+ℓ)))
    (hγ : range γ ⊆ closedBall 0 1) (hδ : range δ ⊆ closedBall 0 1) :
    (range γ ∩ range δ).Nonempty := by
  by_contra hmiss
  let f (k : unitInterval × unitInterval) := dist (γ k.1) (δ k.2)
  have hfc : Continuous f := (γ.continuous.comp continuous_fst).dist (δ.continuous.comp continuous_snd)
  obtain ⟨k,_,hk⟩ := isCompact_univ.exists_isMinOn (f := f) Set.univ_nonempty hfc.continuousOn
  have hfpos : 0 < f k := dist_pos.mpr (fun e => hmiss ⟨γ k.1,mem_range_self k.1,⟨k.2,e.symm⟩⟩)
  let e := min 1 (f k / 4)
  have hepos : 0 < e := lt_min zero_lt_one (by positivity)
  have he1 : e ≤ 1 := min_le_left _ _
  have he4 : e ≤ f k / 4 := min_le_right _ _
  let P := moveInside γ e
  let D := moveInside δ e
  let A := P '' Ioo 0 1
  have hA : IsPreconnected A := isPreconnected_Ioo.image _ P.continuous.continuousOn
  have hAD : A ⊆ disc := by
    rintro _ ⟨t,ht,rfl⟩
    exact (pull_bounds γ hepos he1 hγ t).2 ht
  have hproper : range D \ {expI θ, expI (θ+ℓ)} ⊆ disc := by
    rintro _ ⟨⟨t,rfl⟩,hn⟩
    by_cases h0 : t = 0
    · exact (hn (Or.inl (h0 ▸ D.source))).elim
    by_cases h1 : t = 1
    · exact (hn (Or.inr (h1 ▸ D.target))).elim
    exact (pull_bounds δ hepos he1 hδ t).2 ⟨bot_lt_iff_ne_bot.mpr h0,lt_top_iff_ne_top.mpr h1⟩
  have hcl (t : unitInterval) : P t ∈ closure A := by
    apply image_closure_subset_closure_image P.continuous (mem_image_of_mem _ ?_)
    rw [closure_Ioo (show (0 : unitInterval) ≠ 1 from fun h => by exact zero_ne_one (congrArg Subtype.val h))]
    exact ⟨bot_le,le_top⟩
  obtain ⟨z,⟨s,_,hzs⟩,t,hzt⟩ := crosscut_meets_opposite_boundary_traces hℓ hℓ' D hproper hA hAD
    (show p ∈ closure A by simpa using hcl 0) (show q ∈ closure A by simpa using hcl 1)
    hpC hqC hpopp hqopp
  have hs := (pull_bounds γ hepos he1 hγ s).1
  have ht := (pull_bounds δ hepos he1 hδ t).1
  have hlow := hk (Set.mem_univ (s,t))
  change f k ≤ dist (γ s) (δ t) at hlow
  change dist (P s) (γ s) ≤ e at hs
  change dist (D t) (δ t) ≤ e at ht
  rw [hzs,dist_comm z] at hs
  rw [hzt] at ht
  linarith [dist_triangle (γ s) z (δ t)]

end OMA.S_mo_128912.Geometry
end

/- Module ObservableCandidate -/
section
namespace OMA.S_mo_128912.Geometry

open MeasureTheory Set Metric
open scoped ENNReal NNReal

def observation (R : ℝ) : Set Plane := closedBall 0 (4*R+1)

def observableCandidate (S : Set Plane) (R : ℝ) : Prop :=
  ∃ u ∈ S, ∃ v ∈ S, ∃ x ∈ S, ∃ y ∈ S, ∃ j : ℕ, diskTest S u v j ∧
    dist u 0 ≤ 26 ∧ dist v 0 ≤ 26 ∧ dist u v ≤ 26 ∧ 4*R < dist x 0 ∧ 4*R < dist y 0 ∧
    ¬ RawReach (S ∩ closedBall 0 R) u v ∧
    RawReach (S ∩ observation R) u x ∧ RawReach (S ∩ observation R) v y

theorem measurable_exists_site (P : Plane → Sample → Prop)
    (h : ∀ i : SiteIndex, MeasurableSet {ω | P (siteAt i ω) ω}) :
    MeasurableSet {ω | ∃ x ∈ sites ω, P x ω} := by
  have he : {ω | ∃ x ∈ sites ω, P x ω} = {ω | ∃ i, present i ω ∧ P (siteAt i ω) ω} := by
    ext ω
    constructor
    · rintro ⟨x,hx,hp⟩
      obtain ⟨i,hi,rfl⟩ := (mem_site_iff ω x).mp hx
      exact ⟨i,hi,hp⟩
    · rintro ⟨i,hi,hp⟩
      exact ⟨_,(mem_site_iff ω _).2 ⟨i,hi,rfl⟩,hp⟩
  rw [he,Set.ofPred_exists]
  exact .iUnion fun i => (measurable_present i).inter (h i)

theorem measurable_observableCandidate (R : ℝ) :
    MeasurableSet {ω | observableCandidate (sites ω) R} := by
  unfold observableCandidate
  apply measurable_exists_site; intro i
  apply measurable_exists_site; intro j
  apply measurable_exists_site; intro k
  apply measurable_exists_site; intro l
  rw [Set.ofPred_exists]
  refine .iUnion fun n => (measurable_diskTest _ _ (measurable_siteAt i) (measurable_siteAt j) n).inter ?_
  refine (measurableSet_le ((measurable_siteAt i).dist measurable_const) measurable_const).inter ?_
  refine (measurableSet_le ((measurable_siteAt j).dist measurable_const) measurable_const).inter ?_
  refine (measurableSet_le ((measurable_siteAt i).dist (measurable_siteAt j)) measurable_const).inter ?_
  refine (measurableSet_lt measurable_const ((measurable_siteAt k).dist measurable_const)).inter ?_
  refine (measurableSet_lt measurable_const ((measurable_siteAt l).dist measurable_const)).inter ?_
  refine (measurable_rawReach isClosed_closedBall.measurableSet _ _ (measurable_siteAt i) (measurable_siteAt j)).compl.inter ?_
  exact (measurable_rawReach isClosed_closedBall.measurableSet _ _ (measurable_siteAt i) (measurable_siteAt k)).inter
    (measurable_rawReach isClosed_closedBall.measurableSet _ _ (measurable_siteAt j) (measurable_siteAt l))

private theorem agree_smaller {S T W D : Set Plane} (h : S ∩ D = T ∩ D) (hw : W ⊆ D) : S ∩ W = T ∩ W := by
  ext z
  by_cases hz : z ∈ W
  · have hh := Set.ext_iff.mp h z
    simpa only [mem_inter_iff,hz,hw hz,and_true] using hh
  · simp [hz]

theorem observable_mono_frozen {R : ℝ} (hR : 50 ≤ R) (S T : Set Plane)
    (he : S ∩ closedBall 0 R = T ∩ closedBall 0 R) (hst : S ⊆ T)
    (h : observableCandidate S R) : observableCandidate T R := by
  obtain ⟨u,hu,v,hv,x,hx,y,hy,j,hd,h1,h2,h3,h4,h5,hs,ha,hb⟩ := h
  have he40 := agree_smaller he (closedBall_subset_closedBall (show (40:ℝ) ≤ R by linarith))
  refine ⟨u,hst hu,v,hst hv,x,hst hx,y,hst hy,j,?_,h1,h2,h3,h4,h5,he ▸ hs,
    ha.mono (inter_subset_inter_left _ hst),hb.mono (inter_subset_inter_left _ hst)⟩
  exact ⟨hd.1,hd.2.1,fun z hz => hd.2.2 z (he40 ▸ hz)⟩

theorem observable_observed {R : ℝ} (hR : 50 ≤ R) (S : Set Plane) :
    observableCandidate S R ↔ observableCandidate (S ∩ observation R) R := by
  let D := observation R
  have hWD : closedBall (0:Plane) R ⊆ D := closedBall_subset_closedBall (show R ≤ 4*R+1 by linarith)
  have he {W : Set Plane} (hw : W ⊆ D) : (S ∩ D) ∩ W = S ∩ W := by
    ext z
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hw h.2⟩,h.2⟩⟩
  constructor
  · rintro ⟨u,_,v,_,x,_,y,_,j,hd,h1,h2,h3,h4,h5,hs,ha,hb⟩
    rcases ha with ⟨hu,hx,ha⟩
    rcases hb with ⟨hv,hy,hb⟩
    refine ⟨u,hu,v,hv,x,hx,y,hy,j,?_,h1,h2,h3,h4,h5,?_,?_,?_⟩
    · exact ⟨hd.1,hd.2.1,fun z hz => hd.2.2 z ⟨hz.1.1,hz.2⟩⟩
    · change ¬RawReach ((S ∩ D) ∩ closedBall 0 R) u v
      rw [he hWD]
      exact hs
    · change RawReach ((S ∩ D) ∩ D) u x
      rw [he (Subset.rfl : D ⊆ D)]
      exact ⟨hu,hx,ha⟩
    · change RawReach ((S ∩ D) ∩ D) v y
      rw [he (Subset.rfl : D ⊆ D)]
      exact ⟨hv,hy,hb⟩
  · exact observable_mono_frozen hR _ _ (he hWD) inter_subset_left

theorem twoArmCandidate_observable {S : Set Plane} (hfin : (S ∩ closedBall 0 40).Finite)
    {R : ℝ} (hR : 50 ≤ R) (h : twoArmCandidate S 0 13 R (4*R)) : observableCandidate S R := by
  obtain ⟨u,v,c,hd,h1,h2,h3,hw,hs,x,y,hx,hy,⟨p⟩,⟨q⟩⟩ := h
  norm_num only [show (2:ℝ)*13=26 by norm_num,show (3:ℝ)*13=39 by norm_num] at h1 h2 h3 hw
  obtain ⟨j,hj⟩ := diskTest_of_witness hfin hd hw
  obtain ⟨x',hx',hu',hxm,hux⟩ := first_exit_in_bounded_window p (show dist (u:Plane) 0 ≤ 4*R by linarith) hx
  obtain ⟨y',hy',hv',hym,hvy⟩ := first_exit_in_bounded_window q (show dist (v:Plane) 0 ≤ 4*R by linarith) hy
  exact ⟨u,u.property,v,v.property,x',hxm.1,y',hym.1,j,hj,h1,h2,h3,hx',hy',hs,
    ⟨hu',hxm,hux⟩,⟨hv',hym,hvy⟩⟩

theorem observable_twoArmCandidate {S : Set Plane} {R : ℝ} (h : observableCandidate S R) :
    twoArmCandidate S 0 14 R (4*R) := by
  obtain ⟨u,hu,v,hv,x,hx,y,hy,j,hd,h1,h2,h3,h4,h5,hs,ha,hb⟩ := h
  obtain ⟨hglobal,hbound⟩ := diskTest_global hu hv hd
  obtain ⟨_,_,hra⟩ := ha.mono inter_subset_left
  obtain ⟨_,_,hrb⟩ := hb.mono inter_subset_left
  refine ⟨⟨u,hu⟩,⟨v,hv⟩,certCenter u v j,hglobal,?_,?_,?_,hbound.trans (closedBall_subset_closedBall (by norm_num)),hs,
    ⟨x,hx⟩,⟨y,hy⟩,h4,h5,hra,hrb⟩ <;> linarith


end OMA.S_mo_128912.Geometry
end

/- Module CellArea -/
section
open MeasureTheory Set
open scoped ENNReal NNReal unitInterval

namespace OMA.S_mo_128912.Mecke

/-- A half-open unit square indexed by the coordinatewise floor. -/
def tile (z : Cell) : Set Plane := {x | (⌊x 0⌋, ⌊x 1⌋) = z}

lemma measurableSet_tile (z : Cell) : MeasurableSet (tile z) := by
  have h (i : Fin 2) : Measurable (fun x : Plane => x i) :=
    (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)
  exact (measurableSet_eq_fun ((Int.measurable_floor.comp (h 0)).prodMk (Int.measurable_floor.comp (h 1))) measurable_const)

lemma tile_subset_cellSquare (z : Cell) : tile z ⊆ cellSquare z := by
  intro x hx
  change (⌊x 0⌋, ⌊x 1⌋) = z at hx
  subst z
  exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le, Int.floor_le _, (Int.lt_floor_add_one _).le⟩

lemma ae_mem_tile (z : Cell) : ∀ᵐ u ∂markLaw, position z u ∈ tile z := by
  have h1 : ∀ᵐ a : unitInterval ∂volume, a ≠ 1 := volume.ae_ne 1
  have hx : ∀ᵐ u ∂markLaw, u.1 ≠ 1 := (measurePreserving_fst ..).quasiMeasurePreserving.ae h1
  have hy : ∀ᵐ u ∂markLaw, u.2 ≠ 1 := (measurePreserving_snd ..).quasiMeasurePreserving.ae h1
  filter_upwards [hx,hy] with u hu hv
  have hf (k : ℤ) (w : unitInterval) (hw : w ≠ 1) : ⌊(k:ℝ)+(w:ℝ)⌋ = k := by
    apply Int.floor_eq_iff.mpr
    have hw' : (w:ℝ) < 1 := lt_of_le_of_ne w.2.2 fun he => hw (Subtype.ext he)
    exact ⟨le_add_of_nonneg_right w.2.1, by linarith⟩
  change (⌊(z.1:ℝ)+(u.1:ℝ)⌋, ⌊(z.2:ℝ)+(u.2:ℝ)⌋) = z
  rw [hf _ _ hu, hf _ _ hv]

lemma mark_probability_eq_tile (z : Cell) {U : Set Plane} (hU : MeasurableSet U) :
    markLaw (position z ⁻¹' U) = volume (U ∩ tile z) := by
  have hd : (position z ⁻¹' U) =ᵐ[markLaw] (position z ⁻¹' (U ∩ tile z)) := by
    filter_upwards [ae_mem_tile z] with u hu
    exact propext ⟨fun h => ⟨h,hu⟩, fun h => h.1⟩
  rw [measure_congr hd, (position_preserving_area z).measure_preimage
    (hU.inter (measurableSet_tile z)).nullMeasurableSet,
    Measure.restrict_apply (hU.inter (measurableSet_tile z))]
  exact congrArg volume (Set.inter_eq_self_of_subset_left (fun _ hx => tile_subset_cellSquare z hx.2))

/-- Summing the fraction of each cell that hits a region cannot exceed its area. -/
theorem sum_mark_probabilities_le_area (S : Finset Cell) {U : Set Plane} (hU : MeasurableSet U) :
    ∑ z ∈ S, markLaw (position z ⁻¹' U) ≤ volume U := by
  simp_rw [mark_probability_eq_tile _ hU]
  have hi : (S : Set Cell).PairwiseDisjoint (fun z => U ∩ tile z) := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hij (hx.2.symm.trans hy.2)
  rw [← measure_biUnion_finset hi (fun z _ => hU.inter (measurableSet_tile z))]
  exact measure_mono (by simp only [Set.iUnion_subset_iff]; exact fun _ _ => Set.inter_subset_left)

end OMA.S_mo_128912.Mecke
end

/- Module PoissonAvoidance -/
section
/-! The probability of avoiding a bounded Borel region is its homogeneous
Poisson void probability, even for regions cutting across the sample cells. -/

namespace OMA.S_mo_128912.Mecke

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

def avoids (U : Set Plane) (ω : Sample) : Prop := Disjoint (sites ω) U

private def cellAvoid (z : Cell) (U : Set Plane) : Set CellSample :=
  {c | ∀ j < c.1, position z (c.2 j) ∉ U}

private lemma measurable_cellAvoid (z : Cell) {U : Set Plane} (hU : MeasurableSet U) :
    MeasurableSet (cellAvoid z U) := by
  change MeasurableSet {c : CellSample | ∀ j : ℕ, j < c.1 → position z (c.2 j) ∉ U}
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  simp only [imp_iff_not_or]
  exact (measurableSet_lt measurable_const measurable_fst).compl.union
    (((measurable_position z).comp ((measurable_pi_apply j).comp measurable_snd)) hU).compl

private theorem cellAvoid_probability (lam : ℝ≥0) (z : Cell) {U : Set Plane} (hU : MeasurableSet U) :
    cellLaw lam (cellAvoid z U) =
      ENNReal.ofReal (Real.exp (-(lam:ℝ) * (markLaw.real (position z ⁻¹' U)))) := by
  let A := position z ⁻¹' U
  have hm : MeasurableSet A := (measurable_position z) hU
  let t := (markLaw Aᶜ).toNNReal
  have ht : (t : ℝ≥0∞) = markLaw Aᶜ := ENNReal.coe_toNNReal (measure_ne_top _ _)
  rw [cellLaw, Measure.prod_apply (measurable_cellAvoid _ hU)]
  calc
    _ = ∫⁻ n : ℕ, (t:ℝ≥0∞)^n ∂poissonMeasure lam := by
      apply lintegral_congr
      intro n
      change sequenceLaw (Prod.mk n ⁻¹' cellAvoid z U) = _
      have he : Prod.mk n ⁻¹' cellAvoid z U =
          ((Finset.range n : Finset ℕ) : Set ℕ).pi (fun _ => Aᶜ) := by
        ext m
        simp [cellAvoid, A, Set.mem_pi]
      rw [he, ht]
      unfold sequenceLaw
      rw [Measure.infinitePi_pi (fun _ : ℕ => markLaw) (s := Finset.range n) (t := fun _ => Aᶜ)
        (fun _ _ => hm.compl)]
      simp
    _ = _ := by
      rw [Geometry.poisson_probability_generating_function]
      have hh := measureReal_add_measureReal_compl₀ (μ := markLaw) hm.nullMeasurableSet
      have ht' : (t:ℝ) = markLaw.real Aᶜ := rfl
      rw [ht']
      simp only [probReal_univ] at hh
      congr 2
      dsimp [A] at *
      nlinarith

private instance (lam : ℝ≥0) : IsProbabilityMeasure (cellLaw lam) := by
  unfold cellLaw
  infer_instance

theorem finite_window_avoid (lam : ℝ≥0) (S : Finset Cell) {U : Set Plane} (hU : MeasurableSet U) :
    processLaw lam {ω | ∀ z ∈ S, ω z ∈ cellAvoid z U} =
      ENNReal.ofReal (Real.exp (-(lam:ℝ) * ∑ z ∈ S, markLaw.real (position z ⁻¹' U))) := by
  change (Measure.infinitePi (fun _ : Cell => cellLaw lam)) ((S : Set Cell).pi (fun z => cellAvoid z U)) = _
  rw [Measure.infinitePi_pi (fun _ : Cell => cellLaw lam) (s := S) (t := fun z => cellAvoid z U)
    (fun z _ => measurable_cellAvoid z hU)]
  simp_rw [cellAvoid_probability lam _ hU]
  rw [Finset.mul_sum, Real.exp_sum]
  symm
  exact ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)

theorem avoids_probability (lam : ℝ≥0) {U : Set Plane} (hU : MeasurableSet U)
    {N : ℕ} (hN : ∀ x ∈ U, dist 0 x ≤ N) :
    processLaw lam {ω | avoids U ω} = ENNReal.ofReal (Real.exp (-(lam:ℝ)*volume.real U)) := by
  let S := cellBox N
  have hEq : {ω | avoids U ω} = {ω | ∀ z ∈ S, ω z ∈ cellAvoid z U} := by
    ext ω
    constructor
    · intro hd z _ j hj hx
      exact Set.disjoint_left.mp hd ⟨z,j,hj,rfl⟩ hx
    · rintro hall
      apply Set.disjoint_left.mpr
      rintro x ⟨z,j,hj,rfl⟩ hx
      exact hall z (cellBox_of_near N z _ (hN _ hx)) j hj hx
  rw [hEq, finite_window_avoid lam S hU]
  congr 3
  have hcover : U = ⋃ z ∈ S, U ∩ tile z := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hx
      let z : Cell := (⌊x 0⌋,⌊x 1⌋)
      have htile : x ∈ tile z := rfl
      have hc (i : Fin 2) : |x i| ≤ (N:ℝ) := by
        simpa [Real.dist_eq] using (PiLp.dist_apply_le (0:Plane) x i).trans (hN _ hx)
      have hbound (i : Fin 2) : ⌊x i⌋ ∈ Finset.Icc (-(N:ℤ)-1) (N:ℤ) := by
        have hlo := (abs_le.mp (hc i)).1
        have hhi := (abs_le.mp (hc i)).2
        have hl := Int.lt_floor_add_one (x i)
        have hu := Int.floor_le (x i)
        apply Finset.mem_Icc.mpr
        constructor
        · exact_mod_cast (show -(N:ℝ)-1 ≤ (⌊x i⌋:ℝ) by linarith)
        · exact Int.floor_le_floor hhi |>.trans_eq (Int.floor_natCast N)
      exact ⟨z,Finset.mem_product.mpr ⟨hbound 0,hbound 1⟩,hx,htile⟩
    · rintro ⟨z,_,hx,_⟩
      exact hx
  have hp : (S : Set Cell).PairwiseDisjoint (fun z => U ∩ tile z) := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hij (hx.2.symm.trans hy.2)
  have he : volume U = ∑ z ∈ S, markLaw (position z ⁻¹' U) := by
    calc
      volume U = volume (⋃ z ∈ S, U ∩ tile z) := congrArg volume hcover
      _ = _ := by rw [measure_biUnion_finset hp (fun z _ => hU.inter (measurableSet_tile z))]; simp_rw [mark_probability_eq_tile _ hU]
  simpa only [measureReal_def, ENNReal.toReal_sum (fun z _ => measure_ne_top markLaw _)] using congrArg ENNReal.toReal he.symm

end OMA.S_mo_128912.Mecke
end

/- Module Configurations -/
section
/-! The locally finite point sets encoded by the marked samples, with the
sigma algebra generated by avoidance tests on bounded Borel regions. -/

namespace OMA.S_mo_128912.ConfigLaw

open Set MeasureTheory MeasureTheory.Measure MeasurableSpace Filter Metric
open scoped ENNReal Topology unitInterval

structure Config where
  points : Set Plane
  finite_window : ∀ c R, (points ∩ closedBall c R).Finite

theorem ext_points {a b : Config} (h : a.points = b.points) : a = b := by cases a; cases b; congr

def miss (U : Set Plane) : Set Config := {s | Disjoint s.points U}
def gen : Set (Set Config) :=
  {A | ∃ U : Set Plane, MeasurableSet U ∧ Bornology.IsBounded U ∧ A = miss U}
instance : MeasurableSpace Config := generateFrom gen

theorem measurableSet_miss {U : Set Plane} (hu : MeasurableSet U) (hb : Bornology.IsBounded U) :
    MeasurableSet (miss U) := measurableSet_generateFrom ⟨U,hu,hb,rfl⟩

theorem isPiSystem_gen : IsPiSystem gen := by
  rintro _ ⟨U,hu,bu,rfl⟩ _ ⟨V,hv,bv,rfl⟩ _
  exact ⟨U ∪ V,hu.union hv,bu.union bv,by ext s; simp [miss,disjoint_union_right]⟩

def ofSample (ω : Sample) : Config := ⟨sites ω, finite_sites_inter_closedBall ω⟩

private theorem measurable_sites_disjoint {U : Set Plane} (hu : MeasurableSet U) :
    MeasurableSet {ω : Sample | Disjoint (sites ω) U} := by
  have he : {ω : Sample | Disjoint (sites ω) U} =
      (⋃ i : Cell × ℕ, {ω | i.2 < (ω i.1).1 ∧ position i.1 ((ω i.1).2 i.2) ∈ U})ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, Set.disjoint_left]
    constructor
    · rintro h ⟨i,hi,hy⟩
      exact h ⟨i.1,i.2,hi,rfl⟩ hy
    · rintro h x ⟨z,j,hj,rfl⟩ hy
      exact h ⟨(z,j),hj,hy⟩
  rw [he]
  apply MeasurableSet.compl
  refine .iUnion fun i => ?_
  have hm : Measurable (fun ω : Sample => (ω i.1).1) := (measurable_pi_apply i.1).fst
  apply (measurableSet_lt (measurable_const (a:=i.2)) hm).inter
  exact ((measurable_position i.1).comp ((measurable_pi_apply i.2).comp (measurable_pi_apply i.1).snd)) hu

theorem measurable_ofSample : Measurable ofSample := by
  apply measurable_generateFrom
  rintro _ ⟨U,hu,_,rfl⟩
  exact measurable_sites_disjoint hu

theorem points_closed (s : Config) : IsClosed s.points := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have h : x ∉ s.points ∩ closedBall x 1 := fun h => hx h.1
  filter_upwards [(s.finite_window x 1).isClosed.isOpen_compl.mem_nhds h,
    Metric.closedBall_mem_nhds x (by norm_num : (0:ℝ)<1)] with y hy hyb
  exact fun hs => hy ⟨hs,hyb⟩

private noncomputable def ballAt (i : ℕ × ℕ) : Set Plane :=
  ball (TopologicalSpace.denseSeq Plane i.1) (1/((i.2:ℝ)+1))

private theorem subset_of_same_avoidance (a b : Config)
    (hs : ∀ i, a ∈ miss (ballAt i) ↔ b ∈ miss (ballAt i)) : a.points ⊆ b.points := by
  intro x hx
  by_contra hn
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp (points_closed b).isOpen_compl x hn
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (half_pos hε)
  have hr : 0 < 1/((m:ℝ)+1) := by positivity
  obtain ⟨n,hn'⟩ := Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq Plane) x _ hr
  have hmiss : b ∈ miss (ballAt (n,m)) := by
    apply Set.disjoint_left.mpr
    intro y hy hym
    have hd : dist y (TopologicalSpace.denseSeq Plane n) < 1/((m:ℝ)+1) := hym
    have hxy := dist_triangle y (TopologicalSpace.denseSeq Plane n) x
    rw [dist_comm (TopologicalSpace.denseSeq Plane n) x] at hxy
    exact hsub (show y ∈ ball x ε from by change dist y x < ε; linarith) hy
  exact Set.disjoint_left.mp ((hs _).2 hmiss) hx hn'

instance : CountablySeparated Config := by
  refine ⟨⟨Set.range (fun i => miss (ballAt i)), Set.countable_range _, ?_, ?_⟩⟩
  · rintro _ ⟨i,rfl⟩
    exact measurableSet_miss Metric.isOpen_ball.measurableSet Metric.isBounded_ball
  · intro x _ y _ h
    have hi (i : ℕ × ℕ) : x ∈ miss (ballAt i) ↔ y ∈ miss (ballAt i) :=
      h _ ⟨i,rfl⟩
    exact ext_points (Set.Subset.antisymm (subset_of_same_avoidance _ _ hi)
      (subset_of_same_avoidance _ _ (fun i => (hi i).symm)))

private theorem mark_of_tile {z : Cell} {x : Plane} (hx : x ∈ Mecke.tile z) :
    ∃ u : Mark, position z u = x := by
  obtain ⟨h0,h1,h2,h3⟩ := Mecke.tile_subset_cellSquare z hx
  let u : Mark := (⟨x 0 - z.1,by constructor <;> linarith⟩,⟨x 1 - z.2,by constructor <;> linarith⟩)
  use u
  ext i
  fin_cases i <;> simp [u,position]

private theorem continuous_position (z : Cell) : Continuous (position z) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop

/-- Every locally finite set is realized by a marked sample, irrespective
of null boundary conventions in the sampling law. -/
theorem ofSample_surjective : Function.Surjective ofSample := by
  classical
  intro s
  have hf (z : Cell) : (s.points ∩ Mecke.tile z).Finite := by
    have hh := (isCompact_range (continuous_position z)).isBounded
    obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall (0:Plane)).mp hh
    exact (s.finite_window 0 r).subset (fun x hx => ⟨hx.1,hr (mark_of_tile hx.2)⟩)
  let V (z : Cell) := (hf z).toFinset
  let e (z : Cell) := Fintype.equivFinOfCardEq (n := (V z).card) (α := ↥(V z)) (by simp)
  have hmem (z : Cell) (x : V z) : x.1 ∈ s.points ∩ Mecke.tile z :=
    (hf z).mem_toFinset.mp x.2
  choose mark hmark using fun z (x : V z) => mark_of_tile (hmem z x).2
  let ω : Sample := fun z => ((V z).card,fun j => if h : j < (V z).card then mark z ((e z).symm ⟨j,h⟩) else 0)
  use ω
  apply ext_points
  ext x
  constructor
  · rintro ⟨z,j,hj,rfl⟩
    change j < (V z).card at hj
    simp only [ω, dif_pos hj, hmark]
    exact (hmem z _).1
  · intro hx
    let z : Cell := (⌊x 0⌋,⌊x 1⌋)
    let v : V z := ⟨x,(hf z).mem_toFinset.mpr ⟨hx,rfl⟩⟩
    let j := e z v
    refine ⟨z,j.val,j.isLt,?_⟩
    simp [ω, j, hmark, v]

end OMA.S_mo_128912.ConfigLaw
end

/- Module Stationarity -/
section
/-! Stationarity of the point sets encoded by the marked independent cells, for
arbitrary real translations.  Local void probabilities determine the law. -/

namespace OMA.S_mo_128912.ConfigLaw

open Set MeasureTheory MeasurableSpace Metric
open scoped ENNReal NNReal Topology unitInterval

def translate (v : Plane) (s : Config) : Config where
  points := (fun x : Plane => x + v) '' s.points
  finite_window c R := by
    apply ((s.finite_window (c-v) R).image (fun x : Plane => x+v)).subset
    rintro y ⟨⟨x,hx,rfl⟩,hd⟩
    refine ⟨x,⟨hx,?_⟩,rfl⟩
    simpa [Metric.mem_closedBall, dist_eq_norm, sub_sub_eq_add_sub, add_sub_assoc,
      sub_add_eq_add_sub, add_comm, add_left_comm, add_assoc] using hd

theorem preimage_miss (v : Plane) (U : Set Plane) :
    translate v ⁻¹' miss U = miss ((fun x : Plane => x+v) ⁻¹' U) := by
  ext s
  change Disjoint ((fun x : Plane => x+v) '' s.points) U ↔ Disjoint s.points _
  exact Set.disjoint_image_left

private theorem bounded_preimage_add (v : Plane) {U : Set Plane} (h : Bornology.IsBounded U) :
    Bornology.IsBounded ((fun x : Plane => x+v) ⁻¹' U) := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Plane)).mp h
  refine (Metric.isBounded_iff_subset_closedBall (0 : Plane)).mpr ⟨R + ‖v‖,?_⟩
  intro x hx
  have ha : dist (x+v) 0 ≤ R := hR hx
  have hb := dist_triangle x (x+v) 0
  have hc : dist x (x+v) = ‖v‖ := by simp [dist_eq_norm]
  change dist x 0 ≤ _
  linarith

theorem measurable_translate (v : Plane) : Measurable (translate v) := by
  apply measurable_generateFrom
  rintro _ ⟨U,hu,hb,rfl⟩
  rw [preimage_miss]
  exact measurableSet_miss ((measurable_id.add_const v) hu) (bounded_preimage_add v hb)

theorem avoid_bounded (lam : ℝ≥0) {U : Set Plane} (hu : MeasurableSet U)
    (hb : Bornology.IsBounded U) :
    processLaw lam (ofSample ⁻¹' miss U) = ENNReal.ofReal (Real.exp (-(lam:ℝ) * volume.real U)) := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Plane)).mp hb
  obtain ⟨N,hN⟩ := exists_nat_ge R
  apply Mecke.avoids_probability lam hu (N := N)
  intro x hx
  rw [dist_comm]
  exact (hR hx).trans hN

/-- Real translations preserve the full law of the unlabelled sites. -/
theorem translate_law (lam : ℝ≥0) (v : Plane) :
    (processLaw lam).map (translate v ∘ ofSample) = (processLaw lam).map ofSample := by
  have hm := (measurable_translate v).comp measurable_ofSample
  apply MeasureTheory.ext_of_generate_finite gen rfl isPiSystem_gen
  · rintro _ ⟨U,hu,hb,rfl⟩
    rw [Measure.map_apply hm (measurableSet_miss hu hb),
      Measure.map_apply measurable_ofSample (measurableSet_miss hu hb),
      Set.preimage_comp, preimage_miss]
    have hp : MeasurableSet ((fun x : Plane => x+v) ⁻¹' U) := (measurable_id.add_const v) hu
    rw [avoid_bounded lam hp (bounded_preimage_add v hb), avoid_bounded lam hu hb]
    simp only [measureReal_def, measure_preimage_add_right]
  · simp [Measure.map_apply, hm, measurable_ofSample]

theorem measurable_event {E : Set Plane → Prop} (h : MeasurableSet {ω : Sample | E (sites ω)}) :
    MeasurableSet {s : Config | E s.points} := by
  let _ : StandardBorelSpace (Set.Icc (0:ℝ) 1) := measurableSet_Icc.standardBorel
  let _ : StandardBorelSpace Mark := StandardBorelSpace.prod
  let _ : StandardBorelSpace (ℕ → Mark) := inferInstance
  let _ : StandardBorelSpace CellSample := StandardBorelSpace.prod
  let _ : StandardBorelSpace Sample := inferInstanceAs (StandardBorelSpace (Cell → CellSample))
  exact (measurable_ofSample.measurableSet_preimage_iff_of_surjective ofSample_surjective).mp h

theorem measure_translated_sites (lam : ℝ≥0) (v : Plane) {E : Set Plane → Prop}
    (hE : MeasurableSet {ω : Sample | E (sites ω)}) :
    processLaw lam {ω | E ((fun x : Plane => x+v) '' sites ω)} = processLaw lam {ω | E (sites ω)} := by
  let A := {s : Config | E s.points}
  have ha : MeasurableSet A := measurable_event hE
  have he := congrArg (fun μ : Measure Config => μ A) (translate_law lam v)
  change (processLaw lam) ((translate v ∘ ofSample) ⁻¹' A) = (processLaw lam) (ofSample ⁻¹' A)
  simpa only [Measure.map_apply ((measurable_translate v).comp measurable_ofSample) ha,
    Measure.map_apply measurable_ofSample ha] using he

/-- Joint measurability of the translated configuration, including when the
translation is chosen from the same sample. -/
theorem measurable_translate_sample {Ω : Type*} [MeasurableSpace Ω]
    (v : Ω → Plane) (hv : Measurable v) (w : Ω → Sample) (hw : Measurable w) :
    Measurable fun p => translate (v p) (ofSample (w p)) := by
  apply measurable_generateFrom
  rintro _ ⟨U,hu,_,rfl⟩
  let y (i : Cell × ℕ) (p : Ω) := position i.1 ((w p i.1).2 i.2) + v p
  have hset : (fun p => translate (v p) (ofSample (w p))) ⁻¹' miss U =
      (⋃ i : Cell × ℕ, {p | i.2 < (w p i.1).1 ∧ y i p ∈ U})ᶜ := by
    ext p
    change Disjoint ((fun z : Plane => z + v p) '' sites (w p)) U ↔ _
    rw [Set.disjoint_image_left, Set.disjoint_left]
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro h ⟨i,hi,hy⟩
      exact h ⟨i.1,i.2,hi,rfl⟩ hy
    · rintro h z ⟨k,j,hj,rfl⟩ hz
      exact h ⟨(k,j),hj,hz⟩
  rw [hset]
  apply MeasurableSet.compl
  refine .iUnion fun i => ?_
  have hcell := (measurable_pi_apply i.1).comp hw
  have hy : Measurable (y i) := ((measurable_position i.1).comp
    ((measurable_pi_apply i.2).comp hcell.snd)).add hv
  exact (measurableSet_lt (measurable_const (a := i.2)) hcell.fst).inter (hy hu)

end OMA.S_mo_128912.ConfigLaw
end

/- Module SplitColors -/
section
/-! Split a Poisson sample by fair labels into two independent Poisson samples.
The inactive tails of the two output mark streams use separate coordinates of
the original tail, so the assertion also holds for the full marked encoding. -/

namespace OMA.S_mo_128912.Colors

open OMA.S_mo_128912.Geometry MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

def part (n : ℕ) (b : BitStream) (c : Bool) : Finset ℕ :=
  (Finset.range n).filter (fun i => b i = c)

theorem part_size (n : ℕ) (b : BitStream) : (part n b true).card + (part n b false).card = n := by
  have h := (Finset.range n).card_filter_add_card_filter_not (fun i => b i = true)
  have he : (fun i => ¬ b i = true) = (fun i => b i = false) := by
    funext i
    cases b i <;> simp
  simpa only [he, Finset.card_range, part] using h

theorem measurable_part (c : Bool) : Measurable fun q : ℕ × BitStream => part q.1 q.2 c := by
  apply measurable_from_prod_countable_right
  intro n
  apply measurable_finset_iff.mpr
  intro j
  by_cases hj : j < n
  · simpa [part,hj] using (measurable_pi_apply (X := fun _ : ℕ => Bool) j).eq (measurable_const (a := c))
  · simp [part,hj]

/-- The initial part lists the chosen indices. Two disjoint arithmetic
progressions pad the streams with independent unused marks. -/
noncomputable def splitIndex (n : ℕ) (J : Finset ℕ) (c : Bool) (j : ℕ) : ℕ :=
  if hj : j < J.card then J.orderEmbOfFin rfl ⟨j,hj⟩ else n + 2*(j-J.card) + c.toNat

private theorem splitIndex_inj (n : ℕ) (b : BitStream) :
    Injective (fun i : Bool × ℕ => splitIndex n (part n b i.1) i.1 i.2) := by
  rintro ⟨c,i⟩ ⟨d,j⟩ h
  have hpos (c : Bool) (i : ℕ) (hi : i < (part n b c).card) :
      splitIndex n (part n b c) c i < n ∧ b (splitIndex n (part n b c) c i) = c := by
    rw [splitIndex,dif_pos hi]
    have hp := (Finset.mem_filter.mp (((part n b c).orderIsoOfFin rfl) ⟨i,hi⟩).property)
    exact ⟨Finset.mem_range.mp hp.1,hp.2⟩
  change splitIndex n (part n b c) c i = splitIndex n (part n b d) d j at h
  by_cases hi : i < (part n b c).card <;> by_cases hj : j < (part n b d).card
  · have hc := hpos c i hi
    have hd := hpos d j hj
    have he : c = d := hc.2.symm.trans ((congrArg b h).trans hd.2)
    subst d
    simp only [splitIndex,dif_pos hi,dif_pos hj] at h
    have heq := congrArg Fin.val (((part n b c).orderEmbOfFin rfl).injective h)
    exact Prod.ext rfl heq
  · have hh := (hpos c i hi).1
    have htail : splitIndex n (part n b d) d j = n + 2*(j-(part n b d).card) + d.toNat :=
      dif_neg hj
    rw [htail] at h
    omega
  · have hh := (hpos d j hj).1
    have htail : splitIndex n (part n b c) c i = n + 2*(i-(part n b c).card) + c.toNat :=
      dif_neg hi
    rw [htail] at h
    omega
  · simp only [splitIndex,dif_neg hi,dif_neg hj] at h
    cases c <;> cases d <;> simp [Bool.toNat] at h ⊢ <;> omega

theorem split_marks (n : ℕ) (b : BitStream) :
    MeasurePreserving (fun f : ℕ → Mark =>
      ((fun j => f (splitIndex n (part n b true) true j)),
       (fun j => f (splitIndex n (part n b false) false j))))
      Geometry.markLaw (Geometry.markLaw.prod Geometry.markLaw) := by
  let m : Measure Mark := (volume : Measure unitInterval).prod volume
  have h1 := iid_injective_precomp m _ (splitIndex_inj n b)
  have h2 : MeasurePreserving (fun f : Bool × ℕ → Mark => fun c j => f (c,j))
      (Measure.infinitePi fun _ => m) (Measure.infinitePi fun _ : Bool => Geometry.markLaw) :=
    ⟨by fun_prop, Measure.infinitePi_map_curry (fun (_ : Bool) (_ : ℕ) => m)⟩
  have h3 : MeasurePreserving (fun f : Bool → ℕ → Mark => (f true,f false))
      (Measure.infinitePi fun _ : Bool => Geometry.markLaw) (Geometry.markLaw.prod Geometry.markLaw) :=
    ⟨by fun_prop, Measure.infinitePi_map_eval_prod (by decide)⟩
  exact h3.comp (h2.comp h1)

def counts (q : ℕ × BitStream) : ℕ × ℕ :=
  ((part q.1 q.2 true).card,(part q.1 q.2 false).card)

private theorem measurable_counts : Measurable counts := by
  exact ((measurable_of_countable (Finset.card (α:=ℕ))).comp (measurable_part true)).prodMk
    ((measurable_of_countable (Finset.card (α:=ℕ))).comp (measurable_part false))

/-- The two thinned Poisson counts are independent. -/
theorem counts_law (lam : ℝ≥0) : MeasurePreserving counts ((poissonMeasure lam).prod bitLaw)
    ((poissonMeasure (lam/2)).prod (poissonMeasure (lam/2))) := by
  refine ⟨measurable_counts, Measure.ext_of_singleton (fun ⟨r,k⟩ => ?_)⟩
  have hm := measurable_counts (measurableSet_singleton (r,k))
  rw [Measure.map_apply measurable_counts (measurableSet_singleton _), Measure.prod_apply hm,
    lintegral_countable', tsum_eq_single (r+k)]
  · have he : Prod.mk (r+k) ⁻¹' (counts ⁻¹' {(r,k)}) =
        {b : BitStream | (selectedIndices (r+k) b).card = r} := by
      ext b
      change ((part (r+k) b true).card,(part (r+k) b false).card) = (r,k) ↔ (part (r+k) b true).card = r
      rw [Prod.mk.injEq]
      have h := part_size (r+k) b
      omega
    rw [he, selected_count_probability, ← Set.singleton_prod_singleton, Measure.prod_prod,
      ← split_count_mass lam r k]
    ring
  · intro j hj
    have he : Prod.mk j ⁻¹' (counts ⁻¹' {(r,k)}) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro b h
      change ((part j b true).card,(part j b false).card) = (r,k) at h
      rw [Prod.mk.injEq] at h
      have hh := part_size j b
      omega
    simp [he]

end OMA.S_mo_128912.Colors
end

/- Module ColoredProcess -/
section
/-! The two colored full-plane samples are independent at half intensity. -/

namespace OMA.S_mo_128912.Colors

open OMA.S_mo_128912.Geometry MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable def coloredCell (c : Bool) (p : CellSample × BitStream) : CellSample :=
  let J := part p.1.1 p.2 c
  (J.card,fun j => p.1.2 (splitIndex p.1.1 J c j))

private theorem measurable_coloredCell (c : Bool) : Measurable (coloredCell c) := by
  have hm : Measurable fun p : CellSample × BitStream => part p.1.1 p.2 c :=
    (measurable_part c).comp (measurable_fst.fst.prodMk measurable_snd)
  apply Measurable.prodMk
  · exact (measurable_of_countable (Finset.card (α := ℕ))).comp hm
  · apply measurable_pi_lambda
    intro j
    have hi : Measurable (fun p : CellSample × BitStream => splitIndex p.1.1 (part p.1.1 p.2 c) c j) :=
      (measurable_of_countable (fun a : ℕ × Finset ℕ => splitIndex a.1 a.2 c j)).comp
        (measurable_fst.fst.prodMk hm)
    have he : Measurable (fun q : (ℕ → Mark) × ℕ => q.1 q.2) := measurable_from_prod_countable_left measurable_pi_apply
    exact he.comp (measurable_fst.snd.prodMk hi)

noncomputable def splitCell (p : CellSample × BitStream) := (coloredCell true p,coloredCell false p)

private theorem measurable_splitCell : Measurable splitCell :=
  (measurable_coloredCell true).prodMk (measurable_coloredCell false)

theorem split_cell_law (lam : ℝ≥0) : MeasurePreserving splitCell ((cellLaw lam).prod bitLaw)
    ((cellLaw (lam/2)).prod (cellLaw (lam/2))) := by
  let _ : IsProbabilityMeasure (cellLaw (lam/2)) := by unfold cellLaw; infer_instance
  refine ⟨measurable_splitCell, (Measure.prod_eq (fun A B hA hB => ?_)).symm⟩
  let a (n : ℕ) := Geometry.markLaw (Prod.mk n ⁻¹' A)
  let b (n : ℕ) := Geometry.markLaw (Prod.mk n ⁻¹' B)
  let G (k : ℕ × ℕ) := a k.1 * b k.2
  let D := splitCell ⁻¹' (A ×ˢ B)
  have hD : MeasurableSet D := measurable_splitCell (hA.prod hB)
  rw [Measure.map_apply measurable_splitCell (hA.prod hB), Measure.prod_apply_symm hD]
  calc
    _ = ∫⁻ u, ∫⁻ n, G (counts (n,u)) ∂poissonMeasure lam ∂bitLaw := by
      apply lintegral_congr
      intro u
      have hm : MeasurableSet ((fun s : CellSample => (s,u)) ⁻¹' D) :=
        (measurable_id.prodMk measurable_const) hD
      change ((poissonMeasure lam).prod Geometry.markLaw) _ = _
      rw [Measure.prod_apply hm]
      apply lintegral_congr
      intro n
      let X := Prod.mk (part n u true).card ⁻¹' A
      let Y := Prod.mk (part n u false).card ⁻¹' B
      have hX : MeasurableSet X := (measurable_const.prodMk measurable_id) hA
      have hY : MeasurableSet Y := (measurable_const.prodMk measurable_id) hB
      have he := (split_marks n u).measure_preimage (hX.prod hY).nullMeasurableSet
      exact he.trans (Measure.prod_prod X Y)
    _ = ∫⁻ q, G (counts q) ∂(poissonMeasure lam).prod bitLaw :=
      (lintegral_prod_symm' _ ((measurable_of_countable G).comp (counts_law lam).measurable)).symm
    _ = ∫⁻ k, G k ∂(poissonMeasure (lam/2)).prod (poissonMeasure (lam/2)) :=
      (counts_law lam).lintegral_comp (measurable_of_countable G)
    _ = _ := by
      rw [show (∫⁻ k, G k ∂(poissonMeasure (lam/2)).prod (poissonMeasure (lam/2))) = _ from
        lintegral_prod_mul (measurable_of_countable a).aemeasurable (measurable_of_countable b).aemeasurable]
      exact congrArg₂ (·*·) (Measure.prod_apply hA).symm (Measure.prod_apply hB).symm

noncomputable def color (c : Bool) (p : Sample × Coins) : Sample :=
  fun z => coloredCell c (p.1 z,localBits z p.2)

noncomputable def split (p : Sample × Coins) : Sample × Sample := (color true p,color false p)

theorem measurable_color (c : Bool) : Measurable (color c) := by
  apply measurable_pi_lambda
  intro z
  exact (measurable_coloredCell c).comp (((measurable_pi_apply z).comp measurable_fst).prodMk
    ((localBits_law z).measurable.comp measurable_snd))

/-- Independent fair colors split the entire marked Poisson sample into
two independent copies of the original model at half intensity. -/
theorem split_law (lam : ℝ≥0) : MeasurePreserving split ((processLaw lam).prod fairBits)
    ((processLaw (lam/2)).prod (processLaw (lam/2))) := by
  let _ (l : ℝ≥0) : IsProbabilityMeasure (cellLaw l) := by unfold cellLaw; infer_instance
  have hc := split_cell_law lam
  have hmap : MeasurePreserving (fun f : Cell → CellSample × BitStream => fun z => splitCell (f z))
      (Measure.infinitePi fun _ : Cell => (cellLaw lam).prod bitLaw)
      (Measure.infinitePi fun _ : Cell => (cellLaw (lam/2)).prod (cellLaw (lam/2))) := by
    refine ⟨measurable_pi_lambda _ (fun z => hc.measurable.comp (measurable_pi_apply z)),?_⟩
    rw [Measure.infinitePi_map_pi _ (fun _ => hc.measurable),hc.map_eq]
  let P := cellLaw (lam/2)
  have hz := zip_infinite_law (I := Cell) (fun _ => P) (fun _ => P)
  have hme : Measurable (fun a : Cell → CellSample × CellSample => ((fun z => (a z).1),fun z => (a z).2)) :=
    (measurable_pi_lambda _ (fun z => (measurable_pi_apply z).fst)).prodMk
      (measurable_pi_lambda _ (fun z => (measurable_pi_apply z).snd))
  have hunzip : MeasurePreserving (fun a : Cell → CellSample × CellSample => ((fun z => (a z).1),fun z => (a z).2))
      (Measure.infinitePi fun _ : Cell => P.prod P) ((processLaw (lam/2)).prod (processLaw (lam/2))) := by
    refine ⟨hme,?_⟩
    rw [← hz.map_eq, Measure.map_map hme hz.measurable]
    exact Measure.map_id
  exact hunzip.comp (hmap.comp (marked_cells_law lam))

/-- The encoded points of each color are precisely the labels of that color. -/
theorem sites_color (c : Bool) (p : Sample × Coins) :
    sites (color c p) = {x | ∃ z j, j < (p.1 z).1 ∧ p.2 (z,j) = c ∧ x = position z ((p.1 z).2 j)} := by
  ext x
  constructor
  · rintro ⟨z,i,hi,rfl⟩
    let n := (p.1 z).1
    let J := part n (localBits z p.2) c
    change i < J.card at hi
    let j := J.orderEmbOfFin rfl ⟨i,hi⟩
    have hh := Finset.mem_filter.mp ((J.orderIsoOfFin rfl ⟨i,hi⟩).property)
    refine ⟨z,j,Finset.mem_range.mp hh.1,hh.2,?_⟩
    change position z ((p.1 z).2 (splitIndex n J c i)) = _
    rw [splitIndex,dif_pos hi]
  · rintro ⟨z,j,hj,hc,rfl⟩
    let n := (p.1 z).1
    let J := part n (localBits z p.2) c
    have hh : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,hc⟩
    let i := (J.orderIsoOfFin rfl).symm ⟨j,hh⟩
    refine ⟨z,i.val,i.isLt,?_⟩
    change position z ((p.1 z).2 j) = position z ((p.1 z).2 (splitIndex n J c i.val))
    rw [splitIndex,dif_pos i.isLt]
    exact congrArg (fun k => position z ((p.1 z).2 k)) (congrArg Subtype.val ((J.orderIsoOfFin rfl).apply_symm_apply ⟨j,hh⟩)).symm

end OMA.S_mo_128912.Colors
end

/- Module FairAssociation -/
section
/-! Conditional on the pooled sample, the two colors amount to a uniform
subset and its complement of a finite set of labels. -/

namespace OMA.S_mo_128912.Colors

open OMA.S_mo_128912.Geometry MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

def pick (F : Finset Label) (b : Coins) : Finset F := Finset.univ.filter (fun i => b i.val = true)

private theorem measurable_pick (F : Finset Label) : Measurable (pick F) := by
  apply measurable_finset_iff.mpr
  intro i
  simpa [pick] using (measurable_pi_apply (X := fun _ : Label => Bool) i.val).eq (measurable_const (a := true))

private theorem pick_probability (F : Finset Label) (J : Finset F) :
    fairBits {b | pick F b = J} = (2 : ℝ≥0∞)⁻¹ ^ F.card := by
  classical
  let d (i : Label) : Bool := if hi : i ∈ F then decide ((⟨i, hi⟩ : F) ∈ J) else false
  have hopen : {b | pick F b = J} = {b | ∀ i ∈ F, b i = d i} := by
    ext b
    constructor
    · intro h i hi
      have h1 : b i = true ↔ (⟨i,hi⟩ : F) ∈ J := by
        rw [← (show pick F b = J from h)]
        simp [pick]
      simp only [d,dif_pos hi]
      cases hbi : b i <;> by_cases hJ : (⟨i,hi⟩ : F) ∈ J <;> simp_all
    · intro h
      apply Finset.ext
      intro i
      have he := h i.val i.property
      simp [pick,d,i.property,he]
  rw [hopen, prescribed_retention_probability]

private theorem family_probability (F : Finset Label) (A : Finset (Finset F)) :
    fairBits {b | pick F b ∈ A} = A.card * (2 : ℝ≥0∞)⁻¹ ^ F.card := by
  classical
  have hset : {b | pick F b ∈ A} = ⋃ J ∈ A, {b | pick F b = J} := by ext b; simp
  have hd : (A : Set (Finset F)).PairwiseDisjoint (fun J => {b | pick F b = J}) := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr (fun _ hi hj => hij (hi.symm.trans hj))
  rw [hset,measure_biUnion_finset hd (fun J _ => (measurable_pick F) (measurableSet_singleton J))]
  simp [pick_probability]

/-- The fair coloring of a finite set makes two increasing events more likely
when they are tested on the same color than when tested on opposite colors. -/
theorem same_color_dominates_opposite (F : Finset Label) (A B : Finset F → Prop)
    (ha : ∀ J K, J ⊆ K → A J → A K) (hb : ∀ J K, J ⊆ K → B J → B K) :
    fairBits {b | A (pick F b) ∧ B (pick F b)ᶜ} ≤ fairBits {b | A (pick F b) ∧ B (pick F b)} := by
  classical
  let X := Finset.univ.filter A
  let Y := Finset.univ.filter B
  let Z := Finset.univ.filter (fun J : Finset F => B Jᶜ)
  have hX : IsUpperSet (X : Set (Finset F)) := by simpa [X,IsUpperSet] using (fun ⦃J K⦄ h => ha J K h)
  have hY : IsUpperSet (Y : Set (Finset F)) := by simpa [Y,IsUpperSet] using (fun ⦃J K⦄ h => hb J K h)
  have hZ : IsLowerSet (Z : Set (Finset F)) := by
    intro J K hKJ hJ
    have h := hb Jᶜ Kᶜ (compl_le_compl hKJ) (by simpa [Z] using hJ)
    simpa [Z] using h
  have hcard : Z.card = Y.card := by
    apply Finset.card_nbij' (fun J => Jᶜ) (fun J => Jᶜ)
    · intro x hx; simpa [Y,Z] using hx
    · intro x hx; simpa [Y,Z] using hx
    · intro x _; simp
    · intro x _; simp
  have h1 := hX.card_inter_le_finset hZ
  have h2 := hX.le_card_inter_finset hY
  rw [hcard] at h1
  have hc : (X ∩ Z).card ≤ (X ∩ Y).card :=
    Nat.le_of_mul_le_mul_left (h1.trans h2) (pow_pos (by decide) _)
  have hA : {b | A (pick F b) ∧ B (pick F b)ᶜ} = {b | pick F b ∈ X ∩ Z} := by ext b; simp [X,Z]
  have hB : {b | A (pick F b) ∧ B (pick F b)} = {b | pick F b ∈ X ∩ Y} := by ext b; simp [X,Y]
  rw [hA,hB,family_probability,family_probability]
  gcongr

end OMA.S_mo_128912.Colors
end

/- Module PoissonHarris -/
section
/-! Harris positive association for the actual Poisson process at fixed
intensity. Increasing events may be arbitrary measurable functions of the
configuration in a bounded observation window. -/

namespace OMA.S_mo_128912.Colors

open OMA.S_mo_128912.Geometry MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal

def shape (S : Finset Cell) (ω : Sample) (J : Finset (activeLabels S ω)) : Set Plane :=
  (fun i : activeLabels S ω => position i.1.1 ((ω i.1.1).2 i.1.2)) '' (J : Set (activeLabels S ω))

private theorem shape_mono (S : Finset Cell) (ω : Sample) :
    Monotone (shape S ω) := fun _ _ h => Set.image_mono h

private theorem curve (S : Finset Cell) (ω : Sample) (b : Coins) (c : Bool) {U : Set Plane}
    (hS : ∀ z u, position z u ∈ U → z ∈ S) :
    sites (color c (ω,b)) ∩ U =
      shape S ω (if c = true then pick (activeLabels S ω) b else (pick (activeLabels S ω) b)ᶜ) ∩ U := by
  classical
  rw [sites_color]
  ext x
  constructor
  · rintro ⟨⟨z,j,hj,hc,rfl⟩,hu⟩
    let i : activeLabels S ω := ⟨(z,j),(mem_activeLabels S ω z j).mpr ⟨hS _ _ hu,hj⟩⟩
    refine ⟨⟨i,?_,rfl⟩,hu⟩
    cases c <;> simp_all [pick,i]
  · rintro ⟨⟨i,hi,rfl⟩,hu⟩
    have ha := (mem_activeLabels S ω i.val.1 i.val.2).mp i.property
    refine ⟨⟨i.val.1,i.val.2,ha.2,?_,rfl⟩,hu⟩
    cases c <;> simpa [pick] using hi

/-- Increasing events observable in a bounded Borel window are positively
associated under the original marked-cell Poisson law. -/
theorem poisson_harris (lam : ℝ≥0) (U : Set Plane) (hU : Bornology.IsBounded U)
    (E H : Set Plane → Prop)
    (hE : MeasurableSet {ω : Sample | E (sites ω)}) (hH : MeasurableSet {ω : Sample | H (sites ω)})
    (einc : ∀ s t, s ⊆ t → E s → E t) (hinc : ∀ s t, s ⊆ t → H s → H t)
    (eU : ∀ s, E s ↔ E (s ∩ U)) (hU' : ∀ s, H s ↔ H (s ∩ U)) :
    processLaw lam {ω | E (sites ω)} * processLaw lam {ω | H (sites ω)} ≤
      processLaw lam {ω | E (sites ω) ∧ H (sites ω)} := by
  classical
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Plane)).mp hU
  obtain ⟨N,hN⟩ := exists_nat_ge R
  let S := Mecke.cellBox N
  have hS (z : Cell) (u : Mark) (hy : position z u ∈ U) : z ∈ S := by
    apply Mecke.cellBox_of_near
    rw [dist_comm]
    exact (hR hy).trans hN
  let M := (processLaw (2*lam)).prod fairBits
  let A := {ω : Sample | E (sites ω)}
  let B := {ω : Sample | H (sites ω)}
  let T := {p : Sample × Coins | E (sites (color true p)) ∧ H (sites (color true p))}
  let V := {p : Sample × Coins | E (sites (color true p)) ∧ H (sites (color false p))}
  have hmT : MeasurableSet T := ((measurable_color true) hE).inter ((measurable_color true) hH)
  have hmV : MeasurableSet V := ((measurable_color true) hE).inter ((measurable_color false) hH)
  have hc : MeasurePreserving split M ((processLaw lam).prod (processLaw lam)) := by
    have hr : 2*lam/2 = lam := by rw [mul_comm]; exact mul_div_cancel_right₀ _ (by norm_num)
    simpa only [hr] using split_law (2*lam)
  have hmarg : MeasurePreserving (color true) M (processLaw lam) := measurePreserving_fst.comp hc
  have hprod : M V = processLaw lam A * processLaw lam B :=
    (hc.measure_preimage (hE.prod hH).nullMeasurableSet).trans (Measure.prod_prod A B)
  have hsame : M T = processLaw lam (A ∩ B) := hmarg.measure_preimage (hE.inter hH).nullMeasurableSet
  change processLaw lam A * processLaw lam B ≤ processLaw lam (A ∩ B)
  rw [← hprod,← hsame,Measure.prod_apply hmV,Measure.prod_apply hmT]
  apply lintegral_mono
  intro ω
  let F := activeLabels S ω
  have equiv_for (D : Set Plane → Prop) (hD : ∀ s, D s ↔ D (s ∩ U)) (c : Bool) (b : Coins) :
      D (sites (color c (ω,b))) ↔ D (shape S ω (if c = true then pick F b else (pick F b)ᶜ)) :=
    (hD _).trans ((curve S ω b c hS) ▸ (hD _).symm)
  have HV : (Prod.mk ω ⁻¹' V) =
      {b | E (shape S ω (pick F b)) ∧ H (shape S ω (pick F b)ᶜ)} := by
    ext b
    change (E _ ∧ H _) ↔ _
    simp only [equiv_for E eU true b, equiv_for H hU' false b, if_true, Bool.false_eq_true, if_false, Set.mem_ofPred_eq]
  have HT : (Prod.mk ω ⁻¹' T) =
      {b | E (shape S ω (pick F b)) ∧ H (shape S ω (pick F b))} := by
    ext b
    change (E _ ∧ H _) ↔ _
    simp only [equiv_for E eU true b, equiv_for H hU' true b, if_true, Set.mem_ofPred_eq]
  change fairBits (Prod.mk ω ⁻¹' V) ≤ fairBits (Prod.mk ω ⁻¹' T)
  rw [HV,HT]
  exact same_color_dominates_opposite F (fun J => E (shape S ω J)) (fun J => H (shape S ω J))
    (fun J K h => einc _ _ (shape_mono S ω h)) (fun J K h => hinc _ _ (shape_mono S ω h))

end OMA.S_mo_128912.Colors
end

/- Module FrozenHarris -/
section
/-! Poisson gluing with a frozen interior.  A candidate event need only be
increasing outside a fixed region, where the independent increasing circuit
event is tested. -/

namespace OMA.S_mo_128912.ConfigLaw

open Set MeasureTheory MeasurableSpace
open scoped ENNReal NNReal

def combine (W s t : Set Plane) := (s ∩ W) ∪ (t \ W)

def splice (W : Set Plane) (p : Config × Config) : Config where
  points := combine W p.1.points p.2.points
  finite_window c R := by
    refine ((p.1.finite_window c R).union (p.2.finite_window c R)).subset ?_
    rintro x ⟨(hx | hx),hd⟩
    · exact Or.inl ⟨hx.1,hd⟩
    · exact Or.inr ⟨hx.1,hd⟩

private theorem splice_miss (W A : Set Plane) :
    splice W ⁻¹' miss A = miss (A ∩ W) ×ˢ miss (A \ W) := by
  ext p
  change Disjoint (combine W p.1.points p.2.points) A ↔ Disjoint p.1.points (A ∩ W) ∧ Disjoint p.2.points (A \ W)
  simp only [Set.disjoint_left,combine,mem_union,mem_inter_iff,mem_sdiff]
  constructor
  · intro h
    exact ⟨fun {x} hx hA => h (Or.inl ⟨hx,hA.2⟩) hA.1, fun {x} hx hA => h (Or.inr ⟨hx,hA.2⟩) hA.1⟩
  · rintro ⟨hs,ht⟩ x (hx | hx) ha
    · exact hs hx.1 ⟨ha,hx.2⟩
    · exact ht hx.1 ⟨ha,hx.2⟩

theorem measurable_splice {W : Set Plane} (hW : MeasurableSet W) : Measurable (splice W) := by
  apply measurable_generateFrom
  rintro _ ⟨A,ha,hb,rfl⟩
  rw [splice_miss]
  exact (measurableSet_miss (ha.inter hW) (hb.subset inter_subset_left)).prod
    (measurableSet_miss (ha.diff hW) (hb.subset sdiff_subset))

def spliceSample (W : Set Plane) (p : Sample × Sample) := splice W (ofSample p.1,ofSample p.2)

theorem measurable_spliceSample {W : Set Plane} (hW : MeasurableSet W) : Measurable (spliceSample W) :=
  (measurable_splice hW).comp ((measurable_ofSample.comp measurable_fst).prodMk (measurable_ofSample.comp measurable_snd))

/-- The point process obtained by taking the points inside W from one copy,
and the points outside W from an independent copy, has its original law. -/
theorem splice_law (lam : ℝ≥0) {W : Set Plane} (hW : MeasurableSet W) :
    ((processLaw lam).prod (processLaw lam)).map (spliceSample W) = (processLaw lam).map ofSample := by
  apply MeasureTheory.ext_of_generate_finite gen rfl isPiSystem_gen
  · rintro _ ⟨A,ha,hb,rfl⟩
    have he : spliceSample W ⁻¹' miss A =
        (ofSample ⁻¹' miss (A ∩ W)) ×ˢ (ofSample ⁻¹' miss (A \ W)) := by
      change (fun p : Sample × Sample => (ofSample p.1,ofSample p.2)) ⁻¹' (splice W ⁻¹' miss A) = _
      rw [splice_miss]; rfl
    rw [Measure.map_apply (measurable_spliceSample hW) (measurableSet_miss ha hb),
      Measure.map_apply measurable_ofSample (measurableSet_miss ha hb),he,Measure.prod_prod,
      avoid_bounded lam (ha.inter hW) (hb.subset inter_subset_left),
      avoid_bounded lam (ha.diff hW) (hb.subset sdiff_subset), avoid_bounded lam ha hb,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← mul_add,
      measureReal_inter_add_sdiff hW hb.measure_lt_top.ne]
  · simp [Measure.map_apply,measurable_spliceSample hW,measurable_ofSample]

theorem splice_probability (lam : ℝ≥0) {W : Set Plane} (hW : MeasurableSet W) {E : Set Plane → Prop}
    (hE : MeasurableSet {ω : Sample | E (sites ω)}) :
    ((processLaw lam).prod (processLaw lam)) {p | E (combine W (sites p.1) (sites p.2))} =
      processLaw lam {ω | E (sites ω)} := by
  let A := {s : Config | E s.points}
  have hA : MeasurableSet A := measurable_event hE
  change ((processLaw lam).prod (processLaw lam)) (spliceSample W ⁻¹' A) = (processLaw lam) (ofSample ⁻¹' A)
  rw [← Measure.map_apply (measurable_spliceSample hW) hA,splice_law lam hW,Measure.map_apply measurable_ofSample hA]

/-- An arbitrary interior-dependent event is positively correlated with
an increasing exterior event if it is itself increasing under exterior additions. -/
theorem frozen_harris (lam : ℝ≥0) {W D : Set Plane} (hW : MeasurableSet W) (hD : Bornology.IsBounded D)
    (E H : Set Plane → Prop)
    (hE : MeasurableSet {ω : Sample | E (sites ω)}) (hH : MeasurableSet {ω : Sample | H (sites ω)})
    (einc : ∀ s t, s ∩ W = t ∩ W → s ⊆ t → E s → E t)
    (hinc : ∀ s t, s ⊆ t → H s → H t)
    (eD : ∀ s, E s ↔ E (s ∩ D)) (hD' : ∀ s, H s ↔ H (s ∩ D))
    (hOut : ∀ s, H s ↔ H (s \ W)) :
    processLaw lam {ω | E (sites ω)} * processLaw lam {ω | H (sites ω)} ≤
      processLaw lam {ω | E (sites ω) ∧ H (sites ω)} := by
  let M := processLaw lam
  let A (p : Sample × Sample) := E (combine W (sites p.1) (sites p.2))
  let T := {p : Sample × Sample | A p}
  let B := {ω : Sample | H (sites ω)}
  let V := {p : Sample × Sample | A p ∧ H (sites p.2)}
  have hmT : MeasurableSet T := (measurable_spliceSample hW) (measurable_event hE)
  have hmV : MeasurableSet V := hmT.inter (measurable_snd hH)
  have he (s t : Set Plane) : (combine W s t) \ W = t \ W := by
    ext x; simp only [combine,mem_sdiff,mem_union,mem_inter_iff]; tauto
  have hsame (s t : Set Plane) : H (combine W s t) ↔ H t :=
    (hOut _).trans ((he s t) ▸ (hOut t).symm)
  have heV : V = {p : Sample × Sample | E (combine W (sites p.1) (sites p.2)) ∧ H (combine W (sites p.1) (sites p.2))} := by
    ext p
    exact and_congr_right (fun _ => (hsame _ _).symm)
  have hV : (M.prod M) V = M {ω | E (sites ω) ∧ H (sites ω)} :=
    heV ▸ splice_probability lam hW (E := fun s => E s ∧ H s) (hE.inter hH)
  have hT : (M.prod M) T = M {ω | E (sites ω)} := splice_probability lam hW hE
  change M {ω | E (sites ω)} * M B ≤ M {ω | E (sites ω) ∧ H (sites ω)}
  rw [← hT,← hV,Measure.prod_apply hmT,Measure.prod_apply hmV,
    ← lintegral_mul_const _ (measurable_measure_prodMk_left (ν := M) hmT)]
  apply lintegral_mono
  intro ω
  let S := sites ω
  let F := fun t => E (combine W S t)
  have hmF : MeasurableSet {η : Sample | F (sites η)} := (measurable_const.prodMk measurable_id) hmT
  have hf (s t : Set Plane) (hst : s ⊆ t) : F s → F t := by
    apply einc
    · ext x; simp only [combine,mem_sdiff,mem_union,mem_inter_iff]; tauto
    · exact union_subset_union_right _ (sdiff_subset_sdiff_left hst)
  have hloc (s : Set Plane) : F s ↔ F (s ∩ D) := by
    have ha : combine W S s ∩ D = combine W S (s ∩ D) ∩ D := by
      ext x; simp only [combine,mem_sdiff,mem_union,mem_inter_iff]; tauto
    exact (eD _).trans (ha ▸ (eD _).symm)
  exact Colors.poisson_harris lam D hD F H hmF hH hf hinc hloc hD'

end OMA.S_mo_128912.ConfigLaw
end

/- Module PoissonChains -/
section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace OMA.S_mo_128912.Chains

/-- A chain of n unit steps, retaining a different Poisson point for each step. -/
def chain : ℕ → Set Plane → Plane → Prop
  | 0, _, _ => True
  | n+1, s, x => ∃ z ∈ s, dist x z < 1 ∧ chain n (s \ {z}) z

theorem chain_mono {s t : Set Plane} (hs : s ⊆ t) {x : Plane} {n : ℕ}
    (hc : chain n s x) : chain n t x := by
  induction n generalizing s t x with
  | zero => trivial
  | succ n ih =>
    obtain ⟨z,hz,hd,h⟩ := hc
    exact ⟨z,hs hz,hd,ih (Set.sdiff_subset_sdiff_left hs) h⟩

theorem chain_of_points {n : ℕ} {s : Set Plane} (v : Fin (n+1) → Plane)
    (hinj : Function.Injective v) (hs : ∀ i : Fin n, v i.succ ∈ s)
    (hd : ∀ i : Fin n, dist (v i.castSucc) (v i.succ) < 1) : chain n s (v 0) := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    refine ⟨v (0:Fin (n+1)).succ, hs 0, hd 0, ?_⟩
    apply ih (Fin.tail v) (hinj.comp (Fin.succ_injective _))
    · intro i
      refine ⟨hs i.succ, ?_⟩
      intro he
      exact Fin.succ_ne_zero i (Fin.succ_injective _ (hinj he))
    · intro i
      exact hd i.succ

theorem hop_implies_chain (ω : Sample) {n : ℕ} {x : Plane}
    (h : n ≤ (hops (sites ω) x).toNat) : chain n (sites ω) 0 := by
  classical
  rcases n.eq_zero_or_pos with rfl | hn
  · trivial
  have hv : x ∈ vertices (sites ω) := by
    by_contra hv
    simp [hops, hv] at h
    omega
  let a : vertices (sites ω) := ⟨0, Set.mem_insert _ _⟩
  let b : vertices (sites ω) := ⟨x, hv⟩
  have hd : n ≤ (gilbert (sites ω)).dist a b := by simpa [SimpleGraph.dist, hops, a, b, hv] using h
  obtain ⟨p,hp,hlen⟩ := (SimpleGraph.Reachable.of_dist_ne_zero (by omega :
    (gilbert (sites ω)).dist a b ≠ 0)).exists_path_of_dist
  have hnp : n ≤ p.length := hlen ▸ hd
  let v := fun i : Fin (n+1) => (p.getVert i.val).val
  have hv0 : v 0 = 0 := by simp [v,a]
  have hi : Function.Injective v := by
    intro i j he
    apply Fin.ext
    exact hp.getVert_injOn (show i.val ≤ p.length by omega) (show j.val ≤ p.length by omega) (Subtype.ext he)
  have hs (i : Fin n) : v i.succ ∈ sites ω := by
    have h' : v i.succ ∈ vertices (sites ω) := (p.getVert _).property
    rcases Set.mem_insert_iff.mp h' with hzero | hmem
    · exact (Fin.succ_ne_zero i (hi (hzero.trans hv0.symm))).elim
    · exact hmem
  have hstep (i : Fin n) : dist (v i.castSucc) (v i.succ) < 1 :=
    (p.adj_getVert_succ (show i.val < p.length by omega)).2
  simpa [hv0] using chain_of_points v hi hs hstep

/-- Measurable families of restrictions can exclude any finite list of
previously used points, even when those points depend on the sample. -/
theorem measurableSet_chain_restrict {Ω : Type*} [MeasurableSpace Ω]
    (w : Ω → Sample) (hw : Measurable w) (n : ℕ) (x : Ω → Plane) (hx : Measurable x)
    (A : Ω → Set Plane)
    (hA : ∀ g : Ω → Plane, Measurable g → MeasurableSet {u | g u ∈ A u}) :
    MeasurableSet {u | chain n (sites (w u) ∩ A u) (x u)} := by
  induction n generalizing x A with
  | zero => exact MeasurableSet.univ
  | succ n ih =>
    let y := fun (i : Cell × ℕ) (u : Ω) => position i.1 ((w u i.1).2 i.2)
    have hY (i : Cell × ℕ) : Measurable (y i) :=
      (measurable_position i.1).comp ((measurable_pi_apply i.2).comp (((measurable_pi_apply i.1).comp hw).snd))
    have hie (u : Ω) : chain (n+1) (sites (w u) ∩ A u) (x u) ↔
      ∃ i : Cell × ℕ, i.2 < (w u i.1).1 ∧ y i u ∈ A u ∧ dist (x u) (y i u) < 1 ∧
        chain n (sites (w u) ∩ (A u \ {y i u})) (y i u) := by
      constructor
      · rintro ⟨b, ⟨⟨z,j,hj,rfl⟩,ha⟩,hd,hc⟩
        exact ⟨(z,j),hj,ha,hd,by simpa only [Set.inter_sdiff_assoc] using hc⟩
      · rintro ⟨i,hj,ha,hd,hc⟩
        exact ⟨y i u,⟨⟨i.1,i.2,hj,rfl⟩,ha⟩,hd,by simpa only [Set.inter_sdiff_assoc] using hc⟩
    simp only [hie, Set.ofPred_exists]
    refine .iUnion fun i => ?_
    apply (measurableSet_lt measurable_const (((measurable_pi_apply i.1).comp hw).fst)).inter
    apply (hA _ (hY i)).inter
    apply (measurableSet_lt (hx.dist (hY i)) measurable_const).inter
    refine ih _ (hY i) (fun u => A u \ {y i u}) ?_
    intro g hg
    exact (hA g hg).inter (measurableSet_eq_fun hg (hY i)).compl

theorem measurableSet_chain {Ω : Type*} [MeasurableSpace Ω]
    (w : Ω → Sample) (hw : Measurable w) (n : ℕ) (x : Ω → Plane) (hx : Measurable x) :
    MeasurableSet {u | chain n (sites (w u)) (x u)} := by
  simpa only [Set.inter_univ] using measurableSet_chain_restrict w hw n x hx
    (fun _ => Set.univ) (fun _ _ => MeasurableSet.univ)

end OMA.S_mo_128912.Chains
end

/- Module BranchingBound -/
section
/-! The continuum first-moment bound obtained by integrating over the
first point of a simple chain. Each successive step costs the intensity
times the area of the open unit disk. -/

namespace OMA.S_mo_128912.Chains

open MeasureTheory ProbabilityTheory Set Mecke
open scoped ENNReal NNReal

theorem witness_area_bound (lam : ℝ≥0) (S : Finset Cell) (B : Plane → Set Plane → Prop)
    {U : Set Plane} (hU : MeasurableSet U) (hcut : ∀ x s, B x s → x ∈ U)
    (hB : ∀ z ∈ S, MeasurableSet {p : Mark × Sample | B (position z p.1) (sites p.2)})
    (b : ℝ≥0∞) (hb : ∀ x ∈ U, processLaw lam {ω | B x (insert x (sites ω))} ≤ b) :
    processLaw lam (witnessed S B) ≤ (lam:ℝ≥0∞) * volume U * b := by
  classical
  let F := fun x s => if B x s then (1 : ℝ≥0∞) else 0
  let X := fun ω => ∑ z ∈ S, cellSum z (fun u s => F (position z u) s) ω
  have hF z (hz : z ∈ S) : Measurable (fun p : Mark × Sample => F (position z p.1) (sites p.2)) :=
    Measurable.ite (hB z hz) measurable_const measurable_const
  have hX : Measurable X := Finset.measurable_fun_sum _ (fun z hz => measurable_cellSum z _ (hF z hz))
  have hle (ω : Sample) (hω : ω ∈ witnessed S B) : 1 ≤ X ω := by
    obtain ⟨z,hz,j,hj,h⟩ := hω
    have h1 : 1 ≤ cellSum z (fun u s => F (position z u) s) ω := by
      unfold cellSum
      have hsingle := Finset.single_le_sum (s := Finset.range (ω z).1)
        (f := fun k => F (position z ((ω z).2 k)) (sites ω))
        (fun _ _ => zero_le) (Finset.mem_range.mpr hj)
      simpa only [F, if_pos h] using hsingle
    exact h1.trans (Finset.single_le_sum (f := fun a => cellSum a (fun u s => F (position a u) s) ω) (fun _ _ => zero_le) hz)
  have hint (z : Cell) : (∫⁻ u, ∫⁻ ω, F (position z u) (insert (position z u) (sites ω))
      ∂processLaw lam ∂markLaw) ≤ b * markLaw (position z ⁻¹' U) := by
    rw [← lintegral_indicator_const ((measurable_position z) hU)]
    apply lintegral_mono
    intro u
    by_cases hu : position z u ∈ U
    · rw [Set.indicator_of_mem (show u ∈ position z ⁻¹' U from hu)]
      refine le_trans ?_ (hb _ hu)
      apply lintegral_le_meas
      · intro ω
        by_cases h : B (position z u) (insert (position z u) (sites ω)) <;> simp [F,h]
      · intro ω hω
        exact if_neg hω
    · rw [Set.indicator_of_notMem (show u ∉ position z ⁻¹' U from hu)]
      have hnot (s : Set Plane) : ¬ B (position z u) s := fun h => hu (hcut _ _ h)
      simp [F,hnot]
  calc
    _ ≤ ∫⁻ ω, X ω ∂processLaw lam := meas_le_lintegral₀ hX.aemeasurable hle
    _ = (lam:ℝ≥0∞) * ∑ z ∈ S, ∫⁻ u, ∫⁻ ω, F (position z u) (insert (position z u) (sites ω))
          ∂processLaw lam ∂markLaw := finite_window_mecke lam S F hF
    _ ≤ (lam:ℝ≥0∞) * ∑ z ∈ S, b * markLaw (position z ⁻¹' U) := by
      exact mul_le_mul_right (Finset.sum_le_sum fun z _ => hint z) _
    _ = (lam:ℝ≥0∞) * (∑ z ∈ S, markLaw (position z ⁻¹' U)) * b := by
      rw [← Finset.mul_sum]; ring
    _ ≤ _ := by gcongr; exact sum_mark_probabilities_le_area _ hU

theorem measure_chain_le (lam : ℝ≥0) (n : ℕ) (x : Plane) :
    processLaw lam {ω | chain n (sites ω) x} ≤ ((lam:ℝ≥0∞)*ENNReal.ofReal Real.pi)^n := by
  classical
  induction n generalizing x with
  | zero => simpa using (prob_le_one (μ := processLaw lam) (s := {ω | chain 0 (sites ω) x}))
  | succ n ih =>
    obtain ⟨N,hN⟩ := exists_nat_ge (dist 0 x + 1)
    let B := fun y (s : Set Plane) => dist x y < 1 ∧ chain n (s \ {y}) y
    let S := cellBox N
    have hcut (y s) (hy : B y s) : y ∈ Metric.ball x 1 := by
      rw [Metric.mem_ball, dist_comm]
      exact hy.1
    have hB (z : Cell) (_hz : z ∈ S) : MeasurableSet {p : Mark × Sample | B (position z p.1) (sites p.2)} := by
      let y := fun p : Mark × Sample => position z p.1
      have hy : Measurable y := (measurable_position z).comp measurable_fst
      refine (measurableSet_lt (measurable_const.dist hy) measurable_const).inter ?_
      have h := measurableSet_chain_restrict Prod.snd measurable_snd n y hy
        (fun p => ({y p} : Set Plane)ᶜ)
        (fun g hg => (measurableSet_eq_fun hg hy).compl)
      exact h
    have hb (y : Plane) (_hy : y ∈ Metric.ball x 1) : processLaw lam {ω | B y (insert y (sites ω))} ≤
        ((lam:ℝ≥0∞)*ENNReal.ofReal Real.pi)^n := by
      refine le_trans (measure_mono ?_) (ih y)
      intro ω h
      apply chain_mono (n := n) (x := y) (s := insert y (sites ω) \ {y}) _ h.2
      exact fun a ha => ha.1.resolve_left ha.2
    have hsub : {ω | chain (n+1) (sites ω) x} ⊆ witnessed S B := by
      rintro ω ⟨y,⟨z,j,hj,he⟩,hy,hc⟩
      have hn : dist 0 y ≤ (N:ℝ) := (dist_triangle 0 x y).trans (by linarith)
      subst y
      exact ⟨z,cellBox_of_near N _ _ hn,j,hj,hy,hc⟩
    refine (measure_mono hsub).trans ((witness_area_bound lam S B Metric.isOpen_ball.measurableSet
      hcut hB _ hb).trans_eq ?_)
    rw [pow_succ']
    simp

theorem measure_all_endpoints (lam : ℝ≥0) (n : ℕ) :
    processLaw lam (PoissonPaths.longHop n) ≤ ((lam:ℝ≥0∞)*ENNReal.ofReal Real.pi)^n := by
  refine (measure_mono ?_).trans (measure_chain_le lam n 0)
  rintro ω ⟨y,hy⟩
  exact hop_implies_chain ω hy

end OMA.S_mo_128912.Chains
end

/- Module WorstMoment -/
section
namespace OMA.S_mo_128912
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
/-- At least one actual Delaunay neighbor has this many finite hops from the origin. -/
def neighborDetourEvent (n : ℕ) : Set Sample :=
  {ω | ∃ x, DelaunayNeighbor (sites ω) x ∧ n ≤ (hops (sites ω) x).toNat}

private theorem mem_neighborDetourEvent_iff_labels (ω : Sample) (n : ℕ) :
    ω ∈ neighborDetourEvent n ↔ ∃ i, DelaunayNeighbor (sites ω) (labelPoint i ω) ∧
      n ≤ (hops (sites ω) (labelPoint i ω)).toNat := by
  constructor
  · rintro ⟨x,hx,hh⟩
    obtain ⟨i,rfl⟩ := (exists_labelPoint_iff ω x).mpr (Set.mem_insert_of_mem _ hx.1)
    exact ⟨i,hx,hh⟩
  · rintro ⟨i,hD,hn⟩
    exact ⟨_,hD,hn⟩

theorem measurableSet_neighborDetourEvent (n : ℕ) : MeasurableSet (neighborDetourEvent n) := by
  change MeasurableSet {ω | ω ∈ neighborDetourEvent n}
  simp only [mem_neighborDetourEvent_iff_labels, Set.ofPred_exists]
  refine .iUnion fun i => (measurableSet_delaunayNeighbor _ (measurable_labelPoint i)).inter ?_
  exact measurableSet_le measurable_const ((measurable_of_countable ENat.toNat).comp
    (measurable_hops _ (measurable_labelPoint i)))


end OMA.S_mo_128912
end

/- Module DetourPalm -/
section
/-! Transfer a witness at a random site of the stationary process to a
Delaunay neighbor of the typical point. -/

namespace OMA.S_mo_128912.PalmDetours

open MeasureTheory Set Metric
open scoped ENNReal NNReal

def detour (s : Set Plane) (n : ℕ) : Prop :=
  ∃ y, DelaunayNeighbor s y ∧ n ≤ (hops s y).toNat

private noncomputable def rootDistance (V : Set Plane) (y : Plane) : ℕ∞ := by
  classical
  exact if h : 0 ∈ V ∧ y ∈ V then (Geometry.unrootedGilbert V).edist ⟨0,h.1⟩ ⟨y,h.2⟩ else ⊤

private theorem rootDistance_vertices (s : Set Plane) (y : Plane) :
    rootDistance (vertices s) y = hops s y := by
  classical
  by_cases h : y ∈ vertices s
  · have hz : 0 ∈ vertices s ∧ y ∈ vertices s := ⟨Set.mem_insert 0 s,h⟩
    simp only [rootDistance,dif_pos hz,hops,dif_pos h]
    rfl
  · simp [rootDistance,hops,h]

private theorem detour_iff_of_eq_off_zero {s t : Set Plane} (h : ∀ z : Plane, z ≠ 0 → (z ∈ s ↔ z ∈ t))
    (n : ℕ) : detour s n ↔ detour t n := by
  have hv : vertices s = vertices t := by
    ext z
    by_cases hz : z = 0
    · simp [vertices,hz]
    · simpa [vertices,hz] using h z hz
  have hhop (y : Plane) : hops s y = hops t y := by rw [← rootDistance_vertices, hv, rootDistance_vertices]
  have hD (s t : Set Plane) (hh : ∀ z : Plane, z ≠ 0 → (z ∈ s ↔ z ∈ t)) (y : Plane)
      (hd : DelaunayNeighbor s y) : DelaunayNeighbor t y := by
    obtain ⟨hy,hy0,c,he,hc⟩ := hd
    exact ⟨(hh y hy0).mp hy,hy0,c,he,fun z hz hz0 hzy => hc z ((hh z hz0).mpr hz) hz0 hzy⟩
  constructor
  · rintro ⟨y,hd,hy⟩
    exact ⟨y,hD _ _ h y hd,(hhop y) ▸ hy⟩
  · rintro ⟨y,hd,hy⟩
    exact ⟨y,hD _ _ (fun z hz => (h z hz).symm) y hd,(hhop y).symm ▸ hy⟩

private theorem detour_recentered (s : Set Plane) (x : Plane) (n : ℕ) :
    detour (Geometry.recenteredSites s x) n ↔ detour ((fun z : Plane => z+(-x)) '' s) n := by
  apply detour_iff_of_eq_off_zero
  intro z h
  simp [Geometry.recenteredSites, h]

private theorem detour_inserted (s : Set Plane) (x : Plane) (n : ℕ) :
    detour (Geometry.recenteredSites (insert x s) x) n ↔
      detour ((fun z : Plane => z+(-x)) '' s) n := by
  apply detour_iff_of_eq_off_zero
  intro z h
  simp [Geometry.recenteredSites, h]

theorem detour_probability_inserted (lam : ℝ≥0) (x : Plane) (n : ℕ) :
    processLaw lam {ω | detour (Geometry.recenteredSites (insert x (sites ω)) x) n} =
      processLaw lam (neighborDetourEvent n) := by
  simp_rw [detour_inserted]
  exact ConfigLaw.measure_translated_sites lam (-x) (E := fun s => detour s n) (measurableSet_neighborDetourEvent n)

theorem measurable_detour_at {Ω : Type*} [MeasurableSpace Ω] (w : Ω → Sample) (hw : Measurable w)
    (x : Ω → Plane) (hx : Measurable x) (n : ℕ) :
    MeasurableSet {p | detour (Geometry.recenteredSites (sites (w p)) (x p)) n} := by
  simp_rw [detour_recentered]
  exact (ConfigLaw.measurable_translate_sample _ hx.neg w hw)
    (ConfigLaw.measurable_event (E := fun s => detour s n) (measurableSet_neighborDetourEvent n))

/-- An unrooted long detour with an endpoint in U costs at most λ·area(U)
times the probability of a detour at the typical origin. This counts all
measurable Delaunay witnesses, regardless of dependencies used to find one. -/
theorem local_endpoint_bound (lam : ℝ≥0) {U : Set Plane} (hU : MeasurableSet U)
    (hBound : Bornology.IsBounded U) (n : ℕ) :
    processLaw lam {ω | ∃ x ∈ sites ω, x ∈ U ∧ detour (Geometry.recenteredSites (sites ω) x) n} ≤
      (lam : ℝ≥0∞) * volume U * processLaw lam (neighborDetourEvent n) := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0:Plane)).mp hBound
  obtain ⟨N,hN⟩ := exists_nat_ge R
  let S := Mecke.cellBox N
  let B (x : Plane) (s : Set Plane) : Prop := x ∈ U ∧ detour (Geometry.recenteredSites s x) n
  have hsub : {ω | ∃ x ∈ sites ω, x ∈ U ∧ detour (Geometry.recenteredSites (sites ω) x) n} ⊆ Mecke.witnessed S B := by
    rintro ω ⟨x,⟨z,j,hj,rfl⟩,hx,hd⟩
    have hr : dist 0 (position z ((ω z).2 j)) ≤ (N : ℝ) := by rw [dist_comm]; exact (hR hx).trans hN
    exact ⟨z,Mecke.cellBox_of_near N z _ hr,j,hj,hx,hd⟩
  refine (measure_mono hsub).trans (Chains.witness_area_bound lam S B hU (fun _ _ h => h.1) ?_ _ ?_)
  · intro z _
    have hp : Measurable (fun p : Mark × Sample => position z p.1) := (measurable_position z).comp measurable_fst
    exact (hp hU).inter (measurable_detour_at _ measurable_snd _ hp n)
  · intro x _
    exact (measure_mono (fun ω h => h.2)).trans (detour_probability_inserted lam x n).le

end OMA.S_mo_128912.PalmDetours
end

/- Module CircuitEvent -/
section
/-! Measurability of the compact occupied circuit and gluing on the actual
whole-plane law, with only the inner disk frozen. -/

namespace OMA.S_mo_128912.Geometry

open MeasureTheory ProbabilityTheory Set Metric TopologicalSpace
open scoped ENNReal NNReal

def circuitShell (R : ℝ) : Set Plane := {w | R < dist w 0 ∧ dist w 0 ≤ 4*R+1}

theorem measurable_circuitShell (R : ℝ) : MeasurableSet (circuitShell R) :=
  (measurableSet_lt measurable_const (measurable_id.dist measurable_const)).inter
    (measurableSet_le (measurable_id.dist measurable_const) measurable_const)

def surrounds (C U : Set Plane) (R : ℝ) : Prop :=
  frontier U ⊆ C ∧ closedBall 0 28 ⊆ interior U ∧ ∀ w : Plane, 4*R < dist w 0 → w ∈ interior Uᶜ

/-- An actual compact connected occupied circuit that separates the inner
disk from all sites beyond 4R. Its grains are read only in the outer shell. -/
def circuitAt (S : Set Plane) (R ρ : ℝ) : Prop :=
  ∃ C U : Set Plane, IsCompact C ∧ IsPreconnected C ∧ surrounds C U R ∧
    C ⊆ ⋃ w : ↥(S ∩ circuitShell R), ball (w : Plane) ρ

abbrev surroundingCircuit (S : Set Plane) (R : ℝ) : Prop := circuitAt S R (1/2)

abbrev BallCode := ℕ × ℕ
noncomputable def basisCenter (i : BallCode) := denseSeq Plane i.1
noncomputable def basisRadius (i : BallCode) : ℝ := 1/(i.2+1 : ℝ)
noncomputable def basisBall (i : BallCode) := ball (basisCenter i) (basisRadius i)

def certifiedBall (T : Set Plane) (i : BallCode) (ρ : ℝ) : Prop := ∃ w ∈ T, dist (basisCenter i) w + basisRadius i < ρ

private def separatesVia (F : Finset BallCode) (R : ℝ) : Prop :=
  ∃ C U : Set Plane, IsCompact C ∧ IsPreconnected C ∧ surrounds C U R ∧ C ⊆ ⋃ i ∈ F, basisBall i

theorem finite_occupied_ball_cover {T C : Set Plane} {ρ : ℝ} (hC : IsCompact C) (hc : C ⊆ ⋃ w : T, ball (w : Plane) ρ) :
    ∃ F : Finset BallCode, (∀ i ∈ F, certifiedBall T i ρ) ∧ C ⊆ ⋃ i ∈ F, basisBall i := by
  classical
  let V := {i : BallCode | certifiedBall T i ρ}
  have hcov : C ⊆ ⋃ i : V, basisBall i.val := by
    intro x hx
    obtain ⟨w,hw⟩ := mem_iUnion.mp (hc hx)
    change dist x (w : Plane) < ρ at hw
    obtain ⟨l,hl⟩ := exists_nat_one_div_lt (show (0:ℝ) < (ρ-dist x (w:Plane))/3 by linarith)
    let r : ℝ := 1/(l+1 : ℝ)
    have hr : 0 < r := by dsimp [r]; positivity
    obtain ⟨k,hk⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq Plane) x r hr
    have hco : certifiedBall T (k,l) ρ := by
      refine ⟨w,w.property,?_⟩
      change dist (denseSeq Plane k) (w:Plane) + r < ρ
      have ht := dist_triangle (denseSeq Plane k) x (w:Plane)
      rw [dist_comm (denseSeq Plane k) x] at ht
      change r < _ at hl
      linarith
    exact mem_iUnion.mpr ⟨⟨(k,l),hco⟩,hk⟩
  obtain ⟨J,hJ⟩ := hC.elim_finite_subcover (fun i : V => basisBall i.val) (fun _ => isOpen_ball) hcov
  refine ⟨J.image Subtype.val,?_,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact j.property
  · intro x hx
    obtain ⟨i,hi,hm⟩ := mem_iUnion₂.mp (hJ hx)
    exact mem_iUnion₂.mpr ⟨i.val,Finset.mem_image_of_mem _ hi,hm⟩

private theorem circuit_iff_certificates (S : Set Plane) (R ρ : ℝ) :
    circuitAt S R ρ ↔ ∃ F : Finset BallCode, (∀ i ∈ F, certifiedBall (S ∩ circuitShell R) i ρ) ∧ separatesVia F R := by
  constructor
  · rintro ⟨C,U,hc,hp,hs,ho⟩
    obtain ⟨F,hF,hcov⟩ := finite_occupied_ball_cover hc ho
    exact ⟨F,hF,C,U,hc,hp,hs,hcov⟩
  · rintro ⟨F,hF,C,U,hc,hp,hs,hcov⟩
    refine ⟨C,U,hc,hp,hs,fun x hx => ?_⟩
    obtain ⟨i,hi,hm⟩ := mem_iUnion₂.mp (hcov hx)
    obtain ⟨w,hw,hw'⟩ := hF i hi
    apply mem_iUnion.mpr
    refine ⟨⟨w,hw⟩,?_⟩
    change dist x w < ρ
    change dist x (basisCenter i) < basisRadius i at hm
    linarith [dist_triangle x (basisCenter i) w]

theorem measurable_circuitAt (R ρ : ℝ) :
    MeasurableSet {ω | circuitAt (sites ω) R ρ} := by
  simp only [circuit_iff_certificates,Set.ofPred_exists]
  refine .iUnion fun F => MeasurableSet.inter ?_ (by exact MeasurableSet.const _)
  change MeasurableSet {ω | ∀ i ∈ F, certifiedBall (sites ω ∩ circuitShell R) i ρ}
  rw [Set.ofPred_forall]
  refine .iInter fun i => ?_
  by_cases hi : i ∈ F
  · simp only [hi,true_implies]
    simp only [certifiedBall,mem_inter_iff,and_assoc]
    apply measurable_exists_site
    intro j
    exact ((measurable_siteAt j) (measurable_circuitShell R)).inter
      (measurableSet_lt ((measurable_const.dist (measurable_siteAt j)).add measurable_const) measurable_const)
  · simp [hi]

theorem measurable_surroundingCircuit (R : ℝ) :
    MeasurableSet {ω | surroundingCircuit (sites ω) R} := measurable_circuitAt R _

theorem circuitAt_mono (R ρ : ℝ) {S T : Set Plane} (hst : S ⊆ T) (h : circuitAt S R ρ) :
    circuitAt T R ρ := by
  obtain ⟨C,U,hc,hp,hs,ho⟩ := h
  refine ⟨C,U,hc,hp,hs,?_⟩
  intro x hx
  obtain ⟨w,hw⟩ := mem_iUnion.mp (ho hx)
  exact mem_iUnion.mpr ⟨⟨w,hst w.property.1,w.property.2⟩,hw⟩

theorem surroundingCircuit_mono (R : ℝ) {S T : Set Plane} (hst : S ⊆ T) (h : surroundingCircuit S R) :
    surroundingCircuit T R := circuitAt_mono R _ hst h

theorem circuit_agree_shell {R ρ : ℝ} {S T : Set Plane} (h : S ∩ circuitShell R = T ∩ circuitShell R) :
    circuitAt S R ρ ↔ circuitAt T R ρ := by
  unfold circuitAt
  rw [h]

theorem circuit_observed (R : ℝ) (S : Set Plane) {ρ : ℝ} : circuitAt S R ρ ↔ circuitAt (S ∩ observation R) R ρ := by
  apply circuit_agree_shell
  ext x
  exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩

theorem circuit_outside (R : ℝ) (S : Set Plane) {ρ : ℝ} : circuitAt S R ρ ↔ circuitAt (S \ closedBall 0 R) R ρ := by
  apply circuit_agree_shell
  ext x
  exact ⟨fun h => ⟨⟨h.1,not_le_of_gt h.2.1⟩,h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩

theorem candidate_and_circuit_probability (lam : ℝ≥0) {R : ℝ} (hR : 50 ≤ R) :
    processLaw lam {ω | observableCandidate (sites ω) R} * processLaw lam {ω | surroundingCircuit (sites ω) R} ≤
      processLaw lam {ω | observableCandidate (sites ω) R ∧ surroundingCircuit (sites ω) R} :=
  ConfigLaw.frozen_harris lam isClosed_closedBall.measurableSet (show Bornology.IsBounded (observation R) from isBounded_closedBall)
    (fun s => observableCandidate s R) (fun s => surroundingCircuit s R)
    (measurable_observableCandidate R) (measurable_surroundingCircuit R) (observable_mono_frozen hR)
    (fun _ _ h => surroundingCircuit_mono R h) (observable_observed hR)
    (fun S => circuit_observed R S) (fun S => circuit_outside R S)


end OMA.S_mo_128912.Geometry
end

/- Module ClosedCircuits -/
section
/-! Closed Boolean grains admit measurable outer approximations by open
grains. On a finite observation window the overlaps of the approximants
eventually induce exactly the original strict Gilbert graph almost surely. -/

namespace OMA.S_mo_128912.Geometry

open Filter MeasureTheory ProbabilityTheory Set Metric TopologicalSpace
open scoped ENNReal NNReal

noncomputable def approximateRadius (k : ℕ) : ℝ := 1/2 + 1/(k+1 : ℝ)

theorem half_lt_approximateRadius (k : ℕ) : 1/2 < approximateRadius k := by
  unfold approximateRadius
  linarith [show 0 < 1/(k+1 : ℝ) by positivity]

/-- A countably described, measurable outer event for a closed-grain circuit. -/
def closedCircuitEnvelope (S : Set Plane) (R : ℝ) : Prop := ∀ k, circuitAt S R (approximateRadius k)

theorem measurable_closedCircuitEnvelope (R : ℝ) :
    MeasurableSet {ω | closedCircuitEnvelope (sites ω) R} := by
  simp only [closedCircuitEnvelope,Set.ofPred_forall]
  exact .iInter fun k => measurable_circuitAt R _

theorem stable_grain_radii {T : Set Plane} (hfinite : T.Finite)
    (hgeneric : ∀ a ∈ T, ∀ b ∈ T, dist a b ≠ 1) :
    ∃ k, ∀ a b : T, dist (a:Plane) (b:Plane) < 2*approximateRadius k → dist (a:Plane) (b:Plane) < 1 := by
  have ev : ∀ᶠ k : ℕ in atTop, ∀ a ∈ T, ∀ b ∈ T, dist a b < 2*approximateRadius k → dist a b < 1 := by
    apply (eventually_all_finite hfinite).mpr
    intro a ha
    apply (eventually_all_finite hfinite).mpr
    intro b hb
    by_cases h : dist a b < 1
    · exact Eventually.of_forall fun _ _ => h
    have hgt : 1 < dist a b := lt_of_le_of_ne (le_of_not_gt h) (hgeneric a ha b hb).symm
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt (show 0 < (dist a b-1)/2 by linarith)
    filter_upwards [eventually_ge_atTop m] with k hk
    have hdk : (m+1 : ℝ) ≤ (k+1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hk
    have hac := one_div_le_one_div_of_le (show 0 < (m:ℝ) + 1 by positivity) hdk
    intro hnear
    unfold approximateRadius at hnear
    linarith
  obtain ⟨k,hk⟩ := ev.exists
  exact ⟨k,fun a b => hk a a.property b b.property⟩

private theorem candidate_envelope_delaunay {S : Set Plane} {R : ℝ} (hR : 50 ≤ R)
    (hfin : (S ∩ observation R).Finite) (hgeneric : ∀ a ∈ S, ∀ b ∈ S, dist a b ≠ 1)
    (he : observableCandidate S R) (hc : closedCircuitEnvelope S R) :
    ∃ (u v : S), u.val ∈ closedBall 0 28 ∧ DelaunayNeighbor (recenteredSites S u) ((v:Plane)-u) ∧
      R-28 < ((hops (recenteredSites S u) ((v:Plane)-u)).toNat : ℝ) := by
  obtain ⟨k,hgap⟩ := stable_grain_radii hfin (fun a ha b hb => hgeneric a ha.1 b hb.1)
  let T := S ∩ observation R
  let ρ := approximateRadius k
  have hρ : (1/2:ℝ) < ρ := half_lt_approximateRadius k
  obtain ⟨C,U,_,hp,hs,hcover⟩ := hc k
  obtain ⟨u,hu,v,hv,x,_,y,_,j,hd,h1,h2,_,hx,hy,hsep,⟨huD,hxD,ha⟩,⟨hvD,hyD,hb⟩⟩ := he
  obtain ⟨γ,hγ⟩ := joinedIn_openOccupied_of_reachable ha
  obtain ⟨δ,hδ⟩ := joinedIn_openOccupied_of_reachable hb
  let O := ⋃ w : T, ball (w:Plane) ρ
  have hO : openOccupied T ⊆ O := by
    intro z hz
    obtain ⟨w,hw⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨w,ball_subset_ball hρ.le hw⟩
  have hcO : C ⊆ O := by
    intro z hz
    obtain ⟨w,hw⟩ := mem_iUnion.mp (hcover hz)
    exact mem_iUnion.mpr ⟨⟨w,w.property.1,w.property.2.2⟩,hw⟩
  have hγO : range γ ⊆ O := by rintro _ ⟨t,rfl⟩; exact hO (hγ t)
  have hδO : range δ ⊆ O := by rintro _ ⟨t,rfl⟩; exact hO (hδ t)
  have hur : u ∈ closedBall (0:Plane) 28 := by change dist u 0 ≤ 28; linarith
  have hvr : v ∈ closedBall (0:Plane) 28 := by change dist v 0 ≤ 28; linarith
  have hr : 0 < ρ := by linarith
  have hconnT : (unrootedGilbert T).Reachable ⟨u,huD⟩ ⟨v,hvD⟩ :=
    circuit_connects_stable_arms hgap (isPreconnected_range γ.continuous) (isPreconnected_range δ.continuous) hp
      hs.1 ⟨u,γ.source_mem_range,hs.2.1 hur⟩ ⟨x,γ.target_mem_range,hs.2.2 _ hx⟩
      ⟨v,δ.source_mem_range,hs.2.1 hvr⟩ ⟨y,δ.target_mem_range,hs.2.2 _ hy⟩
      (union_subset (union_subset hγO hcO) hδO) ⟨u,γ.source_mem_range,mem_ball_self hr⟩
      ⟨v,δ.source_mem_range,mem_ball_self hr⟩
  have hconn : (unrootedGilbert S).Reachable ⟨u,hu⟩ ⟨v,hv⟩ := hconnT.map (gilbertInclusion inter_subset_left)
  refine ⟨⟨u,hu⟩,⟨v,hv⟩,hur,recentered_DelaunayNeighbor (diskTest_global hu hv hd).1,?_⟩
  apply hops_of_separatedInside ⟨u,hu⟩ ⟨v,hv⟩ (o := 0) (L := 28) _ _ _ hsep hconn
  all_goals linarith

theorem candidate_closed_circuit_palm_tail (lam : ℝ≥0) {R : ℝ} (hR : 50 ≤ R)
    (n : ℕ) (hn : (n:ℝ) ≤ R-28) :
    processLaw lam {ω | observableCandidate (sites ω) R} * processLaw lam {ω | closedCircuitEnvelope (sites ω) R} ≤
      (lam:ℝ≥0∞) * volume (closedBall (0:Plane) 28) * processLaw lam (neighborDetourEvent n) := by
  have hfk := ConfigLaw.frozen_harris lam isClosed_closedBall.measurableSet
    (show Bornology.IsBounded (observation R) from isBounded_closedBall)
    (fun s => observableCandidate s R) (fun s => closedCircuitEnvelope s R)
    (measurable_observableCandidate R) (measurable_closedCircuitEnvelope R) (observable_mono_frozen hR)
    (fun s t hst hc k => circuitAt_mono R _ hst (hc k)) (observable_observed hR)
    (fun s => forall_congr' fun k => circuit_observed R s (ρ := approximateRadius k))
    (fun s => forall_congr' fun k => circuit_outside R s (ρ := approximateRadius k))
  apply hfk.trans
  apply le_trans _ (PalmDetours.local_endpoint_bound lam isClosed_closedBall.measurableSet isBounded_closedBall n)
  apply measure_mono_ae
  filter_upwards [ae_no_tangent_sites lam] with ω hgeneric
  rintro ⟨he,hc⟩
  obtain ⟨u,v,hu,hd,hh⟩ := candidate_envelope_delaunay hR (finite_sites_inter_closedBall_zero ω (4*R+1)) hgeneric he hc
  refine ⟨u,u.property,hu,(v:Plane)-u,hd,?_⟩
  have hle : (n:ℝ) ≤ ((hops (recenteredSites (sites ω) u) ((v:Plane)-u)).toNat : ℝ) := by linarith
  exact_mod_cast hle


end OMA.S_mo_128912.Geometry
end

/- Module SquareCircuits -/
section
/-! Square-annulus closed-grain circuits in the convention of
Ahlberg–Tassion–Teixeira, Lemma 4.6 (iii). -/

namespace OMA.S_mo_128912.Geometry

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal

def boxRadius (w : Plane) : ℝ := max |w 0| |w 1|

/-- A continuous closed curve in the square annulus from r to 2r whose
complement has a bounded component containing the origin. The curve need
not be simple. -/
def squareCircuit (O : Set Plane) (r : ℝ) : Prop :=
  ∃ (a : Plane) (γ : Path a a), range γ ⊆ O ∧
    (∀ w ∈ range γ, r ≤ boxRadius w ∧ boxRadius w ≤ 2*r) ∧
    0 ∉ range γ ∧ Bornology.IsBounded (connectedComponentIn (range γ)ᶜ 0)

private theorem band_of_square {R : ℝ} (hR : 50 ≤ R) {w : Plane}
    (h : 5*R/4 ≤ boxRadius w ∧ boxRadius w ≤ 2*(5*R/4)) :
    R+1 ≤ dist w 0 ∧ dist w 0 ≤ 4*R := by
  have h0 : |w 0| ≤ 2*(5*R/4) := (le_max_left _ _).trans h.2
  have h1 : |w 1| ≤ 2*(5*R/4) := (le_max_right _ _).trans h.2
  have hle : boxRadius w ≤ ‖w‖ := by
    apply max_le <;> exact PiLp.norm_apply_le w _
  rw [dist_zero_right]
  refine ⟨by linarith [h.1],?_⟩
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_two,Real.sqrt_le_iff]
  refine ⟨by linarith,?_⟩
  simp only [Real.norm_eq_abs]
  nlinarith [mul_self_le_mul_self (abs_nonneg _) h0,mul_self_le_mul_self (abs_nonneg _) h1,sq_nonneg R]

private theorem component_frontier_subset {C : Set Plane} (hC : IsClosed C) :
    frontier (connectedComponentIn Cᶜ 0) ⊆ C := by
  intro z hz
  by_contra hn
  have hz0 : z ∈ connectedComponentIn Cᶜ z := mem_connectedComponentIn hn
  have ho : IsOpen (connectedComponentIn Cᶜ z) := hC.isOpen_compl.connectedComponentIn
  obtain ⟨x,hxz,hx0⟩ := mem_closure_iff.mp hz.1 _ ho hz0
  have he := (connectedComponentIn_eq hx0).trans (connectedComponentIn_eq hxz).symm
  apply hz.2
  rw [he,ho.interior_eq]
  exact hz0

private theorem surrounds_of_band {C U : Set Plane} {R : ℝ} (hR : 50 ≤ R)
    (hfront : frontier U ⊆ C) (hU : IsOpen U) (hbounded : Bornology.IsBounded U) (h0 : (0:Plane) ∈ U)
    (hband : ∀ w ∈ C, R+1 ≤ dist w 0 ∧ dist w 0 ≤ 4*R) : surrounds C U R := by
  refine ⟨hfront,?_,?_⟩
  · intro w hw
    by_contra hn
    have hncl : w ∉ closure U := by
      intro hh
      have hy := (hband w (hfront ⟨hh,hn⟩)).1
      change dist w 0 ≤ 28 at hw
      linarith
    have hext : w ∈ interior Uᶜ := by simpa only [interior_compl,mem_compl_iff] using hncl
    obtain ⟨x,hx,hxf⟩ := connected_arm_meets_frontier (K := closedBall 0 28) isPreconnected_closedBall
      ⟨0,mem_closedBall_self (by norm_num),hU.interior_eq.symm ▸ h0⟩ ⟨w,hw,hext⟩
    have hy := (hband x (hfront hxf)).1
    change dist x 0 ≤ 28 at hx
    linarith
  · intro w hw
    rw [interior_compl]
    intro hcl
    have hwi : w ∈ interior U := by
      by_contra hn
      exact (not_lt_of_ge (hband w (hfront ⟨hcl,hn⟩)).2) hw
    obtain ⟨N,hN⟩ := hbounded.closure.subset_closedBall 0
    have hwpos : 0 < ‖w‖ := by rw [← dist_zero_right]; linarith
    let k : ℝ := max 1 ((N+1)/‖w‖)
    have hk : 1 ≤ k := le_max_left _ _
    have hkn : 0 ≤ k := by linarith
    have hkl : N+1 ≤ k*‖w‖ := (div_le_iff₀ hwpos).mp (le_max_right _ _)
    have he : k • w ∈ interior Uᶜ := by
      rw [interior_compl]
      intro hz
      have hbound := hN hz
      change dist (k • w) 0 ≤ N at hbound
      rw [dist_zero_right,norm_smul,Real.norm_of_nonneg hkn] at hbound
      linarith
    let K := (fun t : ℝ => t • w) '' Ici 1
    have hp : IsPreconnected K :=
      isPreconnected_Ici.image _ (show Continuous (fun t : ℝ => t • w) by fun_prop).continuousOn
    have hwK : w ∈ K := ⟨1,by simp,one_smul _ _⟩
    obtain ⟨x,⟨t,ht,rfl⟩,hxf⟩ := connected_arm_meets_frontier hp ⟨w,hwK,hwi⟩ ⟨k • w,⟨k,hk,rfl⟩,he⟩
    have hhi := (hband (t • w) (hfront hxf)).2
    change 1 ≤ t at ht
    rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ t)] at hhi
    rw [dist_zero_right] at hw
    nlinarith [mul_nonneg (show 0 ≤ t-1 by linarith) hwpos.le]

theorem square_circuit_to_envelope {S : Set Plane} {R : ℝ} (hR : 50 ≤ R)
    (h : squareCircuit (closedOccupied S) (5*R/4)) : closedCircuitEnvelope S R := by
  obtain ⟨a,γ,hocc,hbox,h0,hb⟩ := h
  let C := range γ
  let U := connectedComponentIn Cᶜ 0
  have hC : IsCompact C := isCompact_range γ.continuous
  have hband := fun w hw => band_of_square hR (hbox w hw)
  have hu : surrounds C U R := surrounds_of_band hR (component_frontier_subset hC.isClosed)
    hC.isClosed.isOpen_compl.connectedComponentIn hb (mem_connectedComponentIn h0) hband
  intro k
  refine ⟨C,U,hC,isPreconnected_range γ.continuous,hu,?_⟩
  intro x hx
  obtain ⟨w,hw⟩ := mem_iUnion.mp (hocc hx)
  have hxd : dist x (w:Plane) ≤ 1/2 := hw
  have hdist1 := dist_triangle x (w:Plane) 0
  have hdist2 := dist_triangle (w:Plane) x 0
  rw [dist_comm (w:Plane) x] at hdist2
  have hbandx := hband x hx
  have hs : (w:Plane) ∈ circuitShell R := ⟨by linarith [hbandx.1],by linarith [hbandx.2]⟩
  exact mem_iUnion.mpr ⟨⟨w,w.property,hs⟩,hxd.trans_lt (half_lt_approximateRadius k)⟩


end OMA.S_mo_128912.Geometry
end

/- Module RectangleCrossing -/
section
/-! Actual continuous horizontal and vertical crossings of a closed rectangle
in a specified subset of the Euclidean plane. -/
namespace OMA.S_mo_128912.Geometry
open Set Metric MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

/-- The closed coordinate rectangle. The indices 0 and 1 denote x and y. -/
def crossingRectangle (lo hi : Plane) : Set Plane := {z | ∀ j, lo j ≤ z j ∧ z j ≤ hi j}

/-- A continuous path in the given phase, from the lower to the upper face
perpendicular to axis i. Its entire trace remains in the closed rectangle. -/
def rectCross (O : Set Plane) (lo hi : Plane) (i : Fin 2) : Prop :=
  ∃ a b : Plane, a i = lo i ∧ b i = hi i ∧
    ∃ γ : Path a b, range γ ⊆ O ∩ crossingRectangle lo hi

theorem rectCross_mono {P Q : Set Plane} (h : P ⊆ Q) {lo hi : Plane} {i : Fin 2} :
    rectCross P lo hi i → rectCross Q lo hi i := by
  rintro ⟨a,b,ha,hb,γ,hγ⟩
  exact ⟨a,b,ha,hb,γ,fun z hz => ⟨h (hγ hz).1,(hγ hz).2⟩⟩

private theorem finite_rectCross {I : Type*} (D : I → Set Plane) (ho : ∀ i, IsOpen (D i))
    (P : I → Prop) (lo hi : Plane) (j : Fin 2) :
    rectCross (⋃ i : {i // P i}, D i.val) lo hi j ↔
      ∃ F : Finset I, (∀ i ∈ F, P i) ∧ rectCross (⋃ i ∈ F, D i) lo hi j := by
  classical
  constructor
  · rintro ⟨a,b,ha,hb,γ,hγ⟩
    obtain ⟨F,hF⟩ := (isCompact_range γ.continuous).elim_finite_subcover
      (fun i : {i // P i} => D i.val) (fun i => ho i.val) (fun z hz => (hγ hz).1)
    refine ⟨F.image Subtype.val,?_,a,b,ha,hb,γ,?_⟩
    · rintro i hi
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
      exact a.property
    · intro z hz
      obtain ⟨i,hi',hz'⟩ := mem_iUnion₂.mp (hF hz)
      exact ⟨mem_iUnion₂.mpr ⟨i.val,Finset.mem_image_of_mem _ hi',hz'⟩,(hγ hz).2⟩
  · rintro ⟨F,hF,hx⟩
    apply rectCross_mono _ hx
    rintro z hz
    obtain ⟨i,hi,hz'⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion.mpr ⟨⟨i,hF i hi⟩,hz'⟩

private theorem measurable_rectCross_basis (O : Sample → Set Plane) (good : BallCode → Sample → Prop)
    (hG : ∀ i, MeasurableSet {ω | good i ω})
    (hO : ∀ ω, O ω = ⋃ i : {i // good i ω}, basisBall i.val)
    (lo hi : Plane) (j : Fin 2) : MeasurableSet {ω | rectCross (O ω) lo hi j} := by
  simp only [hO,finite_rectCross basisBall (fun _ => isOpen_ball),Set.ofPred_exists]
  refine .iUnion fun F => MeasurableSet.inter ?_ (MeasurableSet.const _)
  change MeasurableSet {ω | ∀ i ∈ F, good i ω}
  simp only [Set.ofPred_forall]
  refine .iInter fun i => ?_
  by_cases hi : i ∈ F
  · simpa [hi] using hG i
  · simp [hi]

theorem measurable_rectCross_openOccupied (lo hi : Plane) (j : Fin 2) :
    MeasurableSet {ω | rectCross (openOccupied (sites ω)) lo hi j} := by
  apply measurable_rectCross_basis _ (fun i ω => certifiedBall (sites ω) i (1/2))
  · intro i
    apply measurable_exists_site
    intro k
    exact measurableSet_lt ((measurable_const.dist (measurable_siteAt k)).add measurable_const) measurable_const
  · intro ω
    ext x
    constructor
    · intro hx
      have hs : ({x} : Set Plane) ⊆ openOccupied (sites ω) := singleton_subset_iff.mpr hx
      obtain ⟨F,hF,hcov⟩ := finite_occupied_ball_cover isCompact_singleton hs
      obtain ⟨i,hi,hh⟩ := mem_iUnion₂.mp (hcov (mem_singleton x))
      exact mem_iUnion.mpr ⟨⟨i,hF i hi⟩,hh⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨w,hw,hd⟩ := i.property
      apply mem_iUnion.mpr
      refine ⟨⟨w,hw⟩,?_⟩
      change dist x w < 1/2
      change dist x (basisCenter i.val) < basisRadius i.val at hi
      linarith [dist_triangle x (basisCenter i.val) w]

private def vacantBall (S : Set Plane) (i : BallCode) : Prop :=
  ∀ w ∈ S, basisRadius i + 1/2 ≤ dist (basisCenter i) w

private theorem vacant_clearance {ω : Sample} {x : Plane} (hx : x ∉ closedOccupied (sites ω)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ sites ω, 1/2+ε ≤ dist x w := by
  let T := sites ω ∩ closedBall x 2
  have hT : T.Finite := finite_sites_inter_closedBall ω x 2
  have hfar (w : Plane) (hw : w ∈ sites ω) : 1/2 < dist x w := by
    by_contra! h
    exact hx (mem_iUnion.mpr ⟨⟨w,hw⟩,h⟩)
  by_cases hn : T.Nonempty
  · obtain ⟨z,hz,hm⟩ := Set.exists_min_image T (dist x) hT hn
    let ε := min 1 (dist x z-1/2)
    refine ⟨ε,lt_min (by norm_num) (sub_pos.mpr (hfar _ hz.1)),?_⟩
    intro w hw
    by_cases hwT : w ∈ T
    · have he : ε ≤ dist x z-1/2 := min_le_right _ _
      linarith [hm w hwT]
    · have he : ε ≤ 1 := min_le_left _ _
      have hd : 2 < dist w x := lt_of_not_ge (fun h => hwT ⟨hw,h⟩)
      linarith [dist_comm w x]
  · refine ⟨1,by norm_num,?_⟩
    intro w hw
    have hd : 2 < dist w x := lt_of_not_ge (fun h => hn ⟨w,hw,h⟩)
    linarith [dist_comm w x]

/-- The open vacant phase of the closed-grain Boolean model is exactly a
countable union of balls having a measurable clearance test. -/
private theorem vacant_eq_basis (ω : Sample) :
    (closedOccupied (sites ω))ᶜ = ⋃ i : {i // vacantBall (sites ω) i}, basisBall i.val := by
  ext x
  constructor
  · intro hx
    obtain ⟨ε,hε,hgap⟩ := vacant_clearance hx
    obtain ⟨l,hl⟩ := exists_nat_one_div_lt (show 0 < ε/3 by linarith)
    let r : ℝ := 1/(l+1:ℝ)
    have hr : 0 < r := by dsimp [r]; positivity
    obtain ⟨k,hk⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq Plane) x r hr
    have hv : vacantBall (sites ω) (k,l) := by
      intro w hw
      change r + 1/2 ≤ dist (denseSeq Plane k) w
      change r < ε/3 at hl
      linarith [hgap w hw,dist_triangle x (denseSeq Plane k) w]
    exact mem_iUnion.mpr ⟨⟨(k,l),hv⟩,hk⟩
  · intro hx hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨w,hw⟩ := mem_iUnion.mp hz
    change dist x (basisCenter i.val) < basisRadius i.val at hi
    change dist x (w:Plane) ≤ 1/2 at hw
    linarith [i.property w.val w.property,dist_triangle (basisCenter i.val) x w.val,dist_comm (basisCenter i.val) x]

theorem measurable_rectCross_vacant (lo hi : Plane) (j : Fin 2) :
    MeasurableSet {ω | rectCross ((closedOccupied (sites ω))ᶜ) lo hi j} := by
  apply measurable_rectCross_basis _ (fun i ω => vacantBall (sites ω) i) _ vacant_eq_basis
  intro i
  have hn : MeasurableSet {ω | ∃ w ∈ sites ω, dist (basisCenter i) w < basisRadius i + 1/2} :=
    measurable_exists_site _ fun k => measurableSet_lt (measurable_const.dist (measurable_siteAt k)) measurable_const
  convert hn.compl using 1
  ext ω
  simp [vacantBall,not_lt]

end OMA.S_mo_128912.Geometry
end

/- Module RectangleIntersection -/
section
/-! Opposite continuous crossings of a closed coordinate rectangle intersect.
The proof extends the four endpoints to alternating cardinal points in a disk. -/
namespace OMA.S_mo_128912.Geometry
open Set Metric TJK
open scoped unitInterval

private def squareCore : Set ℂ := {z | |z.re| ≤ 1/4 ∧ |z.im| ≤ 1/4}

private lemma core_in_disc : squareCore ⊆ closedBall (0:ℂ) 1 := by
  intro z hz
  change dist z 0 ≤ 1
  rw [dist_zero_right]
  linarith [Complex.norm_le_abs_re_add_abs_im z,hz.1,hz.2]

private lemma extend_end (F H : ℂ →ₗ[ℝ] ℝ) (T : Set ℂ) {e c : ℂ}
    (he : e ∈ T) (heD : e ∈ closedBall 0 1) (hcD : c ∈ closedBall 0 1)
    (hside : (F e = 1/4 ∧ F c = 1) ∨ (F e = -(1/4) ∧ F c = -1))
    (hH : |H e| ≤ 1/4) (hcz : H c = 0) :
    JoinedIn (closedBall 0 1 ∩ (T ∪ {z | 1/4 < |F z| ∧ |H z| ≤ 1/4})) e c := by
  apply JoinedIn.of_segment_subset
  intro z hz
  refine ⟨(convex_closedBall (0:ℂ) 1).segment_subset heD hcD hz,?_⟩
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  by_cases ht0 : t = 0
  · simpa [ht0] using (Or.inl he : e ∈ (T ∪ {z | 1/4 < |F z| ∧ |H z| ≤ 1/4}))
  right
  have htpos : 0 < t := ht.1.lt_of_ne' ht0
  have h0 : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have h1 : 1-t ≤ 1 := by linarith [ht.1]
  change 1/4 < |F (AffineMap.lineMap e c t)| ∧ |H (AffineMap.lineMap e c t)| ≤ 1/4
  rw [AffineMap.lineMap_apply_module]
  simp only [map_add,map_smul,smul_eq_mul,hcz,mul_zero,add_zero,abs_mul,abs_of_nonneg h0]
  constructor
  · rcases hside with ⟨he,hc⟩ | ⟨he,hc⟩
    · exact lt_of_lt_of_le (by rw [he,hc]; linarith) (le_abs_self _)
    · exact lt_of_lt_of_le (by rw [he,hc]; linarith) (neg_le_abs _)
  · exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans (by simpa using hH)

private lemma cardinal_cross (F H : ℂ →ₗ[ℝ] ℝ) {e w c d : ℂ} (γ : Path e w)
    (hdisc : range γ ⊆ closedBall 0 1)
    (he : F e = 1/4) (hw : F w = -(1/4)) (heH : |H e| ≤ 1/4) (hwH : |H w| ≤ 1/4)
    (hc : F c = 1) (hd : F d = -1) (hcH : H c = 0) (hdH : H d = 0)
    (hcD : c ∈ closedBall 0 1) (hdD : d ∈ closedBall 0 1) :
    JoinedIn (closedBall 0 1 ∩ (range γ ∪ {z | 1/4 < |F z| ∧ |H z| ≤ 1/4})) c d := by
  have e1 := extend_end F H (range γ) γ.source_mem_range (hdisc γ.source_mem_range) hcD
    (Or.inl ⟨he,hc⟩) heH hcH
  have e2 := extend_end F H (range γ) γ.target_mem_range (hdisc γ.target_mem_range) hdD
    (Or.inr ⟨hw,hd⟩) hwH hdH
  exact e1.symm.trans ((show JoinedIn (closedBall 0 1 ∩ (range γ ∪ {z | 1/4 < |F z| ∧ |H z| ≤ 1/4})) e w from ⟨γ,fun t =>
    ⟨hdisc (mem_range_self _),Or.inl (mem_range_self _)⟩⟩).trans e2)

private theorem semicircle_sign :
    Complex.I ∉ circleArc (0+Real.pi) (2*Real.pi-Real.pi) ∧
    -Complex.I ∉ circleArc 0 Real.pi := by
  constructor
  · rintro ⟨t,ht,he⟩
    have hi := congrArg Complex.im he
    simp [expI,Complex.exp_mul_I] at hi
    change Real.sin t = 1 at hi
    have h1 : Real.pi ≤ t := by linarith [ht.1]
    have h2 : t-Real.pi ≤ Real.pi := by linarith [ht.2]
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h1) h2
    rw [Real.sin_sub] at hsin
    simp at hsin
    linarith
  · rintro ⟨t,ht,he⟩
    have hi := congrArg Complex.im he
    simp [expI,Complex.exp_mul_I] at hi
    change Real.sin t = -1 at hi
    have hn := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by simpa using ht.2)
    linarith

private theorem intersect_square_complex {a b c d : ℂ} (γ : Path a b) (δ : Path c d)
    (ha : a.re = 1/4) (hb : b.re = -(1/4)) (hc : c.im = 1/4) (hd : d.im = -(1/4))
    (hg : range γ ⊆ squareCore) (hδ : range δ ⊆ squareCore) :
    (range γ ∩ range δ).Nonempty := by
  have hγ := cardinal_cross Complex.reCLM.toLinearMap Complex.imCLM.toLinearMap γ
    (hg.trans core_in_disc) ha hb (hg γ.source_mem_range).2 (hg γ.target_mem_range).2
    (c := (1:ℂ)) (d := (-1:ℂ)) (by simp) (by simp) (by simp) (by simp)
    (by simp [Metric.mem_closedBall]) (by simp [Metric.mem_closedBall])
  have hs := cardinal_cross Complex.imCLM.toLinearMap Complex.reCLM.toLinearMap δ
    (hδ.trans core_in_disc) hc hd (hδ δ.source_mem_range).1 (hδ δ.target_mem_range).1
    (c := Complex.I) (d := -Complex.I) (by simp) (by simp) (by simp) (by simp)
    (by simp [Metric.mem_closedBall]) (by simp [Metric.mem_closedBall])
  have hγ' : JoinedIn (closedBall 0 1 ∩ (range γ ∪ {z : ℂ | 1/4 < |z.re| ∧ |z.im| ≤ 1/4}))
      (expI 0) (expI (0+Real.pi)) := by simpa [expI,Complex.exp_mul_I] using hγ
  obtain ⟨Γ,hΓ⟩ := hγ'
  obtain ⟨Δ,hΔ⟩ := hs
  obtain ⟨z,hzD,hzG⟩ := intersect_paths_closed_disk Real.pi_pos (by linarith [Real.pi_pos] : Real.pi < 2*Real.pi)
    (p := Complex.I) (q := -Complex.I) (by simp [circle,Metric.mem_sphere]) (by simp [circle,Metric.mem_sphere])
    semicircle_sign.1 semicircle_sign.2 Δ Γ (by rintro _ ⟨t,rfl⟩; exact (hΔ t).1)
    (by rintro _ ⟨t,rfl⟩; exact (hΓ t).1)
  obtain ⟨t,ht⟩ := hzD
  obtain ⟨u,hu⟩ := hzG
  have hV : z ∈ range δ ∨ (1/4 < |z.im| ∧ |z.re| ≤ 1/4) := ht ▸ (hΔ t).2
  have hH : z ∈ range γ ∨ (1/4 < |z.re| ∧ |z.im| ≤ 1/4) := hu ▸ (hΓ u).2
  rcases hH with hz | hz <;> rcases hV with hz' | hz'
  · exact ⟨z,hz,hz'⟩
  · exact (not_lt_of_ge (hg hz).2 hz'.1).elim
  · exact (not_lt_of_ge (hδ hz').1 hz.1).elim
  · exact (not_lt_of_ge hz'.2 hz.1).elim


private noncomputable def rescaleCoord (a b x : ℝ) := (x-a)/(2*(b-a))-1/4

private lemma scale_faces {a b : ℝ} (h : a < b) :
    rescaleCoord a b a = -(1/4) ∧ rescaleCoord a b b = 1/4 := by
  constructor
  · simp [rescaleCoord]
  · unfold rescaleCoord
    field_simp [sub_ne_zero.mpr h.ne']; ring

private lemma scale_bounds {a b x : ℝ} (hw : a < b) (hx : a ≤ x ∧ x ≤ b) :
    |rescaleCoord a b x| ≤ 1/4 := by
  have hden : 0 < 2*(b-a) := by linarith
  have h0 := div_nonneg (sub_nonneg.mpr hx.1) hden.le
  have h1 : (x-a)/(2*(b-a)) ≤ 1/2 := (div_le_iff₀ hden).mpr (by linarith [hx.2])
  exact abs_le.mpr ⟨by dsimp [rescaleCoord]; linarith,by dsimp [rescaleCoord]; linarith⟩

private noncomputable def rectMap (lo hi z : Plane) : ℂ :=
  ⟨rescaleCoord (lo 0) (hi 0) (z 0),rescaleCoord (lo 1) (hi 1) (z 1)⟩

private theorem rectMap_continuous (lo hi : Plane) : Continuous (rectMap lo hi) := by
  unfold rectMap rescaleCoord
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

private theorem rectMap_injective {lo hi : Plane} (hw : ∀ i, lo i < hi i) :
    Function.Injective (rectMap lo hi) := by
  intro x y h
  have coord {a b x y : ℝ} (hh : a < b) (he : rescaleCoord a b x = rescaleCoord a b y) : x = y := by
    unfold rescaleCoord at he
    field_simp [sub_ne_zero.mpr hh.ne'] at he
    linarith
  ext i
  fin_cases i
  · exact coord (hw 0) (congrArg Complex.re h)
  · exact coord (hw 1) (congrArg Complex.im h)

private theorem rectMap_core {lo hi z : Plane} (hw : ∀ i, lo i < hi i)
    (hz : z ∈ crossingRectangle lo hi) : rectMap lo hi z ∈ squareCore :=
  ⟨scale_bounds (hw 0) (hz 0),scale_bounds (hw 1) (hz 1)⟩

/-- Opposite continuous crossings intersect inside any nondegenerate closed
rectangle. Endpoints and intermediate points may visit arbitrary boundary faces. -/
theorem rectCross_intersect {P Q : Set Plane} {lo hi : Plane} (hwh : ∀ i, lo i < hi i)
    (hp : rectCross P lo hi 0) (hq : rectCross Q lo hi 1) :
    (P ∩ Q ∩ crossingRectangle lo hi).Nonempty := by
  obtain ⟨a,b,ha,hb,γ,hγ⟩ := hp
  obtain ⟨c,d,hc,hd,δ,hδ⟩ := hq
  let f := rectMap lo hi
  let Γ := γ.symm.map (rectMap_continuous lo hi)
  let Δ := δ.symm.map (rectMap_continuous lo hi)
  have hΓ : range Γ ⊆ squareCore := by
    rintro _ ⟨t,rfl⟩
    apply rectMap_core hwh
    exact (hγ (γ.symm_range ▸ mem_range_self (f := γ.symm) t)).2
  have hΔ : range Δ ⊆ squareCore := by
    rintro _ ⟨t,rfl⟩
    apply rectMap_core hwh
    exact (hδ (δ.symm_range ▸ mem_range_self (f := δ.symm) t)).2
  have ha' : (f b).re = 1/4 := by change rescaleCoord _ _ (b 0) = _; rw [hb]; exact (scale_faces (hwh 0)).2
  have hb' : (f a).re = -(1/4) := by change rescaleCoord _ _ (a 0) = _; rw [ha]; exact (scale_faces (hwh 0)).1
  have hc' : (f d).im = 1/4 := by change rescaleCoord _ _ (d 1) = _; rw [hd]; exact (scale_faces (hwh 1)).2
  have hd' : (f c).im = -(1/4) := by change rescaleCoord _ _ (c 1) = _; rw [hc]; exact (scale_faces (hwh 1)).1
  obtain ⟨z,⟨u,hu⟩,v,hv⟩ := intersect_square_complex Γ Δ ha' hb' hc' hd' hΓ hΔ
  have hz : γ.symm u = δ.symm v := rectMap_injective hwh (hu.trans hv.symm)
  have hu' := hγ (γ.symm_range ▸ mem_range_self (f := γ.symm) u)
  have hv' := hδ (δ.symm_range ▸ mem_range_self (f := δ.symm) v)
  exact ⟨γ.symm u,⟨hu'.1,hz ▸ hv'.1⟩,hu'.2⟩

/-- Clip a continuous path to the part between its last hit on the near face
and its first subsequent hit on the far face. -/
theorem rectCross_clip_path {a b : Plane} (γ : Path a b) (lo hi : Plane) (i : Fin 2)
    (ha : a i ≤ lo i) (hw : lo i < hi i) (hb : hi i ≤ b i)
    (hs : ∀ z ∈ range γ, ∀ j, j ≠ i → lo j ≤ z j ∧ z j ≤ hi j) :
    rectCross (range γ) lo hi i := by
  let g (t : unitInterval) := (γ t) i
  have hg : Continuous g := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).comp γ.continuous
  obtain ⟨u,v,huv,hu,hv,hbnd⟩ := clip_continuous_levels g hg
    (by simpa [g] using ha) hw (by simpa [g] using hb)
  refine ⟨γ u,γ v,hu,hv,γ.subpath u v,?_⟩
  rw [Path.range_subpath_of_le _ _ _ huv.le]
  rintro _ ⟨t,ht,rfl⟩
  refine ⟨mem_range_self t,fun j => ?_⟩
  by_cases hji : j = i
  · subst j; exact hbnd _ ht
  · exact hs _ (mem_range_self _) j hji

end OMA.S_mo_128912.Geometry
end

/- Module FourStrips -/
section
/-! Four occupied long rectangles in a square annulus: crossings of adjacent
bands meet, and each route from the origin to the exterior crosses a band
in the short direction. -/

namespace OMA.S_mo_128912.Geometry

open Set Metric MeasureTheory Filter
open scoped unitInterval ENNReal NNReal

def sideLo (r : ℝ) (neg : Bool) := if neg then -2*r else r
def sideHi (r : ℝ) (neg : Bool) := if neg then -r else 2*r

def stripLo (r : ℝ) (i : Fin 2) (neg : Bool) : Plane :=
  WithLp.toLp 2 fun j => if j = i then -2*r else sideLo r neg

def stripHi (r : ℝ) (i : Fin 2) (neg : Bool) : Plane :=
  WithLp.toLp 2 fun j => if j = i then 2*r else sideHi r neg

def fourStripCrossings (O : Set Plane) (r : ℝ) : Prop :=
  ∀ (i : Fin 2) (b : Bool), rectCross O (stripLo r i b) (stripHi r i b) i

private theorem axis_swap_ne (i : Fin 2) : i.rev ≠ i := by fin_cases i <;> decide

private theorem interval_bounds {r : ℝ} (hr : 0 < r) (b : Bool) :
    -2*r ≤ sideLo r b ∧ sideLo r b < sideHi r b ∧ sideHi r b ≤ 2*r := by
  cases b <;> dsimp [sideLo,sideHi] <;> exact ⟨by linarith,by linarith,by linarith⟩

private theorem strip_width {r : ℝ} (hr : 0 < r) (i : Fin 2) (b : Bool) (j : Fin 2) :
    stripLo r i b j < stripHi r i b j := by
  by_cases he : j = i
  · simp [stripLo,stripHi,PiLp.toLp_apply,he]; linarith
  · simpa [stripLo,stripHi,PiLp.toLp_apply,he] using (interval_bounds hr b).2.1

private theorem clip_cross {O : Set Plane} {a b c d : Plane} {i : Fin 2}
    (h : rectCross O a b i) (h1 : a i ≤ c i) (h2 : c i < d i) (h3 : d i ≤ b i)
    (hs : ∀ j, j ≠ i → c j ≤ a j ∧ b j ≤ d j) : rectCross O c d i := by
  obtain ⟨x,y,hx,hy,γ,hγ⟩ := h
  apply rectCross_mono (fun z hz => (hγ hz).1)
  apply rectCross_clip_path γ _ _ i (hx ▸ h1) h2 (hy ▸ h3)
  intro z hz j hj
  exact ⟨(hs j hj).1.trans ((hγ hz).2 j).1,((hγ hz).2 j).2.trans (hs j hj).2⟩

private theorem adjacent_crossings_meet {r : ℝ} (hr : 0 < r) (b d : Bool) {P Q : Set Plane}
    (hp : rectCross P (stripLo r 0 b) (stripHi r 0 b) 0)
    (hq : rectCross Q (stripLo r 1 d) (stripHi r 1 d) 1) : (P ∩ Q).Nonempty := by
  let lo : Plane := !₂[sideLo r d, sideLo r b]
  let hi : Plane := !₂[sideHi r d, sideHi r b]
  have hw : ∀ i, lo i < hi i := by
    intro i
    fin_cases i
    · exact (interval_bounds hr d).2.1
    · exact (interval_bounds hr b).2.1
  have hp' : rectCross P lo hi 0 := by
    apply clip_cross hp (by exact (interval_bounds hr d).1) (hw 0) (by exact (interval_bounds hr d).2.2)
    intro j hj
    fin_cases j <;> simp_all [lo,hi,stripLo,stripHi,PiLp.toLp_apply]
  have hq' : rectCross Q lo hi 1 := by
    apply clip_cross hq (by exact (interval_bounds hr b).1) (hw 1) (by exact (interval_bounds hr b).2.2)
    intro j hj
    fin_cases j <;> simp_all [lo,hi,stripLo,stripHi,PiLp.toLp_apply]
  exact (rectCross_intersect hw hp' hq').mono inter_subset_left

private theorem abs_coord_le (x : Plane) (i : Fin 2) : |x i| ≤ boxRadius x := by
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

private theorem abs_coord_eq (x : Plane) : ∃ i : Fin 2, |x i| = boxRadius x := by
  by_cases h : |x 0| ≤ |x 1|
  · exact ⟨1,(max_eq_right h).symm⟩
  · exact ⟨0,(max_eq_left (le_of_not_ge h)).symm⟩

private theorem continuous_boxRadius : Continuous boxRadius :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).abs).max
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).abs)

private theorem crosses_short_side {a b : Plane} (γ : Path a b) {r : ℝ} (hr : 0 < r)
    (ha : boxRadius a = 0) (hb : boxRadius b = 2*r)
    (hband : ∀ z ∈ range γ, boxRadius z ≤ 2*r) :
    ∃ (i : Fin 2) (neg : Bool), rectCross (range γ) (stripLo r i neg) (stripHi r i neg) i.rev := by
  obtain ⟨j,hj⟩ := abs_coord_eq b
  have hjb := hj.trans hb
  have hja : a j = 0 := abs_eq_zero.mp ((abs_coord_le a j).trans_eq ha |>.antisymm (abs_nonneg _))
  have hne : j ≠ j.rev := (axis_swap_ne j).symm
  have horth (z : Plane) (hz : z ∈ range γ) (k : Fin 2) (hk : k ≠ j) (neg : Bool) :
      stripLo r j.rev neg k ≤ z k ∧ z k ≤ stripHi r j.rev neg k := by
    have he : k = j.rev := by fin_cases j <;> fin_cases k <;> simp_all
    simpa only [stripLo,stripHi,PiLp.toLp_apply,if_pos he,neg_mul] using
      abs_le.mp ((abs_coord_le z k).trans (hband z hz))
  by_cases hsign : 0 ≤ b j
  · refine ⟨j.rev,false,?_⟩
    rw [Fin.rev_rev]
    apply rectCross_clip_path γ _ _ j
    · simp [stripLo,PiLp.toLp_apply,hne,sideLo,hja,hr.le]
    · exact strip_width hr _ _ j
    · simpa [stripHi,PiLp.toLp_apply,hne,sideHi,abs_of_nonneg hsign] using hjb.ge
    · exact fun z hz k hk => horth z hz k hk false
  · refine ⟨j.rev,true,?_⟩
    rw [Fin.rev_rev,← γ.symm_range]
    apply rectCross_clip_path γ.symm _ _ j
    · simp only [stripLo,PiLp.toLp_apply,if_neg hne,sideLo,ite_true]
      rw [abs_of_neg (lt_of_not_ge hsign)] at hjb
      linarith
    · exact strip_width hr _ _ j
    · simp [stripHi,PiLp.toLp_apply,hne,sideHi,hja,hr.le]
    · intro z hz k hk
      exact horth z (γ.symm_range ▸ hz) k hk true

private theorem escaping_path_crosses {w : Plane} (γ : Path 0 w) {r : ℝ} (hr : 0 < r)
    (hw : 2*r ≤ boxRadius w) :
    ∃ (i : Fin 2) (neg : Bool), rectCross (range γ) (stripLo r i neg) (stripHi r i neg) i.rev := by
  let g (t : unitInterval) := boxRadius (γ t)
  obtain ⟨a,b,hab,ha,hb,hband⟩ := clip_continuous_levels g (continuous_boxRadius.comp γ.continuous)
    (r := 0) (by simp [g,boxRadius]) (show 0 < 2*r by positivity) (by simpa [g] using hw)
  let δ := γ.subpath a b
  have hd : range δ = γ '' Icc a b := Path.range_subpath_of_le _ _ _ hab.le
  obtain ⟨i,neg,hc⟩ := crosses_short_side δ hr ha hb (by
    rw [hd]
    rintro _ ⟨t,ht,rfl⟩
    exact (hband _ ht).2)
  exact ⟨i,neg,rectCross_mono (hd ▸ image_subset_range _ _) hc⟩


private theorem strip_radial_bounds {r : ℝ} (hr : 0 < r) {i : Fin 2} {b : Bool} {z : Plane}
    (hz : z ∈ crossingRectangle (stripLo r i b) (stripHi r i b)) : r ≤ boxRadius z ∧ boxRadius z ≤ 2*r := by
  have h : ∀ j, -2*r ≤ z j ∧ z j ≤ 2*r := by
    intro j
    have hj := hz j
    by_cases e : j = i
    · simpa [stripLo,stripHi,PiLp.toLp_apply,e] using hj
    · simp only [stripLo,stripHi,PiLp.toLp_apply,if_neg e] at hj
      exact ⟨(interval_bounds hr b).1.trans hj.1,hj.2.trans (interval_bounds hr b).2.2⟩
  have he := hz i.rev
  simp only [stripLo,stripHi,PiLp.toLp_apply,if_neg (axis_swap_ne i)] at he
  have hl : r ≤ |z i.rev| := by
    cases b
    · exact he.1.trans (le_abs_self _)
    · have hv : z i.rev ≤ -r := he.2
      linarith [neg_abs_le (z i.rev)]
  exact ⟨hl.trans (abs_coord_le _ _),max_le (abs_le.mpr (by simpa only [neg_mul] using h 0))
    (abs_le.mpr (by simpa only [neg_mul] using h 1))⟩

private theorem bounded_of_box {K : Set Plane} {r : ℝ} (hr : 0 < r) (h : ∀ z ∈ K, boxRadius z ≤ 2*r) :
    Bornology.IsBounded K := by
  apply (isBounded_iff_subset_closedBall 0).2 ⟨4*r,?_⟩
  intro z hz
  have ha := (abs_coord_le z 0).trans (h z hz)
  have hb := (abs_coord_le z 1).trans (h z hz)
  rw [mem_closedBall,dist_zero_right,EuclideanSpace.norm_eq,Fin.sum_univ_two,Real.sqrt_le_iff]
  simp only [Real.norm_eq_abs]
  exact ⟨by positivity,by nlinarith [mul_self_le_mul_self (abs_nonneg _) ha,mul_self_le_mul_self (abs_nonneg _) hb,sq_nonneg r]⟩

/-- A finite path-connected union of path traces is traversed by a closed
continuous path. Reversal and repetition are allowed. -/
private theorem loop_of_finite_traces {Idx : Type*} [Fintype Idx] {a b : Idx → Plane} (γ : ∀ i, Path (a i) (b i))
    {K : Set Plane} (hconn : IsPathConnected K) (hK : K = ⋃ i, range (γ i)) :
    ∃ x : Plane, ∃ δ : Path x x, range δ = K := by
  classical
  obtain ⟨x,hx⟩ := hconn.nonempty
  have initial (i : Idx) : ∃ δ : Path x x, range (γ i) ⊆ range δ ∧ range δ ⊆ K := by
    have hi : range (γ i) ⊆ K := hK ▸ subset_iUnion (fun i => range (γ i)) i
    obtain ⟨α,hα⟩ := hconn.joinedIn x hx (a i) (hi (γ i).source_mem_range)
    obtain ⟨β,hβ⟩ := hconn.joinedIn (b i) (hi (γ i).target_mem_range) x hx
    refine ⟨(α.trans (γ i)).trans β,?_,?_⟩
    · simp only [Path.trans_range]
      exact subset_union_right.trans subset_union_left
    · simp only [Path.trans_range]
      exact union_subset (union_subset (by rintro _ ⟨t,rfl⟩; exact hα t) hi) (by rintro _ ⟨t,rfl⟩; exact hβ t)
  have coverLoop (F : Finset Idx) : ∃ δ : Path x x, (∀ i ∈ F, range (γ i) ⊆ range δ) ∧ range δ ⊆ K := by
    induction F using Finset.induction_on with
    | empty => exact ⟨Path.refl x,by simp,by simpa only [Path.refl_range,singleton_subset_iff] using hx⟩
    | insert i F _ ih =>
      obtain ⟨u,hu,huK⟩ := initial i
      obtain ⟨v,hv,hvK⟩ := ih
      refine ⟨u.trans v,?_,?_⟩
      · intro j hj
        rw [Path.trans_range]
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact hu.trans subset_union_left
        · exact (hv _ hj).trans subset_union_right
      · rw [Path.trans_range]
        exact union_subset huK hvK
  obtain ⟨δ,hd,hsub⟩ := coverLoop Finset.univ
  exact ⟨x,δ,hsub.antisymm (hK ▸ iUnion_subset (fun i => hd i (Finset.mem_univ _)))⟩

theorem four_strip_crossings_square_circuit {O : Set Plane} {r : ℝ} (hr : 0 < r)
    (hc : fourStripCrossings O r) : squareCircuit O r := by
  classical
  let Idx := Fin 2 × Bool
  have witnesses : ∀ (j : Idx), ∃ (a b : Plane) (γ : Path a b),
      a j.1 = stripLo r j.1 j.2 j.1 ∧ b j.1 = stripHi r j.1 j.2 j.1 ∧
      range γ ⊆ O ∩ crossingRectangle (stripLo r j.1 j.2) (stripHi r j.1 j.2) := by
    intro j
    obtain ⟨a,b,ha,hb,γ,hγ⟩ := hc j.1 j.2
    exact ⟨a,b,γ,ha,hb,hγ⟩
  choose a b γ ha hb hin using witnesses
  let S (j : Idx) := range (γ j)
  let K := ⋃ j, S j
  have hS (j : Idx) : S j ⊆ K := subset_iUnion _ _
  have hcross (j : Idx) : rectCross (S j) (stripLo r j.1 j.2) (stripHi r j.1 j.2) j.1 :=
    ⟨a j,b j,ha j,hb j,γ j,fun z hz => ⟨hz,(hin j hz).2⟩⟩
  have hadj (s t : Bool) : (S (0,s) ∩ S (1,t)).Nonempty := adjacent_crossings_meet hr s t (hcross _) (hcross _)
  have hpath (j : Idx) : IsPathConnected (S j) := by
    refine ⟨γ j 0,mem_range_self _,?_⟩
    rintro _ ⟨t,rfl⟩
    refine ⟨(γ j).subpath 0 t,fun k => ?_⟩
    have hm : range ((γ j).subpath 0 t) ⊆ range (γ j) := by
      rw [Path.range_subpath]
      exact image_subset_range _ _
    exact hm (mem_range_self k)
  have hp0 := (hpath (0,false)).union (hpath (1,false)) (hadj false false)
  have hp1 := hp0.union (hpath (0,true)) (by
    obtain ⟨z,hz,hz'⟩ := hadj true false
    exact ⟨z,Or.inr hz',hz⟩)
  have hp2 := hp1.union (hpath (1,true)) (by
    obtain ⟨z,hz,hz'⟩ := hadj true true
    exact ⟨z,Or.inr hz,hz'⟩)
  have hEq : K = ((S (0,false) ∪ S (1,false)) ∪ S (0,true)) ∪ S (1,true) := by
    ext z
    constructor
    · intro hz
      obtain ⟨⟨i,c⟩,hi⟩ := mem_iUnion.mp hz
      fin_cases i <;> cases c <;> simp only [mem_union] <;> tauto
    · rintro (((h|h)|h)|h)
      all_goals exact hS _ h
  have hcomp : IsCompact K := isCompact_iUnion (fun j => isCompact_range (γ j).continuous)
  have hbound : ∀ z ∈ K, r ≤ boxRadius z ∧ boxRadius z ≤ 2*r := by
    intro z hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    exact strip_radial_bounds hr (hin j hj).2
  have h0 : (0:Plane) ∉ K := by
    intro hz
    have h := (hbound _ hz).1
    simp [boxRadius] at h
    linarith
  let U := connectedComponentIn Kᶜ 0
  have hUop : IsOpen U := hcomp.isClosed.isOpen_compl.connectedComponentIn
  have hU0 : (0:Plane) ∈ U := mem_connectedComponentIn h0
  have hUpath : IsPathConnected U := hUop.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.2 h0)
  have hUout : ∀ z ∈ U, boxRadius z ≤ 2*r := by
    intro z hz
    by_contra! hlarge
    obtain ⟨ξ,hξ⟩ := hUpath.joinedIn 0 hU0 z hz
    obtain ⟨i,c,he⟩ := escaping_path_crosses ξ hr hlarge.le
    have hh := hcross (i,c)
    have hm : (range ξ ∩ S (i,c)).Nonempty := by
      fin_cases i
      · obtain ⟨x,⟨hs,hx⟩,_⟩ := rectCross_intersect (strip_width hr 0 c) hh he
        exact ⟨x,hx,hs⟩
      · obtain ⟨x,⟨hx,hs⟩,_⟩ := rectCross_intersect (strip_width hr 1 c) he hh
        exact ⟨x,hx,hs⟩
    obtain ⟨_,⟨t,rfl⟩,hs⟩ := hm
    exact (connectedComponentIn_subset Kᶜ 0 (hξ t)) (hS _ hs)
  obtain ⟨x,δ,hδ⟩ := loop_of_finite_traces γ (hEq.symm ▸ hp2) (show K = ⋃ i, range (γ i) from rfl)
  refine ⟨x,δ,?_,hδ ▸ hbound,hδ ▸ h0,hδ ▸ bounded_of_box hr hUout⟩
  rw [hδ]
  exact iUnion_subset (fun j => (hin j).trans inter_subset_left)

theorem four_strip_crossings_closed_circuit {S : Set Plane} {R : ℝ} (hR : 50 ≤ R)
    (h : fourStripCrossings (closedOccupied S) (5*R/4)) : closedCircuitEnvelope S R :=
  square_circuit_to_envelope hR (four_strip_crossings_square_circuit (by linarith) h)

end OMA.S_mo_128912.Geometry
end

/- Module RectangleClosedMeasure -/
section
/-! Closed Boolean rectangle crossings are Borel in the marked-cell sample.
Clipped closed grains form a finite family in a rectangle. Its intersection
graph and its two faces give a countable site-label certificate. -/

namespace OMA.S_mo_128912.Geometry

open Set Metric MeasureTheory Filter TopologicalSpace

theorem isCompact_crossingRectangle (lo hi : Plane) : IsCompact (crossingRectangle lo hi) := by
  let box := pi univ fun i : Fin 2 => Icc (lo i) (hi i)
  have he : crossingRectangle lo hi = (WithLp.toLp 2 : (Fin 2 → ℝ) → Plane) '' box := by
    ext z
    constructor
    · intro hz
      exact ⟨z.ofLp,fun i _ => hz i,rfl⟩
    · rintro ⟨w,hw,rfl⟩ i
      exact hw i (mem_univ i)
  rw [he]
  exact (isCompact_univ_pi (fun i : Fin 2 => isCompact_Icc (α := ℝ) (a := lo i) (b := hi i))).image
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ))

theorem convex_crossingRectangle (lo hi : Plane) : Convex ℝ (crossingRectangle lo hi) := by
  intro x hx y hy a b ha hb hab i
  exact convex_Icc (𝕜 := ℝ) (lo i) (hi i) (hx i) (hy i) ha hb hab

private def grainTouch (K : Set Plane) (u v : Plane) : Prop :=
  ∃ z ∈ K, dist z u ≤ 1/2 ∧ dist z v ≤ 1/2

private theorem closed_grainTouch {K : Set Plane} (hc : IsCompact K) :
    IsClosed {p : Plane × Plane | grainTouch K p.1 p.2} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let D : Set ((Plane × Plane) × K) := {q | dist (q.2 : Plane) q.1.1 ≤ 1/2 ∧ dist (q.2:Plane) q.1.2 ≤ 1/2}
  have hd : IsClosed D := (isClosed_le ((continuous_subtype_val.comp continuous_snd).dist (continuous_fst.comp continuous_fst))
    continuous_const).inter (isClosed_le ((continuous_subtype_val.comp continuous_snd).dist
      (continuous_snd.comp continuous_fst)) continuous_const)
  have he : {p : Plane × Plane | grainTouch K p.1 p.2} = Prod.fst '' D := by
    ext p
    exact ⟨fun ⟨z,hz,hl,hr⟩ => ⟨(p,⟨z,hz⟩),⟨hl,hr⟩,rfl⟩,
      fun ⟨⟨q,z⟩,hh,he⟩ => he ▸ ⟨z,z.property,hh.1,hh.2⟩⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace D hd

private def clippedEdge (S K : Set Plane) (u v : Plane) : Prop := u ∈ S ∧ v ∈ S ∧ grainTouch K u v
private abbrev clippedReach (S K : Set Plane) := Relation.ReflTransGen (clippedEdge S K)

private theorem chain_of_preconnected {S T K L : Set Plane} (hT : T ⊆ S) (hfin : T.Finite)
    (hK : IsClosed K) (hL : IsPreconnected L)
    (hcover : L ⊆ ⋃ w : T, K ∩ closedBall (w:Plane) (1/2)) {u v : T}
    (hu : (L ∩ (K ∩ closedBall (u:Plane) (1/2))).Nonempty)
    (hv : (L ∩ (K ∩ closedBall (v:Plane) (1/2))).Nonempty) : clippedReach S K u v := by
  classical
  let := hfin.fintype
  let D (w : T) := K ∩ closedBall (w:Plane) (1/2)
  let reach (w : T) := clippedReach S K u w
  let A := ⋃ w : {q : T // reach q}, D w.val
  let B := ⋃ w : {q : T // ¬ reach q}, D w.val
  have ha : IsClosed A := isClosed_iUnion_of_finite (fun _ => hK.inter isClosed_closedBall)
  have hb : IsClosed B := isClosed_iUnion_of_finite (fun _ => hK.inter isClosed_closedBall)
  by_contra hn
  have hcov : L ⊆ A ∪ B := by
    intro x hx
    obtain ⟨w,hw⟩ := mem_iUnion.mp (hcover hx)
    by_cases h : reach w
    · exact Or.inl (mem_iUnion.mpr ⟨⟨w,h⟩,hw⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨w,h⟩,hw⟩)
  obtain ⟨x,hx,hu'⟩ := hu
  obtain ⟨y,hy,hv'⟩ := hv
  obtain ⟨z,_,hzA,hzB⟩ := (isPreconnected_closed_iff.mp hL) A B ha hb hcov
    ⟨x,hx,mem_iUnion.mpr ⟨⟨u,.refl⟩,hu'⟩⟩ ⟨y,hy,mem_iUnion.mpr ⟨⟨v,hn⟩,hv'⟩⟩
  obtain ⟨a,ha⟩ := mem_iUnion.mp hzA
  obtain ⟨b,hb⟩ := mem_iUnion.mp hzB
  exact b.property (a.property.tail ⟨hT a.val.property,hT b.val.property,z,ha.1,ha.2,hb.2⟩)

private theorem joined_of_chain {S K : Set Plane} (hconv : Convex ℝ K) {u v : Plane} (hu : u ∈ S)
    (h : clippedReach S K u v) {x y : Plane}
    (hx : x ∈ K ∩ closedBall u (1/2)) (hy : y ∈ K ∩ closedBall v (1/2)) :
    JoinedIn (closedOccupied S ∩ K) x y := by
  have join (w : Plane) (hw : w ∈ S) {a b : Plane} (ha : a ∈ K ∩ closedBall w (1/2))
      (hb : b ∈ K ∩ closedBall w (1/2)) : JoinedIn (closedOccupied S ∩ K) a b := by
    apply (JoinedIn.of_segment_subset ((hconv.inter (convex_closedBall w (1/2))).segment_subset ha hb)).mono
    exact fun z hz => ⟨mem_iUnion.mpr ⟨⟨w,hw⟩,hz.2⟩,hz.1⟩
  induction h generalizing y with
  | refl => exact join u hu hx hy
  | tail hxy hyz ih =>
    obtain ⟨_,hv,z,hK,ha,hb⟩ := hyz
    exact (ih ⟨hK,ha⟩).trans (join _ hv ⟨hK,hb⟩ hy)

private def face (K : Set Plane) (i : Fin 2) (a : ℝ) := K ∩ {z | z i = a}

private theorem compact_face {K : Set Plane} (hc : IsCompact K) (i : Fin 2) (t : ℝ) : IsCompact (face K i t) :=
  hc.inter_right (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i) continuous_const)

private theorem closed_cross_iff (ω : Sample) (lo hi : Plane) (i : Fin 2) :
    let K := crossingRectangle lo hi
    rectCross (closedOccupied (sites ω)) lo hi i ↔ ∃ u ∈ sites ω, ∃ v ∈ sites ω,
      grainTouch (face K i (lo i)) u u ∧ grainTouch (face K i (hi i)) v v ∧ clippedReach (sites ω) K u v := by
  let K := crossingRectangle lo hi
  let S := sites ω
  have hc := isCompact_crossingRectangle lo hi
  obtain ⟨N,hN⟩ := hc.isBounded.subset_closedBall 0
  let T := S ∩ closedBall (0:Plane) (N+1)
  have hfin : T.Finite := finite_sites_inter_closedBall_zero ω (N+1)
  have centers {z w : Plane} (hz : z ∈ K) (hw : w ∈ S) (hd : dist z w ≤ 1/2) : w ∈ T := by
    refine ⟨hw,?_⟩
    change dist w 0 ≤ N+1
    have hm : dist z 0 ≤ N := hN hz
    linarith [dist_triangle w z 0,dist_comm w z]
  constructor
  · rintro ⟨a,b,ha,hb,γ,hγ⟩
    have haa := hγ γ.source_mem_range
    have hbb := hγ γ.target_mem_range
    obtain ⟨u,hu⟩ := mem_iUnion.mp haa.1
    obtain ⟨v,hv⟩ := mem_iUnion.mp hbb.1
    have huT := centers haa.2 u.property hu
    have hvT := centers hbb.2 v.property hv
    refine ⟨u,u.property,v,v.property,⟨a,⟨haa.2,ha⟩,hu,hu⟩,⟨b,⟨hbb.2,hb⟩,hv,hv⟩,?_⟩
    apply chain_of_preconnected (u := ⟨u,huT⟩) (v := ⟨v,hvT⟩) inter_subset_left hfin hc.isClosed
      (isPreconnected_range γ.continuous) _ ⟨a,γ.source_mem_range,haa.2,hu⟩ ⟨b,γ.target_mem_range,hbb.2,hv⟩
    intro z hz
    obtain ⟨w,hw⟩ := mem_iUnion.mp (hγ hz).1
    exact mem_iUnion.mpr ⟨⟨w,centers (hγ hz).2 w.property hw⟩,(hγ hz).2,hw⟩
  · rintro ⟨u,hu,v,_,⟨a,ha,ha',_⟩,⟨b,hb,hb',_⟩,h⟩
    obtain ⟨γ,hγ⟩ := joined_of_chain (convex_crossingRectangle lo hi) hu h ⟨ha.1,ha'⟩ ⟨hb.1,hb'⟩
    exact ⟨a,b,ha.2,hb.2,γ,by rintro _ ⟨t,rfl⟩; exact hγ t⟩

private def edgeRoute (K : Set Plane) (ω : Sample) : ℕ → Plane → Plane → Prop
  | 0,a,b => a=b
  | n+1,a,b => ∃ j : SiteIndex, present j ω ∧ edgeRoute K ω n a (siteAt j ω) ∧ grainTouch K (siteAt j ω) b

private theorem reach_iff_routes (K : Set Plane) (ω : Sample) {u v : Plane} (_hu : u ∈ sites ω) (hv : v ∈ sites ω) :
    clippedReach (sites ω) K u v ↔ ∃ n, edgeRoute K ω n u v := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0,rfl⟩
    | tail hxy hyz ih =>
      obtain ⟨hw,_,he⟩ := hyz
      obtain ⟨j,hj,hj'⟩ := (mem_site_iff ω _).mp hw
      obtain ⟨n,hn⟩ := ih hw
      exact ⟨n+1,j,hj,hj' ▸ hn,hj' ▸ he⟩
  · rintro ⟨n,hn⟩
    induction n generalizing v with
    | zero => change u=v at hn; subst v; exact .refl
    | succ n ih =>
      obtain ⟨j,hj,hr,ht⟩ := hn
      have hw := (mem_site_iff ω _).mpr ⟨j,hj,rfl⟩
      exact (ih hw hr).tail ⟨hw,hv,ht⟩

private theorem measurable_touch {K : Set Plane} (hc : IsCompact K)
    {a b : Sample → Plane} (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {ω | grainTouch K (a ω) (b ω)} :=
  (ha.prodMk hb) (closed_grainTouch hc).measurableSet

private theorem measurable_edgeRoute {K : Set Plane} (hc : IsCompact K) (n : ℕ)
    (a b : Sample → Plane) (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {ω | edgeRoute K ω n (a ω) (b ω)} := by
  induction n generalizing b with
  | zero => exact measurableSet_eq_fun ha hb
  | succ n ih =>
    simp only [edgeRoute,Set.ofPred_exists]
    exact .iUnion fun j => (measurable_present j).inter ((ih _ (measurable_siteAt j)).inter
      (measurable_touch hc (measurable_siteAt j) hb))

/-- Exact Borel measurability, including multiple grains touching a face or
one another at a single point. The rectangle may have zero width. -/
theorem measurable_rectCross_closedOccupied (lo hi : Plane) (i : Fin 2) :
    MeasurableSet {ω | rectCross (closedOccupied (sites ω)) lo hi i} := by
  let K := crossingRectangle lo hi
  have hc := isCompact_crossingRectangle lo hi
  have hform (ω : Sample) : rectCross (closedOccupied (sites ω)) lo hi i ↔
      ∃ u ∈ sites ω, ∃ v ∈ sites ω, grainTouch (face K i (lo i)) u u ∧ grainTouch (face K i (hi i)) v v ∧
        ∃ n, edgeRoute K ω n u v := by
    apply (closed_cross_iff ω lo hi i).trans
    exact exists_congr fun u => and_congr_right fun hu => exists_congr fun v => and_congr_right fun hv =>
      and_congr_right fun _ => and_congr_right fun _ => reach_iff_routes K ω hu hv
  simp only [hform]
  apply measurable_exists_site; intro a
  apply measurable_exists_site; intro b
  refine (measurable_touch (compact_face hc _ _) (measurable_siteAt a) (measurable_siteAt a)).inter ?_
  refine (measurable_touch (compact_face hc _ _) (measurable_siteAt b) (measurable_siteAt b)).inter ?_
  change MeasurableSet {ω : Sample | ∃ n, edgeRoute K ω n (siteAt a ω) (siteAt b ω)}
  rw [Set.ofPred_exists]
  exact .iUnion fun n => measurable_edgeRoute hc n _ _ (measurable_siteAt a) (measurable_siteAt b)

end OMA.S_mo_128912.Geometry
end

/- Module FourStripProbability -/
section
/-! The four long rectangular crossings in a scale-r square annulus have
probability at least the product of their individual probabilities. -/

namespace OMA.S_mo_128912.Geometry

open Set Metric MeasureTheory Filter Bornology
open scoped ENNReal NNReal

theorem closedOccupied_mono {S T : Set Plane} (hs : S ⊆ T) : closedOccupied S ⊆ closedOccupied T := by
  intro z hz
  obtain ⟨w,hw⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨⟨w,hs w.property⟩,hw⟩

theorem closed_rect_observed {lo hi : Plane} {U : Set Plane} (i : Fin 2)
    (hU : cthickening (1/2) (crossingRectangle lo hi) ⊆ U) (S : Set Plane) :
    rectCross (closedOccupied S) lo hi i ↔ rectCross (closedOccupied (S ∩ U)) lo hi i := by
  constructor
  · rintro ⟨a,b,ha,hb,γ,hγ⟩
    refine ⟨a,b,ha,hb,γ,?_⟩
    intro z hz
    obtain ⟨w,hw⟩ := mem_iUnion.mp (hγ hz).1
    have hd : dist (w:Plane) z ≤ 1/2 := by simpa only [dist_comm (w:Plane) z] using (show dist z (w:Plane) ≤ 1/2 from hw)
    exact ⟨mem_iUnion.mpr ⟨⟨w,w.property,hU (mem_cthickening_of_dist_le _ _ _ _ (hγ hz).2 hd)⟩,hw⟩,(hγ hz).2⟩
  · exact rectCross_mono (closedOccupied_mono inter_subset_left)

theorem harris_finite_intersection {Idx : Type*} (lam : ℝ≥0) (U : Set Plane) (hU : IsBounded U)
    (E : Idx → Set Plane → Prop) (hm : ∀ i, MeasurableSet {ω | E i (sites ω)})
    (inc : ∀ i s t, s ⊆ t → E i s → E i t) (obs : ∀ i s, E i s ↔ E i (s ∩ U)) (F : Finset Idx) :
    ∏ i ∈ F, processLaw lam {ω | E i (sites ω)} ≤ processLaw lam {ω | ∀ i ∈ F, E i (sites ω)} := by
  classical
  have aux (J : Finset Idx) : MeasurableSet {ω | ∀ i ∈ J, E i (sites ω)} ∧
      ∏ i ∈ J, processLaw lam {ω | E i (sites ω)} ≤ processLaw lam {ω | ∀ i ∈ J, E i (sites ω)} := by
    induction J using Finset.induction_on with
    | empty => simp
    | insert i J hi ih =>
      have he : {ω | ∀ j ∈ insert i J, E j (sites ω)} =
          {ω | E i (sites ω) ∧ ∀ j ∈ J, E j (sites ω)} := by ext ω; simp
      rw [he,Finset.prod_insert hi]
      refine ⟨(hm i).inter ih.1,?_⟩
      apply (mul_le_mul_right ih.2 (processLaw lam {ω | E i (sites ω)})).trans
      exact Colors.poisson_harris lam U hU (E i) (fun s => ∀ j ∈ J, E j s) (hm i) ih.1
        (inc i) (fun s t hst h j hj => inc j s t hst (h j hj)) (obs i)
        (fun s => forall_congr' fun j => forall_congr' fun _ => obs j s)
  exact (aux F).2

/-- Four actual closed occupied crossings yield the square-circuit bound.
The threshold intensity and any spatial symmetries play no role here. -/
theorem product_closed_crossings_le_square_circuit (lam : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    (∏ j : Fin 2 × Bool, processLaw lam {ω |
      rectCross (closedOccupied (sites ω)) (stripLo r j.1 j.2) (stripHi r j.1 j.2) j.1}) ≤
      processLaw lam {ω | squareCircuit (closedOccupied (sites ω)) r} := by
  let D (j : Fin 2 × Bool) := cthickening (1/2) (crossingRectangle (stripLo r j.1 j.2) (stripHi r j.1 j.2))
  have hb : IsBounded (⋃ j, D j) := isBounded_iUnion.mpr fun j =>
    (isCompact_crossingRectangle _ _).isBounded.cthickening
  let E (j : Fin 2 × Bool) (S : Set Plane) := rectCross (closedOccupied S) (stripLo r j.1 j.2) (stripHi r j.1 j.2) j.1
  apply (harris_finite_intersection lam _ hb E (fun _ => measurable_rectCross_closedOccupied _ _ _)
    (fun _ _ _ hs => rectCross_mono (closedOccupied_mono hs))
    (fun j s => closed_rect_observed _ (subset_iUnion D j) s) Finset.univ).trans
  apply measure_mono
  exact fun ω h => four_strip_crossings_square_circuit hr (fun i c => h (i,c) (Finset.mem_univ _))

theorem common_rectangle_bound_le_square_circuit (lam : ℝ≥0) {r : ℝ} (hr : 0 < r) (c : ℝ≥0∞)
    (hc : ∀ (i : Fin 2) (b : Bool), c ≤ processLaw lam {ω |
      rectCross (closedOccupied (sites ω)) (stripLo r i b) (stripHi r i b) i}) :
    c^4 ≤ processLaw lam {ω | squareCircuit (closedOccupied (sites ω)) r} := by
  apply le_trans _ (product_closed_crossings_le_square_circuit lam hr)
  calc
    c^4 = ∏ _j : Fin 2 × Bool, c := by simp
    _ ≤ _ := Finset.prod_le_prod' (fun j _ => hc j.1 j.2)

/-- The real-valued form used in the critical square-circuit reduction. -/
theorem common_rectangle_real_bound (lam : ℝ≥0) {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    (h : ∀ (i : Fin 2) (b : Bool), c ≤ (processLaw lam).real {ω |
      rectCross (closedOccupied (sites ω)) (stripLo r i b) (stripHi r i b) i}) :
    c^4 ≤ (processLaw lam).real {ω | squareCircuit (closedOccupied (sites ω)) r} := by
  have hh := common_rectangle_bound_le_square_circuit lam hr (ENNReal.ofReal c) (fun i b => ?_)
  · have he := ENNReal.toReal_mono (measure_ne_top _ _) hh
    simpa only [ENNReal.toReal_pow,ENNReal.toReal_ofReal hc,measureReal_def] using he
  · exact (ENNReal.ofReal_le_ofReal (h i b)).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))

end OMA.S_mo_128912.Geometry
end

/- Module Sprinkling product coupling -/
section
namespace OMA.S_mo_128912.Sprinkling
open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal
theorem zip_preserving {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun p : (ι → α) × (ι → β) => fun i => (p.1 i,p.2 i))
      ((Measure.infinitePi (fun _ : ι => μ)).prod (Measure.infinitePi (fun _ : ι => ν)))
      (Measure.infinitePi (fun _ : ι => μ.prod ν)) := by
  classical
  have hzip : Measurable (fun p : (ι → α) × (ι → β) => fun i => (p.1 i,p.2 i)) := by fun_prop
  refine ⟨hzip, Measure.eq_infinitePi _ (fun S T hT => ?_)⟩
  have hA : MeasurePreserving (S.restrict (π := fun _ : ι => α)) (Measure.infinitePi fun _ => μ)
      (Measure.pi (fun _ : S => μ)) := ⟨measurable_restrict _, Measure.infinitePi_map_restrict _⟩
  have hB : MeasurePreserving (S.restrict (π := fun _ : ι => β)) (Measure.infinitePi fun _ => ν)
      (Measure.pi (fun _ : S => ν)) := ⟨measurable_restrict _, Measure.infinitePi_map_restrict _⟩
  have hP := (measurePreserving_arrowProdEquivProdArrow α β S (fun _ => μ) (fun _ => ν)).symm.comp
    (hA.prod hB)
  let H := fun p : (ι → α) × (ι → β) => fun i : S => (p.1 i,p.2 i)
  have hp : MeasurePreserving H _ (Measure.pi (fun _ : S => μ.prod ν)) := hP
  let B := (Set.univ : Set S).pi (fun i : S => T i)
  have mB : MeasurableSet B := MeasurableSet.univ_pi (fun i => hT i)
  rw [Measure.map_apply hzip (.pi S.countable_toSet (fun i _ => hT i))]
  have he : (fun p : (ι → α) × (ι → β) => fun i => (p.1 i,p.2 i)) ⁻¹' ((S : Set ι).pi T)
      = H ⁻¹' B := by
    ext p
    change (∀ i ∈ S, (p.1 i,p.2 i) ∈ T i) ↔ ∀ i : S, i ∈ Set.univ → (p.1 i,p.2 i) ∈ T i
    simp
  rw [he, hp.measure_preimage mB.nullMeasurableSet]
  change Measure.pi _ ((Set.univ : Set S).pi _) = _
  rw [Measure.pi_pi, Finset.univ_eq_attach]
  exact Finset.prod_attach S (fun i => (μ.prod ν) (T i))


end OMA.S_mo_128912.Sprinkling
end

/- Module AdaptiveSwap finite exchange -/
section
/-! Finite-coordinate hybrid couplings for revealing independent Poisson cells. -/
namespace OMA.S_mo_128912.Sprinkling

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

private instance (l : ℝ≥0) : IsProbabilityMeasure (cellLaw l) := by unfold cellLaw; infer_instance

def mix (S : Finset Cell) (x y : Sample) : Sample := fun i => if i ∈ S then y i else x i

def swapCells (S : Finset Cell) (p : Sample × Sample) : Sample × Sample :=
  (mix S p.1 p.2,mix S p.2 p.1)

theorem measurable_mix (S : Finset Cell) : Measurable (fun p : Sample × Sample => mix S p.1 p.2) := by
  apply measurable_pi_lambda
  intro i
  by_cases h : i ∈ S
  · simp only [mix,if_pos h]
    fun_prop
  · simp only [mix,if_neg h]
    fun_prop

/-- Swapping an arbitrary prespecified finite set of cells between independent
copies of the original process preserves their joint law. -/
theorem swapCells_preserving (l : ℝ≥0) (S : Finset Cell) :
    MeasurePreserving (swapCells S) ((processLaw l).prod (processLaw l))
      ((processLaw l).prod (processLaw l)) := by
  let Z := fun p : Sample × Sample => fun i => (p.1 i,p.2 i)
  let unzip := fun w : Cell → CellSample × CellSample => (fun i => (w i).1,fun i => (w i).2)
  let law := Measure.infinitePi (fun _ : Cell => (cellLaw l).prod (cellLaw l))
  let P := (processLaw l).prod (processLaw l)
  have hz : MeasurePreserving Z P law := zip_preserving (cellLaw l) (cellLaw l)
  have mu : Measurable unzip := by dsimp [unzip]; fun_prop
  have hu : MeasurePreserving unzip law P := by
    refine ⟨mu,?_⟩
    rw [← hz.map_eq,Measure.map_map mu hz.measurable]
    exact Measure.map_id
  let flip := fun (i : Cell) (p : CellSample × CellSample) => if i ∈ S then p.swap else p
  have hi (i : Cell) : MeasurePreserving (flip i) ((cellLaw l).prod (cellLaw l))
      ((cellLaw l).prod (cellLaw l)) := by
    by_cases h : i ∈ S
    · simpa [flip,h] using (Measure.measurePreserving_swap (μ := cellLaw l) (ν := cellLaw l))
    · simp only [flip,if_neg h]
      exact MeasurePreserving.id _
  have hflip : MeasurePreserving (fun w : Cell → CellSample × CellSample => fun i => flip i (w i)) law law := by
    refine ⟨measurable_pi_lambda _ (fun i => (hi i).measurable.comp (measurable_pi_apply i)),?_⟩
    dsimp only [law]
    rw [Measure.infinitePi_map_pi _ (fun i => (hi i).measurable)]
    exact congrArg Measure.infinitePi (funext fun i => (hi i).map_eq)
  convert! hu.comp (hflip.comp hz) using 1
  funext p
  apply Prod.ext <;> funext i <;> by_cases h : i ∈ S <;> simp [swapCells,mix,unzip,Z,flip,h]
end OMA.S_mo_128912.Sprinkling
end

/- Module SpatialArm cell geometry -/
section
namespace OMA.S_mo_128912.Sprinkling
open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal
noncomputable def cellCenter (z : Cell) : Plane := !₂[(z.1:ℝ)+1/2,(z.2:ℝ)+1/2]

theorem dist_center_lt_one {z : Cell} {x : Plane} (hx : x ∈ Mecke.cellSquare z) :
    dist x (cellCenter z) < 1 := by
  obtain ⟨ha,hb,hc,hd⟩ := hx
  have h0 : |x 0 - ((z.1:ℝ)+1/2)| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h1 : |x 1 - ((z.2:ℝ)+1/2)| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have he : dist x (cellCenter z)^2 =
      |x 0 - ((z.1:ℝ)+1/2)|^2 + |x 1 - ((z.2:ℝ)+1/2)|^2 := by
    simp [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Real.dist_eq,cellCenter]
  have h0' := pow_le_pow_left₀ (abs_nonneg _) h0 2
  have h1' := pow_le_pow_left₀ (abs_nonneg _) h1 2
  nlinarith [dist_nonneg (x := x) (y := cellCenter z)]


end OMA.S_mo_128912.Sprinkling
end

/- Module PivotalSeed -/
section
/-! Central-block resampling, bulk crossing pivotals and the two separated
Poisson arms which a pivotal cell leaves after a local deletion. -/
namespace OMA.S_mo_128912.Sprinkling
open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal

def blockLoss (F : Finset Cell) (E : Set Sample) : Set (Sample×Sample) :=
  {p | p.1∈E ∧ mix F p.1 p.2∉E}

theorem measurableSet_blockLoss {E : Set Sample} (hE : MeasurableSet E) (F : Finset Cell) :
    MeasurableSet (blockLoss F E) :=
  (hE.preimage measurable_fst).inter (hE.compl.preimage (measurable_mix F))

private theorem mix_one_swap (F : Finset Cell) {z : Cell} (hz : z∉F) (p : Sample×Sample) :
    mix {z} (swapCells F p).1 (swapCells F p).2 = mix (insert z F) p.1 p.2 := by
  funext i
  by_cases h : i=z
  · subst i; simp [swapCells,mix,hz]
  · by_cases hi : i∈F <;> simp [swapCells,mix,h,hi]

/-- The exterior of the resampled block is shared between copies. No
assumption of finite dependence or monotonicity of the event is needed. -/
theorem blockLoss_le_singletons (l : ℝ≥0) (E : Set Sample) (hE : MeasurableSet E) (F : Finset Cell) :
    ((processLaw l).prod (processLaw l)) (blockLoss F E) ≤
      ∑ z∈F, ((processLaw l).prod (processLaw l)) (blockLoss {z} E) := by
  classical
  let P := (processLaw l).prod (processLaw l)
  induction F using Finset.induction_on with
  | empty =>
    have he : blockLoss ∅ E=∅ := by
      ext p
      have h : mix ∅ p.1 p.2 = p.1 := by funext i; simp [mix]
      simp [blockLoss,h]
    simp [he]
  | @insert z F hz ih =>
    have hsub : blockLoss (insert z F) E ⊆ (swapCells F ⁻¹' blockLoss {z} E) ∪ blockLoss F E := by
      intro p hp
      by_cases h : mix F p.1 p.2∈E
      · exact Or.inl ⟨h,by rw [mix_one_swap F hz p]; exact hp.2⟩
      · exact Or.inr ⟨hp.1,h⟩
    have he := (swapCells_preserving l F).measure_preimage (measurableSet_blockLoss hE {z}).nullMeasurableSet
    rw [Finset.sum_insert hz]
    exact (measure_mono (μ := P) hsub).trans ((measure_union_le _ _).trans
      (by change P (swapCells F ⁻¹' blockLoss {z} E) + P (blockLoss F E) ≤ _; rw [he]; gcongr))

/-- A crossing by genuine Gilbert points in a specified region and between
two specified landing sets. Keeping the region explicit lets a hypothetical
short connection be spliced back into the macroscopic crossing. -/
def rawCross (S U A B : Set Plane) : Prop :=
  ∃ x y : ↥(S∩U), x.val∈A ∧ y.val∈B ∧ (Geometry.unrootedGilbert (S∩U)).Reachable x y

private theorem first_entrance {S Q : Set Plane} {o : Plane} {r : ℝ}
    (hQ : ∀ v∈S, v∉Q → dist v o ≤ r) {x y : S}
    (p : (Geometry.unrootedGilbert S).Walk x y) (hx : x.val∈Q) :
    (∃ a : ↥(S∩Q), dist a.val o ≤ r+1 ∧
      (Geometry.unrootedGilbert (S∩Q)).Reachable ⟨x.val,x.property,hx⟩ a) ∨
    (∃ hy : y.val∈Q, (Geometry.unrootedGilbert (S∩Q)).Reachable
      ⟨x.val,x.property,hx⟩ ⟨y.val,y.property,hy⟩) := by
  induction p with
  | nil => exact Or.inr ⟨hx,.rfl⟩
  | @cons a b c hab p ih =>
    by_cases hb : b.val∈Q
    · have he : (Geometry.unrootedGilbert (S∩Q)).Adj ⟨a.val,a.property,hx⟩ ⟨b.val,b.property,hb⟩ :=
        ⟨fun eq => hab.1 (Subtype.ext (congrArg (fun v : ↥(S∩Q) => v.val) eq)),hab.2⟩
      rcases ih hb with ⟨v,hv,hbv⟩|⟨hc,hbc⟩
      · exact Or.inl ⟨v,hv,he.reachable.trans hbv⟩
      · exact Or.inr ⟨hc,he.reachable.trans hbc⟩
    · have hd : dist a.val b.val<1 := hab.2
      exact Or.inl ⟨⟨a.val,a.property,hx⟩,by linarith [dist_triangle a.val b.val o,hQ _ b.property hb],.rfl⟩

/-- Removing or replacing points in the radius-two ball cancels a crossing only
when the original configuration can produce two macroscopically long,
locally disconnected arms by retaining finitely many sites in the fixed
radius-50 ball. The assertion is deterministic for arbitrary point sets. -/
theorem lost_crossing_forces_candidate {S T U A B : Set Plane} {o : Plane} {R : ℝ}
    (hR : 1≤R) (hU : closedBall o R ⊆ U)
    (hA : ∀ x∈A, 4*R<dist x o) (hB : ∀ y∈B, 4*R<dist y o)
    (hnear : ∀ v∈S, 2<dist v o → v∈T)
    (hyes : rawCross S U A B) (hno : ¬rawCross T U A B) :
    ∃ K : Finset Plane, (K : Set Plane) ⊆ S ∧
      Geometry.twoArmCandidate ((S \ closedBall o 50) ∪ (K : Set Plane)) o 13 R (4*R) := by
  let Q := (closedBall o 2)ᶜ
  let F := (S∩U)∩Q
  have hF : F ⊆ T∩U := by
    intro v hv
    exact ⟨hnear v hv.1.1 (lt_of_not_ge hv.2),hv.1.2⟩
  have hQ : ∀ v∈S∩U, v∉Q → dist v o ≤ 2 := by
    intro v hv hh
    exact not_lt.mp (fun h => hh (not_le.mpr h))
  obtain ⟨x,y,hx,hy,⟨walk⟩⟩ := hyes
  have hxQ : x.val∈Q := by change ¬dist x.val o≤2; linarith [hA _ hx]
  have hyQ : y.val∈Q := by change ¬dist y.val o≤2; linarith [hB _ hy]
  let x' : F := ⟨x.val,x.property,hxQ⟩
  let y' : F := ⟨y.val,y.property,hyQ⟩
  have hxy : ¬ (Geometry.unrootedGilbert F).Reachable x' y' := fun h =>
    hno ⟨_,_,hx,hy,h.map (Geometry.gilbertInclusion hF)⟩
  have hstart := first_entrance hQ walk hxQ
  have hend := first_entrance hQ walk.reverse hyQ
  obtain ⟨a,ha,hxa⟩ := hstart.resolve_right (fun ⟨_,h⟩ => hxy h)
  obtain ⟨b,hb,hyb⟩ := hend.resolve_right (fun ⟨_,h⟩ => hxy h.symm)
  obtain ⟨p⟩ := hxa.symm
  obtain ⟨q⟩ := hyb.symm
  apply Geometry.two_walks_force_candidate (S:=S) (F:=F) (W:=closedBall o 50) (o:=o) (L:=13) (R:=R)
    (fun _ h => h.1.1) (closedBall_subset_closedBall (by norm_num)) _ p q
    (by linarith) (by linarith) (hA _ hx) (hB _ hy)
  · intro h
    exact hxy (hxa.trans (h.trans hyb.symm))
  · intro v hv hlarge hsmall
    refine ⟨⟨hv,hU hsmall⟩,?_⟩
    change ¬dist v o≤2
    change ¬dist v o≤50 at hlarge
    linarith

end OMA.S_mo_128912.Sprinkling
end

/- Module BulkPivot -/
section
/-! A bulk cell pivotal for a finite Gilbert crossing can be translated
to the origin and passed through the fixed-window deletion and Palm laws. -/
namespace OMA.S_mo_128912.Sprinkling
open MeasureTheory ProbabilityTheory Set Metric OMA.S_mo_128912.Geometry
open scoped ENNReal NNReal

theorem rawCross_iff (S U A B : Set Plane) : rawCross S U A B ↔
    ∃ x∈S, ∃ y∈S, x∈A ∧ y∈B ∧ RawReach (S∩U) x y := by
  constructor
  · rintro ⟨x,y,hx,hy,hc⟩
    exact ⟨x.val,x.property.1,y.val,y.property.1,hx,hy,x.property,y.property,hc⟩
  · rintro ⟨x,_,y,_,hx,hy,hx',hy',hc⟩
    exact ⟨⟨x,hx'⟩,⟨y,hy'⟩,hx,hy,hc⟩

theorem measurableSet_rawCross {U A B : Set Plane} (hU : MeasurableSet U)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    MeasurableSet {ω : Sample | rawCross (sites ω) U A B} := by
  simp only [rawCross_iff]
  apply measurable_exists_site; intro i
  apply measurable_exists_site; intro j
  exact ((measurable_siteAt i) hA).inter (((measurable_siteAt j) hB).inter
    (measurable_rawReach hU _ _ (measurable_siteAt i) (measurable_siteAt j)))

private theorem rawCross_transport {S T U V A B C D : Set Plane} (v : Plane)
    (hT : ∀ a∈S∩U, a+v∈T∩V) (hA : ∀ a∈A, a+v∈C) (hB : ∀ b∈B, b+v∈D) :
    rawCross S U A B → rawCross T V C D := by
  let f : unrootedGilbert (S∩U) →g unrootedGilbert (T∩V) :=
    { toFun := fun a => ⟨a.val+v,hT _ a.property⟩
      map_rel' := by
        rintro a b ⟨hne,hd⟩
        refine ⟨fun e => hne (Subtype.ext ?_),?_⟩
        · exact add_right_cancel (congrArg (fun w : ↥(T∩V) => w.val) e)
        · simpa using hd }
  rintro ⟨a,b,ha,hb,hc⟩
  exact ⟨f a,f b,hA _ ha,hB _ hb,hc.map f⟩

private theorem near_mix (z : Cell) (σ τ : Sample) :
    ∀ v∈sites σ, 2<dist v (cellCenter z) → v∈sites (mix {z} σ τ) := by
  rintro v ⟨a,j,hj,hv⟩ hd
  have ha : a≠z := by
    rintro rfl
    have hcell : v∈Mecke.cellSquare a := hv ▸ PoissonPaths.position_inCell a _
    linarith [dist_center_lt_one hcell]
  exact ⟨a,j,by simpa [mix,ha] using hj,by simpa [mix,ha] using hv⟩

set_option maxRecDepth 16000 in
private theorem centered_pivot_observable (l : ℝ≥0) {R : ℝ} (hR : 50≤R) (U A B : Set Plane)
    (hu : closedBall 0 R⊆U) (ha : ∀ x∈A,4*R<dist x 0) (hb : ∀ x∈B,4*R<dist x 0)
    {p q : ℝ} (hpq : p.HolderConjugate q) :
    (processLaw l {σ | rawCross (sites σ) U A B ∧ ¬rawCross (sites σ) (U \ closedBall 0 2) A B})^p ≤
      processLaw l {σ | observableCandidate (sites σ) R} * deletionConstant l (Mecke.cellBox 50) p q := by
  apply outer_spatial_deletion l (Mecke.cellBox 50) _ _ hpq
  intro σ hσ
  let S := sites σ
  have hno : ¬rawCross (S\closedBall 0 2) U A B := by
    intro h
    apply hσ.2
    exact rawCross_transport (S:=S\closedBall 0 2) (U:=U) (T:=S) (V:=U\closedBall 0 2) 0
      (fun a ⟨⟨hs,hd⟩,hU⟩ => by simpa using (show a∈S∩(U\closedBall 0 2) from ⟨hs,hU,hd⟩))
      (fun _ h => by simpa) (fun _ h => by simpa) h
  obtain ⟨K,hK,hcan⟩ := lost_crossing_forces_candidate (by linarith) hu ha hb
    (fun a (h : a∈S) hfar => (show a∈S\closedBall 0 2 from ⟨h,not_le.mpr hfar⟩)) hσ.1 hno
  refine ⟨closedBall 0 50,K,hK,?_,?_⟩
  · intro z j _ hj
    apply Mecke.cellBox_of_near 50 z ((σ z).2 j)
    change dist 0 (position z ((σ z).2 j)) ≤ 50
    rw [dist_comm]
    exact hj
  · intro ω he
    apply twoArmCandidate_observable (finite_sites_inter_closedBall_zero ω 40) hR
    rw [he]
    exact hcan

theorem singleton_loss_observable (l : ℝ≥0) {R : ℝ} (hR : 50≤R) (z : Cell) (U A B : Set Plane)
    (hU : MeasurableSet U) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hu : closedBall (cellCenter z) R⊆U)
    (ha : ∀ x∈A,4*R<dist x (cellCenter z)) (hb : ∀ x∈B,4*R<dist x (cellCenter z))
    {p q : ℝ} (hpq : p.HolderConjugate q) :
    (((processLaw l).prod (processLaw l)) (blockLoss {z} {σ | rawCross (sites σ) U A B}))^p ≤
      processLaw l {σ | observableCandidate (sites σ) R} * deletionConstant l (Mecke.cellBox 50) p q := by
  let o := cellCenter z
  let re (K : Set Plane) := (fun a : Plane => a+o) ⁻¹' K
  let E (S : Set Plane) := rawCross S (re U) (re A) (re B) ∧ ¬rawCross S ((re U)\closedBall 0 2) (re A) (re B)
  have hm (K : Set Plane) (hK : MeasurableSet K) : MeasurableSet (re K) := hK.preimage (by fun_prop)
  have hE : MeasurableSet {ω : Sample | E (sites ω)} :=
    (measurableSet_rawCross (hm U hU) (hm A hA) (hm B hB)).inter
      (measurableSet_rawCross ((hm U hU).diff isClosed_closedBall.measurableSet) (hm A hA) (hm B hB)).compl
  have dist_o (a : Plane) : dist (a+o) o = dist a 0 := by simp
  have hcross (a : Plane) (S : Set Plane) (hs : a∈S) : a+(-o) ∈ (fun v : Plane => v+(-o)) '' S :=
    ⟨a,hs,rfl⟩
  have hsub : blockLoss {z} {σ | rawCross (sites σ) U A B} ⊆
      {σ | E ((fun a : Plane => a+(-o)) '' sites σ)} ×ˢ (univ : Set Sample) := by
    rintro ⟨σ,τ⟩ ⟨hyes,hno⟩
    refine ⟨⟨?_,?_⟩,mem_univ _⟩
    · exact rawCross_transport (-o) (fun a ⟨hs,hu⟩ => ⟨hcross a _ hs,by change a+ -o+o∈U; simpa⟩)
        (fun a h => by change a+ -o+o∈A; simpa) (fun a h => by change a+ -o+o∈B; simpa) hyes
    · intro h
      apply hno
      apply rawCross_transport o _ (fun a (ha : a∈re A) => ha) (fun a (hb : a∈re B) => hb) h
      rintro a ⟨⟨w,hw,rfl⟩,hu',hd⟩
      refine ⟨near_mix z σ τ _ (by simpa using hw) ?_,hu'⟩
      rw [dist_o]
      exact lt_of_not_ge hd
  have hbound := (measure_mono (μ := (processLaw l).prod (processLaw l)) hsub).trans_eq
    (by rw [Measure.prod_prod,measure_univ,mul_one,ConfigLaw.measure_translated_sites l (-o) hE])
  apply (ENNReal.rpow_le_rpow hbound hpq.nonneg).trans
  exact centered_pivot_observable l hR (re U) (re A) (re B)
    (fun x hx => (show x+o∈U from hu (by change dist (x+o) o ≤ R; rwa [dist_o])))
    (fun x hx => by rw [←dist_o]; exact ha _ hx)
    (fun x hx => by rw [←dist_o]; exact hb _ hx) hpq

end OMA.S_mo_128912.Sprinkling
end

/- Module CrossSlabs -/
section
/-! Two perpendicular crossing experiments share the Poisson exterior of
a central block. Finite ranges of the random disks leave the two tests
independent whenever their common determining cells have been resampled. -/
namespace OMA.S_mo_128912.Sprinkling
open MeasureTheory ProbabilityTheory Set Metric OMA.S_mo_128912.Geometry
open scoped ENNReal NNReal

theorem independent_after_block (l : ℝ≥0) (F T V : Finset Cell) (A B : Set Sample)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ht : DependsOn (fun x : Sample => x∈A) (T:Set Cell))
    (hv : DependsOn (fun x : Sample => x∈B) (V:Set Cell))
    (hcover : T∩V ⊆ F) :
    ((processLaw l).prod (processLaw l)) {p | p.1∈A ∧ mix F p.1 p.2∈B} =
      processLaw l A * processLaw l B := by
  let W := V\F
  have he : {p : Sample×Sample | p.1∈A ∧ mix F p.1 p.2∈B} = swapCells W ⁻¹' (A×ˢB) := by
    ext p
    have ha : (mix W p.1 p.2 ∈ A) = (p.1∈A) := by
      apply ht
      intro i hi
      have hn : i∉W := fun h => (Finset.mem_sdiff.mp h).2 (hcover (Finset.mem_inter.mpr ⟨hi,(Finset.mem_sdiff.mp h).1⟩))
      simp [mix,hn]
    have hb : (mix W p.2 p.1∈B) = (mix F p.1 p.2∈B) := by
      apply hv
      intro i hi
      by_cases hf : i∈F <;> simp [mix,W,hf,show i∈V from hi]
    change _ ↔ mix W p.1 p.2∈A ∧ mix W p.2 p.1∈B
    rw [ha,hb]
    rfl
  rw [he,(swapCells_preserving l W).measure_preimage (hA.prod hB).nullMeasurableSet,Measure.prod_prod]

def slabLo (w h : ℝ) : Plane := !₂[-w,-h]
def slabHi (w h : ℝ) : Plane := !₂[w,h]
def slab (w h : ℝ) := crossingRectangle (slabLo w h) (slabHi w h)
def leftGate (t : ℝ) : Set Plane := {v | v 0≤-3*t}
def rightGate (t : ℝ) : Set Plane := {v | 3*t≤v 0}

theorem mem_slab {v : Plane} {w h : ℝ} : v∈slab w h ↔ |v 0|≤w ∧ |v 1|≤h := by
  change (∀ i : Fin 2, slabLo w h i ≤ v i ∧ v i ≤ slabHi w h i) ↔ _
  simp [Fin.forall_fin_two,slabLo,slabHi,abs_le]

theorem measurableSet_slab (w h : ℝ) : MeasurableSet (slab w h) := by
  have he : slab w h={v : Plane | |v 0|≤w ∧ |v 1|≤h} := Set.ext fun _ => mem_slab
  rw [he]
  exact (measurableSet_le ((PiLp.continuous_apply 2 _ 0).abs.measurable) measurable_const).inter
    (measurableSet_le ((PiLp.continuous_apply 2 _ 1).abs.measurable) measurable_const)

theorem coordinate_dist (v u : Plane) (i : Fin 2) : |v i-u i|≤dist v u := by
  simpa only [Real.dist_eq] using PiLp.dist_apply_le v u i

private theorem nearby_in_slab {v u : Plane} {w h : ℝ} (hu : u∈slab w h) (hd : dist v u≤1/2) :
    v∈slab (w+1/2) (h+1/2) := by
  apply mem_slab.mpr
  obtain ⟨h0,h1⟩ := mem_slab.mp hu
  have bound (i : Fin 2) (s : ℝ) (hs : |u i| ≤ s) : |v i| ≤ s+1/2 := by
    calc
      |v i|=|(v i-u i)+u i| := by congr 1; ring
      _ ≤ |v i-u i|+|u i| := abs_add_le _ _
      _ ≤ s+1/2 := by linarith [coordinate_dist v u i]
  exact ⟨bound _ _ h0,bound _ _ h1⟩

private theorem slab_mono {w h w' h' : ℝ} (hw : w≤w') (hh : h≤h') : slab w h⊆slab w' h' :=
  fun _ hv => mem_slab.mpr ⟨(mem_slab.mp hv).1.trans hw,(mem_slab.mp hv).2.trans hh⟩

theorem horizontal_slab_gives_cross {S : Set Plane} {t : ℝ} (ht : 1≤t)
    (h : rectCross (openOccupied S) (slabLo (7*t/2) t) (slabHi (7*t/2) t) 0) :
    rawCross S (slab (4*t) (4*t)) (leftGate t) (rightGate t) := by
  obtain ⟨a,b,ha,hb,γ,hγ⟩ := h
  let T := S∩slab (4*t) (4*t)
  have hc (v : Plane) (hv : v ∈ range γ) (z : S) (hz : dist v z.val<1/2) : z.val∈T :=
    ⟨z.property,slab_mono (by linarith) (by linarith) (nearby_in_slab (hγ hv).2
      (by simpa only [dist_comm z.val v] using hz.le))⟩
  have hcover : range γ ⊆ openOccupied T := by
    intro v hv
    obtain ⟨z,hz⟩ := mem_iUnion.mp (hγ hv).1
    exact mem_iUnion.mpr ⟨⟨z.val,hc v hv z hz⟩,hz⟩
  have ha' := γ.source_mem_range
  have hb' := γ.target_mem_range
  obtain ⟨x,hx⟩ := mem_iUnion.mp (hcover ha')
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hcover hb')
  refine ⟨x,y,?_,?_,reachable_of_open_occupied_arm (isPreconnected_range γ.continuous) hcover
    ⟨a,ha',hx⟩ ⟨b,hb',hy⟩⟩
  · change x.val 0≤-3*t
    have hax := coordinate_dist a x.val 0
    change dist a x.val<1/2 at hx
    have hae : a 0= -(7*t/2) := ha
    linarith [(abs_le.mp (hax.trans hx.le)).1]
  · change 3*t≤y.val 0
    have hby := coordinate_dist b y.val 0
    change dist b y.val<1/2 at hy
    have hbe : b 0=7*t/2 := hb
    linarith [(abs_le.mp (hby.trans hy.le)).2]

theorem vertical_slab_blocks_cross {S : Set Plane} {t : ℝ} (ht : 1≤t)
    (h : rectCross (closedOccupied S)ᶜ (slabLo t (5*t)) (slabHi t (5*t)) 1) :
    ¬rawCross S (slab (4*t) (4*t)) (leftGate t) (rightGate t) := by
  rintro ⟨x,y,hx,hy,hc⟩
  obtain ⟨γ,hγ⟩ := joinedIn_openOccupied_of_reachable hc
  have hocc : range γ ⊆ closedOccupied S := by
    rintro v ⟨i,rfl⟩
    obtain ⟨z,hz⟩ := mem_iUnion.mp (hγ i)
    exact mem_iUnion.mpr ⟨⟨z.val,z.property.1⟩,ball_subset_closedBall hz⟩
  have hclip := rectCross_clip_path γ (slabLo t (5*t)) (slabHi t (5*t)) 0
    (by change x.val 0 ≤ -t; change x.val 0 ≤ -3*t at hx; linarith)
    (by change -t<t; linarith) (by change t≤y.val 0; change 3*t≤y.val 0 at hy; linarith)
    (by
      rintro v ⟨i,rfl⟩ j hj
      have hj' : j=1 := by fin_cases j <;> simp_all
      subst j
      obtain ⟨z,hz⟩ := mem_iUnion.mp (hγ i)
      have h' := (mem_slab.mp (nearby_in_slab z.property.2 (by exact le_of_lt hz))).2
      change -(5*t)≤γ i 1 ∧ γ i 1≤5*t
      exact ⟨by linarith [(abs_le.mp h').1],by linarith [(abs_le.mp h').2]⟩)
  obtain ⟨v,⟨ho,hv⟩,hg⟩ := rectCross_intersect
    (show ∀ i : Fin 2, slabLo t (5*t) i < slabHi t (5*t) i by
      intro i; fin_cases i <;> simp [slabLo,slabHi] <;> linarith) (rectCross_mono hocc hclip) h
  exact hv ho

end OMA.S_mo_128912.Sprinkling
end

/- Module SlabDependence -/
section
/-! The actual support of each slab crossing is a finite rectangle of the
original unit Poisson cells. Their intersection is exactly central. -/
namespace OMA.S_mo_128912.Sprinkling
open MeasureTheory ProbabilityTheory Set Metric OMA.S_mo_128912.Geometry
open scoped ENNReal NNReal

noncomputable def slabCells (w h : ℕ) : Finset Cell :=
  (Finset.Icc (-(w:ℤ)-2) (w+2)) ×ˢ (Finset.Icc (-(h:ℤ)-2) (h+2))

theorem card_slabCells (w h : ℕ) : (slabCells w h).card=(2*w+5)*(2*h+5) := by
  simp only [slabCells,Finset.card_product,Int.card_Icc]
  congr 1 <;> omega

private theorem cell_covers_slab {w h : ℝ} (W H : ℕ) (hw : w≤W) (hh : h≤H)
    {v : Plane} (hv : v∈slab w h) (z : Cell) (u : Mark) (hd : dist v (position z u)≤1/2) :
    z∈slabCells W H := by
  obtain ⟨hvx,hvy⟩ := mem_slab.mp hv
  obtain ⟨hzxL,hzxU,hzyL,hzyU⟩ := PoissonPaths.position_inCell z u
  have hc0 := abs_le.mp ((coordinate_dist v (position z u) 0).trans hd)
  have hc1 := abs_le.mp ((coordinate_dist v (position z u) 1).trans hd)
  simp only [slabCells,Finset.mem_product,Finset.mem_Icc]
  have z0 : -(W:ℝ)-2 ≤ z.1 ∧ (z.1:ℝ)≤W+2 := by
    constructor <;> linarith [(abs_le.mp hvx).1,(abs_le.mp hvx).2]
  have z1 : -(H:ℝ)-2 ≤ z.2 ∧ (z.2:ℝ)≤H+2 := by
    constructor <;> linarith [(abs_le.mp hvy).1,(abs_le.mp hvy).2]
  exact_mod_cast And.intro z0 z1

private theorem open_transfer {w h : ℝ} (W H : ℕ) (hw : w≤W) (hh : h≤H)
    {σ τ : Sample} (he : ∀ z∈slabCells W H, σ z=τ z)
    {v : Plane} (hv : v∈slab w h) (hs : v∈openOccupied (sites σ)) : v∈openOccupied (sites τ) := by
  obtain ⟨a,hd⟩ := mem_iUnion.mp hs
  obtain ⟨z,j,hj,hp⟩ := a.property
  have hz : z∈slabCells W H := cell_covers_slab W H hw hh hv z _ (by rw [←hp]; exact (show dist v a.val<1/2 from hd).le)
  have hat : a.val∈sites τ := ⟨z,j,by rw [←he z hz]; exact hj,by rw [←he z hz]; exact hp⟩
  exact mem_iUnion.mpr ⟨⟨a.val,hat⟩,hd⟩

private theorem closed_transfer {w h : ℝ} (W H : ℕ) (hw : w≤W) (hh : h≤H)
    {σ τ : Sample} (he : ∀ z∈slabCells W H, σ z=τ z)
    {v : Plane} (hv : v∈slab w h) (hs : v∈closedOccupied (sites σ)) : v∈closedOccupied (sites τ) := by
  obtain ⟨a,hd⟩ := mem_iUnion.mp hs
  obtain ⟨z,j,hj,hp⟩ := a.property
  have hz : z∈slabCells W H := cell_covers_slab W H hw hh hv z _ (hp ▸ hd)
  have hat : a.val∈sites τ := ⟨z,j,by rw [←he z hz]; exact hj,by rw [←he z hz]; exact hp⟩
  exact mem_iUnion.mpr ⟨⟨a.val,hat⟩,hd⟩

private theorem rect_transfer {A B : Set Plane} {w h : ℝ} (i : Fin 2)
    (hab : ∀ v∈slab w h, v∈A → v∈B) :
    rectCross A (slabLo w h) (slabHi w h) i → rectCross B (slabLo w h) (slabHi w h) i := by
  rintro ⟨a,b,ha,hb,g,hg⟩
  exact ⟨a,b,ha,hb,g,fun v hv => ⟨hab v (hg hv).2 (hg hv).1,(hg hv).2⟩⟩

def occupiedSlab (m : ℕ) : Set Sample :=
  {σ | rectCross (openOccupied (sites σ)) (slabLo (7*(m:ℝ)/2) m) (slabHi (7*(m:ℝ)/2) m) 0}

def vacantSlab (m : ℕ) : Set Sample :=
  {σ | rectCross (closedOccupied (sites σ))ᶜ (slabLo m (5*(m:ℝ))) (slabHi m (5*(m:ℝ))) 1}

def slabCrossing (m : ℕ) : Set Sample :=
  {σ | rawCross (sites σ) (slab (4*(m:ℝ)) (4*(m:ℝ))) (leftGate m) (rightGate m)}

theorem occupiedSlab_depends (m : ℕ) :
    DependsOn (fun σ : Sample => σ∈occupiedSlab m) (slabCells (4*m) m:Set Cell) := by
  have hf : 7*(m:ℝ)/2 ≤ (4*m:ℕ) := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) m]
  intro σ τ h
  exact propext ⟨rect_transfer _ (fun v hv => open_transfer (4*m) m hf le_rfl h hv),
    rect_transfer _ (fun v hv => open_transfer (4*m) m hf le_rfl (fun i hi => (h i hi).symm) hv)⟩

theorem vacantSlab_depends (m : ℕ) :
    DependsOn (fun σ : Sample => σ∈vacantSlab m) (slabCells m (5*m):Set Cell) := by
  have hf : 5*(m:ℝ) ≤ (5*m:ℕ) := by push_cast; rfl
  intro σ τ h
  exact propext ⟨rect_transfer _ (fun v hv hσ hτ =>
    hσ (closed_transfer m (5*m) le_rfl hf (fun i hi => (h i hi).symm) hv hτ)),
    rect_transfer _ (fun v hv hτ hσ => hτ (closed_transfer m (5*m) le_rfl hf h hv hσ))⟩

theorem measurableSet_slabCrossing (m : ℕ) : MeasurableSet (slabCrossing m) :=
  measurableSet_rawCross (measurableSet_slab _ _) (measurableSet_le (PiLp.continuous_apply 2 _ 0).measurable measurable_const)
    (measurableSet_le measurable_const (PiLp.continuous_apply 2 _ 0).measurable)

theorem slab_product_le_blockLoss (l : ℝ≥0) {m : ℕ} (hm : 1 ≤ m) :
    processLaw l (occupiedSlab m) * processLaw l (vacantSlab m) ≤
    ((processLaw l).prod (processLaw l)) (blockLoss (slabCells m m) (slabCrossing m)) := by
  have he : slabCells (4*m) m ∩ slabCells m (5*m) ⊆ slabCells m m := by
    intro z hz
    simp only [Finset.mem_inter,slabCells,Finset.mem_product] at *
    exact ⟨hz.2.1,hz.1.2⟩
  rw [←independent_after_block l (slabCells m m) (slabCells (4*m) m) (slabCells m (5*m))
    (occupiedSlab m) (vacantSlab m) (measurable_rectCross_openOccupied _ _ _) (measurable_rectCross_vacant _ _ _)
    (occupiedSlab_depends m) (vacantSlab_depends m) he]
  exact measure_mono (fun ω h => ⟨horizontal_slab_gives_cross (by exact_mod_cast hm) h.1,
    vertical_slab_blocks_cross (by exact_mod_cast hm) h.2⟩)

end OMA.S_mo_128912.Sprinkling
end

/- Module CrossingDetour -/
section
/-! At every intensity, two perpendicular crossing probabilities and one
circuit probability control the rooted long-detour tail, with the sole scale
loss coming from the number of central resampling cells. -/
namespace OMA.S_mo_128912.Sprinkling
open MeasureTheory ProbabilityTheory Set Metric OMA.S_mo_128912.Geometry
open scoped NNReal ENNReal

private theorem center_coord_le {m : ℕ} {z : Cell} (hz : z∈slabCells m m) (i : Fin 2) :
    |cellCenter z i| ≤ (m:ℝ)+3 := by
  simp only [slabCells,Finset.mem_product,Finset.mem_Icc] at hz
  have realbound (a : ℤ) (h : -(m:ℤ)-2≤a ∧ a≤ m+2) : |(a:ℝ)+1/2|≤(m:ℝ)+3 := by
    have h0 : -(m:ℝ)-2≤a := by exact_mod_cast h.1
    have h1 : (a:ℝ)≤ m+2 := by exact_mod_cast h.2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  fin_cases i
  · exact realbound _ hz.1
  · exact realbound _ hz.2

private theorem slab_window_margin {m : ℕ} {R : ℝ} (hR : 1≤R) (hscale : 4*R≤ m)
    {z : Cell} (hz : z∈slabCells m m) :
    closedBall (cellCenter z) R⊆slab (4*(m:ℝ)) (4*(m:ℝ)) ∧
    (∀ x∈leftGate m, 4*R<dist x (cellCenter z)) ∧ (∀ y∈rightGate m, 4*R<dist y (cellCenter z)) := by
  have h1 (x : Plane) (hx : x∈closedBall (cellCenter z) R) (i : Fin 2) : |x i|≤4*(m:ℝ) := by
    have hh : dist x (cellCenter z)≤R := hx
    have hc := (coordinate_dist x (cellCenter z) i).trans hh
    obtain ⟨hcx,hcy⟩ := abs_le.mp (center_coord_le hz i)
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hc).1],by linarith [(abs_le.mp hc).2]⟩
  refine ⟨fun x hx => mem_slab.mpr ⟨h1 x hx 0,h1 x hx 1⟩,?_,?_⟩
  · intro x hx
    change x 0 ≤ -3*(m:ℝ) at hx
    linarith [(abs_le.mp (coordinate_dist x (cellCenter z) 0)).1,(abs_le.mp (center_coord_le hz 0)).1]
  · intro x hx
    change 3*(m:ℝ) ≤ x 0 at hx
    linarith [(abs_le.mp (coordinate_dist x (cellCenter z) 0)).2,(abs_le.mp (center_coord_le hz 0)).2]

theorem slabs_to_observable (l : ℝ≥0) {R : ℝ} (hR : 50≤R) (m : ℕ) (hscale : 4*R≤ m)
    {p q : ℝ} (hpq : p.HolderConjugate q) :
    (processLaw l (occupiedSlab m)*processLaw l (vacantSlab m))^p ≤
      ((slabCells m m).card:ℝ≥0∞)^p * (processLaw l {σ | observableCandidate (sites σ) R} *
        deletionConstant l (Mecke.cellBox 50) p q) := by
  let F := slabCells m m
  let P := (processLaw l).prod (processLaw l)
  let f (z : Cell) := P (blockLoss {z} (slabCrossing m))
  have hf : F.Nonempty := by
    refine ⟨(0,0),?_⟩
    simp [F,slabCells] <;> omega
  obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image F f hf
  have hm : 1 ≤ m := by exact_mod_cast (show (1:ℝ)≤ m by linarith)
  have hs : processLaw l (occupiedSlab m)*processLaw l (vacantSlab m) ≤ (F.card:ℝ≥0∞)*f z := by
    calc
      _ ≤ _ := slab_product_le_blockLoss l hm
      _ ≤ _ := blockLoss_le_singletons l _ (measurableSet_slabCrossing m) F
      _ ≤ ∑ _u∈F, f z := Finset.sum_le_sum hmax
      _ = _ := by simp [nsmul_eq_mul]
  have hmarg := slab_window_margin (by linarith : 1≤R) hscale hz
  have hpiv : f z ^ p ≤ processLaw l {σ | observableCandidate (sites σ) R} * deletionConstant l (Mecke.cellBox 50) p q :=
    singleton_loss_observable l hR z _ _ _ (measurableSet_slab _ _)
      (measurableSet_le (PiLp.continuous_apply 2 _ 0).measurable measurable_const)
      (measurableSet_le measurable_const (PiLp.continuous_apply 2 _ 0).measurable)
      hmarg.1 hmarg.2.1 hmarg.2.2 hpq
  exact (ENNReal.rpow_le_rpow hs hpq.nonneg).trans (by rw [ENNReal.mul_rpow_of_nonneg _ _ hpq.nonneg]; gcongr)

theorem slabs_to_rooted_detour (l : ℝ≥0) {n : ℕ} (hn : 28≤n) {p q : ℝ} (hpq : p.HolderConjugate q) :
    (processLaw l (occupiedSlab (8*n))*processLaw l (vacantSlab (8*n)))^p *
      processLaw l {ω | squareCircuit (closedOccupied (sites ω)) (5*(2*(n:ℝ))/4)} ≤
    (((16*n+5)^2:ℕ):ℝ≥0∞)^p *
      (((l:ℝ≥0∞)*volume (closedBall (0:Plane) 28))*deletionConstant l (Mecke.cellBox 50) p q) *
      processLaw l (neighborDetourEvent n) := by
  let R := 2*(n:ℝ)
  let A := processLaw l {ω | observableCandidate (sites ω) R}
  let C := processLaw l {ω | squareCircuit (closedOccupied (sites ω)) (5*R/4)}
  let D := deletionConstant l (Mecke.cellBox 50) p q
  let M := (((16*n+5)^2:ℕ):ℝ≥0∞)^p
  have hN : 28≤(n:ℝ) := by exact_mod_cast hn
  have hR : 50≤R := by dsimp [R]; linarith
  have hcard : (slabCells (8*n) (8*n)).card=(16*n+5)^2 := by rw [card_slabCells]; ring
  have H := slabs_to_observable l hR (8*n) (by dsimp [R]; push_cast; linarith) hpq
  rw [hcard] at H
  have Q : A*C ≤ (l:ℝ≥0∞)*volume (closedBall (0:Plane) 28)*processLaw l (neighborDetourEvent n) := by
    apply le_trans _ (candidate_closed_circuit_palm_tail l hR n (by dsimp [R]; linarith))
    gcongr
    exact measure_mono (fun ω h => square_circuit_to_envelope hR h)
  change _ * C ≤ M * (_*D) * _
  calc
    _ ≤ (M*(A*D))*C := mul_le_mul_left H _
    _ = (M*D)*(A*C) := by ac_rfl
    _ ≤ _ := mul_le_mul_right Q (M*D)
    _ = _ := by ac_rfl

end OMA.S_mo_128912.Sprinkling
end

/- Module CrossingPower -/
section
/-! A common positive critical crossing probability forces divergence above
the second moment. The Hölder loss in local deletion is chosen separately
for each exponent. -/
namespace OMA.S_mo_128912.Sprinkling
open MeasureTheory ProbabilityTheory Set Filter Metric OMA.S_mo_128912.Geometry
open scoped NNReal ENNReal Topology

def slabBounds (l : ℝ≥0) : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop,
    c≤(processLaw l).real (occupiedSlab (8*n)) ∧ c≤(processLaw l).real (vacantSlab (8*n)) ∧
    c≤(processLaw l).real {ω | squareCircuit (closedOccupied (sites ω)) (5*(2*(n:ℝ))/4)}

theorem unbounded_power_tail_of_slabBounds (l : ℝ≥0) (h : slabBounds l) {ε : ℝ} (hε : 0<ε)
    (B : ℝ) : ∃ n : ℕ, B < (n:ℝ)^(2+ε) * (processLaw l).real (neighborDetourEvent n) := by
  obtain ⟨c,hc,hprob⟩ := h
  let p := 1+ε/4
  have hp : 1<p := by dsimp [p]; linarith
  let q := p.conjExponent
  have hpq : p.HolderConjugate q := .conjExponent hp
  let D := ((l:ℝ≥0∞)*volume (closedBall (0:Plane) 28)) * deletionConstant l (Mecke.cellBox 50) p q
  let K := (441:ℝ)^p * D.toReal
  let a := (c*c)^p*c
  let d := 2+ε-2*p
  have hd : 0<d := by dsimp [d,p]; linarith
  have ha : 0<a := mul_pos (Real.rpow_pos_of_pos (mul_pos hc hc) _) hc
  have hK : 0≤K := by unfold K; positivity
  have hD : D≠⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (isCompact_closedBall _ _).measure_lt_top.ne)
    (deletionConstant_ne_top _ _ hpq)
  by_contra! hbound
  have ht : Tendsto (fun n : ℕ => a*(n:ℝ)^d) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos ha).2 ((tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop)
  obtain ⟨n,hl,⟨ho,hv,hs⟩,hn⟩ := ((ht.eventually (eventually_gt_atTop (K*B))).and
    (hprob.and (eventually_ge_atTop (28:ℕ)))).exists
  let O := (processLaw l).real (occupiedSlab (8*n))
  let V := (processLaw l).real (vacantSlab (8*n))
  let C := (processLaw l).real {ω | squareCircuit (closedOccupied (sites ω)) (5*(2*(n:ℝ))/4)}
  let T := (processLaw l).real (neighborDetourEvent n)
  have hn' : 28≤(n:ℝ) := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := by linarith
  have hO : 0≤O := measureReal_nonneg
  have hV : 0≤V := measureReal_nonneg
  have hC : 0≤C := measureReal_nonneg
  have hT : 0≤T := measureReal_nonneg
  have hlower : a≤(O*V)^p*C :=
    mul_le_mul (Real.rpow_le_rpow (mul_nonneg hc.le hc.le) (mul_le_mul ho hv hc.le hO) hpq.nonneg)
      hs hc.le (Real.rpow_nonneg (mul_nonneg hO hV) _)
  have he := slabs_to_rooted_detour l hn hpq
  change _ ≤ (((16*n+5)^2:ℕ):ℝ≥0∞)^p * D * processLaw l (neighborDetourEvent n) at he
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hpq.nonneg (ENNReal.natCast_ne_top _)) hD) (measure_ne_top _ _)) he
  simp only [ENNReal.toReal_mul,←ENNReal.toReal_rpow,ENNReal.toReal_natCast] at hr
  change (O*V)^p*C ≤ (((16*n+5)^2:ℕ):ℝ)^p * D.toReal * T at hr
  have hsize : (((16*n+5)^2:ℕ):ℝ) ≤ 441*(n:ℝ)^2 := by
    push_cast
    nlinarith [sq_nonneg ((n:ℝ)-1)]
  have hpow : ((((16*n+5)^2:ℕ):ℝ))^p ≤ (441:ℝ)^p*(n:ℝ)^(2*p) := by
    apply (Real.rpow_le_rpow (by positivity) hsize hpq.nonneg).trans_eq
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤441) (sq_nonneg _),
      ←Real.rpow_natCast (n:ℝ) 2,←Real.rpow_mul hn0.le]
    norm_num
  have hbase : a ≤ K*(n:ℝ)^(2*p)*T := by
    apply (hlower.trans hr).trans
    calc
      _ ≤ ((441:ℝ)^p*(n:ℝ)^(2*p))*D.toReal*T := by gcongr
      _ = _ := by unfold K; ring
  have heq : (K*(n:ℝ)^(2*p)*T)*(n:ℝ)^d = K*((n:ℝ)^(2+ε)*T) := by
    have H : (n:ℝ)^(2*p)*(n:ℝ)^d=(n:ℝ)^(2+ε) := by rw [←Real.rpow_add hn0]; congr 1; dsimp [d]; ring
    rw [←H]
    ring
  have hm := mul_le_mul_of_nonneg_right hbase (Real.rpow_nonneg hn0.le d)
  rw [heq] at hm
  exact (not_lt_of_ge (hm.trans (mul_le_mul_of_nonneg_left (hbound n) hK))) hl

end OMA.S_mo_128912.Sprinkling
end

/- Module RectangleDetour -/
section
namespace OMA.S_mo_128912.Sprinkling
open MeasureTheory ProbabilityTheory Set Filter Metric OMA.S_mo_128912.Geometry
open scoped NNReal ENNReal Topology

/-- A single RSW input for both phases and bounded rectangle aspect ratios,
uniform over the location, the chosen axis and all sufficiently large scales. -/
def twoColorRectangleBound (l : ℝ≥0) : Prop :=
  ∃ c : ℝ, 0<c ∧ ∃ L : ℕ, ∀ r : ℝ, (L:ℝ)≤r → ∀ (lo hi : Plane) (i : Fin 2),
    (∀ j, r≤hi j-lo j ∧ hi j-lo j≤5*r) →
    c≤(processLaw l).real {ω | rectCross (openOccupied (sites ω)) lo hi i} ∧
      c≤(processLaw l).real {ω | rectCross (closedOccupied (sites ω))ᶜ lo hi i}

theorem slabBounds_of_twoColorRectangleBound (l : ℝ≥0) (h : twoColorRectangleBound l) : slabBounds l := by
  obtain ⟨c,hc,L,hL⟩ := h
  refine ⟨min c (c^4),lt_min hc (pow_pos hc _),?_⟩
  filter_upwards [eventually_ge_atTop (L+1)] with n hn
  have hn' : (L:ℝ)+1≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) L]
  let m := 8*(n:ℝ)
  let r := 5*(2*(n:ℝ))/4
  have hm : (L:ℝ)≤2*m := by dsimp [m]; linarith
  have hr : (L:ℝ)≤r := by dsimp [r]; linarith
  have hr0 : 0<r := by dsimp [r]; positivity
  have hmo : 0 < m := by dsimp [m]; positivity
  have ho := (hL (2*m) hm (slabLo (7*m/2) m) (slabHi (7*m/2) m) 0 (by
    intro j; fin_cases j <;> simp [slabLo,slabHi] <;> constructor <;> linarith)).1
  have hv := (hL (2*m) hm (slabLo m (5*m)) (slabHi m (5*m)) 1 (by
    intro j; fin_cases j <;> simp [slabLo,slabHi] <;> constructor <;> linarith)).2
  have hs (i : Fin 2) (b : Bool) :
      c≤(processLaw l).real {ω | rectCross (closedOccupied (sites ω)) (stripLo r i b) (stripHi r i b) i} := by
    have H := (hL r hr (stripLo r i b) (stripHi r i b) i (by
      intro j
      by_cases hji : j=i
      · simp [stripLo,stripHi,hji]; constructor <;> linarith
      · cases b <;> simp [stripLo,stripHi,hji,sideHi,sideLo] <;> constructor <;> linarith)).1
    apply H.trans
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
    intro ω hw
    apply rectCross_mono _ hw
    intro x hx
    obtain ⟨z,hz⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨z,ball_subset_closedBall hz⟩
  refine ⟨(min_le_left _ _).trans ?_,(min_le_left _ _).trans ?_,
    (min_le_right _ _).trans (common_rectangle_real_bound l hr0 hc.le hs)⟩
  · simpa only [occupiedSlab,Nat.cast_mul,Nat.cast_ofNat,m] using ho
  · simpa only [vacantSlab,Nat.cast_mul,Nat.cast_ofNat,m] using hv

end OMA.S_mo_128912.Sprinkling
end

theorem OMA.solution : OMA.R_mo_128912_R1_H4_R1_H2_R2.H2 := by
  intro l h ε hε B
  exact OMA.S_mo_128912.Sprinkling.unbounded_power_tail_of_slabBounds l
    (OMA.S_mo_128912.Sprinkling.slabBounds_of_twoColorRectangleBound l h) hε B

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
