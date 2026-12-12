import OMAReductions.R_Green69_green_69_R5
import Mathlib

/-
# High Reidemeister energy forces a cubic

For each fixed line cap k > 0 and δ > 0, a partial Latin table of
collinear triples in three disjoint parts of n real points with at
least δ n^5 cubes forces a cubic through at least c(k,δ) n points
for all sufficiently large n. See Web.cubes_sparse and Web.high_cubic.
In particular the two lower moments, the quartic and the separate
table density hypotheses in Green R5.H3 are unnecessary.

Road map, reading from the end of the file.

* The off-diagonal energy is bounded by the number of diagrams. In
  ANY dense subfamily, there are many actual base records sharing
  k+2 transfers and individually supporting many original diagrams.
* In the resulting table of concurrent joins, Web.endpoint captures
  a prescribed first endpoint on many records by a regular curve of
  bounded degree. The proof uses infinitesimal motions, quadratics,
  and a spatial direction bound. It also treats the alternative
  where many pivots themselves lie on a curve, by choosing common
  columns that distinguish every quadratic on each retained row.
* Lifting back to the original diagrams and permuting axes lets us
  apply this result successively to all eight roles on one face.
* For fixed pivots, except at boundedly many coordinates, a tangent
  motion goes around the closed face. For fixed reference labels,
  pass to a generic pair on the central join. Transport of tangent
  speeds yields the inverse Abel identity below. Its coefficients
  descend to the base field, giving an actual cubic. Finite covers
  and the line cap control all exceptions.

The R5 problem and its energy normalization are due to @julianibarz.
The incidence input below is @JaviSoto's proof of Erdős 1069, blob
606a2c0ed2a59094ed2bfb4352240faf650407e7 in open-math-agents,
with its conclusion written out. The regularization uses the
partial derivative degree bound from @julianibarz's Erdős 101 R1.H2.
The other sections are from CongressionalInsights, OrchardRoots.
The small geometric API below is excerpted from the pinned Formal
Conjectures files ErdosProblems/211 and ErdosProblems/1069.
Copyright 2026 The Formal Conjectures Authors, Apache License 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/

namespace Erdos211

open EuclideanGeometry Filter

open scoped Classical in
/-- Distinct lines containing two distinct points of the configuration. -/
noncomputable def determinedLines (s : Finset ℝ²) : Finset (AffineSubspace ℝ ℝ²) :=
  s.offDiag.image fun p => line[ℝ, p.1, p.2]

/-- Membership means that two distinct points of the configuration generate the line. -/

theorem mem_determinedLines {s : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} :
    L ∈ determinedLines s ↔ ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ line[ℝ, a, b] = L := by
  classical
  simp only [determinedLines, Finset.mem_image, Finset.mem_offDiag]
  aesop

/-- A span of two distinct points is a geometric line. -/

theorem isLine_pair {a b : ℝ²} (hab : a ≠ b) : IsLine (line[ℝ, a, b]) := by
  unfold IsLine
  rw [direction_affineSpan, vectorSpan_pair]
  exact finrank_span_singleton (vsub_ne_zero.mpr hab)

/-- Two distinct points on a geometric line span the whole line. -/

theorem line_pair_eq {a b : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : IsLine L) (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    line[ℝ, a, b] = L := by
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ a b) ha).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem ha hb)
  · exact (isLine_pair hab).trans hL.symm

/-- Every determined line is one-dimensional. -/

theorem isLine_of_mem_determinedLines {s : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ determinedLines s) : IsLine L := by
  obtain ⟨a, _, b, _, hab, rfl⟩ := mem_determinedLines.mp hL
  exact isLine_pair hab

/-- The finite image counts precisely all geometric lines containing at least two points. -/

theorem determinedLines_eq {s : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} :
    L ∈ determinedLines s ↔ IsLine L ∧ 2 ≤ ((s : Set ℝ²) ∩ (L : Set ℝ²)).ncard := by
  classical
  have hcard : ((s : Set ℝ²) ∩ (L : Set ℝ²)).ncard =
      (s.filter fun p => p ∈ L).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp
  rw [hcard]
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, hab, heq⟩ := mem_determinedLines.mp h
    refine ⟨isLine_of_mem_determinedLines h, ?_⟩
    apply Nat.succ_le_iff.mpr
    apply Finset.one_lt_card.mpr
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, heq ▸ left_mem_affineSpan_pair ℝ a b⟩,
      b, Finset.mem_filter.mpr ⟨hb, heq ▸ right_mem_affineSpan_pair ℝ a b⟩, hab⟩
  · rintro ⟨hL, hcard⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_succ_le hcard)
    exact mem_determinedLines.mpr ⟨a, (Finset.mem_filter.mp ha).1,
      b, (Finset.mem_filter.mp hb).1,
      hab, line_pair_eq hL (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab⟩

end Erdos211

section
open EuclideanGeometry

namespace Erdos1069

/-- The $k$-rich lines of a finite set `s` of points in the plane: the lines of `ℝ²` which
contain at least $k$ points of `s`. -/
def richLines (s : Finset ℝ²) (k : ℕ) : Set (AffineSubspace ℝ ℝ²) :=
  {L | IsLine L ∧ k ≤ ((s : Set ℝ²) ∩ (L : Set ℝ²)).ncard}

/-- For $k \geq 2$ there are only finitely many $k$-rich lines, since each is spanned by two of
the points, so `Set.ncard` counts them. -/

theorem richLines_finite (s : Finset ℝ²) {k : ℕ} (hk : 2 ≤ k) : (richLines s k).Finite := by
  refine (Erdos211.determinedLines s).finite_toSet.subset ?_
  rintro L ⟨hL, hcard⟩
  exact Finset.mem_coe.2 (Erdos211.determinedLines_eq.2 ⟨hL, hk.trans hcard⟩)

def RichBound : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ) (s : Finset ℝ²), s.card = n → 2 ≤ k →
      (k : ℝ) ≤ Real.sqrt n →
        ((richLines s k).ncard : ℝ) ≤ C * (n : ℝ) ^ 2 / (k : ℝ) ^ 3

end Erdos1069
end

/- # Szemerédi–Trotter: the number of k-rich lines

Following Székely's crossing argument, consecutive points on rich lines are
joined by straight segments. A square-grid proof of the planar edge inequality,
finite random sampling, and the geometry of the drawing are all included. -/

/- # Euler's edge bound for simple graphs drawn by arcs in the plane

Split each arc into two vertex branches and a middle connector. Rounding the compact pieces
together to a fine square grid preserves their intersections and connectedness. This realizes
the graph as a minor of a finite grid subgraph. Discrete integration identifies grid circulations
with the differences of face potentials, a property preserved by contracting connected branch
sets. Rank-nullity and counting the nonzero entries of face boundaries give `E ≤ 3V`.
Credit: @JaviSoto. -/

section

/- Discretization of compact connected drawings by connected subgraphs of the square lattice. -/

open Set Filter Topology

namespace OMA.Grid652

/-- Integer lattice with the four axis-aligned unit steps. -/
def squareGrid : SimpleGraph (ℤ × ℤ) where
  Adj v w := (v.1 = w.1 ∧ |v.2 - w.2| = 1) ∨ (v.2 = w.2 ∧ |v.1 - w.1| = 1)
  symm := ⟨by
    intro v w h
    rcases h with ⟨h,k⟩ | ⟨h,k⟩
    · exact Or.inl ⟨h.symm, (abs_sub_comm _ _).trans k⟩
    · exact Or.inr ⟨h.symm, (abs_sub_comm _ _).trans k⟩⟩
  loopless := ⟨by intro v; simp⟩

noncomputable def snap (p : ℝ × ℝ) : ℤ × ℤ := (⌊p.1⌋, ⌊p.2⌋)

/-- The nine grid vertices centered on the lower-left corner of the unit square containing p. -/
def pixel (p : ℝ × ℝ) : Set (ℤ × ℤ) :=
  {v | |v.1 - (snap p).1| ≤ 1 ∧ |v.2 - (snap p).2| ≤ 1}

def raster (K : Set (ℝ × ℝ)) : Set (ℤ × ℤ) := {v | ∃ p ∈ K, v ∈ pixel p}

lemma snap_mem (p : ℝ × ℝ) : snap p ∈ pixel p := by simp [pixel]

lemma floor_close {a b : ℝ} (hab : |a - b| < 1) : |⌊a⌋ - ⌊b⌋| ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hab
  have h₃ := Int.floor_le a
  have h₄ := Int.floor_le b
  have h₅ := Int.lt_floor_add_one a
  have h₆ := Int.lt_floor_add_one b
  have h₇ : (⌊a⌋ : ℝ) < (⌊b⌋ : ℝ) + 2 := by linarith
  have h₈ : (⌊b⌋ : ℝ) < (⌊a⌋ : ℝ) + 2 := by linarith
  have h₉ : ⌊a⌋ < ⌊b⌋ + 2 := by exact_mod_cast h₇
  have h₁₀ : ⌊b⌋ < ⌊a⌋ + 2 := by exact_mod_cast h₈
  rw [abs_le]
  omega

lemma snap_mem_of_close {p q : ℝ × ℝ} (h : dist q p < 1) : snap q ∈ pixel p := by
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at h
  exact ⟨floor_close h.1, floor_close h.2⟩

lemma pixel_reachable {S : Set (ℤ × ℤ)} {p : ℝ × ℝ} (hS : pixel p ⊆ S)
    {v : ℤ × ℤ} (hv : v ∈ pixel p) :
    (squareGrid.induce S).Reachable ⟨snap p, hS (snap_mem p)⟩ ⟨v, hS hv⟩ := by
  obtain ⟨hx,hy⟩ := hv
  let m : ℤ × ℤ := (v.1, (snap p).2)
  have hm : m ∈ pixel p := ⟨hx, by simp [m]⟩
  have h₁ : (squareGrid.induce S).Reachable ⟨snap p, hS (snap_mem p)⟩ ⟨m, hS hm⟩ := by
    by_cases h : v.1 = (snap p).1
    · have he : (⟨snap p, hS (snap_mem p)⟩ : S) = ⟨m, hS hm⟩ :=
        Subtype.ext (Prod.ext h.symm rfl)
      rw [he]
    · apply SimpleGraph.Adj.reachable
      rw [SimpleGraph.induce_adj]
      apply Or.inr
      have hpos := abs_pos.mpr (sub_ne_zero.mpr h)
      exact ⟨rfl, by rw [abs_sub_comm]; change |v.1 - (snap p).1| = 1; omega⟩
  apply h₁.trans
  by_cases h : v.2 = (snap p).2
  · have he : (⟨m, hS hm⟩ : S) = ⟨v, hS ⟨hx,hy⟩⟩ := Subtype.ext (Prod.ext rfl h.symm)
    rw [he]
  · apply SimpleGraph.Adj.reachable
    rw [SimpleGraph.induce_adj]
    apply Or.inl
    have hpos := abs_pos.mpr (sub_ne_zero.mpr h)
    exact ⟨rfl, by rw [abs_sub_comm]; change |v.2 - (snap p).2| = 1; omega⟩

lemma raster_preconnected {K : Set (ℝ × ℝ)} (hK : IsPreconnected K) :
    (squareGrid.induce (raster K)).Preconnected := by
  let toVertex (p : K) : raster K := ⟨snap p.val, p.val, p.property, snap_mem _⟩
  have sameComponent (p q : K) (h : dist q.val p.val < 1) :
      (squareGrid.induce (raster K)).Reachable (toVertex p) (toVertex q) :=
    pixel_reachable (S := raster K) (p := p.val) (fun _ hv => ⟨p.val, p.property,hv⟩)
      (snap_mem_of_close h)
  intro a b
  obtain ⟨x,hx,hax⟩ := a.property
  obtain ⟨y,hy,hby⟩ := b.property
  let P (z : K) := (squareGrid.induce (raster K)).Reachable (toVertex ⟨x,hx⟩) (toVertex z)
  have hl : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro z
    filter_upwards [Metric.ball_mem_nhds z (show (0 : ℝ) < 1 by norm_num)] with w hw
    have h := sameComponent z w hw
    exact propext ⟨(·.trans h.symm), (·.trans h)⟩
  let : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hK
  have hxy : P ⟨y,hy⟩ := (hl.apply_eq_of_preconnectedSpace ⟨y,hy⟩ ⟨x,hx⟩).symm ▸
    SimpleGraph.Reachable.refl _
  exact (pixel_reachable (S := raster K) (p := x) (fun _ hv => ⟨x,hx,hv⟩) hax).symm.trans
    (hxy.trans (pixel_reachable (S := raster K) (p := y) (fun _ hv => ⟨y,hy,hv⟩) hby))

lemma raster_finite {K : Set (ℝ × ℝ)} (hK : IsCompact K) : (raster K).Finite := by
  obtain ⟨lx,hlx⟩ := (hK.image continuous_fst).bddBelow
  obtain ⟨ly,hly⟩ := (hK.image continuous_snd).bddBelow
  obtain ⟨ux,hux⟩ := (hK.image continuous_fst).bddAbove
  obtain ⟨uy,huy⟩ := (hK.image continuous_snd).bddAbove
  apply (Set.finite_Icc (⌊lx⌋ - 1, ⌊ly⌋ - 1) (⌊ux⌋ + 1, ⌊uy⌋ + 1)).subset
  rintro v ⟨p,hp,hx,hy⟩
  have ax' : ⌊lx⌋ ≤ ⌊p.1⌋ := Int.floor_mono (hlx ⟨p,hp,rfl⟩)
  have ay' : ⌊ly⌋ ≤ ⌊p.2⌋ := Int.floor_mono (hly ⟨p,hp,rfl⟩)
  have bx' : ⌊p.1⌋ ≤ ⌊ux⌋ := Int.floor_mono (hux ⟨p,hp,rfl⟩)
  have by'' : ⌊p.2⌋ ≤ ⌊uy⌋ := Int.floor_mono (huy ⟨p,hp,rfl⟩)
  change |v.1 - ⌊p.1⌋| ≤ 1 at hx
  change |v.2 - ⌊p.2⌋| ≤ 1 at hy
  rw [abs_le] at hx hy
  exact ⟨⟨by dsimp; omega, by dsimp; omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩⟩

noncomputable def scale (h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1/h, p.2/h)

lemma scale_continuous (h : ℝ) : Continuous (scale h) :=
  (continuous_fst.div_const h).prodMk (continuous_snd.div_const h)

def rasterAt (h : ℝ) (K : Set (ℝ × ℝ)) := raster (scale h '' K)

private lemma pixel_error {z : ℤ} {p h : ℝ} (hh : 0 < h) (hz : |z - ⌊p/h⌋| ≤ 1) :
    |h * z - p| < 2*h := by
  have h₁ := Int.floor_le (p/h)
  have h₂ := Int.lt_floor_add_one (p/h)
  obtain ⟨hx,hy⟩ := abs_le.mp hz
  have hx' : (-1 : ℝ) ≤ z - (⌊p/h⌋ : ℤ) := by exact_mod_cast hx
  have hy' : (z : ℝ) - (⌊p/h⌋ : ℤ) ≤ 1 := by exact_mod_cast hy
  have h₃ := (le_div_iff₀ hh).mp h₁
  have h₄ := (div_lt_iff₀ hh).mp h₂
  rw [abs_lt]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hx' hh.le,
    mul_le_mul_of_nonneg_right hy' hh.le]

lemma rasterAt_thickening {z : ℤ × ℤ} {h : ℝ} {K : Set (ℝ × ℝ)}
    (hh : 0 < h) (hz : z ∈ rasterAt h K) :
    (h * z.1, h * z.2) ∈ Metric.thickening (2*h) K := by
  obtain ⟨_,⟨p,hp,rfl⟩,hx,hy⟩ := hz
  apply Metric.mem_thickening_iff.mpr
  refine ⟨p,hp,?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨pixel_error hh hx, pixel_error hh hy⟩

lemma eventually_rasterAt_disjoint_iff {K L : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hL : IsCompact L) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), Disjoint (rasterAt h K) (rasterAt h L) ↔ Disjoint K L := by
  by_cases hd : Disjoint K L
  · obtain ⟨r,hr,hsep⟩ := hd.exists_thickenings hK hL.isClosed
    have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < r/2 :=
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by positivity))
    filter_upwards [self_mem_nhdsWithin, hsmall] with h hh hhr
    refine ⟨fun _ => hd,fun _ => Set.disjoint_left.mpr ?_⟩
    intro z hz hw
    have hlt : 2*h ≤ r := by linarith
    exact Set.disjoint_left.mp hsep
      (Metric.thickening_mono hlt _ (rasterAt_thickening hh hz))
      (Metric.thickening_mono hlt _ (rasterAt_thickening hh hw))
  · filter_upwards with h
    refine ⟨fun hgrid => ?_, fun hdis => (hd hdis).elim⟩
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact Set.disjoint_left.mp hgrid
      (show snap (scale h p) ∈ rasterAt h K from ⟨_,⟨p,hp,rfl⟩,snap_mem _⟩)
      (show snap (scale h p) ∈ rasterAt h L from ⟨_,⟨p,hq,rfl⟩,snap_mem _⟩)

/-- A finite family of compact connected plane sets admits finite connected lattice models
    with exactly the same intersection relation, and the mesh may be chosen arbitrarily fine. -/
theorem finite_grid_realization {ι : Type*} [Finite ι] (K : ι → Set (ℝ × ℝ))
    (hc : ∀ i, IsCompact (K i)) (hp : ∀ i, IsPreconnected (K i)) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (∀ i, (rasterAt h (K i)).Finite ∧ (squareGrid.induce (rasterAt h (K i))).Preconnected) ∧
      (∀ i j, Disjoint (rasterAt h (K i)) (rasterAt h (K j)) ↔ Disjoint (K i) (K j)) := by
  have pairs : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∀ i j, Disjoint (rasterAt h (K i)) (rasterAt h (K j)) ↔ Disjoint (K i) (K j) := by
    exact Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
      eventually_rasterAt_disjoint_iff (hc i) (hc j)
  filter_upwards [pairs] with h hh
  exact ⟨fun i => ⟨raster_finite ((hc i).image (scale_continuous h)),
    raster_preconnected ((hp i).image _ (scale_continuous h).continuousOn)⟩, hh⟩

open scoped EuclideanGeometry

def coords (p : ℝ²) : ℝ × ℝ := (p 0, p 1)

lemma coords_injective : Function.Injective coords := by
  intro p q h
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

lemma coords_continuous : Continuous coords :=
  (PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)

/-- Joint rasterization for the formal conjecture's Euclidean-space model, including empty sets. -/
theorem plane_grid_realization {ι : Type*} [Finite ι] (K : ι → Set ℝ²)
    (hc : ∀ i, IsCompact (K i)) (hp : ∀ i, IsPreconnected (K i)) :
    ∃ A : ι → Set (ℤ × ℤ),
      (∀ i, (A i).Finite ∧ (squareGrid.induce (A i)).Preconnected) ∧
      (∀ i j, Disjoint (A i) (A j) ↔ Disjoint (K i) (K j)) := by
  obtain ⟨h, h₁, h₂⟩ := (finite_grid_realization (fun i => coords '' K i)
    (fun i => (hc i).image coords_continuous)
    (fun i => (hp i).image _ coords_continuous.continuousOn)).exists
  exact ⟨_,h₁,fun i j => (h₂ i j).trans (Set.disjoint_image_iff coords_injective)⟩

end OMA.Grid652

/- Face potentials under deletion and contraction of finite directed networks. -/

open scoped BigOperators

namespace OMA.Grid652

variable {W V E J F : Type*}

noncomputable def atom (w : W) (u : W) : ℚ := by classical exact if w = u then 1 else 0

/-- Push a function of finite support forward, summing its coefficients over each fiber. -/
noncomputable def push [Fintype W] (f : W → V) : (W → ℚ) →ₗ[ℚ] (V → ℚ) where
  toFun z := ∑ w, z w • atom (f w)
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a z := by simp [Finset.smul_sum, mul_smul]

lemma push_atom [Fintype W] (f : W → V) (w : W) : push f (atom w) = atom (f w) := by
  classical
  change (∑ u, (if w = u then (1 : ℚ) else 0) • atom (f u)) = _
  simp [ite_smul]

lemma push_comp [Fintype W] [Fintype V] {U : Type*} (f : W → V) (g : V → U)
    (z : W → ℚ) : push g (push f z) = push (g ∘ f) z := by
  change push g (∑ w, z w • atom (f w)) = _
  simp only [map_sum, map_smul, push_atom]
  rfl

lemma push_id [Fintype W] (z : W → ℚ) : push id z = z := by
  classical
  ext w
  simp [push, atom]

noncomputable def net [Fintype E] (s t : E → V) : (E → ℚ) →ₗ[ℚ] (V → ℚ) :=
  push t - push s

lemma net_atom [Fintype E] (s t : E → V) (e : E) : net s t (atom e) = atom (t e) - atom (s e) := by
  simp [net, push_atom]

lemma net_push [Fintype W] [Fintype E] (s t : E → W) (π : W → V) (z : E → ℚ) :
    push π (net s t z) = net (π ∘ s) (π ∘ t) z := by simp [net, map_sub, push_comp]

lemma net_sum [Fintype E] [Fintype J] (s t : E ⊕ J → W) (z : E → ℚ) (w : J → ℚ) :
    net s t (Sum.elim z w) =
      net (s ∘ Sum.inl) (t ∘ Sum.inl) z + net (s ∘ Sum.inr) (t ∘ Sum.inr) w := by
  simp [net, push, Fintype.sum_sum_type]
  abel

/-- An exact dual means the divergence-free flows are exactly the edge differences of
    face potentials. The face on either side need not be different. -/
def ExactDual [Fintype E] (s t : E → V) (l r : E → F) : Prop :=
  ∀ z : E → ℚ, net s t z = 0 ↔ ∃ c : F → ℚ, ∀ e, z e = c (l e) - c (r e)

/-- Connectedness of a fiber is needed only to route the difference of two unit sources
    along its internal edges. The equivalence closure of edge endpoint pairs suffices. -/
lemma atom_sub_mem_range_of_joined [Fintype J] (s t : J → W) {a b : W}
    (h : Relation.EqvGen (fun x y => ∃ j, s j = x ∧ t j = y) a b) :
    atom b - atom a ∈ LinearMap.range (net s t) := by
  induction h with
  | rel a b h =>
    obtain ⟨j,rfl,rfl⟩ := h
    exact ⟨atom j,net_atom s t j⟩
  | refl a => simp
  | symm a b _ ih => simpa using (LinearMap.range (net s t)).neg_mem ih
  | trans a b c _ _ ih₁ ih₂ =>
    convert (LinearMap.range (net s t)).add_mem ih₂ ih₁ using 1
    abel

lemma mem_internal_range [Fintype J] [Fintype W] [Fintype V] (s t : J → W)
    (π : W → V) (anchor : V → W)
    (joined : ∀ w, Relation.EqvGen (fun x y => ∃ j, s j = x ∧ t j = y) (anchor (π w)) w)
    {b : W → ℚ} (hb : push π b = 0) :
    b ∈ LinearMap.range (net s t) := by
  have h₁ : (∑ w, b w • (atom w - atom (anchor (π w)))) ∈ LinearMap.range (net s t) :=
    Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (atom_sub_mem_range_of_joined s t (joined w))
  have h₂ : push (anchor ∘ π) b = 0 := by rw [← push_comp, hb, map_zero]
  simp only [smul_sub, Finset.sum_sub_distrib] at h₁
  change push id b - push (anchor ∘ π) b ∈ _ at h₁
  simpa [push_id, h₂] using h₁

/-- Contract connected internal branch sets by forgetting their edges in the dual. -/
theorem exactDual_contract [Fintype E] [Fintype J] [Fintype W] [Fintype V]
    (s t : E ⊕ J → W) (l r : E ⊕ J → F) (hD : ExactDual s t l r)
    (π : W → V) (anchor : V → W) (internal : ∀ j : J, π (s (.inr j)) = π (t (.inr j)))
    (joined : ∀ w, Relation.EqvGen
      (fun x y => ∃ j : J, s (.inr j) = x ∧ t (.inr j) = y) (anchor (π w)) w) :
    ExactDual (π ∘ s ∘ Sum.inl) (π ∘ t ∘ Sum.inl) (l ∘ Sum.inl) (r ∘ Sum.inl) := by
  have collapsed (w : J → ℚ) : push π (net (s ∘ Sum.inr) (t ∘ Sum.inr) w) = 0 := by
    rw [net_push]
    have heq : π ∘ s ∘ Sum.inr = π ∘ t ∘ Sum.inr := funext internal
    simp [heq, net]
  intro z
  constructor
  · intro hz
    obtain ⟨w,hw⟩ := mem_internal_range (s ∘ Sum.inr) (t ∘ Sum.inr) π anchor joined
      (b := -net (s ∘ Sum.inl) (t ∘ Sum.inl) z) (by rw [map_neg, net_push, hz, neg_zero])
    have hfull : net s t (Sum.elim z w) = 0 := by rw [net_sum, hw, add_neg_cancel]
    obtain ⟨c,hc⟩ := (hD _).mp hfull
    exact ⟨c,fun e => hc (.inl e)⟩
  · rintro ⟨c,hc⟩
    let w (j : J) := c (l (.inr j)) - c (r (.inr j))
    have hfull : net s t (Sum.elim z w) = 0 :=
      (hD _).mpr ⟨c,fun e => by cases e with | inl e => exact hc e | inr j => rfl⟩
    have hh := congrArg (push π) hfull
    simpa only [net_sum, map_add, collapsed, add_zero, net_push, map_zero] using hh

abbrev GridPoint := ℤ × ℤ
abbrev GridEdge := GridPoint ⊕ GridPoint

/-- Each oriented edge is indexed by its head, with horizontal edges in the left summand. -/
def gridHead : GridEdge → GridPoint := Sum.elim id id
def gridTail : GridEdge → GridPoint :=
  Sum.elim (fun p => (p.1-1,p.2)) (fun p => (p.1,p.2-1))
def faceLeft : GridEdge → GridPoint :=
  Sum.elim id (fun p => (p.1+1,p.2))
def faceRight : GridEdge → GridPoint :=
  Sum.elim (fun p => (p.1,p.2+1)) id

/-- A discrete integral on all integer coordinates, based at zero. -/
def primitive (f : ℤ → ℚ) (x : ℤ) : ℚ :=
  x.inductionOn' 0 0 (fun i _ a => a + f i) (fun i _ a => a - f (i-1))

lemma primitive_zero (f : ℤ → ℚ) : primitive f 0 = 0 := Int.inductionOn'_self

lemma primitive_succ (f : ℤ → ℚ) (x : ℤ) : primitive f (x+1) = primitive f x + f x := by
  by_cases hx : 0 ≤ x
  · exact Int.inductionOn'_add_one hx
  · have he : primitive f (x+1-1) = primitive f (x+1) - f (x+1-1) :=
      Int.inductionOn'_sub_one (by omega : x+1 ≤ (0:ℤ))
    simp only [add_sub_cancel_right] at he
    linarith

lemma grid_integral (H V : ℤ → ℤ → ℚ)
    (hdiv : ∀ i j, H (i+1) j + V i (j+1) = H i j + V i j) :
    ∃ c : GridPoint → ℚ, (∀ i j, H i j = c (i,j) - c (i,j+1)) ∧
      (∀ i j, V i j = c (i+1,j) - c (i,j)) := by
  let c (p : GridPoint) := primitive (fun i => V i p.2) p.1 - primitive (H 0) p.2
  have hv (i j : ℤ) : c (i+1,j) = c (i,j) + V i j := by simp [c, primitive_succ]; ring
  refine ⟨c,?_,fun i j => by rw [hv]; ring⟩
  intro i j
  have step (i : ℤ) :
      (H i j = c (i,j) - c (i,j+1)) ↔ (H (i+1) j = c (i+1,j) - c (i+1,j+1)) := by
    rw [hv, hv]
    constructor <;> intro hh <;> linarith [hdiv i j]
  refine Int.inductionOn' i 0 ?_ (fun n _ => (step n).mp) ?_
  · simp [c,primitive_zero,primitive_succ]
  · intro n _ ih
    apply (step (n-1)).mpr
    simpa using ih

lemma push_inj_apply [Fintype E] (f : E → W) (hf : Function.Injective f) (z : E → ℚ) (e : E) :
    push f z (f e) = z e := by
  classical
  simp [push, atom, hf.eq_iff, mul_ite]

lemma push_outside [Fintype E] (f : E → W) (z : E → ℚ) (w : W) (hw : w ∉ Set.range f) :
    push f z w = 0 := by
  classical
  have hn : ∀ e, f e ≠ w := fun e he => hw ⟨e,he⟩
  simp [push,atom,hn]

private lemma head_atom (e : GridEdge) (i j : ℤ) :
    atom (gridHead e) (i,j) = atom e (.inl (i,j)) + atom e (.inr (i,j)) := by
  classical
  cases e with
  | inl p => by_cases h : p = (i,j) <;> simp [gridHead,atom,h]
  | inr p => by_cases h : p = (i,j) <;> simp [gridHead,atom,h]

private lemma tail_atom (e : GridEdge) (i j : ℤ) :
    atom (gridTail e) (i,j) = atom e (.inl (i+1,j)) + atom e (.inr (i,j+1)) := by
  classical
  rcases e with ⟨x,y⟩ | ⟨x,y⟩ <;> simp [gridTail,atom,Prod.mk.injEq,sub_eq_iff_eq_add]

lemma grid_net_apply [Fintype E] (key : E → GridEdge) (z : E → ℚ) (i j : ℤ) :
    net (gridTail ∘ key) (gridHead ∘ key) z (i,j) =
      (push key z (.inl (i,j)) + push key z (.inr (i,j))) -
      (push key z (.inl (i+1,j)) + push key z (.inr (i,j+1))) := by
  classical
  simp [net, push, head_atom, tail_atom, mul_add, Finset.sum_add_distrib]

def missing (key : E → GridEdge) (a b : GridPoint) : Prop :=
  ∃ d ∉ Set.range key, faceLeft d = a ∧ faceRight d = b

/-- Every finite subgraph of the infinite square lattice has an exact dual. Faces are
    obtained by identifying neighboring unit squares across all omitted grid edges. -/
theorem grid_exactDual [Fintype E] (key : E → GridEdge) (inj : Function.Injective key) :
    ExactDual (gridTail ∘ key) (gridHead ∘ key)
      (Quot.mk (missing key) ∘ faceLeft ∘ key) (Quot.mk (missing key) ∘ faceRight ∘ key) := by
  classical
  intro z
  let H (i j : ℤ) := push key z (.inl (i,j))
  let V (i j : ℤ) := push key z (.inr (i,j))
  have diviff : net (gridTail ∘ key) (gridHead ∘ key) z = 0 ↔
      ∀ i j, H (i+1) j + V i (j+1) = H i j + V i j := by
    constructor
    · intro hz i j
      have he := congrFun hz (i,j)
      rw [grid_net_apply] at he
      exact (sub_eq_zero.mp he).symm
    · intro he
      funext ⟨i,j⟩
      exact (grid_net_apply key z i j).trans (sub_eq_zero.mpr (he i j).symm)
  rw [diviff]
  constructor
  · intro hdiv
    obtain ⟨c,hH,hV⟩ := grid_integral H V hdiv
    have hgrad (e : GridEdge) : push key z e = c (faceLeft e) - c (faceRight e) := by
      rcases e with ⟨i,j⟩ | ⟨i,j⟩
      · exact hH i j
      · exact hV i j
    have compat : ∀ a b, missing key a b → c a = c b := by
      rintro _ _ ⟨e,he,rfl,rfl⟩
      exact sub_eq_zero.mp ((hgrad e).symm.trans (push_outside key z e he))
    exact ⟨Quot.lift c compat,fun e => (push_inj_apply key inj z e).symm.trans (hgrad (key e))⟩
  · rintro ⟨c,hc⟩
    let q := Quot.mk (missing key)
    have he (d : GridEdge) : push key z d = c (q (faceLeft d)) - c (q (faceRight d)) := by
      by_cases hd : d ∈ Set.range key
      · obtain ⟨e,rfl⟩ := hd
        exact (push_inj_apply key inj z e).trans (hc e)
      · have hq : q (faceLeft d) = q (faceRight d) := Quot.sound ⟨d,hd,rfl,rfl⟩
        simp [hq, push_outside key z d hd]
    intro i j
    dsimp only [H,V]
    rw [he,he,he,he]
    simp [faceLeft,faceRight]

end OMA.Grid652

/- A linear-algebraic Euler bound from the two faces on either side of an edge.
    Neither facial walks nor a choice of spanning trees are required. -/

open Set Matrix Module
open scoped BigOperators

namespace OMA.Grid652

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
variable {k : Type*} [Field k]

omit [Fintype V] in
/-- A nonzero circulation on a finite simple graph uses at least three edges. Both the
    ordinary oriented incidence matrix and the unsigned matrix over ZMod 2 satisfy this. -/
lemma circulation_support_card [DecidableEq k] (edge : E → Finset V)
    (two : ∀ e, (edge e).card = 2) (simple : Function.Injective edge)
    (M : Matrix V E k) (suppM : ∀ v e, M v e ≠ 0 ↔ v ∈ edge e)
    {z : E → k} (hne : z ≠ 0) (hcycle : M.mulVec z = 0) :
    3 ≤ (Finset.univ.filter fun e => z e ≠ 0).card := by
  classical
  let S := Finset.univ.filter fun e => z e ≠ 0
  have hs {e : E} : e ∈ S ↔ z e ≠ 0 := by simp [S]
  have another {e : E} (he : e ∈ S) {v : V} (hv : v ∈ edge e) :
      ∃ f ∈ S.erase e, v ∈ edge f := by
    by_contra! no
    have eq : (M.mulVec z) v = M v e * z e := by
      apply Finset.sum_eq_single e
      · intro f _ hfe
        by_cases hf : f ∈ S
        · have hvf := no f (Finset.mem_erase.mpr ⟨hfe,hf⟩)
          have hM : M v f = 0 := not_ne_iff.mp (fun hp => hvf ((suppM v f).mp hp))
          simp [hM]
        · have hz : z f = 0 := by simpa [S] using hf
          simp [hz]
      · simp
    have hzero : (M.mulVec z) v = 0 := congrFun hcycle v
    exact (mul_ne_zero ((suppM v e).mpr hv) (hs.mp he)) (eq.symm.trans hzero)
  by_contra! hcard
  have hz : ∃ e, z e ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨e,he⟩ := hz
  have hem := hs.mpr he
  have hone : (S.erase e).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hem]
    change S.card < 3 at hcard
    omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by rw [two]; decide : 0 < (edge e).card)
  obtain ⟨f,hf,_⟩ := another hem hv
  have sub : edge e ⊆ edge f := by
    intro w hw
    obtain ⟨g,hg,hwg⟩ := another hem hw
    exact (Finset.card_le_one.mp hone g hg f hf) ▸ hwg
  have heq : e = f := simple (Finset.eq_of_subset_of_card_le sub (by rw [two,two]))
  exact (Finset.mem_erase.mp hf).1 heq.symm

/-- Boundary of one dual face. Its value on a primal edge is determined by the two
    adjacent faces, which may coincide. -/
noncomputable def faceBoundary (l r : E → F) (f : F) (e : E) : k := by
  classical exact (if l e = f then 1 else 0) - (if r e = f then 1 else 0)

/-- Euler's weak edge bound for graphs whose cycle space is generated by edge differences
    of face potentials and whose individual face boundaries have zero divergence. -/
theorem euler_of_face_potentials (edge : E → Finset V) (two : ∀ e, (edge e).card = 2)
    (simple : Function.Injective edge) (M : Matrix V E k) (suppM : ∀ v e, M v e ≠ 0 ↔ v ∈ edge e)
    (l r : E → F) (hface : ∀ f, M.mulVec (faceBoundary l r f) = 0)
    (hfill : ∀ z : E → k, M.mulVec z = 0 → ∃ c : F → k, ∀ e, z e = c (l e) - c (r e)) :
    Fintype.card E ≤ 3 * Fintype.card V := by
  classical
  let B := faceBoundary (k := k) l r
  let A : Finset F := Finset.univ.filter fun f => B f ≠ 0
  have doubleCount : A.card • (3 : ℕ) ≤ (Finset.univ : Finset E).card • 2 := by
    apply Finset.card_nsmul_le_card_nsmul (fun f e => B f e ≠ 0)
    · intro f hf
      exact circulation_support_card edge two simple M suppM
        (Finset.mem_filter.mp hf).2 (hface f)
    · intro e _
      apply le_trans (Finset.card_le_card (t := {l e,r e}) ?_) Finset.card_le_two
      intro f hf
      by_contra! hn
      have hz := (Finset.mem_filter.mp hf).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact hz (by simp [B, faceBoundary, Ne.symm hn.1, Ne.symm hn.2])
  let column (f : A) := B f.val
  have hspan : LinearMap.ker M.mulVecLin ≤ Submodule.span k (Set.range column) := by
    intro z hz
    obtain ⟨c,hc⟩ := hfill z (by exact hz)
    have hcomb : z = ∑ f : F, c f • B f := by
      ext e
      rw [hc]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, B, faceBoundary,
        mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
      simp
    rw [hcomb]
    apply Submodule.sum_mem
    intro f _
    by_cases hf : f ∈ A
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨f,hf⟩,rfl⟩)
    · have hzero : B f = 0 := by simpa [A] using hf
      simp [hzero]
  have hker := (Submodule.finrank_mono hspan).trans (finrank_range_le_card (R := k) column)
  have hrange := (LinearMap.range M.mulVecLin).finrank_le
  have htotal := M.mulVecLin.finrank_range_add_finrank_ker
  simp only [finrank_pi, Fintype.card_coe] at hker hrange htotal
  have hcount : A.card * 3 ≤ Fintype.card E * 2 := by simpa using doubleCount
  omega

end OMA.Grid652

/- Every simple graph represented by disjoint connected branch sets in a finite square-grid
    subgraph has at most three times as many edges as vertices. -/

open Set Matrix Module

namespace OMA.Grid652

variable {W V E J F : Type*}

lemma exactDual_bound [DecidableEq V] [Fintype V] [Fintype E] (s t : E → V)
    (different : ∀ e, s e ≠ t e)
    (simple : Function.Injective (fun e => ({s e,t e} : Finset V)))
    (l r : E → F) (hD : ExactDual s t l r) :
    Fintype.card E ≤ 3 * Fintype.card V := by
  classical
  let D := Finset.univ.image l ∪ Finset.univ.image r
  let L (e : E) : D := ⟨l e,Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  let R (e : E) : D := ⟨r e,Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  let M (v : V) (e : E) := atom (t e) v - atom (s e) v
  have eq (z : E → ℚ) : Matrix.mulVec M z = net s t z := by
    ext v
    simp [Matrix.mulVec,dotProduct,M,net,push,mul_comm,mul_sub,Finset.sum_sub_distrib]
  apply euler_of_face_potentials (fun e => ({s e,t e} : Finset V)) (fun e => by simp [different e])
    simple M _ L R
  · intro f
    rw [eq]
    apply (hD _).mpr
    refine ⟨fun p => atom p f.val,fun e => ?_⟩
    simp only [faceBoundary,atom]
    have h₁ : (L e = f) ↔ l e = f.val := Subtype.ext_iff
    have h₂ : (R e = f) ↔ r e = f.val := Subtype.ext_iff
    simp [h₁,h₂]
  · intro z hz
    obtain ⟨c,hc⟩ := (hD _).mp ((eq z).symm.trans hz)
    exact ⟨fun p => c p.val,hc⟩
  · intro v e
    by_cases h : s e = v
    · subst v
      simp [M,atom,(different e).symm]
    · by_cases h' : t e = v
      · subst v
        simp [M,atom,h]
      · simp [M,atom,h,h',Ne.symm h,Ne.symm h']

/-- Extending a finite network along an injective vertex map leaves its cycle space unchanged. -/
lemma injective_net [Fintype E] [Fintype W] (s t : E → W) (p : W → V)
    (hp : Function.Injective p) (z : E → ℚ) :
    net (p ∘ s) (p ∘ t) z = 0 ↔ net s t z = 0 := by
  rw [← net_push]
  refine ⟨fun h => funext fun w => ?_,fun h => by simp [h]⟩
  exact (push_inj_apply p hp _ w).symm.trans (congrFun h (p w))

/-- Exact planar edge bound for any simple grid minor: the finite network has one
    extra edge per desired graph edge and arbitrary connected internal branch edges. -/
theorem euler_grid_minor [DecidableEq V] [Fintype E] [Fintype J] [Fintype W] [Fintype V]
    (s t : E ⊕ J → W) (p : W → GridPoint) (hp : Function.Injective p)
    (key : E ⊕ J → GridEdge) (inj : Function.Injective key)
    (tail : gridTail ∘ key = p ∘ s) (head : gridHead ∘ key = p ∘ t)
    (π : W → V) (anchor : V → W)
    (internal : ∀ j : J, π (s (.inr j)) = π (t (.inr j)))
    (joined : ∀ w, Relation.EqvGen
      (fun x y => ∃ j : J, s (.inr j) = x ∧ t (.inr j) = y) (anchor (π w)) w)
    (different : ∀ e : E, π (s (.inl e)) ≠ π (t (.inl e)))
    (simple : Function.Injective (fun e : E => ({π (s (.inl e)),π (t (.inl e))} : Finset V))) :
    Fintype.card E ≤ 3 * Fintype.card V := by
  let l := Quot.mk (missing key) ∘ faceLeft ∘ key
  let r := Quot.mk (missing key) ∘ faceRight ∘ key
  have hD : ExactDual s t l r := by
    intro z
    have hD := grid_exactDual key inj z
    rw [tail,head,injective_net s t p hp] at hD
    exact hD
  exact exactDual_bound _ _ different simple _ _ (exactDual_contract s t l r hD π anchor internal joined)

end OMA.Grid652

/- Turn a family of disjoint vertex patches and disjoint edge connectors into a grid minor. -/

open Set

namespace OMA.Grid652

variable {X V E : Type*}

/-- Follow a walk until it first touches the target, retaining its connected prefix. -/
lemma before_target (G : SimpleGraph X) {C T : Set X} {a b : C}
    (p : (G.induce C).Walk a b) (ha : a.val ∉ T) (hb : b.val ∈ T) :
    ∃ D : Set X, D ⊆ C ∧ a.val ∈ D ∧ Disjoint D T ∧ (G.induce D).Preconnected ∧
      ∃ x ∈ D, ∃ y ∈ T, G.Adj x y := by
  classical
  induction p with
  | nil => exact (ha hb).elim
  | @cons a u b au p ih =>
    by_cases hu : u.val ∈ T
    · refine ⟨{a.val},Set.singleton_subset_iff.mpr a.property,rfl,?_,?_,a.val,rfl,u.val,hu,au⟩
      · simpa using ha
      · intro x y
        have he : x = y := Subtype.ext (x.property.trans y.property.symm)
        rw [he]
    · obtain ⟨D,hDC,huD,hd,hc,tail⟩ := ih hu hb
      let S : Set X := {a.val,u.val}
      have aS : a.val ∈ S := by simp [S]
      have uS : u.val ∈ S := by simp [S]
      refine ⟨S ∪ D,Set.union_subset ?_ hDC, Or.inl aS,disjoint_union_left.mpr ⟨?_,hd⟩,?_,?_⟩
      · intro x hx
        rcases hx with rfl | h
        · exact a.property
        · exact h ▸ u.property
      · intro I hS hT x hx
        rcases hS hx with he | he
        · exact ha (he ▸ hT hx)
        · exact hu (he ▸ hT hx)
      · exact (G.induce_union_connected (G.induce_pair_connected_of_adj au).preconnected hc
          ⟨u.val,uS,huD⟩).preconnected
      · obtain ⟨x,hx,y,hy,hxy⟩ := tail
        exact ⟨x,Or.inr hx,y,hy,hxy⟩

lemma patches_reach {G : SimpleGraph X} {A B : Set X} (h : A ⊆ B)
    {x y : A} (p : (G.induce A).Reachable x y) :
    (G.induce B).Reachable ⟨x.val,h x.property⟩ ⟨y.val,h y.property⟩ := by
  exact p.map (⟨Set.inclusion h,fun {a b} ha => ha⟩ : G.induce A →g G.induce B)

/-- A bipartite incidence model whose connector patches meet only their two prescribed
    end patches can be refined to disjoint connected branch sets with a single adjacency
    for each edge. -/
theorem shrink_connectors [Finite E] (G : SimpleGraph X) (s t : E → V)
    (hne : ∀ e, s e ≠ t e) (B : V → Set X) (C : E → Set X)
    (Bfin : ∀ v, (B v).Finite) (Cfin : ∀ e, (C e).Finite)
    (Bne : ∀ v, (B v).Nonempty) (Bconn : ∀ v, (G.induce (B v)).Preconnected)
    (Cconn : ∀ e, (G.induce (C e)).Preconnected)
    (BB : ∀ v w, v ≠ w → Disjoint (B v) (B w)) (CC : ∀ e f, e ≠ f → Disjoint (C e) (C f))
    (touch : ∀ e v, ¬Disjoint (C e) (B v) ↔ s e = v ∨ t e = v) :
    ∃ R : V → Set X, (∀ v, (R v).Finite ∧ (R v).Nonempty ∧ (G.induce (R v)).Preconnected) ∧
      (∀ v w, v ≠ w → Disjoint (R v) (R w)) ∧
      ∀ e, ∃ x ∈ R (s e), ∃ y ∈ R (t e), G.Adj x y := by
  classical
  have expandBranch (e : E) : ∃ D : Set X, D ⊆ C e ∧ (D ∩ B (s e)).Nonempty ∧
      Disjoint D (B (t e)) ∧ (G.induce D).Preconnected ∧ ∃ x ∈ D, ∃ y ∈ B (t e), G.Adj x y := by
    obtain ⟨x,hx,hxs⟩ := Set.not_disjoint_iff.mp ((touch e (s e)).mpr (Or.inl rfl))
    obtain ⟨y,hy,hyt⟩ := Set.not_disjoint_iff.mp ((touch e (t e)).mpr (Or.inr rfl))
    have hxt := Set.disjoint_left.mp (BB _ _ (hne e)) hxs
    obtain ⟨p⟩ := Cconn e ⟨x,hx⟩ ⟨y,hy⟩
    obtain ⟨D,hDC,hxD,hdt,hD,htouch⟩ := before_target G p hxt hyt
    exact ⟨D,hDC,⟨x,hxD,hxs⟩,hdt,hD,htouch⟩
  choose D sub inter avoid conn bridge using expandBranch
  let R (v : V) := B v ∪ ⋃ e : {e // s e = v}, D e.val
  have Bsub (v : V) : B v ⊆ R v := Set.subset_union_left
  have Dsub (e : E) : D e ⊆ R (s e) := fun x hx => Or.inr (Set.mem_iUnion.mpr ⟨⟨e,rfl⟩,hx⟩)
  have avoid' (e : E) (v : V) (h : s e ≠ v) : Disjoint (D e) (B v) := by
    by_cases ht : t e = v
    · exact ht ▸ avoid e
    · apply Disjoint.mono_left (sub e)
      by_contra! hh
      exact ((touch e v).mp hh).elim h ht
  refine ⟨R,?_,?_,?_⟩
  · intro v
    refine ⟨(Bfin v).union (Set.finite_iUnion fun e => (Cfin e.val).subset (sub e.val)),
      (Bne v).mono (Bsub v),?_⟩
    obtain ⟨a,ha⟩ := Bne v
    have reaches (p : R v) : (G.induce (R v)).Reachable ⟨a,Bsub v ha⟩ p := by
      rcases p with ⟨p,hp | hp⟩
      · exact patches_reach (Bsub v) (Bconn v ⟨a,ha⟩ ⟨p,hp⟩)
      · obtain ⟨⟨e,rfl⟩,he⟩ := Set.mem_iUnion.mp hp
        obtain ⟨d,hd,hb⟩ := inter e
        exact (patches_reach (Bsub _) (Bconn _ ⟨a,ha⟩ ⟨d,hb⟩)).trans
          (patches_reach (Dsub e) (conn e ⟨d,hd⟩ ⟨p,he⟩))
    exact fun p q => (reaches p).symm.trans (reaches q)
  · intro v w hvw
    apply Set.disjoint_left.mpr
    rintro x (hx | hx) (hy | hy)
    · exact Set.disjoint_left.mp (BB _ _ hvw) hx hy
    · obtain ⟨⟨e,he⟩,hy'⟩ := Set.mem_iUnion.mp hy
      exact Set.disjoint_left.mp (avoid' e v (he ▸ hvw.symm)) hy' hx
    · obtain ⟨⟨e,he⟩,hx'⟩ := Set.mem_iUnion.mp hx
      exact Set.disjoint_left.mp (avoid' e w (he ▸ hvw)) hx' hy
    · obtain ⟨⟨e,he⟩,hx'⟩ := Set.mem_iUnion.mp hx
      obtain ⟨⟨f,hf⟩,hy'⟩ := Set.mem_iUnion.mp hy
      have hef : e ≠ f := fun h => hvw (he.symm.trans ((congrArg s h).trans hf))
      exact Set.disjoint_left.mp (CC _ _ hef) (sub _ hx') (sub _ hy')
  · intro e
    obtain ⟨x,hx,y,hy,h⟩ := bridge e
    exact ⟨x,Dsub e hx,y,Bsub _ hy,h⟩

/-- An undirected grid adjacency has a canonical horizontal or vertical orientation. -/
lemma grid_arrow {x y : GridPoint} (h : squareGrid.Adj x y) :
    (∃ d, gridTail d = x ∧ gridHead d = y) ∨ (∃ d, gridTail d = y ∧ gridHead d = x) := by
  obtain ⟨i,j⟩ := x
  obtain ⟨k,m⟩ := y
  rcases h with ⟨h,hd⟩ | ⟨h,hd⟩
  · change i = k at h
    subst k
    change |j - m| = 1 at hd
    rcases abs_choice (j-m) with hab | hab
    · exact Or.inr ⟨.inr (i,j),Prod.ext rfl (by dsimp [gridTail]; omega),rfl⟩
    · exact Or.inl ⟨.inr (i,m),Prod.ext rfl (by dsimp [gridTail]; omega),rfl⟩
  · change j = m at h
    subst m
    change |i - k| = 1 at hd
    rcases abs_choice (i-k) with hab | hab
    · exact Or.inr ⟨.inl (i,j),Prod.ext (by dsimp [gridTail]; omega) rfl,rfl⟩
    · exact Or.inl ⟨.inl (k,j),Prod.ext (by dsimp [gridTail]; omega) rfl,rfl⟩

/-- Construct the finite grid minor from the branch-set formulation. The orientation of
    each selected bridge follows the canonical orientation of its lattice edge. -/
theorem grid_branch_bound [DecidableEq V] [Fintype V] [Fintype E] (s t : E → V)
    (hne : ∀ e, s e ≠ t e) (simple : Function.Injective (fun e => ({s e,t e} : Finset V)))
    (R : V → Set GridPoint)
    (Rprop : ∀ v, (R v).Finite ∧ (R v).Nonempty ∧ (squareGrid.induce (R v)).Preconnected)
    (Rdis : ∀ v w, v ≠ w → Disjoint (R v) (R w))
    (bridge : ∀ e, ∃ x ∈ R (s e), ∃ y ∈ R (t e), squareGrid.Adj x y) :
    Fintype.card E ≤ 3 * Fintype.card V := by
  classical
  let (v : V) : Fintype (R v) := (Rprop v).1.fintype
  let W := (v : V) × R v
  let pos (w : W) : GridPoint := w.2.val
  have posinj : Function.Injective pos := by
    rintro ⟨v,x⟩ ⟨w,y⟩ he
    have hvw : v = w := by
      by_contra h
      exact Set.disjoint_left.mp (Rdis _ _ h) x.property ((show x.val = y.val from he) ▸ y.property)
    subst w
    exact congrArg (Sigma.mk v) (Subtype.ext he)
  have chooseBridge (e : E) : ∃ (a b : W) (d : GridEdge),
      (a.1 = s e ∧ b.1 = t e ∨ a.1 = t e ∧ b.1 = s e) ∧
      gridTail d = pos a ∧ gridHead d = pos b := by
    obtain ⟨x,hx,y,hy,hxy⟩ := bridge e
    rcases grid_arrow hxy with ⟨d,hd1,hd2⟩ | ⟨d,hd1,hd2⟩
    · exact ⟨⟨_,x,hx⟩,⟨_,y,hy⟩,d,Or.inl ⟨rfl,rfl⟩,hd1,hd2⟩
    · exact ⟨⟨_,y,hy⟩,⟨_,x,hx⟩,d,Or.inr ⟨rfl,rfl⟩,hd1,hd2⟩
  choose a b d owners tail head using chooseBridge
  have pairEq (e : E) : ({(a e).1,(b e).1} : Finset V) = {s e,t e} := by
    rcases owners e with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · simp [ha,hb]
    · rw [ha,hb,Finset.pair_comm]
  have distinct (e : E) : (a e).1 ≠ (b e).1 := by
    rcases owners e with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · simpa [ha,hb] using hne e
    · simpa [ha,hb] using (hne e).symm
  let J := {p : W × W // p.1.1 = p.2.1 ∧ ∃ k, gridTail k = pos p.1 ∧ gridHead k = pos p.2}
  have hJ (j : J) := j.property.2
  choose d' jt jh using hJ
  let src : E ⊕ J → W := Sum.elim a (fun j => j.val.1)
  let dst : E ⊕ J → W := Sum.elim b (fun j => j.val.2)
  let key : E ⊕ J → GridEdge := Sum.elim d d'
  have T (k : E ⊕ J) : gridTail (key k) = pos (src k) := by
    rcases k with e | j
    · exact tail e
    · exact jt j
  have H (k : E ⊕ J) : gridHead (key k) = pos (dst k) := by
    rcases k with e | j
    · exact head e
    · exact jh j
  have inj : Function.Injective key := by
    intro k k' he
    have hs := posinj ((T k).symm.trans ((congrArg gridTail he).trans (T k')))
    have ht := posinj ((H k).symm.trans ((congrArg gridHead he).trans (H k')))
    rcases k with e | j <;> rcases k' with f | i
    · apply congrArg Sum.inl
      apply simple
      exact (pairEq e).symm.trans ((congrArg₂ (fun x y : W => ({x.1,y.1} : Finset V)) hs ht).trans
        (pairEq f))
    · exfalso
      exact distinct e ((congrArg Sigma.fst hs).trans (i.property.1.trans (congrArg Sigma.fst ht).symm))
    · exfalso
      exact distinct f ((congrArg Sigma.fst hs).symm.trans (j.property.1.trans (congrArg Sigma.fst ht)))
    · exact congrArg Sum.inr (Subtype.ext (Prod.ext hs ht))
  let anchor (v : V) : W := ⟨v, Classical.choose (Rprop v).2.1, Classical.choose_spec (Rprop v).2.1⟩
  let rel (x y : W) := ∃ j : J, src (.inr j) = x ∧ dst (.inr j) = y
  have step {v : V} {x y : R v} (adj : (squareGrid.induce (R v)).Adj x y) :
      Relation.EqvGen rel (⟨v,x⟩ : W) ⟨v,y⟩ := by
    rcases grid_arrow adj with h | h
    · exact .rel _ _ ⟨⟨(⟨v,x⟩,⟨v,y⟩),rfl,h⟩,rfl,rfl⟩
    · exact .symm _ _ (.rel _ _ ⟨⟨(⟨v,y⟩,⟨v,x⟩),rfl,h⟩,rfl,rfl⟩)
  have joins {v : V} {x y : R v} (p : (squareGrid.induce (R v)).Walk x y) :
      Relation.EqvGen rel (⟨v,x⟩ : W) ⟨v,y⟩ := by
    induction p with
    | nil => exact .refl _
    | cons adj _ ih => exact .trans _ _ _ (step adj) ih
  apply euler_grid_minor src dst pos posinj key inj (funext T) (funext H) Sigma.fst anchor
    (fun j => j.property.1) _ distinct
  · intro e f he
    exact simple ((pairEq e).symm.trans (he.trans (pairEq f)))
  · rintro ⟨v,w⟩
    obtain ⟨p⟩ := (Rprop v).2.2 (anchor v).2 w
    exact joins p

open scoped EuclideanGeometry

/-- The Euler edge bound directly in terms of disjoint compact connected Euclidean patches
    and disjoint compact connected edge corridors with the prescribed incidence relation. -/
theorem grid_patch_bound [DecidableEq V] [Fintype V] [Fintype E] (s t : E → V)
    (hne : ∀ e, s e ≠ t e) (simple : Function.Injective (fun e => ({s e,t e} : Finset V)))
    (B : V → Set ℝ²) (C : E → Set ℝ²)
    (Bprop : ∀ v, (B v).Nonempty ∧ IsCompact (B v) ∧ IsPreconnected (B v))
    (Cprop : ∀ e, IsCompact (C e) ∧ IsPreconnected (C e))
    (BB : ∀ v w, v ≠ w → Disjoint (B v) (B w)) (CC : ∀ e f, e ≠ f → Disjoint (C e) (C f))
    (touch : ∀ e v, ¬Disjoint (C e) (B v) ↔ s e = v ∨ t e = v) :
    Fintype.card E ≤ 3 * Fintype.card V := by
  let K : V ⊕ E → Set ℝ² := Sum.elim B C
  obtain ⟨A,info,dis⟩ := plane_grid_realization K
    (fun i => by cases i with | inl v => exact (Bprop v).2.1 | inr e => exact (Cprop e).1)
    (fun i => by cases i with | inl v => exact (Bprop v).2.2 | inr e => exact (Cprop e).2)
  have nonempty (v : V) : (A (.inl v)).Nonempty := by
    by_contra! hn
    have hD := (dis (.inl v) (.inl v)).mp (by simp [hn])
    exact (Bprop v).1.ne_empty (disjoint_self.mp hD)
  obtain ⟨R,hR,hdis,hbridge⟩ := shrink_connectors squareGrid s t hne (A ∘ Sum.inl) (A ∘ Sum.inr)
    (fun v => (info (.inl v)).1) (fun e => (info (.inr e)).1) nonempty
    (fun v => (info (.inl v)).2) (fun e => (info (.inr e)).2)
    (fun v w h => (dis _ _).mpr (BB v w h)) (fun e f h => (dis _ _).mpr (CC e f h))
    (fun e v => (not_congr (dis (.inr e) (.inl v))).trans (touch e v))
  exact grid_branch_bound s t hne simple R hR hdis hbridge

end OMA.Grid652

/- Splitting a finite plane drawing into disjoint vertex stars and the
middle thirds of its arcs, with exactly the original incidence relation. -/
namespace OMA.Grid652
open Set
open scoped EuclideanGeometry Classical

private noncomputable def loCut : unitInterval := ⟨1/3, by constructor <;> norm_num⟩
private noncomputable def hiCut : unitInterval := ⟨2/3, by constructor <;> norm_num⟩

private lemma cuts : (0 : unitInterval) < loCut ∧ loCut < hiCut ∧ hiCut < 1 := by
  change (0:ℝ) < 1/3 ∧ (1:ℝ)/3 < 2/3 ∧ (2:ℝ)/3 < 1
  norm_num

private structure DrawArc (Q : Finset ℝ²) where
  src : Q
  dst : Q
  path : Path (src : ℝ²) (dst : ℝ²)
  inj : Function.Injective path
  vertex : ∀ (v : Q), (v : ℝ²) ∈ range path → v = src ∨ v = dst

private def DrawArc.tip {Q} (d : DrawArc Q) : Bool → Q
  | false => d.src
  | true => d.dst

private def outerTimes : Bool → Set unitInterval
  | false => Icc 0 loCut
  | true => Icc hiCut 1

private def DrawArc.outer {Q} (d : DrawArc Q) (b : Bool) : Set ℝ² :=
  d.path '' outerTimes b

private def DrawArc.middle {Q} (d : DrawArc Q) : Set ℝ² :=
  d.path '' Icc loCut hiCut

private lemma DrawArc.outer_props {Q} (d : DrawArc Q) (b : Bool) :
    (d.tip b : ℝ²) ∈ d.outer b ∧ IsCompact (d.outer b) ∧ IsPreconnected (d.outer b) := by
  cases b
  · exact ⟨⟨0, ⟨le_rfl, cuts.1.le⟩, d.path.source⟩, isCompact_Icc.image d.path.continuous,
      isPreconnected_Icc.image _ d.path.continuous.continuousOn⟩
  · exact ⟨⟨1, ⟨cuts.2.2.le, le_rfl⟩, d.path.target⟩, isCompact_Icc.image d.path.continuous,
      isPreconnected_Icc.image _ d.path.continuous.continuousOn⟩

private lemma DrawArc.outer_vertex {Q} (d : DrawArc Q) (b : Bool) (v : Q)
    (h : (v : ℝ²) ∈ d.outer b) : v = d.tip b := by
  obtain ⟨t, ht, hv⟩ := h
  rcases d.vertex v ⟨t, hv⟩ with hx | hy
  · cases b
    · exact hx
    · have he : t = 0 := d.inj (hv.trans ((congrArg Subtype.val hx).trans d.path.source.symm))
      have hle : hiCut ≤ 0 := he ▸ ht.1
      exact ((cuts.1.trans cuts.2.1).not_ge hle).elim
  · cases b
    · have he : t = 1 := d.inj (hv.trans ((congrArg Subtype.val hy).trans d.path.target.symm))
      have hle : 1 ≤ loCut := he ▸ ht.2
      exact ((cuts.2.1.trans cuts.2.2).not_ge hle).elim
    · exact hy

private lemma DrawArc.middle_avoids {Q} (d : DrawArc Q) (v : Q) :
    (v : ℝ²) ∉ d.middle := by
  rintro ⟨t, ht, hv⟩
  rcases d.vertex v ⟨t, hv⟩ with hx | hy
  · have he : t = 0 := d.inj (hv.trans ((congrArg Subtype.val hx).trans d.path.source.symm))
    exact cuts.1.not_ge (he ▸ ht.1)
  · have he : t = 1 := d.inj (hv.trans ((congrArg Subtype.val hy).trans d.path.target.symm))
    exact cuts.2.2.not_ge (he ▸ ht.2)

private lemma DrawArc.side_unique {Q} (d : DrawArc Q) {b c : Bool} {z : ℝ²}
    (hb : z ∈ d.outer b) (hc : z ∈ d.outer c) : b = c := by
  obtain ⟨t, ht, rfl⟩ := hb
  obtain ⟨u, hu, he⟩ := hc
  have := d.inj he
  subst u
  cases b <;> cases c
  · rfl
  · exact (cuts.2.1.not_ge (le_trans hu.1 ht.2)).elim
  · exact (cuts.2.1.not_ge (le_trans ht.1 hu.2)).elim
  · rfl

private lemma DrawArc.middle_meets {Q} (d : DrawArc Q) (b : Bool) :
    (d.middle ∩ d.outer b).Nonempty := by
  cases b
  · exact ⟨d.path loCut, ⟨loCut, ⟨le_rfl, cuts.2.1.le⟩, rfl⟩,
      ⟨loCut, ⟨cuts.1.le, le_rfl⟩, rfl⟩⟩
  · exact ⟨d.path hiCut, ⟨hiCut, ⟨cuts.2.1.le, le_rfl⟩, rfl⟩,
      ⟨hiCut, ⟨le_rfl, cuts.2.2.le⟩, rfl⟩⟩

/-- Each branch set consists of its vertex and the adjacent outer thirds. Each
connector is a middle third. The compact pieces can then be rasterized jointly. -/
theorem split_drawing (Q : Finset ℝ²) (S : Finset Q) (E : Finset ℕ)
    (edge : ℕ → Finset Q) (curve : ℕ → Set ℝ²)
    (hd : ∀ i ∈ E, ∃ x y : Q, x ≠ y ∧ edge i = {x,y} ∧
      ∃ γ : Path (x : ℝ²) (y : ℝ²), Function.Injective γ ∧ curve i = range γ ∧
        ∀ v : Q, (v : ℝ²) ∈ curve i → v ∈ edge i)
    (hcross : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → curve i ∩ curve j ⊆
      Subtype.val '' ((edge i ∩ edge j : Finset Q) : Set Q)) :
    ∃ (B : S → Set ℝ²) (C : E → Set ℝ²),
      (∀ v, (B v).Nonempty ∧ IsCompact (B v) ∧ IsPreconnected (B v)) ∧
      (∀ e, IsCompact (C e) ∧ IsPreconnected (C e)) ∧
      (∀ v w, v ≠ w → Disjoint (B v) (B w)) ∧
      (∀ e f, e ≠ f → Disjoint (C e) (C f)) ∧
      (∀ e v, ¬ Disjoint (C e) (B v) ↔ v.val ∈ edge e.val) := by
  classical
  have arcs (e : E) : ∃ d : DrawArc Q, edge e.val = {d.src,d.dst} ∧
      curve e.val = range d.path := by
    obtain ⟨x,y,_,hed,γ,hi,hγ,hv⟩ := hd e e.2
    refine ⟨⟨x,y,γ,hi,fun v h => ?_⟩, hed, hγ⟩
    simpa only [hed, Finset.mem_insert, Finset.mem_singleton] using hv v (hγ ▸ h)
  choose d ends full using arcs
  have crossing {e f : E} (hef : e ≠ f) {z : ℝ²} (he : z ∈ range (d e).path)
      (hf : z ∈ range (d f).path) : ∃ v : Q, (v : ℝ²) = z := by
    have h := hcross e e.2 f f.2 (fun h => hef (Subtype.ext h))
      ⟨(full e).symm ▸ he, (full f).symm ▸ hf⟩
    exact ⟨h.choose,h.choose_spec.2⟩
  let tips (v : S) := {p : E × Bool // (d p.1).tip p.2 = v.val}
  let part (v : S) : Option (tips v) → Set ℝ²
    | none => {(v.val : ℝ²)}
    | some p => (d p.val.1).outer p.val.2
  let B (v : S) := ⋃ k, part v k
  have piece (v : S) (k : Option (tips v)) :
      (v.val : ℝ²) ∈ part v k ∧ IsCompact (part v k) ∧ IsPreconnected (part v k) := by
    cases k with
    | none => exact ⟨mem_singleton _, isCompact_singleton, isPreconnected_singleton⟩
    | some p => simpa only [part, ← p.property] using (d p.val.1).outer_props p.val.2
  have memB {v : S} {z : ℝ²} (h : z ∈ B v) :
      z = (v.val : ℝ²) ∨ ∃ e b, (d e).tip b = v.val ∧ z ∈ (d e).outer b := by
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    cases k with
    | none => exact Or.inl hk
    | some p => exact Or.inr ⟨_,_,p.property,hk⟩
  have vertexB {v : S} (x : Q) (h : (x : ℝ²) ∈ B v) : x = v.val := by
    rcases memB h with hx | ⟨e,b,ht,hx⟩
    · exact Subtype.ext hx
    · exact ((d e).outer_vertex b x hx).trans ht
  have wholeOuter {e : E} {b z} (h : z ∈ (d e).outer b) : z ∈ range (d e).path :=
    ⟨h.choose, h.choose_spec.2⟩
  have wholeMiddle {e : E} {z} (h : z ∈ (d e).middle) : z ∈ range (d e).path :=
    ⟨h.choose, h.choose_spec.2⟩
  refine ⟨B,fun e => (d e).middle, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    exact ⟨⟨_,mem_iUnion.mpr ⟨none,(piece v none).1⟩⟩,
      isCompact_iUnion (fun k => (piece v k).2.1),
      isPreconnected_iUnion ⟨_,mem_iInter.mpr (fun k => (piece v k).1)⟩
        (fun k => (piece v k).2.2)⟩
  · exact fun e => ⟨isCompact_Icc.image (d e).path.continuous,
      isPreconnected_Icc.image _ (d e).path.continuous.continuousOn⟩
  · intro v w hne
    apply disjoint_left.mpr
    intro z hv hw
    apply hne
    apply Subtype.ext
    rcases memB hv with rfl | ⟨e,b,ht,he⟩
    · exact vertexB _ hw
    rcases memB hw with rfl | ⟨f,c,hu,hf⟩
    · exact (vertexB _ hv).symm
    by_cases h : e = f
    · subst f
      rw [← ht, ← hu, (d e).side_unique he hf]
    · obtain ⟨x,rfl⟩ := crossing h (wholeOuter he) (wholeOuter hf)
      exact (vertexB x hv).symm.trans (vertexB x hw)
  · intro e f hne
    apply disjoint_left.mpr
    intro z he hf
    obtain ⟨x,rfl⟩ := crossing hne (wholeMiddle he) (wholeMiddle hf)
    exact (d e).middle_avoids x he
  · intro e v
    constructor
    · intro hn
      obtain ⟨z, he, hv⟩ := not_disjoint_iff.mp hn
      rcases memB hv with rfl | ⟨f,b,ht,hf⟩
      · exact ((d e).middle_avoids _ he).elim
      by_cases h : e = f
      · subst f
        rw [ends, ← ht]
        cases b <;> simp [DrawArc.tip]
      · obtain ⟨x,rfl⟩ := crossing h (wholeMiddle he) (wholeOuter hf)
        exact ((d e).middle_avoids x he).elim
    · intro hv
      have side : ∃ b, (d e).tip b = v.val := by
        rw [ends, Finset.mem_insert, Finset.mem_singleton] at hv
        exact hv.elim (fun h => ⟨false,h.symm⟩) (fun h => ⟨true,h.symm⟩)
      obtain ⟨b,hb⟩ := side
      obtain ⟨z,hz,hleg⟩ := (d e).middle_meets b
      exact not_disjoint_iff.mpr ⟨z,hz,mem_iUnion.mpr ⟨some (⟨(e,b),hb⟩ : tips v),hleg⟩⟩

end OMA.Grid652

namespace OMA.Grid652
open Set
open scoped EuclideanGeometry Classical

theorem plane_drawing_bound (Q : Finset ℝ²) (S : Finset Q) (E : Finset ℕ)
    (edge : ℕ → Finset Q) (curve : ℕ → Set ℝ²)
    (hd : ∀ i ∈ E, ∃ x y : Q, x ≠ y ∧ edge i = {x,y} ∧
      ∃ γ : Path (x : ℝ²) (y : ℝ²), Function.Injective γ ∧ curve i = range γ ∧
        ∀ v : Q, (v : ℝ²) ∈ curve i → v ∈ edge i)
    (inside : ∀ i ∈ E, edge i ⊆ S) (inj : Set.InjOn edge (E : Set ℕ))
    (cross : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → curve i ∩ curve j ⊆
      Subtype.val '' ((edge i ∩ edge j : Finset Q) : Set Q)) : E.card ≤ 3 * S.card := by
  classical
  have ep (e : E) : ∃ s t : S, s ≠ t ∧ edge e.val = {s.val,t.val} := by
    obtain ⟨x,y,hne,hed,_⟩ := hd e e.2
    have hx := inside e e.2 (show x ∈ edge e.val by simp [hed])
    have hy := inside e e.2 (show y ∈ edge e.val by simp [hed])
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,fun h => hne (congrArg Subtype.val h),hed⟩
  choose s t hne hed using ep
  have simple : Function.Injective (fun e => ({s e,t e} : Finset S)) := by
    intro e f h
    apply Subtype.ext
    apply inj e.2 f.2
    rw [hed e, hed f]
    simpa using congrArg (Finset.image (Subtype.val : S → Q)) h
  obtain ⟨B,C,hB,hC,hBB,hCC,ht⟩ := split_drawing Q S E edge curve hd cross
  have touch (e : E) (v : S) : ¬ Disjoint (C e) (B v) ↔ s e = v ∨ t e = v := by
    rw [ht, hed e, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.imp (fun h => Subtype.ext h.symm) (fun h => Subtype.ext h.symm)
    · exact fun h => h.imp (fun h => congrArg Subtype.val h.symm) (fun h => congrArg Subtype.val h.symm)
  simpa using grid_patch_bound s t hne simple B C hB hC hBB hCC touch

end OMA.Grid652

end

/- # Rich lines via the crossing inequality

Székely's proof of the Szemerédi–Trotter bound draws straight segments between
consecutive points of each rich line. The two steps below isolate its planar
edge inequality and the segment construction. Random sampling, crossing
deletion, and the optimization in both density regimes are proved here.
Credit: @JaviSoto. -/

/- The random sampling part of the graph crossing lemma, by exact finite counting. -/

namespace OMA.Crossing

open Finset

private theorem samples_containing {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ) (A : Finset V) :
    (univ.filter (fun f : V → Fin (r+1) => A ⊆ (univ.filter (fun v => f v = 0)))).card =
      (r+1)^(Fintype.card V-A.card) := by
  classical
  let t (v : V) : Finset (Fin (r+1)) := if v ∈ A then {0} else univ
  have he : univ.filter (fun f : V → Fin (r+1) => A ⊆ (univ.filter (fun v => f v = 0))) = Fintype.piFinset t := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h v
      by_cases hv : v ∈ A
      · have hv' := h hv
        simpa [t,hv] using hv'
      · simp [t,hv]
    · intro h v hv
      have hv' := h v
      simpa [t,hv] using hv'
  rw [he, Fintype.card_piFinset]
  have hc (v : V) : (t v).card = if v ∈ A then 1 else r+1 := by
    by_cases hv : v ∈ A <;> simp [t,hv]
  simp_rw [hc]
  rw [prod_ite]
  simp [show (univ.filter fun v => v ∉ A) = Aᶜ by ext; simp, card_compl]

private theorem sum_surviving {V α : Type*} [Fintype V] [DecidableEq V]
    (r j : ℕ) (E : Finset α) (verts : α → Finset V) (hj : ∀ e ∈ E, (verts e).card = j) :
    ∑ f : V → Fin (r+1), (E.filter (fun e => verts e ⊆ (univ.filter (fun v => f v = 0)))).card =
      E.card * (r+1)^(Fintype.card V-j) := by
  classical
  calc
    _ = ∑ e ∈ E, (univ.filter (fun f : V → Fin (r+1) => verts e ⊆ (univ.filter (fun v => f v = 0)))).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := (univ : Finset (V → Fin (r+1)))) (t := E)
        (fun (f : V → Fin (r+1)) (e : α) => verts e ⊆ univ.filter (fun v => f v = 0))
    _ = _ := by
      simp only [samples_containing]
      rw [sum_congr rfl (fun e he => by rw [hj e he])]
      simp

/-- Suppose every induced subdrawing satisfies the linear planarization inequality:
the number of surviving edges is at most three times the vertices plus the surviving
crossings. For edges supported on pairs and crossings supported on four distinct vertices,
sampling a 1/r fraction of the vertices amplifies this to a cubic crossing bound. -/
theorem sample_crossing_bound {V α β : Type*} [Fintype V] [DecidableEq V]
    (E : Finset α) (C : Finset β) (edge : α → Finset V) (cross : β → Finset V)
    (he : ∀ e ∈ E, (edge e).card = 2) (hc : ∀ c ∈ C, (cross c).card = 4)
    (hV : 4 ≤ Fintype.card V)
    (planar : ∀ S : Finset V, (E.filter (fun e => edge e ⊆ S)).card ≤
        3 * S.card + (C.filter (fun c => cross c ⊆ S)).card)
    (r : ℕ) (hr : 1 ≤ r) :
    E.card * r^2 ≤ 3 * Fintype.card V * r^3 + C.card := by
  classical
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  let n := Fintype.card V
  have h := sum_le_sum (s := (univ : Finset (V → Fin (r+1)))) (fun f _ => planar ((univ.filter (fun v => f v = 0))))
  have hvertex (f : V → Fin (r+1)) :
      (univ.filter (fun e : V => ({e} : Finset V) ⊆ (univ.filter (fun v => f v = 0)))).card = ((univ.filter (fun v => f v = 0))).card := by simp
  have hvertices := sum_surviving (V := V) r 1 univ (fun e : V => {e}) (by simp)
  simp_rw [hvertex,card_univ] at hvertices
  rw [sum_add_distrib, ← mul_sum, hvertices, sum_surviving _ _ _ _ he, sum_surviving _ _ _ _ hc] at h
  have hpow (j : ℕ) (hj : j ≤ 4) :
      (r+1)^(Fintype.card V-j) = (r+1)^(4-j) * (r+1)^(Fintype.card V-4) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow 2 (by decide), hpow 1 (by decide)] at h
  norm_num at h
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < r+1) (n-4))
  simpa only [n, Nat.succ_eq_add_one, add_mul, mul_assoc] using h

/-- A drawing with at least 12 edges per vertex and the planarization inequality
has at least e³/(288 v²) crossings. -/
theorem cubic_crossing_bound {V α β : Type*} [Fintype V] [DecidableEq V]
    (E : Finset α) (C : Finset β) (edge : α → Finset V) (cross : β → Finset V)
    (he : ∀ e ∈ E, (edge e).card = 2) (hc : ∀ c ∈ C, (cross c).card = 4)
    (hV : 4 ≤ Fintype.card V) (hdense : 12 * Fintype.card V ≤ E.card)
    (planar : ∀ S : Finset V, (E.filter (fun e => edge e ⊆ S)).card ≤
        3 * S.card + (C.filter (fun c => cross c ⊆ S)).card) :
    E.card^3 ≤ 288 * (Fintype.card V)^2 * C.card := by
  let n := Fintype.card V
  let r := E.card / (6*n)
  have hn : 0 < n := by dsimp [n]; omega
  have hr : 1 ≤ r := (Nat.le_div_iff_mul_le (by omega)).mpr (by dsimp [n] at *; omega)
  have hsplit := sample_crossing_bound E C edge cross he hc hV planar r hr
  have hu : r * (6*n) ≤ E.card := Nat.div_mul_le_self _ _
  have hq : E.card ≤ 12*n*r := by
    have hlt : E.card < (r+1)*(6*n) := (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self r)
    have hrr : r+1 ≤ 2*r := by omega
    exact hlt.le.trans ((Nat.mul_le_mul_right _ hrr).trans_eq (by ring))
  have hcross : E.card*r^2 ≤ 2*C.card := by
    change E.card * r^2 ≤ 3*n*r^3 + C.card at hsplit
    nlinarith only [hsplit, Nat.mul_le_mul_right (r^2) hu]
  calc
    E.card^3 = E.card^2 * E.card := by ring
    _ ≤ (12*n*r)^2 * E.card := by gcongr
    _ = (144*n^2) * (E.card*r^2) := by ring
    _ ≤ (144*n^2) * (2*C.card) := Nat.mul_le_mul_left _ hcross
    _ = _ := by change _ = 288*n^2*C.card; ring

end OMA.Crossing

namespace OMA.R_Erdos1069_erdos_1069_R1

open Finset EuclideanGeometry
open scoped EuclideanGeometry Classical

/-- Euler's linear edge bound for a straight-line drawing with disjoint edge interiors. -/
def H1 : Prop :=
  ∀ (Q : Finset ℝ²) (S : Finset Q) (E : Finset ℕ) (edge : ℕ → Finset Q) (curve : ℕ → Set ℝ²),
  (∀ i ∈ E, ∃ x y : Q, x ≠ y ∧ edge i = {x,y} ∧
    curve i = segment ℝ (x : ℝ²) (y : ℝ²) ∧
      ∀ v : Q, (v : ℝ²) ∈ curve i → v ∈ edge i) →
  (∀ i ∈ E, edge i ⊆ S) → Set.InjOn edge (E : Set ℕ) →
  (∀ i ∈ E, ∀ j ∈ E, i ≠ j → curve i ∩ curve j ⊆ Subtype.val '' ((edge i ∩ edge j : Finset Q) : Set Q)) →
  E.card ≤ 3 * S.card

/-- Consecutive points on each line yield distinct edges. Two different
lines have at most one proper crossing, while segments on the same line have
disjoint interiors. The ordered exceptional pairs are counted here. -/
def H2 : Prop :=
  ∀ (Q : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)) (k : ℕ), 2 ≤ k →
  (∀ l ∈ L, IsLine l ∧ k ≤ ((Q : Set ℝ²) ∩ (l : Set ℝ²)).ncard) →
  ∃ (E : Finset ℕ) (edge : ℕ → Finset Q) (curve : ℕ → Set ℝ²) (C : Finset (ℕ × ℕ)),
  (∀ i ∈ E, ∃ x y : Q, x ≠ y ∧ edge i = {x,y} ∧
    curve i = segment ℝ (x : ℝ²) (y : ℝ²) ∧
    ∀ v : Q, (v : ℝ²) ∈ curve i → v ∈ edge i) ∧
  Set.InjOn edge (E : Set ℕ) ∧
  (∀ i ∈ E, ∀ j ∈ E, i ≠ j → (i,j) ∉ C → curve i ∩ curve j ⊆ Subtype.val '' ((edge i ∩ edge j : Finset Q) : Set Q)) ∧
  (∀ ij ∈ C, (edge ij.1 ∪ edge ij.2).card = 4) ∧
  (k-1)*L.card ≤ E.card ∧ C.card ≤ L.card^2

/-- Removing the first edge of each crossing suffices for every induced subdrawing. -/
theorem induced_edges {Q : Finset ℝ²} (planar : H1) (E : Finset ℕ) (edge : ℕ → Finset Q)
    (curve : ℕ → Set ℝ²) (C : Finset (ℕ × ℕ))
    (drawn : ∀ i ∈ E, ∃ x y : Q, x ≠ y ∧ edge i = {x,y} ∧
      curve i = segment ℝ (x : ℝ²) (y : ℝ²) ∧
        ∀ v : Q, (v : ℝ²) ∈ curve i → v ∈ edge i)
    (inj : Set.InjOn edge (E : Set ℕ))
    (meet : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → (i,j) ∉ C → curve i ∩ curve j ⊆ Subtype.val '' ((edge i ∩ edge j : Finset Q) : Set Q))
    (S : Finset Q) : (E.filter (fun i => edge i ⊆ S)).card ≤ 3 * S.card +
      (C.filter (fun ij => edge ij.1 ∪ edge ij.2 ⊆ S)).card := by
  let F := E.filter (fun i => edge i ⊆ S)
  let K := C.filter (fun ij => edge ij.1 ∪ edge ij.2 ⊆ S)
  let G := F \ K.image Prod.fst
  have hsub {i} (hi : i ∈ G) : i ∈ F := (mem_sdiff.mp hi).1
  have hE {i} (hi : i ∈ G) : i ∈ E := (mem_filter.mp (hsub hi)).1
  have hgood : G.card ≤ 3 * S.card := by
    apply planar Q S G edge curve (fun i hi => drawn i (hE hi))
      (fun _ hi => (mem_filter.mp (hsub hi)).2) (fun _ hi _ hj eq => inj (hE hi) (hE hj) eq)
    intro i hi j hj hij
    apply meet i (hE hi) j (hE hj) hij
    intro hc
    exact (mem_sdiff.mp hi).2 (mem_image.mpr ⟨(i,j), mem_filter.mpr
      ⟨hc, union_subset (mem_filter.mp (hsub hi)).2 (mem_filter.mp (hsub hj)).2⟩, rfl⟩)
  calc F.card ≤ G.card + (K.image Prod.fst).card := card_le_card_sdiff_add_card
       _ ≤ 3 * S.card + K.card := Nat.add_le_add hgood card_image_le

/-- If the graph is sparse, use k² ≤ n. If it is dense, cancel two
powers of the line count in the cubic crossing inequality. -/
theorem rich_estimate {n k m e c : ℕ} (hk : 2 ≤ k) (hs : k^2 ≤ n)
    (he : (k-1)*m ≤ e) (hc : c ≤ m^2) (cross : 12*n ≤ e → e^3 ≤ 288*n^2*c) :
    m * k^3 ≤ 2304*n^2 := by
  have hkm : k*m ≤ 2*e := by
    have h := Nat.mul_le_mul_right m (show k ≤ 2*(k-1) by omega)
    nlinarith only [he,h]
  by_cases dense : 12*n ≤ e
  · by_cases hm : m = 0
    · simp [hm]
    have hpow : (k*m)^3 ≤ (2*e)^3 := Nat.pow_le_pow_left hkm _
    have hbound := (cross dense).trans (Nat.mul_le_mul_left _ hc)
    apply Nat.le_of_mul_le_mul_left (c := m^2) _ (by positivity)
    nlinarith only [hpow,hbound]
  · have h : m*k ≤ 24*n := by nlinarith only [hkm, show e < 12*n by omega]
    calc m*k^3 = (m*k)*k^2 := by ring
         _ ≤ (24*n)*n := Nat.mul_le_mul h hs
         _ ≤ 2304*n^2 := by nlinarith

theorem main : H1 → H2 → Erdos1069.RichBound := by
  classical
  intro planar draw
  refine ⟨2304, by norm_num, ?_⟩
  intro n k Q hcard hk hk'
  subst n
  let L := (Erdos1069.richLines_finite Q hk).toFinset
  have hlines : ∀ l ∈ L, IsLine l ∧ k ≤ ((Q : Set ℝ²) ∩ (l : Set ℝ²)).ncard := by
    intro l hl
    change l ∈ Erdos1069.richLines Q k
    simpa only [L, Set.Finite.mem_toFinset] using hl
  obtain ⟨E,edge,curve,C,drawn,inj,meet,four,he,hc⟩ := draw Q L k hk hlines
  have hs : k^2 ≤ Q.card := by
    exact_mod_cast (Real.le_sqrt (by positivity) (by positivity)).mp hk'
  have hV : 4 ≤ Q.card := (by norm_num : 4 ≤ 2^2).trans ((Nat.pow_le_pow_left hk 2).trans hs)
  have two (i) (hi : i ∈ E) : (edge i).card = 2 := by
    obtain ⟨x,y,hne,he,_⟩ := drawn i hi
    simp [he,hne]
  have num := rich_estimate hk hs he hc (fun dense => by
    simpa only [Fintype.card_coe] using OMA.Crossing.cubic_crossing_bound E C edge
      (fun ij => edge ij.1 ∪ edge ij.2) two four
      (by simpa only [Fintype.card_coe] using hV) (by simpa only [Fintype.card_coe] using dense)
      (induced_edges planar E edge curve C drawn inj meet))
  rw [Set.ncard_eq_toFinset_card _ (Erdos1069.richLines_finite Q hk)]
  apply (le_div_iff₀ (by positivity : 0 < (k:ℝ)^3)).mpr
  exact_mod_cast num

end OMA.R_Erdos1069_erdos_1069_R1

/- Consecutive points on rich lines give the straight-line incidence drawing
in Székely's proof of the Szemerédi–Trotter theorem. -/

namespace OMA.Segments1069
open Finset EuclideanGeometry
open scoped EuclideanGeometry Classical

structure Chain (Q : Finset ℝ²) (l : AffineSubspace ℝ ℝ²) where
  n : ℕ
  map : ℝ →ᵃ[ℝ] ℝ²
  inj : Function.Injective map
  onLine : ∀ t, map t ∈ l
  param : Fin (n+1) ↪o ℝ
  vertex_mem : ∀ i, map (param i) ∈ Q
  covers : ∀ x ∈ Q, x ∈ l → ∃ i, map (param i) = x

noncomputable def build (Q : Finset ℝ²) (l : AffineSubspace ℝ ℝ²)
    (hl : IsLine l) (hcard : 2 ≤ ((Q : Set ℝ²) ∩ (l : Set ℝ²)).ncard) :
    {A : Chain Q l // A.n + 1 = ((Q : Set ℝ²) ∩ (l : Set ℝ²)).ncard} := by
  classical
  apply Classical.choice
  let U := Q.filter (fun p => p ∈ l)
  have size : ((Q : Set ℝ²) ∩ (l : Set ℝ²)).ncard = U.card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext; simp [U]
  obtain ⟨a,_,b,_,hab,heq⟩ := Erdos211.mem_determinedLines.mp
    (Erdos211.determinedLines_eq.mpr ⟨hl,hcard⟩)
  let φ : ℝ →ᵃ[ℝ] ℝ² := AffineMap.lineMap a b
  have inj : Function.Injective φ := AffineMap.lineMap_injective _ hab
  have rep (x : U) : ∃ t : ℝ, φ t = x.val := by
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mp
    exact heq ▸ (mem_filter.mp x.property).2
  let t (x : U) := (rep x).choose
  have ht (x : U) : φ (t x) = x.val := (rep x).choose_spec
  have hinj : Function.Injective t := fun x y h => Subtype.ext ((ht x).symm.trans ((congrArg φ h).trans (ht y)))
  let F := (univ : Finset U).image t
  have count : F.card = U.card := (card_image_of_injective _ hinj).trans (by simp)
  let m := U.card - 1
  have hm : m+1 = U.card := by dsimp [m]; omega
  let θ := F.orderEmbOfFin (count.trans hm.symm)
  refine ⟨⟨⟨m,φ,inj,fun z => heq ▸ AffineMap.lineMap_mem_affineSpan_pair _ _ _,θ,?_,?_⟩,hm.trans size.symm⟩⟩
  · intro i
    obtain ⟨x,_,hx⟩ := mem_image.mp (F.orderEmbOfFin_mem (count.trans hm.symm) i)
    change φ (θ i) ∈ Q
    rw [← hx,ht]
    exact (mem_filter.mp x.property).1
  · intro x hx hxl
    let v : U := ⟨x,mem_filter.mpr ⟨hx,hxl⟩⟩
    have hf : t v ∈ F := mem_image.mpr ⟨v,mem_univ _,rfl⟩
    obtain ⟨i,hi⟩ := (F.orderIsoOfFin (count.trans hm.symm)).surjective ⟨t v,hf⟩
    exact ⟨i,(congrArg φ (congrArg Subtype.val hi)).trans (ht v)⟩

namespace Chain
variable {Q : Finset ℝ²} {l : AffineSubspace ℝ ℝ²} (A : Chain Q l)

noncomputable def pt (i : Fin (A.n+1)) : Q := ⟨_,A.vertex_mem i⟩

noncomputable def edge (i : Fin A.n) : Finset Q := {A.pt i.castSucc, A.pt i.succ}

def curve (i : Fin A.n) : Set ℝ² := segment ℝ (A.pt i.castSucc : ℝ²) (A.pt i.succ : ℝ²)

theorem pt_inj : Function.Injective A.pt := fun _ _ h => A.param.injective (A.inj (congrArg Subtype.val h))

theorem ends_ne (i : Fin A.n) : A.pt i.castSucc ≠ A.pt i.succ :=
  fun e => Fin.castSucc_lt_succ.ne (A.pt_inj e)

theorem edge_card (i : Fin A.n) : (A.edge i).card = 2 := by simp [edge,A.ends_ne]

theorem asInterval (i : Fin A.n) :
    A.curve i = A.map '' Set.Icc (A.param i.castSucc) (A.param i.succ) := by
  rw [← segment_eq_Icc (A.param.monotone Fin.castSucc_lt_succ.le), image_segment]
  rfl

theorem on (i : Fin A.n) {x : ℝ²} (hx : x ∈ A.curve i) : x ∈ l := by
  obtain ⟨r,_,rfl⟩ := A.asInterval i ▸ hx
  exact A.onLine r

theorem mem_iff (i : Fin A.n) (v : Q) : (v : ℝ²) ∈ A.curve i ↔ v ∈ A.edge i := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := A.covers v v.property (A.on i h)
    obtain ⟨r,hr,he⟩ := A.asInterval i ▸ h
    obtain rfl : r = A.param j := A.inj (he.trans hj.symm)
    have h₁ := A.param.le_iff_le.mp hr.1
    have h₂ := A.param.le_iff_le.mp hr.2
    have alleq : j = i.castSucc ∨ j = i.succ := by
      change i.val ≤ j.val at h₁
      change j.val ≤ i.val + 1 at h₂
      by_cases hj' : j.val = i.val
      · exact Or.inl (Fin.ext hj')
      · exact Or.inr (Fin.ext (by change j.val = i.val+1; omega))
    have e : A.pt j = v := Subtype.ext hj
    rcases alleq with rfl | rfl <;> simp [edge,← e]
  · intro h
    rcases mem_insert.mp h with rfl | h
    · exact left_mem_segment _ _ _
    obtain rfl := mem_singleton.mp h
    exact right_mem_segment _ _ _

theorem uniqueOutside {i j : Fin A.n} {x : ℝ²} (hx : x ∉ Q)
    (hi : x ∈ A.curve i) (hj : x ∈ A.curve j) : i = j := by
  obtain ⟨r,hr,rfl⟩ := A.asInterval i ▸ hi
  obtain ⟨s,hs,eq⟩ := A.asInterval j ▸ hj
  obtain rfl := A.inj eq
  have forbid {u v : Fin A.n} (hlt : u < v) (hu : s ≤ A.param u.succ)
      (hv : A.param v.castSucc ≤ s) : False := by
    have ord : A.param u.succ ≤ A.param v.castSucc := A.param.monotone (by simpa using hlt)
    have heq := le_antisymm hv (hu.trans ord)
    exact hx (heq ▸ A.vertex_mem v.castSucc)
  rcases lt_trichotomy i j with h | h | h
  · exact (forbid h hr.2 hs.1).elim
  · exact h
  · exact (forbid h hs.2 hr.1).elim

theorem simple {i j : Fin A.n} (he : A.edge i = A.edge j) : i = j := by
  have low (u v : Fin A.n) (h : A.edge u = A.edge v) : v ≤ u := by
    have hh : A.pt u.castSucc ∈ A.edge v := h ▸ mem_insert_self _ _
    rcases mem_insert.mp hh with hh | hh
    · exact le_of_eq ((Fin.castSucc_inj.mp (A.pt_inj hh)).symm)
    · have hv := congrArg Fin.val (A.pt_inj (mem_singleton.mp hh))
      change u.val = v.val + 1 at hv
      exact Fin.le_def.mpr (by omega)
  exact le_antisymm (low j i he.symm) (low i j he)

end Chain

private theorem unique_meet {l r : AffineSubspace ℝ ℝ²} (hl : IsLine l) (hr : IsLine r)
    (hne : l ≠ r) {x y : ℝ²} (xl : x ∈ l) (xr : x ∈ r) (yl : y ∈ l) (yr : y ∈ r) : x = y := by
  by_contra hxy
  exact hne ((Erdos211.line_pair_eq hl xl yl hxy).symm.trans (Erdos211.line_pair_eq hr xr yr hxy))

variable {Q : Finset ℝ²} {L : Finset (AffineSubspace ℝ ℝ²)}
  (A : (l : L) → Chain Q l.val)

private abbrev Tag := (l : L) × Fin (A l).n
private noncomputable abbrev endpoints (e : Tag A) := (A e.1).edge e.2
private abbrev carrier (e : Tag A) := (A e.1).curve e.2

private lemma tagged_simple (lines : ∀ l : L, IsLine l.val) : Function.Injective (endpoints A) := by
  rintro ⟨l,i⟩ ⟨r,j⟩ eq
  change (A l).edge i = (A r).edge j at eq
  have same : l = r := by
    by_contra h
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < ((A l).edge i).card by rw [Chain.edge_card]; decide)
    have onl (v : Q) (hv : v ∈ (A l).edge i) : v.val ∈ l.val := (A l).on i (((A l).mem_iff i v).mpr hv)
    have onr (v : Q) (hv : v ∈ (A l).edge i) : v.val ∈ r.val := (A r).on j (((A r).mem_iff j v).mpr (eq ▸ hv))
    exact hxy (Subtype.ext (unique_meet (lines l) (lines r) (fun e => h (Subtype.ext e))
      (onl x hx) (onr x hx) (onl y hy) (onr y hy)))
  subst r
  obtain rfl := (A l).simple eq
  rfl

private noncomputable def bad : Finset (Tag A × Tag A) :=
  univ.filter fun e => e.1 ≠ e.2 ∧ ∃ z : ℝ², z ∉ Q ∧ z ∈ carrier A e.1 ∧ z ∈ carrier A e.2

private lemma lines_ne {a b : Tag A} (h : (a,b) ∈ bad A) : a.1 ≠ b.1 := by
  rcases a with ⟨l,i⟩; rcases b with ⟨r,j⟩
  obtain ⟨hne,z,hz,hi,hj⟩ := (mem_filter.mp h).2
  change l ≠ r
  rintro rfl
  have eq : i = j := (A l).uniqueOutside hz hi hj
  subst j
  exact hne rfl

private lemma bad_card (lines : ∀ l : L, IsLine l.val) : (bad A).card ≤ L.card^2 := by
  let code (u : bad A) : L × L := (u.val.1.1,u.val.2.1)
  have inj : Function.Injective code := by
    rintro ⟨⟨⟨l,i⟩,⟨r,j⟩⟩,hu⟩ ⟨⟨⟨l',i'⟩,⟨r',j'⟩⟩,hv⟩ eq
    obtain ⟨e₁,e₂⟩ : l = l' ∧ r = r' := Prod.mk.inj eq
    subst l'; subst r'
    obtain ⟨_,x,hx,hi,hj⟩ := (mem_filter.mp hu).2
    obtain ⟨_,y,hy,hi',hj'⟩ := (mem_filter.mp hv).2
    have hne : l ≠ r := lines_ne A hu
    obtain rfl := unique_meet (lines l) (lines r) (fun e => hne (Subtype.ext e))
      ((A l).on i hi) ((A r).on j hj) ((A l).on i' hi') ((A r).on j' hj')
    obtain rfl := (A l).uniqueOutside hy hi hi'
    obtain rfl := (A r).uniqueOutside hy hj hj'
    rfl
  simpa [sq] using Fintype.card_le_of_injective code inj

private lemma four {a b : Tag A} (lines : ∀ l : L, IsLine l.val) (hab : (a,b) ∈ bad A) :
    (endpoints A a ∪ endpoints A b).card = 4 := by
  obtain ⟨_,z,hz,ha,hb⟩ := (mem_filter.mp hab).2
  have hd : Disjoint (endpoints A a) (endpoints A b) := by
    refine disjoint_left.mpr fun v hv hw => ?_
    have e : (v : ℝ²) = z := unique_meet (lines a.1) (lines b.1)
      (fun e => lines_ne A hab (Subtype.ext e))
      ((A _).on a.2 (((A _).mem_iff a.2 v).mpr hv)) ((A _).on b.2 (((A _).mem_iff b.2 v).mpr hw))
      ((A _).on a.2 ha) ((A _).on b.2 hb)
    exact hz (e ▸ v.property)
  rw [card_union_of_disjoint hd,Chain.edge_card,Chain.edge_card]

/-- Draw all segments and number them by natural numbers, as required by the reduction. -/
theorem drawing : ∀ (Q : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)) (k : ℕ), 2 ≤ k →
  (∀ l ∈ L, IsLine l ∧ k ≤ ((Q : Set ℝ²) ∩ (l : Set ℝ²)).ncard) →
  ∃ (E : Finset ℕ) (edge : ℕ → Finset Q) (curve : ℕ → Set ℝ²) (C : Finset (ℕ × ℕ)),
  (∀ i ∈ E, ∃ x y : Q, x ≠ y ∧ edge i = {x,y} ∧
    curve i = segment ℝ (x : ℝ²) (y : ℝ²) ∧
    ∀ v : Q, (v : ℝ²) ∈ curve i → v ∈ edge i) ∧
  Set.InjOn edge (E : Set ℕ) ∧
  (∀ i ∈ E, ∀ j ∈ E, i ≠ j → (i,j) ∉ C → curve i ∩ curve j ⊆ Subtype.val '' ((edge i ∩ edge j : Finset Q) : Set Q)) ∧
  (∀ ij ∈ C, (edge ij.1 ∪ edge ij.2).card = 4) ∧
  (k-1)*L.card ≤ E.card ∧ C.card ≤ L.card^2 := by
  intro Q L k hk hl
  let A (l : L) := (build Q l.val (hl l.val l.property).1 (hk.trans (hl l.val l.property).2)).val
  have hline (l : L) := (hl l.val l.property).1
  have count (l : L) : k-1 ≤ (A l).n := by
    have h := (build Q l.val (hl l.val l.property).1 (hk.trans (hl l.val l.property).2)).property
    change (A l).n + 1 = _ at h
    have := (hl l.val l.property).2
    omega
  let encode (e : Tag A) : ℕ := (Fintype.equivFin (Tag A) e).val
  have inj : Function.Injective encode := Fin.val_injective.comp (Fintype.equivFin _).injective
  let both := Prod.map encode encode
  let E := univ.image encode
  let C := (bad A).image both
  let edge := Function.extend encode (endpoints A) (fun _ => ∅)
  let curve := Function.extend encode (carrier A) (fun _ => ∅)
  have e_eq (x : Tag A) : edge (encode x) = endpoints A x := inj.extend_apply _ _ x
  have c_eq (x : Tag A) : curve (encode x) = carrier A x := inj.extend_apply _ _ x
  have hE : E.card = Fintype.card (Tag A) := (card_image_of_injective univ inj).trans card_univ
  refine ⟨E,edge,curve,C,?_,?_,?_,?_,?_,card_image_le.trans (bad_card A hline)⟩
  · intro i hi
    obtain ⟨⟨l,j⟩,_,rfl⟩ := mem_image.mp hi
    rw [e_eq,c_eq]
    exact ⟨_,_,(A l).ends_ne j,rfl,rfl,fun v => ((A l).mem_iff j v).mp⟩
  · intro i hi j hj he
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨y,_,rfl⟩ := mem_image.mp hj
    rw [e_eq,e_eq] at he
    exact congrArg encode (tagged_simple A hline he)
  · intro i hi j hj hne he z hz
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,rfl⟩ := mem_image.mp hj
    obtain ⟨ha,hb⟩ := hz
    rw [c_eq] at ha hb
    have hzQ : z ∈ Q := by
      by_contra h
      exact he (mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_univ _,fun eq => hne (congrArg encode eq),z,h,ha,hb⟩,rfl⟩)
    refine ⟨⟨z,hzQ⟩,?_,rfl⟩
    rw [e_eq,e_eq]
    exact mem_inter.mpr ⟨((A a.1).mem_iff _ _).mp ha,((A b.1).mem_iff _ _).mp hb⟩
  · intro ij hij
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hij
    change (edge (encode a) ∪ edge (encode b)).card = 4
    rw [e_eq,e_eq]
    exact four A hline hab
  · rw [hE,Fintype.card_sigma]
    calc (k-1)*L.card = ∑ _l : L, (k-1) := by simp [Nat.mul_comm]
         _ ≤ ∑ l : L, Fintype.card (Fin (A l).n) := sum_le_sum fun l _ => by simpa using count l

end OMA.Segments1069

theorem OMA.SzTrotterSolution : Erdos1069.RichBound := by
  apply OMA.R_Erdos1069_erdos_1069_R1.main _ OMA.Segments1069.drawing
  intro Q S E edge curve drawn
  apply OMA.Grid652.plane_drawing_bound Q S E edge curve
  intro i hi
  obtain ⟨x,y,hne,he,hc,hv⟩ := drawn i hi
  refine ⟨x,y,hne,he,Path.segment x.val y.val,?_,hc.trans (Path.range_segment _ _).symm,hv⟩
  exact (AffineMap.lineMap_injective ℝ (fun h => hne (Subtype.ext h))).comp Subtype.val_injective

-- Products
/-
# Products of frequent right translations

In an arbitrary group, if `|A A⁻¹| ≤ K |A|`, at least `|A|/(2K)` elements d
have `|A ∩ A d⁻¹| ≥ |A|/(2K)`. Even long products of these elements have
a controlled number of values between A and its inverse.
-/
namespace OrchardRoots.Products
open Finset
open scoped Pointwise
variable {G : Type*} [Group G] [DecidableEq G]

/-- Count overlaps by summing squares on the shared ground set. -/
lemma overlap_sq {I X : Type*} [DecidableEq X] (S : Finset I) (U : Finset X)
    (p : I → Finset X) (h : ∀ i ∈ S, p i ⊆ U) :
    (∑ i ∈ S, (p i).card)^2 ≤ U.card *
      ∑ i ∈ S, ∑ j ∈ S, (p i ∩ p j).card := by
  let c := fun x => (S.filter fun i => x ∈ p i).card
  have fst : (∑ i ∈ S, (p i).card) = ∑ x ∈ U, c x := by
    refine Eq.trans ?_ (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := S) (t := U) (fun i x => x ∈ p i))
    refine sum_congr rfl fun i hi => congrArg card ?_
    ext x
    change x ∈ p i ↔ x ∈ U.filter (fun y => y ∈ p i)
    rw [mem_filter]
    exact ⟨fun hx => ⟨h i hi hx,hx⟩, And.right⟩
  have snd : (∑ i ∈ S, ∑ j ∈ S, (p i ∩ p j).card) = ∑ x ∈ U, c x ^ 2 := by
    rw [← sum_product']
    refine Eq.trans ?_ ((sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := S ×ˢ S) (t := U) (fun z x => x ∈ p z.1 ∧ x ∈ p z.2)).trans ?_)
    · refine sum_congr rfl fun z hz => congrArg card ?_
      ext x
      change x ∈ p z.1 ∩ p z.2 ↔ x ∈ U.filter (fun y => y ∈ p z.1 ∧ y ∈ p z.2)
      rw [mem_inter,mem_filter]
      exact ⟨fun hx => ⟨h z.1 (mem_product.mp hz).1 hx.1,hx⟩, And.right⟩
    · refine sum_congr rfl fun x _ => ?_
      dsimp [c]
      rw [sq, ← card_product]
      congr 1
      ext z
      simp [bipartiteBelow, and_and_and_comm]
  rw [fst,snd]
  simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) U 1 c

def shifts (A : Finset G) (d : G) := A.filter fun a => a*d ∈ A

def frequent (A : Finset G) (c : ℕ) :=
  (A⁻¹ * A).filter fun d => A.card ≤ c * (shifts A d).card

lemma shifts_inv (A : Finset G) (d : G) : (shifts A d).card ≤ (shifts A d⁻¹).card := by
  refine card_le_card_of_injOn (fun a => a*d) ?_ (fun _ _ _ _ h => mul_right_cancel h)
  intro a ha
  obtain ⟨am,ad⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ad,by simpa using am⟩

lemma inv_mem_frequent {A : Finset G} {c : ℕ} {d : G} (h : d ∈ frequent A c) :
    d⁻¹ ∈ frequent A c := by
  obtain ⟨hm,hc⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨?_,hc.trans (Nat.mul_le_mul_left _ (shifts_inv ..))⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hm
  obtain ⟨y,hy,rfl⟩ := mem_inv.mp ha
  exact mem_mul.mpr ⟨b⁻¹,mem_inv.mpr ⟨b,hb,rfl⟩,y,hy,by simp⟩

lemma one_mem_frequent {A : Finset G} (ha : A.Nonempty) {c : ℕ} (hc : 0 < c) :
    1 ∈ frequent A c := by
  obtain ⟨a,am⟩ := ha
  refine mem_filter.mpr ⟨mem_mul.mpr ⟨a⁻¹,mem_inv.mpr ⟨a,am,rfl⟩,a,am,inv_mul_cancel a⟩,?_⟩
  simpa [shifts] using Nat.le_mul_of_pos_left A.card hc

lemma overlap_into_shifts (A : Finset G) (a b : G) :
    ((A.image fun x => a*x⁻¹) ∩ (A.image fun x => b*x⁻¹)).card ≤
      (shifts A (a⁻¹*b)).card := by
  refine card_le_card_of_injOn (fun z => z⁻¹*a) ?_ (fun _ _ _ _ h =>
    inv_injective (mul_right_cancel h))
  intro z hz
  obtain ⟨u,v⟩ := mem_inter.mp hz
  refine mem_filter.mpr ⟨?_,?_⟩
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp u
    simpa [mul_assoc] using hx
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp v
    simpa [mul_assoc] using hx

/-- Extract enough right translations from small left quotients. -/
theorem card_frequent (A : Finset G) (ha : A.Nonempty) {K : ℕ}
    (small : (A*A⁻¹).card ≤ K*A.card) : A.card ≤ 2*K*(frequent A (2*K)).card := by
  let B := fun a => A.image (fun x => a*x⁻¹)
  have cb (a : G) : (B a).card = A.card :=
    card_image_of_injective _ (fun _ _ h => inv_injective (mul_left_cancel h))
  have sub : ∀ a ∈ A, B a ⊆ A*A⁻¹ := by
    rintro a aa z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mul_mem_mul aa (mem_inv.mpr ⟨x,hx,rfl⟩)
  have cs := (overlap_sq A _ B sub).trans (Nat.mul_le_mul_right _ small)
  simp only [cb,sum_const,Nat.nsmul_eq_mul] at cs
  let D := frequent A (2*K)
  have row (a : G) (aa : a ∈ A) :
      2*K * ∑ b ∈ A, (B a ∩ B b).card ≤ (A.card + 2*K*D.card)*A.card := by
    have bd : (A.filter fun b => a⁻¹*b ∈ D).card ≤ D.card :=
      card_le_card_of_injOn (fun b => a⁻¹*b) (fun _ h => (mem_filter.mp h).2)
        (fun _ _ _ _ h => mul_left_cancel h)
    rw [mul_sum]
    calc
      _ ≤ ∑ b ∈ A, (A.card + if a⁻¹*b ∈ D then 2*K*A.card else 0) := by
        apply sum_le_sum
        intro b bb
        split
        · have le := (card_le_card (inter_subset_left (s₁ := B a) (s₂ := B b))).trans_eq (cb a)
          exact le_add_left (Nat.mul_le_mul_left _ le)
        · rename_i h
          have hh : 2*K*(shifts A (a⁻¹*b)).card < A.card :=
            lt_of_not_ge (fun e => h (mem_filter.mpr
              ⟨mul_mem_mul (mem_inv.mpr ⟨a,aa,rfl⟩) bb,e⟩))
          rw [add_zero]
          exact (Nat.mul_le_mul_left _ (overlap_into_shifts ..)).trans hh.le
      _ = A.card*A.card + (A.filter fun b => a⁻¹*b ∈ D).card * (2*K*A.card) := by
        rw [sum_add_distrib, ← sum_filter]
        simp
      _ ≤ A.card*A.card + D.card*(2*K*A.card) := Nat.add_le_add_left (Nat.mul_le_mul_right _ bd) _
      _ = _ := by ring
  have allrows : 2*K*(∑ a ∈ A, ∑ b ∈ A, (B a ∩ B b).card) ≤
      A.card*((A.card+2*K*D.card)*A.card) := by
    rw [mul_sum]
    simpa only [sum_const,Nat.nsmul_eq_mul] using sum_le_sum row
  have hn := ha.card_pos
  have key : A.card + A.card ≤ A.card + 2*K*D.card := by
    apply Nat.le_of_mul_le_mul_left (c := A.card^3) _ (by positivity)
    calc
      _ = 2*((A.card*A.card)^2) := by ring
      _ ≤ 2*(K*A.card*(∑ a ∈ A, ∑ b ∈ A, (B a ∩ B b).card)) := Nat.mul_le_mul_left _ cs
      _ = A.card*(2*K*(∑ a ∈ A, ∑ b ∈ A, (B a ∩ B b).card)) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ allrows).trans_eq (by ring)
  exact Nat.le_of_add_le_add_left key

/-- If every element of R has many representations in a product,
the total number of available pairs bounds its size. -/
lemma pairs_bound (L T R : Finset G) (n c : ℕ)
    (rep : ∀ y ∈ R, n ≤ c * ((L ×ˢ T).filter fun ab => ab.1 * ab.2 = y).card) :
    n*R.card ≤ c*(L.card*T.card) := by
  calc
    _ = ∑ _ ∈ R, n := by simp [mul_comm]
    _ ≤ _ := sum_le_sum rep
    _ = c*((L ×ˢ T).filter fun ab => ab.1 * ab.2 ∈ R).card := by
      rw [← mul_sum, sum_card_fiberwise_eq_card_filter (L ×ˢ T) R (fun ab => ab.1*ab.2)]
    _ ≤ _ := Nat.mul_le_mul_left _ ((card_filter_le ..).trans_eq (card_product ..))

lemma grow_once (B A : Finset G) (c : ℕ) :
    A.card*(B*frequent A c*A⁻¹).card ≤ c*((B*A⁻¹).card*(A*A⁻¹).card) := by
  apply pairs_bound
  intro y hy
  obtain ⟨z,hz,t,ht,rfl⟩ := mem_mul.mp hy
  obtain ⟨b,hb,d,hd,rfl⟩ := mem_mul.mp hz
  refine (mem_filter.mp hd).2.trans (Nat.mul_le_mul_left _ ?_)
  refine card_le_card_of_injOn (fun a => (b*a⁻¹,a*d*t)) ?_ (fun _ _ _ _ e =>
    inv_injective (mul_left_cancel (congrArg Prod.fst e)))
  intro a ha
  obtain ⟨am,ad⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mul_mem_mul hb (mem_inv.mpr ⟨a,am,rfl⟩),
    mul_mem_mul ad ht⟩, by dsimp; group⟩

def bound (K m : ℕ) := K * (2*K*K)^m

theorem growth (A : Finset G) (ha : A.Nonempty) {K : ℕ}
    (small : (A*A⁻¹).card ≤ K*A.card) (m : ℕ) :
    (A*frequent A (2*K)^m*A⁻¹).card ≤ bound K m*A.card := by
  induction m with
  | zero => simpa [bound] using small
  | succ m ih =>
    rw [pow_succ, ← mul_assoc]
    apply Nat.le_of_mul_le_mul_left _ ha.card_pos
    refine (grow_once ..).trans ?_
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul ih small)).trans_eq (by
      unfold bound
      rw [pow_succ]
      ring)

theorem right_growth (A : Finset G) (ha : A.Nonempty) {K : ℕ}
    (small : (A*A⁻¹).card ≤ K*A.card) (m : ℕ) :
    (A*frequent A (2*K)^m).card ≤ bound K m*A.card :=
  (card_le_card_mul_right (by simpa using ha : (A⁻¹).Nonempty)).trans (growth A ha small m)

end OrchardRoots.Products

-- Homothety
/-
# Homotheties as parameter points

Write a homothety as the pair of its multiplier and translation vector.
Right multiplication is affine in these parameters. This lets us bound
collinear subsets of a product set by counting representations.
-/
namespace OrchardRoots
open Finset Products
open scoped Pointwise Classical

/-- Every subset on a parametric affine line has size at most k.
A constant parametrization is allowed. -/
def Capped {V : Type*} [AddCommGroup V] [Module ℝ V] (S : Finset V) (k : ℕ) : Prop :=
  ∀ T ⊆ S, ∀ p v : V, (∀ x ∈ T, ∃ t : ℝ, x = p + t • v) → T.card ≤ k

structure Homot (V : Type*) where
  scale : ℝ
  offset : V
  nz : scale ≠ 0

namespace Homot

lemma ext {V : Type*} {g h : Homot V} (s : g.scale = h.scale)
    (o : g.offset = h.offset) : g = h := by
  cases g
  cases h
  simp only at s o
  subst_vars
  rfl

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
noncomputable section

instance : One (Homot V) where
  one := ⟨1,0,one_ne_zero⟩
instance : Mul (Homot V) where
  mul g h := ⟨g.scale*h.scale,g.offset + g.scale • h.offset,mul_ne_zero g.nz h.nz⟩
instance : Inv (Homot V) where
  inv g := ⟨g.scale⁻¹,-(g.scale⁻¹ • g.offset),inv_ne_zero g.nz⟩
@[simp] lemma mul_scale (g h : Homot V) : (g*h).scale = g.scale*h.scale := rfl
@[simp] lemma mul_offset (g h : Homot V) :
    (g*h).offset = g.offset + g.scale • h.offset := rfl
@[simp] lemma inv_scale (g : Homot V) : g⁻¹.scale = g.scale⁻¹ := rfl
@[simp] lemma inv_offset (g : Homot V) : g⁻¹.offset = -(g.scale⁻¹ • g.offset) := rfl
omit [Module ℝ V] in
@[simp] lemma one_scale : (1 : Homot V).scale = 1 := rfl
omit [Module ℝ V] in
@[simp] lemma one_offset : (1 : Homot V).offset = 0 := rfl

instance : Group (Homot V) where
  one_mul g := by apply Homot.ext <;> simp
  mul_one g := by apply Homot.ext <;> simp
  mul_assoc g h i := by apply Homot.ext <;> simp [mul_assoc,mul_smul,smul_add,add_assoc]
  inv_mul_cancel g := by apply Homot.ext <;> simp [g.nz]

def atPoint (g : Homot V) (x : V) := g.offset + g.scale • x

@[simp] lemma one_at (x : V) : (1 : Homot V).atPoint x = x := by simp [atPoint]
lemma mul_at (g h : Homot V) (x : V) : (g*h).atPoint x = g.atPoint (h.atPoint x) := by
  simp [atPoint,add_assoc,mul_smul,smul_add]

@[simp] lemma inv_at (g : Homot V) (x : V) : g⁻¹.atPoint (g.atPoint x) = x := by
  rw [← mul_at,inv_mul_cancel,one_at]
@[simp] lemma at_inv (g : Homot V) (x : V) : g.atPoint (g⁻¹.atPoint x) = x := by
  rw [← mul_at,mul_inv_cancel,one_at]

lemma at_injective (g : Homot V) : Function.Injective g.atPoint :=
  Function.LeftInverse.injective (g := g⁻¹.atPoint) (inv_at g)

lemma eq_of_two {g h : Homot V} {x y : V} (xy : x ≠ y)
    (hx : g.atPoint x = h.atPoint x) (hy : g.atPoint y = h.atPoint y) : g = h := by
  have e : (g.scale - h.scale) • (x-y) = 0 := by
    unfold atPoint at hx hy
    rw [sub_smul,smul_sub,smul_sub]
    apply sub_eq_zero.mpr
    have hh := congrArg₂ (fun a b : V => a - b) hx hy
    simpa only [add_sub_add_left_eq_sub] using hh
  have s := sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr xy))
  unfold atPoint at hx
  rw [s] at hx
  exact Homot.ext s (add_right_cancel hx)

def trans (v : V) : Homot V := ⟨1,v,one_ne_zero⟩
omit [AddCommGroup V] [Module ℝ V] in
@[simp] lemma trans_offset (v : V) : (trans v).offset = v := rfl
omit [AddCommGroup V] [Module ℝ V] in
@[simp] lemma trans_scale (v : V) : (trans v).scale = 1 := rfl
omit [Module ℝ V] in
@[simp] lemma trans_zero : trans (0 : V) = 1 := rfl
@[simp] lemma trans_mul (v w : V) : trans v * trans w = trans (v+w) := by apply Homot.ext <;> simp
@[simp] lemma trans_inv (v : V) : (trans v)⁻¹ = trans (-v) := by apply Homot.ext <;> simp
lemma trans_pow (v : V) (n : ℕ) : (trans v)^n = trans ((n : ℝ) • v) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,trans_mul,Nat.cast_succ,add_smul,one_smul]

lemma conjugate (g : Homot V) (v : V) : g * trans v * g⁻¹ = trans (g.scale • v) := by
  apply Homot.ext <;> simp [← mul_smul,g.nz,add_assoc]

/-- Collinearity in the affine space of parameters. -/
def OnLine (S : Finset (Homot V)) : Prop :=
  ∃ (a b : ℝ) (p v : V), ∀ g ∈ S, ∃ t : ℝ, g.scale = a+t*b ∧ g.offset = p+t • v

def Thin (S : Finset (Homot V)) (k : ℕ) : Prop :=
  ∀ T ⊆ S, OnLine T → T.card ≤ k

/-- Right multiplication preserves lines of parameters. -/
lemma onLine_right {T S : Finset (Homot V)} (h : OnLine T) (w : Homot V)
    (m : ∀ g ∈ S, ∃ t ∈ T, g = t*w) : OnLine S := by
  obtain ⟨a,b,p,v,l⟩ := h
  refine ⟨a*w.scale,b*w.scale,p+a • w.offset,v+b • w.offset,?_⟩
  intro g hg
  obtain ⟨d,hd,rfl⟩ := m g hg
  obtain ⟨t,hs,ho⟩ := l d hd
  refine ⟨t,by rw [mul_scale,hs]; ring,?_⟩
  rw [mul_offset,ho,hs,add_smul,mul_smul,smul_add]
  ac_rfl

/-- Control collinear subsets of B using a bound on the product A B. -/
theorem thin_of_small {A B : Finset (Homot V)} {k K : ℕ} (ha : A.Nonempty)
    (cap : Thin A⁻¹ k) (small : (A*B).card ≤ K*A.card) : Thin B (k*K) := by
  intro T sub col
  let f := fun z : Homot V × Homot V => z.1*z.2
  have bound : (A ×ˢ T).card ≤ k*((A ×ˢ T).image f).card := by
    apply card_le_mul_card_image
    intro w _
    let F := (A ×ˢ T).filter fun z => f z = w
    let U := F.image fun z => z.1⁻¹
    have inj : Set.InjOn (fun z : Homot V × Homot V => z.1⁻¹) (↑F) := by
      rintro ⟨a,t⟩ h ⟨x,y⟩ h' e
      obtain rfl := (inv_injective (show a⁻¹ = x⁻¹ from e))
      have z : a*t = a*y := (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm
      rw [mul_left_cancel z]
    change F.card ≤ k
    rw [← card_image_of_injOn inj]
    refine cap U ?_ (onLine_right col w⁻¹ ?_)
    · intro g hg
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
      exact mem_inv.mpr ⟨z.1,(mem_product.mp (mem_filter.mp hz).1).1,rfl⟩
    · intro g hg
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
      obtain ⟨hm,e⟩ := mem_filter.mp hz
      exact ⟨z.2,(mem_product.mp hm).2,by rw [← e]; dsimp [f]; group⟩
  have incl : (A ×ˢ T).image f ⊆ A*B := by
    intro g hg
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    exact mul_mem_mul (mem_product.mp hz).1 (sub (mem_product.mp hz).2)
  rw [card_product] at bound
  apply Nat.le_of_mul_le_mul_left _ ha.card_pos
  exact (bound.trans (Nat.mul_le_mul_left _ ((card_le_card incl).trans small))).trans_eq (by ring)

end
end Homot
end OrchardRoots

-- AffineGrowth
/-
# Parameter lines force growth of homothety quotients

The proof uses a commutator and a simultaneous pigeonhole on several
integer multiples. All bounds are independent of the ambient dimension.
-/

namespace OrchardRoots.Homot
open Finset Products
open scoped Pointwise Classical
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
noncomputable section

def vectors (D : Finset (Homot V)) := ((D^2).filter fun g => g.scale = 1).image offset

lemma mem_vectors {D : Finset (Homot V)} {v : V} :
    v ∈ vectors D ↔ trans v ∈ D^2 := by
  constructor
  · intro h
    obtain ⟨g,hg,rfl⟩ := mem_image.mp h
    obtain ⟨u,s⟩ := mem_filter.mp hg
    rwa [show trans g.offset = g by apply Homot.ext <;> simp [s]]
  · intro h
    exact mem_image.mpr ⟨trans v,mem_filter.mpr ⟨h,rfl⟩,rfl⟩

lemma scale_fibers (D : Finset (Homot V)) (symm : ∀ d ∈ D, d⁻¹ ∈ D) :
    D.card ≤ (vectors D).card * (D.image scale).card := by
  apply card_le_mul_card_image
  intro a ha
  obtain ⟨g,hg,rfl⟩ := mem_image.mp ha
  refine card_le_card_of_injOn (fun h => (h*g⁻¹).offset) ?_ ?_
  · intro h hh
    obtain ⟨hd,eq⟩ := mem_filter.mp hh
    exact mem_image.mpr ⟨h*g⁻¹,mem_filter.mpr ⟨by rw [sq]; exact mul_mem_mul hd (symm g hg),
      by simp [eq,g.nz]⟩,rfl⟩
  · intro u hu v hv h
    apply mul_right_cancel (b := g⁻¹)
    refine Homot.ext ?_ h
    rw [mul_scale,mul_scale,(mem_filter.mp hu).2,(mem_filter.mp hv).2]

lemma commute_line {g : Homot V} (s : g.scale ≠ 1)
    {D : Finset (Homot V)} (comm : ∀ h ∈ D, g*h = h*g) : OnLine D := by
  refine ⟨1,1,0,(g.scale-1)⁻¹ • g.offset,?_⟩
  intro h hh
  have c := congrArg offset (comm h hh)
  rw [mul_offset,mul_offset] at c
  have e : (g.scale-1) • h.offset = (h.scale-1) • g.offset := by
    rw [sub_smul,sub_smul,one_smul,one_smul]
    apply sub_eq_sub_iff_add_eq_add.mpr
    simpa only [add_comm] using c
  refine ⟨h.scale-1,by ring,?_⟩
  rw [zero_add,← mul_smul,mul_comm, mul_smul,← e,← mul_smul,
    inv_mul_cancel₀ (sub_ne_zero.mpr s),one_smul]

/-- If two elements do not commute, their commutator is a nonzero translation. -/
lemma comm_shift {D : Finset (Homot V)} (symm : ∀ d ∈ D, d⁻¹ ∈ D)
    {g h : Homot V} (hg : g ∈ D) (hh : h ∈ D) (nc : g*h ≠ h*g) :
    ∃ v : V, v ≠ 0 ∧ trans v ∈ D^4 := by
  let t := g*h*(g⁻¹*h⁻¹)
  have s : t.scale = 1 := by
    simp only [t,mul_scale,inv_scale]
    rw [mul_mul_mul_comm,mul_inv_cancel₀ g.nz,mul_inv_cancel₀ h.nz,mul_one]
  have e : trans t.offset = t := Homot.ext s.symm rfl
  refine ⟨t.offset,?_,?_⟩
  · intro z
    rw [z,trans_zero] at e
    apply nc
    have w := congrArg (fun u => u*(h*g)) e.symm
    dsimp [t] at w
    simpa only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one,one_mul] using w
  · rw [e,show 4=2+2 by decide,pow_add,sq]
    exact mul_mem_mul (mul_mem_mul hg hh) (mul_mem_mul (symm g hg) (symm h hh))

lemma many_translations (D : Finset (Homot V)) (one : 1 ∈ D) (symm : ∀ d ∈ D, d⁻¹ ∈ D)
    {k : ℕ} (cap : Thin (D^6) k) :
    D.card ≤ (k+1)*(vectors D).card := by
  have vs : 1 ≤ (vectors D).card := card_pos.mpr ⟨0,mem_vectors.mpr (by
    rw [trans_zero,sq]
    simpa using mul_mem_mul one one)⟩
  by_cases ab : ∀ g ∈ D, ∀ h ∈ D, g*h = h*g
  · by_cases id : ∀ g ∈ D, g.scale = 1
    · have s : D.image scale ⊆ {1} := by
        intro t ht
        obtain ⟨h,hh,rfl⟩ := mem_image.mp ht
        exact mem_singleton.mpr (id h hh)
      have hs := (card_le_card s).trans_eq (card_singleton _)
      rw [mul_comm]
      exact (scale_fibers D symm).trans (Nat.mul_le_mul_left _ (hs.trans (by omega)))
    · push Not at id
      obtain ⟨g,hg,s⟩ := id
      have sub : D ⊆ D^6 := by
        simpa using pow_subset_pow (Subset.refl D) one (show 1 ≤ 6 by decide)
      exact (cap D sub (commute_line s (ab g hg))).trans
        ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ vs))
  push Not at ab
  obtain ⟨g,hg,h,hh,nc⟩ := ab
  obtain ⟨v,nz,vt⟩ := comm_shift symm hg hh nc
  let L := (D.image scale).image fun a => trans (a • v)
  have sub : L ⊆ D^6 := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    rw [← conjugate,show 6=1+4+1 by decide,pow_add,pow_add,pow_one]
    exact mul_mem_mul (mul_mem_mul hx vt) (symm x hx)
  have col : OnLine L := by
    refine ⟨1,0,0,v,?_⟩
    intro t ht
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    exact ⟨a,by simp,by simp⟩
  have inj : Function.Injective (fun a : ℝ => trans (a • v)) := by
    intro a b e
    have w : (a-b) • v = 0 := (sub_smul a b v).trans
      (sub_eq_zero.mpr (congrArg offset e))
    exact sub_eq_zero.mp ((smul_eq_zero.mp w).resolve_right nz)
  have sz : (D.image scale).card ≤ k :=
    (card_image_of_injective _ inj).symm.trans_le (cap L sub col)
  rw [mul_comm]
  exact (scale_fibers D symm).trans (Nat.mul_le_mul_left _ (sz.trans (Nat.le_succ _)))

/-- A collision in all the lists of multiples produces many collinear parameters. -/
lemma forbid_progression {D : Finset (Homot V)} {k L : ℕ} (lt : k < L)
    (cap : Thin (D^4) k) {v : V}
    (prog : ∀ i : Fin L, trans ((i.val : ℝ) • v) ∈ D^4) : v = 0 := by
  by_contra nv
  let f := fun i : Fin L => trans ((i.val : ℝ) • v)
  have inj : Function.Injective f := by
    intro i j h
    have w : ((i.val : ℝ)-j.val) • v = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.mpr (congrArg offset h)
    have e := sub_eq_zero.mp ((smul_eq_zero.mp w).resolve_right nv)
    exact Fin.ext (Nat.cast_injective (R := ℝ) e)
  have card : (univ.image f).card ≤ k := by
    refine cap _ (image_subset_iff.mpr fun i _ => prog i) ⟨1,0,0,v,?_⟩
    intro g hg
    obtain ⟨i,_,rfl⟩ := mem_image.mp hg
    exact ⟨i.val,by simp [f],by simp [f]⟩
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at card
  exact (not_le.mpr lt) card

lemma inv_vector {D : Finset (Homot V)} (symm : ∀ d ∈ D, d⁻¹ ∈ D) {v : V}
    (hv : v ∈ vectors D) : (trans v)⁻¹ ∈ D^2 := by
  have h := mem_vectors.mp hv
  rw [sq] at h ⊢
  obtain ⟨g,hg,b,hb,e⟩ := mem_mul.mp h
  rw [← e,mul_inv_rev]
  exact mul_mem_mul (symm _ hb) (symm _ hg)

/-- Translate by several multiples at once. Multiples up to L cost only
a controlled factor in the ambient power set. A collision would already
put L points of a single line into the fourth power. -/
theorem vector_bound {D : Finset (Homot V)} (one : 1 ∈ D) (symm : ∀ d ∈ D, d⁻¹ ∈ D)
    {k L : ℕ} (lt : k < L) (cap : Thin (D^4) k) :
    (vectors D).card^(L+1) ≤ (D^(2*L)).card^L := by
  let Z := vectors D
  let U := Fintype.piFinset fun _ : Fin L => Z
  let W := Fintype.piFinset fun _ : Fin L => D^(2*L)
  let f := fun (a : V × (Fin L → V)) (i : Fin L) => (trans a.1)^i.val * trans (a.2 i)
  have maps : Set.MapsTo f (↑(Z ×ˢ U)) (↑W) := by
    intro a ha
    obtain ⟨ax,ay⟩ := mem_product.mp ha
    apply Fintype.mem_piFinset.mpr
    intro i
    have bound : D^(2*(i.val+1)) ⊆ D^(2*L) :=
      pow_subset_pow (Subset.refl _) one (Nat.mul_le_mul_left 2 i.isLt)
    apply bound
    rw [pow_mul,pow_succ]
    exact mul_mem_mul (pow_mem_pow (mem_vectors.mp ax))
      (mem_vectors.mp (Fintype.mem_piFinset.mp ay i))
  have inj : Set.InjOn f (↑(Z ×ˢ U)) := by
    rintro ⟨x,y⟩ hx ⟨u,w⟩ hu e
    have first : x = u := by
      apply sub_eq_zero.mp
      apply forbid_progression lt cap
      intro i
      have a := congrFun e i
      change (trans x)^i.val * trans (y i) = (trans u)^i.val * trans (w i) at a
      rw [trans_pow,trans_pow,trans_mul,trans_mul] at a
      have b : (i.val : ℝ) • x + y i = (i.val : ℝ) • u + w i := congrArg offset a
      have eq : (i.val : ℝ) • (x-u) = w i + -y i := by
        rw [smul_sub,← sub_eq_add_neg]
        exact sub_eq_sub_iff_add_eq_add.mpr (by rw [b,add_comm])
      have e' : trans ((i.val : ℝ) • (x-u)) = trans (w i) * (trans (y i))⁻¹ := by
        rw [trans_inv,trans_mul,eq]
      rw [e',show 4=2+2 by decide,pow_add]
      exact mul_mem_mul (mem_vectors.mp (Fintype.mem_piFinset.mp (mem_product.mp hu).2 i))
        (inv_vector symm (Fintype.mem_piFinset.mp (mem_product.mp hx).2 i))
    subst u
    have second : y = w := by
      funext i
      have a : (trans x)^i.val * trans (y i) = (trans x)^i.val * trans (w i) := congrFun e i
      exact congrArg offset (mul_left_cancel a)
    rw [second]
  have sz := card_le_card_of_injOn f maps inj
  rw [card_product,Fintype.card_piFinset_const,Fintype.card_piFinset_const] at sz
  rw [pow_succ,mul_comm]
  exact sz

def homotLimit (k K : ℕ) :=
  let L := k*bound K 4 + 1
  (2*K*(k*bound K 6+1))^(L+1) * (bound K (2*L))^L

/-- Quantitative growth for quotients of homotheties with capped parameters.
The cap is imposed on the inverses to simplify the counting of products. -/
theorem small_quotient {A : Finset (Homot V)} {k K : ℕ} (hk : 0 < K)
    (cap : Thin A⁻¹ k) (small : (A*A⁻¹).card ≤ K*A.card) :
    A.card ≤ homotLimit k K := by
  rcases A.eq_empty_or_nonempty with e|ha
  · simp [e]
  let D := frequent A (2*K)
  have one : 1 ∈ D := one_mem_frequent ha (by positivity)
  have symm : ∀ d ∈ D, d⁻¹ ∈ D := fun _ h => inv_mem_frequent h
  have thin (m : ℕ) : Thin (D^m) (k*bound K m) :=
    thin_of_small ha cap (right_growth A ha small m)
  let L := k*bound K 4 + 1
  let M := 2*K*(k*bound K 6+1)
  have size : A.card ≤ M*(vectors D).card := by
    rw [show M = 2*K*(k*bound K 6+1) from rfl,mul_assoc]
    exact (card_frequent A ha small).trans
      (Nat.mul_le_mul_left _ (many_translations D one symm (thin 6)))
  have v := vector_bound one symm (show k*bound K 4 < L from Nat.lt_succ_self _) (thin 4)
  have g : (D^(2*L)).card ≤ bound K (2*L)*A.card :=
    (card_le_card_mul_left ha).trans (right_growth A ha small _)
  have pos := ha.card_pos
  apply Nat.le_of_mul_le_mul_right (c := A.card^L) _ (by positivity)
  calc
    _ = A.card^(L+1) := by rw [pow_succ A.card L,mul_comm]
    _ ≤ (M*(vectors D).card)^(L+1) := Nat.pow_le_pow_left size _
    _ = M^(L+1)*(vectors D).card^(L+1) := mul_pow ..
    _ ≤ M^(L+1)*(bound K (2*L)*A.card)^L :=
      Nat.mul_le_mul_left _ (v.trans (Nat.pow_le_pow_left g _))
    _ = _ := by
      change _ = (M^(L+1)*(bound K (2*L))^L)*A.card^L
      rw [mul_pow (bound ..),mul_assoc]

end
end OrchardRoots.Homot

-- Overlap
/-
# A dense set of indices joined by many two-step paths
-/
namespace OrchardRoots.Overlap
open Finset
open scoped Classical Pointwise

variable {I X : Type*}

def linked (P : Finset X) (r : I → X → Prop) (B n : ℕ) (i j : I) :=
  n ≤ B * (P.filter fun x => r i x ∧ r j x).card

lemma linked_symm {P : Finset X} {r : I → X → Prop} {B n : ℕ} {i j : I}
    (a : linked P r B n i j) : linked P r B n j i := by
  simpa only [linked,and_comm] using a

def cutoff (C : ℕ) := 32*C^2

noncomputable def badPairs (U : Finset I) (good : I → I → Prop) :=
  ((U ×ˢ U).filter fun z => ¬ good z.1 z.2).card

lemma bad_rows (U : Finset I) (good : I → I → Prop) :
    badPairs U good = ∑ i ∈ U, (U.filter fun j => ¬ good i j).card := by
  simp only [badPairs,card_filter,sum_product]

/-- Choose one pivot with many neighbors, penalizing poorly connected pairs. -/
lemma sample (S : Finset I) (P : Finset X) (r : I → X → Prop) {n C : ℕ}
    (hP : P.Nonempty) (pn : P.card ≤ n)
    (degrees : ∀ i ∈ S, n ≤ C*(P.filter (r i)).card) :
    ∃ U ⊆ S, S.card^2 + cutoff C * badPairs U (linked P r (cutoff C) n) ≤
      2*C*S.card*U.card := by
  let U := fun x => S.filter fun i => r i x
  let good := linked P r (cutoff C) n
  let z := fun (p : I × I) x => r p.1 x ∧ r p.2 x ∧ ¬ good p.1 p.2
  have claim : (∑ x ∈ P, badPairs (U x) good) =
      ∑ p ∈ S ×ˢ S, (P.filter (z p)).card := by
    refine Eq.trans ?_ (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := S ×ˢ S) (t := P) z).symm
    refine sum_congr rfl fun x _ => congrArg card ?_
    ext p
    simp only [U,mem_filter,mem_product,mem_bipartiteBelow,z]
    exact ⟨fun h => ⟨⟨h.1.1.1,h.1.2.1⟩,h.1.1.2,h.1.2.2,h.2⟩,
      fun h => ⟨⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2.1⟩,h.2.2.2⟩⟩
  have upper : cutoff C * (∑ x ∈ P, badPairs (U x) good) ≤ S.card^2*n := by
    rw [claim,mul_sum]
    calc
      _ ≤ ∑ _ ∈ S ×ˢ S, n := by
        apply sum_le_sum
        intro p _
        by_cases g : good p.1 p.2
        · simp [z,g]
        have h : cutoff C * (P.filter fun x => r p.1 x ∧ r p.2 x).card < n := lt_of_not_ge g
        refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans h.le
        intro x hx
        obtain ⟨hx,h₁,h₂,_⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hx,h₁,h₂⟩
      _ = _ := by rw [sum_const,Nat.nsmul_eq_mul,card_product,sq]
  have lower : S.card*n ≤ C*∑ x ∈ P, (U x).card := by
    have cnt : (∑ i ∈ S, (P.filter (r i)).card) = ∑ x ∈ P, (U x).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := P) r
    rw [← cnt,mul_sum]
    simpa only [sum_const,Nat.nsmul_eq_mul] using sum_le_sum degrees
  have total : (∑ x ∈ P, (S.card^2 + cutoff C * badPairs (U x) good)) ≤
      ∑ x ∈ P, 2*C*S.card*(U x).card := by
    rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,← mul_sum,← mul_sum]
    calc
      _ ≤ n*S.card^2 + S.card^2*n := Nat.add_le_add (Nat.mul_le_mul_right _ pn) upper
      _ = (2*S.card)*(S.card*n) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ lower).trans_eq (by ring)
  obtain ⟨x,_,e⟩ := exists_le_of_sum_le hP total
  exact ⟨U x,filter_subset ..,e⟩

lemma trim (S U : Finset I) (good : I → I → Prop) {C : ℕ} (hc : 0 < C)
    (hs : S.Nonempty) (sub : U ⊆ S)
    (h : S.card^2 + cutoff C * badPairs U good ≤ 2*C*S.card*U.card) :
    ∃ A ⊆ S, S.card ≤ 4*C*A.card ∧
      ∀ a ∈ A, ∀ b ∈ A, S.card ≤ 4*C*(S.filter fun i => good a i ∧ good b i).card := by
  let m := S.card
  let d := fun i => (U.filter fun j => ¬ good i j).card
  let A := U.filter fun i => 8*C*d i ≤ m
  have hm : 0 < m := hs.card_pos
  have hu : m ≤ 2*C*U.card := by
    apply Nat.le_of_mul_le_mul_left _ hm
    exact (show m*m = S.card^2 from (sq _).symm).trans_le
      (((Nat.le_add_right _ _).trans h).trans_eq (by dsimp [m]; ring))
  have hb : 16*C*badPairs U good ≤ m*U.card := by
    apply Nat.le_of_mul_le_mul_left (c := 2*C) _ (by positivity)
    calc
      _ = cutoff C*badPairs U good := by unfold cutoff; ring
      _ ≤ 2*C*S.card*U.card := (Nat.le_add_left _ _).trans h
      _ = _ := by rw [mul_assoc]
  have half : U.card ≤ 2*A.card := by
    let X := U.filter fun i => ¬ 8*C*d i ≤ m
    have xu : A.card+X.card = U.card := card_filter_add_card_filter_not ..
    have loss : 2*X.card ≤ U.card := by
      apply Nat.le_of_mul_le_mul_left _ hm
      have b : (∑ i ∈ X, m) ≤ ∑ i ∈ X, 8*C*d i := by
        exact sum_le_sum fun i hi => (lt_of_not_ge (mem_filter.mp hi).2).le
      rw [sum_const,Nat.nsmul_eq_mul,← mul_sum] at b
      have le : (∑ i ∈ X, d i) ≤ badPairs U good := by
        rw [bad_rows]
        exact sum_le_sum_of_subset (filter_subset ..)
      calc
        _ = 2*(X.card*m) := by ring
        _ ≤ 2*(8*C*badPairs U good) := Nat.mul_le_mul_left _ (b.trans (Nat.mul_le_mul_left _ le))
        _ = 16*C*badPairs U good := by ring
        _ ≤ _ := hb
    omega
  refine ⟨A,Subset.trans (filter_subset ..) sub,
    (hu.trans (Nat.mul_le_mul_left _ half)).trans_eq (by ring),?_⟩
  intro a ha b hbb
  have da : 8*C*d a ≤ m := (mem_filter.mp ha).2
  have db : 8*C*d b ≤ m := (mem_filter.mp hbb).2
  let I' := S.filter fun i => good a i ∧ good b i
  have incl : U ⊆ I' ∪ (U.filter fun j => ¬good a j) ∪ (U.filter fun j => ¬good b j) := by
    intro i hi
    by_cases x : good b i
    · apply mem_union_left
      by_cases y : good a i
      · exact mem_union_left _ (mem_filter.mpr ⟨sub hi,y,x⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,y⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,x⟩)
  have up : U.card ≤ I'.card + d a + d b :=
    (card_le_card incl).trans ((card_union_le ..).trans
      (Nat.add_le_add_right (card_union_le ..) _))
  change m ≤ 4*C*I'.card
  have w := hu.trans (Nat.mul_le_mul_left _ up)
  nlinarith only [da,db,w]

theorem select (S : Finset I) (P : Finset X) (r : I → X → Prop) {n C : ℕ} (hc : 0 < C)
    (hs : S.Nonempty) (hP : P.Nonempty) (pn : P.card ≤ n)
    (degrees : ∀ i ∈ S, n ≤ C*(P.filter (r i)).card) :
    ∃ A ⊆ S, S.card ≤ 4*C*A.card ∧ ∀ a ∈ A, ∀ b ∈ A,
      S.card ≤ 4*C*(S.filter fun i =>
        linked P r (cutoff C) n a i ∧ linked P r (cutoff C) n b i).card := by
  obtain ⟨U,sub,h⟩ := sample S P r hP pn degrees
  exact trim S U _ hc hs sub h
end OrchardRoots.Overlap

-- RichMaps
/-
# Sublinearly many rich homotheties for capped sets

A homothety here can have any nonzero multiplier, including 1.
The result applies to real vector spaces of any dimension.
-/
namespace OrchardRoots.Homot
open Finset Products Overlap
open scoped Classical Pointwise

lemma count_inc {I X : Type*} (S : Finset I) (T : Finset X) (r : I → X → Prop) [∀ i x, Decidable (r i x)]
    {n C k : ℕ} (many : ∀ a ∈ S, n ≤ C * (T.filter (r a)).card)
    (few : ∀ x ∈ T, (S.filter fun a => r a x).card ≤ k) :
    n*S.card ≤ C*(T.card*k) := by
  have cnt : (∑ a ∈ S, (T.filter (r a)).card) =
      ∑ x ∈ T, (S.filter fun a => r a x).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := T) r
  calc
    _ = ∑ _ ∈ S, n := by rw [sum_const,Nat.nsmul_eq_mul,mul_comm]
    _ ≤ _ := sum_le_sum many
    _ = C * ∑ x ∈ T, (S.filter fun a => r a x).card := by rw [← mul_sum,cnt]
    _ ≤ _ := Nat.mul_le_mul_left _ (by
      simpa only [sum_const,Nat.nsmul_eq_mul] using sum_le_sum few)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
noncomputable section

def hits (P Q : Finset V) (g : Homot V) := P.filter fun x => g.atPoint x ∈ Q
def Rich (P Q : Finset V) (n C : ℕ) (g : Homot V) := n ≤ C*(hits P Q g).card

lemma rich_inv {P Q : Finset V} {n C : ℕ} {g : Homot V} (h : Rich P Q n C g) :
    Rich Q P n C g⁻¹ := by
  unfold Rich at *
  refine h.trans (Nat.mul_le_mul_left C (card_le_card_of_injOn g.atPoint ?_
    g.at_injective.injOn))
  intro x hx
  obtain ⟨a,b⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨b,by simpa using a⟩

lemma cap_image {P : Finset V} {k : ℕ} (cap : Capped P k) {I : Type*}
    (S : Finset I) (f : I → V) (inj : Set.InjOn f (↑S)) (sub : ∀ i ∈ S, f i ∈ P)
    (p v : V) (col : ∀ i ∈ S, ∃ t : ℝ, f i = p + t • v) :
    S.card ≤ k := by
  rw [← card_image_of_injOn inj]
  refine cap _ (image_subset_iff.mpr sub) p v ?_
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact col i hi

/-- Two matches of the same map determine parallel ordered segments.
A fixed first image therefore allows at most k second images. -/
theorem linear_bound {P Q : Finset V} {k n C : ℕ} (pn : P.card ≤ n)
    (qn : Q.card ≤ n) (cap : Capped Q k) (hn : 0 < n) (nc : 2*C ≤ n)
    {S : Finset (Homot V)} (many : ∀ g ∈ S, Rich P Q n C g) :
    S.card ≤ (2*C^2*k)*n := by
  let r := fun (g : Homot V) (z : (V × V) × V) =>
    z.1.1 ≠ z.1.2 ∧ g.atPoint z.1.1 = z.2 ∧ g.atPoint z.1.2 ∈ Q
  let T := (P ×ˢ P) ×ˢ Q
  have many' (g : Homot V) (hg : g ∈ S) : n^2 ≤ 2*C^2*(T.filter (r g)).card := by
    let H := hits P Q g
    have h : n ≤ C*H.card := many g hg
    have hc : 0 < C := Nat.pos_of_mul_pos_right (hn.trans_le h)
    have two : 2 ≤ H.card := Nat.le_of_mul_le_mul_left (by rw [mul_comm]; exact nc.trans h) hc
    have le : H.card^2 ≤ 2*H.offDiag.card := by
      rw [offDiag_card]
      have hd : 2*H.card ≤ H.card*H.card := Nat.mul_le_mul_right _ two
      rw [sq]
      omega
    have sub : H.offDiag.card ≤ (T.filter (r g)).card := by
      refine card_le_card_of_injOn (fun x => (x,g.atPoint x.1)) ?_
        (fun _ _ _ _ e => congrArg Prod.fst e)
      intro x hx
      obtain ⟨a,b,c⟩ := mem_offDiag.mp hx
      obtain ⟨ax,ay⟩ := mem_filter.mp a
      obtain ⟨bx,by'⟩ := mem_filter.mp b
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨ax,bx⟩,ay⟩,c,rfl,by'⟩
    calc
      _ ≤ (C*H.card)^2 := Nat.pow_le_pow_left h _
      _ = C^2*H.card^2 := mul_pow ..
      _ ≤ C^2*(2*(T.filter (r g)).card) := Nat.mul_le_mul_left _
        (le.trans (Nat.mul_le_mul_left _ sub))
      _ = _ := by ring
  have few (z : (V × V) × V) (_ : z ∈ T) :
      (S.filter fun g => r g z).card ≤ k := by
    refine cap_image cap _ (fun g => g.atPoint z.1.2) ?_
      (fun _ h => (mem_filter.mp h).2.2.2) z.2 (z.1.2-z.1.1) ?_
    · intro g hg h hh e
      obtain ⟨_,ne,a,_⟩ := mem_filter.mp hg
      exact eq_of_two ne (a.trans (mem_filter.mp hh).2.2.1.symm) e
    · intro g hg
      obtain ⟨_,_,a,_⟩ := mem_filter.mp hg
      refine ⟨g.scale,?_⟩
      rw [← a]
      simp [atPoint,smul_sub,add_assoc]
  have t : T.card ≤ (n*n)*n := by
    dsimp [T]
    rw [card_product,card_product]
    exact Nat.mul_le_mul (Nat.mul_le_mul pn pn) qn
  apply Nat.le_of_mul_le_mul_left (c := n^2) _ (by positivity)
  exact ((count_inc S T r (n:=n^2) (C:=2*C^2) (k:=k) many' few).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ t))).trans_eq (by ring)

/-- For maps on a line in parameter space, at most one input can have
a constant image. Count all other matches using the target's cap. -/
theorem rich_thin {P Q : Finset V} {k n C : ℕ} (pn : P.card ≤ n)
    (cap : Capped Q k) (hn : 0 < n) (nc : 2*C ≤ n)
    {S : Finset (Homot V)} (many : ∀ g ∈ S, Rich P Q n C g) :
    Thin S (2*C*k+1) := by
  intro T ts col
  obtain ⟨a,b,p,v,l⟩ := col
  by_cases deg : b = 0 ∧ v = 0
  · obtain ⟨rfl,rfl⟩ := deg
    refine le_trans (b := 1) (card_le_one.mpr ?_) (by omega)
    intro g hg h hh
    obtain ⟨_,s,u⟩ := l g hg
    obtain ⟨_,t,w⟩ := l h hh
    simp only [mul_zero,smul_zero,add_zero] at s t u w
    exact Homot.ext (s.trans t.symm) (u.trans w.symm)
  let r := fun (g : Homot V) (x : V) => g.atPoint x ∈ Q ∧ v + b • x ≠ 0
  have distinct {x y : V} (ex : v+b • x = 0) (ey : v+b • y = 0) : x = y := by
    have nz : b ≠ 0 := by
      intro e
      exact deg ⟨e,by simpa [e] using ex⟩
    have s : b • (x-y) = 0 := by
      rw [smul_sub]
      exact sub_eq_zero.mpr (add_left_cancel (ex.trans ey.symm))
    exact sub_eq_zero.mp ((smul_eq_zero.mp s).resolve_left nz)
  have many' (g : Homot V) (hg : g ∈ T) : n ≤ 2*C*(P.filter (r g)).card := by
    let Z := P.filter fun x => v+b • x = 0
    have sz : Z.card ≤ 1 :=
      card_le_one.mpr fun _ hx _ hy => distinct (mem_filter.mp hx).2 (mem_filter.mp hy).2
    have incl : hits P Q g ⊆ (P.filter (r g)) ∪ Z := by
      intro x hx
      obtain ⟨xm,xq⟩ := mem_filter.mp hx
      by_cases e : v+b • x = 0
      · exact mem_union_right _ (mem_filter.mpr ⟨xm,e⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨xm,xq,e⟩)
    have h := (show n ≤ C*(hits P Q g).card from many g (ts hg)).trans
      (Nat.mul_le_mul_left _ ((card_le_card incl).trans
        ((card_union_le ..).trans (Nat.add_le_add_left sz _))))
    nlinarith only [nc,h]
  have few (x : V) (_ : x ∈ P) : (T.filter fun g => r g x).card ≤ k := by
    have val {g : Homot V} {t : ℝ} (s : g.scale = a+t*b) (o : g.offset = p+t • v) :
        g.atPoint x = (p + a • x) + t • (v+b • x) := by
      rw [atPoint,s,o,add_smul,mul_smul,smul_add]
      ac_rfl
    refine cap_image cap _ (fun g => g.atPoint x) ?_
      (fun _ h => (mem_filter.mp h).2.1) (p+a • x) (v+b • x) ?_
    · intro g hg h hh e
      obtain ⟨gm,_,nz⟩ := mem_filter.mp hg
      obtain ⟨u,s,o⟩ := l g gm
      obtain ⟨w,t,d⟩ := l h (mem_filter.mp hh).1
      have eq : (u-w) • (v+b • x) = 0 := by
        rw [sub_smul]
        exact sub_eq_zero.mpr (add_left_cancel ((val s o).symm.trans (e.trans (val t d))))
      obtain rfl := sub_eq_zero.mp ((smul_eq_zero.mp eq).resolve_right nz)
      exact Homot.ext (s.trans t.symm) (o.trans d.symm)
    · intro g hg
      obtain ⟨t,s,o⟩ := l g (mem_filter.mp hg).1
      exact ⟨t,val s o⟩
  refine le_trans ?_ (Nat.le_succ _)
  apply Nat.le_of_mul_le_mul_left _ hn
  exact ((count_inc T P r (n:=n) (C:=2*C) (k:=k) many' few).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ pn))).trans_eq (by ring)

lemma rich_ratio {P Q : Finset V} {n C : ℕ} {a b : Homot V}
    (h : linked P (fun g x => g.atPoint x ∈ Q) C n a b) :
    Rich Q Q n C (a*b⁻¹) := by
  unfold Rich
  let r := fun g x => (g : Homot V).atPoint x ∈ Q
  have equate (p : V → Prop) (u v : DecidablePred p) : @filter _ p u P = @filter _ p v P :=
    congrArg (fun d => @filter _ p d P) (Subsingleton.elim _ _)
  have hh : n ≤ C * (P.filter fun x => r a x ∧ r b x).card := by
    exact le_trans h (Nat.mul_le_mul_left _ (congrArg card (equate (fun x =>
      r a x ∧ r b x) _ _)).le)
  refine hh.trans (Nat.mul_le_mul_left C (card_le_card_of_injOn b.atPoint ?_
    b.at_injective.injOn))
  intro x hx
  obtain ⟨_,am,bm⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨bm,by rw [mul_at,inv_at]; exact am⟩

theorem ratios {P Q : Finset V} {n C : ℕ} (S A : Finset (Homot V)) (sub : A ⊆ S)
    (paths : ∀ a ∈ A, ∀ b ∈ A, S.card ≤ 4*C*(S.filter fun i =>
      linked P (fun g x => g.atPoint x ∈ Q) (cutoff C) n a i ∧
      linked P (fun g x => g.atPoint x ∈ Q) (cutoff C) n b i).card) :
    S.card * (A*A⁻¹).card ≤ 4*C*((S*S⁻¹).filter (Rich Q Q n (cutoff C))).card^2 := by
  rw [sq]
  apply pairs_bound
  intro g hg
  obtain ⟨a,ha,u,hu,rfl⟩ := mem_mul.mp hg
  obtain ⟨b,hb,rfl⟩ := mem_inv.mp hu
  refine (paths a ha b hb).trans (Nat.mul_le_mul_left _ ?_)
  refine card_le_card_of_injOn (fun i => (a*i⁻¹,i*b⁻¹)) ?_
    (fun _ _ _ _ e => mul_right_cancel (congrArg Prod.snd e))
  intro i hi
  obtain ⟨im,ai,bi⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨?_,rich_ratio ai⟩,
    mem_filter.mpr ⟨?_,rich_ratio (linked_symm bi)⟩⟩,by dsimp; group⟩
  · exact mul_mem_mul (sub ha) (mem_inv.mpr ⟨i,im,rfl⟩)
  · exact mul_mem_mul im (mem_inv.mpr ⟨b,sub hb,rfl⟩)

def quotientBound (k C : ℕ) := (4*C^2*(2*(cutoff C)^2*k))^2+1

lemma quotient_size {n m a b t k C : ℕ} (hn : 0 < n)
    (ns : n ≤ C*m) (size : m ≤ 4*C*a) (step : m*b ≤ 4*C*t^2)
    (lin : t ≤ 2*(cutoff C)^2*k*n) : b ≤ quotientBound k C*a := by
  have u : n ≤ 4*C^2*a := (ns.trans (Nat.mul_le_mul_left _ size)).trans_eq (by ring)
  let c := 2*(cutoff C)^2*k
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    _ ≤ C*m*b := Nat.mul_le_mul_right _ ns
    _ = C*(m*b) := by ring
    _ ≤ C*(4*C*(c*n)^2) := Nat.mul_le_mul_left _
      (step.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lin _)))
    _ = (n*(4*C^2*c^2))*n := by dsimp [c]; ring
    _ ≤ (n*(4*C^2*c^2))*(4*C^2*a) := Nat.mul_le_mul_left _ u
    _ = n*((4*C^2*c)^2*a) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))

/-- An explicit size bound if at least n/C maps each match at least n/C inputs. -/
def threshold (k C : ℕ) :=
  2*cutoff C + 4*C^2*homotLimit (2*C*k+1) (quotientBound k C)

theorem finite_rich {P Q : Finset V} {k n C : ℕ} (pn : P.card ≤ n) (qn : Q.card ≤ n)
    (cp : Capped P k) (cq : Capped Q k) (hc : 0 < C)
    {S : Finset (Homot V)} (ns : n ≤ C*S.card)
    (many : ∀ g ∈ S, Rich P Q n C g) : n ≤ threshold k C := by
  by_cases small : n ≤ 2*cutoff C
  · exact small.trans (Nat.le_add_right ..)
  have hn : 0 < n := by omega
  have hs : S.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (hn.trans_le ns))
  have hP : P.Nonempty := by
    obtain ⟨g,hg⟩ := hs
    have s : 0 < C*(hits P Q g).card := hn.trans_le (many g hg)
    exact card_pos.mp ((Nat.pos_of_mul_pos_left s).trans_le (card_filter_le ..))
  let r := fun (g : Homot V) x => g.atPoint x ∈ Q
  have d : ∀ i ∈ S, n ≤ C*(@filter _ (r i) (fun x => Classical.propDecidable _) P).card := by
    intro i hi
    have eq : @filter _ (r i) (fun x => Classical.propDecidable _) P = hits P Q i := by
      unfold hits
      exact congrArg (fun inst => @filter _ (r i) inst P) (Subsingleton.elim _ _)
    rw [eq]
    exact many i hi
  obtain ⟨A,sub,size,paths⟩ := select S P r hc hs hP pn d
  have step := ratios (P:=P) (Q:=Q) (n:=n) (C:=C) S A sub paths
  have lin := linear_bound qn qn cq hn (not_le.mp small).le
    (S := (S*S⁻¹).filter (Rich Q Q n (cutoff C))) (fun _ h => (mem_filter.mp h).2)
  have upper := quotient_size hn ns size step lin
  have le : 2*C ≤ n := by
    have h : C ≤ C^2 := by nlinarith
    unfold cutoff at small
    omega
  have thin : Thin A⁻¹ (2*C*k+1) := by
    apply rich_thin qn cp hn le
    intro g hg
    obtain ⟨a,ha,rfl⟩ := mem_inv.mp hg
    exact rich_inv (many a (sub ha))
  have bound := small_quotient (Nat.succ_pos _) thin upper
  unfold threshold
  calc
    _ ≤ C*(4*C*A.card) := ns.trans (Nat.mul_le_mul_left _ size)
    _ = 4*C^2*A.card := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ bound).trans (Nat.le_add_left ..)

/-- For any fixed C and k, the number of n/C-rich homotheties is o(n).
The inputs and outputs may differ, and the dimension is arbitrary. -/
theorem rich_sparse (k C R : ℕ) (hc : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ P Q : Finset V, P.card ≤ n → Q.card ≤ n →
      Capped P k → Capped Q k → ∀ S : Finset (Homot V),
      (∀ g ∈ S, Rich P Q n C g) → R*S.card < n := by
  refine ⟨threshold k (max C R)+1,?_⟩
  intro n hn P Q pn qn cp cq S m
  by_contra! h
  have s : n ≤ max C R*S.card := h.trans (Nat.mul_le_mul_right _ (le_max_right ..))
  have t := finite_rich pn qn cp cq (lt_max_of_lt_left hc) s
    (fun g hg => (show n ≤ C*(hits P Q g).card from m g hg).trans
      (Nat.mul_le_mul_right _ (le_max_left ..)))
  omega

end
end OrchardRoots.Homot

-- MapIncidences
/-
# Few equal labels when coincidences define homotheties

A label in two lists must certify a hit of a specified homothety.
For a fixed list, only linearly many other lists may have a common label,
and distinct such lists must give distinct homotheties.
-/

namespace OrchardRoots.Homot
open Finset Products
open scoped Classical
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

lemma mem_hits {P Q : Finset V} {g : Homot V} {x : V} :
    x ∈ hits P Q g ↔ x ∈ P ∧ g.atPoint x ∈ Q := mem_filter

/-- Uniformly few matches from any linear-sized set of homotheties. -/
theorem incidence_sparse (k B C : ℕ) (hc : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ P Q : Finset V, P.card ≤ n → Q.card ≤ n →
      Capped P k → Capped Q k → ∀ S : Finset (Homot V), S.card ≤ B*n →
      C * (∑ g ∈ S, (hits P Q g).card) < n^2 := by
  let F := 2*C*(B+1)
  obtain ⟨N,hN⟩ := rich_sparse (V:=V) k F (2*C) (by unfold F; positivity)
  refine ⟨N+1,?_⟩
  intro n hn P Q pn qn cp cq S sn
  let A := S.filter (Rich P Q n F)
  have small : 2*C*A.card < n :=
    hN n (by omega) P Q pn qn cp cq A (fun _ h => (mem_filter.mp h).2)
  have bounded : F*(∑ g ∈ S, (hits P Q g).card) ≤ S.card*n + A.card*(F*n) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ g ∈ S, (n + if Rich P Q n F g then F*n else 0) := by
        apply sum_le_sum
        intro g _
        split
        · exact le_add_left (Nat.mul_le_mul_left _ ((card_filter_le ..).trans pn))
        · rename_i h
          rw [add_zero]
          exact (lt_of_not_ge h).le
      _ = _ := by rw [sum_add_distrib,← sum_filter]; simp [A]
  have pos : 0 < n := by omega
  have dbl : 2*C*(∑ g ∈ S, (hits P Q g).card) < 2*n^2 := by
    apply lt_of_mul_lt_mul_left (a := B+1) _ (by positivity)
    calc
      _ = F*(∑ g ∈ S, (hits P Q g).card) := by unfold F; ring
      _ ≤ _ := bounded
      _ ≤ B*n*n + A.card*(F*n) := Nat.add_le_add_right (Nat.mul_le_mul_right _ sn) _
      _ = B*n*n + (2*C*A.card)*((B+1)*n) := by unfold F; ring
      _ < B*n*n + n*((B+1)*n) :=
        Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right small (by positivity)) _
      _ ≤ _ := by nlinarith [sq_nonneg (n:ℤ)]
  rw [mul_assoc] at dbl
  exact lt_of_mul_lt_mul_left dbl (by decide)

/-- Count shared labels by the maps they force. The target sets and the
labels may vary with n. -/
theorem list_sparse {I Z : Type*} [DecidableEq Z] (k B M C : ℕ) (hm : 0 < M) (hc : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P : Finset V) (S : Finset I) (U : Finset Z) (p : I → Finset Z),
      P.card ≤ n → Capped P k → S.card ≤ n^2 → U.card ≤ M*n^2 →
      (∀ i ∈ S, p i ⊆ U) →
      (∀ i ∈ S, ∃ (T : Finset I) (g : I → Homot V), T.card ≤ B*n ∧ Set.InjOn g (↑T) ∧
        ∀ j ∈ S, (p i ∩ p j).Nonempty → j ∈ T ∧
          (p i ∩ p j).card ≤ (hits P P (g j)).card) →
      C * (∑ i ∈ S, (p i).card) < n^3 := by
  obtain ⟨N,hN⟩ := incidence_sparse (V := V) k B (C^2*M) (by positivity)
  refine ⟨N+1,?_⟩
  intro n hn P S U p pn cap sn un sub geom
  have pos : 0 < n := by omega
  let w := fun i j => (p i ∩ p j).card
  have row (i : I) (hi : i ∈ S) : C^2*M*(∑ j ∈ S, w i j) < n^2 := by
    obtain ⟨T,g,tb,inj,h⟩ := geom i hi
    have hit := hN n (by omega) P P pn pn cap cap (T.image g) (card_image_le.trans tb)
    rw [sum_image inj] at hit
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hit
    have le : (∑ j ∈ S, w i j) = ∑ j ∈ S.filter (fun j => (p i ∩ p j).Nonempty), w i j := by
      rw [sum_filter]
      refine sum_congr rfl fun j _ => ?_
      split
      · rfl
      · rename_i hj
        exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hj)
    rw [le]
    refine le_trans (sum_le_sum (g := fun j => (hits P P (g j)).card)
      (fun j hj => (h j (mem_filter.mp hj).1 (mem_filter.mp hj).2).2)) ?_
    exact sum_le_sum_of_subset (fun j hj => (h j (mem_filter.mp hj).1 (mem_filter.mp hj).2).1)
  have all : C^2*M*(∑ i ∈ S, ∑ j ∈ S, w i j) < n^4 := by
    rcases S.eq_empty_or_nonempty with e|ne
    · simp [e]; positivity
    rw [mul_sum]
    calc
      _ < ∑ _ ∈ S, n^2 := sum_lt_sum_of_nonempty ne row
      _ = S.card*n^2 := by rw [sum_const,Nat.nsmul_eq_mul]
      _ ≤ n^2*n^2 := Nat.mul_le_mul_right _ sn
      _ = _ := by ring
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  calc
    _ = C^2*(∑ i ∈ S, (p i).card)^2 := mul_pow ..
    _ ≤ C^2*((M*n^2)*(∑ i ∈ S, ∑ j ∈ S, w i j)) :=
      Nat.mul_le_mul_left _ ((overlap_sq S U p sub).trans (Nat.mul_le_mul_right _ un))
    _ = n^2*(C^2*M*(∑ i ∈ S, ∑ j ∈ S, w i j)) := by ring
    _ < n^2*n^4 := Nat.mul_lt_mul_of_pos_left all (by positivity)
    _ = _ := by ring

end OrchardRoots.Homot

-- DualCuts
/-
# Affine coordinates for spatial directions and their secants
-/
namespace OrchardRoots.Spatial
open Finset Homot
open scoped Classical
noncomputable section

abbrev Plane := ℝ × ℝ
abbrev Space := ℝ × Plane

def cut (Q : Finset Plane) (a b c : ℝ) :=
  Q.filter fun z => a*z.1+b*z.2=c

lemma line_parameter {a b c : ℝ} (ab : a ≠ 0 ∨ b ≠ 0) {z w x : Plane} (zw : z ≠ w)
    (hz : a*z.1+b*z.2=c) (hw : a*w.1+b*w.2=c) (hx : a*x.1+b*x.2=c) :
    ∃ t : ℝ, x = z + t • (w-z) := by
  by_cases f : w.1 = z.1
  · have s : w.2 ≠ z.2 := fun e => zw (Prod.ext f.symm e.symm)
    have zero : b*(w.2-z.2) = 0 := by rw [f] at hw; linarith
    obtain rfl := (mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr s)
    have nz : a ≠ 0 := ab.resolve_right (not_not.mpr rfl)
    have e : x.1 = z.1 := mul_left_cancel₀ nz (by linarith)
    refine ⟨(x.2-z.2)/(w.2-z.2),Prod.ext ?_ ?_⟩
    · simp [e,f]
    · change x.2 = z.2 + (x.2-z.2)/(w.2-z.2)*(w.2-z.2)
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr s)]
      ring
  · have nz : b ≠ 0 := by
      intro e
      have na : a ≠ 0 := ab.resolve_right (by simp [e])
      apply f
      exact mul_left_cancel₀ na (by rw [e] at hw hz; linarith)
    refine ⟨(x.1-z.1)/(w.1-z.1),Prod.ext ?_ ?_⟩
    · change x.1 = z.1 + (x.1-z.1)/(w.1-z.1)*(w.1-z.1)
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr f)]
      ring
    · change x.2 = z.2 + (x.1-z.1)/(w.1-z.1)*(w.2-z.2)
      have ne := sub_ne_zero.mpr f
      field_simp
      apply mul_left_cancel₀ nz
      linear_combination (w.1-z.1)*hx - (x.1-z.1)*hw + (x.1-w.1)*hz

/-- The only incidence input used in the spatial direction argument. -/
def SecantBound : Prop :=
  ∀ B : ℕ, 0 < B → ∃ M : ℕ, 0 < M ∧
    ∀ n : ℕ, 2*B ≤ n → ∀ Q : Finset Plane, Q.card ≤ n^2 →
      ∃ U : Finset (Finset Plane), U.card ≤ M*n ∧
        ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → n ≤ B*(cut Q a b c).card →
          cut Q a b c ∈ U

def lift (d : Plane) : Space := (1,d)
def dir (p r : Space) : Plane := (p.1-r.1)⁻¹ • (p.2-r.2)
def valid (D : Finset Plane) (p r : Space) : Prop :=
  p.1 ≠ r.1 ∧ dir p r ∈ D

lemma along {p r : Space} (h : p.1 ≠ r.1) :
    p-r = (p.1-r.1) • lift (dir p r) := by
  ext <;> simp [dir,lift,← mul_smul,sub_ne_zero.mpr h]

def sec (d e : Plane) : Plane :=
  let m := (e.2-d.2)/(e.1-d.1)
  (m,d.2-m*d.1)

def Through (z d : Plane) : Prop := d.2 = z.1*d.1 + z.2

lemma first (d e : Plane) : Through (sec d e) d := by
  unfold Through sec
  dsimp
  ring

lemma second {d e : Plane} (ne : d.1 ≠ e.1) : Through (sec d e) e := by
  unfold Through sec
  dsimp
  have h := sub_ne_zero.mpr ne.symm
  field_simp
  ring

lemma unique_sec {z w d e : Plane} (ne : d.1 ≠ e.1) (zd : Through z d)
    (ze : Through z e) (wd : Through w d) (we : Through w e) : z = w := by
  unfold Through at *
  have eq : z.1 = w.1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
    linarith
  exact Prod.ext eq (by rw [eq] at zd; linarith)

lemma through_line {T : Finset Plane} {z : Plane} (on : ∀ d ∈ T, Through z d) :
    ∀ d ∈ T, ∃ t : ℝ, d = ((0,z.2) : Plane) + t • ((1,z.1) : Plane) := by
  intro d hd
  refine ⟨d.1,Prod.ext (by simp) ?_⟩
  have h := on d hd
  unfold Through at h
  simp [h,add_comm,mul_comm]

/-- Restricting to a nonvertical family of direction pairs will cost at most k. -/
def separated (D : Finset Plane) : Prop := Set.InjOn (fun d : Plane => d.1) (↑D)
def secants (D : Finset Plane) := (D ×ˢ D).image fun z => sec z.1 z.2
def residue (p : Space) (z : Plane) := p.2.2-p.2.1*z.1-p.1*z.2

lemma res_lift (s : ℝ) (d : Plane) (z : Plane) :
    residue (s • lift d) z = s * residue (lift d) z := by
  simp [residue,lift]
  ring

lemma res_sub (p q : Space) (z : Plane) :
    residue (p-q) z = residue p z - residue q z := by
  simp [residue]
  ring

lemma zero_iff (d z : Plane) : residue (lift d) z = 0 ↔ Through z d := by
  simp only [residue,lift,Through]
  constructor <;> intro e <;> linarith

def pencil (D : Finset Plane) (p q : Space) :=
  cut (secants D) (p.2.1-q.2.1) (p.1-q.1) (p.2.2-q.2.2)

lemma mem_pencil {p q : Space} {D : Finset Plane} {z : Plane} :
    z ∈ pencil D p q ↔ z ∈ secants D ∧ residue p z = residue q z := by
  rw [pencil,cut,mem_filter]
  simp only [residue]
  constructor <;> intro h <;> exact ⟨h.1,by linarith [h.2]⟩

lemma sec_pencil {p q r : Space} {D : Finset Plane} (sep : separated D)
    (hp : valid D p r) (hq : valid D q r) (ne : dir p r ≠ dir q r) :
    sec (dir p r) (dir q r) ∈ pencil D p q := by
  refine mem_pencil.mpr ⟨mem_image.mpr ⟨(dir p r,dir q r),mem_product.mpr ⟨hp.2,hq.2⟩,rfl⟩,?_⟩
  let z := sec (dir p r) (dir q r)
  have h (x : Space) (m : x.1 ≠ r.1) (on : Through z (dir x r)) :
      residue x z = residue r z := by
    rw [← sub_eq_zero,← res_sub,along m,res_lift,(zero_iff ..).mpr on,mul_zero]
  exact (h p hp.1 (first ..)).trans (h q hq.1
    (second (fun e => ne (sep hp.2 hq.2 e)))).symm

end
end OrchardRoots.Spatial

-- SecantBound
/-
# From the checked Erdős 1069 solution to a dual-plane incidence estimate

This file uses the project's actual solution, renamed at import time, for
the bound on rich lines. It only invokes the proved API of the problem file.
-/
namespace OrchardRoots.Spatial
open Finset Erdos1069 EuclideanGeometry
open scoped Classical
noncomputable section

def coord : ℝ² ≃ₗ[ℝ] Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv.trans (LinearEquiv.finTwoArrow ℝ ℝ)

lemma cut_is_line (Q : Finset Plane) (a b c : ℝ) (ab : a ≠ 0 ∨ b ≠ 0)
    (sz : 2 ≤ (cut Q a b c).card) :
    ∃ L : AffineSubspace ℝ ℝ², IsLine L ∧
      cut Q a b c = Q.filter (fun x => coord.symm x ∈ L) := by
  obtain ⟨z,hz,w,hw,ne⟩ := one_lt_card.mp sz
  let L := line[ℝ,coord.symm z,coord.symm w]
  refine ⟨L,Erdos211.isLine_pair (coord.symm.injective.ne ne),?_⟩
  have ez := (mem_filter.mp hz).2
  have ew := (mem_filter.mp hw).2
  change a*z.1+b*z.2=c at ez
  change a*w.1+b*w.2=c at ew
  ext x
  unfold cut
  rw [mem_filter,mem_filter]
  refine and_congr_right fun _ => ?_
  constructor
  · intro e
    obtain ⟨t,eq⟩ := line_parameter ab ne ez ew e
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨t,?_⟩
    simp only [eq,AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,map_add,map_smul,map_sub]
    abel
  · intro h
    obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
    have eq := congrArg coord ht
    simp only [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,map_add,map_smul,map_sub,
      LinearEquiv.apply_symm_apply] at eq
    rw [← eq]
    change a * (t*(w.1-z.1)+z.1) + b*(t*(w.2-z.2)+z.2) = c
    linear_combination t*ew + (1-t)*ez

lemma upper_lines (B : ℕ) (hb : 0 < B) : ∃ M : ℕ, 0 < M ∧
    ∀ n ≥ 2*B, ∀ s : Finset ℝ², s.card = n^2 →
      (richLines s (n/B)).ncard ≤ M*n := by
  obtain ⟨C,hc,h⟩ := OMA.SzTrotterSolution
  obtain ⟨K,hK⟩ := exists_nat_gt C
  have kpos : 0 < K := by exact_mod_cast hc.trans hK
  refine ⟨K*(2*B)^3,by positivity,?_⟩
  intro n hn s card
  have two : 2 ≤ n/B := (Nat.le_div_iff_mul_le hb).mpr hn
  have hk : 0 < n/B := by omega
  have le : n ≤ 2*B*(n/B) := by
    have lt := (Nat.div_lt_iff_lt_mul hb).mp (show n/B < n/B+1 by omega)
    nlinarith [Nat.mul_le_mul_left B two]
  have hkn : ((n/B:ℕ):ℝ) ≤ Real.sqrt ((n^2:ℕ):ℝ) := by
    rw [Nat.cast_pow,Real.sqrt_sq (by positivity)]
    exact_mod_cast Nat.div_le_self n B
  have bound := (le_div_iff₀ (by positivity : 0 < ((n/B:ℕ):ℝ)^3)).mp
    (h _ _ _ card two hkn)
  have aux : (richLines s (n/B)).ncard*(n/B)^3 ≤ K*(n^2)^2 := by
    exact_mod_cast bound.trans (mul_le_mul_of_nonneg_right hK.le (by positivity))
  apply Nat.le_of_mul_le_mul_right (c := (n/B)^3) _ (by positivity)
  calc
    _ ≤ _ := aux
    _ = (K*n)*n^3 := by ring
    _ ≤ (K*n)*(2*B*(n/B))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
    _ = _ := by ring

theorem dual_bound : SecantBound := by
  intro B hb
  obtain ⟨M,hm,bound⟩ := upper_lines B hb
  refine ⟨M,hm,?_⟩
  intro n hn Q qn
  have two : 2 ≤ n/B := (Nat.le_div_iff_mul_le hb).mpr hn
  obtain ⟨s,sub,sz⟩ := Infinite.exists_superset_card_eq (Q.image coord.symm)
    (n^2) (card_image_le.trans qn)
  let F := richLines_finite s two
  let trace := fun L : AffineSubspace ℝ ℝ² => Q.filter fun x => coord.symm x ∈ L
  refine ⟨F.toFinset.image trace,card_image_le.trans ?_,?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ F]
    exact bound n hn _ sz
  intro a b c ab big
  have lo : n/B ≤ (cut Q a b c).card := by
    apply Nat.div_le_of_le_mul
    exact big
  obtain ⟨L,isline,eq⟩ := cut_is_line Q a b c ab (two.trans lo)
  refine mem_image.mpr ⟨L,Set.Finite.mem_toFinset _ |>.mpr ?_,eq.symm⟩
  refine ⟨isline,lo.trans ?_⟩
  have inc : (↑((cut Q a b c).image coord.symm) : Set ℝ²) ⊆
      (s : Set ℝ²) ∩ (L : Set ℝ²) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [eq] at hy
    obtain ⟨ym,yl⟩ := mem_filter.mp hy
    exact ⟨sub (mem_image_of_mem _ ym),yl⟩
  have u := Set.ncard_le_ncard inc (s.finite_toSet.inter_of_left _)
  simpa only [Set.ncard_coe_finset,card_image_of_injective _ coord.symm.injective] using u

end
end OrchardRoots.Spatial

-- SecantTypes
/-
# Counting ordered secants in a pencil

At most one endpoint of a nonvertical segment is exceptional for a
given pencil. From the other endpoint one can recover its secant line.
-/
namespace OrchardRoots.Spatial
open Finset Homot
open scoped Classical
noncomputable section

def chords (D Z : Finset Plane) :=
  (D ×ˢ D).filter fun de => de.1.1 ≠ de.2.1 ∧ sec de.1 de.2 ∈ Z

def readLine (a b c : ℝ) (d : Plane) :=
  let m := (c-b*d.2)/(a-b*d.1)
  (m,d.2-m*d.1)

lemma recover_line {a b c : ℝ} {z d : Plane} (h : Through z d)
    (m : a*z.1+b*z.2=c) (ne : a-b*d.1 ≠ 0) : readLine a b c d = z := by
  unfold Through at h
  have eq : (c-b*d.2)/(a-b*d.1) = z.1 := by
    apply (div_eq_iff ne).mpr
    linear_combination -m - b*h
  unfold readLine
  dsimp
  rw [eq]
  exact Prod.ext rfl (by dsimp; linarith)

lemma chords_bound {D Q : Finset Plane} {k : ℕ} (cap : Capped D k)
    {a b : ℝ} (ab : a ≠ 0 ∨ b ≠ 0) (c : ℝ) :
    (chords D (cut Q a b c)).card ≤ 2*D.card*k := by
  let atD := fun d => D.filter fun e => Through (readLine a b c d) e
  let B := fun d : Plane => (atD d).image fun e => (d,e)
  let T := D.biUnion B
  have sz : T.card ≤ D.card*k := by
    refine card_biUnion_le.trans ?_
    have localBound (d : Plane) (_ : d ∈ D) : (B d).card ≤ k := by
      refine card_image_le.trans (cap (atD d) (filter_subset ..) _ _
        (through_line (z := readLine a b c d) ?_))
      exact fun _ h => (mem_filter.mp h).2
    simpa only [sum_const,Nat.nsmul_eq_mul] using sum_le_sum localBound
  have member {d e z : Plane} (hd : d ∈ D) (he : e ∈ D)
      (p : Through z d) (q : Through z e) (m : a*z.1+b*z.2=c)
      (ne : a-b*d.1 ≠ 0) : (d,e) ∈ T := by
    refine mem_biUnion.mpr ⟨d,hd,mem_image.mpr ⟨e,mem_filter.mpr ⟨he,?_⟩,rfl⟩⟩
    rwa [recover_line p m ne]
  have inc : chords D (cut Q a b c) ⊆ T ∪ T.image Prod.swap := by
    rintro ⟨d,e⟩ h
    obtain ⟨hm,nz,inZ⟩ := mem_filter.mp h
    obtain ⟨hd,he⟩ := mem_product.mp hm
    have nz' : d.1 ≠ e.1 := nz
    have m := (mem_filter.mp inZ).2
    by_cases t : a-b*d.1 = 0
    · have ne : a-b*e.1 ≠ 0 := by
        intro u
        have bn : b ≠ 0 := by
          intro h
          have an := ab.resolve_right (by simp [h])
          exact an (by rw [h] at t; linarith)
        exact nz' (mul_left_cancel₀ bn (by linarith))
      exact mem_union_right _ (mem_image.mpr ⟨(e,d),
        member he hd (second nz') (first ..) m ne,rfl⟩)
    · exact mem_union_left _ (member hd he (first ..) (second nz') m t)
  exact (card_le_card inc).trans (((card_union_le ..).trans
    (Nat.add_le_add sz (card_image_le.trans sz))).trans_eq (by ring))

abbrev Key := Finset Plane × Plane × Plane

def codes (D : Finset Plane) (U : Finset (Finset Plane)) : Finset Key :=
  U.biUnion fun Z => (chords D Z).image fun x => (Z,x)

lemma codes_bound {D : Finset Plane} {k : ℕ} (cap : Capped D k)
    {U : Finset (Finset Plane)}
    (pencils : ∀ Z ∈ U, ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ Z = cut (secants D) a b c) :
    (codes D U).card ≤ U.card*(2*D.card*k) := by
  refine card_biUnion_le.trans ?_
  have sizes (Z : Finset Plane) (hz : Z ∈ U) :
      ((chords D Z).image fun x => (Z,x)).card ≤ 2*D.card*k := by
    obtain ⟨_,_,c,ab,rfl⟩ := pencils Z hz
    exact card_image_le.trans (chords_bound cap ab c)
  simpa only [sum_const,Nat.nsmul_eq_mul] using sum_le_sum sizes

lemma has_normal {p q : Space} {D : Finset Plane} (pq : p ≠ q)
    (ne : (pencil D p q).Nonempty) : p.2.1-q.2.1 ≠ 0 ∨ p.1-q.1 ≠ 0 := by
  by_contra! eq
  obtain ⟨r,s⟩ := eq
  obtain ⟨z,hz⟩ := ne
  have c : (p.2.1-q.2.1)*z.1+(p.1-q.1)*z.2=p.2.2-q.2.2 :=
    (mem_filter.mp hz).2
  exact pq (Prod.ext (sub_eq_zero.mp s) (Prod.ext (sub_eq_zero.mp r)
    (by rw [r,s] at c; linarith)))

theorem available_codes (st : SecantBound) (k B : ℕ) (hk : 0 < k) (hb : 0 < B) :
    ∃ M : ℕ, 0 < M ∧ ∀ n ≥ 2*B, ∀ D : Finset Plane, D.card ≤ n → Capped D k →
      ∃ U : Finset Key, U.card ≤ M*n^2 ∧
        ∀ (p q : Space), p ≠ q → n ≤ B*(pencil D p q).card →
          ∀ d ∈ D, ∀ e ∈ D, d.1 ≠ e.1 → sec d e ∈ pencil D p q →
            (pencil D p q,d,e) ∈ U := by
  obtain ⟨L,hL,thm⟩ := st B hb
  refine ⟨L*2*k,by positivity,?_⟩
  intro n hn D dn cap
  have qn : (secants D).card ≤ n^2 :=
    card_image_le.trans (by rw [card_product,sq]; exact Nat.mul_le_mul dn dn)
  obtain ⟨Z,sz,cov⟩ := thm n hn (secants D) qn
  let U := Z.filter fun u => ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ u = cut (secants D) a b c
  refine ⟨codes D U,?_,?_⟩
  · refine (codes_bound cap (U := U) (fun _ h => (mem_filter.mp h).2)).trans ?_
    have su : U.card ≤ L*n := (card_filter_le ..).trans sz
    exact (Nat.mul_le_mul su (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 dn))).trans_eq
      (by ring)
  intro p q pq big d hd e he ne h
  have m := has_normal pq (show (pencil D p q).Nonempty from ⟨_,h⟩)
  refine mem_biUnion.mpr ⟨pencil D p q,mem_filter.mpr ⟨cov _ _ _ m big,
    ⟨_,_,_,m,rfl⟩⟩,mem_image.mpr ⟨(d,e),mem_filter.mpr
    ⟨mem_product.mpr ⟨hd,he⟩,ne,h⟩,rfl⟩⟩

end
end OrchardRoots.Spatial

-- ParallelCopies
/-
# Repeating a triangle code fixes a homothety

The two marked directions and the pencil of secants constitute a code.
A second secant in the pencil fixes the ratio of the two lengths.
-/
namespace OrchardRoots.Spatial
open Finset Homot
open scoped Classical
noncomputable section

abbrev Base := Space × Space

def direction (x : Base) := dir x.1 x.2
def height (x : Base) := x.1.1 - x.2.1

def factor (x y : Base) :=
  if height x ≠ 0 ∧ height y ≠ 0 then height y / height x else 1

lemma factor_ne (x y : Base) : factor x y ≠ 0 := by
  unfold factor
  split
  · rename_i h
    exact div_ne_zero h.2 h.1
  · exact one_ne_zero

def move (x y : Base) : Homot Space :=
  ⟨factor x y,y.2 - factor x y • x.2,factor_ne x y⟩

lemma move_right (x y : Base) : (move x y).atPoint x.2 = y.2 := by
  change y.2 - factor x y • x.2 + factor x y • x.2 = y.2
  exact sub_add_cancel ..

lemma factor_eq {D : Finset Plane} {x y : Base}
    (vx : valid D x.1 x.2) (vy : valid D y.1 y.2) :
    factor x y * height x = height y := by
  have a : height x ≠ 0 := sub_ne_zero.mpr vx.1
  have b : height y ≠ 0 := sub_ne_zero.mpr vy.1
  rw [factor,if_pos ⟨a,b⟩,div_mul_cancel₀ _ a]

lemma move_eq {x y : Base} {p q : Space} (h : q - y.2 = factor x y • (p-x.2)) :
    (move x y).atPoint p = q := by
  change y.2 - factor x y • x.2 + factor x y • p = q
  rw [smul_sub] at h
  rw [← sub_add_cancel q y.2,h]
  module

lemma move_left {D : Finset Plane} {x y : Base}
    (vx : valid D x.1 x.2) (vy : valid D y.1 y.2)
    (e : direction x = direction y) : (move x y).atPoint x.1 = y.1 := by
  apply move_eq
  rw [along vy.1,along vx.1,← mul_smul]
  change height y • lift (direction y) = (factor x y * height x) • lift (direction x)
  rw [factor_eq vx vy,e]

lemma moves_injective {D : Finset Plane} {x : Base} (vx : valid D x.1 x.2)
    {T : Finset Base} (prop : ∀ y ∈ T, valid D y.1 y.2 ∧ direction x = direction y) :
    Set.InjOn (move x) (↑T) := by
  intro y hy z hz h
  obtain ⟨vy,ey⟩ := prop y hy
  obtain ⟨vz,ez⟩ := prop z hz
  exact Prod.ext (by rw [← move_left vx vy ey,h,move_left vx vz ez])
    (by rw [← move_right x y,h,move_right x z])

def code (x : Base) (q : Space) (D : Finset Plane) : Key :=
  (pencil D x.1 q,direction x,dir q x.2)

lemma ratio {D : Finset Plane} {x : Base} {q : Space} {z : Plane}
    (vx : valid D x.1 x.2) (vq : valid D q x.2) (m : z ∈ pencil D x.1 q) :
    height x * residue (lift (direction x)) z =
      (q.1-x.2.1) * residue (lift (dir q x.2)) z := by
  have h : residue (x.1-x.2) z = residue (q-x.2) z := by
    rw [res_sub,res_sub,(mem_pencil.mp m).2]
  rw [along vx.1,along vq.1,res_lift,res_lift] at h
  exact h

lemma ratio_nz {D : Finset Plane} {x : Base} {q : Space}
    (vx : valid D x.1 x.2) (vq : valid D q x.2)
    (ne : (direction x).1 ≠ (dir q x.2).1) (two : 2 ≤ (pencil D x.1 q).card) :
    ∃ z ∈ pencil D x.1 q, residue (lift (dir q x.2)) z ≠ 0 := by
  by_contra! h
  have eq (z : Plane) (mz : z ∈ pencil D x.1 q) : Through z (direction x) := by
    apply (zero_iff ..).mp
    have a := ratio vx vq mz
    rw [h z mz,mul_zero] at a
    exact (mul_eq_zero.mp a).resolve_left (sub_ne_zero.mpr vx.1)
  obtain ⟨u,hu,w,hw,uw⟩ := one_lt_card.mp two
  exact uw (unique_sec ne (eq u hu) ((zero_iff ..).mp (h u hu))
    (eq w hw) ((zero_iff ..).mp (h w hw)))

/-- Match the third vertex by the same homothety that matches the base. -/
theorem sync {D : Finset Plane} {x y : Base} {q q' : Space}
    (vx : valid D x.1 x.2) (vy : valid D y.1 y.2)
    (vq : valid D q x.2) (vq' : valid D q' y.2)
    (ne : (direction x).1 ≠ (dir q x.2).1) (two : 2 ≤ (pencil D x.1 q).card)
    (e : code x q D = code y q' D) :
    (move x y).atPoint q = q' := by
  have p : pencil D x.1 q = pencil D y.1 q' := congrArg Prod.fst e
  have d : direction x = direction y := congrArg (fun k => k.2.1) e
  have w : dir q x.2 = dir q' y.2 := congrArg (fun k => k.2.2) e
  obtain ⟨z,hz,r⟩ := ratio_nz vx vq ne two
  have a := ratio vx vq hz
  have b := ratio vy vq' (p ▸ hz : z ∈ pencil D y.1 q')
  rw [← d,← w,← factor_eq vx vy,mul_assoc,a,← mul_assoc] at b
  have eq := mul_right_cancel₀ r b
  apply move_eq
  rw [along vq'.1,along vq.1,w,← mul_smul,eq]

end
end OrchardRoots.Spatial

-- TriangleLists
/-
# Code lists indexed by actual ordered pairs of points
-/
namespace OrchardRoots.Spatial
open Finset Homot
open scoped Classical
noncomputable section

/-- A fixed direction from a fixed point costs at most the spatial cap. -/
lemma in_direction {P T : Finset Space} {k : ℕ} (cap : Capped P k) (sub : T ⊆ P)
    (p : Space) (d : Plane) (h : ∀ q ∈ T, ∃ s : ℝ, q-p = s • lift d) :
    T.card ≤ k := by
  apply cap T sub p (lift d)
  intro q hq
  obtain ⟨s,e⟩ := h q hq
  exact ⟨s,by rw [← e,add_sub_cancel]⟩

lemma fixed_start {P T : Finset Space} {k : ℕ} (cap : Capped P k) (sub : T ⊆ P)
    (p : Space) (d : Plane) (h : ∀ q ∈ T, p.1 ≠ q.1 ∧ dir p q = d) : T.card ≤ k := by
  apply in_direction cap sub p d
  intro q hq
  obtain ⟨a,b⟩ := h q hq
  exact ⟨-(p.1-q.1),by rw [neg_smul,← b,← along a,neg_sub]⟩

lemma fixed_end {P T : Finset Space} {k : ℕ} (cap : Capped P k) (sub : T ⊆ P)
    (r : Space) (d : Plane) (h : ∀ q ∈ T, q.1 ≠ r.1 ∧ dir q r = d) : T.card ≤ k := by
  apply in_direction cap sub r d
  intro q hq
  obtain ⟨a,b⟩ := h q hq
  exact ⟨q.1-r.1,by rw [← b,← along a]⟩

def active (D : Finset Plane) (n B : ℕ) (p q r : Space) : Prop :=
  valid D p r ∧ valid D q r ∧ dir p r ≠ dir q r ∧ n ≤ B*(pencil D p q).card

def options (D : Finset Plane) (n B : ℕ) (P : Finset Space) (x : Base) :=
  P.filter fun q => active D n B x.1 q x.2

def labels (D : Finset Plane) (n B : ℕ) (P : Finset Space) (x : Base) : Finset Key :=
  (options D n B P x).image fun q => code x q D

lemma options_bound {P : Finset Space} {D : Finset Plane} {k : ℕ} (cap : Capped P k)
    (n B : ℕ) (x : Base) :
    (options D n B P x).card ≤ k*(labels D n B P x).card := by
  apply card_le_mul_card_image
  intro z _
  refine fixed_end cap (Subset.trans (filter_subset ..) (filter_subset ..)) x.2 z.2.2 ?_
  intro q hq
  obtain ⟨u,e⟩ := mem_filter.mp hq
  have v : active D n B x.1 q x.2 := (mem_filter.mp u).2
  exact ⟨v.2.1.1,congrArg (fun s => s.2.2) e⟩

lemma options_rich {D : Finset Plane} {n B : ℕ} {p q r : Space} (hb : 0 < B)
    (large : 2*B ≤ n) (h : active D n B p q r) :
    2 ≤ (pencil D p q).card :=
  Nat.le_of_mul_le_mul_right ((large.trans h.2.2.2).trans_eq (Nat.mul_comm ..)) hb

lemma overlap {P : Finset Space} {D : Finset Plane} {n B : ℕ} (sep : separated D)
    (hb : 0 < B) (large : 2*B ≤ n) (x y : Base) :
    (labels D n B P x ∩ labels D n B P y).card ≤
      (hits P P (move x y)).card := by
  apply card_le_card_of_surjOn (fun q => code x q D)
  intro u hu
  obtain ⟨a,b⟩ := mem_inter.mp hu
  obtain ⟨q,hq,rfl⟩ := mem_image.mp a
  obtain ⟨w,hw,e⟩ := mem_image.mp b
  obtain ⟨qp,h⟩ := mem_filter.mp hq
  obtain ⟨wp,t⟩ := mem_filter.mp hw
  have non : (direction x).1 ≠ (dir q x.2).1 :=
    fun eq => h.2.2.1 (sep h.1.2 h.2.1.2 eq)
  have eq := sync h.1 t.1 h.2.1 t.2.1 non (options_rich hb large h) e.symm
  exact ⟨q,mem_hits.mpr ⟨qp,by rw [eq]; exact wp⟩,rfl⟩

def peers (P R : Finset Space) (D : Finset Plane) (x : Base) :=
  (P ×ˢ R).filter fun y =>
    valid D x.1 x.2 ∧ valid D y.1 y.2 ∧ direction x = direction y

lemma peers_bound (P R : Finset Space) {k : ℕ} (cap : Capped R k)
    (D : Finset Plane) (x : Base) :
    (peers P R D x).card ≤ k*P.card := by
  let S := peers P R D x
  refine (card_le_mul_card_image S (f := Prod.fst) k ?_).trans (Nat.mul_le_mul_left _
    (card_le_card (image_subset_iff.mpr fun _ h =>
      (mem_product.mp (mem_filter.mp h).1).1)))
  intro p _
  let T := S.filter fun y => y.1 = p
  have inj : Set.InjOn (fun y : Base => y.2) (↑T) := by
    intro y hy z hz e
    exact Prod.ext ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm) e
  rw [← card_image_of_injOn inj]
  refine fixed_start cap (image_subset_iff.mpr ?_) p (direction x) ?_
  · exact fun _ h => (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).2
  intro r hr
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hr
  obtain ⟨m,e⟩ := mem_filter.mp hy
  have h := (mem_filter.mp m).2
  rw [← e]
  exact ⟨h.2.1.1,h.2.2.symm⟩

lemma match_inj (P R : Finset Space) (D : Finset Plane) (x : Base) :
    Set.InjOn (move x) (↑(peers P R D x)) := by
  intro y hy z hz e
  have h := (mem_filter.mp hy).2
  exact moves_injective h.1
    (T := peers P R D x) (fun _ hu => (mem_filter.mp hu).2.2) hy hz e

lemma matching {P R : Finset Space} {D : Finset Plane} {n B : ℕ} (x y : Base)
    (hy : y ∈ P ×ˢ R) (h : (labels D n B P x ∩ labels D n B P y).Nonempty) :
    y ∈ peers P R D x := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨a,b⟩ := mem_inter.mp hu
  obtain ⟨q,hq,rfl⟩ := mem_image.mp a
  obtain ⟨w,hw,e⟩ := mem_image.mp b
  exact mem_filter.mpr ⟨hy,(mem_filter.mp hq).2.1,(mem_filter.mp hw).2.1,
    congrArg (fun l => l.2.1) e.symm⟩

theorem active_sparse (st : SecantBound) (k B C : ℕ) (hk : 0 < k) (hb : 0 < B) (hc : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P R : Finset Space) (D : Finset Plane),
      P.card ≤ n → R.card ≤ n → D.card ≤ n →
      Capped P k → Capped R k → Capped D k → separated D →
      C*(∑ x ∈ P ×ˢ R, (options D n B P x).card) < n^3 := by
  obtain ⟨M,hm,cov⟩ := available_codes st k B hk hb
  obtain ⟨N,hN⟩ := list_sparse (V:=Space) (I:=Base) (Z:=Key) k k M (C*k) hm (by positivity)
  refine ⟨max N (2*B),?_⟩
  intro n hn P R D pn rn dn cp cr cd sep
  have large := (le_max_right ..).trans hn
  obtain ⟨U,um,big⟩ := cov n large D dn cd
  have inside : ∀ x ∈ P ×ˢ R, labels D n B P x ⊆ U := by
    intro x _ t ht
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
    have h := (mem_filter.mp hq).2
    have ne : x.1 ≠ q := fun e => h.2.2.1 (by rw [e])
    exact big x.1 q ne h.2.2.2 _ h.1.2 _ h.2.1.2
      (fun e => h.2.2.1 (sep h.1.2 h.2.1.2 e))
      (sec_pencil sep h.1 h.2.1 h.2.2.1)
  have sn : (P ×ˢ R).card ≤ n^2 := by rw [card_product,sq]; exact Nat.mul_le_mul pn rn
  have bound := hN n ((le_max_left ..).trans hn) P (P ×ˢ R) U (labels D n B P)
    pn cp sn um inside (fun x _ => ⟨peers P R D x,move x,
      (peers_bound P R cr D x).trans (Nat.mul_le_mul_left k pn),match_inj P R D x,
      fun y hy h => ⟨matching x y hy h,overlap sep hb large x y⟩⟩)
  refine lt_of_le_of_lt ?_ bound
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  rw [mul_sum]
  exact sum_le_sum fun x _ => options_bound cp n B x

end
end OrchardRoots.Spatial

-- SharedDirections
/-
# Counting common neighbors of two spatial input points
-/
namespace OrchardRoots.Spatial
open Finset Products
open scoped Classical
noncomputable section

def neighbors (R : Finset Space) (D : Finset Plane) (p : Space) :=
  R.filter fun r => valid D p r

def common (R : Finset Space) (D : Finset Plane) (p q : Space) :=
  neighbors R D p ∩ neighbors R D q

def edges (P R : Finset Space) (D : Finset Plane) :=
  (P ×ˢ R).filter fun x => valid D x.1 x.2

lemma mem_common {R : Finset Space} {D : Finset Plane} {p q r : Space} :
    r ∈ common R D p q ↔ r ∈ R ∧ valid D p r ∧ valid D q r := by
  simp only [common,neighbors,mem_inter,mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩, fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩⟩

lemma collinear_exception {R : Finset Space} {D : Finset Plane} {k : ℕ} (cap : Capped R k)
    {p q : Space} (pq : p ≠ q) :
    ((common R D p q).filter fun r => dir p r = dir q r).card ≤ k := by
  apply cap _ (fun _ h => (mem_common.mp (mem_filter.mp h).1).1) p (p-q)
  intro r hr
  obtain ⟨m,e⟩ := mem_filter.mp hr
  obtain ⟨_,hp,hq⟩ := mem_common.mp m
  let u := p.1-r.1
  let v := q.1-r.1
  have a : p-r = u • lift (dir p r) := along hp.1
  have b : q-r = v • lift (dir p r) := by rw [e]; exact along hq.1
  have z : p-q = (u-v) • lift (dir p r) := by
    rw [sub_smul,← a,← b]
    module
  have uv : u-v ≠ 0 := by
    intro h
    apply pq
    rw [h,zero_smul] at z
    exact sub_eq_zero.mp z
  refine ⟨-(u/(u-v)),?_⟩
  rw [z,neg_smul,← mul_smul,div_mul_cancel₀ _ uv,← a]
  module

lemma same_secant {R : Finset Space} {D : Finset Plane} {k : ℕ} (cr : Capped R k)
    (cd : Capped D k) (p : Space) (z : Plane) :
    (R.filter fun r => valid D p r ∧ Through z (dir p r)).card ≤ k^2 := by
  let X := R.filter fun r => valid D p r ∧ Through z (dir p r)
  rw [sq]
  have le : (X.image (dir p)).card ≤ k := by
    refine cd _ (image_subset_iff.mpr (fun _ h => (mem_filter.mp h).2.1.2)) _ _
      (through_line (z:=z) ?_)
    intro x hx
    obtain ⟨r,h,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp h).2.2
  refine (card_le_mul_card_image X k (f := dir p) ?_).trans (Nat.mul_le_mul_left k le)
  intro d _
  apply fixed_start cr (Subset.trans (filter_subset ..) (filter_subset ..)) p d
  exact fun _ h => ⟨(mem_filter.mp (mem_filter.mp h).1).2.1.1,(mem_filter.mp h).2⟩

lemma local_bound {R : Finset Space} {D : Finset Plane} {k n B : ℕ} (cr : Capped R k)
    (cd : Capped D k) (sep : separated D) (rn : R.card ≤ n) (p q : Space) :
    B*(common R D p q).card ≤
      B*(R.filter (active D n B p q)).card + (B*k+n*k^2) + (if p=q then B*n else 0) := by
  by_cases eq : p = q
  · rw [if_pos eq]
    exact le_add_left (Nat.mul_le_mul_left _
      ((card_le_card (show common R D p q ⊆ R from fun _ h => (mem_common.mp h).1)).trans rn))
  rw [if_neg eq,add_zero]
  let T := (common R D p q).filter fun r => dir p r = dir q r
  let F := R.filter (active D n B p q)
  let E := (common R D p q).filter fun r => dir p r ≠ dir q r
  have a : T.card ≤ k := collinear_exception cr eq
  have z : (common R D p q).card ≤ T.card+E.card := by
    refine (card_le_card (t := T ∪ E) ?_).trans (card_union_le ..)
    intro r hr
    by_cases e : dir p r = dir q r
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,e⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hr,e⟩)
  have b : B*E.card ≤ B*F.card+n*k^2 := by
    by_cases big : n ≤ B*(pencil D p q).card
    · refine le_add_right (Nat.mul_le_mul_left _ (card_le_card ?_))
      intro r hr
      obtain ⟨m,h⟩ := mem_filter.mp hr
      obtain ⟨rm,hp,hq⟩ := mem_common.mp m
      exact mem_filter.mpr ⟨rm,hp,hq,h,big⟩
    let C := fun z => R.filter fun r => valid D p r ∧ Through z (dir p r)
    have inc : E ⊆ (pencil D p q).biUnion C := by
      intro r hr
      obtain ⟨m,h⟩ := mem_filter.mp hr
      obtain ⟨rm,hp,hq⟩ := mem_common.mp m
      exact mem_biUnion.mpr ⟨_,sec_pencil sep hp hq h,mem_filter.mpr ⟨rm,hp,first ..⟩⟩
    have sz : E.card ≤ (pencil D p q).card*k^2 := by
      refine (card_le_card inc).trans (card_biUnion_le.trans ?_)
      simpa only [sum_const,Nat.nsmul_eq_mul] using
        sum_le_sum (s := pencil D p q) (fun s _ => same_secant cr cd p s)
    apply le_add_left
    exact (Nat.mul_le_mul_left _ sz).trans
      (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (lt_of_not_ge big).le)
  change B*(common R D p q).card ≤ B*F.card + (B*k+n*k^2)
  have w := Nat.mul_le_mul_left B (z.trans (Nat.add_le_add_right a E.card))
  rw [mul_add] at w
  omega

lemma common_bound {P R : Finset Space} {D : Finset Plane} {k n B : ℕ} (cr : Capped R k)
    (cd : Capped D k) (sep : separated D) (pn : P.card ≤ n) (rn : R.card ≤ n) :
    B*(∑ p ∈ P, ∑ q ∈ P, (common R D p q).card) ≤
      B*(∑ x ∈ P ×ˢ R, (options D n B P x).card) + B*(k+1)*n^2 + k^2*n^3 := by
  have main : (∑ p ∈ P, ∑ q ∈ P, (R.filter (active D n B p q)).card) =
      ∑ x ∈ P ×ˢ R, (options D n B P x).card := by
    rw [sum_product]
    exact sum_congr rfl fun p _ => sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := P) (t := R) (active D n B p)
  have eqn : (∑ p ∈ P, ∑ q ∈ P, if p=q then B*n else 0) = P.card*(B*n) := by
    simp
  have le := sum_le_sum (s := P) (fun p _ => sum_le_sum (s := P)
    (fun q _ => local_bound (B:=B) cr cd sep rn p q))
  simp only [sum_add_distrib,← mul_sum,main,eqn] at le
  refine le.trans ?_
  simp only [sum_const,Nat.nsmul_eq_mul]
  nlinarith only [Nat.mul_le_mul_right (B*k+n*k^2) (Nat.mul_le_mul pn pn),
    Nat.mul_le_mul_right (B*n) pn]

lemma energy (P R : Finset Space) (D : Finset Plane) :
    (edges P R D).card^2 ≤ R.card * ∑ p ∈ P, ∑ q ∈ P, (common R D p q).card := by
  have e : (edges P R D).card = ∑ p ∈ P, (neighbors R D p).card := by
    simp only [edges,neighbors,card_filter,sum_product]
  rw [e]
  exact overlap_sq P R _ (fun _ _ => filter_subset ..)

end
end OrchardRoots.Spatial

-- DirectionBound
/-
# A conditional direction count in three-space

The incidence input is proved, separately, from the upstream Erdős 1069 file.
Here the threshold and all the discarded counts are uniform in the sample.
-/
namespace OrchardRoots.Spatial
open Finset
open scoped Classical

lemma combine {n C k B m t u : ℕ} (pos : 0 < n)
    (hb : 0 < B) (le : 4*C^2*k^2 ≤ B) (large : 4*C^2*(k+1) ≤ n)
    (cs : m^2 ≤ n*t) (count : B*t ≤ B*u+B*(k+1)*n^2+k^2*n^3)
    (few : 2*C^2*u < n^3) : C*m < n^2 := by
  have one : 4*C^2*(B*(k+1)*n^2) ≤ B*n^3 := by
    calc
      _ = (B*n^2)*(4*C^2*(k+1)) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ large).trans_eq (by ring)
  have two : 4*C^2*(k^2*n^3) ≤ B*n^3 := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ le
  have three : 4*C^2*(B*u) < 2*B*n^3 := by
    rw [show 4*C^2*(B*u) = 2*B*(2*C^2*u) by ring]
    exact Nat.mul_lt_mul_of_pos_left few (by positivity)
  have main : C^2*t < n^3 := by
    apply lt_of_mul_lt_mul_left (a := 4*B) _ (by positivity)
    calc
      _ = 4*C^2*(B*t) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ count
      _ < _ := by nlinarith only [one,two,three]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  calc
    _ = C^2*m^2 := mul_pow ..
    _ ≤ C^2*(n*t) := Nat.mul_le_mul_left _ cs
    _ = n*(C^2*t) := by ring
    _ < n*n^3 := Nat.mul_lt_mul_of_pos_left main pos
    _ = _ := by ring

/-- The case of directions with distinct abscissae. -/
theorem sparse_separated (st : SecantBound) (k C : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P R : Finset Space) (D : Finset Plane),
      P.card ≤ n → R.card ≤ n → D.card ≤ n →
      Capped P k → Capped R k → Capped D k → separated D →
      C*(edges P R D).card < n^2 := by
  let B := 4*C^2*k^2
  have hb : 0 < B := by unfold B; positivity
  obtain ⟨N,lim⟩ := active_sparse st k B (2*C^2) hk hb (by positivity)
  refine ⟨max N (4*C^2*(k+1)),?_⟩
  intro n hn P R D pn rn dn cp cr cd sep
  have large := (le_max_right ..).trans hn
  have pos : 0 < n := lt_of_lt_of_le (by positivity) large
  have few := lim n ((le_max_left ..).trans hn) P R D pn rn dn cp cr cd sep
  exact combine pos hb le_rfl large ((energy P R D).trans (Nat.mul_le_mul_right _ rn))
    (common_bound cr cd sep pn rn) few

lemma vertical_bound {D : Finset Plane} {k : ℕ} (cap : Capped D k) (x : ℝ) :
    (D.filter fun d => d.1 = x).card ≤ k := by
  apply cap _ (filter_subset ..) (x,0) (0,1)
  intro p hp
  refine ⟨p.2,?_⟩
  ext <;> simp [(mem_filter.mp hp).2]

/-- Keep a direction of maximum weight for each abscissa. -/
lemma separated_sublist (D : Finset Plane) {k : ℕ} (cap : Capped D k) (w : Plane → ℕ) :
    ∃ E ⊆ D, separated E ∧ (∑ d ∈ D, w d) ≤ k*∑ d ∈ E, w d := by
  let X := D.image fun d => d.1
  let F := fun x => D.filter fun d => d.1 = x
  have claim : ∀ x ∈ X, ∃ d ∈ F x, ∀ e ∈ F x, w e ≤ w d := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    exact exists_max_image _ w ⟨d,mem_filter.mpr ⟨hd,rfl⟩⟩
  choose! g hg high using claim
  have fst : ∀ x ∈ X, (g x).1 = x := fun _ hx => (mem_filter.mp (hg _ hx)).2
  have inj : Set.InjOn g (↑X) := by
    intro x hx y hy eq
    exact (fst x hx).symm.trans ((congrArg Prod.fst eq).trans (fst y hy))
  refine ⟨X.image g,image_subset_iff.mpr (fun _ h => (mem_filter.mp (hg _ h)).1),?_,?_⟩
  · intro d hd e he eq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    exact congrArg g ((fst x hx).symm.trans (eq.trans (fst y hy)))
  rw [sum_image inj, mul_sum]
  have sum : (∑ x ∈ X, ∑ d ∈ F x, w d) = ∑ d ∈ D, w d := by
    exact sum_fiberwise_of_maps_to (g := fun d : Plane => d.1)
      (fun _ h => mem_image_of_mem _ h) w
  rw [← sum]
  apply sum_le_sum
  intro x hx
  calc
    _ ≤ ∑ _ ∈ F x, w (g x) := sum_le_sum (high x hx)
    _ = (F x).card * w (g x) := by rw [sum_const,Nat.nsmul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (vertical_bound cap x)

/-- Edge weights respect the actual direction of each ordered pair. -/
lemma reduce_vertical (P R : Finset Space) {D : Finset Plane} {k : ℕ} (cap : Capped D k) :
    ∃ E ⊆ D, separated E ∧ (edges P R D).card ≤ k*(edges P R E).card := by
  let T := (P ×ˢ R).filter fun x => x.1.1 ≠ x.2.1
  let w := fun d => (T.filter fun x => direction x = d).card
  have count (Z : Finset Plane) : (∑ d ∈ Z, w d) = (edges P R Z).card := by
    refine (sum_card_fiberwise_eq_card_filter T Z direction).trans ?_
    congr 1
    rw [show T = (P ×ˢ R).filter (fun x => x.1.1 ≠ x.2.1) from rfl,filter_filter]
    unfold edges valid direction
    exact congrArg (fun inst => @filter _ (fun x : Base => x.1.1 ≠ x.2.1 ∧ dir x.1 x.2 ∈ Z)
      inst (P ×ˢ R)) (Subsingleton.elim _ _)
  obtain ⟨E,sub,sep,le⟩ := separated_sublist D cap w
  rw [count,count] at le
  exact ⟨E,sub,sep,le⟩

theorem direction_bound_of_secants (st : SecantBound) (k C : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P R : Finset Space) (D : Finset Plane),
      P.card ≤ n → R.card ≤ n → D.card ≤ n →
      Capped P k → Capped R k → Capped D k → C * (edges P R D).card < n^2 := by
  obtain ⟨N,h⟩ := sparse_separated st k (C*k) hk (by positivity)
  refine ⟨N,?_⟩
  intro n hn P R D pn rn dn cp cr cd
  obtain ⟨E,sub,sep,bound⟩ := reduce_vertical P R cd
  have ce : Capped E k := fun T ht => cd T (Subset.trans ht sub)
  have s := h n hn P R E pn rn ((card_le_card sub).trans dn) cp cr ce sep
  rw [mul_assoc] at s
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ bound) s

end OrchardRoots.Spatial

-- MarkedLifts
/-
# Bringing spatial directions back to marked points in the plane
-/
namespace OrchardRoots.Spatial
open Finset
open scoped Classical
noncomputable section

def weighted (s : Plane → ℝ) (x : Plane) : Space := s x • lift x

lemma weighted_injective {A : Finset Plane} {s : Plane → ℝ} (ns : ∀ x ∈ A, s x ≠ 0) :
    Set.InjOn (weighted s) (↑A) := by
  intro x hx y _ e
  have a : s x = s y := by simpa [weighted,lift] using congrArg Prod.fst e
  have b : s x • x = s y • y := congrArg Prod.snd e
  rw [← a] at b
  have r : s x • (x-y) = 0 := by rw [smul_sub,b,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp r).resolve_left (ns x hx))

/-- A projective lift of a collinear triple projects back to an affine line. -/
lemma project {x y z : Plane} {s : Plane → ℝ} {t : ℝ} (ns : s z ≠ 0)
    (e : weighted s z = weighted s x + t • (weighted s y - weighted s x)) :
    ∃ v : ℝ, z = x + v • (y-x) := by
  have a : s z = s x + t*(s y-s x) := by
    simpa [weighted,lift] using congrArg Prod.fst e
  have b : s z • z = s x • x + t • (s y • y-s x • x) := congrArg Prod.snd e
  have w : s z • (z-x) = (t*s y) • (y-x) := by
    rw [smul_sub,b,a]
    module
  refine ⟨(s z)⁻¹*(t*s y),?_⟩
  rw [mul_smul,← w,inv_smul_smul₀ ns]
  module

lemma reparametrize {V : Type*} [AddCommGroup V] [Module ℝ V] {x y z p v : V}
    (ne : x ≠ y) {s t u : ℝ} (a : x = p + s • v)
    (b : y = p + t • v) (c : z = p + u • v) :
    ∃ r : ℝ, z = x + r • (y-x) := by
  have h : t-s ≠ 0 := sub_ne_zero.mpr (fun h => ne (by rw [a,b,h]))
  refine ⟨(u-s)/(t-s),?_⟩
  have e : y-x = (t-s) • v := by rw [a,b]; module
  rw [e,← mul_smul,div_mul_cancel₀ _ h,a,c]
  module

theorem lift_cap {A : Finset Plane} {s : Plane → ℝ} {k : ℕ} (hk : 0 < k)
    (cap : Capped A k) (ns : ∀ x ∈ A, s x ≠ 0) :
    Capped (A.image (weighted s)) k := by
  intro T sub p v line
  let X := A.filter fun x => weighted s x ∈ T
  have size : T.card ≤ X.card := by
    apply card_le_card_of_surjOn (weighted s)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (sub hy)
    exact ⟨x,mem_filter.mpr ⟨hx,hy⟩,rfl⟩
  by_cases tiny : T.card ≤ 1
  · exact tiny.trans hk
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp ((not_le.mp tiny).trans_le size)
  obtain ⟨ax,tx⟩ := mem_filter.mp hx
  obtain ⟨ay,ty⟩ := mem_filter.mp hy
  have diff : weighted s x ≠ weighted s y := fun e => ne (weighted_injective ns ax ay e)
  refine size.trans (cap X (filter_subset ..) x (y-x) ?_)
  intro z hz
  obtain ⟨az,tz⟩ := mem_filter.mp hz
  obtain ⟨_,a⟩ := line _ tx
  obtain ⟨_,b⟩ := line _ ty
  obtain ⟨_,c⟩ := line _ tz
  obtain ⟨_,e⟩ := reparametrize diff a b c
  exact project (ns z az) e

/-- Equality of the two scaled displacements puts the middle mark
in the projective direction of the difference of the lifts. -/
lemma weighted_edge {A : Finset Plane} {s t : Plane → ℝ} {x z y : Plane}
    (ax : x ∈ A) (az : z ∈ A) (ay : y ∈ A) (ne : x ≠ z) (sx : s x ≠ 0)
    (eq : s x • (x-y) = t z • (z-y)) :
    (weighted s x,weighted t z) ∈ edges (A.image (weighted s)) (A.image (weighted t)) A := by
  have nz : s x - t z ≠ 0 := by
    intro e
    have d : s x • (x-z) = 0 := by
      rw [← sub_eq_zero.mp e] at eq
      rw [show x-z = (x-y)-(z-y) by module,smul_sub,eq,sub_self]
    exact ne (sub_eq_zero.mp ((smul_eq_zero.mp d).resolve_left sx))
  have h : (weighted s x).1 - (weighted t z).1 = s x - t z := by simp [weighted,lift]
  have d : (weighted s x).2 - (weighted t z).2 = (s x - t z) • y := by
    change s x • x - t z • z = _
    linear_combination (norm := module) eq
  have e : dir (weighted s x) (weighted t z) = y := by
    rw [dir,h,d,inv_smul_smul₀ nz]
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ ax,mem_image_of_mem _ az⟩,
    sub_ne_zero.mp ?_,?_⟩
  · rwa [h]
  · rw [e]
    exact ay

/-- A set of ordered endpoint pairs with separated weights. -/
def agreements (A : Finset Plane) (s t : Plane → ℝ) : Finset (Plane × Plane) :=
  (A ×ˢ A).filter fun xz => xz.1 ≠ xz.2 ∧
    ∃ y ∈ A, s xz.1 • (xz.1-y) = t xz.2 • (xz.2-y)

theorem agreement_bound {A : Finset Plane} {s t : Plane → ℝ}
    (ns : ∀ x ∈ A, s x ≠ 0) (nt : ∀ x ∈ A, t x ≠ 0) :
    (agreements A s t).card ≤ (edges (A.image (weighted s)) (A.image (weighted t)) A).card := by
  refine card_le_card_of_injOn (fun xz => (weighted s xz.1,weighted t xz.2)) ?_ ?_
  · intro a ha
    obtain ⟨mem,ne,y,ay,eq⟩ := mem_filter.mp ha
    obtain ⟨ax,az⟩ := mem_product.mp mem
    exact weighted_edge ax az ay ne (ns _ ax) eq
  intro a ha b hb e
  obtain ⟨ax,az⟩ := mem_product.mp (mem_filter.mp ha).1
  obtain ⟨bx,bz⟩ := mem_product.mp (mem_filter.mp hb).1
  exact Prod.ext (weighted_injective ns ax bx (congrArg Prod.fst e))
    (weighted_injective nt az bz (congrArg Prod.snd e))

end
end OrchardRoots.Spatial

-- Spatial
/-
# Spatial directions with a line cap

All three sets have at most n points, with at most k on any affine line.
A pair contributes if its nonzero difference is a scalar multiple of (1,d)
for one of the marked directions d. The same point may lie in both sets.

The bound is uniform over all three sets. The only geometric incidence
theorem imported here is the checked solution of Erdős 1069.
-/
namespace OrchardRoots.Spatial
open Finset
open scoped Classical

theorem mem_edges {P R : Finset Space} {D : Finset Plane} {p r : Space} :
    (p,r) ∈ edges P R D ↔ p ∈ P ∧ r ∈ R ∧
      ∃ d ∈ D, ∃ t : ℝ, t ≠ 0 ∧ p-r = t • lift d := by
  rw [edges,mem_filter,mem_product]
  constructor
  · rintro ⟨⟨hp,hr⟩,h⟩
    exact ⟨hp,hr,dir p r,h.2,p.1-r.1,sub_ne_zero.mpr h.1,along h.1⟩
  · rintro ⟨hp,hr,d,hd,t,nt,eq⟩
    have fst : p.1-r.1 = t := by simpa [lift] using congrArg Prod.fst eq
    have snd : p.2-r.2 = t • d := congrArg Prod.snd eq
    have e : dir p r = d := by rw [dir,fst,snd,inv_smul_smul₀ nt]
    exact ⟨⟨hp,hr⟩,sub_ne_zero.mp (fst ▸ nt),e.symm ▸ hd⟩

theorem direction_sparse (k C : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P R : Finset Space) (D : Finset Plane),
      P.card ≤ n → R.card ≤ n → D.card ≤ n →
      Capped P k → Capped R k → Capped D k → C * (edges P R D).card < n^2 :=
  direction_bound_of_secants dual_bound k C hk hc

/-- Apply the estimate directly to the original planar points.
The independent weights on the two endpoint roles may be chosen
after seeing the full point set. No regularity is assumed. -/
theorem agreement_sparse (k C : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset Plane, A.card ≤ n → Capped A k →
      ∀ s t : Plane → ℝ, (∀ x ∈ A, s x ≠ 0) → (∀ x ∈ A, t x ≠ 0) →
      C*(agreements A s t).card < n^2 := by
  obtain ⟨N,hN⟩ := direction_sparse k C hk hc
  refine ⟨N,?_⟩
  intro n hn A an cap s t ns nt
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (agreement_bound ns nt))
    (hN n hn _ _ _ (card_image_le.trans an) (card_image_le.trans an) an
      (lift_cap hk cap ns) (lift_cap hk cap nt) cap)

end OrchardRoots.Spatial

-- Infinitesimal
/-
# Infinitesimal motion of two independent coordinates

A point of a characteristic zero field extension can be moved to first order
in any prescribed direction on a tuple of algebraically independent entries.
The coefficient field stays fixed. This uses the lifting property for a
square-zero ideal, with no bound on the transcendence degree of the extension.
-/

namespace OrchardRoots.Motion
open TrivSqZeroExt MvPolynomial
noncomputable section

variable {K L : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]

lemma field_smooth (K L : Type*) [Field K] [CharZero K] [Field L] [Algebra K L] :
    Algebra.FormallySmooth K L := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K L
  have := hs.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

open scoped IntermediateField.algebraAdjoinAdjoin in
lemma smooth_adjoin (K : Type*) [Field K] [CharZero K] [Algebra K L] (s : Set L) :
    Algebra.FormallySmooth (Algebra.adjoin K s) L := by
  have : Algebra.FormallySmooth (Algebra.adjoin K s) (IntermediateField.adjoin K s) :=
    .of_isLocalization (nonZeroDivisors _)
  have := field_smooth (IntermediateField.adjoin K s) L
  exact Algebra.FormallySmooth.comp _ (IntermediateField.adjoin K s) _

abbrev Dual (T : Type*) := TrivSqZeroExt T T

lemma extend_dual {B : Type*} [CommRing B] [Algebra B L] [Algebra.FormallySmooth B L]
    (g : B →+* Dual L) (hg : ∀ x, (g x).fst = algebraMap B L x) :
    ∃ f : L →+* Dual L, (∀ x, (f x).fst = x) ∧
      ∀ x, f (algebraMap B L x) = g x := by
  let : Algebra B (Dual L) := g.toAlgebra
  let π : Dual L →ₐ[B] L :=
    { (fstHom L L L).toRingHom with
      commutes' := hg }
  have hp : Function.Surjective π := fun x => ⟨(x,0),rfl⟩
  have hn : IsNilpotent (RingHom.ker (π : Dual L →+* L)) :=
    ⟨2,kerIdeal_sq L L⟩
  let F := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id B L) π hp hn
  exact ⟨F.toRingHom,fun x => Algebra.FormallySmooth.liftOfSurjective_apply
    (AlgHom.id B L) π hp hn x, F.commutes⟩

theorem free_motion {ι : Type*} {x : ι → L} (h : AlgebraicIndependent K x)
    (v : ι → L) :
    ∃ f : L →+* Dual L, (∀ y, (f y).fst = y) ∧
      (∀ a : K, (f (algebraMap K L a)).snd = 0) ∧ ∀ i, (f (x i)).snd = v i := by
  let u : ι → Dual L := fun i => (x i,v i)
  let g := (aeval (R := K) u).comp h.aevalEquiv.symm.toAlgHom
  have e : (fstHom K L L).comp (aeval u) = (aeval (R := K) x) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    rfl
  have tr : ∀ a, (g.toRingHom a).fst = algebraMap (Algebra.adjoin K (Set.range x)) L a := by
    intro a
    obtain ⟨p,rfl⟩ := h.aevalEquiv.surjective a
    change ((fstHom K L L).comp (aeval u)) (h.aevalEquiv.symm (h.aevalEquiv p)) = _
    rw [AlgEquiv.symm_apply_apply,e]
    exact (h.aevalEquiv_apply_coe p).symm
  have := smooth_adjoin K (Set.range x)
  obtain ⟨f,hf,ef⟩ := extend_dual g.toRingHom tr
  refine ⟨f,hf,?_,?_⟩
  · intro a
    have eq := ef (algebraMap K _ a)
    rw [← IsScalarTower.algebraMap_apply] at eq
    rw [eq]
    change (g _).snd = 0
    rw [g.commutes]
    rfl
  · intro i
    have eq := ef (h.aevalEquiv (X i))
    change f (↑(h.aevalEquiv (X i))) = aeval u (h.aevalEquiv.symm (h.aevalEquiv (X i))) at eq
    rw [h.aevalEquiv_apply_coe,aeval_X,AlgEquiv.symm_apply_apply,aeval_X] at eq
    rw [eq]
    rfl
end
end OrchardRoots.Motion

-- AvoidCurve
/-
# Choosing a point generic over varying coefficients

Suppose that for every d we can choose a sample whose designated pair
of coordinates escapes every nonzero real polynomial of degree at most d.
The sample can depend on d. The field of coefficients in the conclusion
contains *all* sequences of parameters that depend only on d. The chosen
pair is algebraically independent over that field.
-/

namespace OrchardRoots.Motion
open MvPolynomial Filter
open scoped Classical
noncomputable section

abbrev Curve := MvPolynomial (Fin 2) ℝ
abbrev Family := MvPolynomial (Fin 2) (ℕ → ℝ)

def spec (p : Family) (n : ℕ) : Curve :=
  MvPolynomial.map (Pi.evalRingHom (fun _ : ℕ => ℝ) n) p

def cost (s : Finset Family) := ∑ p ∈ s, p.totalDegree

lemma select_point {X : Type} (S : ℕ → Set X) (x : X → Fin 2 → ℝ)
    (esc : ∀ n, ∀ F : Curve, F ≠ 0 → F.totalDegree ≤ n →
      ∃ t ∈ S n, eval (x t) F ≠ 0) (s : Finset Family) :
    ∃ t ∈ S (cost s), ∀ p ∈ s, spec p (cost s) ≠ 0 →
      eval (x t) (spec p (cost s)) ≠ 0 := by
  let T := s.filter fun p => spec p (cost s) ≠ 0
  let F := ∏ p ∈ T, spec p (cost s)
  have nz : F ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ h => (Finset.mem_filter.mp h).2
  have small : F.totalDegree ≤ cost s := by
    refine (totalDegree_finsetProd T _).trans ?_
    calc
      _ ≤ ∑ p ∈ T, p.totalDegree := by
        exact Finset.sum_le_sum fun p _ => Finset.sup_mono
          (support_map_subset (Pi.evalRingHom (fun _ : ℕ => ℝ) (cost s)) p)
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
  obtain ⟨t,ht,e⟩ := esc _ F nz small
  unfold F at e
  rw [map_prod] at e
  exact ⟨t,ht,fun p hp hn => Finset.prod_ne_zero_iff.mp e p
    (Finset.mem_filter.mpr ⟨hp,hn⟩)⟩

abbrev Tests := Finset Family

def observer : Ultrafilter Tests := Ultrafilter.of atTop

abbrev along : Filter Tests := (observer : Ultrafilter Tests)

abbrev Limit := Germ along ℝ

def sample (f : Tests → ℝ) : Limit := Germ.ofFun f

def coeffField : Subfield Limit where
  carrier := Set.range fun f : ℕ → ℝ => sample (f ∘ cost)
  zero_mem' := ⟨0,rfl⟩
  one_mem' := ⟨1,rfl⟩
  add_mem' := by rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩; exact ⟨f+g,rfl⟩
  mul_mem' := by rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩; exact ⟨f*g,rfl⟩
  neg_mem' := by rintro _ ⟨f,rfl⟩; exact ⟨-f,rfl⟩
  inv_mem' := by rintro _ ⟨f,rfl⟩; exact ⟨f⁻¹,rfl⟩

def param : (ℕ → ℝ) →+* coeffField where
  toFun f := ⟨sample (f ∘ cost),f,rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma onto : Function.Surjective param := by
  rintro ⟨_,f,rfl⟩
  exact ⟨f,rfl⟩

lemma test (p : Family) : ∀ᶠ s in along, p ∈ s :=
  (eventually_ge_atTop ({p} : Finset Family)).filter_mono
    (Ultrafilter.of_le atTop) |>.mono fun _ h => h (Finset.mem_singleton_self p)

lemma pass (x : Tests → Fin 2 → ℝ) (p : Family) :
    aeval (fun i => sample fun s => x s i) (MvPolynomial.map param p) =
    sample fun s => eval (x s) (spec p (cost s)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [map_C, aeval_C, spec, eval_C]; rfl
  | add p q hp hq => simp only [spec, map_add, hp, hq]; rfl
  | mul_X p i h => simp only [spec, map_mul, map_X, aeval_X, eval_X, h]; rfl

lemma generic {X : Type} (S : ℕ → Set X) (x : X → Fin 2 → ℝ)
    (esc : ∀ n, ∀ F : Curve, F ≠ 0 → F.totalDegree ≤ n →
      ∃ t ∈ S n, eval (x t) F ≠ 0) :
    ∃ y : Tests → X, (∀ s, y s ∈ S (cost s)) ∧
      AlgebraicIndependent (↥coeffField) (fun i => sample fun s => x (y s) i) := by
  choose y hy good using select_point S x esc
  refine ⟨y,hy,algebraicIndependent_iff.mpr ?_⟩
  intro F zero
  obtain ⟨p,rfl⟩ := map_surjective param onto F
  rw [pass (fun s => x (y s))] at zero
  have he : ∀ᶠ s in along, eval (x (y s)) (spec p (cost s)) = 0 :=
    (Germ.coe_eq (g := fun _ => 0)).mp zero
  ext m
  rw [coeff_map, coeff_zero]
  change sample (coeff m p ∘ cost) = sample (fun _ => 0)
  apply Germ.coe_eq.mpr
  filter_upwards [he, test p] with s hs hp
  have ez := not_ne_iff.mp (mt (good s p hp) (not_not.mpr hs))
  have h := congrArg (coeff m) ez
  rw [spec,coeff_map,coeff_zero] at h
  exact h

end
end OrchardRoots.Motion

-- MovingJoins
/-
# First-order motions that keep fixed joins concurrent

For each fixed number of opposite lists and each slot there is a single
bounded-degree exceptional curve. Outside that curve we can give this slot
any prescribed velocity and move the rest of its list to keep all
concurrence equations true to first order. The other lists remain fixed.
-/

namespace OrchardRoots.Motion
open Filter TrivSqZeroExt MvPolynomial
open scoped Classical
noncomputable section

abbrev Pt (R : Type*) := R × R
abbrev P := Pt ℝ
abbrev D := Dual ℝ

variable {ι : Type} {R S : Type*} [CommRing R] [CommRing S]

def wedge (v w : Pt R) := v.1*w.2-v.2*w.1

def trio (x z : ι → Pt R) (i j h : ι) :=
  wedge (x i) (z i) * wedge (x j - z j) (x h - z h) +
  wedge (x j) (z j) * wedge (x h - z h) (x i - z i) +
  wedge (x h) (z h) * wedge (x i - z i) (x j - z j)

def perspective (x z : ι → Pt R) := ∀ i j h, trio x z i j h = 0

def moving (x u : ι → P) (i : ι) : Pt D :=
  (((x i).1,(u i).1), ((x i).2,(u i).2))

def admissible (x z u : ι → P) : Prop := perspective (moving x u) (moving z 0)

def atPt (x : P) : Fin 2 → ℝ := ![x.1,x.2]

def onPt (f : R →+* S) (x : ι → Pt R) (i : ι) : Pt S :=
  (f (x i).1, f (x i).2)

lemma trio_map (f : R →+* S) (x z : ι → Pt R) (i j h : ι) :
    trio (onPt f x) (onPt f z) i j h = f (trio x z i j h) := by
  simp [trio, wedge, onPt]

lemma perspective_map (f : R →+* S) {x z : ι → Pt R} (e : perspective x z) :
    perspective (onPt f x) (onPt f z) := by
  intro i j h
  rw [trio_map, e i j h, map_zero]

def sampled (x : Tests → ι → P) (i : ι) : Pt Limit :=
  (sample fun s => (x s i).1, sample fun s => (x s i).2)

lemma sampled_eq (x z : Tests → ι → P) (i j h : ι) :
    trio (sampled x) (sampled z) i j h = sample (fun s => trio (x s) (z s) i j h) :=
  rfl

def joined (x : Tests → D) : Dual Limit :=
  (sample (fun s => (x s).fst),sample (fun s => (x s).snd))

lemma joined_mul (x y : Tests → D) : joined (fun s => x s * y s) = joined x * joined y := rfl
lemma joined_add (x y : Tests → D) : joined (fun s => x s + y s) = joined x + joined y := rfl
lemma joined_sub (x y : Tests → D) : joined (fun s => x s - y s) = joined x - joined y := rfl

lemma joined_zero {x : Tests → D} (hz : joined x = 0) :
    ∀ᶠ s in along, x s = 0 := by
  have a : ∀ᶠ s in along, (x s).fst = 0 := (Germ.coe_eq (g := fun _ => 0)).mp
    (congrArg TrivSqZeroExt.fst hz)
  have b : ∀ᶠ s in along, (x s).snd = 0 := (Germ.coe_eq (g := fun _ => 0)).mp
    (congrArg TrivSqZeroExt.snd hz)
  filter_upwards [a,b] with s ha hb
  exact TrivSqZeroExt.ext ha hb

def row (x u : Tests → ι → P) (i : ι) : Pt (Dual Limit) :=
  (((sampled x i).1,(sampled u i).1), ((sampled x i).2,(sampled u i).2))

lemma joined_trio (x z u : Tests → ι → P) (i j h : ι) :
    trio (row x u) (row z 0) i j h =
      joined (fun s => trio (moving (x s) (u s)) (moving (z s) 0) i j h) := rfl

lemma param_eq (f : Limit →+* Dual Limit)
    (hf : ∀ a : Limit, (f a).fst = a)
    (hc : ∀ b : ↥coeffField, (f (algebraMap (↥coeffField) Limit b)).snd = 0)
    (z : ℕ → ι → P) :
    onPt f (sampled (z ∘ cost)) = row (z ∘ cost) 0 := by
  funext i
  refine Prod.ext (TrivSqZeroExt.ext (hf _) ?_) (TrivSqZeroExt.ext (hf _) ?_)
  · exact hc (param fun n => (z n i).1)
  · exact hc (param fun n => (z n i).2)

lemma representative (f : Limit →+* Dual Limit)
    (hf : ∀ a : Limit, (f a).fst = a) (x : Tests → ι → P) :
    ∃ u, onPt f (sampled x) = row x u := by
  have exists_rep (a : Limit) : ∃ g : Tests → ℝ, a = sample g :=
    Germ.inductionOn a fun g => ⟨g,rfl⟩
  choose g hg using exists_rep
  refine ⟨fun s i => (g (f (sampled x i).1).snd s, g (f (sampled x i).2).snd s),?_⟩
  funext i
  exact Prod.ext (TrivSqZeroExt.ext (hf _) (hg _)) (TrivSqZeroExt.ext (hf _) (hg _))

variable {J : Type}

def stuck (z : J → ι → P) (i : ι) (x : ι → P) :=
  (∀ b, perspective x (z b)) ∧ ∃ v : P, ∀ u : ι → P, u i = v → ¬ ∀ b, admissible x (z b) u

lemma pass_joins [Finite ι] [Finite J] (x : Tests → ι → P) (z : ℕ → J → ι → P)
    (hx : ∀ s b, perspective (x s) (z (cost s) b))
    (f : Limit →+* Dual Limit) (hf : ∀ a : Limit, (f a).fst = a)
    (hc : ∀ b : ↥coeffField, (f (algebraMap (↥coeffField) Limit b)).snd = 0)
    (u : Tests → ι → P) (hu : onPt f (sampled x) = row x u) :
    ∀ᶠ s in along, ∀ b, admissible (x s) (z (cost s) b) (u s) := by
  refine eventually_all.mpr fun b => ?_
  let w : ℕ → ι → P := fun n => z n b
  have hp : perspective (sampled x) (sampled (w ∘ cost)) := by
    intro i j h
    rw [sampled_eq]
    apply (Germ.coe_eq (g := fun _ => 0)).mpr
    exact Eventually.of_forall fun s => hx s b i j h
  have hy := perspective_map f hp
  rw [hu,param_eq f hf hc w] at hy
  unfold admissible perspective
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun h => ?_
  exact joined_zero ((joined_trio x (w ∘ cost) u i j h).symm.trans (hy i j h))

theorem exceptional_curve [Finite ι] (J : Type) [Finite J] (i : ι) :
    ∃ d : ℕ, ∀ z : J → ι → P, ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      ∀ x, stuck z i x → eval (atPt (x i)) F = 0 := by
  by_contra! bad
  choose z esc using bad
  obtain ⟨x,hx,g⟩ := generic (fun n => {x | stuck (z n) i x}) (fun x => atPt (x i)) esc
  change ∀ s, stuck (z (cost s)) i (x s) at hx
  choose v hv using fun s => (hx s).2
  obtain ⟨f,hf,hc,e⟩ := free_motion g (fun j => sample fun s => atPt (v s) j)
  obtain ⟨u,hu⟩ := representative f hf x
  have eq : sampled u i = (sample (fun s => (v s).1),sample (fun s => (v s).2)) := by
    have a := congrArg (fun p => (p i).1.snd) hu
    have b := congrArg (fun p => (p i).2.snd) hu
    exact Prod.ext (a.symm.trans (e 0)) (b.symm.trans (e 1))
  have ev : ∀ᶠ s in along, u s i = v s := by
    have e1 : ∀ᶠ s in along, (u s i).1 = (v s).1 := Germ.coe_eq.mp (congrArg Prod.fst eq)
    have e2 : ∀ᶠ s in along, (u s i).2 = (v s).2 := Germ.coe_eq.mp (congrArg Prod.snd eq)
    filter_upwards [e1,e2] with s h1 h2
    exact Prod.ext h1 h2
  obtain ⟨s,hs,h⟩ := (ev.and (pass_joins x z (fun s => (hx s).1) f hf hc u hu)).exists
  exact hv s _ hs h

end
end OrchardRoots.Motion

-- JoinTests
/-
# Only boundedly many independent families of first-order concurrence tests
-/

namespace OrchardRoots.Motion
open Submodule
open scoped Classical
noncomputable section

variable {A B ι : Type}

/-- A family of functions in a common finite-dimensional space. -/
def limited (F : A → B → D) : Prop :=
  ∃ W : Submodule ℝ (B → D), W.FG ∧ ∀ a, F a ∈ W

lemma limited.const (F : B → D) : limited (fun _ : A => F) :=
  ⟨_,fg_span_singleton _, fun _ => mem_span_singleton_self F⟩

lemma limited.sel [Finite ι] (p : B → ι) (u : A → ι → ℝ) :
    limited fun a b => TrivSqZeroExt.inl (R := ℝ) (M := ℝ) (u a (p b)) := by
  let h := (TrivSqZeroExt.inlAlgHom ℝ ℝ ℝ).toLinearMap
  let f : (ι → ℝ) →ₗ[ℝ] (B → D) :=
    { toFun := fun v b => h (v (p b))
      map_add' := by intro x y; funext b; exact h.map_add _ _
      map_smul' := by intro c x; funext b; exact h.map_smul _ _ }
  exact ⟨_,fg_range f, fun a => ⟨u a,rfl⟩⟩

lemma limited.add {F G : A → B → D} (f : limited F) (g : limited G) :
    limited (fun a b => F a b + G a b) := by
  obtain ⟨U,hu,fu⟩ := f
  obtain ⟨V,hv,gv⟩ := g
  exact ⟨_,hu.sup hv, fun a => add_mem_sup (fu a) (gv a)⟩

lemma limited.sub {F G : A → B → D} (f : limited F) (g : limited G) :
    limited (fun a b => F a b - G a b) := by
  obtain ⟨U,hu,fu⟩ := f
  obtain ⟨V,hv,gv⟩ := g
  exact ⟨_,hu.sup hv, fun a => (U ⊔ V).sub_mem (mem_sup_left (fu a)) (mem_sup_right (gv a))⟩

lemma limited.mul {F G : A → B → D} (f : limited F) (g : limited G) :
    limited (fun a b => F a b * G a b) := by
  obtain ⟨U,hu,fu⟩ := f
  obtain ⟨V,hv,gv⟩ := g
  exact ⟨_,hu.mul hv, fun a => mul_mem_mul (fu a) (gv a)⟩

def two (F : A → B → Pt D) : Prop :=
  (limited fun a b => (F a b).1) ∧ limited fun a b => (F a b).2

lemma two.const (F : B → Pt D) : two (fun _ : A => F) :=
  ⟨limited.const _,limited.const _⟩

lemma two.fixed [Finite ι] (p : B → ι) :
    two (fun z : ι → P => fun b => moving z 0 (p b)) :=
  ⟨limited.sel p (fun z : ι → P => fun i => (z i).1),
    limited.sel p (fun z : ι → P => fun i => (z i).2)⟩

lemma two.sub {F G : A → B → Pt D} (f : two F) (g : two G) :
    two fun a b => F a b - G a b :=
  ⟨f.1.sub g.1, f.2.sub g.2⟩

lemma two.det {F G : A → B → Pt D} (f : two F) (g : two G) :
    limited fun a b => wedge (F a b) (G a b) :=
  (f.1.mul g.2).sub (f.2.mul g.1)

abbrev Probe (ι : Type) := (ι → Pt D) × ι × ι × ι

def tests (z : ι → P) (a : Probe ι) : D :=
  trio a.1 (moving z 0) a.2.1 a.2.2.1 a.2.2.2

theorem limited_tests (ι : Type) [Finite ι] : limited (tests (ι := ι)) := by
  have one (i j h : Probe ι → ι) :
      limited fun z : ι → P => fun a : Probe ι =>
        wedge (a.1 (i a)) (moving z 0 (i a)) *
          wedge (a.1 (j a) - moving z 0 (j a)) (a.1 (h a) - moving z 0 (h a)) :=
    ((two.const _).det (two.fixed i)).mul
      (((two.const _).sub (two.fixed j)).det ((two.const _).sub (two.fixed h)))
  exact ((one (·.2.1) (·.2.2.1) (·.2.2.2)).add
    (one (·.2.2.1) (·.2.2.2) (·.2.1))).add (one (·.2.2.2) (·.2.1) (·.2.2.1))

lemma test_span {T : Set (ι → P)} {x z u : ι → P}
    (hz : tests z ∈ span ℝ (tests '' T)) (h : ∀ w ∈ T, admissible x w u) :
    admissible x z u := by
  intro i j k
  let a : Probe ι := (moving x u,i,j,k)
  change tests z a = 0
  generalize tests z = v at hz ⊢
  induction hz using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v,hv,rfl⟩ := hw
    exact h v hv i j k
  | zero => rfl
  | add b c _ _ b0 c0 => simp [b0,c0]
  | smul r b _ b0 => simp [b0]

end
end OrchardRoots.Motion

-- SpanSelection
/-
# Extracting a common list of tests on actual edges

Let a simple bipartite graph on at most n vertices per side have at least
n²/C edges. Give each right vertex a vector in a fixed finite-dimensional
space. Retain a positive fraction of the edges and select at most the
dimension many right vertices. The selected vertices are adjacent to
every retained left vertex in the original graph. Their vectors span the
vector of every retained right vertex.
-/

namespace OrchardRoots.Motion
open Finset Submodule
open scoped Classical
noncomputable section

variable {I X Z V : Type} [AddCommGroup V] [Module ℝ V]

theorem many_neighbors {S : Finset I} {n : ℕ} (x : I → X) (z : I → Z)
    (ne : S.Nonempty) (xn : (S.image x).card ≤ n) (zn : (S.image z).card ≤ n)
    (pair : ∀ u ∈ S, ∀ v ∈ S, x u = x v → z u = z v → u = v) :
    ∃ b ∈ S.image z, ∃ T ⊆ S, S.card^2 ≤ n^2 * T.card ∧
      ∀ u ∈ T, ∃ v ∈ S, x v = x u ∧ z v = b := by
  let fiber := fun a => S.filter (fun u => x u = a)
  let hits := fun b => S.filter fun u => b ∈ (fiber (x u)).image z
  have hm : Set.MapsTo x (↑S) (↑(S.image x)) := fun _ hu => mem_image_of_mem _ hu
  have hf (a : X) : ((fiber a).image z).card = (fiber a).card := by
    apply card_image_of_injOn
    intro u hu v hv e
    obtain ⟨us,ue⟩ := mem_filter.mp hu
    obtain ⟨vs,ve⟩ := mem_filter.mp hv
    exact pair u us v vs (ue.trans ve.symm) e
  have hh : ∑ b ∈ S.image z, (hits b).card =
      ∑ a ∈ S.image x, (fiber a).card^2 := by
    calc
      _ = ∑ u ∈ S, ((S.image z).filter fun b => b ∈ (fiber (x u)).image z).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (fun b u => b ∈ (fiber (x u)).image z)
      _ = ∑ u ∈ S, (fiber (x u)).card := by
        refine sum_congr rfl fun u _ => ?_
        rw [← hf]
        congr 1
        ext b
        rw [mem_filter,and_iff_right_iff_imp]
        exact fun h => Finset.image_mono z (filter_subset ..) h
      _ = _ := by
        rw [← sum_fiberwise_of_maps_to' hm (fun a => (fiber a).card)]
        exact sum_congr rfl fun a _ => by rw [sum_const, smul_eq_mul, sq]
  obtain ⟨b,hb,hmax⟩ := (S.image z).exists_max_image (fun b => (hits b).card) (ne.image _)
  refine ⟨b,hb,hits b,filter_subset ..,?_,?_⟩
  · have cs := sum_mul_sq_le_sq_mul_sq (S.image x) (fun _ => (1:ℕ))
      (fun a => (fiber a).card)
    simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at cs
    calc
      _ = (∑ a ∈ S.image x, (fiber a).card)^2 := congrArg (· ^ 2) (card_eq_sum_card_fiberwise hm)
      _ ≤ _ := cs
      _ ≤ n * (n * (hits b).card) := by
        rw [← hh]
        exact Nat.mul_le_mul xn ((sum_le_sum hmax).trans
          (by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ zn))
      _ = _ := by ring
  intro u hu
  obtain ⟨v,hv,eq⟩ := mem_image.mp (mem_filter.mp hu).2
  exact ⟨v,(mem_filter.mp hv).1,(mem_filter.mp hv).2,eq⟩

def generated (f : Z → V) (B : Finset Z) := span ℝ (f '' (B : Set Z))

lemma gen_finite (f : Z → V) (B : Finset Z) : Module.Finite ℝ (generated f B) :=
  Module.Finite.of_fg (fg_span ((finite_toSet B).image f))

lemma gen_step (f : Z → V) (B : Finset Z) {b : Z} (h : f b ∉ generated f B) :
    Module.finrank ℝ (generated f B) < Module.finrank ℝ (generated f (insert b B)) := by
  have := gen_finite f (insert b B)
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (span_mono (Set.image_mono (coe_subset.mpr (subset_insert ..)))) ?_
  exact fun e => h (e (subset_span ⟨b,mem_insert_self ..,rfl⟩))

lemma gen_max (f : Z → V) (B : Finset Z)
    (W : Submodule ℝ V) [Module.Finite ℝ W] (h : ∀ b, f b ∈ W) :
    Module.finrank ℝ (generated f B) ≤ Module.finrank ℝ W := by
  apply Submodule.finrank_mono
  apply span_le.mpr
  rintro _ ⟨b,_,rfl⟩
  exact h b

def budget : ℕ → ℕ → ℕ
  | 0, C => 2*C
  | m+1, C => max (2*C) (budget m ((2*C)^2))

theorem budget_pos (m C : ℕ) (h : 0 < C) : 0 < budget m C := by
  cases m <;> rw [budget]
  · omega
  · exact lt_max_of_lt_left (by omega)

lemma kept_size {n C s t : ℕ} (hn : 0 < n) (d : n^2 ≤ 2*C*s) (h : s^2 ≤ n^2*t) :
    n^2 ≤ (2*C)^2*t := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
  calc
    _ = (n^2)^2 := by ring
    _ ≤ (2*C*s)^2 := Nat.pow_le_pow_left d _
    _ = (2*C)^2*s^2 := by ring
    _ ≤ (2*C)^2 * (n^2*t) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

theorem select_aux (x : I → X) (z : I → Z) (f : Z → V) (W : Submodule ℝ V)
    [Module.Finite ℝ W] (hw : ∀ b, f b ∈ W) (good : I → Z → Prop)
    (respect : ∀ u v, x u = x v → good v (z v) → good u (z v))
    {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ∀ (B : Finset Z) (S : Finset I) (C : ℕ),
      Module.finrank ℝ W ≤ Module.finrank ℝ (generated f B) + m →
      n^2 ≤ C * S.card → (S.image x).card ≤ n → (S.image z).card ≤ n →
      (∀ u ∈ S, ∀ v ∈ S, x u = x v → z u = z v → u = v) →
      (∀ u ∈ S, good u (z u)) → (∀ u ∈ S, ∀ b ∈ B, good u b) →
      ∃ H : Finset Z, H.card ≤ B.card + m ∧ ∃ T ⊆ S, n^2 ≤ budget m C * T.card ∧
        ∀ u ∈ T, f (z u) ∈ generated f H ∧ ∀ b ∈ H, good u b := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro B S C dim dense xn zn pair hs hb
    let cover := fun u => f (z u) ∈ generated f B
    by_cases many : n^2 ≤ 2*C * (S.filter cover).card
    · refine ⟨B,Nat.le_add_right .., S.filter cover, filter_subset .., ?_, ?_⟩
      · refine many.trans (Nat.mul_le_mul_right _ ?_)
        cases m <;> simp [budget]
      intro u hu
      exact ⟨(mem_filter.mp hu).2, hb u (mem_filter.mp hu).1⟩
    let R := S.filter fun u => ¬ cover u
    have sub : R ⊆ S := filter_subset ..
    have dr : n^2 ≤ 2*C * R.card := by
      have count : (S.filter cover).card + R.card = S.card := card_filter_add_card_filter_not _
      have e := Nat.mul_le_mul_left 2 dense
      rw [← count,Nat.mul_add] at e
      rw [mul_assoc] at many ⊢
      omega
    have ne : R.Nonempty := by
      by_contra! he
      rw [he,card_empty,mul_zero] at dr
      exact (by positivity : 0 < n^2).not_ge dr
    have xb := (card_le_card (image_mono x sub)).trans xn
    have zb := (card_le_card (image_mono z sub)).trans zn
    obtain ⟨b,bb,T,st,mass,adj⟩ := many_neighbors x z ne xb zb
      (fun u hu v hv => pair u (sub hu) v (sub hv))
    have step : f b ∉ generated f B := by
      obtain ⟨u,hu,rfl⟩ := mem_image.mp bb
      exact (mem_filter.mp hu).2
    have inc := gen_step f B step
    have mx := gen_max f (insert b B) W hw
    cases m with
    | zero => omega
    | succ m =>
      have ts := st.trans sub
      have more : ∀ u ∈ T, ∀ a ∈ insert b B, good u a := by
        intro u hu a ha
        rcases mem_insert.mp ha with rfl | old
        · obtain ⟨v,hv,e,rfl⟩ := adj u hu
          exact respect u v e.symm (hs v (sub hv))
        exact hb u (ts hu) _ old
      obtain ⟨H,hH,U,su,dm,ok⟩ := ih m (Nat.lt_succ_self _) (insert b B) T ((2*C)^2)
        (by omega) (kept_size hn dr mass) ((card_le_card (image_mono x ts)).trans xn)
        ((card_le_card (image_mono z ts)).trans zn)
        (fun u hu v hv => pair u (ts hu) v (ts hv)) (fun u hu => hs u (ts hu)) more
      refine ⟨H,?_,U,su.trans ts,dm.trans (Nat.mul_le_mul_right _ ?_),ok⟩
      · have := card_insert_le b B
        omega
      rw [budget]
      exact le_max_right ..

theorem select_generators {S : Finset I} {n C : ℕ} (hn : 0 < n)
    (x : I → X) (z : I → Z) (f : Z → V) (W : Submodule ℝ V) [Module.Finite ℝ W]
    (hw : ∀ b, f b ∈ W) (rel : X → Z → Prop)
    (dense : n^2 ≤ C * S.card) (xn : (S.image x).card ≤ n) (zn : (S.image z).card ≤ n)
    (pair : ∀ u ∈ S, ∀ v ∈ S, x u = x v → z u = z v → u = v)
    (hs : ∀ u ∈ S, rel (x u) (z u)) :
    ∃ H : Finset Z, H.card ≤ Module.finrank ℝ W ∧
      ∃ T ⊆ S, n^2 ≤ budget (Module.finrank ℝ W) C * T.card ∧
        ∀ u ∈ T, f (z u) ∈ generated f H ∧ ∀ b ∈ H, rel (x u) b := by
  simpa only [card_empty,zero_add] using
    select_aux x z f W hw (fun u => rel (x u)) (fun u v e h => e.symm ▸ h)
      hn (Module.finrank ℝ W) ∅ S C (Nat.le_add_left _ _) dense xn zn pair hs (by simp)

end
end OrchardRoots.Motion

-- Prepared
/-
# A bounded number of fixed columns suffices for the motion test

Every selected column is an actual neighbor of all retained rows.
Padding by zero lists imposes no constraint.
-/

namespace OrchardRoots.Motion
open Finset
open scoped Classical
noncomputable section

variable {I ι J : Type}

def prepared (x z : I → ι → P) (anchors : J → ι → P) (a : I) : Prop :=
  (∀ b, perspective (x a) (anchors b)) ∧
  ∀ u, (∀ b, admissible (x a) (anchors b) u) → admissible (x a) (z a) u

lemma pad {X : Type} [Zero X] {m : ℕ} (B : Finset X) (le : B.card ≤ m) :
    ∃ g : Fin m → X, (∀ b ∈ B, ∃ i, g i = b) ∧ ∀ i, g i ∈ B ∨ g i = 0 := by
  obtain ⟨e⟩ : Nonempty (↥B ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa using le)
  let g := Function.extend e (fun a : ↥B => a.val) (fun _ => (0:X))
  have h (v : ↥B) : g (e v) = v.val := e.injective.extend_apply _ _ _
  refine ⟨g,fun b hb => ⟨e ⟨b,hb⟩,h ⟨b,hb⟩⟩,?_⟩
  intro i
  by_cases v : ∃ a, e a = i
  · obtain ⟨a,rfl⟩ := v
    exact Or.inl ((h a).symm ▸ a.property)
  exact Or.inr (Function.extend_apply' _ _ _ v)

lemma zero_column (x : ι → P) : perspective x 0 := by
  intro i j h
  simp [trio,wedge]

theorem prepare (ι : Type) [Finite ι] :
    ∃ m : ℕ, ∀ {I : Type} {S : Finset I} {n C : ℕ}, 0 < n →
      ∀ (x z : I → ι → P), n^2 ≤ C*S.card →
        (S.image x).card ≤ n → (S.image z).card ≤ n →
        (∀ u ∈ S, ∀ v ∈ S, x u = x v → z u = z v → u = v) →
        (∀ u ∈ S, perspective (x u) (z u)) →
        ∃ T ⊆ S, n^2 ≤ budget m C * T.card ∧
          ∃ anchors : Fin m → ι → P, ∀ a ∈ T, prepared x z anchors a := by
  obtain ⟨W,hW,hw⟩ := limited_tests ι
  have := Module.Finite.of_fg hW
  refine ⟨Module.finrank ℝ W,?_⟩
  intro I S n C hn x z dense xn zn pair persp
  obtain ⟨B,bm,T,ts,dT,prop⟩ :=
    select_generators hn x z tests W hw perspective dense xn zn pair persp
  obtain ⟨g,hg,hg'⟩ := pad B bm
  refine ⟨T,ts,dT,g,?_⟩
  intro a ha
  obtain ⟨sp,adj⟩ := prop a ha
  constructor
  · intro b
    rcases hg' b with h|h
    · exact adj _ h
    rw [h]
    exact zero_column _
  intro u good
  apply test_span (T := (B : Set (ι → P))) sp
  intro b hb
  obtain ⟨i,rfl⟩ := hg b hb
  exact good i

end
end OrchardRoots.Motion

-- Linearization
/-
# Linearizing three concurrent joins at the actual marked pivot
-/
namespace OrchardRoots.Motion
open TrivSqZeroExt
noncomputable section

variable {ι : Type} {R : Type*} [CommRing R]

lemma wedge_swap (a b : Pt R) : wedge a b = - wedge b a := by unfold wedge; ring

lemma self_wedge (a : Pt R) : wedge a a = 0 := by unfold wedge; ring

lemma wedge_smul (v w : Pt R) (t : R) : wedge (t • v) w = t * wedge v w := by
  simp only [wedge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma wedge_smul' (v w : Pt R) (t : R) : wedge v (t • w) = t * wedge v w := by
  simp only [wedge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma wedge_line (a b : Pt R) (y : Pt R) :
    wedge a b = wedge (a-y) (b-y) + wedge (a-b) y := by
  simp only [wedge,Prod.fst_sub,Prod.snd_sub]
  ring

lemma syzygy (a b c y : Pt R) :
    wedge a y * wedge b c + wedge b y * wedge c a + wedge c y * wedge a b = 0 := by
  unfold wedge
  ring

lemma move_origin (x z : ι → Pt R) (y : Pt R) (i j h : ι) :
    trio x z i j h =
    wedge (x i-y) (z i-y) * wedge (x j-z j) (x h-z h) +
    wedge (x j-y) (z j-y) * wedge (x h-z h) (x i-z i) +
    wedge (x h-y) (z h-y) * wedge (x i-z i) (x j-z j) := by
  unfold trio
  rw [wedge_line (x i) (z i) y, wedge_line (x j) (z j) y, wedge_line (x h) (z h) y]
  linear_combination syzygy (x i-z i) (x j-z j) (x h-z h) y

def AtPivot (x z : ι → P) (y : P) (s : ι → ℝ) : Prop :=
  ∀ i, x i-y = (1-s i) • (x i-z i) ∧ z i-y = (-s i) • (x i-z i)

variable {x z u v : ι → P} {y : P} {s : ι → ℝ}

lemma AtPivot.col (p : AtPivot x z y s) (i : ι) : wedge (x i-y) (z i-y) = 0 := by
  rw [(p i).1,(p i).2,wedge_smul,wedge_smul',self_wedge,mul_zero,mul_zero]

lemma AtPivot.perspective (p : AtPivot x z y s) : perspective x z := by
  intro i j h
  rw [move_origin x z y]
  simp [p.col]

def fixedPt (y : P) : Pt D := ((y.1,0),(y.2,0))

def shift (a : ℝ) : D := (0,a)

lemma at_motion (p : AtPivot x z y s) (u : ι → P) (i : ι) :
    wedge (moving x u i - fixedPt y) (moving z 0 i - fixedPt y) =
      shift (s i * wedge (x i-z i) (u i)) := by
  apply TrivSqZeroExt.ext
  · exact p.col i
  have aux : wedge (u i) (z i-y) = s i * wedge (x i-z i) (u i) := by
    rw [(p i).2,wedge_smul',wedge_swap (u i)]
    ring
  rw [← aux]
  change ((x i).1-y.1)*(0-0) + ((u i).1-0)*((z i).2-y.2) -
    (((x i).2-y.2)*(0-0) + ((u i).2-0)*((z i).1-y.1)) =
    (u i).1*((z i).2-y.2)-(u i).2*((z i).1-y.1)
  ring

lemma infinitesimal (a : ℝ) (b : D) : (shift a * b).snd = a*b.fst := by
  change (0:ℝ)*b.snd + a*b.fst = _
  ring

def linearTerm (x u : ι → P) (y : P) (s : ι → ℝ) (i j h : ι) :=
  (s i * wedge (x i-y) (u i)) * wedge (x j-y) (x h-y)

lemma derivative (p : AtPivot x z y s) (adm : admissible x z u) (i j h : ι) :
    linearTerm x u y s i j h + linearTerm x u y s j h i +
      linearTerm x u y s h i j = 0 := by
  have e := adm i j h
  rw [move_origin _ _ (fixedPt y),at_motion p,at_motion p,at_motion p] at e
  apply_fun TrivSqZeroExt.snd at e
  rw [snd_add,snd_add,infinitesimal,infinitesimal,infinitesimal] at e
  change s i * wedge (x i-z i) (u i) * wedge (x j-z j) (x h-z h) +
    s j * wedge (x j-z j) (u j) * wedge (x h-z h) (x i-z i) +
    s h * wedge (x h-z h) (u h) * wedge (x i-z i) (x j-z j) = 0 at e
  unfold linearTerm
  rw [(p i).1,(p j).1,(p h).1]
  simp only [wedge_smul,wedge_smul']
  linear_combination (1-s i)*(1-s j)*(1-s h) * e

def ray (x u v : ι → P) (y : P) (i : ι) : P :=
  (wedge (x i-y) (u i), wedge (x i-y) (v i))

lemma proportional (p : AtPivot x z y s) (a : admissible x z u) (b : admissible x z v)
    (i j h : ι) :
    (s j * wedge (ray x u v y i) (ray x u v y j)) * wedge (x i-y) (x h-y) =
    (s h * wedge (ray x u v y i) (ray x u v y h)) * wedge (x i-y) (x j-y) := by
  have du := derivative p a i j h
  have dv := derivative p b i j h
  unfold linearTerm at du dv
  rw [wedge_swap (x h-y) (x i-y)] at du dv
  change (s j * (wedge (x i-y) (u i)*wedge (x j-y) (v j) -
      wedge (x i-y) (v i)*wedge (x j-y) (u j))) * _ =
    (s h * (wedge (x i-y) (u i)*wedge (x h-y) (v h) -
      wedge (x i-y) (v i)*wedge (x h-y) (u h))) * _
  linear_combination wedge (x i-y) (v i)*du - wedge (x i-y) (u i)*dv

end
end OrchardRoots.Motion

-- DegreeOne
/-
# Affine linear factors in two variables
-/

namespace OrchardRoots.Motion
open MvPolynomial
open scoped Classical
noncomputable section

def value (p : Curve) (a : P) := eval (atPt a) p

def aff (a b c : ℝ) : Curve := C a + C b * X 0 + C c * X 1

lemma aff_value (a b c : ℝ) (x : P) :
    value (aff a b c) x = a + b*x.1 + c*x.2 := by
  simp [value,aff,atPt]

lemma aff_deg (a b c : ℝ) : (aff a b c).totalDegree ≤ 1 := by
  refine (totalDegree_add ..).trans (max_le ((totalDegree_add ..).trans ?_) ?_)
  · refine max_le (by simp) ((totalDegree_mul ..).trans (by simp))
  exact (totalDegree_mul ..).trans (by simp)

lemma as_aff {f : Curve} (small : f.totalDegree ≤ 1) :
    ∃ a b c, f = aff a b c := by
  let u : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let v : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have uu : u ≠ 0 := by simp [u]
  have vv : v ≠ 0 := by simp [v]
  have uv : u ≠ v := by
    intro e
    simpa [u,v] using congrArg (fun g : Fin 2 →₀ ℕ => g 0) e
  refine ⟨coeff 0 f,coeff u f,coeff v f,?_⟩
  ext m
  simp only [aff,coeff_add,coeff_C,coeff_C_mul,coeff_X]
  by_cases a : 0 = m
  · subst m; simp [← show u = Finsupp.single 0 1 from rfl,← show v = Finsupp.single 1 1 from rfl,uu,vv]
  by_cases b : u = m
  · subst m; simp [← show u = Finsupp.single 0 1 from rfl,← show v = Finsupp.single 1 1 from rfl,
      uu.symm,uv.symm]
  by_cases c : v = m
  · subst m; simp [← show u = Finsupp.single 0 1 from rfl,← show v = Finsupp.single 1 1 from rfl,
      vv.symm,uv]
  have hzero : coeff m f = 0 := by
    by_contra h
    have e := (le_totalDegree (mem_support_iff.mpr h)).trans small
    rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at e
    rcases (show m 0 = 0 ∧ m 1 = 0 ∨ m 0 = 1 ∧ m 1 = 0 ∨ m 0 = 0 ∧ m 1 = 1 by omega)
      with e0|e1|e2
    · apply a; ext i; fin_cases i <;> simp [e0]
    · apply b; ext i; fin_cases i <;> simp [u,e1]
    · apply c; ext i; fin_cases i <;> simp [v,e2]
  change _ = _ + coeff u f * (if u = m then 1 else 0) + coeff v f * (if v = m then 1 else 0)
  simp [a,b,c,hzero]

lemma prime_linear {f : Curve} (h : f.totalDegree = 1) : Prime f := by
  apply Irreducible.prime
  apply irreducible_of_totalDegree_eq_one h
  intro x hx
  apply isUnit_iff_ne_zero.mpr
  intro z
  have e : f = 0 := by ext m; simpa [z] using hx m
  simp [e] at h

def propTo (q p : Curve) : Prop := ∃ t : ℝ, t ≠ 0 ∧ q = C t * p

lemma prop_dvd {p q : Curve} (edge : p.totalDegree = 1) (short : q.totalDegree ≤ 1)
    (nz : q ≠ 0) (d : p ∣ q) : propTo q p := by
  obtain ⟨r,rfl⟩ := d
  have nr := right_ne_zero_of_mul nz
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul nz) nr,edge] at short
  have e := (totalDegree_eq_zero_iff_eq_C (p := r)).mp (by omega)
  refine ⟨_,?_,(mul_comm p r).trans (congrArg (· * p) e)⟩
  intro h
  rw [h,map_zero] at e
  exact nr e

def edge (x z : P) : Curve := aff (wedge x z) (x.2-z.2) (z.1-x.1)

lemma edge_value (x z y : P) : value (edge x z) y = wedge (x-y) (z-y) := by
  rw [edge,aff_value]
  simp only [wedge,Prod.fst_sub,Prod.snd_sub]
  ring

lemma edge_at_left (x z : P) : value (edge x z) x = 0 := by
  rw [edge_value,sub_self]
  simp [wedge]

lemma edge_at_right (x z : P) : value (edge x z) z = 0 := by
  rw [edge_value,sub_self]
  simp [wedge]

lemma edge_flip (x z : P) : edge z x = -edge x z := by
  unfold edge aff
  rw [show wedge z x = -wedge x z by unfold wedge;ring,
    show z.2-x.2 = -(x.2-z.2) by ring,show x.1-z.1 = -(z.1-x.1) by ring]
  simp only [map_neg]
  ring

lemma edge_degree {x z : P} (h : x ≠ z) : (edge x z).totalDegree = 1 := by
  have small : (edge x z).totalDegree ≤ 1 := aff_deg ..
  by_contra hl
  have hc := (totalDegree_eq_zero_iff_eq_C (p := edge x z)).mp (by omega)
  have van (y : P) : value (edge x z) y = 0 := by
    rw [← edge_at_left x z, hc]
    simp [value]
  have a := van (0,0)
  have b := van (1,0)
  have c := van (0,1)
  simp only [edge,aff_value,mul_zero,mul_one,add_zero] at a b c
  exact h (Prod.ext (by linarith) (by linarith))

lemma edge_prime {x z : P} (h : x ≠ z) : Prime (edge x z) := prime_linear (edge_degree h)

lemma aff_factors {x z : P} (ne : x ≠ z) {a b c : ℝ}
    (l : a+b*x.1+c*x.2 = 0) (r : a+b*z.1+c*z.2 = 0) :
    ∃ t : ℝ, a = t*wedge x z ∧ b = t*(x.2-z.2) ∧ c = t*(z.1-x.1) := by
  by_cases h : x.2-z.2 = 0
  · have k : z.1-x.1 ≠ 0 := sub_ne_zero.mpr fun e => ne (Prod.ext e.symm (sub_eq_zero.mp h))
    refine ⟨c/(z.1-x.1),?_,?_,(div_mul_cancel₀ _ k).symm⟩
    · unfold wedge
      field_simp
      linear_combination z.1*l - x.1*r
    · field_simp
      linear_combination r-l
  refine ⟨b/(x.2-z.2),?_,(div_mul_cancel₀ _ h).symm,?_⟩
  · unfold wedge
    field_simp
    linear_combination x.2*r - z.2*l
  field_simp
  linear_combination l-r

lemma unique_line {x z : P} (ne : x ≠ z) {f : Curve} (nz : f ≠ 0)
    (deg : f.totalDegree ≤ 1) (l : value f x = 0) (r : value f z = 0) :
    propTo f (edge x z) := by
  obtain ⟨a,b,c,rfl⟩ := as_aff deg
  rw [aff_value] at l r
  obtain ⟨t,rfl,rfl,rfl⟩ := aff_factors ne l r
  refine ⟨t,?_,?_⟩
  · rintro rfl
    exact nz (by simp [aff])
  simp only [aff,edge,map_mul]
  ring

lemma value_of_dvd {f g : Curve} {p : P} (h : f ∣ g) (v : value f p = 0) :
    value g p = 0 := by
  obtain ⟨b,rfl⟩ := h
  unfold value at *
  rw [map_mul,v,zero_mul]

lemma split_quadratic {x z : P} {p q : Curve} (pd : p.totalDegree = 1)
    (qn : q ≠ 0) (qd : q.totalDegree ≤ 2) (d : p ∣ q) (ne : x ≠ z)
    (px : value p x ≠ 0) (pz : value p z ≠ 0)
    (qx : value q x = 0) (qz : value q z = 0) :
    propTo q (p * edge x z) := by
  obtain ⟨r,rfl⟩ := d
  have nr := right_ne_zero_of_mul qn
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul qn) nr,pd] at qd
  unfold value at qx qz px pz
  rw [map_mul] at qx qz
  obtain ⟨t,nt,rfl⟩ := unique_line ne nr (by omega)
    ((mul_eq_zero.mp qx).resolve_left px) ((mul_eq_zero.mp qz).resolve_left pz)
  exact ⟨t,nt,by ring⟩

end
end OrchardRoots.Motion

-- RayQuadrics
/-
# Degree two polynomials from two motions
-/

namespace OrchardRoots.Motion
open MvPolynomial
noncomputable section

variable {ι : Type}

def offset (a u : P) := aff (wedge a u) (-u.2) u.1

lemma offset_eval (a u y : P) : value (offset a u) y = wedge (a-y) u := by
  rw [offset,aff_value]
  simp only [wedge,Prod.fst_sub,Prod.snd_sub]
  ring

def quad (x u v : ι → P) (i j : ι) : Curve :=
  offset (x i) (u i) * offset (x j) (v j) - offset (x i) (v i) * offset (x j) (u j)

lemma quad_degree (x u v : ι → P) (i j : ι) :
    (quad x u v i j).totalDegree ≤ 2 := by
  have h (a b : P) : (offset a b).totalDegree ≤ 1 := aff_deg ..
  refine (totalDegree_sub ..).trans (max_le ?_ ?_) <;>
    exact (totalDegree_mul ..).trans (Nat.add_le_add (h ..) (h ..))

lemma quad_eval (x u v : ι → P) (i j : ι) (y : P) :
    value (quad x u v i j) y = wedge (ray x u v y i) (ray x u v y j) := by
  have r (a b : P) : eval (atPt y) (offset a b) = wedge (a-y) b := offset_eval ..
  unfold value quad
  simp only [map_sub,map_mul,r]
  rfl

lemma quad_flip (x u v : ι → P) (i j : ι) : quad x u v j i = - quad x u v i j := by
  unfold quad
  ring

lemma quad_zero_left (x u v : ι → P) (i j : ι) : value (quad x u v i j) (x i) = 0 := by
  rw [quad_eval]
  simp [ray,wedge]

lemma quad_zero_right (x u v : ι → P) (i j : ι) : value (quad x u v i j) (x j) = 0 := by
  rw [quad_eval]
  simp [ray,wedge]

/-- If the first mark can move along each coordinate axis, a second
mark whose determinant with it vanishes identically is stationary. -/
lemma frozen {x u v : ι → P} {i j : ι} (h : x i ≠ x j)
    (du : u i = (1,0)) (dv : v i = (0,1)) (zero : quad x u v i j = 0) :
    u j = 0 ∧ v j = 0 := by
  let a := x j - x i
  have e (w : P) : w.1 * wedge (a+w) (u j) + w.2 * wedge (a+w) (v j) = 0 := by
    have g := quad_eval x u v i j (x i-w)
    rw [zero,show value 0 (x i-w) = 0 by simp [value]] at g
    unfold ray at g
    rw [du,dv,sub_sub_cancel,show x j - (x i-w) = a+w by unfold a; abel] at g
    simp only [wedge, mul_one, mul_zero, sub_zero, zero_sub] at g ⊢
    linear_combination g
  have e1 := e (1,0)
  have e2 := e (-1,0)
  have e3 := e (0,1)
  have e4 := e (0,-1)
  have e5 := e (1,1)
  simp only [wedge,Prod.fst_add,Prod.snd_add] at e1 e2 e3 e4 e5
  have h1 : (u j).2 = 0 := by linarith
  have h2 : (v j).1 = 0 := by linarith
  have h3 : (u j).1 = (v j).2 := by linarith
  rw [h1] at e1
  rw [h2] at e3
  have h4 : a.2*(u j).1 = 0 := by linarith
  have h5 : a.1*(v j).2 = 0 := by linarith
  have h6 : (u j).1 = 0 := by
    by_contra nz
    rw [← h3] at h5
    apply h
    exact (sub_eq_zero.mp (show x j - x i = 0 from Prod.ext
      ((mul_eq_zero.mp h5).resolve_right nz) ((mul_eq_zero.mp h4).resolve_right nz))).symm
  exact ⟨Prod.ext h6 h1,Prod.ext h2 (h3.symm.trans h6)⟩

/-- A concrete cell at a marked pivot. -/
structure Cell (x z : ι → P) (y : P) (s : ι → ℝ) : Prop where
  on : AtPivot x z y s
  nz : ∀ i, s i ≠ 0
  nt : ∀ i, 1-s i ≠ 0
  sep : ∀ i j, i ≠ j → wedge (x i-y) (x j-y) ≠ 0

variable {x z u v : ι → P} {y : P} {s : ι → ℝ}

lemma Cell.distinct (o : Cell x z y s) : Function.Injective x := by
  intro i j h
  by_contra ne
  exact o.sep i j ne (by rw [h,self_wedge])

lemma Cell.apart (o : Cell x z y s) {i j : ι} (h : i ≠ j) : x i ≠ y := by
  intro b
  exact o.sep i j h (by rw [b,sub_self]; simp [wedge])

lemma nontrivial_quad (o : Cell x z y s) (a : admissible x z u) (b : admissible x z v)
    (i j k : ι) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (du : u i = (1,0)) (dv : v i = (0,1)) :
    quad x u v i j ≠ 0 ∨ quad x u v i k ≠ 0 := by
  by_contra! e
  obtain ⟨ju,jv⟩ := frozen (o.distinct.ne ij) du dv e.1
  obtain ⟨ku,kv⟩ := frozen (o.distinct.ne ik) du dv e.2
  have g (d : ι → P) (ad : admissible x z d) (j0 : d j = 0) (k0 : d k = 0) :
      wedge (x i-y) (d i) = 0 := by
    have r := derivative o.on ad i j k
    have e0 (w : P) : wedge w 0 = 0 := by simp [wedge]
    simp only [linearTerm,j0,k0,e0,mul_zero,zero_mul,add_zero] at r
    exact (mul_eq_zero.mp ((mul_eq_zero.mp r).resolve_right (o.sep j k jk))).resolve_left (o.nz i)
  have e1 := g u a ju ku
  have e2 := g v b jv kv
  rw [du] at e1
  rw [dv] at e2
  simp only [wedge,mul_zero,mul_one,sub_zero,zero_sub,neg_eq_zero] at e1 e2
  exact o.apart ij (sub_eq_zero.mp (Prod.ext e2 e1))

end
end OrchardRoots.Motion

-- FactorPattern
/-
# A constant ratio at a row

The products below are polynomial identities in a freely varying pivot.
The two cases depend on whether the line through each pair divides its
quadratic. Only one constant ratio between distinct slots is needed.
-/

namespace OrchardRoots.Motion
open MvPolynomial
open scoped Classical
noncomputable section

lemma const_prop {p q : Curve} (pn : p ≠ 0) (qn : q ≠ 0)
    (pd : p.totalDegree = 0) (qd : q.totalDegree = 0) : propTo q p := by
  have hp := (totalDegree_eq_zero_iff_eq_C (p := p)).mp pd
  have hq := (totalDegree_eq_zero_iff_eq_C (p := q)).mp qd
  have u : coeff 0 p ≠ 0 := fun e => pn (by rw [hp,e,map_zero])
  have v : coeff 0 q ≠ 0 := fun e => qn (by rw [hq,e,map_zero])
  exact ⟨coeff 0 q / coeff 0 p,div_ne_zero v u, by
    calc
      q = C (coeff 0 q) := hq
      _ = C (coeff 0 q / coeff 0 p) * C (coeff 0 p) := by rw [← map_mul,div_mul_cancel₀ _ u]
      _ = _ := by rw [← hp]⟩

lemma affine_square {a b c d : Curve} (an : a ≠ 0) (bn : b ≠ 0) (cn : c ≠ 0) (dn : d ≠ 0)
    (ha : a.totalDegree ≤ 1) (hb : b.totalDegree ≤ 1)
    (hc : c.totalDegree ≤ 1) (hd : d.totalDegree ≤ 1) (eq : a*c = b*d) :
    propTo b a ∨ propTo d a := by
  by_cases u : a.totalDegree = 1
  · rcases (prime_linear u).dvd_or_dvd (show a ∣ b*d from ⟨c,eq.symm⟩) with h|h
    · exact Or.inl (prop_dvd u hb bn h)
    exact Or.inr (prop_dvd u hd dn h)
  have e := congrArg totalDegree eq
  rw [totalDegree_mul_of_isDomain an cn,totalDegree_mul_of_isDomain bn dn] at e
  by_cases q : b.totalDegree = 0
  · exact Or.inl (const_prop an bn (by omega) q)
  exact Or.inr (const_prop an dn (by omega) (by omega))

variable {ι : Type}

def sec (x : ι → P) (i j : ι) := edge (x i) (x j)

def box (x u v : ι → P) (i j k h : ι) :=
  quad x u v i j * quad x u v k h * sec x i h * sec x k j

def ratio (x u v : ι → P) : Prop :=
  ∃ i j h, i ≠ j ∧ i ≠ h ∧ j ≠ h ∧
    propTo (quad x u v i j * sec x i h) (quad x u v i h * sec x i j)

/-- Four slots and three slots off any pair line suffice. -/
structure Room (x : ι → P) : Prop where
  four : ∃ i j k h : ι, i ≠ j ∧ i ≠ k ∧ i ≠ h ∧ j ≠ k ∧ j ≠ h ∧ k ≠ h
  off : ∀ i j, i ≠ j → ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    value (sec x i j) (x a) ≠ 0 ∧ value (sec x i j) (x b) ≠ 0 ∧
      value (sec x i j) (x c) ≠ 0

structure Pattern (x u v : ι → P) : Prop where
  inj : Function.Injective x
  nz : ∀ i j, i ≠ j → quad x u v i j ≠ 0
  swap : ∀ i j k h, box x u v i j k h = box x u v i h k j

variable {x u v : ι → P}

lemma prime_box {p q r t f g h l : Curve} (ep : Prime p) (bad : ¬ p ∣ q)
    (da : ¬ p ∣ r) (db : ¬ p ∣ t) (e : q*f*t*r=g*h*p*l) : p ∣ f := by
  have d : p ∣ q*f*t*r := e.symm ▸ (dvd_mul_of_dvd_left (dvd_mul_left p (g*h)) l)
  have a := (ep.dvd_or_dvd d).resolve_right da
  have b := (ep.dvd_or_dvd a).resolve_right db
  exact (ep.dvd_or_dvd b).resolve_left bad

lemma Pattern.divide (A : Pattern x u v) {i j a b : ι} (ij : i ≠ j)
    (bad : ¬ sec x i j ∣ quad x u v i j) (ab : a ≠ b)
    (ha : value (sec x i j) (x a) ≠ 0) (hb : value (sec x i j) (x b) ≠ 0) :
    propTo (quad x u v a b) (sec x i j * sec x a b) := by
  have ep : Prime (sec x i j) := edge_prime (A.inj.ne ij)
  have da : ¬ sec x i j ∣ sec x a j := by
    intro d
    have e := value_of_dvd (p := x i) d (edge_at_left (x i) (x j))
    rw [sec,edge_value] at e
    apply ha
    rw [sec,edge_value]
    simp only [wedge,Prod.fst_sub,Prod.snd_sub] at *
    linear_combination -e
  have db : ¬ sec x i j ∣ sec x i b := by
    intro d
    have e := value_of_dvd (p := x j) d (edge_at_right (x i) (x j))
    rw [sec,edge_value] at e
    apply hb
    rw [sec,edge_value]
    simp only [wedge,Prod.fst_sub,Prod.snd_sub] at *
    linear_combination -e
  have q := prime_box (p := sec x i j) (q := quad x u v i j) (f := quad x u v a b)
    (g := quad x u v i b) (h := quad x u v a j) (l := sec x a b)
    ep bad da db (A.swap i j a b)
  exact split_quadratic (x := x a) (z := x b) (p := sec x i j) (q := quad x u v a b)
    (edge_degree (A.inj.ne ij)) (A.nz a b ab) (quad_degree x u v a b) q
    (A.inj.ne ab) ha hb (quad_zero_left x u v a b) (quad_zero_right x u v a b)

lemma Pattern.bad_line (A : Pattern x u v) (R : Room x)
    {i j : ι} (ij : i ≠ j) (bad : ¬ sec x i j ∣ quad x u v i j) :
    ratio x u v := by
  obtain ⟨a,b,c,ab,ac,bc,ha,hb,hc⟩ := R.off i j ij
  obtain ⟨t,nt,e⟩ := A.divide ij bad ab ha hb
  obtain ⟨w,nw,f⟩ := A.divide ij bad ac ha hc
  refine ⟨a,b,c,ab,ac,bc,t/w,div_ne_zero nt nw,?_⟩
  rw [e,f]
  have key : (C (t/w) : Curve) * C w = C t := by rw [← map_mul,div_mul_cancel₀ _ nw]
  calc
    _ = C t * (sec x i j * sec x a b * sec x a c) := by ring
    _ = _ := by rw [← key]; ring

lemma Pattern.factor (A : Pattern x u v) {i j : ι} (ij : i ≠ j)
    (d : sec x i j ∣ quad x u v i j) :
    ∃ b : Curve, b ≠ 0 ∧ b.totalDegree ≤ 1 ∧ quad x u v i j = sec x i j * b := by
  obtain ⟨b,e⟩ := d
  have n := A.nz i j ij
  have q := quad_degree x u v i j
  rw [e] at n q
  have s : (sec x i j).totalDegree = 1 := edge_degree (A.inj.ne ij)
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul n) (right_ne_zero_of_mul n),s] at q
  exact ⟨b,right_ne_zero_of_mul n,by omega,e⟩

theorem Pattern.constant_ratio (A : Pattern x u v) (R : Room x) : ratio x u v := by
  by_cases all_d : ∀ i j, i ≠ j → sec x i j ∣ quad x u v i j
  · obtain ⟨i,j,k,h,ij,ik,ih,jk,jh,kh⟩ := R.four
    obtain ⟨a,an,ad,ea⟩ := A.factor ij (all_d i j ij)
    obtain ⟨b,bn,bd,eb⟩ := A.factor ih (all_d i h ih)
    obtain ⟨c,cn,cd,ec⟩ := A.factor kh (all_d k h kh)
    obtain ⟨d,dn,dd,ed⟩ := A.factor jk.symm (all_d k j jk.symm)
    have sn (p q : ι) (pq : p ≠ q) : sec x p q ≠ 0 :=
      (edge_prime (A.inj.ne pq)).ne_zero
    have e : a*c = b*d := by
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (sn _ _ ij) (sn _ _ kh))
        (mul_ne_zero (sn _ _ ih) (sn _ _ jk.symm)))
      have eq := A.swap i j k h
      unfold box at eq
      rw [ea,eb,ec,ed] at eq
      linear_combination eq
    rcases affine_square an bn cn dn ad bd cd dd e with ⟨t,h₁,tb⟩ | ⟨t,h₁,td⟩
    · refine ⟨i,h,j,ih,ij,jh.symm,t,h₁,?_⟩
      rw [ea,eb,tb]
      ring
    refine ⟨j,k,i,jk,ij.symm,ik.symm,t,h₁,?_⟩
    rw [quad_flip _ _ _ k j,quad_flip _ _ _ i j,ed,ea,td]
    unfold sec
    rw [edge_flip (x k) (x j),edge_flip (x i) (x j)]
    ring
  push Not at all_d
  obtain ⟨i,j,ij,bad⟩ := all_d
  exact A.bad_line R ij bad

end
end OrchardRoots.Motion

-- Margin
namespace OrchardRoots.Motion
open Finset
open scoped Classical
noncomputable section

lemma det_line {a b p : P} (ne : a ≠ b) (h : wedge (a-p) (b-p) = 0) :
    ∃ t : ℝ, p = a + t • (b-a) := by
  simp only [wedge,Prod.fst_sub,Prod.snd_sub] at h
  by_cases e : b.1-a.1 = 0
  · have d : b.2-a.2 ≠ 0 := sub_ne_zero.mpr fun q => ne (Prod.ext (sub_eq_zero.mp e).symm q.symm)
    refine ⟨(p.2-a.2)/(b.2-a.2),Prod.ext ?_ ?_⟩
    · change p.1 = a.1 + (p.2-a.2)/(b.2-a.2)*(b.1-a.1)
      field_simp
      linear_combination -h
    change p.2 = a.2 + (p.2-a.2)/(b.2-a.2)*(b.2-a.2)
    rw [div_mul_cancel₀ _ d]
    ring
  refine ⟨(p.1-a.1)/(b.1-a.1),Prod.ext ?_ ?_⟩
  · change p.1 = a.1 + (p.1-a.1)/(b.1-a.1)*(b.1-a.1)
    rw [div_mul_cancel₀ _ e]
    ring
  change p.2 = a.2 + (p.1-a.1)/(b.1-a.1)*(b.2-a.2)
  field_simp
  linear_combination h

theorem off_three {ι : Type} [Fintype ι] {A : Finset P} {k : ℕ} (cap : Capped A k)
    {x : ι → P} (m : k+3 ≤ Fintype.card ι) (inj : Function.Injective x) (mem : ∀ i, x i ∈ A)
    {a b : P} (ne : a ≠ b) :
    ∃ i j h, i ≠ j ∧ i ≠ h ∧ j ≠ h ∧ value (edge a b) (x i) ≠ 0 ∧
      value (edge a b) (x j) ≠ 0 ∧ value (edge a b) (x h) ≠ 0 := by
  let onLine (i : ι) := value (edge a b) (x i) = 0
  have count : (univ.filter onLine).card ≤ k := by
    refine Homot.cap_image cap _ x inj.injOn (fun i _ => mem i) a (b-a) ?_
    intro i hi
    apply det_line ne
    rw [← edge_value]
    exact (mem_filter.mp hi).2
  have h := card_filter_add_card_filter_not (s := univ) onLine
  rw [card_univ] at h
  obtain ⟨i,hi,j,hj,l,hl,ij,il,jl⟩ :=
    two_lt_card.mp (show 2 < (univ.filter fun i => ¬ onLine i).card by omega)
  exact ⟨i,j,l,ij,il,jl,(mem_filter.mp hi).2,(mem_filter.mp hj).2,(mem_filter.mp hl).2⟩

end
end OrchardRoots.Motion

-- RowRatio
/-
# A ratio that is constant along a row of aligned joins
-/

namespace OrchardRoots.Motion
open Finset MvPolynomial
open scoped Classical
noncomputable section
variable {ι I : Type} {x z u v : ι → P} {y : P} {s : ι → ℝ}

lemma room_of_cap [Fintype ι] {A : Finset P} {k : ℕ} (cap : Capped A k)
    (m : k+3 ≤ Fintype.card ι) (hk : 0 < k) (inj : Function.Injective x)
    (mem : ∀ i, x i ∈ A) : Room x := by
  constructor
  · obtain ⟨i,j,a,b,_,_,_,_,ij,ia,ib,ja,jb,ab⟩ := three_lt_card_iff.mp
      (show 3 < (univ : Finset ι).card by rw [card_univ];omega)
    exact ⟨i,j,a,b,ij,ia,ib,ja,jb,ab⟩
  intro i j ij
  exact off_three cap m inj mem (inj.ne ij)

structure Active (x z u v : ι → P) (y : P) (s : ι → ℝ) : Prop where
  cell : Cell x z y s
  first : admissible x z u
  second : admissible x z v

lemma Active.eqn (a : Active x z u v y s) (i j h : ι) :
    s j * value (quad x u v i j) y * value (sec x i h) y =
      s h * value (quad x u v i h) y * value (sec x i j) y := by
  simp only [sec,quad_eval,edge_value]
  exact proportional a.cell.on a.first a.second i j h

lemma Active.val_flip {i j : ι} (e : value (quad x u v i j) y ≠ 0) :
    value (quad x u v j i) y ≠ 0 := by
  rw [quad_flip _ _ _ i j]
  unfold value at *
  rwa [map_neg,neg_ne_zero]

lemma Active.incident (a : Active x z u v y s) {i j : ι}
    (n : value (quad x u v i j) y ≠ 0) {h : ι} (ih : i ≠ h) :
    value (quad x u v i h) y ≠ 0 := by
  intro e
  have r := a.eqn i j h
  rw [e,mul_zero,zero_mul,sec,edge_value] at r
  exact mul_ne_zero (mul_ne_zero (a.cell.nz j) n) (a.cell.sep i h ih) r

lemma Active.spread (a : Active x z u v y s) {i j : ι}
    (n : value (quad x u v i j) y ≠ 0) (k h : ι) (e : k ≠ h) :
    value (quad x u v k h) y ≠ 0 := by
  by_cases b : i = k
  · subst k
    exact a.incident n e
  exact a.incident (Active.val_flip (a.incident n b)) e

lemma Active.swap (a : Active x z u v y s) (i j k h : ι) :
    value (box x u v i j k h) y = value (box x u v i h k j) y := by
  have f := congrArg₂ (· * ·) (a.eqn i j h) (a.eqn k h j)
  apply mul_left_cancel₀ (mul_ne_zero (a.cell.nz j) (a.cell.nz h))
  unfold box
  unfold value at *
  simp only [map_mul]
  linear_combination f

lemma Active.compare (a : Active x z u v y s) {i j h : ι} {t : ℝ}
    (ij : i ≠ j) (e : quad x u v i j * sec x i h = C t * (quad x u v i h * sec x i j))
    (nz : value (quad x u v i h) y ≠ 0) :
    s h = t * s j := by
  have d : value (sec x i j) y ≠ 0 := by rw [sec,edge_value]; exact a.cell.sep i j ij
  apply mul_right_cancel₀ (mul_ne_zero nz d)
  have r := a.eqn i j h
  have g := congrArg (eval (atPt y)) e
  simp only [map_mul,eval_C] at g
  unfold value at *
  linear_combination s j * g - r

lemma box_degree (x u v : ι → P) (i j k h : ι) :
    (box x u v i j k h).totalDegree ≤ 6 := by
  have d (r s : ι) : (sec x r s).totalDegree ≤ 1 := aff_deg ..
  have q := (totalDegree_mul ..).trans
    (Nat.add_le_add (quad_degree x u v i j) (quad_degree x u v k h))
  have t := (totalDegree_mul ..).trans (Nat.add_le_add q (d i h))
  exact (totalDegree_mul ..).trans (Nat.add_le_add t (d k j))

/-- Six is enough because the two sides of every swap have degree at most six. -/
def determines (T : Finset I) (p : I → P) :=
  ∀ F : Curve, F.totalDegree ≤ 6 → (∀ a ∈ T, value F (p a) = 0) → F = 0

def rowResult (T : Finset I) (p : I → P) (w : I → ι → ℝ) :=
  ∃ h j : ι, h ≠ j ∧ ∃ t : ℝ, t ≠ 0 ∧ ∃ Q : Curve, Q ≠ 0 ∧ Q.totalDegree ≤ 2 ∧
    ∀ a ∈ T, value Q (p a) ≠ 0 → w a h = t * w a j

lemma along_row {T : Finset I} {p : I → P} {Z : I → ι → P} {w : I → ι → ℝ}
    (ne : T.Nonempty) (room : Room x) (det : determines T p)
    (act : ∀ a ∈ T, Active x (Z a) u v (p a) (w a)) (i j k : ι)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (du : u i = (1,0)) (dv : v i = (0,1)) :
    rowResult T p w := by
  obtain ⟨a,ha⟩ := ne
  have ac := act a ha
  obtain ⟨l,nq⟩ : ∃ l, quad x u v i l ≠ 0 := by
    rcases nontrivial_quad ac.cell ac.first ac.second i j k ij ik jk du dv with h|h
    · exact ⟨j,h⟩
    exact ⟨k,h⟩
  have qd := quad_degree x u v i l
  have some_pivot : ∃ b ∈ T, value (quad x u v i l) (p b) ≠ 0 := by
    by_contra! h
    exact nq (det _ (by omega) h)
  obtain ⟨b,hb,gb⟩ := some_pivot
  have pat : Pattern x u v := by
    refine ⟨ac.cell.distinct,?_,?_⟩
    · intro j h e he
      have nz := (act b hb).spread gb j h e
      rw [he] at nz
      exact nz (by simp [value])
    intro r s t d
    apply sub_eq_zero.mp
    apply det
    · exact (totalDegree_sub ..).trans (max_le (box_degree ..) (box_degree ..))
    intro c hc
    have h := (act c hc).swap r s t d
    unfold value at h ⊢
    rw [map_sub,sub_eq_zero]
    exact h
  obtain ⟨r,s,h,rs,rh,sh,t,nt,e⟩ := pat.constant_ratio room
  refine ⟨h,s,sh.symm,t,nt,_,nq,qd,?_⟩
  intro c hc alive
  exact (act c hc).compare rs e ((act c hc).spread alive r h rh)

theorem row_theorem {T : Finset I} {p : I → P} {Z X : I → ι → P} {w : I → ι → ℝ}
    {J : Type} {anchors : J → ι → P}
    (ne : T.Nonempty) (room : Room x) (det : determines T p)
    (same : ∀ a ∈ T, X a = x)
    (pre : ∀ a ∈ T, prepared X Z anchors a)
    (cell : ∀ a ∈ T, Cell (X a) (Z a) (p a) (w a))
    (i j k : ι) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ok : ¬ stuck anchors i x) :
    rowResult T p w := by
  obtain ⟨a,ha⟩ := ne
  have adj : ∀ b, perspective x (anchors b) := by
    rw [← same a ha]
    exact (pre a ha).1
  have free (d : P) : ∃ u, u i = d ∧ ∀ b, admissible x (anchors b) u := by
    by_contra! bad
    exact ok ⟨adj, d, fun u hu g => by obtain ⟨b,hb⟩ := bad u hu; exact hb (g b)⟩
  obtain ⟨u,du,hu⟩ := free (1,0)
  obtain ⟨v,dv,hv⟩ := free (0,1)
  apply along_row (Z := Z) ⟨a,ha⟩ room det _ i j k ij ik jk du dv
  intro b hb
  rw [← same b hb]
  exact ⟨cell b hb,(pre b hb).2 _ (by rw [same b hb]; exact hu),
    (pre b hb).2 _ (by rw [same b hb]; exact hv)⟩

end
end OrchardRoots.Motion

-- DenseRows
/-
# Accounting for the original lines while restricting rows
-/
namespace OrchardRoots.Motion
open Finset
open scoped Classical
noncomputable section

variable {ι I X : Type} {A : Finset P} {S : Finset I}
  {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ} {n K : ℕ}

structure Table (A : Finset P) (S : Finset I) (x z : I → ι → P)
    (y : I → P) (s : I → ι → ℝ) : Prop where
  mx : ∀ a ∈ S, ∀ i, x a i ∈ A
  mz : ∀ a ∈ S, ∀ i, z a i ∈ A
  my : ∀ a ∈ S, y a ∈ A
  cell : ∀ a ∈ S, Cell (x a) (z a) (y a) (s a)
  sameX : ∀ a ∈ S, ∀ b ∈ S, ∀ i, x a i = x b i → x a = x b
  sameZ : ∀ a ∈ S, ∀ b ∈ S, ∀ i, z a i = z b i → z a = z b
  pair : ∀ a ∈ S, ∀ b ∈ S, x a = x b → z a = z b → a = b
  pivot : ∀ a ∈ S, ∀ b ∈ S, x a = x b → y a = y b → a = b

lemma Table.sub (o : Table A S x z y s) {T : Finset I} (ts : T ⊆ S) : Table A T x z y s :=
  ⟨fun _ h => o.mx _ (ts h),fun _ h => o.mz _ (ts h),fun _ h => o.my _ (ts h),
    fun _ h => o.cell _ (ts h),fun _ h _ g => o.sameX _ (ts h) _ (ts g),
    fun _ h _ g => o.sameZ _ (ts h) _ (ts g),fun _ h _ g => o.pair _ (ts h) _ (ts g),
    fun _ h _ g => o.pivot _ (ts h) _ (ts g)⟩

lemma label_count (f : I → ι → P) (i : ι) (mem : ∀ a ∈ S, ∀ l, f a l ∈ A)
    (same : ∀ a ∈ S, ∀ b ∈ S, ∀ l, f a l = f b l → f a = f b) :
    (S.image f).card ≤ A.card := by
  refine card_le_card_of_injOn (fun w => w i) ?_ ?_
  · intro w hw
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
    exact mem a ha i
  intro u hu v hv e
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
  exact same a ha b hb i e

lemma Table.xn (o : Table A S x z y s) (i : ι) : (S.image x).card ≤ A.card :=
  label_count x i o.mx o.sameX
lemma Table.zn (o : Table A S x z y s) (i : ι) : (S.image z).card ≤ A.card :=
  label_count z i o.mz o.sameZ

def sectionAt (S : Finset I) (f : I → X) (b : X) :=
  S.filter fun a => f a = b

lemma survive (f : I → X) (keep : I → Prop) [DecidablePred keep] (size : (S.image f).card ≤ n)
    (dense : n^2 ≤ K * S.card)
    (loss : ∀ b ∈ S.image f, 2*K * ((sectionAt S f b).filter fun a => ¬ keep a).card ≤ n) :
    n^2 ≤ (2*K) * (S.filter keep).card := by
  let bad := S.filter fun a => ¬ keep a
  have hf : Set.MapsTo f (↑bad) (↑(S.image f)) :=
    fun _ h => mem_image_of_mem _ (mem_filter.mp h).1
  have low : (2*K) * bad.card ≤ n^2 := by
    rw [card_eq_sum_card_fiberwise hf,mul_sum]
    calc
      _ ≤ ∑ _ ∈ S.image f, n := by
        refine sum_le_sum fun b hb => ?_
        have eq : bad.filter (fun a => f a = b) =
            (sectionAt S f b).filter (fun a => ¬ keep a) := by
          ext a
          simp only [bad,sectionAt,mem_filter]
          tauto
        rw [eq]
        exact loss b hb
      _ ≤ _ := by rw [sum_const,smul_eq_mul,sq]; exact Nat.mul_le_mul_right _ size
  have split : (S.filter keep).card + bad.card = S.card := card_filter_add_card_filter_not _
  rw [← split,Nat.mul_add] at dense
  rw [mul_assoc] at low ⊢
  omega

lemma dense_nonempty (hn : 0 < n) (d : n^2 ≤ K * S.card) : S.Nonempty := by
  by_contra! e
  rw [e,card_empty,mul_zero] at d
  exact (show 0 < n^2 by positivity).not_ge d

lemma color {B : Type} [Fintype B] (c : I → B) (hn : 0 < n) (d : n^2 ≤ K * S.card) :
    ∃ b, ∃ T ⊆ S, n^2 ≤ K * Fintype.card B * T.card ∧ ∀ u ∈ T, c u = b := by
  obtain ⟨b,_,maxb⟩ := (S.image c).exists_max_image (fun b => (sectionAt S c b).card)
    ((dense_nonempty hn d).image _)
  have hw : Set.MapsTo c (↑S) (↑(S.image c)) := fun _ h => mem_image_of_mem _ h
  refine ⟨b,sectionAt S c b,filter_subset ..,?_,fun u hu => (mem_filter.mp hu).2⟩
  apply d.trans
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  rw [card_eq_sum_card_fiberwise hw]
  exact (sum_le_sum maxb).trans (by
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_univ _))

def avoids (A : Finset P) (n K d : ℕ) : Prop :=
  ∀ f : Curve, f ≠ 0 → f.totalDegree ≤ d → K*(A.filter fun p => value f p = 0).card ≤ n

lemma avoids.few {d L : ℕ} (av : avoids A n K d) (lk : L ≤ K)
    (f : Curve) (nz : f ≠ 0) (small : f.totalDegree ≤ d)
    (p : I → P) (inj : Set.InjOn p (↑S))
    (mem : ∀ a ∈ S, p a ∈ A) (van : ∀ a ∈ S, value f (p a) = 0) :
    L*S.card ≤ n := by
  apply le_trans _ (av f nz small)
  exact Nat.mul_le_mul lk (card_le_card_of_injOn p (fun a ha =>
    mem_filter.mpr ⟨mem a ha,van a ha⟩) inj)

lemma section_inj (o : Table A S x z y s) (w : ι → P) :
    Set.InjOn y (↑(sectionAt S x w)) := by
  intro a ha b hb e
  obtain ⟨aa,ae⟩ := mem_filter.mp ha
  obtain ⟨bb,be⟩ := mem_filter.mp hb
  exact o.pivot a aa b bb (ae.trans be.symm) e

end
end OrchardRoots.Motion

-- DenseRatio
namespace OrchardRoots.Motion
open Finset
open scoped Classical
noncomputable section

variable {ι I J : Type} [Fintype ι] {A : Finset P} {S : Finset I} {anchors : J → ι → P}
  {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ} {n K k d : ℕ}

omit [Fintype ι] in
lemma row_mem {b : ι → P} {a : I} : a ∈ sectionAt S x b ↔ a ∈ S ∧ x a = b := by
  unfold sectionAt
  exact @Finset.mem_filter _ (fun a => x a = b) (fun _ => Classical.propDecidable _) _ _

def rowCost (ι : Type) [Fintype ι] (M C : ℕ) := 4 * budget M C * Fintype.card (ι × ι)

end
end OrchardRoots.Motion

-- TwoRatios
/-
# A common neighboring column gives a ratio on the second side

If the ratio of two coefficients is fixed on each row, a single
common neighboring column suffices to recover the complementary
ratio on the remaining columns away from a single line.
-/

namespace OrchardRoots.Motion
open Finset
open scoped Classical
noncomputable section
variable {ι I : Type} {x z : ι → P} {y : P} {s : ι → ℝ}

def mixes (φ : P → ℝ) : Prop :=
  ∀ a b p : P, ∀ t : ℝ, p = t • a + (1-t) • b → φ p = t * φ a + (1-t) * φ b

lemma Cell.interpolate (o : Cell x z y s) (i : ι) : y = s i • x i + (1-s i) • z i := by
  linear_combination (norm := module) -(o.on i).1

lemma Cell.distinctZ (o : Cell x z y s) : Function.Injective z := by
  intro i j e
  by_contra ne
  have a : wedge (x i-y) (z i-y) = 0 := o.on.col i
  rw [e,(o.on j).2,wedge_smul'] at a
  have b := (mul_eq_zero.mp a).resolve_left (neg_ne_zero.mpr (o.nz j))
  exact o.sep i j ne (by rw [(o.on j).1,wedge_smul',b,mul_zero])

lemma Cell.separated (o : Cell x z y s) {i j : ι} (ne : i ≠ j) : x i ≠ z i := by
  intro e
  have h := (o.on i).1
  rw [e,sub_self,smul_zero] at h
  exact o.apart ne (e.trans (sub_eq_zero.mp h))

lemma Cell.equation (o : Cell x z y s) {i j : ι} {t : ℝ}
    (e : s i = t*s j) {φ : P → ℝ} (hf : mixes φ) :
    s j * (t * φ (x i) - φ (x j)) =
      (1-s j) * φ (z j) - (1-s i) * φ (z i) := by
  have a := hf _ _ _ _ (o.interpolate i)
  have b := hf _ _ _ _ (o.interpolate j)
  linear_combination b - a - φ (x i) * e

def axis (a b : P) (p : P) := wedge (a-p) (b-p)

lemma axis_mixes (a b : P) : mixes (axis a b) := by
  rintro u v _ t rfl
  simp only [axis,wedge,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma axis_left (a b : P) : axis a b a = 0 := by simp [axis,wedge]
lemma axis_right (a b : P) : axis a b b = 0 := by simp [axis,wedge]

variable {A : Finset P} {S : Finset I} {X Z : I → ι → P}
  {Y : I → P} {W : I → ι → ℝ} {n K k : ℕ}

lemma complement {i j : ι} (o : Table A S X Z Y W) (f : (ι → P) → ℝ)
    (e : ∀ a ∈ S, W a i = f (X a) * W a j)
    (b : ι → P) {a : I} (ha : a ∈ S)
    (other : ∃ t ∈ S, X t = X a ∧ Z t = b)
    (off : axis (b i) (b j) (Z a i) ≠ 0) :
    (1-W a i) = axis (b i) (b j) (Z a j) / axis (b i) (b j) (Z a i) * (1-W a j) := by
  obtain ⟨t,ht,xt,zt⟩ := other
  have h := (o.cell t ht).equation (e t ht) (axis_mixes (b i) (b j))
  rw [xt,zt,axis_left,axis_right,mul_zero,mul_zero,sub_zero] at h
  have d := (mul_eq_zero.mp h).resolve_left ((o.cell t ht).nz j)
  have r := (o.cell a ha).equation (e a ha) (axis_mixes (b i) (b j))
  rw [d,mul_zero] at r
  field_simp
  linear_combination r

def colCost (K : ℕ) := 2*(2*K)^2

lemma paired_ratios (o : Table A S X Z Y W) (hn : 0 < n) (an : A.card ≤ n)
    (cap : Capped A k) (big : colCost K * k ≤ n)
    (mass : n^2 ≤ K*S.card) (i j : ι) (ij : i ≠ j)
    (f : (ι → P) → ℝ) (e : ∀ a ∈ S, W a i = f (X a) * W a j) :
    ∃ T ⊆ S, n^2 ≤ colCost K * T.card ∧
      ∃ g : (ι → P) → ℝ, ∀ a ∈ T, 1-W a i = g (Z a) * (1-W a j) := by
  obtain ⟨b,hb,R,rs,rd,other⟩ := many_neighbors X Z (dense_nonempty hn mass)
    ((o.xn i).trans an) ((o.zn i).trans an) o.pair
  have dense := kept_size (C := K) hn (mass.trans (Nat.mul_le_mul_right _ (by omega))) rd
  have sep : b i ≠ b j := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
    exact (o.cell t ht).distinctZ.ne ij
  let off := fun a => axis (b i) (b j) (Z a i) ≠ 0
  refine ⟨R.filter off,(filter_subset ..).trans rs,?_,
    fun w => axis (b i) (b j) (w j) / axis (b i) (b j) (w i),?_⟩
  · apply survive X off (((o.sub rs).xn i).trans an) dense
    intro w _
    apply le_trans _ big
    apply Nat.mul_le_mul_left
    let U := (sectionAt R X w).filter fun a => ¬ off a
    have h (a : I) (ha : a ∈ U) :
        a ∈ S ∧ X a = w ∧ wedge (b i-Z a i) (b j-Z a i) = 0 := by
      obtain ⟨hu,hv⟩ := mem_filter.mp ha
      exact ⟨rs (mem_filter.mp hu).1,(mem_filter.mp hu).2,not_ne_iff.mp hv⟩
    refine Homot.cap_image cap U (fun a => Z a i) ?_ (fun a ha => o.mz a (h a ha).1 i)
      (b i) (b j-b i) (fun a ha => det_line sep (h a ha).2.2)
    intro a ha c hc ez
    obtain ⟨as',ax,_⟩ := h a ha
    obtain ⟨cs,cx,_⟩ := h c hc
    exact o.pair a as' c cs (ax.trans cx.symm) (o.sameZ a as' c cs i ez)
  intro a ha
  obtain ⟨ar,axisNe⟩ := mem_filter.mp ha
  exact complement o f e b (rs ar) (other a ar) axisNe

end
end OrchardRoots.Motion

-- Separate
/-
# From two complementary ratios to one weight per endpoint

The labels used below are the actual endpoint coordinates at one fixed
slot. Their ordered pairs still distinguish the original edge IDs.
-/

namespace OrchardRoots.Motion
open Finset Spatial
open scoped Classical
noncomputable section

variable {ι I : Type} {A : Finset P} {S : Finset I} {X Z : I → ι → P}
  {Y : I → P} {W : I → ι → ℝ} {n K k : ℕ}

def coord : Fin 3 → P → ℝ := ![fun _ => 1, Prod.fst, Prod.snd]

lemma coord_mixes (i : Fin 3) : mixes (coord i) := by
  rintro a b _ t rfl
  fin_cases i
  · change (1:ℝ) = t*1 + (1-t)*1
    ring
  · rfl
  · rfl

lemma coord_nonzero (a b : P) (t : ℝ) :
    ∃ i, a = b ∨ t * coord i a - coord i b ≠ 0 := by
  by_cases ne : a = b
  · exact ⟨0,Or.inl ne⟩
  by_cases e : t = 1
  · subst t
    by_cases h : a.1 = b.1
    · refine ⟨2,Or.inr fun eq => ne (Prod.ext h ?_)⟩
      change 1*a.2-b.2 = 0 at eq
      linarith
    refine ⟨1,Or.inr fun eq => h ?_⟩
    change 1*a.1-b.1 = 0 at eq
    linarith
  refine ⟨0,Or.inr fun eq => e ?_⟩
  change t*1-1 = 0 at eq
  linarith

lemma label_function (S : Finset I) (x : I → ι → P) (j : ι)
    (same : ∀ a ∈ S, ∀ b ∈ S, ∀ i, x a i = x b i → x a = x b)
    (val : (ι → P) → ℝ) (nz : ∀ a ∈ S, val (x a) ≠ 0) :
    ∃ u : P → ℝ, (∀ p, u p ≠ 0) ∧ ∀ a ∈ S, u (x a j) = val (x a) := by
  have h (p : P) : ∃ t : ℝ, t ≠ 0 ∧ ∀ a ∈ S, x a j = p → t = val (x a) := by
    by_cases e : ∃ b ∈ S, x b j = p
    · obtain ⟨b,hb,rfl⟩ := e
      exact ⟨_,nz b hb,fun a ha eq => congrArg val (same b hb a ha j eq.symm)⟩
    exact ⟨1,one_ne_zero,fun a ha eq => (e ⟨a,ha,eq⟩).elim⟩
  choose u nu he using h
  exact ⟨u,nu,fun a ha => he _ a ha rfl⟩

lemma scalar_weights {a b s : ℝ} (an : a ≠ 0) (bn : b ≠ 0) (w : P)
    (e : s*a = (1-s)*b) :
    a⁻¹ • ((1-s) • w) = (-b⁻¹) • ((-s) • w) := by
  rw [← mul_smul,← mul_smul]
  congr 1
  field_simp
  linear_combination -e

lemma weighted_pairs (o : Table A S X Z Y W) (i j : ι) (ij : i ≠ j)
    (a b : (ι → P) → ℝ) (an : ∀ r ∈ S, a (X r) ≠ 0)
    (eq : ∀ r ∈ S, W r j * a (X r) = (1-W r j) * b (Z r)) :
    ∃ u v : P → ℝ, (∀ p, u p ≠ 0) ∧ (∀ p, v p ≠ 0) ∧
      S.card ≤ (agreements A u v).card := by
  have bn (r) (hr : r ∈ S) : b (Z r) ≠ 0 := by
    intro h
    have e := eq r hr
    rw [h,mul_zero] at e
    exact mul_ne_zero ((o.cell r hr).nz j) (an r hr) e
  obtain ⟨u,nu,hu⟩ := label_function S X j o.sameX (fun x => (a x)⁻¹)
    (fun r hr => inv_ne_zero (an r hr))
  obtain ⟨v,nv,hv⟩ := label_function S Z j o.sameZ (fun z => -(b z)⁻¹)
    (fun r hr => neg_ne_zero.mpr (inv_ne_zero (bn r hr)))
  refine ⟨u,v,nu,nv,card_le_card_of_injOn (fun r => (X r j,Z r j)) ?_ ?_⟩
  · intro r hr
    have c := o.cell r hr
    refine mem_filter.mpr ⟨mem_product.mpr ⟨o.mx r hr j,o.mz r hr j⟩,
      c.separated ij.symm,Y r,o.my r hr,?_⟩
    change u (X r j) • (X r j - Y r) = v (Z r j) • (Z r j - Y r)
    rw [hu r hr,hv r hr,(c.on j).1,(c.on j).2]
    exact scalar_weights (an r hr) (bn r hr) _ (eq r hr)
  intro r hr q hq e
  exact o.pair r hr q hq (o.sameX r hr q hq j (congrArg Prod.fst e))
    (o.sameZ r hr q hq j (congrArg Prod.snd e))

theorem separate (o : Table A S X Z Y W) (hn : 0 < n) (d : n^2 ≤ K*S.card)
    (i j : ι) (ij : i ≠ j) (f g : (ι → P) → ℝ)
    (e : ∀ r ∈ S, W r i = f (X r) * W r j)
    (h : ∀ r ∈ S, 1-W r i = g (Z r) * (1-W r j)) :
    ∃ u v : P → ℝ, (∀ p, u p ≠ 0) ∧ (∀ p, v p ≠ 0) ∧
      n^2 ≤ K * 3 * (agreements A u v).card := by
  choose l hl using fun r => coord_nonzero (X r i) (X r j) (f (X r))
  obtain ⟨m,T,ts,mass,good⟩ := color l hn d
  rw [Fintype.card_fin] at mass
  let a := fun x => f x * coord m (x i) - coord m (x j)
  let b := fun z => coord m (z j) - g z * coord m (z i)
  have nz (r) (hr : r ∈ T) : a (X r) ≠ 0 := by
    unfold a
    rw [← good r hr]
    exact (hl r).resolve_left ((o.cell r (ts hr)).distinct.ne ij)
  have eq (r) (hr : r ∈ T) : W r j * a (X r) = (1-W r j) * b (Z r) := by
    have e' := (o.cell r (ts hr)).equation (e r (ts hr)) (coord_mixes m)
    rw [h r (ts hr)] at e'
    unfold a b
    linear_combination e'
  obtain ⟨u,v,nu,nv,bound⟩ := weighted_pairs (o.sub ts) i j ij a b nz eq
  exact ⟨u,v,nu,nv,mass.trans (Nat.mul_le_mul_left _ bound)⟩

end
end OrchardRoots.Motion

-- AlignedCapture
namespace OrchardRoots.Motion

lemma reciprocal_budget (δ : ℝ) (hd : 0 < δ) :
    ∃ K : ℕ, 0 < K ∧ ∀ n t : ℕ, δ*(n:ℝ)^2 ≤ t → n^2 ≤ K*t := by
  obtain ⟨K,hk⟩ := exists_nat_gt δ⁻¹
  have pos : 0 < (K:ℝ) := (inv_pos.mpr hd).trans hk
  have q : (1:ℝ) ≤ K*δ := by rw [← div_le_iff₀ hd,one_div]; exact hk.le
  refine ⟨K,by exact_mod_cast pos,?_⟩
  intro n t dt
  have e : (n : ℝ)^2 ≤ K*t := calc
    _ ≤ K*δ*(n:ℝ)^2 := le_mul_of_one_le_left (by positivity) q
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left dt pos.le
  exact_mod_cast e

end OrchardRoots.Motion

-- Cube
/-
# Anchoring the energy of a table of collinear triples

This file works over any three alphabets. A corner and three labels
determine the whole cube. This encodes the energy as a subset of a product
of actual records with potential transfers, with no cleanup of coincidences.
-/

namespace OrchardRoots
open Finset
open scoped Classical
noncomputable section

structure LatinTable (X Y Z : Type) where
  A : Finset X
  B : Finset Y
  C : Finset Z
  T : Finset (X × Y × Z)
  sub : T ⊆ A ×ˢ (B ×ˢ C)
  xy : ∀ x y z z', (x,y,z) ∈ T → (x,y,z') ∈ T → z = z'
  xz : ∀ x y y' z, (x,y,z) ∈ T → (x,y',z) ∈ T → y = y'
  yz : ∀ x x' y z, (x,y,z) ∈ T → (x',y,z) ∈ T → x = x'

namespace LatinTable

variable {X Y Z : Type} (L : LatinTable X Y Z)
abbrev Record (X Y Z : Type) := X × Y × Z
abbrev Anchor (X Y : Type) := X × X × Y
abbrev Rows (X : Type) := (X × X) × (X × X)
abbrev Cols (Y : Type) := (Y × Y) × (Y × Y)

def link (x a : X) (y b : Y) : Prop :=
  ∃ z ∈ L.C, (x,y,z) ∈ L.T ∧ (a,b,z) ∈ L.T

def square (q : Rows X) (w : Y × Y) : Prop :=
  L.link q.1.1 q.1.2 w.1 w.2 ∧ L.link q.2.1 q.2.2 w.1 w.2

def rows : Finset (Rows X) := (L.A ×ˢ L.A) ×ˢ (L.A ×ˢ L.A)

def cubes : Finset (Rows X × Cols Y) :=
  (L.rows ×ˢ ((L.B ×ˢ L.B) ×ˢ (L.B ×ˢ L.B))).filter
    (fun w => L.square w.1 w.2.1 ∧ L.square w.1 w.2.2)

def anchors : Finset (Anchor X Y) := L.A ×ˢ (L.A ×ˢ L.B)

/-- An anchor fixes two opposite rows and the second column of the far face. -/
def jump (a : Anchor X Y) (x x' : X) : Prop :=
  ∃ d ∈ L.B, L.link x a.1 d a.2.2 ∧ L.link x' a.2.1 d a.2.2

def pass (a : Anchor X Y) (z z' : Z) : Prop :=
  ∃ b ∈ L.B, (a.1,b,z) ∈ L.T ∧ (a.2.1,b,z') ∈ L.T

def move (a : Anchor X Y) (t u : Record X Y Z) : Prop :=
  t ∈ L.T ∧ u ∈ L.T ∧ t.2.1 = u.2.1 ∧ L.jump a t.1 u.1 ∧ L.pass a t.2.2 u.2.2

def usable (a : Anchor X Y) (t : Record X Y Z) : Prop := ∃ u, L.move a t u

def dest (a : Anchor X Y) (t : Record X Y Z) :=
  if h : L.usable a t then Classical.choose h else t

lemma dest_spec {a : Anchor X Y} {t : Record X Y Z} (h : L.usable a t) :
    L.move a t (L.dest a t) := by
  rw [dest,dif_pos h]
  exact Classical.choose_spec h

lemma link_row {x a a' : X} {y b : Y}
    (u : L.link x a y b) (v : L.link x a' y b) : a = a' := by
  obtain ⟨z,_,h,h'⟩ := u
  obtain ⟨w,_,g,g'⟩ := v
  cases L.xy _ _ _ _ h g
  exact L.yz _ _ _ _ h' g'

lemma link_base {x x' a : X} {y b : Y}
    (u : L.link x a y b) (v : L.link x' a y b) : x = x' := by
  obtain ⟨z,_,h,h'⟩ := u
  obtain ⟨w,_,g,g'⟩ := v
  cases L.xy _ _ _ _ h' g'
  exact L.yz _ _ _ _ h g

lemma link_col {x a : X} {y y' b : Y}
    (u : L.link x a y b) (v : L.link x a y' b) : y = y' := by
  obtain ⟨z,_,h,h'⟩ := u
  obtain ⟨w,_,g,g'⟩ := v
  cases L.xy _ _ _ _ h' g'
  exact L.xz _ _ _ _ h g

lemma link_right {x a : X} {y b b' : Y}
    (u : L.link x a y b) (v : L.link x a y b') : b = b' := by
  obtain ⟨z,_,h,h'⟩ := u
  obtain ⟨w,_,g,g'⟩ := v
  cases L.xy _ _ _ _ h g
  exact L.xz _ _ _ _ h' g'

lemma jump_iff {a : Anchor X Y} {x x' v v' : X}
    (u : L.jump a x v) (w : L.jump a x' v') : v = v' ↔ x = x' := by
  obtain ⟨d,_,h,g⟩ := u
  obtain ⟨e,_,h',g'⟩ := w
  constructor
  · rintro rfl
    cases L.link_col g g'
    exact L.link_base h h'
  · rintro rfl
    cases L.link_col h h'
    exact L.link_base g g'

lemma pass_iff {a : Anchor X Y} {z z' v v' : Z}
    (u : L.pass a z v) (w : L.pass a z' v') : v = v' ↔ z = z' := by
  obtain ⟨d,_,h,g⟩ := u
  obtain ⟨e,_,h',g'⟩ := w
  constructor
  · rintro rfl
    cases L.xz _ _ _ _ g g'
    exact L.xy _ _ _ _ h h'
  · rintro rfl
    cases L.xz _ _ _ _ h h'
    exact L.xy _ _ _ _ g g'

lemma aligned {a : Anchor X Y} {t u : Record X Y Z} (ht : L.usable a t) (hu : L.usable a u) :
    ((L.dest a t).1 = (L.dest a u).1 ↔ t.1 = u.1) ∧
    ((L.dest a t).2.1 = (L.dest a u).2.1 ↔ t.2.1 = u.2.1) ∧
    ((L.dest a t).2.2 = (L.dest a u).2.2 ↔ t.2.2 = u.2.2) := by
  obtain ⟨_,_,h,j,k⟩ := L.dest_spec ht
  obtain ⟨_,_,h',j',k'⟩ := L.dest_spec hu
  exact ⟨L.jump_iff j j', by rw [h,h'], L.pass_iff k k'⟩

lemma jump_bound (x x' : X) :
    (L.anchors.filter (fun a => L.jump a x x')).card ≤ L.B.card^2 := by
  let F := L.anchors.filter (fun a => L.jump a x x')
  have ex (a) (h : a ∈ F) := (show L.jump a x x' from (mem_filter.mp h).2)
  have hin (a) (h : a ∈ F) : a.2.2 ∈ L.B :=
    (mem_product.mp (mem_product.mp (mem_filter.mp h).1).2).2
  let code (a) (h : a ∈ F) := (Classical.choose (ex a h),a.2.2)
  let set := F.attach.image (fun a => code a.1 a.2)
  have uniq : Set.InjOn (fun a : ↥F => code a.1 a.2) (↑F.attach) := by
    intro a _ b _ eq
    obtain ⟨d,e⟩ := Prod.mk.inj eq
    obtain ⟨_,ha,ka⟩ := Classical.choose_spec (ex a.1 a.2)
    obtain ⟨_,hb,kb⟩ := Classical.choose_spec (ex b.1 b.2)
    rw [d,e] at ha ka
    exact Subtype.ext (Prod.ext (L.link_row ha hb) (Prod.ext (L.link_row ka kb) e))
  have sub : set ⊆ L.B ×ˢ L.B := by
    intro c hc
    obtain ⟨a,_,rfl⟩ := mem_image.mp hc
    exact mem_product.mpr ⟨(Classical.choose_spec (ex a.1 a.2)).1,hin _ a.2⟩
  calc
    _ = F.attach.card := card_attach.symm
    _ = set.card := (card_image_of_injOn uniq).symm
    _ ≤ (L.B ×ˢ L.B).card := card_le_card sub
    _ = _ := by rw [card_product,sq]

lemma size : L.T.card ≤ L.A.card * L.B.card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun t => (t.1,t.2.1))
  · intro t ht
    obtain ⟨h,h'⟩ := mem_product.mp (L.sub ht)
    exact mem_product.mpr ⟨h,(mem_product.mp h').1⟩
  · rintro ⟨x,y,z⟩ h ⟨a,b,c⟩ h' e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rw [L.xy _ _ _ _ h h']

def footprint (w : Rows X × Cols Y) : X × Y × Anchor X Y :=
  (w.1.1.1, w.2.1.1, w.1.1.2, w.1.2.2, w.2.2.2)

lemma footprint_injective : Set.InjOn (footprint (X := X) (Y := Y)) (L.cubes : Set (Rows X × Cols Y)) := by
  rintro ⟨⟨⟨x,a⟩,r,s⟩,⟨b,c⟩,d,e⟩ hu ⟨⟨⟨x',a'⟩,r',s'⟩,⟨b',c'⟩,d',e'⟩ hv h
  change (x,b,a,s,e) = (x',b',a',s',e') at h
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩
  have p : L.link x a b c ∧ L.link r s b c := (mem_filter.mp hu).2.1
  have p' : L.link x a b c' ∧ L.link r' s b c' := (mem_filter.mp hv).2.1
  have q : L.link x a d e ∧ L.link r s d e := (mem_filter.mp hu).2.2
  have q' : L.link x a d' e ∧ L.link r' s d' e := (mem_filter.mp hv).2.2
  cases L.link_right p.1 p'.1
  cases L.link_base p.2 p'.2
  cases L.link_col q.1 q'.1
  rfl

def witnesses (q : Rows X) : Finset (Y × Y) :=
  (L.B ×ˢ L.B).filter (L.square q)

lemma cubes_eq_sum : L.cubes.card = ∑ q ∈ L.rows, (L.witnesses q).card ^ 2 := by
  calc
    _ = ∑ q ∈ L.rows,
        (((L.B ×ˢ L.B) ×ˢ (L.B ×ˢ L.B)).filter
          (fun w => L.square q w.1 ∧ L.square q w.2)).card := by
      rw [cubes,Finset.card_filter,sum_product]
      exact sum_congr rfl fun q _ => (Finset.card_filter ..).symm
    _ = _ := by simp_rw [filter_product,card_product,sq,witnesses]

/-- The off-diagonal energy from the public Green R5 statement.
The auxiliary column and row distinctness restrictions only decrease the count. -/
def transitions (b c : Y) : Finset (X × X) :=
  (L.A ×ˢ L.A).filter (fun a => a.1 ≠ a.2 ∧ L.link a.1 a.2 b c)

def weight (q : Rows X) : ℕ :=
  ((L.B ×ˢ L.B).filter (fun b => b.1 ≠ b.2 ∧
      q.1 ∈ L.transitions b.1 b.2 ∧ q.2 ∈ L.transitions b.1 b.2)).card

def energy : ℕ :=
  ∑ q ∈ L.rows.filter (fun q => q.1 ≠ q.2 ∧ 0 < L.weight q), L.weight q * (L.weight q - 1)

end LatinTable
end
end OrchardRoots

-- Transfer
/-
# Simultaneous transfers and disjoint supports

If a positive proportion of pairs (record, anchor) are usable, and only
a small number of anchors send one record to a prescribed carrier, then
many records admit the same list of transfers on distinct carriers.
-/
namespace OrchardRoots
open Finset
open scoped Classical
noncomputable section

namespace Transfer

variable {I U Q : Type}

/-- Select records whose usable anchor set has at least half the given density. -/
lemma substantial (T : Finset I) (A : Finset U) (good : I → Finset U)
    {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ : 0 < δ)
    (ht : T.card ≤ n^2) (ha : A.card ≤ n^3) (sub : ∀ t ∈ T, good t ⊆ A)
    (many : δ * (n : ℝ)^5 ≤ ↑(∑ t ∈ T, (good t).card)) :
    ∃ S ⊆ T, δ/2 * (n : ℝ)^2 ≤ S.card ∧
      ∀ t ∈ S, δ/2 * (n : ℝ)^3 ≤ (good t).card := by
  let large (t : I) := δ/2 * (n : ℝ)^3 ≤ (good t).card
  let S := T.filter large
  refine ⟨S,filter_subset ..,?_,fun _ h => (mem_filter.mp h).2⟩
  have row (t : I) (h : t ∈ T) : ((good t).card : ℝ) ≤
      (if large t then (n : ℝ)^3 else 0) + δ/2 * (n : ℝ)^3 := by
    split
    · exact le_add_of_le_of_nonneg
        (by exact_mod_cast ((card_le_card (sub t h)).trans ha)) (by positivity)
    · next hx => rw [zero_add]; exact (lt_of_not_ge hx).le
  have budget : δ * (n : ℝ)^5 ≤ S.card * (n : ℝ)^3 + (n : ℝ)^2 * (δ/2 * (n : ℝ)^3) := by
    rw [Nat.cast_sum] at many
    refine many.trans ((sum_le_sum row).trans ?_)
    rw [sum_add_distrib,← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity))
  apply le_of_mul_le_mul_right _ (show 0 < (n : ℝ)^3 by positivity)
  linarith

/-- Remove all anchors hitting one of the forbidden carriers. -/
lemma avoid (D : Finset U) (loc : U → Q) (forbidden : Finset Q)
    {b : ℕ} (few : ∀ q, (D.filter (fun u => loc u = q)).card ≤ b) :
    D.card ≤ (D.filter (fun u => loc u ∉ forbidden)).card + forbidden.card * b := by
  have hm : Set.MapsTo loc (↑(D.filter (fun u => loc u ∈ forbidden))) (↑forbidden) :=
    fun _ h => (mem_filter.mp h).2
  have upper : (D.filter (fun u => loc u ∈ forbidden)).card ≤ forbidden.card * b := by
    rw [card_eq_sum_card_fiberwise hm]
    calc
      _ ≤ ∑ _ ∈ forbidden, b := by
        refine sum_le_sum fun q _ => le_trans (card_le_card ?_) (few q)
        exact filter_subset_filter _ (filter_subset ..)
      _ = _ := by rw [sum_const,smul_eq_mul]
  have h := card_filter_add_card_filter_not (s := D) (fun u => loc u ∈ forbidden)
  omega

lemma popular (S : Finset I) (A : Finset U) (choices : I → Finset U)
    {B : ℝ} (hB : 0 < B) (hs : S.Nonempty) (ha : (A.card : ℝ) ≤ B)
    (sub : ∀ t ∈ S, choices t ⊆ A) {ρ : ℝ} (hr : 0 < ρ)
    (many : ∀ t ∈ S, ρ * B ≤ (choices t).card) :
    ∃ u ∈ A, ρ * S.card ≤ ((S.filter (fun t => u ∈ choices t)).card : ℝ) := by
  obtain ⟨t,ht⟩ := hs
  have pos : 0 < ((choices t).card : ℝ) := lt_of_lt_of_le (by positivity) (many t ht)
  have hn : A.Nonempty := (card_pos.mp (by exact_mod_cast pos : 0 < (choices t).card)).mono (sub t ht)
  let hits (u) := S.filter (fun t => u ∈ choices t)
  obtain ⟨u,hu,hm⟩ := A.exists_max_image (fun u => (hits u).card) hn
  refine ⟨u,hu,?_⟩
  have total : (∑ t ∈ S, (choices t).card) = ∑ a ∈ A, (hits a).card := by
    calc
      _ = ∑ t ∈ S, (A.filter (fun a => a ∈ choices t)).card := by
        refine sum_congr rfl fun i hi => congrArg card ?_
        ext x
        rw [mem_filter]
        exact ⟨fun h => ⟨sub i hi h,h⟩,fun h => h.2⟩
      _ = _ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun i a => a ∈ choices i)
  apply le_of_mul_le_mul_left _ hB
  calc
    _ = ∑ _ ∈ S, ρ * B := by rw [sum_const,nsmul_eq_mul];ring
    _ ≤ ∑ t ∈ S, ((choices t).card : ℝ) := sum_le_sum many
    _ = ∑ a ∈ A, ((hits a).card : ℝ) := by rw [← Nat.cast_sum,← Nat.cast_sum,total]
    _ ≤ ∑ _ ∈ A, ((hits u).card : ℝ) := sum_le_sum (fun a h => Nat.cast_le.mpr (hm a h))
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right ha (by positivity)

/-- The set of forbidden carriers includes the base carrier.
At step r the at most r+1 forbidden carriers use up at most δ/4 of n³. -/
theorem choose_many (T : Finset I) (A : Finset U) (good : I → Finset U)
    (base : I → Q) (loc : U → I → Q) (m n k : ℕ) {δ : ℝ}
    (hn : 0 < n) (hδ : 0 < δ)
    (ht : T.card ≤ n^2) (ha : A.card ≤ n^3) (sub : ∀ t ∈ T, good t ⊆ A)
    (many : δ * (n : ℝ)^5 ≤ ↑(∑ t ∈ T, (good t).card))
    (few : ∀ t ∈ T, ∀ q, ((good t).filter fun u => loc u t = q).card ≤ k * n^2)
    (size : (m : ℝ) * k ≤ δ/4 * n) :
    ∃ S ⊆ T, δ/2 * (δ/4)^m * (n : ℝ)^2 ≤ S.card ∧
      ∃ F : Finset U, F.card = m ∧ ∀ t ∈ S,
        δ/2 * (n : ℝ)^3 ≤ (good t).card ∧
        (∀ u ∈ F, u ∈ good t ∧ loc u t ≠ base t) ∧ Set.InjOn (fun u => loc u t) (↑F) := by
  induction m with
  | zero =>
    obtain ⟨S,st,h,rich⟩ := substantial T A good hn hδ ht ha sub many
    refine ⟨S,st,by simpa using h,∅,rfl,?_⟩
    intro t hmem
    exact ⟨rich t hmem,by simp,by simp⟩
  | succ r ih =>
    obtain ⟨S,st,hs,F,hF,valid⟩ := ih
      (le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ r))
        (Nat.cast_nonneg _)) size)
    have hpos : 0 < (S.card : ℝ) := lt_of_lt_of_le (by positivity) hs
    have sn : S.Nonempty := card_pos.mp (by exact_mod_cast hpos)
    let bad (t : I) := insert (base t) (F.image fun u => loc u t)
    let choices (t : I) := (good t).filter (fun u => loc u t ∉ bad t)
    have sb (t) (h : t ∈ S) : choices t ⊆ A := (filter_subset ..).trans (sub t (st h))
    have baseLarge : ∀ t ∈ S, δ/2 * (n : ℝ)^3 ≤ (good t).card := fun t h => (valid t h).1
    have available (t) (h : t ∈ S) : δ/4 * (n : ℝ)^3 ≤ (choices t).card := by
      have small : (bad t).card ≤ r + 1 := by
        unfold bad
        exact (card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans_eq hF) 1)
      have hle : ((good t).card : ℝ) ≤
          (choices t).card + ((bad t).card : ℝ) * ((k : ℝ) * n^2) := by
        exact_mod_cast avoid (good t) (fun u => loc u t) (bad t) (few t (st h))
      have lost : ((bad t).card : ℝ) * ((k : ℝ) * n^2) ≤ δ/4 * (n : ℝ)^3 := by
        calc
          _ = ((bad t).card : ℝ) * k * (n : ℝ)^2 := by ring
          _ ≤ (δ/4 * n) * (n : ℝ)^2 := mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr small) (Nat.cast_nonneg _)).trans size)
            (sq_nonneg _)
          _ = _ := by ring
      linarith [baseLarge t h]
    obtain ⟨u,_,hu⟩ := popular S A choices (show 0 < (n : ℝ)^3 by positivity)
      sn (by exact_mod_cast ha) sb (show 0 < δ/4 by positivity) available
    let V := S.filter (fun t => u ∈ choices t)
    have hv : δ/2 * (δ/4)^r.succ * (n : ℝ)^2 ≤ V.card := by
      rw [pow_succ]
      exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left hs
        (show 0 ≤ δ/4 by positivity)).trans hu)
    have hne : V.Nonempty :=
      card_pos.mp (by exact_mod_cast (lt_of_lt_of_le (by positivity) hv : 0 < (V.card : ℝ)))
    obtain ⟨v,hv'⟩ := hne
    have un : u ∉ F := fun h =>
      (mem_filter.mp (show u ∈ choices v from (mem_filter.mp hv').2)).2
        (mem_insert_of_mem (mem_image_of_mem _ h))
    refine ⟨V,(filter_subset ..).trans st,hv,insert u F,by rw [card_insert_of_notMem un,hF],?_⟩
    intro t h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    obtain ⟨hgood,hbad⟩ := mem_filter.mp h₂
    obtain ⟨hrich,hvalid,hinj⟩ := valid t h₁
    have fresh (w) (hw : w ∈ F) : loc u t ≠ loc w t :=
      fun e => hbad (mem_insert_of_mem (mem_image.mpr ⟨w,hw,e.symm⟩))
    refine ⟨hrich,?_,?_⟩
    · intro w hw
      rcases mem_insert.mp hw with rfl | hw'
      · exact ⟨hgood,fun e => hbad (mem_insert.mpr (.inl e))⟩
      · exact hvalid w hw'
    · intro w hw y hy e
      rcases mem_insert.mp hw with rfl | hww <;> rcases mem_insert.mp hy with rfl | hyy
      · rfl
      · exact (fresh _ hyy e).elim
      · exact (fresh _ hww e.symm).elim
      · exact hinj hww hyy e

end Transfer
end
end OrchardRoots

-- Family
namespace OrchardRoots.Energy
open Finset Green69 LatinTable
open scoped Classical
noncomputable section

abbrev Pt := ℝ × ℝ
abbrev Line := AffineSubspace ℝ Pt
abbrev Row := Record Pt Pt Pt
abbrev Key := Anchor Pt Pt
abbrev Table := LatinTable Pt Pt Pt

def lineOf (t : Row) : Line := line[ℝ, t.1, t.2.1]
def mark (t : Row) : Fin 3 → Pt := ![t.1,t.2.1,t.2.2]

structure Planar (A : Finset Pt) (k : ℕ) (L : Table) : Prop where
  cap : AtMostOnLine k A
  rows : L.A ⊆ A
  cols : L.B ⊆ A
  out : L.C ⊆ A
  one : Disjoint L.A L.B
  two : Disjoint L.A L.C
  three : Disjoint L.B L.C
  col : ∀ t ∈ L.T, t.2.2 ∈ line[ℝ, t.1, t.2.1]

variable {A : Finset Pt} {k : ℕ} {L : Table}

lemma Planar.valid (h : Planar A k L) (t : Row) (ht : t ∈ L.T) :
    Function.Injective (mark t) ∧ (∀ i, mark t i ∈ A ∧ mark t i ∈ lineOf t) ∧
      lineOf t = line[ℝ, mark t 0, mark t 1] := by
  rcases t with ⟨x,y,z⟩
  obtain ⟨hx,hy,hz⟩ := (show x ∈ L.A ∧ y ∈ L.B ∧ z ∈ L.C by simpa using L.sub ht)
  have xy : x ≠ y := fun e => disjoint_left.mp h.one hx (e.symm ▸ hy)
  have xz : x ≠ z := fun e => disjoint_left.mp h.two hx (e.symm ▸ hz)
  have yz : y ≠ z := fun e => disjoint_left.mp h.three hy (e.symm ▸ hz)
  refine ⟨?_,?_,rfl⟩
  · intro a b
    fin_cases a <;> fin_cases b <;>
      simp [mark,xy,Ne.symm xy,xz,Ne.symm xz,yz,Ne.symm yz]
  · intro i
    fin_cases i
    · exact ⟨h.rows hx,left_mem_affineSpan_pair _ _ _⟩
    · exact ⟨h.cols hy,right_mem_affineSpan_pair _ _ _⟩
    · exact ⟨h.out hz,h.col _ ht⟩

/-- A carrier that occurs in the table meets the sample in at most k points.
For noncarriers we use the empty set. -/
def onLine (A : Finset Pt) (L : Table) (ℓ : Line) : Finset Pt :=
  if ℓ ∈ L.T.image lineOf then A.filter (fun x => x ∈ ℓ) else ∅

lemma Planar.cap_line (h : Planar A k L) (ℓ : Line) : (onLine A L ℓ).card ≤ k := by
  unfold onLine
  split
  · next e =>
    obtain ⟨t,_,rfl⟩ := mem_image.mp e
    apply h.cap _ (filter_subset ..)
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨t.1,t.2.1 -ᵥ t.1, fun a ha => ?_⟩
    have ha' : a ∈ line[ℝ,t.1,t.2.1] := (mem_filter.mp ha).2
    rw [← vsub_vadd a t.1,vadd_left_mem_affineSpan_pair] at ha'
    obtain ⟨r,hr⟩ := ha'
    exact ⟨r,by rw [hr,vsub_vadd]⟩
  · simp

lemma Planar.first_two (h : Planar A k L) {t : Row} (ht : t ∈ L.T)
    {ℓ : Line} (he : lineOf t = ℓ) : t.1 ∈ onLine A L ℓ ∧ t.2.1 ∈ onLine A L ℓ := by
  subst ℓ
  rw [onLine,if_pos (mem_image_of_mem _ ht)]
  exact ⟨mem_filter.mpr ((h.valid _ ht).2.1 0),mem_filter.mpr ((h.valid _ ht).2.1 1)⟩

def choices (L : Table) (t : Row) := L.anchors.filter (fun u => L.usable u t)

lemma Planar.collision (h : Planar A k L) (t : Row) (ℓ : Line) :
    ((choices L t).filter (fun u => lineOf (L.dest u t) = ℓ)).card ≤ k * A.card^2 := by
  let hits (x : Pt) := L.anchors.filter (fun u => L.jump u t.1 x)
  have sub : (choices L t).filter (fun u => lineOf (L.dest u t) = ℓ) ⊆
      (onLine A L ℓ).biUnion hits := by
    intro u hu
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hu
    obtain ⟨ha,um⟩ := mem_filter.mp h₁
    have spec := L.dest_spec um
    exact mem_biUnion.mpr ⟨(L.dest u t).1,(h.first_two spec.2.1 h₂).1,
      mem_filter.mpr ⟨ha,spec.2.2.2.1⟩⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _ ∈ onLine A L ℓ, L.B.card ^ 2 := sum_le_sum (fun x _ => L.jump_bound t.1 x)
    _ = (onLine A L ℓ).card * L.B.card^2 := by rw [sum_const,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul (h.cap_line ℓ) (Nat.pow_le_pow_left (card_le_card h.cols) 2)

def transfer (L : Table) (a : Option Key) (t : Row) : Row :=
  match a with
  | none => t
  | some u => L.dest u t

def slots (F : Finset Key) : Finset (Option Key) := insert none (F.image some)

lemma slot_count (F : Finset Key) : (slots F).card = F.card+1 := by
  rw [slots,card_insert_of_notMem (by simp),card_image_of_injective F (show Function.Injective (@some Key) from fun _ _ e => Option.some.inj e)]

lemma slot_none (F : Finset Key) : none ∈ slots F := mem_insert_self ..

lemma slot_some {F : Finset Key} {a : Key} (ha : a ∈ F) : some a ∈ slots F :=
  mem_insert_of_mem (mem_image_of_mem _ ha)

structure Aligned (L : Table) (S : Finset Row) (F : Finset Key) : Prop where
  sub : S ⊆ L.T
  usable : ∀ t ∈ S, ∀ u ∈ F, L.usable u t
  left : ∀ t ∈ S, ∀ u ∈ F, lineOf (L.dest u t) ≠ lineOf t
  sep : ∀ t ∈ S, Set.InjOn (fun u => lineOf (L.dest u t)) (↑F)

variable {S : Finset Row} {F : Finset Key}

lemma Aligned.valid (p : Aligned L S F) {w : Option Key} (hw : w ∈ slots F)
    {t : Row} (ht : t ∈ S) : transfer L w t ∈ L.T := by
  cases w with
  | none => exact p.sub ht
  | some u =>
    have hu : u ∈ F := by simpa [slots] using hw
    exact (L.dest_spec (p.usable _ ht _ hu)).2.1

lemma Aligned.distinct (p : Aligned L S F) {t : Row} (ht : t ∈ S)
    {a b : Option Key} (ha : a ∈ slots F) (hb : b ∈ slots F)
    (e : lineOf (transfer L a t) = lineOf (transfer L b t)) : a = b := by
  cases a <;> cases b
  · rfl
  · exact (p.left t ht _ (by simpa [slots] using hb) e.symm).elim
  · exact (p.left t ht _ (by simpa [slots] using ha) e).elim
  · exact congrArg some (p.sep t ht (by simpa [slots] using ha) (by simpa [slots] using hb) e)

end
end OrchardRoots.Energy

-- Physical
namespace OrchardRoots.Motion
open Green69
noncomputable section

lemma capped_of_green {A : Finset P} {k : ℕ} (cap : AtMostOnLine k A) : Capped A k := by
  intro T sub p v col
  apply cap T sub
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p,v,fun x hx => ?_⟩
  obtain ⟨t,h⟩ := col x hx
  exact ⟨t,by rw [h]; change p+t • v = t • v + p; abel⟩

lemma affine_mem (p q : P) (t : ℝ) : p + t • (q-p) ∈ line[ℝ,p,q] := by
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t,?_⟩
  simp only [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add]
  abel

lemma coefficient {x z y : P} (hx : x ≠ y) (hz : z ≠ y) (h : y ∈ line[ℝ,z,x]) :
    ∃ s : ℝ, s ≠ 0 ∧ 1-s ≠ 0 ∧
      x-y = (1-s) • (x-z) ∧ z-y = (-s) • (x-z) := by
  obtain ⟨t,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  simp only [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add] at hx hz ⊢
  refine ⟨t,?_,?_,by module,by module⟩
  · rintro rfl
    exact hz (by module)
  intro e
  rw [← sub_eq_zero.mp e] at hx
  exact hx (by module)

end
end OrchardRoots.Motion

-- Velocities
/-
# Differentiating prescribed independent coordinates
-/

namespace OrchardRoots.Web
open Derivation
noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem assign [CharZero K] {ι : Type*} {x : ι → L} (h : AlgebraicIndependent K x) (v : ι → L) :
    ∃ H : Derivation K L L, ∀ i, H (x i) = v i := by
  obtain ⟨g,hg,c,e⟩ := Motion.free_motion h v
  let f : L →ₗ[K] L :=
    { toFun := fun a => (g a).snd
      map_add' := by intro a b; rw [map_add]; rfl
      map_smul' := by
        intro a b
        rw [RingHom.id_apply,Algebra.smul_def,Algebra.smul_def,map_mul,
          TrivSqZeroExt.snd_mul,hg,c,smul_zero,add_zero,smul_eq_mul] }
  have prod (a b : L) : f (a*b) = a • f b + b • f a := by
    change (g (a*b)).snd = _
    rw [map_mul,TrivSqZeroExt.snd_mul,hg,hg,op_smul_eq_smul]
    rfl
  exact ⟨Derivation.mk' f prod,e⟩

def Fixed (K : Type*) [Field K] [Algebra K L] (x : L) :=
  ∀ H : Derivation K L L, H x = 0

theorem algebraic_of_fixed [CharZero K] {x : L} (h : Fixed K x) : IsAlgebraic K x := by
  by_contra n
  have hv : AlgebraicIndependent K (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr n
  obtain ⟨H,e⟩ := assign hv (fun _ => 1)
  exact zero_ne_one ((h H).symm.trans (e ()))

/-- The vertical line-parameter derivative. -/
structure Vertical (u v : L) (E : Derivation K L L) : Prop where
  eu : E u = 0
  ev : E v = 1

variable {u v x y : L} {E : Derivation K L L}

/-- Infinitesimal transport between two coefficients. -/
def Link (u v : L) (E : Derivation K L L) (x y : L) :=
  ∀ H : Derivation K L L, H y = H u * E x + H v * E y

lemma Link.shift (p : Vertical u v E) (h : Link u v E x y) :
    Link u v E (E x) (E y) := by
  intro H
  have e := h ⁅H,E⁆
  simp only [commutator_apply,p.eu,p.ev,map_zero,Derivation.map_one_eq_zero,zero_sub] at e
  rw [h H,map_add,leibniz,leibniz] at e
  simp only [smul_eq_mul] at e
  linear_combination e

lemma Link.stop (p : Vertical u v E) (du : ∃ H : Derivation K L L, H u = 1)
    (h : Link u v E x y) (ey : E y = 0) : E (E x) = 0 := by
  obtain ⟨H,hu⟩ := du
  have e := h.shift p H
  rw [ey,map_zero,map_zero,mul_zero,add_zero,hu,one_mul] at e
  exact e.symm

end
end OrchardRoots.Web

-- TranslateCubic
/-
# A cubic in line coordinates descends to a fixed plane cubic

For G(X) = a + bX + cX² + dX³, the Link equations say that
H G = (X H u + H v) E G. Its Taylor expression in Y-uX-v terminates
after order three. We scale by six to keep integral coefficients.
-/

namespace OrchardRoots.Web
open Derivation
noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

def CubicAt (K : Type*) [Field K] [Algebra K L] (x y : L) :=
  ∃ a b c d e f g h i j : L,
    Fixed K a ∧ Fixed K b ∧ Fixed K c ∧ Fixed K d ∧ Fixed K e ∧ Fixed K f ∧
    Fixed K g ∧ Fixed K h ∧ Fixed K i ∧ Fixed K j ∧
    (g ≠ 0 ∨ h ≠ 0 ∨ i ≠ 0 ∨ j ≠ 0) ∧
    a + b*x + c*y + d*x^2 + e*x*y + f*y^2 + g*x^3 + h*x^2*y + i*x*y^2 + j*y^3 = 0

lemma vanish_ofNat (H : Derivation K L L) (n : ℕ) [n.AtLeastTwo] :
    H (OfNat.ofNat n : L) = 0 := H.map_natCast n

set_option maxHeartbeats 2000000 in
theorem descend [CharZero L] {a b c d u v x : L} {E : Derivation K L L}
    (ev : Vertical u v E) (du : ∃ H : Derivation K L L, H u = 1)
    (ha : Link u v E 0 a) (hb : Link u v E a b) (hc : Link u v E b c)
    (hd : Link u v E c d) (ed : E d = 0) (nd : d ≠ 0)
    (root : a + b*x + c*x^2 + d*x^3 = 0) : CubicAt K x (u*x+v) := by
  have ec := hd.stop ev du ed
  have eb := (hc.shift ev).stop ev du ec
  have ea := ((hb.shift ev).shift ev).stop ev du eb
  have ha' := ha.shift ev
  have ha'' := ha'.shift ev
  have ha''' := ha''.shift ev
  have hb' := hb.shift ev
  have hb'' := hb'.shift ev
  have hc' := hc.shift ev
  refine ⟨6*a - 6*v*E a + 3*v*v*E (E a) - v*v*v*E (E (E a)),
    6*b - 6*v*E b + 3*v*v*E (E b) - 6*u*E a + 6*u*v*E (E a) - 3*u*v*v*E (E (E a)),
    6*E a - 6*v*E (E a) + 3*v*v*E (E (E a)),
    6*c - 6*v*E c - 6*u*E b + 6*u*v*E (E b) + 3*u*u*E (E a) - 3*u*u*v*E (E (E a)),
    6*E b - 6*v*E (E b) - 6*u*E (E a) + 6*u*v*E (E (E a)),
    3*E (E a) - 3*v*E (E (E a)),
    6*d - 6*u*E c + 3*u*u*E (E b) - u*u*u*E (E (E a)),
    6*E c - 6*u*E (E b) + 3*u*u*E (E (E a)),
    3*E (E b) - 3*u*E (E (E a)), E (E (E a)), ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  case refine_11 =>
    by_contra! h
    obtain ⟨g,h,i,j⟩ := h
    apply nd
    linear_combination g/6 + u*h/6 + u^2*i/6 + u^3*j/6
  case refine_12 => linear_combination 6 * root
  all_goals
    intro H
    simp only [map_add,map_sub,leibniz,smul_eq_mul,vanish_ofNat H 6,vanish_ofNat H 3,ha H,ha' H,ha'' H,
      ha''' H,hb H,hb' H,hb'' H,hc H,hc' H,hd H,ed,ec,eb,ea,map_zero]
    ring

end
end OrchardRoots.Web

-- Abel
/-
# The inverse Abel calculation for a triple of points

Two separated tangent velocities give the first two vanishing
moments. The next two moments determine the scale of the cubic.
-/

namespace OrchardRoots.Web
open Derivation
noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

variable {E : Derivation K L L} {u v p q r s t w : L}

def Along (u v : L) (E : Derivation K L L) (p : L) :=
  ∀ H : Derivation K L L, H p = (p * H u + H v) * E p

lemma Link.plus (a : Link u v E p s) (b : Link u v E q t) :
    Link u v E (p+q) (s+t) := by
  intro H
  rw [map_add,a H,b H,map_add,map_add]
  ring

lemma Link.moment (a : Along u v E p) (b : Link u v E (p*s) s) :
    Link u v E (p*(p*s)) (p*s) := by
  intro H
  simp only [leibniz,smul_eq_mul,a H,b H]
  ring

lemma Link.vert_zero (du : ∃ H : Derivation K L L, H u = 1)
    (h : Link u v E p 0) : E p = 0 := by
  obtain ⟨H,hu⟩ := du
  have e := h H
  rw [map_zero,map_zero,hu,one_mul,mul_zero,add_zero] at e
  exact e.symm

lemma Link.reciprocal (a : Link u v E (p*w) w) (ew : E w = 0) (nw : w ≠ 0) :
    ∀ H : Derivation K L L, H w⁻¹ = -H u * w⁻¹ * E p := by
  intro H
  rw [leibniz_inv,a H,leibniz,ew]
  simp only [smul_eq_mul]
  field_simp
  ring

set_option maxHeartbeats 720000 in
theorem scale_exists (du : ∃ H : Derivation K L L, H u = 1)
    (l : Along u v E p) (m : Along u v E q) (n : Along u v E r)
    (pq : p ≠ q) (pr : p ≠ r) (nz : s ≠ 0)
    (a : Link u v E (p*s) s) (b : Link u v E (q*t) t)
    (c : Link u v E (r*w) w)
    (zero : s+t+w=0) (one : p*s+q*t+r*w=0) :
    ∃ d : L, d ≠ 0 ∧ E d = 0 ∧ ∀ H : Derivation K L L, H d = -H u * d * E (p+q+r) := by
  have a' := a.moment l
  have b' := b.moment m
  have c' := c.moment n
  have first := (a'.plus b').plus c'
  have second := ((a'.moment l).plus (b'.moment m)).plus (c'.moment n)
  let W := p*(p*s)+q*(q*t)+r*(r*w)
  rw [one] at first
  have ew : E W = 0 := first.vert_zero du
  have nw : W ≠ 0 := by
    intro z
    apply mul_ne_zero (mul_ne_zero nz (sub_ne_zero.mpr pq)) (sub_ne_zero.mpr pr)
    unfold W at z
    linear_combination z - (q+r)*one + q*r*zero
  have triple : p*(p*(p*s))+q*(q*(q*t))+r*(r*(r*w)) = (p+q+r)*W := by
    unfold W
    linear_combination -(p*q+p*r+q*r)*one + p*q*r*zero
  rw [triple] at second
  exact ⟨W⁻¹,inv_ne_zero nw,by rw [leibniz_inv,ew,smul_zero], second.reciprocal ew nw⟩

lemma last_weight (a : Link u v E (p*s) s) (b : Link u v E (r*w) w)
    (zero : s+t+w=0) (one : p*s+q*t+r*w=0) : Link u v E (q*t) t := by
  intro H
  have e := congrArg H zero
  have e' := congrArg E zero
  have g := congrArg E one
  simp only [map_add,map_zero] at e e' g
  linear_combination e - H u * g - H v * e' - a H - b H

set_option maxHeartbeats 1250000 in
theorem inverse_abel [CharZero L] (ev : Vertical u v E)
    (du : ∃ H : Derivation K L L, H u = 1)
    (l : Along u v E p) (m : Along u v E q) (n : Along u v E r)
    (pq : p ≠ q) (pr : p ≠ r) (nz : s ≠ 0)
    (a : Link u v E (p*s) s) (c : Link u v E (r*w) w)
    (balance : (p-q)*s + (r-q)*w = 0) : CubicAt K p (u*p+v) := by
  let t := -s-w
  have zero : s+t+w=0 := by unfold t; ring
  have one : p*s+q*t+r*w=0 := by unfold t; linear_combination balance
  obtain ⟨d,nd,ed,hd⟩ := scale_exists du l m n pq pr nz a
    (last_weight a c zero one) c zero one
  refine descend (a := -(d*p*q*r)) (b := d*(p*q+p*r+q*r)) (c := -(d*(p+q+r)))
    ev du ?_ ?_ ?_ ?_ ed nd (by ring)
  all_goals
    intro H
    simp only [map_add,map_neg,map_zero,leibniz,smul_eq_mul,l H,m H,n H,hd H,ed]
    ring

end
end OrchardRoots.Web

-- JoinSpeed
/-
# Differentials of three collinear points with chosen normals
-/

namespace OrchardRoots.Web
open Derivation
noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- A point and the two components of its normal. -/
abbrev Mark (F : Type*) := (F × F) × (F × F)

def area (p q r : Mark L) :=
  (p.1.1-q.1.1)*(r.1.2-q.1.2) - (p.1.2-q.1.2)*(r.1.1-q.1.1)

def pitch (p q r : Mark L) :=
  p.2.1*(r.1.1-q.1.1) + p.2.2*(r.1.2-q.1.2)

structure Join (p q r : Mark L) : Prop where
  inc : area p q r = 0
  pq : p.1.1 ≠ q.1.1
  pr : p.1.1 ≠ r.1.1
  qr : q.1.1 ≠ r.1.1
  left : pitch p q r ≠ 0
  center : pitch q p r ≠ 0
  right : pitch r q p ≠ 0

def Rest (H : Derivation K L L) (p : Mark L) :=
  H p.1.1 = 0 ∧ H p.1.2 = 0

def Quiet (H : Derivation K L L) (p : Mark L) :=
  Rest H p ∧ H p.2.1 = 0 ∧ H p.2.2 = 0

structure Guided (K : Type*) [Field K] [Algebra K L] (p : Mark L) : Prop where
  normal : ∀ H : Derivation K L L, p.2.1 * H p.1.1 + p.2.2 * H p.1.2 = 0
  still : ∀ H : Derivation K L L, Rest H p → Quiet H p

structure Speed (H : Derivation K L L) (p : Mark L) (s : L) : Prop where
  fst : H p.1.1 = -p.2.2 * s
  snd : H p.1.2 = p.2.1 * s

variable {p q r : Mark L} {H : Derivation K L L} {s t : L}

lemma Join.flip (j : Join p q r) : Join r q p := by
  refine ⟨?_,Ne.symm j.qr,Ne.symm j.pr,Ne.symm j.pq,j.right,?_,j.left⟩
  · have := j.inc
    unfold area at *
    linear_combination -this
  intro e
  apply j.center
  unfold pitch at *
  linear_combination -e

lemma Guided.speed (g : Guided K p) (j : Join p q r) (H : Derivation K L L) :
    ∃ s, Speed H p s := by
  have e := g.normal H
  by_cases h : p.2.1 = 0
  · have z : p.2.2 ≠ 0 := by
      intro b
      apply j.left
      simp [pitch,h,b]
    rw [h,zero_mul,zero_add] at e
    refine ⟨-H p.1.1/p.2.2,?_,?_⟩
    · field_simp
    · rw [h,zero_mul]
      exact (mul_eq_zero.mp e).resolve_left z
  refine ⟨H p.1.2/p.2.1,?_,?_⟩
  · field_simp
    linear_combination e
  field_simp

def Match (p q r : Mark L) (s t : L) :=
  pitch p q r * s = pitch r q p * t

lemma Join.speeds (j : Join p q r) (l : Speed H p s) (m : Rest H q)
    (n : Speed H r t) : Match p q r s t := by
  have e := congrArg H j.inc
  simp only [area,map_sub,leibniz,smul_eq_mul,l.fst,l.snd,m.1,m.2,n.fst,n.snd,map_zero] at e
  unfold Match pitch
  linear_combination -e

lemma Join.pivot_rest (j : Join p q r) (g : Guided K q)
    (hp : Rest H p) (hr : Rest H r) : Rest H q := by
  have e := congrArg H j.inc
  simp only [area,map_sub,leibniz,smul_eq_mul,hp.1,hp.2,hr.1,hr.2,map_zero] at e
  have a := g.normal H
  constructor
  · refine (mul_eq_zero.mp ?_).resolve_left j.center
    unfold pitch
    linear_combination (r.1.1-p.1.1)*a - q.2.2*e
  refine (mul_eq_zero.mp ?_).resolve_left j.center
  unfold pitch
  linear_combination (r.1.2-p.1.2)*a + q.2.1*e

lemma Match.rest (e : Match p q r s t) (j : Join p q r)
    (a : Quiet H p) (b : Rest H q) (c : Quiet H r) (h : H t = 0) : H s = 0 := by
  refine (mul_eq_zero.mp ?_).resolve_left j.left
  have w := congrArg H e
  simp only [pitch,leibniz,map_add,map_sub,smul_eq_mul,a.1.1,a.1.2,a.2.1,a.2.2,
    b.1,b.2,c.1.1,c.1.2,c.2.1,c.2.2,h] at w
  unfold pitch
  linear_combination w

end
end OrchardRoots.Web

-- LineChart
/-
# Using the two parameters of the line as independent coordinates
-/

namespace OrchardRoots.Web
open Derivation
noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

def cut (u v : L) (p : Mark L) := p.1.2 = u*p.1.1+v

def normAt (u : L) (p : Mark L) := p.2.1+u*p.2.2

variable {p q r : Mark L} {u v : L} {H E : Derivation K L L}

lemma Join.chart (j : Join p q r) :
    ∃ u v, cut u v p ∧ cut u v q ∧ cut u v r := by
  let u := (p.1.2-q.1.2)/(p.1.1-q.1.1)
  refine ⟨u,q.1.2-u*q.1.1,?_,?_,?_⟩
  · unfold cut u
    have := sub_ne_zero.mpr j.pq
    field_simp
    ring
  · unfold cut
    ring
  unfold cut u
  have := sub_ne_zero.mpr j.pq
  have e := j.inc
  unfold area at e
  field_simp
  linear_combination e

lemma pitch_eq (p : Mark L) (cq : cut u v q) (cr : cut u v r) :
    pitch p q r = normAt u p * (r.1.1-q.1.1) := by
  unfold cut at cq cr
  unfold pitch normAt
  rw [cr,cq]
  ring

lemma normal_ne (e : pitch p q r ≠ 0) (cq : cut u v q) (cr : cut u v r) :
    normAt u p ≠ 0 := by
  rw [pitch_eq p cq cr] at e
  exact left_ne_zero_of_mul e

lemma cut.rule (cp : cut u v p) (g : Guided K p) (H : Derivation K L L) :
    normAt u p * H p.1.1 = -p.2.2 * (p.1.1 * H u + H v) := by
  have e := congrArg H cp
  rw [map_add,leibniz,smul_eq_mul,smul_eq_mul] at e
  unfold normAt
  linear_combination g.normal H - p.2.2*e

def AssignPair (K : Type*) [Field K] [Algebra K L] (x y : L) :=
  ∀ a b : L, ∃ H : Derivation K L L, H x = a ∧ H y = b

lemma assign_line (f : AssignPair K p.1.1 r.1.1) (j : Join p q r)
    (g : Guided K p) (l : Guided K r)
    (cp : cut u v p) (cq : cut u v q) (cr : cut u v r) : AssignPair K u v := by
  have np := normal_ne j.left cq cr
  have nr := normal_ne j.right cq cp
  obtain ⟨F,f1,f2⟩ := f 1 1
  have np' : p.2.2 ≠ 0 := by
    intro e
    apply np
    have h := cp.rule g F
    rwa [f1,mul_one,e,neg_zero,zero_mul] at h
  have nr' : r.2.2 ≠ 0 := by
    intro e
    apply nr
    have h := cr.rule l F
    rwa [f2,mul_one,e,neg_zero,zero_mul] at h
  intro a b
  obtain ⟨H,hp,hr⟩ := f ((-p.2.2*(p.1.1*a+b))/normAt u p) ((-r.2.2*(r.1.1*a+b))/normAt u r)
  have e := cp.rule g H
  have t := cr.rule l H
  rw [hp,mul_div_cancel₀ _ np] at e
  rw [hr,mul_div_cancel₀ _ nr] at t
  have e1 := mul_left_cancel₀ (neg_ne_zero.mpr np') e
  have e2 := mul_left_cancel₀ (neg_ne_zero.mpr nr') t
  have a' : H u = a := by
    apply (mul_left_cancel₀ (sub_ne_zero.mpr j.pr))
    linear_combination e2 - e1
  exact ⟨H,a',by rw [a'] at e1; exact (add_left_cancel e1).symm⟩

lemma along_cut (ev : Vertical u v E) (cp : cut u v p) (g : Guided K p)
    (ne : normAt u p ≠ 0) : Along u v E p.1.1 := by
  intro H
  apply mul_left_cancel₀ ne
  have e := cp.rule g E
  rw [ev.eu,ev.ev,mul_zero,zero_add,mul_one] at e
  linear_combination cp.rule g H - (p.1.1 * H u + H v)*e

def attached (K : Type*) [Field K] [Algebra K L] (p : Mark L) (s : L) :=
  ∀ H : Derivation K L L, Rest H p → H s = 0

lemma link_cut {s : L} (ev : Vertical u v E) (cp : cut u v p) (g : Guided K p)
    (ne : normAt u p ≠ 0) (hs : attached K p s) (ns : s ≠ 0) :
    Link u v E (p.1.1 * (normAt u p * s)⁻¹) ((normAt u p * s)⁻¹) := by
  intro H
  let k := p.1.1*H u + H v
  let M := H - k • E
  have a : M p.1.1 = 0 := by
    change H p.1.1 - k * E p.1.1 = 0
    exact sub_eq_zero.mpr (along_cut ev cp g ne H)
  have b : M p.1.2 = 0 := by
    have e := congrArg M cp
    rw [map_add,leibniz,smul_eq_mul,smul_eq_mul,a] at e
    change M p.1.2 = u*0 + p.1.1*(H u-k*E u) + (H v-k*E v) at e
    rw [e,ev.eu,ev.ev]
    unfold k
    ring
  have e := g.still M ⟨a,b⟩
  have eq : M ((normAt u p * s)⁻¹) = H u * (normAt u p * s)⁻¹ * E p.1.1 := by
    have eu : M u = H u := by
      change H u-k*E u = H u
      rw [ev.eu,mul_zero,sub_zero]
    have r := cp.rule g E
    rw [ev.eu,ev.ev,mul_zero,zero_add,mul_one] at r
    have eq : M (normAt u p) = -normAt u p * E p.1.1 * H u := by
      unfold normAt
      rw [map_add,leibniz,e.2.1,e.2.2,eu,smul_eq_mul,smul_eq_mul]
      unfold normAt at r
      linear_combination H u*r
    rw [leibniz_inv,leibniz,eq,hs M ⟨a,b⟩,smul_eq_mul,smul_eq_mul,smul_eq_mul]
    field_simp
    ring
  change H _ - k * E _ = _ at eq
  rw [leibniz,smul_eq_mul,smul_eq_mul]
  unfold k at eq
  linear_combination eq

end
end OrchardRoots.Web

-- TangentWeb
/-
# A tangent match with a separate reference on either side forces a cubic
-/

namespace OrchardRoots.Web
open Derivation
noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

variable {p q r w : Mark L} {s t : L} {u v : L} {E : Derivation K L L}

lemma Link.neg (a : Link u v E s t) : Link u v E (-s) (-t) := by
  intro H
  rw [map_neg,map_neg,map_neg,a H]
  ring

lemma Match.flip (a : Match p q r s t) : Match r q p t s := Eq.symm a

lemma Match.attach (f : Match p q r s t) (j : Join p q r)
    (a : Guided K p) (b : Guided K q)
    (c : ∀ H : Derivation K L L, Quiet H r) (h : Fixed K t) : attached K p s := by
  intro H hp
  exact f.rest j (a.still H hp) (j.pivot_rest b hp (c H).1) (c H) (h H)

lemma Match.balance (a : Match p q r s t)
    (j : Join p q r) (cp : cut u v p) (cq : cut u v q) (cr : cut u v r)
    (ns : s ≠ 0) (nt : t ≠ 0) :
    (p.1.1-q.1.1)*(normAt u p*s)⁻¹ + (r.1.1-q.1.1)*(-(normAt u r*t)⁻¹) = 0 := by
  have np := normal_ne j.left cq cr
  have nr := normal_ne j.right cq cp
  unfold Match at a
  rw [pitch_eq _ cq cr,pitch_eq _ cq cp] at a
  field_simp
  linear_combination -a

theorem cubic_of_match [CharZero L] (j : Join p q r)
    (x : AssignPair K p.1.1 r.1.1) (g : Guided K p) (l : Guided K q) (m : Guided K r)
    (ns : s ≠ 0) (nt : t ≠ 0) (a : attached K p s) (b : attached K r t)
    (e : Match p q r s t) : CubicAt K p.1.1 p.1.2 := by
  obtain ⟨u,v,cp,cq,cr⟩ := j.chart
  have pair := assign_line x j g m cp cq cr
  obtain ⟨E,eu,ev⟩ := pair 0 1
  obtain ⟨D,du,_⟩ := pair 1 0
  have vert : Vertical u v E := ⟨eu,ev⟩
  have np := normal_ne j.left cq cr
  have nq := normal_ne j.center cp cr
  have nr := normal_ne j.right cq cp
  have bc := e.balance j cp cq cr ns nt
  have d := (link_cut vert cr m nr b nt).neg
  rw [← mul_neg] at d
  rw [show p.1.2 = u*p.1.1+v from cp]
  exact inverse_abel vert ⟨D,du⟩ (along_cut vert cp g np)
    (along_cut vert cq l nq) (along_cut vert cr m nr) j.pq j.pr
    (inv_ne_zero (mul_ne_zero np ns)) (link_cut vert cp g np a ns) d bc

/-- The three joins that remain after fixing the far corner of a square.
Here w and z are fixed reference points, and i and j are the associated
reference speeds. -/
structure Corner (p q r d b w z : Mark L) (s t i j : L) : Prop where
  base : Join p q r
  west : Join p d w
  east : Join r b z
  ns : s ≠ 0
  nt : t ≠ 0
  agree : Match p q r s t
  left : Match p d w s i
  right : Match r b z t j

theorem Corner.cubic [CharZero L] {d b z : Mark L} {i j : L}
    (o : Corner p q r d b w z s t i j)
    (x : AssignPair K p.1.1 r.1.1) (g : Guided K p) (l : Guided K q) (m : Guided K r)
    (gd : Guided K d) (gb : Guided K b)
    (cw : ∀ H : Derivation K L L, Quiet H w)
    (cz : ∀ H : Derivation K L L, Quiet H z)
    (ci : Fixed K i) (cj : Fixed K j) : CubicAt K p.1.1 p.1.2 :=
  cubic_of_match o.base x g l m o.ns o.nt (o.left.attach o.west g gd cw ci)
    (o.right.attach o.east m gb cz cj) o.agree

end
end OrchardRoots.Web

-- Constants
/-
# Constant coefficients in fields of samples

A polynomial over the coefficient field with a root in the larger
field of samples has a root in the coefficient field. Choose one real
root per index wherever possible and apply this to a minimal polynomial.
-/

namespace OrchardRoots.Web
open Filter Polynomial Motion
open scoped Classical
noncomputable section

abbrev Base := ↥coeffField

def specialize (p : Polynomial (ℕ → ℝ)) (n : ℕ) :=
  Polynomial.map (Pi.evalRingHom (fun _ : ℕ => ℝ) n) p

lemma past_eval (x : Tests → ℝ) (p : Polynomial (ℕ → ℝ)) :
    aeval (sample x) (Polynomial.map param p) =
      sample fun s => (specialize p (cost s)).eval (x s) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [specialize,Polynomial.map_add,map_add,hp,hq,eval_add]
    rfl
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial,specialize,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_pow,map_mul,map_pow,Polynomial.map_X,aeval_C,aeval_X,eval_mul,eval_C,
      eval_pow,eval_X]
    rfl

lemma root_down (p : Polynomial Base) (x : Limit) (hit : aeval x p = 0) :
    ∃ y : Base, aeval (algebraMap Base Limit y) p = 0 := by
  obtain ⟨p,rfl⟩ := Polynomial.map_surjective param onto p
  induction x using Germ.inductionOn with
  | _ x =>
    change aeval (sample x) (Polynomial.map param p) = 0 at hit
    rw [past_eval] at hit
    let R (n : ℕ) (r : ℝ) := (specialize p n).eval r = 0
    have hh (n : ℕ) : ∃ y : ℝ, ∀ r, R n r → R n y := by
      by_cases e : ∃ r, R n r
      · exact ⟨e.choose,fun _ _ => e.choose_spec⟩
      exact ⟨0,fun r h => False.elim (e ⟨r,h⟩)⟩
    choose y hy using hh
    refine ⟨param y,?_⟩
    change aeval (sample (y ∘ cost)) (Polynomial.map param p) = 0
    rw [past_eval]
    have e : ∀ᶠ s in along, R (cost s) (x s) := (Germ.coe_eq (g := fun _ => 0)).mp hit
    exact (Germ.coe_eq (g := fun _ => 0)).mpr (e.mono fun s hs => hy _ (x s) hs)

theorem fixed_down {x : Limit} (h : Fixed Base x) :
    ∃ y : ℕ → ℝ, sample (y ∘ cost) = x := by
  have hi : IsIntegral Base x := (algebraic_of_fixed h).isIntegral
  obtain ⟨y,hy⟩ := root_down _ x (minpoly.aeval Base x)
  have e := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hi) hy (minpoly.monic hi)
  have hx := minpoly.aeval Base x
  rw [e,minpoly.eq_X_sub_C,map_sub,aeval_X,aeval_C,sub_eq_zero] at hx
  obtain ⟨f,rfl⟩ := onto y
  exact ⟨f,hx.symm⟩

lemma fixed_sample (x : ℕ → ℝ) : Fixed Base (sample (x ∘ cost)) :=
  fun H => H.map_algebraMap (param x)

end
end OrchardRoots.Web

-- CubicWitness
/-
# Passing a cubic certificate back to a finite sample
-/

namespace OrchardRoots.Web
open Motion Filter MvPolynomial
open scoped Classical
noncomputable section

def cubic {R : Type*} [CommRing R] (a b c d e f g h i j : R) : MvPolynomial (Fin 2) R :=
  C a + C b * X 0 + C c * X 1 + C d * X 0^2 + C e * (X 0*X 1) + C f * X 1^2 +
    C g * X 0^3 + C h * (X 0^2*X 1) + C i * (X 0*X 1^2) + C j * X 1^3

lemma deg3 {R : Type*} [CommRing R] (a b c d e f g h i j : R) :
    (cubic a b c d e f g h i j).totalDegree ≤ 3 := by
  have add {p q : MvPolynomial (Fin 2) R} (g : p.totalDegree ≤ 3) (h : q.totalDegree ≤ 3) :
      (p + q).totalDegree ≤ 3 := (totalDegree_add ..).trans (max_le g h)
  have mul (c : R) {p : MvPolynomial (Fin 2) R} (h : p.totalDegree ≤ 3) :
      (C c * p).totalDegree ≤ 3 := (totalDegree_mul ..).trans (by simpa using h)
  have x (i : Fin 2) (a : ℕ) : (X i ^ a : MvPolynomial (Fin 2) R).totalDegree ≤ a := by
    cases subsingleton_or_nontrivial R with
    | inl h => rw [Subsingleton.elim ((X i)^a : MvPolynomial (Fin 2) R) 0]; simp
    | inr h => simp
  have y (a b : ℕ) (hab : a+b ≤ 3) :
      ((X 0)^a*(X 1)^b : MvPolynomial (Fin 2) R).totalDegree ≤ 3 :=
    (totalDegree_mul ..).trans ((Nat.add_le_add (x _ _) (x _ _)).trans hab)
  exact add (add (add (add (add (add (add (add (add (by simp) (mul b (by
    simpa only [pow_one] using (x 0 1).trans (show 1 ≤ 3 by decide)))) (mul c (by
    simpa only [pow_one] using (x 1 1).trans (show 1 ≤ 3 by decide))))
    (mul d ((x 0 2).trans (by decide)))) (mul e (by simpa only [pow_one] using y 1 1 (by decide))))
    (mul f ((x 1 2).trans (by decide)))) (mul g (x 0 3)))
    (mul h (by simpa only [pow_one] using y 2 1 (by decide))))
    (mul i (by simpa only [pow_one] using y 1 2 (by decide)))) (mul j (x 1 3))

lemma val_cubic (a b c d e f g h i j x y : ℝ) :
    value (cubic a b c d e f g h i j) (x,y) =
      a + b*x + c*y + d*x^2 + e*x*y + f*y^2 + g*x^3 + h*x^2*y + i*x*y^2 + j*y^3 := by
  simp [value,cubic,atPt,mul_assoc]

lemma cubic_ne {a b c d e f g h i j : ℝ} (n : g ≠ 0 ∨ h ≠ 0 ∨ i ≠ 0 ∨ j ≠ 0) :
    cubic a b c d e f g h i j ≠ 0 := by
  intro z
  have ev (x y : ℝ) := (val_cubic a b c d e f g h i j x y).symm
  simp only [z,value,map_zero] at ev
  have v (t : ℝ) : g + h*t + i*t^2 + j*t^3 = 0 := by
    linear_combination (ev 3 (3*t) - 3 * ev 2 (2*t) + 3 * ev 1 t - ev 0 0)/6
  have e := v 0
  have o := v 1
  have u := v (-1)
  have w := v 2
  rcases n with n|n|n|n <;> apply n <;> linarith

lemma pass_cubic {x y : Tests → ℝ} (h : CubicAt Base (sample x) (sample y)) :
    ∃ F : Family, F.totalDegree ≤ 3 ∧
      ∀ᶠ s in along, spec F (cost s) ≠ 0 ∧ value (spec F (cost s)) (x s,y s) = 0 := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,fa,fb,fc,fd,fe,ff,fg,fh,fi,fj,nz,eq⟩ := h
  obtain ⟨a,rfl⟩ := fixed_down fa
  obtain ⟨b,rfl⟩ := fixed_down fb
  obtain ⟨c,rfl⟩ := fixed_down fc
  obtain ⟨d,rfl⟩ := fixed_down fd
  obtain ⟨e,rfl⟩ := fixed_down fe
  obtain ⟨f,rfl⟩ := fixed_down ff
  obtain ⟨g,rfl⟩ := fixed_down fg
  obtain ⟨h,rfl⟩ := fixed_down fh
  obtain ⟨i,rfl⟩ := fixed_down fi
  obtain ⟨j,rfl⟩ := fixed_down fj
  refine ⟨cubic a b c d e f g h i j,deg3 ..,?_⟩
  have ev : ∀ᶠ s in along,
      a (cost s) + b (cost s)*x s + c (cost s)*y s + d (cost s)*x s^2 +
      e (cost s)*x s*y s + f (cost s)*y s^2 + g (cost s)*x s^3 +
      h (cost s)*x s^2*y s + i (cost s)*x s*y s^2 + j (cost s)*y s^3 = 0 :=
    (Germ.coe_eq (g := fun _ => 0)).mp eq
  have nt (f : ℕ → ℝ) (h : sample (f ∘ cost) ≠ 0) :
      ∀ᶠ s in along, f (cost s) ≠ 0 := by
    apply (Ultrafilter.eventually_not (f := observer)).mpr
    intro e
    apply h
    exact (Germ.coe_eq (g := fun _ => 0)).mpr e
  have n : ∀ᶠ s in along, g (cost s) ≠ 0 ∨ h (cost s) ≠ 0 ∨ i (cost s) ≠ 0 ∨ j (cost s) ≠ 0 := by
    rcases nz with n|n|n|n
    · exact (nt _ n).mono fun _ hs => .inl hs
    · exact (nt _ n).mono fun _ hs => .inr (.inl hs)
    · exact (nt _ n).mono fun _ hs => .inr (.inr (.inl hs))
    exact (nt _ n).mono fun _ hs => .inr (.inr (.inr hs))
  filter_upwards [n,ev] with s ns es
  have hs : spec (cubic a b c d e f g h i j) (cost s) =
      cubic (a (cost s)) (b (cost s)) (c (cost s)) (d (cost s)) (e (cost s))
        (f (cost s)) (g (cost s)) (h (cost s)) (i (cost s)) (j (cost s)) := by
    simp [spec,cubic]
  rw [hs,val_cubic]
  exact ⟨cubic_ne ns, es⟩

end
end OrchardRoots.Web

-- Guide
/-
# Normals of sample points on a bounded-degree family of curves
-/

namespace OrchardRoots.Web
open Motion Filter MvPolynomial
open scoped Classical
noncomputable section

lemma fixed_support (d : ℕ) : ∃ S : Finset (Fin 2 →₀ ℕ), ∀ f : Curve,
    f.totalDegree ≤ d → f.support ⊆ S := by
  let A := Finset.range (d+1)
  refine ⟨(A ×ˢ A).image fun w => Finsupp.single 0 w.1 + Finsupp.single 1 w.2,?_⟩
  intro f small m hm
  have h := (le_totalDegree hm).trans small
  rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at h
  refine Finset.mem_image.mpr ⟨(m 0,m 1),?_,?_⟩
  · simp only [Finset.mem_product,A,Finset.mem_range]
    omega
  ext i
  fin_cases i <;> simp

theorem lift_curves {d : ℕ} (f : ℕ → Curve) (e : ∀ n, (f n).totalDegree ≤ d) :
    ∃ F : Family, ∀ n, spec F n = f n := by
  obtain ⟨S,hS⟩ := fixed_support d
  refine ⟨∑ m ∈ S, monomial m (fun n => coeff m (f n)),?_⟩
  intro n
  ext m
  simp only [spec,coeff_map,coeff_sum,coeff_monomial,Finset.sum_ite_eq']
  by_cases h : m ∈ S
  · simp [h]
  have g := notMem_support_iff.mp (mt (@hS (f n) (e n) m) h)
  simp [h,g]

def mark (F : Curve) (p : P) : Mark ℝ :=
  (p,(value (pderiv 0 F) p,value (pderiv 1 F) p))

def meets (F : Curve) (p : Mark ℝ) := value F p.1 = 0 ∧ p = mark F p.1

def takeMark (p : Tests → Mark ℝ) : Mark Limit :=
  ((sample fun s => (p s).1.1,sample fun s => (p s).1.2),
    (sample fun s => (p s).2.1,sample fun s => (p s).2.2))

lemma quiet_const (p : ℕ → Mark ℝ) (H : Derivation Base Limit Limit) :
    Quiet H (takeMark (p ∘ cost)) :=
  ⟨⟨fixed_sample (fun n => (p n).1.1) H,fixed_sample (fun n => (p n).1.2) H⟩,
    fixed_sample (fun n => (p n).2.1) H,fixed_sample (fun n => (p n).2.2) H⟩

def observe (p : Tests → Mark ℝ) (f : Family) :=
  sample fun s => value (spec f (cost s)) (p s).1

lemma chain (p : Tests → Mark ℝ) (f : Family) (H : Derivation Base Limit Limit) :
    H (observe p f) =
      observe p (pderiv 0 f) * H (takeMark p).1.1 +
      observe p (pderiv 1 f) * H (takeMark p).1.2 := by
  have zero : observe p 0 = 0 := by simp [observe,spec,value]; rfl
  have add (a b : Family) : observe p (a+b) = observe p a + observe p b := by
    simp only [observe,spec,value,map_add]
    rfl
  have mul (a b : Family) : observe p (a*b) = observe p a * observe p b := by
    simp only [observe,spec,value,map_mul]
    rfl
  have one : observe p 1 = 1 := by simp only [observe,spec,value,map_one]; rfl
  have x0 : observe p (X 0) = (takeMark p).1.1 := by
    simp [observe,spec,value,atPt,takeMark]
  have x1 : observe p (X 1) = (takeMark p).1.2 := by
    simp [observe,spec,value,atPt,takeMark]
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [pderiv_C,pderiv_C,zero,zero_mul,zero_mul,zero_add]
    have h : observe p (C a) = sample (a ∘ cost) := by
      simp [observe,spec,value,Function.comp_def]
    rw [h]
    exact fixed_sample a H
  | add a b ha hb =>
    simp only [map_add,add,ha,hb]
    ring
  | mul_X a i h =>
    fin_cases i <;>
      simp only [Fin.zero_eta,Fin.mk_one,pderiv_X_self,pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1),
        pderiv_X_of_ne (by decide : (1:Fin 2) ≠ 0),add,mul,x0,x1,one,zero,Derivation.leibniz,
        smul_eq_mul,h] <;> ring

theorem guide {d : ℕ} (f : ℕ → Curve) (small : ∀ n, (f n).totalDegree ≤ d)
    {p : Tests → Mark ℝ} (on : ∀ s, meets (f (cost s)) (p s)) :
    Guided Base (takeMark p) := by
  obtain ⟨F,h⟩ := lift_curves f small
  have eq : observe p F = 0 := by
    apply (Germ.coe_eq (g := fun _ => 0)).mpr
    exact Eventually.of_forall fun s => by simp only [h]; exact (on s).1
  have fst : (takeMark p).2.1 = observe p (pderiv 0 F) := by
    apply Germ.coe_eq.mpr
    refine Eventually.of_forall fun s => ?_
    have e := congrArg (fun v : Mark ℝ => v.2.1) (on s).2
    simp only [← h,mark,spec,pderiv_map] at e
    exact e
  have snd : (takeMark p).2.2 = observe p (pderiv 1 F) := by
    apply Germ.coe_eq.mpr
    refine Eventually.of_forall fun s => ?_
    have e := congrArg (fun v : Mark ℝ => v.2.2) (on s).2
    simp only [← h,mark,spec,pderiv_map] at e
    exact e
  constructor
  · intro H
    rw [fst,snd,← chain,eq,map_zero]
  intro H hp
  refine ⟨hp,?_,?_⟩
  · rw [fst,chain,hp.1,hp.2,mul_zero,mul_zero,zero_add]
  rw [snd,chain,hp.1,hp.2,mul_zero,mul_zero,zero_add]

end
end OrchardRoots.Web

-- EscapePair
/-
# A finite cover detected by a generic pair

The exceptional records can use a bounded list of cubics in the first
point, or one bounded-degree equation in the first coordinates of the
two endpoints. The latter will cost only linearly many records.
-/

namespace OrchardRoots.Web
open Motion Filter MvPolynomial
open scoped Classical
noncomputable section

variable {I : Type} {X : Set I} {m : ℕ}

def Cover (m : ℕ) (S : Set I) (p r : I → P) :=
  ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ m ∧
    ∃ B : Finset Curve, B.card ≤ m ∧ (∀ G ∈ B, G ≠ 0 ∧ G.totalDegree ≤ 3) ∧
      ∀ a ∈ S, value F ((p a).1,(r a).1) = 0 ∨ ∃ G ∈ B, value G (p a) = 0

def smallList (s : Tests) : Tests :=
  s.filter fun F => 0 < F.totalDegree ∧ F.totalDegree ≤ 3 ∧ spec F (cost s) ≠ 0

lemma small_bound (s : Tests) : (smallList s).card ≤ cost s := by
  have h (F) (hf : F ∈ smallList s) : 1 ≤ F.totalDegree := (Finset.mem_filter.mp hf).2.1
  calc
    _ = ∑ _ ∈ smallList s, 1 := by simp
    _ ≤ ∑ F ∈ smallList s, F.totalDegree := Finset.sum_le_sum h
    _ ≤ cost s := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)

lemma select_pair (p r : I → P) (s : Tests) (h : ¬ Cover (cost s) X p r) :
    ∃ a ∈ X, ∀ F ∈ s, spec F (cost s) ≠ 0 →
      value (spec F (cost s)) ((p a).1,(r a).1) ≠ 0 ∧
      (F.totalDegree ≤ 3 → value (spec F (cost s)) (p a) ≠ 0) := by
  let T := s.filter fun F => spec F (cost s) ≠ 0
  let A := ∏ F ∈ T, spec F (cost s)
  let B := (smallList s).image fun F => spec F (cost s)
  have deg (F : Family) : (spec F (cost s)).totalDegree ≤ F.totalDegree :=
    Finset.sup_mono (support_map_subset (Pi.evalRingHom (fun _ : ℕ => ℝ) (cost s)) F)
  have nz : A ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ h => (Finset.mem_filter.mp h).2
  have small : A.totalDegree ≤ cost s := by
    refine (totalDegree_finsetProd T _).trans ?_
    exact (Finset.sum_le_sum (fun i _ => deg i)).trans
      (Finset.sum_le_sum_of_subset (Finset.filter_subset ..))
  by_contra! bad
  refine h ⟨A,nz,small,B,Finset.card_image_le.trans (small_bound s),?_,?_⟩
  · intro G hG
    obtain ⟨F,hF,rfl⟩ := Finset.mem_image.mp hG
    obtain ⟨_,_,sf,ng⟩ := Finset.mem_filter.mp hF
    exact ⟨ng,(deg F).trans sf⟩
  intro a ha
  obtain ⟨F,hF,nF,e⟩ := bad a ha
  by_cases v : value (spec F (cost s)) ((p a).1,(r a).1) = 0
  · left
    unfold value A
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨hF,nF⟩) v
  obtain ⟨sd,hit⟩ := e v
  have pos : 0 < F.totalDegree := by
    by_contra! t
    have hz := totalDegree_eq_zero_iff_eq_C.mp ((deg F).trans t |>.antisymm (Nat.zero_le _))
    rw [hz] at hit nF
    simp only [value,eval_C] at hit
    exact nF (by rw [hit,map_zero])
  exact .inr ⟨_,Finset.mem_image.mpr ⟨F,Finset.mem_filter.mpr ⟨hF,pos,sd,nF⟩,rfl⟩,hit⟩

theorem escape_pair (p r : I → P) (S : ℕ → Set I)
    (h : ∀ m, ¬ Cover m (S m) p r) :
    ∃ a : Tests → I, (∀ s, a s ∈ S (cost s)) ∧
      AssignPair Base (sample fun s => (p (a s)).1) (sample fun s => (r (a s)).1) ∧
      ¬ CubicAt Base (sample fun s => (p (a s)).1) (sample fun s => (p (a s)).2) := by
  choose a ha good using fun s => select_pair p r s (h (cost s))
  refine ⟨a,ha,?_,?_⟩
  · let x (s : Tests) := atPt ((p (a s)).1,(r (a s)).1)
    have ind : AlgebraicIndependent Base (fun i => sample fun s => x s i) := by
      refine algebraicIndependent_iff.mpr ?_
      intro F zero
      obtain ⟨F,rfl⟩ := map_surjective param onto F
      rw [pass x] at zero
      have he : ∀ᶠ s in along, eval (x s) (spec F (cost s)) = 0 :=
        (Germ.coe_eq (g := fun _ => 0)).mp zero
      ext m
      rw [coeff_map,coeff_zero]
      change sample (coeff m F ∘ cost) = sample (fun _ => 0)
      apply Germ.coe_eq.mpr
      filter_upwards [he,test F] with s hs hf
      have e : spec F (cost s) = 0 := by
        by_contra ns
        exact (good s F hf ns).1 hs
      have h' := congrArg (coeff m) e
      rw [spec,coeff_map,coeff_zero] at h'
      exact h'
    intro v w
    obtain ⟨H,hH⟩ := assign ind ![v,w]
    exact ⟨H,hH 0,hH 1⟩
  intro ca
  obtain ⟨F,sm,hf⟩ := pass_cubic ca
  obtain ⟨s,⟨ng,eg⟩,mem⟩ := (hf.and (test F)).exists
  exact (good s F mem ng).2 sm eg

end
end OrchardRoots.Web

-- CornerCover
/-
# A uniform finite exceptional set for balanced corners
-/

namespace OrchardRoots.Web
open Motion Filter
open scoped Classical
noncomputable section

variable {p q r : Tests → Mark ℝ} {s t : Tests → ℝ}

lemma across_eq {x y : Tests → ℝ} (e : ∀ i, x i = y i) : sample x = sample y :=
  Germ.coe_eq.mpr (Eventually.of_forall e)

lemma across_ne {x y : Tests → ℝ} (e : ∀ i, x i ≠ y i) : sample x ≠ sample y := by
  intro g
  obtain ⟨i,h⟩ := (Germ.coe_eq.mp g).exists
  exact e i h

lemma across_nz {x : Tests → ℝ} (e : ∀ i, x i ≠ 0) : sample x ≠ 0 :=
  across_ne (y := fun _ => 0) e

lemma across_join (a : ∀ i, Join (p i) (q i) (r i)) :
    Join (takeMark p) (takeMark q) (takeMark r) :=
  ⟨across_eq (x := fun i => area (p i) (q i) (r i)) (y := fun _ => 0) (fun i => (a i).inc),
    across_ne (x := fun i => (p i).1.1) (y := fun i => (q i).1.1) (fun i => (a i).pq),
    across_ne (x := fun i => (p i).1.1) (y := fun i => (r i).1.1) (fun i => (a i).pr),
    across_ne (x := fun i => (q i).1.1) (y := fun i => (r i).1.1) (fun i => (a i).qr),
    across_nz (x := fun i => pitch (p i) (q i) (r i)) (fun i => (a i).left),
    across_nz (x := fun i => pitch (q i) (p i) (r i)) (fun i => (a i).center),
    across_nz (x := fun i => pitch (r i) (q i) (p i)) (fun i => (a i).right)⟩

lemma across_match (a : ∀ i, Match (p i) (q i) (r i) (s i) (t i)) :
    Match (takeMark p) (takeMark q) (takeMark r) (sample s) (sample t) :=
  across_eq (x := fun i => pitch (p i) (q i) (r i) * s i)
    (y := fun i => pitch (r i) (q i) (p i) * t i) a

lemma across_corner {d b w z : Tests → Mark ℝ} {x y : Tests → ℝ}
    (a : ∀ i, Corner (p i) (q i) (r i) (d i) (b i) (w i) (z i) (s i) (t i) (x i) (y i)) :
    Corner (takeMark p) (takeMark q) (takeMark r) (takeMark d) (takeMark b)
      (takeMark w) (takeMark z) (sample s) (sample t) (sample x) (sample y) :=
  ⟨across_join (fun i => (a i).base),across_join (fun i => (a i).west),
    across_join (fun i => (a i).east),across_nz (fun i => (a i).ns),
    across_nz (fun i => (a i).nt),across_match (fun i => (a i).agree),
    across_match (fun i => (a i).left),across_match (fun i => (a i).right)⟩

structure Tip where
  p : Mark ℝ
  q : Mark ℝ
  r : Mark ℝ
  d : Mark ℝ
  b : Mark ℝ
  s : ℝ
  t : ℝ

def tips (P Q R D B : Curve) (w z : Mark ℝ) (i j : ℝ) : Set Tip :=
  {a | Corner a.p a.q a.r a.d a.b w z a.s a.t i j ∧
    meets P a.p ∧ meets Q a.q ∧ meets R a.r ∧ meets D a.d ∧ meets B a.b}

theorem cover_corners (k : ℕ) : ∃ m : ℕ, ∀ P Q R D B : Curve,
    P.totalDegree ≤ k → Q.totalDegree ≤ k → R.totalDegree ≤ k →
    D.totalDegree ≤ k → B.totalDegree ≤ k →
    ∀ (w z : Mark ℝ) (i j : ℝ),
      Cover m (tips P Q R D B w z i j) (fun a => a.p.1) (fun a => a.r.1) := by
  by_contra! h
  choose P Q R D B hp hq hr hd hb w z i j H using h
  obtain ⟨a,ha,x,nc⟩ :=
    escape_pair _ _ (fun m => tips (P m) (Q m) (R m) (D m) (B m) (w m) (z m) (i m) (j m)) H
  have c : Corner (takeMark fun s => (a s).p) (takeMark fun s => (a s).q)
      (takeMark fun s => (a s).r) (takeMark fun s => (a s).d) (takeMark fun s => (a s).b)
      (takeMark (w ∘ cost)) (takeMark (z ∘ cost)) (sample fun s => (a s).s)
      (sample fun s => (a s).t) (sample (i ∘ cost)) (sample (j ∘ cost)) :=
    across_corner fun s => (ha s).1
  exact nc (c.cubic x (guide P hp fun s => (ha s).2.1) (guide Q hq fun s => (ha s).2.2.1)
    (guide R hr fun s => (ha s).2.2.2.1) (guide D hd fun s => (ha s).2.2.2.2.1)
    (guide B hb fun s => (ha s).2.2.2.2.2) (quiet_const w) (quiet_const z)
    (fixed_sample i) (fixed_sample j))

end
end OrchardRoots.Web

-- ScalarEscape
/-
# Independent motion from unboundedly many scalar values

This is a one-coordinate version of the sample argument. We can
avoid an arbitrary bounded list of specified real numbers.
-/

namespace OrchardRoots.Web
open Motion Filter MvPolynomial
open scoped Classical
noncomputable section

lemma scalar_escape {I : Type} (x : I → ℝ) (S : ℕ → Set I)
    (h : ∀ m, ∀ B : Finset ℝ, B.card ≤ m → ∃ i ∈ S m, x i ∉ B) :
    ∃ a : Tests → I, (∀ s, a s ∈ S (cost s)) ∧
      ∃ H : Derivation Base Limit Limit, H (sample fun s => x (a s)) ≠ 0 := by
  let T (s : Tests) := s.filter fun F => 0 < F.totalDegree
  let B (s : Tests) := (T s).image fun F : Family => (coeff 0 F : ℕ → ℝ) (cost s)
  have b (s : Tests) : (B s).card ≤ cost s := by
    refine Finset.card_image_le.trans ?_
    calc
      _ = ∑ _ ∈ T s, 1 := by simp
      _ ≤ ∑ F ∈ T s, F.totalDegree := Finset.sum_le_sum fun _ e => (Finset.mem_filter.mp e).2
      _ ≤ cost s := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
  choose a ha no using fun s => h (cost s) (B s) (b s)
  refine ⟨a,ha,?_⟩
  by_contra! stuck
  obtain ⟨f,hf⟩ := fixed_down stuck
  let p : Family := C f + X 0
  have pos : 0 < p.totalDegree := by
    have hit : Finsupp.single (0 : Fin 2) 1 ∈ p.support := by
      have e : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := Ne.symm (by simp)
      simp [mem_support_iff,p,coeff_X,coeff_C,e]
    have d := le_totalDegree hit
    change 1 ≤ p.totalDegree
    simpa using d
  obtain ⟨s,e,hp⟩ := ((Germ.coe_eq.mp hf).and (test p)).exists
  apply no s
  refine Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,pos⟩,?_⟩
  have v : coeff 0 p = f := by simp [p,coeff_X,coeff_C]
  rw [v]
  exact e

end
end OrchardRoots.Web

-- FaceMotion
/-
# Tangent transport around one four-sided face
-/

namespace OrchardRoots.Web
open Derivation
noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

structure Face (p q r d b h w z : Mark L) : Prop where
  base : Join p q r
  west : Join p d w
  east : Join r b z
  far : Join w h z

def balanced (p q r d b h w z : Mark L) :=
  pitch p q r * pitch w d p * pitch z h w * pitch r b z =
  pitch r q p * pitch z b r * pitch p d w * pitch w h z

variable {p q r d b h w z : Mark L}

lemma cycle_rule {A B C D E F G H s t i j : L}
    (ns : s ≠ 0) (a : A*s=B*t) (c : C*s=D*i) (e : E*t=F*j) (g : G*i=H*j) :
    A*D*H*E = B*F*C*G := by
  apply mul_left_cancel₀ ns
  linear_combination D*H*E*a - B*F*G*c + B*D*H*e - B*D*F*g

lemma Face.motion (o : Face p q r d b h w z) (gp : Guided K p) (gr : Guided K r)
    (gw : Guided K w) (gz : Guided K z) (H : Derivation K L L) (n : H p.1.1 ≠ 0)
    (hq : Rest H q) (hd : Rest H d) (hb : Rest H b) (hh : Rest H h) :
    balanced p q r d b h w z := by
  obtain ⟨s,hs⟩ := gp.speed o.base H
  obtain ⟨t,ht⟩ := gr.speed o.east H
  obtain ⟨i,hi⟩ := gw.speed o.far H
  obtain ⟨j,hj⟩ := gz.speed o.far.flip H
  have ns : s ≠ 0 := fun e => n (by rw [hs.fst,e,mul_zero])
  exact cycle_rule ns (o.base.speeds hs hq ht) (o.west.speeds hs hd hi)
    (o.east.speeds ht hb hj) (o.far.speeds hi hh hj)

def step (p q r : Mark L) := pitch r q p / pitch p q r

lemma Face.tip (o : Face p q r d b h w z) (e : balanced p q r d b h w z) :
    Corner p q r d b w z (step p d w * step w h z) (step r b z) (step w h z) 1 := by
  have c := o.west.left
  have a := o.west.right
  have g := o.east.left
  have f := o.east.right
  have i := o.far.left
  have j := o.far.right
  refine ⟨o.base,o.west,o.east,mul_ne_zero (div_ne_zero a c) (div_ne_zero j i),
    div_ne_zero f g,?_,?_,?_⟩
  · unfold Match step
    unfold balanced at e
    field_simp
    linear_combination e
  · unfold Match step
    rw [← mul_assoc,mul_div_cancel₀ _ c]
  unfold Match step
  rw [mul_div_cancel₀ _ g,mul_one]

end
end OrchardRoots.Web

-- SquareCover
/-
# Only boundedly many exceptions for four fixed pivots

Keep the curves fixed on the four other labels. The uniform bound
depends only on their degrees. It counts distinct first coordinates.
-/

namespace OrchardRoots.Web
open Filter Motion
open scoped Classical
noncomputable section

variable {p q r d b h w z : Tests → Mark ℝ}

lemma across_face (o : ∀ i, Face (p i) (q i) (r i) (d i) (b i) (h i) (w i) (z i)) :
    Face (takeMark p) (takeMark q) (takeMark r) (takeMark d) (takeMark b) (takeMark h)
      (takeMark w) (takeMark z) :=
  ⟨across_join fun i => (o i).base,across_join fun i => (o i).west,
    across_join fun i => (o i).east,across_join fun i => (o i).far⟩

lemma across_bad (bad : ∀ i, ¬ balanced (p i) (q i) (r i) (d i) (b i) (h i) (w i) (z i)) :
    ¬ balanced (takeMark p) (takeMark q) (takeMark r) (takeMark d) (takeMark b) (takeMark h)
      (takeMark w) (takeMark z) :=
  across_ne (x := fun i => pitch (p i) (q i) (r i) * pitch (w i) (d i) (p i) *
      pitch (z i) (h i) (w i) * pitch (r i) (b i) (z i))
    (y := fun i => pitch (r i) (q i) (p i) * pitch (z i) (b i) (r i) *
      pitch (p i) (d i) (w i) * pitch (w i) (h i) (z i)) bad

structure Rim where
  p : Mark ℝ
  r : Mark ℝ
  w : Mark ℝ
  z : Mark ℝ

def failures (P R W Z : Curve) (q d b h : Mark ℝ) : Set Rim :=
  {a | Face a.p q a.r d b h a.w a.z ∧
    meets P a.p ∧ meets R a.r ∧ meets W a.w ∧ meets Z a.z ∧ ¬ balanced a.p q a.r d b h a.w a.z}

theorem few_failures (k : ℕ) : ∃ m : ℕ, ∀ P R W Z : Curve,
    P.totalDegree ≤ k → R.totalDegree ≤ k → W.totalDegree ≤ k → Z.totalDegree ≤ k →
    ∀ q d b h : Mark ℝ, ∃ S : Finset ℝ, S.card ≤ m ∧
      ∀ a ∈ failures P R W Z q d b h, a.p.1.1 ∈ S := by
  by_contra! e
  choose P R W Z hp hr hw hz q d b h hit using e
  let T (m) := failures (P m) (R m) (W m) (Z m) (q m) (d m) (b m) (h m)
  obtain ⟨a,ha,H,n⟩ := scalar_escape (fun a : Rim => a.p.1.1) T hit
  let p (s) := (a s).p
  let r (s) := (a s).r
  let w (s) := (a s).w
  let z (s) := (a s).z
  have o := across_face (p := p) (r := r) (w := w) (z := z)
    (q := q ∘ cost) (d := d ∘ cost) (b := b ∘ cost) (h := h ∘ cost) (fun s => (ha s).1)
  have bad := across_bad (p := p) (r := r) (w := w) (z := z)
    (q := q ∘ cost) (d := d ∘ cost) (b := b ∘ cost) (h := h ∘ cost)
    (fun s => (ha s).2.2.2.2.2)
  exact bad (o.motion (guide P hp fun s => (ha s).2.1)
    (guide R hr fun s => (ha s).2.2.1) (guide W hw fun s => (ha s).2.2.2.1)
    (guide Z hz fun s => (ha s).2.2.2.2.1) H n (quiet_const q H).1
    (quiet_const d H).1 (quiet_const b H).1 (quiet_const h H).1)

end
end OrchardRoots.Web

-- CoverCount
/-
# The cost of the exceptional records

Each possible abscissa accounts for at most k sample points.
Schwartz-Zippel bounds the exceptional pairs of abscissae.
-/

namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section

variable {I X : Type} {S : Finset I} {A : Finset P} {n k m K : ℕ}

lemma group_bound (f : I → X) (T : Finset X) {c : ℕ}
    (h : ∀ a ∈ S, f a ∈ T)
    (one : ∀ b ∈ T, ∀ U ⊆ S, (∀ a ∈ U, f a = b) → U.card ≤ c) : S.card ≤ T.card*c := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := T) (show Set.MapsTo f (↑S) (↑T) from fun _ => h _)]
  refine (sum_le_sum (s := T) (g := fun _ => c) fun b hb =>
    one b hb _ (filter_subset ..) fun _ ha => (mem_filter.mp ha).2).trans_eq ?_
  rw [sum_const,smul_eq_mul]

lemma count_groups [DecidableEq X] (f : I → X) (a c : ℕ) (h : (S.image f).card ≤ a)
    (one : ∀ b ∈ S, ∀ U ⊆ S, (∀ i ∈ U, f i = f b) → U.card ≤ c) : S.card ≤ a*c := by
  refine (group_bound f (S.image f) (c := c) (fun _ hi => mem_image_of_mem _ hi) ?_).trans
    (Nat.mul_le_mul_right c h)
  intro y hy
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact one b hb

lemma two_cases (f : I → Prop) (a b : ℕ)
    (pos : ∀ T ⊆ S, (∀ i ∈ T, f i) → T.card ≤ a)
    (neg : ∀ T ⊆ S, (∀ i ∈ T, ¬ f i) → T.card ≤ b) : S.card ≤ a+b := by
  rw [← card_filter_add_card_filter_not (s := S) f]
  exact Nat.add_le_add (pos _ (filter_subset ..) fun _ h => (mem_filter.mp h).2)
    (neg _ (filter_subset ..) fun _ h => (mem_filter.mp h).2)

def scalarGrid (S : Finset ℝ) (F : Curve) :=
  (Fintype.piFinset fun _ : Fin 2 => S).filter fun p => MvPolynomial.eval p F = 0

lemma grid_bound (S : Finset ℝ) {F : Curve} (nf : F ≠ 0) :
    (scalarGrid S F).card ≤ F.totalDegree*S.card := by
  rcases S.eq_empty_or_nonempty with h|h
  · subst S
    apply le_trans (card_filter_le ..)
    simp
  have hn := card_pos.mpr h
  have g := MvPolynomial.schwartz_zippel_totalDegree nf S
  have x := (div_le_div_iff₀ (by positivity) (by positivity)).mp g
  have y : (scalarGrid S F).card * S.card ≤ F.totalDegree * S.card^2 := by
    unfold scalarGrid
    exact_mod_cast x
  apply le_of_mul_le_mul_right _ hn
  exact y.trans_eq (by ring)

def gridPairs (A : Finset P) (F : Curve) :=
  (A ×ˢ A).filter fun e => value F (e.1.1,e.2.1) = 0

lemma grid_count (cap : Capped A k) (an : A.card ≤ n) {F : Curve}
    (nf : F ≠ 0) (df : F.totalDegree ≤ m) :
    (gridPairs A F).card ≤ m*n*k^2 := by
  let D := A.image Prod.fst
  let f := fun t : P × P => atPt (t.1.1,t.2.1)
  have len : (scalarGrid D F).card ≤ m*n :=
    (grid_bound D nf).trans (Nat.mul_le_mul df (card_image_le.trans an))
  refine (group_bound f (scalarGrid D F) (c := k^2) ?_ ?_).trans (Nat.mul_le_mul_right _ len)
  · intro t ht
    obtain ⟨g,h⟩ := mem_filter.mp ht
    obtain ⟨a,b⟩ := mem_product.mp g
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,h⟩
    intro i
    fin_cases i
    · exact mem_image.mpr ⟨t.1,a,rfl⟩
    exact mem_image.mpr ⟨t.2,b,rfl⟩
  intro u _ T sub same
  let V (x : ℝ) := A.filter fun p => p.1 = x
  have incl : T ⊆ V (u 0) ×ˢ V (u 1) := by
    intro t ht
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp (sub ht)).1
    rw [← same t ht]
    exact mem_product.mpr ⟨mem_filter.mpr ⟨a,rfl⟩,mem_filter.mpr ⟨b,rfl⟩⟩
  apply (card_le_card incl).trans
  rw [card_product,sq]
  exact Nat.mul_le_mul (Spatial.vertical_bound cap _) (Spatial.vertical_bound cap _)

lemma cubic_cost (A : Finset P) (an : A.card ≤ n) (av : avoids A n K 3)
    (B : Finset Curve) (bl : B.card ≤ m) (good : ∀ G ∈ B, G ≠ 0 ∧ G.totalDegree ≤ 3) :
    K * ((B.biUnion fun G => A.filter fun p => value G p = 0) ×ˢ A).card ≤ m*n^2 := by
  rw [card_product,← mul_assoc,sq,← mul_assoc]
  apply Nat.mul_le_mul _ an
  refine (Nat.mul_le_mul_left K card_biUnion_le).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (g := fun _ => n)
    (fun i hi => av i (good i hi).1 (good i hi).2)).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ bl

theorem Cover.count {J : Type} {S : Finset J} {T : Set I}
    {p r : I → P} (h : Cover m T p r)
    (cap : Capped A k) (an : A.card ≤ n) (av : avoids A n K 3)
    (f : J → I) (sub : ∀ a ∈ S, f a ∈ T)
    (mem : ∀ a ∈ S, p (f a) ∈ A ∧ r (f a) ∈ A)
    (inj : Set.InjOn (fun a => (p (f a),r (f a))) (↑S)) :
    K*S.card ≤ K*(m*n*k^2)+m*n^2 := by
  obtain ⟨F,nf,df,B,bl,good,cover⟩ := h
  let U := (B.biUnion fun G => A.filter fun p => value G p = 0) ×ˢ A
  have maps : Set.MapsTo (fun a => (p (f a),r (f a))) (↑S) (↑(gridPairs A F ∪ U)) := by
    intro a ha
    obtain ⟨x,y⟩ := mem a ha
    apply mem_union.mpr
    rcases cover _ (sub a ha) with e|⟨G,hg,e⟩
    · exact .inl (mem_filter.mpr ⟨mem_product.mpr ⟨x,y⟩,e⟩)
    exact .inr (mem_product.mpr ⟨mem_biUnion.mpr ⟨G,hg,mem_filter.mpr ⟨x,e⟩⟩,y⟩)
  have b := (card_le_card_of_injOn _ maps inj).trans (card_union_le ..)
  refine (Nat.mul_le_mul_left _ b).trans ?_
  rw [mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (grid_count cap an nf df))
    (cubic_cost A an av B bl good)
end
end OrchardRoots.Web

-- Diagrams
/-
# The twelve edge labels of a cube

Two faces have four pivots in common. The near face uses the four
triples (p,q,r), (p,d,w), (z,b,r), (z,h,w). The far face uses the
same q,d,b,h and replaces (p,r,w,z) by (x,u,v,t).
-/

namespace OrchardRoots.Web
open Motion Finset LatinTable
open scoped Classical
noncomputable section

abbrev Latin := LatinTable P P P
abbrev Triple := P × P × P

structure Diagram where
  p : P
  q : P
  r : P
  d : P
  b : P
  h : P
  w : P
  z : P
  x : P
  u : P
  v : P
  t : P

structure Fits (L : Latin) (a : Diagram) : Prop where
  near₀ : (a.p,a.q,a.r) ∈ L.T
  near₁ : (a.p,a.d,a.w) ∈ L.T
  near₂ : (a.z,a.b,a.r) ∈ L.T
  near₃ : (a.z,a.h,a.w) ∈ L.T
  far₀ : (a.x,a.q,a.u) ∈ L.T
  far₁ : (a.x,a.d,a.v) ∈ L.T
  far₂ : (a.t,a.b,a.u) ∈ L.T
  far₃ : (a.t,a.h,a.v) ∈ L.T

def Diagram.raw (a : Diagram) : Rows P × Cols P :=
  (((a.p,a.z),(a.x,a.t)),((a.q,a.b),(a.d,a.h)))

def Diagram.outer (a : Diagram) := (a.x,a.u,a.v,a.t)
def Diagram.key (a : Diagram) := (a.w,a.z,a.x)
def Diagram.base (a : Diagram) : Triple := (a.p,a.q,a.r)
def Diagram.anchor (a : Diagram) : Triple := (a.z,a.t,a.h)
def Diagram.hit (a : Diagram) : Triple := (a.x,a.q,a.u)
def Diagram.point (a : Diagram) : Fin 8 → P := ![a.p,a.q,a.r,a.d,a.b,a.h,a.w,a.z]

variable {L : Latin} {a c : Diagram}

lemma Fits.raw (g : Fits L a) : a.raw ∈ L.cubes := by
  have m {x y z : P} (h : (x,y,z) ∈ L.T) : x ∈ L.A ∧ y ∈ L.B ∧ z ∈ L.C := by
    simpa only [mem_product] using L.sub h
  refine mem_filter.mpr ⟨?_,?_,?_⟩
  · simp only [Diagram.raw,rows,mem_product]
    exact ⟨⟨⟨(m g.near₀).1,(m g.near₂).1⟩,(m g.far₀).1,(m g.far₂).1⟩,
      ⟨(m g.near₀).2.1,(m g.near₂).2.1⟩,(m g.near₁).2.1,(m g.near₃).2.1⟩
  · exact ⟨⟨_,(m g.near₀).2.2,g.near₀,g.near₂⟩,_,(m g.far₀).2.2,g.far₀,g.far₂⟩
  exact ⟨⟨_,(m g.near₁).2.2,g.near₁,g.near₃⟩,_,(m g.far₁).2.2,g.far₁,g.far₃⟩

lemma Diagram.ext (g : a.raw = c.raw) (r : a.r = c.r) (w : a.w = c.w)
    (u : a.u = c.u) (v : a.v = c.v) : a = c := by
  cases a
  cases c
  simp only [Diagram.raw,Prod.mk.injEq] at g
  simp only at r w u v
  rcases g with ⟨⟨⟨rfl,rfl⟩,rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩
  subst_vars
  rfl

lemma Fits.unique (g : Fits L a) (j : Fits L c) (e : a.raw = c.raw) : a = c := by
  have m := e
  simp only [Diagram.raw,Prod.mk.injEq] at m
  rcases m with ⟨⟨⟨p,z⟩,x,t⟩,⟨q,b⟩,d,h⟩
  apply Diagram.ext e
  · exact L.xy _ _ _ _ (p ▸ q ▸ g.near₀) j.near₀
  · exact L.xy _ _ _ _ (p ▸ d ▸ g.near₁) j.near₁
  · exact L.xy _ _ _ _ (x ▸ q ▸ g.far₀) j.far₀
  exact L.xy _ _ _ _ (x ▸ d ▸ g.far₁) j.far₁

lemma Fits.recover (g : Fits L a) (j : Fits L c)
    (p : a.p = c.p) (q : a.q = c.q) (z : a.z = c.z)
    (t : a.t = c.t) (h : a.h = c.h) : a = c := by
  apply g.unique j
  apply L.footprint_injective g.raw j.raw
  simp only [footprint,Diagram.raw,p,q,z,t,h]

lemma Fits.by_outer (g : Fits L a) (j : Fits L c)
    (e : a.outer = c.outer) (p : a.p = c.p) : a = c := by
  simp only [Diagram.outer,Prod.mk.injEq] at e
  obtain ⟨x,u,v,t⟩ := e
  have q : a.q = c.q := L.xz _ _ _ _ (x ▸ u ▸ g.far₀) j.far₀
  have h : a.h = c.h := L.xz _ _ _ _ (t ▸ v ▸ g.far₃) j.far₃
  have b : a.b = c.b := L.xz _ _ _ _ (t ▸ u ▸ g.far₂) j.far₂
  have r : a.r = c.r := L.xy _ _ _ _ (p ▸ q ▸ g.near₀) j.near₀
  exact g.recover j p q (L.yz _ _ _ _ (b ▸ r ▸ g.near₂) j.near₂) t h

lemma Fits.by_key (g : Fits L a) (j : Fits L c)
    (e : a.key = c.key) (p : a.p = c.p) (r : a.r = c.r) : a = c := by
  simp only [Diagram.key,Prod.mk.injEq] at e
  obtain ⟨w,z,x⟩ := e
  have q : a.q = c.q := L.xz _ _ _ _ (p ▸ r ▸ g.near₀) j.near₀
  have b : a.b = c.b := L.xz _ _ _ _ (z ▸ r ▸ g.near₂) j.near₂
  have h : a.h = c.h := L.xz _ _ _ _ (z ▸ w ▸ g.near₃) j.near₃
  have u : a.u = c.u := L.xy _ _ _ _ (x ▸ q ▸ g.far₀) j.far₀
  exact g.recover j p q z (L.yz _ _ _ _ (b ▸ u ▸ g.far₂) j.far₂) h

lemma Fits.move (g : Fits L a) : L.move a.anchor a.base a.hit := by
  have m {x y z : P} (h : (x,y,z) ∈ L.T) : x ∈ L.A ∧ y ∈ L.B ∧ z ∈ L.C := by
    simpa only [mem_product] using L.sub h
  exact ⟨g.near₀,g.far₀,rfl,⟨_,(m g.near₁).2.1,⟨_,(m g.near₁).2.2,g.near₁,g.near₃⟩,
    _,(m g.far₁).2.2,g.far₁,g.far₃⟩,_,(m g.near₂).2.1,g.near₂,g.far₂⟩

lemma diagrams_of_cubes (L : Latin) :
    ∃ S : Finset Diagram, L.cubes.card ≤ S.card ∧ ∀ a ∈ S, Fits L a := by
  have get : ∀ t ∈ L.cubes, ∃ a : Diagram, a.raw = t ∧ Fits L a := by
    rintro ⟨⟨⟨p,z⟩,x,t⟩,⟨q,b⟩,d,h⟩ e
    obtain ⟨_,f,g⟩ := mem_filter.mp e
    obtain ⟨⟨r,_,a0,a2⟩,u,_,b0,b2⟩ :=
      (show L.link p z q b ∧ L.link x t q b from f)
    obtain ⟨⟨w,_,a1,a3⟩,v,_,b1,b3⟩ :=
      (show L.link p z d h ∧ L.link x t d h from g)
    exact ⟨⟨p,q,r,d,b,h,w,z,x,u,v,t⟩,rfl,⟨a0,a1,a2,a3,b0,b1,b2,b3⟩⟩
  let : Nonempty Diagram := ⟨⟨0,0,0,0,0,0,0,0,0,0,0,0⟩⟩
  choose! f h u using get
  refine ⟨L.cubes.image f,?_,?_⟩
  · exact card_le_card_of_injOn f (fun _ g => mem_image_of_mem _ g)
      (fun _ hx _ hy e => (h _ hx).symm.trans ((congrArg Diagram.raw e).trans (h _ hy)))
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  exact u b hb

end
end OrchardRoots.Web

-- CubicFaces
/-
# Counting unbalanced faces and the exceptions to the cubic
-/

namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section

def Belongs (A : Finset P) (L : Latin) :=
  ∀ ⦃p q r : P⦄, (p,q,r) ∈ L.T → p ∈ A ∧ q ∈ A ∧ r ∈ A

abbrev Curves := Fin 8 → Curve

def sign (F : Curves) (a : Diagram) (i : Fin 8) : Mark ℝ :=
  mark (F i) (a.point i)

def Drawn (F : Curves) (a : Diagram) :=
  Face (sign F a 0) (sign F a 1) (sign F a 2) (sign F a 3)
    (sign F a 4) (sign F a 5) (sign F a 6) (sign F a 7)

def Sound (F : Curves) (a : Diagram) :=
  balanced (sign F a 0) (sign F a 1) (sign F a 2) (sign F a 3)
    (sign F a 4) (sign F a 5) (sign F a 6) (sign F a 7)

def Signed (F : Curves) (a : Diagram) := ∀ i, meets (F i) (sign F a i)

def reading (F : Curves) (a : Diagram) : Rim :=
  ⟨sign F a 0,sign F a 2,sign F a 6,sign F a 7⟩

def tipOf (F : Curves) (a : Diagram) : Tip :=
  let s := sign F a
  ⟨s 0,s 1,s 2,s 3,s 4,step (s 0) (s 3) (s 6) * step (s 6) (s 5) (s 7),step (s 2) (s 4) (s 7)⟩

variable {A : Finset P} {n k K : ℕ} {L : Latin} {a c : Diagram} {S : Finset Diagram}

lemma Fits.common (u : Fits L a) (v : Fits L c) (e : a.outer = c.outer) :
    a.q = c.q ∧ a.d = c.d ∧ a.b = c.b ∧ a.h = c.h := by
  simp only [Diagram.outer,Prod.mk.injEq] at e
  obtain ⟨x,i,j,t⟩ := e
  exact ⟨L.xz _ _ _ _ (x ▸ i ▸ u.far₀) v.far₀, L.xz _ _ _ _ (x ▸ j ▸ u.far₁) v.far₁,
    L.xz _ _ _ _ (t ▸ i ▸ u.far₂) v.far₂, L.xz _ _ _ _ (t ▸ j ▸ u.far₃) v.far₃⟩

lemma Fits.same_far (u : Fits L a) (v : Fits L c) (e : a.key = c.key) :
    a.w = c.w ∧ a.z = c.z ∧ a.h = c.h := by
  simp only [Diagram.key,Prod.mk.injEq] at e
  obtain ⟨w,z,x⟩ := e
  exact ⟨w,z,L.xz _ _ _ _ (z ▸ w ▸ u.near₃) v.near₃⟩

lemma bad_rim {F : Curves} (u : Fits L a) (v : Fits L c) (e : a.outer = c.outer)
    (o : Signed F a) (f : Drawn F a) (bad : ¬Sound F a) :
    reading F a ∈ failures (F 0) (F 2) (F 6) (F 7)
      (sign F c 1) (sign F c 3) (sign F c 4) (sign F c 5) := by
  obtain ⟨q,d,b,h⟩ := u.common v e
  have q' : sign F c 1 = sign F a 1 := congrArg (mark (F 1)) q.symm
  have d' : sign F c 3 = sign F a 3 := congrArg (mark (F 3)) d.symm
  have b' : sign F c 4 = sign F a 4 := congrArg (mark (F 4)) b.symm
  have h' : sign F c 5 = sign F a 5 := congrArg (mark (F 5)) h.symm
  rw [q',d',b',h']
  exact ⟨f,o 0,o 2,o 6,o 7,bad⟩

lemma good_tip {F : Curves} (u : Fits L a) (v : Fits L c) (e : a.key = c.key)
    (o : Signed F a) (f : Drawn F a) (t : Sound F a) :
    tipOf F a ∈ tips (F 0) (F 1) (F 2) (F 3) (F 4) (sign F c 6) (sign F c 7)
      (step (sign F c 6) (sign F c 5) (sign F c 7)) 1 := by
  obtain ⟨w,z,h⟩ := u.same_far v e
  have w' : sign F c 6 = sign F a 6 := congrArg (mark (F 6)) w.symm
  have z' : sign F c 7 = sign F a 7 := congrArg (mark (F 7)) z.symm
  have h' : sign F c 5 = sign F a 5 := congrArg (mark (F 5)) h.symm
  rw [w',z',h']
  exact ⟨Face.tip f t,o 0,o 1,o 2,o 3,o 4⟩

lemma key_size (inA : Belongs A L) (le : A.card ≤ n) (g : ∀ a ∈ S, Fits L a) :
    (S.image Diagram.key).card ≤ n^3 := by
  have sub : S.image Diagram.key ⊆ A ×ˢ (A ×ˢ A) := by
    intro _ h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    have u := g a ha
    exact mem_product.mpr ⟨(inA u.near₁).2.2,mem_product.mpr ⟨(inA u.near₂).1,(inA u.far₀).1⟩⟩
  refine (card_le_card sub).trans ?_
  rw [card_product,card_product,show n^3 = n*(n*n) by ring]
  exact Nat.mul_le_mul le (Nat.mul_le_mul le le)

lemma outer_size (inA : Belongs A L) (le : A.card ≤ n) (g : ∀ a ∈ S, Fits L a) :
    (S.image Diagram.outer).card ≤ n^4 := by
  have sub : S.image Diagram.outer ⊆ A ×ˢ (A ×ˢ (A ×ˢ A)) := by
    intro _ h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    have u := g a ha
    exact mem_product.mpr ⟨(inA u.far₀).1,mem_product.mpr ⟨(inA u.far₀).2.2,
      mem_product.mpr ⟨(inA u.far₁).2.2,(inA u.far₂).1⟩⟩⟩
  refine (card_le_card sub).trans ?_
  rw [card_product,card_product,card_product,show n^4 = n*(n*(n*n)) by ring]
  exact Nat.mul_le_mul le (Nat.mul_le_mul le (Nat.mul_le_mul le le))

theorem count_bad (D : ℕ) : ∃ m : ℕ, ∀ {L : Latin} {A : Finset P} {n k : ℕ} {F : Curves}
    {S : Finset Diagram}, Belongs A L → A.card ≤ n → Capped A k →
    (∀ i, (F i).totalDegree ≤ D) → (∀ a ∈ S, Fits L a) →
    (∀ a ∈ S, Signed F a) → (∀ a ∈ S, Drawn F a) →
    (∀ a ∈ S, ¬Sound F a) → S.card ≤ n^4 * (m*k) := by
  obtain ⟨m,lim⟩ := few_failures D
  refine ⟨m,?_⟩
  intro L A n k F S inA le cap size g ok f bad
  apply count_groups Diagram.outer _ _ (outer_size inA le g)
  intro c hc T ts same
  obtain ⟨B,bl,h⟩ := lim (F 0) (F 2) (F 6) (F 7) (size 0) (size 2) (size 6) (size 7)
    (sign F c 1) (sign F c 3) (sign F c 4) (sign F c 5)
  have e (a) (ha : a ∈ T) : a.p.1 ∈ B :=
    h _ (bad_rim (g _ (ts ha)) (g _ hc) (same _ ha)
      (ok _ (ts ha)) (f _ (ts ha)) (bad _ (ts ha)))
  refine (group_bound (fun a => a.p.1) B (c := k) e ?_).trans (Nat.mul_le_mul_right _ bl)
  intro x _ U ut fixed
  refine (card_le_card_of_injOn Diagram.p (t := A.filter fun p => p.1 = x) ?_ ?_).trans
    (Spatial.vertical_bound cap _)
  · exact fun _ ha => mem_filter.mpr ⟨(inA (g _ (ts (ut ha))).near₀).1,fixed _ ha⟩
  intro a ha b hb eq
  exact (g _ (ts (ut ha))).by_outer (g _ (ts (ut hb)))
    ((same _ (ut ha)).trans (same _ (ut hb)).symm) eq

end
end OrchardRoots.Web

-- SparseDrawn
/-
# Cubic capture when one face has eight regular marked points
-/

namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section

lemma count_scaled {I X : Type} [DecidableEq X] {S : Finset I} (f : I → X) (k a c : ℕ)
    (h : (S.image f).card ≤ a)
    (one : ∀ b ∈ S, ∀ U ⊆ S, (∀ i ∈ U, f i = f b) → k*U.card ≤ c) :
    k*S.card ≤ a*c := by
  have m : Set.MapsTo f (↑S) (↑(S.image f)) := fun _ b => mem_image_of_mem f b
  rw [card_eq_sum_card_fiberwise m,mul_sum]
  refine (sum_le_sum (g := fun _ => c) ?_).trans ?_
  · intro y hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact one b hb _ (filter_subset ..) fun _ ha => (mem_filter.mp ha).2
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ h

theorem count_good (D : ℕ) : ∃ m : ℕ, ∀ {L : Latin} {A : Finset P} {n k K : ℕ}
    {F : Curves} {S : Finset Diagram}, Belongs A L → A.card ≤ n → Capped A k →
    (∀ i, (F i).totalDegree ≤ D) → (∀ a ∈ S, Fits L a) →
    (∀ a ∈ S, Signed F a) → (∀ a ∈ S, Drawn F a) → avoids A n K 3 →
    (∀ a ∈ S, Sound F a) → K*S.card ≤ n^3 * (K*(m*n*k^2)+m*n^2) := by
  obtain ⟨m,lim⟩ := cover_corners D
  refine ⟨m,?_⟩
  intro L A n k K F S inA le cap size g ok f av good
  apply count_scaled Diagram.key _ _ _ (key_size inA le g)
  intro c hc T ts same
  have h := lim (F 0) (F 1) (F 2) (F 3) (F 4) (size 0) (size 1) (size 2) (size 3) (size 4)
    (sign F c 6) (sign F c 7) (step (sign F c 6) (sign F c 5) (sign F c 7)) 1
  refine h.count cap le av (tipOf F) ?_ ?_ ?_
  · exact fun _ ha => good_tip (g _ (ts ha)) (g _ hc) (same _ ha)
      (ok _ (ts ha)) (f _ (ts ha)) (good _ (ts ha))
  · intro a ha
    have z := inA (g a (ts ha)).near₀
    exact ⟨z.1,z.2.2⟩
  intro a ha b hb e
  exact (g _ (ts ha)).by_key (g _ (ts hb))
    ((same _ ha).trans (same _ hb).symm) (congrArg Prod.fst e) (congrArg Prod.snd e)

theorem sparse_drawn (D k C : ℕ) : ∃ K N : ℕ, 0 < K ∧ ∀ {L : Latin} {A : Finset P} {n : ℕ}
    {F : Curves} {S : Finset Diagram}, N ≤ n → Belongs A L → A.card ≤ n → Capped A k →
    (∀ i, (F i).totalDegree ≤ D) → (∀ a ∈ S, Fits L a) →
    (∀ a ∈ S, Signed F a) → (∀ a ∈ S, Drawn F a) → avoids A n K 3 → C*S.card < n^5 := by
  obtain ⟨m,good⟩ := count_good D
  obtain ⟨b,bad⟩ := count_bad D
  let K := C*m+1
  have kp : 0 < K := by unfold K; omega
  refine ⟨K,C*K*(m*k^2+b*k)+1,kp,?_⟩
  intro L A n F S hn inA le cap size g ok f av
  have n0 : 0 < n := by omega
  have tot : K*S.card ≤ n^3*(K*(m*n*k^2)+m*n^2) + K*(n^4*(b*k)) := by
    let U := S.filter fun a => Sound F a
    let V := S.filter fun a => ¬Sound F a
    have u : U ⊆ S := filter_subset ..
    have v : V ⊆ S := filter_subset ..
    rw [← show U.card + V.card = S.card from card_filter_add_card_filter_not (Sound F),mul_add]
    exact Nat.add_le_add (good inA le cap size (fun _ h => g _ (u h)) (fun _ h => ok _ (u h))
      (fun _ h => f _ (u h)) av (fun _ h => (mem_filter.mp h).2))
      (Nat.mul_le_mul_left _ (bad inA le cap size (fun _ h => g _ (v h))
        (fun _ h => ok _ (v h)) (fun _ h => f _ (v h)) (fun _ h => (mem_filter.mp h).2)))
  apply lt_of_mul_lt_mul_left (a := K) _ (by omega)
  calc
    K*(C*S.card) = C*(K*S.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ tot
    _ = C*m*n^5 + (C*K*(m*k^2+b*k))*n^4 := by ring
    _ < C*m*n^5 + n*n^4 := Nat.add_lt_add_left
      (Nat.mul_lt_mul_of_pos_right (show C*K*(m*k^2+b*k) < n by omega) (by positivity)) _
    _ = K*n^5 := by unfold K;ring

end
end OrchardRoots.Web

-- Oblique
/-
# Getting rid of vertical lines and tangencies
-/

namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section

def Regular (F : Curve) (p : P) := value F p = 0 ∧ (mark F p).2 ≠ 0

def badSlope (p q : Mark ℝ) := p.1.1 = q.1.1 ∨ pitch p p q = 0

lemma oblique {p q r : Mark ℝ} (h : area p q r = 0)
    (a : ¬badSlope p q) (b : ¬badSlope q r) (c : ¬badSlope r p) : Join p q r := by
  obtain ⟨pq,l⟩ := not_or.mp a
  obtain ⟨qr,m⟩ := not_or.mp b
  obtain ⟨rp,n⟩ := not_or.mp c
  let u := (p.1.2-q.1.2)/(p.1.1-q.1.1)
  let v := q.1.2-u*q.1.1
  have cp : cut u v p := by
    unfold cut v u
    have := sub_ne_zero.mpr pq
    field_simp
    ring
  have cq : cut u v q := by unfold cut v; ring
  have cr : cut u v r := by
    unfold cut v u
    have := sub_ne_zero.mpr pq
    unfold area at h
    field_simp
    linear_combination h
  refine ⟨h,pq,Ne.symm rp,qr,?_,?_,?_⟩
  · rw [pitch_eq _ cq cr]
    exact mul_ne_zero (normal_ne l cp cq) (sub_ne_zero.mpr (Ne.symm qr))
  · rw [pitch_eq _ cp cr]
    exact mul_ne_zero (normal_ne m cq cr) (sub_ne_zero.mpr rp)
  rw [pitch_eq _ cq cp]
  exact mul_ne_zero (normal_ne n cr cp) (sub_ne_zero.mpr pq)

variable {A : Finset P} {k : ℕ} {F G : Curve}

lemma tangent_bound (cap : Capped A k) (p : P) (g : Regular F p) :
    (A.filter fun q => pitch (mark F p) (mark F p) (mark G q) = 0).card ≤ k := by
  let n := (mark F p).2
  apply cap _ (filter_subset ..) p (-n.2,n.1)
  intro q h
  have e : n.1*(q.1-p.1)+n.2*(q.2-p.2)=0 := (mem_filter.mp h).2
  by_cases b : n.1 = 0
  · have c : n.2 ≠ 0 := fun z => g.2 (Prod.ext b z)
    rw [b,zero_mul,zero_add] at e
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left c)
    refine ⟨(p.1-q.1)/n.2,Prod.ext ?_ ?_⟩
    · change q.1 = p.1 + (p.1-q.1)/n.2*(-n.2)
      field_simp
      ring
    change q.2 = p.2 + (p.1-q.1)/n.2*n.1
    rw [b,mul_zero,add_zero,eq]
  refine ⟨(q.2-p.2)/n.1,Prod.ext ?_ ?_⟩
  · change q.1 = p.1 + (q.2-p.2)/n.1*(-n.2)
    field_simp
    linear_combination e
  change q.2 = p.2 + (q.2-p.2)/n.1*n.1
  rw [div_mul_cancel₀ _ b]
  ring

lemma slope_bound (cap : Capped A k) (p : P) (g : Regular F p) :
    (A.filter fun q => badSlope (mark F p) (mark G q)).card ≤ 2*k := by
  have sub : (A.filter fun q => badSlope (mark F p) (mark G q)) ⊆
      (A.filter fun q => q.1 = p.1) ∪
      (A.filter fun q => pitch (mark F p) (mark F p) (mark G q) = 0) := by
    intro q h
    obtain ⟨m,e⟩ := mem_filter.mp h
    rcases e with a|b
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨m,a.symm⟩))
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨m,b⟩))
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (Spatial.vertical_bound cap _) (tangent_bound cap p g)))

lemma bad_pairs {I : Type} {S : Finset I} (cap : Capped A k) (p q : I → P)
    (mem : ∀ a ∈ S, p a ∈ A ∧ q a ∈ A) (reg : ∀ a ∈ S, Regular F (p a))
    (bad : ∀ a ∈ S, badSlope (mark F (p a)) (mark G (q a)))
    (unique : ∀ a ∈ S, ∀ c ∈ S, p a = p c → q a = q c → a = c) :
    S.card ≤ A.card*(2*k) := by
  apply count_groups p
  · exact card_le_card (image_subset_iff.mpr fun _ ha => (mem _ ha).1)
  intro b hb T ts e
  apply (card_le_card_of_injOn q ?_ ?_).trans (slope_bound (G := G) cap _ (reg b hb))
  · intro a ha
    apply mem_filter.mpr
    exact ⟨(mem _ (ts ha)).2,by rw [← e _ ha]; exact bad _ (ts ha)⟩
  intro a ha c hc eq
  exact unique a (ts ha) c (ts hc) ((e _ ha).trans (e _ hc).symm) eq

def proper (F G H : Curve) (t : Triple) :=
  Join (mark F t.1) (mark G t.2.1) (mark H t.2.2)

def straight (L : Latin) :=
  ∀ ⦃p q r : P⦄, (p,q,r) ∈ L.T → wedge (p-q) (r-q) = 0

lemma bad_triples {L : Latin} {T : Finset Triple} {H : Curve}
    (cap : Capped A k) (mem : Belongs A L) (col : straight L)
    (sub : T ⊆ L.T) (good : ∀ a ∈ T, Regular F a.1 ∧ Regular G a.2.1 ∧ Regular H a.2.2)
    (bad : ∀ a ∈ T, ¬proper F G H a) : T.card ≤ 6*k*A.card := by
  let N := A.card*(2*k)
  have rt : 6*k*A.card = N+(N+N) := by unfold N;ring
  rw [rt]
  apply two_cases (fun a => badSlope (mark F a.1) (mark G a.2.1))
  · intro S st fail
    refine bad_pairs cap Prod.fst (fun t => t.2.1) ?_ (fun _ ha => (good _ (st ha)).1) fail ?_
    · intro a ha
      have m := mem (sub (st ha))
      exact ⟨m.1,m.2.1⟩
    rintro ⟨p,q,r⟩ ha ⟨p',q',r'⟩ hb e h
    change p=p' at e
    change q=q' at h
    subst p' q'
    rw [L.xy _ _ _ _ (sub (st ha)) (sub (st hb))]
  intro S st ok
  apply two_cases (fun a => badSlope (mark G a.2.1) (mark H a.2.2))
  · intro U us fail
    refine bad_pairs cap (fun t => t.2.1) (fun t => t.2.2)
      (fun _ h => (mem (sub (st (us h)))).2) (fun _ h => (good _ (st (us h))).2.1) fail ?_
    rintro ⟨p,q,r⟩ ha ⟨p',q',r'⟩ hb e h
    change q=q' at e
    change r=r' at h
    subst q' r'
    rw [L.yz _ _ _ _ (sub (st (us ha))) (sub (st (us hb)))]
  intro U us ok'
  refine bad_pairs (F := H) (G := F) cap (fun t => t.2.2) Prod.fst ?_
    (fun _ h => (good _ (st (us h))).2.2) ?_ ?_
  · intro a ha
    have m := mem (sub (st (us ha)))
    exact ⟨m.2.2,m.1⟩
  · intro a ha
    by_contra c
    exact bad a (st (us ha)) (oblique (col (sub (st (us ha)))) (ok a (us ha)) (ok' a ha) c)
  rintro ⟨p,q,r⟩ ha ⟨p',q',r'⟩ hb e h
  change r=r' at e
  change p=p' at h
  subst r' p'
  rw [L.xz _ _ _ _ (sub (st (us ha))) (sub (st (us hb)))]

end
end OrchardRoots.Web

-- RegularFace
/-
# The four triples of the near face and their tangent exceptions
-/

namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section

namespace Diagram

def switchI (a : Diagram) : Diagram :=
  ⟨a.p,a.d,a.w,a.q,a.h,a.b,a.r,a.z,a.x,a.v,a.u,a.t⟩

def switchK (a : Diagram) : Diagram :=
  ⟨a.z,a.b,a.r,a.h,a.q,a.d,a.w,a.p,a.t,a.u,a.v,a.x⟩

lemma injI : Function.Injective switchI :=
  (show Function.Involutive switchI from fun _ => rfl).injective

lemma injK : Function.Injective switchK :=
  (show Function.Involutive switchK from fun _ => rfl).injective

end Diagram

variable {A : Finset P} {k : ℕ} {L : Latin} {a c : Diagram} {S : Finset Diagram}

lemma Fits.switchI (g : Fits L a) : Fits L a.switchI :=
  ⟨g.near₁,g.near₀,g.near₃,g.near₂,g.far₁,g.far₀,g.far₃,g.far₂⟩

lemma Fits.switchK (g : Fits L a) : Fits L a.switchK :=
  ⟨g.near₂,g.near₃,g.near₀,g.near₁,g.far₂,g.far₃,g.far₀,g.far₁⟩

lemma Fits.reconstruct (g : Fits L a) (j : Fits L c)
    (e : a.base = c.base) (k : a.anchor = c.anchor) : a = c :=
  g.recover j (congrArg Prod.fst e) (congrArg (fun t => t.2.1) e)
    (congrArg Prod.fst k) (congrArg (fun t => t.2.1) k) (congrArg (fun t => t.2.2) k)

lemma base_count (inA : Belongs A L) (f : Diagram → Diagram) (inj : Function.Injective f)
    (g : ∀ a ∈ S, Fits L (f a)) :
    S.card ≤ (S.image fun a => (f a).base).card * A.card^3 := by
  let T := S.image fun a => (f a).base
  have bound : S.card ≤ (T ×ˢ (A ×ˢ (A ×ˢ A))).card := by
    apply card_le_card_of_injOn (fun a => ((f a).base,(f a).anchor))
    · intro a ha
      have m := g a ha
      exact mem_product.mpr ⟨mem_image_of_mem _ ha,mem_product.mpr ⟨(inA m.near₂).1,
        mem_product.mpr ⟨(inA m.far₂).1,(inA m.near₃).2.1⟩⟩⟩
    intro a ha c hc eq
    exact inj ((g _ ha).reconstruct (g _ hc) (congrArg Prod.fst eq) (congrArg Prod.snd eq))
  rw [card_product,card_product,card_product,← mul_assoc A.card,← sq,← pow_succ] at bound
  exact bound

lemma count_flat (F G H : Curve) (cap : Capped A k) (inA : Belongs A L) (col : straight L)
    (f : Diagram → Diagram) (inj : Function.Injective f) (g : ∀ a ∈ S, Fits L (f a))
    (reg : ∀ a ∈ S, Regular F (f a).p ∧ Regular G (f a).q ∧ Regular H (f a).r)
    (e : ∀ a ∈ S, ¬proper F G H (f a).base) : S.card ≤ 6*k*A.card^4 := by
  have sm : (S.image fun a => (f a).base).card ≤ 6*k*A.card := by
    refine bad_triples (F := F) (G := G) (H := H) cap inA col ?_ ?_ ?_
    · exact image_subset_iff.mpr fun a ha => (g a ha).near₀
    · intro y hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
      exact reg a ha
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact e a ha
  exact (base_count inA f inj g).trans ((Nat.mul_le_mul_right _ sm).trans_eq (by ring))

def PreparedFace (F : Curves) (a : Diagram) := ∀ i, Regular (F i) (a.point i)

lemma PreparedFace.signs {F : Curves} (g : PreparedFace F a) : Signed F a :=
  fun i => ⟨(g i).1,rfl⟩

theorem count_flat_face {F : Curves} (cap : Capped A k) (inA : Belongs A L)
    (col : straight L) (g : ∀ a ∈ S, Fits L a) (reg : ∀ a ∈ S, PreparedFace F a)
    (fail : ∀ a ∈ S, ¬Drawn F a) : S.card ≤ 24*k*A.card^4 := by
  let m := 6*k*A.card^4
  rw [show 24*k*A.card^4 = m+(m+(m+m)) by unfold m;ring]
  apply two_cases (fun a => ¬proper (F 0) (F 1) (F 2) a.base)
  · intro T ts h
    exact count_flat (F 0) (F 1) (F 2) cap inA col id Function.injective_id
      (fun _ e => g _ (ts e)) (fun _ e =>
        ⟨reg _ (ts e) 0,reg _ (ts e) 1,reg _ (ts e) 2⟩) h
  intro T ts h0
  apply two_cases (fun a => ¬proper (F 0) (F 3) (F 6) a.switchI.base)
  · intro U ut h
    have us := ut.trans ts
    exact count_flat (F 0) (F 3) (F 6) cap inA col _ Diagram.injI
      (fun _ e => (g _ (us e)).switchI) (fun _ e =>
        ⟨reg _ (us e) 0,reg _ (us e) 3,reg _ (us e) 6⟩) h
  intro U ut h1
  apply two_cases (fun a => ¬proper (F 7) (F 4) (F 2) a.switchK.base)
  · intro V vu h
    have vs := vu.trans (ut.trans ts)
    exact count_flat (F 7) (F 4) (F 2) cap inA col _ Diagram.injK
      (fun _ e => (g _ (vs e)).switchK) (fun _ e =>
        ⟨reg _ (vs e) 7,reg _ (vs e) 4,reg _ (vs e) 2⟩) h
  intro V vu h2
  have vs := vu.trans (ut.trans ts)
  refine count_flat (F 7) (F 5) (F 6) cap inA col _ (Diagram.injI.comp Diagram.injK)
    (fun _ e => (g _ (vs e)).switchK.switchI) (fun _ e =>
      ⟨reg _ (vs e) 7,reg _ (vs e) 5,reg _ (vs e) 6⟩) ?_
  intro a ha h3
  apply fail _ (vs ha)
  exact ⟨not_not.mp (h0 _ (ut (vu ha))),not_not.mp (h1 _ (vu ha)),
    Join.flip (not_not.mp (h2 _ ha)),Join.flip h3⟩

theorem sparse_regular (D k C : ℕ) : ∃ K N : ℕ, 0 < K ∧ ∀ {L : Latin} {A : Finset P}
    {F : Curves} {S : Finset Diagram}, N ≤ A.card → Belongs A L → Capped A k → straight L →
    (∀ i, (F i).totalDegree ≤ D) → (∀ a ∈ S, Fits L a) →
    (∀ a ∈ S, PreparedFace F a) → avoids A A.card K 3 → C*S.card < A.card^5 := by
  obtain ⟨K,N,kp,few⟩ := sparse_drawn D k (2*C)
  refine ⟨K,max N (2*C*(24*k)),kp,?_⟩
  intro L A F S hn inA cap col size g ok av
  let T := S.filter fun a => Drawn F a
  let U := S.filter fun a => ¬Drawn F a
  have ts : T ⊆ S := filter_subset ..
  have us : U ⊆ S := filter_subset ..
  have t : 2*C*T.card < A.card^5 := few ((le_max_left ..).trans hn) inA le_rfl cap
    size (fun _ h => g _ (ts h)) (fun _ h => (ok _ (ts h)).signs)
    (fun _ h => (mem_filter.mp h).2) av
  have u : 2*C*U.card ≤ A.card^5 := calc
    _ ≤ 2*C*(24*k*A.card^4) := Nat.mul_le_mul_left _ (count_flat_face cap inA col
      (fun _ h => g _ (us h)) (fun _ h => ok _ (us h)) (fun _ h => (mem_filter.mp h).2))
    _ = 2*C*(24*k)*A.card^4 := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ ((le_max_right ..).trans hn)).trans_eq (by ring)
  rw [← show T.card+U.card = S.card from card_filter_add_card_filter_not (Drawn F)]
  nlinarith only [t,u]

end
end OrchardRoots.Web

-- Regularize
/-
# Picking regular points while retaining a fixed fraction of the records
-/

namespace OrchardRoots.Web
open Motion Finset MvPolynomial
open scoped Classical
noncomputable section

-- Degree decrease adapted from @julianibarz, Erdos101.erdos_101.R1.H2, p483.
private lemma drops {K : Type*} [Field K]
    {F : MvPolynomial (Fin 2) K} (i : Fin 2) (h : MvPolynomial.pderiv i F ≠ 0) :
    (MvPolynomial.pderiv i F).totalDegree < F.totalDegree := by
  have hstep (m : Fin 2 →₀ ℕ) (hm : m ∈ (MvPolynomial.pderiv i F).support) :
      m.sum (fun _ e => e) + 1 ≤ F.totalDegree := by
    have hm' := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_pderiv] at hm'
    have hmF : m + Finsupp.single i 1 ∈ F.support :=
      MvPolynomial.mem_support_iff.mpr (fun hzero => hm' (by rw [hzero, zero_mul]))
    have hsum : (m + Finsupp.single i 1).sum (fun _ e => e) =
        m.sum (fun _ e => e) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      simp
    exact hsum ▸ MvPolynomial.le_totalDegree hmF
  obtain ⟨m, hm⟩ : (MvPolynomial.pderiv i F).support.Nonempty := by simpa using h
  have hpos := hstep m hm
  have hd : (MvPolynomial.pderiv i F).totalDegree ≤ F.totalDegree - 1 := by
    apply Finset.sup_le_iff.mpr
    intro n hn
    have hbound := hstep n hn
    omega
  omega

lemma has_partial {F : Curve} {p : P} (ne : F ≠ 0) (h : value F p = 0) :
    ∃ i : Fin 2, pderiv i F ≠ 0 := by
  by_contra! no
  have c : F = C (coeff 0 F) := by
    ext m
    rw [coeff_C]
    split
    · next e => rw [e]
    next e =>
      obtain ⟨i,hi⟩ : ∃ i, 1 ≤ m i := by
        by_contra! hm
        apply e
        ext i
        have := hm i
        simp
        omega
      let n := m - Finsupp.single i 1
      have mn : n + Finsupp.single i 1 = m := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
      have f := coeff_pderiv (i := i) F n
      rw [no,coeff_zero,mn] at f
      exact (mul_eq_zero.mp f.symm).resolve_right (by positivity)
  unfold value at h
  rw [c,eval_C] at h
  exact ne (c.trans (by rw [h,map_zero]))

theorem regularize {α : Type*} (f : α → P) (d : ℕ) {F : Curve} {S : Finset α}
    (ne : F ≠ 0) (deg : F.totalDegree ≤ d) (h : ∀ a ∈ S, value F (f a) = 0) :
    ∃ G : Curve, G.totalDegree ≤ d ∧ ∃ T ⊆ S, S.card ≤ 2^d*T.card ∧
      ∀ a ∈ T, Regular G (f a) := by
  induction d generalizing F S with
  | zero =>
    refine ⟨F,deg,S,Subset.rfl,by simp,?_⟩
    intro a ha
    obtain ⟨i,hi⟩ := has_partial ne (h a ha)
    have := drops i hi
    omega
  | succ d ih =>
    let T := S.filter fun a => Regular F (f a)
    by_cases enough : S.card ≤ 2*T.card
    · have one : 1 ≤ (2:ℕ)^d := Nat.one_le_pow d 2 (by decide)
      refine ⟨F,deg,T,filter_subset ..,enough.trans (Nat.mul_le_mul_right _ ?_),
        fun a ha => (mem_filter.mp ha).2⟩
      rw [pow_succ]
      omega
    let U := S.filter fun a => ¬Regular F (f a)
    have ut : T.card + U.card = S.card := card_filter_add_card_filter_not _
    have us : U ⊆ S := filter_subset ..
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < U.card by omega)
    obtain ⟨i,hi⟩ := has_partial ne (h a (us ha))
    have lo := drops i hi
    obtain ⟨G,hg,V,vs,vb,hv⟩ := ih hi (S := U) (by omega) (by
      intro b hb
      have r : (mark F (f b)).2 = 0 := by
        by_contra w
        exact (mem_filter.mp hb).2 ⟨h b (us hb),w⟩
      have g := Prod.mk_eq_zero.mp r
      fin_cases i
      · exact g.1
      exact g.2)
    refine ⟨G,by omega,V,vs.trans us,?_,hv⟩
    rw [pow_succ,mul_comm _ 2,mul_assoc]
    omega

end
end OrchardRoots.Web

-- Rotations
/-
# Permuting the three alphabets and preserving the original cube IDs
-/

namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section

variable {A : Finset P} {k : ℕ} {L : Latin} {a : Diagram} {p q r : P}

def flipXY (L : Latin) : Latin where
  A := L.B
  B := L.A
  C := L.C
  T := (L.B ×ˢ (L.A ×ˢ L.C)).filter fun t => (t.2.1,t.1,t.2.2) ∈ L.T
  sub := filter_subset ..
  xy := fun _ _ _ _ h g => L.xy _ _ _ _ (mem_filter.mp h).2 (mem_filter.mp g).2
  xz := fun _ _ _ _ h g => L.yz _ _ _ _ (mem_filter.mp h).2 (mem_filter.mp g).2
  yz := fun _ _ _ _ h g => L.xz _ _ _ _ (mem_filter.mp h).2 (mem_filter.mp g).2

def flipXZ (L : Latin) : Latin where
  A := L.C
  B := L.B
  C := L.A
  T := (L.C ×ˢ (L.B ×ˢ L.A)).filter fun t => (t.2.2,t.2.1,t.1) ∈ L.T
  sub := filter_subset ..
  xy := fun _ _ _ _ h g => L.yz _ _ _ _ (mem_filter.mp h).2 (mem_filter.mp g).2
  xz := fun _ _ _ _ h g => L.xz _ _ _ _ (mem_filter.mp h).2 (mem_filter.mp g).2
  yz := fun _ _ _ _ h g => L.xy _ _ _ _ (mem_filter.mp h).2 (mem_filter.mp g).2

lemma toXY (h : (p,q,r) ∈ L.T) : (q,p,r) ∈ (flipXY L).T := by
  obtain ⟨i,j,l⟩ : p ∈ L.A ∧ q ∈ L.B ∧ r ∈ L.C := by simpa using L.sub h
  exact mem_filter.mpr ⟨mem_product.mpr ⟨j,mem_product.mpr ⟨i,l⟩⟩,h⟩

lemma toXZ (h : (p,q,r) ∈ L.T) : (r,q,p) ∈ (flipXZ L).T := by
  obtain ⟨i,j,l⟩ : p ∈ L.A ∧ q ∈ L.B ∧ r ∈ L.C := by simpa using L.sub h
  exact mem_filter.mpr ⟨mem_product.mpr ⟨l,mem_product.mpr ⟨j,i⟩⟩,h⟩

lemma validXY (h : Energy.Planar A k L) : Energy.Planar A k (flipXY L) := by
  refine ⟨h.cap,h.cols,h.rows,h.out,h.one.symm,h.three,h.two,?_⟩
  rintro ⟨q,p,r⟩ e
  have m : (p,q,r) ∈ L.T := (mem_filter.mp e).2
  change r ∈ line[ℝ,q,p]
  rw [Set.pair_comm]
  exact h.col _ m

lemma validXZ (h : Energy.Planar A k L) : Energy.Planar A k (flipXZ L) := by
  refine ⟨h.cap,h.out,h.cols,h.rows,h.three.symm,h.two.symm,h.one.symm,?_⟩
  rintro ⟨r,q,p⟩ e
  have m : (p,q,r) ∈ L.T := (mem_filter.mp e).2
  have n : r ≠ q := (h.valid _ m).1.ne (show (2:Fin 3) ≠ 1 by decide)
  have eq : line[ℝ,r,q] = line[ℝ,p,q] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (h.col _ m) (right_mem_affineSpan_pair ..) n
  change p ∈ line[ℝ,r,q]
  rw [eq]
  exact left_mem_affineSpan_pair ..

def Diagram.xy (a : Diagram) : Diagram :=
  ⟨a.q,a.p,a.r,a.x,a.z,a.t,a.u,a.b,a.d,a.w,a.v,a.h⟩

def Diagram.xz (a : Diagram) : Diagram :=
  ⟨a.r,a.q,a.p,a.b,a.d,a.h,a.z,a.w,a.u,a.x,a.t,a.v⟩

lemma Diagram.injXY : Function.Injective Diagram.xy :=
  (show Function.Involutive Diagram.xy from fun _ => rfl).injective

lemma Diagram.injXZ : Function.Injective Diagram.xz :=
  (show Function.Involutive Diagram.xz from fun _ => rfl).injective

lemma Fits.xy (h : Fits L a) : Fits (flipXY L) a.xy :=
  ⟨toXY h.near₀,toXY h.far₀,toXY h.near₂,toXY h.far₂,
    toXY h.near₁,toXY h.far₁,toXY h.near₃,toXY h.far₃⟩

lemma Fits.xz (h : Fits L a) : Fits (flipXZ L) a.xz :=
  ⟨toXZ h.near₀,toXZ h.near₂,toXZ h.near₁,toXZ h.near₃,
    toXZ h.far₀,toXZ h.far₂,toXZ h.far₁,toXZ h.far₃⟩

theorem rotate (H : Energy.Planar A k L) (i : Fin 8) :
    ∃ (M : Latin) (f : Diagram → Diagram), Energy.Planar A k M ∧ Function.Injective f ∧
      (∀ a, Fits L a → Fits M (f a)) ∧ ∀ a, (f a).p = a.point i := by
  fin_cases i
  · exact ⟨L,id,H,Function.injective_id,fun _ h => h,fun _ => rfl⟩
  · exact ⟨_,_,validXY H,Diagram.injXY,fun _ h => h.xy,fun _ => rfl⟩
  · exact ⟨_,_,validXZ H,Diagram.injXZ,fun _ h => h.xz,fun _ => rfl⟩
  · exact ⟨_,_,validXY H,Diagram.injXY.comp Diagram.injI,fun _ h => h.switchI.xy,fun _ => rfl⟩
  · exact ⟨_,_,validXY H,Diagram.injXY.comp Diagram.injK,fun _ h => h.switchK.xy,fun _ => rfl⟩
  · exact ⟨_,_,validXY H,Diagram.injXY.comp (Diagram.injI.comp Diagram.injK),
      fun _ h => h.switchK.switchI.xy,fun _ => rfl⟩
  · exact ⟨_,_,validXZ H,Diagram.injXZ.comp Diagram.injI,fun _ h => h.switchI.xz,fun _ => rfl⟩
  exact ⟨_,_,H,Diagram.injK,fun _ h => h.switchK,fun _ => rfl⟩

lemma valid_all (H : Energy.Planar A k L) : Belongs A L := by
  intro p q r m
  obtain ⟨i,j,l⟩ : p ∈ L.A ∧ q ∈ L.B ∧ r ∈ L.C := by simpa using L.sub m
  exact ⟨H.rows i,H.cols j,H.out l⟩

lemma valid_lines (H : Energy.Planar A k L) : straight L := by
  intro p q r m
  obtain ⟨s,e⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (H.col _ m)
  change AffineMap.lineMap p q s = r at e
  rw [← e]
  simp only [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,wedge,Prod.fst_sub,
    Prod.snd_sub,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

end
end OrchardRoots.Web

-- CollectFace
/-
# From one repeatable endpoint estimate to a whole cubic
-/

namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section

def First (k : ℕ) : Prop :=
  ∀ C : ℕ, 0 < C → ∃ D B K N : ℕ, 0 < B ∧ 0 < K ∧ ∀ {A : Finset P} {L : Latin}
    {S : Finset Diagram}, N ≤ A.card → Energy.Planar A k L → avoids A A.card K 3 →
    (∀ a ∈ S, Fits L a) → A.card^5 ≤ C*S.card →
    ∃ F : Curve, F.totalDegree ≤ D ∧ ∃ T ⊆ S, A.card^5 ≤ B*T.card ∧
      ∀ a ∈ T, Regular F a.p

lemma weaken {A : Finset P} {n K K' d : ℕ} (h : avoids A n K d) (e : K' ≤ K) :
    avoids A n K' d :=
  fun f f0 fd => (Nat.mul_le_mul_right _ e).trans (h f f0 fd)

lemma collect {k : ℕ} (h : First k) (I : Finset (Fin 8)) :
    ∀ C : ℕ, 0 < C → ∃ D B K N : ℕ, 0 < B ∧ 0 < K ∧ ∀ {A : Finset P} {L : Latin}
      {S : Finset Diagram}, N ≤ A.card → Energy.Planar A k L → avoids A A.card K 3 →
      (∀ a ∈ S, Fits L a) → A.card^5 ≤ C*S.card →
      ∃ F : Curves, (∀ i, (F i).totalDegree ≤ D) ∧ ∃ T ⊆ S, A.card^5 ≤ B*T.card ∧
        ∀ a ∈ T, ∀ i ∈ I, Regular (F i) (a.point i) := by
  induction I using Finset.induction_on with
  | empty =>
    intro C cp
    refine ⟨0,C,1,0,cp,by decide,?_⟩
    intro A L S _ _ _ _ big
    exact ⟨fun _ => 0,by simp,S,Subset.rfl,big,by simp⟩
  | @insert i I ni ih =>
    intro C cp
    obtain ⟨d,b,k₀,n,bp,kp,step⟩ := ih C cp
    obtain ⟨D,B,K,N,Bp,_,more⟩ := h b bp
    refine ⟨max d D,B,max k₀ K,max n N,Bp,kp.trans_le (le_max_left ..),?_⟩
    intro A L S hn g av good big
    obtain ⟨F,fd,T,ts,tb,reg⟩ := step ((le_max_left ..).trans hn) g
      (weaken av (le_max_left ..)) good big
    obtain ⟨M,f,gm,inj,ok,eq⟩ := rotate g i
    have sub : ∀ a ∈ T.image f, Fits M a := by
      intro b hb
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      exact ok _ (good _ (ts ha))
    rw [← card_image_of_injective T inj] at tb
    obtain ⟨G,gd,V,vt,vb,vreg⟩ := more ((le_max_right ..).trans hn) gm
      (weaken av (le_max_right ..)) sub tb
    let U := T.filter fun a => f a ∈ V
    have ut : U ⊆ T := filter_subset ..
    have vu : V ⊆ U.image f := by
      intro a ha
      obtain ⟨t,ht,rfl⟩ := mem_image.mp (vt ha)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨ht,ha⟩)
    refine ⟨Function.update F i G,?_,U,ut.trans ts,
      vb.trans (Nat.mul_le_mul_left _ ((card_le_card vu).trans card_image_le)),?_⟩
    · intro j
      by_cases e : j = i
      · rw [e,Function.update_self]
        exact gd.trans (le_max_right ..)
      rw [Function.update_of_ne e]
      exact (fd j).trans (le_max_left ..)
    intro a ha j hj
    rcases mem_insert.mp hj with e|l
    · rw [e,Function.update_self,← eq]
      exact vreg _ (mem_filter.mp ha).2
    rw [Function.update_of_ne (show j ≠ i from by
      intro e
      subst j
      exact ni l)]
    exact reg _ (ut ha) _ l

theorem cubes_sparse {k : ℕ} (h : First k) (C : ℕ) (cp : 0 < C) :
    ∃ K N : ℕ, 0 < K ∧ ∀ {A : Finset P} {L : Latin} {S : Finset Diagram},
      N ≤ A.card → Energy.Planar A k L → avoids A A.card K 3 →
      (∀ a ∈ S, Fits L a) → C*S.card < A.card^5 := by
  obtain ⟨D,B,k₀,n,_,kp,extract⟩ := collect h univ C cp
  obtain ⟨K,N,_,sparse⟩ := sparse_regular D k B
  refine ⟨max k₀ K,max n N,kp.trans_le (le_max_left ..),?_⟩
  intro A L S hn g av good
  by_contra! big
  obtain ⟨F,fd,T,ts,tb,reg⟩ := extract ((le_max_left ..).trans hn) g
    (weaken av (le_max_left ..)) good big
  exact tb.not_gt (sparse ((le_max_right ..).trans hn) (valid_all g)
    (capped_of_green g.cap) (valid_lines g) fd (fun _ ha => good _ (ts ha))
    (fun _ ha i => reg _ ha i (mem_univ i)) (weaken av (le_max_right ..)))

end
end OrchardRoots.Web

-- LocalRatio
/-
# Localizing avoidance to one endpoint slot and the pivot
-/

namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section

variable {ι I J : Type} {A : Finset P} {S : Finset I} {anchors : J → ι → P}
  {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ} {n K k : ℕ}

lemma remove_first {J : Type} {d : ℕ} {anchors : J → ι → P}
    (o : Table A S x z y s) (an : A.card ≤ n) (i : ι)
    (dS : n^2 ≤ K*S.card) {X : Finset P} (av : avoids X n (4*K) d)
    (mx : ∀ a ∈ S, x a i ∈ X)
    (F : Curve) (nf : F ≠ 0) (sf : F.totalDegree ≤ d)
    (ch : ∀ w, stuck anchors i w → value F (w i) = 0) :
    ∃ T ⊆ S, n^2 ≤ (2*K)*T.card ∧ ∀ a ∈ T, ¬ stuck anchors i (x a) := by
  let keep := fun a => ¬ stuck anchors i (x a)
  refine ⟨S.filter keep,filter_subset ..,?_,fun a ha => (mem_filter.mp ha).2⟩
  apply survive z keep ((o.zn i).trans an) dS
  intro w _
  have h (a : I) (ha : a ∈ (sectionAt S z w).filter (fun a => ¬ keep a)) :
      a ∈ S ∧ z a = w ∧ stuck anchors i (x a) := by
    obtain ⟨h,g⟩ := mem_filter.mp ha
    exact ⟨(mem_filter.mp h).1,(mem_filter.mp h).2,not_not.mp g⟩
  refine av.few (by omega) F nf sf (fun a => x a i) ?_
    (fun a ha => mx a (h a ha).1) (fun a ha => ch _ (h a ha).2.2)
  intro a ha b hb e
  obtain ⟨as',az,_⟩ := h a ha
  obtain ⟨bs,bz,_⟩ := h b hb
  exact o.pair a as' b bs (o.sameX a as' b bs i e) (az.trans bz.symm)

variable [Fintype ι]

lemma pivot_row (o : Table A S x z y s) (cap : Capped A k) (hk : 0 < k)
    (m : k+3 ≤ Fintype.card ι)
    {Y : Finset P} (av : avoids Y n (2*K) 6)
    (my : ∀ a ∈ S, y a ∈ Y)
    (pre : ∀ a ∈ S, prepared x z anchors a)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (ok : ∀ a ∈ S, ¬ stuck anchors i (x a)) (w : ι → P) :
    ∃ r t : ι, r ≠ t ∧ ∃ f : ℝ, f ≠ 0 ∧
      2*K * ((sectionAt S x w).filter fun a => ¬ s a r = f * s a t).card ≤ n := by
  let T := sectionAt S x w
  have sub : T ⊆ S := fun _ h => (row_mem.mp h).1
  have same : ∀ a ∈ T, x a = w := fun _ h => (row_mem.mp h).2
  by_cases tiny : 2*K*T.card ≤ n
  · exact ⟨i,j,ij,1,one_ne_zero,(Nat.mul_le_mul_left _ (card_filter_le ..)).trans tiny⟩
  have piv : determines T y := by
    intro F hF vant
    by_contra nz
    exact tiny (av.few le_rfl F nz hF y (section_inj o w)
      (fun _ ha => my _ (sub ha)) vant)
  have ne : T.Nonempty := by
    by_contra! e
    simp [e] at tiny
  obtain ⟨a,ha⟩ := ne
  have hwa := same a ha
  have room : Room w := by
    rw [← hwa]
    exact room_of_cap cap m hk (o.cell a (sub ha)).distinct (o.mx a (sub ha))
  obtain ⟨r,t,rt,f,nf,Q,nq,qd,holds⟩ :=
    row_theorem ⟨a,ha⟩ room piv same (fun b hb => pre b (sub hb))
      (fun b hb => o.cell b (sub hb)) i j l ij il jl (hwa ▸ ok a (sub ha))
  refine ⟨r,t,rt,f,nf,?_⟩
  apply av.few le_rfl Q nq (qd.trans (by omega)) y
    ((section_inj o w).mono (coe_subset.mpr (filter_subset ..)))
  · exact fun a ha => my a (sub (mem_filter.mp ha).1)
  intro b hb
  exact not_ne_iff.mp fun e => (mem_filter.mp hb).2 (holds b (mem_filter.mp hb).1 e)

lemma pivot_rows (o : Table A S x z y s) (cap : Capped A k) (hk : 0 < k)
    (m : k+3 ≤ Fintype.card ι) (hn : 0 < n) (an : A.card ≤ n)
    (dense : n^2 ≤ K * S.card) {Y : Finset P} (av : avoids Y n (2*K) 6)
    (my : ∀ a ∈ S, y a ∈ Y)
    (pre : ∀ a ∈ S, prepared x z anchors a)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (ok : ∀ a ∈ S, ¬ stuck anchors i (x a)) :
    ∃ r t : ι, r ≠ t ∧ ∃ T ⊆ S, n^2 ≤ (2*K) * Fintype.card (ι × ι) * T.card ∧
      ∃ f : (ι → P) → ℝ, (∀ w, f w ≠ 0) ∧ ∀ a ∈ T, s a r = f (x a) * s a t := by
  choose r t rt f nf hit using pivot_row o cap hk m av my pre i j l ij il jl ok
  let keep := fun a => s a (r (x a)) = f (x a) * s a (t (x a))
  have ds : n^2 ≤ 2*K * (S.filter keep).card := by
    apply survive x keep ((o.xn i).trans an) dense
    intro w _
    apply le_trans _ (hit w)
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro a ha
    obtain ⟨h,fail⟩ := mem_filter.mp ha
    have e : x a = w := (row_mem.mp h).2
    exact mem_filter.mpr ⟨h,by simpa only [keep,e] using fail⟩
  obtain ⟨⟨u,v⟩,T,ts,mass,h⟩ :=
    color (fun a => (r (x a),t (x a))) hn ds
  obtain ⟨a,ha⟩ := dense_nonempty hn mass
  have diff : u ≠ v := by
    have e := h a ha
    rw [← show r (x a) = u from congrArg Prod.fst e,← show t (x a) = v from congrArg Prod.snd e]
    exact rt _
  refine ⟨u,v,diff,T,ts.trans (filter_subset ..),mass,f,nf,?_⟩
  intro b hb
  obtain ⟨eu,ev⟩ := Prod.mk.inj (h b hb)
  rw [← eu,← ev]
  exact (mem_filter.mp (ts hb)).2

theorem local_ratio (ι : Type) [Fintype ι] (hk : 0 < k) (m : k+3 ≤ Fintype.card ι)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (C : ℕ) (hc : 0 < C) :
    ∃ D L B : ℕ, 0 < L ∧ 0 < B ∧ ∀ {I : Type} {n : ℕ} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ},
      0 < n → A.card ≤ n → Capped A k → ∀ {X Y : Finset P}, avoids X n L D →
      avoids Y n L 6 → (∀ a ∈ S, x a i ∈ X) → (∀ a ∈ S, y a ∈ Y) →
      Table A S x z y s → n^2 ≤ C * S.card →
      ∃ r t : ι, r ≠ t ∧ ∃ T ⊆ S, n^2 ≤ B*T.card ∧
        ∃ f : (ι → P) → ℝ, (∀ w, f w ≠ 0) ∧ ∀ a ∈ T, s a r = f (x a) * s a t := by
  obtain ⟨M,select⟩ := prepare ι
  obtain ⟨d,exception⟩ := exceptional_curve (Fin M) i
  have pos := budget_pos M C hc
  have pc : 0 < Fintype.card ι := by omega
  refine ⟨max 6 d,4*budget M C,rowCost ι M C,by positivity,?_,?_⟩
  · rw [rowCost,Fintype.card_prod]
    positivity
  intro I n A S x z y s hn an cap X Y av ay mx my o ds
  obtain ⟨R,rs,dr,g,pre⟩ := select hn x z ds ((o.xn i).trans an) ((o.zn i).trans an)
    o.pair (fun a ha => (o.cell a ha).on.perspective)
  obtain ⟨F,nf,sf,van⟩ := exception g
  obtain ⟨T,tr,dt,ok⟩ := remove_first (anchors := g) (o.sub rs) an i dr av (fun _ h => mx _ (rs h)) F nf
    (sf.trans (le_max_right ..)) van
  have dbl : 2 * (2 * budget M C) = 4 * budget M C := by ring
  obtain ⟨r,t,rt,U,ut,du,f,nf',eq⟩ :=
    pivot_rows (o.sub (tr.trans rs)) cap hk m hn an dt
      (by rw [dbl]; exact ay : avoids Y n (2*(2*budget M C)) 6)
      (fun _ h => my _ (rs (tr h)))
      (fun _ h => pre _ (tr h)) i j l ij il jl ok
  rw [dbl] at du
  exact ⟨r,t,rt,U,ut.trans (tr.trans rs),du,f,nf',eq⟩

theorem local_sparse (ι : Type) [Fintype ι] (k K : ℕ)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (hk : 0 < k) (hK : 0 < K) (m : k+3 ≤ Fintype.card ι) :
    ∃ d L N : ℕ, 0 < L ∧ ∀ {I : Type} {n : ℕ} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ},
      N ≤ n → A.card ≤ n → Capped A k → ∀ {X Y : Finset P}, avoids X n L d →
      avoids Y n L 6 → (∀ a ∈ S, x a i ∈ X) → (∀ a ∈ S, y a ∈ Y) →
      Table A S x z y s → K*S.card < n^2 := by
  obtain ⟨d,L,B,lp,bp,force⟩ := local_ratio ι hk m i j l ij il jl K hK
  have cp : 0 < colCost B * 3 := by unfold colCost; positivity
  obtain ⟨M,small⟩ := Spatial.agreement_sparse k (colCost B * 3) hk cp
  refine ⟨d,L,M + colCost B * k + 1,lp,?_⟩
  intro I n A S x z y s hn an cap X Y ax ay mx my o
  have h : 0 < n := by omega
  by_contra! dense
  obtain ⟨i,j,ij,T,ts,dt,f,_,eq⟩ := force h an cap ax ay mx my o dense
  obtain ⟨U,ut,du,g,gg⟩ :=
    paired_ratios (o.sub ts) h an cap (by omega) dt i j ij f eq
  obtain ⟨u,v,nu,nv,bound⟩ :=
    separate (o.sub (ut.trans ts)) h du i j ij f g (fun a ha => eq a (ut ha)) gg
  exact bound.not_gt (small n (by omega) A an cap u v (fun p _ => nu p) (fun p _ => nv p))

end
end OrchardRoots.Web

-- Payload
/-
# Preserving record mass on the same endpoint or pivot
-/

namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section

variable {I X : Type} {S : Finset I} {f : I → X} {n B K L d : ℕ}

lemma lift_fibers {T : Finset X} (heavy : ∀ b ∈ T, n ≤ B * (sectionAt S f b).card) :
    ∃ U ⊆ S, T.card*n ≤ B * U.card ∧ ∀ a ∈ U, f a ∈ T := by
  refine ⟨S.filter fun a => f a ∈ T,filter_subset ..,?_,fun _ h => (mem_filter.mp h).2⟩
  rw [← sum_card_fiberwise_eq_card_filter,mul_sum]
  simpa only [sum_const,smul_eq_mul,sectionAt] using sum_le_sum heavy

lemma keep_heavy (f : I → X) {A : Finset X} (an : A.card ≤ n) (mem : ∀ a ∈ S, f a ∈ A)
    (mass : n^2 ≤ K*S.card) : ∃ Z : Finset X, ∃ U ⊆ S, n^2 ≤ 2*K*U.card ∧
      (∀ b ∈ Z, n ≤ 2*K*(sectionAt S f b).card) ∧ ∀ a ∈ U, f a ∈ Z := by
  have few : (S.image f).card ≤ n := (card_le_card (image_subset_iff.mpr mem)).trans an
  let keep := fun a => n ≤ 2*K*(sectionAt S f (f a)).card
  refine ⟨(S.filter keep).image f,S.filter keep,filter_subset ..,survive f keep few mass ?_,
    ?_,fun _ h => mem_image_of_mem _ h⟩
  · intro b _
    by_cases low : 2*K*(sectionAt S f b).card ≤ n
    · exact (Nat.mul_le_mul_left _ (card_filter_le ..)).trans low
    have e : ((sectionAt S f b).filter fun a => ¬keep a) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a ha
      obtain ⟨h,no⟩ := mem_filter.mp ha
      apply no
      unfold keep
      rw [(mem_filter.mp h).2]
      omega
    simp [e]
  intro b hb
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  exact (mem_filter.mp ha).2

def Held (S : Finset I) (p : I → P) (n B d : ℕ) :=
  ∃ G : Curve, G.totalDegree ≤ d ∧ ∃ T ⊆ S, n^2 ≤ B*T.card ∧ ∀ a ∈ T, Regular G (p a)

lemma Held.enlarge {p : I → P} {B' d' : ℕ} (h : Held S p n B d) (bb : B ≤ B') (dd : d ≤ d') :
    Held S p n B' d' := by
  obtain ⟨G,gd,T,ts,mass,reg⟩ := h
  exact ⟨G,gd.trans dd,T,ts,mass.trans (Nat.mul_le_mul_right _ bb),reg⟩

lemma held_of_fail {p : I → P} {Z : Finset P}
    (heavy : ∀ b ∈ Z, n ≤ B * (sectionAt S p b).card) (no : ¬ avoids Z n L d) :
    Held S p n (L*B*2^d) d := by
  unfold avoids at no
  push Not at no
  obtain ⟨F,nf,fd,many⟩ := no
  let T := Z.filter fun b => value F b = 0
  obtain ⟨U,us,u,inU⟩ := lift_fibers (T := T) (fun _ e => heavy _ (mem_filter.mp e).1)
  obtain ⟨G,gd,V,vu,v,reg⟩ := regularize p d nf fd (S := U)
    (fun _ h => (mem_filter.mp (inU _ h)).2)
  refine ⟨G,gd,V,vu.trans us,?_,reg⟩
  calc
    n^2 = n*n := by ring
    _ ≤ L*T.card*n := Nat.mul_le_mul_right _ many.le
    _ = L*(T.card*n) := by ring
    _ ≤ L*(B*(2^d*V.card)) := Nat.mul_le_mul_left _ (u.trans (Nat.mul_le_mul_left _ v))
    _ = _ := by ring

theorem endpoint_or_pivot (ι : Type) [Fintype ι] (k K : ℕ)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (hk : 0 < k) (hK : 0 < K) (m : k+3 ≤ Fintype.card ι) :
    ∃ d B N : ℕ, 0 < B ∧ ∀ {I : Type} {n : ℕ} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ},
      N ≤ n → A.card ≤ n → Capped A k → Table A S x z y s → n^2 ≤ K*S.card →
      Held S (fun a => x a i) n B d ∨ Held S y n B 6 := by
  obtain ⟨d,L,N,lp,few⟩ := local_sparse ι k (2*(2*K)) i j l ij il jl hk (by omega) m
  refine ⟨d,max (L*(2*K)*2^d) (L*(2*(2*K))*2^6),N,lt_max_of_lt_left (by positivity),?_⟩
  intro I n A S x z y s hn an cap o mass
  let p := fun a => x a i
  obtain ⟨X,U,us,du,hx,mx⟩ := keep_heavy p an (fun _ h => o.mx _ h i) mass
  by_cases ax : avoids X n L d
  · obtain ⟨Y,V,vu,dv,hy,my⟩ := keep_heavy y an (o.sub us).my du
    have ay : ¬ avoids Y n L 6 := fun e =>
      dv.not_gt (few hn an cap ax e (fun _ h => mx _ (vu h)) my (o.sub (vu.trans us)))
    obtain ⟨G,gd,T,tu,dt,reg⟩ := (held_of_fail hy ay).enlarge (le_max_right
      (L*(2*K)*2^d) _) le_rfl
    exact Or.inr ⟨G,gd,T,tu.trans us,dt,reg⟩
  exact Or.inl ((held_of_fail hx ax).enlarge (le_max_left ..) le_rfl)

end
end OrchardRoots.Web

-- ConicTests
/-
# Cutting the space of quadratics on a list of actual pivots
-/

namespace OrchardRoots.Web
open Motion Finset MvPolynomial
open scoped Classical
noncomputable section

variable {r : ℕ}

abbrev Q := restrictTotalDegree (Fin 2) ℝ 2

def conics (Y : Fin r → P) : Submodule ℝ Curve :=
  Q ⊓ ⨅ i, LinearMap.ker (aeval (atPt (Y i)) : Curve →ₐ[ℝ] ℝ).toLinearMap

lemma conics_le (Y : Fin r → P) : conics Y ≤ Q := inf_le_left

instance finite_conics (Y : Fin r → P) : Module.Finite ℝ (conics Y) :=
  Module.Finite.of_injective (Submodule.inclusion (conics_le Y))
    (Submodule.inclusion_injective _)

lemma mem_conics {F : Curve} {Y : Fin r → P} :
    F ∈ conics Y ↔ F.totalDegree ≤ 2 ∧ ∀ i, value F (Y i) = 0 := by
  simp only [conics,Q,Submodule.mem_inf,mem_restrictTotalDegree,Submodule.mem_iInf,
    LinearMap.mem_ker,AlgHom.toLinearMap_apply,aeval_eq_eval,value]

def restDim (Y : Fin r → P) := Module.finrank ℝ (conics Y)
def dimQ := Module.finrank ℝ Q

def push {α : Type} (v : α) (V : Fin r → α) : Fin (r+1) → α := Fin.cons v V

lemma push_head {α : Type} (v : α) (V : Fin r → α) : push v V 0 = v := rfl

lemma push_tail {α : Type} (v : α) (V : Fin r → α) (i : Fin r) : push v V i.succ = V i :=
  Fin.cons_succ ..

lemma test_conic (Y : Fin r → P) :
    ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ 2 ∧ ∀ p, value F p ≠ 0 →
      restDim (push p Y) = 0 ∨ restDim (push p Y) < restDim Y := by
  have sub (p : P) : conics (push p Y) ≤ conics Y := by
    intro G hg
    obtain ⟨gd,h⟩ := mem_conics.mp hg
    exact mem_conics.mpr ⟨gd,fun i => by simpa only [push_tail] using h i.succ⟩
  by_cases e : conics Y = ⊥
  · refine ⟨1,one_ne_zero,by simp,fun p _ => Or.inl (Submodule.finrank_eq_zero.mpr ?_)⟩
    exact bot_unique ((sub _).trans_eq e)
  obtain ⟨F,hf,nf⟩ := (Submodule.ne_bot_iff _).mp e
  refine ⟨F,nf,(mem_conics.mp hf).1,fun p h => Or.inr
    (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (sub p) ?_))⟩
  intro rev
  exact h ((mem_conics.mp (rev hf)).2 0)

lemma conic_zero {Y : Fin r → P} (e : restDim Y = 0) {F : Curve} (d : F.totalDegree ≤ 2)
    (van : ∀ i, value F (Y i) = 0) : F = 0 :=
  (Submodule.finrank_eq_zero.mp e).le (mem_conics.mpr ⟨d,van⟩)

end
end OrchardRoots.Web

-- ChoosePivots
/-
# Common columns giving independent conic tests on each row
-/

namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section

variable {I ι : Type} {A : Finset P} {S : Finset I} {x z : I → ι → P} {y : I → P}
  {s : I → ι → ℝ} {K n r : ℕ}

def price (K : ℕ) : ℕ → ℕ
  | 0 => K
  | r+1 => (2*price K r)^2

lemma price_pos (r : ℕ) (kp : 0 < K) : 0 < price K r := by
  induction r with
  | zero => exact kp
  | succ r ih => rw [price]; positivity

lemma price_up (K r : ℕ) : price K r ≤ price K (r+1) := by
  rw [price]
  nlinarith [Nat.le_mul_self (2*price K r)]

def Frame (G : Curve) (b : Fin r → ι → P) (w : ι → P) (Y : Fin r → P) :=
  ∀ j, Regular G (Y j) ∧ ∃ t, Cell w (b j) (Y j) t

lemma cut_rows (o : Table A S x z y s) (i : ι) (an : A.card ≤ n) (hn : 0 < n)
    (dense : n^2 ≤ K*S.card) (av : avoids A n (2*K) 3) (Y : (ι → P) → Fin r → P) :
    ∃ b : ι → P, ∃ p : (ι → P) → P, ∃ T ⊆ S, n^2 ≤ (2*K)^2*T.card ∧
      ∀ a ∈ T, (∃ c ∈ S, x c = x a ∧ z c = b ∧ y c = p (x a)) ∧
        (restDim (push (p (x a)) (Y (x a))) = 0 ∨
        restDim (push (p (x a)) (Y (x a))) < restDim (Y (x a))) := by
  choose F nf fd cut using fun w => test_conic (Y w)
  let keep := fun a => value (F (x a)) (y a) ≠ 0
  let R := S.filter keep
  have rs : R ⊆ S := filter_subset ..
  have many : n^2 ≤ 2*K*R.card := by
    apply survive x keep ((o.xn i).trans an) dense
    intro w _
    refine av.few le_rfl _ (nf w) ((fd w).trans (by decide)) y
      ((section_inj o w).mono (coe_subset.mpr (filter_subset ..)))
      (fun a ha => o.my a (row_mem.mp (mem_filter.mp ha).1).1) ?_
    intro a ha
    obtain ⟨h,e⟩ := mem_filter.mp ha
    rw [← (row_mem.mp h).2]
    exact not_not.mp e
  obtain ⟨b,_,T,tr,dt,hb⟩ := many_neighbors x z (dense_nonempty hn many)
    (((o.sub rs).xn i).trans an) (((o.sub rs).zn i).trans an) (o.sub rs).pair
  have get (w : ι → P) (h : ∃ a ∈ T, x a = w) :
      ∃ p : P, ∃ c ∈ R, x c = w ∧ z c = b ∧ y c = p := by
    obtain ⟨a,ha,rfl⟩ := h
    obtain ⟨c,hc,xc,zc⟩ := hb a ha
    exact ⟨y c,c,hc,xc,zc,rfl⟩
  choose! p hp using get
  refine ⟨b,p,T,tr.trans rs,kept_size hn many dt,?_⟩
  intro a ha
  obtain ⟨c,hc,xc,zc,yc⟩ := hp (x a) ⟨a,ha,rfl⟩
  refine ⟨⟨c,rs hc,xc,zc,yc⟩,cut _ _ ?_⟩
  rw [← xc,← show y c = p (x c) by rw [xc,yc]]
  exact (mem_filter.mp hc).2

theorem choose_pivots (o : Table A S x z y s) (i : ι) (an : A.card ≤ n) (hn : 0 < n)
    (dense : n^2 ≤ K*S.card) (G : Curve) (reg : ∀ a ∈ S, Regular G (y a))
    (r : ℕ) (av : avoids A n (2*price K r) 3) :
    ∃ (b : Fin r → ι → P) (Y : (ι → P) → Fin r → P), ∃ T ⊆ S, n^2 ≤ price K r*T.card ∧
      ∀ a ∈ T, Frame G b (x a) (Y (x a)) ∧ restDim (Y (x a)) ≤ dimQ-r := by
  induction r with
  | zero =>
    refine ⟨0,0,S,Subset.rfl,dense,fun a _ => ⟨fun j => Fin.elim0 j,?_⟩⟩
    exact Submodule.finrank_mono (conics_le _)
  | succ r ih =>
    have av' := weaken av (Nat.mul_le_mul_left 2 (price_up K r))
    obtain ⟨b,Y,T,ts,dt,h⟩ := ih av'
    obtain ⟨c,p,U,ut,du,u⟩ := cut_rows (o.sub ts) i an hn dt av' Y
    refine ⟨push c b,fun w => push (p w) (Y w),U,ut.trans ts,du,?_⟩
    intro a ha
    obtain ⟨fr,dim⟩ := h a (ut ha)
    obtain ⟨⟨e,he,ex,ez,ey⟩,de⟩ := u a ha
    refine ⟨?_,by
      change restDim (push (p (x a)) (Y (x a))) ≤ dimQ-(r+1)
      rcases de with h0|h0 <;> omega⟩
    intro j
    cases j using Fin.cases with
    | zero =>
      simp only [push_head,← ex,← ez]
      rw [show p (x e) = y e by rw [ex,ey]]
      exact ⟨reg e (ts he),_,o.cell e (ts he)⟩
    | succ j =>
      simp only [push_tail]
      exact fr j

end
end OrchardRoots.Web

-- PivotResponse
/-
# Two motions in the tangent direction force all the ray quadratics to vanish
-/

namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section

variable {ι : Type} {x z u v : ι → P} {s : ι → ℝ} {p : Mark ℝ} {w : P}

def Reply (x z : ι → P) (p : Mark ℝ) (u : ι → P) : Prop :=
  ∃ w : P, p.2.1*w.1 + p.2.2*w.2 = 0 ∧
    ∀ i, wedge (u i-w) (z i-p.1) = wedge (x i-p.1) w

lemma answer {y : P} (o : Cell x z y s) (i : ι)
    (e : wedge (u i-w) (z i-y) = wedge (x i-y) w) :
    wedge (x i-y) w = s i * wedge (x i-y) (u i) := by
  rw [(o.on i).1,(o.on i).2,wedge_smul',wedge_smul,wedge_swap] at e
  rw [(o.on i).1,wedge_smul,wedge_smul]
  simp only [wedge,Prod.fst_sub,Prod.snd_sub] at e ⊢
  linear_combination (s i-1) * e

lemma vanishes (o : Cell x z p.1 s) (nz : p.2 ≠ 0) (a : Reply x z p u)
    (b : Reply x z p v) (i j : ι) : value (quad x u v i j) p.1 = 0 := by
  obtain ⟨w,hw,h⟩ := a
  obtain ⟨t,ht,g⟩ := b
  have det : wedge w t = 0 := by
    unfold wedge
    by_cases l : p.2.1 = 0
    · have m : p.2.2 ≠ 0 := fun e => nz (Prod.ext l e)
      apply (mul_eq_zero.mp (show p.2.2 * (w.1*t.2-w.2*t.1) = 0 by
        linear_combination w.1 * ht - t.1 * hw)).resolve_left m
    exact (mul_eq_zero.mp (show p.2.1 * (w.1*t.2-w.2*t.1) = 0 by
      linear_combination t.2 * hw - w.2 * ht)).resolve_left l
  rw [quad_eval]
  apply (mul_eq_zero.mp (show s i * s j * wedge (ray x u v p.1 i) (ray x u v p.1 j) = 0 from
    ?_)).resolve_left (mul_ne_zero (o.nz i) (o.nz j))
  calc
    _ = (s i * wedge (x i-p.1) (u i)) * (s j * wedge (x j-p.1) (v j)) -
        (s i * wedge (x i-p.1) (v i)) * (s j * wedge (x j-p.1) (u j)) := by
          unfold ray
          rw [wedge]
          ring
    _ = wedge (x i-p.1) (x j-p.1) * wedge w t := by
      rw [← answer o i (h i),← answer o j (g j),← answer o i (g i),← answer o j (h j)]
      unfold wedge
      ring
    _ = 0 := by rw [det,mul_zero]

lemma silent (o : Cell x z p.1 s) (e : Reply x z p u)
    (i j l : ι) (jl : j ≠ l) (hj : u j = 0) (hl : u l = 0) :
    wedge (x i-p.1) (u i) = 0 := by
  obtain ⟨w,_,h⟩ := e
  have a := syzygy (x i-p.1) (x j-p.1) (x l-p.1) w
  rw [answer o i (h i),answer o j (h j),answer o l (h l),hj,hl] at a
  have z0 (v : P) : wedge v 0 = 0 := by simp [wedge]
  simp only [z0,mul_zero,zero_mul,add_zero] at a
  exact (mul_eq_zero.mp ((mul_eq_zero.mp a).resolve_right (o.sep j l jl))).resolve_left (o.nz i)

lemma no_pair {r : ℕ} {G : Curve} {b : Fin (r+1) → ι → P} {Y : Fin (r+1) → P}
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (fr : Frame G b x Y) (zero : restDim Y = 0) (du : u i = (1,0)) (dv : v i = (0,1))
    (a : ∀ t, Reply x (b t) (mark G (Y t)) u)
    (c : ∀ t, Reply x (b t) (mark G (Y t)) v) : False := by
  have gone (t : ι) : quad x u v i t = 0 := by
    apply conic_zero zero (quad_degree ..)
    intro h
    obtain ⟨reg,_,o⟩ := fr h
    exact vanishes o reg.2 (a h) (c h) i t
  obtain ⟨_,_,o⟩ := fr 0
  obtain ⟨ju,jv⟩ := frozen (o.distinct.ne ij) du dv (gone j)
  obtain ⟨lu,lv⟩ := frozen (o.distinct.ne il) du dv (gone l)
  have h := silent o (a 0) i j l jl ju lu
  have g := silent o (c 0) i j l jl jv lv
  rw [du] at h
  rw [dv] at g
  change wedge (x i-Y 0) _ = _ at h g
  simp only [wedge,mul_zero,mul_one,sub_zero,zero_sub,neg_eq_zero] at h g
  exact o.apart ij (sub_eq_zero.mp (Prod.ext g h))

end
end OrchardRoots.Web

-- FramedRows
/-
# Rows with enough fixed columns and guided pivots satisfy a uniform curve equation
-/

namespace OrchardRoots.Web
open Motion Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type} {r d : ℕ}

lemma represented (p : Pt Limit) :
    ∃ v : Tests → P, sample (fun s => (v s).1) = p.1 ∧ sample (fun s => (v s).2) = p.2 := by
  have rep (a : Limit) : ∃ v, sample v = a := Germ.inductionOn a fun v => ⟨v,rfl⟩
  obtain ⟨v,hv⟩ := rep p.1
  obtain ⟨w,hw⟩ := rep p.2
  exact ⟨fun s => (v s,w s),hv,hw⟩

lemma prove_reply [Finite ι] (x u : Tests → ι → P) (z : ℕ → ι → P) (p : Tests → Mark ℝ)
    (on : ∀ s i, wedge (x s i-(p s).1) (z (cost s) i-(p s).1) = 0)
    (H : Derivation Base Limit Limit) (g : Guided Base (takeMark p))
    (v : ∀ i, (sampled u i).1 = H (sampled x i).1 ∧ (sampled u i).2 = H (sampled x i).2) :
    ∀ᶠ s in along, Reply (x s) (z (cost s)) (p s) (u s) := by
  obtain ⟨w,h,k⟩ := represented (H (takeMark p).1.1,H (takeMark p).1.2)
  have normal : ∀ᶠ s in along, (p s).2.1*(w s).1 + (p s).2.2*(w s).2 = 0 := by
    apply (Germ.coe_eq (g := fun _ => 0)).mp
    change (takeMark p).2.1*sample (fun s => (w s).1) +
      (takeMark p).2.2*sample (fun s => (w s).2) = 0
    rw [h,k]
    exact g.normal H
  have reply : ∀ᶠ s in along, ∀ i, wedge (u s i-w s) (z (cost s) i-(p s).1) =
      wedge (x s i-(p s).1) (w s) := by
    refine eventually_all.mpr fun i => ?_
    let y := (takeMark p).1
    let b := sampled (z ∘ cost) i
    let t : Pt Limit := (sample (fun s => (w s).1),sample (fun s => (w s).2))
    have a : H b.1 = 0 := fixed_sample (fun n => (z n i).1) H
    have c : H b.2 = 0 := fixed_sample (fun n => (z n i).2) H
    have e : wedge (sampled x i-y) (b-y) = 0 := by
      change sample (fun s => wedge (x s i-(p s).1) (z (cost s) i-(p s).1)) = 0
      exact (Germ.coe_eq (g := fun _ => 0)).mpr (Eventually.of_forall fun s => on s i)
    have m := congrArg H e
    apply Germ.coe_eq.mp
    change wedge (sampled u i-t) (b-y) = wedge (sampled x i-y) t
    simp only [wedge,Prod.fst_sub,Prod.snd_sub,map_sub,Derivation.leibniz,
      smul_eq_mul,a,c,map_zero] at m
    simp only [wedge,Prod.fst_sub,Prod.snd_sub,t,(v i).1,(v i).2,h,k]
    change (H (sampled x i).1-H y.1)*(b.2-y.2) - (H (sampled x i).2-H y.2)*(b.1-y.1) =
      ((sampled x i).1-y.1)*H y.2 - ((sampled x i).2-y.2)*H y.1
    linear_combination m
  filter_upwards [normal,reply] with s a b
  exact ⟨w s,a,b⟩

lemma frame_motion [Finite ι] (x : Tests → ι → P) (Y : Tests → Fin r → P)
    (G : ℕ → Curve) (b : ℕ → Fin r → ι → P) (deg : ∀ n, (G n).totalDegree ≤ d)
    (fr : ∀ s, Frame (G (cost s)) (b (cost s)) (x s) (Y s)) (i : ι)
    (ind : AlgebraicIndependent Base (fun j => sample fun s => atPt (x s i) j)) (t : P) :
    ∃ u : Tests → ι → P, ∀ᶠ s in along, u s i = t ∧
      ∀ a, Reply (x s) (b (cost s) a) (mark (G (cost s)) (Y s a)) (u s) := by
  obtain ⟨H,h⟩ := assign ind (fun j => sample fun _ => atPt t j)
  choose v hv using fun j => represented (H (sampled x j).1,H (sampled x j).2)
  let u := fun s i => v i s
  have fst : ∀ᶠ s in along, (u s i).1 = t.1 :=
    (Germ.coe_eq (g := fun _ => t.1)).mp ((hv i).1.trans (h 0))
  have snd : ∀ᶠ s in along, (u s i).2 = t.2 :=
    (Germ.coe_eq (g := fun _ => t.2)).mp ((hv i).2.trans (h 1))
  refine ⟨u,Eventually.and ?_ (eventually_all.mpr ?_)⟩
  · filter_upwards [fst,snd] with s a b
    exact Prod.ext a b
  intro j
  let p := fun s => mark (G (cost s)) (Y s j)
  apply prove_reply x u (fun n => b n j) p _ H _ hv
  · intro s k
    obtain ⟨_,_,o⟩ := fr s j
    exact o.on.col k
  exact guide G deg (p := p) (fun s => ⟨(fr s j).1.1,rfl⟩)

theorem framed_curve [Finite ι] (r d : ℕ) (i j l : ι) (ij : i ≠ j) (il : i ≠ l)
    (jl : j ≠ l) :
    ∃ D : ℕ, ∀ G : Curve, G.totalDegree ≤ d → ∀ b : Fin (r+1) → ι → P,
      ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ D ∧
        ∀ x Y, Frame G b x Y → restDim Y = 0 → value F (x i) = 0 := by
  by_contra! fail
  choose G deg b h using fail
  let S := fun n => {x | ∃ Y, Frame (G n) (b n) x Y ∧ restDim Y = 0}
  have esc (n : ℕ) (F : Curve) (nf : F ≠ 0) (fd : F.totalDegree ≤ n) :
      ∃ x ∈ S n, value F (x i) ≠ 0 := by
    obtain ⟨x,Y,fr,eq,w⟩ := h n F nf fd
    exact ⟨x,⟨Y,fr,eq⟩,w⟩
  obtain ⟨x,hx,g⟩ := generic S (fun x => atPt (x i)) esc
  change ∀ s, ∃ Y, Frame (G (cost s)) (b (cost s)) (x s) Y ∧ restDim Y = 0 at hx
  choose Y fr eq using hx
  obtain ⟨u,hu⟩ := frame_motion x Y G b deg fr i g (1,0)
  obtain ⟨v,hv⟩ := frame_motion x Y G b deg fr i g (0,1)
  obtain ⟨s,⟨a,e⟩,c,f⟩ := (hu.and hv).exists
  exact no_pair i j l ij il jl (fr s) (eq s) a c e f

end
end OrchardRoots.Web

-- Endpoint
/-
# A designated endpoint of a dense family of aligned joins lies on a fixed curve on many records
-/

namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section

theorem endpoint (ι : Type) [Fintype ι] (k C : ℕ)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (hk : 0 < k) (hc : 0 < C) (m : k+3 ≤ Fintype.card ι) :
    ∃ D B K N : ℕ, 0 < B ∧ 0 < K ∧ ∀ {I : Type} {n : ℕ} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ},
      N ≤ n → A.card ≤ n → Capped A k → avoids A n K 3 → Table A S x z y s →
      n^2 ≤ C*S.card → Held S (fun a => x a i) n B D := by
  obtain ⟨d,B,N,bp,either⟩ := endpoint_or_pivot ι k C i j l ij il jl hk hc m
  obtain ⟨D,uniform⟩ := framed_curve dimQ 6 i j l ij il jl
  let R := price B (dimQ+1)
  have rp : 0 < R := price_pos _ bp
  refine ⟨max d D,max B (R*2^D),2*R,N+1,bp.trans_le (le_max_left ..),by omega,?_⟩
  intro I n A S x z y s hn an cap av o mass
  rcases either (by omega : N ≤ n) an cap o mass with h|⟨G,gd,T,ts,dt,reg⟩
  · exact h.enlarge (le_max_left ..) (le_max_left ..)
  obtain ⟨b,Y,U,ut,du,frame⟩ := choose_pivots (o.sub ts) i an (by omega) dt G reg (dimQ+1) av
  obtain ⟨F,nf,fd,van⟩ := uniform G gd b
  have all (a : I) (ha : a ∈ U) : value F (x a i) = 0 := by
    obtain ⟨fr,rank⟩ := frame a ha
    exact van _ _ fr (by omega)
  obtain ⟨H,hd,V,vu,dv,good⟩ := regularize (fun a => x a i) D nf fd all
  refine ⟨H,hd.trans (le_max_right ..),V,vu.trans (ut.trans ts),?_,good⟩
  calc
    _ ≤ R*(2^D*V.card) := du.trans (Nat.mul_le_mul_left _ dv)
    _ = R*2^D*V.card := (mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (le_max_right ..)

end
end OrchardRoots.Web

-- AnchorTable
/-
# Putting the base of a cube in a designated slot of the join table
-/

namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section

open Energy (Aligned Key lineOf transfer slots slot_some slot_none Planar)

variable {A : Finset P} {L : Latin} {k m : ℕ} {F : Finset Key} {S : Finset Triple}

lemma choose_slots (h : F.card = m) :
    ∃ f : Fin (m+1) → Option Key, f 0 = none ∧ Function.Injective f ∧ ∀ i, f i ∈ slots F := by
  obtain ⟨e⟩ : Nonempty (Fin m ↪ ↥F) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h.ge)
  let g := fun i => some (e i).val
  let f := push none g
  refine ⟨f,rfl,?_,?_⟩
  · intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · simp only [f,push_head,push_tail,g,reduceCtorEq] at h
    · simp only [f,push_head,push_tail,g,reduceCtorEq] at h
    simp only [f,push_tail,g,Option.some.injEq] at h
    exact congrArg Fin.succ (e.injective (Subtype.ext h))
  intro i
  cases i using Fin.cases with
  | zero => exact slot_none _
  | succ i => rw [show f i.succ = g i from push_tail ..]; exact slot_some (e i).property

lemma distinct_fan {x y z : P} (a : x ≠ y) (b : z ≠ y)
    (e : line[ℝ,x,y] ≠ line[ℝ,z,y]) : wedge (x-y) (z-y) ≠ 0 := by
  intro h
  have w : wedge (x-z) (y-z) = 0 := by
    simp only [wedge,Prod.fst_sub,Prod.snd_sub] at h ⊢
    linear_combination -h
  obtain ⟨t,ht⟩ := det_line a w
  have hz : z ∈ line[ℝ,x,y] := ht.symm ▸ affine_mem x y t
  exact e (affineSpan_pair_eq_of_mem_of_mem_of_ne hz (right_mem_affineSpan_pair ..) b).symm

lemma aligned_table (h : Planar A k L) (p : Aligned L S F) (n : F.card = m) :
    ∃ (x z : Triple → Fin (m+1) → P) (y : Triple → P) (s : Triple → Fin (m+1) → ℝ),
      Table A S x z y s ∧ ∀ t, x t 0 = t.1 := by
  obtain ⟨f,zero,inj,mem⟩ := choose_slots n
  let row := fun (t : Triple) i => transfer L (f i) t
  let x := fun t i => (row t i).1
  let y := fun (t : Triple) => t.2.1
  let z := fun t i => (row t i).2.2
  have base (t : Triple) : row t 0 = t := by simp only [row,zero,transfer]
  have mid (t : Triple) (ht : t ∈ S) (i : Fin (m+1)) : (row t i).2.1 = y t := by
    unfold row
    cases e : f i with
    | none => rfl
    | some u =>
      have hu : u ∈ F := by simpa [e,slots] using mem i
      exact (L.dest_spec (p.usable _ ht _ hu)).2.2.1.symm
  have data (t : Triple) (ht : t ∈ S) (i : Fin (m+1)) :
      x t i ∈ A ∧ z t i ∈ A ∧ y t ∈ A ∧ x t i ≠ y t ∧ z t i ≠ y t ∧
      y t ∈ line[ℝ,z t i,x t i] := by
    have r : (x t i,y t,z t i) ∈ L.T := by
      rw [← mid t ht i]
      exact p.valid (mem i) ht
    obtain ⟨a,b,c⟩ := valid_all h r
    have d := (h.valid _ r).1
    have neq : z t i ≠ x t i := d.ne (show (2:Fin 3) ≠ 0 by decide)
    have eq : line[ℝ,z t i,x t i] = line[ℝ,x t i,y t] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (h.col _ r) (left_mem_affineSpan_pair ..) neq
    exact ⟨a,c,b,d.ne (show (0:Fin 3) ≠ 1 by decide),d.ne (show (2:Fin 3) ≠ 1 by decide),
      by rw [eq]; exact right_mem_affineSpan_pair ..⟩
  have coef (t : Triple) (ht : t ∈ S) (i : Fin (m+1)) :
      ∃ s : ℝ, s ≠ 0 ∧ 1-s ≠ 0 ∧ x t i-y t = (1-s) • (x t i-z t i) ∧
        z t i-y t = (-s) • (x t i-z t i) := by
    obtain ⟨_,_,_,a,b,c⟩ := data t ht i
    exact coefficient a b c
  choose! s hs using coef
  have both (t : Triple) (ht : t ∈ S) (u : Triple) (hu : u ∈ S) (i : Fin (m+1)) :
      (x t i = x u i ↔ t.1 = u.1) ∧ (z t i = z u i ↔ t.2.2 = u.2.2) := by
    unfold x z row
    cases e : f i with
    | none => exact ⟨Iff.rfl,Iff.rfl⟩
    | some a =>
      have ha : a ∈ F := by simpa [e,slots] using mem i
      obtain ⟨a,_,c⟩ := L.aligned (p.usable _ ht _ ha) (p.usable _ hu _ ha)
      exact ⟨a,c⟩
  refine ⟨x,z,y,s,⟨fun t h i => (data t h i).1,fun t h i => (data t h i).2.1,
    fun t h => (data t h 0).2.2.1,?_,?_,?_,?_,?_⟩,fun t => congrArg Prod.fst (base t)⟩
  · intro t ht
    refine ⟨fun i => (hs _ ht i).2.2,fun i => (hs _ ht i).1,fun i => (hs _ ht i).2.1,?_⟩
    intro i j ij
    apply distinct_fan (data t ht i).2.2.2.1 (data t ht j).2.2.2.1
    intro eq
    apply ij
    apply inj
    apply p.distinct ht (mem i) (mem j)
    change lineOf (row t i) = lineOf (row t j)
    rw [lineOf,lineOf,mid t ht i,mid t ht j]
    exact eq
  · intro t ht u hu i e
    exact funext fun j => (both t ht u hu j).1.mpr ((both t ht u hu i).1.mp e)
  · intro t ht u hu i e
    exact funext fun j => (both t ht u hu j).2.mpr ((both t ht u hu i).2.mp e)
  · intro t ht u hu ex ez
    have a := (both t ht u hu 0).1.mp (congrFun ex 0)
    have b := (both t ht u hu 0).2.mp (congrFun ez 0)
    exact Prod.ext a (Prod.ext (L.xz _ _ _ _ (a ▸ b ▸ (show (t.1,t.2.1,t.2.2) ∈ L.T
      from p.sub ht)) (p.sub hu)) b)
  intro t ht u hu ex ey
  have a := (both t ht u hu 0).1.mp (congrFun ex 0)
  change t.2.1 = u.2.1 at ey
  exact Prod.ext a (Prod.ext ey (L.xy _ _ _ _ (a ▸ ey ▸ (show (t.1,t.2.1,t.2.2) ∈ L.T
    from p.sub ht)) (p.sub hu)))

end
end OrchardRoots.Web

-- RichBases
/-
# All choices come from the specified subset of cubes
-/

namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section

open Energy (Planar Key Aligned choices lineOf)
open LatinTable

def fiberAt (S : Finset Diagram) (t : Triple) := S.filter fun a => a.base = t
def anchorAt (S : Finset Diagram) (t : Triple) := (fiberAt S t).image Diagram.anchor

variable {A : Finset P} {k C : ℕ} {L : Latin} {S : Finset Diagram}

lemma anchored (g : ∀ a ∈ S, Fits L a) (t : Triple) : anchorAt S t ⊆ choices L t := by
  intro u hu
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  obtain ⟨hs,rfl⟩ := mem_filter.mp ha
  have h := g _ hs
  have m {x y z : P} (e : (x,y,z) ∈ L.T) : x ∈ L.A ∧ y ∈ L.B ∧ z ∈ L.C := by
    simpa only [mem_product] using L.sub e
  exact mem_filter.mpr ⟨mem_product.mpr ⟨(m h.near₂).1,mem_product.mpr
    ⟨(m h.far₂).1,(m h.near₃).2.1⟩⟩,a.hit,h.move⟩

lemma anchor_size (g : ∀ a ∈ S, Fits L a) (t : Triple) :
    (anchorAt S t).card = (fiberAt S t).card := by
  apply card_image_of_injOn
  intro a ha b hb e
  obtain ⟨sa,ea⟩ := mem_filter.mp ha
  obtain ⟨sb,eb⟩ := mem_filter.mp hb
  exact (g a sa).reconstruct (g b sb) (ea.trans eb.symm) e

lemma sums_to (g : ∀ a ∈ S, Fits L a) :
    ∑ t ∈ L.T, (anchorAt S t).card = S.card := by
  simp only [anchor_size g,fiberAt]
  exact (card_eq_sum_card_fiberwise (f := Diagram.base) (fun _ h => (g _ h).near₀)).symm

lemma lift_bases {U : Finset Triple} {B : ℕ} (heavy : ∀ t ∈ U, A.card^3 ≤ 2*C*(fiberAt S t).card)
    (mass : A.card^2 ≤ B*U.card) :
    A.card^5 ≤ B*(2*C)*(S.filter fun a => a.base ∈ U).card := by
  have h : U.card*A.card^3 ≤ 2*C*(S.filter fun a => a.base ∈ U).card := by
    rw [← sum_card_fiberwise_eq_card_filter,mul_sum]
    simpa only [sum_const,smul_eq_mul,fiberAt] using sum_le_sum heavy
  calc
    _ = A.card^2 * A.card^3 := by ring
    _ ≤ B*U.card*A.card^3 := Nat.mul_le_mul_right _ mass
    _ = B*(U.card*A.card^3) := mul_assoc ..
    _ ≤ _ := (Nat.mul_le_mul_left _ h).trans_eq (mul_assoc ..).symm

theorem rich_bases (k m C : ℕ) (cp : 0 < C) :
    ∃ E N : ℕ, 0 < E ∧ ∀ {A : Finset P} {L : Latin} {S : Finset Diagram},
      N ≤ A.card → Planar A k L → (∀ a ∈ S, Fits L a) → A.card^5 ≤ C*S.card →
      ∃ (R : Finset Triple) (F : Finset Key), F.card = m ∧ A.card^2 ≤ E*R.card ∧
        Aligned L R F ∧ ∀ t ∈ R, A.card^3 ≤ 2*C*(fiberAt S t).card := by
  let δ := (C:ℝ)⁻¹
  have cp' : 0 < (C:ℝ) := by exact_mod_cast cp
  have dp : 0 < δ := inv_pos.mpr cp'
  obtain ⟨E,ep,lower⟩ := reciprocal_budget (δ/2*(δ/4)^m) (by positivity)
  obtain ⟨N,hn⟩ := exists_nat_ge ((m:ℝ)*k/(δ/4))
  refine ⟨E,N+1,ep,?_⟩
  intro A L S sz h g mass
  have size : (m:ℝ)*k ≤ δ/4*A.card := by
    rw [mul_comm (δ/4)]
    exact (div_le_iff₀ (by positivity)).mp (hn.trans (Nat.cast_le.mpr (by omega)))
  have ht : L.T.card ≤ A.card^2 := by
    rw [sq]
    exact L.size.trans (Nat.mul_le_mul (card_le_card h.rows) (card_le_card h.cols))
  have ha : L.anchors.card ≤ A.card^3 := by
    rw [anchors,card_product,card_product,show A.card^3 = A.card * (A.card * A.card) by ring]
    exact Nat.mul_le_mul (card_le_card h.rows)
      (Nat.mul_le_mul (card_le_card h.rows) (card_le_card h.cols))
  have many : δ * (A.card : ℝ)^5 ≤ ↑(∑ t ∈ L.T, (anchorAt S t).card) := by
    rw [sums_to g]
    exact (inv_mul_le_iff₀ cp').mpr (by exact_mod_cast mass)
  obtain ⟨R,rt,hr,F,hF,good⟩ := Transfer.choose_many L.T L.anchors (anchorAt S)
    lineOf (fun u t => lineOf (L.dest u t)) m A.card k (by omega) dp ht ha
    (fun t _ => (anchored g t).trans (filter_subset ..)) many
    (fun t _ q => (card_le_card (filter_subset_filter _ (anchored g t))).trans (h.collision t q)) size
  refine ⟨R,F,hF,lower _ _ hr,⟨rt,
    fun t ht u hu => (mem_filter.mp (anchored g t ((good t ht).2.1 u hu).1)).2,
    fun t ht u hu => ((good t ht).2.1 u hu).2,fun t ht => (good t ht).2.2⟩,?_⟩
  intro t ht
  have a := (good t ht).1
  rw [anchor_size g,div_mul_eq_mul_div,div_le_iff₀ (by positivity),inv_mul_le_iff₀ cp'] at a
  have e : (A.card : ℝ)^3 ≤ 2*C*(fiberAt S t).card := a.trans_eq (by ring)
  exact_mod_cast e

end
end OrchardRoots.Web

-- HighCubic
/-
# High Reidemeister energy forces a cubic
-/

namespace OrchardRoots.Web
open Motion Finset LatinTable
open scoped Classical
noncomputable section

theorem first_endpoint {k : ℕ} (hk : 0 < k) : First k := by
  intro C cp
  obtain ⟨E,M,ep,bases⟩ := rich_bases k (k+2) C cp
  let i : Fin (k+3) := 0
  let j : Fin (k+3) := ⟨1,by omega⟩
  let l : Fin (k+3) := ⟨2,by omega⟩
  obtain ⟨D,B,K,N,bp,kp,finish⟩ := endpoint (Fin (k+3)) k E i j l
    (fun e => (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val e))
    (fun e => (by decide : (0:ℕ) ≠ 2) (congrArg Fin.val e))
    (fun e => (by decide : (1:ℕ) ≠ 2) (congrArg Fin.val e)) hk ep (by simp)
  refine ⟨D,B*(2*C),K,max M N,by positivity,kp,?_⟩
  intro A L S big planar av g mass
  obtain ⟨R,F,hF,dR,p,rich⟩ := bases ((le_max_left ..).trans big) planar g mass
  obtain ⟨x,z,y,s,o,base⟩ := aligned_table planar p hF
  obtain ⟨G,gd,U,ur,dU,reg⟩ := finish ((le_max_right ..).trans big) le_rfl
    (capped_of_green planar.cap) av o dR
  exact ⟨G,gd,S.filter fun a => a.base ∈ U,filter_subset ..,
    lift_bases (fun _ ht => rich _ (ur ht)) dU,fun a ha => by
      have e := reg a.base (mem_filter.mp ha).2
      change Regular G (x a.base 0) at e
      rw [base] at e
      exact e⟩

lemma energy_le_cubes {X Y Z : Type} (L : LatinTable X Y Z) : L.energy ≤ L.cubes.card := by
  rw [L.cubes_eq_sum]
  have h (q : Rows X) : L.weight q ≤ (L.witnesses q).card := by
    apply card_le_card
    intro b hb
    obtain ⟨hm,_,h₁,h₂⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hm,(mem_filter.mp h₁).2.2,(mem_filter.mp h₂).2.2⟩
  unfold LatinTable.energy
  refine (sum_le_sum_of_subset (filter_subset _ _)).trans (sum_le_sum fun q _ => ?_)
  rw [sq]
  exact Nat.mul_le_mul (h q) ((Nat.sub_le _ _).trans (h q))

theorem high_cubic (k : ℕ) (hk : 0 < k) (δ : ℝ) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (A : Finset P) (L : Latin), N ≤ A.card →
      Energy.Planar A k L → δ*(A.card:ℝ)^5 ≤ L.energy →
      ∃ T ⊆ A, c * A.card ≤ T.card ∧ Green69.OnCubic T := by
  obtain ⟨C,ch⟩ := exists_nat_gt δ⁻¹
  have pos : 0 < (C:ℝ) := (inv_pos.mpr hd).trans ch
  have q : (1:ℝ) ≤ C*δ := by rw [← div_le_iff₀ hd,one_div]; exact ch.le
  obtain ⟨K,N,kp,few⟩ := cubes_sparse (first_endpoint hk) C (by exact_mod_cast pos)
  have kpos : 0 < (K:ℝ) := by exact_mod_cast kp
  refine ⟨(K:ℝ)⁻¹,inv_pos.mpr kpos,N,?_⟩
  intro A L big planar many
  obtain ⟨S,cs,good⟩ := diagrams_of_cubes L
  have ds : (A.card:ℝ)^5 ≤ C*S.card := calc
    _ ≤ C*δ*(A.card:ℝ)^5 := le_mul_of_one_le_left (by positivity) q
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (many.trans (Nat.cast_le.mpr ((energy_le_cubes L).trans cs))) pos.le
  have no : ¬ avoids A A.card K 3 := fun av =>
    (few big planar av good).not_ge (by exact_mod_cast ds)
  unfold avoids at no
  push Not at no
  obtain ⟨F,nf,fd,h⟩ := no
  exact ⟨A.filter fun p => value F p = 0,filter_subset ..,
    (inv_mul_le_iff₀ kpos).mpr (by exact_mod_cast h.le),F,nf,fd,fun _ e => (mem_filter.mp e).2⟩

theorem r5_high : OMA.R_Green69_green_69_R5.H3 := by
  intro k hk γ c₃ c₄ η _ _ _ hη
  obtain ⟨c,hc,N,finish⟩ := high_cubic k (by omega) η hη
  refine ⟨c,hc,N,?_⟩
  intro A X Y Z T hn cap x y z xy xz yz sub _ col f g j
  dsimp only
  intro _ _ energy _
  let L : Latin := ⟨X,Y,Z,T,sub,f,g,j⟩
  refine finish A L hn ⟨cap,x,y,z,xy,xz,yz,col⟩ ?_
  unfold LatinTable.energy weight transitions link rows
  dsimp only [L]
  convert energy using 1
  congr! 20

end
end OrchardRoots.Web

theorem OMA.solution : OMA.R_Green69_green_69_R5.H3 := by
  exact OrchardRoots.Web.r5_high
