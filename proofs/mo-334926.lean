import OMAStatements.S_mo_334926
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Order.Atoms.Finite
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Set Metric Topology Function
open scoped unitInterval

universe u

namespace IntervalCW

open OMA.S_mo_334926

private abbrev Cube (n : ℕ) := closedBall (0 : Fin n → ℝ) 1
private abbrev Boundary (n : ℕ) := sphere (0 : Fin n → ℝ) 1

/-- A closed cube is a continuous image of the unit interval. -/
private theorem cube_curve (n : ℕ) : ∃ f : C(I, Cube n), Surjective f := by
  let : CompactSpace (Cube n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : Nonempty (Cube n) := ⟨⟨0, by simp⟩⟩
  obtain ⟨g, hg, hsurj⟩ := exists_nat_bool_continuous_surjective_of_compact (Cube n)
  let g' : C(cantorSet, Cube n) :=
    ⟨g ∘ cantorSetHomeomorphNatToBool, hg.comp (Homeomorph.continuous _)⟩
  have hg' : Surjective g' := hsurj.comp (Homeomorph.surjective _)
  let : TietzeExtension (Cube n) := Metric.instTietzeExtensionClosedBall ℝ _ zero_lt_one
  obtain ⟨ext, hext⟩ := g'.exists_restrict_eq isClosed_cantorSet
  refine ⟨ext.restrict I, fun y ↦ ?_⟩
  obtain ⟨t, ht⟩ := hg' y
  refine ⟨⟨t, cantorSet_subset_unitInterval t.2⟩, ?_⟩
  change ext t = y
  exact (DFunLike.congr_fun hext t).trans ht

/-- A finite collection of curves with images in a path-connected set can be traversed
by a single based loop in that set. -/
private theorem finite_curve_union {X : Type*} [TopologicalSpace X] {ι : Type*} [Finite ι]
    {S : Set X} (hS : IsPathConnected S) (p : S) (curves : ι → C(I, X))
    (hcurves : ∀ j, range (curves j) ⊆ S) (hunion : S = ⋃ j, range (curves j)) :
    ∃ curve : C(I, X), range curve = S := by
  classical
  let := Fintype.ofFinite ι
  have pathFor (j : ι) : ∃ γ : Path (p : X) p, range γ ⊆ S ∧
      range (curves j) ⊆ range γ := by
    obtain ⟨a, ha⟩ := hS.joinedIn p p.2 (curves j 0) (hcurves j (mem_range_self _))
    obtain ⟨b, hb⟩ := hS.joinedIn (curves j 1) (hcurves j (mem_range_self _)) p p.2
    let c : Path (curves j 0) (curves j 1) :=
      ⟨curves j, rfl, rfl⟩
    refine ⟨(a.trans c).trans b, ?_, ?_⟩
    · rw [Path.trans_range, Path.trans_range, union_subset_iff, union_subset_iff]
      exact ⟨⟨range_subset_iff.mpr ha, hcurves j⟩, range_subset_iff.mpr hb⟩
    · rw [Path.trans_range, Path.trans_range]
      exact subset_union_right.trans subset_union_left
  have accumulated (T : Finset ι) : ∃ γ : Path (p : X) p, range γ ⊆ S ∧
      ∀ j ∈ T, range (curves j) ⊆ range γ := by
    induction T using Finset.induction_on with
    | empty => exact ⟨Path.refl (p : X), by rintro _ ⟨_, rfl⟩; exact p.2, by simp⟩
    | @insert j T hj ih =>
      obtain ⟨γ, hγ, hT⟩ := ih
      obtain ⟨δ, hδ, hjδ⟩ := pathFor j
      refine ⟨γ.trans δ, ?_, ?_⟩
      · rw [Path.trans_range]
        exact union_subset hγ hδ
      · intro k hk
        rw [Path.trans_range]
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact hjδ.trans subset_union_right
        · exact (hT k hk).trans subset_union_left
  obtain ⟨γ, hγ, hcover⟩ := accumulated Finset.univ
  refine ⟨γ.toContinuousMap, hγ.antisymm ?_⟩
  intro x hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hunion ▸ hx)
  exact hcover j (Finset.mem_univ _) hj

private theorem sphere_curve (n : ℕ) (hn : 2 ≤ n) :
    ∃ projection : C(Boundary n, I), Surjective projection := by
  classical
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i, j] at this
  let t (x : Boundary n) : ℝ := (x.1 j + 1) / 2
  have ht (x : Boundary n) : t x ∈ I := by
    have hnorm : ‖x.1‖ = 1 := (dist_zero_right _).symm.trans (Metric.mem_sphere.mp x.2)
    have habs : |x.1 j| ≤ 1 := by simpa [hnorm, Real.norm_eq_abs] using norm_le_pi_norm x.1 j
    obtain ⟨lo, hi⟩ := abs_le.mp habs
    exact ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  refine ⟨⟨fun x ↦ ⟨t x, ht x⟩, ?_⟩, ?_⟩
  · apply Continuous.subtype_mk
    exact (((continuous_apply j).comp continuous_subtype_val).add continuous_const).div_const 2
  · intro y
    let x (k : Fin n) : ℝ := if k = i then 1 else if k = j then 2 * y.1 - 1 else 0
    have hx : ‖x‖ = 1 := by
      apply le_antisymm
      · rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro k
        by_cases hki : k = i
        · simp [x, hki]
        by_cases hkj : k = j
        · have h := y.2
          change 0 ≤ y.1 ∧ y.1 ≤ 1 at h
          simp [x, hkj, hij.symm, Real.norm_eq_abs, abs_le]
          constructor <;> linarith [h.1, h.2]
        · simp [x, hki, hkj]
      · simpa [x] using norm_le_pi_norm x i
    refine ⟨⟨x, by simpa [mem_sphere, dist_zero_right] using hx⟩, Subtype.ext ?_⟩
    change (x j + 1) / 2 = y.1
    simp [x, hij.symm]


variable {V : Type u} [Lattice V] (D : FaceData V)

private abbrev Ambient := (f : D.faces) → ℝ × (Fin (D.dim f) → ℝ)

private noncomputable def vertexPoint (v : V) : Ambient D := by
  classical
  exact fun f ↦ (if (f : Set V) = {v} then 1 else 0, 0)

private def vertexFace (v : V) : D.faces := ⟨{v}, D.vertex v⟩

private theorem face_nonempty (f : D.faces) : (f : Set V).Nonempty := by
  obtain ⟨a, b, hab, h⟩ := D.interval f
  exact ⟨a, h ▸ ⟨le_rfl, hab⟩⟩

private theorem vertex_proper {f : D.faces} (h : D.dim f ≠ 0)
    {v : V} (hv : v ∈ (f : Set V)) : vertexFace D v < f := by
  have hle : vertexFace D v ≤ f := singleton_subset_iff.mpr hv
  refine lt_of_le_of_ne hle ?_
  intro e
  apply h ((D.vertex_dim f).mpr ⟨v, ?_⟩)
  rw [← e]
  rfl

private abbrev radialCoordinates {n : ℕ} (x : Fin n → ℝ) : ℝ × (Fin n → ℝ) :=
  (1 - ‖x‖, (1 - ‖x‖) • x)

private structure Cell (f : D.faces) where
  chart : C(Cube (D.dim f), Ambient D)
  coordinates : ∀ x, chart x f = radialCoordinates x.1
  vanishes : ∀ x g, ¬g ≤ f → chart x g = 0
  contains_vertices : ∀ v ∈ (f : Set V), vertexPoint D v ∈ range chart

private def Boundary.inCube {n : ℕ} (x : Boundary n) : Cube n :=
  ⟨x, sphere_subset_closedBall x.2⟩

private abbrev Previous (f : D.faces) := ∀ g : D.faces, g < f → Cell D g

private def lowerUnion (f : D.faces) (old : Previous D f) : Set (Ambient D) :=
  ⋃ g : {g : D.faces // g < f}, range (old g.1 g.2).chart

private theorem chart_pathConnected {f : D.faces} (c : Cell D f) :
    IsPathConnected (range c.chart) := by
  have hp : IsPathConnected (Cube (D.dim f)) :=
    (convex_closedBall _ _).isPathConnected ⟨0, by simp⟩
  let : PathConnectedSpace (Cube (D.dim f)) := isPathConnected_iff_pathConnectedSpace.mp hp
  exact isPathConnected_range c.chart.continuous

private theorem lower_pathConnected [Finite V] {f : D.faces} (hd : 2 ≤ D.dim f)
    (old : Previous D f) : IsPathConnected (lowerUnion D f old) := by
  let S := lowerUnion D f old
  obtain ⟨a, b, hab, hinterval⟩ := D.interval f
  have ha : a ∈ (f : Set V) := hinterval ▸ ⟨le_rfl, hab⟩
  have vertex_mem (v : V) (hv : v ∈ (f : Set V)) : vertexPoint D v ∈ S := by
    let h := vertex_proper D (by omega) hv
    exact mem_iUnion.mpr ⟨⟨vertexFace D v, h⟩, (old _ h).contains_vertices v (by simp [vertexFace])⟩
  have joinAlongEdge (v w : V) (hv : v ∈ (f : Set V)) (hw : w ∈ (f : Set V))
      (hc : v ⋖ w) : JoinedIn S (vertexPoint D v) (vertexPoint D w) := by
    let e : D.faces := ⟨Icc v w, D.edge v w hc⟩
    have hle : e ≤ f := by
      change Icc v w ⊆ (f : Set V)
      rw [hc.Icc_eq, insert_subset_iff, singleton_subset_iff]
      exact ⟨hv, hw⟩
    have he_dim : D.dim e = 1 := (D.edge_dim e).mpr ⟨v, w, hc, rfl⟩
    have hlt : e < f := lt_of_le_of_ne hle (fun h ↦ by subst f; omega)
    let c := old e hlt
    have hv' : vertexPoint D v ∈ range c.chart := c.contains_vertices v ⟨le_rfl, hc.le⟩
    have hw' : vertexPoint D w ∈ range c.chart := c.contains_vertices w ⟨hc.le, le_rfl⟩
    exact ((chart_pathConnected D c).joinedIn _ hv' _ hw').mono (subset_iUnion (fun j : {j : D.faces // j < f} ↦ range (old j.1 j.2).chart) ⟨e, hlt⟩)
  have joinVertex (v : V) : v ∈ (f : Set V) → JoinedIn S (vertexPoint D a) (vertexPoint D v) := by
    induction v using (Finite.wellFounded_of_trans_of_irrefl (α := V) (· < ·)).induction with
    | h v ih =>
      intro hv
      have hvab : v ∈ Icc a b := hinterval ▸ hv
      rcases eq_or_lt_of_le hvab.1 with h | h
      · subst v
        exact JoinedIn.refl (vertex_mem a ha)
      · obtain ⟨w, haw, hwv⟩ := exists_le_covBy_of_lt h
        have hw : w ∈ (f : Set V) := hinterval ▸ ⟨haw, hwv.le.trans hvab.2⟩
        exact (ih w hwv.lt hw).trans (joinAlongEdge w v hw hv hwv)
  refine ⟨vertexPoint D a, vertex_mem a ha, ?_⟩
  intro x hx
  obtain ⟨⟨g, hgf⟩, hxg⟩ := mem_iUnion.mp hx
  obtain ⟨v, hvg⟩ := face_nonempty D g
  let c := old g hgf
  have hcv := c.contains_vertices v hvg
  exact (joinVertex v (le_of_lt hgf hvg)).trans
    (((chart_pathConnected D c).joinedIn _ hcv _ hxg).mono (subset_iUnion (fun j : {j : D.faces // j < f} ↦ range (old j.1 j.2).chart) ⟨g, hgf⟩))

private theorem singleton_range {v : V} {f : D.faces} (hf : (f : Set V) = {v})
    (c : Cell D f) : range c.chart = {vertexPoint D v} := by
  have hdim := (D.vertex_dim f).mpr ⟨v, hf⟩
  have : Subsingleton (Cube (D.dim f)) := by rw [hdim]; infer_instance
  obtain ⟨x, hx⟩ := c.contains_vertices v (by simp [hf])
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    rw [Subsingleton.elim z x, hx]
    exact mem_singleton _
  · rintro rfl
    exact ⟨x, hx⟩

private theorem edge_attachment {f : D.faces} (hd : D.dim f = 1)
    (old : Previous D f) :
    ∃ a : C(Boundary (D.dim f), Ambient D), range a = lowerUnion D f old := by
  classical
  obtain ⟨v, w, hvw, hface⟩ := (D.edge_dim f).mp hd
  have hv : v ∈ (f : Set V) := hface ▸ ⟨le_rfl, hvw.le⟩
  have hw : w ∈ (f : Set V) := hface ▸ ⟨hvw.le, le_rfl⟩
  have hdim : D.dim f ≠ 0 := by omega
  have hunion : lowerUnion D f old = {vertexPoint D v, vertexPoint D w} := by
    apply Subset.antisymm
    · rintro x hx
      obtain ⟨⟨g, hg⟩, hx⟩ := mem_iUnion.mp hx
      have h0 : D.dim g = 0 := by have := D.dim_lt hg; omega
      obtain ⟨z, hz⟩ := (D.vertex_dim g).mp h0
      have hzf : z ∈ (f : Set V) := le_of_lt hg (by simp [hz])
      rw [hface, hvw.Icc_eq, mem_insert_iff, mem_singleton_iff] at hzf
      rw [singleton_range D hz (old _ hg), mem_singleton_iff] at hx
      rcases hzf with rfl | rfl <;> simp [hx]
    · intro x hx
      rcases (show x = vertexPoint D v ∨ x = vertexPoint D w by simpa using hx) with rfl | rfl
      · let h := vertex_proper D hdim hv
        exact mem_iUnion.mpr ⟨⟨vertexFace D v, h⟩, (old _ h).contains_vertices v (by simp [vertexFace])⟩
      · let h := vertex_proper D hdim hw
        exact mem_iUnion.mpr ⟨⟨vertexFace D w, h⟩, (old _ h).contains_vertices w (by simp [vertexFace])⟩
  let k : Fin (D.dim f) := ⟨0, by omega⟩
  have hk (i : Fin (D.dim f)) : i = k := Fin.ext (by have := i.2; dsimp [k]; omega)
  let A (x : Boundary (D.dim f)) : Ambient D :=
    ((1 - x.1 k) / 2) • vertexPoint D v + ((1 + x.1 k) / 2) • vertexPoint D w
  have hc : Continuous (fun x : Boundary (D.dim f) ↦ x.1 k) :=
    (continuous_apply k).comp continuous_subtype_val
  have hA : Continuous A :=
    ((continuous_const.sub hc).div_const 2 |>.smul continuous_const).add
      ((continuous_const.add hc).div_const 2 |>.smul continuous_const)
  refine ⟨⟨A, hA⟩, ?_⟩
  rw [hunion]
  have values (x : Boundary (D.dim f)) : x.1 k = -1 ∨ x.1 k = 1 := by
    have hnorm : ‖x.1‖ = 1 := (dist_zero_right _).symm.trans (Metric.mem_sphere.mp x.2)
    have h : ‖x.1 k‖ = ‖x.1‖ := le_antisymm (norm_le_pi_norm _ _) <|
      (pi_norm_le_iff_of_nonneg (norm_nonneg (x.1 k))).mpr (fun i ↦ by simp [hk i])
    rw [hnorm, Real.norm_eq_abs, abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at h
    exact h.symm
  have const_mem (r : ℝ) (hr : ‖r‖ = 1) : (fun _ : Fin (D.dim f) ↦ r) ∈ Boundary (D.dim f) := by
    rw [mem_sphere, dist_zero_right]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (by simp [hr]))
      (hr ▸ norm_le_pi_norm (fun _ : Fin (D.dim f) ↦ r) k)
  apply Subset.antisymm
  · rintro y ⟨x, rfl⟩
    change A x ∈ _
    rcases values x with h | h <;> simp [A, h]
  · intro y hy
    rcases (show y = vertexPoint D v ∨ y = vertexPoint D w by simpa using hy) with rfl | rfl
    · exact ⟨⟨fun _ ↦ -1, const_mem _ (by norm_num)⟩, by change A _ = _; norm_num [A]⟩
    · exact ⟨⟨fun _ ↦ 1, const_mem _ (by norm_num)⟩, by change A _ = _; norm_num [A]⟩


private theorem attachment [Finite V] (f : D.faces) (old : Previous D f) :
    ∃ a : C(Boundary (D.dim f), Ambient D), range a = lowerUnion D f old := by
  by_cases h0 : D.dim f = 0
  · let : IsEmpty {g : D.faces // g < f} :=
      ⟨fun g ↦ by have := D.dim_lt g.2; omega⟩
    let : IsEmpty (Boundary (D.dim f)) := by
      rw [h0]
      refine ⟨fun x ↦ ?_⟩
      have hx : ‖x.1‖ = 1 := (dist_zero_right _).symm.trans (Metric.mem_sphere.mp x.2)
      have hz : x.1 = 0 := Subsingleton.elim _ _
      rw [hz, norm_zero] at hx
      exact zero_ne_one hx
    refine ⟨ContinuousMap.const _ 0, ?_⟩
    ext y
    constructor
    · rintro ⟨z, _⟩
      exact isEmptyElim z
    · intro hy
      obtain ⟨g, _⟩ := mem_iUnion.mp hy
      exact isEmptyElim g
  by_cases h1 : D.dim f = 1
  · exact edge_attachment D h1 old
  have h₂ : 2 ≤ D.dim f := by omega
  have hS := lower_pathConnected D h₂ old
  choose maps hmaps using cube_curve
  obtain ⟨curve, hcurve⟩ := finite_curve_union hS
    (⟨_, hS.nonempty.choose_spec⟩ : lowerUnion D f old)
    (fun g : {g : D.faces // g < f} ↦ (old g.1 g.2).chart.comp (maps (D.dim g.1)))
    (fun g ↦ by
      rw [ContinuousMap.coe_comp, (hmaps _).range_comp]
      exact subset_iUnion (fun j : {j : D.faces // j < f} ↦ range (old j.1 j.2).chart) g)
    (by simp only [lowerUnion, ContinuousMap.coe_comp, (hmaps _).range_comp])
  obtain ⟨project, hproject⟩ := sphere_curve (D.dim f) h₂
  exact ⟨curve.comp project, by rw [ContinuousMap.coe_comp, hproject.range_comp, hcurve]⟩

private theorem lower_vanishes {f : D.faces} (old : Previous D f) {x : Ambient D}
    (hx : x ∈ lowerUnion D f old) (g : D.faces) (hg : ¬g < f) : x g = 0 := by
  obtain ⟨⟨j, hj⟩, t, rfl⟩ := mem_iUnion.mp hx
  exact (old j hj).vanishes t g (fun h ↦ hg (lt_of_le_of_lt h hj))

/-- Extend each attaching map into the ambient product. The cell's own coordinate
vanishes on the sphere and records its position throughout the interior. -/
private theorem extendCell [Finite V] (f : D.faces) (old : Previous D f) :
    ∃ c : Cell D f, range (c.chart ∘ Boundary.inCube) = lowerUnion D f old := by
  classical
  obtain ⟨a, ha⟩ := attachment D f old
  have : TietzeExtension (Ambient D) := by
    change TietzeExtension ((f : D.faces) → ℝ × (Fin (D.dim f) → ℝ))
    infer_instance
  obtain ⟨ext, hext⟩ := a.exists_restrict_eq isClosed_sphere
  let F (x : Cube (D.dim f)) (g : D.faces) : ℝ × (Fin (D.dim g) → ℝ) :=
    if h : f = g then h ▸ radialCoordinates x.1
    else if g < f then ext x.1 g else 0
  have Ff (x : Cube (D.dim f)) : F x f = radialCoordinates x.1 := by simp [F]
  have Fvanish (x : Cube (D.dim f)) (g : D.faces) (hg : ¬g ≤ f) : F x g = 0 := by
    have h : f ≠ g := fun h ↦ hg (h ▸ le_rfl)
    have hlt : ¬g < f := fun hlt ↦ hg (le_of_lt hlt)
    simp [F, h, hlt]
  have Fcontinuous : Continuous F := by
    apply continuous_pi
    intro g
    by_cases h : f = g
    · subst g
      simp only [Ff]
      dsimp [radialCoordinates]
      fun_prop
    · by_cases hg : g < f
      · simpa only [F, dif_neg h, if_pos hg, Function.comp_def] using
          (continuous_apply g).comp (ext.continuous.comp continuous_subtype_val)
      · simp only [F, dif_neg h, if_neg hg]
        exact continuous_const
  have Fboundary (x : Boundary (D.dim f)) : F (Boundary.inCube x) = a x := by
    have ha' : ext (x : Fin (D.dim f) → ℝ) = a x := DFunLike.congr_fun hext x
    have hx : ‖x.1‖ = 1 := (dist_zero_right _).symm.trans (Metric.mem_sphere.mp x.2)
    have hvan g (hg : ¬g < f) : a x g = 0 :=
      lower_vanishes D old (ha ▸ mem_range_self x) g hg
    funext g
    by_cases heq : f = g
    · subst g
      rw [Ff, hvan f (lt_irrefl f)]
      simp [radialCoordinates, Boundary.inCube, hx]
    · by_cases hlt : g < f
      · simp [F, heq, hlt, Boundary.inCube, ha']
      · simp [F, heq, hlt, hvan g hlt]
  have hverts (v) (hv : v ∈ (f : Set V)) : vertexPoint D v ∈ range F := by
    by_cases h0 : D.dim f = 0
    · obtain ⟨w, hw⟩ := (D.vertex_dim f).mp h0
      have : v = w := by simpa [hw] using hv
      subst w
      refine ⟨⟨0, by simp⟩, ?_⟩
      funext g
      by_cases heq : f = g
      · subst g
        simp [Ff, vertexPoint, radialCoordinates, hw]
      · have hlt : ¬g < f := fun hg ↦ by have := D.dim_lt hg; omega
        have hneq : (g : Set V) ≠ {v} := fun hg ↦ heq (Subtype.ext (hw.trans hg.symm))
        simp [F, heq, hlt, vertexPoint, hneq, Prod.zero_eq_mk]
  -- A positive-dimensional cell contains each of its vertices in its attaching image.
    · let h := vertex_proper D h0 hv
      have hv' : vertexPoint D v ∈ lowerUnion D f old :=
        mem_iUnion.mpr ⟨⟨vertexFace D v, h⟩, (old _ h).contains_vertices v (by simp [vertexFace])⟩
      obtain ⟨x, hx⟩ := ha.symm ▸ hv'
      exact ⟨Boundary.inCube x, (Fboundary x).trans hx⟩
  refine ⟨⟨⟨F, Fcontinuous⟩, Ff, Fvanish, hverts⟩, ?_⟩
  exact (congrArg range (funext Fboundary)).trans ha

private noncomputable def allCells [Finite V] (f : D.faces) : Cell D f :=
  (InvImage.wf D.dim Nat.lt_wfRel.wf).fix
    (fun f recurse ↦ (extendCell D f (fun g h ↦ recurse g (D.dim_lt h))).choose) f

private theorem allCells_boundary [Finite V] (f : D.faces) :
    range ((allCells D f).chart ∘ Boundary.inCube) =
      lowerUnion D f (fun g _ ↦ allCells D g) := by
  conv_lhs => unfold allCells; rw [WellFounded.fix_eq]
  exact (extendCell D f (fun g _ ↦ allCells D g)).choose_spec

private noncomputable def characteristic {f : D.faces} (c : Cell D f) :
    (Fin (D.dim f) → ℝ) → Ambient D := by
  classical
  exact fun x ↦ if h : x ∈ Cube (D.dim f) then c.chart ⟨x, h⟩ else 0

private noncomputable def inverseChart (f : D.faces) (y : Ambient D) : Fin (D.dim f) → ℝ :=
  (y f).1⁻¹ • (y f).2

private theorem characteristic_apply {f : D.faces} (c : Cell D f)
    (x : Cube (D.dim f)) : characteristic D c x.1 = c.chart x := by
  simp [characteristic, x.2]

private theorem inverseChart_apply {f : D.faces} (c : Cell D f)
    {x : Fin (D.dim f) → ℝ} (hx : x ∈ ball 0 1) :
    inverseChart D f (characteristic D c x) = x := by
  have h : 1 - ‖x‖ ≠ 0 := by
    rw [mem_ball, dist_zero_right] at hx
    exact ne_of_gt (sub_pos.mpr hx)
  rw [characteristic_apply D c (⟨x, ball_subset_closedBall hx⟩ : Cube (D.dim f))]
  simp [inverseChart, c.coordinates, radialCoordinates, h]

private noncomputable def cellMap {f : D.faces} (c : Cell D f) :
    PartialEquiv (Fin (D.dim f) → ℝ) (Ambient D) where
  toFun := characteristic D c
  invFun := inverseChart D f
  source := ball 0 1
  target := characteristic D c '' ball 0 1
  map_source' := fun _ hx ↦ mem_image_of_mem _ hx
  map_target' := by rintro _ ⟨x, hx, rfl⟩; rwa [inverseChart_apply D c hx]
  left_inv' := fun _ hx ↦ inverseChart_apply D c hx
  right_inv' := by rintro _ ⟨x, hx, rfl⟩; rw [inverseChart_apply D c hx]

private theorem cellMap_continuousOn {f : D.faces} (c : Cell D f) :
    ContinuousOn (cellMap D c) (Cube (D.dim f)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun x : Cube (D.dim f) ↦ characteristic D c x.1)
  simpa only [characteristic_apply D c] using c.chart.continuous

private theorem cellMap_inverse_continuousOn {f : D.faces} (c : Cell D f) :
    ContinuousOn (cellMap D c).symm (cellMap D c).target := by
  change ContinuousOn (inverseChart D f) (characteristic D c '' ball 0 1)
  have h₁ : Continuous (fun y : Ambient D ↦ (y f).1) := continuous_fst.comp (continuous_apply f)
  have h₂ : Continuous (fun y : Ambient D ↦ (y f).2) := continuous_snd.comp (continuous_apply f)
  refine (h₁.continuousOn.inv₀ ?_).smul h₂.continuousOn
  rintro _ ⟨x, hx, rfl⟩
  rw [characteristic_apply D c (⟨x, ball_subset_closedBall hx⟩ : Cube (D.dim f)),
    c.coordinates]
  rw [mem_ball, dist_zero_right] at hx
  exact ne_of_gt (sub_pos.mpr hx)

private theorem cellMap_closed {f : D.faces} (c : Cell D f) :
    cellMap D c '' Cube (D.dim f) = range c.chart := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, (characteristic_apply D c ⟨x, hx⟩).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, x.2, characteristic_apply D c x⟩

private theorem cellMap_boundary {f : D.faces} (c : Cell D f) :
    cellMap D c '' Boundary (D.dim f) = range (c.chart ∘ Boundary.inCube) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, (characteristic_apply D c (Boundary.inCube ⟨x, hx⟩)).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, x.2, characteristic_apply D c (Boundary.inCube x)⟩

private theorem cellMap_disjoint {f g : D.faces} (hf : f ≠ g) (c : Cell D f) (d : Cell D g) :
    Disjoint (cellMap D c '' ball 0 1) (cellMap D d '' ball 0 1) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
  let x' : Cube (D.dim f) := ⟨x, ball_subset_closedBall hx⟩
  let y' : Cube (D.dim g) := ⟨y, ball_subset_closedBall hy⟩
  change characteristic D d y'.1 = characteristic D c x'.1 at heq
  rw [characteristic_apply D d, characteristic_apply D c] at heq
  rw [mem_ball, dist_zero_right] at hx hy
  have hfg : f ≤ g := by
    by_contra h
    have h' := congrArg (fun z : Ambient D ↦ (z f).1) heq
    change (d.chart y' f).1 = (c.chart x' f).1 at h'
    rw [d.vanishes _ _ h, c.coordinates] at h'
    change (0 : ℝ) = 1 - ‖x‖ at h'
    linarith
  have hgf : g ≤ f := by
    by_contra h
    have h' := congrArg (fun z : Ambient D ↦ (z g).1) heq.symm
    change (c.chart x' g).1 = (d.chart y' g).1 at h'
    rw [c.vanishes _ _ h, d.coordinates] at h'
    change (0 : ℝ) = 1 - ‖y‖ at h'
    linarith
  exact hf (le_antisymm hfg hgf)

private abbrev Label (n : ℕ) := {f : D.faces // D.dim f = n}

private noncomputable def labeledMap [Finite V] (n : ℕ) (i : Label D n) :
    PartialEquiv (Fin n → ℝ) (Ambient D) :=
  i.2 ▸ cellMap D (allCells D i.1)

private theorem labeledMap_eq [Finite V] (f : D.faces) :
    labeledMap D (D.dim f) ⟨f, rfl⟩ = cellMap D (allCells D f) := rfl

private theorem ordinary [Finite V] : HasRealization D false := by
  classical
  let chart := labeledMap D
  let C : Set (Ambient D) := ⋃ (n : ℕ) (i : Label D n), chart n i '' closedBall 0 1
  have union_faces {A : Set (Ambient D)} :
      (⋃ (n : ℕ) (i : Label D n), A ∩ chart n i '' closedBall 0 1) =
      ⋃ f : D.faces, A ∩ range (allCells D f).chart := by
    ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨n, ⟨f, h⟩, hy⟩
      subst n
      exact ⟨f, by simpa only [chart, labeledMap_eq, cellMap_closed] using hy⟩
    · rintro ⟨f, hy⟩
      exact ⟨D.dim f, ⟨f, rfl⟩,
        by simpa only [chart, labeledMap_eq, cellMap_closed] using hy⟩
  let cw : CWComplex C := {
    cell := Label D
    map := chart
    source_eq := by rintro n ⟨f, h⟩; subst n; rfl
    continuousOn := by rintro n ⟨f, h⟩; subst n; exact cellMap_continuousOn D _
    continuousOn_symm := by rintro n ⟨f, h⟩; subst n; exact cellMap_inverse_continuousOn D _
    pairwiseDisjoint' := by
      rintro ⟨n, f, hf⟩ _ ⟨m, g, hg⟩ _ hne
      subst n m
      refine cellMap_disjoint D (fun h ↦ ?_) _ _
      change f = g at h
      subst g
      exact hne rfl
    mapsTo' := by
      have (n : ℕ) : Fintype (Label D n) := Fintype.ofFinite _
      rintro n ⟨f, hf⟩
      subst n
      refine ⟨fun _ ↦ Finset.univ, ?_⟩
      intro x hx
      have himage : chart (D.dim f) ⟨f, rfl⟩ x ∈
          cellMap D (allCells D f) '' Boundary (D.dim f) := ⟨x, hx, rfl⟩
      rw [cellMap_boundary, allCells_boundary] at himage
      obtain ⟨⟨g, hg⟩, hpoint⟩ := mem_iUnion.mp himage
      exact mem_iUnion.mpr ⟨D.dim g, mem_iUnion.mpr ⟨D.dim_lt hg, mem_iUnion.mpr
        ⟨⟨g, rfl⟩, mem_iUnion.mpr ⟨Finset.mem_univ _, by
          simpa only [chart, labeledMap_eq, cellMap_closed] using hpoint⟩⟩⟩⟩
    closed' := by
      intro A hAC hclosed
      have hA : A = ⋃ f : D.faces, A ∩ range (allCells D f).chart := by
        rw [← union_faces]
        ext x
        simp only [mem_iUnion, mem_inter_iff]
        constructor
        · intro hx
          obtain ⟨n, hn⟩ := mem_iUnion.mp (hAC hx)
          obtain ⟨i, hi⟩ := mem_iUnion.mp hn
          exact ⟨n, i, hx, hi⟩
        · rintro ⟨n, i, hx, hi⟩
          exact hx
      rw [hA]
      exact isClosed_iUnion_of_finite fun f ↦ by
        simpa only [chart, labeledMap_eq, cellMap_closed] using hclosed (D.dim f) ⟨f, rfl⟩
    union' := rfl }
  refine ⟨Ambient D, inferInstance, inferInstance, C, cw, ⟨fun n ↦ Equiv.refl (Label D n), ?_, ?_⟩⟩
  · intro f
    change cellMap D (allCells D f) '' Boundary (D.dim f) =
      ⋃ g : {g : D.faces // g < f}, cellMap D (allCells D g.1) '' Cube (D.dim g.1)
    simp only [cellMap_boundary, allCells_boundary, lowerUnion, cellMap_closed]
  · simp


/-- A unit sphere remains preconnected after one point is removed. Normalize the
segments from the remaining points to the antipode of the removed point. -/
private theorem punctured_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} (hp : ‖p‖ = 1) :
    IsPreconnected (sphere (0 : E) 1 \ {p}) := by
  have hp0 : p ≠ 0 := by intro e; simp [e] at hp
  have hneg : -p ∈ sphere (0 : E) 1 \ {p} := by
    refine ⟨by simp [hp], ?_⟩
    intro h
    change -p = p at h
    have h' : (-(1 : ℝ)) • p = (1 : ℝ) • p := by simpa using h
    have hh := (smul_left_injective ℝ hp0) h'
    norm_num at hh
  apply IsConnected.isPreconnected
  apply IsPathConnected.isConnected
  refine ⟨-p, hneg, ?_⟩
  rintro x ⟨hx, hxp⟩
  have hx1 : ‖x‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hx
  let v (t : I) : E := (1 - t.1) • x - t.1 • p
  have ray (t : I) (r : ℝ) (hr : 0 ≤ r) : v t ≠ r • p := by
    intro h
    have ht := t.2
    change 0 ≤ t.1 ∧ t.1 ≤ 1 at ht
    have eq : (1 - t.1) • x = (r + t.1) • p := by
      rw [add_smul]
      exact sub_eq_iff_eq_add.mp h
    have norms := congrArg norm eq
    simp only [norm_smul, Real.norm_eq_abs, hx1, hp, mul_one,
      abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg (add_nonneg hr ht.1)] at norms
    have hc : 1 - t.1 ≠ 0 := by linarith [ht.1, ht.2]
    rw [← norms] at eq
    have he : x = p := by
      simpa [smul_smul, hc] using congrArg (fun z : E ↦ (1 - t.1)⁻¹ • z) eq
    exact hxp he
  have v_ne (t : I) : v t ≠ 0 := by simpa using ray t 0 le_rfl
  let g (t : I) : E := ‖v t‖⁻¹ • v t
  have hg : Continuous g := by
    have hv : Continuous v := by dsimp [v]; fun_prop
    exact (hv.norm.inv₀ fun t ↦ norm_ne_zero_iff.mpr (v_ne t)).smul hv
  let γ : Path x (-p) :=
    ⟨⟨g, hg⟩, by change g 0 = x; simp [g, v, hx1], by change g 1 = -p; simp [g, v, hp]⟩
  apply JoinedIn.symm
  refine ⟨γ, fun t ↦ ⟨?_, ?_⟩⟩
  · change g t ∈ sphere (0 : E) 1
    rw [mem_sphere, dist_zero_right]
    simp only [g, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (v_ne t))
  · intro he
    change ‖v t‖⁻¹ • v t = p at he
    apply ray t ‖v t‖ (norm_nonneg _)
    simpa [smul_smul, norm_ne_zero_iff.mpr (v_ne t)] using
      congrArg (fun z : E ↦ ‖v t‖ • z) he

private def chainVertices : Fin 6 → Finset (Fin 3)
  | 0 => {0}
  | 1 => {1}
  | 2 => {2}
  | 3 => {0, 1}
  | 4 => {1, 2}
  | _ => Finset.univ

private def chainDimension (i : Fin 6) : ℕ :=
  if i < 3 then 0 else if i < 5 then 1 else 2

private theorem chainVertices_injective : Injective chainVertices := by
  unfold Injective
  decide

private theorem chain_intervals : ∀ i, ∃ a b : Fin 3,
    a ≤ b ∧ chainVertices i = Finset.Icc a b := by decide

private theorem chain_vertices : ∀ v : Fin 3, ∃ i : Fin 6, chainVertices i = {v} := by decide

private theorem chain_vertex_dim : ∀ i,
    chainDimension i = 0 ↔ ∃ v : Fin 3, chainVertices i = {v} := by decide

private theorem chain_edges : ∀ a b : Fin 3, a ⋖ b →
    ∃ i : Fin 6, chainVertices i = Finset.Icc a b := by
  simp only [covBy_iff_lt_and_eq_or_eq]
  decide

private theorem chain_edge_dim : ∀ i, chainDimension i = 1 ↔
    ∃ a b : Fin 3, a ⋖ b ∧ chainVertices i = Finset.Icc a b := by
  simp only [covBy_iff_lt_and_eq_or_eq]
  decide

private theorem chain_inter : ∀ i j, (chainVertices i ∩ chainVertices j).Nonempty →
    ∃ k, chainVertices k = chainVertices i ∩ chainVertices j := by decide

private theorem chain_dim_lt : ∀ i j, chainVertices i ⊂ chainVertices j →
    chainDimension i < chainDimension j := by decide

private theorem chain_between : ∀ i j, chainVertices i ⊂ chainVertices j →
    chainDimension j ≠ chainDimension i + 1 →
    ∃ k, chainVertices i ⊂ chainVertices k ∧ chainVertices k ⊂ chainVertices j := by decide

private def chainFaces : Set (Set (Fin 3)) :=
  range fun i : Fin 6 ↦ (chainVertices i : Set (Fin 3))

private def chainLabel (i : Fin 6) : chainFaces :=
  ⟨chainVertices i, mem_range_self i⟩

private theorem chainLabel_injective : Injective chainLabel := by
  intro i j h
  apply chainVertices_injective
  exact Finset.coe_injective (congrArg Subtype.val h)

private theorem chainLabel_surjective : Surjective chainLabel := by
  intro j
  obtain ⟨i, hi⟩ := j.2
  exact ⟨i, Subtype.ext hi⟩

private noncomputable def chainIndex : chainFaces ≃ Fin 6 :=
  (Equiv.ofBijective chainLabel ⟨chainLabel_injective, chainLabel_surjective⟩).symm

private theorem chainLabel_index (f : chainFaces) : chainLabel (chainIndex f) = f :=
  chainIndex.symm_apply_apply f

private theorem chainIndex_label (i : Fin 6) : chainIndex (chainLabel i) = i :=
  chainIndex.apply_symm_apply i

private theorem chainLabel_lt (i j : Fin 6) :
    chainLabel i < chainLabel j ↔ chainVertices i ⊂ chainVertices j := by
  change (chainVertices i : Set (Fin 3)) ⊂ (chainVertices j : Set (Fin 3)) ↔ _
  exact Finset.coe_ssubset

private noncomputable def threeVertexData : FaceData (Fin 3) where
  faces := chainFaces
  dim f := chainDimension (chainIndex f)
  interval := by
    intro f
    rw [← chainLabel_index f]
    obtain ⟨a, b, hab, h⟩ := chain_intervals (chainIndex f)
    refine ⟨a, b, hab, ?_⟩
    change (chainVertices (chainIndex f) : Set (Fin 3)) = _
    rw [h, Finset.coe_Icc]
  vertex := by
    intro v
    obtain ⟨i, hi⟩ := chain_vertices v
    exact ⟨i, by simp [hi]⟩
  vertex_dim := by
    intro f
    rw [← chainLabel_index f, chainIndex_label]
    refine (chain_vertex_dim (chainIndex f)).trans ⟨?_, ?_⟩
    · rintro ⟨v, h⟩
      refine ⟨v, ?_⟩
      change (chainVertices (chainIndex f) : Set (Fin 3)) = {v}
      rw [h, Finset.coe_singleton]
    · rintro ⟨v, h⟩
      refine ⟨v, Finset.coe_injective ?_⟩
      rwa [Finset.coe_singleton]
  edge := by
    intro a b hab
    obtain ⟨i, hi⟩ := chain_edges a b hab
    exact ⟨i, by simp [hi]⟩
  edge_dim := by
    intro f
    rw [← chainLabel_index f, chainIndex_label]
    simpa only [chainLabel, ← Finset.coe_Icc, Finset.coe_inj] using chain_edge_dim (chainIndex f)
  graded := by
    intro f g h
    obtain ⟨i, rfl⟩ := chainLabel_surjective f
    obtain ⟨j, rfl⟩ := chainLabel_surjective g
    simp only [chainIndex_label]
    by_contra hn
    obtain ⟨k, hk, hk'⟩ := chain_between i j ((chainLabel_lt i j).mp h.lt) hn
    exact h.2 ((chainLabel_lt i k).mpr hk) ((chainLabel_lt k j).mpr hk')
  dim_lt := by
    intro f g h
    obtain ⟨i, rfl⟩ := chainLabel_surjective f
    obtain ⟨j, rfl⟩ := chainLabel_surjective g
    simpa only [chainIndex_label] using chain_dim_lt i j ((chainLabel_lt i j).mp h)
  inter_mem := by
    intro f g h
    obtain ⟨i, rfl⟩ := chainLabel_surjective f
    obtain ⟨j, rfl⟩ := chainLabel_surjective g
    have h' : (chainVertices i ∩ chainVertices j).Nonempty := by
      obtain ⟨v, hv⟩ := h
      exact ⟨v, Finset.mem_inter.mpr hv⟩
    obtain ⟨k, hk⟩ := chain_inter i j h'
    exact ⟨k, by simp [chainLabel, hk]⟩


private theorem threeVertex_no_regular : ¬ HasRealization threeVertexData true := by
  rintro ⟨X, t, ht, C, cw, ⟨r⟩⟩
  let : TopologicalSpace X := t
  let : T2Space X := ht
  let : CWComplex C := cw
  let f (i : Fin 6) : threeVertexData.faces := chainLabel i
  let d (i : Fin 6) := threeVertexData.dim (f i)
  let ix (i : Fin 6) := r.index (d i) ⟨f i, rfl⟩
  let cl (i : Fin 6) := CWComplex.closedCell (d i) (ix i)
  let op (i : Fin 6) := CWComplex.openCell (d i) (ix i)
  let fr (i : Fin 6) := CWComplex.cellFrontier (d i) (ix i)
  have hend (i : Fin 6) : fr i ∪ op i = cl i :=
    CWComplex.cellFrontier_union_openCell_eq_closedCell _ _
  have hsub (i : Fin 6) : op i ⊆ cl i := CWComplex.openCell_subset_closedCell _ _
  have hdis {i j : Fin 6} (h : i ≠ j) : Disjoint (op i) (op j) := by
    apply CWComplex.disjoint_openCell_of_ne
    intro he
    have hf : f i = f j := by
      simpa [ix] using congrArg (fun ni : Σ n, RelCWComplex.cell C n ↦
        ((r.index ni.1).symm ni.2).1) he
    exact h (chainLabel_injective hf)
  have hfr (i : Fin 6) : fr i = ⋃ j : {j : Fin 6 // chainVertices j ⊂ chainVertices i}, cl j.1 := by
    change CWComplex.cellFrontier _ _ = _
    rw [r.frontier (f i)]
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨⟨g, hg⟩, hx⟩
      obtain ⟨j, rfl⟩ := chainLabel_surjective g
      exact ⟨⟨j, (chainLabel_lt j i).mp hg⟩, hx⟩
    · rintro ⟨⟨j, hj⟩, hx⟩
      exact ⟨⟨f j, (chainLabel_lt j i).mpr hj⟩, hx⟩
  have bounds0 : ∀ j : Fin 6, ¬ chainVertices j ⊂ chainVertices 0 := by decide
  have bounds1 : ∀ j : Fin 6, ¬ chainVertices j ⊂ chainVertices 1 := by decide
  have bounds2 : ∀ j : Fin 6, ¬ chainVertices j ⊂ chainVertices 2 := by decide
  have bounds3 : ∀ j : Fin 6, chainVertices j ⊂ chainVertices 3 ↔ j = 0 ∨ j = 1 := by decide
  have bounds4 : ∀ j : Fin 6, chainVertices j ⊂ chainVertices 4 ↔ j = 1 ∨ j = 2 := by decide
  have bounds5 : ∀ j : Fin 6, chainVertices j ⊂ chainVertices 5 ↔ j ≠ 5 := by decide
  have vertexOpen (i : Fin 6) (hi : ∀ j, ¬ chainVertices j ⊂ chainVertices i) :
      cl i = op i := by
    rw [← hend i, hfr]
    have : IsEmpty {j : Fin 6 // chainVertices j ⊂ chainVertices i} := ⟨fun j ↦ hi _ j.2⟩
    simp
  have hop0 := vertexOpen 0 bounds0
  have hop1 := vertexOpen 1 bounds1
  have hop2 := vertexOpen 2 bounds2
  have hcl3 : cl 3 = (op 0 ∪ op 1) ∪ op 3 := by
    rw [← hend 3, hfr]
    congr 1
    ext x
    simp only [mem_iUnion, Subtype.exists, bounds3, mem_union]
    constructor
    · rintro ⟨j, hj | hj, hx⟩ <;> subst j
      · exact Or.inl (hop0 ▸ hx)
      · exact Or.inr (hop1 ▸ hx)
    · rintro (h | h)
      · exact ⟨0, Or.inl rfl, hop0.symm ▸ h⟩
      · exact ⟨1, Or.inr rfl, hop1.symm ▸ h⟩
  have hcl4 : cl 4 = (op 1 ∪ op 2) ∪ op 4 := by
    rw [← hend 4, hfr]
    congr 1
    ext x
    simp only [mem_iUnion, Subtype.exists, bounds4, mem_union]
    constructor
    · rintro ⟨j, hj | hj, hx⟩ <;> subst j
      · exact Or.inl (hop1 ▸ hx)
      · exact Or.inr (hop2 ▸ hx)
    · rintro (h | h)
      · exact ⟨1, Or.inl rfl, hop1.symm ▸ h⟩
      · exact ⟨2, Or.inr rfl, hop2.symm ▸ h⟩
  have hfr5 : fr 5 = cl 3 ∪ cl 4 := by
    rw [hfr]
    ext x
    simp only [mem_iUnion, Subtype.exists, bounds5, mem_union]
    constructor
    · rintro ⟨j, hj, hx⟩
      have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by
        have h : ∀ k : Fin 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by decide
        exact h j
      rcases hj' with h | h | h | h | h | h <;> subst j
      · exact Or.inl (by rw [hcl3]; exact Or.inl (Or.inl (hop0 ▸ hx)))
      · exact Or.inl (by rw [hcl3]; exact Or.inl (Or.inr (hop1 ▸ hx)))
      · exact Or.inr (by rw [hcl4]; exact Or.inl (Or.inr (hop2 ▸ hx)))
      · exact Or.inl hx
      · exact Or.inr hx
      · exact (hj rfl).elim
    · rintro (hx | hx)
      · exact ⟨3, by decide, hx⟩
      · exact ⟨4, by decide, hx⟩
  have hinter : cl 3 ∩ cl 4 ⊆ op 1 := by
    intro x hx
    rw [hcl3, hcl4] at hx
    rcases hx with ⟨(hx | hx) | hx, (hy | hy) | hy⟩
    all_goals first
      | exact hx
      | exact hy
      | exact ((Set.disjoint_left.mp (hdis (by decide))) hx hy).elim
  have d1 : d 1 = 0 := by simp [d, f, threeVertexData, chainIndex_label, chainDimension]
  have middle : ∃ m : X, op 1 = {m} := by
    let p := RelCWComplex.map (d 1) (ix 1) 0
    have : Subsingleton (Fin (d 1) → ℝ) := by rw [d1]; infer_instance
    refine ⟨p, ?_⟩
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [Subsingleton.elim z 0]
      exact mem_singleton p
    · rintro rfl
      exact CWComplex.map_zero_mem_openCell _ _
  obtain ⟨p, hp⟩ := middle
  have hpre : IsPreconnected (fr 5 \ {p}) := by
    let map := RelCWComplex.map (d 5) (ix 5)
    have hpfr : p ∈ fr 5 := by
      rw [hfr5, hcl3]
      exact Or.inl (Or.inl (Or.inr (hp.symm ▸ mem_singleton p)))
    obtain ⟨q, hq, heq⟩ := hpfr
    have hqnorm : ‖q‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hq
    have he : map '' (sphere 0 1 \ {q}) = fr 5 \ {p} := by
      have hinj : InjOn map (sphere 0 1) :=
        (r.injective_on_closedBall rfl _ _).mono sphere_subset_closedBall
      rw [hinj.image_sdiff_subset (singleton_subset_iff.mpr hq), image_singleton, heq]; rfl
    rw [← he]
    exact (punctured_sphere hqnorm).image map
      ((RelCWComplex.continuousOn _ _).mono (sdiff_subset.trans sphere_subset_closedBall))
  have hleft : ((fr 5 \ {p}) ∩ cl 3).Nonempty := by
    let x := RelCWComplex.map (d 3) (ix 3) 0
    have hx : x ∈ op 3 := CWComplex.map_zero_mem_openCell _ _
    have hxcl := hsub 3 hx
    have hxp : x ∉ ({p} : Set X) := by
      intro he
      exact Set.disjoint_left.mp (hdis (show (3 : Fin 6) ≠ 1 by decide)) hx (hp.symm ▸ he)
    exact ⟨x, ⟨hfr5.symm ▸ Or.inl hxcl, hxp⟩, hxcl⟩
  have hright : ((fr 5 \ {p}) ∩ cl 4).Nonempty := by
    let x := RelCWComplex.map (d 4) (ix 4) 0
    have hx : x ∈ op 4 := CWComplex.map_zero_mem_openCell _ _
    have hxcl := hsub 4 hx
    have hxp : x ∉ ({p} : Set X) := by
      intro he
      exact Set.disjoint_left.mp (hdis (show (4 : Fin 6) ≠ 1 by decide)) hx (hp.symm ▸ he)
    exact ⟨x, ⟨hfr5.symm ▸ Or.inr hxcl, hxp⟩, hxcl⟩
  obtain ⟨x, hx, hx'⟩ := isPreconnected_closed_iff.mp hpre (cl 3) (cl 4)
    CWComplex.isClosed_closedCell CWComplex.isClosed_closedCell
    (hfr5 ▸ sdiff_subset) hleft hright
  exact hx.2 (hp ▸ hinter hx')

end IntervalCW

theorem OMA.solution : type_of% @OMA.S_mo_334926.main := by
  constructor
  · intro V _ _ D
    exact IntervalCW.ordinary D
  · intro h
    exact IntervalCW.threeVertex_no_regular (h (Fin 3) IntervalCW.threeVertexData)
