import OMAReductions.R_mo_128912_R1_H4_R1

/-!
Construct a maximizing Delaunay selector directly on the sampled point set.
The proof enumerates the Gilbert vertices and finite chains, tests empty disks on
a countable dense family of projected centers, and breaks maximizer ties by spatial
coordinates. Four Poisson windows bound the Delaunay neighbors almost surely. A
single retained mark in a half-square gives positive connection probability.
-/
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

end OMA.S_mo_128912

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

namespace OMA.S_mo_128912

open MeasureTheory

/-- Rank by finite hop count, breaking ties by the two actual spatial coordinates.
For a genuine neighbor the score convention `toNat ⊤ = 0` places every connected neighbor first. -/
noncomputable def neighborKey (s : Set Plane) (x : Plane) : ℕ ×ₗ (ℝ ×ₗ ℝ) :=
  toLex ((hops s x).toNat, toLex (x 0, x 1))

private lemma neighborKey_injective (s : Set Plane) : Function.Injective (neighborKey s) := by
  intro x y h
  have hxy : (x 0, x 1) = (y 0, y 1) := congrArg (fun k : ℕ ×ₗ (ℝ ×ₗ ℝ) => ofLex ((ofLex k).2)) h
  ext i
  fin_cases i
  · exact congrArg Prod.fst hxy
  · exact congrArg Prod.snd hxy

private lemma measurableSet_neighborKey_le (x y : Sample → Plane) (hx : Measurable x) (hy : Measurable y) :
    MeasurableSet {ω | neighborKey (sites ω) (x ω) ≤ neighborKey (sites ω) (y ω)} := by
  have mx : Measurable (fun ω => (hops (sites ω) (x ω)).toNat) :=
    (measurable_of_countable ENat.toNat).comp (measurable_hops x hx)
  have my : Measurable (fun ω => (hops (sites ω) (y ω)).toNat) :=
    (measurable_of_countable ENat.toNat).comp (measurable_hops y hy)
  have mx' (i : Fin 2) : Measurable (fun ω => x ω i) := (PiLp.continuous_apply 2 _ i).measurable.comp hx
  have my' (i : Fin 2) : Measurable (fun ω => y ω i) := (PiLp.continuous_apply 2 _ i).measurable.comp hy
  simp only [neighborKey, Prod.Lex.toLex_le_toLex]
  exact (measurableSet_lt mx my).union ((measurableSet_eq_fun mx my).inter
    ((measurableSet_lt (mx' 0) (my' 0)).union ((measurableSet_eq_fun (mx' 0) (my' 0)).inter
      (measurableSet_le (mx' 1) (my' 1)))))

/-- A maximizing Delaunay neighbor with the fixed spatial tie-breaking rule. -/
def IsWorstNeighbor (s : Set Plane) (x : Plane) : Prop :=
  DelaunayNeighbor s x ∧ ∀ y, DelaunayNeighbor s y → neighborKey s y ≤ neighborKey s x

lemma IsWorstNeighbor.unique {s : Set Plane} {x y : Plane} (hx : IsWorstNeighbor s x)
    (hy : IsWorstNeighbor s y) : x = y :=
  neighborKey_injective s (le_antisymm (hy.2 x hx.1) (hx.2 y hy.1))

lemma IsWorstNeighbor.max_hops {s : Set Plane} {x y : Plane} (hx : IsWorstNeighbor s x)
    (hy : DelaunayNeighbor s y) : (hops s y).toNat ≤ (hops s x).toNat :=
  (Prod.Lex.toLex_le_toLex'.mp (hx.2 y hy)).1

theorem exists_isWorstNeighbor_of_finite {s : Set Plane}
    (hf : {x | DelaunayNeighbor s x}.Finite) (hne : ∃ x, DelaunayNeighbor s x) :
    ∃ x, IsWorstNeighbor s x := by
  obtain ⟨x,hx,hm⟩ := Set.exists_max_image {x | DelaunayNeighbor s x} (neighborKey s) hf hne
  exact ⟨x,hx,hm⟩

private lemma isWorstNeighbor_iff_labels (ω : Sample) (x : Plane) :
    IsWorstNeighbor (sites ω) x ↔ DelaunayNeighbor (sites ω) x ∧ ∀ i, ¬ DelaunayNeighbor (sites ω) (labelPoint i ω) ∨
      neighborKey (sites ω) (labelPoint i ω) ≤ neighborKey (sites ω) x := by
  classical
  constructor
  · rintro ⟨hx,hm⟩
    exact ⟨hx, fun i => or_iff_not_imp_left.mpr fun hd => hm _ (not_not.mp hd)⟩
  · rintro ⟨hx,hm⟩
    refine ⟨hx,fun y hy => ?_⟩
    obtain ⟨i,rfl⟩ := (exists_labelPoint_iff ω y).mpr (Set.mem_insert_of_mem _ hy.1)
    exact (hm i).resolve_left fun hn => hn hy

theorem measurableSet_isWorstNeighbor (x : Sample → Plane) (hx : Measurable x) :
    MeasurableSet {ω | IsWorstNeighbor (sites ω) (x ω)} := by
  simp only [isWorstNeighbor_iff_labels]
  refine (measurableSet_delaunayNeighbor x hx).inter ?_
  change MeasurableSet {ω | ∀ i, ¬ DelaunayNeighbor (sites ω) (labelPoint i ω) ∨
      neighborKey (sites ω) (labelPoint i ω) ≤ neighborKey (sites ω) (x ω)}
  rw [Set.ofPred_forall]
  exact .iInter fun i => (measurableSet_delaunayNeighbor _ (measurable_labelPoint i)).compl.union
    (measurableSet_neighborKey_le _ _ (measurable_labelPoint i) hx)

/-- A total selector on sets of points. When the maximizing neighbor exists, its spatial
coordinates uniquely determine the choice, independently of how the sample labels were assigned. -/
noncomputable def worstNeighbor (s : Set Plane) : Plane := by
  classical
  exact if h : ∃ x, IsWorstNeighbor s x then h.choose else 0

lemma worstNeighbor_eq_of_isWorstNeighbor {s : Set Plane} {x : Plane} (hx : IsWorstNeighbor s x) :
    worstNeighbor s = x := by
  classical
  have he : ∃ y, IsWorstNeighbor s y := ⟨x,hx⟩
  simpa [worstNeighbor, he] using he.choose_spec.unique hx

lemma isWorstNeighbor_worstNeighbor {s : Set Plane}
    (hf : {x | DelaunayNeighbor s x}.Finite) (hne : ∃ x, DelaunayNeighbor s x) :
    IsWorstNeighbor s (worstNeighbor s) := by
  obtain ⟨x,hx⟩ := exists_isWorstNeighbor_of_finite hf hne
  rwa [worstNeighbor_eq_of_isWorstNeighbor hx]

private lemma exists_isWorstNeighbor_iff_labels (ω : Sample) :
    (∃ x, IsWorstNeighbor (sites ω) x) ↔ ∃ i, IsWorstNeighbor (sites ω) (labelPoint i ω) := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨i,rfl⟩ := (exists_labelPoint_iff ω x).mpr (Set.mem_insert_of_mem _ hx.1.1)
    exact ⟨i,hx⟩
  · rintro ⟨i,hi⟩
    exact ⟨_,hi⟩

/-- The set-valued-input selector satisfies exactly the measurability hypothesis imposed
by the original universal quantifier. This measurability is unconditional. -/
theorem measurable_worstNeighbor : Measurable (fun ω : Sample => worstNeighbor (sites ω)) := by
  classical
  intro U hU
  let A : Set Sample := {ω | ∃ i, IsWorstNeighbor (sites ω) (labelPoint i ω)}
  let B : Set Sample := {ω | ∃ i, IsWorstNeighbor (sites ω) (labelPoint i ω) ∧ labelPoint i ω ∈ U}
  have mA : MeasurableSet A := by
    dsimp only [A]
    rw [Set.ofPred_exists]
    exact .iUnion fun i => measurableSet_isWorstNeighbor _ (measurable_labelPoint i)
  have mB : MeasurableSet B := by
    dsimp only [B]
    rw [Set.ofPred_exists]
    exact .iUnion fun i => (measurableSet_isWorstNeighbor _ (measurable_labelPoint i)).inter
      ((measurable_labelPoint i) hU)
  have he : (fun ω : Sample => worstNeighbor (sites ω)) ⁻¹' U =
      B ∪ (Aᶜ ∩ {ω : Sample | (0 : Plane) ∈ U}) := by
    ext ω
    by_cases h : ∃ x, IsWorstNeighbor (sites ω) x
    · obtain ⟨i,hi⟩ := (exists_isWorstNeighbor_iff_labels ω).mp h
      have ha : ω ∈ A := ⟨i,hi⟩
      change worstNeighbor (sites ω) ∈ U ↔ _
      rw [worstNeighbor_eq_of_isWorstNeighbor hi]
      constructor
      · intro hUω
        exact Or.inl ⟨i,hi,hUω⟩
      · rintro (⟨j,hj,hjU⟩ | ⟨hna,-⟩)
        · exact (hj.unique hi) ▸ hjU
        · exact (hna ha).elim
    · have hna : ω ∉ A := fun hw => h ((exists_isWorstNeighbor_iff_labels ω).mpr hw)
      change worstNeighbor (sites ω) ∈ U ↔ _
      rw [worstNeighbor, dif_neg h]
      constructor
      · exact fun h0 => Or.inr ⟨hna,h0⟩
      · rintro (⟨i,hi,-⟩ | ⟨-,h0⟩)
        · exact (hna ⟨i,hi⟩).elim
        · exact h0
  rw [he]
  exact mB.union (mA.compl.inter (by by_cases h : (0 : Plane) ∈ U <;> simp [h]))


end OMA.S_mo_128912
namespace ContinuumGeometry
open OMA.S_mo_128912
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

end ContinuumGeometry

namespace OMA.S_mo_128912

open MeasureTheory

/-- A nearest nonzero site has an empty disk with diameter from the origin to that site.
Ties for nearest distance also satisfy the strict exclusion of every other point. -/
theorem delaunayNeighbor_of_nearest {s : Set Plane} {y : Plane} (hy : y ∈ s) (hy0 : y ≠ 0)
    (hnear : ∀ z ∈ s, z ≠ 0 → dist y 0 ≤ dist z 0) : DelaunayNeighbor s y := by
  refine ⟨hy, hy0, midpoint ℝ 0 y, ?_, ?_⟩
  · rw [dist_midpoint_left, dist_midpoint_right]
  · intro z hz hz0 hzy
    have hfar : dist 0 y ≤ dist z 0 := by simpa only [dist_comm 0 y] using hnear z hz hz0
    have hc := ContinuumGeometry.half_chord_lt_dist_midpoint hz0 hzy (Or.inl hfar)
    rw [dist_midpoint_left, dist_comm (midpoint ℝ 0 y) z, Real.norm_two]
    simpa only [div_eq_inv_mul] using hc

/-- Existence of a nearest nonzero site follows from local finiteness in a single ball. -/
theorem exists_nearest_delaunayNeighbor {ω : Sample} {x : Plane} (hx : x ∈ sites ω) (hx0 : x ≠ 0) :
    ∃ y, DelaunayNeighbor (sites ω) y ∧ ∀ z ∈ sites ω, z ≠ 0 → dist y 0 ≤ dist z 0 := by
  classical
  let S : Set Plane := (sites ω ∩ Metric.closedBall 0 (dist x 0)) \ {0}
  have hf : S.Finite := (finite_sites_inter_closedBall_zero ω (dist x 0)).sdiff
  have hxS : x ∈ S := ⟨⟨hx,Metric.mem_closedBall.mpr le_rfl⟩,hx0⟩
  obtain ⟨y,hyS,hm⟩ := Set.exists_min_image S (fun z => dist z 0) hf ⟨x,hxS⟩
  have hnear : ∀ z ∈ sites ω, z ≠ 0 → dist y 0 ≤ dist z 0 := by
    intro z hz hz0
    by_cases hzr : dist z 0 ≤ dist x 0
    · exact hm z ⟨⟨hz, Metric.mem_closedBall.mpr hzr⟩,hz0⟩
    · exact (hm x hxS).trans (le_of_not_ge hzr)
  exact ⟨y, delaunayNeighbor_of_nearest hyS.1.1 hyS.2 hnear, hnear⟩

lemma hops_eq_one_of_close_site {s : Set Plane} {x : Plane} (hx : x ∈ s) (h0 : x ≠ 0)
    (h : dist x 0 < 1) : hops s x = 1 := by
  classical
  have hv : x ∈ vertices s := Set.mem_insert_of_mem (0 : Plane) hx
  rw [hops, dif_pos hv]
  apply SimpleGraph.edist_eq_one_iff_adj.mpr
  refine ⟨fun he => h0 (congrArg Subtype.val he).symm, ?_⟩
  simpa only [dist_comm 0 x] using h

/-- A single nonzero site at distance below one forces the maximizing neighbor to be connected
whenever the Delaunay neighbor set is finite. -/
theorem mem_connectionEvent_worstNeighbor_of_close_site {ω : Sample} {x : Plane}
    (hx : x ∈ sites ω) (hx0 : x ≠ 0) (hxc : dist x 0 < 1)
    (hf : {z | DelaunayNeighbor (sites ω) z}.Finite) : ω ∈ connectionEvent worstNeighbor := by
  obtain ⟨y,hy,hnear⟩ := exists_nearest_delaunayNeighbor hx hx0
  have hyHop := hops_eq_one_of_close_site hy.1 hy.2.1 ((hnear x hx hx0).trans_lt hxc)
  have hmax := (isWorstNeighbor_worstNeighbor hf ⟨y,hy⟩).max_hops hy
  intro htop
  change hops (sites ω) (worstNeighbor (sites ω)) = ⊤ at htop
  simp [hyHop,htop] at hmax


end OMA.S_mo_128912
namespace OMA.S_mo_128912.PoissonPaths

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

private instance (lam : ℝ≥0) : IsProbabilityMeasure (cellLaw lam) := by
  unfold cellLaw
  infer_instance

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

end OMA.S_mo_128912.PoissonPaths

/-! A Poisson bound on the Euclidean extent of the Delaunay star.
Four square windows confine every possible centre of a disk through the origin. -/

namespace OMA.S_mo_128912.Star

open MeasureTheory Set
open scoped ENNReal NNReal

private def coord (swap : Bool) (v : Plane) : ℝ := if swap then v 1 else v 0
private def oriented (swap neg : Bool) (v : Plane) : ℝ :=
  if neg then -coord swap v else coord swap v

private lemma dist_sq (swap neg : Bool) (c z : Plane) :
    dist c z ^ 2 = (oriented swap neg c - oriented swap neg z) ^ 2 +
      (coord (!swap) c - coord (!swap) z) ^ 2 := by
  cases swap <;> cases neg <;>
    simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, oriented, coord] <;> ring

private lemma closer_of_window {u v x y m : ℝ} (hm : 0 < m) (hlarge : 5*m < u)
    (hdom : |v| ≤ u) (hxlo : 3*m ≤ x) (hxhi : x ≤ 4*m) (hy : |y| ≤ m) :
    (u-x)^2 + (v-y)^2 < u^2 + v^2 := by
  have hua : 0 ≤ u := (abs_nonneg v).trans hdom
  have hux := mul_le_mul_of_nonneg_left hxlo hua
  have hvy := mul_le_mul hdom hy (abs_nonneg y) hua
  have hvy' : -(|v| * |y|) ≤ v*y := by rw [← abs_mul]; exact neg_abs_le _
  have hx2 := sq_le_sq' (by linarith : -(4*m) ≤ x) hxhi
  have hy2 := sq_le_sq' (abs_le.mp hy).1 (abs_le.mp hy).2
  have hmu := mul_lt_mul_of_pos_right hlarge hm
  nlinarith [sq_nonneg m]

private noncomputable def mainCells (m : ℕ) (neg : Bool) : Finset ℤ :=
  if neg then Finset.Ico (-4*(m:ℤ)) (-3*(m:ℤ)) else Finset.Ico (3*(m:ℤ)) (4*(m:ℤ))

noncomputable def window (m : ℕ) (swap neg : Bool) : Finset Cell :=
  let side := Finset.Ico 0 (m:ℤ)
  if swap then side ×ˢ mainCells m neg else mainCells m neg ×ˢ side

@[simp] theorem card_window (m : ℕ) (swap neg : Bool) : (window m swap neg).card = m^2 := by
  have ha : 4*(m:ℤ) - 3*(m:ℤ) = m := by ring
  have hb : -(3*(m:ℤ)) + 4*(m:ℤ) = m := by ring
  cases swap <;> cases neg <;> simp [window, mainCells, Int.card_Ico, ha, hb, pow_two]

private lemma slab {i lo hi : ℤ} {x : ℝ} (hi' : i ∈ Finset.Ico lo hi)
    (h1 : (i:ℝ) ≤ x) (h2 : x ≤ (i:ℝ)+1) : (lo:ℝ) ≤ x ∧ x ≤ (hi:ℝ) := by
  obtain ⟨hl, hh⟩ := Finset.mem_Ico.mp hi'
  exact ⟨(by exact_mod_cast hl : (lo:ℝ) ≤ i).trans h1,
    h2.trans (by exact_mod_cast (show i+1 ≤ hi by omega))⟩

private lemma position_window (m : ℕ) (swap neg : Bool) {z : Cell} (hz : z ∈ window m swap neg)
    (w : Mark) : 3*(m:ℝ) ≤ oriented swap neg (position z w) ∧
      oriented swap neg (position z w) ≤ 4*(m:ℝ) ∧ |coord (!swap) (position z w)| ≤ m := by
  obtain ⟨hl,hu,vl,vu⟩ := PoissonPaths.position_inCell z w
  cases swap <;> cases neg <;>
    simp only [window, mainCells, Bool.false_eq_true, ↓reduceIte, Finset.mem_product] at hz <;>
    obtain ⟨hx,hy⟩ := hz <;>
    have X := slab hx hl hu <;> have Y := slab hy vl vu <;>
    push_cast at X Y <;> obtain ⟨X1,X2⟩ := X <;> obtain ⟨Y1,Y2⟩ := Y <;>
    simp only [oriented, coord, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
    refine ⟨?_, ?_, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith

private lemma center_bound {s : Set Plane} {m : ℕ} (hm : 0 < m) {c : Plane}
    (hnearest : ∀ z ∈ s, dist c 0 ≤ dist c z)
    (hh : ∀ swap neg : Bool, ∃ z ∈ s, 3*(m:ℝ) ≤ oriented swap neg z ∧
      oriented swap neg z ≤ 4*(m:ℝ) ∧ |coord (!swap) z| ≤ m) :
    ‖c‖ ≤ 10 * (m:ℝ) := by
  have bound (swap : Bool) (hdom : |coord (!swap) c| ≤ |coord swap c|) :
      |coord swap c| ≤ 5*(m:ℝ) := by
    by_contra! hlarge
    let neg := decide (coord swap c < 0)
    have hsign : oriented swap neg c = |coord swap c| := by
      by_cases h : coord swap c < 0
      · simp [neg, oriented, h, abs_of_neg h]
      · simp [neg, oriented, h, abs_of_nonneg (le_of_not_gt h)]
    obtain ⟨z,hz,hxl,hxh,hy⟩ := hh swap neg
    have hcon := closer_of_window (by exact_mod_cast hm : (0:ℝ) < m)
      (hsign ▸ hlarge : 5*(m:ℝ) < oriented swap neg c) (hsign ▸ hdom) hxl hxh hy
    have hd := sq_le_sq₀ (dist_nonneg (x:=c) (y:=0)) (dist_nonneg (x:=c) (y:=z))
    have hd' := hd.mpr (hnearest z hz)
    rw [dist_sq swap neg c 0, dist_sq swap neg c z] at hd'
    have hz0 : oriented swap neg 0 = 0 := by cases swap <;> cases neg <;> simp [oriented,coord]
    have hz1 : coord (!swap) 0 = 0 := by cases swap <;> simp [coord]
    simp only [hz0, hz1, sub_zero] at hd'
    exact (not_lt_of_ge hd') hcon
  have hboth : |c 0| ≤ 5*(m:ℝ) ∧ |c 1| ≤ 5*(m:ℝ) := by
    rcases le_total |c 0| |c 1| with h | h
    · have h' : |c 1| ≤ 5*(m:ℝ) := bound true h
      exact ⟨h.trans h', h'⟩
    · have h' : |c 0| ≤ 5*(m:ℝ) := bound false h
      exact ⟨h', h.trans h'⟩
  have x := sq_le_sq' (abs_le.mp hboth.1).1 (abs_le.mp hboth.1).2
  have y := sq_le_sq' (abs_le.mp hboth.2).1 (abs_le.mp hboth.2).2
  have hnorm := EuclideanSpace.real_norm_sq_eq c
  rw [Fin.sum_univ_two] at hnorm
  nlinarith [sq_nonneg (m:ℝ), (by positivity : 0 ≤ (m:ℝ)), norm_nonneg c]

theorem neighbor_norm_le_of_occupied {ω : Sample} {m : ℕ} (hm : 0 < m)
    (hh : ∀ swap neg : Bool, ∃ z ∈ window m swap neg, 0 < (ω z).1)
    {y : Plane} (hy : DelaunayNeighbor (sites ω) y) : ‖y‖ ≤ 20*(m:ℝ) := by
  obtain ⟨_,_,c,hc,hstrict⟩ := hy
  have hnearest (z : Plane) (hz : z ∈ sites ω) : dist c 0 ≤ dist c z := by
    by_cases h0 : z = 0
    · simp [h0]
    by_cases h1 : z = y
    · rw [h1,hc]
    exact (hstrict z hz h0 h1).le
  have hb := center_bound hm hnearest (by
    intro swap neg
    obtain ⟨z,hz,hn⟩ := hh swap neg
    exact ⟨position z ((ω z).2 0), ⟨z,0,hn,rfl⟩, position_window m swap neg hz _⟩)
  have htri := dist_triangle (0:Plane) c y
  rw [← hc] at htri
  simpa using (by simpa using htri : ‖y‖ ≤ ‖c‖ + ‖c‖) |>.trans (by linarith)

/-- Any neighbor beyond radius 20m forces one of four disjointly indexed
direction windows to be empty. Each window uses m squared independent cells. -/
theorem measure_far_neighbor_le (lam : ℝ≥0) (m : ℕ) (hm : 0 < m) :
    processLaw lam {ω | ∃ y, DelaunayNeighbor (sites ω) y ∧ 20*(m:ℝ) < ‖y‖} ≤
      4 * (ENNReal.ofReal (Real.exp (-(lam:ℝ)))) ^ (m^2) := by
  classical
  let void := fun (p : Bool × Bool) => {ω : Sample | ∀ z ∈ window m p.1 p.2, (ω z).1 = 0}
  have hsub : {ω | ∃ y, DelaunayNeighbor (sites ω) y ∧ 20*(m:ℝ) < ‖y‖} ⊆ ⋃ p, void p := by
    rintro ω ⟨y,hy,hfar⟩
    by_contra hout
    have hits (a b : Bool) : ∃ z ∈ window m a b, 0 < (ω z).1 := by
      by_contra! hn
      exact hout (Set.mem_iUnion.mpr ⟨(a,b), fun z hz => Nat.eq_zero_of_le_zero (hn z hz)⟩)
    exact (not_lt_of_ge (neighbor_norm_le_of_occupied hm hits hy)) hfar
  calc
    _ ≤ processLaw lam (⋃ p, void p) := measure_mono hsub
    _ ≤ ∑' p, processLaw lam (void p) := measure_iUnion_le _
    _ = ∑ _p : Bool × Bool, (ENNReal.ofReal (Real.exp (-(lam:ℝ))))^(m^2) := by
      rw [tsum_fintype]
      apply Finset.sum_congr rfl
      intro p _
      exact (PoissonPaths.empty_cells_probability lam (window m p.1 p.2)).trans (by rw [card_window])
    _ = _ := by simp

end OMA.S_mo_128912.Star

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace OMA.S_mo_128912.Star

/-- At every positive intensity the entire Delaunay star has finitely many
points almost surely, including all neighbors outside the unit Gilbert disk. -/
theorem ae_finite_neighbors {lam : ℝ≥0} (hl : 0 < lam) :
    ∀ᵐ ω ∂processLaw lam, {y | DelaunayNeighbor (sites ω) y}.Finite := by
  set q := ENNReal.ofReal (Real.exp (-(lam:ℝ))) with hq
  have hq1 : q < 1 := by
    rw [hq, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by exact_mod_cast hl))
  rw [ae_iff]
  apply le_antisymm _ bot_le
  have hlim := ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq1)
    (a := (4:ℝ≥0∞)) (Or.inr (by norm_num))
  rw [mul_zero] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  calc
    _ ≤ processLaw lam {ω | ∃ y, DelaunayNeighbor (sites ω) y ∧ 20*(m:ℝ) < ‖y‖} := by
      apply measure_mono
      intro ω h
      by_contra! hn
      apply h
      apply (finite_sites_inter_closedBall_zero ω (20*(m:ℝ))).subset
      intro x hx
      have hb : ‖x‖ ≤ 20*(m:ℝ) := le_of_not_gt fun hc => hn ⟨x,hx,hc⟩
      exact ⟨hx.1, by simpa [Metric.mem_closedBall] using hb⟩
    _ ≤ 4*q^(m^2) := measure_far_neighbor_le lam m hm
    _ ≤ 4*q^m := by
      apply mul_le_mul_right
      exact pow_le_pow_right_of_le_one' hq1.le (by nlinarith [Nat.one_le_iff_ne_zero.mpr hm.ne'])

end OMA.S_mo_128912.Star

namespace OMA.S_mo_128912

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal unitInterval

private instance (lam : ℝ≥0) : IsProbabilityMeasure (cellLaw lam) := by
  unfold cellLaw
  infer_instance

private def farCell (i : ℕ) : Cell := ((i : ℤ) + 1,0)

private lemma farCell_injective : Function.Injective farCell := by
  intro i j he
  have hh := congrArg Prod.fst he
  change (i : ℤ) + 1 = (j : ℤ) + 1 at hh
  omega

private lemma farCell_position_ne (i : ℕ) (u : Mark) : position (farCell i) u ≠ 0 := by
  intro h
  have hx := congrArg (fun x : Plane => x 0) h
  simp [farCell, position] at hx
  linarith [u.1.2.1, Nat.cast_nonneg (α := ℝ) i]

/-- Positive intensity gives a nonzero site almost surely, from void probabilities on `n`
distinct unit cells of the positive horizontal ray. -/
theorem ae_exists_nonzero_site {lam : ℝ≥0} (hlam : 0 < lam) :
    ∀ᵐ ω ∂processLaw lam, ∃ x ∈ sites ω, x ≠ 0 := by
  rw [ae_iff]
  apply le_antisymm _ bot_le
  have hq : ENNReal.ofReal (Real.exp (-(lam : ℝ))) < 1 := by
    rw [ENNReal.ofReal_lt_one, Real.exp_lt_one_iff, neg_lt_zero]
    exact_mod_cast hlam
  apply ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
  intro n
  let F := (Finset.range n).image farCell
  have hcard : F.card = n := by simp [F, Finset.card_image_of_injective _ farCell_injective]
  rw [← hcard, ← PoissonPaths.empty_cells_probability lam F]
  apply measure_mono
  intro ω hω z hz
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
  by_contra hk
  have hs : position (farCell i) ((ω (farCell i)).2 0) ∈ sites ω :=
    ⟨farCell i, 0, Nat.pos_of_ne_zero hk, rfl⟩
  exact hω ⟨_,hs,farCell_position_ne _ _⟩

theorem ae_exists_delaunayNeighbor {lam : ℝ≥0} (hlam : 0 < lam) :
    ∀ᵐ ω ∂processLaw lam, ∃ x, DelaunayNeighbor (sites ω) x := by
  filter_upwards [ae_exists_nonzero_site hlam] with ω hω
  obtain ⟨x,hx,h0⟩ := hω
  obtain ⟨y,hy,-⟩ := exists_nearest_delaunayNeighbor hx h0
  exact ⟨y,hy⟩

private noncomputable def unitHalf : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
private def halfSquare : Set Mark := (Ioo 0 unitHalf) ×ˢ (Ioo 0 unitHalf)
private def oneMarkCell : Set CellSample := ({1} : Set ℕ) ×ˢ ((fun m : ℕ → Mark => m 0) ⁻¹' halfSquare)
private def oneMarkCylinder : Set Sample := (fun ω : Sample => ω (0,0)) ⁻¹' oneMarkCell

private lemma measure_oneMarkCylinder (lam : ℝ≥0) :
    processLaw lam oneMarkCylinder = poissonMeasure lam {1} * (ENNReal.ofReal (1/2)) ^ 2 := by
  have hs : MeasurableSet halfSquare := measurableSet_Ioo.prod measurableSet_Ioo
  have hm : MeasurableSet ((fun m : ℕ → Mark => m 0) ⁻¹' halfSquare) := (measurable_pi_apply (0 : ℕ)) hs
  have hcell : MeasurableSet oneMarkCell := (measurableSet_singleton 1).prod hm
  have hc := (measurePreserving_eval_infinitePi (fun _ : Cell => cellLaw lam) (0,0)).measure_preimage hcell.nullMeasurableSet
  change processLaw lam oneMarkCylinder = cellLaw lam oneMarkCell at hc
  rw [hc, cellLaw, oneMarkCell, Measure.prod_prod]
  rw [(measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure unitInterval).prod volume) 0).measure_preimage hs.nullMeasurableSet]
  rw [halfSquare, Measure.prod_prod, unitInterval.volume_Ioo]
  simp [unitHalf, pow_two]

private lemma oneMarkCylinder_hasClose {ω : Sample} (h : ω ∈ oneMarkCylinder) :
    ∃ x ∈ sites ω, x ≠ 0 ∧ dist x 0 < 1 := by
  let u := (ω (0,0)).2 0
  let p := position (0,0) u
  have hc : (ω (0,0)).1 = 1 := h.1
  have hu : u ∈ halfSquare := h.2
  have ha : 0 < (u.1 : ℝ) := hu.1.1
  have hb : 0 < (u.2 : ℝ) := hu.2.1
  have ha' : (u.1 : ℝ) < 1/2 := hu.1.2
  have hb' : (u.2 : ℝ) < 1/2 := hu.2.2
  refine ⟨p, ⟨(0,0),0,by omega, rfl⟩, ?_, ?_⟩
  · intro he
    have he' := congrArg (fun x : Plane => x 0) he
    exact ha.ne' (by simpa [p,position] using he')
  · rw [dist_zero_right]
    have hn : ‖p‖ ^ 2 = (u.1 : ℝ) ^ 2 + (u.2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [p,position]
    have h1 := (sq_le_sq₀ ha.le (by norm_num : (0:ℝ) ≤ 1/2)).mpr ha'.le
    have h2 := (sq_le_sq₀ hb.le (by norm_num : (0:ℝ) ≤ 1/2)).mpr hb'.le
    nlinarith [norm_nonneg p]

/-- A concrete lower bound for the positive connection event. It uses exactly one mark in the
origin cell, whose location is in the open lower-left half-square. -/
theorem measure_connectionEvent_worstNeighbor_lower (lam : ℝ≥0)
    (hf : ∀ᵐ ω ∂processLaw lam, {z | DelaunayNeighbor (sites ω) z}.Finite) :
    poissonMeasure lam {1} * (ENNReal.ofReal (1/2)) ^ 2 ≤ processLaw lam (connectionEvent worstNeighbor) := by
  rw [← measure_oneMarkCylinder lam]
  apply measure_mono_ae
  filter_upwards [hf] with ω hfin hω
  obtain ⟨x,hx,h0,hxc⟩ := oneMarkCylinder_hasClose hω
  exact mem_connectionEvent_worstNeighbor_of_close_site hx h0 hxc hfin

theorem measure_connectionEvent_worstNeighbor_pos {lam : ℝ≥0} (hlam : 0 < lam)
    (hf : ∀ᵐ ω ∂processLaw lam, {z | DelaunayNeighbor (sites ω) z}.Finite) :
    0 < processLaw lam (connectionEvent worstNeighbor) := by
  refine lt_of_lt_of_le ?_ (measure_connectionEvent_worstNeighbor_lower lam hf)
  rw [poissonMeasure_singleton]
  have h : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam
  positivity


end OMA.S_mo_128912
namespace OMA.S_mo_128912

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

theorem ae_isWorstNeighbor {lam : ℝ≥0} (hlam : 0 < lam)
    (hf : ∀ᵐ ω ∂processLaw lam, {z | DelaunayNeighbor (sites ω) z}.Finite) :
    ∀ᵐ ω ∂processLaw lam, IsWorstNeighbor (sites ω) (worstNeighbor (sites ω)) := by
  filter_upwards [hf, ae_exists_delaunayNeighbor hlam] with ω hfin hne
  exact isWorstNeighbor_worstNeighbor hfin hne

/-- The hop count used in the statement, set to zero when there is no path. -/
noncomputable def selectedHops (choose : Set Plane → Plane) (ω : Sample) : ℕ :=
  (hops (sites ω) (choose (sites ω))).toNat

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

theorem measure_neighborDetourEvent_eq {lam : ℝ≥0} (hlam : 0 < lam)
    (hf : ∀ᵐ ω ∂processLaw lam, {z | DelaunayNeighbor (sites ω) z}.Finite) (n : ℕ) :
    processLaw lam (neighborDetourEvent n) = processLaw lam {ω | n ≤ selectedHops worstNeighbor ω} := by
  apply measure_congr
  filter_upwards [ae_isWorstNeighbor hlam hf] with ω hω
  apply propext
  constructor
  · rintro ⟨y,hy,hn⟩
    exact hn.trans (hω.max_hops hy)
  · intro h
    exact ⟨_,hω.1,h⟩

end OMA.S_mo_128912

open MeasureTheory ProbabilityTheory OMA.S_mo_128912
open scoped ENNReal NNReal

theorem OMA.solution : OMA.R_mo_128912_R1_H4_R1.H1 := by
  intro lam hlam
  have hf := Star.ae_finite_neighbors hlam
  refine ⟨worstNeighbor, measurable_worstNeighbor, (ae_isWorstNeighbor hlam hf).mono fun _ hω => hω.1,
    measure_connectionEvent_worstNeighbor_pos hlam hf, fun n => ⟨measurableSet_neighborDetourEvent n, ?_⟩⟩
  exact (congrArg ENNReal.toReal (measure_neighborDetourEvent_eq hlam hf n)).le
