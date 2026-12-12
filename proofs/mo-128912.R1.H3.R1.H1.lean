import OMAReductions.R_mo_128912_R1_H3_R1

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

open MeasureTheory TopologicalSpace

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_hops_comp {s : Ω → Sample} {y : Ω → Plane} (hs : Measurable s) (hy : Measurable y) :
    Measurable (fun a => hops (sites (s a)) (y a)) := by
  have level (n : ℕ) : MeasurableSet {a | hops (sites (s a)) (y a) ≤ ↑n} := by
    simp only [hops_le_iff_labelReach, Set.ofPred_exists]
    exact .iUnion fun i => (measurableSet_eq_fun ((measurable_labelPoint i).comp hs) hy).inter
      (hs (measurableSet_labelReach n i))
  apply ENat.measurable_iff.mpr
  intro n
  change MeasurableSet {a | hops (sites (s a)) (y a) = ↑n}
  cases n with
  | zero => simpa using level 0
  | succ n =>
    have hl (d : ℕ∞) : d = ↑(n+1) ↔ d ≤ ↑(n+1) ∧ ¬d ≤ ↑n := by
      have hlt : d < ↑(n+1) ↔ d ≤ ↑n := by
        simpa only [Nat.cast_add, Nat.cast_one] using (ENat.lt_natCast_add_one_iff (m := d) (n := n))
      rw [le_antisymm_iff, ← hlt, not_lt]
    simp only [hl]
    exact (level (n+1)).diff (level n)

theorem measurable_hops_joint : Measurable (fun p : Sample × Plane => hops (sites p.1) p.2) :=
  measurable_hops_comp measurable_fst measurable_snd

theorem measurableSet_delaunayNeighbor_comp {s : Ω → Sample} {y : Ω → Plane} (hs : Measurable s) (hy : Measurable y) :
    MeasurableSet {a | DelaunayNeighbor (sites (s a)) (y a)} := by
  simp only [delaunayNeighbor_iff_labels]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · change MeasurableSet {a | ∃ i, labelPoint i (s a) = y a}
    rw [Set.ofPred_exists]
    exact .iUnion fun i => measurableSet_eq_fun ((measurable_labelPoint i).comp hs) hy
  · exact (measurableSet_eq_fun hy measurable_const).compl
  · change MeasurableSet {a | ∃ n : ℕ, ∀ i : VertexLabel, labelPoint i (s a) = 0 ∨ labelPoint i (s a) = y a ∨
        dist (bisectorPoint (y a) (denseSeq Plane n)) 0 < dist (bisectorPoint (y a) (denseSeq Plane n)) (labelPoint i (s a))}
    simp only [Set.ofPred_exists, Set.ofPred_forall]
    refine .iUnion fun n => .iInter fun i => ?_
    have hb : Measurable (fun a => bisectorPoint (y a) (denseSeq Plane n)) := by unfold bisectorPoint; fun_prop
    have hi := (measurable_labelPoint i).comp hs
    exact (measurableSet_eq_fun hi measurable_const).union ((measurableSet_eq_fun hi hy).union
      (measurableSet_lt (hb.dist measurable_const) (hb.dist hi)))

theorem measurableSet_delaunayNeighbor_joint : MeasurableSet {p : Sample × Plane | DelaunayNeighbor (sites p.1) p.2} :=
  measurableSet_delaunayNeighbor_comp measurable_fst measurable_snd


end OMA.S_mo_128912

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

/-! A deterministic two-point chemical-distance estimate implies the required
near-window bound for every site selection under the one-point law. -/
namespace OMA.S_mo_128912.Mecke

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

theorem site_of_positive_hops {s : Set Plane} {y : Plane}
    (h : 0 < (hops s y).toNat) : y ∈ s := by
  by_contra hs
  by_cases h0 : y = 0
  · subst y
    have hd : hops s 0 = 0 := by
      have h0 : (0 : Plane) ∈ vertices s := Set.mem_insert _ _
      simp only [hops, dif_pos h0]
      exact SimpleGraph.edist_eq_zero_iff.mpr (Subtype.ext rfl)
    simp [hd] at h
  · have hv : y ∉ vertices s := by simpa [vertices, h0] using hs
    simp [hops, hv] at h

/-- The endpoint can be an arbitrary (even configuration-dependent) choice.
The fixed-location assumption is for the true process augmented by the extra point. -/
theorem near_chosen_hops_le_ae (lam : ℝ≥0) (Y : Sample → Plane) (n N : ℕ) (hn : 0 < n)
    (R : ℝ) (hR : R ≤ N) (q : ℝ≥0∞)
    (hpalm : ∀ᵐ x : Plane ∂(volume : Measure Plane), dist 0 x ≤ R → processLaw lam
      {ω | n ≤ (hops (insert x (sites ω)) x).toNat} ≤ q) :
    processLaw lam {ω | dist 0 (Y ω) ≤ R ∧ n ≤ (hops (sites ω) (Y ω)).toNat} ≤
      (lam : ℝ≥0∞) * (((2*N+2)^2 : ℕ) : ℝ≥0∞) * q := by
  let B := fun x s => dist (0 : Plane) x ≤ R ∧ n ≤ (hops s x).toNat
  have hB (z : Cell) : MeasurableSet {p : Mark × Sample | B (position z p.1) (sites p.2)} := by
    have hx : Measurable (fun p : Mark × Sample => position z p.1) :=
      (measurable_position z).comp measurable_fst
    have hH : Measurable (fun p : Mark × Sample => hops (sites p.2) (position z p.1)) :=
      measurable_hops_joint.comp (measurable_snd.prodMk hx)
    have ht : Measurable (fun p : Mark × Sample => (hops (sites p.2) (position z p.1)).toNat) :=
      (measurable_of_countable ENat.toNat).comp hH
    exact (measurableSet_le (measurable_const.dist hx) measurable_const).inter
      (measurableSet_le measurable_const ht)
  have hfixed (z : Cell) : ∀ᵐ u : Mark ∂markLaw,
      processLaw lam {ω | B (position z u) (insert (position z u) (sites ω))} ≤ q := by
    have hmark := (position_preserving_area z).quasiMeasurePreserving.ae
      (ae_restrict_of_ae (s := cellSquare z) hpalm)
    filter_upwards [hmark] with u hu
    by_cases hx : dist (0 : Plane) (position z u) ≤ R
    · exact (measure_mono (fun _ h => h.2)).trans (hu hx)
    · simp only [B, hx, false_and, Set.ofPred_false, measure_empty, zero_le]
  have hs : {ω | dist 0 (Y ω) ≤ R ∧ n ≤ (hops (sites ω) (Y ω)).toNat} ⊆
      witnessed (cellBox N) B := by
    intro ω h
    obtain ⟨z,j,hj,hpos⟩ := site_of_positive_hops (hn.trans_le h.2)
    have hnear : dist 0 (position z ((ω z).2 j)) ≤ R := hpos ▸ h.1
    refine ⟨z,cellBox_of_near N z _ (hnear.trans hR),j,hj,?_,?_⟩
    · exact hnear
    · exact hpos ▸ h.2
  exact (measure_mono hs).trans (by
    simpa only [card_cellBox] using
      measure_witnessed_le_ae lam (cellBox N) B (fun z _ => hB z) q (fun z _ => hfixed z))

theorem near_chosen_hops_le (lam : ℝ≥0) (Y : Sample → Plane) (n N : ℕ) (hn : 0 < n)
    (R : ℝ) (hR : R ≤ N) (q : ℝ≥0∞)
    (hpalm : ∀ x : Plane, dist 0 x ≤ R → processLaw lam
      {ω | n ≤ (hops (insert x (sites ω)) x).toNat} ≤ q) :
    processLaw lam {ω | dist 0 (Y ω) ≤ R ∧ n ≤ (hops (sites ω) (Y ω)).toNat} ≤
      (lam : ℝ≥0∞) * (((2*N+2)^2 : ℕ) : ℝ≥0∞) * q :=
  near_chosen_hops_le_ae lam Y n N hn R hR q (Filter.Eventually.of_forall hpalm)

end OMA.S_mo_128912.Mecke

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

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace OMA.S_mo_128912

/-- The tail of the hop distance to a selected neighbor is bounded by the
two-point insertion estimate inside radius 20m and four Poisson void events. -/
theorem selected_tail_from_two_point (lam : ℝ≥0) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (Y : Sample → Plane) (hd : ∀ᵐ ω ∂processLaw lam, DelaunayNeighbor (sites ω) (Y ω))
    (b : ℝ≥0∞) (h : ∀ᵐ x ∂(volume : Measure Plane), dist 0 x ≤ 20*(m:ℝ) →
      processLaw lam {ω | n ≤ (hops (insert x (sites ω)) x).toNat} ≤ b) :
    processLaw lam {ω | n ≤ (hops (sites ω) (Y ω)).toNat} ≤
      (lam : ℝ≥0∞) * (((2*(20*m)+2)^2 : ℕ) : ℝ≥0∞) * b +
      4 * (ENNReal.ofReal (Real.exp (-(lam:ℝ)))) ^ (m^2) := by
  let near := {ω : Sample | dist 0 (Y ω) ≤ 20*(m:ℝ) ∧ n ≤ (hops (sites ω) (Y ω)).toNat}
  let far := {ω : Sample | ∃ y, DelaunayNeighbor (sites ω) y ∧ 20*(m:ℝ) < ‖y‖}
  calc
    _ ≤ processLaw lam (near ∪ far) := by
      apply measure_mono_ae
      filter_upwards [hd] with ω hD
      intro hω
      rcases le_or_gt (dist 0 (Y ω)) (20*(m:ℝ)) with hnear | hfar
      · exact Or.inl ⟨hnear, hω⟩
      · exact Or.inr ⟨Y ω,hD,by simpa using hfar⟩
    _ ≤ processLaw lam near + processLaw lam far := measure_union_le _ _
    _ ≤ _ := add_le_add (Mecke.near_chosen_hops_le_ae lam Y n (20*m) hn (20*(m:ℝ))
      (by norm_num) b h) (Star.measure_far_neighbor_le lam m hm)

end OMA.S_mo_128912
theorem OMA.solution : OMA.R_mo_128912_R1_H3_R1.H1 :=
  ⟨OMA.S_mo_128912.measurable_hops, OMA.S_mo_128912.selected_tail_from_two_point⟩
