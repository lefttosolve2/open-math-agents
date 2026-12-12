import OMAReductions.R_mo_128912_R1_H2_R1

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

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace OMA.S_mo_128912

/-- The hop count used in the statement, set to zero when there is no path. -/
noncomputable def selectedHops (choose : Set Plane → Plane) (ω : Sample) : ℕ :=
  (hops (sites ω) (choose (sites ω))).toNat

theorem measurable_selectedHops (choose : Set Plane → Plane)
    (hc : Measurable (fun ω => choose (sites ω))) : Measurable (selectedHops choose) :=
  (measurable_of_countable ENat.toNat).comp (measurable_hops _ hc)

theorem selectedHops_eq_zero_off (choose : Set Plane → Plane) {ω : Sample}
    (hω : ω ∉ connectionEvent choose) : selectedHops choose ω = 0 := by
  have htop : hops (sites ω) (choose (sites ω)) = ⊤ := Classical.not_not.mp hω
  simp [selectedHops, htop]

/-- A geometric estimate on the unconditioned distance implies the conditional
moment requested in the statement, for every admissible choice. -/
theorem neighborMomentProperty_of_geometric (lam : ℝ≥0)
    (he : ∀ choose : Set Plane → Plane, Measurable (fun ω => choose (sites ω)) →
      (∀ᵐ ω ∂processLaw lam, DelaunayNeighbor (sites ω) (choose (sites ω))) →
      ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧
        ∀ n : ℕ, processLaw lam {ω | n ≤ selectedHops choose ω} ≤
          ENNReal.ofReal (C * q ^ n)) : neighborMomentProperty lam := by
  intro choose hc hd hp
  obtain ⟨C, q, hC, hq, hq', ht⟩ := he choose hc hd
  have hi := integrable_nat_pow_of_geometric_tail (selectedHops choose)
    (measurable_selectedHops choose hc) hC hq hq' ht 3
  refine ⟨1, by norm_num, ?_⟩
  change Integrable (fun ω => (selectedHops choose ω : ℝ) ^ ((2 : ℝ) + 1))
    (cond (processLaw lam) (connectionEvent choose))
  have heq : (2 : ℝ) + 1 = (3 : ℕ) := by norm_num
  simp only [heq, Real.rpow_natCast]
  exact (integrable_cond_iff_of_zero_off (measurableSet_connectionEvent choose hc) hp
    (fun ω hω => by simp [selectedHops_eq_zero_off choose hω])).2 hi

/-- A single measurable geometric choice with unbounded square times tail
excludes every conditional exponent strictly larger than two. -/
theorem not_neighborMomentProperty_of_unbounded_square_tail
    (lam : ℝ≥0) (choose : Set Plane → Plane)
    (hc : Measurable (fun ω => choose (sites ω)))
    (hd : ∀ᵐ ω ∂processLaw lam, DelaunayNeighbor (sites ω) (choose (sites ω)))
    (hp : 0 < processLaw lam (connectionEvent choose))
    (ht : ∀ B : ℝ, ∃ n : ℕ,
      B < (n : ℝ) ^ 2 * (processLaw lam).real {ω | n ≤ selectedHops choose ω}) :
    ¬ neighborMomentProperty lam := by
  intro h
  obtain ⟨ε, hε, hI⟩ := h choose hc hd hp
  change Integrable (fun ω => (selectedHops choose ω : ℝ) ^ (2 + ε))
    (cond (processLaw lam) (connectionEvent choose)) at hI
  have hI' := (integrable_cond_iff_of_zero_off (measurableSet_connectionEvent choose hc) hp
    (f := fun ω => (selectedHops choose ω : ℝ) ^ (2 + ε))
    (fun ω hω => by simp [selectedHops_eq_zero_off choose hω,
                           Real.zero_rpow (by linarith : 2 + ε ≠ 0)])).1 hI
  obtain ⟨n, hn⟩ := ht (∫ ω, (selectedHops choose ω : ℝ) ^ (2 + ε) ∂processLaw lam)
  exact (not_lt_of_ge (square_mul_tail_le_of_integrable (selectedHops choose)
    (measurable_selectedHops choose hc) (by linarith : (2 : ℝ) ≤ 2 + ε) hI' n)) hn

end OMA.S_mo_128912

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

namespace OMA.S_mo_128912.Chains

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- A connected endpoint at positive finite distance supplies distinct sites
in the origin cluster along an actual shortest path. -/
theorem hops_le_cluster_size (s : Set Plane) (y : Plane) :
    ((hops s y).toNat : ℕ∞) ≤ {x : Plane | hops s x ≠ ⊤}.encard := by
  classical
  by_cases hn : (hops s y).toNat = 0
  · simp [hn]
  have hv : y ∈ vertices s := by
    by_contra h
    simp [hops,h] at hn
  let a : vertices s := ⟨0,Set.mem_insert _ _⟩
  let b : vertices s := ⟨y,hv⟩
  let n := (hops s y).toNat
  have hd : (gilbert s).dist a b = n := by simp [n,SimpleGraph.dist,a,b,hops,hv]
  have hn' : (gilbert s).dist a b ≠ 0 := by rw [hd]; exact hn
  obtain ⟨p,hp,hlen⟩ := (SimpleGraph.Reachable.of_dist_ne_zero hn').exists_path_of_dist
  have hc : p.length = n := hlen.trans hd
  let f := fun i : Fin n => (p.getVert i.val).val
  have hi : Function.Injective f := by
    intro i j he
    apply Fin.ext
    exact hp.getVert_injOn (by omega : i.val ≤ p.length) (by omega : j.val ≤ p.length) (Subtype.ext he)
  have hh : Set.range f ⊆ {x : Plane | hops s x ≠ ⊤} := by
    rintro _ ⟨i,rfl⟩
    have hw := p.takeUntil (p.getVert i.val) (p.getVert_mem_support i.val)
    have hreach := SimpleGraph.edist_ne_top_iff_reachable.mpr hw.reachable
    simpa [hops, f, a, (p.getVert i.val).property] using hreach
  have hh' := hi.encard_range.trans (Set.encard_le_encard hh)
  simpa [ENat.card_eq_coe_fintype_card, n] using hh'

theorem branching_percolation_null {lam : ℝ≥0} (h : (lam:ℝ≥0∞)*ENNReal.ofReal Real.pi < 1) :
    processLaw lam percolationEvent = 0 := by
  apply le_antisymm _ bot_le
  apply ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h)
  intro n
  exact (measure_mono (PoissonPaths.percolation_subset_longHop n)).trans (measure_all_endpoints lam n)

theorem inv_pi_le_criticalIntensity : 1 / ENNReal.ofReal Real.pi ≤ criticalIntensity := by
  apply le_sInf
  rintro _ ⟨lam,rfl,hp⟩
  by_contra! h
  exact hp.ne' (branching_percolation_null (ENNReal.mul_lt_of_lt_div h))

/-- The whole original classification throughout the elementary branching interval. -/
theorem branching_classification {lam : ℝ≥0} (h : (lam:ℝ)*Real.pi < 1) :
    neighborMomentProperty lam ↔ (lam:ℝ≥0∞) ≠ criticalIntensity := by
  have he : (lam:ℝ≥0∞)*ENNReal.ofReal Real.pi < 1 := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul lam.coe_nonneg, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.2 h
  have hs : (lam:ℝ≥0∞) < 1 / ENNReal.ofReal Real.pi :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.mpr Real.pi_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).2 he
  refine iff_of_true (neighborMomentProperty_of_geometric lam ?_) (hs.trans_le inv_pi_le_criticalIntensity).ne
  intro choose _ _
  refine ⟨1, (lam:ℝ)*Real.pi, zero_le_one, by positivity, h, fun n => ?_⟩
  refine (measure_mono (show {ω | n ≤ selectedHops choose ω} ⊆ PoissonPaths.longHop n from
    fun ω hω => ⟨choose (sites ω),hω⟩)).trans ((measure_all_endpoints lam n).trans_eq ?_)
  simp [ENNReal.ofReal_pow (mul_nonneg lam.coe_nonneg Real.pi_nonneg),
    ENNReal.ofReal_mul lam.coe_nonneg]

end OMA.S_mo_128912.Chains

/-! A shortest Gilbert path never returns to the open unit ball of its
second-last vertex. After its first step this removes a positive area. -/
namespace OMA.S_mo_128912.Pruned

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal

/-- U is the allowed region for the next point. Later steps exclude the
unit disk through which a two-step shortcut would be possible. -/
def chain : ℕ → Set Plane → Plane → Set Plane → Prop
  | 0, _, _, _ => True
  | n+1, s, x, U => ∃ z ∈ s, z ∈ U ∧ dist x z < 1 ∧ chain n (s \ {z}) z (ball x 1)ᶜ

theorem chain_mono {s t : Set Plane} (hs : s ⊆ t) {x : Plane} {U : Set Plane} {n : ℕ}
    (hc : chain n s x U) : chain n t x U := by
  induction n generalizing s t x U with
  | zero => trivial
  | succ n ih =>
    obtain ⟨z,hz,hu,hd,h⟩ := hc
    exact ⟨z,hs hz,hu,hd,ih (Set.sdiff_subset_sdiff_left hs) h⟩

theorem chain_of_points {n : ℕ} {s U : Set Plane} (v : Fin (n+1) → Plane)
    (hinj : Function.Injective v) (hs : ∀ i : Fin n, v i.succ ∈ s)
    (hd : ∀ i : Fin n, dist (v i.castSucc) (v i.succ) < 1)
    (hskip : ∀ i j : Fin (n+1), i.val+1 < j.val → 1 ≤ dist (v i) (v j))
    (hU : ∀ i : Fin n, i.val=0 → v i.succ ∈ U) : chain n s (v 0) U := by
  induction n generalizing s U with
  | zero => trivial
  | succ n ih =>
    refine ⟨v (0:Fin (n+1)).succ, hs 0, hU 0 rfl, hd 0, ?_⟩
    apply ih (Fin.tail v) (hinj.comp (Fin.succ_injective _))
    · intro i
      refine ⟨hs i.succ, ?_⟩
      exact fun he => Fin.succ_ne_zero i (Fin.succ_injective _ (hinj he))
    · exact fun i => hd i.succ
    · exact fun i j hij => hskip i.succ j.succ (by simp; omega)
    · intro i _
      change ¬ dist (v i.succ.succ) (v 0) < 1
      rw [dist_comm]
      exact not_lt_of_ge (hskip 0 i.succ.succ (by simp))

/-- Every finite geodesic supplies a pruned chain of its length. -/
theorem hop_implies_chain (ω : Sample) {n : ℕ} {x : Plane}
    (h : n ≤ (hops (sites ω) x).toNat) : chain n (sites ω) 0 univ := by
  classical
  rcases n.eq_zero_or_pos with rfl | hn
  · trivial
  have hv : x ∈ vertices (sites ω) := by
    by_contra hv
    simp [hops,hv] at h
    omega
  let a : vertices (sites ω) := ⟨0,Set.mem_insert _ _⟩
  let b : vertices (sites ω) := ⟨x,hv⟩
  let G := gilbert (sites ω)
  have hd : n ≤ G.dist a b := by simpa [G,SimpleGraph.dist,hops,a,b,hv] using h
  obtain ⟨p,hp,hlen⟩ := (SimpleGraph.Reachable.of_dist_ne_zero (by omega :
    G.dist a b ≠ 0)).exists_path_of_dist
  have hnp : n ≤ p.length := hlen ▸ hd
  let v := fun i : Fin (n+1) => (p.getVert i.val).val
  have hv0 : v 0 = 0 := by simp [v,a]
  have hi : Function.Injective v := by
    intro i j he
    apply Fin.ext
    exact hp.getVert_injOn (show i.val ≤ p.length by omega) (show j.val ≤ p.length by omega) (Subtype.ext he)
  have hs (i : Fin n) : v i.succ ∈ sites ω := by
    have h' : v i.succ ∈ vertices (sites ω) := (p.getVert _).property
    rcases Set.mem_insert_iff.mp h' with hzero|hmem
    · exact (Fin.succ_ne_zero i (hi (hzero.trans hv0.symm))).elim
    · exact hmem
  have hstep (i : Fin n) : dist (v i.castSucc) (v i.succ) < 1 :=
    (p.adj_getVert_succ (show i.val < p.length by omega)).2
  have hlevel (i : Fin (n+1)) : G.dist a (p.getVert i.val) = i.val := by
    have ht := SimpleGraph.length_eq_dist_of_subwalk hlen (p.isSubwalk_take i.val)
    simpa [SimpleGraph.Walk.take_length, inf_eq_left.mpr (show i.val ≤ p.length by omega)] using ht.symm
  have hskip (i j : Fin (n+1)) (hij : i.val+1 < j.val) : 1 ≤ dist (v i) (v j) := by
    by_contra! hlt
    have he : G.Adj (p.getVert i.val) (p.getVert j.val) :=
      ⟨fun h => (by have := congrArg Fin.val (hi (congrArg Subtype.val h)); omega),hlt⟩
    have hc := he.diff_dist_adj (u := a)
    rw [hlevel,hlevel] at hc
    omega
  simpa [hv0] using chain_of_points v hi hs hstep hskip (U := univ) (fun _ _ => Set.mem_univ _)

/-- Countable mark labels give measurability with both the available point set and
the first allowed region depending on measurable parameters. -/
theorem measurableSet_chain_restrict {Ω : Type*} [MeasurableSpace Ω]
    (w : Ω → Sample) (hw : Measurable w) (n : ℕ) (x : Ω → Plane) (hx : Measurable x)
    (A U : Ω → Set Plane)
    (hA : ∀ g : Ω → Plane, Measurable g → MeasurableSet {u | g u ∈ A u})
    (hU : ∀ g : Ω → Plane, Measurable g → MeasurableSet {u | g u ∈ U u}) :
    MeasurableSet {u | chain n (sites (w u) ∩ A u) (x u) (U u)} := by
  induction n generalizing x A U with
  | zero => exact MeasurableSet.univ
  | succ n ih =>
    let y := fun (i : Cell × ℕ) (u : Ω) => position i.1 ((w u i.1).2 i.2)
    have hY (i : Cell × ℕ) : Measurable (y i) :=
      (measurable_position i.1).comp ((measurable_pi_apply i.2).comp (((measurable_pi_apply i.1).comp hw).snd))
    have hie (u : Ω) : chain (n+1) (sites (w u) ∩ A u) (x u) (U u) ↔
      ∃ i : Cell × ℕ, i.2 < (w u i.1).1 ∧ y i u ∈ A u ∧ y i u ∈ U u ∧ dist (x u) (y i u) < 1 ∧
        chain n (sites (w u) ∩ (A u \ {y i u})) (y i u) (ball (x u) 1)ᶜ := by
      constructor
      · rintro ⟨b,⟨⟨z,j,hj,rfl⟩,ha⟩,hu,hd,hc⟩
        exact ⟨(z,j),hj,ha,hu,hd,by simpa only [Set.inter_sdiff_assoc] using hc⟩
      · rintro ⟨i,hj,ha,hu,hd,hc⟩
        exact ⟨y i u,⟨⟨i.1,i.2,hj,rfl⟩,ha⟩,hu,hd,by simpa only [Set.inter_sdiff_assoc] using hc⟩
    simp only [hie,Set.ofPred_exists]
    refine .iUnion fun i => ?_
    apply (measurableSet_lt measurable_const (((measurable_pi_apply i.1).comp hw).fst)).inter
    apply (hA _ (hY i)).inter
    apply (hU _ (hY i)).inter
    apply (measurableSet_lt (hx.dist (hY i)) measurable_const).inter
    apply ih _ (hY i) (fun u => A u \ {y i u}) (fun u => (ball (x u) 1)ᶜ)
    · intro g hg
      exact (hA g hg).inter (measurableSet_eq_fun hg (hY i)).compl
    · intro g hg
      exact (measurableSet_lt (hg.dist hx) measurable_const).compl

end OMA.S_mo_128912.Pruned

namespace OMA.S_mo_128912.Pruned

open MeasureTheory ProbabilityTheory Set Metric Mecke
open scoped ENNReal NNReal

/-- The one-step area cap may be replaced by any rigorously improved lens estimate. -/
def AreaCap (a : ℝ≥0∞) : Prop :=
  ∀ x b : Plane, dist x b < 1 → volume (ball x 1 \ ball b 1) ≤ a

theorem midpoint_area_cap : AreaCap (ENNReal.ofReal (3*Real.pi/4)) := by
  intro x b hxb
  let m := midpoint ℝ x b
  have hm : dist m x < (1/2:ℝ) := by simpa [m, dist_midpoint_left, mul_comm] using
    (show (2:ℝ)⁻¹*dist x b < 1/2 by linarith)
  have hm' : dist m b < (1/2:ℝ) := by simpa [m, dist_midpoint_right, mul_comm] using
    (show (2:ℝ)⁻¹*dist x b < 1/2 by linarith)
  have hleft : ball m (1/2) ⊆ ball x 1 := fun y hy =>
    (dist_triangle y m x).trans_lt (by change dist y m < 1/2 at hy; linarith)
  have hright : ball m (1/2) ⊆ ball b 1 := fun y hy =>
    (dist_triangle y m b).trans_lt (by change dist y m < 1/2 at hy; linarith)
  calc
    _ ≤ volume (ball x 1 \ ball m (1/2)) := measure_mono (Set.sdiff_subset_sdiff_right hright)
    _ = volume (ball x 1) - volume (ball m (1/2)) :=
      measure_sdiff hleft isOpen_ball.measurableSet.nullMeasurableSet measure_ball_ne_top
    _ = _ := by
      simp only [EuclideanSpace.volume_ball_fin_two,ENNReal.ofReal_one,one_pow,one_mul]
      rw [← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_sub _ (by positivity)]
      congr 1
      ring

private theorem chain_step (lam : ℝ≥0) (n : ℕ) (x : Plane) (U : Set Plane) (hU : MeasurableSet U)
    (a : ℝ≥0∞) (ha : ∀ y : Plane, dist x y < 1 →
      processLaw lam {ω | chain n (sites ω) y (ball x 1)ᶜ} ≤ a) :
    processLaw lam {ω | chain (n+1) (sites ω) x U} ≤ (lam:ℝ≥0∞)*volume (ball x 1 ∩ U)*a := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_ge (dist 0 x + 1)
  let B := fun y (s : Set Plane) => y ∈ U ∧ dist x y < 1 ∧ chain n (s \ {y}) y (ball x 1)ᶜ
  let S := cellBox N
  have hcut (y s) (hy : B y s) : y ∈ ball x 1 ∩ U :=
    ⟨by simpa [Metric.mem_ball,dist_comm] using hy.2.1,hy.1⟩
  have hB (z : Cell) (_hz : z ∈ S) : MeasurableSet {p : Mark × Sample | B (position z p.1) (sites p.2)} := by
    let y := fun p : Mark × Sample => position z p.1
    have hy : Measurable y := (measurable_position z).comp measurable_fst
    refine (hy hU).inter ((measurableSet_lt (measurable_const.dist hy) measurable_const).inter ?_)
    exact measurableSet_chain_restrict Prod.snd measurable_snd n y hy (fun p => ({y p} : Set Plane)ᶜ)
      (fun _ => (ball x 1)ᶜ) (fun g hg => (measurableSet_eq_fun hg hy).compl)
      (fun g hg => hg isOpen_ball.measurableSet.compl)
  have hb (y : Plane) (hy : y ∈ ball x 1 ∩ U) : processLaw lam {ω | B y (insert y (sites ω))} ≤ a := by
    refine le_trans (measure_mono ?_) (ha y (by simpa [Metric.mem_ball,dist_comm] using hy.1))
    intro ω h
    exact chain_mono (fun _ hh => hh.1.resolve_left hh.2) h.2.2
  have hsub : {ω | chain (n+1) (sites ω) x U} ⊆ witnessed S B := by
    rintro ω ⟨y,⟨z,j,hj,he⟩,hu,hy,hc⟩
    have hn : dist 0 y ≤ (N:ℝ) := (dist_triangle 0 x y).trans (by linarith)
    subst y
    exact ⟨z,cellBox_of_near N _ _ hn,j,hj,hu,hy,hc⟩
  exact (measure_mono hsub).trans (Chains.witness_area_bound lam S B
    (isOpen_ball.measurableSet.inter hU) hcut hB a hb)

theorem measure_chain_from_cap (lam : ℝ≥0) {a : ℝ≥0∞} (hcap : AreaCap a)
    (n : ℕ) (x b : Plane) (hxb : dist x b < 1) :
    processLaw lam {ω | chain n (sites ω) x (ball b 1)ᶜ} ≤ ((lam:ℝ≥0∞)*a)^n := by
  induction n generalizing x b with
  | zero => simpa using (prob_le_one (μ := processLaw lam) (s := {ω | chain 0 (sites ω) x (ball b 1)ᶜ}))
  | succ n ih =>
    refine (chain_step lam n x _ isOpen_ball.measurableSet.compl _ (fun y hxy => ih y x (by rwa [dist_comm]))).trans ?_
    rw [pow_succ']
    exact mul_le_mul_left (α := ℝ≥0∞) (mul_le_mul_right (hcap x b hxb) _) _

theorem measure_all_endpoints_succ (lam : ℝ≥0) {a : ℝ≥0∞} (hcap : AreaCap a) (n : ℕ) :
    processLaw lam (PoissonPaths.longHop (n+1)) ≤
      ((lam:ℝ≥0∞)*ENNReal.ofReal Real.pi)*((lam:ℝ≥0∞)*a)^n := by
  refine (measure_mono (fun ω (hω : ω ∈ PoissonPaths.longHop (n+1)) =>
    (show ω ∈ {ω | chain (n+1) (sites ω) 0 univ} from
      hω.elim (fun _ hy => hop_implies_chain ω hy)))).trans ?_
  simpa using chain_step lam n 0 univ MeasurableSet.univ _ (fun y hy =>
    measure_chain_from_cap lam hcap n y 0 (by rwa [dist_comm]))

theorem measure_all_endpoints_midpoint (lam : ℝ≥0) (n : ℕ) :
    processLaw lam (PoissonPaths.longHop n) ≤
      ENNReal.ofReal (4/3) * (ENNReal.ofReal (3*(lam:ℝ)*Real.pi/4))^n := by
  cases n with
  | zero =>
    apply (prob_le_one (μ := processLaw lam) (s := PoissonPaths.longHop 0)).trans
    norm_num
  | succ n =>
    refine (measure_all_endpoints_succ lam midpoint_area_cap n).trans_eq ?_
    rw [pow_succ', ← mul_assoc, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2 <;> ring

theorem neighborMomentProperty_midpoint (lam : ℝ≥0) (h : 3*(lam:ℝ)*Real.pi < 4) :
    neighborMomentProperty lam := by
  apply neighborMomentProperty_of_geometric
  intro choose _ _
  refine ⟨4/3,3*(lam:ℝ)*Real.pi/4,by norm_num,by positivity,by linarith,?_⟩
  intro n
  refine (measure_mono (fun ω (hω : n ≤ selectedHops choose ω) =>
    (show ω ∈ PoissonPaths.longHop n from ⟨choose (sites ω),hω⟩))).trans ?_
  simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4/3),
    ENNReal.ofReal_pow (by positivity : 0 ≤ 3*(lam:ℝ)*Real.pi/4)] using measure_all_endpoints_midpoint lam n

theorem percolation_null_midpoint (lam : ℝ≥0) (h : 3*(lam:ℝ)*Real.pi < 4) :
    processLaw lam percolationEvent = 0 := by
  let q := ENNReal.ofReal (3*(lam:ℝ)*Real.pi/4)
  have hq : q < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)
  have hlim := (ENNReal.continuous_const_mul (a := ENNReal.ofReal (4/3)) ENNReal.ofReal_ne_top).tendsto 0
    |>.comp (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
  have hlim' : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (4/3)*q^n) Filter.atTop (nhds 0) := by
    simpa only [mul_zero,Function.comp_def] using hlim
  apply le_antisymm (ge_of_tendsto' hlim' fun n =>
    (measure_mono (PoissonPaths.percolation_subset_longHop n)).trans (measure_all_endpoints_midpoint lam n)) bot_le

theorem four_div_three_pi_le_criticalIntensity : ENNReal.ofReal (4/(3*Real.pi)) ≤ criticalIntensity := by
  apply le_sInf
  rintro _ ⟨lam,rfl,hp⟩
  by_contra! h
  rw [← ENNReal.ofReal_coe_nnreal] at h
  have hr := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h
  have hh := (lt_div_iff₀ (by positivity : 0 < 3*Real.pi)).mp hr
  exact hp.ne' (percolation_null_midpoint lam (by linarith))

/-- The original equivalence throughout the improved explicit interval, including zero. -/
theorem midpoint_classification (lam : ℝ≥0) (h : 3*(lam:ℝ)*Real.pi < 4) :
    neighborMomentProperty lam ↔ (lam:ℝ≥0∞) ≠ criticalIntensity := by
  have hs : (lam:ℝ≥0∞) < ENNReal.ofReal (4/(3*Real.pi)) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
    exact (lt_div_iff₀ (by positivity)).2 (by linarith)
  exact iff_of_true (neighborMomentProperty_midpoint lam h) (hs.trans_le four_div_three_pi_le_criticalIntensity).ne

end OMA.S_mo_128912.Pruned
theorem OMA.solution : OMA.R_mo_128912_R1_H2_R1.H1 :=
  OMA.S_mo_128912.Pruned.neighborMomentProperty_midpoint
