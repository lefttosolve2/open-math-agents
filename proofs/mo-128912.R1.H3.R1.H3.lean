import OMAReductions.R_mo_128912_R1_H3_R1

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

/-! First-order insertion identities for the genuine independent marked Poisson cells. -/
namespace OMA.S_mo_128912.Mecke

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

noncomputable abbrev markLaw : Measure Mark := (volume : Measure unitInterval).prod volume
noncomputable abbrev sequenceLaw : Measure (ℕ → Mark) := Measure.infinitePi (fun _ : ℕ => markLaw)

end OMA.S_mo_128912.Mecke

/-! Disjoint local windows of the actual input Poisson process give independent block events. -/
namespace OMA.S_mo_128912.CoarseBlocks

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

private instance (lam : ℝ≥0) : IsProbabilityMeasure (cellLaw lam) := by
  unfold cellLaw
  infer_instance

/-- A local observation is allowed to depend arbitrarily on all count and mark
coordinates of the cells in its own window. -/
def readWindow (W : Finset Cell) (ω : Sample) (j : W) : CellSample := ω j.val

lemma measurable_readWindow (W : Finset Cell) : Measurable (readWindow W) :=
  measurable_pi_lambda _ fun z => measurable_pi_apply z.val

/-- The joint distribution of the observations on pairwise disjoint windows factors. -/
theorem iIndepSet_windows {I : Type*} (lam : ℝ≥0) (W : I → Finset Cell)
    (hW : ∀ ⦃i j⦄, i ≠ j → Disjoint (W i) (W j))
    (B : (i : I) → Set (W i → CellSample)) (hB : ∀ i, MeasurableSet (B i)) :
    iIndepSet (fun i => readWindow (W i) ⁻¹' B i) (processLaw lam) := by
  classical
  let inc : (Σ i, W i) → Cell := fun p => p.2.val
  have hi : Function.Injective inc := by
    rintro ⟨i,z⟩ ⟨j,u⟩ h
    change z.val = u.val at h
    by_cases hij : i = j
    · subst j
      exact congrArg (Sigma.mk i) (Subtype.ext h)
    · exact (Finset.disjoint_left.mp (hW hij) z.2 (h ▸ u.2)).elim
  have hσ : (processLaw lam).map (fun ω (p : Σ i, W i) => ω (inc p)) =
      Measure.infinitePi (fun _ : Σ i, W i => cellLaw lam) :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Cell => cellLaw lam) hi
  have hm (i : I) : (processLaw lam).map (readWindow (W i)) =
      Measure.infinitePi (fun _ : W i => cellLaw lam) :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Cell => cellLaw lam) Subtype.val_injective
  have hind : iIndepFun (fun i => readWindow (W i)) (processLaw lam) := by
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_readWindow (W i))).mpr
    simp only [hm]
    rw [← Measure.infinitePi_map_piCurry (fun (i : I) (_ : W i) => cellLaw lam), ← hσ,
      Measure.map_map (MeasurableEquiv.piCurry (fun (i : I) (_ : W i) => CellSample)).measurable
        (measurable_pi_lambda _ (fun i => measurable_pi_apply (inc i)))]
    rfl
  exact (iIndepSet_iff_meas_biInter (fun i => (measurable_readWindow (W i)) (hB i))).mpr
    (fun F => hind.measure_inter_preimage_eq_mul F (fun i _ => hB i))

end OMA.S_mo_128912.CoarseBlocks

namespace OMA.S_mo_128912.CoarseBlocks
open MeasureTheory ProbabilityTheory Set Mecke
open scoped ENNReal NNReal unitInterval

/-- No active mark of a cell belongs to a designated mark region. -/
def misses (U : Set Mark) : Set CellSample :=
  {c | ∀ j : ℕ, j < c.1 → c.2 j ∉ U}

theorem measurableSet_misses {U : Set Mark} (hU : MeasurableSet U) :
    MeasurableSet (misses U) := by
  unfold misses
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  have h1 : MeasurableSet {c : CellSample | j < c.1} :=
    measurableSet_lt measurable_const measurable_fst
  have h2 : MeasurableSet {c : CellSample | c.2 j ∉ U} := by
    change MeasurableSet ((fun c : CellSample => c.2 j) ⁻¹' Uᶜ)
    exact ((measurable_pi_apply j).comp measurable_snd) hU.compl
  exact h1.himp h2

private lemma sequence_miss (n : ℕ) {U : Set Mark} (hU : MeasurableSet U) :
    sequenceLaw {m | (n,m) ∈ misses U} = (markLaw Uᶜ)^n := by
  have he : {m | (n,m) ∈ misses U} = ((Finset.range n : Finset ℕ) : Set ℕ).pi (fun _ => Uᶜ) := by
    ext m
    simp only [misses, mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range, mem_compl_iff]
  rw [he, sequenceLaw, Measure.infinitePi_pi _ (fun _ _ => hU.compl)]
  simp

/-- The volume of the missed mark region exactly changes the intensity in the Poisson
void exponential. -/
theorem misses_probability (lam r : ℝ≥0) {U : Set Mark} (hU : MeasurableSet U)
    (hr : markLaw Uᶜ = r) :
    cellLaw lam (misses U) = ENNReal.ofReal (Real.exp (-(lam:ℝ)*(1-r))) := by
  let s := lam*r
  have mass : ∑' n : ℕ, poissonMeasure s {n} = 1 := by
    rw [← measure_iUnion (fun i j h => Set.disjoint_singleton.mpr h) (fun n : ℕ => measurableSet_singleton n)]
    have hu : (⋃ n : ℕ, ({n} : Set ℕ)) = Set.univ := by ext j; simp
    rw [hu, measure_univ]
  change ((poissonMeasure lam).prod sequenceLaw) (misses U) = _
  rw [Measure.prod_apply (measurableSet_misses hU), lintegral_countable']
  calc
    _ = ∑' n : ℕ, ((r : ℝ≥0∞)^n) * poissonMeasure lam {n} := by
      apply tsum_congr
      intro n
      rw [← hr, ← sequence_miss n hU]
      rfl
    _ = ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(lam:ℝ)*(1-r))) * poissonMeasure s {n} := by
      apply tsum_congr
      intro n
      rw [poissonMeasure_singleton, poissonMeasure_singleton, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hsum : -(lam:ℝ)*(1-r) + (- ((lam:ℝ)*r)) = - (lam:ℝ) := by ring
      rw [show (s:ℝ) = (lam:ℝ)*r by rfl, mul_pow]
      have hExp : Real.exp (-(lam:ℝ)*(1-r)) * Real.exp (-((lam:ℝ)*r)) = Real.exp (-(lam:ℝ)) := by
        rw [← Real.exp_add, hsum]
      rw [← hExp]
      ring
    _ = _ := by rw [ENNReal.tsum_mul_left, mass, mul_one]

private noncomputable def intervalMark (i : Fin 5) : unitInterval := ⟨(i.val:ℝ)/4, by
  have hi : (i.val:ℝ) ≤ 4 := by exact_mod_cast (show i.val ≤ 4 by omega)
  constructor <;> linarith [show 0 ≤ (i.val:ℝ) by positivity]⟩

/-- An open quarter-by-quarter microcell within one original Poisson unit square. -/
def microtile (i : Fin 4 × Fin 4) : Set Mark :=
  Ioo (intervalMark i.1.castSucc) (intervalMark i.1.succ) ×ˢ
    Ioo (intervalMark i.2.castSucc) (intervalMark i.2.succ)

theorem measurableSet_microtile (i : Fin 4 × Fin 4) : MeasurableSet (microtile i) :=
  measurableSet_Ioo.prod measurableSet_Ioo

private lemma microtile_measure (i : Fin 4 × Fin 4) : markLaw (microtile i) = ENNReal.ofReal (1/16) := by
  rw [microtile, Measure.prod_prod, unitInterval.volume_Ioo, unitInterval.volume_Ioo]
  have h (j : Fin 4) : (intervalMark j.succ : ℝ) - (intervalMark j.castSucc : ℝ) = 1/4 := by
    simp [intervalMark]
    ring
  rw [h,h,← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem microtile_void (lam : ℝ≥0) (i : Fin 4 × Fin 4) :
    cellLaw lam (misses (microtile i)) = ENNReal.ofReal (Real.exp (-(lam:ℝ)/16)) := by
  let r : ℝ≥0 := 15/16
  have hr : markLaw (microtile i)ᶜ = (r:ℝ≥0∞) := by
    rw [prob_compl_eq_one_sub (measurableSet_microtile i), microtile_measure, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (by norm_num), ← ENNReal.ofReal_coe_nnreal]
    norm_num [r]
  rw [misses_probability lam r (measurableSet_microtile i) hr]
  congr 2
  simp [r]
  ring

end OMA.S_mo_128912.CoarseBlocks

/-! A continuum graph path contained in a union of small squares can be
shortened deterministically, regardless of the number of points in the squares. -/
namespace OMA.S_mo_128912.CoarseBlocks

open Set SimpleGraph

private lemma exists_level {V : Type*} {G : SimpleGraph V} (root : V) (j : ℕ)
    {a b : V} (w : G.Walk a b) (ha : G.dist root a ≤ j) (hb : j ≤ G.dist root b) :
    ∃ z ∈ w.support, G.dist root z = j := by
  induction w with
  | nil => exact ⟨_, by simp, le_antisymm ha hb⟩
  | @cons a c b h w ih =>
    by_cases h0 : G.dist root a = j
    · exact ⟨a, by simp, h0⟩
    have hc : G.dist root c ≤ j := by
      have := h.diff_dist_adj (u := root)
      omega
    obtain ⟨z,hz,hval⟩ := ih hc hb
    exact ⟨z, List.mem_cons_of_mem _ hz, hval⟩

/-- If the support of any walk is covered by m cliques, the global graph
distance of its endpoints is strictly smaller than 2m. -/
theorem dist_lt_twice_clique_cover {V I : Type*} {G : SimpleGraph V}
    (label : V → I) (hclique : ∀ u v, label u = label v → u = v ∨ G.Adj u v)
    {a b : V} (w : G.Walk a b) (F : Finset I) (hF : ∀ z ∈ w.support, label z ∈ F) :
    G.dist a b < 2*F.card := by
  classical
  let d := G.dist a b
  have ex (i : Fin (d / 2 + 1)) : ∃ z ∈ w.support, G.dist a z = 2*i.val := by
    apply exists_level a _ w (by simp)
    have := i.isLt
    change 2*i.val ≤ d
    omega
  choose z hs hd using ex
  let f : Fin (d/2+1) → F := fun i => ⟨label (z i), hF _ (hs i)⟩
  have inj : Function.Injective f := by
    intro i j h
    have he : label (z i) = label (z j) := congrArg Subtype.val h
    apply Fin.ext
    rcases hclique _ _ he with hv | hadj
    · have hlev := congrArg (G.dist a) hv
      rw [hd, hd] at hlev
      omega
    · have hlev := hadj.diff_dist_adj (u := a)
      rw [hd, hd] at hlev
      omega
  have hcard := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard
  change d < 2*F.card
  omega

/-- Half-unit half-open square containing a point, indexed by pairs of integers. -/
noncomputable def halfCell (x : Plane) : Cell := (⌊2*x 0⌋, ⌊2*x 1⌋)

theorem dist_lt_one_of_halfCell_eq {x y : Plane} (h : halfCell x = halfCell y) :
    dist x y < 1 := by
  have h1 : ⌊2*x 0⌋ = ⌊2*y 0⌋ := congrArg Prod.fst h
  have h2 : ⌊2*x 1⌋ = ⌊2*y 1⌋ := congrArg Prod.snd h
  have coord {a b : ℝ} (hab : ⌊2*a⌋ = ⌊2*b⌋) : |a-b| < 1/2 := by
    have la := Int.floor_le (2*a)
    have ua := Int.lt_floor_add_one (2*a)
    have lb := Int.floor_le (2*b)
    have ub := Int.lt_floor_add_one (2*b)
    rw [← hab] at lb ub
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hx := coord h1
  have hy := coord h2
  have hs : dist x y ^ 2 = |x 0 - y 0| ^ 2 + |x 1 - y 1| ^ 2 := by
    simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]
  have hxx := sq_lt_sq' (lt_of_lt_of_le (by norm_num : (-(1/2) : ℝ) < 0) (abs_nonneg _)) hx
  have hyy := sq_lt_sq' (lt_of_lt_of_le (by norm_num : (-(1/2) : ℝ) < 0) (abs_nonneg _)) hy
  nlinarith [dist_nonneg (x := x) (y := y)]

/-- The actual Gilbert hop count is at most twice the number of half-unit squares
covering a connecting walk, for every configuration and arbitrary endpoint. -/
theorem hops_lt_twice_halfCells {s : Set Plane} {x : Plane} (hx : x ∈ vertices s)
    (w : (gilbert s).Walk ⟨0, Set.mem_insert 0 s⟩ ⟨x,hx⟩)
    (F : Finset Cell) (hF : ∀ z ∈ w.support, halfCell z.val ∈ F) :
    hops s x < ((2*F.card : ℕ) : ℕ∞) := by
  let label (z : vertices s) := halfCell z.val
  have hclique (u v : vertices s) (h : label u = label v) : u = v ∨ (gilbert s).Adj u v := by
    by_cases he : u = v
    · exact Or.inl he
    · exact Or.inr ⟨he, dist_lt_one_of_halfCell_eq h⟩
  have hdist := dist_lt_twice_clique_cover label hclique w F hF
  classical
  simp only [hops, dif_pos hx]
  rw [← SimpleGraph.Reachable.coe_dist_eq_edist w.reachable]
  exact_mod_cast hdist

end OMA.S_mo_128912.CoarseBlocks

/-! A discrete Lipschitz crossing in a strip, constructed as the top of the
sites reachable using bad upward steps and free downward steps. -/
namespace OMA.S_mo_128912.Lipschitz

open Set Relation
open PoissonPaths

/-- Upward steps must arrive at a bad site. Downward steps are free. -/
def Climb (bad : Cell → Prop) (lo hi : ℤ) (u v : Cell) : Prop :=
  v.1 ∈ Finset.Icc lo hi ∧ v ∈ steps u ∧ (v.2 = u.2+1 ∧ bad v ∨ v.2 = u.2-1)

def Accessible (bad : Cell → Prop) (lo hi : ℤ) (v : Cell) : Prop :=
  ∃ i ∈ Finset.Icc lo hi, ReflTransGen (Climb bad lo hi) (i,0) v

private lemma consecutive_step {i j a b : ℤ} (h1 : i-1 ≤ j) (h2 : j ≤ i+1)
    (h3 : a-1 ≤ b) (h4 : b ≤ a+1) : (j,b) ∈ steps (i,a) :=
  Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h1,h2⟩, Finset.mem_Icc.mpr ⟨h3,h4⟩⟩

/-- Any strip with no admissible bottom-to-top path contains a graph of good
sites with adjacent heights differing by at most one. -/
theorem good_surface_of_no_high_climb (bad : Cell → Prop) (lo hi : ℤ) (H : ℕ)
    (hH : ∀ i ∈ Finset.Icc lo hi, ¬Accessible bad lo hi (i,(H:ℤ))) :
    ∃ f : ℤ → ℕ, (∀ i ∈ Finset.Icc lo hi, 0 < f i ∧ f i ≤ H ∧ ¬bad (i,(f i:ℤ))) ∧
      ∀ i ∈ Finset.Icc lo hi, ∀ j ∈ Finset.Icc lo hi, i-1 ≤ j → j ≤ i+1 → f i ≤ f j+1 := by
  classical
  let A (i : ℤ) := (Finset.range (H+1)).filter (fun k : ℕ => Accessible bad lo hi (i,(k:ℤ)))
  have hb {i : ℤ} (hi' : i ∈ Finset.Icc lo hi) : (A i).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), i, hi', .refl⟩⟩
  let top (i : ℤ) := if h : (A i).Nonempty then (A i).max' h else 0
  have htop {i : ℤ} (hi' : i ∈ Finset.Icc lo hi) : top i ∈ A i := by
    simp only [top, dif_pos (hb hi')]
    exact Finset.max'_mem _ _
  have hle {i : ℤ} {k : ℕ} (hi' : i ∈ Finset.Icc lo hi) (hk : k ∈ A i) : k ≤ top i := by
    simp only [top, dif_pos (hb hi')]
    exact Finset.le_max' _ _ hk
  have hacc {i : ℤ} (hi' : i ∈ Finset.Icc lo hi) :
      Accessible bad lo hi (i,(top i:ℤ)) := (Finset.mem_filter.mp (htop hi')).2
  have hlt {i : ℤ} (hi' : i ∈ Finset.Icc lo hi) : top i < H := by
    have hleH := Finset.mem_range.mp (Finset.mem_filter.mp (htop hi')).1
    have hne : top i ≠ H := fun he => hH i hi' (he ▸ hacc hi')
    omega
  refine ⟨fun i => top i+1, ?_, ?_⟩
  · intro i hi'
    change 0 < top i + 1 ∧ top i + 1 ≤ H ∧ ¬bad (i,((top i+1:ℕ):ℤ))
    refine ⟨by omega, by have := hlt hi'; omega, ?_⟩
    intro hbnext
    obtain ⟨j, hj, hc⟩ := hacc hi'
    have hnext : Accessible bad lo hi (i,((top i+1:ℕ):ℤ)) :=
      ⟨j,hj,hc.tail ⟨hi',consecutive_step (by omega) (by omega) (by push_cast; omega)
        (by push_cast; omega), Or.inl ⟨by push_cast; rfl,hbnext⟩⟩⟩
    have := hle hi' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hlt hi'; omega),hnext⟩)
    omega
  · intro i hi' j hj hji hij
    change top i+1 ≤ top j+1+1
    cases ht : top i with
    | zero => omega
    | succ a =>
      have ha := hacc hi'
      rw [ht] at ha
      obtain ⟨t,ht',hc⟩ := ha
      have hdown : Accessible bad lo hi (j,(a:ℤ)) :=
        ⟨t,ht',hc.tail ⟨hj, consecutive_step hji hij (by push_cast; omega) (by push_cast; omega),
          Or.inr (by push_cast; omega)⟩⟩
      have hbound := hlt hi'
      have := hle hj (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hdown⟩)
      omega

/-- Loop erasure preserves every directed edge that is retained. -/
theorem simple_chain_of_reflTransGen {V : Type*} {r : V → V → Prop} {a b : V}
    (h : ReflTransGen r a b) : ∃ l : List V,
    (a::l).IsChain r ∧ (a::l).getLast? = some b ∧ (a::l).Nodup := by
  classical
  refine Relation.ReflTransGen.head_induction_on h ?_ ?_
  · exact ⟨[], .singleton _, rfl, by simp⟩
  · intro u v huv _ ih
    obtain ⟨l,hl,hend,hnodup⟩ := ih
    by_cases hmem : u ∈ v::l
    · obtain ⟨s,t,he⟩ := List.append_of_mem hmem
      refine ⟨t, ?_, ?_, ?_⟩
      · exact hl.suffix ⟨s,he.symm⟩
      · rw [he, List.getLast?_append_of_ne_nil _ (by simp)] at hend
        exact hend
      · rw [he] at hnodup
        exact (List.nodup_append.mp hnodup).2.1
    · exact ⟨v::l, .cons_cons huv hl, by simpa using hend, List.nodup_cons.mpr ⟨hmem,hnodup⟩⟩

end OMA.S_mo_128912.Lipschitz

namespace OMA.S_mo_128912.Lipschitz
open Set Relation MeasureTheory
open scoped ENNReal BigOperators
open PoissonPaths

def upSites (u : Cell) : List Cell → Finset Cell
  | [] => ∅
  | v::l => if u.2 < v.2 then insert v (upSites v l) else upSites v l

lemma upSites_subset (u : Cell) (l : List Cell) : upSites u l ⊆ l.toFinset := by
  induction l generalizing u with
  | nil => simp [upSites]
  | cons v l ih =>
    by_cases h : u.2 < v.2
    · simpa only [upSites, if_pos h, List.toFinset_cons] using Finset.insert_subset_insert v (ih v)
    · simp only [upSites,if_neg h,List.toFinset_cons]
      exact (ih v).trans (Finset.subset_insert _ _)

theorem up_balance {u v : Cell} {bad : Cell → Prop} {lo hi : ℤ} {l : List Cell}
    (hc : (u::l).IsChain (Climb bad lo hi)) (hN : (u::l).Nodup) (hE : (u::l).getLast? = some v) :
    v.2 - u.2 + l.length = 2*(upSites u l).card ∧ ∀ a ∈ upSites u l, bad a := by
  induction l generalizing u with
  | nil =>
    have : u = v := by simpa using hE
    subst v; simp [upSites]
  | cons z l ih =>
    have hstep := (List.isChain_cons_cons.mp hc).1
    obtain ⟨hbal,hbad⟩ := ih hc.tail (List.nodup_cons.mp hN).2 (by simpa using hE)
    have hn : z ∉ upSites z l := fun hz => (List.nodup_cons.mp (List.nodup_cons.mp hN).2).1
      (List.mem_toFinset.mp (upSites_subset z l hz))
    rcases hstep.2.2 with ⟨hup,hz⟩ | hdown
    · have h : u.2 < z.2 := by omega
      simp only [upSites, if_pos h, Finset.card_insert_of_notMem hn, List.length_cons, Nat.cast_add,
        Nat.cast_one, Finset.mem_insert, forall_eq_or_imp]
      exact ⟨by omega, hz, hbad⟩
    · have h : ¬u.2 < z.2 := by omega
      simp only [upSites, if_neg h, List.length_cons, Nat.cast_add, Nat.cast_one]
      exact ⟨by omega,hbad⟩

noncomputable def routes : ℕ → Cell → Finset (List Cell)
  | 0, _ => {[]}
  | n+1, u => (steps u).biUnion (fun v => (routes n v).image (List.cons v))

theorem route_count (n : ℕ) (u : Cell) : (routes n u).card ≤ 9^n := by
  induction n generalizing u with
  | zero => simp [routes]
  | succ n ih =>
    calc
      _ ≤ ∑ v ∈ steps u, ((routes n v).image (List.cons v)).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ steps u, 9^n := Finset.sum_le_sum (fun v _ => Finset.card_image_le.trans (ih v))
      _ = _ := by simp [Nat.pow_succ, Nat.mul_comm]

theorem route_of_steps {u : Cell} {l : List Cell}
    (hc : (u::l).IsChain (fun a b => b ∈ steps a)) : l ∈ routes l.length u := by
  induction l generalizing u with
  | nil => simp [routes]
  | cons z l ih =>
    have hs := (List.isChain_cons_cons.mp hc).1
    exact Finset.mem_biUnion.mpr ⟨z,hs,Finset.mem_image.mpr ⟨l,ih hc.tail,rfl⟩⟩

private lemma chain_is_route {u : Cell} {bad : Cell → Prop} {lo hi : ℤ} {l : List Cell}
    (hc : (u::l).IsChain (Climb bad lo hi)) : l ∈ routes l.length u :=
  route_of_steps (hc.imp (fun _ _ h => h.2.1))

/-- The probability that a specified column strip lacks a good Lipschitz crossing
is bounded by a geometric series in the height, times the number of possible seeds.
The finite-intersection hypothesis is later proved for real overlapping Poisson blocks. -/
theorem probability_no_surface {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (bad : Cell → Set Ω) (t : ℝ≥0∞) (ht : t ≤ 1)
    (hjoint : ∀ F : Finset Cell, μ (⋂ z ∈ F, bad z) ≤ t^(2*F.card))
    (lo hi : ℤ) (H : ℕ) :
    μ {ω | ¬∃ f : ℤ → ℕ,
      (∀ i ∈ Finset.Icc lo hi, 0 < f i ∧ f i ≤ H ∧ ω ∉ bad (i,(f i:ℤ))) ∧
      ∀ i ∈ Finset.Icc lo hi, ∀ j ∈ Finset.Icc lo hi, i-1 ≤ j → j ≤ i+1 → f i ≤ f j+1} ≤
      ((Finset.Icc lo hi).card : ℝ≥0∞) * ((9*t)^H * (1-9*t)⁻¹) := by
  classical
  let C := Finset.Icc lo hi
  let E (u : Cell) (n : ℕ) (l : List Cell) : Set Ω :=
    if n ≤ 2*(upSites u l).card then ⋂ z ∈ upSites u l, bad z else ∅
  have hp (u : Cell) (n : ℕ) (l : List Cell) : μ (E u n l) ≤ t^n := by
    by_cases h : n ≤ 2*(upSites u l).card
    · exact (show μ (E u n l) = μ (⋂ z ∈ upSites u l, bad z) by simp only [E,if_pos h]) ▸
        (hjoint _).trans (pow_le_pow_of_le_one (by positivity) ht h)
    · simp only [E,if_neg h,measure_empty,zero_le]
  have hc (u : Cell) (n : ℕ) : μ (⋃ l ∈ routes n u, E u n l) ≤ (9*t)^n := calc
    _ ≤ ∑ l ∈ routes n u, μ (E u n l) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _l ∈ routes n u, t^n := Finset.sum_le_sum (fun l _ => hp u n l)
    _ = ((routes n u).card : ℝ≥0∞)*t^n := by simp
    _ ≤ (9 : ℝ≥0∞)^n*t^n := by apply mul_le_mul_left; exact_mod_cast route_count n u
    _ = _ := (mul_pow _ _ _).symm
  let U (j : ℤ) := ⋃ d : ℕ, ⋃ l ∈ routes (H+d) (j,0), E (j,0) (H+d) l
  have hU (j : ℤ) : μ (U j) ≤ (9*t)^H * (1-9*t)⁻¹ := calc
    _ ≤ ∑' d : ℕ, μ (⋃ l ∈ routes (H+d) (j,0), E (j,0) (H+d) l) := measure_iUnion_le _
    _ ≤ ∑' d : ℕ, (9*t)^(H+d) := ENNReal.tsum_le_tsum fun d => hc (j,0) (H+d)
    _ = _ := by simp only [pow_add, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  refine le_trans (measure_mono (t := ⋃ j ∈ C, U j) ?_) ?_
  · intro ω hω
    by_contra hh
    apply hω
    apply good_surface_of_no_high_climb (fun z => ω ∈ bad z) lo hi H
    intro i _ hreach
    obtain ⟨j,hj,hwalk⟩ := hreach
    obtain ⟨l,hchain,hend,hnodup⟩ := simple_chain_of_reflTransGen hwalk
    have ⟨hbal,hbad⟩ := up_balance hchain hnodup hend
    change (H:ℤ)-0+l.length = 2*(upSites (j,0) l).card at hbal
    have hhcard : (upSites (j,0) l).card ≤ l.length :=
      (Finset.card_le_card (upSites_subset (j,0) l)).trans (List.toFinset_card_le l)
    have hlen : H+(l.length-H) = l.length := by omega
    have hmany : l.length ≤ 2*(upSites (j,0) l).card := by omega
    apply hh
    refine mem_iUnion₂.mpr ⟨j,hj, mem_iUnion.mpr ⟨l.length-H,?_⟩⟩
    rw [hlen]
    exact mem_iUnion₂.mpr ⟨l,chain_is_route hchain, by simpa only [E,if_pos hmany,mem_iInter] using hbad⟩
  · exact (measure_biUnion_finset_le C U).trans ((Finset.sum_le_sum (fun j _ => hU j)).trans_eq (by simp [C]))

end OMA.S_mo_128912.Lipschitz

namespace OMA.S_mo_128912.CoarseBlocks
open Set SimpleGraph PoissonPaths

/-- The quarter-unit square containing a point, using half-open integer sides. -/
noncomputable def quarterCell (x : Plane) : Cell := (⌊4*x 0⌋,⌊4*x 1⌋)

private lemma quarter_adjacent {x y : Plane} (h : quarterCell y ∈ steps (quarterCell x)) :
    dist x y < 1 := by
  have coord {a b : ℝ} (hab : ⌊4*a⌋-1 ≤ ⌊4*b⌋ ∧ ⌊4*b⌋ ≤ ⌊4*a⌋+1) : |a-b| < 1/2 := by
    have hlb : (⌊4*a⌋ : ℝ)-1 ≤ (⌊4*b⌋ : ℝ) := by exact_mod_cast hab.1
    have hub : (⌊4*b⌋ : ℝ) ≤ (⌊4*a⌋ : ℝ)+1 := by exact_mod_cast hab.2
    have ha := Int.floor_le (4*a)
    have ha' := Int.lt_floor_add_one (4*a)
    have hb := Int.floor_le (4*b)
    have hb' := Int.lt_floor_add_one (4*b)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  simp only [quarterCell, steps, Finset.mem_product, Finset.mem_Icc] at h
  have hx := coord h.1
  have hy := coord h.2
  have hs : dist x y ^ 2 = |x 0-y 0| ^ 2 + |x 1-y 1| ^ 2 := by
    simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]
  have hxx := sq_lt_sq' (lt_of_lt_of_le (by norm_num : (-(1/2) : ℝ) < 0) (abs_nonneg _)) hx
  have hyy := sq_lt_sq' (lt_of_lt_of_le (by norm_num : (-(1/2) : ℝ) < 0) (abs_nonneg _)) hy
  nlinarith [dist_nonneg (x := x) (y := y)]

def offset (a : Cell) {n m : ℕ} (i : Fin (n+1)) (j : Fin (m+1)) : Cell :=
  (a.1+i.val, a.2+j.val)

def quarterRectangle (a : Cell) (n m : ℕ) : Set Cell :=
  {z | ∃ (i : Fin (n+1)) (j : Fin (m+1)), z = offset a i j}

private lemma step_same (z : Cell) : z ∈ steps z := by
  simp only [steps, Finset.mem_product, Finset.mem_Icc]
  omega

/-- Every graph assigning a clique to each pair of touching filled tiles is
preconnected when all of its labels lie in a filled integer rectangle. -/
private theorem filled_rectangle {V : Type*} {G : SimpleGraph V} (label : V → Cell)
    (hstep : ∀ u v, label v ∈ steps (label u) → G.Reachable u v)
    (a : Cell) (n m : ℕ) (hh : ∀ i : Fin (n+1), ∀ j : Fin (m+1), ∃ v, label v = offset a i j)
    (hbox : ∀ u, label u ∈ quarterRectangle a n m) : G.Preconnected := by
  classical
  choose p hp using hh
  have horizontal (i : Fin n) (j : Fin (m+1)) : G.Reachable (p i.castSucc j) (p i.succ j) := by
    apply hstep
    rw [hp,hp]
    simp only [steps, offset, Finset.mem_product, Finset.mem_Icc, Fin.val_succ, Fin.val_castSucc,
      Nat.cast_add, Nat.cast_one]
    omega
  have vertical (i : Fin (n+1)) (j : Fin m) : G.Reachable (p i j.castSucc) (p i j.succ) := by
    apply hstep
    rw [hp,hp]
    simp only [steps, offset, Finset.mem_product, Finset.mem_Icc, Fin.val_succ, Fin.val_castSucc,
      Nat.cast_add, Nat.cast_one]
    omega
  have row (i : Fin (n+1)) : G.Reachable (p 0 0) (p i 0) := by
    induction i using Fin.induction with
    | zero => exact .rfl
    | succ i ih => exact ih.trans (horizontal i 0)
  have col (i : Fin (n+1)) (j : Fin (m+1)) : G.Reachable (p 0 0) (p i j) := by
    induction j using Fin.induction with
    | zero => exact row i
    | succ j ih => exact ih.trans (vertical i j)
  have all (u : V) : G.Reachable (p 0 0) u := by
    obtain ⟨i,j,hu⟩ := hbox u
    exact (col i j).trans (hstep _ _ (by rw [hu,hp]; exact step_same _))
  exact fun u v => (all u).symm.trans (all v)

/-- The induced Gilbert graph inside a rectangle of occupied quarter-squares
connects all of its points, using only vertices in that rectangle. -/
theorem connected_filled_quarterRectangle (s : Set Plane) (a : Cell) (n m : ℕ)
    (hh : ∀ i : Fin (n+1), ∀ j : Fin (m+1), ∃ v ∈ vertices s, quarterCell v = offset a i j) :
    ((gilbert s).induce {v : vertices s | quarterCell v.val ∈ quarterRectangle a n m}).Preconnected := by
  let R : Set (vertices s) := {v | quarterCell v.val ∈ quarterRectangle a n m}
  let label (v : R) := quarterCell v.val.val
  apply filled_rectangle label _ a n m _ (fun v => v.2)
  · intro u v hstep
    by_cases h : u = v
    · subst v; exact .rfl
    · have hn : u.val ≠ v.val := fun h' => h (Subtype.ext h')
      have he : ((gilbert s).induce R).Adj u v := ⟨hn, quarter_adjacent hstep⟩
      exact he.reachable
  · intro i j
    obtain ⟨v,hv,he⟩ := hh i j
    exact ⟨⟨⟨v,hv⟩,i,j,he⟩,he⟩

theorem quarterCell_of_mark {z : Cell} {u : Mark} {i : Fin 4 × Fin 4}
    (h : u ∈ microtile i) :
    quarterCell (position z u) = offset (4*z.1,4*z.2) i.1 i.2 := by
  have hw (a : ℤ) (v : unitInterval) (j : Fin 4) (hl : (j.val:ℝ)/4 < (v:ℝ))
      (hu : (v:ℝ) < ((j.val:ℝ)+1)/4) : ⌊4*((a:ℝ)+v)⌋ = 4*a+j.val := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  obtain ⟨h1,h2⟩ := h
  apply Prod.ext
  · apply hw z.1 u.1 i.1 h1.1
    have hh : (u.1:ℝ) < ((i.1.succ.val:ℕ):ℝ)/4 := h1.2
    simpa using hh
  · apply hw z.2 u.2 i.2 h2.1
    have hh : (u.2:ℝ) < ((i.2.succ.val:ℕ):ℝ)/4 := h2.2
    simpa using hh

/-- In the actual sample, absence of all sixteen local empty-tile events forces
every point of that original cell to connect internally. -/
theorem connected_dense_unit_cell (ω : Sample) (z : Cell)
    (hd : ∀ i, ω z ∉ misses (microtile i)) :
    ((gilbert (sites ω)).induce {v : vertices (sites ω) |
      quarterCell v.val ∈ quarterRectangle (4*z.1,4*z.2) 3 3}).Preconnected := by
  classical
  apply connected_filled_quarterRectangle
  intro i j
  have h := hd (i,j)
  change ¬∀ k : ℕ, k < (ω z).1 → (ω z).2 k ∉ microtile (i,j) at h
  push Not at h
  obtain ⟨k,hk,hm⟩ := h
  refine ⟨position z ((ω z).2 k), Or.inr ⟨z,k,hk,rfl⟩, quarterCell_of_mark hm⟩

end OMA.S_mo_128912.CoarseBlocks

namespace OMA.S_mo_128912.Lipschitz
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open CoarseBlocks PoissonPaths

def fatLocal (z : Cell) : Set (steps z → CellSample) :=
  ⋃ u : steps z, ⋃ i : Fin 4 × Fin 4, (fun c => c u) ⁻¹' misses (microtile i)

def fatBad (z : Cell) : Set Sample := readWindow (steps z) ⁻¹' fatLocal z

theorem not_fatBad_iff {ω : Sample} {z : Cell} :
    ω ∉ fatBad z ↔ ∀ u ∈ steps z, ∀ i, ω u ∉ misses (microtile i) := by
  simp only [fatBad, fatLocal, mem_preimage, mem_iUnion, not_exists, Subtype.forall, readWindow]

private theorem measurable_fatLocal (z : Cell) : MeasurableSet (fatLocal z) :=
  .iUnion fun u => .iUnion fun i => (measurable_pi_apply u) (measurableSet_misses (measurableSet_microtile i))

private lemma sample_cell_preserving (lam : ℝ≥0) (u : Cell) :
    MeasurePreserving (fun ω : Sample => ω u) (processLaw lam) (cellLaw lam) := by
  have : IsProbabilityMeasure (cellLaw lam) := by unfold cellLaw; infer_instance
  exact measurePreserving_eval_infinitePi (fun _ : Cell => cellLaw lam) u

private theorem fatBad_probability (lam : ℝ≥0) (z : Cell) :
    processLaw lam (fatBad z) ≤ ENNReal.ofReal (144*Real.exp (-(lam:ℝ)/16)) := by
  have he : fatBad z = ⋃ u : steps z, ⋃ i : Fin 4 × Fin 4,
      (fun ω : Sample => ω u.val) ⁻¹' misses (microtile i) := by
    ext ω; simp only [fatBad,fatLocal,mem_preimage,mem_iUnion,readWindow]
  rw [he]
  calc
    _ ≤ ∑ u : steps z, processLaw lam (⋃ i : Fin 4 × Fin 4, (fun ω : Sample => ω u.val) ⁻¹' misses (microtile i)) :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑ u : steps z, ∑ i : Fin 4 × Fin 4, processLaw lam ((fun ω : Sample => ω u.val) ⁻¹' misses (microtile i)) :=
      Finset.sum_le_sum (fun u _ => measure_iUnion_fintype_le _ _)
    _ = ∑ _u : steps z, ∑ _i : Fin 4 × Fin 4, ENNReal.ofReal (Real.exp (-(lam:ℝ)/16)) := by
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro i _
      rw [(sample_cell_preserving lam u.val).measure_preimage (measurableSet_misses (measurableSet_microtile i)).nullMeasurableSet,
        microtile_void]
    _ = _ := by simp [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 144), ← mul_assoc]; norm_num

private def mod3 (a : ℤ) : Fin 3 := ⟨(a % 3).toNat, by omega⟩
private def color9 (u : Cell) : Fin 9 := finProdFinEquiv (mod3 u.1,mod3 u.2)

private lemma disjoint9 {u v : Cell} (huv : u ≠ v) (he : color9 u = color9 v) : Disjoint (steps u) (steps v) := by
  have h := finProdFinEquiv.injective he
  have h1 : (u.1%3).toNat = (v.1%3).toNat := congrArg Fin.val (congrArg Prod.fst h)
  have h2 : (u.2%3).toNat = (v.2%3).toNat := congrArg Fin.val (congrArg Prod.snd h)
  apply Finset.disjoint_left.mpr
  intro z ha hb
  simp only [steps, Finset.mem_product, Finset.mem_Icc] at ha hb
  exact huv (Prod.ext (by omega) (by omega))

private theorem fatBad_small (lam : ℝ≥0) (hlam : 1008 ≤ (lam:ℝ)) (z : Cell) :
    processLaw lam (fatBad z) ≤ (1/18 : ℝ≥0∞)^18 := by
  refine (fatBad_probability lam z).trans ?_
  have hexp : (5/2 : ℝ)^63 ≤ Real.exp ((lam:ℝ)/16) := calc
    _ ≤ (Real.exp 1)^63 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
    _ = Real.exp 63 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hreal : 144*Real.exp (-(lam:ℝ)/16) ≤ (1/18:ℝ)^18 := by
    rw [show -(lam:ℝ)/16 = -((lam:ℝ)/16) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    calc
      (144:ℝ) ≤ (1/18:ℝ)^18*(5/2)^63 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
  exact (ENNReal.ofReal_le_ofReal hreal).trans_eq (by rw [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/18), ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<18)]; norm_num)

/-- Neighborhoods may overlap. Nine residue classes contain disjoint sets of the
actual Poisson cells, giving two powers of 1/18 per distinct prescribed bad site. -/
theorem dense_joint_1008 (lam : ℝ≥0) (hlam : 1008 ≤ (lam:ℝ)) (F : Finset Cell) :
    processLaw lam (⋂ z ∈ F, fatBad z) ≤ (1/18:ℝ≥0∞)^(2*F.card) := by
  classical
  by_cases hF : F.card = 0
  · simp [Finset.card_eq_zero.mp hF]
  obtain ⟨j,-,hj⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := F) (t := (Finset.univ : Finset (Fin 9))) (f := color9) (n := (F.card-1)/9)
    (fun _ _ => Finset.mem_univ _) (by simp; omega)
  let N := F.subtype (fun z => color9 z = j)
  have hc : N.card = (F.filter (fun z => color9 z = j)).card := by simp [N, Finset.subtype]
  have hN : 2*F.card ≤ 18*N.card := by rw [hc]; omega
  have hind : iIndepSet (fun u : {z : Cell // color9 z = j} => fatBad u.val) (processLaw lam) :=
    iIndepSet_windows lam (fun u : {z : Cell // color9 z = j} => steps u.val)
      (fun {u v} hn => disjoint9 (fun e => hn (Subtype.ext e)) (u.2.trans v.2.symm))
      (fun u => fatLocal u.val) (fun u => measurable_fatLocal u.val)
  calc
    _ ≤ processLaw lam (⋂ z ∈ N, fatBad z.val) := by
      apply measure_mono
      intro ω hh
      simp only [mem_iInter] at hh ⊢
      exact fun z hz => hh z (by simpa [N] using hz)
    _ = ∏ z ∈ N, processLaw lam (fatBad z.val) := hind.meas_biInter N
    _ ≤ ∏ _z ∈ N, (1/18 : ℝ≥0∞)^18 := Finset.prod_le_prod' (fun z _ => fatBad_small lam hlam z)
    _ = (1/18 : ℝ≥0∞)^(18*N.card) := by simp [pow_mul]
    _ ≤ _ := pow_le_pow_of_le_one (by positivity) (by norm_num) hN

theorem dense_joint (lam : ℝ≥0) (hlam : 1024 ≤ (lam:ℝ)) (F : Finset Cell) :
    processLaw lam (⋂ z ∈ F, fatBad z) ≤ (1/18:ℝ≥0∞)^(2*F.card) :=
  dense_joint_1008 lam (by linarith) F

/-- The tail is uniform under any injective reindexing of the Poisson cells,
including the four orientations of strips around the origin. -/
theorem dense_strip (lam : ℝ≥0) (hlam : 1024 ≤ (lam:ℝ)) (e : Cell → Cell) (he : Function.Injective e)
    (lo hi : ℤ) (H : ℕ) :
    processLaw lam {ω | ¬∃ f : ℤ → ℕ,
      (∀ i ∈ Finset.Icc lo hi, 0 < f i ∧ f i ≤ H ∧ ω ∉ fatBad (e (i,(f i:ℤ)))) ∧
      ∀ i ∈ Finset.Icc lo hi, ∀ j ∈ Finset.Icc lo hi, i-1 ≤ j → j ≤ i+1 → f i ≤ f j+1} ≤
      ((Finset.Icc lo hi).card : ℝ≥0∞)*((1/2:ℝ≥0∞)^H*2) := by
  have hF (F : Finset Cell) : processLaw lam (⋂ z ∈ F, fatBad (e z)) ≤ (1/18:ℝ≥0∞)^(2*F.card) := by
    have heq : (⋂ z ∈ F, fatBad (e z)) = ⋂ z ∈ F.image e, fatBad z := by
      ext ω
      simp only [mem_iInter, Finset.mem_image]
      constructor
      · rintro h _ ⟨z,hz,rfl⟩; exact h z hz
      · intro h z hz; exact h (e z) ⟨z,hz,rfl⟩
    rw [heq, ← Finset.card_image_of_injective F he]
    exact dense_joint lam hlam _
  have hh := probability_no_surface (processLaw lam) (fun z => fatBad (e z)) (1/18) (by norm_num) hF lo hi H
  have h9 : (9:ℝ≥0∞)*(1/18) = 1/2 := by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_div]
  have h2 : (1-(1/2:ℝ≥0∞))⁻¹ = 2 := by
    have hhalf : (1:ℝ≥0∞)-1/2 = 1/2 := by
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      rw [ENNReal.toReal_sub_of_le (by norm_num) (by finiteness)]
      norm_num [ENNReal.toReal_div]
    rw [hhalf]; simp
  rwa [h9,h2] at hh

end OMA.S_mo_128912.Lipschitz

namespace OMA.S_mo_128912.Lipschitz
open Set PoissonPaths

noncomputable abbrev Domain (n : ℤ) := Finset.Icc (-(3*n)) (3*n)

structure Line (n low high : ℤ) where
  atCol : ℤ → ℤ
  bound : ∀ i ∈ Domain n, low ≤ atCol i ∧ atCol i ≤ high
  lip : ∀ i ∈ Domain n, ∀ j ∈ Domain n, i-1 ≤ j → j ≤ i+1 → atCol i ≤ atCol j+1

structure Frame (n : ℤ) where
  north : Line n (n+1) (2*n)
  south : Line n (-(2*n)) (-n-1)
  east : Line n (n+1) (2*n)
  west : Line n (-(2*n)) (-n-1)

def Stroke {n lo hi : ℤ} (f : Line n lo hi) (horizontal : Bool) (j : ℤ) : Cell :=
  if horizontal then (j,f.atCol j) else (f.atCol j,j)

def LineTrace {n lo hi : ℤ} (f : Line n lo hi) (h : Bool) : Set Cell :=
  {z | ∃ i ∈ Domain n, z = Stroke f h i}

def Frame.boundary {n : ℤ} (F : Frame n) : Set Cell :=
  LineTrace F.north true ∪ LineTrace F.south true ∪ LineTrace F.east false ∪ LineTrace F.west false

def Frame.inside {n : ℤ} (F : Frame n) (z : Cell) : Prop :=
  z.1 ∈ Domain n ∧ z.2 ∈ Domain n ∧
    F.south.atCol z.1 < z.2 ∧ z.2 < F.north.atCol z.1 ∧
    F.west.atCol z.2 < z.1 ∧ z.1 < F.east.atCol z.2

private lemma interval_link {V : Type*} {R : V → V → Prop} (hrefl : ∀ u,R u u)
    (htrans : ∀ {u v w}, R u v → R v w → R u w) {a b : ℤ} (p : ℤ → V)
    (hstep : ∀ i, a ≤ i → i < b → R (p i) (p (i+1))) {i : ℤ} (hi : i ∈ Finset.Icc a b) :
    R (p a) (p i) := by
  obtain ⟨hl,hh⟩ := Finset.mem_Icc.mp hi
  obtain ⟨k,he⟩ : ∃ k : ℕ, i = a+k := ⟨(i-a).toNat, by omega⟩
  subst i
  clear hi hl
  induction k with
  | zero => simpa using hrefl (p a)
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc]
    exact htrans (ih (by omega)) (hstep _ (by omega) (by omega))

private lemma along {n lo hi : ℤ} (f : Line n lo hi) (b : Bool) (R : Cell → Cell → Prop)
    (hrefl : ∀ u,R u u) (htrans : ∀ {u v w}, R u v → R v w → R u w)
    (hlink : ∀ u ∈ LineTrace f b, ∀ v ∈ LineTrace f b, v ∈ steps u → R u v)
    {j : ℤ} (hj : j ∈ Domain n) : R (Stroke f b (-(3*n))) (Stroke f b j) := by
  apply interval_link hrefl htrans _ _ hj
  intro i hi hi'
  have hI : i ∈ Domain n := Finset.mem_Icc.mpr ⟨hi,by omega⟩
  have hJ : i+1 ∈ Domain n := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  apply hlink _ ⟨i,hI,rfl⟩ _ ⟨i+1,hJ,rfl⟩
  have h1 := f.lip i hI (i+1) hJ (by omega) (by omega)
  have h2 := f.lip (i+1) hJ i hI (by omega) (by omega)
  cases b <;> simp only [Stroke, Bool.false_eq_true, ↓reduceIte, steps, Finset.mem_product, Finset.mem_Icc] <;> omega

private lemma meet {n yl yu xl xu : ℤ} (f : Line n yl yu) (g : Line n xl xu)
    (hx : Finset.Icc xl xu ⊆ Domain n) (hy : Finset.Icc yl yu ⊆ Domain n) (hne : xl ≤ xu) :
    ∃ i ∈ Domain n, ∃ j ∈ Domain n, Stroke g false j ∈ steps (Stroke f true i) := by
  classical
  let T := (Finset.Icc xl xu).filter (fun i => g.atCol (f.atCol i) ≤ i)
  have hxu : xu ∈ Finset.Icc xl xu := Finset.mem_Icc.mpr ⟨hne,le_rfl⟩
  have hfty {i : ℤ} (hi : i ∈ Domain n) : f.atCol i ∈ Domain n := hy (Finset.mem_Icc.mpr (f.bound i hi))
  have hT : T.Nonempty := ⟨xu,Finset.mem_filter.mpr ⟨hxu,(g.bound _ (hfty (hx hxu))).2⟩⟩
  let i := T.min' hT
  have hmem : i ∈ T := Finset.min'_mem _ _
  obtain ⟨hbox,hlo⟩ := Finset.mem_filter.mp hmem
  have hi := hx hbox
  have hprev : i ≤ g.atCol (f.atCol i)+1 := by
    by_cases he : i = xl
    · have := (g.bound _ (hfty hi)).1; omega
    have hh := Finset.mem_Icc.mp hbox
    have hB : i-1 ∈ Finset.Icc xl xu := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    have hy' : ¬g.atCol (f.atCol (i-1)) ≤ i-1 := fun hbad => by
      have := Finset.min'_le T (i-1) (Finset.mem_filter.mpr ⟨hB,hbad⟩)
      change i ≤ i-1 at this
      omega
    have h1 := f.lip i hi (i-1) (hx hB) (by omega) (by omega)
    have h2 := f.lip (i-1) (hx hB) i hi (by omega) (by omega)
    have := g.lip _ (hfty (hx hB)) _ (hfty hi) (by omega) (by omega)
    omega
  refine ⟨i,hi,f.atCol i,hfty hi,?_⟩
  simp only [Stroke, Bool.false_eq_true, ↓reduceIte, steps, Finset.mem_product, Finset.mem_Icc]
  omega

theorem Frame.boundary_connected {n : ℤ} (hn : 0 < n) (F : Frame n) (R : Cell → Cell → Prop)
    (hrefl : ∀ u,R u u) (hsymm : ∀ {u v}, R u v → R v u)
    (htrans : ∀ {u v w}, R u v → R v w → R u w)
    (hlink : ∀ u ∈ F.boundary, ∀ v ∈ F.boundary, v ∈ steps u → R u v) :
    ∃ a ∈ F.boundary, ∀ z ∈ F.boundary, R a z := by
  let j := -(3*n)
  have hj : j ∈ Domain n := Finset.mem_Icc.mpr ⟨le_rfl, by dsimp [j]; omega⟩
  have hN : LineTrace F.north true ⊆ F.boundary := by intro z hz; exact Or.inl (Or.inl (Or.inl hz))
  have hS : LineTrace F.south true ⊆ F.boundary := by intro z hz; exact Or.inl (Or.inl (Or.inr hz))
  have hE : LineTrace F.east false ⊆ F.boundary := by intro z hz; exact Or.inl (Or.inr hz)
  have hW : LineTrace F.west false ⊆ F.boundary := by intro z hz; exact Or.inr hz
  have hA {l u : ℤ} (f : Line n l u) (b : Bool) (hs : LineTrace f b ⊆ F.boundary) {i : ℤ}
      (hi : i ∈ Domain n) : R (Stroke f b j) (Stroke f b i) :=
    along f b R hrefl @htrans (fun z hz v hv => hlink z (hs hz) v (hs hv)) hi
  have hp : Finset.Icc (n+1) (2*n) ⊆ Domain n := by intro i hi; simp only [Domain,Finset.mem_Icc] at hi ⊢; omega
  have hm : Finset.Icc (-(2*n)) (-n-1) ⊆ Domain n := by intro i hi; simp only [Domain,Finset.mem_Icc] at hi ⊢; omega
  have bridge {yl yu xl xu : ℤ} (f : Line n yl yu) (g : Line n xl xu)
      (hf : LineTrace f true ⊆ F.boundary) (hg : LineTrace g false ⊆ F.boundary)
      (hxl : Finset.Icc xl xu ⊆ Domain n) (hyl : Finset.Icc yl yu ⊆ Domain n) (hne : xl ≤ xu) :
      R (Stroke f true j) (Stroke g false j) := by
    obtain ⟨i,hi,k,hk,hs⟩ := meet f g hxl hyl hne
    exact htrans (hA f true hf hi) (htrans (hlink _ (hf ⟨i,hi,rfl⟩) _ (hg ⟨k,hk,rfl⟩) hs)
      (hsymm (hA g false hg hk)))
  have hNE := bridge F.north F.east hN hE hp hp (by omega)
  have hNW := bridge F.north F.west hN hW hm hp (by omega)
  have hSE := bridge F.south F.east hS hE hp hm (by omega)
  refine ⟨Stroke F.north true j, hN ⟨j,hj,rfl⟩,?_⟩
  rintro z (((⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩) | ⟨i,hi,rfl⟩) | ⟨i,hi,rfl⟩)
  · exact hA F.north true hN hi
  · exact htrans (htrans hNE (hsymm hSE)) (hA F.south true hS hi)
  · exact htrans hNE (hA F.east false hE hi)
  · exact htrans hNW (hA F.west false hW hi)

theorem Frame.inner_inside {n : ℤ} (_hn : 0 < n) (F : Frame n) {z : Cell}
    (hz : -n ≤ z.1 ∧ z.1 ≤ n ∧ -n ≤ z.2 ∧ z.2 ≤ n) : F.inside z := by
  have hi : z.1 ∈ Domain n := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hj : z.2 ∈ Domain n := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hN := F.north.bound _ hi
  have hS := F.south.bound _ hi
  have hE := F.east.bound _ hj
  have hW := F.west.bound _ hj
  exact ⟨hi,hj,by omega,by omega,by omega,by omega⟩

theorem Frame.boundary_in_domain {n : ℤ} (hn : 0 < n) (F : Frame n) {z : Cell} (hz : z ∈ F.boundary) :
    z.1 ∈ Domain n ∧ z.2 ∈ Domain n := by
  rcases hz with (((⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩) | ⟨i,hi,rfl⟩) | ⟨i,hi,rfl⟩)
  · exact ⟨hi,Finset.mem_Icc.mpr (by have h := F.north.bound i hi; change -(3*n) ≤ F.north.atCol i ∧ F.north.atCol i ≤ 3*n; omega)⟩
  · exact ⟨hi,Finset.mem_Icc.mpr (by have h := F.south.bound i hi; change -(3*n) ≤ F.south.atCol i ∧ F.south.atCol i ≤ 3*n; omega)⟩
  · exact ⟨Finset.mem_Icc.mpr (by have h := F.east.bound i hi; change -(3*n) ≤ F.east.atCol i ∧ F.east.atCol i ≤ 3*n; omega),hi⟩
  · exact ⟨Finset.mem_Icc.mpr (by have h := F.west.bound i hi; change -(3*n) ≤ F.west.atCol i ∧ F.west.atCol i ≤ 3*n; omega),hi⟩

theorem Frame.boundary_hit {n : ℤ} (_hn : 0 < n) (F : Frame n) {u v : Cell}
    (hu : F.inside u) (hv : ¬F.inside v) (hstep : v ∈ steps u) :
    ∃ z ∈ F.boundary, v ∈ steps z := by
  obtain ⟨hui,huj,hs,hnorth,hw,he⟩ := hu
  have hrN := F.north.bound _ hui
  have hrS := F.south.bound _ hui
  have hrE := F.east.bound _ huj
  have hrW := F.west.bound _ huj
  simp only [steps,Finset.mem_product,Finset.mem_Icc] at hstep
  have hvi : v.1 ∈ Domain n := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hvj : v.2 ∈ Domain n := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have dd : v.2 ≤ F.south.atCol v.1 ∨ F.north.atCol v.1 ≤ v.2 ∨
      v.1 ≤ F.west.atCol v.2 ∨ F.east.atCol v.2 ≤ v.1 := by
    by_contra! h
    exact hv ⟨hvi,hvj,by omega,by omega,by omega,by omega⟩
  rcases dd with h | h | h | h
  · refine ⟨Stroke F.south true v.1, Or.inl (Or.inl (Or.inr ⟨v.1,hvi,rfl⟩)), ?_⟩
    have hh := F.south.lip _ hvi _ hui (by omega) (by omega)
    simp only [Stroke,↓reduceIte,steps,Finset.mem_product,Finset.mem_Icc]; omega
  · refine ⟨Stroke F.north true v.1, Or.inl (Or.inl (Or.inl ⟨v.1,hvi,rfl⟩)), ?_⟩
    have hh := F.north.lip _ hui _ hvi (by omega) (by omega)
    simp only [Stroke,↓reduceIte,steps,Finset.mem_product,Finset.mem_Icc]; omega
  · refine ⟨Stroke F.west false v.2, Or.inr ⟨v.2,hvj,rfl⟩, ?_⟩
    have hh := F.west.lip _ hvj _ huj (by omega) (by omega)
    simp only [Stroke,Bool.false_eq_true,↓reduceIte,steps,Finset.mem_product,Finset.mem_Icc]; omega
  · refine ⟨Stroke F.east false v.2, Or.inl (Or.inr ⟨v.2,hvj,rfl⟩), ?_⟩
    have hh := F.east.lip _ huj _ hvj (by omega) (by omega)
    simp only [Stroke,Bool.false_eq_true,↓reduceIte,steps,Finset.mem_product,Finset.mem_Icc]; omega

end OMA.S_mo_128912.Lipschitz

namespace OMA.S_mo_128912.Lipschitz
open MeasureTheory Filter Set
open scoped ENNReal NNReal

def orient (n : ℕ) (axis positive : Bool) (z : Cell) : Cell :=
  let h := if positive then (n:ℤ)+z.2 else -(n:ℤ)-z.2
  if axis then (z.1,h) else (h,z.1)

private theorem orient_injective (n : ℕ) (a b : Bool) : Function.Injective (orient n a b) := by
  rintro ⟨u,v⟩ ⟨t,w⟩ h
  cases a <;> cases b <;> simp only [orient, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h ⊢ <;> omega

private def SideOK (n : ℕ) (a b : Bool) (ω : Sample) : Prop :=
  ∃ f : ℤ → ℕ,
    (∀ i ∈ Domain (n:ℤ), 0 < f i ∧ f i ≤ n ∧ ω ∉ fatBad (orient n a b (i,(f i:ℤ)))) ∧
      ∀ i ∈ Domain (n:ℤ), ∀ j ∈ Domain (n:ℤ), i-1 ≤ j → j ≤ i+1 → f i ≤ f j+1

private theorem posLine {n : ℕ} {a : Bool} {ω : Sample} (h : SideOK n a true ω) :
    ∃ f : Line n ((n:ℤ)+1) (2*(n:ℤ)), ∀ z ∈ LineTrace f a, ω ∉ fatBad z := by
  obtain ⟨v,hv,hl⟩ := h
  let f : Line n ((n:ℤ)+1) (2*(n:ℤ)) :=
    ⟨fun i => (n:ℤ)+v i, fun i hi => by have hh := hv i hi; omega,
      fun i hi j hj h1 h2 => by have hh := hl i hi j hj h1 h2; omega⟩
  refine ⟨f,?_⟩
  rintro z ⟨i,hi,rfl⟩
  cases a <;> exact (hv i hi).2.2

private theorem negLine {n : ℕ} {a : Bool} {ω : Sample} (h : SideOK n a false ω) :
    ∃ f : Line n (-(2*(n:ℤ))) (-(n:ℤ)-1), ∀ z ∈ LineTrace f a, ω ∉ fatBad z := by
  obtain ⟨v,hv,hl⟩ := h
  let f : Line n (-(2*(n:ℤ))) (-(n:ℤ)-1) :=
    ⟨fun i => -(n:ℤ)-v i, fun i hi => by have hh := hv i hi; omega,
      fun i hi j hj h1 h2 => by have hh := hl j hj i hi (by omega) (by omega); omega⟩
  refine ⟨f,?_⟩
  rintro z ⟨i,hi,rfl⟩
  cases a <;> exact (hv i hi).2.2

theorem frame_probability (lam : ℝ≥0) (hlam : 1024 ≤ (lam:ℝ)) (n : ℕ) :
    processLaw lam {ω | ¬∃ F : Frame (n:ℤ), ∀ z ∈ F.boundary, ω ∉ fatBad z} ≤
      ((4*(6*n+1) : ℕ) : ℝ≥0∞) * ((1/2:ℝ≥0∞)^n*2) := by
  let E (p : Bool × Bool) := {ω | ¬SideOK n p.1 p.2 ω}
  have hcard : (Domain (n:ℤ)).card = 6*n+1 := by
    rw [Domain,Int.card_Icc]
    rw [show 3*(n:ℤ)+1- -(3*(n:ℤ)) = ((6*n+1:ℕ):ℤ) by push_cast; ring, Int.toNat_natCast]
  have hp (p : Bool × Bool) : processLaw lam (E p) ≤ ((6*n+1:ℕ):ℝ≥0∞)* ((1/2:ℝ≥0∞)^n*2) := by
    rw [← hcard]
    unfold E SideOK Domain
    exact dense_strip lam hlam (orient n p.1 p.2) (orient_injective n _ _)
      (-(3*(n:ℤ))) (3*(n:ℤ)) n
  calc
    _ ≤ processLaw lam (⋃ p, E p) := by
      apply measure_mono
      intro ω hω
      by_contra h
      apply hω
      have hgood (a b : Bool) : SideOK n a b ω := by
        by_contra hb
        exact h (mem_iUnion.mpr ⟨(a,b),hb⟩)
      obtain ⟨N,hN⟩ := posLine (hgood true true)
      obtain ⟨S,hS⟩ := negLine (hgood true false)
      obtain ⟨E,hE⟩ := posLine (hgood false true)
      obtain ⟨W,hW⟩ := negLine (hgood false false)
      refine ⟨⟨N,S,E,W⟩,?_⟩
      rintro z (((h | h) | h) | h)
      exacts [hN z h,hS z h,hE z h,hW z h]
    _ ≤ ∑ p, processLaw lam (E p) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : Bool × Bool, ((6*n+1:ℕ):ℝ≥0∞) * ((1/2:ℝ≥0∞)^n*2) :=
      Finset.sum_le_sum (fun p _ => hp p)
    _ = _ := by simp [← mul_assoc]

end OMA.S_mo_128912.Lipschitz

namespace OMA.S_mo_128912.Lipschitz
open Set SimpleGraph PoissonPaths CoarseBlocks

noncomputable def unitCell (x : Plane) : Cell := (⌊x 0⌋,⌊x 1⌋)

private lemma quarter_bounds (v : ℝ) : 4*⌊v⌋ ≤ ⌊4*v⌋ ∧ ⌊4*v⌋ < 4*⌊v⌋+4 := by
  constructor
  · apply Int.le_floor.mpr
    push_cast
    linarith [Int.floor_le v]
  · apply Int.floor_lt.mpr
    push_cast
    linarith [Int.lt_floor_add_one v]

private abbrev base (z : Cell) : Cell := (4*(z.1-1),4*(z.2-1))

theorem in_quarterBox_iff {x : Plane} {z : Cell} :
    quarterCell x ∈ quarterRectangle (base z) 11 11 ↔ unitCell x ∈ steps z := by
  have h0 := quarter_bounds (x 0)
  have h1 := quarter_bounds (x 1)
  constructor
  · rintro ⟨i,j,hij⟩
    have hi := congrArg Prod.fst hij
    have hj := congrArg Prod.snd hij
    change ⌊4*x 0⌋ = 4*(z.1-1)+i.val at hi
    change ⌊4*x 1⌋ = 4*(z.2-1)+j.val at hj
    have hi' := i.isLt
    have hj' := j.isLt
    simp only [unitCell,steps,Finset.mem_product,Finset.mem_Icc]
    omega
  · intro h
    simp only [unitCell,steps,Finset.mem_product,Finset.mem_Icc] at h
    let i : Fin 12 := ⟨(⌊4*x 0⌋-4*(z.1-1)).toNat,by omega⟩
    let j : Fin 12 := ⟨(⌊4*x 1⌋-4*(z.2-1)).toNat,by omega⟩
    refine ⟨i,j,Prod.ext ?_ ?_⟩
    · change ⌊4*x 0⌋ = 4*(z.1-1) + ((⌊4*x 0⌋-4*(z.1-1)).toNat:ℤ)
      omega
    · change ⌊4*x 1⌋ = 4*(z.2-1) + ((⌊4*x 1⌋-4*(z.2-1)).toNat:ℤ)
      omega

private theorem occupied_quarter {ω : Sample} {z : Cell} (hg : ω ∉ fatBad z)
    (i j : Fin 12) : ∃ v ∈ sites ω, quarterCell v = offset (base z) i j := by
  let u : Cell := (z.1-1 + i.val/4, z.2-1 + j.val/4)
  have hi := i.isLt
  have hj := j.isLt
  have hu : u ∈ steps z := by
    simp only [u,steps,Finset.mem_product,Finset.mem_Icc]
    omega
  let ti : Fin 4 := ⟨i.val%4,by omega⟩
  let tj : Fin 4 := ⟨j.val%4,by omega⟩
  have h := not_fatBad_iff.mp hg u hu (ti,tj)
  change ¬∀ k : ℕ, k < (ω u).1 → (ω u).2 k ∉ microtile (ti,tj) at h
  push Not at h
  obtain ⟨k,hk,hm⟩ := h
  refine ⟨position u ((ω u).2 k),⟨u,k,hk,rfl⟩,(quarterCell_of_mark hm).trans ?_⟩
  apply Prod.ext
  · change 4*(z.1-1 + (i.val:ℤ)/4) + ((i.val%4:ℕ):ℤ) = 4*(z.1-1)+i.val
    omega
  · change 4*(z.2-1 + (j.val:ℤ)/4) + ((j.val%4:ℕ):ℤ) = 4*(z.2-1)+j.val
    omega

theorem fat_good_center {ω : Sample} {z : Cell} (hg : ω ∉ fatBad z) :
    ∃ v ∈ sites ω, unitCell v = z := by
  obtain ⟨v,hv,he⟩ := occupied_quarter hg 4 4
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  change ⌊4*v 0⌋ = 4*(z.1-1) + 4 at h1
  change ⌊4*v 1⌋ = 4*(z.2-1) + 4 at h2
  have hx := quarter_bounds (v 0)
  have hy := quarter_bounds (v 1)
  exact ⟨v,hv,Prod.ext (show ⌊v 0⌋ = z.1 by omega) (show ⌊v 1⌋ = z.2 by omega)⟩

/-- Every point whose original unit cell is within one of a good site can use
the fully occupied quarter-grid inside those nine cells. -/
theorem fat_good_reach {ω : Sample} {z : Cell} (hg : ω ∉ fatBad z)
    (K : Set (vertices (sites ω))) (hK : ∀ u : vertices (sites ω), unitCell u.val ∈ steps z → u ∈ K)
    (u v : K) (hu : unitCell u.val.val ∈ steps z) (hv : unitCell v.val.val ∈ steps z) :
    ((gilbert (sites ω)).induce K).Reachable u v := by
  let T : Set (vertices (sites ω)) := {v | quarterCell v.val ∈ quarterRectangle (base z) 11 11}
  have hfill : ∀ i : Fin 12, ∀ j : Fin 12, ∃ p ∈ vertices (sites ω), quarterCell p = offset (base z) i j := by
    intro i j
    obtain ⟨p,hp,he⟩ := occupied_quarter hg i j
    exact ⟨p,Or.inr hp,he⟩
  have hsub : T ⊆ K := fun p hp => hK p (in_quarterBox_iff.mp hp)
  have hr := connected_filled_quarterRectangle (sites ω) (base z) 11 11 hfill
    ⟨u.val,in_quarterBox_iff.mpr hu⟩ ⟨v.val,in_quarterBox_iff.mpr hv⟩
  exact hr.map ((gilbert (sites ω)).induceHomOfLE hsub).toHom

theorem unitCell_step {x y : Plane} (h : dist x y < 1) : unitCell y ∈ steps (unitCell x) := by
  apply cell_step_of_dist _ _ h
  all_goals
    constructor
    · exact Int.floor_le _
    constructor
    · exact (Int.lt_floor_add_one _).le
    constructor
    · exact Int.floor_le _
    · exact (Int.lt_floor_add_one _).le

end OMA.S_mo_128912.Lipschitz

namespace OMA.S_mo_128912.Lipschitz
open Set SimpleGraph PoissonPaths CoarseBlocks

def largeBox (s : Set Plane) (n : ℤ) : Set (vertices s) :=
  {u | -(3*n+1) ≤ (unitCell u.val).1 ∧ (unitCell u.val).1 ≤ 3*n+1 ∧
       -(3*n+1) ≤ (unitCell u.val).2 ∧ (unitCell u.val).2 ≤ 3*n+1}

private lemma self_step (z : Cell) : z ∈ steps z := by
  simp only [steps,Finset.mem_product,Finset.mem_Icc]
  omega

private theorem inside_box {s : Set Plane} {n : ℤ} {F : Frame n} {p : vertices s}
    (h : F.inside (unitCell p.val)) : p ∈ largeBox s n := by
  have hx := Finset.mem_Icc.mp h.1
  have hy := Finset.mem_Icc.mp h.2.1
  change -(3*n+1) ≤ _ ∧ _ ≤ 3*n+1 ∧ -(3*n+1) ≤ _ ∧ _ ≤ 3*n+1
  omega

/-- Any global walk whose endpoints are inside the frame can be replaced by a
walk inside the large box. Every exit joins the same bounded connected component. -/
theorem bounded_reachable {ω : Sample} {n : ℤ} (hn : 0 < n) (F : Frame n)
    (hg : ∀ z ∈ F.boundary, ω ∉ fatBad z)
    {a b : vertices (sites ω)} (ha : F.inside (unitCell a.val)) (hb : F.inside (unitCell b.val))
    (hr : (gilbert (sites ω)).Reachable a b) :
    ((gilbert (sites ω)).induce (largeBox (sites ω) n)).Reachable
      ⟨a,inside_box ha⟩ ⟨b,inside_box hb⟩ := by
  classical
  let G := gilbert (sites ω)
  let K := largeBox (sites ω) n
  have hK {z : Cell} (hz : z ∈ F.boundary) (u : vertices (sites ω)) (hu : unitCell u.val ∈ steps z) : u ∈ K := by
    obtain ⟨hx,hy⟩ := F.boundary_in_domain hn hz
    simp only [Domain,Finset.mem_Icc] at hx hy
    simp only [steps,Finset.mem_product,Finset.mem_Icc] at hu
    change -(3*n+1) ≤ _ ∧ _ ≤ 3*n+1 ∧ -(3*n+1) ≤ _ ∧ _ ≤ 3*n+1
    omega
  have repr {z : Cell} (hz : z ∈ F.boundary) : ∃ w : K, unitCell w.val.val = z := by
    obtain ⟨p,hp,he⟩ := fat_good_center (hg z hz)
    let v : vertices (sites ω) := ⟨p, Or.inr hp⟩
    exact ⟨⟨v,hK hz v (he.symm ▸ self_step z)⟩,he⟩
  let atZ (z : Cell) : K := if hz : z ∈ F.boundary then (repr hz).choose else ⟨a,inside_box ha⟩
  have atZ_cell {z : Cell} (hz : z ∈ F.boundary) : unitCell (atZ z).val.val = z := by
    simp only [atZ,dif_pos hz]; exact (repr hz).choose_spec
  let R (z u : Cell) := (G.induce K).Reachable (atZ z) (atZ u)
  obtain ⟨anchor, -, connected⟩ := F.boundary_connected hn R (fun _ => .rfl)
    (fun h => SimpleGraph.Reachable.symm h) (fun h h' => SimpleGraph.Reachable.trans h h') (by
      intro z hz v hv hstep
      exact fat_good_reach (hg z hz) K (hK hz) _ _ (by rw [atZ_cell hz]; exact self_step _)
        (by rwa [atZ_cell hv]))
  let I : Set (vertices (sites ω)) := {p | F.inside (unitCell p.val)}
  let project (v : vertices (sites ω)) : K := if hv : v ∈ I then ⟨v, inside_box hv⟩ else atZ anchor
  have cross {v w : vertices (sites ω)} (hv : v ∈ I) (hw : w ∉ I) (h : G.Adj v w) :
      (G.induce K).Reachable ⟨v,inside_box hv⟩ (atZ anchor) := by
    obtain ⟨z,hz,hstep⟩ := F.boundary_hit hn hv hw (unitCell_step h.2)
    have hwK := hK hz w hstep
    have edge : (G.induce K).Adj ⟨v,inside_box hv⟩ ⟨w,hwK⟩ := h
    have near := fat_good_reach (hg z hz) K (hK hz) ⟨w,hwK⟩ (atZ z) hstep
      (by rw [atZ_cell hz]; exact self_step _)
    exact edge.reachable.trans (near.trans (connected z hz).symm)
  have edge {u v : vertices (sites ω)} (h : G.Adj u v) : (G.induce K).Reachable (project u) (project v) := by
    by_cases hu : u ∈ I <;> by_cases hv : v ∈ I <;> simp only [project,hu,hv,dif_pos]
    · exact (show (G.induce K).Adj ⟨u,inside_box hu⟩ ⟨v,inside_box hv⟩ from h).reachable
    · exact cross hu hv h
    · exact (cross hv hu h.symm).symm
    · exact .rfl
  have lift {u v : vertices (sites ω)} (w : G.Walk u v) : (G.induce K).Reachable (project u) (project v) := by
    induction w with
    | nil => exact .rfl
    | cons h _ ih => exact (edge h).trans ih
  obtain ⟨w⟩ := hr
  exact (show (G.induce K).Reachable (project a) (project b) from lift w) |>
    (by simpa only [project, dif_pos (show a ∈ I from ha), dif_pos (show b ∈ I from hb)] using ·)

end OMA.S_mo_128912.Lipschitz

/-! Unconditional high-intensity tail for *all* connected endpoints in a disk. -/
namespace OMA.S_mo_128912.Lipschitz

open MeasureTheory Set SimpleGraph
open scoped ENNReal NNReal
open CoarseBlocks

private noncomputable def windowTiles (n : ℕ) : Finset Cell :=
  (Finset.Icc (-(6*(n:ℤ))-4) (6*(n:ℤ)+5)) ×ˢ
    (Finset.Icc (-(6*(n:ℤ))-4) (6*(n:ℤ)+5))

private theorem windowTiles_card (n : ℕ) : (windowTiles n).card = (12*n+10)^2 := by
  simp only [windowTiles,Finset.card_product,Int.card_Icc]
  rw [show 6*(n:ℤ)+5+1- (-(6*(n:ℤ))-4) = ((12*n+10:ℕ):ℤ) by push_cast; ring]
  simp only [Int.toNat_natCast,pow_two]

private theorem halfCell_in_window {s : Set Plane} {n : ℕ} {u : vertices s} (hu : u ∈ largeBox s n) :
    halfCell u.val ∈ windowTiles n := by
  have half (v : ℝ) : 2*⌊v⌋ ≤ ⌊2*v⌋ ∧ ⌊2*v⌋ < 2*⌊v⌋+2 := by
    constructor
    · apply Int.le_floor.mpr
      push_cast
      linarith [Int.floor_le v]
    · apply Int.floor_lt.mpr
      push_cast
      linarith [Int.lt_floor_add_one v]
  change -(3*(n:ℤ)+1) ≤ ⌊u.val 0⌋ ∧ ⌊u.val 0⌋ ≤ 3*(n:ℤ)+1 ∧
    -(3*(n:ℤ)+1) ≤ ⌊u.val 1⌋ ∧ ⌊u.val 1⌋ ≤ 3*(n:ℤ)+1 at hu
  simp only [halfCell,windowTiles,Finset.mem_product,Finset.mem_Icc]
  have h0 := half (u.val 0)
  have h1 := half (u.val 1)
  omega

private theorem coord_in_disk {x : Plane} {n : ℕ} (h : dist 0 x ≤ (n:ℝ)) :
    -(n:ℤ) ≤ (unitCell x).1 ∧ (unitCell x).1 ≤ n ∧ -(n:ℤ) ≤ (unitCell x).2 ∧ (unitCell x).2 ≤ n := by
  have hi (i : Fin 2) : -(n:ℤ) ≤ ⌊x i⌋ ∧ ⌊x i⌋ ≤ n := by
    have hh := (PiLp.dist_apply_le (0 : Plane) x i).trans h
    have habs : |x i| ≤ (n:ℝ) := by simpa [Real.dist_eq] using hh
    obtain ⟨hl,hu⟩ := abs_le.mp habs
    constructor
    · exact Int.le_floor.mpr (by simpa using hl)
    · exact Int.floor_le_iff.mpr (by push_cast; linarith)
  exact ⟨(hi 0).1,(hi 0).2,(hi 1).1,(hi 1).2⟩

private theorem frame_hops {ω : Sample} {n : ℕ} (hn : 0 < n) (F : Frame (n:ℤ))
    (hg : ∀ z ∈ F.boundary, ω ∉ fatBad z) {x : Plane} (hx : dist 0 x ≤ (n:ℝ)) :
    (hops (sites ω) x).toNat < 2*(12*n+10)^2 := by
  classical
  have hpos : 0 < 2*(12*n+10)^2 := by positivity
  by_cases hmem : x ∈ vertices (sites ω)
  · by_cases htop : hops (sites ω) x = ⊤
    · simpa [htop] using hpos
    let a : vertices (sites ω) := ⟨0,Set.mem_insert _ _⟩
    let b : vertices (sites ω) := ⟨x,hmem⟩
    have hr : (gilbert (sites ω)).Reachable a b :=
      SimpleGraph.edist_ne_top_iff_reachable.mp (by simpa only [hops,dif_pos hmem] using htop)
    have ha := F.inner_inside (by exact_mod_cast hn) (coord_in_disk (x := 0) (n := n) (by simp))
    have hb := F.inner_inside (by exact_mod_cast hn) (coord_in_disk hx)
    obtain ⟨p⟩ := bounded_reachable (by exact_mod_cast hn) F hg (a := a) (b := b) ha hb hr
    let G := gilbert (sites ω)
    let K := largeBox (sites ω) n
    let f : (G.induce K) →g G := ⟨Subtype.val,fun h => h⟩
    have hbound := hops_lt_twice_halfCells hmem (p.map f) (windowTiles n) (by
      intro u hu
      rw [SimpleGraph.Walk.support_map] at hu
      obtain ⟨u,-,rfl⟩ := List.mem_map.mp hu
      exact halfCell_in_window u.2)
    rw [windowTiles_card] at hbound
    cases he : hops (sites ω) x using ENat.recTopCoe with
    | top => exact (htop he).elim
    | coe d =>
      rw [he] at hbound
      exact_mod_cast hbound
  · simpa [hops,hmem] using hpos

/-- All endpoints in the Euclidean radius-n disk are handled on a single
sample event. Infinity contributes zero through the original toNat convention. -/
theorem high_intensity_window_tail (lam : ℝ≥0) (hlam : 1024 ≤ (lam:ℝ)) (n : ℕ) (hn : 0 < n) :
    processLaw lam {ω | ∃ x : Plane, dist 0 x ≤ (n:ℝ) ∧
      2*(12*n+10)^2 ≤ (hops (sites ω) x).toNat} ≤
      ((4*(6*n+1):ℕ):ℝ≥0∞)*((1/2:ℝ≥0∞)^n*2) := by
  refine le_trans (measure_mono ?_) (frame_probability lam hlam n)
  rintro ω ⟨x,hx,hlarge⟩ ⟨F,hF⟩
  exact (not_lt_of_ge hlarge) (frame_hops hn F hF hx)

/-- Measurability of the simultaneous exceptional event, despite the apparent
quantification over the whole Euclidean disk. -/
theorem measurableSet_window_tail (n : ℕ) :
    MeasurableSet {ω | ∃ x : Plane, dist 0 x ≤ (n:ℝ) ∧
      2*(12*n+10)^2 ≤ (hops (sites ω) x).toNat} := by
  classical
  let k := 2*(12*n+10)^2
  have hk : 0 < k := by dsimp [k]; positivity
  have heq : {ω | ∃ x : Plane, dist 0 x ≤ (n:ℝ) ∧ k ≤ (hops (sites ω) x).toNat} =
      ⋃ i : VertexLabel, {ω | dist 0 (labelPoint i ω) ≤ (n:ℝ) ∧ k ≤ (hops (sites ω) (labelPoint i ω)).toNat} := by
    ext ω
    constructor
    · rintro ⟨x,hx,hl⟩
      have hm : x ∈ vertices (sites ω) := by
        by_contra hh
        simp [hops,hh] at hl
        omega
      obtain ⟨i,hi⟩ := (exists_labelPoint_iff ω x).mpr hm
      exact mem_iUnion.mpr ⟨i,by simpa [hi] using And.intro hx hl⟩
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact ⟨labelPoint i ω,hi⟩
  change MeasurableSet {ω | ∃ x : Plane, dist 0 x ≤ (n:ℝ) ∧ k ≤ (hops (sites ω) x).toNat}
  rw [heq]
  exact .iUnion fun i => (measurableSet_le (measurable_const.dist (measurable_labelPoint i)) measurable_const).inter
    (measurableSet_le measurable_const ((measurable_of_countable ENat.toNat).comp
      (measurable_hops _ (measurable_labelPoint i))))

end OMA.S_mo_128912.Lipschitz

namespace OMA.S_mo_128912.Lipschitz
open MeasureTheory ProbabilityTheory Filter Set Relation PoissonPaths
open scoped ENNReal NNReal Topology

/-- Accessibility without a lateral boundary. Every finite directed walk is
contained in some finite column interval. -/
def Free (bad : Cell → Prop) (v : Cell) : Prop := ∃ lo hi : ℤ, Accessible bad lo hi v

private theorem free_zero (bad : Cell → Prop) (i : ℤ) : Free bad (i,0) :=
  ⟨i,i,i,Finset.mem_Icc.mpr ⟨le_rfl,le_rfl⟩,.refl⟩

private theorem free_extend {bad : Cell → Prop} {u v : Cell} (hu : Free bad u) (hstep : v ∈ steps u)
    (h : v.2 = u.2+1 ∧ bad v ∨ v.2 = u.2-1) : Free bad v := by
  obtain ⟨lo,hi,j,hj,hc⟩ := hu
  let a := min lo v.1
  let b := max hi v.1
  have hsub : Finset.Icc lo hi ⊆ Finset.Icc a b := by
    intro t ht
    exact Finset.mem_Icc.mpr ⟨(min_le_left _ _).trans (Finset.mem_Icc.mp ht).1,
      (Finset.mem_Icc.mp ht).2.trans (le_max_left _ _)⟩
  have hc' : ReflTransGen (Climb bad a b) (j,0) u :=
    ReflTransGen.mono (r := Climb bad lo hi) (p := Climb bad a b) (fun _ _ hh => ⟨hsub hh.1,hh.2⟩) _ _ hc
  exact ⟨a,b,j,hsub hj,hc'.tail ⟨Finset.mem_Icc.mpr ⟨min_le_right _ _,le_max_right _ _⟩,hstep,h⟩⟩

private def reversedUp (v : Cell) (l : List Cell) := upSites (v::l).reverse.head! (v::l).reverse.tail

/-- When the top endpoint is fixed, reverse path enumeration removes the number-of-columns
factor. Thus arbitrarily high reachability has probability zero at each column. -/
theorem column_tail (lam : ℝ≥0) (hlam : 1008 ≤ (lam:ℝ)) (i : ℤ) (H : ℕ) :
    processLaw lam {ω | Free (fun z => ω ∈ fatBad z) (i,(H:ℤ))} ≤ (1/2:ℝ≥0∞)^H*2 := by
  classical
  let v : Cell := (i,(H:ℤ))
  let t : ℝ≥0∞ := 1/18
  have ht : t ≤ 1 := by norm_num [t]
  have h9 : (9:ℝ≥0∞)*t = 1/2 := by
    apply (ENNReal.toReal_eq_toReal_iff' (by dsimp [t]; finiteness) (by finiteness)).mp
    norm_num [t,ENNReal.toReal_mul,ENNReal.toReal_div]
  let E (n : ℕ) (l : List Cell) : Set Sample :=
    if n ≤ 2*(reversedUp v l).card then ⋂ z ∈ reversedUp v l, fatBad z else ∅
  have hp (n : ℕ) (l : List Cell) : processLaw lam (E n l) ≤ t^n := by
    by_cases h : n ≤ 2*(reversedUp v l).card
    · simp only [E,if_pos h]
      exact (dense_joint_1008 lam hlam _).trans (pow_le_pow_of_le_one (by positivity) ht h)
    · simp only [E,if_neg h,measure_empty,zero_le]
  have hc (n : ℕ) : processLaw lam (⋃ l ∈ routes n v, E n l) ≤ (1/2:ℝ≥0∞)^n := calc
    _ ≤ ∑ l ∈ routes n v, processLaw lam (E n l) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _l ∈ routes n v, t^n := Finset.sum_le_sum (fun l _ => hp n l)
    _ = ((routes n v).card : ℝ≥0∞)*t^n := by simp
    _ ≤ (9:ℝ≥0∞)^n*t^n := by apply mul_le_mul_left; exact_mod_cast route_count n v
    _ = _ := by rw [←mul_pow,h9]
  have hsub : {ω | Free (fun z => ω ∈ fatBad z) (i,(H:ℤ))} ⊆
      ⋃ d : ℕ, ⋃ l ∈ routes (H+d) v, E (H+d) l := by
    rintro ω ⟨lo,hi,j,_,hpath⟩
    obtain ⟨l,hchain,hend,hnodup⟩ := simple_chain_of_reflTransGen hpath
    obtain ⟨hbal,hbad⟩ := up_balance hchain hnodup hend
    change (H:ℤ)-0+l.length = 2*(upSites (j,0) l).card at hbal
    have hhcard : (upSites (j,0) l).card ≤ l.length :=
      (Finset.card_le_card (upSites_subset (j,0) l)).trans (List.toFinset_card_le l)
    have hlen : H+(l.length-H) = l.length := by omega
    have hmany : l.length ≤ 2*(upSites (j,0) l).card := by omega
    obtain ⟨a,t,he⟩ : ∃ a t, ((j,0)::l).reverse = a::t := by
      cases he : ((j,0)::l).reverse with
      | nil => simp at he
      | cons a t => exact ⟨a,t,rfl⟩
    have hav : a = v := by
      have := congrArg List.head? he
      rw [List.head?_reverse, hend] at this
      exact Option.some.inj this.symm
    subst a
    have htlen : t.length = l.length := by
      have := congrArg List.length he
      simpa using this.symm
    have hre : (v::t).reverse = (j,0)::l := by rw [← he,List.reverse_reverse]
    have hrev : (v::t).IsChain (fun a b => b ∈ steps a) := by
      rw [← he,List.isChain_reverse]
      apply hchain.imp
      intro u w hw
      have hs := hw.2.1
      simp only [steps,Finset.mem_product,Finset.mem_Icc] at hs ⊢
      omega
    have hr : t ∈ routes l.length v := htlen ▸ route_of_steps hrev
    have hsites : reversedUp v t = upSites (j,0) l := by simp only [reversedUp,hre,List.head!_cons,List.tail_cons]
    refine mem_iUnion.mpr ⟨l.length-H,?_⟩
    rw [hlen]
    exact mem_iUnion₂.mpr ⟨t,hr,by simpa only [E,hsites,if_pos hmany,mem_iInter] using hbad⟩
  calc
    _ ≤ processLaw lam (⋃ d : ℕ, ⋃ l ∈ routes (H+d) v, E (H+d) l) := measure_mono hsub
    _ ≤ ∑' d : ℕ, processLaw lam (⋃ l ∈ routes (H+d) v, E (H+d) l) := measure_iUnion_le _
    _ ≤ ∑' d : ℕ, (1/2:ℝ≥0∞)^(H+d) := ENNReal.tsum_le_tsum fun d => hc (H+d)
    _ = _ := by simp only [one_div,pow_add, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]

theorem ae_finite_columns (lam : ℝ≥0) (hlam : 1008 ≤ (lam:ℝ)) :
    ∀ᵐ ω ∂processLaw lam, ∀ i : ℤ, ∃ H : ℕ, ¬ Free (fun z => ω ∈ fatBad z) (i,(H:ℤ)) := by
  apply ae_all_iff.mpr
  intro i
  rw [ae_iff]
  apply le_antisymm _ bot_le
  have hp := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (1/2:ℝ≥0∞)<1)
  have ht : Tendsto (fun H : ℕ => (1/2:ℝ≥0∞)^H*2) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (b := (2:ℝ≥0∞)) hp (by simp)
  apply ge_of_tendsto ht
  apply Eventually.of_forall
  intro H
  refine le_trans (measure_mono ?_) (column_tail lam hlam i H)
  intro ω hω
  by_contra hn
  exact hω ⟨H,hn⟩

/-- The first inaccessible height at each column is a good cell. The free downward
diagonals give the Lipschitz property on the entire infinite integer line. -/
theorem global_surface {bad : Cell → Prop} (h : ∀ i : ℤ, ∃ H : ℕ, ¬Free bad (i,(H:ℤ))) :
    ∃ f : ℤ → ℕ, (∀ i, 0 < f i ∧ ¬ bad (i,(f i:ℤ))) ∧
      (∀ i j : ℤ, i-1 ≤ j → j ≤ i+1 → f i ≤ f j+1) ∧
      (∀ i (H : ℕ), ¬Free bad (i,(H:ℤ)) → f i ≤ H) := by
  classical
  let f (i : ℤ) := Nat.find (h i)
  have hnone (i : ℤ) : ¬Free bad (i,(f i:ℤ)) := Nat.find_spec (h i)
  have hmin (i : ℤ) (H : ℕ) (hh : ¬Free bad (i,(H:ℤ))) : f i ≤ H := Nat.find_min' (h i) hh
  have hbelow {i : ℤ} {H : ℕ} (hh : H < f i) : Free bad (i,(H:ℤ)) := by
    by_contra hn
    exact (not_le_of_gt hh) (hmin i H hn)
  refine ⟨f,?_,?_,hmin⟩
  · intro i
    have hh : 0 < f i := by
      by_contra! hn
      have he : f i = 0 := by omega
      exact hnone i (by simpa [he] using free_zero bad i)
    refine ⟨hh,?_⟩
    intro hb
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh)
    have hlow : k < f i := by omega
    apply hnone i
    refine free_extend (hbelow hlow) ?_ (Or.inl ⟨by dsimp; omega,hb⟩)
    simp only [steps,Finset.mem_product,Finset.mem_Icc]; omega
  · intro i j hlo hhi
    by_contra! hgap
    have hstart := hbelow (i := i) (H := f j+1) hgap
    apply hnone j
    refine free_extend hstart ?_ (Or.inr (by dsimp; omega))
    simp only [steps,Finset.mem_product,Finset.mem_Icc]; omega

end OMA.S_mo_128912.Lipschitz

/-! The infinite good surface meets a short densely occupied vertical bridge from
the deterministic origin with strictly positive probability. -/
namespace OMA.S_mo_128912.Lipschitz
open MeasureTheory ProbabilityTheory Filter Set SimpleGraph
open scoped ENNReal NNReal
open PoissonPaths

private theorem near_reachable {ω : Sample} {z : Cell} (hg : ω ∉ fatBad z)
    (u v : vertices (sites ω)) (hu : unitCell u.val ∈ steps z) (hv : unitCell v.val ∈ steps z) :
    (gilbert (sites ω)).Reachable u v := by
  let G := gilbert (sites ω)
  let K : Set (vertices (sites ω)) := univ
  let f : (G.induce K) →g G := ⟨Subtype.val,fun h => h⟩
  exact (fat_good_reach hg K (fun _ _ => mem_univ _) ⟨u,mem_univ _⟩ ⟨v,mem_univ _⟩ hu hv).map f

private theorem attached_surface_percolates {ω : Sample} (H : ℕ) (f : ℤ → ℕ)
    (hgood : ∀ i : ℤ, ω ∉ fatBad (i,(f i:ℤ)))
    (hlip : ∀ i j : ℤ, i-1 ≤ j → j ≤ i+1 → f i ≤ f j+1)
    (hheight : f 0 ≤ H) (hbridge : ∀ j : ℕ, j ≤ H → ω ∉ fatBad (0,(j:ℤ))) :
    ω ∈ percolationEvent := by
  classical
  let G := gilbert (sites ω)
  let origin : vertices (sites ω) := ⟨0,Set.mem_insert _ _⟩
  have occ {z : Cell} (hg : ω ∉ fatBad z) : ∃ v : vertices (sites ω), unitCell v.val = z := by
    obtain ⟨p,hp,he⟩ := fat_good_center hg
    exact ⟨⟨p,Or.inr hp⟩,he⟩
  let center (z : Cell) : vertices (sites ω) := if h : ω ∉ fatBad z then (occ h).choose else origin
  have hcen {z : Cell} (hz : ω ∉ fatBad z) : unitCell (center z).val = z := by
    simp only [center,dif_pos hz]
    exact (occ hz).choose_spec
  have he (z u : Cell) (hz : ω ∉ fatBad z) (hu : ω ∉ fatBad u) (hs : u ∈ steps z) :
      G.Reachable (center z) (center u) := by
    apply near_reachable hz
    · rw [hcen hz]; simp only [steps,Finset.mem_product,Finset.mem_Icc]; omega
    · rwa [hcen hu]
  have hzero : G.Reachable origin (center (0,0)) := by
    have hgood0 : ω ∉ fatBad ((0,0) : Cell) := by simpa using hbridge 0 (Nat.zero_le _)
    apply near_reachable hgood0
    · simp [origin,unitCell,steps]
    · rw [hcen hgood0]; simp [steps]
  have vertical (j : ℕ) (hj : j ≤ H) : G.Reachable origin (center (0,(j:ℤ))) := by
    induction j with
    | zero => exact hzero
    | succ j ih =>
      apply (ih (by omega)).trans (he _ _ (hbridge j (by omega)) (hbridge (j+1) hj) ?_)
      simp only [steps,Finset.mem_product,Finset.mem_Icc,Nat.cast_add,Nat.cast_one]; omega
  let verts (i : ℕ) := (center ((i:ℤ),(f (i:ℤ):ℤ))).val
  have reach (i : ℕ) : G.Reachable origin (center ((i:ℤ),(f (i:ℤ):ℤ))) := by
    induction i with
    | zero => exact vertical (f 0) hheight
    | succ i ih =>
      apply ih.trans (he _ _ (hgood _) (hgood _) ?_)
      simp only [steps,Finset.mem_product,Finset.mem_Icc,Nat.cast_succ]
      have h1 := hlip (i:ℤ) (i+1) (by omega) (by omega)
      have h2 := hlip (i+1) (i:ℤ) (by omega) (by omega)
      omega
  have hinj : Function.Injective verts := by
    intro i j h
    have hh := congrArg (fun p : Plane => (unitCell p).1) h
    change (unitCell (center ((i:ℤ),(f (i:ℤ):ℤ))).val).1 =
      (unitCell (center ((j:ℤ),(f (j:ℤ):ℤ))).val).1 at hh
    rw [hcen (hgood _),hcen (hgood _)] at hh
    change (i:ℤ) = (j:ℤ) at hh
    exact_mod_cast hh
  apply Set.infinite_of_injective_forall_mem hinj
  intro i
  have hm : verts i ∈ vertices (sites ω) := (center _).2
  change hops (sites ω) (verts i) ≠ ⊤
  rw [hops,dif_pos hm]
  exact SimpleGraph.edist_ne_top_iff_reachable.mpr (reach i)

/-- All intensities at least 1008 have positive probability of an infinite
component containing the inserted origin. -/
theorem high_probability_percolation (lam : ℝ≥0) (hlam : 1008 ≤ (lam:ℝ)) :
    0 < processLaw lam percolationEvent := by
  let μ := processLaw lam
  let U : Set Sample := {ω | Free (fun z => ω ∈ fatBad z) (0,(32:ℤ))}
  let E : Set Sample := ⋃ j ∈ Finset.range 33, fatBad (0,(j:ℤ))
  have hU : μ U ≤ (1/2:ℝ≥0∞)^32*2 := column_tail lam hlam 0 32
  have hE : μ E ≤ 33*(1/18:ℝ≥0∞)^2 := calc
    _ ≤ ∑ j ∈ Finset.range 33, μ (fatBad (0,(j:ℤ))) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ Finset.range 33, (1/18:ℝ≥0∞)^2 := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [Finset.mem_singleton, iInter_iInter_eq_left, Finset.card_singleton, Nat.mul_one]
        using dense_joint_1008 lam hlam {(0,(j:ℤ))}
    _ = _ := by simp
  have cover : (univ : Set Sample) ≤ᵐ[μ] ((percolationEvent ∪ U ∪ E) : Set Sample) := by
    filter_upwards [ae_finite_columns lam hlam] with ω hcol _
    by_cases hu : ω ∈ U
    · exact Or.inl (Or.inr hu)
    by_cases he : ω ∈ E
    · exact Or.inr he
    obtain ⟨f,hf,hl,hm⟩ := global_surface hcol
    apply Or.inl (Or.inl _)
    apply attached_surface_percolates 32 f (fun i => (hf i).2) hl (hm 0 32 hu)
    intro j hj hbad
    exact he (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr (by omega),hbad⟩)
  have hone : (1:ℝ≥0∞) ≤ μ percolationEvent + (1/2:ℝ≥0∞)^32*2 + 33*(1/18:ℝ≥0∞)^2 := calc
    _ = μ univ := measure_univ.symm
    _ ≤ μ (percolationEvent ∪ U ∪ E) := measure_mono_ae cover
    _ ≤ μ (percolationEvent ∪ U) + μ E := measure_union_le _ _
    _ ≤ (μ percolationEvent + μ U) + μ E := add_le_add (measure_union_le _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add_right hU _) hE
  have hs : (1/2:ℝ≥0∞)^32*2 + 33*(1/18:ℝ≥0∞)^2 < 1 := by
    apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_pow]
  by_contra! h
  have hz : μ percolationEvent = 0 := le_antisymm h bot_le
  rw [hz,zero_add] at hone
  exact hs.not_ge hone

/-- The explicitly percolating intensity 1008 lies strictly below 1024. -/
theorem criticalIntensity_lt_1024 : criticalIntensity < 1024 := by
  have h := high_probability_percolation (1008:ℝ≥0) (by norm_num)
  have hl : criticalIntensity ≤ ((1008:ℝ≥0):ℝ≥0∞) := by
    apply sInf_le
    exact ⟨1008,rfl,h⟩
  exact hl.trans_lt (by norm_num)

end OMA.S_mo_128912.Lipschitz

/-! A stretched-exponential bound on the chemical distance is already enough
for every requested moment. The input below uses a simultaneous bound on
all connected points of a large finite window. -/

namespace OMA.S_mo_128912.DenseMoments

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

def crowdedTail (n : ℕ) : Set Sample :=
  {ω | ∃ x : Plane, dist 0 x ≤ (n:ℝ) ∧ 2*(12*n+10)^2 ≤ (hops (sites ω) x).toNat}

def boxEstimate (lam : ℝ≥0) : Prop := ∀ n : ℕ, 0 < n →
  processLaw lam (crowdedTail n) ≤ ((4*(6*n+1) : ℕ) : ℝ≥0∞) * ((1/2:ℝ≥0∞)^n*2)

private theorem box_at_twenty {lam : ℝ≥0} (hb : boxEstimate lam) {m : ℕ} (hm : 0 < m) :
    processLaw lam (crowdedTail (20*m)) ≤ ENNReal.ofReal (968*(1/2:ℝ)^m) := by
  refine (hb _ (by omega)).trans ?_
  have hNat : (m:ℝ) ≤ (2:ℝ)^m := by exact_mod_cast m.lt_two_pow_self.le
  have hOne : (1:ℝ) ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
  have hcoeff : 4*(6*(20*(m:ℝ))+1) ≤ 484 * (2:ℝ)^m := by linarith
  have hsmall : (1/2:ℝ)^(20*m) ≤ (1/2:ℝ)^(2*m) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hr : 4*(6*(20*(m:ℝ))+1) * ((1/2:ℝ)^(20*m)*2) ≤ 968*(1/2:ℝ)^m := by
    calc
      _ ≤ (484*(2:ℝ)^m) * ((1/2:ℝ)^(2*m)*2) := by gcongr
      _ = 968*(1/2:ℝ)^m := by
        rw [two_mul, pow_add]
        have he : (2:ℝ)^m * (1/2:ℝ)^m = 1 := by rw [← mul_pow]; norm_num
        nlinarith [congrArg (fun t : ℝ => t * (1/2:ℝ)^m) he]
  have he := ENNReal.ofReal_le_ofReal hr
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (4:ℝ)*(6*(20*(m:ℝ))+1)),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (1/2:ℝ)^(20*m)),
    ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2),
    ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2)] at he
  have hh : ENNReal.ofReal (4*(6*(20*(m:ℝ))+1)) = ((4*(6*(20*m)+1) : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]; push_cast; rfl
  simpa only [hh, ENNReal.ofReal_one, ENNReal.ofReal_ofNat] using he

private def rootScale (m : ℕ) := m.sqrt / 400

private theorem scale_threshold {n m : ℕ} (hn : 0 < n) (hm : n ≤ rootScale m) :
    2*(12*(20*n)+10)^2 ≤ m := by
  have h1 : 12*(20*n)+10 ≤ 250*n := by omega
  have h2 : 400*n ≤ m.sqrt := by unfold rootScale at hm; omega
  calc
    _ ≤ 2*(250*n)^2 := by gcongr
    _ ≤ (400*n)^2 := by nlinarith [sq_nonneg (n:ℤ)]
    _ ≤ m.sqrt^2 := Nat.pow_le_pow_left h2 _
    _ ≤ m := Nat.sqrt_le' _

private theorem scale_bound (m : ℕ) : m ≤ (400*(rootScale m+1))^2 := by
  have h : m.sqrt+1 ≤ 400*(rootScale m+1) := by unfold rootScale; omega
  exact (Nat.le_succ m).trans ((Nat.succ_le_succ_sqrt' m).trans (Nat.pow_le_pow_left h 2))

/-- Uniform chemical confinement and the Delaunay empty-area tail imply
all integer moments for each measurable choice of an actual neighbor. -/
theorem integrable_selected_of_box {lam : ℝ≥0} (hl : 0 < lam) (hb : boxEstimate lam)
    (choose : Set Plane → Plane) (hc : Measurable (fun ω => choose (sites ω)))
    (hd : ∀ᵐ ω ∂processLaw lam, DelaunayNeighbor (sites ω) (choose (sites ω))) (k : ℕ) :
    Integrable (fun ω => (selectedHops choose ω : ℝ)^k) (processLaw lam) := by
  let X := selectedHops choose
  let Z := fun ω => rootScale (X ω)
  let q := max (1/2:ℝ) (Real.exp (-(lam:ℝ)))
  have hq : 0 ≤ q := le_trans (by norm_num : (0:ℝ) ≤ 1/2) (le_max_left _ _)
  have hq' : q < 1 := max_lt (by norm_num) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by exact_mod_cast hl)))
  have hZ : Measurable Z := (measurable_of_countable rootScale).comp (measurable_selectedHops choose hc)
  have ht (m : ℕ) : processLaw lam {ω | m ≤ Z ω} ≤ ENNReal.ofReal (972*q^m) := by
    by_cases hm : m = 0
    · subst m; exact (prob_le_one (μ := processLaw lam)).trans (by norm_num)
    have hpos := Nat.pos_of_ne_zero hm
    let far := {ω : Sample | ∃ y, DelaunayNeighbor (sites ω) y ∧ 20*(m:ℝ) < ‖y‖}
    have hsub : {ω | m ≤ Z ω} ≤ᵐ[processLaw lam] (far ∪ crowdedTail (20*m) : Set Sample) := by
      filter_upwards [hd] with ω hD hω
      by_cases hy : 20*(m:ℝ) < ‖choose (sites ω)‖
      · exact Or.inl ⟨_,hD,hy⟩
      · exact Or.inr ⟨_,by simpa [dist_zero_left] using le_of_not_gt hy,scale_threshold hpos hω⟩
    have hfar : processLaw lam far ≤ ENNReal.ofReal (4*q^m) := by
      apply (Star.measure_far_neighbor_le lam m hpos).trans
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4), ENNReal.ofReal_pow hq]
      norm_num only [ENNReal.ofReal_ofNat]
      apply mul_le_mul_right
      have hm2 : m ≤ m^2 := by nlinarith
      exact (pow_le_pow_right_of_le_one' (ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by simp))) hm2).trans
        (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) m)
    have hnear : processLaw lam (crowdedTail (20*m)) ≤ ENNReal.ofReal (968*q^m) := (box_at_twenty hb hpos).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (le_max_left _ _) m) (by norm_num : (0:ℝ) ≤ 968)))
    calc
      _ ≤ processLaw lam (far ∪ crowdedTail (20*m)) := measure_mono_ae hsub
      _ ≤ _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (4*q^m) + ENNReal.ofReal (968*q^m) := add_le_add hfar hnear
      _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have hI := integrable_nat_pow_of_geometric_tail Z hZ (by norm_num : (0:ℝ) ≤ 972) hq hq' ht (2*k)
  have hJ := (hI.add (integrable_const (μ := processLaw lam) (1:ℝ))).const_mul ((800:ℝ)^(2*k))
  apply hJ.mono' (((measurable_of_countable (fun n : ℕ => (n:ℝ)^k)).comp (measurable_selectedHops choose hc)).aestronglyMeasurable)
  filter_upwards with ω
  change ‖(X ω : ℝ)^k‖ ≤ 800^(2*k)*((Z ω : ℝ)^(2*k)+1)
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
  have hdom : (X ω:ℝ) ≤ (400*((Z ω:ℝ)+1))^2 := by exact_mod_cast scale_bound (X ω)
  calc
    _ ≤ ((400*((Z ω:ℝ)+1))^2)^k := by gcongr
    _ = (400*((Z ω:ℝ)+1))^(2*k) := by rw [pow_mul]
    _ ≤ _ := by
      by_cases h0 : Z ω = 0
      · simp only [h0,Nat.cast_zero,zero_add,mul_one]
        exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (400:ℝ) ≤ 800) _).trans
          (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity)))
      · have h1 : (1:ℝ) ≤ Z ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
        calc
          _ ≤ (800*(Z ω:ℝ))^(2*k) := pow_le_pow_left₀ (by positivity) (by linarith) _
          _ = _ := mul_pow _ _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)

theorem property_of_box {lam : ℝ≥0} (hl : 0 < lam) (hb : boxEstimate lam) : neighborMomentProperty lam := by
  intro choose hc hd hp
  have hi := integrable_selected_of_box hl hb choose hc hd 3
  refine ⟨1,by norm_num,?_⟩
  change Integrable (fun ω => (selectedHops choose ω : ℝ)^((2:ℝ)+1)) (cond (processLaw lam) (connectionEvent choose))
  have he : (2:ℝ)+1 = (3:ℕ) := by norm_num
  simp only [he,Real.rpow_natCast]
  exact (integrable_cond_iff_of_zero_off (measurableSet_connectionEvent choose hc) hp
    (fun ω hω => by simp [selectedHops_eq_zero_off choose hω])).2 hi

end OMA.S_mo_128912.DenseMoments

namespace OMA.S_mo_128912.DenseMoments
open scoped ENNReal NNReal
theorem high_intensity_property (lam : ℝ≥0) (h : 1024 ≤ (lam:ℝ)) : neighborMomentProperty lam := by
  have hp : 0 < lam := by exact_mod_cast (show (0:ℝ) < (lam:ℝ) by linarith)
  exact property_of_box hp (fun n hn => Lipschitz.high_intensity_window_tail lam h n hn)
theorem high_intensity_classification (lam : ℝ≥0) (h : 1024 ≤ (lam:ℝ)) :
    neighborMomentProperty lam ↔ (lam:ℝ≥0∞) ≠ criticalIntensity := by
  have hh : (1024:ℝ≥0∞) ≤ (lam:ℝ≥0∞) := by exact_mod_cast (show (1024:ℝ≥0) ≤ lam by exact_mod_cast h)
  exact iff_of_true (high_intensity_property lam h) (Lipschitz.criticalIntensity_lt_1024.trans_le hh).ne'
end OMA.S_mo_128912.DenseMoments
theorem OMA.solution : OMA.R_mo_128912_R1_H3_R1.H3 := by
  refine ⟨sInf_le ?_, OMA.S_mo_128912.DenseMoments.high_intensity_property⟩
  exact ⟨1008,rfl,OMA.S_mo_128912.Lipschitz.high_probability_percolation 1008 (by norm_num)⟩
