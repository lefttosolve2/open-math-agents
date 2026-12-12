import OMAReductions.R_mo_128912_R1_H1_R1_H2_R1

/-!
Finite-window crossing gluing, positive association and four-adic interpolation
for real Boolean percolation. The TJK disk-crosscut and path-to-arc excerpts are
Copyright the TJK formalization project, project lead Micah Warren, Apache
License 2.0, upstream revision f1836ae5f3cafb467a3553fe0848f2494ba1978a at
https://github.com/micah541/kaczynski-mathematical-works, files Defs,
Plane/Arc, Plane/JordanCrosscut, Plane/Basic and Plane/Crosscut. The Brouwer
development is Copyright 2026 harfe, MIT, upstream revision
0684d5803ab318f7c02b0878928bc0cd0d655d9d at
https://github.com/harfe/fixed-point-theorems-lean4. Licenses are reproduced.
-/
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

/- Module RigidMotion -/
section
/-! All Euclidean rigid motions preserve the law of the unlabelled point
configuration. This supplies the exact symmetries used for planar crossings. -/

namespace OMA.S_mo_128912.ConfigLaw

open Set MeasureTheory MeasurableSpace Metric
open scoped ENNReal NNReal

def rigid (e : Plane ≃ᵢ Plane) (s : Config) : Config where
  points := e '' s.points
  finite_window c R := by
    apply ((s.finite_window (e.symm c) R).image e).subset
    rintro y ⟨⟨x,hx,rfl⟩,hy⟩
    refine ⟨x,⟨hx,?_⟩,rfl⟩
    rw [← e.preimage_closedBall c R]
    exact hy

private theorem rigid_bounded_preimage (e : Plane ≃ᵢ Plane) {U : Set Plane}
    (hb : Bornology.IsBounded U) : Bornology.IsBounded (e ⁻¹' U) := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0:Plane)).1 hb
  apply (Metric.isBounded_iff_subset_closedBall (e.symm 0)).2
  refine ⟨R,?_⟩
  rw [← e.preimage_closedBall]
  exact preimage_mono hR

theorem preimage_rigid_miss (e : Plane ≃ᵢ Plane) (U : Set Plane) :
    rigid e ⁻¹' miss U = miss (e ⁻¹' U) := by
  ext s
  change Disjoint (e '' s.points) U ↔ Disjoint s.points _
  exact Set.disjoint_image_left

theorem measurable_rigid (e : Plane ≃ᵢ Plane) : Measurable (rigid e) := by
  apply measurable_generateFrom
  rintro _ ⟨U,hu,hb,rfl⟩
  rw [preimage_rigid_miss]
  exact measurableSet_miss (e.continuous.measurable hu) (rigid_bounded_preimage e hb)

private theorem volume_preserving_rigid (e : Plane ≃ᵢ Plane) :
    MeasurePreserving (e : Plane → Plane) := by
  have h := (measurePreserving_add_right (volume : Measure Plane) (e 0)).comp
    e.toRealLinearIsometryEquiv.measurePreserving
  have eq : (fun x => e.toRealLinearIsometryEquiv x + e 0) = (e : Plane → Plane) := by
    funext x
    simp
  exact eq ▸ h

theorem rigid_law (lam : ℝ≥0) (e : Plane ≃ᵢ Plane) :
    (processLaw lam).map (rigid e ∘ ofSample) = (processLaw lam).map ofSample := by
  have hm := (measurable_rigid e).comp measurable_ofSample
  apply MeasureTheory.ext_of_generate_finite gen rfl isPiSystem_gen
  · rintro _ ⟨U,hu,hb,rfl⟩
    rw [Measure.map_apply hm (measurableSet_miss hu hb),
      Measure.map_apply measurable_ofSample (measurableSet_miss hu hb),
      Set.preimage_comp,preimage_rigid_miss,avoid_bounded lam (e.continuous.measurable hu)
        (rigid_bounded_preimage e hb),avoid_bounded lam hu hb]
    rw [measureReal_def,measureReal_def,(volume_preserving_rigid e).measure_preimage hu.nullMeasurableSet]
  · simp [Measure.map_apply,hm,measurable_ofSample]

theorem measure_rigid_sites (lam : ℝ≥0) (e : Plane ≃ᵢ Plane) {E : Set Plane → Prop}
    (hE : MeasurableSet {ω : Sample | E (sites ω)}) :
    processLaw lam {ω | E (e '' sites ω)} = processLaw lam {ω | E (sites ω)} := by
  let A := {s : Config | E s.points}
  have ha : MeasurableSet A := measurable_event hE
  have h := congrArg (fun μ : Measure Config => μ A) (rigid_law lam e)
  change (processLaw lam) ((rigid e ∘ ofSample) ⁻¹' A) = (processLaw lam) (ofSample ⁻¹' A)
  simpa only [Measure.map_apply ((measurable_rigid e).comp measurable_ofSample) ha,
    Measure.map_apply measurable_ofSample ha] using h

end OMA.S_mo_128912.ConfigLaw
end

/- Module WindowRoutes -/
section
namespace OMA.S_mo_128912.Geometry
open Set Metric MeasureTheory ProbabilityTheory Filter TopologicalSpace Bornology
open scoped ENNReal NNReal unitInterval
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

end OMA.S_mo_128912.Geometry
end

/- Module ObservableCandidate -/
section
namespace OMA.S_mo_128912.Geometry
open Set Metric MeasureTheory ProbabilityTheory Filter TopologicalSpace Bornology
open scoped ENNReal NNReal unitInterval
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

end OMA.S_mo_128912.Geometry
end

/- Module Recentered -/
section
namespace OMA.S_mo_128912.Geometry
open Set Metric MeasureTheory ProbabilityTheory Filter TopologicalSpace Bornology
open scoped ENNReal NNReal unitInterval
def unrootedGilbert (S : Set Plane) : SimpleGraph S where
  Adj x y := x ≠ y ∧ dist (x : Plane) (y : Plane) < 1
  symm := ⟨fun x y h => ⟨h.1.symm, (dist_comm (x : Plane) y) ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end OMA.S_mo_128912.Geometry
end

/- Module OccupiedChains -/
section
namespace OMA.S_mo_128912.Geometry
open Set Metric MeasureTheory ProbabilityTheory Filter TopologicalSpace Bornology
open scoped ENNReal NNReal unitInterval
def openOccupied (S : Set Plane) : Set Plane := ⋃ w : S, ball (w : Plane) (1/2)

/-- Union of closed grains in the common closed-disk convention. -/
def closedOccupied (S : Set Plane) : Set Plane := ⋃ w : S, closedBall (w : Plane) (1/2)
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

end OMA.S_mo_128912.Geometry
end

/- Module CircuitEvent -/
section
namespace OMA.S_mo_128912.Geometry
open Set Metric MeasureTheory ProbabilityTheory Filter TopologicalSpace Bornology
open scoped ENNReal NNReal unitInterval
abbrev BallCode := ℕ × ℕ
noncomputable def basisCenter (i : BallCode) := denseSeq Plane i.1
noncomputable def basisRadius (i : BallCode) : ℝ := 1/(i.2+1 : ℝ)
noncomputable def basisBall (i : BallCode) := ball (basisCenter i) (basisRadius i)

def certifiedBall (T : Set Plane) (i : BallCode) (ρ : ℝ) : Prop := ∃ w ∈ T, dist (basisCenter i) w + basisRadius i < ρ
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

/- Module TJK.Defs -/
section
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
end

/- Module TJK.Plane.Arc -/
section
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
end

/- Module TJK.Plane.JordanCrosscut -/
section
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
end

/- Module TJK.Plane.Basic -/
section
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
end

/- Module TJK.Plane.Crosscut -/
section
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
end OMA.S_mo_128912.Geometry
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

/- Module CrossingGlue -/
section
/-! Gluing hard-way crossings along a strip in either coordinate direction. -/
namespace OMA.S_mo_128912.Geometry
open Set
open scoped unitInterval

noncomputable def axisCorner (i : Fin 2) (a b : ℝ) : Plane :=
  WithLp.toLp 2 (fun k => if k = i then a else b)

@[simp] theorem axisCorner_apply (i k : Fin 2) (a b : ℝ) :
    axisCorner i a b k = if k = i then a else b := rfl

def axisCross (O : Set Plane) (i : Fin 2) (l r b t : ℝ) : Prop :=
  rectCross O (axisCorner i l b) (axisCorner i r t) i

theorem axisCorner_swap {i j : Fin 2} (hij : i ≠ j) (a b : ℝ) :
    axisCorner j a b = axisCorner i b a := by
  ext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

private lemma axisRect_sub (i : Fin 2) {l r l' r' b t b' t' : ℝ}
    (hl : l' ≤ l) (hr : r ≤ r') (hb : b' ≤ b) (ht : t ≤ t') :
    crossingRectangle (axisCorner i l b) (axisCorner i r t) ⊆
      crossingRectangle (axisCorner i l' b') (axisCorner i r' t') := by
  intro z hz k
  have hk := hz k
  by_cases he : k = i <;> simp only [axisCorner_apply,he,if_pos,if_neg] at hk ⊢
  · exact ⟨hl.trans hk.1,hk.2.trans hr⟩
  · exact ⟨hb.trans hk.1,hk.2.trans ht⟩

private theorem clip_axis_trace {i : Fin 2} {l r l' r' b t : ℝ} {a c : Plane}
    (γ : Path a c) (ha : a i = l) (hc : c i = r)
    (hs : range γ ⊆ crossingRectangle (axisCorner i l b) (axisCorner i r t))
    (hl : l ≤ l') (hw : l' < r') (hr : r' ≤ r) :
    axisCross (range γ) i l' r' b t := by
  apply rectCross_clip_path
  · simpa [ha] using hl
  · simpa using hw
  · simpa [hc] using hr
  · intro z hz j hji
    simpa [hji] using hs hz j

theorem axisCross_shorten {O : Set Plane} {i : Fin 2} {l r l' r' b t : ℝ}
    (h : axisCross O i l r b t) (hl : l ≤ l') (hw : l' < r') (hr : r' ≤ r) :
    axisCross O i l' r' b t := by
  obtain ⟨a,c,ha,hc,γ,hγ⟩ := h
  apply rectCross_mono (fun z hz => (hγ hz).1)
  exact clip_axis_trace γ (by simpa using ha) (by simpa using hc) (fun z hz => (hγ hz).2) hl hw hr

theorem axisCross_widen {O : Set Plane} {i : Fin 2} {l r b t b' t' : ℝ}
    (h : axisCross O i l r b t) (hb : b' ≤ b) (ht : t ≤ t') : axisCross O i l r b' t' := by
  obtain ⟨a,c,ha,hc,γ,hγ⟩ := h
  refine ⟨a,c,by simpa using ha,by simpa using hc,γ,?_⟩
  exact fun z hz => ⟨(hγ hz).1,axisRect_sub i le_rfl le_rfl hb ht (hγ hz).2⟩

private theorem axes_intersect {P Q : Set Plane} {i j : Fin 2} (hij : i ≠ j) {l r b t : ℝ}
    (hl : l < r) (hb : b < t) (hP : axisCross P i l r b t) (hQ : axisCross Q j b t l r) :
    (P ∩ Q).Nonempty := by
  have hQ' : rectCross Q (axisCorner i l b) (axisCorner i r t) j := by
    unfold axisCross at hQ
    simpa only [axisCorner_swap hij] using hQ
  have hwh : ∀ k, axisCorner i l b k < axisCorner i r t k := by
    intro k; by_cases he : k=i <;> simp [he,hl,hb]
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · obtain ⟨z,h,-⟩ := rectCross_intersect hwh hP hQ'
    exact ⟨z,h⟩
  · obtain ⟨z,⟨hq,hp⟩,-⟩ := rectCross_intersect hwh hQ' hP
    exact ⟨z,hp,hq⟩
  · exact (hij rfl).elim

/-- Concatenate two overlapping long-way crossings using a transverse
crossing of their common strip. -/
theorem axisCross_glue {O : Set Plane} {i j : Fin 2} (hij : i ≠ j) {a b c d u v : ℝ}
    (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) (huv : u < v)
    (hp : axisCross O i a c u v) (hq : axisCross O i b d u v)
    (hs : axisCross O j u v b c) : axisCross O i a d u v := by
  obtain ⟨p,p',hp1,hp2,P,hP⟩ := hp
  obtain ⟨q,q',hq1,hq2,Q,hQ⟩ := hq
  obtain ⟨s,s',hs1,hs2,S,hS⟩ := hs
  have hPc := clip_axis_trace P (by simpa using hp1) (by simpa using hp2)
    (fun z hz => (hP hz).2) hab hbc le_rfl
  have hQc := clip_axis_trace Q (by simpa using hq1) (by simpa using hq2)
    (fun z hz => (hQ hz).2) le_rfl hbc hcd
  have hSc : axisCross (range S) j u v b c :=
    ⟨s,s',hs1,hs2,S,fun z hz => ⟨hz,(hS hz).2⟩⟩
  obtain ⟨x,hxP,hxS⟩ := axes_intersect hij hbc huv hPc hSc
  obtain ⟨y,hyQ,hyS⟩ := axes_intersect hij hbc huv hQc hSc
  let D := O ∩ crossingRectangle (axisCorner i a u) (axisCorner i d v)
  have hP' : range P ⊆ D := fun z hz => ⟨(hP hz).1,axisRect_sub i le_rfl hcd le_rfl le_rfl (hP hz).2⟩
  have hQ' : range Q ⊆ D := fun z hz => ⟨(hQ hz).1,axisRect_sub i hab le_rfl le_rfl le_rfl (hQ hz).2⟩
  have hS' : range S ⊆ D := by
    intro z hz
    refine ⟨(hS hz).1,axisRect_sub i hab hcd le_rfl le_rfl ?_⟩
    simpa only [axisCorner_swap hij] using (hS hz).2
  have conn {a b : Plane} (γ : Path a b) {x y : Plane} (hx : x ∈ range γ) (hy : y ∈ range γ) : JoinedIn (range γ) x y := by
    obtain ⟨t,rfl⟩ := hx
    obtain ⟨u,rfl⟩ := hy
    exact ⟨γ.subpath t u,fun z => mem_range_self (f := γ) (Set.Icc.convexComb t u z)⟩
  have p1 := (conn P P.source_mem_range hxP).mono hP'
  have p2 := (conn S hxS hyS).mono hS'
  have p3 := (conn Q hyQ Q.target_mem_range).mono hQ'
  obtain ⟨γ,hγ⟩ := (p1.trans p2).trans p3
  exact ⟨p,q',hp1,hq2,γ,fun _ ⟨t,ht⟩ => ht ▸ hγ t⟩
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

/-- A closed occupied path in a compact window supplies a finite chain
of grains whose successive overlaps each meet that very window. -/
theorem closed_join_grain_chain (ω : Sample) {K : Set Plane} (hc : IsCompact K)
    {x y : Plane} (conn : JoinedIn (closedOccupied (sites ω) ∩ K) x y) :
    ∃ u ∈ sites ω, ∃ v ∈ sites ω, dist x u ≤ 1/2 ∧ dist y v ≤ 1/2 ∧
      Relation.ReflTransGen (fun a b : Plane => a ∈ sites ω ∧ b ∈ sites ω ∧
        ∃ z ∈ K, dist z a ≤ 1/2 ∧ dist z b ≤ 1/2) u v := by
  let S := sites ω
  obtain ⟨N,hN⟩ := hc.isBounded.subset_closedBall 0
  let T := S ∩ closedBall (0:Plane) (N+1)
  have centers {z w : Plane} (hz : z ∈ K) (hw : w ∈ S) (hd : dist z w ≤ 1/2) : w ∈ T := by
    refine ⟨hw,?_⟩
    change dist w 0 ≤ N+1
    have hn : dist z 0 ≤ N := hN hz
    linarith [dist_triangle w z 0,dist_comm w z]
  obtain ⟨γ,hγ⟩ := conn
  have hp : range γ ⊆ closedOccupied S ∩ K := fun _ ⟨t,ht⟩ => ht ▸ hγ t
  have hx := hp γ.source_mem_range
  have hy := hp γ.target_mem_range
  obtain ⟨u,hu⟩ := mem_iUnion.mp hx.1
  obtain ⟨v,hv⟩ := mem_iUnion.mp hy.1
  refine ⟨u,u.property,v,v.property,hu,hv,?_⟩
  apply chain_of_preconnected (u := ⟨u,centers hx.2 u.property hu⟩)
    (v := ⟨v,centers hy.2 v.property hv⟩) (T := T) inter_subset_left
    (finite_sites_inter_closedBall_zero ω (N+1)) hc.isClosed
    (isPreconnected_range γ.continuous) _ ⟨x,γ.source_mem_range,hx.2,hu⟩ ⟨y,γ.target_mem_range,hy.2,hv⟩
  intro z hz
  obtain ⟨w,hw⟩ := mem_iUnion.mp (hp hz).1
  exact mem_iUnion.mpr ⟨⟨w,centers (hp hz).2 w.property hw⟩,(hp hz).2,hw⟩

end OMA.S_mo_128912.Geometry
end

/- Module RigidCrossings -/
section
/-! Coordinate permutations and translations act exactly on crossing
probabilities for the original homogeneous Poisson process. -/

namespace OMA.S_mo_128912.Geometry

open Set Metric MeasureTheory
open scoped ENNReal NNReal

noncomputable def permShift (p : Equiv.Perm (Fin 2)) (v : Plane) : Plane ≃ᵢ Plane :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p).toIsometryEquiv.trans (IsometryEquiv.addRight v)

theorem permShift_coord (p : Equiv.Perm (Fin 2)) (v x : Plane) (j : Fin 2) :
    permShift p v x (p j) = x j + v (p j) := by
  change x (p.symm (p j)) + v (p j) = _
  rw [p.symm_apply_apply]

theorem rectCross_permShift (p : Equiv.Perm (Fin 2)) (v : Plane) (O : Set Plane)
    (lo hi : Plane) (i : Fin 2) :
    rectCross ((permShift p v) '' O) (permShift p v lo) (permShift p v hi) (p i) ↔
      rectCross O lo hi i := by
  let e := permShift p v
  have co (x : Plane) (j : Fin 2) : e x (p j) = x j+v (p j) := permShift_coord p v x j
  have box (x : Plane) : e x ∈ crossingRectangle (e lo) (e hi) ↔ x ∈ crossingRectangle lo hi := by
    constructor
    · intro h j
      have h' := h (p j)
      simpa only [co,add_le_add_iff_right] using h'
    · intro h j
      obtain ⟨j,rfl⟩ := p.surjective j
      simpa only [co,add_le_add_iff_right] using h j
  constructor
  · rintro ⟨a,b,ha,hb,γ,hγ⟩
    refine ⟨e.symm a,e.symm b,?_,?_,γ.map e.symm.continuous,?_⟩
    · have h := co (e.symm a) i
      change a (p i) = e lo (p i) at ha
      rw [e.apply_symm_apply,ha,co] at h
      linarith
    · have h := co (e.symm b) i
      change b (p i) = e hi (p i) at hb
      rw [e.apply_symm_apply,hb,co] at h
      linarith
    · rintro y ⟨t,rfl⟩
      have hh := hγ (mem_range_self t)
      change e.symm (γ t) ∈ O ∩ crossingRectangle lo hi
      obtain ⟨x,hx,hxy⟩ := hh.1
      change e x = γ t at hxy
      refine ⟨by rwa [← hxy,e.symm_apply_apply],(box _).1 ?_⟩
      simpa only [e.apply_symm_apply] using hh.2
  · rintro ⟨a,b,ha,hb,γ,hγ⟩
    refine ⟨e a,e b,by change e a (p i) = e lo (p i); simp only [co,ha],
      by change e b (p i) = e hi (p i); simp only [co,hb],γ.map e.continuous,?_⟩
    rintro y ⟨t,rfl⟩
    have hh := hγ (mem_range_self t)
    exact ⟨⟨γ t,hh.1,rfl⟩,(box _).2 hh.2⟩

theorem rigid_openOccupied (e : Plane ≃ᵢ Plane) (s : Set Plane) :
    openOccupied (e '' s) = e '' openOccupied s := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [e.injective.mem_set_image]
  constructor
  · intro h
    obtain ⟨w,hw⟩ := mem_iUnion.mp h
    obtain ⟨z,hz,he⟩ := w.property
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,by simpa only [Metric.mem_ball,← he,e.dist_eq] using hw⟩
  · intro h
    obtain ⟨z,hz⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨⟨e z,⟨z,z.property,rfl⟩⟩,by simpa only [Metric.mem_ball,e.dist_eq] using hz⟩

theorem rigid_closedOccupied (e : Plane ≃ᵢ Plane) (s : Set Plane) :
    closedOccupied (e '' s) = e '' closedOccupied s := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [e.injective.mem_set_image]
  constructor
  · intro h
    obtain ⟨w,hw⟩ := mem_iUnion.mp h
    obtain ⟨z,hz,he⟩ := w.property
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,by simpa only [Metric.mem_closedBall,← he,e.dist_eq] using hw⟩
  · intro h
    obtain ⟨z,hz⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨⟨e z,⟨z,z.property,rfl⟩⟩,by simpa only [Metric.mem_closedBall,e.dist_eq] using hz⟩

theorem rigid_vacant (e : Plane ≃ᵢ Plane) (s : Set Plane) :
    (closedOccupied (e '' s))ᶜ = e '' (closedOccupied s)ᶜ := by
  rw [rigid_closedOccupied]
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  simp only [mem_compl_iff,e.injective.mem_set_image]

/-- A crossing in a shifted, reoriented rectangle has precisely the same
probability as the reference crossing. -/
theorem measure_rectCross_permShift (lam : ℝ≥0) (O : Set Plane → Set Plane)
    (hm : ∀ lo hi j, MeasurableSet {ω : Sample | rectCross (O (sites ω)) lo hi j})
    (hO : ∀ (e : Plane ≃ᵢ Plane) s, O (e '' s) = e '' O s)
    (p : Equiv.Perm (Fin 2)) (v lo hi : Plane) (i : Fin 2) :
    processLaw lam {ω | rectCross (O (sites ω)) (permShift p v lo) (permShift p v hi) (p i)} =
      processLaw lam {ω | rectCross (O (sites ω)) lo hi i} := by
  let e := permShift p v
  have he := ConfigLaw.measure_rigid_sites lam e (E := fun s => rectCross (O s) (e lo) (e hi) (p i))
    (hm (e lo) (e hi) (p i))
  rw [← he]
  congr 1
  ext ω
  change rectCross (O (e '' sites ω)) (e lo) (e hi) (p i) ↔ _
  rw [hO]
  exact rectCross_permShift p v (O (sites ω)) lo hi i


private theorem permShift_axisCorner (i : Fin 2) (x y a b : ℝ) :
    permShift (Equiv.swap (0:Fin 2) i) (axisCorner i x y) (axisCorner 0 a b) =
      axisCorner i (x+a) (y+b) := by
  let p := Equiv.swap (0:Fin 2) i
  ext j
  obtain ⟨j,rfl⟩ := p.surjective j
  rw [show permShift (Equiv.swap (0:Fin 2) i) (axisCorner i x y) (axisCorner 0 a b) (p j) =
    (axisCorner 0 a b) j+(axisCorner i x y) (p j) from permShift_coord p _ _ j]
  have hp : p 0 = i := Equiv.swap_apply_left _ _
  by_cases hj : j = 0
  · subst j; simp [hp,add_comm]
  · have hn : p j ≠ i := by simpa only [← hp,p.injective.ne_iff] using hj
    simp [axisCorner_apply,hj,hn,add_comm]

theorem measure_axisCross_shift (lam : ℝ≥0) (O : Set Plane → Set Plane)
    (hm : ∀ lo hi j, MeasurableSet {ω : Sample | rectCross (O (sites ω)) lo hi j})
    (hO : ∀ (e : Plane ≃ᵢ Plane) s, O (e '' s) = e '' O s)
    (i : Fin 2) (x y a b : ℝ) :
    processLaw lam {ω | axisCross (O (sites ω)) i x (x+a) y (y+b)} =
      processLaw lam {ω | axisCross (O (sites ω)) 0 0 a 0 b} := by
  have h := measure_rectCross_permShift lam O hm hO (Equiv.swap (0:Fin 2) i)
    (axisCorner i x y) (axisCorner 0 0 0) (axisCorner 0 a b) 0
  simpa only [axisCross,permShift_axisCorner,add_zero,Equiv.swap_apply_left] using h
end OMA.S_mo_128912.Geometry
end

/- Module FourStripProbability -/
section
namespace OMA.S_mo_128912.Geometry
open Set Metric MeasureTheory ProbabilityTheory Filter TopologicalSpace Bornology
open scoped ENNReal NNReal unitInterval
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

/- Module PhaseHarris -/
section
/-! Positive association for either color of actual Boolean rectangle
crossings and a uniform lower bound for their finite intersection. -/
namespace OMA.S_mo_128912.Sprinkling
open MeasureTheory ProbabilityTheory Set Metric Bornology OMA.S_mo_128912.Geometry
open scoped ENNReal NNReal

def phase (b : Bool) (S : Set Plane) : Set Plane :=
  if b then openOccupied S else (closedOccupied S)ᶜ

theorem phase_rigid (b : Bool) (e : Plane ≃ᵢ Plane) (S : Set Plane) :
    phase b (e '' S)=e '' phase b S := by cases b <;> first | exact rigid_vacant _ _ | exact rigid_openOccupied _ _

theorem measurableSet_phase_rect (b : Bool) (lo hi : Plane) (i : Fin 2) :
    MeasurableSet {ω : Sample | rectCross (phase b (sites ω)) lo hi i} := by
  cases b
  · exact measurable_rectCross_vacant _ _ _
  · exact measurable_rectCross_openOccupied _ _ _

private theorem phase_monotone (b : Bool) (S T : Set Plane) (h : if b then S⊆T else T⊆S) :
    phase b S ⊆ phase b T := by
  cases b
  · exact compl_subset_compl.mpr (closedOccupied_mono h)
  · intro x hx
    obtain ⟨z,hz⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨z.val,h z.property⟩,hz⟩

private theorem phase_observed (b : Bool) (S U : Set Plane) {lo hi : Plane}
    (hU : cthickening (1/2) (crossingRectangle lo hi) ⊆ U) (i : Fin 2) :
    rectCross (phase b S) lo hi i ↔ rectCross (phase b (S∩U)) lo hi i := by
  have hpoint (x : Plane) (hx : x∈crossingRectangle lo hi) : x∈phase b S ↔ x∈phase b (S∩U) := by
    have keep (v : S) (hd : dist x v.val≤1/2) : v.val∈U :=
      hU (mem_cthickening_of_dist_le _ _ _ _ hx (by rwa [dist_comm]))
    cases b
    · apply not_congr
      constructor
      · intro h
        obtain ⟨v,hv⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨⟨v.val,v.property,keep v hv⟩,hv⟩
      · exact fun h => closedOccupied_mono inter_subset_left h
    · constructor
      · intro h
        obtain ⟨v,hv⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨⟨v.val,v.property,keep v (show dist x v.val<1/2 from hv).le⟩,hv⟩
      · exact fun h => phase_monotone true _ _ inter_subset_left h
  constructor <;> rintro ⟨a,b,ha,hb,g,hg⟩
  · exact ⟨a,b,ha,hb,g,fun x hx => ⟨(hpoint x (hg hx).2).mp (hg hx).1,(hg hx).2⟩⟩
  · exact ⟨a,b,ha,hb,g,fun x hx => ⟨(hpoint x (hg hx).2).mpr (hg hx).1,(hg hx).2⟩⟩

theorem decreasing_harris (l : ℝ≥0) (D : Set Plane) (hb : Bornology.IsBounded D) (E H : Set Plane → Prop)
    (em : MeasurableSet {ω : Sample | E (sites ω)}) (hm : MeasurableSet {ω : Sample | H (sites ω)})
    (ed : ∀ s t, s⊆t → E t → E s) (hd : ∀ s t, s⊆t → H t → H s)
    (eo : ∀ s, E s ↔ E (s∩D)) (ho : ∀ s, H s ↔ H (s∩D)) :
    processLaw l {ω | E (sites ω)} * processLaw l {ω | H (sites ω)} ≤
      processLaw l {ω | E (sites ω) ∧ H (sites ω)} := by
  let P := processLaw l
  let A := {ω : Sample | E (sites ω)}
  let B := {ω : Sample | H (sites ω)}
  have h := Colors.poisson_harris l D hb (fun s => ¬E s) (fun s => ¬H s) em.compl hm.compl
    (fun s t hst he => fun ht => he (ed s t hst ht)) (fun s t hst hh => fun ht => hh (hd s t hst ht))
    (fun s => not_congr (eo s)) (fun s => not_congr (ho s))
  change P Aᶜ *P Bᶜ ≤ P (Aᶜ∩Bᶜ) at h
  have hr := ENNReal.toReal_mono (measure_ne_top _ _) h
  rw [ENNReal.toReal_mul,←compl_union] at hr
  change P.real Aᶜ *P.real Bᶜ ≤ P.real (A∪B)ᶜ at hr
  rw [measureReal_compl em,measureReal_compl hm,measureReal_compl (em.union hm),probReal_univ] at hr
  have hi := measureReal_union_add_inter (μ:=P) (s:=A) (t:=B) hm (measure_ne_top _ _) (measure_ne_top _ _)
  apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) (measure_ne_top _ _)).mp
  rw [ENNReal.toReal_mul]
  change P.real A * P.real B ≤ P.real (A∩B)
  linarith

theorem phase_rectangles_product {ι : Type*} [Fintype ι] (l : ℝ≥0) (b : Bool)
    (lo hi : ι → Plane) (j : ι → Fin 2) :
    (∏ i, processLaw l {ω | rectCross (phase b (sites ω)) (lo i) (hi i) (j i)}) ≤
      processLaw l {ω | ∀ i, rectCross (phase b (sites ω)) (lo i) (hi i) (j i)} := by
  classical
  let E (i : ι) (s : Set Plane) := rectCross (phase b s) (lo i) (hi i) (j i)
  let D (i : ι) := cthickening (1/2) (crossingRectangle (lo i) (hi i))
  let U := ⋃ i, D i
  have bu : Bornology.IsBounded U := isBounded_iUnion.mpr fun i => (isCompact_crossingRectangle _ _).isBounded.cthickening
  have hloc (i : ι) (s : Set Plane) : E i s ↔ E i (s∩U) := phase_observed b s U (subset_iUnion D i) _
  have monot (i : ι) (s t : Set Plane) (hst : if b then s⊆t else t⊆s) :
      E i s → E i t := rectCross_mono (phase_monotone b s t hst)
  have hm (i : ι) := measurableSet_phase_rect b (lo i) (hi i) (j i)
  have aux (I : Finset ι) : MeasurableSet {ω : Sample | ∀ i∈I, E i (sites ω)} ∧
      (∏ i∈I,processLaw l {ω | E i (sites ω)}) ≤ processLaw l {ω | ∀ i∈I, E i (sites ω)} := by
    induction I using Finset.induction_on with
    | empty => simp
    | insert i I hi ih =>
      have he : {ω : Sample | ∀ j∈insert i I, E j (sites ω)} = {ω | E i (sites ω) ∧ ∀ j∈I,E j (sites ω)} := by
        ext ω; simp
      rw [he,Finset.prod_insert hi]
      refine ⟨(hm i).inter ih.1,?_⟩
      apply (mul_le_mul_right ih.2 (processLaw l {ω | E i (sites ω)})).trans
      cases b with
      | false =>
        exact decreasing_harris l U bu (E i) (fun s => ∀ k∈I,E k s) (hm i) ih.1 (fun s t h => monot i t s h)
          (fun s t h hh j hj => monot j t s h (hh j hj)) (hloc i)
          (fun s => forall_congr' fun k => forall_congr' fun _ => hloc k s)
      | true =>
        exact Colors.poisson_harris l U bu (E i) (fun s => ∀ k∈I,E k s) (hm i) ih.1 (fun s t h => monot i s t h)
          (fun s t h hh j hj => monot j s t h (hh j hj)) (hloc i)
          (fun s => forall_congr' fun k => forall_congr' fun _ => hloc k s)
  simpa [E] using (aux Finset.univ).2

end OMA.S_mo_128912.Sprinkling
end

/- Module KSTEvents -/
section
/-! Rectangle, arm, bridge and quasi-crossing events of Köhler-Schindler
and Tassion for a subset of the Euclidean plane. A wall contains an inner
vertical arm and an outer path leading from that arm to the specified side. -/
namespace OMA.S_mo_128912.Sprinkling.KST
open MeasureTheory ProbabilityTheory Set Metric OMA.S_mo_128912.Geometry
open scoped ENNReal NNReal

def box (w h : ℝ) : Set Plane :=
  crossingRectangle (axisCorner 0 (-w) (-h)) (axisCorner 0 w h)

def joins (O D L R : Set Plane) : Prop :=
  ∃ a ∈ L, ∃ c ∈ R, JoinedIn (O ∩ D) a c

def target (t h : ℝ) : Set Plane := {x | |x 0|≤t ∧ x 1=h}

def side (h : ℝ) : Set Plane := {x | x 0=h}

def leftArc (β m : ℝ) : Set Plane := {x |
  x 0 = -((1+β)*m) ∨ (|x 1|=m ∧ x 0≤-(β*m))}

def rightArc (β m : ℝ) : Set Plane := {x |
  x 0 = (1+β)*m ∨ (|x 1|=m ∧ β*m≤x 0)}

def bridge (β m : ℝ) (O : Set Plane) : Prop :=
  joins O (box ((1+β)*m) m) (leftArc β m) (rightArc β m)

def tracesArm (β m : ℝ) (K : Set Plane) : Prop :=
  ∃ a ∈ target (β*m) (-m), ∃ c ∈ target (β*m) m,
    ∃ γ : Path a c, range γ = K ∧ K ⊆ box ((1+β)*m) m

def arm (β m : ℝ) (O : Set Plane) : Prop := ∃ K, tracesArm β m K ∧ K ⊆ O

def wall (β n m : ℝ) (s : ℝ) (O : Set Plane) : Prop :=
  ∃ K, tracesArm β m K ∧ K ⊆ O ∧ joins O (box ((1+3*β)*n) n) K (side s)

def quasi (β n m : ℝ) (O : Set Plane) : Prop :=
  wall β n m (-((1+3*β)*n)) O ∧ wall β n m ((1+3*β)*n) O

def escaping (β m k : ℝ) (O : Set Plane) : Prop :=
  ∃ K, tracesArm β m K ∧ K⊆O ∧ ¬arm β k K

theorem tracesArm_compact {β m : ℝ} {K : Set Plane} (h : tracesArm β m K) : IsCompact K := by
  obtain ⟨a,_,c,_,γ,rfl,_⟩ := h
  exact isCompact_range γ.continuous

theorem tracesArm_joined {β m : ℝ} {K : Set Plane} (h : tracesArm β m K)
    {x y : Plane} (hx : x∈K) (hy : y∈K) : JoinedIn K x y := by
  obtain ⟨a,_,c,_,γ,rfl,_⟩ := h
  obtain ⟨t,rfl⟩ := hx
  obtain ⟨u,rfl⟩ := hy
  exact ⟨γ.subpath t u,fun z => mem_range_self (f:=γ) (Set.Icc.convexComb t u z)⟩

theorem arm_iff_joins (β m : ℝ) (O : Set Plane) :
    arm β m O ↔ joins O (box ((1+β)*m) m) (target (β*m) (-m)) (target (β*m) m) := by
  constructor
  · rintro ⟨K,⟨a,ha,c,hc,γ,rfl,hγ⟩,hs⟩
    exact ⟨a,ha,c,hc,γ,fun t => ⟨hs ⟨t,rfl⟩,hγ ⟨t,rfl⟩⟩⟩
  · rintro ⟨a,ha,c,hc,γ,hγ⟩
    exact ⟨range γ,⟨a,ha,c,hc,γ,rfl,fun z ⟨t,ht⟩ => ht ▸ (hγ t).2⟩,fun z ⟨t,ht⟩ => ht ▸ (hγ t).1⟩

theorem box_mono {a b c d : ℝ} (ha : a≤b) (hc : c≤d) : box a c ⊆ box b d := by
  intro x hx j
  have h := hx j
  fin_cases j <;> simp [axisCorner] at h ⊢ <;> constructor <;> linarith [h.1,h.2]

private theorem wall_down {β n m k s : ℝ} {O : Set Plane}
    (hm : box ((1+β)*m) m ⊆ box ((1+3*β)*n) n)
    (h : wall β n m s O) (he : ¬escaping β m k O) : wall β n k s O := by
  obtain ⟨K,hK,ho,a,ha,c,hc,hh⟩ := h
  have hk : arm β k K := by by_contra! hn; exact he ⟨K,hK,ho,hn⟩
  obtain ⟨J,hJ,hJK⟩ := hk
  obtain ⟨u,hu,v,hv,γ,hγ,hn⟩ := hJ
  have hu' : u∈J := hγ ▸ γ.source_mem_range
  have hsubset : K ⊆ box ((1+β)*m) m := by
    obtain ⟨_,_,_,_,_,_,hsub⟩ := hK
    exact hsub
  refine ⟨J,⟨u,hu,v,hv,γ,hγ,hn⟩,hJK.trans ho,u,hu',c,hc,?_⟩
  have he : K ⊆ O ∩ box ((1+3*β)*n) n := fun x hx => ⟨ho hx,hm (hsubset hx)⟩
  exact ((tracesArm_joined hK (hJK hu') ha).mono he).trans hh

/-- If both inner wall traces carry a still smaller arm, each wall is
also a wall from that smaller scale. -/
theorem quasi_subset_deeper_or_escape {β n m k : ℝ} {O : Set Plane}
    (hm : box ((1+β)*m) m ⊆ box ((1+3*β)*n) n) (h : quasi β n m O) :
    quasi β n k O ∨ escaping β m k O := by
  by_cases he : escaping β m k O
  · exact Or.inr he
  · exact Or.inl ⟨wall_down hm h.1 he,wall_down hm h.2 he⟩

end OMA.S_mo_128912.Sprinkling.KST
end

/- Module KSTGate -/
section
namespace OMA.S_mo_128912.Sprinkling.KST
open Set Metric MeasureTheory ProbabilityTheory Filter TopologicalSpace Bornology
open scoped ENNReal NNReal unitInterval
open OMA.S_mo_128912.Geometry
def rect (xl xr yl yr : ℝ) : Set Plane :=
  crossingRectangle (axisCorner 0 xl yl) (axisCorner 0 xr yr)

theorem mem_rect {x : Plane} {xl xr yl yr : ℝ} :
    x∈rect xl xr yl yr ↔ (xl ≤ x 0 ∧ x 0 ≤ xr) ∧ (yl ≤ x 1 ∧ x 1 ≤ yr) := by
  constructor
  · intro hx
    exact ⟨by simpa using hx 0,by simpa using hx 1⟩
  · rintro ⟨hx,hy⟩ j
    fin_cases j
    · simpa using hx
    · simpa using hy
theorem path_trace_joined {a b x y : Plane} (γ : Path a b) (hx : x∈range γ) (hy : y∈range γ) :
    JoinedIn (range γ) x y := by
  obtain ⟨s,rfl⟩ := hx
  obtain ⟨t,rfl⟩ := hy
  exact ⟨γ.subpath s t,fun u => mem_range_self (f:=γ) (Set.Icc.convexComb s t u)⟩

end OMA.S_mo_128912.Sprinkling.KST
end

/- Module KSTBottomArch -/
section
/-! A bottom-to-bottom arch with endpoints flanking the base of a vertical
crossing must hit that crossing. All helper segments lie in an exterior collar. -/
namespace OMA.S_mo_128912.Sprinkling.KST
open OMA.S_mo_128912.Geometry Set Metric
open scoped unitInterval

theorem segment_coord_le {a b x : Plane} {i : Fin 2} {t : ℝ} (ha : a i ≤ t) (hb : b i ≤ t)
    (hx : x ∈ segment ℝ a b) : x i ≤ t := by
  obtain ⟨p,q,hp,hq,hs,rfl⟩ := hx
  change (p • a + q • b) i ≤ t
  have he : (p • a+q • b) i = p*a i+q*b i := by simp
  rw [he]
  nlinarith [mul_nonneg hp (sub_nonneg.mpr ha),mul_nonneg hq (sub_nonneg.mpr hb),
    congrArg (fun v : ℝ => v*t) hs]

theorem segment_coord_ge {a b x : Plane} {i : Fin 2} {t : ℝ} (ha : t ≤ a i) (hb : t ≤ b i)
    (hx : x ∈ segment ℝ a b) : t ≤ x i := by
  obtain ⟨p,q,hp,hq,hs,rfl⟩ := hx
  have he : (p • a+q • b) i = p*a i+q*b i := by simp
  rw [he]
  nlinarith [mul_nonneg hp (sub_nonneg.mpr ha),mul_nonneg hq (sub_nonneg.mpr hb),
    congrArg (fun v : ℝ => v*t) hs]

theorem segment_coord_lt_end {a b x : Plane} {i : Fin 2} (ha : a i < b i)
    (hx : x ∈ segment ℝ a b) (hne : x ≠ b) : x i < b i := by
  obtain ⟨p,q,hp,_,hs,rfl⟩ := hx
  have hp' : p ≠ 0 := by
    intro h; have hq : q=1 := by linarith
    exact hne (by simp [h,hq])
  have he : (p • a+q • b) i = p*a i+q*b i := by simp
  rw [he]
  nlinarith [mul_pos (lt_of_le_of_ne hp hp'.symm) (sub_pos.mpr ha),congrArg (fun v : ℝ => v*b i) hs]

theorem segment_coord_gt_end {a b x : Plane} {i : Fin 2} (ha : b i < a i)
    (hx : x ∈ segment ℝ a b) (hne : x ≠ b) : b i < x i := by
  obtain ⟨p,q,hp,_,hs,rfl⟩ := hx
  have hp' : p ≠ 0 := by
    intro h; have hq : q=1 := by linarith
    exact hne (by simp [h,hq])
  have he : (p • a+q • b) i = p*a i+q*b i := by simp
  rw [he]
  nlinarith [mul_pos (lt_of_le_of_ne hp hp'.symm) (sub_pos.mpr ha),congrArg (fun v : ℝ => v*b i) hs]

/-- This statement only assumes a shared enclosing rectangle, with no
regularity or avoidance condition on either original continuous path. -/
theorem bottom_arch_meets_vertical {xl xr yl yr : ℝ} (hw : xl<xr) (hh : yl<yr)
    {a b c d : Plane} (A : Path a b) (V : Path c d)
    (hA : range A ⊆ rect xl xr yl yr) (hV : range V ⊆ rect xl xr yl yr)
    (ha : a 1=yl) (hb : b 1=yl) (hc : c 1=yl) (hd : d 1=yr)
    (hac : a 0<c 0) (hcb : c 0<b 0) : (range A ∩ range V).Nonempty := by
  let D := rect xl xr (yl-1) yr
  let W : Set Plane := {z | z 1<yl ∧ (z 0≤a 0 ∨ b 0≤z 0)}
  let C : Set Plane := {z | z 0=c 0 ∧ z 1≤yl}
  let L := axisCorner 0 xl (yl-1)
  let R := axisCorner 0 xr (yl-1)
  let M := axisCorner 0 (c 0) (yl-1)
  have bu : rect xl xr yl yr ⊆ D := by
    intro z hz
    rcases mem_rect.mp hz with ⟨hx,hy⟩
    exact mem_rect.mpr ⟨hx,by linarith [hy.1],hy.2⟩
  have cA := (convex_crossingRectangle (axisCorner 0 xl (yl-1)) (axisCorner 0 xr yr))
  have inD (t : ℝ) (ht : xl ≤ t ∧ t ≤ xr) : axisCorner 0 t (yl-1) ∈ D :=
    mem_rect.mpr (by simpa using And.intro ht (And.intro (le_refl (yl-1)) (by linarith : yl-1 ≤ yr)))
  have extL : JoinedIn ((range A∪W)∩D) L a := by
    apply JoinedIn.of_segment_subset
    intro z hz
    refine ⟨?_,cA.segment_subset (inD xl ⟨le_rfl,hw.le⟩) (bu (hA A.source_mem_range)) hz⟩
    by_cases he : z=a
    · exact Or.inl (he ▸ A.source_mem_range)
    · right
      refine ⟨(segment_coord_lt_end (i:=1) (a:=L) (b:=a) (by change yl-1<a 1; linarith) hz he).trans_eq ha,Or.inl ?_⟩
      exact segment_coord_le (i:=0) (mem_rect.mp (hA A.source_mem_range)).1.1 le_rfl hz
  have extR : JoinedIn ((range A∪W)∩D) R b := by
    apply JoinedIn.of_segment_subset
    intro z hz
    refine ⟨?_,cA.segment_subset (inD xr ⟨hw.le,le_rfl⟩) (bu (hA A.target_mem_range)) hz⟩
    by_cases he : z=b
    · exact Or.inl (he ▸ A.target_mem_range)
    · right
      refine ⟨(segment_coord_lt_end (i:=1) (a:=R) (b:=b) (by change yl-1<b 1; linarith) hz he).trans_eq hb,Or.inr ?_⟩
      exact segment_coord_ge (i:=0) (mem_rect.mp (hA A.target_mem_range)).1.2 le_rfl hz
  have extV : JoinedIn ((range V∪C)∩D) M c := by
    apply JoinedIn.of_segment_subset
    intro z hz
    refine ⟨Or.inr ⟨?_,?_⟩,cA.segment_subset (inD (c 0) (mem_rect.mp (hV V.source_mem_range)).1) (bu (hV V.source_mem_range)) hz⟩
    · exact le_antisymm (segment_coord_le (i:=0) (a:=M) le_rfl le_rfl hz) (segment_coord_ge (i:=0) (a:=M) le_rfl le_rfl hz)
    · exact segment_coord_le (i:=1) (a:=M) (by change yl-1 ≤ yl; linarith) hc.le hz
  have aJ : JoinedIn ((range A∪W)∩D) a b := ⟨A,fun t => ⟨Or.inl (mem_range_self t),bu (hA (mem_range_self t))⟩⟩
  have vJ : JoinedIn ((range V∪C)∩D) c d := ⟨V,fun t => ⟨Or.inl (mem_range_self t),bu (hV (mem_range_self t))⟩⟩
  obtain ⟨H,hH⟩ := (extL.trans aJ).trans extR.symm
  obtain ⟨Y,hY⟩ := extV.trans vJ
  have hor : rectCross (range A∪W) (axisCorner 0 xl (yl-1)) (axisCorner 0 xr yr) 0 :=
    ⟨L,R,rfl,rfl,H,by rintro _ ⟨t,rfl⟩; exact hH t⟩
  have ver : rectCross (range V∪C) (axisCorner 0 xl (yl-1)) (axisCorner 0 xr yr) 1 :=
    ⟨M,d,rfl,hd,Y,by rintro _ ⟨t,rfl⟩; exact hY t⟩
  obtain ⟨z,⟨hX,hZ⟩,_⟩ := rectCross_intersect (fun i => by fin_cases i <;> simp [hw,show yl-1<yr by linarith]) hor ver
  rcases hX with hX|hX <;> rcases hZ with hZ|hZ
  · exact ⟨z,hX,hZ⟩
  · have he : z=c := by
      ext i
      fin_cases i
      · exact hZ.1
      · exact (le_antisymm hZ.2 (mem_rect.mp (hA hX)).2.1).trans hc.symm
    exact ⟨z,hX,he ▸ V.source_mem_range⟩
  · exact ((not_lt_of_ge (mem_rect.mp (hV hZ)).2.1) hX.1).elim
  · rcases hX.2 with hl|hr <;> linarith [hZ.1]

end OMA.S_mo_128912.Sprinkling.KST
end

/- Module KSTCorridor -/
section
namespace OMA.S_mo_128912.Sprinkling.KST
open Set Metric MeasureTheory ProbabilityTheory Filter TopologicalSpace Bornology
open scoped ENNReal NNReal unitInterval
open OMA.S_mo_128912.Geometry
theorem mem_box_bounds {z : Plane} {w h : ℝ} :
    z ∈ box w h ↔ (-w ≤ z 0 ∧ z 0 ≤ w) ∧ (-h ≤ z 1 ∧ z 1 ≤ h) := by
  constructor
  · intro hz
    exact ⟨by simpa using hz 0,by simpa using hz 1⟩
  · rintro ⟨hx,hy⟩ j
    fin_cases j
    · simpa using hx
    · simpa using hy

end OMA.S_mo_128912.Sprinkling.KST
end

/- Module KSTAssociation -/
section
/-! Positive association and measurability for any increasing geometric
event witnessed by a compact subset of one Boolean phase in a bounded
window. No descriptive-set-theoretic hypothesis on the family of
witnesses is required. -/
namespace OMA.S_mo_128912.Sprinkling.KST
open MeasureTheory ProbabilityTheory Set Metric Bornology TopologicalSpace OMA.S_mo_128912.Geometry
open scoped ENNReal NNReal

structure Witnessed (D : Set Plane) (E : Set Plane → Prop) : Prop where
  mono : ∀ {S T}, S⊆T → E S → E T
  witness : ∀ {S}, E S → ∃ K : Set Plane, IsCompact K ∧ K⊆S ∩ D ∧ E K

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


def phaseBall (b : Bool) (i : BallCode) (S : Set Plane) : Prop :=
  if b then certifiedBall S i (1/2) else vacantBall S i

private theorem measurable_phaseBall (b : Bool) (i : BallCode) :
    MeasurableSet {ω : Sample | phaseBall b i (sites ω)} := by
  cases b
  · have h : MeasurableSet {ω | ∃ w ∈ sites ω, dist (basisCenter i) w < basisRadius i + 1/2} :=
      measurable_exists_site _ fun k => measurableSet_lt (measurable_const.dist (measurable_siteAt k)) measurable_const
    convert h.compl using 1
    ext ω
    simp [phaseBall,vacantBall,not_lt]
  · apply measurable_exists_site
    intro k
    exact measurableSet_lt ((measurable_const.dist (measurable_siteAt k)).add measurable_const) measurable_const

private theorem phase_eq_basis (b : Bool) (ω : Sample) :
    phase b (sites ω) = ⋃ i : {i // phaseBall b i (sites ω)}, basisBall i.val := by
  cases b
  · exact vacant_eq_basis ω
  · ext x
    constructor
    · intro hx
      have hsub : ({x}:Set Plane)⊆openOccupied (sites ω) := singleton_subset_iff.mpr hx
      obtain ⟨F,hF,hcov⟩ := finite_occupied_ball_cover isCompact_singleton hsub
      obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hcov (mem_singleton x))
      exact mem_iUnion.mpr ⟨⟨i,hF i hi⟩,hx⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨w,hw,hd⟩ := i.property
      apply mem_iUnion.mpr
      refine ⟨⟨w,hw⟩,?_⟩
      change dist x w < 1/2
      change dist x (basisCenter i.val) < basisRadius i.val at hi
      linarith [dist_triangle x (basisCenter i.val) w]

theorem Witnessed.measurable {D : Set Plane} {E : Set Plane → Prop} (h : Witnessed D E) (b : Bool) :
    MeasurableSet {ω : Sample | E (phase b (sites ω))} := by
  classical
  have cert (ω : Sample) : E (phase b (sites ω)) ↔ ∃ F : Finset BallCode,
      (∀ i∈F,phaseBall b i (sites ω)) ∧ E (⋃ i∈F,basisBall i) := by
    constructor
    · intro he
      obtain ⟨K,hK,hs,hE⟩ := h.witness he
      have hc : K⊆phase b (sites ω) := fun x hx => (hs hx).1
      rw [phase_eq_basis b ω] at hc
      obtain ⟨G,hG⟩ := hK.elim_finite_subcover (fun i : {i // phaseBall b i (sites ω)} => basisBall i.val)
        (fun _ => isOpen_ball) hc
      refine ⟨G.image Subtype.val,?_,h.mono ?_ hE⟩
      · intro i hi
        obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hi
        exact t.property
      · intro x hx
        obtain ⟨j,hj,ht⟩ := mem_iUnion₂.mp (hG hx)
        exact mem_iUnion₂.mpr ⟨j.val,Finset.mem_image_of_mem _ hj,ht⟩
    · rintro ⟨F,hF,hE⟩
      apply h.mono _ hE
      rw [phase_eq_basis]
      intro x hx
      obtain ⟨i,hi,ht⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨⟨i,hF i hi⟩,ht⟩
  simp_rw [cert,Set.ofPred_exists]
  refine .iUnion fun F => MeasurableSet.inter ?_ (MeasurableSet.const _)
  change MeasurableSet {ω : Sample | ∀ i∈F,phaseBall b i (sites ω)}
  simp only [Set.ofPred_forall]
  refine .iInter fun i => ?_
  by_cases hi : i∈F
  · simpa [hi] using measurable_phaseBall b i
  · simp [hi]

private theorem phase_point (b : Bool) (S D U : Set Plane) (hD : cthickening (1/2) D⊆U)
    {x : Plane} (hx : x∈D) : x∈phase b S ↔ x∈phase b (S∩U) := by
  have keep (v : S) (hd : dist x v.val≤1/2) : v.val∈U :=
    hD (mem_cthickening_of_dist_le _ _ _ _ hx (by rwa [dist_comm]))
  cases b
  · apply not_congr
    constructor
    · intro h
      obtain ⟨v,hv⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨⟨v.val,v.property,keep v hv⟩,hv⟩
    · exact fun h => closedOccupied_mono inter_subset_left h
  · constructor
    · intro h
      obtain ⟨v,hv⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨⟨v.val,v.property,keep v (show dist x v.val<1/2 from hv).le⟩,hv⟩
    · intro h
      obtain ⟨v,hv⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨⟨v.val,v.property.1⟩,hv⟩

theorem Witnessed.observed {D : Set Plane} {E : Set Plane → Prop} (h : Witnessed D E)
    (b : Bool) (S U : Set Plane) (hD : cthickening (1/2) D⊆U) :
    E (phase b S) ↔ E (phase b (S∩U)) := by
  constructor
  · intro he
    obtain ⟨K,_,hs,hK⟩ := h.witness he
    exact h.mono (fun x hx => (phase_point b S D U hD (hs hx).2).mp (hs hx).1) hK
  · intro he
    obtain ⟨K,_,hs,hK⟩ := h.witness he
    exact h.mono (fun x hx => (phase_point b S D U hD (hs hx).2).mpr (hs hx).1) hK

private theorem phase_order (b : Bool) {S T : Set Plane} (hst : if b then S⊆T else T⊆S) :
    phase b S ⊆ phase b T := by
  cases b
  · exact compl_subset_compl.mpr (closedOccupied_mono hst)
  · intro x hx
    obtain ⟨z,hz⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨z.val,hst z.property⟩,hz⟩

theorem Witnessed.harris {D U : Set Plane} {E H : Set Plane → Prop}
    (hE : Witnessed D E) (hH : Witnessed U H) (hD : IsBounded D) (hU : IsBounded U)
    (l : ℝ≥0) (b : Bool) :
    processLaw l {ω | E (phase b (sites ω))} * processLaw l {ω | H (phase b (sites ω))} ≤
    processLaw l {ω | E (phase b (sites ω)) ∧ H (phase b (sites ω))} := by
  let V := cthickening (1/2) D ∪ cthickening (1/2) U
  have hV : IsBounded V := hD.cthickening.union hU.cthickening
  have h1 (S) := hE.observed b S V subset_union_left
  have h2 (S) := hH.observed b S V subset_union_right
  obtain hE' := hE.measurable b
  obtain hH' := hH.measurable b
  cases b with
  | false =>
    exact decreasing_harris l V hV (fun s => E (phase false s)) (fun s => H (phase false s))
      hE' hH' (fun _ _ h => hE.mono (phase_order false h)) (fun _ _ h => hH.mono (phase_order false h)) h1 h2
  | true =>
    exact Colors.poisson_harris l V hV (fun s => E (phase true s)) (fun s => H (phase true s))
      hE' hH' (fun _ _ h => hE.mono (phase_order true h)) (fun _ _ h => hH.mono (phase_order true h)) h1 h2

end OMA.S_mo_128912.Sprinkling.KST
end

/- Module KSTProbability -/
section
namespace OMA.S_mo_128912.Sprinkling.KST
open MeasureTheory ProbabilityTheory Set Metric Bornology OMA.S_mo_128912.Geometry
open scoped ENNReal NNReal

theorem Witnessed.enlarge {D U : Set Plane} {E : Set Plane → Prop} (he : Witnessed D E) (h : D⊆U) :
    Witnessed U E where
  mono := he.mono
  witness := by
    intro S hS
    obtain ⟨K,ha,hK,hE⟩ := he.witness hS
    exact ⟨K,ha,fun x hx => ⟨(hK hx).1,h (hK hx).2⟩,hE⟩

theorem Witnessed.and {D U : Set Plane} {E H : Set Plane → Prop} (he : Witnessed D E) (hh : Witnessed U H) :
    Witnessed (D∪U) (fun O => E O ∧ H O) where
  mono := fun h hs => ⟨he.mono h hs.1,hh.mono h hs.2⟩
  witness := by
    intro S hS
    obtain ⟨K,hK,hk,hE⟩ := he.witness hS.1
    obtain ⟨J,hJ,hj,hH⟩ := hh.witness hS.2
    refine ⟨K∪J,hK.union hJ,?_,he.mono subset_union_left hE,hh.mono subset_union_right hH⟩
    rintro x (h|h)
    · exact ⟨(hk h).1,Or.inl (hk h).2⟩
    · exact ⟨(hj h).1,Or.inr (hj h).2⟩

theorem witnessed_joins (D L R : Set Plane) : Witnessed D (fun O => joins O D L R) where
  mono := by
    rintro S T h ⟨a,ha,c,hc,γ,hγ⟩
    exact ⟨a,ha,c,hc,γ,fun t => ⟨h (hγ t).1,(hγ t).2⟩⟩
  witness := by
    rintro S ⟨a,ha,c,hc,γ,hγ⟩
    exact ⟨range γ,isCompact_range γ.continuous,fun _ ⟨t,ht⟩ => ht ▸ hγ t,
      a,ha,c,hc,γ,fun t => ⟨mem_range_self t,(hγ t).2⟩⟩

theorem witnessed_bridge (β m : ℝ) : Witnessed (box ((1+β)*m) m) (bridge β m) :=
  witnessed_joins _ _ _

theorem witnessed_arm (β m : ℝ) : Witnessed (box ((1+β)*m) m) (arm β m) := by
  have h : arm β m = fun O => joins O (box ((1+β)*m) m) (target (β*m) (-m)) (target (β*m) m) :=
    funext fun _ => propext (arm_iff_joins _ _ _)
  rw [h]
  exact witnessed_joins _ _ _

theorem witnessed_escaping (β m k : ℝ) : Witnessed (box ((1+β)*m) m) (escaping β m k) where
  mono := by
    rintro S T h ⟨K,hK,hs,he⟩
    exact ⟨K,hK,hs.trans h,he⟩
  witness := by
    rintro S ⟨K,hK,hs,he⟩
    have hb : K⊆box ((1+β)*m) m := by obtain ⟨_,_,_,_,_,_,hs⟩ := hK; exact hs
    exact ⟨K,tracesArm_compact hK,fun x hx => ⟨hs hx,hb hx⟩,K,hK,Subset.rfl,he⟩

theorem witnessed_wall (β n m s : ℝ) :
    Witnessed (box ((1+β)*m) m ∪ box ((1+3*β)*n) n) (wall β n m s) where
  mono := by
    rintro S T h ⟨K,ha,hk,hj⟩
    exact ⟨K,ha,hk.trans h,(witnessed_joins _ _ _).mono h hj⟩
  witness := by
    rintro S ⟨K,ha,hk,hj⟩
    have hb : K⊆box ((1+β)*m) m := by obtain ⟨_,_,_,_,_,_,hs⟩ := ha; exact hs
    obtain ⟨J,hJ,hs,h⟩ := (witnessed_joins _ _ _).witness hj
    refine ⟨K∪J,(tracesArm_compact ha).union hJ,?_,K,ha,subset_union_left,(witnessed_joins _ _ _).mono subset_union_right h⟩
    rintro x (h|h)
    · exact ⟨hk h,Or.inl (hb h)⟩
    · exact ⟨(hs h).1,Or.inr (hs h).2⟩

theorem witnessed_quasi (β n m : ℝ) :
    Witnessed (box ((1+β)*m) m ∪ box ((1+3*β)*n) n) (quasi β n m) := by
  change Witnessed _ (fun O => wall β n m (-((1+3*β)*n)) O ∧ wall β n m ((1+3*β)*n) O)
  simpa only [union_self] using (witnessed_wall β n m (-((1+3*β)*n))).and (witnessed_wall β n m ((1+3*β)*n))

theorem Witnessed.rigid {D : Set Plane} {E : Set Plane → Prop} (h : Witnessed D E) (e : Plane ≃ᵢ Plane) :
    Witnessed (e.symm '' D) (fun O => E (e '' O)) where
  mono := fun hab => h.mono (image_mono hab)
  witness := by
    intro S hs
    obtain ⟨K,hc,hsub,hE⟩ := h.witness hs
    refine ⟨e.symm '' K,hc.image e.symm.continuous,?_,h.mono ?_ hE⟩
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,hy,he⟩ := (hsub hx).1
      exact ⟨by rwa [←he,e.symm_apply_apply],⟨x,(hsub hx).2,rfl⟩⟩
    · intro x hx
      exact ⟨e.symm x,⟨x,hx,rfl⟩,e.apply_symm_apply x⟩

noncomputable def prob (l : ℝ≥0) (b : Bool) (E : Set Plane → Prop) : ℝ :=
  (processLaw l).real {ω | E (phase b (sites ω))}

theorem prob_nonneg (l : ℝ≥0) (b : Bool) (E : Set Plane → Prop) : 0 ≤ prob l b E :=
  measureReal_nonneg

theorem prob_le_one (l : ℝ≥0) (b : Bool) (E : Set Plane → Prop) : prob l b E ≤ 1 := by
  calc
    _ ≤ (processLaw l).real univ := measureReal_mono (subset_univ _)
    _ = _ := probReal_univ

theorem Witnessed.prob_rigid {D : Set Plane} {E : Set Plane → Prop} (h : Witnessed D E) (l : ℝ≥0) (b : Bool)
    (e : Plane ≃ᵢ Plane) : prob l b (fun O => E (e '' O)) = prob l b E := by
  have he := ConfigLaw.measure_rigid_sites l e (E:=fun S => E (phase b S)) (h.measurable b)
  simp only [phase_rigid] at he
  exact congrArg ENNReal.toReal he

theorem Witnessed.prob_harris {D U : Set Plane} {E H : Set Plane → Prop}
    (hE : Witnessed D E) (hH : Witnessed U H) (hD : IsBounded D) (hU : IsBounded U) (l : ℝ≥0) (b : Bool) :
    prob l b E * prob l b H ≤ prob l b (fun O => E O ∧ H O) := by
  have hh := ENNReal.toReal_mono (measure_ne_top _ _) (hE.harris hH hD hU l b)
  simpa only [prob,measureReal_def,ENNReal.toReal_mul] using hh

theorem prob_mono (l : ℝ≥0) (b : Bool) {E H : Set Plane → Prop} (h : ∀ O, E O → H O) :
    prob l b E ≤ prob l b H := measureReal_mono (fun ω => h _)

theorem prob_union_le (l : ℝ≥0) (b : Bool) (E H : Set Plane → Prop) :
    prob l b (fun O => E O ∨ H O) ≤ prob l b E + prob l b H :=
  measureReal_union_le _ _

theorem box_bounded (w h : ℝ) : IsBounded (box w h) :=
  (isCompact_crossingRectangle _ _).isBounded

end OMA.S_mo_128912.Sprinkling.KST
end

/- Module KSTPlacement -/
section
namespace OMA.S_mo_128912.Sprinkling.KST
open MeasureTheory ProbabilityTheory Set Metric Bornology OMA.S_mo_128912.Geometry
open scoped ENNReal NNReal unitInterval

def Local (E : Set Plane → Prop) : Prop := ∃ D : Set Plane, IsBounded D ∧ Witnessed D E

def placed (e : Plane ≃ᵢ Plane) (E : Set Plane → Prop) (O : Set Plane) : Prop :=
  E (e.symm '' O)

theorem Local.place {E : Set Plane → Prop} (h : Local E) (e : Plane ≃ᵢ Plane) : Local (placed e E) := by
  obtain ⟨D,hD,he⟩ := h
  exact ⟨_,e.symm.symm.isometry.lipschitz.isBounded_image hD,he.rigid e.symm⟩

theorem Local.prob_placed {E : Set Plane → Prop} (h : Local E) (l : ℝ≥0) (b : Bool) (e : Plane ≃ᵢ Plane) :
    prob l b (placed e E) = prob l b E := by
  obtain ⟨_,_,h⟩ := h
  exact h.prob_rigid l b e.symm

theorem Local.and {E H : Set Plane → Prop} (he : Local E) (hh : Local H) : Local (fun O => E O ∧ H O) := by
  obtain ⟨D,hD,h⟩ := he
  obtain ⟨U,hU,g⟩ := hh
  exact ⟨_,hD.union hU,h.and g⟩

theorem Local.fkg {E H : Set Plane → Prop} (he : Local E) (hh : Local H) (l : ℝ≥0) (b : Bool) :
    prob l b E *prob l b H ≤ prob l b (fun O => E O ∧ H O) := by
  obtain ⟨D,hD,h⟩ := he
  obtain ⟨U,hU,g⟩ := hh
  exact h.prob_harris g hD hU l b

theorem placed_joins {e : Plane ≃ᵢ Plane} {O D L R : Set Plane}
    (h : placed e (fun T => joins T D L R) O) :
    ∃ a∈L, ∃ c∈R, ∃ γ : Path (e a) (e c), range γ ⊆ O ∩ (e '' D) := by
  obtain ⟨a,ha,c,hc,γ,hγ⟩ := h
  refine ⟨a,ha,c,hc,γ.map e.continuous,?_⟩
  rintro x ⟨t,rfl⟩
  obtain ⟨y,hy,he⟩ := (hγ t).1
  refine ⟨?_,⟨γ t,(hγ t).2,rfl⟩⟩
  change e (γ t)∈O
  rwa [←he,e.apply_symm_apply]
noncomputable def translation (x y : ℝ) : Plane ≃ᵢ Plane := IsometryEquiv.addRight (axisCorner 0 x y)

end OMA.S_mo_128912.Sprinkling.KST
end

/- Module KSTBridgeReflection -/
section
/-! KST's reflection step for one-ended bridges and bottom arches. -/
namespace OMA.S_mo_128912.Sprinkling.KST
open OMA.S_mo_128912.Geometry Set Metric

def bottomGate (left : Bool) (β m : ℝ) : Set Plane :=
  {z | z 1 = -m ∧ if left then z 0 ≤ -(β*m) else β*m ≤ z 0}

def bridgeEnd (β m : ℝ) (O : Set Plane) : Prop :=
  joins O (box ((1+β)*m) m) (leftArc β m) (bottomGate false β m)

def bottomArch (β m : ℝ) (O : Set Plane) : Prop :=
  joins O (box ((1+β)*m) m) (bottomGate true β m) (bottomGate false β m)


private def outerQuadrant (w m t sx sy : ℝ) : Set Plane :=
  {z | z ∉ box w m ∧ t < sx*z 0 ∧ 0 < sy*(z 1+m)}

private lemma mix_above {a b r u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (ha : r ≤ a) (hb : r < b) :
    r < (1-u)*a+u*b := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr ha),mul_pos hu (sub_pos.mpr hb)]

private theorem extend_to_corner {P : Set Plane} {w m t sx sy : ℝ} {p : Plane}
    (hm : 0 ≤ m) (htw : t ≤ w) (hsx : sx = -1 ∨ sx = 1) (hsy : sy = -1 ∨ sy = 1)
    (hp : p ∈ P) (hK : p ∈ box w m) (hx : t ≤ sx*p 0) (hy : 0 ≤ sy*(p 1+m))
    (hedge : sx*p 0 = w ∨ sy*p 1 = m) :
    JoinedIn ((P ∪ outerQuadrant w m t sx sy) ∩ box (w+1) (m+1)) p
      (axisCorner 0 (sx*(w+1)) (sy*(m+1))) := by
  let q := axisCorner 0 (sx*(w+1)) (sy*(m+1))
  have hq0 : q 0 = sx*(w+1) := by simp [q]
  have hq1 : q 1 = sy*(m+1) := by simp [q]
  have hw : 0 ≤ w := by have h := (mem_box_bounds.mp hK).1; linarith [h.1,h.2]
  have hqx : sx*q 0 = w+1 := by rw [hq0]; rcases hsx with rfl|rfl <;> ring
  have hqy : sy*q 1 = m+1 := by rw [hq1]; rcases hsy with rfl|rfl <;> ring
  have hqyp : 0 < sy*(q 1+m) := by rw [hq1]; rcases hsy with rfl|rfl <;> linarith
  have hqB : q ∈ box (w+1) (m+1) := by
    apply mem_box_bounds.mpr
    rw [hq0,hq1]
    rcases hsx with rfl|rfl <;> rcases hsy with rfl|rfl <;> constructor <;> constructor <;> linarith
  have hpB := box_mono (by linarith : w ≤ w+1) (by linarith : m ≤ m+1) hK
  apply JoinedIn.of_segment_subset
  intro z hz
  refine ⟨?_,(convex_crossingRectangle _ _).segment_subset hpB hqB hz⟩
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨u,hu,rfl⟩ := hz
  by_cases hu0 : u=0
  · simpa [hu0] using (Or.inl hp : p ∈ P ∪ outerQuadrant w m t sx sy)
  right
  let v := AffineMap.lineMap p q u
  have hu' : 0 < u := hu.1.lt_of_ne' hu0
  have co (i : Fin 2) : v i = (1-u)*p i+u*q i := by simp [v,AffineMap.lineMap_apply_module]
  have vx : sx*v 0 = (1-u)*(sx*p 0)+u*(sx*q 0) := by rw [co]; ring
  have vy : sy*v 1 = (1-u)*(sy*p 1)+u*(sy*q 1) := by rw [co]; ring
  have vyp : sy*(v 1+m) = (1-u)*(sy*(p 1+m))+u*(sy*(q 1+m)) := by rw [co]; ring
  refine ⟨?_,vx ▸ mix_above hu' hu.2 hx (by linarith),vyp ▸ mix_above hu' hu.2 hy hqyp⟩
  intro hsmall
  have hbounds := mem_box_bounds.mp hsmall
  change (-w ≤ v 0 ∧ v 0 ≤ w) ∧ (-m ≤ v 1 ∧ v 1 ≤ m) at hbounds
  rcases hedge with he|he
  · have hh : w < sx*v 0 := vx ▸ mix_above hu' hu.2 he.ge (by linarith)
    rcases hsx with rfl|rfl <;> linarith [hbounds.1.1,hbounds.1.2]
  · have hh : m < sy*v 1 := vy ▸ mix_above hu' hu.2 he.ge (by linarith)
    rcases hsy with rfl|rfl <;> linarith [hbounds.2.1,hbounds.2.2]

/-- Two reflected one-ended bridges together give an occupied bottom arch. -/
theorem bridgeEnd_pair_gives_arch {β m : ℝ} (hβ : 0 ≤ β) (hm : 0 < m) {O : Set Plane}
    (hA : bridgeEnd β m O)
    (hB : joins O (box ((1+β)*m) m) (rightArc β m) (bottomGate true β m)) : bottomArch β m O := by
  obtain ⟨a,ha,b,hb,γ,hγ⟩ := hA
  obtain ⟨c,hc,d,hd,δ,hδ⟩ := hB
  let w := (1+β)*m
  let t := β*m
  let K := box w m
  let D := box (w+1) (m+1)
  let lo := axisCorner 0 (-(w+1)) (-(m+1))
  let hi := axisCorner 0 (w+1) (m+1)
  have ht : 0 ≤ t := mul_nonneg hβ hm.le
  have htw : t ≤ w := by dsimp [w,t]; linarith
  have hw := ht.trans htw
  have hKD : K ⊆ D := box_mono (by linarith) (by linarith)
  have hwD (i : Fin 2) : lo i < hi i := by fin_cases i <;> simp [lo,hi] <;> linarith
  by_cases hba : a ∈ bottomGate true β m
  · exact ⟨a,hba,b,hb,γ,hγ⟩
  by_cases hbc : c ∈ bottomGate false β m
  · exact ⟨d,hd,c,hbc,(show JoinedIn (O ∩ K) c d from ⟨δ,hδ⟩).symm⟩
  have aUpper : a 0 = -w ∨ (a 1=m ∧ a 0 ≤ -t) := by
    rcases ha with h | ⟨hy,hx⟩
    · exact Or.inl h
    · rcases (abs_eq hm.le).mp hy with h|h
      · exact Or.inr ⟨h,hx⟩
      · exact (hba ⟨h,hx⟩).elim
  have cUpper : c 0 = w ∨ (c 1=m ∧ t ≤ c 0) := by
    rcases hc with h | ⟨hy,hx⟩
    · exact Or.inl h
    · rcases (abs_eq hm.le).mp hy with h|h
      · exact Or.inr ⟨h,hx⟩
      · exact (hbc ⟨h,hx⟩).elim
  have hγK : range γ ⊆ O ∩ K := fun _ ⟨u,he⟩ => he ▸ hγ u
  have hδK : range δ ⊆ O ∩ K := fun _ ⟨u,he⟩ => he ▸ hδ u
  have aK := (hγK γ.source_mem_range).2
  have cK := (hδK δ.source_mem_range).2
  have ax : t ≤ -1*a 0 := aUpper.elim (fun h => by linarith) (fun h => by linarith [h.2])
  have cx : t ≤ 1*c 0 := cUpper.elim (fun h => by linarith) (fun h => by linarith [h.2])
  have ay : 0 ≤ 1*(a 1+m) := by linarith [(mem_box_bounds.mp aK).2.1]
  have cy : 0 ≤ 1*(c 1+m) := by linarith [(mem_box_bounds.mp cK).2.1]
  have af : (-1)*a 0=w ∨ 1*a 1=m := aUpper.imp (fun h => by linarith) (fun h => by linarith [h.1])
  have cf : 1*c 0=w ∨ 1*c 1=m := cUpper.imp (fun h => by linarith) (fun h => by linarith [h.1])
  have b0 : t ≤ b 0 := hb.2
  have d0 : d 0 ≤ -t := hd.2
  have b1 : b 1 = -m := hb.1
  have d1 : d 1 = -m := hd.1
  let H := range γ ∪ (outerQuadrant w m t (-1) 1 ∪ outerQuadrant w m t 1 (-1))
  let V := range δ ∪ (outerQuadrant w m t (-1) (-1) ∪ outerQuadrant w m t 1 1)
  have nwn := extend_to_corner hm.le htw (Or.inl rfl) (Or.inr rfl) γ.source_mem_range aK ax ay af
  have sen := extend_to_corner hm.le htw (Or.inr rfl) (Or.inl rfl) γ.target_mem_range
    (hγK γ.target_mem_range).2 (by simpa using b0) (by linarith) (Or.inr (by linarith))
  have nen := extend_to_corner hm.le htw (Or.inr rfl) (Or.inr rfl) δ.source_mem_range cK cx cy cf
  have swn := extend_to_corner hm.le htw (Or.inl rfl) (Or.inl rfl) δ.target_mem_range
    (hδK δ.target_mem_range).2 (by linarith : t ≤ (-1)*d 0) (by linarith) (Or.inr (by linarith))
  let nw := axisCorner 0 ((-1)*(w+1)) (1*(m+1))
  let se := axisCorner 0 (1*(w+1)) ((-1)*(m+1))
  let ne := axisCorner 0 (1*(w+1)) (1*(m+1))
  let sw := axisCorner 0 ((-1)*(w+1)) ((-1)*(m+1))
  have hNW : JoinedIn (H ∩ D) a nw := nwn.mono (inter_subset_inter_left _
    (union_subset_union_right _ subset_union_left))
  have hSE : JoinedIn (H ∩ D) b se := sen.mono (inter_subset_inter_left _
    (union_subset_union_right _ subset_union_right))
  have hNE : JoinedIn (V ∩ D) c ne := nen.mono (inter_subset_inter_left _
    (union_subset_union_right _ subset_union_right))
  have hSW : JoinedIn (V ∩ D) d sw := swn.mono (inter_subset_inter_left _
    (union_subset_union_right _ subset_union_left))
  have hX : rectCross H lo hi 0 := by
    have j : JoinedIn (H ∩ D) a b := ⟨γ,fun u => ⟨Or.inl (mem_range_self u),hKD (hγ u).2⟩⟩
    obtain ⟨p,hp⟩ := hNW.symm.trans (j.trans hSE)
    exact ⟨nw,se,by simp [nw,lo],by simp [se,hi],p,fun _ ⟨u,he⟩ => he ▸ hp u⟩
  have hY : rectCross V lo hi 1 := by
    have j : JoinedIn (V ∩ D) c d := ⟨δ,fun u => ⟨Or.inl (mem_range_self u),hKD (hδ u).2⟩⟩
    obtain ⟨p,hp⟩ := hSW.symm.trans (j.symm.trans hNE)
    exact ⟨sw,ne,by simp [sw,lo],by simp [ne,hi],p,fun _ ⟨u,he⟩ => he ▸ hp u⟩
  obtain ⟨z,⟨hzH,hzV⟩,_⟩ := rectCross_intersect hwD hX hY
  have hit : z ∈ range γ ∩ range δ := by
    rcases hzH with h | h | h <;> rcases hzV with v | v | v
    · exact ⟨h,v⟩
    · exact (v.1 (hγK h).2).elim
    · exact (v.1 (hγK h).2).elim
    · exact (h.1 (hδK v).2).elim
    · linarith [h.2.2,v.2.2]
    · linarith [h.2.1,v.2.1]
    · exact (h.1 (hδK v).2).elim
    · linarith [h.2.1,v.2.1]
    · linarith [h.2.2,v.2.2]
  exact ⟨d,hd,b,hb,((path_trace_joined δ δ.target_mem_range hit.2).mono hδK).trans
    ((path_trace_joined γ hit.1 γ.target_mem_range).mono hγK)⟩


/-- Reflection in the vertical coordinate axis of the Euclidean plane. -/
noncomputable def reflectX : Plane ≃ᵢ Plane :=
  (LinearIsometryEquiv.piLpCongrRight 2 (fun i : Fin 2 =>
    if i=0 then LinearIsometryEquiv.neg ℝ (E:=ℝ) else LinearIsometryEquiv.refl ℝ ℝ)).toIsometryEquiv

@[simp] theorem reflectX_x (z : Plane) : reflectX z 0 = -(z 0) := rfl
@[simp] theorem reflectX_y (z : Plane) : reflectX z 1 = z 1 := rfl
@[simp] theorem reflectX_symm_x (z : Plane) : reflectX.symm z 0 = -(z 0) := rfl
@[simp] theorem reflectX_symm_y (z : Plane) : reflectX.symm z 1 = z 1 := rfl

theorem reflectX_box (w m : ℝ) : reflectX '' box w m = box w m := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    apply mem_box_bounds.mpr
    obtain ⟨h,h'⟩ := mem_box_bounds.mp hx
    exact ⟨by rw [reflectX_x]; constructor <;> linarith [h.1,h.2],by simpa using h'⟩
  · intro hz
    obtain ⟨h,h'⟩ := mem_box_bounds.mp hz
    exact ⟨reflectX.symm z,mem_box_bounds.mpr
      ⟨by rw [reflectX_symm_x]; constructor <;> linarith [h.1,h.2],by simpa using h'⟩,
      reflectX.apply_symm_apply z⟩

theorem reflected_bridgeEnd {β m : ℝ} {O : Set Plane} (h : placed reflectX (bridgeEnd β m) O) :
    joins O (box ((1+β)*m) m) (rightArc β m) (bottomGate true β m) := by
  obtain ⟨a,ha,c,hc,γ,hγ⟩ := placed_joins (e:=reflectX) (D:=box ((1+β)*m) m) (L:=leftArc β m) (R:=bottomGate false β m) h
  rw [reflectX_box] at hγ
  refine ⟨reflectX a,?_,reflectX c,?_,γ,fun t => hγ (mem_range_self t)⟩
  · rcases ha with h | ⟨hy,hx⟩
    · exact Or.inl (by rw [reflectX_x,h,neg_neg])
    · exact Or.inr ⟨by simpa using hy,by rw [reflectX_x]; linarith⟩
  · exact ⟨by simpa using hc.1,by
      change -(c 0) ≤ -(β*m)
      exact neg_le_neg (show β*m ≤ c 0 from hc.2)⟩

theorem local_bridgeEnd (β m : ℝ) : Local (bridgeEnd β m) :=
  ⟨_,box_bounded _ _,witnessed_joins _ _ _⟩

theorem local_bottomArch (β m : ℝ) : Local (bottomArch β m) :=
  ⟨_,box_bounded _ _,witnessed_joins _ _ _⟩

/-- KST's lower bound for the bottom arch in each Boolean phase. -/
theorem bottomArch_probability (lam : NNReal) (b : Bool) {β m : ℝ} (hβ : 0 ≤ β) (hm : 0 < m) :
    prob lam b (bridgeEnd β m)^2 ≤ prob lam b (bottomArch β m) := by
  have hp := (local_bridgeEnd β m).fkg ((local_bridgeEnd β m).place reflectX) lam b
  rw [(local_bridgeEnd β m).prob_placed,←pow_two] at hp
  exact hp.trans (prob_mono lam b (fun _ h => bridgeEnd_pair_gives_arch hβ hm h.1 (reflected_bridgeEnd h.2)))

end OMA.S_mo_128912.Sprinkling.KST
end

/- Module AspectRatio -/
section
/-! A fixed hard-way crossing estimate in either Boolean phase propagates
to longer aspect ratios by overlap in a square and positive association. -/
namespace OMA.S_mo_128912.Sprinkling
open MeasureTheory ProbabilityTheory Set Metric OMA.S_mo_128912.Geometry
open scoped ENNReal NNReal

noncomputable def phaseAxisProb (l : ℝ≥0) (b : Bool) (i : Fin 2) (x y s t : ℝ) : ℝ≥0∞ :=
  processLaw l {ω | axisCross (phase b (sites ω)) i x (x+s) y (y+t)}

def aspectAt (l : ℝ≥0) (b : Bool) (r a : ℝ) (c : ℝ≥0∞) : Prop :=
  ∀ i x y, c ≤ phaseAxisProb l b i x y (a*r) r

theorem aspectAt_of_origin (l : ℝ≥0) (b : Bool) (r a : ℝ) (c : ℝ≥0∞)
    (h : c ≤ phaseAxisProb l b 0 0 0 (a*r) r) : aspectAt l b r a c := by
  intro i x y
  unfold phaseAxisProb at *
  rw [measure_axisCross_shift l (phase b) (measurableSet_phase_rect b) (phase_rigid b) i x y (a*r) r]
  simpa only [zero_add] using h

theorem aspectAt_extend (l : ℝ≥0) (b : Bool) (r d : ℝ) (hr : 0<r) (hd : 0≤d) (c : ℝ≥0∞)
    (h : aspectAt l b r (1+d) c) : aspectAt l b r (1+2*d) (c^3) := by
  intro i x y
  let j := i.rev
  have hij : i≠j := by fin_cases i <;> decide
  let a := x+d*r
  let w := (1+d)*r
  let z := a+w
  let f : Fin 3 → Fin 2 := ![i,i,j]
  let lo : Fin 3 → Plane := ![axisCorner i x y,axisCorner i a y,axisCorner j y a]
  let hi : Fin 3 → Plane := ![axisCorner i (x+w) (y+r),axisCorner i z (y+r),axisCorner j (y+w) (a+r)]
  let E (k : Fin 3) (s : Set Plane) := rectCross (phase b s) (lo k) (hi k) (f k)
  have hE (k : Fin 3) : c ≤ processLaw l {ω | E k (sites ω)} := by
    fin_cases k
    · exact h i x y
    · exact h i a y
    · exact h j y a
  have hz : z=x+(1+2*d)*r := by dsimp [z,a,w]; ring
  have hw : a+r=x+w := by dsimp [a,w]; ring
  have hpos : 0≤d*r := mul_nonneg hd hr.le
  have hconnect (s : Set Plane) (he : ∀ k, E k s) :
      axisCross (phase b s) i x (x+(1+2*d)*r) y (y+r) := by
    have h0 : axisCross (phase b s) i x (x+w) y (y+r) := he 0
    have h1 : axisCross (phase b s) i a z y (y+r) := he 1
    have h2 : axisCross (phase b s) j y (y+w) a (a+r) := he 2
    rw [hw] at h2
    have h3 := axisCross_shorten h2 (l':=y) (r':=y+r) le_rfl (by linarith)
      (by dsimp [w]; nlinarith)
    rw [←hz]
    apply axisCross_glue hij _ _ _ (by linarith) h0 h1 h3
    · dsimp [a]; linarith
    · linarith
    · dsimp [z,a,w]; nlinarith
  calc
    c^3 = ∏ _k : Fin 3, c := by simp
    _ ≤ ∏ k : Fin 3, processLaw l {ω | E k (sites ω)} := Finset.prod_le_prod' (fun k _ => hE k)
    _ ≤ processLaw l {ω | ∀ k, E k (sites ω)} := phase_rectangles_product l b lo hi f
    _ ≤ _ := measure_mono (fun ω h => hconnect _ h)
end OMA.S_mo_128912.Sprinkling
end

/- Module PlanarBrouwer -/
section
/-! Brouwer fixed points from harfe/fixed-point-theorems-lean4, revision 0684d5803ab318f7c02b0878928bc0cd0d655d9d. The five theorem files are combined under the pinned Lean 4.33.1 toolchain.

Copyright (c) 2026 harfe

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and associated documentation files (the "Software"), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.

-/
section


open Classical


/-
The Cubical Sperner's Lemma.
We mostly follow Kuhn 1960 "Some Combinatorial Lemmas in Topology"
-/

structure SpernerCube where
  n : ℕ
  p : ℕ
  RL : (Fin n → Fin (p+1)) → ℕ
  rl_proper : ∀ (I: Fin n → Fin (p+1) ), RL I ≤ n ∧
      ∀ (k : Fin n), (I k = 0 → RL I ≠ k.1) ∧ (I k = p → RL I ≤ k.1)

namespace SpernerCube

def G (SC : SpernerCube) := Fin SC.n → Fin (SC.p+1)

instance Gfin (SC : SpernerCube): Fintype SC.G := by {
  exact Pi.instFintype
}

end SpernerCube

variable (SC : SpernerCube)
variable {n1 : ℕ}
variable {hn1 : n1 + 1 = SC.n}


def simplex (m:ℕ ) (I : Fin (m+1)→ SC.G) := Function.Injective I
    ∧ ∀ i < m, ∀ j : Fin SC.n, (I (Fin.ofNat _ i) j).1 ≤ (I (Fin.ofNat _ (i+1)) j).1
    ∧ (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1

def complete_simplex (m:ℕ ) (I : Fin (m+1) → SC.G ) := simplex SC m I
    ∧ Set.range (fun (i:Fin (m+1))↦ SC.RL (I i)) = {j : ℕ | j ≤ m}

def is_face I J :=
    simplex SC n1 I ∧ simplex SC SC.n J ∧ Set.range I ⊆ Set.range J

def is_boundary_face I := ∃! J, @is_face SC n1 I J

def complete_boundary_face I := is_boundary_face SC I ∧ complete_simplex SC n1 I

def case_A (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = 0

def case_B (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = Fin.last SC.p

def case_C (I : Fin (n1 +1) → SC.G) :=
    ∃ j, ∃ (q : Fin (SC.p + 1)), (q ≠ 0 ∧ q ≠ Fin.last SC.p ) ∧ ∀ k, I k j = q

def case_D (I : Fin (n1 +1) → SC.G) := ∀ j, ∀ q, ∃ k,I k j ≠ q


lemma one_of_ABCD (I : Fin (n1 +1) → SC.G) :
    case_A SC I ∨ case_B SC I ∨ case_C SC I ∨ case_D SC I := by {
  by_cases h1 : case_D SC I
  exact Or.inr (Or.inr (Or.inr h1))
  unfold case_D at h1
  push Not at h1
  obtain ⟨j , ⟨ q, h2 ⟩⟩ := h1
  by_cases q0 : q = 0
  {
    apply Or.inl
    use j
    rwa [← q0]
  }
  by_cases qp : q = Fin.last SC.p
  {
    apply Or.inr (Or.inl _)
    use j
    intro k
    rwa [h2 k]
  }
  suffices h3 : case_C SC I by {
    simp only [h3, true_or, or_true]
  }
  use j, q
}


section simplex_properties


lemma monotone_1_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1))
    (h1 : i1 ≤ i2) : ∀ j, I i1 j ≤ I i2 j := by {
  intro j
  let f := fun i ↦ I i j
  have h2 := @Fin.monotone_iff_le_succ m _ _ f
  suffices h3 : Monotone f by exact (h3 h1)
  rw [h2]
  clear i1 i2 h1
  intro i1
  have h3 := (hs.2 i1.1 i1.2 j).1
  simp only [Fin.val_fin_le] at h3
  convert h3 <;> ext <;> simp [Fin.ofNat_eq_cast, Nat.mod_eq_of_lt]
}

lemma monotone_2_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1)) :
    i1 ≤ i2 ↔ ∀ j, I i1 j ≤ I i2 j := by {
  apply Iff.intro
  {
    intro h1 j
    apply monotone_1_of_simplex _ I hs i1 i2 h1
  }
  {
    intro h1
    by_contra h2
    have h3 : i1 ≠ i2 := ne_of_not_le h2
    apply h3
    apply hs.1
    apply funext
    intro j
    apply le_antisymm (h1 j)
    apply monotone_1_of_simplex _ _ hs i2 i1 (le_of_not_ge h2)
  }
}

lemma last_of_simplex {m: ℕ} I (hs : simplex SC m I) j :
    (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1 := by {
  cases m
  simp only [Fin.last_zero, Fin.isValue, le_add_iff_nonneg_right, zero_le]
  rename_i m
  have h3 : 0 < m + 1 := by omega
  exact (hs.2 0 h3 j).2
}

lemma le_add_one_of_simplex {m: ℕ} I (hs : simplex SC m I) (i1 i2 : Fin (m+1)) j :
    (I i1 j).1 ≤ (I i2 j).1 + 1 := by {
  have h1 := last_of_simplex SC I hs j
  apply le_trans _ (le_trans h1 _)
  apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  apply Nat.add_le_add_right
  apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2)
}

end simplex_properties


lemma p_ne_zero_of_cube {hn1 : n1 + 1 = SC.n}: Fin.last SC.p ≠ 0 := by {
  simp only [ne_eq, Fin.last_eq_zero_iff]
  intro h1
  let v : Fin SC.n → Fin (SC.p + 1) := fun _ ↦ 0
  have h3 : NeZero SC.n := by {
    rw [←hn1]
    exact instNeZeroNatHAdd_1
  }
  have h4 : v 0 = 0 := by {rfl}
  have h2 := (SC.rl_proper v).2 0
  simp only [Fin.val_zero, ne_eq, h1, Fin.val_eq_zero_iff, nonpos_iff_eq_zero] at h2
  exact h2.1 h4 (h2.2 h4)
}


section simplex_child


def insert_index (j : Fin (SC.n+1)) (a: Fin (n1 +1 )) : Fin (SC.n+1) :=
{ val := if a.val < j.val then a.val else a.val+1,
  isLt := by {
    by_cases hlt : a.val < j.val
    {
      simp only [hlt, ↓reduceIte]
      exact Nat.lt_trans hlt j.2
    }
    {
      simp only [hlt, ↓reduceIte, add_lt_add_iff_right]
      rw [← hn1]
      exact a.2
    }
} }

def delete_vertex (j: Fin (SC.n+1)) (I : Fin (SC.n+1)→ SC.G) : Fin (n1 + 1) → SC.G :=
  fun a ↦ I (@insert_index SC n1 hn1 j a)

lemma insert_index_ne j a : @insert_index SC n1 hn1 j a ≠ j := by {
  apply Fin.ne_of_val_ne
  unfold insert_index
  by_cases hlt : a.val < j.val
  {
    simp only [hlt, ↓reduceIte]
    omega
  }
  {
    simp only [hlt, ↓reduceIte, ne_eq]
    omega
  }
}

lemma almost_surjective_of_insert_index (j : Fin (SC.n+1)) (a : Fin (SC.n+1)) (h : a ≠ j)
    : ∃ k : Fin (n1 + 1) , a = @insert_index SC n1 hn1 j k := by {
  unfold insert_index
  by_cases hlt : a.1 < j.1
  {
    use (Fin.ofNat _ a.1)
    have h2 : a.1 = (Fin.ofNat (n1 + 1) a.1) := by {
      rw [Fin.ofNat_eq_cast, Fin.val_cast_of_lt]
      rw [hn1]
      apply lt_of_lt_of_le hlt
      exact Fin.is_le j
    }
    simp only [← h2, hlt]
    rfl
  }
  {
    have h2 : j.1 < a.1 := by {
      have := Fin.val_ne_of_ne (id (Ne.symm h))
      omega
    }
    let a1 := a.1 - 1
    have h3 : a1 + 1 = a.1 := by {
      show a.1 - 1 + 1 = a.1
      omega
    }
    let a1f := Fin.ofNat (n1 + 1) a1
    use a1f
    ext
    have h4 : a1 < n1 +1 := by {
      have h5 := a.2
      show a.1 - 1 < n1 + 1
      omega
    }
    have h6 : a1f.1 = a1 := by {
      unfold a1f
      simp only [Fin.ofNat_eq_cast, Fin.val_natCast, Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one]
      exact h4
    }
    have h5 : ¬ (a1f < j.1) := by {
      simp only [not_lt, h6]
      show j.1 ≤ a.1 - 1
      omega
    }
    simp only [h5, ↓reduceIte]
    rw [← h3, h6]
  }
}

lemma insert_index_strict_mono j : StrictMono (@insert_index SC n1 hn1 j) := by {
  intro a b h1
  have h2 : a.1 < b.1 := by {exact h1}
  have h21 : a.1 < b.1 + 1 := by omega
  unfold insert_index
  by_cases h3 : a.1 < j.1
  {
    by_cases h4 : b.1 < j.1
    repeat {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, Fin.val_fin_lt, gt_iff_lt]
      assumption
    }
  }
  {
    by_cases h4 : b.1 < j.1
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
  }
}

lemma insert_index_inj j : Function.Injective (@insert_index SC n1 hn1 j) := by {
  apply StrictMono.injective
  apply insert_index_strict_mono
}


lemma delete_vertex_inj J {hs : simplex SC SC.n J} i1 i2
    (h1 : @delete_vertex SC n1 hn1 i1 J = @delete_vertex SC n1 hn1 i2 J ) : i1 = i2 := by {
  by_contra h2
  obtain ⟨k, h3 ⟩ := @almost_surjective_of_insert_index SC n1 hn1 i2 i1 h2
  apply @insert_index_ne SC n1 hn1 i1 k
  apply hs.1
  nth_rewrite 2 [h3]
  exact (congrFun h1) k
}

lemma delete_vertex_simplex J {hs : simplex SC SC.n J} i :
    simplex SC n1 (@delete_vertex SC n1 hn1 i J) := by {
  apply And.intro
  {
    intro k1 k2 h2
    apply insert_index_inj SC i
    apply hs.1 h2
  }
  {
    intro i2 hi2 j
    unfold delete_vertex
    apply And.intro
    {
      apply monotone_1_of_simplex SC J hs
      rw [StrictMono.le_iff_le]
      {
        simp only [Fin.ofNat_eq_cast]
        apply Fin.natCast_mono hi2
        exact Nat.le_add_right i2 1
      }
      apply insert_index_strict_mono
    }
    apply le_add_one_of_simplex SC J hs
  }
}

lemma delete_vertex_is_face J {hs : simplex SC SC.n J} i :
    is_face SC (@delete_vertex SC n1 hn1 i J) J := by {
  apply And.intro
  {
    apply delete_vertex_simplex
    exact hs
  }
  {
    apply And.intro hs
    intro c hc
    obtain ⟨ i2, hi2 ⟩ := hc
    use @insert_index SC n1 hn1 i i2
    exact hi2
  }
}

lemma is_id_of_strict_mono (m: ℕ ) (f : Fin m → Fin m) (hsm : StrictMono f)
    : ∀ k, f k = k := by {
  suffices h1 : ∀ (a : ℕ), ∀ k, k.1 < a → f k = k by {
    intro k
    exact h1 m k k.2
  }
  intro a
  induction' a with a ha
  {
    intro k h1
    omega
  }
  {
    have h1 : Function.Injective f := by {exact StrictMono.injective hsm}
    have h2 : Function.Surjective f := Finite.surjective_of_injective h1
    intro k hk
    have h3 j : j < k → f j = j := by {
      intro hj
      apply ha
      omega
    }
    by_cases h4 : f k < k
    apply h1 (h3 (f k) h4)
    simp only [not_lt] at h4
    apply le_antisymm _ h4
    obtain ⟨l, h9⟩ := h2 k
    suffices h8 : k ≤ l by {rwa [← hsm.le_iff_le, h9] at h8}
    by_contra! h6
    have h7 := h3 l h6
    rw [h9] at h7
    rw [h7] at h6
    exact (lt_self_iff_false l).mp h6
  }
}

lemma is_insert_index_of_strict_mono f (hsm : StrictMono f)
    : ∃ j, f = @insert_index SC n1 hn1 j := by {
  have h31 : Function.Injective f := by {exact hsm.injective}
  have hns : ∃ j, ∀ i, f i ≠ j := by {
    by_contra! h1
    have h2 : Function.Surjective f := by {exact h1 }
    have h5 : Function.Bijective f :=  And.intro h31 h2
    have h4 := Nat.card_eq_of_bijective f h5
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.add_right_cancel_iff] at h4
    rw [h4] at hn1
    simp only [Nat.add_eq_left, one_ne_zero] at hn1
  }
  obtain ⟨ j, hj⟩ := hns
  use j
  have h1 : ∀ k1, ∃ k2, f k1 = @insert_index SC n1 hn1 j k2 := by {
    intro k1
    apply almost_surjective_of_insert_index
    exact hj k1
  }
  obtain ⟨g, hg⟩ := axiomOfChoice h1
  have h2 : StrictMono g := by {
    intro k1 k2
    contrapose!
    intro h4
    rw [←hsm.le_iff_le, hg k1, hg k2]
    have h5 := @insert_index_strict_mono SC n1 hn1 j
    rw [h5.le_iff_le]
    exact h4
  }
  have h3 := is_id_of_strict_mono _ g h2
  ext1 k
  rw [hg k, h3 k]
}

lemma child_simplex_char (I : Fin (n1 +1) → SC.G) J {hs : simplex SC SC.n J}
    : is_face SC I J ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J := by {
  apply Iff.intro
  {
    intro h1
    have h2 : ∃ (f : Fin (n1+1) → Fin (SC.n+1)), ∀ k, I k = J (f k) := by {
      have h2 := h1.2.2
      have h3 : ∀ k, ∃ j, I k = J j := by {
        intro k
        have h4 : I k ∈ Set.range I := by {
          exact Set.mem_range_self k
        }
        have h3 := h2 h4
        obtain ⟨j, hj⟩ := h2 h4
        use j
        exact hj.symm
      }
      apply axiom_of_choice h3
    }
    obtain ⟨f, hf ⟩ := h2
    have h31 : Function.Injective f := by {
      intro k1 k2 h2
      apply h1.1.1
      rw [hf k1, hf k2, h2]
    }
    have h3 : StrictMono f := by {
      apply Monotone.strictMono_of_injective _ h31
      intro k1 k2 h2
      rw [monotone_2_of_simplex SC J hs]
      rw [← hf k1, ← hf k2]
      rwa [←monotone_2_of_simplex SC I h1.1]
    }
    obtain ⟨j, hj⟩ := is_insert_index_of_strict_mono SC f h3
    use j
    ext k
    unfold delete_vertex
    rw [hf k, hj]
  }
  {
    intro h1
    obtain ⟨ i, hi⟩ := h1
    rw [hi]
    apply @delete_vertex_is_face SC _ _ J hs
  }
}

end simplex_child


section cases_ABCD

lemma insert_vertex I (v : SC.G) j :
    ∃ J, I = @delete_vertex SC n1 hn1 j J ∧ J j = v := by {
  have h1 : ∀ j2, ∃ w, (j2 = j → w = v)
      ∧ ∀ i, @insert_index SC n1 hn1 j i = j2 → I i = w := by {
    intro j2
    by_cases h1 : j2 = j
    {
      use v
      simp only [implies_true, true_and]
      intro i
      have h3 : @insert_index SC n1 hn1 j i ≠ j := by {apply insert_index_ne}
      simp only [h1, h3, IsEmpty.forall_iff]
    }
    {
      have h3 : ∃ i, j2 = @insert_index SC n1 hn1 j i := by {
        apply almost_surjective_of_insert_index
        exact h1
      }
      obtain ⟨ i, hi⟩ := h3
      use (I i)
      simp only [h1, IsEmpty.forall_iff, true_and]
      intro i2 h2
      congr!
      apply insert_index_inj SC j
      rw [h2, hi]
    }
  }
  obtain ⟨J, h2⟩ := axiomOfChoice h1
  use J
  apply And.intro
  {
    ext i
    exact (h2 (@insert_index SC n1 hn1 j i)).2 i rfl
  }
  exact (h2 j).1 rfl
}

lemma surround_index (j : Fin (SC.n + 1)) (i : Fin (n1 + 1)) (hij : i.1 + 1 = j.1 )
    (hj1 : j ≠ Fin.last SC.n): ((@insert_index SC n1 hn1 j i).1 + 1 = j.1
    ∧ j.1 + 1 = @insert_index SC n1 hn1 j (i+1)) := by {
  unfold insert_index
  have h2 : i.1 < j.1 := by omega
  have h3 : (i+1).1 = i.1 + 1 := by {
    refine Fin.val_add_one_of_lt ?_
    simp only [Nat.succ_eq_add_one]
    show i.1 < n1
    have h6 := Fin.val_lt_last hj1
    omega
  }
  apply And.intro
  {
    simp only [h2, ↓reduceIte]
    exact hij
  }
  simp only [h3, hij, lt_self_iff_false, ↓reduceIte]
}

lemma parent_injective I (hs : simplex SC n1 I) J j
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    : Function.Injective J := by {
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3
    := by {apply almost_surjective_of_insert_index}
  intro j1 j2 h4
  have h7 j3 : J j3 = J j → j3 = j := by {
      intro h7
      by_contra h51
      apply h2
      obtain ⟨i3, hi3⟩ := h5 j3 h51
      use i3
      rw [←h7,h1,hi3]
      rfl
  }
  by_cases h8 : j1 = j
  {
    rw [h8, h7 j2]
    rw [←h8,h4]
  }
  by_cases h9 : j2 = j
  {
    rw [h9, h7 j1]
    rw [←h9,h4]
  }
  obtain ⟨i1, hi1⟩ := h5 j1 h8
  obtain ⟨i2, hi2⟩ := h5 j2 h9
  suffices h11 : i1 = i2 by {rw [hi1,hi2,h11] }
  apply hs.1
  rw [h1]
  unfold delete_vertex
  rw [← hi1,← hi2, h4]
}

lemma parent_simplex_case_BC I (hs : simplex SC n1 I) J
    (h1 : I = @delete_vertex SC n1 hn1 0 J) (h2 : J 0 ≠ I 0)
    (h3 : ∀ k, J 0 k ≤ I 0 k ∧ (I (Fin.last n1) k).1 ≤ (J 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use 0
    exact h4
  }
  have h4 : J 0 ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i1)
  }
  apply And.intro ( parent_injective SC I hs J 0 h1 h4)
  have h5 j2 : j2 < n1 + 1 →  J (Fin.ofNat _ (j2+1)) = I (Fin.ofNat _ j2) := by {
    rw [h1]
    unfold delete_vertex insert_index
    congr! with h7
    simp only [Fin.ofNat_eq_cast, Fin.val_zero, not_lt_zero, ↓reduceIte]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt h7]
    omega
  }
  intro j1 hj1 k1
  apply And.intro
  {
    rw [←hn1] at hj1
    rw [h5 j1 hj1]
    cases j1
    {
      simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
      exact (h3 k1).1
    }
    rename_i j2
    rw [h5 j2]
    apply monotone_1_of_simplex SC I hs
    simp only [Fin.ofNat_eq_cast]
    apply Fin.natCast_mono
    exact Nat.le_of_lt_succ hj1
    exact Nat.le_add_right j2 1
    exact Nat.lt_of_succ_lt hj1
  }
  {
    have h6 := h5 n1 (lt_add_one n1)
    have e1 : (Fin.ofNat (SC.n + 1) (n1 + 1) : Fin (SC.n + 1)) = Fin.last SC.n := by
      rw [← hn1]; simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    have e2 : (Fin.ofNat (n1 + 1) n1 : Fin (n1 + 1)) = Fin.last n1 := by
      simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    rw [e1, e2] at h6
    rw [congrFun h6 k1]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_AC I (hs : simplex SC n1 I) J j (hj : j = Fin.last SC.n)
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ≠ I (Fin.last n1))
    (h3 : ∀ k, I (Fin.last n1) k ≤ J j k ∧ (J j k).1 ≤ (I 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h4 : J j ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm _ (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  }
  have h5 j2 : j2 < SC.n → J (Fin.ofNat _ j2) = I (Fin.ofNat _ j2) := by {
    intro h6
    rw [h1,hj]
    unfold delete_vertex insert_index
    congr!
    have h7 : (Fin.ofNat (n1+1) j2).1 < (Fin.last SC.n).1 := by {
      simp only [Fin.ofNat_eq_cast, Fin.val_last]
      rw [Fin.val_cast_of_lt]
      exact h6
      rwa [←hn1] at h6
    }
    simp only [h7,↓reduceIte]
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt]
    rwa [←hn1] at h6
    exact Nat.lt_add_right 1 h6
  }
  apply And.intro ( parent_injective SC I hs J j h1 h4)
  intro j1 hj1 k1
  apply And.intro
  {
    rw [h5 _ hj1]
    by_cases h12 : j1 + 1 < SC.n
    {
      rw [h5 _ h12]
      apply monotone_1_of_simplex SC I hs
      simp only [Fin.ofNat_eq_cast]
      apply Fin.natCast_mono
      apply Nat.le_of_lt_add_one
      rwa [hn1]
      exact Nat.le_add_right j1 1
    }
    have h16 : j1+1 = SC.n := by omega
    have h13 : Fin.ofNat _ j1 = Fin.last n1 := by {
      suffices h15 : j1 = n1 by {
        simp only [h15, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
      }
      omega
    }
    have h14 : Fin.ofNat _ (j1+1) = j := by {
      rw [hj]
      simp only [h16, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    }
    rw [h13,h14]
    exact (h3 k1).1
  }
  {
    have h7 : J 0 = I 0 := by {
      have h6 := h5 0 (Nat.zero_lt_of_lt hj1)
      simp only [Fin.ofNat_eq_cast] at h6
      exact h6
    }
    rw [h7,←hj]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_D I (hs : simplex SC n1 I) J j i
    (hij : i.1 + 1 = j.1 ) (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    (h3 : ∀ k, I i k ≤ J j k ∧ J j k ≤ I (i+1) k) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3 := by {
    apply almost_surjective_of_insert_index
  }
  have h6 j3 : j3 ≠ j → ∃ i3, I i3 = J j3 := by {
    intro h7
    obtain ⟨i3, hi3⟩ := h5 j3 h7
    use i3
    rw [h1, hi3]
    rfl
  }
  apply And.intro (parent_injective SC I hs J j h1 h2)
  intro i2 h4 k2
  have h5 := h3 k2
  apply And.intro
  {
    simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
    rw [h1] at h5
    unfold delete_vertex at h5
    have h6 : (@insert_index SC n1 hn1 j i).1 + 1 = j := by {
      unfold insert_index
      have h7 : i.1 < j.1 := by omega
      simp only [h7, ↓reduceIte]
      exact hij
    }
    by_cases h8 : i2 = j.1
    {
      convert h5.2
      simp only [h8, Fin.cast_val_eq_self]
      have h11 : j ≠ Fin.last SC.n := by {
        suffices h12 : j.1 ≠ SC.n by exact Ne.symm (Fin.ne_of_val_ne (Ne.symm h12))
        rw [←h8]
        exact Nat.ne_of_lt h4
      }
      have h9 := @surround_index SC n1 hn1 j i hij h11
      rw [h8, h9.2]
      exact Fin.cast_val_eq_self (insert_index SC j (i + 1))
    }
    by_cases h9 : i2 + 1 = j.1
    {
      rw [←h9] at h6
      simp only [Nat.add_right_cancel_iff] at h6
      convert h5.1
      rw [←h6]
      simp only [Fin.cast_val_eq_self]
      rw [h9]
      simp only [Fin.cast_val_eq_self]
    }
    have h11 : ∃ i3, (Fin.ofNat _ i2) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h8
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      apply lt_trans h4 (lt_add_one SC.n)
    }
    have h12 : ∃ i3, (Fin.ofNat _ (i2+1)) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h9
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      omega
    }
    simp only [Fin.ofNat_eq_cast] at h11 h12
    obtain ⟨i3, hi3⟩ := h11
    obtain ⟨i4, hi4⟩ := h12
    rw [hi3, hi4]
    suffices h21 : I i3 k2 ≤ I i4 k2 by {rwa [h1] at h21}
    apply monotone_1_of_simplex SC I hs
    have h21 : StrictMono (@insert_index SC n1 hn1 j) := by {
      apply insert_index_strict_mono
    }
    rw [←h21.le_iff_le]
    rw [←hi3, ← hi4]
    refine (Fin.natCast_le_natCast ?_ h4).mpr ?_
    exact Nat.le_of_succ_le h4
    exact Nat.le_succ i2
  }
  {
    have h11 : (J (Fin.last SC.n) k2).1 ≤ (I (Fin.last n1) k2).1 := by {
      simp only [Fin.val_fin_le]
      by_cases h12 : Fin.last SC.n = j
      {
        rw [h12]
        apply le_trans h5.2
        apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
      }
      obtain ⟨ i3, hi3⟩ := h6 _ h12
      rw [←hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
    }
    have h13 := last_of_simplex SC I hs k2
    apply le_trans h11 (le_trans h13 _)
    simp only [add_le_add_iff_right, Fin.val_fin_le]
    by_cases h14 : 0 = j
    {
      rw [h14]
      apply le_trans _ h5.1
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
    {
      obtain ⟨i3, hi3⟩ := h6 _ h14
      rw [← hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
  }
}


noncomputable def coord_change_count (v1 v2 : SC.G) := Finset.card {i | v1 i ≠ v2 i}

lemma ccc_add {m} I (hs : simplex SC m I) (i1 i2 i3) (h1 : i1 ≤ i2 ∧ i2 ≤ i3) :
    coord_change_count SC (I i1) (I i3) =
    coord_change_count SC (I i1) (I i2) + coord_change_count SC (I i2) (I i3) := by {
  unfold coord_change_count
  rw [←Finset.card_union_of_disjoint]
  congr
  apply Finset.ext_iff.mpr
  intro k2
  simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  rw [←Decidable.not_and_iff_not_or_not]
  apply Iff.intro
  {
    intro h3 h4
    apply h3
    rw [h4.1, h4.2]
  }
  {
    intro h2 h3
    apply h2
    have h4 := monotone_1_of_simplex SC I hs i1 i2 h1.1 k2
    have h5 := monotone_1_of_simplex SC I hs i2 i3 h1.2 k2
    rw [h3] at h4 ⊢
    suffices h1 : I i3 k2 = I i2 k2 by exact ⟨h1, Eq.symm h1⟩
    exact Fin.le_antisymm h4 h5
  }
  {
    apply Finset.disjoint_filter.mpr
    intro k1 hk1 h2 h3
    apply h3
    have h4 : ∀ k, I i1 k ≤ I i2 k :=  monotone_1_of_simplex SC I hs i1 i2 h1.1
    have h5 : I i1 k1 < I i2 k1 := lt_of_le_of_ne (h4 k1) h2
    have h6 : (I i3 k1).1 ≤ (I i1 k1).1 + 1 := by {
      apply le_add_one_of_simplex _ _ hs
    }
    apply le_antisymm ( monotone_1_of_simplex SC I hs i2 i3 h1.2 k1)
    apply le_trans h6 h5
  }
}

lemma ccc_pos {m} I (hs : simplex SC m I) i1 i2 (h1 : i1 ≠ i2)
    : 0 < coord_change_count SC (I i1) (I i2) := by {
  unfold coord_change_count
  by_contra! h2
  apply h1
  apply hs.1
  simp only [ne_eq, nonpos_iff_eq_zero, Finset.card_eq_zero] at h2
  apply funext
  intro k
  rw [Finset.filter_eq_empty_iff] at h2
  simp only [Finset.mem_univ, Decidable.not_not, forall_const] at h2
  apply h2
}

noncomputable def ccc_fun {m} (I : Fin (m+1)→ SC.G) (i : Fin (m+1)) : Fin (SC.n + 1 )
    := ⟨ coord_change_count SC (I 0) (I i), by {
      refine Nat.lt_succ_of_le ?_
      exact card_finset_fin_le {i_1 | I 0 i_1 ≠ I i i_1}
    } ⟩

lemma ccc_fun_strict_mono {m} I (hs : simplex SC m I) :
    StrictMono (ccc_fun SC I) := by {
  intro i1 i2 h1
  unfold ccc_fun
  simp only [Fin.mk_lt_mk]
  have h3 : 0 ≤ i1 ∧ i1 ≤ i2 := ⟨ (Fin.zero_le i1), (Fin.le_of_lt h1) ⟩
  rw [ccc_add SC I hs 0 i1 i2 h3]
  simp only [lt_add_iff_pos_right, gt_iff_lt]
  apply ccc_pos SC I hs _ _ $ Fin.ne_of_lt h1
}

lemma ccc_fun_is_insert_index I (hs : simplex SC n1 I) :
    ∃ j, ccc_fun SC I = @insert_index SC n1 hn1 j := by {
  apply is_insert_index_of_strict_mono
  apply ccc_fun_strict_mono SC I hs
}



lemma ccc_fun_case_D_iff {m} I (hs : simplex SC m I) :
    case_D SC I ↔ ccc_fun SC I (Fin.last m) = Fin.last SC.n := by {
  have h1 : (ccc_fun SC I (Fin.last m) = Fin.last SC.n) ↔ ∀ k, I 0 k ≠ I (Fin.last m) k  := by {
    unfold ccc_fun coord_change_count
    rw [Fin.ext_iff]
    have h3 : SC.n = Fintype.card (Fin SC.n) := by {exact Eq.symm (Fintype.card_fin SC.n)}
    simp only [ne_eq, Fin.val_last]
    nth_rewrite 7 [h3]
    rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  }
  apply Iff.trans _ h1.symm
  unfold case_D
  apply Iff.intro
  {
    intro h2 k1
    obtain ⟨i2, hi2⟩ := h2 k1 (I 0 k1)
    intro h3
    apply hi2
    apply le_antisymm
    {
      rw [h3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i2)
    }
    exact monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2) k1
  }
  {
    contrapose!
    intro h2
    obtain ⟨k2, ⟨q, hq⟩ ⟩ := h2
    use k2
    rw [hq, hq]
  }
}

lemma last_eq_first_add_one J (hs : simplex SC SC.n J)
    : ∀ k, (J (Fin.last SC.n) k).1 = (J 0 k).1 + 1 := by {
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  have h2 := (ccc_fun_case_D_iff SC J hs).mpr (h3 _)
  unfold case_D at h2
  intro k
  apply le_antisymm  (last_of_simplex SC J hs k)
  apply Nat.add_one_le_of_lt
  obtain ⟨j1, hj1⟩ := h2 k (J 0 k)
  have h4 := monotone_1_of_simplex SC J hs _ _ (Fin.le_last j1) k
  apply lt_of_lt_of_le _ h4
  apply lt_of_le_of_ne (monotone_1_of_simplex SC J hs _ _ (Fin.zero_le j1) k) hj1.symm
}

lemma delete_vertex_ccc_fun_match J (hs : simplex SC SC.n J) j1 j2
    ( h1 : ccc_fun SC (@delete_vertex SC n1 hn1 j1 J) = @insert_index SC n1 hn1 j2)
    : (j1 = 0 → j2 = Fin.last SC.n) ∧ (j1 ≠ 0 → j1 = j2) := by {
  let I := @delete_vertex SC n1 hn1 j1 J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by { exact h2.1}
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j1
  }
  have scnpos : 0 < SC.n := by omega
  by_cases h4 : j1 = 0
  {
    simp only [h4, forall_const, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
    have h5 : I 0 = J 1 := by {
      unfold I delete_vertex insert_index
      congr!
      rw [h4]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add]
      simp only [Fin.val_one']
      refine Eq.symm (Nat.mod_eq_of_lt ?_)
      exact Nat.lt_add_of_pos_left scnpos
    }
    symm
    by_contra h6
    obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h6
    have h8 : (ccc_fun SC I i1).1 = SC.n := by {
      unfold I
      rw [h1, ← hi1]
      simp only [Fin.val_last]
    }
    unfold ccc_fun at h8
    simp only [h5] at h8
    unfold I delete_vertex at h8
    let c2 := coord_change_count SC (J 0) (J 1)
    have c2pos : 0 < c2 := by {
      apply ccc_pos _ _ hs
      simp only [ne_eq, Fin.zero_eq_one_iff, Nat.add_eq_right]
      omega
    }
    let j3 := @insert_index SC n1 hn1 j1 i1
    have h9 : (ccc_fun SC J j3).1 = c2 + SC.n:= by {
      simp only [← h8]
      apply ccc_add SC J hs
      simp only [Fin.zero_le, true_and]
      suffices h9 : j3 ≠ j1 by {
        rw [h4] at h9
        exact Fin.one_le_of_ne_zero h9
      }
      apply insert_index_ne
    }
    have h10 : c2 + SC.n ≤ SC.n := by {
      rw [←h9]
      exact Fin.is_le (ccc_fun SC J j3)
    }
    simp only [add_le_iff_nonpos_left, nonpos_iff_eq_zero] at h10
    omega
  }
  simp only [h4, IsEmpty.forall_iff, ne_eq, not_false_eq_true, forall_const, true_and]
  have h2 : I 0 = J 0 := by {
    unfold I delete_vertex
    congr!
    unfold insert_index
    simpa only [Fin.val_zero, Fin.val_pos_iff, zero_add, Fin.mk_eq_zero,
        ite_eq_left_iff, not_lt,Fin.le_zero_iff, one_ne_zero, imp_false]
  }
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  symm
  by_contra h5
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h5
  have h6 : ccc_fun SC I i1 = ccc_fun SC J j2 := by {
    unfold ccc_fun
    simp [h2]
    congr
    rw [hi1]
    rfl
  }
  rw [h1, h3 j2] at h6
  contrapose h6
  apply insert_index_ne
}

lemma case_D_iff_not_end_1 I (hs : simplex SC n1 I) j
    (h1 : ccc_fun SC I = @insert_index SC n1 hn1 j) :
    case_D SC I ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  rw [ccc_fun_case_D_iff SC I hs, h1]
  have h2 : j ≠ 0 := by {
    intro h3
    apply @insert_index_ne SC n1 hn1 j 0
    rw [←h1, h3]
    unfold ccc_fun coord_change_count
    simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Fin.zero_eta]
  }
  simp only [ne_eq, h2, not_false_eq_true, true_and]
  apply Iff.intro
  {
    intro h3 h4
    apply @insert_index_ne SC n1 hn1 j (Fin.last n1)
    rw [h3,h4]
  }
  {
    intro h3
    have h32 : Fin.last SC.n ≠ j := fun a ↦ h3 (Eq.symm a)
    obtain ⟨i2, hi2⟩  := @almost_surjective_of_insert_index SC n1 hn1 j (Fin.last SC.n) h32
    apply le_antisymm
    exact Fin.le_last (insert_index SC j (Fin.last n1))
    rw [hi2]
    have h4 := @insert_index_strict_mono SC n1 hn1 j
    rw [h4.le_iff_le]
    exact Fin.le_last i2
  }
}

lemma case_D_iff_not_end_2 J (hs : simplex SC SC.n J) j :
    case_D SC (@delete_vertex SC n1 hn1 j J) ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  let I := @delete_vertex SC n1 hn1 j J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by exact h2.1
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j
  }
  obtain ⟨j2, hj2⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hsI
  have h1 := @delete_vertex_ccc_fun_match SC n1 hn1 J hs j j2 hj2
  by_cases h2 : j = 0
  {
    rw [ccc_fun_case_D_iff SC I hsI]
    simp only [h2, ne_eq, not_true_eq_false, Fin.zero_eq_last_iff, false_and, iff_false]
    rw [←h1.1 h2, hj2]
    apply insert_index_ne
  }
  rw [@case_D_iff_not_end_1 SC n1 hn1 I hsI]
  rw [hj2, ← h1.2 h2]
}

lemma same_delete_index_eq_iff J1 J2 j
    (h1 : @delete_vertex SC n1 hn1 j J1 = @delete_vertex SC n1 hn1 j J2)
    : J1 = J2 ↔ J1 j = J2 j := by {
  apply Iff.intro (fun a ↦ congrFun a j)
  intro h2
  ext j2
  by_cases h3 : j2 = j
  rw [h3,h2]
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 j j2 h3
  rw [hi1]
  exact congrFun h1 i1
}


lemma case_D_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_D SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨ j1, hj1 ⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
  have h2 : j1 ≠ 0 ∧ j1 ≠ Fin.last SC.n := by {
    rw [←case_D_iff_not_end_1 SC I hs j1 hj1]
    exact h1
  }
  have h3 : ∃ (i1: Fin (n1 + 1)), i1.1 + 1 = j1.1 := by {
    obtain ⟨a, ha⟩ := Fin.exists_succ_eq_of_ne_zero h2.1
    rw [← ha]
    simp only [Fin.val_succ, Nat.add_right_cancel_iff]
    use ⟨ a.1, by {rw [hn1]; exact a.2}⟩
  }
  obtain ⟨ i1, hi1⟩ := h3
  have h32 : i1 ≤ i1 + 1 := by {
    refine Fin.le_of_lt ?_
    refine Fin.lt_add_one_iff.mpr ?_
    show i1.1 < n1
    have h3 := Fin.val_lt_last h2.2
    omega
  }
  have h11 := @surround_index SC n1 hn1 j1 i1 hi1 h2.2
  have h12 : @insert_index SC n1 hn1 j1 i1 ≤ j1 ∧ j1 ≤ @insert_index SC n1 hn1 j1 (i1+1) := by {
    rw [Fin.le_def, Fin.le_def, ←h11.2]
    apply And.intro
    rw [←h11.1]
    apply Nat.le_add_right
    apply Nat.le_add_right
  }
  have h3 : coord_change_count SC (I i1) (I (i1+1)) = 2 := by {
    have h3 : (@insert_index SC n1 hn1 j1 i1).1 + 2
        = (@insert_index SC n1 hn1 j1 (i1 +1)).1 := by {
      rw [← h11.2, ←h11.1]
    }
    have h4 : (ccc_fun SC I (i1+1)).1 = (ccc_fun SC I i1).1
        + coord_change_count SC (I i1) (I (i1 + 1)) := by {
      apply ccc_add SC I hs
      simp only [Fin.zero_le, true_and, h32]
    }
    rw [← hj1, h4 ] at h3
    simp only [Nat.add_left_cancel_iff] at h3
    exact h3.symm
  }
  have h4 : ∃ k1, ∃ k2, k1 ≠ k2 ∧ {k | I i1 k ≠ I (i1 +1) k} = {k1, k2} := by {
    unfold coord_change_count at h3
    rw [Finset.card_eq_two] at h3
    convert h3
    simp only [ne_eq]
    rw [←Finset.coe_eq_pair]
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  }
  obtain ⟨k1, ⟨k2, h4⟩ ⟩ := h4
  have hk1 : I i1 k1 ≠ I (i1+1) k1 := by {
    have h5 := Set.mem_insert k1 {k2}
    rwa [←h4.2] at h5
  }
  have hk2 : I i1 k2 ≠ I (i1+1) k2 := by {
    have h5 : k2 ∈ ({k1, k2} : Set _) := Set.mem_insert_of_mem k1 rfl
    rwa [←h4.2] at h5
  }
  have h5 k3 : I i1 k3 ≠ I (i1+1) k3 → ∃ J3,
      I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3 := by {
    intro h21
    let ins : SC.G := fun k ↦ if k = k3 then I (i1 + 1) k else I i1 k
    obtain ⟨J3, hJ3⟩ := @insert_vertex SC n1 hn1 I ins j1
    have h6 : ∀ k, I i1 k ≤ ins k ∧ ins k ≤ I (i1+1) k := by {
      intro k
      unfold ins
      have h13 : I i1 k3 ≤ I (i1+1) k3 := monotone_1_of_simplex SC I hs _ _ h32 k3
      by_cases h12 : k = k3
      simp only [h12, ↓reduceIte, le_refl, and_true, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k3
      simp only [h12, ↓reduceIte, le_refl, true_and, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k
    }
    have h22 : J3 j1 k3 ≠ I i1 k3 := by {
      rw [hJ3.2]
      unfold ins
      simp only [↓reduceIte, ne_eq]
      exact h21.symm
    }
    have h23 : ∃ k4, k3 ≠ k4 ∧ I i1 k4 ≠ I (i1+1) k4 := by {
      by_cases h24 : k3 = k1
      use k2
      rw [h24]
      apply And.intro h4.1 hk2
      use k1
    }
    have h7 : ins ∉ Set.range I := by {
      intro h9
      obtain ⟨i2,hi2⟩ := h9
      rw [forall_and, ← hi2] at h6
      rw [← monotone_2_of_simplex _ _ hs,← monotone_2_of_simplex _ _ hs] at h6
      have h13 : i2 = i1 ∨ i2 = i1 + 1 := by {
        refine (WCovBy.le_and_le_iff ?_).mp h6
        apply And.intro h32
        intro i3 h33
        simp only [not_lt]
        exact Fin.add_one_le_of_lt h33
      }
      cases' h13 with h13 h13
      apply h22
      rw [hJ3.2, ←hi2, h13]
      obtain ⟨k4, hk4⟩ := h23
      apply hk4.2
      rw [←h13, hi2]
      unfold ins
      simp only [right_eq_ite_iff]
      intro h33
      exact False.elim $ hk4.1 h33.symm
    }
    use J3
    apply And.intro hJ3.1 (And.intro _ h22)
    apply @parent_simplex_case_D SC n1 hn1 I hs J3 _ _ hi1 hJ3.1
    rwa [hJ3.2]
    rwa [hJ3.2]
  }
  obtain ⟨J1, hJ1⟩ := h5 k1 hk1
  obtain ⟨J2, hJ2⟩ := h5 k2 hk2
  have h6 J3 : I = @delete_vertex SC n1 hn1 j1 J3 → is_face SC I J3
    → ∀ k, I i1 k ≤ J3 j1 k ∧ J3 j1 k ≤ I (i1+1) k := by {
    intro h14 h13 k3
    rw [h14]
    apply And.intro
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.1
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.2
  }
  have h7 J3 k3 : I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3
      → J3 j1 k3 = I (i1+1) k3 ∧ ∀ k4, k3 ≠ k4 → J3 j1 k4 = I i1 k4 := by {
    intro h9
    have h6 := h6 J3 h9.1 h9.2.1
    have h31 := h3
    rw [h9.1] at h31
    have h21 := ccc_add SC J3 h9.2.1.2.1 _ _ _ h12
    unfold delete_vertex at h31
    rw [h31] at h21
    have h22 c1 c2 : 2 = c1 + c2 → 0 < c2 → c1 ≤ 1 := by omega
    have h23 : coord_change_count SC (I i1) (J3 j1) ≤ 1 := by {
      rw [h9.1]
      apply h22 _ _ h21
      apply ccc_pos SC
      exact h9.2.1.2.1
      symm
      apply insert_index_ne
    }
    apply And.intro
    {
      apply le_antisymm (h6 k3).2
      rw [Fin.le_def]
      have h24 := le_add_one_of_simplex SC I hs (i1+1) i1 k3
      apply le_trans h24
      apply Fin.val_add_one_le_of_lt (lt_of_le_of_ne (h6 k3).1 h9.2.2.symm)
    }
    intro k4 hk4
    contrapose! h23
    refine Finset.one_lt_card_iff.mpr ?_
    use k3, k4
    simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact And.intro h9.2.2.symm ( And.intro h23.symm hk4)
  }
  refine Finset.card_eq_two.mpr ?_
  use J1, J2
  apply And.intro
  {
    have h71 := (h7 J1 k1 hJ1).2 k2 h4.1
    intro h9
    apply hJ2.2.2
    rw [←h9, h71]
  }
  apply subset_antisymm
  {
    intro J3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    intro hJ3
    have h14 := (@child_simplex_char SC n1 hn1 I J3 hJ3.2.1).mp hJ3
    obtain ⟨j2, hj2⟩ := h14
    rw [hj2] at hj1
    have h13 := @delete_vertex_ccc_fun_match SC n1 hn1 J3 hJ3.2.1 j2 j1 hj1
    have h15 := @case_D_iff_not_end_2 SC n1 hn1 J3 hJ3.2.1 j2
    rw [←hj2] at h15
    have h16 : j2 = j1 := h13.2 (h15.mp h1).1
    rw [h16] at hj2
    rw [same_delete_index_eq_iff SC J3 J1 j1, same_delete_index_eq_iff SC J3 J2 j1]
    have h71 := h7 J1 k1 hJ1
    have h72 := h7 J2 k2 hJ2
    have h18 : ∃ k5, J3 j1 k5 ≠ I i1 k5 := by {
      suffices h19 : J3 j1 ≠ I i1 by exact Function.ne_iff.mp h19
      intro h19
      apply @insert_index_ne SC n1 hn1 j1 i1
      apply hJ3.2.1.1
      rw [h19, hj2]
      rfl
    }
    obtain ⟨k5, hk5⟩ := h18
    have h73 := h7 J3 k5 ⟨hj2, ⟨ hJ3, hk5⟩ ⟩
    clear h15 h13
    have h19 : k5 = k1 ∨ k5 = k2 := by {
      have h21 : I i1 k5 ≠ I (i1+1) k5 := by {
        rw [←h73.1]
        exact hk5.symm
      }
      exact h4.2.subset h21
    }
    have h20 (J4 : _ → SC.G) : (J4 j1 k5 = I (i1+1) k5 ∧ ∀ k4, k5 ≠ k4 → J4 j1 k4 = I i1 k4)
        → J3 j1 = J4 j1:= by {
      intro h21
      apply funext
      intro k6
      by_cases h22 : k5 = k6
      rw [←h22,h21.1,h73.1]
      rw [h21.2 k6 h22, h73.2 k6 h22]
    }
    cases h19
    left
    rename_i h21
    apply h20
    rwa [h21]
    right
    rename_i h21
    apply h20
    rwa [h21]
    rw [←hJ2.1, ←hj2]
    any_goals exact hn1
    rw [←hJ1.1, ←hj2]
  }
  {
    refine Finset.insert_subset ?_ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ1.2.1
    simp only [Finset.singleton_subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ2.2.1
  }
}


lemma unique_const_ABC {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) k1 q1
    (h1 : ∀ i, I i k1 = q1): ∀ k2, k1 ≠ k2 → I 0 k2 ≠ I (Fin.last n1) k2 := by {
  intro k2 h3 h2
  let s : Finset (Fin SC.n) := {i | I 0 i ≠ I (Fin.last n1) i}
  have h4 : n1 ≤ s.card := by {
    obtain ⟨j, hj⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
    show n1 ≤ (ccc_fun SC I (Fin.last n1)).1
    rw [hj]
    unfold insert_index
    simp only [Fin.val_last]
    by_cases h11 : n1 < j.1
    simp only [h11, ↓reduceIte, le_refl]
    simp only [h11, ↓reduceIte, le_add_iff_nonneg_right, zero_le]
  }
  have h6 : 2 ≤ sᶜ.card := by {
    show 1 < sᶜ.card
    rw [Finset.one_lt_card]
    use k2
    unfold s
    simp only [ne_eq, Finset.compl_filter, Decidable.not_not, Finset.mem_filter,
        Finset.mem_univ,h2, and_self, true_and]
    use k1
    apply And.intro _ h3.symm
    rw [h1,h1]
  }
  have h7 := add_le_add h4 h6
  simp only [Finset.card_add_card_compl, Fintype.card_fin] at h7
  rw [←hn1,add_le_add_iff_left] at h7
  simp only [Nat.not_ofNat_le_one] at h7
}


lemma case_AC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hAC : q ≠ Fin.last SC.p)
    : ∃! J, I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J := by {
  have h1 k2 : I 0 k2 ≠ Fin.last SC.p := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hAC
      rw [←hABC 0,h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.le_last (I (Fin.last n1) k2)
  }
  let ins2 : SC.G := fun k ↦ (I 0 k) + 1
  have h2 k : (ins2 k).1 = (I 0 k).1 + 1 := by {
    apply Fin.val_add_one_of_lt
    rw [Fin.lt_last_iff_ne_last]
    exact h1 k
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 (Fin.last SC.n)
  have h3 : J1 (Fin.last SC.n) ≠ I (Fin.last n1) := by {
    intro h12
    have h11 : I 0 k1 = I 0 k1 + 1 := by {
      show I 0 k1 = ins2 k1
      rw [←hJ1.2, h12,hABC,hABC]
    }
    simp only [left_eq_add, Fin.one_eq_zero_iff, Nat.add_eq_right] at h11
    apply @p_ne_zero_of_cube SC n1 hn1
    simp only [Fin.last_eq_zero_iff, h11]
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_AC SC I hs J1 (Fin.last SC.n) rfl hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    {
      rw [Fin.le_def, h2 k2]
      apply le_add_one_of_simplex SC I hs
    }
    rw [h2 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1)]
  rw [hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  rw [h5, h2 k1]
  suffices h6 : I 0 = J2 0 by {rw [h6]}
  rw [hJ2.1]
  unfold delete_vertex insert_index
  congr!
  simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
    not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
  rw [←hn1]
  omega
}

lemma case_B_not_last I (h1 : case_B SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I 0 = J 0 := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    congr!
    simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
        not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
    rw [←hn1]
    omega
  }
  have h5 := (J (Fin.last SC.n) k1).is_le
  rw [h3 k1,←h4,hk1 0] at h5
  contrapose! h5
  exact lt_add_one SC.p
}


lemma case_BC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hBC : q ≠ 0)
    : ∃! J, I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J := by {
  have h1 k2 : I (Fin.last n1) k2 ≠ 0 := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hBC
      rw [←hABC (Fin.last n1),h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.zero_le (I 0 k2)
  }
  let ins2 : SC.G := fun k ↦ (I (Fin.last n1) k) - 1
  have h22 k := Fin.val_sub_one_of_ne_zero (h1 k)
  have h21 k : (ins2 k).1 + 1 = (I (Fin.last n1) k).1  := by {
    rw [h22]
    apply Nat.sub_one_add_one ( Fin.val_ne_zero_iff.mpr (h1 k))
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 0
  have h3 : J1 0 ≠ I 0 := by {
    intro h12
    have h11 : (ins2 k1).1 + 1 = ins2 k1 := by {
      rw [h21 k1, hABC, ←hJ1.2,h12,hABC]
    }
    simp only [Nat.add_eq_left, one_ne_zero] at h11
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_BC SC I hs J1 hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    rw [Fin.le_def, ←add_le_add_iff_right 1, h21 k2]
    exact le_add_one_of_simplex SC I hs (Fin.last n1) 0 k2
    rw [h21 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1), hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  have h6 : I (Fin.last n1) = J2 (Fin.last SC.n) := by {
    rw [hJ2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  rw [←h6, ←h21 k1] at h5
  omega
}

lemma zero_ne_last {hn1 : n1 + 1 = SC.n} : 0 ≠ Fin.last SC.n := by {
  simp only [ne_eq, Fin.zero_eq_last_iff]
  rw [←hn1]
  omega
}

lemma case_A_not_zero I (h1 : case_A SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I (Fin.last n1) = J (Fin.last SC.n) := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  apply Nat.zero_ne_add_one (J 0 k1).1
  rw [←h3 k1,← h4,hk1]
  rfl
}



lemma case_ABC_count_disj {hn1 : n1 + 1 = SC.n} I k1 q
    (hABC : ∀ i, I i k1 = q) : Finset.card { J | is_face SC I J}
    = Finset.card {J | I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J}
    + Finset.card {J | I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J} := by {
  have hnd : ¬ case_D SC I := by {
    contrapose! hABC
    exact hABC k1 q
  }
  rw [←Finset.card_union_of_disjoint]
  congr
  ext J
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  apply Iff.intro
  {
    intro h1
    simp only [h1, and_true]
    rw [child_simplex_char] at h1
    obtain ⟨j1, hj1⟩ := h1
    have h2 := @case_D_iff_not_end_2 SC n1 hn1 J h1.2.1 j1
    rw [hj1,h2] at hnd
    have h3 := Decidable.or_iff_not_not_and_not.mpr hnd
    cases' h3 with h3 h3
    rw [hj1,h3]
    exact Or.inl rfl
    rw [hj1,h3]
    exact Or.inr rfl
    · exact hn1
    · exact h1.2.1
  }
  {
    intro h1
    rw [←or_and_right] at h1
    exact h1.2
  }
  apply Finset.disjoint_filter.mpr
  intro J h1 h2 h3
  apply @zero_ne_last SC n1 hn1
  apply @delete_vertex_inj SC n1 hn1 J h2.2.2.1
  rw [←h2.1,←h3.1]
}


lemma case_C_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_C SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨k1,q, h1⟩  := h1
  have h2 := @case_AC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.2
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.1
  rw [Fintype.existsUnique_iff_card_one] at h2 h3
  rw [case_ABC_count_disj SC I k1 q h1.2,h2,h3]
  exact hn1
}

lemma case_B_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_B SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 _ h1 h4
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 (Fin.last SC.p) h1, h3]
  simp only [Nat.add_eq_left]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_B_not_last SC I h2
  exact hn1
}

lemma case_A_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_A SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_AC_ex_unique SC n1 hn1 I hs k1 _ h1 h4.symm
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 0 h1, h3]
  simp only [Nat.add_eq_right]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_A_not_zero SC I h2
  exact hn1
}

end cases_ABCD

-- used in other file
lemma boundary_is_A_or_B {hn1 : n1 + 1 = SC.n} I (hbf : @is_boundary_face SC n1 I)
    : case_A SC I ∨ case_B SC I := by {
  have hs : simplex SC n1 I := by {
    obtain ⟨J,hJ⟩ := hbf
    exact hJ.1.1
  }
  unfold is_boundary_face at hbf
  rw [Fintype.existsUnique_iff_card_one] at hbf
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  assumption
  cases' h1 with h1 h1
  rw [@case_C_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
  rw [@case_D_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
}

-- used in other file
lemma case_B_boundary {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I)
    (h1 : case_B SC I) : is_boundary_face SC I :=
  (Fintype.existsUnique_iff_card_one _).mpr (@case_B_parent_count SC n1 hn1 I hs h1)


-- used in other file
lemma parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) :
    Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} ∈ {c | c = 1 ∨ c = 2} := by {
  simp only [Set.mem_ofPred_eq]
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  left
  cases' h1 with h2 h2
  exact @case_A_parent_count SC n1 hn1 I hs h2
  exact @case_B_parent_count SC n1 hn1 I hs h2
  right
  cases' h1 with h2 h2
  exact @case_C_parent_count SC n1 hn1 I hs h2
  exact @case_D_parent_count SC n1 hn1 I hs h2
}

end
section



open Classical



section completeness

lemma complete_simplex_iff {SC} m I(hs : simplex SC m I) :
    complete_simplex SC m I ↔ ∀ c, c ≤ m → ∃ i, SC.RL (I i) = c := by {
  apply Iff.intro
  {
    intro h1 c hc
    rwa [← Set.mem_range, h1.2, Set.mem_ofPred_eq]
  }
  {
    intro c1
    apply And.intro hs
    refine Set.toFinset_inj.mp ?_
    refine (Finset.eq_iff_card_ge_of_superset ?_).mp ?_
    {
      simp only [Set.toFinset_range, Set.toFinset_subset, Finset.coe_image, Finset.coe_univ,
        Set.image_univ]
      intro c hc
      simp only [Set.mem_range, c1 c hc]
    }
    let f1 := fun (j : ℕ ) ↦ SC.RL (I (Fin.ofNat _ j))
    apply Finset.card_le_card_of_surjOn f1
    intro j h1
    simp only [Set.toFinset_range, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at h1
    obtain ⟨ i, hi⟩ := h1
    use i
    simp only [Set.coe_toFinset, Set.mem_ofPred_eq]
    apply And.intro (Fin.is_le i)
    unfold f1
    rw [← hi]
    simp only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  }
}


lemma rl_inj_of_complete {SC} m I (hcs : complete_simplex SC m I):
    ∀ i1 i2, SC.RL (I i1) = SC.RL (I i2) → i1 = i2 := by {
  let f1 : Fin (m+1) → Fin (m+1) := fun j ↦ Fin.ofNat _ (SC.RL (I j))
  suffices h1 : Function.Injective f1 by {
    intro i1 i2 h2
    apply h1
    unfold f1
    rw [h2]
  }
  have h2 := hcs.2
  apply Function.Surjective.injective_of_finite
  rfl
  rw [complete_simplex_iff _ _ hcs.1] at hcs
  intro c
  obtain ⟨a, ha⟩ := hcs c (Fin.is_le c)
  use a
  unfold f1
  rw [ha]
  exact Fin.cast_val_eq_self c
}


lemma char_complete_face {SC n1 hn1} I J (hs : simplex SC SC.n J) :
    complete_simplex SC n1 I ∧ is_face SC I J
    ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J
    ∧ ∀ (c:ℕ ), c ≤ n1 → ∃ i2, i2 ≠ i ∧ SC.RL (J i2) = c := by {
  apply Iff.intro
  {
    rw [child_simplex_char]
    intro h1
    obtain ⟨i, hi1 ⟩ := h1.2
    use i
    apply And.intro hi1
    intro c hc
    have h2 := (complete_simplex_iff n1 I h1.1.1).mp h1.1 c hc
    obtain ⟨j, hj⟩ := h2
    rw [← hj, hi1]
    unfold delete_vertex
    use @insert_index SC n1 hn1 i j
    apply And.intro _ rfl
    apply insert_index_ne
    exact hn1
    exact hs
  }
  {
    intro h1
    obtain ⟨i, hi1 ⟩ := h1
    have hface : is_face SC I J := by {
      rw [child_simplex_char]
      use i
      exact hi1.1
      exact hs
    }
    apply And.intro _ hface
    rw [complete_simplex_iff n1 I hface.1]
    intro c hc
    obtain ⟨i2, hi2⟩ := hi1.2 c hc
    have h3 := @almost_surjective_of_insert_index SC n1 hn1 i i2 hi2.1
    obtain ⟨j, hj⟩ := h3
    use j
    rw [hi1.1, ← hi2.2, hj]
    rfl
  }
}


lemma complete_child_uniq {SC n1} {hn1 : n1 + 1 = SC.n} J (hcs : complete_simplex SC SC.n J) :
    ∃! (I : Fin (n1+1) → SC.G), complete_simplex SC n1 I ∧ is_face SC I J := by {
  have h4 : ∃ i, SC.RL (J i) = SC.n := by {
    rw [← Set.mem_range, hcs.2]
    simp only [Set.mem_ofPred_eq, le_refl]
  }
  obtain ⟨ i, hi⟩ := h4
  let I := @delete_vertex SC n1 hn1 i J
  have hs2 : simplex SC n1 I := by {
    apply delete_vertex_simplex
    exact hcs.1
  }
  use I
  have h1 : complete_simplex SC n1 I ∧ is_face SC I J := by
  {
    rw [@char_complete_face SC n1 hn1 _ _ hcs.1]
    use i
    apply And.intro rfl
    rw [complete_simplex_iff] at hcs
    {
      intro c hc
      have h3 : c ≤ SC.n := by omega
      obtain ⟨i2, hi2 ⟩ := hcs c h3
      use i2
      apply And.intro _ hi2
      intro h4
      rw [h4, hi, ← hn1] at hi2
      rw [← hi2] at hc
      revert hc
      simp only [add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, imp_self]
    }
    {
      exact hcs.1
    }
  }
  simp only
  apply And.intro h1
  intro I2 h2
  rw [@char_complete_face SC n1 hn1 _ _ hcs.1] at h2
  obtain ⟨ i2, hi2 ⟩ := h2
  have h2 : SC.RL (J i2) = SC.n := by {
    let c2 := SC.RL (J i2)
    suffices h3 : ¬ (c2 ≤ n1) by {
      apply le_antisymm (SC.rl_proper (J i2)).1
      omega
    }
    intro h2
    obtain ⟨i3, hi3⟩ := hi2.2 c2 h2
    apply hi3.1
    apply rl_inj_of_complete SC.n J hcs
    exact hi3.2
  }
  suffices h3 : i2 = i by {
    rw [hi2.1, h3]
  }
  apply rl_inj_of_complete SC.n J hcs
  rw [h2]
  exact (Eq.symm hi)
}


lemma incomplete_childs {SC n1} {hn1 : n1 + 1 = SC.n} J (hs : simplex SC SC.n J)
    (hnc : ¬ complete_simplex SC SC.n J):
    Even (Finset.card { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}) := by {
  let S : Finset _:= { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}
  let c := S.card
  suffices h1 : c > 0 → c = 2 by {
    suffices h2 : Even c by {exact h2}
    by_cases h3 : c > 0
    rw [h1 h3]
    exact even_two
    use 0
    omega
  }
  intro cpos
  have h1 : Finset.Nonempty S := by {
    apply Finset.card_ne_zero.mp
    omega
  }
  obtain ⟨I1, h1 ⟩ := h1
  have hI1S := h1
  unfold S at h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
  obtain ⟨i1, hi1 ⟩ := (@char_complete_face SC n1 hn1 I1 J hs).mp h1
  apply Finset.card_eq_two.mpr
  have h2 : SC.RL (J i1) ≤ n1 := by {
    by_contra h3
    apply hnc
    rw [complete_simplex_iff _ _ hs]
    intro c hc
    by_cases h4 : c ≤ n1
    {
      obtain ⟨i2, hi2 ⟩ := hi1.2 c h4
      use i2
      exact hi2.2
    }
    {
      use i1
      have h6 : c = SC.n := le_antisymm hc (le_of_eq_of_le hn1.symm (not_le.mp h4))
      rw [h6]
      apply le_antisymm (SC.rl_proper (J i1)).1
      exact le_of_eq_of_le hn1.symm (not_le.mp h3)
    }
  }
  obtain ⟨i2, hi2⟩ := hi1.2 (SC.RL (J i1)) h2
  let I2 := @delete_vertex SC n1 hn1 i2 J
  have hI2S : I2 ∈ S := by {
    unfold S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [@char_complete_face SC n1 hn1 I2 J hs]
    use i2
    apply And.intro rfl
    intro c hc
    obtain ⟨i3, hi3⟩ := hi1.2 c hc
    by_cases h4 : i3 = i2
    {
      use i1
      rw [← hi3.2,h4, hi2.2]
      exact And.intro hi2.1.symm rfl
    }
    {
      use i3
      exact And.imp_left (fun a ↦ h4) hi3
    }
  }
  use I1, I2
  apply And.intro
  {
    intro h3
    apply hi2.1
    apply @delete_vertex_inj SC n1 hn1 J hs
    rw [← hi1.1, h3]
  }
  ext I3
  simp only [Finset.mem_insert, Finset.mem_singleton]
  apply Iff.intro
  {
    intro h3
    unfold S at h3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
    have h31 := h3
    rw [@char_complete_face SC n1 hn1 I3 J hs] at h3
    obtain ⟨ i3, hi3 ⟩ := h3
    by_contra h4
    simp only [not_or] at h4
    rw [hi1.1] at h4
    have h7 : ∀ i4, ¬ (I3 = @delete_vertex SC n1 hn1 i4 J) → i4 ≠ i3 := by {
      intro i4 h8 h9
      apply h8
      rw [hi3.1, h9]
    }
    have h5 := @almost_surjective_of_insert_index SC n1 hn1 i3
    obtain ⟨ k1, hk1 ⟩ := h5 i1 (h7 i1 h4.1)
    obtain ⟨ k2, hk2 ⟩ := h5 i2 (h7 i2 h4.2)
    apply hi2.1
    suffices h7 : k1 = k2 by {
      rw [hk1, hk2, h7]
    }
    apply rl_inj_of_complete n1 I3 h31.1
    rw [hi3.1]
    unfold delete_vertex
    rw [← hk1, ← hk2]
    exact hi2.2.symm
  }
  {
    intro h5
    cases h5
    rename_i h9
    rwa [h9]
    rename_i h9
    rwa [h9]
  }
}


lemma complete_boundary_face_last {SC n1} {hn1 : n1 + 1 = SC.n} (I : Fin (n1 + 1) → SC.G)
    (hcbf : complete_boundary_face SC I) :
    ∀ i, ∀ j, j.1 + 1 = SC.n →  (I i j).1 = SC.p := by {
  intro i j hj
  revert i
  have h3 := @boundary_is_A_or_B SC n1 hn1 I hcbf.1
  have h1 : j.1 = n1 := by omega
  have h4 : ∀ n2, n2 ≤ n1 → ∃ i, SC.RL (I i) = n2 := by {
    intro n2 hn2
    rw [← Set.mem_range, hcbf.2.2]
    simp only [Set.mem_ofPred_eq, hn2]
  }
  have h6 (j2 : Fin SC.n) : j2.1 ≤ n1 := by omega
  cases h3
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    exfalso
    obtain ⟨i, hi⟩ := h4 j2.1 (h6 j2)
    have h5 := ((SC.rl_proper (I i)).2 j2).1 (hj2 i)
    exact h5 hi
  }
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    have hj3 i : (I i j2).1 = SC.p := by {
      rw [hj2 i]
      exact Fin.val_last SC.p
    }
    suffices h3 : j = j2 by {
      intro i
      rw [h3, hj3 i]
    }
    have h3 := SC.rl_proper
    obtain ⟨i, hi⟩ := h4 n1 (Nat.le_refl n1)
    have h5 := ((SC.rl_proper (I i)).2 j2).2 (hj3 i)
    rw [hi] at h5
    ext
    rw [h1]
    exact Nat.le_antisymm h5 (h6 j2)
  }
}

end completeness



section handshake

variable {A B : Type*}
variable [Fintype A] [Fintype B]

lemma handshake_3 (r : A → B → Prop) (c : A → Prop)
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    : Odd (Finset.card {a | c a}) ↔ Odd (∑ a, Finset.card {b | r a b}) := by {
  rw [Finset.odd_sum_iff_odd_card_odd]
  rw [iff_eq_eq]
  congr
  ext a
  exact h1 a
}

lemma handshake_2 (r : A → B → Prop)
    (c : A → Prop) (d : B → Prop)
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    (h2 : ∀ b, d b ↔ Odd (Finset.card {a | r a b})) :
    Odd (Finset.card {a | c a}) → Odd (Finset.card {b | d b}) := by {
  intro h3
  have h5 : ∑ a, Finset.card {b | r a b} = ∑ b, Finset.card {a | r a b} := by {
    apply Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
  }
  let r2 b a := r a b
  rw [handshake_3 r2 d h2, ←h5]
  rwa [←handshake_3 r c h1]
}

lemma handshake_1 (r : A → B → Prop)
    (c1 c2 c3: A → Prop) (d1 d2: B → Prop)
    (h1 : ∀ b, d1 b → ∃! a, c2 a ∧ r a b)
    (h2 : ∀ b, d2 b → ¬ d1 b → Even (Finset.card { a | c2 a ∧ r a b}))
    (h3 : ∀ a, c3 a → Finset.card { b | r a b} ∈ {c | c = 1 ∨ c = 2})
    (h5 : ∀ a, c1 a ↔ (∃! b, r a b) ∧ c2 a)
    (h6 : ∀ a, c2 a → c3 a) (h7 : ∀ b, ∀ a, r a b → d2 b)
    : Odd (Finset.card {a : A | c1 a}) → Odd (Finset.card {b : B | d1 b}) := by {
  let r2 a b := c2 a ∧ r a b
  apply handshake_2 r2
  {
    intro a
    rw [h5]
    by_cases p1 : c2 a
    unfold r2
    simp only [p1, and_true, true_and]
    rw [Fintype.existsUnique_iff_card_one]
    apply Iff.intro
    {
      intro p2
      use 0
      rwa [mul_zero, zero_add]
    }
    {
      intro p2
      have p3 := h3 a (h6 a p1)
      simp only [Set.mem_ofPred_eq] at p3
      cases p3
      rename_i p4
      exact p4
      rename_i p4
      rw [p4] at p2
      exfalso
      revert p2
      simp only [imp_false, Nat.not_odd_iff_even, even_two]
    }
    {
      unfold r2
      simp only [p1, and_false, false_and, Finset.filter_false, Finset.card_empty, Nat.not_odd_zero]
    }
  }
  {
    intro b
    by_cases p1 : d1 b
    {
      simp only [p1, true_iff]
      use 0
      rw [mul_zero, zero_add]
      rw [← Fintype.existsUnique_iff_card_one]
      exact h1 b p1
    }
    {
      simp only [p1, false_iff]
      intro p2
      have p5 : Finset.Nonempty {a | r2 a b} := by {
        have p3 : Odd (Finset.card { a | r2 a b}) := by {
          convert p2
        }
        apply Finset.card_ne_zero.mp
        intro p4
        revert p3
        rw [p4]
        simp only [Nat.not_odd_zero, imp_self]
      }
      have p3 : d2 b := by {
        obtain ⟨a, p6⟩ := p5
        apply h7 b a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at p6
        exact p6.2
      }
      revert p2
      have p4 := h2 b p3 p1
      simp only [imp_false, Nat.not_odd_iff_even]
      convert p4
    }
  }
}

end handshake



lemma odd_of_boundary_faces SC {n1} {hn1 : n1 + 1 = SC.n}:
    Odd (Finset.card { I : Fin (n1 + 1) → SC.G | complete_boundary_face SC I})
    → Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  apply handshake_1 (is_face SC)
  apply @complete_child_uniq SC n1 hn1
  apply @incomplete_childs SC n1 hn1
  apply @parent_count SC n1 hn1
  {
    intro I
    rfl
  }
  exact fun _ h1 ↦ h1.1
  exact fun _ _ h1 ↦ h1.2.1
}


section induction_step

variable (SC : SpernerCube)
variable {n1 : ℕ}


def child_map (v : Fin n1 → Fin (SC.p+1) ) : SC.G := fun i ↦
  match n1 with
  | 0 => Fin.last SC.p
  | Nat.succ _ => if i.1 + 1 = SC.n then Fin.last SC.p else v (Fin.ofNat _ i.1)

lemma child_map_last (v : Fin n1 → Fin (SC.p +1 ))
    : ∀ j, j.1 + 1 = SC.n → child_map SC v j = SC.p := by {
  intro j hj
  unfold child_map
  cases n1
  rfl
  simp only [hj, ↓reduceIte, Fin.val_last]
}

lemma child_map_applied [NeZero SC.n] {hn1 : n1 + 1 = SC.n} (v : Fin n1 → Fin (SC.p + 1))
    : ∀ (i : Fin n1), child_map SC v (Fin.ofNat _ i.1) = v i := by {
  intro i
  dsimp only [child_map]
  cases n1
  exact Fin.elim0 i
  rename_i n2
  simp only [Nat.succ_eq_add_one]
  have h5 : i.1 + 1 < SC.n := by omega
  have h2 : i.1 < SC.n := by omega
  have h3 := Fin.val_cast_of_lt h2
  rw [Fin.ofNat_eq_cast, h3]
  have h6 : i.1 + 1 ≠ SC.n := by omega
  simp only [h6, ↓reduceIte, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
}

lemma child_map_inj {hn1 : n1 + 1 = SC.n }: Function.Injective (@child_map SC n1) := by {
  intro v1 v2 h1
  ext i
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  rw [← child_map_applied SC v1]
  rw [← child_map_applied SC v2]
  rwa [h1]
  exact hn1
}

lemma child_map_surj_on {hn1 : n1 + 1 = SC.n} w
    (h1 : ∀ j, j.1 + 1 = SC.n → w j = SC.p)
    : ∃ v, @child_map SC n1 v = w := by {
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  let v2 : Fin n1 → Fin (SC.p +1) := fun i ↦ w (Fin.ofNat _ i.1)
  use v2
  apply funext
  intro i
  unfold child_map
  cases n1
  {
    simp only
    have h2 := h1 0
    simp only [Fin.val_zero, zero_add] at h2 hn1
    have h3 : i = 0 := by {
      have h4 := i.2
      simp only [← hn1] at h4
      ext
      simp only [Fin.val_zero]
      exact Nat.lt_one_iff.mp h4
    }
    rw [h3]
    exact Fin.eq_of_val_eq (id (Eq.symm (h2 hn1)))
  }
  {
    rename_i n2
    have h2 := h1 i
    by_cases h3 : i.1 +1 = SC.n
    {
      simp only [h3, ↓reduceIte]
      exact Eq.symm (Fin.eq_of_val_eq (h1 i h3))
    }
    simp only [h3, ↓reduceIte, Nat.succ_eq_add_one]
    unfold v2
    congr
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt]
    exact Fin.cast_val_eq_self i
    have h4 := i.2
    simp only [← hn1] at h3 h4
    omega
  }
}

def child_cube {hn1 : n1 + 1 = SC.n}: SpernerCube where
  n := n1
  p := SC.p
  RL := fun v ↦ SC.RL (child_map SC v)
  rl_proper := by {
    intro v
    have h0 : NeZero SC.n := by {
      rw [← hn1]
      exact instNeZeroNatHAdd_1
    }
    have h1 := child_map_last SC v
    have h2 := SC.rl_proper (child_map SC v)
    apply And.intro
    {
      have h3 := (h2.2 (Fin.ofNat _ n1)).2
      have h4 : n1 < SC.n := by omega
      simp only [Fin.ofNat_eq_cast] at h3
      rw [Fin.val_cast_of_lt h4] at h3
      apply h3
      apply child_map_last
      rw [Fin.val_cast_of_lt h4]
      exact hn1
    }
    intro i
    have h3 := h2.2 (Fin.ofNat _ i.1)
    rw [child_map_applied] at h3
    have h4 : (Fin.ofNat SC.n i.1).1 = i.1 := by {
      apply Fin.val_cast_of_lt
      omega
    }
    rwa [h4] at h3
    exact hn1
  }


end induction_step


lemma induction_start (SC : SpernerCube) (h0 : 0 = SC.n)
    : Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  use 0
  simp only [mul_zero, zero_add]
  rw [←Fintype.existsUnique_iff_card_one]
  let b : SC.G := fun _ ↦ 0
  let a : Fin (SC.n + 1) → SC.G := fun _ ↦ b
  use a
  simp only
  have h1 (x : Fin (SC.n+1)) : x = 0 := by {
    ext
    simp only [Fin.val_zero]
    rw [← Nat.lt_one_iff]
    apply Fin.val_lt_of_le x
    rw [←h0]
  }
  have hf (j : Fin SC.n) : False := by {
    apply Fin.elim0
    rwa [h0]
  }
  apply And.intro
  apply And.intro
  apply And.intro
  {
    intro x1 x2 _
    rw [h1 x1, h1 x2]
  }
  {
    intro i hi j
    exact False.elim ( hf j )
  }
  {
    ext i
    simp only [← h0]
    simp only [Set.mem_range, nonpos_iff_eq_zero, Set.ofPred_eq_eq_singleton, Set.mem_singleton_iff]
    have h3 : ∀ c, SC.RL (a c) = 0 := by {
      intro c
      have h2 := (SC.rl_proper (a c)).1
      simp only [← h0] at h2
      omega
    }
    apply Iff.intro
    {
      intro h2
      cases h2
      rename_i c hc
      rw [h3 c] at hc
      exact (Eq.symm hc)
    }
    {
      intro hi0
      use 0
      rw [hi0]
      exact h3 0
    }
  }
  {
    intro a2 h2
    ext i
    apply funext
    intro j
    exact False.elim ( hf j )
  }
}

theorem strong_cubical_sperner (k: ℕ ) : ∀ (SC : SpernerCube), k = SC.n →
    Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  induction' k with k hind
  {
    intro SC hk
    exact induction_start SC hk
  }
  {
    intro SC1 hk1
    apply @odd_of_boundary_faces SC1 k hk1
    let SC2 := @child_cube SC1 k hk1
    have hnz : NeZero SC1.n := by {
      rw [← hk1]
      exact instNeZeroNatHAdd_1
    }
    have h2 : Odd (Finset.card { I : Fin (k+1) → SC2.G | complete_simplex SC2 SC2.n I}) :=
      hind SC2 rfl
    apply Eq.mpr _ h2
    apply congrArg
    let f1 : SC2.G → SC1.G := child_map SC1
    let f2 : (Fin (k+1)→ SC2.G) → (Fin (k+1)→ SC1.G) := fun a ↦ fun b ↦ f1 (a b)
    have hf1inj : Function.Injective f1 := by {
      apply child_map_inj SC1
      rw [← hk1]
      rfl
    }
    symm
    have hcomp I : complete_boundary_face SC1 (f2 I) ↔ complete_simplex SC2 SC2.n I := by {
      unfold complete_boundary_face complete_simplex
      have h_last j k: j.1 + 1 = SC1.n → f2 I k j = SC1.p := by {
        apply child_map_last
      }
      have h_bf : simplex SC1 k (f2 I) ↔ is_boundary_face SC1 (f2 I) ∧ simplex SC1 k (f2 I):= by {
        simp only [iff_and_self]
        intro hs
        apply @case_B_boundary SC1 k hk1
        exact hs
        use (Fin.ofNat _ k)
        intro i
        ext
        apply h_last
        simp [← hk1]
      }
      rw [← and_assoc, ←h_bf]
      have h3 : SC2.n = k := rfl
      apply and_congr
      apply and_congr
      {
        apply Iff.intro
        {
          intro h4 i1 i2 h5
          exact h4 (congrArg f1 h5)
        }
        {
          intro h4 i1 i2 h5
          apply h4
          apply hf1inj h5
        }
      }
      {
        simp only [h3]
        apply forall₂_congr
        intro i hi1
        apply Iff.intro
        {
          intro h4 j
          have h6 k : (f2 I k (Fin.ofNat _ j.1)) = (I k j) := by {
            unfold f2
            apply child_map_applied
            rw [← hk1]
            rfl
          }
          have h7 := h4 (Fin.ofNat _ j.1)
          rw [h6, h6, h6, h6] at h7
          exact h7
        }
        {
          intro h4 j
          by_cases h5 : j.1 + 1 = SC1.n
          {
            rw [h_last, h_last, h_last, h_last]
            simp only [le_refl, le_add_iff_nonneg_right, zero_le,
              and_self]
            repeat' exact h5
          }
          {
            have h7 : j.1 < SC2.n := by {
              rw [h3]
              have h6 := j.2
              simp only [← hk1] at h5 h6
              omega
            }
            have hn02 : NeZero SC2.n := by {
              exact NeZero.of_gt hi1
            }
            let j2 : Fin SC2.n := (Fin.ofNat _ j.1)
            have h8 : j = (Fin.ofNat _ j2.1) := by {
              unfold j2
              simp only [Fin.ofNat_eq_cast,]
              rw [Fin.val_cast_of_lt]
              exact Eq.symm (Fin.cast_val_eq_self j)
              exact h7
            }
            have h6 k : (f2 I k j) = (I k j2) := by {
              unfold f2
              rw [h8]
              apply child_map_applied
              exact hk1
            }
            rw [h6, h6, h6, h6]
            exact h4 j2
          }
        }
      }
      exact Eq.congr_right rfl
    }
    apply Finset.card_nbij f2
    {
      intro I hI
      have hI' : complete_simplex SC2 SC2.n I :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hI)).2
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcomp I).mpr hI'⟩)
    }
    {
      intro I1 h41 I2 h42 h5
      ext i
      apply hf1inj
      exact congrFun h5 i
    }
    {
      simp only [Finset.coe_filter, Finset.mem_univ, true_and]
      intro J
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      intro h3
      have h4 : ∃ I, f2 I = J := by {
        suffices h6 : ∀ i, ∃ ii, f1 ii = J i by {
          obtain ⟨I, h5⟩  := axiomOfChoice h6
          use I
          ext i
          exact h5 i
        }
        intro i
        have h5 := @child_map_surj_on SC1 k hk1
        apply h5
        exact @complete_boundary_face_last SC1 k hk1 J h3 i
      }
      obtain ⟨I, h4⟩ := h4
      use I
      simp only [h4, and_true]
      exact Set.mem_ofPred.mpr ((hcomp I).mp (h4 ▸ h3))
    }
  }

}

theorem weaker_cubical_sperner SC : ∃ I, complete_simplex SC SC.n I := by {
  have h1 := strong_cubical_sperner SC.n SC rfl
  obtain ⟨k1, hk1⟩ := h1
  have h2 : 0 < 2 * k1 + 1 := by omega
  rw [←hk1, Finset.card_pos] at h2
  obtain ⟨I, hI1⟩ := h2
  use I
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI1
  exact hI1
}

end
section



open Classical

/-
shows the fixed-point theorem for the unit cube
by applying the cubical sperner's lemma
-/


variable {n : ℕ}

def unit_cube := { v : Fin n → ℝ | 0 ≤ v ∧ v ≤ 1 }

noncomputable def rl_point {f : @unit_cube n → @unit_cube n} (x : @unit_cube n) : ℕ :=
  match (Finset.min { i | (f x).1 i < x.1 i ∨ x.1 i = 1}) with
    | some k => k.1
    | none => n

lemma reduced_label_props_1 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧ ∀ k,
    (@rl_point n f x = k.1 → (f x).1 k < x.1 k ∨ x.1 k = 1)
    ∧ ((f x).1 k < x.1 k ∨ x.1 k = 1 → @rl_point n f x ≤ k.1) := by {
  let s : Finset (Fin n) := {i | (f x).1 i < x.1 i ∨ x.1 i = 1}
  let minval := Finset.min s
  let rlp := match minval with
    | some k => k.1
    | none => n
  by_cases he : s = ∅
  {
    have h1 : @rl_point n f x = n := by {
      show rlp = n
      unfold rlp minval
      rw [he]
      simp only [Finset.min_empty]
    }
    rw [h1]
    simp only [le_refl, true_and]
    intro k
    have h2 : n ≠ k.1 := by omega
    simp only [h2, IsEmpty.forall_iff, true_and]
    intro h3
    have h4 : k ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h3
    }
    rw [he] at h4
    simp only [Finset.notMem_empty] at h4
  }
  have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  have h1 : @rl_point n f x = m.1 := by {
    show rlp = m.1
    unfold rlp minval
    rw [hm]
  }
  rw [h1]
  simp only [Fin.is_le', Fin.val_fin_le, true_and]
  intro k1
  apply And.intro
  {
    intro h2
    suffices h3 : k1 ∈ s by {
      unfold s at h3
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
      exact h3
    }
    apply Finset.mem_of_min
    rw [hm]
    simp only [WithTop.coe_eq_coe]
    ext
    exact h2
  }
  {
    intro h2
    have h3 : k1 ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, h2, and_self]
    }
    exact Finset.min_le_of_eq h3 hm
  }
}

lemma reduced_label_props_2 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧
    ∀ k, (x.1 k = 0 → @rl_point n f x ≠ k.1) ∧ (x.1 k = 1 → @rl_point n f x ≤ k.1):= by {
  have h1 := reduced_label_props_1 f x
  apply And.intro h1.1
  intro k
  apply And.intro
  {
    intro h2 h3
    have h4 := (h1.2 k).1 h3
    rw [h2] at h4
    simp only [zero_ne_one, or_false] at h4
    contrapose! h4
    exact (f x).2.1 k
  }
  {
    intro h2
    apply (h1.2 k).2
    exact Or.inr h2
  }
}

lemma reduced_label_props_3 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n) (k : Fin n)
    : (@rl_point n f x = k → (f x).1 k ≤ x.1 k) ∧ (@rl_point n f x > k → (f x).1 k ≥ x.1 k) := by {
  have h1 := (reduced_label_props_1 f x).2 k
  apply And.intro
  {
    intro h2
    cases h1.1 h2
    (expose_names; exact le_of_lt h)
    rename_i h3
    rw [h3]
    exact (f x).2.2 k
  }
  {
    contrapose!
    intro h2
    apply h1.2
    exact Or.inl h2
  }
}

noncomputable def discrete_map (p : ℕ ) (v : Fin n → Fin (p+1)) : @unit_cube n :=
  ⟨ fun i ↦ ((v i).1 : ℝ ) / p , by {
    unfold unit_cube
    simp only [Set.mem_ofPred_eq]
    rw [Pi.le_def, Pi.le_def, ←forall_and]
    intro i
    simp only [Pi.zero_apply, Pi.one_apply]
    apply And.intro
    exact div_nonneg (Nat.cast_nonneg' ↑(v i)) (Nat.cast_nonneg' p)
    apply div_le_one_of_le₀ ?_ (Nat.cast_nonneg' p)
    simp only [Nat.cast_le]
    exact Fin.is_le (v i)
  }⟩

noncomputable def sperner_cube_of_function (f : @unit_cube n → @unit_cube n)
  (p : ℕ ) {ppos : 0 < p} : SpernerCube where
  n := n
  p := p
  RL := fun v ↦ @rl_point _ f (discrete_map p v)
  rl_proper := by {
    intro v
    let x := discrete_map p v
    have h1 := reduced_label_props_2 f x
    apply And.intro h1.1
    intro k
    apply And.intro
    {
      intro h2
      apply (h1.2 k).1
      unfold x discrete_map
      simp only [div_eq_zero_iff, Nat.cast_eq_zero, Fin.val_eq_zero_iff]
      exact Or.inl h2
    }
    {
      intro h2
      apply (h1.2 k).2
      unfold x discrete_map
      simp only [h2]
      refine (div_eq_one_iff_eq ?_).mpr rfl
      simp only [ne_eq, Nat.cast_eq_zero]
      omega
    }
  }

lemma dist_discrete_map p (ppos: 0 < p) (v1 v2 : Fin n → Fin (p+1))
    (h1 : ∀ k, (v1 k).1 ≤ (v2 k).1 + 1 ∧ (v2 k).1 ≤ (v1 k).1 + 1) :
    dist (discrete_map p v1) (discrete_map p v2) ≤ 1 / p := by {
  let x1 := (discrete_map p v1).1
  let x2 := (discrete_map p v2).1
  show dist x1 x2 ≤ 1 / p
  refine (dist_pi_le_iff ?_).mpr ?_
  simp only [one_div, inv_nonneg, Nat.cast_nonneg]
  intro k
  have hx1 : x1 k = (v1 k).1 / p := by {rfl}
  have hx2 : x2 k = (v2 k).1 / p := by {rfl}
  rw [hx1, hx2]
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1k := (h1 k).1
  have h2k := (h1 k).2
  apply And.intro
  repeat {
    rw [sub_le_iff_le_add', ← add_div]
    have ppos2 : 0 < (p : ℝ) := Nat.cast_pos'.mpr ppos
    rwa [div_le_div_iff_of_pos_right ppos2, ←Nat.cast_add_one, Nat.cast_le]
  }
}

lemma nearby_points (f : @unit_cube n → @unit_cube n) (p0:ℕ):
    ∃ x0 : @unit_cube n, ∀ k, (f x0).1 k ≥ x0.1 k ∧
    ∃ xk : @unit_cube n, dist x0 xk ≤ 1 / ↑(p0 +1) ∧ (f xk).1 k ≤ xk.1 k := by {
  let p := p0 + 1
  have ppos : 0 < p := by omega
  let SC := @sperner_cube_of_function n f p ppos
  obtain ⟨I, h3⟩ := weaker_cubical_sperner SC
  have h4 j : j ≤ n → ∃ i, SC.RL (I i) = j := by {
    intro h4
    exact h3.2.symm.subset h4
  }
  obtain ⟨i0, hi0⟩ := h4 n (Nat.le_refl n)
  let x0 := discrete_map SC.p (I i0)
  use x0
  intro k
  apply And.intro
  {
    apply (reduced_label_props_3 f x0 k).2
    have h6 : @rl_point _ f x0 = n := by exact hi0
    rw [h6]
    simp only [gt_iff_lt, Fin.is_lt]
  }
  obtain ⟨ik, hik⟩ := h4 k.1 k.is_le'
  let xk := discrete_map SC.p (I ik)
  use xk
  apply And.intro _ $ (reduced_label_props_3 f xk k).1 hik
  unfold x0 xk
  apply dist_discrete_map p ppos
  have h5 := le_add_one_of_simplex SC I h3.1
  intro k
  exact ⟨h5 i0 ik k, h5 ik i0 k⟩
}


theorem fixed_point_unit_cube (f : C(@unit_cube n, @unit_cube n)) : ∃ x, f x = x := by {
  obtain ⟨x0s, hx0⟩ := axiomOfChoice (nearby_points f)
  have hc1 : ∃ xx : @unit_cube n, ∃ (φ:ℕ → ℕ ), StrictMono φ ∧
      Filter.Tendsto (x0s ∘ φ ) Filter.atTop (nhds xx) := by {
    have hc1 : IsCompact (@unit_cube n) := isCompact_Icc
    let x0 : ℕ → Fin n → ℝ := fun i ↦ (x0s i).1
    have h2 : ∀ i, x0 i ∈ unit_cube := fun i ↦ (x0s i).2
    obtain ⟨a, ⟨ha, ⟨φ,h3⟩ ⟩ ⟩ := hc1.isSeqCompact h2
    use ⟨a, ha⟩
    use φ
    exact And.intro h3.1 $ tendsto_subtype_rng.mpr h3.2
  }
  obtain ⟨xxx, ⟨φ, h2⟩ ⟩ := hc1
  let y0 := x0s ∘ φ
  let g : Fin n → @unit_cube n → ℝ := fun k x ↦ x.1 k
  have hc2 k : Continuous (g k) := by {
    exact (continuous_apply k).comp continuous_subtype_val
  }
  have h3 k : xxx.1 k ≤ (f xxx).1 k := by {
    show g k xxx ≤ g k (f xxx)
    have h6 :=  (hc2 k).seqContinuous h2.2
    have h7 := (hc2 k).seqContinuous $ f.2.seqContinuous h2.2
    apply le_of_tendsto_of_tendsto' h6 h7
    exact fun i ↦ (hx0 (φ i) k).1
  }
  have h4 k : (f xxx).1 k ≤ xxx.1 k := by {
    show g k (f xxx) ≤ g k xxx
    have h5 n:= (hx0 (φ n) k).2
    obtain ⟨yk, h6⟩ := axiomOfChoice h5
    have h4 : Filter.Tendsto yk Filter.atTop (nhds xxx) := by {
      apply tendsto_of_tendsto_of_dist h2.2
      have h7 := @tendsto_one_div_add_atTop_nhds_zero_nat ℝ _ _ _ _
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 _
      {
        intro i
        apply le_trans (h6 i).1
        simp only [Nat.cast_add, Nat.cast_one, one_div]
        apply inv_anti₀ (Nat.cast_add_one_pos i)
        simp only [add_le_add_iff_right, Nat.cast_le, h2.1.le_apply]
      }
      exact fun _ ↦ dist_nonneg
    }
    have h7 := (hc2 k).seqContinuous h4
    have h8 := (hc2 k).seqContinuous $ f.2.seqContinuous h4
    apply le_of_tendsto_of_tendsto' h8 h7
    exact fun i ↦ (h6 i).2
  }
  use xxx
  ext k
  apply le_antisymm (h4 k) (h3 k)
}

/-- The cubical fixed-point theorem stated with mathlib's `Function.IsFixedPt` vocabulary. -/
theorem fixed_point_unit_cube_isFixedPt (f : C(@unit_cube n, @unit_cube n)) :
    ∃ x, Function.IsFixedPt f x := by
  simpa [Function.IsFixedPt] using fixed_point_unit_cube f

end
section



/-
some helper lemmas involving homeomorphisms.
-/


lemma homeo_unit_ball {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s)
    (hni : (interior s).Nonempty):
    Nonempty (s ≃ₜ Metric.closedBall (0: V) 1) := by {
  have h1 := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hcvx hni
  have h2 : Bornology.IsBounded s := IsCompact.isBounded hcmpct
  cases (h1 h2)
  rename_i e he
  have h4 := closure_eq_iff_isClosed.mpr (IsCompact.isClosed hcmpct)
  have e2 := Homeomorph.image e s
  rw [h4] at he
  rw [he.2.1] at e2
  exact Nonempty.intro e2
}


theorem homeo_of_finrank_eq {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hreq : Module.finrank ℝ V = Module.finrank ℝ W) :
    Nonempty (Metric.closedBall (0: V) 1 ≃ₜ Metric.closedBall (0: W) 1) := by {
  have L := ContinuousLinearEquiv.ofFinrankEq hreq
  let pL := L ⁻¹' (Metric.closedBall (0:W) 1)
  have hpL : pL = L.toHomeomorph ⁻¹' (Metric.closedBall (0:W) 1) := rfl
  have h4 : Convex ℝ pL := Convex.linear_preimage (convex_closedBall 0 1) L.toLinearMap
  have h5 : IsCompact pL := by {
    rw [hpL,Homeomorph.isCompact_preimage]
    exact isCompact_closedBall 0 1
  }
  have h6 : (interior pL).Nonempty := by {
    rw [hpL, ← Homeomorph.preimage_interior]
    refine (Function.Surjective.nonempty_preimage ?_).mpr ?_
    exact Homeomorph.surjective L.toHomeomorph
    use 0
    rw [interior_closedBall]
    {simp only [Metric.mem_ball, dist_self, zero_lt_one]}
    {exact Ne.symm (zero_ne_one' ℝ)}
  }
  have e1 : pL ≃ₜ Metric.closedBall (0:W) 1 := by {
    rw [hpL]
    exact L.toHomeomorph.sets hpL
  }
  have h7 := homeo_unit_ball _ h4 h5 h6
  cases h7
  rename_i e2
  apply Nonempty.intro
  exact e2.symm.trans e1
}


lemma unit_cube_homeo_unit_ball {n}
    : Nonempty (Set.Icc (0 : Fin n → ℝ) 1 ≃ₜ Metric.closedBall (0 : Fin n → ℝ) 1 ) := by
  apply homeo_unit_ball _ (convex_Icc 0 1) isCompact_Icc
  have h1 : Set.Icc (0 : Fin n → ℝ) 1 = Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
    ext x; simp [Set.mem_Icc, Pi.le_def]
  rw [h1, interior_pi_set Set.finite_univ]
  exact Set.univ_pi_nonempty_iff.mpr fun _ => by
    rw [interior_Icc]; exact ⟨1/2, by norm_num, by norm_num⟩

lemma homeo_unit_cube_of_convex_compact {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : s.Nonempty)
    : ∃ k, Nonempty (s ≃ₜ Set.Icc (0 : Fin k → ℝ) 1) := by {
  have := hne.coe_sort
  let W := affineSpan ℝ s
  obtain ⟨ps, hps⟩ := hne
  let pss : W := ⟨ps, mem_affineSpan ℝ hps⟩
  let g2 := AffineIsometryEquiv.constVSub ℝ pss
  let g1 : W → V := fun x ↦ x.1
  let s2 := g1 ⁻¹' s
  let s3 := g2.symm ⁻¹' s2
  have h32 : Convex ℝ s3 := by {
    exact hcvx.affine_preimage
      ((affineSpan ℝ s).subtype.comp
      (AffineIsometryEquiv.constVSub ℝ pss).symm.toAffineMap)
  }
  have h34 : (interior s3).Nonempty := by {
    refine (Convex.interior_nonempty_iff_affineSpan_eq_top h32).mpr ?_
    unfold s3
    rw [←AffineIsometryEquiv.coe_toAffineEquiv]
    rw [← AffineSubspace.comap_span]
    rw [affineSpan_coe_preimage_eq_top]
    rfl
  }
  let g3 := g1.comp g2.symm
  have h4 : Topology.IsEmbedding g3 := by {
    apply Topology.IsEmbedding.subtypeVal.comp g2.symm.toHomeomorph.isEmbedding
  }
  have h5 : Set.MapsTo g3 s3 s := by {
    intro w h1
    unfold s3 s2 at h1
    rwa [Set.mem_preimage, Set.mem_preimage] at h1
  }
  have h6 : Function.Surjective (Set.MapsTo.restrict g3 s3 s h5) := by {
    refine (Set.MapsTo.restrict_surjective_iff h5).mpr ?_
    refine Set.SurjOn.comp_right ?_ ?_
    exact AffineIsometryEquiv.surjective g2.symm
    intro v h1
    refine (Set.mem_image g1 (g1 ⁻¹' s) v).mpr ?_
    have h11 : v ∈ affineSpan ℝ s := mem_affineSpan ℝ h1
    use ⟨v, h11⟩
    simp only [Set.mem_preimage]
    apply And.intro h1 rfl
  }
  let e1 := (h4.restrict h5).toHomeomorphOfSurjective h6
  have h31 : IsCompact s3 := by {
    have h51 : _ → IsCompact Set.univ := (Homeomorph.isCompact_image e1).mp
    simp only [Set.image_univ, EquivLike.range_eq_univ] at h51
    apply isCompact_iff_isCompact_univ.mpr
    apply h51 $ isCompact_iff_isCompact_univ.mp hcmpct
  }
  obtain ⟨e2⟩ := homeo_unit_ball s3 h32 h31 h34
  let k := Module.finrank ℝ W.direction
  obtain ⟨e3⟩ := @unit_cube_homeo_unit_ball k
  have h2 : k = Module.finrank ℝ (Fin k → ℝ) := (Module.finrank_fin_fun ℝ).symm
  obtain ⟨e4⟩ := homeo_of_finrank_eq h2
  let e5 := (e1.symm.trans e2).trans (e4.trans e3.symm)
  use k
  exact Nonempty.intro e5
}

end
section





/- Brouwer fixed-point theorem:
Every continuous function mapping a nonempty compact convex set to itself has a fixed point
(the set should be a subset of a finite dimensional vector space).

https://en.wikipedia.org/wiki/Brouwer_fixed-point_theorem
-/


theorem brouwer_fixed_point {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    : ∀ (s : Set V), Convex ℝ s → IsCompact s → Set.Nonempty s →
    ∀ (f : C(s, s)), ∃ x, f x = x := by {
  intro s hcvx hcmpct hne f
  obtain ⟨k, ⟨e⟩ ⟩ := homeo_unit_cube_of_convex_compact s hcvx hcmpct hne
  let g := (toContinuousMap e).comp (f.comp (toContinuousMap e.symm))
  obtain ⟨y, hy⟩ := @fixed_point_unit_cube k g
  use (toContinuousMap e.symm) y
  have h1 : e.symm (e (f (e.symm y))) = e.symm y := congrArg e.symm hy
  rwa [e.symm_apply_apply] at h1
}

/-- Brouwer's fixed-point theorem stated with mathlib's `Function.IsFixedPt` vocabulary. -/
theorem brouwer_fixed_point_isFixedPt {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s : Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : Set.Nonempty s)
    (f : C(s, s)) :
    ∃ x, Function.IsFixedPt f x := by
  simpa [Function.IsFixedPt] using brouwer_fixed_point s hcvx hcmpct hne f

/-- The fixed-point set of a continuous self-map on a Brouwer domain is nonempty. -/
theorem brouwer_fixedPoints_nonempty {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s : Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : Set.Nonempty s)
    (f : C(s, s)) :
    (Function.fixedPoints f).Nonempty := by
  exact brouwer_fixed_point_isFixedPt s hcvx hcmpct hne f

end
end

/- Module RectangleMiranda -/
section
/-! A two-dimensional intermediate value theorem on the coordinate rectangle.
Clipping a step in the negative vector-field direction gives a self-map;
Brouwer's fixed point and the boundary signs force a common zero. -/

namespace OMA.S_mo_128912.Geometry

open Set MeasureTheory Metric TopologicalSpace

theorem rectangular_miranda (lo hi : Plane) (hbox : ∀ i, lo i < hi i)
    (F : Fin 2 → crossingRectangle lo hi → ℝ) (hF : ∀ i, Continuous (F i))
    (hlo : ∀ i (x : crossingRectangle lo hi), (x:Plane) i = lo i → F i x ≤ 0)
    (hhi : ∀ i (x : crossingRectangle lo hi), (x:Plane) i = hi i → 0 ≤ F i x) :
    ∃ x : crossingRectangle lo hi, ∀ i, F i x = 0 := by
  let K := crossingRectangle lo hi
  let coord := fun (x : K) (i : Fin 2) => max (lo i) (min (hi i) ((x.1 i)-F i x))
  have hmem (x : K) : WithLp.toLp 2 (coord x) ∈ K := by
    intro i
    exact ⟨le_max_left _ _,max_le (hbox i).le (min_le_left _ _)⟩
  let g : C(K,K) := ⟨fun x => ⟨WithLp.toLp 2 (coord x),hmem x⟩,by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    exact continuous_const.max (continuous_const.min
      (((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).sub (hF i)))⟩
  have hne : K.Nonempty := ⟨lo,fun i => ⟨le_rfl,(hbox i).le⟩⟩
  obtain ⟨x,hx⟩ := brouwer_fixed_point K (convex_crossingRectangle _ _)
    (isCompact_crossingRectangle _ _) hne g
  refine ⟨x,fun i => ?_⟩
  have hh := congrArg (fun z : K => z.1 i) hx
  change max (lo i) (min (hi i) (x.1 i-F i x)) = x.1 i at hh
  have hs := x.property i
  rcases lt_trichotomy (F i x) 0 with hneg|hzero|hpos
  · exfalso
    have hxhi : x.1 i < hi i := lt_of_le_of_ne hs.2 (fun he => (not_le_of_gt hneg) (hhi i x he))
    have hlt : x.1 i < min (hi i) (x.1 i-F i x) := lt_min hxhi (by linarith)
    linarith [hlt.trans_le (le_max_right (lo i) _)]
  · exact hzero
  · exfalso
    have hxlo : lo i < x.1 i := lt_of_le_of_ne hs.1 (fun he => (not_le_of_gt hpos) (hlo i x he.symm))
    have hlt : min (hi i) (x.1 i-F i x) < x.1 i := (min_le_right _ _).trans_lt (by linarith)
    linarith [max_lt hxlo hlt]

end OMA.S_mo_128912.Geometry
end

/- Module RectangleSeparation -/
section
/-! If disjoint closed sets contain the two vertical faces of a rectangle,
and their complement is contained in an open phase, that phase has a
bottom-to-top path. The argument only uses a two-dimensional fixed point. -/

namespace OMA.S_mo_128912.Geometry

open Set Metric TopologicalSpace Filter

private noncomputable def gate {X : Type*} [MetricSpace X] (U : Set X) (x : X) : ℝ := by
  classical
  exact if Uᶜ.Nonempty then infDist x Uᶜ else 1

private theorem gate_cont {X : Type*} [MetricSpace X] (U : Set X) : Continuous (gate U) := by
  classical
  change Continuous (fun x => gate U x)
  by_cases h : Uᶜ.Nonempty
  · simpa [gate,h] using continuous_infDist_pt Uᶜ
  · simpa [gate,h] using (continuous_const : Continuous (fun _ : X => (1:ℝ)))

private theorem gate_pos {X : Type*} [MetricSpace X] {U : Set X} (hu : IsOpen U)
    {x : X} (hx : x ∈ U) : 0 < gate U x := by
  classical
  by_cases h : Uᶜ.Nonempty
  · simpa [gate,h] using (hu.isClosed_compl.notMem_iff_infDist_pos h).1 (not_not_intro hx)
  · simp [gate,h]

private theorem gate_zero {X : Type*} [MetricSpace X] {U : Set X} {x : X} (hx : x ∉ U) :
    gate U x = 0 := by
  classical
  have h : Uᶜ.Nonempty := ⟨x,hx⟩
  simp [gate,h,infDist_zero_of_mem (show x ∈ Uᶜ from hx)]

private theorem gate_nonneg {X : Type*} [MetricSpace X] (U : Set X) (x : X) : 0 ≤ gate U x := by
  classical
  unfold gate
  split <;> first | exact infDist_nonneg | norm_num

theorem vertical_path_of_partition (lo hi : Plane) (hb : ∀ i, lo i < hi i)
    (A B V : Set (crossingRectangle lo hi))
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) (hV : IsOpen V)
    (cover : ∀ x, x ∈ A ∨ x ∈ B ∨ x ∈ V)
    (left : ∀ x : crossingRectangle lo hi, x.1 0 = lo 0 → x ∈ A)
    (right : ∀ x : crossingRectangle lo hi, x.1 0 = hi 0 → x ∈ B) :
    ∃ u v : crossingRectangle lo hi, u.1 1 = lo 1 ∧ v.1 1 = hi 1 ∧ JoinedIn V u v := by
  classical
  let K := crossingRectangle lo hi
  let : LocallyPathConnectedSpace K := (convex_crossingRectangle lo hi).locallyPathConnectedSpace
  let bot : Set K := {x | ∃ y : K, y.1 1 = lo 1 ∧ JoinedIn V y x}
  let rest : Set K := V \ bot
  have hbot : IsOpen bot := by
    apply isOpen_iff_mem_nhds.2
    rintro x ⟨y,hy,hxy⟩
    exact Filter.mem_of_superset ((hV.pathComponentIn x).mem_nhds (mem_pathComponentIn_self hxy.target_mem))
      (fun z (hz : JoinedIn V x z) => ⟨y,hy,hxy.trans hz⟩)
  have hrest : IsOpen rest := by
    apply isOpen_iff_mem_nhds.2
    rintro x ⟨hx,hnot⟩
    apply Filter.mem_of_superset ((hV.pathComponentIn x).mem_nhds (mem_pathComponentIn_self hx))
    intro z (hz : JoinedIn V x z)
    refine ⟨hz.target_mem,?_⟩
    rintro ⟨y,hy,hyz⟩
    exact hnot ⟨y,hy,hyz.trans hz.symm⟩
  by_contra hn
  let f := fun x : K => gate Aᶜ x - gate Bᶜ x
  let g := fun x : K => gate rest x - gate bot x
  let F : Fin 2 → K → ℝ := ![f,g]
  have hF : ∀ i, Continuous (F i) := by
    intro i
    fin_cases i
    · exact (gate_cont _).sub (gate_cont _)
    · exact (gate_cont _).sub (gate_cont _)
  have hlo : ∀ i (x : K), x.1 i = lo i → F i x ≤ 0 := by
    intro i x he
    fin_cases i
    · change gate Aᶜ x - gate Bᶜ x ≤ 0
      rw [gate_zero (not_not_intro (left x he))]
      linarith only [gate_nonneg Bᶜ x]
    · change gate rest x - gate bot x ≤ 0
      have hx : x ∉ rest := by
        intro hr
        exact hr.2 ⟨x,he,JoinedIn.refl hr.1⟩
      rw [gate_zero hx]
      linarith only [gate_nonneg bot x]
  have hhi : ∀ i (x : K), x.1 i = hi i → 0 ≤ F i x := by
    intro i x he
    fin_cases i
    · change 0 ≤ gate Aᶜ x - gate Bᶜ x
      rw [gate_zero (U := Bᶜ) (not_not_intro (right x he))]
      linarith only [gate_nonneg Aᶜ x]
    · change 0 ≤ gate rest x - gate bot x
      have hx : x ∉ bot := by
        rintro ⟨y,hy,hyx⟩
        exact hn ⟨y,x,hy,he,hyx⟩
      rw [gate_zero hx]
      linarith only [gate_nonneg rest x]
  obtain ⟨x,hx⟩ := rectangular_miranda lo hi hb F hF hlo hhi
  have hx0 : gate Aᶜ x - gate Bᶜ x = 0 := hx 0
  have hx1 : gate rest x - gate bot x = 0 := hx 1
  rcases cover x with ha | hb' | hv
  · rw [gate_zero (not_not_intro ha)] at hx0
    have h := gate_pos hB.isOpen_compl (show x ∈ Bᶜ from disjoint_left.1 hAB ha)
    linarith
  · rw [gate_zero (U := Bᶜ) (not_not_intro hb')] at hx0
    have h := gate_pos hA.isOpen_compl (show x ∈ Aᶜ from disjoint_left.1 hAB.symm hb')
    linarith
  · by_cases hm : x ∈ bot
    · rw [gate_zero (show x ∉ rest from fun hr => hr.2 hm)] at hx1
      linarith [gate_pos hbot hm]
    · rw [gate_zero hm] at hx1
      linarith [gate_pos hrest (show x ∈ rest from ⟨hv,hm⟩)]

end OMA.S_mo_128912.Geometry
end

/- Module BooleanCrossingDual -/
section
/-! Exact rectangle duality for the fixed-radius Poisson Boolean model. A
closed occupied horizontal crossing and an open vacant vertical crossing
are complementary, including contacts on the faces. -/

namespace OMA.S_mo_128912.Geometry

open Set Metric MeasureTheory TopologicalSpace

set_option maxHeartbeats 600000 in
theorem vacant_cross_of_no_closed_cross (ω : Sample) (lo hi : Plane)
    (hw : ∀ i, lo i < hi i) (hn : ¬rectCross (closedOccupied (sites ω)) lo hi 0) :
    rectCross (closedOccupied (sites ω))ᶜ lo hi 1 := by
  classical
  let K := crossingRectangle lo hi
  let O := closedOccupied (sites ω)
  obtain ⟨N,hN⟩ := (isCompact_crossingRectangle lo hi).isBounded.subset_closedBall 0
  let T := sites ω ∩ closedBall (0:Plane) (N+1)
  have hfin : T.Finite := finite_sites_inter_closedBall_zero ω (N+1)
  let := hfin.fintype
  let D := fun w : T => {x : K | x.1 ∈ closedBall (w:Plane) (1/2)}
  have hD (w : T) : IsClosed (D w) := isClosed_closedBall.preimage continuous_subtype_val
  have coverO (x : K) : x.1 ∈ O ↔ ∃ w : T, x ∈ D w := by
    constructor
    · intro hx
      obtain ⟨w,hxw⟩ := mem_iUnion.mp hx
      have hd : dist x.1 (w:Plane) ≤ 1/2 := hxw
      have hdist : dist x.1 0 ≤ N := hN x.property
      have wh : (w:Plane) ∈ T := ⟨w.property,by
        change dist (w:Plane) 0 ≤ N+1
        linarith [dist_triangle (w:Plane) x.1 0, dist_comm (w:Plane) x.1]⟩
      exact ⟨⟨w,wh⟩,hxw⟩
    · rintro ⟨w,hw'⟩
      exact mem_iUnion.mpr ⟨⟨w,w.property.1⟩,hw'⟩
  let V := {x : K | x.1 ∉ O}
  have hV : IsOpen V := by
    have he : V = (⋃ w : T,D w)ᶜ := by
      ext x
      change (¬x.1 ∈ O) ↔ ¬x ∈ ⋃ w : T, D w
      exact not_congr ((coverO x).trans mem_iUnion.symm)
    rw [he]
    exact (isClosed_iUnion_of_finite hD).isOpen_compl
  let reach := fun x : K => ∃ a : Plane, a 0 = lo 0 ∧ JoinedIn (O ∩ K) a x.1
  let mark := fun w : T => ∃ x : K, x ∈ D w ∧ reach x
  have spread (w : T) (h : mark w) (x : K) (hx : x ∈ D w) : reach x := by
    obtain ⟨y,hy,a,ha,hr⟩ := h
    refine ⟨a,ha,hr.trans ?_⟩
    have hconv := (convex_crossingRectangle lo hi).inter (convex_closedBall (w:Plane) (1/2))
    have hj := JoinedIn.of_segment_subset (hconv.segment_subset
      (show y.1 ∈ K ∩ closedBall (w:Plane) (1/2) from ⟨y.property,hy⟩)
      (show x.1 ∈ K ∩ closedBall (w:Plane) (1/2) from ⟨x.property,hx⟩))
    apply hj.mono
    exact fun z hz => ⟨mem_iUnion.mpr ⟨⟨w,w.property.1⟩,hz.2⟩,hz.1⟩
  let A0 := ⋃ w : {z : T // mark z}, D w.val
  let B0 := ⋃ w : {z : T // ¬mark z}, D w.val
  let L := {x : K | x.1 0 = lo 0}
  let R := {x : K | x.1 0 = hi 0}
  have hL : IsClosed L := isClosed_eq ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp
    continuous_subtype_val) continuous_const
  have hR : IsClosed R := isClosed_eq ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp
    continuous_subtype_val) continuous_const
  have hA : IsClosed (A0 ∪ L) := (isClosed_iUnion_of_finite (fun w : {z : T // mark z} => hD w.val)).union hL
  have hB : IsClosed (B0 ∪ R) := (isClosed_iUnion_of_finite (fun w : {z : T // ¬mark z} => hD w.val)).union hR
  have reachA {x : K} (hx : x ∈ A0) : reach x := by
    obtain ⟨w,hw'⟩ := mem_iUnion.mp hx
    exact spread w.val w.property x hw'
  have notB {x : K} (hx : reach x) : x ∉ B0 := by
    intro hh
    obtain ⟨w,hw'⟩ := mem_iUnion.mp hh
    exact w.property ⟨x,hw',hx⟩
  have notR {x : K} (hx : reach x) (hxR : x ∈ R) : False := by
    obtain ⟨a,ha,γ,hγ⟩ := hx
    exact hn ⟨a,x.1,ha,hxR,γ,fun _ ⟨t,ht⟩ => ht ▸ hγ t⟩
  have hab : Disjoint (A0 ∪ L) (B0 ∪ R) := by
    apply disjoint_left.2
    intro x hx hy
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact notB (reachA hx) hy
    · exact notR (reachA hx) hy
    · obtain ⟨w,hw'⟩ := mem_iUnion.mp hy
      have hxo := (coverO x).2 ⟨w.val,hw'⟩
      exact w.property ⟨x,hw',x.1,hx,JoinedIn.refl ⟨hxo,x.property⟩⟩
    · exact (hw 0).ne (hx.symm.trans hy)
  have hcov (x : K) : x ∈ A0 ∪ L ∨ x ∈ B0 ∪ R ∨ x ∈ V := by
    by_cases hx : x.1 ∈ O
    · obtain ⟨w,hw'⟩ := (coverO x).1 hx
      by_cases hm : mark w
      · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨w,hm⟩,hw'⟩))
      · exact Or.inr (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨w,hm⟩,hw'⟩)))
    · exact Or.inr (Or.inr hx)
  obtain ⟨u,v,hu,hv,γ,hγ⟩ := vertical_path_of_partition lo hi hw (A0 ∪ L) (B0 ∪ R) V
    hA hB hab hV hcov (fun _ h => Or.inr h) (fun _ h => Or.inr h)
  refine ⟨u.1,v.1,hu,hv,γ.map continuous_subtype_val,?_⟩
  rintro z ⟨t,rfl⟩
  exact ⟨hγ t,(γ t).property⟩

theorem closed_vacant_duality (ω : Sample) (lo hi : Plane) (hw : ∀ i, lo i < hi i) :
    ¬rectCross (closedOccupied (sites ω)) lo hi 0 ↔ rectCross (closedOccupied (sites ω))ᶜ lo hi 1 := by
  refine ⟨vacant_cross_of_no_closed_cross ω lo hi hw,?_⟩
  intro hv ho
  obtain ⟨x,hx,_⟩ := rectCross_intersect hw ho hv
  exact hx.2 hx.1

end OMA.S_mo_128912.Geometry
end

/- Module DualProbabilities -/
section
/-! Probability of planar closed/vacant dual crossings in the actual homogeneous process. -/
namespace OMA.S_mo_128912.Geometry

open Set MeasureTheory
open scoped NNReal ENNReal

theorem axis_probability_dual (lam : ℝ≥0) {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (processLaw lam).real {ω | axisCross (closedOccupied (sites ω)) 0 0 a 0 b} +
    (processLaw lam).real {ω | axisCross (closedOccupied (sites ω))ᶜ 0 0 b 0 a} = 1 := by
  let A := {ω : Sample | axisCross (closedOccupied (sites ω)) 0 0 a 0 b}
  let V := fun (S : Set Plane) => (closedOccupied S)ᶜ
  have he : Aᶜ = {ω : Sample | axisCross (V (sites ω)) 1 0 b 0 a} := by
    ext ω
    change (¬rectCross (closedOccupied (sites ω)) (axisCorner 0 0 0) (axisCorner 0 a b) 0) ↔ _
    have hd := closed_vacant_duality ω (axisCorner 0 0 0) (axisCorner 0 a b) (by
      intro j; fin_cases j <;> simp [ha,hb])
    change _ ↔ rectCross (closedOccupied (sites ω))ᶜ (axisCorner 1 0 0) (axisCorner 1 b a) 1
    rw [axisCorner_swap (show (0:Fin 2) ≠ 1 by decide) b a,
      axisCorner_swap (show (0:Fin 2) ≠ 1 by decide) 0 0]
    exact hd
  have same := measure_axisCross_shift lam V measurable_rectCross_vacant rigid_vacant 1 0 0 b a
  simp only [zero_add] at same
  have H : (processLaw lam).real Aᶜ = (processLaw lam).real {ω | axisCross (V (sites ω)) 0 0 b 0 a} := by
    rw [he]; exact congrArg ENNReal.toReal same
  have hm : MeasurableSet A := measurable_rectCross_closedOccupied _ _ _
  change (processLaw lam).real A + (processLaw lam).real {ω | axisCross (V (sites ω)) 0 0 b 0 a} = 1
  rw [← H,measureReal_compl hm,probReal_univ]
  ring

end OMA.S_mo_128912.Geometry
end

/- Module JointSiteLaw -/
section
namespace OMA.S_mo_128912.Geometry
open Set MeasureTheory ProbabilityTheory Mecke
open scoped ENNReal NNReal

private instance (lam : ℝ≥0) : IsProbabilityMeasure (cellLaw lam) := by unfold cellLaw; infer_instance

theorem pair_marks_preserving (lam : ℝ≥0) {i j : SiteIndex} (hij : i ≠ j) :
    MeasurePreserving (fun ω : Sample => ((ω i.1).2 i.2,(ω j.1).2 j.2)) (processLaw lam) (Mecke.markLaw.prod Mecke.markLaw) := by
  obtain ⟨z,k⟩ := i
  obtain ⟨w,n⟩ := j
  by_cases hzw : z = w
  · subst w
    have hkn : k ≠ n := by intro H; apply hij; cases H; rfl
    have he : MeasurePreserving (fun m : ℕ → Mark => (m k,m n)) sequenceLaw (Mecke.markLaw.prod Mecke.markLaw) :=
      ⟨(measurable_pi_apply k).prodMk (measurable_pi_apply n),Measure.infinitePi_map_eval_prod hkn⟩
    exact he.comp ((measurePreserving_snd (μ := poissonMeasure lam) (ν := sequenceLaw)).comp
      (measurePreserving_eval_infinitePi (fun _ : Cell => cellLaw lam) z))
  · have he : MeasurePreserving (fun ω : Sample => (ω z,ω w)) (processLaw lam) ((cellLaw lam).prod (cellLaw lam)) :=
      ⟨(measurable_pi_apply z).prodMk (measurable_pi_apply w),Measure.infinitePi_map_eval_prod hzw⟩
    have hm (l : ℕ) : MeasurePreserving (fun a : CellSample => a.2 l) (cellLaw lam) Mecke.markLaw :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => Mecke.markLaw) l).comp
        (measurePreserving_snd (μ := poissonMeasure lam) (ν := sequenceLaw))
    exact ((hm k).prod (hm n)).comp he

theorem pair_sites_preserving (lam : ℝ≥0) {i j : SiteIndex} (hij : i ≠ j) :
    MeasurePreserving (fun ω : Sample => (siteAt i ω,siteAt j ω)) (processLaw lam)
      ((volume.restrict (cellSquare i.1)).prod (volume.restrict (cellSquare j.1))) :=
  ((position_preserving_area i.1).prod (position_preserving_area j.1)).comp (pair_marks_preserving lam hij)

theorem pair_sites_quasiMeasurePreserving (lam : ℝ≥0) {i j : SiteIndex} (hij : i ≠ j) :
    Measure.QuasiMeasurePreserving (fun ω : Sample => (siteAt i ω,siteAt j ω)) (processLaw lam)
      (volume : Measure (Plane × Plane)) := by
  refine ⟨(pair_sites_preserving lam hij).measurable,?_⟩
  rw [(pair_sites_preserving lam hij).map_eq]
  exact Measure.absolutelyContinuous_restrict.prod Measure.absolutelyContinuous_restrict

end OMA.S_mo_128912.Geometry
end

/- Module ConvexContact -/
section
namespace OMA.S_mo_128912.Geometry

open Set Metric MeasureTheory
open scoped NNReal ENNReal

/-- The exception to replacing closed by strict contact with a convex window
is carried by a Lebesgue-null frontier in the space of grain centres. -/
theorem ae_strict_contact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] {D : Set E} (hc : Convex ℝ D) {r : ℝ} (hr : 0<r) :
    ∀ᵐ x ∂μ, (∃ z ∈ D, dist x z ≤ r) → ∃ z ∈ D, dist x z < r := by
  have hnull := (hc.thickening r).addHaar_frontier μ
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx
  rintro ⟨z,hz,hd⟩
  have hb : x ∈ closure (ball z r) := by rwa [closure_ball z hr.ne']
  have hcl := (closure_mono (ball_subset_thickening hz r)) hb
  apply mem_thickening_iff.mp
  by_contra hn
  apply hx
  exact ⟨hcl,by simpa [isOpen_thickening.interior_eq] using hn⟩

theorem ae_pair_strict_contact {D : Set Plane} (hD : Convex ℝ D) :
    ∀ᵐ p : Plane × Plane ∂volume,
      (∃ z ∈ D, dist z p.1 ≤ 1/2 ∧ dist z p.2 ≤ 1/2) →
      ∃ z ∈ D, dist z p.1 < 1/2 ∧ dist z p.2 < 1/2 := by
  let e : Plane →ₗ[ℝ] Plane × Plane := LinearMap.id.prod LinearMap.id
  have hc : Convex ℝ (e '' D) := hD.linear_image e
  filter_upwards [ae_strict_contact ((volume : Measure Plane).prod volume) hc (by norm_num : (0:ℝ)<1/2)]
    with p hp
  rintro ⟨z,hz,h1,h2⟩
  have hm : dist p (e z) ≤ 1/2 := by
    change max (dist p.1 z) (dist p.2 z) ≤ 1/2
    rw [dist_comm p.1 z,dist_comm p.2 z]
    exact max_le h1 h2
  obtain ⟨w,⟨u,hu,rfl⟩,hw⟩ := hp ⟨e z,⟨z,hz,rfl⟩,hm⟩
  change max (dist p.1 u) (dist p.2 u) < 1/2 at hw
  rw [dist_comm p.1 u,dist_comm p.2 u] at hw
  exact ⟨u,hu,max_lt_iff.mp hw⟩

end OMA.S_mo_128912.Geometry
end

/- Module SampleContact -/
section
namespace OMA.S_mo_128912.Geometry

open Set MeasureTheory Metric ProbabilityTheory
open scoped NNReal ENNReal

private theorem site_quasi (lam : ℝ≥0) (i : SiteIndex) :
    Measure.QuasiMeasurePreserving (siteAt i) (processLaw lam) volume := by
  let _ : IsProbabilityMeasure (cellLaw lam) := by unfold cellLaw; infer_instance
  have hc : MeasurePreserving (fun ω : Sample => ω i.1) (processLaw lam) (cellLaw lam) :=
    measurePreserving_eval_infinitePi _ _
  have hm : MeasurePreserving (Prod.snd : CellSample → (ℕ → Mark)) (cellLaw lam) Mecke.sequenceLaw :=
    measurePreserving_snd
  have he : MeasurePreserving (fun f : ℕ → Mark => f i.2) Mecke.sequenceLaw Mecke.markLaw :=
    measurePreserving_eval_infinitePi _ _
  have hp : MeasurePreserving (siteAt i) (processLaw lam) (volume.restrict (Mecke.cellSquare i.1)) :=
    ((Mecke.position_preserving_area i.1).comp he).comp (hm.comp hc)
  exact ⟨hp.measurable,hp.map_eq ▸ Measure.absolutelyContinuous_restrict⟩

theorem strict_grain_contacts (lam : ℝ≥0) {D : Set Plane} (hD : Convex ℝ D) :
    ∀ᵐ ω ∂processLaw lam, ∀ u ∈ sites ω, ∀ v ∈ sites ω,
      (∃ z ∈ D, dist z u ≤ 1/2 ∧ dist z v ≤ 1/2) →
      ∃ z ∈ D, dist z u < 1/2 ∧ dist z v < 1/2 := by
  have one (i : SiteIndex) := (site_quasi lam i).ae (ae_strict_contact (volume : Measure Plane) hD
    (by norm_num : (0:ℝ)<1/2))
  have pair (i j : SiteIndex) : ∀ᵐ ω ∂processLaw lam,
      (∃ z ∈ D, dist z (siteAt i ω) ≤ 1/2 ∧ dist z (siteAt j ω) ≤ 1/2) →
      ∃ z ∈ D, dist z (siteAt i ω) < 1/2 ∧ dist z (siteAt j ω) < 1/2 := by
    by_cases h : i=j
    · subst j
      filter_upwards [one i] with ω hω
      rintro ⟨z,hz,hz1,_⟩
      obtain ⟨y,hy,hy1⟩ := hω ⟨z,hz,by simpa only [dist_comm (siteAt i ω) z] using hz1⟩
      rw [dist_comm] at hy1
      exact ⟨y,hy,hy1,hy1⟩
    · exact (pair_sites_quasiMeasurePreserving lam h).ae (ae_pair_strict_contact hD)
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (pair i))] with ω hw
  rintro u hu v hv
  obtain ⟨i,_,rfl⟩ := (mem_site_iff ω u).mp hu
  obtain ⟨j,_,rfl⟩ := (mem_site_iff ω v).mp hv
  exact hw i j

end OMA.S_mo_128912.Geometry
end

/- Module OpenClosedJoin -/
section
namespace OMA.S_mo_128912.Geometry

open Set MeasureTheory Metric OMA.S_mo_128912.Sprinkling.KST
open scoped NNReal ENNReal

private def strictFor (S D : Set Plane) := ∀ u ∈ S, ∀ v ∈ S,
  (∃ z ∈ D, dist z u ≤ 1/2 ∧ dist z v ≤ 1/2) → ∃ z ∈ D, dist z u < 1/2 ∧ dist z v < 1/2

theorem open_join_of_strict_contacts (ω : Sample) {K L R : Set Plane} (hc : IsCompact K)
    (hK : Convex ℝ K) (gK : strictFor (sites ω) K)
    (gL : strictFor (sites ω) (K ∩ L)) (gR : strictFor (sites ω) (K ∩ R))
    (h : joins (closedOccupied (sites ω)) K L R) :
    joins (openOccupied (sites ω)) K L R := by
  let S := sites ω
  let O := openOccupied S ∩ K
  obtain ⟨a,ha,b,hb,H⟩ := h
  obtain ⟨u,hu,v,hv,hau,hbv,chain⟩ := closed_join_grain_chain ω hc H
  obtain ⟨x,hx,hxu,_⟩ := gL u hu u hu ⟨a,⟨H.source_mem.2,ha⟩,hau,hau⟩
  obtain ⟨y,hy,hyv,_⟩ := gR v hv v hv ⟨b,⟨H.target_mem.2,hb⟩,hbv,hbv⟩
  have within (w : Plane) (hw : w ∈ S) {a b : Plane} (ha : a ∈ K ∩ ball w (1/2))
      (hb : b ∈ K ∩ ball w (1/2)) : JoinedIn O a b := by
    apply (JoinedIn.of_segment_subset ((hK.inter (convex_ball w (1/2))).segment_subset ha hb)).mono
    exact fun z hz => ⟨mem_iUnion.mpr ⟨⟨w,hw⟩,hz.2⟩,hz.1⟩
  have conn (v : Plane) (h : Relation.ReflTransGen
      (fun a b : Plane => a ∈ S ∧ b ∈ S ∧ ∃ t ∈ K, dist t a ≤ 1/2 ∧ dist t b ≤ 1/2) u v) :
      ∀ z ∈ K, dist z v < 1/2 → JoinedIn O x z := by
    induction h with
    | refl => exact fun z hz hz' => within u hu ⟨hx.1,hxu⟩ ⟨hz,hz'⟩
    | @tail a b _ edge ih =>
      rintro z hz hz'
      obtain ⟨ha,hb,ht⟩ := edge
      obtain ⟨t,ht,hta,htb⟩ := gK a ha b hb ht
      exact (ih t ht hta).trans (within b hb ⟨ht,htb⟩ ⟨hz,hz'⟩)
  exact ⟨x,hx.2,y,hy.2,conn v chain y hy.1 hyv⟩

theorem ae_open_join_of_closed {K L R : Set Plane} (lam : ℝ≥0) (hc : IsCompact K) (hK : Convex ℝ K)
    (hL : Convex ℝ L) (hR : Convex ℝ R) :
    ∀ᵐ ω ∂processLaw lam, joins (closedOccupied (sites ω)) K L R → joins (openOccupied (sites ω)) K L R := by
  filter_upwards [strict_grain_contacts lam hK,strict_grain_contacts lam (hK.inter hL),
    strict_grain_contacts lam (hK.inter hR)] with ω hk hl hr
  exact open_join_of_strict_contacts ω hc hK hk hl hr

theorem ae_open_join_iff_closed {K L R : Set Plane} (lam : ℝ≥0) (hc : IsCompact K) (hK : Convex ℝ K)
    (hL : Convex ℝ L) (hR : Convex ℝ R) :
    ∀ᵐ ω ∂processLaw lam, joins (openOccupied (sites ω)) K L R ↔ joins (closedOccupied (sites ω)) K L R := by
  filter_upwards [ae_open_join_of_closed lam hc hK hL hR] with ω h
  refine ⟨?_,h⟩
  rintro ⟨x,hx,y,hy,j⟩
  refine ⟨x,hx,y,hy,j.mono ?_⟩
  intro a ha
  obtain ⟨w,hw⟩ := mem_iUnion.mp ha.1
  exact ⟨mem_iUnion.mpr ⟨w,ball_subset_closedBall hw⟩,ha.2⟩

end OMA.S_mo_128912.Geometry
end

/- Module CrossScale -/
section
namespace OMA.S_mo_128912.Sprinkling.KST

open Set MeasureTheory Metric OMA.S_mo_128912.Geometry
open scoped NNReal ENNReal

def centeredCross (a b : ℝ) (O : Set Plane) : Prop := axisCross O 0 (-a) a (-b) b
def anchoredCross (a b : ℝ) (O : Set Plane) : Prop := axisCross O 0 0 a 0 b

theorem centered_eq_anchored (l : ℝ≥0) (b : Bool) (x y : ℝ) :
    prob l b (centeredCross x y) = prob l b (anchoredCross (2*x) (2*y)) := by
  have hs := measure_axisCross_shift l (phase b) (measurableSet_phase_rect b) (phase_rigid b) 0 (-x) (-y) (2*x) (2*y)
  rw [show -x+2*x=x by ring,show -y+2*y=y by ring] at hs
  exact congrArg ENNReal.toReal hs

private theorem rect_eq_joins (O : Set Plane) (lo hi : Plane) (i : Fin 2) :
    rectCross O lo hi i ↔ joins O (crossingRectangle lo hi) {x | x i=lo i} {x | x i=hi i} := by
  constructor
  · rintro ⟨a,b,ha,hb,γ,hγ⟩
    exact ⟨a,ha,b,hb,γ,fun t => hγ (mem_range_self t)⟩
  · rintro ⟨a,ha,b,hb,γ,hγ⟩
    exact ⟨a,b,ha,hb,γ,fun _ ⟨s,hs⟩ => hs ▸ hγ s⟩

theorem ae_rectCross_iff_closed (lam : ℝ≥0) (lo hi : Plane) (i : Fin 2) :
    ∀ᵐ ω ∂processLaw lam, rectCross (openOccupied (sites ω)) lo hi i ↔
      rectCross (closedOccupied (sites ω)) lo hi i := by
  let e : Plane →ₗ[ℝ] ℝ := { toFun := fun x => x i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have cv (t : ℝ) : Convex ℝ {x : Plane | x i=t} := (convex_singleton t).linear_preimage e
  simpa only [rect_eq_joins] using ae_open_join_iff_closed lam (isCompact_crossingRectangle lo hi)
    (convex_crossingRectangle lo hi) (cv (lo i)) (cv (hi i))

theorem color_anchor_duality (lam : ℝ≥0) (b : Bool) {a h : ℝ} (ha : 0<a) (hh : 0<h) :
    prob lam b (anchoredCross a h) + prob lam (!b) (anchoredCross h a) = 1 := by
  have eq (x y : ℝ) : (processLaw lam).real {ω | axisCross (openOccupied (sites ω)) 0 0 x 0 y} =
      (processLaw lam).real {ω | axisCross (closedOccupied (sites ω)) 0 0 x 0 y} := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [ae_rectCross_iff_closed lam (axisCorner 0 0 0) (axisCorner 0 x y) 0] with ω h
    exact propext h
  cases b
  · change _ + (processLaw lam).real {ω | axisCross (openOccupied (sites ω)) 0 0 h 0 a} = 1
    rw [eq,add_comm]
    exact axis_probability_dual lam hh ha
  · change (processLaw lam).real {ω | axisCross (openOccupied (sites ω)) 0 0 a 0 h} + _ = 1
    rw [eq]
    exact axis_probability_dual lam ha hh

theorem color_centered_duality (lam : ℝ≥0) (b : Bool) {a h : ℝ} (ha : 0<a) (hh : 0<h) :
    prob lam b (centeredCross a h) + prob lam (!b) (centeredCross h a) = 1 := by
  rw [centered_eq_anchored,centered_eq_anchored]
  exact color_anchor_duality lam b (by positivity) (by positivity)

theorem nearby_dyadic (r : ℝ) (hr : 2 ≤ r) :
    ∃ n : ℕ, 2*(4:ℝ)^n ≤ r ∧ r < 8*(4:ℝ)^n := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (r/2) (by norm_num : (1:ℝ)<4)
  have h : ∃ k : ℕ, r < 2*(4:ℝ)^k := ⟨k,by linarith⟩
  cases he : Nat.find h with
  | zero =>
    have hh := Nat.find_spec h
    rw [he] at hh
    norm_num at hh
    linarith
  | succ n =>
    have h1 := Nat.find_spec h
    rw [he,pow_succ] at h1
    have h2 := Nat.find_min h (show n < Nat.find h by rw [he]; omega)
    exact ⟨n,le_of_not_gt h2,by linarith⟩

theorem hard_two_of_dyadic_eight (lam : ℝ≥0) (b : Bool) {c : ℝ}
    (h : ∀ n : ℕ, c ≤ prob lam b (centeredCross (8*(4:ℝ)^n) ((4:ℝ)^n)))
    {r : ℝ} (hr : 2≤r) : c ≤ prob lam b (anchoredCross (2*r) r) := by
  obtain ⟨n,hlo,hhi⟩ := nearby_dyadic r hr
  have hp := h n
  rw [centered_eq_anchored] at hp
  refine hp.trans (prob_mono lam b ?_)
  intro O hO
  have hshort := axisCross_shorten hO (l' := 0) (r' := 2*r) le_rfl (by linarith) (by linarith)
  exact axisCross_widen hshort le_rfl hlo

end OMA.S_mo_128912.Sprinkling.KST
end

/- Module KSTArchGrid -/
section
/-! A finite row of translated bottom arches blocks every transverse
crossing of the opposite phase in the long reference rectangle. -/
namespace OMA.S_mo_128912.Sprinkling.KST
open OMA.S_mo_128912.Geometry Set Metric MeasureTheory ProbabilityTheory Bornology
open scoped NNReal ENNReal

private noncomputable def gridCenter (m : ℝ) (j : Fin 193) := -8*m+(j.val:ℝ)*(m/12)

private lemma grid_covers {m x : ℝ} (hm : 0 < m) (hx : -(8*m)≤x ∧ x≤8*m) :
    ∃ j : Fin 193, gridCenter m j-m/12 < x ∧ x < gridCenter m j+m/12 := by
  let d := m/12
  have hd : 0<d := by dsimp [d]; linarith
  let q := (x+8*m)/d
  have hq : 0≤q := div_nonneg (by linarith [hx.1]) hd.le
  have hq' : q ≤ (192:ℕ) := (div_le_iff₀ hd).mpr (by dsimp [d]; norm_num; linarith [hx.2])
  let n := ⌊q⌋₊
  have hn : n < 193 := Nat.lt_succ_iff.mpr (Nat.floor_le_of_le hq')
  have hlow := (le_div_iff₀ hd).mp (show (n:ℝ)≤(x+8*m)/d from Nat.floor_le hq)
  have hupp := (div_lt_iff₀ hd).mp (show (x+8*m)/d < (n:ℝ)+1 from Nat.lt_floor_add_one _)
  refine ⟨⟨n,hn⟩,?_,?_⟩ <;> dsimp [gridCenter] <;> dsimp only [d] at hlow hupp <;> linarith

private lemma shifted_arch {m t : ℝ} {O : Set Plane} (hm : 0 < m) (ht : -(8*m) ≤ t ∧ t ≤ 8*m)
    (h : placed (translation t 0) (bottomArch (1/12) m) O) :
    ∃ a b : Plane, a 1 = -m ∧ b 1 = -m ∧ a 0 ≤ t-m/12 ∧ t+m/12 ≤ b 0 ∧
      ∃ γ : Path a b, range γ ⊆ O ∩ rect (-(10*m)) (10*m) (-m) m := by
  obtain ⟨a,ha,b,hb,γ,hγ⟩ := placed_joins h
  have ha0 : a 0 ≤ -((1/12)*m) := ha.2
  have hb0 : (1/12)*m ≤ b 0 := hb.2
  refine ⟨_,_,?_,?_,?_,?_,γ,?_⟩
  · change a 1+0 = -m; simpa using ha.1
  · change b 1+0 = -m; simpa using hb.1
  · change a 0+t ≤ t-m/12; linarith
  · change t+m/12 ≤ b 0+t; linarith
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := (hγ hz).2
    refine ⟨(hγ hz).1,mem_rect.mpr ?_⟩
    change (-(10*m) ≤ x 0+t ∧ x 0+t ≤ 10*m) ∧ -m ≤ x 1+0 ∧ x 1+0 ≤ m
    obtain ⟨hx',hy⟩ := mem_box_bounds.mp hx
    exact ⟨⟨by linarith [hx'.1,ht.1],by linarith [hx'.2,ht.2]⟩,by simpa using hy⟩

private lemma opposite_disjoint (b : Bool) (S : Set Plane) : Disjoint (phase b S) (phase (!b) S) := by
  have h : openOccupied S ⊆ closedOccupied S := by
    intro z hz
    obtain ⟨w,hw⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨w,ball_subset_closedBall hw⟩
  cases b
  · exact (Set.disjoint_compl_right_iff_subset.mpr h).symm
  · exact Set.disjoint_compl_right_iff_subset.mpr h

theorem grid_excludes_vertical {m : ℝ} (hm : 0 < m) {O V : Set Plane} (hdis : Disjoint O V)
    (hg : ∀ j : Fin 193, placed (translation (gridCenter m j) 0) (bottomArch (1/12) m) O) :
    ¬ axisCross V 1 (-m) m (-(8*m)) (8*m) := by
  rintro ⟨a,b,ha,hb,γ,hγ⟩
  have hbox {z : Plane} (hz : z∈range γ) : z ∈ rect (-(8*m)) (8*m) (-m) m := by
    have hh := (hγ hz).2
    exact mem_rect.mpr ⟨by simpa using hh 0,by simpa using hh 1⟩
  obtain ⟨j,hj1,hj2⟩ := grid_covers hm (mem_rect.mp (hbox γ.source_mem_range)).1
  have hj : (j.val:ℝ) ≤ 192 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hJ : -(8*m) ≤ gridCenter m j ∧ gridCenter m j ≤ 8*m := by
    dsimp [gridCenter]
    constructor
    · linarith [mul_nonneg (Nat.cast_nonneg j.val : (0:ℝ) ≤ (j.val:ℝ)) (by linarith : 0 ≤ m/12)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hj) hm.le]
  obtain ⟨u,v,hu,hv,hu0,hv0,H,hH⟩ := shifted_arch hm hJ (hg j)
  have hlarge : range γ ⊆ rect (-(10*m)) (10*m) (-m) m := by
    intro z hz
    obtain ⟨hx,hy⟩ := mem_rect.mp (hbox hz)
    exact mem_rect.mpr ⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,hy⟩
  obtain ⟨z,hz,hz'⟩ := bottom_arch_meets_vertical (by linarith) (by linarith) H γ
    (fun _ hz => (hH hz).2) hlarge hu hv ha hb (hu0.trans_lt hj1) (hj2.trans_le hv0)
  exact disjoint_left.mp hdis (hH hz).1 (hγ hz').1

lemma Local.fkg_finset {I : Type*} (E : I → Set Plane → Prop) (he : ∀ j, Local (E j))
    (lam : ℝ≥0) (b : Bool) (F : Finset I) :
    ∏ j ∈ F, prob lam b (E j) ≤ prob lam b (fun O => ∀ j ∈ F, E j O) := by
  classical
  have aux (J : Finset I) : Local (fun O => ∀ j ∈ J, E j O) ∧
      ∏ j ∈ J, prob lam b (E j) ≤ prob lam b (fun O => ∀ j ∈ J, E j O) := by
    induction J using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty,false_implies,true_implies,implies_true,Finset.prod_empty]
      refine ⟨⟨∅,isBounded_empty,fun _ _ => trivial,fun _ => ⟨∅,isCompact_empty,empty_subset _,trivial⟩⟩,?_⟩
      simp [prob]
    | insert j J hj ih =>
      have eq : (fun O => ∀ k ∈ insert j J, E k O) = (fun O => E j O ∧ ∀ k ∈ J, E k O) := by funext O; simp
      rw [eq,Finset.prod_insert hj]
      exact ⟨(he j).and ih.1,(mul_le_mul_of_nonneg_left ih.2 (prob_nonneg _ _ _)).trans ((he j).fkg ih.1 lam b)⟩
  exact (aux F).2

theorem bottomArch_to_long (lam : ℝ≥0) (b : Bool) {m : ℝ} (hm : 0 < m) :
    (prob lam b (bottomArch (1/12) m))^193 ≤ prob lam b (centeredCross (8*m) m) := by
  let A := bottomArch (1/12) m
  let E (j : Fin 193) := placed (translation (gridCenter m j) 0) A
  have hA : Local A := ⟨_,box_bounded _ _,witnessed_joins _ _ _⟩
  have hbound := Local.fkg_finset E (fun j => hA.place _) lam b Finset.univ
  have hvals (j : Fin 193) : prob lam b (E j) = prob lam b A := hA.prob_placed lam b _
  simp only [hvals,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.mem_univ,true_implies] at hbound
  let V := {ω : Sample | axisCross (phase (!b) (sites ω)) 1 (-m) m (-(8*m)) (8*m)}
  have hmV : MeasurableSet V := measurableSet_phase_rect _ _ _ _
  have hvirt (i : Fin 2) : (processLaw lam).real {ω | axisCross (phase (!b) (sites ω)) i (-m) m (-(8*m)) (8*m)} =
      prob lam (!b) (anchoredCross (2*m) (2*(8*m))) := by
    have h := measure_axisCross_shift lam (phase (!b)) (measurableSet_phase_rect _) (phase_rigid _) i (-m) (-(8*m)) (2*m) (2*(8*m))
    rw [show -m+2*m=m by ring,show -(8*m)+2*(8*m)=8*m by ring] at h
    exact congrArg ENNReal.toReal h
  have hdu := color_centered_duality lam b (a := 8*m) (h := m) (by positivity) hm
  apply hbound.trans
  calc
    _ ≤ (processLaw lam).real Vᶜ := by
      exact measureReal_mono (fun ω hg => grid_excludes_vertical hm (opposite_disjoint b _) hg)
        (measure_ne_top (processLaw lam) Vᶜ)
    _ = _ := by
      rw [measureReal_compl hmV,probReal_univ,show (processLaw lam).real V =
        prob lam (!b) (centeredCross m (8*m)) from (hvirt 1).trans (hvirt 0).symm]
      linarith

end OMA.S_mo_128912.Sprinkling.KST
end

/- Module KSTNearSquareHard -/
section
/-! At the same physical scale, a fixed slightly long rectangle amplifies
to the 8:1 target by seven positively associated gluing operations. -/
namespace OMA.S_mo_128912.Sprinkling.KST
open OMA.S_mo_128912.Geometry Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem near_square_to_long (lam : ℝ≥0) (b : Bool) {m : ℝ} (hm : 0 < m) :
    prob lam b (centeredCross ((1+1/12)*m) m)^2187 ≤ prob lam b (centeredCross (8*m) m) := by
  let r := 2*m
  have hr : 0<r := by dsimp [r]; positivity
  let c := phaseAxisProb lam b 0 0 0 ((1+1/12)*r) r
  have hbase : aspectAt lam b r (1+1/12) c := aspectAt_of_origin lam b r _ _ le_rfl
  have iter (k : ℕ) : aspectAt lam b r (1+(2:ℝ)^k/12) (c^(3^k)) := by
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      have h := aspectAt_extend lam b r ((2:ℝ)^k/12) hr (by positivity) _ ih
      rw [pow_succ (2:ℝ),pow_succ 3,pow_mul]
      rw [show (2:ℝ)^k*2/12 = 2*((2:ℝ)^k/12) by ring]
      exact h
  have hs := iter 7 0 (-(8*m)) (-m)
  norm_num only [Nat.reducePow] at hs
  let F := {ω : Sample | centeredCross (8*m) m (phase b (sites ω))}
  have hh : c^2187 ≤ processLaw lam F := hs.trans (measure_mono (by
    intro ω h
    change axisCross (phase b (sites ω)) 0 (-(8*m)) (-(8*m)+(35/3)*r) (-m) (-m+r) at h
    rw [show -m+r=m by dsimp [r]; ring] at h
    apply axisCross_shorten h le_rfl (by linarith)
    dsimp [r]; norm_num; linarith))
  have hprob : prob lam b (centeredCross ((1+1/12)*m) m) = c.toReal := by
    rw [centered_eq_anchored]
    unfold c phaseAxisProb
    simp only [zero_add]
    rw [show (1+1/12)*r = 2*((1+1/12)*m) by dsimp [r]; ring]
    rfl
  rw [hprob]
  change c.toReal^2187 ≤ (processLaw lam F).toReal
  simpa only [ENNReal.toReal_pow] using ENNReal.toReal_mono (measure_ne_top _ _) hh

end OMA.S_mo_128912.Sprinkling.KST
end

/- Module KSTBridgeCases -/
section
/-! Five possible types of endpoints of a boundary-to-boundary bridge
in a rectangle. Four are images of a single bottom-ended event. -/
namespace OMA.S_mo_128912.Sprinkling.KST
open OMA.S_mo_128912.Geometry Set MeasureTheory Bornology Metric
open scoped ENNReal NNReal

private noncomputable def signs (x y : Bool) : Plane ≃ᵢ Plane :=
  (LinearIsometryEquiv.piLpCongrRight 2 (fun i : Fin 2 =>
    if (if i=0 then x else y) then LinearIsometryEquiv.neg ℝ (E:=ℝ) else LinearIsometryEquiv.refl ℝ ℝ)).toIsometryEquiv

private lemma sign_x (x y : Bool) (z : Plane) : (signs x y).symm z 0 = if x then -(z 0) else z 0 := by
  cases x <;> cases y <;> rfl

private lemma sign_y (x y : Bool) (z : Plane) : (signs x y).symm z 1 = if y then -(z 1) else z 1 := by
  cases x <;> cases y <;> rfl

private lemma signs_box (x y : Bool) {w m : ℝ} {z : Plane} (hz : z ∈ box w m) :
    (signs x y).symm z ∈ box w m := by
  obtain ⟨hx,hy⟩ := mem_box_bounds.mp hz
  apply mem_box_bounds.mpr
  cases x <;> cases y <;> simp [sign_x,sign_y] <;> constructor <;> constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

private theorem end_case {β m : ℝ} {O : Set Plane} {a c : Plane} (fx fy : Bool)
    (hJ : JoinedIn (O ∩ box ((1+β)*m) m) a c)
    (ha : a ∈ if fx then rightArc β m else leftArc β m)
    (hy : c 1 = if fy then m else -m)
    (hx : if fx then c 0 ≤ -(β*m) else β*m ≤ c 0) :
    placed (signs fx fy) (bridgeEnd β m) O := by
  let e := (signs fx fy).symm
  refine ⟨e a,?_,e c,?_,?_⟩
  · change (e a) 0 = -((1+β)*m) ∨ |(e a) 1| = m ∧ (e a) 0 ≤ -(β*m)
    cases fx <;> cases fy <;> simp [e,sign_x,sign_y,leftArc,rightArc] at ha ⊢ <;> simpa using ha
  · change (e c) 1 = -m ∧ β*m ≤ (e c) 0
    cases fx <;> cases fy <;> simp [e,sign_x,sign_y] at hy hx ⊢ <;> exact ⟨hy,by linarith⟩
  · obtain ⟨γ,hγ⟩ := hJ
    exact ⟨γ.map e.continuous,fun t => ⟨⟨γ t,(hγ t).1,rfl⟩,signs_box _ _ (hγ t).2⟩⟩

def boundaryCase (β m : ℝ) : Option (Bool × Bool) → Set Plane → Prop
  | none => centeredCross ((1+β)*m) m
  | some f => placed (signs f.1 f.2) (bridgeEnd β m)

theorem local_centeredCross (w h : ℝ) : Local (centeredCross w h) := by
  refine ⟨box w h,box_bounded _ _,?_,?_⟩
  · exact fun h => rectCross_mono h
  · rintro S ⟨a,c,ha,hc,γ,hγ⟩
    exact ⟨range γ,isCompact_range γ.continuous,hγ,a,c,ha,hc,γ,fun z hz => ⟨hz,(hγ hz).2⟩⟩

theorem local_boundaryCase (β m : ℝ) (f : Option (Bool × Bool)) : Local (boundaryCase β m f) := by
  cases f
  · exact local_centeredCross _ _
  · exact (local_bridgeEnd _ _).place _

theorem boundaryCase_prob (lam : ℝ≥0) (b : Bool) (β m : ℝ) (f : Bool × Bool) :
    prob lam b (boundaryCase β m (some f)) = prob lam b (bridgeEnd β m) :=
  (local_bridgeEnd _ _).prob_placed _ _ _

theorem bridge_boundary_cases {β m : ℝ} {O : Set Plane} (H : bridge β m O) :
    ∃ f : Option (Bool × Bool), boundaryCase β m f O := by
  obtain ⟨a,ha,c,hc,hJ⟩ := H
  by_cases hcside : c 0 = (1+β)*m
  · by_cases haside : a 0 = -((1+β)*m)
    · obtain ⟨γ,hγ⟩ := hJ
      exact ⟨none,a,c,haside,hcside,γ,fun z ⟨t,ht⟩ => ht ▸ hγ t⟩
    · obtain ⟨hY,hX⟩ := Or.resolve_left ha haside
      rcases abs_choice (a 1) m hY with hy|hy
      · exact ⟨some (true,true),end_case true true hJ.symm hc hy hX⟩
      · exact ⟨some (true,false),end_case true false hJ.symm hc hy hX⟩
  · obtain ⟨hY,hX⟩ := Or.resolve_left hc hcside
    rcases abs_choice (c 1) m hY with hy|hy
    · exact ⟨some (false,true),end_case false true hJ ha hy hX⟩
    · exact ⟨some (false,false),end_case false false hJ ha hy hX⟩
where
  abs_choice (x m : ℝ) (h : |x|=m) : x=m ∨ x= -m := by
    rcases le_total 0 x with hx|hx
    · exact Or.inl ((abs_of_nonneg hx).symm.trans h)
    · exact Or.inr (by linarith [abs_of_nonpos hx])

end OMA.S_mo_128912.Sprinkling.KST
end

/- Module KSTFiniteUnion -/
section
namespace OMA.S_mo_128912.Sprinkling.KST
open MeasureTheory ProbabilityTheory Set Metric Bornology OMA.S_mo_128912.Geometry
open scoped ENNReal NNReal

theorem Local.either {E H : Set Plane → Prop} (he : Local E) (hh : Local H) : Local (fun O => E O ∨ H O) := by
  obtain ⟨D,hD,he⟩ := he
  obtain ⟨U,hU,hh⟩ := hh
  refine ⟨D∪U,hD.union hU,?_⟩
  constructor
  · intro S T h
    exact Or.imp (he.mono h) (hh.mono h)
  · rintro S (hs|hs)
    · obtain ⟨K,hK,hS,h⟩ := he.witness hs
      exact ⟨K,hK,fun x hx => ⟨(hS hx).1,Or.inl (hS hx).2⟩,Or.inl h⟩
    · obtain ⟨K,hK,hS,h⟩ := hh.witness hs
      exact ⟨K,hK,fun x hx => ⟨(hS hx).1,Or.inr (hS hx).2⟩,Or.inr h⟩

theorem Local.complement_fkg {E H : Set Plane → Prop} (he : Local E) (hh : Local H) (l : ℝ≥0) (b : Bool) :
    (1-prob l b E)*(1-prob l b H) ≤ 1-prob l b (fun O => E O ∨ H O) := by
  have h := he.fkg hh l b
  obtain ⟨_,_,g⟩ := hh
  have hu := measureReal_union_add_inter (μ:=processLaw l) (s:={ω | E (phase b (sites ω))})
    (t:={ω | H (phase b (sites ω))}) (g.measurable b) (measure_ne_top _ _) (measure_ne_top _ _)
  change prob l b (fun O => E O ∨ H O)+prob l b (fun O => E O ∧ H O) = prob l b E+prob l b H at hu
  linarith

theorem complement_product_finset {ι : Type*} (l : ℝ≥0) (b : Bool) (E : ι → Set Plane → Prop)
    (hE : ∀ i, Local (E i)) (I : Finset ι) :
    ∏ i∈I,(1-prob l b (E i)) ≤ 1-prob l b (fun O => ∃ i∈I, E i O) := by
  classical
  have aux (J : Finset ι) : Local (fun O => ∃ i∈J,E i O) ∧
      ∏ i∈J,(1-prob l b (E i)) ≤ 1-prob l b (fun O => ∃ i∈J,E i O) := by
    induction J using Finset.induction_on with
    | empty =>
      refine ⟨?_,by simp [prob]⟩
      refine ⟨∅,isBounded_empty,?_⟩
      constructor
      · simp
      · simp
    | insert i J hi ih =>
      have he : (fun O => ∃ k∈insert i J,E k O) = (fun O => E i O ∨ ∃ k∈J,E k O) := by
        ext O; simp
      rw [he,Finset.prod_insert hi]
      exact ⟨(hE i).either ih.1,(mul_le_mul_of_nonneg_left ih.2 (sub_nonneg.mpr (prob_le_one _ _ _))).trans
        ((hE i).complement_fkg ih.1 l b)⟩
  exact (aux I).2

theorem complement_product {ι : Type*} [Fintype ι] (l : ℝ≥0) (b : Bool) (E : ι → Set Plane → Prop)
    (hE : ∀ i, Local (E i)) :
    ∏ i, (1-prob l b (E i)) ≤ 1-prob l b (fun O => ∃ i,E i O) := by
  simpa using complement_product_finset l b E hE Finset.univ

/-- If the probability of the union is above the displayed threshold, at
least one event has probability above t. -/
theorem exists_above_of_union {ι : Type*} [Fintype ι] (l : ℝ≥0) (b : Bool) (E : ι → Set Plane → Prop)
    (hE : ∀ i, Local (E i)) {t : ℝ} (ht : t ≤ 1)
    (h : 1-(1-t)^Fintype.card ι < prob l b (fun O => ∃ i, E i O)) : ∃ i, t < prob l b (E i) := by
  by_contra! hn
  have hp : ∏ _i : ι,(1-t) ≤ ∏ i, (1-prob l b (E i)) := Finset.prod_le_prod
    (fun _ _ => sub_nonneg.mpr ht) (fun i _ => sub_le_sub_left (hn i) 1)
  simpa using (show False from by have hu := hp.trans (complement_product l b E hE); simp at hu; linarith)

end OMA.S_mo_128912.Sprinkling.KST
end

/- Module KSTBridgeTransfer -/
section
/-! KST Lemma 1(i) for both colors of the actual fixed-radius Boolean
model. Five endpoint possibilities give a fifth-root threshold, and the
geometric amplification powers can be chosen uniformly in the scale. -/
namespace OMA.S_mo_128912.Sprinkling.KST
open OMA.S_mo_128912.Geometry Set Filter MeasureTheory
open scoped Topology NNReal ENNReal

private theorem bridge_threshold_of_amplification (lam : ℝ≥0) (b : Bool) {β m : ℝ}
    (hβ : 0 ≤ β) (hm : 0 < m) {A C : ℕ}
    (hA : prob lam b (bottomArch β m)^A ≤ prob lam b (centeredCross (8*m) m))
    (hC : prob lam b (centeredCross ((1+β)*m) m)^C ≤ prob lam b (centeredCross (8*m) m))
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hp : 1-(1-t)^5 < prob lam b (bridge β m)) :
    t^(max (2*A) C) ≤ prob lam b (centeredCross (8*m) m) := by
  let E := boundaryCase β m
  have hu : 1-(1-t)^5 < prob lam b (fun O => ∃ f, E f O) :=
    hp.trans_le (prob_mono lam b (fun _ H => bridge_boundary_cases H))
  have hcard : Fintype.card (Option (Bool×Bool)) = 5 := by decide
  obtain ⟨f,hf⟩ := exists_above_of_union lam b E (local_boundaryCase β m) ht1 (hcard.symm ▸ hu)
  cases f with
  | none =>
    exact (pow_le_pow_of_le_one ht ht1 (le_max_right _ _)).trans ((pow_le_pow_left₀ ht hf.le C).trans hC)
  | some f =>
    have hval : t ≤ prob lam b (bridgeEnd β m) := hf.le.trans_eq (boundaryCase_prob lam b β m f)
    have hh := (pow_le_pow_left₀ ht hval 2).trans (bottomArch_probability lam b hβ hm)
    have hpow := (pow_le_pow_left₀ (sq_nonneg t) hh A).trans hA
    rw [← pow_mul] at hpow
    exact (pow_le_pow_of_le_one ht ht1 (le_max_left _ _)).trans hpow

/-- At a positive bridge probability one obtains a positive lower bound
for the true long crossing, and near unit bridge probability the long
crossing probability tends to one. Both transfers are uniform in scale,
color and intensity. -/
theorem bridge_transfers_for_powers (β : ℝ) (N : ℕ)
    (h : ∀ (lam : ℝ≥0) (b : Bool) (m : ℝ), 0 < m → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      1-(1-t)^5 < prob lam b (bridge β m) → t^N ≤ prob lam b (centeredCross (8*m) m)) :
    (∀ q : ℝ, 0 < q → ∃ p : ℝ, 0 < p ∧ ∀ (lam : ℝ≥0) (b : Bool) (m : ℝ), 0 < m →
      q ≤ prob lam b (bridge β m) → p ≤ prob lam b (centeredCross (8*m) m)) ∧
    (∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ (lam : ℝ≥0) (b : Bool) (m : ℝ), 0 < m →
      1-δ < prob lam b (bridge β m) → 1-η < prob lam b (centeredCross (8*m) m)) := by
  constructor
  · intro q hq
    have hc : Continuous (fun t : ℝ => 1-(1-t)^5) := by fun_prop
    have small : ∀ᶠ t in 𝓝 (0:ℝ), 1-(1-t)^5 < q :=
      hc.continuousAt.eventually_lt continuous_const.continuousAt (by simpa using hq)
    have hlow : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
    have hhi : ∀ᶠ t in 𝓝[>] (0:ℝ), t<1 := (eventually_lt_nhds (zero_lt_one: (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t,ht,ht1,htq⟩ := (hlow.and (hhi.and (small.filter_mono nhdsWithin_le_nhds))).exists
    exact ⟨t^N,pow_pos ht N,fun l b m hm hq' => h l b m hm t ht.le ht1.le (htq.trans_le hq')⟩
  · intro η hη
    have hc : Continuous (fun t : ℝ => t^N) := continuous_id.pow N
    have large : ∀ᶠ t in 𝓝 (1:ℝ), 1-η<t^N :=
      continuous_const.continuousAt.eventually_lt hc.continuousAt (by simp only [one_pow]; linarith)
    have hlow : ∀ᶠ t in 𝓝[<] (1:ℝ), 0<t := (eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
    have hhi : ∀ᶠ t in 𝓝[<] (1:ℝ), t<1 := self_mem_nhdsWithin
    obtain ⟨t,ht,ht1,htη⟩ := (hlow.and (hhi.and (large.filter_mono nhdsWithin_le_nhds))).exists
    exact ⟨(1-t)^5,pow_pos (sub_pos.mpr ht1) _,fun l b m hm hB => htη.trans_le (h l b m hm t ht.le ht1.le hB)⟩

theorem bridge_threshold_twelfth (lam : ℝ≥0) (b : Bool) (m : ℝ) (hm : 0 < m)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hp : 1-(1-t)^5 < prob lam b (bridge (1/12) m)) :
    t^2187 ≤ prob lam b (centeredCross (8*m) m) :=
  bridge_threshold_of_amplification lam b (by norm_num) hm (bottomArch_to_long lam b hm)
    (near_square_to_long lam b hm) ht ht1 hp
end OMA.S_mo_128912.Sprinkling.KST
end

/- Module WeakBoxCross -/
section
namespace OMA.S_mo_128912.Sprinkling.KST
open Set Metric MeasureTheory ProbabilityTheory Filter TopologicalSpace Bornology
open scoped ENNReal NNReal unitInterval
open OMA.S_mo_128912.Geometry
def hardTwo (l : ℝ≥0) (b : Bool) : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ r : ℝ, 2 ≤ r → c ≤ prob l b (anchoredCross (2*r) r)
theorem hard_two_from_bridges (l : ℝ≥0) (b : Bool)
    (far : ∀ q : ℝ, 0<q → ∃ c : ℝ, 0<c ∧ ∀ m : ℝ, 1 ≤ m →
      q ≤ prob l b (bridge (1/12) m) → c ≤ prob l b (centeredCross (8*m) m))
    {q : ℝ} (hq : 0<q) (h : ∀ n : ℕ, q ≤ prob l b (bridge (1/12) ((4:ℝ)^n))) : hardTwo l b := by
  obtain ⟨c,hc,H⟩ := far q hq
  exact ⟨c,hc,fun _ hr => hard_two_of_dyadic_eight l b
    (fun n => H _ (one_le_pow₀ (by norm_num)) (h n)) hr⟩

end OMA.S_mo_128912.Sprinkling.KST
end

open OMA.S_mo_128912 OMA.S_mo_128912.Geometry OMA.S_mo_128912.Sprinkling
open OMA.S_mo_128912.Sprinkling.KST Set MeasureTheory Metric
open scoped ENNReal NNReal

theorem OMA.solution : OMA.R_mo_128912_R1_H1_R1_H2_R1.H3 := by
  intro lam _ b ⟨q,hq,hB⟩
  have far := (bridge_transfers_for_powers (1/12) 2187 bridge_threshold_twelfth).1
  obtain ⟨c,hc,H⟩ := hard_two_from_bridges lam b (fun q hq => by
    obtain ⟨c,hc,hh⟩ := far q hq
    exact ⟨c,hc,fun m hm => hh lam b m (by linarith)⟩) hq hB
  refine ⟨c,hc,fun r hr => ?_⟩
  have hw := H r hr
  have hz : axisCorner 0 0 0=(0:Plane) := by ext j; simp [axisCorner_apply]
  have htop : axisCorner 0 (2*r) r=(!₂[2*r,r]:Plane) := by ext j; fin_cases j <;> rfl
  unfold prob anchoredCross axisCross at hw
  rw [hz,htop] at hw
  exact hw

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
