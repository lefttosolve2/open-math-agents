import OMAReductions.R_burdzy_fleming_viot_lipschitz_nonextinction_R1

-- Reduction burdzy-fleming-viot-lipschitz-nonextinction.R1.H2.R1 of step burdzy-fleming-viot-lipschitz-nonextinction.R1.H2
-- Credit: @vovakirdan
/-!
On a sample with finite total duration, arbitrarily late rebirths occur
arbitrarily close to the complement of the domain. More precisely, for
every positive tolerance there are two different labels at exactly the
same location, within that tolerance of a common exterior point in
coordinate distance.

The proof uses equality of finite-dimensional Brownian laws on increasingly
large grids and path continuity. For every fixed block length there are
arbitrarily late blocks in which all paths stay small on a common time
interval. The time interval may depend on the sample and tolerance, but
not on the chosen late block. A repeated dead label forces a duplicate:
follow that label back to its last rebirth in the block. The argument
does not use independence, measurability of the position process, or
an assumption that the sampled times are stopping times.

The remaining geometric questions on finite time horizons are whether a
duplicate near the exterior forces the entire configuration near the same
point, and whether such a complete collapse can occur. Neither is assumed
in the auxiliary theorems above the two hypotheses.
-/

namespace OMA.R_burdzy_fleming_viot_lipschitz_nonextinction_R1_H2_R1

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped NNReal ENNReal Topology
open OMA.S_burdzy_fleming_viot_lipschitz_nonextinction

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

lemma grid_law {X Y : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X μ) (hY : IsBrownianReal Y μ)
    (u : ℕ → ℝ≥0) (δ : ℝ≥0) (ε : ℝ) :
    μ {ω | ∃ l, u l < δ ∧ ε < |X (u l) ω|} =
      μ {ω | ∃ l, u l < δ ∧ ε < |Y (u l) ω|} := by
  let I := fun n => (Finset.range n).image u
  let E := fun (B : ℝ≥0 → Ω → ℝ) n =>
    {ω | ∃ t ∈ I n, t < δ ∧ ε < |B t ω|}
  have eq (n : ℕ) : μ (E X n) = μ (E Y n) := by
    let A : Set (I n → ℝ) := {f | ∃ t : I n, t.val < δ ∧ ε < |f t|}
    have op : IsOpen A := by
      apply isOpen_iff_mem_nhds.mpr
      intro f hf
      obtain ⟨t, h, big⟩ := hf
      have open_t : IsOpen {g : I n → ℝ | ε < |g t|} :=
        isOpen_lt continuous_const (continuous_apply t).abs
      exact mem_of_superset (open_t.mem_nhds big) fun g hg => ⟨t,h,hg⟩
    have same (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B μ) :
        μ (E B n) = BrownianReal.projectiveFamily (I n) A := by
      have r : E B n = {ω | (I n).restrict (B · ω) ∈ A} := by
        ext ω
        constructor
        · rintro ⟨t,ht,lo,hi⟩
          exact ⟨⟨t,ht⟩,lo,hi⟩
        · rintro ⟨t,lo,hi⟩
          exact ⟨t,t.property,lo,hi⟩
      rw [r]
      exact (hB.hasLaw (I n)).measure_eq (p:=fun f => f ∈ A) op.measurableSet
    exact (same X hX).trans (same Y hY).symm
  have mono (B : ℝ≥0 → Ω → ℝ) : Monotone (E B) := by
    intro m n mn ω h
    obtain ⟨t,ht,lo,hi⟩ := h
    exact ⟨t, Finset.image_mono u (Finset.range_mono mn) ht,lo,hi⟩
  have all (B : ℝ≥0 → Ω → ℝ) :
      {ω | ∃ l, u l < δ ∧ ε < |B (u l) ω|} = ⋃ n, E B n := by
    ext ω
    rw [mem_iUnion]
    constructor
    · rintro ⟨l,h,g⟩
      exact ⟨l+1,u l,Finset.mem_image_of_mem u (Finset.mem_range.mpr (by omega)),h,g⟩
    · rintro ⟨n,t,ht,h,g⟩
      obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp ht
      exact ⟨l,h,g⟩
  rw [all X, all Y, (mono X).measure_iUnion, (mono Y).measure_iUnion]
  exact iSup_congr eq

lemma grid_decay [IsProbabilityMeasure μ] {X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X μ) (u : ℕ → ℝ≥0) (ε : ℝ) (hp : 0 < ε) :
    Tendsto (fun n : ℕ => μ {ω | ∃ l, u l < 1 / ((n:ℝ≥0)+1) ∧ ε < |X (u l) ω|})
      atTop (𝓝 0) := by
  let E := fun n : ℕ => {ω | ∃ l, u l < 1 / ((n:ℝ≥0)+1) ∧ ε < |X (u l) ω|}
  have meas (n : ℕ) : NullMeasurableSet (E n) μ := by
    dsimp [E]
    rw [Set.ofPred_exists]
    apply NullMeasurableSet.iUnion
    intro l
    by_cases h : u l < 1 / ((n:ℝ≥0)+1)
    · simp only [h,true_and]
      exact nullMeasurableSet_lt aemeasurable_const (hX.aemeasurable _).abs
    · simp only [h, false_and]; simp
  have anti : Antitone E := by
    intro n m nm ω hm
    obtain ⟨l,hl,e⟩ := hm
    have le : 1 / ((m:ℝ≥0)+1) ≤ 1 / ((n:ℝ≥0)+1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right nm 1)
    exact ⟨l,hl.trans_le le,e⟩
  have vanish : μ (⋂ n, E n) = 0 := by
    suffices h : ∀ᵐ ω ∂μ, ω ∉ ⋂ n, E n by simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using h
    filter_upwards [hX.tendsto_nhds_zero] with ω hω
    intro h
    have small := hω.eventually (Metric.ball_mem_nhds (0:ℝ) hp)
    obtain ⟨r,rp,hr⟩ := Metric.eventually_nhds_iff.mp small
    have seq : Tendsto (fun n : ℕ => (1:ℝ)/(n+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨n,hn⟩ := (seq.eventually (gt_mem_nhds rp)).exists
    obtain ⟨l,lt,large⟩ := mem_iInter.mp h n
    have hlt : dist (u l) 0 < r := by
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (u l).coe_nonneg]
      exact lt_trans (show (u l : ℝ) < 1 / ((n:ℝ)+1) by exact_mod_cast lt) hn
    have clash := Metric.mem_ball.mp (hr hlt)
    rw [Real.dist_eq,sub_zero] at clash
    exact clash.not_ge large.le
  have h := tendsto_measure_iInter_atTop meas anti ⟨0,measure_ne_top μ _⟩
  rw [vanish] at h
  exact h

/-- Simultaneous quiet windows for a finite collection of Brownian paths
at arbitrarily large stage indices. No independence across stages or
within the collection is needed. -/
theorem quiet [IsProbabilityMeasure μ] {ι : Type} [Fintype ι]
    (B : ℕ → ι → ℝ≥0 → Ω → ℝ)
    (law : ∀ j i, IsBrownianReal (B j i) μ) (ε : ℝ) (hp : 0 < ε) :
    ∀ᵐ ω ∂μ, ∃ δ : ℝ≥0, 0 < δ ∧ ∀ N : ℕ, ∃ j ≥ N,
      ∀ i t, t < δ → |B j i t ω| ≤ ε := by
  let u := denseSeq ℝ≥0
  let r := fun n : ℕ => 1 / ((n:ℝ≥0)+1)
  let E := fun (i : ι) (j n : ℕ) => {ω | ∃ l, u l < r n ∧ ε < |B j i (u l) ω|}
  let A := fun j n => ⋃ i, E i j n
  let bad := {ω | ¬ ∃ n : ℕ, ∀ N : ℕ, ∃ j ≥ N, ω ∉ A j n}
  have bd (n : ℕ) : μ bad ≤ ∑ i, μ (E i 0 n) := by
    let W := fun N : ℕ => {ω | ∀ j ≥ N, ω ∈ A j n}
    have mono : Monotone W := fun _ _ le _ hw j hj => hw j (le.trans hj)
    have sub : bad ⊆ ⋃ N, W N := by
      intro ω h
      by_contra ht
      apply h
      refine ⟨n, fun N => ?_⟩
      by_contra! no
      exact ht (mem_iUnion.mpr ⟨N,no⟩)
    apply (measure_mono sub).trans
    rw [mono.measure_iUnion]
    refine iSup_le fun N => ?_
    have part : W N ⊆ A N n := fun _ h => h N le_rfl
    apply (measure_mono part).trans
    apply (measure_iUnion_fintype_le μ (fun i => E i N n)).trans
    exact Finset.sum_le_sum fun i _ =>
      (grid_law (law N i) (law 0 i) u (r n) ε).le
  have lim : Tendsto (fun n => ∑ i, μ (E i 0 n)) atTop (𝓝 0) := by
    have H := tendsto_finsetSum (f:=fun i n => μ (E i 0 n)) (a:=fun _ => 0)
      Finset.univ (fun i _ => grid_decay (law 0 i) u ε hp)
    simpa using H
  have rare : μ bad = 0 := nonpos_iff_eq_zero.mp (ge_of_tendsto lim (Eventually.of_forall bd))
  have ok : ∀ᵐ ω ∂μ, ∃ n : ℕ, ∀ N : ℕ, ∃ j ≥ N, ω ∉ A j n := ae_iff.mpr rare
  have cont : ∀ᵐ ω ∂μ, ∀ j i, Continuous (fun t => B j i t ω) :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => (law j i).cont
  filter_upwards [ok, cont] with ω ho co
  obtain ⟨n, hn⟩ := ho
  refine ⟨r n, by dsimp [r]; positivity, ?_⟩
  intro N
  obtain ⟨j,hj,h⟩ := hn N
  refine ⟨j,hj,?_⟩
  intro i t ht
  by_contra! lt
  have op : IsOpen {v | v < r n ∧ ε < |B j i v ω|} :=
    isOpen_Iio.inter (isOpen_lt continuous_const (co j i).abs)
  obtain ⟨l,hl⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open op ⟨t,ht,lt⟩
  exact h (mem_iUnion.mpr ⟨i,l,hl⟩)

lemma repeated {k : ℕ} (a : ℕ) (f : ℕ → Fin (k+2)) :
    ∃ i j : ℕ, a ≤ i ∧ i < j ∧ j < a+(k+3) ∧ f i = f j := by
  obtain ⟨x,y,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun z : Fin (k+3) => f (a + z.val)) (by simp)
  rcases ne.lt_or_gt with lt|lt
  · exact ⟨a+x.val,a+y.val,by omega,by omega,by omega,eq⟩
  · exact ⟨a+y.val,a+x.val,by omega,by omega,by omega,eq.symm⟩

/-- In a block with one more death than there are labels, follow a
repeated label back to its last rebirth. A whole pair then lay close
to the complement of D immediately after that rebirth. -/
theorem duplicate {d k : ℕ} {D : Set (Space d)}
    {X : ℕ → Fin (k+2) → Space d}
    {B : ℕ → Fin (k+2) → ℝ≥0 → Space d}
    {R : ℕ → Fin (k+1)} {T : ℕ → ℝ≥0}
    (stage : ∀ j, IsStage D (X j) (X (j+1)) (B j) (R j) (T j))
    (a : ℕ) (ε : ℝ) (hp : 0 < ε)
    (small : ∀ j, a ≤ j → j < a+(k+3) → ∀ i c, |B j i (T j) c| ≤ ε) :
    ∃ h ≥ a, ∃ i v, i ≠ v ∧ X h i = X h v ∧
      ∃ z ∉ D, ∀ c, |z c - X h i c| ≤ ((k:ℝ)+3)*ε := by
  choose dead exit alive clone move using fun j => (stage j).2.2
  have twins (j : ℕ) : ∃ v, dead j ≠ v ∧ X (j+1) (dead j) = X (j+1) v :=
    ⟨(dead j).succAbove (R j), (Fin.succAbove_ne _ _).symm,
      (clone j).trans (move j _ (Fin.succAbove_ne _ _)).symm⟩
  obtain ⟨i,j,ai,ij,bj,same⟩ := repeated a dead
  let w := dead i
  have track (t : ℕ) (lo : i+1 ≤ t) (hi : t ≤ j) :
      ∃ h ≥ a, (∃ v, w ≠ v ∧ X h w = X h v) ∧
        ∀ c, |X t w c - X h w c| ≤ ((t:ℝ)-a)*ε := by
    induction t, lo using Nat.le_induction with
    | base =>
      refine ⟨i+1, by omega, twins i, ?_⟩
      intro c
      rw [sub_self, abs_zero]
      exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega))) hp.le
    | succ t lo ih =>
      by_cases eq : w = dead t
      · refine ⟨t+1, by omega, eq.symm ▸ twins t, ?_⟩
        intro c
        rw [sub_self, abs_zero]
        exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega))) hp.le
      obtain ⟨h,ah,pair,dist⟩ := ih (by omega)
      refine ⟨h,ah,pair,?_⟩
      intro c
      rw [move t _ eq, PiLp.add_apply, add_sub_right_comm, Nat.cast_succ]
      exact (abs_add_le _ _).trans (by linarith [dist c, small t (by omega) (by omega) w c])
  obtain ⟨h,ah,⟨v,ne,e⟩,dist⟩ := track j ij le_rfl
  refine ⟨h,ah,w,v,ne,e,X j w + B j w (T j),?_,?_⟩
  · dsimp [w]
    rw [same]
    exact exit j
  · intro c
    rw [PiLp.add_apply, add_sub_right_comm]
    have bound : (j:ℝ) + 1 ≤ a + ((k:ℝ)+3) := by
      exact_mod_cast (show j+1 ≤ a + (k+3) by omega)
    exact (abs_add_le _ _).trans (by
      linarith [dist c, small j (by omega) bj w c, mul_le_mul_of_nonneg_right bound hp.le])

set_option maxHeartbeats 850000 in
lemma duration_zero (f : ℕ → ℝ≥0)
    (bad : ¬Tendsto (fun n => ∑ i ∈ Finset.range n, f i) atTop atTop) :
    Tendsto f atTop (𝓝 0) := by
  have sm : Summable (fun i => (f i:ℝ)) := by
    refine (summable_iff_not_tendsto_nat_atTop_of_nonneg (fun i => (f i).coe_nonneg)).mpr ?_
    intro h
    apply bad
    exact NNReal.tendsto_coe_atTop.mp (by simpa only [NNReal.coe_sum] using h)
  apply NNReal.tendsto_coe.mp
  rw [NNReal.coe_zero]
  exact sm.tendsto_atTop_zero

theorem boundary_pairs [IsProbabilityMeasure μ] {d k : ℕ} {D : Set (Space d)}
    {B : ℕ → Fin (k+2) → ℝ≥0 → Ω → Space d}
    {R : ℕ → Ω → Fin (k+1)} {X : ℕ → Ω → Fin (k+2) → Space d}
    {T : ℕ → Ω → ℝ≥0}
    (law : ∀ j i c, IsBrownianReal (fun t ω => B j i t ω c) μ)
    (stages : ∀ᵐ ω ∂μ, ∀ j, IsStage D (X j ω) (X (j+1) ω)
      (fun i t => B j i t ω) (R j ω) (T j ω)) :
    ∀ᵐ ω ∂μ, ¬ Tendsto (fun n => ∑ j ∈ Finset.range n, T j ω) atTop atTop →
      ∀ l N : ℕ, ∃ h ≥ N, ∃ i v, i ≠ v ∧ X h ω i = X h ω v ∧
        ∃ z ∉ D, ∀ c, |z c - X h ω i c| ≤ 1 / ((l:ℝ)+1) := by
  let I := Fin (k+3) × Fin (k+2) × Fin d
  let Y := fun (j : ℕ) (u : I) (s : ℝ≥0) (ω : Ω) =>
    B (j+u.1.val) u.2.1 s ω u.2.2
  have eq (j : ℕ) (u : I) : IsBrownianReal (Y j u) μ :=
    law (j+u.1.val) u.2.1 u.2.2
  let ε := fun l : ℕ => 1 / ((l:ℝ)+1) / ((k:ℝ)+3)
  have every := ae_all_iff.mpr (fun l : ℕ => quiet Y eq (ε l) (by dsimp [ε]; positivity))
  filter_upwards [stages,every] with ω stage hw
  intro bad l N
  obtain ⟨δ,pδ,occ⟩ := hw l
  obtain ⟨n,hn⟩ := eventually_atTop.1
    ((duration_zero (fun j => T j ω) bad).eventually (gt_mem_nhds pδ))
  obtain ⟨a,ha,good⟩ := occ (max n N)
  have low (j : ℕ) (aj : a ≤ j) (ja : j < a+(k+3)) (i : Fin (k+2)) (c : Fin d) :
      |B j i (T j ω) ω c| ≤ ε l := by
    have e := good (⟨j-a,by omega⟩,i,c) (T j ω) (hn j (by omega))
    dsimp only [Y] at e
    rwa [Nat.add_sub_of_le aj] at e
  have pair := duplicate (B := fun j i t => B j i t ω) (T := fun j => T j ω)
    (X := fun j => X j ω) (R := fun j => R j ω) stage a (ε l) (by dsimp [ε]; positivity) low
  obtain ⟨h,hh,i,v,ne,e,z,hz,all⟩ := pair
  refine ⟨h,by omega,i,v,ne,e,z,hz,?_⟩
  intro c
  apply (all c).trans
  exact le_of_eq (by dsimp [ε]; field_simp)

/-- Partial boundary clusters: a late duplicate close enough to an
exterior point forces every label close to that point. -/
def H1 : Prop :=
  ∀ (d k : ℕ), 1 ≤ k → ∀ (D : Set (Space (d + 1))), IsOpen D → IsConnected D →
    Bornology.IsBounded D → HasLipschitzBoundary D → 0 ∈ D →
    ∀ (Ω : Type) (_mΩ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ →
      ∀ (x : Fin (k + 2) → Space (d + 1))
        (B : ℕ → Fin (k + 2) → ℝ≥0 → Ω → Space (d + 1))
        (R : ℕ → Ω → Fin (k + 1))
        (X : ℕ → Ω → Fin (k + 2) → Space (d + 1))
        (T : ℕ → Ω → ℝ≥0),
        (∀ i, x i ∈ D) → x 0 = 0 →
        (∀ j i c, IsBrownianReal (fun t ω => B j i t ω c) μ) →
        iIndepFun (fun (j : ℕ × Fin (k + 2) × Fin (d + 1)) ω t =>
          B j.1 j.2.1 t ω j.2.2) μ →
        (∀ j, Measurable (R j)) → iIndepFun R μ →
        (∀ j i, μ {ω | R j ω = i} = 1 / ((k : ℝ≥0∞) + 1)) →
        IndepFun (fun ω j i t => B j i t ω) (fun ω j => R j ω) μ →
        (∀ j, Measurable (T j)) →
        (∀ᵐ ω ∂μ, X 0 ω = x ∧ ∀ j,
          IsStage D (X j ω) (X (j + 1) ω) (fun i t => B j i t ω) (R j ω) (T j ω)) →
        ∀ᵐ ω ∂μ, ∀ H : ℝ≥0, ∀ r : ℕ, ∃ l N : ℕ, ∀ h ≥ N,
          (∑ j ∈ Finset.range h, T j ω) ≤ H →
          ∀ i v, i ≠ v → X h ω i = X h ω v → ∀ z ∉ D,
            (∀ c, |z c - X h ω i c| ≤ 1 / ((l:ℝ)+1)) →
            ∀ u c, |z c - X h ω u c| ≤ 1 / ((r:ℝ)+1)

/-- Complete boundary clusters: on a finite horizon, a late configuration
cannot be arbitrarily close to one exterior point. -/
def H2 : Prop :=
  ∀ (d k : ℕ), 1 ≤ k → ∀ (D : Set (Space (d + 1))), IsOpen D → IsConnected D →
    Bornology.IsBounded D → HasLipschitzBoundary D → 0 ∈ D →
    ∀ (Ω : Type) (_mΩ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ →
      ∀ (x : Fin (k + 2) → Space (d + 1))
        (B : ℕ → Fin (k + 2) → ℝ≥0 → Ω → Space (d + 1))
        (R : ℕ → Ω → Fin (k + 1))
        (X : ℕ → Ω → Fin (k + 2) → Space (d + 1))
        (T : ℕ → Ω → ℝ≥0),
        (∀ i, x i ∈ D) → x 0 = 0 →
        (∀ j i c, IsBrownianReal (fun t ω => B j i t ω c) μ) →
        iIndepFun (fun (j : ℕ × Fin (k + 2) × Fin (d + 1)) ω t =>
          B j.1 j.2.1 t ω j.2.2) μ →
        (∀ j, Measurable (R j)) → iIndepFun R μ →
        (∀ j i, μ {ω | R j ω = i} = 1 / ((k : ℝ≥0∞) + 1)) →
        IndepFun (fun ω j i t => B j i t ω) (fun ω j => R j ω) μ →
        (∀ j, Measurable (T j)) →
        (∀ᵐ ω ∂μ, X 0 ω = x ∧ ∀ j,
          IsStage D (X j ω) (X (j + 1) ω) (fun i t => B j i t ω) (R j ω) (T j ω)) →
        ∀ᵐ ω ∂μ, ∀ H : ℝ≥0, ∃ r N : ℕ, ∀ h ≥ N,
          (∑ j ∈ Finset.range h, T j ω) ≤ H →
          ∀ z ∉ D, ∃ u c, 1 / ((r:ℝ)+1) < |z c - X h ω u c|

lemma bounded_clock (f : ℕ → ℝ≥0)
    (bad : ¬Tendsto (fun n => ∑ i ∈ Finset.range n, f i) atTop atTop) :
    ∃ H : ℝ≥0, ∀ h, (∑ i ∈ Finset.range h, f i) ≤ H := by
  by_contra! h
  apply bad
  refine tendsto_atTop.mpr ?_
  intro b
  obtain ⟨n, hn⟩ := h b
  filter_upwards [eventually_ge_atTop n] with k hk
  exact hn.le.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hk) (fun _ _ _ => bot_le))

theorem main : H1 → H2 → OMA.R_burdzy_fleming_viot_lipschitz_nonextinction_R1.H2 := by
  intro partialCluster collapse d k hk D op conn bnd lip origin Ω' mΩ μ' prob
    x B R X T start xzero law ib meas ir unif sep measT stages
  have p := partialCluster d k hk D op conn bnd lip origin Ω' mΩ μ' prob
    x B R X T start xzero law ib meas ir unif sep measT stages
  have c := collapse d k hk D op conn bnd lip origin Ω' mΩ μ' prob
    x B R X T start xzero law ib meas ir unif sep measT stages
  have q := boundary_pairs (D:=D) (B:=B) (R:=R) (X:=X) (T:=T) law
    (stages.mono fun _ h => h.2)
  filter_upwards [p,c,q] with ω hp hc hq
  by_contra bad
  obtain ⟨H, clock⟩ := bounded_clock (fun j => T j ω) bad
  obtain ⟨r,N,no⟩ := hc H
  obtain ⟨l,M,near⟩ := hp H r
  obtain ⟨h,hh,i,v,ne,e,z,hz,small⟩ := hq bad l (max N M)
  obtain ⟨u,j,lt⟩ := no h (by omega) (clock h) z hz
  exact lt.not_ge (near h (by omega) (clock h) i v ne e z hz small u j)

end OMA.R_burdzy_fleming_viot_lipschitz_nonextinction_R1_H2_R1
