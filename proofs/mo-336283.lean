import OMAStatements.S_mo_336283

namespace OMA.X_mo_336283

open MeasureTheory Filter TopologicalSpace
open scoped Topology ENNReal

set_option maxHeartbeats 1600000 in
private theorem series_rep {X : Type} [MeasurableSpace X] (μ : Measure X)
    (v : Lp ℝ 2 μ) (a : ℕ → Lp ℝ 2 μ) (f : ℕ → X → ℝ)
    (hrep : ∀ n, f n =ᵐ[μ] a n) (ha : Tendsto a atTop (𝓝 v))
    (hs : Summable fun n => ‖a (n + 1) - a n‖) :
    (fun x => f 0 x + ∑' n, (f (n + 1) x - f n x)) =ᵐ[μ] v := by
  let δ (n : ℕ) := a (n + 1) - a n
  have hδ : (∑' n, ‖δ n‖ₑ) ≠ ∞ := tsum_enorm_ne_top_iff_summable_norm.mpr hs
  have hd : ∀ᵐ x ∂μ, ∀ n, δ n x = f (n + 1) x - f n x := by
    apply ae_all_iff.mpr
    intro n
    filter_upwards [Lp.coeFn_sub (a (n + 1)) (a n), hrep (n + 1), hrep n] with x h₁ h₂ h₃
    exact h₁.trans (congrArg₂ (· - ·) h₂.symm h₃.symm)
  have hsum : (∑' n, δ n) = v - a 0 := by
    apply tendsto_nhds_unique (Summable.of_enorm hδ).tendsto_sum_tsum_nat
    simpa only [δ, Finset.sum_range_sub] using ha.sub_const (a 0)
  have hadd : a 0 + (∑' n, δ n) = v := by rw [hsum, add_sub_cancel]
  have hcoeff := Lp.coeFn_tsum hδ
  have hpoint := Lp.coeFn_add (a 0) (∑' n, δ n)
  rw [hadd] at hpoint
  filter_upwards [hrep 0, hd, hcoeff, hpoint] with x h₀ hdx hc hp
  change f 0 x + (∑' n, (f (n + 1) x - f n x)) = v x
  rw [h₀, ← tsum_congr hdx, ← hc]
  exact hp.symm

set_option maxHeartbeats 2400000 in
private theorem joint_rep {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure X) [SeparableSpace (Lp ℝ 2 μ)] (U : Ω → Lp ℝ 2 μ)
    (hU : Measurable[_, borel (Lp ℝ 2 μ)] U) :
    ∃ u : Ω × X → ℝ, Measurable u ∧ ∀ ω, (fun x => u (ω, x)) =ᵐ[μ] U ω := by
  classical
  let L := Lp ℝ 2 μ
  letI : MeasurableSpace L := borel L
  letI : BorelSpace L := ⟨rfl⟩
  let D := denseSeq L
  let R (j : ℕ) : X → ℝ := (Lp.aestronglyMeasurable (D j)).mk (D j)
  have hR (j : ℕ) : Measurable (R j) :=
    (Lp.aestronglyMeasurable (D j)).stronglyMeasurable_mk.measurable
  have hRD (j : ℕ) : R j =ᵐ[μ] D j := (Lp.aestronglyMeasurable (D j)).ae_eq_mk.symm
  let ε (n : ℕ) := (1 / 2 : ℝ) ^ n
  have hεpos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hex (n : ℕ) (ω : Ω) : ∃ j, dist (U ω) (D j) < ε n :=
    (denseRange_denseSeq L).exists_dist_lt (U ω) (hεpos n)
  let j (n : ℕ) (ω : Ω) := Nat.find (hex n ω)
  let A (n : ℕ) (ω : Ω) := D (j n ω)
  let F (n : ℕ) (z : Ω × X) := R (j n z.1) z.2
  have hF (n : ℕ) : Measurable (F n) := by
    apply Measurable.find
      (f := fun i (z : Ω × X) => R i z.2)
      (p := fun i z => dist (U z.1) (D i) < ε n)
    · exact fun i => (hR i).comp measurable_snd
    · intro i
      exact measurableSet_lt ((hU.comp measurable_fst).dist measurable_const) measurable_const
  let u (z : Ω × X) := F 0 z + ∑' n, (F (n + 1) z - F n z)
  have hu : Measurable u := (hF 0).add (Measurable.tsum fun n => (hF (n + 1)).sub (hF n))
  refine ⟨u, hu, fun ω => series_rep μ (U ω) (fun n => A n ω)
    (fun n x => F n (ω, x)) (fun n => hRD (j n ω)) ?_ ?_⟩
  · rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    rw [dist_comm]
    exact (Nat.find_spec (hex n ω)).le
  · have hac (n : ℕ) : dist (U ω) (A n ω) < ε n := Nat.find_spec (hex n ω)
    have hε : Summable ε := summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (((summable_nat_add_iff 1).mpr hε).add hε)
    rw [← dist_eq_norm]
    exact (dist_triangle_left _ _ (U ω)).trans (add_le_add (hac _).le (hac _).le)

private theorem events {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (U : Ω → Lp ℝ 2 μ)
    (u : Ω × X → ℝ) (hu : Measurable u) (hrep : ∀ ω, (fun x => u (ω, x)) =ᵐ[μ] U ω)
    (P : Set ℝ) (hP : MeasurableSet P) : MeasurableSet {ω | ∀ᵐ x ∂μ, U ω x ∈ P} := by
  let S := u ⁻¹' Pᶜ
  have hmeas := measurable_measure_prodMk_left (ν := μ) (hu hP.compl)
  have hset : {ω | ∀ᵐ x ∂μ, U ω x ∈ P} =
      {ω | μ (Prod.mk ω ⁻¹' S) = (0 : ℝ≥0∞)} := by
    ext ω
    change (∀ᵐ x ∂μ, U ω x ∈ P) ↔ μ {x | u (ω, x) ∉ P} = 0
    rw [← ae_iff]
    apply eventually_congr
    filter_upwards [hrep ω] with x hx
    rw [hx]
  rw [hset]
  exact measurableSet_eq_fun hmeas measurable_const

end OMA.X_mo_336283

open OMA.X_mo_336283 in
theorem OMA.solution : type_of% @OMA.S_mo_336283.main := by
  intro Ω X mΩ mX μ hμ hsep U hU
  obtain ⟨u, hu, hrep⟩ := joint_rep μ U hU
  exact ⟨⟨u, hu, hrep⟩, events μ U u hu hrep (Set.Ici 0) measurableSet_Ici,
    fun c => events μ U u hu hrep (Set.Iio c) measurableSet_Iio⟩
