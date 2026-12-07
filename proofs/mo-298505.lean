import OMAStatements.S_mo_298505
import Mathlib

/-!
# MathOverflow 298505: expected vs. sample time averages of a regenerative process

Take cycle lengths `L k = 2 ^ (k * (k + 7))`, so `L (k + 1) = 2 ^ (2k + 8) · L k`.

* Marginals: for each `t`, `path L ω t` is the label of the cycle covering `⌊t⌋`. That cycle index
  depends only on the levels, and the labels are independent fair bits (Fubini). So
  `E f(X_t) = (f 0 + f 1) / 2`, and the expected time averages are constant.
* Samples: let `E k` be the event that the first `4 ^ (k + 2)` levels are all `≤ k`. Its probability
  is at most `(1 - 2^{-(k+2)})^{4^{k+2}} ≤ exp(-2^{k+2}) ≤ 2^{-k}`, so by Borel–Cantelli almost surely
  it fails for all large `k`. Then the first cycle `j` with level `≥ k + 1` has `j < 4^{k+2}`, and all
  earlier cycles have length `≤ L k`. So that cycle is at least 16 times longer than everything
  before it. At its end the time average is within `1/16` of its label (0 or 1), hence at distance
  `≥ 1/4` from `1/2`. Since this happens at arbitrarily late times, the average does not tend to `1/2`.
-/
namespace OMA.M298505

open MeasureTheory ProbabilityTheory Set Filter OMA.S_mo_298505
open scoped Topology BoundedContinuousFunction

/-! ## The cycle lengths -/

def Lf (k : ℕ) : ℕ := 2 ^ (k * (k + 7))

lemma Lf_succ (k : ℕ) : Lf (k + 1) = 2 ^ (2 * k + 8) * Lf k := by
  unfold Lf; rw [← pow_add]; congr 1; ring

lemma Lf_pos (k : ℕ) : 0 < Lf k := by unfold Lf; positivity

lemma Lf_mono : StrictMono Lf := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [Lf_succ]
  have h1 := Lf_pos k
  have h2 : 2 ≤ 2 ^ (2 * k + 8) := Nat.le_self_pow (by omega) 2
  nlinarith

lemma Lf_ge (k : ℕ) : k ≤ Lf k := by
  have h1 : k ≤ k * (k + 7) := by nlinarith
  have h2 := Nat.lt_two_pow_self (n := k * (k + 7))
  unfold Lf; omega

/-! ## Cycles and slots -/

lemma start_succ (L : ℕ → ℕ) (u : Levels) (j : ℕ) :
    start L u (j + 1) = start L u j + L (u j) := Finset.sum_range_succ _ _

lemma start_mono (L : ℕ → ℕ) (u : Levels) : Monotone (start L u) := by
  intro a b hab
  unfold start
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hab)

lemma le_start (L : ℕ → ℕ) (hL : ∀ n, 0 < L n) (u : Levels) (j : ℕ) : j ≤ start L u j := by
  induction j with
  | zero => simp [start]
  | succ j ih => rw [start_succ]; have := hL (u j); omega

lemma slot_eq (L : ℕ → ℕ) (hL : ∀ n, 0 < L n) (u : Levels) (j n : ℕ)
    (h1 : start L u j ≤ n) (h2 : n < start L u (j + 1)) : slot L u n = j := by
  unfold slot
  rw [Nat.findGreatest_eq_iff]
  refine ⟨(le_start L hL u j).trans h1, fun _ => h1, fun k hk _ hle => ?_⟩
  have := start_mono L u (show j + 1 ≤ k by omega)
  omega

lemma path_eq (L : ℕ → ℕ) (hL : ∀ n, 0 < L n) (ω : Sample) (j : ℕ) (t : ℝ)
    (h1 : (start L ω.1 j : ℝ) ≤ t) (h2 : t < start L ω.1 (j + 1)) :
    path L ω t = if ω.2 j then 1 else 0 := by
  have ht : 0 ≤ t := le_trans (Nat.cast_nonneg _) h1
  have a1 : start L ω.1 j ≤ ⌊t⌋₊ := Nat.le_floor h1
  have a2 : ⌊t⌋₊ < start L ω.1 (j + 1) := (Nat.floor_lt ht).2 h2
  unfold path
  rw [slot_eq L hL ω.1 j _ a1 a2]

lemma path_nonneg (L : ℕ → ℕ) (ω : Sample) (t : ℝ) : 0 ≤ path L ω t := by
  unfold path; split_ifs <;> norm_num

lemma path_le_one (L : ℕ → ℕ) (ω : Sample) (t : ℝ) : path L ω t ≤ 1 := by
  unfold path; split_ifs <;> norm_num

lemma path_meas (L : ℕ → ℕ) (ω : Sample) : Measurable (path L ω) := by
  show Measurable ((fun n : ℕ => if ω.2 (slot L ω.1 n) then (1 : ℝ) else 0) ∘ Nat.floor)
  exact measurable_from_nat.comp Nat.measurable_floor

lemma path_ii (L : ℕ → ℕ) (ω : Sample) (a b : ℝ) : IntervalIntegrable (path L ω) volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun (path_meas L ω).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  simp only [Real.norm_eq_abs, abs_one]
  rw [abs_of_nonneg (path_nonneg L ω t)]
  exact path_le_one L ω t

lemma integral_cycle (L : ℕ → ℕ) (hL : ∀ n, 0 < L n) (ω : Sample) (j : ℕ) :
    ∫ t in (start L ω.1 j : ℝ)..(start L ω.1 (j + 1) : ℝ), path L ω t =
      (if ω.2 j then 1 else 0) * (L (ω.1 j) : ℝ) := by
  have hle : (start L ω.1 j : ℝ) ≤ start L ω.1 (j + 1) := by
    exact_mod_cast start_mono L ω.1 (Nat.le_succ j)
  rw [intervalIntegral.integral_congr_ae (g := fun _ => (if ω.2 j then (1 : ℝ) else 0))]
  · rw [intervalIntegral.integral_const, smul_eq_mul, start_succ]; push_cast; ring
  · have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (start L ω.1 (j + 1) : ℝ) := by
      rw [ae_iff]; simp
    filter_upwards [hne] with t ht hmem
    rw [uIoc_of_le hle] at hmem
    exact path_eq L hL ω j t hmem.1.le (lt_of_le_of_ne hmem.2 ht)

lemma avg_far (L : ℕ → ℕ) (hL : ∀ n, 0 < L n) (ω : Sample) (j : ℕ)
    (hdom : 16 * start L ω.1 j ≤ L (ω.1 j)) :
    1 / 4 ≤ |avg (path L ω) ((start L ω.1 (j + 1) : ℕ) : ℝ) - 1 / 2| := by
  set S : ℝ := ((start L ω.1 j : ℕ) : ℝ) with hSdef
  set ℓ : ℝ := ((L (ω.1 j) : ℕ) : ℝ) with hℓdef
  have hT : (start L ω.1 (j + 1) : ℝ) = S + ℓ := by rw [start_succ]; push_cast; rfl
  have hS0 : 0 ≤ S := Nat.cast_nonneg _
  have hℓ : 0 < ℓ := by rw [hℓdef]; exact_mod_cast hL _
  have hdom' : 16 * S ≤ ℓ := by rw [hSdef, hℓdef]; exact_mod_cast hdom
  have hsplit : ∫ t in (0 : ℝ)..(start L ω.1 (j + 1) : ℝ), path L ω t =
      (∫ t in (0 : ℝ)..S, path L ω t) + (if ω.2 j then 1 else 0) * ℓ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (path_ii L ω 0 S) (path_ii L ω _ _),
      integral_cycle L hL ω j]
  have hA0 : 0 ≤ ∫ t in (0 : ℝ)..S, path L ω t :=
    intervalIntegral.integral_nonneg hS0 (fun t _ => path_nonneg L ω t)
  have hA1 : ∫ t in (0 : ℝ)..S, path L ω t ≤ S := by
    have := intervalIntegral.integral_mono_on hS0 (path_ii L ω 0 S) intervalIntegrable_const
      (fun t _ => path_le_one L ω t)
    simpa using this
  unfold avg
  rw [hsplit, hT]
  set A := ∫ t in (0 : ℝ)..S, path L ω t
  have hpos : 0 < S + ℓ := by linarith
  split_ifs
  · have : 3 / 4 ≤ (A + 1 * ℓ) / (S + ℓ) := by rw [le_div_iff₀ hpos]; nlinarith
    rw [le_abs]; left; linarith
  · have : (A + 0 * ℓ) / (S + ℓ) ≤ 1 / 4 := by rw [div_le_iff₀ hpos]; nlinarith
    rw [le_abs]; right; linarith

/-! ## Borel–Cantelli -/

def E (k : ℕ) : Set Levels := Set.pi (↑(Finset.range (4 ^ (k + 2)))) (fun _ => Iio (k + 1))

lemma half_val : ((half : unitInterval) : ℝ) = 1 / 2 := rfl

lemma real_bound (k : ℕ) : (1 - (1 / 2 : ℝ) ^ (k + 2)) ^ (4 ^ (k + 2)) ≤ (1 / 2 : ℝ) ^ k := by
  set q : ℝ := (1 / 2) ^ (k + 2) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h1 : (1 - q) ^ (4 ^ (k + 2)) ≤ (Real.exp (-q)) ^ (4 ^ (k + 2)) :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-q)]) _
  rw [← Real.exp_nat_mul] at h1
  have hm : ((4 ^ (k + 2) : ℕ) : ℝ) * (-q) = -(2 : ℝ) ^ (k + 2) := by
    rw [hq]; push_cast; rw [mul_neg, ← mul_pow]; norm_num
  rw [hm] at h1
  have h2 : Real.exp (-(2 : ℝ) ^ (k + 2)) ≤ (1 / 2 : ℝ) ^ k := by
    rw [Real.exp_neg]
    have := Real.add_one_le_exp ((2 : ℝ) ^ (k + 2))
    rw [inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    calc ((1 / 2 : ℝ) ^ k)⁻¹ = 2 ^ k := by rw [one_div, inv_pow, inv_inv]
      _ ≤ 2 ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ _ := by linarith
  linarith

lemma half_ne_zero : (half : unitInterval) ≠ 0 := by
  intro h
  have := congrArg Subtype.val h
  norm_num [half] at this

lemma measure_E (k : ℕ) : levels (E k) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
  unfold E levels
  rw [Measure.infinitePi_pi (fun _ : ℕ => lawLevel) (fun _ _ => measurableSet_Iio), Finset.prod_const, Finset.card_range]
  have hsing : lawLevel {k + 1} = ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2)) := by
    unfold lawLevel
    rw [geometricMeasure_singleton half_ne_zero, half_val]
    congr 1; ring
  have hun : lawLevel (Iio (k + 1)) + lawLevel {k + 1} ≤ 1 := by
    rw [← measure_union (Set.disjoint_singleton_right.2 (by simp)) (measurableSet_singleton _)]
    exact prob_le_one
  have hnn : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ (k + 2) :=
    sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
  have h1 : lawLevel (Iio (k + 1)) ≤ ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ (k + 2)) := by
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, ← hsing]
    exact ENNReal.le_sub_of_add_le_right (measure_ne_top _ _) hun
  calc _ ≤ (ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ (k + 2))) ^ (4 ^ (k + 2)) :=
        pow_le_pow_left₀ bot_le h1 _
    _ = ENNReal.ofReal ((1 - (1 / 2 : ℝ) ^ (k + 2)) ^ (4 ^ (k + 2))) := by
        rw [ENNReal.ofReal_pow hnn]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (real_bound k)

lemma ae_good : ∀ᵐ u ∂levels, ∀ᶠ k in atTop, u ∉ E k := by
  apply ae_eventually_notMem
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum measure_E)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) summable_geometric_two]
  exact ENNReal.ofReal_ne_top

/-! ## The sample averages do not converge -/

lemma not_tendsto (ω : Sample) (hω : ∀ᶠ k in atTop, ω.1 ∉ E k) :
    ¬ Tendsto (avg (path Lf ω)) atTop (𝓝 (1 / 2)) := by
  intro h
  have hev : ∀ᶠ t in atTop, |avg (path Lf ω) t - 1 / 2| < 1 / 4 := by
    have := (Metric.tendsto_nhds.1 h) (1 / 4) (by norm_num)
    simpa [Real.dist_eq] using this
  obtain ⟨R, hR⟩ := eventually_atTop.1 hev
  obtain ⟨K, hK⟩ := eventually_atTop.1 hω
  set k := max K ⌈R⌉₊ with hkdef
  have hk : ω.1 ∉ E k := hK k (le_max_left _ _)
  have hk' : ∃ i, i < 4 ^ (k + 2) ∧ k + 1 ≤ ω.1 i := by
    simp only [E, Set.mem_pi, Finset.coe_range, Set.mem_Iio, not_forall, not_lt] at hk
    obtain ⟨i, hi, hik⟩ := hk
    exact ⟨i, hi, hik⟩
  have hex : ∃ i, k + 1 ≤ ω.1 i := by
    obtain ⟨i, -, hi⟩ := hk'; exact ⟨i, hi⟩
  classical
  set j := Nat.find hex with hjdef
  have hj : k + 1 ≤ ω.1 j := Nat.find_spec hex
  have hjm : j < 4 ^ (k + 2) := by
    obtain ⟨i, hi, hik⟩ := hk'
    exact lt_of_le_of_lt (Nat.find_min' hex hik) hi
  have hprev : ∀ i < j, ω.1 i ≤ k := fun i hi => by
    have := Nat.find_min hex hi; omega
  have hstart : start Lf ω.1 j ≤ j * Lf k := by
    unfold start
    calc _ ≤ ∑ i ∈ Finset.range j, Lf k :=
          Finset.sum_le_sum fun i hi => Lf_mono.monotone (hprev i (Finset.mem_range.1 hi))
      _ = _ := by simp
  have hLj : Lf (k + 1) ≤ Lf (ω.1 j) := Lf_mono.monotone hj
  rw [Lf_succ] at hLj
  have h4 : (4 : ℕ) ^ (k + 2) = 2 ^ (2 * (k + 2)) := by rw [pow_mul]; norm_num
  have h16 : 16 * j ≤ 2 ^ (2 * k + 8) := by
    have e : (2 : ℕ) ^ (2 * k + 8) = 2 ^ 4 * 2 ^ (2 * (k + 2)) := by
      rw [← pow_add]; congr 1; ring
    rw [e, ← h4]; norm_num; omega
  have hdom : 16 * start Lf ω.1 j ≤ Lf (ω.1 j) :=
    calc 16 * start Lf ω.1 j ≤ 16 * (j * Lf k) := Nat.mul_le_mul_left _ hstart
      _ = (16 * j) * Lf k := by ring
      _ ≤ 2 ^ (2 * k + 8) * Lf k := Nat.mul_le_mul_right _ h16
      _ ≤ _ := hLj
  have hfar := avg_far Lf Lf_pos ω j hdom
  have hT : R ≤ (start Lf ω.1 (j + 1) : ℝ) := by
    have h1 : ⌈R⌉₊ ≤ k := le_max_right _ _
    have h2 : k ≤ Lf k := Lf_ge k
    have h3 : Lf k ≤ Lf (ω.1 j) := Lf_mono.monotone (by omega)
    have h5 : Lf (ω.1 j) ≤ start Lf ω.1 (j + 1) := by rw [start_succ]; omega
    calc R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
      _ ≤ _ := by exact_mod_cast (h1.trans (h2.trans (h3.trans h5)))
  have := hR _ hT
  linarith

/-! ## Marginals -/

lemma start_meas (L : ℕ → ℕ) (k : ℕ) : Measurable (fun u : Levels => start L u k) := by
  induction k with
  | zero => simp only [start, Finset.range_zero, Finset.sum_empty]; exact measurable_const
  | succ k ih =>
    have e : (fun u : Levels => start L u (k + 1)) = fun u => start L u k + L (u k) :=
      funext fun u => start_succ L u k
    rw [e]
    exact (measurable_of_countable (fun p : ℕ × ℕ => p.1 + p.2)).comp
      (ih.prodMk ((measurable_from_nat (f := L)).comp (measurable_pi_apply k)))

lemma slot_meas (L : ℕ → ℕ) (n : ℕ) : Measurable (fun u : Levels => slot L u n) := by
  unfold slot
  apply measurable_findGreatest
  intro k _
  exact measurableSet_le (start_meas L k) measurable_const

lemma path_meas_ω (L : ℕ → ℕ) (t : ℝ) : Measurable (fun ω : Sample => path L ω t) := by
  unfold path
  have h : Measurable (fun p : ℕ × Labels => if p.2 p.1 then (1 : ℝ) else 0) := by
    apply measurable_from_prod_countable_right
    intro s
    exact (measurable_of_countable (fun c : Bool => if c then (1 : ℝ) else 0)).comp
      (measurable_pi_apply s)
  exact h.comp (((slot_meas L _).comp measurable_fst).prodMk measurable_snd)

lemma bool_integral (g : Bool → ℝ) : ∫ c, g c ∂lawLabel = (g false + g true) / 2 := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  unfold lawLabel
  rw [bernoulliMeasure_real_apply_of_mem_of_notMem half (measurableSet_singleton true)
      (mem_singleton _) (by simp),
    bernoulliMeasure_real_apply_of_notMem_of_mem half (measurableSet_singleton false)
      (by simp) (mem_singleton _)]
  simp [half_val]
  ring

lemma marginal (L : ℕ → ℕ) (f : ℝ →ᵇ ℝ) (t : ℝ) :
    ∫ ω, f (path L ω t) ∂samples = (f 0 + f 1) / 2 := by
  have hm : Measurable (fun ω : Sample => f (path L ω t)) :=
    f.continuous.measurable.comp (path_meas_ω L t)
  have hint : Integrable (fun ω : Sample => f (path L ω t)) (levels.prod labels) :=
    Integrable.of_bound hm.aestronglyMeasurable ‖f‖ (ae_of_all _ fun ω => f.norm_coe_le_norm _)
  unfold samples
  rw [integral_prod _ hint]
  have inner : ∀ u : Levels, ∫ b, f (path L (u, b) t) ∂labels = (f 0 + f 1) / 2 := by
    intro u
    have h := integral_map (μ := labels) (φ := fun b : Labels => b (slot L u ⌊t⌋₊))
      (f := fun c : Bool => f (if c then 1 else 0)) (measurable_pi_apply _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable
    have hmap : labels.map (fun b : Labels => b (slot L u ⌊t⌋₊)) = lawLabel := by
      unfold labels; exact Measure.infinitePi_map_eval (fun _ : ℕ => lawLabel) _
    rw [hmap, bool_integral] at h
    simp only [path]
    rw [← h]
    simp
  simp_rw [inner]
  simp

/-! ## The counterexample -/

def idf : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
  ⟨fun x => max 0 (min x 1), by fun_prop⟩ 1 (by
    intro x y
    simp only [ContinuousMap.coe_mk, Real.dist_eq]
    have h1 := le_max_left 0 (min x 1)
    have h2 : max 0 (min x 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
    have h3 := le_max_left 0 (min y 1)
    have h4 : max 0 (min y 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
    rw [abs_le]; constructor <;> linarith)

lemma idf0 : idf 0 = 0 := by change max (0 : ℝ) (min 0 1) = 0; norm_num
lemma idf1 : idf 1 = 1 := by change max (0 : ℝ) (min 1 1) = 1; norm_num

theorem main_proof : type_of% @OMA.S_mo_298505.main := by
  refine ⟨Lf, Lf_mono, Lf_pos, fun f => ⟨marginal Lf f, ?_⟩, ?_⟩
  · have e : (fun s => ∫ ω, f (path Lf ω s) ∂samples) = fun _ => (f 0 + f 1) / 2 :=
      funext (marginal Lf f)
    rw [e]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    unfold avg
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp
  · refine ⟨idf, idf0, idf1, ?_⟩
    have hae : ∀ᵐ ω ∂samples, ∀ᶠ k in atTop, ω.1 ∉ E k := by
      unfold samples
      exact (measurePreserving_fst (μ := levels) (ν := labels)).quasiMeasurePreserving.ae ae_good
    filter_upwards [hae] with ω hω
    rw [idf0, idf1, show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num]
    have e : (fun t => idf (path Lf ω t)) = path Lf ω := funext fun t => by
      unfold path; split_ifs <;> simp [idf0, idf1]
    rw [e]
    exact not_tendsto ω hω

end OMA.M298505

theorem OMA.solution : type_of% @OMA.S_mo_298505.main := OMA.M298505.main_proof
