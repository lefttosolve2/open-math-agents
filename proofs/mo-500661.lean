import OMAStatements.S_mo_500661

open Filter MeasureTheory
open scoped Topology BigOperators ENNReal NNReal lp
open OMA.S_mo_500661

lemma moBoundInt {H : Type*} [TopologicalSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
    (ν : ProbabilityMeasure H) {f : H → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ x, ‖f x‖ ≤ M) : Integrable f (ν : Measure H) :=
  (integrable_const M).mono' hf.aestronglyMeasurable (Eventually.of_forall hM)

lemma moTest {ι H : Type*} [Preorder ι] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] {μs : ι → ProbabilityMeasure H} {μ : ProbabilityMeasure H}
    (hw : WeakTestsConverge μs μ) {f : WeakSpace ℝ H → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ w, ‖f w‖ ≤ M) :
    Tendsto (fun i => ∫ x, f (toWeakSpace ℝ H x) ∂(μs i : Measure H)) atTop
      (𝓝 (∫ x, f (toWeakSpace ℝ H x) ∂(μ : Measure H))) := by
  let g := BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ (2*M) (fun x y =>
    (dist_le_norm_add_norm (f x) (f y)).trans (by linarith [hM x, hM y]))
  exact hw g

section
variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def moProj (b : J → H) (s : Finset J) (w : WeakSpace ℝ H) : H :=
  ∑ j ∈ s, inner ℝ (b j) ((toWeakSpace ℝ H).symm w) • b j

lemma moProjCont (b : J → H) (s : Finset J) : Continuous (moProj b s) := by
  unfold moProj
  apply continuous_finsetSum _
  intro j hj
  have h : Continuous (fun w : WeakSpace ℝ H => inner ℝ (b j) ((toWeakSpace ℝ H).symm w)) :=
    WeakBilin.eval_continuous ((topDualPairing ℝ H).flip) (innerSL ℝ (b j))
  exact h.smul continuous_const

lemma moProjPyth (b : J → H) (hb : Orthonormal ℝ b) (s : Finset J) (x : H) :
    ‖x‖ ^ 2 = ‖moProj b s (toWeakSpace ℝ H x)‖ ^ 2 + ‖x - moProj b s (toWeakSpace ℝ H x)‖ ^ 2 := by
  let p := moProj b s (toWeakSpace ℝ H x)
  have hp : inner ℝ p (x-p) = 0 := by
    dsimp [p, moProj]
    simp only [LinearEquiv.symm_apply_apply]
    rw [sum_inner]
    apply Finset.sum_eq_zero
    intro j hj
    rw [real_inner_smul_left, inner_sub_right, hb.inner_right_sum _ hj, sub_self, mul_zero]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p (x-p) hp
  rw [add_sub_cancel] at h
  simpa only [pow_two] using h

lemma moProjLimit (b : HilbertBasis J ℝ H) (x : H) :
    Tendsto (fun s : Finset J => moProj b s (toWeakSpace ℝ H x)) atTop (𝓝 x) := by
  simpa only [moProj, LinearEquiv.symm_apply_apply, b.repr_apply_apply, HasSum,
    SummationFilter.unconditional_filter] using b.hasSum_repr x

lemma moCount [TopologicalSpace.SeparableSpace H] {b : J → H} (hb : Orthonormal ℝ b) : Countable J := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (b i) (1/2)) ?_
    (fun _ => Metric.isOpen_ball) (fun _ => Metric.nonempty_ball.mpr (by norm_num))
  intro i j hij
  refine Set.disjoint_left.mpr fun x hxi hxj => ?_
  have hd := dist_triangle_left (b i) (b j) x
  have hc : dist (b i) (b j) ^ 2 = 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, hb.1 i, hb.1 j, hb.2 hij]
    norm_num
  rw [Metric.mem_ball] at hxi hxj
  have hlt : dist (b i) (b j) < 1 := by linarith
  nlinarith [dist_nonneg (x := b i) (y := b j)]

lemma moGeometric {N p r q d : ℝ} (hN : 0 ≤ N) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hq : q ≤ p) (hd : 0 < d) (h : N^2 = p^2+r^2) : r ≤ d * N + (N-q)/d := by
  have hpN : p ≤ N := (sq_le_sq₀ hp hN).1 (by nlinarith [sq_nonneg r])
  have hdiff : 0 ≤ N-q := sub_nonneg.mpr (hq.trans hpN)
  have h₁ : r^2 ≤ 2 * N * (N-q) := by
    nlinarith [sq_nonneg (N-p), mul_nonneg hN (sub_nonneg.mpr hq)]
  have h₂ : (d*r)^2 ≤ (d^2*N + (N-q))^2 := by
    nlinarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg d), sq_nonneg (d^2*N), sq_nonneg (N-q)]
  have h₃ := (sq_le_sq₀ (mul_nonneg hd.le hr) (add_nonneg (mul_nonneg (sq_nonneg d) hN) hdiff)).1 h₂
  have h₄ : (N-q)/d*d = N-q := div_mul_cancel₀ _ hd.ne'
  apply (le_of_mul_le_mul_right ?_ hd)
  nlinarith

variable [MeasurableSpace H] [BorelSpace H]

lemma moClipBound (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : ‖min (n : ℝ) r‖ ≤ (n : ℝ) := by
  rw [Real.norm_of_nonneg (le_min (by positivity) hr)]
  exact min_le_left _ _

lemma moApproxNorm [TopologicalSpace.SeparableSpace H] (b : HilbertBasis J ℝ H)
    (μ : ProbabilityMeasure H) (hint : Integrable (fun x : H => ‖x‖) (μ : Measure H))
    {η : ℝ} (hη : 0 < η) :
    ∃ t : ℕ × Finset J, (∫ x : H, ‖x‖ ∂(μ : Measure H)) -
        (∫ x : H, min (t.1 : ℝ) ‖moProj b t.2 (toWeakSpace ℝ H x)‖ ∂(μ : Measure H)) < η := by
  classical
  have : Countable J := moCount b.orthonormal
  have : (atTop : Filter (Finset J)).IsCountablyGenerated :=
    (atTop_basis : (atTop : Filter (Finset J)).HasBasis _ _).isCountablyGenerated
  let q (t : ℕ × Finset J) (x : H) := min (t.1 : ℝ) ‖moProj b t.2 (toWeakSpace ℝ H x)‖
  have hc (t : ℕ × Finset J) : Continuous (q t) :=
    continuous_const.min ((moProjCont b t.2).comp (toWeakSpaceCLM ℝ H).continuous).norm
  have hle (s : Finset J) (x : H) : ‖moProj b s (toWeakSpace ℝ H x)‖ ≤ ‖x‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg x)).mp ?_
    nlinarith [moProjPyth b b.orthonormal s x, sq_nonneg ‖x - moProj b s (toWeakSpace ℝ H x)‖]
  have hb (t : ℕ × Finset J) (x : H) : ‖q t x‖ ≤ ‖x‖ := by
    change ‖min (t.1 : ℝ) ‖moProj b t.2 (toWeakSpace ℝ H x)‖‖ ≤ ‖x‖
    rw [Real.norm_of_nonneg (le_min (by positivity) (norm_nonneg _))]
    exact (min_le_right _ _).trans (hle t.2 x)
  have ht (x : H) : Tendsto (fun t => q t x) atTop (𝓝 ‖x‖) := by
    have hS : Tendsto (fun t : ℕ × Finset J => t.2) atTop atTop :=
      tendsto_atTop.2 fun s => eventually_atTop.2 ⟨(0, s), fun t ht => ht.2⟩
    have hlim := (moProjLimit b x).norm.comp hS
    refine hlim.congr' ?_
    obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
    refine eventually_atTop.2 ⟨(n, ∅), fun t ht => ?_⟩
    change ‖moProj b t.2 (toWeakSpace ℝ H x)‖ = q t x
    exact (min_eq_right ((hle t.2 x).trans (hn.trans (by exact_mod_cast ht.1)))).symm
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := (μ : Measure H))
    (F := q) (f := fun x => ‖x‖) (fun x => ‖x‖)
    (Eventually.of_forall fun t => (hc t).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall (hb t)) hint (Eventually.of_forall ht)
  have he := (tendsto_const_nhds.sub hlim).eventually_lt_const (show (∫ x : H, ‖x‖ ∂(μ : Measure H)) -
      (∫ x : H, ‖x‖ ∂(μ : Measure H)) < η by simpa using hη)
  exact he.exists

lemma moLipError (b : HilbertBasis J ℝ H) (t : ℕ × Finset J)
    (ν : ProbabilityMeasure H) (hn : Integrable (fun x : H => ‖x‖) (ν : Measure H))
    {f : H → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M)
    {d : ℝ} (hd : 0 < d) :
    let P := fun x => moProj b t.2 (toWeakSpace ℝ H x)
    let q := fun x => min (t.1 : ℝ) ‖P x‖
    let m := ∫ x : H, ‖x‖ ∂(ν : Measure H)
    dist (∫ x, f x ∂(ν : Measure H)) (∫ x, f (P x) ∂(ν : Measure H)) ≤
      (L : ℝ) * (d*m + (m - ∫ x, q x ∂(ν : Measure H))/d) := by
  dsimp only
  let P := fun x => moProj b t.2 (toWeakSpace ℝ H x)
  let q := fun x => min (t.1 : ℝ) ‖P x‖
  let g := fun x : H => d * ‖x‖ + (‖x‖ - q x) / d
  have hP : Continuous P := (moProjCont b t.2).comp (toWeakSpaceCLM ℝ H).continuous
  have hq := moBoundInt ν (f := q) (continuous_const.min hP.norm) (fun x => moClipBound t.1 (norm_nonneg (P x)))
  have hf' := moBoundInt ν hf.continuous hM
  have hfp : Integrable (fun x => f (P x)) (ν : Measure H) :=
    moBoundInt ν (hf.continuous.comp hP) (fun x => hM (P x))
  change dist (∫ x, f x ∂(ν : Measure H)) (∫ x, f (P x) ∂(ν : Measure H)) ≤ _
  rw [dist_eq_norm, ← integral_sub hf' hfp]
  have hg : Integrable g (ν : Measure H) :=
    (hn.const_mul d).add ((hn.sub hq).div_const d)
  have h := norm_integral_le_of_norm_le (f := fun x => f x - f (P x)) (hg.const_mul (L : ℝ))
    (Eventually.of_forall fun x => by
      rw [← dist_eq_norm]
      refine (hf.dist_le_mul x (P x)).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
      rw [dist_eq_norm]
      exact moGeometric (norm_nonneg x) (norm_nonneg _) (norm_nonneg _) (min_le_right _ _) hd
        (moProjPyth b b.orthonormal t.2 x))
  have hsplit : (∫ x, g x ∂(ν : Measure H)) = (∫ x : H, d * ‖x‖ ∂(ν : Measure H)) +
      (∫ x : H, (‖x‖ - q x)/d ∂(ν : Measure H)) :=
    integral_add (hn.const_mul d) ((hn.sub hq).div_const d)
  have hsub : (∫ x : H, ‖x‖ - q x ∂(ν : Measure H)) =
      (∫ x : H, ‖x‖ ∂(ν : Measure H)) - (∫ x, q x ∂(ν : Measure H)) := integral_sub hn hq
  rw [integral_const_mul, hsplit, integral_const_mul, integral_div, hsub] at h
  exact h

lemma moLipLimit [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {μs : ι → ProbabilityMeasure H} {μ : ProbabilityMeasure H}
    (hw : WeakTestsConverge μs μ) (hm : MeanNormsConverge μs μ)
    {f : H → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) :
    Tendsto (fun i => ∫ x, f x ∂(μs i : Measure H)) atTop (𝓝 (∫ x, f x ∂(μ : Measure H))) := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℝ H
  let m (ν : ProbabilityMeasure H) := ∫ x : H, ‖x‖ ∂(ν : Measure H)
  let A (ν : ProbabilityMeasure H) := ∫ x, f x ∂(ν : Measure H)
  change Tendsto (fun i => A (μs i)) atTop (𝓝 (A μ))
  apply Metric.tendsto_nhds.2
  intro ε hε
  let B := m μ + 1
  have hB : 0 < B := by
    have h0 : 0 ≤ m μ := integral_nonneg (f := fun x : H => ‖x‖) (fun x => norm_nonneg x)
    dsimp [B]
    linarith
  let C := (L : ℝ) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  let d := ε / (16 * C * B)
  have hd : 0 < d := by dsimp [d]; positivity
  let η := ε*d / (16*C)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨t, ht⟩ := moApproxNorm b μ hm.2.1 hη
  let q (w : WeakSpace ℝ H) := min (t.1 : ℝ) ‖moProj b t.2 w‖
  let Q (ν : ProbabilityMeasure H) := ∫ x, q (toWeakSpace ℝ H x) ∂(ν : Measure H)
  let F (ν : ProbabilityMeasure H) := ∫ x, f (moProj b t.2 (toWeakSpace ℝ H x)) ∂(ν : Measure H)
  have hq : Tendsto (fun i => Q (μs i)) atTop (𝓝 (Q μ)) :=
    moTest hw (f := q) (continuous_const.min (moProjCont b t.2).norm) (fun x => moClipBound t.1 (norm_nonneg (moProj b t.2 x)))
  have hF : Tendsto (fun i => F (μs i)) atTop (𝓝 (F μ)) :=
    moTest hw (hf.continuous.comp (moProjCont b t.2)) (fun x => hM (moProj b t.2 x))
  have hm' : Tendsto (fun i => m (μs i)) atTop (𝓝 (m μ)) := hm.2.2
  have hD : m μ - Q μ < η := ht
  have hB' : m μ < B := by dsimp [B]; linarith
  have herr (ν : ProbabilityMeasure H) (hν : Integrable (fun x : H => ‖x‖) (ν : Measure H))
      (h1 : m ν ≤ B) (h2 : m ν - Q ν ≤ 2*η) : dist (A ν) (F ν) < ε/3 := by
    refine (moLipError b t ν hν hf hM hd).trans_lt ?_
    change (L : ℝ) * (d * m ν + (m ν - Q ν) / d) < ε/3
    have heq : C * (d * B + (2*η)/d) = 3*ε/16 := by
      dsimp [η, d]
      field_simp
      ring
    calc
      _ ≤ (L : ℝ) * (d * B + (2*η)/d) := by gcongr
      _ ≤ C * (d * B + (2*η)/d) := by gcongr; dsimp [C]; linarith
      _ < ε/3 := by rw [heq]; linarith
  have he := herr μ hm.2.1 hB'.le (by linarith)
  filter_upwards [hm'.eventually_lt_const hB', (hm'.sub hq).eventually_lt_const (show m μ - Q μ < 2*η by linarith),
    Metric.tendsto_nhds.1 hF (ε/3) (by positivity)] with i hi hdi hfi
  have he' := herr (μs i) (hm.1 i) hi.le hdi.le
  have htr := dist_triangle (A (μs i)) (F (μs i)) (A μ)
  have htr' := dist_triangle (F (μs i)) (F μ) (A μ)
  rw [dist_comm (F μ) (A μ)] at htr'
  linarith
end

lemma moSupApprox {H : Type*} [MetricSpace H] (f : BoundedContinuousFunction H ℝ) :
    ∃ (q : ℕ → H → ℝ), (∀ n : ℕ, LipschitzWith (n : ℝ≥0) (q n)) ∧
      (∀ n x, f x ≤ q n x ∧ ‖q n x‖ ≤ ‖f‖) ∧
      (∀ x, Tendsto (fun n => q n x) atTop (𝓝 (f x))) := by
  classical
  let Q (n : ℕ) (x y : H) := f y - (n : ℝ) * dist x y
  let q (n : ℕ) (x : H) := ⨆ y, Q n x y
  have htop (n : ℕ) (x y : H) : Q n x y ≤ ‖f‖ := by
    have hh := f.norm_coe_le_norm y
    have h' := Real.le_norm_self (f y)
    dsimp [Q]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (dist_nonneg (x := x) (y := y))]
  have hb (n : ℕ) (x : H) : BddAbove (Set.range (Q n x)) := ⟨_, Set.forall_mem_range.2 (htop n x)⟩
  have hlow (n : ℕ) (x : H) : f x ≤ q n x := by
    have := le_ciSup (hb n x) x
    simpa [Q, q] using this
  have hu (n : ℕ) (x : H) : q n x ≤ ‖f‖ := by
    have : Nonempty H := ⟨x⟩
    exact ciSup_le (htop n x)
  have habs (n : ℕ) (x : H) : ‖q n x‖ ≤ ‖f‖ := by
    rw [Real.norm_eq_abs, abs_le]
    have hh := f.norm_coe_le_norm x
    rw [Real.norm_eq_abs, abs_le] at hh
    exact ⟨hh.1.trans (hlow n x), hu n x⟩
  have lip (n : ℕ) (x y : H) : q n x ≤ q n y + (n : ℝ) * dist x y := by
    have : Nonempty H := ⟨x⟩
    apply ciSup_le
    intro z
    have hh := le_ciSup (hb n y) z
    change Q n y z ≤ q n y at hh
    have ht := mul_le_mul_of_nonneg_left (dist_triangle y x z) (Nat.cast_nonneg (α := ℝ) n)
    rw [dist_comm y x, mul_add] at ht
    dsimp [Q] at *
    linarith
  refine ⟨q, fun n => LipschitzWith.of_dist_le_mul fun x y => ?_, fun n x => ⟨hlow n x, habs n x⟩, ?_⟩
  · rw [Real.dist_eq, abs_le]
    have h₁ := lip n x y
    have h₂ := lip n y x
    rw [dist_comm y x] at h₂
    exact ⟨by push_cast; linarith, by push_cast; linarith⟩
  · intro x
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨δ, hδ, hδf⟩ := Metric.continuousAt_iff.1 f.continuous.continuousAt (ε / 2) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_ge (2 * ‖f‖ / δ)
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hlow n x))]
    have : Nonempty H := ⟨x⟩
    have hest : q n x ≤ f x + ε/2 := by
      apply ciSup_le
      intro y
      by_cases hd : dist y x < δ
      · have h := hδf hd
        rw [Real.dist_eq, abs_lt] at h
        dsimp [Q]
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (dist_nonneg (x := x) (y := y))]
      · have h : 2 * ‖f‖ ≤ (n : ℝ) * dist x y := by
          refine ((div_le_iff₀ hδ).mp hN).trans ?_
          refine mul_le_mul (by exact_mod_cast hn) ?_ hδ.le (by positivity)
          rw [dist_comm]; exact le_of_not_gt hd
        have ht := htop 0 x y
        simp [Q] at ht
        have hh := f.norm_coe_le_norm x
        rw [Real.norm_eq_abs, abs_le] at hh
        dsimp [Q]
        linarith [hh.1]
    linarith

lemma moOfLip {ι H : Type*} [MetricSpace H] [MeasurableSpace H] [BorelSpace H]
    {l : Filter ι} {μs : ι → ProbabilityMeasure H} {μ : ProbabilityMeasure H}
    (h : ∀ (f : H → ℝ) (L : ℝ≥0) (M : ℝ), LipschitzWith L f → (∀ x, ‖f x‖ ≤ M) →
      Tendsto (fun i => ∫ x, f x ∂(μs i : Measure H)) l (𝓝 (∫ x, f x ∂(μ : Measure H)))) :
    Tendsto μs l (𝓝 μ) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  have upper (f : BoundedContinuousFunction H ℝ) (c : ℝ)
      (hc : (∫ x, f x ∂(μ : Measure H)) < c) :
      ∀ᶠ i in l, (∫ x, f x ∂(μs i : Measure H)) < c := by
    obtain ⟨q, hq, hb, ht⟩ := moSupApprox f
    have hlim := tendsto_integral_filter_of_dominated_convergence (μ := (μ : Measure H))
      (F := q) (f := f) (fun _ => ‖f‖)
      (Eventually.of_forall fun n => (hq n).continuous.aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun x => (hb n x).2)
      (integrable_const _) (Eventually.of_forall ht)
    obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hc).exists
    filter_upwards [(h (q n) n ‖f‖ (hq n) (fun x => (hb n x).2)).eventually_lt_const hn] with i hi
    exact (integral_mono (f.integrable _) (moBoundInt (μs i) (hq n).continuous (fun x => (hb n x).2))
      (fun x => (hb n x).1)).trans_lt hi
  intro f
  refine tendsto_order.2 ⟨fun c hc => ?_, upper f⟩
  have heq (ν : ProbabilityMeasure H) : (∫ x, (-f) x ∂(ν : Measure H)) = -∫ x, f x ∂(ν : Measure H) := by
    simp only [BoundedContinuousFunction.neg_apply, integral_neg]
  have he := upper (-f) (-c) (by rw [heq]; linarith)
  filter_upwards [he] with i hi
  rw [heq] at hi
  linarith

universe u v

noncomputable def moMix {E : Type*} [MeasurableSpace E] (x y : E) (a : ℝ)
    (ha : 0 ≤ a) (hb : a ≤ 1) : ProbabilityMeasure E :=
  ⟨ENNReal.ofReal (1-a) • Measure.dirac x + ENNReal.ofReal a • Measure.dirac y, by
    constructor
    simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hb) ha]
    simp⟩

lemma moMixInt {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    (x y : E) (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) (f : E → ℝ) :
    (∫ z, f z ∂(moMix x y a ha hb : Measure E)) = (1-a)*f x + a*f y := by
  have hx : Integrable f (Measure.dirac x) := integrable_dirac (by simp)
  have hy : Integrable f (Measure.dirac y) := integrable_dirac (by simp)
  change (∫ z, f z ∂(_ • Measure.dirac x + _ • Measure.dirac y)) = _
  rw [integral_add_measure (hx.smul_measure (by simp)) (hy.smul_measure (by simp))]
  simp [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal, ha, sub_nonneg.mpr hb, smul_eq_mul]

lemma moMixIntg {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    (x y : E) (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) (f : E → ℝ) :
    Integrable f (moMix x y a ha hb : Measure E) := by
  apply Integrable.add_measure
  all_goals exact (integrable_dirac (by simp)).smul_measure (by simp)

lemma moMixTail {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    (x y : E) (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) (s : Set E) (hs : MeasurableSet s)
    (hy : y ∈ s) (f : E → ℝ≥0∞) :
    ENNReal.ofReal a * f y ≤ ∫⁻ z in s, f z ∂(moMix x y a ha hb : Measure E) := by
  classical
  change _ ≤ ∫⁻ z in s, f z ∂(_ • Measure.dirac x + _ • Measure.dirac y)
  rw [Measure.restrict_add, lintegral_add_measure, Measure.restrict_smul, Measure.restrict_smul,
    restrict_dirac' (a := y) hs, if_pos hy, lintegral_smul_measure (ENNReal.ofReal a), lintegral_dirac]
  exact le_add_self

noncomputable abbrev moSpace := ℓ²(ULift.{u} ℕ, ℝ)
abbrev moIndex := ULift.{v} (ℕ × ℕ)

lemma moInf : ¬ FiniteDimensional ℝ moSpace.{u} := by
  intro h
  have hb : Orthonormal ℝ (fun n : ULift.{u} ℕ => (lp.single (E := fun _ : ULift.{u} ℕ => ℝ) 2 n 1 : moSpace.{u})) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [lp.inner_single_left]
    simp [lp.single_apply, Pi.single_apply]
  have : Finite (ULift.{u} ℕ) := hb.linearIndependent.finite
  exact not_finite (ULift.{u} ℕ)

lemma moSep : TopologicalSpace.SeparableSpace moSpace.{u} := by
  classical
  let e (i : ULift.{u} ℕ) : moSpace.{u} := lp.single 2 i (1 : ℝ)
  let p (s : Finset (ULift.{u} ℕ)) (l : s → ℝ) : moSpace.{u} := ∑ i : s, l i • e i
  let S := ⋃ s, Set.range (p s)
  have hS : TopologicalSpace.IsSeparable S := by
    apply TopologicalSpace.IsSeparable.iUnion
    intro s
    apply TopologicalSpace.isSeparable_range
    unfold p
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  have hd : Dense S := by
    intro x
    have hs := lp.hasSum_single (p := 2) (by norm_num) x
    rw [HasSum, SummationFilter.unconditional_filter] at hs
    refine mem_closure_of_tendsto hs (Eventually.of_forall fun s => Set.mem_iUnion.mpr ⟨s, ?_⟩)
    let k (i : ULift.{u} ℕ) : ℝ := x i
    refine ⟨fun i => k i, ?_⟩
    change (∑ i : s, k i • e i) = _
    calc
      _ = ∑ i ∈ s, k i • e i := Finset.sum_coe_sort s (fun i => k i • e i)
      _ = _ := Finset.sum_congr rfl fun i _ => by
        simpa [e, k] using (lp.single_smul (E := fun _ : ULift.{u} ℕ => ℝ) 2 i (x i) 1).symm
  obtain ⟨c, hc, h⟩ := hS
  exact ⟨c, hc, fun x => closure_minimal h isClosed_closure (hd x)⟩

lemma moCounter {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (e : E) (he : ‖e‖ = 1) :
    ∃ (μs : moIndex.{v} → ProbabilityMeasure E) (μ : ProbabilityMeasure E),
      WeakTestsConverge μs μ ∧ MeanNormsConverge μs μ ∧
        ∀ i, ¬ UniformNormTails μs (Set.Ici i) := by
  let a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ha : ∀ n, 0 < a n := fun n => by dsimp [a]; positivity
  have ha1 : ∀ n, a n ≤ 1 := fun n => by
    dsimp [a]
    apply div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    positivity
  let r : moIndex.{v} → ℝ := fun i => a i.down.1 * ((i.down.2 : ℝ) + 1)
  have hr : ∀ i, 0 ≤ r i := by intro i; dsimp [r]; positivity
  let y : moIndex.{v} → E := fun i => r i • e
  have hy : ∀ i, ‖y i‖ = r i := fun i => by simp [y, norm_smul, he, abs_of_nonneg (hr i)]
  have har : ∀ i : moIndex.{v}, a i.down.2 * r i = a i.down.1 := by
    intro i
    dsimp [a, r]
    field_simp
  let ν : ProbabilityMeasure E := ⟨Measure.dirac 0, inferInstance⟩
  let νs : moIndex.{v} → ProbabilityMeasure E := fun i => moMix 0 (y i) (a i.down.2) (ha _).le (ha1 _)
  have hf : Tendsto (fun i : moIndex.{v} => i.down.1) atTop atTop := tendsto_atTop.2 fun n =>
    eventually_atTop.2 ⟨⟨(n, 0)⟩, fun _ hi => hi.1⟩
  have hs : Tendsto (fun i : moIndex.{v} => i.down.2) atTop atTop := tendsto_atTop.2 fun n =>
    eventually_atTop.2 ⟨⟨(0, n)⟩, fun _ hi => hi.2⟩
  have hat : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨νs, ν, ?_, ?_, ?_⟩
  · intro f
    let z := f (toWeakSpace ℝ E 0)
    have hform (i : moIndex.{v}) : (∫ x, f (toWeakSpace ℝ E x) ∂(νs i : Measure E)) =
        z + a i.down.2 * (f (toWeakSpace ℝ E (y i)) - z) := by
      rw [moMixInt]
      dsimp [z]
      ring
    simp only [hform, show (ν : Measure E) = Measure.dirac 0 from rfl, integral_dirac]
    change Tendsto (fun i => z + a i.down.2 * (f (toWeakSpace ℝ E (y i)) - z)) atTop (𝓝 z)
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hlim := ((hat.comp hs).mul_const (2 * ‖f‖))
    simp only [zero_mul] at hlim
    filter_upwards [hlim.eventually_lt_const hε] with i hi
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg (ha _).le]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (ha _).le) hi
    calc
      |f (toWeakSpace ℝ E (y i)) - z| ≤ |f (toWeakSpace ℝ E (y i))| + |z| := abs_sub _ _
      _ ≤ 2 * ‖f‖ := by
        have h₁ := f.norm_coe_le_norm (toWeakSpace ℝ E (y i))
        have h₂ := f.norm_coe_le_norm (toWeakSpace ℝ E 0)
        dsimp [z]
        rw [Real.norm_eq_abs] at h₁ h₂
        linarith
  · refine ⟨fun i => moMixIntg .., integrable_dirac (by simp), ?_⟩
    have hform (i : moIndex.{v}) : (∫ x : E, ‖x‖ ∂(νs i : Measure E)) = a i.down.1 := by
      rw [moMixInt, hy, norm_zero, mul_zero, zero_add, har]
    simp only [hform, show (ν : Measure E) = Measure.dirac 0 from rfl, integral_dirac, norm_zero]
    exact hat.comp hf
  · intro i h
    have lower (R : ℝ) : ENNReal.ofReal (a i.down.1) ≤
        ⨆ j : {j : moIndex.{v} // j ∈ Set.Ici i},
          ∫⁻ x in {x : E | R ≤ ‖x‖}, ENNReal.ofReal ‖x‖ ∂(νs j.1 : Measure E) := by
      obtain ⟨m, hm⟩ := exists_nat_ge (R / a i.down.1)
      let j : moIndex.{v} := ⟨(i.down.1, max i.down.2 m)⟩
      have hij : i ≤ j := ⟨le_rfl, le_max_left _ _⟩
      have hj : R ≤ r j := by
        have hcast : (m : ℝ) ≤ (j.down.2 : ℝ) := by exact_mod_cast (le_max_right i.down.2 m)
        calc
          R ≤ (m : ℝ) * a i.down.1 := (div_le_iff₀ (ha _)).mp hm
          _ = a i.down.1 * (m : ℝ) := mul_comm _ _
          _ ≤ r j := mul_le_mul_of_nonneg_left (by linarith) (ha _).le
      have hp := moMixTail 0 (y j) (a j.down.2) (ha _).le (ha1 _) {x : E | R ≤ ‖x‖}
        (measurableSet_le measurable_const continuous_norm.measurable) (show R ≤ ‖y j‖ from (hy j).symm ▸ hj)
        (fun x => ENNReal.ofReal ‖x‖)
      rw [hy, ← ENNReal.ofReal_mul (ha _).le, har] at hp
      exact hp.trans (le_iSup (fun j : {j : moIndex.{v} // j ∈ Set.Ici i} =>
        ∫⁻ x in {x : E | R ≤ ‖x‖}, ENNReal.ofReal ‖x‖ ∂(νs j.1 : Measure E)) ⟨j, hij⟩)
    have hh := le_of_tendsto_of_tendsto tendsto_const_nhds h (Eventually.of_forall lower)
    exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (ha i.down.1))) hh

lemma moNoTails :
    ¬ (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H],
      ¬ FiniteDimensional ℝ H →
      ∀ (ι : Type v) [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
        (μs : ι → ProbabilityMeasure H) (μ : ProbabilityMeasure H),
        WeakTestsConverge μs μ → MeanNormsConverge μs μ →
          ∃ i₀ : ι, UniformNormTails μs (Set.Ici i₀)) := by
  intro h
  let : MeasurableSpace moSpace.{u} := borel moSpace.{u}
  let : BorelSpace moSpace.{u} := ⟨rfl⟩
  have : TopologicalSpace.SeparableSpace moSpace.{u} := moSep
  obtain ⟨νs, ν, hw, hm, hn⟩ := moCounter.{u,v}
    (lp.single 2 (ULift.up (0 : ℕ)) (1 : ℝ) : moSpace.{u}) (by simp [lp.norm_single])
  obtain ⟨i, hi⟩ := h moSpace.{u} moInf moIndex.{v} νs ν hw hm
  exact hn i hi

theorem OMA.solution : type_of% @OMA.S_mo_500661.main := by
  constructor
  · intro H _ _ _ _ _ _ hd ι _ _ _ μs μ hw hm
    have hh : Tendsto μs atTop (𝓝 μ) := moOfLip (fun f L M hf hM => moLipLimit hw hm hf hM)
    have hn : NormLawsConverge μs μ := by
      intro g
      let f : BoundedContinuousFunction H ℝ := g.compContinuous ⟨norm, continuous_norm⟩
      have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hh f
      simp only [integral_map continuous_norm.measurable.aemeasurable g.continuous.aestronglyMeasurable]
      exact ht
    exact ⟨hn, hh, fun _ => ⟨hn, hh⟩⟩
  · exact moNoTails
