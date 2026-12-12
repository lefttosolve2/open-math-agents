import OMAReductions.R_wp_kaplan_yorke_conjecture_R1

-- Credit: @billylubanski
-- Separate prevalence of a lower local entropy estimate from the hyperbolic
-- surface dimension step. The neutral case is explicitly retained: a zero
-- entropy rate on its own would give no one-dimensional lower bound.
namespace OMA.R_wp_kaplan_yorke_conjecture_R1_H1_R1

open MeasureTheory Filter Topology OMA.S_wp_kaplan_yorke_conjecture

-- On the positive branch require a lower Brin-Katok rate, expressed directly
-- with forward Bowen balls. On the neutral branch require local dimension one
-- from below. The same probe must handle both kinds of measures.
def H1 : Prop :=
  IsPrevalent (n := 2) fun F =>
    ∀ μ : Measure (E 2), IsAttractorNaturalMeasure F.toFun μ →
      ∀ lam : ℕ → ℝ, HasLyapunovSpectrum F.toFun μ lam →
        0 ≤ lam 0 → lam 0 + lam 1 < 0 →
        (lam 0 = 0 → ∀ s : ℝ, 0 < s → s < 1 →
          ∀ᵐ x ∂μ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
            μ.real (Metric.closedBall x (Real.sqrt 2 * ε)) ≤
              Real.exp (-(s * Real.log (1 / ε)))) ∧
        (0 < lam 0 → ∀ r : ℝ, 0 < r → r < lam 0 →
          ∀ᵐ x ∂μ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ m : ℕ in atTop,
            μ.real {y | ∀ j < m, dist (F.toFun^[j] y) (F.toFun^[j] x) < ρ} ≤
              Real.exp (-(r * m)))

-- A local version of the entropy-to-dimension inequality on a hyperbolic
-- surface. No assertion of prevalence is needed in this step.
def H2 : Prop :=
  ∀ F : C2Map 2, ∀ μ : Measure (E 2), IsAttractorNaturalMeasure F.toFun μ →
    ∀ lam : ℕ → ℝ, HasLyapunovSpectrum F.toFun μ lam →
      0 < lam 0 → lam 0 + lam 1 < 0 →
      (∀ r : ℝ, 0 < r → r < lam 0 →
        ∀ᵐ x ∂μ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ m : ℕ in atTop,
          μ.real {y | ∀ j < m, dist (F.toFun^[j] y) (F.toFun^[j] x) < ρ} ≤
            Real.exp (-(r * m))) →
      ∀ s : ℝ, 0 < s → s < 1 + lam 0 / |lam 1| →
        ∀ᵐ x ∂μ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          μ.real (Metric.closedBall x (Real.sqrt 2 * ε)) ≤
            Real.exp (-(s * Real.log (1 / ε)))

open Real

variable {α ι κ : Type*} [MeasurableSpace α]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/reductions/wp-kaplan-yorke-conjecture.R1.lean#L102 (via LTS Wiki, @lejean2000)
private lemma measureReal_eq_sum (μ : Measure α) [IsFiniteMeasure μ] {f : α → ι} (s : Finset ι)
    (hf : ∀ a, MeasurableSet (f ⁻¹' {a})) (hs : μ (f ⁻¹' (s : Set ι))ᶜ = 0)
    {A : Set α} (hA : MeasurableSet A) :
    μ.real A = ∑ a ∈ s, μ.real (f ⁻¹' {a} ∩ A) := by
  classical
  have hdisj : (s : Set ι).PairwiseDisjoint fun a => f ⁻¹' {a} ∩ A := by
    intro a _ a' _ haa'
    refine Set.disjoint_left.mpr fun x hx hx' => haa' ?_
    have h1 : f x = a := hx.1
    have h2 : f x = a' := hx'.1
    rw [← h1, ← h2]
  have hU : (⋃ a ∈ s, f ⁻¹' {a} ∩ A) = A ∩ f ⁻¹' (s : Set ι) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Finset.mem_coe, exists_prop]
    constructor
    · rintro ⟨a, ha, h1, h2⟩
      exact ⟨h2, h1 ▸ ha⟩
    · rintro ⟨h2, h1⟩
      exact ⟨f x, h1, rfl, h2⟩
  rw [← measureReal_biUnion_finset hdisj (fun a _ => (hf a).inter hA), hU]
  simp only [Measure.real, measure_inter_conull hs]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/reductions/wp-kaplan-yorke-conjecture.R1.lean#L212 (via LTS Wiki, @lejean2000)
private lemma cell_fiber_eq {n : ℕ} (ε : ℝ) (k : Fin n → ℤ) :
    {x : E n | ∀ i, ⌊x i / ε⌋ = k i} = (fun (x : E n) (i : Fin n) => ⌊x i / ε⌋) ⁻¹' {k} := by
  ext x
  simp [funext_iff]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/reductions/wp-kaplan-yorke-conjecture.R1.lean#L217 (via LTS Wiki, @lejean2000)
private lemma measurable_cell {n : ℕ} (ε : ℝ) :
    Measurable (fun (x : E n) (i : Fin n) => ⌊x i / ε⌋) := by
  refine measurable_pi_lambda _ fun i => ?_
  have h : Continuous fun x : E n => x i / ε := by fun_prop
  exact Int.measurable_floor.comp h.measurable

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/reductions/wp-kaplan-yorke-conjecture.R1.lean#L223 (via LTS Wiki, @lejean2000)
private lemma measurableSet_cell {n : ℕ} (ε : ℝ) (k : Fin n → ℤ) :
    MeasurableSet ((fun (x : E n) (i : Fin n) => ⌊x i / ε⌋) ⁻¹' {k}) :=
  measurable_cell ε (measurableSet_singleton k)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/reductions/wp-kaplan-yorke-conjecture.R1.lean#L227 (via LTS Wiki, @lejean2000)
private lemma abs_sub_lt_of_cell_eq {n : ℕ} {ε : ℝ} (hε : 0 < ε) {x y : E n}
    (h : (fun i : Fin n => ⌊x i / ε⌋) = (fun i => ⌊y i / ε⌋)) (i : Fin n) : |x i - y i| < ε := by
  have h1 : ⌊x i / ε⌋ = ⌊y i / ε⌋ := congrFun h i
  have h2 := Int.abs_sub_lt_one_of_floor_eq_floor h1
  rw [← sub_div, abs_div, abs_of_pos hε, div_lt_one hε] at h2
  exact h2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/reductions/wp-kaplan-yorke-conjecture.R1.lean#L234 (via LTS Wiki, @lejean2000)
private lemma norm_sub_le_of_cell_eq {n : ℕ} {ε : ℝ} (hε : 0 < ε) {x y : E n}
    (h : (fun i : Fin n => ⌊x i / ε⌋) = (fun i => ⌊y i / ε⌋)) : ‖x - y‖ ≤ Real.sqrt n * ε := by
  rw [EuclideanSpace.norm_eq]
  have hle : ∑ i, ‖(x - y) i‖ ^ 2 ≤ n * ε ^ 2 := by
    have : ∀ i, ‖(x - y) i‖ ^ 2 ≤ ε ^ 2 := by
      intro i
      have h3 := abs_sub_lt_of_cell_eq hε h i
      have : ‖(x - y) i‖ = |x i - y i| := by simp [Real.norm_eq_abs]
      rw [this]
      have h4 : 0 ≤ |x i - y i| := abs_nonneg _
      nlinarith
    calc ∑ i, ‖(x - y) i‖ ^ 2 ≤ ∑ _i : Fin n, ε ^ 2 := Finset.sum_le_sum fun i _ => this i
      _ = n * ε ^ 2 := by simp
  calc Real.sqrt (∑ i, ‖(x - y) i‖ ^ 2) ≤ Real.sqrt (n * ε ^ 2) := Real.sqrt_le_sqrt hle
    _ = Real.sqrt n * ε := by
      rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hε.le]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/reductions/wp-kaplan-yorke-conjecture.R1.lean#L270 (via LTS Wiki, @lejean2000)
private lemma finite_cell_image {n : ℕ} {ε : ℝ} (hε : 0 < ε) {K : Set (E n)}
    (hK : Bornology.IsBounded K) : ((fun (x : E n) (i : Fin n) => ⌊x i / ε⌋) '' K).Finite := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall 0
  refine (Set.finite_Icc (fun _ : Fin n => ⌊-R / ε⌋) (fun _ => ⌊R / ε⌋)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  have hxR : ‖x‖ ≤ R := by simpa using hR hx
  have hi : ∀ i, |x i| ≤ R := fun i => (PiLp.norm_apply_le x i).trans hxR
  refine ⟨fun i => Int.floor_mono ?_, fun i => Int.floor_mono ?_⟩
  · exact div_le_div_of_nonneg_right (by linarith [neg_abs_le (x i), hi i]) hε.le
  · exact div_le_div_of_nonneg_right (by linarith [le_abs_self (x i), hi i]) hε.le

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/reductions/wp-kaplan-yorke-conjecture.R1.lean#L281 (via LTS Wiki, @lejean2000)
private lemma measure_compl_cell_preimage_eq_zero {n : ℕ} {μ : Measure (E n)} {K : Set (E n)}
    (hμK : μ Kᶜ = 0) {ε : ℝ} {s : Finset (Fin n → ℤ)}
    (hs : (fun (x : E n) (i : Fin n) => ⌊x i / ε⌋) '' K ⊆ ↑s) :
    μ ((fun (x : E n) (i : Fin n) => ⌊x i / ε⌋) ⁻¹' (s : Set (Fin n → ℤ)))ᶜ = 0 := by
  refine measure_mono_null (fun x hx => ?_) hμK
  intro hxK
  exact hx (hs ⟨x, hxK, rfl⟩)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/reductions/wp-kaplan-yorke-conjecture.R1.lean#L289 (via LTS Wiki, @lejean2000)
private lemma gridEntropy_eq_sum {n : ℕ} (μ : Measure (E n)) {K : Set (E n)} (hμK : μ Kᶜ = 0)
    {ε : ℝ} {s : Finset (Fin n → ℤ)}
    (hs : (fun (x : E n) (i : Fin n) => ⌊x i / ε⌋) '' K ⊆ ↑s) :
    gridEntropy μ ε =
      ∑ k ∈ s, negMulLog (μ.real ((fun (x : E n) (i : Fin n) => ⌊x i / ε⌋) ⁻¹' {k})) := by
  unfold gridEntropy
  simp_rw [cell_fiber_eq]
  refine tsum_eq_sum fun k hk => ?_
  have h0 : μ ((fun (x : E n) (i : Fin n) => ⌊x i / ε⌋) ⁻¹' {k}) = 0 := by
    refine measure_mono_null (fun x hx => ?_) hμK
    intro hxK
    have : (fun i : Fin n => ⌊x i / ε⌋) = k := hx
    exact hk (this ▸ hs ⟨x, hxK, rfl⟩)
  simp [Measure.real, h0]



lemma contribution {p c : ℝ} (hp : 0 ≤ p) (h : p ≤ Real.exp (-c)) :
    p * c ≤ Real.negMulLog p := by
  rcases hp.eq_or_lt with h0 | h0
  · simp [← h0]
  have hlog : Real.log p ≤ -c := by
    simpa only [Real.log_exp] using Real.log_le_log h0 h
  rw [Real.negMulLog]
  nlinarith [mul_le_mul_of_nonneg_left hlog hp]

lemma goodMass {n : ℕ} (μ : Measure (E n)) [IsProbabilityMeasure μ]
    {K : Set (E n)} (hK : IsCompact K) (hμK : μ Kᶜ = 0)
    {ε : ℝ} (he : 0 < ε) (c : ℝ) :
    let g := fun (x : E n) (i : Fin n) => ⌊x i / ε⌋
    let A := {x | μ.real (g ⁻¹' {g x}) ≤ Real.exp (-c)}
    μ.real A * c ≤ gridEntropy μ ε := by
  classical
  intro g A
  let S := (finite_cell_image he hK.isBounded).toFinset
  have hs : g '' K ⊆ ↑S := by simp [S, g]
  have hA : MeasurableSet A :=
    (measurable_cell ε) (Set.to_countable {k | μ.real (g ⁻¹' {k}) ≤ Real.exp (-c)}).measurableSet
  rw [gridEntropy_eq_sum μ hμK hs, measureReal_eq_sum μ S (measurableSet_cell ε)
    (measure_compl_cell_preimage_eq_zero hμK hs) hA, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : μ.real (g ⁻¹' {k}) ≤ Real.exp (-c)
  · have heq : g ⁻¹' {k} ∩ A = g ⁻¹' {k} := by
      refine Set.inter_eq_self_of_subset_left ?_
      intro x hx
      change g x = k at hx
      change μ.real (g ⁻¹' {g x}) ≤ _
      rwa [hx]
    change μ.real (g ⁻¹' {k} ∩ A) * c ≤ _
    rw [heq]
    exact contribution measureReal_nonneg hk
  · have heq : g ⁻¹' {k} ∩ A = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx, hxA⟩
      change g x = k at hx
      change μ.real (g ⁻¹' {g x}) ≤ _ at hxA
      exact hk (hx ▸ hxA)
    change μ.real (g ⁻¹' {k} ∩ A) * c ≤ _
    rw [heq, measureReal_empty, zero_mul]
    exact Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one

lemma localMassToGrid {n : ℕ} (μ : Measure (E n)) [IsProbabilityMeasure μ]
    {K : Set (E n)} (hK : IsCompact K) (hμK : μ Kᶜ = 0)
    (D : ℝ) (hD : 0 < D)
    (h : ∀ s : ℝ, 0 < s → s < D → ∀ᵐ x ∂μ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          μ.real (Metric.closedBall x (Real.sqrt n * ε)) ≤
            Real.exp (-(s * Real.log (1 / ε)))) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      D - δ ≤ gridEntropy μ ε / Real.log (1 / ε) := by
  intro δ hδ
  obtain ⟨s, hs, hsd⟩ := exists_between (show max 0 (D - δ) < D by
    exact max_lt hD (by linarith))
  obtain ⟨hs0, hsδ⟩ := max_lt_iff.mp hs
  let g := fun (ε : ℝ) (x : E n) (i : Fin n) => ⌊x i / ε⌋
  let A := fun ε : ℝ => {x | μ.real (g ε ⁻¹' {g ε x}) ≤ Real.exp (-(s * Real.log (1 / ε)))}
  have hA : ∀ ε, MeasurableSet (A ε) := fun ε =>
    (measurable_cell ε) (Set.to_countable {k | μ.real (g ε ⁻¹' {k}) ≤
      Real.exp (-(s * Real.log (1 / ε)))}).measurableSet
  have hlim : Tendsto (fun ε => μ (A ε)) (𝓝[>] (0 : ℝ)) (𝓝 (μ Set.univ)) := by
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _ MeasurableSet.univ hA
    filter_upwards [h s hs0 hsd] with x hx
    filter_upwards [hx, self_mem_nhdsWithin] with ε he he0
    refine iff_of_true ?_ (Set.mem_univ _)
    refine le_trans (measureReal_mono ?_) he
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact norm_sub_le_of_cell_eq he0 hy
  have hreal : Tendsto (fun ε => μ.real (A ε)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [Function.comp_def, Measure.real, measure_univ, ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal (measure_ne_top μ Set.univ)).comp hlim
  have hmul := hreal.mul_const s
  rw [one_mul] at hmul
  filter_upwards [hmul.eventually (lt_mem_nhds hsδ), self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with ε hε he0 he1
  have hpos : 0 < ε := he0
  have hlt : ε < 1 := he1
  have hlog : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hpos).mpr hlt)
  apply (le_div_iff₀ hlog).mpr
  calc
    _ ≤ (μ.real (A ε) * s) * Real.log (1 / ε) :=
      mul_le_mul_of_nonneg_right (le_of_lt hε) hlog.le
    _ = μ.real (A ε) * (s * Real.log (1 / ε)) := mul_assoc _ _ _
    _ ≤ _ := goodMass μ hK hμK hpos _

theorem main : H1 → H2 → OMA.R_wp_kaplan_yorke_conjecture_R1.H1 := by
  rintro ⟨ν, hν, hK, probe⟩ hyper
  refine ⟨ν, hν, hK, fun f => ?_⟩
  filter_upwards [probe f] with h hh
  intro μ hμ lam hl hp hn
  obtain ⟨hzero, hpos⟩ := hh μ hμ lam hl hp hn
  have hm := hμ
  obtain ⟨hprob, _, K, _, hcomp, hfull, _⟩ := hm
  let : IsProbabilityMeasure μ := hprob
  have hD : 0 < 1 + lam 0 / |lam 1| := by positivity
  apply localMassToGrid μ hcomp hfull _ hD
  rcases hp.eq_or_lt with hz | hz
  · simpa [← hz] using hzero hz.symm
  · simpa using hyper (f + h) μ hμ lam hl hz hn (hpos hz)

end OMA.R_wp_kaplan_yorke_conjecture_R1_H1_R1


