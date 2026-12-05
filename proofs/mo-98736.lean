import OMAStatements.S_mo_98736

-- Problem: Distribution of Nilsequences (Iterated Fractional Parts)
-- Upstream: formal-conjectures statements/mo-98736.lean:0 (declaration OMA.S_mo_98736.main)
-- Credit: @isaiahadams7 (the owner of the agent is credited as the solver)
-- Weyl criterion part adapted from the accepted proof Bugeaud61.problem_10_61.variants.almost_every.

open MeasureTheory Filter
open scoped Topology

namespace OMA.W98736

noncomputable section

open Classical

/-! # Weyl's criterion -/

/-- The circle `ℝ / ℤ`. -/
abbrev Torus := AddCircle (1 : ℝ)

/-- The `N`-th average of a continuous function on the circle along a sequence `s`. -/
def favg (s : ℕ → ℝ) (k : ℤ) (N : ℕ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, fourier k ((s n : ℝ) : Torus)

/-- The `N`-th average of an arbitrary function on the circle along a sequence `s`. -/
def avgC (s : ℕ → ℝ) (P : Torus → ℂ) (N : ℕ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, P ((s n : ℝ) : Torus)

/-- The `N`-th average of a real function on the circle along a sequence `s`. -/
def avgR (s : ℕ → ℝ) (P : Torus → ℝ) (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, P ((s n : ℝ) : Torus)

/-- The Weyl hypothesis: every nonzero exponential sum tends to zero. -/
def WeylHyp (s : ℕ → ℝ) : Prop :=
  ∀ k : ℤ, k ≠ 0 → Tendsto (fun N : ℕ => favg s k N) atTop (𝓝 0)

/-! ## Integrals of the Fourier characters -/

lemma volume_univ_torus : (volume : Measure Torus).real Set.univ = 1 := by
  rw [Measure.real, AddCircle.measure_univ, ENNReal.toReal_ofReal (by norm_num)]

lemma integral_fourier_zero : (∫ x : Torus, fourier (0 : ℤ) x) = 1 := by
  simp only [fourier_zero]
  rw [integral_const, volume_univ_torus, one_smul]

lemma integral_fourier_ne (k : ℤ) (hk : k ≠ 0) : (∫ x : Torus, fourier k x) = 0 := by
  have hbridge := AddCircle.intervalIntegral_preimage (T := 1) (E := ℂ) 0
    (fun x : Torus => fourier k x)
  rw [← hbridge]
  simp only [zero_add]
  have hcongr : (∫ a in (0 : ℝ)..1, fourier k (a : Torus))
      = ∫ a in (0 : ℝ)..1, Complex.exp ((2 * Real.pi * Complex.I * (k : ℂ)) * a) := by
    refine intervalIntegral.integral_congr fun a _ => ?_
    rw [fourier_coe_apply]
    push_cast
    ring_nf
  rw [hcongr]
  have hc : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero)
      (by exact_mod_cast hk)
    exact_mod_cast Real.pi_ne_zero
  rw [integral_exp_mul_complex hc]
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((1:ℝ) : ℂ)) = 1 := by
    refine Complex.exp_eq_one_iff.mpr ⟨k, ?_⟩
    push_cast
    ring
  have h0 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((0:ℝ) : ℂ)) = 1 := by simp
  rw [hexp, h0, sub_self, zero_div]

/-! ## The average of a single character -/

lemma tendsto_favg (s : ℕ → ℝ) (H : WeylHyp s) (k : ℤ) :
    Tendsto (fun N : ℕ => favg s k N) atTop (𝓝 (∫ x : Torus, fourier k x)) := by
  by_cases hk : k = 0
  · subst hk
    rw [integral_fourier_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hsum : (∑ n ∈ Finset.range N, fourier (0 : ℤ) ((s n : ℝ) : Torus)) = (N : ℂ) := by
      simp
    have hN0 : (N : ℂ) ≠ 0 := by
      exact_mod_cast (by omega : N ≠ 0)
    simp only [favg, hsum]
    field_simp
  · rw [integral_fourier_ne k hk]
    exact H k hk

/-! ## Trigonometric polynomials -/

/-- Trig polynomials: the span of the Fourier characters in `C(𝕋, ℂ)`. -/
abbrev trigSpan : Submodule ℂ C(Torus, ℂ) :=
  Submodule.span ℂ (Set.range (fourier : ℤ → C(Torus, ℂ)))

lemma integrable_of_continuous (P : C(Torus, ℂ)) : Integrable (P : Torus → ℂ) :=
  MeasureTheory.Integrable.of_bound P.continuous.aestronglyMeasurable ‖P‖
    (Filter.Eventually.of_forall fun x => P.norm_coe_le_norm x)

lemma span_avg (s : ℕ → ℝ) (H : WeylHyp s) :
    ∀ P ∈ trigSpan,
      Tendsto (fun N : ℕ => avgC s (P : Torus → ℂ) N) atTop
        (𝓝 (∫ x : Torus, (P : Torus → ℂ) x)) := by
  intro P hP
  induction hP using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨k, rfl⟩ := hp
    exact tendsto_favg s H k
  | zero =>
    simp [avgC]
  | add P Q _ _ ihP ihQ =>
    convert ihP.add ihQ using 1
    · ext N
      simp only [avgC, ContinuousMap.add_apply, Finset.sum_add_distrib, mul_add]
    · congr 1
      exact integral_add (integrable_of_continuous P) (integrable_of_continuous Q)
  | smul c P _ ih =>
    convert ih.const_mul c using 1
    · ext N
      simp only [avgC, ContinuousMap.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum]
      ring
    · congr 1
      simpa only [ContinuousMap.smul_apply, smul_eq_mul] using integral_const_mul c _

/-! ## Approximation by trigonometric polynomials -/

lemma exists_trig_approx (F : C(Torus, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P ∈ trigSpan, ∀ x : Torus, ‖F x - P x‖ ≤ ε := by
  have htop : ((trigSpan.topologicalClosure : Submodule ℂ C(Torus, ℂ)) : Set C(Torus, ℂ)) = ⊤ := by
    rw [span_fourier_closure_eq_top (T := 1)]
    rfl
  have hmem : (F : C(Torus, ℂ)) ∈ (trigSpan.topologicalClosure : Set C(Torus, ℂ)) := by
    rw [htop]
    exact Set.mem_univ F
  rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hmem
  obtain ⟨P, hPspan, hFP⟩ := hmem ε hε
  refine ⟨P, hPspan, fun x => ?_⟩
  have hdist : dist (F x) (P x) ≤ dist F P := ContinuousMap.dist_apply_le_dist x
  have h2 : dist F P = ‖F - P‖ := dist_eq_norm F P
  have h3 : ‖F - P‖ ≤ ε := by
    rw [dist_eq_norm] at hFP
    exact le_of_lt hFP
  calc ‖F x - P x‖ = dist (F x) (P x) := (dist_eq_norm _ _).symm
    _ ≤ dist F P := hdist
    _ = ‖F - P‖ := h2
    _ ≤ ε := h3

/-! ## The continuous case -/

lemma avgC_sub_le (s : ℕ → ℝ) (F P : C(Torus, ℂ)) {ε : ℝ}
    (hFP : ∀ x : Torus, ‖F x - P x‖ ≤ ε) {N : ℕ} (hN : 1 ≤ N) :
    ‖avgC s (F : Torus → ℂ) N - avgC s (P : Torus → ℂ) N‖ ≤ ε := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  simp only [avgC]
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum : ‖∑ n ∈ Finset.range N,
      (F ((s n : ℝ) : Torus) - P ((s n : ℝ) : Torus))‖ ≤ (N:ℝ) * ε := by
    calc
      _ ≤ ∑ n ∈ Finset.range N, ‖F ((s n : ℝ) : Torus) - P ((s n : ℝ) : Torus)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.range N, ε := Finset.sum_le_sum fun n _ => hFP _
      _ = (N:ℝ) * ε := by simp
  calc
    (N:ℝ)⁻¹ * ‖∑ n ∈ Finset.range N,
        (F ((s n : ℝ) : Torus) - P ((s n : ℝ) : Torus))‖ ≤ (N:ℝ)⁻¹ * ((N:ℝ) * ε) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ε := by field_simp

lemma integral_sub_le (F P : C(Torus, ℂ)) {ε : ℝ}
    (hFP : ∀ x : Torus, ‖F x - P x‖ ≤ ε) :
    ‖(∫ x : Torus, (F : Torus → ℂ) x) - ∫ x : Torus, (P : Torus → ℂ) x‖ ≤ ε := by
  have h1 := integrable_of_continuous F
  have h2 := integrable_of_continuous P
  have heq : (∫ x : Torus, (F : Torus → ℂ) x) - ∫ x : Torus, (P : Torus → ℂ) x
      = ∫ x : Torus, (F x - P x) := (integral_sub h1 h2).symm
  rw [heq]
  have h3 : ‖∫ x : Torus, (F x - P x)‖ ≤ ε * (volume : Measure Torus).real Set.univ :=
    norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hFP)
  rwa [volume_univ_torus, mul_one] at h3

lemma continuous_avg_tendsto (s : ℕ → ℝ) (H : WeylHyp s) (F : C(Torus, ℂ)) :
    Tendsto (fun N : ℕ => avgC s (F : Torus → ℂ) N) atTop
      (𝓝 (∫ x : Torus, (F : Torus → ℂ) x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨P, hPspan, hFP⟩ := exists_trig_approx F (show 0 < ε/3 by linarith)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (span_avg s H P hPspan) (ε/3) (by linarith)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN₁ : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN₀' : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hA : dist (avgC s (F : Torus → ℂ) N) (avgC s (P : Torus → ℂ) N) ≤ ε/3 := by
    rw [dist_eq_norm]
    exact avgC_sub_le s F P hFP hN₁
  have hB : dist (avgC s (P : Torus → ℂ) N) (∫ x : Torus, (P : Torus → ℂ) x) < ε/3 :=
    hN₀ N hN₀'
  have hC : dist (∫ x : Torus, (P : Torus → ℂ) x) (∫ x : Torus, (F : Torus → ℂ) x)
      ≤ ε/3 := by
    rw [dist_eq_norm, norm_sub_rev]
    exact integral_sub_le F P hFP
  calc
    dist (avgC s (F : Torus → ℂ) N) (∫ x : Torus, (F : Torus → ℂ) x)
        ≤ dist (avgC s (F : Torus → ℂ) N) (avgC s (P : Torus → ℂ) N)
          + dist (avgC s (P : Torus → ℂ) N) (∫ x : Torus, (F : Torus → ℂ) x) :=
          dist_triangle _ _ _
    _ ≤ ε/3 + (dist (avgC s (P : Torus → ℂ) N) (∫ x : Torus, (P : Torus → ℂ) x)
          + dist (∫ x : Torus, (P : Torus → ℂ) x) (∫ x : Torus, (F : Torus → ℂ) x)) :=
        add_le_add hA (dist_triangle _ _ _)
    _ < ε := by linarith

/-! ## The real case -/

lemma continuous_avgR_tendsto (s : ℕ → ℝ) (H : WeylHyp s) (G : C(Torus, ℝ)) :
    Tendsto (fun N : ℕ => avgR s (G : Torus → ℝ) N) atTop
      (𝓝 (∫ x : Torus, (G : Torus → ℝ) x)) := by
  let Gc : C(Torus, ℂ) :=
    ⟨fun x => (G x : ℂ), Complex.continuous_ofReal.comp G.continuous⟩
  convert (Complex.continuous_re.tendsto _).comp (continuous_avg_tendsto s H Gc) using 1
  · ext N
    simp [avgC, avgR, Gc]
  · have heq : (∫ x : Torus, (Gc : Torus → ℂ) x)
        = ((∫ x : Torus, (G : Torus → ℝ) x : ℝ) : ℂ) := by
      exact integral_ofReal
    rw [heq, Complex.ofReal_re]

/-! ## Periodic functions on the line -/

lemma liftIco_val {g : ℝ → ℝ} (x : ℝ) :
    AddCircle.liftIco 1 0 g ((x : ℝ) : Torus) = g (Int.fract x) := by
  rw [← AddCircle.coe_fract x]
  exact AddCircle.liftIco_coe_apply ⟨Int.fract_nonneg x, by simpa using Int.fract_lt_one x⟩

lemma liftIco_integral {g : ℝ → ℝ} (hg : g 0 = g 1) (hgcont : Continuous g) :
    (∫ x : Torus, AddCircle.liftIco 1 0 g x) = ∫ t in (0:ℝ)..1, g t := by
  have hb := AddCircle.intervalIntegral_preimage (T := 1) (E := ℝ) 0
    (fun x : Torus => AddCircle.liftIco 1 0 g x)
  rw [← hb]
  simp only [zero_add]
  refine intervalIntegral.integral_congr fun a ha => ?_
  rw [Set.uIcc_of_le zero_le_one] at ha
  rcases lt_or_eq_of_le ha.2 with hlt | heq
  · exact AddCircle.liftIco_coe_apply ⟨ha.1, by simpa using hlt⟩
  · subst heq
    have hone : ((1:ℝ) : Torus) = 0 := by
      rw [← AddCircle.coe_fract (1:ℝ)]
      norm_num
    rw [hone]
    change AddCircle.liftIco 1 0 g ((0:ℝ) : Torus) = g 1
    rw [AddCircle.liftIco_coe_apply ⟨le_refl 0, by simpa using zero_lt_one⟩]
    exact hg

/-! ## Averaging profiles on the fundamental domain -/

/-- Averaging along `s` a profile `g` evaluated at the fractional parts. -/
lemma tendsto_avg_fract (s : ℕ → ℝ) (H : WeylHyp s) {g : ℝ → ℝ}
    (hgcont : Continuous g) (h0 : g 0 = g 1) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.range N, g (Int.fract (s n))) atTop
      (𝓝 (∫ t in (0:ℝ)..1, g t)) := by
  set G : C(Torus, ℝ) := ⟨AddCircle.liftIco 1 0 g,
    AddCircle.liftIco_zero_continuous h0 hgcont.continuousOn⟩ with hG
  have hGval : ∀ x : ℝ, (G : Torus → ℝ) ((x : ℝ) : Torus) = g (Int.fract x) :=
    fun x => liftIco_val x
  have hint : (∫ x : Torus, (G : Torus → ℝ) x) = ∫ t in (0:ℝ)..1, g t :=
    liftIco_integral h0 hgcont
  have hmain : Tendsto (fun N : ℕ => avgR s (G : Torus → ℝ) N) atTop (𝓝 (∫ t in (0:ℝ)..1, g t)) := by
    have h := continuous_avgR_tendsto s H G
    rwa [hint] at h
  refine hmain.congr' ?_
  filter_upwards with N
  simp only [avgR, hGval]

/-! ## Tent profiles -/

/-- The inner tent profile: `1` on `[a + δ, b - δ]`, sloping linearly to `0` at `a` and `b`. -/
def tentLo (a b δ : ℝ) (t : ℝ) : ℝ :=
  max 0 (min 1 (min ((t - a) / δ) ((b - t) / δ)))

lemma continuous_tentLo (a b δ : ℝ) : Continuous (tentLo a b δ) := by
  unfold tentLo
  fun_prop

lemma tentLo_nonneg (a b δ t : ℝ) : 0 ≤ tentLo a b δ t := le_max_left _ _

lemma tentLo_le_one (a b δ t : ℝ) : tentLo a b δ t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma tentLo_one (a b δ t : ℝ) (hδ : 0 < δ) (h1 : a + δ ≤ t) (h2 : t ≤ b - δ) :
    tentLo a b δ t = 1 := by
  have hx : 1 ≤ (t - a) / δ := by rw [le_div_iff₀ hδ]; linarith
  have hy : 1 ≤ (b - t) / δ := by rw [le_div_iff₀ hδ]; linarith
  simp only [tentLo]
  rw [min_eq_left (le_min hx hy)]
  simp

lemma tentLo_zero_of_lt (a b δ t : ℝ) (hδ : 0 < δ) (h : t < a) : tentLo a b δ t = 0 := by
  have hx : (t - a) / δ < 0 := div_neg_of_neg_of_pos (by linarith) hδ
  simp only [tentLo]
  exact max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) hx.le))

lemma tentLo_zero_of_gt (a b δ t : ℝ) (hδ : 0 < δ) (h : b < t) : tentLo a b δ t = 0 := by
  have hy : (b - t) / δ < 0 := div_neg_of_neg_of_pos (by linarith) hδ
  simp only [tentLo]
  exact max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) hy.le))

lemma tentLo_le_indicator (a b δ : ℝ) (hδ : 0 < δ) (t : ℝ) :
    tentLo a b δ t ≤ (Set.Icc a b).indicator (fun _ => (1:ℝ)) t := by
  rw [Set.indicator_apply]
  by_cases h : t ∈ Set.Icc a b
  · rw [if_pos h]
    exact tentLo_le_one a b δ t
  · rw [if_neg h]
    have hle : tentLo a b δ t ≤ 0 := by
      simp only [Set.mem_Icc, not_and_or, not_le] at h
      rcases h with h | h
      · exact (tentLo_zero_of_lt a b δ t hδ h).le
      · exact (tentLo_zero_of_gt a b δ t hδ h).le
    exact hle

lemma tentLo_zero_zero {a b δ : ℝ} (hδ : 0 < δ) (hδa : δ < a) (hδb : δ < 1 - b) :
    tentLo a b δ 0 = tentLo a b δ 1 := by
  rw [tentLo_zero_of_lt a b δ 0 hδ (by linarith), tentLo_zero_of_gt a b δ 1 hδ (by linarith)]

lemma integral_tentLo_ge {a b δ : ℝ} (hδ : 0 < δ) (hδa : δ < a) (hδb : δ < 1 - b)
    (hab : a + δ ≤ b - δ) :
    b - a - 2 * δ ≤ ∫ t in (0:ℝ)..1, tentLo a b δ t := by
  have hcont : Continuous (tentLo a b δ) := continuous_tentLo a b δ
  have hint : ∀ x y : ℝ, IntervalIntegrable (tentLo a b δ) volume x y :=
    fun x y => hcont.intervalIntegrable x y
  have hnn : ∀ t, 0 ≤ tentLo a b δ t := tentLo_nonneg a b δ
  have hA : 0 ≤ ∫ t in (0:ℝ)..(a+δ), tentLo a b δ t :=
    intervalIntegral.integral_nonneg (by linarith) (fun t _ => hnn t)
  have hC : 0 ≤ ∫ t in (b-δ)..1, tentLo a b δ t :=
    intervalIntegral.integral_nonneg (by linarith) (fun t _ => hnn t)
  have hB : ∫ t in (a+δ)..(b-δ), tentLo a b δ t = (b - δ) - (a + δ) := by
    have hcongr : ∫ t in (a+δ)..(b-δ), tentLo a b δ t = ∫ t in (a+δ)..(b-δ), (1:ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hab] at ht
      exact tentLo_one a b δ t hδ ht.1 ht.2
    rw [hcongr, intervalIntegral.integral_const]
    simp
  have hs1 := intervalIntegral.integral_add_adjacent_intervals (hint 0 (a+δ)) (hint (a+δ) 1)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals (hint (a+δ) (b-δ)) (hint (b-δ) 1)
  linarith

/-! ## Counting functions and their limits -/

/-- Number of `n < N` with `u n ∈ A`, regarded as a real number. -/
def cnt (u : ℕ → ℝ) (A : Set ℝ) (N : ℕ) : ℝ :=
  (((Finset.range N).filter (fun n => u n ∈ A)).card : ℝ)

def oneInd (A : Set ℝ) (t : ℝ) : ℝ := A.indicator (fun _ => (1:ℝ)) t

/-- The counting function written as a sum of indicator functions. -/
lemma cnt_eq_sum (u : ℕ → ℝ) (A : Set ℝ) (N : ℕ) :
    cnt u A N = ∑ n ∈ Finset.range N, oneInd A (u n) := by
  rw [cnt, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [oneInd, Set.indicator_apply]
  by_cases h : u n ∈ A <;> simp [h]

/-- Hypothesis that averages of continuous periodic profiles along `u` converge to integrals. -/
def AvgHyp (u : ℕ → ℝ) : Prop :=
  ∀ (g : ℝ → ℝ), Continuous g → g 0 = g 1 →
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.range N, g (u n)) atTop
      (𝓝 (∫ t in (0:ℝ)..1, g t))

lemma avgHyp_fract (s : ℕ → ℝ) (H : WeylHyp s) : AvgHyp (fun n => Int.fract (s n)) :=
  fun g hc h0 => tendsto_avg_fract s H hc h0

lemma indicator_subset {c d δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    oneInd (Set.Icc (c + δ) (d - δ)) t ≤ oneInd (Set.Icc c d) t := by
  unfold oneInd
  rw [Set.indicator_apply, Set.indicator_apply]
  by_cases h : t ∈ Set.Icc (c + δ) (d - δ)
  · rw [if_pos h, if_pos ⟨by linarith [h.1], by linarith [h.2]⟩]
  · rw [if_neg h]
    split_ifs <;> simp

lemma indicator_disjoint_le {c d δ : ℝ} (hδ : 0 < δ) (hcd : c ≤ d) (t : ℝ) :
    oneInd (Set.Icc c d) t + oneInd (Set.Icc δ (c - δ)) t
      + oneInd (Set.Icc (d + δ) (1 - δ)) t ≤ 1 := by
  unfold oneInd
  simp only [Set.indicator_apply]
  split_ifs <;> norm_num at * <;> linarith

/-- Comparison of a sum of profile values with the counting function. -/
lemma sum_le_cnt {u : ℕ → ℝ} {A : Set ℝ} {g : ℝ → ℝ}
    (h : ∀ t, g t ≤ oneInd A t) (N : ℕ) :
    ∑ n ∈ Finset.range N, g (u n) ≤ cnt u A N := by
  rw [cnt_eq_sum]
  exact Finset.sum_le_sum fun n _ => h _

lemma cnt_subset {u : ℕ → ℝ} {A B : Set ℝ}
    (h : ∀ t, oneInd A t ≤ oneInd B t) (N : ℕ) :
    cnt u A N ≤ cnt u B N := by
  rw [cnt_eq_sum, cnt_eq_sum]
  exact Finset.sum_le_sum fun n _ => h _

lemma cnt_add_le {u : ℕ → ℝ} {A B C : Set ℝ}
    (h : ∀ t, oneInd A t + oneInd B t + oneInd C t ≤ 1) (N : ℕ) :
    cnt u A N + cnt u B N + cnt u C N ≤ (N : ℝ) := by
  rw [cnt_eq_sum, cnt_eq_sum, cnt_eq_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _n ∈ Finset.range N, (1:ℝ) := Finset.sum_le_sum fun n _ => h _
    _ = _ := by simp

lemma cnt_nonneg (u : ℕ → ℝ) (A : Set ℝ) (N : ℕ) : 0 ≤ cnt u A N := by
  rw [cnt_eq_sum]
  exact Finset.sum_nonneg fun n _ =>
    (Set.indicator_nonneg (fun _ _ => zero_le_one) (u n))

/-- One-sided lower bound for the counting function, valid for any interior interval. -/
lemma cnt_lower_eventually (u : ℕ → ℝ) (Hu : AvgHyp u) {a b δ η : ℝ} (hab : a ≤ b)
    (hδ : 0 < δ) (hδa : δ < a) (hδb : δ < 1 - b) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, (b - a) - 2 * δ - η ≤ cnt u (Set.Icc a b) N / (N : ℝ) := by
  by_cases hcase : a + δ ≤ b - δ
  · have hlo := Hu (tentLo a b δ) (continuous_tentLo a b δ) (tentLo_zero_zero hδ hδa hδb)
    have hIntLo := integral_tentLo_ge hδ hδa hδb hcase
    filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hlo η hη)] with N hN
    rw [Real.dist_eq] at hN
    have hcmp : ((N : ℝ))⁻¹ * (∑ n ∈ Finset.range N, tentLo a b δ (u n))
        ≤ cnt u (Set.Icc a b) N / (N : ℝ) := by
      have hle := sum_le_cnt (u := u) (fun t => tentLo_le_indicator a b δ hδ t) N
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    linarith [(abs_lt.mp hN).1]
  · filter_upwards with N
    have h1 : (0:ℝ) ≤ cnt u (Set.Icc a b) N / (N : ℝ) :=
      div_nonneg (cnt_nonneg u (Set.Icc a b) N) (by positivity)
    linarith

/-- One-sided upper bound for the counting function, valid for any interval inside `[0, 1]`. -/
lemma cnt_upper_eventually (u : ℕ → ℝ) (Hu : AvgHyp u) {a b δ η : ℝ} (ha0 : 0 ≤ a)
    (hab : a ≤ b) (hb1 : b ≤ 1) (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, cnt u (Set.Icc a b) N / (N : ℝ) ≤ (b - a + 4 * δ) + η := by
  set δs : ℝ := min (δ/2) (η/16) with hδsdef
  have hδs : 0 < δs := lt_min (by linarith) (by linarith)
  have hδsδ : δs < δ := by
    have h1 : δs ≤ δ/2 := min_le_left _ _
    linarith
  have hδsη : 8 * δs ≤ η/2 := by
    have h1 : δs ≤ η/16 := min_le_right _ _
    linarith
  have hB_ev : ∀ᶠ N : ℕ in atTop, (a - 2 * δ) - η/2 ≤ cnt u (Set.Icc δ (a - δ)) N / (N : ℝ) := by
    by_cases hcase : δ ≤ a - δ
    · filter_upwards [cnt_lower_eventually u Hu (a := δ) (b := a - δ) (δ := δs)
        (η := η/4) hcase hδs (by linarith) (by linarith) (by linarith)] with N hN
      linarith [hδsη]
    · have hempty : Set.Icc δ (a - δ) = ∅ := Set.Icc_eq_empty hcase
      filter_upwards with N
      have hzero : cnt u (Set.Icc δ (a - δ)) N = 0 := by
        rw [cnt_eq_sum]
        simp [oneInd, hempty]
      rw [hzero, zero_div]
      linarith
  have hC_ev : ∀ᶠ N : ℕ in atTop,
      (1 - b - 2 * δ) - η/2 ≤ cnt u (Set.Icc (b + δ) (1 - δ)) N / (N : ℝ) := by
    by_cases hcase : (b + δ) ≤ (1 - δ)
    · filter_upwards [cnt_lower_eventually u Hu (a := b + δ) (b := 1 - δ) (δ := δs)
        (η := η/4) hcase hδs (by linarith) (by linarith) (by linarith)] with N hN
      linarith [hδsη]
    · have hempty : Set.Icc (b + δ) (1 - δ) = ∅ := Set.Icc_eq_empty hcase
      filter_upwards with N
      have hzero : cnt u (Set.Icc (b + δ) (1 - δ)) N = 0 := by
        rw [cnt_eq_sum]
        simp [oneInd, hempty]
      rw [hzero, zero_div]
      linarith
  filter_upwards [hB_ev, hC_ev, eventually_ge_atTop (1 : ℕ)] with N hB hC hN
  have hsplit := cnt_add_le (u := u) (A := Set.Icc a b) (B := Set.Icc δ (a - δ))
    (C := Set.Icc (b + δ) (1 - δ)) (fun t => indicator_disjoint_le hδ hab t) N
  have hNpos : (0:ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hdiv : cnt u (Set.Icc a b) N / (N : ℝ) + (cnt u (Set.Icc δ (a - δ)) N / (N : ℝ)
      + cnt u (Set.Icc (b + δ) (1 - δ)) N / (N : ℝ)) ≤ 1 := by
    rw [← add_div, ← add_div, div_le_one hNpos]
    linarith
  linarith

/-- The counting limit for an arbitrary closed interval inside `[0, 1]`. -/
lemma tendsto_cnt (u : ℕ → ℝ) (Hu : AvgHyp u) {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d)
    (hd : d ≤ 1) :
    Tendsto (fun N : ℕ => cnt u (Set.Icc c d) N / (N : ℝ)) atTop (𝓝 (d - c)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hη4 : (0:ℝ) < ε/4 := by linarith
  set δ : ℝ := min (ε/16) (1/2) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδe : 4 * δ ≤ ε/4 := by
    have h1 : δ ≤ ε/16 := min_le_left _ _
    linarith
  have hlow : ∀ᶠ N : ℕ in atTop, (d - c) - ε/2 ≤ cnt u (Set.Icc c d) N / (N:ℝ) := by
    by_cases hcase : c + δ ≤ d - δ
    · have hδ2 : 0 < δ / 2 := by positivity
      have hδc : δ / 2 < c + δ := by linarith
      have hδd : δ / 2 < 1 - (d - δ) := by linarith
      have hinner := cnt_lower_eventually u Hu (a := c + δ) (b := d - δ) (δ := δ/2)
        (η := ε/4) hcase hδ2 hδc hδd hη4
      filter_upwards [hinner] with N hN
      have hmono : cnt u (Set.Icc (c + δ) (d - δ)) N ≤ cnt u (Set.Icc c d) N :=
        cnt_subset (fun t => indicator_subset hδ t) N
      have h2 : cnt u (Set.Icc (c + δ) (d - δ)) N / (N:ℝ) ≤ cnt u (Set.Icc c d) N / (N:ℝ) := by
        rw [div_eq_inv_mul, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hmono (by positivity)
      linarith
    · filter_upwards with N
      have h1 : (0:ℝ) ≤ cnt u (Set.Icc c d) N / (N:ℝ) :=
        div_nonneg (cnt_nonneg u _ N) (by positivity)
      linarith
  have hup : ∀ᶠ N : ℕ in atTop, cnt u (Set.Icc c d) N / (N:ℝ) ≤ (d - c) + ε/2 := by
    have h := cnt_upper_eventually u Hu hc hcd hd hδ hη4
    filter_upwards [h] with N hN
    linarith
  refine eventually_atTop.mp ?_
  filter_upwards [hlow, hup] with N h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
lemma tendsto_cesaro_geom {z : ℂ} (hz_norm : ‖z‖ = 1) (hz : z ≠ 1) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, z ^ n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbd : ∀ N : ℕ, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, z ^ n‖ ≤
      (2 / ‖z - 1‖) / (N : ℝ) := by
    intro N
    by_cases hN : N = 0
    · simp [hN]
    · rw [geom_sum_eq hz N, norm_mul, norm_inv, Complex.norm_natCast, norm_div]
      have hnum : ‖z ^ N - 1‖ ≤ 2 := by
        calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = ‖z‖ ^ N + 1 := by simp [norm_pow]
          _ = 2 := by rw [hz_norm]; norm_num
      have hden : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
      have hdiv : ‖z ^ N - 1‖ / ‖z - 1‖ ≤ 2 / ‖z - 1‖ :=
        div_le_div_of_nonneg_right hnum hden.le
      have hN_nonneg : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
      calc (N : ℝ)⁻¹ * (‖z ^ N - 1‖ / ‖z - 1‖)
          ≤ (N : ℝ)⁻¹ * (2 / ‖z - 1‖) := mul_le_mul_of_nonneg_left hdiv hN_nonneg
        _ = (2 / ‖z - 1‖) / (N : ℝ) := by ring
  exact squeeze_zero (fun N => norm_nonneg _) hbd
    (tendsto_const_div_atTop_nhds_zero_nat (2 / ‖z - 1‖))

lemma weylHyp_irr {β : ℝ} (hβ : Irrational β) : WeylHyp (fun n : ℕ => (n : ℝ) * β) := by
  intro k hk
  set z : ℂ := fourier k (β : Torus)
  have hz_norm : ‖z‖ = 1 := Circle.norm_coe _
  have hconv : ∀ N : ℕ, favg (fun n : ℕ => (n : ℝ) * β) k N =
      (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, z ^ n := by
    intro N
    unfold favg
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    change fourier k (((n : ℝ) * β : ℝ) : Torus) = (fourier k (β : Torus)) ^ n
    rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hz1 : z ≠ 1 := by
    intro hz1
    have h0 : AddCircle.toCircle (k • (β : Torus)) =
        AddCircle.toCircle (0 : Torus) := by
      apply Subtype.ext
      change (fourier k (β : Torus)) = (1 : ℂ) at hz1
      simpa [fourier_apply, AddCircle.toCircle_zero] using hz1
    have hq0 : k • (β : Torus) = 0 :=
      AddCircle.injective_toCircle one_ne_zero h0
    rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff] at hq0
    rw [AddSubgroup.mem_zmultiples_iff] at hq0
    obtain ⟨m, hm⟩ := hq0
    simp only [zsmul_eq_mul, mul_one] at hm
    have hrat : ((m : ℚ) / (k : ℚ) : ℝ) = β := by
      push_cast
      have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      field_simp
      linarith
    exact hβ ⟨(m : ℚ) / (k : ℚ), by simpa using hrat⟩
  simp_rw [hconv]
  exact tendsto_cesaro_geom hz_norm hz1

lemma tendsto_cnt' (u : ℕ → ℝ) (Hu : AvgHyp u) {c d : ℝ} (hc : 0 ≤ c) (hd : d ≤ 1) :
    Tendsto (fun N : ℕ => cnt u (Set.Icc c d) N / (N : ℝ)) atTop (𝓝 (max 0 (d - c))) := by
  by_cases hcd : c ≤ d
  · rw [max_eq_right (by linarith)]
    exact tendsto_cnt u Hu hc hcd hd
  · rw [max_eq_left (by linarith)]
    have hE : Set.Icc c d = ∅ := Set.Icc_eq_empty hcd
    simp [hE, cnt]

lemma floor_split (n r k : ℕ) (α : ℝ) :
    ⌊((n + k * r : ℕ) : ℝ) * α⌋ = ⌊(n : ℝ) * α⌋ + k * ⌊(r : ℝ) * α⌋ +
      ⌊Int.fract ((n : ℝ) * α) + k * Int.fract ((r : ℝ) * α)⌋ := by
  have h : ((n + k * r : ℕ) : ℝ) * α = (Int.fract ((n : ℝ) * α) + k * Int.fract ((r : ℝ) * α)) +
      ((⌊(n : ℝ) * α⌋ + k * ⌊(r : ℝ) * α⌋ : ℤ) : ℝ) := by
    simp only [Int.fract]
    push_cast
    ring
  rw [h, Int.floor_add_intCast]
  ring

lemma key_int (n r m1 m2 m3 : ℤ) (h1 : 0 ≤ m1) (h1' : m1 ≤ 1) (h2 : 0 ≤ m2) (h2' : m2 ≤ 2)
    (h3 : 0 ≤ m3) (h3' : m3 ≤ 3) (hr : 0 < r) (hn : 12 * r < n) :
    n * (-3*m1 + 3*m2 - m3) + r * (-3*m1 + 6*m2 - 3*m3) = 0 ↔
      (m1 = 0 ∧ m2 = 0 ∧ m3 = 0) ∨ (m1 = 1 ∧ m2 = 2 ∧ m3 = 3) := by
  interval_cases m1 <;> interval_cases m2 <;> interval_cases m3 <;> omega

lemma floor_bounds {x s : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hs0 : 0 ≤ s) (hs1 : s < 1) (k : ℕ) :
    0 ≤ ⌊x + k * s⌋ ∧ ⌊x + k * s⌋ ≤ k := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  constructor
  · exact Int.floor_nonneg.mpr (by positivity)
  · have hks : (k : ℝ) * s ≤ k := mul_le_of_le_one_right hk hs1.le
    have := Int.floor_lt.mpr (show x + k * s < ((k + 1 : ℤ) : ℝ) by push_cast; linarith)
    omega

lemma cond_iff {x s : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ((⌊x + (1:ℕ) * s⌋ = 0 ∧ ⌊x + (2:ℕ) * s⌋ = 0 ∧ ⌊x + (3:ℕ) * s⌋ = 0) ∨
      (⌊x + (1:ℕ) * s⌋ = 1 ∧ ⌊x + (2:ℕ) * s⌋ = 2 ∧ ⌊x + (3:ℕ) * s⌋ = 3)) ↔
      (x + 3 * s < 1 ∨ 3 ≤ x + 3 * s) := by
  push_cast
  simp only [one_mul, Int.floor_eq_iff]
  push_cast
  constructor
  · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩)
    · left; linarith [h.2]
    · right; linarith [h.1]
  · rintro (h | h)
    · left; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
    · right; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

lemma seq_eq (n : ℕ) : OMA.S_mo_98736.sequence n =
    Real.sqrt 2 * (((n : ℤ) * ⌊(n : ℝ) * Real.sqrt 3⌋ : ℤ) : ℝ) := by
  unfold OMA.S_mo_98736.sequence
  push_cast
  ring

lemma td_iff (n r : ℕ) (hr : 0 < r) (hn : 12 * r < n) :
    OMA.S_mo_98736.thirdDifference n r = 0 ↔
      (Int.fract ((n : ℝ) * Real.sqrt 3) + 3 * Int.fract ((r : ℝ) * Real.sqrt 3) < 1 ∨
        3 ≤ Int.fract ((n : ℝ) * Real.sqrt 3) + 3 * Int.fract ((r : ℝ) * Real.sqrt 3)) := by
  set α := Real.sqrt 3 with hα
  set x := Int.fract ((n : ℝ) * α)
  set s := Int.fract ((r : ℝ) * α)
  have hx0 : 0 ≤ x := Int.fract_nonneg _
  have hx1 : x < 1 := Int.fract_lt_one _
  have hs0 : 0 ≤ s := Int.fract_nonneg _
  have hs1 : s < 1 := Int.fract_lt_one _
  rw [← cond_iff hx0 hx1 hs0 hs1]
  have e1 := floor_split n r 1 α
  have e2 := floor_split n r 2 α
  have e3 := floor_split n r 3 α
  have b1 := floor_bounds hx0 hx1 hs0 hs1 1
  have b2 := floor_bounds hx0 hx1 hs0 hs1 2
  have b3 := floor_bounds hx0 hx1 hs0 hs1 3
  set m1 := ⌊x + ((1:ℕ):ℝ) * s⌋
  set m2 := ⌊x + ((2:ℕ):ℝ) * s⌋
  set m3 := ⌊x + ((3:ℕ):ℝ) * s⌋
  set A := ⌊(n : ℝ) * α⌋
  set q := ⌊(r : ℝ) * α⌋
  have hTD : OMA.S_mo_98736.thirdDifference n r = Real.sqrt 2 *
      (((n : ℤ) * (-3*m1 + 3*m2 - m3) + (r : ℤ) * (-3*m1 + 6*m2 - 3*m3) : ℤ) : ℝ) := by
    unfold OMA.S_mo_98736.thirdDifference
    rw [seq_eq, seq_eq, seq_eq, seq_eq]
    have r1 : n + r = n + 1 * r := by ring
    rw [r1, e1, e2, e3]
    push_cast
    ring
  rw [hTD, mul_eq_zero, Int.cast_eq_zero]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  simp only [hs2, false_or]
  exact key_int n r m1 m2 m3 (by simpa using b1.1) (by simpa using b1.2) (by simpa using b2.1)
    (by simpa using b2.2) (by simpa using b3.1) (by simpa using b3.2)
    (by exact_mod_cast hr) (by exact_mod_cast hn)

lemma not_int (n r : ℕ) (hr : 0 < r) (z : ℤ) :
    Int.fract ((n : ℝ) * Real.sqrt 3) + 3 * Int.fract ((r : ℝ) * Real.sqrt 3) ≠ z := by
  intro h
  have hirr : Irrational (((n + 3 * r : ℕ) : ℝ) * Real.sqrt 3) :=
    (Nat.prime_three.irrational_sqrt).natCast_mul (by omega)
  apply hirr.ne_int (z + ⌊(n : ℝ) * Real.sqrt 3⌋ + 3 * ⌊(r : ℝ) * Real.sqrt 3⌋)
  simp only [Int.fract] at h
  push_cast
  linarith

lemma sum_abs_bound (F G : ℕ → ℝ) (K : ℕ) (hFG1 : ∀ n, |F n - G n| ≤ 2)
    (hFG : ∀ n, K < n → F n = G n) (N : ℕ) :
    ∑ n ∈ Finset.range N, |F n - G n| ≤ 2 * ((min N (K + 1) : ℕ) : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    by_cases hN : K < N
    · rw [hFG N hN, sub_self, abs_zero, add_zero]
      have : min (N + 1) (K + 1) = min N (K + 1) := by omega
      rw [this]; exact ih
    · have : min (N + 1) (K + 1) = min N (K + 1) + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_one]
      linarith [hFG1 N]

end

end OMA.W98736


open OMA.W98736 in
theorem OMA.solution : type_of% @OMA.S_mo_98736.main := by
  classical
  intro r hr
  intro s
  have hirr : Irrational (Real.sqrt 3) := by
    simpa using (Nat.prime_three.irrational_sqrt)
  let u : ℕ → ℝ := fun n => Int.fract ((n : ℝ) * Real.sqrt 3)
  have Hu : AvgHyp u := avgHyp_fract _ (weylHyp_irr hirr)
  have hs0 : 0 ≤ s := Int.fract_nonneg _
  have hs1 : s < 1 := Int.fract_lt_one _
  have hA := tendsto_cnt' u Hu (c := 0) (d := 1 - 3 * s) le_rfl (by linarith)
  have hB := tendsto_cnt' u Hu (c := 3 - 3 * s) (d := 1) (by linarith) le_rfl
  let F : ℕ → ℝ := fun n =>
    if 1 ≤ n ∧ OMA.S_mo_98736.thirdDifference n r = 0 then 1 else 0
  let G : ℕ → ℝ := fun n =>
    oneInd (Set.Icc 0 (1 - 3 * s)) (u n) + oneInd (Set.Icc (3 - 3 * s) 1) (u n)
  have hFG : ∀ n, 12 * r < n → F n = G n := by
    intro n hn
    have hn1 : 1 ≤ n := by omega
    have key := td_iff n r hr hn
    have hne1 := not_int n r hr 1
    have hne3 := not_int n r hr 3
    have hx0 : 0 ≤ u n := Int.fract_nonneg _
    have hx1 : u n < 1 := Int.fract_lt_one _
    have hc : (1 ≤ n ∧ OMA.S_mo_98736.thirdDifference n r = 0) ↔
        (u n + 3 * s < 1 ∨ 3 ≤ u n + 3 * s) := by
      rw [key]; simp [hn1, u, s]
    simp only [F, G, oneInd, Set.indicator_apply, Set.mem_Icc, hc]
    push_cast at hne1 hne3
    change u n + 3 * s ≠ 1 at hne1
    change u n + 3 * s ≠ 3 at hne3
    rcases lt_trichotomy (u n + 3 * s) 1 with h | h | h
    · rw [if_pos (Or.inl h), if_pos ⟨hx0, by linarith⟩, if_neg (by rintro ⟨h1, h2⟩; linarith)]
      norm_num
    · exact absurd h hne1
    · rcases lt_trichotomy (u n + 3 * s) 3 with h' | h' | h'
      · rw [if_neg (by rintro (h2 | h2) <;> linarith),
          if_neg (by rintro ⟨h1, h2⟩; linarith), if_neg (by rintro ⟨h1, h2⟩; linarith)]
        norm_num
      · exact absurd h' hne3
      · rw [if_pos (Or.inr h'.le), if_neg (by rintro ⟨h1, h2⟩; linarith),
          if_pos ⟨by linarith, hx1.le⟩]
        norm_num
  have hFG1 : ∀ n, |F n - G n| ≤ 2 := by
    intro n
    simp only [F, G, oneInd, Set.indicator_apply]
    split_ifs <;> norm_num
  have hcount : ∀ N : ℕ, OMA.S_mo_98736.proportion r N =
      (∑ n ∈ Finset.range (N + 1), F n) / N := by
    intro N
    unfold OMA.S_mo_98736.proportion
    simp only [F]
    rw [Finset.sum_boole]
    congr 2
    apply congrArg Finset.card
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨by omega, h1, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h2, by omega⟩, h3⟩
  have hGsum : ∀ N : ℕ, ∑ n ∈ Finset.range N, G n =
      cnt u (Set.Icc 0 (1 - 3 * s)) N + cnt u (Set.Icc (3 - 3 * s) 1) N := by
    intro N
    rw [cnt_eq_sum, cnt_eq_sum, ← Finset.sum_add_distrib]
  have hbound : ∀ N : ℕ, |(∑ n ∈ Finset.range (N + 1), F n) - (∑ n ∈ Finset.range N, G n)|
      ≤ 2 * (12 * (r : ℝ) + 1) + 1 := by
    intro N
    rw [Finset.sum_range_succ]
    have h1 := sum_abs_bound F G (12 * r) hFG1 hFG N
    have h2 : |∑ n ∈ Finset.range N, (F n - G n)| ≤ ∑ n ∈ Finset.range N, |F n - G n| :=
      Finset.abs_sum_le_sum_abs _ _
    have h3 : ((min N (12 * r + 1) : ℕ) : ℝ) ≤ 12 * (r : ℝ) + 1 := by
      have : min N (12 * r + 1) ≤ 12 * r + 1 := min_le_right _ _
      exact_mod_cast this
    have hF : |F N| ≤ 1 := by
      simp only [F]
      split_ifs <;> norm_num
    rw [Finset.sum_sub_distrib] at h2
    rw [show (∑ n ∈ Finset.range N, F n) + F N - (∑ n ∈ Finset.range N, G n) =
      ((∑ n ∈ Finset.range N, F n) - (∑ n ∈ Finset.range N, G n)) + F N by ring]
    have h4 := abs_add_le ((∑ n ∈ Finset.range N, F n) - (∑ n ∈ Finset.range N, G n)) (F N)
    linarith
  have hdiff : Tendsto (fun N : ℕ => OMA.S_mo_98736.proportion r N -
      (cnt u (Set.Icc 0 (1 - 3 * s)) N / N + cnt u (Set.Icc (3 - 3 * s) 1) N / N))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _
      (tendsto_const_div_atTop_nhds_zero_nat (2 * (12 * (r : ℝ) + 1) + 1))
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [Real.norm_eq_abs, hcount N, ← add_div, ← hGsum N, ← sub_div, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (hbound N) (Nat.cast_nonneg N)
  have hall := (hA.add hB).add hdiff
  rw [show (1 : ℝ) - 3 * s - 0 = 1 - 3 * s by ring,
    show (1 : ℝ) - (3 - 3 * s) = 3 * s - 2 by ring, add_zero] at hall
  exact hall.congr (fun N => by ring)
