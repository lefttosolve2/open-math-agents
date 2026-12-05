import OMAStatements.S_mo_483919

/-!
# Proof for `mo-483919`

Part 1: Using the finite-dimensional linear growth bound `N (z, w) ≤ C (|z| + ‖w‖)` and
Gaussian exponential moments, we prove `N (g + (t, 0))` and `exp (t * g.1 - t^2 / 2) * N g` are
`μ`-integrable, push forward `gaussianReal 0 1` by `z ↦ z + t` to `gaussianReal t 1`, rewrite its
density relative to `gaussianReal 0 1`, eliminate the linear term `∫ g, g.1 * N g ∂μ = 0` by
antipodal symmetry `g ↦ -g` (via `gaussianReal_map_neg` and `stdGaussian_map`), and pass to the
`t → 0` limit via dominated convergence with a global MVT remainder bound.

Part 2: Choosing the product norm `N_M (x, y, z) = |x| + max |y| (M * |z|)` decouples the `x`
increment (`𝔼[|X + t| - |X|] > 0`, independent of `M`) from the `y` increment
(`0 ≤ 𝔼[max |Y + t| (M |Z|) - max |Y| (M |Z|)] → 0` as `M → ∞` by DCT since `Z ≠ 0` a.e.).
-/

namespace OMA.P_mo_483919

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

private lemma isNorm_neg {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    {N : V → ℝ} (hN : OMA.S_mo_483919.IsNorm N) (x : V) : N (-x) = N x := by
  have h := hN.2.2.2.2 (-1) x
  simpa using h

private lemma abs_isNorm_sub_le {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    {N : V → ℝ} (hN : OMA.S_mo_483919.IsNorm N) (x y : V) :
    |N x - N y| ≤ N (x - y) := by
  have h1 : N x - N y ≤ N (x - y) := by
    have := hN.2.2.2.1 (x - y) y
    simpa [sub_add_cancel] using this
  have h2 : N y - N x ≤ N (x - y) := by
    have := hN.2.2.2.1 (y - x) x
    rw [sub_add_cancel, show y - x = -(x - y) by abel, isNorm_neg hN] at this
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma isNorm_le_linear {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {N : (ℝ × E) → ℝ} (hN : OMA.S_mo_483919.IsNorm N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, ∀ w : E, N (z, w) ≤ C * (|z| + ‖w‖) := by
  have hbdd : BddAbove (N '' Metric.sphere (0 : ℝ × E) 1) :=
    (isCompact_sphere (0 : ℝ × E) 1).bddAbove_image hN.1.continuousOn
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨max M 0, le_max_right M 0, fun z w => ?_⟩
  let u : ℝ × E := (z, w)
  have hu_le : N u ≤ max M 0 * ‖u‖ := by
    by_cases hu : u = 0
    · rw [hu, hN.2.2.1 0 |>.mpr rfl, norm_zero, mul_zero]
    · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hsph : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : ℝ × E) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hnorm_pos.ne']
      have hbound : N (‖u‖⁻¹ • u) ≤ max M 0 :=
        le_trans (hM ⟨‖u‖⁻¹ • u, hsph, rfl⟩) (le_max_left M 0)
      calc
        N u = N (‖u‖ • (‖u‖⁻¹ • u)) := by
          rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
        _ = ‖u‖ * N (‖u‖⁻¹ • u) := by
          rw [hN.2.2.2.2 ‖u‖ _, abs_of_pos hnorm_pos]
        _ ≤ ‖u‖ * max M 0 := mul_le_mul_of_nonneg_left hbound hnorm_pos.le
        _ = max M 0 * ‖u‖ := mul_comm _ _
  have hnorm_u : ‖u‖ ≤ |z| + ‖w‖ :=
    max_le (le_add_of_nonneg_right (norm_nonneg w)) (le_add_of_nonneg_left (abs_nonneg z))
  exact hu_le.trans (mul_le_mul_of_nonneg_left hnorm_u (le_max_right M 0))

private lemma exp_mul_abs_le (b z : ℝ) (_hb : 0 ≤ b) :
    Real.exp (b * |z|) ≤ Real.exp (b * z) + Real.exp (-b * z) := by
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz]
    exact le_add_of_nonneg_right (Real.exp_nonneg _)
  · rw [abs_of_nonpos hz, mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_nonneg _)

private lemma integrable_exp_abs_gaussianReal {b : ℝ} (hb : 0 ≤ b) :
    Integrable (fun z : ℝ => Real.exp (b * |z|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_gaussianReal b).add
    (integrable_exp_mul_gaussianReal (-b))).mono' ?_ ?_
  · exact (Continuous.aestronglyMeasurable (by fun_prop))
  · filter_upwards with z
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact exp_mul_abs_le b z hb

private lemma prod_mul_integrable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α → ℝ} {g : β → ℝ} (hf : Integrable f μ) (hg : Integrable g ν) :
    Integrable (fun p : α × β => f p.1 * g p.2) (μ.prod ν) := by
  rw [integrable_prod_iff]
  · refine ⟨?_, ?_⟩
    · filter_upwards with x
      exact hg.const_mul (f x)
    · have hint : Integrable (fun x => |f x| * ∫ y, |g y| ∂ν) μ := hf.norm.mul_const _
      refine hint.congr ?_
      filter_upwards with x
      simp only [Real.norm_eq_abs, abs_mul, integral_const_mul]
  · exact (hf.aestronglyMeasurable.comp_fst).mul (hg.aestronglyMeasurable.comp_snd)

private lemma integrable_exp_abs_mul_N {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {N : (ℝ × E) → ℝ} (hN : OMA.S_mo_483919.IsNorm N) {b : ℝ} (hb : 0 ≤ b) :
    Integrable (fun p : ℝ × E => Real.exp (b * |p.1|) * N p)
      ((gaussianReal 0 1).prod (stdGaussian E)) := by
  obtain ⟨C, hC, hNle⟩ := isNorm_le_linear hN
  have h1 : Integrable (fun z : ℝ => Real.exp ((b + 1) * |z|)) (gaussianReal 0 1) :=
    integrable_exp_abs_gaussianReal (by positivity)
  have h2 : Integrable (fun z : ℝ => Real.exp (b * |z|)) (gaussianReal 0 1) :=
    integrable_exp_abs_gaussianReal hb
  have hw1 : Integrable (fun _ : E => (1 : ℝ)) (stdGaussian E) := integrable_const 1
  have hw2 : Integrable (fun w : E => ‖w‖) (stdGaussian E) :=
    (IsGaussian.integrable_fun_id (μ := stdGaussian E)).norm
  have hdom : Integrable (fun p : ℝ × E =>
      C * (Real.exp ((b + 1) * |p.1|) * (1 : ℝ) + Real.exp (b * |p.1|) * ‖p.2‖))
      ((gaussianReal 0 1).prod (stdGaussian E)) :=
    ((prod_mul_integrable h1 hw1).add (prod_mul_integrable h2 hw2)).const_mul C
  have hcN : Continuous N := hN.1
  refine hdom.mono' ?_ ?_
  · exact ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_abs.comp continuous_fst))).mul hcN).aestronglyMeasurable
  · filter_upwards with ⟨z, w⟩
    have hnonneg : 0 ≤ Real.exp (b * |z|) * N (z, w) :=
      mul_nonneg (Real.exp_nonneg _) (hN.2.1 (z, w))
    rw [Real.norm_of_nonneg hnonneg]
    have hzw : |z| * Real.exp (b * |z|) ≤ Real.exp ((b + 1) * |z|) := by
      have hexp : |z| ≤ Real.exp |z| := by linarith [Real.add_one_le_exp |z|]
      calc
        |z| * Real.exp (b * |z|) ≤ Real.exp |z| * Real.exp (b * |z|) :=
          mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg _)
        _ = Real.exp ((b + 1) * |z|) := by
          rw [← Real.exp_add]
          ring_nf
    calc
      Real.exp (b * |z|) * N (z, w)
          ≤ Real.exp (b * |z|) * (C * (|z| + ‖w‖)) :=
        mul_le_mul_of_nonneg_left (hNle z w) (Real.exp_nonneg _)
      _ = C * (|z| * Real.exp (b * |z|) + Real.exp (b * |z|) * ‖w‖) := by ring
      _ ≤ C * (Real.exp ((b + 1) * |z|) * 1 + Real.exp (b * |z|) * ‖w‖) := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        linarith

private lemma abs_exp_sub_one_le (u : ℝ) : |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
  let f : ℝ → ℝ := fun s => Real.exp (s * u) - 1
  let f' : ℝ → ℝ := fun s => u * Real.exp (s * u)
  have hf : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' s) (Set.Icc 0 1) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ => x * u) u s := by simpa using (hasDerivAt_id s).mul_const u
    have h2 : HasDerivAt f (Real.exp (s * u) * u) s := h1.exp.sub_const 1
    have heq : Real.exp (s * u) * u = f' s := by dsimp [f']; ring
    rw [← heq]
    exact h2.hasDerivWithinAt
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖f' s‖ ≤ |u| * Real.exp |u| := by
    intro s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg u)
    calc
      s * u ≤ |s * u| := le_abs_self _
      _ = |s| * |u| := abs_mul s u
      _ = s * |u| := by rw [abs_of_nonneg hs.1]
      _ ≤ 1 * |u| := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg u)
      _ = |u| := one_mul _
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hf hbound ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simpa [f] using hmvt

private lemma abs_exp_sub_one_sub_le (u : ℝ) : |Real.exp u - 1 - u| ≤ u ^ 2 * Real.exp |u| := by
  let f : ℝ → ℝ := fun s => Real.exp (s * u) - 1 - s * u
  let f' : ℝ → ℝ := fun s => u * (Real.exp (s * u) - 1)
  have hf : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' s) (Set.Icc 0 1) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ => x * u) u s := by simpa using (hasDerivAt_id s).mul_const u
    have h2 : HasDerivAt f (Real.exp (s * u) * u - u) s := (h1.exp.sub_const 1).sub h1
    have heq : Real.exp (s * u) * u - u = f' s := by dsimp [f']; ring
    rw [← heq]
    exact h2.hasDerivWithinAt
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖f' s‖ ≤ u ^ 2 * Real.exp |u| := by
    intro s hs
    rw [Real.norm_eq_abs, abs_mul]
    have hsub := abs_exp_sub_one_le (s * u)
    have hsu : |s * u| ≤ |u| := by
      rw [abs_mul, abs_of_nonneg hs.1]
      nlinarith [hs.2, abs_nonneg u]
    calc
      |u| * |Real.exp (s * u) - 1|
          ≤ |u| * (|s * u| * Real.exp |s * u|) :=
        mul_le_mul_of_nonneg_left hsub (abs_nonneg u)
      _ ≤ |u| * (|u| * Real.exp |u|) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hsu (Real.exp_le_exp.mpr hsu) (Real.exp_nonneg _) (abs_nonneg u))
          (abs_nonneg u)
      _ = u ^ 2 * Real.exp |u| := by
        rw [← mul_assoc, abs_mul_abs_self, sq]
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hf hbound ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simpa [f] using hmvt

private lemma abs_exp_taylor2_le (u : ℝ) :
    |Real.exp u - 1 - u - u ^ 2 / 2| ≤ |u| ^ 3 * Real.exp |u| := by
  let f : ℝ → ℝ := fun s => Real.exp (s * u) - 1 - s * u - (s * u) ^ 2 / 2
  let f' : ℝ → ℝ := fun s => u * (Real.exp (s * u) - 1 - s * u)
  have hf : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' s) (Set.Icc 0 1) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ => x * u) u s := by simpa using (hasDerivAt_id s).mul_const u
    have h2 : HasDerivAt (fun x : ℝ => (x * u) ^ 2 / 2) ((2 * (s * u) * u) / 2) s := by
      simpa [pow_one] using ((h1.pow 2).div_const 2)
    have h3 : HasDerivAt f (Real.exp (s * u) * u - u - (2 * (s * u) * u) / 2) s :=
      ((h1.exp.sub_const 1).sub h1).sub h2
    have heq : Real.exp (s * u) * u - u - (2 * (s * u) * u) / 2 = f' s := by dsimp [f']; ring
    rw [← heq]
    exact h3.hasDerivWithinAt
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖f' s‖ ≤ |u| ^ 3 * Real.exp |u| := by
    intro s hs
    rw [Real.norm_eq_abs, abs_mul]
    have hsub := abs_exp_sub_one_sub_le (s * u)
    have hsu : |s * u| ≤ |u| := by
      rw [abs_mul, abs_of_nonneg hs.1]
      nlinarith [hs.2, abs_nonneg u]
    have hsu_sq : (s * u) ^ 2 ≤ u ^ 2 := by
      rw [← sq_abs (s * u), ← sq_abs u]
      exact sq_le_sq' (by linarith [abs_nonneg (s * u)]) hsu
    calc
      |u| * |Real.exp (s * u) - 1 - s * u|
          ≤ |u| * ((s * u) ^ 2 * Real.exp |s * u|) :=
        mul_le_mul_of_nonneg_left hsub (abs_nonneg u)
      _ ≤ |u| * (u ^ 2 * Real.exp |u|) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hsu_sq (Real.exp_le_exp.mpr hsu) (Real.exp_nonneg _) (sq_nonneg u))
          (abs_nonneg u)
      _ = |u| ^ 3 * Real.exp |u| := by
        rw [← sq_abs u]
        ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hf hbound ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simpa [f] using hmvt

private lemma prod_gaussian_neg_map {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] :
    Measure.map (fun p : ℝ × E => (-p.1, -p.2)) ((gaussianReal 0 1).prod (stdGaussian E)) =
      (gaussianReal 0 1).prod (stdGaussian E) := by
  have h1 : Measure.map (fun z : ℝ => -z) (gaussianReal 0 1) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have h2 : Measure.map (fun w : E => -w) (stdGaussian E) = stdGaussian E := by
    simpa using stdGaussian_map (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E)
  have hprod : (fun p : ℝ × E => (-p.1, -p.2)) = Prod.map (fun z : ℝ => -z) (fun w : E => -w) :=
    rfl
  rw [hprod, ← Measure.map_prod_map (gaussianReal 0 1) (stdGaussian E) measurable_neg measurable_neg,
    h1, h2]

private lemma gaussian_neg_map :
    Measure.map (fun z : ℝ => -z) (gaussianReal 0 1) = gaussianReal 0 1 := by
  rw [gaussianReal_map_neg, neg_zero]

private lemma part1 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (N : (ℝ × E) → ℝ) (hN : OMA.S_mo_483919.IsNorm N) :
    let μ := (gaussianReal 0 1).prod (stdGaussian E)
    (∀ t : ℝ, OMA.S_mo_483919.increment μ N (t, 0) =
      (∫ g, Real.exp (t * g.1 - t ^ 2 / 2) * N g ∂μ) - ∫ g, N g ∂μ) ∧
    Tendsto (fun t : ℝ => OMA.S_mo_483919.increment μ N (t, 0) / t ^ 2)
      (nhdsWithin 0 {0}ᶜ) (𝓝 ((∫ g, (g.1 ^ 2 - 1) * N g ∂μ) / 2)) := by
  intro μ
  let γ := gaussianReal 0 1
  let σ := stdGaussian E
  have hcN : Continuous N := hN.1
  have hN_int : Integrable N μ := by
    simpa using integrable_exp_abs_mul_N hN (b := 0) le_rfl
  have hshift_int : ∀ t : ℝ, Integrable (fun g : ℝ × E => N (g + (t, 0))) μ := by
    intro t
    have hdom : Integrable (fun g : ℝ × E => N g + N (t, 0)) μ :=
      hN_int.add (integrable_const _)
    refine hdom.mono' ?_ ?_
    · exact (hcN.comp (continuous_id.add continuous_const)).aestronglyMeasurable
    · filter_upwards with g
      rw [Real.norm_of_nonneg (hN.2.1 _)]
      exact hN.2.2.2.1 g (t, 0)
  have hexp_int : ∀ t : ℝ, Integrable (fun g : ℝ × E => Real.exp (t * g.1 - t ^ 2 / 2) * N g) μ := by
    intro t
    refine (integrable_exp_abs_mul_N hN (abs_nonneg t)).mono' ?_ ?_
    · exact ((Real.continuous_exp.comp
        ((continuous_const.mul continuous_fst).sub continuous_const)).mul hcN).aestronglyMeasurable
    · filter_upwards with ⟨z, w⟩
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hN.2.1 _))]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hN.2.1 _)
      have htz : t * z ≤ |t| * |z| := by
        calc
          t * z ≤ |t * z| := le_abs_self _
          _ = |t| * |z| := abs_mul t z
      linarith [sq_nonneg t]
  have hcov : ∀ t : ℝ,
      ∫ g, N (g + (t, 0)) ∂μ = ∫ g, Real.exp (t * g.1 - t ^ 2 / 2) * N g ∂μ := by
    intro t
    rw [integral_prod _ (hshift_int t), integral_prod _ (hexp_int t)]
    let F : ℝ → ℝ := fun u => ∫ w, N (u, w) ∂σ
    have hF_cont : Continuous F := by
      refine continuous_iff_continuousAt.mpr fun u₀ => ?_
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨C, hC, hNle⟩ := isNorm_le_linear hN
      refine ⟨ε / (C + 1), div_pos hε (by positivity), fun u hu => ?_⟩
      have hdiff : ∀ w : E, |N (u, w) - N (u₀, w)| ≤ C * |u - u₀| := fun w => by
        have h1 := abs_isNorm_sub_le hN (u, w) (u₀, w)
        have heq : ((u, w) : ℝ × E) - (u₀, w) = (u - u₀, 0) := by ext <;> simp
        rw [heq] at h1
        have h2 := hNle (u - u₀) 0
        rw [norm_zero, add_zero] at h2
        exact h1.trans h2
      have hIntu : Integrable (fun w => N (u, w)) σ :=
        (hcN.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable |> fun hm =>
          ((integrable_const (C * |u|)).add
            ((IsGaussian.integrable_fun_id (μ := σ)).norm.const_mul C)).mono' hm <| by
            filter_upwards with w
            dsimp only [Pi.add_apply]
            rw [Real.norm_of_nonneg (hN.2.1 _)]
            exact (hNle u w).trans (le_of_eq (by ring))
      have hIntu0 : Integrable (fun w => N (u₀, w)) σ :=
        (hcN.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable |> fun hm =>
          ((integrable_const (C * |u₀|)).add
            ((IsGaussian.integrable_fun_id (μ := σ)).norm.const_mul C)).mono' hm <| by
            filter_upwards with w
            dsimp only [Pi.add_apply]
            rw [Real.norm_of_nonneg (hN.2.1 _)]
            exact (hNle u₀ w).trans (le_of_eq (by ring))
      calc
        dist (F u) (F u₀) = |∫ w, (N (u, w) - N (u₀, w)) ∂σ| := by
          rw [Real.dist_eq, integral_sub hIntu hIntu0]
        _ ≤ ∫ w, |N (u, w) - N (u₀, w)| ∂σ := abs_integral_le_integral_abs
        _ ≤ ∫ _w : E, C * |u - u₀| ∂σ := by
          refine integral_mono ?_ (integrable_const _) hdiff
          exact (hIntu.sub hIntu0).abs
        _ = C * |u - u₀| := by simp
        _ < ε := by
          rw [Real.dist_eq] at hu
          calc
            C * |u - u₀| ≤ C * (ε / (C + 1)) :=
              mul_le_mul_of_nonneg_left hu.le hC
            _ < (C + 1) * (ε / (C + 1)) := by nlinarith [div_pos hε (by positivity : 0 < C + 1)]
            _ = ε := mul_div_cancel₀ ε (by positivity)
    calc
      ∫ z, ∫ w, N ((z, w) + (t, 0)) ∂σ ∂γ
          = ∫ z, F (z + t) ∂γ := by
        refine integral_congr_ae ?_
        filter_upwards with z
        simp [F]
      _ = ∫ u, F u ∂(Measure.map (fun z => z + t) γ) := by
        exact (integral_map ((measurable_id : Measurable fun z : ℝ => z).add_const t).aemeasurable
          hF_cont.aestronglyMeasurable).symm
      _ = ∫ u, F u ∂(gaussianReal t 1) := by
        rw [gaussianReal_map_add_const t, zero_add]
      _ = ∫ u, gaussianPDFReal t 1 u * F u := by
        rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
        simp_rw [smul_eq_mul]
      _ = ∫ u, gaussianPDFReal 0 1 u * (Real.exp (t * u - t ^ 2 / 2) * F u) := by
        congr 1
        ext u
        simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
        rw [show -(u - t) ^ 2 / 2 = -u ^ 2 / 2 + (t * u - t ^ 2 / 2) by ring, Real.exp_add]
        ring
      _ = ∫ u, Real.exp (t * u - t ^ 2 / 2) * F u ∂γ := by
        simp_rw [← smul_eq_mul]
        rw [← integral_gaussianReal_eq_integral_smul one_ne_zero]
      _ = ∫ u, ∫ w, Real.exp (t * u - t ^ 2 / 2) * N (u, w) ∂σ ∂γ := by
        refine integral_congr_ae ?_
        filter_upwards with u
        simp only [F, integral_const_mul]
  refine ⟨fun t => ?_, ?_⟩
  · dsimp [OMA.S_mo_483919.increment]
    rw [hcov t]
  · have hlin_int : Integrable (fun g : ℝ × E => g.1 * N g) μ := by
      refine (integrable_exp_abs_mul_N hN (b := 1) zero_le_one).mono' ?_ ?_
      · exact (continuous_fst.mul hcN).aestronglyMeasurable
      · filter_upwards with ⟨z, w⟩
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hN.2.1 _)]
        have hz : |z| ≤ Real.exp (1 * |z|) := by
          rw [one_mul]
          linarith [Real.add_one_le_exp |z|]
        exact mul_le_mul_of_nonneg_right hz (hN.2.1 _)
    have hlin_zero : ∫ g, g.1 * N g ∂μ = 0 := by
      have hsym : ∫ g, g.1 * N g ∂μ = ∫ g, (-g.1) * N (-g) ∂μ := by
        calc
          ∫ g, g.1 * N g ∂μ
              = ∫ g, g.1 * N g ∂(Measure.map (fun p : ℝ × E => (-p.1, -p.2)) μ) := by
            rw [prod_gaussian_neg_map]
          _ = ∫ g, (-g.1) * N (-g) ∂μ := by
            have hmeas : Measurable (fun p : ℝ × E => (-p.1, -p.2)) :=
              (measurable_neg.comp measurable_fst).prodMk (measurable_neg.comp measurable_snd)
            exact integral_map hmeas.aemeasurable (continuous_fst.mul hcN).aestronglyMeasurable
      have hneg : ∫ g, (-g.1) * N (-g) ∂μ = -∫ g, g.1 * N g ∂μ := by
        calc
          ∫ g, (-g.1) * N (-g) ∂μ
              = ∫ g, -(g.1 * N g) ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards with g
            rw [isNorm_neg hN g, neg_mul]
          _ = -∫ g, g.1 * N g ∂μ := integral_neg _
      linarith
    have hrew : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
        OMA.S_mo_483919.increment μ N (t, 0) / t ^ 2 =
          ∫ g, ((Real.exp (t * g.1 - t ^ 2 / 2) - 1 - t * g.1) / t ^ 2) * N g ∂μ := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hte : OMA.S_mo_483919.increment μ N (t, 0) =
          (∫ g, Real.exp (t * g.1 - t ^ 2 / 2) * N g ∂μ) - ∫ g, N g ∂μ := by
        dsimp [OMA.S_mo_483919.increment]
        rw [hcov t]
      rw [hte, ← integral_sub (hexp_int t) hN_int]
      have h0 : t * ∫ g, g.1 * N g ∂μ = 0 := by rw [hlin_zero, mul_zero]
      calc
        (∫ g, (Real.exp (t * g.1 - t ^ 2 / 2) * N g - N g) ∂μ) / t ^ 2
            = ((∫ g, (Real.exp (t * g.1 - t ^ 2 / 2) * N g - N g) ∂μ) -
                ∫ g, (t * (g.1 * N g)) ∂μ) / t ^ 2 := by
          rw [integral_const_mul, h0, sub_zero]
        _ = (∫ g, (Real.exp (t * g.1 - t ^ 2 / 2) * N g - N g - t * (g.1 * N g)) ∂μ) / t ^ 2 := by
          have hsub_int :
              (∫ g, (Real.exp (t * g.1 - t ^ 2 / 2) * N g - N g) ∂μ) - ∫ g, (t * (g.1 * N g)) ∂μ =
                ∫ g, (Real.exp (t * g.1 - t ^ 2 / 2) * N g - N g - t * (g.1 * N g)) ∂μ :=
            (integral_sub ((hexp_int t).sub hN_int) (hlin_int.const_mul t)).symm
          rw [hsub_int]
        _ = ∫ g, (Real.exp (t * g.1 - t ^ 2 / 2) * N g - N g - t * (g.1 * N g)) / t ^ 2 ∂μ := by
          rw [integral_div]
        _ = ∫ g, ((Real.exp (t * g.1 - t ^ 2 / 2) - 1 - t * g.1) / t ^ 2) * N g ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards with g
          ring
    have htarget : (∫ g, (g.1 ^ 2 - 1) * N g ∂μ) / 2 =
        ∫ g, ((g.1 ^ 2 - 1) / 2) * N g ∂μ := by
      rw [← integral_div]
      refine integral_congr_ae ?_
      filter_upwards with g
      ring
    rw [htarget]
    refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
    let bound : ℝ × E → ℝ := fun g =>
      (2 * (g.1 ^ 2 + 1) * Real.exp (|g.1| + 1) + 1 / 2) * N g
    have hbound_int : Integrable bound μ := by
      have hdom : Integrable (fun g : ℝ × E =>
          (4 * Real.exp 1 + 1 / 2) * (Real.exp (3 * |g.1|) * N g)) μ :=
        (integrable_exp_abs_mul_N hN (b := 3) (by positivity)).const_mul _
      refine hdom.mono' ?_ ?_
      · exact ((((continuous_const.mul ((continuous_fst.pow 2).add continuous_const)).mul
          (Real.continuous_exp.comp
            ((continuous_abs.comp continuous_fst).add continuous_const))).add
          continuous_const).mul hcN).aestronglyMeasurable
      · filter_upwards with ⟨z, w⟩
        have hnonneg : 0 ≤ bound (z, w) := mul_nonneg (by positivity) (hN.2.1 _)
        rw [Real.norm_of_nonneg hnonneg]
        have hz1 : 1 ≤ Real.exp (2 * |z|) := by
          simp [abs_nonneg z]
        have hz2 : z ^ 2 ≤ Real.exp (2 * |z|) := by
          have hexp : |z| ≤ Real.exp |z| := by linarith [Real.add_one_le_exp |z|]
          calc
            z ^ 2 = |z| * |z| := by rw [← sq_abs z, sq]
            _ ≤ Real.exp |z| * Real.exp |z| :=
              mul_le_mul hexp hexp (abs_nonneg z) (Real.exp_nonneg _)
            _ = Real.exp (2 * |z|) := by rw [← Real.exp_add]; ring_nf
        have hexp_ge : 1 ≤ Real.exp (3 * |z|) := by
          simp [abs_nonneg z]
        have hpart : 2 * (z ^ 2 + 1) * Real.exp (|z| + 1) + 1 / 2 ≤
            (4 * Real.exp 1 + 1 / 2) * Real.exp (3 * |z|) := by
          have h1 : 2 * (z ^ 2 + 1) * Real.exp (|z| + 1) ≤ 4 * Real.exp 1 * Real.exp (3 * |z|) := by
            calc
              2 * (z ^ 2 + 1) * Real.exp (|z| + 1)
                  ≤ 2 * (2 * Real.exp (2 * |z|)) * (Real.exp |z| * Real.exp 1) := by
                rw [Real.exp_add]
                gcongr
                linarith
              _ = 4 * Real.exp 1 * (Real.exp (2 * |z|) * Real.exp |z|) := by ring
              _ = 4 * Real.exp 1 * Real.exp (3 * |z|) := by rw [← Real.exp_add]; ring_nf
          linarith
        exact (mul_le_mul_of_nonneg_right hpart (hN.2.1 (z, w))).trans_eq (by ring)
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards with t
      exact (((((Real.continuous_exp.comp
        ((continuous_const.mul continuous_fst).sub continuous_const)).sub continuous_const).sub
        (continuous_const.mul continuous_fst)).div_const _).mul hcN).aestronglyMeasurable
    · have hball : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, |t| ≤ 1 ∧ t ≠ 0 := by
        have h1 : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, t ∈ Set.Icc (-1 : ℝ) 1 :=
          nhdsWithin_le_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
        filter_upwards [h1, self_mem_nhdsWithin] with t ht1 ht2
        exact ⟨abs_le.mpr ht1, ht2⟩
      filter_upwards [hball] with t ⟨ht_le, ht_ne⟩
      filter_upwards with ⟨z, w⟩
      have hpos : 0 < t ^ 2 := sq_pos_of_ne_zero ht_ne
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hN.2.1 _)]
      refine mul_le_mul_of_nonneg_right ?_ (hN.2.1 _)
      let u := t * z - t ^ 2 / 2
      have hdecomp : Real.exp (t * z - t ^ 2 / 2) - 1 - t * z =
          (Real.exp u - 1 - u) - t ^ 2 / 2 := by
        dsimp [u]; ring
      have hu_abs : |u| ≤ |z| + 1 := by
        calc
          |t * z - t ^ 2 / 2| ≤ |t * z| + |t ^ 2 / 2| := abs_sub _ _
          _ = |t| * |z| + t ^ 2 / 2 := by
            rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg t), abs_of_pos (two_pos : (0 : ℝ) < 2)]
          _ ≤ 1 * |z| + 1 ^ 2 / 2 := by
            have : t ^ 2 ≤ 1 ^ 2 := by rw [← sq_abs t]; exact sq_le_sq' (by linarith [abs_nonneg t]) ht_le
            nlinarith [abs_nonneg z]
          _ ≤ |z| + 1 := by linarith
      have hu_sq : u ^ 2 ≤ t ^ 2 * (2 * (z ^ 2 + 1)) := by
        have hsq : u ^ 2 = t ^ 2 * (z - t / 2) ^ 2 := by dsimp [u]; ring
        rw [hsq]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
        have hzt : (z - t / 2) ^ 2 ≤ 2 * (z ^ 2 + (t / 2) ^ 2) := by nlinarith [sq_nonneg (z + t / 2)]
        have ht4 : (t / 2) ^ 2 ≤ 1 := by
          have : t ^ 2 ≤ 1 := by rw [← sq_abs t]; nlinarith [abs_nonneg t, ht_le]
          linarith
        linarith
      rw [abs_div, abs_of_pos hpos, hdecomp]
      calc
        |(Real.exp u - 1 - u) - t ^ 2 / 2| / t ^ 2
            ≤ (|Real.exp u - 1 - u| + |t ^ 2 / 2|) / t ^ 2 :=
          div_le_div_of_nonneg_right (abs_sub _ _) hpos.le
        _ ≤ (u ^ 2 * Real.exp |u| + t ^ 2 / 2) / t ^ 2 := by
          gcongr
          · exact abs_exp_sub_one_sub_le u
          · rw [abs_of_nonneg (by positivity)]
        _ ≤ (t ^ 2 * (2 * (z ^ 2 + 1)) * Real.exp (|z| + 1) + t ^ 2 / 2) / t ^ 2 := by
          gcongr
        _ = 2 * (z ^ 2 + 1) * Real.exp (|z| + 1) + 1 / 2 := by
          field_simp [ht_ne]
    · filter_upwards with ⟨z, w⟩
      suffices hlim : Tendsto (fun t : ℝ => (Real.exp (t * z - t ^ 2 / 2) - 1 - t * z) / t ^ 2)
          (nhdsWithin 0 {0}ᶜ) (𝓝 ((z ^ 2 - 1) / 2)) from hlim.mul_const (N (z, w))
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      let K := (|z| + 1) ^ 3 * Real.exp (|z| + 1) + |z| / 2 + 1 / 8
      have hK_pos : 0 < K := by positivity
      refine ⟨min 1 (ε / K), lt_min zero_lt_one (div_pos hε hK_pos), fun t ht_ne ht_dist => ?_⟩
      rw [Real.dist_eq, sub_zero] at ht_dist
      have ht_le : |t| ≤ 1 := (ht_dist.le).trans (min_le_left _ _)
      have ht_lt : |t| < ε / K := lt_of_lt_of_le ht_dist (min_le_right _ _)
      have hne : t ≠ 0 := by simpa using ht_ne
      have hpos : 0 < t ^ 2 := sq_pos_of_ne_zero hne
      let u := t * z - t ^ 2 / 2
      have hdecomp : (Real.exp (t * z - t ^ 2 / 2) - 1 - t * z) / t ^ 2 - (z ^ 2 - 1) / 2 =
          (Real.exp u - 1 - u - u ^ 2 / 2) / t ^ 2 + (u ^ 2 - t ^ 2 * z ^ 2) / (2 * t ^ 2) := by
        dsimp [u]
        field_simp [hne]
        ring
      have hu_abs : |u| ≤ |t| * (|z| + 1) := by
        calc
          |t * z - t ^ 2 / 2| ≤ |t * z| + |t ^ 2 / 2| := abs_sub _ _
          _ = |t| * |z| + |t| * (|t| / 2) := by
            rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg t), abs_of_pos (two_pos : (0 : ℝ) < 2),
              ← sq_abs t, sq]
            ring
          _ ≤ |t| * |z| + |t| * 1 := by
            have ht_half : |t| / 2 ≤ 1 := by linarith
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ht_half (abs_nonneg t))
          _ = |t| * (|z| + 1) := by ring
      have hu_abs1 : |u| ≤ |z| + 1 := by
        calc
          |u| ≤ |t| * (|z| + 1) := hu_abs
          _ ≤ 1 * (|z| + 1) := mul_le_mul_of_nonneg_right ht_le (by positivity)
          _ = |z| + 1 := one_mul _
      have h1 : |Real.exp u - 1 - u - u ^ 2 / 2| / t ^ 2 ≤
          |t| * ((|z| + 1) ^ 3 * Real.exp (|z| + 1)) := by
        have hrem := abs_exp_taylor2_le u
        have hcube : |u| ^ 3 ≤ |t| * t ^ 2 * (|z| + 1) ^ 3 := by
          calc
            |u| ^ 3 ≤ (|t| * (|z| + 1)) ^ 3 := pow_le_pow_left₀ (abs_nonneg u) hu_abs 3
            _ = |t| * |t| ^ 2 * (|z| + 1) ^ 3 := by ring
            _ = |t| * t ^ 2 * (|z| + 1) ^ 3 := by rw [sq_abs]
        calc
          |Real.exp u - 1 - u - u ^ 2 / 2| / t ^ 2
              ≤ (|u| ^ 3 * Real.exp |u|) / t ^ 2 := div_le_div_of_nonneg_right hrem hpos.le
          _ ≤ (|t| * t ^ 2 * (|z| + 1) ^ 3 * Real.exp (|z| + 1)) / t ^ 2 := by
            gcongr
          _ = |t| * ((|z| + 1) ^ 3 * Real.exp (|z| + 1)) := by
            field_simp [hne]
      have h2 : |(u ^ 2 - t ^ 2 * z ^ 2) / (2 * t ^ 2)| ≤ |t| * (|z| / 2 + 1 / 8) := by
        have hrew2 : (u ^ 2 - t ^ 2 * z ^ 2) / (2 * t ^ 2) = -t * z / 2 + t ^ 2 / 8 := by
          dsimp [u]
          field_simp [hne]
          ring
        rw [hrew2]
        calc
          |-t * z / 2 + t ^ 2 / 8| ≤ |-t * z / 2| + |t ^ 2 / 8| := abs_add_le _ _
          _ = |t| * (|z| / 2) + |t| * (|t| / 8) := by
            rw [abs_div, neg_mul, abs_neg, abs_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2),
              abs_of_nonneg (sq_nonneg t), abs_of_pos (by norm_num : (0 : ℝ) < 8), ← sq_abs t, sq]
            ring
          _ ≤ |t| * (|z| / 2) + |t| * (1 / 8) := by
            gcongr
          _ = |t| * (|z| / 2 + 1 / 8) := by ring
      rw [Real.dist_eq, hdecomp]
      calc
        |(Real.exp u - 1 - u - u ^ 2 / 2) / t ^ 2 + (u ^ 2 - t ^ 2 * z ^ 2) / (2 * t ^ 2)|
            ≤ |(Real.exp u - 1 - u - u ^ 2 / 2) / t ^ 2| +
              |(u ^ 2 - t ^ 2 * z ^ 2) / (2 * t ^ 2)| := abs_add_le _ _
        _ = |Real.exp u - 1 - u - u ^ 2 / 2| / t ^ 2 +
            |(u ^ 2 - t ^ 2 * z ^ 2) / (2 * t ^ 2)| := by
          rw [abs_div, abs_of_pos hpos]
        _ ≤ |t| * ((|z| + 1) ^ 3 * Real.exp (|z| + 1)) + |t| * (|z| / 2 + 1 / 8) := add_le_add h1 h2
        _ = |t| * K := by dsimp [K]; ring
        _ < (ε / K) * K := mul_lt_mul_of_pos_right ht_lt hK_pos
        _ = ε := div_mul_cancel₀ ε hK_pos.ne'

private lemma part2_norm (M : ℝ) (hM : 0 < M) :
    OMA.S_mo_483919.IsNorm (fun p : ℝ × ℝ × ℝ => |p.1| + max |p.2.1| (M * |p.2.2|)) := by
  refine ⟨by fun_prop, fun p => by positivity, fun p => ⟨fun h => ?_, fun h => by simp [h]⟩,
    fun p q => ?_, fun a p => ?_⟩
  · have hx : |p.1| = 0 := by
      have h2 : 0 ≤ max |p.2.1| (M * |p.2.2|) := by positivity
      linarith [abs_nonneg p.1]
    have hyz : max |p.2.1| (M * |p.2.2|) = 0 := by linarith [abs_nonneg p.1]
    have hy : |p.2.1| = 0 := le_antisymm (le_trans (le_max_left _ _) hyz.le) (abs_nonneg _)
    have hz : M * |p.2.2| = 0 := le_antisymm (le_trans (le_max_right _ _) hyz.le) (by positivity)
    have hp1 : p.1 = 0 := abs_eq_zero.mp hx
    have hp21 : p.2.1 = 0 := abs_eq_zero.mp hy
    have hp22 : p.2.2 = 0 := abs_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hM.ne')
    ext <;> assumption
  · have hmax : max |p.2.1 + q.2.1| (M * |p.2.2 + q.2.2|) ≤
        max |p.2.1| (M * |p.2.2|) + max |q.2.1| (M * |q.2.2|) := by
      refine max_le ?_ ?_
      · exact (abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
      · calc
          M * |p.2.2 + q.2.2| ≤ M * (|p.2.2| + |q.2.2|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) hM.le
          _ = M * |p.2.2| + M * |q.2.2| := mul_add _ _ _
          _ ≤ max |p.2.1| (M * |p.2.2|) + max |q.2.1| (M * |q.2.2|) :=
            add_le_add (le_max_right _ _) (le_max_right _ _)
    show |p.1 + q.1| + max |p.2.1 + q.2.1| (M * |p.2.2 + q.2.2|) ≤
      (|p.1| + max |p.2.1| (M * |p.2.2|)) + (|q.1| + max |q.2.1| (M * |q.2.2|))
    linarith [abs_add_le p.1 q.1, hmax]
  · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul]
    rw [mul_add, mul_left_comm M |a| |p.2.2|, mul_max_of_nonneg _ _ (abs_nonneg a)]

private lemma part2_diff_abs_le (t y z : ℝ) (ht : 0 < t) (M : ℝ) :
    |max |y + t| (M * |z|) - max |y| (M * |z|)| ≤ t := by
  have h1 : max |y + t| (M * |z|) - max |y| (M * |z|) ≤ t := by
    refine sub_le_iff_le_add.mpr (max_le ?_ ?_)
    · exact (abs_add_le y t).trans (by linarith [abs_of_pos ht, le_max_left |y| (M * |z|)])
    · exact le_trans (le_max_right _ _) (le_add_of_nonneg_left ht.le)
  have h2 : max |y| (M * |z|) - max |y + t| (M * |z|) ≤ t := by
    refine sub_le_iff_le_add.mpr (max_le ?_ ?_)
    · have hsum : (y + t) + (-t) = y := by ring
      have hy0 := abs_add_le (y + t) (-t)
      rw [hsum, abs_neg, abs_of_pos ht] at hy0
      linarith [le_max_left |y + t| (M * |z|)]
    · exact le_trans (le_max_right _ _) (le_add_of_nonneg_left ht.le)
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma part2_pos_x (t : ℝ) (ht : 0 < t) :
    0 < ∫ x : ℝ, (|x + t| - |x|) ∂(gaussianReal 0 1) := by
  let γ := gaussianReal 0 1
  have hint1 : Integrable (fun x : ℝ => |x + t|) γ :=
    ((IsGaussian.integrable_fun_id (μ := γ)).add (integrable_const t)).norm
  have hint0 : Integrable (fun x : ℝ => |x|) γ := (IsGaussian.integrable_fun_id (μ := γ)).norm
  have hneg : ∫ x : ℝ, (|x + t| - |x|) ∂γ = ∫ x : ℝ, (|-x + t| - |x|) ∂γ := by
    calc
      ∫ x, (|x + t| - |x|) ∂γ = ∫ x, (|x + t| - |x|) ∂(Measure.map (fun x : ℝ => -x) γ) := by
        rw [gaussian_neg_map]
      _ = ∫ x, (|-x + t| - |-x|) ∂γ :=
        integral_map measurable_neg.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))
      _ = ∫ x, (|-x + t| - |x|) ∂γ := by simp [abs_neg]
  let h : ℝ → ℝ := fun x => (|x + t| + |-x + t| - 2 * |x|) / 2
  have havg : ∫ x, (|x + t| - |x|) ∂γ = ∫ x, h x ∂γ := by
    have hint_neg : Integrable (fun x : ℝ => |-x + t| - |x|) γ :=
      (((IsGaussian.integrable_fun_id (μ := γ)).neg).add (integrable_const t)).norm.sub hint0
    have hadd : ∫ x, (|x + t| - |x|) ∂γ + ∫ x, (|-x + t| - |x|) ∂γ =
        ∫ x, ((|x + t| - |x|) + (|-x + t| - |x|)) ∂γ :=
      (integral_add (hint1.sub hint0) hint_neg).symm
    have heq : (∫ x, (|x + t| - |x|) ∂γ + ∫ x, (|-x + t| - |x|) ∂γ) / 2 = ∫ x, h x ∂γ := by
      rw [hadd, ← integral_div]
      refine integral_congr_ae ?_
      filter_upwards with x
      dsimp [h]; ring
    linarith
  have hh_nonneg : ∀ x : ℝ, 0 ≤ h x := fun x => by
    have htri : 2 * |x| ≤ |x + t| + |-x + t| := by
      have heq : 2 * x = (x + t) + -(-x + t) := by ring
      have h2x : |2 * x| = 2 * |x| := by rw [abs_mul, abs_of_pos two_pos]
      calc
        2 * |x| = |2 * x| := h2x.symm
        _ = |(x + t) + -(-x + t)| := by rw [heq]
        _ ≤ |x + t| + |-(-x + t)| := abs_add_le _ _
        _ = |x + t| + |-x + t| := by rw [abs_neg]
    dsimp [h]; linarith
  have hh_int : Integrable h γ :=
    (((hint1.add (((IsGaussian.integrable_fun_id (μ := γ)).neg).add
      (integrable_const t)).norm).sub (hint0.const_mul 2)).div_const 2)
  have hIoo_pos : 0 < γ (Set.Ioo (-t / 2) (t / 2)) := by
    dsimp [γ]
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Ioo]
    have hm : Measurable (gaussianPDF 0 1) := by
      simp only [gaussianPDF_def]
      refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
      unfold gaussianPDFReal
      fun_prop
    rw [lintegral_pos_iff_support hm, Measure.restrict_apply' measurableSet_Ioo]
    have hvol : 0 < volume (Set.Ioo (-t / 2) (t / 2)) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    refine lt_of_lt_of_le hvol (measure_mono fun x hx => ⟨?_, hx⟩)
    simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le, gaussianPDF_def,
      gaussianPDFReal_def]
    positivity
  have hset_pos : 0 < ∫ x in Set.Ioo (-t / 2) (t / 2), h x ∂γ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hh_nonneg) hh_int.integrableOn]
    refine lt_of_lt_of_le hIoo_pos (measure_mono fun x hx => ⟨?_, hx⟩)
    simp only [Function.mem_support, ne_eq, h]
    have hx1 : 0 < x + t := by linarith [hx.1]
    have hx2 : 0 < -x + t := by linarith [hx.2]
    have hax : |x| < t / 2 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
    rw [abs_of_pos hx1, abs_of_pos hx2]
    linarith
  rw [havg]
  exact hset_pos.trans_le (setIntegral_le_integral hh_int (Eventually.of_forall hh_nonneg))

private lemma part2_tendsto_zero (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n : ℕ =>
      ∫ q : ℝ × ℝ, (max |q.1 + t| ((n : ℝ) * |q.2|) - max |q.1| ((n : ℝ) * |q.2|))
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)))
      atTop (𝓝 0) := by
  let γ := gaussianReal 0 1
  have hzero : ∀ᵐ q : ℝ × ℝ ∂(γ.prod γ), q.2 ≠ 0 := by
    rw [ae_iff]
    have heq : {q : ℝ × ℝ | ¬ q.2 ≠ 0} = Prod.snd ⁻¹' ({0} : Set ℝ) := by ext q; simp
    have hm : MeasurableSet {q : ℝ × ℝ | ¬ q.2 ≠ 0} := by
      rw [heq]
      exact (measurableSet_singleton (0 : ℝ)).preimage measurable_snd
    rw [Measure.prod_apply hm]
    have hs : γ {0} = 0 := @measure_singleton _ _ γ (nullSingletonClass_gaussianReal one_ne_zero) 0
    simp [hs]
  have hdct := tendsto_integral_filter_of_dominated_convergence
    (μ := γ.prod γ) (l := (atTop : Filter ℕ))
    (F := fun n (q : ℝ × ℝ) => max |q.1 + t| ((n : ℝ) * |q.2|) - max |q.1| ((n : ℝ) * |q.2|))
    (f := fun _ => (0 : ℝ)) (fun _ => t) ?_ ?_ (integrable_const t) ?_
  · simpa only [integral_zero] using hdct
  · filter_upwards with n
    exact (Continuous.aestronglyMeasurable (by fun_prop))
  · filter_upwards with n
    filter_upwards with ⟨y, z⟩
    rw [Real.norm_eq_abs]
    exact part2_diff_abs_le t y z ht (n : ℝ)
  · filter_upwards [hzero] with ⟨y, z⟩ hz
    obtain ⟨N, hN⟩ := exists_nat_ge ((|y| + t) / |z|)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
    have hzpos : 0 < |z| := abs_pos.mpr hz
    have hMz : |y| + t ≤ (n : ℝ) * |z| := by
      have : (|y| + t) / |z| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
      exact (div_le_iff₀ hzpos).mp this
    have hy1 : |y| ≤ (n : ℝ) * |z| := by linarith
    have hy2 : |y + t| ≤ (n : ℝ) * |z| := by
      exact (abs_add_le y t).trans (by linarith [abs_of_pos ht])
    rw [max_eq_right hy2, max_eq_right hy1, sub_self]

theorem solution_proof : type_of% @OMA.S_mo_483919.main := by
  refine ⟨fun E _ _ _ _ _ N hN => part1 N hN, fun t K ht hK => ?_⟩
  let γ := gaussianReal 0 1
  let μ := γ.prod (γ.prod γ)
  let c := ∫ x : ℝ, (|x + t| - |x|) ∂γ
  have hc_pos : 0 < c := part2_pos_x t ht
  have htend := part2_tendsto_zero t ht
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N₀, hN₀⟩ := htend (c / K) (div_pos hc_pos hK)
  let n : ℕ := max N₀ 1
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
  let N : (ℝ × ℝ × ℝ) → ℝ := fun p => |p.1| + max |p.2.1| ((n : ℝ) * |p.2.2|)
  have hN : OMA.S_mo_483919.IsNorm N := part2_norm (n : ℝ) hn_pos
  have hint_N : Integrable N μ := by
    have h1 : Integrable (fun p : ℝ × ℝ × ℝ => |p.1|) μ := by
      have hx : Integrable (fun x : ℝ => |x|) γ := (IsGaussian.integrable_fun_id (μ := γ)).norm
      simpa using prod_mul_integrable hx (integrable_const (1 : ℝ))
    have h2 : Integrable (fun p : ℝ × ℝ × ℝ => |p.2.1|) μ := by
      have hy : Integrable (fun q : ℝ × ℝ => |q.1|) (γ.prod γ) := by
        simpa using prod_mul_integrable
          ((IsGaussian.integrable_fun_id (μ := γ)).norm) (integrable_const (1 : ℝ))
      simpa using prod_mul_integrable (integrable_const (1 : ℝ)) hy
    have h3 : Integrable (fun p : ℝ × ℝ × ℝ => (n : ℝ) * |p.2.2|) μ := by
      have hz : Integrable (fun q : ℝ × ℝ => (n : ℝ) * |q.2|) (γ.prod γ) := by
        simpa using prod_mul_integrable (integrable_const (1 : ℝ))
          (((IsGaussian.integrable_fun_id (μ := γ)).norm).const_mul (n : ℝ))
      simpa using prod_mul_integrable (integrable_const (1 : ℝ)) hz
    have hmax : Integrable (fun p : ℝ × ℝ × ℝ => max |p.2.1| ((n : ℝ) * |p.2.2|)) μ := by
      refine (h2.add h3).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards with p
      rw [Real.norm_of_nonneg (by positivity)]
      exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (abs_nonneg _))
    exact h1.add hmax
  have hint_shift_x : Integrable (fun p : ℝ × ℝ × ℝ => N (p + (t, 0, 0))) μ := by
    refine (hint_N.add (integrable_const (N (t, 0, 0)))).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (hN.2.1 _)]
    exact hN.2.2.2.1 p (t, 0, 0)
  have hint_shift_y : Integrable (fun p : ℝ × ℝ × ℝ => N (p + (0, t, 0))) μ := by
    refine (hint_N.add (integrable_const (N (0, t, 0)))).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (hN.2.1 _)]
    exact hN.2.2.2.1 p (0, t, 0)
  have hinc_x : OMA.S_mo_483919.increment μ N (t, 0, 0) = c := by
    dsimp [OMA.S_mo_483919.increment]
    rw [← integral_sub hint_shift_x hint_N]
    have hsub : (fun p : ℝ × ℝ × ℝ => N (p + (t, 0, 0)) - N p) = fun p => |p.1 + t| - |p.1| := by
      ext p
      simp [N]
    rw [hsub]
    have hx_int : Integrable (fun p : ℝ × ℝ × ℝ => |p.1 + t| - |p.1|) μ := by
      refine (hint_shift_x.sub hint_N).congr (Eventually.of_forall fun p => ?_)
      simp [N]
    rw [integral_prod _ hx_int]
    simp [c]
  have hinc_y : OMA.S_mo_483919.increment μ N (0, t, 0) =
      ∫ q : ℝ × ℝ, (max |q.1 + t| ((n : ℝ) * |q.2|) - max |q.1| ((n : ℝ) * |q.2|)) ∂(γ.prod γ) := by
    dsimp [OMA.S_mo_483919.increment]
    rw [← integral_sub hint_shift_y hint_N]
    have hsub : (fun p : ℝ × ℝ × ℝ => N (p + (0, t, 0)) - N p) =
        fun p => max |p.2.1 + t| ((n : ℝ) * |p.2.2|) - max |p.2.1| ((n : ℝ) * |p.2.2|) := by
      ext p
      simp [N]
    rw [hsub]
    have hy_int : Integrable
        (fun p : ℝ × ℝ × ℝ => max |p.2.1 + t| ((n : ℝ) * |p.2.2|) - max |p.2.1| ((n : ℝ) * |p.2.2|)) μ := by
      refine (hint_shift_y.sub hint_N).congr (Eventually.of_forall fun p => ?_)
      simp [N]
    rw [integral_prod _ hy_int]
    simp
  have hinc_y_nonneg : 0 ≤ OMA.S_mo_483919.increment μ N (0, t, 0) := by
    rw [hinc_y]
    have hint_q : Integrable (fun q : ℝ × ℝ =>
        max |q.1 + t| ((n : ℝ) * |q.2|) - max |q.1| ((n : ℝ) * |q.2|)) (γ.prod γ) :=
      (Continuous.aestronglyMeasurable (by fun_prop)) |> fun hm =>
        (integrable_const t).mono' hm <| by
          filter_upwards with ⟨y, z⟩
          rw [Real.norm_eq_abs]
          exact part2_diff_abs_le t y z ht (n : ℝ)
    have hneg_q : ∫ q : ℝ × ℝ, (max |q.1 + t| ((n : ℝ) * |q.2|) - max |q.1| ((n : ℝ) * |q.2|)) ∂(γ.prod γ) =
        ∫ q : ℝ × ℝ, (max |-q.1 + t| ((n : ℝ) * |q.2|) - max |q.1| ((n : ℝ) * |q.2|)) ∂(γ.prod γ) := by
      have hmap : Measure.map (Prod.map (fun y : ℝ => -y) (id : ℝ → ℝ)) (γ.prod γ) = γ.prod γ := by
        rw [← Measure.map_prod_map γ γ measurable_neg measurable_id, gaussian_neg_map, Measure.map_id]
      calc
        ∫ q, (max |q.1 + t| ((n : ℝ) * |q.2|) - max |q.1| ((n : ℝ) * |q.2|)) ∂(γ.prod γ)
            = ∫ q, (max |q.1 + t| ((n : ℝ) * |q.2|) - max |q.1| ((n : ℝ) * |q.2|))
                ∂(Measure.map (Prod.map (fun y : ℝ => -y) id) (γ.prod γ)) := by rw [hmap]
        _ = ∫ q, (max |-q.1 + t| ((n : ℝ) * |q.2|) - max |-q.1| ((n : ℝ) * |q.2|)) ∂(γ.prod γ) :=
          integral_map (measurable_neg.prodMap measurable_id).aemeasurable
            (Continuous.aestronglyMeasurable (by fun_prop))
        _ = ∫ q, (max |-q.1 + t| ((n : ℝ) * |q.2|) - max |q.1| ((n : ℝ) * |q.2|)) ∂(γ.prod γ) := by
          simp [abs_neg]
    have hint_q_neg : Integrable (fun q : ℝ × ℝ =>
        max |-q.1 + t| ((n : ℝ) * |q.2|) - max |q.1| ((n : ℝ) * |q.2|)) (γ.prod γ) :=
      (Continuous.aestronglyMeasurable (by fun_prop)) |> fun hm =>
        (integrable_const t).mono' hm <| by
          filter_upwards with ⟨y, z⟩
          rw [Real.norm_eq_abs, ← abs_neg y]
          exact part2_diff_abs_le t (-y) z ht (n : ℝ)
    have hsum : 2 * ∫ q : ℝ × ℝ, (max |q.1 + t| ((n : ℝ) * |q.2|) - max |q.1| ((n : ℝ) * |q.2|)) ∂(γ.prod γ) =
        ∫ q : ℝ × ℝ,
          ((max |q.1 + t| ((n : ℝ) * |q.2|) - max |q.1| ((n : ℝ) * |q.2|)) +
           (max |-q.1 + t| ((n : ℝ) * |q.2|) - max |q.1| ((n : ℝ) * |q.2|))) ∂(γ.prod γ) := by
      rw [integral_add hint_q hint_q_neg]
      linarith
    have hpos_int : 0 ≤ ∫ q : ℝ × ℝ,
        ((max |q.1 + t| ((n : ℝ) * |q.2|) - max |q.1| ((n : ℝ) * |q.2|)) +
         (max |-q.1 + t| ((n : ℝ) * |q.2|) - max |q.1| ((n : ℝ) * |q.2|))) ∂(γ.prod γ) := by
      refine integral_nonneg fun ⟨y, z⟩ => ?_
      change 0 ≤ (max |y + t| ((n : ℝ) * |z|) - max |y| ((n : ℝ) * |z|)) +
        (max |-y + t| ((n : ℝ) * |z|) - max |y| ((n : ℝ) * |z|))
      have hy_tri : 2 * |y| ≤ |y + t| + |-y + t| := by
        have heq : 2 * y = (y + t) + -(-y + t) := by ring
        have h2y : |2 * y| = 2 * |y| := by rw [abs_mul, abs_of_pos two_pos]
        calc
          2 * |y| = |2 * y| := h2y.symm
          _ = |(y + t) + -(-y + t)| := by rw [heq]
          _ ≤ |y + t| + |-(-y + t)| := abs_add_le _ _
          _ = |y + t| + |-y + t| := by rw [abs_neg]
      have hmax_le : 2 * max |y| ((n : ℝ) * |z|) ≤
          max |y + t| ((n : ℝ) * |z|) + max |-y + t| ((n : ℝ) * |z|) := by
        rcases le_total |y| ((n : ℝ) * |z|) with hle | hle
        · rw [max_eq_right hle]
          linarith [le_max_right |y + t| ((n : ℝ) * |z|), le_max_right |-y + t| ((n : ℝ) * |z|)]
        · rw [max_eq_left hle]
          linarith [le_max_left |y + t| ((n : ℝ) * |z|), le_max_left |-y + t| ((n : ℝ) * |z|)]
      linarith
    linarith
  have hlt : K * OMA.S_mo_483919.increment μ N (0, t, 0) < OMA.S_mo_483919.increment μ N (t, 0, 0) := by
    have hbound := hN₀ n (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, ← hinc_y, abs_of_nonneg hinc_y_nonneg] at hbound
    rw [hinc_x]
    calc
      K * OMA.S_mo_483919.increment μ N (0, t, 0) < K * (c / K) :=
        mul_lt_mul_of_pos_left hbound hK
      _ = c := mul_div_cancel₀ c hK.ne'
  refine ⟨N, hN, ?_, ?_, ?_, hinc_y_nonneg, hlt⟩
  · simp [N, abs_of_pos ht]
  · simp [N, abs_of_pos ht, ht.le]
  · rw [hinc_x]; exact hc_pos

end OMA.P_mo_483919

theorem OMA.solution : type_of% @OMA.S_mo_483919.main :=
  OMA.P_mo_483919.solution_proof
