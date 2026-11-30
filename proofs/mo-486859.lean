import OMAStatements.S_mo_486859

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ContDiff

namespace OMA.Mo486859

open OMA.S_mo_486859 (prox)

private def penalty (y : ℝ) : ℝ := y ^ 4 + y + 2

private lemma penalty_pos (y : ℝ) : 0 < penalty y := by
  unfold penalty
  nlinarith [sq_nonneg (y ^ 2 - 1), sq_nonneg (y + 1 / 4)]

private lemma penalty_smooth : ContDiff ℝ (⊤ : ℕ∞) penalty := by
  unfold penalty
  fun_prop

private lemma penalty_convex : ConvexOn ℝ Set.univ penalty := by
  have hp : ConvexOn ℝ Set.univ (fun y : ℝ => y ^ 4) :=
    (Even.strictConvexOn_pow (by norm_num : Even (4 : ℕ)) (by norm_num)).convexOn
  have hi : ConvexOn ℝ Set.univ (fun y : ℝ => y) := convexOn_id (convex_univ (𝕜 := ℝ))
  have hc : ConvexOn ℝ Set.univ (fun _ : ℝ => (2 : ℝ)) := convexOn_const _ convex_univ
  exact (hp.add hi).add hc

/-- The input for which the quadratic-penalized objective is stationary at `y`. -/
private def forward (v y : ℝ) : ℝ := y + v * (4 * y ^ 3 + 1)

private lemma forward_deriv (v y : ℝ) :
    HasDerivAt (forward v) (1 + v * (12 * y ^ 2)) y := by
  unfold forward
  convert (hasDerivAt_id' y).add
    ((((hasDerivAt_id' y).pow 3).const_mul 4).add_const 1 |>.const_mul v) using 1 <;>
    first | rfl | ring

private lemma forward_strictMono {v : ℝ} (hv : 0 < v) : StrictMono (forward v) := by
  apply strictMono_of_deriv_pos
  intro y
  rw [(forward_deriv v y).deriv]
  positivity

private lemma forward_surj {v : ℝ} (hv : 0 < v) : Function.Surjective (forward v) := by
  intro x
  let R := |x - v| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hcube : 0 ≤ v * R ^ 3 := by positivity
  have hlo : forward v (-R) ≤ x := by
    dsimp [forward, R] at hcube ⊢
    linarith only [hcube, neg_abs_le (x - v)]
  have hhi : x ≤ forward v R := by
    dsimp [forward, R] at hcube ⊢
    linarith only [hcube, le_abs_self (x - v)]
  have hcont : Continuous (forward v) := by
    unfold forward
    fun_prop
  obtain ⟨y, _, hy⟩ :=
    intermediate_value_Icc (show -R ≤ R by linarith) hcont.continuousOn ⟨hlo, hhi⟩
  exact ⟨y, hy⟩

private lemma prox_at_forward {v : ℝ} (hv : 0 < v) (y : ℝ) :
    prox v penalty (forward v y) = y := by
  let objective : ℝ → ℝ := fun t => penalty t + (t - forward v y) ^ 2 / (2 * v)
  have hdiff (t : ℝ) : objective t - objective y =
      (t - y) ^ 2 * ((t + y) ^ 2 + 2 * y ^ 2 + 1 / (2 * v)) := by
    dsimp [objective, penalty, forward]
    field_simp [ne_of_gt hv]
    ring
  have hfactor (t : ℝ) : 0 < (t + y) ^ 2 + 2 * y ^ 2 + 1 / (2 * v) := by
    positivity
  have hmin : IsMinOn objective Set.univ y := by
    rw [isMinOn_univ_iff]
    intro t
    exact sub_nonneg.mp ((hdiff t).trans_ge (mul_nonneg (sq_nonneg _) (hfactor t).le))
  have hchosen : IsMinOn objective Set.univ (prox v penalty (forward v y)) :=
    Classical.epsilon_spec ⟨y, hmin⟩
  by_contra hne
  have hlt : 0 < objective (prox v penalty (forward v y)) - objective y := by
    rw [hdiff]
    exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (hfactor _)
  exact (not_lt_of_ge (isMinOn_univ_iff.mp hchosen y)) (sub_pos.mp hlt)

private lemma forward_prox {v : ℝ} (hv : 0 < v) :
    Function.RightInverse (prox v penalty) (forward v) := by
  intro x
  obtain ⟨y, rfl⟩ := forward_surj hv x
  rw [prox_at_forward hv]

private lemma prox_continuous {v : ℝ} (hv : 0 < v) : Continuous (prox v penalty) := by
  let e := (forward_strictMono hv).orderIsoOfRightInverse (forward v)
    (prox v penalty) (forward_prox hv)
  exact e.symm.continuous

private lemma prox_deriv {v : ℝ} (hv : 0 < v) (x : ℝ) :
    deriv (prox v penalty) x = (1 + v * (12 * prox v penalty x ^ 2))⁻¹ := by
  have hn : (1 + v * (12 * prox v penalty x ^ 2)) ≠ 0 := by positivity
  exact ((forward_deriv v (prox v penalty x)).of_local_left_inverse
    (prox_continuous hv).continuousAt hn (Eventually.of_forall (forward_prox hv))).deriv

private lemma prox_deriv_continuous {v : ℝ} (hv : 0 < v) :
    Continuous (deriv (prox v penalty)) := by
  have heq : deriv (prox v penalty) =
      fun x => (1 + v * (12 * prox v penalty x ^ 2))⁻¹ := funext (prox_deriv hv)
  rw [heq]
  have hcont := prox_continuous hv
  apply Continuous.inv₀
  · fun_prop
  · intro x
    positivity

private lemma norm_prox_deriv_le {v : ℝ} (hv : 0 < v) (x : ℝ) :
    ‖deriv (prox v penalty) x‖ ≤ 1 := by
  rw [prox_deriv hv, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by
    have h : 0 ≤ v * (12 * prox v penalty x ^ 2) := by positivity
    linarith)

private lemma product_expectation {v : ℝ} (hv : 0 < v) (σ : ℝ) :
    (∫ p : ℝ × ℝ, deriv (prox v penalty) (p.1 + v * σ * p.2)
      ∂((Measure.dirac (6 : ℝ)).prod (gaussianReal 0 1))) =
    ∫ z : ℝ, deriv (prox v penalty) (6 + v * σ * z) ∂(gaussianReal 0 1) := by
  rw [Measure.dirac_prod]
  have hcont : Continuous (fun p : ℝ × ℝ => deriv (prox v penalty) (p.1 + v * σ * p.2)) :=
    (prox_deriv_continuous hv).comp (by fun_prop)
  exact integral_map_of_stronglyMeasurable measurable_prodMk_left hcont.stronglyMeasurable

private lemma expectation_tendsto {v : ℝ} (hv : 0 < v) :
    Tendsto (fun σ : ℝ => ∫ z : ℝ, deriv (prox v penalty) (6 + v * σ * z) ∂(gaussianReal 0 1))
      (𝓝[>] 0) (𝓝 (deriv (prox v penalty) 6)) := by
  have hlim : Tendsto
      (fun σ : ℝ => ∫ z : ℝ, deriv (prox v penalty) (6 + v * σ * z) ∂(gaussianReal 0 1))
      (𝓝 0) (𝓝 (∫ _ : ℝ, deriv (prox v penalty) 6 ∂(gaussianReal 0 1))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      ?_ ?_ (integrable_const _) ?_
    · refine Eventually.of_forall fun σ => ?_
      have hc : Continuous (fun z : ℝ => deriv (prox v penalty) (6 + v * σ * z)) :=
        (prox_deriv_continuous hv).comp (by fun_prop)
      exact hc.aestronglyMeasurable
    · exact Eventually.of_forall fun σ => Eventually.of_forall fun z => norm_prox_deriv_le hv _
    · refine Eventually.of_forall fun z => ?_
      have hc : Continuous (fun σ : ℝ => deriv (prox v penalty) (6 + v * σ * z)) :=
        (prox_deriv_continuous hv).comp (by fun_prop)
      simpa using hc.tendsto (0 : ℝ)
  simpa using hlim.mono_left nhdsWithin_le_nhds

end OMA.Mo486859

open OMA.Mo486859
open OMA.S_mo_486859 (prox)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486859.main) := by
  intro claim
  have hv₁ : (0 : ℝ) < 1 := by norm_num
  have hv₆ : (0 : ℝ) < 6 := by norm_num
  have horder : deriv (prox 6 penalty) 6 ≤ deriv (prox 1 penalty) 6 := by
    apply le_of_tendsto_of_tendsto (expectation_tendsto hv₆) (expectation_tendsto hv₁)
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hmono :=
      claim penalty penalty_pos penalty_smooth penalty_convex σ hσ (Measure.dirac (6 : ℝ))
    have hle := hmono (a := (1 : ℝ)) (b := (6 : ℝ)) hv₁ hv₆ (by norm_num)
    simpa only [product_expectation hv₁, product_expectation hv₆] using hle
  have hx₁ : prox 1 penalty 6 = 1 := by
    have h := prox_at_forward hv₁ 1
    norm_num [forward] at h
    exact h
  have hx₆ : prox 6 penalty 6 = 0 := by
    have h := prox_at_forward hv₆ 0
    norm_num [forward] at h
    exact h
  rw [prox_deriv hv₆, prox_deriv hv₁, hx₆, hx₁] at horder
  norm_num at horder
