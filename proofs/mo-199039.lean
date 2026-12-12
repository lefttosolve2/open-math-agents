import OMAStatements.S_mo_199039
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter MeasureTheory ProbabilityTheory OMA.S_mo_199039
open scoped Topology RealInnerProductSpace

variable {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E →ₗ[ℝ] ℝ} {e : ℕ → E}

private theorem cosAvg {n : ℕ} (t : GaussSpace n) :
    (∫ v, Real.cos ⟪v,t⟫ ∂stdGaussian (GaussSpace n)) = Real.exp (-(‖t‖^2)/2) := by
  have hi : Integrable (fun v : GaussSpace n => Complex.exp (⟪v,t⟫ * Complex.I))
      (stdGaussian (GaussSpace n)) := by
    refine (integrable_const (1:ℝ)).mono' (by fun_prop) (ae_of_all _ fun v => ?_)
    exact (Complex.norm_exp_ofReal_mul_I _).le
  have he := integral_re hi
  change (∫ v : GaussSpace n, (Complex.exp (⟪v,t⟫ * Complex.I)).re
    ∂stdGaussian (GaussSpace n)) = (charFun (stdGaussian (GaussSpace n)) t).re at he
  rw [charFun_stdGaussian] at he
  simpa only [Complex.exp_ofReal_mul_I_re, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.exp_ofReal_re] using he

private noncomputable def S (X : Ω → E →ₗ[ℝ] ℝ) (e : ℕ → E) (n : ℕ) (ω : Ω) :=
  ∑ i ∈ Finset.range n, (X ω (e i))^2

private theorem average (n : ℕ) (x : E →ₗ[ℝ] ℝ) (e : ℕ → E) (a : ℝ) :
    (∫ v : GaussSpace n, Real.cos (x (a • probe e v)) ∂stdGaussian (GaussSpace n)) =
      Real.exp (-(a^2/2) * ∑ i ∈ Finset.range n, (x (e i))^2) := by
  let t : GaussSpace n := WithLp.toLp 2 (fun i : Fin n => a * x (e i))
  have eq (v : GaussSpace n) : x (a • probe e v) = ⟪v,t⟫ := by
    simp only [probe, map_smul, map_sum, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Pi.star_apply, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change a * (v i * x (e i)) = a * x (e i) * v i
    ring
  simp_rw [eq]
  rw [cosAvg, EuclideanSpace.real_norm_sq_eq, ← Fin.sum_univ_eq_sum_range]
  have ht (i : Fin n) : t i = a * x (e i) := rfl
  simp only [ht, mul_pow, ← Finset.mul_sum]
  congr 1
  ring

private theorem characteristicBound (hX : ∀ f, Measurable (fun ω => X ω f))
    (hc : ContinuousAt (fun f => ∫ ω, Real.cos (X ω f) ∂P) 0)
    (ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧ ∀ f : E,
      1 - (∫ ω, Real.cos (X ω f) ∂P) ≤ ε + K * ‖f‖^2 := by
  obtain ⟨δ,hd,h⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨2/δ^2, by positivity, ?_⟩
  intro f
  rcases lt_or_ge ‖f‖ δ with hf|hf
  · have hs := h (show dist f 0 < δ by simpa)
    simp only [map_zero, Real.cos_zero, integral_const, probReal_univ, one_smul,
      Real.dist_eq] at hs
    exact (by linarith [(abs_lt.mp hs).1] :
      1 - (∫ ω, Real.cos (X ω f) ∂P) ≤ ε).trans (le_add_of_nonneg_right (by positivity))
  · have hi : Integrable (fun ω => Real.cos (X ω f)) P :=
      (integrable_const (1:ℝ)).mono' (hX f).cos.aestronglyMeasurable
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have hlow : (-1:ℝ) ≤ ∫ ω, Real.cos (X ω f) ∂P := by
      simpa using integral_mono (integrable_const (-1:ℝ)) hi (fun ω => Real.neg_one_le_cos _)
    have : 2 ≤ 2 / δ^2 * ‖f‖^2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    linarith

private theorem expectation (hX : ∀ f, Measurable (fun ω => X ω f))
    (ε K a C : ℝ) (hK : 0 < K) (ha : K * a^2 * C ≤ ε)
    (hk : ∀ f : E, 1 - (∫ ω, Real.cos (X ω f) ∂P) ≤ ε + K * ‖f‖^2) (n : ℕ)
    (hi : Integrable (fun v : GaussSpace n => ‖probe e v‖^2) (stdGaussian (GaussSpace n)))
    (hb : (∫ v : GaussSpace n, ‖probe e v‖^2 ∂stdGaussian (GaussSpace n)) ≤ C) :
    (∫ ω, (1 - Real.exp (-(a^2/2) * S X e n ω)) ∂P) ≤ 2*ε := by
  let G := stdGaussian (GaussSpace n)
  let F := fun (v : GaussSpace n) (ω : Ω) => Real.cos (X ω (a • probe e v))
  have hm : Measurable (Function.uncurry F) := by
    simp only [F, probe, map_smul, map_sum, smul_eq_mul]
    apply Measurable.cos
    apply Measurable.const_mul
    apply Finset.measurable_fun_sum
    intro i _
    exact (by fun_prop : Measurable fun p : GaussSpace n × Ω => p.1 i).mul
      ((hX (e i)).comp measurable_snd)
  have hf : Integrable (Function.uncurry F) (G.prod P) :=
    (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have eq (ω : Ω) : Real.exp (-(a^2/2) * S X e n ω) = ∫ v, F v ω ∂G :=
    (average n (X ω) e a).symm
  have hiR : Integrable (fun ω => ∫ v, F v ω ∂G) P := hf.integral_prod_right
  have hiL : Integrable (fun v => ∫ ω, F v ω ∂P) G := hf.integral_prod_left
  simp_rw [eq]
  rw [integral_sub (integrable_const (1:ℝ)) hiR, ← integral_integral_swap (f := F) hf]
  have h : (∫ v, (1 - ∫ ω, F v ω ∂P) ∂G) ≤
      ∫ v, ε + K * a^2 * ‖probe e v‖^2 ∂G := by
    apply integral_mono ((integrable_const (1:ℝ)).sub hiL)
      ((integrable_const _).add (hi.const_mul _))
    intro v
    have := hk (a • probe e v)
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_assoc] at this
    exact this
  rw [integral_sub (integrable_const (1:ℝ)) hiL,
    integral_add (integrable_const ε) (hi.const_mul (K*a^2)), integral_const_mul] at h
  simp only [G, integral_const, probReal_univ, one_smul] at h ⊢
  linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ K * a^2 by positivity)]

theorem OMA.solution : type_of% @OMA.S_mo_199039.main := by
  intro Ω E _ _ _ P _ X e C hX hc hi hb
  let bad := {ω | ¬ Summable (fun i => (X ω (e i))^2)}
  rw [ae_iff]
  apply (measureReal_eq_zero_iff (μ := P) (s := bad)).mp
  refine le_antisymm ?_ measureReal_nonneg
  by_contra! h
  let ε := P.real bad / 4
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨K,hK,hk⟩ := characteristicBound hX hc ε he
  have ht : Tendsto (fun t : ℝ => K*t^2*C) (𝓝[>] 0) (𝓝 0) := by
    have H : Continuous (fun t : ℝ => K*t^2*C) := by fun_prop
    simpa using (H.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  obtain ⟨a,ha,ha'⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioi (0:ℝ) from self_mem_nhdsWithin).and (ht.eventually (gt_mem_nhds he))).exists
  have hap : 0 < a := ha
  let f := fun (n : ℕ) (ω : Ω) => 1 - Real.exp (-(a^2/2) * S X e n ω)
  have fm (n : ℕ) : Measurable (f n) := by
    unfold f S
    exact measurable_const.sub (measurable_const.mul
      (Finset.measurable_fun_sum _ fun i _ => (hX (e i)).pow_const _)).exp
  have fpos (n : ℕ) (ω : Ω) : 0 ≤ f n ω := by
    apply sub_nonneg.mpr
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have fbound (n : ℕ) (ω : Ω) : ‖f n ω‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (fpos n ω)]
    exact sub_le_self _ (Real.exp_pos _).le
  have lim : Tendsto (fun n => ∫ ω in bad, f n ω ∂P) atTop (𝓝 (P.real bad)) := by
    have hl : Tendsto (fun n => ∫ ω in bad, f n ω ∂P) atTop
        (𝓝 (∫ _ω in bad, (1 : ℝ) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun n => (fm n).aestronglyMeasurable) (integrable_const _)
        (fun n => ae_of_all _ (fbound n)) ?_
      have bm : MeasurableSet bad := by
        have me (n : ℕ) : Measurable (S X e n) :=
          Finset.measurable_fun_sum _ fun i _ => (hX (e i)).pow_const _
        simpa [bad, S, not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ => sq_nonneg _)]
          using (measurableSet_tendsto (l := atTop) (atTop : Filter ℝ) me)
      filter_upwards [ae_restrict_mem bm] with ω hw
      have hh := (not_summable_iff_tendsto_nat_atTop_of_nonneg
        (fun i => sq_nonneg (X ω (e i)))).mp hw
      have hneg : -(a^2/2) < 0 := neg_neg_of_pos (by positivity)
      have := Real.tendsto_exp_atBot.comp (hh.const_mul_atTop_of_neg hneg)
      simpa only [sub_zero, f, S, Function.comp_apply] using (tendsto_const_nhds (x := (1:ℝ))).sub this
    simpa using hl
  have upper (n : ℕ) : (∫ ω in bad, f n ω ∂P) ≤ 2 * ε := by
    have fi : Integrable (f n) P :=
      (integrable_const (1:ℝ)).mono' (fm n).aestronglyMeasurable (ae_of_all _ (fbound n))
    exact (integral_mono_measure Measure.restrict_le_self (ae_of_all _ (fpos n)) fi).trans
      (expectation hX ε K a C hK ha'.le hk n (hi n) (hb n))
  have hv := le_of_tendsto lim (Eventually.of_forall upper)
  unfold ε at hv
  linarith
