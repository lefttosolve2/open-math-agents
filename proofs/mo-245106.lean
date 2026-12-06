import OMAStatements.S_mo_245106
import Mathlib

/-!
# Disproof of MathOverflow 245106

We refute `OMA.S_mo_245106.main` by exhibiting a 1-dimensional Markov chain (`d = 1`) satisfying
every hypothesis while starting from an initial probability law `μ` with infinite mean radius:

* Transition kernel `K` is deterministic: `step x = x 0 + (x 0 + 1)⁻¹`.
  Its one-step support is a singleton (`{step x}`), its step length is `(x 0 + 1)⁻¹ ≤ 1`,
  and its radial drift is `(x 0 + 1)⁻¹ > 0`, which tends to `0` as `radius x → ∞`.
* Initial law `μ` places mass `1 / ((k + 1) * (k + 2))` on `x = k` for `k : ℕ`, which sums
  to `1` (`IsProbabilityMeasure μ`), yet `meanRadius μ = ⊤` because `∑ k / ((k + 1)(k + 2))`
  diverges by comparison with the harmonic series.
* Since `radius x ≤ radius (step x)`, monotonicity gives `meanRadius (lawAt K μ n) = ⊤` for
  all `n`, so `meanRadius (lawAt K μ n) / n = ⊤` for all `n ≥ 1` and cannot tend to `0`.
-/

namespace OMA.S_mo_245106_proof

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open OMA.S_mo_245106

private noncomputable def step (x : State 1) : State 1 :=
  fun _ => x 0 + (x 0 + 1)⁻¹

private lemma step_measurable : Measurable step := by
  rw [measurable_pi_iff]
  intro _
  have h0 : Measurable fun x : State 1 => x 0 := measurable_pi_apply 0
  exact h0.add (h0.add measurable_const).inv

private noncomputable def K : Kernel (State 1) (State 1) :=
  Kernel.deterministic step step_measurable

private lemma radius_one (x : State 1) : radius x = (x 0 : ℝ) := by
  simp [radius, Real.sqrt_sq (x 0).coe_nonneg]

private lemma radius_measurable : Measurable (radius : State 1 → ℝ) := by
  have h : (radius : State 1 → ℝ) = fun x => (x 0 : ℝ) := funext radius_one
  rw [h]
  exact measurable_coe_nnreal_real.comp (measurable_pi_apply 0)

private lemma stepDist_step (x : State 1) : stepDist x (step x) = ((x 0 : ℝ) + 1)⁻¹ := by
  simp only [stepDist, Fin.sum_univ_one, step, NNReal.coe_add, NNReal.coe_inv, NNReal.coe_one]
  ring_nf
  rw [Real.sqrt_sq (by positivity)]

private lemma radius_step (x : State 1) : radius (step x) = (x 0 : ℝ) + ((x 0 : ℝ) + 1)⁻¹ := by
  rw [radius_one]
  simp [step]

private lemma radius_le_step (x : State 1) : radius x ≤ radius (step x) := by
  rw [radius_one, radius_step]
  have h : 0 ≤ ((x 0 : ℝ) + 1)⁻¹ := by positivity
  linarith

private noncomputable def pReal (k : ℕ) : ℝ :=
  1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)

private lemma pReal_eq (k : ℕ) :
    pReal k = 1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
  unfold pReal
  push_cast
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

private lemma pReal_nonneg (k : ℕ) : 0 ≤ pReal k := by
  rw [pReal_eq]
  positivity

private lemma hasSum_pReal : HasSum pReal 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg pReal_nonneg]
  have hsum : ∀ N : ℕ, ∑ k ∈ Finset.range N, pReal k = 1 - 1 / ((N + 1 : ℕ) : ℝ) := by
    intro N
    unfold pReal
    have htele := Finset.sum_range_sub' (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) N
    have htwo : (1 : ℝ) + 1 = 2 := by norm_num
    push_cast
    simpa [one_div, add_assoc, htwo] using htele
  simp_rw [hsum]
  have hlim : Tendsto (fun N : ℕ => (1 : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  simpa using tendsto_const_nhds.sub hlim

private noncomputable def weightPMF : PMF ℕ :=
  ⟨fun k => ENNReal.ofReal (pReal k), by
    rw [ENNReal.hasSum_iff_tendsto_nat]
    have hsum : ∀ N : ℕ, (∑ k ∈ Finset.range N, ENNReal.ofReal (pReal k)) =
        ENNReal.ofReal (∑ k ∈ Finset.range N, pReal k) := by
      intro N
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => pReal_nonneg k)]
    simp_rw [hsum]
    have hreal : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, pReal k) atTop (𝓝 1) :=
      (hasSum_iff_tendsto_nat_of_nonneg pReal_nonneg 1).mp hasSum_pReal
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 1).comp hreal⟩

private noncomputable def pointOf (k : ℕ) : State 1 :=
  fun _ => (k : ℝ≥0)

private lemma pointOf_inj : Function.Injective pointOf := by
  intro j k h
  have h0 := congrFun h 0
  simp only [pointOf] at h0
  exact Nat.cast_injective h0

private noncomputable def initPMF : PMF (State 1) :=
  weightPMF.map pointOf

private noncomputable def initLaw : Measure (State 1) :=
  initPMF.toMeasure

private lemma meanRadius_le_bind (ν : Measure (State 1)) :
    meanRadius ν ≤ meanRadius (ν.bind K) := by
  have hf : Measurable fun x : State 1 => ENNReal.ofReal (radius x) :=
    ENNReal.measurable_ofReal.comp radius_measurable
  rw [meanRadius, meanRadius, Measure.lintegral_bind (Kernel.aemeasurable K) hf.aemeasurable]
  refine lintegral_mono fun x => ?_
  rw [K, Kernel.deterministic_apply, lintegral_dirac' _ hf]
  exact ENNReal.ofReal_le_ofReal (radius_le_step x)

private lemma meanRadius_le_lawAt (n : ℕ) :
    meanRadius initLaw ≤ meanRadius (lawAt K initLaw n) := by
  induction n with
  | zero => exact le_rfl
  | succ m ih => exact ih.trans (meanRadius_le_bind (lawAt K initLaw m))

private lemma harmonic_dyadic (m : ℕ) :
    (m : ℝ) / 2 ≤ ∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ m), (1 : ℝ) / (k : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (1 : ℕ) ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    have h2 : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
    rw [← Finset.sum_Ico_consecutive (fun k : ℕ => (1 : ℝ) / (k : ℝ)) h1 h2]
    have hblock : (1 : ℝ) / 2 ≤ ∑ k ∈ Finset.Ico ((2 : ℕ) ^ m) ((2 : ℕ) ^ (m + 1)), (1 : ℝ) / (k : ℝ) := by
      have hle : ∀ k ∈ Finset.Ico ((2 : ℕ) ^ m) ((2 : ℕ) ^ (m + 1)),
          (1 : ℝ) / (((2 : ℕ) ^ (m + 1) : ℕ) : ℝ) ≤ (1 : ℝ) / (k : ℝ) := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        have hkpos : (0 : ℝ) < (k : ℝ) := by
          have : 0 < k := lt_of_lt_of_le (by positivity) hk.1
          exact_mod_cast this
        exact one_div_le_one_div_of_le hkpos (by exact_mod_cast hk.2.le)
      calc (1 : ℝ) / 2
          = ((2 ^ m : ℕ) : ℝ) * ((1 : ℝ) / (((2 : ℕ) ^ (m + 1) : ℕ) : ℝ)) := by
            push_cast
            rw [pow_succ]
            have hpow : (2 : ℝ) ^ m ≠ 0 := by positivity
            field_simp
        _ = ∑ _ ∈ Finset.Ico ((2 : ℕ) ^ m) ((2 : ℕ) ^ (m + 1)),
              (1 : ℝ) / (((2 : ℕ) ^ (m + 1) : ℕ) : ℝ) := by
            rw [Finset.sum_const, Nat.card_Ico, show 2 ^ (m + 1) - 2 ^ m = 2 ^ m by
              rw [pow_succ]; omega, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.Ico ((2 : ℕ) ^ m) ((2 : ℕ) ^ (m + 1)), (1 : ℝ) / (k : ℝ) :=
            Finset.sum_le_sum hle
    push_cast
    linarith

private lemma meanRadius_initLaw : meanRadius initLaw = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun M hM => ?_
  obtain ⟨R, hMR⟩ : ∃ R : ℝ, M < ENNReal.ofReal R := by
    refine ⟨(M.toReal + 1), ?_⟩
    have hMne : M ≠ ⊤ := hM.ne
    conv_lhs => rw [← ENNReal.ofReal_toReal hMne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := M)])).mpr
      (by linarith)
  obtain ⟨m, hm⟩ := exists_nat_gt (12 * R)
  set N : ℕ := 2 ^ m
  have hN_harm : R < (1 / 6 : ℝ) * ∑ k ∈ Finset.range N, (1 : ℝ) / (k : ℝ) := by
    have hsub : ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / (k : ℝ) ≤
        ∑ k ∈ Finset.range N, (1 : ℝ) / (k : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro k hk
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
    have hd := harmonic_dyadic m
    linarith
  have hbound : ∑ k ∈ Finset.range N, (1 / 6 : ℝ) * ((1 : ℝ) / (k : ℝ)) ≤
      ∑ k ∈ Finset.range N, (k : ℝ) * pReal k := by
    refine Finset.sum_le_sum fun k _ => ?_
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk
      rw [pReal_eq]
      push_cast
      have hkpos : 0 < (k : ℝ) := by positivity
      calc (1 / 6 : ℝ) * ((1 : ℝ) / (k : ℝ))
          = 1 / (6 * (k : ℝ)) := by ring
        _ ≤ (k : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
        _ = (k : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by ring
  have hR_sum : R < ∑ k ∈ Finset.range N, (k : ℝ) * pReal k := by
    rw [← Finset.mul_sum] at hbound
    exact lt_of_lt_of_le hN_harm hbound
  have hsum_eq : ENNReal.ofReal (∑ k ∈ Finset.range N, (k : ℝ) * pReal k) =
      ∑ k ∈ Finset.range N, ENNReal.ofReal ((k : ℝ) * pReal k) :=
    ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (Nat.cast_nonneg k) (pReal_nonneg k))
  have hle_mean : ∑ k ∈ Finset.range N, ENNReal.ofReal ((k : ℝ) * pReal k) ≤ meanRadius initLaw := by
    let s : ℕ → Set (State 1) := fun k => {pointOf k}
    have hs_disj : (Finset.range N : Set ℕ).PairwiseDisjoint s := by
      intro i _ j _ hij
      exact Set.disjoint_singleton.mpr (pointOf_inj.ne hij)
    have hset : ∑ k ∈ Finset.range N, ∫⁻ x in s k, ENNReal.ofReal (radius x) ∂initLaw =
        ∫⁻ x in ⋃ k ∈ Finset.range N, s k, ENNReal.ofReal (radius x) ∂initLaw :=
      (lintegral_biUnion_finset hs_disj (fun k _ => MeasurableSet.singleton _) _).symm
    have hterm : ∀ k ∈ Finset.range N,
        ENNReal.ofReal ((k : ℝ) * pReal k) ≤
          ∫⁻ x in s k, ENNReal.ofReal (radius x) ∂initLaw := by
      intro k _
      have hmeas_k : initLaw {pointOf k} = ENNReal.ofReal (pReal k) := by
        rw [initLaw, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
        rw [initPMF, PMF.map_apply, tsum_eq_single k]
        · simp [weightPMF]
          rfl
        · intro j hj
          simp [pointOf_inj.ne hj.symm]
      have hconst : ∫⁻ _ in {pointOf k}, ENNReal.ofReal (radius (pointOf k)) ∂initLaw =
          ENNReal.ofReal (radius (pointOf k)) * initLaw {pointOf k} :=
        setLIntegral_const _ _
      have hle_sing : ∫⁻ _ in {pointOf k}, ENNReal.ofReal (radius (pointOf k)) ∂initLaw ≤
          ∫⁻ x in {pointOf k}, ENNReal.ofReal (radius x) ∂initLaw := by
        refine lintegral_mono_ae ((ae_restrict_mem (MeasurableSet.singleton _)).mono fun x hx => ?_)
        rw [Set.mem_singleton_iff] at hx
        rw [hx]
      have hpt : radius (pointOf k) = (k : ℝ) := by
        rw [radius_one]
        simp [pointOf]
      calc ENNReal.ofReal ((k : ℝ) * pReal k)
          = ENNReal.ofReal (k : ℝ) * ENNReal.ofReal (pReal k) :=
              ENNReal.ofReal_mul (Nat.cast_nonneg k)
        _ = ENNReal.ofReal (radius (pointOf k)) * initLaw {pointOf k} := by
              rw [hpt, hmeas_k]
        _ = ∫⁻ _ in {pointOf k}, ENNReal.ofReal (radius (pointOf k)) ∂initLaw := hconst.symm
        _ ≤ ∫⁻ x in {pointOf k}, ENNReal.ofReal (radius x) ∂initLaw := hle_sing
    calc ∑ k ∈ Finset.range N, ENNReal.ofReal ((k : ℝ) * pReal k)
        ≤ ∑ k ∈ Finset.range N, ∫⁻ x in s k, ENNReal.ofReal (radius x) ∂initLaw :=
          Finset.sum_le_sum hterm
      _ = ∫⁻ x in ⋃ k ∈ Finset.range N, s k, ENNReal.ofReal (radius x) ∂initLaw := hset
      _ ≤ ∫⁻ x, ENNReal.ofReal (radius x) ∂initLaw := setLIntegral_le_lintegral _ _
  calc M < ENNReal.ofReal R := hMR
    _ ≤ ENNReal.ofReal (∑ k ∈ Finset.range N, (k : ℝ) * pReal k) :=
        ENNReal.ofReal_le_ofReal hR_sum.le
    _ = ∑ k ∈ Finset.range N, ENNReal.ofReal ((k : ℝ) * pReal k) := hsum_eq
    _ ≤ meanRadius initLaw := hle_mean

private lemma drift_K_val (x : State 1) : drift K x = ((x 0 : ℝ) + 1)⁻¹ := by
  rw [drift, K, Kernel.deterministic_apply]
  have hae : (fun y : State 1 => radius y - radius x) =ᵐ[Measure.dirac (step x)]
      (fun _ => radius (step x) - radius x) := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {y : State 1 | ¬radius y - radius x = radius (step x) - radius x} ⊆
        ({step x}ᶜ : Set (State 1)) := by
      intro y hy hmem
      rw [Set.mem_singleton_iff] at hmem
      subst hmem
      exact hy rfl
    exact measure_mono_null hsub (by simp)
  rw [integral_congr_ae hae, integral_const]
  simp only [Measure.real_def, Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ,
    Set.indicator_of_mem, Pi.one_apply, ENNReal.toReal_one, one_smul]
  rw [radius_step, radius_one]
  ring

private lemma main_disproof : ¬ (type_of% @OMA.S_mo_245106.main) := by
  intro hmain
  have hK : IsMarkovKernel K := by unfold K; infer_instance
  have hμ : IsProbabilityMeasure initLaw := PMF.toMeasure.isProbabilityMeasure initPMF
  have hspec := hmain 1 K initLaw hK hμ
    (fun x => ⟨{step x}, by
      rw [K, Kernel.deterministic_apply, Measure.dirac_apply' _ (Finset.measurableSet _)]
      simp⟩)
    ⟨1, fun n => ae_of_all _ fun x => by
      rw [K, Kernel.deterministic_apply, ae_iff]
      have hsub : {y : State 1 | ¬stepDist x y ≤ 1} ⊆ ({step x}ᶜ : Set (State 1)) := by
        intro y hy hmem
        rw [Set.mem_singleton_iff] at hmem
        subst hmem
        apply hy
        rw [stepDist_step]
        exact inv_le_one_of_one_le₀ (by linarith [(x 0).coe_nonneg])
      exact measure_mono_null hsub (by simp [Measure.dirac_apply'])⟩
    (fun x => by
      rw [drift_K_val x]
      positivity)
    (fun ε hε => ⟨1 / ε, fun x hR => by
      rw [drift_K_val x]
      rw [radius_one] at hR
      have h1 : 1 / ε ≤ (x 0 : ℝ) + 1 := by linarith
      rw [← one_div]
      exact div_le_of_le_mul₀ (by positivity) hε.le (by
        calc 1 = ε * (1 / ε) := by field_simp
          _ ≤ ε * ((x 0 : ℝ) + 1) := mul_le_mul_of_nonneg_left h1 hε.le)⟩)
  have hev : ∀ᶠ n : ℕ in atTop, meanRadius (lawAt K initLaw n) / (n : ℝ≥0∞) < 1 :=
    hspec (Iio_mem_nhds (by norm_num))
  obtain ⟨n, hlt, hn1⟩ := (hev.and (eventually_ge_atTop 1)).exists
  have htop : meanRadius (lawAt K initLaw n) = ⊤ :=
    eq_top_iff.mpr (meanRadius_initLaw ▸ meanRadius_le_lawAt n)
  rw [htop, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n)] at hlt
  exact not_top_lt hlt

end OMA.S_mo_245106_proof

open OMA.S_mo_245106_proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_245106.main) := main_disproof
