import OMAStatements.S_mo_207228

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter
open scoped NNReal Topology
namespace OMA.S_mo_207228
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {F : Filtration ℝ≥0 m}

private def r (n : ℕ) : ℝ≥0 := 1 / (n + 1)
private theorem rp (n : ℕ) : 0 < r n := by unfold r; positivity
private theorem rt : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

private def Y (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) :=
  (r n : ℝ)⁻¹ * (B (t + r n ^ 2) ω - B t ω)

omit [IsProbabilityMeasure P] in
private theorem law (hb : IsBrownianReal B P) (t : ℝ≥0) (n : ℕ) :
    HasLaw (Y B t n) (gaussianReal 0 1) P := by
  have hd : nndist ((t + r n ^ 2 : ℝ≥0) : ℝ) (t : ℝ) = r n ^ 2 := by
    ext
    simp [abs_of_nonneg]
  have hl := hb.hasLaw_sub (t + r n ^ 2) t
  have hl' : HasLaw (B (t + r n ^ 2) - B t) (gaussianReal 0 (r n ^ 2)) P := by
    convert hl using 2
    exact hd.symm
  have hs : HasLaw (fun x : ℝ => (r n : ℝ)⁻¹ * x) (gaussianReal 0 1)
      (gaussianReal 0 (r n ^ 2)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    have hr : (r n : ℝ) ≠ 0 := by exact_mod_cast (rp n).ne'
    simp [hr]
  exact hs.comp hl'

omit [IsProbabilityMeasure P] in
private theorem noLimit (hb : IsBrownianReal B P) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ¬ Tendsto (fun n => Y B t n ω) atTop (𝓝 0) := by
  let S (k : ℕ) := {x : ℝ | |x| ≤ (r k : ℝ)}
  let G := gaussianReal 0 1
  have hrt : Tendsto (fun k => (r k : ℝ)) atTop (𝓝 0) := NNReal.tendsto_coe.mpr rt
  have hm (k) : MeasurableSet (S k) := measurableSet_le measurable_id.abs measurable_const
  have ha : Antitone S := by
    intro i j hij x hx
    change |x| ≤ (r j : ℝ) at hx
    change |x| ≤ (r i : ℝ)
    apply hx.trans
    unfold r
    gcongr
  have hz : G (⋂ k, S k) = 0 := by
    apply measure_mono_null _ (show G {0} = 0 from
      gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton 0))
    intro x hx
    exact abs_nonpos_iff.mp (ge_of_tendsto hrt (Eventually.of_forall (mem_iInter.mp hx)))
  rw [ae_iff]
  apply nonpos_iff_eq_zero.mp
  have ht := tendsto_measure_iInter_atTop (μ := G) (fun k => (hm k).nullMeasurableSet)
    ha ⟨0, measure_ne_top _ _⟩
  rw [hz] at ht
  apply ge_of_tendsto ht
  apply Eventually.of_forall
  intro k
  let A (n : ℕ) := {ω | ∀ j ≥ n, Y B t j ω ∈ S k}
  have hA : Monotone A := fun _ _ h _ hx j hj => hx j (h.trans hj)
  refine le_trans (measure_mono (t := ⋃ n, A n) ?_) ?_
  · intro ω hω
    have h : Tendsto (fun n => Y B t n ω) atTop (𝓝 0) := not_not.mp hω
    have hp : 0 < (r k : ℝ) := by exact_mod_cast rp k
    obtain ⟨n, hn⟩ := eventually_atTop.1 (h.abs.eventually (ge_mem_nhds (by simpa only [abs_zero] using hp)))
    exact mem_iUnion.mpr ⟨n, hn⟩
  rw [hA.measure_iUnion]
  refine iSup_le fun n => ?_
  exact (measure_mono (fun ω (h : ω ∈ A n) => h n le_rfl)).trans_eq
    ((law hb t n).measure_eq (p := fun x => x ∈ S k) (hm k))

omit [IsProbabilityMeasure P] in
private theorem fail (hb : IsBrownianReal B P) (c : ℝ) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ a : ℝ, ¬ Tendsto (fun h => quotient B c t h ω) (𝓝[>] 0) (𝓝 a) := by
  filter_upwards [noLimit hb t] with ω hω
  intro a ha
  apply hω
  have hsq : Tendsto (fun n => r n ^ 2) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using rt.pow 2, Eventually.of_forall fun n => pow_pos (rp n) 2⟩
  have hrt : Tendsto (fun k => (r k : ℝ)) atTop (𝓝 0) := NNReal.tendsto_coe.mpr rt
  have hh := hrt.mul ((ha.comp hsq).sub_const c)
  rw [zero_mul] at hh
  apply hh.congr
  intro n
  have hr : (r n : ℝ) ≠ 0 := by exact_mod_cast (rp n).ne'
  simp only [Function.comp_apply, quotient, X, Y, NNReal.coe_add, NNReal.coe_pow]
  field_simp
  ring

omit [IsProbabilityMeasure P] in
private theorem bound (hb : IsBrownianReal B P) (t : ℝ≥0) :
    ∫ ω, ‖B t ω‖ ∂P ≤ 1 + (t : ℝ) := by
  have hl := hb.hasLaw_eval t
  rw [show (fun ω => ‖B t ω‖) = (fun x : ℝ => ‖x‖) ∘ B t from rfl,
    hl.integral_comp (by fun_prop)]
  have hi : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 t) :=
    (memLp_two_iff_integrable_sq (f := id) (by fun_prop)).mp IsGaussian.memLp_two_id
  have he := variance_id_gaussianReal (μ := 0) (v := t)
  rw [variance_eq_integral (by fun_prop)] at he
  simp only [id_eq, integral_id_gaussianReal, sub_zero] at he
  have h1 : Integrable (fun x : ℝ => ‖x‖) (gaussianReal 0 t) :=
    (IsGaussian.memLp_two_id.integrable (by norm_num)).norm
  apply le_trans (integral_mono h1 ((integrable_const (1 : ℝ)).add hi) ?_)
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const (1 : ℝ)) hi, he]
    simp
  intro x
  simp only [Real.norm_eq_abs, Pi.add_apply]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

private theorem gammaInt : IntegrableOn (fun s : ℝ => Real.exp (-s) * s) (Ioi 0) := by
  simpa [show (2 : ℝ) - 1 = 1 by norm_num] using Real.GammaIntegral_convergent (s := 2) (by norm_num)

private theorem gammaVal : (∫ s : ℝ in Ioi 0, Real.exp (-s) * s) = 1 := by
  simpa [show (2 : ℝ) - 1 = 1 by norm_num] using (Real.Gamma_eq_integral (s := 2) (by norm_num)).symm.trans Real.Gamma_two

private def disc (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (z : Ω × ℝ) :=
  Real.exp (-z.2) * B (t + z.2.toNNReal) z.1

private theorem discInt (hb : IsBrownianReal B P) (hm : Martingale B F P)
    (hj : Measurable (Function.uncurry B)) (t : ℝ≥0) :
    Integrable (disc B t) (P.prod (volume.restrict (Ioi 0))) := by
  have hd : Measurable (disc B t) :=
    (measurable_snd.neg.exp).mul (hj.comp
      (show Measurable (fun z : Ω × ℝ => (t + z.2.toNNReal, z.1)) by fun_prop))
  rw [integrable_prod_iff' hd.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun s => (hm.integrable (t + s.toNNReal)).const_mul (Real.exp (-s)), ?_⟩
  have hi : Integrable (fun s : ℝ => Real.exp (-s)) (volume.restrict (Ioi 0)) :=
    integrableOn_exp_neg_Ioi 0
  apply ((hi.mul_const (1 + (t : ℝ))).add gammaInt).mono'
    (hd.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [disc, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), integral_const_mul,
    Pi.add_apply]
  have h := mul_le_mul_of_nonneg_left (bound hb (t + s.toNNReal)) (Real.exp_pos (-s)).le
  rw [NNReal.coe_add, Real.coe_toNNReal s (show 0 ≤ s from le_of_lt hs)] at h
  simpa only [Real.norm_eq_abs, ← mul_add, add_assoc] using h

private theorem value (hb : IsBrownianReal B P) (hm : Martingale B F P)
    (hj : Measurable (Function.uncurry B)) (c : ℝ) (t : ℝ≥0) :
    Integrable (payoff B c t) P ∧ P[payoff B c t | F t] =ᵐ[P] X B c t := by
  let V := fun ω => ∫ s : ℝ in Ioi 0, disc B t (ω,s)
  have hi := discInt hb hm hj t
  have hv : Integrable V P := hi.integral_prod_left
  have he : B t =ᵐ[P] P[V | F t] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq (F.le t) hv
      (fun _ _ _ => (hm.integrable t).integrableOn) _ (hm.stronglyAdapted t).aestronglyMeasurable
    intro A hA _
    have ha : Integrable (disc B t) ((P.restrict A).prod (volume.restrict (Ioi 0))) :=
      hi.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
    unfold V
    rw [integral_integral_swap (f := fun ω s => disc B t (ω,s)) ha]
    calc
      _ = ∫ s : ℝ in Ioi 0, Real.exp (-s) * (∫ ω in A, B t ω ∂P) := by
        rw [integral_mul_const, integral_exp_neg_Ioi]; simp
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with s
        simp only [disc, integral_const_mul]
        rw [hm.setIntegral_eq (le_add_of_nonneg_right (show 0 ≤ s.toNNReal by positivity)) hA]
  let K := fun _ : Ω => c * (t : ℝ)
  have hk : Integrable K P := integrable_const _
  have hp : payoff B c t =ᵐ[P] V + K := by
    filter_upwards [hi.prod_right_ae] with ω hω
    have hi0 : Integrable (fun s : ℝ => Real.exp (-s)) (volume.restrict (Ioi 0)) :=
      integrableOn_exp_neg_Ioi 0
    have hi1 : Integrable (fun s : ℝ => Real.exp (-s) * s) (volume.restrict (Ioi 0)) := gammaInt
    calc
      _ = ∫ s : ℝ in Ioi 0, disc B t (ω,s) +
          (Real.exp (-s) * (c * (t : ℝ) - c) + Real.exp (-s) * s * c) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        simp only [X, disc, NNReal.coe_add, Real.coe_toNNReal s (show 0 ≤ s from le_of_lt hs)]
        ring
      _ = _ := by
        have hsum : Integrable (fun s : ℝ => Real.exp (-s) * (c * (t : ℝ) - c) +
            Real.exp (-s) * s * c) (volume.restrict (Ioi 0)) :=
          (hi0.mul_const (c * (t : ℝ) - c)).add (hi1.mul_const c)
        rw [integral_add hω hsum,
          integral_add (hi0.mul_const (c * (t : ℝ) - c)) (hi1.mul_const c), integral_mul_const,
          integral_mul_const, gammaVal, integral_exp_neg_Ioi]
        simp only [Pi.add_apply, K, V, neg_zero, Real.exp_zero]
        ring
  refine ⟨(hv.add hk).congr hp.symm, (condExp_congr_ae hp).trans ?_⟩
  apply (condExp_add hv hk (F t)).trans
  unfold K
  rw [condExp_const (F.le t)]
  filter_upwards [he] with ω hω
  exact congrArg (· + c * (t : ℝ)) hω.symm

private theorem drift (hm : Martingale B F P) (c : ℝ) (t h : ℝ≥0) (hh : 0 < h) :
    P[quotient B c t h | F t] =ᵐ[P] fun _ => c := by
  have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  have he : quotient B c t h =
      (h : ℝ)⁻¹ • (B (t+h) - B t) + (fun _ => c) := by
    funext ω
    simp only [quotient, X, NNReal.coe_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    field_simp
    ring
  rw [he]
  have hi := (hm.integrable (t+h)).sub (hm.integrable t)
  apply (condExp_add (hi.smul (h : ℝ)⁻¹) (integrable_const c) (F t)).trans
  rw [condExp_const (F.le t)]
  filter_upwards [condExp_smul (μ := P) (h : ℝ)⁻¹ (B (t+h) - B t) (F t),
    condExp_sub (hm.integrable (t+h)) (hm.integrable t) (F t),
    hm.condExp_ae_eq (show t ≤ t+h by simp), hm.condExp_ae_eq (le_refl t)] with ω h1 h2 h3 h4
  simp only [Pi.add_apply, h1, Pi.smul_apply, h2, Pi.sub_apply, h3, h4, sub_self, smul_zero, zero_add]

end OMA.S_mo_207228

open OMA.S_mo_207228

theorem OMA.solution : type_of% @OMA.S_mo_207228.main := by
  intro Ω m P inst B hb c t
  refine ⟨?_, fail hb c t, ?_⟩
  · intro h n p h0 hn ω
    simpa [h0, hn] using Finset.sum_range_sub (fun i => X B c (p i) ω) n
  · intro F hm hj
    obtain ⟨hi, he⟩ := value hb hm hj c t
    exact ⟨hi, he, drift hm c t⟩
