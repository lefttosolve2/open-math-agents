import OMAStatements.S_mo_384371

namespace HyperbolicEntropyProof

open OMA.S_mo_384371 MeasureTheory Real InformationTheory

private theorem qpos {v : ℝ} (hv : 0 < v) (z : ℂ) : 0 < density v z := by
  unfold density
  positivity

private theorem spatial_bound (z : ℂ) : ‖spatial z‖ ≤ 1+cost z := by
  rw [spatial,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply (sq_le_sq₀ (by positivity) (by unfold cost; positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  dsimp [cost]
  nlinarith

private theorem feasible {v : ℝ} (hv : 0 < v) : Feasible v (density v) := by
  let b := (2*v)⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  let e := fun z : ℂ => Real.exp (-b*‖z‖^2)
  have hh (s : ℝ) (hs : -2 < s) := Complex.integral_rpow_mul_exp_neg_mul_rpow
    (p := 2) (q := s) (by norm_num) hs hb
  have h0 : (∫ z, e z) = Real.pi * (2*v) := by
    have h := hh 0 (by norm_num)
    norm_num [Real.rpow_two,b,e] at h ⊢
    convert h using 1
    norm_num [Real.rpow_neg_one,inv_pow,mul_inv_rev]
  have h2 : (∫ z : ℂ, ‖z‖^2 * e z) = Real.pi * (2*v)^2 := by
    have h := hh 2 (by norm_num)
    norm_num [Real.rpow_two,b,e,Real.Gamma_add_one] at h ⊢
    convert h using 1
    norm_num [Real.rpow_neg_one,inv_pow,mul_inv_rev]
    ring_nf
    simp
  have heq (z : ℂ) : density v z = (2*Real.pi*v)⁻¹ * e z := by
    simp only [density,e,b,cost,div_eq_mul_inv,mul_inv_rev]
    rw [mul_comm (Real.exp _)]
    congr 2
    ring
  have hec (z : ℂ) : cost z * density v z = ((2*Real.pi*v)⁻¹ / 2) * (‖z‖^2*e z) := by
    rw [heq,cost]; ring
  have hnorm : (∫ z, density v z) = 1 := by
    simp_rw [heq,integral_const_mul,h0]
    field_simp
  have hmean : (∫ z, cost z * density v z) = v := by
    simp_rw [hec,integral_const_mul,h2]
    field_simp
  have hI : Integrable (density v) := by
    by_contra h
    rw [integral_undef h] at hnorm
    norm_num at hnorm
  have hc : Integrable (fun z => cost z * density v z) := by
    by_contra h
    rw [integral_undef h] at hmean
    linarith
  have hsp : Integrable (fun z => density v z • spatial z) := by
    refine (hI.add hc).mono' (by unfold density cost spatial; fun_prop) ?_
    filter_upwards with z
    rw [norm_smul,Real.norm_of_nonneg (qpos hv z).le]
    change _ ≤ density v z + cost z*density v z
    nlinarith [mul_le_mul_of_nonneg_left (spatial_bound z) (qpos hv z).le]
  refine ⟨Filter.Eventually.of_forall (fun z => (qpos hv z).le),hI,hnorm,hc,hmean,hsp,?_⟩
  have hz := integral_neg_eq_self (μ := (volume : Measure ℂ))
    (fun z => density v z • spatial z)
  have hn (z : ℂ) : density v (-z) • spatial (-z) = -(density v z • spatial z) := by
    simp [density,spatial,cost]
  simp_rw [hn,integral_neg] at hz
  linear_combination (-1/2 : ℂ) * hz

private theorem cross {v : ℝ} (hv : 0 < v) {f : ℂ → ℝ} (hf : Feasible v f) :
    Integrable (fun z => f z * Real.log (density v z)) ∧
    (∫ z, f z * Real.log (density v z)) = -(1+Real.log (2*Real.pi*v)) := by
  obtain ⟨_,hi,hm,hci,hcm,-⟩ := hf
  have h (z : ℂ) : f z * Real.log (density v z) =
      (-v⁻¹)*(cost z*f z) + (-Real.log (2*Real.pi*v))*f z := by
    rw [density,Real.log_div (Real.exp_ne_zero _) (by positivity),Real.log_exp]
    ring
  simp_rw [h]
  have h1 := hci.const_mul (-v⁻¹)
  have h2 := hi.const_mul (-Real.log (2*Real.pi*v))
  refine ⟨h1.add h2,?_⟩
  rw [integral_add h1 h2,integral_const_mul,integral_const_mul,hcm,hm]
  field_simp
  ring

private theorem gap_eq {x y : ℝ} (hy : 0 < y) :
    x*Real.log x - (x*Real.log y + x-y) = y * klFun (x/y) := by
  by_cases hx : x = 0
  · simp [hx,klFun]
  · rw [klFun_apply,Real.log_div hx hy.ne']
    field_simp
    ring

end HyperbolicEntropyProof

open OMA.S_mo_384371 HyperbolicEntropyProof MeasureTheory Real InformationTheory

theorem OMA.solution : type_of% @OMA.S_mo_384371.main := by
  intro v hv
  classical
  let q := density v
  let M := 1+Real.log (2*Real.pi*v)
  have hq : Feasible v q := feasible hv
  have ⟨hqi,hqe⟩ := cross hv hq
  have hEnt : entropy q = (M : WithBot ℝ) := by
    rw [entropy,if_pos hqi,hqe,neg_neg]
  refine ⟨hq,hEnt,?_⟩
  intro f hf
  have ⟨hci,hce⟩ := cross hv hf
  obtain ⟨hfpos,hfi,hfm,-⟩ := hf
  let g := fun z => f z * Real.log (f z)
  let l := fun z => f z * Real.log (q z) + f z - q z
  have hli : Integrable l := (hci.add hfi).sub hq.2.1
  have hlm : (∫ z, l z) = -M := by
    calc
      _ = (∫ z, f z * Real.log (q z) + f z) - ∫ z, q z := integral_sub (hci.add hfi) hq.2.1
      _ = -M := by
        change Integrable (fun z => f z * Real.log (q z)) at hci
        change (∫ z, f z * Real.log (q z)) = -M at hce
        rw [integral_add hci hfi,hce,hfm,hq.2.2.1]
        ring
  have hgap : ∀ᵐ z, 0 ≤ g z - l z ∧ (g z - l z = 0 ↔ f z = q z) := by
    filter_upwards [hfpos] with z hz
    change 0 ≤ f z * _ - _ ∧ _
    have hep := gap_eq (x := f z) (qpos hv z)
    change g z - l z = q z * klFun (f z / q z) at hep
    rw [hep]
    have hp := klFun_nonneg (div_nonneg hz (qpos hv z).le)
    exact ⟨mul_nonneg (qpos hv z).le hp,by
      rw [mul_eq_zero,or_iff_right (qpos hv z).ne',klFun_eq_zero_iff (div_nonneg hz (qpos hv z).le),
        div_eq_iff (qpos hv z).ne',one_mul]⟩
  have hgmeas : AEStronglyMeasurable g := hfi.aestronglyMeasurable.mul
    (Real.measurable_log.comp_aemeasurable hfi.aemeasurable).aestronglyMeasurable
  have hneg : Integrable (fun z => max (-g z) 0) := by
    refine hli.abs.mono' ((hgmeas.aemeasurable.neg.max aemeasurable_const).aestronglyMeasurable) ?_
    filter_upwards [hgap] with z hz
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [neg_abs_le (l z), hz.1]) (abs_nonneg _)
  refine ⟨hneg,?_⟩
  have hcong (h : f =ᵐ[volume] q) : g =ᵐ[volume] fun z => q z*Real.log (q z) :=
    h.mono fun z he => by simp [g,he]
  rw [hEnt]
  by_cases hgi : Integrable g
  · have hgm := integral_nonneg_of_ae (hgap.mono fun z hz => hz.1)
    change 0 ≤ ∫ z, g z - l z at hgm
    rw [integral_sub hgi hli,hlm] at hgm
    rw [entropy,if_pos hgi]
    change ((-(∫ z, g z) : ℝ) : WithBot ℝ) ≤ (M : WithBot ℝ) ∧ _
    refine ⟨WithBot.coe_le_coe.mpr (by linarith),?_⟩
    rw [WithBot.coe_inj]
    constructor
    · intro he
      change -(∫ z, g z) = M at he
      have hz : ∫ z, g z-l z = 0 := by rw [integral_sub hgi hli,hlm]; linarith
      have ha := (integral_eq_zero_iff_of_nonneg_ae (hgap.mono fun z h => h.1) (hgi.sub hli)).mp hz
      filter_upwards [ha,hgap] with z h hg
      exact hg.2.mp h
    · intro h
      change -(∫ z, g z) = M
      rw [integral_congr_ae (hcong h),hqe,neg_neg]
  · rw [entropy,if_neg hgi]
    refine ⟨bot_le,iff_of_false WithBot.bot_ne_coe ?_⟩
    exact fun h => hgi ((integrable_congr (hcong h)).mpr hqi)

