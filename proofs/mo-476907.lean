import OMAStatements.S_mo_476907
open MeasureTheory Set Filter
open scoped ENNReal Topology

open OMA.S_mo_476907

private noncomputable def q0 (s : ℝ) : ℝ := (s-s⁻¹)/2
private noncomputable def q1 (s : ℝ) : ℝ := (1+(s⁻¹)^2)/2

private theorem q2 {s : ℝ} (hs : 1 < s) : s⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ hs

private theorem q3 {s : ℝ} (hs : 1 < s) : 0 < q0 s := by
  unfold q0
  linarith [q2 hs]

private theorem q4 {s : ℝ} (hs : 1 < s) : q1 s ≤ 1 := by
  have h0 := inv_nonneg.mpr (zero_lt_one.trans hs).le
  have h1 := (q2 hs).le
  have h2 := pow_le_pow_left₀ h0 h1 2
  unfold q1
  have h3 : s⁻¹ ^ 2 ≤ 1 := h2.trans_eq (one_pow 2)
  linarith

private theorem q5 (s : ℝ) : 0 < q1 s := by
  unfold q1
  positivity

private theorem q6 {s : ℝ} (hs : 1 < s) : HasDerivAt q0 (q1 s) s := by
  have h0 : s ≠ 0 := (zero_lt_one.trans hs).ne'
  have h := ((hasDerivAt_id s).sub ((hasDerivAt_id s).inv h0)).div_const (2:ℝ)
  change HasDerivAt q0 ((1 - -1/s^2)/2) s at h
  have he : (1 - -1/s^2)/2 = q1 s := by unfold q1; field_simp; ring
  rwa [he] at h

private theorem q7 : InjOn q0 (Ioi (1:ℝ)) := by
  apply StrictMonoOn.injOn
  intro s hs t ht hst
  have hlo : 0 < s := zero_lt_one.trans hs
  have hh := inv_anti₀ hlo hst.le
  unfold q0
  linarith

private theorem q8 {s : ℝ} (hs : 1 < s) :
    Real.sqrt (1+(q0 s)^2) = (s+s⁻¹)/2 := by
  have h0 : 0 < s := zero_lt_one.trans hs
  have he : 1+(q0 s)^2 = ((s+s⁻¹)/2)^2 := by
    unfold q0
    field_simp
    ring
  rw [he, Real.sqrt_sq (by positivity)]

private theorem q9 {s : ℝ} (hs : 1 < s) : beta (q0 s) = -s⁻¹ := by
  rw [beta, q8 hs]
  unfold q0
  ring

private theorem qa : q0 '' Ioi (1:ℝ) = Ioi (0:ℝ) := by
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact q3 hs
  · intro hx
    have hx0 : 0 < x := hx
    let r := Real.sqrt (1+x^2)
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r^2 = 1+x^2 := Real.sq_sqrt (by positivity)
    have hr : 1 ≤ r := by
      by_contra! h
      have hh := pow_lt_pow_left₀ h hr0 (by decide : 2 ≠ 0)
      nlinarith [sq_nonneg x]
    let s := x+r
    have hs : 1 < s := by dsimp [s]; linarith
    refine ⟨s, hs, ?_⟩
    have hne : s ≠ 0 := (zero_lt_one.trans hs).ne'
    have hi : s⁻¹ = r-x := by
      have hc : (r-x)*s = 1 := by dsimp [s]; nlinarith
      simpa [one_div] using ((eq_div_iff hne).2 hc).symm
    unfold q0
    rw [hi]
    dsimp [s]
    ring

private theorem qb (φ : ℝ) : ‖phaseFactor φ‖ = 1 := by
  simp [phaseFactor, Complex.norm_exp, Complex.mul_re]

private noncomputable def decay (L s : ℝ) : ℝ :=
  (s^2)⁻¹ * Real.exp (-2*q0 s*L)

private theorem qc (L s : ℝ) : 0 ≤ decay L s := by unfold decay; positivity

private theorem qd {L s : ℝ} (hL : 0 ≤ L) (hs : 1 < s) :
    decay L s ≤ (s^2)⁻¹ := by
  unfold decay
  apply mul_le_of_le_one_right (by positivity)
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith [q3 hs]) hL

private theorem qe {L s : ℝ} (hL : 0 ≤ L) (hs : 1 < s) : decay L s < 1 := by
  apply (qd hL hs).trans_lt
  apply inv_lt_one_of_one_lt₀
  simpa using pow_lt_pow_left₀ hs zero_le_one (by decide : 2 ≠ 0)

private theorem qf (φ L : ℝ) {s : ℝ} (hs : 1 < s) :
    logKernel φ L (q0 s) = Complex.log (1 + phaseFactor φ * (decay L s:ℂ)) := by
  have hexp : Complex.exp (Complex.I*(φ:ℂ) - ((2*q0 s*L:ℝ):ℂ)) =
      phaseFactor φ * (Real.exp (-2*q0 s*L):ℂ) := by
    rw [phaseFactor, sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    congr 3
    ring
  rw [logKernel, q9 hs, hexp]
  unfold decay
  push_cast
  ring

private theorem qg (n : ℕ) (hn : 1 < n) :
    IntegrableOn (fun s : ℝ => (s^n)⁻¹) (Ioi (1:ℝ)) := by
  have h : -(n:ℝ) < -1 := by exact_mod_cast (neg_lt_neg (show (1:ℤ) < n by exact_mod_cast hn))
  apply (integrableOn_Ioi_rpow_of_lt h zero_lt_one).congr_fun _ measurableSet_Ioi
  intro s hs
  change s ^ (-(n:ℝ)) = (s^n)⁻¹
  rw [Real.rpow_neg (zero_lt_one.trans hs).le, Real.rpow_natCast]

private theorem qh (n : ℕ) (hn : 1 < n) :
    (∫ s in Ioi (1:ℝ), (s^n)⁻¹) = 1/((n:ℝ)-1) := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have h : -(n:ℝ) < -1 := by linarith
  calc
    _ = ∫ s in Ioi (1:ℝ), s ^ (-(n:ℝ)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      change (s^n)⁻¹ = s ^ (-(n:ℝ))
      rw [Real.rpow_neg (zero_lt_one.trans hs).le, Real.rpow_natCast]
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt h zero_lt_one, Real.one_rpow]
      have he : -(n:ℝ)+1 = -((n:ℝ)-1) := by ring
      rw [he, div_neg, neg_div, neg_neg]

private noncomputable def qi (k : ℕ) (L s : ℝ) : ℝ := q1 s * (decay L s)^k

private theorem qj (k : ℕ) (L s : ℝ) : 0 ≤ qi k L s :=
  mul_nonneg (q5 _).le (pow_nonneg (qc _ _) _)

private theorem qk {k : ℕ} {L s : ℝ} (hL : 0 ≤ L) (hs : 1 < s) :
    qi k L s ≤ (s^(2*k))⁻¹ := by
  have ha := pow_le_pow_left₀ (qc L s) (qd hL hs) k
  calc
    qi k L s ≤ (decay L s)^k := mul_le_of_le_one_left (pow_nonneg (qc _ _) _) (q4 hs)
    _ ≤ _ := by simpa only [inv_pow, ← pow_mul] using ha

private theorem ql (k : ℕ) (L : ℝ) : Measurable (qi k L) := by
  unfold qi q1 decay q0
  fun_prop

private theorem qm {k : ℕ} {L : ℝ} (hk : 0 < k) (hL : 0 ≤ L) :
    IntegrableOn (qi k L) (Ioi (1:ℝ)) := by
  apply (qg (2*k) (by omega)).mono' (ql _ _).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (qj _ _ _)]
  exact qk hL hs

private theorem qn {k : ℕ} {L : ℝ} (hk : 0 < k) (hL : 0 ≤ L) :
    0 ≤ (∫ s in Ioi (1:ℝ), qi k L s) ∧
      (∫ s in Ioi (1:ℝ), qi k L s) ≤ 1/(k:ℝ) := by
  refine ⟨setIntegral_nonneg measurableSet_Ioi (fun _ _ => qj _ _ _), ?_⟩
  have h := setIntegral_mono_on (qm hk hL) (qg (2*k) (by omega))
    measurableSet_Ioi (fun _ hs => qk hL hs)
  rw [qh (2*k) (by omega)] at h
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  apply h.trans
  apply one_div_le_one_div_of_le (by positivity)
  push_cast
  linarith

private noncomputable def qo (φ : ℝ) (n : ℕ) : ℂ := (-phaseFactor φ)^(n+1)/(n+1:ℂ)

private theorem qp (φ : ℝ) (n : ℕ) : ‖qo φ n‖ = 1/((n:ℝ)+1) := by
  unfold qo
  rw [norm_div, norm_pow, norm_neg, qb, one_pow]
  have h := Complex.norm_natCast (n+1)
  simpa using congrArg (fun x : ℝ => 1/x) h

private noncomputable def qq (φ L : ℝ) (n : ℕ) (s : ℝ) : ℂ :=
  qo φ n * (qi (n+1) L s:ℂ)

private theorem qr (φ L : ℝ) (n : ℕ) : Measurable (qq φ L n) := by
  unfold qq
  exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp (ql _ _))

private theorem qs (φ : ℝ) {L : ℝ} (hL : 0 ≤ L) (n : ℕ) :
    IntegrableOn (qq φ L n) (Ioi (1:ℝ)) := by
  have h := qm (show 0 < n+1 by omega) hL
  exact h.ofReal.const_mul _

private theorem qt (φ : ℝ) {L : ℝ} (hL : 0 ≤ L) (n : ℕ) :
    (∫ s in Ioi (1:ℝ), ‖qq φ L n s‖) ≤ 1/((n:ℝ)+1)^2 := by
  simp only [qq, norm_mul, qp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (qj _ _ _), integral_const_mul]
  have h := (qn (show 0 < n+1 by omega) hL).2
  rw [Nat.cast_add, Nat.cast_one] at h
  calc
    _ ≤ (1/((n:ℝ)+1))*(1/((n:ℝ)+1)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [← pow_two, one_div_pow]

private theorem qu (φ : ℝ) {L s : ℝ} (hL : 0 ≤ L) (hs : 1 < s) :
    (∑' n, qq φ L n s) = -(q1 s • logKernel φ L (q0 s)) := by
  let z := -phaseFactor φ * (decay L s:ℂ)
  have hz : ‖z‖ < 1 := by
    simpa [z, norm_mul, qb, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (qc _ _)] using qe hL hs
  have h := (Complex.hasSum_taylorSeries_neg_log' hz).mul_right (q1 s:ℂ)
  have he (n : ℕ) : z^(n+1)/(n+1:ℂ) * (q1 s:ℂ) = qq φ L n s := by
    simp only [z, mul_pow, qq, qi, qo, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  simp_rw [he] at h
  rw [h.tsum_eq, qf φ L hs]
  have hzz : 1-z = 1+phaseFactor φ * (decay L s:ℂ) := by dsimp [z]; ring
  rw [hzz]
  change -Complex.log _ * (q1 s:ℂ) = -((q1 s:ℂ) * Complex.log _)
  ring

private theorem qv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ : Measure ℝ} {F : ℕ → ℝ → E} (hM : ∀ n, Measurable (F n))
    (hi : ∀ n, Integrable (F n) μ) (hs : Summable fun n => ∫ x, ‖F n x‖ ∂μ) :
    Integrable (fun x => ∑' n, F n x) μ := by
  have hnm (n : ℕ) : (∫⁻ x, ‖F n x‖ₑ ∂μ) = ENNReal.ofReal (∫ x, ‖F n x‖ ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hi n).norm (Eventually.of_forall fun _ => norm_nonneg _)]
    simp
  have hfin : (∑' n, ∫⁻ x, ‖F n x‖ₑ ∂μ) < ⊤ := by
    simp_rw [hnm]
    exact hs.tsum_ofReal_lt_top
  refine ⟨(Measurable.tsum hM).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine lt_of_le_of_lt (lintegral_mono fun x => enorm_tsum_le_tsum_enorm (f := fun n => F n x)) ?_
  rw [lintegral_tsum (fun n => (hi n).1.aemeasurable.enorm)]
  exact hfin

private theorem qw : Summable (fun n : ℕ => 1/((n:ℝ)+1)^2) := by
  have h := (Real.summable_one_div_nat_pow (p:=2)).2 (by decide)
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 h

private theorem qx (φ : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    Summable fun n => ∫ s in Ioi (1:ℝ), ‖qq φ L n s‖ :=
  qw.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    (qt φ hL)

private theorem qy (φ : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    IntegrableOn (logKernel φ L) (Ioi (0:ℝ)) ∧
      energy φ L = (∑' n, (qo φ n).re * (∫ s in Ioi (1:ℝ), qi (n+1) L s))/Real.pi := by
  let F := qq φ L
  let g := fun s => q1 s • logKernel φ L (q0 s)
  let h := fun s => -∑' n, F n s
  have hi (n : ℕ) : IntegrableOn (F n) (Ioi (1:ℝ)) := qs φ hL n
  have hsum := qx φ hL
  have hh : IntegrableOn h (Ioi (1:ℝ)) :=
    (qv (qr φ L) hi hsum).neg
  have he (s : ℝ) (hs : s ∈ Ioi (1:ℝ)) : h s = g s := by
    dsimp [h, g]
    rw [qu φ hL hs, neg_neg]
    rfl
  have hg := hh.congr_fun he measurableSet_Ioi
  have him := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun _ hs => (q6 hs).hasDerivWithinAt) q7 (logKernel φ L)
  rw [qa] at him
  refine ⟨him.mpr (hg.congr_fun (fun s _ => by dsimp [g]; rw [abs_of_pos (q5 s)]) measurableSet_Ioi), ?_⟩
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun _ hs => (q6 hs).hasDerivWithinAt) q7 (logKernel φ L)
  rw [qa] at hsub
  simp_rw [abs_of_pos (q5 _)] at hsub
  have hh' : (∫ s in Ioi (1:ℝ), g s) = -∑' n, ∫ s in Ioi (1:ℝ), F n s := by
    rw [← setIntegral_congr_fun measurableSet_Ioi he]
    unfold h
    rw [integral_neg, ← integral_tsum_of_summable_integral_norm hi hsum]
  have hc : Summable (fun n => ∫ s in Ioi (1:ℝ), F n s) :=
    hsum.of_norm_bounded (fun n => norm_integral_le_integral_norm _)
  have hre := Complex.reCLM.map_tsum hc
  change (∑' n, ∫ s in Ioi (1:ℝ), F n s).re = ∑' n, (∫ s in Ioi (1:ℝ), F n s).re at hre
  unfold energy
  rw [hsub]
  change -(∫ s in Ioi (1:ℝ), g s).re / Real.pi = _
  rw [hh', Complex.neg_re, neg_neg, hre]
  congr 1
  apply tsum_congr
  intro n
  unfold F qq
  rw [integral_const_mul, integral_complex_ofReal, Complex.mul_re]
  simp

private noncomputable def eTerm (m : ℕ) (z s : ℝ) : ℝ := Real.exp (-z*s)*(s^m)⁻¹

private theorem qz (m : ℕ) (z : ℝ) {s : ℝ} (hs : 1 < s) : 0 ≤ eTerm m z s := by
  have h0 := zero_lt_one.trans hs
  unfold eTerm
  positivity

private theorem qA (m : ℕ) {z s : ℝ} (hz : 0 ≤ z) (hs : 1 < s) :
    eTerm m z s ≤ (s^m)⁻¹ := by
  have h0 := zero_lt_one.trans hs
  unfold eTerm
  apply mul_le_of_le_one_left (by positivity)
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) h0.le)

private theorem qB {m : ℕ} (hm : 1 < m) {z : ℝ} (hz : 0 ≤ z) :
    IntegrableOn (eTerm m z) (Ioi (1:ℝ)) := by
  apply (qg m hm).mono' (show Measurable (eTerm m z) from by unfold eTerm; fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (qz m z hs)]
  exact qA m hz hs

private theorem qC {m : ℕ} (hm : 1 < m) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ expIntegral m z ∧ expIntegral m z ≤ 1/((m:ℝ)-1) := by
  change 0 ≤ (∫ s in Ioi (1:ℝ), eTerm m z s) ∧ _
  refine ⟨setIntegral_nonneg measurableSet_Ioi (fun _ hs => qz m z hs), ?_⟩
  have h := setIntegral_mono_on (qB hm hz) (qg m hm)
    measurableSet_Ioi (fun _ hs => qA m hz hs)
  rw [qh m hm] at h
  exact h

private noncomputable def qD (z : ℝ) (j : ℕ) : ℝ := z^j/(j.factorial:ℝ)

private theorem qE {z : ℝ} (h : 0 ≤ z) (j : ℕ) : 0 ≤ qD z j := by
  unfold qD
  positivity

private theorem qF (z : ℝ) : (∑' j, qD z j) = Real.exp z := by
  simp only [qD, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private noncomputable def qG (k : ℕ) (z : ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  qD z j * (eTerm (2*k+j) z s + eTerm (2*k+j+2) z s)

private theorem qH {k : ℕ} (hk : 0 < k) {z : ℝ} (hz : 0 ≤ z) (j : ℕ) :
    IntegrableOn (qG k z j) (Ioi (1:ℝ)) := by
  exact ((qB (show 1 < 2*k+j by omega) hz).add
    (qB (show 1 < 2*k+j+2 by omega) hz)).const_mul _

private theorem qI {k : ℕ} (hk : 0 < k) {z : ℝ} (hz : 0 ≤ z) (j : ℕ) :
    (∫ s in Ioi (1:ℝ), qG k z j s) =
      qD z j * (expIntegral (2*k+j) z + expIntegral (2*k+j+2) z) := by
  unfold qG
  rw [integral_const_mul, integral_add (qB (by omega) hz) (qB (by omega) hz)]
  rfl

private theorem qJ {k : ℕ} (hk : 0 < k) {z : ℝ} (hz : 0 ≤ z) :
    Summable (fun j => ∫ s in Ioi (1:ℝ), ‖qG k z j s‖) := by
  apply ((Real.summable_pow_div_factorial z).mul_right (2/(k:ℝ))).of_nonneg_of_le
    (fun _ => integral_nonneg (fun _ => norm_nonneg _))
  intro j
  have he : (∫ s in Ioi (1:ℝ), ‖qG k z j s‖) = ∫ s in Ioi (1:ℝ), qG k z j s := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    exact Real.norm_of_nonneg (mul_nonneg (qE hz j)
      (add_nonneg (qz _ _ hs) (qz _ _ hs)))
  rw [he, qI hk hz]
  apply mul_le_mul_of_nonneg_left _ (qE hz j)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have bound (m : ℕ) (hm : 1 < m) (hm' : 2*k ≤ m) : expIntegral m z ≤ 1/(k:ℝ) := by
    apply (qC hm hz).2.trans
    apply one_div_le_one_div_of_le (by positivity)
    have h : 2*(k:ℝ) ≤ m := by exact_mod_cast hm'
    linarith
  have h1 := bound (2*k+j) (by omega) (by omega)
  have h2 := bound (2*k+j+2) (by omega) (by omega)
  exact (add_le_add h1 h2).trans_eq (by rw [← add_div]; norm_num)

private noncomputable def qK (k : ℕ) (z s : ℝ) : ℝ :=
  Real.exp (-z*s) * ((s^(2*k))⁻¹+(s^(2*k+2))⁻¹)

private theorem qL (k j : ℕ) (z : ℝ) {s : ℝ} (hs : 1 < s) :
    qG k z j s = qK k z s * qD (z/s) j := by
  have h0 : s ≠ 0 := (zero_lt_one.trans hs).ne'
  unfold qG qD eTerm qK
  rw [pow_add s (2*k) j, show 2*k+j+2 = (2*k+2)+j by omega, pow_add s (2*k+2) j, div_pow]
  simp only [mul_inv]
  ring

private theorem qM (k : ℕ) (L : ℝ) {s : ℝ} :
    qi k L s = (1/2)*qK k ((k:ℝ)*L) s * Real.exp ((k:ℝ)*L/s) := by
  unfold qi q1 decay
  rw [mul_pow, ← Real.exp_nat_mul, ← inv_pow, ← pow_mul]
  have hexp : (k:ℝ)*(-2*q0 s*L) = -((k:ℝ)*L)*s + (k:ℝ)*L/s := by
    unfold q0
    rw [div_eq_mul_inv ((k:ℝ)*L) s]
    ring
  rw [hexp, Real.exp_add]
  have hpow : s⁻¹ ^ 2 * (s^(2*k))⁻¹ = (s^(2*k+2))⁻¹ := by
    rw [pow_add s (2*k) 2, mul_inv, inv_pow, mul_comm]
  unfold qK
  linear_combination (Real.exp (-((k:ℝ)*L)*s) * Real.exp ((k:ℝ)*L/s) / 2) * hpow

private theorem qN (k : ℕ) (L : ℝ) {s : ℝ} (hs : 1 < s) :
    qi k L s = (1/2) * ∑' j, qG k ((k:ℝ)*L) j s := by
  simp_rw [qL k _ _ hs, tsum_mul_left, qF]
  rw [qM k L]
  ring

private theorem qO {k : ℕ} (hk : 0 < k) {L : ℝ} (hL : 0 ≤ L) :
    (∫ s in Ioi (1:ℝ), qi k L s) = coefficient k L := by
  let z := (k:ℝ)*L
  have hz : 0 ≤ z := by dsimp [z]; positivity
  rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs => qN k L hs), integral_const_mul,
    ← integral_tsum_of_summable_integral_norm (qH hk hz) (qJ hk hz)]
  unfold coefficient
  simp_rw [qI hk hz]
  rfl

private theorem qP (N : ℕ) (hN : 0 < N) :
    (∑' (n : ℕ), 1/((n:ℝ)+N+1)^2) ≤ 1/(N:ℝ) := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  let f := fun x : ℝ => (x^2)⁻¹
  have ha : AntitoneOn f (Ici (N:ℝ)) := by
    intro x hx y _ hxy
    have h0 := hN0.trans_le hx
    exact inv_anti₀ (pow_pos h0 2) (pow_le_pow_left₀ h0.le hxy 2)
  have he (x : ℝ) (hx : x ∈ Ioi (N:ℝ)) : f x = x^(-2:ℝ) := by
    dsimp [f]
    rw [Real.rpow_neg (hN0.trans hx).le, show (2:ℝ)=(2:ℕ) by norm_num, Real.rpow_natCast]
  have hfi : IntegrableOn f (Ioi (N:ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hN0).congr_fun
      (fun x hx => (he x hx).symm) measurableSet_Ioi
  have hb (x : ℝ) (_ : x ∈ Ioi (N:ℝ)) : 0 ≤ f x := by dsimp [f]; positivity
  have h := ha.tsum_comp_add_le_integral N hfi hb
  rw [setIntegral_congr_fun measurableSet_Ioi he,
    integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hN0] at h
  norm_num [Real.rpow_neg_one] at h
  simpa only [f, Nat.cast_add, Nat.cast_one, one_div] using h

private theorem qQ (φ : ℝ) {L : ℝ} (hL : 0 ≤ L) (n : ℕ) :
    |spectralTerm φ L n| ≤ 1/((n:ℝ)+1)^2 := by
  have hk : 0 < n+1 := by omega
  obtain ⟨hl, hu⟩ := qn hk hL
  rw [qO hk hL] at hl hu
  rw [Nat.cast_add, Nat.cast_one] at hu
  change |(qo φ n).re * coefficient (n+1) L| ≤ _
  rw [abs_mul, abs_of_nonneg hl]
  have hr := Complex.abs_re_le_norm (qo φ n)
  rw [qp] at hr
  calc
    _ ≤ (1/((n:ℝ)+1))*(1/((n:ℝ)+1)) := mul_le_mul hr hu hl (by positivity)
    _ = _ := by rw [← pow_two, one_div_pow]

private theorem qR (φ : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    energy φ L = (∑' n, spectralTerm φ L n)/Real.pi := by
  rw [(qy φ hL).2]
  congr 1
  apply tsum_congr
  intro n
  rw [qO (show 0 < n+1 by omega) hL]
  rfl

private theorem qS (φ : ℝ) {L : ℝ} (hL : 0 ≤ L) {N : ℕ} (hN : 0 < N) :
    |energy φ L - truncation φ L N| ≤ 1/(Real.pi*N) := by
  have hsum : Summable (spectralTerm φ L) := qw.of_norm_bounded
    (fun n => by simpa only [Real.norm_eq_abs] using qQ φ hL n)
  have hadd := hsum.sum_add_tsum_nat_add N
  rw [qR φ hL, truncation, ← sub_div, abs_div, abs_of_pos Real.pi_pos, ← hadd, add_sub_cancel_left]
  have hS : Summable (fun n : ℕ => 1/((n:ℝ)+N+1)^2) := by
    simpa only [Nat.cast_add] using (summable_nat_add_iff N).2 qw
  have hct := ((summable_nat_add_iff N).2 hsum).abs.tsum_le_tsum
      (fun n => by simpa only [Nat.cast_add] using qQ φ hL (n+N)) hS
  have hb : |∑' n, spectralTerm φ L (n+N)| ≤ 1/(N:ℝ) := by
    have ha := norm_tsum_le_tsum_norm (f := fun n => spectralTerm φ L (n+N))
      (((summable_nat_add_iff N).2 hsum).norm)
    simp only [Real.norm_eq_abs] at ha
    exact ha.trans (hct.trans (qP N hN))
  calc
    _ ≤ (1/(N:ℝ))/Real.pi := div_le_div_of_nonneg_right hb Real.pi_pos.le
    _ = _ := by rw [div_div, mul_comm]

private theorem qT {m : ℕ} (hm : 1 < m) {z : ℝ} (hz : 0 ≤ z) :
    expIntegral m z ≤ Real.exp (-z) * (1/((m:ℝ)-1)) := by
  have h := setIntegral_mono_on (qB hm hz) ((qg m hm).const_mul (Real.exp (-z)))
    measurableSet_Ioi (fun s hs => by
      change Real.exp (-z*s)*(s^m)⁻¹ ≤ Real.exp (-z)*(s^m)⁻¹
      have hs' : (1:ℝ) < s := hs
      have h0 := zero_lt_one.trans hs'
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hz (sub_nonneg.mpr hs'.le)])
  rw [integral_const_mul, qh m hm] at h
  exact h

private theorem qU {z : ℝ} (n : ℕ) : qD z (n+1) = qD z n * (z/(n+1)) := by
  unfold qD
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp

private theorem qV {z : ℝ} (hz : 0 ≤ z) {J : ℕ} (hJ : z < (J:ℝ)+1) :
    (∑' j, qD z (j+J)) ≤ qD z J / (1-z/(J+1)) := by
  let q := z/((J:ℝ)+1)
  have hq0 : 0 ≤ q := div_nonneg hz (by positivity)
  have hq1 : q < 1 := (div_lt_one (by positivity)).2 hJ
  have hd (j : ℕ) : qD z (j+J) ≤ qD z J * q^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hratio : z/((↑(j+J):ℝ)+1) ≤ q := by
        apply div_le_div_of_nonneg_left hz (by positivity)
        push_cast
        linarith [Nat.cast_nonneg (α:=ℝ) j]
      calc
        qD z (j+1+J) = qD z (j+J) * (z/((↑(j+J):ℝ)+1)) := by
          rw [show j+1+J = j+J+1 by omega, qU]
        _ ≤ (qD z J * q^j) * q :=
          mul_le_mul ih hratio (by positivity) (mul_nonneg (qE hz _) (pow_nonneg hq0 _))
        _ = _ := by rw [pow_succ]; ring
  have hs := (summable_nat_add_iff J).2 (Real.summable_pow_div_factorial z)
  have hm := (summable_geometric_of_lt_one hq0 hq1).mul_left (qD z J)
  have h := Summable.tsum_le_tsum hd hs hm
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, ← div_eq_mul_inv] at h
  exact h

private theorem qW {k : ℕ} (hk : 0 < k) {L : ℝ} (hL : 0 ≤ L) {J : ℕ}
    (hJ : (k:ℝ)*L < (J:ℝ)+1) :
    coefficientTruncation k L J ≤ coefficient k L ∧
      coefficient k L ≤ coefficientTruncation k L J + coefficientError k L J := by
  let z := (k:ℝ)*L
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hm (p : ℕ) (hp : 2*k ≤ p) : expIntegral p z ≤ Real.exp (-z)/(k:ℝ) := by
    have hb : (k:ℝ) ≤ (p:ℝ)-1 := by
      have h : 2*(k:ℝ) ≤ p := by exact_mod_cast hp
      linarith
    have h := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hb) (Real.exp_nonneg (-z))
    exact (qT (show 1 < p by omega) hz).trans (by simpa [div_eq_mul_inv] using h)
  let M := 2*(Real.exp (-z)/(k:ℝ))
  have hl (j : ℕ) : 0 ≤ coefficientSummand k L j :=
    mul_nonneg (qE hz _) (add_nonneg (qC (show 1 < 2*k+j by omega) hz).1
      (qC (show 1 < 2*k+j+2 by omega) hz).1)
  have hb (j : ℕ) : coefficientSummand k L j ≤ M*qD z j := by
    change qD z j * (expIntegral (2*k+j) z + expIntegral (2*k+j+2) z) ≤ _
    rw [mul_comm M]
    apply mul_le_mul_of_nonneg_left _ (qE hz j)
    exact (add_le_add (hm (2*k+j) (by omega)) (hm (2*k+j+2) (by omega))).trans_eq (by ring)
  have hs : Summable (coefficientSummand k L) :=
    ((Real.summable_pow_div_factorial z).mul_left M).of_nonneg_of_le hl hb
  have ht := ((summable_nat_add_iff J).2 hs).tsum_le_tsum (fun j => hb (j+J))
    (((summable_nat_add_iff J).2 (Real.summable_pow_div_factorial z)).mul_left M)
  rw [tsum_mul_left] at ht
  have htail0 : 0 ≤ ∑' j, coefficientSummand k L (j+J) := tsum_nonneg fun j => hl _
  have htail := ht.trans (mul_le_mul_of_nonneg_left (qV hz hJ) (by dsimp [M]; positivity))
  change (1/2) * (∑ j ∈ Finset.range J, coefficientSummand k L j) ≤ (1/2) * (∑' j, coefficientSummand k L j) ∧
    (1/2) * (∑' j, coefficientSummand k L j) ≤ (1/2) * (∑ j ∈ Finset.range J, coefficientSummand k L j) +
      Real.exp (-z)/(k:ℝ) * (qD z J) / (1-z/(J+1))
  rw [← hs.sum_add_tsum_nat_add J]
  constructor
  · linarith
  · have hnorm : (1/2)* (M * (qD z J/(1-z/(J+1)))) =
        Real.exp (-z)/(k:ℝ)*qD z J/(1-z/(J+1)) := by dsimp [M]; ring
    have hh := mul_le_mul_of_nonneg_left htail (by norm_num : (0:ℝ) ≤ 1/2)
    rw [hnorm] at hh
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_476907.main := by
  intro φ L hL _hφ _hφ'
  exact ⟨(qy φ hL.le).1,
    qw.of_norm_bounded (fun n => by simpa only [Real.norm_eq_abs] using qQ φ hL.le n),
    qR φ hL.le, fun _ hN => qS φ hL.le hN,
    fun _ _ hk hJ => qW hk hL.le hJ⟩
