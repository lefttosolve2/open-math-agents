import OMAReductions.R_mo_492147_R1

namespace OMA.R_mo_492147_R1_H2_R1

open OMA.S_mo_492147
open scoped Topology ContDiff

private noncomputable def p (n : ℕ) (s : ℝ) : ℝ := Real.exp (-s) ^ (n + 1)

private theorem p_pos (n : ℕ) (s : ℝ) : 0 < p n s := pow_pos (Real.exp_pos _) _

private theorem p_eq (n : ℕ) (s : ℝ) : p n s = Real.exp (-s * (n + 1 : ℕ)) := by
  rw [p, mul_comm, Real.exp_nat_mul]

private noncomputable def factor (n : ℕ) (s : ℝ) : ℝ :=
  if 13 ∣ n + 1 then 1 else (1 + p n s) ^ 2

private noncomputable def logFactor (n : ℕ) (s : ℝ) : ℝ :=
  if 13 ∣ n + 1 then 0 else 2 * Real.log (1 + p n s)

/-- Summand of the logarithmic derivative of the level-26 product. -/
private noncomputable def slope (n : ℕ) (s : ℝ) : ℝ :=
  if 13 ∣ n + 1 then 0 else -2 * ((n + 1 : ℕ) : ℝ) * p n s / (1 + p n s)

private noncomputable def curvature (n : ℕ) (s : ℝ) : ℝ :=
  if 13 ∣ n + 1 then 0 else 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * p n s / (1 + p n s) ^ 2

/-- The level-26 product with the real variable normalized to `s = 2πy`. -/
private noncomputable def A (s : ℝ) : ℝ := Real.exp s * ∏' n : ℕ, factor n s

/-- The level-26 period coordinate in the normalized real variable. -/
private noncomputable def J (s : ℝ) : ℝ := A s - 2 + 1 / A s

private theorem hasDerivAt_p (n : ℕ) (s : ℝ) :
    HasDerivAt (p n) (-((n + 1 : ℕ) : ℝ) * p n s) s := by
  rw [show p n = fun x => Real.exp (-x * (n + 1 : ℕ)) from funext (p_eq n)]
  have hd := (hasDerivAt_id s).neg.mul_const ((n + 1 : ℕ) : ℝ)
  change HasDerivAt (fun x : ℝ => -x * (n + 1 : ℕ)) (-1 * (n + 1 : ℕ)) s at hd
  rw [show -((n + 1 : ℕ) : ℝ) * Real.exp (-s * (n + 1 : ℕ)) =
    Real.exp (-s * (n + 1 : ℕ)) * (-1 * (n + 1 : ℕ)) by ring]
  exact hd.exp

private theorem hasDerivAt_logFactor (n : ℕ) (s : ℝ) :
    HasDerivAt (logFactor n) (slope n s) s := by
  by_cases hn : 13 ∣ n + 1
  · rw [show logFactor n = fun _ => 0 from funext (fun z => if_pos hn), slope, if_pos hn]
    exact hasDerivAt_const s 0
  · rw [show logFactor n = fun z => 2 * Real.log (1 + p n z) from
      funext (fun z => if_neg hn), slope, if_neg hn]
    have hp : 0 < 1 + p n s := by linarith [p_pos n s]
    let k : ℝ := (n + 1 : ℕ)
    change HasDerivAt _ (-2 * k * p n s / (1 + p n s)) s
    rw [show -2 * k * p n s / (1 + p n s) = 2 * (-k * p n s / (1 + p n s)) by ring]
    exact ((((hasDerivAt_p n s).const_add 1).log hp.ne').const_mul 2)

private theorem hasDerivAt_slope (n : ℕ) (s : ℝ) :
    HasDerivAt (slope n) (curvature n s) s := by
  by_cases hn : 13 ∣ n + 1
  · rw [show slope n = fun _ => 0 from funext (fun z => if_pos hn), curvature, if_pos hn]
    exact hasDerivAt_const s 0
  · rw [show slope n = fun z => -2 * ((n + 1 : ℕ) : ℝ) * p n z / (1 + p n z) from
      funext (fun z => if_neg hn), curvature, if_neg hn]
    have hp : 0 < 1 + p n s := by linarith [p_pos n s]
    have hd := ((hasDerivAt_p n s).const_mul (-2 * ((n + 1 : ℕ) : ℝ))).fun_div
      ((hasDerivAt_p n s).const_add 1) hp.ne'
    let k : ℝ := (n + 1 : ℕ)
    change HasDerivAt _ (2 * k ^ 2 * p n s / (1 + p n s) ^ 2) s
    rw [show 2 * k ^ 2 * p n s / (1 + p n s) ^ 2 =
      ((-2 * k * (-k * p n s)) * (1 + p n s) -
        (-2 * k * p n s) * (-k * p n s)) / (1 + p n s) ^ 2 by ring]
    exact hd

private theorem majorant_summable (k : ℕ) {s : ℝ} (hs : 0 < s) :
    Summable (fun n : ℕ => 2 * ((n + 1 : ℕ) : ℝ) ^ k * p n s) := by
  simp only [p_eq, mul_assoc]
  exact ((summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul k hs)).mul_left 2

private theorem p_le (n : ℕ) {b s : ℝ} (h : b ≤ s) : p n s ≤ p n b := by
  simp only [p_eq, Real.exp_le_exp]
  gcongr

private theorem norm_logFactor_le (n : ℕ) (s : ℝ) : ‖logFactor n s‖ ≤ 2 * p n s := by
  unfold logFactor
  split_ifs
  · simpa using (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (p_pos n s).le)
  · have hp := (p_pos n s).le
    rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))]
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 + p n s by positivity)
    linarith

private theorem norm_slope_le (n : ℕ) {b s : ℝ} (h : b ≤ s) :
    ‖slope n s‖ ≤ 2 * ((n + 1 : ℕ) : ℝ) ^ 1 * p n b := by
  have hp := p_pos n s
  have hb := p_pos n b
  unfold slope
  split_ifs
  · simp only [norm_zero]; positivity
  · rw [show -2 * ((n + 1 : ℕ) : ℝ) * p n s = -(2 * (n + 1 : ℕ) * p n s) by ring,
      neg_div, norm_neg, Real.norm_of_nonneg (by positivity), pow_one]
    exact (div_le_self (by positivity) (by linarith)).trans
      (mul_le_mul_of_nonneg_left (p_le n h) (by positivity))

private theorem norm_curvature_le (n : ℕ) {b s : ℝ} (h : b ≤ s) :
    ‖curvature n s‖ ≤ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * p n b := by
  have hp := p_pos n s
  have hb := p_pos n b
  unfold curvature
  split_ifs
  · simp only [norm_zero]; positivity
  · rw [Real.norm_of_nonneg (by positivity)]
    exact (div_le_self (by positivity) (by nlinarith [sq_nonneg (p n s)])).trans
      (mul_le_mul_of_nonneg_left (p_le n h) (by positivity))

private theorem logFactor_summable {s : ℝ} (hs : 0 < s) :
    Summable (fun n => logFactor n s) :=
  .of_norm_bounded (by simpa only [pow_zero, mul_one] using majorant_summable 0 hs)
    (fun n => norm_logFactor_le n s)

private theorem logSeries_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun z => ∑' n, logFactor n z) (∑' n, slope n s) s := by
  have hb : 0 < s / 2 := by positivity
  have hmem : s ∈ Set.Ioi (s / 2) := by exact (half_lt_self hs)
  exact hasDerivAt_tsum_of_isPreconnected (majorant_summable 1 hb) isOpen_Ioi
    (convex_Ioi _).isPreconnected (fun n z _ => hasDerivAt_logFactor n z)
    (fun n _ hz => norm_slope_le n (le_of_lt hz)) hmem (logFactor_summable hs) hmem

private theorem slopeSeries_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun z => ∑' n, slope n z) (∑' n, curvature n s) s := by
  have hb : 0 < s / 2 := by positivity
  have hmem : s ∈ Set.Ioi (s / 2) := by exact (half_lt_self hs)
  exact hasDerivAt_tsum_of_isPreconnected (majorant_summable 2 hb) isOpen_Ioi
    (convex_Ioi _).isPreconnected (fun n z _ => hasDerivAt_slope n z)
    (fun n _ hz => norm_curvature_le n (le_of_lt hz)) hmem
    (.of_norm_bounded (majorant_summable 1 hs) (fun n => norm_slope_le n le_rfl)) hmem

private theorem curvature_continuous (n : ℕ) : Continuous (curvature n) := by
  unfold curvature
  split_ifs
  · exact continuous_const
  · unfold p
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro x
    positivity

private theorem logSeries_smooth : ContDiffOn ℝ 2 (fun s => ∑' n, logFactor n s) (Set.Ioi 0) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun _ hs => (logSeries_deriv hs).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  have h : ContDiffOn ℝ 1 (fun s => ∑' n, slope n s) (Set.Ioi 0) := by
    rw [show (1 : ℕ∞ω) = 0 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun _ hs => (slopeSeries_deriv hs).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    rw [contDiffOn_zero]
    intro s hs
    have hcongr : deriv (fun s => ∑' n, slope n s) =ᶠ[𝓝 s] fun s => ∑' n, curvature n s := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with x hx using (slopeSeries_deriv hx).deriv
    have hu := tendstoUniformlyOn_tsum (majorant_summable 2 (half_pos hs))
      (fun n x (hx : x ∈ Set.Ioi (s / 2)) => norm_curvature_le n (le_of_lt hx))
    have hcont := hu.continuousOn (Filter.Eventually.of_forall (fun f : Finset ℕ =>
      continuousOn_finsetSum f fun n _ => (curvature_continuous n).continuousOn)).frequently
    have hm : s ∈ Set.Ioi (s / 2) := half_lt_self (show 0 < s from hs)
    exact (((hcont s hm).continuousAt (isOpen_Ioi.mem_nhds hm)).congr_of_eventuallyEq
      hcongr).continuousWithinAt
  exact h.congr fun _ hs => (logSeries_deriv hs).deriv

private theorem factor_one_le (n : ℕ) (s : ℝ) : 1 ≤ factor n s := by
  unfold factor
  split_ifs
  · exact le_rfl
  · nlinarith [p_pos n s, sq_nonneg (p n s)]

private theorem factor_log (n : ℕ) (s : ℝ) : Real.log (factor n s) = logFactor n s := by
  simp only [factor, logFactor]
  split_ifs
  · exact Real.log_one
  · rw [Real.log_pow]
    norm_num

private theorem factor_product {s : ℝ} (hs : 0 < s) :
    HasProd (fun n => factor n s) (Real.exp (∑' n, logFactor n s)) :=
  Real.hasProd_of_hasSum_log (fun n => zero_lt_one.trans_le (factor_one_le n s))
    (by simpa only [factor_log] using (logFactor_summable hs).hasSum)

private theorem A_exp {s : ℝ} (hs : 0 < s) : A s = Real.exp (s + ∑' n, logFactor n s) := by
  rw [A, (factor_product hs).tprod_eq, Real.exp_add]

private theorem four_le_A {s : ℝ} (hs : 0 < s) : 4 ≤ A s := by
  have hl : logFactor 0 s ≤ ∑' n, logFactor n s :=
    (logFactor_summable hs).le_tsum 0 fun n _ => by
      rw [← factor_log]
      exact Real.log_nonneg (factor_one_le n s)
  have hf := Real.exp_monotone hl
  rw [← factor_log, Real.exp_log (zero_lt_one.trans_le (factor_one_le 0 s)),
    ← (factor_product hs).tprod_eq] at hf
  have hb : Real.exp s * factor 0 s ≤ A s :=
    mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le
  have hzero : factor 0 s = (1 + Real.exp (-s)) ^ 2 := by norm_num [factor, p]
  rw [hzero] at hb
  have he : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsq := mul_nonneg (Real.exp_pos s).le (sq_nonneg (1 - Real.exp (-s)))
  nlinarith [hb, he]

private theorem two_lt_J {s : ℝ} (hs : 0 < s) : 2 < J s := by
  have ha := four_le_A hs
  have hi : 0 < 1 / A s := one_div_pos.mpr (by linarith)
  unfold J
  linarith

private theorem smooth_J : ContDiffOn ℝ 2 J (Set.Ioi 0) := by
  have hA : ContDiffOn ℝ 2 A (Set.Ioi 0) :=
    ((contDiff_id.contDiffOn.add logSeries_smooth).exp).congr fun _ hs => A_exp hs
  have hi := hA.inv fun s hs => ne_of_gt (show 0 < A s by linarith [four_le_A hs])
  change ContDiffOn ℝ 2 (fun x => A x - 2 + 1 / A x) (Set.Ioi 0)
  simpa only [one_div, Pi.inv_apply] using (hA.sub (contDiffOn_const (c := (2 : ℝ)))).add hi

private theorem J_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt J ((A s - 1 / A s) * (1 + ∑' n, slope n s)) s := by
  have he := ((hasDerivAt_id s).add (logSeries_deriv hs)).exp
  change HasDerivAt (fun z => Real.exp (z + ∑' n, logFactor n z))
    (Real.exp (s + ∑' n, logFactor n s) * (1 + ∑' n, slope n s)) s at he
  have hc : A =ᶠ[𝓝 s] fun z => Real.exp (z + ∑' n, logFactor n z) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with z hz using A_exp hz
  rw [← A_exp hs] at he
  have hA := he.congr_of_eventuallyEq hc
  have ha : A s ≠ 0 := ne_of_gt (by linarith [four_le_A hs])
  have hj := (hA.sub_const 2).add (hA.inv ha)
  have hfun : (fun x => A x - 2) + A⁻¹ = J := by
    funext z
    simp only [J, one_div, Pi.add_apply, Pi.inv_apply]
  rw [hfun] at hj
  let d : ℝ := 1 + ∑' n, slope n s
  change HasDerivAt J ((A s - 1 / A s) * d) s
  rw [show (A s - 1 / A s) * d = A s * d + -(A s * d) / A s ^ 2 by
    field_simp [ha]; ring]
  exact hj

private def radicand (j : ℝ) : ℝ := (j + 4) * (j ^ 3 - 2 * j ^ 2 - 15 * j - 16)

private noncomputable def periodSeries (j : ℝ) : ℝ :=
  ∑' n : ℕ, a n (1 / (j + 2)) / j ^ n

private noncomputable def period (j : ℝ) : ℝ :=
  Real.sqrt (radicand j) / (j + 2) * periodSeries j

private theorem radicand_nonneg {j : ℝ} (hj : 8 < j) : 0 ≤ radicand j := by
  have hu : 0 ≤ j - 8 := by linarith
  unfold radicand
  rw [show j ^ 3 - 2 * j ^ 2 - 15 * j - 16 =
    (j - 8) ^ 3 + 22 * (j - 8) ^ 2 + 145 * (j - 8) + 248 by ring]
  exact mul_nonneg (by linarith) (by positivity)

private theorem periodSeries_nonneg {j : ℝ} (hj : 8 < j) : 0 ≤ periodSeries j := by
  have hj' : 0 < j := by linarith
  have hd : 0 < j + 2 := by positivity
  unfold periodSeries
  apply tsum_nonneg
  intro n
  unfold a
  positivity

/-- Squared modular identity, with the radical and branch sign removed. -/
def H1 : Prop := ∀ s : ℝ, 0 < s → 1 < 26 * (s / (2 * Real.pi)) ^ 2 → 8 < J s →
  ((A s - 1 / A s) * (1 + ∑' n, slope n s) * (J s + 2)) ^ 2 =
    radicand (J s) * periodSeries (J s) ^ 2

/-- The Lambert-series factor is nonnegative on the stated real branch. -/
def H2 : Prop := ∀ s : ℝ, 0 < s → 1 < 26 * (s / (2 * Real.pi)) ^ 2 → 8 < J s →
  0 ≤ 1 + ∑' n, slope n s

theorem modular_identity (hmag : H1) (hsign : H2) {s : ℝ} (hs : 0 < s)
    (hb : 1 < 26 * (s / (2 * Real.pi)) ^ 2) (hj : 8 < J s) :
    (A s - 1 / A s) * (1 + ∑' n, slope n s) = period (J s) := by
  have ha := four_le_A hs
  have ha' : 0 < A s := by linarith
  have hinv : 1 / A s ≤ 1 := (div_le_one ha').mpr (by linarith)
  have hd : 0 < J s + 2 := by linarith
  have hl : 0 ≤ (A s - 1 / A s) * (1 + ∑' n, slope n s) * (J s + 2) :=
    mul_nonneg (mul_nonneg (by linarith) (hsign s hs hb hj)) hd.le
  have hr : 0 ≤ Real.sqrt (radicand (J s)) * periodSeries (J s) :=
    mul_nonneg (Real.sqrt_nonneg _) (periodSeries_nonneg hj)
  have ht := hmag s hs hb hj
  rw [← Real.sq_sqrt (radicand_nonneg hj), ← mul_pow] at ht
  have he := (sq_eq_sq₀ hl hr).mp ht
  unfold period
  rw [div_mul_eq_mul_div]
  exact (eq_div_iff hd.ne').mpr he

private noncomputable def originalJ (y : ℝ) : ℝ :=
  let q := Real.exp (-2 * Real.pi * y)
  let c := Real.exp (2 * Real.pi * y) *
    ∏' n : ℕ, (if 13 ∣ n + 1 then 1 else (1 + q ^ (n + 1)) ^ 2)
  c - 2 + 1 / c

private theorem originalJ_eq (y : ℝ) : originalJ y = J (2 * Real.pi * y) := by
  unfold originalJ J A factor p
  rw [show -2 * Real.pi * y = -(2 * Real.pi * y) by ring]

theorem main : H1 → H2 → OMA.R_mo_492147_R1.H2 := by
  intro hmag hsign r hr
  let X (t : ℝ) := originalJ (r * Real.exp t)
  let c (t : ℝ) := 2 * Real.pi * (r * Real.exp t)
  have hc (t : ℝ) : 0 < c t := by dsimp [c]; positivity
  have hX : X = J ∘ c := funext fun t => originalJ_eq (r * Real.exp t)
  change ContDiff ℝ 2 X ∧ (1 < 26 * r ^ 2 → 2 < X 0) ∧ _
  refine ⟨?_, ?_, ?_⟩
  · rw [hX]
    exact smooth_J.comp_contDiff (by dsimp [c]; fun_prop) hc
  · intro _
    rw [hX]
    exact two_lt_J (hc 0)
  · intro t hbranch hj
    change 8 < X t at hj
    have hbranch' : 1 < 26 * (c t / (2 * Real.pi)) ^ 2 := by
      have he : c t / (2 * Real.pi) = r * Real.exp t := by
        dsimp [c]
        field_simp [Real.pi_ne_zero]
      rwa [he]
    rw [hX] at hj
    have hd := ((Real.hasDerivAt_exp t).const_mul r).const_mul (2 * Real.pi)
    have h := (J_deriv (hc t)).comp t hd
    rw [modular_identity hmag hsign (hc t) hbranch' hj, ← hX] at h
    change HasDerivAt X (2 * Real.pi * r * Real.exp t *
      (Real.sqrt ((X t + 4) * ((X t) ^ 3 - 2 * (X t) ^ 2 - 15 * X t - 16)) / (X t + 2)) *
        (∑' n : ℕ, a n (1 / (X t + 2)) / (X t) ^ n)) t
    rw [hX]
    rw [hX] at h
    unfold period radicand periodSeries at h
    simpa only [Function.comp_apply, mul_assoc, mul_left_comm, mul_comm] using h

end OMA.R_mo_492147_R1_H2_R1
