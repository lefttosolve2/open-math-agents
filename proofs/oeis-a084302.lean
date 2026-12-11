import OMAStatements.S_oeis_a084302

noncomputable section
namespace A084302
open Finset Filter MeasureTheory ArithmeticFunction Real
open Complex hiding exp log log_exp exp_add exp_zero exp_neg measurable_exp sqrt
open scoped Topology Real FourierTransform

abbrev AF := ArithmeticFunction ℤ
abbrev ζZ : AF := (zeta : AF)
abbrev μ2 : AF := moebius.pmul moebius
abbrev Z := OMA.S_oeis_a084302.zeta

def qz (s : ℂ) : ℂ := if s = 1 then 0 else (riemannZeta s)⁻¹

lemma qz_cont (s : ℂ) (hs : 1 ≤ s.re) : ContinuousAt qz s := by
  by_cases h : s = 1
  · subst h; rw [continuousAt_iff_punctured_nhds, show qz 1 = 0 by simp [qz]]
    have h1 := (((continuous_sub_right (1 : ℂ)).tendsto' 1 0 (sub_self 1)).mono_left
      nhdsWithin_le_nhds).mul (riemannZeta_residue_one.inv₀ one_ne_zero)
    rw [zero_mul] at h1; refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 1)
    rw [qz, if_neg hs, mul_inv, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.2 hs), one_mul]
  · exact ((differentiableAt_riemannZeta h).continuousAt.inv₀ (riemannZeta_ne_zero_of_one_le_re hs)).congr <| by
      filter_upwards [isOpen_ne.mem_nhds h] with z hz; simp [qz, hz]

def Gz (p : ℝ × ℝ) : ℂ :=
  qz (1 + |p.1| + 2 * π * I * p.2) / (1 + |p.1| + 2 * π * I * p.2)

lemma Gz_cont : Continuous Gz := by
  have hc : Continuous fun p : ℝ × ℝ => (1 + |p.1| + 2 * π * I * p.2 : ℂ) := by fun_prop
  exact (continuous_iff_continuousAt.2 fun p => (qz_cont _ (by simp)).comp hc.continuousAt).div hc
    fun p h => by have := congrArg Complex.re h; simp at this; linarith [abs_nonneg p.1]

lemma mu_abs (k : ℕ) : |(moebius k : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := k)

def Mx (x : ℝ) : ℝ := ∑ k ∈ Icc 1 ⌊x⌋₊, (moebius k : ℝ)

lemma Mx_abs {x : ℝ} (hx : 0 ≤ x) : |Mx x| ≤ x :=
  (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum fun k _ => mu_abs k).trans <| by simpa using Nat.floor_le hx

def hh (u : ℝ) : ℝ := Mx (exp u) * exp (-u)

lemma hh_abs (u : ℝ) : |hh u| ≤ 1 := by
  rw [hh, abs_mul, abs_of_pos (exp_pos _)]
  simpa [← exp_add] using mul_le_mul_of_nonneg_right (Mx_abs (exp_pos u).le) (exp_pos (-u)).le

lemma hh_neg {u : ℝ} (hu : u < 0) : hh u = 0 := by
  simp [hh, Mx, Nat.floor_eq_zero.2 (exp_lt_one_iff.2 hu)]

lemma hh_osc (u t : ℝ) : |hh t - hh u| ≤ 2 * |t - u| + exp (-t) := by
  have h1 : ∀ {a b : ℝ}, a ≤ b → |hh b - hh a| ≤ 2 * (b - a) + exp (-b) := fun {a b} h => by
    have hmd : |Mx (exp b) - Mx (exp a)| ≤ exp b - exp a + 1 := by
      have hf := Nat.floor_le_floor (exp_le_exp.2 h)
      rw [show Mx (exp b) - Mx (exp a) = ∑ k ∈ Ioc ⌊exp a⌋₊ ⌊exp b⌋₊, (moebius k : ℝ) by
        unfold Mx; symm; refine eq_sub_of_add_eq' ?_
        rw [← sum_union (by simp [disjoint_left]; omega)]; congr 1; ext; simp; omega]
      refine (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum fun k _ => mu_abs k).trans ?_
      rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, Nat.cast_sub hf]
      linarith [Nat.floor_le (exp_pos b).le, Nat.lt_floor_add_one (exp a)]
    have h3 : 0 ≤ exp (-a) - exp (-b) := sub_nonneg.2 (exp_le_exp.2 (by linarith))
    have h4 : |hh b - hh a| ≤ (exp b - exp a + 1) * exp (-b) + exp a * (exp (-a) - exp (-b)) := by
      rw [show hh b - hh a = (Mx (exp b) - Mx (exp a)) * exp (-b) - Mx (exp a) * (exp (-a) - exp (-b)) by unfold hh; ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg h3]
      gcongr; exact Mx_abs (exp_pos _).le
    have h5 : (exp b - exp a + 1) * exp (-b) + exp a * (exp (-a) - exp (-b)) = 2 * (1 - exp (a - b)) + exp (-b) := by
      simp only [add_mul, sub_mul, mul_sub, one_mul, ← exp_add, add_neg_cancel, exp_zero, show a + -b = a - b by ring]; ring
    linarith [add_one_le_exp (a - b)]
  rcases le_total u t with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]; exact h1 h
  · rw [abs_sub_comm, abs_of_nonpos (sub_nonpos.2 h)]; linarith [h1 h, exp_le_exp.2 (show -u ≤ -t by linarith)]

lemma hh_meas : Measurable hh :=
  ((measurable_from_top (f := fun n : ℕ => ∑ k ∈ Icc 1 n, (moebius k : ℝ))).comp
    (Nat.measurable_floor.comp measurable_exp)).mul (by fun_prop)

lemma laplace {σ : ℝ} (w : ℝ) (hσ : 0 < σ) :
    𝓕 (fun u : ℝ => ((hh u * exp (-σ * u) : ℝ) : ℂ)) w = Gz (σ, w) := by
  set s : ℂ := 1 + σ + 2 * π * I * w with hs
  have hs1 : 1 < s.re := by simp [hs]; linarith
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs1; simp at hs1; linarith
  have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, ‖(moebius k : ℂ)‖) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) :=
    Asymptotics.isBigO_of_le _ fun n => by
      rw [rpow_one, norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _), norm_of_nonneg (by positivity)]
      exact (sum_le_sum (g := fun _ => (1 : ℝ)) fun k _ => by rw [norm_intCast]; exact mu_abs k).trans (by simp)
  have hLS : LSeries (fun n => (moebius n : ℂ)) s = (riemannZeta s)⁻¹ := by
    have h := LSeries_zeta_mul_Lseries_moebius hs1; rw [LSeries_zeta_eq_riemannZeta hs1] at h
    exact eq_inv_of_mul_eq_one_right h
  set f : ℝ → ℂ := fun t => (∑ k ∈ Icc 1 ⌊t⌋₊, (moebius k : ℂ)) * (t : ℂ) ^ (-(s + 1))
  have h1 := LSeries_eq_mul_integral' (fun n => (moebius n : ℂ)) zero_le_one hs1 hO
  rw [hLS, ← exp_zero, ← integral_comp_exp_Ioi f 0] at h1
  rw [fourier_real_eq_integral_exp_smul, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ici 0)
    fun v hv => by rw [hh_neg (by simpa using hv)]; simp, integral_Ici_eq_integral_Ioi]
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun v => exp v • f (exp v)) fun v _ => by
    have hM : (∑ k ∈ Icc 1 ⌊exp v⌋₊, (moebius k : ℂ)) = ((Mx (exp v) : ℝ) : ℂ) := by unfold Mx; push_cast; rfl
    simp only [f, hM, cpow_def_of_ne_zero (by exact_mod_cast (exp_pos v).ne' : ((exp v : ℝ) : ℂ) ≠ 0),
      ← ofReal_log (exp_pos v).le, log_exp, hh, smul_eq_mul, real_smul]; push_cast
    rw [mul_left_comm (Complex.exp _), mul_left_comm (Complex.exp _), mul_assoc]
    simp only [← Complex.exp_add, hs]; congr 2; ring]
  simp only [Gz, abs_of_pos hσ, ← hs, qz, if_neg (show s ≠ 1 from fun h => by rw [h] at hs1; simp at hs1), h1]
  field_simp

lemma hh_lim : Tendsto hh atTop (𝓝 0) := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hφc := φ.hasCompactSupport.comp_left ofReal_zero
  let F : SchwartzMap ℝ ℂ := hφc.toSchwartzMap (ofRealCLM.contDiff.comp (φ.contDiff (n := ⊤)))
  set K : ℝ → ℂ := 𝓕 (F : ℝ → ℂ) with hKdef
  have hKS : K = ((𝓕 F : SchwartzMap ℝ ℂ) : ℝ → ℂ) := (SchwartzMap.fourier_coe F).symm
  have hKi : Integrable K := hKS ▸ (𝓕 F).integrable
  have hK1 : Integrable (fun v : ℝ => |v| * ‖K v‖) := by
    have := (𝓕 F).integrable_pow_mul volume 1; rw [hKS]; simpa using this
  have hKint : ∫ v, K v = 1 := by
    have h := congrFun (F.continuous.fourierInv_fourier_eq F.integrable hKi) 0
    rw [fourierInv_eq] at h; simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul] at h
    exact h.trans (by show ((φ 0 : ℝ) : ℂ) = 1; rw [φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)]; simp)
  set B0 := ∫ v, ‖K v‖; set B1 := ∫ v, |v| * ‖K v‖
  have hB1n : 0 ≤ B1 := integral_nonneg fun _ => by positivity
  let g (σ u : ℝ) : ℂ := ((hh u * exp (-σ * u) : ℝ) : ℂ)
  have hg_bd : ∀ {σ u : ℝ}, ‖hh u * exp (-σ * u)‖ ≤ (Set.Ici 0).indicator (fun u => exp (-σ * u)) u := fun {σ u} => by
    by_cases hu : 0 ≤ u
    · rw [Set.indicator_of_mem (Set.mem_Ici.2 hu), norm_mul, norm_eq_abs, norm_of_nonneg (exp_pos _).le]
      exact mul_le_of_le_one_left (exp_pos _).le (hh_abs u)
    · rw [hh_neg (not_le.1 hu), zero_mul, norm_zero]; exact Set.indicator_nonneg (fun _ _ => (exp_pos _).le) _
  rw [tendsto_zero_iff_abs_tendsto_zero, Metric.tendsto_atTop']
  intro ε hε
  set L : ℝ := 4 * (B1 + 1) / ε
  have hL : 0 < L := by positivity
  have hL2 : 2 * B1 / L < ε / 2 := by
    rw [div_lt_iff₀ hL, show ε / 2 * L = 2 * B1 + 2 by simp only [L]; field_simp; ring]; linarith
  have hscale : Tendsto (fun t : ℝ => ∫ v : ℝ, (hh (t + v / L) : ℂ) * K v) atTop (𝓝 0) := by
    set ψL : ℝ → ℂ := fun w => ((φ (w * L⁻¹) : ℝ) : ℂ)
    have hLs : HasCompactSupport ψL := hφc.comp_homeomorph (Homeomorph.mulRight₀ L⁻¹ (inv_ne_zero hL.ne'))
    refine ((zero_at_infty_fourier (fun w : ℝ => ψL w * Gz (0, w))).comp
      (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)).congr fun t => Eq.symm ?_
    set ψt : ℝ → ℂ := fun w => Complex.exp (2 * π * I * t * w) * ψL w
    set KL : ℝ → ℂ := fun u => L * K (L * (u - t))
    have hψtc : Continuous ψt := Continuous.mul (by fun_prop) ((continuous_ofReal.comp φ.continuous).comp (by fun_prop))
    have hψti : Integrable ψt := hψtc.integrable_of_hasCompactSupport hLs.mul_left
    have hF : ∀ u : ℝ, 𝓕 ψt u = KL u := fun u => by
      simp only [KL, hKdef, fourier_real_eq_integral_exp_smul]
      have hdiv := Measure.integral_comp_div
        (fun w : ℝ => Complex.exp (((-2 * π * w * (L * (u - t)) : ℝ) : ℂ) * I) • (F w : ℂ)) L
      rw [abs_of_pos hL, real_smul] at hdiv; rw [← hdiv]; congr 1; funext w
      simp only [ψt, ψL, F, smul_eq_mul, div_eq_mul_inv]; rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; have : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
      field_simp; ring
    have hKt := ((hKi.comp_mul_left' hL.ne').comp_sub_right t).const_mul (L : ℂ)
    let sg : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have hsg0 : Tendsto sg atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hsgp : ∀ n, 0 < sg n := fun n => by positivity
    have L1 := tendsto_integral_of_dominated_convergence (F := fun n u => g (sg n) u * KL u)
      (f := fun u => (hh u : ℂ) * KL u) (fun u => ‖KL u‖)
      (fun n => (measurable_ofReal.comp (hh_meas.mul (by fun_prop))).aestronglyMeasurable.mul hKt.aestronglyMeasurable)
      hKt.norm (fun n => .of_forall fun u => by
        rw [norm_mul, norm_real]; refine mul_le_of_le_one_left (norm_nonneg _) (hg_bd.trans ?_)
        by_cases hu : 0 ≤ u
        · rw [Set.indicator_of_mem (Set.mem_Ici.2 hu)]; exact exp_le_one_iff.2 (by nlinarith [hsgp n])
        · simp [Set.indicator_of_notMem (show u ∉ Set.Ici 0 from hu)])
      (.of_forall fun u => Tendsto.mul_const _ <| (continuous_ofReal.tendsto _).comp <| by
        simpa using ((hsg0.neg.mul_const u).rexp).const_mul (hh u))
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hLs.isCompact).exists_bound_of_continuousOn Gz_cont.continuousOn
    have L2 := tendsto_integral_of_dominated_convergence (F := fun n w => ψt w * Gz (sg n, w))
      (f := fun w => ψt w * Gz (0, w)) (fun w => ‖ψt w‖ * C)
      (fun n => (hψtc.mul (Gz_cont.comp (by fun_prop))).aestronglyMeasurable) (hψti.norm.mul_const C)
      (fun n => .of_forall fun w => by
        rw [norm_mul]; by_cases hw : w ∈ tsupport ψL
        · exact mul_le_mul_of_nonneg_left (hC (sg n, w)
            ⟨⟨(hsgp n).le, div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ n by positivity]) (by positivity)⟩, hw⟩) (norm_nonneg _)
        · simp [ψt, image_eq_zero_of_notMem_tsupport hw])
      (.of_forall fun w => Tendsto.const_mul _ <| (Gz_cont.tendsto (0, w)).comp (hsg0.prodMk_nhds tendsto_const_nhds))
    have heq : ∫ v : ℝ, (hh (t + v / L) : ℂ) * K v = ∫ u : ℝ, (hh u : ℂ) * KL u := by
      have e := Measure.integral_comp_div (fun v : ℝ => (hh (t + v) : ℂ) * K (L * v)) L
      simp only [mul_div_cancel₀ _ hL.ne', abs_of_pos hL, real_smul] at e
      rw [e, ← integral_const_mul, ← integral_sub_right_eq_self (fun v : ℝ => (L : ℂ) * ((hh (t + v) : ℂ) * K (L * v))) t]
      congr 1; ext; simp [KL]; ring
    rw [heq, tendsto_nhds_unique L1 (L2.congr fun n => Eq.symm <| by
      have hi : IntegrableOn (fun u : ℝ => exp (-sg n * u)) (Set.Ici 0) := by
        rw [integrableOn_Ici_iff_integrableOn_Ioi]; exact integrableOn_exp_mul_Ioi (neg_neg_of_pos (hsgp n)) 0
      have hg : Integrable (g (sg n)) := Integrable.ofReal <| (hi.integrable_indicator measurableSet_Ici).mono'
        (hh_meas.mul (by fun_prop)).aestronglyMeasurable (.of_forall fun _ => hg_bd)
      have hflip : ∫ u, 𝓕 ψt u • g (sg n) u = ∫ w, ψt w • 𝓕 (g (sg n)) w := by
        simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ) (μ := volume)
          (ν := volume) continuous_fourierChar continuous_inner hψti hg)
      simp only [hF, smul_eq_mul, g, laplace _ (hsgp n)] at hflip
      rw [← hflip]; congr 1; funext u; ring), Function.comp_apply, fourier_real_eq_integral_exp_smul]
    congr 1; funext w; simp only [ψt, smul_eq_mul]; rw [mul_assoc]; congr 2; push_cast; ring
  obtain ⟨T, hT⟩ := ((show Tendsto (fun t : ℝ => ‖∫ v : ℝ, (hh (t + v / L) : ℂ) * K v‖ + exp (-t) * B0) atTop (𝓝 0) by
    simpa using hscale.norm.add (tendsto_exp_neg_atTop_nhds_zero.mul_const B0)).eventually
    (gt_mem_nhds (by positivity : 0 < ε / 2))).exists_forall_of_atTop
  refine ⟨T, fun t ht => ?_⟩
  have a12 := hT t ht.le
  rw [dist_zero_right, norm_eq_abs, Function.comp_apply, abs_abs]
  set J : ℂ := ∫ v : ℝ, (hh (t + v / L) : ℂ) * K v
  have hhi : Integrable (fun v : ℝ => (hh (t + v / L) : ℂ) * K v) :=
    hKi.bdd_mul (c := 1) (measurable_ofReal.comp (hh_meas.comp (by fun_prop))).aestronglyMeasurable
      (.of_forall fun _ => by rw [norm_real]; exact hh_abs _)
  have hJ : ‖(hh t : ℂ) - J‖ ≤ 2 * B1 / L + exp (-t) * B0 := by
    dsimp only [J]
    rw [show (hh t : ℂ) = ∫ v : ℝ, (hh t : ℂ) * K v by rw [integral_const_mul, hKint, mul_one],
      ← integral_sub (hKi.const_mul _) hhi]
    refine (norm_integral_le_of_norm_le ((hK1.const_mul (2 / L)).add (hKi.norm.const_mul (exp (-t))))
      (.of_forall fun v => ?_)).trans_eq ?_
    · rw [← sub_mul, norm_mul, ← ofReal_sub, norm_real, norm_eq_abs, Pi.add_apply]
      have := hh_osc (t + v / L) t
      rw [show t - (t + v / L) = -(v / L) by ring, abs_neg, abs_div, abs_of_pos hL] at this
      exact (mul_le_mul_of_nonneg_right this (norm_nonneg (K v))).trans_eq (by ring)
    · simp only [Pi.add_apply]; rw [integral_add (hK1.const_mul _) (hKi.norm.const_mul _), integral_const_mul, integral_const_mul]; ring
  have h3 := norm_add_le ((hh t : ℂ) - J) J; rw [sub_add_cancel, norm_real, norm_eq_abs] at h3; linarith

lemma zeta_eq_tsum (s : ℕ) (hs : 2 ≤ s) : Z s = ∑' m : ℕ, 1 / (m : ℝ) ^ s := by
  rw [(summable_one_div_nat_pow.2 (by omega : 1 < s)).tsum_eq_zero_add]
  simp [Z, OMA.S_oeis_a084302.zeta, zero_pow (by omega : s ≠ 0)]

lemma mu_tsum : ∑' m : ℕ, (moebius m : ℝ) * (1 / (m : ℝ) ^ 2) = (Z 2)⁻¹ := by
  have eL : ∀ f : AF, LSeries (fun n => (f n : ℂ)) 2 = ((∑' m : ℕ, (f m : ℝ) * (1 / (m : ℝ) ^ 2) : ℝ) : ℂ) := fun f => by
    rw [ofReal_tsum]; unfold LSeries; refine tsum_congr fun m => ?_
    rcases eq_or_ne m 0 with rfl | hm; · simp
    rw [LSeries.term_of_ne_zero hm, cpow_ofNat]; push_cast; ring
  have h1 := LSeries_zeta_mul_Lseries_moebius (s := 2) (by norm_num)
  have eZ : LSeries (fun n => (zeta n : ℂ)) 2 = (Z 2 : ℂ) := by
    rw [show (fun n => (zeta n : ℂ)) = fun n => (ζZ n : ℂ) by ext; simp [ζZ], eL, zeta_eq_tsum 2 le_rfl]
    congr 1; exact tsum_congr fun m => by by_cases hm : m = 0 <;> simp [ζZ, zeta_apply, hm]
  rw [eZ, eL moebius, ← ofReal_mul] at h1
  exact eq_inv_of_mul_eq_one_right (by exact_mod_cast h1)

def pconv (e : ℕ) (g h : AF) : AF :=
  ⟨fun n => ∑ m ∈ n.divisors, if m ^ e ∣ n then g m * h (n / m ^ e) else 0, by simp⟩

open Nat in
lemma pconv_mult (e : ℕ) {g h : AF} (hg : g.IsMultiplicative) (hh : h.IsMultiplicative) :
    (pconv e g h).IsMultiplicative := by
  refine ⟨by simp [pconv, hg.1, hh.1], fun {m n} hmn => ?_⟩
  rcases eq_or_ne m 0 with rfl | hm; · simp
  rcases eq_or_ne n 0 with rfl | hn; · simp
  show ∑ d ∈ (m * n).divisors, _ = (∑ a ∈ m.divisors, _) * (∑ b ∈ n.divisors, _)
  rw [sum_mul_sum, ← sum_product']; symm
  refine sum_nbij' (fun x => x.1 * x.2) (fun d => (d.gcd m, d.gcd n))
    (fun ⟨a, b⟩ hx => by simp only [mem_product, mem_divisors] at hx ⊢; exact ⟨mul_dvd_mul hx.1.1 hx.2.1, mul_ne_zero hm hn⟩)
    (fun d _ => by simp [mem_divisors, gcd_dvd_right, hm, hn])
    (fun ⟨a, b⟩ hx => by
      simp only [mem_product, mem_divisors] at hx; ext <;> dsimp
      · rw [(hmn.symm.coprime_dvd_left hx.2.1).gcd_mul_right_cancel a, gcd_eq_left hx.1.1]
      · rw [(hmn.coprime_dvd_left hx.1.1).gcd_mul_left_cancel b, gcd_eq_left hx.2.1])
    (fun d hd => by rw [← hmn.gcd_mul d, gcd_eq_left (mem_divisors.1 hd).1])
    (fun ⟨a, b⟩ hx => by
      simp only [mem_product, mem_divisors] at hx
      have h1 := hmn.coprime_dvd_left hx.1.1; have h2 := hmn.symm.coprime_dvd_left hx.2.1
      have hiff : (a * b) ^ e ∣ m * n ↔ a ^ e ∣ m ∧ b ^ e ∣ n := by
        rw [mul_pow]; exact ⟨fun h => ⟨(h1.pow_left e).dvd_of_dvd_mul_right (dvd_of_mul_right_dvd h),
          (h2.pow_left e).dvd_of_dvd_mul_left (dvd_of_mul_left_dvd h)⟩, fun ⟨h1, h2⟩ => mul_dvd_mul h1 h2⟩
      by_cases ha : a ^ e ∣ m
      · by_cases hb : b ^ e ∣ n
        · rw [if_pos ha, if_pos hb, if_pos (hiff.2 ⟨ha, hb⟩), mul_pow, Nat.mul_div_mul_comm ha hb,
            hg.2 (h1.coprime_dvd_right hx.2.1),
            hh.2 ((hmn.coprime_dvd_left (div_dvd_of_dvd ha)).coprime_dvd_right (div_dvd_of_dvd hb))]; ring
        · simp [ha, hb, hiff]
      · simp [ha, hiff])

lemma pconv_pp {e p : ℕ} (hp : p.Prime) (g h : AF) (k : ℕ) :
    pconv e g h (p ^ k) = ∑ i ∈ range (k + 1), if e * i ≤ k then g (p ^ i) * h (p ^ (k - e * i)) else 0 := by
  show ∑ m ∈ (p ^ k).divisors, (if m ^ e ∣ p ^ k then g m * h (p ^ k / m ^ e) else 0) = _
  rw [Nat.sum_divisors_prime_pow hp]; refine sum_congr rfl fun i _ => ?_
  simp only [← pow_mul, mul_comm i e, Nat.pow_dvd_pow_iff_le_right hp.one_lt]
  split_ifs with hle
  · rw [Nat.pow_div hle hp.pos]
  · rfl

lemma pconv_lim {e : ℕ} (he : 2 ≤ e) (g h : AF) (hg : ∀ m, |(g m : ℝ)| ≤ 1) (hh : ∀ m, |(h m : ℝ)| ≤ 1)
    {c : ℝ} (hc : Tendsto (fun K : ℕ => (∑ j ∈ Icc 1 K, (h j : ℝ)) / K) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, (pconv e g h n : ℝ)) / N) atTop
      (𝓝 (∑' m : ℕ, (g m : ℝ) * (c / (m : ℝ) ^ e))) := by
  have he0 : e ≠ 0 := by omega
  set H : ℕ → ℝ := fun K => ∑ j ∈ Icc 1 K, (h j : ℝ)
  have hHb : ∀ K, |H K| ≤ K := fun K => (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum fun k _ => hh k).trans (by simp)
  refine (tendsto_tsum_of_dominated_convergence
    (f := fun N m => if m ∈ Icc 1 N then (g m : ℝ) * (H (N / m ^ e) / N) else (0 : ℝ))
    (g := fun m => (g m : ℝ) * (c / (m : ℝ) ^ e)) (bound := fun m : ℕ => 1 / (m : ℝ) ^ e)
    (summable_one_div_nat_pow.2 (by omega)) (fun m => ?_) (.of_forall fun N m => ?_)).congr fun N => ?_
  · rcases eq_or_ne m 0 with rfl | hm; · simp [zero_pow he0]
    have hdiv := Nat.tendsto_div_const_atTop (n := m ^ e) (pow_ne_zero e hm)
    have hdl := ((tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := 1 / ((m ^ e : ℕ) : ℝ))
      (by have := pow_pos (Nat.pos_of_ne_zero hm) e; positivity)).comp
      tendsto_natCast_atTop_atTop).congr (f₂ := fun N : ℕ => ((N / m ^ e : ℕ) : ℝ) / N) fun N => by
        simp only [Function.comp_apply]; rw [one_div_mul_eq_div, Nat.floor_div_natCast, Nat.floor_natCast]
    have h2 := ((hc.comp hdiv).mul hdl).const_mul (g m : ℝ)
    rw [mul_one_div, Nat.cast_pow] at h2; refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop m, hdiv.eventually_gt_atTop 0] with N h3 h4
    rw [if_pos (mem_Icc.2 ⟨Nat.pos_of_ne_zero hm, h3⟩)]
    have : ((N / m ^ e : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h4.ne'
    simp only [Function.comp_apply, H]; field_simp
  · split_ifs with h1
    · obtain ⟨hm1, hmN⟩ := mem_Icc.1 h1
      have hN : (0 : ℝ) < N := Nat.cast_pos.2 (lt_of_lt_of_le hm1 hmN)
      have hp : (0 : ℝ) < (m : ℝ) ^ e := pow_pos (Nat.cast_pos.2 hm1) e
      rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_div, abs_of_pos hN]
      refine (mul_le_of_le_one_left (by positivity) (hg _)).trans ?_
      rw [div_le_div_iff₀ hN hp, one_mul]
      exact (mul_le_mul_of_nonneg_right (hHb _) hp.le).trans (by exact_mod_cast Nat.div_mul_le_self N (m ^ e))
    · simp
  · rw [tsum_eq_sum (s := Icc 1 N) (fun m hm => if_neg hm),
      sum_congr rfl fun m hm => by rw [if_pos hm, ← mul_div_assoc], ← sum_div]
    congr 1; symm
    trans ∑ n ∈ Icc 1 N, ∑ m ∈ Icc 1 N, if m ^ e ∣ n then (g m : ℝ) * (h (n / m ^ e) : ℝ) else 0
    · refine sum_congr rfl fun n hn => ?_
      show ((∑ m ∈ n.divisors, if m ^ e ∣ n then g m * h (n / m ^ e) else 0 : ℤ) : ℝ) = _
      push_cast; simp only [← sum_filter]; refine sum_congr ?_ fun _ _ => rfl
      ext m; simp only [mem_filter, Nat.mem_divisors, mem_Icc]; obtain ⟨hn1, hn2⟩ := mem_Icc.1 hn
      exact ⟨fun ⟨⟨hd, _⟩, hde⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd hn1, (Nat.le_of_dvd hn1 hd).trans hn2⟩, hde⟩,
        fun ⟨_, hde⟩ => ⟨⟨(dvd_pow_self m he0).trans hde, by omega⟩, hde⟩⟩
    · rw [sum_comm]; refine sum_congr rfl fun m hm => ?_
      rw [← sum_filter, ← mul_sum]; dsimp only [H]; congr 1
      have hme := Nat.one_le_pow e m (mem_Icc.1 hm).1
      refine sum_nbij' (· / m ^ e) (m ^ e * ·)
        (fun n hn => by simp only [mem_filter, mem_Icc] at hn ⊢; exact ⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) hme, Nat.div_le_div_right hn.1.2⟩)
        (fun j hj => by simp only [mem_filter, mem_Icc] at hj ⊢; exact ⟨⟨Nat.mul_pos hme hj.1, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hme).1 hj.2⟩, dvd_mul_right _ _⟩)
        (fun n hn => Nat.mul_div_cancel' (mem_filter.1 hn).2) (fun j _ => Nat.mul_div_cancel_left j hme) fun _ _ => rfl

def chi (k : ℕ) : ℤ := if k % 3 = 0 then 0 else if k % 3 = 1 then 1 else -1

def fA : AF := ⟨fun n => if n = 0 then 0 else chi (sigma 0 n), by simp⟩

lemma moebius_pp0 {p j : ℕ} (hp : p.Prime) (hj : 2 ≤ j) : moebius (p ^ j) = 0 := by
  rw [moebius_apply_prime_pow hp (by omega), if_neg (by omega)]

lemma fA_mult : fA.IsMultiplicative := by
  refine ⟨by simp [fA, chi], fun {m n} hmn => ?_⟩
  rcases eq_or_ne m 0 with rfl | hm; · simp
  rcases eq_or_ne n 0 with rfl | hn; · simp
  simp only [fA, coe_mk, hm, hn, mul_ne_zero hm hn, ↓reduceIte, isMultiplicative_sigma.map_mul_of_coprime hmn]
  rcases (by omega : sigma 0 m % 3 = 0 ∨ sigma 0 m % 3 = 1 ∨ sigma 0 m % 3 = 2) with h | h | h <;>
    rcases (by omega : sigma 0 n % 3 = 0 ∨ sigma 0 n % 3 = 1 ∨ sigma 0 n % 3 = 2) with h' | h' | h' <;>
    simp [chi, Nat.mul_mod, h, h']

lemma mu2_eq : μ2 = pconv 2 moebius ζZ := by
  have hm := isMultiplicative_moebius
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ (hm.pmul hm) _ (pconv_mult 2 hm isMultiplicative_zeta.natCast)]
  intro p k hp; rw [pconv_pp hp, pmul_apply]
  have hz1 : ∀ j, ζZ (p ^ j) = 1 := fun j => by simp [ζZ, zeta_apply, hp.ne_zero]
  match k with
  | 0 => simp
  | 1 => simp [hz1, sum_range_succ, moebius_apply_prime hp]
  | k + 2 =>
    rw [moebius_pp0 hp (by omega), mul_zero, ← sum_subset (s₁ := {0, 1}) (by intro x hx; simp at hx ⊢; omega)]
    · simp [hz1, moebius_apply_prime hp]
    · intro i _ hi; split_ifs with hle
      · rw [moebius_pp0 hp (by simp at hi; omega), zero_mul]
      · rfl

lemma eq_pconv3 {f h : AF} (hf : f.IsMultiplicative) (hh : h.IsMultiplicative)
    (h0 : ∀ {p j : ℕ}, p.Prime → 2 ≤ j → h (p ^ j) = 0)
    (hp : ∀ {p k : ℕ}, p.Prime → f (p ^ k) = h (p ^ (k % 3))) : f = pconv 3 ζZ h := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ hf _ (pconv_mult 3 isMultiplicative_zeta.natCast hh)]
  intro p k hpr; rw [hp hpr, pconv_pp hpr, sum_eq_single (k / 3)]
  · rw [if_pos (by omega), show k - 3 * (k / 3) = k % 3 by omega,
      show ζZ (p ^ (k / 3)) = 1 by simp [ζZ, zeta_apply, hpr.ne_zero], one_mul]
  · intro i hi hne; split_ifs with hle
    · rw [h0 hpr (by omega), mul_zero]
    · rfl
  · intro hmem; exact absurd (mem_range.2 (by omega)) hmem

lemma fA_pp_mu {p k : ℕ} (hp : p.Prime) : fA (p ^ k) = moebius (p ^ (k % 3)) := by
  simp only [fA, coe_mk, pow_ne_zero k hp.ne_zero, ↓reduceIte, sigma_zero_apply, Nat.divisors_prime_pow hp, card_map, card_range]
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h
  · simp [chi, show (k + 1) % 3 = 1 by omega, h]
  · simp [chi, show (k + 1) % 3 = 2 by omega, h, moebius_apply_prime hp]
  · rw [h, moebius_pp0 hp le_rfl]; simp [chi, show (k + 1) % 3 = 0 by omega]

end A084302

open A084302 Finset Filter Topology ArithmeticFunction Real in
theorem OMA.solution : type_of% @OMA.S_oeis_a084302.main := by
  classical
  have mu_lim : Tendsto (fun K : ℕ => (∑ j ∈ Icc 1 K, (moebius j : ℝ)) / K) atTop (𝓝 0) := by
    refine ((hh_lim.comp tendsto_log_atTop).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    simp only [Function.comp_apply, hh, Mx, exp_neg, exp_log (Nat.cast_pos.2 hK), Nat.floor_natCast, div_eq_mul_inv]
  have hz_abs : ∀ m, |(ζZ m : ℝ)| ≤ 1 := fun m => by by_cases hm : m = 0 <;> simp [ζZ, zeta_apply, hm]
  have hm2_abs : ∀ m, |(μ2 m : ℝ)| ≤ 1 := fun m => by
    rw [pmul_apply]; push_cast; rw [abs_mul]; exact mul_le_one₀ (mu_abs m) (abs_nonneg _) (mu_abs m)
  have hz_lim : Tendsto (fun K : ℕ => (∑ j ∈ Icc 1 K, (ζZ j : ℝ)) / K) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_gt_atTop 0] with K hK
      rw [sum_congr rfl fun j hj => show (ζZ j : ℝ) = 1 by simp [ζZ, zeta_apply, (show j ≠ 0 by have := (mem_Icc.1 hj).1; omega)]]
      simp [(Nat.cast_pos.2 hK).ne']
  have sf_lim := pconv_lim (e := 2) le_rfl moebius ζZ mu_abs hz_abs hz_lim
  rw [← mu2_eq, mu_tsum] at sf_lim
  have f_lim := pconv_lim (e := 3) (by norm_num) ζZ moebius hz_abs mu_abs mu_lim
  rw [← eq_pconv3 fA_mult isMultiplicative_moebius moebius_pp0 fA_pp_mu] at f_lim
  simp only [zero_div, mul_zero, tsum_zero] at f_lim
  have g_lim := pconv_lim (e := 3) (by norm_num) ζZ μ2 hz_abs hm2_abs sf_lim
  rw [← eq_pconv3 (fA_mult.pmul fA_mult) (isMultiplicative_moebius.pmul isMultiplicative_moebius)
      (fun hp hj => by rw [pmul_apply, moebius_pp0 hp hj, zero_mul]) (fun hp => by simp [pmul_apply, fA_pp_mu hp]),
    show ∑' m : ℕ, (ζZ m : ℝ) * ((Z 2)⁻¹ / (m : ℝ) ^ 3) = Z 3 / Z 2 by
    rw [zeta_eq_tsum 3 (by norm_num), div_eq_mul_inv, mul_comm, ← tsum_mul_left]
    exact tsum_congr fun m => by by_cases hm : m = 0 <;> simp [ζZ, zeta_apply, hm]; ring] at g_lim
  have sq_small : Tendsto (fun N : ℕ => (((Icc 1 N).filter (fun n => ∃ s, s ^ 2 = n)).card : ℝ) / N) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => by positivity) ?_
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have h3 : (((Icc 1 N).filter (fun n => ∃ s, s ^ 2 = n)).card : ℝ) ≤ sqrt N :=
      le_trans (by exact_mod_cast ((card_le_card (t := (Icc 1 (Nat.sqrt N)).image (· ^ 2)) fun n hn => by
        obtain ⟨h1, s, rfl⟩ := mem_filter.1 hn; obtain ⟨h2, h3⟩ := mem_Icc.1 h1
        exact mem_image.2 ⟨s, mem_Icc.2 ⟨Nat.pos_of_ne_zero fun h => by simp [h] at h2, Nat.le_sqrt'.2 h3⟩, rfl⟩).trans
        card_image_le).trans_eq (by simp)) nat_sqrt_le_real_sqrt
    simp only [Function.comp_apply]; rw [div_le_div_iff₀ hN0 (sqrt_pos.2 hN0)]; nlinarith [mul_self_sqrt hN0.le]
  have h := (g_lim.const_mul 3).add f_lim
  rw [add_zero, mul_div_assoc'] at h
  have hd := squeeze_zero_norm (f := fun N : ℕ => (∑ n ∈ Icc 1 N, ((OMA.S_oeis_a084302.a n : ℝ) -
      (3 * ((fA.pmul fA) n : ℝ) + (fA n : ℝ)))) / (N : ℝ)) (fun N => ?_) (by simpa using sq_small.const_mul 10)
  · simpa using (hd.add h).congr fun N => by simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum]; ring
  · rw [norm_div, norm_natCast, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (Nat.cast_nonneg N)
    refine (sum_le_sum fun n hn => show ‖_‖ ≤ if ∃ s, s ^ 2 = n then (10 : ℝ) else 0 by
      have hn0 : n ≠ 0 := by have := (mem_Icc.1 hn).1; omega
      have hsq : n.divisors.card % 2 = 1 → ∃ s, s ^ 2 = n := fun ho => by
        by_contra hcon; push Not at hcon
        have h0 : ∑ _d ∈ n.divisors, (1 : ZMod 2) = 0 :=
          sum_involution (fun d _ => n / d) (fun _ _ => by decide)
            (fun d hd _ he => hcon d (by have := Nat.mul_div_cancel' (Nat.mem_divisors.1 hd).1; rwa [he, ← sq] at this))
            (fun d hd => Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.1 hd).1, hn0⟩)
            (fun d hd => Nat.div_div_self (Nat.mem_divisors.1 hd).1 hn0)
        rw [sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h0; omega
      rw [pmul_apply, Int.cast_mul]; simp only [fA, coe_mk, hn0, ↓reduceIte, sigma_zero_apply]
      unfold OMA.S_oeis_a084302.a chi
      have h6 : n.divisors.card % 6 < 6 := Nat.mod_lt _ (by norm_num)
      have h3 : n.divisors.card % 3 = n.divisors.card % 6 % 3 := by omega
      have h2 : n.divisors.card % 2 = n.divisors.card % 6 % 2 := by omega
      rw [h2] at hsq; rw [h3]; generalize n.divisors.card % 6 = x at *
      by_cases hs : ∃ s, s ^ 2 = n
      · rw [if_pos hs]; interval_cases x <;> norm_num
      · rw [if_neg hs]; interval_cases x <;> first | exact absurd (hsq rfl) hs | norm_num).trans_eq ?_
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
