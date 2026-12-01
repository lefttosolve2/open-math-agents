import OMAStatements.S_mo_287569

open scoped Topology
open Filter Set MeasureTheory Asymptotics

namespace PoissonCounterexample

open Real

noncomputable def f (x : ℝ) : ℝ := exp (-1 * x) - 3 * exp (-2 * x) + 2 * exp (-4 * x)

lemma decay (m : ℕ) : f =O[atTop] (fun x : ℝ => x ^ (-(m : ℝ))) := by
  have h (a : ℝ) (ha : 0 < a) :=
    (isLittleO_exp_neg_mul_rpow_atTop ha (-(m : ℝ))).isBigO
  exact ((h 1 one_pos).sub ((h 2 (by norm_num)).const_mul_left 3)).add
    ((h 4 (by norm_num)).const_mul_left 2)

lemma near_zero : f =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ (1 : ℝ)) := by
  have hd : DifferentiableAt ℝ f 0 := by unfold f; fun_prop
  have h0 : f 0 = 0 := by norm_num [f]
  simpa only [h0, sub_zero, rpow_one] using hd.isBigO_sub.mono nhdsWithin_le_nhds

lemma scaled_integrals (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun x => f (a * x)) (Ioi 0) ∧
      (∫ x in Ioi (0 : ℝ), f (a * x)) = 0 := by
  let e (b : ℝ) (x : ℝ) := exp (-(b * a) * x)
  have h (b : ℝ) (hb : 0 < b) : IntegrableOn (e b) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (mul_pos hb ha)) 0
  have hval (b : ℝ) (hb : 0 < b) :
      (∫ x : ℝ in Ioi 0, e b x) = (b * a)⁻¹ := by
    unfold e
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr (mul_pos hb ha))]
    simp
  have h1 := h 1 one_pos
  have h2 : IntegrableOn (fun x => 3 * e 2 x) (Ioi 0) := (h 2 (by norm_num)).const_mul 3
  have h4 : IntegrableOn (fun x => 2 * e 4 x) (Ioi 0) := (h 4 (by norm_num)).const_mul 2
  have h12 : IntegrableOn (fun x => e 1 x - 3 * e 2 x) (Ioi 0) := h1.sub h2
  have heq : (fun x => f (a * x)) = fun x => (e 1 x - 3 * e 2 x) + 2 * e 4 x := by
    funext x
    simp only [f, e, neg_mul, mul_assoc]
  rw [heq]
  refine ⟨h12.add h4, ?_⟩
  calc
    _ = (∫ x in Ioi (0 : ℝ), e 1 x - 3 * e 2 x) +
          (∫ x in Ioi (0 : ℝ), 2 * e 4 x) := integral_add h12 h4
    _ = ((∫ x in Ioi (0 : ℝ), e 1 x) - (∫ x in Ioi (0 : ℝ), 3 * e 2 x)) +
          (∫ x in Ioi (0 : ℝ), 2 * e 4 x) := by rw [← integral_sub h1 h2]
    _ = 0 := by
      simp only [integral_const_mul, hval 1 one_pos, hval 2 (by norm_num), hval 4 (by norm_num)]
      field_simp
      ring

lemma geometric (x a : ℝ) (hx : 0 < x) (ha : 0 < a) :
    HasSum (fun n : ℕ => exp (-a * (((n : ℝ) + 1) * x)))
      (exp (-a * x) / (1 - exp (-a * x))) := by
  have hq : exp (-a * x) < 1 := exp_lt_one_iff.mpr (by nlinarith)
  have heq : (fun n : ℕ => exp (-a * (((n : ℝ) + 1) * x))) =
      fun n => exp (-a * x) * exp (-a * x) ^ n := by
    funext n
    rw [← exp_nat_mul, ← exp_add]
    congr 1
    ring
  rw [heq, div_eq_mul_inv]
  exact (hasSum_geometric_of_lt_one (exp_pos (-a * x)).le hq).mul_left _

noncomputable def summed (x : ℝ) : ℝ :=
  let q := exp (-x)
  q * (1 - q) / (1 + q + q ^ 2 + q ^ 3)

lemma summed_continuous : Continuous summed := by
  unfold summed
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro x
  positivity

lemma summed_pos {x : ℝ} (hx : 0 < x) : 0 < summed x := by
  have hq : exp (-x) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  unfold summed
  positivity

lemma summed_le {x : ℝ} : summed x ≤ exp (-x) := by
  unfold summed
  rw [div_le_iff₀ (by positivity)]
  have hq := exp_pos (-x)
  nlinarith [sq_nonneg (exp (-x)), pow_nonneg hq.le 3, pow_nonneg hq.le 4]

lemma series {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => f (((n : ℝ) + 1) * x)) (summed x) := by
  have h := ((geometric x 1 hx one_pos).sub
      ((geometric x 2 hx (by norm_num)).mul_left 3)).add
      ((geometric x 4 hx (by norm_num)).mul_left 2)
  change HasSum (fun n : ℕ => f (((n : ℝ) + 1) * x)) _ at h
  convert h using 1
  have hexp2 : exp (-2 * x) = exp (-x) ^ 2 := by
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  have hexp4 : exp (-4 * x) = exp (-x) ^ 4 := by
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hexp2, hexp4]
  simp only [summed, neg_mul, one_mul]
  generalize hq : exp (-x) = q
  have hpos : 0 < q := hq ▸ exp_pos _
  have hlt : q < 1 := hq ▸ exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have he2 : q ^ 2 < 1 := pow_lt_one₀ hpos.le hlt (by decide)
  have he4 : q ^ 4 < 1 := pow_lt_one₀ hpos.le hlt (by decide)
  field_simp [ne_of_gt (sub_pos.mpr hlt), ne_of_gt (sub_pos.mpr he2),
    ne_of_gt (sub_pos.mpr he4), show 1 + q + q ^ 2 + q ^ 3 ≠ 0 by positivity]
  ring

lemma summed_integral_pos : 0 < ∫ x in Ioi (0 : ℝ), summed x := by
  have hOn : IntegrableOn summed (Ioi (0 : ℝ)) := by
    refine (integrableOn_exp_neg_Ioi 0).mono' summed_continuous.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (summed_pos hx).le]
    exact summed_le
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] summed := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using (summed_pos hx).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hn hOn]
  have hset : Function.support summed ∩ Ioi (0 : ℝ) = Ioi 0 :=
    inter_eq_right.mpr (fun _ hx => (summed_pos hx).ne')
  rw [hset, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

end PoissonCounterexample

open PoissonCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287569.main) := by
  intro H
  obtain ⟨hi, hz⟩ := scaled_integrals 1 one_pos
  have heq := H f decay ⟨1, one_pos, near_zero⟩
    (by simpa only [one_mul] using hi) (by simpa only [one_mul] using hz)
  have hright : (∑' n : ℕ, ∫ x in Ioi (0 : ℝ), f (((n : ℝ) + 1) * x)) = 0 := by
    have hterm (n : ℕ) :=
      (scaled_integrals ((n : ℝ) + 1) (by positivity)).2
    simp_rw [hterm, tsum_zero]
  have hzero := heq.1.trans hright
  have he : (∫ x in Ioi (0 : ℝ), ∑' n : ℕ, f (((n : ℝ) + 1) * x)) =
      ∫ x in Ioi (0 : ℝ), summed x :=
    setIntegral_congr_fun measurableSet_Ioi fun _ hx => (series hx).tsum_eq
  rw [he] at hzero
  exact summed_integral_pos.ne' hzero
