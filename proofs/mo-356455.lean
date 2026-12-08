import OMAStatements.S_mo_356455
open MeasureTheory ProbabilityTheory Set OMA.S_mo_356455

universe u
namespace OMACountdown

abbrev I := ULift.{u} ℕ
abbrev E := NNReal × I.{u}

def flip (n : I.{u}) := if n = 0 then 1 else if n = 1 then 0 else n

@[simp] lemma flip_flip (n : I.{u}) : flip (flip n) = n := by
  by_cases h : n = 0
  · simp [h, flip]
  by_cases h' : n = 1
  · simp [h', flip]
  simp [flip, h, h']

noncomputable def stay (t : NNReal) (x : E.{u}) : E.{u} := (x.1 - t, x.2)
noncomputable def step (t : NNReal) (x : E.{u}) : E.{u} := (x.1 - t, flip x.2)

lemma ms (t : NNReal) : Measurable (stay.{u} t) :=
  Measurable.prodMk (continuous_fst.sub continuous_const).measurable measurable_snd

lemma mf (t : NNReal) : Measurable (step.{u} t) :=
  Measurable.prodMk (continuous_fst.sub continuous_const).measurable ((measurable_of_countable flip).comp measurable_snd)

noncomputable def p (t : NNReal) : NNReal := ⟨(1 + Real.exp (-(t : ℝ))) / 2, by positivity⟩
noncomputable def q (t : NNReal) : NNReal := ⟨(1 - Real.exp (-(t : ℝ))) / 2,
  div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.2))) (by norm_num)⟩

lemma p_real (t : NNReal) : (p t : ℝ) = (1 + Real.exp (-(t : ℝ))) / 2 := rfl
lemma q_real (t : NNReal) : (q t : ℝ) = (1 - Real.exp (-(t : ℝ))) / 2 := rfl

@[simp] lemma pq (t : NNReal) : p t + q t = 1 := by
  apply NNReal.eq
  rw [NNReal.coe_add, p_real, q_real, NNReal.coe_one]
  ring

noncomputable def K (t : NNReal) : Kernel E.{u} E.{u} where
  toFun x := (p t : ENNReal) • Measure.dirac (stay t x) + (q t : ENNReal) • Measure.dirac (step t x)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    exact (measurable_const.mul ((Kernel.deterministic (stay t) (ms t)).measurable_coe hA)).add
      (measurable_const.mul ((Kernel.deterministic (step t) (mf t)).measurable_coe hA))

lemma K_apply (t : NNReal) (x : E.{u}) : K t x = (p t : ENNReal) • Measure.dirac (stay t x) +
    (q t : ENNReal) • Measure.dirac (step t x) := rfl

instance markov (t : NNReal) : IsMarkovKernel (K.{u} t) where
  isProbabilityMeasure x := ⟨by rw [K_apply]; simp [← ENNReal.coe_add]⟩

lemma K_zero : K.{u} 0 = 1 := by
  apply Kernel.ext
  intro x
  rw [K_apply]
  have hp : p 0 = 1 := by apply Subtype.ext; norm_num [p]
  have hq : q 0 = 0 := by apply Subtype.ext; norm_num [q]
  change _ = Measure.dirac x
  simp [hp, hq, stay]

lemma p_add (s t : NNReal) : p (s + t) = p s * p t + q s * q t := by
  apply NNReal.eq
  rw [p_real, NNReal.coe_add, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, p_real, p_real, q_real, q_real,
    neg_add, Real.exp_add]
  ring

lemma q_add (s t : NNReal) : q (s + t) = p s * q t + q s * p t := by
  apply NNReal.eq
  rw [q_real, NNReal.coe_add, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, p_real, p_real, q_real, q_real,
    neg_add, Real.exp_add]
  ring

lemma K_add (s t : NNReal) : K.{u} (s + t) = Kernel.comp (K t) (K s) := by
  apply Kernel.ext
  intro x
  ext A hA
  rw [Kernel.comp_apply' _ _ _ hA, K_apply s, lintegral_add_measure]
  simp only [lintegral_smul_measure, smul_eq_mul,
    lintegral_dirac' _ ((K t).measurable_coe hA)]
  simp only [K_apply, Measure.add_apply, Measure.smul_apply, smul_eq_mul, stay, step, tsub_tsub,
    flip_flip, p_add, q_add, ENNReal.coe_add, ENNReal.coe_mul]
  ring

lemma rev (t : NNReal) : (K.{u} t).IsReversible (Measure.dirac (0, 0) + Measure.dirac (0, 1)) := by
  classical
  intro A B hA hB
  rw [← lintegral_indicator hA, ← lintegral_indicator hB, lintegral_add_measure, lintegral_add_measure]
  simp only [lintegral_dirac, indicator_apply, K_apply, Measure.add_apply, Measure.smul_apply,
    smul_eq_mul, stay, step, flip, zero_tsub, if_pos, zero_ne_one, one_ne_zero]
  by_cases a : ((0, 0) : E.{u}) ∈ A <;> by_cases b : ((0, 1) : E.{u}) ∈ A <;>
    by_cases c : ((0, 0) : E.{u}) ∈ B <;> by_cases d : ((0, 1) : E.{u}) ∈ B <;>
    simp [a, b, c, d, hA, hB] <;> ring

noncomputable def trajectory (x : NNReal) (t : ℝ) : NNReal := ((x : ℝ) - t).toNNReal

lemma traj_meas (x : NNReal) : Measurable (trajectory x) := by
  unfold trajectory
  fun_prop

noncomputable def weighted (a : ℝ) (f : NNReal → ℝ) (x : NNReal) (t : ℝ) :=
  Real.exp (-a * t) * f (trajectory x t)

lemma weight_int {a : ℝ} (ha : 0 < a) {f : NNReal → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ z, |f z| ≤ M) (x : NNReal) :
    IntegrableOn (weighted a f x) (Ioi 0) volume := by
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).const_mul M).mono' ?_ ?_
  · exact ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
      (hf.comp (traj_meas x))).aestronglyMeasurable
  · filter_upwards with t
    rw [weighted, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (hM (trajectory x t)) (Real.exp_nonneg (-a * t))

lemma translate (g : ℝ → ℝ) (d : ℝ) :
    (∫ t in Ioi d, g t) = ∫ t in Ioi (0 : ℝ), g (t + d) := by
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.addRight d
  have he : Measure.map e volume = volume := (measurePreserving_add_right volume d).map_eq
  have hp : e ⁻¹' Ioi d = Ioi 0 := by
    ext t
    change (d < t + d) ↔ (0 < t)
    constructor <;> intro hh <;> linarith
  have hh := e.measurableEmbedding.setIntegral_map (μ := volume) g (Ioi d)
  rw [he, hp] at hh
  exact hh

lemma weight_bound {a : ℝ} (ha : 0 < a) {f : NNReal → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ z, |f z| ≤ M) (x : NNReal) : |∫ t in Ioi (0 : ℝ), weighted a f x t| ≤ M / a := by
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ), ‖weighted a f x t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (0 : ℝ), M * Real.exp (-a * t) := by
      apply integral_mono_ae (weight_int ha hf hM x).norm ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).const_mul M)
      filter_upwards with t
      rw [weighted, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM _) (Real.exp_nonneg _)
    _ = M / a := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr ha)]
      simp [div_eq_mul_inv]

lemma weight_diff {a : ℝ} (ha : 0 < a) {f : NNReal → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ z, |f z| ≤ M) (x y : NNReal) :
    |(∫ t in Ioi (0 : ℝ), weighted a f x t) - (∫ t in Ioi (0 : ℝ), weighted a f y t)| ≤
      2 * M * dist x y := by
  suffices H : ∀ x y : NNReal, y ≤ x →
      |(∫ t in Ioi (0 : ℝ), weighted a f x t) - (∫ t in Ioi (0 : ℝ), weighted a f y t)| ≤
        2 * M * dist x y by
    rcases le_total y x with h | h
    · exact H x y h
    · rw [abs_sub_comm, dist_comm]
      exact H y x h
  intro x y hyx
  let d := (x : ℝ) - (y : ℝ)
  have hd : 0 ≤ d := sub_nonneg.mpr hyx
  have hs : Ioc (0 : ℝ) d ∪ Ioi d = Ioi 0 := by
    ext t
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (hh | hh)
      · exact hh.1
      · exact hd.trans_lt hh
    · intro ht
      rcases le_or_gt t d with hh | hh
      · exact Or.inl ⟨ht, hh⟩
      · exact Or.inr hh
  have hb := weight_int ha hf hM x
  have hsplit := setIntegral_union (show Disjoint (Ioc (0 : ℝ) d) (Ioi d) from
    disjoint_left.mpr fun _ h₁ h₂ => (not_lt_of_ge h₁.2) h₂) measurableSet_Ioi
    (hb.mono_set (fun _ h => h.1)) (hb.mono_set (fun _ h => hd.trans_lt h))
  rw [hs, translate _ d] at hsplit
  have hshift : (fun t => weighted a f x (t + d)) =
      (fun t => Real.exp (-a * d) * weighted a f y t) := by
    funext t
    unfold weighted trajectory
    rw [show (x : ℝ) - (t + d) = (y : ℝ) - t by dsimp [d]; ring,
      mul_add, Real.exp_add]
    ring
  rw [hshift, integral_const_mul] at hsplit
  have hi : |∫ t in Ioc (0 : ℝ) d, weighted a f x t| ≤ M * d := by
    simpa [Real.norm_eq_abs, Real.volume_real_Ioc, max_eq_left hd] using
      norm_setIntegral_le_of_norm_le_const (f := weighted a f x) (C := M) (μ := volume) (s := Ioc (0 : ℝ) d)
        (by simp [Real.volume_Ioc]) (fun t ht => by
          rw [weighted, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have ht' : 0 ≤ t := le_of_lt ht.1
          have hex : Real.exp (-a * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          simpa using mul_le_mul hex (hM (trajectory x t)) (abs_nonneg _) zero_le_one)
  have hcoef : |Real.exp (-a * d) - 1| ≤ a * d := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
    linarith [Real.add_one_le_exp (-a * d)]
  rw [hsplit, NNReal.dist_eq, abs_of_nonneg hd]
  set J := ∫ t in Ioi (0 : ℝ), weighted a f y t
  set T := ∫ t in Ioc (0 : ℝ) d, weighted a f x t
  rw [show T + Real.exp (-a * d) * J - J = T + (Real.exp (-a * d) - 1) * J by ring]
  calc
    _ ≤ |T| + |(Real.exp (-a * d) - 1) * J| := abs_add_le _ _
    _ ≤ M * d + (a * d) * (M / a) := by
      rw [abs_mul]
      exact add_le_add hi (mul_le_mul hcoef (weight_bound ha hf hM y) (abs_nonneg _) (by positivity))
    _ = _ := by field_simp; ring

lemma P_formula (t : NNReal) (f : E.{u} → ℝ) (x : E.{u}) :
    semigroupApply K t f x = (p t : ℝ) * f (stay t x) + (q t : ℝ) * f (step t x) := by
  rw [semigroupApply, K_apply, integral_add_measure, integral_smul_measure, integral_smul_measure]
  · simp
  all_goals exact (integrable_dirac (by simp)).smul_measure (by simp)

noncomputable def avg (f : E.{u} → ℝ) (n : I.{u}) (x : NNReal) := (f (x,n) + f (x, flip n)) / 2
noncomputable def dev (f : E.{u} → ℝ) (n : I.{u}) (x : NNReal) := (f (x,n) - f (x, flip n)) / 2

lemma avg_meas {f : E.{u} → ℝ} (hf : Measurable f) (n : I.{u}) : Measurable (avg f n) :=
  ((hf.comp (measurable_id.prodMk measurable_const)).add
    (hf.comp (measurable_id.prodMk measurable_const))).div_const _

lemma dev_meas {f : E.{u} → ℝ} (hf : Measurable f) (n : I.{u}) : Measurable (dev f n) :=
  ((hf.comp (measurable_id.prodMk measurable_const)).sub
    (hf.comp (measurable_id.prodMk measurable_const))).div_const _

lemma avg_bound {f : E.{u} → ℝ} {M : ℝ} (hM : ∀ x, |f x| ≤ M) (n : I.{u}) (x : NNReal) : |avg f n x| ≤ M := by
  rw [avg, abs_le]
  have h := abs_le.mp (hM (x,n))
  have h' := abs_le.mp (hM (x,flip n))
  constructor <;> linarith

lemma dev_bound {f : E.{u} → ℝ} {M : ℝ} (hM : ∀ x, |f x| ≤ M) (n : I.{u}) (x : NNReal) : |dev f n x| ≤ M := by
  rw [dev, abs_le]
  have h := abs_le.mp (hM (x,n))
  have h' := abs_le.mp (hM (x,flip n))
  constructor <;> linarith

lemma integrand_eq (a : ℝ) (f : E.{u} → ℝ) (x : E.{u}) :
    EqOn (laplaceIntegrand K a f x)
      (fun t => weighted a (avg f x.2) x.1 t + weighted (a+1) (dev f x.2) x.1 t) (Ioi 0) := by
  intro t ht
  have ht' : 0 ≤ t := le_of_lt ht
  have htr : x.1 - t.toNNReal = trajectory x.1 t := by
    apply NNReal.eq
    rw [NNReal.coe_sub_def, Real.coe_toNNReal _ ht', trajectory, Real.coe_toNNReal']
  rw [laplaceIntegrand, P_formula]
  simp only [p_real, q_real, stay, step, htr, Real.coe_toNNReal _ ht', weighted, avg, dev]
  rw [show -(a + 1) * t = -a * t + -t by ring, Real.exp_add]
  ring

lemma f_sup {f : E.{u} → ℝ} (hf : BoundedMeasurable f) (x : E.{u}) : |f x| ≤ ↑(⨆ y : E.{u}, ‖f y‖₊) := by
  exact_mod_cast (le_ciSup hf.2 x)

lemma integrands {a : ℝ} (ha : 0 < a) {f : E.{u} → ℝ} (hf : BoundedMeasurable f) (x : E.{u}) :
    IntegrableOn (laplaceIntegrand K a f x) (Ioi 0) volume := by
  refine ((weight_int ha (avg_meas hf.1 x.2) (avg_bound (f_sup hf) x.2) x.1).add
    (weight_int (by positivity : 0 < a + 1) (dev_meas hf.1 x.2) (dev_bound (f_sup hf) x.2) x.1)).congr ?_
  exact (ae_restrict_mem measurableSet_Ioi).mono (fun t ht => (integrand_eq a f x ht).symm)

lemma R_formula {a : ℝ} (ha : 0 < a) {f : E.{u} → ℝ} (hf : BoundedMeasurable f) (x : E.{u}) :
    OMA.S_mo_356455.resolvent K a f x = (∫ t in Ioi (0 : ℝ), weighted a (avg f x.2) x.1 t) +
      (∫ t in Ioi (0 : ℝ), weighted (a+1) (dev f x.2) x.1 t) := by
  rw [OMA.S_mo_356455.resolvent, setIntegral_congr_fun measurableSet_Ioi (integrand_eq a f x)]
  exact integral_add (weight_int ha (avg_meas hf.1 x.2) (avg_bound (f_sup hf) x.2) x.1)
    (weight_int (by positivity : 0 < a + 1) (dev_meas hf.1 x.2) (dev_bound (f_sup hf) x.2) x.1)

lemma resolvents {a : ℝ} (ha : 0 < a) : ∃ C : NNReal, 0 < C ∧ ∀ f : E.{u} → ℝ,
    BoundedMeasurable f → HolderWith (C * (⨆ x : E.{u}, ‖f x‖₊)) 1 (OMA.S_mo_356455.resolvent K a f) := by
  let L : ℝ := 4 + 2 / a + 2 / (a + 1)
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L.toNNReal, Real.toNNReal_pos.mpr hL, fun f hf => LipschitzWith.holderWith ?_⟩
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  let M : NNReal := ⨆ w : E.{u}, ‖f w‖₊
  have hm : 0 ≤ (M : ℝ) := M.2
  rw [Real.dist_eq, NNReal.coe_mul, Real.coe_toNNReal _ hL.le]
  change |OMA.S_mo_356455.resolvent K a f x - OMA.S_mo_356455.resolvent K a f y| ≤ L * (M : ℝ) * dist x y
  by_cases hxy : x.2 = y.2
  · rw [R_formula ha hf x, R_formula ha hf y, ← hxy]
    let A := fun z => ∫ t in Ioi (0 : ℝ), weighted a (avg f x.2) z t
    let B := fun z => ∫ t in Ioi (0 : ℝ), weighted (a+1) (dev f x.2) z t
    change |A x.1 + B x.1 - (A y.1 + B y.1)| ≤ _
    rw [show A x.1 + B x.1 - (A y.1 + B y.1) = (A x.1 - A y.1) + (B x.1 - B y.1) by ring]
    have hA : |A x.1 - A y.1| ≤ 2 * (M : ℝ) * dist x.1 y.1 :=
      weight_diff ha (avg_meas hf.1 x.2) (avg_bound (f_sup hf) x.2) x.1 y.1
    have hB : |B x.1 - B y.1| ≤ 2 * (M : ℝ) * dist x.1 y.1 :=
      weight_diff (by positivity : 0 < a+1) (dev_meas hf.1 x.2) (dev_bound (f_sup hf) x.2) x.1 y.1
    have hdist : dist x.1 y.1 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_left _ _
    have hfour : 4 ≤ L := by dsimp [L]; linarith [show 0 ≤ 2/a by positivity, show 0 ≤ 2/(a+1) by positivity]
    calc
      _ ≤ |A x.1 - A y.1| + |B x.1 - B y.1| := abs_add_le _ _
      _ ≤ 4 * (M : ℝ) * dist x.1 y.1 := by linarith
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hfour hm) hdist dist_nonneg (by positivity)
  · have hd : 1 ≤ dist x y := by
      rw [Prod.dist_eq]
      apply le_trans _ (le_max_right _ _)
      rw [ULift.dist_eq, Nat.dist_eq]
      have hhxy : x.2.down ≠ y.2.down := fun h => hxy (ULift.down_injective h)
      rcases lt_or_gt_of_ne hhxy with hh | hh
      · have h : (x.2.down : ℝ) + 1 ≤ y.2.down := by exact_mod_cast hh
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have h : (y.2.down : ℝ) + 1 ≤ x.2.down := by exact_mod_cast hh
        rw [abs_of_nonneg (by linarith)]
        linarith
    have hR (z : E.{u}) : |OMA.S_mo_356455.resolvent K a f z| ≤ (M : ℝ) / a + (M : ℝ) / (a + 1) := by
      rw [R_formula ha hf z]
      exact (abs_add_le _ _).trans (add_le_add
        (weight_bound ha (avg_meas hf.1 z.2) (avg_bound (f_sup hf) z.2) z.1)
        (weight_bound (by positivity : 0 < a+1) (dev_meas hf.1 z.2) (dev_bound (f_sup hf) z.2) z.1))
    calc
      _ ≤ |OMA.S_mo_356455.resolvent K a f x| + |OMA.S_mo_356455.resolvent K a f y| := by
        rw [sub_eq_add_neg]
        simpa only [abs_neg] using abs_add_le (OMA.S_mo_356455.resolvent K a f x) (-OMA.S_mo_356455.resolvent K a f y)
      _ ≤ L * (M : ℝ) := by
        have hh := add_le_add (hR x) (hR y)
        dsimp [L]
        rw [add_mul, add_mul]
        have h1 : (2 / a) * (M : ℝ) = 2 * ((M : ℝ) / a) := by ring
        have h2 : (2 / (a + 1)) * (M : ℝ) = 2 * ((M : ℝ) / (a+1)) := by ring
        rw [h1, h2]
        linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hd

noncomputable def bad (x : E.{u}) : ℝ := ({0} : Set NNReal).indicator (fun _ => 1) x.1

lemma bad_bdd : BoundedMeasurable bad.{u} := by
  refine ⟨(measurable_const.indicator (measurableSet_singleton 0)).comp measurable_fst, ⟨1, ?_⟩⟩
  rintro _ ⟨x, rfl⟩
  simp only [bad, indicator_apply, mem_singleton_iff]
  split <;> simp

lemma P_bad (x : E.{u}) : semigroupApply K 1 bad x = if x.1 ≤ 1 then 1 else 0 := by
  have hh : (p 1 : ℝ) + (q 1 : ℝ) = 1 := by exact_mod_cast pq 1
  rw [P_formula]
  simp only [stay, step, bad, indicator_apply, mem_singleton_iff, tsub_eq_zero_iff_le]
  split <;> simp_all

lemma not_C : ¬ Continuous (semigroupApply K.{u} 1 bad) := by
  intro hc
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := ((1,0) : E.{u}))) 1 zero_lt_one
  let η : NNReal := (δ/2).toNNReal
  have hη : 0 < η := Real.toNNReal_pos.mpr (by positivity)
  have hd : dist ((1 + η, 0) : E.{u}) (1, 0) < δ := by
    rw [Prod.dist_eq]
    change max (dist (1 + η) (1 : NNReal)) (dist (0 : I.{u}) 0) < δ
    rw [dist_self, max_eq_left dist_nonneg, NNReal.dist_eq]
    simp only [NNReal.coe_add, NNReal.coe_one, add_sub_cancel_left]
    rw [Real.coe_toNNReal _ (by positivity), abs_of_nonneg (by positivity)]
    linarith
  have hh := h hd
  rw [P_bad, P_bad] at hh
  have hn : ¬ (1 + η : NNReal) ≤ 1 := not_le.mpr (lt_add_of_pos_right _ hη)
  simp [hn, Real.dist_eq] at hh

end OMACountdown

open OMACountdown

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356455.main) := by
  intro h
  obtain ⟨r, C, hr, _, hh⟩ := h (E := E) (Measure.dirac (0, 0) + Measure.dirac (0, 1)) K
    (fun _ => inferInstance) K_zero K_add (fun _ ha _ hf x => integrands ha hf x)
    (fun t _ => rev t) ⟨1, zero_lt_one, fun _ ha => resolvents ha⟩ 1 zero_lt_one bad bad_bdd
  exact not_C (hh.continuous hr)
