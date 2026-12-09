import OMAStatements.S_mo_115719

open MeasureTheory ProbabilityTheory Finset Filter Topology Set
open scoped unitInterval
open OMA.S_mo_115719

namespace OMA

noncomputable def cost (b : Block) : ℝ := b.1 ^ 2 + ‖b.2‖ ^ 2

lemma cost_nonneg (b : Block) : 0 ≤ cost b := add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma cost_average (ν : Measure Bridge) [IsGaussian ν] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ w ∂law ν, ∀ᶠ n : ℕ in atTop, (∑ j ∈ range n, cost (w j)) ≤ M * n := by
  let μ : Measure Block := (gaussianReal 0 1).prod ν
  have hxm : Measurable cost := by unfold cost; fun_prop
  have he (i : ℕ) : MeasurePreserving (fun w : Sample => w i) (law ν) μ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i
  have hgauss : IsGaussian (gaussianReal 0 1) := inferInstance
  have ha : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
    have h := (IsGaussian.memLp_id (gaussianReal 0 1) 2 (by norm_num)).integrable_sq
    simpa [id_def] using h
  have hb : Integrable (fun b : Bridge => ‖b‖ ^ 2) ν := by
    have h := (IsGaussian.memLp_id ν 2 (by norm_num)).norm.integrable_sq
    simpa [id_def] using h
  have hi : Integrable cost μ :=
    ((measurePreserving_fst (μ := gaussianReal 0 1) (ν := ν)).integrable_comp_of_integrable ha).add
      ((measurePreserving_snd (μ := gaussianReal 0 1) (ν := ν)).integrable_comp_of_integrable hb)
  let X (i : ℕ) (w : Sample) := cost (w i)
  have hmap (i : ℕ) : Measure.map (X i) (law ν) = μ.map cost := by
    change Measure.map (cost ∘ (fun w : Sample => w i)) (law ν) = _
    rw [← Measure.map_map hxm (he i).measurable, (he i).map_eq]
  have hx (i : ℕ) : IdentDistrib (X i) (X 0) (law ν) (law ν) :=
    ⟨(hxm.comp (he i).measurable).aemeasurable, (hxm.comp (he 0).measurable).aemeasurable,
      (hmap i).trans (hmap 0).symm⟩
  have hind : iIndepFun X (law ν) := iIndepFun_infinitePi (fun _ => hxm)
  have hpw : Pairwise (fun i j => IndepFun (X i) (X j) (law ν)) := fun _ _ hij => hind.indepFun hij
  have h := strong_law_ae_real X ((he 0).integrable_comp_of_integrable hi) hpw hx
  let M := max 0 (∫ w, X 0 w ∂law ν) + 1
  refine ⟨M, by dsimp [M]; positivity, ?_⟩
  filter_upwards [h] with w hw
  have hM : (∫ w, X 0 w ∂law ν) < M := by dsimp [M]; linarith [le_max_right (0 : ℝ) (∫ w, X 0 w ∂law ν)]
  filter_upwards [hw.eventually (gt_mem_nhds hM), eventually_ge_atTop (1 : ℕ)] with n hn hn'
  exact ((div_lt_iff₀ (by exact_mod_cast (show 0 < n by omega) : 0 < (n : ℝ))).mp hn).le

lemma start_pos (ν : Measure Bridge) [IsGaussian ν] :
    ∀ᵐ w ∂law ν, 0 < ν.real (Metric.ball (w 0).2 (1/2)) := by
  let μ : Measure Block := (gaussianReal 0 1).prod ν
  have he : MeasurePreserving (fun w : Sample => w 0) (law ν) μ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => μ) 0
  have hs : ∀ᵐ b ∂ν, b ∈ ν.support := ν.support_mem_ae
  have hm : MeasurePreserving (fun w : Sample => (w 0).2) (law ν) ν :=
    (measurePreserving_snd (μ := gaussianReal 0 1) (ν := ν)).comp he
  filter_upwards [hm.quasiMeasurePreserving.ae hs] with w hw
  exact ENNReal.toReal_pos (ne_of_gt ((Measure.mem_support_iff_forall (w 0).2).mp hw _
    (Metric.ball_mem_nhds _ (by norm_num)))) (measure_ne_top _ _)

lemma radius_pos (ν : Measure Bridge) [IsGaussian ν] :
    ∃ R : ℝ, 0 ≤ R ∧ 0 < ν.real (Metric.closedBall 0 R) := by
  obtain ⟨b, hb⟩ := ν.nonempty_support (IsProbabilityMeasure.ne_zero ν)
  refine ⟨‖b‖+1, by positivity, ENNReal.toReal_pos ?_ (measure_ne_top _ _)⟩
  have h : Metric.closedBall (0 : Bridge) (‖b‖+1) ∈ 𝓝 b :=
    Filter.mem_of_superset (Metric.ball_mem_nhds b (by norm_num : (0:ℝ)<1)) (by
      intro c hc
      rw [Metric.mem_closedBall, dist_zero_right]
      have hh : ‖c-b‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hc
      have hn := norm_add_le (c-b) b
      rw [sub_add_cancel] at hn
      linarith)
  exact ne_of_gt ((Measure.mem_support_iff_forall b).mp hb _ h)

noncomputable def low (w : Sample) (R : ℝ) (j : ℕ) : ℝ := (w j).1 + 4 * (‖(w (j+1)).2‖ + R)

noncomputable def tube (w : Sample) (R : ℝ) (j : ℕ) : Set Block :=
  Ioc (low w R j) (low w R j + 1) ×ˢ
    (if j = 0 then Metric.ball (w 0).2 (1/2) else Metric.closedBall 0 R)

lemma tube_meas (w : Sample) (R : ℝ) (j : ℕ) : MeasurableSet (tube w R j) := by
  unfold tube
  refine measurableSet_Ioc.prod ?_
  split
  · exact Metric.isOpen_ball.measurableSet
  · exact Metric.isClosed_closedBall.measurableSet

lemma pin_bound (b c : Bridge) (t : unitInterval) : |pin b t - pin c t| ≤ 2 * ‖b-c‖ := by
  have ht := t.2.1
  have ht' := t.2.2
  have hi (u : unitInterval) : |b u-c u| ≤ ‖b-c‖ := by
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (b-c) u
  have hh (u : unitInterval) : -‖b-c‖ ≤ b u-c u ∧ b u-c u ≤ ‖b-c‖ := abs_le.mp (hi u)
  have ha := mul_le_mul_of_nonneg_left (hh 0).1 (sub_nonneg.mpr ht')
  have hb := mul_le_mul_of_nonneg_left (hh 0).2 (sub_nonneg.mpr ht')
  have hc := mul_le_mul_of_nonneg_left (hh 1).1 ht
  have hd := mul_le_mul_of_nonneg_left (hh 1).2 ht
  exact abs_le.mpr ⟨by unfold pin; linarith [(hh t).1], by unfold pin; linarith [(hh t).2]⟩

lemma tube_paths (w v : Sample) (R : ℝ) (hR : 0 ≤ R) (n : ℕ)
    (h : v ∈ Set.pi (↑(range n) : Set ℕ) (tube w R)) :
    ∀ j < n, ∀ t : unitInterval, path w j t - 1 ≤ path v j t := by
  have hmem (i : ℕ) (hi : i < n) := h i (show i ∈ (↑(range n) : Set ℕ) from mem_range.mpr hi)
  have hinc (i : ℕ) (hi : i < n) : (w i).1 + 4 * (‖(w (i+1)).2‖ + R) ≤ (v i).1 :=
    (hmem i hi).1.1.le
  have hinc' (i : ℕ) (hi : i < n) : (w i).1 ≤ (v i).1 :=
    le_trans (by linarith [norm_nonneg (w (i+1)).2]) (hinc i hi)
  have hsum (j : ℕ) (hj : j ≤ n) :
      (∑ i ∈ range j, (2:ℝ)^i*(w i).1) ≤ ∑ i ∈ range j, (2:ℝ)^i*(v i).1 := by
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hinc' i (lt_of_lt_of_le (mem_range.mp hi) hj)) (by positivity)
  intro j hj t
  have ht := mul_le_mul_of_nonneg_left (hinc' j hj) t.2.1
  cases j with
  | zero =>
    have hb := (hmem 0 hj).2
    simp only [ite_true, Metric.mem_ball, dist_eq_norm] at hb
    have hp := le_trans (le_abs_self _) (pin_bound (w 0).2 (v 0).2 t)
    rw [norm_sub_rev] at hp
    simp only [path, range_zero, sum_empty, pow_zero, one_mul, zero_add]
    linarith
  | succ k =>
    have hb := (hmem (k+1) hj).2
    simp only [Nat.succ_ne_zero, ite_false, Metric.mem_closedBall, dist_zero_right] at hb
    have hp := le_trans (le_abs_self _) (pin_bound (w (k+1)).2 (v (k+1)).2 t)
    have hnorm := norm_sub_le (w (k+1)).2 (v (k+1)).2
    have he := mul_le_mul_of_nonneg_left (hinc k (by omega)) (show 0 ≤ (2:ℝ)^k by positivity)
    have hpin : (2:ℝ)^(k+1) * ((t:ℝ)*(w (k+1)).1 + pin (w (k+1)).2 t) ≤
        (2:ℝ)^(k+1) * ((t:ℝ)*(v (k+1)).1 + pin (v (k+1)).2 t + 2*(‖(w (k+1)).2‖ + R)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    have hh := hsum k (by omega)
    simp only [path, sum_range_succ, pow_succ] at hpin ⊢
    linarith

lemma clock_bound (j : ℕ) (t : unitInterval) : (4:ℝ)^j ≤ 3 * clock j t + 1 := by
  have hh : (4:ℝ)^j = 3 * (∑ i ∈ range j, (4:ℝ)^i) + 1 := by
    induction j with
    | zero => simp
    | succ k ih => rw [sum_range_succ, pow_succ]; linarith
  unfold clock
  linarith [mul_nonneg (show 0 ≤ (4:ℝ)^j by positivity) t.2.1]

lemma lower_cost (w : Sample) (R : ℝ) (j : ℕ) :
    (low w R j)^2 + 1 ≤ 100*(cost (w j)+cost (w (j+1))+R^2+1) := by
  unfold low cost
  nlinarith [sq_nonneg ((w j).1 - 4*‖(w (j+1)).2‖), sq_nonneg ((w j).1 - 4*R),
    sq_nonneg (4*‖(w (j+1)).2‖ - 4*R), sq_nonneg (w j).1, sq_nonneg (w (j+1)).1,
    sq_nonneg ‖(w j).2‖, sq_nonneg ‖(w (j+1)).2‖, sq_nonneg R]

lemma energy_bound (w : Sample) (R M : ℝ) (hM : 0 ≤ M) (n : ℕ) (hn : 0 < n)
    (hav : (∑ j ∈ range (n+1), cost (w j)) ≤ M * (n+1 : ℕ)) :
    (∑ j ∈ range n, ((low w R j)^2 + 1)) ≤ 100*(4*M+R^2+1)*n := by
  have ha : (∑ j ∈ range n, cost (w j)) ≤ M * (n+1 : ℕ) := by
    refine le_trans ?_ hav
    rw [sum_range_succ]
    linarith [cost_nonneg (w n)]
  have hb : (∑ j ∈ range n, cost (w (j+1))) ≤ M * (n+1 : ℕ) := by
    refine le_trans ?_ hav
    rw [sum_range_succ']
    linarith [cost_nonneg (w 0)]
  have hc := mul_nonneg hM (show 0 ≤ (n:ℝ)-1 by exact sub_nonneg.mpr (by exact_mod_cast hn))
  calc
    _ ≤ ∑ j ∈ range n, 100*(cost (w j)+cost (w (j+1))+R^2+1) := sum_le_sum fun j _ => lower_cost w R j
    _ = 100*((∑ j ∈ range n, cost (w j)) + (∑ j ∈ range n, cost (w (j+1))) + (n:ℝ)*(R^2+1)) := by
      simp only [← Finset.mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ _ := by push_cast at ha hb; nlinarith

noncomputable def gconst : ℝ := (√(2*Real.pi))⁻¹

lemma gconst_pos : 0 < gconst := by unfold gconst; positivity

lemma gaussian_lower (a : ℝ) :
    gconst * Real.exp (-(a^2+1)) ≤ (gaussianReal 0 1).real (Ioc a (a+1)) := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 (by norm_num), ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg _ _ x)]
  have h (x : ℝ) (hx : x ∈ Ioc a (a+1)) : gconst * Real.exp (-(a^2+1)) ≤ gaussianPDFReal 0 1 x := by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) gconst_pos.le
    have hd : 0 ≤ x-a := sub_nonneg.mpr hx.1.le
    have hu : x-a ≤ 1 := by linarith [hx.2]
    nlinarith [sq_nonneg (x-2*a), mul_nonneg hd (sub_nonneg.mpr hu)]
  calc
    _ = ∫ x in Ioc a (a+1), gconst * Real.exp (-(a^2+1)) ∂volume := by
      rw [setIntegral_const, Real.volume_real_Ioc]; simp
    _ ≤ _ := setIntegral_mono_on (integrableOn_const (by simp)) (integrable_gaussianPDFReal _ _).integrableOn measurableSet_Ioc h

lemma box_lower (ν : Measure Bridge) [IsGaussian ν] (w : Sample) (R : ℝ) (n : ℕ)
    (hq : 0 < ν.real (Metric.closedBall 0 R)) :
    ν.real (Metric.ball (w 0).2 (1/2)) * Real.exp ((n:ℝ)*Real.log (gconst*ν.real (Metric.closedBall 0 R)) -
      ∑ j ∈ range n, ((low w R j)^2 + 1)) ≤ (law ν).real (Set.pi (↑(range n) : Set ℕ) (tube w R)) := by
  let μ : Measure Block := (gaussianReal 0 1).prod ν
  let p := ν.real (Metric.ball (w 0).2 (1/2))
  let q := ν.real (Metric.closedBall 0 R)
  let d := gconst*q
  have hd : 0 < d := mul_pos gconst_pos hq
  have hq1 : q ≤ 1 := by
    simpa [q, measureReal_def] using measureReal_mono (μ := ν) (Set.subset_univ (Metric.closedBall 0 R))
  have hp1 : p ≤ 1 := by
    simpa [p, measureReal_def] using measureReal_mono (μ := ν) (Set.subset_univ (Metric.ball (w 0).2 (1/2)))
  have hp : 0 ≤ p := ENNReal.toReal_nonneg
  let E (j : ℕ) := (low w R j)^2 + 1
  let F (j : ℕ) := Real.exp (Real.log d - E j)
  have hF (j : ℕ) : F j = gconst * Real.exp (- E j) * q := by
    dsimp [F]
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hd]
    dsimp [d]
    ring
  have hterm (j : ℕ) : (if j=0 then p * F j else F j) ≤ μ.real (tube w R j) := by
    change _ ≤ ((gaussianReal 0 1).prod ν).real _
    rw [tube, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
    change _ ≤ (gaussianReal 0 1).real (Ioc _ _) * ν.real _
    rw [hF]
    by_cases hj : j=0
    · subst j
      simp only [ite_true]
      calc
        _ ≤ p * (gconst * Real.exp (-E 0) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq1 (mul_nonneg gconst_pos.le (Real.exp_pos _).le)) hp
        _ ≤ _ := by
          simp only [mul_one]
          rw [mul_comm p]
          exact mul_le_mul_of_nonneg_right (gaussian_lower _) hp
    · simp only [hj, ite_false]
      exact mul_le_mul_of_nonneg_right (gaussian_lower _) hq.le
  have hprod : p * (∏ j ∈ range n, F j) ≤ ∏ j ∈ range n, μ.real (tube w R j) := by
    induction n with
    | zero => simpa using hp1
    | succ n ih =>
      rw [prod_range_succ, prod_range_succ, ← mul_assoc]
      cases n with
      | zero => simpa using hterm 0
      | succ k =>
        have hh := hterm (k+1)
        simp only [Nat.succ_ne_zero, ite_false] at hh
        exact mul_le_mul ih hh (Real.exp_pos _).le (by positivity)
  have hexp : (∏ j ∈ range n, F j) = Real.exp ((n:ℝ)*Real.log d - ∑ j ∈ range n, E j) := by
    dsimp [F]
    rw [← Real.exp_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  change p * Real.exp ((n:ℝ)*Real.log d - ∑ j ∈ range n, E j) ≤ _
  rw [← hexp, law, measureReal_def, Measure.infinitePi_pi (fun _ : ℕ => μ) (fun j _ => tube_meas w R j), ENNReal.toReal_prod]
  exact hprod

lemma time_index (N : ℕ) (T : ℝ) (hT : max 16 ((4:ℝ)^N) ≤ T) :
    ∃ n : ℕ, N ≤ n ∧ (2:ℝ)^n ≤ T ∧ 3*T+1 < (4:ℝ)^n := by
  have hex : ∃ n : ℕ, 3*T+1 < (4:ℝ)^n :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)).eventually (eventually_gt_atTop (3*T+1))).exists
  let n := Nat.find hex
  have hn : 3*T+1 < (4:ℝ)^n := Nat.find_spec hex
  have h16 : 16 ≤ T := (le_max_left _ _).trans hT
  have hTN : (4:ℝ)^N ≤ T := (le_max_right _ _).trans hT
  have hnN : N ≤ n := by
    by_contra! hc
    have hp : (4:ℝ)^n ≤ (4:ℝ)^N := pow_le_pow_right₀ (by norm_num) hc.le
    linarith
  have hn0 : n ≠ 0 := by
    intro he
    rw [he, pow_zero] at hn
    linarith
  have hp : (4:ℝ)^(n-1) ≤ 3*T+1 := not_lt.mp (Nat.find_min hex (show n-1 < Nat.find hex by omega))
  have hh : (4:ℝ)^n = 4 * (4:ℝ)^(n-1) := by
    nth_rw 1 [show n = n-1+1 by omega]
    rw [pow_succ, mul_comm]
  have hh' : (4:ℝ)^n = ((2:ℝ)^n)^2 := by rw [← pow_mul, mul_comm n, pow_mul]; norm_num
  refine ⟨n, hnN, ?_, hn⟩
  have hx := mul_nonneg (sub_nonneg.mpr h16) (show 0 ≤ T - 12 by linarith)
  nlinarith [show 0 ≤ (2:ℝ)^n by positivity]

lemma inv_power (T K : ℝ) (A n : ℕ) (hA : K ≤ (A:ℝ)*Real.log 2) (hT : (2:ℝ)^n ≤ T) :
    (T^A)⁻¹ ≤ Real.exp (-(K*n)) := by
  have hp : 0 < (2:ℝ)^n := by positivity
  calc
    _ ≤ (((2:ℝ)^n)^A)⁻¹ := inv_anti₀ (pow_pos hp _) (pow_le_pow_left₀ hp.le hT _)
    _ = Real.exp (-((A:ℝ)*Real.log 2 * n)) := by
      rw [Real.exp_neg, show (A:ℝ)*Real.log 2*n = (A:ℝ)*((n:ℝ)*Real.log 2) by ring,
        Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)]
    _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hA (by positivity)))

lemma almost_eventually {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : ℝ → Set Ω) (h : ∀ᵐ w ∂μ, ∀ᶠ T in atTop, w ∈ S T) :
    Tendsto (fun T => μ.real (S T)) atTop (𝓝 1) := by
  let U (n : ℕ) : Set Ω := {w | ∀ T : ℝ, (n:ℝ) ≤ T → w ∈ S T}
  have hU : Monotone U := fun i j hij w hw T hT => hw T ((by exact_mod_cast hij : (i:ℝ) ≤ j).trans hT)
  have hae : ∀ᵐ w ∂μ, w ∈ ⋃ n, U n := by
    filter_upwards [h] with w hw
    obtain ⟨T, hT⟩ := eventually_atTop.mp hw
    obtain ⟨n, hn⟩ := exists_nat_ge T
    exact mem_iUnion.mpr ⟨n, fun t ht => hT t (hn.trans ht)⟩
  let V := ⋃ n, U n
  have hz : μ Vᶜ = 0 := ae_iff.mp hae
  have hfull : μ V = 1 := by
    apply le_antisymm (by simpa using measure_mono (Set.subset_univ V) (μ := μ))
    calc
      1 = μ (V ∪ Vᶜ) := by simp
      _ ≤ μ V + μ Vᶜ := measure_union_le _ _
      _ = μ V := by rw [hz, add_zero]
  have ht := tendsto_measure_iUnion_atTop (μ := μ) hU
  change Tendsto (fun n => μ (U n)) atTop (𝓝 (μ V)) at ht
  rw [hfull] at ht
  have ht' : Tendsto (fun n => μ.real (U n)) atTop (𝓝 1) := by
    simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal (by simp : (1 : ENNReal) ≠ ⊤)).comp ht
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have hlow : ∀ᶠ n in atTop, a < μ.real (U n) := ht'.eventually (Ioi_mem_nhds ha)
    obtain ⟨n, hn⟩ := hlow.exists
    filter_upwards [eventually_ge_atTop (n:ℝ)] with T hT
    exact hn.trans_le (measureReal_mono (fun w hw => hw T hT))
  · exact Eventually.of_forall fun T => lt_of_le_of_lt (by simpa [measureReal_def] using measureReal_mono (μ := μ) (Set.subset_univ (S T))) hb

end OMA

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_115719.main := by
  intro ν hν _ _
  letI : IsProbabilityMeasure (law ν) := by unfold law; infer_instance
  obtain ⟨M, hM, hav⟩ := cost_average ν
  obtain ⟨R, hR, hq⟩ := radius_pos ν
  let d := gconst * ν.real (Metric.closedBall 0 R)
  let H := 100*(4*M+R^2+1)
  let K := H + 1 - Real.log d
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨A, hA⟩ := exists_nat_gt (max 0 (K / Real.log 2))
  have hA0 : 0 < A := by exact_mod_cast ((le_max_left _ _).trans_lt hA : (0:ℝ) < A)
  have hAK : K ≤ (A:ℝ)*Real.log 2 := (div_le_iff₀ hl).mp ((le_max_right _ _).trans hA.le)
  refine ⟨A, hA0, almost_eventually (law ν) _ ?_⟩
  filter_upwards [start_pos ν, hav] with w hw hwav
  let p := ν.real (Metric.ball (w 0).2 (1/2))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hwav
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (-Real.log p)
  let N := max 1 (max N₀ N₁)
  filter_upwards [eventually_ge_atTop (max 16 ((4:ℝ)^N))] with T hT
  obtain ⟨n, hn, hpow, hclock⟩ := time_index N T hT
  have hn₀ : N₀ ≤ n := by omega
  have hn₁ : N₁ ≤ n := by omega
  have hnpos : 0 < n := by omega
  have hp : Real.exp (-(n:ℝ)) ≤ p := by
    rw [← Real.exp_log (show 0 < p from hw)]
    apply Real.exp_le_exp.mpr
    have hh : (N₁:ℝ) ≤ n := by exact_mod_cast hn₁
    linarith
  have hE : (∑ j ∈ range n, ((low w R j)^2 + 1)) ≤ H*n :=
    energy_bound w R M hM n hnpos (hN₀ _ (by omega))
  have hbox := box_lower ν w R n hq
  have hsubset : Set.pi (↑(range n) : Set ℕ) (tube w R) ⊆
      {v | ∀ j t, clock j t ≤ T → path w j t - 1 ≤ path v j t} := by
    intro v hv j t ht
    apply tube_paths w v R hR n hv j _ t
    by_contra! hj
    have hh : (4:ℝ)^n ≤ (4:ℝ)^j := pow_le_pow_right₀ (by norm_num) hj
    linarith [clock_bound j t]
  show (T^A)⁻¹ ≤ chance ν T w
  calc
    _ ≤ Real.exp (-(K*n)) := inv_power T K A n hAK hpow
    _ = Real.exp (-(n:ℝ)) * Real.exp ((n:ℝ)*Real.log d - H*n) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [K]
      ring
    _ ≤ p * Real.exp ((n:ℝ)*Real.log d - ∑ j ∈ range n, ((low w R j)^2 + 1)) :=
      mul_le_mul hp (Real.exp_le_exp.mpr (sub_le_sub_left hE _)) (Real.exp_pos _).le hw.le
    _ ≤ _ := hbox.trans (measureReal_mono hsubset)
