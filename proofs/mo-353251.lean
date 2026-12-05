import OMAStatements.S_mo_353251

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace OMA.S_mo_353251

theorem cell {g : ℝ → ℂ} (hg : ∀ x, 0 ≤ x → ContDiffAt ℝ 1 g x)
    (n : ℕ) (t : ℝ) (hn : (n : ℝ) ≤ t) (ht : t ≤ n + 1) :
    IntervalIntegrable (kernel g) volume (n : ℝ) t ∧
    (∫ x in (n : ℝ)..t, kernel g x) =
      ((t - n - 1 : ℝ) : ℂ) * g t + g n := by
  let w : ℝ → ℂ := fun x => ((x - n - 1 : ℝ) : ℂ)
  let h : ℝ → ℂ := fun x => g x + w x * deriv g x
  have hlocal : (uIoo (n : ℝ) t).EqOn (kernel g) h := by
    rintro x hx
    rw [uIoo_of_le hn] at hx
    have hf := Nat.floor_eq_on_Ico n x ⟨hx.1.le, hx.2.trans_le ht⟩
    simp [kernel,h,w,hf]
  have dw (x : ℝ) : HasDerivAt w 1 x := by
    simpa [w] using (((hasDerivAt_id x).sub_const (n:ℝ)).sub_const 1).ofReal_comp
  have sm (x : ℝ) (hx : x ∈ uIcc (n : ℝ) t) : ContDiffAt ℝ 1 g x := by
    rw [uIcc_of_le hn] at hx
    exact hg _ ((Nat.cast_nonneg n).trans hx.1)
  have hi : IntervalIntegrable h volume (n : ℝ) t := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    exact ((sm x hx).continuousAt.add ((dw x).continuousAt.mul
      (((sm x hx).derivWithin (m := 0) (by norm_num)).continuousAt))).continuousWithinAt
  refine ⟨(intervalIntegrable_congr_uIoo hlocal).mpr hi, ?_⟩
  rw [intervalIntegral.integral_congr_uIoo hlocal]
  have dv (x : ℝ) (hx : x ∈ uIcc (n : ℝ) t) :
      HasDerivAt (fun y => w y * g y) (h x) x := by
    simpa [h] using! (dw x).fun_mul ((sm x hx).differentiableAt (by norm_num)).hasDerivAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt dv hi]
  simp [w]

theorem integer_integral {g : ℝ → ℂ} (hg : ∀ x, 0 ≤ x → ContDiffAt ℝ 1 g x) (N : ℕ) :
    IntervalIntegrable (kernel g) volume 0 (N : ℝ) ∧
    (∫ x in (0 : ℝ)..(N : ℝ), kernel g x) = ∑ k ∈ Finset.range N, g k := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hc := cell hg k (k+1 : ℕ) (by simp) (by simp)
    refine ⟨ih.1.trans hc.1, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals ih.1 hc.1, ih.2, hc.2,
      Finset.sum_range_succ]
    simp

theorem real_integral {g : ℝ → ℂ} (hg : ∀ x, 0 ≤ x → ContDiffAt ℝ 1 g x)
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ x in (0 : ℝ)..t, kernel g x) =
      (∑ k ∈ Finset.range (⌊t⌋₊+1), g k) + ((t - (⌊t⌋₊ : ℝ) - 1 : ℝ) : ℂ) * g t := by
  have hi := integer_integral hg ⌊t⌋₊
  have hc := cell hg ⌊t⌋₊ t (Nat.floor_le ht) (Nat.lt_floor_add_one t).le
  rw [← intervalIntegral.integral_add_adjacent_intervals hi.1 hc.1, hi.2, hc.2,
    Finset.sum_range_succ]
  ring

theorem factorial_bound (α : ℝ) (hα : 1 ≤ α) (n : ℕ) :
    (n.factorial : ℝ) ≤ (n.factorial : ℝ) ^ α := by
  simpa using Real.rpow_le_rpow_of_exponent_le
    (show (1:ℝ) ≤ n.factorial by exact_mod_cast n.factorial_pos) hα

theorem summable_coeff (α : ℝ) (hα : 1 ≤ α) (z : ℂ) : Summable (coeff α z) := by
  apply (Real.summable_pow_div_factorial ‖z‖).of_norm_bounded
  intro n
  simp only [coeff,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (factorial_bound α hα n)

theorem value_zero (α : ℝ) : value α 0 = 1 := by
  rw [value,tsum_eq_single 0]
  · simp [coeff]
  · intro n hn
    simp [coeff,zero_pow hn]

theorem interpolation_nat (α : ℝ) {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    interpolate α z n = coeff α z n := by
  simp [interpolate,coeff,Real.Gamma_nat_eq_factorial,Complex.exp_nat_mul,Complex.exp_log hz]

theorem gamma_smooth {y : ℝ} (hy : 0 < y) : ContDiffAt ℝ 1 Real.Gamma y := by
  have ho : IsOpen {s : ℂ | 0 < s.re} := Complex.continuous_re.isOpen_preimage _ isOpen_Ioi
  have hd : DifferentiableOn ℂ Complex.Gamma {s : ℂ | 0 < s.re} := by
    intro s hs
    apply (Complex.differentiableAt_Gamma s ?_).differentiableWithinAt
    intro m hm
    have h : 0 < s.re := hs
    rw [hm] at h
    simp at h
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have ha : AnalyticAt ℂ Complex.Gamma (y:ℂ) :=
    hd.analyticAt (ho.mem_nhds (show (y:ℂ) ∈ {s : ℂ | 0 < s.re} from hy))
  exact (ha.contDiffAt (n := 1)).real_of_complex

theorem smooth (α : ℝ) (z : ℂ) (x : ℝ) (hx : 0 ≤ x) :
    ContDiffAt ℝ 1 (interpolate α z) x := by
  have hg := (gamma_smooth (show 0 < x+1 by linarith)).comp x
    (show ContDiffAt ℝ 1 (fun u : ℝ => u+1) x by fun_prop)
  have hpos := Real.Gamma_pos_of_pos (show 0 < x+1 by linarith)
  have hp : ContDiffAt ℝ 1 (fun u : ℝ => u ^ α) (Real.Gamma (x+1)) :=
    Real.contDiffAt_rpow_const_of_ne hpos.ne'
  have hr : ContDiffAt ℝ 1 (fun u : ℝ => Real.Gamma (u+1) ^ α) x := by
    simpa only [Function.comp_def] using! hp.comp x hg
  have hi := hr.inv (Real.rpow_pos_of_pos hpos α).ne'
  have hc := Complex.ofRealCLM.contDiff.contDiffAt.comp x hi
  have he : ContDiffAt ℝ 1 (fun u : ℝ => Complex.exp ((u:ℂ)*Complex.log z)) x := by
    have hcst : ContDiffAt ℝ 1 (fun _ : ℝ => Complex.log z) x := contDiffAt_const
    exact (Complex.ofRealCLM.contDiff.contDiffAt.mul hcst).cexp
  simpa [interpolate, Function.comp_def, div_eq_mul_inv] using! he.mul hc

theorem interpolant_bound (α : ℝ) (hα : 1 ≤ α) (z : ℂ)
    (x : ℝ) (hx : 1 ≤ x) :
    ‖interpolate α z x‖ ≤
      Real.exp |(Complex.log z).re| *
        (Real.exp |(Complex.log z).re| ^ ⌊x⌋₊ / (⌊x⌋₊.factorial : ℝ)) := by
  let n := ⌊x⌋₊
  let L := |(Complex.log z).re|
  have hn : 1 ≤ n := (Nat.le_floor_iff (by linarith : 0 ≤ x)).mpr (by simpa using hx)
  have hnum : Real.exp (x * (Complex.log z).re) ≤ Real.exp L * Real.exp L ^ n := by
    rw [← pow_succ', ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    calc
      x * (Complex.log z).re ≤ x * L := mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
      _ ≤ ((n+1 : ℕ) : ℝ) * L := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        simpa [n] using (Nat.lt_floor_add_one x).le
  have hbase : (n.factorial : ℝ) ≤ Real.Gamma (x+1) := by
    rw [← Real.Gamma_nat_eq_factorial]
    apply Real.Gamma_strictMonoOn_Ici.monotoneOn
    · change 2 ≤ (n:ℝ)+1
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    · change 2 ≤ x+1
      linarith
    · linarith [Nat.floor_le (show 0 ≤ x by linarith)]
  have hgamma := Real.Gamma_pos_of_pos (show 0 < x+1 by linarith)
  have hden : (n.factorial : ℝ) ≤ Real.Gamma (x+1) ^ α :=
    (factorial_bound α hα n).trans (Real.rpow_le_rpow (by positivity) hbase (by linarith))
  change ‖interpolate α z x‖ ≤ Real.exp L * (Real.exp L ^ n / (n.factorial:ℝ))
  rw [← mul_div_assoc]
  simp only [interpolate,norm_div,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hgamma α)]
  exact div_le_div₀ (by positivity) hnum (by positivity) hden

theorem interpolate_limit (α : ℝ) (hα : 1 ≤ α) (z : ℂ) :
    Tendsto (interpolate α z) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  let A := Real.exp |(Complex.log z).re|
  have hzero := (Real.summable_pow_div_factorial A).tendsto_atTop_zero.comp
    (tendsto_nat_floor_atTop (α := ℝ))
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx using interpolant_bound α hα z x hx
  · simpa [A] using hzero.const_mul A

theorem tail_bound (α : ℝ) (hα : 1 ≤ α) (z : ℂ) (N : ℕ) :
    ‖value α z - ∑ k ∈ Finset.range N, coeff α z k‖ ≤
      (‖z‖ ^ N / (N.factorial : ℝ) ^ α) * Real.exp ‖z‖ := by
  let C := ‖z‖ ^ N / (N.factorial:ℝ) ^ α
  have hmajor (k : ℕ) : ‖coeff α z (k+N)‖ ≤ C * (‖z‖ ^ k / (k.factorial:ℝ)) := by
    have hfac : (k.factorial : ℝ) * (N.factorial : ℝ) ≤ ((k+N).factorial : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add k N)
    have hden : (k.factorial:ℝ) * (N.factorial:ℝ)^α ≤ ((k+N).factorial:ℝ)^α := calc
      _ ≤ (k.factorial:ℝ)^α * (N.factorial:ℝ)^α :=
        mul_le_mul_of_nonneg_right (factorial_bound α hα k) (by positivity)
      _ = ((k.factorial:ℝ) * (N.factorial:ℝ))^α :=
        (Real.mul_rpow (by positivity) (by positivity)).symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hfac (by linarith)
    calc
      ‖coeff α z (k+N)‖ = (‖z‖^k * ‖z‖^N) / ((k+N).factorial:ℝ)^α := by
        simp [coeff,norm_pow,pow_add,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      _ ≤ (‖z‖^k * ‖z‖^N) / ((k.factorial:ℝ) * (N.factorial:ℝ)^α) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = _ := by dsimp [C]; ring
  have hsum := (summable_coeff α hα z).sum_add_tsum_nat_add N
  have hr := (Real.summable_pow_div_factorial ‖z‖).mul_left C
  have hn : Summable (fun k : ℕ => ‖coeff α z (k+N)‖) :=
    hr.of_nonneg_of_le (fun _ => norm_nonneg _) hmajor
  have he : (∑' k : ℕ, ‖z‖^k / (k.factorial:ℝ)) = Real.exp ‖z‖ := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  rw [value, ← hsum, add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm hn).trans <| (hn.tsum_le_tsum hmajor hr).trans_eq
    (by rw [tsum_mul_left,he])

theorem improper (α : ℝ) (hα : 1 ≤ α) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun T : ℝ => ∫ x in (0:ℝ)..T, kernel (interpolate α z) x)
      atTop (𝓝 (value α z)) := by
  have hs := (summable_coeff α hα z).tendsto_sum_tsum_nat.comp
    ((tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop (α := ℝ)))
  have he : Tendsto (fun t : ℝ =>
      ((t - (⌊t⌋₊ : ℝ) - 1 : ℝ) : ℂ) * interpolate α z t) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      have hb : ‖((t - (⌊t⌋₊ : ℝ) - 1 : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
        constructor <;> linarith [Nat.floor_le ht, Nat.lt_floor_add_one t]
      simpa only [norm_mul,one_mul] using
        mul_le_mul_of_nonneg_right hb (norm_nonneg (interpolate α z t))
    · exact tendsto_zero_iff_norm_tendsto_zero.mp (interpolate_limit α hα z)
  have h := hs.add he
  apply Tendsto.congr' _ (by simpa [value,Function.comp_def] using h)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [real_integral (smooth α z) t ht]
  simp [interpolation_nat α hz]

theorem full (α : ℝ) (hα : 1 ≤ α) :
    value α 0 = 1 ∧ ∀ z : ℂ, Summable (coeff α z) ∧
    (z ≠ 0 → Tendsto (fun T : ℝ => ∫ x in (0:ℝ)..T, kernel (interpolate α z) x)
      atTop (𝓝 (value α z)) ∧
      ∀ N : ℕ, IntervalIntegrable (kernel (interpolate α z)) volume 0 (N:ℝ) ∧
        (∫ x in (0:ℝ)..(N:ℝ), kernel (interpolate α z) x) = ∑ k ∈ Finset.range N, coeff α z k ∧
        ‖value α z - ∫ x in (0:ℝ)..(N:ℝ), kernel (interpolate α z) x‖ ≤
          (‖z‖ ^ N / (N.factorial:ℝ)^α) * Real.exp ‖z‖) := by
  refine ⟨value_zero α, fun z => ⟨summable_coeff α hα z, fun hz => ⟨improper α hα hz, ?_⟩⟩⟩
  intro N
  obtain ⟨hi, hv⟩ := integer_integral (smooth α z) N
  simp_rw [interpolation_nat α hz] at hv
  exact ⟨hi, hv, hv ▸ tail_bound α hα z N⟩

end OMA.S_mo_353251

theorem OMA.solution : type_of% @OMA.S_mo_353251.main := by
  exact OMA.S_mo_353251.full
