import OMAStatements.S_mo_363061
import Mathlib

/-!
Proof of MathOverflow 363061 (existence). Let `a k = exp (-4^k)` and let `T s = ∑ d_k(s) a k`,
where `d_k(s)` are the binary digits of `s ∈ [0,1)`. The measure is the image of Lebesgue measure
on `[0,1)` under `T`. `T` is injective on `[0,1)` (so there are no atoms), and if `s, t` lie in the
same dyadic interval of length `2^-m` then `|T s - T t| ≤ (4/3) a m`, so the negative part of
`log |T t - T s|` is at least `4^m - 1` on a set of measure `2^-m`; hence the potential is `-∞` at
every point `T t`.
-/

namespace OMA.MO363061

open MeasureTheory Set Filter Topology

/-- Gap sizes of the Cantor-type set: `a k = exp (-4^k)`. -/
noncomputable def a (k : ℕ) : ℝ := Real.exp (-(4:ℝ)^k)

lemma a_pos (k : ℕ) : 0 < a k := Real.exp_pos _

lemma a_succ_le (k : ℕ) : a (k+1) ≤ a k / 4 := by
  unfold a
  have h4 : (4:ℝ) ≤ Real.exp 3 := by
    have := Real.add_one_le_exp (3:ℝ); linarith
  have hk : (1:ℝ) ≤ (4:ℝ)^k := one_le_pow₀ (by norm_num)
  have e : Real.exp (-(4:ℝ)^(k+1)) = Real.exp (-(4:ℝ)^k) * Real.exp (-(3 * (4:ℝ)^k)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  have h3 : Real.exp (-(3 * (4:ℝ)^k)) ≤ 1/4 := by
    have h5 : Real.exp (-(3 * (4:ℝ)^k)) ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)
    have h6 : Real.exp (-3) ≤ 1/4 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h4
    exact h5.trans h6
  have hp := Real.exp_pos (-(4:ℝ)^k)
  nlinarith

lemma a_add_le (m k : ℕ) : a (k + m) ≤ a m * (1/4:ℝ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := a_succ_le (k + m)
    have e : k + 1 + m = k + m + 1 := by ring
    rw [e, pow_succ]
    nlinarith [a_pos (k+m)]

lemma tail_bound (e : ℕ → ℝ) (he : ∀ k, |e k| ≤ 1) (m : ℕ) :
    |∑' k, e (k + m) * a (k + m)| ≤ a m * (4/3) := by
  have hs : HasSum (fun k : ℕ => a m * (1/4:ℝ)^k) (a m * (1 - 1/4)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have h := tsum_of_norm_bounded hs (f := fun k => e (k + m) * a (k + m)) (fun k => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (a_pos _)]
    calc |e (k+m)| * a (k+m) ≤ 1 * a (k+m) :=
          mul_le_mul_of_nonneg_right (he _) (a_pos _).le
      _ ≤ a m * (1/4:ℝ)^k := by rw [one_mul]; exact a_add_le m k)
  rw [Real.norm_eq_abs] at h
  have e2 : a m * (1 - 1/4:ℝ)⁻¹ = a m * (4/3) := by norm_num
  rw [e2] at h
  exact h

lemma summ (e : ℕ → ℝ) (he : ∀ k, |e k| ≤ 1) : Summable (fun k => e k * a k) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => a 0 * (1/4:ℝ)^k)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) (fun k => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (a_pos _)]
  calc |e k| * a k ≤ 1 * a k := mul_le_mul_of_nonneg_right (he _) (a_pos _).le
    _ ≤ a 0 * (1/4:ℝ)^k := by rw [one_mul]; exact a_add_le 0 k

/-- The binary digit number `k+1` of `s`. -/
noncomputable def d (k : ℕ) (s : ℝ) : ℤ := ⌊(2:ℝ)^(k+1) * s⌋ - 2 * ⌊(2:ℝ)^k * s⌋

lemma floor_two (y : ℝ) : 2 * ⌊y⌋ ≤ ⌊2 * y⌋ ∧ ⌊2 * y⌋ ≤ 2 * ⌊y⌋ + 1 := by
  constructor
  · rw [Int.le_floor]; push_cast; linarith [Int.floor_le y]
  · have : ⌊2 * y⌋ < 2 * ⌊y⌋ + 2 := by
      rw [Int.floor_lt]; push_cast; linarith [Int.lt_floor_add_one y]
    omega

lemma d_range (k : ℕ) (s : ℝ) : 0 ≤ d k s ∧ d k s ≤ 1 := by
  have h := floor_two ((2:ℝ)^k * s)
  have e : (2:ℝ)^(k+1) * s = 2 * ((2:ℝ)^k * s) := by ring
  unfold d; rw [e]; omega

lemma floor_down (k : ℕ) (s t : ℝ) (h : ⌊(2:ℝ)^(k+1) * s⌋ = ⌊(2:ℝ)^(k+1) * t⌋) :
    ⌊(2:ℝ)^k * s⌋ = ⌊(2:ℝ)^k * t⌋ := by
  have h1 := floor_two ((2:ℝ)^k * s)
  have h2 := floor_two ((2:ℝ)^k * t)
  have e1 : (2:ℝ)^(k+1) * s = 2 * ((2:ℝ)^k * s) := by ring
  have e2 : (2:ℝ)^(k+1) * t = 2 * ((2:ℝ)^k * t) := by ring
  rw [e1, e2] at h; omega

lemma floor_le_eq (m : ℕ) (s t : ℝ) (h : ⌊(2:ℝ)^m * s⌋ = ⌊(2:ℝ)^m * t⌋) :
    ∀ k ≤ m, ⌊(2:ℝ)^k * s⌋ = ⌊(2:ℝ)^k * t⌋ := by
  induction m with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this; exact h
  | succ m ih =>
    intro k hk
    rcases Nat.lt_or_ge k (m+1) with h1 | h1
    · exact ih (floor_down m s t h) k (by omega)
    · have : k = m+1 := by omega
      subst this; exact h

lemma d_eq (m : ℕ) (s t : ℝ) (h : ⌊(2:ℝ)^m * s⌋ = ⌊(2:ℝ)^m * t⌋) (k : ℕ) (hk : k < m) :
    d k s = d k t := by
  unfold d
  rw [floor_le_eq m s t h (k+1) (by omega), floor_le_eq m s t h k (by omega)]

/-- The Cantor-type map `s ↦ ∑ (digit k of s) * a k`. -/
noncomputable def T (s : ℝ) : ℝ := ∑' k, (d k s : ℝ) * a k

lemma d_abs (s : ℝ) (k : ℕ) : |(d k s : ℝ)| ≤ 1 := by
  have h := d_range k s
  have : |d k s| ≤ 1 := by rw [abs_le]; omega
  exact_mod_cast this

lemma dd_abs (s t : ℝ) (k : ℕ) : |(d k s : ℝ) - d k t| ≤ 1 := by
  have h1 := d_range k s
  have h2 := d_range k t
  have : |d k s - d k t| ≤ 1 := by rw [abs_le]; omega
  exact_mod_cast this

lemma T_sub (s t : ℝ) : T s - T t = ∑' k, ((d k s : ℝ) - d k t) * a k := by
  unfold T
  rw [← (summ _ (d_abs s)).tsum_sub (summ _ (d_abs t))]
  congr 1; ext k; ring

lemma T_close (m : ℕ) (s t : ℝ) (h : ⌊(2:ℝ)^m * s⌋ = ⌊(2:ℝ)^m * t⌋) :
    |T s - T t| ≤ a m * (4/3) := by
  rw [T_sub]
  have hs := summ (fun k => (d k s : ℝ) - d k t) (dd_abs s t)
  rw [← hs.sum_add_tsum_nat_add m]
  have hz : ∑ k ∈ Finset.range m, ((d k s : ℝ) - d k t) * a k = 0 := by
    apply Finset.sum_eq_zero; intro k hk
    rw [d_eq m s t h k (Finset.mem_range.mp hk)]; simp
  rw [hz, zero_add]
  exact tail_bound (fun k => (d k s : ℝ) - d k t) (dd_abs s t) m

lemma T_apart (m : ℕ) (s t : ℝ) (h : ⌊(2:ℝ)^m * s⌋ = ⌊(2:ℝ)^m * t⌋)
    (h' : ⌊(2:ℝ)^(m+1) * s⌋ ≠ ⌊(2:ℝ)^(m+1) * t⌋) : T s ≠ T t := by
  intro heq
  have h0 : T s - T t = 0 := sub_eq_zero.mpr heq
  rw [T_sub] at h0
  have hs := summ (fun k => (d k s : ℝ) - d k t) (dd_abs s t)
  rw [← hs.sum_add_tsum_nat_add (m+1), Finset.sum_range_succ] at h0
  have hz : ∑ k ∈ Finset.range m, ((d k s : ℝ) - d k t) * a k = 0 := by
    apply Finset.sum_eq_zero; intro k hk
    rw [d_eq m s t h k (Finset.mem_range.mp hk)]; simp
  rw [hz, zero_add] at h0
  have htail := tail_bound (fun k => (d k s : ℝ) - d k t) (dd_abs s t) (m+1)
  have hd : d m s ≠ d m t := by
    unfold d; omega
  have hd1 : (1:ℝ) ≤ |(d m s : ℝ) - d m t| := by
    have : (1:ℤ) ≤ |d m s - d m t| := Int.one_le_abs (sub_ne_zero.mpr hd)
    exact_mod_cast this
  have ha := a_succ_le m
  have hpos := a_pos m
  have hb : |((d m s : ℝ) - d m t) * a m| ≤ a (m+1) * (4/3) := by
    have e : ((d m s : ℝ) - d m t) * a m
        = - ∑' k, ((d (k + (m+1)) s : ℝ) - d (k + (m+1)) t) * a (k + (m+1)) := by linarith
    rw [e, abs_neg]; exact htail
  rw [abs_mul, abs_of_pos hpos] at hb
  nlinarith [mul_le_mul_of_nonneg_right hd1 hpos.le]

lemma T_inj (s t : ℝ) (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) (hne : s ≠ t) :
    T s ≠ T t := by
  have hex : ∃ m : ℕ, ⌊(2:ℝ)^m * s⌋ ≠ ⌊(2:ℝ)^m * t⌋ := by
    by_contra hcon
    push_neg at hcon
    have hpos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1/2:ℝ) < 1)
    have h1 := hcon n
    have h3 : |(2:ℝ)^n * s - (2:ℝ)^n * t| < 1 := by
      rw [abs_lt]
      have a1 := Int.floor_le ((2:ℝ)^n * s)
      have a2 := Int.lt_floor_add_one ((2:ℝ)^n * s)
      have b1 := Int.floor_le ((2:ℝ)^n * t)
      have b2 := Int.lt_floor_add_one ((2:ℝ)^n * t)
      rw [h1] at a1 a2
      constructor <;> linarith
    have hP : (0:ℝ) < 2^n := by positivity
    rw [← mul_sub, abs_mul, abs_of_pos hP] at h3
    have h2 : (1/2:ℝ)^n * 2^n = 1 := by rw [← mul_pow]; norm_num
    nlinarith [mul_lt_mul_of_pos_right hn hP]
  classical
  obtain ⟨m, hm, hmin⟩ : ∃ m : ℕ, ⌊(2:ℝ)^m * s⌋ ≠ ⌊(2:ℝ)^m * t⌋ ∧
      ∀ k < m, ¬ ⌊(2:ℝ)^k * s⌋ ≠ ⌊(2:ℝ)^k * t⌋ :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  cases m with
  | zero =>
    exfalso; apply hm
    simp only [pow_zero, one_mul]
    rw [Int.floor_eq_zero_iff.mpr hs, Int.floor_eq_zero_iff.mpr ht]
  | succ m' =>
    have hprev : ⌊(2:ℝ)^m' * s⌋ = ⌊(2:ℝ)^m' * t⌋ := not_not.mp (hmin m' (by omega))
    exact T_apart m' s t hprev hm

lemma meas_d (k : ℕ) : Measurable (fun s : ℝ => (d k s : ℝ)) := by
  unfold d
  have h1 : Measurable (fun s : ℝ => ⌊(2:ℝ)^(k+1) * s⌋) :=
    Int.measurable_floor.comp (measurable_const_mul _)
  have h2 : Measurable (fun s : ℝ => ⌊(2:ℝ)^k * s⌋) :=
    Int.measurable_floor.comp (measurable_const_mul _)
  exact (measurable_from_top : Measurable (fun z : ℤ => (z:ℝ))).comp (h1.sub (h2.const_mul 2))

lemma meas_T : Measurable T := by
  have hsum : ∀ s, HasSum (fun k => (d k s : ℝ) * a k) (T s) :=
    fun s => (summ _ (d_abs s)).hasSum
  refine measurable_of_tendsto_metrizable
    (f := fun n s => ∑ k ∈ Finset.range n, (d k s : ℝ) * a k) (fun n => ?_) ?_
  · exact Finset.measurable_sum _ (fun k _ => (meas_d k).mul_const _)
  · rw [tendsto_pi_nhds]; intro s; exact (hsum s).tendsto_sum_nat

lemma T_abs (s : ℝ) : |T s| ≤ 2 := by
  have h := tail_bound (fun k => (d k s : ℝ)) (d_abs s) 0
  simp only [add_zero] at h
  have h0 : a 0 ≤ 1 := by unfold a; rw [Real.exp_le_one_iff]; norm_num
  unfold T; linarith [a_pos 0]

/-- The map into the plane. -/
noncomputable def Tc (s : ℝ) : ℂ := (T s : ℂ)

lemma meas_Tc : Measurable Tc := Complex.measurable_ofReal.comp meas_T

/-- Lebesgue measure on `[0,1)`. -/
noncomputable def ν : Measure ℝ := volume.restrict (Ico 0 1)

/-- The Cantor-type measure. -/
noncomputable def μ : Measure ℂ := Measure.map Tc ν

lemma norm_Tc_sub (s t : ℝ) : ‖Tc t - Tc s‖ = |T t - T s| := by
  unfold Tc
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

lemma potential_top (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
    ∫⁻ w, ENNReal.ofReal (-Real.log ‖Tc t - w‖) ∂μ = ⊤ := by
  have hmeas : Measurable (fun w : ℂ => ENNReal.ofReal (-Real.log ‖Tc t - w‖)) := by
    fun_prop
  unfold μ
  rw [lintegral_map hmeas meas_Tc]
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((r:ℝ) + 1) (by norm_num : (1:ℝ) < 2)
  have hP : (0:ℝ) < 2^m := by positivity
  have hP1 : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  have h4 : (4:ℝ)^m = 2^m * 2^m := by rw [← mul_pow]; norm_num
  have hr : (0:ℝ) ≤ r := r.2
  set n : ℤ := ⌊(2:ℝ)^m * t⌋ with hn
  have hn0 : (0:ℝ) ≤ n := by
    have : 0 ≤ n := Int.floor_nonneg.mpr (mul_nonneg hP.le ht.1)
    exact_mod_cast this
  have hn1 : (n:ℝ) + 1 ≤ 2^m := by
    have : n < (2:ℤ)^m := by
      rw [hn, Int.floor_lt]; push_cast
      nlinarith [ht.2]
    have h2 : n + 1 ≤ (2:ℤ)^m := this
    exact_mod_cast h2
  have hc : (0:ℝ) ≤ 4^m - 1 := by rw [h4]; nlinarith
  have hbound : ∀ s ∈ Ico ((n:ℝ) / 2^m) (((n:ℝ) + 1) / 2^m) \ {t},
      ENNReal.ofReal (4^m - 1) ≤ ENNReal.ofReal (-Real.log ‖Tc t - Tc s‖) := by
    intro s hs
    obtain ⟨⟨hs1, hs2⟩, hs3⟩ := hs
    have hs3' : s ≠ t := hs3
    rw [div_le_iff₀ hP] at hs1
    rw [lt_div_iff₀ hP] at hs2
    have hs01 : s ∈ Ico (0:ℝ) 1 := by
      constructor
      · by_contra hneg
        push_neg at hneg
        nlinarith
      · by_contra hge
        push_neg at hge
        nlinarith
    have hfl : ⌊(2:ℝ)^m * s⌋ = n := by
      rw [Int.floor_eq_iff]; constructor <;> linarith
    have hcl := T_close m t s (by rw [hfl])
    have hne : T t ≠ T s := T_inj t s ht hs01 (Ne.symm hs3')
    have hpos : 0 < |T t - T s| := abs_pos.mpr (sub_ne_zero.mpr hne)
    apply ENNReal.ofReal_le_ofReal
    rw [norm_Tc_sub]
    have hl1 : Real.log |T t - T s| ≤ Real.log (a m * (4/3)) := Real.log_le_log hpos hcl
    have hl2 : Real.log (a m * (4/3)) = -(4:ℝ)^m + Real.log (4/3) := by
      rw [Real.log_mul (a_pos m).ne' (by norm_num)]
      unfold a; rw [Real.log_exp]
    have hl3 : Real.log (4/3:ℝ) ≤ 4/3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hDsub : Ico ((n:ℝ) / 2^m) (((n:ℝ) + 1) / 2^m) \ {t} ⊆ Ico (0:ℝ) 1 := by
    intro s hs
    obtain ⟨⟨hs1, hs2⟩, -⟩ := hs
    rw [div_le_iff₀ hP] at hs1
    rw [lt_div_iff₀ hP] at hs2
    constructor
    · by_contra hneg
      push_neg at hneg
      nlinarith
    · by_contra hge
      push_neg at hge
      nlinarith
  have hvol : ν (Ico ((n:ℝ) / 2^m) (((n:ℝ) + 1) / 2^m) \ {t}) = ENNReal.ofReal (1 / 2^m) := by
    unfold ν
    rw [Measure.restrict_eq_self _ hDsub, measure_sdiff_null Real.volume_singleton,
      Real.volume_Ico]
    congr 1; ring
  have hfm : Measurable (fun s : ℝ => ENNReal.ofReal (-Real.log ‖Tc t - Tc s‖)) :=
    hmeas.comp meas_Tc
  calc (r : ENNReal) = ENNReal.ofReal (r:ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ ENNReal.ofReal ((4^m - 1) * (1 / 2^m)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [mul_one_div, le_div_iff₀ hP, h4]
        nlinarith
    _ = ENNReal.ofReal (4^m - 1) * ENNReal.ofReal (1 / 2^m) := ENNReal.ofReal_mul hc
    _ = ENNReal.ofReal (4^m - 1) * ν (Ico ((n:ℝ) / 2^m) (((n:ℝ) + 1) / 2^m) \ {t}) := by
        rw [hvol]
    _ ≤ ENNReal.ofReal (4^m - 1) *
          ν {s | ENNReal.ofReal (4^m - 1) ≤ ENNReal.ofReal (-Real.log ‖Tc t - Tc s‖)} :=
        mul_le_mul' le_rfl (measure_mono hbound)
    _ ≤ ∫⁻ s, ENNReal.ofReal (-Real.log ‖Tc t - Tc s‖) ∂ν := mul_meas_ge_le_lintegral hfm _

end OMA.MO363061

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_363061.main := by
  refine ⟨OMA.MO363061.μ, ?_, ⟨Metric.closedBall 0 2, isCompact_closedBall 0 2, ?_⟩, ?_, ?_⟩
  · unfold OMA.MO363061.μ OMA.MO363061.ν; infer_instance
  · unfold OMA.MO363061.μ
    rw [Measure.map_apply OMA.MO363061.meas_Tc Metric.isClosed_closedBall.isOpen_compl.measurableSet]
    have h : OMA.MO363061.Tc ⁻¹' (Metric.closedBall 0 2)ᶜ = ∅ := by
      ext s
      simp only [mem_preimage, mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
        mem_empty_iff_false, iff_false, not_not]
      unfold OMA.MO363061.Tc
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact OMA.MO363061.T_abs s
    rw [h]; exact measure_empty
  · intro z
    unfold OMA.MO363061.μ
    rw [Measure.map_apply OMA.MO363061.meas_Tc (measurableSet_singleton z)]
    unfold OMA.MO363061.ν
    rw [Measure.restrict_apply (OMA.MO363061.meas_Tc (measurableSet_singleton z))]
    apply Set.Subsingleton.measure_zero
    intro s hs t ht
    by_contra hne
    apply OMA.MO363061.T_inj s t hs.2 ht.2 hne
    have h1 : OMA.MO363061.Tc s = z := hs.1
    have h2 : OMA.MO363061.Tc t = z := ht.1
    have h3 : OMA.MO363061.Tc s = OMA.MO363061.Tc t := h1.trans h2.symm
    unfold OMA.MO363061.Tc at h3
    exact_mod_cast h3
  · have hsub : Ico (0:ℝ) 1 ⊆ OMA.MO363061.Tc ⁻¹'
        {z : ℂ | ∫⁻ w, ENNReal.ofReal (-Real.log ‖z - w‖) ∂OMA.MO363061.μ = ⊤} :=
      fun t ht => OMA.MO363061.potential_top t ht
    calc (0:ENNReal) < 1 := one_pos
      _ = OMA.MO363061.ν (Ico 0 1) := by
          unfold OMA.MO363061.ν
          rw [Measure.restrict_apply_self, Real.volume_Ico]; simp
      _ ≤ OMA.MO363061.ν (OMA.MO363061.Tc ⁻¹'
            {z : ℂ | ∫⁻ w, ENNReal.ofReal (-Real.log ‖z - w‖) ∂OMA.MO363061.μ = ⊤}) :=
          measure_mono hsub
      _ ≤ OMA.MO363061.μ
            {z : ℂ | ∫⁻ w, ENNReal.ofReal (-Real.log ‖z - w‖) ∂OMA.MO363061.μ = ⊤} :=
          Measure.le_map_apply OMA.MO363061.meas_Tc.aemeasurable _
