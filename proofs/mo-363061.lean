import OMAStatements.S_mo_363061
import Mathlib

namespace OMA363061

open MeasureTheory Set

noncomputable def sc (j : ℕ) : ℝ := Real.exp (-(4:ℝ)^j) / 4^j

noncomputable def tm (x : ℝ) (j : ℕ) : ℝ := sc j * (⌊(2:ℝ)^j * x⌋ : ℝ)

noncomputable def T (x : ℝ) : ℝ := ∑' j, tm x j

lemma sc_pos (j : ℕ) : 0 < sc j := by unfold sc; positivity

lemma sc_nonneg (j : ℕ) : 0 ≤ sc j := (sc_pos j).le

lemma sc_bound {k j : ℕ} (h : k ≤ j) :
    sc j * 2^j ≤ Real.exp (-(4:ℝ)^k) * (1/2)^j := by
  have h1 : sc j * (2:ℝ)^j = Real.exp (-(4:ℝ)^j) * (1/2)^j := by
    unfold sc
    have h4 : (4:ℝ)^j = 2^j * 2^j := by rw [← mul_pow]; norm_num
    rw [h4, one_div, inv_pow]; field_simp
  rw [h1]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  have : (4:ℝ)^k ≤ 4^j := pow_le_pow_right₀ (by norm_num) h
  linarith

lemma abs_floor_le (y : ℝ) : |(⌊y⌋ : ℝ)| ≤ |y| + 1 := by
  have h1 := Int.floor_le y
  have h2 := Int.lt_floor_add_one y
  rw [abs_le]; constructor
  · linarith [neg_abs_le y]
  · linarith [le_abs_self y]

lemma tm_abs_le (x : ℝ) (j : ℕ) : |tm x j| ≤ (|x| + 1) * (1/2)^j := by
  unfold tm
  rw [abs_mul, abs_of_nonneg (sc_nonneg j)]
  have h1 : |(⌊(2:ℝ)^j * x⌋ : ℝ)| ≤ 2^j * (|x| + 1) := by
    have h3 := abs_floor_le ((2:ℝ)^j * x)
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^j)] at h3
    have h2 : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
    nlinarith [abs_nonneg x]
  have h5 : Real.exp (-(4:ℝ)^j) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : (0:ℝ) ≤ 4^j := by positivity
    linarith
  calc sc j * |(⌊(2:ℝ)^j * x⌋ : ℝ)| ≤ sc j * (2^j * (|x| + 1)) :=
        mul_le_mul_of_nonneg_left h1 (sc_nonneg j)
    _ = (sc j * 2^j) * (|x| + 1) := by ring
    _ ≤ (Real.exp (-(4:ℝ)^j) * (1/2)^j) * (|x| + 1) :=
        mul_le_mul_of_nonneg_right (sc_bound le_rfl) (by positivity)
    _ ≤ (1 * (1/2)^j) * (|x| + 1) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = (|x| + 1) * (1/2)^j := by ring

lemma summable_tm (x : ℝ) : Summable (tm x) := by
  refine Summable.of_norm_bounded (g := fun j => (|x| + 1) * (1/2:ℝ)^j) ?_ ?_
  · exact summable_geometric_two.mul_left _
  · intro j; rw [Real.norm_eq_abs]; exact tm_abs_le x j

lemma tm_mono {x y : ℝ} (h : x ≤ y) (j : ℕ) : tm x j ≤ tm y j := by
  unfold tm
  apply mul_le_mul_of_nonneg_left _ (sc_nonneg j)
  have h2 : (2:ℝ)^j * x ≤ 2^j * y := mul_le_mul_of_nonneg_left h (by positivity)
  exact_mod_cast Int.floor_le_floor h2

lemma T_strictMono : StrictMono T := by
  intro x y hxy
  obtain ⟨i, hi⟩ : ∃ i : ℕ, 1 ≤ (2:ℝ)^i * (y - x) := by
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (1 / (y - x)) (by norm_num : (1:ℝ) < 2)
    refine ⟨i, ?_⟩
    have : 0 < y - x := sub_pos.mpr hxy
    rw [div_lt_iff₀ this] at hi
    exact hi.le
  apply Summable.tsum_lt_tsum (i := i) (fun j => tm_mono hxy.le j) _ (summable_tm x) (summable_tm y)
  unfold tm
  apply mul_lt_mul_of_pos_left _ (sc_pos i)
  have h3 : ⌊(2:ℝ)^i * x⌋ + 1 ≤ ⌊(2:ℝ)^i * y⌋ := by
    rw [← Int.floor_add_one]
    apply Int.floor_le_floor; linarith
  have h4 : ⌊(2:ℝ)^i * x⌋ < ⌊(2:ℝ)^i * y⌋ := by omega
  exact_mod_cast h4

lemma floor_agree {k j : ℕ} (hj : j ≤ k) {x x' : ℝ}
    (h : ⌊(2:ℝ)^k * x⌋ = ⌊(2:ℝ)^k * x'⌋) : ⌊(2:ℝ)^j * x⌋ = ⌊(2:ℝ)^j * x'⌋ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  have e : ∀ t : ℝ, (2:ℝ)^j * t = ((2:ℝ)^(j+d) * t) / ((2^d : ℕ) : ℝ) := by
    intro t; push_cast; rw [pow_add]; field_simp
  rw [e x, e x', Int.floor_div_natCast, Int.floor_div_natCast, h]

lemma floor_bounds {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (j : ℕ) :
    0 ≤ (⌊(2:ℝ)^j * x⌋ : ℝ) ∧ (⌊(2:ℝ)^j * x⌋ : ℝ) ≤ 2^j := by
  constructor
  · have h0 : (0:ℝ) ≤ 2^j * x := mul_nonneg (by positivity) hx.1
    exact_mod_cast Int.floor_nonneg.mpr h0
  · calc (⌊(2:ℝ)^j * x⌋ : ℝ) ≤ 2^j * x := Int.floor_le _
      _ ≤ 2^j * 1 := mul_le_mul_of_nonneg_left hx.2 (by positivity)
      _ = 2^j := mul_one _

lemma T_close (k : ℕ) {x x₀ : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hx₀ : x₀ ∈ Icc (0:ℝ) 1)
    (h : ⌊(2:ℝ)^k * x⌋ = ⌊(2:ℝ)^k * x₀⌋) :
    |T x₀ - T x| ≤ Real.exp (-(4:ℝ)^k) * 2 := by
  unfold T
  rw [← (summable_tm x₀).tsum_sub (summable_tm x)]
  have hterm : ∀ j, ‖tm x₀ j - tm x j‖ ≤ Real.exp (-(4:ℝ)^k) * (1/2)^j := by
    intro j
    rw [Real.norm_eq_abs]
    by_cases hj : j ≤ k
    · have h2 := floor_agree hj h
      unfold tm; rw [h2, sub_self, abs_zero]; positivity
    · have hj := not_le.mp hj
      unfold tm
      rw [← mul_sub, abs_mul, abs_of_nonneg (sc_nonneg j)]
      have b1 := floor_bounds hx j
      have b2 := floor_bounds hx₀ j
      have h3 : |(⌊(2:ℝ)^j * x₀⌋ : ℝ) - ⌊(2:ℝ)^j * x⌋| ≤ 2^j := by
        rw [abs_le]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
      calc sc j * |(⌊(2:ℝ)^j * x₀⌋ : ℝ) - ⌊(2:ℝ)^j * x⌋| ≤ sc j * 2^j :=
            mul_le_mul_of_nonneg_left h3 (sc_nonneg j)
        _ ≤ _ := sc_bound hj.le
  have hs : Summable (fun j : ℕ => Real.exp (-(4:ℝ)^k) * (1/2:ℝ)^j) :=
    summable_geometric_two.mul_left _
  calc |∑' j, (tm x₀ j - tm x j)| = ‖∑' j, (tm x₀ j - tm x j)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' j : ℕ, Real.exp (-(4:ℝ)^k) * (1/2:ℝ)^j := tsum_of_norm_bounded hs.hasSum hterm
    _ = Real.exp (-(4:ℝ)^k) * 2 := by rw [tsum_mul_left, tsum_geometric_two]


lemma lint_top {x₀ : ℝ} (hx₀ : x₀ ∈ Ico (0:ℝ) 1) :
    ∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal (-Real.log |T x₀ - T x|) = ⊤ := by
  by_contra hne
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hne
  apply absurd hk
  rw [not_lt]
  have hx₀' : x₀ ∈ Icc (0:ℝ) 1 := ⟨hx₀.1, hx₀.2.le⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ⌊(2:ℝ)^k * x₀⌋ := ⟨_, rfl⟩
  have hp : (0:ℝ) < 2^k := by positivity
  have hm0 : (0:ℝ) ≤ m := by rw [hm]; exact (floor_bounds hx₀' k).1
  have hm1 : (m:ℝ) + 1 ≤ 2^k := by
    have h1 : m < 2^k := by
      rw [hm, Int.floor_lt]
      push_cast
      nlinarith [hx₀.2]
    have h2 : m + 1 ≤ 2^k := h1
    exact_mod_cast h2
  have hsub : Ico ((m:ℝ) / 2^k) (((m:ℝ) + 1) / 2^k) \ {x₀} ⊆ Icc (0:ℝ) 1 := by
    intro x hx
    obtain ⟨⟨h1, h2⟩, -⟩ := hx
    constructor
    · exact le_trans (div_nonneg hm0 hp.le) h1
    · have hb : ((m:ℝ) + 1) / 2^k ≤ 1 := by rw [div_le_one hp]; exact hm1
      linarith
  have hfl : ∀ x ∈ Ico ((m:ℝ) / 2^k) (((m:ℝ) + 1) / 2^k), ⌊(2:ℝ)^k * x⌋ = m := by
    intro x hx
    rw [Int.floor_eq_iff]
    obtain ⟨h1, h2⟩ := hx
    constructor
    · have h3 := (div_le_iff₀ hp).mp h1
      linarith
    · have h3 := (lt_div_iff₀ hp).mp h2
      linarith
  have hval : ∀ x ∈ Ico ((m:ℝ) / 2^k) (((m:ℝ) + 1) / 2^k) \ {x₀},
      ENNReal.ofReal ((4:ℝ)^k - 1) ≤ ENNReal.ofReal (-Real.log |T x₀ - T x|) := by
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    have hxI := hsub hx
    have hcl := T_close k hxI hx₀' (by rw [hfl x hx.1, hm])
    have hne : T x₀ - T x ≠ 0 :=
      sub_ne_zero.mpr (fun h => hx.2 (T_strictMono.injective h).symm)
    have hpos : 0 < |T x₀ - T x| := abs_pos.mpr hne
    have h2 : Real.log |T x₀ - T x| ≤ Real.log (Real.exp (-(4:ℝ)^k) * 2) :=
      Real.log_le_log hpos hcl
    rw [Real.log_mul (Real.exp_pos _).ne' two_ne_zero, Real.log_exp] at h2
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      linarith
    linarith
  have hvol : volume (Ico ((m:ℝ) / 2^k) (((m:ℝ) + 1) / 2^k) \ {x₀}) = ENNReal.ofReal (1 / 2^k) := by
    rw [measure_sdiff_null Real.volume_singleton, Real.volume_Ico]
    congr 1
    field_simp
    ring
  have hmeas : MeasurableSet (Ico ((m:ℝ) / 2^k) (((m:ℝ) + 1) / 2^k) \ {x₀}) :=
    measurableSet_Ico.diff (measurableSet_singleton _)
  have h41 : (0:ℝ) ≤ 4^k - 1 := by
    have : (1:ℝ) ≤ 4^k := one_le_pow₀ (by norm_num)
    linarith
  calc (k : ENNReal) ≤ ENNReal.ofReal ((4:ℝ)^k - 1) * ENNReal.ofReal (1 / 2^k) := by
        rw [← ENNReal.ofReal_mul h41, ← ENNReal.ofReal_natCast k]
        apply ENNReal.ofReal_le_ofReal
        rw [mul_one_div, le_div_iff₀ hp]
        have h4 : (4:ℝ)^k = 2^k * 2^k := by rw [← mul_pow]; norm_num
        have h5 : (k:ℝ) + 1 ≤ 2^k := by
          have : k + 1 ≤ 2^k := Nat.lt_two_pow_self
          exact_mod_cast this
        have h6 : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
        nlinarith
    _ = ∫⁻ _ in Ico ((m:ℝ) / 2^k) (((m:ℝ) + 1) / 2^k) \ {x₀}, ENNReal.ofReal ((4:ℝ)^k - 1) := by
        rw [setLIntegral_const, hvol]
    _ ≤ ∫⁻ x in Ico ((m:ℝ) / 2^k) (((m:ℝ) + 1) / 2^k) \ {x₀},
          ENNReal.ofReal (-Real.log |T x₀ - T x|) := setLIntegral_mono' hmeas hval
    _ ≤ ∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal (-Real.log |T x₀ - T x|) := lintegral_mono_set hsub

end OMA363061

open MeasureTheory Set OMA363061

theorem OMA.solution : type_of% @OMA.S_mo_363061.main := by
  have hF : Measurable (fun x : ℝ => (T x : ℂ)) :=
    Complex.measurable_ofReal.comp T_strictMono.monotone.measurable
  refine ⟨(volume.restrict (Icc (0:ℝ) 1)).map (fun x : ℝ => (T x : ℂ)), inferInstance,
    ⟨Metric.closedBall 0 (max |T 0| |T 1|), isCompact_closedBall _ _, ?_⟩, ?_, ?_⟩
  · rw [Measure.map_apply hF measurableSet_closedBall.compl,
      Measure.restrict_apply (hF measurableSet_closedBall.compl)]
    have hempty : (fun x : ℝ => (T x : ℂ)) ⁻¹' (Metric.closedBall 0 (max |T 0| |T 1|))ᶜ
        ∩ Icc (0:ℝ) 1 = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_compl_iff, Metric.mem_closedBall,
        dist_zero_right, mem_empty_iff_false, iff_false, not_and]
      intro h hx
      apply h
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_le_max_abs_abs (T_strictMono.monotone hx.1) (T_strictMono.monotone hx.2)
    rw [hempty, measure_empty]
  · intro z
    rw [Measure.map_apply hF (measurableSet_singleton z)]
    apply Set.Subsingleton.measure_zero
    intro a ha b hb
    apply T_strictMono.injective
    have hab : ((T a : ℝ) : ℂ) = (T b : ℂ) := ha.trans hb.symm
    exact_mod_cast hab
  · have h1 : (1 : ENNReal) ≤ volume.restrict (Icc (0:ℝ) 1) (Ico (0:ℝ) 1) := by
      rw [Measure.restrict_apply measurableSet_Ico, inter_eq_left.mpr Ico_subset_Icc_self,
        Real.volume_Ico]
      simp
    refine lt_of_lt_of_le zero_lt_one
      (h1.trans ((measure_mono ?_).trans (Measure.le_map_apply hF.aemeasurable _)))
    intro x₀ hx₀
    simp only [mem_preimage, mem_ofPred_eq]
    rw [lintegral_map (by fun_prop) hF, ← lint_top hx₀]
    refine lintegral_congr (fun x => ?_)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
