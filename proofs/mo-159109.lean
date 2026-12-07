import OMAStatements.S_mo_159109
import Mathlib

namespace OMA.S_mo_159109.Proof

open MeasureTheory Set Filter

private def vec (x y : ℝ) : State 2 := fun i => if i = 0 then x else y

@[simp]
private lemma vec_zero (x y : ℝ) : vec x y 0 = x := rfl

@[simp]
private lemma vec_one (x y : ℝ) : vec x y 1 = y := rfl

private lemma state2_eq_vec (z : State 2) : z = vec (z 0) (z 1) := by
  ext i
  fin_cases i <;> rfl

private lemma forall_fin2 (P : Fin 2 → Prop) (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

private lemma state2_ext {a b : State 2} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b :=
  funext (forall_fin2 (fun i => a i = b i) h0 h1)

private noncomputable def u (x₀ y₀ t : ℝ) : ℝ :=
  max 0 (Real.sqrt |x₀| - (y₀ ^ 2 / 9) * (1 - Real.exp (-9 * t / 2)))

private noncomputable def flow₁ (x₀ y₀ t : ℝ) : ℝ :=
  Real.sign x₀ * Real.exp t * (u x₀ y₀ t) ^ 2

private noncomputable def flow₂ (y₀ t : ℝ) : ℝ :=
  y₀ * Real.exp (-2 * t)

private noncomputable def flow (z : State 2) (t : ℝ) : State 2 :=
  vec (flow₁ (z 0) (z 1) t) (flow₂ (z 1) t)

private noncomputable def vf (z : State 2) : State 2 :=
  vec (z 0 - (z 1) ^ 2 * (Real.sign (z 0) * Real.sqrt |z 0|)) (-2 * z 1)

private lemma u_nonneg (x₀ y₀ t : ℝ) : 0 ≤ u x₀ y₀ t := le_max_left _ _

private lemma u_zero_left (y₀ t : ℝ) (ht : 0 ≤ t) : u 0 y₀ t = 0 := by
  unfold u
  have hexp : Real.exp (-9 * t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hsub : 0 ≤ (y₀ ^ 2 / 9) * (1 - Real.exp (-9 * t / 2)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hexp)
  rw [abs_zero, Real.sqrt_zero, zero_sub]
  exact max_eq_left (neg_nonpos.mpr hsub)

private lemma u_le_sqrt (x₀ y₀ t : ℝ) (ht : 0 ≤ t) : u x₀ y₀ t ≤ Real.sqrt |x₀| := by
  unfold u
  have hexp : Real.exp (-9 * t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hsub : 0 ≤ (y₀ ^ 2 / 9) * (1 - Real.exp (-9 * t / 2)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hexp)
  exact max_le (Real.sqrt_nonneg _) (sub_le_self _ hsub)

private lemma flow₁_continuousWithinAt (p₀ : State 2 × ℝ) (_ht₀ : 0 ≤ p₀.2) :
    ContinuousWithinAt (fun p : State 2 × ℝ => flow₁ (p.1 0) (p.1 1) p.2)
      (univ ×ˢ Ici (0 : ℝ)) p₀ := by
  have hu_cont : Continuous (fun p : State 2 × ℝ => u (p.1 0) (p.1 1) p.2) := by
    unfold u
    fun_prop
  by_cases hpos : 0 < p₀.1 0
  · have hopen : IsOpen {p : State 2 × ℝ | 0 < p.1 0} :=
      isOpen_lt continuous_const ((continuous_apply 0).comp continuous_fst)
    have hev : (fun p : State 2 × ℝ => flow₁ (p.1 0) (p.1 1) p.2) =ᶠ[nhds p₀]
        fun p : State 2 × ℝ => Real.exp p.2 * (u (p.1 0) (p.1 1) p.2) ^ 2 := by
      filter_upwards [hopen.mem_nhds hpos] with p hp
      simp only [flow₁, Real.sign_of_pos hp, one_mul]
    have hc : ContinuousAt
        (fun p : State 2 × ℝ => Real.exp p.2 * (u (p.1 0) (p.1 1) p.2) ^ 2) p₀ := by
      fun_prop
    exact (hc.continuousWithinAt).congr_of_eventuallyEq
      (hev.filter_mono nhdsWithin_le_nhds)
      (by simp only [flow₁, Real.sign_of_pos hpos, one_mul])
  · by_cases hneg : p₀.1 0 < 0
    · have hopen : IsOpen {p : State 2 × ℝ | p.1 0 < 0} :=
        isOpen_lt ((continuous_apply 0).comp continuous_fst) continuous_const
      have hev : (fun p : State 2 × ℝ => flow₁ (p.1 0) (p.1 1) p.2) =ᶠ[nhds p₀]
          fun p : State 2 × ℝ => -Real.exp p.2 * (u (p.1 0) (p.1 1) p.2) ^ 2 := by
        filter_upwards [hopen.mem_nhds hneg] with p hp
        simp only [flow₁, Real.sign_of_neg hp, neg_mul, one_mul]
      have hc : ContinuousAt
          (fun p : State 2 × ℝ => -Real.exp p.2 * (u (p.1 0) (p.1 1) p.2) ^ 2) p₀ := by
        fun_prop
      exact (hc.continuousWithinAt).congr_of_eventuallyEq
        (hev.filter_mono nhdsWithin_le_nhds)
        (by simp only [flow₁, Real.sign_of_neg hneg, neg_mul, one_mul])
    · have hz : p₀.1 0 = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      have hf₀ : flow₁ (p₀.1 0) (p₀.1 1) p₀.2 = 0 := by
        simp only [flow₁, hz, Real.sign_zero, zero_mul]
      rw [ContinuousWithinAt, hf₀, tendsto_zero_iff_norm_tendsto_zero]
      have hbound : ContinuousWithinAt (fun p : State 2 × ℝ => Real.exp p.2 * |p.1 0|)
          (univ ×ˢ Ici (0 : ℝ)) p₀ := by
        have hc : Continuous (fun p : State 2 × ℝ => Real.exp p.2 * |p.1 0|) := by fun_prop
        exact hc.continuousWithinAt
      have hbound0 : Real.exp p₀.2 * |p₀.1 0| = 0 := by simp [hz]
      rw [ContinuousWithinAt, hbound0] at hbound
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
        (Eventually.of_forall fun p => norm_nonneg _) ?_
      filter_upwards [self_mem_nhdsWithin] with p hp
      have hpt : 0 ≤ p.2 := hp.2
      rw [Real.norm_eq_abs]
      have hsgn : |Real.sign (p.1 0)| ≤ 1 := by
        rcases lt_trichotomy (p.1 0) 0 with h | h | h
        · rw [Real.sign_of_neg h]; norm_num
        · rw [h, Real.sign_zero]; norm_num
        · rw [Real.sign_of_pos h]; norm_num
      have husq : |(u (p.1 0) (p.1 1) p.2) ^ 2| ≤ |p.1 0| := by
        rw [abs_of_nonneg (sq_nonneg _)]
        calc (u (p.1 0) (p.1 1) p.2) ^ 2 ≤ (Real.sqrt |p.1 0|) ^ 2 :=
              pow_le_pow_left₀ (u_nonneg _ _ _) (u_le_sqrt _ _ _ hpt) 2
          _ = |p.1 0| := Real.sq_sqrt (abs_nonneg _)
      calc |flow₁ (p.1 0) (p.1 1) p.2|
          = |Real.sign (p.1 0)| * |Real.exp p.2| * |(u (p.1 0) (p.1 1) p.2) ^ 2| := by
              simp [flow₁, abs_mul]
        _ ≤ 1 * Real.exp p.2 * |p.1 0| := by
              rw [abs_of_pos (Real.exp_pos _)]
              refine mul_le_mul (mul_le_mul_of_nonneg_right hsgn (Real.exp_pos _).le) husq
                (abs_nonneg _) (mul_nonneg zero_le_one (Real.exp_pos _).le)
        _ = Real.exp p.2 * |p.1 0| := by rw [one_mul]

private lemma flow_continuousOn :
    ContinuousOn (Function.uncurry flow) (univ ×ˢ Ici (0 : ℝ)) := by
  intro p₀ hp₀
  rw [ContinuousWithinAt, tendsto_pi_nhds]
  refine forall_fin2 _ (flow₁_continuousWithinAt p₀ hp₀.2) ?_
  have hc : Continuous (fun p : State 2 × ℝ => flow₂ (p.1 1) p.2) := by
    unfold flow₂
    fun_prop
  exact hc.continuousWithinAt

private lemma flow_zero (z : State 2) : flow z 0 = z := by
  refine state2_ext ?_ ?_
  · dsimp only [flow, vec_zero]
    have hu0 : u (z 0) (z 1) 0 = Real.sqrt |z 0| := by
      simp [u, Real.sqrt_nonneg]
    rw [flow₁, hu0, Real.exp_zero, mul_one, Real.sq_sqrt (abs_nonneg _)]
    rcases lt_trichotomy (z 0) 0 with h | h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · rw [h, Real.sign_zero, abs_zero]; ring
    · rw [Real.sign_of_pos h, abs_of_pos h]; ring
  · simp [flow, flow₂]

private lemma flow_semiflow (z : State 2) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    flow (flow z s) t = flow z (s + t) := by
  refine state2_ext ?_ ?_
  · dsimp only [flow, vec_zero, vec_one]
    set x₀ := z 0
    set y₀ := z 1
    set I_s := (y₀ ^ 2 / 9) * (1 - Real.exp (-9 * s / 2))
    set I_st := (y₀ ^ 2 / 9) * (1 - Real.exp (-9 * (s + t) / 2))
    by_cases hv : Real.sqrt |x₀| - I_s ≤ 0
    · have hus : u x₀ y₀ s = 0 := max_eq_left hv
      have hfst : flow₁ x₀ y₀ s = 0 := by simp [flow₁, hus]
      have hIst : I_s ≤ I_st := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : -9 * (s + t) / 2 ≤ -9 * s / 2 := by linarith
        linarith [Real.exp_le_exp.mpr this]
      have hust : u x₀ y₀ (s + t) = 0 :=
        max_eq_left (by change Real.sqrt |x₀| - I_st ≤ 0; linarith)
      rw [hfst, flow₁, Real.sign_zero, zero_mul, flow₁, hust]
      ring
    · have hvpos : 0 < Real.sqrt |x₀| - I_s := not_le.mp hv
      have hus : u x₀ y₀ s = Real.sqrt |x₀| - I_s := max_eq_right hvpos.le
      have hx₀ : x₀ ≠ 0 := by
        intro h0
        have hI0 : 0 ≤ I_s :=
          mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
        rw [h0, abs_zero, Real.sqrt_zero] at hvpos
        linarith
      have hpos_val : 0 < Real.exp s * (u x₀ y₀ s) ^ 2 :=
        mul_pos (Real.exp_pos s) (sq_pos_of_pos (by rw [hus]; exact hvpos))
      have hsgn : Real.sign (flow₁ x₀ y₀ s) = Real.sign x₀ := by
        rw [flow₁]
        rcases lt_or_gt_of_ne hx₀ with h | h
        · rw [Real.sign_of_neg h]
          exact Real.sign_of_neg (by rw [mul_assoc]; exact mul_neg_of_neg_of_pos (by norm_num) hpos_val)
        · rw [Real.sign_of_pos h, one_mul]
          exact Real.sign_of_pos hpos_val
      have hsqrt_x1 : Real.sqrt |flow₁ x₀ y₀ s| = Real.exp (s / 2) * (Real.sqrt |x₀| - I_s) := by
        have habs_sgn : |Real.sign x₀| = 1 := by
          rcases lt_or_gt_of_ne hx₀ with h | h
          · rw [Real.sign_of_neg h]; norm_num
          · rw [Real.sign_of_pos h]; norm_num
        rw [flow₁, abs_mul, abs_mul, habs_sgn, one_mul, abs_of_pos (Real.exp_pos s),
          abs_of_nonneg (sq_nonneg _), Real.sqrt_mul (Real.exp_pos s).le,
          Real.sqrt_sq (by rw [hus]; exact hvpos.le), hus, Real.exp_half s]
      have hI_rel : (flow₂ y₀ s ^ 2 / 9) * (1 - Real.exp (-9 * t / 2)) =
          Real.exp (s / 2) * (I_st - I_s) := by
        have hexp_s : Real.exp (-4 * s) = Real.exp (s / 2) * Real.exp (-9 * s / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        have hexp_st : Real.exp (-4 * s) * Real.exp (-9 * t / 2) =
            Real.exp (s / 2) * Real.exp (-9 * (s + t) / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have hsq : flow₂ y₀ s ^ 2 = y₀ ^ 2 * Real.exp (-4 * s) := by
          rw [flow₂, mul_pow, ← Real.exp_nat_mul]
          congr 2
          ring
        rw [hsq]
        calc y₀ ^ 2 * Real.exp (-4 * s) / 9 * (1 - Real.exp (-9 * t / 2))
            = (y₀ ^ 2 / 9) * (Real.exp (-4 * s) - Real.exp (-4 * s) * Real.exp (-9 * t / 2)) := by
                ring
          _ = (y₀ ^ 2 / 9) * (Real.exp (-4 * s) -
                Real.exp (s / 2) * Real.exp (-9 * (s + t) / 2)) := by
                rw [hexp_st]
          _ = (y₀ ^ 2 / 9) * (Real.exp (s / 2) * Real.exp (-9 * s / 2) -
                Real.exp (s / 2) * Real.exp (-9 * (s + t) / 2)) := by
                rw [hexp_s]
          _ = Real.exp (s / 2) * (I_st - I_s) := by
                change _ = Real.exp (s / 2) * (y₀ ^ 2 / 9 * (1 - Real.exp (-9 * (s + t) / 2)) -
                  y₀ ^ 2 / 9 * (1 - Real.exp (-9 * s / 2)))
                ring
      have hu_rel : u (flow₁ x₀ y₀ s) (flow₂ y₀ s) t =
          Real.exp (s / 2) * u x₀ y₀ (s + t) := by
        rw [u, hsqrt_x1, hI_rel, u, ← mul_sub]
        have hmax : max (0 : ℝ) (Real.exp (s / 2) * (Real.sqrt |x₀| - I_st)) =
            Real.exp (s / 2) * max 0 (Real.sqrt |x₀| - I_st) := by
          rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_zero]
        convert hmax using 2
        ring
      rw [flow₁, hsgn, hu_rel, mul_pow, ← Real.exp_nat_mul]
      have hexp2 : Real.exp (↑(2 : ℕ) * (s / 2)) = Real.exp s := by congr 1; ring
      rw [hexp2]
      calc Real.sign x₀ * Real.exp t * (Real.exp s * u x₀ y₀ (s + t) ^ 2)
          = Real.sign x₀ * (Real.exp s * Real.exp t) * u x₀ y₀ (s + t) ^ 2 := by ring
        _ = Real.sign x₀ * Real.exp (s + t) * u x₀ y₀ (s + t) ^ 2 := by rw [Real.exp_add]
        _ = flow₁ x₀ y₀ (s + t) := rfl
  · dsimp only [flow, vec_one, flow₂]
    calc z 1 * Real.exp (-2 * s) * Real.exp (-2 * t)
        = z 1 * (Real.exp (-2 * s) * Real.exp (-2 * t)) := by ring
      _ = z 1 * Real.exp (-2 * (s + t)) := by rw [← Real.exp_add]; congr 2; ring

private lemma hasDerivAt_max_zero_sq (r : ℝ) :
    HasDerivAt (fun x : ℝ => (max 0 x) ^ 2) (2 * max 0 r) r := by
  by_cases hr0 : 0 < r
  · have h : (fun x : ℝ => (max 0 x) ^ 2) =ᶠ[nhds r] fun x => x ^ 2 :=
      (eventually_gt_nhds hr0).mono fun x hx => by dsimp only; rw [max_eq_right hx.le]
    rw [max_eq_right hr0.le]
    have hpow := ((hasDerivAt_id r).pow 2).congr_of_eventuallyEq h
    have hd : ((2 : ℕ) : ℝ) * r ^ (2 - 1) * 1 = 2 * r := by norm_num
    rw [id_eq] at hpow
    rwa [hd] at hpow
  · by_cases hr0' : r < 0
    · have h : (fun x : ℝ => (max 0 x) ^ 2) =ᶠ[nhds r] fun _ => 0 :=
        (eventually_lt_nhds hr0').mono fun x hx => by dsimp only; rw [max_eq_left hx.le]; norm_num
      rw [max_eq_left hr0'.le, mul_zero]
      exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq h
    · have hr : r = 0 := le_antisymm (not_lt.mp hr0) (not_lt.mp hr0')
      subst hr
      rw [max_self, mul_zero, hasDerivAt_iff_isLittleO]
      refine Asymptotics.isLittleO_iff.mpr fun {c} hc => ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with x hx
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
      simp only [sub_zero, max_self, smul_zero,
        Real.norm_eq_abs, zero_pow (by norm_num : 2 ≠ 0)]
      have hm : |max 0 x| ≤ |x| := by
        rw [abs_of_nonneg (le_max_left 0 x)]
        exact max_le (abs_nonneg x) (le_abs_self x)
      calc |(max 0 x) ^ 2| = |max 0 x| * |max 0 x| := by
            rw [abs_of_nonneg (sq_nonneg _), ← sq, sq_abs]
        _ ≤ |x| * |x| := mul_le_mul hm hm (abs_nonneg _) (abs_nonneg _)
        _ ≤ c * |x| := mul_le_mul_of_nonneg_right hx.le (abs_nonneg _)

private lemma flow_hasDerivWithinAt (z : State 2) (t : ℝ) (_ : 0 ≤ t) :
    HasDerivWithinAt (flow z) (vf (flow z t)) (Ici 0) t := by
  refine (hasDerivAt_pi.mpr (forall_fin2 _ ?_ ?_)).hasDerivWithinAt
  · dsimp only [flow, vec_zero, vf, vec_one]
    set x₀ := z 0
    set y₀ := z 1
    have hlin : HasDerivAt (fun s : ℝ => -9 * s / 2) (-9 / 2) t := by
      have h1 := ((hasDerivAt_id t).const_mul (-9 : ℝ)).div_const (2 : ℝ)
      have hd : (-9 : ℝ) * 1 / 2 = -9 / 2 := by ring
      rwa [hd] at h1
    have hexp_raw := (hasDerivAt_const t (1 : ℝ)).sub hlin.exp
    have hd1 : 0 - Real.exp (-9 * t / 2) * (-9 / 2) = -((-9 / 2) * Real.exp (-9 * t / 2)) := by
      ring
    rw [hd1] at hexp_raw
    have hmul_raw := hexp_raw.const_mul (y₀ ^ 2 / 9)
    have hg_raw := (hasDerivAt_const t (Real.sqrt |x₀|)).sub hmul_raw
    have hd2 : 0 - y₀ ^ 2 / 9 * -((-9 / 2) * Real.exp (-9 * t / 2)) =
        -(y₀ ^ 2 / 2) * Real.exp (-9 * t / 2) := by ring
    rw [hd2] at hg_raw
    change HasDerivAt (fun s => Real.sqrt |x₀| - (y₀ ^ 2 / 9) * (1 - Real.exp (-9 * s / 2)))
        (-(y₀ ^ 2 / 2) * Real.exp (-9 * t / 2)) t at hg_raw
    have hu2_raw := (hasDerivAt_max_zero_sq
      (Real.sqrt |x₀| - (y₀ ^ 2 / 9) * (1 - Real.exp (-9 * t / 2)))).comp t hg_raw
    have hprod_raw := (Real.hasDerivAt_exp t).mul hu2_raw
    have hfull_raw := hprod_raw.const_mul (Real.sign x₀)
    have hsign_sqrt :
        Real.sign (flow₁ x₀ y₀ t) * Real.sqrt |flow₁ x₀ y₀ t| =
          Real.sign x₀ * Real.exp (t / 2) * u x₀ y₀ t := by
      by_cases hx₀ : x₀ = 0
      · simp [flow₁, hx₀]
      · by_cases hu0 : u x₀ y₀ t = 0
        · simp [flow₁, hu0]
        · have hupos : 0 < u x₀ y₀ t := lt_of_le_of_ne (u_nonneg x₀ y₀ t) (Ne.symm hu0)
          have hpos : 0 < Real.exp t * (u x₀ y₀ t) ^ 2 :=
            mul_pos (Real.exp_pos t) (sq_pos_of_pos hupos)
          have hsgn : Real.sign (flow₁ x₀ y₀ t) = Real.sign x₀ := by
            rw [flow₁]
            rcases lt_or_gt_of_ne hx₀ with h | h
            · rw [Real.sign_of_neg h]
              exact Real.sign_of_neg (by rw [mul_assoc]; exact mul_neg_of_neg_of_pos (by norm_num) hpos)
            · rw [Real.sign_of_pos h, one_mul]
              exact Real.sign_of_pos hpos
          have habs : |Real.sign x₀| = 1 := by
            rcases lt_or_gt_of_ne hx₀ with h | h
            · rw [Real.sign_of_neg h]; norm_num
            · rw [Real.sign_of_pos h]; norm_num
          rw [hsgn, flow₁, abs_mul, abs_mul, habs, one_mul, abs_of_pos (Real.exp_pos t),
            abs_of_nonneg (sq_nonneg _), Real.sqrt_mul (Real.exp_pos t).le,
            Real.sqrt_sq hupos.le, Real.exp_half t]
          ring
    have hexp_rel : Real.exp t * Real.exp (-9 * t / 2) =
        (Real.exp (-2 * t)) ^ 2 * Real.exp (t / 2) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      norm_num
      ring
    have hd_eq :
        Real.sign x₀ *
            (Real.exp t * max 0 (Real.sqrt |x₀| - y₀ ^ 2 / 9 * (1 - Real.exp (-9 * t / 2))) ^ 2 +
              Real.exp t *
                (2 * max 0 (Real.sqrt |x₀| - y₀ ^ 2 / 9 * (1 - Real.exp (-9 * t / 2))) *
                  (-(y₀ ^ 2 / 2) * Real.exp (-9 * t / 2)))) =
          flow₁ x₀ y₀ t - flow₂ y₀ t ^ 2 * (Real.sign (flow₁ x₀ y₀ t) * Real.sqrt |flow₁ x₀ y₀ t|) := by
      rw [hsign_sqrt]
      change Real.sign x₀ * (Real.exp t * u x₀ y₀ t ^ 2 +
          Real.exp t * (2 * u x₀ y₀ t * (-(y₀ ^ 2 / 2) * Real.exp (-9 * t / 2)))) = _
      calc Real.sign x₀ * (Real.exp t * u x₀ y₀ t ^ 2 +
              Real.exp t * (2 * u x₀ y₀ t * (-(y₀ ^ 2 / 2) * Real.exp (-9 * t / 2))))
          = Real.sign x₀ * Real.exp t * u x₀ y₀ t ^ 2 -
              Real.sign x₀ * y₀ ^ 2 * (Real.exp t * Real.exp (-9 * t / 2)) * u x₀ y₀ t := by ring
        _ = Real.sign x₀ * Real.exp t * u x₀ y₀ t ^ 2 -
              Real.sign x₀ * y₀ ^ 2 * (Real.exp (-2 * t) ^ 2 * Real.exp (t / 2)) * u x₀ y₀ t := by
            rw [hexp_rel]
        _ = flow₁ x₀ y₀ t - flow₂ y₀ t ^ 2 * (Real.sign x₀ * Real.exp (t / 2) * u x₀ y₀ t) := by
            rw [flow₁, flow₂]; ring
    dsimp only [Function.comp_def] at hfull_raw
    rw [hd_eq] at hfull_raw
    exact hfull_raw.congr_of_eventuallyEq
      (Eventually.of_forall fun s => by simp [flow₁, u, mul_assoc])
  · dsimp only [flow, vec_one, vf, flow₂]
    have hlin : HasDerivAt (fun s : ℝ => -2 * s) (-2) t := by
      have h1 := (hasDerivAt_id t).const_mul (-2 : ℝ)
      have hd : (-2 : ℝ) * 1 = -2 := by ring
      rwa [hd] at h1
    have hraw := hlin.exp.const_mul (z 1)
    have hd : z 1 * (Real.exp (-2 * t) * -2) = -2 * (z 1 * Real.exp (-2 * t)) := by ring
    rwa [hd] at hraw

private lemma zero_unstable_equilibrium : IsUnstableEquilibrium vf 0 := by
  refine ⟨state2_ext (by simp [vf]) (by simp [vf]), ?_⟩
  let D : State 2 →L[ℝ] State 2 :=
    (ContinuousLinearMap.proj (0 : Fin 2)).smulRight (vec 1 0) +
      (ContinuousLinearMap.proj (1 : Fin 2)).smulRight (vec 0 (-2))
  refine ⟨D, 1, 0, vec 1 0, 0, ?_, one_pos, Or.inl (fun h => by
      have := congr_fun h 0
      simp at this), ?_, ?_⟩
  · rw [hasFDerivAt_iff_isLittleO]
    refine Asymptotics.isLittleO_iff.mpr fun {c} hc => ?_
    have hδ : 0 < min (1 : ℝ) (c ^ 2) := lt_min one_pos (sq_pos_of_pos hc)
    filter_upwards [Metric.ball_mem_nhds (0 : State 2) hδ] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hzn1 : ‖z‖ ≤ 1 := (hz.trans_le (min_le_left _ _)).le
    have hzc2 : ‖z‖ ≤ c ^ 2 := (hz.trans_le (min_le_right _ _)).le
    have hsqrt : Real.sqrt ‖z‖ ≤ c := Real.sqrt_le_iff.mpr ⟨hc.le, hzc2⟩
    have hz0 : |z 0| ≤ ‖z‖ := norm_le_pi_norm z 0
    have hz1 : |z 1| ≤ ‖z‖ := norm_le_pi_norm z 1
    have hdiff : ∀ i : Fin 2, ‖(vf z - vf 0 - D (z - 0)) i‖ ≤ c * ‖z‖ :=
      forall_fin2 (fun i => ‖(vf z - vf 0 - D (z - 0)) i‖ ≤ c * ‖z‖)
      (by
        have hval : (vf z - vf 0 - D (z - 0)) 0 =
            -(z 1) ^ 2 * (Real.sign (z 0) * Real.sqrt |z 0|) := by
          simp [vf, D, vec]
        rw [hval, Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_sq]
        have hsgn : |Real.sign (z 0)| ≤ 1 := by
          rcases lt_trichotomy (z 0) 0 with h | h | h
          · rw [Real.sign_of_neg h]; norm_num
          · rw [h, Real.sign_zero]; norm_num
          · rw [Real.sign_of_pos h]; norm_num
        calc z 1 ^ 2 * (|Real.sign (z 0)| * |(Real.sqrt |z 0|)|)
            = |z 1| ^ 2 * (|Real.sign (z 0)| * |(Real.sqrt |z 0|)|) := by rw [sq_abs]
          _ ≤ ‖z‖ ^ 2 * (1 * Real.sqrt ‖z‖) := by
              rw [abs_of_nonneg (Real.sqrt_nonneg _)]
              refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hz1 2)
                (mul_le_mul hsgn (Real.sqrt_le_sqrt hz0) (Real.sqrt_nonneg _) zero_le_one)
                (by positivity) (by positivity)
          _ = ‖z‖ * (‖z‖ * Real.sqrt ‖z‖) := by ring
          _ ≤ ‖z‖ * (1 * c) := by
              refine mul_le_mul_of_nonneg_left
                (mul_le_mul hzn1 hsqrt (Real.sqrt_nonneg _) zero_le_one) (norm_nonneg _)
          _ = c * ‖z‖ := by ring)
      (by
        have hval : (vf z - vf 0 - D (z - 0)) 1 = 0 := by
          simp [vf, D, vec]; ring
        rw [hval, norm_zero]
        exact mul_nonneg hc.le (norm_nonneg _))
    have hznorm : ‖z - 0‖ = ‖z‖ := by rw [sub_zero]
    rw [hznorm]
    exact (pi_norm_le_iff_of_nonneg (mul_nonneg hc.le (norm_nonneg _))).mpr hdiff
  · exact state2_ext (by simp [D]) (by simp [D])
  · exact state2_ext (by simp [D]) (by simp [D])

private lemma lyapunov_exists :
    ∃ V : State 2 → ℝ, ∀ z : State 2,
      ∃ dV : State 2 →L[ℝ] ℝ, HasFDerivAt V dV z ∧ (vf z ≠ 0 → dV (vf z) < 0) := by
  refine ⟨fun z => (z 1) ^ 2 - (z 0) ^ 2 / (1 + (z 0) ^ 2), fun z => ?_⟩
  let p₀ : State 2 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p₁ : State 2 →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hp₀ : HasFDerivAt (fun w : State 2 => w 0) p₀ z := p₀.hasFDerivAt
  have hp₁ : HasFDerivAt (fun w : State 2 => w 1) p₁ z := p₁.hasFDerivAt
  have hden : 1 + (z 0) ^ 2 ≠ 0 := by positivity
  have hnum_r : HasDerivAt (fun t : ℝ => t ^ 2) (2 * z 0) (z 0) := by
    have h1 := (hasDerivAt_id (z 0)).pow 2
    have hd : ((2 : ℕ) : ℝ) * (z 0) ^ (2 - 1) * 1 = 2 * z 0 := by simp
    rw [id_eq] at h1
    rwa [hd] at h1
  have hden_r : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * z 0) (z 0) := by
    have h1 := (hasDerivAt_const (z 0) (1 : ℝ)).add hnum_r
    have hd : 0 + 2 * z 0 = 2 * z 0 := zero_add _
    rwa [hd] at h1
  have hdiv_r := hnum_r.div hden_r hden
  have hdiv : HasFDerivAt (fun w : State 2 => (w 0) ^ 2 / (1 + (w 0) ^ 2))
      (((2 * z 0 * (1 + z 0 ^ 2) - z 0 ^ 2 * (2 * z 0)) / (1 + z 0 ^ 2) ^ 2) • p₀) z := by
    simpa only [Function.comp_def, Pi.div_apply] using hdiv_r.comp_hasFDerivAt z hp₀
  have hy2_r : HasDerivAt (fun t : ℝ => t ^ 2) (2 * z 1) (z 1) := by
    have h1 := (hasDerivAt_id (z 1)).pow 2
    have hd : ((2 : ℕ) : ℝ) * (z 1) ^ (2 - 1) * 1 = 2 * z 1 := by simp
    rw [id_eq] at h1
    rwa [hd] at h1
  have hy2 : HasFDerivAt (fun w : State 2 => (w 1) ^ 2) ((2 * z 1) • p₁) z := by
    simpa only [Function.comp_def] using hy2_r.comp_hasFDerivAt z hp₁
  let dV := (2 * z 1) • p₁ -
    (((2 * z 0 * (1 + z 0 ^ 2) - z 0 ^ 2 * (2 * z 0)) / (1 + z 0 ^ 2) ^ 2) • p₀)
  refine ⟨dV, hy2.sub hdiv, fun hvf => ?_⟩
  have hz_ne : z ≠ 0 := by
    intro h0
    apply hvf
    exact state2_ext (by simp [vf, h0]) (by simp [vf, h0])
  set x := z 0
  set y := z 1
  have heval : dV (vf z) =
      -4 * y ^ 2 - 2 * x ^ 2 / (1 + x ^ 2) ^ 2 +
        y ^ 2 * (2 * |x| * Real.sqrt |x| / (1 + x ^ 2) ^ 2) := by
    simp only [dV, sub_apply, smul_apply,
      p₀, p₁, ContinuousLinearMap.proj_apply, smul_eq_mul, vf, vec_zero, vec_one]
    change (2 * y) * (-2 * y) -
        ((2 * x * (1 + x ^ 2) - x ^ 2 * (2 * x)) / (1 + x ^ 2) ^ 2) *
          (x - y ^ 2 * (Real.sign x * Real.sqrt |x|)) =
      -4 * y ^ 2 - 2 * x ^ 2 / (1 + x ^ 2) ^ 2 +
        y ^ 2 * (2 * |x| * Real.sqrt |x| / (1 + x ^ 2) ^ 2)
    have hmul_sgn : x * Real.sign x = |x| := by
      rcases lt_trichotomy x 0 with hx | hx | hx
      · rw [Real.sign_of_neg hx, abs_of_neg hx]; ring
      · rw [hx, Real.sign_zero, abs_zero]; ring
      · rw [Real.sign_of_pos hx, abs_of_pos hx]; ring
    field_simp [hden]
    linear_combination 2 * y ^ 2 * Real.sqrt |x| * hmul_sgn
  have hbound_num : 2 * |x| * Real.sqrt |x| ≤ 2 * (1 + x ^ 2) ^ 2 := by
    have h1 : |x| * Real.sqrt |x| ≤ 1 + x ^ 2 := by
      by_cases hx1 : |x| ≤ 1
      · calc |x| * Real.sqrt |x| ≤ 1 * Real.sqrt 1 :=
              mul_le_mul hx1 (Real.sqrt_le_sqrt hx1) (Real.sqrt_nonneg _) zero_le_one
          _ = 1 := by simp
          _ ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
      · have hxgt : 1 < |x| := not_le.mp hx1
        have hsqle : Real.sqrt |x| ≤ |x| := Real.sqrt_le_iff.mpr ⟨hxgt.le.trans' zero_le_one,
          le_self_pow₀ hxgt.le (by norm_num : 2 ≠ 0)⟩
        calc |x| * Real.sqrt |x| ≤ |x| * |x| :=
              mul_le_mul_of_nonneg_left hsqle (abs_nonneg _)
          _ = x ^ 2 := by rw [← sq, sq_abs]
          _ ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
    have h1le : 1 ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
    have hsq : 1 + x ^ 2 ≤ (1 + x ^ 2) ^ 2 := by nlinarith
    linarith
  have hfrac : 2 * |x| * Real.sqrt |x| / (1 + x ^ 2) ^ 2 ≤ 2 :=
    (div_le_iff₀ (by positivity : 0 < (1 + x ^ 2) ^ 2)).mpr (by linarith)
  have hmain_le : dV (vf z) ≤ -2 * y ^ 2 - 2 * x ^ 2 / (1 + x ^ 2) ^ 2 := by
    rw [heval]
    have hmul : y ^ 2 * (2 * |x| * Real.sqrt |x| / (1 + x ^ 2) ^ 2) ≤ y ^ 2 * 2 :=
      mul_le_mul_of_nonneg_left hfrac (sq_nonneg y)
    linarith
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    exact hz_ne (state2_ext h.1 h.2)
  rcases hxy with hx0 | hy0
  · have hxpos : 0 < 2 * x ^ 2 / (1 + x ^ 2) ^ 2 := by positivity
    have hy0le : -2 * y ^ 2 ≤ 0 := by linarith [sq_nonneg y]
    linarith
  · have hypos : 0 < 2 * y ^ 2 := by positivity
    have hx0le : 0 ≤ 2 * x ^ 2 / (1 + x ^ 2) ^ 2 := by positivity
    linarith

private lemma bad_set_pos_measure :
    volume {z : State 2 | ∃ p : State 2, IsUnstableEquilibrium vf p ∧
      IsOmegaLimitPoint (flow z) p} ≠ 0 := by
  let R : Set (State 2) :=
    Set.pi univ (fun i => if i = 0 then Icc (-1 : ℝ) 1 else Icc (4 : ℝ) 5)
  have hsub : R ⊆ {z : State 2 | ∃ p : State 2, IsUnstableEquilibrium vf p ∧
      IsOmegaLimitPoint (flow z) p} := by
    intro z hz
    refine ⟨0, zero_unstable_equilibrium, fun T ε hε => ?_⟩
    have hz0 : z 0 ∈ Icc (-1 : ℝ) 1 := hz 0 (mem_univ 0)
    have hz1 : z 1 ∈ Icc (4 : ℝ) 5 := hz 1 (mem_univ 1)
    have hsqrt_le : Real.sqrt |z 0| ≤ 1 := by
      have habs : |z 0| ≤ 1 := abs_le.mpr hz0
      calc Real.sqrt |z 0| ≤ Real.sqrt 1 := Real.sqrt_le_sqrt habs
        _ = 1 := Real.sqrt_one
    have hy_sq : 16 ≤ (z 1) ^ 2 := by
      have h4 : 4 ≤ z 1 := hz1.1
      nlinarith
    have hle_exp : Real.exp (-9 / 2 : ℝ) ≤ 2 / 11 := by
      have h1 : (11 / 2 : ℝ) < Real.exp (9 / 2) := by
        linarith [Real.add_one_lt_exp (by norm_num : (9 / 2 : ℝ) ≠ 0)]
      have hneg : (-9 / 2 : ℝ) = -(9 / 2) := by ring
      rw [hneg, Real.exp_neg]
      exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)
    have ht_pick : ∃ t : ℝ, max (max 0 T) 1 ≤ t ∧ 5 * Real.exp (-2 * t) < ε := by
      have htlim : Tendsto (fun t : ℝ => 5 * Real.exp (-2 * t)) atTop (nhds 0) := by
        have hlim : Tendsto (fun t : ℝ => -2 * t) atTop atBot :=
          tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)
        simpa using (Real.tendsto_exp_atBot.comp hlim).const_mul (5 : ℝ)
      obtain ⟨t₁, ht₁⟩ := (htlim.eventually (Iio_mem_nhds hε)).exists_forall_of_atTop
      exact ⟨max (max (max 0 T) 1) t₁, le_max_left _ _, ht₁ _ (le_max_right _ _)⟩
    obtain ⟨t, htge, hεt⟩ := ht_pick
    have ht1 : 1 ≤ t := (le_max_right _ _).trans htge
    have htT : max 0 T ≤ t := (le_max_left _ _).trans htge
    have hexp_t : Real.exp (-9 * t / 2) ≤ 2 / 11 := by
      have : -9 * t / 2 ≤ -9 / 2 := by linarith
      exact (Real.exp_le_exp.mpr this).trans hle_exp
    have hu0 : u (z 0) (z 1) t = 0 := by
      apply max_eq_left
      have h1 : (9 / 11 : ℝ) ≤ 1 - Real.exp (-9 * t / 2) := by linarith
      have h2 : (16 / 9 : ℝ) * (9 / 11) ≤ ((z 1) ^ 2 / 9) * (1 - Real.exp (-9 * t / 2)) :=
        mul_le_mul (by linarith) h1 (by positivity) (by positivity)
      linarith
    have hflow0 : (flow z t) 0 = 0 := by
      simp [flow, flow₁, hu0]
    have hdist : dist (flow z t) 0 < ε := by
      rw [dist_zero_right]
      refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).mpr
        (forall_fin2 _ (by rw [hflow0, norm_zero]; positivity)
          (by
            have hypos : 0 ≤ (flow z t) 1 := by
              simp only [flow, vec_one, flow₂]
              exact mul_nonneg (by linarith [hz1.1]) (Real.exp_pos _).le
            rw [Real.norm_eq_abs, abs_of_nonneg hypos]
            simp only [flow, vec_one, flow₂]
            exact mul_le_mul_of_nonneg_right hz1.2 (Real.exp_pos _).le))) hεt
    exact ⟨t, htT, hdist⟩
  intro hnull
  have hR0 : volume R = 0 := measure_mono_null hsub hnull
  have hpi : volume R = ∏ i : Fin 2, volume (if i = 0 then Icc (-1 : ℝ) 1 else Icc (4 : ℝ) 5) :=
    Measure.pi_pi _ _
  rw [hpi, Fin.prod_univ_two] at hR0
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Real.volume_Icc] at hR0
  norm_num at hR0

private lemma main_disproof :
    ¬ (∀ (n : ℕ) (f : State n → State n) (flow : State n → ℝ → State n),
        ContinuousOn (Function.uncurry flow) (Set.univ ×ˢ Set.Ici (0 : ℝ)) →
        (∀ x, flow x 0 = x) →
        (∀ (x : State n) (s t : ℝ), 0 ≤ s → 0 ≤ t → flow (flow x s) t = flow x (s + t)) →
        (∀ (x : State n) (t : ℝ), 0 ≤ t →
          HasDerivWithinAt (flow x) (f (flow x t)) (Set.Ici 0) t) →
        (∃ V : State n → ℝ, ∀ x : State n,
          ∃ dV : State n →L[ℝ] ℝ, HasFDerivAt V dV x ∧ (f x ≠ 0 → dV (f x) < 0)) →
        volume {x : State n | ∃ p : State n, IsUnstableEquilibrium f p ∧
          IsOmegaLimitPoint (flow x) p} = 0) := by
  intro h
  exact bad_set_pos_measure
    (h 2 vf flow flow_continuousOn flow_zero flow_semiflow flow_hasDerivWithinAt lyapunov_exists)

end OMA.S_mo_159109.Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159109.main) :=
  OMA.S_mo_159109.Proof.main_disproof
