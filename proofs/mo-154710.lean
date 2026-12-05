import OMAStatements.S_mo_154710

/-!
# Proof of OMA.S_mo_154710.main

We use the cusp domain `Ω = {(x, y) : ℝ × ℝ | 0 < x ∧ 0 < y ∧ y < exp (-2 * x)}` and
`u (x, y) = y * exp x`.
- `Ω` is open and path-connected (hence connected).
- `u` is smooth on `ℝ × ℝ`, with `u_xx + u_yy = u` and `u_xy = exp x`.
- On `Ω`, `u(x, y)² ≤ exp (-2 * x)`, whose `y`-slice integral has length `exp (-2 * x)`, so the
  2D `L²` integral is bounded by `∫_{x > 0} exp (-4 * x) dx ≤ ∑_{n=0}^∞ exp (-4 * n) < ∞`.
- By contrast, `u_xy(x, y)² = exp (2 * x)` has `y`-slice integral `exp (-2 * x) * exp (2 * x) = 1`
  for every `x > 0`, so its `L²(Ω)` norm is infinite.
-/

namespace OMA.P_mo_154710

open MeasureTheory
open scoped ENNReal

private noncomputable def cusp : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ p.2 < Real.exp (-2 * p.1)}

private noncomputable def uFn (p : ℝ × ℝ) : ℝ :=
  p.2 * Real.exp p.1

private lemma cusp_isOpen : IsOpen cusp := by
  have heq : cusp =
      {p : ℝ × ℝ | 0 < p.1} ∩ ({p : ℝ × ℝ | 0 < p.2} ∩ {p : ℝ × ℝ | p.2 < Real.exp (-2 * p.1)}) := by
    ext p
    simp [cusp]
  rw [heq]
  have h1 : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  have h3 : IsOpen {p : ℝ × ℝ | p.2 < Real.exp (-2 * p.1)} :=
    isOpen_lt continuous_snd (Real.continuous_exp.comp (continuous_const.mul continuous_fst))
  exact h1.inter (h2.inter h3)

private lemma cusp_isConnected : IsConnected cusp := by
  let p0 : ℝ × ℝ := (1, Real.exp (-2) / 2)
  have hp0 : p0 ∈ cusp := by
    refine ⟨by norm_num, by positivity, ?_⟩
    dsimp only [p0]
    have hexp : 0 < Real.exp (-2 * (1 : ℝ)) := Real.exp_pos _
    norm_num at hexp ⊢
    linarith
  refine IsPathConnected.isConnected ⟨p0, hp0, ?_⟩
  intro q hq
  rcases q with ⟨x, y⟩
  rcases hq with ⟨hx, hy0, hy1⟩
  let mid : ℝ × ℝ := (x, Real.exp (-2 * x) / 2)
  have hmid : mid ∈ cusp := by
    refine ⟨hx, by positivity, ?_⟩
    dsimp only [mid]
    have hexp : 0 < Real.exp (-2 * x) := Real.exp_pos _
    linarith
  let γ1 : Path p0 mid :=
    { toFun := fun t => ((1 - (t : ℝ)) * 1 + (t : ℝ) * x,
        Real.exp (-2 * ((1 - (t : ℝ)) * 1 + (t : ℝ) * x)) / 2)
      continuous_toFun := by continuity
      source' := by simp [p0]
      target' := by simp [mid] }
  let γ2 : Path mid (x, y) :=
    { toFun := fun t => (x, (1 - (t : ℝ)) * (Real.exp (-2 * x) / 2) + (t : ℝ) * y)
      continuous_toFun := by continuity
      source' := by simp [mid]
      target' := by simp }
  have hj1 : JoinedIn cusp p0 mid := by
    refine ⟨γ1, fun t => ?_⟩
    have hx' : 0 < x := hx
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    have hx_t : 0 < (1 - (t : ℝ)) * 1 + (t : ℝ) * x := by
      rcases eq_or_lt_of_le ht0 with ht_eq | ht_pos
      · rw [← ht_eq]; norm_num
      · have : 0 ≤ (1 - (t : ℝ)) * 1 := by linarith
        nlinarith
    dsimp [γ1]
    refine ⟨hx_t, by positivity, ?_⟩
    have hexp : 0 < Real.exp (-2 * ((1 - (t : ℝ)) * 1 + (t : ℝ) * x)) := Real.exp_pos _
    linarith
  have hj2 : JoinedIn cusp mid (x, y) := by
    refine ⟨γ2, fun t => ?_⟩
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    dsimp [γ2]
    refine ⟨hx, ?_, ?_⟩
    · have ha : 0 < Real.exp (-2 * x) / 2 := by positivity
      nlinarith
    · have hexp : 0 < Real.exp (-2 * x) := Real.exp_pos _
      have ha : Real.exp (-2 * x) / 2 < Real.exp (-2 * x) := by linarith
      nlinarith
  exact hj1.trans hj2

private lemma u_iteratedDeriv_x (x y : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => uFn (t, y)) x = uFn (x, y) := by
  have h1 : ∀ t : ℝ, deriv (fun s : ℝ => uFn (s, y)) t = y * Real.exp t := by
    intro t
    exact ((Real.hasDerivAt_exp t).const_mul y).deriv
  have hfun : deriv (fun s : ℝ => uFn (s, y)) = fun t : ℝ => y * Real.exp t :=
    funext h1
  rw [iteratedDeriv_succ, iteratedDeriv_one, hfun]
  exact ((Real.hasDerivAt_exp x).const_mul y).deriv

private lemma u_iteratedDeriv_y (x y : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => uFn (x, t)) y = 0 := by
  have h1 : ∀ t : ℝ, deriv (fun s : ℝ => uFn (x, s)) t = Real.exp x := by
    intro t
    have hid : HasDerivAt (fun s : ℝ => s * Real.exp x) (1 * Real.exp x) t :=
      (hasDerivAt_id t).mul_const (Real.exp x)
    simpa only [one_mul, uFn] using hid.deriv
  have hfun : deriv (fun s : ℝ => uFn (x, s)) = fun _ : ℝ => Real.exp x :=
    funext h1
  rw [iteratedDeriv_succ, iteratedDeriv_one, hfun]
  exact deriv_const y (Real.exp x)

private lemma u_deriv_xy (x y : ℝ) :
    deriv (fun t : ℝ => deriv (fun s : ℝ => uFn (s, t)) x) y = Real.exp x := by
  have h1 : ∀ t : ℝ, deriv (fun s : ℝ => uFn (s, t)) x = t * Real.exp x := by
    intro t
    exact ((Real.hasDerivAt_exp x).const_mul t).deriv
  have hfun : (fun t : ℝ => deriv (fun s : ℝ => uFn (s, t)) x) = fun t : ℝ => t * Real.exp x :=
    funext h1
  rw [hfun]
  have hid : HasDerivAt (fun t : ℝ => t * Real.exp x) (1 * Real.exp x) y :=
    (hasDerivAt_id y).mul_const (Real.exp x)
  simpa only [one_mul] using hid.deriv

private lemma geometric_exp_lintegral_lt_top :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-4 * x)) < ⊤ := by
  have hsub : Set.Ioi (0 : ℝ) ⊆ ⋃ n : ℕ, Set.Ico (n : ℝ) (n + 1 : ℝ) := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨Nat.floor x, ?_⟩
    have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
    exact ⟨Nat.floor_le hx0, Nat.lt_floor_add_one x⟩
  have hle1 :
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-4 * x)) ≤
        ∫⁻ x in ⋃ n : ℕ, Set.Ico (n : ℝ) (n + 1 : ℝ),
          ENNReal.ofReal (Real.exp (-4 * x)) :=
    lintegral_mono_set hsub
  have hle2 :
      ∫⁻ x in ⋃ n : ℕ, Set.Ico (n : ℝ) (n + 1 : ℝ), ENNReal.ofReal (Real.exp (-4 * x)) ≤
        ∑' n : ℕ, ∫⁻ x in Set.Ico (n : ℝ) (n + 1 : ℝ), ENNReal.ofReal (Real.exp (-4 * x)) :=
    lintegral_iUnion_le _ _
  have hterm : ∀ n : ℕ,
      ∫⁻ x in Set.Ico (n : ℝ) (n + 1 : ℝ), ENNReal.ofReal (Real.exp (-4 * x)) ≤
        ENNReal.ofReal ((Real.exp (-4)) ^ n) := by
    intro n
    have hpt : ∀ x ∈ Set.Ico (n : ℝ) (n + 1 : ℝ),
        ENNReal.ofReal (Real.exp (-4 * x)) ≤ ENNReal.ofReal ((Real.exp (-4)) ^ n) := by
      intro x hx
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow : (Real.exp (-4)) ^ n = Real.exp (-4 * (n : ℝ)) := by
        rw [← Real.exp_nat_mul]
        ring_nf
      rw [hpow]
      exact Real.exp_le_exp.mpr (by linarith [hx.1])
    calc
      ∫⁻ x in Set.Ico (n : ℝ) (n + 1 : ℝ), ENNReal.ofReal (Real.exp (-4 * x))
          ≤ ∫⁻ _ in Set.Ico (n : ℝ) (n + 1 : ℝ), ENNReal.ofReal ((Real.exp (-4)) ^ n) :=
            setLIntegral_mono_ae (by fun_prop) (ae_of_all _ hpt)
      _ = ENNReal.ofReal ((Real.exp (-4)) ^ n) * volume (Set.Ico (n : ℝ) (n + 1 : ℝ)) := by
            rw [setLIntegral_const]
      _ = ENNReal.ofReal ((Real.exp (-4)) ^ n) := by
            rw [Real.volume_Ico]
            norm_num
  have hsum :
      (∑' n : ℕ, ENNReal.ofReal ((Real.exp (-4)) ^ n)) < ⊤ := by
    have hs : Summable (fun n : ℕ => (Real.exp (-4)) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg (Real.exp_pos _).le n) hs]
    exact ENNReal.ofReal_lt_top
  exact lt_of_le_of_lt (hle1.trans (hle2.trans (ENNReal.tsum_le_tsum hterm))) hsum

private lemma cusp_memLp_u :
    MemLp uFn 2 (volume.restrict cusp) := by
  have hcont : Continuous uFn := by
    unfold uFn
    continuity
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  have hmeas_cusp : MeasurableSet cusp := cusp_isOpen.measurableSet
  have hmeas_prod :
      Measurable (cusp.indicator fun p : ℝ × ℝ => ‖uFn p‖ₑ ^ (2 : ℝ)) := by
    refine Measurable.indicator ?_ hmeas_cusp
    exact (hcont.measurable.enorm).pow_const (2 : ℝ)
  have hpt : ∀ p : ℝ × ℝ,
      cusp.indicator (fun p : ℝ × ℝ => ‖uFn p‖ₑ ^ (2 : ℝ)) p ≤
        cusp.indicator (fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-2 * p.1))) p := by
    intro p
    by_cases hp : p ∈ cusp
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
      have hy0 : 0 < p.2 := hp.2.1
      have hy1 : p.2 < Real.exp (-2 * p.1) := hp.2.2
      have hnorm : ‖uFn p‖ ≤ Real.exp (-p.1) := by
        rw [uFn, Real.norm_eq_abs, abs_mul, abs_of_pos hy0, abs_of_pos (Real.exp_pos _)]
        have hmul : p.2 * Real.exp p.1 ≤ Real.exp (-2 * p.1) * Real.exp p.1 :=
          mul_le_mul_of_nonneg_right hy1.le (Real.exp_pos _).le
        rwa [← Real.exp_add, show -2 * p.1 + p.1 = -p.1 by ring] at hmul
      have hrpow : ‖uFn p‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖uFn p‖ ^ 2) := by
        rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [hrpow]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : ‖uFn p‖ ^ 2 ≤ (Real.exp (-p.1)) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (uFn p), Real.exp_pos (-p.1)]) hnorm
      have hexp2 : (Real.exp (-p.1)) ^ 2 = Real.exp (-2 * p.1) := by
        rw [sq, ← Real.exp_add]
        ring_nf
      exact hsq.trans_eq hexp2
    · simp [Set.indicator_of_notMem hp]
  have hint_eq :
      ∫⁻ p : ℝ × ℝ, cusp.indicator (fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-2 * p.1))) p ∂volume =
        ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-4 * x)) := by
    rw [Measure.volume_eq_prod, lintegral_prod]
    · rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun x => ?_
      by_cases hx : 0 < x
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hx)]
        have hslice :
            (fun y : ℝ => cusp.indicator (fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-2 * p.1))) (x, y)) =
              (Set.Ioo 0 (Real.exp (-2 * x))).indicator (fun _ => ENNReal.ofReal (Real.exp (-2 * x))) := by
          ext y
          simp only [Set.indicator_apply, cusp, Set.mem_ofPred_eq, Set.mem_Ioo, hx, true_and]
        rw [hslice, lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
          sub_zero, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        ring_nf
      · have hzero : ∀ y : ℝ,
            cusp.indicator (fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-2 * p.1))) (x, y) = 0 := by
          intro y
          apply Set.indicator_of_notMem
          exact fun h => hx h.1
        simp_rw [hzero]
        simp [Set.indicator_of_notMem (show x ∉ Set.Ioi (0 : ℝ) from hx)]
    · refine Measurable.aemeasurable ?_
      exact Measurable.indicator (by fun_prop) hmeas_cusp
  have hlt : eLpNorm uFn 2 (volume.restrict cusp) < ⊤ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    have hlint : ∫⁻ p in cusp, ‖uFn p‖ₑ ^ (2 : ℝ) ∂volume < ⊤ := by
      rw [← lintegral_indicator hmeas_cusp]
      refine lt_of_le_of_lt (lintegral_mono hpt) ?_
      rw [hint_eq]
      exact geometric_exp_lintegral_lt_top
    rw [ENNReal.rpow_lt_top_iff_of_pos (by norm_num)]
    exact hlint
  exact hlt

private lemma cusp_not_memLp_uxy :
    ¬ MemLp (fun p : ℝ × ℝ => Real.exp p.1) 2 (volume.restrict cusp) := by
  intro hmem
  have hlt : eLpNorm (fun p : ℝ × ℝ => Real.exp p.1) 2 (volume.restrict cusp) < ⊤ := hmem.2
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
    ENNReal.rpow_lt_top_iff_of_pos (by norm_num)] at hlt
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hlt
  have heq :
      ∫⁻ p in cusp, ‖Real.exp p.1‖ₑ ^ 2 ∂volume = ⊤ := by
    rw [← lintegral_indicator cusp_isOpen.measurableSet, Measure.volume_eq_prod, lintegral_prod]
    · have hinner :
          (fun x : ℝ => ∫⁻ y : ℝ,
              cusp.indicator (fun p : ℝ × ℝ => ‖Real.exp p.1‖ₑ ^ 2) (x, y) ∂volume) =
            (Set.Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) := by
        ext x
        by_cases hx : 0 < x
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hx)]
          have hslice :
              (fun y : ℝ => cusp.indicator (fun p : ℝ × ℝ => ‖Real.exp p.1‖ₑ ^ 2) (x, y)) =
                (Set.Ioo 0 (Real.exp (-2 * x))).indicator
                  (fun _ => ENNReal.ofReal (Real.exp (2 * x))) := by
            ext y
            have hval : ‖Real.exp x‖ₑ ^ 2 = ENNReal.ofReal (Real.exp (2 * x)) := by
              rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
                ← ENNReal.ofReal_pow (Real.exp_pos _).le, sq, ← Real.exp_add]
              ring_nf
            simp only [Set.indicator_apply, cusp, Set.mem_ofPred_eq, Set.mem_Ioo, hx, true_and, hval]
          rw [hslice, lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
            sub_zero, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          ring_nf
          simp
        · have hzero : ∀ y : ℝ,
              cusp.indicator (fun p : ℝ × ℝ => ‖Real.exp p.1‖ₑ ^ 2) (x, y) = 0 := by
            intro y
            apply Set.indicator_of_notMem
            exact fun h => hx h.1
          simp_rw [hzero]
          simp [Set.indicator_of_notMem (show x ∉ Set.Ioi (0 : ℝ) from hx)]
      rw [hinner, lintegral_indicator measurableSet_Ioi, setLIntegral_const, Real.volume_Ioi,
        one_mul]
    · refine Measurable.aemeasurable ?_
      exact Measurable.indicator (by fun_prop) cusp_isOpen.measurableSet
  rw [heq] at hlt
  exact lt_irrefl ⊤ hlt

end OMA.P_mo_154710

theorem OMA.solution : type_of% @OMA.S_mo_154710.main := by
  refine ⟨OMA.P_mo_154710.cusp, OMA.P_mo_154710.uFn,
    OMA.P_mo_154710.cusp_isOpen, OMA.P_mo_154710.cusp_isConnected, ?_,
    OMA.P_mo_154710.cusp_memLp_u, ?_, ?_⟩
  · unfold OMA.P_mo_154710.uFn
    exact contDiff_snd.mul contDiff_fst.exp
  · have hlap :
        (fun p : ℝ × ℝ =>
            iteratedDeriv 2 (fun t : ℝ => OMA.P_mo_154710.uFn (t, p.2)) p.1 +
            iteratedDeriv 2 (fun t : ℝ => OMA.P_mo_154710.uFn (p.1, t)) p.2) =
          OMA.P_mo_154710.uFn := by
      ext p
      rw [OMA.P_mo_154710.u_iteratedDeriv_x, OMA.P_mo_154710.u_iteratedDeriv_y, add_zero]
    rw [hlap]
    exact OMA.P_mo_154710.cusp_memLp_u
  · have huxy :
        (fun p : ℝ × ℝ =>
            deriv (fun t : ℝ => deriv (fun s : ℝ => OMA.P_mo_154710.uFn (s, t)) p.1) p.2) =
          fun p : ℝ × ℝ => Real.exp p.1 := by
      ext p
      exact OMA.P_mo_154710.u_deriv_xy p.1 p.2
    rw [huxy]
    exact OMA.P_mo_154710.cusp_not_memLp_uxy
