import OMAStatements.S_mo_203109
import Mathlib

/-!
# Counterexample to optimal control existence without convexity (MO 203109)

We refute `OMA.S_mo_203109.main` with a standard Bolza-Young example in dimension
`d = 1`, `m = 1` on `[0, 1]`, with `U = [-1, 1]`, `f(x, u) = u`, `x(0) = x(1) = 0`,
and bounded continuous cost `c(x, u) = min(x^2, 1) + min((u^2 - 1)^2, 1)`.

High-frequency `±1` square-wave controls keep `(u^2 - 1)^2 = 0` and `|x(t)| ≤ 1 / n`,
so the infimum of the cost is `0`, whereas cost `0` forces `x = 0` on `[0, 1]` and
hence `u = 0` a.e., contradicting `u^2 = 1` a.e.
-/

open MeasureTheory Filter Topology

namespace MO203109Aux

abbrev R1 : Type := Fin 1 → ℝ

def U : Set R1 := Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1

lemma U_compact : IsCompact U :=
  isCompact_univ_pi fun _ => isCompact_Icc

def f (_ : R1) (u : R1) : R1 := u

lemma f_contDiff : ContDiff ℝ 1 (fun p : R1 × R1 => f p.1 p.2) :=
  contDiff_snd

def c (x u : R1) : ℝ :=
  min ((x 0) ^ 2) 1 + min (((u 0) ^ 2 - 1) ^ 2) 1

lemma c_nonneg (x u : R1) : 0 ≤ c x u :=
  add_nonneg (le_min (sq_nonneg _) zero_le_one) (le_min (sq_nonneg _) zero_le_one)

lemma c_bound (x u : R1) : |c x u| ≤ 2 := by
  rw [abs_of_nonneg (c_nonneg x u)]
  exact (add_le_add (min_le_right ((x 0) ^ 2) 1) (min_le_right (((u 0) ^ 2 - 1) ^ 2) 1)).trans
    (by norm_num)

lemma c_continuous : Continuous (fun p : R1 × R1 => c p.1 p.2) := by
  have hproj : Continuous (fun z : R1 => z 0) := continuous_apply (0 : Fin 1)
  have hx : Continuous (fun p : R1 × R1 => (p.1 0) ^ 2) :=
    (hproj.comp continuous_fst).pow 2
  have hu : Continuous (fun p : R1 × R1 => ((p.2 0) ^ 2 - 1) ^ 2) :=
    (((hproj.comp continuous_snd).pow 2).sub continuous_const).pow 2
  exact (hx.min (continuous_const : Continuous fun _ : R1 × R1 => (1 : ℝ))).add
    (hu.min (continuous_const : Continuous fun _ : R1 × R1 => (1 : ℝ)))

lemma c_lsc : LowerSemicontinuous (fun p : R1 × R1 => c p.1 p.2) :=
  c_continuous.lowerSemicontinuous

noncomputable def h (y : ℝ) : ℝ :=
  if Int.fract y < 1 / 2 then 1 else -1

lemma h_measurable : Measurable h :=
  Measurable.ite (measurableSet_lt measurable_fract measurable_const) measurable_const measurable_const

lemma h_sq (y : ℝ) : h y ^ 2 = 1 := by
  dsimp only [h]
  split_ifs <;> norm_num

lemma h_abs (y : ℝ) : |h y| ≤ 1 := by
  dsimp only [h]
  split_ifs <;> norm_num

lemma h_norm (y : ℝ) : ‖h y‖ ≤ 1 := by
  simpa [Real.norm_eq_abs] using h_abs y

lemma measurable_comp_mul (r : ℝ) : Measurable (fun s : ℝ => h (r * s)) :=
  h_measurable.comp (measurable_const.mul measurable_id)

lemma bounded_intervalIntegrable {g : ℝ → ℝ} (hg : Measurable g) (hbd : ∀ s, ‖g s‖ ≤ 1)
    (a b : ℝ) : IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff']
  have hfin : volume (Set.uIcc a b) < ⊤ := by
    rw [Set.uIcc, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have : Fact (volume (Set.uIcc a b) < ⊤) := ⟨hfin⟩
  exact Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ hbd)

lemma h_intervalIntegrable (a b : ℝ) : IntervalIntegrable h volume a b :=
  bounded_intervalIntegrable h_measurable h_norm a b

lemma h_integral_unit : ∫ y in (0 : ℝ)..1, h y = 0 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h_intervalIntegrable 0 (1 / 2)) (h_intervalIntegrable (1 / 2) 1)]
  have h1 : ∫ y in (0 : ℝ)..(1 / 2), h y = 1 / 2 := by
    have hae : ∀ᵐ y ∂(volume.restrict (Set.Ioc (0 : ℝ) (1 / 2))), h y = (1 : ℝ) := by
      have hsub : ∀ᵐ y ∂(volume.restrict (Set.Ioo (0 : ℝ) (1 / 2))), h y = (1 : ℝ) := by
        refine (ae_restrict_mem measurableSet_Ioo).mono fun y hy => ?_
        have hfr : Int.fract y = y := Int.fract_eq_self.mpr ⟨hy.1.le, by linarith [hy.2]⟩
        have hlt : Int.fract y < 1 / 2 := by rw [hfr]; exact hy.2
        dsimp only [h]
        exact if_pos hlt
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    rw [intervalIntegral.integral_of_le (by norm_num),
      setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp hae)]
    simp
  have h2 : ∫ y in (1 / 2 : ℝ)..1, h y = -(1 / 2) := by
    have hae : ∀ᵐ y ∂(volume.restrict (Set.Ioc (1 / 2 : ℝ) 1)), h y = (-1 : ℝ) := by
      have hsub : ∀ᵐ y ∂(volume.restrict (Set.Ioo (1 / 2 : ℝ) 1)), h y = (-1 : ℝ) := by
        refine (ae_restrict_mem measurableSet_Ioo).mono fun y hy => ?_
        have hfr : Int.fract y = y := Int.fract_eq_self.mpr ⟨by linarith [hy.1], hy.2⟩
        have hnot : ¬ Int.fract y < 1 / 2 := by rw [hfr]; exact not_lt.mpr hy.1.le
        dsimp only [h]
        exact if_neg hnot
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    rw [intervalIntegral.integral_of_le (by norm_num),
      setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp hae)]
    simp
    norm_num
  linarith

lemma h_integral_nat (k : ℕ) : ∫ y in (0 : ℝ)..(k : ℝ), h y = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals
      (h_intervalIntegrable 0 k) (h_intervalIntegrable k (k + 1)), ih, zero_add]
    have hshift : ∫ y in (k : ℝ)..(k + 1 : ℝ), h y = ∫ y in (0 : ℝ)..1, h (y + (k : ℝ)) := by
      simp [intervalIntegral.integral_comp_add_right, add_comm]
    rw [hshift]
    have hper : (fun y : ℝ => h (y + (k : ℝ))) = h := by
      ext y
      simp [h, Int.fract_add_natCast]
    rw [hper, h_integral_unit]

lemma h_integral_bound {y : ℝ} (hy : 0 ≤ y) : |∫ u in (0 : ℝ)..y, h u| ≤ 1 := by
  let k : ℕ := Nat.floor y
  have hk0 : (k : ℝ) ≤ y := Nat.floor_le hy
  have hk1 : y < (k : ℝ) + 1 := Nat.lt_floor_add_one y
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h_intervalIntegrable 0 k) (h_intervalIntegrable k y), h_integral_nat, zero_add]
  have hnorm : ‖∫ u in (k : ℝ)..y, h u‖ ≤ 1 * |y - (k : ℝ)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun u _ => h_norm u)
  rw [Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr hk0)] at hnorm
  linarith

noncomputable def un (n : ℕ) (t : ℝ) : R1 := fun _ => h ((n : ℝ) * t)

noncomputable def xn (n : ℕ) (t : ℝ) : R1 := fun _ => ∫ s in (0 : ℝ)..t, h ((n : ℝ) * s)

lemma r1_intervalIntegrable {g : ℝ → R1} (hcoord : ∀ i, IntervalIntegrable (fun s => g s i) volume a b) :
    IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff']
  change Integrable g (volume.restrict (Set.uIcc a b))
  rw [integrable_pi_iff]
  intro i
  have hi := hcoord i
  rw [intervalIntegrable_iff'] at hi
  exact hi

lemma r1_integral_apply {g : ℝ → R1} {a b : ℝ} (hg : IntervalIntegrable g volume a b) (i : Fin 1) :
    (∫ s in a..b, g s) i = ∫ s in a..b, g s i :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) i).intervalIntegral_comp_comm
    hg).symm

lemma un_admissible {n : ℕ} (hn : 0 < n) :
    OMA.S_mo_203109.Admissible 1 1 1 0 0 U f (un n) (xn n) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨measurable_pi_lambda _ fun _ => measurable_comp_mul (n : ℝ), ?_, ?_, ?_, ?_⟩
  · intro t _ _ _
    exact abs_le.mp (h_abs ((n : ℝ) * t))
  · exact r1_intervalIntegrable fun _ =>
      bounded_intervalIntegrable (measurable_comp_mul (n : ℝ)) (fun s => h_norm _) 0 1
  · intro t _
    ext i
    fin_cases i
    simp only [xn, f, zero_add]
    have hg : IntervalIntegrable (un n) volume 0 t :=
      r1_intervalIntegrable fun _ =>
        bounded_intervalIntegrable (measurable_comp_mul (n : ℝ)) (fun s => h_norm _) 0 t
    exact (r1_integral_apply hg 0).symm
  · ext i
    fin_cases i
    simp only [xn, Pi.zero_apply]
    rw [intervalIntegral.integral_comp_mul_left h hn0, mul_zero, mul_one, h_integral_nat, smul_zero]

lemma cost_un_le {n : ℕ} (hn : 0 < n) :
    OMA.S_mo_203109.cost 1 1 1 c (un n) (xn n) ≤ 1 / (n : ℝ) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_int : IntervalIntegrable (fun t : ℝ => c (xn n t) (un n t)) volume 0 1 := by
    have hxm : Measurable (xn n) :=
      measurable_pi_lambda _ fun _ =>
        (intervalIntegral.continuous_primitive
          (fun a b => bounded_intervalIntegrable (measurable_comp_mul (n : ℝ)) (fun s => h_norm _) a b)
          0).measurable
    have hum : Measurable (un n) := measurable_pi_lambda _ fun _ => measurable_comp_mul (n : ℝ)
    have hcm : Measurable (fun t : ℝ => c (xn n t) (un n t)) :=
      c_continuous.measurable.comp (hxm.prodMk hum)
    rw [intervalIntegrable_iff']
    have hfin : volume (Set.uIcc (0 : ℝ) 1) < ⊤ := by
      rw [Set.uIcc, Real.volume_Icc]
      exact ENNReal.ofReal_lt_top
    have : Fact (volume (Set.uIcc (0 : ℝ) 1) < ⊤) := ⟨hfin⟩
    exact Integrable.of_bound hcm.aestronglyMeasurable 2 (ae_of_all _ fun t => by
      simpa [Real.norm_eq_abs] using c_bound (xn n t) (un n t))
  have hconst_int : IntervalIntegrable (fun _ : ℝ => (1 / (n : ℝ) ^ 2)) volume 0 1 :=
    intervalIntegrable_const
  have hle_pt : ∀ t ∈ Set.Icc (0 : ℝ) 1, c (xn n t) (un n t) ≤ 1 / (n : ℝ) ^ 2 := by
    intro t ht
    have hxn_bd : |xn n t 0| ≤ 1 / (n : ℝ) := by
      simp only [xn]
      rw [intervalIntegral.integral_comp_mul_left h hn0, mul_zero, smul_eq_mul, abs_mul,
        abs_of_pos (inv_pos.mpr hn_pos)]
      have hb := h_integral_bound (mul_nonneg hn_pos.le ht.1)
      simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hn_pos.le)
    have hx_sq : (xn n t 0) ^ 2 ≤ 1 / (n : ℝ) ^ 2 := by
      rw [← sq_abs]
      have := sq_le_sq' (by linarith [abs_nonneg (xn n t 0), one_div_nonneg.mpr hn_pos.le]) hxn_bd
      simpa [div_pow] using this
    have hu_zero : ((un n t 0) ^ 2 - 1) ^ 2 = 0 := by
      simp [un, h_sq]
    have hmin_u : min (((un n t 0) ^ 2 - 1) ^ 2) 1 = 0 := by
      rw [hu_zero]
      norm_num
    dsimp only [c]
    rw [hmin_u, add_zero]
    exact le_trans (min_le_left _ _) hx_sq
  have hint_le : ∫ t in (0 : ℝ)..1, c (xn n t) (un n t) ≤ ∫ _ in (0 : ℝ)..1, (1 / (n : ℝ) ^ 2) :=
    intervalIntegral.integral_mono_on zero_le_one hc_int hconst_int hle_pt
  simpa [OMA.S_mo_203109.cost] using hint_le

lemma zero_admissible :
    OMA.S_mo_203109.Admissible 1 1 1 0 0 U f (fun _ => 0) (fun _ => 0) := by
  refine ⟨measurable_const, ?_, ?_, ?_, rfl⟩
  · intro _ _ _ _
    simp
  · simp [f]
  · intro _ _
    simp [f]

end MO203109Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_203109.main) := by
  intro hmain
  obtain ⟨u, x, hadm, hopt⟩ := hmain 1 1 1 0 0 MO203109Aux.c MO203109Aux.f MO203109Aux.U
    zero_lt_one ⟨2, MO203109Aux.c_bound⟩ MO203109Aux.c_lsc MO203109Aux.f_contDiff
    MO203109Aux.U_compact ⟨fun _ => 0, fun _ => 0, MO203109Aux.zero_admissible⟩
  rcases hadm with ⟨hum, huU, hfu_int, hx_eq, _⟩
  have hcost_le : OMA.S_mo_203109.cost 1 1 1 MO203109Aux.c u x ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
      subst hn0
      have : (0 : ℝ) < 1 / ε := one_div_pos.mpr hε
      linarith
    have h1 : OMA.S_mo_203109.cost 1 1 1 MO203109Aux.c u x ≤ 1 / (n : ℝ) ^ 2 :=
      le_trans (hopt _ _ (MO203109Aux.un_admissible hn_pos)) (MO203109Aux.cost_un_le hn_pos)
    have hnr : (1 / ε) < (n : ℝ) := hn
    have hn1 : 1 < (n : ℝ) * ε := by
      calc 1 = (1 / ε) * ε := by field_simp
        _ < (n : ℝ) * ε := mul_lt_mul_of_pos_right hnr hε
    have hnsq : 1 / (n : ℝ) ^ 2 ≤ ε := by
      have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have h_inv : 1 / (n : ℝ) ≤ ε := by
        rw [div_le_iff₀ hn_r]
        linarith
      have h_le1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn_pos
      have h_inv2 : 1 / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
        rw [one_div_le_one_div (sq_pos_of_pos hn_r) hn_r]
        nlinarith
      linarith
    linarith
  let v : ℝ → ℝ := fun s => if s ∈ Set.Icc (0 : ℝ) 1 then u s 0 else 0
  have hv_meas : Measurable v :=
    Measurable.ite measurableSet_Icc ((measurable_pi_apply 0).comp hum) measurable_const
  have hv_bd : ∀ s, ‖v s‖ ≤ 1 := by
    intro s
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · have hu_mem := huU s hs 0 trivial
      simp only [v, hs, ↓reduceIte, Real.norm_eq_abs]
      exact abs_le.mpr hu_mem
    · simp only [v, hs, ↓reduceIte, norm_zero, zero_le_one]
  have hv_int : ∀ a b : ℝ, IntervalIntegrable v volume a b :=
    fun a b => MO203109Aux.bounded_intervalIntegrable hv_meas hv_bd a b
  let F : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, v s
  have hF_cont : Continuous F := intervalIntegral.continuous_primitive hv_int 0
  have hu_int : IntervalIntegrable u volume 0 1 := by
    simpa [MO203109Aux.f] using hfu_int
  have hx_eq_F : ∀ t ∈ Set.Icc (0 : ℝ) 1, x t 0 = F t := by
    intro t ht
    have ht_u : t ∈ Set.uIcc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one]
    have hxt := congrArg (fun z : MO203109Aux.R1 => z 0) (hx_eq t ht)
    simp only [MO203109Aux.f, zero_add] at hxt
    rw [hxt, MO203109Aux.r1_integral_apply (hu_int.mono_set (Set.uIcc_subset_uIcc_left ht_u)) 0]
    apply intervalIntegral.integral_congr
    intro s hs
    have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le ht.1] at hs
      exact ⟨hs.1, le_trans hs.2 ht.2⟩
    dsimp only [v]
    exact (if_pos hsIcc).symm
  have hcost_F : ∫ t in (0 : ℝ)..1, MO203109Aux.c (fun _ => F t) (u t) ≤ 0 := by
    have hcongr : ∫ t in (0 : ℝ)..1, MO203109Aux.c (fun _ => F t) (u t) =
        OMA.S_mo_203109.cost 1 1 1 MO203109Aux.c u x := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have htx : x t 0 = F t := hx_eq_F t ht
      have hx_fun : (fun _ : Fin 1 => F t) = x t := by
        ext i
        fin_cases i
        exact htx.symm
      dsimp only
      rw [hx_fun]
    rwa [hcongr]
  have hcf_int : IntervalIntegrable (fun t : ℝ => MO203109Aux.c (fun _ => F t) (u t)) volume 0 1 := by
    have hFm : Measurable (fun t : ℝ => (fun _ : Fin 1 => F t)) :=
      measurable_pi_lambda _ fun _ => hF_cont.measurable
    have hcm : Measurable (fun t : ℝ => MO203109Aux.c (fun _ => F t) (u t)) :=
      MO203109Aux.c_continuous.measurable.comp (hFm.prodMk hum)
    rw [intervalIntegrable_iff']
    have hfin : volume (Set.uIcc (0 : ℝ) 1) < ⊤ := by
      rw [Set.uIcc, Real.volume_Icc]
      exact ENNReal.ofReal_lt_top
    have : Fact (volume (Set.uIcc (0 : ℝ) 1) < ⊤) := ⟨hfin⟩
    exact Integrable.of_bound hcm.aestronglyMeasurable 2 (ae_of_all _ fun t => by
      simpa [Real.norm_eq_abs] using MO203109Aux.c_bound (fun _ => F t) (u t))
  have hcost_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, MO203109Aux.c (fun _ => F t) (u t) :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => MO203109Aux.c_nonneg _ _
  have hcost_zero : ∫ t in (0 : ℝ)..1, MO203109Aux.c (fun _ => F t) (u t) = 0 :=
    le_antisymm hcost_F hcost_nonneg
  have hcae : (fun t : ℝ => MO203109Aux.c (fun _ => F t) (u t)) =ᵐ[volume.restrict (Set.Ioc 0 1)] 0 := by
    have h0 := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae ?_ hcf_int).mp hcost_zero
    · have hemp : Set.Ioc (1 : ℝ) 0 = ∅ := Set.Ioc_eq_empty (by norm_num)
      rwa [hemp, Set.union_empty] at h0
    · filter_upwards with t
      exact MO203109Aux.c_nonneg _ _
  have hcae_Ioo : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      MO203109Aux.c (fun _ => F t) (u t) = 0 := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hF_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), F t = 0 := by
    refine hcae_Ioo.mono fun t ht => ?_
    dsimp only [MO203109Aux.c] at ht
    have ha : min ((F t) ^ 2) 1 = 0 := by
      have := le_min (sq_nonneg (F t)) zero_le_one
      have := le_min (sq_nonneg ((u t 0) ^ 2 - 1)) zero_le_one
      linarith
    rcases min_eq_iff.mp ha with h1 | h2
    · exact sq_eq_zero_iff.mp h1.1
    · norm_num at h2
  have hF_zero : ∀ t ∈ Set.Ioo (0 : ℝ) 1, F t = 0 := by
    intro t ht
    by_contra hne
    have hcont : ContinuousAt F t := hF_cont.continuousAt
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont (|F t| / 2) (half_pos (abs_pos.mpr hne))
    let a := max 0 (t - δ)
    let b := min 1 (t + δ)
    have hab : a < b := by
      simp only [a, b, lt_min_iff, max_lt_iff]
      exact ⟨⟨zero_lt_one, by linarith [ht.2, hδpos]⟩, ⟨by linarith [ht.1, hδpos], by linarith⟩⟩
    have hsub : Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) 1 := by
      intro s hs
      exact ⟨lt_of_le_of_lt (le_max_left _ _) hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
    have hpos_vol : 0 < volume (Set.Ioo a b) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    have hnot : ∃ s ∈ Set.Ioo a b, F s = 0 := by
      have hae' : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)), F s = 0 :=
        ae_restrict_of_ae_restrict_of_subset hsub hF_ae
      rw [ae_restrict_iff' measurableSet_Ioo] at hae'
      by_contra hnone
      push Not at hnone
      have hnull : volume (Set.Ioo a b) = 0 :=
        measure_mono_null (s := Set.Ioo a b) (t := {s | ¬ (s ∈ Set.Ioo a b → F s = 0)})
          (fun s hs h => absurd (h hs) (hnone s hs)) (ae_iff.mp hae')
      exact hpos_vol.ne' hnull
    obtain ⟨s, hs, hFs⟩ := hnot
    have hdist : dist s t < δ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      have hs1 : t - δ < s := lt_of_le_of_lt (le_max_right _ _) hs.1
      have hs2 : s < t + δ := lt_of_lt_of_le hs.2 (min_le_right _ _)
      constructor <;> linarith
    have hFd := hδ hdist
    rw [hFs, Real.dist_eq, zero_sub, abs_neg] at hFd
    linarith [abs_pos.mpr hne]
  have hderiv_ae : ∀ᵐ t, t ∈ Set.uIcc (0 : ℝ) 1 → ∀ c ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x => ∫ s in c..x, v s) (v t) t :=
    (hv_int 0 1).ae_hasDerivAt_integral
  have hv_zero_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), u t 0 = 0 := by
    have hderiv_res : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        HasDerivAt F (v t) t := by
      have h1 : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
          t ∈ Set.uIcc (0 : ℝ) 1 → ∀ c ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun x => ∫ s in c..x, v s) (v t) t :=
        ae_restrict_of_ae hderiv_ae
      refine ((ae_restrict_mem measurableSet_Ioo).and h1).mono fun t ⟨ht, hdt⟩ => ?_
      have ht_uIcc : t ∈ Set.uIcc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le zero_le_one]
        exact ⟨ht.1.le, ht.2.le⟩
      have h0_uIcc : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le zero_le_one]
        exact ⟨le_rfl, zero_le_one⟩
      exact hdt ht_uIcc 0 h0_uIcc
    refine ((ae_restrict_mem measurableSet_Ioo).and hderiv_res).mono fun t ⟨ht, hdt⟩ => ?_
    have hd0 : HasDerivAt F 0 t := by
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hF_zero s hs
    have hv0 : v t = 0 := hdt.unique hd0
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    dsimp only [v] at hv0
    rw [if_pos htIcc] at hv0
    exact hv0
  have hu_sq_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), (u t 0) ^ 2 = 1 := by
    refine hcae_Ioo.mono fun t ht => ?_
    dsimp only [MO203109Aux.c] at ht
    have hb : min (((u t 0) ^ 2 - 1) ^ 2) 1 = 0 := by
      have := le_min (sq_nonneg (F t)) zero_le_one
      have := le_min (sq_nonneg ((u t 0) ^ 2 - 1)) zero_le_one
      linarith
    rcases min_eq_iff.mp hb with h1 | h2
    · have hsub : (u t 0) ^ 2 - 1 = 0 := sq_eq_zero_iff.mp h1.1
      linarith
    · norm_num at h2
  have hpos_Ioo : 0 < volume (Set.Ioo (0 : ℝ) 1) := by
    rw [Real.volume_Ioo]
    simp
  have hboth : ∀ᵐ t ∂volume, t ∈ Set.Ioo (0 : ℝ) 1 → (u t 0 = 0 ∧ (u t 0) ^ 2 = 1) :=
    (ae_restrict_iff' measurableSet_Ioo).mp (hv_zero_ae.and hu_sq_ae)
  have hnull : volume (Set.Ioo (0 : ℝ) 1) = 0 :=
    measure_mono_null (s := Set.Ioo (0 : ℝ) 1)
      (t := {t | ¬ (t ∈ Set.Ioo (0 : ℝ) 1 → (u t 0 = 0 ∧ (u t 0) ^ 2 = 1))})
      (fun t ht h => by
        have hpair := h ht
        have hsq : (0 : ℝ) ^ 2 = 1 := hpair.1 ▸ hpair.2
        norm_num at hsq)
      (ae_iff.mp hboth)
  exact hpos_Ioo.ne' hnull
