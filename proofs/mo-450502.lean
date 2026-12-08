import OMAStatements.S_mo_450502
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace OMA.P_mo_450502

open MeasureTheory ProbabilityTheory Filter Classical OMA.S_mo_450502

universe u

/-! ## Section 1: Centered Gaussian moments and martingale increment bounds -/

private lemma integrable_pow_gaussianReal_zero (v : NNReal) (p : ℕ) :
    Integrable (fun x : ℝ => x ^ p) (gaussianReal 0 v) := by
  by_cases hv : v = 0
  · subst hv
    rw [gaussianReal_zero_var]
    exact integrable_dirac (by simp)
  · have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hpdf : gaussianPDF 0 v = fun x => ENNReal.ofReal (gaussianPDFReal 0 v x) := rfl
    rw [gaussianReal_of_var_ne_zero 0 hv, hpdf,
      integrable_withDensity_iff (measurable_gaussianPDFReal 0 v).ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hc : (0 : ℝ) < (2 * (v : ℝ))⁻¹ := inv_pos.mpr (by positivity)
    have hrpow := integrableOn_rpow_mul_exp_neg_mul_sq hc (s := (p : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) p])
    have hpos_int : IntegrableOn
        (fun x : ℝ => |x| ^ p * Real.exp (-((2 * (v : ℝ))⁻¹) * x ^ 2)) (Set.Ioi 0) := by
      refine hrpow.congr_fun (fun x hx => ?_) measurableSet_Ioi
      have hx' : 0 < x := hx
      dsimp only
      rw [Real.rpow_natCast, abs_of_pos hx']
    have hge_int : IntegrableOn
        (fun x : ℝ => |x| ^ p * Real.exp (-((2 * (v : ℝ))⁻¹) * x ^ 2)) (Set.Ici 0) :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr hpos_int
    have hle_int : IntegrableOn
        (fun x : ℝ => |x| ^ p * Real.exp (-((2 * (v : ℝ))⁻¹) * x ^ 2)) (Set.Iic 0) := by
      have hneg := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hge_int
      have hpre : Neg.neg ⁻¹' Set.Ici (0 : ℝ) = Set.Iic 0 := by
        ext x; simp
      rw [hpre] at hneg
      exact hneg.congr_fun (fun x _ => by simp [Function.comp]) measurableSet_Iic
    have hbase : Integrable (fun x : ℝ => |x| ^ p * Real.exp (-((2 * (v : ℝ))⁻¹) * x ^ 2)) := by
      rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ici 0 by
        ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ici, true_iff]
        exact le_total x 0]
      exact hle_int.union hge_int
    have hmul := hbase.const_mul (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
    have hcont : Continuous (fun x : ℝ => x ^ p * gaussianPDFReal 0 v x) := by
      rw [gaussianPDFReal_def]
      exact (continuous_pow p).mul (continuous_const.mul
        (Real.continuous_exp.comp
          ((continuous_neg.comp ((continuous_id.sub continuous_const).pow 2)).div_const _)))
    have haesm : AEStronglyMeasurable
        (fun x : ℝ => x ^ p * (ENNReal.ofReal (gaussianPDFReal 0 v x)).toReal) :=
      hcont.aestronglyMeasurable.congr (ae_of_all _ fun x => by
        dsimp only; rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 v x)])
    refine hmul.mono' haesm (ae_of_all _ fun x => ?_)
    rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 v x)]
    simp only [gaussianPDFReal_def, sub_zero, Real.norm_eq_abs, abs_mul, abs_pow]
    have hpos : 0 ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    rw [abs_of_nonneg hpos, abs_of_pos (Real.exp_pos _)]
    have hexp : -(x ^ 2) / (2 * (v : ℝ)) = -((2 * (v : ℝ))⁻¹) * x ^ 2 := by ring
    rw [hexp]
    exact le_of_eq (by ring)

private lemma integral_gaussianReal_pow_one (v : NNReal) :
    ∫ x : ℝ, x ∂gaussianReal 0 v = 0 :=
  integral_id_gaussianReal

private lemma integral_gaussianReal_pow_two (v : NNReal) :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
  have hmem : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 v) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
      (integrable_pow_gaussianReal_zero v 2)
  have hvar := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := v)
  rw [variance_eq_integral hmem.aemeasurable] at hvar
  simpa [integral_id_gaussianReal] using hvar

private lemma integral_gaussianReal_pow_three (v : NNReal) :
    ∫ x : ℝ, x ^ 3 ∂gaussianReal 0 v = 0 := by
  by_cases hv : v = 0
  · subst hv; simp
  · rw [integral_gaussianReal_eq_integral_smul (hv := hv)]
    simp only [smul_eq_mul, gaussianPDFReal_def, sub_zero]
    let f : ℝ → ℝ := fun x =>
      ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x ^ 2) / (2 * (v : ℝ)))) * x ^ 3
    change ∫ x : ℝ, f x = 0
    have hneg : ∫ x : ℝ, f (-x) = ∫ x : ℝ, f x :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
        (MeasurableEquiv.neg ℝ).measurableEmbedding f
    have hodd : (fun x : ℝ => f (-x)) = fun x : ℝ => -f x := by
      ext x; simp only [f]; ring
    rw [hodd, integral_neg] at hneg
    linarith

private lemma integral_gaussianReal_pow_four (v : NNReal) :
    ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hv_ne : (v : ℝ) ≠ 0 := ne_of_gt hv_pos
    set c : ℝ := (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
    set φ : ℝ → ℝ := fun x => c * Real.exp (-(x ^ 2) / (2 * (v : ℝ)))
    have hφ_eq : gaussianPDFReal 0 v = φ := by
      ext x; simp [gaussianPDFReal_def, φ, c]
    have hderiv_u : ∀ x : ℝ, HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
      intro x
      have h := hasDerivAt_pow 3 x
      simpa using h
    have hderiv_w : ∀ x : ℝ, HasDerivAt (fun y : ℝ => -(v : ℝ) * φ y) (x * φ x) x := by
      intro x
      have h1 : HasDerivAt (fun y : ℝ => -(y ^ 2) / (2 * (v : ℝ))) (-x / (v : ℝ)) x := by
        have hp : HasDerivAt (fun y : ℝ => -(y ^ 2) / (2 * (v : ℝ)))
            (-(((2 : ℕ) : ℝ) * x ^ (2 - 1)) / (2 * (v : ℝ))) x :=
          ((hasDerivAt_pow 2 x).neg).div_const (2 * (v : ℝ))
        have heq : -(((2 : ℕ) : ℝ) * x ^ (2 - 1)) / (2 * (v : ℝ)) = -x / (v : ℝ) := by
          push_cast; field_simp
        rwa [heq] at hp
      have h2 : HasDerivAt φ (c * (Real.exp (-(x ^ 2) / (2 * (v : ℝ))) * (-x / (v : ℝ)))) x :=
        (h1.exp).const_mul c
      have h3 : HasDerivAt (fun y : ℝ => -(v : ℝ) * φ y)
          (-(v : ℝ) * (c * (Real.exp (-(x ^ 2) / (2 * (v : ℝ))) * (-x / (v : ℝ))))) x :=
        h2.const_mul (-(v : ℝ))
      have heq3 : -(v : ℝ) * (c * (Real.exp (-(x ^ 2) / (2 * (v : ℝ))) * (-x / (v : ℝ)))) =
          x * φ x := by
        simp only [φ]; field_simp
      rwa [heq3] at h3
    have hint_pdf : ∀ p : ℕ, Integrable (fun x : ℝ => φ x * x ^ p) := by
      intro p
      have hi := integrable_pow_gaussianReal_zero v p
      have hpdf : gaussianPDF 0 v = fun x => ENNReal.ofReal (gaussianPDFReal 0 v x) := rfl
      rw [gaussianReal_of_var_ne_zero 0 hv, hpdf,
        integrable_withDensity_iff (measurable_gaussianPDFReal 0 v).ennreal_ofReal
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
      refine hi.congr (ae_of_all _ fun x => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 v x), hφ_eq, mul_comm]
    have hu'w : Integrable (fun x : ℝ => (3 * x ^ 2) * (-(v : ℝ) * φ x)) :=
      ((hint_pdf 2).const_mul (-3 * (v : ℝ))).congr (ae_of_all _ fun x => by dsimp only; ring)
    have huw' : Integrable (fun x : ℝ => x ^ 3 * (x * φ x)) :=
      (hint_pdf 4).congr (ae_of_all _ fun x => by dsimp only; ring)
    have huw : Integrable (fun x : ℝ => x ^ 3 * (-(v : ℝ) * φ x)) :=
      ((hint_pdf 3).const_mul (-(v : ℝ))).congr (ae_of_all _ fun x => by dsimp only; ring)
    have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ => hderiv_u x) (fun x _ => hderiv_w x) huw' hu'w huw
    have hlhs : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v = ∫ x : ℝ, x ^ 3 * (x * φ x) := by
      rw [integral_gaussianReal_eq_integral_smul (hv := hv)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [smul_eq_mul, hφ_eq]; ring
    have hrhs : -(∫ x : ℝ, (3 * x ^ 2) * (-(v : ℝ) * φ x)) =
        3 * (v : ℝ) * ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v := by
      rw [integral_gaussianReal_eq_integral_smul (hv := hv)]
      have heq : (fun x : ℝ => (3 * x ^ 2) * (-(v : ℝ) * φ x)) =
          fun x : ℝ => (-(3 * (v : ℝ))) * (gaussianPDFReal 0 v x * x ^ 2) := by
        ext x; simp only [hφ_eq]; ring
      rw [heq, integral_const_mul]
      simp only [smul_eq_mul]; ring
    rw [hlhs, hibp, hrhs, integral_gaussianReal_pow_two]
    ring

private lemma brownian_sub_hasLaw {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {F : Filtration NNReal mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : NNReal → Ω → ℝ} (hW : IsFiltrationBrownian F P W) {s t : NNReal} (hst : s ≤ t) :
    HasLaw (fun ω => W t ω - W s ω) (gaussianReal 0 (t - s)) P := by
  have h := hW.2.1.toIsPreBrownianReal.hasLaw_sub t s
  have hd : nndist (t : ℝ) (s : ℝ) = t - s := by
    apply NNReal.eq
    rw [coe_nndist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)),
      NNReal.coe_sub hst]
  simpa [Pi.sub_def, hd] using h

private lemma adapted_measurable {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {F : Filtration NNReal mΩ} {X : NNReal → Ω → ℝ} (hX : Adapted F X) (t : NNReal) :
    Measurable (X t) :=
  (hX t).mono (F.le t) le_rfl

private lemma indep_fs_incr_pow {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {F : Filtration NNReal mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : NNReal → Ω → ℝ} (hW : IsFiltrationBrownian F P W)
    {s t : NNReal} (hst : s ≤ t) {U : Ω → ℝ}
    (hUm : StronglyMeasurable[F s] U) (hUi : Integrable U P) (p : ℕ) :
    Integrable (fun ω => U ω * (W t ω - W s ω) ^ p) P ∧
      ∫ ω, U ω * (W t ω - W s ω) ^ p ∂P =
        (∫ ω, U ω ∂P) * (∫ x : ℝ, x ^ p ∂gaussianReal 0 (t - s)) := by
  set dW : Ω → ℝ := fun ω => W t ω - W s ω
  have hdW_meas : Measurable dW :=
    (adapted_measurable hW.1 t).sub (adapted_measurable hW.1 s)
  have hU_meas : Measurable U := hUm.measurable.mono (F.le s) le_rfl
  have hind : IndepFun U (fun ω => (dW ω) ^ p) P := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right (hW.2.2 s t hst) ?_) ?_
    · intro A hA
      rcases hA with ⟨B, hB, rfl⟩
      exact ⟨(fun x : ℝ => x ^ p) ⁻¹' B, (measurable_id.pow_const p) hB, rfl⟩
    · intro A hA
      rcases hA with ⟨B, hB, rfl⟩
      exact hUm.measurable hB
  have hlaw := brownian_sub_hasLaw hW hst
  have hdW_int : Integrable (fun ω => (dW ω) ^ p) P := by
    have hg := integrable_pow_gaussianReal_zero (t - s) p
    rw [← hlaw.map_eq] at hg
    exact hg.comp_measurable hdW_meas
  have hprod_int : Integrable (fun ω => U ω * (dW ω) ^ p) P :=
    hind.integrable_mul hUi hdW_int
  have hprod_eq : ∫ ω, U ω * (dW ω) ^ p ∂P = (∫ ω, U ω ∂P) * (∫ ω, (dW ω) ^ p ∂P) :=
    hind.integral_fun_mul_eq_mul_integral hU_meas.aestronglyMeasurable
      (hdW_meas.pow_const p).aestronglyMeasurable
  have hmom : ∫ ω, (dW ω) ^ p ∂P = ∫ x : ℝ, x ^ p ∂gaussianReal 0 (t - s) := by
    rw [← hlaw.map_eq, integral_map hdW_meas.aemeasurable (continuous_pow p).aestronglyMeasurable]
  exact ⟨hprod_int, hprod_eq.trans (by rw [hmom])⟩

private lemma martingale_partial_integrable_pow {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {F : Filtration NNReal mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : NNReal → Ω → ℝ} (hW : IsFiltrationBrownian F P W)
    {N : ℕ} (u : Fin (N + 1) → NNReal) (hu : Monotone u)
    (g : Fin N → Ω → ℝ) (hgm : ∀ j, StronglyMeasurable[F (u j.castSucc)] (g j))
    {R : ℝ} (_hR : 0 ≤ R) (hgb : ∀ j ω, |g j ω| ≤ R) :
    (∀ k : ℕ, (hk : k ≤ N) →
      StronglyMeasurable[F (u ⟨k, Nat.lt_succ_of_le hk⟩)]
        (fun ω => ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.1 < k),
          g j ω * (W (u j.succ) ω - W (u j.castSucc) ω))) ∧
    (∀ k : ℕ, k ≤ N → ∀ p : ℕ,
      Integrable (fun ω => (∑ j ∈ Finset.univ.filter (fun j : Fin N => j.1 < k),
        g j ω * (W (u j.succ) ω - W (u j.castSucc) ω)) ^ p) P) := by
  have hsm : ∀ k : ℕ, (hk : k ≤ N) →
      StronglyMeasurable[F (u ⟨k, Nat.lt_succ_of_le hk⟩)]
        (fun ω => ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.1 < k),
          g j ω * (W (u j.succ) ω - W (u j.castSucc) ω)) := by
    intro k hk
    refine Finset.stronglyMeasurable_fun_sum _ fun j hj => ?_
    have hjk : j.1 < k := (Finset.mem_filter.mp hj).2
    have hle1 : u j.castSucc ≤ u ⟨k, Nat.lt_succ_of_le hk⟩ := hu (Fin.mk_le_mk.mpr (le_of_lt hjk))
    have hle2 : u j.succ ≤ u ⟨k, Nat.lt_succ_of_le hk⟩ := hu (Fin.mk_le_mk.mpr hjk)
    exact ((hgm j).mono (F.mono hle1)).mul
      (((hW.1 (u j.succ)).stronglyMeasurable.mono (F.mono hle2)).sub ((hW.1 (u
        j.castSucc)).stronglyMeasurable.mono (F.mono hle1)))
  refine ⟨hsm, ?_⟩
  intro k hk
  induction k with
  | zero =>
    intro p
    have heq : (fun ω : Ω => (∑ j ∈ Finset.univ.filter (fun j : Fin N => j.1 < 0),
        g j ω * (W (u j.succ) ω - W (u j.castSucc) ω)) ^ p) = fun _ => (0 : ℝ) ^ p := by
      ext ω; simp
    rw [heq]; exact integrable_const _
  | succ k ih =>
    intro p
    have hkN : k < N := Nat.lt_of_succ_le hk
    let jk : Fin N := ⟨k, hkN⟩
    let Sk : Ω → ℝ := fun ω => ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.1 < k),
      g j ω * (W (u j.succ) ω - W (u j.castSucc) ω)
    have hsplit : ∀ ω, (∑ j ∈ Finset.univ.filter (fun j : Fin N => j.1 < k + 1),
        g j ω * (W (u j.succ) ω - W (u j.castSucc) ω)) =
        Sk ω + g jk ω * (W (u jk.succ) ω - W (u jk.castSucc) ω) := by
      intro ω
      have hf : Finset.univ.filter (fun j : Fin N => j.1 < k + 1) =
          insert jk (Finset.univ.filter (fun j : Fin N => j.1 < k)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro h; rcases Nat.lt_succ_iff_lt_or_eq.mp h with h1 | h2
          · exact Or.inr h1
          · exact Or.inl (Fin.ext h2)
        · rintro (rfl | h1)
          · exact Nat.lt_succ_self k
          · exact Nat.lt_succ_of_lt h1
      have hnot : jk ∉ Finset.univ.filter (fun j : Fin N => j.1 < k) := by
        simp [jk]
      rw [hf, Finset.sum_insert hnot, add_comm]
    have hexp : (fun ω => (∑ j ∈ Finset.univ.filter (fun j : Fin N => j.1 < k + 1),
        g j ω * (W (u j.succ) ω - W (u j.castSucc) ω)) ^ p) =
        fun ω => ∑ m ∈ Finset.range (p + 1),
          ((p.choose m : ℝ) * (Sk ω) ^ m * (g jk ω) ^ (p - m)) *
            (W (u jk.succ) ω - W (u jk.castSucc) ω) ^ (p - m) := by
      ext ω; rw [hsplit, add_pow]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_pow]; ring
    rw [hexp]
    refine integrable_finsetSum _ fun m _ => ?_
    have hSm : StronglyMeasurable[F (u jk.castSucc)] Sk := hsm k (le_of_lt hkN)
    have hUm : StronglyMeasurable[F (u jk.castSucc)]
        (fun ω => (p.choose m : ℝ) * (Sk ω) ^ m * (g jk ω) ^ (p - m)) :=
      ((stronglyMeasurable_const.mul (hSm.pow m)).mul ((hgm jk).pow (p - m)))
    have hUi : Integrable (fun ω => (p.choose m : ℝ) * (Sk ω) ^ m * (g jk ω) ^ (p - m)) P := by
      have hbase : Integrable (fun ω => ((p.choose m : ℝ) * R ^ (p - m)) * |Sk ω| ^ m) P := by
        have h1 : Integrable (fun ω => (Sk ω) ^ (2 * m)) P := ih (le_of_lt hkN) (2 * m)
        have h2 : Integrable (fun ω => 1 + (Sk ω) ^ (2 * m)) P := (integrable_const 1).add h1
        have h3 : Integrable (fun ω => |Sk ω| ^ m) P := by
          refine h2.mono' ((hSm.mono (F.le _)).norm.pow m).aestronglyMeasurable
            (ae_of_all _ fun ω => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
          have hsq : (|Sk ω| ^ m) ^ 2 = (Sk ω) ^ (2 * m) := by
            rw [← pow_mul, mul_comm m 2, pow_mul, sq_abs, ← pow_mul]
          nlinarith [sq_nonneg (|Sk ω| ^ m - 1)]
        exact h3.const_mul _
      refine hbase.mono' (hUm.mono (F.le _)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow,
        abs_of_nonneg (Nat.cast_nonneg _)]
      have hgp : |g jk ω| ^ (p - m) ≤ R ^ (p - m) :=
        pow_le_pow_left₀ (abs_nonneg _) (hgb jk ω) (p - m)
      have hnn : 0 ≤ (p.choose m : ℝ) * |Sk ω| ^ m :=
        mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (abs_nonneg _) _)
      calc (p.choose m : ℝ) * |Sk ω| ^ m * |g jk ω| ^ (p - m)
          ≤ (p.choose m : ℝ) * |Sk ω| ^ m * R ^ (p - m) := mul_le_mul_of_nonneg_left hgp hnn
        _ = (p.choose m : ℝ) * R ^ (p - m) * |Sk ω| ^ m := by ring
    exact (indep_fs_incr_pow hW (hu (Fin.castSucc_le_succ jk)) hUm hUi (p - m)).1

private lemma martingale_sum_moments {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {F : Filtration NNReal mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : NNReal → Ω → ℝ} (hW : IsFiltrationBrownian F P W)
    {N : ℕ} (u : Fin (N + 1) → NNReal) (hu : Monotone u)
    (g : Fin N → Ω → ℝ) (hgm : ∀ j, StronglyMeasurable[F (u j.castSucc)] (g j))
    {R : ℝ} (hR : 0 ≤ R) (hgb : ∀ j ω, |g j ω| ≤ R)
    {ξ : Ω → ℝ} (hξm : StronglyMeasurable[F (u 0)] ξ)
    {Cξ : ℝ} (_hCξ : 0 ≤ Cξ) (hξb : ∀ ω, |ξ ω| ≤ Cξ) :
    let S : Ω → ℝ := fun ω => ∑ j : Fin N, g j ω * (W (u j.succ) ω - W (u j.castSucc) ω)
    (∫ ω, ξ ω * S ω ∂P = 0) ∧
    (∫ ω, ξ ω * (S ω) ^ 2 ∂P =
      ∫ ω, ξ ω * (∑ j : Fin N, ((u j.succ - u j.castSucc : NNReal) : ℝ) * (g j ω) ^ 2) ∂P) ∧
    (∫ ω, (S ω) ^ 2 ∂P ≤ R ^ 2 * ((u (Fin.last N) - u 0 : NNReal) : ℝ)) ∧
    (∫ ω, (S ω) ^ 4 ∂P ≤ 3 * R ^ 4 * ((u (Fin.last N) - u 0 : NNReal) : ℝ) ^ 2) := by
  obtain ⟨hsm, hint⟩ := martingale_partial_integrable_pow hW u hu g hgm hR hgb
  let part (k : ℕ) (ω : Ω) : ℝ :=
    ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.1 < k),
      g j ω * (W (u j.succ) ω - W (u j.castSucc) ω)
  have hpart_zero : ∀ ω, part 0 ω = 0 := fun ω => by simp [part]
  have hpart_N : ∀ ω, part N ω =
      ∑ j : Fin N, g j ω * (W (u j.succ) ω - W (u j.castSucc) ω) := by
    intro ω
    have hf : Finset.univ.filter (fun j : Fin N => j.1 < N) = Finset.univ := by
      ext j; simp
    simp [part]
  have hpart_succ : ∀ (k : ℕ) (hk : k < N) (ω : Ω),
      part (k + 1) ω = part k ω +
        g ⟨k, hk⟩ ω * (W (u (⟨k, hk⟩ : Fin N).succ) ω - W (u (⟨k, hk⟩ : Fin N).castSucc) ω) := by
    intro k hk ω
    let jk : Fin N := ⟨k, hk⟩
    have hf : Finset.univ.filter (fun j : Fin N => j.1 < k + 1) =
        insert jk (Finset.univ.filter (fun j : Fin N => j.1 < k)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h; rcases Nat.lt_succ_iff_lt_or_eq.mp h with h1 | h2
        · exact Or.inr h1
        · exact Or.inl (Fin.ext h2)
      · rintro (rfl | h1)
        · exact Nat.lt_succ_self k
        · exact Nat.lt_succ_of_lt h1
    have hnot : jk ∉ Finset.univ.filter (fun j : Fin N => j.1 < k) := by simp [jk]
    simp only [part, hf, Finset.sum_insert hnot, jk]; ring
  have hbdd_mul : ∀ {f : Ω → ℝ} {C : ℝ}, StronglyMeasurable f → (∀ ω, |f ω| ≤ C) →
      ∀ {h : Ω → ℝ}, Integrable h P → Integrable (fun ω => f ω * h ω) P := by
    intro f C hfm hfb h hhi
    refine (hhi.norm.const_mul (max C 0)).mono' (hfm.aestronglyMeasurable.mul
      hhi.aestronglyMeasurable)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hfb ω).trans (le_max_left C 0)) (abs_nonneg _)
  have hξ_meas : StronglyMeasurable ξ := hξm.mono (F.le (u 0))
  have h12 : ∀ (k : ℕ) (hk : k ≤ N),
      (∫ ω, ξ ω * part k ω ∂P = 0) ∧
      (∫ ω, ξ ω * (part k ω) ^ 2 ∂P =
        ∫ ω, ξ ω * (∑ j ∈ Finset.univ.filter (fun j : Fin N => j.1 < k),
          ((u j.succ - u j.castSucc : NNReal) : ℝ) * (g j ω) ^ 2) ∂P) ∧
      (∫ ω, (part k ω) ^ 2 ∂P ≤
        R ^ 2 * ((u ⟨k, Nat.lt_succ_of_le hk⟩ - u 0 : NNReal) : ℝ)) ∧
      (∫ ω, (part k ω) ^ 4 ∂P ≤
        3 * R ^ 4 * ((u ⟨k, Nat.lt_succ_of_le hk⟩ - u 0 : NNReal) : ℝ) ^ 2) := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp [hpart_zero]
    | succ k ih =>
      intro hk
      have hkN : k < N := Nat.lt_of_succ_le hk
      obtain ⟨ih1, ih2, ih3, ih4⟩ := ih (le_of_lt hkN)
      let jk : Fin N := ⟨k, hkN⟩
      have hle0 : u 0 ≤ u jk.castSucc := hu (Fin.zero_le _)
      have hle_step : u jk.castSucc ≤ u jk.succ := hu (Fin.castSucc_le_succ jk)
      set dt : ℝ := ((u jk.succ - u jk.castSucc : NNReal) : ℝ)
      have hdt_nn : 0 ≤ dt := NNReal.coe_nonneg _
      set Tk : ℝ := ((u jk.castSucc - u 0 : NNReal) : ℝ)
      have hTk_nn : 0 ≤ Tk := NNReal.coe_nonneg _
      have hTk_add : ((u ⟨k + 1, Nat.lt_succ_of_le hk⟩ - u 0 : NNReal) : ℝ) = Tk + dt := by
        have hle01 : u 0 ≤ u jk.succ := hle0.trans hle_step
        change ((u jk.succ - u 0 : NNReal) : ℝ) = Tk + dt
        rw [NNReal.coe_sub hle01]
        simp only [Tk, dt, NNReal.coe_sub hle0, NNReal.coe_sub hle_step]
        ring
      have hξk : StronglyMeasurable[F (u jk.castSucc)] ξ := hξm.mono (F.mono hle0)
      have hpk : StronglyMeasurable[F (u jk.castSucc)] (part k) := hsm k (le_of_lt hkN)
      have hgk : StronglyMeasurable[F (u jk.castSucc)] (g jk) := hgm jk
      have hgk_meas : StronglyMeasurable (g jk) := hgk.mono (F.le _)
      have hξ_int : Integrable ξ P := by
        simpa using hbdd_mul hξ_meas hξb (integrable_const (1 : ℝ))
      -- (1) First moment
      have hm1 : ∫ ω, ξ ω * part (k + 1) ω ∂P = 0 := by
        have heq : (fun ω => ξ ω * part (k + 1) ω) =
            fun ω => ξ ω * part k ω +
              (ξ ω * g jk ω) * (W (u jk.succ) ω - W (u jk.castSucc) ω) := by
          ext ω; rw [hpart_succ k hkN ω]; ring
        have hiA : Integrable (fun ω => ξ ω * part k ω) P := by
          simpa using hbdd_mul hξ_meas hξb (hint k (le_of_lt hkN) 1)
        have hUi : Integrable (fun ω => ξ ω * g jk ω) P := by
          have := hbdd_mul hgk_meas (hgb jk) hξ_int
          exact this.congr (ae_of_all _ fun ω => mul_comm _ _)
        obtain ⟨hiB, heB⟩ := indep_fs_incr_pow hW hle_step (hξk.mul hgk) hUi 1
        rw [heq, integral_add hiA (by simpa using hiB)]
        have heB' : ∫ ω, (ξ ω * g jk ω) * (W (u jk.succ) ω - W (u jk.castSucc) ω) ∂P = 0 := by
          simpa [integral_gaussianReal_pow_one] using heB
        rw [ih1, heB', add_zero]
      -- (2) Weighted second moment
      have hm2 : ∫ ω, ξ ω * (part (k + 1) ω) ^ 2 ∂P =
          ∫ ω, ξ ω * (∑ j ∈ Finset.univ.filter (fun j : Fin N => j.1 < k + 1),
            ((u j.succ - u j.castSucc : NNReal) : ℝ) * (g j ω) ^ 2) ∂P := by
        have heq : (fun ω => ξ ω * (part (k + 1) ω) ^ 2) =
            fun ω => (ξ ω * (part k ω) ^ 2 +
              (2 * ξ ω * part k ω * g jk ω) * (W (u jk.succ) ω - W (u jk.castSucc) ω)) +
              (ξ ω * (g jk ω) ^ 2) * (W (u jk.succ) ω - W (u jk.castSucc) ω) ^ 2 := by
          ext ω; rw [hpart_succ k hkN ω]; ring
        have hiA : Integrable (fun ω => ξ ω * (part k ω) ^ 2) P :=
          hbdd_mul hξ_meas hξb (hint k (le_of_lt hkN) 2)
        have hU1i : Integrable (fun ω => 2 * ξ ω * part k ω * g jk ω) P := by
          have h0 : Integrable (fun ω => part k ω) P := by simpa using hint k (le_of_lt hkN) 1
          have h1 := hbdd_mul hξ_meas hξb h0
          have h2 := (hbdd_mul hgk_meas (hgb jk) h1).const_mul 2
          exact h2.congr (ae_of_all _ fun ω => by dsimp only; ring)
        obtain ⟨hiB, heB⟩ := indep_fs_incr_pow hW hle_step
          (((stronglyMeasurable_const.mul hξk).mul hpk).mul hgk) hU1i 1
        have hU2i : Integrable (fun ω => ξ ω * (g jk ω) ^ 2) P := by
          have := hbdd_mul (hgk_meas.pow 2)
            (fun ω => by
              simp only [Pi.pow_apply, abs_pow]
              exact pow_le_pow_left₀ (abs_nonneg _) (hgb jk ω) 2) hξ_int
          exact this.congr (ae_of_all _ fun ω => mul_comm _ _)
        obtain ⟨hiC, heC⟩ := indep_fs_incr_pow hW hle_step (hξk.mul (hgk.pow 2)) hU2i 2
        have hiB' : Integrable (fun ω =>
            (2 * ξ ω * part k ω * g jk ω) * (W (u jk.succ) ω - W (u jk.castSucc) ω)) P := by
          simpa using hiB
        have hiC' : Integrable (fun ω =>
            (ξ ω * (g jk ω) ^ 2) * (W (u jk.succ) ω - W (u jk.castSucc) ω) ^ 2) P := hiC
        rw [heq,
          integral_add (f := fun ω => ξ ω * (part k ω) ^ 2 +
            (2 * ξ ω * part k ω * g jk ω) * (W (u jk.succ) ω - W (u jk.castSucc) ω))
            (hiA.add hiB') hiC',
          integral_add hiA hiB']
        have heB' : ∫ ω, (2 * ξ ω * part k ω * g jk ω) *
            (W (u jk.succ) ω - W (u jk.castSucc) ω) ∂P = 0 := by
          simpa [integral_gaussianReal_pow_one] using heB
        have heC' : ∫ ω, (ξ ω * (g jk ω) ^ 2) * (W (u jk.succ) ω - W (u jk.castSucc) ω) ^ 2 ∂P =
            (∫ ω, ξ ω * (g jk ω) ^ 2 ∂P) * dt := by
          simpa [dt, integral_gaussianReal_pow_two] using heC
        rw [heB', add_zero, ih2, heC']
        have hf : Finset.univ.filter (fun j : Fin N => j.1 < k + 1) =
            insert jk (Finset.univ.filter (fun j : Fin N => j.1 < k)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro h; rcases Nat.lt_succ_iff_lt_or_eq.mp h with h1 | h2
            · exact Or.inr h1
            · exact Or.inl (Fin.ext h2)
          · rintro (rfl | h1)
            · exact Nat.lt_succ_self k
            · exact Nat.lt_succ_of_lt h1
        have hnot : jk ∉ Finset.univ.filter (fun j : Fin N => j.1 < k) := by simp [jk]
        have hsum_int : Integrable (fun ω => ξ ω *
            ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.1 < k),
              ((u j.succ - u j.castSucc : NNReal) : ℝ) * (g j ω) ^ 2) P := by
          have : (fun ω => ξ ω * ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.1 < k),
              ((u j.succ - u j.castSucc : NNReal) : ℝ) * (g j ω) ^ 2) =
              fun ω => ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.1 < k),
                ((u j.succ - u j.castSucc : NNReal) : ℝ) * ((g j ω) ^ 2 * ξ ω) := by
            ext ω; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          rw [this]
          refine integrable_finsetSum _ fun j _ => ?_
          exact (hbdd_mul (((hgm j).mono (F.le _)).pow 2)
            (fun ω => by
              simp only [Pi.pow_apply, abs_pow]
              exact pow_le_pow_left₀ (abs_nonneg _) (hgb j ω) 2)
            hξ_int).const_mul _
        have hrhs_eq : (fun ω => ξ ω * ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.1 < k + 1),
            ((u j.succ - u j.castSucc : NNReal) : ℝ) * (g j ω) ^ 2) =
            fun ω => ξ ω * (∑ j ∈ Finset.univ.filter (fun j : Fin N => j.1 < k),
              ((u j.succ - u j.castSucc : NNReal) : ℝ) * (g j ω) ^ 2) +
              (ξ ω * (g jk ω) ^ 2) * dt := by
          ext ω; rw [hf, Finset.sum_insert hnot]; ring
        rw [hrhs_eq, integral_add hsum_int (hU2i.mul_const dt), integral_mul_const]
      -- (3) Second moment bound
      have hm3 : ∫ ω, (part (k + 1) ω) ^ 2 ∂P ≤
          R ^ 2 * ((u ⟨k + 1, Nat.lt_succ_of_le hk⟩ - u 0 : NNReal) : ℝ) := by
        have heq : (fun ω => (part (k + 1) ω) ^ 2) =
            fun ω => ((part k ω) ^ 2 +
              (2 * part k ω * g jk ω) * (W (u jk.succ) ω - W (u jk.castSucc) ω)) +
              (g jk ω) ^ 2 * (W (u jk.succ) ω - W (u jk.castSucc) ω) ^ 2 := by
          ext ω; rw [hpart_succ k hkN ω]; ring
        have hiA : Integrable (fun ω => (part k ω) ^ 2) P := hint k (le_of_lt hkN) 2
        have hU1i : Integrable (fun ω => 2 * part k ω * g jk ω) P := by
          have h0 : Integrable (part k) P := by simpa using hint k (le_of_lt hkN) 1
          exact ((hbdd_mul hgk_meas (hgb jk) h0).const_mul 2).congr (ae_of_all _ fun ω => by
            dsimp only; ring)
        obtain ⟨hiB, heB⟩ := indep_fs_incr_pow hW hle_step
          ((stronglyMeasurable_const.mul hpk).mul hgk) hU1i 1
        have hU2i : Integrable (fun ω => (g jk ω) ^ 2) P := by
          simpa using hbdd_mul (hgk_meas.pow 2)
            (fun ω => by
              simp only [Pi.pow_apply, abs_pow]
              exact pow_le_pow_left₀ (abs_nonneg _) (hgb jk ω) 2)
            (integrable_const (1 : ℝ))
        obtain ⟨hiC, heC⟩ := indep_fs_incr_pow hW hle_step (hgk.pow 2) hU2i 2
        have hiB' : Integrable (fun ω =>
            (2 * part k ω * g jk ω) * (W (u jk.succ) ω - W (u jk.castSucc) ω)) P := by
          simpa using hiB
        have hiC' : Integrable (fun ω =>
            (g jk ω) ^ 2 * (W (u jk.succ) ω - W (u jk.castSucc) ω) ^ 2) P := hiC
        rw [heq,
          integral_add (f := fun ω => (part k ω) ^ 2 +
            (2 * part k ω * g jk ω) * (W (u jk.succ) ω - W (u jk.castSucc) ω))
            (hiA.add hiB') hiC',
          integral_add hiA hiB']
        have heB' : ∫ ω, (2 * part k ω * g jk ω) *
            (W (u jk.succ) ω - W (u jk.castSucc) ω) ∂P = 0 := by
          simpa [integral_gaussianReal_pow_one] using heB
        have hg2_le : ∫ ω, (g jk ω) ^ 2 ∂P ≤ R ^ 2 := by
          calc ∫ ω, (g jk ω) ^ 2 ∂P ≤ ∫ _ : Ω, R ^ 2 ∂P :=
                integral_mono hU2i (integrable_const _) fun ω => by
                  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hgb jk ω) 2
            _ = R ^ 2 := by simp
        have heC' : ∫ ω, (g jk ω) ^ 2 * (W (u jk.succ) ω - W (u jk.castSucc) ω) ^ 2 ∂P =
            (∫ ω, (g jk ω) ^ 2 ∂P) * dt := by
          simpa [dt, integral_gaussianReal_pow_two] using heC
        rw [heB', add_zero, heC', hTk_add, mul_add]
        have hmul_le : (∫ ω, (g jk ω) ^ 2 ∂P) * dt ≤ R ^ 2 * dt :=
          mul_le_mul_of_nonneg_right hg2_le hdt_nn
        exact add_le_add ih3 hmul_le
      -- (4) Fourth moment bound
      have hm4 : ∫ ω, (part (k + 1) ω) ^ 4 ∂P ≤
          3 * R ^ 4 * ((u ⟨k + 1, Nat.lt_succ_of_le hk⟩ - u 0 : NNReal) : ℝ) ^ 2 := by
        set dW : Ω → ℝ := fun ω => W (u jk.succ) ω - W (u jk.castSucc) ω
        have hU1 : Integrable (fun ω => 4 * (part k ω) ^ 3 * g jk ω) P :=
          ((hbdd_mul hgk_meas (hgb jk) (hint k (le_of_lt hkN) 3)).const_mul 4).congr
            (ae_of_all _ fun ω => by dsimp only; ring)
        have hU2 : Integrable (fun ω => 6 * (part k ω) ^ 2 * (g jk ω) ^ 2) P :=
          ((hbdd_mul (hgk_meas.pow 2)
            (fun ω => by
              simp only [Pi.pow_apply, abs_pow]
              exact pow_le_pow_left₀ (abs_nonneg _) (hgb jk ω) 2)
            (hint k (le_of_lt hkN) 2)).const_mul 6).congr
            (ae_of_all _ fun ω => by simp only [Pi.pow_apply]; ring)
        have hU3 : Integrable (fun ω => 4 * part k ω * (g jk ω) ^ 3) P := by
          have h0 : Integrable (part k) P := by simpa using hint k (le_of_lt hkN) 1
          exact ((hbdd_mul (hgk_meas.pow 3)
            (fun ω => by
              simp only [Pi.pow_apply, abs_pow]
              exact pow_le_pow_left₀ (abs_nonneg _) (hgb jk ω) 3)
            h0).const_mul 4).congr
            (ae_of_all _ fun ω => by simp only [Pi.pow_apply]; ring)
        have hU4 : Integrable (fun ω => (g jk ω) ^ 4) P := by
          simpa using hbdd_mul (hgk_meas.pow 4)
            (fun ω => by
              simp only [Pi.pow_apply, abs_pow]
              exact pow_le_pow_left₀ (abs_nonneg _) (hgb jk ω) 4)
            (integrable_const (1 : ℝ))
        obtain ⟨hi1, he1⟩ := indep_fs_incr_pow hW hle_step
          ((stronglyMeasurable_const.mul (hpk.pow 3)).mul hgk) hU1 1
        obtain ⟨hi2, he2⟩ := indep_fs_incr_pow hW hle_step
          ((stronglyMeasurable_const.mul (hpk.pow 2)).mul (hgk.pow 2)) hU2 2
        obtain ⟨hi3, he3⟩ := indep_fs_incr_pow hW hle_step
          ((stronglyMeasurable_const.mul hpk).mul (hgk.pow 3)) hU3 3
        obtain ⟨hi4, he4⟩ := indep_fs_incr_pow hW hle_step (hgk.pow 4) hU4 4
        have hi0 : Integrable (fun ω => (part k ω) ^ 4) P := hint k (le_of_lt hkN) 4
        have hi1' : Integrable (fun ω => (4 * (part k ω) ^ 3 * g jk ω) * dW ω) P := by
          simpa [dW] using hi1
        have hi2' : Integrable (fun ω => (6 * (part k ω) ^ 2 * (g jk ω) ^ 2) * (dW ω) ^ 2) P := hi2
        have hi3' : Integrable (fun ω => (4 * part k ω * (g jk ω) ^ 3) * (dW ω) ^ 3) P := hi3
        have hi4' : Integrable (fun ω => (g jk ω) ^ 4 * (dW ω) ^ 4) P := hi4
        have heq : (fun ω => (part (k + 1) ω) ^ 4) =
            fun ω => ((((part k ω) ^ 4 + (4 * (part k ω) ^ 3 * g jk ω) * dW ω) +
              (6 * (part k ω) ^ 2 * (g jk ω) ^ 2) * (dW ω) ^ 2) +
              (4 * part k ω * (g jk ω) ^ 3) * (dW ω) ^ 3) +
              (g jk ω) ^ 4 * (dW ω) ^ 4 := by
          ext ω; simp only [dW]; rw [hpart_succ k hkN ω]; ring
        have hsum_eq : ∫ ω, (part (k + 1) ω) ^ 4 ∂P =
            (((∫ ω, (part k ω) ^ 4 ∂P) +
            (∫ ω, (4 * (part k ω) ^ 3 * g jk ω) * dW ω ∂P)) +
            (∫ ω, (6 * (part k ω) ^ 2 * (g jk ω) ^ 2) * (dW ω) ^ 2 ∂P)) +
            (∫ ω, (4 * part k ω * (g jk ω) ^ 3) * (dW ω) ^ 3 ∂P) +
            (∫ ω, (g jk ω) ^ 4 * (dW ω) ^ 4 ∂P) := by
          rw [heq,
            integral_add (f := fun ω => (((part k ω) ^ 4 + (4 * (part k ω) ^ 3 * g jk ω) * dW ω) +
              (6 * (part k ω) ^ 2 * (g jk ω) ^ 2) * (dW ω) ^ 2) +
              (4 * part k ω * (g jk ω) ^ 3) * (dW ω) ^ 3)
              (((hi0.add hi1').add hi2').add hi3') hi4',
            integral_add (f := fun ω => ((part k ω) ^ 4 + (4 * (part k ω) ^ 3 * g jk ω) * dW ω) +
              (6 * (part k ω) ^ 2 * (g jk ω) ^ 2) * (dW ω) ^ 2)
              ((hi0.add hi1').add hi2') hi3',
            integral_add (f := fun ω => (part k ω) ^ 4 + (4 * (part k ω) ^ 3 * g jk ω) * dW ω)
              (hi0.add hi1') hi2',
            integral_add hi0 hi1']
        rw [hsum_eq]
        have hz1 : ∫ ω, (4 * (part k ω) ^ 3 * g jk ω) * dW ω ∂P = 0 := by
          simpa [dW, integral_gaussianReal_pow_one] using he1
        have hz3 : ∫ ω, (4 * part k ω * (g jk ω) ^ 3) * (dW ω) ^ 3 ∂P = 0 := by
          simpa [dW, integral_gaussianReal_pow_three] using he3
        have hb2 : ∫ ω, 6 * (part k ω) ^ 2 * (g jk ω) ^ 2 ∂P ≤ 6 * R ^ 2 * ∫ ω,
          (part k ω) ^ 2 ∂P := by
          rw [← integral_const_mul]
          refine integral_mono hU2 ((hint k (le_of_lt hkN) 2).const_mul _) fun ω => ?_
          have hg2 : (g jk ω) ^ 2 ≤ R ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hgb jk ω) 2
          nlinarith [sq_nonneg (part k ω)]
        have hb4 : ∫ ω, (g jk ω) ^ 4 ∂P ≤ R ^ 4 := by
          calc ∫ ω, (g jk ω) ^ 4 ∂P ≤ ∫ _ : Ω, R ^ 4 ∂P :=
                integral_mono hU4 (integrable_const _) fun ω => by
                  have : (g jk ω) ^ 4 = |g jk ω| ^ 4 := by rw [← abs_pow,
                    abs_of_nonneg (by positivity)]
                  rw [this]; exact pow_le_pow_left₀ (abs_nonneg _) (hgb jk ω) 4
            _ = R ^ 4 := by simp
        have he2' : ∫ ω, (6 * (part k ω) ^ 2 * (g jk ω) ^ 2) * (dW ω) ^ 2 ∂P =
            (∫ ω, 6 * (part k ω) ^ 2 * (g jk ω) ^ 2 ∂P) * dt := by
          simpa [dW, dt, integral_gaussianReal_pow_two] using he2
        have he4' : ∫ ω, (g jk ω) ^ 4 * (dW ω) ^ 4 ∂P =
            (∫ ω, (g jk ω) ^ 4 ∂P) * (3 * dt ^ 2) := by
          simpa [dW, dt, integral_gaussianReal_pow_four] using he4
        rw [hz1, hz3, he2', he4', add_zero, add_zero, hTk_add]
        have ht2 : (∫ ω, 6 * (part k ω) ^ 2 * (g jk ω) ^ 2 ∂P) * dt ≤
            6 * R ^ 4 * Tk * dt := by
          calc (∫ ω, 6 * (part k ω) ^ 2 * (g jk ω) ^ 2 ∂P) * dt
              ≤ (6 * R ^ 2 * ∫ ω, (part k ω) ^ 2 ∂P) * dt :=
                mul_le_mul_of_nonneg_right hb2 hdt_nn
            _ ≤ (6 * R ^ 2 * (R ^ 2 * Tk)) * dt :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left ih3 (by positivity)) hdt_nn
            _ = 6 * R ^ 4 * Tk * dt := by ring
        have ht4 : (∫ ω, (g jk ω) ^ 4 ∂P) * (3 * dt ^ 2) ≤ 3 * R ^ 4 * dt ^ 2 := by
          calc (∫ ω, (g jk ω) ^ 4 ∂P) * (3 * dt ^ 2)
              ≤ R ^ 4 * (3 * dt ^ 2) := mul_le_mul_of_nonneg_right hb4 (by positivity)
            _ = 3 * R ^ 4 * dt ^ 2 := by ring
        have hexp_rhs : 3 * R ^ 4 * (Tk + dt) ^ 2 =
            3 * R ^ 4 * Tk ^ 2 + 6 * R ^ 4 * Tk * dt + 3 * R ^ 4 * dt ^ 2 := by ring
        rw [hexp_rhs]
        exact add_le_add (add_le_add ih4 ht2) ht4
      exact ⟨hm1, hm2, hm3, hm4⟩
  obtain ⟨m1, m2, m3, m4⟩ := h12 N le_rfl
  have hfN : Finset.univ.filter (fun j : Fin N => j.1 < N) = Finset.univ := by
    ext j; simp
  simp only [hpart_N, hfN] at m1 m2 m3 m4
  exact ⟨m1, m2, m3, m4⟩

/-! ## Section 2: Riemann-Itô linearity, dyadic increments, and L4-bounded convergence -/

private lemma isItoIntegral_sub {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {F : Filtration NNReal mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W H₁ H₂ I₁ I₂ : NNReal → Ω → ℝ}
    (h₁ : IsItoIntegral F P W H₁ I₁) (h₂ : IsItoIntegral F P W H₂ I₂) :
    IsItoIntegral F P W (fun t ω => H₂ t ω - H₁ t ω) (fun t ω => I₂ t ω - I₁ t ω) := by
  refine ⟨fun t => (h₂.1 t).sub (h₁.1 t), ?_, ?_⟩
  · filter_upwards [h₁.2.1, h₂.2.1] with ω hc₁ hc₂
    exact hc₂.sub hc₁
  · intro t ε hε η hη
    have hε2 : 0 < ε / 2 := half_pos hε
    have hη2 : (0 : ENNReal) < η / 2 := by
      rcases eq_or_ne η ⊤ with rfl | hne
      · simp
      · exact ENNReal.div_pos hη.ne' (by simp)
    obtain ⟨δ₁, hδ₁, hb₁⟩ := h₁.2.2 t (ε / 2) hε2 (η / 2) hη2
    obtain ⟨δ₂, hδ₂, hb₂⟩ := h₂.2.2 t (ε / 2) hε2 (η / 2) hη2
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun π hπ => ?_⟩
    have hsub : {ω | ε < |riemannItoSum π W (fun s ω' => H₂ s ω' - H₁ s ω') ω -
        (I₂ t ω - I₁ t ω)|} ⊆
        {ω | ε / 2 < |riemannItoSum π W H₂ ω - I₂ t ω|} ∪
        {ω | ε / 2 < |riemannItoSum π W H₁ ω - I₁ t ω|} := by
      intro ω hω
      simp only [Set.mem_ofPred, Set.mem_union] at hω ⊢
      have hsum : riemannItoSum π W (fun s ω' => H₂ s ω' - H₁ s ω') ω =
          riemannItoSum π W H₂ ω - riemannItoSum π W H₁ ω := by
        simp only [riemannItoSum, sub_mul, Finset.sum_sub_distrib]
      rw [hsum] at hω
      have htri : |(riemannItoSum π W H₂ ω - riemannItoSum π W H₁ ω) - (I₂ t ω - I₁ t ω)| ≤
          |riemannItoSum π W H₂ ω - I₂ t ω| + |riemannItoSum π W H₁ ω - I₁ t ω| := by
        have : (riemannItoSum π W H₂ ω - riemannItoSum π W H₁ ω) - (I₂ t ω - I₁ t ω) =
            (riemannItoSum π W H₂ ω - I₂ t ω) - (riemannItoSum π W H₁ ω - I₁ t ω) := by ring
        rw [this]; exact abs_sub _ _
      by_contra h
      have h' : |riemannItoSum π W H₂ ω - I₂ t ω| ≤ ε / 2 ∧
          |riemannItoSum π W H₁ ω - I₁ t ω| ≤ ε / 2 :=
        ⟨le_of_not_gt fun c => h (Or.inl c), le_of_not_gt fun c => h (Or.inr c)⟩
      linarith
    have hm1 := hb₁ π (lt_of_lt_of_le hπ (min_le_left _ _))
    have hm2 := hb₂ π (lt_of_lt_of_le hπ (min_le_right _ _))
    calc P {ω | ε < |riemannItoSum π W (fun s ω' => H₂ s ω' - H₁ s ω') ω - (I₂ t ω - I₁ t ω)|}
        ≤ P {ω | ε / 2 < |riemannItoSum π W H₂ ω - I₂ t ω|} +
          P {ω | ε / 2 < |riemannItoSum π W H₁ ω - I₁ t ω|} :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ < η / 2 + η / 2 := ENNReal.add_lt_add hm2 hm1
      _ = η := ENNReal.add_halves η

private noncomputable def unifPt (a b : NNReal) (N k : ℕ) : NNReal :=
  if N = 0 then a else a + Real.toNNReal (((min k N : ℕ) : ℝ) / (N : ℝ) * ((b - a : NNReal) : ℝ))

private lemma unifPt_coe {a b : NNReal} (hab : a ≤ b) {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    (unifPt a b N k : ℝ) = (a : ℝ) + (k : ℝ) / (N : ℝ) * ((b : ℝ) - (a : ℝ)) := by
  have hnn : 0 ≤ (k : ℝ) / (N : ℝ) * ((b : ℝ) - (a : ℝ)) :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N))
      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))
  simp [unifPt, hN.ne', Nat.min_eq_left hk, NNReal.coe_sub hab, Real.coe_toNNReal _ hnn]

private lemma unifPt_zero (a b : NNReal) (N : ℕ) : unifPt a b N 0 = a := by
  by_cases hN : N = 0
  · simp [unifPt, hN]
  · simp [unifPt, hN]

private lemma unifPt_self {a b : NNReal} (hab : a ≤ b) {N : ℕ} (hN : 0 < N) :
    unifPt a b N N = b := by
  apply NNReal.eq
  rw [unifPt_coe hab hN le_rfl, div_self (Nat.cast_ne_zero.mpr hN.ne'), one_mul, add_sub_cancel]

private lemma unifPt_mono {a b : NNReal} (hab : a ≤ b) {N : ℕ} (hN : 0 < N)
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ N) :
    unifPt a b N j ≤ unifPt a b N k := by
  rw [← NNReal.coe_le_coe, unifPt_coe hab hN (hjk.trans hk), unifPt_coe hab hN hk]
  have h1 : (j : ℝ) / (N : ℝ) ≤ (k : ℝ) / (N : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hjk) (Nat.cast_nonneg N)
  exact add_le_add_right (mul_le_mul_of_nonneg_right h1
    (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))) _

private lemma unifPt_step {a b : NNReal} (hab : a ≤ b) {N k : ℕ} (hk : k < N) :
    ((unifPt a b N (k + 1) - unifPt a b N k : NNReal) : ℝ) = ((b : ℝ) - (a : ℝ)) / (N : ℝ) := by
  have hN : 0 < N := Nat.zero_lt_of_lt hk
  have hle := unifPt_mono hab hN (Nat.le_succ k) hk
  rw [NNReal.coe_sub hle, unifPt_coe hab hN hk, unifPt_coe hab hN (le_of_lt hk)]
  push_cast
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp
  ring

private noncomputable def dyadicPt (a b : NNReal) (m k : ℕ) : NNReal :=
  unifPt a b (2 ^ m) k

private lemma dyadicPt_coe {a b : NNReal} (hab : a ≤ b) (m : ℕ) {k : ℕ} (hk : k ≤ 2 ^ m) :
    (dyadicPt a b m k : ℝ) = (a : ℝ) + (k : ℝ) / (2 ^ m : ℝ) * ((b : ℝ) - (a : ℝ)) := by
  simpa [dyadicPt] using unifPt_coe hab (Nat.pos_of_ne_zero (by positivity)) hk

private lemma dyadicPt_zero (a b : NNReal) (m : ℕ) : dyadicPt a b m 0 = a :=
  unifPt_zero a b (2 ^ m)

private lemma dyadicPt_last {a b : NNReal} (hab : a ≤ b) (m : ℕ) :
    dyadicPt a b m (2 ^ m) = b :=
  unifPt_self hab (Nat.pos_of_ne_zero (by positivity))

private lemma dyadicPt_mono {a b : NNReal} (hab : a ≤ b) (m : ℕ)
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ 2 ^ m) :
    dyadicPt a b m j ≤ dyadicPt a b m k :=
  unifPt_mono hab (Nat.pos_of_ne_zero (by positivity)) hjk hk

private lemma dyadicPt_ge_left {a b : NNReal} (hab : a ≤ b) (m : ℕ) {k : ℕ} (hk : k ≤ 2 ^ m) :
    a ≤ dyadicPt a b m k := by
  have h := dyadicPt_mono hab m (Nat.zero_le k) hk
  rwa [dyadicPt_zero] at h

private lemma dyadicPt_le_right {a b : NNReal} (hab : a ≤ b) (m : ℕ) {k : ℕ} (hk : k ≤ 2 ^ m) :
    dyadicPt a b m k ≤ b := by
  have h := dyadicPt_mono hab m hk le_rfl
  rwa [dyadicPt_last hab m] at h

private lemma dyadicPt_step {a b : NNReal} (hab : a ≤ b) (m : ℕ) {k : ℕ} (hk : k < 2 ^ m) :
    ((dyadicPt a b m (k + 1) - dyadicPt a b m k : NNReal) : ℝ) =
      ((b : ℝ) - (a : ℝ)) / (2 ^ m : ℝ) := by
  simpa [dyadicPt] using unifPt_step hab hk

private lemma dyadicPt_refine {a b : NNReal} (hab : a ≤ b) (m d : ℕ) {k : ℕ} (hk : k ≤ 2 ^ m) :
    dyadicPt a b (m + d) (k * 2 ^ d) = dyadicPt a b m k := by
  have hk' : k * 2 ^ d ≤ 2 ^ (m + d) := by
    rw [pow_add]; exact Nat.mul_le_mul_right _ hk
  apply NNReal.eq
  rw [dyadicPt_coe hab (m + d) hk', dyadicPt_coe hab m hk, pow_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  have hd : (2 : ℝ) ^ d ≠ 0 := by positivity
  rw [mul_div_mul_right _ _ hd]

private lemma concat_partition_prob {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {F : Filtration NNReal mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W H I : NNReal → Ω → ℝ} (hI : IsItoIntegral F P W H I)
    {a b : NNReal} (_hab : a ≤ b) {ε : ℝ} (hε : 0 < ε) {η : ENNReal} (hη : 0 < η) :
    ∃ δ : NNReal, 0 < δ ∧ ∀ (K : ℕ) (v : Fin (K + 1) → NNReal),
      Monotone v → v 0 = a → v (Fin.last K) = b →
      (∀ i : Fin K, v i.succ - v i.castSucc < δ) →
      P {ω | ε < |(∑ i : Fin K, H (v i.castSucc) ω * (W (v i.succ) ω - W (v i.castSucc) ω)) -
        (I b ω - I a ω)|} < η := by
  have hε2 : 0 < ε / 2 := half_pos hε
  have hη2 : (0 : ENNReal) < η / 2 := by
    rcases eq_or_ne η ⊤ with rfl | hne
    · simp
    · exact ENNReal.div_pos hη.ne' (by simp)
  obtain ⟨δ₁, hδ₁, hb₁⟩ := hI.2.2 a (ε / 2) hε2 (η / 2) hη2
  obtain ⟨δ₂, hδ₂, hb₂⟩ := hI.2.2 b (ε / 2) hε2 (η / 2) hη2
  set δ : NNReal := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  refine ⟨δ, hδ, fun K v hv hv0 hvl hvmesh => ?_⟩
  obtain ⟨M, hM_gt⟩ := exists_nat_gt ((a : ℝ) / (δ : ℝ))
  let M' : ℕ := M + 1
  have hM' : 0 < M' := Nat.succ_pos M
  have hstep_a : (a : ℝ) / (M' : ℝ) < (δ : ℝ) := by
    have hM'pos : (0 : ℝ) < (M' : ℝ) := Nat.cast_pos.mpr hM'
    have hδpos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
    rw [div_lt_iff₀ hM'pos]
    have h1 : (a : ℝ) < (M : ℝ) * (δ : ℝ) := (div_lt_iff₀ hδpos).mp hM_gt
    have h2 : (M : ℝ) < (M' : ℝ) := by exact_mod_cast Nat.lt_succ_self M
    nlinarith
  let π₁ : TimePartition a :=
    { steps := M'
      pts := fun i => unifPt 0 a M' i.1
      mono := fun i j hij => unifPt_mono zero_le hM' hij (Nat.le_of_lt_succ j.2)
      start_eq := unifPt_zero 0 a M'
      end_eq := unifPt_self zero_le hM' }
  have hπ₁_mesh : π₁.mesh < δ₁ := by
    refine lt_of_lt_of_le ?_ (min_le_left δ₁ δ₂)
    rw [TimePartition.mesh, Finset.sup_lt_iff hδ]
    intro i _
    rw [← NNReal.coe_lt_coe]
    change ((unifPt 0 a M' (i.1 + 1) - unifPt 0 a M' i.1 : NNReal) : ℝ) < (δ : ℝ)
    rw [unifPt_step zero_le i.2, NNReal.coe_zero, sub_zero]
    exact hstep_a
  let pts₂ : Fin (M' + K + 1) → NNReal := fun i =>
    if hi : i.1 ≤ M' then unifPt 0 a M' i.1
    else v ⟨i.1 - M', by omega⟩
  have hpts₂_mono : Monotone pts₂ := by
    intro i j hij
    have hij' : i.1 ≤ j.1 := hij
    simp only [pts₂]
    split_ifs with hi hj hj
    · exact unifPt_mono zero_le hM' hij' hj
    · calc unifPt 0 a M' i.1 ≤ unifPt 0 a M' M' := unifPt_mono zero_le hM' hi le_rfl
        _ = a := unifPt_self zero_le hM'
        _ = v 0 := hv0.symm
        _ ≤ v ⟨j.1 - M', by omega⟩ := hv (Fin.zero_le _)
    · omega
    · exact hv (Fin.mk_le_mk.mpr (by omega))
  let π₂ : TimePartition b :=
    { steps := M' + K
      pts := pts₂
      mono := hpts₂_mono
      start_eq := by simp [pts₂, unifPt_zero]
      end_eq := by
        simp only [pts₂, Fin.val_last]
        by_cases hK : K = 0
        · subst hK
          simp only [add_zero, le_refl, ↓reduceDIte]
          rw [unifPt_self zero_le hM']
          have : v 0 = v (Fin.last 0) := rfl
          exact hv0.symm.trans (this.trans hvl)
        · have hnot : ¬ (M' + K ≤ M') := by omega
          simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
          exact hvl }
  have hpts₂_right : ∀ j : Fin (K + 1), pts₂ ⟨M' + j.1, by omega⟩ = v j := by
    intro j
    simp only [pts₂]
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = 0 := Fin.ext hj0
      subst hj_eq
      simp only [Fin.val_zero, add_zero, le_refl, ↓reduceDIte]
      rw [unifPt_self zero_le hM', hv0]
    · have hnot : ¬ (M' + j.1 ≤ M') := by omega
      simp [hnot]
  have hπ₂_mesh : π₂.mesh < δ₂ := by
    refine lt_of_lt_of_le ?_ (min_le_right δ₁ δ₂)
    rw [TimePartition.mesh, Finset.sup_lt_iff hδ]
    intro i _
    by_cases hi : i.1 < M'
    · have h1 : pts₂ i.castSucc = unifPt 0 a M' i.1 := by
        simp [pts₂, le_of_lt hi]
      have h2 : pts₂ i.succ = unifPt 0 a M' (i.1 + 1) := by
        simp [pts₂, Nat.succ_le_of_lt hi]
      change ((pts₂ i.succ - pts₂ i.castSucc : NNReal) : ℝ) < (δ : ℝ)
      rw [h1, h2, unifPt_step zero_le hi, NNReal.coe_zero, sub_zero]
      exact hstep_a
    · have hi_lt : i.1 < M' + K := i.2
      let j : Fin K := ⟨i.1 - M', by omega⟩
      have hc : pts₂ i.castSucc = v j.castSucc := by
        have he : i.castSucc = ⟨M' + j.castSucc.1, by simp [j]; omega⟩ :=
          Fin.ext (by simp [j]; omega)
        rw [he, hpts₂_right j.castSucc]
      have hs : pts₂ i.succ = v j.succ := by
        have he : i.succ = ⟨M' + j.succ.1, by simp [j]; omega⟩ :=
          Fin.ext (by simp [j]; omega)
        rw [he, hpts₂_right j.succ]
      change pts₂ i.succ - pts₂ i.castSucc < δ
      rw [hc, hs]
      exact hvmesh j
  have hsum_split : ∀ ω, riemannItoSum π₂ W H ω = riemannItoSum π₁ W H ω +
      ∑ j : Fin K, H (v j.castSucc) ω * (W (v j.succ) ω - W (v j.castSucc) ω) := by
    intro ω
    simp only [riemannItoSum, π₂, π₁]
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : pts₂ (Fin.castAdd K i).castSucc = unifPt 0 a M' i.1 := by
        simp [pts₂, le_of_lt i.2]
      have h2 : pts₂ (Fin.castAdd K i).succ = unifPt 0 a M' (i.1 + 1) := by
        simp [pts₂, Nat.succ_le_of_lt i.2]
      rw [h1, h2]; rfl
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hc : pts₂ (Fin.natAdd M' j).castSucc = v j.castSucc := by
        have he : (Fin.natAdd M' j).castSucc = ⟨M' + j.castSucc.1, by simp⟩ :=
          Fin.ext (by simp)
        rw [he, hpts₂_right j.castSucc]
      have hs : pts₂ (Fin.natAdd M' j).succ = v j.succ := by
        have he : (Fin.natAdd M' j).succ = ⟨M' + j.succ.1, by simp⟩ :=
          Fin.ext (by simp [Nat.add_assoc])
        rw [he, hpts₂_right j.succ]
      rw [hc, hs]
  have hsub : {ω | ε < |(∑ j : Fin K, H (v j.castSucc) ω *
      (W (v j.succ) ω - W (v j.castSucc) ω)) - (I b ω - I a ω)|} ⊆
      {ω | ε / 2 < |riemannItoSum π₂ W H ω - I b ω|} ∪
      {ω | ε / 2 < |riemannItoSum π₁ W H ω - I a ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred, Set.mem_union] at hω ⊢
    have hid : (∑ j : Fin K, H (v j.castSucc) ω * (W (v j.succ) ω - W (v j.castSucc) ω)) -
        (I b ω - I a ω) =
        (riemannItoSum π₂ W H ω - I b ω) - (riemannItoSum π₁ W H ω - I a ω) := by
      rw [hsum_split ω]; ring
    rw [hid] at hω
    have htri := abs_sub (riemannItoSum π₂ W H ω - I b ω) (riemannItoSum π₁ W H ω - I a ω)
    by_contra h
    have h1 : |riemannItoSum π₂ W H ω - I b ω| ≤ ε / 2 := le_of_not_gt fun c => h (Or.inl c)
    have h2 : |riemannItoSum π₁ W H ω - I a ω| ≤ ε / 2 := le_of_not_gt fun c => h (Or.inr c)
    linarith
  calc P {ω | ε < |(∑ j : Fin K, H (v j.castSucc) ω *
        (W (v j.succ) ω - W (v j.castSucc) ω)) - (I b ω - I a ω)|}
      ≤ P {ω | ε / 2 < |riemannItoSum π₂ W H ω - I b ω|} +
        P {ω | ε / 2 < |riemannItoSum π₁ W H ω - I a ω|} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ < η / 2 + η / 2 := ENNReal.add_lt_add (hb₂ π₂ hπ₂_mesh) (hb₁ π₁ hπ₁_mesh)
    _ = η := ENNReal.add_halves η

private def TendstoInProb {Ω : Type u} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (S : ℕ → Ω → ℝ) (M : Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ η : ENNReal, 0 < η →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → P {ω | ε < |S n ω - M ω|} < η

private lemma l4_and_l1_l2_of_tendstoInProb {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {S : ℕ → Ω → ℝ} {M : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hSm : ∀ n, AEStronglyMeasurable (S n) P)
    (hMm : AEStronglyMeasurable M P)
    (hS4 : ∀ n, Integrable (fun ω => (S n ω) ^ 4) P)
    (hSb : ∀ n, ∫ ω, (S n ω) ^ 4 ∂P ≤ C)
    (hprob : TendstoInProb P S M) :
    Integrable (fun ω => (M ω) ^ 4) P ∧
    (∫ ω, (M ω) ^ 4 ∂P ≤ C) ∧
    Tendsto (fun n => ∫ ω, |S n ω - M ω| ∂P) atTop (nhds 0) ∧
    Tendsto (fun n => ∫ ω, (S n ω - M ω) ^ 2 ∂P) atTop (nhds 0) := by
  -- Step 1: Extract a fast subsequence converging P-a.e. to M via Borel-Cantelli
  have hstep : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      P {ω | (1 / 2 : ℝ) ^ k < |S n ω - M ω|} < ((1 / 2 : ENNReal) ^ k) := by
    intro k
    exact hprob ((1 / 2 : ℝ) ^ k) (by positivity) ((1 / 2 : ENNReal) ^ k)
      (ENNReal.pow_pos (by simp) k)
  choose Nseq hNseq using hstep
  let idx : ℕ → ℕ := fun k => Nat.rec (Nseq 0) (fun j prev => max (prev + 1) (Nseq (j + 1))) k
  have hidx_ge : ∀ k, Nseq k ≤ idx k := by
    intro k; cases k with
    | zero => exact le_rfl
    | succ j => exact le_max_right _ _
  have hsum : (∑' k : ℕ, P {ω | (1 / 2 : ℝ) ^ k < |S (idx k) ω - M ω|}) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun k =>
      le_of_lt (hNseq k (idx k) (hidx_ge k))) ?_)
    rw [ENNReal.tsum_geometric]
    norm_num
  have hae_ev := ae_eventually_notMem hsum
  have hae_conv : ∀ᵐ ω ∂P, Tendsto (fun k => S (idx k) ω) atTop (nhds (M ω)) := by
    filter_upwards [hae_ev] with ω hω
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K₁, hK₁⟩ := hω.exists_forall_of_atTop
    have hhalf : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤
        1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp hhalf ε hε)
    refine ⟨max K₁ K₂, fun k hk => ?_⟩
    have h1 : |S (idx k) ω - M ω| ≤ (1 / 2 : ℝ) ^ k :=
      le_of_not_gt (hK₁ k (le_trans (le_max_left _ _) hk))
    have h2 : (1 / 2 : ℝ) ^ k < ε := by
      have := hK₂ k (le_trans (le_max_right _ _) hk)
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this
      exact this
    rw [Real.dist_eq]; exact lt_of_le_of_lt h1 h2
  -- Step 2: Fatou for fourth moment of M
  have hlint : ∫⁻ ω, ENNReal.ofReal ((M ω) ^ 4) ∂P ≤ ENNReal.ofReal C := by
    have hfatou : ∫⁻ ω, liminf (fun k => ENNReal.ofReal ((S (idx k) ω) ^ 4)) atTop ∂P ≤
        liminf (fun k => ∫⁻ ω, ENNReal.ofReal ((S (idx k) ω) ^ 4) ∂P) atTop :=
      lintegral_liminf_le' fun k =>
        (ENNReal.continuous_ofReal.comp (continuous_pow 4)).measurable.comp_aemeasurable
          (hSm (idx k)).aemeasurable
    have hae_eq : (fun ω => ENNReal.ofReal ((M ω) ^ 4)) =ᵐ[P]
        fun ω => liminf (fun k => ENNReal.ofReal ((S (idx k) ω) ^ 4)) atTop := by
      filter_upwards [hae_conv] with ω hω
      exact (((ENNReal.continuous_ofReal.comp (continuous_pow 4)).continuousAt.tendsto.comp
        hω).liminf_eq).symm
    have hbound : ∀ k, ∫⁻ ω, ENNReal.ofReal ((S (idx k) ω) ^ 4) ∂P ≤ ENNReal.ofReal C := by
      intro k
      rw [← ofReal_integral_eq_lintegral_ofReal (hS4 (idx k))
        (ae_of_all _ fun ω => by positivity)]
      exact ENNReal.ofReal_le_ofReal (hSb (idx k))
    calc ∫⁻ ω, ENNReal.ofReal ((M ω) ^ 4) ∂P
        = ∫⁻ ω, liminf (fun k => ENNReal.ofReal ((S (idx k) ω) ^ 4)) atTop ∂P :=
          lintegral_congr_ae hae_eq
      _ ≤ liminf (fun k => ∫⁻ ω, ENNReal.ofReal ((S (idx k) ω) ^ 4) ∂P) atTop := hfatou
      _ ≤ ENNReal.ofReal C := liminf_le_of_frequently_le' (Frequently.of_forall hbound)
  have hM4_int : Integrable (fun ω => (M ω) ^ 4) P := by
    refine ⟨(continuous_pow 4).comp_aestronglyMeasurable hMm, ?_⟩
    rw [hasFiniteIntegral_def]
    refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) (lt_of_le_of_lt hlint ENNReal.ofReal_lt_top)
    have hnn : 0 ≤ (M ω) ^ 4 := by positivity
    rw [Real.enorm_eq_ofReal hnn]
  have hM4_le : ∫ ω, (M ω) ^ 4 ∂P ≤ C := by
    have h1 : ENNReal.ofReal (∫ ω, (M ω) ^ 4 ∂P) ≤ ENNReal.ofReal C := by
      rw [ofReal_integral_eq_lintegral_ofReal hM4_int (ae_of_all _ fun ω => by positivity)]
      exact hlint
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp h1
  -- Step 3: L2 convergence via uniform L4 bound + Cauchy-Schwarz
  have hpow_int : ∀ {f : Ω → ℝ}, AEStronglyMeasurable f P →
      Integrable (fun ω => (f ω) ^ 4) P → Integrable (fun ω => (f ω) ^ 2) P := by
    intro f hfm hf4
    refine ((integrable_const (1 : ℝ)).add hf4).mono'
      ((continuous_pow 2).comp_aestronglyMeasurable hfm) (ae_of_all _ fun ω => ?_)
    change ‖(f ω) ^ 2‖ ≤ 1 + (f ω) ^ 4
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg ((f ω) ^ 2 - 1)]
  have hdiff4 : ∀ n, Integrable (fun ω => (S n ω - M ω) ^ 4) P ∧
      ∫ ω, (S n ω - M ω) ^ 4 ∂P ≤ 16 * C := by
    intro n
    have hdom : Integrable (fun ω => 8 * (S n ω) ^ 4 + 8 * (M ω) ^ 4) P :=
      ((hS4 n).const_mul 8).add (hM4_int.const_mul 8)
    have hpt : ∀ ω, (S n ω - M ω) ^ 4 ≤ 8 * (S n ω) ^ 4 + 8 * (M ω) ^ 4 := by
      intro ω
      have h1 : 0 ≤ (S n ω + M ω) ^ 4 := by positivity
      have h2 : 0 ≤ ((S n ω) ^ 2 - (M ω) ^ 2) ^ 2 := sq_nonneg _
      nlinarith [sq_nonneg (S n ω), sq_nonneg (M ω)]
    have hi : Integrable (fun ω => (S n ω - M ω) ^ 4) P :=
      hdom.mono' ((continuous_pow 4).comp_aestronglyMeasurable ((hSm n).sub hMm))
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt ω)
    refine ⟨hi, ?_⟩
    calc ∫ ω, (S n ω - M ω) ^ 4 ∂P
        ≤ ∫ ω, (8 * (S n ω) ^ 4 + 8 * (M ω) ^ 4) ∂P := integral_mono hi hdom hpt
      _ = 8 * (∫ ω, (S n ω) ^ 4 ∂P) + 8 * (∫ ω, (M ω) ^ 4 ∂P) := by
          rw [integral_add ((hS4 n).const_mul 8) (hM4_int.const_mul 8),
            integral_const_mul, integral_const_mul]
      _ ≤ 16 * C := by linarith [hSb n, hM4_le]
  have hL2 : Tendsto (fun n => ∫ ω, (S n ω - M ω) ^ 2 ∂P) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set δ : ℝ := Real.sqrt (ε / 2)
    have hδ : 0 < δ := Real.sqrt_pos.mpr (half_pos hε)
    set ηr : ℝ := (ε / (2 * (16 * C + 1))) ^ 2
    have hηr : 0 < ηr := by positivity
    obtain ⟨N, hN⟩ := hprob δ hδ (ENNReal.ofReal ηr) (ENNReal.ofReal_pos.mpr hηr)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hd4i, hd4b⟩ := hdiff4 n
    have hd2i : Integrable (fun ω => (S n ω - M ω) ^ 2) P :=
      hpow_int ((hSm n).sub hMm) hd4i
    have hnn : 0 ≤ ∫ ω, (S n ω - M ω) ^ 2 ∂P :=
      integral_nonneg fun ω => sq_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    obtain ⟨A, hA_sub, hAm, hA_eq⟩ := exists_measurable_superset P {ω | δ < |S n ω - M ω|}
    have hPA : (P A).toReal ≤ ηr := by
      have hlt : P A < ENNReal.ofReal ηr := hA_eq ▸ hN n hn
      exact (ENNReal.toReal_le_of_le_ofReal hηr.le hlt.le)
    -- Pointwise: Δ² ≤ δ² + (1/2) * (t * Δ⁴ + t⁻¹ * 1_A) with t = √ηr / √(16C+1)
    set s : ℝ := ε / (2 * (16 * C + 1))
    have hs_pos : 0 < s := by positivity
    have hηr_eq : ηr = s ^ 2 := rfl
    have hpt : ∀ ω, (S n ω - M ω) ^ 2 ≤
        δ ^ 2 + ((s / 2) * (S n ω - M ω) ^ 4 + (1 / (2 * s)) *
          A.indicator (fun _ => (1 : ℝ)) ω) := by
      intro ω
      have h4nn : 0 ≤ (S n ω - M ω) ^ 4 := by positivity
      have hind_nn : 0 ≤ A.indicator (fun _ => (1 : ℝ)) ω :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) ω
      by_cases hω : δ < |S n ω - M ω|
      · have hmem : ω ∈ A := hA_sub hω
        rw [Set.indicator_of_mem hmem]
        have hcs : (S n ω - M ω) ^ 2 ≤ (s / 2) * (S n ω - M ω) ^ 4 + 1 / (2 * s) := by
          have h1 : 0 ≤ (s * (S n ω - M ω) ^ 2 - 1) ^ 2 := sq_nonneg _
          have h2 : (S n ω - M ω) ^ 4 = ((S n ω - M ω) ^ 2) ^ 2 := by ring
          have h3 : 2 * s * (S n ω - M ω) ^ 2 ≤ s ^ 2 * (S n ω - M ω) ^ 4 + 1 := by nlinarith
          have h4 : (s / 2) * (S n ω - M ω) ^ 4 + 1 / (2 * s) =
              (s ^ 2 * (S n ω - M ω) ^ 4 + 1) / (2 * s) := by field_simp
          rw [h4, le_div_iff₀ (by positivity)]
          linarith
        nlinarith [sq_nonneg δ]
      · have hle : |S n ω - M ω| ≤ δ := le_of_not_gt hω
        have hsq : (S n ω - M ω) ^ 2 ≤ δ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
        have htail : 0 ≤ (s / 2) * (S n ω - M ω) ^ 4 +
            (1 / (2 * s)) * A.indicator (fun _ => (1 : ℝ)) ω := by positivity
        linarith
    have hind_i : Integrable (A.indicator (fun _ => (1 : ℝ))) P :=
      (integrable_const (1 : ℝ)).indicator hAm
    have hdom_i : Integrable (fun ω => δ ^ 2 +
        ((s / 2) * (S n ω - M ω) ^ 4 + (1 / (2 * s)) * A.indicator (fun _ => (1 : ℝ)) ω)) P :=
      (integrable_const _).add ((hd4i.const_mul _).add (hind_i.const_mul _))
    have hint_le : ∫ ω, (S n ω - M ω) ^ 2 ∂P ≤
        δ ^ 2 + ((s / 2) * (∫ ω, (S n ω - M ω) ^ 4 ∂P) + (1 / (2 * s)) * (P A).toReal) := by
      have h0 := integral_mono hd2i hdom_i hpt
      have h1 : ∫ ω, (δ ^ 2 + ((s / 2) * (S n ω - M ω) ^ 4 +
          (1 / (2 * s)) * A.indicator (fun _ => (1 : ℝ)) ω)) ∂P =
          δ ^ 2 + ((s / 2) * (∫ ω, (S n ω - M ω) ^ 4 ∂P) + (1 / (2 * s)) * (P A).toReal) := by
        rw [integral_add (f := fun _ : Ω => δ ^ 2)
            (g := fun ω : Ω => (s / 2) * (S n ω - M ω) ^ 4 +
              (1 / (2 * s)) * A.indicator (fun _ => (1 : ℝ)) ω)
            (integrable_const _) ((hd4i.const_mul _).add (hind_i.const_mul _)),
          integral_add (hd4i.const_mul _) (hind_i.const_mul _),
          integral_const, integral_const_mul, integral_const_mul,
          integral_indicator_const _ hAm]
        simp [Measure.real]
      linarith
    have hδ_sq : δ ^ 2 = ε / 2 := Real.sq_sqrt (half_pos hε).le
    have h1 : (s / 2) * (∫ ω, (S n ω - M ω) ^ 4 ∂P) ≤ (s / 2) * (16 * C) :=
      mul_le_mul_of_nonneg_left hd4b (by positivity)
    have h2 : (1 / (2 * s)) * (P A).toReal ≤ (1 / (2 * s)) * s ^ 2 :=
      mul_le_mul_of_nonneg_left hPA (by positivity)
    have h2' : (1 / (2 * s)) * s ^ 2 = s / 2 := by field_simp
    have hsum_s : (s / 2) * (16 * C) + s / 2 < ε / 2 := by
      have h16 : (s / 2) * (16 * C) + s / 2 = (ε / 4) * ((16 * C + 1) / (16 * C + 1)) := by
        simp only [s]; field_simp; ring
      rw [h16, div_self (by positivity), mul_one]
      linarith
    linarith
  -- Step 4: L1 convergence from L2 convergence by AM-GM
  have hL1 : Tendsto (fun n => ∫ ω, |S n ω - M ω| ∂P) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set t0 : ℝ := ε / 2
    have ht0 : 0 < t0 := half_pos hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL2 (t0 * ε) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hd4i, _⟩ := hdiff4 n
    have hd2i : Integrable (fun ω => (S n ω - M ω) ^ 2) P :=
      hpow_int ((hSm n).sub hMm) hd4i
    have hpt : ∀ ω, |S n ω - M ω| ≤ t0 / 2 + (1 / (2 * t0)) * (S n ω - M ω) ^ 2 := by
      intro ω
      have h1 : 0 ≤ (|S n ω - M ω| - t0) ^ 2 := sq_nonneg _
      have h2 : |S n ω - M ω| ^ 2 = (S n ω - M ω) ^ 2 := sq_abs _
      have h3 : t0 / 2 + (1 / (2 * t0)) * (S n ω - M ω) ^ 2 =
          (t0 ^ 2 + (S n ω - M ω) ^ 2) / (2 * t0) := by field_simp
      rw [h3, le_div_iff₀ (by positivity)]
      nlinarith
    have hd1i : Integrable (fun ω => |S n ω - M ω|) P :=
      ((integrable_const _).add (hd2i.const_mul _)).mono' ((hSm n).sub hMm).norm
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_abs]; exact hpt ω)
    have hnn : 0 ≤ ∫ ω, |S n ω - M ω| ∂P := integral_nonneg fun ω => abs_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    have hle : ∫ ω, |S n ω - M ω| ∂P ≤
        t0 / 2 + (1 / (2 * t0)) * (∫ ω, (S n ω - M ω) ^ 2 ∂P) := by
      have h0 := integral_mono hd1i
        (g := fun ω : Ω => t0 / 2 + (1 / (2 * t0)) * (S n ω - M ω) ^ 2)
        ((integrable_const _).add (hd2i.const_mul _)) hpt
      rw [integral_add (f := fun _ : Ω => t0 / 2)
          (g := fun ω : Ω => (1 / (2 * t0)) * (S n ω - M ω) ^ 2)
          (integrable_const _) (hd2i.const_mul _),
        integral_const, integral_const_mul] at h0
      simpa using h0
    have h2lt : ∫ ω, (S n ω - M ω) ^ 2 ∂P < t0 * ε := by
      have := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω => sq_nonneg _)] at this
      exact this
    have hmul : (1 / (2 * t0)) * (∫ ω, (S n ω - M ω) ^ 2 ∂P) < (1 / (2 * t0)) * (t0 * ε) :=
      mul_lt_mul_of_pos_left h2lt (by positivity)
    have hsimp : (1 / (2 * t0)) * (t0 * ε) = ε / 2 := by field_simp
    have ht0_lt : t0 / 2 < ε / 2 := by simp only [t0]; linarith
    linarith
  exact ⟨hM4_int, hM4_le, hL1, hL2⟩

/-! ## Section 3: Rational open-sup stopping time and stopped Itô increment moments -/

private def clampR (R x : ℝ) : ℝ := max (-R) (min R x)

private lemma abs_clampR_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clampR R x| ≤ R := by
  simp only [clampR, abs_le]
  refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampR_eq_self {R x : ℝ} (hx : |x| ≤ R) : clampR R x = x := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  simp only [clampR, min_eq_right h2, max_eq_right h1]

private lemma continuous_clampR (R : ℝ) : Continuous (clampR R) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- For `q ≤ u` and `M : ℝ`, `openSupBelow X q u M` expresses `sup_{r ∈ [q, u]} |X r ω| < M`
using only endpoints and rationals, so it is `F u`-measurable without right-continuity of `F`. -/
private def openSupBelow {Ω : Type u} (X : NNReal → Ω → ℝ)
    (q u : NNReal) (M : ℝ) : Set Ω :=
  ⋃ k : ℕ,
    {ω | |X q ω| ≤ M - 1 / ((k : ℝ) + 1) ∧ |X u ω| ≤ M - 1 / ((k : ℝ) + 1)} ∩
      ⋂ (c : ℚ) (_ : (q : ℝ) ≤ (c : ℝ) ∧ (c : ℝ) ≤ (u : ℝ)),
        {ω | |X (Real.toNNReal (c : ℝ)) ω| ≤ M - 1 / ((k : ℝ) + 1)}

private lemma measurableSet_openSupBelow {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {F : Filtration NNReal mΩ} {X : NNReal → Ω → ℝ} (hX : Adapted F X)
    {q u : NNReal} (hqu : q ≤ u) (M : ℝ) :
    MeasurableSet[F u] (openSupBelow X q u M) := by
  have hle : ∀ s : NNReal, s ≤ u → ∀ B : ℝ, MeasurableSet[F u] {ω | |X s ω| ≤ B} := by
    intro s hsu B
    have hm : Measurable[F u] (fun ω => |X s ω|) :=
      continuous_abs.measurable.comp ((hX s).mono (F.mono hsu) le_rfl)
    exact hm measurableSet_Iic
  refine MeasurableSet.iUnion fun k => MeasurableSet.inter ?_ ?_
  · exact (hle q hqu _).inter (hle u le_rfl _)
  · refine MeasurableSet.iInter fun c => MeasurableSet.iInter fun hc => ?_
    have hcu : Real.toNNReal (c : ℝ) ≤ u := by
      rw [Real.toNNReal_le_iff_le_coe]; exact hc.2
    exact hle (Real.toNNReal (c : ℝ)) hcu _

private lemma mem_openSupBelow_iff {Ω : Type u} {X : NNReal → Ω → ℝ} {ω : Ω}
    (hcont : Continuous fun r => X r ω) {q u : NNReal} (hqu : q ≤ u) (M : ℝ) :
    ω ∈ openSupBelow X q u M ↔ ∀ r : NNReal, q ≤ r → r ≤ u → |X r ω| < M := by
  constructor
  · intro h r hqr hru
    simp only [openSupBelow, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred,
      Set.mem_iInter] at h
    obtain ⟨k, ⟨hqk, huk⟩, hrat⟩ := h
    set B : ℝ := M - 1 / ((k : ℝ) + 1)
    have hBM : B < M := sub_lt_self M (by positivity)
    suffices hle : |X r ω| ≤ B from lt_of_le_of_lt hle hBM
    rcases eq_or_lt_of_le hqr with rfl | hqr'
    · exact hqk
    · rcases eq_or_lt_of_le hru with rfl | hru'
      · exact huk
      · by_contra hgt
        have hgt' : B < |X r ω| := lt_of_not_ge hgt
        have hcr : Continuous (fun s : ℝ => |X (Real.toNNReal s) ω|) :=
          continuous_abs.comp (hcont.comp continuous_real_toNNReal)
        have hopen : IsOpen {s : ℝ | B < |X (Real.toNNReal s) ω|} :=
          isOpen_lt continuous_const hcr
        have hrmem : (r : ℝ) ∈ {s : ℝ | B < |X (Real.toNNReal s) ω|} ∩
            Set.Ioo (q : ℝ) (u : ℝ) := by
          refine ⟨?_, NNReal.coe_lt_coe.mpr hqr', NNReal.coe_lt_coe.mpr hru'⟩
          simpa [Real.toNNReal_coe] using hgt'
        obtain ⟨c, hc_mem⟩ := Rat.denseRange_cast.exists_mem_open
          (hopen.inter isOpen_Ioo) ⟨(r : ℝ), hrmem⟩
        have hc1 : B < |X (Real.toNNReal (c : ℝ)) ω| := hc_mem.1
        have hc2 : |X (Real.toNNReal (c : ℝ)) ω| ≤ B :=
          hrat c ⟨le_of_lt hc_mem.2.1, le_of_lt hc_mem.2.2⟩
        linarith
  · intro h
    have hne : (Set.Icc q u).Nonempty := ⟨q, le_rfl, hqu⟩
    obtain ⟨r₀, hr₀, hmax⟩ :=
      isCompact_Icc.exists_isMaxOn hne (continuous_abs.comp hcont).continuousOn
    have hlt : |X r₀ ω| < M := h r₀ hr₀.1 hr₀.2
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (M - |X r₀ ω|))
    have hgap : 1 / ((k : ℝ) + 1) ≤ M - |X r₀ ω| := by
      have hpos : 0 < M - |X r₀ ω| := sub_pos.mpr hlt
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [div_le_iff₀ hkpos]
      have h1 : 1 < (k : ℝ) * (M - |X r₀ ω|) := (div_lt_iff₀ hpos).mp hk
      nlinarith
    have hbound : ∀ r ∈ Set.Icc q u, |X r ω| ≤ M - 1 / ((k : ℝ) + 1) := by
      intro r hr
      have : |X r ω| ≤ |X r₀ ω| := hmax hr
      linarith
    simp only [openSupBelow, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred, Set.mem_iInter]
    refine ⟨k, ⟨hbound q ⟨le_rfl, hqu⟩, hbound u ⟨hqu, le_rfl⟩⟩, fun c hc => ?_⟩
    refine hbound (Real.toNNReal (c : ℝ)) ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (le_trans (NNReal.coe_nonneg q) hc.1)]
      exact hc.1
    · rw [Real.toNNReal_le_iff_le_coe]; exact hc.2

private def pairAlive {Ω : Type u} (X Y : NNReal → Ω → ℝ)
    (q u : NNReal) (M : ℝ) : Set Ω :=
  openSupBelow X q u M ∩ openSupBelow Y q u M

private lemma measurableSet_pairAlive {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {F : Filtration NNReal mΩ} {X Y : NNReal → Ω → ℝ}
    (hX : Adapted F X) (hY : Adapted F Y) {q u : NNReal} (hqu : q ≤ u) (M : ℝ) :
    MeasurableSet[F u] (pairAlive X Y q u M) :=
  (measurableSet_openSupBelow hX hqu M).inter (measurableSet_openSupBelow hY hqu M)

private noncomputable def pairExit {Ω : Type u} (X Y : NNReal → Ω → ℝ)
    (q t : NNReal) (M : ℝ) (ω : Ω) : NNReal :=
  sInf ({r : NNReal | q ≤ r ∧ r ≤ t ∧ (M ≤ |X r ω| ∨ M ≤ |Y r ω|)} ∪ {t})

private lemma pairExit_mem_Icc {Ω : Type u} (X Y : NNReal → Ω → ℝ)
    {q t : NNReal} (hqt : q ≤ t) (M : ℝ) (ω : Ω) :
    pairExit X Y q t M ω ∈ Set.Icc q t := by
  set S : Set NNReal := {r : NNReal | q ≤ r ∧ r ≤ t ∧ (M ≤ |X r ω| ∨ M ≤ |Y r ω|)} ∪ {t}
  have htS : t ∈ S := Or.inr rfl
  have hlb : ∀ r ∈ S, q ≤ r := by
    rintro r (hr | rfl)
    · exact hr.1
    · exact hqt
  exact ⟨le_csInf ⟨t, htS⟩ hlb, csInf_le ⟨0, fun _ _ => zero_le⟩ htS⟩

private lemma mem_pairAlive_iff_lt_pairExit {Ω : Type u} {X Y : NNReal → Ω → ℝ} {ω : Ω}
    (hcX : Continuous fun r => X r ω) (hcY : Continuous fun r => Y r ω)
    {q u t : NNReal} (hqu : q ≤ u) (hut : u < t) (M : ℝ) :
    ω ∈ pairAlive X Y q u M ↔ u < pairExit X Y q t M ω := by
  set S : Set NNReal := {r : NNReal | q ≤ r ∧ r ≤ t ∧ (M ≤ |X r ω| ∨ M ≤ |Y r ω|)} ∪ {t}
  have hS_closed : IsClosed S := by
    refine IsClosed.union ?_ isClosed_singleton
    exact isClosed_Ici.inter (isClosed_Iic.inter
      ((isClosed_le continuous_const (continuous_abs.comp hcX)).union
        (isClosed_le continuous_const (continuous_abs.comp hcY))))
  have hS_mem : pairExit X Y q t M ω ∈ S :=
    hS_closed.csInf_mem ⟨t, Or.inr rfl⟩ ⟨0, fun _ _ => zero_le⟩
  rw [pairAlive, Set.mem_inter_iff, mem_openSupBelow_iff hcX hqu M,
    mem_openSupBelow_iff hcY hqu M]
  constructor
  · intro ⟨h1, h2⟩
    by_contra hle
    have hle' : pairExit X Y q t M ω ≤ u := le_of_not_gt hle
    rcases hS_mem with ⟨hqe, _, hMe | hMe⟩ | hte
    · linarith [h1 _ hqe hle']
    · linarith [h2 _ hqe hle']
    · rw [Set.mem_singleton_iff.mp hte] at hle'; exact not_lt_of_ge hle' hut
  · intro hlt
    refine ⟨fun r hqr hru => ?_, fun r hqr hru => ?_⟩
    · by_contra hge
      have hrS : r ∈ S := Or.inl ⟨hqr, hru.trans (le_of_lt hut), Or.inl (le_of_not_gt hge)⟩
      exact not_lt_of_ge (csInf_le ⟨0, fun _ _ => zero_le⟩ hrS) (lt_of_le_of_lt hru hlt)
    · by_contra hge
      have hrS : r ∈ S := Or.inl ⟨hqr, hru.trans (le_of_lt hut), Or.inr (le_of_not_gt hge)⟩
      exact not_lt_of_ge (csInf_le ⟨0, fun _ _ => zero_le⟩ hrS) (lt_of_le_of_lt hru hlt)

private lemma pairExit_bound_before {Ω : Type u} {X Y : NNReal → Ω → ℝ} {ω : Ω}
    (hcX : Continuous fun r => X r ω) (hcY : Continuous fun r => Y r ω)
    {q t : NNReal} (hqt : q ≤ t) (M : ℝ)
    {r : NNReal} (hqr : q ≤ r) (hr : r ≤ pairExit X Y q t M ω)
    (hpos : q < pairExit X Y q t M ω) :
    |X r ω| ≤ M ∧ |Y r ω| ≤ M := by
  have hlt_strict : ∀ s : NNReal, q ≤ s → s < pairExit X Y q t M ω →
      |X s ω| < M ∧ |Y s ω| < M := by
    intro s hqs hs
    have hst : s < t := lt_of_lt_of_le hs (pairExit_mem_Icc X Y hqt M ω).2
    have hmem := (mem_pairAlive_iff_lt_pairExit hcX hcY hqs hst M).mpr hs
    exact ⟨(mem_openSupBelow_iff hcX hqs M).mp hmem.1 s hqs le_rfl,
      (mem_openSupBelow_iff hcY hqs M).mp hmem.2 s hqs le_rfl⟩
  rcases eq_or_lt_of_le hr with rfl | hrl
  · set e := pairExit X Y q t M ω
    have hseq : ∀ n : ℕ, |X (unifPt q e (n + 1) n) ω| ≤ M ∧
        |Y (unifPt q e (n + 1) n) ω| ≤ M := by
      intro n
      have h1 : q ≤ unifPt q e (n + 1) n := by
        have h0 := unifPt_mono (le_of_lt hpos) (Nat.succ_pos n) (Nat.zero_le n) (Nat.le_succ n)
        rwa [unifPt_zero] at h0
      have h2 : unifPt q e (n + 1) n < e := by
        rw [← NNReal.coe_lt_coe, unifPt_coe (le_of_lt hpos) (Nat.succ_pos n) (Nat.le_succ n)]
        have hdiff : (0 : ℝ) < (e : ℝ) - (q : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hpos)
        have hfrac : (n : ℝ) / ((n + 1 : ℕ) : ℝ) < 1 := by
          rw [div_lt_one (by positivity)]; exact_mod_cast Nat.lt_succ_self n
        have : (n : ℝ) / ((n + 1 : ℕ) : ℝ) * ((e : ℝ) - (q : ℝ)) < 1 * ((e : ℝ) - (q : ℝ)) :=
          mul_lt_mul_of_pos_right hfrac hdiff
        linarith
      obtain ⟨a1, a2⟩ := hlt_strict _ h1 h2
      exact ⟨le_of_lt a1, le_of_lt a2⟩
    have htend : Tendsto (fun n : ℕ => unifPt q e (n + 1) n) atTop (nhds e) := by
      rw [← NNReal.tendsto_coe]
      have heq : (fun n : ℕ => (unifPt q e (n + 1) n : ℝ)) =
          fun n : ℕ => (q : ℝ) + (1 - 1 / ((n : ℝ) + 1)) * ((e : ℝ) - (q : ℝ)) := by
        ext n
        rw [unifPt_coe (le_of_lt hpos) (Nat.succ_pos n) (Nat.le_succ n)]; push_cast
        have hne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      rw [heq]
      have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : Tendsto (fun n : ℕ => (q : ℝ) + (1 - 1 / ((n : ℝ) + 1)) * ((e : ℝ) - (q : ℝ)))
          atTop (nhds ((q : ℝ) + (1 - 0) * ((e : ℝ) - (q : ℝ)))) :=
        tendsto_const_nhds.add ((tendsto_const_nhds.sub h0).mul tendsto_const_nhds)
      simpa using h1
    exact ⟨le_of_tendsto ((continuous_abs.comp hcX).continuousAt.tendsto.comp htend)
        (Eventually.of_forall fun n => (hseq n).1),
      le_of_tendsto ((continuous_abs.comp hcY).continuousAt.tendsto.comp htend)
        (Eventually.of_forall fun n => (hseq n).2)⟩
  · exact ⟨le_of_lt (hlt_strict r hqr hrl).1, le_of_lt (hlt_strict r hqr hrl).2⟩

private lemma aemeasurable_pairExit {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {F : Filtration NNReal mΩ} {P : Measure Ω}
    {X Y : NNReal → Ω → ℝ} (hX : Adapted F X) (hY : Adapted F Y)
    (hcX : ∀ᵐ ω ∂P, Continuous fun r => X r ω)
    (hcY : ∀ᵐ ω ∂P, Continuous fun r => Y r ω)
    {q t : NNReal} (hqt : q ≤ t) (M : ℝ) :
    AEMeasurable (pairExit X Y q t M) P := by
  have hnull : P {ω | ¬ ((Continuous fun r => X r ω) ∧ (Continuous fun r => Y r ω))} = 0 :=
    mem_ae_iff.mp (hcX.and hcY)
  obtain ⟨N₀, hN₀_sub, hN₀m, hN₀_zero⟩ := exists_measurable_superset_of_null hnull
  let τ' : Ω → NNReal := fun ω => if ω ∈ N₀ then q else pairExit X Y q t M ω
  have hmeas : Measurable τ' := by
    suffices hIoi : ∀ a : NNReal, MeasurableSet {ω | a < τ' ω} by
      exact measurable_of_Ioi hIoi
    intro a
    by_cases haq : a < q
    · have : {ω | a < τ' ω} = Set.univ := by
        ext ω; simp only [Set.mem_ofPred, Set.mem_univ, iff_true, τ']
        split_ifs
        · exact haq
        · exact lt_of_lt_of_le haq (pairExit_mem_Icc X Y hqt M ω).1
      rw [this]; exact MeasurableSet.univ
    · have hqa : q ≤ a := le_of_not_gt haq
      by_cases hat : a < t
      · have : {ω | a < τ' ω} = N₀ᶜ ∩ pairAlive X Y q a M := by
          ext ω; simp only [Set.mem_ofPred, Set.mem_inter_iff, Set.mem_compl_iff, τ']
          by_cases hω : ω ∈ N₀
          · simp [hω, not_lt_of_ge hqa]
          · have hc : (Continuous fun r => X r ω) ∧ (Continuous fun r => Y r ω) := by
              by_contra hnc; exact hω (hN₀_sub hnc)
            simp [hω, mem_pairAlive_iff_lt_pairExit hc.1 hc.2 hqa hat M]
        rw [this]
        exact hN₀m.compl.inter (F.le a _ (measurableSet_pairAlive hX hY hqa M))
      · have hta : t ≤ a := le_of_not_gt hat
        have : {ω | a < τ' ω} = ∅ := by
          ext ω; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_lt, τ']
          split_ifs
          · exact hqt.trans hta
          · exact (pairExit_mem_Icc X Y hqt M ω).2.trans hta
        rw [this]; exact MeasurableSet.empty
  refine ⟨τ', hmeas, ?_⟩
  filter_upwards [compl_mem_ae_iff.mpr hN₀_zero] with ω hω
  have hn : ω ∉ N₀ := hω
  simp [τ', hn]

private lemma weighted_l1_l2_tendsto {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℝ} {M ξ : Ω → ℝ}
    {C Cξ : ℝ} (hC : 0 ≤ C) (hCξ : 0 ≤ Cξ)
    (hSm : ∀ m, AEStronglyMeasurable (S m) P) (hMm : AEStronglyMeasurable M P)
    (hS4 : ∀ m, Integrable (fun ω => (S m ω) ^ 4) P)
    (hSb : ∀ m, ∫ ω, (S m ω) ^ 4 ∂P ≤ C)
    (hM4 : Integrable (fun ω => (M ω) ^ 4) P) (hMb : ∫ ω, (M ω) ^ 4 ∂P ≤ C)
    (hξa : AEStronglyMeasurable ξ P) (hξb : ∀ ω, |ξ ω| ≤ Cξ)
    (hL1 : Tendsto (fun m => ∫ ω, |S m ω - M ω| ∂P) atTop (nhds 0))
    (hL2 : Tendsto (fun m => ∫ ω, (S m ω - M ω) ^ 2 ∂P) atTop (nhds 0)) :
    Tendsto (fun m => ∫ ω, ξ ω * S m ω ∂P) atTop (nhds (∫ ω, ξ ω * M ω ∂P)) ∧
    Tendsto (fun m => ∫ ω, ξ ω * (S m ω) ^ 2 ∂P) atTop (nhds (∫ ω, ξ ω * (M ω) ^ 2 ∂P)) := by
  let _ := hC
  have hp2 : ∀ {f : Ω → ℝ}, AEStronglyMeasurable f P →
      Integrable (fun ω => (f ω) ^ 4) P → Integrable (fun ω => (f ω) ^ 2) P := by
    intro f hfm hf4; exact
    ((integrable_const (1 : ℝ)).add hf4).mono' ((continuous_pow 2).comp_aestronglyMeasurable hfm)
      (ae_of_all _ fun ω => by
        change ‖(f ω) ^ 2‖ ≤ 1 + (f ω) ^ 4
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg ((f ω) ^ 2 - 1)])
  have hp1 : ∀ {f : Ω → ℝ}, AEStronglyMeasurable f P →
      Integrable (fun ω => (f ω) ^ 2) P → Integrable f P := by
    intro f hfm hf2; exact
    ((integrable_const (1 : ℝ)).add hf2).mono' hfm (ae_of_all _ fun ω => by
      change |f ω| ≤ 1 + (f ω) ^ 2; nlinarith [sq_nonneg (|f ω| - 1), sq_abs (f ω)])
  have hbξ : ∀ {f : Ω → ℝ}, Integrable f P → Integrable (fun ω => ξ ω * f ω) P := by
    intro f hfi; exact
    (hfi.norm.const_mul Cξ).mono' (hξa.mul hfi.aestronglyMeasurable) (ae_of_all _ fun ω => by
      change |ξ ω * f ω| ≤ Cξ * |f ω|
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hξb ω) (abs_nonneg _))
  constructor
  · rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hL1 (ε / (Cξ + 1)) (by positivity)
    refine ⟨K, fun m hm => ?_⟩
    have iS := hp1 (hSm m) (hp2 (hSm m) (hS4 m))
    have iM := hp1 hMm (hp2 hMm hM4)
    rw [Real.dist_eq, ← integral_sub (hbξ iS) (hbξ iM)]
    have h1 : |∫ ω, (ξ ω * S m ω - ξ ω * M ω) ∂P| ≤ ∫ ω, |ξ ω * S m ω - ξ ω * M ω| ∂P := by
      simpa [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := P) (fun ω => ξ ω * S m ω - ξ ω * M ω)
    have h2 : ∫ ω, |ξ ω * S m ω - ξ ω * M ω| ∂P ≤ Cξ * ∫ ω, |S m ω - M ω| ∂P := by
      rw [← integral_const_mul]
      exact integral_mono ((hbξ iS).sub (hbξ iM)).norm ((iS.sub iM).norm.const_mul Cξ) fun ω => by
        change |ξ ω * S m ω - ξ ω * M ω| ≤ Cξ * |S m ω - M ω|
        rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_right (hξb ω) (abs_nonneg _)
    have h3 : ∫ ω, |S m ω - M ω| ∂P < ε / (Cξ + 1) := by
      have := hK m hm
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at this
    have h4 : Cξ * (∫ ω, |S m ω - M ω| ∂P) ≤ Cξ * (ε / (Cξ + 1)) :=
      mul_le_mul_of_nonneg_left h3.le hCξ
    have h5 : Cξ * (ε / (Cξ + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; linarith
    linarith
  · set Bsum : ℝ := 2 * (1 + C)
    rw [Metric.tendsto_atTop]; intro ε hε
    set α : ℝ := ε / ((Cξ + 1) * (Bsum + 1))
    have hα : 0 < α := by positivity
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hL2 (α ^ 2) (sq_pos_of_pos hα)
    refine ⟨K, fun m hm => ?_⟩
    have iS2 := hp2 (hSm m) (hS4 m)
    have iM2 := hp2 hMm hM4
    have iD2 : Integrable (fun ω => (S m ω - M ω) ^ 2) P :=
      ((iS2.const_mul 2).add (iM2.const_mul 2)).mono'
        ((continuous_pow 2).comp_aestronglyMeasurable ((hSm m).sub hMm)) (ae_of_all _ fun ω => by
          change |(S m ω - M ω) ^ 2| ≤ 2 * (S m ω) ^ 2 + 2 * (M ω) ^ 2
          rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg (S m ω + M ω)])
    have iP2 : Integrable (fun ω => (S m ω + M ω) ^ 2) P :=
      ((iS2.const_mul 2).add (iM2.const_mul 2)).mono'
        ((continuous_pow 2).comp_aestronglyMeasurable ((hSm m).add hMm)) (ae_of_all _ fun ω => by
          change |(S m ω + M ω) ^ 2| ≤ 2 * (S m ω) ^ 2 + 2 * (M ω) ^ 2
          rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg (S m ω - M ω)])
    have hS2b : ∫ ω, (S m ω) ^ 2 ∂P ≤ 1 + C := by
      have h0 := integral_mono iS2 (g := fun ω => 1 + (S m ω) ^ 4)
        ((integrable_const 1).add (hS4 m)) fun ω => by nlinarith [sq_nonneg ((S m ω) ^ 2 - 1)]
      rw [integral_add (f := fun _ : Ω => (1 : ℝ)) (integrable_const 1) (hS4 m),
        integral_const] at h0
      simp only [probReal_univ, one_smul] at h0; linarith [hSb m]
    have hM2b : ∫ ω, (M ω) ^ 2 ∂P ≤ 1 + C := by
      have h0 := integral_mono iM2 (g := fun ω => 1 + (M ω) ^ 4)
        ((integrable_const 1).add hM4) fun ω => by nlinarith [sq_nonneg ((M ω) ^ 2 - 1)]
      rw [integral_add (f := fun _ : Ω => (1 : ℝ)) (integrable_const 1) hM4,
        integral_const] at h0
      simp only [probReal_univ, one_smul] at h0; linarith [hMb]
    have hP2b : ∫ ω, (S m ω + M ω) ^ 2 ∂P ≤ 2 * Bsum := by
      have h0 := integral_mono iP2 (g := fun ω => 2 * (S m ω) ^ 2 + 2 * (M ω) ^ 2)
        ((iS2.const_mul 2).add (iM2.const_mul 2)) fun ω => by nlinarith [sq_nonneg (S m ω - M ω)]
      rw [integral_add (iS2.const_mul 2) (iM2.const_mul 2),
        integral_const_mul, integral_const_mul] at h0
      simp only [Bsum]; linarith
    have hD2b : ∫ ω, (S m ω - M ω) ^ 2 ∂P < α ^ 2 := by
      have := hK m hm
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at this
    rw [Real.dist_eq, ← integral_sub (hbξ iS2) (hbξ iM2)]
    have h1 : |∫ ω, (ξ ω * (S m ω) ^ 2 - ξ ω * (M ω) ^ 2) ∂P| ≤
        ∫ ω, |ξ ω * (S m ω) ^ 2 - ξ ω * (M ω) ^ 2| ∂P := by
      simpa [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := P) (fun ω => ξ ω * (S m ω) ^ 2 - ξ ω * (M ω) ^ 2)
    have h2 : ∫ ω, |ξ ω * (S m ω) ^ 2 - ξ ω * (M ω) ^ 2| ∂P ≤
        Cξ * ((1 / (2 * α)) * (∫ ω, (S m ω - M ω) ^ 2 ∂P) +
          (α / 2) * (∫ ω, (S m ω + M ω) ^ 2 ∂P)) := by
      have hi_abs : Integrable (fun ω => |ξ ω * (S m ω) ^ 2 - ξ ω * (M ω) ^ 2|) P :=
        ((hbξ iS2).sub (hbξ iM2)).norm.congr (ae_of_all _ fun _ => rfl)
      have hpt_w : ∀ ω, |ξ ω * (S m ω) ^ 2 - ξ ω * (M ω) ^ 2| ≤
          Cξ * ((1 / (2 * α)) * (S m ω - M ω) ^ 2 + (α / 2) * (S m ω + M ω) ^ 2) := by
        intro ω
        have hf : ξ ω * (S m ω) ^ 2 - ξ ω * (M ω) ^ 2 =
            ξ ω * ((S m ω - M ω) * (S m ω + M ω)) := by ring
        rw [hf, abs_mul, abs_mul]
        refine mul_le_mul (hξb ω) ?_ (by positivity) hCξ
        have hrw : (1 / (2 * α)) * (S m ω - M ω) ^ 2 + (α / 2) * (S m ω + M ω) ^ 2 =
            ((S m ω - M ω) ^ 2 + α ^ 2 * (S m ω + M ω) ^ 2) / (2 * α) := by field_simp
        rw [hrw, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (|S m ω - M ω| - α * |S m ω + M ω|),
          sq_abs (S m ω - M ω), sq_abs (S m ω + M ω)]
      have hdom_w : Integrable (fun ω =>
          Cξ * ((1 / (2 * α)) * (S m ω - M ω) ^ 2 + (α / 2) * (S m ω + M ω) ^ 2)) P :=
        (((iD2.const_mul (1 / (2 * α))).add (iP2.const_mul (α / 2))).const_mul Cξ)
      have h0 := integral_mono hi_abs hdom_w hpt_w
      rw [integral_const_mul,
        integral_add (f := fun ω => (1 / (2 * α)) * (S m ω - M ω) ^ 2)
          (g := fun ω => (α / 2) * (S m ω + M ω) ^ 2)
          (iD2.const_mul _) (iP2.const_mul _),
        integral_const_mul, integral_const_mul] at h0
      exact h0
    have h3 : (1 / (2 * α)) * (∫ ω, (S m ω - M ω) ^ 2 ∂P) +
        (α / 2) * (∫ ω, (S m ω + M ω) ^ 2 ∂P) ≤ α * (Bsum + 1 / 2) := by
      have t1 := mul_le_mul_of_nonneg_left hD2b.le (by positivity : 0 ≤ 1 / (2 * α))
      have t1' : (1 / (2 * α)) * α ^ 2 = α / 2 := by field_simp
      have t2 := mul_le_mul_of_nonneg_left hP2b (by positivity : 0 ≤ α / 2)
      linarith
    have h4 : Cξ * (α * (Bsum + 1 / 2)) < ε := by
      have he : Cξ * (α * (Bsum + 1 / 2)) =
          ε * (Cξ * (Bsum + 1 / 2)) / ((Cξ + 1) * (Bsum + 1)) := by dsimp only [α]; ring
      rw [he, div_lt_iff₀ (by positivity)]
      have hp : Cξ * (Bsum + 1 / 2) < (Cξ + 1) * (Bsum + 1) := by
        have : 0 < Bsum := by positivity
        nlinarith
      nlinarith
    exact lt_of_le_of_lt (h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hCξ))) h4

private lemma stopped_ito_moments_of_prob {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {F : Filtration NNReal mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {σ I X Y : NNReal → Ω → ℝ}
    {q a b t : NNReal} (hqa : q ≤ a) (hab : a ≤ b) (hab_lt : a < b) (hbt : b ≤ t)
    {M R : ℝ} (hR : 0 ≤ R)
    (hσR : ∀ ω, (Continuous fun r => X r ω) → (Continuous fun r => Y r ω) →
      ∀ r : NNReal, q ≤ r → r ≤ t → |X r ω| ≤ M → |Y r ω| ≤ M → |σ r ω| ≤ R)
    (hX : Adapted F X) (hXc : ∀ᵐ ω ∂P, Continuous fun r => X r ω)
    (hY : Adapted F Y) (hYc : ∀ᵐ ω ∂P, Continuous fun r => Y r ω)
    (hσ : Adapted F σ) (hσc : ∀ᵐ ω ∂P, Continuous fun r => σ r ω)
    {ξ : Ω → ℝ} (hξm : StronglyMeasurable[F a] ξ) {Cξ : ℝ} (hCξ : 0 ≤ Cξ)
    (hξb : ∀ ω, |ξ ω| ≤ Cξ)
    (hΔI_aem : AEStronglyMeasurable
      (fun ω => I (min b (pairExit X Y q t M ω)) ω - I (min a (pairExit X Y q t M ω)) ω) P)
    {Sm : ℕ → Ω → ℝ}
    (hSm_aem : ∀ m, AEStronglyMeasurable (Sm m) P)
    (hSm_4 : ∀ m, Integrable (fun ω => (Sm m ω) ^ 4) P)
    (hSm_mom : ∀ m,
      let um (j : Fin (2 ^ m + 1)) : NNReal := dyadicPt a b m j.1
      let gm (j : Fin (2 ^ m)) (ω : Ω) : ℝ :=
        (pairAlive X Y q (um j.castSucc) M).indicator
          (fun ω' => clampR R (σ (um j.castSucc) ω')) ω
      (∫ ω, ξ ω * Sm m ω ∂P = 0) ∧
      (∫ ω, ξ ω * (Sm m ω) ^ 2 ∂P =
        ∫ ω, ξ ω * (∑ j : Fin (2 ^ m),
          ((um j.succ - um j.castSucc : NNReal) : ℝ) * (gm j ω) ^ 2) ∂P) ∧
      (∫ ω, (Sm m ω) ^ 4 ∂P ≤ 3 * R ^ 4 * ((b : ℝ) - (a : ℝ)) ^ 2))
    (hprob : TendstoInProb P Sm
      (fun ω => I (min b (pairExit X Y q t M ω)) ω - I (min a (pairExit X Y q t M ω)) ω)) :
    let τ : Ω → NNReal := pairExit X Y q t M
    let ΔI : Ω → ℝ := fun ω => I (min b (τ ω)) ω - I (min a (τ ω)) ω
    AEStronglyMeasurable ΔI P ∧
    Integrable (fun ω => (ΔI ω) ^ 4) P ∧
    (∫ ω, (ΔI ω) ^ 4 ∂P ≤ 3 * R ^ 4 * ((b : ℝ) - (a : ℝ)) ^ 2) ∧
    (∫ ω, ξ ω * ΔI ω ∂P = 0) ∧
    (∫ ω, ξ ω * (ΔI ω) ^ 2 ∂P =
      ∫ ω, ξ ω * (∫ r in ((min a (τ ω) : NNReal) : ℝ)..((min b (τ ω) : NNReal) : ℝ),
        (σ (Real.toNNReal r) ω) ^ 2) ∂P) := by
  let τ : Ω → NNReal := pairExit X Y q t M
  let ΔI : Ω → ℝ := fun ω => I (min b (τ ω)) ω - I (min a (τ ω)) ω
  let um (m : ℕ) (j : Fin (2 ^ m + 1)) : NNReal := dyadicPt a b m j.1
  let gm (m : ℕ) (j : Fin (2 ^ m)) (ω : Ω) : ℝ :=
    (pairAlive X Y q (um m j.castSucc) M).indicator
      (fun ω' => clampR R (σ (um m j.castSucc) ω')) ω
  have hum_mono : ∀ m, Monotone (um m) := fun m _ j hij =>
    dyadicPt_mono hab m hij (Nat.le_of_lt_succ j.2)
  have hum_0 : ∀ m, um m 0 = a := fun m => dyadicPt_zero a b m
  have hgm_sm : ∀ m (j : Fin (2 ^ m)), StronglyMeasurable[F (um m j.castSucc)] (gm m j) := by
    intro m j
    have hqu : q ≤ um m j.castSucc := hqa.trans (dyadicPt_ge_left hab m (le_of_lt j.2))
    exact ((continuous_clampR R).comp_stronglyMeasurable
      (hσ (um m j.castSucc)).stronglyMeasurable).indicator (measurableSet_pairAlive hX hY hqu M)
  have hgm_b : ∀ m (j : Fin (2 ^ m)) ω, |gm m j ω| ≤ R := by
    intro m j ω; dsimp only [gm]
    by_cases hω : ω ∈ pairAlive X Y q (um m j.castSucc) M
    · rw [Set.indicator_of_mem hω]; exact abs_clampR_le hR _
    · rw [Set.indicator_of_notMem hω, abs_zero]; exact hR
  have halive_anti : ∀ ω, (Continuous fun r => X r ω) → (Continuous fun r => Y r ω) →
      ∀ {s₁ s₂ : NNReal}, q ≤ s₁ → s₁ ≤ s₂ →
        ω ∈ pairAlive X Y q s₂ M → ω ∈ pairAlive X Y q s₁ M := by
    intro ω hcX hcY s₁ s₂ hqs₁ hs₁₂ hmem
    rw [pairAlive, Set.mem_inter_iff, mem_openSupBelow_iff hcX (hqs₁.trans hs₁₂) M,
      mem_openSupBelow_iff hcY (hqs₁.trans hs₁₂) M] at hmem
    rw [pairAlive, Set.mem_inter_iff, mem_openSupBelow_iff hcX hqs₁ M,
      mem_openSupBelow_iff hcY hqs₁ M]
    exact ⟨fun r h1 h2 => hmem.1 r h1 (h2.trans hs₁₂),
      fun r h1 h2 => hmem.2 r h1 (h2.trans hs₁₂)⟩
  let τm (m : ℕ) (ω : Ω) : NNReal :=
    a + Real.toNNReal (((Finset.univ.filter
      (fun j : Fin (2 ^ m) => ω ∈ pairAlive X Y q (um m j.castSucc) M)).card : ℝ) /
      (2 ^ m : ℝ) * ((b : ℝ) - (a : ℝ)))
  have hτm_spec : ∀ m ω, (Continuous fun r => X r ω) → (Continuous fun r => Y r ω) →
      ∃ r ≤ 2 ^ m,
        τm m ω = dyadicPt a b m r ∧
        (∀ j : Fin (2 ^ m), ω ∈ pairAlive X Y q (um m j.castSucc) M ↔ j.1 < r) ∧
        min b (τ ω) ≤ τm m ω ∧
        (a < τ ω →
          (τm m ω : ℝ) ≤ ((min b (τ ω) : NNReal) : ℝ) + ((b : ℝ) - (a : ℝ)) / (2 ^ m : ℝ)) := by
    intro m ω hcX hcY
    let S := Finset.univ.filter (fun j : Fin (2 ^ m) => ω ∈ pairAlive X Y q (um m j.castSucc) M)
    let r : ℕ := S.card
    have hr_le : r ≤ 2 ^ m := (Finset.card_le_univ S).trans (by simp)
    have hdown : ∀ (i j : Fin (2 ^ m)), i.1 ≤ j.1 → j ∈ S → i ∈ S := fun i j hij hj => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact halive_anti ω hcX hcY (hqa.trans (dyadicPt_ge_left hab m (le_of_lt i.2)))
        (hum_mono m (Fin.mk_le_mk.mpr hij)) hj
    have hiff : ∀ j : Fin (2 ^ m), ω ∈ pairAlive X Y q (um m j.castSucc) M ↔ j.1 < r := by
      have hS_eq : S = Finset.univ.filter (fun j : Fin (2 ^ m) => j.1 < r) := by
        by_cases hne : S.Nonempty
        · obtain ⟨jmax, hjmax, hmax⟩ := S.exists_max_image Fin.val hne
          have hset : S = Finset.univ.filter (fun j : Fin (2 ^ m) => j.1 ≤ jmax.1) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun hj => hmax j hj, fun hle => hdown j jmax hle hjmax⟩
          have hcard : r = jmax.1 + 1 := by
            change S.card = jmax.1 + 1; rw [hset]
            have hbij : (Finset.univ.filter (fun j : Fin (2 ^ m) => j.1 ≤ jmax.1)).card =
                (Finset.range (jmax.1 + 1)).card :=
              Finset.card_bij (fun j _ => j.1)
                (fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
                (fun _ _ _ _ h => Fin.ext h)
                (fun k hk => ⟨⟨k,
                  lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) jmax.2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩, rfl⟩)
            rw [hbij, Finset.card_range]
          rw [hset, hcard]; ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff]
        · have he := Finset.not_nonempty_iff_eq_empty.mp hne
          have hr0 : r = 0 := by change S.card = 0; simp [he]
          rw [he, hr0]; ext j; simp
      intro j; have : j ∈ S ↔ j.1 < r := by rw [hS_eq]; simp
      simpa [S] using this
    have hτm_eq : τm m ω = dyadicPt a b m r := by
      apply NNReal.eq
      have hnn : 0 ≤ (r : ℝ) / (2 ^ m : ℝ) * ((b : ℝ) - (a : ℝ)) :=
        mul_nonneg (div_nonneg (Nat.cast_nonneg r) (by positivity))
          (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))
      dsimp only [τm]; rw [NNReal.coe_add, Real.coe_toNNReal _ hnn, dyadicPt_coe hab m hr_le]
    have hge : min b (τ ω) ≤ dyadicPt a b m r := by
      by_cases hrm : r = 2 ^ m
      · rw [hrm, dyadicPt_last hab m]; exact min_le_left _ _
      · have hr_lt : r < 2 ^ m := lt_of_le_of_ne hr_le hrm
        let jr : Fin (2 ^ m) := ⟨r, hr_lt⟩
        have hnot : ω ∉ pairAlive X Y q (um m jr.castSucc) M := by rw [hiff jr]; exact lt_irrefl r
        have hlt_t : um m jr.castSucc < t := lt_of_lt_of_le (by
          rw [← NNReal.coe_lt_coe]; change (dyadicPt a b m r : ℝ) < (b : ℝ)
          rw [dyadicPt_coe hab m hr_le]
          have hfr : (r : ℝ) / (2 ^ m : ℝ) < 1 :=
            (div_lt_one (by positivity)).mpr (by exact_mod_cast hr_lt)
          nlinarith [sub_pos.mpr (NNReal.coe_lt_coe.mpr hab_lt)]) hbt
        exact (min_le_right b (τ ω)).trans (le_of_not_gt fun hgt => hnot
          ((mem_pairAlive_iff_lt_pairExit hcX hcY (hqa.trans (dyadicPt_ge_left hab m hr_le))
            hlt_t M).mpr hgt))
    have hle_s : a < τ ω → (dyadicPt a b m r : ℝ) ≤
        ((min b (τ ω) : NNReal) : ℝ) + ((b : ℝ) - (a : ℝ)) / (2 ^ m : ℝ) := by
      intro ha_lt; cases hr0 : r with
      | zero =>
        rw [dyadicPt_zero]
        linarith [NNReal.coe_le_coe.mpr (le_min hab ha_lt.le),
          div_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)) (by positivity : (0 : ℝ) ≤
            2 ^ m)]
      | succ k =>
        have hk_lt : k < 2 ^ m := by omega
        let jk : Fin (2 ^ m) := ⟨k, hk_lt⟩
        have hmem : ω ∈ pairAlive X Y q (um m jk.castSucc) M := (hiff jk).mpr (by simp [jk, hr0])
        have hlt_t : um m jk.castSucc < t := lt_of_lt_of_le (by
          rw [← NNReal.coe_lt_coe]; change (dyadicPt a b m k : ℝ) < (b : ℝ)
          rw [dyadicPt_coe hab m hk_lt.le]
          have hfr : (k : ℝ) / (2 ^ m : ℝ) < 1 :=
            (div_lt_one (by positivity)).mpr (by exact_mod_cast hk_lt)
          nlinarith [sub_pos.mpr (NNReal.coe_lt_coe.mpr hab_lt)]) hbt
        have hk_τ := (mem_pairAlive_iff_lt_pairExit hcX hcY
          (hqa.trans (dyadicPt_ge_left hab m hk_lt.le)) hlt_t M).mp hmem
        have hk_min : (dyadicPt a b m k : ℝ) ≤ ((min b (τ ω) : NNReal) : ℝ) :=
          NNReal.coe_le_coe.mpr (le_min (dyadicPt_le_right hab m hk_lt.le) hk_τ.le)
        have hst := dyadicPt_step hab m hk_lt
        rw [NNReal.coe_sub (dyadicPt_mono hab m (Nat.le_succ k) hk_lt)] at hst
        linarith
    exact ⟨r, hr_le, hτm_eq, hiff, hτm_eq ▸ hge, hτm_eq ▸ hle_s⟩
  obtain ⟨hΔ4i, hΔ4b, hL1, hL2⟩ := l4_and_l1_l2_of_tendstoInProb
    (by positivity : 0 ≤ 3 * R ^ 4 * ((b : ℝ) - (a : ℝ)) ^ 2)
    hSm_aem hΔI_aem hSm_4 (fun m => (hSm_mom m).2.2) hprob
  have hξ_aem : AEStronglyMeasurable ξ P := (hξm.mono (F.le a)).aestronglyMeasurable
  obtain ⟨ht1, hlhs⟩ := weighted_l1_l2_tendsto
    (by positivity : 0 ≤ 3 * R ^ 4 * ((b : ℝ) - (a : ℝ)) ^ 2) hCξ
    hSm_aem hΔI_aem hSm_4 (fun m => (hSm_mom m).2.2) hΔ4i hΔ4b hξ_aem hξb hL1 hL2
  have hm1_lim : ∫ ω, ξ ω * ΔI ω ∂P = 0 :=
    tendsto_nhds_unique ht1 (by simp_rw [(hSm_mom _).1]; exact tendsto_const_nhds)
  have hm2_lim : ∫ ω, ξ ω * (ΔI ω) ^ 2 ∂P =
      ∫ ω, ξ ω * (∫ r in ((min a (τ ω) : NNReal) : ℝ)..((min b (τ ω) : NNReal) : ℝ),
        (σ (Real.toNNReal r) ω) ^ 2) ∂P := by
    -- RHS: Riemann sums ∑_j Δu_j (gm m j ω)^2 → ∫_{min a τ}^{min b τ} σ^2 pointwise on Ωg,
    -- bounded by R^2*(b-a)
    let Qm (m : ℕ) (ω : Ω) : ℝ :=
      ∑ j : Fin (2 ^ m), ((um m j.succ - um m j.castSucc : NNReal) : ℝ) * (gm m j ω) ^ 2
    have hrhs : Tendsto (fun m => ∫ ω, ξ ω * Qm m ω ∂P) atTop
        (nhds (∫ ω, ξ ω * (∫ r in ((min a (τ ω) : NNReal) : ℝ)..((min b (τ ω) : NNReal) : ℝ),
          (σ (Real.toNNReal r) ω) ^ 2) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun _ => Cξ * (R ^ 2 * ((b : ℝ) - (a : ℝ))))
        (fun m => hξ_aem.mul (Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
          aestronglyMeasurable_const.mul
            (((hgm_sm m j).mono (F.le _)).pow 2).aestronglyMeasurable))
        (integrable_const _)
        (fun m => ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_mul]
          have hQm_nn : 0 ≤ Qm m ω := Finset.sum_nonneg fun j _ =>
            mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)
          have hQm_le : Qm m ω ≤ R ^ 2 * ((b : ℝ) - (a : ℝ)) := by
            calc Qm m ω ≤ ∑ _j : Fin (2 ^ m),
                  (((b : ℝ) - (a : ℝ)) / (2 ^ m : ℝ)) * R ^ 2 := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  rw [show ((um m j.succ - um m j.castSucc : NNReal) : ℝ) =
                    ((b : ℝ) - (a : ℝ)) / (2 ^ m : ℝ) from dyadicPt_step hab m j.2]
                  exact mul_le_mul_of_nonneg_left
                    (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hgm_b m j ω) 2)
                    (div_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)) (by positivity))
              _ = R ^ 2 * ((b : ℝ) - (a : ℝ)) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                    Nat.cast_pow, Nat.cast_ofNat]
                  have hne : (2 : ℝ) ^ m ≠ 0 := by positivity
                  field_simp
          rw [abs_of_nonneg hQm_nn]
          exact mul_le_mul (hξb ω) hQm_le hQm_nn hCξ)
        ?_
      filter_upwards [hXc, hYc, hσc] with ω hcX hcY hcσ
      refine tendsto_const_nhds.mul ?_
      by_cases hle : τ ω ≤ a
      · have h1 : min a (τ ω) = τ ω := min_eq_right hle
        have h2 : min b (τ ω) = τ ω := min_eq_right (hle.trans hab)
        rw [h1, h2, intervalIntegral.integral_same]
        refine tendsto_const_nhds.congr fun m => (Finset.sum_eq_zero fun j _ => ?_).symm
        have hnot : ω ∉ pairAlive X Y q (um m j.castSucc) M := by
          intro hmem
          have hja : a ≤ um m j.castSucc := by rw [← hum_0 m]; exact hum_mono m (Fin.zero_le _)
          have hmem_a := halive_anti ω hcX hcY hqa hja hmem
          have hlt := (mem_pairAlive_iff_lt_pairExit hcX hcY hqa (lt_of_lt_of_le hab_lt hbt) M).mp
            hmem_a
          exact not_lt_of_ge hle hlt
        simp [gm, Set.indicator_of_notMem hnot]
      · have hgt : a < τ ω := lt_of_not_ge hle
        have hma : min a (τ ω) = a := min_eq_left hgt.le
        rw [hma]
        set c := min b (τ ω)
        have hac : a ≤ c := le_min hab hgt.le
        have hcσ2 : Continuous (fun s : ℝ => (σ (Real.toNNReal s) ω) ^ 2) :=
          (hcσ.comp continuous_real_toNNReal).pow 2
        have huc : UniformContinuousOn (fun s : ℝ => (σ (Real.toNNReal s) ω) ^ 2)
            (Set.Icc (a : ℝ) (b : ℝ)) :=
          isCompact_Icc.uniformContinuousOn_of_continuous hcσ2.continuousOn
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hba_pos : 0 < (b : ℝ) - (a : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hab_lt)
        obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc
          (ε / (2 * ((b : ℝ) - (a : ℝ)))) (by positivity)
        have h0 : Tendsto (fun m : ℕ => ((b : ℝ) - (a : ℝ)) * (1 / 2 : ℝ) ^ m) atTop (nhds 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤
            1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ((b : ℝ) - (a : ℝ))
        obtain ⟨smax, _, hsmax⟩ := isCompact_Icc.exists_isMaxOn
          ⟨(a : ℝ), le_rfl, NNReal.coe_le_coe.mpr hab⟩ hcσ2.continuousOn
        set Mσ : ℝ := (σ (Real.toNNReal smax) ω) ^ 2
        have hMσ_nn : 0 ≤ Mσ := sq_nonneg _
        set γ := min δ (ε / (2 * (Mσ + 1)))
        obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp h0 γ (lt_min hδ (by positivity))
        refine ⟨K, fun m hm => ?_⟩
        have hstep_lt : ((b : ℝ) - (a : ℝ)) / (2 ^ m : ℝ) < γ := by
          have := hK m hm
          have hba_nn : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
          have heq : ((b : ℝ) - (a : ℝ)) / (2 ^ m : ℝ) = ((b : ℝ) - (a : ℝ)) *
            (1 / 2 : ℝ) ^ m := by
            rw [one_div, inv_pow, div_eq_mul_inv]
          linarith
        obtain ⟨r, hr_le, hτm_r, hiff, hge_c, hle_c⟩ := hτm_spec m ω hcX hcY
        set d_r : ℝ := (dyadicPt a b m r : ℝ)
        have hQm_int : Qm m ω = ∑ j ∈ Finset.range r,
            ∫ s in (dyadicPt a b m j : ℝ)..(dyadicPt a b m (j + 1) : ℝ),
              (σ (dyadicPt a b m j) ω) ^ 2 := by
          simp only [Qm]
          have hterm : ∀ j : Fin (2 ^ m),
              ((um m j.succ - um m j.castSucc : NNReal) : ℝ) * (gm m j ω) ^ 2 =
              if j.1 < r then
                ∫ s in (dyadicPt a b m j.1 : ℝ)..(dyadicPt a b m (j.1 + 1) : ℝ),
                  (σ (dyadicPt a b m j.1) ω) ^ 2
              else 0 := by
            intro j
            by_cases hjr : j.1 < r
            · have hmem : ω ∈ pairAlive X Y q (um m j.castSucc) M := (hiff j).mpr hjr
              have hqj : q ≤ um m j.castSucc :=
                hqa.trans (by rw [← hum_0 m]; exact hum_mono m (Fin.zero_le _))
              have hjt : um m j.castSucc ≤ t :=
                (dyadicPt_le_right hab m (le_of_lt j.2)).trans hbt
              have hcl : clampR R (σ (um m j.castSucc) ω) = σ (um m j.castSucc) ω :=
                clampR_eq_self (hσR ω hcX hcY _ hqj hjt
                  (le_of_lt ((mem_openSupBelow_iff hcX hqj M).mp hmem.1 _ hqj le_rfl))
                  (le_of_lt ((mem_openSupBelow_iff hcY hqj M).mp hmem.2 _ hqj le_rfl)))
              rw [if_pos hjr, intervalIntegral.integral_const, smul_eq_mul]
              have hgm_eq : gm m j ω = σ (dyadicPt a b m j.1) ω := by
                dsimp only [gm]; rw [Set.indicator_of_mem hmem, hcl]; rfl
              rw [hgm_eq]
              congr 1
              exact NNReal.coe_sub (dyadicPt_mono hab m (Nat.le_succ j.1) j.2)
            · have hnot : ω ∉ pairAlive X Y q (um m j.castSucc) M := fun h => hjr ((hiff j).mp h)
              simp [hjr, gm, Set.indicator_of_notMem hnot]
          simp_rw [hterm, ← Finset.sum_filter]
          refine Finset.sum_bij (fun j _ => j.1)
            (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun k hk => ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hr_le⟩,
              by simp [Finset.mem_range.mp hk], rfl⟩)
            (fun _ _ => rfl)
        have hsplit_int : ∫ s in (a : ℝ)..d_r, (σ (Real.toNNReal s) ω) ^ 2 =
            ∑ j ∈ Finset.range r,
              ∫ s in (dyadicPt a b m j : ℝ)..(dyadicPt a b m (j + 1) : ℝ),
                (σ (Real.toNNReal s) ω) ^ 2 := by
          have : ∀ k ≤ 2 ^ m,
              ∫ s in (a : ℝ)..(dyadicPt a b m k : ℝ), (σ (Real.toNNReal s) ω) ^ 2 =
              ∑ j ∈ Finset.range k,
                ∫ s in (dyadicPt a b m j : ℝ)..(dyadicPt a b m (j + 1) : ℝ),
                  (σ (Real.toNNReal s) ω) ^ 2 := by
            intro k; induction k with
            | zero => intro _; simp [dyadicPt_zero]
            | succ k ih =>
              intro hk
              rw [Finset.sum_range_succ, ← ih (le_of_lt hk),
                intervalIntegral.integral_add_adjacent_intervals
                  (hcσ2.intervalIntegrable _ _) (hcσ2.intervalIntegrable _ _)]
          exact this r hr_le
        have herr1 : |Qm m ω - ∫ s in (a : ℝ)..d_r, (σ (Real.toNNReal s) ω) ^ 2| ≤ ε / 2 := by
          rw [hQm_int, hsplit_int, ← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hper : ∀ j ∈ Finset.range r,
              |(∫ s in (dyadicPt a b m j : ℝ)..(dyadicPt a b m (j + 1) : ℝ),
                  (σ (dyadicPt a b m j) ω) ^ 2) -
                (∫ s in (dyadicPt a b m j : ℝ)..(dyadicPt a b m (j + 1) : ℝ),
                  (σ (Real.toNNReal s) ω) ^ 2)| ≤
              (((b : ℝ) - (a : ℝ)) / (2 ^ m : ℝ)) * (ε / (2 * ((b : ℝ) - (a : ℝ)))) := by
            intro j hj
            have hj_lt : j < 2 ^ m := lt_of_lt_of_le (Finset.mem_range.mp hj) hr_le
            have hle_j : (dyadicPt a b m j : ℝ) ≤ (dyadicPt a b m (j + 1) : ℝ) :=
              NNReal.coe_le_coe.mpr (dyadicPt_mono hab m (Nat.le_succ j) hj_lt)
            have hstep_j : (dyadicPt a b m (j + 1) : ℝ) - (dyadicPt a b m j : ℝ) =
                ((b : ℝ) - (a : ℝ)) / (2 ^ m : ℝ) := by
              rw [← NNReal.coe_sub (dyadicPt_mono hab m (Nat.le_succ j) hj_lt)]
              exact dyadicPt_step hab m hj_lt
            rw [← intervalIntegral.integral_sub intervalIntegrable_const
              (hcσ2.intervalIntegrable _ _)]
            have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
              (a := (dyadicPt a b m j : ℝ)) (b := (dyadicPt a b m (j + 1) : ℝ))
              (C := ε / (2 * ((b : ℝ) - (a : ℝ))))
              (f := fun s => (σ (dyadicPt a b m j) ω) ^ 2 - (σ (Real.toNNReal s) ω) ^ 2)
              fun s hs => by
                rw [Set.uIoc_of_le hle_j] at hs
                have hs1 : (a : ℝ) ≤ (dyadicPt a b m j : ℝ) :=
                  NNReal.coe_le_coe.mpr (by exact dyadicPt_ge_left hab m (le_of_lt hj_lt))
                have hs2 : (dyadicPt a b m (j + 1) : ℝ) ≤ (b : ℝ) :=
                  NNReal.coe_le_coe.mpr (by exact dyadicPt_le_right hab m hj_lt)
                have hd_lt : dist (dyadicPt a b m j : ℝ) s < δ := by
                  rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.1]), neg_sub]
                  exact lt_of_le_of_lt (by linarith [hs.2, hstep_j])
                    (hstep_lt.trans_le (min_le_left _ _))
                have := hδ_uc (dyadicPt a b m j : ℝ) ⟨hs1, hle_j.trans hs2⟩ s
                  ⟨hs1.trans hs.1.le, hs.2.trans hs2⟩ hd_lt
                rw [Real.dist_eq, Real.toNNReal_coe, ← Real.norm_eq_abs] at this
                exact this.le
            rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle_j), hstep_j, mul_comm] at hbd
            exact hbd
          calc ∑ j ∈ Finset.range r, _
              ≤ ∑ _j ∈ Finset.range r,
                  (((b : ℝ) - (a : ℝ)) / (2 ^ m : ℝ)) * (ε / (2 * ((b : ℝ) - (a : ℝ)))) :=
                Finset.sum_le_sum hper
            _ = ((r : ℝ) / (2 ^ m : ℝ)) * (ε / 2) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                have hba_ne : (b : ℝ) - (a : ℝ) ≠ 0 := ne_of_gt hba_pos
                have h2ne : (2 : ℝ) ^ m ≠ 0 := by positivity
                field_simp
            _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right
                ((div_le_one (by positivity)).mpr (by exact_mod_cast hr_le)) (by positivity)
            _ = ε / 2 := one_mul _
        have herr2 : |(∫ s in (a : ℝ)..d_r, (σ (Real.toNNReal s) ω) ^ 2) -
            (∫ s in (a : ℝ)..(c : ℝ), (σ (Real.toNNReal s) ω) ^ 2)| < ε / 2 := by
          have htail : (∫ s in (a : ℝ)..d_r, (σ (Real.toNNReal s) ω) ^ 2) -
              (∫ s in (a : ℝ)..(c : ℝ), (σ (Real.toNNReal s) ω) ^ 2) =
              ∫ s in (c : ℝ)..d_r, (σ (Real.toNNReal s) ω) ^ 2 := by
            rw [← intervalIntegral.integral_add_adjacent_intervals
              (hcσ2.intervalIntegrable (a : ℝ) (c : ℝ)) (hcσ2.intervalIntegrable (c : ℝ) d_r)]
            ring
          rw [htail]
          have hcd : (c : ℝ) ≤ d_r := NNReal.coe_le_coe.mpr (hτm_r ▸ hge_c)
          have hcd_len : d_r - (c : ℝ) ≤ ((b : ℝ) - (a : ℝ)) / (2 ^ m : ℝ) := by
            have hd_eq : d_r = (τm m ω : ℝ) := by rw [hτm_r]
            linarith [hle_c hgt]
          have hdr_le_b : d_r ≤ (b : ℝ) := NNReal.coe_le_coe.mpr
            (by exact dyadicPt_le_right hab m hr_le)
          have ha_le_c : (a : ℝ) ≤ (c : ℝ) := NNReal.coe_le_coe.mpr hac
          have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
            (a := (c : ℝ)) (b := d_r) (C := Mσ)
            (f := fun s => (σ (Real.toNNReal s) ω) ^ 2) fun s hs => by
              rw [Set.uIoc_of_le hcd] at hs
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              exact hsmax ⟨ha_le_c.trans hs.1.le, hs.2.trans hdr_le_b⟩
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hcd)] at hbd
          have hlen_lt : d_r - (c : ℝ) < ε / (2 * (Mσ + 1)) :=
            lt_of_le_of_lt hcd_len (lt_of_lt_of_le hstep_lt (min_le_right _ _))
          have hprod : Mσ * (d_r - (c : ℝ)) ≤ Mσ * (ε / (2 * (Mσ + 1))) :=
            mul_le_mul_of_nonneg_left hlen_lt.le hMσ_nn
          have hlt_half : Mσ * (ε / (2 * (Mσ + 1))) < ε / 2 := by
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
            linarith
          exact lt_of_le_of_lt (hbd.trans hprod) hlt_half
        rw [Real.dist_eq]
        have htri := abs_add_le (Qm m ω - ∫ s in (a : ℝ)..d_r, (σ (Real.toNNReal s) ω) ^ 2)
          ((∫ s in (a : ℝ)..d_r, (σ (Real.toNNReal s) ω) ^ 2) -
            ∫ s in (a : ℝ)..(c : ℝ), (σ (Real.toNNReal s) ω) ^ 2)
        have hid : Qm m ω - ∫ s in (a : ℝ)..(c : ℝ), (σ (Real.toNNReal s) ω) ^ 2 =
            (Qm m ω - ∫ s in (a : ℝ)..d_r, (σ (Real.toNNReal s) ω) ^ 2) +
            ((∫ s in (a : ℝ)..d_r, (σ (Real.toNNReal s) ω) ^ 2) -
              ∫ s in (a : ℝ)..(c : ℝ), (σ (Real.toNNReal s) ω) ^ 2) := by ring
        rw [hid]; linarith
    have hlhs' : Tendsto (fun m => ∫ ω, ξ ω * Qm m ω ∂P) atTop
        (nhds (∫ ω, ξ ω * (ΔI ω) ^ 2 ∂P)) := by
      simpa only [(hSm_mom _).2.1] using hlhs
    exact tendsto_nhds_unique hlhs' hrhs
  exact ⟨hΔI_aem, hΔ4i, hΔ4b, hm1_lim, hm2_lim⟩

/-- Stopped Riemann-Itô increment approximation and L1/L2/L4 moment identities. -/
private lemma stopped_ito_fine_diff_l2 {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {F : Filtration NNReal mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W X Y σ : NNReal → Ω → ℝ}
    (hW : IsFiltrationBrownian F P W)
    (hX : Adapted F X) (hXc : ∀ᵐ ω ∂P, Continuous fun r => X r ω)
    (hY : Adapted F Y) (hYc : ∀ᵐ ω ∂P, Continuous fun r => Y r ω)
    (hσ : Adapted F σ) (hσc : ∀ᵐ ω ∂P, Continuous fun r => σ r ω)
    {q a b t : NNReal} (hqa : q ≤ a) (hab : a ≤ b) (hab_lt : a < b) (hbt : b ≤ t)
    {M R A : ℝ} (hR : 0 ≤ R) (hA_pos : 0 < A) (hRA : R ≤ A)
    (hσR : ∀ ω, (Continuous fun r => X r ω) → (Continuous fun r => Y r ω) →
      ∀ r : NNReal, q ≤ r → r ≤ t → |X r ω| ≤ M → |Y r ω| ≤ M → |σ r ω| ≤ R)
    {tol : ℝ} (htol : 0 < tol) :
    ∃ m₂ : ℕ, ∀ m ≥ m₂, ∀ d : ℕ,
      let L := m + d
      let hdiff : Fin (2 ^ L) → Ω → ℝ := fun i ω =>
        let j : Fin (2 ^ m) := ⟨i.1 / 2 ^ d,
          Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_add]; exact i.2)⟩
        (pairAlive X Y q (dyadicPt a b m j.castSucc.1) M).indicator (fun ω' =>
          (openSupBelow σ 0 (dyadicPt a b L i.castSucc.1) A).indicator (fun ω'' =>
            clampR A (σ (dyadicPt a b L i.castSucc.1) ω'') -
              clampR R (σ (dyadicPt a b m j.castSucc.1) ω'')) ω') ω
      ∫ ω, (∑ i : Fin (2 ^ L), hdiff i ω *
        (W (dyadicPt a b L i.succ.1) ω - W (dyadicPt a b L i.castSucc.1) ω)) ^ 2 ∂P < tol := by
  let um (m : ℕ) (j : Fin (2 ^ m + 1)) : NNReal := dyadicPt a b m j.1
  have hum_mono : ∀ m, Monotone (um m) := fun m j₁ j₂ hj =>
    dyadicPt_mono hab m hj (Nat.le_of_lt_succ j₂.2)
  have hum_0 : ∀ m, um m 0 = a := fun m => dyadicPt_zero a b m
  have hum_last : ∀ m, um m (Fin.last (2 ^ m)) = b := fun m => dyadicPt_last hab m
  let modσ (m : ℕ) (ω : Ω) : ℝ :=
    if Continuous fun r => σ r ω then
      min (2 * A) (sSup {y : ℝ | ∃ r₁ ∈ Set.Icc a b, ∃ r₂ ∈ Set.Icc a b,
        |(r₁ : ℝ) - (r₂ : ℝ)| ≤ ((b : ℝ) - (a : ℝ)) / (2 ^ m : ℝ) ∧ y = |σ r₁ ω - σ r₂ ω|})
    else 0
  have hmod_bdd : ∀ m ω, 0 ≤ modσ m ω ∧ modσ m ω ≤ 2 * A := by
    intro m ω
    by_cases hc : Continuous fun r => σ r ω
    · simp only [modσ, hc, ↓reduceIte]
      have h0 : (0 : ℝ) ∈ {y : ℝ | ∃ r₁ ∈ Set.Icc a b, ∃ r₂ ∈ Set.Icc a b,
          |(r₁ : ℝ) - (r₂ : ℝ)| ≤ ((b : ℝ) - (a : ℝ)) / (2 ^ m : ℝ) ∧ y = |σ r₁ ω - σ r₂ ω|} :=
        ⟨a, ⟨le_rfl, hab⟩, a, ⟨le_rfl, hab⟩, by
          simp only [sub_self, abs_zero]
          exact div_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)) (by positivity), by simp⟩
      obtain ⟨rmax, _, hrmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab⟩
        (continuous_abs.comp hc).continuousOn
      have hbdd : BddAbove {y : ℝ | ∃ r₁ ∈ Set.Icc a b, ∃ r₂ ∈ Set.Icc a b,
          |(r₁ : ℝ) - (r₂ : ℝ)| ≤ ((b : ℝ) - (a : ℝ)) / (2 ^ m : ℝ) ∧ y = |σ r₁ ω - σ r₂ ω|} := by
        refine ⟨2 * |σ rmax ω|, ?_⟩
        rintro y ⟨r₁, hr₁, r₂, hr₂, _, rfl⟩
        have htri := abs_sub (σ r₁ ω) (σ r₂ ω)
        have b1 : |σ r₁ ω| ≤ |σ rmax ω| := hrmax hr₁
        have b2 : |σ r₂ ω| ≤ |σ rmax ω| := hrmax hr₂
        linarith
      exact ⟨le_min (by positivity) (le_csSup hbdd h0), min_le_left _ _⟩
    · simp [modσ, hc, hA_pos.le]
  have hmod_spec : ∀ m ω (hc : Continuous fun r => σ r ω),
      ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b,
        |(r₁ : ℝ) - (r₂ : ℝ)| ≤ ((b : ℝ) - (a : ℝ)) / (2 ^ m : ℝ) →
        min (2 * A) |σ r₁ ω - σ r₂ ω| ≤ modσ m ω := by
    intro m ω hc r₁ hr₁ r₂ hr₂ hdist
    simp only [modσ, hc, ↓reduceIte]
    obtain ⟨rmax, _, hrmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab⟩
      (continuous_abs.comp hc).continuousOn
    have hbdd : BddAbove {y : ℝ | ∃ s₁ ∈ Set.Icc a b, ∃ s₂ ∈ Set.Icc a b,
        |(s₁ : ℝ) - (s₂ : ℝ)| ≤ ((b : ℝ) - (a : ℝ)) / (2 ^ m : ℝ) ∧ y = |σ s₁ ω - σ s₂ ω|} := by
      refine ⟨2 * |σ rmax ω|, ?_⟩
      rintro y ⟨s₁, hs₁, s₂, hs₂, _, rfl⟩
      have htri := abs_sub (σ s₁ ω) (σ s₂ ω)
      have b1 : |σ s₁ ω| ≤ |σ rmax ω| := hrmax hs₁
      have b2 : |σ s₂ ω| ≤ |σ rmax ω| := hrmax hs₂
      linarith
    exact min_le_min_left (2 * A) (le_csSup hbdd ⟨r₁, hr₁, r₂, hr₂, hdist, rfl⟩)
  have hmod_tend : ∀ ω, Tendsto (fun m => (modσ m ω) ^ 2) atTop (nhds 0) := by
    intro ω
    by_cases hc : Continuous fun r => σ r ω
    · have huc : UniformContinuousOn (fun r : NNReal => σ r ω) (Set.Icc a b) :=
        isCompact_Icc.uniformContinuousOn_of_continuous hc.continuousOn
      rw [Metric.uniformContinuousOn_iff] at huc
      have ht1 : Tendsto (fun m => modσ m ω) atTop (nhds 0) := by
        rw [Metric.tendsto_atTop]
        intro δ hδ
        obtain ⟨γ, hγ, hγ_spec⟩ := huc (δ / 2) (half_pos hδ)
        have h0 : Tendsto (fun m : ℕ => ((b : ℝ) - (a : ℝ)) * (1 / 2 : ℝ) ^ m) atTop (nhds 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤
            1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ((b : ℝ) - (a : ℝ))
        obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp h0 γ hγ
        refine ⟨K, fun m hm => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hmod_bdd m ω).1]
        have hstep_lt : ((b : ℝ) - (a : ℝ)) / (2 ^ m : ℝ) < γ := by
          have := hK m hm
          have hba_nn : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
          have heq : ((b : ℝ) - (a : ℝ)) / (2 ^ m : ℝ) = ((b : ℝ) - (a : ℝ)) *
            (1 / 2 : ℝ) ^ m := by
            rw [one_div, inv_pow, div_eq_mul_inv]
          linarith
        have hsup_le : modσ m ω ≤ δ / 2 := by
          simp only [modσ, hc, ↓reduceIte]
          refine min_le_of_right_le (csSup_le ⟨0, a, ⟨le_rfl, hab⟩, a, ⟨le_rfl, hab⟩,
            by
              simp only [sub_self, abs_zero]
              exact div_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)) (by positivity),
                by simp⟩ ?_)
          rintro y ⟨r₁, hr₁, r₂, hr₂, hd, rfl⟩
          exact le_of_lt (hγ_spec r₁ hr₁ r₂ hr₂ (lt_of_le_of_lt hd hstep_lt))
        linarith
      simpa using ht1.pow 2
    · simp [modσ, hc]
  have hl2_small : ∃ m₂ : ℕ, ∀ m ≥ m₂, ∀ d : ℕ,
      let L := m + d
      let hdiff : Fin (2 ^ L) → Ω → ℝ := fun i ω =>
        let j : Fin (2 ^ m) := ⟨i.1 / 2 ^ d,
          Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_add]; exact i.2)⟩
        (pairAlive X Y q (um m j.castSucc) M).indicator (fun ω' =>
          (openSupBelow σ 0 (um L i.castSucc) A).indicator (fun ω'' =>
            clampR A (σ (um L i.castSucc) ω'') - clampR R (σ (um m j.castSucc) ω'')) ω') ω
      ∫ ω, (∑ i : Fin (2 ^ L), hdiff i ω * (W (um L i.succ) ω - W (um L i.castSucc) ω)) ^ 2 ∂P <
        tol := by
    -- Measurable upper envelope of (modσ m ω)^2 via countable rational sup
    let rmod (m : ℕ) (ω : Ω) : ℝ :=
      ⨆ (p : ℚ × ℚ),
        if ((a : ℝ) ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ (b : ℝ)) ∧
           ((a : ℝ) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ (b : ℝ)) ∧
           |(p.1 : ℝ) - (p.2 : ℝ)| ≤ ((b : ℝ) - (a : ℝ)) / (2 ^ m : ℝ)
        then min (2 * A) |σ (Real.toNNReal (p.1 : ℝ)) ω - σ (Real.toNNReal (p.2 : ℝ)) ω|
        else 0
    have hrmod_m : ∀ m, Measurable (rmod m) := fun m => by
      refine Measurable.iSup fun p => ?_
      by_cases hp : ((a : ℝ) ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ (b : ℝ)) ∧
          ((a : ℝ) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ (b : ℝ)) ∧
          |(p.1 : ℝ) - (p.2 : ℝ)| ≤ ((b : ℝ) - (a : ℝ)) / (2 ^ m : ℝ)
      · simp only [if_pos hp]
        exact measurable_const.min
          (((adapted_measurable hσ _).sub (adapted_measurable hσ _)).abs)
      · simp only [if_neg hp]; exact measurable_const
    have hrmod_le_mod : ∀ m ω, Continuous (fun r => σ r ω) → rmod m ω ≤ modσ m ω := by
      intro m ω hc
      refine ciSup_le fun p => ?_
      split_ifs with hp
      · have hr1 : Real.toNNReal (p.1 : ℝ) ∈ Set.Icc a b :=
          ⟨by rw [← NNReal.coe_le_coe,
            Real.coe_toNNReal _ (le_trans (NNReal.coe_nonneg a) hp.1.1)]; exact hp.1.1,
           by rw [Real.toNNReal_le_iff_le_coe]; exact hp.1.2⟩
        have hr2 : Real.toNNReal (p.2 : ℝ) ∈ Set.Icc a b :=
          ⟨by rw [← NNReal.coe_le_coe,
            Real.coe_toNNReal _ (le_trans (NNReal.coe_nonneg a) hp.2.1.1)]; exact hp.2.1.1,
           by rw [Real.toNNReal_le_iff_le_coe]; exact hp.2.1.2⟩
        refine hmod_spec m ω hc _ hr1 _ hr2 ?_
        rw [Real.coe_toNNReal _ (le_trans (NNReal.coe_nonneg a) hp.1.1),
          Real.coe_toNNReal _ (le_trans (NNReal.coe_nonneg a) hp.2.1.1)]
        exact hp.2.2
      · exact (hmod_bdd m ω).1
    have hrmod_bdd : ∀ m ω, 0 ≤ rmod m ω ∧ rmod m ω ≤ 2 * A := by
      intro m ω
      have hbdd : BddAbove (Set.range fun p : ℚ × ℚ =>
          if ((a : ℝ) ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ (b : ℝ)) ∧
             ((a : ℝ) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ (b : ℝ)) ∧
             |(p.1 : ℝ) - (p.2 : ℝ)| ≤ ((b : ℝ) - (a : ℝ)) / (2 ^ m : ℝ)
          then min (2 * A) |σ (Real.toNNReal (p.1 : ℝ)) ω - σ (Real.toNNReal (p.2 : ℝ)) ω|
          else 0) := by
        refine ⟨2 * A, ?_⟩
        rintro _ ⟨p, rfl⟩
        dsimp only
        split_ifs
        · exact min_le_left _ _
        · positivity
      refine ⟨le_trans ?_ (le_ciSup hbdd (0, 0)), ciSup_le fun p => ?_⟩
      · split_ifs
        · exact le_min (by positivity) (abs_nonneg _)
        · exact le_rfl
      · split_ifs
        · exact min_le_left _ _
        · positivity
    have hrmod_ge : ∀ m ω, Continuous (fun r => σ r ω) →
        ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b,
          (r₁ : ℝ) ≤ (r₂ : ℝ) →
          (r₂ : ℝ) - (r₁ : ℝ) < ((b : ℝ) - (a : ℝ)) / (2 ^ m : ℝ) →
          min (2 * A) |σ r₁ ω - σ r₂ ω| ≤ rmod m ω := by
      intro m ω hc r₁ hr₁ r₂ hr₂ hle hlt
      have hbdd : BddAbove (Set.range fun p : ℚ × ℚ =>
          if ((a : ℝ) ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ (b : ℝ)) ∧
             ((a : ℝ) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ (b : ℝ)) ∧
             |(p.1 : ℝ) - (p.2 : ℝ)| ≤ ((b : ℝ) - (a : ℝ)) / (2 ^ m : ℝ)
          then min (2 * A) |σ (Real.toNNReal (p.1 : ℝ)) ω - σ (Real.toNNReal (p.2 : ℝ)) ω|
          else 0) := by
        refine ⟨2 * A, ?_⟩
        rintro _ ⟨p, rfl⟩
        by_cases h : ((a : ℝ) ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ (b : ℝ)) ∧
            ((a : ℝ) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ (b : ℝ)) ∧
            |(p.1 : ℝ) - (p.2 : ℝ)| ≤ ((b : ℝ) - (a : ℝ)) / (2 ^ m : ℝ)
        · simp only [if_pos h]; exact min_le_left _ _
        · simp only [if_neg h]; positivity
      by_contra hgt
      have hgt' : rmod m ω < min (2 * A) |σ r₁ ω - σ r₂ ω| := lt_of_not_ge hgt
      set gap := min (2 * A) |σ r₁ ω - σ r₂ ω| - rmod m ω
      have hgap : 0 < gap := sub_pos.mpr hgt'
      have hc_real : Continuous (fun s : ℝ => σ (Real.toNNReal s) ω) :=
        hc.comp continuous_real_toNNReal
      obtain ⟨δ₁, hδ₁, hc₁⟩ := Metric.continuousAt_iff.mp (hc_real.continuousAt (x := (r₁ : ℝ)))
        (gap / 3) (by positivity)
      obtain ⟨δ₂, hδ₂, hc₂⟩ := Metric.continuousAt_iff.mp (hc_real.continuousAt (x := (r₂ : ℝ)))
        (gap / 3) (by positivity)
      set step := ((b : ℝ) - (a : ℝ)) / (2 ^ m : ℝ)
      set ρ := min (min δ₁ δ₂) (min ((step - ((r₂ : ℝ) - (r₁ : ℝ))) / 3) (((b : ℝ) - (a : ℝ)) / 2))
      have hρ : 0 < ρ := lt_min (lt_min hδ₁ hδ₂)
        (lt_min (by linarith) (half_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hab_lt))))
      have hex_rat : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ),
          ∃ qx : ℚ, (a : ℝ) ≤ (qx : ℝ) ∧ (qx : ℝ) ≤ (b : ℝ) ∧ |(qx : ℝ) - x| < ρ := by
        intro x hx
        set lo := max (a : ℝ) (x - ρ)
        set hi := min (b : ℝ) (x + ρ)
        have hlohi : lo < hi := by
          simp only [lo, hi, lt_min_iff, max_lt_iff]
          have hρ_half : ρ ≤ ((b : ℝ) - (a : ℝ)) / 2 :=
            (min_le_right _ _).trans (min_le_right _ _)
          have hab_r : (a : ℝ) < (b : ℝ) := NNReal.coe_lt_coe.mpr hab_lt
          exact ⟨⟨by linarith, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
        obtain ⟨qx, hqx⟩ := exists_rat_btwn hlohi
        refine ⟨qx, le_trans (le_max_left _ _) hqx.1.le, le_trans hqx.2.le (min_le_left _ _), ?_⟩
        rw [abs_lt]
        exact ⟨by linarith [le_max_right (a : ℝ) (x - ρ), hqx.1],
          by linarith [min_le_right (b : ℝ) (x + ρ), hqx.2]⟩
      obtain ⟨q₁, hq₁a, hq₁b, hq₁d⟩ := hex_rat (r₁ : ℝ)
        ⟨NNReal.coe_le_coe.mpr hr₁.1, NNReal.coe_le_coe.mpr hr₁.2⟩
      obtain ⟨q₂, hq₂a, hq₂b, hq₂d⟩ := hex_rat (r₂ : ℝ)
        ⟨NNReal.coe_le_coe.mpr hr₂.1, NNReal.coe_le_coe.mpr hr₂.2⟩
      have hqdist : |(q₁ : ℝ) - (q₂ : ℝ)| ≤ step := by
        have hρ3 : ρ ≤ (step - ((r₂ : ℝ) - (r₁ : ℝ))) / 3 :=
          (min_le_right _ _).trans (min_le_left _ _)
        have h1 := abs_lt.mp hq₁d
        have h2 := abs_lt.mp hq₂d
        rw [abs_le]
        refine ⟨?_, ?_⟩
        · linarith
        · have hstep_pos : 0 < step :=
          div_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hab_lt)) (by positivity)
          linarith
      have hv1 : |σ (Real.toNNReal (q₁ : ℝ)) ω - σ r₁ ω| < gap / 3 := by
        have := hc₁ (lt_of_lt_of_le hq₁d ((min_le_left _ _).trans (min_le_left _ _)))
        simpa [Real.dist_eq, Real.toNNReal_coe] using this
      have hv2 : |σ (Real.toNNReal (q₂ : ℝ)) ω - σ r₂ ω| < gap / 3 := by
        have := hc₂ (lt_of_lt_of_le hq₂d ((min_le_left _ _).trans (min_le_right _ _)))
        simpa [Real.dist_eq, Real.toNNReal_coe] using this
      have hcond : ((a : ℝ) ≤ (q₁ : ℝ) ∧ (q₁ : ℝ) ≤ (b : ℝ)) ∧
          ((a : ℝ) ≤ (q₂ : ℝ) ∧ (q₂ : ℝ) ≤ (b : ℝ)) ∧
          |(q₁ : ℝ) - (q₂ : ℝ)| ≤ step := ⟨⟨hq₁a, hq₁b⟩, ⟨hq₂a, hq₂b⟩, hqdist⟩
      have hsup_ge : min (2 * A) |σ (Real.toNNReal (q₁ : ℝ)) ω - σ (Real.toNNReal (q₂ : ℝ)) ω| ≤
          rmod m ω := by
        have := le_ciSup hbdd (q₁, q₂)
        simpa [hcond, step] using this
      have htri : |σ r₁ ω - σ r₂ ω| - 2 * (gap / 3) ≤
          |σ (Real.toNNReal (q₁ : ℝ)) ω - σ (Real.toNNReal (q₂ : ℝ)) ω| := by
        have hA1 := abs_sub_abs_le_abs_sub (σ r₁ ω - σ r₂ ω)
          ((σ r₁ ω - σ (Real.toNNReal (q₁ : ℝ)) ω) + (σ (Real.toNNReal (q₂ : ℝ)) ω - σ r₂ ω))
        have hid : (σ r₁ ω - σ r₂ ω) -
            ((σ r₁ ω - σ (Real.toNNReal (q₁ : ℝ)) ω) + (σ (Real.toNNReal (q₂ : ℝ)) ω - σ r₂ ω)) =
            σ (Real.toNNReal (q₁ : ℝ)) ω - σ (Real.toNNReal (q₂ : ℝ)) ω := by ring
        rw [hid] at hA1
        have hA2 := abs_add_le (σ r₁ ω - σ (Real.toNNReal (q₁ : ℝ)) ω)
          (σ (Real.toNNReal (q₂ : ℝ)) ω - σ r₂ ω)
        rw [abs_sub_comm (σ r₁ ω)] at hA2
        linarith
      have hmin_ge : min (2 * A) |σ r₁ ω - σ r₂ ω| - 2 * (gap / 3) ≤
          min (2 * A) |σ (Real.toNNReal (q₁ : ℝ)) ω - σ (Real.toNNReal (q₂ : ℝ)) ω| := by
        refine le_min ?_ ?_
        · linarith [min_le_left (2 * A) |σ r₁ ω - σ r₂ ω|, hgap]
        · linarith [min_le_right (2 * A) |σ r₁ ω - σ r₂ ω|, htri]
      linarith
    have hrmod_dct : Tendsto (fun m => ∫ ω, ((b : ℝ) - (a : ℝ)) * (rmod m ω) ^ 2 ∂P)
        atTop (nhds 0) := by
      have h := tendsto_integral_of_dominated_convergence
        (fun _ => ((b : ℝ) - (a : ℝ)) * (2 * A) ^ 2)
        (fun m => (((hrmod_m m).pow_const 2).const_mul _).aestronglyMeasurable)
        (integrable_const _)
        (fun m => ae_of_all _ fun ω => by
          have hb := hrmod_bdd m ω
          have hba : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hba (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.1 hb.2 2) hba)
        (by
          filter_upwards [hσc] with ω hc
          have hsq : Tendsto (fun m => (rmod m ω) ^ 2) atTop (nhds 0) :=
            squeeze_zero (fun m => sq_nonneg _)
              (fun m => pow_le_pow_left₀ (hrmod_bdd m ω).1 (hrmod_le_mod m ω hc) 2)
              (hmod_tend ω)
          simpa using hsq.const_mul ((b : ℝ) - (a : ℝ)))
      simpa using h
    obtain ⟨m₂, hm₂⟩ := ((tendsto_order.mp hrmod_dct).2 _ htol).exists_forall_of_atTop
    refine ⟨m₂, fun m hm d => ?_⟩
    set L := m + d
    let hdiff : Fin (2 ^ L) → Ω → ℝ := fun i ω =>
      let j : Fin (2 ^ m) := ⟨i.1 / 2 ^ d,
        Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_add]; exact i.2)⟩
      (pairAlive X Y q (um m j.castSucc) M).indicator (fun ω' =>
        (openSupBelow σ 0 (um L i.castSucc) A).indicator (fun ω'' =>
          clampR A (σ (um L i.castSucc) ω'') - clampR R (σ (um m j.castSucc) ω'')) ω') ω
    have hj_le : ∀ i : Fin (2 ^ L),
        um m (⟨i.1 / 2 ^ d, Nat.div_lt_of_lt_mul
          (by rw [mul_comm, ← pow_add]; exact i.2)⟩ : Fin (2 ^ m)).castSucc ≤
          um L i.castSucc := by
      intro i
      change dyadicPt a b m (i.1 / 2 ^ d) ≤ dyadicPt a b (m + d) i.1
      have hdiv_le : i.1 / 2 ^ d ≤ 2 ^ m :=
        le_of_lt (Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_add]; exact i.2))
      rw [← dyadicPt_refine hab m d hdiv_le]
      exact dyadicPt_mono hab (m + d) (Nat.div_mul_le_self i.1 (2 ^ d)) (le_of_lt i.2)
    have hhdiff_sm : ∀ i : Fin (2 ^ L), StronglyMeasurable[F (um L i.castSucc)] (hdiff i) := by
      intro i
      let j : Fin (2 ^ m) := ⟨i.1 / 2 ^ d,
        Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_add]; exact i.2)⟩
      have hqj : q ≤ um m j.castSucc :=
        hqa.trans (by rw [← hum_0 m]; exact hum_mono m (Fin.zero_le _))
      have hinner : StronglyMeasurable[F (um L i.castSucc)] (fun ω'' =>
          clampR A (σ (um L i.castSucc) ω'') - clampR R (σ (um m j.castSucc) ω'')) :=
        ((continuous_clampR A).comp_stronglyMeasurable (hσ (um L
          i.castSucc)).stronglyMeasurable).sub
          ((continuous_clampR R).comp_stronglyMeasurable
            ((hσ (um m j.castSucc)).stronglyMeasurable.mono (F.mono (hj_le i))))
      exact (hinner.indicator (measurableSet_openSupBelow hσ zero_le A)).indicator
        (F.mono (hj_le i) _ (measurableSet_pairAlive hX hY hqj M))
    have hhdiff_b : ∀ i : Fin (2 ^ L), ∀ ω, |hdiff i ω| ≤ 2 * A := by
      intro i ω
      simp only [hdiff]
      by_cases h1 : ω ∈ pairAlive X Y q (um m (⟨i.1 / 2 ^ d,
        Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_add]; exact i.2)⟩ : Fin (2 ^ m)).castSucc) M
      · rw [Set.indicator_of_mem h1]
        by_cases h2 : ω ∈ openSupBelow σ 0 (um L i.castSucc) A
        · rw [Set.indicator_of_mem h2]
          have htri := abs_sub (clampR A (σ (um L i.castSucc) ω))
            (clampR R (σ (um m (⟨i.1 / 2 ^ d,
              Nat.div_lt_of_lt_mul (by
                rw [mul_comm, ← pow_add]
                exact i.2)⟩ : Fin (2 ^ m)).castSucc) ω))
          linarith [abs_clampR_le hA_pos.le (σ (um L i.castSucc) ω),
            abs_clampR_le hR (σ (um m (⟨i.1 / 2 ^ d,
              Nat.div_lt_of_lt_mul (by
                rw [mul_comm, ← pow_add]
                exact i.2)⟩ : Fin (2 ^ m)).castSucc) ω)]
        · rw [Set.indicator_of_notMem h2, abs_zero]; positivity
      · rw [Set.indicator_of_notMem h1, abs_zero]; positivity
    obtain ⟨_, hm2_eq, _, _⟩ := martingale_sum_moments hW (um L) (hum_mono L) hdiff hhdiff_sm
      (by positivity : 0 ≤ 2 * A) hhdiff_b
      (stronglyMeasurable_const : StronglyMeasurable[F (um L 0)] fun _ : Ω => (1 : ℝ))
      zero_le_one (fun _ => by norm_num)
    simp only [one_mul] at hm2_eq
    dsimp only
    rw [hm2_eq]
    have hpt_ae : ∀ᵐ ω ∂P,
        (∑ i : Fin (2 ^ L), ((um L i.succ - um L i.castSucc : NNReal) : ℝ) * (hdiff i ω) ^ 2) ≤
        ((b : ℝ) - (a : ℝ)) * (rmod m ω) ^ 2 := by
      filter_upwards [hXc, hYc, hσc] with ω hcX hcY hcσ
      have hterm : ∀ i : Fin (2 ^ L), (hdiff i ω) ^ 2 ≤ (rmod m ω) ^ 2 := by
        intro i
        rw [← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        let j : Fin (2 ^ m) := ⟨i.1 / 2 ^ d,
          Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_add]; exact i.2)⟩
        change |(pairAlive X Y q (um m j.castSucc) M).indicator _ ω| ≤ rmod m ω
        by_cases h1 : ω ∈ pairAlive X Y q (um m j.castSucc) M
        · rw [Set.indicator_of_mem h1]
          by_cases h2 : ω ∈ openSupBelow σ 0 (um L i.castSucc) A
          · rw [Set.indicator_of_mem h2]
            have hA_eq : clampR A (σ (um L i.castSucc) ω) = σ (um L i.castSucc) ω := by
              apply clampR_eq_self
              exact le_of_lt ((mem_openSupBelow_iff hcσ zero_le A).mp h2
                (um L i.castSucc) zero_le le_rfl)
            have hR_eq : clampR R (σ (um m j.castSucc) ω) = σ (um m j.castSucc) ω := by
              apply clampR_eq_self
              have hqj : q ≤ um m j.castSucc :=
                hqa.trans (by rw [← hum_0 m]; exact hum_mono m (Fin.zero_le _))
              have hjt : um m j.castSucc ≤ t :=
                (dyadicPt_le_right hab m (le_of_lt j.2)).trans hbt
              have hxM := le_of_lt ((mem_openSupBelow_iff hcX hqj M).mp h1.1 _ hqj le_rfl)
              have hyM := le_of_lt ((mem_openSupBelow_iff hcY hqj M).mp h1.2 _ hqj le_rfl)
              exact hσR ω hcX hcY _ hqj hjt hxM hyM
            rw [hA_eq, hR_eq]
            have hle2A : |σ (um L i.castSucc) ω - σ (um m j.castSucc) ω| ≤ 2 * A := by
              rw [← hA_eq, ← hR_eq]
              have := abs_sub (clampR A (σ (um L i.castSucc) ω)) (clampR R (σ (um m j.castSucc) ω))
              linarith [abs_clampR_le hA_pos.le (σ (um L i.castSucc) ω),
                abs_clampR_le hR (σ (um m j.castSucc) ω)]
            rw [← min_eq_right hle2A, abs_sub_comm]
            have hr1 : um m j.castSucc ∈ Set.Icc a b :=
              ⟨by rw [← hum_0 m]; exact hum_mono m (Fin.zero_le _),
               by rw [← hum_last m]; exact hum_mono m (Fin.le_last _)⟩
            have hr2 : um L i.castSucc ∈ Set.Icc a b :=
              ⟨by rw [← hum_0 L]; exact hum_mono L (Fin.zero_le _),
               by rw [← hum_last L]; exact hum_mono L (Fin.le_last _)⟩
            have hdiff_lt : (um L i.castSucc : ℝ) - (um m j.castSucc : ℝ) <
                ((b : ℝ) - (a : ℝ)) / (2 ^ m : ℝ) := by
              change (dyadicPt a b (m + d) i.1 : ℝ) - (dyadicPt a b m j.1 : ℝ) < _
              rw [← dyadicPt_refine hab m d (le_of_lt j.2),
                dyadicPt_coe hab (m + d) (le_of_lt i.2),
                dyadicPt_coe hab (m + d) (by
                  rw [pow_add]
                  exact Nat.mul_le_mul_right _ (le_of_lt j.2))]
              have hlt_rem : i.1 - j.1 * 2 ^ d < 2 ^ d := by
                have hmod := Nat.div_add_mod i.1 (2 ^ d)
                have hlt := Nat.mod_lt i.1 (by positivity : 0 < 2 ^ d)
                have hmc : (i.1 / 2 ^ d) * 2 ^ d = 2 ^ d * (i.1 / 2 ^ d) := mul_comm _ _
                change i.1 - (i.1 / 2 ^ d) * 2 ^ d < 2 ^ d
                omega
              have hle_rem : j.1 * 2 ^ d ≤ i.1 := Nat.div_mul_le_self i.1 (2 ^ d)
              have hcast : (i.1 : ℝ) - ((j.1 * 2 ^ d : ℕ) : ℝ) < (2 ^ d : ℝ) := by
                have : ((i.1 - j.1 * 2 ^ d : ℕ) : ℝ) < (2 ^ d : ℝ) := by exact_mod_cast hlt_rem
                rwa [Nat.cast_sub hle_rem] at this
              have h2p : ((2 ^ (m + d) : ℕ) : ℝ) = (2 : ℝ) ^ m * (2 : ℝ) ^ d := by
                rw [pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
              have hfrac : (i.1 : ℝ) / (2 ^ (m + d) : ℝ) -
                  ((j.1 * 2 ^ d : ℕ) : ℝ) / (2 ^ (m + d) : ℝ) < 1 / (2 ^ m : ℝ) := by
                have hnum : (i.1 : ℝ) - ((j.1 * 2 ^ d : ℕ) : ℝ) < (2 : ℝ) ^ d := by
                  simpa using hcast
                have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
                have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
                rw [← sub_div, div_lt_div_iff₀ (by positivity) (by positivity)]
                have hpe : (2 : ℝ) ^ (m + d) = (2 : ℝ) ^ m * (2 : ℝ) ^ d := pow_add 2 m d
                rw [hpe, one_mul]
                linarith [mul_lt_mul_of_pos_left hnum h2m]
              have hba_pos : (0 : ℝ) < (b : ℝ) - (a : ℝ) :=
                sub_pos.mpr (NNReal.coe_lt_coe.mpr hab_lt)
              have hmul := mul_lt_mul_of_pos_right hfrac hba_pos
              have hsub_mul : ((i.1 : ℝ) / (2 ^ (m + d) : ℝ) -
                  ((j.1 * 2 ^ d : ℕ) : ℝ) / (2 ^ (m + d) : ℝ)) * ((b : ℝ) - (a : ℝ)) =
                  (i.1 : ℝ) / (2 ^ (m + d) : ℝ) * ((b : ℝ) - (a : ℝ)) -
                  ((j.1 * 2 ^ d : ℕ) : ℝ) / (2 ^ (m + d) : ℝ) * ((b : ℝ) - (a : ℝ)) :=
                sub_mul _ _ _
              have hone_mul : (1 / (2 ^ m : ℝ)) * ((b : ℝ) - (a : ℝ)) =
                  ((b : ℝ) - (a : ℝ)) / (2 ^ m : ℝ) := one_div_mul_eq_div _ _
              linarith
            exact hrmod_ge m ω hcσ _ hr1 _ hr2 (NNReal.coe_le_coe.mpr (hj_le i)) hdiff_lt
          · rw [Set.indicator_of_notMem h2, abs_zero]; exact (hrmod_bdd m ω).1
        · rw [Set.indicator_of_notMem h1, abs_zero]; exact (hrmod_bdd m ω).1
      have hstep_eq : ∀ i : Fin (2 ^ L),
          ((um L i.succ - um L i.castSucc : NNReal) : ℝ) = ((b : ℝ) - (a : ℝ)) / (2 ^ L : ℝ) :=
        fun i => dyadicPt_step hab L i.2
      calc ∑ i : Fin (2 ^ L), ((um L i.succ - um L i.castSucc : NNReal) : ℝ) * (hdiff i ω) ^ 2
          ≤ ∑ _i : Fin (2 ^ L), (((b : ℝ) - (a : ℝ)) / (2 ^ L : ℝ)) * (rmod m ω) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [hstep_eq i]
            exact mul_le_mul_of_nonneg_left (hterm i) (by
              exact div_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)) (by positivity))
        _ = ((b : ℝ) - (a : ℝ)) * (rmod m ω) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
              Nat.cast_ofNat]
            have hne : (2 : ℝ) ^ L ≠ 0 := by positivity
            field_simp
    have hint_lhs : Integrable (fun ω => ∑ i : Fin (2 ^ L),
        ((um L i.succ - um L i.castSucc : NNReal) : ℝ) * (hdiff i ω) ^ 2) P := by
      refine integrable_finsetSum _ fun i _ => ?_
      refine ((integrable_const ((2 * A) ^ 2)).mono'
        (((hhdiff_sm i).mono (F.le _)).pow 2).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)).const_mul _
      simp only [Pi.pow_apply, Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hhdiff_b i ω) 2
    have hint_rhs : Integrable (fun ω => ((b : ℝ) - (a : ℝ)) * (rmod m ω) ^ 2) P := by
      refine (integrable_const (((b : ℝ) - (a : ℝ)) * (2 * A) ^ 2)).mono'
        (((hrmod_m m).pow_const 2).const_mul _).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      have hb := hrmod_bdd m ω
      have hba : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hba (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.1 hb.2 2) hba
    exact lt_of_le_of_lt (integral_mono_ae hint_lhs hint_rhs hpt_ae) (hm₂ m hm)
  exact hl2_small

private lemma stopped_ito_incr_moments {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {F : Filtration NNReal mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W σ I X Y : NNReal → Ω → ℝ}
    (hW : IsFiltrationBrownian F P W)
    (hσ : Adapted F σ) (hσc : ∀ᵐ ω ∂P, Continuous fun r => σ r ω)
    (hI : IsItoIntegral F P W σ I)
    (hX : Adapted F X) (hXc : ∀ᵐ ω ∂P, Continuous fun r => X r ω)
    (hY : Adapted F Y) (hYc : ∀ᵐ ω ∂P, Continuous fun r => Y r ω)
    {q a b t : NNReal} (hqa : q ≤ a) (hab : a ≤ b) (hbt : b ≤ t)
    {M R : ℝ} (hR : 0 ≤ R)
    (hσR : ∀ ω, (Continuous fun r => X r ω) → (Continuous fun r => Y r ω) →
      ∀ r : NNReal, q ≤ r → r ≤ t → |X r ω| ≤ M → |Y r ω| ≤ M → |σ r ω| ≤ R)
    {ξ : Ω → ℝ} (hξm : StronglyMeasurable[F a] ξ) {Cξ : ℝ} (hCξ : 0 ≤ Cξ)
    (hξb : ∀ ω, |ξ ω| ≤ Cξ) :
    let τ : Ω → NNReal := pairExit X Y q t M
    let ΔI : Ω → ℝ := fun ω => I (min b (τ ω)) ω - I (min a (τ ω)) ω
    AEStronglyMeasurable ΔI P ∧
    Integrable (fun ω => (ΔI ω) ^ 4) P ∧
    (∫ ω, (ΔI ω) ^ 4 ∂P ≤ 3 * R ^ 4 * ((b : ℝ) - (a : ℝ)) ^ 2) ∧
    (∫ ω, ξ ω * ΔI ω ∂P = 0) ∧
    (∫ ω, ξ ω * (ΔI ω) ^ 2 ∂P =
      ∫ ω, ξ ω * (∫ r in ((min a (τ ω) : NNReal) : ℝ)..((min b (τ ω) : NNReal) : ℝ),
        (σ (Real.toNNReal r) ω) ^ 2) ∂P) := by
  have hqt : q ≤ t := hqa.trans (hab.trans hbt)
  let τ : Ω → NNReal := pairExit X Y q t M
  let ΔI : Ω → ℝ := fun ω => I (min b (τ ω)) ω - I (min a (τ ω)) ω
  have hτ_aem : AEMeasurable τ P := aemeasurable_pairExit hX hY hXc hYc hqt M
  -- Measurability of I (min c (τ ω)) ω via dyadic approximation from the right + continuity of I
  have heval_aem : ∀ c : NNReal, q ≤ c → c ≤ t →
      AEStronglyMeasurable (fun ω => I (min c (τ ω)) ω) P := by
    intro c hqc hct
    let approx : ℕ → Ω → ℝ := fun n ω =>
      ∑ k ∈ Finset.range (2 ^ n),
        (Set.Ioc (dyadicPt 0 t n k) (dyadicPt 0 t n (k + 1))).indicator
          (fun _ => I (dyadicPt 0 t n (k + 1)) ω) (min c (τ ω)) +
        ({(0 : NNReal)} : Set NNReal).indicator (fun _ => I 0 ω) (min c (τ ω))
    have happ_aem : ∀ n, AEStronglyMeasurable (approx n) P := by
      intro n
      have hmc : AEMeasurable (fun ω => min c (τ ω)) P := aemeasurable_const.min hτ_aem
      refine (Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_).add ?_
      · have hset : NullMeasurableSet {ω | min c (τ ω) ∈
            Set.Ioc (dyadicPt 0 t n k) (dyadicPt 0 t n (k + 1))} P :=
          hmc.nullMeasurable measurableSet_Ioc
        exact (adapted_measurable hI.1 _).aestronglyMeasurable.indicator₀ hset
      · have hset : NullMeasurableSet {ω | min c (τ ω) ∈ ({(0 : NNReal)} : Set NNReal)} P :=
          hmc.nullMeasurable (measurableSet_singleton 0)
        exact (adapted_measurable hI.1 0).aestronglyMeasurable.indicator₀ hset
    have htend : ∀ᵐ ω ∂P, Tendsto (fun n => approx n ω) atTop (nhds (I (min c (τ ω)) ω)) := by
      filter_upwards [hI.2.1] with ω hcI
      set s := min c (τ ω)
      have hst : s ≤ t := (min_le_left c (τ ω)).trans hct
      by_cases hs0 : s = 0
      · refine tendsto_const_nhds.congr fun n => ?_
        simp only [approx]
        have hsum0 : ∑ k ∈ Finset.range (2 ^ n),
            (Set.Ioc (dyadicPt 0 t n k) (dyadicPt 0 t n (k + 1))).indicator
              (fun _ => I (dyadicPt 0 t n (k + 1)) ω) s = 0 :=
          Finset.sum_eq_zero fun k _ => Set.indicator_of_notMem
            (fun h => not_lt_of_ge zero_le (hs0 ▸ h.1)) _
        rw [hsum0, zero_add]; change I s ω =
          ({(0 : NNReal)} : Set NNReal).indicator (fun _ => I 0 ω) s; rw [hs0,
            Set.indicator_of_mem (Set.mem_singleton _)]
      · have hspos : 0 < s := pos_iff_ne_zero.mpr hs0
        have hex : ∀ n : ℕ, ∃ k < 2 ^ n,
            s ∈ Set.Ioc (dyadicPt 0 t n k) (dyadicPt 0 t n (k + 1)) ∧
            approx n ω = I (dyadicPt 0 t n (k + 1)) ω := by
          intro n
          have hcov : ∃ k < 2 ^ n, s ≤ dyadicPt 0 t n (k + 1) :=
            ⟨2 ^ n - 1, Nat.sub_lt (by positivity) Nat.one_pos, by
              rw [Nat.sub_add_cancel (Nat.one_le_pow n 2 (by norm_num)),
                dyadicPt_last zero_le n]; exact hst⟩
          let k₀ := Nat.find hcov
          obtain ⟨hk₀_lt, hk₀_le⟩ := Nat.find_spec hcov
          have hk₀_gt : dyadicPt 0 t n k₀ < s := by
            cases hk : k₀ with
            | zero => simpa [dyadicPt_zero] using hspos
            | succ j =>
              have hj_lt : j < k₀ := by omega
              have hnot := Nat.find_min hcov hj_lt
              exact lt_of_not_ge fun hle => hnot ⟨lt_trans hj_lt hk₀_lt, hle⟩
          have hmem : s ∈ Set.Ioc (dyadicPt 0 t n k₀) (dyadicPt 0 t n (k₀ + 1)) :=
            ⟨hk₀_gt, hk₀_le⟩
          refine ⟨k₀, hk₀_lt, hmem, ?_⟩
          have hnot0 : s ∉ ({(0 : NNReal)} : Set NNReal) :=
            fun h => hs0 (Set.mem_singleton_iff.mp h)
          dsimp only [approx]
          rw [Set.indicator_of_notMem hnot0, add_zero, Finset.sum_eq_single k₀]
          · exact Set.indicator_of_mem hmem (fun _ => I (dyadicPt 0 t n (k₀ + 1)) ω)
          · intro k hk hne
            refine Set.indicator_of_notMem (fun hm => ?_) _
            have hk_lt : k < 2 ^ n := Finset.mem_range.mp hk
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : dyadicPt 0 t n (k + 1) ≤ dyadicPt 0 t n k₀ :=
                dyadicPt_mono zero_le n (Nat.succ_le_of_lt hlt) (le_of_lt hk₀_lt)
              exact not_lt_of_ge (hm.2.trans this) hmem.1
            · have : dyadicPt 0 t n (k₀ + 1) ≤ dyadicPt 0 t n k :=
                dyadicPt_mono zero_le n (Nat.succ_le_of_lt hgt) (le_of_lt hk_lt)
              exact not_lt_of_ge (hmem.2.trans this) hm.1
          · intro hn; exact absurd (Finset.mem_range.mpr hk₀_lt) hn
        choose kn hkn_lt hkn_mem hkn_eq using hex
        have hkn_tend : Tendsto (fun n => dyadicPt 0 t n (kn n + 1)) atTop (nhds s) := by
          rw [← NNReal.tendsto_coe, Metric.tendsto_atTop]
          intro ε hε
          have h0 : Tendsto (fun n : ℕ => (t : ℝ) * (1 / 2 : ℝ) ^ n) atTop (nhds 0) := by
            simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤
              1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (t : ℝ)
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h0 ε hε
          refine ⟨N, fun n hn => ?_⟩
          have hm := hkn_mem n
          have h1 : (s : ℝ) ≤ (dyadicPt 0 t n (kn n + 1) : ℝ) := NNReal.coe_le_coe.mpr hm.2
          have h2 : (dyadicPt 0 t n (kn n) : ℝ) < (s : ℝ) := NNReal.coe_lt_coe.mpr hm.1
          have hstep := dyadicPt_step (zero_le : (0 : NNReal) ≤ t) n (hkn_lt n)
          rw [NNReal.coe_sub (dyadicPt_mono zero_le n (Nat.le_succ _) (hkn_lt n)),
            NNReal.coe_zero, sub_zero] at hstep
          have hlt_step : (t : ℝ) / (2 ^ n : ℝ) < ε := by
            have := hN n hn
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
            have heq : (t : ℝ) / (2 ^ n : ℝ) = (t : ℝ) * (1 / 2 : ℝ) ^ n := by
              rw [one_div, inv_pow, div_eq_mul_inv]
            linarith
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)]
          linarith
        exact (hcI.continuousAt.tendsto.comp hkn_tend).congr fun n => (hkn_eq n).symm
    exact aestronglyMeasurable_of_tendsto_ae atTop happ_aem htend
  have hΔI_aem : AEStronglyMeasurable ΔI P :=
    (heval_aem b (hqa.trans hab) hbt).sub (heval_aem a hqa (hab.trans hbt))
  -- Trivial case a = b
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · refine ⟨hΔI_aem, ?_, ?_, ?_, ?_⟩
    · dsimp only [ΔI]; simp
    · dsimp only [ΔI]; simp
    · dsimp only [ΔI]; simp
    · dsimp only [ΔI]; simp
  -- Non-degenerate case a < b: build discrete stopped Riemann-Itô sums S m
  let um (m : ℕ) (j : Fin (2 ^ m + 1)) : NNReal := dyadicPt a b m j.1
  let gm (m : ℕ) (j : Fin (2 ^ m)) (ω : Ω) : ℝ :=
    (pairAlive X Y q (um m j.castSucc) M).indicator
      (fun ω' => clampR R (σ (um m j.castSucc) ω')) ω
  let Sm (m : ℕ) (ω : Ω) : ℝ :=
    ∑ j : Fin (2 ^ m), gm m j ω * (W (um m j.succ) ω - W (um m j.castSucc) ω)
  have hum_mono : ∀ m, Monotone (um m) := fun m i j hij =>
    dyadicPt_mono hab m hij (Nat.le_of_lt_succ j.2)
  have hum_0 : ∀ m, um m 0 = a := fun m => dyadicPt_zero a b m
  have hum_last : ∀ m, um m (Fin.last (2 ^ m)) = b := fun m => dyadicPt_last hab m
  have hgm_sm : ∀ m (j : Fin (2 ^ m)), StronglyMeasurable[F (um m j.castSucc)] (gm m j) := by
    intro m j
    have hqu : q ≤ um m j.castSucc := hqa.trans (by
      rw [← hum_0 m]; exact hum_mono m (Fin.zero_le _))
    have hcl : StronglyMeasurable[F (um m j.castSucc)]
        (fun ω => clampR R (σ (um m j.castSucc) ω)) :=
      (continuous_clampR R).comp_stronglyMeasurable (hσ (um m j.castSucc)).stronglyMeasurable
    exact hcl.indicator (measurableSet_pairAlive hX hY hqu M)
  have hgm_b : ∀ m (j : Fin (2 ^ m)) ω, |gm m j ω| ≤ R := by
    intro m j ω
    simp only [gm]
    by_cases hω : ω ∈ pairAlive X Y q (um m j.castSucc) M
    · rw [Set.indicator_of_mem hω]; exact abs_clampR_le hR _
    · rw [Set.indicator_of_notMem hω, abs_zero]; exact hR
  have hSm_aem : ∀ m, AEStronglyMeasurable (Sm m) P := fun m =>
    (((martingale_partial_integrable_pow hW (um m) (hum_mono m) (gm m) (hgm_sm m) hR
      (hgm_b m)).1 (2 ^ m) le_rfl).mono (F.le _)).aestronglyMeasurable.congr
      (ae_of_all _ fun ω => by
        simp only [Sm]
        refine Finset.sum_congr (by ext j; simp) fun _ _ => rfl)
  have hSm_4 : ∀ m, Integrable (fun ω => (Sm m ω) ^ 4) P := fun m =>
    ((martingale_partial_integrable_pow hW (um m) (hum_mono m) (gm m) (hgm_sm m) hR
      (hgm_b m)).2 (2 ^ m) le_rfl 4).congr (ae_of_all _ fun ω => by
        simp only [Sm]
        congr 1
        exact Finset.sum_congr (by ext j; simp) fun _ _ => rfl)
  have hSm_mom : ∀ m,
      (∫ ω, ξ ω * Sm m ω ∂P = 0) ∧
      (∫ ω, ξ ω * (Sm m ω) ^ 2 ∂P =
        ∫ ω, ξ ω * (∑ j : Fin (2 ^ m),
          ((um m j.succ - um m j.castSucc : NNReal) : ℝ) * (gm m j ω) ^ 2) ∂P) ∧
      (∫ ω, (Sm m ω) ^ 4 ∂P ≤ 3 * R ^ 4 * ((b : ℝ) - (a : ℝ)) ^ 2) := by
    intro m
    have hξm' : StronglyMeasurable[F (um m 0)] ξ := (hum_0 m).symm ▸ hξm
    obtain ⟨m1, m2, _, m4⟩ := martingale_sum_moments hW (um m) (hum_mono m) (gm m)
      (hgm_sm m) hR (hgm_b m) hξm' hCξ hξb
    rw [hum_last m, hum_0 m, NNReal.coe_sub hab] at m4
    exact ⟨m1, m2, m4⟩
  -- Key step: Sm → ΔI in P-probability
  have hprob : TendstoInProb P Sm ΔI := by
    intro ε hε η hη
    have hη_ne : η ≠ 0 := hη.ne'
    -- Clean all-good full-measure event Ωg
    have hΩg : ∀ᵐ ω ∂P, (Continuous fun r => X r ω) ∧ (Continuous fun r => Y r ω) ∧
        (Continuous fun r => σ r ω) ∧ (Continuous fun r => I r ω) := by
      filter_upwards [hXc, hYc, hσc, hI.2.1] with ω h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
    set η5 : ENNReal := min (η / 5) (1 / 5)
    have hη5_pos : 0 < η5 := lt_min
      (ENNReal.div_pos hη_ne (by norm_num))
      (by norm_num)
    have h4η5_lt : η5 + η5 + η5 + η5 < η := by
      rcases eq_or_ne η ⊤ with rfl | hne
      · have h5 : η5 ≤ 1 / 5 := min_le_right _ _
        have hsum_le : η5 + η5 + η5 + η5 ≤ 1 / 5 + 1 / 5 + 1 / 5 + 1 / 5 :=
          add_le_add (add_le_add (add_le_add h5 h5) h5) h5
        exact lt_of_le_of_lt hsum_le (lt_top_iff_ne_top.mpr (by finiteness))
      · have h5 : η5 ≤ η / 5 := min_le_left _ _
        have hsum_le : η5 + η5 + η5 + η5 ≤ η / 5 + η / 5 + η / 5 + η / 5 :=
          add_le_add (add_le_add (add_le_add h5 h5) h5) h5
        refine lt_of_le_of_lt hsum_le ?_
        have htr : (η / 5 + η / 5 + η / 5 + η / 5).toReal < η.toReal := by
          have hpos : 0 < η.toReal := ENNReal.toReal_pos hη_ne hne
          have hdiv : (η / 5).toReal = η.toReal / 5 := by
            rw [ENNReal.toReal_div]; simp
          have hfin : η / 5 ≠ ⊤ := ENNReal.div_ne_top hne (by norm_num)
          rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hfin, hfin⟩,
            hfin⟩) hfin,
            ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin, hfin⟩) hfin,
            ENNReal.toReal_add hfin hfin, hdiv]
          linarith
        exact (ENNReal.toReal_lt_toReal (by finiteness) hne).mp htr
    -- 1. Choose amplitude A ≥ R + 1 so P (openSupBelow σ 0 t A)ᶜ < η5
    have hcovA : Tendsto (fun n : ℕ => P (openSupBelow σ 0 t ((n : ℝ) + R + 1))ᶜ)
        atTop (nhds 0) := by
      have hanti : Antitone (fun n : ℕ => (openSupBelow σ 0 t ((n : ℝ) + R + 1))ᶜ) := by
        intro i j hij ω hω hmem
        apply hω
        simp only [openSupBelow, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred,
          Set.mem_iInter] at hmem ⊢
        obtain ⟨k, ⟨h1, h2⟩, h3⟩ := hmem
        have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
        exact ⟨k, ⟨by linarith, by linarith⟩, fun c hc => by linarith [h3 c hc]⟩
      have hmeasA : ∀ n : ℕ, MeasurableSet (openSupBelow σ 0 t ((n : ℝ) + R + 1))ᶜ := fun n =>
        (F.le t _ (measurableSet_openSupBelow hσ zero_le _)).compl
      have hinter : P (⋂ n : ℕ, (openSupBelow σ 0 t ((n : ℝ) + R + 1))ᶜ) = 0 := by
        refine measure_mono_null (t := {ω | Continuous fun r => σ r ω}ᶜ)
          (fun ω hω hcont => ?_) (mem_ae_iff.mp hσc)
        obtain ⟨r₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : NNReal), le_rfl, zero_le⟩
          (continuous_abs.comp hcont).continuousOn
        obtain ⟨n, hn⟩ := exists_nat_gt |σ r₀ ω|
        have hmem : ω ∈ openSupBelow σ 0 t ((n : ℝ) + R + 1) :=
          (mem_openSupBelow_iff hcont zero_le _).mpr fun r hr1 hr2 => by
            have hle_max : |σ r ω| ≤ |σ r₀ ω| := hmax ⟨hr1, hr2⟩
            linarith
        exact Set.mem_iInter.mp hω n hmem
      rw [← hinter]
      exact tendsto_measure_iInter_atTop (fun n => (hmeasA n).nullMeasurableSet) hanti
        ⟨0, measure_ne_top P _⟩
    obtain ⟨nA, hnA⟩ := ((tendsto_order.mp hcovA).2 η5 hη5_pos).exists
    set A : ℝ := (nA : ℝ) + R + 1
    have hA_pos : 0 < A := by positivity
    have hRA : R ≤ A := by linarith [Nat.cast_nonneg (α := ℝ) nA]
    -- 2. Discrete stopping time τm m ω ∈ {um m 0, ..., um m (2^m)}
    let τm (m : ℕ) (ω : Ω) : NNReal :=
      a + Real.toNNReal (((Finset.univ.filter
        (fun j : Fin (2 ^ m) => ω ∈ pairAlive X Y q (um m j.castSucc) M)).card : ℝ) /
        (2 ^ m : ℝ) * ((b : ℝ) - (a : ℝ)))
    have halive_anti : ∀ ω, (Continuous fun r => X r ω) → (Continuous fun r => Y r ω) →
        ∀ {s₁ s₂ : NNReal}, q ≤ s₁ → s₁ ≤ s₂ →
          ω ∈ pairAlive X Y q s₂ M → ω ∈ pairAlive X Y q s₁ M := by
      intro ω hcX hcY s₁ s₂ hqs₁ hs₁₂ hmem
      rw [pairAlive, Set.mem_inter_iff, mem_openSupBelow_iff hcX (hqs₁.trans hs₁₂) M,
        mem_openSupBelow_iff hcY (hqs₁.trans hs₁₂) M] at hmem
      rw [pairAlive, Set.mem_inter_iff, mem_openSupBelow_iff hcX hqs₁ M,
        mem_openSupBelow_iff hcY hqs₁ M]
      exact ⟨fun r h1 h2 => hmem.1 r h1 (h2.trans hs₁₂),
        fun r h1 h2 => hmem.2 r h1 (h2.trans hs₁₂)⟩
    have hτm_spec : ∀ m ω, (Continuous fun r => X r ω) → (Continuous fun r => Y r ω) →
        ∃ r ≤ 2 ^ m,
          τm m ω = dyadicPt a b m r ∧
          (∀ j : Fin (2 ^ m), ω ∈ pairAlive X Y q (um m j.castSucc) M ↔ j.1 < r) ∧
          min b (τ ω) ≤ τm m ω ∧
          (a < τ ω →
            (τm m ω : ℝ) ≤ ((min b (τ ω) : NNReal) : ℝ) + ((b : ℝ) - (a : ℝ)) / (2 ^ m : ℝ)) ∧
          (τ ω ≤ a → τm m ω = a) := by
      intro m ω hcX hcY
      let S := Finset.univ.filter (fun j : Fin (2 ^ m) => ω ∈ pairAlive X Y q (um m j.castSucc) M)
      let r : ℕ := S.card
      have hr_le : r ≤ 2 ^ m := (Finset.card_le_univ S).trans (by simp)
      have hdown : ∀ (i j : Fin (2 ^ m)), i.1 ≤ j.1 → j ∈ S → i ∈ S := by
        intro i j hij hj
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have hqi : q ≤ um m i.castSucc := hqa.trans (by
          rw [← hum_0 m]
          exact hum_mono m (Fin.zero_le _))
        exact halive_anti ω hcX hcY hqi (hum_mono m (Fin.mk_le_mk.mpr hij)) hj
      have hS_eq : S = Finset.univ.filter (fun j : Fin (2 ^ m) => j.1 < r) := by
        by_cases hne : S.Nonempty
        · obtain ⟨jmax, hjmax, hmax⟩ := S.exists_max_image Fin.val hne
          have hset : S = Finset.univ.filter (fun j : Fin (2 ^ m) => j.1 ≤ jmax.1) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun hj => hmax j hj, fun hle => hdown j jmax hle hjmax⟩
          have hcard : r = jmax.1 + 1 := by
            change S.card = jmax.1 + 1
            rw [hset]
            have hbij : Finset.card (Finset.univ.filter (fun j : Fin (2 ^ m) => j.1 ≤ jmax.1)) =
                (Finset.range (jmax.1 + 1)).card := by
              refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
              · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
              · intro i _ j _ h; exact Fin.ext h
              · intro k hk
                have hk1 : k ≤ jmax.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
                exact ⟨⟨k, lt_of_le_of_lt hk1 jmax.2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩, rfl⟩
            rw [hbij, Finset.card_range]
          rw [hset, hcard]; ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff]
        · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          have hr0 : r = 0 := by change S.card = 0; simp [hempty]
          rw [hempty, hr0]; ext j; simp
      have hiff : ∀ j : Fin (2 ^ m), ω ∈ pairAlive X Y q (um m j.castSucc) M ↔ j.1 < r := by
        intro j
        have : j ∈ S ↔ j.1 < r := by rw [hS_eq]; simp
        simpa [S] using this
      have hτm_eq : τm m ω = dyadicPt a b m r := by
        apply NNReal.eq
        have hnn : 0 ≤ (r : ℝ) / (2 ^ m : ℝ) * ((b : ℝ) - (a : ℝ)) :=
          mul_nonneg (div_nonneg (Nat.cast_nonneg r) (by positivity))
            (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))
        change (a : ℝ) + (Real.toNNReal ((r : ℝ) / (2 ^ m : ℝ) * ((b : ℝ) - (a : ℝ))) : ℝ) = _
        rw [Real.coe_toNNReal _ hnn, dyadicPt_coe hab m hr_le]
      have hge : min b (τ ω) ≤ dyadicPt a b m r := by
        by_cases hrm : r = 2 ^ m
        · rw [hrm, dyadicPt_last hab m]; exact min_le_left _ _
        · have hr_lt : r < 2 ^ m := lt_of_le_of_ne hr_le hrm
          let jr : Fin (2 ^ m) := ⟨r, hr_lt⟩
          have hnot : ω ∉ pairAlive X Y q (um m jr.castSucc) M := by
            rw [hiff jr]; exact lt_irrefl r
          have hlt_t : um m jr.castSucc < t := by
            refine lt_of_lt_of_le ?_ hbt
            rw [← NNReal.coe_lt_coe]; change (dyadicPt a b m r : ℝ) < (b : ℝ)
            rw [dyadicPt_coe hab m hr_le]
            have hfrac : (r : ℝ) / (2 ^ m : ℝ) < 1 := by
              rw [div_lt_one (by positivity)]; exact_mod_cast hr_lt
            have hdiff : (0 : ℝ) < (b : ℝ) - (a : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hab_lt)
            nlinarith
          have hqu : q ≤ um m jr.castSucc := hqa.trans (dyadicPt_ge_left hab m hr_le)
          have hle_τ : τ ω ≤ dyadicPt a b m r :=
            le_of_not_gt fun hgt =>
              hnot ((mem_pairAlive_iff_lt_pairExit hcX hcY hqu hlt_t M).mpr hgt)
          exact (min_le_right b (τ ω)).trans hle_τ
      have hle_step : a < τ ω → (dyadicPt a b m r : ℝ) ≤
          ((min b (τ ω) : NNReal) : ℝ) + ((b : ℝ) - (a : ℝ)) / (2 ^ m : ℝ) := by
        intro ha_lt
        cases hr0 : r with
        | zero =>
          rw [dyadicPt_zero]
          have ha_le : (a : ℝ) ≤ ((min b (τ ω) : NNReal) : ℝ) :=
            NNReal.coe_le_coe.mpr (le_min hab ha_lt.le)
          have hst_nn : 0 ≤ ((b : ℝ) - (a : ℝ)) / (2 ^ m : ℝ) :=
            div_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)) (by positivity)
          linarith
        | succ k =>
          have hk_lt : k < 2 ^ m := by omega
          let jk : Fin (2 ^ m) := ⟨k, hk_lt⟩
          have hmem : ω ∈ pairAlive X Y q (um m jk.castSucc) M :=
            (hiff jk).mpr (by simp [jk, hr0])
          have hlt_t : um m jk.castSucc < t := by
            refine lt_of_lt_of_le ?_ hbt
            rw [← NNReal.coe_lt_coe]; change (dyadicPt a b m k : ℝ) < (b : ℝ)
            rw [dyadicPt_coe hab m (le_of_lt hk_lt)]
            have hfrac : (k : ℝ) / (2 ^ m : ℝ) < 1 := by
              rw [div_lt_one (by positivity)]; exact_mod_cast hk_lt
            have hdiff : (0 : ℝ) < (b : ℝ) - (a : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hab_lt)
            nlinarith
          have hqu : q ≤ um m jk.castSucc :=
            hqa.trans (dyadicPt_ge_left hab m (le_of_lt hk_lt))
          have hk_τ : dyadicPt a b m k < τ ω :=
            (mem_pairAlive_iff_lt_pairExit hcX hcY hqu hlt_t M).mp hmem
          have hk_b : dyadicPt a b m k ≤ b := by
            exact dyadicPt_le_right hab m (le_of_lt hk_lt)
          have hk_min : (dyadicPt a b m k : ℝ) ≤ ((min b (τ ω) : NNReal) : ℝ) :=
            NNReal.coe_le_coe.mpr (le_min hk_b (le_of_lt hk_τ))
          have hst := dyadicPt_step hab m hk_lt
          rw [NNReal.coe_sub (dyadicPt_mono hab m (Nat.le_succ k) hk_lt)] at hst
          linarith
      have hτa : τ ω ≤ a → dyadicPt a b m r = a := by
        intro hle
        cases hr0 : r with
        | zero => exact dyadicPt_zero a b m
        | succ k =>
          have hk_lt : 0 < 2 ^ m := by positivity
          let j0 : Fin (2 ^ m) := ⟨0, hk_lt⟩
          have hmem : ω ∈ pairAlive X Y q (um m j0.castSucc) M :=
            (hiff j0).mpr (by simp [j0, hr0])
          have ha_lt_t : a < t := lt_of_lt_of_le hab_lt hbt
          have h0_eq : um m j0.castSucc = a := dyadicPt_zero a b m
          rw [h0_eq] at hmem
          have hlt := (mem_pairAlive_iff_lt_pairExit hcX hcY hqa ha_lt_t M).mp hmem
          exact absurd hlt (not_lt_of_ge hle)
      exact ⟨r, hr_le, hτm_eq, hiff, hτm_eq ▸ hge, hτm_eq ▸ hle_step, hτm_eq ▸ hτa⟩
    -- Notice: let ΔIm m ω := I (τm m ω) ω - I a ω. On Ωg: if τ ω ≤ a then τm m ω = a so ΔIm m ω =
    -- 0 = ΔI ω;
    -- if a < τ ω then min a (τ ω) = a and min b (τ ω) ≤ τm m ω ≤ min b (τ ω) + (b-a)/2^m, so ΔIm
    -- m ω → ΔI ω!
    let ΔIm (m : ℕ) (ω : Ω) : ℝ := I (τm m ω) ω - I a ω
    have hΔIm_tend : ∀ᵐ ω ∂P, Tendsto (fun m => ΔIm m ω) atTop (nhds (ΔI ω)) := by
      filter_upwards [hΩg] with ω ⟨hcX, hcY, _, hcI⟩
      by_cases hle : τ ω ≤ a
      · have h1 : min a (τ ω) = τ ω := min_eq_right hle
        have h2 : min b (τ ω) = τ ω := min_eq_right (hle.trans hab)
        have hΔ0 : ΔI ω = 0 := by simp [ΔI, h1, h2]
        rw [hΔ0]
        refine tendsto_const_nhds.congr fun m => ?_
        obtain ⟨_, _, _, _, _, _, hτa⟩ := hτm_spec m ω hcX hcY
        simp [ΔIm, hτa hle]
      · have hgt : a < τ ω := lt_of_not_ge hle
        have hma : min a (τ ω) = a := min_eq_left (le_of_lt hgt)
        have hτm_t : Tendsto (fun m => τm m ω) atTop (nhds (min b (τ ω))) := by
          rw [← NNReal.tendsto_coe, Metric.tendsto_atTop]
          intro δ hδ
          have h0 : Tendsto (fun m : ℕ => ((b : ℝ) - (a : ℝ)) *
            (1 / 2 : ℝ) ^ m) atTop (nhds 0) := by
            simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤
              1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ((b : ℝ) - (a : ℝ))
          obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp h0 δ hδ
          refine ⟨K, fun m hm => ?_⟩
          obtain ⟨_, _, _, _, hge, hle_s, _⟩ := hτm_spec m ω hcX hcY
          have hge' : ((min b (τ ω) : NNReal) : ℝ) ≤ (τm m ω : ℝ) := NNReal.coe_le_coe.mpr hge
          have hst_lt : ((b : ℝ) - (a : ℝ)) / (2 ^ m : ℝ) < δ := by
            have := hK m hm
            have hba_nn : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
            have heq : ((b : ℝ) - (a : ℝ)) / (2 ^ m : ℝ) = ((b : ℝ) - (a : ℝ)) *
              (1 / 2 : ℝ) ^ m := by
              rw [one_div, inv_pow, div_eq_mul_inv]
            linarith
          have hle_s' := hle_s hgt
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge')]
          linarith
        simpa [ΔIm, ΔI, hma] using (hcI.continuousAt.tendsto.comp hτm_t).sub tendsto_const_nhds
    -- Tail of sup_{k ≥ m} |ΔIm k ω - ΔI ω| → 0
    have hΔIm_meas : ∀ m, AEStronglyMeasurable (ΔIm m) P := by
      intro m
      have hτm_eq_sum : ∀ᵐ ω ∂P, ΔIm m ω =
          ∑ r ∈ Finset.range (2 ^ m + 1),
            ({ω' | (Finset.univ.filter (fun j : Fin (2 ^ m) =>
              ω' ∈ pairAlive X Y q (um m j.castSucc) M)).card = r} : Set Ω).indicator
              (fun ω' => I (dyadicPt a b m r) ω' - I a ω') ω := by
        filter_upwards [hXc, hYc] with ω hcX hcY
        set c := (Finset.univ.filter (fun j : Fin (2 ^ m) =>
          ω ∈ pairAlive X Y q (um m j.castSucc) M)).card
        have hc_le : c ≤ 2 ^ m := (Finset.card_le_univ _).trans (by simp)
        rw [Finset.sum_eq_single c]
        · have hmc : ω ∈ ({ω' | (Finset.univ.filter (fun j : Fin (2 ^ m) =>
              ω' ∈ pairAlive X Y q (um m j.castSucc) M)).card = c} : Set Ω) := rfl
          rw [Set.indicator_of_mem hmc]
          have hnn : 0 ≤ (c : ℝ) / (2 ^ m : ℝ) * ((b : ℝ) - (a : ℝ)) :=
            mul_nonneg (div_nonneg (Nat.cast_nonneg c) (by positivity))
              (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))
          have heq : τm m ω = dyadicPt a b m c := by
            apply NNReal.eq
            change (a : ℝ) + (Real.toNNReal ((c : ℝ) / (2 ^ m : ℝ) * ((b : ℝ) - (a : ℝ))) : ℝ) = _
            rw [Real.coe_toNNReal _ hnn, dyadicPt_coe hab m hc_le]
          simp [ΔIm, heq]
        · intro r _ hne; exact Set.indicator_of_notMem (fun h => hne h.symm) _
        · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hc_le)) hn
      have hsum_m : AEStronglyMeasurable (fun ω => ∑ r ∈ Finset.range (2 ^ m + 1),
          ({ω' | (Finset.univ.filter (fun j : Fin (2 ^ m) =>
            ω' ∈ pairAlive X Y q (um m j.castSucc) M)).card = r} : Set Ω).indicator
            (fun ω' => I (dyadicPt a b m r) ω' - I a ω') ω) P :=
        Finset.aestronglyMeasurable_fun_sum _ fun r _ => by
          have hcard_meas : Measurable (fun ω' : Ω => (Finset.univ.filter (fun j : Fin (2 ^ m) =>
              ω' ∈ pairAlive X Y q (um m j.castSucc) M)).card) := by
            have : (fun ω' : Ω => (Finset.univ.filter (fun j : Fin (2 ^ m) =>
                ω' ∈ pairAlive X Y q (um m j.castSucc) M)).card) =
                fun ω' => ∑ j : Fin (2 ^ m),
                  (pairAlive X Y q (um m j.castSucc) M).indicator (fun _ => (1 : ℕ)) ω' := by
              funext ω'
              rw [Finset.card_filter]
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases h : ω' ∈ pairAlive X Y q (um m j.castSucc) M <;> simp [h]
            rw [this]
            refine Finset.measurable_sum _ fun j _ => ?_
            have hqu : q ≤ um m j.castSucc := hqa.trans (dyadicPt_ge_left hab m (le_of_lt j.2))
            exact measurable_const.indicator (F.le _ _ (measurableSet_pairAlive hX hY hqu M))
          exact (((adapted_measurable hI.1 _).sub (adapted_measurable hI.1 a)).indicator
            (hcard_meas (measurableSet_singleton r))).aestronglyMeasurable
      exact hsum_m.congr (hτm_eq_sum.mono fun _ h => h.symm)
    have hΔIm_prob : ∃ m₁ : ℕ, ∀ m ≥ m₁, P {ω | ε / 3 < |ΔIm m ω - ΔI ω|} < η5 := by
      have hbad : Tendsto (fun N : ℕ => P (⋃ m ≥ N, {ω | ε / 3 < |ΔIm m ω - ΔI ω|}))
          atTop (nhds 0) := by
        have hanti : Antitone (fun N : ℕ => ⋃ m ≥ N, {ω | ε / 3 < |ΔIm m ω - ΔI ω|}) :=
          fun i j hij => Set.iUnion₂_mono' fun m hm => ⟨m, le_trans hij hm, Set.Subset.rfl⟩
        have hnm : ∀ N, NullMeasurableSet (⋃ m ≥ N, {ω | ε / 3 < |ΔIm m ω - ΔI ω|}) P :=
          fun N => NullMeasurableSet.iUnion fun m => NullMeasurableSet.iUnion fun _ =>
            ((hΔIm_meas m).sub hΔI_aem).norm.aemeasurable.nullMeasurable measurableSet_Ioi
        have hinter : P (⋂ N : ℕ, ⋃ m ≥ N, {ω | ε / 3 < |ΔIm m ω - ΔI ω|}) = 0 := by
          refine measure_mono_null
            (t := {ω | Tendsto (fun m => ΔIm m ω) atTop (nhds (ΔI ω))}ᶜ)
            (fun ω hω ht => ?_) (mem_ae_iff.mp hΔIm_tend)
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (ε / 3) (by positivity)
          obtain ⟨m, hm, hgt⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hω N)
          have hlt := hN m hm
          rw [Real.dist_eq] at hlt
          exact not_lt_of_ge (le_of_lt hlt) hgt
        rw [← hinter]
        exact tendsto_measure_iInter_atTop hnm hanti ⟨0, measure_ne_top P _⟩
      obtain ⟨m₁, hm₁⟩ := ((tendsto_order.mp hbad).2 η5 hη5_pos).exists
      exact ⟨m₁, fun m hm => lt_of_le_of_lt
        (measure_mono (Set.subset_iUnion₂ (s := fun k _ => {ω | ε / 3 < |ΔIm k ω -
          ΔI ω|}) m hm)) hm₁⟩
    obtain ⟨m₁, hm₁⟩ := hΔIm_prob
    -- 3. Uniform modulus of continuity of σ on [a, b] bounded by 2 A, sending L2 error → 0
    have hη5_real : 0 < η5.toReal :=
      ENNReal.toReal_pos hη5_pos.ne' (ne_of_lt (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
    have hl2_small := stopped_ito_fine_diff_l2 hW hX hXc hY hYc hσ hσc hqa hab hab_lt hbt
      (M := M) hR hA_pos (by linarith) hσR (tol := (ε / 3) ^ 2 * η5.toReal) (by positivity)
    obtain ⟨m₂, hm₂⟩ := hl2_small
    refine ⟨max m₁ m₂, fun m hm => ?_⟩
    -- 4. For fixed m ≥ max m₁ m₂, pick fine d so the 2^m dyadic Riemann-Itô sums are within ε/3
    -- of ΔIm m
    set ηsub : ENNReal := η5 / ((2 ^ m : ℕ) + 1)
    have hηsub_pos : 0 < ηsub := ENNReal.div_pos hη5_pos.ne' (by finiteness)
    have hriem_r : ∀ r : Fin (2 ^ m + 1), ∃ δr : NNReal, 0 < δr ∧
        ∀ (K : ℕ) (v : Fin (K + 1) → NNReal),
          Monotone v → v 0 = a → v (Fin.last K) = dyadicPt a b m r.1 →
          (∀ i : Fin K, v i.succ - v i.castSucc < δr) →
          P {ω | ε / 3 < |(∑ i : Fin K, σ (v i.castSucc) ω *
            (W (v i.succ) ω - W (v i.castSucc) ω)) -
            (I (dyadicPt a b m r.1) ω - I a ω)|} < ηsub := by
      intro r
      exact concat_partition_prob hI
        (dyadicPt_ge_left hab m (Nat.le_of_lt_succ r.2))
        (by positivity) hηsub_pos
    choose δr hδr hδr_spec using hriem_r
    have hδmin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty δr :=
      (Finset.lt_inf'_iff _).mpr fun r _ => hδr r
    set δmin := Finset.univ.inf' Finset.univ_nonempty δr
    obtain ⟨d, hd⟩ := exists_nat_gt (((b : ℝ) - (a : ℝ)) / (δmin : ℝ))
    have hd_step : ((b : ℝ) - (a : ℝ)) / (2 ^ (m + d) : ℝ) < (δmin : ℝ) := by
      have hδp : (0 : ℝ) < (δmin : ℝ) := NNReal.coe_pos.mpr hδmin_pos
      rw [div_lt_iff₀ (by positivity)]
      have h1 : (b : ℝ) - (a : ℝ) < (d : ℝ) * (δmin : ℝ) := (div_lt_iff₀ hδp).mp hd
      have h2 : (d : ℝ) < (2 ^ (m + d) : ℝ) := by
        have hnat : d < 2 ^ (m + d) :=
          lt_of_lt_of_le (Nat.lt_two_pow_self (n := d))
            (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left d m))
        exact_mod_cast hnat
      have h3 : (d : ℝ) * (δmin : ℝ) < (2 ^ (m + d) : ℝ) * (δmin : ℝ) :=
        mul_lt_mul_of_pos_right h2 hδp
      linarith
    set L := m + d
    let hdiff : Fin (2 ^ L) → Ω → ℝ := fun i ω =>
      let j : Fin (2 ^ m) := ⟨i.1 / 2 ^ d,
        Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_add]; exact i.2)⟩
      (pairAlive X Y q (um m j.castSucc) M).indicator (fun ω' =>
        (openSupBelow σ 0 (um L i.castSucc) A).indicator (fun ω'' =>
          clampR A (σ (um L i.castSucc) ω'') - clampR R (σ (um m j.castSucc) ω'')) ω') ω
    let Dsum : Ω → ℝ := fun ω =>
      ∑ i : Fin (2 ^ L), hdiff i ω * (W (um L i.succ) ω - W (um L i.castSucc) ω)
    let Rsum (r : Fin (2 ^ m + 1)) (ω : Ω) : ℝ :=
      ∑ i : Fin (r.1 * 2 ^ d),
        σ (dyadicPt a b L i.1) ω * (W (dyadicPt a b L (i.1 + 1)) ω - W (dyadicPt a b L i.1) ω)
    -- Pointwise identity on Ωg ∩ openSupBelow σ 0 t A: Dsum ω = Rsum ⟨r, _⟩ ω - Sm m ω
    have htele : ∀ ω, (Continuous fun r => X r ω) → (Continuous fun r => Y r ω) →
        (Continuous fun r => σ r ω) → ω ∈ openSupBelow σ 0 t A →
        ∃ r : Fin (2 ^ m + 1),
          ΔIm m ω = I (dyadicPt a b m r.1) ω - I a ω ∧
          Rsum r ω - Sm m ω = Dsum ω := by
      intro ω hcX hcY hcσ hωA
      obtain ⟨r, hr_le, hτm_r, hiff, _, _, _⟩ := hτm_spec m ω hcX hcY
      refine ⟨⟨r, Nat.lt_succ_of_le hr_le⟩, by simp [ΔIm, hτm_r], ?_⟩
      -- Expand Sm m ω along sub-blocks of size 2^d
      have hW_tele : ∀ j : Fin (2 ^ m),
          W (um m j.succ) ω - W (um m j.castSucc) ω =
          ∑ l : Fin (2 ^ d),
            (W (dyadicPt a b L (j.1 * 2 ^ d + l.1 + 1)) ω -
              W (dyadicPt a b L (j.1 * 2 ^ d + l.1)) ω) := by
        intro j
        have htel : ∀ K : ℕ, ∑ l ∈ Finset.range K,
            (W (dyadicPt a b L (j.1 * 2 ^ d + l + 1)) ω -
              W (dyadicPt a b L (j.1 * 2 ^ d + l)) ω) =
            W (dyadicPt a b L (j.1 * 2 ^ d + K)) ω - W (dyadicPt a b L (j.1 * 2 ^ d)) ω := by
          intro K; induction K with
          | zero => simp
          | succ K ih => rw [Finset.sum_range_succ, ih]; ring
        rw [Fin.sum_univ_eq_sum_range (fun l =>
          W (dyadicPt a b L (j.1 * 2 ^ d + l + 1)) ω -
            W (dyadicPt a b L (j.1 * 2 ^ d + l)) ω) (2 ^ d), htel (2 ^ d)]
        have h1 : dyadicPt a b L (j.1 * 2 ^ d) = um m j.castSucc :=
          dyadicPt_refine hab m d (le_of_lt j.2)
        have h2 : dyadicPt a b L (j.1 * 2 ^ d + 2 ^ d) = um m j.succ := by
          have : j.1 * 2 ^ d + 2 ^ d = (j.1 + 1) * 2 ^ d := by ring
          rw [this]; exact dyadicPt_refine hab m d j.2
        rw [h1, h2]
      have hSm_fine : Sm m ω = ∑ i : Fin (2 ^ L),
          (let j : Fin (2 ^ m) := ⟨i.1 / 2 ^ d,
            Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_add]; exact i.2)⟩
           gm m j ω * (W (um L i.succ) ω - W (um L i.castSucc) ω)) := by
        simp only [Sm]
        trans (∑ j : Fin (2 ^ m), ∑ l : Fin (2 ^ d),
          gm m j ω * (W (dyadicPt a b L (j.1 * 2 ^ d + l.1 + 1)) ω -
            W (dyadicPt a b L (j.1 * 2 ^ d + l.1)) ω))
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [hW_tele j, Finset.mul_sum]
        · rw [← Finset.sum_product']
          refine Finset.sum_bij (fun p _ => ⟨p.1.1 * 2 ^ d + p.2.1, by
              have h1 := p.1.2; have h2 := p.2.2
              have : (p.1.1 + 1) * 2 ^ d ≤ 2 ^ m * 2 ^ d := Nat.mul_le_mul_right _ h1
              have hL : 2 ^ L = 2 ^ m * 2 ^ d := pow_add 2 m d
              linarith⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · rintro ⟨j₁, l₁⟩ _ ⟨j₂, l₂⟩ _ heq
            simp only [Fin.mk.injEq] at heq
            have h2d : 0 < 2 ^ d := by positivity
            have hdiv : j₁.1 = j₂.1 := by
              have d1 : (j₁.1 * 2 ^ d + l₁.1) / 2 ^ d = j₁.1 := by
                rw [mul_comm, Nat.mul_add_div h2d, Nat.div_eq_of_lt l₁.2, add_zero]
              have d2 : (j₂.1 * 2 ^ d + l₂.1) / 2 ^ d = j₂.1 := by
                rw [mul_comm, Nat.mul_add_div h2d, Nat.div_eq_of_lt l₂.2, add_zero]
              rw [← d1, heq, d2]
            exact Prod.ext (Fin.ext hdiv) (Fin.ext (Nat.add_left_cancel (by rwa [hdiv] at heq)))
          · intro i _
            have h2d : 0 < 2 ^ d := by positivity
            refine ⟨(⟨i.1 / 2 ^ d, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_add]; exact i.2)⟩,
              ⟨i.1 % 2 ^ d, Nat.mod_lt i.1 h2d⟩), Finset.mem_univ _, Fin.ext ?_⟩
            simp only
            have := Nat.div_add_mod i.1 (2 ^ d)
            linarith [mul_comm (2 ^ d) (i.1 / 2 ^ d)]
          · rintro ⟨j, l⟩ _
            have h2d : 0 < 2 ^ d := by positivity
            have hdiv : (j.1 * 2 ^ d + l.1) / 2 ^ d = j.1 := by
              rw [mul_comm, Nat.mul_add_div h2d, Nat.div_eq_of_lt l.2, add_zero]
            have hj_eq : (⟨(j.1 * 2 ^ d + l.1) / 2 ^ d,
              Nat.div_lt_of_lt_mul (by
                have h1 := j.2; have h2 := l.2
                have h3 : (j.1 + 1) * 2 ^ d ≤ 2 ^ m * 2 ^ d := Nat.mul_le_mul_right _ h1
                have h5 : j.1 * 2 ^ d + 2 ^ d = (j.1 + 1) * 2 ^ d := by ring
                have hlt1 : j.1 * 2 ^ d + l.1 < 2 ^ m * 2 ^ d :=
                  lt_of_lt_of_le (h5 ▸ Nat.add_lt_add_left h2 (j.1 * 2 ^ d)) h3
                rwa [mul_comm (2 ^ d) (2 ^ m)])⟩ : Fin (2 ^ m)) = j := Fin.ext hdiv
            simp only [hj_eq, um, Fin.castSucc_mk, Fin.succ_mk]
      have hA_all : ∀ i : Fin (2 ^ L),
          ω ∈ openSupBelow σ 0 (um L i.castSucc) A ∧
          clampR A (σ (um L i.castSucc) ω) = σ (um L i.castSucc) ω := by
        intro i
        have hit : um L i.castSucc ≤ t :=
          (dyadicPt_le_right hab L (le_of_lt i.2)).trans hbt
        have hltA := (mem_openSupBelow_iff hcσ zero_le A).mp hωA
        refine ⟨(mem_openSupBelow_iff hcσ zero_le A).mpr fun s hs1 hs2 =>
          hltA s hs1 (hs2.trans hit),
          clampR_eq_self (le_of_lt (hltA _ zero_le hit))⟩
      have hD_add : Dsum ω + Sm m ω = Rsum ⟨r, Nat.lt_succ_of_le hr_le⟩ ω := by
        rw [hSm_fine]
        simp only [Dsum]
        rw [← Finset.sum_add_distrib]
        have hterm : ∀ i : Fin (2 ^ L),
            hdiff i ω * (W (um L i.succ) ω - W (um L i.castSucc) ω) +
            gm m ⟨i.1 / 2 ^ d, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_add]; exact i.2)⟩ ω *
              (W (um L i.succ) ω - W (um L i.castSucc) ω) =
            if i.1 < r * 2 ^ d then
              σ (um L i.castSucc) ω * (W (um L i.succ) ω - W (um L i.castSucc) ω)
            else 0 := by
          intro i
          let j : Fin (2 ^ m) := ⟨i.1 / 2 ^ d,
            Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_add]; exact i.2)⟩
          have hlt_iff : i.1 < r * 2 ^ d ↔ j.1 < r :=
            ⟨fun h => Nat.div_lt_of_lt_mul (by rwa [mul_comm]),
             fun h => by
               have h1 := Nat.div_add_mod i.1 (2 ^ d)
               have h2 := Nat.mod_lt i.1 (by positivity : 0 < 2 ^ d)
               have h3 : (i.1 / 2 ^ d + 1) * 2 ^ d ≤ r * 2 ^ d := Nat.mul_le_mul_right _ h
               linarith [mul_comm (2 ^ d) (i.1 / 2 ^ d)]⟩
          by_cases hj : ω ∈ pairAlive X Y q (um m j.castSucc) M
          · have hir : i.1 < r * 2 ^ d := hlt_iff.mpr ((hiff j).mp hj)
            obtain ⟨hmA, hcA⟩ := hA_all i
            have hd_eq : hdiff i ω = σ (um L i.castSucc) ω - clampR R (σ (um m j.castSucc) ω) := by
              dsimp only [hdiff]
              rw [Set.indicator_of_mem hj, Set.indicator_of_mem hmA, hcA]
            have hg_eq : gm m j ω = clampR R (σ (um m j.castSucc) ω) := by
              dsimp only [gm]; rw [Set.indicator_of_mem hj]
            rw [hd_eq, hg_eq, if_pos hir]; ring
          · have hir : ¬ (i.1 < r * 2 ^ d) := fun h => hj ((hiff j).mpr (hlt_iff.mp h))
            have hd_eq : hdiff i ω = 0 := by dsimp only [hdiff]; exact Set.indicator_of_notMem hj _
            have hg_eq : gm m j ω = 0 := by dsimp only [gm]; exact Set.indicator_of_notMem hj _
            rw [hd_eq, hg_eq, if_neg hir]; ring
        simp_rw [hterm, ← Finset.sum_filter]
        simp only [Rsum]
        have hrL : r * 2 ^ d ≤ 2 ^ L := by rw [pow_add]; exact Nat.mul_le_mul_right _ hr_le
        refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun k _ => ⟨⟨k.1, lt_of_lt_of_le k.2 hrL⟩, by simp [k.2], rfl⟩)
          (fun i _ => rfl)
      linarith
    -- Bound P {|Dsum| > ε/3} < η5 by Chebyshev
    have hD_prob : P {ω | ε / 3 < |Dsum ω|} < η5 := by
      have hl2_lt : ∫ ω, (Dsum ω) ^ 2 ∂P < (ε / 3) ^ 2 * η5.toReal :=
        hm₂ m (le_trans (le_max_right _ _) hm) d
      have hD_int : Integrable (fun ω => (Dsum ω) ^ 2) P := by
        -- From martingale_partial_integrable_pow
        have hj_le : ∀ i : Fin (2 ^ L),
            um m (⟨i.1 / 2 ^ d, Nat.div_lt_of_lt_mul
              (by rw [mul_comm, ← pow_add]; exact i.2)⟩ : Fin (2 ^ m)).castSucc ≤
              um L i.castSucc := by
          intro i
          change dyadicPt a b m (i.1 / 2 ^ d) ≤ dyadicPt a b (m + d) i.1
          rw [← dyadicPt_refine hab m d
            (le_of_lt (Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_add]; exact i.2)))]
          exact dyadicPt_mono hab (m + d) (Nat.div_mul_le_self i.1 (2 ^ d)) (le_of_lt i.2)
        have hsm' : ∀ i : Fin (2 ^ L), StronglyMeasurable[F (um L i.castSucc)] (hdiff i) := by
          intro i
          let j : Fin (2 ^ m) := ⟨i.1 / 2 ^ d,
            Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_add]; exact i.2)⟩
          have hqj : q ≤ um m j.castSucc :=
            hqa.trans (by rw [← hum_0 m]; exact hum_mono m (Fin.zero_le _))
          exact ((((continuous_clampR A).comp_stronglyMeasurable (hσ (um L
            i.castSucc)).stronglyMeasurable).sub
            ((continuous_clampR R).comp_stronglyMeasurable
              ((hσ (um m j.castSucc)).stronglyMeasurable.mono (F.mono (hj_le i))))).indicator
            (measurableSet_openSupBelow hσ zero_le A)).indicator
            (F.mono (hj_le i) _ (measurableSet_pairAlive hX hY hqj M))
        have hb' : ∀ i : Fin (2 ^ L), ∀ ω, |hdiff i ω| ≤ 2 * A := by
          intro i ω; simp only [hdiff]
          by_cases h1 : ω ∈ pairAlive X Y q (um m (⟨i.1 / 2 ^ d,
            Nat.div_lt_of_lt_mul (by
              rw [mul_comm, ← pow_add]
              exact i.2)⟩ : Fin (2 ^ m)).castSucc) M
          · rw [Set.indicator_of_mem h1]
            by_cases h2 : ω ∈ openSupBelow σ 0 (um L i.castSucc) A
            · rw [Set.indicator_of_mem h2]
              have := abs_sub (clampR A (σ (um L i.castSucc) ω))
                (clampR R (σ (um m (⟨i.1 / 2 ^ d,
                  Nat.div_lt_of_lt_mul (by
                    rw [mul_comm, ← pow_add]
                    exact i.2)⟩ : Fin (2 ^ m)).castSucc) ω))
              linarith [abs_clampR_le hA_pos.le (σ (um L i.castSucc) ω),
                abs_clampR_le hR (σ (um m (⟨i.1 / 2 ^ d,
                  Nat.div_lt_of_lt_mul (by
                    rw [mul_comm, ← pow_add]
                    exact i.2)⟩ : Fin (2 ^ m)).castSucc) ω)]
            · rw [Set.indicator_of_notMem h2, abs_zero]; positivity
          · rw [Set.indicator_of_notMem h1, abs_zero]; positivity
        exact ((martingale_partial_integrable_pow hW (um L) (hum_mono L) hdiff hsm'
          (by positivity) hb').2 (2 ^ L) le_rfl 2).congr (ae_of_all _ fun ω => by
            simp only [Dsum]; congr 1; exact Finset.sum_congr (by ext i; simp) fun _ _ => rfl)
      have hD_meas : MeasurableSet {ω | ε / 3 < |Dsum ω|} := by
        refine (Finset.measurable_sum Finset.univ fun i _ => ?_).abs measurableSet_Ioi
        let j : Fin (2 ^ m) := ⟨i.1 / 2 ^ d,
          Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_add]; exact i.2)⟩
        have hqj : q ≤ um m j.castSucc :=
          hqa.trans (by rw [← hum_0 m]; exact hum_mono m (Fin.zero_le _))
        have hm_hd : Measurable (hdiff i) :=
          ((((continuous_clampR A).measurable.comp (adapted_measurable hσ _)).sub
            ((continuous_clampR R).measurable.comp (adapted_measurable hσ _))).indicator
            (F.le _ _ (measurableSet_openSupBelow hσ zero_le A))).indicator
            (F.le _ _ (measurableSet_pairAlive hX hY hqj M))
        exact hm_hd.mul ((adapted_measurable hW.1 _).sub (adapted_measurable hW.1 _))
      have hmarkov : (ε / 3) ^ 2 * (P {ω | ε / 3 < |Dsum ω|}).toReal ≤ ∫ ω, (Dsum ω) ^ 2 ∂P := by
        have hi_ind : Integrable ({ω | ε / 3 < |Dsum ω|}.indicator fun _ => (ε / 3) ^ 2) P :=
          (integrable_const _).indicator hD_meas
        have hle := integral_mono hi_ind hD_int fun ω => by
          have hmem_iff : ω ∈ {ω' | ε / 3 < |Dsum ω'|} ↔ ε / 3 < |Dsum ω| := Iff.rfl
          by_cases hω : ω ∈ {ω' | ε / 3 < |Dsum ω'|}
          · rw [Set.indicator_of_mem hω, ← sq_abs (Dsum ω)]
            exact pow_le_pow_left₀ (by positivity) (hmem_iff.mp hω).le 2
          · rw [Set.indicator_of_notMem hω]; exact sq_nonneg _
        rw [integral_indicator_const _ hD_meas, smul_eq_mul, Measure.real, mul_comm] at hle
        exact hle
      have htr_lt : (P {ω | ε / 3 < |Dsum ω|}).toReal < η5.toReal :=
        lt_of_mul_lt_mul_left (hmarkov.trans_lt hl2_lt) (by positivity : 0 ≤ (ε / 3) ^ 2)
      exact (ENNReal.toReal_lt_toReal (measure_ne_top P _)
        (ne_of_lt (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))).mp htr_lt
    -- Bound union over r : Fin (2^m + 1) of P {|Rsum r - (I (dyadicPt r) - I a)| > ε/3} ≤ η5
    have hR_union : P (⋃ r : Fin (2 ^ m + 1),
        {ω | ε / 3 < |Rsum r ω - (I (dyadicPt a b m r.1) ω - I a ω)|}) ≤ η5 := by
      have hper : ∀ r : Fin (2 ^ m + 1),
          P {ω | ε / 3 < |Rsum r ω - (I (dyadicPt a b m r.1) ω - I a ω)|} < ηsub := by
        intro r
        have hr_le : r.1 ≤ 2 ^ m := Nat.le_of_lt_succ r.2
        have hrL : r.1 * 2 ^ d ≤ 2 ^ L := by rw [pow_add]; exact Nat.mul_le_mul_right _ hr_le
        refine hδr_spec r (r.1 * 2 ^ d) (fun i => dyadicPt a b L i.1)
          (fun i j hij => dyadicPt_mono hab L hij ((Nat.le_of_lt_succ j.2).trans hrL))
          (dyadicPt_zero a b L)
          (dyadicPt_refine hab m d hr_le)
          (fun i => ?_)
        rw [← NNReal.coe_lt_coe]
        change ((dyadicPt a b L (i.1 + 1) - dyadicPt a b L i.1 : NNReal) : ℝ) < (δr r : ℝ)
        rw [dyadicPt_step hab L (lt_of_lt_of_le i.2 hrL)]
        exact lt_of_lt_of_le hd_step (NNReal.coe_le_coe.mpr (Finset.inf'_le δr (Finset.mem_univ
          r)))
      calc P (⋃ r : Fin (2 ^ m + 1),
            {ω | ε / 3 < |Rsum r ω - (I (dyadicPt a b m r.1) ω - I a ω)|})
          ≤ ∑ r : Fin (2 ^ m + 1),
              P {ω | ε / 3 < |Rsum r ω - (I (dyadicPt a b m r.1) ω - I a ω)|} :=
            measure_iUnion_fintype_le P _
        _ ≤ ∑ _r : Fin (2 ^ m + 1), ηsub := Finset.sum_le_sum fun r _ => (hper r).le
        _ = η5 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hne0 : (((2 ^ m + 1 : ℕ) : ENNReal)) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
            have hnet : (((2 ^ m + 1 : ℕ) : ENNReal)) ≠ ⊤ := ENNReal.natCast_ne_top _
            have hcast : (((2 ^ m + 1 : ℕ) : ENNReal)) = ((2 ^ m : ℕ) : ENNReal) + 1 := by
              push_cast; rfl
            simp only [ηsub, ← hcast]
            exact ENNReal.mul_div_cancel hne0 hnet
    -- Combine all four pieces
    let Ωg_set : Set Ω := {ω | (Continuous fun r => X r ω) ∧ (Continuous fun r => Y r ω) ∧
      (Continuous fun r => σ r ω) ∧ (Continuous fun r => I r ω)}
    have hΩgc : P Ωg_setᶜ = 0 := mem_ae_iff.mp hΩg
    have hsub : {ω | ε < |Sm m ω - ΔI ω|} ⊆
        Ωg_setᶜ ∪ (openSupBelow σ 0 t A)ᶜ ∪ {ω | ε / 3 < |Dsum ω|} ∪
        (⋃ r : Fin (2 ^ m + 1), {ω | ε / 3 < |Rsum r ω - (I (dyadicPt a b m r.1) ω - I a ω)|}) ∪
        {ω | ε / 3 < |ΔIm m ω - ΔI ω|} := by
      intro ω hω
      simp only [Set.mem_ofPred] at hω
      by_cases hg : ω ∈ Ωg_set
      · by_cases hAω : ω ∈ openSupBelow σ 0 t A
        · obtain ⟨r, hΔr, hRD⟩ := htele ω hg.1 hg.2.1 hg.2.2.1 hAω
          have hid : Sm m ω - ΔI ω =
              -Dsum ω + (Rsum r ω - (I (dyadicPt a b m r.1) ω - I a ω)) + (ΔIm m ω - ΔI ω) := by
            rw [← hRD, hΔr]; ring
          have h1 := abs_add_le (-Dsum ω + (Rsum r ω - (I (dyadicPt a b m r.1) ω - I a ω)))
            (ΔIm m ω - ΔI ω)
          have h2 := abs_add_le (-Dsum ω) (Rsum r ω - (I (dyadicPt a b m r.1) ω - I a ω))
          rw [abs_neg] at h2
          rw [hid] at hω
          by_cases hc1 : ε / 3 < |Dsum ω|
          · exact Or.inl (Or.inl (Or.inr hc1))
          · by_cases hc2 : ε / 3 < |Rsum r ω - (I (dyadicPt a b m r.1) ω - I a ω)|
            · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨r, hc2⟩))
            · refine Or.inr ?_
              change ε / 3 < |ΔIm m ω - ΔI ω|
              linarith [le_of_not_gt hc1, le_of_not_gt hc2]
        · exact Or.inl (Or.inl (Or.inl (Or.inr hAω)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl hg)))
    calc P {ω | ε < |Sm m ω - ΔI ω|}
        ≤ P Ωg_setᶜ + P (openSupBelow σ 0 t A)ᶜ + P {ω | ε / 3 < |Dsum ω|} +
          P (⋃ r : Fin (2 ^ m + 1),
            {ω | ε / 3 < |Rsum r ω - (I (dyadicPt a b m r.1) ω - I a ω)|}) +
          P {ω | ε / 3 < |ΔIm m ω - ΔI ω|} := by
            refine (measure_mono hsub).trans ?_
            refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
            refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
            refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
            exact measure_union_le _ _
      _ ≤ 0 + η5 + η5 + η5 + η5 := by
            rw [hΩgc]
            exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl hnA.le) hD_prob.le)
              hR_union)
              (hm₁ m (le_trans (le_max_left _ _) hm)).le
      _ < η := by rw [zero_add]; exact h4η5_lt
  -- Pass (1), (2), (3) from Sm to ΔI via stopped_ito_moments_of_prob!
  exact stopped_ito_moments_of_prob hqa hab hab_lt hbt hR hσR hX hXc hY hYc hσ hσc
    hξm hCξ hξb hΔI_aem hSm_aem hSm_4 hSm_mom hprob

/-! ## Section 4: Stopped 1D `C^{1,2}` Itô expectation formula -/

private lemma c2_taylor_rem {g g' g'' : ℝ → ℝ}
    (hg : ∀ z, HasDerivAt g (g' z) z) (hg' : ∀ z, HasDerivAt g' (g'' z) z)
    {x y C : ℝ} (hC : 0 ≤ C) (hbd : ∀ z ∈ Set.uIcc x y, |g'' z - g'' x| ≤ C) :
    |g y - g x - g' x * (y - x) - (1 / 2) * g'' x * (y - x) ^ 2| ≤ C * (y - x) ^ 2 := by
  let h : ℝ → ℝ := fun z => g z - g x - g' x * (z - x) - (1 / 2) * g'' x * (z - x) ^ 2
  let h' : ℝ → ℝ := fun z => g' z - g' x - g'' x * (z - x)
  have hh' : ∀ z, HasDerivAt h' (g'' z - g'' x) z := fun z => by
    have d1 : HasDerivAt (fun w => g' w - g' x) (g'' z) z := by
      simpa using (hg' z).sub_const (g' x)
    have d2 : HasDerivAt (fun w => g'' x * (w - x)) (g'' x) z := by
      simpa using ((hasDerivAt_id z).sub_const x).const_mul (g'' x)
    exact d1.sub d2
  have hh : ∀ z, HasDerivAt h (h' z) z := fun z => by
    have d1 : HasDerivAt (fun w => g w - g x) (g' z) z := by
      simpa using (hg z).sub_const (g x)
    have d2 : HasDerivAt (fun w => g' x * (w - x)) (g' x) z := by
      simpa using ((hasDerivAt_id z).sub_const x).const_mul (g' x)
    have d3 : HasDerivAt (fun w => (1 / 2) * g'' x * (w - x) ^ 2) (g'' x * (z - x)) z := by
      have dp : HasDerivAt (fun w => (1 / 2) * g'' x * (w - x) ^ 2)
          ((1 / 2) * g'' x * (((2 : ℕ) : ℝ) * (z - x) ^ (2 - 1) * 1)) z :=
        (((hasDerivAt_id z).sub_const x).pow 2).const_mul ((1 / 2) * g'' x)
      have heq : (1 / 2) * g'' x * (((2 : ℕ) : ℝ) * (z - x) ^ (2 - 1) * 1) =
          g'' x * (z - x) := by push_cast; ring
      rwa [heq] at dp
    exact (d1.sub d2).sub d3
  have hx_mem : x ∈ Set.uIcc x y := Set.left_mem_uIcc
  have hy_mem : y ∈ Set.uIcc x y := Set.right_mem_uIcc
  have h'_bound : ∀ z ∈ Set.uIcc x y, ‖h' z‖ ≤ C * |y - x| := by
    intro z hz
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := h') (f' := fun w => g'' w - g'' x) (s := Set.uIcc x y) (C := C)
      (fun w _ => (hh' w).hasDerivWithinAt)
      (fun w hw => by rw [Real.norm_eq_abs]; exact hbd w hw)
      (convex_uIcc x y) hx_mem hz
    have hzx : |z - x| ≤ |y - x| := by
      rcases le_total x y with hxy | hyx
      · rw [Set.uIcc_of_le hxy] at hz
        rw [abs_of_nonneg (sub_nonneg.mpr hz.1), abs_of_nonneg (sub_nonneg.mpr hxy)]
        linarith [hz.2]
      · rw [Set.uIcc_of_ge hyx] at hz
        rw [abs_of_nonpos (sub_nonpos.mpr hz.2), abs_of_nonpos (sub_nonpos.mpr hyx)]
        linarith [hz.1]
    have h'x : h' x = 0 := by simp [h']
    rw [h'x, sub_zero, Real.norm_eq_abs] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left hzx hC)
  have hmvt2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := h) (f' := h') (s := Set.uIcc x y) (C := C * |y - x|)
    (fun z _ => (hh z).hasDerivWithinAt) h'_bound (convex_uIcc x y) hx_mem hy_mem
  have hx0 : h x = 0 := by simp [h]
  rw [hx0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt2
  calc |h y| ≤ C * |y - x| * |y - x| := hmvt2
    _ = C * |y - x| ^ 2 := by ring
    _ = C * (y - x) ^ 2 := by rw [sq_abs]

private lemma aemeasurable_stopped_eval {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {U : NNReal → Ω → ℝ}
    (hUm : ∀ r, Measurable (U r)) (hUc : ∀ᵐ ω ∂P, Continuous fun r => U r ω)
    {t : NNReal} {σt : Ω → NNReal} (hσm : AEMeasurable σt P) (hσle : ∀ ω, σt ω ≤ t) :
    AEStronglyMeasurable (fun ω => U (σt ω) ω) P := by
  let approx : ℕ → Ω → ℝ := fun n ω =>
    ∑ k ∈ Finset.range (2 ^ n),
      (Set.Ioc (dyadicPt 0 t n k) (dyadicPt 0 t n (k + 1))).indicator
        (fun _ => U (dyadicPt 0 t n (k + 1)) ω) (σt ω) +
      ({(0 : NNReal)} : Set NNReal).indicator (fun _ => U 0 ω) (σt ω)
  have happ : ∀ n, AEStronglyMeasurable (approx n) P := fun n =>
    (Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
      (hUm _).aestronglyMeasurable.indicator₀ (hσm.nullMeasurable measurableSet_Ioc)).add
      ((hUm 0).aestronglyMeasurable.indicator₀ (hσm.nullMeasurable (measurableSet_singleton 0)))
  have htend : ∀ᵐ ω ∂P, Tendsto (fun n => approx n ω) atTop (nhds (U (σt ω) ω)) := by
    filter_upwards [hUc] with ω hcU
    set s := σt ω
    have hst : s ≤ t := hσle ω
    by_cases hs0 : s = 0
    · refine tendsto_const_nhds.congr fun n => ?_
      simp only [approx]
      have h0 : ∑ k ∈ Finset.range (2 ^ n),
          (Set.Ioc (dyadicPt 0 t n k) (dyadicPt 0 t n (k + 1))).indicator
            (fun _ => U (dyadicPt 0 t n (k + 1)) ω) s = 0 :=
        Finset.sum_eq_zero fun k _ => Set.indicator_of_notMem
          (fun h => not_lt_of_ge zero_le (hs0 ▸ h.1)) _
      rw [h0, zero_add]; change U s ω =
        ({(0 : NNReal)} : Set NNReal).indicator (fun _ => U 0 ω) s; rw [hs0,
          Set.indicator_of_mem (Set.mem_singleton _)]
    · have hspos : 0 < s := pos_iff_ne_zero.mpr hs0
      have hex : ∀ n : ℕ, ∃ k < 2 ^ n,
          s ∈ Set.Ioc (dyadicPt 0 t n k) (dyadicPt 0 t n (k + 1)) ∧
          approx n ω = U (dyadicPt 0 t n (k + 1)) ω := by
        intro n
        have hcov : ∃ k < 2 ^ n, s ≤ dyadicPt 0 t n (k + 1) :=
          ⟨2 ^ n - 1, Nat.sub_lt (by positivity) Nat.one_pos, by
            rw [Nat.sub_add_cancel (Nat.one_le_pow n 2 (by norm_num)),
              dyadicPt_last zero_le n]; exact hst⟩
        let k₀ := Nat.find hcov
        obtain ⟨hk₀_lt, hk₀_le⟩ := Nat.find_spec hcov
        have hk₀_gt : dyadicPt 0 t n k₀ < s := by
          cases hk : k₀ with
          | zero => simpa [dyadicPt_zero] using hspos
          | succ j =>
            have hj_lt : j < k₀ := by omega
            have hnot := Nat.find_min hcov hj_lt
            exact lt_of_not_ge fun hle => hnot ⟨lt_trans hj_lt hk₀_lt, hle⟩
        refine ⟨k₀, hk₀_lt, ⟨hk₀_gt, hk₀_le⟩, ?_⟩
        have hnot0 : s ∉ ({(0 : NNReal)} : Set NNReal) := fun h => hs0 (Set.mem_singleton_iff.mp h)
        dsimp only [approx]
        rw [Set.indicator_of_notMem hnot0, add_zero, Finset.sum_eq_single k₀]
        · exact Set.indicator_of_mem (⟨hk₀_gt,
          hk₀_le⟩ : s ∈ Set.Ioc _ _) (fun _ => U (dyadicPt 0 t n (k₀ + 1)) ω)
        · intro k hk hne
          refine Set.indicator_of_notMem (fun hm => ?_) _
          have hk_lt : k < 2 ^ n := Finset.mem_range.mp hk
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact not_lt_of_ge (hm.2.trans (dyadicPt_mono zero_le n
              (Nat.succ_le_of_lt hlt) (le_of_lt hk₀_lt))) hk₀_gt
          · exact not_lt_of_ge (hk₀_le.trans (dyadicPt_mono zero_le n
              (Nat.succ_le_of_lt hgt) (le_of_lt hk_lt))) hm.1
        · intro hn; exact absurd (Finset.mem_range.mpr hk₀_lt) hn
      choose kn hkn_lt hkn_mem hkn_eq using hex
      have hkn_t : Tendsto (fun n => dyadicPt 0 t n (kn n + 1)) atTop (nhds s) := by
        rw [← NNReal.tendsto_coe, Metric.tendsto_atTop]
        intro ε hε
        have h0 : Tendsto (fun n : ℕ => (t : ℝ) * (1 / 2 : ℝ) ^ n) atTop (nhds 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤
            1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (t : ℝ)
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h0 ε hε
        refine ⟨N, fun n hn => ?_⟩
        have hm := hkn_mem n
        have h1 : (s : ℝ) ≤ (dyadicPt 0 t n (kn n + 1) : ℝ) := NNReal.coe_le_coe.mpr hm.2
        have h2 : (dyadicPt 0 t n (kn n) : ℝ) < (s : ℝ) := NNReal.coe_lt_coe.mpr hm.1
        have hstep := dyadicPt_step (zero_le : (0 : NNReal) ≤ t) n (hkn_lt n)
        rw [NNReal.coe_sub (dyadicPt_mono zero_le n (Nat.le_succ _) (hkn_lt n)),
          NNReal.coe_zero, sub_zero] at hstep
        have hlt_s : (t : ℝ) / (2 ^ n : ℝ) < ε := by
          have := hN n hn
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
          have heq : (t : ℝ) / (2 ^ n : ℝ) = (t : ℝ) * (1 / 2 : ℝ) ^ n := by
            rw [one_div, inv_pow, div_eq_mul_inv]
          linarith
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)]
        linarith
      exact (hcU.continuousAt.tendsto.comp hkn_t).congr fun n => (hkn_eq n).symm
  exact aestronglyMeasurable_of_tendsto_ae atTop happ htend

private lemma aestronglyMeasurable_stopped_rintegral {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {G : ℝ → Ω → ℝ}
    (hGm : ∀ r : ℝ, Measurable (G r))
    (hGc : ∀ᵐ ω ∂P, Continuous fun r : ℝ => G r ω)
    {a b : NNReal} (hab : a ≤ b)
    {σ₁ σ₂ : Ω → NNReal} (hσ₁ : AEMeasurable σ₁ P) (hσ₂ : AEMeasurable σ₂ P)
    (hbd : ∀ ω, a ≤ σ₁ ω ∧ σ₁ ω ≤ σ₂ ω ∧ σ₂ ω ≤ b) :
    AEStronglyMeasurable (fun ω => ∫ r in (σ₁ ω : ℝ)..(σ₂ ω : ℝ), G r ω) P := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have hzero : ∀ ω, ∫ r in (σ₁ ω : ℝ)..(σ₂ ω : ℝ), G r ω = 0 := fun ω => by
      obtain ⟨h1, _, h3⟩ := hbd ω
      have he1 : σ₁ ω = a := le_antisymm (le_trans (hbd ω).2.1 h3) h1
      have he2 : σ₂ ω = a := le_antisymm h3 (h1.trans (hbd ω).2.1)
      simp [he1, he2]
    simpa [hzero] using (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Ω => (0 : ℝ))
      P)
  · let rsum (n : ℕ) (ω : Ω) : ℝ :=
      ∑ k ∈ Finset.range (2 ^ n),
        (max (0 : ℝ) (min (σ₂ ω : ℝ) (dyadicPt a b n (k + 1) : ℝ) -
          max (σ₁ ω : ℝ) (dyadicPt a b n k : ℝ))) * G (dyadicPt a b n k : ℝ) ω
    have hrsum_m : ∀ n, AEStronglyMeasurable (rsum n) P := fun n => by
      refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
      have hc1 : AEMeasurable (fun ω => (σ₁ ω : ℝ)) P :=
        NNReal.continuous_coe.measurable.comp_aemeasurable hσ₁
      have hc2 : AEMeasurable (fun ω => (σ₂ ω : ℝ)) P :=
        NNReal.continuous_coe.measurable.comp_aemeasurable hσ₂
      have hlen : AEMeasurable (fun ω => max (0 : ℝ)
          (min (σ₂ ω : ℝ) (dyadicPt a b n (k + 1) : ℝ) -
            max (σ₁ ω : ℝ) (dyadicPt a b n k : ℝ))) P :=
        aemeasurable_const.max ((hc2.min aemeasurable_const).sub (hc1.max aemeasurable_const))
      exact hlen.aestronglyMeasurable.mul (hGm _).aestronglyMeasurable
    have hrsum_t : ∀ᵐ ω ∂P,
        Tendsto (fun n => rsum n ω) atTop (nhds (∫ r in (σ₁ ω : ℝ)..(σ₂ ω : ℝ), G r ω)) := by
      filter_upwards [hGc] with ω hcG
      obtain ⟨h1, h12, h2⟩ := hbd ω
      have h1' : (a : ℝ) ≤ (σ₁ ω : ℝ) := NNReal.coe_le_coe.mpr h1
      have h12' : (σ₁ ω : ℝ) ≤ (σ₂ ω : ℝ) := NNReal.coe_le_coe.mpr h12
      have h2' : (σ₂ ω : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.mpr h2
      have hba_pos : (0 : ℝ) < (b : ℝ) - (a : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hab_lt)
      have huc := isCompact_Icc.uniformContinuousOn_of_continuous
        (s := Set.Icc (a : ℝ) (b : ℝ)) hcG.continuousOn
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc
        (ε / (2 * ((b : ℝ) - (a : ℝ)))) (by positivity)
      have h0 : Tendsto (fun n : ℕ => ((b : ℝ) - (a : ℝ)) * (1 / 2 : ℝ) ^ n) atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤
          1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ((b : ℝ) - (a : ℝ))
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h0 δ hδ
      refine ⟨N, fun n hn => ?_⟩
      have hstep_lt : ((b : ℝ) - (a : ℝ)) / (2 ^ n : ℝ) < δ := by
        have := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
        have heq : ((b : ℝ) - (a : ℝ)) / (2 ^ n : ℝ) = ((b : ℝ) - (a : ℝ)) * (1 / 2 : ℝ) ^ n := by
          rw [one_div, inv_pow, div_eq_mul_inv]
        linarith
      let cl (k : ℕ) : ℝ := min (σ₂ ω : ℝ) (max (σ₁ ω : ℝ) (dyadicPt a b n k : ℝ))
      have hcl_0 : cl 0 = (σ₁ ω : ℝ) := by
        simp [cl, dyadicPt_zero, max_eq_left h1', min_eq_right h12']
      have hcl_last : cl (2 ^ n) = (σ₂ ω : ℝ) := by
        simp only [cl, dyadicPt_last hab n, max_eq_right (h12'.trans h2'), min_eq_left h2']
      have hcl_mono : ∀ k < 2 ^ n, cl k ≤ cl (k + 1) := fun k hk =>
        min_le_min_left _ (max_le_max_left _
          (NNReal.coe_le_coe.mpr (dyadicPt_mono hab n (Nat.le_succ k) hk)))
      have hlen_eq : ∀ k < 2 ^ n,
          max (0 : ℝ) (min (σ₂ ω : ℝ) (dyadicPt a b n (k + 1) : ℝ) -
            max (σ₁ ω : ℝ) (dyadicPt a b n k : ℝ)) = cl (k + 1) - cl k := by
        intro k hk
        set pk : ℝ := (dyadicPt a b n k : ℝ)
        set pk1 : ℝ := (dyadicPt a b n (k + 1) : ℝ)
        have hpk : pk ≤ pk1 := NNReal.coe_le_coe.mpr (dyadicPt_mono hab n (Nat.le_succ k) hk)
        simp only [cl]
        by_cases c1 : (σ₂ ω : ℝ) ≤ pk
        · rw [max_eq_right (h12'.trans c1), max_eq_right (h12'.trans (c1.trans hpk)),
            min_eq_left c1, min_eq_left (c1.trans hpk), sub_self]
          exact max_eq_left (by linarith)
        · by_cases c2 : pk1 ≤ (σ₁ ω : ℝ)
          · rw [max_eq_left (hpk.trans c2), max_eq_left c2, min_eq_right h12', sub_self]
            exact max_eq_left (by linarith [min_le_right (σ₂ ω : ℝ) pk1])
          · have hlo : max (σ₁ ω : ℝ) pk ≤ min (σ₂ ω : ℝ) pk1 :=
              max_le (le_min h12' (le_of_not_ge c2)) (le_min (le_of_not_ge c1) hpk)
            have he1 : min (σ₂ ω : ℝ) (max (σ₁ ω : ℝ) pk1) = min (σ₂ ω : ℝ) pk1 := by
              rw [max_eq_right (le_of_not_ge c2)]
            have he2 : min (σ₂ ω : ℝ) (max (σ₁ ω : ℝ) pk) = max (σ₁ ω : ℝ) pk :=
              min_eq_right (max_le h12' (le_of_not_ge c1))
            rw [he1, he2, max_eq_right (sub_nonneg.mpr hlo)]
      have hsplit : ∫ r in (σ₁ ω : ℝ)..(σ₂ ω : ℝ), G r ω =
          ∑ k ∈ Finset.range (2 ^ n), ∫ r in cl k..cl (k + 1), G r ω := by
        have : ∀ m ≤ 2 ^ n, ∫ r in cl 0..cl m, G r ω =
            ∑ k ∈ Finset.range m, ∫ r in cl k..cl (k + 1), G r ω := by
          intro m; induction m with
          | zero => intro _; simp
          | succ m ih =>
            intro hm
            rw [Finset.sum_range_succ, ← ih (le_of_lt hm),
              intervalIntegral.integral_add_adjacent_intervals
                (hcG.intervalIntegrable _ _) (hcG.intervalIntegrable _ _)]
        simpa [hcl_0, hcl_last] using this (2 ^ n) le_rfl
      have hrsum_int : rsum n ω =
          ∑ k ∈ Finset.range (2 ^ n), ∫ r in cl k..cl (k + 1), G (dyadicPt a b n k : ℝ) ω := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hlen_eq k (Finset.mem_range.mp hk), intervalIntegral.integral_const, smul_eq_mul]
      rw [Real.dist_eq, hrsum_int, hsplit, ← Finset.sum_sub_distrib]
      refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
      have hper : ∀ k ∈ Finset.range (2 ^ n),
          |(∫ r in cl k..cl (k + 1), G (dyadicPt a b n k : ℝ) ω) -
            (∫ r in cl k..cl (k + 1), G r ω)| ≤
          (cl (k + 1) - cl k) * (ε / (2 * ((b : ℝ) - (a : ℝ)))) := by
        intro k hk
        have hk_lt : k < 2 ^ n := Finset.mem_range.mp hk
        have hle_k := hcl_mono k hk_lt
        rcases eq_or_lt_of_le hle_k with heq_k | hlt_k
        · simp [heq_k]
        · rw [← intervalIntegral.integral_sub intervalIntegrable_const (hcG.intervalIntegrable _
          _)]
          have hbd_k := intervalIntegral.norm_integral_le_of_norm_le_const
            (a := cl k) (b := cl (k + 1)) (C := ε / (2 * ((b : ℝ) - (a : ℝ))))
            (f := fun r => G (dyadicPt a b n k : ℝ) ω - G r ω) fun r hr => by
              rw [Set.uIoc_of_le hle_k] at hr
              have hpk_le : (dyadicPt a b n k : ℝ) ≤ cl k := by
                have hc_lt : (dyadicPt a b n k : ℝ) < (σ₂ ω : ℝ) := by
                  by_contra hge
                  have hge' := le_of_not_gt hge
                  have hc1 : cl k = (σ₂ ω : ℝ) :=
                    min_eq_left (hge'.trans (le_max_right _ _))
                  have hc2 : cl (k + 1) = (σ₂ ω : ℝ) := min_eq_left ((hge'.trans
                    (NNReal.coe_le_coe.mpr (dyadicPt_mono hab n (Nat.le_succ k) hk_lt))).trans
                    (le_max_right _ _))
                  linarith
                exact le_min hc_lt.le (le_max_right _ _)
              have hcl1_le : cl (k + 1) ≤ (dyadicPt a b n (k + 1) : ℝ) := by
                have hc_gt : (σ₁ ω : ℝ) < (dyadicPt a b n (k + 1) : ℝ) := by
                  by_contra hle'
                  have hle'' := le_of_not_gt hle'
                  have hc2 : cl (k + 1) = (σ₁ ω : ℝ) := by
                    simp [cl, max_eq_left hle'', min_eq_right h12']
                  have hc1 : cl k = (σ₁ ω : ℝ) := by
                    simp [cl, max_eq_left ((NNReal.coe_le_coe.mpr
                      (dyadicPt_mono hab n (Nat.le_succ k) hk_lt)).trans hle''), min_eq_right h12']
                  linarith
                exact (min_le_right _ _).trans (max_le hc_gt.le le_rfl)
              have hstep_k : (dyadicPt a b n (k + 1) : ℝ) - (dyadicPt a b n k : ℝ) =
                  ((b : ℝ) - (a : ℝ)) / (2 ^ n : ℝ) := by
                rw [← NNReal.coe_sub (dyadicPt_mono hab n (Nat.le_succ k) hk_lt)]
                exact dyadicPt_step hab n hk_lt
              have hpk_a : (a : ℝ) ≤ (dyadicPt a b n k : ℝ) := NNReal.coe_le_coe.mpr
                (by exact dyadicPt_ge_left hab n hk_lt.le)
              have hpk1_b : (dyadicPt a b n (k + 1) : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.mpr
                (by exact dyadicPt_le_right hab n hk_lt)
              have hd : dist (dyadicPt a b n k : ℝ) r < δ := by
                rw [Real.dist_eq, abs_of_nonpos (by linarith [hr.1]), neg_sub]
                linarith [hr.2]
              exact (hδ_uc _ ⟨hpk_a, (NNReal.coe_le_coe.mpr
                (dyadicPt_mono hab n (Nat.le_succ k) hk_lt)).trans hpk1_b⟩
                r ⟨hpk_a.trans (hpk_le.trans hr.1.le), hr.2.trans (hcl1_le.trans hpk1_b)⟩ hd).le
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle_k), mul_comm] at hbd_k
          exact hbd_k
      have htel : ∑ k ∈ Finset.range (2 ^ n), (cl (k + 1) - cl k) = (σ₂ ω : ℝ) - (σ₁ ω : ℝ) := by
        have : ∀ m : ℕ, ∑ k ∈ Finset.range m, (cl (k + 1) - cl k) = cl m - cl 0 := by
          intro m; induction m with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, ih]; ring
        rw [this, hcl_last, hcl_0]
      calc ∑ k ∈ Finset.range (2 ^ n), _
          ≤ ∑ k ∈ Finset.range (2 ^ n), (cl (k + 1) - cl k) * (ε / (2 * ((b : ℝ) - (a : ℝ)))) :=
            Finset.sum_le_sum hper
        _ = ((σ₂ ω : ℝ) - (σ₁ ω : ℝ)) * (ε / (2 * ((b : ℝ) - (a : ℝ)))) := by
            rw [← Finset.sum_mul, htel]
        _ ≤ ((b : ℝ) - (a : ℝ)) * (ε / (2 * ((b : ℝ) - (a : ℝ)))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε / 2 := by
            have hne : (b : ℝ) - (a : ℝ) ≠ 0 := hba_pos.ne'
            field_simp
        _ < ε := half_lt_self hε
    exact aestronglyMeasurable_of_tendsto_ae atTop hrsum_m hrsum_t

private lemma finset_integral_decomp6 {Ω : Type u} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (s : Finset ℕ) (f1 f2 f3 f4 f4' f5 f6 : ℕ → Ω → ℝ)
    (i1 : ∀ k ∈ s, Integrable (f1 k) P) (i2 : ∀ k ∈ s, Integrable (f2 k) P)
    (i3 : ∀ k ∈ s, Integrable (f3 k) P) (i4 : ∀ k ∈ s, Integrable (f4 k) P)
    (i4' : ∀ k ∈ s, Integrable (f4' k) P) (i5 : ∀ k ∈ s, Integrable (f5 k) P)
    (i6 : ∀ k ∈ s, Integrable (f6 k) P)
    (h3 : ∀ k ∈ s, ∫ ω, f3 k ω ∂P = 0)
    (h4 : ∀ k ∈ s, ∫ ω, f4 k ω ∂P = ∫ ω, f4' k ω ∂P)
    {lhs : Ω → ℝ}
    (hlhs : ∫ ω, lhs ω ∂P =
      ∫ ω, (∑ k ∈ s, (f1 k ω + f2 k ω + f3 k ω + f4 k ω + f5 k ω + f6 k ω)) ∂P) :
    ∫ ω, lhs ω ∂P =
      (∫ ω, (∑ k ∈ s, f1 k ω) ∂P) + (∫ ω, (∑ k ∈ s, f2 k ω) ∂P) +
      (∫ ω, (∑ k ∈ s, f4' k ω) ∂P) + (∑ k ∈ s, ∫ ω, f5 k ω ∂P) +
      (∑ k ∈ s, ∫ ω, f6 k ω ∂P) := by
  rw [hlhs, integral_finsetSum s
    (f := fun k ω => f1 k ω + f2 k ω + f3 k ω + f4 k ω + f5 k ω + f6 k ω) fun k hk =>
    (((((i1 k hk).add (i2 k hk)).add (i3 k hk)).add (i4 k hk)).add (i5 k hk)).add (i6 k hk)]
  have hsp : ∀ k ∈ s, ∫ ω, (f1 k ω + f2 k ω + f3 k ω + f4 k ω + f5 k ω + f6 k ω) ∂P =
      (∫ ω, f1 k ω ∂P) + (∫ ω, f2 k ω ∂P) + (∫ ω, f4' k ω ∂P) +
      (∫ ω, f5 k ω ∂P) + (∫ ω, f6 k ω ∂P) := by
    intro k hk
    rw [integral_add (f := fun ω => f1 k ω + f2 k ω + f3 k ω + f4 k ω + f5 k ω)
        (((((i1 k hk).add (i2 k hk)).add (i3 k hk)).add (i4 k hk)).add (i5 k hk)) (i6 k hk),
      integral_add (f := fun ω => f1 k ω + f2 k ω + f3 k ω + f4 k ω)
        ((((i1 k hk).add (i2 k hk)).add (i3 k hk)).add (i4 k hk)) (i5 k hk),
      integral_add (f := fun ω => f1 k ω + f2 k ω + f3 k ω)
        (((i1 k hk).add (i2 k hk)).add (i3 k hk)) (i4 k hk),
      integral_add (f := fun ω => f1 k ω + f2 k ω) ((i1 k hk).add (i2 k hk)) (i3 k hk),
      integral_add (i1 k hk) (i2 k hk), h3 k hk, h4 k hk]
    ring
  rw [Finset.sum_congr rfl hsp, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← integral_finsetSum s i1, ← integral_finsetSum s i2, ← integral_finsetSum s i4']

private lemma stopped_ito_frozen_tendsto {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y Z : NNReal → Ω → ℝ}
    (hXc : ∀ᵐ ω ∂P, Continuous fun r => X r ω)
    (hYc : ∀ᵐ ω ∂P, Continuous fun r => Y r ω)
    (hZeq : ∀ r ω, Z r ω = Y r ω - X r ω)
    {q u₀ t : NNReal} (hqu : q ≤ u₀) (hqt : q ≤ t) (M R : ℝ)
    {B : Set Ω}
    (T : ℝ) (hT_pos : 0 < T) (hT_eq : T = (u₀ : ℝ) - (q : ℝ))
    (g : ℝ → ℝ → ℝ) (hgc : Continuous g.uncurry) (Cg : ℝ) (hCg : 0 ≤ Cg)
    (_hCg_b : ∀ p ∈ Set.Icc (q : ℝ) (u₀ : ℝ) ×ˢ Set.Icc (-R) R, |g p.1 p.2| ≤ Cg)
    (H : NNReal → Ω → ℝ) (CH : ℝ) (hCH : 0 ≤ CH)
    (hHc : ∀ᵐ ω ∂P, Continuous fun r => H r ω)
    (hHb : ∀ ω, (Continuous fun r => X r ω) → (Continuous fun r => Y r ω) →
      q < pairExit X Y q t M ω → ∀ r : NNReal, q ≤ r →
        r ≤ min u₀ (pairExit X Y q t M ω) → |H r ω| ≤ CH)
    (ξg : ℕ → ℕ → Ω → ℝ)
    (hξg_int : ∀ n k, k < 2 ^ n →
      AEStronglyMeasurable (fun ω =>
        ξg n k ω * ∫ r in ((min (dyadicPt q u₀ n k) (pairExit X Y q t M ω) : NNReal) : ℝ)..
          ((min (dyadicPt q u₀ n (k + 1)) (pairExit X Y q t M ω) : NNReal) : ℝ),
          H (Real.toNNReal r) ω) P)
    (hξg_b : ∀ n k, k < 2 ^ n → ∀ ω, |ξg n k ω| ≤ Cg)
    (hξg_eq : ∀ n k, k < 2 ^ n → ∀ ω,
      (Continuous fun r => X r ω) → (Continuous fun r => Y r ω) →
      (dyadicPt q u₀ n k < pairExit X Y q t M ω →
        ξg n k ω = B.indicator (fun ω' =>
          g ((min (dyadicPt q u₀ n k) (pairExit X Y q t M ω') : NNReal) : ℝ)
            (Z (min (dyadicPt q u₀ n k) (pairExit X Y q t M ω')) ω')) ω) ∧
      (pairExit X Y q t M ω ≤ dyadicPt q u₀ n k → ξg n k ω = 0)) :
    Tendsto (fun n => ∫ ω, (∑ k ∈ Finset.range (2 ^ n),
      ξg n k ω * ∫ r in ((min (dyadicPt q u₀ n k) (pairExit X Y q t M ω) : NNReal) : ℝ)..
        ((min (dyadicPt q u₀ n (k + 1)) (pairExit X Y q t M ω) : NNReal) : ℝ),
        H (Real.toNNReal r) ω) ∂P)
      atTop (nhds (∫ ω, B.indicator (fun ω' =>
        ∫ r in (q : ℝ)..((min u₀ (pairExit X Y q t M ω') : NNReal) : ℝ),
          g r (Z (Real.toNNReal r) ω') * H (Real.toNNReal r) ω') ω ∂P)) := by
  let τ : Ω → NNReal := pairExit X Y q t M
  let τ' : Ω → NNReal := fun ω => min u₀ (τ ω)
  let tk (n k : ℕ) : NNReal := dyadicPt q u₀ n k
  let sk (n k : ℕ) (ω : Ω) : NNReal := min (tk n k) (τ ω)
  let hn (n : ℕ) : ℝ := T / (2 ^ n : ℝ)
  have hhn_pos : ∀ n, 0 < hn n := fun n => div_pos hT_pos (by positivity)
  have hhn_tend : Tendsto hn atTop (nhds 0) := by
    have heq : hn = fun n : ℕ => T * (1 / 2 : ℝ) ^ n := by
      ext n; dsimp only [hn]; rw [one_div, inv_pow, div_eq_mul_inv]
    rw [heq]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul T
  have hsk_b : ∀ n k, k < 2 ^ n → ∀ ω,
      q ≤ sk n k ω ∧ sk n k ω ≤ sk n (k + 1) ω ∧ sk n (k + 1) ω ≤ τ' ω ∧
      (sk n (k + 1) ω : ℝ) - (sk n k ω : ℝ) ≤ hn n := by
    intro n k hk ω
    have hm : tk n k ≤ tk n (k + 1) := dyadicPt_mono hqu n (Nat.le_succ k) hk
    refine ⟨le_min (dyadicPt_ge_left hqu n hk.le) (pairExit_mem_Icc X Y hqt M ω).1,
      min_le_min_right _ hm, min_le_min_right _ (dyadicPt_le_right hqu n hk), ?_⟩
    have hst : (tk n (k + 1) : ℝ) - (tk n k : ℝ) = hn n := by
      rw [← NNReal.coe_sub hm, dyadicPt_step hqu n hk, ← hT_eq]
    have e1 : (sk n (k + 1) ω : ℝ) = min (tk n (k + 1) : ℝ) (τ ω : ℝ) := rfl
    have e2 : (sk n k ω : ℝ) = min (tk n k : ℝ) (τ ω : ℝ) := rfl
    rw [e1, e2]
    by_cases hc : (τ ω : ℝ) ≤ (tk n k : ℝ)
    · rw [min_eq_right hc, min_eq_right (hc.trans (by linarith [hhn_pos n]))]; linarith [hhn_pos n]
    · have m2 : min (tk n k : ℝ) (τ ω : ℝ) = (tk n k : ℝ) := min_eq_left (le_of_not_ge hc)
      linarith [min_le_left (tk n (k + 1) : ℝ) (τ ω : ℝ)]
  refine tendsto_integral_of_dominated_convergence (fun _ => T * (Cg * CH))
    (fun n => Finset.aestronglyMeasurable_fun_sum _ fun k hk =>
      hξg_int n k (Finset.mem_range.mp hk))
    (integrable_const _)
    (fun n => by
      filter_upwards [hXc, hYc] with ω hcX hcY
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hper : ∀ k ∈ Finset.range (2 ^ n),
          |ξg n k ω * ∫ r in (sk n k ω : ℝ)..(sk n (k + 1) ω : ℝ), H (Real.toNNReal r) ω| ≤
          hn n * (Cg * CH) := by
        intro k hk
        have hk_lt := Finset.mem_range.mp hk
        obtain ⟨hq0, hs01, hs1t, hlen⟩ := hsk_b n k hk_lt ω
        by_cases hlt : tk n k < τ ω
        · have hpos : q < τ ω := lt_of_le_of_lt (dyadicPt_ge_left hqu n hk_lt.le) hlt
          rw [abs_mul]
          have hle_s := NNReal.coe_le_coe.mpr hs01
          have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
            (a := (sk n k ω : ℝ)) (b := (sk n (k + 1) ω : ℝ)) (C := CH)
            (f := fun r => H (Real.toNNReal r) ω) fun r hr => by
              rw [Set.uIoc_of_le hle_s] at hr
              rw [Real.norm_eq_abs]
              have hq0' := NNReal.coe_le_coe.mpr hq0
              have hnn : 0 ≤ r := le_trans (NNReal.coe_nonneg q) (hq0'.trans hr.1.le)
              exact hHb ω hcX hcY hpos _
                (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hnn]; exact hq0'.trans hr.1.le)
                (by
                  rw [Real.toNNReal_le_iff_le_coe]
                  exact hr.2.trans (NNReal.coe_le_coe.mpr hs1t))
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle_s)] at hbd
          have h1 := mul_le_mul (hξg_b n k hk_lt ω)
            (hbd.trans (mul_le_mul_of_nonneg_left hlen hCH)) (abs_nonneg _) hCg
          linarith
        · rw [(hξg_eq n k hk_lt ω hcX hcY).2 (le_of_not_gt hlt), zero_mul, abs_zero]; positivity
      calc ∑ k ∈ Finset.range (2 ^ n), _
          ≤ ∑ _k ∈ Finset.range (2 ^ n), hn n * (Cg * CH) := Finset.sum_le_sum hper
        _ = T * (Cg * CH) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
            dsimp only [hn]
            have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
            field_simp)
    (by
      filter_upwards [hXc, hYc, hHc] with ω hcX hcY hcH
      rcases eq_or_lt_of_le (pairExit_mem_Icc X Y hqt M ω).1 with hqeq | hpos
      · have hτ'q : τ' ω = q :=
          le_antisymm ((min_le_right _ _).trans hqeq.symm.le) (le_min hqu hqeq.le)
        have hrhs0 : B.indicator (fun ω' => ∫ r in (q : ℝ)..(τ' ω' : ℝ),
            g r (Z (Real.toNNReal r) ω') * H (Real.toNNReal r) ω') ω = 0 := by
          by_cases hωB : ω ∈ B <;> simp [hωB, hτ'q]
        rw [hrhs0]
        refine tendsto_const_nhds.congr fun n => (Finset.sum_eq_zero fun k hk => ?_).symm
        have hk_lt := Finset.mem_range.mp hk
        rw [(hξg_eq n k hk_lt ω hcX hcY).2
          (hqeq.symm.le.trans (dyadicPt_ge_left hqu n hk_lt.le)), zero_mul]
      · by_cases hωB : ω ∈ B
        · simp only [Set.indicator_of_mem hωB]
          have hcZ : Continuous (fun r : ℝ => Z (Real.toNNReal r) ω) := by
            simp_rw [hZeq]; exact (hcY.sub hcX).comp continuous_real_toNNReal
          have hcg_r : Continuous (fun r : ℝ => g r (Z (Real.toNNReal r) ω)) :=
            hgc.comp (continuous_id.prodMk hcZ)
          have hcH_r : Continuous (fun r : ℝ => H (Real.toNNReal r) ω) :=
            hcH.comp continuous_real_toNNReal
          have huc_g := isCompact_Icc.uniformContinuousOn_of_continuous
            (s := Set.Icc (q : ℝ) (u₀ : ℝ)) hcg_r.continuousOn
          rw [Metric.tendsto_atTop]; intro ε hε
          obtain ⟨δ, hδ, hg_u⟩ := Metric.uniformContinuousOn_iff.mp huc_g
            (ε / (2 * T * (CH + 1))) (by positivity)
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hhn_tend δ hδ
          refine ⟨N, fun n hn_ge => ?_⟩
          have hlt_δ : hn n < δ := by
            have := hN n hn_ge; rwa [Real.dist_eq, sub_zero, abs_of_pos (hhn_pos n)] at this
          have hadj : ∫ r in (q : ℝ)..(τ' ω : ℝ),
              g r (Z (Real.toNNReal r) ω) * H (Real.toNNReal r) ω =
              ∑ k ∈ Finset.range (2 ^ n), ∫ r in (sk n k ω : ℝ)..(sk n (k + 1) ω : ℝ),
                g r (Z (Real.toNNReal r) ω) * H (Real.toNNReal r) ω := by
            have h0 : sk n 0 ω = q := by
              change min (dyadicPt q u₀ n 0) (τ ω) = q
              rw [dyadicPt_zero]; exact min_eq_left (pairExit_mem_Icc X Y hqt M ω).1
            have hl : sk n (2 ^ n) ω = τ' ω := by
              change min (dyadicPt q u₀ n (2 ^ n)) (τ ω) = min u₀ (τ ω); rw [dyadicPt_last hqu n]
            have hrec : ∀ m : ℕ, ∫ r in (sk n 0 ω : ℝ)..(sk n m ω : ℝ),
                g r (Z (Real.toNNReal r) ω) * H (Real.toNNReal r) ω =
                ∑ k ∈ Finset.range m, ∫ r in (sk n k ω : ℝ)..(sk n (k + 1) ω : ℝ),
                  g r (Z (Real.toNNReal r) ω) * H (Real.toNNReal r) ω := by
              intro m; induction m with
              | zero => simp
              | succ m ih =>
                have hprod_c : Continuous (fun r : ℝ =>
                    g r (Z (Real.toNNReal r) ω) * H (Real.toNNReal r) ω) := hcg_r.mul hcH_r
                rw [Finset.sum_range_succ, ← ih, intervalIntegral.integral_add_adjacent_intervals
                  (hprod_c.intervalIntegrable _ _) (hprod_c.intervalIntegrable _ _)]
            rw [← h0, ← hl, hrec]
          rw [Real.dist_eq, hadj, ← Finset.sum_sub_distrib]
          refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
          have hper : ∀ k ∈ Finset.range (2 ^ n),
              |ξg n k ω * (∫ r in (sk n k ω : ℝ)..(sk n (k + 1) ω : ℝ), H (Real.toNNReal r) ω) -
                ∫ r in (sk n k ω : ℝ)..(sk n (k + 1) ω : ℝ),
                  g r (Z (Real.toNNReal r) ω) * H (Real.toNNReal r) ω| ≤
              hn n * (ε / (2 * T)) := by
            intro k hk
            have hk_lt := Finset.mem_range.mp hk
            obtain ⟨hq0, hs01, hs1t, hlen⟩ := hsk_b n k hk_lt ω
            by_cases hlt : tk n k < τ ω
            · rw [(hξg_eq n k hk_lt ω hcX hcY).1 hlt, Set.indicator_of_mem hωB,
                ← intervalIntegral.integral_const_mul,
                ← intervalIntegral.integral_sub
                  (f := fun r => g (sk n k ω : ℝ) (Z (sk n k ω) ω) * H (Real.toNNReal r) ω)
                  (g := fun r => g r (Z (Real.toNNReal r) ω) * H (Real.toNNReal r) ω)
                  ((hcH_r.intervalIntegrable _ _).const_mul _)
                  ((hcg_r.mul hcH_r).intervalIntegrable _ _)]
              have hle_s := NNReal.coe_le_coe.mpr hs01
              have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
                (a := (sk n k ω : ℝ)) (b := (sk n (k + 1) ω : ℝ)) (C := ε / (2 * T))
                (f := fun r => g (sk n k ω : ℝ) (Z (sk n k ω) ω) * H (Real.toNNReal r) ω -
                  g r (Z (Real.toNNReal r) ω) * H (Real.toNNReal r) ω) fun r hr => by
                  rw [Set.uIoc_of_le hle_s] at hr
                  have hq0' := NNReal.coe_le_coe.mpr hq0
                  have hs1u := NNReal.coe_le_coe.mpr (hs1t.trans (min_le_left _ _))
                  have hnn : 0 ≤ r := le_trans (NNReal.coe_nonneg q) (hq0'.trans hr.1.le)
                  have hd : dist (sk n k ω : ℝ) r < δ := by
                    rw [Real.dist_eq, abs_of_nonpos (by linarith [hr.1]), neg_sub]
                    exact lt_of_le_of_lt (by linarith [hr.2]) hlt_δ
                  have hgd : |g (sk n k ω : ℝ) (Z (sk n k ω) ω) - g r (Z (Real.toNNReal r) ω)| ≤
                      ε / (2 * T * (CH + 1)) := by
                    have := hg_u _ ⟨hq0', hle_s.trans hs1u⟩ r ⟨hq0'.trans hr.1.le,
                      hr.2.trans hs1u⟩ hd
                    simpa [Real.dist_eq, Real.toNNReal_coe] using this.le
                  have hHr : |H (Real.toNNReal r) ω| ≤ CH := hHb ω hcX hcY hpos _
                    (by
                      rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hnn]
                      exact hq0'.trans hr.1.le)
                    (by
                      rw [Real.toNNReal_le_iff_le_coe]
                      exact hr.2.trans (NNReal.coe_le_coe.mpr hs1t))
                  rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
                  calc |g (sk n k ω : ℝ) (Z (sk n k ω) ω) - g r (Z (Real.toNNReal r) ω)| *
                        |H (Real.toNNReal r) ω|
                      ≤ (ε / (2 * T * (CH + 1))) * CH :=
                        mul_le_mul hgd hHr (abs_nonneg _) (by positivity)
                    _ ≤ ε / (2 * T) := by
                        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
                        nlinarith
              rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle_s), mul_comm] at hbd
              exact hbd.trans (mul_le_mul_of_nonneg_right hlen (by positivity))
            · have hle := le_of_not_gt hlt
              have hs : sk n (k + 1) ω = sk n k ω := by
                have h1 : sk n k ω = τ ω := min_eq_right hle
                have h2 : sk n (k + 1) ω = τ ω :=
                  min_eq_right (hle.trans (dyadicPt_mono hqu n (Nat.le_succ k) hk_lt))
                rw [h1, h2]
              rw [(hξg_eq n k hk_lt ω hcX hcY).2 hle, zero_mul, hs,
                intervalIntegral.integral_same, sub_self, abs_zero]; positivity
          calc ∑ k ∈ Finset.range (2 ^ n), _
              ≤ ∑ _k ∈ Finset.range (2 ^ n), hn n * (ε / (2 * T)) := Finset.sum_le_sum hper
            _ = ε / 2 := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow,
                  Nat.cast_ofNat]
                dsimp only [hn]
                have h1 : (2 : ℝ) ^ n ≠ 0 := by positivity
                have h2 : T ≠ 0 := hT_pos.ne'
                field_simp
            _ < ε := half_lt_self hε
        · simp only [Set.indicator_of_notMem hωB]
          refine tendsto_const_nhds.congr fun n => (Finset.sum_eq_zero fun k hk => ?_).symm
          have hk_lt := Finset.mem_range.mp hk
          by_cases hlt : tk n k < τ ω
          · rw [(hξg_eq n k hk_lt ω hcX hcY).1 hlt, Set.indicator_of_notMem hωB, zero_mul]
          · rw [(hξg_eq n k hk_lt ω hcX hcY).2 (le_of_not_gt hlt), zero_mul])

private lemma stopped_ito_time_tendsto {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y Z : NNReal → Ω → ℝ}
    (hXc : ∀ᵐ ω ∂P, Continuous fun r => X r ω)
    (hYc : ∀ᵐ ω ∂P, Continuous fun r => Y r ω)
    (hZeq : ∀ r ω, Z r ω = Y r ω - X r ω)
    {q u₀ t : NNReal} (hqu : q ≤ u₀) (hqt : q ≤ t) (M R : ℝ)
    {B : Set Ω}
    (T : ℝ) (hT_pos : 0 < T) (hT_eq : T = (u₀ : ℝ) - (q : ℝ))
    (f ft : ℝ → ℝ → ℝ) (hftc : Continuous ft.uncurry)
    (hdf_t : ∀ u z, HasDerivAt (fun s => f s z) (ft u z) u)
    (Cft : ℝ) (hCft : 0 ≤ Cft)
    (hCft_b : ∀ p ∈ Set.Icc (q : ℝ) (u₀ : ℝ) ×ˢ Set.Icc (-R) R, |ft p.1 p.2| ≤ Cft)
    (hZb : ∀ ω, (Continuous fun r => X r ω) → (Continuous fun r => Y r ω) →
      q < pairExit X Y q t M ω → ∀ r : NNReal, q ≤ r →
        r ≤ min u₀ (pairExit X Y q t M ω) → |Z r ω| ≤ R)
    (hTm : ∀ n k, k < 2 ^ n → AEStronglyMeasurable (fun ω =>
      let s0 := min (dyadicPt q u₀ n k) (pairExit X Y q t M ω)
      let s1 := min (dyadicPt q u₀ n (k + 1)) (pairExit X Y q t M ω)
      B.indicator (fun ω' => f (s1 : ℝ) (Z s1 ω') - f (s0 : ℝ) (Z s1 ω')) ω) P) :
    Tendsto (fun n => ∫ ω, (∑ k ∈ Finset.range (2 ^ n),
      B.indicator (fun ω' =>
        f ((min (dyadicPt q u₀ n (k + 1)) (pairExit X Y q t M ω') : NNReal) : ℝ)
          (Z (min (dyadicPt q u₀ n (k + 1)) (pairExit X Y q t M ω')) ω') -
        f ((min (dyadicPt q u₀ n k) (pairExit X Y q t M ω') : NNReal) : ℝ)
          (Z (min (dyadicPt q u₀ n (k + 1)) (pairExit X Y q t M ω')) ω')) ω) ∂P)
      atTop (nhds (∫ ω, B.indicator (fun ω' =>
        ∫ r in (q : ℝ)..((min u₀ (pairExit X Y q t M ω') : NNReal) : ℝ),
          ft r (Z (Real.toNNReal r) ω')) ω ∂P)) := by
  let τ : Ω → NNReal := pairExit X Y q t M
  let τ' : Ω → NNReal := fun ω => min u₀ (τ ω)
  let sk (n k : ℕ) (ω : Ω) : NNReal := min (dyadicPt q u₀ n k) (τ ω)
  let Tk (n k : ℕ) (ω : Ω) : ℝ :=
    B.indicator (fun ω' => f (sk n (k + 1) ω' : ℝ) (Z (sk n (k + 1) ω') ω') -
      f (sk n k ω' : ℝ) (Z (sk n (k + 1) ω') ω')) ω
  let hn (n : ℕ) : ℝ := T / (2 ^ n : ℝ)
  have hhn_pos : ∀ n, 0 < hn n := fun n => div_pos hT_pos (by positivity)
  have hhn_tend : Tendsto hn atTop (nhds 0) := by
    have heq : hn = fun n : ℕ => T * (1 / 2 : ℝ) ^ n := by
      ext n; dsimp only [hn]; rw [one_div, inv_pow, div_eq_mul_inv]
    rw [heq]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul T
  have hsk_b : ∀ n k, k < 2 ^ n → ∀ ω,
      q ≤ sk n k ω ∧ sk n k ω ≤ sk n (k + 1) ω ∧ sk n (k + 1) ω ≤ τ' ω ∧
      (sk n (k + 1) ω : ℝ) - (sk n k ω : ℝ) ≤ hn n := by
    intro n k hk ω
    have hm := dyadicPt_mono hqu n (Nat.le_succ k) hk
    refine ⟨le_min (dyadicPt_ge_left hqu n hk.le) (pairExit_mem_Icc X Y hqt M ω).1,
      min_le_min_right _ hm, min_le_min_right _ (dyadicPt_le_right hqu n hk), ?_⟩
    have hst : (dyadicPt q u₀ n (k + 1) : ℝ) - (dyadicPt q u₀ n k : ℝ) = hn n := by
      rw [← NNReal.coe_sub hm, dyadicPt_step hqu n hk, ← hT_eq]
    have e1 : (sk n (k + 1) ω : ℝ) = min (dyadicPt q u₀ n (k + 1) : ℝ) (τ ω : ℝ) := rfl
    have e2 : (sk n k ω : ℝ) = min (dyadicPt q u₀ n k : ℝ) (τ ω : ℝ) := rfl
    rw [e1, e2]
    by_cases hc : (τ ω : ℝ) ≤ (dyadicPt q u₀ n k : ℝ)
    · rw [min_eq_right hc, min_eq_right (hc.trans (by linarith [hhn_pos n]))]; linarith [hhn_pos n]
    · have m2 : min (dyadicPt q u₀ n k : ℝ) (τ ω : ℝ) = (dyadicPt q u₀ n k : ℝ) :=
        min_eq_left (le_of_not_ge hc)
      linarith [min_le_left (dyadicPt q u₀ n (k + 1) : ℝ) (τ ω : ℝ)]
  refine tendsto_integral_of_dominated_convergence (fun _ => T * Cft)
    (fun n => Finset.aestronglyMeasurable_fun_sum _ fun k hk => hTm n k (Finset.mem_range.mp hk))
    (integrable_const _)
    (fun n => by
      filter_upwards [hXc, hYc] with ω hcX hcY
      rw [Real.norm_eq_abs]
      by_cases hωB : ω ∈ B
      · rcases eq_or_lt_of_le (pairExit_mem_Icc X Y hqt M ω).1 with hqeq | hpos
        · have hz0 : ∑ k ∈ Finset.range (2 ^ n), Tk n k ω = 0 := Finset.sum_eq_zero fun k hk => by
            obtain ⟨hq0, hs01, _, _⟩ := hsk_b n k (Finset.mem_range.mp hk) ω
            have hs0 : sk n k ω = q := le_antisymm ((min_le_right _ _).trans hqeq.symm.le) hq0
            have hs1 : sk n (k + 1) ω = q :=
              le_antisymm ((min_le_right _ _).trans hqeq.symm.le) (hq0.trans hs01)
            simp only [Tk, Set.indicator_of_mem hωB, hs0, hs1, sub_self]
          change |∑ k ∈ Finset.range (2 ^ n), Tk n k ω| ≤ T * Cft
          rw [hz0, abs_zero]; exact mul_nonneg hT_pos.le hCft
        · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hper : ∀ k ∈ Finset.range (2 ^ n), |Tk n k ω| ≤ hn n * Cft := by
            intro k hk
            obtain ⟨hq0, hs01, hs1t, hlen⟩ := hsk_b n k (Finset.mem_range.mp hk) ω
            simp only [Tk, Set.indicator_of_mem hωB]
            set z1 := Z (sk n (k + 1) ω) ω
            have hz1 : |z1| ≤ R := hZb ω hcX hcY hpos _ (hq0.trans hs01) hs1t
            have hfe : f (sk n (k + 1) ω : ℝ) z1 - f (sk n k ω : ℝ) z1 =
                ∫ r in (sk n k ω : ℝ)..(sk n (k + 1) ω : ℝ), ft r z1 :=
              (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hdf_t r z1)
                ((hftc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)).symm
            rw [hfe]
            have hle_s := NNReal.coe_le_coe.mpr hs01
            have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
              (a := (sk n k ω : ℝ)) (b := (sk n (k + 1) ω : ℝ)) (C := Cft)
              (f := fun r => ft r z1) fun r hr => by
                rw [Set.uIoc_of_le hle_s] at hr; rw [Real.norm_eq_abs]
                exact hCft_b (r, z1) ⟨⟨(NNReal.coe_le_coe.mpr hq0).trans hr.1.le,
                  hr.2.trans (NNReal.coe_le_coe.mpr (hs1t.trans (min_le_left _ _)))⟩,
                  abs_le.mp hz1⟩
            rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle_s), mul_comm Cft] at hbd
            exact hbd.trans (mul_le_mul_of_nonneg_right hlen hCft)
          calc ∑ k ∈ Finset.range (2 ^ n), |Tk n k ω|
              ≤ ∑ _k ∈ Finset.range (2 ^ n), hn n * Cft := Finset.sum_le_sum hper
            _ = T * Cft := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow,
                  Nat.cast_ofNat]
                dsimp only [hn]; have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
                calc (2 : ℝ) ^ n * (T / (2 : ℝ) ^ n * Cft)
                    = (2 : ℝ) ^ n * (T / (2 : ℝ) ^ n) * Cft := (mul_assoc _ _ _).symm
                  _ = T * Cft := by rw [mul_div_cancel₀ T hne]
      · have h0 : ∑ k ∈ Finset.range (2 ^ n), Tk n k ω = 0 :=
          Finset.sum_eq_zero fun k _ => Set.indicator_of_notMem hωB _
        change |∑ k ∈ Finset.range (2 ^ n), Tk n k ω| ≤ T * Cft
        rw [h0, abs_zero]; exact mul_nonneg hT_pos.le hCft)
    (by
      filter_upwards [hXc, hYc] with ω hcX hcY
      by_cases hωB : ω ∈ B
      · simp only [Set.indicator_of_mem hωB]
        rcases eq_or_lt_of_le (pairExit_mem_Icc X Y hqt M ω).1 with hqeq | hpos
        · have hτ'q : τ' ω = q :=
            le_antisymm ((min_le_right _ _).trans hqeq.symm.le) (le_min hqu hqeq.le)
          change Tendsto _ atTop (nhds (∫ r in (q : ℝ)..(τ' ω : ℝ), _))
          rw [hτ'q, intervalIntegral.integral_same]
          refine tendsto_const_nhds.congr fun n => (Finset.sum_eq_zero fun k hk => ?_).symm
          obtain ⟨hq0, hs01, _, _⟩ := hsk_b n k (Finset.mem_range.mp hk) ω
          have hs0 : sk n k ω = q := le_antisymm ((min_le_right _ _).trans hqeq.symm.le) hq0
          have hs1 : sk n (k + 1) ω = q :=
            le_antisymm ((min_le_right _ _).trans hqeq.symm.le) (hq0.trans hs01)
          change f (sk n (k + 1) ω : ℝ) _ - f (sk n k ω : ℝ) _ = 0; rw [hs0, hs1, sub_self]
        · have hcZ : Continuous (fun r : ℝ => Z (Real.toNNReal r) ω) := by
            simp_rw [hZeq]; exact (hcY.sub hcX).comp continuous_real_toNNReal
          have hKbox : IsCompact (Set.Icc (q : ℝ) (u₀ : ℝ) ×ˢ Set.Icc (-R) R) :=
            isCompact_Icc.prod isCompact_Icc
          have huc2 := hKbox.uniformContinuousOn_of_continuous hftc.continuousOn
          have hucZ := isCompact_Icc.uniformContinuousOn_of_continuous
            (s := Set.Icc (q : ℝ) (u₀ : ℝ)) hcZ.continuousOn
          rw [Metric.tendsto_atTop]; intro ε hε
          obtain ⟨δ₁, hδ₁, hft_u⟩ := Metric.uniformContinuousOn_iff.mp huc2
            (ε / (2 * T)) (by positivity)
          obtain ⟨δ₂, hδ₂, hZ_u⟩ := Metric.uniformContinuousOn_iff.mp hucZ δ₁ hδ₁
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hhn_tend (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
          refine ⟨N, fun n hn_ge => ?_⟩
          have hlt_δ : hn n < min δ₁ δ₂ := by
            have := hN n hn_ge; rwa [Real.dist_eq, sub_zero, abs_of_pos (hhn_pos n)] at this
          have hcft_r : Continuous (fun r : ℝ => ft r (Z (Real.toNNReal r) ω)) :=
            hftc.comp (continuous_id.prodMk hcZ)
          have hadj : ∫ r in (q : ℝ)..(τ' ω : ℝ), ft r (Z (Real.toNNReal r) ω) =
              ∑ k ∈ Finset.range (2 ^ n),
                ∫ r in (sk n k ω : ℝ)..(sk n (k + 1) ω : ℝ), ft r (Z (Real.toNNReal r) ω) := by
            have h0 : sk n 0 ω = q := by
              change min (dyadicPt q u₀ n 0) (τ ω) = q
              rw [dyadicPt_zero]; exact min_eq_left (pairExit_mem_Icc X Y hqt M ω).1
            have hl : sk n (2 ^ n) ω = τ' ω := by
              change min (dyadicPt q u₀ n (2 ^ n)) (τ ω) = min u₀ (τ ω); rw [dyadicPt_last hqu n]
            have hrec : ∀ m : ℕ,
                ∫ r in (sk n 0 ω : ℝ)..(sk n m ω : ℝ), ft r (Z (Real.toNNReal r) ω) =
                ∑ k ∈ Finset.range m,
                  ∫ r in (sk n k ω : ℝ)..(sk n (k + 1) ω : ℝ), ft r (Z (Real.toNNReal r) ω) := by
              intro m; induction m with
              | zero => simp
              | succ m ih =>
                rw [Finset.sum_range_succ, ← ih, intervalIntegral.integral_add_adjacent_intervals
                  (hcft_r.intervalIntegrable _ _) (hcft_r.intervalIntegrable _ _)]
            rw [← h0, ← hl, hrec]
          rw [Real.dist_eq]; change |(∑ k ∈ Finset.range (2 ^ n),
            (f (sk n (k + 1) ω : ℝ) (Z (sk n (k + 1) ω) ω) -
              f (sk n k ω : ℝ) (Z (sk n (k + 1) ω) ω))) -
            ∫ r in (q : ℝ)..(τ' ω : ℝ), ft r (Z (Real.toNNReal r) ω)| < ε
          rw [hadj, ← Finset.sum_sub_distrib]
          refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
          have hper : ∀ k ∈ Finset.range (2 ^ n),
              |(f (sk n (k + 1) ω : ℝ) (Z (sk n (k + 1) ω) ω) -
                  f (sk n k ω : ℝ) (Z (sk n (k + 1) ω) ω)) -
                ∫ r in (sk n k ω : ℝ)..(sk n (k + 1) ω : ℝ), ft r (Z (Real.toNNReal r) ω)| ≤
              hn n * (ε / (2 * T)) := by
            intro k hk
            obtain ⟨hq0, hs01, hs1t, hlen⟩ := hsk_b n k (Finset.mem_range.mp hk) ω
            set z1 := Z (sk n (k + 1) ω) ω
            have hfe : f (sk n (k + 1) ω : ℝ) z1 - f (sk n k ω : ℝ) z1 =
                ∫ r in (sk n k ω : ℝ)..(sk n (k + 1) ω : ℝ), ft r z1 :=
              (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hdf_t r z1)
                ((hftc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)).symm
            rw [hfe, ← intervalIntegral.integral_sub
              (f := fun r => ft r z1) (g := fun r => ft r (Z (Real.toNNReal r) ω))
              ((hftc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
              (hcft_r.intervalIntegrable _ _)]
            have hle_s := NNReal.coe_le_coe.mpr hs01
            have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
              (a := (sk n k ω : ℝ)) (b := (sk n (k + 1) ω : ℝ)) (C := ε / (2 * T))
              (f := fun r => ft r z1 - ft r (Z (Real.toNNReal r) ω)) fun r hr => by
                rw [Set.uIoc_of_le hle_s] at hr
                have hq0' := NNReal.coe_le_coe.mpr hq0
                have hs1u := NNReal.coe_le_coe.mpr (hs1t.trans (min_le_left _ _))
                have hnn : 0 ≤ r := le_trans (NNReal.coe_nonneg q) (hq0'.trans hr.1.le)
                have hz1 : |z1| ≤ R := hZb ω hcX hcY hpos _ (hq0.trans hs01) hs1t
                have hzr : |Z (Real.toNNReal r) ω| ≤ R := hZb ω hcX hcY hpos _
                  (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hnn]; exact hq0'.trans hr.1.le)
                  (by
                    rw [Real.toNNReal_le_iff_le_coe]
                    exact hr.2.trans (NNReal.coe_le_coe.mpr hs1t))
                have hrd : dist (sk n (k + 1) ω : ℝ) r < δ₂ := by
                  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.2)]
                  exact lt_of_le_of_lt (by linarith [hr.1]) (hlt_δ.trans_le (min_le_right _ _))
                have hzd : dist z1 (Z (Real.toNNReal r) ω) < δ₁ := by
                  have := hZ_u _ ⟨hq0'.trans hle_s, hs1u⟩ r ⟨hq0'.trans hr.1.le,
                    hr.2.trans hs1u⟩ hrd
                  simpa [z1, Real.toNNReal_coe] using this
                exact (hft_u (r, z1) ⟨⟨hq0'.trans hr.1.le, hr.2.trans hs1u⟩, abs_le.mp hz1⟩
                  (r, Z (Real.toNNReal r) ω)
                  ⟨⟨hq0'.trans hr.1.le, hr.2.trans hs1u⟩, abs_le.mp hzr⟩
                  (by rw [Prod.dist_eq, dist_self]; exact max_lt hδ₁ hzd)).le
            rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle_s), mul_comm (ε / (2 *
              T))] at hbd
            exact hbd.trans (mul_le_mul_of_nonneg_right hlen (by positivity))
          calc ∑ k ∈ Finset.range (2 ^ n), _
              ≤ ∑ _k ∈ Finset.range (2 ^ n), hn n * (ε / (2 * T)) := Finset.sum_le_sum hper
            _ = ε / 2 := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow,
                  Nat.cast_ofNat]
                dsimp only [hn]; have h1 : (2 : ℝ) ^ n ≠ 0 := by positivity
                have h2 : T ≠ 0 := hT_pos.ne'; field_simp
            _ < ε := half_lt_self hε
      · simp only [Set.indicator_of_notMem hωB]; exact tendsto_const_nhds.congr fun _ => (by simp))

private lemma stopped_ito_qerr_tendsto {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {T Cfzz R : ℝ} (hT_pos : 0 < T) (hCfzz : 0 ≤ Cfzz) (hR : 0 ≤ R)
    (Qek ΔA ΔI : ℕ → ℕ → Ω → ℝ) (ξ2 : ℕ → ℕ → Ω → ℝ)
    (hQek_def : ∀ n k ω, Qek n k ω =
      (1 / 2) * ξ2 n k ω * ((ΔA n k ω) ^ 2 + 2 * ΔA n k ω * ΔI n k ω))
    (hQek_int : ∀ n k, k < 2 ^ n → Integrable (Qek n k) P)
    (hΔI2 : ∀ n k, k < 2 ^ n → Integrable (fun ω => (ΔI n k ω) ^ 2) P)
    (hb2 : ∀ n k, k < 2 ^ n → ∫ ω, (ΔI n k ω) ^ 2 ∂P ≤ R ^ 2 * (T / (2 ^ n : ℝ)))
    (hξ2b : ∀ n k, k < 2 ^ n → ∀ ω, |ξ2 n k ω| ≤ Cfzz)
    (hΔA_le : ∀ n k, k < 2 ^ n → ∀ᵐ ω ∂P, |ΔA n k ω| ≤ R * (T / (2 ^ n : ℝ))) :
    Tendsto (fun n => ∑ k ∈ Finset.range (2 ^ n), ∫ ω, Qek n k ω ∂P) atTop (nhds 0) := by
  let hn (n : ℕ) : ℝ := T / (2 ^ n : ℝ)
  have hhn_pos : ∀ n, 0 < hn n := fun n => div_pos hT_pos (by positivity)
  have hhn_tend : Tendsto hn atTop (nhds 0) := by
    have heq : hn = fun n : ℕ => T * (1 / 2 : ℝ) ^ n := by
      ext n; dsimp only [hn]; rw [one_div, inv_pow, div_eq_mul_inv]
    rw [heq]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul T
  have hbd_n : ∀ n : ℕ, |∑ k ∈ Finset.range (2 ^ n), ∫ ω, Qek n k ω ∂P| ≤
      (1 / 2) * Cfzz * T * (R ^ 2 * hn n + R * (1 + R ^ 2) * Real.sqrt (hn n)) := by
    intro n
    set s := Real.sqrt (hn n)
    have hs : 0 < s := Real.sqrt_pos.mpr (hhn_pos n)
    have hssq : s ^ 2 = hn n := Real.sq_sqrt (hhn_pos n).le
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hper : ∀ k ∈ Finset.range (2 ^ n), |∫ ω, Qek n k ω ∂P| ≤
        hn n * ((1 / 2) * Cfzz * (R ^ 2 * hn n + R * (1 + R ^ 2) * s)) := by
      intro k hk
      have hk_lt := Finset.mem_range.mp hk
      have h1 : |∫ ω, Qek n k ω ∂P| ≤ ∫ ω, |Qek n k ω| ∂P := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := P) (Qek n k)
      have hpt : ∀ᵐ ω ∂P, |Qek n k ω| ≤
          (1 / 2) * Cfzz * (R ^ 2 * (hn n) ^ 2 +
            R * hn n * (s + (1 / s) * (ΔI n k ω) ^ 2)) := by
        filter_upwards [hΔA_le n k hk_lt] with ω hAb
        rw [hQek_def, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have ham : 2 * |ΔI n k ω| ≤ s + (1 / s) * (ΔI n k ω) ^ 2 := by
          have h0 : s + (1 / s) * (ΔI n k ω) ^ 2 = (s ^ 2 + (ΔI n k ω) ^ 2) / s := by field_simp
          rw [h0, le_div_iff₀ hs]; nlinarith [sq_nonneg (|ΔI n k ω| - s), sq_abs (ΔI n k ω)]
        have ha2 : (ΔA n k ω) ^ 2 ≤ R ^ 2 * (hn n) ^ 2 := by
          have : (ΔA n k ω) ^ 2 ≤ (R * hn n) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hAb 2
          linarith [show (R * hn n) ^ 2 = R ^ 2 * (hn n) ^ 2 by ring]
        have hai : |2 * ΔA n k ω * ΔI n k ω| ≤ R * hn n * (s + (1 / s) * (ΔI n k ω) ^ 2) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          calc 2 * |ΔA n k ω| * |ΔI n k ω| = |ΔA n k ω| * (2 * |ΔI n k ω|) := by ring
            _ ≤ (R * hn n) * (s + (1 / s) * (ΔI n k ω) ^ 2) :=
              mul_le_mul hAb ham (by positivity) (mul_nonneg hR (hhn_pos n).le)
        have hsum := abs_add_le ((ΔA n k ω) ^ 2) (2 * ΔA n k ω * ΔI n k ω)
        rw [abs_of_nonneg (sq_nonneg (ΔA n k ω))] at hsum
        have hm := mul_le_mul (hξ2b n k hk_lt ω) (hsum.trans (add_le_add ha2 hai))
          (abs_nonneg _) hCfzz
        linarith
      have hdom : Integrable (fun ω => (1 / 2) * Cfzz * (R ^ 2 * (hn n) ^ 2 +
          R * hn n * (s + (1 / s) * (ΔI n k ω) ^ 2))) P :=
        ((integrable_const _).add
          (((integrable_const s).add ((hΔI2 n k hk_lt).const_mul (1 / s))).const_mul _)).const_mul
            _
      have h2 := integral_mono_ae (hQek_int n k hk_lt).norm hdom hpt
      have h3 : ∫ ω, ((1 / 2) * Cfzz * (R ^ 2 * (hn n) ^ 2 +
          R * hn n * (s + (1 / s) * (ΔI n k ω) ^ 2))) ∂P ≤
          hn n * ((1 / 2) * Cfzz * (R ^ 2 * hn n + R * (1 + R ^ 2) * s)) := by
        have hsub1 : Integrable (fun ω : Ω => s + (1 / s) * (ΔI n k ω) ^ 2) P :=
          (integrable_const s).add ((hΔI2 n k hk_lt).const_mul (1 / s))
        rw [integral_const_mul,
          integral_add (integrable_const (R ^ 2 * (hn n) ^ 2)) (hsub1.const_mul (R * hn n)),
          integral_const (R ^ 2 * (hn n) ^ 2),
          integral_const_mul (R * hn n),
          integral_add (integrable_const s) ((hΔI2 n k hk_lt).const_mul (1 / s)),
          integral_const s, integral_const_mul (1 / s)]
        simp only [probReal_univ, one_smul]
        have hdiv_le : (1 / s) * (∫ ω, (ΔI n k ω) ^ 2 ∂P) ≤ R ^ 2 * s := by
          calc (1 / s) * (∫ ω, (ΔI n k ω) ^ 2 ∂P) ≤ (1 / s) * (R ^ 2 * hn n) :=
                mul_le_mul_of_nonneg_left (hb2 n k hk_lt) (by positivity)
            _ = R ^ 2 * s := by rw [← hssq]; field_simp
        have hinner : R * hn n * (s + (1 / s) * (∫ ω, (ΔI n k ω) ^ 2 ∂P)) ≤
            R * hn n * (s + R ^ 2 * s) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hR (hhn_pos n).le)
        have houter : (1 / 2) * Cfzz * (R ^ 2 * (hn n) ^ 2 +
            R * hn n * (s + (1 / s) * (∫ ω, (ΔI n k ω) ^ 2 ∂P))) ≤
            (1 / 2) * Cfzz * (R ^ 2 * (hn n) ^ 2 + R * hn n * (s + R ^ 2 * s)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith [show (1 / 2) * Cfzz * (R ^ 2 * (hn n) ^ 2 + R * hn n * (s + R ^ 2 * s)) =
          hn n * ((1 / 2) * Cfzz * (R ^ 2 * hn n + R * (1 + R ^ 2) * s)) by ring]
      exact h1.trans (h2.trans h3)
    calc ∑ k ∈ Finset.range (2 ^ n), |∫ ω, Qek n k ω ∂P|
        ≤ ∑ _k ∈ Finset.range (2 ^ n),
            hn n * ((1 / 2) * Cfzz * (R ^ 2 * hn n + R * (1 + R ^ 2) * s)) :=
          Finset.sum_le_sum hper
      _ = (1 / 2) * Cfzz * T * (R ^ 2 * hn n + R * (1 + R ^ 2) * s) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          dsimp only [hn]; have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
          have hcancel : (2 : ℝ) ^ n * (T / (2 : ℝ) ^ n) = T := mul_div_cancel₀ T hne
          calc (2 : ℝ) ^ n * (T / (2 : ℝ) ^ n * ((1 / 2) * Cfzz * (R ^ 2 * hn n + R * (1 +
            R ^ 2) * s)))
              = ((2 : ℝ) ^ n * (T / (2 : ℝ) ^ n)) * ((1 / 2) * Cfzz * (R ^ 2 * hn n + R * (1 +
                R ^ 2) * s)) :=
                (mul_assoc _ _ _).symm
            _ = (1 / 2) * Cfzz * T * (R ^ 2 * hn n + R * (1 + R ^ 2) * s) := by rw [hcancel]; ring
  have hrhs0 : Tendsto (fun n => (1 / 2) * Cfzz * T *
      (R ^ 2 * hn n + R * (1 + R ^ 2) * Real.sqrt (hn n))) atTop (nhds 0) := by
    have hs0 : Tendsto (fun n => Real.sqrt (hn n)) atTop (nhds 0) := by
      have h := Real.continuous_sqrt.continuousAt.tendsto.comp hhn_tend
      rwa [Real.sqrt_zero] at h
    simpa using ((hhn_tend.const_mul (R ^ 2)).add
      (hs0.const_mul (R * (1 + R ^ 2)))).const_mul ((1 / 2) * Cfzz * T)
  exact squeeze_zero_norm hbd_n hrhs0

private lemma stopped_ito_rem_tendsto {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {q u₀ : NNReal} {T Cfzz R : ℝ} (hT_pos : 0 < T) (hCfzz : 0 ≤ Cfzz)
    (f fz fzz : ℝ → ℝ → ℝ) (hfzzc : Continuous fzz.uncurry)
    (hdf_z : ∀ u z, HasDerivAt (fun x => f u x) (fz u z) z)
    (hdf_zz : ∀ u z, HasDerivAt (fun x => fz u x) (fzz u z) z)
    (hCfzz_b : ∀ p ∈ Set.Icc (q : ℝ) (u₀ : ℝ) ×ˢ Set.Icc (-R) R, |fzz p.1 p.2| ≤ Cfzz)
    (Rmk ΔA ΔI : ℕ → ℕ → Ω → ℝ)
    (hRmk_int : ∀ n k, k < 2 ^ n → Integrable (Rmk n k) P)
    (hΔI2 : ∀ n k, k < 2 ^ n → Integrable (fun ω => (ΔI n k ω) ^ 2) P)
    (hΔI4 : ∀ n k, k < 2 ^ n → Integrable (fun ω => (ΔI n k ω) ^ 4) P)
    (hb2 : ∀ n k, k < 2 ^ n → ∫ ω, (ΔI n k ω) ^ 2 ∂P ≤ R ^ 2 * (T / (2 ^ n : ℝ)))
    (hb4 : ∀ n k, k < 2 ^ n → ∫ ω, (ΔI n k ω) ^ 4 ∂P ≤ 3 * R ^ 4 * (T / (2 ^ n : ℝ)) ^ 2)
    (hRmk_ae : ∀ n k, k < 2 ^ n → ∀ᵐ ω ∂P,
      |ΔA n k ω| ≤ R * (T / (2 ^ n : ℝ)) ∧
      (Rmk n k ω = 0 ∨ ∃ u ∈ Set.Icc (q : ℝ) (u₀ : ℝ), ∃ z0 z1 : ℝ,
        |z0| ≤ R ∧ |z1| ≤ R ∧ z1 - z0 = ΔA n k ω + ΔI n k ω ∧
        Rmk n k ω = f u z1 - f u z0 - fz u z0 * (z1 - z0) -
          (1 / 2) * fzz u z0 * (z1 - z0) ^ 2)) :
    Tendsto (fun n => ∑ k ∈ Finset.range (2 ^ n), ∫ ω, Rmk n k ω ∂P) atTop (nhds 0) := by
  let hn (n : ℕ) : ℝ := T / (2 ^ n : ℝ)
  have hhn_tend : Tendsto hn atTop (nhds 0) := by
    have heq : hn = fun n : ℕ => T * (1 / 2 : ℝ) ^ n := by
      ext n; dsimp only [hn]; rw [one_div, inv_pow, div_eq_mul_inv]
    rw [heq]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul T
  have hKbox : IsCompact (Set.Icc (q : ℝ) (u₀ : ℝ) ×ˢ Set.Icc (-R) R) :=
    isCompact_Icc.prod isCompact_Icc
  have huc_fzz := hKbox.uniformContinuousOn_of_continuous hfzzc.continuousOn
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' : ℝ := ε / (2 * (4 * R ^ 2 * T + 1))
  have hε' : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hfzz_u⟩ := Metric.uniformContinuousOn_iff.mp huc_fzz ε' hε'
  set C4 : ℝ := 2 * Cfzz / δ ^ 2
  have hC4 : 0 ≤ C4 := by positivity
  have htail0 : Tendsto (fun n =>
      ε' * (2 * R ^ 2 * T * (hn n + 1)) + C4 * R ^ 4 * T * (8 * (hn n) ^ 3 + 24 * hn n))
      atTop (nhds (ε' * (2 * R ^ 2 * T * (0 + 1)) +
        C4 * R ^ 4 * T * (8 * (0 : ℝ) ^ 3 + 24 * 0))) :=
    (((hhn_tend.add tendsto_const_nhds).const_mul _).const_mul _).add
      ((((hhn_tend.pow 3).const_mul 8).add (hhn_tend.const_mul 24)).const_mul _)
  have hlim_lt : ε' * (2 * R ^ 2 * T * (0 + 1)) +
      C4 * R ^ 4 * T * (8 * (0 : ℝ) ^ 3 + 24 * 0) < ε := by
    simp only [zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, mul_one, ε']
    have : ε / (2 * (4 * R ^ 2 * T + 1)) * (2 * R ^ 2 * T) =
        (ε / 2) * (2 * R ^ 2 * T / (4 * R ^ 2 * T + 1)) := by
      rw [div_mul_div_comm, mul_comm (2 : ℝ) (4 * R ^ 2 * T + 1), div_mul_eq_mul_div]
    rw [this]
    have hfr : 2 * R ^ 2 * T / (4 * R ^ 2 * T + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg R])
    nlinarith
  obtain ⟨N, hN⟩ := ((tendsto_order.mp htail0).2 ε hlim_lt).exists_forall_of_atTop
  refine ⟨N, fun n hn_ge => ?_⟩
  rw [Real.dist_eq, sub_zero]
  refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) (lt_of_le_of_lt ?_ (hN n hn_ge))
  have hper : ∀ k ∈ Finset.range (2 ^ n), |∫ ω, Rmk n k ω ∂P| ≤
      hn n * (ε' * (2 * R ^ 2 * (hn n + 1)) + C4 * R ^ 4 * (8 * (hn n) ^ 3 + 24 * hn n)) := by
    intro k hk
    have hk_lt := Finset.mem_range.mp hk
    have h1 : |∫ ω, Rmk n k ω ∂P| ≤ ∫ ω, |Rmk n k ω| ∂P := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := P) (Rmk n k)
    have hpt : ∀ᵐ ω ∂P, |Rmk n k ω| ≤
        ε' * (2 * R ^ 2 * (hn n) ^ 2 + 2 * (ΔI n k ω) ^ 2) +
        C4 * (8 * R ^ 4 * (hn n) ^ 4 + 8 * (ΔI n k ω) ^ 4) := by
      filter_upwards [hRmk_ae n k hk_lt] with ω ⟨hAb, hcase⟩
      rcases hcase with h0 | ⟨u, hu_mem, z0, z1, hz0, hz1, hdz_eq, hreq⟩
      · rw [h0, abs_zero]; positivity
      · have huIcc_R : ∀ z ∈ Set.uIcc z0 z1, |z| ≤ R := by
          intro z hz; rw [abs_le] at hz0 hz1 ⊢
          rcases le_total z0 z1 with hle | hge
          · rw [Set.uIcc_of_le hle] at hz; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
          · rw [Set.uIcc_of_ge hge] at hz; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
        have hdz_bd : |Rmk n k ω| ≤ ε' * (z1 - z0) ^ 2 + C4 * (z1 - z0) ^ 4 := by
          rw [hreq]
          by_cases hsmall : |z1 - z0| < δ
          · have htay := c2_taylor_rem (hdf_z u) (hdf_zz u) hε'.le (x := z0) (y :=
            z1) fun z hz => by
              have hzd : dist z z0 < δ := by
                rw [Real.dist_eq]
                rcases le_total z0 z1 with hle | hge
                · rw [Set.uIcc_of_le hle] at hz; rw [abs_of_nonneg (sub_nonneg.mpr hz.1)]
                  rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hsmall; linarith [hz.2]
                · rw [Set.uIcc_of_ge hge] at hz; rw [abs_of_nonpos (sub_nonpos.mpr hz.2)]
                  rw [abs_of_nonpos (sub_nonpos.mpr hge)] at hsmall; linarith [hz.1]
              exact (hfzz_u (u, z) ⟨hu_mem, abs_le.mp (huIcc_R z hz)⟩ (u, z0)
                ⟨hu_mem, abs_le.mp hz0⟩ (by rw [Prod.dist_eq, dist_self]; exact max_lt hδ hzd)).le
            have h4nn : 0 ≤ C4 * (z1 - z0) ^ 4 := by positivity
            linarith
          · have hge_δ : δ ≤ |z1 - z0| := le_of_not_gt hsmall
            have htay := c2_taylor_rem (hdf_z u) (hdf_zz u) (by positivity : 0 ≤ 2 * Cfzz)
              (x := z0) (y := z1) fun z hz => by
                have := abs_sub (fzz u z) (fzz u z0)
                linarith [hCfzz_b (u, z) ⟨hu_mem, abs_le.mp (huIcc_R z hz)⟩,
                  hCfzz_b (u, z0) ⟨hu_mem, abs_le.mp hz0⟩]
            have hδ2 : δ ^ 2 ≤ (z1 - z0) ^ 2 := by
              rw [← sq_abs (z1 - z0)]; exact pow_le_pow_left₀ hδ.le hge_δ 2
            have h24 : 2 * Cfzz * (z1 - z0) ^ 2 ≤ C4 * (z1 - z0) ^ 4 := by
              simp only [C4]; rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hδ)]
              have : (z1 - z0) ^ 4 = (z1 - z0) ^ 2 * (z1 - z0) ^ 2 := by ring
              rw [this]
              linarith [mul_le_mul_of_nonneg_left hδ2
                (mul_nonneg (by positivity : 0 ≤ 2 * Cfzz) (sq_nonneg (z1 - z0)))]
            have h2nn : 0 ≤ ε' * (z1 - z0) ^ 2 := by positivity
            linarith
        have ha2 : (ΔA n k ω) ^ 2 ≤ R ^ 2 * (hn n) ^ 2 := by
          have : (ΔA n k ω) ^ 2 ≤ (R * hn n) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hAb 2
          linarith [show (R * hn n) ^ 2 = R ^ 2 * (hn n) ^ 2 by ring]
        have ha4 : (ΔA n k ω) ^ 4 ≤ R ^ 4 * (hn n) ^ 4 := by
          have h4 : |ΔA n k ω| ^ 4 ≤ (R * hn n) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hAb 4
          have he : |ΔA n k ω| ^ 4 = (ΔA n k ω) ^ 4 := by
            calc |ΔA n k ω| ^ 4 = (|ΔA n k ω| ^ 2) ^ 2 := by ring
              _ = ((ΔA n k ω) ^ 2) ^ 2 := by rw [sq_abs]
              _ = (ΔA n k ω) ^ 4 := by ring
          linarith [show (R * hn n) ^ 4 = R ^ 4 * (hn n) ^ 4 by ring]
        have hz2 : (z1 - z0) ^ 2 ≤ 2 * R ^ 2 * (hn n) ^ 2 + 2 * (ΔI n k ω) ^ 2 := by
          rw [hdz_eq]; nlinarith [sq_nonneg (ΔA n k ω - ΔI n k ω)]
        have hz4 : (z1 - z0) ^ 4 ≤ 8 * R ^ 4 * (hn n) ^ 4 + 8 * (ΔI n k ω) ^ 4 := by
          rw [hdz_eq]
          nlinarith [show 0 ≤ (ΔA n k ω - ΔI n k ω) ^ 4 by positivity,
            sq_nonneg ((ΔA n k ω) ^ 2 - (ΔI n k ω) ^ 2),
            sq_nonneg (ΔA n k ω), sq_nonneg (ΔI n k ω)]
        exact hdz_bd.trans (add_le_add (mul_le_mul_of_nonneg_left hz2 hε'.le)
          (mul_le_mul_of_nonneg_left hz4 hC4))
    have hdom1 : Integrable (fun ω =>
        ε' * (2 * R ^ 2 * (hn n) ^ 2 + 2 * (ΔI n k ω) ^ 2)) P :=
      ((integrable_const _).add ((hΔI2 n k hk_lt).const_mul 2)).const_mul ε'
    have hdom2 : Integrable (fun ω =>
        C4 * (8 * R ^ 4 * (hn n) ^ 4 + 8 * (ΔI n k ω) ^ 4)) P :=
      ((integrable_const _).add ((hΔI4 n k hk_lt).const_mul 8)).const_mul C4
    have h2 := integral_mono_ae (hRmk_int n k hk_lt).norm (hdom1.add hdom2) hpt
    have h3 : ∫ ω, (ε' * (2 * R ^ 2 * (hn n) ^ 2 + 2 * (ΔI n k ω) ^ 2) +
        C4 * (8 * R ^ 4 * (hn n) ^ 4 + 8 * (ΔI n k ω) ^ 4)) ∂P ≤
        hn n * (ε' * (2 * R ^ 2 * (hn n + 1)) + C4 * R ^ 4 * (8 * (hn n) ^ 3 + 24 * hn n)) := by
      rw [integral_add hdom1 hdom2, integral_const_mul, integral_const_mul,
        integral_add (f := fun _ : Ω => 2 * R ^ 2 * (hn n) ^ 2)
          (g := fun ω : Ω => 2 *
            (ΔI n k ω) ^ 2) (integrable_const _) ((hΔI2 n k hk_lt).const_mul 2),
        integral_add (f := fun _ : Ω => 8 * R ^ 4 * (hn n) ^ 4)
          (g := fun ω : Ω => 8 *
            (ΔI n k ω) ^ 4) (integrable_const _) ((hΔI4 n k hk_lt).const_mul 8),
        integral_const, integral_const, integral_const_mul, integral_const_mul]
      simp only [probReal_univ, one_smul]
      linarith [mul_le_mul_of_nonneg_left (hb2 n k hk_lt) (by positivity : 0 ≤ 2 * ε'),
        mul_le_mul_of_nonneg_left (hb4 n k hk_lt) (by positivity : 0 ≤ 8 * C4)]
    exact h1.trans (h2.trans h3)
  calc ∑ k ∈ Finset.range (2 ^ n), |∫ ω, Rmk n k ω ∂P|
      ≤ ∑ _k ∈ Finset.range (2 ^ n),
          hn n * (ε' * (2 * R ^ 2 * (hn n + 1)) +
            C4 * R ^ 4 * (8 * (hn n) ^ 3 + 24 * hn n)) := Finset.sum_le_sum hper
    _ = ε' * (2 * R ^ 2 * T * (hn n + 1)) +
          C4 * R ^ 4 * T * (8 * (hn n) ^ 3 + 24 * hn n) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        dsimp only [hn]; have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
        have hcancel : (2 : ℝ) ^ n * (T / (2 : ℝ) ^ n) = T := mul_div_cancel₀ T hne
        calc (2 : ℝ) ^ n * (T / (2 : ℝ) ^ n *
              (ε' * (2 * R ^ 2 * (hn n + 1)) + C4 * R ^ 4 * (8 * (hn n) ^ 3 + 24 * hn n)))
            = ((2 : ℝ) ^ n * (T / (2 : ℝ) ^ n)) *
              (ε' * (2 * R ^ 2 * (hn n + 1)) + C4 * R ^ 4 * (8 * (hn n) ^ 3 + 24 * hn n)) :=
              (mul_assoc _ _ _).symm
          _ = ε' * (2 * R ^ 2 * T * (hn n + 1)) +
              C4 * R ^ 4 * T * (8 * (hn n) ^ 3 + 24 * hn n) := by rw [hcancel]; ring

private lemma stopped_ito_merge_rhs {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : NNReal → Ω → ℝ}
    (hXc : ∀ᵐ ω ∂P, Continuous fun r => X r ω)
    (hYc : ∀ᵐ ω ∂P, Continuous fun r => Y r ω)
    {q u₀ t : NNReal} (hqu : q ≤ u₀) (hqt : q ≤ t) (M : ℝ)
    {B : Set Ω} (hBm : MeasurableSet B)
    (hτ'_aem : AEMeasurable (fun ω => min u₀ (pairExit X Y q t M ω)) P)
    (G1 G2 G3 : ℝ → Ω → ℝ) (C1 C2 C3 : ℝ) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3)
    (hG1m : ∀ r, Measurable (G1 r)) (hG2m : ∀ r, Measurable (G2 r)) (hG3m : ∀ r, Measurable (G3 r))
    (hG1c : ∀ᵐ ω ∂P, Continuous fun r => G1 r ω)
    (hG2c : ∀ᵐ ω ∂P, Continuous fun r => G2 r ω)
    (hG3c : ∀ᵐ ω ∂P, Continuous fun r => G3 r ω)
    (hG1b : ∀ ω, (Continuous fun r => X r ω) → (Continuous fun r => Y r ω) →
      q < pairExit X Y q t M ω → ∀ r : NNReal, q ≤ r →
        r ≤ min u₀ (pairExit X Y q t M ω) → |G1 (r : ℝ) ω| ≤ C1)
    (hG2b : ∀ ω, (Continuous fun r => X r ω) → (Continuous fun r => Y r ω) →
      q < pairExit X Y q t M ω → ∀ r : NNReal, q ≤ r →
        r ≤ min u₀ (pairExit X Y q t M ω) → |G2 (r : ℝ) ω| ≤ C2)
    (hG3b : ∀ ω, (Continuous fun r => X r ω) → (Continuous fun r => Y r ω) →
      q < pairExit X Y q t M ω → ∀ r : NNReal, q ≤ r →
        r ≤ min u₀ (pairExit X Y q t M ω) → |G3 (r : ℝ) ω| ≤ C3) :
    let τ' : Ω → NNReal := fun ω => min u₀ (pairExit X Y q t M ω)
    (∫ ω, B.indicator (fun ω' => ∫ r in (q : ℝ)..(τ' ω' : ℝ), G1 r ω') ω ∂P) +
      (∫ ω, B.indicator (fun ω' => ∫ r in (q : ℝ)..(τ' ω' : ℝ), G2 r ω') ω ∂P) +
      (∫ ω, B.indicator (fun ω' => ∫ r in (q : ℝ)..(τ' ω' : ℝ), G3 r ω') ω ∂P) =
    ∫ ω, B.indicator (fun ω' =>
      ∫ r in (q : ℝ)..(τ' ω' : ℝ), (G1 r ω' + G2 r ω' + G3 r ω')) ω ∂P := by
  let τ : Ω → NNReal := pairExit X Y q t M
  let τ' : Ω → NNReal := fun ω => min u₀ (τ ω)
  have hτ'_Icc : ∀ ω, q ≤ τ' ω ∧ τ' ω ≤ u₀ := fun ω =>
    ⟨le_min hqu (pairExit_mem_Icc X Y hqt M ω).1, min_le_left _ _⟩
  let T : ℝ := (u₀ : ℝ) - (q : ℝ)
  have hT_nn : 0 ≤ T := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hqu)
  have hi_part : ∀ (G : ℝ → Ω → ℝ) (CG : ℝ), 0 ≤ CG →
      (∀ r, Measurable (G r)) → (∀ᵐ ω ∂P, Continuous fun r => G r ω) →
      (∀ ω, (Continuous fun r => X r ω) → (Continuous fun r => Y r ω) →
        q < τ ω → ∀ r : NNReal, q ≤ r → r ≤ τ' ω → |G (r : ℝ) ω| ≤ CG) →
      Integrable (B.indicator fun ω => ∫ r in (q : ℝ)..(τ' ω : ℝ), G r ω) P := by
    intro G CG hCG hGm hGc hGb
    refine (integrable_const (T * CG)).mono'
      ((aestronglyMeasurable_stopped_rintegral hGm hGc hqu aemeasurable_const hτ'_aem
        fun ω => ⟨le_rfl, (hτ'_Icc ω).1, (hτ'_Icc ω).2⟩).indicator hBm) ?_
    filter_upwards [hXc, hYc] with ω hcX hcY
    rw [Real.norm_eq_abs]
    by_cases hωB : ω ∈ B
    · rw [Set.indicator_of_mem hωB]
      rcases eq_or_lt_of_le (pairExit_mem_Icc X Y hqt M ω).1 with hqeq | hpos
      · have hτ'q : τ' ω = q :=
          le_antisymm ((min_le_right _ _).trans hqeq.symm.le) (le_min hqu hqeq.le)
        rw [hτ'q, intervalIntegral.integral_same, abs_zero]; positivity
      · have hle := NNReal.coe_le_coe.mpr (hτ'_Icc ω).1
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (q : ℝ)) (b := (τ' ω : ℝ)) (C := CG) (f := fun r => G r ω) fun r hr => by
            rw [Set.uIoc_of_le hle] at hr
            have hnn : 0 ≤ r := le_trans (NNReal.coe_nonneg q) hr.1.le
            have hb := hGb ω hcX hcY hpos (Real.toNNReal r)
              (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hnn]; exact hr.1.le)
              (by rw [Real.toNNReal_le_iff_le_coe]; exact hr.2)
            rwa [Real.coe_toNNReal r hnn, ← Real.norm_eq_abs] at hb
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle), mul_comm] at hbd
        exact hbd.trans (mul_le_mul_of_nonneg_right
          (by dsimp only [T]; linarith [NNReal.coe_le_coe.mpr (hτ'_Icc ω).2]) hCG)
    · rw [Set.indicator_of_notMem hωB, abs_zero]; positivity
  have hi1 := hi_part G1 C1 hC1 hG1m hG1c hG1b
  have hi2 := hi_part G2 C2 hC2 hG2m hG2c hG2b
  have hi3 := hi_part G3 C3 hC3 hG3m hG3c hG3b
  dsimp only
  have hm12 : (∫ ω, B.indicator (fun ω' => ∫ r in (q : ℝ)..(τ' ω' : ℝ), G1 r ω') ω ∂P) +
      (∫ ω, B.indicator (fun ω' => ∫ r in (q : ℝ)..(τ' ω' : ℝ), G2 r ω') ω ∂P) =
      ∫ ω, (B.indicator (fun ω' => ∫ r in (q : ℝ)..(τ' ω' : ℝ), G1 r ω') ω +
        B.indicator (fun ω' => ∫ r in (q : ℝ)..(τ' ω' : ℝ), G2 r ω') ω) ∂P :=
    (integral_add hi1 hi2).symm
  have hi12 : Integrable (fun ω =>
      B.indicator (fun ω' => ∫ r in (q : ℝ)..(τ' ω' : ℝ), G1 r ω') ω +
        B.indicator (fun ω' => ∫ r in (q : ℝ)..(τ' ω' : ℝ), G2 r ω') ω) P := hi1.add hi2
  have hm123 : (∫ ω, (B.indicator (fun ω' => ∫ r in (q : ℝ)..(τ' ω' : ℝ), G1 r ω') ω +
        B.indicator (fun ω' => ∫ r in (q : ℝ)..(τ' ω' : ℝ), G2 r ω') ω) ∂P) +
      (∫ ω, B.indicator (fun ω' => ∫ r in (q : ℝ)..(τ' ω' : ℝ), G3 r ω') ω ∂P) =
      ∫ ω, (B.indicator (fun ω' => ∫ r in (q : ℝ)..(τ' ω' : ℝ), G1 r ω') ω +
        B.indicator (fun ω' => ∫ r in (q : ℝ)..(τ' ω' : ℝ), G2 r ω') ω +
        B.indicator (fun ω' => ∫ r in (q : ℝ)..(τ' ω' : ℝ), G3 r ω') ω) ∂P :=
    (integral_add hi12 hi3).symm
  rw [hm12, hm123]
  refine integral_congr_ae ?_
  filter_upwards [hG1c, hG2c, hG3c] with ω hc1 hc2 hc3
  by_cases hωB : ω ∈ B
  · simp only [Set.indicator_of_mem hωB]
    have i1 := hc1.intervalIntegrable (μ := volume) (q : ℝ) (τ' ω : ℝ)
    have i2 := hc2.intervalIntegrable (μ := volume) (q : ℝ) (τ' ω : ℝ)
    have i3 := hc3.intervalIntegrable (μ := volume) (q : ℝ) (τ' ω : ℝ)
    rw [← intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_add (i1.add i2) i3]
  · simp only [Set.indicator_of_notMem hωB, add_zero]

private lemma stopped_ito_quad_tendsto {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y Z : NNReal → Ω → ℝ}
    (hXc : ∀ᵐ ω ∂P, Continuous fun r => X r ω)
    (hYc : ∀ᵐ ω ∂P, Continuous fun r => Y r ω)
    (hZeq : ∀ r ω, Z r ω = Y r ω - X r ω)
    {q u₀ t : NNReal} (hqu : q ≤ u₀) (hqt : q ≤ t) (M R : ℝ)
    {B : Set Ω}
    (T : ℝ) (hT_pos : 0 < T) (hT_eq : T = (u₀ : ℝ) - (q : ℝ))
    (fzz : ℝ → ℝ → ℝ) (hfzzc : Continuous fzz.uncurry)
    (Cfzz : ℝ) (hCfzz : 0 ≤ Cfzz)
    (hCfzz_b : ∀ p ∈ Set.Icc (q : ℝ) (u₀ : ℝ) ×ˢ Set.Icc (-R) R, |fzz p.1 p.2| ≤ Cfzz)
    (σ : NNReal → Ω → ℝ) (hσc : ∀ᵐ ω ∂P, Continuous fun r => σ r ω)
    (hσb : ∀ ω, (Continuous fun r => X r ω) → (Continuous fun r => Y r ω) →
      q < pairExit X Y q t M ω → ∀ r : NNReal, q ≤ r →
        r ≤ min u₀ (pairExit X Y q t M ω) → |σ r ω| ≤ R)
    (ξ2 : ℕ → ℕ → Ω → ℝ)
    (hQrm : ∀ n k, k < 2 ^ n → Integrable (fun ω => (1 / 2) * (ξ2 n k ω *
      (∫ r in ((min (dyadicPt q u₀ n k) (pairExit X Y q t M ω) : NNReal) : ℝ)..
        ((min (dyadicPt q u₀ n (k + 1)) (pairExit X Y q t M ω) : NNReal) : ℝ),
          (σ (Real.toNNReal r) ω) ^ 2))) P)
    (hξ2b : ∀ n k, k < 2 ^ n → ∀ ω, |ξ2 n k ω| ≤ Cfzz)
    (hξ2_val : ∀ n k, k < 2 ^ n → ∀ ω,
      (Continuous fun r => X r ω) → (Continuous fun r => Y r ω) →
      (dyadicPt q u₀ n k < pairExit X Y q t M ω →
        ξ2 n k ω = B.indicator (fun ω' =>
          fzz ((min (dyadicPt q u₀ n k) (pairExit X Y q t M ω') : NNReal) : ℝ)
            (Z (min (dyadicPt q u₀ n k) (pairExit X Y q t M ω')) ω')) ω) ∧
      (pairExit X Y q t M ω ≤ dyadicPt q u₀ n k → ξ2 n k ω = 0)) :
    Tendsto (fun n => ∫ ω, (∑ k ∈ Finset.range (2 ^ n), (1 / 2) * (ξ2 n k ω *
      (∫ r in ((min (dyadicPt q u₀ n k) (pairExit X Y q t M ω) : NNReal) : ℝ)..
        ((min (dyadicPt q u₀ n (k + 1)) (pairExit X Y q t M ω) : NNReal) : ℝ),
          (σ (Real.toNNReal r) ω) ^ 2))) ∂P) atTop
      (nhds (∫ ω, B.indicator (fun ω' =>
        ∫ r in (q : ℝ)..((min u₀ (pairExit X Y q t M ω') : NNReal) : ℝ),
          ((1 / 2) * fzz r (Z (Real.toNNReal r) ω')) * (σ (Real.toNNReal r) ω') ^ 2) ω ∂P)) := by
  have h0 := stopped_ito_frozen_tendsto hXc hYc hZeq hqu hqt M R T hT_pos hT_eq
    fzz hfzzc Cfzz hCfzz hCfzz_b (fun r ω => (σ r ω) ^ 2) (R ^ 2) (sq_nonneg R)
    (hσc.mono fun _ hc => hc.pow 2)
    (fun ω hcX hcY hpos r hqr hrτ' => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hσb ω hcX hcY hpos r hqr hrτ') 2)
    ξ2 (fun n k hk => (((hQrm n k hk).const_mul 2).aestronglyMeasurable).congr
      (ae_of_all _ fun ω => by dsimp only; ring))
    hξ2b hξ2_val
  have h1 := h0.const_mul (1 / 2 : ℝ)
  have hl : (fun n => (1 / 2 : ℝ) * ∫ ω, (∑ k ∈ Finset.range (2 ^ n), ξ2 n k ω *
      (∫ r in ((min (dyadicPt q u₀ n k) (pairExit X Y q t M ω) : NNReal) : ℝ)..
        ((min (dyadicPt q u₀ n (k + 1)) (pairExit X Y q t M ω) : NNReal) : ℝ),
          (σ (Real.toNNReal r) ω) ^ 2)) ∂P) =
      fun n => ∫ ω, (∑ k ∈ Finset.range (2 ^ n), (1 / 2) * (ξ2 n k ω *
        (∫ r in ((min (dyadicPt q u₀ n k) (pairExit X Y q t M ω) : NNReal) : ℝ)..
          ((min (dyadicPt q u₀ n (k + 1)) (pairExit X Y q t M ω) : NNReal) : ℝ),
            (σ (Real.toNNReal r) ω) ^ 2))) ∂P := by
    ext n; rw [← integral_const_mul]; congr 1; ext ω; rw [Finset.mul_sum]
  have hr : (1 / 2 : ℝ) * (∫ ω, B.indicator (fun ω' =>
      ∫ r in (q : ℝ)..((min u₀ (pairExit X Y q t M ω') : NNReal) : ℝ),
        fzz r (Z (Real.toNNReal r) ω') * (σ (Real.toNNReal r) ω') ^ 2) ω ∂P) =
      ∫ ω, B.indicator (fun ω' =>
        ∫ r in (q : ℝ)..((min u₀ (pairExit X Y q t M ω') : NNReal) : ℝ),
          ((1 / 2) * fzz r (Z (Real.toNNReal r) ω')) * (σ (Real.toNNReal r) ω') ^ 2) ω ∂P := by
    rw [← integral_const_mul]; congr 1; ext ω
    by_cases hωB : ω ∈ B
    · rw [Set.indicator_of_mem hωB, Set.indicator_of_mem hωB,
      ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ => by ring
    · rw [Set.indicator_of_notMem hωB, Set.indicator_of_notMem hωB, mul_zero]
  rwa [hl, hr] at h1

/-- Stopped 1D `C^{1,2}` Itô expectation formula on `[q, min u₀ (pairExit X Y q t M)]`. -/
private lemma stopped_ito_c12 {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {F : Filtration NNReal mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W X Y μ σ I : NNReal → Ω → ℝ}
    (hW : IsFiltrationBrownian F P W)
    (hX : Adapted F X) (hY : Adapted F Y)
    (hμ : Adapted F μ) (hσ : Adapted F σ)
    (hI : IsItoIntegral F P W σ I)
    (hΩ₀ : ∀ᵐ ω ∂P, (Continuous fun r => X r ω) ∧ (Continuous fun r => Y r ω) ∧
      (Continuous fun r => μ r ω) ∧ (Continuous fun r => σ r ω) ∧
      (Continuous fun r => I r ω) ∧
      ∀ s₁ s₂ : NNReal, (Y s₂ ω - X s₂ ω) - (Y s₁ ω - X s₁ ω) =
        (∫ r in (s₁ : ℝ)..(s₂ : ℝ), μ (Real.toNNReal r) ω) + (I s₂ ω - I s₁ ω))
    {q u₀ t : NNReal} (hqu : q ≤ u₀) (hut : u₀ ≤ t)
    {M R : ℝ} (hR : 0 ≤ R)
    (hZR : ∀ ω (r : NNReal), q ≤ r → r ≤ t → |X r ω| ≤ M → |Y r ω| ≤ M →
      |Y r ω - X r ω| ≤ R ∧ |μ r ω| ≤ R ∧ |σ r ω| ≤ R)
    {B : Set Ω} (hB : MeasurableSet[F q] B)
    (f ft fz fzz : ℝ → ℝ → ℝ)
    (hfc : Continuous f.uncurry) (hftc : Continuous ft.uncurry)
    (hfzc : Continuous fz.uncurry) (hfzzc : Continuous fzz.uncurry)
    (hdf_t : ∀ u z, HasDerivAt (fun s => f s z) (ft u z) u)
    (hdf_z : ∀ u z, HasDerivAt (fun x => f u x) (fz u z) z)
    (hdf_zz : ∀ u z, HasDerivAt (fun x => fz u x) (fzz u z) z) :
    let τ : Ω → NNReal := pairExit X Y q t M
    let τ' : Ω → NNReal := fun ω => min u₀ (τ ω)
    let Z : NNReal → Ω → ℝ := fun r ω => Y r ω - X r ω
    let L : ℝ → Ω → ℝ := fun r ω =>
      ft r (Z (Real.toNNReal r) ω) +
        fz r (Z (Real.toNNReal r) ω) * μ (Real.toNNReal r) ω +
        (1 / 2) * fzz r (Z (Real.toNNReal r) ω) * (σ (Real.toNNReal r) ω) ^ 2
    Integrable (B.indicator fun ω => f (τ' ω : ℝ) (Z (τ' ω) ω) - f (q : ℝ) (Z q ω)) P ∧
    Integrable (B.indicator fun ω => ∫ r in (q : ℝ)..(τ' ω : ℝ), L r ω) P ∧
    (∫ ω, B.indicator (fun ω' => f (τ' ω' : ℝ) (Z (τ' ω') ω') - f (q : ℝ) (Z q ω')) ω ∂P =
      ∫ ω, B.indicator (fun ω' => ∫ r in (q : ℝ)..(τ' ω' : ℝ), L r ω') ω ∂P) := by
  have hqt : q ≤ t := hqu.trans hut
  let τ : Ω → NNReal := pairExit X Y q t M
  let τ' : Ω → NNReal := fun ω => min u₀ (τ ω)
  let Z : NNReal → Ω → ℝ := fun r ω => Y r ω - X r ω
  let L : ℝ → Ω → ℝ := fun r ω =>
    ft r (Z (Real.toNNReal r) ω) +
      fz r (Z (Real.toNNReal r) ω) * μ (Real.toNNReal r) ω +
      (1 / 2) * fzz r (Z (Real.toNNReal r) ω) * (σ (Real.toNNReal r) ω) ^ 2
  have hXc : ∀ᵐ ω ∂P, Continuous fun r => X r ω := hΩ₀.mono fun _ h => h.1
  have hYc : ∀ᵐ ω ∂P, Continuous fun r => Y r ω := hΩ₀.mono fun _ h => h.2.1
  have hμc : ∀ᵐ ω ∂P, Continuous fun r => μ r ω := hΩ₀.mono fun _ h => h.2.2.1
  have hσc : ∀ᵐ ω ∂P, Continuous fun r => σ r ω := hΩ₀.mono fun _ h => h.2.2.2.1
  have hZc : ∀ᵐ ω ∂P, Continuous fun r => Z r ω := hΩ₀.mono fun _ h => h.2.1.sub h.1
  have hZm : ∀ r, Measurable (Z r) := fun r =>
    (adapted_measurable hY r).sub (adapted_measurable hX r)
  have hBm : MeasurableSet B := F.le q B hB
  have hτ_aem : AEMeasurable τ P := aemeasurable_pairExit hX hY hXc hYc hqt M
  have hτ'_aem : AEMeasurable τ' P := aemeasurable_const.min hτ_aem
  have hτ'_Icc : ∀ ω, τ' ω ∈ Set.Icc q u₀ := fun ω =>
    ⟨le_min hqu (pairExit_mem_Icc X Y hqt M ω).1, min_le_left _ _⟩
  -- Compact box [q, u₀] × [-R, R] supremum bounds on |f|, |ft|, |fz|, |fzz|
  let Kbox : Set (ℝ × ℝ) := Set.Icc (q : ℝ) (u₀ : ℝ) ×ˢ Set.Icc (-R) R
  have hKbox_c : IsCompact Kbox := isCompact_Icc.prod isCompact_Icc
  have hKbox_ne : Kbox.Nonempty :=
    ⟨((q : ℝ), 0), ⟨le_rfl, NNReal.coe_le_coe.mpr hqu⟩, ⟨by linarith, hR⟩⟩
  have hsup_box : ∀ g : ℝ → ℝ → ℝ, Continuous g.uncurry →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Kbox, |g p.1 p.2| ≤ C := by
    intro g hgc
    obtain ⟨p₀, _, hp₀⟩ := hKbox_c.exists_isMaxOn hKbox_ne (continuous_abs.comp hgc).continuousOn
    exact ⟨|g p₀.1 p₀.2|, abs_nonneg _, fun p hp => hp₀ hp⟩
  obtain ⟨Cf, hCf, hCf_b⟩ := hsup_box f hfc
  obtain ⟨Cft, hCft, hCft_b⟩ := hsup_box ft hftc
  obtain ⟨Cfz, hCfz, hCfz_b⟩ := hsup_box fz hfzc
  obtain ⟨Cfzz, hCfzz, hCfzz_b⟩ := hsup_box fzz hfzzc
  set CL : ℝ := Cft + Cfz * R + (1 / 2) * Cfzz * R ^ 2
  have hCL : 0 ≤ CL := by positivity
  -- Helper: on Ω₀ with q < τ ω, every r ∈ [q, τ' ω] has ((r:ℝ), Z r ω) ∈ Kbox and |L r ω| ≤ CL
  have hon_alive : ∀ ω, (Continuous fun r => X r ω) → (Continuous fun r => Y r ω) →
      q < τ ω → ∀ r : NNReal, q ≤ r → r ≤ τ' ω →
        ((r : ℝ), Z r ω) ∈ Kbox ∧ |Z r ω| ≤ R ∧ |μ r ω| ≤ R ∧ |σ r ω| ≤ R ∧
        |L (r : ℝ) ω| ≤ CL := by
    intro ω hcX hcY hpos r hqr hrτ'
    have hrτ : r ≤ τ ω := hrτ'.trans (min_le_right _ _)
    have hru : r ≤ u₀ := hrτ'.trans (min_le_left _ _)
    obtain ⟨hxM, hyM⟩ := pairExit_bound_before hcX hcY hqt M hqr hrτ hpos
    obtain ⟨hzR, hμR, hσR⟩ := hZR ω r hqr (hru.trans hut) hxM hyM
    have hmem : ((r : ℝ), Z r ω) ∈ Kbox :=
      ⟨⟨NNReal.coe_le_coe.mpr hqr, NNReal.coe_le_coe.mpr hru⟩, abs_le.mp hzR⟩
    have hLb : |L (r : ℝ) ω| ≤ CL := by
      simp only [L, Real.toNNReal_coe]
      have a1 := abs_add_le (ft (r : ℝ) (Z r ω) + fz (r : ℝ) (Z r ω) * μ r ω)
        (2⁻¹ * fzz (r : ℝ) (Z r ω) * (σ r ω) ^ 2)
      have a2 := abs_add_le (ft (r : ℝ) (Z r ω)) (fz (r : ℝ) (Z r ω) * μ r ω)
      have b1 : |ft (r : ℝ) (Z r ω)| ≤ Cft := hCft_b _ hmem
      have b2 : |fz (r : ℝ) (Z r ω) * μ r ω| ≤ Cfz * R := by
        rw [abs_mul]; exact mul_le_mul (hCfz_b _ hmem) hμR (abs_nonneg _) hCfz
      have b3 : |(1 / 2) * fzz (r : ℝ) (Z r ω) * (σ r ω) ^ 2| ≤ (1 / 2) * Cfzz * R ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow]
        have h1 : |fzz (r : ℝ) (Z r ω)| * |σ r ω| ^ 2 ≤ Cfzz * R ^ 2 :=
          mul_le_mul (hCfzz_b _ hmem) (pow_le_pow_left₀ (abs_nonneg _) hσR 2) (by positivity) hCfzz
        calc (1 / 2 : ℝ) * |fzz (r : ℝ) (Z r ω)| * |σ r ω| ^ 2
            = (1 / 2) * (|fzz (r : ℝ) (Z r ω)| * |σ r ω| ^ 2) := by ring
          _ ≤ (1 / 2) * (Cfzz * R ^ 2) := mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ = (1 / 2) * Cfzz * R ^ 2 := by ring
      have b3' : |2⁻¹ * fzz (r : ℝ) (Z r ω) * (σ r ω) ^ 2| ≤ 2⁻¹ * Cfzz * R ^ 2 := by
        simpa only [one_div] using b3
      have hCLeq : CL = Cft + Cfz * R + 2⁻¹ * Cfzz * R ^ 2 := by simp only [CL, one_div]
      linarith
    exact ⟨hmem, hzR, hμR, hσR, hLb⟩
  -- Integrability of LHS and RHS
  have hlhs_int : Integrable
      (B.indicator fun ω => f (τ' ω : ℝ) (Z (τ' ω) ω) - f (q : ℝ) (Z q ω)) P := by
    have hZτ' := aemeasurable_stopped_eval hZm hZc hτ'_aem fun ω => (hτ'_Icc ω).2
    have hf1 : AEStronglyMeasurable (fun ω => f (τ' ω : ℝ) (Z (τ' ω) ω)) P :=
      hfc.comp_aestronglyMeasurable
        ((NNReal.continuous_coe.measurable.comp_aemeasurable hτ'_aem).aestronglyMeasurable.prodMk
          hZτ')
    have hf0 : AEStronglyMeasurable (fun ω => f (q : ℝ) (Z q ω)) P :=
      hfc.comp_aestronglyMeasurable
        (aestronglyMeasurable_const.prodMk (hZm q).aestronglyMeasurable)
    refine (integrable_const (2 * Cf)).mono' ((hf1.sub hf0).indicator hBm) ?_
    filter_upwards [hXc, hYc] with ω hcX hcY
    rw [Real.norm_eq_abs]
    by_cases hωB : ω ∈ B
    · rw [Set.indicator_of_mem hωB]
      rcases eq_or_lt_of_le (pairExit_mem_Icc X Y hqt M ω).1 with hqeq | hpos
      · have hτ'q : τ' ω = q :=
        le_antisymm ((min_le_right _ _).trans hqeq.symm.le) (le_min hqu hqeq.le)
        rw [hτ'q, sub_self, abs_zero]; positivity
      · have m1 := (hon_alive ω hcX hcY hpos (τ' ω) (hτ'_Icc ω).1 le_rfl).1
        have m0 := (hon_alive ω hcX hcY hpos q le_rfl (hτ'_Icc ω).1).1
        have htri := abs_sub (f (τ' ω : ℝ) (Z (τ' ω) ω)) (f (q : ℝ) (Z q ω))
        linarith [hCf_b _ m1, hCf_b _ m0]
    · rw [Set.indicator_of_notMem hωB, abs_zero]; positivity
  have hLm : ∀ r : ℝ, Measurable (L r) := fun r => by
    have hZr := hZm (Real.toNNReal r)
    have h1 : Measurable (fun ω => ft r (Z (Real.toNNReal r) ω)) :=
      hftc.measurable.comp (measurable_const.prodMk hZr)
    have h2 : Measurable (fun ω => fz r (Z (Real.toNNReal r) ω)) :=
      hfzc.measurable.comp (measurable_const.prodMk hZr)
    have h3 : Measurable (fun ω => fzz r (Z (Real.toNNReal r) ω)) :=
      hfzzc.measurable.comp (measurable_const.prodMk hZr)
    exact (h1.add (h2.mul (adapted_measurable hμ _))).add
      ((measurable_const.mul h3).mul ((adapted_measurable hσ _).pow_const 2))
  have hLc : ∀ᵐ ω ∂P, Continuous fun r : ℝ => L r ω := by
    filter_upwards [hΩ₀] with ω ⟨hcX, hcY, hcμ, hcσ, _, _⟩
    have hcZ : Continuous (fun r : ℝ => Z (Real.toNNReal r) ω) :=
      (hcY.sub hcX).comp continuous_real_toNNReal
    exact ((hftc.comp (continuous_id.prodMk hcZ)).add
      ((hfzc.comp (continuous_id.prodMk hcZ)).mul (hcμ.comp continuous_real_toNNReal))).add
      ((continuous_const.mul (hfzzc.comp (continuous_id.prodMk hcZ))).mul
        ((hcσ.comp continuous_real_toNNReal).pow 2))
  have hrhs_int : Integrable (B.indicator fun ω => ∫ r in (q : ℝ)..(τ' ω : ℝ), L r ω) P := by
    have haesm := aestronglyMeasurable_stopped_rintegral hLm hLc hqu
      aemeasurable_const hτ'_aem fun ω => ⟨le_rfl, (hτ'_Icc ω).1, (hτ'_Icc ω).2⟩
    refine (integrable_const (((u₀ : ℝ) - (q : ℝ)) * CL)).mono' (haesm.indicator hBm) ?_
    filter_upwards [hXc, hYc] with ω hcX hcY
    have hTnn : 0 ≤ (u₀ : ℝ) - (q : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hqu)
    rw [Real.norm_eq_abs]
    by_cases hωB : ω ∈ B
    · rw [Set.indicator_of_mem hωB]
      rcases eq_or_lt_of_le (pairExit_mem_Icc X Y hqt M ω).1 with hqeq | hpos
      · have hτ'q : τ' ω = q :=
        le_antisymm ((min_le_right _ _).trans hqeq.symm.le) (le_min hqu hqeq.le)
        rw [hτ'q, intervalIntegral.integral_same, abs_zero]; positivity
      · have hle : (q : ℝ) ≤ (τ' ω : ℝ) := NNReal.coe_le_coe.mpr (hτ'_Icc ω).1
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (q : ℝ)) (b := (τ' ω : ℝ)) (C := CL) (f := fun r => L r ω) fun r hr => by
            rw [Set.uIoc_of_le hle] at hr
            have hnn : 0 ≤ r := le_trans (NNReal.coe_nonneg q) hr.1.le
            have hqr : q ≤ Real.toNNReal r := by
              rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hnn]; exact hr.1.le
            have hrτ' : Real.toNNReal r ≤ τ' ω := by
              rw [Real.toNNReal_le_iff_le_coe]; exact hr.2
            have hb := (hon_alive ω hcX hcY hpos (Real.toNNReal r) hqr hrτ').2.2.2.2
            rwa [Real.coe_toNNReal r hnn, ← Real.norm_eq_abs] at hb
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle), mul_comm] at hbd
        exact hbd.trans (mul_le_mul_of_nonneg_right
          (by linarith [NNReal.coe_le_coe.mpr (hτ'_Icc ω).2]) hCL)
    · rw [Set.indicator_of_notMem hωB, abs_zero]; positivity
  refine ⟨hlhs_int, hrhs_int, ?_⟩
  -- Degenerate case q = u₀
  rcases eq_or_lt_of_le hqu with rfl | hqu_lt
  · have hτ'q : ∀ ω, τ' ω = q := fun ω =>
      le_antisymm (min_le_left _ _) (le_min le_rfl (pairExit_mem_Icc X Y hqt M ω).1)
    have hl0 : ∀ ω, B.indicator (fun ω' => f (τ' ω' : ℝ) (Z (τ' ω') ω') -
      f (q : ℝ) (Z q ω')) ω = 0 :=
      fun ω => by by_cases h : ω ∈ B <;> simp [h, hτ'q ω]
    have hr0 : ∀ ω, B.indicator (fun ω' => ∫ r in (q : ℝ)..(τ' ω' : ℝ), L r ω') ω = 0 :=
      fun ω => by by_cases h : ω ∈ B <;> simp [h, hτ'q ω]
    rw [show (B.indicator fun ω' => f (τ' ω' : ℝ) (Z (τ' ω') ω') - f (q : ℝ) (Z q ω')) =
      fun _ => 0 from funext hl0,
      show (B.indicator fun ω' => ∫ r in (q : ℝ)..(τ' ω' : ℝ), L r ω') =
        fun _ => 0 from funext hr0]
  -- Main case q < u₀: dyadic telescoping of [q, u₀]
  set T : ℝ := (u₀ : ℝ) - (q : ℝ)
  have hT_pos : 0 < T := sub_pos.mpr (NNReal.coe_lt_coe.mpr hqu_lt)
  let tk (n k : ℕ) : NNReal := dyadicPt q u₀ n k
  let sk (n k : ℕ) (ω : Ω) : NNReal := min (tk n k) (τ ω)
  let hn (n : ℕ) : ℝ := T / (2 ^ n : ℝ)
  have hhn_pos : ∀ n, 0 < hn n := fun n => div_pos hT_pos (by positivity)
  have hhn_tend : Tendsto hn atTop (nhds 0) := by
    have heq : hn = fun n : ℕ => T * (1 / 2 : ℝ) ^ n := by
      ext n; dsimp only [hn]; rw [one_div, inv_pow, div_eq_mul_inv]
    rw [heq]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤
      1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul T
  have hsk_Icc : ∀ n k, k ≤ 2 ^ n → ∀ ω,
      q ≤ sk n k ω ∧ sk n k ω ≤ sk n (k + 1) ω ∧ sk n k ω ≤ τ' ω := by
    intro n k hk ω
    have hqtk : q ≤ tk n k := by
      exact dyadicPt_ge_left hqu n hk
    have htku : tk n k ≤ u₀ := by
      exact dyadicPt_le_right hqu n hk
    have hmono : tk n k ≤ tk n (k + 1) := by
      by_cases hlt : k < 2 ^ n
      · exact dyadicPt_mono hqu n (Nat.le_succ k) hlt
      · have heq : k = 2 ^ n := le_antisymm hk (le_of_not_gt hlt)
        subst heq; simp [tk, dyadicPt, unifPt]
    exact ⟨le_min hqtk (pairExit_mem_Icc X Y hqt M ω).1,
      min_le_min_right _ hmono, min_le_min_right _ htku⟩
  have hsk_len : ∀ n k, k < 2 ^ n → ∀ ω, (sk n (k + 1) ω : ℝ) - (sk n k ω : ℝ) ≤ hn n := by
    intro n k hk ω
    have hst : (tk n (k + 1) : ℝ) - (tk n k : ℝ) = hn n := by
      rw [← NNReal.coe_sub (dyadicPt_mono hqu n (Nat.le_succ k) hk)]
      exact dyadicPt_step hqu n hk
    have h1 : (sk n (k + 1) ω : ℝ) = min (tk n (k + 1) : ℝ) (τ ω : ℝ) := rfl
    have h2 : (sk n k ω : ℝ) = min (tk n k : ℝ) (τ ω : ℝ) := rfl
    rw [h1, h2]
    by_cases hc : (τ ω : ℝ) ≤ (tk n k : ℝ)
    · rw [min_eq_right hc, min_eq_right (hc.trans (by linarith [hhn_pos n]))]
      linarith [hhn_pos n]
    · have hmin2 : min (tk n k : ℝ) (τ ω : ℝ) = (tk n k : ℝ) := min_eq_left (le_of_not_ge hc)
      have htop : min (tk n (k + 1) : ℝ) (τ ω : ℝ) ≤ (tk n (k + 1) : ℝ) := min_le_left _ _
      linarith
  -- Adapted bounded coefficients ξ1, ξ2
  let ξ1 (n k : ℕ) (ω : Ω) : ℝ :=
    B.indicator (fun ω' => (pairAlive X Y q (tk n k) M).indicator
      (fun ω'' => clampR Cfz (fz (tk n k : ℝ) (Z (tk n k) ω''))) ω') ω
  let ξ2 (n k : ℕ) (ω : Ω) : ℝ :=
    B.indicator (fun ω' => (pairAlive X Y q (tk n k) M).indicator
      (fun ω'' => clampR Cfzz (fzz (tk n k : ℝ) (Z (tk n k) ω''))) ω') ω
  have hξ_sm : ∀ (g : ℝ → ℝ → ℝ), Continuous g.uncurry → ∀ (Cg : ℝ), 0 ≤ Cg →
      ∀ n k, k < 2 ^ n →
      let ξ : Ω → ℝ := fun ω => B.indicator (fun ω' => (pairAlive X Y q (tk n k) M).indicator
        (fun ω'' => clampR Cg (g (tk n k : ℝ) (Z (tk n k) ω''))) ω') ω
      StronglyMeasurable[F (tk n k)] ξ ∧ ∀ ω, |ξ ω| ≤ Cg := by
    intro g hgc Cg hCg n k hk
    have hqtk : q ≤ tk n k := by
      exact dyadicPt_ge_left hqu n hk.le
    have hZtk : StronglyMeasurable[F (tk n k)] (Z (tk n k)) :=
      (hY (tk n k)).stronglyMeasurable.sub (hX (tk n k)).stronglyMeasurable
    have hcl : StronglyMeasurable[F (tk n k)]
        (fun ω => clampR Cg (g (tk n k : ℝ) (Z (tk n k) ω))) :=
      ((continuous_clampR Cg).comp (hgc.comp (continuous_const.prodMk
        continuous_id))).comp_stronglyMeasurable
        hZtk
    refine ⟨(hcl.indicator (measurableSet_pairAlive hX hY hqtk M)).indicator (F.mono hqtk B hB),
      fun ω => ?_⟩
    dsimp only
    by_cases h1 : ω ∈ B
    · rw [Set.indicator_of_mem h1]
      by_cases h2 : ω ∈ pairAlive X Y q (tk n k) M
      · rw [Set.indicator_of_mem h2]; exact abs_clampR_le hCg _
      · rw [Set.indicator_of_notMem h2, abs_zero]; exact hCg
    · rw [Set.indicator_of_notMem h1, abs_zero]; exact hCg
  have hξ_alive : ∀ n k, k < 2 ^ n → ∀ ω,
      (Continuous fun r => X r ω) → (Continuous fun r => Y r ω) →
      ((tk n k < τ ω →
          ξ1 n k ω = B.indicator (fun ω' => fz (sk n k ω' : ℝ) (Z (sk n k ω') ω')) ω ∧
          ξ2 n k ω = B.indicator (fun ω' => fzz (sk n k ω' : ℝ) (Z (sk n k ω') ω')) ω) ∧
       (τ ω ≤ tk n k → ξ1 n k ω = 0 ∧ ξ2 n k ω = 0 ∧ sk n (k + 1) ω = sk n k ω)) := by
    intro n k hk ω hcX hcY
    have hqtk : q ≤ tk n k := by
      exact dyadicPt_ge_left hqu n hk.le
    have htkt : tk n k < t := by
      refine lt_of_lt_of_le ?_ hut
      rw [← NNReal.coe_lt_coe]; change (dyadicPt q u₀ n k : ℝ) < (u₀ : ℝ)
      rw [dyadicPt_coe hqu n hk.le]
      have hfr : (k : ℝ) / (2 ^ n : ℝ) < 1 :=
        (div_lt_one (by positivity)).mpr (by exact_mod_cast hk)
      nlinarith
    constructor
    · intro hlt
      have hal : ω ∈ pairAlive X Y q (tk n k) M :=
        (mem_pairAlive_iff_lt_pairExit hcX hcY hqtk htkt M).mpr hlt
      have hsk_eq : sk n k ω = tk n k := min_eq_left hlt.le
      have hpos : q < τ ω := lt_of_le_of_lt hqtk hlt
      have hmem : ((tk n k : ℝ), Z (tk n k) ω) ∈ Kbox :=
        (hon_alive ω hcX hcY hpos (tk n k) hqtk (hsk_eq ▸ (hsk_Icc n k hk.le ω).2.2)).1
      have hc1 : clampR Cfz (fz (tk n k : ℝ) (Z (tk n k) ω)) = fz (tk n k : ℝ) (Z (tk n k) ω) :=
        clampR_eq_self (hCfz_b _ hmem)
      have hc2 : clampR Cfzz (fzz (tk n k : ℝ) (Z (tk n k) ω)) = fzz (tk n k : ℝ) (Z (tk n k) ω) :=
        clampR_eq_self (hCfzz_b _ hmem)
      constructor <;> (by_cases hωB : ω ∈ B <;> simp [ξ1, ξ2, hωB, hal, hc1, hc2, hsk_eq])
    · intro hle
      have hnal : ω ∉ pairAlive X Y q (tk n k) M := fun h =>
        not_lt_of_ge hle ((mem_pairAlive_iff_lt_pairExit hcX hcY hqtk htkt M).mp h)
      have htk_mono : tk n k ≤ tk n (k + 1) := dyadicPt_mono hqu n (Nat.le_succ k) hk
      refine ⟨?_, ?_, by simp [sk, min_eq_right hle, min_eq_right (hle.trans htk_mono)]⟩
      · by_cases hωB : ω ∈ B <;> simp [ξ1, hωB, hnal]
      · by_cases hωB : ω ∈ B <;> simp [ξ2, hωB, hnal]
  -- Increments ΔA, ΔI, ΔZ and 6-piece decomposition
  let ΔA (n k : ℕ) (ω : Ω) : ℝ :=
    ∫ r in (sk n k ω : ℝ)..(sk n (k + 1) ω : ℝ), μ (Real.toNNReal r) ω
  let ΔI (n k : ℕ) (ω : Ω) : ℝ := I (sk n (k + 1) ω) ω - I (sk n k ω) ω
  let ΔZ (n k : ℕ) (ω : Ω) : ℝ := Z (sk n (k + 1) ω) ω - Z (sk n k ω) ω
  let ΔQ (n k : ℕ) (ω : Ω) : ℝ :=
    ∫ r in (sk n k ω : ℝ)..(sk n (k + 1) ω : ℝ), (σ (Real.toNNReal r) ω) ^ 2
  let Tk (n k : ℕ) (ω : Ω) : ℝ :=
    B.indicator (fun ω' => f (sk n (k + 1) ω' : ℝ) (Z (sk n (k + 1) ω') ω') -
      f (sk n k ω' : ℝ) (Z (sk n (k + 1) ω') ω')) ω
  let Dk (n k : ℕ) (ω : Ω) : ℝ := ξ1 n k ω * ΔA n k ω
  let Mk (n k : ℕ) (ω : Ω) : ℝ := ξ1 n k ω * ΔI n k ω
  let Qk (n k : ℕ) (ω : Ω) : ℝ := (1 / 2) * (ξ2 n k ω * (ΔI n k ω) ^ 2)
  let Qrk (n k : ℕ) (ω : Ω) : ℝ := (1 / 2) * (ξ2 n k ω * ΔQ n k ω)
  let Qek (n k : ℕ) (ω : Ω) : ℝ :=
    (1 / 2) * (ξ2 n k ω * ((ΔA n k ω) ^ 2 + 2 * ΔA n k ω * ΔI n k ω))
  let Rmk (n k : ℕ) (ω : Ω) : ℝ :=
    B.indicator (fun ω' =>
      f (sk n k ω' : ℝ) (Z (sk n (k + 1) ω') ω') -
        f (sk n k ω' : ℝ) (Z (sk n k ω') ω') -
        fz (sk n k ω' : ℝ) (Z (sk n k ω') ω') * ΔZ n k ω' -
        (1 / 2) * fzz (sk n k ω' : ℝ) (Z (sk n k ω') ω') * (ΔZ n k ω') ^ 2) ω
  -- Moment properties on each cell k < 2^n
  have hσR' : ∀ ω, (Continuous fun r => X r ω) → (Continuous fun r => Y r ω) →
      ∀ r : NNReal, q ≤ r → r ≤ t → |X r ω| ≤ M → |Y r ω| ≤ M → |σ r ω| ≤ R :=
    fun ω _ _ r hqr hrt hx hy => (hZR ω r hqr hrt hx hy).2.2
  have hcell : ∀ n k, k < 2 ^ n →
      AEStronglyMeasurable (ΔI n k) P ∧
      Integrable (fun ω => (ΔI n k ω) ^ 4) P ∧
      Integrable (fun ω => (ΔI n k ω) ^ 2) P ∧
      Integrable (ΔI n k) P ∧
      (∫ ω, (ΔI n k ω) ^ 4 ∂P ≤ 3 * R ^ 4 * (hn n) ^ 2) ∧
      (∫ ω, (ΔI n k ω) ^ 2 ∂P ≤ R ^ 2 * hn n) ∧
      (∫ ω, Mk n k ω ∂P = 0) ∧
      (∫ ω, Qk n k ω ∂P = ∫ ω, Qrk n k ω ∂P) := by
    intro n k hk
    have hqa : q ≤ tk n k := by
      exact dyadicPt_ge_left hqu n hk.le
    have hab : tk n k ≤ tk n (k + 1) := dyadicPt_mono hqu n (Nat.le_succ k) hk
    have hbt : tk n (k + 1) ≤ t :=
      (dyadicPt_le_right hqu n hk).trans hut
    have hstep_eq : (tk n (k + 1) : ℝ) - (tk n k : ℝ) = hn n := by
      rw [← NNReal.coe_sub hab]; exact dyadicPt_step hqu n hk
    obtain ⟨hξ1m, hξ1b⟩ := hξ_sm fz hfzc Cfz hCfz n k hk
    obtain ⟨hξ2m, hξ2b⟩ := hξ_sm fzz hfzzc Cfzz hCfzz n k hk
    obtain ⟨haem, hi4, hb4, hm1, _⟩ := stopped_ito_incr_moments hW hσ hσc hI hX hXc hY hYc
      hqa hab hbt hR hσR' hξ1m hCfz hξ1b
    obtain ⟨_, _, _, _, hm2_ξ2⟩ := stopped_ito_incr_moments hW hσ hσc hI hX hXc hY hYc
      hqa hab hbt hR hσR' hξ2m hCfzz hξ2b
    obtain ⟨_, _, _, _, hm2_1⟩ := stopped_ito_incr_moments hW hσ hσc hI hX hXc hY hYc
      hqa hab hbt hR hσR'
      (stronglyMeasurable_const : StronglyMeasurable[F (tk n k)] fun _ : Ω => (1 : ℝ))
      zero_le_one (fun _ => by norm_num)
    rw [hstep_eq] at hb4
    have hi2 : Integrable (fun ω => (ΔI n k ω) ^ 2) P :=
      ((integrable_const (1 : ℝ)).add hi4).mono' ((continuous_pow 2).comp_aestronglyMeasurable
        haem)
        (ae_of_all _ fun ω => by
          change ‖(ΔI n k ω) ^ 2‖ ≤ 1 + (ΔI n k ω) ^ 4
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [sq_nonneg ((ΔI n k ω) ^ 2 - 1)])
    have hi1 : Integrable (ΔI n k) P :=
      ((integrable_const (1 : ℝ)).add hi2).mono' haem (ae_of_all _ fun ω => by
        change ‖ΔI n k ω‖ ≤ 1 + (ΔI n k ω) ^ 2
        rw [Real.norm_eq_abs]; nlinarith [sq_nonneg (|ΔI n k ω| - 1), sq_abs (ΔI n k ω)])
    have hΔQ_le : ∀ᵐ ω ∂P, ΔQ n k ω ≤ R ^ 2 * hn n := by
      filter_upwards [hXc, hYc] with ω hcX hcY
      by_cases hlt : tk n k < τ ω
      · have hpos : q < τ ω := lt_of_le_of_lt hqa hlt
        have hle_s : (sk n k ω : ℝ) ≤ (sk n (k + 1) ω : ℝ) :=
          NNReal.coe_le_coe.mpr (hsk_Icc n k hk.le ω).2.1
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (sk n k ω : ℝ)) (b := (sk n (k + 1) ω : ℝ)) (C := R ^ 2)
          (f := fun r => (σ (Real.toNNReal r) ω) ^ 2) fun r hr => by
            rw [Set.uIoc_of_le hle_s] at hr
            have hqsk : (q : ℝ) ≤ (sk n k ω : ℝ) := NNReal.coe_le_coe.mpr (hsk_Icc n k hk.le ω).1
            have hnn : 0 ≤ r := le_trans (NNReal.coe_nonneg q) (hqsk.trans hr.1.le)
            have hqr : q ≤ Real.toNNReal r := by
              rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hnn]; exact hqsk.trans hr.1.le
            have hrτ' : Real.toNNReal r ≤ τ' ω := by
              rw [Real.toNNReal_le_iff_le_coe]
              exact hr.2.trans (NNReal.coe_le_coe.mpr (hsk_Icc n (k + 1) hk ω).2.2)
            have hσb := (hon_alive ω hcX hcY hpos _ hqr hrτ').2.2.2.1
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hσb 2
        have hnn_int : 0 ≤ ΔQ n k ω :=
          intervalIntegral.integral_nonneg hle_s fun _ _ => sq_nonneg _
        rw [Real.norm_eq_abs, abs_of_nonneg hnn_int, abs_of_nonneg (sub_nonneg.mpr hle_s)] at hbd
        exact hbd.trans (mul_le_mul_of_nonneg_left (hsk_len n k hk ω) (sq_nonneg R))
      · have heq := ((hξ_alive n k hk ω hcX hcY).2 (le_of_not_gt hlt)).2.2
        simp only [ΔQ, heq, intervalIntegral.integral_same]
        exact mul_nonneg (sq_nonneg R) (hhn_pos n).le
    have hΔQ_m : AEStronglyMeasurable (ΔQ n k) P :=
      aestronglyMeasurable_stopped_rintegral
        (fun r => (adapted_measurable hσ _).pow_const 2)
        (hσc.mono fun _ hc => (hc.comp continuous_real_toNNReal).pow 2)
        hqu (aemeasurable_const.min hτ_aem) (aemeasurable_const.min hτ_aem)
        fun ω => ⟨(hsk_Icc n k hk.le ω).1, (hsk_Icc n k hk.le ω).2.1,
          (hsk_Icc n (k + 1) hk ω).2.2.trans (hτ'_Icc ω).2⟩
    have hΔQ_int : Integrable (ΔQ n k) P :=
      (integrable_const (R ^ 2 * hn n)).mono' hΔQ_m (by
        filter_upwards [hΔQ_le] with ω hle
        have hnn : 0 ≤ ΔQ n k ω := intervalIntegral.integral_nonneg
          (NNReal.coe_le_coe.mpr (hsk_Icc n k hk.le ω).2.1) fun _ _ => sq_nonneg _
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact hle)
    have hb2 : ∫ ω, (ΔI n k ω) ^ 2 ∂P ≤ R ^ 2 * hn n := by
      simp only [one_mul] at hm2_1
      change ∫ ω, (ΔI n k ω) ^ 2 ∂P = ∫ ω, ΔQ n k ω ∂P at hm2_1
      rw [hm2_1]
      calc ∫ ω, ΔQ n k ω ∂P ≤ ∫ _ : Ω, R ^ 2 * hn n ∂P :=
            integral_mono_ae hΔQ_int (integrable_const _) hΔQ_le
        _ = R ^ 2 * hn n := by simp
    have hq_eq : ∫ ω, Qk n k ω ∂P = ∫ ω, Qrk n k ω ∂P := by
      simp only [Qk, Qrk, integral_const_mul]
      exact congrArg ((1 / 2 : ℝ) * ·) hm2_ξ2
    exact ⟨haem, hi4, hi2, hi1, hb4, hb2, hm1, hq_eq⟩
  -- ΔA bound on Ω₀
  have hΔA_le : ∀ n k, k < 2 ^ n → ∀ᵐ ω ∂P, |ΔA n k ω| ≤ R * hn n := by
    intro n k hk
    filter_upwards [hXc, hYc] with ω hcX hcY
    by_cases hlt : tk n k < τ ω
    · have hpos : q < τ ω := lt_of_le_of_lt
        (by exact dyadicPt_ge_left hqu n hk.le) hlt
      have hle_s : (sk n k ω : ℝ) ≤ (sk n (k + 1) ω : ℝ) :=
        NNReal.coe_le_coe.mpr (hsk_Icc n k hk.le ω).2.1
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (sk n k ω : ℝ)) (b := (sk n (k + 1) ω : ℝ)) (C := R)
        (f := fun r => μ (Real.toNNReal r) ω) fun r hr => by
          rw [Set.uIoc_of_le hle_s] at hr
          have hqsk : (q : ℝ) ≤ (sk n k ω : ℝ) := NNReal.coe_le_coe.mpr (hsk_Icc n k hk.le ω).1
          have hnn : 0 ≤ r := le_trans (NNReal.coe_nonneg q) (hqsk.trans hr.1.le)
          have hqr : q ≤ Real.toNNReal r := by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hnn]; exact hqsk.trans hr.1.le
          have hrτ' : Real.toNNReal r ≤ τ' ω := by
            rw [Real.toNNReal_le_iff_le_coe]
            exact hr.2.trans (NNReal.coe_le_coe.mpr (hsk_Icc n (k + 1) hk ω).2.2)
          rw [Real.norm_eq_abs]
          exact (hon_alive ω hcX hcY hpos _ hqr hrτ').2.2.1
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle_s)] at hbd
      exact hbd.trans (mul_le_mul_of_nonneg_left (hsk_len n k hk ω) hR)
    · have heq := ((hξ_alive n k hk ω hcX hcY).2 (le_of_not_gt hlt)).2.2
      simp only [ΔA, heq, intervalIntegral.integral_same, abs_zero]
      exact mul_nonneg hR (hhn_pos n).le
  -- Integrability of all 6 pieces per cell k < 2^n
  have hpieces_int : ∀ n k, k < 2 ^ n →
      Integrable (Tk n k) P ∧ Integrable (Dk n k) P ∧ Integrable (Mk n k) P ∧
      Integrable (Qk n k) P ∧ Integrable (Qrk n k) P ∧ Integrable (Qek n k) P ∧
      Integrable (Rmk n k) P := by
    intro n k hk
    obtain ⟨hΔIm, hΔI4, hΔI2, hΔI1, _, _, _, _⟩ := hcell n k hk
    obtain ⟨hξ1m, hξ1b⟩ := hξ_sm fz hfzc Cfz hCfz n k hk
    obtain ⟨hξ2m, hξ2b⟩ := hξ_sm fzz hfzzc Cfzz hCfzz n k hk
    have hξ1a : AEStronglyMeasurable (ξ1 n k) P := (hξ1m.mono (F.le _)).aestronglyMeasurable
    have hξ2a : AEStronglyMeasurable (ξ2 n k) P := (hξ2m.mono (F.le _)).aestronglyMeasurable
    have hsk0_m : AEMeasurable (sk n k) P := aemeasurable_const.min hτ_aem
    have hsk1_m : AEMeasurable (sk n (k + 1)) P := aemeasurable_const.min hτ_aem
    have hZk0 := aemeasurable_stopped_eval hZm hZc hsk0_m
      fun ω => (hsk_Icc n k hk.le ω).2.2.trans (hτ'_Icc ω).2
    have hZk1 := aemeasurable_stopped_eval hZm hZc hsk1_m
      fun ω => (hsk_Icc n (k + 1) hk ω).2.2.trans (hτ'_Icc ω).2
    have hΔAm : AEStronglyMeasurable (ΔA n k) P :=
      aestronglyMeasurable_stopped_rintegral (fun r => adapted_measurable hμ _)
        (hμc.mono fun _ hc => hc.comp continuous_real_toNNReal) hqu hsk0_m hsk1_m
        fun ω => ⟨(hsk_Icc n k hk.le ω).1, (hsk_Icc n k hk.le ω).2.1,
          (hsk_Icc n (k + 1) hk ω).2.2.trans (hτ'_Icc ω).2⟩
    have hΔQm : AEStronglyMeasurable (ΔQ n k) P :=
      aestronglyMeasurable_stopped_rintegral (fun r => (adapted_measurable hσ _).pow_const 2)
        (hσc.mono fun _ hc => (hc.comp continuous_real_toNNReal).pow 2) hqu hsk0_m hsk1_m
        fun ω => ⟨(hsk_Icc n k hk.le ω).1, (hsk_Icc n k hk.le ω).2.1,
          (hsk_Icc n (k + 1) hk ω).2.2.trans (hτ'_Icc ω).2⟩
    have hiT : Integrable (Tk n k) P := by
      have hm1 := hfc.comp_aestronglyMeasurable
        ((NNReal.continuous_coe.measurable.comp_aemeasurable hsk1_m).aestronglyMeasurable.prodMk
          hZk1)
      have hm0 := hfc.comp_aestronglyMeasurable
        ((NNReal.continuous_coe.measurable.comp_aemeasurable hsk0_m).aestronglyMeasurable.prodMk
          hZk1)
      refine (integrable_const (2 * Cf)).mono' ((hm1.sub hm0).indicator hBm) ?_
      filter_upwards [hXc, hYc] with ω hcX hcY
      dsimp only [Tk]; rw [Real.norm_eq_abs]
      by_cases hωB : ω ∈ B
      · rw [Set.indicator_of_mem hωB]
        rcases eq_or_lt_of_le (pairExit_mem_Icc X Y hqt M ω).1 with hqeq | hpos
        · have hs0 : sk n k ω = q := le_antisymm
            ((min_le_right _ _).trans hqeq.symm.le) (hsk_Icc n k hk.le ω).1
          have hs1 : sk n (k + 1) ω = q := le_antisymm
            ((min_le_right _ _).trans hqeq.symm.le) (hsk_Icc n (k + 1) hk ω).1
          rw [hs0, hs1, sub_self, abs_zero]; positivity
        · have z1 := (hon_alive ω hcX hcY hpos _ (hsk_Icc n (k + 1) hk ω).1
            (hsk_Icc n (k + 1) hk ω).2.2).2.1
          have m1 : ((sk n (k + 1) ω : ℝ), Z (sk n (k + 1) ω) ω) ∈ Kbox :=
            ⟨⟨NNReal.coe_le_coe.mpr (hsk_Icc n (k + 1) hk ω).1,
              NNReal.coe_le_coe.mpr ((hsk_Icc n (k + 1) hk ω).2.2.trans (hτ'_Icc ω).2)⟩,
              abs_le.mp z1⟩
          have m0 : ((sk n k ω : ℝ), Z (sk n (k + 1) ω) ω) ∈ Kbox :=
            ⟨⟨NNReal.coe_le_coe.mpr (hsk_Icc n k hk.le ω).1,
              NNReal.coe_le_coe.mpr ((hsk_Icc n k hk.le ω).2.2.trans (hτ'_Icc ω).2)⟩,
              abs_le.mp z1⟩
          have htri := abs_sub (f (sk n (k + 1) ω : ℝ) (Z (sk n (k + 1) ω) ω))
            (f (sk n k ω : ℝ) (Z (sk n (k + 1) ω) ω))
          linarith [hCf_b _ m1, hCf_b _ m0]
      · rw [Set.indicator_of_notMem hωB, abs_zero]; positivity
    have hiD : Integrable (Dk n k) P :=
      (integrable_const (Cfz * (R * hn n))).mono' (hξ1a.mul hΔAm) (by
        filter_upwards [hΔA_le n k hk] with ω hAb
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hξ1b ω) hAb (abs_nonneg _) hCfz)
    have hiM : Integrable (Mk n k) P :=
      (hΔI1.norm.const_mul Cfz).mono' (hξ1a.mul hΔIm) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_mul]; change |ξ1 n k ω| * |ΔI n k ω| ≤ Cfz * ‖ΔI n k ω‖
        rw [Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hξ1b ω) (abs_nonneg _))
    have hiQ : Integrable (Qk n k) P :=
      ((hΔI2.const_mul Cfzz).const_mul (1 / 2)).mono'
        (aestronglyMeasurable_const.mul (hξ2a.mul (hΔIm.pow 2))) (ae_of_all _ fun ω => by
          change |(1 / 2 : ℝ) * (ξ2 n k ω * (ΔI n k ω) ^ 2)| ≤ (1 / 2) * (Cfzz * (ΔI n k ω) ^ 2)
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_of_nonneg (sq_nonneg (ΔI n k ω))]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hξ2b ω) (sq_nonneg _))
            (by norm_num))
    have hiQr : Integrable (Qrk n k) P :=
      (integrable_const ((1 / 2) * (Cfzz * (R ^ 2 * hn n)))).mono'
        (aestronglyMeasurable_const.mul (hξ2a.mul hΔQm)) (by
          filter_upwards [hXc, hYc] with ω hcX hcY
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num)]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          by_cases hlt : tk n k < τ ω
          · have hpos : q < τ ω := lt_of_le_of_lt
              (by exact dyadicPt_ge_left hqu n hk.le) hlt
            have hle_s := NNReal.coe_le_coe.mpr (hsk_Icc n k hk.le ω).2.1
            have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
              (a := (sk n k ω : ℝ)) (b := (sk n (k + 1) ω : ℝ)) (C := R ^ 2)
              (f := fun r => (σ (Real.toNNReal r) ω) ^ 2) fun r hr => by
                rw [Set.uIoc_of_le hle_s] at hr
                have hqsk := NNReal.coe_le_coe.mpr (hsk_Icc n k hk.le ω).1
                have hnn : 0 ≤ r := le_trans (NNReal.coe_nonneg q) (hqsk.trans hr.1.le)
                have hqr : q ≤ Real.toNNReal r := by
                  rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hnn]; exact hqsk.trans hr.1.le
                have hrτ' : Real.toNNReal r ≤ τ' ω := by
                  rw [Real.toNNReal_le_iff_le_coe]
                  exact hr.2.trans (NNReal.coe_le_coe.mpr (hsk_Icc n (k + 1) hk ω).2.2)
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _)
                  (hon_alive ω hcX hcY hpos _ hqr hrτ').2.2.2.1 2
            rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle_s)] at hbd
            exact mul_le_mul (hξ2b ω)
              (hbd.trans (mul_le_mul_of_nonneg_left (hsk_len n k hk ω) (sq_nonneg R)))
              (abs_nonneg _) hCfzz
          · have h0 := ((hξ_alive n k hk ω hcX hcY).2 (le_of_not_gt hlt)).2.1
            rw [h0, abs_zero, zero_mul]; positivity)
    have hiQe : Integrable (Qek n k) P := by
      have hdom : Integrable (fun ω =>
          (1 / 2) * Cfzz * ((R * hn n) ^ 2 + 2 * (R * hn n) * |ΔI n k ω|)) P :=
        ((integrable_const _).add (hΔI1.norm.const_mul _)).const_mul _
      have hae_m : AEStronglyMeasurable (Qek n k) P :=
        aestronglyMeasurable_const.mul (hξ2a.mul
          ((hΔAm.pow 2).add ((aestronglyMeasurable_const.mul hΔAm).mul hΔIm)))
      refine hdom.mono' hae_m ?_
      filter_upwards [hΔA_le n k hk] with ω hAb
      change |(1 / 2 : ℝ) * (ξ2 n k ω * ((ΔA n k ω) ^ 2 + 2 * ΔA n k ω * ΔI n k ω))| ≤
        (1 / 2) * Cfzz * ((R * hn n) ^ 2 + 2 * (R * hn n) * ‖ΔI n k ω‖)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h1 := abs_add_le ((ΔA n k ω) ^ 2) (2 * ΔA n k ω * ΔI n k ω)
      have h2 : |(ΔA n k ω) ^ 2| ≤ (R * hn n) ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hAb 2
      have h3 : |2 * ΔA n k ω * ΔI n k ω| ≤ 2 * (R * hn n) * |ΔI n k ω| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have : 2 * |ΔA n k ω| ≤ 2 * (R * hn n) := by linarith
        exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
      have h4 : |(ΔA n k ω) ^ 2 + 2 * ΔA n k ω * ΔI n k ω| ≤
          (R * hn n) ^ 2 + 2 * (R * hn n) * |ΔI n k ω| := by linarith
      have h5 := mul_le_mul (hξ2b ω) h4 (abs_nonneg _) hCfzz
      rw [Real.norm_eq_abs]
      linarith
    have hiRm : Integrable (Rmk n k) P := by
      have c0 := (NNReal.continuous_coe.measurable.comp_aemeasurable hsk0_m).aestronglyMeasurable
      have hRm_m : AEStronglyMeasurable (Rmk n k) P :=
        ((((hfc.comp_aestronglyMeasurable (c0.prodMk hZk1)).sub
          (hfc.comp_aestronglyMeasurable (c0.prodMk hZk0))).sub
          ((hfzc.comp_aestronglyMeasurable (c0.prodMk hZk0)).mul (hZk1.sub hZk0))).sub
          ((aestronglyMeasurable_const.mul
            (hfzzc.comp_aestronglyMeasurable (c0.prodMk hZk0))).mul
            ((hZk1.sub hZk0).pow 2))).indicator hBm
      refine (integrable_const (2 * Cf + Cfz * (2 * R) + (1 / 2) * Cfzz * (2 * R) ^ 2)).mono'
        hRm_m ?_
      filter_upwards [hXc, hYc] with ω hcX hcY
      dsimp only [Rmk]; rw [Real.norm_eq_abs]
      by_cases hωB : ω ∈ B
      · rw [Set.indicator_of_mem hωB]
        by_cases hlt : tk n k < τ ω
        · have hpos : q < τ ω := lt_of_le_of_lt
            (by exact dyadicPt_ge_left hqu n hk.le) hlt
          have p0 := (hon_alive ω hcX hcY hpos _ (hsk_Icc n k hk.le ω).1
            (hsk_Icc n k hk.le ω).2.2)
          have p1 := (hon_alive ω hcX hcY hpos _ (hsk_Icc n (k + 1) hk ω).1
            (hsk_Icc n (k + 1) hk ω).2.2)
          have m01 : ((sk n k ω : ℝ), Z (sk n (k + 1) ω) ω) ∈ Kbox :=
            ⟨p0.1.1, abs_le.mp p1.2.1⟩
          have hdz : |ΔZ n k ω| ≤ 2 * R := by
            have := abs_sub (Z (sk n (k + 1) ω) ω) (Z (sk n k ω) ω)
            linarith [p0.2.1, p1.2.1]
          have b1 : |f (sk n k ω : ℝ) (Z (sk n (k + 1) ω) ω) -
              f (sk n k ω : ℝ) (Z (sk n k ω) ω)| ≤ 2 * Cf := by
            have := abs_sub (f (sk n k ω : ℝ) (Z (sk n (k + 1) ω) ω))
              (f (sk n k ω : ℝ) (Z (sk n k ω) ω))
            linarith [hCf_b _ m01, hCf_b _ p0.1]
          have b2 : |fz (sk n k ω : ℝ) (Z (sk n k ω) ω) * ΔZ n k ω| ≤ Cfz * (2 * R) := by
            rw [abs_mul]; exact mul_le_mul (hCfz_b _ p0.1) hdz (abs_nonneg _) hCfz
          have b3 : |(1 / 2) * fzz (sk n k ω : ℝ) (Z (sk n k ω) ω) * (ΔZ n k ω) ^ 2| ≤
              (1 / 2) * Cfzz * (2 * R) ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow]
            have := mul_le_mul (hCfzz_b _ p0.1) (pow_le_pow_left₀ (abs_nonneg _) hdz 2)
              (by positivity) hCfzz
            linarith
          have t1 := abs_sub
            (f (sk n k ω : ℝ) (Z (sk n (k + 1) ω) ω) - f (sk n k ω : ℝ) (Z (sk n k ω) ω) -
              fz (sk n k ω : ℝ) (Z (sk n k ω) ω) * ΔZ n k ω)
            ((1 / 2) * fzz (sk n k ω : ℝ) (Z (sk n k ω) ω) * (ΔZ n k ω) ^ 2)
          have t2 := abs_sub
            (f (sk n k ω : ℝ) (Z (sk n (k + 1) ω) ω) - f (sk n k ω : ℝ) (Z (sk n k ω) ω))
            (fz (sk n k ω : ℝ) (Z (sk n k ω) ω) * ΔZ n k ω)
          linarith
        · have heq := ((hξ_alive n k hk ω hcX hcY).2 (le_of_not_gt hlt)).2.2
          have hdz0 : ΔZ n k ω = 0 := by simp [ΔZ, heq]
          simp only [heq, hdz0, sub_self, mul_zero, sq, abs_zero]
          positivity
      · rw [Set.indicator_of_notMem hωB, abs_zero]; positivity
    exact ⟨hiT, hiD, hiM, hiQ, hiQr, hiQe, hiRm⟩
  -- For every n, LHS integral = ∫ ∑ Tk + ∫ ∑ Dk + ∫ ∑ Qrk + ∑ ∫ Qek + ∑ ∫ Rmk
  have hdecomp : ∀ n : ℕ,
      ∫ ω, B.indicator (fun ω' => f (τ' ω' : ℝ) (Z (τ' ω') ω') - f (q : ℝ) (Z q ω')) ω ∂P =
      (∫ ω, (∑ k ∈ Finset.range (2 ^ n), Tk n k ω) ∂P) +
      (∫ ω, (∑ k ∈ Finset.range (2 ^ n), Dk n k ω) ∂P) +
      (∫ ω, (∑ k ∈ Finset.range (2 ^ n), Qrk n k ω) ∂P) +
      (∑ k ∈ Finset.range (2 ^ n), ∫ ω, Qek n k ω ∂P) +
      (∑ k ∈ Finset.range (2 ^ n), ∫ ω, Rmk n k ω ∂P) := by
    intro n
    have hae : ∀ᵐ ω ∂P,
        B.indicator (fun ω' => f (τ' ω' : ℝ) (Z (τ' ω') ω') - f (q : ℝ) (Z q ω')) ω =
        ∑ k ∈ Finset.range (2 ^ n),
          (Tk n k ω + Dk n k ω + Mk n k ω + Qk n k ω + Qek n k ω + Rmk n k ω) := by
      filter_upwards [hΩ₀] with ω ⟨hcX, hcY, _, _, _, hsde⟩
      have htel : f (τ' ω : ℝ) (Z (τ' ω) ω) - f (q : ℝ) (Z q ω) =
          ∑ k ∈ Finset.range (2 ^ n),
            (f (sk n (k + 1) ω : ℝ) (Z (sk n (k + 1) ω) ω) -
              f (sk n k ω : ℝ) (Z (sk n k ω) ω)) := by
        have h0 : sk n 0 ω = q := by
          change min (dyadicPt q u₀ n 0) (τ ω) = q
          rw [dyadicPt_zero]; exact min_eq_left (pairExit_mem_Icc X Y hqt M ω).1
        have hl : sk n (2 ^ n) ω = τ' ω := by
          change min (dyadicPt q u₀ n (2 ^ n)) (τ ω) = min u₀ (τ ω)
          rw [dyadicPt_last hqu n]
        have : ∀ m : ℕ, ∑ k ∈ Finset.range m,
            (f (sk n (k + 1) ω : ℝ) (Z (sk n (k + 1) ω) ω) -
              f (sk n k ω : ℝ) (Z (sk n k ω) ω)) =
            f (sk n m ω : ℝ) (Z (sk n m ω) ω) - f (sk n 0 ω : ℝ) (Z (sk n 0 ω) ω) := by
          intro m; induction m with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, ih]; ring
        rw [this, hl, h0]
      have hcell_eq : ∀ k ∈ Finset.range (2 ^ n),
          B.indicator (fun ω' => f (sk n (k + 1) ω' : ℝ) (Z (sk n (k + 1) ω') ω') -
            f (sk n k ω' : ℝ) (Z (sk n k ω') ω')) ω =
          Tk n k ω + Dk n k ω + Mk n k ω + Qk n k ω + Qek n k ω + Rmk n k ω := by
        intro k hk
        have hk_lt : k < 2 ^ n := Finset.mem_range.mp hk
        have hdz : ΔZ n k ω = ΔA n k ω + ΔI n k ω := hsde (sk n k ω) (sk n (k + 1) ω)
        by_cases hlt : tk n k < τ ω
        · obtain ⟨h1, h2⟩ := (hξ_alive n k hk_lt ω hcX hcY).1 hlt
          by_cases hωB : ω ∈ B
          · simp only [Tk, Dk, Mk, Qk, Qek, Rmk, h1, h2, Set.indicator_of_mem hωB, hdz]
            ring
          · simp [Tk, Dk, Mk, Qk, Qek, Rmk, h1, h2, Set.indicator_of_notMem hωB]
        · obtain ⟨h1, h2, hs⟩ := (hξ_alive n k hk_lt ω hcX hcY).2 (le_of_not_gt hlt)
          have hdz0 : ΔZ n k ω = 0 := by simp [ΔZ, hs]
          have hT0 : Tk n k ω = 0 := by
            by_cases hωB : ω ∈ B
            · simp only [Tk, Set.indicator_of_mem hωB, hs, sub_self]
            · exact Set.indicator_of_notMem hωB _
          have hR0 : Rmk n k ω = 0 := by
            by_cases hωB : ω ∈ B
            · simp only [Rmk, Set.indicator_of_mem hωB, hs, hdz0]; ring
            · exact Set.indicator_of_notMem hωB _
          have hL0 : B.indicator (fun ω' => f (sk n (k + 1) ω' : ℝ) (Z (sk n (k + 1) ω') ω') -
              f (sk n k ω' : ℝ) (Z (sk n k ω') ω')) ω = 0 := by
            by_cases hωB : ω ∈ B <;> simp [hωB, hs]
          simp only [hL0, hT0, hR0, Dk, Mk, Qk, Qek, h1, h2, zero_mul, mul_zero, add_zero]
      trans (∑ k ∈ Finset.range (2 ^ n),
        B.indicator (fun ω' => f (sk n (k + 1) ω' : ℝ) (Z (sk n (k + 1) ω') ω') -
          f (sk n k ω' : ℝ) (Z (sk n k ω') ω')) ω)
      · by_cases hωB : ω ∈ B
        · simp only [Set.indicator_of_mem hωB, htel]
        · simp [Set.indicator_of_notMem hωB]
      · exact Finset.sum_congr rfl hcell_eq
    exact finset_integral_decomp6 P (Finset.range (2 ^ n))
      (Tk n) (Dk n) (Mk n) (Qk n) (Qrk n) (Qek n) (Rmk n)
      (fun k hk => (hpieces_int n k (Finset.mem_range.mp hk)).1)
      (fun k hk => (hpieces_int n k (Finset.mem_range.mp hk)).2.1)
      (fun k hk => (hpieces_int n k (Finset.mem_range.mp hk)).2.2.1)
      (fun k hk => (hpieces_int n k (Finset.mem_range.mp hk)).2.2.2.1)
      (fun k hk => (hpieces_int n k (Finset.mem_range.mp hk)).2.2.2.2.1)
      (fun k hk => (hpieces_int n k (Finset.mem_range.mp hk)).2.2.2.2.2.1)
      (fun k hk => (hpieces_int n k (Finset.mem_range.mp hk)).2.2.2.2.2.2)
      (fun k hk => (hcell n k (Finset.mem_range.mp hk)).2.2.2.2.2.2.1)
      (fun k hk => (hcell n k (Finset.mem_range.mp hk)).2.2.2.2.2.2.2)
      (integral_congr_ae hae)
  have hlim_T : Tendsto (fun n => ∫ ω, (∑ k ∈ Finset.range (2 ^ n), Tk n k ω) ∂P) atTop
      (nhds (∫ ω, B.indicator (fun ω' =>
        ∫ r in (q : ℝ)..(τ' ω' : ℝ), ft r (Z (Real.toNNReal r) ω')) ω ∂P)) :=
    stopped_ito_time_tendsto hXc hYc (fun _ _ => rfl) hqu hqt M R T hT_pos rfl f ft hftc hdf_t
      Cft hCft hCft_b
      (fun ω hcX hcY hpos r hqr hrτ' => (hon_alive ω hcX hcY hpos r hqr hrτ').2.1)
      (fun n k hk => (hpieces_int n k hk).1.aestronglyMeasurable)
  have hlim_D : Tendsto (fun n => ∫ ω, (∑ k ∈ Finset.range (2 ^ n), Dk n k ω) ∂P) atTop
      (nhds (∫ ω, B.indicator (fun ω' =>
        ∫ r in (q : ℝ)..(τ' ω' : ℝ),
          fz r (Z (Real.toNNReal r) ω') * μ (Real.toNNReal r) ω') ω ∂P)) :=
    stopped_ito_frozen_tendsto hXc hYc (fun _ _ => rfl) hqu hqt M R T hT_pos rfl fz hfzc Cfz hCfz
      hCfz_b μ R hR hμc
      (fun ω hcX hcY hpos r hqr hrτ' => (hon_alive ω hcX hcY hpos r hqr hrτ').2.2.1)
      ξ1 (fun n k hk => (hpieces_int n k hk).2.1.aestronglyMeasurable)
      (fun n k hk => (hξ_sm fz hfzc Cfz hCfz n k hk).2)
      (fun n k hk ω hcX hcY =>
        ⟨fun h => ((hξ_alive n k hk ω hcX hcY).1 h).1,
         fun h => ((hξ_alive n k hk ω hcX hcY).2 h).1⟩)
  have hlim_Q : Tendsto (fun n => ∫ ω, (∑ k ∈ Finset.range (2 ^ n), Qrk n k ω) ∂P) atTop
      (nhds (∫ ω, B.indicator (fun ω' =>
        ∫ r in (q : ℝ)..(τ' ω' : ℝ),
          ((1 / 2) * fzz r (Z (Real.toNNReal r) ω')) * (σ (Real.toNNReal r) ω') ^ 2) ω ∂P)) :=
    stopped_ito_quad_tendsto hXc hYc (fun _ _ => rfl) hqu hqt M R T hT_pos rfl
      fzz hfzzc Cfzz hCfzz hCfzz_b σ hσc
      (fun ω hcX hcY hpos r hqr hrτ' => (hon_alive ω hcX hcY hpos r hqr hrτ').2.2.2.1)
      ξ2 (fun n k hk => (hpieces_int n k hk).2.2.2.2.1)
      (fun n k hk => (hξ_sm fzz hfzzc Cfzz hCfzz n k hk).2)
      (fun n k hk ω hcX hcY =>
        ⟨fun h => ((hξ_alive n k hk ω hcX hcY).1 h).2,
         fun h => ((hξ_alive n k hk ω hcX hcY).2 h).2.1⟩)
  have hlim_Qe : Tendsto (fun n => ∑ k ∈ Finset.range (2 ^ n), ∫ ω, Qek n k ω ∂P)
      atTop (nhds 0) :=
    stopped_ito_qerr_tendsto hT_pos hCfzz hR Qek ΔA ΔI ξ2 (fun _ _ _ => by dsimp only [Qek]; ring)
      (fun n k hk => (hpieces_int n k hk).2.2.2.2.2.1)
      (fun n k hk => (hcell n k hk).2.2.1)
      (fun n k hk => (hcell n k hk).2.2.2.2.2.1)
      (fun n k hk => (hξ_sm fzz hfzzc Cfzz hCfzz n k hk).2)
      hΔA_le
  have hlim_Rm : Tendsto (fun n => ∑ k ∈ Finset.range (2 ^ n), ∫ ω, Rmk n k ω ∂P)
      atTop (nhds 0) :=
    stopped_ito_rem_tendsto hT_pos hCfzz f fz fzz hfzzc hdf_z hdf_zz hCfzz_b Rmk ΔA ΔI
      (fun n k hk => (hpieces_int n k hk).2.2.2.2.2.2)
      (fun n k hk => (hcell n k hk).2.2.1)
      (fun n k hk => (hcell n k hk).2.1)
      (fun n k hk => (hcell n k hk).2.2.2.2.2.1)
      (fun n k hk => (hcell n k hk).2.2.2.2.1)
      (fun n k hk => by
        filter_upwards [hΩ₀, hΔA_le n k hk] with ω ⟨hcX, hcY, _, _, _, hsde⟩ hAb
        refine ⟨hAb, ?_⟩
        by_cases hωB : ω ∈ B
        · by_cases hlt : tk n k < τ ω
          · have hpos : q < τ ω := lt_of_le_of_lt (dyadicPt_ge_left hqu n hk.le) hlt
            refine Or.inr ⟨(sk n k ω : ℝ),
              ⟨NNReal.coe_le_coe.mpr (hsk_Icc n k hk.le ω).1,
               NNReal.coe_le_coe.mpr ((hsk_Icc n k hk.le ω).2.2.trans (hτ'_Icc ω).2)⟩,
              Z (sk n k ω) ω, Z (sk n (k + 1) ω) ω,
              (hon_alive ω hcX hcY hpos _ (hsk_Icc n k hk.le ω).1 (hsk_Icc n k hk.le ω).2.2).2.1,
              (hon_alive ω hcX hcY hpos _ (hsk_Icc n (k + 1) hk ω).1
                (hsk_Icc n (k + 1) hk ω).2.2).2.1,
              hsde _ _, Set.indicator_of_mem hωB _⟩
          · left
            have hs := ((hξ_alive n k hk ω hcX hcY).2 (le_of_not_gt hlt)).2.2
            simp [Rmk, Set.indicator_of_mem hωB, ΔZ, hs]
        · exact Or.inl (Set.indicator_of_notMem hωB _))
  -- Combine all 5 limits!
  have hsum_tend : Tendsto (fun _ : ℕ =>
      ∫ ω, B.indicator (fun ω' => f (τ' ω' : ℝ) (Z (τ' ω') ω') - f (q : ℝ) (Z q ω')) ω ∂P)
      atTop (nhds (((((∫ ω, B.indicator (fun ω' =>
        ∫ r in (q : ℝ)..(τ' ω' : ℝ), ft r (Z (Real.toNNReal r) ω')) ω ∂P) +
        (∫ ω, B.indicator (fun ω' =>
          ∫ r in (q : ℝ)..(τ' ω' : ℝ), fz r (Z (Real.toNNReal r) ω') *
            μ (Real.toNNReal r) ω') ω ∂P)) +
        (∫ ω, B.indicator (fun ω' =>
          ∫ r in (q : ℝ)..(τ' ω' : ℝ),
            ((1 / 2) * fzz r (Z (Real.toNNReal r) ω')) * (σ (Real.toNNReal r) ω') ^ 2) ω ∂P)) +
              0) + 0)) :=
    ((((hlim_T.add hlim_D).add hlim_Q).add hlim_Qe).add hlim_Rm).congr fun n => (hdecomp n).symm
  rw [add_zero, add_zero] at hsum_tend
  rw [tendsto_const_nhds_iff.mp hsum_tend]
  exact stopped_ito_merge_rhs hXc hYc hqu hqt M hBm hτ'_aem
    (fun r ω => ft r (Z (Real.toNNReal r) ω))
    (fun r ω => fz r (Z (Real.toNNReal r) ω) * μ (Real.toNNReal r) ω)
    (fun r ω => ((1 / 2) * fzz r (Z (Real.toNNReal r) ω)) * (σ (Real.toNNReal r) ω) ^ 2)
    Cft (Cfz * R) ((1 / 2) * Cfzz * R ^ 2) hCft (mul_nonneg hCfz hR) (by positivity)
    (fun r => hftc.measurable.comp (measurable_const.prodMk (hZm _)))
    (fun r => (hfzc.measurable.comp (measurable_const.prodMk (hZm _))).mul (adapted_measurable hμ
      _))
    (fun r => (measurable_const.mul (hfzzc.measurable.comp
      (measurable_const.prodMk (hZm _)))).mul ((adapted_measurable hσ _).pow_const 2))
    (hZc.mono fun _ hc => hftc.comp (continuous_id.prodMk (hc.comp continuous_real_toNNReal)))
    (hΩ₀.mono fun _ h => (hfzc.comp (continuous_id.prodMk
      ((h.2.1.sub h.1).comp continuous_real_toNNReal))).mul
      (h.2.2.1.comp continuous_real_toNNReal))
    (hΩ₀.mono fun _ h => (continuous_const.mul (hfzzc.comp (continuous_id.prodMk
      ((h.2.1.sub h.1).comp continuous_real_toNNReal)))).mul
      ((h.2.2.2.1.comp continuous_real_toNNReal).pow 2))
    (fun ω hcX hcY hpos r hqr hrτ' => by
      simpa [Real.toNNReal_coe] using hCft_b _ (hon_alive ω hcX hcY hpos r hqr hrτ').1)
    (fun ω hcX hcY hpos r hqr hrτ' => by
      simp only [Real.toNNReal_coe, abs_mul]
      have ha := hon_alive ω hcX hcY hpos r hqr hrτ'
      exact mul_le_mul (hCfz_b _ ha.1) ha.2.2.1 (abs_nonneg _) hCfz)
    (fun ω hcX hcY hpos r hqr hrτ' => by
      simp only [Real.toNNReal_coe, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_nonneg (sq_nonneg (σ r ω))]
      have ha := hon_alive ω hcX hcY hpos r hqr hrτ'
      have hsq : (σ r ω) ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs (σ r ω)]; exact pow_le_pow_left₀ (abs_nonneg _) ha.2.2.2.1 2
      linarith [mul_le_mul (hCfzz_b _ ha.1) hsq (sq_nonneg _) hCfzz])

/-! ## Section 5: Weak comparison, strict comparison, and pathwise inverse comparison -/

/-- Helper to glue `HasDerivAt` across a threshold `c : ℝ` when left and right derivatives agree.
  -/
private lemma hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {d c : ℝ}
    (hl : HasDerivWithinAt f d (Set.Iic c) c) (hr : HasDerivWithinAt f d (Set.Ici c) c) :
    HasDerivAt f d c := by
  rw [← hasDerivWithinAt_univ, show (Set.univ : Set ℝ) = Set.Iic c ∪ Set.Ici c by
    ext y; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ici, true_iff]
    exact le_total y c]
  exact hl.union hr

private lemma hasDerivAt_if_le {c : ℝ} {f₁ f₂ : ℝ → ℝ} {d : ℝ}
    (heq : f₁ c = f₂ c) (d₁ d₂ : ℝ → ℝ)
    (hd₁ : ∀ x, HasDerivAt f₁ (d₁ x) x) (hd₂ : ∀ x, HasDerivAt f₂ (d₂ x) x)
    (hdeq : d₁ c = d) (hdeq₂ : d₂ c = d) (x : ℝ) :
    HasDerivAt (fun y => if y ≤ c then f₁ y else f₂ y) (if x ≤ c then d₁ x else d₂ x) x := by
  rcases lt_trichotomy x c with hlt | rfl | hgt
  · simp only [hlt.le, ↓reduceIte]
    exact (hd₁ x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy => if_pos (le_of_lt hy))
  · simp only [le_refl, ↓reduceIte, hdeq]
    refine hasDerivAt_of_Iic_Ici ?_ ?_
    · exact (hdeq ▸ (hd₁ x).hasDerivWithinAt (s := Set.Iic x)).congr
        (fun y hy => if_pos hy) (if_pos le_rfl)
    · refine (hdeq₂ ▸ (hd₂ x).hasDerivWithinAt (s := Set.Ici x)).congr
        (fun y hy => ?_) (by simp [heq])
      have hy' : x ≤ y := hy
      rcases eq_or_lt_of_le hy' with rfl | hlt
      · simp [heq]
      · exact if_neg (not_le_of_gt hlt)
  · simp only [not_le_of_gt hgt, ↓reduceIte]
    exact (hd₂ x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun y hy => if_neg (not_le_of_gt hy))

/-- Cubic `C^2` regularization of `max x 0` on `[0, ε]`. -/
private noncomputable def posReg0 (ε x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if x ≤ ε then (ε * x ^ 3 - (1 / 2) * x ^ 4) / ε ^ 3
  else x - ε / 2

private noncomputable def posReg1 (ε x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if x ≤ ε then (3 * ε * x ^ 2 - 2 * x ^ 3) / ε ^ 3
  else 1

private noncomputable def posReg2 (ε x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if x ≤ ε then (6 * ε * x - 6 * x ^ 2) / ε ^ 3
  else 0

private lemma posReg_props {ε : ℝ} (hε : 0 < ε) :
    Continuous (posReg0 ε) ∧ Continuous (posReg1 ε) ∧ Continuous (posReg2 ε) ∧
    (∀ x, HasDerivAt (posReg0 ε) (posReg1 ε x) x) ∧
    (∀ x, HasDerivAt (posReg1 ε) (posReg2 ε x) x) ∧
    (∀ x ≤ 0, posReg0 ε x = 0 ∧ posReg1 ε x = 0 ∧ posReg2 ε x = 0) ∧
    (∀ x, 0 ≤ posReg1 ε x ∧ posReg1 ε x ≤ 1 ∧ 0 ≤ posReg2 ε x) ∧
    (∀ x, max x 0 - ε / 2 ≤ posReg0 ε x ∧ posReg0 ε x ≤ max x 0) ∧
    (∀ x, x ^ 2 * posReg2 ε x ≤ 6 * ε) := by
  have hεne : ε ≠ 0 := hε.ne'
  have hε3 : (0 : ℝ) < ε ^ 3 := by positivity
  -- Glue helper without dummy arg
  have glue : ∀ (c : ℝ) (f₁ f₂ d₁ d₂ : ℝ → ℝ),
      f₁ c = f₂ c → d₁ c = d₂ c →
      (∀ y, HasDerivAt f₁ (d₁ y) y) → (∀ y, HasDerivAt f₂ (d₂ y) y) →
      ∀ x, HasDerivAt (fun y => if y ≤ c then f₁ y else f₂ y)
        (if x ≤ c then d₁ x else d₂ x) x := by
    intro c f₁ f₂ d₁ d₂ hfc hdc hd₁ hd₂ x
    exact hasDerivAt_if_le hfc d₁ d₂ hd₁ hd₂ rfl hdc.symm x
  -- Inner derivatives across x = ε
  have hp1 : ∀ y, HasDerivAt (fun z => (3 * ε * z ^ 2 - 2 * z ^ 3) / ε ^ 3)
      ((6 * ε * y - 6 * y ^ 2) / ε ^ 3) y := fun y => by
    have d1 : HasDerivAt (fun z => 3 * ε * z ^ 2) (3 * ε * (((2 : ℕ) : ℝ) * y ^ (2 - 1))) y :=
      (hasDerivAt_pow 2 y).const_mul (3 * ε)
    have d2 : HasDerivAt (fun z => 2 * z ^ 3) (2 * (((3 : ℕ) : ℝ) * y ^ (3 - 1))) y :=
      (hasDerivAt_pow 3 y).const_mul 2
    have d := (d1.sub d2).div_const (ε ^ 3)
    have he : (3 * ε * (((2 : ℕ) : ℝ) * y ^ (2 - 1)) -
        2 * (((3 : ℕ) : ℝ) * y ^ (3 - 1))) / ε ^ 3 = (6 * ε * y - 6 * y ^ 2) / ε ^ 3 := by
      push_cast; ring
    rwa [he] at d
  have hp0 : ∀ y, HasDerivAt (fun z => (ε * z ^ 3 - (1 / 2) * z ^ 4) / ε ^ 3)
      ((3 * ε * y ^ 2 - 2 * y ^ 3) / ε ^ 3) y := fun y => by
    have d1 : HasDerivAt (fun z => ε * z ^ 3) (ε * (((3 : ℕ) : ℝ) * y ^ (3 - 1))) y :=
      (hasDerivAt_pow 3 y).const_mul ε
    have d2 : HasDerivAt (fun z => (1 / 2) * z ^ 4) ((1 / 2) * (((4 : ℕ) : ℝ) * y ^ (4 - 1))) y :=
      (hasDerivAt_pow 4 y).const_mul (1 / 2)
    have d := (d1.sub d2).div_const (ε ^ 3)
    have he : (ε * (((3 : ℕ) : ℝ) * y ^ (3 - 1)) -
        (1 / 2) * (((4 : ℕ) : ℝ) * y ^ (4 - 1))) / ε ^ 3 =
        (3 * ε * y ^ 2 - 2 * y ^ 3) / ε ^ 3 := by push_cast; ring
    rwa [he] at d
  have hin1 : ∀ x, HasDerivAt
      (fun y => if y ≤ ε then (3 * ε * y ^ 2 - 2 * y ^ 3) / ε ^ 3 else 1)
      (if x ≤ ε then (6 * ε * x - 6 * x ^ 2) / ε ^ 3 else 0) x :=
    glue ε _ _ _ _ (by field_simp; ring) (by ring) hp1 (fun y => hasDerivAt_const y 1)
  have hin0 : ∀ x, HasDerivAt
      (fun y => if y ≤ ε then (ε * y ^ 3 - (1 / 2) * y ^ 4) / ε ^ 3 else y - ε / 2)
      (if x ≤ ε then (3 * ε * x ^ 2 - 2 * x ^ 3) / ε ^ 3 else 1) x :=
    glue ε _ _ _ _ (by field_simp) (by field_simp; norm_num) hp0
      (fun y => by simpa using (hasDerivAt_id y).sub_const (ε / 2))
  have hd1 : ∀ x, HasDerivAt (posReg1 ε) (posReg2 ε x) x :=
    glue 0 _ _ _ _ (by simp [hε.le]) (by simp [hε.le]) (fun y => hasDerivAt_const y 0) hin1
  have hd0 : ∀ x, HasDerivAt (posReg0 ε) (posReg1 ε x) x :=
    glue 0 _ _ _ _ (by simp [hε.le]) (by simp [hε.le]) (fun y => hasDerivAt_const y 0) hin0
  have hc2 : Continuous (posReg2 ε) := by
    have hcin : Continuous (fun x => if x ≤ ε then (6 * ε * x - 6 * x ^ 2) / ε ^ 3 else 0) :=
      Continuous.if_le (((continuous_const.mul continuous_id).sub
        (continuous_const.mul (continuous_pow 2))).div_const _)
        continuous_const continuous_id continuous_const (fun x hx => by subst hx; ring)
    exact Continuous.if_le continuous_const hcin continuous_id continuous_const
      (fun x hx => by subst hx; simp [hε.le])
  refine ⟨continuous_iff_continuousAt.mpr fun x => (hd0 x).continuousAt,
    continuous_iff_continuousAt.mpr fun x => (hd1 x).continuousAt,
    hc2, hd0, hd1, ?_, ?_, ?_, ?_⟩
  · intro x hx; simp [posReg0, posReg1, posReg2, hx]
  · intro x
    by_cases h0 : x ≤ 0
    · simp [posReg1, posReg2, h0]
    · have hx : 0 < x := lt_of_not_ge h0
      by_cases h1 : x ≤ ε
      · simp only [posReg1, posReg2, h0, h1, ↓reduceIte]
        refine ⟨div_nonneg (by nlinarith [sq_nonneg x]) hε3.le,
          (div_le_one hε3).mpr ?_, div_nonneg (by nlinarith) hε3.le⟩
        have : ε ^ 3 - (3 * ε * x ^ 2 - 2 * x ^ 3) = (ε - x) ^ 2 * (ε + 2 * x) := by ring
        nlinarith [sq_nonneg (ε - x)]
      · simp [posReg1, posReg2, h0, h1]
  · intro x
    by_cases h0 : x ≤ 0
    · simp only [posReg0, if_pos h0, max_eq_right h0]; exact ⟨by linarith, le_rfl⟩
    · have hx : 0 < x := lt_of_not_ge h0
      rw [max_eq_left hx.le]
      by_cases h1 : x ≤ ε
      · simp only [posReg0, h0, h1, ↓reduceIte]
        refine ⟨(le_div_iff₀ hε3).mpr ?_, (div_le_iff₀ hε3).mpr ?_⟩
        · have hid : (ε * x ^ 3 - (1 / 2) * x ^ 4) - (x - ε / 2) * ε ^ 3 =
              (1 / 2) * (ε - x) ^ 3 * (ε + x) := by ring
          have hcube : 0 ≤ (ε - x) ^ 3 := pow_nonneg (sub_nonneg.mpr h1) 3
          nlinarith
        · have hid : x * ε ^ 3 - (ε * x ^ 3 - (1 / 2) * x ^ 4) =
              ε * x * (ε ^ 2 - x ^ 2) + (1 / 2) * x ^ 4 := by ring
          have hsq : x ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hx.le h1 2
          nlinarith [mul_nonneg hε.le hx.le, (by positivity : 0 ≤ x ^ 4)]
      · simp only [posReg0, if_neg h0, if_neg h1]; exact ⟨le_rfl, by linarith⟩
  · intro x
    by_cases h0 : x ≤ 0
    · simp [posReg2, h0, hε.le]
    · have hx : 0 < x := lt_of_not_ge h0
      by_cases h1 : x ≤ ε
      · simp only [posReg2, h0, h1, ↓reduceIte]
        rw [mul_div_assoc', div_le_iff₀ hε3]
        have hcube : x ^ 3 ≤ ε ^ 3 := pow_le_pow_left₀ hx.le h1 3
        have hsub : ε - x ≤ ε := by linarith
        have hid : x ^ 2 * (6 * ε * x - 6 * x ^ 2) = 6 * x ^ 3 * (ε - x) := by ring
        rw [hid]
        have hm := mul_le_mul hcube hsub (sub_nonneg.mpr h1) hε3.le
        linarith
      · simp [posReg2, h0, h1, hε.le]

/-- `C^2` reciprocal barrier `g_ε(z) = (z + ε)⁻¹` on `[0, ∞)`, extended quadratically to `(-∞,
  0)`. -/
private noncomputable def invBar0 (ε z : ℝ) : ℝ :=
  if z ≤ 0 then ε⁻¹ - z / ε ^ 2 + z ^ 2 / ε ^ 3 else (z + ε)⁻¹

private noncomputable def invBar1 (ε z : ℝ) : ℝ :=
  if z ≤ 0 then -(1 / ε ^ 2) + 2 * z / ε ^ 3 else -((z + ε) ^ 2)⁻¹

private noncomputable def invBar2 (ε z : ℝ) : ℝ :=
  if z ≤ 0 then 2 / ε ^ 3 else 2 * ((z + ε) ^ 3)⁻¹

private lemma invBar_props {ε : ℝ} (hε : 0 < ε) :
    Continuous (invBar0 ε) ∧ Continuous (invBar1 ε) ∧ Continuous (invBar2 ε) ∧
    (∀ z, HasDerivAt (invBar0 ε) (invBar1 ε z) z) ∧
    (∀ z, HasDerivAt (invBar1 ε) (invBar2 ε z) z) ∧
    (∀ z, 0 ≤ z → invBar0 ε z = (z + ε)⁻¹ ∧ invBar1 ε z = -((z + ε) ^ 2)⁻¹ ∧
      invBar2 ε z = 2 * ((z + ε) ^ 3)⁻¹) := by
  have hεne : ε ≠ 0 := hε.ne'
  -- Smoothly work on z > -ε/2 for the right branch
  have hr0 : ∀ z, 0 ≤ z → HasDerivAt (fun w => (w + ε)⁻¹) (-((z + ε) ^ 2)⁻¹) z := by
    intro z hz
    have hne : z + ε ≠ 0 := by linarith
    have d1 : HasDerivAt (fun w => w + ε) 1 z := (hasDerivAt_id z).add_const ε
    have d : HasDerivAt (fun w => (w + ε)⁻¹) (-(1 : ℝ) / (z + ε) ^ 2) z := d1.inv hne
    rwa [neg_div, one_div] at d
  have hr1 : ∀ z, 0 ≤ z → HasDerivAt (fun w => -((w + ε) ^ 2)⁻¹) (2 * ((z + ε) ^ 3)⁻¹) z := by
    intro z hz
    have hpos : 0 < z + ε := by linarith
    have hsq_ne : (z + ε) ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
    have d1 : HasDerivAt (fun w => (w + ε) ^ 2) (((2 : ℕ) : ℝ) * (z + ε) ^ (2 - 1) * 1) z :=
      ((hasDerivAt_id z).add_const ε).pow 2
    have d : HasDerivAt (fun w => -((w + ε) ^ 2)⁻¹)
        (-(-(((2 : ℕ) : ℝ) * (z + ε) ^ (2 - 1) * 1) / ((z + ε) ^ 2) ^ 2)) z := (d1.inv hsq_ne).neg
    have heq : -(-(((2 : ℕ) : ℝ) * (z + ε) ^ (2 - 1) * 1) / ((z + ε) ^ 2) ^ 2) =
        2 * ((z + ε) ^ 3)⁻¹ := by
      have hne : z + ε ≠ 0 := hpos.ne'
      push_cast; field_simp
    rwa [heq] at d
  have hl0 : ∀ z, HasDerivAt (fun w => ε⁻¹ - w / ε ^ 2 + w ^ 2 / ε ^ 3)
      (-(1 / ε ^ 2) + 2 * z / ε ^ 3) z := fun z => by
    have d1 : HasDerivAt (fun w => ε⁻¹ - w / ε ^ 2) (0 - 1 / ε ^ 2) z :=
      (hasDerivAt_const z ε⁻¹).sub ((hasDerivAt_id z).div_const (ε ^ 2))
    have d2 : HasDerivAt (fun w => w ^ 2 / ε ^ 3) ((((2 : ℕ) : ℝ) * z ^ (2 - 1)) / ε ^ 3) z :=
      (hasDerivAt_pow 2 z).div_const (ε ^ 3)
    have d := d1.add d2
    have he : (0 - 1 / ε ^ 2) + (((2 : ℕ) : ℝ) * z ^ (2 - 1)) / ε ^ 3 =
        -(1 / ε ^ 2) + 2 * z / ε ^ 3 := by push_cast; ring
    rwa [he] at d
  have hl1 : ∀ z, HasDerivAt (fun w => -(1 / ε ^ 2) + 2 * w / ε ^ 3) (2 / ε ^ 3) z := fun z => by
    have d : HasDerivAt (fun w => -(1 / ε ^ 2) + 2 * w / ε ^ 3) (0 + 2 * 1 / ε ^ 3) z :=
      (hasDerivAt_const z (-(1 / ε ^ 2))).add (((hasDerivAt_id z).const_mul 2).div_const (ε ^ 3))
    rwa [zero_add, mul_one] at d
  have hd0 : ∀ z, HasDerivAt (invBar0 ε) (invBar1 ε z) z := by
    intro z
    rcases lt_trichotomy z 0 with hlt | rfl | hgt
    · simp only [invBar1, hlt.le, ↓reduceIte]
      exact (hl0 z).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy => if_pos hy.le)
    · have hv : invBar1 ε 0 = -(1 / ε ^ 2) := by simp [invBar1]
      rw [hv]
      refine hasDerivAt_of_Iic_Ici ?_ ?_
      · have h0 := (hl0 0).hasDerivWithinAt (s := Set.Iic 0)
        simp only [mul_zero, zero_div, add_zero] at h0
        exact h0.congr (fun y hy => if_pos hy) (if_pos le_rfl)
      · have h0 := (hr0 0 le_rfl).hasDerivWithinAt (s := Set.Ici 0)
        have hveq : -((0 + ε) ^ 2)⁻¹ = -(1 / ε ^ 2) := by simp [one_div]
        rw [hveq] at h0
        exact h0.congr (fun y hy => by
          have hy' : (0 : ℝ) ≤ y := hy
          rcases eq_or_lt_of_le hy' with rfl | hp
          · simp [invBar0]
          · exact if_neg (not_le_of_gt hp)) (by simp [invBar0])
    · simp only [invBar1, not_le_of_gt hgt, ↓reduceIte]
      exact (hr0 z hgt.le).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun y hy => if_neg (not_le_of_gt hy))
  have hd1 : ∀ z, HasDerivAt (invBar1 ε) (invBar2 ε z) z := by
    intro z
    rcases lt_trichotomy z 0 with hlt | rfl | hgt
    · simp only [invBar2, hlt.le, ↓reduceIte]
      exact (hl1 z).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy => if_pos hy.le)
    · have hv : invBar2 ε 0 = 2 / ε ^ 3 := by simp [invBar2]
      rw [hv]
      refine hasDerivAt_of_Iic_Ici ?_ ?_
      · exact ((hl1 0).hasDerivWithinAt (s := Set.Iic 0)).congr
          (fun y hy => if_pos hy) (if_pos le_rfl)
      · have h0 := (hr1 0 le_rfl).hasDerivWithinAt (s := Set.Ici 0)
        have hveq : 2 * ((0 + ε) ^ 3)⁻¹ = 2 / ε ^ 3 := by simp [div_eq_mul_inv]
        rw [hveq] at h0
        exact h0.congr (fun y hy => by
          have hy' : (0 : ℝ) ≤ y := hy
          rcases eq_or_lt_of_le hy' with rfl | hp
          · simp [invBar1, one_div]
          · exact if_neg (not_le_of_gt hp)) (by simp [invBar1, one_div])
    · simp only [invBar2, not_le_of_gt hgt, ↓reduceIte]
      exact (hr1 z hgt.le).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun y hy => if_neg (not_le_of_gt hy))
  have hc2 : Continuous (invBar2 ε) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    rcases lt_trichotomy z 0 with hlt | rfl | hgt
    · exact continuousAt_const.congr
        (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy => (if_pos hy.le).symm)
    · have hcr : ContinuousAt (fun y : ℝ => 2 * ((y + ε) ^ 3)⁻¹) 0 :=
        continuousAt_const.mul
          (((continuousAt_id.add continuousAt_const).pow 3).inv₀ (by simp [hεne]))
      rw [Metric.continuousAt_iff] at hcr ⊢
      intro δ hδ
      obtain ⟨γ, hγ, hγs⟩ := hcr δ hδ
      refine ⟨γ, hγ, fun y hy => ?_⟩
      by_cases hy0 : y ≤ 0
      · simp [invBar2, hy0, hδ]
      · simpa [invBar2, hy0, div_eq_mul_inv] using hγs hy
    · have hcr : ContinuousAt (fun y : ℝ => 2 * ((y + ε) ^ 3)⁻¹) z :=
        continuousAt_const.mul
          (((continuousAt_id.add continuousAt_const).pow 3).inv₀ (pow_ne_zero 3 (ne_of_gt (add_pos
            hgt hε))))
      exact hcr.congr
        (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun y hy => (if_neg (not_le_of_gt hy)).symm)
  refine ⟨continuous_iff_continuousAt.mpr fun z => (hd0 z).continuousAt,
    continuous_iff_continuousAt.mpr fun z => (hd1 z).continuousAt,
    hc2, hd0, hd1, fun z hz => ?_⟩
  rcases eq_or_lt_of_le hz with rfl | hpos
  · simp [invBar0, invBar1, invBar2, div_eq_mul_inv]
  · simp [invBar0, invBar1, invBar2, not_le_of_gt hpos]

/-- Scalar integral Grönwall lemma: continuous `g ≥ 0` on `[a, b]` with
`g u ≤ K * ∫_a^u g` (`0 ≤ K`) vanishes on `[a, b]`. -/
private lemma gronwall_zero {g : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b) (_hK : 0 ≤ K)
    (hgc : ContinuousOn g (Set.Icc a b)) (hgnn : ∀ u ∈ Set.Icc a b, 0 ≤ g u)
    (hgle : ∀ u ∈ Set.Icc a b, g u ≤ K * ∫ r in a..u, g r) :
    ∀ u ∈ Set.Icc a b, g u = 0 := by
  let gext : ℝ → ℝ := fun s => g (max a (min b s))
  have hgext_c : Continuous gext :=
    hgc.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) fun s =>
      ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hgext_eq : ∀ s ∈ Set.Icc a b, gext s = g s := fun s hs => by
    simp only [gext, min_eq_right hs.2, max_eq_right hs.1]
  have hint_eq : ∀ s ∈ Set.Icc a b, ∫ r in a..s, gext r = ∫ r in a..s, g r := fun s hs =>
    intervalIntegral.integral_congr fun r hr => by
      rw [Set.uIcc_of_le hs.1] at hr; exact hgext_eq r ⟨hr.1, hr.2.trans hs.2⟩
  let G : ℝ → ℝ := fun u => Real.exp (-K * (u - a)) * ∫ r in a..u, g r
  have hGd : ∀ u ∈ Set.Icc a b,
      HasDerivWithinAt G (Real.exp (-K * (u - a)) * (g u - K * ∫ r in a..u, g r))
        (Set.Icc a b) u := by
    intro u hu
    have de : HasDerivAt (fun s => Real.exp (-K * (s - a)))
        (Real.exp (-K * (u - a)) * (-K * 1)) u :=
      (((hasDerivAt_id u).sub_const a).const_mul (-K)).exp
    have di : HasDerivAt (fun s => ∫ r in a..s, gext r) (gext u) u :=
      intervalIntegral.integral_hasDerivAt_right (hgext_c.intervalIntegrable a u)
        (hgext_c.stronglyMeasurableAtFilter volume (nhds u)) hgext_c.continuousAt
    have dm : HasDerivWithinAt (fun s => Real.exp (-K * (s - a)) * ∫ r in a..s, gext r)
        (Real.exp (-K * (u - a)) * (-K * 1) * (∫ r in a..u, gext r) +
          Real.exp (-K * (u - a)) * gext u) (Set.Icc a b) u :=
      (de.mul di).hasDerivWithinAt
    have hev : Real.exp (-K * (u - a)) * (-K * 1) * (∫ r in a..u, gext r) +
        Real.exp (-K * (u - a)) * gext u =
        Real.exp (-K * (u - a)) * (g u - K * ∫ r in a..u, g r) := by
      rw [hgext_eq u hu, hint_eq u hu]; ring
    rw [hev] at dm
    exact dm.congr (fun s hs => by simp only [G, hint_eq s hs]) (by simp only [G, hint_eq u hu])
  have hG_anti : ∀ u ∈ Set.Icc a b, G u ≤ G a := by
    intro u hu
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun s hs => (hGd s hs).continuousWithinAt)
      (fun s hs => (hGd s (interior_subset hs)).mono interior_subset)
      (fun s hs => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (hgle s (interior_subset hs))))
    exact hanti ⟨le_rfl, hab⟩ hu hu.1
  intro u hu
  have hGa : G a = 0 := by simp [G]
  have hGu_le : G u ≤ 0 := hGa ▸ hG_anti u hu
  have hint_nn : 0 ≤ ∫ r in a..u, g r :=
    intervalIntegral.integral_nonneg hu.1 fun r hr => hgnn r ⟨hr.1, hr.2.trans hu.2⟩
  have hint_le : ∫ r in a..u, g r ≤ 0 :=
    nonpos_of_mul_nonpos_right hGu_le (Real.exp_pos _)
  have hint_0 : ∫ r in a..u, g r = 0 := le_antisymm hint_le hint_nn
  exact le_antisymm (by simpa [hint_0] using hgle u hu) (hgnn u hu)

private lemma lipschitz_x_sub {f : NNReal × ℝ → ℝ} {K : NNReal} (hf : LipschitzWith K f)
    (r : NNReal) (x y : ℝ) : |f (r, y) - f (r, x)| ≤ (K : ℝ) * |y - x| := by
  have h := hf.dist_le_mul (r, y) (r, x)
  simpa [Real.dist_eq, Prod.dist_eq] using h

/-- Indistinguishability of `Z = Y - X` along all intervals `[s₁, s₂]`, and linear growth bound. -/
private lemma sde_diff_setup {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {F : Filtration NNReal mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : NNReal → Ω → ℝ} {bMinus bPlus a : NNReal × ℝ → ℝ}
    {KMinus KPlus Ka : NNReal}
    (hbM : LipschitzWith KMinus bMinus) (hbP : LipschitzWith KPlus bPlus)
    (ha : LipschitzWith Ka a)
    {X Y : NNReal → Ω → ℝ}
    (hX : IsSDESolution F P W bMinus a X) (hY : IsSDESolution F P W bPlus a Y) :
    ∃ (I : NNReal → Ω → ℝ),
      let μ : NNReal → Ω → ℝ := fun r ω => bPlus (r, Y r ω) - bMinus (r, X r ω)
      let σ : NNReal → Ω → ℝ := fun r ω => a (r, Y r ω) - a (r, X r ω)
      Adapted F μ ∧ Adapted F σ ∧ IsItoIntegral F P W σ I ∧
      (∀ᵐ ω ∂P, (Continuous fun r => X r ω) ∧ (Continuous fun r => Y r ω) ∧
        (Continuous fun r => μ r ω) ∧ (Continuous fun r => σ r ω) ∧
        (Continuous fun r => I r ω) ∧
        ∀ s₁ s₂ : NNReal, (Y s₂ ω - X s₂ ω) - (Y s₁ ω - X s₁ ω) =
          (∫ r in (s₁ : ℝ)..(s₂ : ℝ), μ (Real.toNNReal r) ω) + (I s₂ ω - I s₁ ω)) ∧
      (∀ (t : NNReal) (M : ℝ), 0 ≤ M → ∃ R : ℝ, 0 ≤ R ∧
        ∀ ω (r : NNReal), r ≤ t → |X r ω| ≤ M → |Y r ω| ≤ M →
          |Y r ω - X r ω| ≤ R ∧ |μ r ω| ≤ R ∧ |σ r ω| ≤ R) := by
  obtain ⟨hXa, hXc, IX, hIX, hXeq⟩ := hX
  obtain ⟨hYa, hYc, IY, hIY, hYeq⟩ := hY
  let I : NNReal → Ω → ℝ := fun r ω => IY r ω - IX r ω
  let μ : NNReal → Ω → ℝ := fun r ω => bPlus (r, Y r ω) - bMinus (r, X r ω)
  let σ : NNReal → Ω → ℝ := fun r ω => a (r, Y r ω) - a (r, X r ω)
  have hμa : Adapted F μ := fun r =>
    ((hbP.continuous.comp (continuous_const.prodMk continuous_id)).measurable.comp (hYa r)).sub
      ((hbM.continuous.comp (continuous_const.prodMk continuous_id)).measurable.comp (hXa r))
  have hσa : Adapted F σ := fun r =>
    ((ha.continuous.comp (continuous_const.prodMk continuous_id)).measurable.comp (hYa r)).sub
      ((ha.continuous.comp (continuous_const.prodMk continuous_id)).measurable.comp (hXa r))
  have hI : IsItoIntegral F P W σ I := isItoIntegral_sub hIX hIY
  have hall_q : ∀ᵐ ω ∂P, ∀ c : ℚ,
      let r := Real.toNNReal (c : ℝ)
      X r ω = X 0 ω + (∫ s in (0 : ℝ)..(r : ℝ),
        bMinus (Real.toNNReal s, X (Real.toNNReal s) ω)) + IX r ω ∧
      Y r ω = Y 0 ω + (∫ s in (0 : ℝ)..(r : ℝ),
        bPlus (Real.toNNReal s, Y (Real.toNNReal s) ω)) + IY r ω :=
    ae_all_iff.mpr fun c => (hXeq _).and (hYeq _)
  have hΩ₀ : ∀ᵐ ω ∂P, (Continuous fun r => X r ω) ∧ (Continuous fun r => Y r ω) ∧
      (Continuous fun r => μ r ω) ∧ (Continuous fun r => σ r ω) ∧
      (Continuous fun r => I r ω) ∧
      ∀ s₁ s₂ : NNReal, (Y s₂ ω - X s₂ ω) - (Y s₁ ω - X s₁ ω) =
        (∫ r in (s₁ : ℝ)..(s₂ : ℝ), μ (Real.toNNReal r) ω) + (I s₂ ω - I s₁ ω) := by
    filter_upwards [hXc, hYc, hIX.2.1, hIY.2.1, hall_q] with ω hcX hcY hcIX hcIY hq
    have hcμ : Continuous (fun r => μ r ω) :=
      (hbP.continuous.comp (continuous_id.prodMk hcY)).sub
        (hbM.continuous.comp (continuous_id.prodMk hcX))
    have hcσ : Continuous (fun r => σ r ω) :=
      (ha.continuous.comp (continuous_id.prodMk hcY)).sub
        (ha.continuous.comp (continuous_id.prodMk hcX))
    have hcI : Continuous (fun r => I r ω) := hcIY.sub hcIX
    have hdiff0 : ∀ r : NNReal, Y r ω - X r ω = (Y 0 ω - X 0 ω) +
        (∫ s in (0 : ℝ)..(r : ℝ), μ (Real.toNNReal s) ω) + I r ω := by
      have cl : Continuous (fun r : NNReal => Y r ω - X r ω) := hcY.sub hcX
      have cr : Continuous (fun r : NNReal => (Y 0 ω - X 0 ω) +
          (∫ s in (0 : ℝ)..(r : ℝ), μ (Real.toNNReal s) ω) + I r ω) := by
        have cint : Continuous (fun u : ℝ => ∫ s in (0 : ℝ)..u, μ (Real.toNNReal s) ω) :=
          intervalIntegral.continuous_primitive (μ := volume)
            (fun a b => (hcμ.comp continuous_real_toNNReal).intervalIntegrable a b) 0
        exact (continuous_const.add (cint.comp NNReal.continuous_coe)).add hcI
      have hdense : DenseRange (fun c : ℚ => Real.toNNReal (c : ℝ)) := by
        intro r
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (lt_add_of_pos_right (r : ℝ) hε)
        refine ⟨Real.toNNReal (c : ℝ), ⟨c, rfl⟩, ?_⟩
        have hnn : 0 ≤ (c : ℝ) := le_trans (NNReal.coe_nonneg r) hc1.le
        change dist (r : ℝ) (Real.toNNReal (c : ℝ) : ℝ) < ε
        rw [Real.coe_toNNReal _ hnn, Real.dist_eq, abs_of_nonpos (by linarith), neg_sub]
        linarith
      refine fun r => congrFun (hdense.equalizer cl cr (funext fun c => ?_)) r
      obtain ⟨hx, hy⟩ := hq c
      have hcbP : Continuous (fun s : ℝ => bPlus (Real.toNNReal s, Y (Real.toNNReal s) ω)) :=
        hbP.continuous.comp (continuous_real_toNNReal.prodMk (hcY.comp continuous_real_toNNReal))
      have hcbM : Continuous (fun s : ℝ => bMinus (Real.toNNReal s, X (Real.toNNReal s) ω)) :=
        hbM.continuous.comp (continuous_real_toNNReal.prodMk (hcX.comp continuous_real_toNNReal))
      have hsub : (∫ s in (0 : ℝ)..(Real.toNNReal (c : ℝ) : ℝ), μ (Real.toNNReal s) ω) =
          (∫ s in (0 : ℝ)..(Real.toNNReal (c : ℝ) : ℝ),
            bPlus (Real.toNNReal s, Y (Real.toNNReal s) ω)) -
          (∫ s in (0 : ℝ)..(Real.toNNReal (c : ℝ) : ℝ),
            bMinus (Real.toNNReal s, X (Real.toNNReal s) ω)) :=
        intervalIntegral.integral_sub
          (hcbP.intervalIntegrable (μ := volume) 0 (Real.toNNReal (c : ℝ) : ℝ))
          (hcbM.intervalIntegrable (μ := volume) 0 (Real.toNNReal (c : ℝ) : ℝ))
      have hxe : X (Real.toNNReal (c : ℝ)) ω = X 0 ω +
          (∫ s in (0 : ℝ)..(Real.toNNReal (c : ℝ) : ℝ),
            bMinus (Real.toNNReal s, X (Real.toNNReal s) ω)) +
          IX (Real.toNNReal (c : ℝ)) ω := hx
      have hye : Y (Real.toNNReal (c : ℝ)) ω = Y 0 ω +
          (∫ s in (0 : ℝ)..(Real.toNNReal (c : ℝ) : ℝ),
            bPlus (Real.toNNReal s, Y (Real.toNNReal s) ω)) +
          IY (Real.toNNReal (c : ℝ)) ω := hy
      dsimp only [Function.comp, I]
      rw [hsub, hxe, hye]; ring
    refine ⟨hcX, hcY, hcμ, hcσ, hcI, fun s₁ s₂ => ?_⟩
    rw [hdiff0 s₂, hdiff0 s₁]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((hcμ.comp continuous_real_toNNReal).intervalIntegrable (μ := volume) (0 : ℝ) (s₁ : ℝ))
      ((hcμ.comp continuous_real_toNNReal).intervalIntegrable (μ := volume) (s₁ : ℝ) (s₂ : ℝ))
    dsimp only [Function.comp] at hadj
    linarith
  refine ⟨I, hμa, hσa, hI, hΩ₀, fun t M hM => ?_⟩
  let S : Set (NNReal × ℝ) := Set.Icc (0 : NNReal) t ×ˢ Set.Icc (-M) M
  have hSc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hSne : S.Nonempty := ⟨(0, 0), ⟨le_rfl, (zero_le : (0 : NNReal) ≤ t)⟩, ⟨by linarith, hM⟩⟩
  obtain ⟨p1, _, hp1⟩ := hSc.exists_isMaxOn hSne (continuous_abs.comp hbP.continuous).continuousOn
  obtain ⟨p2, _, hp2⟩ := hSc.exists_isMaxOn hSne (continuous_abs.comp hbM.continuous).continuousOn
  obtain ⟨p3, _, hp3⟩ := hSc.exists_isMaxOn hSne (continuous_abs.comp ha.continuous).continuousOn
  set R : ℝ := 2 * M + |bPlus p1| + |bMinus p2| + 2 * |a p3|
  refine ⟨R, by positivity, fun ω r hrt hx hy => ?_⟩
  have hmx : (r, X r ω) ∈ S := ⟨⟨(zero_le : (0 : NNReal) ≤ r), hrt⟩, abs_le.mp hx⟩
  have hmy : (r, Y r ω) ∈ S := ⟨⟨(zero_le : (0 : NNReal) ≤ r), hrt⟩, abs_le.mp hy⟩
  refine ⟨?_, ?_, ?_⟩
  · have := abs_sub (Y r ω) (X r ω)
    linarith [abs_nonneg (bPlus p1), abs_nonneg (bMinus p2), abs_nonneg (a p3)]
  · have := abs_sub (bPlus (r, Y r ω)) (bMinus (r, X r ω))
    have b1 : |bPlus (r, Y r ω)| ≤ |bPlus p1| := hp1 hmy
    have b2 : |bMinus (r, X r ω)| ≤ |bMinus p2| := hp2 hmx
    linarith [abs_nonneg (a p3)]
  · have := abs_sub (a (r, Y r ω)) (a (r, X r ω))
    have b1 : |a (r, Y r ω)| ≤ |a p3| := hp3 hmy
    have b2 : |a (r, X r ω)| ≤ |a p3| := hp3 hmx
    linarith [abs_nonneg (bPlus p1), abs_nonneg (bMinus p2)]

/-- Forward weak comparison: on `{X q ≤ Y q}`, almost surely `X u ≤ Y u` for all `u ∈ [q, t]`. -/
private lemma sde_weak_comparison {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {F : Filtration NNReal mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : NNReal → Ω → ℝ} (hW : IsFiltrationBrownian F P W)
    {bMinus bPlus a : NNReal × ℝ → ℝ} {KMinus KPlus Ka : NNReal}
    (hbM : LipschitzWith KMinus bMinus) (hbP : LipschitzWith KPlus bPlus)
    (ha : LipschitzWith Ka a)
    (hlt : ∀ (r : NNReal) (x : ℝ), bMinus (r, x) < bPlus (r, x))
    {X Y : NNReal → Ω → ℝ}
    (hX : IsSDESolution F P W bMinus a X) (hY : IsSDESolution F P W bPlus a Y)
    {q t : NNReal} (hqt : q ≤ t) :
    ∀ᵐ ω ∂P, X q ω ≤ Y q ω → ∀ u ∈ Set.Icc q t, X u ω ≤ Y u ω := by
  obtain ⟨I, hμa, hσa, hI, hΩ₀, hR_ex⟩ := sde_diff_setup hbM hbP ha hX hY
  let Z : NNReal → Ω → ℝ := fun r ω => Y r ω - X r ω
  let μ : NNReal → Ω → ℝ := fun r ω => bPlus (r, Y r ω) - bMinus (r, X r ω)
  let σ : NNReal → Ω → ℝ := fun r ω => a (r, Y r ω) - a (r, X r ω)
  let B : Set Ω := {ω | 0 ≤ Z q ω}
  have hB : MeasurableSet[F q] B :=
    ((hY.1 q).sub (hX.1 q)) measurableSet_Ici
  have hBm : MeasurableSet B := F.le q B hB
  have hXc : ∀ᵐ ω ∂P, Continuous fun r => X r ω := hΩ₀.mono fun _ h => h.1
  have hYc : ∀ᵐ ω ∂P, Continuous fun r => Y r ω := hΩ₀.mono fun _ h => h.2.1
  have hZc : ∀ᵐ ω ∂P, Continuous fun r => Z r ω := hΩ₀.mono fun _ h => h.2.1.sub h.1
  have hZm : ∀ r, Measurable (Z r) := fun r =>
    (adapted_measurable hY.1 r).sub (adapted_measurable hX.1 r)
  -- For fixed M ≥ 0 and every u₀ ∈ [q, t], ∫_B max (-Z (min u₀ τ_M)) 0 = 0
  have hstop_zero : ∀ (m : ℕ) (u₀ : NNReal), q ≤ u₀ → u₀ ≤ t →
      ∀ᵐ ω ∂P, ω ∈ B → 0 ≤ Z (min u₀ (pairExit X Y q t ((m : ℝ) + 1) ω)) ω := by
    intro m
    set M : ℝ := (m : ℝ) + 1
    have hM : 0 ≤ M := by positivity
    obtain ⟨R, hR, hZR0⟩ := hR_ex t M hM
    have hZR : ∀ ω (r : NNReal), q ≤ r → r ≤ t → |X r ω| ≤ M → |Y r ω| ≤ M →
        |Z r ω| ≤ R ∧ |μ r ω| ≤ R ∧ |σ r ω| ≤ R :=
      fun ω r _ hrt hx hy => hZR0 ω r hrt hx hy
    let τ : Ω → NNReal := pairExit X Y q t M
    have hτ_m : AEMeasurable τ P := aemeasurable_pairExit hX.1 hY.1 hXc hYc hqt M
    let negZ (u : NNReal) (ω : Ω) : ℝ := B.indicator (fun ω' => max (-Z (min u (τ ω')) ω') 0) ω
    have hnegZ_int : ∀ u ∈ Set.Icc q t, Integrable (negZ u) P ∧
        ∀ᵐ ω ∂P, 0 ≤ negZ u ω ∧ negZ u ω ≤ R := by
      intro u hu
      have hZ_m := aemeasurable_stopped_eval hZm hZc (aemeasurable_const.min hτ_m)
        fun ω => (min_le_left u (τ ω)).trans hu.2
      have haesm : AEStronglyMeasurable (negZ u) P :=
        ((continuous_id.max continuous_const).comp_aestronglyMeasurable
          (continuous_neg.comp_aestronglyMeasurable hZ_m)).indicator hBm
      have hbd : ∀ᵐ ω ∂P, 0 ≤ negZ u ω ∧ negZ u ω ≤ R := by
        filter_upwards [hXc, hYc] with ω hcX hcY
        by_cases hωB : ω ∈ B
        · simp only [negZ, Set.indicator_of_mem hωB]
          refine ⟨le_max_right _ _, max_le ?_ hR⟩
          rcases eq_or_lt_of_le (pairExit_mem_Icc X Y hqt M ω).1 with hqeq | hpos
          · have hmin : min u (τ ω) = q := by simp [τ, ← hqeq, min_eq_right hu.1]
            have hzq : 0 ≤ Z q ω := hωB
            rw [hmin]; linarith
          · obtain ⟨hxM, hyM⟩ := pairExit_bound_before hcX hcY hqt M
              (le_min hu.1 (pairExit_mem_Icc X Y hqt M ω).1) (min_le_right _ _) hpos
            have hzR := (hZR ω _ (le_min hu.1 (pairExit_mem_Icc X Y hqt M ω).1)
              ((min_le_left _ _).trans hu.2) hxM hyM).1
            linarith [(abs_le.mp hzR).1]
        · simp [negZ, Set.indicator_of_notMem hωB, hR]
      refine ⟨(integrable_const R).mono' haesm (by
        filter_upwards [hbd] with ω hb
        rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2), hbd⟩
    let g : ℝ → ℝ := fun s => ∫ ω, negZ (Real.toNNReal s) ω ∂P

    have hgc' : ContinuousOn g (Set.Icc (q : ℝ) (t : ℝ)) := by
      intro s₀ _
      rw [ContinuousWithinAt]
      refine tendsto_of_seq_tendsto fun seq0 hseq0 => ?_
      obtain ⟨hseq0_t, hseq0_ev⟩ := tendsto_nhdsWithin_iff.mp hseq0
      let seq (n : ℕ) : ℝ := max (q : ℝ) (min (t : ℝ) (seq0 n))
      have hseq_mem : ∀ n, seq n ∈ Set.Icc (q : ℝ) (t : ℝ) := fun n =>
        ⟨le_max_left _ _, max_le (NNReal.coe_le_coe.mpr hqt) (min_le_left _ _)⟩
      have hseq_eq : seq =ᶠ[atTop] seq0 := hseq0_ev.mono fun n hn => by
        simp only [seq, min_eq_right hn.2, max_eq_right hn.1]
      have hseq_t : Tendsto seq atTop (nhds s₀) := hseq0_t.congr' hseq_eq.symm
      have hmem_nn : ∀ n, Real.toNNReal (seq n) ∈ Set.Icc q t := fun n => by
        have hm := hseq_mem n
        refine ⟨?_, by rw [Real.toNNReal_le_iff_le_coe]; exact hm.2⟩
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (le_trans (NNReal.coe_nonneg q) hm.1)]
        exact hm.1
      have hlim_seq : Tendsto (fun n => g (seq n)) atTop (nhds (g s₀)) :=
        tendsto_integral_of_dominated_convergence (fun _ => R)
          (fun n => (hnegZ_int _ (hmem_nn n)).1.aestronglyMeasurable)
          (integrable_const R)
          (fun n => by
            filter_upwards [(hnegZ_int _ (hmem_nn n)).2] with ω hb
            rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2)
          (by
            filter_upwards [hZc] with ω hcZ
            by_cases hωB : ω ∈ B
            · simp only [negZ, Set.indicator_of_mem hωB]
              have hcf : Continuous (fun s : ℝ => max (-Z (min (Real.toNNReal s) (τ ω)) ω) 0) :=
                (continuous_neg.comp (hcZ.comp
                  (continuous_real_toNNReal.min continuous_const))).max continuous_const
              exact hcf.continuousAt.tendsto.comp hseq_t
            · simp [negZ, Set.indicator_of_notMem hωB])
      exact hlim_seq.congr' (hseq_eq.mono fun n hn => congrArg g hn)
    have hgnn : ∀ s ∈ Set.Icc (q : ℝ) (t : ℝ), 0 ≤ g s := fun s _ =>
      integral_nonneg fun ω => Set.indicator_nonneg (fun _ _ => le_max_right _ _) ω
    have hgle : ∀ s ∈ Set.Icc (q : ℝ) (t : ℝ),
        g s ≤ (KPlus : ℝ) * ∫ r in (q : ℝ)..s, g r := by
      intro s hs
      set u₀ := Real.toNNReal s
      have hs_nn : 0 ≤ s := le_trans (NNReal.coe_nonneg q) hs.1
      have hu₀_coe : (u₀ : ℝ) = s := Real.coe_toNNReal s hs_nn
      have hqu : q ≤ u₀ := by rw [← NNReal.coe_le_coe, hu₀_coe]; exact hs.1
      have hut : u₀ ≤ t := by rw [Real.toNNReal_le_iff_le_coe]; exact hs.2
      -- Prove g s ≤ KPlus * ∫_q^s g + C * ε for every ε > 0
      suffices hforall : ∀ ε : ℝ, 0 < ε →
          g s ≤ (KPlus : ℝ) * (∫ r in (q : ℝ)..s, g r) +
            (1 / 2 + 3 * (Ka : ℝ) ^ 2 * ((u₀ : ℝ) - (q : ℝ))) * ε by
        by_contra hgt
        have hgap : 0 < g s - (KPlus : ℝ) * (∫ r in (q : ℝ)..s, g r) :=
          sub_pos.mpr (lt_of_not_ge hgt)
        set coef := 1 / 2 + 3 * (Ka : ℝ) ^ 2 * ((u₀ : ℝ) - (q : ℝ))
        have hcoef : 0 < coef := by
          have : 0 ≤ (u₀ : ℝ) - (q : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hqu)
          positivity
        have := hforall ((g s - (KPlus : ℝ) * ∫ r in (q : ℝ)..s, g r) / (2 * coef)) (by positivity)
        have hmul : coef * ((g s - (KPlus : ℝ) * ∫ r in (q : ℝ)..s, g r) / (2 * coef)) =
            (g s - (KPlus : ℝ) * ∫ r in (q : ℝ)..s, g r) / 2 := by field_simp
        linarith
      intro ε hε
      obtain ⟨hc0, hc1, hc2, hd0, hd1, hle0, h01, happr, hq2⟩ := posReg_props hε
      have hdfz_w : ∀ (_u z : ℝ), HasDerivAt (fun x => posReg0 ε (-x)) (-posReg1 ε (-z)) z := by
        intro _ z
        have d : HasDerivAt (fun x => posReg0 ε (-x)) (posReg1 ε (-z) * (-1)) z :=
          HasDerivAt.comp z (hd0 (-z)) (hasDerivAt_neg z)
        rwa [mul_neg_one] at d
      have hdfzz_w : ∀ (_u z : ℝ), HasDerivAt (fun x => -posReg1 ε (-x)) (posReg2 ε (-z)) z := by
        intro _ z
        have d : HasDerivAt (fun x => -posReg1 ε (-x)) (-(posReg2 ε (-z) * (-1))) z :=
          (HasDerivAt.comp z (hd1 (-z)) (hasDerivAt_neg z)).neg
        rwa [mul_neg_one, neg_neg] at d
      obtain ⟨hi_l, hi_r, hito⟩ := stopped_ito_c12
        hW hX.1 hY.1 hμa hσa hI hΩ₀ hqu hut hR hZR hB
        (fun _ z => posReg0 ε (-z)) (fun _ _ => 0)
        (fun _ z => -posReg1 ε (-z)) (fun _ z => posReg2 ε (-z))
        (hc0.comp (continuous_neg.comp continuous_snd))
        continuous_const
        (continuous_neg.comp (hc1.comp (continuous_neg.comp continuous_snd)))
        (hc2.comp (continuous_neg.comp continuous_snd))
        (fun u _ => hasDerivAt_const u _) hdfz_w hdfzz_w
      -- Lower bound LHS: g s - ε/2 ≤ LHS
      have hlb : g s - ε / 2 ≤ ∫ ω, B.indicator (fun ω' =>
          posReg0 ε (-Z (min u₀ (τ ω')) ω') - posReg0 ε (-Z q ω')) ω ∂P := by
        have h1 : g s - ε / 2 ≤ ∫ ω, (negZ u₀ ω - ε / 2) ∂P := by
          rw [integral_sub (hnegZ_int u₀ ⟨hqu, hut⟩).1 (integrable_const _), integral_const]
          simp [g, u₀]
        refine h1.trans (integral_mono ((hnegZ_int u₀ ⟨hqu, hut⟩).1.sub (integrable_const _))
          hi_l fun ω => ?_)
        by_cases hωB : ω ∈ B
        · have hzq : -Z q ω ≤ 0 := neg_nonpos.mpr hωB
          simp only [negZ, Set.indicator_of_mem hωB, (hle0 _ hzq).1, sub_zero]
          exact (happr _).1
        · simp only [negZ, Set.indicator_of_notMem hωB]; linarith
      -- Pointwise generator bound ≤ KPlus * max (-Z_r) 0 + 3 * Ka^2 * ε
      have hgen_pt : ∀ (r : NNReal) (ω : Ω),
          0 + (-posReg1 ε (-Z r ω)) * μ r ω + (1 / 2) * posReg2 ε (-Z r ω) * (σ r ω) ^ 2 ≤
          (KPlus : ℝ) * max (-Z r ω) 0 + 3 * (Ka : ℝ) ^ 2 * ε := by
        intro r ω
        have hdr : (-posReg1 ε (-Z r ω)) * μ r ω ≤ (KPlus : ℝ) * max (-Z r ω) 0 := by
          by_cases hz : 0 ≤ Z r ω
          · rw [(hle0 _ (neg_nonpos.mpr hz)).2.1, neg_zero, zero_mul]
            exact mul_nonneg (NNReal.coe_nonneg _) (le_max_right _ _)
          · have hzl : Z r ω < 0 := lt_of_not_ge hz
            have hgap := hlt r (X r ω)
            have hlip := lipschitz_x_sub hbP r (X r ω) (Y r ω)
            have hμ_ge : μ r ω ≥ -((KPlus : ℝ) * (-Z r ω)) := by
              have h1 := (abs_le.mp hlip).1
              have habs : |Y r ω - X r ω| = -Z r ω := abs_of_neg hzl
              rw [habs] at h1
              dsimp only [μ, Z] at h1 ⊢
              linarith
            obtain ⟨hp_nn, hp_le1, _⟩ := h01 (-Z r ω)
            have h1 : (-posReg1 ε (-Z r ω)) * μ r ω ≤ posReg1 ε (-Z r ω) * ((KPlus : ℝ) *
              (-Z r ω)) := by
              nlinarith
            have h2 : posReg1 ε (-Z r ω) * ((KPlus : ℝ) * (-Z r ω)) ≤ 1 * ((KPlus : ℝ) *
              (-Z r ω)) :=
              mul_le_mul_of_nonneg_right hp_le1 (mul_nonneg (NNReal.coe_nonneg _) (by linarith))
            rw [max_eq_left (by linarith : 0 ≤ -Z r ω)]
            linarith
        have hdi : (1 / 2) * posReg2 ε (-Z r ω) * (σ r ω) ^ 2 ≤ 3 * (Ka : ℝ) ^ 2 * ε := by
          have hlip := lipschitz_x_sub ha r (X r ω) (Y r ω)
          have hσ2 : (σ r ω) ^ 2 ≤ (Ka : ℝ) ^ 2 * (-Z r ω) ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg _) hlip 2
            rw [sq_abs, mul_pow, sq_abs] at this
            have hze : (-Z r ω) ^ 2 = (Y r ω - X r ω) ^ 2 := by dsimp only [Z]; ring
            rwa [hze]
          have hp2_nn : 0 ≤ posReg2 ε (-Z r ω) := (h01 (-Z r ω)).2.2
          calc (1 / 2) * posReg2 ε (-Z r ω) * (σ r ω) ^ 2
              ≤ (1 / 2) * posReg2 ε (-Z r ω) * ((Ka : ℝ) ^ 2 * (-Z r ω) ^ 2) :=
                mul_le_mul_of_nonneg_left hσ2 (by positivity)
            _ = (1 / 2) * (Ka : ℝ) ^ 2 * ((-Z r ω) ^ 2 * posReg2 ε (-Z r ω)) := by ring
            _ ≤ (1 / 2) * (Ka : ℝ) ^ 2 * (6 * ε) :=
                mul_le_mul_of_nonneg_left (hq2 (-Z r ω)) (by positivity)
            _ = 3 * (Ka : ℝ) ^ 2 * ε := by ring
        linarith
      -- Upper bound RHS via Riemann sum / Fubini swap on [q, u₀]
      have hswap : ∫ ω, (∫ r in (q : ℝ)..s, negZ (Real.toNNReal r) ω) ∂P =
          ∫ r in (q : ℝ)..s, g r := by
        -- Approximate by left-endpoint dyadic Riemann sums on [q, u₀] and swap finite sum with ∫!
        rcases eq_or_lt_of_le hqu with hqeq | hqlt
        · simp [← hu₀_coe, ← hqeq]
        · set Ts : ℝ := (u₀ : ℝ) - (q : ℝ)
          have hTs : 0 < Ts := sub_pos.mpr (NNReal.coe_lt_coe.mpr hqlt)
          let rs (n : ℕ) (ω : Ω) : ℝ := ∑ k ∈ Finset.range (2 ^ n),
            (Ts / (2 ^ n : ℝ)) * negZ (dyadicPt q u₀ n k) ω
          have hrs_l : Tendsto (fun n => ∫ ω, rs n ω ∂P) atTop
              (nhds (∫ ω, (∫ r in (q : ℝ)..(u₀ : ℝ), negZ (Real.toNNReal r) ω) ∂P)) := by
            refine tendsto_integral_of_dominated_convergence (fun _ => Ts * R)
              (fun n => Finset.aestronglyMeasurable_fun_sum _ fun k hk =>
                aestronglyMeasurable_const.mul (hnegZ_int _ ⟨dyadicPt_ge_left hqu n
                  (Finset.mem_range.mp hk).le,
                  (dyadicPt_le_right hqu n (Finset.mem_range.mp hk).le).trans
                    hut⟩).1.aestronglyMeasurable)
              (integrable_const _)
              (fun n => by
                have hall : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range (2 ^ n),
                    0 ≤ negZ (dyadicPt q u₀ n k) ω ∧ negZ (dyadicPt q u₀ n k) ω ≤ R := by
                  exact (ae_ball_iff (Finset.countable_toSet (Finset.range (2 ^ n)))).mpr
                    fun k hk => (hnegZ_int _ ⟨dyadicPt_ge_left hqu n (Finset.mem_range.mp hk).le,
                    (dyadicPt_le_right hqu n (Finset.mem_range.mp hk).le).trans hut⟩).2
                filter_upwards [hall] with ω hb
                rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k hk =>
                  mul_nonneg (by positivity) (hb k hk).1)]
                calc rs n ω ≤ ∑ _k ∈ Finset.range (2 ^ n), (Ts / (2 ^ n : ℝ)) * R :=
                      Finset.sum_le_sum fun k hk =>
                        mul_le_mul_of_nonneg_left (hb k hk).2 (by positivity)
                  _ = Ts * R := by
                      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow,
                        Nat.cast_ofNat]
                      have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
                      field_simp)
              (by
                filter_upwards [hZc] with ω hcZ
                have hcn : Continuous (fun r : ℝ => negZ (Real.toNNReal r) ω) := by
                  by_cases hωB : ω ∈ B
                  · simp only [negZ, Set.indicator_of_mem hωB]
                    exact (continuous_neg.comp (hcZ.comp
                      (continuous_real_toNNReal.min continuous_const))).max continuous_const
                  · simp only [negZ, Set.indicator_of_notMem hωB]; exact continuous_const
                have huc := isCompact_Icc.uniformContinuousOn_of_continuous
                  (s := Set.Icc (q : ℝ) (u₀ : ℝ)) hcn.continuousOn
                rw [Metric.tendsto_atTop]
                intro δ hδ
                obtain ⟨γ, hγ, hγu⟩ := Metric.uniformContinuousOn_iff.mp huc
                  (δ / (2 * Ts)) (by positivity)
                have h0 : Tendsto (fun n : ℕ => Ts * (1 / 2 : ℝ) ^ n) atTop (nhds 0) := by
                  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤
                    1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul Ts
                obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h0 γ hγ
                refine ⟨N, fun n hn_ge => ?_⟩
                have hst : Ts / (2 ^ n : ℝ) < γ := by
                  have := hN n hn_ge
                  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this
                  rwa [show Ts / (2 ^ n : ℝ) = Ts * (1 / 2 : ℝ) ^ n by
                    rw [one_div, inv_pow, div_eq_mul_inv]]
                have hsp : ∫ r in (q : ℝ)..(u₀ : ℝ), negZ (Real.toNNReal r) ω =
                    ∑ k ∈ Finset.range (2 ^ n),
                      ∫ r in (dyadicPt q u₀ n k : ℝ)..(dyadicPt q u₀ n (k + 1) : ℝ),
                        negZ (Real.toNNReal r) ω := by
                  have : ∀ j ≤ 2 ^ n,
                      ∫ r in (q : ℝ)..(dyadicPt q u₀ n j : ℝ), negZ (Real.toNNReal r) ω =
                      ∑ k ∈ Finset.range j,
                        ∫ r in (dyadicPt q u₀ n k : ℝ)..(dyadicPt q u₀ n (k + 1) : ℝ),
                          negZ (Real.toNNReal r) ω := by
                    intro j; induction j with
                    | zero => intro _; simp [dyadicPt_zero]
                    | succ j ih =>
                      intro hj
                      rw [Finset.sum_range_succ, ← ih (le_of_lt hj),
                        intervalIntegral.integral_add_adjacent_intervals
                          (hcn.intervalIntegrable _ _) (hcn.intervalIntegrable _ _)]
                  simpa [dyadicPt_last hqu n] using this (2 ^ n) le_rfl
                rw [Real.dist_eq, hsp]; simp only [rs]; rw [← Finset.sum_sub_distrib]
                refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
                have hper : ∀ k ∈ Finset.range (2 ^ n),
                    |(Ts / (2 ^ n : ℝ)) * negZ (dyadicPt q u₀ n k) ω -
                      ∫ r in (dyadicPt q u₀ n k : ℝ)..(dyadicPt q u₀ n (k + 1) : ℝ),
                        negZ (Real.toNNReal r) ω| ≤ (Ts / (2 ^ n : ℝ)) * (δ / (2 * Ts)) := by
                  intro k hk
                  have hk_lt := Finset.mem_range.mp hk
                  have hle_k := NNReal.coe_le_coe.mpr (dyadicPt_mono hqu n (Nat.le_succ k) hk_lt)
                  have hlen_k : (dyadicPt q u₀ n (k + 1) : ℝ) - (dyadicPt q u₀ n k : ℝ) =
                      Ts / (2 ^ n : ℝ) := by
                    rw [← NNReal.coe_sub (dyadicPt_mono hqu n (Nat.le_succ k) hk_lt)]
                    exact dyadicPt_step hqu n hk_lt
                  have hci : (Ts / (2 ^ n : ℝ)) * negZ (dyadicPt q u₀ n k) ω =
                      ∫ r in (dyadicPt q u₀ n k : ℝ)..(dyadicPt q u₀ n (k + 1) : ℝ),
                        negZ (dyadicPt q u₀ n k) ω := by
                    rw [intervalIntegral.integral_const, smul_eq_mul, hlen_k]
                  rw [hci, ← intervalIntegral.integral_sub intervalIntegrable_const
                    (hcn.intervalIntegrable _ _)]
                  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
                    (a := (dyadicPt q u₀ n k : ℝ)) (b := (dyadicPt q u₀ n (k + 1) : ℝ))
                    (C := δ / (2 * Ts))
                    (f := fun r => negZ (dyadicPt q u₀ n k) ω - negZ (Real.toNNReal r) ω)
                    fun r hr => by
                      rw [Set.uIoc_of_le hle_k] at hr
                      have ha1 := NNReal.coe_le_coe.mpr (by
                        exact dyadicPt_ge_left hqu n hk_lt.le)
                      have hb1 := NNReal.coe_le_coe.mpr (by
                        exact dyadicPt_le_right hqu n hk_lt)
                      have hd : dist (dyadicPt q u₀ n k : ℝ) r < γ := by
                        rw [Real.dist_eq, abs_of_nonpos (by linarith [hr.1]), neg_sub]
                        linarith [hr.2]
                      have := hγu _ ⟨ha1, hle_k.trans hb1⟩ r ⟨ha1.trans hr.1.le, hr.2.trans hb1⟩ hd
                      rw [Real.dist_eq, Real.toNNReal_coe, ← Real.norm_eq_abs] at this
                      exact this.le
                  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle_k), hlen_k,
                    mul_comm] at hbd
                  exact hbd
                calc ∑ k ∈ Finset.range (2 ^ n), _
                    ≤ ∑ _k ∈ Finset.range (2 ^ n), (Ts / (2 ^ n : ℝ)) * (δ / (2 * Ts)) :=
                      Finset.sum_le_sum hper
                  _ = δ / 2 := by
                      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow,
                        Nat.cast_ofNat]
                      have h1 : (2 : ℝ) ^ n ≠ 0 := by positivity
                      have h2 : Ts ≠ 0 := hTs.ne'
                      field_simp
                  _ < δ := half_lt_self hδ)
          have hrs_eq : ∀ n, ∫ ω, rs n ω ∂P =
              ∑ k ∈ Finset.range (2 ^ n), (Ts / (2 ^ n : ℝ)) * g (dyadicPt q u₀ n k : ℝ) := by
            intro n
            rw [integral_finsetSum _ fun k hk =>
              (hnegZ_int _ ⟨dyadicPt_ge_left hqu n (Finset.mem_range.mp hk).le,
                (dyadicPt_le_right hqu n (Finset.mem_range.mp hk).le).trans hut⟩).1.const_mul _]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [integral_const_mul]; simp [g, Real.toNNReal_coe]
          have hrs_r : Tendsto (fun n => ∫ ω, rs n ω ∂P) atTop
              (nhds (∫ r in (q : ℝ)..(u₀ : ℝ), g r)) := by
            simp_rw [hrs_eq]
            have huc := isCompact_Icc.uniformContinuousOn_of_continuous
              (s := Set.Icc (q : ℝ) (u₀ : ℝ))
              (hgc'.mono fun r hr => ⟨hr.1, hr.2.trans (NNReal.coe_le_coe.mpr hut)⟩)
            have hg_ii : ∀ a₁ ∈ Set.Icc (q : ℝ) (u₀ : ℝ), ∀ b₁ ∈ Set.Icc (q : ℝ) (u₀ : ℝ),
                IntervalIntegrable g volume a₁ b₁ := fun a₁ ha₁ b₁ hb₁ =>
              (hgc'.mono ((Set.uIcc_subset_Icc ha₁ hb₁).trans
                (fun r hr => ⟨hr.1, hr.2.trans (NNReal.coe_le_coe.mpr hut)⟩))).intervalIntegrable
            rw [Metric.tendsto_atTop]
            intro δ hδ
            obtain ⟨γ, hγ, hγu⟩ := Metric.uniformContinuousOn_iff.mp huc
              (δ / (2 * Ts)) (by positivity)
            have h0 : Tendsto (fun n : ℕ => Ts * (1 / 2 : ℝ) ^ n) atTop (nhds 0) := by
              simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤
                1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul Ts
            obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h0 γ hγ
            refine ⟨N, fun n hn_ge => ?_⟩
            have hst : Ts / (2 ^ n : ℝ) < γ := by
              have := hN n hn_ge
              rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this
              rwa [show Ts / (2 ^ n : ℝ) = Ts * (1 / 2 : ℝ) ^ n by
                rw [one_div, inv_pow, div_eq_mul_inv]]
            have hd_mem : ∀ j ≤ 2 ^ n, (dyadicPt q u₀ n j : ℝ) ∈ Set.Icc (q : ℝ) (u₀ : ℝ) :=
              fun j hj => ⟨NNReal.coe_le_coe.mpr (by
                exact dyadicPt_ge_left hqu n hj),
                NNReal.coe_le_coe.mpr (by
                exact dyadicPt_le_right hqu n hj)⟩
            have hsp : ∫ r in (q : ℝ)..(u₀ : ℝ), g r = ∑ k ∈ Finset.range (2 ^ n),
                ∫ r in (dyadicPt q u₀ n k : ℝ)..(dyadicPt q u₀ n (k + 1) : ℝ), g r := by
              have : ∀ j ≤ 2 ^ n, ∫ r in (q : ℝ)..(dyadicPt q u₀ n j : ℝ), g r =
                  ∑ k ∈ Finset.range j,
                    ∫ r in (dyadicPt q u₀ n k : ℝ)..(dyadicPt q u₀ n (k + 1) : ℝ), g r := by
                intro j; induction j with
                | zero => intro _; simp [dyadicPt_zero]
                | succ j ih =>
                  intro hj
                  have h0eq : (dyadicPt q u₀ n 0 : ℝ) = (q : ℝ) := by rw [dyadicPt_zero]
                  rw [Finset.sum_range_succ, ← ih (le_of_lt hj), ← h0eq,
                    intervalIntegral.integral_add_adjacent_intervals
                      (hg_ii _ (hd_mem 0 (Nat.zero_le _)) _ (hd_mem j (le_of_lt hj)))
                      (hg_ii _ (hd_mem j (le_of_lt hj)) _ (hd_mem (j + 1) hj))]
              simpa [dyadicPt_last hqu n] using this (2 ^ n) le_rfl
            rw [Real.dist_eq, hsp, ← Finset.sum_sub_distrib]
            refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
            have hper : ∀ k ∈ Finset.range (2 ^ n),
                |(Ts / (2 ^ n : ℝ)) * g (dyadicPt q u₀ n k : ℝ) -
                  ∫ r in (dyadicPt q u₀ n k : ℝ)..(dyadicPt q u₀ n (k + 1) : ℝ), g r| ≤
                (Ts / (2 ^ n : ℝ)) * (δ / (2 * Ts)) := by
              intro k hk
              have hk_lt := Finset.mem_range.mp hk
              have hle_k := NNReal.coe_le_coe.mpr (dyadicPt_mono hqu n (Nat.le_succ k) hk_lt)
              have hlen_k : (dyadicPt q u₀ n (k + 1) : ℝ) - (dyadicPt q u₀ n k : ℝ) =
                  Ts / (2 ^ n : ℝ) := by
                rw [← NNReal.coe_sub (dyadicPt_mono hqu n (Nat.le_succ k) hk_lt)]
                exact dyadicPt_step hqu n hk_lt
              have hci : (Ts / (2 ^ n : ℝ)) * g (dyadicPt q u₀ n k : ℝ) =
                  ∫ r in (dyadicPt q u₀ n k : ℝ)..(dyadicPt q u₀ n (k + 1) : ℝ),
                    g (dyadicPt q u₀ n k : ℝ) := by
                rw [intervalIntegral.integral_const, smul_eq_mul, hlen_k]
              rw [hci, ← intervalIntegral.integral_sub intervalIntegrable_const
                (hg_ii _ (hd_mem k hk_lt.le) _ (hd_mem (k + 1) hk_lt))]
              have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
                (a := (dyadicPt q u₀ n k : ℝ)) (b := (dyadicPt q u₀ n (k + 1) : ℝ))
                (C := δ / (2 * Ts))
                (f := fun r => g (dyadicPt q u₀ n k : ℝ) - g r) fun r hr => by
                  rw [Set.uIoc_of_le hle_k] at hr
                  have mk0 := hd_mem k hk_lt.le
                  have mk1 := hd_mem (k + 1) hk_lt
                  have hd : dist (dyadicPt q u₀ n k : ℝ) r < γ := by
                    rw [Real.dist_eq, abs_of_nonpos (by linarith [hr.1]), neg_sub]
                    linarith [hr.2]
                  exact (hγu _ mk0 r ⟨mk0.1.trans hr.1.le, hr.2.trans mk1.2⟩ hd).le
              rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle_k), hlen_k, mul_comm] at hbd
              exact hbd
            calc ∑ k ∈ Finset.range (2 ^ n), _
                ≤ ∑ _k ∈ Finset.range (2 ^ n), (Ts / (2 ^ n : ℝ)) * (δ / (2 * Ts)) :=
                  Finset.sum_le_sum hper
              _ = δ / 2 := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow,
                    Nat.cast_ofNat]
                  have h1 : (2 : ℝ) ^ n ≠ 0 := by positivity
                  have h2 : Ts ≠ 0 := hTs.ne'
                  field_simp
              _ < δ := half_lt_self hδ
          rw [← hu₀_coe]
          exact tendsto_nhds_unique hrs_l hrs_r
      have hint_negZ : Integrable (fun ω => ∫ r in (q : ℝ)..s, negZ (Real.toNNReal r) ω) P := by

        refine (integrable_const (((u₀ : ℝ) - (q : ℝ)) * R)).mono' ?_ ?_
        · have h1 := aestronglyMeasurable_stopped_rintegral
            (G := fun r ω => B.indicator (fun ω' => max (-Z (Real.toNNReal r) ω') 0) ω)
            (fun r => (((hZm _).neg).max measurable_const).indicator hBm)
            (hZc.mono fun ω hcZ => by
              by_cases hωB : ω ∈ B
              · simp only [Set.indicator_of_mem hωB]
                exact (continuous_neg.comp (hcZ.comp continuous_real_toNNReal)).max
                  continuous_const
              · simp only [Set.indicator_of_notMem hωB]; exact continuous_const)
            hqu aemeasurable_const (aemeasurable_const.min hτ_m)
            (fun ω => ⟨le_rfl, le_min hqu (pairExit_mem_Icc X Y hqt M ω).1, min_le_left _ _⟩)
          have h2 : AEStronglyMeasurable (fun ω =>
              ((u₀ : ℝ) - ((min u₀ (τ ω) : NNReal) : ℝ)) *
                negZ u₀ ω) P :=
            ((aestronglyMeasurable_const.sub
              (NNReal.continuous_coe.measurable.comp_aemeasurable
                (aemeasurable_const.min hτ_m)).aestronglyMeasurable)).mul
              (hnegZ_int u₀ ⟨hqu, hut⟩).1.aestronglyMeasurable
          refine (h1.add h2).congr ?_
          filter_upwards [hZc] with ω hcZ
          change (∫ r in (q : ℝ)..(min u₀ (τ ω) : ℝ),
            B.indicator (fun ω' => max (-Z (Real.toNNReal r) ω') 0) ω) +
            ((u₀ : ℝ) - (min u₀ (τ ω) : ℝ)) * negZ u₀ ω =
            ∫ r in (q : ℝ)..s, negZ (Real.toNNReal r) ω
          rw [← hu₀_coe]
          set c := min u₀ (τ ω)
          have hqc : (q : ℝ) ≤ (c : ℝ) :=
            NNReal.coe_le_coe.mpr (le_min hqu (pairExit_mem_Icc X Y hqt M ω).1)
          have hcu : (c : ℝ) ≤ (u₀ : ℝ) := NNReal.coe_le_coe.mpr (min_le_left _ _)
          have hcn : Continuous (fun r : ℝ => negZ (Real.toNNReal r) ω) := by
            by_cases hωB : ω ∈ B
            · simp only [negZ, Set.indicator_of_mem hωB]
              exact (continuous_neg.comp (hcZ.comp
                (continuous_real_toNNReal.min continuous_const))).max continuous_const
            · simp only [negZ, Set.indicator_of_notMem hωB]; exact continuous_const
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hcn.intervalIntegrable (q : ℝ) (c : ℝ)) (hcn.intervalIntegrable (c : ℝ) (u₀ : ℝ))]
          have hp_left : (∫ r in (q : ℝ)..(c : ℝ),
              B.indicator (fun ω' => max (-Z (Real.toNNReal r) ω') 0) ω) =
              ∫ r in (q : ℝ)..(c : ℝ), negZ (Real.toNNReal r) ω := by
            refine intervalIntegral.integral_congr fun r hr => ?_
            rw [Set.uIcc_of_le hqc] at hr
            have hrτ : Real.toNNReal r ≤ τ ω := by
              rw [Real.toNNReal_le_iff_le_coe]
              exact hr.2.trans (NNReal.coe_le_coe.mpr (min_le_right _ _))
            by_cases hωB : ω ∈ B <;> simp [negZ, hωB, min_eq_left hrτ]
          have hp_right : ((u₀ : ℝ) - (c : ℝ)) * negZ u₀ ω =
              ∫ r in (c : ℝ)..(u₀ : ℝ), negZ (Real.toNNReal r) ω := by
            have hconst : ∫ r in (c : ℝ)..(u₀ : ℝ), negZ (Real.toNNReal r) ω =
                ∫ r in (c : ℝ)..(u₀ : ℝ), negZ u₀ ω := by
              rcases eq_or_lt_of_le (min_le_left u₀ (τ ω)) with heq_u | hlt_u
              · have hcu_eq : c = u₀ := heq_u; simp [hcu_eq]
              · have hτu : τ ω ≤ u₀ := le_of_not_gt fun hgt => hlt_u.ne (min_eq_left hgt.le)
                have hcτ : c = τ ω := min_eq_right hτu
                refine intervalIntegral.integral_congr fun r hr => ?_
                rw [Set.uIcc_of_le hcu] at hr
                have hτr : τ ω ≤ Real.toNNReal r := by
                  rw [← NNReal.coe_le_coe,
                    Real.coe_toNNReal r (le_trans (NNReal.coe_nonneg q) (hqc.trans hr.1))]
                  exact hcτ ▸ hr.1
                by_cases hωB : ω ∈ B <;> simp [negZ, hωB, min_eq_right hτr, min_eq_right hτu]
            rw [hconst, intervalIntegral.integral_const, smul_eq_mul]
          exact congrArg₂ (· + ·) hp_left hp_right
        · filter_upwards [hXc, hYc, hZc] with ω hcX hcY hcZ
          rw [← hu₀_coe, Real.norm_eq_abs]
          have hle_u := NNReal.coe_le_coe.mpr hqu
          have hpt_r : ∀ r ∈ Set.Icc (q : ℝ) (u₀ : ℝ),
              0 ≤ negZ (Real.toNNReal r) ω ∧ negZ (Real.toNNReal r) ω ≤ R := by
            intro r hr
            by_cases hωB : ω ∈ B
            · simp only [negZ, Set.indicator_of_mem hωB]
              refine ⟨le_max_right _ _, max_le ?_ hR⟩
              have hqr : q ≤ Real.toNNReal r := by
                rw [← NNReal.coe_le_coe,
                  Real.coe_toNNReal r (le_trans (NNReal.coe_nonneg q) hr.1)]; exact hr.1
              have hru : Real.toNNReal r ≤ u₀ := by
                rw [Real.toNNReal_le_iff_le_coe]; exact hr.2
              rcases eq_or_lt_of_le (pairExit_mem_Icc X Y hqt M ω).1 with hqeq | hpos
              · have hm : min (Real.toNNReal r) (τ ω) = q := by
                  simp [τ, ← hqeq, min_eq_right hqr]
                have hzq : 0 ≤ Z q ω := hωB
                rw [hm]; linarith
              · obtain ⟨hxM, hyM⟩ := pairExit_bound_before hcX hcY hqt M
                  (le_min hqr (pairExit_mem_Icc X Y hqt M ω).1) (min_le_right _ _) hpos
                linarith [(abs_le.mp (hZR ω _
                  (le_min hqr (pairExit_mem_Icc X Y hqt M ω).1)
                  ((min_le_left _ _).trans (hru.trans hut)) hxM hyM).1).1]
            · simp [negZ, Set.indicator_of_notMem hωB, hR]
          have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
            (a := (q : ℝ)) (b := (u₀ : ℝ)) (C := R)
            (f := fun r => negZ (Real.toNNReal r) ω) fun r hr => by
              rw [Set.uIoc_of_le hle_u] at hr
              have hb := hpt_r r ⟨hr.1.le, hr.2⟩
              rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2
          rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle_u), mul_comm] at hbd
      have hub : ∫ ω, B.indicator (fun ω' => ∫ r in (q : ℝ)..((min u₀ (τ ω') : NNReal) : ℝ),
          (0 + (-posReg1 ε (-Z (Real.toNNReal r) ω')) * μ (Real.toNNReal r) ω' +
            (1 / 2) * posReg2 ε (-Z (Real.toNNReal r) ω') *
              (σ (Real.toNNReal r) ω') ^ 2)) ω ∂P ≤
          (KPlus : ℝ) * (∫ r in (q : ℝ)..s, g r) +
            3 * (Ka : ℝ) ^ 2 * ((u₀ : ℝ) - (q : ℝ)) * ε := by
        have hdom := (hint_negZ.const_mul (KPlus : ℝ)).add
          (integrable_const (3 * (Ka : ℝ) ^ 2 * ((u₀ : ℝ) - (q : ℝ)) * ε))
        have hle := integral_mono_ae hi_r hdom (by
          filter_upwards [hΩ₀] with ω ⟨hcX, hcY, hcμ, hcσ, _, _⟩
          change B.indicator _ ω ≤ (KPlus : ℝ) * (∫ r in (q : ℝ)..s, negZ (Real.toNNReal r) ω) +
            3 * (Ka : ℝ) ^ 2 * ((u₀ : ℝ) - (q : ℝ)) * ε
          have hTs_nn : 0 ≤ (u₀ : ℝ) - (q : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hqu)
          by_cases hωB : ω ∈ B
          · rw [Set.indicator_of_mem hωB]
            set c := min u₀ (τ ω)
            have hqc : (q : ℝ) ≤ (c : ℝ) :=
              NNReal.coe_le_coe.mpr (le_min hqu (pairExit_mem_Icc X Y hqt M ω).1)
            have hcu : (c : ℝ) ≤ s := by
              rw [← hu₀_coe]; exact NNReal.coe_le_coe.mpr (min_le_left _ _)
            have hcZ : Continuous (fun r : ℝ => Z (Real.toNNReal r) ω) :=
              (hcY.sub hcX).comp continuous_real_toNNReal
            have hcL : Continuous (fun r : ℝ =>
                0 + (-posReg1 ε (-Z (Real.toNNReal r) ω)) * μ (Real.toNNReal r) ω +
                  (1 / 2) * posReg2 ε (-Z (Real.toNNReal r) ω) *
                    (σ (Real.toNNReal r) ω) ^ 2) :=
              (continuous_const.add ((continuous_neg.comp (hc1.comp (continuous_neg.comp hcZ))).mul
                (hcμ.comp continuous_real_toNNReal))).add
                ((continuous_const.mul (hc2.comp (continuous_neg.comp hcZ))).mul
                  ((hcσ.comp continuous_real_toNNReal).pow 2))
            have hcR : Continuous (fun r : ℝ =>
                (KPlus : ℝ) * max (-Z (Real.toNNReal r) ω) 0 + 3 * (Ka : ℝ) ^ 2 * ε) :=
              (continuous_const.mul ((continuous_neg.comp hcZ).max continuous_const)).add
                continuous_const
            have h1 := intervalIntegral.integral_mono_on hqc
              (hcL.intervalIntegrable (μ := volume) _ _) (hcR.intervalIntegrable (μ := volume) _ _)
              fun r _ => hgen_pt (Real.toNNReal r) ω
            have hi_split : (∫ r in (q : ℝ)..(c : ℝ),
                ((KPlus : ℝ) * max (-Z (Real.toNNReal r) ω) 0 + 3 * (Ka : ℝ) ^ 2 * ε)) =
                (KPlus : ℝ) * (∫ r in (q : ℝ)..(c : ℝ), max (-Z (Real.toNNReal r) ω) 0) +
                ((c : ℝ) - (q : ℝ)) * (3 * (Ka : ℝ) ^ 2 * ε) := by
              have hia : IntervalIntegrable
                  (fun r : ℝ => (KPlus : ℝ) *
                    max (-Z (Real.toNNReal r) ω) 0) volume (q : ℝ) (c : ℝ) :=
                (continuous_const.mul ((continuous_neg.comp hcZ).max
                  continuous_const)).intervalIntegrable (μ := volume) _ _
              have hadd := intervalIntegral.integral_add hia
                (intervalIntegrable_const (μ := volume) (c := 3 * (Ka : ℝ) ^ 2 * ε))
              have hcm := intervalIntegral.integral_const_mul (a := (q : ℝ)) (b := (c : ℝ))
                (μ := volume) (KPlus : ℝ) (fun r : ℝ => max (-Z (Real.toNNReal r) ω) 0)
              rw [hadd, hcm, intervalIntegral.integral_const, smul_eq_mul]
            rw [hi_split] at h1
            have hc_eq : ∫ r in (q : ℝ)..(c : ℝ), max (-Z (Real.toNNReal r) ω) 0 =
                ∫ r in (q : ℝ)..(c : ℝ), negZ (Real.toNNReal r) ω := by
              refine intervalIntegral.integral_congr fun r hr => ?_
              rw [Set.uIcc_of_le hqc] at hr
              have hrτ : Real.toNNReal r ≤ τ ω := by
                rw [Real.toNNReal_le_iff_le_coe]
                exact hr.2.trans (NNReal.coe_le_coe.mpr (min_le_right _ _))
              simp [negZ, hωB, min_eq_left hrτ]
            have hcn : Continuous (fun r : ℝ => negZ (Real.toNNReal r) ω) := by
              simp only [negZ, Set.indicator_of_mem hωB]
              exact (continuous_neg.comp ((hcY.sub hcX).comp
                (continuous_real_toNNReal.min continuous_const))).max continuous_const
            have hext : ∫ r in (q : ℝ)..(c : ℝ), negZ (Real.toNNReal r) ω ≤
                ∫ r in (q : ℝ)..s, negZ (Real.toNNReal r) ω := by
              rw [← intervalIntegral.integral_add_adjacent_intervals
                (hcn.intervalIntegrable (μ := volume) (q : ℝ) (c : ℝ))
                (hcn.intervalIntegrable (μ := volume) (c : ℝ) s)]
              have htail_nn : 0 ≤ ∫ r in (c : ℝ)..s, negZ (Real.toNNReal r) ω :=
                intervalIntegral.integral_nonneg hcu fun _ _ =>
                  Set.indicator_nonneg (fun _ _ => le_max_right _ _) ω
              linarith
            have h1' := mul_le_mul_of_nonneg_left (hc_eq.le.trans hext) (NNReal.coe_nonneg KPlus)
            have h2' : ((c : ℝ) - (q : ℝ)) * (3 * (Ka : ℝ) ^ 2 * ε) ≤
                3 * (Ka : ℝ) ^ 2 * ((u₀ : ℝ) - (q : ℝ)) * ε := by
              have : (c : ℝ) - (q : ℝ) ≤ (u₀ : ℝ) - (q : ℝ) := by linarith [hu₀_coe]
              have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ 3 * (Ka : ℝ) ^ 2 * ε)
              linarith
            linarith
          · rw [Set.indicator_of_notMem hωB]
            have hnn_i : 0 ≤ ∫ r in (q : ℝ)..s, negZ (Real.toNNReal r) ω :=
              intervalIntegral.integral_nonneg hs.1 fun _ _ =>
                Set.indicator_nonneg (fun _ _ => le_max_right _ _) ω
            exact add_nonneg (mul_nonneg (NNReal.coe_nonneg _) hnn_i) (by positivity))
        have hdom_eq : ∫ ω, ((KPlus : ℝ) * (∫ r in (q : ℝ)..s, negZ (Real.toNNReal r) ω) +
            3 * (Ka : ℝ) ^ 2 * ((u₀ : ℝ) - (q : ℝ)) * ε) ∂P =
            (KPlus : ℝ) * (∫ r in (q : ℝ)..s, g r) +
            3 * (Ka : ℝ) ^ 2 * ((u₀ : ℝ) - (q : ℝ)) * ε := by
          rw [integral_add (f := fun ω => (KPlus : ℝ) * ∫ r in (q : ℝ)..s,
            negZ (Real.toNNReal r) ω)
            (g := fun _ : Ω => 3 * (Ka : ℝ) ^ 2 * ((u₀ : ℝ) - (q : ℝ)) * ε)
            (hint_negZ.const_mul _) (integrable_const _),
            integral_const_mul, integral_const, hswap]
          simp
        exact hle.trans_eq hdom_eq
      rw [hito] at hlb
      linarith
    have hg0 := gronwall_zero (NNReal.coe_le_coe.mpr hqt) (NNReal.coe_nonneg KPlus) hgc' hgnn hgle
    intro u₀ hqu hut
    have hgu0 : ∫ ω, negZ u₀ ω ∂P = 0 := by
      simpa [g, Real.toNNReal_coe] using
        hg0 (u₀ : ℝ) ⟨NNReal.coe_le_coe.mpr hqu, NNReal.coe_le_coe.mpr hut⟩
    have hae0 : negZ u₀ =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg
        (fun ω => Set.indicator_nonneg (fun _ _ => le_max_right _ _) ω)
        (hnegZ_int u₀ ⟨hqu, hut⟩).1).mp hgu0
    filter_upwards [hae0] with ω hω hωB
    have hm0 : max (-Z (min u₀ (τ ω)) ω) 0 = 0 := by simpa [negZ, hωB] using hω
    have hle : -Z (min u₀ (τ ω)) ω ≤ 0 := hm0 ▸ le_max_left _ _
    linarith
  -- Intersect over m : ℕ and dense u₀ ∈ {q, t} ∪ (ℚ ∩ [q, t]), then pass M = m + 1 → ∞!
  have hall_m : ∀ᵐ ω ∂P, ∀ m : ℕ, ω ∈ B →
      0 ≤ Z (min t (pairExit X Y q t ((m : ℝ) + 1) ω)) ω ∧
      ∀ c : ℚ, (q : ℝ) ≤ (c : ℝ) → (c : ℝ) ≤ (t : ℝ) →
        0 ≤ Z (min (Real.toNNReal (c : ℝ)) (pairExit X Y q t ((m : ℝ) + 1) ω)) ω := by
    rw [ae_all_iff]; intro m
    have ht_ae := hstop_zero m t hqt le_rfl
    have hq_ae : ∀ᵐ ω ∂P, ∀ c : ℚ, (q : ℝ) ≤ (c : ℝ) → (c : ℝ) ≤ (t : ℝ) →
        ω ∈ B → 0 ≤ Z (min (Real.toNNReal (c : ℝ)) (pairExit X Y q t ((m : ℝ) + 1) ω)) ω := by
      rw [ae_all_iff]; intro c
      by_cases hc : (q : ℝ) ≤ (c : ℝ) ∧ (c : ℝ) ≤ (t : ℝ)
      · have h1 : q ≤ Real.toNNReal (c : ℝ) := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (le_trans (NNReal.coe_nonneg q) hc.1)]
          exact hc.1
        have h2 : Real.toNNReal (c : ℝ) ≤ t := by rw [Real.toNNReal_le_iff_le_coe]; exact hc.2
        filter_upwards [hstop_zero m _ h1 h2] with ω hω _ _ hBω using hω hBω
      · exact ae_of_all _ fun _ h1 h2 => absurd ⟨h1, h2⟩ hc
    filter_upwards [ht_ae, hq_ae] with ω h1 h2 hBω
      using ⟨h1 hBω, fun c hc1 hc2 => h2 c hc1 hc2 hBω⟩
  filter_upwards [hXc, hYc, hall_m] with ω hcX hcY hall hxy u hu
  have hωB : ω ∈ B := sub_nonneg.mpr hxy
  -- Choose m so sup_{r ∈ [q, t]} max |X r ω| |Y r ω| < m + 1, forcing pairExit = t
  obtain ⟨r1, _, hr1⟩ := isCompact_Icc.exists_isMaxOn ⟨q, le_rfl, hqt⟩
    (continuous_abs.comp hcX).continuousOn
  obtain ⟨r2, _, hr2⟩ := isCompact_Icc.exists_isMaxOn ⟨q, le_rfl, hqt⟩
    (continuous_abs.comp hcY).continuousOn
  obtain ⟨m, hm⟩ := exists_nat_gt (max |X r1 ω| |Y r2 ω|)
  have hτ_eq : pairExit X Y q t ((m : ℝ) + 1) ω = t := by
    have hempty : {r : NNReal | q ≤ r ∧ r ≤ t ∧
        ((m : ℝ) + 1 ≤ |X r ω| ∨ (m : ℝ) + 1 ≤ |Y r ω|)} = ∅ := by
      ext r; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, hx | hy⟩
      · have hb : |X r ω| ≤ |X r1 ω| := hr1 ⟨h1, h2⟩; linarith [le_max_left |X r1 ω| |Y r2 ω|]
      · have hb : |Y r ω| ≤ |Y r2 ω| := hr2 ⟨h1, h2⟩; linarith [le_max_right |X r1 ω| |Y r2 ω|]
    simp [pairExit, hempty]
  obtain ⟨hzt, hzrat⟩ := hall m hωB
  rw [hτ_eq, min_self] at hzt
  suffices hzu : 0 ≤ Z u ω by dsimp only [Z] at hzu; linarith
  rcases eq_or_lt_of_le hu.1 with rfl | hqu'
  · exact hωB
  · rcases eq_or_lt_of_le hu.2 with rfl | hut'
    · exact hzt
    · by_contra hneg
      have hlt0 : Z u ω < 0 := lt_of_not_ge hneg
      have hcZr : Continuous (fun s : ℝ => Z (Real.toNNReal s) ω) :=
        (hcY.sub hcX).comp continuous_real_toNNReal
      have hopen : IsOpen ({s : ℝ | Z (Real.toNNReal s) ω < 0} ∩ Set.Ioo (q : ℝ) (t : ℝ)) :=
        (isOpen_lt hcZr continuous_const).inter isOpen_Ioo
      obtain ⟨c, hc_mem⟩ := Rat.denseRange_cast.exists_mem_open hopen
        ⟨(u : ℝ), by simpa [Real.toNNReal_coe] using hlt0,
          NNReal.coe_lt_coe.mpr hqu', NNReal.coe_lt_coe.mpr hut'⟩
      have hct : Real.toNNReal (c : ℝ) ≤ t := by
        rw [Real.toNNReal_le_iff_le_coe]; exact hc_mem.2.2.le
      have hge := hzrat c hc_mem.2.1.le hc_mem.2.2.le
      rw [hτ_eq, min_eq_left hct] at hge
      exact not_lt_of_ge hge hc_mem.1

/-- Forward strict comparison: for `q < t`, `P {X q ≤ Y q ∧ Y t ≤ X t} = 0`. -/
private lemma invBar_pointwise_gen_bound {s T z ε η KPlus Ka K δ μv σv : ℝ}
    (hs0 : 0 ≤ s) (hsT : s ≤ T) (hT : 0 < T) (hz : 0 ≤ z) (hε : 0 < ε) (hη : 0 < η)
    (hK : 0 < K) (hKge : KPlus + Ka ^ 2 ≤ K) (hδ : δ = η / K)
    (hμ_lb : 2 * η - KPlus * z ≤ μv) (hσ2_ub : σv ^ 2 ≤ Ka ^ 2 * z ^ 2) :
    (2 * s) * (z + ε)⁻¹ + s ^ 2 * (-((z + ε) ^ 2)⁻¹) * μv +
      (1 / 2) * (s ^ 2 * (2 * ((z + ε) ^ 3)⁻¹)) * σv ^ 2 ≤
    1 / η + (2 * T + K * T ^ 2) / δ := by
  set w := z + ε
  have hw : 0 < w := by linarith
  have hwne : w ≠ 0 := hw.ne'
  have hδ_pos : 0 < δ := hδ ▸ div_pos hη hK
  have hd : s ^ 2 * (-(w ^ 2)⁻¹) * μv ≤ s ^ 2 * (-(w ^ 2)⁻¹) * (2 * η - KPlus * z) :=
    mul_le_mul_of_nonpos_left hμ_lb
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) (neg_nonpos.mpr (by positivity)))
  have hq : (1 / 2) * (s ^ 2 * (2 * (w ^ 3)⁻¹)) * σv ^ 2 ≤ Ka ^ 2 * z * (s / w) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hσ2_ub
      (by positivity : 0 ≤ (1 / 2) * (s ^ 2 * (2 * (w ^ 3)⁻¹)))
    have h2 : (1 / 2) * (s ^ 2 * (2 * (w ^ 3)⁻¹)) * (Ka ^ 2 * z ^ 2) =
        Ka ^ 2 * z * (s / w) ^ 2 * (z / w) := by field_simp
    rw [h2] at h1
    exact h1.trans (mul_le_of_le_one_right (by positivity) ((div_le_one hw).mpr (by linarith)))
  set u := s / w
  have hu : 0 ≤ u := div_nonneg hs0 hw.le
  have hid : (2 * s) * w⁻¹ + s ^ 2 * (-(w ^ 2)⁻¹) * (2 * η - KPlus * z) + Ka ^ 2 * z * u ^ 2 =
      2 * u + ((KPlus + Ka ^ 2) * z - 2 * η) * u ^ 2 := by
    simp only [u]; field_simp; ring
  have hstep1 : (2 * s) * w⁻¹ + s ^ 2 * (-(w ^ 2)⁻¹) * μv +
      (1 / 2) * (s ^ 2 * (2 * (w ^ 3)⁻¹)) * σv ^ 2 ≤ 2 * u + (K * z - 2 * η) * u ^ 2 := by
    have hle1 : (2 * s) * w⁻¹ + s ^ 2 * (-(w ^ 2)⁻¹) * μv +
        (1 / 2) * (s ^ 2 * (2 * (w ^ 3)⁻¹)) * σv ^ 2 ≤
        2 * u + ((KPlus + Ka ^ 2) * z - 2 * η) * u ^ 2 := by linarith
    have hle2 : ((KPlus + Ka ^ 2) * z - 2 * η) * u ^ 2 ≤ (K * z - 2 * η) * u ^ 2 :=
      mul_le_mul_of_nonneg_right
        (sub_le_sub_right (mul_le_mul_of_nonneg_right hKge hz) (2 * η)) (sq_nonneg u)
    linarith
  by_cases hzd : z ≤ δ
  · have hKz : K * z ≤ η := by
      have := mul_le_mul_of_nonneg_left hzd hK.le
      rwa [hδ, mul_div_cancel₀ η hK.ne'] at this
    have hq1 : 2 * u + (K * z - 2 * η) * u ^ 2 ≤ 2 * u - η * u ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right (show K * z - 2 * η ≤ -η by linarith) (sq_nonneg u)]
    have hq2 : 2 * u - η * u ^ 2 ≤ 1 / η := by
      rw [le_div_iff₀ hη]; nlinarith [sq_nonneg (η * u - 1)]
    have hpos2 : 0 ≤ (2 * T + K * T ^ 2) / δ := by positivity
    linarith
  · have hdw : δ ≤ w := by linarith
    have hu_le : u ≤ T / δ :=
      (div_le_div_of_nonneg_right hsT hw.le).trans (div_le_div_of_nonneg_left hT.le hδ_pos hdw)
    have hzu2 : z * u ^ 2 ≤ T ^ 2 / δ := by
      have hzw2 : z / w ^ 2 ≤ 1 / δ := by
        calc z / w ^ 2 ≤ w / w ^ 2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg w)
          _ = 1 / w := by field_simp
          _ ≤ 1 / δ := one_div_le_one_div_of_le hδ_pos hdw
      calc z * u ^ 2 = s ^ 2 * (z / w ^ 2) := by simp only [u]; ring
        _ ≤ T ^ 2 * (1 / δ) :=
            mul_le_mul (pow_le_pow_left₀ hs0 hsT 2) hzw2 (by positivity) (sq_nonneg T)
        _ = T ^ 2 / δ := by ring
    have hq1 : 2 * u + (K * z - 2 * η) * u ^ 2 ≤ (2 * T + K * T ^ 2) / δ := by
      have h1 : (K * z - 2 * η) * u ^ 2 ≤ K * (z * u ^ 2) := by
        have := mul_le_mul_of_nonneg_right (show K * z - 2 * η ≤ K * z by linarith) (sq_nonneg u)
        linarith [show K * z * u ^ 2 = K * (z * u ^ 2) by ring]
      have h2 : K * (z * u ^ 2) ≤ K * (T ^ 2 / δ) := mul_le_mul_of_nonneg_left hzu2 hK.le
      have h3 : 2 * (T / δ) + K * (T ^ 2 / δ) = (2 * T + K * T ^ 2) / δ := by ring
      linarith
    have hpos1 : 0 ≤ 1 / η := by positivity
    linarith

private lemma sde_strict_comparison {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {F : Filtration NNReal mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : NNReal → Ω → ℝ} (hW : IsFiltrationBrownian F P W)
    {bMinus bPlus a : NNReal × ℝ → ℝ} {KMinus KPlus Ka : NNReal}
    (hbM : LipschitzWith KMinus bMinus) (hbP : LipschitzWith KPlus bPlus)
    (ha : LipschitzWith Ka a)
    (hlt : ∀ (r : NNReal) (x : ℝ), bMinus (r, x) < bPlus (r, x))
    {X Y : NNReal → Ω → ℝ}
    (hX : IsSDESolution F P W bMinus a X) (hY : IsSDESolution F P W bPlus a Y)
    {q t : NNReal} (hqt : q < t) :
    P {ω | X q ω ≤ Y q ω ∧ Y t ω ≤ X t ω} = 0 := by
  obtain ⟨I, hμa, hσa, hI, hΩ₀, hR_ex⟩ := sde_diff_setup hbM hbP ha hX hY
  have hweak := sde_weak_comparison hW hbM hbP ha hlt hX hY hqt.le
  let Z : NNReal → Ω → ℝ := fun r ω => Y r ω - X r ω
  let μ : NNReal → Ω → ℝ := fun r ω => bPlus (r, Y r ω) - bMinus (r, X r ω)
  let σ : NNReal → Ω → ℝ := fun r ω => a (r, Y r ω) - a (r, X r ω)
  let B : Set Ω := {ω | 0 ≤ Z q ω}
  have hB : MeasurableSet[F q] B := ((hY.1 q).sub (hX.1 q)) measurableSet_Ici
  have hBm : MeasurableSet B := F.le q B hB
  set T : ℝ := (t : ℝ) - (q : ℝ)
  have hT : 0 < T := sub_pos.mpr (NNReal.coe_lt_coe.mpr hqt)
  -- For each m : ℕ, P (B ∩ pairAlive X Y q t (m+1) ∩ {Z t = 0}) = 0
  have hEm_zero : ∀ m : ℕ,
      P ((B ∩ pairAlive X Y q t ((m : ℝ) + 1)) ∩ {ω | Z t ω = 0}) = 0 := by
    intro m
    set M : ℝ := (m : ℝ) + 1
    have hM : 0 < M := by positivity
    obtain ⟨R, hR, hZR0⟩ := hR_ex t M hM.le
    have hZR : ∀ ω (r : NNReal), q ≤ r → r ≤ t → |X r ω| ≤ M → |Y r ω| ≤ M →
        |Z r ω| ≤ R ∧ |μ r ω| ≤ R ∧ |σ r ω| ≤ R :=
      fun ω r _ hrt hx hy => hZR0 ω r hrt hx hy
    -- Uniform positive gap 2 * η ≤ bPlus - bMinus on [q, t] × [-M, M]
    let S : Set (NNReal × ℝ) := Set.Icc q t ×ˢ Set.Icc (-M) M
    obtain ⟨p₀, hp₀_m, hp₀_min⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
      (s := S) ⟨(q, 0), ⟨le_rfl, hqt.le⟩, ⟨by linarith, hM.le⟩⟩
      (hbP.continuous.sub hbM.continuous).continuousOn
    set η : ℝ := (bPlus p₀ - bMinus p₀) / 2
    have hη : 0 < η := half_pos (sub_pos.mpr (hlt p₀.1 p₀.2))
    have hgap : ∀ r ∈ Set.Icc q t, ∀ x ∈ Set.Icc (-M) M, 2 * η ≤ bPlus (r, x) - bMinus (r, x) := by
      intro r hr x hx
      have hm : bPlus p₀ - bMinus p₀ ≤ bPlus (r, x) - bMinus (r, x) := hp₀_min ⟨hr, hx⟩
      simp only [η]; linarith
    set K : ℝ := (KPlus : ℝ) + (Ka : ℝ) ^ 2 + 1
    have hK : 0 < K := by positivity
    set δ : ℝ := η / K
    have hδ : 0 < δ := div_pos hη hK
    set CM : ℝ := 1 / η + (2 * T + K * T ^ 2) / δ
    have hCM : 0 < CM := by positivity
    let Em : Set Ω := (B ∩ pairAlive X Y q t M) ∩ {ω | Z t ω = 0}
    have hEm_m : MeasurableSet Em :=
      (hBm.inter (F.le t _ (measurableSet_pairAlive hX.1 hY.1 hqt.le M))).inter
        (((adapted_measurable hY.1 t).sub (adapted_measurable hX.1 t)) (measurableSet_singleton 0))
    let τ : Ω → NNReal := pairExit X Y q t M
    -- Bound (P Em).toReal ≤ (CM / T) * ε for every ε > 0
    have htr_le : ∀ ε : ℝ, 0 < ε → (P Em).toReal ≤ (CM / T) * ε := by
      intro ε hε
      obtain ⟨hc0, hc1, hc2, hd0, hd1, hge0⟩ := invBar_props hε
      let f : ℝ → ℝ → ℝ := fun u z => (u - (q : ℝ)) ^ 2 * invBar0 ε z
      let ft : ℝ → ℝ → ℝ := fun u z => (2 * (u - (q : ℝ))) * invBar0 ε z
      let fz : ℝ → ℝ → ℝ := fun u z => (u - (q : ℝ)) ^ 2 * invBar1 ε z
      let fzz : ℝ → ℝ → ℝ := fun u z => (u - (q : ℝ)) ^ 2 * invBar2 ε z
      have hcs : Continuous (fun p : ℝ × ℝ => p.1 - (q : ℝ)) :=
        continuous_fst.sub continuous_const
      have hdfz_s : ∀ u z, HasDerivAt (fun x => f u x) (fz u z) z :=
        fun u z => (hd0 z).const_mul ((u - (q : ℝ)) ^ 2)
      have hdfzz_s : ∀ u z, HasDerivAt (fun x => fz u x) (fzz u z) z :=
        fun u z => (hd1 z).const_mul ((u - (q : ℝ)) ^ 2)
      obtain ⟨hi_l, hi_r, hito⟩ := stopped_ito_c12
        hW hX.1 hY.1 hμa hσa hI hΩ₀ hqt.le le_rfl hR hZR hB f ft fz fzz
        ((hcs.pow 2).mul (hc0.comp continuous_snd))
        ((continuous_const.mul hcs).mul (hc0.comp continuous_snd))
        ((hcs.pow 2).mul (hc1.comp continuous_snd))
        ((hcs.pow 2).mul (hc2.comp continuous_snd))
        (fun u z => by
          have d : HasDerivAt (fun s => (s - (q : ℝ)) ^ 2 * invBar0 ε z)
              ((((2 : ℕ) : ℝ) * (u - (q : ℝ)) ^ (2 - 1) * 1) * invBar0 ε z) u :=
            (((hasDerivAt_id u).sub_const (q : ℝ)).pow 2).mul_const (invBar0 ε z)
          have he : (((2 : ℕ) : ℝ) * (u - (q : ℝ)) ^ (2 - 1) * 1) * invBar0 ε z =
              (2 * (u - (q : ℝ))) * invBar0 ε z := by push_cast; ring
          rwa [he] at d)
        hdfz_s hdfzz_s
      -- Lower bound LHS ≥ T^2 * ε⁻¹ * (P Em).toReal
      have hlb : T ^ 2 * ε⁻¹ * (P Em).toReal ≤
          ∫ ω, B.indicator (fun ω' =>
            f ((min t (τ ω') : NNReal) : ℝ) (Z (min t (τ ω')) ω') - f (q : ℝ) (Z q ω')) ω ∂P := by
        have hle := integral_mono_ae ((integrable_const (T ^ 2 * ε⁻¹)).indicator hEm_m) hi_l (by
          filter_upwards [hΩ₀, hweak] with ω ⟨hcX, hcY, _, _, _, _⟩ hw
          have hmin_t : min t (τ ω) = τ ω := min_eq_right (pairExit_mem_Icc X Y hqt.le M ω).2
          have hfq : f (q : ℝ) (Z q ω) = 0 := by simp [f]
          change Em.indicator (fun _ => T ^ 2 * ε⁻¹) ω ≤
            B.indicator (fun ω' => f ((min t (τ ω') : NNReal) : ℝ) (Z (min t (τ ω')) ω') -
              f (q : ℝ) (Z q ω')) ω
          by_cases hωE : ω ∈ Em
          · rcases hωE with ⟨⟨hωB, hal⟩, hzt0⟩
            have hωEm : ω ∈ Em := ⟨⟨hωB, hal⟩, hzt0⟩
            have hτt : τ ω = t := by
              have hxlt := (mem_openSupBelow_iff hcX hqt.le M).mp hal.1
              have hylt := (mem_openSupBelow_iff hcY hqt.le M).mp hal.2
              have hempty : {r : NNReal | q ≤ r ∧ r ≤ t ∧
                  (M ≤ |X r ω| ∨ M ≤ |Y r ω|)} = ∅ := by
                ext r; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
                rintro ⟨h1, h2, hx | hy⟩
                · linarith [hxlt r h1 h2]
                · linarith [hylt r h1 h2]
              simp [τ, pairExit, hempty]
            rw [Set.indicator_of_mem hωEm, Set.indicator_of_mem hωB, hmin_t, hfq, sub_zero, hτt]
            have hzt0_eq : Z t ω = 0 := hzt0
            dsimp only [f, T]
            rw [hzt0_eq, (hge0 0 le_rfl).1, zero_add]
          · rw [Set.indicator_of_notMem hωE]
            by_cases hωB : ω ∈ B
            · rw [Set.indicator_of_mem hωB, hmin_t, hfq, sub_zero]
              have hxy : X q ω ≤ Y q ω := sub_nonneg.mp hωB
              have hzτ : 0 ≤ Z (τ ω) ω :=
                sub_nonneg.mpr (hw hxy (τ ω) (pairExit_mem_Icc X Y hqt.le M ω))
              simp only [f, (hge0 _ hzτ).1]
              positivity
            · rw [Set.indicator_of_notMem hωB])
        rw [integral_indicator_const _ hEm_m, smul_eq_mul, Measure.real, mul_comm] at hle
        exact hle
      -- Upper bound RHS ≤ CM * T uniformly in ε!
      have hub : ∫ ω, B.indicator (fun ω' =>
          ∫ r in (q : ℝ)..((min t (τ ω') : NNReal) : ℝ),
            (ft r (Z (Real.toNNReal r) ω') +
              fz r (Z (Real.toNNReal r) ω') * μ (Real.toNNReal r) ω' +
              (1 / 2) * fzz r (Z (Real.toNNReal r) ω') *
                (σ (Real.toNNReal r) ω') ^ 2)) ω ∂P ≤ CM * T := by
        have hle := integral_mono_ae hi_r (integrable_const (CM * T)) (by
          filter_upwards [hΩ₀, hweak] with ω ⟨hcX, hcY, hcμ, hcσ, _, _⟩ hw
          have hmin_t : min t (τ ω) = τ ω := min_eq_right (pairExit_mem_Icc X Y hqt.le M ω).2
          by_cases hωB : ω ∈ B
          · rw [Set.indicator_of_mem hωB, hmin_t]
            rcases eq_or_lt_of_le (pairExit_mem_Icc X Y hqt.le M ω).1 with hqeq | hpos
            · have hτq : τ ω = q := hqeq.symm
              rw [hτq, intervalIntegral.integral_same]; positivity
            · have hqτ := NNReal.coe_le_coe.mpr (pairExit_mem_Icc X Y hqt.le M ω).1
              have hτt := NNReal.coe_le_coe.mpr (pairExit_mem_Icc X Y hqt.le M ω).2
              have hxy : X q ω ≤ Y q ω := sub_nonneg.mp hωB
              have hcZ : Continuous (fun r : ℝ => Z (Real.toNNReal r) ω) :=
                (hcY.sub hcX).comp continuous_real_toNNReal
              have hcr : Continuous (fun r : ℝ => r - (q : ℝ)) :=
                continuous_id.sub continuous_const
              have hcL : Continuous (fun r : ℝ =>
                  ft r (Z (Real.toNNReal r) ω) +
                    fz r (Z (Real.toNNReal r) ω) * μ (Real.toNNReal r) ω +
                    (1 / 2) * fzz r (Z (Real.toNNReal r) ω) *
                      (σ (Real.toNNReal r) ω) ^ 2) :=
                ((((continuous_const.mul hcr).mul (hc0.comp hcZ)).add
                  (((hcr.pow 2).mul (hc1.comp hcZ)).mul
                    (hcμ.comp continuous_real_toNNReal))).add
                  ((continuous_const.mul ((hcr.pow 2).mul (hc2.comp hcZ))).mul
                    ((hcσ.comp continuous_real_toNNReal).pow 2)))
              have hm1 := intervalIntegral.integral_mono_on hqτ
                (hcL.intervalIntegrable (μ := volume) _ _) intervalIntegrable_const fun r hr => by
                  have hnn : 0 ≤ r := le_trans (NNReal.coe_nonneg q) hr.1
                  set r' := Real.toNNReal r
                  have hqr' : q ≤ r' := by
                    rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hnn]; exact hr.1
                  have hr'τ : r' ≤ τ ω := by rw [Real.toNNReal_le_iff_le_coe]; exact hr.2
                  have hr't : r' ≤ t := hr'τ.trans (pairExit_mem_Icc X Y hqt.le M ω).2
                  obtain ⟨hxM, _⟩ := pairExit_bound_before hcX hcY hqt.le M hqr' hr'τ hpos
                  set z := Z r' ω
                  have hz : 0 ≤ z := sub_nonneg.mpr (hw hxy r' ⟨hqr', hr't⟩)
                  set s := r - (q : ℝ)
                  have hs0 : 0 ≤ s := sub_nonneg.mpr hr.1
                  have hsT : s ≤ T := sub_le_sub_right (hr.2.trans hτt) (q : ℝ)
                  obtain ⟨e0, e1, e2⟩ := hge0 z hz
                  simp only [ft, fz, fzz, e0, e1, e2]
                  have hμ_lb : 2 * η - (KPlus : ℝ) * z ≤ μ r' ω := by
                    have hsplit : μ r' ω = (bPlus (r', X r' ω) - bMinus (r', X r' ω)) +
                        (bPlus (r', Y r' ω) - bPlus (r', X r' ω)) := by dsimp only [μ]; ring
                    have hgp : 2 * η ≤ bPlus (r', X r' ω) - bMinus (r', X r' ω) :=
                      hgap r' ⟨hqr', hr't⟩ (X r' ω) (abs_le.mp hxM)
                    have hlip : |bPlus (r', Y r' ω) - bPlus (r', X r' ω)| ≤ (KPlus : ℝ) * z := by
                      have h := hbP.dist_le_mul (r', Y r' ω) (r', X r' ω)
                      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _),
                        Real.dist_eq] at h
                      rwa [show Y r' ω - X r' ω = z from rfl, abs_of_nonneg hz] at h
                    linarith [(abs_le.mp hlip).1]
                  have hσ2_ub : (σ r' ω) ^ 2 ≤ (Ka : ℝ) ^ 2 * z ^ 2 := by
                    have hlip : |σ r' ω| ≤ (Ka : ℝ) * z := by
                      have h := ha.dist_le_mul (r', Y r' ω) (r', X r' ω)
                      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _),
                        Real.dist_eq] at h
                      rwa [show Y r' ω - X r' ω = z from rfl, abs_of_nonneg hz] at h
                    calc (σ r' ω) ^ 2 = |σ r' ω| ^ 2 := (sq_abs _).symm
                      _ ≤ ((Ka : ℝ) * z) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlip 2
                      _ = (Ka : ℝ) ^ 2 * z ^ 2 := by ring
                  exact invBar_pointwise_gen_bound hs0 hsT hT hz hε hη hK
                    (by dsimp only [K]; linarith) rfl hμ_lb hσ2_ub
              rw [intervalIntegral.integral_const, smul_eq_mul] at hm1
              exact hm1.trans (by
                have hlen : (τ ω : ℝ) - (q : ℝ) ≤ T := sub_le_sub_right hτt (q : ℝ)
                exact (mul_le_mul_of_nonneg_right hlen hCM.le).trans_eq (mul_comm T CM))
          · rw [Set.indicator_of_notMem hωB]; positivity)
        simpa using hle
      rw [hito] at hlb
      have hcomb : T ^ 2 * ε⁻¹ * (P Em).toReal ≤ CM * T := hlb.trans hub
      have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ ε / T ^ 2)
      have hl : (ε / T ^ 2) * (T ^ 2 * ε⁻¹ * (P Em).toReal) = (P Em).toReal := by
        have h1 : T ≠ 0 := hT.ne'; have h2 : ε ≠ 0 := hε.ne'; field_simp
      have hr : (ε / T ^ 2) * (CM * T) = (CM / T) * ε := by
        have h1 : T ≠ 0 := hT.ne'; field_simp
      rwa [hl, hr] at hmul
    have htr0 : (P Em).toReal = 0 := by
      refine le_antisymm ?_ ENNReal.toReal_nonneg
      by_contra hpos
      have hp : 0 < (P Em).toReal := lt_of_not_ge hpos
      have hCT : 0 < CM / T := div_pos hCM hT
      have := htr_le ((P Em).toReal / (2 * (CM / T))) (by positivity)
      have heq : (CM / T) * ((P Em).toReal / (2 * (CM / T))) = (P Em).toReal / 2 := by field_simp
      linarith
    exact ((ENNReal.toReal_eq_zero_iff (P Em)).mp htr0).resolve_right (measure_ne_top P Em)
  -- Union over m : ℕ + weak comparison
  let Nbad : Set Ω := {ω | ¬ ((Continuous fun r => X r ω) ∧ (Continuous fun r => Y r ω) ∧
    (X q ω ≤ Y q ω → ∀ u ∈ Set.Icc q t, X u ω ≤ Y u ω))}
  have hNbad0 : P Nbad = 0 := mem_ae_iff.mp (by
    filter_upwards [hΩ₀, hweak] with ω h1 h2 using ⟨h1.1, h1.2.1, h2⟩)
  have hsub : {ω | X q ω ≤ Y q ω ∧ Y t ω ≤ X t ω} ⊆
      Nbad ∪ ⋃ m : ℕ, ((B ∩ pairAlive X Y q t ((m : ℝ) + 1)) ∩ {ω | Z t ω = 0}) := by
    intro ω ⟨hq_le, ht_le⟩
    by_cases hnb : ω ∈ Nbad
    · exact Or.inl hnb
    · simp only [Nbad, Set.mem_ofPred, not_not] at hnb
      obtain ⟨hcX, hcY, hw⟩ := hnb
      have hzt0 : Z t ω = 0 := by
        have hge := hw hq_le t ⟨hqt.le, le_rfl⟩
        dsimp only [Z]; linarith
      obtain ⟨r1, _, hr1⟩ := isCompact_Icc.exists_isMaxOn ⟨q, le_rfl, hqt.le⟩
        (continuous_abs.comp hcX).continuousOn
      obtain ⟨r2, _, hr2⟩ := isCompact_Icc.exists_isMaxOn ⟨q, le_rfl, hqt.le⟩
        (continuous_abs.comp hcY).continuousOn
      obtain ⟨m, hm⟩ := exists_nat_gt (max |X r1 ω| |Y r2 ω|)
      refine Or.inr (Set.mem_iUnion.mpr ⟨m, ⟨sub_nonneg.mpr hq_le, ?_, ?_⟩, hzt0⟩)
      · exact (mem_openSupBelow_iff hcX hqt.le _).mpr fun r h1 h2 => by
          have hb : |X r ω| ≤ |X r1 ω| := hr1 ⟨h1, h2⟩; linarith [le_max_left |X r1 ω| |Y r2 ω|]
      · exact (mem_openSupBelow_iff hcY hqt.le _).mpr fun r h1 h2 => by
          have hb : |Y r ω| ≤ |Y r2 ω| := hr2 ⟨h1, h2⟩; linarith [le_max_right |X r1 ω| |Y r2 ω|]
  exact measure_mono_null hsub (measure_union_null hNbad0 (measure_iUnion_null hEm_zero))

/-- Pathwise inverse comparison: `P {Y t ≤ X t ∧ ∃ s ≤ t, X s < Y s} = 0` for every `t ≥ 0`. -/
private lemma sde_pathwise_inverse_comparison {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {F : Filtration NNReal mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : NNReal → Ω → ℝ} (hW : IsFiltrationBrownian F P W)
    {bMinus bPlus a : NNReal × ℝ → ℝ} {KMinus KPlus Ka : NNReal}
    (hbM : LipschitzWith KMinus bMinus) (hbP : LipschitzWith KPlus bPlus)
    (ha : LipschitzWith Ka a)
    (hlt : ∀ (r : NNReal) (x : ℝ), bMinus (r, x) < bPlus (r, x))
    {X Y : NNReal → Ω → ℝ}
    (hX : IsSDESolution F P W bMinus a X) (hY : IsSDESolution F P W bPlus a Y)
    (t : NNReal) :
    P {ω | Y t ω ≤ X t ω ∧ ¬ ∀ s : NNReal, s ≤ t → Y s ω ≤ X s ω} = 0 := by
  let Nc : Set Ω := {ω | ¬ ((Continuous fun r => X r ω) ∧ (Continuous fun r => Y r ω))}
  have hNc0 : P Nc = 0 := mem_ae_iff.mp (hX.2.1.and hY.2.1)
  let Eq (c : ℚ) : Set Ω :=
    if 0 ≤ (c : ℝ) ∧ (c : ℝ) < (t : ℝ) then
      {ω | X (Real.toNNReal (c : ℝ)) ω ≤ Y (Real.toNNReal (c : ℝ)) ω ∧ Y t ω ≤ X t ω}
    else ∅
  have hEq0 : ∀ c : ℚ, P (Eq c) = 0 := fun c => by
    dsimp only [Eq]
    split_ifs with hc
    · have hct : Real.toNNReal (c : ℝ) < t := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hc.1]; exact hc.2
      exact sde_strict_comparison hW hbM hbP ha hlt hX hY hct
    · exact measure_empty
  have hsub : {ω | Y t ω ≤ X t ω ∧ ¬ ∀ s : NNReal, s ≤ t → Y s ω ≤ X s ω} ⊆
      Nc ∪ ⋃ c : ℚ, Eq c := by
    intro ω ⟨ht_le, hnot⟩
    by_cases hnc : ω ∈ Nc
    · exact Or.inl hnc
    · simp only [Nc, Set.mem_ofPred, not_not] at hnc
      obtain ⟨hcX, hcY⟩ := hnc
      have hex : ∃ s : NNReal, s ≤ t ∧ X s ω < Y s ω := by
        by_contra hall
        exact hnot fun s hst => le_of_not_gt fun hgt => hall ⟨s, hst, hgt⟩
      obtain ⟨s, hst, hxy⟩ := hex
      have hst_lt : s < t := lt_of_le_of_ne hst fun heq => by subst heq; linarith
      rcases eq_or_lt_of_le (zero_le : (0 : NNReal) ≤ s) with hs0 | hs_pos
      · refine Or.inr (Set.mem_iUnion.mpr ⟨0, ?_⟩)
        have h0t : ((0 : ℚ) : ℝ) < (t : ℝ) := by
          rw [← hs0] at hst_lt; simpa using NNReal.coe_lt_coe.mpr hst_lt
        have h0xy : X 0 ω ≤ Y 0 ω := by rw [hs0]; exact hxy.le
        have h0c : 0 ≤ ((0 : ℚ) : ℝ) ∧ ((0 : ℚ) : ℝ) < (t : ℝ) := ⟨by simp, h0t⟩
        simp only [Eq, if_pos h0c, Rat.cast_zero, Real.toNNReal_zero]
        exact ⟨h0xy, ht_le⟩
      · have hopen : IsOpen ({r : ℝ | X (Real.toNNReal r) ω < Y (Real.toNNReal r) ω} ∩
            Set.Ioo (0 : ℝ) (t : ℝ)) :=
          (isOpen_lt (hcX.comp continuous_real_toNNReal)
            (hcY.comp continuous_real_toNNReal)).inter isOpen_Ioo
        obtain ⟨c, hc_mem⟩ := Rat.denseRange_cast.exists_mem_open hopen
          ⟨(s : ℝ), by simpa [Real.toNNReal_coe] using hxy,
            NNReal.coe_pos.mpr hs_pos, NNReal.coe_lt_coe.mpr hst_lt⟩
        refine Or.inr (Set.mem_iUnion.mpr ⟨c, ?_⟩)
        have hcc : 0 ≤ (c : ℝ) ∧ (c : ℝ) < (t : ℝ) := ⟨hc_mem.2.1.le, hc_mem.2.2⟩
        simp only [Eq, if_pos hcc, Set.mem_ofPred]
        exact ⟨hc_mem.1.le, ht_le⟩
  exact measure_mono_null hsub (measure_union_null hNc0 (measure_iUnion_null hEq0))

/-! ## Section 6: Conditional distribution disintegration on `{X_t = Y_t}` -/

private theorem solution :
    ∀ (Ω : Type u) [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration NNReal mΩ) (W : NNReal → Ω → ℝ),
      IsFiltrationBrownian F P W →
      ∀ (bMinus bPlus a : NNReal × ℝ → ℝ) (KMinus KPlus Ka : NNReal),
        LipschitzWith KMinus bMinus →
        LipschitzWith KPlus bPlus →
        LipschitzWith Ka a →
        (∀ (t : NNReal) (x : ℝ), bMinus (t, x) < bPlus (t, x)) →
        ∀ (X Y : NNReal → Ω → ℝ),
          IsSDESolution F P W bMinus a X →
          IsSDESolution F P W bPlus a Y →
          ∀ t : NNReal,
            ∀ᵐ z ∂Measure.map (X t) (P.restrict {ω | X t ω = Y t ω}),
              condDistrib id (fun ω => (X t ω, Y t ω)) P (z, z)
                {ω | ∀ s : NNReal, s ≤ t → Y s ω ≤ X s ω} = 1 := by
  intro Ω mΩ _ _ P _ F W hW bMinus bPlus a KMinus KPlus Ka hbM hbP ha hlt X Y hX hY t
  have hinv := sde_pathwise_inverse_comparison hW hbM hbP ha hlt hX hY t
  have hXt : Measurable (X t) := adapted_measurable hX.1 t
  have hYt : Measurable (Y t) := adapted_measurable hY.1 t
  let Txy : Ω → ℝ × ℝ := fun ω => (X t ω, Y t ω)
  have hTxy : Measurable Txy := hXt.prodMk hYt
  -- Measurable subset E₀ ⊆ {∀ s ≤ t, Y s ≤ X s} carrying full measure on {X t = Y t}
  obtain ⟨Nc, hNc_sub, hNcm, hNc0⟩ := exists_measurable_superset_of_null
    (mem_ae_iff.mp (hX.2.1.and hY.2.1))
  let Erat : Set Ω := {ω | Y t ω ≤ X t ω} ∩
    ⋂ (c : ℚ) (_ : (c : ℝ) ≤ (t : ℝ)),
      {ω | Y (Real.toNNReal (c : ℝ)) ω ≤ X (Real.toNNReal (c : ℝ)) ω}
  have hErat_m : MeasurableSet Erat :=
    ((isClosed_le continuous_snd continuous_fst).measurableSet.preimage hTxy).inter
      (MeasurableSet.iInter fun c => MeasurableSet.iInter fun _ =>
        measurableSet_le (adapted_measurable hY.1 _) (adapted_measurable hX.1 _))
  let E₀ : Set Ω := Erat \ Nc
  have hE₀m : MeasurableSet E₀ := hErat_m.diff hNcm
  let E : Set Ω := {ω | ∀ s : NNReal, s ≤ t → Y s ω ≤ X s ω}
  have hE₀_sub : E₀ ⊆ E := by
    intro ω ⟨⟨hyt, hrat⟩, hnNc⟩ s hst
    have hc : (Continuous fun r => X r ω) ∧ (Continuous fun r => Y r ω) := by
      by_contra h; exact hnNc (hNc_sub h)
    rcases eq_or_lt_of_le hst with rfl | hlt_t
    · exact hyt
    · by_contra hgt
      have hlt_xy : X s ω < Y s ω := lt_of_not_ge hgt
      rcases eq_or_lt_of_le (zero_le : (0 : NNReal) ≤ s) with hs0 | hs_pos
      · have h0 : Y 0 ω ≤ X 0 ω := by
          simpa using Set.mem_iInter₂.mp hrat (0 : ℚ) (by simp)
        exact not_lt_of_ge (hs0 ▸ h0) hlt_xy
      · have hopen : IsOpen ({r : ℝ | X (Real.toNNReal r) ω < Y (Real.toNNReal r) ω} ∩
            Set.Ioo (0 : ℝ) (t : ℝ)) :=
          (isOpen_lt (hc.1.comp continuous_real_toNNReal)
            (hc.2.comp continuous_real_toNNReal)).inter isOpen_Ioo
        obtain ⟨c, hc_mem⟩ := Rat.denseRange_cast.exists_mem_open hopen
          ⟨(s : ℝ), by simpa [Real.toNNReal_coe] using hlt_xy,
            NNReal.coe_pos.mpr hs_pos, NNReal.coe_lt_coe.mpr hlt_t⟩
        have hle_c : Y (Real.toNNReal (c : ℝ)) ω ≤ X (Real.toNNReal (c : ℝ)) ω :=
          Set.mem_iInter₂.mp hrat c hc_mem.2.2.le
        exact not_lt_of_ge hle_c hc_mem.1
  let diag : Set (ℝ × ℝ) := {p | p.1 = p.2}
  have hdiag_m : MeasurableSet diag := (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hpre_null : P (Txy ⁻¹' diag ∩ id ⁻¹' E₀ᶜ) = 0 := by
    have hsub : Txy ⁻¹' diag ∩ id ⁻¹' E₀ᶜ ⊆
        Nc ∪ {ω | Y t ω ≤ X t ω ∧ ¬ ∀ s : NNReal, s ≤ t → Y s ω ≤ X s ω} := by
      intro ω ⟨heq, hnotE₀⟩
      by_cases hωN : ω ∈ Nc
      · exact Or.inl hωN
      · have heq' : X t ω = Y t ω := heq
        refine Or.inr ⟨heq'.symm.le, fun hall => hnotE₀ ⟨⟨heq'.symm.le, ?_⟩, hωN⟩⟩
        refine Set.mem_iInter₂.mpr fun c hc => hall _ ?_
        rw [Real.toNNReal_le_iff_le_coe]; exact hc
    exact measure_mono_null hsub (measure_union_null hNc0 hinv)
  have hlint0 : ∫⁻ ω in Txy ⁻¹' diag, condDistrib id Txy P (Txy ω) E₀ᶜ ∂P = 0 := by
    rw [setLIntegral_preimage_condDistrib hTxy aemeasurable_id hE₀m.compl hdiag_m, hpre_null]
  have hae_res : ∀ᵐ ω ∂P.restrict (Txy ⁻¹' diag), condDistrib id Txy P (Txy ω) E₀ᶜ = 0 :=
    (lintegral_eq_zero_iff ((Kernel.measurable_coe _ hE₀m.compl).comp hTxy)).mp hlint0
  have hae_diag : ∀ᵐ ω ∂P.restrict {ω | X t ω = Y t ω},
      condDistrib id Txy P (X t ω, X t ω) E₀ᶜ = 0 := by
    filter_upwards [hae_res, ae_restrict_mem (hdiag_m.preimage hTxy)] with ω h0 heq
    have heq' : X t ω = Y t ω := heq
    simpa [Txy, heq'] using h0
  have hmeas_z : MeasurableSet {z : ℝ | condDistrib id Txy P (z, z) E₀ᶜ = 0} :=
    ((Kernel.measurable_coe _ hE₀m.compl).comp (measurable_id.prodMk measurable_id))
      (measurableSet_singleton 0)
  have hae_z : ∀ᵐ z ∂Measure.map (X t) (P.restrict {ω | X t ω = Y t ω}),
      condDistrib id Txy P (z, z) E₀ᶜ = 0 :=
    (ae_map_iff hXt.aemeasurable hmeas_z).mpr hae_diag
  filter_upwards [hae_z] with z hz
  have hE₀_one : condDistrib id Txy P (z, z) E₀ = 1 :=
    (prob_compl_eq_zero_iff hE₀m).mp hz
  exact le_antisymm prob_le_one (hE₀_one ▸ measure_mono hE₀_sub)

end OMA.P_mo_450502

theorem OMA.solution : type_of% @OMA.S_mo_450502.main := OMA.P_mo_450502.solution
