import OMAStatements.S_mo_253068
import Mathlib

namespace P_mo_253068

open MeasureTheory ProbabilityTheory Set Filter
open OMA.S_mo_253068

private noncomputable def γ : Measure ℝ := gaussianReal 0 1

private instance : IsProbabilityMeasure γ := by
  unfold γ
  infer_instance

private lemma one_nnreal_ne_zero : (1 : NNReal) ≠ 0 := one_ne_zero

private lemma pdf_eq (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  rw [gaussianPDFReal_def]
  simp

private lemma pdf_neg (x : ℝ) : gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := by
  rw [pdf_eq, pdf_eq, neg_sq]

private noncomputable def gTail (s : ℝ) : ℝ :=
  2 * ∫ x in Set.Ioi s, gaussianPDFReal 0 1 x

private lemma γ_real_eq_integral (s : Set ℝ) :
    γ.real s = ∫ x in s, gaussianPDFReal 0 1 x := by
  unfold γ Measure.real
  rw [gaussianReal_apply_eq_integral 0 one_nnreal_ne_zero s, ENNReal.toReal_ofReal]
  exact integral_nonneg fun x => gaussianPDFReal_nonneg 0 1 x

private lemma γ_real_sq_gt (s : ℝ) (hs : 0 ≤ s) :
    γ.real {t : ℝ | s ^ 2 < t ^ 2} = gTail s := by
  have hset : {t : ℝ | s ^ 2 < t ^ 2} = Set.Iio (-s) ∪ Set.Ioi s := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    constructor
    · intro h
      have habs : s < |t| := by
        rw [← sq_abs t] at h
        nlinarith [abs_nonneg t]
      rcases lt_or_ge t 0 with ht | ht
      · left
        rw [abs_of_neg ht] at habs
        linarith
      · right
        rw [abs_of_nonneg ht] at habs
        exact habs
    · rintro (h | h) <;> nlinarith
  have hdisj : Disjoint (Set.Iio (-s)) (Set.Ioi s) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    simp only [Set.mem_Iio, Set.mem_Ioi] at ht1 ht2
    linarith
  rw [γ_real_eq_integral, hset,
    setIntegral_union hdisj measurableSet_Ioi
      (integrable_gaussianPDFReal 0 1).integrableOn
      (integrable_gaussianPDFReal 0 1).integrableOn]
  have hneg : ∫ x in Set.Iio (-s), gaussianPDFReal 0 1 x =
      ∫ x in Set.Ioi s, gaussianPDFReal 0 1 x := by
    rw [Measure.restrict_congr_set Iio_ae_eq_Iic,
      ← integral_comp_neg_Ioi s (gaussianPDFReal 0 1)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => pdf_neg x
  rw [hneg, gTail]
  ring

private lemma gTail_continuous : Continuous gTail := by
  rw [Metric.continuous_iff]
  intro s ε hε
  refine ⟨ε / 2, by linarith, fun t hst => ?_⟩
  rw [Real.dist_eq] at hst ⊢
  have hbound : ∀ a b : ℝ, a ≤ b → |gTail a - gTail b| ≤ 2 * (b - a) := by
    intro a b hab
    have hsplit : Set.Ioi a = Set.Ioc a b ∪ Set.Ioi b := (Set.Ioc_union_Ioi_eq_Ioi hab).symm
    have hdisj : Disjoint (Set.Ioc a b) (Set.Ioi b) := Set.Ioc_disjoint_Ioi_same
    have hsub : gTail a - gTail b = 2 * ∫ x in Set.Ioc a b, gaussianPDFReal 0 1 x := by
      unfold gTail
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
        (integrable_gaussianPDFReal 0 1).integrableOn
        (integrable_gaussianPDFReal 0 1).integrableOn]
      ring
    rw [hsub, abs_of_nonneg (mul_nonneg (by norm_num)
      (setIntegral_nonneg measurableSet_Ioc fun x _ => gaussianPDFReal_nonneg 0 1 x))]
    have hle1 : ∀ x : ℝ, gaussianPDFReal 0 1 x ≤ 1 := by
      intro x
      rw [pdf_eq]
      have hpi : 1 ≤ Real.sqrt (2 * Real.pi) := by
        rw [Real.one_le_sqrt]
        linarith [Real.pi_gt_three]
      have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ hpi
      have hexp : Real.exp (-x ^ 2 / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
      nlinarith [Real.exp_pos (-x ^ 2 / 2)]
    have hint : ∫ x in Set.Ioc a b, gaussianPDFReal 0 1 x ≤ ∫ _x in Set.Ioc a b, (1 : ℝ) := by
      refine setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
        (integrableOn_const (by simp)) measurableSet_Ioc fun x _ => hle1 x
    have hconst : ∫ _x in Set.Ioc a b, (1 : ℝ) = b - a := by
      simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    linarith
  rcases le_total t s with hts | hst'
  · have := hbound t s hts
    rw [abs_of_nonpos (sub_nonpos.mpr hts)] at hst
    linarith
  · rw [abs_sub_comm]
    have := hbound s t hst'
    rw [abs_of_nonneg (sub_nonneg.mpr hst')] at hst
    linarith

private lemma integral_Ioi_mul_exp (s : ℝ) :
    ∫ x in Set.Ioi s, x * Real.exp (-x ^ 2 / 2) = Real.exp (-s ^ 2 / 2) := by
  have hderiv : ∀ x ∈ Set.Ici s,
      HasDerivAt (fun t : ℝ => -Real.exp (-t ^ 2 / 2)) (x * Real.exp (-x ^ 2 / 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      exact (hsq.neg.div_const 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2 / 2)) (Real.exp (-x ^ 2 / 2) * (-x)) x :=
      h1.exp
    exact h2.neg.congr_deriv (by ring)
  have htend : Tendsto (fun t : ℝ => -Real.exp (-t ^ 2 / 2)) atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ => -t ^ 2 / 2) atTop atBot := by
      have hsq : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num)
      have hdiv : Tendsto (fun t : ℝ => t ^ 2 / 2) atTop atTop :=
        hsq.atTop_div_const (by norm_num)
      exact (tendsto_neg_atTop_atBot.comp hdiv).congr fun t => by simp [Function.comp, neg_div]
    simpa using (Real.tendsto_exp_atBot.comp h1).neg
  have hint : IntegrableOn (fun x : ℝ => x * Real.exp (-x ^ 2 / 2)) (Set.Ioi s) volume := by
    have hdom : IntegrableOn (fun x : ℝ => Real.exp (-x ^ 2 / 4)) (Set.Ioi s) volume := by
      have hg : Integrable (fun x : ℝ => Real.exp (-(1 / 4 : ℝ) * x ^ 2)) volume :=
        integrable_exp_neg_mul_sq (by norm_num)
      refine hg.integrableOn.congr_fun (fun x _ => ?_) measurableSet_Ioi
      congr 1; ring
    refine hdom.mono' (by fun_prop) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun x _ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |x| ≤ Real.exp (x ^ 2 / 4) := by
      have hle : |x| ≤ 1 + x ^ 2 / 4 := by nlinarith [sq_nonneg (|x| - 2), sq_abs x]
      exact hle.trans (by linarith [Real.add_one_le_exp (x ^ 2 / 4)])
    calc |x| * Real.exp (-x ^ 2 / 2)
        ≤ Real.exp (x ^ 2 / 4) * Real.exp (-x ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-x ^ 2 / 4) := by rw [← Real.exp_add]; congr 1; ring
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  linarith

private lemma gTail_upper {s : ℝ} (hs : 0 < s) :
    gTail s ≤ 2 * (Real.sqrt (2 * Real.pi))⁻¹ * (s⁻¹ * Real.exp (-s ^ 2 / 2)) := by
  unfold gTail
  have hle : ∫ x in Set.Ioi s, gaussianPDFReal 0 1 x ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * (s⁻¹ * Real.exp (-s ^ 2 / 2)) := by
    have h1 : ∫ x in Set.Ioi s, gaussianPDFReal 0 1 x =
        (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x in Set.Ioi s, Real.exp (-x ^ 2 / 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => pdf_eq x
    rw [h1]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    rw [← integral_Ioi_mul_exp s, ← integral_const_mul]
    have hint1 : IntegrableOn (fun x : ℝ => Real.exp (-x ^ 2 / 2)) (Set.Ioi s) volume := by
      have hg : Integrable (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
        integrable_exp_neg_mul_sq (by norm_num)
      exact hg.integrableOn.congr_fun (fun x _ => by congr 1; ring) measurableSet_Ioi
    have hint2 : IntegrableOn (fun x : ℝ => s⁻¹ * (x * Real.exp (-x ^ 2 / 2))) (Set.Ioi s) volume := by
      have hdom : IntegrableOn (fun x : ℝ => Real.exp (-x ^ 2 / 4)) (Set.Ioi s) volume := by
        have hg : Integrable (fun x : ℝ => Real.exp (-(1 / 4 : ℝ) * x ^ 2)) volume :=
          integrable_exp_neg_mul_sq (by norm_num)
        exact hg.integrableOn.congr_fun (fun x _ => by congr 1; ring) measurableSet_Ioi
      refine (hdom.mono' (by fun_prop) ?_).const_mul s⁻¹
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun x _ => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : |x| ≤ Real.exp (x ^ 2 / 4) := by
        have hle : |x| ≤ 1 + x ^ 2 / 4 := by nlinarith [sq_nonneg (|x| - 2), sq_abs x]
        exact hle.trans (by linarith [Real.add_one_le_exp (x ^ 2 / 4)])
      calc |x| * Real.exp (-x ^ 2 / 2)
          ≤ Real.exp (x ^ 2 / 4) * Real.exp (-x ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
        _ = Real.exp (-x ^ 2 / 4) := by rw [← Real.exp_add]; congr 1; ring
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ioi fun x hx => ?_
    have hxs : 1 ≤ s⁻¹ * x := by
      rw [inv_mul_eq_div, one_le_div hs]
      exact le_of_lt hx
    calc Real.exp (-x ^ 2 / 2) = 1 * Real.exp (-x ^ 2 / 2) := (one_mul _).symm
      _ ≤ (s⁻¹ * x) * Real.exp (-x ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hxs (le_of_lt (Real.exp_pos _))
      _ = s⁻¹ * (x * Real.exp (-x ^ 2 / 2)) := mul_assoc _ _ _
  linarith

private lemma gTail_lower {s : ℝ} (hs : 1 ≤ s) :
    2 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-3 / 2) * (s⁻¹ * Real.exp (-s ^ 2 / 2)) ≤
      gTail s := by
  have hspos : 0 < s := by linarith
  unfold gTail
  have hsub : Set.Ioc s (s + s⁻¹) ⊆ Set.Ioi s := fun _ hx => hx.1
  have h1 : ∫ x in Set.Ioc s (s + s⁻¹), gaussianPDFReal 0 1 x ≤
      ∫ x in Set.Ioi s, gaussianPDFReal 0 1 x :=
    setIntegral_mono_set (integrable_gaussianPDFReal 0 1).integrableOn
      (Eventually.of_forall fun x => gaussianPDFReal_nonneg 0 1 x) hsub.eventuallyLE
  have h2 : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-3 / 2) * (s⁻¹ * Real.exp (-s ^ 2 / 2)) ≤
      ∫ x in Set.Ioc s (s + s⁻¹), gaussianPDFReal 0 1 x := by
    have hconst : ∫ _x in Set.Ioc s (s + s⁻¹),
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-3 / 2) * Real.exp (-s ^ 2 / 2)) =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-3 / 2) * (s⁻¹ * Real.exp (-s ^ 2 / 2)) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc]
      have hdiff : s + s⁻¹ - s = s⁻¹ := by ring
      rw [hdiff, ENNReal.toReal_ofReal (inv_nonneg.mpr (le_of_lt hspos))]
      ring
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (by simp))
      (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioc fun x hx => ?_
    rw [pdf_eq, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hinv_le1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
    have hxpos : 0 < x := lt_trans hspos hx.1
    have hxsq : x ^ 2 ≤ (s + s⁻¹) ^ 2 := by nlinarith [hx.2]
    have hsinv : s * s⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hspos)
    have hexpand : (s + s⁻¹) ^ 2 = s ^ 2 + 2 + (s⁻¹) ^ 2 := by
      have : (s + s⁻¹) ^ 2 = s ^ 2 + 2 * (s * s⁻¹) + (s⁻¹) ^ 2 := by ring
      rw [this, hsinv]; ring
    have hsqinv : (s⁻¹) ^ 2 ≤ 1 := by nlinarith [inv_nonneg.mpr (le_of_lt hspos)]
    linarith
  linarith

private lemma gTail_sqrt_two_log_lt {n : ℕ} (hn : 3 ≤ n) :
    gTail (Real.sqrt (2 * Real.log (n : ℝ))) < 1 / (n : ℝ) := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog1 : 1 < Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hn3)
  set s : ℝ := Real.sqrt (2 * Real.log (n : ℝ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 2 * Real.log (n : ℝ) := Real.sq_sqrt (by linarith)
  have hup := gTail_upper hs_pos
  have hexp : Real.exp (-s ^ 2 / 2) = 1 / (n : ℝ) := by
    rw [hs_sq]
    have : -(2 * Real.log (n : ℝ)) / 2 = -Real.log (n : ℝ) := by ring
    rw [this, Real.exp_neg, Real.exp_log hn0, one_div]
  rw [hexp] at hup
  have hcoeff : 2 * (Real.sqrt (2 * Real.pi))⁻¹ * s⁻¹ < 1 := by
    have hprod : 2 < Real.sqrt (2 * Real.pi) * s := by
      have hsq : (2 : ℝ) ^ 2 < (Real.sqrt (2 * Real.pi) * s) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), hs_sq]
        nlinarith [Real.pi_gt_three]
      have hnn : 0 ≤ Real.sqrt (2 * Real.pi) * s :=
        mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hs_pos)
      nlinarith
    have hden : 0 < Real.sqrt (2 * Real.pi) * s := mul_pos (Real.sqrt_pos.mpr (by positivity)) hs_pos
    calc 2 * (Real.sqrt (2 * Real.pi))⁻¹ * s⁻¹
        = 2 / (Real.sqrt (2 * Real.pi) * s) := by ring
      _ < 1 := (div_lt_one hden).mpr hprod
  have h1n : 0 < 1 / (n : ℝ) := one_div_pos.mpr hn0
  calc gTail s ≤ (2 * (Real.sqrt (2 * Real.pi))⁻¹ * s⁻¹) * (1 / (n : ℝ)) := by linarith
    _ < 1 * (1 / (n : ℝ)) := mul_lt_mul_of_pos_right hcoeff h1n
    _ = 1 / (n : ℝ) := one_mul _

private lemma one_sub_inv_pow_ge (n : ℕ) (hn : 2 ≤ n) :
    Real.exp (-1) ≤ (1 - 1 / (n : ℝ)) ^ (n - 1) := by
  have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have : 1 ≤ n - 1 := by omega
    exact_mod_cast this
  have hn_eq : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
    have : n = (n - 1) + 1 := by omega
    exact_mod_cast this
  have h1 : 1 - 1 / (n : ℝ) = (1 + 1 / ((n - 1 : ℕ) : ℝ))⁻¹ := by
    rw [hn_eq]
    field_simp [ne_of_gt hm_pos, show ((n - 1 : ℕ) : ℝ) + 1 ≠ 0 by linarith]
    ring
  rw [h1, inv_pow, Real.exp_neg]
  apply inv_anti₀ (by positivity)
  have hstep : 1 + 1 / ((n - 1 : ℕ) : ℝ) ≤ Real.exp (1 / ((n - 1 : ℕ) : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / ((n - 1 : ℕ) : ℝ))]
  calc (1 + 1 / ((n - 1 : ℕ) : ℝ)) ^ (n - 1)
      ≤ (Real.exp (1 / ((n - 1 : ℕ) : ℝ))) ^ (n - 1) :=
        pow_le_pow_left₀ (by positivity) hstep _
    _ = Real.exp (((n - 1 : ℕ) : ℝ) * (1 / ((n - 1 : ℕ) : ℝ))) := by
        rw [← Real.exp_nat_mul]
    _ = Real.exp 1 := by
        rw [mul_one_div_cancel (ne_of_gt hm_pos)]

private lemma largest_ge {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    (x i) ^ 2 ≤ largest x := by
  unfold largest
  have hmem : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
  have hge : ∀ (s : Finset (Fin n)) (b : ℝ), i ∈ s → (x i) ^ 2 ≤ s.fold max b (fun j => (x j) ^ 2) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => intro _ hi; simp at hi
    | insert a s ha ih =>
      intro b hi
      rw [Finset.fold_insert ha]
      simp only [Finset.mem_insert] at hi
      rcases hi with rfl | hi
      · exact le_max_left _ _
      · exact (ih b hi).trans (le_max_right _ _)
  exact hge Finset.univ 0 hmem

private lemma secondLargest_le {n : ℕ} (x : Fin n → ℝ) {L : ℝ} (hL : 0 ≤ L) (i : Fin n)
    (hother : ∀ j : Fin n, j ≠ i → (x j) ^ 2 ≤ L) :
    secondLargest x ≤ L := by
  unfold secondLargest
  have hle : ∀ (s : Finset (Fin n × Fin n)),
      (∀ ij ∈ s, ij.1 < ij.2) →
      s.fold max 0 (fun ij => min ((x ij.1) ^ 2) ((x ij.2) ^ 2)) ≤ L := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => intro _; simpa using hL
    | insert p s hp ih =>
      intro hlt
      rw [Finset.fold_insert hp]
      apply max_le
      · have hp_lt : p.1 < p.2 := hlt p (Finset.mem_insert_self _ _)
        by_cases h1 : p.1 = i
        · have h2 : p.2 ≠ i := by intro h2; rw [h1, h2] at hp_lt; exact lt_irrefl _ hp_lt
          exact (min_le_right _ _).trans (hother p.2 h2)
        · exact (min_le_left _ _).trans (hother p.1 h1)
      · exact ih fun ij hij => hlt ij (Finset.mem_insert_of_mem hij)
  exact hle _ fun ij hij => (Finset.mem_filter.mp hij).2

private lemma comparisonProbability_le_of_LU {a b : ℝ} (ha : 0 < a) {n : ℕ} (hn : 2 ≤ n)
    {L U : ℝ} (hL : 0 < L) (hLU : L < U) (hgap : b < Real.log (n : ℝ) * (U / L - 1)) :
    comparisonProbability a b n ≤
      1 - (n : ℝ) * γ.real {t : ℝ | U < t ^ 2} * (1 - γ.real {t : ℝ | L < t ^ 2}) ^ (n - 1) := by
  let P : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => γ)
  haveI : IsProbabilityMeasure P := by
    dsimp [P]; infer_instance
  let G : Set (Fin n → ℝ) :=
    {x | a ≤ Real.log (n : ℝ) * (largest x / secondLargest x - 1) ∧
      Real.log (n : ℝ) * (largest x / secondLargest x - 1) ≤ b}
  let A : Set ℝ := {t : ℝ | U < t ^ 2}
  let B : Set ℝ := {t : ℝ | t ^ 2 ≤ L}
  have hAm : MeasurableSet A := measurableSet_lt measurable_const (measurable_id.pow_const 2)
  have hBm : MeasurableSet B := measurableSet_le (measurable_id.pow_const 2) measurable_const
  let E : Fin n → Set (Fin n → ℝ) := fun i =>
    Set.univ.pi (fun j => if j = i then A else B)
  have hEm : ∀ i : Fin n, MeasurableSet (E i) := fun i =>
    MeasurableSet.univ_pi fun j => by split_ifs <;> assumption
  have hEdisj : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    have h1 : U < (x i) ^ 2 := by
      have := hxi i (Set.mem_univ i)
      simpa [A] using this
    have h2 : (x i) ^ 2 ≤ L := by
      have := hxj i (Set.mem_univ i)
      simpa [hij, B] using this
    linarith
  have hEG : ∀ i : Fin n, Disjoint (E i) G := by
    intro i
    rw [Set.disjoint_left]
    intro x hxi hxG
    have hxi_hi : U < (x i) ^ 2 := by
      have := hxi i (Set.mem_univ i)
      simpa [A] using this
    have hxi_lo : ∀ j : Fin n, j ≠ i → (x j) ^ 2 ≤ L := by
      intro j hji
      have := hxi j (Set.mem_univ j)
      simpa [hji, B] using this
    have hlog_pos : 0 < Real.log (n : ℝ) := by
      apply Real.log_pos
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hM1 : U < largest x := lt_of_lt_of_le hxi_hi (largest_ge x i)
    have hM2 : secondLargest x ≤ L := secondLargest_le x (le_of_lt hL) i hxi_lo
    by_cases hM2_zero : secondLargest x ≤ 0
    · have hM2_nn : 0 ≤ secondLargest x := by
        unfold secondLargest
        have hge0 : ∀ (s : Finset (Fin n × Fin n)),
            0 ≤ s.fold max 0 (fun ij => min ((x ij.1) ^ 2) ((x ij.2) ^ 2)) := by
          intro s
          classical
          induction s using Finset.induction with
          | empty => simp
          | insert p s hp ih =>
            rw [Finset.fold_insert hp]
            exact le_trans ih (le_max_right _ _)
        exact hge0 _
      have h0 : secondLargest x = 0 := le_antisymm hM2_zero hM2_nn
      have ha_le := hxG.1
      rw [h0, div_zero] at ha_le
      nlinarith
    · push Not at hM2_zero
      have hdiv : U / L < largest x / secondLargest x := by
        calc U / L < largest x / L := div_lt_div_of_pos_right hM1 hL
          _ ≤ largest x / secondLargest x :=
            div_le_div_of_nonneg_left (by linarith) hM2_zero hM2
      have hgt : b < Real.log (n : ℝ) * (largest x / secondLargest x - 1) := by
        have : Real.log (n : ℝ) * (U / L - 1) <
            Real.log (n : ℝ) * (largest x / secondLargest x - 1) :=
          mul_lt_mul_of_pos_left (by linarith) hlog_pos
        linarith
      linarith [hxG.2]
  have hU_disj : Disjoint (⋃ i : Fin n, E i) G := Set.disjoint_iUnion_left.mpr hEG
  have hU_meas : MeasurableSet (⋃ i : Fin n, E i) := MeasurableSet.iUnion hEm
  have hG_sub : G ⊆ (⋃ i : Fin n, E i)ᶜ := by
    intro x hxG hxU
    exact Set.disjoint_left.mp hU_disj hxU hxG
  have hG_le : P.real G ≤ 1 - P.real (⋃ i : Fin n, E i) := by
    have h1 : P.real G ≤ P.real (⋃ i : Fin n, E i)ᶜ :=
      measureReal_mono hG_sub
    have h2 : P.real (⋃ i : Fin n, E i)ᶜ = 1 - P.real (⋃ i : Fin n, E i) :=
      probReal_compl_eq_one_sub hU_meas
    linarith
  have hU_eq : P.real (⋃ i : Fin n, E i) =
      (n : ℝ) * γ.real {t : ℝ | U < t ^ 2} * (1 - γ.real {t : ℝ | L < t ^ 2}) ^ (n - 1) := by
    have h1 : P (⋃ i : Fin n, E i) = ∑ i : Fin n, P (E i) := by
      rw [measure_iUnion hEdisj hEm, tsum_fintype]
    have h2 : P.real (⋃ i : Fin n, E i) = ∑ i : Fin n, P.real (E i) := by
      unfold Measure.real
      rw [h1, ENNReal.toReal_sum (fun i _ => measure_ne_top P (E i))]
    rw [h2]
    have hterm : ∀ i : Fin n,
        P.real (E i) = γ.real A * (γ.real B) ^ (n - 1) := by
      intro i
      unfold Measure.real
      have hpi : P (E i) = ∏ j : Fin n, γ (if j = i then A else B) :=
        Measure.pi_pi _ _
      rw [hpi, ENNReal.toReal_prod]
      have hprod : ∏ j : Fin n, (γ (if j = i then A else B)).toReal =
          (γ A).toReal * ∏ j ∈ Finset.univ.erase i, (γ B).toReal := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [ite_true]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [if_neg (Finset.ne_of_mem_erase hj)]
      rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
    have hB_eq : γ.real B = 1 - γ.real {t : ℝ | L < t ^ 2} := by
      have hcompl : B = ({t : ℝ | L < t ^ 2})ᶜ := by
        ext t
        simp [B, not_lt]
      have hLm : MeasurableSet {t : ℝ | L < t ^ 2} :=
        measurableSet_lt measurable_const (measurable_id.pow_const 2)
      rw [hcompl, probReal_compl_eq_one_sub hLm]
    simp_rw [hterm, hB_eq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  change P.real G ≤ _
  linarith

end P_mo_253068

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253068.main) := by
  rintro ⟨a, b, ha, hab, htend⟩
  set Δ : ℝ := 2 * (b + 1)
  have hΔ : 0 < Δ := by linarith
  set c : ℝ := Real.exp (-(Δ + 5) / 2) / Real.sqrt (1 + Δ)
  have hc : 0 < c := div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by linarith))
  have hg1_pos : 0 < P_mo_253068.gTail 1 := by
    have hlow := P_mo_253068.gTail_lower (s := 1) le_rfl
    have hpos : 0 < 2 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-3 / 2) *
        ((1 : ℝ)⁻¹ * Real.exp (-1 ^ 2 / 2)) := by positivity
    linarith
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / P_mo_253068.gTail 1)
  set N₀ : ℕ := max 3 N₁
  have hbound : ∀ n ≥ N₀, OMA.S_mo_253068.comparisonProbability a b n ≤ 1 - c := by
    intro n hn
    have hn3 : 3 ≤ n := le_trans (le_max_left 3 N₁) hn
    have hn2 : 2 ≤ n := by omega
    have hnN1 : N₁ ≤ n := le_trans (le_max_right 3 N₁) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h1n_lt_g1 : 1 / (n : ℝ) < P_mo_253068.gTail 1 := by
      have hN1_lt : 1 / P_mo_253068.gTail 1 < (n : ℝ) :=
        lt_of_lt_of_le hN₁ (by exact_mod_cast hnN1)
      rw [div_lt_iff₀ hn_pos]
      rw [div_lt_iff₀ hg1_pos] at hN1_lt
      linarith
    have hlog1 : 1 < Real.log (n : ℝ) := by
      rw [← Real.log_exp 1]
      have hn3' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hn3')
    set s_hi : ℝ := Real.sqrt (2 * Real.log (n : ℝ))
    have h1_le_shi : 1 ≤ s_hi := by
      rw [Real.one_le_sqrt]
      linarith
    have hshi_lt : P_mo_253068.gTail s_hi < 1 / (n : ℝ) :=
      P_mo_253068.gTail_sqrt_two_log_lt hn3
    have hivt : 1 / (n : ℝ) ∈ P_mo_253068.gTail '' Set.Icc 1 s_hi :=
      intermediate_value_Icc' h1_le_shi P_mo_253068.gTail_continuous.continuousOn
        ⟨le_of_lt hshi_lt, le_of_lt h1n_lt_g1⟩
    rcases hivt with ⟨s, hs_mem, hs_eq⟩
    have hs1 : 1 ≤ s := hs_mem.1
    have hs_pos : 0 < s := by linarith
    have hs_le : s ≤ s_hi := hs_mem.2
    set L : ℝ := s ^ 2
    have hL1 : 1 ≤ L := by nlinarith
    have hL_pos : 0 < L := by linarith
    have hL_le : L ≤ 2 * Real.log (n : ℝ) := by
      have hsq : s ^ 2 ≤ s_hi ^ 2 := by nlinarith
      rwa [Real.sq_sqrt (by linarith)] at hsq
    set U : ℝ := L + Δ
    have hLU : L < U := by linarith
    have hgap : b < Real.log (n : ℝ) * (U / L - 1) := by
      have hratio : U / L - 1 = Δ / L := by
        dsimp [U]
        field_simp [ne_of_gt hL_pos]
        ring
      rw [hratio]
      have h1 : Δ / (2 * Real.log (n : ℝ)) ≤ Δ / L :=
        div_le_div_of_nonneg_left (le_of_lt hΔ) hL_pos hL_le
      have h2 : Real.log (n : ℝ) * (Δ / (2 * Real.log (n : ℝ))) ≤
          Real.log (n : ℝ) * (Δ / L) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have h3 : Real.log (n : ℝ) * (Δ / (2 * Real.log (n : ℝ))) = b + 1 := by
        dsimp [Δ]
        field_simp [show Real.log (n : ℝ) ≠ 0 by linarith]
      linarith
    have hcomp := P_mo_253068.comparisonProbability_le_of_LU ha hn2 hL_pos hLU hgap
    set s₂ : ℝ := Real.sqrt U
    have hs₂_sq : s₂ ^ 2 = U := Real.sq_sqrt (by linarith)
    have hs₂_ge1 : 1 ≤ s₂ := by
      rw [Real.one_le_sqrt]
      linarith
    have hγL : P_mo_253068.γ.real {t : ℝ | L < t ^ 2} = 1 / (n : ℝ) := by
      rw [P_mo_253068.γ_real_sq_gt s (le_of_lt hs_pos), hs_eq]
    have hγU : P_mo_253068.γ.real {t : ℝ | U < t ^ 2} = P_mo_253068.gTail s₂ := by
      have hU_eq : U = s₂ ^ 2 := hs₂_sq.symm
      rw [hU_eq, P_mo_253068.γ_real_sq_gt s₂ (by linarith)]
    have hratio_tail : Real.exp (-(Δ + 3) / 2) / Real.sqrt (1 + Δ) * (1 / (n : ℝ)) ≤
        P_mo_253068.gTail s₂ := by
      have hup := P_mo_253068.gTail_upper hs_pos
      have hlo := P_mo_253068.gTail_lower hs₂_ge1
      rw [hs_eq] at hup
      have hs₂_le : s₂ ≤ s * Real.sqrt (1 + Δ) := by
        have hsq : s₂ ^ 2 ≤ (s * Real.sqrt (1 + Δ)) ^ 2 := by
          rw [hs₂_sq, mul_pow, Real.sq_sqrt (by linarith)]
          dsimp [U, L]
          nlinarith [hL1, hΔ]
        have hnn : 0 ≤ s * Real.sqrt (1 + Δ) :=
          mul_nonneg (le_of_lt hs_pos) (Real.sqrt_nonneg _)
        nlinarith
      have hinv_ge : (s * Real.sqrt (1 + Δ))⁻¹ ≤ s₂⁻¹ :=
        inv_anti₀ (by linarith) hs₂_le
      have hexp_eq : Real.exp (-s₂ ^ 2 / 2) = Real.exp (-Δ / 2) * Real.exp (-s ^ 2 / 2) := by
        rw [hs₂_sq, ← Real.exp_add]
        congr 1
        dsimp [U, L]
        ring
      have hC_nn : 0 ≤ 2 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-3 / 2) := by positivity
      have hstep1 :
          2 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-3 / 2) *
            ((s * Real.sqrt (1 + Δ))⁻¹ * (Real.exp (-Δ / 2) * Real.exp (-s ^ 2 / 2))) ≤
          P_mo_253068.gTail s₂ := by
        calc 2 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-3 / 2) *
              ((s * Real.sqrt (1 + Δ))⁻¹ * (Real.exp (-Δ / 2) * Real.exp (-s ^ 2 / 2)))
            ≤ 2 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-3 / 2) *
              (s₂⁻¹ * (Real.exp (-Δ / 2) * Real.exp (-s ^ 2 / 2))) := by
              gcongr
          _ = 2 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-3 / 2) *
              (s₂⁻¹ * Real.exp (-s₂ ^ 2 / 2)) := by rw [hexp_eq]
          _ ≤ P_mo_253068.gTail s₂ := hlo
      have hrearr :
          2 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-3 / 2) *
            ((s * Real.sqrt (1 + Δ))⁻¹ * (Real.exp (-Δ / 2) * Real.exp (-s ^ 2 / 2))) =
          (Real.exp (-(Δ + 3) / 2) / Real.sqrt (1 + Δ)) *
            (2 * (Real.sqrt (2 * Real.pi))⁻¹ * (s⁻¹ * Real.exp (-s ^ 2 / 2))) := by
        have hexp_comb : Real.exp (-3 / 2) * Real.exp (-Δ / 2) = Real.exp (-(Δ + 3) / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [mul_inv, div_eq_mul_inv (Real.exp (-(Δ + 3) / 2))]
        linear_combination (2 * (Real.sqrt (2 * Real.pi))⁻¹ * s⁻¹ * (Real.sqrt (1 + Δ))⁻¹ *
          Real.exp (-s ^ 2 / 2)) * hexp_comb
      rw [hrearr] at hstep1
      have hcoeff_nn : 0 ≤ Real.exp (-(Δ + 3) / 2) / Real.sqrt (1 + Δ) := by positivity
      calc Real.exp (-(Δ + 3) / 2) / Real.sqrt (1 + Δ) * (1 / (n : ℝ))
          ≤ Real.exp (-(Δ + 3) / 2) / Real.sqrt (1 + Δ) *
              (2 * (Real.sqrt (2 * Real.pi))⁻¹ * (s⁻¹ * Real.exp (-s ^ 2 / 2))) :=
            mul_le_mul_of_nonneg_left hup hcoeff_nn
        _ ≤ P_mo_253068.gTail s₂ := hstep1
    have hprod_lb : c ≤ (n : ℝ) * P_mo_253068.γ.real {t : ℝ | U < t ^ 2} *
        (1 - P_mo_253068.γ.real {t : ℝ | L < t ^ 2}) ^ (n - 1) := by
      rw [hγL, hγU]
      have hn_mul : Real.exp (-(Δ + 3) / 2) / Real.sqrt (1 + Δ) ≤
          (n : ℝ) * P_mo_253068.gTail s₂ := by
        have := mul_le_mul_of_nonneg_left hratio_tail (le_of_lt hn_pos)
        have hcancel : (n : ℝ) * (Real.exp (-(Δ + 3) / 2) / Real.sqrt (1 + Δ) * (1 / (n : ℝ))) =
            Real.exp (-(Δ + 3) / 2) / Real.sqrt (1 + Δ) := by
          field_simp [ne_of_gt hn_pos]
        linarith
      have hpow := P_mo_253068.one_sub_inv_pow_ge n hn2
      have hce : c = (Real.exp (-(Δ + 3) / 2) / Real.sqrt (1 + Δ)) * Real.exp (-1) := by
        dsimp [c]
        rw [div_mul_eq_mul_div, ← Real.exp_add]
        congr 2
        ring
      rw [hce]
      have hnn_rhs : 0 ≤ (n : ℝ) * P_mo_253068.gTail s₂ :=
        le_trans (by positivity) hn_mul
      exact mul_le_mul hn_mul hpow (le_of_lt (Real.exp_pos _)) hnn_rhs
    linarith
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      1 - c / 2 < OMA.S_mo_253068.comparisonProbability a b n :=
    htend.eventually (Ioi_mem_nhds (by linarith))
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N₂, hN₂⟩
  have h1 := hN₂ (max N₀ N₂) (le_max_right _ _)
  have h2 := hbound (max N₀ N₂) (le_max_left _ _)
  linarith
