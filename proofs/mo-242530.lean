import OMAStatements.S_mo_242530
import Mathlib

-- Problem: mo-242530
-- Upstream: https://mathoverflow.net/questions/242530
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory


namespace OMA.Aux_mo_242530
open ENNReal

lemma moment {α : Type} [MeasurableSpace α] (μ : Measure α) {p : ℝ} (hp : 1 ≤ p)
    {g : α → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, g x ∂μ) ^ p ≤ (μ Set.univ) ^ (p - 1) * ∫⁻ x, g x ^ p ∂μ := by
  rcases hp.eq_or_lt with h | h
  · subst p
    simp
  have hp0 : 0 < p := by linarith
  have hc := Real.HolderConjugate.conjExponent h
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc hg.aemeasurable
    (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at H
  refine (ENNReal.rpow_le_rpow H hp0.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one, mul_comm]
  have e := hc.inv_add_inv_eq_one
  rw [one_div, show p.conjExponent⁻¹ * p = p - 1 by
    rw [show p.conjExponent⁻¹ = 1 - p⁻¹ by linarith, sub_mul, inv_mul_cancel₀ hp0.ne', one_mul]]

variable {n : ℕ} {R E p : ℝ}
abbrev X (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable def wt (R E : ℝ) (c x : X n) := ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E))

lemma peetre (hR : 0 < R) (hE : 0 ≤ E) (c x y : X n) :
    wt R E c x ≤ ENNReal.ofReal ((1 + ‖x - y‖ / R) ^ E) * wt R E c y := by
  have ht : ‖y - c‖ / R ≤ ‖x - y‖ / R + ‖x - c‖ / R := by
    rw [← add_div, norm_sub_rev x y]
    exact div_le_div_of_nonneg_right (by simpa only [dist_eq_norm] using dist_triangle y x c) hR.le
  unfold wt
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), mul_comm, ← Real.mul_rpow
      (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ hE
  nlinarith [show 0 ≤ ‖x - y‖ / R * (‖x - c‖ / R) by positivity]

lemma replaceWeight (hR : 0 < R) (hE : 0 ≤ E) (c : X n) (K : X n → ℂ) (y : X n) :
    ∫⁻ x, ‖K (x - y)‖ₑ * wt R E c x ≤
      (∫⁻ z, ‖K z‖ₑ * ENNReal.ofReal ((1 + ‖z‖ / R) ^ E)) * wt R E c y := by
  rw [← lintegral_sub_right_eq_self (fun z => ‖K z‖ₑ * ENNReal.ofReal ((1 + ‖z‖ / R) ^ E)) y,
    ← lintegral_mul_const' (wt R E c y) _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  dsimp only
  rw [mul_assoc]
  gcongr
  exact peetre hR hE c x y

lemma pointwise (hp : 1 ≤ p) {f K : X n → ℂ} (hf : Measurable f) (hK : Measurable K)
    (x : X n) :
    ‖∫ y, f y * K (x - y)‖ₑ ^ p ≤
      (∫⁻ z, ‖K z‖ₑ) ^ (p - 1) * ∫⁻ y, ‖f y‖ₑ ^ p * ‖K (x - y)‖ₑ := by
  let k := fun y => ‖K (x - y)‖ₑ
  have hk : Measurable k := by unfold k; fun_prop
  have hg : Measurable (fun y => ‖f y‖ₑ ^ p) := by fun_prop
  have H := moment (volume.withDensity k) hp hf.enorm
  rw [lintegral_withDensity_eq_lintegral_mul volume hk hf.enorm,
    lintegral_withDensity_eq_lintegral_mul volume hk hg,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at H
  refine (ENNReal.rpow_le_rpow (enorm_integral_le_lintegral_enorm _) (by linarith : 0 ≤ p)).trans ?_
  simp only [Pi.mul_apply, k, lintegral_sub_left_eq_self (fun z => ‖K z‖ₑ) x] at H
  simpa only [enorm_mul, mul_comm] using H

lemma conv (hp : 1 ≤ p) (hR : 0 < R) (hE : 0 ≤ E) (c : X n)
    (f K : X n → ℂ) (hf : Measurable f) (hK : Measurable K) :
    ∫⁻ x, ‖∫ y, f y * K (x - y)‖ₑ ^ p * wt R E c x ≤
      (∫⁻ z, ‖K z‖ₑ) ^ (p - 1) *
        (∫⁻ z, ‖K z‖ₑ * ENNReal.ofReal ((1 + ‖z‖ / R) ^ E)) *
        ∫⁻ y, ‖f y‖ₑ ^ p * wt R E c y := by
  let A := (∫⁻ z, ‖K z‖ₑ) ^ (p - 1)
  let B := ∫⁻ z, ‖K z‖ₑ * ENNReal.ofReal ((1 + ‖z‖ / R) ^ E)
  have hw : Measurable (wt R E c) := by unfold wt; fun_prop
  let F := fun x y => ‖f y‖ₑ ^ p * (‖K (x - y)‖ₑ * wt R E c x)
  have hF : Measurable (Function.uncurry F) := by unfold F Function.uncurry; fun_prop
  calc
    _ ≤ ∫⁻ x, A * ∫⁻ y, F x y := by
      apply lintegral_mono
      intro x
      refine (mul_le_mul_left (pointwise hp hf hK x) (wt R E c x)).trans_eq ?_
      rw [mul_assoc, ← lintegral_mul_const' (wt R E c x) _ ENNReal.ofReal_ne_top]
      simp only [F, A, mul_assoc]
    _ = A * ∫⁻ y, ∫⁻ x, F x y := by
      rw [lintegral_const_mul A hF.lintegral_prod_right, lintegral_lintegral_swap hF.aemeasurable]
    _ ≤ A * ∫⁻ y, B * (‖f y‖ₑ ^ p * wt R E c y) := by
      gcongr with y
      unfold F
      rw [lintegral_const_mul _ (by fun_prop), mul_left_comm B]
      gcongr
      exact replaceWeight hR hE c K y
    _ = _ := by rw [lintegral_const_mul B (by fun_prop), ← mul_assoc]

noncomputable def L (p : ℝ) (w : X n → ℝ≥0∞) (g : X n → ℂ) :=
  (∫⁻ x, ‖g x‖ₑ ^ p * w x) ^ (1 / p)

lemma triangle {N : ℕ} (hp : 1 ≤ p) {w : X n → ℝ≥0∞} (hw : Measurable w)
    (g : Fin N → X n → ℂ) (hg : ∀ i, Measurable (g i)) :
    L p w (fun x => ∑ i, g i x) ≤ ∑ i, L p w (g i) := by
  have hp0 : 0 < p := by linarith
  have eq (a : X n → ℂ) (ha : Measurable a) :
      L p w a = eLpNorm a (ENNReal.ofReal p) (volume.withDensity w) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le,
      lintegral_withDensity_eq_lintegral_mul volume hw (by fun_prop)]
    simp only [L, Pi.mul_apply, mul_comm]
  rw [eq _ (by fun_prop)]
  simp_rw [fun i => eq _ (hg i)]
  simpa only [← Finset.sum_apply] using
    (eLpNorm_sum_le (μ := volume.withDensity w) (s := Finset.univ) (f := g)
      (fun i _ => (hg i).aestronglyMeasurable) (ENNReal.one_le_ofReal.mpr hp))

lemma cs {N : ℕ} (a : Fin N → ℝ≥0∞) :
    ∑ i, a i ^ ((1 : ℝ) / 2) ≤ (N : ℝ≥0∞) ^ ((1 : ℝ) / 2) *
      (∑ i, a i) ^ ((1 : ℝ) / 2) := by
  have H := moment Measure.count (p := 2) (by norm_num)
    (measurable_of_finite (fun i => a i ^ ((1 : ℝ) / 2)))
  have ht := ENNReal.rpow_le_rpow H (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at ht
  simp_rw [← ENNReal.rpow_mul, show (1 : ℝ) / 2 * 2 = 1 by norm_num, ENNReal.rpow_one] at ht
  norm_num [lintegral_count, tsum_fintype, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    ← ENNReal.rpow_mul] at ht
  exact ht

lemma bound (hp : 1 ≤ p) (hR : 0 < R) (hE : 0 ≤ E) (c : X n)
    {f K : X n → ℂ} (hf : Measurable f) (hK : Measurable K)
    {A B : ℝ≥0∞} (ha : ∫⁻ z, ‖K z‖ₑ ≤ A)
    (hb : ∫⁻ z, ‖K z‖ₑ * ENNReal.ofReal ((1 + ‖z‖ / R) ^ E) ≤ B) :
    L p (wt R E c) (fun x => ∫ y, f y * K (x - y)) ≤
      A ^ (1 - 1 / p) * B ^ (1 / p) * L p (wt R E c) f := by
  have hp0 : 0 < p := by linarith
  have ht : 0 ≤ 1 / p := by positivity
  unfold L
  refine (ENNReal.rpow_le_rpow (conv hp hR hE c f K hf hK) ht).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ ht, ENNReal.mul_rpow_of_nonneg _ _ ht,
    ← ENNReal.rpow_mul, show (p - 1) * (1 / p) = 1 - 1 / p by field_simp]
  have : 0 ≤ 1 - 1 / p := sub_nonneg.mpr ((div_le_iff₀ hp0).mpr (by simpa))
  gcongr

lemma squares {ι : Type} [Fintype ι] (a b : ι → ℝ≥0∞) (C : ℝ≥0∞)
    (h : ∀ i, a i ≤ C * b i) :
    (∑ i, a i ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤
      C * (∑ i, b i ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  calc
    _ ≤ (∑ i, (C * b i) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by gcongr; apply h
    _ = _ := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
      norm_num

lemma combine {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Fin N → Finset ι) (cover : ∀ i, ∃ j, i ∈ P j)
    (disj : ∀ j k, j ≠ k → Disjoint (P j) (P k))
    (a b : ι → ℝ≥0∞) (d : Fin N → ℝ≥0∞) (C D : ℝ≥0∞)
    (h : ∀ i, a i ≤ C * b i)
    (hd : ∀ j, d j ≤ D * (∑ i ∈ P j, a i ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) :
    ∑ j, d j ≤ (N : ℝ≥0∞) ^ ((1 : ℝ) / 2) * C * D *
      (∑ i, b i ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  have hu : Finset.univ.biUnion P = Finset.univ := by
    ext i
    simp [cover i]
  have hdj : (↑(Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint P :=
    fun j _ k _ hjk => disj j k hjk
  refine (Finset.sum_le_sum (fun j _ => hd j)).trans ?_
  rw [← Finset.mul_sum]
  have H := cs (fun j => ∑ i ∈ P j, a i ^ (2 : ℝ))
  rw [← Finset.sum_biUnion hdj, hu] at H
  refine (mul_le_mul_right H D).trans ?_
  rw [show ∀ x y z t : ℝ≥0∞, x * y * z * t = z * (x * (y * t)) from
    fun _ _ _ _ => by ac_rfl]
  gcongr
  exact squares a b C h

end OMA.Aux_mo_242530

open OMA.Aux_mo_242530

theorem OMA.solution : type_of% @OMA.S_mo_242530.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n R E hR hE c K
    exact ⟨peetre hR hE c, replaceWeight hR hE c K⟩
  · intro n p R E hp hR hE c f K hf hK
    exact conv hp hR hE c f K hf hK
  intro n N ι inst dec p R E hp hR hE c P cover disj f K hf hK D A B ha hb w LpW T he hd
  have hw : Measurable w := by unfold w; fun_prop
  have hm (i : ι) : Measurable (T i) := by
    unfold T
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    unfold Function.uncurry
    fun_prop
  let g := fun j x => ∑ i ∈ P j, T i x
  have hg (j : Fin N) : Measurable (g j) := by unfold g; fun_prop
  rw [funext he, mul_assoc ((N : ENNReal) ^ ((1 : ℝ) / 2)) (A ^ (1 - 1 / p))]
  refine (triangle hp hw g hg).trans ?_
  exact combine P cover disj (fun i => LpW (T i)) (fun i => LpW (f i))
    (fun j => LpW (g j)) (A ^ (1 - 1 / p) * B ^ (1 / p)) D
    (fun i => bound hp hR hE c (hf i) (hK i) (ha i) (hb i)) hd
