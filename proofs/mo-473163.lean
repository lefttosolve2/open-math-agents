import OMAStatements.S_mo_473163
import Mathlib

open OMA.S_mo_473163

namespace OMA.P_mo_473163

open MeasureTheory intervalIntegral
open scoped BigOperators Topology ENNReal

lemma average_abs_shift (b : ℝ) (hb : |b| ≤ 1) :
    (∫ x in (-1 : ℝ)..1, |x + b|) = 1 + b ^ 2 := by
  have hlo : (-1 : ℝ) ≤ -b := by have := (abs_le.mp hb).2; linarith
  have hhi : -b ≤ (1 : ℝ) := by have := (abs_le.mp hb).1; linarith
  have hcont : Continuous (fun x : ℝ => |x + b|) := (continuous_id.add continuous_const).abs
  have hsplit : (∫ x in (-1 : ℝ)..(-b), |x + b|) + (∫ x in (-b)..(1 : ℝ), |x + b|) = ∫ x in (-1 : ℝ)..1, |x + b| :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-1) (-b)) (hcont.intervalIntegrable (-b) 1)
  have hleft : (∫ x in (-1 : ℝ)..(-b), |x + b|) =
      ∫ x in (-1 : ℝ)..(-b), -(x + b) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hlo] at hx
    change |x + b| = -(x + b)
    exact abs_of_nonpos (by linarith [hx.2])
  have hright : (∫ x in (-b)..(1 : ℝ), |x + b|) =
      ∫ x in (-b)..(1 : ℝ), (x + b) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hhi] at hx
    change |x + b| = x + b
    exact abs_of_nonneg (by linarith [hx.1])
  rw [hleft, hright] at hsplit
  rw [intervalIntegral.integral_neg] at hsplit
  have hint (a c : ℝ) : (∫ x in a..c, (x + b)) = (c ^ 2 - a ^ 2) / 2 + (c - a) * b := by
    change (∫ x in a..c, id x + (fun _ : ℝ => b) x) = _
    rw [intervalIntegral.integral_add (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)]
    simp [integral_id, intervalIntegral.integral_const, smul_eq_mul]
  rw [hint, hint] at hsplit
  nlinarith

lemma average_abs_scaled (r b : ℝ) (hr : 0 < r) (hb : |b| ≤ r) :
    (∫ x in (-1 : ℝ)..1, |r * x + b|) = r + b ^ 2 / r := by
  have hbr : |b / r| ≤ 1 := by rw [abs_div, abs_of_pos hr]; exact (div_le_one₀ hr).2 hb
  calc
    (∫ x in (-1 : ℝ)..1, |r * x + b|) = ∫ x in (-1 : ℝ)..1, r * |x + b / r| := by
      apply intervalIntegral.integral_congr
      intro x hx
      change |r * x + b| = r * |x + b / r|
      have heq : r * x + b = r * (x + b / r) := by field_simp
      rw [heq, abs_mul, abs_of_pos hr]
    _ = r * (1 + (b / r) ^ 2) := by rw [intervalIntegral.integral_const_mul, average_abs_shift _ hbr]
    _ = r + b ^ 2 / r := by field_simp

lemma mean_square_shift (r b : ℝ) :
    (∫ x in (-1 : ℝ)..1, (r * x + b) ^ 2) = 2 * b ^ 2 + 2 * r ^ 2 / 3 := by
  have heq : (fun x : ℝ => (r * x + b) ^ 2) =
      (fun x : ℝ => r ^ 2 * x ^ 2 + 2 * r * b * x + b ^ 2) := by
    funext x; ring
  rw [heq]
  have hc1 : Continuous (fun x : ℝ => r ^ 2 * x ^ 2 + 2 * r * b * x) := by fun_prop
  have hc2 : Continuous (fun _ : ℝ => b ^ 2) := by fun_prop
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  have hc3 : Continuous (fun x : ℝ => r ^ 2 * x ^ 2) := by fun_prop
  have hc4 : Continuous (fun x : ℝ => 2 * r * b * x) := by fun_prop
  rw [intervalIntegral.integral_add (hc3.intervalIntegrable _ _) (hc4.intervalIntegrable _ _)]
  have hz : (∫ x in (-1 : ℝ)..1, 2 * r * b * x) = 0 := by
    change (∫ x in (-1 : ℝ)..1, (2 * r * b) * id x) = 0
    rw [intervalIntegral.integral_const_mul]
    simp [integral_id]
  rw [hz]
  simp [intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma real_root_of_sign_change (p : Polynomial ℝ) (r : ℝ) (hr : 0 < r)
    (h : p.eval (-r) * p.eval r < 0) :
    ∃ t : ℝ, -r < t ∧ t < r ∧ p.eval t = 0 := by
  have hlr : -r ≤ r := by linarith
  have his : 0 ∈ Set.uIcc (p.eval (-r)) (p.eval r) := by
    rw [Set.mem_uIcc]
    have hne : p.eval (-r) ≠ 0 := by intro hzero; rw [hzero, zero_mul] at h; linarith
    rcases lt_or_gt_of_ne hne with hn | hp
    · left; constructor <;> nlinarith
    · right; constructor <;> nlinarith
  obtain ⟨t, ht, hz⟩ := (intermediate_value_uIcc p.continuous.continuousOn his)
  rw [Set.uIcc_of_le hlr] at ht
  refine ⟨t, ?_, ?_, hz⟩
  · by_contra hh
    have heq : t = -r := by linarith [ht.1]
    subst t
    change p.eval (-r) = 0 at hz
    rw [hz, zero_mul] at h
    linarith
  · by_contra hh
    have heq : t = r := by linarith [ht.2]
    subst t
    change p.eval r = 0 at hz
    rw [hz, mul_zero] at h
    linarith

noncomputable def μ : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Ioo (-1 : ℝ) 1)

lemma μ_univ : μ Set.univ = 1 := by
  simp [μ, Measure.smul_apply, Real.volume_Ioo]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

instance : IsProbabilityMeasure μ := ⟨μ_univ⟩

lemma μ_interval (a b : ℝ) (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    μ (Set.Ioo a b) = ENNReal.ofReal ((b - a) / 2) := by
  have hsub : Set.Ioo a b ⊆ Set.Ioo (-1 : ℝ) 1 := by
    intro x hx
    exact ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hb⟩
  simp only [μ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioo,
    Set.inter_eq_left.mpr hsub, Real.volume_Ioo]
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num
  rw [div_eq_mul_inv, mul_comm]

lemma measure_sign_region {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [SFinite ν]
    (E O : Ω → ℝ) (hE : Measurable E) (hO : Measurable O)
    (hbound : ∀ᵐ y ∂ν, |E y| + |O y| ≤ 1) :
    (μ.prod ν) {p : ℝ × Ω | -|O p.2| < p.1 + E p.2 ∧ p.1 + E p.2 < |O p.2|} =
      ∫⁻ y, ENNReal.ofReal |O y| ∂ν := by
  have hm : MeasurableSet {p : ℝ × Ω | -|O p.2| < p.1 + E p.2 ∧ p.1 + E p.2 < |O p.2|} := by
    exact (measurableSet_lt (hO.comp measurable_snd).abs.neg
        (measurable_fst.add (hE.comp measurable_snd))).inter
      (measurableSet_lt (measurable_fst.add (hE.comp measurable_snd)) (hO.comp measurable_snd).abs)
  rw [Measure.prod_apply_symm hm]
  apply lintegral_congr_ae
  filter_upwards [hbound] with y hy
  have hsec : (fun x : ℝ => (x, y)) ⁻¹'
      {p : ℝ × Ω | -|O p.2| < p.1 + E p.2 ∧ p.1 + E p.2 < |O p.2|} =
      Set.Ioo (-E y - |O y|) (-E y + |O y|) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_Ioo]
    constructor <;> intro hh <;> constructor <;> linarith [hh.1, hh.2]
  rw [hsec, μ_interval]
  · congr 1; ring
  · have := le_abs_self (E y); linarith
  · have := neg_abs_le (E y); linarith
  · have := abs_nonneg (O y); linarith

lemma μ_integral_abs_scaled (r b : ℝ) (hr : 0 < r) (hb : |b| ≤ r) :
    (∫ x, |r*x+b| ∂μ) = (r + b^2/r)/2 := by
  rw [μ, MeasureTheory.integral_smul_measure]
  have heq : (∫ x in Set.Ioo (-1 : ℝ) 1, |r*x+b|) =
      (∫ x in (-1 : ℝ)..1, |r*x+b|) := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    apply setIntegral_congr_set
    exact MeasureTheory.Ioo_ae_eq_Ioc
  rw [heq, average_abs_scaled r b hr hb]
  norm_num
  <;> ring

lemma μ_integrable_abs_scaled (r b : ℝ) : Integrable (fun x : ℝ => |r*x+b|) μ := by
  apply Integrable.mono' (g := fun _ : ℝ => |r| + |b|) (integrable_const _) (by fun_prop)
  filter_upwards [Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioo (μ := volume)) (1 / 2 : ℝ≥0∞)] with x hx
  have hx' : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  simp only [Real.norm_eq_abs, abs_abs]
  calc
    |r*x+b| ≤ |r| * |x| + |b| := by simpa [abs_mul] using abs_add_le (r*x) b
    _ ≤ |r| + |b| := by nlinarith [abs_nonneg r, abs_nonneg x]

lemma μ_lintegral_abs_scaled (r b : ℝ) (hr : 0 < r) (hb : |b| ≤ r) :
    (∫⁻ x, ENNReal.ofReal |r*x+b| ∂μ) = ENNReal.ofReal ((r + b^2/r)/2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (μ_integrable_abs_scaled r b)
    (Filter.Eventually.of_forall fun _ => abs_nonneg _), μ_integral_abs_scaled r b hr hb]

lemma lintegral_abs_shift_lower {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (B : Ω → ℝ) (hB : Measurable B) (r d : ℝ)
    (hr : 0 < r) (hd : 0 ≤ d) :
    ENNReal.ofReal (r/2) + ENNReal.ofReal (d^2/(2*r)) * ν {y | d ≤ |B y|} ≤
      ∫⁻ y, ENNReal.ofReal ((r + (B y)^2/r)/2) ∂ν := by
  let s : Set Ω := {y | d ≤ |B y|}
  have hs : MeasurableSet s := measurableSet_le measurable_const hB.abs
  have heq : (∫⁻ y, (ENNReal.ofReal (r/2) + s.indicator (fun _ => ENNReal.ofReal (d^2/(2*r))) y) ∂ν) =
      ENNReal.ofReal (r/2) + ENNReal.ofReal (d^2/(2*r)) * ν s := by
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_indicator_const hs]
  rw [← heq]
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ s
  · simp only [Set.indicator_of_mem hy]
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ r / 2)]
    apply ENNReal.ofReal_le_ofReal
    have hb : d ≤ |B y| := hy
    have hab : 0 ≤ |B y| := abs_nonneg _
    have hsquare : d^2 ≤ (B y)^2 := by nlinarith [sq_abs (B y)]
    have hr' : 0 < 2*r := by positivity
    have hdiv : d^2 / (2*r) ≤ (B y)^2 / (2*r) := div_le_div_of_nonneg_right hsquare hr'.le
    have hident : r / 2 + (B y)^2 / (2*r) = (r + (B y)^2/r)/2 := by ring
    linarith
    all_goals positivity
  · simp only [Set.indicator_of_notMem hy, add_zero]
    apply ENNReal.ofReal_le_ofReal
    have : 0 ≤ (B y)^2/r := div_nonneg (sq_nonneg _) hr.le
    linarith

lemma μ_ae_bounded : ∀ᵐ x ∂μ, |x| ≤ 1 := by
  filter_upwards [Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioo (μ := volume)) (1 / 2 : ℝ≥0∞)] with x hx
  exact abs_le.mpr ⟨le_of_lt hx.1, le_of_lt hx.2⟩

lemma pi_ae_bounded (n : ℕ) : ∀ᵐ a ∂(Measure.pi (fun _ : Fin n => μ)), ∀ i, |a i| ≤ 1 := by
  rw [Filter.eventually_all]
  intro i
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => μ) (i := i)).eventually μ_ae_bounded

lemma prod_lintegral_abs_lower {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (B : Ω → ℝ) (hB : Measurable B) (r d : ℝ)
    (hr : 0 < r) (hd : 0 ≤ d) (hbound : ∀ᵐ y ∂ν, |B y| ≤ r) :
    ENNReal.ofReal (r/2) + ENNReal.ofReal (d^2/(2*r)) * ν {y | d ≤ |B y|} ≤
      ∫⁻ p : ℝ × Ω, ENNReal.ofReal |r*p.1+B p.2| ∂(μ.prod ν) := by
  have hm : Measurable (fun p : ℝ × Ω => ENNReal.ofReal |r*p.1+B p.2|) :=
    ((measurable_const.mul measurable_fst).add (hB.comp measurable_snd)).abs.ennreal_ofReal
  rw [lintegral_prod_symm' _ hm]
  have heq : (∫⁻ y, ∫⁻ x, ENNReal.ofReal |r*x+B y| ∂μ ∂ν) =
      ∫⁻ y, ENNReal.ofReal ((r+(B y)^2/r)/2) ∂ν := by
    apply lintegral_congr_ae
    filter_upwards [hbound] with y hy
    exact μ_lintegral_abs_scaled r (B y) hr hy
  rw [heq]
  exact lintegral_abs_shift_lower ν B hB r d hr hd

lemma finite_geometric_tail (n k : ℕ) :
    (∑ i : Fin n, if k ≤ i.val then ((1:ℝ)/3)^i.val else 0) ≤
      ((1:ℝ)/3)^k / (1 - (1:ℝ)/3) := by
  change (∑ i : Fin n, (fun j : ℕ => if k ≤ j then ((1:ℝ)/3)^j else 0) i.val) ≤ _
  rw [Fin.sum_univ_eq_sum_range (fun j => if k ≤ j then ((1:ℝ)/3)^j else 0) n]
  have heq : (∑ i ∈ Finset.range n, if k ≤ i then ((1:ℝ)/3)^i else 0) =
      ∑ i ∈ Finset.Ico k n, ((1:ℝ)/3)^i := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    tauto
  rw [heq]
  exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)

lemma finite_tail_bound (n k : ℕ) (a : Fin n → ℝ) (ha : ∀ i, |a i| ≤ 1)
    (s : Finset (Fin n)) (hs : ∀ i ∈ s, k ≤ i.val) :
    |∑ i ∈ s, a i * ((1:ℝ)/3)^i.val| ≤
      ((1:ℝ)/3)^k / (1 - (1:ℝ)/3) := by
  calc
    |∑ i ∈ s, a i * ((1:ℝ)/3)^i.val| ≤ ∑ i ∈ s, |a i * ((1:ℝ)/3)^i.val| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, ((1:ℝ)/3)^i.val := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((1:ℝ)/3)^i.val)]
      nlinarith [ha i, pow_nonneg (by norm_num : (0:ℝ) ≤ 1/3) i.val]
    _ = ∑ i ∈ s, if k ≤ i.val then ((1:ℝ)/3)^i.val else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [if_pos (hs i hi)]
    _ ≤ ∑ i : Fin n, if k ≤ i.val then ((1:ℝ)/3)^i.val else 0 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      intro i hi his
      split_ifs <;> positivity
    _ ≤ _ := finite_geometric_tail n k

lemma lintegral_pi_split (n : ℕ) (f : (Fin (n+1) → ℝ) → ℝ≥0∞) :
    (∫⁻ a, f a ∂(Measure.pi (fun _ : Fin (n+1) => μ))) =
      ∫⁻ p : ℝ × (Fin n → ℝ), f (Fin.cons p.1 p.2) ∂(μ.prod (Measure.pi (fun _ : Fin n => μ))) := by
  have hpres := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  have heq := hpres.lintegral_map_equiv f (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero, Function.comp_def] using heq

lemma pi_measure_coordinate_interval (n : ℕ) (i : Fin n) :
    (Measure.pi (fun _ : Fin n => μ)) {a | (1:ℝ)/2 < a i ∧ a i < 1} = (1/4 : ℝ≥0∞) := by
  have hpres := measurePreserving_eval (fun _ : Fin n => μ) i
  have h := hpres.measure_preimage (s := Set.Ioo ((1:ℝ)/2) 1) measurableSet_Ioo.nullMeasurableSet
  change (Measure.pi (fun _ : Fin n => μ)) {a | (1:ℝ)/2 < a i ∧ a i < 1} = μ (Set.Ioo ((1:ℝ)/2) 1) at h
  rw [h, μ_interval]
  all_goals norm_num [ENNReal.ofReal_div_of_pos]

noncomputable def oddTail (n : ℕ) (a : Fin (n+4) → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (n+4) => 3 ≤ i.val ∧ Odd i.val), a i * ((1:ℝ)/3)^i.val

lemma oddTail_bound (n : ℕ) (a : Fin (n+4) → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    |oddTail n a| ≤ (1:ℝ)/18 := by
  unfold oddTail
  have h := finite_tail_bound (n+4) 3 a ha
    (Finset.univ.filter (fun i : Fin (n+4) => 3 ≤ i.val ∧ Odd i.val)) (by
      intro i hi
      exact (Finset.mem_filter.mp hi).2.1)
  norm_num at h
  exact h

lemma oddTail_large (n : ℕ) (a : Fin (n+4) → ℝ) (ha : ∀ i, |a i| ≤ 1)
    (h3 : (1:ℝ)/2 ≤ a 3) : (1:ℝ)/81 ≤ |oddTail n a| := by
  let s : Finset (Fin (n+4)) := Finset.univ.filter (fun i => 3 ≤ i.val ∧ Odd i.val)
  have hval : 3 % (n+4) = 3 := Nat.mod_eq_of_lt (by omega)
  have h3s : (3 : Fin (n+4)) ∈ s := by simp [s, hval, Nat.odd_iff]
  let t := s.erase 3
  have ht : ∀ i ∈ t, 5 ≤ i.val := by
    intro i hi
    have hi' : 3 ≤ i.val ∧ Odd i.val := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
    have hne : i ≠ 3 := Finset.ne_of_mem_erase hi
    have hv : i.val ≠ 3 := by intro h; apply hne; exact Fin.ext h
    have hodd := hi'.2
    rw [Nat.odd_iff] at hodd
    omega
  have hbound := finite_tail_bound (n+4) 5 a ha t ht
  have hbound' : |∑ i ∈ t, a i * ((1:ℝ)/3)^i.val| ≤ (1:ℝ)/162 := by
    norm_num at hbound ⊢
    exact hbound
  have hsplit : oddTail n a = a 3 * ((1:ℝ)/27) + ∑ i ∈ t, a i * ((1:ℝ)/3)^i.val := by
    unfold oddTail
    change (∑ i ∈ s, a i * ((1:ℝ)/3)^i.val) = _
    rw [← Finset.add_sum_erase s _ h3s]
    simp [t, hval]
    norm_num
  have hab := (abs_le.mp hbound').1
  rw [hsplit]
  have := le_abs_self (a 3 * ((1:ℝ)/27) + ∑ i ∈ t, a i * ((1:ℝ)/3)^i.val)
  linarith

lemma oddTail_cons (n : ℕ) (x y : ℝ) (c : Fin (n+2) → ℝ) :
    oddTail n (Fin.cons x (Fin.cons y c)) = oddTail n (Fin.cons 0 (Fin.cons 0 c)) := by
  unfold oddTail
  apply Finset.sum_congr rfl
  intro i hi
  have hge : 3 ≤ i.val := (Finset.mem_filter.mp hi).2.1
  revert hge
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · refine Fin.cases ?_ (fun k => ?_) j
    · simp
    · intro _; simp

noncomputable def evenTail (n : ℕ) (a : Fin (n+4) → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (n+4) => 2 ≤ i.val ∧ Even i.val), a i * ((1:ℝ)/3)^i.val

lemma evenTail_bound (n : ℕ) (a : Fin (n+4) → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    |evenTail n a| ≤ (1:ℝ)/6 := by
  unfold evenTail
  have h := finite_tail_bound (n+4) 2 a ha
    (Finset.univ.filter (fun i : Fin (n+4) => 2 ≤ i.val ∧ Even i.val)) (by
      intro i hi
      exact (Finset.mem_filter.mp hi).2.1)
  norm_num at h
  exact h

lemma evenTail_cons (n : ℕ) (x y : ℝ) (c : Fin (n+2) → ℝ) :
    evenTail n (Fin.cons x (Fin.cons y c)) = evenTail n (Fin.cons 0 (Fin.cons 0 c)) := by
  unfold evenTail
  apply Finset.sum_congr rfl
  intro i hi
  have hge : 2 ≤ i.val := (Finset.mem_filter.mp hi).2.1
  revert hge
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · refine Fin.cases ?_ (fun k => ?_) j
    · simp
    · intro _; simp

noncomputable def remainingOdd (n : ℕ) (c : Fin (n+2) → ℝ) : ℝ :=
  oddTail n (Fin.cons 0 (Fin.cons 0 c))

lemma remainingOdd_measurable (n : ℕ) : Measurable (remainingOdd n) := by
  unfold remainingOdd oddTail
  fun_prop

lemma remainingOdd_bound (n : ℕ) (c : Fin (n+2) → ℝ) (hc : ∀ i, |c i| ≤ 1) :
    |remainingOdd n c| ≤ (1:ℝ)/18 := by
  apply oddTail_bound
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · norm_num
  · refine Fin.cases ?_ (fun k => ?_) j
    · norm_num
    · simpa using hc k

lemma remainingOdd_large (n : ℕ) (c : Fin (n+2) → ℝ) (hc : ∀ i, |c i| ≤ 1)
    (hc1 : (1:ℝ)/2 ≤ c 1) : (1:ℝ)/81 ≤ |remainingOdd n c| := by
  apply oddTail_large
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · norm_num
    · refine Fin.cases ?_ (fun k => ?_) j
      · norm_num
      · simpa using hc k
  · have h3 : (3 : Fin (n+4)) = Fin.succ (Fin.succ (1 : Fin (n+2))) := by
      apply Fin.ext
      simp [Nat.mod_eq_of_lt (by omega : 3 < n+4), Nat.mod_eq_of_lt (by omega : 1 < n+2)]
    let b : Fin (n+4) → ℝ := Fin.cons (0:ℝ) (Fin.cons 0 c)
    change (1:ℝ)/2 ≤ b 3
    rw [h3]
    change (1:ℝ)/2 ≤ c 1
    exact hc1

lemma remainingOdd_positive_probability (n : ℕ) :
    (1/4 : ℝ≥0∞) ≤ (Measure.pi (fun _ : Fin (n+2) => μ))
      {c | (1:ℝ)/81 ≤ |remainingOdd n c|} := by
  rw [← pi_measure_coordinate_interval (n+2) (1 : Fin (n+2))]
  apply measure_mono_ae
  filter_upwards [pi_ae_bounded (n+2)] with c hc
  intro h
  exact remainingOdd_large n c hc (le_of_lt h.1)

lemma odd_part_expected_lower (n : ℕ) :
    ENNReal.ofReal ((1:ℝ)/6) + ENNReal.ofReal ((1:ℝ)/4374) * (1/4 : ℝ≥0∞) ≤
      ∫⁻ p : ℝ × (Fin (n+2) → ℝ),
        ENNReal.ofReal |((1:ℝ)/3)*p.1 + remainingOdd n p.2|
          ∂(μ.prod (Measure.pi (fun _ : Fin (n+2) => μ))) := by
  have hbound : ∀ᵐ c ∂(Measure.pi (fun _ : Fin (n+2) => μ)), |remainingOdd n c| ≤ (1:ℝ)/3 := by
    filter_upwards [pi_ae_bounded (n+2)] with c hc
    have := remainingOdd_bound n c hc
    linarith
  have h := prod_lintegral_abs_lower (Measure.pi (fun _ : Fin (n+2) => μ))
    (remainingOdd n) (remainingOdd_measurable n) ((1:ℝ)/3) ((1:ℝ)/81)
    (by norm_num) (by norm_num) hbound
  have hm := remainingOdd_positive_probability n
  have hl : ENNReal.ofReal ((1:ℝ)/6) + ENNReal.ofReal ((1:ℝ)/4374) * (1/4 : ℝ≥0∞) ≤
      ENNReal.ofReal (((1:ℝ)/3)/2) + ENNReal.ofReal (((1:ℝ)/81)^2/(2*((1:ℝ)/3))) *
       (Measure.pi (fun _ : Fin (n+2) => μ)) {c | (1:ℝ)/81 ≤ |remainingOdd n c|} := by
    norm_num only at h ⊢
    gcongr
  exact hl.trans h
open Polynomial

noncomputable def Q (n : ℕ) (a : Fin (n+1) → ℝ) : Polynomial ℝ :=
  ∑ i, C (a i) * X ^ i.val

noncomputable def P (n : ℕ) (a : Fin (n+1) → ℝ) : Polynomial ℂ :=
  ∑ i : Fin (n+1), C (a i : ℂ) * X ^ (n-i.val)

lemma eval_reversal (n : ℕ) (a : Fin (n+1) → ℝ) (t : ℝ) (ht : t ≠ 0) :
    (P n a).eval ((t:ℂ)⁻¹) * (t:ℂ)^n = (((Q n a).eval t : ℝ) : ℂ) := by
  have htc : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  simp only [P, Q, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_pow, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  have hp : (t:ℂ)^n = (t:ℂ)^i.val * (t:ℂ)^(n-i.val) := by rw [← pow_add, Nat.add_sub_of_le hi]
  rw [hp]
  field_simp
  simp [one_div, inv_pow, mul_assoc, htc]

lemma P_coeff_top (n : ℕ) (a : Fin (n+1) → ℝ) : (P n a).coeff n = (a 0 : ℂ) := by
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single (0 : Fin (n+1))]
  · simp
  · intro i hi hne
    have hv : i.val ≠ 0 := by
      intro hv
      apply hne
      exact Fin.ext hv
    have hn : n ≠ n - i.val := by omega
    simp [hn]
  · simp

lemma P_nonzero (n : ℕ) (a : Fin (n+1) → ℝ) (ha : a 0 ≠ 0) : P n a ≠ 0 := by
  intro hz
  have h := P_coeff_top n a
  rw [hz, Polynomial.coeff_zero] at h
  exact ha (by exact_mod_cast h.symm)

lemma Q_eval_zero (n : ℕ) (a : Fin (n+1) → ℝ) : (Q n a).eval 0 = a 0 := by
  simp [Q, Polynomial.eval_finsetSum, Fin.sum_univ_succ, pow_succ]

lemma root_outside (n : ℕ) (a : Fin (n+1) → ℝ) (ha : a 0 ≠ 0)
    (t : ℝ) (ht1 : |t| < 1/3) (ht2 : (Q n a).eval t = 0) :
    1 ≤ ((P n a).roots.filter (fun z => 3 ≤ ‖z‖)).card := by
  have ht : t ≠ 0 := by
    intro hz
    subst t
    rw [Q_eval_zero] at ht2
    exact ha ht2
  have hpc : (P n a).eval ((t:ℂ)⁻¹) = 0 := by
    have h := eval_reversal n a t ht
    rw [ht2] at h
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (by exact_mod_cast ht))
  have hnorm : (3 : ℝ) ≤ ‖(t:ℂ)⁻¹‖ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
    have hpos : 0 < |t| := abs_pos.mpr ht
    have hle : |t| ≤ (1/3 : ℝ) := le_of_lt ht1
    have hinv : (3:ℝ) ≤ |t|⁻¹ := by
      apply (le_inv_comm₀ (by norm_num : (0:ℝ) < 3) hpos).2
      norm_num
      exact hle
    exact hinv
  have hm : (t:ℂ)⁻¹ ∈ (P n a).roots.filter (fun z => 3 ≤ ‖z‖) := by
    rw [Multiset.mem_filter]
    exact ⟨(Polynomial.mem_roots (P_nonzero n a ha)).2 hpc, hnorm⟩
  apply Nat.succ_le_of_lt
  apply Multiset.card_pos.mpr
  intro hz
  simp [hz] at hm

lemma partition_coefficient_sum (n : ℕ) (f : Fin (n+4) → ℝ) :
    (∑ i, f i) = f 0 + f 1 +
      (∑ i ∈ Finset.univ.filter (fun i : Fin (n+4) => 2 ≤ i.val ∧ Even i.val), f i) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin (n+4) => 3 ≤ i.val ∧ Odd i.val), f i) := by
  classical
  have h0 : (∑ i : Fin (n+4), if i = 0 then f i else 0) = f 0 := by simp
  have h1 : (∑ i : Fin (n+4), if i = 1 then f i else 0) = f 1 := by simp
  rw [← h0, ← h1, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hi0 : i = 0
  · subst i
    have hz : (0 : Fin (n+4)) ≠ 1 := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_zero, Fin.val_one] at this
      omega
    simp [hz]
  by_cases hi1 : i = 1
  · subst i
    have hne : (1 : Fin (n+4)) ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_zero, Fin.val_one] at this
      omega
    have hone : ((1 : Fin (n+4)).val) = 1 := by
      change 1 % (n+4) = 1
      exact Nat.mod_eq_of_lt (by omega)
    simp [hne, hone]
  have hv0 : i.val ≠ 0 := by
    intro hv
    apply hi0
    apply Fin.ext
    simpa using hv
  have hone : ((1 : Fin (n+4)).val) = 1 := by
    change 1 % (n+4) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hv1 : i.val ≠ 1 := by
    intro hv
    apply hi1
    apply Fin.ext
    simpa [hone] using hv
  simp only [hi0, hi1, if_false, zero_add]
  simp only [Nat.even_iff, Nat.odd_iff]
  split_ifs <;> simp <;> omega

lemma Q_eval_pos (n : ℕ) (a : Fin (n+4) → ℝ) :
    (Q (n+3) a).eval ((1:ℝ)/3) = a 0 + a 1 * ((1:ℝ)/3) + evenTail n a + oddTail n a := by
  simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [partition_coefficient_sum n]
  have hone : ((1 : Fin (n+4)).val) = 1 := by
    change 1 % (n+4) = 1
    exact Nat.mod_eq_of_lt (by omega)
  simp only [Fin.val_zero, pow_zero, mul_one, hone, pow_one, evenTail, oddTail]

lemma Q_eval_neg (n : ℕ) (a : Fin (n+4) → ℝ) :
    (Q (n+3) a).eval (-((1:ℝ)/3)) = a 0 - a 1 * ((1:ℝ)/3) + evenTail n a - oddTail n a := by
  simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [partition_coefficient_sum n]
  have hone : ((1 : Fin (n+4)).val) = 1 := by
    change 1 % (n+4) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have heven : (∑ i ∈ Finset.univ.filter (fun i : Fin (n+4) => 2 ≤ i.val ∧ Even i.val),
      a i * (-((1:ℝ)/3))^i.val) = evenTail n a := by
    unfold evenTail
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2.2.neg_pow]
  have hodd : (∑ i ∈ Finset.univ.filter (fun i : Fin (n+4) => 3 ≤ i.val ∧ Odd i.val),
      a i * (-((1:ℝ)/3))^i.val) = -oddTail n a := by
    unfold oddTail
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2.2.neg_pow]
    ring
  rw [heven, hodd]
  simp only [Fin.val_zero, pow_zero, mul_one, hone, pow_one]
  ring

noncomputable def evalEven (n : ℕ) (y : Fin (n+3) → ℝ) : ℝ :=
  evenTail n (Fin.cons 0 y)

noncomputable def evalOdd (n : ℕ) (y : Fin (n+3) → ℝ) : ℝ :=
  ((1:ℝ)/3) * y 0 + oddTail n (Fin.cons 0 y)

lemma evalEven_measurable (n : ℕ) : Measurable (evalEven n) := by
  unfold evalEven evenTail
  fun_prop

lemma evalOdd_measurable (n : ℕ) : Measurable (evalOdd n) := by
  unfold evalOdd oddTail
  fun_prop

lemma eval_parts_bound (n : ℕ) : ∀ᵐ y ∂(Measure.pi (fun _ : Fin (n+3) => μ)),
    |evalEven n y| + |evalOdd n y| ≤ 1 := by
  filter_upwards [pi_ae_bounded (n+3)] with y hy
  let a : Fin (n+4) → ℝ := Fin.cons (0:ℝ) y
  have ha : ∀ i, |a i| ≤ 1 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [a]
    · simpa [a] using hy j
  have he := evenTail_bound n a ha
  have hb := oddTail_bound n a ha
  have h0 := hy 0
  unfold evalEven evalOdd
  have hsum := abs_add_le (((1:ℝ)/3) * y 0) (oddTail n (Fin.cons 0 y))
  rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/3)] at hsum
  nlinarith

lemma sign_region_lower (n : ℕ) :
    ENNReal.ofReal ((1:ℝ)/6) + ENNReal.ofReal ((1:ℝ)/4374) * (1/4 : ℝ≥0∞) ≤
      (μ.prod (Measure.pi (fun _ : Fin (n+3) => μ)))
      {p : ℝ × (Fin (n+3) → ℝ) |
        -|evalOdd n p.2| < p.1 + evalEven n p.2 ∧ p.1 + evalEven n p.2 < |evalOdd n p.2|} := by
  rw [measure_sign_region _ (evalEven n) (evalOdd n) (evalEven_measurable n)
    (evalOdd_measurable n) (eval_parts_bound n)]
  rw [lintegral_pi_split (n+2)]
  have heq : (∫⁻ p : ℝ × (Fin (n+2) → ℝ), ENNReal.ofReal |evalOdd n (Fin.cons p.1 p.2)|
      ∂(μ.prod (Measure.pi (fun _ : Fin (n+2) => μ)))) =
    ∫⁻ p : ℝ × (Fin (n+2) → ℝ), ENNReal.ofReal |((1:ℝ)/3)*p.1 + remainingOdd n p.2|
      ∂(μ.prod (Measure.pi (fun _ : Fin (n+2) => μ))) := by
    apply lintegral_congr
    intro p
    simp only [evalOdd, Fin.cons_zero, oddTail_cons, remainingOdd]
  rw [heq]
  exact odd_part_expected_lower n

lemma oddTail_head (n : ℕ) (x : ℝ) (y : Fin (n+3) → ℝ) :
    oddTail n (Fin.cons x y) = oddTail n (Fin.cons 0 y) := by
  unfold oddTail
  apply Finset.sum_congr rfl
  intro i hi
  have hge : 3 ≤ i.val := (Finset.mem_filter.mp hi).2.1
  revert hge
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · intro _; simp

lemma evenTail_head (n : ℕ) (x : ℝ) (y : Fin (n+3) → ℝ) :
    evenTail n (Fin.cons x y) = evenTail n (Fin.cons 0 y) := by
  unfold evenTail
  apply Finset.sum_congr rfl
  intro i hi
  have hge : 2 ≤ i.val := (Finset.mem_filter.mp hi).2.1
  revert hge
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · intro _; simp

lemma sign_implies_outside (n : ℕ) (x : ℝ) (y : Fin (n+3) → ℝ) (hx : x ≠ 0)
    (hs : -|evalOdd n y| < x + evalEven n y ∧ x + evalEven n y < |evalOdd n y|) :
    1 ≤ ((P (n+3) (Fin.cons x y)).roots.filter (fun z => 3 ≤ ‖z‖)).card := by
  let a : Fin (n+4) → ℝ := Fin.cons x y
  have h1 : (1 : Fin (n+4)) = Fin.succ (0 : Fin (n+3)) := by
    apply Fin.ext
    change 1 % (n+4) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have ha0 : a 0 = x := by simp [a]
  have ha1 : a 1 = y 0 := by rw [h1]; rfl
  have he : evenTail n a = evalEven n y := evenTail_head n x y
  have ho : oddTail n a = oddTail n (Fin.cons 0 y) := oddTail_head n x y
  have hqpos := Q_eval_pos n a
  have hqneg := Q_eval_neg n a
  rw [ha0, ha1, he, ho] at hqpos hqneg
  have hprod : (Q (n+3) a).eval (-((1:ℝ)/3)) * (Q (n+3) a).eval ((1:ℝ)/3) < 0 := by
    unfold evalOdd at hs
    rw [hqpos, hqneg]
    by_cases hO : 0 ≤ (1:ℝ)/3 * y 0 + oddTail n (Fin.cons 0 y)
    · rw [abs_of_nonneg hO] at hs
      nlinarith [hs.1, hs.2]
    · rw [abs_of_neg (lt_of_not_ge hO)] at hs
      nlinarith [hs.1, hs.2]
  obtain ⟨t, htl, htr, ht⟩ := real_root_of_sign_change (Q (n+3) a) ((1:ℝ)/3) (by norm_num) hprod
  have htbound : |t| < (1:ℝ)/3 := abs_lt.mpr ⟨htl, htr⟩
  apply root_outside (n+3) a
  · simpa [ha0] using hx
  · exact htbound
  · exact ht

lemma coefficient_nonzero_ae : ∀ᵐ x ∂μ, x ≠ 0 := by
  have hz : μ ({0} : Set ℝ) = 0 := by
    simp [μ, Measure.smul_apply]
  rw [ae_iff]
  simpa using hz

lemma expected_outside_lower (n : ℕ) :
    ENNReal.ofReal ((1:ℝ)/6) + ENNReal.ofReal ((1:ℝ)/4374) * (1/4 : ℝ≥0∞) ≤
    ∫⁻ a : Fin (n+4) → ℝ,
      (((P (n+3) a).roots.filter (fun z => (3:ℝ) ≤ ‖z‖)).card : ℝ≥0∞)
        ∂(Measure.pi (fun _ : Fin (n+4) => μ)) := by
  rw [lintegral_pi_split (n+3)]
  let ν := Measure.pi (fun _ : Fin (n+3) => μ)
  let s : Set (ℝ × (Fin (n+3) → ℝ)) :=
      {p | -|evalOdd n p.2| < p.1 + evalEven n p.2 ∧
        p.1 + evalEven n p.2 < |evalOdd n p.2|}
  have hs : MeasurableSet s := by
    exact (measurableSet_lt ((evalOdd_measurable n).comp measurable_snd).abs.neg
      (measurable_fst.add ((evalEven_measurable n).comp measurable_snd))).inter
      (measurableSet_lt (measurable_fst.add ((evalEven_measurable n).comp measurable_snd))
        ((evalOdd_measurable n).comp measurable_snd).abs)
  have hnonzero : ∀ᵐ p : ℝ × (Fin (n+3) → ℝ) ∂(μ.prod ν), p.1 ≠ 0 :=
    (measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae coefficient_nonzero_ae
  calc
    _ ≤ (μ.prod ν) s := sign_region_lower n
    _ = ∫⁻ p, s.indicator (fun _ => (1 : ℝ≥0∞)) p ∂(μ.prod ν) := by
      rw [lintegral_indicator_const hs]
      simp
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [hnonzero] with p hp
      by_cases h : p ∈ s
      · simp only [Set.indicator_of_mem h]
        exact_mod_cast sign_implies_outside n p.1 p.2 hp h
      · simp [h]

end OMA.P_mo_473163

open OMA.P_mo_473163 MeasureTheory Filter
open scoped ENNReal Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_473163.main) := by
  intro h
  have ht : Tendsto (fun n => expectedOutside n 3) atTop (𝓝 (ENNReal.ofReal ((1:ℝ)/6))) := by
    have := h.2 3 (by norm_num)
    norm_num at this ⊢
    exact this
  have hl : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((1:ℝ)/6) + ENNReal.ofReal ((1:ℝ)/4374) * (1/4 : ℝ≥0∞) ≤ expectedOutside n 3 := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    obtain ⟨k, hk⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    subst n
    simpa [expectedOutside, law, coefficientMeasure, outsideCount, randomPolynomial, μ, P] using expected_outside_lower k
  have hle := ge_of_tendsto ht hl
  have hlt : ENNReal.ofReal ((1:ℝ)/6) <
      ENNReal.ofReal ((1:ℝ)/6) + ENNReal.ofReal ((1:ℝ)/4374) * (1/4 : ℝ≥0∞) := by
    apply ENNReal.lt_add_right
    · simp
    · apply mul_ne_zero
      · exact ENNReal.ofReal_ne_zero_iff.mpr (by norm_num)
      · norm_num
  exact (not_le_of_gt hlt) hle

