import OMAStatements.S_mo_402829
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

namespace OMA.S_mo_402829

noncomputable section

-- Each coordinate is usually zero, with symmetric spikes of increasing amplitude.
private def q3 (k : ℕ) : ℝ := 4 ^ k
private def q13 (k : ℕ) : ℝ≥0 := (4 ^ k * (k + 1))⁻¹
private def q24 (k : ℕ) : ℝ := Real.sqrt (Real.sqrt (k + 1))
private def q21 (k : ℕ) : ℝ := Real.sqrt (q3 k * q24 k)
private def v (k : ℕ) : ℝ := q24 k / (k + 1)

private theorem q14 (k : ℕ) : 0 < q3 k := by unfold q3; positivity
private theorem q36 (k : ℕ) : 0 < q24 k := by unfold q24; positivity
private theorem q27 (k : ℕ) : 0 < q21 k := by
  exact Real.sqrt_pos.2 (mul_pos (q14 k) (q36 k))
private theorem q26 (k : ℕ) : q13 k ≤ 1 := by
  unfold q13
  have h₁ : (1 : ℝ≥0) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
  have h₂ : (1 : ℝ≥0) ≤ (k : ℝ≥0) + 1 :=
    le_add_of_nonneg_left (by positivity)
  exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le h₁ h₂)
private theorem q34 (k : ℕ) : (q13 k : ℝ) = (q3 k * (k + 1))⁻¹ := by
  simp [q13, q3]
private theorem q73 (k : ℕ) : q21 k ^ 2 = q3 k * q24 k :=
  Real.sq_sqrt (mul_nonneg (q14 k).le (q36 k).le)
private theorem q88 (k : ℕ) : q24 k ^ 2 = Real.sqrt (k + 1) :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

private def q8 (k : ℕ) : Measure ℝ :=
  (↑(q13 k / 2) : ℝ≥0∞) • Measure.dirac (q21 k) +
  (↑(q13 k / 2) : ℝ≥0∞) • Measure.dirac (-q21 k) +
  (↑(1 - q13 k) : ℝ≥0∞) • Measure.dirac 0

private instance q87 (k : ℕ) : IsProbabilityMeasure (q8 k) := by
  constructor
  simp only [q8, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem
    (Set.mem_univ _), smul_eq_mul, mul_one, ← ENNReal.coe_add, ENNReal.coe_eq_one]
  rw [add_halves, add_tsub_cancel_of_le (q26 k)]

private theorem q37 (k : ℕ) (g : ℝ → ℝ) : Integrable g (q8 k) := by
  unfold q8
  exact (((integrable_dirac (by simp)).smul_measure_nnreal).add_measure
    ((integrable_dirac (by simp)).smul_measure_nnreal)).add_measure ((integrable_dirac (by simp)).smul_measure_nnreal)

private theorem q18 (k : ℕ) (g : ℝ → ℝ) :
    ∫ x, g x ∂q8 k = ((q13 k : ℝ) / 2) * (g (q21 k) + g (-q21 k)) +
      (1 - (q13 k : ℝ)) * g 0 := by
  unfold q8
  have h (a : ℝ) (c : ℝ≥0) : Integrable g ((c : ℝ≥0∞) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure_nnreal
  rw [integral_add_measure ((h _ _).add_measure (h _ _)) (h _ _),
    integral_add_measure (h _ _) (h _ _)]
  simp only [integral_smul_measure, integral_dirac, ENNReal.coe_toReal, NNReal.coe_div,
    NNReal.coe_ofNat, NNReal.coe_sub (q26 k), NNReal.coe_one, smul_eq_mul]
  ring

private theorem q69 (k : ℕ) : q8 k {x | x ≠ 0} = q13 k := by
  have h := (q27 k).ne'
  have hs : MeasurableSet {x : ℝ | x ≠ 0} := (measurableSet_singleton (0 : ℝ)).compl
  simp [q8, hs, h]

private abbrev q28 := ℕ → ℝ
private abbrev q11 := ℕ → q28
private def q51 : Measure q28 := Measure.infinitePi q8
private instance : IsProbabilityMeasure q51 := by unfold q51; infer_instance
private def q0 : Measure q11 := Measure.infinitePi fun _ ↦ q51
private instance : IsProbabilityMeasure q0 := by unfold q0; infer_instance
private def q39 (j : ℕ) (ω : q11) : q28 := ω j
private def q30 (k : ℕ) (x : q28) : ℝ := x k
private def q1 (k j : ℕ) (ω : q11) : ℝ := ω j k

private theorem q22 (j : ℕ) : Measurable (q39 j) := measurable_pi_apply j
private theorem q12 (k : ℕ) : Measurable (q30 k) := measurable_pi_apply k
private theorem q7 (k j : ℕ) : Measurable (q1 k j) :=
  (q12 k).comp (q22 j)

private theorem q52 : iIndepFun q39 q0 :=
  iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id

private theorem q35 (j : ℕ) : HasLaw (q39 j) q51 q0 :=
  ⟨(q22 j).aemeasurable, Measure.infinitePi_map_eval _ j⟩

private theorem q53 (k : ℕ) : HasLaw (q30 k) (q8 k) q51 :=
  ⟨(q12 k).aemeasurable, Measure.infinitePi_map_eval _ k⟩

private theorem q40 (k j : ℕ) : HasLaw (q1 k j) (q8 k) q0 := by
  exact (q53 k).comp (q35 j)

private theorem q60 (k : ℕ) : iIndepFun (q1 k) q0 :=
  q52.comp (fun _ ↦ q30 k) (fun _ ↦ q12 k)

private theorem q63 (k : ℕ) : Integrable (q30 k) q51 :=
  by
  have h := q37 k id
  rw [← (q53 k).map_eq] at h
  exact h.comp_aemeasurable (q12 k).aemeasurable

private theorem q83 (k : ℕ) : ∫ x, q30 k x ∂q51 = 0 := by
  rw [(q53 k).integral_eq, q18]
  simp

private theorem q23 (k j : ℕ) (g : ℝ → ℝ) (hg : Measurable g) :
    ∫ ω, g (q1 k j ω) ∂q0 = ∫ z, g z ∂q8 k := by
  rw [← (q40 k j).map_eq, integral_map (q7 k j).aemeasurable hg.aestronglyMeasurable]

private theorem q41 (k j : ℕ) (g : ℝ → ℝ) (_hg : Measurable g) :
    Integrable (fun ω ↦ g (q1 k j ω)) q0 := by
  have h := q37 k g
  rw [← (q40 k j).map_eq] at h
  exact h.comp_aemeasurable (q7 k j).aemeasurable

private theorem q46 (k j : ℕ) : ∫ ω, q1 k j ω ∂q0 = 0 := by
  exact (q23 k j id measurable_id).trans (by rw [q18]; simp)

private theorem q74 (k j : ℕ) : ∫ ω, (q1 k j ω)^2 ∂q0 = v k := by
  rw [q23 k j (fun z ↦ z^2) (by fun_prop), q18]
  simp only [neg_sq, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, q34]
  rw [q73, v]
  field_simp [(q14 k).ne']
  ring

private theorem q90 (k j : ℕ) : ∫ ω, (q1 k j ω)^3 ∂q0 = 0 := by
  rw [q23 k j (fun z ↦ z^3) (by fun_prop), q18]
  ring

private theorem q89 (k j : ℕ) :
    ∫ ω, (q1 k j ω)^4 ∂q0 = q3 k / Real.sqrt (k + 1) := by
  rw [q23 k j (fun z ↦ z^4) (by fun_prop), q18]
  have h : q21 k ^ 4 = q3 k ^ 2 * Real.sqrt (k + 1) := by
    calc
      q21 k ^ 4 = (q21 k ^ 2)^2 := by ring
      _ = _ := by rw [q73, mul_pow, q88]
  have hs : 0 < Real.sqrt (k + 1 : ℝ) := by positivity
  have hsq : (Real.sqrt (k + 1 : ℝ))^2 = k + 1 := Real.sq_sqrt (by positivity)
  have hn : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk : q3 k ≠ 0 := (q14 k).ne'
  rw [show (-q21 k)^4 = q21 k ^ 4 by ring, h, q34]
  simp only [zero_pow (by decide : 4 ≠ 0), mul_zero, add_zero]
  field_simp [hs.ne', hn, hk]
  rw [hsq]
  ring

private def q6 (k n : ℕ) (ω : q11) : ℝ := ∑ j ∈ Finset.range n, q1 k j ω

private theorem q42 (k n : ℕ) : Measurable (q6 k n) :=
  Finset.measurable_fun_sum _ fun j _ ↦ q7 k j

private theorem q48 (k j : ℕ) :
    ∀ᵐ ω ∂q0, q1 k j ω = q21 k ∨ q1 k j ω = -q21 k ∨ q1 k j ω = 0 := by
  have h : ∀ᵐ a ∂q8 k, a = q21 k ∨ a = -q21 k ∨ a = 0 := by
    unfold q8
    rw [ae_add_measure_iff, ae_add_measure_iff]
    exact ⟨⟨Measure.ae_smul_measure (by simp [ae_dirac_eq]) _,
      Measure.ae_smul_measure (by simp [ae_dirac_eq]) _⟩,
      Measure.ae_smul_measure (by simp [ae_dirac_eq]) _⟩
  exact ((q40 k j).ae_iff (by fun_prop)).2 h

private theorem q61 (k : ℕ) : ∀ᵐ ω ∂q0, ∀ j, |q1 k j ω| ≤ q21 k := by
  refine ae_all_iff.2 fun j ↦ (q48 k j).mono ?_
  rintro ω (h | h | h) <;> simp [h, abs_of_pos (q27 k), (q27 k).le]

private theorem q84 (k n : ℕ) : ∀ᵐ ω ∂q0, |q6 k n ω| ≤ n * q21 k := by
  filter_upwards [q61 k] with ω hw
  exact (Finset.abs_sum_le_sum_abs ..).trans (by
    simpa using Finset.sum_le_sum (s := Finset.range n) fun j _ ↦ hw j)

private theorem q25 (k n a b : ℕ) (c : ℝ) :
    Integrable (fun ω ↦ c * (q6 k n ω)^a * (q1 k n ω)^b) q0 := by
  have hx := q42 k n
  have hy := q7 k n
  have hA := (q27 k).le
  refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop))
    (|c| * (n * q21 k)^a * (q21 k)^b) ?_
  filter_upwards [q84 k n, q61 k] with ω hω hv
  simp only [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hv n) _)
    (mul_nonneg (abs_nonneg _) (by positivity)) |>.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hω _) (abs_nonneg _))
      (by positivity))

private theorem q15 (k n a : ℕ) :
    Integrable (fun ω ↦ (q6 k n ω)^a) q0 := by
  simpa using q25 k n a 0 1

private theorem q75 (k n : ℕ) : ∫ ω, (q6 k n ω)^2 ∂q0 = n * v k := by
  induction n with
  | zero => simp [q6]
  | succ n ih =>
    have heq : (∑ j ∈ Finset.range n, q1 k j) = q6 k n := by
      ext ω; simp [q6, Finset.sum_apply]
    have hind := (q60 k).indepFun_finsetSum_of_notMem (q7 k)
      (s := Finset.range n) (i := n) (by simp)
    rw [heq] at hind
    have hm := hind.integral_fun_mul_eq_mul_integral (q42 k n).aestronglyMeasurable
      (q7 k n).aestronglyMeasurable
    have hi := q25 k n 1 1 2
    simp only [pow_one] at hi
    have expanded : (fun ω ↦ (q6 k (n+1) ω)^2) = fun ω ↦
        (q6 k n ω)^2 + 2 * (q6 k n ω * q1 k n ω) + (q1 k n ω)^2 := by
      funext ω; simp only [q6, Finset.sum_range_succ]; ring
    rw [expanded, integral_add, integral_add, integral_const_mul, hm, q46, q74, ih]
    · push_cast; ring
    · exact q15 k n 2
    · simpa [← mul_assoc] using hi
    · exact (q15 k n 2).add (by simpa [← mul_assoc] using hi)
    · exact q41 k n (fun z ↦ z^2) (by fun_prop)

private theorem q76 (k n : ℕ) :
    ∫ ω, (q6 k n ω)^4 ∂q0 ≤
      n * (q3 k / Real.sqrt (k + 1)) + 3 * n^2 * (v k)^2 := by
  induction n with
  | zero => simp [q6]
  | succ n ih =>
    let X := q6 k n
    let Y := q1 k n
    have hmX : Measurable X := q42 k n
    have hmY : Measurable Y := q7 k n
    have hind : IndepFun X Y q0 := by
      have heq : (∑ j ∈ Finset.range n, q1 k j) = X := by
        ext ω; simp [X, q6, Finset.sum_apply]
      rw [← heq]
      exact (q60 k).indepFun_finsetSum_of_notMem (q7 k)
        (s := Finset.range n) (i := n) (by simp)
    have hmul (a b : ℕ) : (∫ ω, (X ω)^a * (Y ω)^b ∂q0) =
        (∫ ω, (X ω)^a ∂q0) * (∫ ω, (Y ω)^b ∂q0) :=
      hind.integral_fun_comp_mul_comp (f := fun z ↦ z^a) (g := fun z ↦ z^b)
        hmX.aemeasurable hmY.aemeasurable (by fun_prop) (by fun_prop)
    have hi (a b : ℕ) (c : ℝ) :
        Integrable (fun ω ↦ c * ((X ω)^a * (Y ω)^b)) q0 := by
      simpa only [← mul_assoc] using q25 k n a b c
    have h1 := hi 3 1 4
    have h2 := hi 2 2 6
    have h3 := hi 1 3 4
    have h4 := q15 k n 4
    have h5 := q41 k n (fun z ↦ z^4) (by fun_prop)
    change Integrable (fun ω ↦ (X ω)^4) q0 at h4
    change Integrable (fun ω ↦ (Y ω)^4) q0 at h5
    have expanded : (fun ω ↦ (q6 k (n+1) ω)^4) = fun ω ↦
        (X ω)^4 + 4 * ((X ω)^3 * (Y ω)^1) + 6 * ((X ω)^2 * (Y ω)^2) +
          4 * ((X ω)^1 * (Y ω)^3) + (Y ω)^4 := by
      funext ω; dsimp [X, Y]; simp only [q6, Finset.sum_range_succ]; ring
    rw [expanded]
    have e1 := integral_add (((h4.add h1).add h2).add h3) h5
    have e2 := integral_add ((h4.add h1).add h2) h3
    have e3 := integral_add (h4.add h1) h2
    have e4 := integral_add h4 h1
    simp only [Pi.add_apply] at e1 e2 e3 e4
    rw [e1, e2, e3, e4]
    simp_rw [integral_const_mul, hmul, pow_one]
    dsimp [X, Y] at *
    rw [q46, q90, q74, q89, q75]
    push_cast
    linarith [sq_nonneg (v k)]

-- The scalar central limit theorem applies to every finite coordinate q2.
private def q2 (s : Finset ℕ) (a : ℕ → ℝ) (g : q28) : ℝ :=
  ∑ i ∈ s, a i * g i

private theorem q10 (s : Finset ℕ) (a : ℕ → ℝ) :
    Measurable (q2 s a) :=
  Finset.measurable_fun_sum _ fun k _ ↦ (q12 k).const_mul _

private def q31 (s : Finset ℕ) (a : ℕ → ℝ) : ℝ≥0 :=
  ∑ k ∈ s, (a k ^ 2).toNNReal * (v k).toNNReal

private theorem q67 (s : Finset ℕ) (a : ℕ → ℝ) :
    HasLaw (q2 s a) (gaussianReal 0 (q31 s a))
      (Measure.infinitePi fun k ↦ gaussianReal 0 (v k).toNNReal) := by
  classical
  let ν : Measure q28 := Measure.infinitePi fun k ↦ gaussianReal 0 (v k).toNNReal
  change HasLaw (q2 s a) _ ν
  have hmeas (k : ℕ) : Measurable (fun g : q28 ↦ a k * g k) := (q12 k).const_mul _
  have hind : iIndepFun (fun k (g : q28) ↦ a k * g k) ν :=
    iIndepFun_infinitePi (X := fun k x ↦ a k * x) (by fun_prop)
  have hterm (k : ℕ) : HasLaw (fun g : q28 ↦ a k * g k)
      (gaussianReal 0 ((a k ^ 2).toNNReal * (v k).toNNReal)) ν := by
    have hc : HasLaw (q30 k) (gaussianReal 0 (v k).toNNReal) ν :=
      ⟨(q12 k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
    have heq : (a k ^ 2).toNNReal = NNReal.mk (a k ^ 2) (sq_nonneg _) :=
      NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _))
    simpa [q30, heq] using gaussianReal_const_mul hc (a k)
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨(q10 _ _).aemeasurable, by
      have heq : q2 ∅ a = fun _ ↦ (0 : ℝ) := by ext; simp [q2]
      simp [heq, q31, gaussianReal_zero_var, Measure.map_const, ν]⟩
  | insert k s hks ih =>
    refine ⟨(q10 _ _).aemeasurable, ?_⟩
    have hi := hind.indepFun_finsetSum_of_notMem hmeas hks
    have he : (∑ j ∈ s, (fun g : q28 ↦ a j * g j)) = q2 s a := by
      ext g; simp [q2, Finset.sum_apply]
    rw [he] at hi
    have heq : q2 (insert k s) a = (fun g : q28 ↦ a k * g k) + q2 s a := by
      funext g; simp [q2, Finset.sum_insert hks]
    rw [heq, gaussianReal_add_gaussianReal_of_indepFun hi.symm (hterm k).map_eq ih.map_eq]
    simp [q31, Finset.sum_insert hks]

private theorem q62 (k j : ℕ) : MemLp (q1 k j) 2 q0 := by
  apply (memLp_two_iff_integrable_sq (q7 k j).aestronglyMeasurable).2
  exact q41 k j (fun z ↦ z^2) (by fun_prop)

private theorem q50 (k j : ℕ) : variance (q1 k j) q0 = v k := by
  rw [variance_eq_integral (q7 k j).aemeasurable, q46]
  simpa using q74 k j

private theorem q77 (s : Finset ℕ) (a : ℕ → ℝ) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ ∑ k ∈ s, a k * ((Real.sqrt n)⁻¹ * q6 k n ω)) atTop id
      (fun _ ↦ q0) (gaussianReal 0 (q31 s a)) := by
  let X (j : ℕ) (ω : q11) : ℝ := q2 s a (q39 j ω)
  have hXm (j : ℕ) : Measurable (X j) := (q10 s a).comp (q22 j)
  have hXi : iIndepFun X q0 := q52.comp (fun _ ↦ q2 s a)
    (fun _ ↦ q10 s a)
  have hXd (j : ℕ) : IdentDistrib (X j) (X 0) q0 q0 := by
    refine ⟨(hXm j).aemeasurable, (hXm 0).aemeasurable, ?_⟩
    change q0.map (q2 s a ∘ q39 j) = q0.map (q2 s a ∘ q39 0)
    rw [← Measure.map_map (q10 s a) (q22 j),
      ← Measure.map_map (q10 s a) (q22 0),
      (q35 j).map_eq, (q35 0).map_eq]
  have hXL (j : ℕ) : MemLp (X j) 2 q0 := by
    exact memLp_finsetSum s fun k _ ↦ (q62 k j).const_mul (a k)
  have hmean : ∫ ω, X 0 ω ∂q0 = 0 := by
    change (∫ ω, ∑ k ∈ s, a k * q1 k 0 ω ∂q0) = 0
    rw [integral_finsetSum s]
    · simp [integral_const_mul, q46]
    · exact fun k _ ↦ (q41 k 0 id measurable_id).const_mul _
  have hvar : (variance (X 0) q0).toNNReal = q31 s a := by
    have h_ind : iIndepFun (fun k ω ↦ a k * q1 k 0 ω) q0 := by
      have hl : iIndepFun (fun k (x : q28) ↦ a k * x k) q51 :=
        iIndepFun_infinitePi (X := fun k x ↦ a k * x) (by fun_prop)
      have hmeas : ∀ k, Measurable (fun x : q28 ↦ a k * x k) :=
        fun k ↦ (q12 k).const_mul _
      change iIndepFun (fun k ↦ (fun x : q28 ↦ a k * x k) ∘ q39 0) q0
      rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun k ↦
        (hmeas k).comp (q22 0))]
      change q0.map ((fun x : q28 ↦ fun k ↦ a k * x k) ∘ q39 0) =
        Measure.infinitePi (fun k ↦ q0.map ((fun x : q28 ↦ a k * x k) ∘ q39 0))
      rw [← Measure.map_map (measurable_pi_lambda _ hmeas) (q22 0), (q35 0).map_eq]
      simp_rw [← Measure.map_map (hmeas _) (q22 0), (q35 0).map_eq]
      exact hl.map_fun_eq_infinitePi_map hmeas
    have heq : X 0 = ∑ k ∈ s, (fun ω ↦ a k * q1 k 0 ω) := by
      ext ω; simp [X, q2, q39, q1]
    rw [heq, IndepFun.variance_sum
      (fun k _ ↦ (q62 k 0).const_mul (a k)) (fun _ _ _ _ h ↦ h_ind.indepFun h)]
    simp_rw [variance_const_mul, q50]
    apply NNReal.eq
    have hv (k : ℕ) : 0 ≤ v k := div_nonneg (q36 k).le (by positivity)
    rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (hv k))]
    simp [q31, NNReal.coe_mul, hv, sq_nonneg]
  have hY : HasLaw id (gaussianReal 0 (variance (X 0) q0).toNNReal)
      (gaussianReal 0 (q31 s a)) := by
    rw [hvar]; exact ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hCLT := tendstoInDistribution_inv_sqrt_mul_sum_sub hY (hXL 0) hXi hXd
  convert hCLT using 3
  rename_i n ω
  rw [hmean, mul_zero, sub_zero]
  simp only [X, q2, q6, q1, q39, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro _ _
  apply Finset.sum_congr rfl
  intro _ _
  ring

-- A weighted supremum bound puts the normalized processes in compact boxes.
private def q20 (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ (1 / 16 : ℝ)
private def q5 (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ (-5 / 4 : ℝ)

private theorem q38 (k : ℕ) : 1 ≤ q20 k :=
  Real.one_le_rpow (by exact le_add_of_nonneg_left (Nat.cast_nonneg k)) (by norm_num)

private theorem q32 (k : ℕ) : q24 k = ((k : ℝ) + 1) ^ (1 / 4 : ℝ) := by
  unfold q24
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  norm_num

private theorem q64 (k : ℕ) : q20 k ^ 4 = q24 k := by
  rw [q20, q32, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

private theorem q65 (k : ℕ) : q20 k ^ 4 * (v k)^2 = q5 k := by
  have h : 0 < (k : ℝ) + 1 := by positivity
  rw [q64, v, q32, q5, div_pow, ← Real.rpow_mul_natCast h.le,
    ← mul_div_assoc, ← Real.rpow_add h, ← Real.rpow_natCast ((k : ℝ) + 1) 2, ← Real.rpow_sub h]
  norm_num

private theorem q45 : Summable q5 := by
  change Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-5 / 4 : ℝ))
  simpa [Nat.cast_add] using (summable_nat_add_iff (f := fun n : ℕ ↦
    (n : ℝ) ^ (-5 / 4 : ℝ)) 1).2 (Real.summable_nat_rpow.2 (by norm_num))

private def q68 (M : ℝ) : Set (ℕ → ℝ) := Set.pi Set.univ fun k ↦ Icc (-(M / q20 k)) (M / q20 k)

private theorem q57 (M : ℝ) (x : ℕ → ℝ) : x ∈ q68 M ↔ ∀ k, |x k| ≤ M / q20 k := by
  simp [q68, abs_le, Pi.le_def, forall_and]

private def q58 (M : ℝ) (hM : 0 ≤ M) (x : q68 M) : lp (fun _ : ℕ ↦ ℝ) ∞ :=
  ⟨x.1, memℓp_infty ⟨M, fun _ ⟨k, hk⟩ ↦ hk ▸
    ((q57 M x.1).1 x.2 k).trans (div_le_self hM (q38 k))⟩⟩

private theorem q78 (M : ℝ) (hM : 0 ≤ M) :
    IsCompact (Set.range (q58 M hM)) := by
  have hb : IsCompact (q68 M) := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let hcompact : CompactSpace (q68 M) := isCompact_iff_compactSpace.1 hb
  apply isCompact_range
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hscale : Tendsto q20 atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hsmall := (hscale.const_div_atTop M).eventually
      (gt_mem_nhds (show 0 < ε / 4 by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsmall
  have hcoord (k : ℕ) : Continuous (fun y : q68 M ↦ y.1 k) :=
    (continuous_apply k).comp continuous_subtype_val
  have hev : ∀ᶠ y in 𝓝 x, ∀ k ∈ Finset.range N, |y.1 k - x.1 k| < ε/2 := by
    rw [eventually_all_finset]
    intro k _
    have hc : Tendsto (fun y : q68 M ↦ |y.1 k - x.1 k|) (𝓝 x) (𝓝 0) := by
      have ht := ((hcoord k).continuousAt (x := x)).sub
        (continuousAt_const (x := x) (y := x.1 k))
      have ht := ht.abs
      simpa only [ContinuousAt, Pi.sub_apply, sub_self, abs_zero] using ht
    exact hc.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity))
  filter_upwards [hev] with y hy
  rw [dist_eq_norm]
  refine (lp.norm_le_of_forall_le' (ε / 2) fun k ↦ ?_).trans_lt (by linarith)
  change |(y.1 k) - (x.1 k)| ≤ ε / 2
  by_cases hk : k < N
  · exact (hy k (Finset.mem_range.2 hk)).le
  · have hs : M / q20 k < ε / 4 := hN k (Nat.le_of_not_gt hk)
    have h1 := (q57 M _).1 x.2 k
    have h2 := (q57 M _).1 y.2 k
    have ht : |y.1 k - x.1 k| ≤ |y.1 k| + |x.1 k| := by
      simpa using abs_sub_le (y.1 k) 0 (x.1 k)
    linarith

private def q49 (M : ℝ) (n k : ℕ) : Set q11 :=
  {ω | M < |(Real.sqrt n)⁻¹ * q6 k n ω| * q20 k}

private theorem q79 (M : ℝ) (hM : 0 < M) (n : ℕ) (hn : 0 < n) (k : ℕ) :
    q0 (q49 M n k) ≤ ENNReal.ofReal ((q3 k / n + 3 * q5 k) / M^4) := by
  let f (ω : q11) := ((Real.sqrt n)⁻¹ * q6 k n ω * q20 k)^4
  have hpsum := q42 k n
  have hf : Measurable f := by fun_prop
  have hfn (ω : q11) : 0 ≤ f ω := by dsimp [f]; positivity
  have heq : f = fun ω ↦ (((Real.sqrt n)⁻¹)^4 * q20 k ^ 4) * (q6 k n ω)^4 := by
    funext ω; dsimp [f]; ring
  have hfi : Integrable f q0 := by rw [heq]; exact (q15 k n 4).const_mul _
  have hset : q49 M n k ⊆ {ω | ENNReal.ofReal (M^4) ≤ ENNReal.ofReal (f ω)} := by
    intro ω hw
    change ENNReal.ofReal _ ≤ ENNReal.ofReal _
    apply ENNReal.ofReal_le_ofReal
    have hsc : 0 ≤ q20 k := (zero_le_one.trans (q38 k))
    have h := pow_le_pow_left₀ hM.le (show M ≤ _ from (show M < _ from hw).le) 4
    simpa only [f, mul_pow, (show Even (4 : ℕ) by decide).pow_abs] using h
  refine (measure_mono hset).trans ((meas_ge_le_lintegral_div
    ((hf.ennreal_ofReal).aemeasurable) (ε := ENNReal.ofReal (M ^ 4))
      (ne_of_gt (ENNReal.ofReal_pos.2 (pow_pos hM _))) ENNReal.ofReal_ne_top).trans ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hfn), ← ENNReal.ofReal_div_of_pos
    (pow_pos hM _)]
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [heq, integral_const_mul]
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : ((Real.sqrt n)⁻¹)^4 = ((n : ℝ)^2)⁻¹ := by
    rw [inv_pow, show (Real.sqrt n)^4 = ((Real.sqrt n)^2)^2 by ring,
      Real.sq_sqrt hnR.le]
  rw [hs]
  refine (mul_le_mul_of_nonneg_left (q76 k n) (by positivity)).trans ?_
  have hr : q24 k ≤ Real.sqrt (k+1) := by
    rw [q32, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact le_add_of_nonneg_left (Nat.cast_nonneg k)) (by norm_num)
  calc
    _ = q3 k / n * (q20 k ^ 4 / Real.sqrt (k+1)) +
        3 * (q20 k ^ 4 * (v k)^2) := by field_simp
    _ ≤ _ := by
      rw [q65, q64]
      have h : q24 k / Real.sqrt (k+1) ≤ 1 :=
        (div_le_one (by positivity)).2 hr
      nlinarith [mul_le_mul_of_nonneg_left h (div_nonneg (q14 k).le (Nat.cast_nonneg n))]

private theorem q80 (M : ℝ) (hM : 0 ≤ M) (n k : ℕ) :
    q0 (q49 M n k) ≤ ENNReal.ofReal (n * (q3 k)⁻¹) := by
  have hset : q49 M n k ⊆ ⋃ j ∈ Finset.range n, {ω | q1 k j ω ≠ 0} := by
    intro ω hw
    by_contra! h
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at h
    have : q6 k n ω = 0 := Finset.sum_eq_zero h
    simp [q49, this, not_lt.mpr hM] at hw
  refine (measure_mono hset).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hm (j : ℕ) : q0 {ω | q1 k j ω ≠ 0} = q13 k := by
    rw [(q40 k j).measure_eq (show MeasurableSet {x : ℝ | x ≠ 0} from
      (measurableSet_singleton (0 : ℝ)).compl), q69]
  simp_rw [hm]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [q34, mul_inv]
  have h : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    (le_add_of_nonneg_left (Nat.cast_nonneg k))
  simpa using mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (inv_nonneg.2 (q14 k).le)) (Nat.cast_nonneg n)

-- Fourth moments control small-amplitude coordinates. A union bound controls large spikes.
private theorem q70 (M : ℕ) (hM : 0 < M) (n : ℕ) (hn : 0 < n) :
    q0 (⋃ k, q49 M n k) ≤ ENNReal.ofReal
      ((2 * M + 3 * (∑' k, q5 k)) / (M : ℝ)^4 + 2 / M) := by
  let m := Nat.log 4 (n * M)
  have hm1 : q3 m ≤ (n : ℝ) * M := by
    unfold q3 m
    exact_mod_cast Nat.pow_log_le_self 4 (Nat.mul_ne_zero hn.ne' hM.ne')
  have hm2 : (n : ℝ) * M < q3 (m + 1) := by
    unfold q3 m
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 4) (n * M)
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hunion : (⋃ k, q49 M n k) ⊆
      (⋃ k ∈ Finset.range (m+1), q49 M n k) ∪ (⋃ k, q49 M n (m+1+k)) := by
    intro ω hω
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hω
    by_cases h : k < m + 1
    · exact Or.inl (Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨Finset.mem_range.2 h, hk⟩⟩)
    · exact Or.inr (Set.mem_iUnion.2 ⟨k - (m+1), by
      rw [Nat.add_sub_of_le (show m + 1 ≤ k by omega)]; exact hk⟩)
  have hlow : q0 (⋃ k ∈ Finset.range (m+1), q49 M n k) ≤
      ENNReal.ofReal ((2 * M + 3 * (∑' k, q5 k)) / (M : ℝ)^4) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun k _ ↦
      q79 M hMr n hn k).trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by
      have hs := (q14 k).le
      unfold q5
      positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hsize : ∑ k ∈ Finset.range (m+1), q3 k ≤ 2 * q3 m := by
      simp only [q3]
      rw [geom_sum_eq (by norm_num : (4 : ℝ) ≠ 1), pow_succ]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) m]
    have hvar := q45.sum_le_tsum (Finset.range (m+1))
      (fun _ _ ↦ by unfold q5; positivity)
    have hs : (∑ k ∈ Finset.range (m+1), q3 k) / n ≤ 2 * M := by
      apply (div_le_iff₀ hnr).2
      linarith [hsize.trans (mul_le_mul_of_nonneg_left hm1 (by norm_num : (0 : ℝ) ≤ 2))]
    linarith
  have hhigh : q0 (⋃ k, q49 M n (m+1+k)) ≤ ENNReal.ofReal (2 / M) := by
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun k ↦
      q80 M hMr.le n (m+1+k)).trans ?_)
    have eqterm (k : ℕ) : (n : ℝ) * (q3 (m + 1 + k))⁻¹ =
        ((n : ℝ) / q3 (m+1)) * ((4:ℝ)⁻¹)^k := by
      simp only [q3, pow_add, div_eq_mul_inv, mul_inv, inv_pow]
      ring
    simp_rw [eqterm]
    have hm := (q14 (m+1)).le
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)]
    apply ENNReal.ofReal_le_ofReal
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    have hdiv : (n : ℝ) / q3 (m+1) ≤ 1 / M := by
      apply (div_le_div_iff₀ (q14 _) hMr).2
      simpa using hm2.le
    have hinv : 0 ≤ (1 : ℝ) / M := by positivity
    have he : ((1 : ℝ) - 4⁻¹)⁻¹ = 4 / 3 := by norm_num
    rw [he]
    calc
      _ ≤ (1 / (M : ℝ)) * (4 / 3) := mul_le_mul_of_nonneg_right hdiv (by norm_num)
      _ ≤ _ := by
        rw [show (2 : ℝ) / M = (1 / (M : ℝ)) * 2 by ring]
        exact mul_le_mul_of_nonneg_left (by norm_num) hinv
  refine (measure_mono hunion).trans ((measure_union_le _ _).trans ((add_le_add hlow hhigh).trans ?_))
  have ht : 0 ≤ ∑' k, q5 k := tsum_nonneg fun _ ↦ by unfold q5; positivity
  have hL : 0 ≤ (2 * M + 3 * (∑' k, q5 k)) / (M : ℝ)^4 :=
    div_nonneg (add_nonneg (by positivity) (mul_nonneg (by norm_num) ht)) (by positivity)
  have hU : 0 ≤ 2 / (M : ℝ) := by positivity
  rw [ENNReal.ofReal_add hL hU]

private theorem q71 :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set (lp (fun _ : ℕ ↦ ℝ) ∞), IsCompact K ∧
    ∀ n : ℕ, 1 ≤ n → q0 {ω | ¬ ∃ g ∈ K, ∀ i, g i = (Real.sqrt n)⁻¹ * q6 i n ω} < ε := by
  intro ε hε
  obtain ⟨δ, _, hδ, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hδr : 0 < δ := ENNReal.ofReal_pos.1 hδ
  let C : ℝ := 3 * ∑' k, q5 k
  have hlim : Tendsto (fun M : ℕ ↦ (2 * M + C) / (M : ℝ)^4 + 2 / M) atTop (𝓝 0) := by
    have h1 := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (2 : ℝ)
    have h3 := h1.comp (tendsto_pow_atTop (by decide : 3 ≠ 0))
    have h4 := (tendsto_const_div_atTop_nhds_zero_nat C).comp
      (tendsto_pow_atTop (by decide : 4 ≠ 0))
    have ht := (h3.add h4).add h1
    simp only [Function.comp_apply, Nat.cast_pow, zero_add] at ht
    refine ht.congr' ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)
    have hn : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    field_simp [hn]
  obtain ⟨M, hMpos, hMt⟩ : ∃ M : ℕ, 0 < M ∧ (2 * M + C) / (M : ℝ)^4 + 2 / M < δ := by
    exact ((eventually_gt_atTop 0).and (hlim.eventually (gt_mem_nhds hδr))).exists
  have hM : 0 ≤ (M : ℝ) := by positivity
  refine ⟨Set.range (q58 M hM), q78 M hM, fun n hn ↦ ?_⟩
  have hsub : {ω | ¬ ∃ g ∈ Set.range (q58 M hM),
        ∀ i, g i = (Real.sqrt n)⁻¹ * q6 i n ω} ⊆ ⋃ k, q49 M n k := by
    intro ω hω
    by_contra! hb
    let x (k : ℕ) := (Real.sqrt n)⁻¹ * q6 k n ω
    have hx : x ∈ q68 M := by
      refine (q57 M _).2 fun k ↦ (le_div_iff₀ ?_).2 ?_
      · exact zero_lt_one.trans_le (q38 k)
      · exact le_of_not_gt (fun hk ↦ hb (Set.mem_iUnion.2 ⟨k, hk⟩))
    exact hω ⟨q58 M hM ⟨x, hx⟩, Set.mem_range_self _, fun _ ↦ rfl⟩
  refine ((measure_mono hsub).trans (q70 M hMpos n hn)).trans_lt ?_
  exact (ENNReal.ofReal_lt_ofReal_iff hδr).2 hMt |>.trans hδε

-- Disjoint coordinates give independent events that a q8 occurs in a time block.
private def q9 (k : ℕ) : ℕ := 4^k
private def q4 (k : ℕ) : Set q11 :=
  {ω | ∃ j < q9 k, q1 k (j+3) ω ≠ 0}

private theorem q47 (k : ℕ) : MeasurableSet (q4 k) := by
  have heq : q4 k = ⋃ j ∈ Finset.range (q9 k), {ω | q1 k (j+3) ω ≠ 0} := by
    ext ω; simp [q4]
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun j _ ↦ (q7 k (j+3)) (measurableSet_singleton (0 : ℝ)).compl

private def q19 (k : ℕ) : Measure q28 := Measure.infinitePi fun _ ↦ q8 k
private instance (k : ℕ) : IsProbabilityMeasure (q19 k) := by
  unfold q19; infer_instance

private def q16 (ω : q11) (k j : ℕ) : ℝ := ω j k
private theorem q29 : Measurable q16 := by
  exact measurable_pi_lambda _ fun k ↦ measurable_pi_lambda _ fun j ↦ q7 k j

private theorem q33 : q0.map q16 = Measure.infinitePi q19 := by
  let uncurry := (MeasurableEquiv.curry ℕ ℕ ℝ).symm
  let swap := MeasurableEquiv.piCongrLeft (fun _ : ℕ × ℕ ↦ ℝ) (Equiv.prodComm ℕ ℕ)
  let curry := MeasurableEquiv.curry ℕ ℕ ℝ
  have heq : q16 = curry ∘ swap ∘ uncurry := rfl
  rw [heq, ← Measure.map_map curry.measurable (swap.measurable.comp uncurry.measurable),
    ← Measure.map_map swap.measurable uncurry.measurable]
  change Measure.map curry (Measure.map swap
    (Measure.map uncurry (Measure.infinitePi fun _ ↦ Measure.infinitePi q8))) = _
  rw [Measure.infinitePi_map_curry_symm (fun _ j ↦ q8 j)]
  have hswap := Measure.infinitePi_map_piCongrLeft (μ := fun p : ℕ × ℕ ↦ q8 p.1)
    (Equiv.prodComm ℕ ℕ)
  change Measure.map swap (Measure.infinitePi fun p : ℕ × ℕ ↦ q8 p.2) = _ at hswap
  rw [hswap]
  exact Measure.infinitePi_map_curry (fun k _ ↦ q8 k)

private theorem q54 (k : ℕ) :
    HasLaw (fun (ω : q11) j ↦ q1 k (j+3) ω) (q19 k) q0 := by
  have h : HasLaw (fun ω ↦ q16 ω k) (q19 k) q0 := by
    refine ⟨(measurable_pi_lambda _ fun j ↦ q7 k j).aemeasurable, ?_⟩
    change q0.map ((fun g : q11 ↦ g k) ∘ q16) = _
    rw [← Measure.map_map (measurable_pi_apply k) q29, q33,
      Measure.infinitePi_map_eval]
  have hshift : HasLaw (fun g : q28 ↦ fun j : ℕ ↦ g (j+3)) (q19 k) (q19 k) :=
    ⟨(measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _).aemeasurable,
      Measure.map_infinitePi_infinitePi_of_inj (f := fun j : ℕ ↦ j+3) (by intro a b h; dsimp at h; omega)⟩
  exact hshift.comp h

private theorem q81 : iIndepSet (fun k ↦ (q4 k)ᶜ) q0 := by
  let B (k : ℕ) : Set q28 := {g | ∃ j < q9 k, g (j+3) ≠ 0}
  have hB (k : ℕ) : MeasurableSet (B k) := by
    have eq (k : ℕ) : B k = ⋃ j ∈ Finset.range (q9 k), {g : q28 | g (j+3) ≠ 0} := by
      ext g; simp [B]
    rw [eq]
    exact Finset.measurableSet_biUnion _ fun j _ ↦ (q12 (j+3)) (measurableSet_singleton (0 : ℝ)).compl
  have hi : iIndepFun (fun k ω ↦ q16 ω k) q0 := by
    change iIndepFun (fun k ↦ (fun g : q11 ↦ g k) ∘ q16) q0
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun k ↦ (measurable_pi_apply k).comp q29)]
    change q0.map q16 = _
    rw [q33]
    congrm Measure.infinitePi fun k ↦ ?_
    change _ = q0.map ((fun g : q11 ↦ g k) ∘ q16)
    rw [← Measure.map_map (measurable_pi_apply k) q29, q33,
      Measure.infinitePi_map_eval]
  apply (iIndepSet_iff_meas_biInter (fun k ↦ (q47 k).compl)).2
  intro s
  exact hi.measure_inter_preimage_eq_mul s (sets := fun k ↦ (B k)ᶜ) (fun k _ ↦ (hB k).compl)

private theorem q82 (k : ℕ) :
    q0 (q4 k)ᶜ = ENNReal.ofReal ((1 - (q13 k : ℝ)) ^ q9 k) := by
  let s : Finset ℕ := Finset.range (q9 k)
  have heq : (q4 k)ᶜ =
      (fun (ω : q11) j ↦ q1 k (j+3) ω) ⁻¹' ((s : Set ℕ).pi fun _ ↦ {0}) := by
    ext ω; simp [q4, s, Set.mem_pi]
  have hs : MeasurableSet ((s : Set ℕ).pi fun _ ↦ ({0} : Set ℝ)) :=
    MeasurableSet.pi s.countable_toSet fun _ _ ↦ measurableSet_singleton _
  have hm := (q54 k).measure_eq
    (p := fun x ↦ x ∈ ((s : Set ℕ).pi fun _ ↦ ({0} : Set ℝ))) hs
  change q0 ((fun (ω : q11) j ↦ q1 k (j+3) ω) ⁻¹' _) = _ at hm
  rw [heq, hm, q19]
  change (Measure.infinitePi (fun _ : ℕ ↦ q8 k)) ((s : Set ℕ).pi (fun _ ↦ {0})) = _
  rw [Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton (0 : ℝ))]
  have hz : q8 k {0} = ↑(1 - q13 k) := by
    have h := (q27 k).ne'
    simp [q8, h]
  simp only [hz, Finset.prod_const, Finset.card_range, s, ← ENNReal.coe_pow]
  rw [← ENNReal.ofReal_coe_nnreal]
  simp [NNReal.coe_sub (q26 k)]

private theorem q85 (k : ℕ) : ENNReal.ofReal (1 / (k + 2 : ℝ)) ≤ q0 (q4 k) := by
  let q : ℝ := q13 k
  let N : ℕ := q9 k
  have hq : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by exact_mod_cast q26 k
  have hqN : (N : ℝ) * q = 1 / ((k : ℝ) + 1) := by
    change ((q9 k : ℕ) : ℝ) * (q13 k : ℝ) = _
    rw [q34, q9]
    push_cast
    change q3 k * (q3 k * ((k : ℝ) + 1))⁻¹ = _
    field_simp [(q14 k).ne']
  have hPow : (1 - q) ^ N ≤ (1 + (N : ℝ) * q)⁻¹ := by
    have hab : 1 - q ≤ (1 + q)⁻¹ := by
      rw [← one_div]
      apply (le_div_iff₀ (show 0 < 1+q by linarith)).2
      nlinarith [sq_nonneg q]
    calc
      _ ≤ ((1 + q)⁻¹)^N := pow_le_pow_left₀ (by linarith) hab _
      _ ≤ _ := by rw [inv_pow]; exact inv_anti₀ (by positivity) (one_add_mul_le_pow (by linarith) N)
  have heq : (1 + (N : ℝ) * q)⁻¹ = 1 - 1 / (k + 2 : ℝ) := by
    rw [hqN]
    field_simp; ring
  rw [heq] at hPow
  have hcompl := q82 k
  have hsum : q0 (q4 k) + q0 (q4 k)ᶜ = 1 := by
    rw [← measure_union disjoint_compl_right (q47 k).compl, Set.union_compl_self, measure_univ]
  have hsumR := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hcompl,
    ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.2 hq1) _), ENNReal.toReal_one] at hsumR
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2
  linarith

private theorem q43 (k : ℕ) :
    (q0 (q4 k)ᶜ).toReal ≤ ((k : ℝ) + 1) / (k + 2) := by
  have hsum : q0 (q4 k) + q0 (q4 k)ᶜ = 1 := by
    rw [← measure_union disjoint_compl_right (q47 k).compl, Set.union_compl_self, measure_univ]
  have hsumR := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hsumR
  have hm := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 (q85 k)
  rw [show ((k : ℝ) + 1) / (k + 2) = 1 - 1 / (k + 2) by field_simp; ring]
  linarith

-- The probabilities of avoiding all spikes in successive blocks are bounded by a
-- telescoping product that tends to zero.
private theorem q59 : ∀ᵐ ω ∂q0, ∃ᶠ k in atTop, ω ∈ q4 k := by
  simp only [frequently_atTop]
  refine ae_all_iff.2 fun K ↦ ae_iff.2 ?_
  let S : Set q11 := {ω | ¬ ∃ k, K ≤ k ∧ ω ∈ q4 k}
  change q0 S = 0
  have hprob (n : ℕ) : (q0 S).toReal ≤
      ∏ i ∈ Finset.range n, (((K + i : ℕ) : ℝ) + 1) / (((K + i : ℕ) : ℝ) + 2) := by
    have hs : S ⊆ ⋂ i ∈ Finset.range n, (q4 (K+i))ᶜ := by
      intro ω hw
      simp only [Set.mem_iInter, Set.mem_compl_iff]
      exact fun i _ hi ↦ hw ⟨K+i, by omega, hi⟩
    have h := ENNReal.toReal_mono (measure_ne_top q0 _) (measure_mono (μ := q0) hs)
    have hi := q81.precomp (g := fun i ↦ K+i) (by intro a b h; dsimp at h; omega)
    rw [show (⋂ i ∈ Finset.range n, (q4 (K+i))ᶜ) =
      ⋂ i ∈ Finset.range n, ((fun k ↦ (q4 k)ᶜ) ∘ (fun i ↦ K+i)) i from rfl,
      hi.meas_biInter, ENNReal.toReal_prod] at h
    exact h.trans (Finset.prod_le_prod (fun _ _ ↦ ENNReal.toReal_nonneg)
      (fun i _ ↦ q43 (K+i)))
  have telescopes (n : ℕ) :
      (∏ i ∈ Finset.range n, (((K + i : ℕ) : ℝ) + 1) / (((K + i : ℕ) : ℝ) + 2)) =
        ((K : ℝ) + 1) / ((K : ℝ) + n + 1) := by
    induction n with
    | zero => simp [div_self (show ((K : ℝ) + 1) ≠ 0 by positivity)]
    | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      push_cast
      field_simp
      ring
  have hlim : Tendsto (fun n : ℕ ↦ ((K : ℝ)+1) / ((K : ℝ)+n+1)) atTop (𝓝 0) := by
    apply Filter.Tendsto.const_div_atTop
    apply tendsto_atTop_add_const_right
    exact tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hn : (q0 S).toReal ≤ 0 := ge_of_tendsto hlim
    (Eventually.of_forall fun n ↦ (telescopes n) ▸ hprob n)
  exact ((ENNReal.toReal_eq_zero_iff _).1 (le_antisymm hn ENNReal.toReal_nonneg)).resolve_right
    (measure_ne_top _ _)

private def q17 (n : ℝ) : ℝ := Real.sqrt (2 * n * Real.log (Real.log n))

private theorem q44 {n : ℝ} (hn : 3 ≤ n) : 0 < Real.log (Real.log n) := by
  apply Real.log_pos
  exact (Real.lt_log_iff_exp_lt (by linarith)).2 (Real.exp_one_lt_three.trans_le hn)

private theorem q55 {n : ℝ} (hn : 3 ≤ n) : 0 < q17 n :=
  Real.sqrt_pos.2 (mul_pos (by linarith) (q44 hn))

private theorem q72 {n m : ℝ} (hn : 3 ≤ n) (hm : n ≤ m) :
    q17 n ≤ q17 m := by
  have hn0 : 0 < n := by linarith
  have hl : 0 < Real.log n := Real.log_pos (by linarith)
  unfold q17
  apply Real.sqrt_le_sqrt
  exact mul_le_mul (mul_le_mul_of_nonneg_left hm (by norm_num))
    (Real.log_le_log hl (Real.log_le_log hn0 hm)) (q44 hn).le (by linarith)

private theorem q66 (D : ℝ) (hD : 0 < D) :
    ∀ᶠ k in atTop, 2 * D * q17 (4 * q3 k) < q21 k := by
  have hroot : Tendsto q24 atTop atTop := by
    change Tendsto (fun k : ℕ ↦ q24 k) atTop atTop
    simp_rw [q32]
    exact (tendsto_rpow_atTop (by norm_num)).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  let A : ℝ := 32 * D^2
  have hA : 0 < A := by dsimp [A]; positivity
  have hLog := (isLittleO_log_rpow_atTop (r := 1/4) (by norm_num)).comp_tendsto
    (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hLog2 := Asymptotics.isLittleO_iff.1 hLog (show 0 < 1 / (3*A) by positivity)
  have hconst := (tendsto_atTop.1 hroot) (3 * A * |Real.log (Real.log 4)|)
  filter_upwards [hLog2, hconst] with k hk hc
  change ‖Real.log ((k : ℝ) + 1)‖ ≤ 1 / (3 * A) * ‖((k : ℝ) + 1) ^ (1/4 : ℝ)‖ at hk
  rw [← q32, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (q36 k)] at hk
  have hsmall : A * |Real.log ((k : ℝ)+1)| ≤ q24 k / 3 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).2
    rw [one_div, inv_mul_eq_div] at hk
    have he := (le_div_iff₀ (show 0 < 3*A by positivity)).1 hk
    linarith
  have hsmall' : A * |Real.log (Real.log 4)| ≤ q24 k / 3 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).2
    linarith
  have hlogeq : Real.log (Real.log (4 * q3 k)) =
      Real.log ((k : ℝ) + 1) + Real.log (Real.log 4) := by
    rw [show 4 * q3 k = (4:ℝ)^(k+1) from by simp [q3, pow_succ, mul_comm], Real.log_pow,
      Real.log_mul (by positivity) (Real.log_pos (by norm_num) |>.ne')]
    push_cast; rfl
  have hsmall'' : A * Real.log (Real.log (4 * q3 k)) < q24 k := by
    rw [hlogeq, mul_add]
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (Real.log ((k : ℝ)+1))) hA.le,
      mul_le_mul_of_nonneg_left (le_abs_self (Real.log (Real.log 4))) hA.le, q36 k]
  have hm : (3 : ℝ) ≤ 4 * q3 k := by
    have h : 1 ≤ q3 k := one_le_pow₀ (by norm_num)
    linarith
  have hs : 0 ≤ 2 * (4 * q3 k) * Real.log (Real.log (4 * q3 k)) :=
    mul_nonneg (by positivity) (q44 hm).le
  apply (sq_lt_sq₀ (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (q27 k).le).1
  change (2 * D * Real.sqrt (2 * (4 * q3 k) * Real.log (Real.log (4 * q3 k)))) ^ 2 < q21 k ^ 2
  rw [q73, mul_pow, Real.sq_sqrt hs]
  have hj := mul_lt_mul_of_pos_left hsmall'' (q14 k)
  dsimp [A] at hj
  linarith

-- A bound on partial sums would bound each individual increment by two such sums.
private theorem q86 (ω : q11) (hsupport : ∀ k j,
    q1 k j ω = q21 k ∨ q1 k j ω = -q21 k ∨ q1 k j ω = 0)
    (hfreq : ∃ᶠ k in atTop, ω ∈ q4 k) :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n → ∀ k, |q6 k n ω| / q17 n ≤ C := by
  rintro ⟨C, hC⟩
  let D := |C| + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hCD : C ≤ D := by dsimp [D]; linarith [le_abs_self C]
  obtain ⟨k, hk, hg⟩ := (hfreq.and_eventually (q66 D hD)).exists
  obtain ⟨j, hj, hv⟩ := hk
  let n := j + 3
  have hn : 3 ≤ n := by dsimp [n]; omega
  have hn1 : 3 ≤ n + 1 := by omega
  have hsz : 1 ≤ q9 k := by unfold q9; exact one_le_pow₀ (by decide)
  have hnsize : n+1 ≤ 4 * q9 k := by dsimp [n]; omega
  have hnmax : ((n + 1 : ℕ) : ℝ) ≤ 4 * q3 k := by
    unfold q3; exact_mod_cast hnsize
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1R : (3 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn1
  have hb (r : ℕ) (hr : 3 ≤ r) (hrmax : (r : ℝ) ≤ 4 * q3 k) :
      |q6 k r ω| ≤ D * q17 (4 * q3 k) := by
    have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr
    calc
      _ ≤ C * q17 r := (div_le_iff₀ (q55 hrR)).1 (hC r hr k)
      _ ≤ D * q17 r := mul_le_mul_of_nonneg_right hCD (q55 hrR).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (q72 hrR hrmax) hD.le
  have he : q1 k n ω = q6 k (n+1) ω - q6 k n ω := by
    simp [q6, Finset.sum_range_succ]
  have htotal : |q1 k n ω| ≤ 2 * D * q17 (4 * q3 k) := by
    rw [he, sub_eq_add_neg]
    have ht := abs_add_le (q6 k (n+1) ω) (-q6 k n ω)
    rw [abs_neg] at ht
    have hbn := hb n hn (le_trans (by exact_mod_cast Nat.le_succ n) hnmax)
    have hbn1 := hb (n+1) hn1 hnmax
    linarith
  rcases hsupport k n with heq | heq | heq
  · rw [heq, abs_of_pos (q27 k)] at htotal
    exact hg.not_ge htotal
  · rw [heq, abs_neg, abs_of_pos (q27 k)] at htotal
    exact hg.not_ge htotal
  · exact hv heq

private theorem q56 (n : ℕ) (ω : q11) (k : ℕ) :
    empiricalSum q51 q30 q39 n ω k = q6 k n ω := by
  simp only [empiricalSum, q83, sub_zero]
  rfl

private theorem counterexample : ¬ (type_of% @main) := by
  intro h
  have hD : IsDonsker q0 (empiricalSum q51 q30 q39) := by
    unfold IsDonsker
    simp_rw [q56]
    exact ⟨q71, Measure.infinitePi (fun k ↦ gaussianReal 0 (v k).toNNReal),
      inferInstance, fun s a ↦ ⟨q31 s a, q67 s a, q77 s a⟩⟩
  have result := h q51 q0 q30 q39 q63 q52 q35 hD
  simp_rw [q56] at result
  have hsup : ∀ᵐ ω ∂q0, ∀ k j,
      q1 k j ω = q21 k ∨ q1 k j ω = -q21 k ∨ q1 k j ω = 0 :=
    ae_all_iff.2 fun k ↦ ae_all_iff.2 (q48 k)
  have hfalse : ∀ᵐ ω ∂q0, False := by
    filter_upwards [result, hsup, q59] with ω hω hs hf
    exact q86 ω hs hf hω
  exact (IsProbabilityMeasure.ne_zero (μ := q0)) (by simpa using hfalse)

end

end OMA.S_mo_402829

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402829.main) :=
  OMA.S_mo_402829.counterexample
