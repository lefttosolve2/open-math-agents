import OMAStatements.S_mo_410457

section

/-!
# MathOverflow 410457: worst-case entropy-constrained scalar quantization

Source question: https://mathoverflow.net/questions/410457

`ScalarQuantization.q53` characterizes the parameter regime in
which no variance-one distribution maximizes the q41 error.
`ScalarQuantization.q43` gives the value of the supremum.
This file uses Mathlib from revision 0df444a360ea and Lean 4.33.1. It includes
the strict binary construction, the finite dyadic lower bound, and the
optimization and attainment theorems. Quantizers are measurable, deterministic
nearest-codeword selectors; the entropy is evaluated in bits including ties
according to the chosen selector.
-/

/-!
# Strict improvement by two symmetric reconstruction points

For a real-valued random variable of variance one, expand around its mean `c` and
choose the offset `s = E |X-c|`. The reconstruction below is deterministic even
at `x=c`. Binary output entropy is measured in bits. Its argument below is the actual mass of the
lower reconstruction label; the complementary outcome is the upper label.
-/

open MeasureTheory ProbabilityTheory Filter

namespace ScalarQuantization

/-- Reconstruct from the side of the threshold; ties select the upper value. -/
noncomputable def q1 (c s x : ℝ) := if x < c then c - s else c + s

/-- Shannon entropy of a binary output with probabilities `p` and `1-p` in bits. -/
noncomputable def q3 (p : ℝ) : ℝ := Real.binEntropy p / Real.log 2

theorem q2 (p : ℝ) : q3 p ≤ 1 := by
  unfold q3
  exact (div_le_one (Real.log_pos (by norm_num))).mpr Real.binEntropy_le_log_two

theorem q4 (c s x : ℝ) : (x - q1 c s x)^2 = (|x-c|-s)^2 := by
  by_cases h : x < c
  · rw [q1, if_pos h, abs_of_neg (sub_neg.mpr h)]; ring
  · rw [q1, if_neg h, abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))]; ring

theorem q5 {c s x : ℝ} (hs : 0 ≤ s) :
    (x-q1 c s x)^2 = min ((x-(c-s))^2) ((x-(c+s))^2) := by
  by_cases h : x < c
  · rw [q1, if_pos h, min_eq_left]
    nlinarith [mul_nonneg (sub_nonneg.mpr h.le) hs]
  · rw [q1, if_neg h, min_eq_right]
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) hs]

theorem q6 {c s x : ℝ} (hs : 0 < s) :
    q1 c s x = c-s ↔ x < c := by
  by_cases h : x < c
  · simp [q1, h]
  · have hn : c+s ≠ c-s := by linarith
    simp [q1, h, hn]

/-- An arbitrary real source on a probability space. The reconstruction is
measurable, nearest among its at most `k` available cells, within entropy budget,
and has error `1-s² < 1`. -/
theorem q7 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hm : Measurable X) (hv : variance X μ = 1)
    {k : ℕ} (hk : 2 ≤ k) {H : ℝ} (hH : 1 ≤ H) :
    let c := ∫ ω, X ω ∂μ
    let s := ∫ ω, |X ω-c| ∂μ
    0 < s ∧ (c-s < c+s) ∧ ({c-s, c+s} : Finset ℝ).card ≤ k ∧
    Measurable (fun ω => q1 c s (X ω)) ∧
    (∀ ω, q1 c s (X ω) ∈ ({c-s,c+s} : Finset ℝ)) ∧
    (∀ ω, (X ω - q1 c s (X ω))^2 = min ((X ω-(c-s))^2) ((X ω-(c+s))^2)) ∧
    q3 (μ.real {ω | q1 c s (X ω) = c-s}) ≤ H ∧
    (∫ ω, (X ω - q1 c s (X ω))^2 ∂μ) = 1-s^2 ∧ 1-s^2 < 1 := by
  classical
  dsimp only
  let c := ∫ ω, X ω ∂μ
  let Y := fun ω => |X ω - c|
  let s := ∫ ω, Y ω ∂μ
  have hX : MemLp X 2 μ := memLp_two_of_variance_ne_zero hm.aestronglyMeasurable (by rw [hv]; norm_num)
  have hZ : MemLp (fun ω => X ω - c) 2 μ := hX.sub (memLp_const c)
  have hY : MemLp Y 2 μ := by simpa only [Y, Real.norm_eq_abs] using hZ.norm
  have hYsq : (∫ ω, (Y ω)^2 ∂μ) = 1 := by
    simpa only [Y, sq_abs, c] using (variance_eq_integral hm.aemeasurable).symm.trans hv
  have hsnonneg : 0 ≤ s := integral_nonneg (fun ω => abs_nonneg _)
  have hs : 0 < s := by
    by_contra! h
    have he : (∫ ω, Y ω ∂μ) = 0 := le_antisymm h hsnonneg
    have hae := (integral_eq_zero_iff_of_nonneg (f := Y) (fun ω => abs_nonneg _)
      (hY.integrable (by norm_num))).mp he
    have zero : (∫ ω, (Y ω)^2 ∂μ) = 0 := by
      calc (∫ ω, (Y ω)^2 ∂μ) = ∫ _, (0:ℝ) ∂μ := by
             apply integral_congr_ae
             filter_upwards [hae] with ω hω
             change Y ω = 0 at hω
             simp [hω]
           _ = 0 := by simp
    linarith
  have hd : (∫ ω, (X ω-q1 c s (X ω))^2 ∂μ) = 1 - s^2 := by
    calc _ = ∫ ω, (Y ω-s)^2 ∂μ := by simp_rw [q4]; rfl
         _ = variance Y μ := (variance_eq_integral hY.aemeasurable).symm
         _ = _ := by rw [variance_eq_sub hY]; change (∫ ω, (Y ω)^2 ∂μ) - s^2 = _; rw [hYsq]
  have hcard : ({c-s, c+s} : Finset ℝ).card ≤ 2 := by
    calc _ ≤ ({c+s} : Finset ℝ).card + 1 := Finset.card_insert_le ..
         _ = 2 := by simp
  refine ⟨hs, by linarith, hcard.trans hk, ?_, ?_, fun _ => q5 hs.le,
    (q2 _).trans hH, hd, by nlinarith [sq_pos_of_pos hs]⟩
  · exact Measurable.ite (measurableSet_lt hm measurable_const) measurable_const measurable_const
  · intro ω; unfold q1; split <;> simp_all


end ScalarQuantization

/-!
# A finite family approaching the worst-case scalar quantization error

At q12 j=0,...,M-1 put equal masses 1/(2 M a²) at +a and -a, a=2^(j+1),
and put the remaining mass at zero. The finite expectation below works on all
functions. Any reconstruction taking values in a codebook Q, regardless of the
assignment rule or entropy budget, has expected squared error ≥ 1−3|Q|/(2M).
-/

open Finset

namespace DyadicQuantization

noncomputable def q12 (j : ℕ) : ℝ := 2^(j+1)
noncomputable def q13 (M j : ℕ) : ℝ := 1/(2*(M:ℝ)*(q12 j)^2)
noncomputable def q14 (M : ℕ) : ℝ := 1 - ∑ j ∈ range M, 2 * q13 M j
noncomputable def q15 (M : ℕ) (f : ℝ → ℝ) : ℝ :=
  q14 M * f 0 + ∑ j ∈ range M, q13 M j * (f (q12 j) + f (-q12 j))

private theorem q8 (j : ℕ) : 0 < q12 j := by unfold q12; positivity
private theorem q9 (j : ℕ) : 1 ≤ q12 j := one_le_pow₀ (by norm_num) 
private theorem q10 (j : ℕ) : q12 (j+1) = 2*q12 j := by simp [q12,pow_succ,mul_comm]

theorem atomWeight_nonneg (M j : ℕ) : 0 ≤ q13 M j := by unfold q13; positivity

theorem zeroWeight_nonneg {M : ℕ} (hm : 0 < M) : 0 ≤ q14 M := by
  have hM : 0 < (M:ℝ) := by exact_mod_cast hm
  have each (j : ℕ) : 2*q13 M j ≤ 1/(M:ℝ) := by
    have ha := q9 j
    have hsq : 1 ≤ (q12 j)^2 := by nlinarith
    unfold q13
    rw [le_div_iff₀ hM]
    field_simp [hM.ne', (q8 j).ne']
    nlinarith [mul_le_mul_of_nonneg_left hsq hM.le]
  have h := Finset.sum_le_sum (s := range M) (fun j _ => each j)
  unfold q14
  have hsum : (∑ _j ∈ range M, 1/(M:ℝ)) = 1 := by simp [hM.ne']
  linarith

theorem q16 (M : ℕ) : q15 M (fun _ => 1) = 1 := by
  simp only [q15, q14, mul_one, one_add_one_eq_two, mul_comm (q13 M _)]
  ring

theorem q17 (M : ℕ) : q15 M id = 0 := by simp [q15]

theorem q18 {M : ℕ} (hm : 0 < M) : q15 M (fun x => (x - q15 M id)^2) = 1 := by
  rw [q17]
  have hM : (M:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have w (j : ℕ) : q13 M j * ((q12 j)^2 + (q12 j)^2) = 1/(M:ℝ) := by
    unfold q13; field_simp [hM, (q8 j).ne']; ring
  simp [q15, w, hM]

private noncomputable def gain (u x : ℝ) := max (2*u*x-u^2) 0
private noncomputable def q31 (t : ℝ) := max (2*t-t^2) 0
private noncomputable def q30 (t : ℝ) := 3 - (max (3-2*t) 0)^2/3

private theorem pot_mono : Monotone q30 := by
  intro x y hxy
  have h : max (3-2*y) 0 ≤ max (3-2*x) 0 := max_le_max_right _ (by linarith)
  have hsq := sq_le_sq₀ (le_max_right _ _) (le_max_right _ _) |>.mpr h
  unfold q30; linarith

private theorem q28 {t : ℝ} (h : 0 ≤ t) : 0 ≤ q30 t := by
  have hh := pot_mono h
  norm_num [q30] at hh ⊢; exact hh

private theorem q29 (t : ℝ) : q30 t ≤ 3 := by unfold q30; nlinarith [sq_nonneg (max (3-2*t) 0)]

/-- A single q12 pays at most the decrease in a bounded potential. -/
private theorem q32 {t : ℝ} (ht : 0 ≤ t) : q31 t ≤ q30 t - q30 (t/2) := by
  by_cases h2 : 2 ≤ t
  · have hn : 2*t-t^2 ≤ 0 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr h2)]
    rw [q31,max_eq_right hn]; exact sub_nonneg.mpr (pot_mono (by linarith))
  · have hphi : 0 ≤ 2*t-t^2 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr (le_of_not_ge h2))]
    unfold q31 q30
    rw [max_eq_left hphi,max_eq_left (show 0 ≤ 3-2*(t/2) by linarith)]
    by_cases h3 : 0 ≤ 3-2*t
    · rw [max_eq_left h3]; nlinarith
    · rw [max_eq_right (le_of_not_ge h3)]; nlinarith [sq_nonneg (2*t-3)]

private theorem q11 (u : ℝ) (M : ℕ) :
    ∑ j ∈ range M, q31 (|u|/q12 j) ≤ 3 := by
  have partial_bound : ∀ m : ℕ, (∑ j ∈ range m, q31 (|u|/q12 j)) ≤
      q30 (|u|/q12 0) - q30 (|u|/q12 m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hh := q32 (div_nonneg (abs_nonneg u) (q8 m).le)
      have shift : |u|/q12 (m+1) = (|u|/q12 m)/2 := by rw [q10]; ring
      rw [Finset.sum_range_succ,shift]; linarith
  have h := partial_bound M
  have h0 := q29 (|u|/q12 0)
  have h1 := q28 (div_nonneg (abs_nonneg u) (q8 M).le)
  linarith

/-- Of the two atoms of opposite signs, at most the one with the sign of u
can improve upon zero reconstruction. -/
private theorem q33 {a : ℝ} (ha : 0 < a) (u : ℝ) :
    gain u a + gain u (-a) = a^2 * q31 (|u|/a) := by
  have hpos : 0 ≤ a^2 := sq_nonneg _
  unfold gain q31
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu, max_eq_right (show 2*u*(-a)-u^2 ≤ 0 by nlinarith [mul_nonneg hu ha.le, sq_nonneg u]), add_zero]
    rw [mul_max_of_nonneg _ _ hpos, mul_zero]
    congr 1; field_simp [ha.ne']
  · rw [abs_of_neg (lt_of_not_ge hu), max_eq_right (show 2*u*a-u^2 ≤ 0 by nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hu) ha.le, sq_nonneg u]), zero_add]
    rw [mul_max_of_nonneg _ _ hpos, mul_zero]
    congr 1; field_simp [ha.ne']

private theorem q34 {M : ℕ} (hm : 0 < M) (u : ℝ) :
    (∑ j ∈ range M, q13 M j * (gain u (q12 j) + gain u (-q12 j))) ≤ 3/(2*(M:ℝ)) := by
  have hM : 0 < (M:ℝ) := by exact_mod_cast hm
  have eqn (j : ℕ) : q13 M j * (gain u (q12 j) + gain u (-q12 j)) =
      (1/(2*(M:ℝ))) * q31 (|u|/q12 j) := by
    rw [q33 (q8 j)]; unfold q13
    field_simp [hM.ne', (q8 j).ne']
  simp_rw [eqn]
  rw [← Finset.mul_sum]
  calc _ ≤ (1/(2*(M:ℝ)))*3 := mul_le_mul_of_nonneg_left (q11 u M) (by positivity)
       _ = _ := by ring

/-- Any assignment into Q, including the nearest-codeword assignment with any
deterministic tie convention, has this error bound. -/
theorem q35 {M : ℕ} (hm : 0 < M) (Q : Finset ℝ) (r : ℝ → ℝ)
    (hr : ∀ x, r x ∈ Q) : 1-3*(Q.card:ℝ)/(2*(M:ℝ)) ≤ q15 M (fun x => (x-r x)^2) := by
  have point (x : ℝ) : x^2 - (x-r x)^2 ≤ ∑ u ∈ Q, gain u x := by
    calc _ = 2*r x*x - (r x)^2 := by ring
         _ ≤ gain (r x) x := le_max_left ..
         _ ≤ _ := Finset.single_le_sum (f := fun u => gain u x) (fun u _ => le_max_right ..) (hr x)
  have pair (j : ℕ) : q13 M j * ((q12 j)^2 + (-q12 j)^2) -
      q13 M j * (((q12 j)-r (q12 j))^2 + ((-q12 j)-r (-q12 j))^2) ≤
      ∑ u ∈ Q, q13 M j * (gain u (q12 j) + gain u (-q12 j)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (atomWeight_nonneg M j)
    linarith [point (q12 j),point (-q12 j)]
  have total := Finset.sum_le_sum (s := range M) (fun j _ => pair j)
  rw [Finset.sum_sub_distrib,Finset.sum_comm] at total
  have cap := Finset.sum_le_sum (s := Q) (fun u _ => q34 hm u)
  have norm : (∑ j ∈ range M, q13 M j * ((q12 j)^2+(-q12 j)^2)) = 1 := by
    simpa [q15,q17] using q18 hm
  have origin : 0 ≤ q14 M * (0-r 0)^2 := mul_nonneg (zeroWeight_nonneg hm) (sq_nonneg _)
  rw [norm] at total
  have hc : (∑ _u ∈ Q, 3/(2*(M:ℝ))) = 3*(Q.card:ℝ)/(2*(M:ℝ)) := by simp; ring
  rw [hc] at cap; unfold q15; linarith


end DyadicQuantization

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace DyadicQuantization

private noncomputable def q19 (w x : ℝ) : Measure ℝ := ENNReal.ofReal w • Measure.dirac x

noncomputable def q26 (M : ℕ) : Measure ℝ := q19 (q14 M) 0 +
  ∑ j ∈ range M, (q19 (q13 M j) (q12 j) + q19 (q13 M j) (-q12 j))

private theorem q20 (f : ℝ → ℝ) (w x : ℝ) : Integrable f (q19 w x) :=
  (integrable_dirac (f := f) (a := x) (by finiteness)).smul_measure ENNReal.ofReal_ne_top

private theorem q21 (f : ℝ → ℝ) {w : ℝ} (hw : 0 ≤ w) (x : ℝ) :
    (∫ a, f a ∂(q19 w x)) = w*f x := by
  simp [q19,integral_smul_measure,ENNReal.toReal_ofReal hw]

/-- Every real-valued function is integrable on this finite atomic q26. -/
theorem q22 (M : ℕ) (f : ℝ → ℝ) : Integrable f (q26 M) := by
  apply Integrable.add_measure (q20 ..)
  apply integrable_finsetSum_measure.mpr
  exact fun _ _ => (q20 ..).add_measure (q20 ..)

/-- The finite sums give the Bochner integral under the specified atomic q26. -/
theorem q23 {M : ℕ} (hm : 0 < M) (f : ℝ → ℝ) :
    (∫ x, f x ∂(q26 M)) = q15 M f := by
  have integr (j : ℕ) : Integrable f
      (q19 (q13 M j) (q12 j) + q19 (q13 M j) (-q12 j)) :=
    (q20 ..).add_measure (q20 ..)
  rw [q26, integral_add_measure (q20 ..) (integrable_finsetSum_measure.mpr (fun j _ => integr j)),
    integral_finsetSum_measure (fun j _ => integr j), q21 _ (zeroWeight_nonneg hm)]
  unfold q15
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_add_measure (q20 ..) (q20 ..),
    q21 _ (atomWeight_nonneg ..), q21 _ (atomWeight_nonneg ..),mul_add]

theorem q24 {M : ℕ} (hm : 0 < M) : IsProbabilityMeasure (q26 M) := by
  apply isProbabilityMeasure_iff_real.mpr
  simpa using (q23 hm (fun _ => 1)).trans (q16 M)

theorem q25 {M : ℕ} (hm : 0 < M) : variance id (q26 M) = 1 := by
  rw [variance_eq_integral aemeasurable_id, q23 hm]
  change q15 M (fun x => (x - ∫ a, id a ∂(q26 M))^2) = 1
  rw [q23 hm id]
  exact q18 hm

/-- For each fixed maximum number of codewords there are variance-one sources
with error arbitrarily close to 1 from below, simultaneously for all assignments.
Since this includes all nearest-codeword assignments satisfying any entropy bound,
the same lower bound holds for those quantizers. -/
theorem q27 (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ variance id μ = 1 ∧
      ∀ Q : Finset ℝ, Q.card ≤ k → ∀ r : ℝ → ℝ, (∀ x, r x ∈ Q) →
        1-ε < ∫ x, (x-r x)^2 ∂μ := by
  obtain ⟨M,hM⟩ := exists_nat_gt (3*(k:ℝ)/(2*ε))
  have hMpos : 0 < (M:ℝ) := lt_of_le_of_lt (by positivity) hM
  have hMN : 0 < M := by exact_mod_cast hMpos
  refine ⟨q26 M, q24 hMN, q25 hMN, ?_⟩
  intro Q hk r hr
  rw [q23 hMN]
  apply lt_of_lt_of_le _ (q35 hMN Q r hr)
  have hk' : (Q.card:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hc := (div_lt_iff₀ (show 0 < 2*ε by positivity)).mp hM
  have hs : 3*(Q.card:ℝ)/(2*(M:ℝ)) < ε := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  linarith


end DyadicQuantization

/-!
# Supremum for entropy-constrained nearest-codeword quantization

A quantizer is a Borel measurable choice of a nearest word from a nonempty finite
set. The entropy is the Shannon entropy in bits of its actual output labels.
For finite k≥1 and H≥0 the supremum over variance-one real laws is one. For
k≥2 and H≥1 every individual q26 has strictly smaller q41 distortion.
For H<1 the symmetric two-point q26 attains the supremum, and for k=1 every
variance-one q26 attains it. The last theorem unifies these cases.
-/

open MeasureTheory ProbabilityTheory Finset Set

namespace ScalarQuantization

/-- Finite-output Shannon entropy. Mathlib takes `negMulLog 0 = 0`. -/
noncomputable def q36 (μ : Measure ℝ) (Q : Finset ℝ) (r : ℝ → ℝ) : ℝ :=
  (∑ u ∈ Q, Real.negMulLog (μ.real {x | r x = u})) / Real.log 2

def q37 (μ : Measure ℝ) (k : ℕ) (H : ℝ) (Q : Finset ℝ) (r : ℝ → ℝ) : Prop :=
  Q.Nonempty ∧ Q.card ≤ k ∧ Measurable r ∧ (∀ x, r x ∈ Q) ∧
    (∀ x, ∀ u ∈ Q, (x-r x)^2 ≤ (x-u)^2) ∧ q36 μ Q r ≤ H

def q39 (μ : Measure ℝ) (k : ℕ) (H : ℝ) : Set ℝ :=
  {d | ∃ Q r, q37 μ k H Q r ∧ d = ∫ x, (x - r x)^2 ∂μ}

noncomputable def q41 (μ : Measure ℝ) (k : ℕ) (H : ℝ) := sInf (q39 μ k H)

def q42 (k : ℕ) (H : ℝ) : Set ℝ :=
  {d | ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ variance id μ = 1 ∧ d = q41 μ k H}

theorem q38 (μ : Measure ℝ) (k : ℕ) (H : ℝ) : BddBelow (q39 μ k H) := by
  refine ⟨0, ?_⟩; rintro d ⟨Q,r,_,rfl⟩
  exact integral_nonneg (fun _ => sq_nonneg _)

private theorem constant_available (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {k : ℕ} (hk : 1 ≤ k) {H : ℝ} (hH : 0 ≤ H) : variance id μ ∈ q39 μ k H := by
  classical
  let c : ℝ := ∫ x, id x ∂μ
  refine ⟨{c}, fun _ => c, ?_, variance_eq_integral aemeasurable_id⟩
  refine ⟨by simp, by simpa, measurable_const, by simp, ?_, ?_⟩
  · intro x u hu; simpa using (Finset.mem_singleton.mp hu ▸ le_refl ((x-u)^2))
  · simpa [q36] using hH

/-- A singleton at the mean obeys any nonnegative entropy budget. -/
theorem q40 (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {k : ℕ} (hk : 1 ≤ k) {H : ℝ} (hH : 0 ≤ H) : q41 μ k H ≤ variance id μ :=
  csInf_le (q38 ..) (constant_available μ hk hH)

/-- The supremum equals one for every finite positive k and nonnegative H. -/
theorem q43 {k : ℕ} (hk : 1 ≤ k) {H : ℝ} (hH : 0 ≤ H) :
    sSup (q42 k H) = 1 := by
  have nonempty : (q42 k H).Nonempty := by
    exact ⟨_, DyadicQuantization.q26 1, DyadicQuantization.q24 (by decide),
      DyadicQuantization.q25 (by decide), rfl⟩
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt nonempty
  · rintro _ ⟨μ, hμ, hv, rfl⟩
    let _ := hμ
    exact (q40 μ hk hH).trans_eq hv
  · intro b hb
    let ε : ℝ := (1-b)/2
    have he : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨μ,hμ,hv,lower⟩ := DyadicQuantization.q27 k he
    let _ := hμ
    refine ⟨q41 μ k H, ⟨μ,hμ,hv,rfl⟩, ?_⟩
    apply lt_of_lt_of_le (b := 1-ε) (by dsimp [ε]; linarith)
    apply le_csInf ⟨_, constant_available μ hk hH⟩
    rintro _ ⟨Q,r,had,rfl⟩
    exact (lower Q had.2.1 r had.2.2.2.1).le

theorem q44 (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) {s : ℝ} (hs : 0 < s) :
    q36 μ {c-s,c+s} (q1 c s) =
      q3 (μ.real {x | q1 c s x = c-s}) := by
  classical
  have diff : c-s ≠ c+s := by linarith
  have evt : {x | q1 c s x = c+s} = {x | q1 c s x = c-s}ᶜ := by
    ext x; change (q1 c s x = c+s) ↔ ¬ q1 c s x = c-s
    rw [q6 hs]; by_cases h : x < c <;> simp [q1, h, diff]
  have meas : MeasurableSet {x | q1 c s x = c-s} := by
    simp only [q6 hs]; exact measurableSet_lt measurable_id measurable_const
  simp [q36, diff, evt, probReal_compl_eq_one_sub meas,
    q3, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

/-- At entropy budget at least one bit and at least two allowed words,
no variance-one distribution attains the worst-case supremum. -/
theorem q45 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hv : variance id μ = 1)
    {k : ℕ} (hk : 2 ≤ k) {H : ℝ} (hH : 1 ≤ H) : q41 μ k H < 1 := by
  classical
  let c := ∫ x, id x ∂μ
  let s := ∫ x, |id x-c| ∂μ
  obtain ⟨hs,hcs,hcard,meas,mem,close,ent,herr,hlt⟩ := q7 μ id measurable_id hv hk hH
  have had : q37 μ k H {c-s,c+s} (q1 c s) := by
    refine ⟨by simp,hcard,meas,mem,?_,(q44 μ c hs).le.trans ent⟩
    intro x u hu
    rw [q5 hs.le]
    rcases Finset.mem_insert.mp hu with rfl | h
    · exact min_le_left ..
    · obtain rfl := Finset.mem_singleton.mp h; exact min_le_right ..
  apply lt_of_le_of_lt (csInf_le (q38 μ k H) (show 1-s^2 ∈ q39 μ k H from
    ⟨_, _, had, herr.symm⟩)) hlt


/-- A one-word code recovers the same real number for every input. -/
theorem q46 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hv : variance id μ = 1)
    {H : ℝ} (hH : 0 ≤ H) : q41 μ 1 H = 1 := by
  apply le_antisymm ((q40 μ (by decide) hH).trans_eq hv)
  apply le_csInf ⟨_, constant_available μ (by decide) hH⟩
  rintro _ ⟨Q,r,had,rfl⟩
  let c := r 0
  have eqn (x : ℝ) : r x = c := Finset.card_le_one.mp had.2.1 _ (had.2.2.2.1 x) _ (had.2.2.2.1 0)
  have hX := memLp_two_of_variance_ne_zero (μ := μ) (X := id) measurable_id.aestronglyMeasurable (by rw [hv]; norm_num)
  have hy : MemLp (fun x : ℝ => x-c) 2 μ := hX.sub (memLp_const c)
  have hvar := variance_sub_const (μ := μ) (X := id) measurable_id.aestronglyMeasurable c
  change variance (fun x : ℝ => x-c) μ = variance id μ at hvar
  rw [hv, variance_eq_sub hy] at hvar
  change (∫ x, (x-c)^2 ∂μ) - (∫ x, x-c ∂μ)^2 = 1 at hvar
  simp_rw [eqn]
  nlinarith [sq_nonneg (∫ x, x-c ∂μ)]

/-- Uniform probability on the two values −1 and +1. -/
noncomputable def q47 : Measure ℝ :=
  ENNReal.ofReal (1/2) • Measure.dirac (-1) + ENNReal.ofReal (1/2) • Measure.dirac 1

private theorem q48 (f : ℝ → ℝ) : (∫ x, f x ∂q47) = (f (-1) + f 1)/2 := by
  have hi (t : ℝ) : Integrable f (ENNReal.ofReal (1/2) • Measure.dirac t) :=
    (integrable_dirac (f := f) (a := t) (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  rw [q47,integral_add_measure (hi _) (hi _)]
  simp [integral_smul_measure]; ring

instance : IsProbabilityMeasure q47 := by
  apply isProbabilityMeasure_iff_real.mpr
  simpa using q48 (fun _ => 1)

theorem q49 : variance id q47 = 1 := by
  rw [variance_eq_integral aemeasurable_id, q48 id, q48]; norm_num

private theorem q59 (Q : Finset ℝ) (r : ℝ → ℝ) (hm : Measurable r)
    (hL : r (-1) ∈ Q) (hR : r 1 ∈ Q) (hd : r (-1) ≠ r 1) : q36 q47 Q r = 1 := by
  classical
  have prob (u : ℝ) : q47.real {x | r x = u} =
      ((if r (-1) = u then 1 else 0) + (if r 1 = u then 1 else 0))/2 := by
    have hs : MeasurableSet {x | r x = u} := hm (measurableSet_singleton u)
    rw [← integral_indicator_one hs, q48]
    simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
  let L := Real.negMulLog ((2:ℝ)⁻¹)
  have term (u : ℝ) : Real.negMulLog (q47.real {x | r x = u}) =
      (if u = r (-1) then L else 0) + (if u = r 1 then L else 0) := by
    rw [prob]
    by_cases h₁ : u = r (-1) <;> by_cases h₂ : u = r 1 <;> simp_all [eq_comm, L]
  have mass : L+L = Real.log 2 := by
    rw [← Real.binEntropy_two_inv, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    norm_num [L]
  unfold q36
  simp_rw [term]
  rw [Finset.sum_add_distrib]
  simp [hL, hR, mass]; norm_num

/-- For entropy budgets below one bit the Rademacher q26 attains the supremum. -/
theorem q50 {k : ℕ} (hk : 1 ≤ k) {H : ℝ} (h0 : 0 ≤ H) (h1 : H < 1) :
    q41 q47 k H = 1 := by
  apply le_antisymm ((q40 q47 hk h0).trans_eq q49)
  apply le_csInf ⟨_, constant_available q47 hk h0⟩
  rintro _ ⟨Q,r,had,rfl⟩
  have eqn : r (-1) = r 1 := by
    by_contra hd
    have e := q59 Q r had.2.2.1 (had.2.2.2.1 _) (had.2.2.2.1 _) hd
    linarith [had.2.2.2.2.2]
  rw [q48,eqn]
  nlinarith [sq_nonneg (r 1)]


/-- The set of maximizing probability laws in the question. -/
def q51 (k : ℕ) (H : ℝ) : Set (Measure ℝ) :=
  {μ | IsProbabilityMeasure μ ∧ variance id μ = 1 ∧
    IsGreatest (q42 k H) (q41 μ k H)}

theorem q52 {k : ℕ} (hk : 1 ≤ k) {H : ℝ} (hH : 0 ≤ H) (μ : Measure ℝ) :
    μ ∈ q51 k H ↔ IsProbabilityMeasure μ ∧ variance id μ = 1 ∧ q41 μ k H = 1 := by
  constructor
  · rintro ⟨hm,hv,hg⟩
    exact ⟨hm,hv,hg.csSup_eq.symm.trans (q43 hk hH)⟩
  · rintro ⟨hm,hv,hj⟩
    refine ⟨hm,hv, ⟨⟨μ,hm,hv,rfl⟩, ?_⟩⟩
    rintro _ ⟨ν, hν, hV, rfl⟩
    let _ := hν
    exact (q40 ν hk hH).trans_eq (hV.trans hj.symm)

/-- For finite k≥1 and H≥0 the argmax is empty exactly in the regime k≥2 and H≥1. -/
theorem q53 {k : ℕ} (hk : 1 ≤ k) {H : ℝ} (hH : 0 ≤ H) :
    q51 k H = ∅ ↔ 2 ≤ k ∧ 1 ≤ H := by
  constructor
  · intro empty
    by_contra h
    have member : q47 ∈ q51 k H := by
      apply (q52 hk hH _).mpr
      refine ⟨inferInstance, q49, ?_⟩
      by_cases h2 : 2 ≤ k
      · exact q50 hk hH (lt_of_not_ge fun one => h ⟨h2,one⟩)
      · obtain rfl : k = 1 := by omega
        exact q46 _ q49 hH
    rw [empty] at member
    exact member
  · rintro ⟨h2, h1⟩
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro μ hmem
    obtain ⟨prob,hv,he⟩ := (q52 hk hH μ).mp hmem
    let _ := prob
    exact (q45 μ hv h2 h1).ne he


end ScalarQuantization
end

section

open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped ENNReal
namespace ScalarQuantization

def q54 (μ : Measure ℝ) (H : ℝ) : Prop :=
  ∀ t : ℝ, μ {t} = 0 → 0 < μ.real (Iio t) → μ.real (Iio t) < 1 →
    H < q3 (μ.real (Iio t))

private theorem q55 {μ : Measure ℝ} {A : Set ℝ} (h : 0 < μ.real A) :
    0 < μ A := by
  by_contra! hz
  have e := le_antisymm hz bot_le
  simp [Measure.real,e] at h

/-- A nontrivial q19-free cut within budget yields a strictly better two-level code,
even when its threshold differs from the mean. -/
theorem q56 (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hv : variance id μ = 1) {k : ℕ} (hk : 2 ≤ k) {H t : ℝ}
    (ht : μ {t} = 0) (hl : 0 < μ.real (Iio t)) (hr : μ.real (Iio t) < 1)
    (hH : q3 (μ.real (Iio t)) ≤ H) : q41 μ k H < 1 := by
  classical
  let Z := fun x : ℝ => x-t
  let Y := fun x : ℝ => |Z x|
  let m := ∫ x, Z x ∂μ
  let s := ∫ x, Y x ∂μ
  have hX := memLp_two_of_variance_ne_zero (μ:=μ) (X:=id) measurable_id.aestronglyMeasurable (by rw [hv]; norm_num)
  have hZ : MemLp Z 2 μ := hX.sub (memLp_const t)
  have hY : MemLp Y 2 μ := by simpa only [Y, Real.norm_eq_abs] using hZ.norm
  have hZi := hZ.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hYi := hY.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have lmass := q55 hl
  have rmass : 0 < μ (Ioi t) := by
    apply q55
    have e := probReal_compl_eq_one_sub (μ:=μ) (s:=Iio t) measurableSet_Iio
    rw [compl_Iio] at e
    change 0 < (μ (Ioi t)).toReal
    rw [measure_congr (Ioi_ae_eq_Ici' ht)]
    change 0 < μ.real (Ici t)
    linarith
  have h₁ : 0 < ∫ x, (Y x-Z x) ∂μ := by
    apply (integral_pos_iff_support_of_nonneg (fun x => sub_nonneg.mpr (le_abs_self _)) (hYi.sub hZi)).mpr
    apply lt_of_lt_of_le lmass (measure_mono _)
    intro x hx
    have hneg : Z x < 0 := sub_neg.mpr hx
    change |Z x|-Z x ≠ 0
    rw [abs_of_neg hneg]; linarith
  have h₂ : 0 < ∫ x, (Y x+Z x) ∂μ := by
    apply (integral_pos_iff_support_of_nonneg (fun x => by change 0 ≤ |Z x|+Z x; linarith [neg_le_abs (Z x)]) (hYi.add hZi)).mpr
    apply lt_of_lt_of_le rmass (measure_mono _)
    intro x hx
    have hpos : 0 < Z x := sub_pos.mpr hx
    change |Z x|+Z x ≠ 0
    rw [abs_of_pos hpos]; linarith
  rw [integral_sub hYi hZi] at h₁
  rw [integral_add hYi hZi] at h₂
  change 0 < s-m at h₁; change 0 < s+m at h₂
  have hs : 0 < s := by linarith
  have varZ : variance Z μ = 1 := (variance_sub_const (X:=id) (μ:=μ) measurable_id.aestronglyMeasurable t).trans hv
  rw [variance_eq_sub hZ] at varZ
  change (∫ x, (Z x)^2 ∂μ) - m^2 = 1 at varZ
  have err : (∫ x, (x-q1 t s x)^2 ∂μ) = 1+m^2-s^2 := by
    calc _ = ∫ x, (Y x-s)^2 ∂μ := by simp_rw [q4]; rfl
         _ = variance Y μ := (variance_eq_integral hY.aemeasurable).symm
         _ = _ := by
           rw [variance_eq_sub hY]
           change (∫ x, (|Z x|)^2 ∂μ)-s^2 = _
           simp_rw [sq_abs]; linarith
  have had : q37 μ k H {t-s,t+s} (q1 t s) := by
    refine ⟨by simp, ?_, Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const,
      ?_, ?_, ?_⟩
    · exact (Finset.card_insert_le ..).trans (by simpa using hk)
    · intro x; unfold q1; split <;> simp
    · intro x u hu; rw [q5 hs.le]
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact min_le_left ..
      · obtain rfl := Finset.mem_singleton.mp hu; exact min_le_right ..
    · rw [q44 μ t hs]
      have eqn : {x | q1 t s x = t-s} = Iio t := by ext x; exact q6 hs
      simpa only [eqn] using hH
  have contains : 1+m^2-s^2 ∈ q39 μ k H := ⟨_, _, had, err.symm⟩
  apply lt_of_le_of_lt (csInf_le (q38 μ k H) contains)
  nlinarith [mul_pos h₁ h₂]

/-- Necessary threshold condition for a maximizing q26 with at least two words. -/
theorem q57 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hv : variance id μ = 1)
    {k : ℕ} (hk : 2 ≤ k) {H : ℝ} (opt : q41 μ k H = 1) : q54 μ H := by
  intro t ht hl hr
  by_contra! h
  exact (q56 μ hv hk ht hl hr h).ne opt

end ScalarQuantization
end

section

open MeasureTheory ProbabilityTheory Finset Set
namespace ScalarQuantization

theorem q58 (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ → ℝ) (hr : Measurable r)
    (A : Finset ℝ) : μ.real {x | r x ∈ A} = ∑ u ∈ A, μ.real {x | r x = u} := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    have s : {x | r x ∈ insert a A} = {x | r x = a} ∪ {x | r x ∈ A} := by ext; simp
    have dis : Disjoint {x | r x = a} {x | r x ∈ A} := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      exact ha (hx ▸ hy)
    rw [s,measureReal_union dis (hr A.measurableSet),ih,Finset.sum_insert ha]

private theorem q60 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog (a+b) ≤ Real.negMulLog a + Real.negMulLog b := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  rcases hb.eq_or_lt with rfl | hb
  · simp
  have l := Real.log_le_log ha (le_add_of_nonneg_right hb.le)
  have r := Real.log_le_log hb (le_add_of_nonneg_left ha.le)
  simp only [Real.negMulLog_eq_neg]
  nlinarith [mul_le_mul_of_nonneg_left l ha.le,mul_le_mul_of_nonneg_left r hb.le]

private theorem entropy_merge_many {ι : Type*} (A : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Real.negMulLog (∑ i ∈ A, w i) ≤ ∑ i ∈ A, Real.negMulLog (w i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (q60 (hw a) (Finset.sum_nonneg (fun i _ => hw i))).trans (add_le_add (le_refl _) ih)

/-- Grouping any subset of the labels yields a binary q26 of at most the original entropy. -/
theorem q61 (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ → ℝ) (hr : Measurable r)
    (Q A : Finset ℝ) (hA : A ⊆ Q) (hQ : ∀ x, r x ∈ Q) :
    q3 (μ.real {x | r x ∈ A}) ≤ q36 μ Q r := by
  classical
  let w (u : ℝ) := μ.real {x | r x = u}
  have hw (u : ℝ) : 0 ≤ w u := ENNReal.toReal_nonneg
  have whole : ∑ u ∈ Q, w u = 1 := by
    rw [show (∑ u ∈ Q, w u) = μ.real {x | r x ∈ Q} from (q58 μ r hr Q).symm]
    simp [hQ]
  have splitMass : (∑ u ∈ Q \ A, w u) + ∑ u ∈ A, w u = 1 := (Finset.sum_sdiff hA).trans whole
  have splitEntropy := Finset.sum_sdiff (f:=fun u => Real.negMulLog (w u)) hA
  unfold q3 q36
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, q58 μ r hr A]
  change Real.negMulLog (∑ u ∈ A, w u) + Real.negMulLog (1-∑ u ∈ A, w u) ≤ _
  rw [show 1-(∑ u ∈ A,w u) = ∑ u ∈ Q \ A,w u by linarith]
  linarith [entropy_merge_many A w hw,entropy_merge_many (Q\A) w hw]

/-- Binary entropy increases up to one half. -/
theorem q62 {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    q3 a ≤ q3 b := by
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  exact Real.binEntropy_strictMonoOn.monotoneOn ⟨ha, by linarith⟩ ⟨ha.trans hab, by linarith⟩ hab

end ScalarQuantization
end

section

open MeasureTheory Set

namespace ScalarQuantization

theorem q63 (μ : Measure ℝ) [IsFiniteMeasure μ] {a b : ℝ} (hab : a<b) :
    ∃ t ∈ Ioo a b, μ {t} = 0 := by
  have hc : Set.Countable {t : ℝ | 0<μ {t}} :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun _ => measurableSet_singleton _) (by
      intro x y hxy
      simpa using hxy)
  have hd : Dense ({t : ℝ | 0<μ {t}}ᶜ) := hc.dense_compl ℝ
  obtain ⟨t,hc',ht⟩ := hd.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr hab)
  exact ⟨t,ht,by simpa using hc'⟩

theorem q64 (μ : Measure ℝ) [IsFiniteMeasure μ] {b : ℝ}
    (h : 0 < μ (Iio b)) : ∃ t<b, μ {t} = 0 ∧ 0 < μ (Iio t) := by
  have lab : Iio b = ⋃ q : {q : ℚ // (q:ℝ)<b}, Iio (q.val:ℝ) := by
    ext x
    simp only [mem_Iio,mem_iUnion]
    constructor
    · intro hx
      obtain ⟨q,hq,hqb⟩ := exists_rat_btwn hx
      exact ⟨⟨q,hqb⟩,hq⟩
    · rintro ⟨q,hq⟩
      exact hq.trans q.property
  have hh : ∃ q : {q : ℚ // (q:ℝ)<b}, 0<μ (Iio (q.val:ℝ)) := by
    by_contra! hn
    have hz : ∀ q : {q : ℚ // (q:ℝ)<b}, μ (Iio (q.val:ℝ)) = 0 :=
      fun q => le_antisymm (hn q) bot_le
    rw [lab,measure_iUnion_null hz] at h
    exact (lt_irrefl _) h
  obtain ⟨q,hq⟩ := hh
  obtain ⟨t,ht,ht0⟩ := q63 μ q.property
  exact ⟨t,ht.2,ht0,lt_of_lt_of_le hq (measure_mono (Iio_subset_Iio ht.1.le))⟩

theorem q65 (μ : Measure ℝ) [IsFiniteMeasure μ] {b : ℝ}
    (h : 0 < μ (Ioi b)) : ∃ t>b, μ {t} = 0 ∧ 0 < μ (Ioi t) := by
  have lab : Ioi b = ⋃ q : {q : ℚ // b<(q:ℝ)}, Ioi (q.val:ℝ) := by
    ext x
    simp only [mem_Ioi, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨q,hbq,hqx⟩ := exists_rat_btwn hx
      exact ⟨⟨q,hbq⟩,hqx⟩
    · rintro ⟨q,hq⟩
      exact q.property.trans hq
  have hh : ∃ q : {q : ℚ // b<(q:ℝ)}, 0<μ (Ioi (q.val:ℝ)) := by
    by_contra! hn
    have hz : ∀ q : {q : ℚ // b<(q:ℝ)}, μ (Ioi (q.val:ℝ)) = 0 :=
      fun q => le_antisymm (hn q) bot_le
    rw [lab,measure_iUnion_null hz] at h
    exact (lt_irrefl _) h
  obtain ⟨q,hq⟩ := hh
  obtain ⟨t,ht,ht0⟩ := q63 μ q.property
  exact ⟨t,ht.1,ht0,lt_of_lt_of_le hq (measure_mono (Ioi_subset_Ioi ht.2.le))⟩

end ScalarQuantization
end

section
open MeasureTheory ProbabilityTheory Set Filter

namespace ScalarQuantization

/-- Positive mass above the mean cannot be balanced if there is no mass below. -/
theorem q66 (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : Integrable (id : ℝ → ℝ) μ) {b : ℝ}
    (hc : (∫ x : ℝ, x ∂μ) ≤ b) (hp : 0<μ (Ioi b)) : 0<μ (Iio b) := by
  by_contra! hn
  have hge : ∀ᵐ x ∂μ, b≤x := by
    rw [ae_iff]
    simp only [not_le]
    convert le_antisymm hn bot_le using 2
    ext x; rfl
  have integ : Integrable (fun x : ℝ => x-b) μ := hi.sub (integrable_const b)
  have hpos : 0<(∫ x : ℝ, x-b ∂μ) := by
    apply (integral_pos_iff_support_of_nonneg_ae (hge.mono fun x hx => sub_nonneg.mpr hx) integ).2
    apply lt_of_lt_of_le hp (measure_mono ?_)
    intro x hx
    exact sub_ne_zero.mpr (ne_of_gt hx)
  have hfun : Integrable (fun x : ℝ => x) μ := hi
  rw [integral_sub hfun (integrable_const b),integral_const] at hpos
  simp at hpos
  linarith

theorem q67 (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : Integrable (id : ℝ → ℝ) μ) {b : ℝ}
    (hc : b ≤ (∫ x : ℝ, x ∂μ)) (hp : 0<μ (Iio b)) : 0<μ (Ioi b) := by
  by_contra! hn
  have hle : ∀ᵐ x ∂μ, x≤b := by
    rw [ae_iff]
    simp only [not_le]
    convert le_antisymm hn bot_le using 2
    ext x; rfl
  have integ : Integrable (fun x : ℝ => b-x) μ := (integrable_const b).sub hi
  have hpos : 0<(∫ x : ℝ, b-x ∂μ) := by
    apply (integral_pos_iff_support_of_nonneg_ae (hle.mono fun x hx => sub_nonneg.mpr hx) integ).2
    apply lt_of_lt_of_le hp (measure_mono ?_)
    intro x hx
    exact sub_ne_zero.mpr (ne_of_gt hx)
  have hfun : Integrable (fun x : ℝ => x) μ := hi
  rw [integral_sub (integrable_const b) hfun,integral_const] at hpos
  simp at hpos
  linarith

theorem q69 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hv : variance id μ=1)
    {Q : Finset ℝ} {r : ℝ → ℝ} {v : ℝ} (vQ : v∈Q)
    (mem : ∀ x,r x∈Q) (near : ∀ x, ∀ w∈Q, (x-r x)^2 ≤ (x-w)^2)
    (err : (∫ x, (x-r x)^2 ∂μ)<1) :
    ∃ w∈Q, 0<μ {x : ℝ | (x-w)^2 < (x-v)^2} := by
  classical
  by_contra! hn
  have hall (w : Q) : ∀ᵐ x ∂μ, (x-v)^2 ≤ (x-w.val)^2 := by
    rw [ae_iff]
    simpa only [not_le] using (le_antisymm (hn w w.property) bot_le)
  have he : (fun x : ℝ => (x-r x)^2) =ᵐ[μ] fun x => (x-v)^2 := by
    filter_upwards [ae_all_iff.mpr hall] with x hx
    exact le_antisymm (near x v vQ) (hx ⟨r x,mem x⟩)
  rw [integral_congr_ae he] at err
  have mem2 := memLp_two_of_variance_ne_zero (μ:=μ) (X:=id) measurable_id.aestronglyMeasurable (by rw [hv]; norm_num)
  have hy : MemLp (fun x : ℝ => x-v) 2 μ := mem2.sub (memLp_const v)
  have hh := variance_sub_const (μ:=μ) (X:=id) measurable_id.aestronglyMeasurable v
  change variance (fun x : ℝ => x-v) μ = variance id μ at hh
  rw [hv,variance_eq_sub hy] at hh
  change (∫ x, (x-v)^2 ∂μ) - (∫ x, x-v ∂μ)^2 = 1 at hh
  nlinarith [sq_nonneg (∫ x, x-v ∂μ)]

end ScalarQuantization
end

section
open Finset

namespace ScalarQuantization

theorem q70 {a b x : ℝ} (hab : a<b) :
    (x-a)^2 < (x-b)^2 ↔ x < (a+b)/2 := by
  constructor
  · intro h
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) (show 0≤2*x-a-b by linarith)]
  · intro h
    nlinarith [mul_pos (sub_pos.mpr hab) (show 0<a+b-2*x by linarith)]

theorem q71 {a b x : ℝ} (hab : a<b) :
    (x-b)^2 < (x-a)^2 ↔ (a+b)/2 < x := by
  constructor
  · intro h
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) (show 0≤a+b-2*x by linarith)]
  · intro h
    nlinarith [mul_pos (sub_pos.mpr hab) (show 0<2*x-a-b by linarith)]

/-- Classification everywhere except the boundary itself is independent of tie resolution. -/
theorem q72 {Q : Finset ℝ} {u z : ℝ} (hu : u∈Q) (hz : z∈Q) (ord : u<z)
    (gap : ∀ a∈Q, u<a → z≤a) (r : ℝ → ℝ) (mem : ∀ x, r x∈Q)
    (nearest : ∀ x, ∀ a∈Q, (x-r x)^2≤(x-a)^2) :
    (∀ x, x<(u+z)/2 → r x≤u) ∧ (∀ x, (u+z)/2<x → u<r x) := by
  constructor
  · intro x hx
    by_contra! h
    have lo := gap _ (mem x) h
    have lt := (q70 h).2 (by linarith : x < (u + r x)/2)
    linarith [nearest x u hu]
  · intro x hx
    by_contra! h
    have lt := (q71 (lt_of_le_of_lt h ord)).2 (by linarith : (r x+z)/2<x)
    linarith [nearest x z hz]

/-- If w right of the codeword v used for the mean is strictly better for x, then x
lies to the right of the next adjacent boundary. The mean lies on its other side. -/
theorem q73 {Q : Finset ℝ} {v w c : ℝ} (hw : w∈Q) (hvw : v<w)
    (mean_nearest : ∀ a∈Q, (c-v)^2 ≤ (c-a)^2) :
    ∃ z∈Q, v<z ∧ (∀ a∈Q, v<a → z≤a) ∧ c≤(v+z)/2 ∧
      ∀ x, (x-w)^2 < (x-v)^2 → (v+z)/2<x := by
  classical
  let A := Q.filter (v < ·)
  have h : A.Nonempty := ⟨w,mem_filter.mpr ⟨hw,hvw⟩⟩
  let z := A.min' h
  obtain ⟨hz,hvz⟩ := mem_filter.mp (min'_mem A h)
  have gap : ∀ a∈Q, v<a → z≤a := fun a ha hv => min'_le A a (mem_filter.mpr ⟨ha,hv⟩)
  refine ⟨z,hz,hvz,gap,?_,?_⟩
  · exact le_of_not_gt (fun hh => (not_lt_of_ge (mean_nearest z hz)) ((q71 hvz).2 hh))
  · intro x hx
    have hh := (q71 hvw).mp hx
    have hh' := gap w hw hvw
    linarith

theorem q74 {Q : Finset ℝ} {v w c : ℝ} (hw : w∈Q) (hwv : w<v)
    (mean_nearest : ∀ a∈Q, (c-v)^2 ≤ (c-a)^2) :
    ∃ u∈Q, u<v ∧ (∀ a∈Q, u<a → v≤a) ∧ (u+v)/2≤c ∧
      ∀ x, (x-w)^2 < (x-v)^2 → x<(u+v)/2 := by
  classical
  let A := Q.filter (· < v)
  have h : A.Nonempty := ⟨w,mem_filter.mpr ⟨hw,hwv⟩⟩
  let u := A.max' h
  obtain ⟨hu,huv⟩ := mem_filter.mp (max'_mem A h)
  have maxle : ∀ a∈Q, a<v → a≤u := fun a ha hav => le_max' A a (mem_filter.mpr ⟨ha,hav⟩)
  refine ⟨u,hu,huv,?_,?_,?_⟩
  · intro a ha hua
    exact le_of_not_gt fun hav => (not_lt_of_ge (maxle _ ha hav)) hua
  · exact le_of_not_gt (fun hh => (not_lt_of_ge (mean_nearest u hu)) ((q70 huv).2 hh))
  · intro x hx
    have hh := (q70 hwv).mp hx
    have hh' := maxle w hw hwv
    linarith

end ScalarQuantization
end

section

open MeasureTheory ProbabilityTheory Set Filter
namespace ScalarQuantization

private theorem realPos {μ : Measure ℝ} [IsFiniteMeasure μ] {a : Set ℝ} (hp : 0<μ a) : 0<μ.real a :=
  ENNReal.toReal_pos hp.ne' (measure_ne_top μ a)

private theorem q68 (μ : Measure ℝ) [IsProbabilityMeasure μ] {t : ℝ}
    (ht : μ {t}=0) : μ.real (Iio t) = 1-μ.real (Ioi t) := by
  have dis : Disjoint (Iio t) {t} := by
    apply Set.disjoint_left.mpr; intro x hx hs
    exact (ne_of_lt hx) (Set.mem_singleton_iff.mp hs)
  have eq : Iic t = Iio t ∪ {t} := by ext x; simp [le_iff_lt_or_eq]
  have he : μ.real (Iic t) = μ.real (Iio t) := by
    rw [eq,measureReal_union dis (measurableSet_singleton t)]
    simp [Measure.real,ht]
  have hc := measureReal_compl (μ:=μ) measurableSet_Ioi (s:=Ioi t)
  simpa [compl_Ioi,he] using hc

/-- A boundary with positive mass on both sides yields a feasible non-atomic cut. -/
theorem q75 (μ : Measure ℝ) [IsProbabilityMeasure μ] {Q : Finset ℝ}
    {r : ℝ → ℝ} (hr : Measurable r) (hmem : ∀ x,r x∈Q) {H : ℝ}
    (hH : q36 μ Q r ≤ H) {u b : ℝ}
    (left : ∀ x, x<b → r x≤u) (right : ∀ x, b<x → u<r x)
    (ml : 0<μ (Iio b)) (mr : 0<μ (Ioi b)) :
    ∃ t, μ {t}=0 ∧ 0<μ.real (Iio t) ∧ μ.real (Iio t)<1 ∧
      q3 (μ.real (Iio t))≤H := by
  classical
  let A := Q.filter (·≤u)
  let S := {x : ℝ | r x ∈ A}
  have mS : MeasurableSet S := hr A.measurableSet
  have leftS : Iio b ⊆ S := fun x hx => Finset.mem_filter.mpr ⟨hmem x,left x hx⟩
  have rightS : Ioi b ⊆ Sᶜ := by
    intro x hx hs
    exact (not_le_of_gt (right x hx)) (Finset.mem_filter.mp hs).2
  have ent := (q61 μ r hr Q A (Finset.filter_subset _ _) hmem).trans hH
  change q3 (μ.real S)≤H at ent
  by_cases hs : μ.real S ≤ 1/2
  · obtain ⟨t,ht,h0,hp⟩ := q64 μ ml
    have cut : μ.real (Iio t) ≤ μ.real S := measureReal_mono ((Iio_subset_Iio ht.le).trans leftS)
    refine ⟨t,h0,realPos hp,by linarith,(q62 (measureReal_nonneg) cut hs).trans ent⟩
  · obtain ⟨t,ht,h0,hp⟩ := q65 μ mr
    have cut : μ.real (Ioi t) ≤ μ.real Sᶜ := measureReal_mono ((Ioi_subset_Ioi ht.le).trans rightS)
    have hcomp : μ.real Sᶜ = 1 - μ.real S := by simpa using (measureReal_compl (μ:=μ) mS)
    rw [hcomp] at cut
    have hft := q68 μ h0
    have hpos := realPos hp
    have hB := q62 (measureReal_nonneg) cut (by linarith : 1-μ.real S≤1/2)
    have sym (p : ℝ) : q3 (1-p) = q3 p := by
      simp [q3,Real.binEntropy_one_sub]
    rw [sym] at hB
    exact ⟨t,h0,by linarith,by linarith,by rw [hft,sym]; exact hB.trans ent⟩

end ScalarQuantization
end

section

open MeasureTheory ProbabilityTheory Set

namespace ScalarQuantization

theorem q76 (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hv : variance id μ=1) {k : ℕ} {H : ℝ} {Q : Finset ℝ} {r : ℝ → ℝ}
    (adm : q37 μ k H Q r) (err : (∫ x, (x-r x)^2 ∂μ)<1) :
    ∃ t, μ {t}=0 ∧ 0<μ.real (Iio t) ∧ μ.real (Iio t)<1 ∧
        q3 (μ.real (Iio t))≤H := by
  obtain ⟨_,_,hr,mem,near,ent⟩ := adm
  let c : ℝ := ∫ x : ℝ, x ∂μ
  let v := r c
  have vQ := mem c
  have nearest : ∀ a∈Q, (c-v)^2≤(c-a)^2 := near c
  obtain ⟨w,hw,hp⟩ := q69 μ hv (v:=v) vQ mem near err
  have hX := memLp_two_of_variance_ne_zero (μ:=μ) (X:=id) measurable_id.aestronglyMeasurable (by rw [hv]; norm_num)
  have hint : Integrable (id : ℝ → ℝ) μ := hX.integrable (by norm_num)
  rcases lt_trichotomy w v with hwv | eq | hvw
  · obtain ⟨u,hu,huv,gap,cm,sub⟩ := q74 hw hwv nearest
    have ml : 0<μ (Iio ((u+v)/2)) := lt_of_lt_of_le hp (measure_mono sub)
    have mr := q67 μ hint cm ml
    obtain ⟨left,right⟩ := q72 hu vQ huv gap r mem near
    exact q75 μ hr mem ent left right ml mr
  · rw [eq] at hp
    simp at hp
  · obtain ⟨z,hz,hvz,gap,cm,sub⟩ := q73 hw hvw nearest
    have mr : 0<μ (Ioi ((v+z)/2)) := lt_of_lt_of_le hp (measure_mono sub)
    have ml := q66 μ hint cm mr
    obtain ⟨left,right⟩ := q72 vQ hz hvz gap r mem near
    exact q75 μ hr mem ent left right ml mr

theorem q77 (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hv : variance id μ=1) {k : ℕ} (hk : 1≤k) {H : ℝ} (hH : 0≤H)
    (cuts : q54 μ H) : q41 μ k H=1 := by
  apply le_antisymm ((q40 μ hk hH).trans_eq hv)
  have nonempty : (q39 μ k H).Nonempty := by
    classical
    let c : ℝ := ∫ x, id x ∂μ
    refine ⟨variance id μ,{c},fun _ => c,?_,variance_eq_integral aemeasurable_id⟩
    refine ⟨by simp,by simpa,measurable_const,by simp,?_,?_⟩
    · intro x u hu
      obtain rfl := Finset.mem_singleton.mp hu
      rfl
    · simpa [q36] using hH
  apply le_csInf nonempty
  rintro d ⟨Q,r,had,rfl⟩
  by_contra! h
  obtain ⟨t,h0,hl,hr,he⟩ := q76 μ hv had h
  exact (not_lt_of_ge he) (cuts t h0 hl hr)

theorem q78 {k : ℕ} (hk : 1≤k) {H : ℝ} (hH : 0≤H) :
    q51 k H = {μ : Measure ℝ | IsProbabilityMeasure μ ∧ variance id μ=1 ∧
      (k=1 ∨ q54 μ H)} := by
  ext μ
  rw [q52 hk hH]
  constructor
  · rintro ⟨hprob,hv,ho⟩
    have := hprob
    refine ⟨hprob,hv,?_⟩
    by_cases one : k=1
    · exact Or.inl one
    · exact Or.inr (q57 μ hv (by omega : 2≤k) ho)
  · rintro ⟨hprob,hv,one|cuts⟩
    · have := hprob
      subst k
      exact ⟨hprob,hv,q46 μ hv hH⟩
    · have := hprob
      exact ⟨hprob,hv,q77 μ hv hk hH cuts⟩

end ScalarQuantization
end

namespace QuantizationLink

open MeasureTheory ProbabilityTheory

theorem q79 (μ : Measure ℝ) : OMA.S_mo_410457.unitSource μ ↔
    IsProbabilityMeasure μ ∧ variance id μ=1 := by
  constructor
  · rintro ⟨p,_,v⟩
    exact ⟨p,v⟩
  · rintro ⟨p,v⟩
    have := p
    exact ⟨p,memLp_two_of_variance_ne_zero measurable_id.aestronglyMeasurable (by rw [v]; norm_num),v⟩

theorem q80 (k : ℕ) (H : ℝ) : OMA.S_mo_410457.worst k H =
    sSup (ScalarQuantization.q42 k H) := by
  unfold OMA.S_mo_410457.worst
  congr 1
  ext d
  constructor
  · rintro ⟨μ,hu,h⟩
    obtain ⟨p,v⟩ := (q79 μ).mp hu
    exact ⟨μ,p,v,h⟩
  · rintro ⟨μ,p,v,h⟩
    exact ⟨μ,(q79 μ).mpr ⟨p,v⟩,h⟩

end QuantizationLink

theorem OMA.solution : type_of% @OMA.S_mo_410457.main := by
  intro k hk H hH
  have wr := (QuantizationLink.q80 k H).trans (ScalarQuantization.q43 hk hH)
  refine ⟨wr,?_⟩
  ext μ
  change (OMA.S_mo_410457.unitSource μ ∧ OMA.S_mo_410457.distortion μ k H =
      OMA.S_mo_410457.worst k H) ↔ (OMA.S_mo_410457.unitSource μ ∧
      (k=1 ∨ OMA.S_mo_410457.noAffordableCut μ H))
  rw [wr,QuantizationLink.q79]
  have sets := ScalarQuantization.q78 hk hH
  have individual := Set.ext_iff.mp sets μ
  rw [ScalarQuantization.q52 hk hH] at individual
  change (MeasureTheory.IsProbabilityMeasure μ ∧ ProbabilityTheory.variance id μ = 1 ∧
      ScalarQuantization.q41 μ k H=1) ↔ (MeasureTheory.IsProbabilityMeasure μ ∧
      ProbabilityTheory.variance id μ=1 ∧ (k=1 ∨ ScalarQuantization.q54 μ H)) at individual
  change ((MeasureTheory.IsProbabilityMeasure μ ∧ ProbabilityTheory.variance id μ=1) ∧
      ScalarQuantization.q41 μ k H=1) ↔ ((MeasureTheory.IsProbabilityMeasure μ ∧
      ProbabilityTheory.variance id μ=1) ∧ (k=1 ∨ ScalarQuantization.q54 μ H))
  simpa only [and_assoc] using individual
