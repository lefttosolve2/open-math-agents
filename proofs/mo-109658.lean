import OMAStatements.S_mo_109658
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open scoped BigOperators Matrix

namespace CapacityPartition

open OMA.S_mo_109658

private noncomputable def high (t : ℝ) := 1 / 2 + t / 4
private noncomputable def low (t : ℝ) := (1 - high t) / 2
private noncomputable def q0 (t : ℝ) := (Real.log (low t) - Real.log (high t)) / 4
private noncomputable def q1 (a : ℝ) := entropy (family a 0)
private noncomputable def q2 := entropy (family 0 2)
private noncomputable def q3 (t : ℝ) := q2 - q0 t

private lemma q4 {a : ℝ} (ha₀ : 1 / 2 < a) (ha₁ : a < 1) :
    ∀ i : Symbol, IsLaw (family a i) ∧ ∀ j : Symbol, 0 < family a i j := by
  have ha : 0 < a := by linarith
  have hm : 0 < 1 - a := by linarith
  intro i
  have hpos (j : Symbol) : 0 < family a i j := by
    fin_cases i <;> fin_cases j <;> simp [family] <;> linarith
  refine ⟨⟨fun j ↦ (hpos j).le, ?_⟩, hpos⟩
  fin_cases i <;> norm_num [Fin.sum_univ_three, family, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] <;> ring

private lemma q5 {a : ℝ} (ha : 1 / 2 < a) : (family a).det ≠ 0 := by
  have h : (family a).det = (2 * a - 1) / 8 := by
    rw [Matrix.det_fin_three]
    simp [family]
    ring
  rw [h]
  exact ne_of_gt (by linarith)

private lemma q6 {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    IsLaw (symmetricInput t) ∧ ∀ i : Symbol, 0 < symmetricInput t i := by
  have hpos (i : Symbol) : 0 < symmetricInput t i := by
    fin_cases i <;> simp [symmetricInput] <;> linarith
  refine ⟨⟨fun i ↦ (hpos i).le, ?_⟩, hpos⟩
  simp [symmetricInput, Fin.sum_univ_three]

private lemma q7 {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    Real.negMulLog y ≤ Real.negMulLog x + (-Real.log x - 1) * (y - x) := by
  have hx' : x ∈ Set.Ici (0 : ℝ) := hx.le
  have hy' : y ∈ Set.Ici (0 : ℝ) := hy
  have hd := Real.hasDerivAt_negMulLog hx.ne'
  rcases lt_trichotomy y x with h | rfl | h
  · have hs := Real.concaveOn_negMulLog.le_slope_of_hasDerivAt hy' hx' h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
    linarith only [hs]
  · simp
  · have hs := Real.concaveOn_negMulLog.slope_le_of_hasDerivAt hx' hy' h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
    linarith only [hs]

private lemma q8 (a : ℝ) : entropy (family a 1) = q1 a := by
  simp [q1, entropy, family, Fin.sum_univ_three]
  ring

private lemma q9 (a : ℝ) (p : Law) (hp : IsLaw p) :
    (∑ i, p i * entropy (family a i)) =
      (1 - p 2) * q1 a + p 2 * q2 := by
  have hsum := hp.2
  rw [Fin.sum_univ_three] at hsum ⊢
  rw [q8 a, show entropy (family a 0) = q1 a from rfl,
    show entropy (family a 2) = q2 from rfl]
  linear_combination q1 a * hsum

private lemma qa (a : ℝ) (p : Law) (hp : IsLaw p) :
    output (family a) p 0 + output (family a) p 1 = 1 - high (p 2) ∧
      output (family a) p 2 = high (p 2) := by
  have h := hp.2
  rw [Fin.sum_univ_three] at h
  constructor <;> simp [output, Fin.sum_univ_three, family, high] <;> linear_combination h / 2

private lemma qb (a t : ℝ) :
    output (family a) (symmetricInput t) = ![low t, low t, high t] := by
  funext j
  fin_cases j <;> simp [output, family, symmetricInput, Fin.sum_univ_three, high, low] <;> ring

private lemma qc {a t : ℝ} (ha₀ : 1 / 2 < a) (ha₁ : a < 1)
    (ht₀ : 0 < t) (ht₁ : t < 1) (p : Law) (hp : IsLaw p) :
    entropy (output (family a) p) ≤
      entropy (output (family a) (symmetricInput t)) + q0 t * (p 2 - t) := by
  let q := output (family a) p
  have hq (j : Symbol) : 0 ≤ q j :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp.1 i) ((q4 ha₀ ha₁ i).2 j).le
  have hlo : 0 < low t := by unfold low high; linarith
  have hhi : 0 < high t := by unfold high; linarith
  have h₀ := q7 hlo (hq 0)
  have h₁ := q7 hlo (hq 1)
  have h₂ := q7 hhi (hq 2)
  have hq₀₁ : q 0 + q 1 = 1 - high (p 2) := (qa a p hp).1
  have hq₂ : q 2 = high (p 2) := (qa a p hp).2
  rw [qb]
  simp only [entropy, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  calc
    _ ≤ _ := add_le_add (add_le_add h₀ h₁) h₂
    _ = (Real.negMulLog (low t) + Real.negMulLog (low t) + Real.negMulLog (high t)) +
        (-Real.log (low t) - 1) * (q 0 + q 1 - 2 * low t) +
        (-Real.log (high t) - 1) * (q 2 - high t) := by ring
    _ = _ := by
      rw [hq₀₁, hq₂]
      unfold q0 low high
      ring

private lemma qd {a t : ℝ} (ha₀ : 1 / 2 < a) (ha₁ : a < 1)
    (ht₀ : 0 < t) (ht₁ : t < 1) (hrow : q1 a = q3 t)
    (p : Law) (hp : IsLaw p) :
    mutualInformation (family a) p ≤ mutualInformation (family a) (symmetricInput t) := by
  have h := qc ha₀ ha₁ ht₀ ht₁ p hp
  unfold q3 at hrow
  unfold mutualInformation
  rw [q9 a p hp, q9 a _ (q6 ht₀ ht₁).1]
  change _ ≤ entropy (output (family a) (symmetricInput t)) -
    ((1 - t) * q1 a + t * q2)
  linear_combination h + (p 2 - t) * hrow

private lemma qe (n : ℕ) :
    Real.log (1 / (2 : ℝ) ^ n) = -(n : ℝ) * Real.log 2 := by
  rw [one_div, Real.log_inv, Real.log_pow, neg_mul]

private lemma qf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
  exact (by simpa only [pow_one, Nat.cast_one, neg_mul, one_mul] using qe 1)

private lemma qg : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
  convert qe 2 using 1 <;> norm_num

private lemma qh : Real.log (1 / 8 : ℝ) = -3 * Real.log 2 := by
  convert qe 3 using 1 <;> norm_num

private lemma qi : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
    Real.log_pow]
  norm_num

private lemma qj (a : ℝ) : q1 a =
    Real.negMulLog (a / 2) + Real.negMulLog ((1 - a) / 2) + Real.negMulLog (1 / 2) := by
  simp only [q1, entropy, Fin.sum_univ_three, family, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private lemma qk : q2 =
    Real.negMulLog (1 / 8) + Real.negMulLog (1 / 8) + Real.negMulLog (3 / 4) := by
  simp only [q2, entropy, Fin.sum_univ_three, family, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private lemma ql : q1 1 = Real.log 2 := by
  rw [qj]
  norm_num [Real.negMulLog, qf]
  ring

private lemma qm : q1 (1 / 2) = 3 / 2 * Real.log 2 := by
  rw [qj]
  norm_num [Real.negMulLog, qg, qf]
  ring

private lemma qn : q3 0 = 5 / 2 * Real.log 2 - 3 / 4 * Real.log 3 := by
  unfold q3
  rw [qk]
  norm_num [q0, low, high,
    Real.negMulLog, qh, qi, qg, qf]
  ring

private lemma qo : ∃ eps > 0, ∀ t : ℝ, dist t 0 < eps →
    q1 1 < q3 t ∧ q3 t < q1 (1 / 2) := by
  have hlog₀ : 4 * Real.log 2 < 3 * Real.log 3 := by
    have h := Real.log_lt_log (by norm_num : 0 < (2 : ℝ) ^ (4 : ℕ))
      (by norm_num : (2 : ℝ) ^ (4 : ℕ) < (3 : ℝ) ^ (3 : ℕ))
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hlog₁ : Real.log 3 < 2 * Real.log 2 := by
    have h := Real.log_lt_log (by norm_num : 0 < (3 : ℝ)) (by norm_num : (3 : ℝ) < (2 : ℝ) ^ (2 : ℕ))
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have h₀ : q1 1 < q3 0 := by
    rw [ql, qn]
    linarith only [hlog₁]
  have h₁ : q3 0 < q1 (1 / 2) := by
    rw [qm, qn]
    linarith only [hlog₀]
  have hc : ContinuousAt q3 0 := by
    unfold q3 q0 low high
    fun_prop (disch := norm_num)
  exact Metric.eventually_nhds_iff.mp
    ((continuousAt_const.eventually_lt hc h₀).and (hc.eventually_lt continuousAt_const h₁))

private lemma qp {t : ℝ}
    (h₀ : q1 1 < q3 t) (h₁ : q3 t < q1 (1 / 2)) :
    ∃ a : ℝ, 1 / 2 < a ∧ a < 1 ∧ q1 a = q3 t := by
  have hc : Continuous q1 := by
    rw [show q1 = (fun a : ℝ ↦
      Real.negMulLog (a / 2) + Real.negMulLog ((1 - a) / 2) + Real.negMulLog (1 / 2)) from
      funext qj]
    fun_prop
  have hrange : q3 t ∈ q1 '' Set.Icc (1 / 2 : ℝ) 1 :=
    intermediate_value_Icc' (by norm_num) hc.continuousOn ⟨h₀.le, h₁.le⟩
  obtain ⟨a, ha, hval⟩ := hrange
  refine ⟨a, lt_of_le_of_ne ha.1 ?_, lt_of_le_of_ne ha.2 ?_, hval⟩
  · intro heq
    rw [heq, hval] at h₁
    exact (lt_irrefl _ h₁)
  · intro heq
    rw [heq] at hval
    rw [hval] at h₀
    exact (lt_irrefl _ h₀)

private lemma qq {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    -(Real.log t) / 3 ≤ negativeLogPartition (symmetricInput t) := by
  have hlow : 0 ≤ (1 - t) / 2 := by linarith
  have hhigh : (1 - t) / 2 ≤ 1 := by linarith
  have hlog := Real.log_nonpos hlow hhigh
  simp only [negativeLogPartition, Fin.sum_univ_three, symmetricInput, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linarith only [hlog]

end CapacityPartition

open OMA.S_mo_109658 CapacityPartition in
theorem OMA.solution : type_of% @OMA.S_mo_109658.main := by
  intro M
  obtain ⟨eps, heps, hbetween⟩ := qo
  let t := min (eps / 2) (min (1 / 2) (Real.exp (-3 * M) / 2))
  have ht₀ : 0 < t := lt_min (by linarith) (lt_min (by norm_num) (by positivity))
  have hteps : t < eps := (min_le_left ..).trans_lt (by linarith)
  have ht₁ : t < 1 := (min_le_right ..).trans_lt ((min_le_left ..).trans_lt (by norm_num))
  have htexp : t < Real.exp (-3 * M) :=
    (min_le_right ..).trans_lt ((min_le_right ..).trans_lt (by linarith [Real.exp_pos (-3 * M)]))
  have hdist : dist t 0 < eps := by simpa [Real.dist_eq, abs_of_pos ht₀] using hteps
  obtain ⟨a, ha₀, ha₁, hrow⟩ := qp (hbetween t hdist).1 (hbetween t hdist).2
  have hlog := Real.log_lt_log ht₀ htexp
  rw [Real.log_exp] at hlog
  exact ⟨a, t, ha₀, ha₁, ht₀, ht₁, q4 ha₀ ha₁, q5 ha₀,
    (q6 ht₀ ht₁).1, (q6 ht₀ ht₁).2,
    qd ha₀ ha₁ ht₀ ht₁ hrow,
    (show M < -(Real.log t) / 3 by linarith).trans_le (qq ht₀ ht₁)⟩
