import InfoTheory.Solutions.ZeroErrorFeedbackVariableLengthSupport.Capacity

open scoped BigOperators

namespace InfoTheory.Solutions.ZeroErrorFeedbackVariableLength

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι] [DecidableEq ι]

/-- One independent input sample for every message. -/
noncomputable def columnLaw (ι : Type*) [Fintype ι] [DecidableEq ι]
    (P : ProbDist α) : ProbDist (ι → α) where
  pmf := fun c => ∏ i, P.pmf (c i)
  nonneg := fun _ => Finset.prod_nonneg (fun i _ => P.nonneg _)
  sum_one := by rw [← Fintype.prod_sum (κ := fun _ : ι => α) (fun _ x => P.pmf x)]; simp [P.sum_one]

@[simp] theorem columnLaw_pmf (P : ProbDist α) (c : ι → α) :
    (columnLaw ι P).pmf c = ∏ i, P.pmf (c i) := rfl

private theorem column_mean_prod (P : ProbDist α) (g : ι → α → ℝ) :
    (∑ c : ι → α, (columnLaw ι P).pmf c * (∏ i, g i (c i))) =
      ∏ i, ∑ x, P.pmf x * g i x := by
  simp only [columnLaw_pmf, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : ι => α) (fun i x => P.pmf x * g i x)).symm

private theorem prod_one_coord (m : ι) (f : ι → ℝ) :
    (∏ i, if i = m then f i else 1) = f m := by
  rw [Finset.prod_eq_single_of_mem m (Finset.mem_univ m)]
  · simp
  · intro i _ hi
    simp [hi]

private theorem column_mean_one (P : ProbDist α) (m : ι) (f : α → ℝ) :
    (∑ c : ι → α, (columnLaw ι P).pmf c * f (c m)) = ∑ x, P.pmf x * f x := by
  calc
    _ = ∑ c : ι → α, (columnLaw ι P).pmf c * (∏ i, if i = m then f (c i) else 1) := by
      simp_rw [prod_one_coord]
    _ = ∏ i, ∑ x, P.pmf x * (if i = m then f x else 1) :=
      column_mean_prod P (fun i x => if i = m then f x else 1)
    _ = ∏ i, if i = m then (∑ x, P.pmf x * f x) else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i = m <;> simp [hi, P.sum_one]
    _ = _ := prod_one_coord m _

private theorem column_mean_two (P : ProbDist α) (m j : ι) (h : m ≠ j) (f g : α → ℝ) :
    (∑ c : ι → α, (columnLaw ι P).pmf c * (f (c m) * g (c j))) =
      (∑ x, P.pmf x * f x) * (∑ x, P.pmf x * g x) := by
  let a (i : ι) (x : α) := if i = m then f x else 1
  let b (i : ι) (x : α) := if i = j then g x else 1
  have hcol (c : ι → α) : (∏ i, a i (c i) * b i (c i)) = f (c m) * g (c j) := by
    rw [Finset.prod_mul_distrib]
    exact congrArg₂ (· * ·) (prod_one_coord m (fun i => f (c i)))
      (prod_one_coord j (fun i => g (c i)))
  have hmean (i : ι) : (∑ x, P.pmf x * (a i x * b i x)) =
      (if i = m then (∑ x, P.pmf x * f x) else 1) *
      (if i = j then (∑ x, P.pmf x * g x) else 1) := by
    by_cases hi : i = m
    · subst i
      simp [a, b, h]
    · by_cases hj : i = j
      · subst i
        simp [a, b, h.symm]
      · simp [a, b, hi, hj, P.sum_one]
  calc
    _ = ∑ c : ι → α, (columnLaw ι P).pmf c * (∏ i, a i (c i) * b i (c i)) := by
      simp_rw [hcol]
    _ = ∏ i, ∑ x, P.pmf x * (a i x * b i x) :=
      column_mean_prod P (fun i x => a i x * b i x)
    _ = _ := by simp_rw [hmean, Finset.prod_mul_distrib, prod_one_coord]

/-- Redirect mass-zero letters to a designated supported input. -/
noncomputable def supportedLetter (P : ProbDist α) (x₀ x : α) : α :=
  if 0 < P.pmf x then x else x₀

theorem supportedLetter_pos (P : ProbDist α) (x₀ x : α) (h₀ : 0 < P.pmf x₀) :
    0 < P.pmf (supportedLetter P x₀ x) := by
  by_cases h : 0 < P.pmf x <;> simp [supportedLetter, h, h₀]

private theorem supportedLetter_weighted (P : ProbDist α) (x₀ x : α) (f : α → ℝ) :
    P.pmf x * f (supportedLetter P x₀ x) = P.pmf x * f x := by
  by_cases h : 0 < P.pmf x
  · simp [supportedLetter, h]
  · simp [le_antisymm (le_of_not_gt h) (P.nonneg x)]

/-- The true message's single-step expected log-score increment is the mutual information. -/
theorem mean_log_increment (W : DMC α β) (P : ProbDist α) (x₀ : α) (m : ι) :
    (∑ c : ι → α, (columnLaw ι P).pmf c *
      (∑ y : β, W.trans (supportedLetter P x₀ (c m)) y *
        logIncrement W P (supportedLetter P x₀ (c m)) y)) = W.mutualInfo P := by
  rw [column_mean_one P m (fun x => ∑ y : β,
    W.trans (supportedLetter P x₀ x) y * logIncrement W P (supportedLetter P x₀ x) y)]
  simp_rw [supportedLetter_weighted P x₀ _ (fun x => ∑ y : β,
    W.trans x y * logIncrement W P x y), Finset.mul_sum, ← mul_assoc]
  exact expected_logIncrement W P

/-- Independently sampled false and true letters are averaged against the same output law. -/
theorem mean_false_ratio_le (W : DMC α β) (P : ProbDist α) (x₀ : α) (m j : ι) (h : m ≠ j) :
    (∑ c : ι → α, (columnLaw ι P).pmf c *
      (∑ y : β, W.trans (supportedLetter P x₀ (c m)) y *
        (W.trans (supportedLetter P x₀ (c j)) y / (outputLaw W P).pmf y))) ≤ 1 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have houtput (y : β) :
      (∑ x : α, P.pmf x * W.trans (supportedLetter P x₀ x) y) = (outputLaw W P).pmf y := by
    rw [outputLaw_pmf]
    simp_rw [supportedLetter_weighted P x₀ _ (fun x => W.trans x y)]
  calc
    _ = ∑ y : β, (outputLaw W P).pmf y *
        ((outputLaw W P).pmf y / (outputLaw W P).pmf y) := by
      apply Finset.sum_congr rfl
      intro y _
      have hdiv : (∑ x : α, P.pmf x *
          (W.trans (supportedLetter P x₀ x) y / (outputLaw W P).pmf y)) =
          (outputLaw W P).pmf y / (outputLaw W P).pmf y := by
        simp_rw [← mul_div_assoc]
        rw [← Finset.sum_div, houtput]
      rw [column_mean_two P m j h (fun x => W.trans (supportedLetter P x₀ x) y)
        (fun x => W.trans (supportedLetter P x₀ x) y / (outputLaw W P).pmf y), houtput, hdiv]
    _ ≤ 1 := le_of_eq (by
      have hcancel (y : β) : (outputLaw W P).pmf y *
          ((outputLaw W P).pmf y / (outputLaw W P).pmf y) = (outputLaw W P).pmf y := by
        by_cases hy : (outputLaw W P).pmf y = 0 <;> simp [hy]
      simp_rw [hcancel]
      exact (outputLaw W P).sum_one)

end InfoTheory.Solutions.ZeroErrorFeedbackVariableLength
