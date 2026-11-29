import InfoTheory.Core.Channels
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

open scoped BigOperators

namespace InfoTheory.Solutions.ZeroErrorFeedbackVariableLength

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The output law induced by one independent input draw. -/
def outputLaw (W : DMC α β) (P : ProbDist α) : ProbDist β :=
  (W.joint P).snd

theorem outputLaw_pmf (W : DMC α β) (P : ProbDist α) (y : β) :
    (outputLaw W P).pmf y = ∑ x, P.pmf x * W.trans x y :=
  rfl

theorem outputLaw_pos (W : DMC α β) (P : ProbDist α) {x : α} {y : β}
    (hP : 0 < P.pmf x) (hW : 0 < W.trans x y) : 0 < (outputLaw W P).pmf y := by
  classical
  rw [outputLaw_pmf]
  calc
    0 < P.pmf x * W.trans x y := mul_pos hP hW
    _ ≤ ∑ z, P.pmf z * W.trans z y :=
      Finset.single_le_sum (fun z _ => mul_nonneg (P.nonneg z) (W.nonneg z y))
        (Finset.mem_univ x)

/-- The false-codeword likelihood has unit conditional mean on the output support. -/
theorem expected_likelihoodRatio (W : DMC α β) (P : ProbDist α) (y : β)
    (h : 0 < (outputLaw W P).pmf y) :
    ∑ x, P.pmf x * (W.trans x y / (outputLaw W P).pmf y) = 1 := by
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, ← outputLaw_pmf, div_self h.ne']

theorem expected_likelihoodRatio_le_one (W : DMC α β) (P : ProbDist α) (y : β) :
    ∑ x, P.pmf x * (W.trans x y / (outputLaw W P).pmf y) ≤ 1 := by
  rcases ((outputLaw W P).nonneg y).eq_or_lt with h | h
  · simp [← h]
  · rw [expected_likelihoodRatio W P y h]

private theorem joint_fst_pmf (W : DMC α β) (P : ProbDist α) (x : α) :
    (W.joint P).fst.pmf x = P.pmf x := by
  change (∑ y, P.pmf x * W.trans x y) = P.pmf x
  rw [← Finset.mul_sum, W.sum_one, mul_one]

theorem log2_mul_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log2 (a * b) = log2 a + log2 b := by
  simp only [log2, Real.log_mul ha.ne' hb.ne', add_div]

theorem log2_mono_of_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    log2 a ≤ log2 b := by
  exact div_le_div_of_nonneg_right (Real.log_le_log ha hab) (Real.log_nonneg (by norm_num))

private theorem log2_div_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log2 (a / b) = log2 a - log2 b := by
  simp only [log2, Real.log_div ha.ne' hb.ne', sub_div]

/-- One base-two log-likelihood increment, using the induced output law as reference. -/
def logIncrement (W : DMC α β) (P : ProbDist α) (x : α) (y : β) : ℝ :=
  log2 (W.trans x y / (outputLaw W P).pmf y)

theorem exists_logIncrement_bound (W : DMC α β) (P : ProbDist α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, logIncrement W P x y ≤ B := by
  classical
  refine ⟨∑ x : α, ∑ y : β, |logIncrement W P x y|, ?_, ?_⟩
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  · intro x y
    calc
      logIncrement W P x y ≤ |logIncrement W P x y| := le_abs_self _
      _ ≤ ∑ z : β, |logIncrement W P x z| :=
        Finset.single_le_sum (f := fun z : β => |logIncrement W P x z|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ y)
      _ ≤ ∑ w : α, ∑ z : β, |logIncrement W P w z| :=
        Finset.single_le_sum (f := fun w : α => ∑ z : β, |logIncrement W P w z|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x)

private theorem negPLogP_eq {a : ℝ} (ha : 0 ≤ a) : negPLogP a = -(a * log2 a) := by
  rcases ha.eq_or_lt with rfl | h
  · simp [negPLogP]
  · rw [negPLogP, ite_eq_right h.not_ge, neg_mul]

private theorem shannonEntropy_eq_sum {γ : Type*} [Fintype γ] (P : ProbDist γ) :
    shannonEntropy P = -∑ x, P.pmf x * log2 (P.pmf x) := by
  simp only [shannonEntropy, negPLogP_eq (P.nonneg _), Finset.sum_neg_distrib]

/-- The drift of the true message's log likelihood is the channel mutual information. -/
theorem expected_logIncrement (W : DMC α β) (P : ProbDist α) :
    ∑ x, ∑ y, P.pmf x * W.trans x y * logIncrement W P x y = W.mutualInfo P := by
  let Q := outputLaw W P
  have point (x : α) (y : β) :
      P.pmf x * W.trans x y * logIncrement W P x y =
        P.pmf x * W.trans x y * log2 (P.pmf x * W.trans x y) -
          P.pmf x * W.trans x y * log2 (P.pmf x) -
          P.pmf x * W.trans x y * log2 (Q.pmf y) := by
    rcases (P.nonneg x).eq_or_lt with hp | hp
    · simp [← hp]
    rcases (W.nonneg x y).eq_or_lt with hw | hw
    · simp [← hw]
    rw [logIncrement, ← show Q.pmf y = (outputLaw W P).pmf y from rfl,
      log2_div_of_pos hw (outputLaw_pos W P hp hw), log2_mul_of_pos hp hw]
    ring
  have sumInput :
      (∑ x, ∑ y, P.pmf x * W.trans x y * log2 (P.pmf x)) =
        ∑ x, P.pmf x * log2 (P.pmf x) := by
    apply Finset.sum_congr rfl
    intro x _
    calc
      (∑ y, P.pmf x * W.trans x y * log2 (P.pmf x)) =
          ∑ y, W.trans x y * (P.pmf x * log2 (P.pmf x)) := by
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ = _ := by rw [← Finset.sum_mul, W.sum_one, one_mul]
  have sumOutput :
      (∑ x, ∑ y, P.pmf x * W.trans x y * log2 (Q.pmf y)) =
        ∑ y, Q.pmf y * log2 (Q.pmf y) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [← Finset.sum_mul, show Q.pmf y = ∑ x, P.pmf x * W.trans x y from rfl]
  simp_rw [point, Finset.sum_sub_distrib]
  rw [sumInput, sumOutput]
  unfold DMC.mutualInfo mutualInfo
  simp only [shannonEntropy_eq_sum, joint_fst_pmf, Fintype.sum_prod_type]
  change _ = -(∑ x, P.pmf x * log2 (P.pmf x)) + -(∑ y, Q.pmf y * log2 (Q.pmf y)) -
    -(∑ x, ∑ y, P.pmf x * W.trans x y * log2 (P.pmf x * W.trans x y))
  ring

private def entropyTerm (a : ℝ) : ℝ := -(a * log2 a)

private theorem continuous_entropyTerm : Continuous entropyTerm := by
  unfold entropyTerm
  simp only [log2, ← mul_div_assoc]
  exact (Real.continuous_mul_log.div_const (Real.log 2)).fun_neg

private def miExtension (W : DMC α β) (p : α → ℝ) : ℝ :=
  (∑ x, entropyTerm (p x)) +
    (∑ y, entropyTerm (∑ x, p x * W.trans x y)) -
    (∑ x, ∑ y, entropyTerm (p x * W.trans x y))

private theorem continuous_miExtension (W : DMC α β) : Continuous (miExtension W) := by
  unfold miExtension
  have h (x : α) (y : β) : Continuous (fun p : α → ℝ => p x * W.trans x y) :=
    (continuous_apply x).mul continuous_const
  exact (continuous_finsetSum _ fun x _ => continuous_entropyTerm.comp (continuous_apply x)).add
    (continuous_finsetSum _ fun y _ =>
      continuous_entropyTerm.comp (continuous_finsetSum _ fun x _ => h x y)) |>.sub
    (continuous_finsetSum _ fun x _ =>
      continuous_finsetSum _ fun y _ => continuous_entropyTerm.comp (h x y))

private theorem miExtension_pmf (W : DMC α β) (P : ProbDist α) :
    miExtension W P.pmf = W.mutualInfo P := by
  unfold DMC.mutualInfo mutualInfo shannonEntropy miExtension entropyTerm
  simp only [joint_fst_pmf, Fintype.sum_prod_type]
  change _ = (∑ x, negPLogP (P.pmf x)) +
    (∑ y, negPLogP ((outputLaw W P).pmf y)) -
    (∑ x, ∑ y, negPLogP ((W.joint P).pmf (x, y)))
  simp_rw [negPLogP_eq (P.nonneg _), negPLogP_eq ((outputLaw W P).nonneg _),
    negPLogP_eq ((W.joint P).nonneg _)]
  rfl

/-- The finite input simplex is compact, and mutual information attains its maximum there. -/
theorem exists_capacity_achieving [Nonempty α] (W : DMC α β) :
    ∃ P : ProbDist α, W.mutualInfo P = W.capacity := by
  classical
  let S : Set (α → ℝ) := {p | (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1}
  have hClosed : IsClosed S := by
    have hS : S = (⋂ x : α, {p : α → ℝ | 0 ≤ p x}) ∩ {p | ∑ x, p x = 1} := by
      ext p
      simp [S]
    rw [hS]
    exact (isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)).inter
      (isClosed_eq (continuous_finsetSum _ fun x _ => continuous_apply x) continuous_const)
  have hSubset : S ⊆ Set.Icc 0 1 := by
    intro p hp
    change (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 at hp
    refine ⟨hp.1, fun x => ?_⟩
    calc
      p x ≤ ∑ z, p z := Finset.single_le_sum (fun z _ => hp.1 z) (Finset.mem_univ x)
      _ = 1 := hp.2
  have hNonempty : S.Nonempty := ⟨ProbDist.uniform.pmf, ProbDist.uniform.nonneg,
    ProbDist.uniform.sum_one⟩
  obtain ⟨p, hp, hMax⟩ :=
    (isCompact_Icc.of_isClosed_subset hClosed hSubset).exists_isMaxOn hNonempty
      (continuous_miExtension W).continuousOn
  let P : ProbDist α := ⟨p, hp.1, hp.2⟩
  have hBound (R : ProbDist α) : W.mutualInfo R ≤ W.mutualInfo P := by
    rw [← miExtension_pmf W R, ← miExtension_pmf W P]
    exact hMax (show R.pmf ∈ S from ⟨R.nonneg, R.sum_one⟩)
  refine ⟨P, ?_⟩
  unfold DMC.capacity
  symm
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
  · exact ⟨_, P, rfl⟩
  · rintro _ ⟨R, rfl⟩
    exact hBound R
  · exact fun _ h => ⟨_, ⟨P, rfl⟩, h⟩

end

end InfoTheory.Solutions.ZeroErrorFeedbackVariableLength
