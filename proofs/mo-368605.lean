import OMAStatements.S_mo_368605
import Mathlib
open MeasureTheory ProbabilityTheory
open scoped BigOperators
 theorem OMA.solution : type_of% @OMA.S_mo_368605.main := by
  classical
  intro Ω m μ _ n A l hm hi hl he c hc
  let S := fun w => ∑ i, ∑ j, |A w i j|
  have bound (w) : |l w| ≤ S w := by
    obtain ⟨v,hv⟩ := (he w).1.exists_hasEigenvector
    have hn : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv.2 (funext h)
    obtain ⟨k,hk⟩ := hn
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => |v j|) ⟨k,Finset.mem_univ _⟩
    have hp : 0 < |v i| := lt_of_lt_of_le (abs_pos.mpr hk) (hi k (Finset.mem_univ _))
    have eq := congrFun hv.apply_eq_smul i
    change ∑ j, A w i j * v j = l w * v i at eq
    apply le_of_mul_le_mul_right _ hp
    calc
      |l w| * |v i| = |∑ j, A w i j * v j| := by rw [← abs_mul, eq]
      _ ≤ ∑ j, |A w i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |A w i j| * |v i| := Finset.sum_le_sum fun j _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ _)) (abs_nonneg _)
      _ = (∑ j, |A w i j|) * |v i| := (Finset.sum_mul ..).symm
      _ ≤ S w * |v i| := mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun k _ => abs_nonneg (A w j k)) (Finset.mem_univ i)) hp.le
  have hs : MemLp S 2 μ := by
    apply memLp_finset_sum
    intro i _
    apply memLp_finset_sum
    intro j _
    exact ((memLp_two_iff_integrable_sq (hm i j).aestronglyMeasurable).2 (hi i j)).abs
  have hL := hs.mono' hl.aestronglyMeasurable (Filter.Eventually.of_forall fun w => (Real.norm_eq_abs _).le.trans (bound w))
  apply (meas_ge_le_variance_div_sq hL hc).trans
  apply ENNReal.ofReal_mono
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply (variance_le_expectation_sq hl.aestronglyMeasurable).trans
  apply integral_mono ((memLp_two_iff_integrable_sq hl.aestronglyMeasurable).1 hL) ((memLp_two_iff_integrable_sq hs.aestronglyMeasurable).1 hs)
  intro w
  change l w ^ 2 ≤ S w ^ 2
  rw [← sq_abs (l w)]
  exact pow_le_pow_left₀ (abs_nonneg _) (bound w) 2