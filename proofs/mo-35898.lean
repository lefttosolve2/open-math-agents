import OMAStatements.S_mo_35898
import Mathlib
open MeasureTheory Filter
 theorem OMA.solution : type_of% @OMA.S_mo_35898.main := by
  intro Ω A _ _ μ _ k hk a ha C hC h
  filter_upwards [ae_eventually_notMem (s := fun n => {ω | 1 < ∑ i, ‖C n i (a n ω)‖}) h] with ω hω
  obtain ⟨N,hN⟩ := eventually_atTop.1 hω
  intro y hy
  let B := ∑ i : Fin (N+k), ‖y i.val‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨B, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < N+k
    · exact Finset.single_le_sum (f := fun i : Fin (N+k) => ‖y i.val‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ (⟨n, hn⟩ : Fin (N+k)))
    · let m := n-k
      have hm : m+k = n := by dsimp [m]; omega
      have hc : (∑ i, ‖C m i (a m ω)‖) ≤ 1 := le_of_not_gt (hN m (by omega))
      have he := eq_neg_of_add_eq_zero_left (hy m)
      rw [← hm, he, norm_neg]
      calc
        _ ≤ ∑ i : Fin k, ‖C m i (a m ω) * y (m+i.val)‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin k, ‖C m i (a m ω)‖ * B := by
          apply Finset.sum_le_sum
          intro i _
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (ih _ (by have := i.isLt; omega)) (norm_nonneg _)
        _ = (∑ i : Fin k, ‖C m i (a m ω)‖) * B := by rw [Finset.sum_mul]
        _ ≤ B := by simpa using mul_le_mul_of_nonneg_right hc hB
