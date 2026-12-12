import OMAReductions.R_mo_507357_R1
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith

namespace WeakGaussian507357

open OMA.S_mo_507357 OMA.R_mo_507357_R1 Set Finset
open scoped ENNReal

noncomputable def signValue (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

theorem abs_sign (x : ℝ) : |signValue x| = 1 := by
  unfold signValue
  split <;> norm_num

theorem sign_mul (x : ℝ) : signValue x * x = |x| := by
  unfold signValue
  split_ifs with h
  · simp [abs_of_nonneg h]
  · simp [abs_of_neg (lt_of_not_ge h)]

theorem coordinate_summable (f : BoundedSequences →L[ℝ] ℝ) :
    Summable (fun n : ℕ => ‖f (lp.single ⊤ n 1)‖) := by
  classical
  let c (n : ℕ) := f (lp.single ⊤ n 1)
  refine summable_of_sum_le (c := ‖f‖) (fun n => norm_nonneg (c n)) (fun s => ?_)
  let y : BoundedSequences := ∑ n ∈ s, lp.single ⊤ n (signValue (c n))
  have hy : ‖y‖ ≤ 1 := lp.norm_le_of_forall_le (by norm_num) (fun i => by
    simp only [y, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single, Pi.single_apply]
    by_cases hi : i ∈ s <;> simp [hi, Real.norm_eq_abs, abs_sign])
  have hfy : f y = ∑ n ∈ s, ‖c n‖ := by
    rw [show y = ∑ n ∈ s, lp.single ⊤ n (signValue (c n)) from rfl, map_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hs : lp.single ⊤ n (signValue (c n)) =
        signValue (c n) • (lp.single ⊤ n 1 : BoundedSequences) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [hs, map_smul, smul_eq_mul, sign_mul, Real.norm_eq_abs]
  have h := (f.le_opNorm y).trans (mul_le_of_le_one_right (norm_nonneg _) hy)
  rw [Real.norm_eq_abs, hfy, abs_of_nonneg (sum_nonneg fun n hn => norm_nonneg (c n))] at h
  exact h

noncomputable def coordinateFunctional (c : ℕ → ℝ) (hc : Summable (fun n => ‖c n‖)) :
    BoundedSequences →L[ℝ] ℝ := by
  let F : BoundedSequences →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∑' n, c n * x n
      map_add' := fun x y => by
        change (∑' n, c n * (x n + y n)) = (∑' n, c n * x n) + ∑' n, c n * y n
        simp only [mul_add]
        exact (series_norm_summable hc x).of_norm.tsum_add (series_norm_summable hc y).of_norm
      map_smul' := fun r x => by
        change (∑' n, c n * (r * x n)) = r * ∑' n, c n * x n
        rw [← tsum_mul_left]
        apply tsum_congr
        intro n
        ring }
  refine F.mkContinuous (∑' n, ‖c n‖) (fun x => ?_)
  change ‖∑' n, c n * x n‖ ≤ (∑' n, ‖c n‖) * ‖x‖
  calc
    _ ≤ ∑' n, ‖c n * x n‖ := norm_tsum_le_tsum_norm (series_norm_summable hc x)
    _ ≤ ∑' n, ‖c n‖ * ‖x‖ := (series_norm_summable hc x).tsum_le_tsum
      (fun n => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero x n) (norm_nonneg _))
      (hc.mul_right _)
    _ = _ := tsum_mul_right

theorem coordinateFunctional_single (c : ℕ → ℝ) (hc : Summable (fun n => ‖c n‖)) (n : ℕ) :
    coordinateFunctional c hc (lp.single ⊤ n 1) = c n := by
  classical
  change (∑' j, c j * (lp.single ⊤ n 1 : BoundedSequences) j) = c n
  rw [tsum_eq_single n]
  · simp
  · intro j hj
    simp [lp.coeFn_single, Pi.single_apply, hj]

end WeakGaussian507357

open OMA.S_mo_507357 WeakGaussian507357

theorem OMA.solution : OMA.R_mo_507357_R1.H1 := by
  intro f
  let c (n : ℕ) := f (lp.single ⊤ n 1)
  have hs : Summable (fun n => ‖c n‖) := coordinate_summable f
  exact ⟨coordinateFunctional c hs, hs, coordinateFunctional_single c hs, fun _ => rfl⟩
