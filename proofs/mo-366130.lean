import OMAStatements.S_mo_366130
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Set Real

theorem OMA.solution : type_of% @OMA.S_mo_366130.main := by
  classical
  intro R M D a hr hm hd ha
  constructor
  · intro x u v s hu hv flat decay
    rcases le_or_gt x R with h|h
    · rw [flat h, sub_self, zero_mul, norm_zero]
      positivity
    rw [norm_mul]
    exact mul_le_mul ((norm_sub_le _ _).trans (by linarith))
      ((decay h).trans (div_le_div_of_nonneg_left hd (rpow_pos_of_pos hr _)
        (rpow_le_rpow hr.le h.le ha))) (norm_nonneg _) (by positivity)
  intro Y _ σ _ d N r ψ A hA mr nn cover decay area
  let C := (2:ℝ)^(d+1)*M
  let S := fun k : ℕ => {y | r y ≤ 2^k}
  let f := fun (k : ℕ) => (S k).indicator (fun _ => C/((2:ℝ)^k)^(d+1))
  have cp : 0 ≤ C := by unfold C; positivity
  have ms (k) : MeasurableSet (S k) := measurableSet_le mr measurable_const
  have int (k) : Integrable (f k) σ := (integrable_const _).indicator (ms k)
  have bd (y) : ‖ψ y‖ ≤ ∑ k ∈ Finset.range (N+1), f k y := by
    have ex : ∃ k : ℕ, r y ≤ 2^k := ⟨N,cover y⟩
    let k := Nat.find ex
    have hk : k ≤ N := Nat.find_min' ex (cover y)
    have small : (2:ℝ)^k ≤ 2*(1+r y) := by
      by_cases z : k = 0
      · rw [z,pow_zero]
        linarith [nn y]
      have h := lt_of_not_ge (Nat.find_min ex (show k-1 < k by omega))
      conv_lhs => rw [show k = k-1+1 by omega, pow_succ]
      linarith
    have term : ‖ψ y‖ ≤ f k y := by
      unfold f
      rw [indicator_of_mem (show y ∈ S k from Nat.find_spec ex)]
      apply (le_div_iff₀ (by positivity)).mpr
      have h := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) small (d+1)) (norm_nonneg (ψ y))
      rw [mul_pow, mul_left_comm] at h
      exact h.trans (mul_le_mul_of_nonneg_left (decay y) (by positivity))
    refine term.trans (Finset.single_le_sum (f := fun i => f i y)
      (fun i _ => ?_) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
    exact indicator_nonneg (fun _ _ => by positivity) y
  have geom (n : ℕ) : ∑ k ∈ Finset.range n, 1/(2:ℝ)^k = 2-2/2^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      field_simp
      <;> ring
  have high := norm_integral_le_of_norm_le
    (integrable_finsetSum (Finset.range (N+1)) (fun k _ => int k))
    (Filter.Eventually.of_forall bd)
  rw [integral_finsetSum _ (fun k _ => int k)] at high
  apply (mul_le_mul_of_nonneg_left high (by positivity : 0 ≤ R^(d+1))).trans
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ k ∈ Finset.range (N+1), (C*A*R)*(1/(2:ℝ)^k) := by
      apply Finset.sum_le_sum
      intro k _
      unfold f
      rw [integral_indicator_const _ (ms k), smul_eq_mul]
      apply (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (area k) (by positivity : 0 ≤ C/((2:ℝ)^k)^(d+1)))
        (by positivity : 0 ≤ R^(d+1))).trans
      rw [div_pow,pow_succ,pow_succ ((2:ℝ)^k)]
      exact le_of_eq (by field_simp)
    _ = C*A*R*(2-2/2^(N+1)) := by rw [← Finset.mul_sum,geom]
    _ ≤ C*A*R*2 := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
    _ = _ := by unfold C; ring
