import OMAStatements.S_mo_177441
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

open OMA.S_mo_177441
open scoped InnerProductSpace

private theorem oneBlock {U X Y : Type}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {u : U} {err : Y} {σ : ℝ} {A P Q : X →ₗ[ℝ] X}
    {B : U →ₗ[ℝ] X} {C : X →ₗ[ℝ] Y} {Z : X →ₗ[ℝ] U}
    (hs : 0 < σ) (h : block u err σ A P Q B C Z) : ‖err‖ ≤ 2 * σ * ‖u‖ := by
  obtain ⟨obs, ctr, adj, x, r, dx, dr, v, hx, hr, rfl, orth, pv, qv, hm, hp⟩ := h
  have dm : dx - dr = A (x-r) + v := by rw [hx, hr, map_sub]; abel
  have dp : dx + dr = A (x+r) + B u + B u - v := by rw [hx, hr, map_add]; abel
  rw [dm, inner_add_right, pv, inner_sub_left, orth, sub_zero] at hm
  rw [dp, inner_sub_right, inner_add_right, inner_add_right, adj] at hp
  have side := qv (x+r)
  rw [inner_add_left, orth, add_zero] at side
  have hm' : ‖C (x-r)‖^2 ≤ 2 * σ * ⟪x,v⟫_ℝ := by linarith only [hm, obs (x-r)]
  have hp' : 2 * ⟪Q (x+r),v⟫_ℝ ≤ 4 * ‖u‖^2 := by
    linarith only [hp, ctr (x+r), real_inner_le_norm (Z (x+r)) u,
      sq_nonneg (‖Z (x+r)‖ - 2*‖u‖)]
  have sq : ‖C (x-r)‖^2 ≤ (2 * σ * ‖u‖)^2 := by
    rw [← side] at hm'
    linarith only [hm', mul_le_mul_of_nonneg_left hp' (sq_nonneg σ)]
  exact le_of_sq_le_sq sq (by positivity)

theorem OMA.solution : type_of% @OMA.S_mo_177441.main := by
  intro U X Y _ _ _ _ _ _ k s σ u y A P Q B C Z h
  rw [← dist_eq_norm]
  calc
    _ ≤ ∑ i ∈ Finset.range k, 2 * (s i : ℝ) * ‖u‖ := by
      apply dist_le_range_sum_of_dist_le
      intro i hi
      obtain ⟨pos, le, step⟩ := h i hi
      rw [dist_eq_norm]
      exact (oneBlock pos step).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left le zero_le_two) (norm_nonneg _))
    _ = _ := by
      unfold bound
      push_cast
      rw [← Finset.sum_mul, ← Finset.mul_sum]
