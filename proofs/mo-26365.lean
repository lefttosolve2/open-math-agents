import OMAStatements.S_mo_26365
import Mathlib

open Filter Topology OMA.S_mo_26365

private noncomputable def A : Matrix (Fin 3) (Fin 3) ℝ := !![1, -2, 4 / 3; -2, 1, -8 / 3; 1, 2, 1]
private noncomputable def step (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![2 * x 1 - (4 / 3) * x 2, 2 * x 0 + (8 / 3) * x 2, -x 0 - 2 * x 1]

private theorem jac : jacobi A 0 = step := by
  funext x i
  have h0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have h1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  have h2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  fin_cases i
  · simp [jacobi, A, step, h0]
    ring
  · simp [jacobi, A, step, h1]
    ring
  · change (0 - ∑ j ∈ Finset.univ.erase (2 : Fin 3), A 2 j * x j) / A 2 2 =
      -x 0 - 2 * x 1
    simp [A, h2]
    ring

private theorem nilpotent (x : Fin 3 → ℝ) : step^[3] x = 0 := by
  ext i
  fin_cases i
  · change 2 * (2 * (2 * x 1 - (4 / 3) * x 2) +
        (8 / 3) * (-x 0 - 2 * x 1)) - (4 / 3) *
        (-(2 * x 1 - (4 / 3) * x 2) - 2 * (2 * x 0 + (8 / 3) * x 2)) = 0
    ring
  · change 2 * (2 * (2 * x 0 + (8 / 3) * x 2) -
        (4 / 3) * (-x 0 - 2 * x 1)) + (8 / 3) *
        (-(2 * x 1 - (4 / 3) * x 2) - 2 * (2 * x 0 + (8 / 3) * x 2)) = 0
    ring
  · change -(2 * (2 * x 0 + (8 / 3) * x 2) - (4 / 3) * (-x 0 - 2 * x 1)) -
        2 * (2 * (2 * x 1 - (4 / 3) * x 2) + (8 / 3) * (-x 0 - 2 * x 1)) = 0
    ring

private theorem pstep_left (r : ℝ) (hr : 0 ≤ r) :
    (projection ∘ step) (![r, 0, 0] : Fin 3 → ℝ) = ![0, 2 * r, 0] := by
  ext i
  fin_cases i
  · change max (2 * 0 - (4 / 3) * 0) 0 = 0
    norm_num
  · change max (2 * r + (8 / 3) * 0) 0 = 2 * r
    simp [max_eq_left (by positivity : 0 ≤ 2 * r)]
  · change max (-r - 2 * 0) 0 = 0
    simp [max_eq_right (neg_nonpos.mpr hr)]

private theorem pstep_right (r : ℝ) (hr : 0 ≤ r) :
    (projection ∘ step) (![0, r, 0] : Fin 3 → ℝ) = ![2 * r, 0, 0] := by
  ext i
  fin_cases i
  · change max (2 * r - (4 / 3) * 0) 0 = 2 * r
    simp [max_eq_left (by positivity : 0 ≤ 2 * r)]
  · change max (2 * 0 + (8 / 3) * 0) 0 = 0
    norm_num
  · change max (-(0 : ℝ) - 2 * r) 0 = 0
    simp [max_eq_right (by linarith : -(2 * r) ≤ 0)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_26365.main) := by
  intro h
  have hdiag (i : Fin 3) : A i i ≠ 0 := by
    fin_cases i <;> change (1 : ℝ) ≠ 0 <;> norm_num
  have hconv (x : Fin 3 → ℝ) : convergesFrom (jacobi A 0) x := by
    rw [jac]
    refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Function.iterate_add_apply, nilpotent]
  let x : Fin 3 → ℝ := ![1, 0, 0]
  have hx (i : Fin 3) : 0 ≤ x i := by
    fin_cases i
    · change (0 : ℝ) ≤ 1
      norm_num
    · change (0 : ℝ) ≤ 0
      norm_num
    · change (0 : ℝ) ≤ 0
      norm_num
  obtain ⟨y, hy⟩ := h 3 A 0 hdiag hconv x hx
  rw [jac] at hy
  have hr (k : ℕ) :
      (projection ∘ step)^[k] x = ![(2 : ℝ)^k, 0, 0] ∨
        (projection ∘ step)^[k] x = ![0, (2 : ℝ)^k, 0] := by
    induction k with
    | zero => left; simp [x]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with hl | hr
      · right
        rw [hl, pstep_left _ (by positivity), pow_succ']
      · left
        rw [hr, pstep_right _ (by positivity), pow_succ']
  have hs (k : ℕ) :
      ((projection ∘ step)^[k] x) 0 + ((projection ∘ step)^[k] x) 1 = (2 : ℝ)^k := by
    rcases hr k with h₁ | h₂
    · simp [h₁]
    · simp [h₂]
  have ht := ((continuous_apply 0).tendsto y).comp hy |>.add
    (((continuous_apply 1).tendsto y).comp hy)
  simp only [Function.comp_apply, hs] at ht
  exact not_tendsto_atTop_of_tendsto_nhds ht
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
