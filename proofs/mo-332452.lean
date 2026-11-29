import OMAStatements.S_mo_332452
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace OMA.S_mo_332452

open Matrix


private def cell (i : Fin 13) : Fin 3 :=
  if i.val < 6 then 0 else if i.val < 12 then 1 else 2

private def inside (twoTriangles : Bool) (i j : ℕ) : Bool :=
  if twoTriangles then decide (i ≠ j ∧ i / 3 = j / 3)
  else decide ((i + 1) % 6 = j ∨ (j + 1) % 6 = i)

private def graph (swap : Bool) : Mat := Matrix.of fun i j =>
  if cell i = cell j then
    if cell i = 2 then 0
    else if inside (if cell i = 0 then swap else !swap) (i.val % 6) (j.val % 6)
      then 1 else 0
  else if cell i = 0 ∨ cell j = 0 then 1 else 0

private def quotientMatrix : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j =>
    if i = 0 then (if j = 0 then 2 else if j = 1 then 6 else 1)
    else if i = 1 then (if j = 0 then 6 else if j = 1 then 2 else 0)
    else if j = 0 then 6 else 0

private def exchange : Mat := Matrix.of fun i j =>
  if cell i = 2 ∨ cell j = 2 then
    if i = j then 1 else 0
  else if cell i = cell j then 1 / 6
  else (if i.val % 6 = j.val % 6 then 1 else 0) - 1 / 6

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem graphAdjacency (swap : Bool) : IsAdjacency (graph swap) := by
  cases swap <;> refine ⟨?_, ?_, ?_⟩
  all_goals
    first
    | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel)
    | (intro i; fin_cases i <;> decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem common : CommonEquitable (graph false) (graph true) := by
  refine ⟨cell, quotientMatrix, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨12, rfl⟩
  · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem exchange_sq : exchange * exchange = 1 := by
  ext i j
  rw [one_apply]
  exact (show ∀ k l : Fin 13, (exchange * exchange) k l = (if k = l then 1 else 0) by
    decide +kernel) i j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem exchange_intertwines : graph false * exchange = exchange * graph true := by
  ext i j
  exact (show ∀ k l : Fin 13,
    (graph false * exchange) k l = (exchange * graph true) k l by decide +kernel) i j

private def projector : Expr :=
  .mul (.add (.rowDiag .variable) (.scale (-6) .identity))
       (.add (.rowDiag .variable) (.scale (-8) .identity))

private def witness : Expr := .mul (.mul projector .variable) projector

private def shifted (b : Bool) : Mat := scalar (Fin 13) (-18 : ℚ) - eval (graph b) witness

private def alternating : Fin 13 → ℚ :=
  fun i => if i.val < 6 then (if i.val % 2 = 0 then 1 else -1) else 0

private def certificate : Mat := Matrix.of fun i j =>
  if cell i = 0 ∧ cell j = 0 ∧ i.val / 3 = j.val / 3 then
    (if i = j then 4 else 0) - 1
  else if i = j then 2 else 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem shifted_cycle : (shifted false).det = 0 := by
  have h : shifted false *ᵥ alternating = 0 := by
    funext i
    exact (show ∀ k : Fin 13, (shifted false *ᵥ alternating) k = 0 by decide +kernel) i
  exact det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors h
    (i := 0) (by simp [alternating])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem shifted_triangles : (shifted true).det ≠ 0 := by
  have h : shifted true * certificate = (-36 : ℚ) • (1 : Mat) := by
    ext i j
    exact (show ∀ k l : Fin 13,
      (shifted true * certificate) k l = ((-36 : ℚ) • (1 : Mat)) k l by
        decide +kernel) i j
  have hd := congrArg Matrix.det h
  rw [det_mul, det_smul, det_one, mul_one] at hd
  intro zero
  rw [zero, zero_mul] at hd
  exact (pow_ne_zero _ (by norm_num : (-36 : ℚ) ≠ 0)) hd.symm

end OMA.S_mo_332452

open OMA.S_mo_332452 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_332452.main := by
  refine ⟨graph false, graph true, graphAdjacency false, graphAdjacency true, common, ?_, ?_⟩
  · calc
      (graph false).charpoly = ((graph false * exchange) * exchange).charpoly := by
        rw [mul_assoc, exchange_sq, mul_one]
      _ = (exchange * (graph false * exchange)).charpoly := charpoly_mul_comm _ _
      _ = (graph true).charpoly := by
        rw [exchange_intertwines, ← mul_assoc, exchange_sq, one_mul]
  · refine ⟨witness, ?_⟩
    intro h
    have hdet : (shifted false).det = (shifted true).det := by
      simpa [shifted, eval_charpoly] using congrArg (Polynomial.eval (-18 : ℚ)) h
    exact shifted_triangles (hdet.symm.trans shifted_cycle)

