import OMAStatements.S_mo_370883
import Mathlib

open Polynomial

def OMA.A370883 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 0; 0, 0, -1]
def OMA.B370883 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 1; 0, 1, 0]

lemma OMA.comb370883 (a b : ℝ) :
    a • OMA.A370883 + b • OMA.B370883 = !![a, b, 0; b, 0, b; 0, b, -a] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [OMA.A370883, OMA.B370883]

lemma OMA.cp370883 (a b s : ℝ) (hs2 : s ^ 2 = a ^ 2 + 2 * b ^ 2) :
    (!![a, b, 0; b, 0, b; 0, b, -a] : Matrix (Fin 3) (Fin 3) ℝ).charpoly
      = (X - C (-s)) * (X - C 0) * (X - C s) := by
  have hC : (C s : ℝ[X]) ^ 2 = C a ^ 2 + 2 * C b ^ 2 := by
    rw [← C_pow, hs2]
    simp [C_add, C_mul, C_pow, map_ofNat]
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, C_neg, C_0]
  simp
  linear_combination X * hC

theorem OMA.solution : type_of% @OMA.S_mo_370883.main := by
  refine ⟨Submodule.span ℝ {OMA.A370883, OMA.B370883}, ?_, ?_, ?_⟩
  · have hli : LinearIndependent ℝ ![OMA.A370883, OMA.B370883] := by
      rw [LinearIndependent.pair_iff]
      intro s t h
      rw [OMA.comb370883] at h
      have h00 := congrFun (congrFun h 0) 0
      have h01 := congrFun (congrFun h 0) 1
      simp at h00 h01
      exact ⟨h00, h01⟩
    have h := finrank_span_eq_card hli
    have hr : Set.range ![OMA.A370883, OMA.B370883] = {OMA.A370883, OMA.B370883} := by
      ext x
      simp [or_comm]
    rw [hr] at h
    simpa using h
  · intro M hM
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hM
    rw [OMA.comb370883]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply]
    · simp [Matrix.trace_fin_three]
  · intro M hM hne
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hM
    have hpos : 0 < a ^ 2 + 2 * b ^ 2 := by
      by_contra hcon
      have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      exact hne (by simp [ha, hb])
    have hs2 : Real.sqrt (a ^ 2 + 2 * b ^ 2) ^ 2 = a ^ 2 + 2 * b ^ 2 := Real.sq_sqrt hpos.le
    have hs0 : 0 < Real.sqrt (a ^ 2 + 2 * b ^ 2) := Real.sqrt_pos.mpr hpos
    refine ⟨-Real.sqrt (a ^ 2 + 2 * b ^ 2), 0, Real.sqrt (a ^ 2 + 2 * b ^ 2), by linarith, hs0, ?_⟩
    rw [OMA.comb370883]
    exact OMA.cp370883 a b _ hs2
