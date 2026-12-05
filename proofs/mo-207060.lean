import OMAStatements.S_mo_207060
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_207060.main := by
  intro v ω p q hp hvp hvq
  have hp0 := congrArg (fun f : Fin 3 → ℝ => f 0) hvp
  have hp1 := congrArg (fun f : Fin 3 → ℝ => f 1) hvp
  have hp2 := congrArg (fun f : Fin 3 → ℝ => f 2) hvp
  have hq0 := congrArg (fun f : Fin 3 → ℝ => f 0) hvq
  have hq1 := congrArg (fun f : Fin 3 → ℝ => f 1) hvq
  have hq2 := congrArg (fun f : Fin 3 → ℝ => f 2) hvq
  have hcross : crossProduct ω (p - q) = 0 := by
    ext i
    fin_cases i <;> simp [crossProduct] at * <;> linarith
  constructor
  · exact hcross
  · intro hli
    have hn : crossProduct ω (p - q) ≠ 0 :=
      (crossProduct_ne_zero_iff_linearIndependent).mpr hli
    exact hn hcross
