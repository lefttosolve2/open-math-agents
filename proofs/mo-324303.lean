import OMAStatements.S_mo_324303
import Mathlib
open Set

 theorem OMA.solution : type_of% @OMA.S_mo_324303.main := by
  dsimp
  constructor
  · intro y hy
    have hw : ‖(EuclideanSpace.single 0 (1 / 2 : ℝ) : EuclideanSpace ℝ (Fin 4))‖ = 1 / 2 := by
      rw [EuclideanSpace.norm_single]
      norm_num
    calc
      ‖y + EuclideanSpace.single 0 (1 / 2 : ℝ)‖ ≤ ‖y‖ + ‖EuclideanSpace.single 0 (1 / 2 : ℝ)‖ := norm_add_le _ _
      _ < 1 / 4 + 1 / 2 := add_lt_add_of_lt_of_le hy (le_of_eq hw)
      _ < 1 := by norm_num
  constructor
  · intro y
    simpa using (hasFDerivAt_id y).add_const (EuclideanSpace.single 0 (1 / 2 : ℝ))
  · rintro ⟨φ, h₁, h₂⟩
    have hzero : ‖(0 : EuclideanSpace ℝ (Fin 4))‖ < 1 / 4 := by norm_num
    have hz₁ := h₁ 0 hzero
    have hz₂ := h₂ 0 hzero
    have hw : (EuclideanSpace.single 0 (1 / 2 : ℝ) : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
      intro h
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => ‖v‖) h
      norm_num [EuclideanSpace.norm_single] at hc
    apply hw
    simpa using hz₂.symm.trans hz₁
