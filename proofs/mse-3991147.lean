import OMAStatements.S_mse_3991147
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3991147.main := by
  intro x hx
  have hm : StrictMono (fun x : ℝ => Real.exp x + x ^ 3 + x) :=
    (Real.exp_strictMono.add (Odd.strictMono_pow (by decide))).add strictMono_id
  have e0 : Real.exp 0 + (0 : ℝ) ^ 3 + 0 = 1 := by simp
  apply hm.injective
  show Real.exp x + x ^ 3 + x = Real.exp 0 + 0 ^ 3 + 0
  rw [e0]
  linarith
