import OMAStatements.S_mse_2254084
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2254084.main := by
  refine ⟨fun x => x ^ 3, (Odd.strictMono_pow (by decide : Odd 3)).injective, 0, ?_⟩
  first
    | simp
    | norm_num [deriv_pow]
