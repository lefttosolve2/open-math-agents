import OMAStatements.S_mo_23916
import Mathlib

namespace MO23916Aux

theorem h2 : 113317 ^ 622300 % 622301 = 1 := by decide +kernel

theorem h3 : 113317 ^ 86500 % 622301 = 151627 := by decide +kernel

theorem key (E : ℕ) (h1 : E % 622300 = 86500) : 113317 ^ E % 622301 = 151627 := by
  have hE : E = 622300 * (E / 622300) + 86500 := by
    rw [← h1]; exact (Nat.div_add_mod _ _).symm
  rw [hE, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (113317 ^ 622300), h2, one_pow, h3]
  norm_num

theorem h1 : (202000 ^ 102007) % 622300 = 86500 := by decide +kernel

end MO23916Aux

theorem OMA.solution : type_of% @OMA.S_mo_23916.main :=
  MO23916Aux.key _ MO23916Aux.h1
