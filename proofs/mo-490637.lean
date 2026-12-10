import OMAStatements.S_mo_490637
import Mathlib

namespace P11j0X490637
open OMA.S_mo_490637


theorem mainP : ∀ n ∈ Finset.Icc 7 150,
    2 * E (n / 3) (fun k => Nat.choose (n - 1 - 2 * k) k) ≥ E (n / 3) (fun k => Nat.choose (n - 2 * k) k) := by
  decide +kernel

end P11j0X490637

theorem OMA.solution : type_of% @OMA.S_mo_490637.main := P11j0X490637.mainP
