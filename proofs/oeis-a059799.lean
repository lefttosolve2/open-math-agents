import OMAStatements.S_oeis_a059799
import Mathlib

/-! Proof. `IsA059799 s` prescribes exactly which `n` belong to `s`, so
`{n | n.Prime ∧ ∃ k, k ^ 2 = n + reverseDecimal n}` satisfies it, and any `t` satisfying it has
the same elements, hence equals it by extensionality. -/

namespace OMA.P_a059799
open OMA.S_oeis_a059799

theorem result : type_of% @OMA.S_oeis_a059799.main :=
  ⟨{n | Nat.Prime n ∧ ∃ k : ℕ, k ^ 2 = n + reverseDecimal n}, fun _ => Iff.rfl,
    fun _ ht => Set.ext fun n => ht n⟩

end OMA.P_a059799

theorem OMA.solution : type_of% @OMA.S_oeis_a059799.main := OMA.P_a059799.result
