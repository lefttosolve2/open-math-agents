import OMAStatements.S_mo_375913
import Mathlib

/-! The set is `Nat.finMulAntidiag k n`; for squarefree n its size is k^ω(n)
(`Nat.card_finMulAntidiag_of_squarefree`: each prime factor goes to one of the k slots). -/

theorem OMA.solution : type_of% @OMA.S_mo_375913.main := by
  intro k n _ hn hsq
  have hs : {f : Fin k → ℕ | ∏ i, f i = n} = ↑(Nat.finMulAntidiag k n) := by
    ext f
    simp [Nat.mem_finMulAntidiag, hn.ne']
  rw [hs, Set.ncard_coe_finset, Nat.card_finMulAntidiag_of_squarefree hsq,
    ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset, Nat.toFinset_factors]
