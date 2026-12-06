import OMAStatements.S_mo_147042
import Mathlib.Tactic

/-!
# Proof for MO 147042 (The first-power multinomial sum)

Evaluating the multinomial theorem `(∑ i : Fin s, f i) ^ n` at the constant function `f _ = 1`
gives `s ^ n = ∑ k ∈ univ.piAntidiag n, Nat.multinomial univ k`.
-/

/-- Proves `OMA.S_mo_147042.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_147042.main := by
  intro s n
  have h := (Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin s)) (fun _ => (1 : ℕ)) n).symm
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using h
