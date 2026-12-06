import OMAStatements.S_mo_149397
import Mathlib.Tactic

/-!
# Proof for MO 149397 (Deterministic inclusion for an upper tail of an average)

If every `X i < t` for `i : Fin n` with `0 < n`, then `(∑ i, X i) / n < t`, contradicting
`t ≤ (∑ i, X i) / n`.
-/

/-- Proves `OMA.S_mo_149397.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_149397.main := by
  intro n hn X t ht
  by_contra h
  push_neg at h
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hsum : ∑ i : Fin n, X i < ∑ _i : Fin n, t :=
    Finset.sum_lt_sum_of_nonempty hne fun i _ => h i
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiv : (∑ i : Fin n, X i) / n < t := by
    rw [div_lt_iff₀ hn0]
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using hsum
  linarith
