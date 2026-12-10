import OMAStatements.S_mo_391426
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_391426.main := by
  intro n k E
  refine ⟨?_, Finset.card_powersetCard k E, ?_⟩
  · intro S
    unfold OMA.S_mo_391426.enumerate
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · grind
    · grind
  · rw [Finset.card_powersetCard]
    have hE : E.card ≤ n * n := by
      have := Finset.card_le_univ E
      simp_all
    calc E.card.choose k ≤ E.card ^ k := Nat.choose_le_pow _ _
      _ ≤ (n * n) ^ k := Nat.pow_le_pow_left hE k
      _ = n ^ (2 * k) := by rw [pow_mul, sq]
