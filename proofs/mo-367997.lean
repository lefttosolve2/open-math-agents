import OMAStatements.S_mo_367997
import Mathlib

namespace OMA.P367997

open OMA.S_mo_367997

theorem pclt {n : ℕ} (hn : 1 ≤ n) : Nat.primeCounting n < n := by
  have hs : Nat.primesLE n ⊆ Finset.Icc 2 n := by
    intro p hp
    rw [Nat.mem_primesLE] at hp
    simp only [Finset.mem_Icc]
    exact ⟨hp.2.two_le, hp.1⟩
  have := Finset.card_le_card hs
  rw [Nat.primesLE_card_eq_primeCounting] at this
  simp at this
  omega

theorem aux : ∀ n : ℕ, 1 ≤ n → a 1 n = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [a]
    by_cases h : n ≤ max 1 1
    · rw [dif_pos h]; simp at h; omega
    · rw [dif_neg h]
      have h1 := pclt (n := n) hn
      have h2 : 0 < Nat.primeCounting n := by
        rw [Nat.pos_iff_ne_zero, Ne, Nat.primeCounting_eq_zero_iff]; simp at h; omega
      rw [ih _ h1 h2, ih (n - Nat.primeCounting n) (by omega) (by omega)]
      omega

end OMA.P367997

theorem OMA.solution : type_of% @OMA.S_mo_367997.main := OMA.P367997.aux
