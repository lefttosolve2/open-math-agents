import OMAReductions.R_opg_p_vs_bpp_R1
import Mathlib

/-!
If `V` agrees with `L x` on at least two thirds of the random strings, then the number `c` of
accepting strings is either at least two thirds or at most one third of all strings, so `V`
satisfies the promise, and the majority vote `2 ^ m < 2 * c` equals `L x`. Hence the promise
derandomisation hypothesis puts `L` in polynomial time.
-/

open Computability in
theorem OMA.solution : OMA.R_opg_p_vs_bpp_R1.H1 := by
  intro h L ⟨p, V, hV, hL⟩
  have key : ∀ x : ℕ,
      ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter
          fun r => V (Nat.pair x r) = true).card +
        ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter
          fun r => V (Nat.pair x r) = false).card = 2 ^ p.eval (encodeNat x).length := by
    intro x
    have h1 := Finset.card_filter_add_card_filter_not
      (s := Finset.range (2 ^ p.eval (encodeNat x).length)) (fun r => V (Nat.pair x r) = true)
    simpa using h1
  have hpos : ∀ x : ℕ, 0 < 2 ^ p.eval (encodeNat x).length := fun x => by positivity
  have hprom := h p V hV (fun x => by
    have hx := hL x
    have hk := key x
    dsimp only
    cases hLx : L x
    · rw [hLx] at hx
      left
      omega
    · rw [hLx] at hx
      right
      exact hx)
  have hfun : L = fun x : ℕ =>
      decide (2 ^ p.eval (encodeNat x).length <
        2 * ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter
          fun r => V (Nat.pair x r) = true).card) := by
    funext x
    have hx := hL x
    have hk := key x
    have hp := hpos x
    cases hLx : L x
    · rw [hLx] at hx
      symm
      rw [decide_eq_false_iff_not]
      omega
    · rw [hLx] at hx
      symm
      rw [decide_eq_true_eq]
      omega
  rw [hfun]
  exact hprom
