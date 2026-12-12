import OMAStatements.S_mo_160506
import Mathlib

/-!
If w is not the identity, pick i with w i ≠ i and x with χ_i x ≠ χ_(w i) x. Evaluate both
sides at the torus element with x at place w i and 1 elsewhere: the left side is χ_i x and
the right side is χ_(w i) x, a contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_160506.main := by
  intro p _ n χ _ hne w
  constructor
  · intro h
    by_contra hw
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ i := by
      by_contra hcon
      exact hw (Equiv.ext fun i => not_not.mp (not_exists.mp hcon i))
    obtain ⟨x, hx⟩ := hne i (w i) (Ne.symm hi)
    have ht := h (Function.update (fun _ => (1 : ℚ_[p]ˣ)) (w i) x)
    have hL : ∏ k, χ k (Function.update (fun _ => (1 : ℚ_[p]ˣ)) (w i) x (w k)) = χ i x := by
      rw [Finset.prod_eq_single i]
      · rw [Function.update_self]
      · intro k _ hk
        simp only [Function.update_of_ne (fun e => hk (w.injective e)), map_one]
      · intro hi'
        exact absurd (Finset.mem_univ i) hi'
    have hR : ∏ k, χ k (Function.update (fun _ => (1 : ℚ_[p]ˣ)) (w i) x k) = χ (w i) x := by
      rw [Finset.prod_eq_single (w i)]
      · rw [Function.update_self]
      · intro k _ hk
        simp only [Function.update_of_ne hk, map_one]
      · intro hi'
        exact absurd (Finset.mem_univ (w i)) hi'
    rw [hL, hR] at ht
    exact hx (by rw [ht, mul_inv_cancel])
  · intro hw t
    rw [hw]
    rfl
