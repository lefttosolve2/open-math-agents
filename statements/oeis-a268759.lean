import Mathlib

/-!
# Outermost entries in powers of the Jordan–Schwinger angular momentum matrix

Source: https://oeis.org/A268759 (Bradley Klee, 2016). Credit: @billylubanski.
The conjecture describes dependence on binomial coefficients. We state the
explicit coefficient with the normalization of the entry's p = 2 identity.
Spin n/2 contributes the (n+1)-dimensional block with local indices 0,…,n.
Adding n(n+1)/2+1 gives the one-based indices of the infinite block matrix.
-/

namespace OMA.S_oeis_a268759

/-- The real symmetric first angular momentum component in units with ħ = 1. -/
noncomputable def spinX (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j =>
  if i.val + 1 = j.val then Real.sqrt (((i.val+1 : ℕ) : ℝ) * (n-i.val : ℕ)) / 2
  else if j.val + 1 = i.val then Real.sqrt (((j.val+1 : ℕ) : ℝ) * (n-j.val : ℕ)) / 2
  else 0

theorem main : ∀ (n p k : ℕ) (h : k+p ≤ n),
    (spinX n ^ p) ⟨k, by omega⟩ ⟨k+p, by omega⟩ =
      ((p.factorial : ℝ) / 2^p) *
        Real.sqrt (((k+p).choose p : ℝ) * ((n-k).choose p : ℝ)) := by
  sorry

end OMA.S_oeis_a268759
