import OMAStatements.S_mo_309702
import Mathlib

/-!
The statement is false. Take the chain `z` with `z i false false = 1` and every other value `0`.
It is a cycle at `U = 0`: each of the eight sums is `0` or `1 + 1`. Suppose a polynomial cycle `p`
and a chain `b` exist as claimed. The cycle condition for the constant state `false` reads
`X * (p 0 false false + p 1 false false + p 2 false false) = 0`, so the three polynomials sum to
zero, and so do their values at `0`. The boundary `d1 0 b` vanishes on the labels `false false`,
so each of these three values equals `z i false false = 1`. Their sum is `3 = 1` in `ZMod 2`,
which is not zero.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_309702.main) := by
  intro h
  obtain ⟨p, hp, b, hb⟩ := h (fun _ a c => if a || c then 0 else 1) (by decide +kernel)
  have h0 := hp fun _ => false
  simp only [OMA.S_mo_309702.d2, OMA.S_mo_309702.split] at h0
  rw [← Finset.mul_sum] at h0
  have h1 : ∑ i, p i false false = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h Polynomial.X_ne_zero
    · exact h
  have h2 := congrArg (Polynomial.eval 0) h1
  rw [Polynomial.eval_finsetSum] at h2
  have h3 : ∀ i, (p i false false).eval 0 = 1 := by
    intro i
    have h4 := hb i false false
    simp [OMA.S_mo_309702.d1, OMA.S_mo_309702.split] at h4
    exact h4.symm
  simp only [h3, Polynomial.eval_zero] at h2
  exact absurd h2 (by decide)
