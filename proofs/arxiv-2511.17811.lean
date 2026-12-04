import OMAStatements.S_arxiv_2511_17811
import Mathlib

/-!
Entry `(q, p)` of the square is the sum over `r` of
`(s q / s r) * c q r * ((s r / s p) * c r p)`. When `c q r` and `c r p` are both nonzero,
`s r ∣ s q` and `s p ∣ s r`, so the two integer quotients multiply to `s q / s p`; otherwise the
term is zero. Hence the entry is `(s q / s p) * (c * c) q p = 0`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_17811.main := by
  intro P _ _ s hs c hdiv hsq
  ext q p
  have hterm : ∀ r, OMA.S_arxiv_2511_17811.invariantDifferential s c q r *
      OMA.S_arxiv_2511_17811.invariantDifferential s c r p =
      (s q / s p) * (c q r * c r p) := by
    intro r
    unfold OMA.S_arxiv_2511_17811.invariantDifferential
    by_cases h1 : c q r = 0
    · rw [h1]
      ring
    by_cases h2 : c r p = 0
    · rw [h2]
      ring
    obtain ⟨a, ha⟩ := hdiv q r h1
    obtain ⟨b, hb⟩ := hdiv r p h2
    have e1 : s q / s r = a := by
      rw [ha]
      exact Int.mul_ediv_cancel_left a (hs r).ne'
    have e2 : s r / s p = b := by
      rw [hb]
      exact Int.mul_ediv_cancel_left b (hs p).ne'
    have e3 : s q / s p = b * a := by
      rw [ha, hb, mul_assoc]
      exact Int.mul_ediv_cancel_left (b * a) (hs p).ne'
    rw [e1, e2, e3]
    ring
  rw [Matrix.mul_apply, Matrix.zero_apply]
  simp only [hterm]
  rw [← Finset.mul_sum, ← Matrix.mul_apply, hsq, Matrix.zero_apply, mul_zero]
