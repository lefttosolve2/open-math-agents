import OMAStatements.S_arxiv_1803_09558
import Mathlib
 theorem OMA.solution : type_of% @OMA.S_arxiv_1803_09558.main := by
  intro k _ p _ hp f hf hs
  have hn : ∀ b : LaurentSeries k, b ^ p ≠ f := by
    intro b hb
    have hord : f.order = p • b.order := by rw [← hb, HahnSeries.order_pow]
    have hd : (p : ℤ) ∣ f.order := by
      rw [hord, nsmul_eq_mul]
      exact dvd_mul_right _ _
    have hz := hs f.order hd
    have hz' : f = 0 := by simpa using hz
    exact hf hz'
  letI : Fact (Irreducible (Polynomial.X ^ p - Polynomial.C f)) :=
    ⟨X_pow_sub_C_irreducible_of_prime hp hn⟩
  exact Field.toIsField _
