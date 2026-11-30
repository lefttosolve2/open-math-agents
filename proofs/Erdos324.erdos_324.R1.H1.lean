import OMAReductions.R_Erdos324_erdos_324_R1

/- Polynomial synthesis and swap symmetry for the existing conditional H1.
   The coefficient data are supplied by H1's antecedent. The existence of those
   data is the separate H2; this proof does not invoke the imported conjecture. -/

open scoped Polynomial

theorem OMA.solution : OMA.R_Erdos324_erdos_324_R1.H1 := by
  classical
  rintro ⟨d, c, hc⟩
  let f : ℤ[X] :=
    ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i.1 + 1)
  have heval (n : ℕ) :
      f.eval (n : ℤ) = ∑ i : Fin d, c i * (n : ℤ) ^ (i.1 + 1) := by
    simp only [f, Polynomial.eval_finsetSum, Polynomial.eval_C_mul,
      Polynomial.eval_X_pow]
  refine ⟨f, ?_⟩
  rintro ⟨a₁, b₁⟩ hab₁ ⟨a₂, b₂⟩ hab₂ heq
  change a₁ < b₁ at hab₁
  change a₂ < b₂ at hab₂
  change f.eval (a₁ : ℤ) + f.eval (b₁ : ℤ) =
    f.eval (a₂ : ℤ) + f.eval (b₂ : ℤ) at heq
  simp only [heval] at heq
  rcases le_total a₁ a₂ with hle | hle
  · obtain ⟨ha, hb⟩ := hc a₁ b₁ a₂ b₂ hab₁ hab₂ hle heq
    exact Prod.ext ha hb
  · obtain ⟨ha, hb⟩ := hc a₂ b₂ a₁ b₁ hab₂ hab₁ hle heq.symm
    exact Prod.ext ha.symm hb.symm
