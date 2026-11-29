import OMAStatements.S_arxiv_2501_00157

-- Counterexample: three copies of the edge univ on Fin 3 over ZMod 3 with all coefficients 1,
-- so p = (x0+x1+x2)^3 = x0^3+x1^3+x2^3 while the density is 1 (ceiling computed by the kernel).
open MvPolynomial OMA.S_arxiv_2501_00157 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2501_00157.main) := fun h => by
  obtain ⟨d, hd, hb⟩ := h (ZMod 3) 3 3 ⊤ 1 (by decide) (by decide)
  have : ∀ i, .single i 3 ≠ d := fun i e => absurd (hb i) (by simp [← e]; decide +kernel)
  simp_all [hypergraphPoly, sum_pow_char, coeff_sum, coeff_X_pow]
