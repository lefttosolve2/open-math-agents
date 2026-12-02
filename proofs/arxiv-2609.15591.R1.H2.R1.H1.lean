import OMAReductions.R_arxiv_2609_15591_R1_H2_R1

/-!
# arXiv:2609.15591, step `R1.H2.R1.H1`: squared eigenvalues give the spectral bound.

Suppose a signing `σ` of a graph has every eigenvalue `ν` of the square of the signed adjacency
operator bounded by `4(d - 1)`. If `μ` is an eigenvalue of the operator itself, then `μ ^ 2` is an
eigenvalue of its square (`Module.End.HasEigenvalue.pow`), hence `μ ^ 2 ≤ 4(d - 1)`. Taking square
roots, `|μ| ≤ 2 √(d - 1)`. So the squared bound for `σ` is exactly the spectral bound needed for
`σ` itself.
-/

theorem OMA.solution : OMA.R_arxiv_2609_15591_R1_H2_R1.H1 := by
  intro h d hd V instF instD G instAdj hram hcol
  obtain ⟨σ, hsig, hb⟩ := h d hd V G hram hcol
  refine ⟨σ, hsig, fun μ hμ => ?_⟩
  have h2 : Module.End.HasEigenvalue ((Matrix.toLin' (OMA.S_arxiv_2609_15591.signedAdj G σ)) ^ 2) (μ ^ 2) :=
    hμ.pow 2
  have hle : μ ^ 2 ≤ 4 * ((d : ℝ) - 1) := hb (μ ^ 2) h2
  have h0 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have h3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hsq : μ ^ 2 ≤ (2 * Real.sqrt ((d : ℝ) - 1)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h0]
    linarith
  have hpos : (0 : ℝ) ≤ 2 * Real.sqrt ((d : ℝ) - 1) := by
    have h := Real.sqrt_nonneg ((d : ℝ) - 1)
    linarith
  exact abs_le_of_sq_le_sq hsq hpos
