import OMAStatements.S_arxiv_1905_12123

/-!
# Simplicity of the discrete sine process
Credit: @Oceanswave

Lagarias and Rodgers, Higher Correlations and the Alternative Hypothesis,
Proposition 4.4. On the diagonal, the two rows of the correlation determinant
coincide. Thus the second factorial multiplicity vanishes almost surely at
each site. The lattice is countable.
-/

open MeasureTheory OMA.S_arxiv_1905_12123

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_12123.main := by
  intro Ω _ μ _ a _ _ m hm pair
  apply ae_all_iff.mpr
  intro x
  have zero := pair x x
  simp [Matrix.det_fin_two] at zero
  have measurable : Measurable (jointCount m x x) := by
    let f : ℕ → ENNReal := fun t => ((t * (t-1) : ℕ) : ENNReal)
    change Measurable (fun ω => jointCount m x x ω)
    simpa only [f, jointCount, eq_self, if_true,Function.comp_def] using (measurable_of_countable f).comp (hm x)
  filter_upwards [(lintegral_eq_zero_iff measurable).mp zero] with ω h
  have h' : (m ω x) * (m ω x - 1) = 0 := by
    apply (Nat.cast_eq_zero (R := ENNReal)).mp
    simpa only [jointCount, eq_self, if_true, Pi.zero_apply] using h
  rcases Nat.mul_eq_zero.mp h' with h0 | h1 <;> omega
