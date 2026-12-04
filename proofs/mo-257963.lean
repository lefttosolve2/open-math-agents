import OMAStatements.S_mo_257963
import Mathlib

open MeasureTheory Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_257963.main := by
  intro d N m μ _ Y hA horth hrot x r
  set A := μ.real Set.univ
  have hc y : ∑ i, Y i y ^ 2 = ∑ i, Y i x ^ 2 := by
    obtain ⟨U, hU, hxy⟩ := hrot x y
    have := Matrix.dotProduct_transpose_mulVec U (fun i => Y i x) (U *ᵥ fun i => Y i x)
    rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, hxy] at this
    simpa [dotProduct, pow_two] using this.symm
  have hs : ∑ i, Y i x ^ 2 = N / A := by
    rw [eq_div_iff hA.ne']
    calc _ = ∫ y, ∑ i, Y i y ^ 2 ∂μ := by simp [hc, A, mul_comm]
      _ = N := by
        rw [integral_finsetSum _ fun i _ => by simpa [pow_two] using (horth i i).1]
        simp [pow_two, (horth _ _).2]
  simp only [mul_pow, ← Finset.mul_sum, hs, Real.sq_sqrt hA.le]
  refine ⟨by ring, by field_simp; ring, by field_simp; ring, ?_⟩
  rcases N.eq_zero_or_pos with rfl | h
  · simp
  have : (0:ℝ) < N := by positivity
  rw [div_eq_iff hA.ne']
  constructor
  · intro e; right; nlinarith [mul_pos this hA]
  · rintro (h | h) <;> simp_all
