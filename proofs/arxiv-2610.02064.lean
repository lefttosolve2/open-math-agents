import OMAStatements.S_arxiv_2610_02064

open InnerProductSpace TopologicalSpace

-- Cahen–Garban–Sepúlveda, Lemma 2.6. A countable basis makes the dual
-- separable. Riesz then transports the Hilbert expansion to the dual.
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_02064.main := by
  intro H _ _ _ _ _ b
  have : SeparableSpace H := by
    apply isSeparable_univ_iff.mp
    have hs := ((Set.countable_range b).isSeparable.span (R := ℝ)).closure
    change IsSeparable ((Submodule.span ℝ (Set.range b)).topologicalClosure : Set H) at hs
    simpa only [b.dense_span, Submodule.top_coe] using hs
  have : SecondCountableTopology (StrongDual ℝ H) :=
    (toDual ℝ H).symm.toHomeomorph.secondCountableTopology
  constructor
  · apply Measurable.tsum
    intro i
    exact (measurable_pi_apply i).smul measurable_const
  · intro φ
    let T := toDual ℝ H
    have hs := (b.hasSum_repr (T.symm φ)).mapL T.toContinuousLinearEquiv.toContinuousLinearMap
    have hcoeff (i : ℕ) : b.repr (T.symm φ) i = φ (b i) := by
      rw [b.repr_apply_apply, real_inner_comm, toDual_symm_apply]
    simpa [T, hcoeff] using hs.tsum_eq
