import OMAStatements.S_arxiv_2208_08633

-- Reduction arxiv-2208.08633.R1 of Constructing Well-bounded Operators not of type (B) on a Class of Inductive Limits
-- Credit: @para1lel
-- Use the finite-spectrum route to weak compactness of the pointwise calculus.

namespace OMA.R_arxiv_2208_08633_R1

open Set OMA.S_arxiv_2208_08633

/-- A nonreflexive Banach space on which every well-bounded operator has finite spectrum. -/
def H1 : Prop :=
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X),
    ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X) ∧
    ∀ (T : X →L[ℂ] X) (a b : ℝ), a < b → boundedOn a b T → (spectrum ℂ T).Finite

/-- A finite-spectrum well-bounded operator has a finite-dimensional polynomial calculus. -/
def H2 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (T : X →L[ℂ] X) (a b : ℝ), a < b → boundedOn a b T → (spectrum ℂ T).Finite →
    ∃ V : Submodule ℂ (X →L[ℂ] X), FiniteDimensional ℂ V ∧
      ∀ q : Polynomial ℂ, Polynomial.aeval T q ∈ V

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2208_08633.main := by
  intro hspace hcalculus
  obtain ⟨X, instAdd, instSpace, instComplete, hnonreflexive, hfinite⟩ := hspace
  let : NormedAddCommGroup X := instAdd
  let : NormedSpace ℂ X := instSpace
  let : CompleteSpace X := instComplete
  refine ⟨X, instAdd, instSpace, instComplete, hnonreflexive, ?_⟩
  intro T hT
  obtain ⟨a, b, hab, hbound⟩ := hT
  obtain ⟨V, hV, hmem⟩ := hcalculus X T a b hab hbound (hfinite T a b hab hbound)
  let : FiniteDimensional ℂ V := hV
  let : ProperSpace V := FiniteDimensional.proper ℂ V
  obtain ⟨C, hC, hCbound⟩ := hbound
  refine ⟨a, b, hab, ⟨C, hC, hCbound⟩, ?_⟩
  intro x
  let evaluate : V → WeakSpace ℂ X := fun A => toWeakSpace ℂ X (A.val x)
  have hcont : Continuous evaluate :=
    (toWeakSpaceCLM ℂ X).continuous.comp
      ((ContinuousLinearMap.apply ℂ X x).continuous.comp continuous_subtype_val)
  have hcompact : IsCompact (evaluate '' Metric.closedBall 0 C) :=
    (isCompact_closedBall (0 : V) C).image hcont
  refine hcompact.of_isClosed_subset isClosed_closure (closure_minimal ?_ hcompact.isClosed)
  rintro _ ⟨q, hq, rfl⟩
  refine ⟨⟨Polynomial.aeval T q, hmem q⟩, mem_closedBall_zero_iff.mpr ?_, rfl⟩
  exact (hCbound q).trans (mul_le_of_le_one_right hC.le hq)

end OMA.R_arxiv_2208_08633_R1
