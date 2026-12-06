import OMAStatements.S_mo_8553

-- Reduction mo-8553.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_8553_R1

open OMA.S_mo_8553

def H1 : Prop := (∀ (E : Type) [AddCommGroup E] [Module ℝ E],
      letI := finest E
      IsTopologicalAddGroup E ∧ ContinuousSMul ℝ E ∧ LocallyConvexSpace ℝ E ∧ T2Space E)

def H2 : Prop := (∀ (E F : Type) [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]
      (t : TopologicalSpace F) (f : E →ₗ[ℝ] F),
      letI := t
      PolynormableSpace ℝ F → @Continuous E F (finest E) t f)

def H3 : Prop := (∀ (V W V' W' : Type) [AddCommGroup V] [AddCommGroup W]
      [AddCommGroup V'] [AddCommGroup W'] [Module ℝ V] [Module ℝ W]
      [Module ℝ V'] [Module ℝ W'] [TopologicalSpace V] [TopologicalSpace W]
      [TopologicalSpace V'] [TopologicalSpace W'] [IsTopologicalAddGroup W]
      [IsTopologicalAddGroup W'] [ContinuousSMul ℝ W] [ContinuousSMul ℝ W']
      (h : V' →L[ℝ] V) (g : W →L[ℝ] W'),
      @Continuous (V →L[ℝ] W) (V' →L[ℝ] W') (finest _) (finest _)
        (fun T => g.comp (T.comp h)))

def H4 : Prop := (∀ T : ℝ →L[ℝ] H, ‖T‖ = ‖T 1‖) ∧ (∃ f : (ℝ →L[ℝ] H) →ₗ[ℝ] ℝ,
      @Continuous (ℝ →L[ℝ] H) ℝ (finest _) inferInstance f ∧ ¬ Continuous f)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_8553.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_8553_R1
