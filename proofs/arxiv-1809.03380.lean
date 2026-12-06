import OMAStatements.S_arxiv_1809_03380

namespace OMA.P_arxiv_1809_03380

open OMA.S_arxiv_1809_03380
open MeasureTheory Matrix

private lemma integral_mulVec {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) {f : Ω → Fin q → ℝ} (hf : Integrable f P) :
    (∫ ω, M *ᵥ f ω ∂P) = M *ᵥ ∫ ω, f ω ∂P := by
  let L : (Fin q → ℝ) →L[ℝ] (Fin p → ℝ) := M.mulVecLin.toContinuousLinearMap
  have h := L.integral_comp_comm hf
  exact h

private lemma integrable_mulVec {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) {f : Ω → Fin q → ℝ} (hf : Integrable f P) :
    Integrable (fun ω => M *ᵥ f ω) P := by
  let L : (Fin q → ℝ) →L[ℝ] (Fin p → ℝ) := M.mulVecLin.toContinuousLinearMap
  exact L.integrable_comp hf

theorem solution : type_of% @OMA.S_arxiv_1809_03380.main := by
  intro Ω _ P _ n m r s A B D K x₀ W μ₀ V hx hw hμ hW
  set Y : Ω → Fin n → ℝ := fun ω => A *ᵥ (x₀ ω - μ₀) + D *ᵥ W ω
  set U : Ω → Fin m → ℝ := fun ω => V + K *ᵥ Y ω
  set X : Ω → Fin n → ℝ := fun ω => A *ᵥ x₀ ω + B *ᵥ U ω + D *ᵥ W ω
  have hsub_int : Integrable (fun ω => x₀ ω - μ₀) P := hx.sub (integrable_const μ₀)
  have hY_int : Integrable Y P :=
    (integrable_mulVec P A hsub_int).add (integrable_mulVec P D hw)
  have hY_mean : (∫ ω, Y ω ∂P) = 0 := by
    dsimp only [Y]
    rw [integral_add (integrable_mulVec P A hsub_int) (integrable_mulVec P D hw),
      integral_mulVec P A hsub_int, integral_mulVec P D hw,
      integral_sub hx (integrable_const μ₀), hμ, integral_const, probReal_univ, one_smul,
      sub_self, hW, mulVec_zero, mulVec_zero, add_zero]
  have hU_int : Integrable U P :=
    (integrable_const V).add (integrable_mulVec P K hY_int)
  have hU_mean : (∫ ω, U ω ∂P) = V := by
    dsimp only [U]
    rw [integral_add (integrable_const V) (integrable_mulVec P K hY_int),
      integral_const, probReal_univ, one_smul, integral_mulVec P K hY_int, hY_mean,
      mulVec_zero, add_zero]
  have hX_mean : (∫ ω, X ω ∂P) = A *ᵥ μ₀ + B *ᵥ V := by
    dsimp only [X]
    have hAB_int : Integrable (fun ω => A *ᵥ x₀ ω + B *ᵥ U ω) P :=
      (integrable_mulVec P A hx).add (integrable_mulVec P B hU_int)
    rw [integral_add hAB_int (integrable_mulVec P D hw),
      integral_add (integrable_mulVec P A hx) (integrable_mulVec P B hU_int),
      integral_mulVec P A hx, integral_mulVec P B hU_int, integral_mulVec P D hw,
      hμ, hU_mean, hW, mulVec_zero, add_zero]
  refine ⟨hX_mean, fun ω => ?_⟩
  rw [hX_mean]
  dsimp only [X, U, Y]
  rw [mulVec_add, add_mulVec, one_mulVec, mulVec_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, mulVec_sub]
  ring

end OMA.P_arxiv_1809_03380

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_03380.main :=
  OMA.P_arxiv_1809_03380.solution
