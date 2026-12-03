import OMAStatements.S_mo_310304

namespace OMA.P_mo_310304

open OMA.S_mo_310304
open MeasureTheory

theorem solution : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (K : NNReal)
    (f : ℝ → ℝ) (hf : LipschitzWith K f) (h0 : f 0 = 0),
    (∀ u : Ω → ℝ, MemLp u 2 μ → MemLp (f ∘ u) 2 μ) ∧
    LipschitzWith K (hf.compLp h0 : Lp ℝ 2 μ → Lp ℝ 2 μ) := by
  intro Ω _ μ K f hf h0
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  refine ⟨fun u hu => ?_, hf.lipschitzWith_compLp h0⟩
  have h1 := hf.coeFn_compLp h0 (hu.toLp u)
  have h2 : f ∘ (hu.toLp u) =ᵐ[μ] f ∘ u := hu.coeFn_toLp.mono fun x hx => by simp [hx]
  exact (Lp.memLp (hf.compLp h0 (hu.toLp u))).ae_eq (h1.trans h2)

end OMA.P_mo_310304

theorem OMA.solution : type_of% @OMA.S_mo_310304.main := OMA.P_mo_310304.solution
