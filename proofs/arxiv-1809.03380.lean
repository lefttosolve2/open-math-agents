import OMAStatements.S_arxiv_1809_03380

namespace OMA.X_arxiv_1809_03380
open MeasureTheory Matrix

theorem mv_int {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a b : ℕ}
    (M : Matrix (Fin a) (Fin b) ℝ) {f : Ω → Fin b → ℝ} (hf : Integrable f P) :
    Integrable (fun ω => M *ᵥ f ω) P ∧ (∫ ω, M *ᵥ f ω ∂P) = M *ᵥ ∫ ω, f ω ∂P := by
  let Lc := LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)
  have hL : ∀ x, Lc x = M *ᵥ x := fun x => rfl
  refine ⟨?_, ?_⟩
  · simpa [hL] using Lc.integrable_comp hf
  · simpa [hL] using Lc.integral_comp_comm hf

end OMA.X_arxiv_1809_03380

open MeasureTheory Matrix OMA.X_arxiv_1809_03380 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_03380.main := by
  intro Ω _ P _ n m r s A B D K x₀ W μ₀ V hx hw hμ hW Y U X
  have hx0 : Integrable (fun ω => x₀ ω - μ₀) P := hx.sub (integrable_const _)
  have hY1 := mv_int A hx0
  have hY2 := mv_int D hw
  have hYi : Integrable Y P := hY1.1.add hY2.1
  have hYint : (∫ ω, Y ω ∂P) = 0 := by
    show (∫ ω, A *ᵥ (x₀ ω - μ₀) + D *ᵥ W ω ∂P) = 0
    rw [integral_add hY1.1 hY2.1, hY1.2, hY2.2, integral_sub hx (integrable_const _), hμ,
      integral_const, hW]
    simp
  have hBK := mv_int (B * K) hYi
  have hA := mv_int A hx
  have hXeq : X = fun ω => (A *ᵥ x₀ ω + B *ᵥ V) + (B * K) *ᵥ Y ω + D *ᵥ W ω := by
    funext ω
    show A *ᵥ x₀ ω + B *ᵥ (V + K *ᵥ Y ω) + D *ᵥ W ω = _
    rw [mulVec_add, mulVec_mulVec]
    abel
  have hEX : (∫ ω, X ω ∂P) = A *ᵥ μ₀ + B *ᵥ V := by
    rw [hXeq]
    show (∫ ω, (A *ᵥ x₀ ω + B *ᵥ V + (B * K) *ᵥ Y ω) + D *ᵥ W ω ∂P) = _
    have i1 : Integrable (fun ω => A *ᵥ x₀ ω + B *ᵥ V) P := hA.1.add (integrable_const _)
    have i2 : Integrable (fun ω => A *ᵥ x₀ ω + B *ᵥ V + (B * K) *ᵥ Y ω) P := i1.add hBK.1
    rw [integral_add i2 hY2.1, integral_add i1 hBK.1,
      integral_add hA.1 (integrable_const (B *ᵥ V)), hA.2, hμ, hBK.2, hYint, hY2.2, hW,
      integral_const]
    simp
  refine ⟨hEX, fun ω => ?_⟩
  rw [hEX, hXeq]
  show (A *ᵥ x₀ ω + B *ᵥ V) + (B * K) *ᵥ Y ω + D *ᵥ W ω - (A *ᵥ μ₀ + B *ᵥ V) =
    (1 + B * K) *ᵥ (A *ᵥ (x₀ ω - μ₀) + D *ᵥ W ω)
  have hy : A *ᵥ (x₀ ω - μ₀) + D *ᵥ W ω = A *ᵥ x₀ ω - A *ᵥ μ₀ + D *ᵥ W ω := by
    rw [mulVec_sub]
  have hY : Y ω = A *ᵥ x₀ ω - A *ᵥ μ₀ + D *ᵥ W ω := hy
  rw [add_mulVec, one_mulVec, hy, hY]
  abel
