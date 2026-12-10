import OMAStatements.S_mo_117083
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_117083.main := by
  intro X H _ _ _ eval k heval hk f V A
  have hAx : ∀ (h : V) (x : X), A h x = inner ℝ (k (f x)) (h : H) := fun h x => heval _ _
  let sec : X → V := fun x =>
    ⟨k (f x), Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, rfl⟩)⟩
  have hsec : ∀ (h : V) (x : X), A h x = inner ℝ (sec x) h := by
    intro h x
    rw [hAx, Submodule.coe_inner]
  refine ⟨?_, (Submodule.isClosed_topologicalClosure _).completeSpace_coe, sec, fun x => rfl,
    fun x y => ?_, hsec, fun x => ?_⟩
  · apply LinearMap.ker_eq_bot.mp
    · rw [LinearMap.ker_eq_bot']
      intro h hA
      have hz : ∀ x, inner ℝ (k (f x)) (h : H) = 0 := by
        intro x; rw [← hAx, hA]; rfl
      let K : Submodule ℝ H := LinearMap.ker ((innerSL ℝ (h : H)) : H →ₗ[ℝ] ℝ)
      have hK : IsClosed (K : Set H) := ContinuousLinearMap.isClosed_ker (innerSL ℝ (h : H))
      have hspan : Submodule.span ℝ (Set.range (k ∘ f)) ≤ K := by
        rw [Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        show inner ℝ (h : H) (k (f x)) = 0
        rw [real_inner_comm]; exact hz x
      have hVK := Submodule.topologicalClosure_minimal _ hspan hK
      have hh : inner ℝ (h : H) (h : H) = 0 := hVK h.2
      have : (h : H) = 0 := inner_self_eq_zero.1 hh
      exact Subtype.ext this
  · show eval (k (f x)) (f y) = _
    exact hk _ _
  · have : (fun h : V => A h x) = fun h : V => inner ℝ (sec x) h := funext fun h => hsec h x
    rw [this]
    exact continuous_const.inner continuous_id
