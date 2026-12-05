import OMAStatements.S_mo_482387
import Mathlib


theorem OMA.solution : type_of% @OMA.S_mo_482387.main := by
  have hE : (!![0,1;0,0] : Matrix (Fin 2) (Fin 2) ℂ) ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ := by
    show Matrix.traceLinearMap (Fin 2) ℂ ℂ _ = 0
    simp [Matrix.trace_fin_two]
  have hF : (!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ) ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ := by
    show Matrix.traceLinearMap (Fin 2) ℂ ℂ _ = 0
    simp [Matrix.trace_fin_two]
  refine ⟨fun W hW => ?_, fun hs => ?_⟩
  · by_cases hb : W = ⊥
    · exact Or.inl hb
    right
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    have hEv : ∀ u ∈ W, (![u 1, 0] : Fin 2 → ℂ) ∈ W := by
      intro u hu
      have := hW ⟨_, hE⟩ u hu
      convert this using 1
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hFv : ∀ u ∈ W, (![0, u 0] : Fin 2 → ℂ) ∈ W := by
      intro u hu
      have := hW ⟨_, hF⟩ u hu
      convert this using 1
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have key : ∀ c : ℂ, c ≠ 0 → (![c, 0] : Fin 2 → ℂ) ∈ W → W = ⊤ := by
      intro c hc hcW
      have h0 : (![1, 0] : Fin 2 → ℂ) ∈ W := by
        have := W.smul_mem c⁻¹ hcW
        convert this using 1
        ext i; fin_cases i <;> simp [hc]
      have h1 : (![0, 1] : Fin 2 → ℂ) ∈ W := by
        have := hFv _ h0
        simpa using this
      rw [eq_top_iff]
      intro w _
      have : w = w 0 • (![1, 0] : Fin 2 → ℂ) + w 1 • (![0, 1] : Fin 2 → ℂ) := by
        ext i; fin_cases i <;> simp
      rw [this]
      exact W.add_mem (W.smul_mem _ h0) (W.smul_mem _ h1)
    by_cases h1 : v 1 = 0
    · have h0 : v 0 ≠ 0 := by
        intro h0; apply hv0; ext i; fin_cases i <;> simp [h0, h1]
      have := hEv _ (hFv _ hvW)
      exact key (v 0) h0 (by simpa using this)
    · exact key (v 1) h1 (hEv _ hvW)
  · obtain ⟨A, hA⟩ := hs LinearMap.id
    have h1 : A.val = 1 := by
      apply Matrix.toLin'.injective
      simpa [Matrix.toLin'_one] using hA
    have ht : Matrix.traceLinearMap (Fin 2) ℂ ℂ A.val = 0 := A.2
    rw [h1] at ht
    simp at ht
