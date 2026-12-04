import OMAStatements.S_mo_111235

open OMA.S_mo_111235

theorem OMA.solution : type_of% @OMA.S_mo_111235.main := by
  intro K _ _ _ _ p n q _ _ _
  have hconj (σ : K →+* ℂ) (x : K) :
      σ (NumberField.IsCMField.complexConj K x) = (starRingEnd ℂ) (σ x) := by
    first
    | exact?
    | have hh : σ.comp (NumberField.IsCMField.complexConj K).toRingHom =
          (starRingEnd ℂ).comp σ := by
        exact?
      exact DFunLike.congr_fun hh x
    | unfold NumberField.IsCMField.complexConj
  have hmul (z : ℂ) : z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.sq_norm]
  have hemb : Nonempty (K →+* ℂ) := NumberField.Embeddings.instNonemptyRingHom K ℂ
  ext x
  change (IsIntegral ℤ x ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ^ 2 = (q : ℝ)) ↔
    IsIntegral ℤ x ∧ x * NumberField.IsCMField.complexConj K x = (q : K)
  constructor
  · rintro ⟨hi, h⟩
    refine ⟨hi, ?_⟩
    obtain ⟨σ⟩ := hemb
    apply σ.injective
    rw [map_mul, hconj, hmul, h σ, map_natCast, Complex.ofReal_natCast]
  · rintro ⟨hi, h⟩
    refine ⟨hi, fun σ => ?_⟩
    apply Complex.ofReal_injective
    rw [← hmul, ← hconj, ← map_mul, h, map_natCast, Complex.ofReal_natCast]
