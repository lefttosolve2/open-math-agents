import OMAStatements.S_mo_487307
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_487307.main := by
  refine ⟨Bool, ⊥, ?_⟩
  let inst : MeasurableSpace Bool := ⊥
  have hmeas : ∀ f : Bool → Bool, Measurable f := by
    intro f s hs
    rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
    · rw [Set.preimage_empty]
      exact MeasurableSet.empty
    · rw [Set.preimage_univ]
      exact MeasurableSet.univ
  let T : Bool ≃ᵐ Bool :=
    { toEquiv := ⟨not, not, Bool.not_not, Bool.not_not⟩
      measurable_toFun := hmeas _
      measurable_invFun := hmeas _ }
  have hfix : {ω : Bool | T ω = ω} = ∅ := by
    ext ω
    constructor
    · intro h
      have h' : (!ω) = ω := h
      cases ω <;> simp at h'
    · intro h
      simp at h
  refine ⟨MeasureTheory.Measure.dirac true, T, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨S, -, hSm, hsep⟩ := h.countably_separated.exists_countable_separating
    have h1 := hsep true (Set.mem_univ _) false (Set.mem_univ _) (fun s hs => by
      rcases MeasurableSpace.measurableSet_bot_iff.mp (hSm s hs) with rfl | rfl
      · simp
      · exact iff_of_true (Set.mem_univ _) (Set.mem_univ _))
    exact Bool.noConfusion h1
  · intro s hs
    rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
    · rw [Set.preimage_empty]
    · rw [Set.preimage_univ]
  · rw [hfix]
    exact MeasurableSet.empty
  · rw [hfix]
    exact MeasureTheory.measure_empty
  · refine ⟨MeasureTheory.Lp.const ⊤ (MeasureTheory.Measure.dirac true) (1 : ℂ), ?_, ?_⟩
    · intro h0
      have h1 : (MeasureTheory.Lp.const ⊤ (MeasureTheory.Measure.dirac true) (1 : ℂ) : Bool → ℂ)
          =ᵐ[MeasureTheory.Measure.dirac true] Function.const Bool (1 : ℂ) :=
        MeasureTheory.Lp.coeFn_const ..
      rw [h0] at h1
      have h2 : ((0 : MeasureTheory.Lp ℂ ⊤ (MeasureTheory.Measure.dirac true)) : Bool → ℂ)
          =ᵐ[MeasureTheory.Measure.dirac true] 0 := MeasureTheory.Lp.coeFn_zero ..
      have h3 : (Function.const Bool (1 : ℂ)) =ᵐ[MeasureTheory.Measure.dirac true] 0 :=
        h1.symm.trans h2
      obtain ⟨x, hx⟩ := h3.exists
      exact one_ne_zero hx
    · intro g
      have hg : Measurable (g : Bool → ℂ) := (MeasureTheory.Lp.stronglyMeasurable g).measurable
      have hset := hg (measurableSet_singleton (g true))
      have hconst : g false = g true := by
        rcases MeasurableSpace.measurableSet_bot_iff.mp hset with h | h
        · have hm : true ∈ (g : Bool → ℂ) ⁻¹' {g true} := rfl
          rw [h] at hm
          simp at hm
        · have hm : false ∈ (g : Bool → ℂ) ⁻¹' {g true} := by
            rw [h]
            trivial
          exact hm
      refine Filter.Eventually.of_forall (fun ω => ?_)
      have hT : g (T.symm ω) = g ω := by
        cases ω
        · show g true = g false
          exact hconst.symm
        · show g false = g true
          exact hconst
      show (MeasureTheory.Lp.const ⊤ (MeasureTheory.Measure.dirac true) (1 : ℂ)) ω * g ω
        = g (T.symm ω) * _
      rw [hT]
      exact mul_comm _ _
