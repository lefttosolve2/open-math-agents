import OMAStatements.S_mo_194991

open MeasureTheory
open scoped NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_194991.main := by
  constructor
  · intro Ω m d F f hc
    constructor
    · intro hf X hX t
      let m' : MeasurableSpace (Set.Iic t × Ω) := Subtype.instMeasurableSpace.prod (F t)
      let u (x : Fin d → ℝ) (p : Set.Iic t × Ω) := f x p.1 p.2
      have measurableU : ∀ x, @Measurable _ _ m' _ (u x) := fun x => hf x t
      have h := measurable_uncurry_of_continuous_of_measurable (m := m')
        (u := u) (fun p => hc _ _) measurableU
      exact h.comp ((hX t).prodMk (@measurable_id _ m'))
    · intro h x
      exact h (fun _ _ => x) (isProgressive_const _ _)
  · let F : Filtration ℝ≥0 (⊤ : MeasurableSpace Bool) := Filtration.const ℝ≥0 ⊥ bot_le
    let f (_ : Fin 1 → ℝ) (_ : ℝ≥0) (ω : Bool) : ℝ := if ω then 1 else 0
    refine ⟨F,f,fun _ _ _ => 0,fun _ _ => continuous_const,isProgressive_const _ _,?_⟩
    intro h
    have hm : Measurable[⊥] (fun ω : Bool => if ω then (1:ℝ) else 0) := h.adapted 0
    obtain ⟨c,hc⟩ := eq_const_of_measurable_bot hm
    have h0 := congrFun hc false
    have h1 := congrFun hc true
    norm_num at h0 h1
    linarith
