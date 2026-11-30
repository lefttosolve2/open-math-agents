import OMAStatements.S_mo_194991

open MeasureTheory
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_194991.main := by
  constructor
  · intro Ω m d 𝓕 f hcont
    constructor
    · intro hf X hX t
      let : MeasurableSpace Ω := 𝓕 t
      let u : (Fin d → ℝ) → (Set.Iic t × Ω) → ℝ := fun x p => f x p.1 p.2
      have hu : Measurable (Function.uncurry u) :=
        measurable_uncurry_of_continuous_of_measurable (fun p => hcont p.1 p.2) (fun x => hf x t)
      exact hu.comp ((hX t).prodMk measurable_id)
    · intro h x
      exact h (fun _ _ => x) (isProgressive_const 𝓕 x)
  · let 𝓕 := Filtration.const ℝ≥0 (⊥ : MeasurableSpace Bool)
      (bot_le : (⊥ : MeasurableSpace Bool) ≤ ⊤)
    let f : (Fin 1 → ℝ) → ℝ≥0 → Bool → ℝ := fun _ _ b => if b then 1 else 0
    refine ⟨𝓕, f, fun _ _ => 0, fun _ _ => continuous_const, isProgressive_const 𝓕 0, ?_⟩
    intro h
    have hm : Measurable[⊥] (fun b : Bool => f 0 0 b) := h.adapted 0
    obtain ⟨c, hc⟩ := eq_const_of_measurable_bot hm
    have h₁ : (1 : ℝ) = c := congrFun hc true
    have h₀ : (0 : ℝ) = c := congrFun hc false
    linarith
