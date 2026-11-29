import OMAStatements.S_mo_208488

open MeasureTheory OMA.S_mo_208488

theorem OMA.solution : type_of% @OMA.S_mo_208488.main := by
  classical
  intro n f D₁ D₂ _ _ h₁ h₂
  have h (x : Fin n → ℝ) :
      (D₁ ∪ D₂).indicator f x =
        max (max (D₁.indicator f x) (D₂.indicator f x)) 0 +
        min (min (D₁.indicator f x) (D₂.indicator f x)) 0 := by
    by_cases h₁ : x ∈ D₁ <;> by_cases h₂ : x ∈ D₂ <;>
      simp [Set.indicator, h₁, h₂]
  constructor
  · obtain ⟨a, ha⟩ := h₁.1
    obtain ⟨b, hb⟩ := h₂.1
    refine ⟨max a (max b 0), ?_⟩
    rintro _ ⟨x, rfl⟩
    change |(D₁ ∪ D₂).indicator f x| ≤ max a (max b 0)
    have ha' := ha (Set.mem_range_self x)
    have hb' := hb (Set.mem_range_self x)
    by_cases h₁ : x ∈ D₁
    · have hU : x ∈ D₁ ∪ D₂ := Or.inl h₁
      rw [Set.indicator_of_mem hU]
      rw [Set.indicator_of_mem h₁] at ha'
      exact le_max_of_le_left ha'
    · by_cases h₂ : x ∈ D₂
      · have hU : x ∈ D₁ ∪ D₂ := Or.inr h₂
        rw [Set.indicator_of_mem hU]
        rw [Set.indicator_of_mem h₂] at hb'
        exact le_max_of_le_right (le_max_of_le_left hb')
      · have hU : x ∉ D₁ ∪ D₂ := fun hm => hm.elim h₁ h₂
        rw [Set.indicator_of_notMem hU, abs_zero]
        exact le_max_of_le_right (le_max_right b 0)
  · rw [show (D₁ ∪ D₂).indicator f = _ from funext h]
    filter_upwards [h₁.2, h₂.2] with x hx hy
    exact ((hx.max hy).max continuousAt_const).add ((hx.min hy).min continuousAt_const)
