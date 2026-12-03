import OMAStatements.S_mo_357764

namespace OMA.P_mo_357764

open OMA.S_mo_357764
open Set
open scoped NNReal ENNReal

theorem solution :
    ∀ (f : ℝ → ℝ), ContinuousOn f (Icc 0 1) → ∀ r : ℝ≥0∞,
    {x : ℝ | r < sSup {s : ℝ≥0∞ | ∃ α : ℝ≥0, s = ↑α ∧ certifies f x α}} =
    ⋃ (a : ℝ) (b : ℝ)
      (_ : 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
        ∃ (α C : ℝ≥0), r < (α : ℝ≥0∞) ∧ HolderOnWith C α f (Icc a b)),
      Icc a b := by
  intro f _ r
  ext x
  rw [mem_ofPred_eq, lt_sSup_iff]
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨s, ⟨α, rfl, a, b, ha, hab, hb, hx, C, hC⟩, hr⟩
    exact ⟨a, b, ⟨ha, hab, hb, α, C, hr, hC⟩, hx⟩
  · rintro ⟨a, b, ⟨ha, hab, hb, α, C, hr, hC⟩, hx⟩
    exact ⟨(α : ℝ≥0∞), ⟨α, rfl, a, b, ha, hab, hb, hx, C, hC⟩, hr⟩

end OMA.P_mo_357764

theorem OMA.solution : type_of% @OMA.S_mo_357764.main := OMA.P_mo_357764.solution
