import OMAStatements.S_mo_354645

namespace OMA.P_mo_354645

open OMA.S_mo_354645 MeasureTheory

theorem solution : ∀ (a b c d f : ℝ → ℝ) (x : ℝ)
    (hdf : MeasureTheory.Integrable (fun y => d y * f y))
    (hbc : MeasureTheory.Integrable (fun z => b z * c z)),
    (∫ z : ℝ, (a x * b z) * (∫ y : ℝ, (c z * d y) * f y)) =
      (∫ y : ℝ, (∫ z : ℝ, (a x * b z) * (c z * d y)) * f y) := by
  intro a b c d f x _ _
  have hlhs : (∫ z : ℝ, (a x * b z) * (∫ y : ℝ, (c z * d y) * f y)) =
      a x * (∫ z : ℝ, b z * c z) * (∫ y : ℝ, d y * f y) := by
    have h1 : ∀ z : ℝ, (∫ y : ℝ, (c z * d y) * f y) = c z * (∫ y : ℝ, d y * f y) := by
      intro z
      have : (fun y : ℝ => (c z * d y) * f y) = fun y => c z * (d y * f y) := by ext y; ring
      rw [this, integral_const_mul]
    simp_rw [h1]
    have h2 : (fun z : ℝ => (a x * b z) * (c z * ∫ y : ℝ, d y * f y)) =
        fun z => (a x * (∫ y : ℝ, d y * f y)) * (b z * c z) := by ext z; ring
    rw [h2, integral_const_mul]
    ring
  have hrhs : (∫ y : ℝ, (∫ z : ℝ, (a x * b z) * (c z * d y)) * f y) =
      a x * (∫ z : ℝ, b z * c z) * (∫ y : ℝ, d y * f y) := by
    have h1 : ∀ y : ℝ, (∫ z : ℝ, (a x * b z) * (c z * d y)) =
        (a x * d y) * (∫ z : ℝ, b z * c z) := by
      intro y
      have : (fun z : ℝ => (a x * b z) * (c z * d y)) = fun z => (a x * d y) * (b z * c z) := by
        ext z; ring
      rw [this, integral_const_mul]
    simp_rw [h1]
    have h2 : (fun y : ℝ => (a x * d y) * (∫ z : ℝ, b z * c z) * f y) =
        fun y => (a x * (∫ z : ℝ, b z * c z)) * (d y * f y) := by ext y; ring
    rw [h2, integral_const_mul]
  rw [hlhs, hrhs]

end OMA.P_mo_354645

theorem OMA.solution : type_of% @OMA.S_mo_354645.main := OMA.P_mo_354645.solution
