import OMAStatements.S_mo_83482
open OMA.S_mo_83482
namespace OMAAux_S_mo_83482

theorem main_aux :
    (∀ t : ℝ, 0 < t → (if false then t else 0) ≠ (if true then t else 0)) ∧
    (∀ z : ℝ → Bool → ℝ,
      (∀ b, z 0 b = 1/2) → (∀ t, 0 < t → ∀ b, z t b = if b then 1 else 0) →
      ∀ δ : ℝ, 0 < δ → ∃ t : ℝ, 0 < t ∧ t < δ ∧ |z t true-z 0 true| = 1/2)  := by
  refine ⟨fun t ht => ?_, fun z h0 h δ hδ => ?_⟩
  · simpa using ht.ne
  · refine ⟨δ/2, by linarith, by linarith, ?_⟩
    rw [h (δ/2) (by linarith) true, h0 true]
    norm_num
end OMAAux_S_mo_83482

theorem OMA.solution : type_of% @OMA.S_mo_83482.main := by exact @OMAAux_S_mo_83482.main_aux
