import OMAStatements.S_mo_235586
open OMA.S_mo_235586
namespace OMAAux_S_mo_235586

theorem main_aux : ∀ a b : ℝ,
    (∀ x y : ℝ, (∃ n : ℤ, x - y = n) → ∃ n : ℤ, (a * x + b) - (a * y + b) = n) ↔
    (∃ k : ℤ, a = k)  := by
  intro a b
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h 1 0 ⟨1, by norm_num⟩
    exact ⟨n, by linear_combination hn⟩
  · rintro ⟨k, rfl⟩ x y ⟨n, hn⟩
    refine ⟨k * n, ?_⟩
    push_cast
    linear_combination (k : ℝ) * hn
end OMAAux_S_mo_235586

theorem OMA.solution : type_of% @OMA.S_mo_235586.main := by exact @OMAAux_S_mo_235586.main_aux
