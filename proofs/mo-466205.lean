import OMAStatements.S_mo_466205
import Mathlib

/-!
# MO 466205: a 1-separated, 1/2-dense subset of `ℝ`

Take `S = ℤ ⊂ ℝ`. Distinct integers are at distance at least `1`, and every real `x` is within `1/2`
of `round x` (`abs_sub_round`).
-/

namespace OMA.P466205

theorem main' : ∃ S : Set ℝ,
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x-y|) ∧
    (∀ x : ℝ, ∃ y ∈ S, |x-y| ≤ (1/2 : ℝ)) := by
  refine ⟨Set.range (Int.cast : ℤ → ℝ), ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨k, rfl⟩ hne
    have hmk : m - k ≠ 0 := sub_ne_zero.mpr (fun h => hne (by rw [h]))
    have h1 : (1 : ℤ) ≤ |m - k| := Int.one_le_abs hmk
    have h2 : (1 : ℝ) ≤ |((m - k : ℤ) : ℝ)| := by exact_mod_cast h1
    simpa [Int.cast_sub] using h2
  · intro x
    exact ⟨round x, ⟨round x, rfl⟩, abs_sub_round x⟩

end OMA.P466205

theorem OMA.solution : type_of% @OMA.S_mo_466205.main := OMA.P466205.main'
