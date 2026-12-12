import OMAStatements.S_mse_60969
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_60969.main := by
  intro R _ _ a ha
  by_cases h1 : ∃ b : R, b ≠ 0 ∧ a * b = 0
  · exact Or.inr (Or.inl h1)
  by_cases h2 : ∃ b : R, b ≠ 0 ∧ b * a = 0
  · exact Or.inr (Or.inr h2)
  left
  push_neg at h1 h2
  have hl : Function.Injective (fun x : R => a * x) := by
    intro x y hxy
    have hxy' : a * x = a * y := hxy
    have h0 : a * (x - y) = 0 := by rw [mul_sub, hxy', sub_self]
    by_contra hne
    exact h1 (x - y) (sub_ne_zero.mpr hne) h0
  have hr : Function.Injective (fun x : R => x * a) := by
    intro x y hxy
    have hxy' : x * a = y * a := hxy
    have h0 : (x - y) * a = 0 := by rw [sub_mul, hxy', sub_self]
    by_contra hne
    exact h2 (x - y) (sub_ne_zero.mpr hne) h0
  obtain ⟨b, hb⟩ := (Finite.injective_iff_surjective.mp hl) 1
  obtain ⟨c, hc⟩ := (Finite.injective_iff_surjective.mp hr) 1
  have hb' : a * b = 1 := hb
  have hc' : c * a = 1 := hc
  have hcb : c = b := by
    calc c = c * (a * b) := by rw [hb', mul_one]
      _ = (c * a) * b := by rw [mul_assoc]
      _ = b := by rw [hc', one_mul]
  exact ⟨⟨a, b, hb', by rw [← hcb]; exact hc'⟩, rfl⟩
