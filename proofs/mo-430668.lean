import OMAStatements.S_mo_430668
import Mathlib

/-!
# Coordinate-chart relations for the twisted cubic cone

Proves both parts of `OMA.S_mo_430668.main` over any field `K`:
- On the chart `a ≠ 0`, `a * c = b ^ 2` and `a * d = b * c` yield
  `c = a * (b / a) ^ 2` and `d = a * (b / a) ^ 3`.
- Conversely, `(a, a * t, a * t ^ 2, a * t ^ 3)` satisfies all three defining
  polynomial identities identically over `K`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_430668.main := by
  intro K _
  constructor
  · intro a b c d ha hac had
    have hc : c = a * (b / a) ^ 2 := by
      calc c = (a * c) / a := by field_simp [ha]
        _ = b ^ 2 / a := by rw [hac]
        _ = a * (b / a) ^ 2 := by field_simp [ha]
    refine ⟨hc, ?_⟩
    calc d = (a * d) / a := by field_simp [ha]
      _ = (b * c) / a := by rw [had]
      _ = (b * (a * (b / a) ^ 2)) / a := by rw [hc]
      _ = a * (b / a) ^ 3 := by field_simp [ha]
  · intro a t
    refine ⟨by ring, by ring, by ring⟩
