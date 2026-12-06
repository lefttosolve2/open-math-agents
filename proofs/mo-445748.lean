import OMAStatements.S_mo_445748

/-!
Proof of `OMA.S_mo_445748.main`:
From `x + x = 0`, `x = y + y`, and `x ≠ 0` in an `AddCommGroup`, substituting `x = y + y`
directly gives `y + y ≠ 0`, `y + y + y + y = (y + y) + (y + y) = x + x = 0`, and `y ≠ 0`
(since `y = 0` forces `x = 0 + 0 = 0`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_445748.main := by
  intro A _ x y ht hdiv hne
  refine ⟨?_, ?_, ?_⟩
  · rwa [← hdiv]
  · calc y + y + y + y = (y + y) + (y + y) := by abel
      _ = x + x := by rw [← hdiv]
      _ = 0 := ht
  · intro hy
    apply hne
    rw [hdiv, hy, add_zero]
