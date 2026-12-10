import OMAStatements.S_mo_27763

open OMA.S_mo_27763

private theorem dispatch_spec (k : ℕ) (b : Bool) :
    dispatch k b =
      (k / 2 + (if b then 0 else k % 2),
        k / 2 + (if b then k % 2 else 0),
        if k % 2 = 0 then b else !b) := by
  induction k generalizing b with
  | zero =>
      cases b <;> simp [dispatch]
  | succ k ih =>
      rw [dispatch, ih]
      have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hmod with h | h
      · have hs : (k + 1) % 2 = 1 := by omega
        cases b <;> simp [h, hs] <;> omega
      · have hs : (k + 1) % 2 = 0 := by omega
        cases b <;> simp [h, hs] <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_27763.main := by
  intro fresh coin c d t
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [routed, split, ih, dispatch_spec]
