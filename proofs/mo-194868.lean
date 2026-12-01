import OMAStatements.S_mo_194868

/-!
Disproof. Take `n = 1`, `c = 1`, `r = 3`; then both powers `n^(1/(rc))` and `n^(1/c)` equal `1`.
The game "read Alice's bit: Alice wins if it is `1`, draw otherwise" has crossing number at most
`1` everywhere (only toggling Alice's bit can change who wins), and the input pairs
`(1, 0)` and `(0, 1)` differ in the win indicator and are at distance `1` in both coordinates.
-/

open OMA.S_mo_194868

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194868.main) := by
  intro h
  apply h 1 3 le_rfl (by norm_num) 1
  refine ⟨Game.read (.inl 0) (.stop .draw) (.stop .alice), ?_, ?_⟩
  · intro x y
    have hc : crossing (Game.read (.inl 0) (.stop .draw) (.stop .alice)) x y ≤ 1 := by
      revert x y; decide
    simp only [Nat.cast_one, Real.one_rpow]
    exact_mod_cast hc
  · refine ⟨fun _ => true, fun _ => false, fun _ => false, fun _ => true, by decide, ?_, ?_⟩
    · simp only [Nat.cast_one, Real.one_rpow]
      have : distance (fun _ : Fin 1 => true) (fun _ => false) = 1 := by decide
      rw [this]; norm_num
    · simp only [Nat.cast_one, Real.one_rpow]
      have : distance (fun _ : Fin 1 => false) (fun _ => true) = 1 := by decide
      rw [this]; norm_num
