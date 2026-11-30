import OMAStatements.S_mo_321551

-- Problem: a rank identity implies the modular law (MathOverflow 321551)
-- Proof: a = x ⊔ (y ⊓ z) ≤ b = (x ⊔ y) ⊓ z always when x ≤ z; the rank identity applied to
-- (x, y ⊓ z), (x ⊔ y, z), (x, y), (y, z) gives ρ a = ρ b, and strict monotonicity forces a = b.

theorem OMA.solution : type_of% @OMA.S_mo_321551.main := by
  intro L _ ρ hρ hrk x y z hxz
  have hle : x ⊔ (y ⊓ z) ≤ (x ⊔ y) ⊓ z :=
    sup_le (le_inf le_sup_left hxz) (inf_le_inf_right z le_sup_right)
  have h1 : x ⊓ (y ⊓ z) = x ⊓ y := by
    apply le_antisymm
    · exact le_inf inf_le_left (le_trans inf_le_right inf_le_left)
    · exact le_inf inf_le_left (le_inf inf_le_right (le_trans inf_le_left hxz))
  have h2 : x ⊔ y ⊔ z = y ⊔ z := by
    apply le_antisymm
    · exact sup_le (sup_le (le_trans hxz le_sup_right) le_sup_left) le_sup_right
    · exact sup_le (le_trans le_sup_right le_sup_left) le_sup_right
  have r1 := hrk x (y ⊓ z)
  have r2 := hrk (x ⊔ y) z
  have r3 := hrk x y
  have r4 := hrk y z
  rw [h1] at r1
  rw [h2] at r2
  have heq : ρ (x ⊔ (y ⊓ z)) = ρ ((x ⊔ y) ⊓ z) := by omega
  rcases hle.lt_or_eq with hlt | h
  · exact absurd heq (hρ hlt).ne
  · exact h
