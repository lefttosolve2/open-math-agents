import OMAStatements.S_mo_321551

/-!
# Proof of MathOverflow 321551 (rank identity implies modular law)

For `x ≤ z`, we always have `x ⊔ (y ⊓ z) ≤ (x ⊔ y) ⊓ z`. Using `x ≤ z` to
simplify `x ⊓ (y ⊓ z) = x ⊓ y` and `(x ⊔ y) ⊔ z = y ⊔ z`, the modular rank
identity `ρ a + ρ b = ρ (a ⊓ b) + ρ (a ⊔ b)` shows that `ρ` takes the same
value on `x ⊔ (y ⊓ z)` and `(x ⊔ y) ⊓ z`. Strict monotonicity of `ρ` then
forces equality.
-/

namespace OMA.S_mo_321551_proof

private lemma main_proof : type_of% @OMA.S_mo_321551.main := by
  intro L _ ρ hstrict hmod x y z hxz
  have hle : x ⊔ (y ⊓ z) ≤ (x ⊔ y) ⊓ z :=
    le_inf (sup_le le_sup_left (le_trans inf_le_left le_sup_right)) (sup_le hxz inf_le_right)
  have hinf_eq : x ⊓ (y ⊓ z) = x ⊓ y := by
    rw [← inf_assoc, inf_comm x y, inf_assoc, inf_eq_left.mpr hxz, inf_comm]
  have hsup_eq : (x ⊔ y) ⊔ z = y ⊔ z := by
    rw [sup_assoc, sup_comm y z, ← sup_assoc, sup_eq_right.mpr hxz]
  have h1 : ρ x + ρ (y ⊓ z) = ρ (x ⊓ (y ⊓ z)) + ρ (x ⊔ (y ⊓ z)) := hmod x (y ⊓ z)
  have h2 : ρ (x ⊔ y) + ρ z = ρ ((x ⊔ y) ⊓ z) + ρ ((x ⊔ y) ⊔ z) := hmod (x ⊔ y) z
  have h3 : ρ x + ρ y = ρ (x ⊓ y) + ρ (x ⊔ y) := hmod x y
  have h4 : ρ y + ρ z = ρ (y ⊓ z) + ρ (y ⊔ z) := hmod y z
  rw [hinf_eq] at h1
  rw [hsup_eq] at h2
  have hρ : ρ (x ⊔ (y ⊓ z)) = ρ ((x ⊔ y) ⊓ z) := by omega
  exact eq_of_le_of_not_lt hle fun hlt => (hstrict hlt).ne hρ

end OMA.S_mo_321551_proof

open OMA.S_mo_321551_proof in
theorem OMA.solution : type_of% @OMA.S_mo_321551.main := main_proof
