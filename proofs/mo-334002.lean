import OMAStatements.S_mo_334002

open DihedralGroup

def f : DihedralGroup 5 → DihedralGroup 5
  | r i => r (3 * i)
  | sr i => sr (3 * i)

def g : DihedralGroup 5 → DihedralGroup 5
  | r i => r (2 * i)
  | sr i => sr (2 * i)

def φ : DihedralGroup 5 ≃* DihedralGroup 5 where
  toFun := f
  invFun := g
  left_inv := by
    show ∀ x, g (f x) = x
    decide
  right_inv := by
    show ∀ x, f (g x) = x
    decide
  map_mul' := by decide

theorem OMA.solution : type_of% @OMA.S_mo_334002.main := by
  intro H
  obtain ⟨h, k, hk⟩ := H _ φ ⟨3, ![1, sr 0, sr 0, 1], ![1, -1, 1], by decide, by decide⟩
  have hexp : ∀ t : DihedralGroup 5, t ^ (10 : ℤ) = 1 := by decide
  have counter : ∀ (h : DihedralGroup 5) (j : Fin 10), ∃ t,
      φ t ≠ h * t ^ (j : ℕ) * h⁻¹ := by decide
  obtain ⟨t, ht⟩ := counter h ⟨(k % 10).toNat, by omega⟩
  apply ht
  have hj : ((k % 10).toNat : ℤ) = k % 10 := by omega
  rw [← zpow_natCast, hj, ← zpow_eq_zpow_emod k (hexp t)]
  exact hk t
