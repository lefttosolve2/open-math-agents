import OMAStatements.S_mo_320157

open OMA.S_mo_320157 in
theorem OMA.solution : type_of% @OMA.S_mo_320157.main := by
  intro X T one e hP he
  obtain ⟨n, r, h⟩ := hP.2.2 e e
  have hfix : ∀ k : ℕ, T^[k] (e, e) = (e, e) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; exact (he e).1
  rw [hfix] at h
  exact (Prod.mk.inj h).1
