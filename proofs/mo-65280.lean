import OMAStatements.S_mo_65280

open DihedralGroup in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_65280.main) := fun ⟨π, _, _, s, hs⟩ => by
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
  have h : π (s c) = c := DFunLike.congr_fun hs c
  have h1 : s c ≠ 1 := fun e => by rw [e, map_one] at h; exact absurd h (by decide)
  have h3 : s c ^ 3 = 1 := by rw [← map_pow, show c ^ 3 = 1 by decide, map_one]
  generalize s c = g at h1 h3
  cases g with
  | r i =>
    obtain ⟨j, hj⟩ : ∃ j : ℤ, i = j := ⟨i, rfl⟩
    subst i
    have : j * 3 = 0 := r.inj ((r_pow _ 3).symm.trans h3)
    exact h1 (congrArg r (show j = 0 by omega))
  | sr i => exact absurd (orderOf_sr i ▸ orderOf_dvd_of_pow_eq_one h3) (by decide)
