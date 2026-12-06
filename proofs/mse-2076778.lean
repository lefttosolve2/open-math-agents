import OMAStatements.S_mse_2076778

open OMA.S_mse_2076778

private theorem cell_residue (r : Fin 5) :
    ((cell r).1 - 2 * (cell r).2) % 5 = (r.val : ℤ) := by
  fin_cases r <;> decide

theorem OMA.solution : type_of% @OMA.S_mse_2076778.main := by
  intro x y
  let d := x - 2 * y
  let r : Fin 5 := ⟨(d % 5).toNat, by omega⟩
  have hr : (r.val : ℤ) = d % 5 := by
    change ((d % 5).toNat : ℤ) = d % 5
    omega
  have hc := cell_residue r
  let j := ((cell r).1 - 2 * (cell r).2) / 5 - d / 5
  let i := y - (cell r).2 - 2 * j
  have hx : (cell r).1 + 2 * i - j = x := by
    dsimp only [i, j, d] at *
    omega
  have hy : (cell r).2 + i + 2 * j = y := by
    dsimp only [i]
    omega
  refine ⟨(r, i, j), Prod.ext hx hy, ?_⟩
  rintro ⟨s, u, v⟩ h
  obtain ⟨hu, hv⟩ := Prod.mk.inj (show
    ((cell s).1 + 2 * u - v, (cell s).2 + u + 2 * v) = (x, y) from h)
  have hd : d = ((cell s).1 - 2 * (cell s).2) + (-v) * 5 := by
    dsimp only [d]
    omega
  have hs : (s.val : ℤ) = d % 5 := by
    rw [hd, Int.add_mul_emod_self_right, cell_residue]
  have hsr : s = r := Fin.ext (by omega)
  subst s
  have hvj : v = j := by omega
  have hui : u = i := by omega
  rw [hvj, hui]
