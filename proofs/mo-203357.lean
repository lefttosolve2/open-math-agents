import OMAStatements.S_mo_203357

open Matrix OMA.S_mo_203357

theorem OMA.solution : type_of% @OMA.S_mo_203357.main := by
  constructor
  · intro k ι _ _ _ r hr H hH
    let row0 : Fin r := ⟨0, by omega⟩
    let row1 : Fin r := ⟨1, by omega⟩
    have hn (i : ι) : H row0 i ≠ 0 := by
      let c : Fin 1 ↪ ι := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
      have hh := hH 1 (by omega) c
      rw [det_fin_one] at hh
      exact hh
    apply Fintype.card_le_of_injective (fun i => H row1 i / H row0 i)
    intro i j he
    by_contra hij
    let c : Fin 2 ↪ ι := ⟨![i, j], by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp_all⟩
    have hh := hH 2 hr c
    rw [det_fin_two] at hh
    apply hh
    change H row0 i * H row1 j - H row0 j * H row1 i = 0
    have hm := (div_eq_div_iff (hn i) (hn j)).mp he
    rw [sub_eq_zero, mul_comm (H row0 i), mul_comm (H row0 j)]
    exact hm.symm
  · intro k _ _ r d hd c
    have h : (Matrix.of (fun (i : Fin r) (x : k) => x ^ (i : ℕ))).submatrix
        (Fin.castLE hd) c = (vandermonde c).transpose := by
      ext i j
      rfl
    rw [h, det_transpose]
    exact det_vandermonde_ne_zero_iff.mpr c.injective
