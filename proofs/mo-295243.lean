import OMAStatements.S_mo_295243

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_295243.main := by
  intro n k A hn _ hs
  let j : Fin n := ⟨0,hn⟩
  have he : A.det = (k:ℤ) * (A.updateCol j (fun _ => 1)).det := by
    have hd := Matrix.det_updateCol_sum A j (fun _ => 1)
    simp only [one_smul] at hd
    simp_rw [hs] at hd
    rw [← hd, ← Matrix.det_updateCol_smul]
    congr
    ext x
    simp
  have hd : (k:ℤ) ∣ A.det := ⟨_,he⟩
  refine ⟨hd,?_⟩
  intro h
  have hx := abs_pos.mpr h
  obtain ⟨c,hc⟩ := hd
  have hc0 : c ≠ 0 := by intro he; simp [he] at hc; exact h hc
  rw [hc, abs_mul, abs_of_nonneg (Int.natCast_nonneg k)]
  exact le_mul_of_one_le_right (Int.natCast_nonneg k) (Int.one_le_abs hc0)
