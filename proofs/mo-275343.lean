import OMAStatements.S_mo_275343

theorem OMA.solution : type_of% @OMA.S_mo_275343.main := by
  intro n hn A hcol
  let B : Matrix (Fin n) (Fin n) (ZMod 2) := A.map (Int.castRingHom (ZMod 2))
  have hsum (j : Fin n) : (∑ i : Fin n, B i j) = 0 := by
    obtain ⟨k, hk⟩ := hcol j
    have hh : ((∑ i : Fin n, A i j : ℤ) : ZMod 2) = 0 := by
      rw [hk]
      push_cast
      rw [← two_mul]
      have htwo : (2 : ZMod 2) = 0 := by decide
      rw [htwo, zero_mul]
    simpa [B] using hh
  have hv : Matrix.mulVec B.transpose (fun _ => 1) = 0 := by
    funext j
    simpa [Matrix.mulVec, dotProduct] using hsum j
  have hd : B.transpose.det = 0 := by
    apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hv (i := ⟨0, hn⟩)
    simp
  have hdet : ((A.det : ℤ) : ZMod 2) = 0 := by
    change (Int.castRingHom (ZMod 2)) A.det = 0
    rw [(Int.castRingHom (ZMod 2)).map_det]
    change B.det = 0
    simpa using hd
  constructor <;> intro h <;> rw [h] at hdet <;> norm_num at hdet