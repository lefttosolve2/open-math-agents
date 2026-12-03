import OMAStatements.S_mo_264814

theorem OMA.solution : type_of% @OMA.S_mo_264814.main := by
  intro a d n hd
  have e : ((Finset.range (n+1)).product (Finset.range (n+1))).image
      (fun ij => (a+d*ij.1)+(a+d*ij.2)) =
      (Finset.range (2*n+1)).image (fun k : ℕ => 2*a + d*k) := by
    rw [show (Finset.range (n+1)).product (Finset.range (n+1)) =
      Finset.range (n+1) ×ˢ Finset.range (n+1) from rfl]
    ext y
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
      exact ⟨i + j, by omega, by push_cast; ring⟩
    · rintro ⟨k, hk, rfl⟩
      rcases Nat.lt_or_ge k (n + 1) with h | h
      · exact ⟨k, 0, ⟨h, by omega⟩, by push_cast; ring⟩
      · exact ⟨n, k - n, ⟨by omega, by omega⟩, by push_cast [Nat.cast_sub (by omega : n ≤ k)]; ring⟩
  rw [e, Finset.card_image_of_injective]
  · simp
  · intro k1 k2 h
    simp only at h
    have : (d : ℤ) * k1 = d * k2 := by linarith
    have := mul_left_cancel₀ hd.ne' this
    exact_mod_cast this
