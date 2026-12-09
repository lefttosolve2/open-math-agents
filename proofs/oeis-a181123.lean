import OMAStatements.S_oeis_a181123

namespace OMA.S_oeis_a181123

theorem main_proof : ∀ x y : ℕ, 0 < y → y < x → ¬ ∃ c : ℕ, x ^ 3 - y ^ 3 = c ^ 3 := by
  intro x y hy hxy ⟨c, hc⟩
  have hle : y ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left hxy.le 3
  have hlt : y ^ 3 < x ^ 3 := Nat.pow_lt_pow_left hxy (by norm_num)
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
    omega
  have hsum : c ^ 3 + y ^ 3 = x ^ 3 := by omega
  exact fermatLastTheoremThree c y x hc0 (Nat.pos_iff_ne_zero.mp hy)
    (by omega) hsum

end OMA.S_oeis_a181123

theorem OMA.solution : type_of% @OMA.S_oeis_a181123.main := OMA.S_oeis_a181123.main_proof
