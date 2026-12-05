import OMAReductions.R_oeis_a108069_R3

/-! Step H2 of reduction oeis-a108069.R3: the value `4` occurs, at `n = 720`:
`720 = 1! * 6! = 6! * 1! = 3! * 5! = 5! * 3!`, and no other pair works since `7! > 720`. -/

namespace OMA_A108069_R3_H2

lemma le_six {i j : ℕ} (h : Nat.factorial i * Nat.factorial j = 720) : i ≤ 6 := by
  by_contra hi
  have h1 : Nat.factorial 7 ≤ Nat.factorial i := Nat.factorial_le (by omega)
  have h2 : Nat.factorial i ≤ Nat.factorial i * Nat.factorial j :=
    Nat.le_mul_of_pos_right _ (Nat.factorial_pos j)
  have h3 : Nat.factorial 7 = 5040 := by decide
  omega

lemma filter_eq :
    ((Finset.Icc 1 720 ×ˢ Finset.Icc 1 720).filter
      (fun p => Nat.factorial p.1 * Nat.factorial p.2 = 720)) =
      ((Finset.Icc 1 6 ×ˢ Finset.Icc 1 6).filter
      (fun p => Nat.factorial p.1 * Nat.factorial p.2 = 720)) := by
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, -⟩, h3, -⟩, hp⟩
    exact ⟨⟨⟨h1, le_six hp⟩, h3, le_six (by rw [Nat.mul_comm]; exact hp)⟩, hp⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, hp⟩
    exact ⟨⟨⟨h1, by omega⟩, h3, by omega⟩, hp⟩

lemma a_720 : OMA.S_oeis_a108069.a 720 = 4 := by
  unfold OMA.S_oeis_a108069.a
  rw [filter_eq]
  decide

end OMA_A108069_R3_H2

theorem OMA.solution : OMA.R_oeis_a108069_R3.H2 := ⟨720, OMA_A108069_R3_H2.a_720⟩
