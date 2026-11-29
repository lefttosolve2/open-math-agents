import OMAStatements.S_oeis_a266839

/-! Disproof of the conjecture package of A266839: Karl V. Keller, Jr.'s formula for odd n > 2 fails at
n = 3. The automaton gives a(3) = 97 (stage 3 reads 1100001 on the sites -3..3; checked by `rfl`),
while 2*4^3 - 61*8^floor(3/2)/16 - 1 = 128 - 61/2 - 1 = 193/2. -/

open OMA.S_oeis_a266839 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a266839.main) := by
  rintro ⟨-, -, hodd, -⟩
  have h := hodd 3 (by norm_num) ⟨1, rfl⟩
  have h3 : a 3 = 97 := by rfl
  have hf : ⌊(((3 : ℕ) : ℚ) / 2)⌋ = 1 := by
    rw [Int.floor_eq_iff]
    norm_num
  rw [h3, hf] at h
  norm_num at h
