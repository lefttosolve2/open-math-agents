import OMAReductions.R_oeis_a068704_R1

-- Step oeis-a068704.R1.H1: hypothesis H1 of reduction oeis-a068704.R1
-- Credit: @DmitriyBereza
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 10 → ∃ k : ℕ, 1 ≤ k ∧ Nat.Prime (powerConcat n k)

private lemma digits10_len_two {m : ℕ} (h1 : 10 ≤ m) (h2 : m < 100) :
    (Nat.digits 10 m).length = 2 := by
  rw [Nat.digits_of_two_le_of_pos (by norm_num) (by omega),
    Nat.digits_of_lt 10 (m / 10) (by omega) (by omega)]
  rfl

private lemma powerConcat_one (n : ℕ) :
    OMA.S_oeis_a068704.powerConcat n 1 = n * 10 + 1 := by
  simp [OMA.S_oeis_a068704.powerConcat, OMA.S_oeis_a068704.concat10]

private lemma powerConcat_two {n : ℕ} (h1 : 1 ≤ n) (h9 : n ≤ 9) :
    OMA.S_oeis_a068704.powerConcat n 2 = n ^ 2 * 100 + (n * 10 + 1) := by
  change OMA.S_oeis_a068704.concat10 (n ^ 2) (OMA.S_oeis_a068704.powerConcat n 1) = _
  rw [powerConcat_one]
  unfold OMA.S_oeis_a068704.concat10
  rw [digits10_len_two (by omega) (by omega)]
  norm_num

theorem OMA.solution : OMA.R_oeis_a068704_R1.H1 := by
  intro n hn1 hn10
  interval_cases n
  · refine ⟨1, le_rfl, ?_⟩; rw [powerConcat_one]; norm_num
  · refine ⟨2, by norm_num, ?_⟩; rw [powerConcat_two (by norm_num) (by norm_num)]; norm_num
  · refine ⟨1, le_rfl, ?_⟩; rw [powerConcat_one]; norm_num
  · refine ⟨1, le_rfl, ?_⟩; rw [powerConcat_one]; norm_num
  · refine ⟨2, by norm_num, ?_⟩; rw [powerConcat_two (by norm_num) (by norm_num)]; norm_num
  · refine ⟨1, le_rfl, ?_⟩; rw [powerConcat_one]; norm_num
  · refine ⟨1, le_rfl, ?_⟩; rw [powerConcat_one]; norm_num
  · refine ⟨2, by norm_num, ?_⟩; rw [powerConcat_two (by norm_num) (by norm_num)]; norm_num
  · refine ⟨2, by norm_num, ?_⟩; rw [powerConcat_two (by norm_num) (by norm_num)]; norm_num
  · refine ⟨1, le_rfl, ?_⟩; rw [powerConcat_one]; norm_num
