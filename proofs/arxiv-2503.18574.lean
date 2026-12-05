import OMAStatements.S_arxiv_2503_18574

open OMA.S_arxiv_2503_18574

private theorem positive_weight_even {n : ℕ} (hn : n ≠ 0) (m : ℕ) :
    (2 : ℤ) ∣ countUpTo m n := by
  induction m with
  | zero => simp [countUpTo, hn]
  | succ m ih =>
    rw [countUpTo]
    split
    · exact dvd_add ih (dvd_mul_right 2 _)
    · exact ih

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2503_18574.main) := by
  intro conjecture
  obtain ⟨c, _, hc, hall⟩ := conjecture 1 (by decide)
  have hcEven : (2 : ℤ) ∣ c :=
    dvd_trans (by norm_num) (Int.modEq_zero_iff_dvd.mp hc)
  have h := Int.modEq_zero_iff_dvd.mp (hall 1)
  norm_num at h
  have hEven : (2 : ℤ) ∣
      overpartitionCount 32 - c * overpartitionCount 16 + c - 1 :=
    dvd_trans (by norm_num) h
  have beforeSubtractingOne : (2 : ℤ) ∣
      overpartitionCount 32 - c * overpartitionCount 16 + c :=
    dvd_add (dvd_sub (positive_weight_even (by decide : 32 ≠ 0) 32)
      (dvd_mul_of_dvd_left hcEven _)) hcEven
  have impossible : (2 : ℤ) ∣ 1 := by
    simpa only [sub_sub_cancel] using dvd_sub beforeSubtractingOne hEven
  norm_num at impossible
