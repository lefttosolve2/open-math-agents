import OMAStatements.S_mo_23252

namespace OMA.S_mo_23252.Proof

private lemma sqrt2_lo : (1.41 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.41)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt2_hi : Real.sqrt 2 < (1.42 : ℝ) := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.42)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma floor_b1 : ⌊(1 / 2 : ℝ) / (Real.sqrt 2 / 5)⌋ = 1 := by
  have hlo := sqrt2_lo
  have hhi := sqrt2_hi
  rw [Int.floor_eq_iff]
  constructor
  · have hpos : (0 : ℝ) < Real.sqrt 2 / 5 := by linarith
    rw [le_div_iff₀ hpos]
    norm_num
    linarith
  · have hpos : (0 : ℝ) < Real.sqrt 2 / 5 := by linarith
    rw [div_lt_iff₀ hpos]
    norm_num
    linarith

private lemma floor_b2 : ⌊(1 / 2 : ℝ) / (Real.sqrt 2 / 8)⌋ = 2 := by
  have hlo := sqrt2_lo
  have hhi := sqrt2_hi
  rw [Int.floor_eq_iff]
  constructor
  · have hpos : (0 : ℝ) < Real.sqrt 2 / 8 := by linarith
    rw [le_div_iff₀ hpos]
    norm_num
    linarith
  · have hpos : (0 : ℝ) < Real.sqrt 2 / 8 := by linarith
    rw [div_lt_iff₀ hpos]
    norm_num
    linarith

private lemma floor_alpha : ⌊Real.sqrt 2 - 1⌋ = 0 := by
  have hlo := sqrt2_lo
  have hhi := sqrt2_hi
  rw [Int.floor_eq_iff]
  constructor <;> norm_num <;> linarith

private lemma floor_alpha_sub_beta : ⌊Real.sqrt 2 - 1 - (1 / 8 : ℝ)⌋ = 0 := by
  have hlo := sqrt2_lo
  have hhi := sqrt2_hi
  rw [Int.floor_eq_iff]
  constructor <;> norm_num <;> linarith

private lemma floor_cassels_b :
    ⌊(1 - (Real.sqrt 2 - 1 - ((0 : ℤ) : ℝ) - (1 / 8 : ℝ))) /
      (Real.sqrt 2 - 1 - ((0 : ℤ) : ℝ))⌋ = 1 := by
  have hlo := sqrt2_lo
  have hhi := sqrt2_hi
  have hpos : (0 : ℝ) < Real.sqrt 2 - 1 := by linarith
  rw [Int.floor_eq_iff]
  simp only [Int.cast_zero, sub_zero, Int.cast_one]
  constructor
  · rw [le_div_iff₀ hpos]
    linarith
  · rw [div_lt_iff₀ hpos]
    linarith

end OMA.S_mo_23252.Proof

theorem OMA.solution : type_of% @OMA.S_mo_23252.main := by
  dsimp only
  have hlo := OMA.S_mo_23252.Proof.sqrt2_lo
  have hhi := OMA.S_mo_23252.Proof.sqrt2_hi
  have hf1 : OMA.S_mo_23252.casselsFirst (Real.sqrt 2 - 1) (1 / 8) = (1, 0) := by
    dsimp [OMA.S_mo_23252.casselsFirst]
    rw [OMA.S_mo_23252.Proof.floor_alpha_sub_beta]
  have hs2 : OMA.S_mo_23252.casselsSecond (Real.sqrt 2 - 1) (1 / 8) = (2, 1) := by
    dsimp [OMA.S_mo_23252.casselsSecond]
    rw [hf1, OMA.S_mo_23252.Proof.floor_alpha]
    simp only [Int.fract, OMA.S_mo_23252.Proof.floor_alpha]
    rw [OMA.S_mo_23252.Proof.floor_cassels_b]
    norm_num
  have hd1 : OMA.S_mo_23252.dividedSuccessor (Real.sqrt 2 / 5) = ⟨(2, -2), (0, 1), (-1, 3)⟩ := by
    dsimp [OMA.S_mo_23252.dividedSuccessor]
    rw [OMA.S_mo_23252.Proof.floor_b1]
    norm_num
  have hd2 : OMA.S_mo_23252.dividedSuccessor (Real.sqrt 2 / 8) = ⟨(2, -3), (0, 1), (-1, 5)⟩ := by
    dsimp [OMA.S_mo_23252.dividedSuccessor]
    rw [OMA.S_mo_23252.Proof.floor_b2]
    norm_num
  refine ⟨by linarith, by linarith, by norm_num, by linarith, by linarith, by linarith,
    ?_, ?_, ?_, ?_, ?_, ?_, hf1, hs2, ?_⟩
  · simp only [OMA.S_mo_23252.IsDivided, OMA.S_mo_23252.initialCell, OMA.S_mo_23252.translate,
      OMA.S_mo_23252.horizontalCoordinate, OMA.S_mo_23252.verticalCoordinate]
    norm_num
    repeat' constructor
    all_goals linarith
  · simp only [OMA.S_mo_23252.IsDivided, OMA.S_mo_23252.initialCell, OMA.S_mo_23252.translate,
      OMA.S_mo_23252.horizontalCoordinate, OMA.S_mo_23252.verticalCoordinate]
    norm_num
    repeat' constructor
    all_goals linarith
  · rw [hd1]
    simp only [OMA.S_mo_23252.IsDivided, OMA.S_mo_23252.translate,
      OMA.S_mo_23252.horizontalCoordinate, OMA.S_mo_23252.verticalCoordinate]
    norm_num
    repeat' constructor
    all_goals linarith
  · rw [hd2]
    simp only [OMA.S_mo_23252.IsDivided, OMA.S_mo_23252.translate,
      OMA.S_mo_23252.horizontalCoordinate, OMA.S_mo_23252.verticalCoordinate]
    norm_num
    repeat' constructor
    all_goals linarith
  · rw [hd1]
    simp [OMA.S_mo_23252.Cell.hasVertex, OMA.S_mo_23252.translate]
  · rw [hd2]
    simp [OMA.S_mo_23252.Cell.hasVertex, OMA.S_mo_23252.translate]
  · rw [hf1]
    simp only [OMA.S_mo_23252.approximationError, OMA.S_mo_23252.verticalCoordinate]
    norm_num
    have h1 : (1 : ℝ) - Real.sqrt 2 + 1 / 8 < 0 := by linarith
    have h2 : (-1 : ℝ) - (Real.sqrt 2 - 1) * 2 + 1 / 8 < 0 := by linarith
    rw [abs_of_neg h1, abs_of_neg h2]
    linarith
