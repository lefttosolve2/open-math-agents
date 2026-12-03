import OMAReductions.R_oeis_a235709_R1

theorem OMA.solution : OMA.R_oeis_a235709_R1.H1 := by
  unfold OMA.R_oeis_a235709_R1.H1
  intro p hle hp h7
  have hq2 : Nat.Prime 2 := by norm_num
  have hq3 : Nat.Prime 3 := by norm_num
  have hq5 : Nat.Prime 5 := by norm_num
  have hq7 : Nat.Prime 7 := by norm_num
  have hq11 : Nat.Prime 11 := by norm_num
  have hq23 : Nat.Prime 23 := by norm_num
  rcases Nat.lt_or_ge p 101 with hc0 | hc0
  · interval_cases p
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 5, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 4, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨7, hq7, by norm_num, ⟨by first | decide | norm_num, 5, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · exact ⟨3, hq3, by norm_num, ⟨by first | decide | norm_num, 8, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 7, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp

    · norm_num at hp
    · norm_num at hp
    · exact ⟨3, hq3, by norm_num, ⟨by first | decide | norm_num, 6, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · exact ⟨3, hq3, by norm_num, ⟨by first | decide | norm_num, 10, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 15, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨5, hq5, by norm_num, ⟨by first | decide | norm_num, 20, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · exact ⟨5, hq5, by norm_num, ⟨by first | decide | norm_num, 17, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 12, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨3, hq3, by norm_num, ⟨by first | decide | norm_num, 22, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp

    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 11, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 8, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨7, hq7, by norm_num, ⟨by first | decide | norm_num, 23, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 28, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 21, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨5, hq5, by norm_num, ⟨by first | decide | norm_num, 30, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 13, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨23, hq23, by norm_num, ⟨by first | decide | norm_num, 1, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp

    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 10, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
  rcases Nat.lt_or_ge p 201 with hc1 | hc1
  · interval_cases p
    · exact ⟨5, hq5, by norm_num, ⟨by first | decide | norm_num, 43, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · exact ⟨3, hq3, by norm_num, ⟨by first | decide | norm_num, 25, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 18, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 49, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨3, hq3, by norm_num, ⟨by first | decide | norm_num, 32, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp

    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨5, hq5, by norm_num, ⟨by first | decide | norm_num, 44, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 38, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨3, hq3, by norm_num, ⟨by first | decide | norm_num, 12, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · exact ⟨3, hq3, by norm_num, ⟨by first | decide | norm_num, 29, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨3, hq3, by norm_num, ⟨by first | decide | norm_num, 56, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · exact ⟨5, hq5, by norm_num, ⟨by first | decide | norm_num, 22, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp

    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 72, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨11, hq11, by norm_num, ⟨by first | decide | norm_num, 55, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 62, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨5, hq5, by norm_num, ⟨by first | decide | norm_num, 66, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 19, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 33, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp

    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 24, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 14, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨3, hq3, by norm_num, ⟨by first | decide | norm_num, 91, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · exact ⟨3, hq3, by norm_num, ⟨by first | decide | norm_num, 87, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
  rcases Nat.lt_or_ge p 301 with hc2 | hc2
  · interval_cases p
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨11, hq11, by norm_num, ⟨by first | decide | norm_num, 88, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp

    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨3, hq3, by norm_num, ⟨by first | decide | norm_num, 26, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 50, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 71, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨3, hq3, by norm_num, ⟨by first | decide | norm_num, 70, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 106, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 56, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp

    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 76, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨5, hq5, by norm_num, ⟨by first | decide | norm_num, 51, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 23, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨7, hq7, by norm_num, ⟨by first | decide | norm_num, 76, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · exact ⟨3, hq3, by norm_num, ⟨by first | decide | norm_num, 121, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 130, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp

    · norm_num at hp
    · norm_num at hp
    · exact ⟨3, hq3, by norm_num, ⟨by first | decide | norm_num, 102, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · exact ⟨3, hq3, by norm_num, ⟨by first | decide | norm_num, 63, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨5, hq5, by norm_num, ⟨by first | decide | norm_num, 18, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
  rcases Nat.lt_or_ge p 401 with hc3 | hc3
  · interval_cases p
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨3, hq3, by norm_num, ⟨by first | decide | norm_num, 43, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp

    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 25, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 83, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨3, hq3, by norm_num, ⟨by first | decide | norm_num, 18, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨5, hq5, by norm_num, ⟨by first | decide | norm_num, 32, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 45, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp

    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 95, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 165, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨7, hq7, by norm_num, ⟨by first | decide | norm_num, 132, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 163, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨3, hq3, by norm_num, ⟨by first | decide | norm_num, 47, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp

    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 131, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨7, hq7, by norm_num, ⟨by first | decide | norm_num, 49, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 159, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨3, hq3, by norm_num, ⟨by first | decide | norm_num, 120, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 20, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
  rcases Nat.lt_or_ge p 501 with hc4 | hc4
  · interval_cases p
    · exact ⟨3, hq3, by norm_num, ⟨by first | decide | norm_num, 85, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp

    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 168, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 29, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 74, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 36, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 51, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp

    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨3, hq3, by norm_num, ⟨by first | decide | norm_num, 165, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 171, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨3, hq3, by norm_num, ⟨by first | decide | norm_num, 160, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 145, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨11, hq11, by norm_num, ⟨by first | decide | norm_num, 184, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · exact ⟨5, hq5, by norm_num, ⟨by first | decide | norm_num, 53, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp

    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 166, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 31, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨5, hq5, by norm_num, ⟨by first | decide | norm_num, 121, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 113, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp

    · exact ⟨5, hq5, by norm_num, ⟨by first | decide | norm_num, 55, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
  rcases Nat.lt_or_ge p 601 with hc5 | hc5
  · interval_cases p
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 232, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨7, hq7, by norm_num, ⟨by first | decide | norm_num, 104, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨5, hq5, by norm_num, ⟨by first | decide | norm_num, 97, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · exact ⟨3, hq3, by norm_num, ⟨by first | decide | norm_num, 141, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp

    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 57, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨7, hq7, by norm_num, ⟨by first | decide | norm_num, 180, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨3, hq3, by norm_num, ⟨by first | decide | norm_num, 243, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp

    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 121, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨3, hq3, by norm_num, ⟨by first | decide | norm_num, 24, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · exact ⟨5, hq5, by norm_num, ⟨by first | decide | norm_num, 131, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 138, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 42, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp

    · exact ⟨5, hq5, by norm_num, ⟨by first | decide | norm_num, 140, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 188, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
  · interval_cases p
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 115, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨3, hq3, by norm_num, ⟨by first | decide | norm_num, 282, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 294, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨3, hq3, by norm_num, ⟨by first | decide | norm_num, 161, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · exact ⟨3, hq3, by norm_num, ⟨by first | decide | norm_num, 61, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp

    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨5, hq5, by norm_num, ⟨by first | decide | norm_num, 250, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨3, hq3, by norm_num, ⟨by first | decide | norm_num, 76, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · exact ⟨3, hq3, by norm_num, ⟨by first | decide | norm_num, 44, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 122, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨3, hq3, by norm_num, ⟨by first | decide | norm_num, 230, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp

    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 176, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 63, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 26, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨7, hq7, by norm_num, ⟨by first | decide | norm_num, 169, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨2, hq2, by norm_num, ⟨by first | decide | norm_num, 37, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp

    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨3, hq3, by norm_num, ⟨by first | decide | norm_num, 207, by first | decide | norm_num [Nat.ModEq]⟩⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp

