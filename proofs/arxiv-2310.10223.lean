import OMAStatements.S_arxiv_2310_10223

open OMA.S_arxiv_2310_10223

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_10223.main := by
  intro a x z ha hx hz hA hB hC
  have pa : ∀ n : ℤ, a (n + 12) = a n := ha
  have pz : ∀ n : ℤ, z (n + 3) = z n := hz
  have a13 : a 13 = a 1 := by simpa using pa 1
  have a14 : a 14 = a 2 := by simpa using pa 2
  have a15 : a 15 = a 3 := by simpa using pa 3
  have a16 : a 16 = a 4 := by simpa using pa 4
  have a17 : a 17 = a 5 := by simpa using pa 5
  have a18 : a 18 = a 6 := by simpa using pa 6
  have a19 : a 19 = a 7 := by simpa using pa 7
  have a20 : a 20 = a 8 := by simpa using pa 8
  have a21 : a 21 = a 9 := by simpa using pa 9
  have x13 : x 13 = x 1 := by simpa using hx 1
  have x14 : x 14 = x 2 := by simpa using hx 2
  have x15 : x 15 = x 3 := by simpa using hx 3
  have x16 : x 16 = x 4 := by simpa using hx 4
  have x17 : x 17 = x 5 := by simpa using hx 5
  have x18 : x 18 = x 6 := by simpa using hx 6
  have z4 : z 4 = z 1 := by simpa using pz 1
  have z5 : z 5 = z 2 := by simpa using pz 2
  have z6 : z 6 = z 3 := by simpa using pz 3
  have z7 : z 7 = z 1 := by rw [show (7:ℤ) = 4 + 3 by norm_num, pz, z4]
  have z8 : z 8 = z 2 := by rw [show (8:ℤ) = 5 + 3 by norm_num, pz, z5]
  have z9 : z 9 = z 3 := by rw [show (9:ℤ) = 6 + 3 by norm_num, pz, z6]
  have z10 : z 10 = z 1 := by rw [show (10:ℤ) = 7 + 3 by norm_num, pz, z7]
  have z11 : z 11 = z 2 := by rw [show (11:ℤ) = 8 + 3 by norm_num, pz, z8]
  have z12 : z 12 = z 3 := by rw [show (12:ℤ) = 9 + 3 by norm_num, pz, z9]
  have A0 := hA 0; have A1 := hA 1; have A2 := hA 2; have A3 := hA 3
  have A8 := hA 8; have A9 := hA 9
  have B0 := hB 0; have B2 := hB 2; have B6 := hB 6
  norm_num [a13, a14, a15, a16, a17, a18, a19, a20, a21, x13, x14, x15, x16, x17, x18,
    z4, z5, z6, z7, z8, z9, z10, z11, z12] at A0 A1 A2 A3 A8 A9 B0 B2 B6
  constructor
  · simp only [y]
    norm_num
    linear_combination (a 12 * x 2) * A0 + (a 9 * x 3 - x 2 * z 2) * B0 + (x 1 * x 3) * A1
      - (x 1 * x 2) * B2
  · simp only [u]
    norm_num [a14]
    linear_combination -(x 9) * B0 - (a 9) * A2 + (a 10) * A3 + (x 3) * B6 + (a 3) * A8 - (a 4) * A9
