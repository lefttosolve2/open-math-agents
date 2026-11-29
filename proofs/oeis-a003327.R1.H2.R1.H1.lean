import OMAReductions.R_oeis_a003327_R1_H2_R1

namespace OMA.A003327Window

private def Claim (n : ℕ) : Prop :=
  ∃ m k u v : ℕ, u < m ∧ v < k ∧
    n = 2 * m ^ 3 + k ^ 3 + (k + 1) ^ 3 + 6 * m * u ^ 2 + 3 * (2 * k + 1) * v * (v + 1)

-- A pair of cubes with even sum of roots and a pair with odd sum of roots.

private theorem block0 (i : ℕ) (hl : 0 ≤ i) (hu : i ≤ 11) :
    Claim (7373170279915 + 2 * i) := by
  interval_cases i
  · exact ⟨11788, 1289, 7603, 750, by decide, by decide, by decide +kernel⟩
  · exact ⟨15431, 455, 506, 447, by decide, by decide, by decide +kernel⟩
  · exact ⟨10624, 1975, 8799, 1431, by decide, by decide, by decide +kernel⟩
  · exact ⟨10726, 5141, 8460, 940, by decide, by decide, by decide +kernel⟩
  · exact ⟨12172, 2082, 7151, 1048, by decide, by decide, by decide +kernel⟩
  · exact ⟨13372, 1873, 5668, 179, by decide, by decide, by decide +kernel⟩
  · exact ⟨14139, 4827, 3816, 2994, by decide, by decide, by decide +kernel⟩
  · exact ⟨15373, 138, 1077, 6, by decide, by decide, by decide +kernel⟩
  · exact ⟨8510, 9795, 6648, 5839, by decide, by decide, by decide +kernel⟩
  · exact ⟨9775, 5549, 8842, 4166, by decide, by decide, by decide +kernel⟩
  · exact ⟨9799, 1749, 9649, 801, by decide, by decide, by decide +kernel⟩
  · exact ⟨13236, 3056, 5674, 2575, by decide, by decide, by decide +kernel⟩

private theorem block12 (i : ℕ) (hl : 12 ≤ i) (hu : i ≤ 23) :
    Claim (7373170279915 + 2 * i) := by
  interval_cases i
  · exact ⟨9172, 7238, 8199, 5620, by decide, by decide, by decide +kernel⟩
  · exact ⟨14302, 6483, 3344, 673, by decide, by decide, by decide +kernel⟩
  · exact ⟨9997, 937, 9461, 874, by decide, by decide, by decide +kernel⟩
  · exact ⟨15419, 1399, 509, 1201, by decide, by decide, by decide +kernel⟩
  · exact ⟨14165, 3320, 4358, 271, by decide, by decide, by decide +kernel⟩
  · exact ⟨10775, 4959, 8460, 64, by decide, by decide, by decide +kernel⟩
  · exact ⟨9822, 2982, 9555, 1579, by decide, by decide, by decide +kernel⟩
  · exact ⟨15181, 1500, 2013, 28, by decide, by decide, by decide +kernel⟩
  · exact ⟨14017, 6265, 171, 6038, by decide, by decide, by decide +kernel⟩
  · exact ⟨1249, 12113, 333, 7243, by decide, by decide, by decide +kernel⟩
  · exact ⟨14023, 6375, 541, 5863, by decide, by decide, by decide +kernel⟩
  · exact ⟨13271, 3777, 5668, 1201, by decide, by decide, by decide +kernel⟩

private theorem block24 (i : ℕ) (hl : 24 ≤ i) (hu : i ≤ 35) :
    Claim (7373170279915 + 2 * i) := by
  interval_cases i
  · exact ⟨10232, 3787, 9134, 72, by decide, by decide, by decide +kernel⟩
  · exact ⟨14956, 1791, 2706, 1133, by decide, by decide, by decide +kernel⟩
  · exact ⟨9695, 10155, 6804, 3538, by decide, by decide, by decide +kernel⟩
  · exact ⟨10382, 3457, 8997, 699, by decide, by decide, by decide +kernel⟩
  · exact ⟨9771, 856, 9691, 242, by decide, by decide, by decide +kernel⟩
  · exact ⟨10195, 4141, 9081, 1647, by decide, by decide, by decide +kernel⟩
  · exact ⟨11827, 1943, 7539, 1192, by decide, by decide, by decide +kernel⟩
  · exact ⟨12506, 2492, 6735, 1335, by decide, by decide, by decide +kernel⟩
  · exact ⟨14503, 2479, 3757, 948, by decide, by decide, by decide +kernel⟩
  · exact ⟨11983, 815, 7394, 7, by decide, by decide, by decide +kernel⟩
  · exact ⟨10510, 5256, 8268, 3777, by decide, by decide, by decide +kernel⟩
  · exact ⟨13772, 6081, 3069, 5023, by decide, by decide, by decide +kernel⟩

private theorem block36 (i : ℕ) (hl : 36 ≤ i) (hu : i ≤ 47) :
    Claim (7373170279915 + 2 * i) := by
  interval_cases i
  · exact ⟨15336, 2961, 176, 2425, by decide, by decide, by decide +kernel⟩
  · exact ⟨15243, 1162, 1770, 123, by decide, by decide, by decide +kernel⟩
  · exact ⟨15240, 1970, 1741, 355, by decide, by decide, by decide +kernel⟩
  · exact ⟨11680, 7313, 6432, 3391, by decide, by decide, by decide +kernel⟩
  · exact ⟨11837, 4166, 7305, 2204, by decide, by decide, by decide +kernel⟩
  · exact ⟨11037, 2144, 8381, 1004, by decide, by decide, by decide +kernel⟩
  · exact ⟨10324, 2111, 9121, 151, by decide, by decide, by decide +kernel⟩
  · exact ⟨14057, 4406, 4418, 136, by decide, by decide, by decide +kernel⟩
  · exact ⟨12227, 10491, 1893, 4264, by decide, by decide, by decide +kernel⟩
  · exact ⟨11109, 2379, 8307, 577, by decide, by decide, by decide +kernel⟩
  · exact ⟨9999, 1447, 9451, 1015, by decide, by decide, by decide +kernel⟩
  · exact ⟨10611, 1238, 8843, 421, by decide, by decide, by decide +kernel⟩

private theorem block48 (i : ℕ) (hl : 48 ≤ i) (hu : i ≤ 59) :
    Claim (7373170279915 + 2 * i) := by
  interval_cases i
  · exact ⟨493, 13040, 36, 6127, by decide, by decide, by decide +kernel⟩
  · exact ⟨15217, 774, 1882, 595, by decide, by decide, by decide +kernel⟩
  · exact ⟨13042, 1480, 6119, 58, by decide, by decide, by decide +kernel⟩
  · exact ⟨15080, 4156, 1613, 2331, by decide, by decide, by decide +kernel⟩
  · exact ⟨11867, 2882, 7412, 2029, by decide, by decide, by decide +kernel⟩
  · exact ⟨14855, 4635, 1269, 4129, by decide, by decide, by decide +kernel⟩
  · exact ⟨11225, 2686, 8145, 1527, by decide, by decide, by decide +kernel⟩
  · exact ⟨13157, 1196, 5971, 123, by decide, by decide, by decide +kernel⟩
  · exact ⟨12847, 2389, 6312, 1543, by decide, by decide, by decide +kernel⟩
  · exact ⟨9850, 2471, 9579, 769, by decide, by decide, by decide +kernel⟩
  · exact ⟨12662, 8426, 2217, 5871, by decide, by decide, by decide +kernel⟩
  · exact ⟨11144, 756, 8298, 275, by decide, by decide, by decide +kernel⟩

theorem solve : OMA.R_oeis_a003327_R1_H2_R1.H1 := by
  intro n hl ho _ hu
  let i := (n - 7373170279915) / 2
  have hi : i ≤ 59 := by dsimp [i]; omega
  have he : 7373170279915 + 2 * i = n := by dsimp [i]; omega
  change Claim n
  rw [← he]
  by_cases h0 : i ≤ 11
  · exact block0 i (by omega) h0
  by_cases h12 : i ≤ 23
  · exact block12 i (by omega) h12
  by_cases h24 : i ≤ 35
  · exact block24 i (by omega) h24
  by_cases h36 : i ≤ 47
  · exact block36 i (by omega) h36
  exact block48 i (by omega) hi

end OMA.A003327Window

theorem OMA.solution : OMA.R_oeis_a003327_R1_H2_R1.H1 :=
  OMA.A003327Window.solve
