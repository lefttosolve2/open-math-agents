import OMAReductions.R_oeis_a254041_R1

private def goodSexy : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 131, 137, 151, 157, 163, 167, 173, 179, 191, 193, 197, 199, 223, 227, 229, 233, 239, 251, 257, 263, 269, 271, 277, 283, 307, 311, 313, 317, 331, 337, 347, 353, 359, 367, 373, 379, 383, 389, 433, 439, 443, 449, 457, 461, 463, 467, 503, 509, 541, 547, 557, 563, 569, 571, 577, 587, 593]

private lemma goodSexy_ok : ∀ p ∈ goodSexy, OMA.S_oeis_a254041.IsA136207 p := by
  intro p hp
  simp only [goodSexy, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩

theorem OMA.solution : OMA.R_oeis_a254041_R1.H1 := by
  intro n h300 h4
  match n, h300, h4 with
  | 0, _, h => omega
  | 1, _, h => omega
  | 2, _, h => omega
  | 3, _, h => omega
  | 4, _, h => omega
  | 5, _, _ => exact ⟨5, 5, goodSexy_ok 5 (by decide), goodSexy_ok 5 (by decide), rfl⟩
  | 6, _, _ => exact ⟨5, 7, goodSexy_ok 5 (by decide), goodSexy_ok 7 (by decide), rfl⟩
  | 7, _, _ => exact ⟨7, 7, goodSexy_ok 7 (by decide), goodSexy_ok 7 (by decide), rfl⟩
  | 8, _, _ => exact ⟨5, 11, goodSexy_ok 5 (by decide), goodSexy_ok 11 (by decide), rfl⟩
  | 9, _, _ => exact ⟨5, 13, goodSexy_ok 5 (by decide), goodSexy_ok 13 (by decide), rfl⟩
  | 10, _, _ => exact ⟨7, 13, goodSexy_ok 7 (by decide), goodSexy_ok 13 (by decide), rfl⟩
  | 11, _, _ => exact ⟨5, 17, goodSexy_ok 5 (by decide), goodSexy_ok 17 (by decide), rfl⟩
  | 12, _, _ => exact ⟨5, 19, goodSexy_ok 5 (by decide), goodSexy_ok 19 (by decide), rfl⟩
  | 13, _, _ => exact ⟨7, 19, goodSexy_ok 7 (by decide), goodSexy_ok 19 (by decide), rfl⟩
  | 14, _, _ => exact ⟨5, 23, goodSexy_ok 5 (by decide), goodSexy_ok 23 (by decide), rfl⟩
  | 15, _, _ => exact ⟨7, 23, goodSexy_ok 7 (by decide), goodSexy_ok 23 (by decide), rfl⟩
  | 16, _, _ => exact ⟨13, 19, goodSexy_ok 13 (by decide), goodSexy_ok 19 (by decide), rfl⟩
  | 17, _, _ => exact ⟨5, 29, goodSexy_ok 5 (by decide), goodSexy_ok 29 (by decide), rfl⟩
  | 18, _, _ => exact ⟨5, 31, goodSexy_ok 5 (by decide), goodSexy_ok 31 (by decide), rfl⟩
  | 19, _, _ => exact ⟨7, 31, goodSexy_ok 7 (by decide), goodSexy_ok 31 (by decide), rfl⟩
  | 20, _, _ => exact ⟨11, 29, goodSexy_ok 11 (by decide), goodSexy_ok 29 (by decide), rfl⟩
  | 21, _, _ => exact ⟨5, 37, goodSexy_ok 5 (by decide), goodSexy_ok 37 (by decide), rfl⟩
  | 22, _, _ => exact ⟨7, 37, goodSexy_ok 7 (by decide), goodSexy_ok 37 (by decide), rfl⟩
  | 23, _, _ => exact ⟨5, 41, goodSexy_ok 5 (by decide), goodSexy_ok 41 (by decide), rfl⟩
  | 24, _, _ => exact ⟨5, 43, goodSexy_ok 5 (by decide), goodSexy_ok 43 (by decide), rfl⟩
  | 25, _, _ => exact ⟨7, 43, goodSexy_ok 7 (by decide), goodSexy_ok 43 (by decide), rfl⟩
  | 26, _, _ => exact ⟨5, 47, goodSexy_ok 5 (by decide), goodSexy_ok 47 (by decide), rfl⟩
  | 27, _, _ => exact ⟨7, 47, goodSexy_ok 7 (by decide), goodSexy_ok 47 (by decide), rfl⟩
  | 28, _, _ => exact ⟨13, 43, goodSexy_ok 13 (by decide), goodSexy_ok 43 (by decide), rfl⟩
  | 29, _, _ => exact ⟨5, 53, goodSexy_ok 5 (by decide), goodSexy_ok 53 (by decide), rfl⟩
  | 30, _, _ => exact ⟨7, 53, goodSexy_ok 7 (by decide), goodSexy_ok 53 (by decide), rfl⟩
  | 31, _, _ => exact ⟨19, 43, goodSexy_ok 19 (by decide), goodSexy_ok 43 (by decide), rfl⟩
  | 32, _, _ => exact ⟨5, 59, goodSexy_ok 5 (by decide), goodSexy_ok 59 (by decide), rfl⟩
  | 33, _, _ => exact ⟨5, 61, goodSexy_ok 5 (by decide), goodSexy_ok 61 (by decide), rfl⟩
  | 34, _, _ => exact ⟨7, 61, goodSexy_ok 7 (by decide), goodSexy_ok 61 (by decide), rfl⟩
  | 35, _, _ => exact ⟨11, 59, goodSexy_ok 11 (by decide), goodSexy_ok 59 (by decide), rfl⟩
  | 36, _, _ => exact ⟨5, 67, goodSexy_ok 5 (by decide), goodSexy_ok 67 (by decide), rfl⟩
  | 37, _, _ => exact ⟨7, 67, goodSexy_ok 7 (by decide), goodSexy_ok 67 (by decide), rfl⟩
  | 38, _, _ => exact ⟨17, 59, goodSexy_ok 17 (by decide), goodSexy_ok 59 (by decide), rfl⟩
  | 39, _, _ => exact ⟨5, 73, goodSexy_ok 5 (by decide), goodSexy_ok 73 (by decide), rfl⟩
  | 40, _, _ => exact ⟨7, 73, goodSexy_ok 7 (by decide), goodSexy_ok 73 (by decide), rfl⟩
  | 41, _, _ => exact ⟨23, 59, goodSexy_ok 23 (by decide), goodSexy_ok 59 (by decide), rfl⟩
  | 42, _, _ => exact ⟨5, 79, goodSexy_ok 5 (by decide), goodSexy_ok 79 (by decide), rfl⟩
  | 43, _, _ => exact ⟨7, 79, goodSexy_ok 7 (by decide), goodSexy_ok 79 (by decide), rfl⟩
  | 44, _, _ => exact ⟨5, 83, goodSexy_ok 5 (by decide), goodSexy_ok 83 (by decide), rfl⟩
  | 45, _, _ => exact ⟨7, 83, goodSexy_ok 7 (by decide), goodSexy_ok 83 (by decide), rfl⟩
  | 46, _, _ => exact ⟨13, 79, goodSexy_ok 13 (by decide), goodSexy_ok 79 (by decide), rfl⟩
  | 47, _, _ => exact ⟨5, 89, goodSexy_ok 5 (by decide), goodSexy_ok 89 (by decide), rfl⟩
  | 48, _, _ => exact ⟨7, 89, goodSexy_ok 7 (by decide), goodSexy_ok 89 (by decide), rfl⟩
  | 49, _, _ => exact ⟨19, 79, goodSexy_ok 19 (by decide), goodSexy_ok 79 (by decide), rfl⟩
  | 50, _, _ => exact ⟨11, 89, goodSexy_ok 11 (by decide), goodSexy_ok 89 (by decide), rfl⟩
  | 51, _, _ => exact ⟨5, 97, goodSexy_ok 5 (by decide), goodSexy_ok 97 (by decide), rfl⟩
  | 52, _, _ => exact ⟨7, 97, goodSexy_ok 7 (by decide), goodSexy_ok 97 (by decide), rfl⟩
  | 53, _, _ => exact ⟨5, 101, goodSexy_ok 5 (by decide), goodSexy_ok 101 (by decide), rfl⟩
  | 54, _, _ => exact ⟨5, 103, goodSexy_ok 5 (by decide), goodSexy_ok 103 (by decide), rfl⟩
  | 55, _, _ => exact ⟨7, 103, goodSexy_ok 7 (by decide), goodSexy_ok 103 (by decide), rfl⟩
  | 56, _, _ => exact ⟨5, 107, goodSexy_ok 5 (by decide), goodSexy_ok 107 (by decide), rfl⟩
  | 57, _, _ => exact ⟨5, 109, goodSexy_ok 5 (by decide), goodSexy_ok 109 (by decide), rfl⟩
  | 58, _, _ => exact ⟨7, 109, goodSexy_ok 7 (by decide), goodSexy_ok 109 (by decide), rfl⟩
  | 59, _, _ => exact ⟨5, 113, goodSexy_ok 5 (by decide), goodSexy_ok 113 (by decide), rfl⟩
  | 60, _, _ => exact ⟨7, 113, goodSexy_ok 7 (by decide), goodSexy_ok 113 (by decide), rfl⟩
  | 61, _, _ => exact ⟨13, 109, goodSexy_ok 13 (by decide), goodSexy_ok 109 (by decide), rfl⟩
  | 62, _, _ => exact ⟨11, 113, goodSexy_ok 11 (by decide), goodSexy_ok 113 (by decide), rfl⟩
  | 63, _, _ => exact ⟨13, 113, goodSexy_ok 13 (by decide), goodSexy_ok 113 (by decide), rfl⟩
  | 64, _, _ => exact ⟨19, 109, goodSexy_ok 19 (by decide), goodSexy_ok 109 (by decide), rfl⟩
  | 65, _, _ => exact ⟨17, 113, goodSexy_ok 17 (by decide), goodSexy_ok 113 (by decide), rfl⟩
  | 66, _, _ => exact ⟨19, 113, goodSexy_ok 19 (by decide), goodSexy_ok 113 (by decide), rfl⟩
  | 67, _, _ => exact ⟨31, 103, goodSexy_ok 31 (by decide), goodSexy_ok 103 (by decide), rfl⟩
  | 68, _, _ => exact ⟨5, 131, goodSexy_ok 5 (by decide), goodSexy_ok 131 (by decide), rfl⟩
  | 69, _, _ => exact ⟨7, 131, goodSexy_ok 7 (by decide), goodSexy_ok 131 (by decide), rfl⟩
  | 70, _, _ => exact ⟨31, 109, goodSexy_ok 31 (by decide), goodSexy_ok 109 (by decide), rfl⟩
  | 71, _, _ => exact ⟨5, 137, goodSexy_ok 5 (by decide), goodSexy_ok 137 (by decide), rfl⟩
  | 72, _, _ => exact ⟨7, 137, goodSexy_ok 7 (by decide), goodSexy_ok 137 (by decide), rfl⟩
  | 73, _, _ => exact ⟨37, 109, goodSexy_ok 37 (by decide), goodSexy_ok 109 (by decide), rfl⟩
  | 74, _, _ => exact ⟨11, 137, goodSexy_ok 11 (by decide), goodSexy_ok 137 (by decide), rfl⟩
  | 75, _, _ => exact ⟨13, 137, goodSexy_ok 13 (by decide), goodSexy_ok 137 (by decide), rfl⟩
  | 76, _, _ => exact ⟨43, 109, goodSexy_ok 43 (by decide), goodSexy_ok 109 (by decide), rfl⟩
  | 77, _, _ => exact ⟨17, 137, goodSexy_ok 17 (by decide), goodSexy_ok 137 (by decide), rfl⟩
  | 78, _, _ => exact ⟨5, 151, goodSexy_ok 5 (by decide), goodSexy_ok 151 (by decide), rfl⟩
  | 79, _, _ => exact ⟨7, 151, goodSexy_ok 7 (by decide), goodSexy_ok 151 (by decide), rfl⟩
  | 80, _, _ => exact ⟨23, 137, goodSexy_ok 23 (by decide), goodSexy_ok 137 (by decide), rfl⟩
  | 81, _, _ => exact ⟨5, 157, goodSexy_ok 5 (by decide), goodSexy_ok 157 (by decide), rfl⟩
  | 82, _, _ => exact ⟨7, 157, goodSexy_ok 7 (by decide), goodSexy_ok 157 (by decide), rfl⟩
  | 83, _, _ => exact ⟨29, 137, goodSexy_ok 29 (by decide), goodSexy_ok 137 (by decide), rfl⟩
  | 84, _, _ => exact ⟨5, 163, goodSexy_ok 5 (by decide), goodSexy_ok 163 (by decide), rfl⟩
  | 85, _, _ => exact ⟨7, 163, goodSexy_ok 7 (by decide), goodSexy_ok 163 (by decide), rfl⟩
  | 86, _, _ => exact ⟨5, 167, goodSexy_ok 5 (by decide), goodSexy_ok 167 (by decide), rfl⟩
  | 87, _, _ => exact ⟨7, 167, goodSexy_ok 7 (by decide), goodSexy_ok 167 (by decide), rfl⟩
  | 88, _, _ => exact ⟨13, 163, goodSexy_ok 13 (by decide), goodSexy_ok 163 (by decide), rfl⟩
  | 89, _, _ => exact ⟨5, 173, goodSexy_ok 5 (by decide), goodSexy_ok 173 (by decide), rfl⟩
  | 90, _, _ => exact ⟨7, 173, goodSexy_ok 7 (by decide), goodSexy_ok 173 (by decide), rfl⟩
  | 91, _, _ => exact ⟨19, 163, goodSexy_ok 19 (by decide), goodSexy_ok 163 (by decide), rfl⟩
  | 92, _, _ => exact ⟨5, 179, goodSexy_ok 5 (by decide), goodSexy_ok 179 (by decide), rfl⟩
  | 93, _, _ => exact ⟨7, 179, goodSexy_ok 7 (by decide), goodSexy_ok 179 (by decide), rfl⟩
  | 94, _, _ => exact ⟨31, 157, goodSexy_ok 31 (by decide), goodSexy_ok 157 (by decide), rfl⟩
  | 95, _, _ => exact ⟨11, 179, goodSexy_ok 11 (by decide), goodSexy_ok 179 (by decide), rfl⟩
  | 96, _, _ => exact ⟨13, 179, goodSexy_ok 13 (by decide), goodSexy_ok 179 (by decide), rfl⟩
  | 97, _, _ => exact ⟨31, 163, goodSexy_ok 31 (by decide), goodSexy_ok 163 (by decide), rfl⟩
  | 98, _, _ => exact ⟨5, 191, goodSexy_ok 5 (by decide), goodSexy_ok 191 (by decide), rfl⟩
  | 99, _, _ => exact ⟨5, 193, goodSexy_ok 5 (by decide), goodSexy_ok 193 (by decide), rfl⟩
  | 100, _, _ => exact ⟨7, 193, goodSexy_ok 7 (by decide), goodSexy_ok 193 (by decide), rfl⟩
  | 101, _, _ => exact ⟨5, 197, goodSexy_ok 5 (by decide), goodSexy_ok 197 (by decide), rfl⟩
  | 102, _, _ => exact ⟨5, 199, goodSexy_ok 5 (by decide), goodSexy_ok 199 (by decide), rfl⟩
  | 103, _, _ => exact ⟨7, 199, goodSexy_ok 7 (by decide), goodSexy_ok 199 (by decide), rfl⟩
  | 104, _, _ => exact ⟨11, 197, goodSexy_ok 11 (by decide), goodSexy_ok 197 (by decide), rfl⟩
  | 105, _, _ => exact ⟨11, 199, goodSexy_ok 11 (by decide), goodSexy_ok 199 (by decide), rfl⟩
  | 106, _, _ => exact ⟨13, 199, goodSexy_ok 13 (by decide), goodSexy_ok 199 (by decide), rfl⟩
  | 107, _, _ => exact ⟨17, 197, goodSexy_ok 17 (by decide), goodSexy_ok 197 (by decide), rfl⟩
  | 108, _, _ => exact ⟨17, 199, goodSexy_ok 17 (by decide), goodSexy_ok 199 (by decide), rfl⟩
  | 109, _, _ => exact ⟨19, 199, goodSexy_ok 19 (by decide), goodSexy_ok 199 (by decide), rfl⟩
  | 110, _, _ => exact ⟨23, 197, goodSexy_ok 23 (by decide), goodSexy_ok 197 (by decide), rfl⟩
  | 111, _, _ => exact ⟨23, 199, goodSexy_ok 23 (by decide), goodSexy_ok 199 (by decide), rfl⟩
  | 112, _, _ => exact ⟨31, 193, goodSexy_ok 31 (by decide), goodSexy_ok 193 (by decide), rfl⟩
  | 113, _, _ => exact ⟨29, 197, goodSexy_ok 29 (by decide), goodSexy_ok 197 (by decide), rfl⟩
  | 114, _, _ => exact ⟨5, 223, goodSexy_ok 5 (by decide), goodSexy_ok 223 (by decide), rfl⟩
  | 115, _, _ => exact ⟨7, 223, goodSexy_ok 7 (by decide), goodSexy_ok 223 (by decide), rfl⟩
  | 116, _, _ => exact ⟨5, 227, goodSexy_ok 5 (by decide), goodSexy_ok 227 (by decide), rfl⟩
  | 117, _, _ => exact ⟨5, 229, goodSexy_ok 5 (by decide), goodSexy_ok 229 (by decide), rfl⟩
  | 118, _, _ => exact ⟨7, 229, goodSexy_ok 7 (by decide), goodSexy_ok 229 (by decide), rfl⟩
  | 119, _, _ => exact ⟨5, 233, goodSexy_ok 5 (by decide), goodSexy_ok 233 (by decide), rfl⟩
  | 120, _, _ => exact ⟨7, 233, goodSexy_ok 7 (by decide), goodSexy_ok 233 (by decide), rfl⟩
  | 121, _, _ => exact ⟨13, 229, goodSexy_ok 13 (by decide), goodSexy_ok 229 (by decide), rfl⟩
  | 122, _, _ => exact ⟨5, 239, goodSexy_ok 5 (by decide), goodSexy_ok 239 (by decide), rfl⟩
  | 123, _, _ => exact ⟨7, 239, goodSexy_ok 7 (by decide), goodSexy_ok 239 (by decide), rfl⟩
  | 124, _, _ => exact ⟨19, 229, goodSexy_ok 19 (by decide), goodSexy_ok 229 (by decide), rfl⟩
  | 125, _, _ => exact ⟨11, 239, goodSexy_ok 11 (by decide), goodSexy_ok 239 (by decide), rfl⟩
  | 126, _, _ => exact ⟨13, 239, goodSexy_ok 13 (by decide), goodSexy_ok 239 (by decide), rfl⟩
  | 127, _, _ => exact ⟨31, 223, goodSexy_ok 31 (by decide), goodSexy_ok 223 (by decide), rfl⟩
  | 128, _, _ => exact ⟨5, 251, goodSexy_ok 5 (by decide), goodSexy_ok 251 (by decide), rfl⟩
  | 129, _, _ => exact ⟨7, 251, goodSexy_ok 7 (by decide), goodSexy_ok 251 (by decide), rfl⟩
  | 130, _, _ => exact ⟨31, 229, goodSexy_ok 31 (by decide), goodSexy_ok 229 (by decide), rfl⟩
  | 131, _, _ => exact ⟨5, 257, goodSexy_ok 5 (by decide), goodSexy_ok 257 (by decide), rfl⟩
  | 132, _, _ => exact ⟨7, 257, goodSexy_ok 7 (by decide), goodSexy_ok 257 (by decide), rfl⟩
  | 133, _, _ => exact ⟨37, 229, goodSexy_ok 37 (by decide), goodSexy_ok 229 (by decide), rfl⟩
  | 134, _, _ => exact ⟨5, 263, goodSexy_ok 5 (by decide), goodSexy_ok 263 (by decide), rfl⟩
  | 135, _, _ => exact ⟨7, 263, goodSexy_ok 7 (by decide), goodSexy_ok 263 (by decide), rfl⟩
  | 136, _, _ => exact ⟨43, 229, goodSexy_ok 43 (by decide), goodSexy_ok 229 (by decide), rfl⟩
  | 137, _, _ => exact ⟨5, 269, goodSexy_ok 5 (by decide), goodSexy_ok 269 (by decide), rfl⟩
  | 138, _, _ => exact ⟨5, 271, goodSexy_ok 5 (by decide), goodSexy_ok 271 (by decide), rfl⟩
  | 139, _, _ => exact ⟨7, 271, goodSexy_ok 7 (by decide), goodSexy_ok 271 (by decide), rfl⟩
  | 140, _, _ => exact ⟨11, 269, goodSexy_ok 11 (by decide), goodSexy_ok 269 (by decide), rfl⟩
  | 141, _, _ => exact ⟨5, 277, goodSexy_ok 5 (by decide), goodSexy_ok 277 (by decide), rfl⟩
  | 142, _, _ => exact ⟨7, 277, goodSexy_ok 7 (by decide), goodSexy_ok 277 (by decide), rfl⟩
  | 143, _, _ => exact ⟨17, 269, goodSexy_ok 17 (by decide), goodSexy_ok 269 (by decide), rfl⟩
  | 144, _, _ => exact ⟨5, 283, goodSexy_ok 5 (by decide), goodSexy_ok 283 (by decide), rfl⟩
  | 145, _, _ => exact ⟨7, 283, goodSexy_ok 7 (by decide), goodSexy_ok 283 (by decide), rfl⟩
  | 146, _, _ => exact ⟨23, 269, goodSexy_ok 23 (by decide), goodSexy_ok 269 (by decide), rfl⟩
  | 147, _, _ => exact ⟨11, 283, goodSexy_ok 11 (by decide), goodSexy_ok 283 (by decide), rfl⟩
  | 148, _, _ => exact ⟨13, 283, goodSexy_ok 13 (by decide), goodSexy_ok 283 (by decide), rfl⟩
  | 149, _, _ => exact ⟨29, 269, goodSexy_ok 29 (by decide), goodSexy_ok 269 (by decide), rfl⟩
  | 150, _, _ => exact ⟨17, 283, goodSexy_ok 17 (by decide), goodSexy_ok 283 (by decide), rfl⟩
  | 151, _, _ => exact ⟨19, 283, goodSexy_ok 19 (by decide), goodSexy_ok 283 (by decide), rfl⟩
  | 152, _, _ => exact ⟨41, 263, goodSexy_ok 41 (by decide), goodSexy_ok 263 (by decide), rfl⟩
  | 153, _, _ => exact ⟨23, 283, goodSexy_ok 23 (by decide), goodSexy_ok 283 (by decide), rfl⟩
  | 154, _, _ => exact ⟨31, 277, goodSexy_ok 31 (by decide), goodSexy_ok 277 (by decide), rfl⟩
  | 155, _, _ => exact ⟨41, 269, goodSexy_ok 41 (by decide), goodSexy_ok 269 (by decide), rfl⟩
  | 156, _, _ => exact ⟨5, 307, goodSexy_ok 5 (by decide), goodSexy_ok 307 (by decide), rfl⟩
  | 157, _, _ => exact ⟨7, 307, goodSexy_ok 7 (by decide), goodSexy_ok 307 (by decide), rfl⟩
  | 158, _, _ => exact ⟨5, 311, goodSexy_ok 5 (by decide), goodSexy_ok 311 (by decide), rfl⟩
  | 159, _, _ => exact ⟨5, 313, goodSexy_ok 5 (by decide), goodSexy_ok 313 (by decide), rfl⟩
  | 160, _, _ => exact ⟨7, 313, goodSexy_ok 7 (by decide), goodSexy_ok 313 (by decide), rfl⟩
  | 161, _, _ => exact ⟨5, 317, goodSexy_ok 5 (by decide), goodSexy_ok 317 (by decide), rfl⟩
  | 162, _, _ => exact ⟨7, 317, goodSexy_ok 7 (by decide), goodSexy_ok 317 (by decide), rfl⟩
  | 163, _, _ => exact ⟨13, 313, goodSexy_ok 13 (by decide), goodSexy_ok 313 (by decide), rfl⟩
  | 164, _, _ => exact ⟨11, 317, goodSexy_ok 11 (by decide), goodSexy_ok 317 (by decide), rfl⟩
  | 165, _, _ => exact ⟨13, 317, goodSexy_ok 13 (by decide), goodSexy_ok 317 (by decide), rfl⟩
  | 166, _, _ => exact ⟨19, 313, goodSexy_ok 19 (by decide), goodSexy_ok 313 (by decide), rfl⟩
  | 167, _, _ => exact ⟨17, 317, goodSexy_ok 17 (by decide), goodSexy_ok 317 (by decide), rfl⟩
  | 168, _, _ => exact ⟨5, 331, goodSexy_ok 5 (by decide), goodSexy_ok 331 (by decide), rfl⟩
  | 169, _, _ => exact ⟨7, 331, goodSexy_ok 7 (by decide), goodSexy_ok 331 (by decide), rfl⟩
  | 170, _, _ => exact ⟨23, 317, goodSexy_ok 23 (by decide), goodSexy_ok 317 (by decide), rfl⟩
  | 171, _, _ => exact ⟨5, 337, goodSexy_ok 5 (by decide), goodSexy_ok 337 (by decide), rfl⟩
  | 172, _, _ => exact ⟨7, 337, goodSexy_ok 7 (by decide), goodSexy_ok 337 (by decide), rfl⟩
  | 173, _, _ => exact ⟨29, 317, goodSexy_ok 29 (by decide), goodSexy_ok 317 (by decide), rfl⟩
  | 174, _, _ => exact ⟨11, 337, goodSexy_ok 11 (by decide), goodSexy_ok 337 (by decide), rfl⟩
  | 175, _, _ => exact ⟨13, 337, goodSexy_ok 13 (by decide), goodSexy_ok 337 (by decide), rfl⟩
  | 176, _, _ => exact ⟨5, 347, goodSexy_ok 5 (by decide), goodSexy_ok 347 (by decide), rfl⟩
  | 177, _, _ => exact ⟨7, 347, goodSexy_ok 7 (by decide), goodSexy_ok 347 (by decide), rfl⟩
  | 178, _, _ => exact ⟨19, 337, goodSexy_ok 19 (by decide), goodSexy_ok 337 (by decide), rfl⟩
  | 179, _, _ => exact ⟨5, 353, goodSexy_ok 5 (by decide), goodSexy_ok 353 (by decide), rfl⟩
  | 180, _, _ => exact ⟨7, 353, goodSexy_ok 7 (by decide), goodSexy_ok 353 (by decide), rfl⟩
  | 181, _, _ => exact ⟨31, 331, goodSexy_ok 31 (by decide), goodSexy_ok 331 (by decide), rfl⟩
  | 182, _, _ => exact ⟨5, 359, goodSexy_ok 5 (by decide), goodSexy_ok 359 (by decide), rfl⟩
  | 183, _, _ => exact ⟨7, 359, goodSexy_ok 7 (by decide), goodSexy_ok 359 (by decide), rfl⟩
  | 184, _, _ => exact ⟨31, 337, goodSexy_ok 31 (by decide), goodSexy_ok 337 (by decide), rfl⟩
  | 185, _, _ => exact ⟨11, 359, goodSexy_ok 11 (by decide), goodSexy_ok 359 (by decide), rfl⟩
  | 186, _, _ => exact ⟨5, 367, goodSexy_ok 5 (by decide), goodSexy_ok 367 (by decide), rfl⟩
  | 187, _, _ => exact ⟨7, 367, goodSexy_ok 7 (by decide), goodSexy_ok 367 (by decide), rfl⟩
  | 188, _, _ => exact ⟨17, 359, goodSexy_ok 17 (by decide), goodSexy_ok 359 (by decide), rfl⟩
  | 189, _, _ => exact ⟨5, 373, goodSexy_ok 5 (by decide), goodSexy_ok 373 (by decide), rfl⟩
  | 190, _, _ => exact ⟨7, 373, goodSexy_ok 7 (by decide), goodSexy_ok 373 (by decide), rfl⟩
  | 191, _, _ => exact ⟨23, 359, goodSexy_ok 23 (by decide), goodSexy_ok 359 (by decide), rfl⟩
  | 192, _, _ => exact ⟨5, 379, goodSexy_ok 5 (by decide), goodSexy_ok 379 (by decide), rfl⟩
  | 193, _, _ => exact ⟨7, 379, goodSexy_ok 7 (by decide), goodSexy_ok 379 (by decide), rfl⟩
  | 194, _, _ => exact ⟨5, 383, goodSexy_ok 5 (by decide), goodSexy_ok 383 (by decide), rfl⟩
  | 195, _, _ => exact ⟨7, 383, goodSexy_ok 7 (by decide), goodSexy_ok 383 (by decide), rfl⟩
  | 196, _, _ => exact ⟨13, 379, goodSexy_ok 13 (by decide), goodSexy_ok 379 (by decide), rfl⟩
  | 197, _, _ => exact ⟨5, 389, goodSexy_ok 5 (by decide), goodSexy_ok 389 (by decide), rfl⟩
  | 198, _, _ => exact ⟨7, 389, goodSexy_ok 7 (by decide), goodSexy_ok 389 (by decide), rfl⟩
  | 199, _, _ => exact ⟨19, 379, goodSexy_ok 19 (by decide), goodSexy_ok 379 (by decide), rfl⟩
  | 200, _, _ => exact ⟨11, 389, goodSexy_ok 11 (by decide), goodSexy_ok 389 (by decide), rfl⟩
  | 201, _, _ => exact ⟨13, 389, goodSexy_ok 13 (by decide), goodSexy_ok 389 (by decide), rfl⟩
  | 202, _, _ => exact ⟨31, 373, goodSexy_ok 31 (by decide), goodSexy_ok 373 (by decide), rfl⟩
  | 203, _, _ => exact ⟨17, 389, goodSexy_ok 17 (by decide), goodSexy_ok 389 (by decide), rfl⟩
  | 204, _, _ => exact ⟨19, 389, goodSexy_ok 19 (by decide), goodSexy_ok 389 (by decide), rfl⟩
  | 205, _, _ => exact ⟨31, 379, goodSexy_ok 31 (by decide), goodSexy_ok 379 (by decide), rfl⟩
  | 206, _, _ => exact ⟨23, 389, goodSexy_ok 23 (by decide), goodSexy_ok 389 (by decide), rfl⟩
  | 207, _, _ => exact ⟨31, 383, goodSexy_ok 31 (by decide), goodSexy_ok 383 (by decide), rfl⟩
  | 208, _, _ => exact ⟨37, 379, goodSexy_ok 37 (by decide), goodSexy_ok 379 (by decide), rfl⟩
  | 209, _, _ => exact ⟨29, 389, goodSexy_ok 29 (by decide), goodSexy_ok 389 (by decide), rfl⟩
  | 210, _, _ => exact ⟨31, 389, goodSexy_ok 31 (by decide), goodSexy_ok 389 (by decide), rfl⟩
  | 211, _, _ => exact ⟨43, 379, goodSexy_ok 43 (by decide), goodSexy_ok 379 (by decide), rfl⟩
  | 212, _, _ => exact ⟨41, 383, goodSexy_ok 41 (by decide), goodSexy_ok 383 (by decide), rfl⟩
  | 213, _, _ => exact ⟨37, 389, goodSexy_ok 37 (by decide), goodSexy_ok 389 (by decide), rfl⟩
  | 214, _, _ => exact ⟨61, 367, goodSexy_ok 61 (by decide), goodSexy_ok 367 (by decide), rfl⟩
  | 215, _, _ => exact ⟨41, 389, goodSexy_ok 41 (by decide), goodSexy_ok 389 (by decide), rfl⟩
  | 216, _, _ => exact ⟨43, 389, goodSexy_ok 43 (by decide), goodSexy_ok 389 (by decide), rfl⟩
  | 217, _, _ => exact ⟨61, 373, goodSexy_ok 61 (by decide), goodSexy_ok 373 (by decide), rfl⟩
  | 218, _, _ => exact ⟨47, 389, goodSexy_ok 47 (by decide), goodSexy_ok 389 (by decide), rfl⟩
  | 219, _, _ => exact ⟨5, 433, goodSexy_ok 5 (by decide), goodSexy_ok 433 (by decide), rfl⟩
  | 220, _, _ => exact ⟨7, 433, goodSexy_ok 7 (by decide), goodSexy_ok 433 (by decide), rfl⟩
  | 221, _, _ => exact ⟨53, 389, goodSexy_ok 53 (by decide), goodSexy_ok 389 (by decide), rfl⟩
  | 222, _, _ => exact ⟨5, 439, goodSexy_ok 5 (by decide), goodSexy_ok 439 (by decide), rfl⟩
  | 223, _, _ => exact ⟨7, 439, goodSexy_ok 7 (by decide), goodSexy_ok 439 (by decide), rfl⟩
  | 224, _, _ => exact ⟨5, 443, goodSexy_ok 5 (by decide), goodSexy_ok 443 (by decide), rfl⟩
  | 225, _, _ => exact ⟨7, 443, goodSexy_ok 7 (by decide), goodSexy_ok 443 (by decide), rfl⟩
  | 226, _, _ => exact ⟨13, 439, goodSexy_ok 13 (by decide), goodSexy_ok 439 (by decide), rfl⟩
  | 227, _, _ => exact ⟨5, 449, goodSexy_ok 5 (by decide), goodSexy_ok 449 (by decide), rfl⟩
  | 228, _, _ => exact ⟨7, 449, goodSexy_ok 7 (by decide), goodSexy_ok 449 (by decide), rfl⟩
  | 229, _, _ => exact ⟨19, 439, goodSexy_ok 19 (by decide), goodSexy_ok 439 (by decide), rfl⟩
  | 230, _, _ => exact ⟨11, 449, goodSexy_ok 11 (by decide), goodSexy_ok 449 (by decide), rfl⟩
  | 231, _, _ => exact ⟨5, 457, goodSexy_ok 5 (by decide), goodSexy_ok 457 (by decide), rfl⟩
  | 232, _, _ => exact ⟨7, 457, goodSexy_ok 7 (by decide), goodSexy_ok 457 (by decide), rfl⟩
  | 233, _, _ => exact ⟨5, 461, goodSexy_ok 5 (by decide), goodSexy_ok 461 (by decide), rfl⟩
  | 234, _, _ => exact ⟨5, 463, goodSexy_ok 5 (by decide), goodSexy_ok 463 (by decide), rfl⟩
  | 235, _, _ => exact ⟨7, 463, goodSexy_ok 7 (by decide), goodSexy_ok 463 (by decide), rfl⟩
  | 236, _, _ => exact ⟨5, 467, goodSexy_ok 5 (by decide), goodSexy_ok 467 (by decide), rfl⟩
  | 237, _, _ => exact ⟨7, 467, goodSexy_ok 7 (by decide), goodSexy_ok 467 (by decide), rfl⟩
  | 238, _, _ => exact ⟨13, 463, goodSexy_ok 13 (by decide), goodSexy_ok 463 (by decide), rfl⟩
  | 239, _, _ => exact ⟨11, 467, goodSexy_ok 11 (by decide), goodSexy_ok 467 (by decide), rfl⟩
  | 240, _, _ => exact ⟨13, 467, goodSexy_ok 13 (by decide), goodSexy_ok 467 (by decide), rfl⟩
  | 241, _, _ => exact ⟨19, 463, goodSexy_ok 19 (by decide), goodSexy_ok 463 (by decide), rfl⟩
  | 242, _, _ => exact ⟨17, 467, goodSexy_ok 17 (by decide), goodSexy_ok 467 (by decide), rfl⟩
  | 243, _, _ => exact ⟨19, 467, goodSexy_ok 19 (by decide), goodSexy_ok 467 (by decide), rfl⟩
  | 244, _, _ => exact ⟨31, 457, goodSexy_ok 31 (by decide), goodSexy_ok 457 (by decide), rfl⟩
  | 245, _, _ => exact ⟨23, 467, goodSexy_ok 23 (by decide), goodSexy_ok 467 (by decide), rfl⟩
  | 246, _, _ => exact ⟨29, 463, goodSexy_ok 29 (by decide), goodSexy_ok 463 (by decide), rfl⟩
  | 247, _, _ => exact ⟨31, 463, goodSexy_ok 31 (by decide), goodSexy_ok 463 (by decide), rfl⟩
  | 248, _, _ => exact ⟨29, 467, goodSexy_ok 29 (by decide), goodSexy_ok 467 (by decide), rfl⟩
  | 249, _, _ => exact ⟨31, 467, goodSexy_ok 31 (by decide), goodSexy_ok 467 (by decide), rfl⟩
  | 250, _, _ => exact ⟨37, 463, goodSexy_ok 37 (by decide), goodSexy_ok 463 (by decide), rfl⟩
  | 251, _, _ => exact ⟨41, 461, goodSexy_ok 41 (by decide), goodSexy_ok 461 (by decide), rfl⟩
  | 252, _, _ => exact ⟨37, 467, goodSexy_ok 37 (by decide), goodSexy_ok 467 (by decide), rfl⟩
  | 253, _, _ => exact ⟨43, 463, goodSexy_ok 43 (by decide), goodSexy_ok 463 (by decide), rfl⟩
  | 254, _, _ => exact ⟨5, 503, goodSexy_ok 5 (by decide), goodSexy_ok 503 (by decide), rfl⟩
  | 255, _, _ => exact ⟨7, 503, goodSexy_ok 7 (by decide), goodSexy_ok 503 (by decide), rfl⟩
  | 256, _, _ => exact ⟨73, 439, goodSexy_ok 73 (by decide), goodSexy_ok 439 (by decide), rfl⟩
  | 257, _, _ => exact ⟨5, 509, goodSexy_ok 5 (by decide), goodSexy_ok 509 (by decide), rfl⟩
  | 258, _, _ => exact ⟨7, 509, goodSexy_ok 7 (by decide), goodSexy_ok 509 (by decide), rfl⟩
  | 259, _, _ => exact ⟨61, 457, goodSexy_ok 61 (by decide), goodSexy_ok 457 (by decide), rfl⟩
  | 260, _, _ => exact ⟨11, 509, goodSexy_ok 11 (by decide), goodSexy_ok 509 (by decide), rfl⟩
  | 261, _, _ => exact ⟨13, 509, goodSexy_ok 13 (by decide), goodSexy_ok 509 (by decide), rfl⟩
  | 262, _, _ => exact ⟨61, 463, goodSexy_ok 61 (by decide), goodSexy_ok 463 (by decide), rfl⟩
  | 263, _, _ => exact ⟨17, 509, goodSexy_ok 17 (by decide), goodSexy_ok 509 (by decide), rfl⟩
  | 264, _, _ => exact ⟨19, 509, goodSexy_ok 19 (by decide), goodSexy_ok 509 (by decide), rfl⟩
  | 265, _, _ => exact ⟨67, 463, goodSexy_ok 67 (by decide), goodSexy_ok 463 (by decide), rfl⟩
  | 266, _, _ => exact ⟨23, 509, goodSexy_ok 23 (by decide), goodSexy_ok 509 (by decide), rfl⟩
  | 267, _, _ => exact ⟨31, 503, goodSexy_ok 31 (by decide), goodSexy_ok 503 (by decide), rfl⟩
  | 268, _, _ => exact ⟨73, 463, goodSexy_ok 73 (by decide), goodSexy_ok 463 (by decide), rfl⟩
  | 269, _, _ => exact ⟨29, 509, goodSexy_ok 29 (by decide), goodSexy_ok 509 (by decide), rfl⟩
  | 270, _, _ => exact ⟨31, 509, goodSexy_ok 31 (by decide), goodSexy_ok 509 (by decide), rfl⟩
  | 271, _, _ => exact ⟨79, 463, goodSexy_ok 79 (by decide), goodSexy_ok 463 (by decide), rfl⟩
  | 272, _, _ => exact ⟨41, 503, goodSexy_ok 41 (by decide), goodSexy_ok 503 (by decide), rfl⟩
  | 273, _, _ => exact ⟨5, 541, goodSexy_ok 5 (by decide), goodSexy_ok 541 (by decide), rfl⟩
  | 274, _, _ => exact ⟨7, 541, goodSexy_ok 7 (by decide), goodSexy_ok 541 (by decide), rfl⟩
  | 275, _, _ => exact ⟨41, 509, goodSexy_ok 41 (by decide), goodSexy_ok 509 (by decide), rfl⟩
  | 276, _, _ => exact ⟨5, 547, goodSexy_ok 5 (by decide), goodSexy_ok 547 (by decide), rfl⟩
  | 277, _, _ => exact ⟨7, 547, goodSexy_ok 7 (by decide), goodSexy_ok 547 (by decide), rfl⟩
  | 278, _, _ => exact ⟨47, 509, goodSexy_ok 47 (by decide), goodSexy_ok 509 (by decide), rfl⟩
  | 279, _, _ => exact ⟨11, 547, goodSexy_ok 11 (by decide), goodSexy_ok 547 (by decide), rfl⟩
  | 280, _, _ => exact ⟨13, 547, goodSexy_ok 13 (by decide), goodSexy_ok 547 (by decide), rfl⟩
  | 281, _, _ => exact ⟨5, 557, goodSexy_ok 5 (by decide), goodSexy_ok 557 (by decide), rfl⟩
  | 282, _, _ => exact ⟨7, 557, goodSexy_ok 7 (by decide), goodSexy_ok 557 (by decide), rfl⟩
  | 283, _, _ => exact ⟨19, 547, goodSexy_ok 19 (by decide), goodSexy_ok 547 (by decide), rfl⟩
  | 284, _, _ => exact ⟨5, 563, goodSexy_ok 5 (by decide), goodSexy_ok 563 (by decide), rfl⟩
  | 285, _, _ => exact ⟨7, 563, goodSexy_ok 7 (by decide), goodSexy_ok 563 (by decide), rfl⟩
  | 286, _, _ => exact ⟨31, 541, goodSexy_ok 31 (by decide), goodSexy_ok 541 (by decide), rfl⟩
  | 287, _, _ => exact ⟨5, 569, goodSexy_ok 5 (by decide), goodSexy_ok 569 (by decide), rfl⟩
  | 288, _, _ => exact ⟨5, 571, goodSexy_ok 5 (by decide), goodSexy_ok 571 (by decide), rfl⟩
  | 289, _, _ => exact ⟨7, 571, goodSexy_ok 7 (by decide), goodSexy_ok 571 (by decide), rfl⟩
  | 290, _, _ => exact ⟨11, 569, goodSexy_ok 11 (by decide), goodSexy_ok 569 (by decide), rfl⟩
  | 291, _, _ => exact ⟨5, 577, goodSexy_ok 5 (by decide), goodSexy_ok 577 (by decide), rfl⟩
  | 292, _, _ => exact ⟨7, 577, goodSexy_ok 7 (by decide), goodSexy_ok 577 (by decide), rfl⟩
  | 293, _, _ => exact ⟨17, 569, goodSexy_ok 17 (by decide), goodSexy_ok 569 (by decide), rfl⟩
  | 294, _, _ => exact ⟨11, 577, goodSexy_ok 11 (by decide), goodSexy_ok 577 (by decide), rfl⟩
  | 295, _, _ => exact ⟨13, 577, goodSexy_ok 13 (by decide), goodSexy_ok 577 (by decide), rfl⟩
  | 296, _, _ => exact ⟨5, 587, goodSexy_ok 5 (by decide), goodSexy_ok 587 (by decide), rfl⟩
  | 297, _, _ => exact ⟨7, 587, goodSexy_ok 7 (by decide), goodSexy_ok 587 (by decide), rfl⟩
  | 298, _, _ => exact ⟨19, 577, goodSexy_ok 19 (by decide), goodSexy_ok 577 (by decide), rfl⟩
  | 299, _, _ => exact ⟨5, 593, goodSexy_ok 5 (by decide), goodSexy_ok 593 (by decide), rfl⟩
  | 300, _, _ => exact ⟨7, 593, goodSexy_ok 7 (by decide), goodSexy_ok 593 (by decide), rfl⟩
  | _ + 301, h, _ => omega
