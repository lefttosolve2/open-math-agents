import OMAStatements.S_mo_342000
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_342000.main := by
  constructor
  · intro n h3 h100 hodd
    obtain ⟨k, hk⟩ := hodd
    have hc : n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 9 ∨ n = 11 ∨ n = 13 ∨ n = 15 ∨ n = 17 ∨ n = 19 ∨ n = 21 ∨ n = 23 ∨ n = 25 ∨ n = 27 ∨ n = 29 ∨ n = 31 ∨ n = 33 ∨ n = 35 ∨ n = 37 ∨ n = 39 ∨ n = 41 ∨ n = 43 ∨ n = 45 ∨ n = 47 ∨ n = 49 ∨ n = 51 ∨ n = 53 ∨ n = 55 ∨ n = 57 ∨ n = 59 ∨ n = 61 ∨ n = 63 ∨ n = 65 ∨ n = 67 ∨ n = 69 ∨ n = 71 ∨ n = 73 ∨ n = 75 ∨ n = 77 ∨ n = 79 ∨ n = 81 ∨ n = 83 ∨ n = 85 ∨ n = 87 ∨ n = 89 ∨ n = 91 ∨ n = 93 ∨ n = 95 ∨ n = 97 ∨ n = 99 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨2, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, 16, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨2, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, 20, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, 20, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, 24, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, 26, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨2, 27, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, 26, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨4, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨2, 33, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, 36, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨2, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, 40, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, 40, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨4, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨2, 45, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨2, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, 46, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨4, 49, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, 54, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, 56, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨2, 57, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, 58, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, 58, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, 62, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, 66, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨2, 67, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨6, 65, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, 70, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, 74, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, 72, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨4, 75, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, 76, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨4, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, 84, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨2, 85, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨2, 87, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, 90, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨4, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, 94, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨2, 95, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨2, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro a h0 h50
    have hc : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨ a = 16 ∨ a = 17 ∨ a = 18 ∨ a = 19 ∨ a = 20 ∨ a = 21 ∨ a = 22 ∨ a = 23 ∨ a = 24 ∨ a = 25 ∨ a = 26 ∨ a = 27 ∨ a = 28 ∨ a = 29 ∨ a = 30 ∨ a = 31 ∨ a = 32 ∨ a = 33 ∨ a = 34 ∨ a = 35 ∨ a = 36 ∨ a = 37 ∨ a = 38 ∨ a = 39 ∨ a = 40 ∨ a = 41 ∨ a = 42 ∨ a = 43 ∨ a = 44 ∨ a = 45 ∨ a = 46 ∨ a = 47 ∨ a = 48 ∨ a = 49 ∨ a = 50 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact ⟨6, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num⟩
    · exact ⟨11, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨10, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num⟩
    · exact ⟨9, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num⟩
