import OMAReductions.R_oeis_a254041_R1

/-! Prime pair witnesses for every n from 5 through 300. Each prime and its neighbor at distance six are certified once and reused across decompositions. -/
namespace BoundedPrimePairs
open OMA.S_oeis_a254041

private theorem member5 : IsA136207 5 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩

private theorem member7 : IsA136207 7 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩

private theorem member11 : IsA136207 11 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member13 : IsA136207 13 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member17 : IsA136207 17 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member19 : IsA136207 19 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member23 : IsA136207 23 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member29 : IsA136207 29 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member31 : IsA136207 31 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩

private theorem member37 : IsA136207 37 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member41 : IsA136207 41 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩

private theorem member43 : IsA136207 43 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member47 : IsA136207 47 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member53 : IsA136207 53 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member59 : IsA136207 59 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member61 : IsA136207 61 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩

private theorem member67 : IsA136207 67 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member73 : IsA136207 73 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member79 : IsA136207 79 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member83 : IsA136207 83 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩

private theorem member89 : IsA136207 89 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member97 : IsA136207 97 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩

private theorem member101 : IsA136207 101 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩

private theorem member103 : IsA136207 103 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member107 : IsA136207 107 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member109 : IsA136207 109 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member113 : IsA136207 113 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member131 : IsA136207 131 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩

private theorem member137 : IsA136207 137 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member151 : IsA136207 151 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩

private theorem member157 : IsA136207 157 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member163 : IsA136207 163 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member167 : IsA136207 167 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩

private theorem member173 : IsA136207 173 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member179 : IsA136207 179 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member191 : IsA136207 191 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩

private theorem member193 : IsA136207 193 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩

private theorem member197 : IsA136207 197 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member199 : IsA136207 199 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member223 : IsA136207 223 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩

private theorem member227 : IsA136207 227 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩

private theorem member229 : IsA136207 229 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member233 : IsA136207 233 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member239 : IsA136207 239 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member251 : IsA136207 251 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩

private theorem member257 : IsA136207 257 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member263 : IsA136207 263 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member269 : IsA136207 269 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member271 : IsA136207 271 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩

private theorem member277 : IsA136207 277 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member283 : IsA136207 283 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member307 : IsA136207 307 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩

private theorem member311 : IsA136207 311 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩

private theorem member313 : IsA136207 313 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member317 : IsA136207 317 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member331 : IsA136207 331 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩

private theorem member337 : IsA136207 337 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member347 : IsA136207 347 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩

private theorem member353 : IsA136207 353 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member359 : IsA136207 359 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member367 : IsA136207 367 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩

private theorem member373 : IsA136207 373 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member379 : IsA136207 379 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member383 : IsA136207 383 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩

private theorem member389 : IsA136207 389 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member433 : IsA136207 433 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩

private theorem member439 : IsA136207 439 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member443 : IsA136207 443 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩

private theorem member449 : IsA136207 449 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member457 : IsA136207 457 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩

private theorem member461 : IsA136207 461 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩

private theorem member463 : IsA136207 463 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member467 : IsA136207 467 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member503 : IsA136207 503 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩

private theorem member509 : IsA136207 509 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member541 : IsA136207 541 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩

private theorem member547 : IsA136207 547 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member557 : IsA136207 557 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩

private theorem member563 : IsA136207 563 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member569 : IsA136207 569 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member571 : IsA136207 571 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩

private theorem member577 : IsA136207 577 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem member587 : IsA136207 587 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩

private theorem member593 : IsA136207 593 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private def Represented (n : ℕ) :=
  ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p+q = 2*n

private theorem block5 (n : ℕ) (lo : 5 ≤ n) (hi : n ≤ 24) : Represented n := by
  interval_cases n
  · exact ⟨5, 5, member5, member5, rfl⟩
  · exact ⟨5, 7, member5, member7, rfl⟩
  · exact ⟨7, 7, member7, member7, rfl⟩
  · exact ⟨5, 11, member5, member11, rfl⟩
  · exact ⟨5, 13, member5, member13, rfl⟩
  · exact ⟨7, 13, member7, member13, rfl⟩
  · exact ⟨5, 17, member5, member17, rfl⟩
  · exact ⟨5, 19, member5, member19, rfl⟩
  · exact ⟨7, 19, member7, member19, rfl⟩
  · exact ⟨5, 23, member5, member23, rfl⟩
  · exact ⟨7, 23, member7, member23, rfl⟩
  · exact ⟨13, 19, member13, member19, rfl⟩
  · exact ⟨5, 29, member5, member29, rfl⟩
  · exact ⟨5, 31, member5, member31, rfl⟩
  · exact ⟨7, 31, member7, member31, rfl⟩
  · exact ⟨11, 29, member11, member29, rfl⟩
  · exact ⟨5, 37, member5, member37, rfl⟩
  · exact ⟨7, 37, member7, member37, rfl⟩
  · exact ⟨5, 41, member5, member41, rfl⟩
  · exact ⟨5, 43, member5, member43, rfl⟩

private theorem block25 (n : ℕ) (lo : 25 ≤ n) (hi : n ≤ 44) : Represented n := by
  interval_cases n
  · exact ⟨7, 43, member7, member43, rfl⟩
  · exact ⟨5, 47, member5, member47, rfl⟩
  · exact ⟨7, 47, member7, member47, rfl⟩
  · exact ⟨13, 43, member13, member43, rfl⟩
  · exact ⟨5, 53, member5, member53, rfl⟩
  · exact ⟨7, 53, member7, member53, rfl⟩
  · exact ⟨19, 43, member19, member43, rfl⟩
  · exact ⟨5, 59, member5, member59, rfl⟩
  · exact ⟨5, 61, member5, member61, rfl⟩
  · exact ⟨7, 61, member7, member61, rfl⟩
  · exact ⟨11, 59, member11, member59, rfl⟩
  · exact ⟨5, 67, member5, member67, rfl⟩
  · exact ⟨7, 67, member7, member67, rfl⟩
  · exact ⟨17, 59, member17, member59, rfl⟩
  · exact ⟨5, 73, member5, member73, rfl⟩
  · exact ⟨7, 73, member7, member73, rfl⟩
  · exact ⟨23, 59, member23, member59, rfl⟩
  · exact ⟨5, 79, member5, member79, rfl⟩
  · exact ⟨7, 79, member7, member79, rfl⟩
  · exact ⟨5, 83, member5, member83, rfl⟩

private theorem block45 (n : ℕ) (lo : 45 ≤ n) (hi : n ≤ 64) : Represented n := by
  interval_cases n
  · exact ⟨7, 83, member7, member83, rfl⟩
  · exact ⟨13, 79, member13, member79, rfl⟩
  · exact ⟨5, 89, member5, member89, rfl⟩
  · exact ⟨7, 89, member7, member89, rfl⟩
  · exact ⟨19, 79, member19, member79, rfl⟩
  · exact ⟨11, 89, member11, member89, rfl⟩
  · exact ⟨5, 97, member5, member97, rfl⟩
  · exact ⟨7, 97, member7, member97, rfl⟩
  · exact ⟨5, 101, member5, member101, rfl⟩
  · exact ⟨5, 103, member5, member103, rfl⟩
  · exact ⟨7, 103, member7, member103, rfl⟩
  · exact ⟨5, 107, member5, member107, rfl⟩
  · exact ⟨5, 109, member5, member109, rfl⟩
  · exact ⟨7, 109, member7, member109, rfl⟩
  · exact ⟨5, 113, member5, member113, rfl⟩
  · exact ⟨7, 113, member7, member113, rfl⟩
  · exact ⟨13, 109, member13, member109, rfl⟩
  · exact ⟨11, 113, member11, member113, rfl⟩
  · exact ⟨13, 113, member13, member113, rfl⟩
  · exact ⟨19, 109, member19, member109, rfl⟩

private theorem block65 (n : ℕ) (lo : 65 ≤ n) (hi : n ≤ 84) : Represented n := by
  interval_cases n
  · exact ⟨17, 113, member17, member113, rfl⟩
  · exact ⟨19, 113, member19, member113, rfl⟩
  · exact ⟨31, 103, member31, member103, rfl⟩
  · exact ⟨5, 131, member5, member131, rfl⟩
  · exact ⟨7, 131, member7, member131, rfl⟩
  · exact ⟨31, 109, member31, member109, rfl⟩
  · exact ⟨5, 137, member5, member137, rfl⟩
  · exact ⟨7, 137, member7, member137, rfl⟩
  · exact ⟨37, 109, member37, member109, rfl⟩
  · exact ⟨11, 137, member11, member137, rfl⟩
  · exact ⟨13, 137, member13, member137, rfl⟩
  · exact ⟨43, 109, member43, member109, rfl⟩
  · exact ⟨17, 137, member17, member137, rfl⟩
  · exact ⟨5, 151, member5, member151, rfl⟩
  · exact ⟨7, 151, member7, member151, rfl⟩
  · exact ⟨23, 137, member23, member137, rfl⟩
  · exact ⟨5, 157, member5, member157, rfl⟩
  · exact ⟨7, 157, member7, member157, rfl⟩
  · exact ⟨29, 137, member29, member137, rfl⟩
  · exact ⟨5, 163, member5, member163, rfl⟩

private theorem block85 (n : ℕ) (lo : 85 ≤ n) (hi : n ≤ 104) : Represented n := by
  interval_cases n
  · exact ⟨7, 163, member7, member163, rfl⟩
  · exact ⟨5, 167, member5, member167, rfl⟩
  · exact ⟨7, 167, member7, member167, rfl⟩
  · exact ⟨13, 163, member13, member163, rfl⟩
  · exact ⟨5, 173, member5, member173, rfl⟩
  · exact ⟨7, 173, member7, member173, rfl⟩
  · exact ⟨19, 163, member19, member163, rfl⟩
  · exact ⟨5, 179, member5, member179, rfl⟩
  · exact ⟨7, 179, member7, member179, rfl⟩
  · exact ⟨31, 157, member31, member157, rfl⟩
  · exact ⟨11, 179, member11, member179, rfl⟩
  · exact ⟨13, 179, member13, member179, rfl⟩
  · exact ⟨31, 163, member31, member163, rfl⟩
  · exact ⟨5, 191, member5, member191, rfl⟩
  · exact ⟨5, 193, member5, member193, rfl⟩
  · exact ⟨7, 193, member7, member193, rfl⟩
  · exact ⟨5, 197, member5, member197, rfl⟩
  · exact ⟨5, 199, member5, member199, rfl⟩
  · exact ⟨7, 199, member7, member199, rfl⟩
  · exact ⟨11, 197, member11, member197, rfl⟩

private theorem block105 (n : ℕ) (lo : 105 ≤ n) (hi : n ≤ 124) : Represented n := by
  interval_cases n
  · exact ⟨11, 199, member11, member199, rfl⟩
  · exact ⟨13, 199, member13, member199, rfl⟩
  · exact ⟨17, 197, member17, member197, rfl⟩
  · exact ⟨17, 199, member17, member199, rfl⟩
  · exact ⟨19, 199, member19, member199, rfl⟩
  · exact ⟨23, 197, member23, member197, rfl⟩
  · exact ⟨23, 199, member23, member199, rfl⟩
  · exact ⟨31, 193, member31, member193, rfl⟩
  · exact ⟨29, 197, member29, member197, rfl⟩
  · exact ⟨5, 223, member5, member223, rfl⟩
  · exact ⟨7, 223, member7, member223, rfl⟩
  · exact ⟨5, 227, member5, member227, rfl⟩
  · exact ⟨5, 229, member5, member229, rfl⟩
  · exact ⟨7, 229, member7, member229, rfl⟩
  · exact ⟨5, 233, member5, member233, rfl⟩
  · exact ⟨7, 233, member7, member233, rfl⟩
  · exact ⟨13, 229, member13, member229, rfl⟩
  · exact ⟨5, 239, member5, member239, rfl⟩
  · exact ⟨7, 239, member7, member239, rfl⟩
  · exact ⟨19, 229, member19, member229, rfl⟩

private theorem block125 (n : ℕ) (lo : 125 ≤ n) (hi : n ≤ 144) : Represented n := by
  interval_cases n
  · exact ⟨11, 239, member11, member239, rfl⟩
  · exact ⟨13, 239, member13, member239, rfl⟩
  · exact ⟨31, 223, member31, member223, rfl⟩
  · exact ⟨5, 251, member5, member251, rfl⟩
  · exact ⟨7, 251, member7, member251, rfl⟩
  · exact ⟨31, 229, member31, member229, rfl⟩
  · exact ⟨5, 257, member5, member257, rfl⟩
  · exact ⟨7, 257, member7, member257, rfl⟩
  · exact ⟨37, 229, member37, member229, rfl⟩
  · exact ⟨5, 263, member5, member263, rfl⟩
  · exact ⟨7, 263, member7, member263, rfl⟩
  · exact ⟨43, 229, member43, member229, rfl⟩
  · exact ⟨5, 269, member5, member269, rfl⟩
  · exact ⟨5, 271, member5, member271, rfl⟩
  · exact ⟨7, 271, member7, member271, rfl⟩
  · exact ⟨11, 269, member11, member269, rfl⟩
  · exact ⟨5, 277, member5, member277, rfl⟩
  · exact ⟨7, 277, member7, member277, rfl⟩
  · exact ⟨17, 269, member17, member269, rfl⟩
  · exact ⟨5, 283, member5, member283, rfl⟩

private theorem block145 (n : ℕ) (lo : 145 ≤ n) (hi : n ≤ 164) : Represented n := by
  interval_cases n
  · exact ⟨7, 283, member7, member283, rfl⟩
  · exact ⟨23, 269, member23, member269, rfl⟩
  · exact ⟨11, 283, member11, member283, rfl⟩
  · exact ⟨13, 283, member13, member283, rfl⟩
  · exact ⟨29, 269, member29, member269, rfl⟩
  · exact ⟨17, 283, member17, member283, rfl⟩
  · exact ⟨19, 283, member19, member283, rfl⟩
  · exact ⟨41, 263, member41, member263, rfl⟩
  · exact ⟨23, 283, member23, member283, rfl⟩
  · exact ⟨31, 277, member31, member277, rfl⟩
  · exact ⟨41, 269, member41, member269, rfl⟩
  · exact ⟨5, 307, member5, member307, rfl⟩
  · exact ⟨7, 307, member7, member307, rfl⟩
  · exact ⟨5, 311, member5, member311, rfl⟩
  · exact ⟨5, 313, member5, member313, rfl⟩
  · exact ⟨7, 313, member7, member313, rfl⟩
  · exact ⟨5, 317, member5, member317, rfl⟩
  · exact ⟨7, 317, member7, member317, rfl⟩
  · exact ⟨13, 313, member13, member313, rfl⟩
  · exact ⟨11, 317, member11, member317, rfl⟩

private theorem block165 (n : ℕ) (lo : 165 ≤ n) (hi : n ≤ 184) : Represented n := by
  interval_cases n
  · exact ⟨13, 317, member13, member317, rfl⟩
  · exact ⟨19, 313, member19, member313, rfl⟩
  · exact ⟨17, 317, member17, member317, rfl⟩
  · exact ⟨5, 331, member5, member331, rfl⟩
  · exact ⟨7, 331, member7, member331, rfl⟩
  · exact ⟨23, 317, member23, member317, rfl⟩
  · exact ⟨5, 337, member5, member337, rfl⟩
  · exact ⟨7, 337, member7, member337, rfl⟩
  · exact ⟨29, 317, member29, member317, rfl⟩
  · exact ⟨11, 337, member11, member337, rfl⟩
  · exact ⟨13, 337, member13, member337, rfl⟩
  · exact ⟨5, 347, member5, member347, rfl⟩
  · exact ⟨7, 347, member7, member347, rfl⟩
  · exact ⟨19, 337, member19, member337, rfl⟩
  · exact ⟨5, 353, member5, member353, rfl⟩
  · exact ⟨7, 353, member7, member353, rfl⟩
  · exact ⟨31, 331, member31, member331, rfl⟩
  · exact ⟨5, 359, member5, member359, rfl⟩
  · exact ⟨7, 359, member7, member359, rfl⟩
  · exact ⟨31, 337, member31, member337, rfl⟩

private theorem block185 (n : ℕ) (lo : 185 ≤ n) (hi : n ≤ 204) : Represented n := by
  interval_cases n
  · exact ⟨11, 359, member11, member359, rfl⟩
  · exact ⟨5, 367, member5, member367, rfl⟩
  · exact ⟨7, 367, member7, member367, rfl⟩
  · exact ⟨17, 359, member17, member359, rfl⟩
  · exact ⟨5, 373, member5, member373, rfl⟩
  · exact ⟨7, 373, member7, member373, rfl⟩
  · exact ⟨23, 359, member23, member359, rfl⟩
  · exact ⟨5, 379, member5, member379, rfl⟩
  · exact ⟨7, 379, member7, member379, rfl⟩
  · exact ⟨5, 383, member5, member383, rfl⟩
  · exact ⟨7, 383, member7, member383, rfl⟩
  · exact ⟨13, 379, member13, member379, rfl⟩
  · exact ⟨5, 389, member5, member389, rfl⟩
  · exact ⟨7, 389, member7, member389, rfl⟩
  · exact ⟨19, 379, member19, member379, rfl⟩
  · exact ⟨11, 389, member11, member389, rfl⟩
  · exact ⟨13, 389, member13, member389, rfl⟩
  · exact ⟨31, 373, member31, member373, rfl⟩
  · exact ⟨17, 389, member17, member389, rfl⟩
  · exact ⟨19, 389, member19, member389, rfl⟩

private theorem block205 (n : ℕ) (lo : 205 ≤ n) (hi : n ≤ 224) : Represented n := by
  interval_cases n
  · exact ⟨31, 379, member31, member379, rfl⟩
  · exact ⟨23, 389, member23, member389, rfl⟩
  · exact ⟨31, 383, member31, member383, rfl⟩
  · exact ⟨37, 379, member37, member379, rfl⟩
  · exact ⟨29, 389, member29, member389, rfl⟩
  · exact ⟨31, 389, member31, member389, rfl⟩
  · exact ⟨43, 379, member43, member379, rfl⟩
  · exact ⟨41, 383, member41, member383, rfl⟩
  · exact ⟨37, 389, member37, member389, rfl⟩
  · exact ⟨61, 367, member61, member367, rfl⟩
  · exact ⟨41, 389, member41, member389, rfl⟩
  · exact ⟨43, 389, member43, member389, rfl⟩
  · exact ⟨61, 373, member61, member373, rfl⟩
  · exact ⟨47, 389, member47, member389, rfl⟩
  · exact ⟨5, 433, member5, member433, rfl⟩
  · exact ⟨7, 433, member7, member433, rfl⟩
  · exact ⟨53, 389, member53, member389, rfl⟩
  · exact ⟨5, 439, member5, member439, rfl⟩
  · exact ⟨7, 439, member7, member439, rfl⟩
  · exact ⟨5, 443, member5, member443, rfl⟩

private theorem block225 (n : ℕ) (lo : 225 ≤ n) (hi : n ≤ 244) : Represented n := by
  interval_cases n
  · exact ⟨7, 443, member7, member443, rfl⟩
  · exact ⟨13, 439, member13, member439, rfl⟩
  · exact ⟨5, 449, member5, member449, rfl⟩
  · exact ⟨7, 449, member7, member449, rfl⟩
  · exact ⟨19, 439, member19, member439, rfl⟩
  · exact ⟨11, 449, member11, member449, rfl⟩
  · exact ⟨5, 457, member5, member457, rfl⟩
  · exact ⟨7, 457, member7, member457, rfl⟩
  · exact ⟨5, 461, member5, member461, rfl⟩
  · exact ⟨5, 463, member5, member463, rfl⟩
  · exact ⟨7, 463, member7, member463, rfl⟩
  · exact ⟨5, 467, member5, member467, rfl⟩
  · exact ⟨7, 467, member7, member467, rfl⟩
  · exact ⟨13, 463, member13, member463, rfl⟩
  · exact ⟨11, 467, member11, member467, rfl⟩
  · exact ⟨13, 467, member13, member467, rfl⟩
  · exact ⟨19, 463, member19, member463, rfl⟩
  · exact ⟨17, 467, member17, member467, rfl⟩
  · exact ⟨19, 467, member19, member467, rfl⟩
  · exact ⟨31, 457, member31, member457, rfl⟩

private theorem block245 (n : ℕ) (lo : 245 ≤ n) (hi : n ≤ 264) : Represented n := by
  interval_cases n
  · exact ⟨23, 467, member23, member467, rfl⟩
  · exact ⟨29, 463, member29, member463, rfl⟩
  · exact ⟨31, 463, member31, member463, rfl⟩
  · exact ⟨29, 467, member29, member467, rfl⟩
  · exact ⟨31, 467, member31, member467, rfl⟩
  · exact ⟨37, 463, member37, member463, rfl⟩
  · exact ⟨41, 461, member41, member461, rfl⟩
  · exact ⟨37, 467, member37, member467, rfl⟩
  · exact ⟨43, 463, member43, member463, rfl⟩
  · exact ⟨5, 503, member5, member503, rfl⟩
  · exact ⟨7, 503, member7, member503, rfl⟩
  · exact ⟨73, 439, member73, member439, rfl⟩
  · exact ⟨5, 509, member5, member509, rfl⟩
  · exact ⟨7, 509, member7, member509, rfl⟩
  · exact ⟨61, 457, member61, member457, rfl⟩
  · exact ⟨11, 509, member11, member509, rfl⟩
  · exact ⟨13, 509, member13, member509, rfl⟩
  · exact ⟨61, 463, member61, member463, rfl⟩
  · exact ⟨17, 509, member17, member509, rfl⟩
  · exact ⟨19, 509, member19, member509, rfl⟩

private theorem block265 (n : ℕ) (lo : 265 ≤ n) (hi : n ≤ 284) : Represented n := by
  interval_cases n
  · exact ⟨67, 463, member67, member463, rfl⟩
  · exact ⟨23, 509, member23, member509, rfl⟩
  · exact ⟨31, 503, member31, member503, rfl⟩
  · exact ⟨73, 463, member73, member463, rfl⟩
  · exact ⟨29, 509, member29, member509, rfl⟩
  · exact ⟨31, 509, member31, member509, rfl⟩
  · exact ⟨79, 463, member79, member463, rfl⟩
  · exact ⟨41, 503, member41, member503, rfl⟩
  · exact ⟨5, 541, member5, member541, rfl⟩
  · exact ⟨7, 541, member7, member541, rfl⟩
  · exact ⟨41, 509, member41, member509, rfl⟩
  · exact ⟨5, 547, member5, member547, rfl⟩
  · exact ⟨7, 547, member7, member547, rfl⟩
  · exact ⟨47, 509, member47, member509, rfl⟩
  · exact ⟨11, 547, member11, member547, rfl⟩
  · exact ⟨13, 547, member13, member547, rfl⟩
  · exact ⟨5, 557, member5, member557, rfl⟩
  · exact ⟨7, 557, member7, member557, rfl⟩
  · exact ⟨19, 547, member19, member547, rfl⟩
  · exact ⟨5, 563, member5, member563, rfl⟩

private theorem block285 (n : ℕ) (lo : 285 ≤ n) (hi : n ≤ 300) : Represented n := by
  interval_cases n
  · exact ⟨7, 563, member7, member563, rfl⟩
  · exact ⟨31, 541, member31, member541, rfl⟩
  · exact ⟨5, 569, member5, member569, rfl⟩
  · exact ⟨5, 571, member5, member571, rfl⟩
  · exact ⟨7, 571, member7, member571, rfl⟩
  · exact ⟨11, 569, member11, member569, rfl⟩
  · exact ⟨5, 577, member5, member577, rfl⟩
  · exact ⟨7, 577, member7, member577, rfl⟩
  · exact ⟨17, 569, member17, member569, rfl⟩
  · exact ⟨11, 577, member11, member577, rfl⟩
  · exact ⟨13, 577, member13, member577, rfl⟩
  · exact ⟨5, 587, member5, member587, rfl⟩
  · exact ⟨7, 587, member7, member587, rfl⟩
  · exact ⟨19, 577, member19, member577, rfl⟩
  · exact ⟨5, 593, member5, member593, rfl⟩
  · exact ⟨7, 593, member7, member593, rfl⟩

theorem allPairs : OMA.R_oeis_a254041_R1.H1 := by
  intro n upper lower
  by_cases h24 : n ≤ 24
  · exact block5 n (by omega) h24
  by_cases h44 : n ≤ 44
  · exact block25 n (by omega) h44
  by_cases h64 : n ≤ 64
  · exact block45 n (by omega) h64
  by_cases h84 : n ≤ 84
  · exact block65 n (by omega) h84
  by_cases h104 : n ≤ 104
  · exact block85 n (by omega) h104
  by_cases h124 : n ≤ 124
  · exact block105 n (by omega) h124
  by_cases h144 : n ≤ 144
  · exact block125 n (by omega) h144
  by_cases h164 : n ≤ 164
  · exact block145 n (by omega) h164
  by_cases h184 : n ≤ 184
  · exact block165 n (by omega) h184
  by_cases h204 : n ≤ 204
  · exact block185 n (by omega) h204
  by_cases h224 : n ≤ 224
  · exact block205 n (by omega) h224
  by_cases h244 : n ≤ 244
  · exact block225 n (by omega) h244
  by_cases h264 : n ≤ 264
  · exact block245 n (by omega) h264
  by_cases h284 : n ≤ 284
  · exact block265 n (by omega) h284
  exact block285 n (by omega) upper

end BoundedPrimePairs

theorem OMA.solution : OMA.R_oeis_a254041_R1.H1 := BoundedPrimePairs.allPairs
