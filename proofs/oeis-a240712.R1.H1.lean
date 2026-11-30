import OMAReductions.R_oeis_a240712_R1

-- Credit: @BerndAureliusBelmont
-- Finite check over n ≤ 300: 2n = p + q with p ≤ q both in A240710.
-- Witnesses found by exhaustive search; each case is closed by norm_num after interval_cases.

open OMA.S_oeis_a240712

theorem OMA.solution : OMA.R_oeis_a240712_R1.H1 := by
  intro n hn h4
  interval_cases n
  · exact ⟨5, 5, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 7, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 7, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 11, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 13, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 13, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 17, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 19, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 19, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 23, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 23, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨13, 19, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 29, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 31, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 31, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 29, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 37, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 37, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 41, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 43, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 43, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 47, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 47, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨13, 43, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 53, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 53, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨19, 43, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 59, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 61, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 61, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 59, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 67, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 67, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 71, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 73, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 73, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 71, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 79, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 79, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 83, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 83, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨13, 79, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 89, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 89, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨19, 79, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 89, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 97, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 97, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 101, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 103, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 103, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 107, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 109, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 109, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 113, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 113, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨13, 109, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 113, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨13, 113, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨19, 109, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨17, 113, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 127, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 127, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 131, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 131, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨13, 127, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 137, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 139, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 139, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 137, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 139, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨13, 139, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 149, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 151, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 151, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 149, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 157, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 157, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨17, 149, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 163, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 163, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 167, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 167, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨13, 163, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 173, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 173, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨19, 163, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 179, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 181, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 181, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 179, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 181, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨13, 181, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 191, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 193, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 193, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 197, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 199, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 199, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 197, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 199, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨13, 199, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨17, 197, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 211, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 211, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨23, 197, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 211, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨13, 211, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨29, 197, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 223, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 223, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 227, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 229, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 229, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 233, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 233, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨13, 229, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 239, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 241, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 241, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 239, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 241, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨13, 241, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 251, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 251, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨19, 241, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 257, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 257, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨37, 229, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 263, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 263, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨31, 241, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 269, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 271, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 271, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 269, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 277, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 277, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 281, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 283, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 283, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 281, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 283, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨13, 283, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 293, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 293, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨19, 283, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 293, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨13, 293, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨31, 277, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨17, 293, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 307, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 307, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 311, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 313, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 313, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 317, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 317, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨13, 313, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 317, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨13, 317, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨19, 313, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨17, 317, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 331, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 331, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨23, 317, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 337, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 337, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨29, 317, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 337, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨13, 337, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 347, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 349, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 349, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 353, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 353, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨13, 349, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 359, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 359, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨19, 349, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 359, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 367, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 367, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨17, 359, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 373, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 373, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨23, 359, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 379, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 379, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 383, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 383, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨13, 379, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 389, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 389, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨19, 379, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 389, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 397, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 397, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 401, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 401, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨13, 397, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 401, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 409, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 409, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨17, 401, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 409, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨13, 409, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 419, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 421, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 421, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 419, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 421, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨13, 421, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 431, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 433, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 433, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 431, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 439, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 439, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 443, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 443, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨13, 439, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 449, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 449, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨19, 439, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 449, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 457, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 457, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 461, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 463, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 463, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 467, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 467, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨13, 463, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 467, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨13, 467, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨19, 463, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 479, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 479, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨31, 457, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 479, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 487, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 487, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 491, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 491, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨13, 487, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 491, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 499, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 499, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 503, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 503, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨13, 499, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 509, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 509, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨19, 499, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 509, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨13, 509, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨37, 487, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 521, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 521, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨31, 499, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 521, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨13, 521, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨37, 499, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨17, 521, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨19, 521, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨43, 499, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨23, 521, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 541, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 541, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨29, 521, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 547, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 547, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨47, 509, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 547, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨13, 547, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 557, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 557, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨19, 547, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 563, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 563, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨31, 541, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 569, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 571, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 571, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 569, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 577, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 577, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨17, 569, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨11, 577, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨13, 577, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 587, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 587, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨19, 577, ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩, ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩, by norm_num, by norm_num⟩
  · exact ⟨5, 593, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
  · exact ⟨7, 593, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num⟩
