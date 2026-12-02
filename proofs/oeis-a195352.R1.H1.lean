import OMAReductions.R_oeis_a195352_R1
-- Step oeis-a195352.R1.H1: hypothesis H1 of reduction oeis-a195352.R1
-- Credit: @muhuuh

/-!
A finite check (Lemoine up to 400): every odd `5 < m ≤ 400` is `2p + q` for explicit primes
`p, q` (by `norm_num`); even values contradict the hypothesis.
-/

theorem OMA.solution : OMA.R_oeis_a195352_R1.H1 := by
  intro m hodd h5 hm
  interval_cases m
  · exact absurd hodd (by decide)
  · exact ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨7, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨7, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨7, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨19, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨7, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 97, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 97, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨7, 107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨11, 103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨7, 113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨11, 107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 127, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 127, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 131, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 131, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨13, 113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 137, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 137, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨7, 137, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 149, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 149, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 157, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 157, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨7, 151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 163, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 163, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 167, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 167, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨13, 149, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 173, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 173, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨7, 167, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 179, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 179, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨7, 179, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 191, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 193, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 193, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 197, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 199, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 199, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 197, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 199, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨7, 197, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨7, 199, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 211, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 211, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨11, 197, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 211, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨13, 197, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨7, 211, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 227, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 233, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 233, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨7, 227, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 239, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 241, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 241, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 239, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 241, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨7, 239, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨13, 233, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 257, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 257, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨7, 251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 263, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 263, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨7, 257, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 269, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 271, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 271, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 269, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 281, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 283, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 283, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 281, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 283, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨7, 281, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 293, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 293, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨19, 263, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 293, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨11, 283, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨7, 293, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨13, 283, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 307, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 307, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 311, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 313, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 313, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 317, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 317, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨7, 311, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 317, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨11, 307, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨7, 317, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨11, 311, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 331, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 331, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨11, 317, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 337, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 337, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨7, 331, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 337, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨19, 311, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 347, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 349, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 349, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 353, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 353, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨7, 347, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 359, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 359, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨7, 353, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 359, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 367, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 367, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨11, 353, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨7, 367, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 379, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 379, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 383, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 383, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨19, 353, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨7, 383, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
