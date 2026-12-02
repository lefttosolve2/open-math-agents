import OMAReductions.R_oeis_a392479_R1
-- Step oeis-a392479.R1.H1: hypothesis H1 of reduction oeis-a392479.R1
-- Credit: @muhuuh

/-!
A finite check: every prime `r ≤ 500` is `p^3 - 2q` for explicit primes `p, q`; the other
values are not prime (all facts by `norm_num`).
-/

theorem OMA.solution : OMA.R_oeis_a392479_R1.H1 := by
  intro r hr hprime
  interval_cases r
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨5, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨13, 1093, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨5, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨7, 157, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨5, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨11, 647, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨7, 151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨5, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨37, 25303, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨31, 14869, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨13, 1069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨23, 6053, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨13, 1063, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨23, 6047, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨421, 37309189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨7, 127, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨11, 617, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨43, 39703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨5, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨61, 113437, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨23, 6029, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨19, 3373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨17, 2393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨13, 1033, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨7, 103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨113, 721379, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨7, 97, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨17, 2381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨11, 587, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨29, 12113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨37, 25243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨19, 3343, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨13, 1009, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨347, 20890871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨73, 194413, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨11, 569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨7, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨17, 2357, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨17, 2351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨113, 721337, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨97, 456223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨47, 51797, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨19, 3313, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨61, 113371, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨83, 285773, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨193, 3594403, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨7, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨13, 967, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨7, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨89, 352349, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨59, 102551, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨7, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨41, 34319, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨43, 39607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨29, 12041, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨37, 25171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨11, 509, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨7, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨113, 721283, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨7, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨37, 25153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨11, 491, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨19, 3253, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨13, 919, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨17, 2273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨11, 479, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨17, 2267, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨13, 907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨367, 24715237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨11, 467, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨19, 3229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨11, 461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨37, 25117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨419, 36779819, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨13, 883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨11, 449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨17, 2237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨13, 877, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨223, 5544559, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨47, 51683, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨67, 150151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨269, 9732323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨349, 21254041, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨13, 859, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨17, 2213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨13, 853, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨17, 2207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
