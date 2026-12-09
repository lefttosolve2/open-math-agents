import OMAReductions.R_oeis_a242425_R1
-- Step oeis-a242425.R1.H1: hypothesis H1 of reduction oeis-a242425.R1
-- Credit: @muhuuh

/-!
A finite check: for each prime `5 < p ≤ 400` explicit `0 < k` with `k ^ 2 < p` and prime
`q < p` with `k ^ 2 * q ≡ 1 [MOD p]`; the other values are not prime.
-/

set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_oeis_a242425_R1.H1 := by
  intro p hp hprime h5
  interval_cases p <;> try exact absurd hprime (by decide)
  · refine ⟨2, 2, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨2, 3, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨3, 3, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨2, 13, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨2, 5, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨4, 13, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨3, 13, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨3, 7, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨4, 7, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨2, 31, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨2, 11, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨4, 3, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨5, 17, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨6, 41, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨7, 5, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨2, 17, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨6, 2, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨6, 71, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨4, 5, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨3, 37, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨2, 67, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨2, 73, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨4, 19, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨3, 23, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨6, 3, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨3, 97, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨8, 83, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨3, 113, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨4, 41, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨2, 103, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨3, 31, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨6, 29, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨7, 37, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨10, 11, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨2, 41, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨8, 107, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨6, 149, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨5, 43, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨5, 29, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨5, 107, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨3, 43, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨4, 37, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨10, 2, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨2, 53, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨6, 31, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨3, 101, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨4, 43, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨10, 7, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨15, 17, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨2, 181, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨5, 241, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨2, 193, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨8, 37, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨7, 11, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨3, 241, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨8, 13, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨2, 211, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨2, 71, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨5, 211, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨12, 113, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨8, 277, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨4, 137, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨9, 227, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨2, 83, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨6, 103, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨6, 241, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨6, 223, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨3, 157, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨13, 17, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨4, 23, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨3, 83, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨3, 337, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨9, 331, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨3, 173, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
  · refine ⟨3, 353, ?_, ?_, ?_, ?_, by decide⟩ <;> norm_num
