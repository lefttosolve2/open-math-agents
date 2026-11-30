import OMAReductions.R_oeis_a175424_R1

/-!
# oeis-a175424.R1.H1: the value 4 occurs

a(33) = 4: the iteration runs 33 -> 3^3 = 27 -> 7^2 = 49 -> 9^4 = 6561 -> ((1^6)^5)^6 = 1.
-/

open OMA.S_oeis_a175424 in
theorem OMA.solution : OMA.R_oeis_a175424_R1.H1 := by
  have s1 : step 33 = 27 := by norm_num [step]
  have s2 : step 27 = 49 := by norm_num [step]
  have s3 : step 49 = 6561 := by norm_num [step]
  have s4 : step 6561 = 1 := by norm_num [step]
  have i0 : step^[0] 33 = 33 := rfl
  have i1 : step^[1] 33 = 27 := by rw [Function.iterate_succ_apply', i0, s1]
  have i2 : step^[2] 33 = 49 := by rw [Function.iterate_succ_apply', i1, s2]
  have i3 : step^[3] 33 = 6561 := by rw [Function.iterate_succ_apply', i2, s3]
  have i4 : step^[4] 33 = 1 := by rw [Function.iterate_succ_apply', i3, s4]
  have h : ∃ k : ℕ, step^[k] 33 < 10 := ⟨4, by rw [i4]; norm_num⟩
  refine ⟨33, ?_⟩
  unfold a
  rw [dif_pos h]
  have : Nat.find h = 4 := by
    rw [Nat.find_eq_iff]
    refine ⟨by rw [i4]; norm_num, ?_⟩
    intro m hm
    interval_cases m
    · rw [i0]; norm_num
    · rw [i1]; norm_num
    · rw [i2]; norm_num
    · rw [i3]; norm_num
  rw [this]; rfl
