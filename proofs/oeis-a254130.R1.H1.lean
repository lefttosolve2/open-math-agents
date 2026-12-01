import OMAReductions.R_oeis_a254130_R1

-- Step oeis-a254130.R1.H1: hypothesis H1 of reduction oeis-a254130.R1
-- Credit: @Heroic297
-- H1 := 16 ∈ {n : ℕ | ExclusionaryFactorial n}

private lemma digits10_eq (n : ℕ) (hn : 0 < n) :
    Nat.digits 10 n = (n % 10) :: Nat.digits 10 (n / 10) :=
  Nat.digits_def' (by norm_num) hn

theorem OMA.solution : OMA.R_oeis_a254130_R1.H1 := by
  show OMA.S_oeis_a254130.ExclusionaryFactorial 16
  unfold OMA.S_oeis_a254130.ExclusionaryFactorial
  have hd16 : Nat.digits 10 16 = [6, 1] := by
    rw [digits10_eq 16 (by norm_num), digits10_eq 1 (by norm_num)]
    norm_num
  have hf16 : Nat.factorial 16 = 20922789888000 := by
    norm_num [Nat.factorial]
  have hdf16 : Nat.digits 10 20922789888000 =
      [0, 0, 0, 8, 8, 8, 9, 8, 7, 2, 2, 9, 0, 2] := by
    repeat (rw [digits10_eq _ (by norm_num)]; norm_num)
  rw [hd16, hf16, hdf16]
  intro d hd
  simp at hd ⊢
  omega
