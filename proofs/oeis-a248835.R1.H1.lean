import OMAReductions.R_oeis_a248835_R1

open OMA.S_oeis_a248835

lemma lower_A033677_a248835 (n L : ℕ) (hn : 0 < n)
    (hmin : ∀ d ∈ n.divisors, n ≤ d ^ 2 → L ≤ d) :
    L ≤ A033677 n := by
  unfold A033677
  have hne : {d : ℕ | d ∣ n ∧ n ≤ d ^ 2}.Nonempty := by
    refine ⟨n, dvd_rfl, ?_⟩
    simpa [pow_two] using Nat.le_mul_self n
  have hm := Nat.sInf_mem hne
  have hdvd : sInf {d : ℕ | d ∣ n ∧ n ≤ d ^ 2} ∈ n.divisors := by
    exact Nat.mem_divisors.mpr ⟨hm.1, hn.ne'⟩
  exact hmin _ hdvd hm.2

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a248835_R1.H1 := by
  unfold OMA.R_oeis_a248835_R1.H1
  intro n hn hnle
  interval_cases n
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    have hL : 2 ≤ A033677 2 := by
      apply lower_A033677_a248835 2 2 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨5, by norm_num, by norm_num, ?_⟩
    have hL : 3 ≤ A033677 3 := by
      apply lower_A033677_a248835 3 3 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨5, by norm_num, by norm_num, ?_⟩
    have hL : 2 ≤ A033677 4 := by
      apply lower_A033677_a248835 4 2 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨7, by norm_num, by norm_num, ?_⟩
    have hL : 5 ≤ A033677 5 := by
      apply lower_A033677_a248835 5 5 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨7, by norm_num, by norm_num, ?_⟩
    have hL : 3 ≤ A033677 6 := by
      apply lower_A033677_a248835 6 3 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨11, by norm_num, by norm_num, ?_⟩
    have hL : 7 ≤ A033677 7 := by
      apply lower_A033677_a248835 7 7 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨11, by norm_num, by norm_num, ?_⟩
    have hL : 4 ≤ A033677 8 := by
      apply lower_A033677_a248835 8 4 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨11, by norm_num, by norm_num, ?_⟩
    have hL : 3 ≤ A033677 9 := by
      apply lower_A033677_a248835 9 3 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨11, by norm_num, by norm_num, ?_⟩
    have hL : 5 ≤ A033677 10 := by
      apply lower_A033677_a248835 10 5 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨13, by norm_num, by norm_num, ?_⟩
    have hL : 11 ≤ A033677 11 := by
      apply lower_A033677_a248835 11 11 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨13, by norm_num, by norm_num, ?_⟩
    have hL : 4 ≤ A033677 12 := by
      apply lower_A033677_a248835 12 4 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨17, by norm_num, by norm_num, ?_⟩
    have hL : 13 ≤ A033677 13 := by
      apply lower_A033677_a248835 13 13 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨17, by norm_num, by norm_num, ?_⟩
    have hL : 7 ≤ A033677 14 := by
      apply lower_A033677_a248835 14 7 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨17, by norm_num, by norm_num, ?_⟩
    have hL : 5 ≤ A033677 15 := by
      apply lower_A033677_a248835 15 5 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨17, by norm_num, by norm_num, ?_⟩
    have hL : 4 ≤ A033677 16 := by
      apply lower_A033677_a248835 16 4 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨19, by norm_num, by norm_num, ?_⟩
    have hL : 17 ≤ A033677 17 := by
      apply lower_A033677_a248835 17 17 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨19, by norm_num, by norm_num, ?_⟩
    have hL : 6 ≤ A033677 18 := by
      apply lower_A033677_a248835 18 6 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨23, by norm_num, by norm_num, ?_⟩
    have hL : 19 ≤ A033677 19 := by
      apply lower_A033677_a248835 19 19 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨23, by norm_num, by norm_num, ?_⟩
    have hL : 5 ≤ A033677 20 := by
      apply lower_A033677_a248835 20 5 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨23, by norm_num, by norm_num, ?_⟩
    have hL : 7 ≤ A033677 21 := by
      apply lower_A033677_a248835 21 7 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨23, by norm_num, by norm_num, ?_⟩
    have hL : 11 ≤ A033677 22 := by
      apply lower_A033677_a248835 22 11 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨29, by norm_num, by norm_num, ?_⟩
    have hL : 23 ≤ A033677 23 := by
      apply lower_A033677_a248835 23 23 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨29, by norm_num, by norm_num, ?_⟩
    have hL : 6 ≤ A033677 24 := by
      apply lower_A033677_a248835 24 6 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨29, by norm_num, by norm_num, ?_⟩
    have hL : 5 ≤ A033677 25 := by
      apply lower_A033677_a248835 25 5 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨29, by norm_num, by norm_num, ?_⟩
    have hL : 13 ≤ A033677 26 := by
      apply lower_A033677_a248835 26 13 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨29, by norm_num, by norm_num, ?_⟩
    have hL : 9 ≤ A033677 27 := by
      apply lower_A033677_a248835 27 9 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨29, by norm_num, by norm_num, ?_⟩
    have hL : 7 ≤ A033677 28 := by
      apply lower_A033677_a248835 28 7 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨31, by norm_num, by norm_num, ?_⟩
    have hL : 29 ≤ A033677 29 := by
      apply lower_A033677_a248835 29 29 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨31, by norm_num, by norm_num, ?_⟩
    have hL : 6 ≤ A033677 30 := by
      apply lower_A033677_a248835 30 6 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨37, by norm_num, by norm_num, ?_⟩
    have hL : 31 ≤ A033677 31 := by
      apply lower_A033677_a248835 31 31 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨37, by norm_num, by norm_num, ?_⟩
    have hL : 8 ≤ A033677 32 := by
      apply lower_A033677_a248835 32 8 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨37, by norm_num, by norm_num, ?_⟩
    have hL : 11 ≤ A033677 33 := by
      apply lower_A033677_a248835 33 11 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨37, by norm_num, by norm_num, ?_⟩
    have hL : 17 ≤ A033677 34 := by
      apply lower_A033677_a248835 34 17 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨37, by norm_num, by norm_num, ?_⟩
    have hL : 7 ≤ A033677 35 := by
      apply lower_A033677_a248835 35 7 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨37, by norm_num, by norm_num, ?_⟩
    have hL : 6 ≤ A033677 36 := by
      apply lower_A033677_a248835 36 6 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨41, by norm_num, by norm_num, ?_⟩
    have hL : 37 ≤ A033677 37 := by
      apply lower_A033677_a248835 37 37 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨41, by norm_num, by norm_num, ?_⟩
    have hL : 19 ≤ A033677 38 := by
      apply lower_A033677_a248835 38 19 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨41, by norm_num, by norm_num, ?_⟩
    have hL : 13 ≤ A033677 39 := by
      apply lower_A033677_a248835 39 13 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨41, by norm_num, by norm_num, ?_⟩
    have hL : 8 ≤ A033677 40 := by
      apply lower_A033677_a248835 40 8 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨43, by norm_num, by norm_num, ?_⟩
    have hL : 41 ≤ A033677 41 := by
      apply lower_A033677_a248835 41 41 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨43, by norm_num, by norm_num, ?_⟩
    have hL : 7 ≤ A033677 42 := by
      apply lower_A033677_a248835 42 7 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨47, by norm_num, by norm_num, ?_⟩
    have hL : 43 ≤ A033677 43 := by
      apply lower_A033677_a248835 43 43 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨47, by norm_num, by norm_num, ?_⟩
    have hL : 11 ≤ A033677 44 := by
      apply lower_A033677_a248835 44 11 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨47, by norm_num, by norm_num, ?_⟩
    have hL : 9 ≤ A033677 45 := by
      apply lower_A033677_a248835 45 9 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨47, by norm_num, by norm_num, ?_⟩
    have hL : 23 ≤ A033677 46 := by
      apply lower_A033677_a248835 46 23 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨53, by norm_num, by norm_num, ?_⟩
    have hL : 47 ≤ A033677 47 := by
      apply lower_A033677_a248835 47 47 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨53, by norm_num, by norm_num, ?_⟩
    have hL : 8 ≤ A033677 48 := by
      apply lower_A033677_a248835 48 8 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨53, by norm_num, by norm_num, ?_⟩
    have hL : 7 ≤ A033677 49 := by
      apply lower_A033677_a248835 49 7 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨53, by norm_num, by norm_num, ?_⟩
    have hL : 10 ≤ A033677 50 := by
      apply lower_A033677_a248835 50 10 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨53, by norm_num, by norm_num, ?_⟩
    have hL : 17 ≤ A033677 51 := by
      apply lower_A033677_a248835 51 17 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨53, by norm_num, by norm_num, ?_⟩
    have hL : 13 ≤ A033677 52 := by
      apply lower_A033677_a248835 52 13 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨59, by norm_num, by norm_num, ?_⟩
    have hL : 53 ≤ A033677 53 := by
      apply lower_A033677_a248835 53 53 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨59, by norm_num, by norm_num, ?_⟩
    have hL : 9 ≤ A033677 54 := by
      apply lower_A033677_a248835 54 9 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨59, by norm_num, by norm_num, ?_⟩
    have hL : 11 ≤ A033677 55 := by
      apply lower_A033677_a248835 55 11 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨59, by norm_num, by norm_num, ?_⟩
    have hL : 8 ≤ A033677 56 := by
      apply lower_A033677_a248835 56 8 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨59, by norm_num, by norm_num, ?_⟩
    have hL : 19 ≤ A033677 57 := by
      apply lower_A033677_a248835 57 19 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨59, by norm_num, by norm_num, ?_⟩
    have hL : 29 ≤ A033677 58 := by
      apply lower_A033677_a248835 58 29 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨61, by norm_num, by norm_num, ?_⟩
    have hL : 59 ≤ A033677 59 := by
      apply lower_A033677_a248835 59 59 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨61, by norm_num, by norm_num, ?_⟩
    have hL : 10 ≤ A033677 60 := by
      apply lower_A033677_a248835 60 10 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨67, by norm_num, by norm_num, ?_⟩
    have hL : 61 ≤ A033677 61 := by
      apply lower_A033677_a248835 61 61 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨67, by norm_num, by norm_num, ?_⟩
    have hL : 31 ≤ A033677 62 := by
      apply lower_A033677_a248835 62 31 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨67, by norm_num, by norm_num, ?_⟩
    have hL : 9 ≤ A033677 63 := by
      apply lower_A033677_a248835 63 9 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨67, by norm_num, by norm_num, ?_⟩
    have hL : 8 ≤ A033677 64 := by
      apply lower_A033677_a248835 64 8 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨67, by norm_num, by norm_num, ?_⟩
    have hL : 13 ≤ A033677 65 := by
      apply lower_A033677_a248835 65 13 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨67, by norm_num, by norm_num, ?_⟩
    have hL : 11 ≤ A033677 66 := by
      apply lower_A033677_a248835 66 11 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨71, by norm_num, by norm_num, ?_⟩
    have hL : 67 ≤ A033677 67 := by
      apply lower_A033677_a248835 67 67 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨71, by norm_num, by norm_num, ?_⟩
    have hL : 17 ≤ A033677 68 := by
      apply lower_A033677_a248835 68 17 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨71, by norm_num, by norm_num, ?_⟩
    have hL : 23 ≤ A033677 69 := by
      apply lower_A033677_a248835 69 23 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨71, by norm_num, by norm_num, ?_⟩
    have hL : 10 ≤ A033677 70 := by
      apply lower_A033677_a248835 70 10 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨73, by norm_num, by norm_num, ?_⟩
    have hL : 71 ≤ A033677 71 := by
      apply lower_A033677_a248835 71 71 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨73, by norm_num, by norm_num, ?_⟩
    have hL : 9 ≤ A033677 72 := by
      apply lower_A033677_a248835 72 9 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨79, by norm_num, by norm_num, ?_⟩
    have hL : 73 ≤ A033677 73 := by
      apply lower_A033677_a248835 73 73 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨79, by norm_num, by norm_num, ?_⟩
    have hL : 37 ≤ A033677 74 := by
      apply lower_A033677_a248835 74 37 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨79, by norm_num, by norm_num, ?_⟩
    have hL : 15 ≤ A033677 75 := by
      apply lower_A033677_a248835 75 15 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨79, by norm_num, by norm_num, ?_⟩
    have hL : 19 ≤ A033677 76 := by
      apply lower_A033677_a248835 76 19 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨79, by norm_num, by norm_num, ?_⟩
    have hL : 11 ≤ A033677 77 := by
      apply lower_A033677_a248835 77 11 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨79, by norm_num, by norm_num, ?_⟩
    have hL : 13 ≤ A033677 78 := by
      apply lower_A033677_a248835 78 13 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨83, by norm_num, by norm_num, ?_⟩
    have hL : 79 ≤ A033677 79 := by
      apply lower_A033677_a248835 79 79 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨83, by norm_num, by norm_num, ?_⟩
    have hL : 10 ≤ A033677 80 := by
      apply lower_A033677_a248835 80 10 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨83, by norm_num, by norm_num, ?_⟩
    have hL : 9 ≤ A033677 81 := by
      apply lower_A033677_a248835 81 9 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨83, by norm_num, by norm_num, ?_⟩
    have hL : 41 ≤ A033677 82 := by
      apply lower_A033677_a248835 82 41 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨89, by norm_num, by norm_num, ?_⟩
    have hL : 83 ≤ A033677 83 := by
      apply lower_A033677_a248835 83 83 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨89, by norm_num, by norm_num, ?_⟩
    have hL : 12 ≤ A033677 84 := by
      apply lower_A033677_a248835 84 12 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨89, by norm_num, by norm_num, ?_⟩
    have hL : 17 ≤ A033677 85 := by
      apply lower_A033677_a248835 85 17 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨89, by norm_num, by norm_num, ?_⟩
    have hL : 43 ≤ A033677 86 := by
      apply lower_A033677_a248835 86 43 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨89, by norm_num, by norm_num, ?_⟩
    have hL : 29 ≤ A033677 87 := by
      apply lower_A033677_a248835 87 29 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨89, by norm_num, by norm_num, ?_⟩
    have hL : 11 ≤ A033677 88 := by
      apply lower_A033677_a248835 88 11 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨97, by norm_num, by norm_num, ?_⟩
    have hL : 89 ≤ A033677 89 := by
      apply lower_A033677_a248835 89 89 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨97, by norm_num, by norm_num, ?_⟩
    have hL : 10 ≤ A033677 90 := by
      apply lower_A033677_a248835 90 10 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨97, by norm_num, by norm_num, ?_⟩
    have hL : 13 ≤ A033677 91 := by
      apply lower_A033677_a248835 91 13 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨97, by norm_num, by norm_num, ?_⟩
    have hL : 23 ≤ A033677 92 := by
      apply lower_A033677_a248835 92 23 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨97, by norm_num, by norm_num, ?_⟩
    have hL : 31 ≤ A033677 93 := by
      apply lower_A033677_a248835 93 31 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨97, by norm_num, by norm_num, ?_⟩
    have hL : 47 ≤ A033677 94 := by
      apply lower_A033677_a248835 94 47 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨97, by norm_num, by norm_num, ?_⟩
    have hL : 19 ≤ A033677 95 := by
      apply lower_A033677_a248835 95 19 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨97, by norm_num, by norm_num, ?_⟩
    have hL : 12 ≤ A033677 96 := by
      apply lower_A033677_a248835 96 12 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨101, by norm_num, by norm_num, ?_⟩
    have hL : 97 ≤ A033677 97 := by
      apply lower_A033677_a248835 97 97 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨101, by norm_num, by norm_num, ?_⟩
    have hL : 14 ≤ A033677 98 := by
      apply lower_A033677_a248835 98 14 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨101, by norm_num, by norm_num, ?_⟩
    have hL : 11 ≤ A033677 99 := by
      apply lower_A033677_a248835 99 11 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨101, by norm_num, by norm_num, ?_⟩
    have hL : 10 ≤ A033677 100 := by
      apply lower_A033677_a248835 100 10 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨103, by norm_num, by norm_num, ?_⟩
    have hL : 101 ≤ A033677 101 := by
      apply lower_A033677_a248835 101 101 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨103, by norm_num, by norm_num, ?_⟩
    have hL : 17 ≤ A033677 102 := by
      apply lower_A033677_a248835 102 17 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨107, by norm_num, by norm_num, ?_⟩
    have hL : 103 ≤ A033677 103 := by
      apply lower_A033677_a248835 103 103 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨107, by norm_num, by norm_num, ?_⟩
    have hL : 13 ≤ A033677 104 := by
      apply lower_A033677_a248835 104 13 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨107, by norm_num, by norm_num, ?_⟩
    have hL : 15 ≤ A033677 105 := by
      apply lower_A033677_a248835 105 15 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨107, by norm_num, by norm_num, ?_⟩
    have hL : 53 ≤ A033677 106 := by
      apply lower_A033677_a248835 106 53 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨109, by norm_num, by norm_num, ?_⟩
    have hL : 107 ≤ A033677 107 := by
      apply lower_A033677_a248835 107 107 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨109, by norm_num, by norm_num, ?_⟩
    have hL : 12 ≤ A033677 108 := by
      apply lower_A033677_a248835 108 12 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨113, by norm_num, by norm_num, ?_⟩
    have hL : 109 ≤ A033677 109 := by
      apply lower_A033677_a248835 109 109 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨113, by norm_num, by norm_num, ?_⟩
    have hL : 11 ≤ A033677 110 := by
      apply lower_A033677_a248835 110 11 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨113, by norm_num, by norm_num, ?_⟩
    have hL : 37 ≤ A033677 111 := by
      apply lower_A033677_a248835 111 37 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨113, by norm_num, by norm_num, ?_⟩
    have hL : 14 ≤ A033677 112 := by
      apply lower_A033677_a248835 112 14 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨127, by norm_num, by norm_num, ?_⟩
    have hL : 113 ≤ A033677 113 := by
      apply lower_A033677_a248835 113 113 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨127, by norm_num, by norm_num, ?_⟩
    have hL : 19 ≤ A033677 114 := by
      apply lower_A033677_a248835 114 19 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨127, by norm_num, by norm_num, ?_⟩
    have hL : 23 ≤ A033677 115 := by
      apply lower_A033677_a248835 115 23 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨127, by norm_num, by norm_num, ?_⟩
    have hL : 29 ≤ A033677 116 := by
      apply lower_A033677_a248835 116 29 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨127, by norm_num, by norm_num, ?_⟩
    have hL : 13 ≤ A033677 117 := by
      apply lower_A033677_a248835 117 13 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨127, by norm_num, by norm_num, ?_⟩
    have hL : 59 ≤ A033677 118 := by
      apply lower_A033677_a248835 118 59 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨127, by norm_num, by norm_num, ?_⟩
    have hL : 17 ≤ A033677 119 := by
      apply lower_A033677_a248835 119 17 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨127, by norm_num, by norm_num, ?_⟩
    have hL : 12 ≤ A033677 120 := by
      apply lower_A033677_a248835 120 12 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨127, by norm_num, by norm_num, ?_⟩
    have hL : 11 ≤ A033677 121 := by
      apply lower_A033677_a248835 121 11 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨127, by norm_num, by norm_num, ?_⟩
    have hL : 61 ≤ A033677 122 := by
      apply lower_A033677_a248835 122 61 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨127, by norm_num, by norm_num, ?_⟩
    have hL : 41 ≤ A033677 123 := by
      apply lower_A033677_a248835 123 41 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨127, by norm_num, by norm_num, ?_⟩
    have hL : 31 ≤ A033677 124 := by
      apply lower_A033677_a248835 124 31 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨127, by norm_num, by norm_num, ?_⟩
    have hL : 25 ≤ A033677 125 := by
      apply lower_A033677_a248835 125 25 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨127, by norm_num, by norm_num, ?_⟩
    have hL : 14 ≤ A033677 126 := by
      apply lower_A033677_a248835 126 14 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨131, by norm_num, by norm_num, ?_⟩
    have hL : 127 ≤ A033677 127 := by
      apply lower_A033677_a248835 127 127 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨131, by norm_num, by norm_num, ?_⟩
    have hL : 16 ≤ A033677 128 := by
      apply lower_A033677_a248835 128 16 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨131, by norm_num, by norm_num, ?_⟩
    have hL : 43 ≤ A033677 129 := by
      apply lower_A033677_a248835 129 43 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨131, by norm_num, by norm_num, ?_⟩
    have hL : 13 ≤ A033677 130 := by
      apply lower_A033677_a248835 130 13 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨137, by norm_num, by norm_num, ?_⟩
    have hL : 131 ≤ A033677 131 := by
      apply lower_A033677_a248835 131 131 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨137, by norm_num, by norm_num, ?_⟩
    have hL : 12 ≤ A033677 132 := by
      apply lower_A033677_a248835 132 12 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨137, by norm_num, by norm_num, ?_⟩
    have hL : 19 ≤ A033677 133 := by
      apply lower_A033677_a248835 133 19 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨137, by norm_num, by norm_num, ?_⟩
    have hL : 67 ≤ A033677 134 := by
      apply lower_A033677_a248835 134 67 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨137, by norm_num, by norm_num, ?_⟩
    have hL : 15 ≤ A033677 135 := by
      apply lower_A033677_a248835 135 15 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨137, by norm_num, by norm_num, ?_⟩
    have hL : 17 ≤ A033677 136 := by
      apply lower_A033677_a248835 136 17 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨139, by norm_num, by norm_num, ?_⟩
    have hL : 137 ≤ A033677 137 := by
      apply lower_A033677_a248835 137 137 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨139, by norm_num, by norm_num, ?_⟩
    have hL : 23 ≤ A033677 138 := by
      apply lower_A033677_a248835 138 23 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨149, by norm_num, by norm_num, ?_⟩
    have hL : 139 ≤ A033677 139 := by
      apply lower_A033677_a248835 139 139 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨149, by norm_num, by norm_num, ?_⟩
    have hL : 14 ≤ A033677 140 := by
      apply lower_A033677_a248835 140 14 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨149, by norm_num, by norm_num, ?_⟩
    have hL : 47 ≤ A033677 141 := by
      apply lower_A033677_a248835 141 47 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨149, by norm_num, by norm_num, ?_⟩
    have hL : 71 ≤ A033677 142 := by
      apply lower_A033677_a248835 142 71 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨149, by norm_num, by norm_num, ?_⟩
    have hL : 13 ≤ A033677 143 := by
      apply lower_A033677_a248835 143 13 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨149, by norm_num, by norm_num, ?_⟩
    have hL : 12 ≤ A033677 144 := by
      apply lower_A033677_a248835 144 12 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨149, by norm_num, by norm_num, ?_⟩
    have hL : 29 ≤ A033677 145 := by
      apply lower_A033677_a248835 145 29 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨149, by norm_num, by norm_num, ?_⟩
    have hL : 73 ≤ A033677 146 := by
      apply lower_A033677_a248835 146 73 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨149, by norm_num, by norm_num, ?_⟩
    have hL : 21 ≤ A033677 147 := by
      apply lower_A033677_a248835 147 21 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨149, by norm_num, by norm_num, ?_⟩
    have hL : 37 ≤ A033677 148 := by
      apply lower_A033677_a248835 148 37 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨151, by norm_num, by norm_num, ?_⟩
    have hL : 149 ≤ A033677 149 := by
      apply lower_A033677_a248835 149 149 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨151, by norm_num, by norm_num, ?_⟩
    have hL : 15 ≤ A033677 150 := by
      apply lower_A033677_a248835 150 15 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨157, by norm_num, by norm_num, ?_⟩
    have hL : 151 ≤ A033677 151 := by
      apply lower_A033677_a248835 151 151 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨157, by norm_num, by norm_num, ?_⟩
    have hL : 19 ≤ A033677 152 := by
      apply lower_A033677_a248835 152 19 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨157, by norm_num, by norm_num, ?_⟩
    have hL : 17 ≤ A033677 153 := by
      apply lower_A033677_a248835 153 17 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨157, by norm_num, by norm_num, ?_⟩
    have hL : 14 ≤ A033677 154 := by
      apply lower_A033677_a248835 154 14 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨157, by norm_num, by norm_num, ?_⟩
    have hL : 31 ≤ A033677 155 := by
      apply lower_A033677_a248835 155 31 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨157, by norm_num, by norm_num, ?_⟩
    have hL : 13 ≤ A033677 156 := by
      apply lower_A033677_a248835 156 13 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨163, by norm_num, by norm_num, ?_⟩
    have hL : 157 ≤ A033677 157 := by
      apply lower_A033677_a248835 157 157 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨163, by norm_num, by norm_num, ?_⟩
    have hL : 79 ≤ A033677 158 := by
      apply lower_A033677_a248835 158 79 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨163, by norm_num, by norm_num, ?_⟩
    have hL : 53 ≤ A033677 159 := by
      apply lower_A033677_a248835 159 53 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨163, by norm_num, by norm_num, ?_⟩
    have hL : 16 ≤ A033677 160 := by
      apply lower_A033677_a248835 160 16 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨163, by norm_num, by norm_num, ?_⟩
    have hL : 23 ≤ A033677 161 := by
      apply lower_A033677_a248835 161 23 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨163, by norm_num, by norm_num, ?_⟩
    have hL : 18 ≤ A033677 162 := by
      apply lower_A033677_a248835 162 18 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨167, by norm_num, by norm_num, ?_⟩
    have hL : 163 ≤ A033677 163 := by
      apply lower_A033677_a248835 163 163 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨167, by norm_num, by norm_num, ?_⟩
    have hL : 41 ≤ A033677 164 := by
      apply lower_A033677_a248835 164 41 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨167, by norm_num, by norm_num, ?_⟩
    have hL : 15 ≤ A033677 165 := by
      apply lower_A033677_a248835 165 15 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨167, by norm_num, by norm_num, ?_⟩
    have hL : 83 ≤ A033677 166 := by
      apply lower_A033677_a248835 166 83 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨173, by norm_num, by norm_num, ?_⟩
    have hL : 167 ≤ A033677 167 := by
      apply lower_A033677_a248835 167 167 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨173, by norm_num, by norm_num, ?_⟩
    have hL : 14 ≤ A033677 168 := by
      apply lower_A033677_a248835 168 14 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨173, by norm_num, by norm_num, ?_⟩
    have hL : 13 ≤ A033677 169 := by
      apply lower_A033677_a248835 169 13 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨173, by norm_num, by norm_num, ?_⟩
    have hL : 17 ≤ A033677 170 := by
      apply lower_A033677_a248835 170 17 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨173, by norm_num, by norm_num, ?_⟩
    have hL : 19 ≤ A033677 171 := by
      apply lower_A033677_a248835 171 19 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨173, by norm_num, by norm_num, ?_⟩
    have hL : 43 ≤ A033677 172 := by
      apply lower_A033677_a248835 172 43 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨179, by norm_num, by norm_num, ?_⟩
    have hL : 173 ≤ A033677 173 := by
      apply lower_A033677_a248835 173 173 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨179, by norm_num, by norm_num, ?_⟩
    have hL : 29 ≤ A033677 174 := by
      apply lower_A033677_a248835 174 29 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨179, by norm_num, by norm_num, ?_⟩
    have hL : 25 ≤ A033677 175 := by
      apply lower_A033677_a248835 175 25 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨179, by norm_num, by norm_num, ?_⟩
    have hL : 16 ≤ A033677 176 := by
      apply lower_A033677_a248835 176 16 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨179, by norm_num, by norm_num, ?_⟩
    have hL : 59 ≤ A033677 177 := by
      apply lower_A033677_a248835 177 59 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨179, by norm_num, by norm_num, ?_⟩
    have hL : 89 ≤ A033677 178 := by
      apply lower_A033677_a248835 178 89 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨181, by norm_num, by norm_num, ?_⟩
    have hL : 179 ≤ A033677 179 := by
      apply lower_A033677_a248835 179 179 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨181, by norm_num, by norm_num, ?_⟩
    have hL : 15 ≤ A033677 180 := by
      apply lower_A033677_a248835 180 15 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨191, by norm_num, by norm_num, ?_⟩
    have hL : 181 ≤ A033677 181 := by
      apply lower_A033677_a248835 181 181 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨191, by norm_num, by norm_num, ?_⟩
    have hL : 14 ≤ A033677 182 := by
      apply lower_A033677_a248835 182 14 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨191, by norm_num, by norm_num, ?_⟩
    have hL : 61 ≤ A033677 183 := by
      apply lower_A033677_a248835 183 61 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨191, by norm_num, by norm_num, ?_⟩
    have hL : 23 ≤ A033677 184 := by
      apply lower_A033677_a248835 184 23 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨191, by norm_num, by norm_num, ?_⟩
    have hL : 37 ≤ A033677 185 := by
      apply lower_A033677_a248835 185 37 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨191, by norm_num, by norm_num, ?_⟩
    have hL : 31 ≤ A033677 186 := by
      apply lower_A033677_a248835 186 31 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨191, by norm_num, by norm_num, ?_⟩
    have hL : 17 ≤ A033677 187 := by
      apply lower_A033677_a248835 187 17 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨191, by norm_num, by norm_num, ?_⟩
    have hL : 47 ≤ A033677 188 := by
      apply lower_A033677_a248835 188 47 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨191, by norm_num, by norm_num, ?_⟩
    have hL : 21 ≤ A033677 189 := by
      apply lower_A033677_a248835 189 21 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨191, by norm_num, by norm_num, ?_⟩
    have hL : 19 ≤ A033677 190 := by
      apply lower_A033677_a248835 190 19 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨193, by norm_num, by norm_num, ?_⟩
    have hL : 191 ≤ A033677 191 := by
      apply lower_A033677_a248835 191 191 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨193, by norm_num, by norm_num, ?_⟩
    have hL : 16 ≤ A033677 192 := by
      apply lower_A033677_a248835 192 16 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨197, by norm_num, by norm_num, ?_⟩
    have hL : 193 ≤ A033677 193 := by
      apply lower_A033677_a248835 193 193 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨197, by norm_num, by norm_num, ?_⟩
    have hL : 97 ≤ A033677 194 := by
      apply lower_A033677_a248835 194 97 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨197, by norm_num, by norm_num, ?_⟩
    have hL : 15 ≤ A033677 195 := by
      apply lower_A033677_a248835 195 15 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨197, by norm_num, by norm_num, ?_⟩
    have hL : 14 ≤ A033677 196 := by
      apply lower_A033677_a248835 196 14 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨199, by norm_num, by norm_num, ?_⟩
    have hL : 197 ≤ A033677 197 := by
      apply lower_A033677_a248835 197 197 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨199, by norm_num, by norm_num, ?_⟩
    have hL : 18 ≤ A033677 198 := by
      apply lower_A033677_a248835 198 18 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨211, by norm_num, by norm_num, ?_⟩
    have hL : 199 ≤ A033677 199 := by
      apply lower_A033677_a248835 199 199 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨211, by norm_num, by norm_num, ?_⟩
    have hL : 20 ≤ A033677 200 := by
      apply lower_A033677_a248835 200 20 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨211, by norm_num, by norm_num, ?_⟩
    have hL : 67 ≤ A033677 201 := by
      apply lower_A033677_a248835 201 67 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨211, by norm_num, by norm_num, ?_⟩
    have hL : 101 ≤ A033677 202 := by
      apply lower_A033677_a248835 202 101 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨211, by norm_num, by norm_num, ?_⟩
    have hL : 29 ≤ A033677 203 := by
      apply lower_A033677_a248835 203 29 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨211, by norm_num, by norm_num, ?_⟩
    have hL : 17 ≤ A033677 204 := by
      apply lower_A033677_a248835 204 17 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨211, by norm_num, by norm_num, ?_⟩
    have hL : 41 ≤ A033677 205 := by
      apply lower_A033677_a248835 205 41 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨211, by norm_num, by norm_num, ?_⟩
    have hL : 103 ≤ A033677 206 := by
      apply lower_A033677_a248835 206 103 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨211, by norm_num, by norm_num, ?_⟩
    have hL : 23 ≤ A033677 207 := by
      apply lower_A033677_a248835 207 23 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨211, by norm_num, by norm_num, ?_⟩
    have hL : 16 ≤ A033677 208 := by
      apply lower_A033677_a248835 208 16 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨211, by norm_num, by norm_num, ?_⟩
    have hL : 19 ≤ A033677 209 := by
      apply lower_A033677_a248835 209 19 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨211, by norm_num, by norm_num, ?_⟩
    have hL : 15 ≤ A033677 210 := by
      apply lower_A033677_a248835 210 15 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨223, by norm_num, by norm_num, ?_⟩
    have hL : 211 ≤ A033677 211 := by
      apply lower_A033677_a248835 211 211 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨223, by norm_num, by norm_num, ?_⟩
    have hL : 53 ≤ A033677 212 := by
      apply lower_A033677_a248835 212 53 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨223, by norm_num, by norm_num, ?_⟩
    have hL : 71 ≤ A033677 213 := by
      apply lower_A033677_a248835 213 71 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨223, by norm_num, by norm_num, ?_⟩
    have hL : 107 ≤ A033677 214 := by
      apply lower_A033677_a248835 214 107 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨223, by norm_num, by norm_num, ?_⟩
    have hL : 43 ≤ A033677 215 := by
      apply lower_A033677_a248835 215 43 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨223, by norm_num, by norm_num, ?_⟩
    have hL : 18 ≤ A033677 216 := by
      apply lower_A033677_a248835 216 18 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨223, by norm_num, by norm_num, ?_⟩
    have hL : 31 ≤ A033677 217 := by
      apply lower_A033677_a248835 217 31 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨223, by norm_num, by norm_num, ?_⟩
    have hL : 109 ≤ A033677 218 := by
      apply lower_A033677_a248835 218 109 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨223, by norm_num, by norm_num, ?_⟩
    have hL : 73 ≤ A033677 219 := by
      apply lower_A033677_a248835 219 73 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨223, by norm_num, by norm_num, ?_⟩
    have hL : 20 ≤ A033677 220 := by
      apply lower_A033677_a248835 220 20 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨223, by norm_num, by norm_num, ?_⟩
    have hL : 17 ≤ A033677 221 := by
      apply lower_A033677_a248835 221 17 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨223, by norm_num, by norm_num, ?_⟩
    have hL : 37 ≤ A033677 222 := by
      apply lower_A033677_a248835 222 37 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨227, by norm_num, by norm_num, ?_⟩
    have hL : 223 ≤ A033677 223 := by
      apply lower_A033677_a248835 223 223 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨227, by norm_num, by norm_num, ?_⟩
    have hL : 16 ≤ A033677 224 := by
      apply lower_A033677_a248835 224 16 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨227, by norm_num, by norm_num, ?_⟩
    have hL : 15 ≤ A033677 225 := by
      apply lower_A033677_a248835 225 15 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨227, by norm_num, by norm_num, ?_⟩
    have hL : 113 ≤ A033677 226 := by
      apply lower_A033677_a248835 226 113 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨229, by norm_num, by norm_num, ?_⟩
    have hL : 227 ≤ A033677 227 := by
      apply lower_A033677_a248835 227 227 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨229, by norm_num, by norm_num, ?_⟩
    have hL : 19 ≤ A033677 228 := by
      apply lower_A033677_a248835 228 19 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨233, by norm_num, by norm_num, ?_⟩
    have hL : 229 ≤ A033677 229 := by
      apply lower_A033677_a248835 229 229 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨233, by norm_num, by norm_num, ?_⟩
    have hL : 23 ≤ A033677 230 := by
      apply lower_A033677_a248835 230 23 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨233, by norm_num, by norm_num, ?_⟩
    have hL : 21 ≤ A033677 231 := by
      apply lower_A033677_a248835 231 21 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨233, by norm_num, by norm_num, ?_⟩
    have hL : 29 ≤ A033677 232 := by
      apply lower_A033677_a248835 232 29 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨239, by norm_num, by norm_num, ?_⟩
    have hL : 233 ≤ A033677 233 := by
      apply lower_A033677_a248835 233 233 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨239, by norm_num, by norm_num, ?_⟩
    have hL : 18 ≤ A033677 234 := by
      apply lower_A033677_a248835 234 18 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨239, by norm_num, by norm_num, ?_⟩
    have hL : 47 ≤ A033677 235 := by
      apply lower_A033677_a248835 235 47 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨239, by norm_num, by norm_num, ?_⟩
    have hL : 59 ≤ A033677 236 := by
      apply lower_A033677_a248835 236 59 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨239, by norm_num, by norm_num, ?_⟩
    have hL : 79 ≤ A033677 237 := by
      apply lower_A033677_a248835 237 79 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨239, by norm_num, by norm_num, ?_⟩
    have hL : 17 ≤ A033677 238 := by
      apply lower_A033677_a248835 238 17 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨241, by norm_num, by norm_num, ?_⟩
    have hL : 239 ≤ A033677 239 := by
      apply lower_A033677_a248835 239 239 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨241, by norm_num, by norm_num, ?_⟩
    have hL : 16 ≤ A033677 240 := by
      apply lower_A033677_a248835 240 16 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨251, by norm_num, by norm_num, ?_⟩
    have hL : 241 ≤ A033677 241 := by
      apply lower_A033677_a248835 241 241 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨251, by norm_num, by norm_num, ?_⟩
    have hL : 22 ≤ A033677 242 := by
      apply lower_A033677_a248835 242 22 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨251, by norm_num, by norm_num, ?_⟩
    have hL : 27 ≤ A033677 243 := by
      apply lower_A033677_a248835 243 27 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨251, by norm_num, by norm_num, ?_⟩
    have hL : 61 ≤ A033677 244 := by
      apply lower_A033677_a248835 244 61 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨251, by norm_num, by norm_num, ?_⟩
    have hL : 35 ≤ A033677 245 := by
      apply lower_A033677_a248835 245 35 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨251, by norm_num, by norm_num, ?_⟩
    have hL : 41 ≤ A033677 246 := by
      apply lower_A033677_a248835 246 41 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨251, by norm_num, by norm_num, ?_⟩
    have hL : 19 ≤ A033677 247 := by
      apply lower_A033677_a248835 247 19 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨251, by norm_num, by norm_num, ?_⟩
    have hL : 31 ≤ A033677 248 := by
      apply lower_A033677_a248835 248 31 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨251, by norm_num, by norm_num, ?_⟩
    have hL : 83 ≤ A033677 249 := by
      apply lower_A033677_a248835 249 83 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨251, by norm_num, by norm_num, ?_⟩
    have hL : 25 ≤ A033677 250 := by
      apply lower_A033677_a248835 250 25 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨257, by norm_num, by norm_num, ?_⟩
    have hL : 251 ≤ A033677 251 := by
      apply lower_A033677_a248835 251 251 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨257, by norm_num, by norm_num, ?_⟩
    have hL : 18 ≤ A033677 252 := by
      apply lower_A033677_a248835 252 18 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨257, by norm_num, by norm_num, ?_⟩
    have hL : 23 ≤ A033677 253 := by
      apply lower_A033677_a248835 253 23 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨257, by norm_num, by norm_num, ?_⟩
    have hL : 127 ≤ A033677 254 := by
      apply lower_A033677_a248835 254 127 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨257, by norm_num, by norm_num, ?_⟩
    have hL : 17 ≤ A033677 255 := by
      apply lower_A033677_a248835 255 17 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨257, by norm_num, by norm_num, ?_⟩
    have hL : 16 ≤ A033677 256 := by
      apply lower_A033677_a248835 256 16 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨263, by norm_num, by norm_num, ?_⟩
    have hL : 257 ≤ A033677 257 := by
      apply lower_A033677_a248835 257 257 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨263, by norm_num, by norm_num, ?_⟩
    have hL : 43 ≤ A033677 258 := by
      apply lower_A033677_a248835 258 43 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨263, by norm_num, by norm_num, ?_⟩
    have hL : 37 ≤ A033677 259 := by
      apply lower_A033677_a248835 259 37 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨263, by norm_num, by norm_num, ?_⟩
    have hL : 20 ≤ A033677 260 := by
      apply lower_A033677_a248835 260 20 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨263, by norm_num, by norm_num, ?_⟩
    have hL : 29 ≤ A033677 261 := by
      apply lower_A033677_a248835 261 29 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨263, by norm_num, by norm_num, ?_⟩
    have hL : 131 ≤ A033677 262 := by
      apply lower_A033677_a248835 262 131 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨269, by norm_num, by norm_num, ?_⟩
    have hL : 263 ≤ A033677 263 := by
      apply lower_A033677_a248835 263 263 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨269, by norm_num, by norm_num, ?_⟩
    have hL : 22 ≤ A033677 264 := by
      apply lower_A033677_a248835 264 22 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨269, by norm_num, by norm_num, ?_⟩
    have hL : 53 ≤ A033677 265 := by
      apply lower_A033677_a248835 265 53 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨269, by norm_num, by norm_num, ?_⟩
    have hL : 19 ≤ A033677 266 := by
      apply lower_A033677_a248835 266 19 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨269, by norm_num, by norm_num, ?_⟩
    have hL : 89 ≤ A033677 267 := by
      apply lower_A033677_a248835 267 89 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨269, by norm_num, by norm_num, ?_⟩
    have hL : 67 ≤ A033677 268 := by
      apply lower_A033677_a248835 268 67 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨271, by norm_num, by norm_num, ?_⟩
    have hL : 269 ≤ A033677 269 := by
      apply lower_A033677_a248835 269 269 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨271, by norm_num, by norm_num, ?_⟩
    have hL : 18 ≤ A033677 270 := by
      apply lower_A033677_a248835 270 18 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨277, by norm_num, by norm_num, ?_⟩
    have hL : 271 ≤ A033677 271 := by
      apply lower_A033677_a248835 271 271 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨277, by norm_num, by norm_num, ?_⟩
    have hL : 17 ≤ A033677 272 := by
      apply lower_A033677_a248835 272 17 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨277, by norm_num, by norm_num, ?_⟩
    have hL : 21 ≤ A033677 273 := by
      apply lower_A033677_a248835 273 21 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨277, by norm_num, by norm_num, ?_⟩
    have hL : 137 ≤ A033677 274 := by
      apply lower_A033677_a248835 274 137 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨277, by norm_num, by norm_num, ?_⟩
    have hL : 25 ≤ A033677 275 := by
      apply lower_A033677_a248835 275 25 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨277, by norm_num, by norm_num, ?_⟩
    have hL : 23 ≤ A033677 276 := by
      apply lower_A033677_a248835 276 23 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨281, by norm_num, by norm_num, ?_⟩
    have hL : 277 ≤ A033677 277 := by
      apply lower_A033677_a248835 277 277 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨281, by norm_num, by norm_num, ?_⟩
    have hL : 139 ≤ A033677 278 := by
      apply lower_A033677_a248835 278 139 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨281, by norm_num, by norm_num, ?_⟩
    have hL : 31 ≤ A033677 279 := by
      apply lower_A033677_a248835 279 31 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨281, by norm_num, by norm_num, ?_⟩
    have hL : 20 ≤ A033677 280 := by
      apply lower_A033677_a248835 280 20 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨283, by norm_num, by norm_num, ?_⟩
    have hL : 281 ≤ A033677 281 := by
      apply lower_A033677_a248835 281 281 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨283, by norm_num, by norm_num, ?_⟩
    have hL : 47 ≤ A033677 282 := by
      apply lower_A033677_a248835 282 47 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨293, by norm_num, by norm_num, ?_⟩
    have hL : 283 ≤ A033677 283 := by
      apply lower_A033677_a248835 283 283 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨293, by norm_num, by norm_num, ?_⟩
    have hL : 71 ≤ A033677 284 := by
      apply lower_A033677_a248835 284 71 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨293, by norm_num, by norm_num, ?_⟩
    have hL : 19 ≤ A033677 285 := by
      apply lower_A033677_a248835 285 19 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨293, by norm_num, by norm_num, ?_⟩
    have hL : 22 ≤ A033677 286 := by
      apply lower_A033677_a248835 286 22 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨293, by norm_num, by norm_num, ?_⟩
    have hL : 41 ≤ A033677 287 := by
      apply lower_A033677_a248835 287 41 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨293, by norm_num, by norm_num, ?_⟩
    have hL : 18 ≤ A033677 288 := by
      apply lower_A033677_a248835 288 18 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨293, by norm_num, by norm_num, ?_⟩
    have hL : 17 ≤ A033677 289 := by
      apply lower_A033677_a248835 289 17 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨293, by norm_num, by norm_num, ?_⟩
    have hL : 29 ≤ A033677 290 := by
      apply lower_A033677_a248835 290 29 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨293, by norm_num, by norm_num, ?_⟩
    have hL : 97 ≤ A033677 291 := by
      apply lower_A033677_a248835 291 97 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨293, by norm_num, by norm_num, ?_⟩
    have hL : 73 ≤ A033677 292 := by
      apply lower_A033677_a248835 292 73 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨307, by norm_num, by norm_num, ?_⟩
    have hL : 293 ≤ A033677 293 := by
      apply lower_A033677_a248835 293 293 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨307, by norm_num, by norm_num, ?_⟩
    have hL : 21 ≤ A033677 294 := by
      apply lower_A033677_a248835 294 21 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨307, by norm_num, by norm_num, ?_⟩
    have hL : 59 ≤ A033677 295 := by
      apply lower_A033677_a248835 295 59 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨307, by norm_num, by norm_num, ?_⟩
    have hL : 37 ≤ A033677 296 := by
      apply lower_A033677_a248835 296 37 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨307, by norm_num, by norm_num, ?_⟩
    have hL : 27 ≤ A033677 297 := by
      apply lower_A033677_a248835 297 27 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨307, by norm_num, by norm_num, ?_⟩
    have hL : 149 ≤ A033677 298 := by
      apply lower_A033677_a248835 298 149 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨307, by norm_num, by norm_num, ?_⟩
    have hL : 23 ≤ A033677 299 := by
      apply lower_A033677_a248835 299 23 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨307, by norm_num, by norm_num, ?_⟩
    have hL : 20 ≤ A033677 300 := by
      apply lower_A033677_a248835 300 20 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨307, by norm_num, by norm_num, ?_⟩
    have hL : 43 ≤ A033677 301 := by
      apply lower_A033677_a248835 301 43 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨307, by norm_num, by norm_num, ?_⟩
    have hL : 151 ≤ A033677 302 := by
      apply lower_A033677_a248835 302 151 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨307, by norm_num, by norm_num, ?_⟩
    have hL : 101 ≤ A033677 303 := by
      apply lower_A033677_a248835 303 101 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨307, by norm_num, by norm_num, ?_⟩
    have hL : 19 ≤ A033677 304 := by
      apply lower_A033677_a248835 304 19 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨307, by norm_num, by norm_num, ?_⟩
    have hL : 61 ≤ A033677 305 := by
      apply lower_A033677_a248835 305 61 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨307, by norm_num, by norm_num, ?_⟩
    have hL : 18 ≤ A033677 306 := by
      apply lower_A033677_a248835 306 18 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨311, by norm_num, by norm_num, ?_⟩
    have hL : 307 ≤ A033677 307 := by
      apply lower_A033677_a248835 307 307 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨311, by norm_num, by norm_num, ?_⟩
    have hL : 22 ≤ A033677 308 := by
      apply lower_A033677_a248835 308 22 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨311, by norm_num, by norm_num, ?_⟩
    have hL : 103 ≤ A033677 309 := by
      apply lower_A033677_a248835 309 103 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨311, by norm_num, by norm_num, ?_⟩
    have hL : 31 ≤ A033677 310 := by
      apply lower_A033677_a248835 310 31 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨313, by norm_num, by norm_num, ?_⟩
    have hL : 311 ≤ A033677 311 := by
      apply lower_A033677_a248835 311 311 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨313, by norm_num, by norm_num, ?_⟩
    have hL : 24 ≤ A033677 312 := by
      apply lower_A033677_a248835 312 24 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨317, by norm_num, by norm_num, ?_⟩
    have hL : 313 ≤ A033677 313 := by
      apply lower_A033677_a248835 313 313 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨317, by norm_num, by norm_num, ?_⟩
    have hL : 157 ≤ A033677 314 := by
      apply lower_A033677_a248835 314 157 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨317, by norm_num, by norm_num, ?_⟩
    have hL : 21 ≤ A033677 315 := by
      apply lower_A033677_a248835 315 21 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨317, by norm_num, by norm_num, ?_⟩
    have hL : 79 ≤ A033677 316 := by
      apply lower_A033677_a248835 316 79 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨331, by norm_num, by norm_num, ?_⟩
    have hL : 317 ≤ A033677 317 := by
      apply lower_A033677_a248835 317 317 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨331, by norm_num, by norm_num, ?_⟩
    have hL : 53 ≤ A033677 318 := by
      apply lower_A033677_a248835 318 53 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨331, by norm_num, by norm_num, ?_⟩
    have hL : 29 ≤ A033677 319 := by
      apply lower_A033677_a248835 319 29 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨331, by norm_num, by norm_num, ?_⟩
    have hL : 20 ≤ A033677 320 := by
      apply lower_A033677_a248835 320 20 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨331, by norm_num, by norm_num, ?_⟩
    have hL : 107 ≤ A033677 321 := by
      apply lower_A033677_a248835 321 107 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨331, by norm_num, by norm_num, ?_⟩
    have hL : 23 ≤ A033677 322 := by
      apply lower_A033677_a248835 322 23 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨331, by norm_num, by norm_num, ?_⟩
    have hL : 19 ≤ A033677 323 := by
      apply lower_A033677_a248835 323 19 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨331, by norm_num, by norm_num, ?_⟩
    have hL : 18 ≤ A033677 324 := by
      apply lower_A033677_a248835 324 18 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨331, by norm_num, by norm_num, ?_⟩
    have hL : 25 ≤ A033677 325 := by
      apply lower_A033677_a248835 325 25 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨331, by norm_num, by norm_num, ?_⟩
    have hL : 163 ≤ A033677 326 := by
      apply lower_A033677_a248835 326 163 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨331, by norm_num, by norm_num, ?_⟩
    have hL : 109 ≤ A033677 327 := by
      apply lower_A033677_a248835 327 109 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨331, by norm_num, by norm_num, ?_⟩
    have hL : 41 ≤ A033677 328 := by
      apply lower_A033677_a248835 328 41 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨331, by norm_num, by norm_num, ?_⟩
    have hL : 47 ≤ A033677 329 := by
      apply lower_A033677_a248835 329 47 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨331, by norm_num, by norm_num, ?_⟩
    have hL : 22 ≤ A033677 330 := by
      apply lower_A033677_a248835 330 22 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨337, by norm_num, by norm_num, ?_⟩
    have hL : 331 ≤ A033677 331 := by
      apply lower_A033677_a248835 331 331 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨337, by norm_num, by norm_num, ?_⟩
    have hL : 83 ≤ A033677 332 := by
      apply lower_A033677_a248835 332 83 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨337, by norm_num, by norm_num, ?_⟩
    have hL : 37 ≤ A033677 333 := by
      apply lower_A033677_a248835 333 37 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨337, by norm_num, by norm_num, ?_⟩
    have hL : 167 ≤ A033677 334 := by
      apply lower_A033677_a248835 334 167 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨337, by norm_num, by norm_num, ?_⟩
    have hL : 67 ≤ A033677 335 := by
      apply lower_A033677_a248835 335 67 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨337, by norm_num, by norm_num, ?_⟩
    have hL : 21 ≤ A033677 336 := by
      apply lower_A033677_a248835 336 21 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨347, by norm_num, by norm_num, ?_⟩
    have hL : 337 ≤ A033677 337 := by
      apply lower_A033677_a248835 337 337 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨347, by norm_num, by norm_num, ?_⟩
    have hL : 26 ≤ A033677 338 := by
      apply lower_A033677_a248835 338 26 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨347, by norm_num, by norm_num, ?_⟩
    have hL : 113 ≤ A033677 339 := by
      apply lower_A033677_a248835 339 113 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨347, by norm_num, by norm_num, ?_⟩
    have hL : 20 ≤ A033677 340 := by
      apply lower_A033677_a248835 340 20 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨347, by norm_num, by norm_num, ?_⟩
    have hL : 31 ≤ A033677 341 := by
      apply lower_A033677_a248835 341 31 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨347, by norm_num, by norm_num, ?_⟩
    have hL : 19 ≤ A033677 342 := by
      apply lower_A033677_a248835 342 19 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨347, by norm_num, by norm_num, ?_⟩
    have hL : 49 ≤ A033677 343 := by
      apply lower_A033677_a248835 343 49 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨347, by norm_num, by norm_num, ?_⟩
    have hL : 43 ≤ A033677 344 := by
      apply lower_A033677_a248835 344 43 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨347, by norm_num, by norm_num, ?_⟩
    have hL : 23 ≤ A033677 345 := by
      apply lower_A033677_a248835 345 23 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨347, by norm_num, by norm_num, ?_⟩
    have hL : 173 ≤ A033677 346 := by
      apply lower_A033677_a248835 346 173 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨349, by norm_num, by norm_num, ?_⟩
    have hL : 347 ≤ A033677 347 := by
      apply lower_A033677_a248835 347 347 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨349, by norm_num, by norm_num, ?_⟩
    have hL : 29 ≤ A033677 348 := by
      apply lower_A033677_a248835 348 29 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨353, by norm_num, by norm_num, ?_⟩
    have hL : 349 ≤ A033677 349 := by
      apply lower_A033677_a248835 349 349 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨353, by norm_num, by norm_num, ?_⟩
    have hL : 25 ≤ A033677 350 := by
      apply lower_A033677_a248835 350 25 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨353, by norm_num, by norm_num, ?_⟩
    have hL : 27 ≤ A033677 351 := by
      apply lower_A033677_a248835 351 27 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨353, by norm_num, by norm_num, ?_⟩
    have hL : 22 ≤ A033677 352 := by
      apply lower_A033677_a248835 352 22 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨359, by norm_num, by norm_num, ?_⟩
    have hL : 353 ≤ A033677 353 := by
      apply lower_A033677_a248835 353 353 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨359, by norm_num, by norm_num, ?_⟩
    have hL : 59 ≤ A033677 354 := by
      apply lower_A033677_a248835 354 59 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨359, by norm_num, by norm_num, ?_⟩
    have hL : 71 ≤ A033677 355 := by
      apply lower_A033677_a248835 355 71 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨359, by norm_num, by norm_num, ?_⟩
    have hL : 89 ≤ A033677 356 := by
      apply lower_A033677_a248835 356 89 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨359, by norm_num, by norm_num, ?_⟩
    have hL : 21 ≤ A033677 357 := by
      apply lower_A033677_a248835 357 21 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨359, by norm_num, by norm_num, ?_⟩
    have hL : 179 ≤ A033677 358 := by
      apply lower_A033677_a248835 358 179 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨367, by norm_num, by norm_num, ?_⟩
    have hL : 359 ≤ A033677 359 := by
      apply lower_A033677_a248835 359 359 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨367, by norm_num, by norm_num, ?_⟩
    have hL : 20 ≤ A033677 360 := by
      apply lower_A033677_a248835 360 20 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨367, by norm_num, by norm_num, ?_⟩
    have hL : 19 ≤ A033677 361 := by
      apply lower_A033677_a248835 361 19 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨367, by norm_num, by norm_num, ?_⟩
    have hL : 181 ≤ A033677 362 := by
      apply lower_A033677_a248835 362 181 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨367, by norm_num, by norm_num, ?_⟩
    have hL : 33 ≤ A033677 363 := by
      apply lower_A033677_a248835 363 33 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨367, by norm_num, by norm_num, ?_⟩
    have hL : 26 ≤ A033677 364 := by
      apply lower_A033677_a248835 364 26 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨367, by norm_num, by norm_num, ?_⟩
    have hL : 73 ≤ A033677 365 := by
      apply lower_A033677_a248835 365 73 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨367, by norm_num, by norm_num, ?_⟩
    have hL : 61 ≤ A033677 366 := by
      apply lower_A033677_a248835 366 61 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨373, by norm_num, by norm_num, ?_⟩
    have hL : 367 ≤ A033677 367 := by
      apply lower_A033677_a248835 367 367 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨373, by norm_num, by norm_num, ?_⟩
    have hL : 23 ≤ A033677 368 := by
      apply lower_A033677_a248835 368 23 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨373, by norm_num, by norm_num, ?_⟩
    have hL : 41 ≤ A033677 369 := by
      apply lower_A033677_a248835 369 41 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨373, by norm_num, by norm_num, ?_⟩
    have hL : 37 ≤ A033677 370 := by
      apply lower_A033677_a248835 370 37 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨373, by norm_num, by norm_num, ?_⟩
    have hL : 53 ≤ A033677 371 := by
      apply lower_A033677_a248835 371 53 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨373, by norm_num, by norm_num, ?_⟩
    have hL : 31 ≤ A033677 372 := by
      apply lower_A033677_a248835 372 31 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨379, by norm_num, by norm_num, ?_⟩
    have hL : 373 ≤ A033677 373 := by
      apply lower_A033677_a248835 373 373 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨379, by norm_num, by norm_num, ?_⟩
    have hL : 22 ≤ A033677 374 := by
      apply lower_A033677_a248835 374 22 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨379, by norm_num, by norm_num, ?_⟩
    have hL : 25 ≤ A033677 375 := by
      apply lower_A033677_a248835 375 25 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨379, by norm_num, by norm_num, ?_⟩
    have hL : 47 ≤ A033677 376 := by
      apply lower_A033677_a248835 376 47 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨379, by norm_num, by norm_num, ?_⟩
    have hL : 29 ≤ A033677 377 := by
      apply lower_A033677_a248835 377 29 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨379, by norm_num, by norm_num, ?_⟩
    have hL : 21 ≤ A033677 378 := by
      apply lower_A033677_a248835 378 21 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨383, by norm_num, by norm_num, ?_⟩
    have hL : 379 ≤ A033677 379 := by
      apply lower_A033677_a248835 379 379 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨383, by norm_num, by norm_num, ?_⟩
    have hL : 20 ≤ A033677 380 := by
      apply lower_A033677_a248835 380 20 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨383, by norm_num, by norm_num, ?_⟩
    have hL : 127 ≤ A033677 381 := by
      apply lower_A033677_a248835 381 127 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨383, by norm_num, by norm_num, ?_⟩
    have hL : 191 ≤ A033677 382 := by
      apply lower_A033677_a248835 382 191 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨389, by norm_num, by norm_num, ?_⟩
    have hL : 383 ≤ A033677 383 := by
      apply lower_A033677_a248835 383 383 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨389, by norm_num, by norm_num, ?_⟩
    have hL : 24 ≤ A033677 384 := by
      apply lower_A033677_a248835 384 24 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨389, by norm_num, by norm_num, ?_⟩
    have hL : 35 ≤ A033677 385 := by
      apply lower_A033677_a248835 385 35 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨389, by norm_num, by norm_num, ?_⟩
    have hL : 193 ≤ A033677 386 := by
      apply lower_A033677_a248835 386 193 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨389, by norm_num, by norm_num, ?_⟩
    have hL : 43 ≤ A033677 387 := by
      apply lower_A033677_a248835 387 43 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨389, by norm_num, by norm_num, ?_⟩
    have hL : 97 ≤ A033677 388 := by
      apply lower_A033677_a248835 388 97 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨397, by norm_num, by norm_num, ?_⟩
    have hL : 389 ≤ A033677 389 := by
      apply lower_A033677_a248835 389 389 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨397, by norm_num, by norm_num, ?_⟩
    have hL : 26 ≤ A033677 390 := by
      apply lower_A033677_a248835 390 26 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨397, by norm_num, by norm_num, ?_⟩
    have hL : 23 ≤ A033677 391 := by
      apply lower_A033677_a248835 391 23 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨397, by norm_num, by norm_num, ?_⟩
    have hL : 28 ≤ A033677 392 := by
      apply lower_A033677_a248835 392 28 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨397, by norm_num, by norm_num, ?_⟩
    have hL : 131 ≤ A033677 393 := by
      apply lower_A033677_a248835 393 131 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨397, by norm_num, by norm_num, ?_⟩
    have hL : 197 ≤ A033677 394 := by
      apply lower_A033677_a248835 394 197 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨397, by norm_num, by norm_num, ?_⟩
    have hL : 79 ≤ A033677 395 := by
      apply lower_A033677_a248835 395 79 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨397, by norm_num, by norm_num, ?_⟩
    have hL : 22 ≤ A033677 396 := by
      apply lower_A033677_a248835 396 22 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨401, by norm_num, by norm_num, ?_⟩
    have hL : 397 ≤ A033677 397 := by
      apply lower_A033677_a248835 397 397 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨401, by norm_num, by norm_num, ?_⟩
    have hL : 199 ≤ A033677 398 := by
      apply lower_A033677_a248835 398 199 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨401, by norm_num, by norm_num, ?_⟩
    have hL : 21 ≤ A033677 399 := by
      apply lower_A033677_a248835 399 21 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨401, by norm_num, by norm_num, ?_⟩
    have hL : 20 ≤ A033677 400 := by
      apply lower_A033677_a248835 400 20 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨409, by norm_num, by norm_num, ?_⟩
    have hL : 401 ≤ A033677 401 := by
      apply lower_A033677_a248835 401 401 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨409, by norm_num, by norm_num, ?_⟩
    have hL : 67 ≤ A033677 402 := by
      apply lower_A033677_a248835 402 67 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨409, by norm_num, by norm_num, ?_⟩
    have hL : 31 ≤ A033677 403 := by
      apply lower_A033677_a248835 403 31 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨409, by norm_num, by norm_num, ?_⟩
    have hL : 101 ≤ A033677 404 := by
      apply lower_A033677_a248835 404 101 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨409, by norm_num, by norm_num, ?_⟩
    have hL : 27 ≤ A033677 405 := by
      apply lower_A033677_a248835 405 27 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨409, by norm_num, by norm_num, ?_⟩
    have hL : 29 ≤ A033677 406 := by
      apply lower_A033677_a248835 406 29 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨409, by norm_num, by norm_num, ?_⟩
    have hL : 37 ≤ A033677 407 := by
      apply lower_A033677_a248835 407 37 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨409, by norm_num, by norm_num, ?_⟩
    have hL : 24 ≤ A033677 408 := by
      apply lower_A033677_a248835 408 24 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨419, by norm_num, by norm_num, ?_⟩
    have hL : 409 ≤ A033677 409 := by
      apply lower_A033677_a248835 409 409 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨419, by norm_num, by norm_num, ?_⟩
    have hL : 41 ≤ A033677 410 := by
      apply lower_A033677_a248835 410 41 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨419, by norm_num, by norm_num, ?_⟩
    have hL : 137 ≤ A033677 411 := by
      apply lower_A033677_a248835 411 137 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨419, by norm_num, by norm_num, ?_⟩
    have hL : 103 ≤ A033677 412 := by
      apply lower_A033677_a248835 412 103 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨419, by norm_num, by norm_num, ?_⟩
    have hL : 59 ≤ A033677 413 := by
      apply lower_A033677_a248835 413 59 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨419, by norm_num, by norm_num, ?_⟩
    have hL : 23 ≤ A033677 414 := by
      apply lower_A033677_a248835 414 23 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨419, by norm_num, by norm_num, ?_⟩
    have hL : 83 ≤ A033677 415 := by
      apply lower_A033677_a248835 415 83 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨419, by norm_num, by norm_num, ?_⟩
    have hL : 26 ≤ A033677 416 := by
      apply lower_A033677_a248835 416 26 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨419, by norm_num, by norm_num, ?_⟩
    have hL : 139 ≤ A033677 417 := by
      apply lower_A033677_a248835 417 139 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨419, by norm_num, by norm_num, ?_⟩
    have hL : 22 ≤ A033677 418 := by
      apply lower_A033677_a248835 418 22 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨421, by norm_num, by norm_num, ?_⟩
    have hL : 419 ≤ A033677 419 := by
      apply lower_A033677_a248835 419 419 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨421, by norm_num, by norm_num, ?_⟩
    have hL : 21 ≤ A033677 420 := by
      apply lower_A033677_a248835 420 21 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨431, by norm_num, by norm_num, ?_⟩
    have hL : 421 ≤ A033677 421 := by
      apply lower_A033677_a248835 421 421 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨431, by norm_num, by norm_num, ?_⟩
    have hL : 211 ≤ A033677 422 := by
      apply lower_A033677_a248835 422 211 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨431, by norm_num, by norm_num, ?_⟩
    have hL : 47 ≤ A033677 423 := by
      apply lower_A033677_a248835 423 47 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨431, by norm_num, by norm_num, ?_⟩
    have hL : 53 ≤ A033677 424 := by
      apply lower_A033677_a248835 424 53 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨431, by norm_num, by norm_num, ?_⟩
    have hL : 25 ≤ A033677 425 := by
      apply lower_A033677_a248835 425 25 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨431, by norm_num, by norm_num, ?_⟩
    have hL : 71 ≤ A033677 426 := by
      apply lower_A033677_a248835 426 71 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨431, by norm_num, by norm_num, ?_⟩
    have hL : 61 ≤ A033677 427 := by
      apply lower_A033677_a248835 427 61 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨431, by norm_num, by norm_num, ?_⟩
    have hL : 107 ≤ A033677 428 := by
      apply lower_A033677_a248835 428 107 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨431, by norm_num, by norm_num, ?_⟩
    have hL : 33 ≤ A033677 429 := by
      apply lower_A033677_a248835 429 33 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨431, by norm_num, by norm_num, ?_⟩
    have hL : 43 ≤ A033677 430 := by
      apply lower_A033677_a248835 430 43 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨433, by norm_num, by norm_num, ?_⟩
    have hL : 431 ≤ A033677 431 := by
      apply lower_A033677_a248835 431 431 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨433, by norm_num, by norm_num, ?_⟩
    have hL : 24 ≤ A033677 432 := by
      apply lower_A033677_a248835 432 24 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨439, by norm_num, by norm_num, ?_⟩
    have hL : 433 ≤ A033677 433 := by
      apply lower_A033677_a248835 433 433 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨439, by norm_num, by norm_num, ?_⟩
    have hL : 31 ≤ A033677 434 := by
      apply lower_A033677_a248835 434 31 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨439, by norm_num, by norm_num, ?_⟩
    have hL : 29 ≤ A033677 435 := by
      apply lower_A033677_a248835 435 29 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨439, by norm_num, by norm_num, ?_⟩
    have hL : 109 ≤ A033677 436 := by
      apply lower_A033677_a248835 436 109 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨439, by norm_num, by norm_num, ?_⟩
    have hL : 23 ≤ A033677 437 := by
      apply lower_A033677_a248835 437 23 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨439, by norm_num, by norm_num, ?_⟩
    have hL : 73 ≤ A033677 438 := by
      apply lower_A033677_a248835 438 73 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨443, by norm_num, by norm_num, ?_⟩
    have hL : 439 ≤ A033677 439 := by
      apply lower_A033677_a248835 439 439 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨443, by norm_num, by norm_num, ?_⟩
    have hL : 22 ≤ A033677 440 := by
      apply lower_A033677_a248835 440 22 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨443, by norm_num, by norm_num, ?_⟩
    have hL : 21 ≤ A033677 441 := by
      apply lower_A033677_a248835 441 21 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨443, by norm_num, by norm_num, ?_⟩
    have hL : 26 ≤ A033677 442 := by
      apply lower_A033677_a248835 442 26 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨449, by norm_num, by norm_num, ?_⟩
    have hL : 443 ≤ A033677 443 := by
      apply lower_A033677_a248835 443 443 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨449, by norm_num, by norm_num, ?_⟩
    have hL : 37 ≤ A033677 444 := by
      apply lower_A033677_a248835 444 37 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨449, by norm_num, by norm_num, ?_⟩
    have hL : 89 ≤ A033677 445 := by
      apply lower_A033677_a248835 445 89 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨449, by norm_num, by norm_num, ?_⟩
    have hL : 223 ≤ A033677 446 := by
      apply lower_A033677_a248835 446 223 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨449, by norm_num, by norm_num, ?_⟩
    have hL : 149 ≤ A033677 447 := by
      apply lower_A033677_a248835 447 149 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨449, by norm_num, by norm_num, ?_⟩
    have hL : 28 ≤ A033677 448 := by
      apply lower_A033677_a248835 448 28 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨457, by norm_num, by norm_num, ?_⟩
    have hL : 449 ≤ A033677 449 := by
      apply lower_A033677_a248835 449 449 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨457, by norm_num, by norm_num, ?_⟩
    have hL : 25 ≤ A033677 450 := by
      apply lower_A033677_a248835 450 25 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨457, by norm_num, by norm_num, ?_⟩
    have hL : 41 ≤ A033677 451 := by
      apply lower_A033677_a248835 451 41 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨457, by norm_num, by norm_num, ?_⟩
    have hL : 113 ≤ A033677 452 := by
      apply lower_A033677_a248835 452 113 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨457, by norm_num, by norm_num, ?_⟩
    have hL : 151 ≤ A033677 453 := by
      apply lower_A033677_a248835 453 151 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨457, by norm_num, by norm_num, ?_⟩
    have hL : 227 ≤ A033677 454 := by
      apply lower_A033677_a248835 454 227 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨457, by norm_num, by norm_num, ?_⟩
    have hL : 35 ≤ A033677 455 := by
      apply lower_A033677_a248835 455 35 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨457, by norm_num, by norm_num, ?_⟩
    have hL : 24 ≤ A033677 456 := by
      apply lower_A033677_a248835 456 24 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨461, by norm_num, by norm_num, ?_⟩
    have hL : 457 ≤ A033677 457 := by
      apply lower_A033677_a248835 457 457 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨461, by norm_num, by norm_num, ?_⟩
    have hL : 229 ≤ A033677 458 := by
      apply lower_A033677_a248835 458 229 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨461, by norm_num, by norm_num, ?_⟩
    have hL : 27 ≤ A033677 459 := by
      apply lower_A033677_a248835 459 27 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨461, by norm_num, by norm_num, ?_⟩
    have hL : 23 ≤ A033677 460 := by
      apply lower_A033677_a248835 460 23 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨463, by norm_num, by norm_num, ?_⟩
    have hL : 461 ≤ A033677 461 := by
      apply lower_A033677_a248835 461 461 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨463, by norm_num, by norm_num, ?_⟩
    have hL : 22 ≤ A033677 462 := by
      apply lower_A033677_a248835 462 22 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨467, by norm_num, by norm_num, ?_⟩
    have hL : 463 ≤ A033677 463 := by
      apply lower_A033677_a248835 463 463 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨467, by norm_num, by norm_num, ?_⟩
    have hL : 29 ≤ A033677 464 := by
      apply lower_A033677_a248835 464 29 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨467, by norm_num, by norm_num, ?_⟩
    have hL : 31 ≤ A033677 465 := by
      apply lower_A033677_a248835 465 31 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨467, by norm_num, by norm_num, ?_⟩
    have hL : 233 ≤ A033677 466 := by
      apply lower_A033677_a248835 466 233 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨479, by norm_num, by norm_num, ?_⟩
    have hL : 467 ≤ A033677 467 := by
      apply lower_A033677_a248835 467 467 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨479, by norm_num, by norm_num, ?_⟩
    have hL : 26 ≤ A033677 468 := by
      apply lower_A033677_a248835 468 26 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨479, by norm_num, by norm_num, ?_⟩
    have hL : 67 ≤ A033677 469 := by
      apply lower_A033677_a248835 469 67 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨479, by norm_num, by norm_num, ?_⟩
    have hL : 47 ≤ A033677 470 := by
      apply lower_A033677_a248835 470 47 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨479, by norm_num, by norm_num, ?_⟩
    have hL : 157 ≤ A033677 471 := by
      apply lower_A033677_a248835 471 157 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨479, by norm_num, by norm_num, ?_⟩
    have hL : 59 ≤ A033677 472 := by
      apply lower_A033677_a248835 472 59 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨479, by norm_num, by norm_num, ?_⟩
    have hL : 43 ≤ A033677 473 := by
      apply lower_A033677_a248835 473 43 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨479, by norm_num, by norm_num, ?_⟩
    have hL : 79 ≤ A033677 474 := by
      apply lower_A033677_a248835 474 79 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨479, by norm_num, by norm_num, ?_⟩
    have hL : 25 ≤ A033677 475 := by
      apply lower_A033677_a248835 475 25 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨479, by norm_num, by norm_num, ?_⟩
    have hL : 28 ≤ A033677 476 := by
      apply lower_A033677_a248835 476 28 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨479, by norm_num, by norm_num, ?_⟩
    have hL : 53 ≤ A033677 477 := by
      apply lower_A033677_a248835 477 53 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨479, by norm_num, by norm_num, ?_⟩
    have hL : 239 ≤ A033677 478 := by
      apply lower_A033677_a248835 478 239 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨487, by norm_num, by norm_num, ?_⟩
    have hL : 479 ≤ A033677 479 := by
      apply lower_A033677_a248835 479 479 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨487, by norm_num, by norm_num, ?_⟩
    have hL : 24 ≤ A033677 480 := by
      apply lower_A033677_a248835 480 24 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨487, by norm_num, by norm_num, ?_⟩
    have hL : 37 ≤ A033677 481 := by
      apply lower_A033677_a248835 481 37 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨487, by norm_num, by norm_num, ?_⟩
    have hL : 241 ≤ A033677 482 := by
      apply lower_A033677_a248835 482 241 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨487, by norm_num, by norm_num, ?_⟩
    have hL : 23 ≤ A033677 483 := by
      apply lower_A033677_a248835 483 23 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨487, by norm_num, by norm_num, ?_⟩
    have hL : 22 ≤ A033677 484 := by
      apply lower_A033677_a248835 484 22 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨487, by norm_num, by norm_num, ?_⟩
    have hL : 97 ≤ A033677 485 := by
      apply lower_A033677_a248835 485 97 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨487, by norm_num, by norm_num, ?_⟩
    have hL : 27 ≤ A033677 486 := by
      apply lower_A033677_a248835 486 27 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨491, by norm_num, by norm_num, ?_⟩
    have hL : 487 ≤ A033677 487 := by
      apply lower_A033677_a248835 487 487 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨491, by norm_num, by norm_num, ?_⟩
    have hL : 61 ≤ A033677 488 := by
      apply lower_A033677_a248835 488 61 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨491, by norm_num, by norm_num, ?_⟩
    have hL : 163 ≤ A033677 489 := by
      apply lower_A033677_a248835 489 163 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨491, by norm_num, by norm_num, ?_⟩
    have hL : 35 ≤ A033677 490 := by
      apply lower_A033677_a248835 490 35 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨499, by norm_num, by norm_num, ?_⟩
    have hL : 491 ≤ A033677 491 := by
      apply lower_A033677_a248835 491 491 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨499, by norm_num, by norm_num, ?_⟩
    have hL : 41 ≤ A033677 492 := by
      apply lower_A033677_a248835 492 41 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨499, by norm_num, by norm_num, ?_⟩
    have hL : 29 ≤ A033677 493 := by
      apply lower_A033677_a248835 493 29 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨499, by norm_num, by norm_num, ?_⟩
    have hL : 26 ≤ A033677 494 := by
      apply lower_A033677_a248835 494 26 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨499, by norm_num, by norm_num, ?_⟩
    have hL : 33 ≤ A033677 495 := by
      apply lower_A033677_a248835 495 33 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨499, by norm_num, by norm_num, ?_⟩
    have hL : 31 ≤ A033677 496 := by
      apply lower_A033677_a248835 496 31 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨499, by norm_num, by norm_num, ?_⟩
    have hL : 71 ≤ A033677 497 := by
      apply lower_A033677_a248835 497 71 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨499, by norm_num, by norm_num, ?_⟩
    have hL : 83 ≤ A033677 498 := by
      apply lower_A033677_a248835 498 83 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨503, by norm_num, by norm_num, ?_⟩
    have hL : 499 ≤ A033677 499 := by
      apply lower_A033677_a248835 499 499 (by norm_num)
      decide +kernel
    unfold a
    omega
  · refine ⟨503, by norm_num, by norm_num, ?_⟩
    have hL : 25 ≤ A033677 500 := by
      apply lower_A033677_a248835 500 25 (by norm_num)
      decide +kernel
    unfold a
    omega
