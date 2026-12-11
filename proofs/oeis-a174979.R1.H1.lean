import OMAReductions.R_oeis_a174979_R1

open OMA.S_oeis_a174979

theorem oma_a174979_concat_nil (n : ℕ) (v : List ℕ) :
    concat [] n v = Nat.ofDigits 10 v.reverse + 10 ^ v.length * n ^ 3 := by
  simp only [concat, List.reverse_nil, List.append_nil, Nat.ofDigits_append,
    Nat.ofDigits_digits, List.length_reverse]

theorem oma_a174979_cubic_nil : CubicDigits [] := by
  intro x hx
  simp at hx

theorem oma_a174979_cubic_one : CubicDigits [1] := by
  intro x hx
  simp at hx
  omega

theorem oma_a174979_cubic_one_one : CubicDigits [1, 1] := by
  intro x hx
  simp at hx
  omega

theorem OMA.solution : OMA.R_oeis_a174979_R1.H1 := by
  intro n h1 h6
  interval_cases n
  · refine ⟨[], [1], oma_a174979_cubic_nil, oma_a174979_cubic_one, ?_⟩
    have h : concat [] 1 [1] = 11 := by
      rw [oma_a174979_concat_nil]; norm_num [Nat.ofDigits_cons]
    rw [h]; norm_num
  · refine ⟨[], [1, 1], oma_a174979_cubic_nil, oma_a174979_cubic_one_one, ?_⟩
    have h : concat [] 2 [1, 1] = 811 := by
      rw [oma_a174979_concat_nil]; norm_num [Nat.ofDigits_cons]
    rw [h]; norm_num
  · refine ⟨[], [1], oma_a174979_cubic_nil, oma_a174979_cubic_one, ?_⟩
    have h : concat [] 3 [1] = 271 := by
      rw [oma_a174979_concat_nil]; norm_num [Nat.ofDigits_cons]
    rw [h]; norm_num
  · refine ⟨[], [1], oma_a174979_cubic_nil, oma_a174979_cubic_one, ?_⟩
    have h : concat [] 4 [1] = 641 := by
      rw [oma_a174979_concat_nil]; norm_num [Nat.ofDigits_cons]
    rw [h]; norm_num
  · refine ⟨[], [1, 1], oma_a174979_cubic_nil, oma_a174979_cubic_one_one, ?_⟩
    have h : concat [] 5 [1, 1] = 12511 := by
      rw [oma_a174979_concat_nil]; norm_num [Nat.ofDigits_cons]
    rw [h]; norm_num
  · refine ⟨[], [1], oma_a174979_cubic_nil, oma_a174979_cubic_one, ?_⟩
    have h : concat [] 6 [1] = 2161 := by
      rw [oma_a174979_concat_nil]; norm_num [Nat.ofDigits_cons]
    rw [h]; norm_num
