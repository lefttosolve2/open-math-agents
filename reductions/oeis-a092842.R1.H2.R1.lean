import OMAReductions.R_oeis_a092842_R1

/-!
Reduction of step oeis-a092842.R1.H2: the range 100 < n <= 200 and the tail n > 200.

The parent reduction splits the claim at n = 100.  This file pushes the finite part to 200: the
sequence `b` is evaluated explicitly for the first 225 terms (the kernel checks every greedy choice),
and every n with 100 < n <= 200 is exhibited at an explicit position.

* H1: the claim for 100 < n <= 200, proved here by kernel computation on the explicit prefix.
* H2: the claim for n > 200.

The remaining hypothesis H2 is the open tail of the conjecture: every positive integer occurs in
A073666.  Nothing is assumed about it beyond its statement.
-/

namespace OMA.R_oeis_a092842_R1_H2_R1

open OMA.S_oeis_a092842

/-- The first 225 terms of A073666, as computed by the greedy rule. -/
private def P : List ℕ := [1, 2, 3, 4, 7, 6, 5, 8, 9, 12, 13, 10, 15, 14, 17, 18, 11, 30, 19, 22, 16, 21, 20, 23, 26, 33, 34, 27, 28, 24, 25, 42, 31, 36, 32, 29, 38, 39, 48, 37, 40, 43, 46, 51, 50, 45, 52, 49, 54, 44, 47, 56, 41, 62, 59, 60, 53, 66, 35, 68, 57, 58, 55, 70, 61, 76, 63, 74, 69, 72, 71, 98, 75, 64, 67, 78, 77, 84, 73, 82, 85, 88, 81, 80, 87, 94, 90, 65, 86, 95, 92, 99, 100, 79, 102, 83, 114, 97, 108, 89, 104, 119, 120, 93, 96, 91, 112, 111, 110, 105, 106, 127, 124, 118, 117, 134, 122, 101, 116, 107, 128, 125, 146, 123, 130, 115, 136, 103, 126, 132, 109, 154, 129, 140, 131, 152, 135, 144, 113, 162, 121, 138, 139, 142, 141, 156, 133, 166, 145, 150, 137, 158, 147, 148, 151, 178, 157, 160, 153, 172, 183, 164, 165, 170, 159, 168, 149, 180, 143, 176, 155, 182, 161, 186, 163, 190, 171, 192, 174, 167, 188, 185, 210, 169, 208, 181, 198, 175, 196, 177, 184, 204, 187, 220, 193, 232, 201, 222, 189, 218, 179, 200, 191, 212, 173, 194, 195, 226, 216, 202, 205, 240, 207, 206, 197, 224, 209, 228, 211, 246, 203, 230, 213, 234, 199]

/-- The 100 positions of 101, ..., 200 in `b`. -/
private def posL : List ℕ := [118, 95, 128, 101, 110, 111, 120, 99, 131, 109, 108, 107, 139, 97, 126, 119, 115, 114, 102, 103, 141, 117, 124, 113, 122, 129, 112, 121, 133, 125, 135, 130, 147, 116, 137, 127, 151, 142, 143, 134, 145, 144, 169, 138, 149, 123, 153, 154, 167, 150, 155, 136, 159, 132, 171, 146, 157, 152, 165, 158, 173, 140, 175, 162, 163, 148, 180, 166, 184, 164, 177, 160, 205, 179, 188, 170, 190, 156, 201, 168, 186, 172, 161, 191, 182, 174, 193, 181, 199, 176, 203, 178, 195, 206, 207, 189, 215, 187, 225, 202]

/-- One greedy step of `pre`: if `m` is admissible and every unused `j < m` is not, then `pre` appends `m`. -/
lemma pre_succ {k : ℕ} {P : List ℕ} (hP : pre k = P) {L m : ℕ}
    (hL : P.getLastD 1 = L)
    (hpos : 0 < m) (hnot : m ∉ P) (hprime : (L * m + 1).Prime)
    (hmin : ∀ j < m, j ∉ P → ¬ (L * j + 1).Prime) :
    pre (k + 1) = P ++ [m] := by
  have hp : pre (k + 1) = pre k ++ [sInf {x : ℕ | 0 < x ∧ x ∉ pre k ∧ (((pre k).getLastD 1) * x + 1).Prime}] := rfl
  rw [hp, hP, hL]
  have hS : m ∈ {x : ℕ | 0 < x ∧ x ∉ P ∧ (L * x + 1).Prime} := ⟨hpos, hnot, hprime⟩
  have hne : {x : ℕ | 0 < x ∧ x ∉ P ∧ (L * x + 1).Prime}.Nonempty := ⟨m, hS⟩
  have hle : sInf {x : ℕ | 0 < x ∧ x ∉ P ∧ (L * x + 1).Prime} ≤ m := Nat.sInf_le hS
  have hin : sInf {x : ℕ | 0 < x ∧ x ∉ P ∧ (L * x + 1).Prime} ∈ {x : ℕ | 0 < x ∧ x ∉ P ∧ (L * x + 1).Prime} := Nat.sInf_mem hne
  have heq : sInf {x : ℕ | 0 < x ∧ x ∉ P ∧ (L * x + 1).Prime} = m := by
    rcases lt_or_eq_of_le hle with h | h
    · exact absurd hin.2.2 (hmin _ h hin.2.1)
    · exact h
  rw [heq]

lemma not_prime_of_dvd {q n : ℕ} (h1 : 1 < q) (h2 : q ∣ n) (h3 : q < n) : ¬ n.Prime := by
  intro hp
  have h4 := hp.eq_one_or_self_of_dvd q h2
  omega

private lemma s0 : pre 0 = P.take 1 := by
  rw [show pre 0 = [1] from rfl]
  decide
set_option maxRecDepth 20000 in
private lemma s1 : pre 1 = P.take 2 := by
  have hL : (P.take 1).getLastD 1 = 1 := by decide
  have hp : (1 * 2 + 1).Prime := by norm_num
  have hn : 2 ∉ P.take 1 := by decide
  have hpos : 0 < 2 := by norm_num
  have hm : ∀ j, j < 2 → j ∉ P.take 1 → ¬ (1 * j + 1).Prime := by
    have hcov : ∀ j, j < 2 → (j ∈ P.take 1 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 0) s0 hL hpos hn hp hm
  have e : P.take 1 ++ [2] = P.take 2 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s2 : pre 2 = P.take 3 := by
  have hL : (P.take 2).getLastD 1 = 2 := by decide
  have hp : (2 * 3 + 1).Prime := by norm_num
  have hn : 3 ∉ P.take 2 := by decide
  have hpos : 0 < 3 := by norm_num
  have hm : ∀ j, j < 3 → j ∉ P.take 2 → ¬ (2 * j + 1).Prime := by
    have hcov : ∀ j, j < 3 → (j ∈ P.take 2 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 1) s1 hL hpos hn hp hm
  have e : P.take 2 ++ [3] = P.take 3 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s3 : pre 3 = P.take 4 := by
  have hL : (P.take 3).getLastD 1 = 3 := by decide
  have hp : (3 * 4 + 1).Prime := by norm_num
  have hn : 4 ∉ P.take 3 := by decide
  have hpos : 0 < 4 := by norm_num
  have hm : ∀ j, j < 4 → j ∉ P.take 3 → ¬ (3 * j + 1).Prime := by
    have hcov : ∀ j, j < 4 → (j ∈ P.take 3 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 2) s2 hL hpos hn hp hm
  have e : P.take 3 ++ [4] = P.take 4 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s4 : pre 4 = P.take 5 := by
  have hL : (P.take 4).getLastD 1 = 4 := by decide
  have hp : (4 * 7 + 1).Prime := by norm_num
  have hn : 7 ∉ P.take 4 := by decide
  have hpos : 0 < 7 := by norm_num
  have hm : ∀ j, j < 7 → j ∉ P.take 4 → ¬ (4 * j + 1).Prime := by
    have hcov : ∀ j, j < 7 → (j ∈ P.take 4 ∨ j ∈ [0, 5, 6]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨7, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨5, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 3) s3 hL hpos hn hp hm
  have e : P.take 4 ++ [7] = P.take 5 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s5 : pre 5 = P.take 6 := by
  have hL : (P.take 5).getLastD 1 = 7 := by decide
  have hp : (7 * 6 + 1).Prime := by norm_num
  have hn : 6 ∉ P.take 5 := by decide
  have hpos : 0 < 6 := by norm_num
  have hm : ∀ j, j < 6 → j ∉ P.take 5 → ¬ (7 * j + 1).Prime := by
    have hcov : ∀ j, j < 6 → (j ∈ P.take 5 ∨ j ∈ [0, 5]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨18, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 4) s4 hL hpos hn hp hm
  have e : P.take 5 ++ [6] = P.take 6 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s6 : pre 6 = P.take 7 := by
  have hL : (P.take 6).getLastD 1 = 6 := by decide
  have hp : (6 * 5 + 1).Prime := by norm_num
  have hn : 5 ∉ P.take 6 := by decide
  have hpos : 0 < 5 := by norm_num
  have hm : ∀ j, j < 5 → j ∉ P.take 6 → ¬ (6 * j + 1).Prime := by
    have hcov : ∀ j, j < 5 → (j ∈ P.take 6 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 5) s5 hL hpos hn hp hm
  have e : P.take 6 ++ [5] = P.take 7 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s7 : pre 7 = P.take 8 := by
  have hL : (P.take 7).getLastD 1 = 5 := by decide
  have hp : (5 * 8 + 1).Prime := by norm_num
  have hn : 8 ∉ P.take 7 := by decide
  have hpos : 0 < 8 := by norm_num
  have hm : ∀ j, j < 8 → j ∉ P.take 7 → ¬ (5 * j + 1).Prime := by
    have hcov : ∀ j, j < 8 → (j ∈ P.take 7 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 6) s6 hL hpos hn hp hm
  have e : P.take 7 ++ [8] = P.take 8 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s8 : pre 8 = P.take 9 := by
  have hL : (P.take 8).getLastD 1 = 8 := by decide
  have hp : (8 * 9 + 1).Prime := by norm_num
  have hn : 9 ∉ P.take 8 := by decide
  have hpos : 0 < 9 := by norm_num
  have hm : ∀ j, j < 9 → j ∉ P.take 8 → ¬ (8 * j + 1).Prime := by
    have hcov : ∀ j, j < 9 → (j ∈ P.take 8 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 7) s7 hL hpos hn hp hm
  have e : P.take 8 ++ [9] = P.take 9 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s9 : pre 9 = P.take 10 := by
  have hL : (P.take 9).getLastD 1 = 9 := by decide
  have hp : (9 * 12 + 1).Prime := by norm_num
  have hn : 12 ∉ P.take 9 := by decide
  have hpos : 0 < 12 := by norm_num
  have hm : ∀ j, j < 12 → j ∉ P.take 9 → ¬ (9 * j + 1).Prime := by
    have hcov : ∀ j, j < 12 → (j ∈ P.take 9 ∨ j ∈ [0, 10, 11]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨13, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨50, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 8) s8 hL hpos hn hp hm
  have e : P.take 9 ++ [12] = P.take 10 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s10 : pre 10 = P.take 11 := by
  have hL : (P.take 10).getLastD 1 = 12 := by decide
  have hp : (12 * 13 + 1).Prime := by norm_num
  have hn : 13 ∉ P.take 10 := by decide
  have hpos : 0 < 13 := by norm_num
  have hm : ∀ j, j < 13 → j ∉ P.take 10 → ¬ (12 * j + 1).Prime := by
    have hcov : ∀ j, j < 13 → (j ∈ P.take 10 ∨ j ∈ [0, 10, 11]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 11) (by norm_num) ⟨11, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨19, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 9) s9 hL hpos hn hp hm
  have e : P.take 10 ++ [13] = P.take 11 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s11 : pre 11 = P.take 12 := by
  have hL : (P.take 11).getLastD 1 = 13 := by decide
  have hp : (13 * 10 + 1).Prime := by norm_num
  have hn : 10 ∉ P.take 11 := by decide
  have hpos : 0 < 10 := by norm_num
  have hm : ∀ j, j < 10 → j ∉ P.take 11 → ¬ (13 * j + 1).Prime := by
    have hcov : ∀ j, j < 10 → (j ∈ P.take 11 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 10) s10 hL hpos hn hp hm
  have e : P.take 11 ++ [10] = P.take 12 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s12 : pre 12 = P.take 13 := by
  have hL : (P.take 12).getLastD 1 = 10 := by decide
  have hp : (10 * 15 + 1).Prime := by norm_num
  have hn : 15 ∉ P.take 12 := by decide
  have hpos : 0 < 15 := by norm_num
  have hm : ∀ j, j < 15 → j ∉ P.take 12 → ¬ (10 * j + 1).Prime := by
    have hcov : ∀ j, j < 15 → (j ∈ P.take 12 ∨ j ∈ [0, 11, 14]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨37, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨47, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 11) s11 hL hpos hn hp hm
  have e : P.take 12 ++ [15] = P.take 13 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s13 : pre 13 = P.take 14 := by
  have hL : (P.take 13).getLastD 1 = 15 := by decide
  have hp : (15 * 14 + 1).Prime := by norm_num
  have hn : 14 ∉ P.take 13 := by decide
  have hpos : 0 < 14 := by norm_num
  have hm : ∀ j, j < 14 → j ∉ P.take 13 → ¬ (15 * j + 1).Prime := by
    have hcov : ∀ j, j < 14 → (j ∈ P.take 13 ∨ j ∈ [0, 11]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨83, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 12) s12 hL hpos hn hp hm
  have e : P.take 13 ++ [14] = P.take 14 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s14 : pre 14 = P.take 15 := by
  have hL : (P.take 14).getLastD 1 = 14 := by decide
  have hp : (14 * 17 + 1).Prime := by norm_num
  have hn : 17 ∉ P.take 14 := by decide
  have hpos : 0 < 17 := by norm_num
  have hm : ∀ j, j < 17 → j ∉ P.take 14 → ¬ (14 * j + 1).Prime := by
    have hcov : ∀ j, j < 17 → (j ∈ P.take 14 ∨ j ∈ [0, 11, 16]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨31, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨75, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 13) s13 hL hpos hn hp hm
  have e : P.take 14 ++ [17] = P.take 15 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s15 : pre 15 = P.take 16 := by
  have hL : (P.take 15).getLastD 1 = 17 := by decide
  have hp : (17 * 18 + 1).Prime := by norm_num
  have hn : 18 ∉ P.take 15 := by decide
  have hpos : 0 < 18 := by norm_num
  have hm : ∀ j, j < 18 → j ∉ P.take 15 → ¬ (17 * j + 1).Prime := by
    have hcov : ∀ j, j < 18 → (j ∈ P.take 15 ∨ j ∈ [0, 11, 16]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨94, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨91, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 14) s14 hL hpos hn hp hm
  have e : P.take 15 ++ [18] = P.take 16 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s16 : pre 16 = P.take 17 := by
  have hL : (P.take 16).getLastD 1 = 18 := by decide
  have hp : (18 * 11 + 1).Prime := by norm_num
  have hn : 11 ∉ P.take 16 := by decide
  have hpos : 0 < 11 := by norm_num
  have hm : ∀ j, j < 11 → j ∉ P.take 16 → ¬ (18 * j + 1).Prime := by
    have hcov : ∀ j, j < 11 → (j ∈ P.take 16 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 15) s15 hL hpos hn hp hm
  have e : P.take 16 ++ [11] = P.take 17 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s17 : pre 17 = P.take 18 := by
  have hL : (P.take 17).getLastD 1 = 11 := by decide
  have hp : (11 * 30 + 1).Prime := by norm_num
  have hn : 30 ∉ P.take 17 := by decide
  have hpos : 0 < 30 := by norm_num
  have hm : ∀ j, j < 30 → j ∉ P.take 17 → ¬ (11 * j + 1).Prime := by
    have hcov : ∀ j, j < 30 → (j ∈ P.take 17 ∨ j ∈ [0, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨59, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨105, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 13) (by norm_num) ⟨17, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨116, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨81, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨127, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨53, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨138, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨41, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨149, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨103, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨160, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 16) s16 hL hpos hn hp hm
  have e : P.take 17 ++ [30] = P.take 18 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s18 : pre 18 = P.take 19 := by
  have hL : (P.take 18).getLastD 1 = 30 := by decide
  have hp : (30 * 19 + 1).Prime := by norm_num
  have hn : 19 ∉ P.take 18 := by decide
  have hpos : 0 < 19 := by norm_num
  have hm : ∀ j, j < 19 → j ∉ P.take 18 → ¬ (30 * j + 1).Prime := by
    have hcov : ∀ j, j < 19 → (j ∈ P.take 18 ∨ j ∈ [0, 16]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 13) (by norm_num) ⟨37, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 17) s17 hL hpos hn hp hm
  have e : P.take 18 ++ [19] = P.take 19 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s19 : pre 19 = P.take 20 := by
  have hL : (P.take 19).getLastD 1 = 19 := by decide
  have hp : (19 * 22 + 1).Prime := by norm_num
  have hn : 22 ∉ P.take 19 := by decide
  have hpos : 0 < 22 := by norm_num
  have hm : ∀ j, j < 22 → j ∉ P.take 19 → ¬ (19 * j + 1).Prime := by
    have hcov : ∀ j, j < 22 → (j ∈ P.take 19 ∨ j ∈ [0, 16, 20, 21]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨61, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨127, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨200, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 18) s18 hL hpos hn hp hm
  have e : P.take 19 ++ [22] = P.take 20 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s20 : pre 20 = P.take 21 := by
  have hL : (P.take 20).getLastD 1 = 22 := by decide
  have hp : (22 * 16 + 1).Prime := by norm_num
  have hn : 16 ∉ P.take 20 := by decide
  have hpos : 0 < 16 := by norm_num
  have hm : ∀ j, j < 16 → j ∉ P.take 20 → ¬ (22 * j + 1).Prime := by
    have hcov : ∀ j, j < 16 → (j ∈ P.take 20 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 19) s19 hL hpos hn hp hm
  have e : P.take 20 ++ [16] = P.take 21 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s21 : pre 21 = P.take 22 := by
  have hL : (P.take 21).getLastD 1 = 16 := by decide
  have hp : (16 * 21 + 1).Prime := by norm_num
  have hn : 21 ∉ P.take 21 := by decide
  have hpos : 0 < 21 := by norm_num
  have hm : ∀ j, j < 21 → j ∉ P.take 21 → ¬ (16 * j + 1).Prime := by
    have hcov : ∀ j, j < 21 → (j ∈ P.take 21 ∨ j ∈ [0, 20]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨107, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 20) s20 hL hpos hn hp hm
  have e : P.take 21 ++ [21] = P.take 22 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s22 : pre 22 = P.take 23 := by
  have hL : (P.take 22).getLastD 1 = 21 := by decide
  have hp : (21 * 20 + 1).Prime := by norm_num
  have hn : 20 ∉ P.take 22 := by decide
  have hpos : 0 < 20 := by norm_num
  have hm : ∀ j, j < 20 → j ∉ P.take 22 → ¬ (21 * j + 1).Prime := by
    have hcov : ∀ j, j < 20 → (j ∈ P.take 22 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 21) s21 hL hpos hn hp hm
  have e : P.take 22 ++ [20] = P.take 23 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s23 : pre 23 = P.take 24 := by
  have hL : (P.take 23).getLastD 1 = 20 := by decide
  have hp : (20 * 23 + 1).Prime := by norm_num
  have hn : 23 ∉ P.take 23 := by decide
  have hpos : 0 < 23 := by norm_num
  have hm : ∀ j, j < 23 → j ∉ P.take 23 → ¬ (20 * j + 1).Prime := by
    have hcov : ∀ j, j < 23 → (j ∈ P.take 23 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 22) s22 hL hpos hn hp hm
  have e : P.take 23 ++ [23] = P.take 24 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s24 : pre 24 = P.take 25 := by
  have hL : (P.take 24).getLastD 1 = 23 := by decide
  have hp : (23 * 26 + 1).Prime := by norm_num
  have hn : 26 ∉ P.take 24 := by decide
  have hpos : 0 < 26 := by norm_num
  have hm : ∀ j, j < 26 → j ∉ P.take 24 → ¬ (23 * j + 1).Prime := by
    have hcov : ∀ j, j < 26 → (j ∈ P.take 24 ∨ j ∈ [0, 24, 25]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨79, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨288, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 23) s23 hL hpos hn hp hm
  have e : P.take 24 ++ [26] = P.take 25 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s25 : pre 25 = P.take 26 := by
  have hL : (P.take 25).getLastD 1 = 26 := by decide
  have hp : (26 * 33 + 1).Prime := by norm_num
  have hn : 33 ∉ P.take 25 := by decide
  have hpos : 0 < 33 := by norm_num
  have hm : ∀ j, j < 33 → j ∉ P.take 25 → ¬ (26 * j + 1).Prime := by
    have hcov : ∀ j, j < 33 → (j ∈ P.take 25 ∨ j ∈ [0, 24, 25, 27, 28, 29, 31, 32]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨125, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨217, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 19) (by norm_num) ⟨37, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨243, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨151, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨269, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨119, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 24) s24 hL hpos hn hp hm
  have e : P.take 25 ++ [33] = P.take 26 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s26 : pre 26 = P.take 27 := by
  have hL : (P.take 26).getLastD 1 = 33 := by decide
  have hp : (33 * 34 + 1).Prime := by norm_num
  have hn : 34 ∉ P.take 26 := by decide
  have hpos : 0 < 34 := by norm_num
  have hm : ∀ j, j < 34 → j ∉ P.take 26 → ¬ (33 * j + 1).Prime := by
    have hcov : ∀ j, j < 34 → (j ∈ P.take 26 ∨ j ∈ [0, 24, 25, 27, 28, 29, 31, 32]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 13) (by norm_num) ⟨61, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨413, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨446, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨185, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨479, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨512, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨151, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 25) s25 hL hpos hn hp hm
  have e : P.take 26 ++ [34] = P.take 27 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s27 : pre 27 = P.take 28 := by
  have hL : (P.take 27).getLastD 1 = 34 := by decide
  have hp : (34 * 27 + 1).Prime := by norm_num
  have hn : 27 ∉ P.take 27 := by decide
  have hpos : 0 < 27 := by norm_num
  have hm : ∀ j, j < 27 → j ∉ P.take 27 → ¬ (34 * j + 1).Prime := by
    have hcov : ∀ j, j < 27 → (j ∈ P.take 27 ∨ j ∈ [0, 24, 25]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 19) (by norm_num) ⟨43, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 23) (by norm_num) ⟨37, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 26) s26 hL hpos hn hp hm
  have e : P.take 27 ++ [27] = P.take 28 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s28 : pre 28 = P.take 29 := by
  have hL : (P.take 28).getLastD 1 = 27 := by decide
  have hp : (27 * 28 + 1).Prime := by norm_num
  have hn : 28 ∉ P.take 28 := by decide
  have hpos : 0 < 28 := by norm_num
  have hm : ∀ j, j < 28 → j ∉ P.take 28 → ¬ (27 * j + 1).Prime := by
    have hcov : ∀ j, j < 28 → (j ∈ P.take 28 ∨ j ∈ [0, 24, 25]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 11) (by norm_num) ⟨59, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨338, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 27) s27 hL hpos hn hp hm
  have e : P.take 28 ++ [28] = P.take 29 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s29 : pre 29 = P.take 30 := by
  have hL : (P.take 29).getLastD 1 = 28 := by decide
  have hp : (28 * 24 + 1).Prime := by norm_num
  have hn : 24 ∉ P.take 29 := by decide
  have hpos : 0 < 24 := by norm_num
  have hm : ∀ j, j < 24 → j ∉ P.take 29 → ¬ (28 * j + 1).Prime := by
    have hcov : ∀ j, j < 24 → (j ∈ P.take 29 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 28) s28 hL hpos hn hp hm
  have e : P.take 29 ++ [24] = P.take 30 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s30 : pre 30 = P.take 31 := by
  have hL : (P.take 30).getLastD 1 = 24 := by decide
  have hp : (24 * 25 + 1).Prime := by norm_num
  have hn : 25 ∉ P.take 30 := by decide
  have hpos : 0 < 25 := by norm_num
  have hm : ∀ j, j < 25 → j ∉ P.take 30 → ¬ (24 * j + 1).Prime := by
    have hcov : ∀ j, j < 25 → (j ∈ P.take 30 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 29) s29 hL hpos hn hp hm
  have e : P.take 30 ++ [25] = P.take 31 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s31 : pre 31 = P.take 32 := by
  have hL : (P.take 31).getLastD 1 = 25 := by decide
  have hp : (25 * 42 + 1).Prime := by norm_num
  have hn : 42 ∉ P.take 31 := by decide
  have hpos : 0 < 42 := by norm_num
  have hm : ∀ j, j < 42 → j ∉ P.take 31 → ¬ (25 * j + 1).Prime := by
    have hcov : ∀ j, j < 42 → (j ∈ P.take 31 ∨ j ∈ [0, 29, 31, 32, 35, 36, 37, 38, 39, 40, 41]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨363, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨388, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨267, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨438, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 17) (by norm_num) ⟨53, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨463, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨317, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨488, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨143, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨513, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 30) s30 hL hpos hn hp hm
  have e : P.take 31 ++ [42] = P.take 32 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s32 : pre 32 = P.take 33 := by
  have hL : (P.take 32).getLastD 1 = 42 := by decide
  have hp : (42 * 31 + 1).Prime := by norm_num
  have hn : 31 ∉ P.take 32 := by decide
  have hpos : 0 < 31 := by norm_num
  have hm : ∀ j, j < 31 → j ∉ P.take 32 → ¬ (42 * j + 1).Prime := by
    have hcov : ∀ j, j < 31 → (j ∈ P.take 32 ∨ j ∈ [0, 29]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 23) (by norm_num) ⟨53, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 31) s31 hL hpos hn hp hm
  have e : P.take 32 ++ [31] = P.take 33 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s33 : pre 33 = P.take 34 := by
  have hL : (P.take 33).getLastD 1 = 31 := by decide
  have hp : (31 * 36 + 1).Prime := by norm_num
  have hn : 36 ∉ P.take 33 := by decide
  have hpos : 0 < 36 := by norm_num
  have hm : ∀ j, j < 36 → j ∉ P.take 33 → ¬ (31 * j + 1).Prime := by
    have hcov : ∀ j, j < 36 → (j ∈ P.take 33 ∨ j ∈ [0, 29, 32, 35]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨450, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨331, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨543, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 32) s32 hL hpos hn hp hm
  have e : P.take 33 ++ [36] = P.take 34 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s34 : pre 34 = P.take 35 := by
  have hL : (P.take 34).getLastD 1 = 36 := by decide
  have hp : (36 * 32 + 1).Prime := by norm_num
  have hn : 32 ∉ P.take 34 := by decide
  have hpos : 0 < 32 := by norm_num
  have hm : ∀ j, j < 32 → j ∉ P.take 34 → ¬ (36 * j + 1).Prime := by
    have hcov : ∀ j, j < 32 → (j ∈ P.take 34 ∨ j ∈ [0, 29]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨209, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 33) s33 hL hpos hn hp hm
  have e : P.take 34 ++ [32] = P.take 35 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s35 : pre 35 = P.take 36 := by
  have hL : (P.take 35).getLastD 1 = 32 := by decide
  have hp : (32 * 29 + 1).Prime := by norm_num
  have hn : 29 ∉ P.take 35 := by decide
  have hpos : 0 < 29 := by norm_num
  have hm : ∀ j, j < 29 → j ∉ P.take 35 → ¬ (32 * j + 1).Prime := by
    have hcov : ∀ j, j < 29 → (j ∈ P.take 35 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 34) s34 hL hpos hn hp hm
  have e : P.take 35 ++ [29] = P.take 36 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s36 : pre 36 = P.take 37 := by
  have hL : (P.take 36).getLastD 1 = 29 := by decide
  have hp : (29 * 38 + 1).Prime := by norm_num
  have hn : 38 ∉ P.take 36 := by decide
  have hpos : 0 < 38 := by norm_num
  have hm : ∀ j, j < 38 → j ∉ P.take 36 → ¬ (29 * j + 1).Prime := by
    have hcov : ∀ j, j < 38 → (j ∈ P.take 36 ∨ j ∈ [0, 35, 37]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨508, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨537, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 35) s35 hL hpos hn hp hm
  have e : P.take 36 ++ [38] = P.take 37 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s37 : pre 37 = P.take 38 := by
  have hL : (P.take 37).getLastD 1 = 38 := by decide
  have hp : (38 * 39 + 1).Prime := by norm_num
  have hn : 39 ∉ P.take 37 := by decide
  have hpos : 0 < 39 := by norm_num
  have hm : ∀ j, j < 39 → j ∉ P.take 37 → ¬ (38 * j + 1).Prime := by
    have hcov : ∀ j, j < 39 → (j ∈ P.take 37 ∨ j ∈ [0, 35, 37]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 11) (by norm_num) ⟨121, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨469, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 36) s36 hL hpos hn hp hm
  have e : P.take 37 ++ [39] = P.take 38 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s38 : pre 38 = P.take 39 := by
  have hL : (P.take 38).getLastD 1 = 39 := by decide
  have hp : (39 * 48 + 1).Prime := by norm_num
  have hn : 48 ∉ P.take 38 := by decide
  have hpos : 0 < 48 := by norm_num
  have hm : ∀ j, j < 48 → j ∉ P.take 38 → ¬ (39 * j + 1).Prime := by
    have hcov : ∀ j, j < 48 → (j ∈ P.take 38 ∨ j ∈ [0, 35, 37, 40, 41, 43, 44, 45, 46, 47]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨683, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨722, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨223, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨800, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨839, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 17) (by norm_num) ⟨101, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨878, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨359, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨917, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 37) s37 hL hpos hn hp hm
  have e : P.take 38 ++ [48] = P.take 39 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s39 : pre 39 = P.take 40 := by
  have hL : (P.take 39).getLastD 1 = 48 := by decide
  have hp : (48 * 37 + 1).Prime := by norm_num
  have hn : 37 ∉ P.take 39 := by decide
  have hpos : 0 < 37 := by norm_num
  have hm : ∀ j, j < 37 → j ∉ P.take 39 → ¬ (48 * j + 1).Prime := by
    have hcov : ∀ j, j < 37 → (j ∈ P.take 39 ∨ j ∈ [0, 35]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 41) (by norm_num) ⟨41, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 38) s38 hL hpos hn hp hm
  have e : P.take 39 ++ [37] = P.take 40 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s40 : pre 40 = P.take 41 := by
  have hL : (P.take 40).getLastD 1 = 37 := by decide
  have hp : (37 * 40 + 1).Prime := by norm_num
  have hn : 40 ∉ P.take 40 := by decide
  have hpos : 0 < 40 := by norm_num
  have hm : ∀ j, j < 40 → j ∉ P.take 40 → ¬ (37 * j + 1).Prime := by
    have hcov : ∀ j, j < 40 → (j ∈ P.take 40 ∨ j ∈ [0, 35]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨648, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 39) s39 hL hpos hn hp hm
  have e : P.take 40 ++ [40] = P.take 41 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s41 : pre 41 = P.take 42 := by
  have hL : (P.take 41).getLastD 1 = 40 := by decide
  have hp : (40 * 43 + 1).Prime := by norm_num
  have hn : 43 ∉ P.take 41 := by decide
  have hpos : 0 < 43 := by norm_num
  have hm : ∀ j, j < 43 → j ∉ P.take 41 → ¬ (40 * j + 1).Prime := by
    have hcov : ∀ j, j < 43 → (j ∈ P.take 41 ∨ j ∈ [0, 35, 41]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨467, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨547, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 40) s40 hL hpos hn hp hm
  have e : P.take 41 ++ [43] = P.take 42 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s42 : pre 42 = P.take 43 := by
  have hL : (P.take 42).getLastD 1 = 43 := by decide
  have hp : (43 * 46 + 1).Prime := by norm_num
  have hn : 46 ∉ P.take 42 := by decide
  have hpos : 0 < 46 := by norm_num
  have hm : ∀ j, j < 46 → j ∉ P.take 42 → ¬ (43 * j + 1).Prime := by
    have hcov : ∀ j, j < 46 → (j ∈ P.take 42 ∨ j ∈ [0, 35, 41, 44, 45]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨753, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨882, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨631, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨968, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 41) s41 hL hpos hn hp hm
  have e : P.take 42 ++ [46] = P.take 43 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s43 : pre 43 = P.take 44 := by
  have hL : (P.take 43).getLastD 1 = 46 := by decide
  have hp : (46 * 51 + 1).Prime := by norm_num
  have hn : 51 ∉ P.take 43 := by decide
  have hpos : 0 < 51 := by norm_num
  have hm : ∀ j, j < 51 → j ∉ P.take 43 → ¬ (46 * j + 1).Prime := by
    have hcov : ∀ j, j < 51 → (j ∈ P.take 43 ∨ j ∈ [0, 35, 41, 44, 45, 47, 49, 50]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨537, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨629, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨675, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 19) (by norm_num) ⟨109, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨721, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨451, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨767, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 42) s42 hL hpos hn hp hm
  have e : P.take 43 ++ [51] = P.take 44 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s44 : pre 44 = P.take 45 := by
  have hL : (P.take 44).getLastD 1 = 51 := by decide
  have hp : (51 * 50 + 1).Prime := by norm_num
  have hn : 50 ∉ P.take 44 := by decide
  have hpos : 0 < 50 := by norm_num
  have hm : ∀ j, j < 50 → j ∉ P.take 44 → ¬ (51 * j + 1).Prime := by
    have hcov : ∀ j, j < 50 → (j ∈ P.take 44 ∨ j ∈ [0, 35, 41, 44, 45, 47, 49]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨893, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1046, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨449, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1148, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1199, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1250, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 43) s43 hL hpos hn hp hm
  have e : P.take 44 ++ [50] = P.take 45 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s45 : pre 45 = P.take 46 := by
  have hL : (P.take 45).getLastD 1 = 50 := by decide
  have hp : (50 * 45 + 1).Prime := by norm_num
  have hn : 45 ∉ P.take 45 := by decide
  have hpos : 0 < 45 := by norm_num
  have hm : ∀ j, j < 45 → j ∉ P.take 45 → ¬ (50 * j + 1).Prime := by
    have hcov : ∀ j, j < 45 → (j ∈ P.take 45 ∨ j ∈ [0, 35, 41, 44]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 17) (by norm_num) ⟨103, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨293, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 31) (by norm_num) ⟨71, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 44) s44 hL hpos hn hp hm
  have e : P.take 45 ++ [45] = P.take 46 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s46 : pre 46 = P.take 47 := by
  have hL : (P.take 46).getLastD 1 = 45 := by decide
  have hp : (45 * 52 + 1).Prime := by norm_num
  have hn : 52 ∉ P.take 46 := by decide
  have hpos : 0 < 52 := by norm_num
  have hm : ∀ j, j < 52 → j ∉ P.take 46 → ¬ (45 * j + 1).Prime := by
    have hcov : ∀ j, j < 52 → (j ∈ P.take 46 ∨ j ∈ [0, 35, 41, 44, 47, 49]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨788, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨923, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨283, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1058, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1103, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 45) s45 hL hpos hn hp hm
  have e : P.take 46 ++ [52] = P.take 47 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s47 : pre 47 = P.take 48 := by
  have hL : (P.take 47).getLastD 1 = 52 := by decide
  have hp : (52 * 49 + 1).Prime := by norm_num
  have hn : 49 ∉ P.take 47 := by decide
  have hpos : 0 < 49 := by norm_num
  have hm : ∀ j, j < 49 → j ∉ P.take 47 → ¬ (52 * j + 1).Prime := by
    have hcov : ∀ j, j < 49 → (j ∈ P.take 47 ∨ j ∈ [0, 35, 41, 44, 47]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨607, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨711, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨763, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨815, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 46) s46 hL hpos hn hp hm
  have e : P.take 47 ++ [49] = P.take 48 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s48 : pre 48 = P.take 49 := by
  have hL : (P.take 48).getLastD 1 = 49 := by decide
  have hp : (49 * 54 + 1).Prime := by norm_num
  have hn : 54 ∉ P.take 48 := by decide
  have hpos : 0 < 54 := by norm_num
  have hm : ∀ j, j < 54 → j ∉ P.take 48 → ¬ (49 * j + 1).Prime := by
    have hcov : ∀ j, j < 54 → (j ∈ P.take 48 ∨ j ∈ [0, 35, 41, 44, 47, 53]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨858, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1005, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨719, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1152, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1299, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 47) s47 hL hpos hn hp hm
  have e : P.take 48 ++ [54] = P.take 49 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s49 : pre 49 = P.take 50 := by
  have hL : (P.take 49).getLastD 1 = 54 := by decide
  have hp : (54 * 44 + 1).Prime := by norm_num
  have hn : 44 ∉ P.take 49 := by decide
  have hpos : 0 < 44 := by norm_num
  have hm : ∀ j, j < 44 → j ∉ P.take 49 → ¬ (54 * j + 1).Prime := by
    have hcov : ∀ j, j < 44 → (j ∈ P.take 49 ∨ j ∈ [0, 35, 41]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 31) (by norm_num) ⟨61, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨443, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 48) s48 hL hpos hn hp hm
  have e : P.take 49 ++ [44] = P.take 50 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s50 : pre 50 = P.take 51 := by
  have hL : (P.take 50).getLastD 1 = 44 := by decide
  have hp : (44 * 47 + 1).Prime := by norm_num
  have hn : 47 ∉ P.take 50 := by decide
  have hpos : 0 < 47 := by norm_num
  have hm : ∀ j, j < 47 → j ∉ P.take 50 → ¬ (44 * j + 1).Prime := by
    have hcov : ∀ j, j < 47 → (j ∈ P.take 50 ∨ j ∈ [0, 35, 41]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 23) (by norm_num) ⟨67, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨361, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 49) s49 hL hpos hn hp hm
  have e : P.take 50 ++ [47] = P.take 51 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s51 : pre 51 = P.take 52 := by
  have hL : (P.take 51).getLastD 1 = 47 := by decide
  have hp : (47 * 56 + 1).Prime := by norm_num
  have hn : 56 ∉ P.take 51 := by decide
  have hpos : 0 < 56 := by norm_num
  have hm : ∀ j, j < 56 → j ∉ P.take 51 → ¬ (47 * j + 1).Prime := by
    have hcov : ∀ j, j < 56 → (j ∈ P.take 51 ∨ j ∈ [0, 35, 41, 53, 55]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨823, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨964, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1246, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1293, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 50) s50 hL hpos hn hp hm
  have e : P.take 51 ++ [56] = P.take 52 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s52 : pre 52 = P.take 53 := by
  have hL : (P.take 52).getLastD 1 = 56 := by decide
  have hp : (56 * 41 + 1).Prime := by norm_num
  have hn : 41 ∉ P.take 52 := by decide
  have hpos : 0 < 41 := by norm_num
  have hm : ∀ j, j < 41 → j ∉ P.take 52 → ¬ (56 * j + 1).Prime := by
    have hcov : ∀ j, j < 41 → (j ∈ P.take 52 ∨ j ∈ [0, 35]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 37) (by norm_num) ⟨53, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 51) s51 hL hpos hn hp hm
  have e : P.take 52 ++ [41] = P.take 53 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s53 : pre 53 = P.take 54 := by
  have hL : (P.take 53).getLastD 1 = 41 := by decide
  have hp : (41 * 62 + 1).Prime := by norm_num
  have hn : 62 ∉ P.take 53 := by decide
  have hpos : 0 < 62 := by norm_num
  have hm : ∀ j, j < 62 → j ∉ P.take 53 → ¬ (41 * j + 1).Prime := by
    have hcov : ∀ j, j < 62 → (j ∈ P.take 53 ∨ j ∈ [0, 35, 53, 55, 57, 58, 59, 60, 61]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨718, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1087, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1128, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1169, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨793, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1210, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 23) (by norm_num) ⟨107, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1251, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 52) s52 hL hpos hn hp hm
  have e : P.take 53 ++ [62] = P.take 54 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s54 : pre 54 = P.take 55 := by
  have hL : (P.take 54).getLastD 1 = 62 := by decide
  have hp : (62 * 59 + 1).Prime := by norm_num
  have hn : 59 ∉ P.take 54 := by decide
  have hpos : 0 < 59 := by norm_num
  have hm : ∀ j, j < 59 → j ∉ P.take 54 → ¬ (62 * j + 1).Prime := by
    have hcov : ∀ j, j < 59 → (j ∈ P.take 54 ∨ j ∈ [0, 35, 53, 55, 57, 58]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 13) (by norm_num) ⟨167, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 19) (by norm_num) ⟨173, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨1137, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨707, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨1199, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 53) s53 hL hpos hn hp hm
  have e : P.take 54 ++ [59] = P.take 55 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s55 : pre 55 = P.take 56 := by
  have hL : (P.take 55).getLastD 1 = 59 := by decide
  have hp : (59 * 60 + 1).Prime := by norm_num
  have hn : 60 ∉ P.take 55 := by decide
  have hpos : 0 < 60 := by norm_num
  have hm : ∀ j, j < 60 → j ∉ P.take 55 → ¬ (59 * j + 1).Prime := by
    have hcov : ∀ j, j < 60 → (j ∈ P.take 55 ∨ j ∈ [0, 35, 53, 55, 57, 58]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1033, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1564, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1623, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1682, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨1141, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 54) s54 hL hpos hn hp hm
  have e : P.take 55 ++ [60] = P.take 56 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s56 : pre 56 = P.take 57 := by
  have hL : (P.take 56).getLastD 1 = 60 := by decide
  have hp : (60 * 53 + 1).Prime := by norm_num
  have hn : 53 ∉ P.take 56 := by decide
  have hpos : 0 < 53 := by norm_num
  have hm : ∀ j, j < 53 → j ∉ P.take 56 → ¬ (60 * j + 1).Prime := by
    have hcov : ∀ j, j < 53 → (j ∈ P.take 56 ∨ j ∈ [0, 35]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 11) (by norm_num) ⟨191, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 55) s55 hL hpos hn hp hm
  have e : P.take 56 ++ [53] = P.take 57 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s57 : pre 57 = P.take 58 := by
  have hL : (P.take 57).getLastD 1 = 53 := by decide
  have hp : (53 * 66 + 1).Prime := by norm_num
  have hn : 66 ∉ P.take 57 := by decide
  have hpos : 0 < 66 := by norm_num
  have hm : ∀ j, j < 66 → j ∉ P.take 57 → ¬ (53 * j + 1).Prime := by
    have hcov : ∀ j, j < 66 → (j ∈ P.take 57 ∨ j ∈ [0, 35, 55, 57, 58, 61, 63, 64, 65]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨928, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1458, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1511, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨1025, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1617, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1670, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨1131, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1723, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 56) s56 hL hpos hn hp hm
  have e : P.take 57 ++ [66] = P.take 58 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s58 : pre 58 = P.take 59 := by
  have hL : (P.take 58).getLastD 1 = 66 := by decide
  have hp : (66 * 35 + 1).Prime := by norm_num
  have hn : 35 ∉ P.take 58 := by decide
  have hpos : 0 < 35 := by norm_num
  have hm : ∀ j, j < 35 → j ∉ P.take 58 → ¬ (66 * j + 1).Prime := by
    have hcov : ∀ j, j < 35 → (j ∈ P.take 58 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 57) s57 hL hpos hn hp hm
  have e : P.take 58 ++ [35] = P.take 59 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s59 : pre 59 = P.take 60 := by
  have hL : (P.take 59).getLastD 1 = 35 := by decide
  have hp : (35 * 68 + 1).Prime := by norm_num
  have hn : 68 ∉ P.take 59 := by decide
  have hpos : 0 < 68 := by norm_num
  have hm : ∀ j, j < 68 → j ∉ P.take 59 → ¬ (35 * j + 1).Prime := by
    have hcov : ∀ j, j < 68 → (j ∈ P.take 59 ∨ j ∈ [0, 55, 57, 58, 61, 63, 64, 65, 67]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨963, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨998, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨677, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1068, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1103, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨747, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1138, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1173, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 58) s58 hL hpos hn hp hm
  have e : P.take 59 ++ [68] = P.take 60 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s60 : pre 60 = P.take 61 := by
  have hL : (P.take 60).getLastD 1 = 68 := by decide
  have hp : (68 * 57 + 1).Prime := by norm_num
  have hn : 57 ∉ P.take 60 := by decide
  have hpos : 0 < 57 := by norm_num
  have hm : ∀ j, j < 57 → j ∉ P.take 60 → ¬ (68 * j + 1).Prime := by
    have hcov : ∀ j, j < 57 → (j ∈ P.take 60 ∨ j ∈ [0, 55]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨1247, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 59) s59 hL hpos hn hp hm
  have e : P.take 60 ++ [57] = P.take 61 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s61 : pre 61 = P.take 62 := by
  have hL : (P.take 61).getLastD 1 = 57 := by decide
  have hp : (57 * 58 + 1).Prime := by norm_num
  have hn : 58 ∉ P.take 61 := by decide
  have hpos : 0 < 58 := by norm_num
  have hm : ∀ j, j < 58 → j ∉ P.take 61 → ¬ (57 * j + 1).Prime := by
    have hcov : ∀ j, j < 58 → (j ∈ P.take 61 ∨ j ∈ [0, 55]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1568, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 60) s60 hL hpos hn hp hm
  have e : P.take 61 ++ [58] = P.take 62 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s62 : pre 62 = P.take 63 := by
  have hL : (P.take 62).getLastD 1 = 58 := by decide
  have hp : (58 * 55 + 1).Prime := by norm_num
  have hn : 55 ∉ P.take 62 := by decide
  have hpos : 0 < 55 := by norm_num
  have hm : ∀ j, j < 55 → j ∉ P.take 62 → ¬ (58 * j + 1).Prime := by
    have hcov : ∀ j, j < 55 → (j ∈ P.take 62 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 61) s61 hL hpos hn hp hm
  have e : P.take 62 ++ [55] = P.take 63 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s63 : pre 63 = P.take 64 := by
  have hL : (P.take 63).getLastD 1 = 55 := by decide
  have hp : (55 * 70 + 1).Prime := by norm_num
  have hn : 70 ∉ P.take 63 := by decide
  have hpos : 0 < 70 := by norm_num
  have hm : ∀ j, j < 70 → j ∉ P.take 63 → ¬ (55 * j + 1).Prime := by
    have hcov : ∀ j, j < 70 → (j ∈ P.take 63 ∨ j ∈ [0, 61, 63, 64, 65, 67, 69]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1678, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1733, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨503, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1788, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1843, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1898, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 62) s62 hL hpos hn hp hm
  have e : P.take 63 ++ [70] = P.take 64 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s64 : pre 64 = P.take 65 := by
  have hL : (P.take 64).getLastD 1 = 70 := by decide
  have hp : (70 * 61 + 1).Prime := by norm_num
  have hn : 61 ∉ P.take 64 := by decide
  have hpos : 0 < 61 := by norm_num
  have hm : ∀ j, j < 61 → j ∉ P.take 64 → ¬ (70 * j + 1).Prime := by
    have hcov : ∀ j, j < 61 → (j ∈ P.take 64 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 63) s63 hL hpos hn hp hm
  have e : P.take 64 ++ [61] = P.take 65 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s65 : pre 65 = P.take 66 := by
  have hL : (P.take 65).getLastD 1 = 61 := by decide
  have hp : (61 * 76 + 1).Prime := by norm_num
  have hn : 76 ∉ P.take 65 := by decide
  have hpos : 0 < 76 := by norm_num
  have hm : ∀ j, j < 76 → j ∉ P.take 65 → ¬ (61 * j + 1).Prime := by
    have hcov : ∀ j, j < 76 → (j ∈ P.take 65 ∨ j ∈ [0, 63, 64, 65, 67, 69, 71, 72, 73, 74, 75]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1922, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨781, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨1983, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨2044, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨2105, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨2166, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 23) (by norm_num) ⟨191, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨2227, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨1505, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨2288, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 64) s64 hL hpos hn hp hm
  have e : P.take 65 ++ [76] = P.take 66 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s66 : pre 66 = P.take 67 := by
  have hL : (P.take 66).getLastD 1 = 76 := by decide
  have hp : (76 * 63 + 1).Prime := by norm_num
  have hn : 63 ∉ P.take 66 := by decide
  have hpos : 0 < 63 := by norm_num
  have hm : ∀ j, j < 63 → j ∉ P.take 66 → ¬ (76 * j + 1).Prime := by
    have hcov : ∀ j, j < 63 → (j ∈ P.take 66 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 65) s65 hL hpos hn hp hm
  have e : P.take 66 ++ [63] = P.take 67 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s67 : pre 67 = P.take 68 := by
  have hL : (P.take 67).getLastD 1 = 63 := by decide
  have hp : (63 * 74 + 1).Prime := by norm_num
  have hn : 74 ∉ P.take 67 := by decide
  have hpos : 0 < 74 := by norm_num
  have hm : ∀ j, j < 74 → j ∉ P.take 67 → ¬ (63 * j + 1).Prime := by
    have hcov : ∀ j, j < 74 → (j ∈ P.take 67 ∨ j ∈ [0, 64, 65, 67, 69, 71, 72, 73]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 37) (by norm_num) ⟨109, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨2048, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨2111, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨2174, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨2237, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 13) (by norm_num) ⟨349, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨2300, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 66) s66 hL hpos hn hp hm
  have e : P.take 67 ++ [74] = P.take 68 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s68 : pre 68 = P.take 69 := by
  have hL : (P.take 68).getLastD 1 = 74 := by decide
  have hp : (74 * 69 + 1).Prime := by norm_num
  have hn : 69 ∉ P.take 68 := by decide
  have hpos : 0 < 69 := by norm_num
  have hm : ∀ j, j < 69 → j ∉ P.take 68 → ¬ (74 * j + 1).Prime := by
    have hcov : ∀ j, j < 69 → (j ∈ P.take 68 ∨ j ∈ [0, 64, 65, 67]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨1579, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 17) (by norm_num) ⟨283, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨1653, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 67) s67 hL hpos hn hp hm
  have e : P.take 68 ++ [69] = P.take 69 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s69 : pre 69 = P.take 70 := by
  have hL : (P.take 69).getLastD 1 = 69 := by decide
  have hp : (69 * 72 + 1).Prime := by norm_num
  have hn : 72 ∉ P.take 69 := by decide
  have hpos : 0 < 72 := by norm_num
  have hm : ∀ j, j < 72 → j ∉ P.take 69 → ¬ (69 * j + 1).Prime := by
    have hcov : ∀ j, j < 72 → (j ∈ P.take 69 ∨ j ∈ [0, 64, 65, 67, 71]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨631, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨2243, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨2312, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨2450, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 68) s68 hL hpos hn hp hm
  have e : P.take 69 ++ [72] = P.take 70 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s70 : pre 70 = P.take 71 := by
  have hL : (P.take 70).getLastD 1 = 72 := by decide
  have hp : (72 * 71 + 1).Prime := by norm_num
  have hn : 71 ∉ P.take 70 := by decide
  have hpos : 0 < 71 := by norm_num
  have hm : ∀ j, j < 71 → j ∉ P.take 70 → ¬ (72 * j + 1).Prime := by
    have hcov : ∀ j, j < 71 → (j ∈ P.take 70 ∨ j ∈ [0, 64, 65, 67]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 11) (by norm_num) ⟨419, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 31) (by norm_num) ⟨151, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨965, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 69) s69 hL hpos hn hp hm
  have e : P.take 70 ++ [71] = P.take 71 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s71 : pre 71 = P.take 72 := by
  have hL : (P.take 71).getLastD 1 = 71 := by decide
  have hp : (71 * 98 + 1).Prime := by norm_num
  have hn : 98 ∉ P.take 71 := by decide
  have hpos : 0 < 98 := by norm_num
  have hm : ∀ j, j < 98 → j ∉ P.take 71 → ¬ (71 * j + 1).Prime := by
    have hcov : ∀ j, j < 98 → (j ∈ P.take 71 ∨ j ∈ [0, 64, 65, 67, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨1515, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨2308, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨2379, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨2592, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨2663, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨2734, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 29) (by norm_num) ⟨191, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨2805, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 13) (by norm_num) ⟨437, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨2876, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨1941, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨2947, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨1193, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨3018, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 31) (by norm_num) ⟨197, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨3089, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨2083, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨3160, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨913, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨3231, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 47) (by norm_num) ⟨139, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨3302, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨2225, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨3373, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 17) (by norm_num) ⟨401, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨3444, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 70) s70 hL hpos hn hp hm
  have e : P.take 71 ++ [98] = P.take 72 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s72 : pre 72 = P.take 73 := by
  have hL : (P.take 72).getLastD 1 = 98 := by decide
  have hp : (98 * 75 + 1).Prime := by norm_num
  have hn : 75 ∉ P.take 72 := by decide
  have hpos : 0 < 75 := by norm_num
  have hm : ∀ j, j < 75 → j ∉ P.take 72 → ¬ (98 * j + 1).Prime := by
    have hcov : ∀ j, j < 75 → (j ∈ P.take 72 ∨ j ∈ [0, 64, 65, 67, 73]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨2091, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 23) (by norm_num) ⟨277, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨2189, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨2385, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 71) s71 hL hpos hn hp hm
  have e : P.take 72 ++ [75] = P.take 73 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s73 : pre 73 = P.take 74 := by
  have hL : (P.take 73).getLastD 1 = 75 := by decide
  have hp : (75 * 64 + 1).Prime := by norm_num
  have hn : 64 ∉ P.take 73 := by decide
  have hpos : 0 < 64 := by norm_num
  have hm : ∀ j, j < 64 → j ∉ P.take 73 → ¬ (75 * j + 1).Prime := by
    have hcov : ∀ j, j < 64 → (j ∈ P.take 73 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 72) s72 hL hpos hn hp hm
  have e : P.take 73 ++ [64] = P.take 74 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s74 : pre 74 = P.take 75 := by
  have hL : (P.take 74).getLastD 1 = 64 := by decide
  have hp : (64 * 67 + 1).Prime := by norm_num
  have hn : 67 ∉ P.take 74 := by decide
  have hpos : 0 < 67 := by norm_num
  have hm : ∀ j, j < 67 → j ∉ P.take 74 → ¬ (64 * j + 1).Prime := by
    have hcov : ∀ j, j < 67 → (j ∈ P.take 74 ∨ j ∈ [0, 65]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨1387, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 73) s73 hL hpos hn hp hm
  have e : P.take 74 ++ [67] = P.take 75 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s75 : pre 75 = P.take 76 := by
  have hL : (P.take 75).getLastD 1 = 67 := by decide
  have hp : (67 * 78 + 1).Prime := by norm_num
  have hn : 78 ∉ P.take 75 := by decide
  have hpos : 0 < 78 := by norm_num
  have hm : ∀ j, j < 78 → j ∉ P.take 75 → ¬ (67 * j + 1).Prime := by
    have hcov : ∀ j, j < 78 → (j ∈ P.take 75 ∨ j ∈ [0, 65, 73, 77]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨2178, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨2446, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨2580, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 74) s74 hL hpos hn hp hm
  have e : P.take 75 ++ [78] = P.take 76 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s76 : pre 76 = P.take 77 := by
  have hL : (P.take 76).getLastD 1 = 78 := by decide
  have hp : (78 * 77 + 1).Prime := by norm_num
  have hn : 77 ∉ P.take 76 := by decide
  have hpos : 0 < 77 := by norm_num
  have hm : ∀ j, j < 77 → j ∉ P.take 76 → ¬ (78 * j + 1).Prime := by
    have hcov : ∀ j, j < 77 → (j ∈ P.take 76 ∨ j ∈ [0, 65, 73]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 11) (by norm_num) ⟨461, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨1139, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 75) s75 hL hpos hn hp hm
  have e : P.take 76 ++ [77] = P.take 77 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s77 : pre 77 = P.take 78 := by
  have hL : (P.take 77).getLastD 1 = 77 := by decide
  have hp : (77 * 84 + 1).Prime := by norm_num
  have hn : 84 ∉ P.take 77 := by decide
  have hpos : 0 < 84 := by norm_num
  have hm : ∀ j, j < 84 → j ∉ P.take 77 → ¬ (77 * j + 1).Prime := by
    have hcov : ∀ j, j < 84 → (j ∈ P.take 77 ∨ j ∈ [0, 65, 73, 79, 80, 81, 82, 83]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨2503, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨2811, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨3042, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 61) (by norm_num) ⟨101, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨3119, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨2105, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨3196, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 76) s76 hL hpos hn hp hm
  have e : P.take 77 ++ [84] = P.take 78 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s78 : pre 78 = P.take 79 := by
  have hL : (P.take 78).getLastD 1 = 84 := by decide
  have hp : (84 * 73 + 1).Prime := by norm_num
  have hn : 73 ∉ P.take 78 := by decide
  have hpos : 0 < 73 := by norm_num
  have hm : ∀ j, j < 73 → j ∉ P.take 78 → ¬ (84 * j + 1).Prime := by
    have hcov : ∀ j, j < 73 → (j ∈ P.take 78 ∨ j ∈ [0, 65]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 43) (by norm_num) ⟨127, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 77) s77 hL hpos hn hp hm
  have e : P.take 78 ++ [73] = P.take 79 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s79 : pre 79 = P.take 80 := by
  have hL : (P.take 79).getLastD 1 = 73 := by decide
  have hp : (73 * 82 + 1).Prime := by norm_num
  have hn : 82 ∉ P.take 79 := by decide
  have hpos : 0 < 82 := by norm_num
  have hm : ∀ j, j < 82 → j ∉ P.take 79 → ¬ (73 * j + 1).Prime := by
    have hcov : ∀ j, j < 82 → (j ∈ P.take 79 ∨ j ∈ [0, 65, 79, 80, 81]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨2373, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨2884, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨1947, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨2957, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 78) s78 hL hpos hn hp hm
  have e : P.take 79 ++ [82] = P.take 80 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s80 : pre 80 = P.take 81 := by
  have hL : (P.take 80).getLastD 1 = 82 := by decide
  have hp : (82 * 85 + 1).Prime := by norm_num
  have hn : 85 ∉ P.take 80 := by decide
  have hpos : 0 < 85 := by norm_num
  have hm : ∀ j, j < 85 → j ∉ P.take 80 → ¬ (82 * j + 1).Prime := by
    have hcov : ∀ j, j < 85 → (j ∈ P.take 80 ∨ j ∈ [0, 65, 79, 80, 81, 83]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨1777, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 11) (by norm_num) ⟨589, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨2187, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨949, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨2269, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 79) s79 hL hpos hn hp hm
  have e : P.take 80 ++ [85] = P.take 81 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s81 : pre 81 = P.take 82 := by
  have hL : (P.take 81).getLastD 1 = 85 := by decide
  have hp : (85 * 88 + 1).Prime := by norm_num
  have hn : 88 ∉ P.take 81 := by decide
  have hpos : 0 < 88 := by norm_num
  have hm : ∀ j, j < 88 → j ∉ P.take 81 → ¬ (85 * j + 1).Prime := by
    have hcov : ∀ j, j < 88 → (j ∈ P.take 81 ∨ j ∈ [0, 65, 79, 80, 81, 83, 86, 87]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨2763, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨3358, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨2267, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨3443, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨3528, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨2437, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨3698, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 80) s80 hL hpos hn hp hm
  have e : P.take 81 ++ [88] = P.take 82 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s82 : pre 82 = P.take 83 := by
  have hL : (P.take 82).getLastD 1 = 88 := by decide
  have hp : (88 * 81 + 1).Prime := by norm_num
  have hn : 81 ∉ P.take 82 := by decide
  have hpos : 0 < 81 := by norm_num
  have hm : ∀ j, j < 81 → j ∉ P.take 82 → ¬ (88 * j + 1).Prime := by
    have hcov : ∀ j, j < 81 → (j ∈ P.take 82 ∨ j ∈ [0, 65, 79, 80]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨1907, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 17) (by norm_num) ⟨409, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨2347, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 81) s81 hL hpos hn hp hm
  have e : P.take 82 ++ [81] = P.take 83 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s83 : pre 83 = P.take 84 := by
  have hL : (P.take 83).getLastD 1 = 81 := by decide
  have hp : (81 * 80 + 1).Prime := by norm_num
  have hn : 80 ∉ P.take 83 := by decide
  have hpos : 0 < 80 := by norm_num
  have hm : ∀ j, j < 80 → j ∉ P.take 83 → ¬ (81 * j + 1).Prime := by
    have hcov : ∀ j, j < 80 → (j ∈ P.take 83 ∨ j ∈ [0, 65, 79]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨2633, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨3200, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 82) s82 hL hpos hn hp hm
  have e : P.take 83 ++ [80] = P.take 84 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s84 : pre 84 = P.take 85 := by
  have hL : (P.take 84).getLastD 1 = 80 := by decide
  have hp : (80 * 87 + 1).Prime := by norm_num
  have hn : 87 ∉ P.take 84 := by decide
  have hpos : 0 < 87 := by norm_num
  have hm : ∀ j, j < 87 → j ∉ P.take 84 → ¬ (80 * j + 1).Prime := by
    have hcov : ∀ j, j < 87 → (j ∈ P.take 84 ∨ j ∈ [0, 65, 79, 83, 86]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨743, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨2107, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 29) (by norm_num) ⟨229, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨983, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 83) s83 hL hpos hn hp hm
  have e : P.take 84 ++ [87] = P.take 85 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s85 : pre 85 = P.take 86 := by
  have hL : (P.take 85).getLastD 1 = 87 := by decide
  have hp : (87 * 94 + 1).Prime := by norm_num
  have hn : 94 ∉ P.take 85 := by decide
  have hpos : 0 < 94 := by norm_num
  have hm : ∀ j, j < 94 → j ∉ P.take 85 → ¬ (87 * j + 1).Prime := by
    have hcov : ∀ j, j < 94 → (j ∈ P.take 85 ∨ j ∈ [0, 65, 79, 83, 86, 89, 90, 91, 92, 93]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨2828, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨3437, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨3611, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨1069, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨3872, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 41) (by norm_num) ⟨191, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨3959, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨1601, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨4046, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 84) s84 hL hpos hn hp hm
  have e : P.take 85 ++ [94] = P.take 86 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s86 : pre 86 = P.take 87 := by
  have hL : (P.take 86).getLastD 1 = 94 := by decide
  have hp : (94 * 90 + 1).Prime := by norm_num
  have hn : 90 ∉ P.take 86 := by decide
  have hpos : 0 < 90 := by norm_num
  have hm : ∀ j, j < 90 → j ∉ P.take 86 → ¬ (94 * j + 1).Prime := by
    have hcov : ∀ j, j < 90 → (j ∈ P.take 86 ∨ j ∈ [0, 65, 79, 83, 86, 89]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨2037, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨1061, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨2601, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨2695, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨2789, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 85) s85 hL hpos hn hp hm
  have e : P.take 86 ++ [90] = P.take 87 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s87 : pre 87 = P.take 88 := by
  have hL : (P.take 87).getLastD 1 = 90 := by decide
  have hp : (90 * 65 + 1).Prime := by norm_num
  have hn : 65 ∉ P.take 87 := by decide
  have hpos : 0 < 65 := by norm_num
  have hm : ∀ j, j < 65 → j ∉ P.take 87 → ¬ (90 * j + 1).Prime := by
    have hcov : ∀ j, j < 65 → (j ∈ P.take 87 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 86) s86 hL hpos hn hp hm
  have e : P.take 87 ++ [65] = P.take 88 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s88 : pre 88 = P.take 89 := by
  have hL : (P.take 88).getLastD 1 = 65 := by decide
  have hp : (65 * 86 + 1).Prime := by norm_num
  have hn : 86 ∉ P.take 88 := by decide
  have hpos : 0 < 86 := by norm_num
  have hm : ∀ j, j < 86 → j ∉ P.take 88 → ¬ (65 * j + 1).Prime := by
    have hcov : ∀ j, j < 86 → (j ∈ P.take 88 ∨ j ∈ [0, 79, 83]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨2568, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨2698, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 87) s87 hL hpos hn hp hm
  have e : P.take 88 ++ [86] = P.take 89 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s89 : pre 89 = P.take 90 := by
  have hL : (P.take 89).getLastD 1 = 86 := by decide
  have hp : (86 * 95 + 1).Prime := by norm_num
  have hn : 95 ∉ P.take 89 := by decide
  have hpos : 0 < 95 := by norm_num
  have hm : ∀ j, j < 95 → j ∉ P.take 89 → ¬ (86 * j + 1).Prime := by
    have hcov : ∀ j, j < 95 → (j ∈ P.take 89 ∨ j ∈ [0, 79, 83, 89, 91, 92, 93]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨2265, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 11) (by norm_num) ⟨649, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨1531, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨2609, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 41) (by norm_num) ⟨193, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 19) (by norm_num) ⟨421, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 88) s88 hL hpos hn hp hm
  have e : P.take 89 ++ [95] = P.take 90 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s90 : pre 90 = P.take 91 := by
  have hL : (P.take 90).getLastD 1 = 95 := by decide
  have hp : (95 * 92 + 1).Prime := by norm_num
  have hn : 92 ∉ P.take 90 := by decide
  have hpos : 0 < 92 := by norm_num
  have hm : ∀ j, j < 92 → j ∉ P.take 90 → ¬ (95 * j + 1).Prime := by
    have hcov : ∀ j, j < 92 → (j ∈ P.take 90 ∨ j ∈ [0, 79, 83, 89, 91]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨3753, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨3943, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨4228, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨4323, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 89) s89 hL hpos hn hp hm
  have e : P.take 90 ++ [92] = P.take 91 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s91 : pre 91 = P.take 92 := by
  have hL : (P.take 91).getLastD 1 = 92 := by decide
  have hp : (92 * 99 + 1).Prime := by norm_num
  have hn : 99 ∉ P.take 91 := by decide
  have hpos : 0 < 99 := by norm_num
  have hm : ∀ j, j < 99 → j ∉ P.take 91 → ¬ (92 * j + 1).Prime := by
    have hcov : ∀ j, j < 99 → (j ∈ P.take 91 ∨ j ∈ [0, 79, 83, 89, 91, 93, 96, 97]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨2423, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨1091, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 19) (by norm_num) ⟨431, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨2791, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 43) (by norm_num) ⟨199, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 11) (by norm_num) ⟨803, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨2975, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 90) s90 hL hpos hn hp hm
  have e : P.take 91 ++ [99] = P.take 92 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s92 : pre 92 = P.take 93 := by
  have hL : (P.take 92).getLastD 1 = 99 := by decide
  have hp : (99 * 100 + 1).Prime := by norm_num
  have hn : 100 ∉ P.take 92 := by decide
  have hpos : 0 < 100 := by norm_num
  have hm : ∀ j, j < 100 → j ∉ P.take 92 → ¬ (99 * j + 1).Prime := by
    have hcov : ∀ j, j < 100 → (j ∈ P.take 92 ∨ j ∈ [0, 79, 83, 89, 91, 93, 96, 97]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨3911, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨4109, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨4406, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨4505, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨4604, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨1901, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨4802, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 91) s91 hL hpos hn hp hm
  have e : P.take 92 ++ [100] = P.take 93 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s93 : pre 93 = P.take 94 := by
  have hL : (P.take 93).getLastD 1 = 100 := by decide
  have hp : (100 * 79 + 1).Prime := by norm_num
  have hn : 79 ∉ P.take 93 := by decide
  have hpos : 0 < 79 := by norm_num
  have hm : ∀ j, j < 79 → j ∉ P.take 93 → ¬ (100 * j + 1).Prime := by
    have hcov : ∀ j, j < 79 → (j ∈ P.take 93 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 92) s92 hL hpos hn hp hm
  have e : P.take 93 ++ [79] = P.take 94 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s94 : pre 94 = P.take 95 := by
  have hL : (P.take 94).getLastD 1 = 79 := by decide
  have hp : (79 * 102 + 1).Prime := by norm_num
  have hn : 102 ∉ P.take 94 := by decide
  have hpos : 0 < 102 := by norm_num
  have hm : ∀ j, j < 102 → j ∉ P.take 94 → ¬ (79 * j + 1).Prime := by
    have hcov : ∀ j, j < 102 → (j ∈ P.take 94 ∨ j ∈ [0, 83, 89, 91, 93, 96, 97, 101]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨3279, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨3516, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨3595, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨3674, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨1517, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨3832, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨3990, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 93) s93 hL hpos hn hp hm
  have e : P.take 94 ++ [102] = P.take 95 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s95 : pre 95 = P.take 96 := by
  have hL : (P.take 95).getLastD 1 = 102 := by decide
  have hp : (102 * 83 + 1).Prime := by norm_num
  have hn : 83 ∉ P.take 95 := by decide
  have hpos : 0 < 83 := by norm_num
  have hm : ∀ j, j < 83 → j ∉ P.take 95 → ¬ (102 * j + 1).Prime := by
    have hcov : ∀ j, j < 83 → (j ∈ P.take 95 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 94) s94 hL hpos hn hp hm
  have e : P.take 95 ++ [83] = P.take 96 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s96 : pre 96 = P.take 97 := by
  have hL : (P.take 96).getLastD 1 = 83 := by decide
  have hp : (83 * 114 + 1).Prime := by norm_num
  have hn : 114 ∉ P.take 96 := by decide
  have hpos : 0 < 114 := by norm_num
  have hm : ∀ j, j < 114 → j ∉ P.take 96 → ¬ (83 * j + 1).Prime := by
    have hcov : ∀ j, j < 114 → (j ∈ P.take 96 ∨ j ∈ [0, 89, 91, 93, 96, 97, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨3694, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨3777, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨3860, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 13) (by norm_num) ⟨613, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨4026, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨4192, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨4275, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 89) (by norm_num) ⟨97, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨4358, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨2933, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨4441, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨1793, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨4524, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 23) (by norm_num) ⟨397, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨4607, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨3099, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨4690, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 95) s95 hL hpos hn hp hm
  have e : P.take 96 ++ [114] = P.take 97 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s97 : pre 97 = P.take 98 := by
  have hL : (P.take 97).getLastD 1 = 114 := by decide
  have hp : (114 * 97 + 1).Prime := by norm_num
  have hn : 97 ∉ P.take 97 := by decide
  have hpos : 0 < 97 := by norm_num
  have hm : ∀ j, j < 97 → j ∉ P.take 97 → ¬ (114 * j + 1).Prime := by
    have hcov : ∀ j, j < 97 → (j ∈ P.take 97 ∨ j ∈ [0, 89, 91, 93, 96]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 73) (by norm_num) ⟨139, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨2075, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 23) (by norm_num) ⟨461, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨2189, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 96) s96 hL hpos hn hp hm
  have e : P.take 97 ++ [97] = P.take 98 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s98 : pre 98 = P.take 99 := by
  have hL : (P.take 98).getLastD 1 = 97 := by decide
  have hp : (97 * 108 + 1).Prime := by norm_num
  have hn : 108 ∉ P.take 98 := by decide
  have hpos : 0 < 108 := by norm_num
  have hm : ∀ j, j < 108 → j ∉ P.take 98 → ¬ (97 * j + 1).Prime := by
    have hcov : ∀ j, j < 108 → (j ∈ P.take 98 ∨ j ∈ [0, 89, 91, 93, 96, 101, 103, 104, 105, 106, 107]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨4317, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨4414, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨4511, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 67) (by norm_num) ⟨139, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨4899, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨4996, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨3363, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨5093, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨1469, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨5190, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 97) s97 hL hpos hn hp hm
  have e : P.take 98 ++ [108] = P.take 99 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s99 : pre 99 = P.take 100 := by
  have hL : (P.take 99).getLastD 1 = 108 := by decide
  have hp : (108 * 89 + 1).Prime := by norm_num
  have hn : 89 ∉ P.take 99 := by decide
  have hpos : 0 < 89 := by norm_num
  have hm : ∀ j, j < 89 → j ∉ P.take 99 → ¬ (108 * j + 1).Prime := by
    have hcov : ∀ j, j < 89 → (j ∈ P.take 99 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 98) s98 hL hpos hn hp hm
  have e : P.take 99 ++ [89] = P.take 100 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s100 : pre 100 = P.take 101 := by
  have hL : (P.take 100).getLastD 1 = 89 := by decide
  have hp : (89 * 104 + 1).Prime := by norm_num
  have hn : 104 ∉ P.take 100 := by decide
  have hpos : 0 < 104 := by norm_num
  have hm : ∀ j, j < 104 → j ∉ P.take 100 → ¬ (89 * j + 1).Prime := by
    have hcov : ∀ j, j < 104 → (j ∈ P.take 100 ∨ j ∈ [0, 91, 93, 96, 101, 103]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨4050, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨4139, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨1709, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨4495, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨4584, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 99) s99 hL hpos hn hp hm
  have e : P.take 100 ++ [104] = P.take 101 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s101 : pre 101 = P.take 102 := by
  have hL : (P.take 101).getLastD 1 = 104 := by decide
  have hp : (104 * 119 + 1).Prime := by norm_num
  have hn : 119 ∉ P.take 101 := by decide
  have hpos : 0 < 119 := by norm_num
  have hm : ∀ j, j < 119 → j ∉ P.take 101 → ¬ (104 * j + 1).Prime := by
    have hcov : ∀ j, j < 119 → (j ∈ P.take 101 ∨ j ∈ [0, 91, 93, 96, 101, 103, 105, 106, 107, 109, 110, 111, 112, 113, 115, 116, 117, 118]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨3155, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 17) (by norm_num) ⟨569, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨1997, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨2101, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨3571, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 67) (by norm_num) ⟨163, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨3675, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 31) (by norm_num) ⟨359, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨3779, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 17) (by norm_num) ⟨673, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨2309, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨3883, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨1679, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨3987, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨2413, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 43) (by norm_num) ⟨283, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨4091, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 100) s100 hL hpos hn hp hm
  have e : P.take 101 ++ [119] = P.take 102 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s102 : pre 102 = P.take 103 := by
  have hL : (P.take 102).getLastD 1 = 119 := by decide
  have hp : (119 * 120 + 1).Prime := by norm_num
  have hn : 120 ∉ P.take 102 := by decide
  have hpos : 0 < 120 := by norm_num
  have hm : ∀ j, j < 120 → j ∉ P.take 102 → ¬ (119 * j + 1).Prime := by
    have hcov : ∀ j, j < 120 → (j ∈ P.take 102 ∨ j ∈ [0, 91, 93, 96, 101, 103, 105, 106, 107, 109, 110, 111, 112, 113, 115, 116, 117, 118]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨5415, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨5534, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨2285, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6010, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6129, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6248, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨4205, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6367, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6486, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 13) (by norm_num) ⟨1007, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6605, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨4443, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6724, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6843, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨2761, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6962, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨4681, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 101) s101 hL hpos hn hp hm
  have e : P.take 102 ++ [120] = P.take 103 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s103 : pre 103 = P.take 104 := by
  have hL : (P.take 103).getLastD 1 = 120 := by decide
  have hp : (120 * 93 + 1).Prime := by norm_num
  have hn : 93 ∉ P.take 103 := by decide
  have hpos : 0 < 93 := by norm_num
  have hm : ∀ j, j < 93 → j ∉ P.take 103 → ¬ (120 * j + 1).Prime := by
    have hcov : ∀ j, j < 93 → (j ∈ P.take 103 ∨ j ∈ [0, 91]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 67) (by norm_num) ⟨163, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 102) s102 hL hpos hn hp hm
  have e : P.take 103 ++ [93] = P.take 104 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s104 : pre 104 = P.take 105 := by
  have hL : (P.take 104).getLastD 1 = 93 := by decide
  have hp : (93 * 96 + 1).Prime := by norm_num
  have hn : 96 ∉ P.take 104 := by decide
  have hpos : 0 < 96 := by norm_num
  have hm : ∀ j, j < 96 → j ∉ P.take 104 → ¬ (93 * j + 1).Prime := by
    have hcov : ∀ j, j < 96 → (j ∈ P.take 104 ∨ j ∈ [0, 91]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨4232, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 103) s103 hL hpos hn hp hm
  have e : P.take 104 ++ [96] = P.take 105 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s105 : pre 105 = P.take 106 := by
  have hL : (P.take 105).getLastD 1 = 96 := by decide
  have hp : (96 * 91 + 1).Prime := by norm_num
  have hn : 91 ∉ P.take 105 := by decide
  have hpos : 0 < 91 := by norm_num
  have hm : ∀ j, j < 91 → j ∉ P.take 105 → ¬ (96 * j + 1).Prime := by
    have hcov : ∀ j, j < 91 → (j ∈ P.take 105 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 104) s104 hL hpos hn hp hm
  have e : P.take 105 ++ [91] = P.take 106 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s106 : pre 106 = P.take 107 := by
  have hL : (P.take 106).getLastD 1 = 91 := by decide
  have hp : (91 * 112 + 1).Prime := by norm_num
  have hn : 112 ∉ P.take 106 := by decide
  have hpos : 0 < 112 := by norm_num
  have hm : ∀ j, j < 112 → j ∉ P.take 106 → ¬ (91 * j + 1).Prime := by
    have hcov : ∀ j, j < 112 → (j ∈ P.take 106 ∨ j ∈ [0, 101, 103, 105, 106, 107, 109, 110, 111]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨4596, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨4687, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨4778, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 11) (by norm_num) ⟨877, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨4869, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨4960, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨3337, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨5051, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 105) s105 hL hpos hn hp hm
  have e : P.take 106 ++ [112] = P.take 107 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s107 : pre 107 = P.take 108 := by
  have hL : (P.take 107).getLastD 1 = 112 := by decide
  have hp : (112 * 111 + 1).Prime := by norm_num
  have hn : 111 ∉ P.take 107 := by decide
  have hpos : 0 < 111 := by norm_num
  have hm : ∀ j, j < 111 → j ∉ P.take 107 → ¬ (112 * j + 1).Prime := by
    have hcov : ∀ j, j < 111 → (j ∈ P.take 107 ∨ j ∈ [0, 101, 103, 105, 106, 107, 109, 110]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨3771, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 83) (by norm_num) ⟨139, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 19) (by norm_num) ⟨619, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 31) (by norm_num) ⟨383, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨3995, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 29) (by norm_num) ⟨421, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨4107, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 106) s106 hL hpos hn hp hm
  have e : P.take 107 ++ [111] = P.take 108 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s108 : pre 108 = P.take 109 := by
  have hL : (P.take 108).getLastD 1 = 111 := by decide
  have hp : (111 * 110 + 1).Prime := by norm_num
  have hn : 110 ∉ P.take 108 := by decide
  have hpos : 0 < 110 := by norm_num
  have hm : ∀ j, j < 110 → j ∉ P.take 108 → ¬ (111 * j + 1).Prime := by
    have hcov : ∀ j, j < 110 → (j ∈ P.take 108 ∨ j ∈ [0, 101, 103, 105, 106, 107, 109]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨5606, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨5717, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨5828, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨1681, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨5939, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6050, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 107) s107 hL hpos hn hp hm
  have e : P.take 108 ++ [110] = P.take 109 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s109 : pre 109 = P.take 110 := by
  have hL : (P.take 109).getLastD 1 = 110 := by decide
  have hp : (110 * 105 + 1).Prime := by norm_num
  have hn : 105 ∉ P.take 109 := by decide
  have hpos : 0 < 105 := by norm_num
  have hm : ∀ j, j < 105 → j ∉ P.take 109 → ¬ (110 * j + 1).Prime := by
    have hcov : ∀ j, j < 105 → (j ∈ P.take 109 ∨ j ∈ [0, 101, 103]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 41) (by norm_num) ⟨271, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨3777, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 108) s108 hL hpos hn hp hm
  have e : P.take 109 ++ [105] = P.take 110 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s110 : pre 110 = P.take 111 := by
  have hL : (P.take 110).getLastD 1 = 105 := by decide
  have hp : (105 * 106 + 1).Prime := by norm_num
  have hn : 106 ∉ P.take 110 := by decide
  have hpos : 0 < 106 := by norm_num
  have hm : ∀ j, j < 106 → j ∉ P.take 110 → ¬ (105 * j + 1).Prime := by
    have hcov : ∀ j, j < 106 → (j ∈ P.take 110 ∨ j ∈ [0, 101, 103]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨5303, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨5408, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 109) s109 hL hpos hn hp hm
  have e : P.take 110 ++ [106] = P.take 111 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s111 : pre 111 = P.take 112 := by
  have hL : (P.take 111).getLastD 1 = 106 := by decide
  have hp : (106 * 127 + 1).Prime := by norm_num
  have hn : 127 ∉ P.take 111 := by decide
  have hpos : 0 < 127 := by norm_num
  have hm : ∀ j, j < 127 → j ∉ P.take 111 → ¬ (106 * j + 1).Prime := by
    have hcov : ∀ j, j < 127 → (j ∈ P.take 111 ∨ j ∈ [0, 101, 103, 107, 109, 113, 115, 116, 117, 118, 121, 122, 123, 124, 125, 126]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨3569, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 61) (by norm_num) ⟨179, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨3781, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨2311, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨3993, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 73) (by norm_num) ⟨167, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨4099, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 79) (by norm_num) ⟨157, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨1787, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 101) (by norm_num) ⟨127, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨4311, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 13) (by norm_num) ⟨1003, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨2629, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨4417, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 19) (by norm_num) ⟨703, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 110) s110 hL hpos hn hp hm
  have e : P.take 111 ++ [127] = P.take 112 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s112 : pre 112 = P.take 113 := by
  have hL : (P.take 112).getLastD 1 = 127 := by decide
  have hp : (127 * 124 + 1).Prime := by norm_num
  have hn : 124 ∉ P.take 112 := by decide
  have hpos : 0 < 124 := by norm_num
  have hm : ∀ j, j < 124 → j ∉ P.take 112 → ¬ (127 * j + 1).Prime := by
    have hcov : ∀ j, j < 124 → (j ∈ P.take 112 ∨ j ∈ [0, 101, 103, 107, 109, 113, 115, 116, 117, 118, 121, 122, 123]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6414, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6541, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6795, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6922, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7176, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7303, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨4911, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7430, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨2141, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7684, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨5165, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7811, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 111) s111 hL hpos hn hp hm
  have e : P.take 112 ++ [124] = P.take 113 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s113 : pre 113 = P.take 114 := by
  have hL : (P.take 113).getLastD 1 = 124 := by decide
  have hp : (124 * 118 + 1).Prime := by norm_num
  have hn : 118 ∉ P.take 113 := by decide
  have hpos : 0 < 118 := by norm_num
  have hm : ∀ j, j < 118 → j ∉ P.take 113 → ¬ (124 * j + 1).Prime := by
    have hcov : ∀ j, j < 118 → (j ∈ P.take 113 ∨ j ∈ [0, 101, 103, 107, 109, 113, 115, 116, 117]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨4175, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 53) (by norm_num) ⟨241, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨4423, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨1931, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨4671, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 13) (by norm_num) ⟨1097, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨4795, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 11) (by norm_num) ⟨1319, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 112) s112 hL hpos hn hp hm
  have e : P.take 113 ++ [118] = P.take 114 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s114 : pre 114 = P.take 115 := by
  have hL : (P.take 114).getLastD 1 = 118 := by decide
  have hp : (118 * 117 + 1).Prime := by norm_num
  have hn : 117 ∉ P.take 114 := by decide
  have hpos : 0 < 117 := by norm_num
  have hm : ∀ j, j < 117 → j ∉ P.take 114 → ¬ (118 * j + 1).Prime := by
    have hcov : ∀ j, j < 117 → (j ∈ P.take 114 ∨ j ∈ [0, 101, 103, 107, 109, 113, 115, 116]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨3973, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨2431, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨4209, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 19) (by norm_num) ⟨677, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨4445, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 41) (by norm_num) ⟨331, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨4563, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 113) s113 hL hpos hn hp hm
  have e : P.take 114 ++ [117] = P.take 115 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s115 : pre 115 = P.take 116 := by
  have hL : (P.take 115).getLastD 1 = 117 := by decide
  have hp : (117 * 134 + 1).Prime := by norm_num
  have hn : 134 ∉ P.take 115 := by decide
  have hpos : 0 < 134 := by norm_num
  have hm : ∀ j, j < 134 → j ∉ P.take 115 → ¬ (117 * j + 1).Prime := by
    have hcov : ∀ j, j < 134 → (j ∈ P.take 115 ∨ j ∈ [0, 101, 103, 107, 109, 113, 115, 116, 121, 122, 123, 125, 126, 128, 129, 130, 131, 132, 133]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨5909, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6026, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6260, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6377, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6611, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6728, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨1939, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7079, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨2855, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7196, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7313, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 23) (by norm_num) ⟨641, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 17) (by norm_num) ⟨881, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7547, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨2173, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7664, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨3089, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7781, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 114) s114 hL hpos hn hp hm
  have e : P.take 115 ++ [134] = P.take 116 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s116 : pre 116 = P.take 117 := by
  have hL : (P.take 116).getLastD 1 = 134 := by decide
  have hp : (134 * 122 + 1).Prime := by norm_num
  have hn : 122 ∉ P.take 116 := by decide
  have hpos : 0 < 122 := by norm_num
  have hm : ∀ j, j < 122 → j ∉ P.take 116 → ¬ (134 * j + 1).Prime := by
    have hcov : ∀ j, j < 122 → (j ∈ P.take 116 ∨ j ∈ [0, 101, 103, 107, 109, 113, 115, 116, 121]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨2707, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨4601, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 13) (by norm_num) ⟨1103, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨4869, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 19) (by norm_num) ⟨797, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨5137, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨3109, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨5405, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 115) s115 hL hpos hn hp hm
  have e : P.take 116 ++ [122] = P.take 117 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s117 : pre 117 = P.take 118 := by
  have hL : (P.take 117).getLastD 1 = 122 := by decide
  have hp : (122 * 101 + 1).Prime := by norm_num
  have hn : 101 ∉ P.take 117 := by decide
  have hpos : 0 < 101 := by norm_num
  have hm : ∀ j, j < 101 → j ∉ P.take 117 → ¬ (122 * j + 1).Prime := by
    have hcov : ∀ j, j < 101 → (j ∈ P.take 117 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 116) s116 hL hpos hn hp hm
  have e : P.take 117 ++ [101] = P.take 118 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s118 : pre 118 = P.take 119 := by
  have hL : (P.take 118).getLastD 1 = 101 := by decide
  have hp : (101 * 116 + 1).Prime := by norm_num
  have hn : 116 ∉ P.take 118 := by decide
  have hpos : 0 < 116 := by norm_num
  have hm : ∀ j, j < 116 → j ∉ P.take 118 → ¬ (101 * j + 1).Prime := by
    have hcov : ∀ j, j < 116 → (j ∈ P.take 118 ∨ j ∈ [0, 103, 107, 109, 113, 115]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨5202, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨5404, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨5505, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨5707, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨5808, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 117) s117 hL hpos hn hp hm
  have e : P.take 118 ++ [116] = P.take 119 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s119 : pre 119 = P.take 120 := by
  have hL : (P.take 119).getLastD 1 = 116 := by decide
  have hp : (116 * 107 + 1).Prime := by norm_num
  have hn : 107 ∉ P.take 119 := by decide
  have hpos : 0 < 107 := by norm_num
  have hm : ∀ j, j < 107 → j ∉ P.take 119 → ¬ (116 * j + 1).Prime := by
    have hcov : ∀ j, j < 107 → (j ∈ P.take 119 ∨ j ∈ [0, 103]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨3983, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 118) s118 hL hpos hn hp hm
  have e : P.take 119 ++ [107] = P.take 120 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s120 : pre 120 = P.take 121 := by
  have hL : (P.take 120).getLastD 1 = 107 := by decide
  have hp : (107 * 128 + 1).Prime := by norm_num
  have hn : 128 ∉ P.take 120 := by decide
  have hpos : 0 < 128 := by norm_num
  have hm : ∀ j, j < 128 → j ∉ P.take 120 → ¬ (107 * j + 1).Prime := by
    have hcov : ∀ j, j < 128 → (j ∈ P.take 120 ∨ j ∈ [0, 103, 109, 113, 115, 121, 123, 125, 126]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨5511, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨5832, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6046, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6153, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6474, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6581, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6688, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 97) (by norm_num) ⟨139, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 119) s119 hL hpos hn hp hm
  have e : P.take 120 ++ [128] = P.take 121 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s121 : pre 121 = P.take 122 := by
  have hL : (P.take 121).getLastD 1 = 128 := by decide
  have hp : (128 * 125 + 1).Prime := by norm_num
  have hn : 125 ∉ P.take 121 := by decide
  have hpos : 0 < 125 := by norm_num
  have hm : ∀ j, j < 125 → j ∉ P.take 121 → ¬ (128 * j + 1).Prime := by
    have hcov : ∀ j, j < 125 → (j ∈ P.take 121 ∨ j ∈ [0, 103, 109, 113, 115, 121, 123]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨4395, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨4651, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨2893, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨4907, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨5163, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨3149, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 120) s120 hL hpos hn hp hm
  have e : P.take 121 ++ [125] = P.take 122 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s122 : pre 122 = P.take 123 := by
  have hL : (P.take 122).getLastD 1 = 125 := by decide
  have hp : (125 * 146 + 1).Prime := by norm_num
  have hn : 146 ∉ P.take 122 := by decide
  have hpos : 0 < 146 := by norm_num
  have hm : ∀ j, j < 146 → j ∉ P.take 122 → ¬ (125 * j + 1).Prime := by
    have hcov : ∀ j, j < 146 → (j ∈ P.take 122 ∨ j ∈ [0, 103, 109, 113, 115, 121, 123, 126, 129, 130, 131, 132, 133, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6438, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6813, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7063, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7188, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7563, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7688, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 19) (by norm_num) ⟨829, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨8063, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨5417, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨8188, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 29) (by norm_num) ⟨569, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨8313, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨8438, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨5667, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨8563, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 13) (by norm_num) ⟨1327, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨8688, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 11) (by norm_num) ⟨1591, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨8813, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨5917, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨8938, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 47) (by norm_num) ⟨383, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨9063, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 121) s121 hL hpos hn hp hm
  have e : P.take 122 ++ [146] = P.take 123 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s123 : pre 123 = P.take 124 := by
  have hL : (P.take 123).getLastD 1 = 146 := by decide
  have hp : (146 * 123 + 1).Prime := by norm_num
  have hn : 123 ∉ P.take 123 := by decide
  have hpos : 0 < 123 := by norm_num
  have hm : ∀ j, j < 123 → j ∉ P.take 123 → ¬ (146 * j + 1).Prime := by
    have hcov : ∀ j, j < 123 → (j ∈ P.take 123 ∨ j ∈ [0, 103, 109, 113, 115, 121]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨5013, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨5305, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨2357, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨5597, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨5889, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 122) s122 hL hpos hn hp hm
  have e : P.take 123 ++ [123] = P.take 124 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s124 : pre 124 = P.take 125 := by
  have hL : (P.take 124).getLastD 1 = 123 := by decide
  have hp : (123 * 130 + 1).Prime := by norm_num
  have hn : 130 ∉ P.take 124 := by decide
  have hpos : 0 < 130 := by norm_num
  have hm : ∀ j, j < 130 → j ∉ P.take 124 → ¬ (123 * j + 1).Prime := by
    have hcov : ∀ j, j < 130 → (j ∈ P.take 124 ∨ j ∈ [0, 103, 109, 113, 115, 121, 126, 129]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6335, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6704, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6950, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7073, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7442, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 11) (by norm_num) ⟨1409, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7934, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 123) s123 hL hpos hn hp hm
  have e : P.take 124 ++ [130] = P.take 125 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s125 : pre 125 = P.take 126 := by
  have hL : (P.take 125).getLastD 1 = 130 := by decide
  have hp : (130 * 115 + 1).Prime := by norm_num
  have hn : 115 ∉ P.take 125 := by decide
  have hpos : 0 < 115 := by norm_num
  have hm : ∀ j, j < 115 → j ∉ P.take 125 → ¬ (130 * j + 1).Prime := by
    have hcov : ∀ j, j < 115 → (j ∈ P.take 125 ∨ j ∈ [0, 103, 109, 113]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨1913, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 37) (by norm_num) ⟨383, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨4897, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 124) s124 hL hpos hn hp hm
  have e : P.take 125 ++ [115] = P.take 126 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s126 : pre 126 = P.take 127 := by
  have hL : (P.take 126).getLastD 1 = 115 := by decide
  have hp : (115 * 136 + 1).Prime := by norm_num
  have hn : 136 ∉ P.take 126 := by decide
  have hpos : 0 < 136 := by norm_num
  have hm : ∀ j, j < 136 → j ∉ P.take 126 → ¬ (115 * j + 1).Prime := by
    have hcov : ∀ j, j < 136 → (j ∈ P.take 126 ∨ j ∈ [0, 103, 109, 113, 121, 126, 129, 131, 132, 133, 135]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨5923, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6268, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6498, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6958, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 43) (by norm_num) ⟨337, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7418, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7533, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 17) (by norm_num) ⟨893, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7648, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7763, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 125) s125 hL hpos hn hp hm
  have e : P.take 126 ++ [136] = P.take 127 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s127 : pre 127 = P.take 128 := by
  have hL : (P.take 127).getLastD 1 = 136 := by decide
  have hp : (136 * 103 + 1).Prime := by norm_num
  have hn : 103 ∉ P.take 127 := by decide
  have hpos : 0 < 103 := by norm_num
  have hm : ∀ j, j < 103 → j ∉ P.take 127 → ¬ (136 * j + 1).Prime := by
    have hcov : ∀ j, j < 103 → (j ∈ P.take 127 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 126) s126 hL hpos hn hp hm
  have e : P.take 127 ++ [103] = P.take 128 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s128 : pre 128 = P.take 129 := by
  have hL : (P.take 128).getLastD 1 = 103 := by decide
  have hp : (103 * 126 + 1).Prime := by norm_num
  have hn : 126 ∉ P.take 128 := by decide
  have hpos : 0 < 126 := by norm_num
  have hm : ∀ j, j < 126 → j ∉ P.take 128 → ¬ (103 * j + 1).Prime := by
    have hcov : ∀ j, j < 126 → (j ∈ P.take 128 ∨ j ∈ [0, 109, 113, 121]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨5614, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨5820, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6232, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 127) s127 hL hpos hn hp hm
  have e : P.take 128 ++ [126] = P.take 129 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s129 : pre 129 = P.take 130 := by
  have hL : (P.take 129).getLastD 1 = 126 := by decide
  have hp : (126 * 132 + 1).Prime := by norm_num
  have hn : 132 ∉ P.take 129 := by decide
  have hpos : 0 < 132 := by norm_num
  have hm : ∀ j, j < 132 → j ∉ P.take 129 → ¬ (126 * j + 1).Prime := by
    have hcov : ∀ j, j < 132 → (j ∈ P.take 129 ∨ j ∈ [0, 109, 113, 121, 129, 131]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨2747, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 29) (by norm_num) ⟨491, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 79) (by norm_num) ⟨193, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨3251, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 17) (by norm_num) ⟨971, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 128) s128 hL hpos hn hp hm
  have e : P.take 129 ++ [132] = P.take 130 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s130 : pre 130 = P.take 131 := by
  have hL : (P.take 130).getLastD 1 = 132 := by decide
  have hp : (132 * 109 + 1).Prime := by norm_num
  have hn : 109 ∉ P.take 130 := by decide
  have hpos : 0 < 109 := by norm_num
  have hm : ∀ j, j < 109 → j ∉ P.take 130 → ¬ (132 * j + 1).Prime := by
    have hcov : ∀ j, j < 109 → (j ∈ P.take 130 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 129) s129 hL hpos hn hp hm
  have e : P.take 130 ++ [109] = P.take 131 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s131 : pre 131 = P.take 132 := by
  have hL : (P.take 131).getLastD 1 = 109 := by decide
  have hp : (109 * 154 + 1).Prime := by norm_num
  have hn : 154 ∉ P.take 131 := by decide
  have hpos : 0 < 154 := by norm_num
  have hm : ∀ j, j < 154 → j ∉ P.take 131 → ¬ (109 * j + 1).Prime := by
    have hcov : ∀ j, j < 154 → (j ∈ P.take 131 ∨ j ∈ [0, 113, 121, 129, 131, 133, 135, 137, 138, 139, 140, 141, 142, 143, 144, 145, 147, 148, 149, 150, 151, 152, 153]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6159, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6595, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7031, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7140, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7249, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7358, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7467, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨2149, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7576, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨5087, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7685, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 23) (by norm_num) ⟨673, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7794, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 11) (by norm_num) ⟨1427, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7903, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨8012, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 13) (by norm_num) ⟨1241, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨8121, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 83) (by norm_num) ⟨197, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨8230, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨5523, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨8339, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 130) s130 hL hpos hn hp hm
  have e : P.take 131 ++ [154] = P.take 132 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s132 : pre 132 = P.take 133 := by
  have hL : (P.take 132).getLastD 1 = 154 := by decide
  have hp : (154 * 129 + 1).Prime := by norm_num
  have hn : 129 ∉ P.take 132 := by decide
  have hpos : 0 < 129 := by norm_num
  have hm : ∀ j, j < 129 → j ∉ P.take 132 → ¬ (154 * j + 1).Prime := by
    have hcov : ∀ j, j < 129 → (j ∈ P.take 132 ∨ j ∈ [0, 113, 121]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨5801, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨3727, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 131) s131 hL hpos hn hp hm
  have e : P.take 132 ++ [129] = P.take 133 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s133 : pre 133 = P.take 134 := by
  have hL : (P.take 133).getLastD 1 = 129 := by decide
  have hp : (129 * 140 + 1).Prime := by norm_num
  have hn : 140 ∉ P.take 133 := by decide
  have hpos : 0 < 140 := by norm_num
  have hm : ∀ j, j < 140 → j ∉ P.take 133 → ¬ (129 * j + 1).Prime := by
    have hcov : ∀ j, j < 140 → (j ∈ P.take 133 ∨ j ∈ [0, 113, 121, 131, 133, 135, 137, 138, 139]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7289, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7805, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨8450, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨8579, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨8708, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨8837, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 19) (by norm_num) ⟨937, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨8966, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 132) s132 hL hpos hn hp hm
  have e : P.take 133 ++ [140] = P.take 134 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s134 : pre 134 = P.take 135 := by
  have hL : (P.take 134).getLastD 1 = 140 := by decide
  have hp : (140 * 131 + 1).Prime := by norm_num
  have hn : 131 ∉ P.take 134 := by decide
  have hpos : 0 < 131 := by norm_num
  have hm : ∀ j, j < 131 → j ∉ P.take 134 → ¬ (140 * j + 1).Prime := by
    have hcov : ∀ j, j < 131 → (j ∈ P.take 134 ∨ j ∈ [0, 113, 121]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 13) (by norm_num) ⟨1217, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨5647, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 133) s133 hL hpos hn hp hm
  have e : P.take 134 ++ [131] = P.take 135 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s135 : pre 135 = P.take 136 := by
  have hL : (P.take 135).getLastD 1 = 131 := by decide
  have hp : (131 * 152 + 1).Prime := by norm_num
  have hn : 152 ∉ P.take 135 := by decide
  have hpos : 0 < 152 := by norm_num
  have hm : ∀ j, j < 152 → j ∉ P.take 135 → ¬ (131 * j + 1).Prime := by
    have hcov : ∀ j, j < 152 → (j ∈ P.take 135 ∨ j ∈ [0, 113, 121, 133, 135, 137, 138, 139, 141, 142, 143, 144, 145, 147, 148, 149, 150, 151]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7402, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7926, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨8712, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨8843, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨8974, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 101) (by norm_num) ⟨179, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨9105, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨9236, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨6201, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨9367, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨3773, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨9498, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨9629, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨6463, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨9760, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 43) (by norm_num) ⟨457, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨9891, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 134) s134 hL hpos hn hp hm
  have e : P.take 135 ++ [152] = P.take 136 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s136 : pre 136 = P.take 137 := by
  have hL : (P.take 136).getLastD 1 = 152 := by decide
  have hp : (152 * 135 + 1).Prime := by norm_num
  have hn : 135 ∉ P.take 136 := by decide
  have hpos : 0 < 135 := by norm_num
  have hm : ∀ j, j < 135 → j ∉ P.take 136 → ¬ (152 * j + 1).Prime := by
    have hcov : ∀ j, j < 135 → (j ∈ P.take 136 ∨ j ∈ [0, 113, 121, 133]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 89) (by norm_num) ⟨193, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨6131, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨6739, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 135) s135 hL hpos hn hp hm
  have e : P.take 136 ++ [135] = P.take 137 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s137 : pre 137 = P.take 138 := by
  have hL : (P.take 137).getLastD 1 = 135 := by decide
  have hp : (135 * 144 + 1).Prime := by norm_num
  have hn : 144 ∉ P.take 137 := by decide
  have hpos : 0 < 144 := by norm_num
  have hm : ∀ j, j < 144 → j ∉ P.take 137 → ¬ (135 * j + 1).Prime := by
    have hcov : ∀ j, j < 144 → (j ∈ P.take 137 ∨ j ∈ [0, 113, 121, 133, 137, 138, 139, 141, 142, 143]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7628, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨8168, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨8978, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨9248, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 31) (by norm_num) ⟨601, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨9383, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨9518, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 19) (by norm_num) ⟨1009, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨9653, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 136) s136 hL hpos hn hp hm
  have e : P.take 137 ++ [144] = P.take 138 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s138 : pre 138 = P.take 139 := by
  have hL : (P.take 138).getLastD 1 = 144 := by decide
  have hp : (144 * 113 + 1).Prime := by norm_num
  have hn : 113 ∉ P.take 138 := by decide
  have hpos : 0 < 113 := by norm_num
  have hm : ∀ j, j < 113 → j ∉ P.take 138 → ¬ (144 * j + 1).Prime := by
    have hcov : ∀ j, j < 113 → (j ∈ P.take 138 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 137) s137 hL hpos hn hp hm
  have e : P.take 138 ++ [113] = P.take 139 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s139 : pre 139 = P.take 140 := by
  have hL : (P.take 139).getLastD 1 = 113 := by decide
  have hp : (113 * 162 + 1).Prime := by norm_num
  have hn : 162 ∉ P.take 139 := by decide
  have hpos : 0 < 162 := by norm_num
  have hm : ∀ j, j < 162 → j ∉ P.take 139 → ¬ (113 * j + 1).Prime := by
    have hcov : ∀ j, j < 162 → (j ∈ P.take 139 ∨ j ∈ [0, 121, 133, 137, 138, 139, 141, 142, 143, 145, 147, 148, 149, 150, 151, 153, 155, 156, 157, 158, 159, 160, 161]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨6837, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7515, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7741, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨3119, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7854, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨7967, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨5349, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨8080, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨8193, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨8306, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨5575, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨8419, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 11) (by norm_num) ⟨1541, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨8532, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨8645, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨8758, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 17) (by norm_num) ⟨1037, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨8871, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨3571, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨8984, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨6027, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨9097, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 138) s138 hL hpos hn hp hm
  have e : P.take 139 ++ [162] = P.take 140 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s140 : pre 140 = P.take 141 := by
  have hL : (P.take 140).getLastD 1 = 162 := by decide
  have hp : (162 * 121 + 1).Prime := by norm_num
  have hn : 121 ∉ P.take 140 := by decide
  have hpos : 0 < 121 := by norm_num
  have hm : ∀ j, j < 121 → j ∉ P.take 140 → ¬ (162 * j + 1).Prime := by
    have hcov : ∀ j, j < 121 → (j ∈ P.take 140 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 139) s139 hL hpos hn hp hm
  have e : P.take 140 ++ [121] = P.take 141 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s141 : pre 141 = P.take 142 := by
  have hL : (P.take 141).getLastD 1 = 121 := by decide
  have hp : (121 * 138 + 1).Prime := by norm_num
  have hn : 138 ∉ P.take 141 := by decide
  have hpos : 0 < 138 := by norm_num
  have hm : ∀ j, j < 138 → j ∉ P.take 141 → ¬ (121 * j + 1).Prime := by
    have hcov : ∀ j, j < 138 → (j ∈ P.take 141 ∨ j ∈ [0, 133, 137]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨8047, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨8289, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 140) s140 hL hpos hn hp hm
  have e : P.take 141 ++ [138] = P.take 142 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s142 : pre 142 = P.take 143 := by
  have hL : (P.take 142).getLastD 1 = 138 := by decide
  have hp : (138 * 139 + 1).Prime := by norm_num
  have hn : 139 ∉ P.take 142 := by decide
  have hpos : 0 < 139 := by norm_num
  have hm : ∀ j, j < 139 → j ∉ P.take 142 → ¬ (138 * j + 1).Prime := by
    have hcov : ∀ j, j < 139 → (j ∈ P.take 142 ∨ j ∈ [0, 133, 137]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨3671, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨2701, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 141) s141 hL hpos hn hp hm
  have e : P.take 142 ++ [139] = P.take 143 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s143 : pre 143 = P.take 144 := by
  have hL : (P.take 143).getLastD 1 = 139 := by decide
  have hp : (139 * 142 + 1).Prime := by norm_num
  have hn : 142 ∉ P.take 143 := by decide
  have hpos : 0 < 142 := by norm_num
  have hm : ∀ j, j < 142 → j ∉ P.take 143 → ¬ (139 * j + 1).Prime := by
    have hcov : ∀ j, j < 142 → (j ∈ P.take 143 ∨ j ∈ [0, 133, 137, 141]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨9244, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨9522, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨9800, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 142) s142 hL hpos hn hp hm
  have e : P.take 143 ++ [142] = P.take 144 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s144 : pre 144 = P.take 145 := by
  have hL : (P.take 144).getLastD 1 = 142 := by decide
  have hp : (142 * 141 + 1).Prime := by norm_num
  have hn : 141 ∉ P.take 144 := by decide
  have hpos : 0 < 141 := by norm_num
  have hm : ∀ j, j < 141 → j ∉ P.take 144 → ¬ (142 * j + 1).Prime := by
    have hcov : ∀ j, j < 141 → (j ∈ P.take 144 ∨ j ∈ [0, 133, 137]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 11) (by norm_num) ⟨1717, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨6485, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 143) s143 hL hpos hn hp hm
  have e : P.take 144 ++ [141] = P.take 145 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s145 : pre 145 = P.take 146 := by
  have hL : (P.take 145).getLastD 1 = 141 := by decide
  have hp : (141 * 156 + 1).Prime := by norm_num
  have hn : 156 ∉ P.take 145 := by decide
  have hpos : 0 < 156 := by norm_num
  have hm : ∀ j, j < 156 → j ∉ P.take 145 → ¬ (141 * j + 1).Prime := by
    have hcov : ∀ j, j < 156 → (j ∈ P.take 145 ∨ j ∈ [0, 133, 137, 143, 145, 147, 148, 149, 150, 151, 153, 155]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨9377, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨9659, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨10082, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨10223, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨10364, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 41) (by norm_num) ⟨509, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨10505, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 13) (by norm_num) ⟨1627, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨10646, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨10787, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨10928, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 144) s144 hL hpos hn hp hm
  have e : P.take 145 ++ [156] = P.take 146 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s146 : pre 146 = P.take 147 := by
  have hL : (P.take 146).getLastD 1 = 156 := by decide
  have hp : (156 * 133 + 1).Prime := by norm_num
  have hn : 133 ∉ P.take 146 := by decide
  have hpos : 0 < 133 := by norm_num
  have hm : ∀ j, j < 133 → j ∉ P.take 146 → ¬ (156 * j + 1).Prime := by
    have hcov : ∀ j, j < 133 → (j ∈ P.take 146 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 145) s145 hL hpos hn hp hm
  have e : P.take 146 ++ [133] = P.take 147 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s147 : pre 147 = P.take 148 := by
  have hL : (P.take 147).getLastD 1 = 133 := by decide
  have hp : (133 * 166 + 1).Prime := by norm_num
  have hn : 166 ∉ P.take 147 := by decide
  have hpos : 0 < 166 := by norm_num
  have hm : ∀ j, j < 166 → j ∉ P.take 147 → ¬ (133 * j + 1).Prime := by
    have hcov : ∀ j, j < 166 → (j ∈ P.take 147 ∨ j ∈ [0, 137, 143, 145, 147, 148, 149, 150, 151, 153, 155, 157, 158, 159, 160, 161, 163, 164, 165]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨9111, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨9510, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨9643, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨9776, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨3937, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨9909, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 71) (by norm_num) ⟨281, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨10042, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨10175, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨10308, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨10441, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨7005, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨10574, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 13) (by norm_num) ⟨1637, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨10707, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨10840, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨7271, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨10973, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 146) s146 hL hpos hn hp hm
  have e : P.take 147 ++ [166] = P.take 148 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s148 : pre 148 = P.take 149 := by
  have hL : (P.take 148).getLastD 1 = 166 := by decide
  have hp : (166 * 145 + 1).Prime := by norm_num
  have hn : 145 ∉ P.take 148 := by decide
  have hpos : 0 < 145 := by norm_num
  have hm : ∀ j, j < 145 → j ∉ P.take 148 → ¬ (166 * j + 1).Prime := by
    have hcov : ∀ j, j < 145 → (j ∈ P.take 148 ∨ j ∈ [0, 137, 143]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨7581, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨7913, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 147) s147 hL hpos hn hp hm
  have e : P.take 148 ++ [145] = P.take 149 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s149 : pre 149 = P.take 150 := by
  have hL : (P.take 149).getLastD 1 = 145 := by decide
  have hp : (145 * 150 + 1).Prime := by norm_num
  have hn : 150 ∉ P.take 149 := by decide
  have hpos : 0 < 150 := by norm_num
  have hm : ∀ j, j < 150 → j ∉ P.take 149 → ¬ (145 * j + 1).Prime := by
    have hcov : ∀ j, j < 150 → (j ∈ P.take 149 ∨ j ∈ [0, 137, 143, 147, 148, 149]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨9933, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨10368, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨10658, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 11) (by norm_num) ⟨1951, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨10803, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 148) s148 hL hpos hn hp hm
  have e : P.take 149 ++ [150] = P.take 150 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s150 : pre 150 = P.take 151 := by
  have hL : (P.take 150).getLastD 1 = 150 := by decide
  have hp : (150 * 137 + 1).Prime := by norm_num
  have hn : 137 ∉ P.take 150 := by decide
  have hpos : 0 < 137 := by norm_num
  have hm : ∀ j, j < 137 → j ∉ P.take 150 → ¬ (150 * j + 1).Prime := by
    have hcov : ∀ j, j < 137 → (j ∈ P.take 150 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 149) s149 hL hpos hn hp hm
  have e : P.take 150 ++ [137] = P.take 151 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s151 : pre 151 = P.take 152 := by
  have hL : (P.take 151).getLastD 1 = 137 := by decide
  have hp : (137 * 158 + 1).Prime := by norm_num
  have hn : 158 ∉ P.take 151 := by decide
  have hpos : 0 < 158 := by norm_num
  have hm : ∀ j, j < 158 → j ∉ P.take 151 → ¬ (137 * j + 1).Prime := by
    have hcov : ∀ j, j < 158 → (j ∈ P.take 151 ∨ j ∈ [0, 143, 147, 148, 149, 151, 153, 155, 157]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨9796, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨10070, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨6759, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨10207, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨10344, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨10481, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨10618, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨10755, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 150) s150 hL hpos hn hp hm
  have e : P.take 151 ++ [158] = P.take 152 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s152 : pre 152 = P.take 153 := by
  have hL : (P.take 152).getLastD 1 = 158 := by decide
  have hp : (158 * 147 + 1).Prime := by norm_num
  have hn : 147 ∉ P.take 152 := by decide
  have hpos : 0 < 147 := by norm_num
  have hm : ∀ j, j < 147 → j ∉ P.take 152 → ¬ (158 * j + 1).Prime := by
    have hcov : ∀ j, j < 147 → (j ∈ P.take 152 ∨ j ∈ [0, 143]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨4519, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 151) s151 hL hpos hn hp hm
  have e : P.take 152 ++ [147] = P.take 153 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s153 : pre 153 = P.take 154 := by
  have hL : (P.take 153).getLastD 1 = 147 := by decide
  have hp : (147 * 148 + 1).Prime := by norm_num
  have hn : 148 ∉ P.take 153 := by decide
  have hpos : 0 < 148 := by norm_num
  have hm : ∀ j, j < 148 → j ∉ P.take 153 → ¬ (147 * j + 1).Prime := by
    have hcov : ∀ j, j < 148 → (j ∈ P.take 153 ∨ j ∈ [0, 143]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨10511, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 152) s152 hL hpos hn hp hm
  have e : P.take 153 ++ [148] = P.take 154 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s154 : pre 154 = P.take 155 := by
  have hL : (P.take 154).getLastD 1 = 148 := by decide
  have hp : (148 * 151 + 1).Prime := by norm_num
  have hn : 151 ∉ P.take 154 := by decide
  have hpos : 0 < 151 := by norm_num
  have hm : ∀ j, j < 151 → j ∉ P.take 154 → ¬ (148 * j + 1).Prime := by
    have hcov : ∀ j, j < 151 → (j ∈ P.take 154 ∨ j ∈ [0, 143, 149]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨7055, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨7351, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 153) s153 hL hpos hn hp hm
  have e : P.take 154 ++ [151] = P.take 155 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s155 : pre 155 = P.take 156 := by
  have hL : (P.take 155).getLastD 1 = 151 := by decide
  have hp : (151 * 178 + 1).Prime := by norm_num
  have hn : 178 ∉ P.take 155 := by decide
  have hpos : 0 < 178 := by norm_num
  have hm : ∀ j, j < 178 → j ∉ P.take 155 → ¬ (151 * j + 1).Prime := by
    have hcov : ∀ j, j < 178 → (j ∈ P.take 155 ∨ j ∈ [0, 143, 149, 153, 155, 157, 159, 160, 161, 163, 164, 165, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨10797, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨11250, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨11552, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨11703, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨11854, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨12005, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 37) (by norm_num) ⟨653, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨12156, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨12307, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨8255, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨12458, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨12609, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 23) (by norm_num) ⟨1103, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨12760, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨8557, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨12911, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 19) (by norm_num) ⟨1367, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨13062, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨5255, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨13213, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨8859, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨13364, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 154) s154 hL hpos hn hp hm
  have e : P.take 155 ++ [178] = P.take 156 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s156 : pre 156 = P.take 157 := by
  have hL : (P.take 156).getLastD 1 = 178 := by decide
  have hp : (178 * 157 + 1).Prime := by norm_num
  have hn : 157 ∉ P.take 156 := by decide
  have hpos : 0 < 157 := by norm_num
  have hm : ∀ j, j < 157 → j ∉ P.take 156 → ¬ (178 * j + 1).Prime := by
    have hcov : ∀ j, j < 157 → (j ∈ P.take 156 ∨ j ∈ [0, 143, 149, 153, 155]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨8485, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨8841, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨5447, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨9197, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 155) s155 hL hpos hn hp hm
  have e : P.take 156 ++ [157] = P.take 157 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s157 : pre 157 = P.take 158 := by
  have hL : (P.take 157).getLastD 1 = 157 := by decide
  have hp : (157 * 160 + 1).Prime := by norm_num
  have hn : 160 ∉ P.take 157 := by decide
  have hpos : 0 < 160 := by norm_num
  have hm : ∀ j, j < 160 → j ∉ P.take 157 → ¬ (157 * j + 1).Prime := by
    have hcov : ∀ j, j < 160 → (j ∈ P.take 157 ∨ j ∈ [0, 143, 149, 153, 155, 159]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨11226, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨11697, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨12011, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨12168, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨12482, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 156) s156 hL hpos hn hp hm
  have e : P.take 157 ++ [160] = P.take 158 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s158 : pre 158 = P.take 159 := by
  have hL : (P.take 158).getLastD 1 = 160 := by decide
  have hp : (160 * 153 + 1).Prime := by norm_num
  have hn : 153 ∉ P.take 158 := by decide
  have hpos : 0 < 153 := by norm_num
  have hm : ∀ j, j < 153 → j ∉ P.take 158 → ¬ (160 * j + 1).Prime := by
    have hcov : ∀ j, j < 153 → (j ∈ P.take 158 ∨ j ∈ [0, 143, 149]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨7627, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨7947, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 157) s157 hL hpos hn hp hm
  have e : P.take 158 ++ [153] = P.take 159 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s159 : pre 159 = P.take 160 := by
  have hL : (P.take 159).getLastD 1 = 153 := by decide
  have hp : (153 * 172 + 1).Prime := by norm_num
  have hn : 172 ∉ P.take 159 := by decide
  have hpos : 0 < 172 := by norm_num
  have hm : ∀ j, j < 172 → j ∉ P.take 159 → ¬ (153 * j + 1).Prime := by
    have hcov : ∀ j, j < 172 → (j ∈ P.take 159 ∨ j ∈ [0, 143, 149, 155, 159, 161, 163, 164, 165, 167, 168, 169, 170, 171]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨10940, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨11399, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨11858, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨12164, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨12317, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨12470, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 23) (by norm_num) ⟨1091, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨12623, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨12776, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨5141, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨12929, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 19) (by norm_num) ⟨1369, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨13082, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 158) s158 hL hpos hn hp hm
  have e : P.take 159 ++ [172] = P.take 160 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s160 : pre 160 = P.take 161 := by
  have hL : (P.take 160).getLastD 1 = 172 := by decide
  have hp : (172 * 183 + 1).Prime := by norm_num
  have hn : 183 ∉ P.take 160 := by decide
  have hpos : 0 < 183 := by norm_num
  have hm : ∀ j, j < 183 → j ∉ P.take 160 → ¬ (172 * j + 1).Prime := by
    have hcov : ∀ j, j < 183 → (j ∈ P.take 160 ∨ j ∈ [0, 143, 149, 155, 159, 161, 163, 164, 165, 167, 168, 169, 170, 171, 173, 174, 175, 176, 177, 179, 180, 181, 182]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨8199, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨8543, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨8887, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨3907, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨9231, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 23) (by norm_num) ⟨1219, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨9403, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 101) (by norm_num) ⟨281, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨9575, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 11) (by norm_num) ⟨2627, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 41) (by norm_num) ⟨709, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨9747, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 67) (by norm_num) ⟨439, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨9919, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 173) (by norm_num) ⟨173, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 31) (by norm_num) ⟨971, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨10091, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨6089, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨10263, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨4423, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 163) (by norm_num) ⟨191, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨10435, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 159) s159 hL hpos hn hp hm
  have e : P.take 160 ++ [183] = P.take 161 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s161 : pre 161 = P.take 162 := by
  have hL : (P.take 161).getLastD 1 = 183 := by decide
  have hp : (183 * 164 + 1).Prime := by norm_num
  have hn : 164 ∉ P.take 161 := by decide
  have hpos : 0 < 164 := by norm_num
  have hm : ∀ j, j < 164 → j ∉ P.take 161 → ¬ (183 * j + 1).Prime := by
    have hcov : ∀ j, j < 164 → (j ∈ P.take 161 ∨ j ∈ [0, 143, 149, 155, 159, 161, 163]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨13085, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨13634, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨14183, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨14549, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨14732, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨14915, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 160) s160 hL hpos hn hp hm
  have e : P.take 161 ++ [164] = P.take 162 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s162 : pre 162 = P.take 163 := by
  have hL : (P.take 162).getLastD 1 = 164 := by decide
  have hp : (164 * 165 + 1).Prime := by norm_num
  have hn : 165 ∉ P.take 162 := by decide
  have hpos : 0 < 165 := by norm_num
  have hm : ∀ j, j < 165 → j ∉ P.take 162 → ¬ (164 * j + 1).Prime := by
    have hcov : ∀ j, j < 165 → (j ∈ P.take 162 ∨ j ∈ [0, 143, 149, 155, 159, 161, 163]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 47) (by norm_num) ⟨499, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨3491, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 11) (by norm_num) ⟨2311, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 89) (by norm_num) ⟨293, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨5281, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨8911, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 161) s161 hL hpos hn hp hm
  have e : P.take 162 ++ [165] = P.take 163 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s163 : pre 163 = P.take 164 := by
  have hL : (P.take 163).getLastD 1 = 165 := by decide
  have hp : (165 * 170 + 1).Prime := by norm_num
  have hn : 170 ∉ P.take 163 := by decide
  have hpos : 0 < 170 := by norm_num
  have hm : ∀ j, j < 170 → j ∉ P.take 163 → ¬ (165 * j + 1).Prime := by
    have hcov : ∀ j, j < 170 → (j ∈ P.take 163 ∨ j ∈ [0, 143, 149, 155, 159, 161, 163, 167, 168, 169]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨11798, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨12293, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨12788, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨13118, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨13283, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨13448, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨13778, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 19) (by norm_num) ⟨1459, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨13943, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 162) s162 hL hpos hn hp hm
  have e : P.take 163 ++ [170] = P.take 164 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s164 : pre 164 = P.take 165 := by
  have hL : (P.take 164).getLastD 1 = 170 := by decide
  have hp : (170 * 159 + 1).Prime := by norm_num
  have hn : 159 ∉ P.take 164 := by decide
  have hpos : 0 < 159 := by norm_num
  have hm : ∀ j, j < 159 → j ∉ P.take 164 → ¬ (170 * j + 1).Prime := by
    have hcov : ∀ j, j < 159 → (j ∈ P.take 164 ∨ j ∈ [0, 143, 149, 155]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨3473, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 73) (by norm_num) ⟨347, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 13) (by norm_num) ⟨2027, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 163) s163 hL hpos hn hp hm
  have e : P.take 164 ++ [159] = P.take 165 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s165 : pre 165 = P.take 166 := by
  have hL : (P.take 165).getLastD 1 = 159 := by decide
  have hp : (159 * 168 + 1).Prime := by norm_num
  have hn : 168 ∉ P.take 165 := by decide
  have hpos : 0 < 168 := by norm_num
  have hm : ∀ j, j < 168 → j ∉ P.take 165 → ¬ (159 * j + 1).Prime := by
    have hcov : ∀ j, j < 168 → (j ∈ P.take 165 ∨ j ∈ [0, 143, 149, 155, 161, 163, 167]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨11369, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨11846, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨12323, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨12800, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨12959, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨13277, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 164) s164 hL hpos hn hp hm
  have e : P.take 165 ++ [168] = P.take 166 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s166 : pre 166 = P.take 167 := by
  have hL : (P.take 166).getLastD 1 = 168 := by decide
  have hp : (168 * 149 + 1).Prime := by norm_num
  have hn : 149 ∉ P.take 166 := by decide
  have hpos : 0 < 149 := by norm_num
  have hm : ∀ j, j < 149 → j ∉ P.take 166 → ¬ (168 * j + 1).Prime := by
    have hcov : ∀ j, j < 149 → (j ∈ P.take 166 ∨ j ∈ [0, 143]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨4805, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 165) s165 hL hpos hn hp hm
  have e : P.take 166 ++ [149] = P.take 167 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s167 : pre 167 = P.take 168 := by
  have hL : (P.take 167).getLastD 1 = 149 := by decide
  have hp : (149 * 180 + 1).Prime := by norm_num
  have hn : 180 ∉ P.take 167 := by decide
  have hpos : 0 < 180 := by norm_num
  have hm : ∀ j, j < 180 → j ∉ P.take 167 → ¬ (149 * j + 1).Prime := by
    have hcov : ∀ j, j < 180 → (j ∈ P.take 167 ∨ j ∈ [0, 143, 155, 161, 163, 167, 169, 171, 173, 174, 175, 176, 177, 179]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨10654, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨11548, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨11995, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨12144, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨12442, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨12591, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨12740, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨12889, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 11) (by norm_num) ⟨2357, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨13038, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨5245, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨13187, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨13336, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 166) s166 hL hpos hn hp hm
  have e : P.take 167 ++ [180] = P.take 168 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s168 : pre 168 = P.take 169 := by
  have hL : (P.take 168).getLastD 1 = 180 := by decide
  have hp : (180 * 143 + 1).Prime := by norm_num
  have hn : 143 ∉ P.take 168 := by decide
  have hpos : 0 < 143 := by norm_num
  have hm : ∀ j, j < 143 → j ∉ P.take 168 → ¬ (180 * j + 1).Prime := by
    have hcov : ∀ j, j < 143 → (j ∈ P.take 168 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 167) s167 hL hpos hn hp hm
  have e : P.take 168 ++ [143] = P.take 169 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s169 : pre 169 = P.take 170 := by
  have hL : (P.take 169).getLastD 1 = 143 := by decide
  have hp : (143 * 176 + 1).Prime := by norm_num
  have hn : 176 ∉ P.take 169 := by decide
  have hpos : 0 < 176 := by norm_num
  have hm : ∀ j, j < 176 → j ∉ P.take 169 → ¬ (143 * j + 1).Prime := by
    have hcov : ∀ j, j < 176 → (j ∈ P.take 169 ∨ j ∈ [0, 155, 161, 163, 167, 169, 171, 173, 174, 175]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨11083, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨11512, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨11655, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨11941, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨12084, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨12227, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨12370, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 149) (by norm_num) ⟨167, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨12513, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 168) s168 hL hpos hn hp hm
  have e : P.take 169 ++ [176] = P.take 170 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s170 : pre 170 = P.take 171 := by
  have hL : (P.take 170).getLastD 1 = 176 := by decide
  have hp : (176 * 155 + 1).Prime := by norm_num
  have hn : 155 ∉ P.take 170 := by decide
  have hpos : 0 < 155 := by norm_num
  have hm : ∀ j, j < 155 → j ∉ P.take 170 → ¬ (176 * j + 1).Prime := by
    have hcov : ∀ j, j < 155 → (j ∈ P.take 170 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 169) s169 hL hpos hn hp hm
  have e : P.take 170 ++ [155] = P.take 171 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s171 : pre 171 = P.take 172 := by
  have hL : (P.take 171).getLastD 1 = 155 := by decide
  have hp : (155 * 182 + 1).Prime := by norm_num
  have hn : 182 ∉ P.take 171 := by decide
  have hpos : 0 < 182 := by norm_num
  have hm : ∀ j, j < 182 → j ∉ P.take 171 → ¬ (155 * j + 1).Prime := by
    have hcov : ∀ j, j < 182 → (j ∈ P.take 171 ∨ j ∈ [0, 161, 163, 167, 169, 171, 173, 174, 175, 177, 179, 181]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨12478, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨12633, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨12943, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨13098, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨13253, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨13408, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨3853, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨13563, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨13718, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨13873, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨14028, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 170) s170 hL hpos hn hp hm
  have e : P.take 171 ++ [182] = P.take 172 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s172 : pre 172 = P.take 173 := by
  have hL : (P.take 172).getLastD 1 = 182 := by decide
  have hp : (182 * 161 + 1).Prime := by norm_num
  have hn : 161 ∉ P.take 172 := by decide
  have hpos : 0 < 161 := by norm_num
  have hm : ∀ j, j < 161 → j ∉ P.take 172 → ¬ (182 * j + 1).Prime := by
    have hcov : ∀ j, j < 161 → (j ∈ P.take 172 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 171) s171 hL hpos hn hp hm
  have e : P.take 172 ++ [161] = P.take 173 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s173 : pre 173 = P.take 174 := by
  have hL : (P.take 173).getLastD 1 = 161 := by decide
  have hp : (161 * 186 + 1).Prime := by norm_num
  have hn : 186 ∉ P.take 173 := by decide
  have hpos : 0 < 186 := by norm_num
  have hm : ∀ j, j < 186 → j ∉ P.take 173 → ¬ (161 * j + 1).Prime := by
    have hcov : ∀ j, j < 186 → (j ∈ P.take 173 ∨ j ∈ [0, 163, 167, 169, 171, 173, 174, 175, 177, 179, 181, 184, 185]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨13122, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨13444, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨13605, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨13766, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨13927, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨5603, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨14088, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨14249, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨14410, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨14571, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨9875, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨14893, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 172) s172 hL hpos hn hp hm
  have e : P.take 173 ++ [186] = P.take 174 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s174 : pre 174 = P.take 175 := by
  have hL : (P.take 174).getLastD 1 = 186 := by decide
  have hp : (186 * 163 + 1).Prime := by norm_num
  have hn : 163 ∉ P.take 174 := by decide
  have hpos : 0 < 163 := by norm_num
  have hm : ∀ j, j < 163 → j ∉ P.take 174 → ¬ (186 * j + 1).Prime := by
    have hcov : ∀ j, j < 163 → (j ∈ P.take 174 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 173) s173 hL hpos hn hp hm
  have e : P.take 174 ++ [163] = P.take 175 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s175 : pre 175 = P.take 176 := by
  have hL : (P.take 175).getLastD 1 = 163 := by decide
  have hp : (163 * 190 + 1).Prime := by norm_num
  have hn : 190 ∉ P.take 175 := by decide
  have hpos : 0 < 190 := by norm_num
  have hm : ∀ j, j < 190 → j ∉ P.take 175 → ¬ (163 * j + 1).Prime := by
    have hcov : ∀ j, j < 190 → (j ∈ P.take 175 ∨ j ∈ [0, 167, 169, 171, 173, 174, 175, 177, 179, 181, 184, 185, 187, 188, 189]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨13611, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨13774, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨13937, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨14100, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 113) (by norm_num) ⟨251, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨14263, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨14426, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨14589, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨14752, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 89) (by norm_num) ⟨337, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨15078, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨15241, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨10215, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨15404, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 174) s174 hL hpos hn hp hm
  have e : P.take 175 ++ [190] = P.take 176 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s176 : pre 176 = P.take 177 := by
  have hL : (P.take 176).getLastD 1 = 190 := by decide
  have hp : (190 * 171 + 1).Prime := by norm_num
  have hn : 171 ∉ P.take 176 := by decide
  have hpos : 0 < 171 := by norm_num
  have hm : ∀ j, j < 171 → j ∉ P.take 176 → ¬ (190 * j + 1).Prime := by
    have hcov : ∀ j, j < 171 → (j ∈ P.take 176 ∨ j ∈ [0, 167, 169]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨10577, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 163) (by norm_num) ⟨197, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 175) s175 hL hpos hn hp hm
  have e : P.take 176 ++ [171] = P.take 177 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s177 : pre 177 = P.take 178 := by
  have hL : (P.take 177).getLastD 1 = 171 := by decide
  have hp : (171 * 192 + 1).Prime := by norm_num
  have hn : 192 ∉ P.take 177 := by decide
  have hpos : 0 < 192 := by norm_num
  have hm : ∀ j, j < 192 → j ∉ P.take 177 → ¬ (171 * j + 1).Prime := by
    have hcov : ∀ j, j < 192 → (j ∈ P.take 177 ∨ j ∈ [0, 167, 169, 173, 174, 175, 177, 179, 181, 184, 185, 187, 188, 189, 191]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨14279, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨14450, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨14792, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨5951, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨14963, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨15134, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨15305, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨15476, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨6293, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨15818, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨15989, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 13) (by norm_num) ⟨2473, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨16160, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨16331, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 176) s176 hL hpos hn hp hm
  have e : P.take 177 ++ [192] = P.take 178 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s178 : pre 178 = P.take 179 := by
  have hL : (P.take 178).getLastD 1 = 192 := by decide
  have hp : (192 * 174 + 1).Prime := by norm_num
  have hn : 174 ∉ P.take 178 := by decide
  have hpos : 0 < 174 := by norm_num
  have hm : ∀ j, j < 174 → j ∉ P.take 178 → ¬ (192 * j + 1).Prime := by
    have hcov : ∀ j, j < 174 → (j ∈ P.take 178 ∨ j ∈ [0, 167, 169, 173]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨6413, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 37) (by norm_num) ⟨877, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 59) (by norm_num) ⟨563, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 177) s177 hL hpos hn hp hm
  have e : P.take 178 ++ [174] = P.take 179 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s179 : pre 179 = P.take 180 := by
  have hL : (P.take 179).getLastD 1 = 174 := by decide
  have hp : (174 * 167 + 1).Prime := by norm_num
  have hn : 167 ∉ P.take 179 := by decide
  have hpos : 0 < 167 := by norm_num
  have hm : ∀ j, j < 167 → j ∉ P.take 179 → ¬ (174 * j + 1).Prime := by
    have hcov : ∀ j, j < 167 → (j ∈ P.take 179 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 178) s178 hL hpos hn hp hm
  have e : P.take 179 ++ [167] = P.take 180 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s180 : pre 180 = P.take 181 := by
  have hL : (P.take 180).getLastD 1 = 167 := by decide
  have hp : (167 * 188 + 1).Prime := by norm_num
  have hn : 188 ∉ P.take 180 := by decide
  have hpos : 0 < 188 := by norm_num
  have hm : ∀ j, j < 188 → j ∉ P.take 180 → ¬ (167 * j + 1).Prime := by
    have hcov : ∀ j, j < 188 → (j ∈ P.take 180 ∨ j ∈ [0, 169, 173, 175, 177, 179, 181, 184, 185, 187]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨14112, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨14446, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨14613, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨14780, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨14947, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨15114, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨10243, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨15448, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨15615, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 179) s179 hL hpos hn hp hm
  have e : P.take 180 ++ [188] = P.take 181 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s181 : pre 181 = P.take 182 := by
  have hL : (P.take 181).getLastD 1 = 188 := by decide
  have hp : (188 * 185 + 1).Prime := by norm_num
  have hn : 185 ∉ P.take 181 := by decide
  have hpos : 0 < 185 := by norm_num
  have hm : ∀ j, j < 185 → j ∉ P.take 181 → ¬ (188 * j + 1).Prime := by
    have hcov : ∀ j, j < 185 → (j ∈ P.take 181 ∨ j ∈ [0, 169, 173, 175, 177, 179, 181, 184]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨10591, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨6505, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨10967, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 107) (by norm_num) ⟨311, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 73) (by norm_num) ⟨461, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨11343, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨11531, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 180) s180 hL hpos hn hp hm
  have e : P.take 181 ++ [185] = P.take 182 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s182 : pre 182 = P.take 183 := by
  have hL : (P.take 182).getLastD 1 = 185 := by decide
  have hp : (185 * 210 + 1).Prime := by norm_num
  have hn : 210 ∉ P.take 182 := by decide
  have hpos : 0 < 210 := by norm_num
  have hm : ∀ j, j < 210 → j ∉ P.take 182 → ¬ (185 * j + 1).Prime := by
    have hcov : ∀ j, j < 210 → (j ∈ P.take 182 ∨ j ∈ [0, 169, 173, 175, 177, 179, 181, 184, 187, 189, 191, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨15633, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨16003, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨16188, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨16373, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨16558, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨16743, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨11347, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨17298, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨17483, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨17668, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨17853, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 19) (by norm_num) ⟨1889, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨18038, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨12087, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨18223, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨5233, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨18408, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 163) (by norm_num) ⟨227, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨18593, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨12457, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨18778, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 11) (by norm_num) ⟨3431, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨18963, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 23) (by norm_num) ⟨1657, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨19148, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨12827, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨19333, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 181) s181 hL hpos hn hp hm
  have e : P.take 182 ++ [210] = P.take 183 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s183 : pre 183 = P.take 184 := by
  have hL : (P.take 183).getLastD 1 = 210 := by decide
  have hp : (210 * 169 + 1).Prime := by norm_num
  have hn : 169 ∉ P.take 183 := by decide
  have hpos : 0 < 169 := by norm_num
  have hm : ∀ j, j < 169 → j ∉ P.take 183 → ¬ (210 * j + 1).Prime := by
    have hcov : ∀ j, j < 169 → (j ∈ P.take 183 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 182) s182 hL hpos hn hp hm
  have e : P.take 183 ++ [169] = P.take 184 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s184 : pre 184 = P.take 185 := by
  have hL : (P.take 184).getLastD 1 = 169 := by decide
  have hp : (169 * 208 + 1).Prime := by norm_num
  have hn : 208 ∉ P.take 184 := by decide
  have hpos : 0 < 208 := by norm_num
  have hm : ∀ j, j < 208 → j ∉ P.take 184 → ¬ (169 * j + 1).Prime := by
    have hcov : ∀ j, j < 208 → (j ∈ P.take 184 ∨ j ∈ [0, 173, 175, 177, 179, 181, 184, 187, 189, 191, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨14619, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨14788, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨14957, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨15126, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨15295, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 11) (by norm_num) ⟨2827, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨15802, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨15971, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨16140, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨16309, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨10929, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨16478, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨6625, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨16647, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 109) (by norm_num) ⟨307, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨16816, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨11267, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨16985, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨4877, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨17154, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 23) (by norm_num) ⟨1499, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨17323, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨11605, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨17492, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 183) s183 hL hpos hn hp hm
  have e : P.take 184 ++ [208] = P.take 185 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s185 : pre 185 = P.take 186 := by
  have hL : (P.take 185).getLastD 1 = 208 := by decide
  have hp : (208 * 181 + 1).Prime := by norm_num
  have hn : 181 ∉ P.take 185 := by decide
  have hpos : 0 < 181 := by norm_num
  have hm : ∀ j, j < 181 → j ∉ P.take 185 → ¬ (208 * j + 1).Prime := by
    have hcov : ∀ j, j < 181 → (j ∈ P.take 185 ∨ j ∈ [0, 173, 175, 177, 179]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨11995, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 89) (by norm_num) ⟨409, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 11) (by norm_num) ⟨3347, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨12411, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 184) s184 hL hpos hn hp hm
  have e : P.take 185 ++ [181] = P.take 186 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s186 : pre 186 = P.take 187 := by
  have hL : (P.take 186).getLastD 1 = 181 := by decide
  have hp : (181 * 198 + 1).Prime := by norm_num
  have hn : 198 ∉ P.take 186 := by decide
  have hpos : 0 < 198 := by norm_num
  have hm : ∀ j, j < 198 → j ∉ P.take 186 → ¬ (181 * j + 1).Prime := by
    have hcov : ∀ j, j < 198 → (j ∈ P.take 186 ∨ j ∈ [0, 173, 175, 177, 179, 184, 187, 189, 191, 193, 194, 195, 196, 197]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨15657, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨15838, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨16019, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨16200, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨6661, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨16924, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨17105, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨17286, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨17467, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨11705, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨17648, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 13) (by norm_num) ⟨2729, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨17829, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 185) s185 hL hpos hn hp hm
  have e : P.take 186 ++ [198] = P.take 187 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s187 : pre 187 = P.take 188 := by
  have hL : (P.take 187).getLastD 1 = 198 := by decide
  have hp : (198 * 175 + 1).Prime := by norm_num
  have hn : 175 ∉ P.take 187 := by decide
  have hpos : 0 < 175 := by norm_num
  have hm : ∀ j, j < 175 → j ∉ P.take 187 → ¬ (198 * j + 1).Prime := by
    have hcov : ∀ j, j < 175 → (j ∈ P.take 187 ∨ j ∈ [0, 173]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨6851, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 186) s186 hL hpos hn hp hm
  have e : P.take 187 ++ [175] = P.take 188 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s188 : pre 188 = P.take 189 := by
  have hL : (P.take 188).getLastD 1 = 175 := by decide
  have hp : (175 * 196 + 1).Prime := by norm_num
  have hn : 196 ∉ P.take 188 := by decide
  have hpos : 0 < 196 := by norm_num
  have hm : ∀ j, j < 196 → j ∉ P.take 188 → ¬ (175 * j + 1).Prime := by
    have hcov : ∀ j, j < 196 → (j ∈ P.take 188 ∨ j ∈ [0, 173, 177, 179, 184, 187, 189, 191, 193, 194, 195]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨15138, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨15488, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨15663, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 13) (by norm_num) ⟨2477, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨16363, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨16538, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨16713, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨16888, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨11317, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨17063, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 187) s187 hL hpos hn hp hm
  have e : P.take 188 ++ [196] = P.take 189 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s189 : pre 189 = P.take 190 := by
  have hL : (P.take 189).getLastD 1 = 196 := by decide
  have hp : (196 * 177 + 1).Prime := by norm_num
  have hn : 177 ∉ P.take 189 := by decide
  have hpos : 0 < 177 := by norm_num
  have hm : ∀ j, j < 177 → j ∉ P.take 189 → ¬ (196 * j + 1).Prime := by
    have hcov : ∀ j, j < 177 → (j ∈ P.take 189 ∨ j ∈ [0, 173]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨11303, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 188) s188 hL hpos hn hp hm
  have e : P.take 189 ++ [177] = P.take 190 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s190 : pre 190 = P.take 191 := by
  have hL : (P.take 190).getLastD 1 = 177 := by decide
  have hp : (177 * 184 + 1).Prime := by norm_num
  have hn : 184 ∉ P.take 190 := by decide
  have hpos : 0 < 184 := by norm_num
  have hm : ∀ j, j < 184 → j ∉ P.take 190 → ¬ (177 * j + 1).Prime := by
    have hcov : ∀ j, j < 184 → (j ∈ P.take 190 ∨ j ∈ [0, 173, 179]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨15311, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨15842, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 189) s189 hL hpos hn hp hm
  have e : P.take 190 ++ [184] = P.take 191 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s191 : pre 191 = P.take 192 := by
  have hL : (P.take 191).getLastD 1 = 184 := by decide
  have hp : (184 * 204 + 1).Prime := by norm_num
  have hn : 204 ∉ P.take 191 := by decide
  have hpos : 0 < 204 := by norm_num
  have hm : ∀ j, j < 204 → j ∉ P.take 191 → ¬ (184 * j + 1).Prime := by
    have hcov : ∀ j, j < 204 → (j ∈ P.take 191 ∨ j ∈ [0, 173, 179, 187, 189, 191, 193, 194, 195, 197, 199, 200, 201, 202, 203]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨10611, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨10979, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 19) (by norm_num) ⟨1811, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 83) (by norm_num) ⟨419, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨11715, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 17) (by norm_num) ⟨2089, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨11899, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 53) (by norm_num) ⟨677, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨12083, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨5231, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨12267, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨7397, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 11) (by norm_num) ⟨3379, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨12451, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 190) s190 hL hpos hn hp hm
  have e : P.take 191 ++ [204] = P.take 192 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s192 : pre 192 = P.take 193 := by
  have hL : (P.take 192).getLastD 1 = 204 := by decide
  have hp : (204 * 187 + 1).Prime := by norm_num
  have hn : 187 ∉ P.take 192 := by decide
  have hpos : 0 < 187 := by norm_num
  have hm : ∀ j, j < 187 → j ∉ P.take 192 → ¬ (204 * j + 1).Prime := by
    have hcov : ∀ j, j < 187 → (j ∈ P.take 192 ∨ j ∈ [0, 173, 179]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 29) (by norm_num) ⟨1217, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 13) (by norm_num) ⟨2809, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 191) s191 hL hpos hn hp hm
  have e : P.take 192 ++ [187] = P.take 193 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s193 : pre 193 = P.take 194 := by
  have hL : (P.take 193).getLastD 1 = 187 := by decide
  have hp : (187 * 220 + 1).Prime := by norm_num
  have hn : 220 ∉ P.take 193 := by decide
  have hpos : 0 < 220 := by norm_num
  have hm : ∀ j, j < 220 → j ∉ P.take 193 → ¬ (187 * j + 1).Prime := by
    have hcov : ∀ j, j < 220 → (j ∈ P.take 193 ∨ j ∈ [0, 173, 179, 189, 191, 193, 194, 195, 197, 199, 200, 201, 202, 203, 205, 206, 207, 209, 211, 212, 213, 214, 215, 216, 217, 218, 219]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨16176, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨16737, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨17672, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨17859, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨18046, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨12093, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨18233, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨18420, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨18607, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨12467, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨18794, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨7555, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨18981, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨19168, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨12841, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨19355, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨19542, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨19729, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨13215, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨19916, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨5717, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨20103, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 31) (by norm_num) ⟨1303, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨20290, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨13589, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨20477, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 192) s192 hL hpos hn hp hm
  have e : P.take 193 ++ [220] = P.take 194 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s194 : pre 194 = P.take 195 := by
  have hL : (P.take 194).getLastD 1 = 220 := by decide
  have hp : (220 * 193 + 1).Prime := by norm_num
  have hn : 193 ∉ P.take 194 := by decide
  have hpos : 0 < 193 := by norm_num
  have hm : ∀ j, j < 193 → j ∉ P.take 194 → ¬ (220 * j + 1).Prime := by
    have hcov : ∀ j, j < 193 → (j ∈ P.take 194 ∨ j ∈ [0, 173, 179, 189, 191]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨12687, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨13127, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 43) (by norm_num) ⟨967, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨14007, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 193) s193 hL hpos hn hp hm
  have e : P.take 194 ++ [193] = P.take 195 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s195 : pre 195 = P.take 196 := by
  have hL : (P.take 195).getLastD 1 = 193 := by decide
  have hp : (193 * 232 + 1).Prime := by norm_num
  have hn : 232 ∉ P.take 195 := by decide
  have hpos : 0 < 232 := by norm_num
  have hm : ∀ j, j < 232 → j ∉ P.take 195 → ¬ (193 * j + 1).Prime := by
    have hcov : ∀ j, j < 232 → (j ∈ P.take 195 ∨ j ∈ [0, 173, 179, 189, 191, 194, 195, 197, 199, 200, 201, 202, 203, 205, 206, 207, 209, 211, 212, 213, 214, 215, 216, 217, 218, 219, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨16695, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨17274, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨18239, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨18432, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨12481, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨18818, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨19011, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨19204, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨12867, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨19397, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 13) (by norm_num) ⟨2999, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨19590, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨19783, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨13253, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨19976, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨20169, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨20362, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨13639, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨20555, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 103) (by norm_num) ⟨401, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨20748, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 47) (by norm_num) ⟨887, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨20941, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨14025, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨21134, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨21327, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨6121, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨21520, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨14411, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨21713, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 53) (by norm_num) ⟨823, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨21906, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨8801, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨22099, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨14797, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨22292, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 194) s194 hL hpos hn hp hm
  have e : P.take 195 ++ [232] = P.take 196 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s196 : pre 196 = P.take 197 := by
  have hL : (P.take 196).getLastD 1 = 232 := by decide
  have hp : (232 * 201 + 1).Prime := by norm_num
  have hn : 201 ∉ P.take 196 := by decide
  have hpos : 0 < 201 := by norm_num
  have hm : ∀ j, j < 201 → j ∉ P.take 196 → ¬ (232 * j + 1).Prime := by
    have hcov : ∀ j, j < 201 → (j ∈ P.take 196 ∨ j ∈ [0, 173, 179, 189, 191, 194, 195, 197, 199, 200]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨13379, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨13843, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 13) (by norm_num) ⟨3373, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨14771, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨15003, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨6463, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨15235, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 137) (by norm_num) ⟨337, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨15467, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 195) s195 hL hpos hn hp hm
  have e : P.take 196 ++ [201] = P.take 197 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s197 : pre 197 = P.take 198 := by
  have hL : (P.take 197).getLastD 1 = 201 := by decide
  have hp : (201 * 222 + 1).Prime := by norm_num
  have hn : 222 ∉ P.take 197 := by decide
  have hpos : 0 < 222 := by norm_num
  have hm : ∀ j, j < 222 → j ∉ P.take 197 → ¬ (201 * j + 1).Prime := by
    have hcov : ∀ j, j < 222 → (j ∈ P.take 197 ∨ j ∈ [0, 173, 179, 189, 191, 194, 195, 197, 199, 200, 202, 203, 205, 206, 207, 209, 211, 212, 213, 214, 215, 216, 217, 218, 219, 221]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨17387, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨17990, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨18995, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨19196, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨7799, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨19598, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨19799, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨20000, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨5743, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 19) (by norm_num) ⟨2137, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨20402, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨20603, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 47) (by norm_num) ⟨881, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨20804, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨21005, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨21206, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 43) (by norm_num) ⟨991, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨21407, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨8603, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨21608, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 11) (by norm_num) ⟨3947, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨21809, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 29) (by norm_num) ⟨1511, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨22010, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨22211, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 196) s196 hL hpos hn hp hm
  have e : P.take 197 ++ [222] = P.take 198 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s198 : pre 198 = P.take 199 := by
  have hL : (P.take 198).getLastD 1 = 222 := by decide
  have hp : (222 * 189 + 1).Prime := by norm_num
  have hn : 189 ∉ P.take 198 := by decide
  have hpos : 0 < 189 := by norm_num
  have hm : ∀ j, j < 189 → j ∉ P.take 198 → ¬ (222 * j + 1).Prime := by
    have hcov : ∀ j, j < 189 → (j ∈ P.take 198 ∨ j ∈ [0, 173, 179]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 193) (by norm_num) ⟨199, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨5677, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 197) s197 hL hpos hn hp hm
  have e : P.take 198 ++ [189] = P.take 199 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s199 : pre 199 = P.take 200 := by
  have hL : (P.take 199).getLastD 1 = 189 := by decide
  have hp : (189 * 218 + 1).Prime := by norm_num
  have hn : 218 ∉ P.take 199 := by decide
  have hpos : 0 < 218 := by norm_num
  have hm : ∀ j, j < 218 → j ∉ P.take 199 → ¬ (189 * j + 1).Prime := by
    have hcov : ∀ j, j < 218 → (j ∈ P.take 199 ∨ j ∈ [0, 173, 179, 191, 194, 195, 197, 199, 200, 202, 203, 205, 206, 207, 209, 211, 212, 213, 214, 215, 216, 217]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨16349, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨16916, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨18050, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 37) (by norm_num) ⟨991, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨18428, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨18617, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨18806, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 103) (by norm_num) ⟨367, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 73) (by norm_num) ⟨523, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨19184, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨19373, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨7787, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨19562, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨19751, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨19940, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 17) (by norm_num) ⟨2357, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨20129, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 11) (by norm_num) ⟨3677, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨20318, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨8165, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨20507, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 198) s198 hL hpos hn hp hm
  have e : P.take 199 ++ [218] = P.take 200 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s200 : pre 200 = P.take 201 := by
  have hL : (P.take 200).getLastD 1 = 218 := by decide
  have hp : (218 * 179 + 1).Prime := by norm_num
  have hn : 179 ∉ P.take 200 := by decide
  have hpos : 0 < 179 := by norm_num
  have hm : ∀ j, j < 179 → j ∉ P.take 200 → ¬ (218 * j + 1).Prime := by
    have hcov : ∀ j, j < 179 → (j ∈ P.take 200 ∨ j ∈ [0, 173]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨7543, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 199) s199 hL hpos hn hp hm
  have e : P.take 200 ++ [179] = P.take 201 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s201 : pre 201 = P.take 202 := by
  have hL : (P.take 201).getLastD 1 = 179 := by decide
  have hp : (179 * 200 + 1).Prime := by norm_num
  have hn : 200 ∉ P.take 201 := by decide
  have hpos : 0 < 200 := by norm_num
  have hm : ∀ j, j < 200 → j ∉ P.take 201 → ¬ (179 * j + 1).Prime := by
    have hcov : ∀ j, j < 200 → (j ∈ P.take 201 ∨ j ∈ [0, 173, 191, 194, 195, 197, 199]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨15484, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨17095, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨4961, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨17453, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨17632, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨17811, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 200) s200 hL hpos hn hp hm
  have e : P.take 201 ++ [200] = P.take 202 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s202 : pre 202 = P.take 203 := by
  have hL : (P.take 202).getLastD 1 = 200 := by decide
  have hp : (200 * 191 + 1).Prime := by norm_num
  have hn : 191 ∉ P.take 202 := by decide
  have hpos : 0 < 191 := by norm_num
  have hm : ∀ j, j < 191 → j ∉ P.take 202 → ¬ (200 * j + 1).Prime := by
    have hcov : ∀ j, j < 191 → (j ∈ P.take 202 ∨ j ∈ [0, 173]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨4943, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 201) s201 hL hpos hn hp hm
  have e : P.take 202 ++ [191] = P.take 203 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s203 : pre 203 = P.take 204 := by
  have hL : (P.take 203).getLastD 1 = 191 := by decide
  have hp : (191 * 212 + 1).Prime := by norm_num
  have hn : 212 ∉ P.take 203 := by decide
  have hpos : 0 < 212 := by norm_num
  have hm : ∀ j, j < 212 → j ∉ P.take 203 → ¬ (191 * j + 1).Prime := by
    have hcov : ∀ j, j < 212 → (j ∈ P.take 203 ∨ j ∈ [0, 173, 194, 195, 197, 199, 202, 203, 205, 206, 207, 209, 211]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨16522, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨7411, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨18623, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨18814, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨19005, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨12861, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨19387, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨19578, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨5621, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨19769, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨19960, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨20151, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 202) s202 hL hpos hn hp hm
  have e : P.take 203 ++ [212] = P.take 204 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s204 : pre 204 = P.take 205 := by
  have hL : (P.take 204).getLastD 1 = 212 := by decide
  have hp : (212 * 173 + 1).Prime := by norm_num
  have hn : 173 ∉ P.take 204 := by decide
  have hpos : 0 < 173 := by norm_num
  have hm : ∀ j, j < 173 → j ∉ P.take 204 → ¬ (212 * j + 1).Prime := by
    have hcov : ∀ j, j < 173 → (j ∈ P.take 204 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 203) s203 hL hpos hn hp hm
  have e : P.take 204 ++ [173] = P.take 205 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s205 : pre 205 = P.take 206 := by
  have hL : (P.take 205).getLastD 1 = 173 := by decide
  have hp : (173 * 194 + 1).Prime := by norm_num
  have hn : 194 ∉ P.take 205 := by decide
  have hpos : 0 < 194 := by norm_num
  have hm : ∀ j, j < 194 → j ∉ P.take 205 → ¬ (173 * j + 1).Prime := by
    have hcov : ∀ j, j < 194 → (j ∈ P.take 205 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 204) s204 hL hpos hn hp hm
  have e : P.take 205 ++ [194] = P.take 206 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s206 : pre 206 = P.take 207 := by
  have hL : (P.take 206).getLastD 1 = 194 := by decide
  have hp : (194 * 195 + 1).Prime := by norm_num
  have hn : 195 ∉ P.take 206 := by decide
  have hpos : 0 < 195 := by norm_num
  have hm : ∀ j, j < 195 → j ∉ P.take 206 → ¬ (194 * j + 1).Prime := by
    have hcov : ∀ j, j < 195 → (j ∈ P.take 206 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 205) s205 hL hpos hn hp hm
  have e : P.take 206 ++ [195] = P.take 207 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s207 : pre 207 = P.take 208 := by
  have hL : (P.take 207).getLastD 1 = 195 := by decide
  have hp : (195 * 226 + 1).Prime := by norm_num
  have hn : 226 ∉ P.take 207 := by decide
  have hpos : 0 < 226 := by norm_num
  have hm : ∀ j, j < 226 → j ∉ P.take 207 → ¬ (195 * j + 1).Prime := by
    have hcov : ∀ j, j < 226 → (j ∈ P.take 207 ∨ j ∈ [0, 197, 199, 202, 203, 205, 206, 207, 209, 211, 213, 214, 215, 216, 217, 219, 221, 223, 224, 225]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨19208, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨19403, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 11) (by norm_num) ⟨3581, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨19793, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨19988, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 17) (by norm_num) ⟨2363, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨20183, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨20378, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨20573, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨20768, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 29) (by norm_num) ⟨1439, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨20963, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 73) (by norm_num) ⟨577, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨21158, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨21353, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨21548, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨21743, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 11) (by norm_num) ⟨3971, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨21938, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 206) s206 hL hpos hn hp hm
  have e : P.take 207 ++ [226] = P.take 208 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s208 : pre 208 = P.take 209 := by
  have hL : (P.take 208).getLastD 1 = 226 := by decide
  have hp : (226 * 216 + 1).Prime := by norm_num
  have hn : 216 ∉ P.take 208 := by decide
  have hpos : 0 < 216 := by norm_num
  have hm : ∀ j, j < 216 → j ∉ P.take 208 → ¬ (226 * j + 1).Prime := by
    have hcov : ∀ j, j < 216 → (j ∈ P.take 208 ∨ j ∈ [0, 197, 199, 202, 203, 205, 206, 207, 209, 211, 213, 214, 215]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨14841, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨8995, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 71) (by norm_num) ⟨643, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨15293, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 107) (by norm_num) ⟨433, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨15519, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 11) (by norm_num) ⟨4253, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨15745, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 43) (by norm_num) ⟨1109, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨6877, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨9673, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨16197, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 207) s207 hL hpos hn hp hm
  have e : P.take 208 ++ [216] = P.take 209 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s209 : pre 209 = P.take 210 := by
  have hL : (P.take 209).getLastD 1 = 216 := by decide
  have hp : (216 * 202 + 1).Prime := by norm_num
  have hn : 202 ∉ P.take 209 := by decide
  have hpos : 0 < 202 := by norm_num
  have hm : ∀ j, j < 202 → j ∉ P.take 209 → ¬ (216 * j + 1).Prime := by
    have hcov : ∀ j, j < 202 → (j ∈ P.take 209 ∨ j ∈ [0, 197, 199]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨6079, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨8597, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 208) s208 hL hpos hn hp hm
  have e : P.take 209 ++ [202] = P.take 210 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s210 : pre 210 = P.take 211 := by
  have hL : (P.take 210).getLastD 1 = 202 := by decide
  have hp : (202 * 205 + 1).Prime := by norm_num
  have hn : 205 ∉ P.take 210 := by decide
  have hpos : 0 < 205 := by norm_num
  have hm : ∀ j, j < 205 → j ∉ P.take 210 → ¬ (202 * j + 1).Prime := by
    have hcov : ∀ j, j < 205 → (j ∈ P.take 210 ∨ j ∈ [0, 197, 199, 203]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨13265, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 61) (by norm_num) ⟨659, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨13669, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 209) s209 hL hpos hn hp hm
  have e : P.take 210 ++ [205] = P.take 211 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s211 : pre 211 = P.take 212 := by
  have hL : (P.take 211).getLastD 1 = 205 := by decide
  have hp : (205 * 240 + 1).Prime := by norm_num
  have hn : 240 ∉ P.take 211 := by decide
  have hpos : 0 < 240 := by norm_num
  have hm : ∀ j, j < 240 → j ∉ P.take 211 → ¬ (205 * j + 1).Prime := by
    have hcov : ∀ j, j < 240 → (j ∈ P.take 211 ∨ j ∈ [0, 197, 199, 203, 206, 207, 209, 211, 213, 214, 215, 217, 219, 221, 223, 224, 225, 227, 228, 229, 230, 231, 233, 234, 235, 236, 237, 238, 239]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨20193, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨20398, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨20808, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨14077, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨21218, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨21423, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨21628, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨21833, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 19) (by norm_num) ⟨2309, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨22038, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨22243, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨22448, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨22653, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨22858, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨15307, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨23063, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨23268, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 43) (by norm_num) ⟨1087, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨23473, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨15717, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨23678, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨23883, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨6853, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨24088, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨16127, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨24293, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 97) (by norm_num) ⟨503, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨24498, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 210) s210 hL hpos hn hp hm
  have e : P.take 211 ++ [240] = P.take 212 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s212 : pre 212 = P.take 213 := by
  have hL : (P.take 212).getLastD 1 = 240 := by decide
  have hp : (240 * 207 + 1).Prime := by norm_num
  have hn : 207 ∉ P.take 212 := by decide
  have hpos : 0 < 207 := by norm_num
  have hm : ∀ j, j < 207 → j ∉ P.take 212 → ¬ (240 * j + 1).Prime := by
    have hcov : ∀ j, j < 207 → (j ∈ P.take 212 ∨ j ∈ [0, 197, 199, 203, 206]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 13) (by norm_num) ⟨3637, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨6823, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 83) (by norm_num) ⟨587, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 7) (by norm_num) ⟨7063, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 211) s211 hL hpos hn hp hm
  have e : P.take 212 ++ [207] = P.take 213 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s213 : pre 213 = P.take 214 := by
  have hL : (P.take 213).getLastD 1 = 207 := by decide
  have hp : (207 * 206 + 1).Prime := by norm_num
  have hn : 206 ∉ P.take 213 := by decide
  have hpos : 0 < 206 := by norm_num
  have hm : ∀ j, j < 206 → j ∉ P.take 213 → ¬ (207 * j + 1).Prime := by
    have hcov : ∀ j, j < 206 → (j ∈ P.take 213 ∨ j ∈ [0, 197, 199, 203]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨20390, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨20597, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨21011, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 212) s212 hL hpos hn hp hm
  have e : P.take 213 ++ [206] = P.take 214 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s214 : pre 214 = P.take 215 := by
  have hL : (P.take 214).getLastD 1 = 206 := by decide
  have hp : (206 * 197 + 1).Prime := by norm_num
  have hn : 197 ∉ P.take 214 := by decide
  have hpos : 0 < 197 := by norm_num
  have hm : ∀ j, j < 197 → j ∉ P.take 214 → ¬ (206 * j + 1).Prime := by
    have hcov : ∀ j, j < 197 → (j ∈ P.take 214 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 213) s213 hL hpos hn hp hm
  have e : P.take 214 ++ [197] = P.take 215 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s215 : pre 215 = P.take 216 := by
  have hL : (P.take 215).getLastD 1 = 197 := by decide
  have hp : (197 * 224 + 1).Prime := by norm_num
  have hn : 224 ∉ P.take 215 := by decide
  have hpos : 0 < 224 := by norm_num
  have hm : ∀ j, j < 224 → j ∉ P.take 215 → ¬ (197 * j + 1).Prime := by
    have hcov : ∀ j, j < 224 → (j ∈ P.take 215 ∨ j ∈ [0, 199, 203, 209, 211, 213, 214, 215, 217, 219, 221, 223]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨19602, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨19996, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨20587, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨20784, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨20981, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨14053, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨21178, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨21375, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨21572, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨21769, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨21966, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 214) s214 hL hpos hn hp hm
  have e : P.take 215 ++ [224] = P.take 216 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s216 : pre 216 = P.take 217 := by
  have hL : (P.take 216).getLastD 1 = 224 := by decide
  have hp : (224 * 209 + 1).Prime := by norm_num
  have hn : 209 ∉ P.take 216 := by decide
  have hpos : 0 < 209 := by norm_num
  have hm : ∀ j, j < 209 → j ∉ P.take 216 → ¬ (224 * j + 1).Prime := by
    have hcov : ∀ j, j < 209 → (j ∈ P.take 216 ∨ j ∈ [0, 199, 203]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨14859, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 37) (by norm_num) ⟨1229, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 215) s215 hL hpos hn hp hm
  have e : P.take 216 ++ [209] = P.take 217 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s217 : pre 217 = P.take 218 := by
  have hL : (P.take 217).getLastD 1 = 209 := by decide
  have hp : (209 * 228 + 1).Prime := by norm_num
  have hn : 228 ∉ P.take 217 := by decide
  have hpos : 0 < 228 := by norm_num
  have hm : ∀ j, j < 228 → j ∉ P.take 217 → ¬ (209 * j + 1).Prime := by
    have hcov : ∀ j, j < 228 → (j ∈ P.take 217 ∨ j ∈ [0, 199, 203, 211, 213, 214, 215, 217, 219, 221, 223, 225, 227]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨20796, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨21214, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨22050, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨22259, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨14909, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨22468, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨22677, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨22886, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨23095, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨23304, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨23513, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨23722, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 216) s216 hL hpos hn hp hm
  have e : P.take 217 ++ [228] = P.take 218 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s218 : pre 218 = P.take 219 := by
  have hL : (P.take 218).getLastD 1 = 228 := by decide
  have hp : (228 * 211 + 1).Prime := by norm_num
  have hn : 211 ∉ P.take 218 := by decide
  have hpos : 0 < 211 := by norm_num
  have hm : ∀ j, j < 211 → j ∉ P.take 218 → ¬ (228 * j + 1).Prime := by
    have hcov : ∀ j, j < 211 → (j ∈ P.take 218 ∨ j ∈ [0, 199, 203]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 17) (by norm_num) ⟨2669, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨9257, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 217) s217 hL hpos hn hp hm
  have e : P.take 218 ++ [211] = P.take 219 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s219 : pre 219 = P.take 220 := by
  have hL : (P.take 219).getLastD 1 = 211 := by decide
  have hp : (211 * 246 + 1).Prime := by norm_num
  have hn : 246 ∉ P.take 219 := by decide
  have hpos : 0 < 246 := by norm_num
  have hm : ∀ j, j < 246 → j ∉ P.take 219 → ¬ (211 * j + 1).Prime := by
    have hcov : ∀ j, j < 246 → (j ∈ P.take 219 ∨ j ∈ [0, 199, 203, 213, 214, 215, 217, 219, 221, 223, 225, 227, 229, 230, 231, 233, 234, 235, 236, 237, 238, 239, 241, 242, 243, 244, 245]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨20995, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨21417, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨22472, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨9031, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨22683, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨22894, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨23105, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨23316, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨23527, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨23738, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨23949, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨24160, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨16177, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨24371, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨24582, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨9875, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨24793, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨16599, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨25004, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 13) (by norm_num) ⟨3863, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨25215, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨25426, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨17021, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨25637, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨10297, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨25848, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 218) s218 hL hpos hn hp hm
  have e : P.take 219 ++ [246] = P.take 220 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s220 : pre 220 = P.take 221 := by
  have hL : (P.take 220).getLastD 1 = 246 := by decide
  have hp : (246 * 203 + 1).Prime := by norm_num
  have hn : 203 ∉ P.take 220 := by decide
  have hpos : 0 < 203 := by norm_num
  have hm : ∀ j, j < 203 → j ∉ P.take 220 → ¬ (246 * j + 1).Prime := by
    have hcov : ∀ j, j < 203 → (j ∈ P.take 220 ∨ j ∈ [0, 199]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 5) (by norm_num) ⟨9791, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 219) s219 hL hpos hn hp hm
  have e : P.take 220 ++ [203] = P.take 221 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s221 : pre 221 = P.take 222 := by
  have hL : (P.take 221).getLastD 1 = 203 := by decide
  have hp : (203 * 230 + 1).Prime := by norm_num
  have hn : 230 ∉ P.take 221 := by decide
  have hpos : 0 < 230 := by norm_num
  have hm : ∀ j, j < 230 → j ∉ P.take 221 → ¬ (203 * j + 1).Prime := by
    have hcov : ∀ j, j < 230 → (j ∈ P.take 221 ∨ j ∈ [0, 199, 213, 214, 215, 217, 219, 221, 223, 225, 227, 229]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨20199, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨21620, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨14481, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨21823, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨22026, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨22229, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨22432, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨22635, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨22838, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨23041, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨23244, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 220) s220 hL hpos hn hp hm
  have e : P.take 221 ++ [230] = P.take 222 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s222 : pre 222 = P.take 223 := by
  have hL : (P.take 222).getLastD 1 = 230 := by decide
  have hp : (230 * 213 + 1).Prime := by norm_num
  have hn : 213 ∉ P.take 222 := by decide
  have hpos : 0 < 213 := by norm_num
  have hm : ∀ j, j < 213 → j ∉ P.take 222 → ¬ (230 * j + 1).Prime := by
    have hcov : ∀ j, j < 213 → (j ∈ P.take 222 ∨ j ∈ [0, 199]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 3) (by norm_num) ⟨15257, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 221) s221 hL hpos hn hp hm
  have e : P.take 222 ++ [213] = P.take 223 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s223 : pre 223 = P.take 224 := by
  have hL : (P.take 223).getLastD 1 = 213 := by decide
  have hp : (213 * 234 + 1).Prime := by norm_num
  have hn : 234 ∉ P.take 223 := by decide
  have hpos : 0 < 234 := by norm_num
  have hm : ∀ j, j < 234 → j ∉ P.take 223 → ¬ (213 * j + 1).Prime := by
    have hcov : ∀ j, j < 234 → (j ∈ P.take 223 ∨ j ∈ [0, 199, 214, 215, 217, 219, 221, 223, 225, 227, 229, 231, 233]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨21194, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 79) (by norm_num) ⟨577, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨22898, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨23111, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨23324, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨23537, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨23750, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨23963, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨24176, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨24389, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨24602, by norm_num⟩ (by norm_num)
      · exact not_prime_of_dvd (q := 2) (by norm_num) ⟨24815, by norm_num⟩ (by norm_num)
  have hstep := pre_succ (k := 222) s222 hL hpos hn hp hm
  have e : P.take 223 ++ [234] = P.take 224 := by decide
  rwa [e] at hstep
set_option maxRecDepth 20000 in
private lemma s224 : pre 224 = P.take 225 := by
  have hL : (P.take 224).getLastD 1 = 234 := by decide
  have hp : (234 * 199 + 1).Prime := by norm_num
  have hn : 199 ∉ P.take 224 := by decide
  have hpos : 0 < 199 := by norm_num
  have hm : ∀ j, j < 199 → j ∉ P.take 224 → ¬ (234 * j + 1).Prime := by
    have hcov : ∀ j, j < 199 → (j ∈ P.take 224 ∨ j ∈ [0]) := by decide +kernel
    intro j hj hjP
    rcases hcov j hj with h | h
    · exact absurd h hjP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      · norm_num
  have hstep := pre_succ (k := 223) s223 hL hpos hn hp hm
  have e : P.take 224 ++ [199] = P.take 225 := by decide
  rwa [e] at hstep

def H1 : Prop := ∀ n : ℕ, 100 < n → n ≤ 200 → ∃ x : ℕ, 1 ≤ x ∧ b x = n

def H2 : Prop := ∀ n : ℕ, 200 < n → 1 ≤ n → ∃ x : ℕ, 1 ≤ x ∧ b x = n

set_option maxRecDepth 20000 in
theorem H1_proof : H1 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨118, by norm_num, by show (pre 117).getD 117 0 = 101; rw [s117]; decide⟩
  · exact ⟨95, by norm_num, by show (pre 94).getD 94 0 = 102; rw [s94]; decide⟩
  · exact ⟨128, by norm_num, by show (pre 127).getD 127 0 = 103; rw [s127]; decide⟩
  · exact ⟨101, by norm_num, by show (pre 100).getD 100 0 = 104; rw [s100]; decide⟩
  · exact ⟨110, by norm_num, by show (pre 109).getD 109 0 = 105; rw [s109]; decide⟩
  · exact ⟨111, by norm_num, by show (pre 110).getD 110 0 = 106; rw [s110]; decide⟩
  · exact ⟨120, by norm_num, by show (pre 119).getD 119 0 = 107; rw [s119]; decide⟩
  · exact ⟨99, by norm_num, by show (pre 98).getD 98 0 = 108; rw [s98]; decide⟩
  · exact ⟨131, by norm_num, by show (pre 130).getD 130 0 = 109; rw [s130]; decide⟩
  · exact ⟨109, by norm_num, by show (pre 108).getD 108 0 = 110; rw [s108]; decide⟩
  · exact ⟨108, by norm_num, by show (pre 107).getD 107 0 = 111; rw [s107]; decide⟩
  · exact ⟨107, by norm_num, by show (pre 106).getD 106 0 = 112; rw [s106]; decide⟩
  · exact ⟨139, by norm_num, by show (pre 138).getD 138 0 = 113; rw [s138]; decide⟩
  · exact ⟨97, by norm_num, by show (pre 96).getD 96 0 = 114; rw [s96]; decide⟩
  · exact ⟨126, by norm_num, by show (pre 125).getD 125 0 = 115; rw [s125]; decide⟩
  · exact ⟨119, by norm_num, by show (pre 118).getD 118 0 = 116; rw [s118]; decide⟩
  · exact ⟨115, by norm_num, by show (pre 114).getD 114 0 = 117; rw [s114]; decide⟩
  · exact ⟨114, by norm_num, by show (pre 113).getD 113 0 = 118; rw [s113]; decide⟩
  · exact ⟨102, by norm_num, by show (pre 101).getD 101 0 = 119; rw [s101]; decide⟩
  · exact ⟨103, by norm_num, by show (pre 102).getD 102 0 = 120; rw [s102]; decide⟩
  · exact ⟨141, by norm_num, by show (pre 140).getD 140 0 = 121; rw [s140]; decide⟩
  · exact ⟨117, by norm_num, by show (pre 116).getD 116 0 = 122; rw [s116]; decide⟩
  · exact ⟨124, by norm_num, by show (pre 123).getD 123 0 = 123; rw [s123]; decide⟩
  · exact ⟨113, by norm_num, by show (pre 112).getD 112 0 = 124; rw [s112]; decide⟩
  · exact ⟨122, by norm_num, by show (pre 121).getD 121 0 = 125; rw [s121]; decide⟩
  · exact ⟨129, by norm_num, by show (pre 128).getD 128 0 = 126; rw [s128]; decide⟩
  · exact ⟨112, by norm_num, by show (pre 111).getD 111 0 = 127; rw [s111]; decide⟩
  · exact ⟨121, by norm_num, by show (pre 120).getD 120 0 = 128; rw [s120]; decide⟩
  · exact ⟨133, by norm_num, by show (pre 132).getD 132 0 = 129; rw [s132]; decide⟩
  · exact ⟨125, by norm_num, by show (pre 124).getD 124 0 = 130; rw [s124]; decide⟩
  · exact ⟨135, by norm_num, by show (pre 134).getD 134 0 = 131; rw [s134]; decide⟩
  · exact ⟨130, by norm_num, by show (pre 129).getD 129 0 = 132; rw [s129]; decide⟩
  · exact ⟨147, by norm_num, by show (pre 146).getD 146 0 = 133; rw [s146]; decide⟩
  · exact ⟨116, by norm_num, by show (pre 115).getD 115 0 = 134; rw [s115]; decide⟩
  · exact ⟨137, by norm_num, by show (pre 136).getD 136 0 = 135; rw [s136]; decide⟩
  · exact ⟨127, by norm_num, by show (pre 126).getD 126 0 = 136; rw [s126]; decide⟩
  · exact ⟨151, by norm_num, by show (pre 150).getD 150 0 = 137; rw [s150]; decide⟩
  · exact ⟨142, by norm_num, by show (pre 141).getD 141 0 = 138; rw [s141]; decide⟩
  · exact ⟨143, by norm_num, by show (pre 142).getD 142 0 = 139; rw [s142]; decide⟩
  · exact ⟨134, by norm_num, by show (pre 133).getD 133 0 = 140; rw [s133]; decide⟩
  · exact ⟨145, by norm_num, by show (pre 144).getD 144 0 = 141; rw [s144]; decide⟩
  · exact ⟨144, by norm_num, by show (pre 143).getD 143 0 = 142; rw [s143]; decide⟩
  · exact ⟨169, by norm_num, by show (pre 168).getD 168 0 = 143; rw [s168]; decide⟩
  · exact ⟨138, by norm_num, by show (pre 137).getD 137 0 = 144; rw [s137]; decide⟩
  · exact ⟨149, by norm_num, by show (pre 148).getD 148 0 = 145; rw [s148]; decide⟩
  · exact ⟨123, by norm_num, by show (pre 122).getD 122 0 = 146; rw [s122]; decide⟩
  · exact ⟨153, by norm_num, by show (pre 152).getD 152 0 = 147; rw [s152]; decide⟩
  · exact ⟨154, by norm_num, by show (pre 153).getD 153 0 = 148; rw [s153]; decide⟩
  · exact ⟨167, by norm_num, by show (pre 166).getD 166 0 = 149; rw [s166]; decide⟩
  · exact ⟨150, by norm_num, by show (pre 149).getD 149 0 = 150; rw [s149]; decide⟩
  · exact ⟨155, by norm_num, by show (pre 154).getD 154 0 = 151; rw [s154]; decide⟩
  · exact ⟨136, by norm_num, by show (pre 135).getD 135 0 = 152; rw [s135]; decide⟩
  · exact ⟨159, by norm_num, by show (pre 158).getD 158 0 = 153; rw [s158]; decide⟩
  · exact ⟨132, by norm_num, by show (pre 131).getD 131 0 = 154; rw [s131]; decide⟩
  · exact ⟨171, by norm_num, by show (pre 170).getD 170 0 = 155; rw [s170]; decide⟩
  · exact ⟨146, by norm_num, by show (pre 145).getD 145 0 = 156; rw [s145]; decide⟩
  · exact ⟨157, by norm_num, by show (pre 156).getD 156 0 = 157; rw [s156]; decide⟩
  · exact ⟨152, by norm_num, by show (pre 151).getD 151 0 = 158; rw [s151]; decide⟩
  · exact ⟨165, by norm_num, by show (pre 164).getD 164 0 = 159; rw [s164]; decide⟩
  · exact ⟨158, by norm_num, by show (pre 157).getD 157 0 = 160; rw [s157]; decide⟩
  · exact ⟨173, by norm_num, by show (pre 172).getD 172 0 = 161; rw [s172]; decide⟩
  · exact ⟨140, by norm_num, by show (pre 139).getD 139 0 = 162; rw [s139]; decide⟩
  · exact ⟨175, by norm_num, by show (pre 174).getD 174 0 = 163; rw [s174]; decide⟩
  · exact ⟨162, by norm_num, by show (pre 161).getD 161 0 = 164; rw [s161]; decide⟩
  · exact ⟨163, by norm_num, by show (pre 162).getD 162 0 = 165; rw [s162]; decide⟩
  · exact ⟨148, by norm_num, by show (pre 147).getD 147 0 = 166; rw [s147]; decide⟩
  · exact ⟨180, by norm_num, by show (pre 179).getD 179 0 = 167; rw [s179]; decide⟩
  · exact ⟨166, by norm_num, by show (pre 165).getD 165 0 = 168; rw [s165]; decide⟩
  · exact ⟨184, by norm_num, by show (pre 183).getD 183 0 = 169; rw [s183]; decide⟩
  · exact ⟨164, by norm_num, by show (pre 163).getD 163 0 = 170; rw [s163]; decide⟩
  · exact ⟨177, by norm_num, by show (pre 176).getD 176 0 = 171; rw [s176]; decide⟩
  · exact ⟨160, by norm_num, by show (pre 159).getD 159 0 = 172; rw [s159]; decide⟩
  · exact ⟨205, by norm_num, by show (pre 204).getD 204 0 = 173; rw [s204]; decide⟩
  · exact ⟨179, by norm_num, by show (pre 178).getD 178 0 = 174; rw [s178]; decide⟩
  · exact ⟨188, by norm_num, by show (pre 187).getD 187 0 = 175; rw [s187]; decide⟩
  · exact ⟨170, by norm_num, by show (pre 169).getD 169 0 = 176; rw [s169]; decide⟩
  · exact ⟨190, by norm_num, by show (pre 189).getD 189 0 = 177; rw [s189]; decide⟩
  · exact ⟨156, by norm_num, by show (pre 155).getD 155 0 = 178; rw [s155]; decide⟩
  · exact ⟨201, by norm_num, by show (pre 200).getD 200 0 = 179; rw [s200]; decide⟩
  · exact ⟨168, by norm_num, by show (pre 167).getD 167 0 = 180; rw [s167]; decide⟩
  · exact ⟨186, by norm_num, by show (pre 185).getD 185 0 = 181; rw [s185]; decide⟩
  · exact ⟨172, by norm_num, by show (pre 171).getD 171 0 = 182; rw [s171]; decide⟩
  · exact ⟨161, by norm_num, by show (pre 160).getD 160 0 = 183; rw [s160]; decide⟩
  · exact ⟨191, by norm_num, by show (pre 190).getD 190 0 = 184; rw [s190]; decide⟩
  · exact ⟨182, by norm_num, by show (pre 181).getD 181 0 = 185; rw [s181]; decide⟩
  · exact ⟨174, by norm_num, by show (pre 173).getD 173 0 = 186; rw [s173]; decide⟩
  · exact ⟨193, by norm_num, by show (pre 192).getD 192 0 = 187; rw [s192]; decide⟩
  · exact ⟨181, by norm_num, by show (pre 180).getD 180 0 = 188; rw [s180]; decide⟩
  · exact ⟨199, by norm_num, by show (pre 198).getD 198 0 = 189; rw [s198]; decide⟩
  · exact ⟨176, by norm_num, by show (pre 175).getD 175 0 = 190; rw [s175]; decide⟩
  · exact ⟨203, by norm_num, by show (pre 202).getD 202 0 = 191; rw [s202]; decide⟩
  · exact ⟨178, by norm_num, by show (pre 177).getD 177 0 = 192; rw [s177]; decide⟩
  · exact ⟨195, by norm_num, by show (pre 194).getD 194 0 = 193; rw [s194]; decide⟩
  · exact ⟨206, by norm_num, by show (pre 205).getD 205 0 = 194; rw [s205]; decide⟩
  · exact ⟨207, by norm_num, by show (pre 206).getD 206 0 = 195; rw [s206]; decide⟩
  · exact ⟨189, by norm_num, by show (pre 188).getD 188 0 = 196; rw [s188]; decide⟩
  · exact ⟨215, by norm_num, by show (pre 214).getD 214 0 = 197; rw [s214]; decide⟩
  · exact ⟨187, by norm_num, by show (pre 186).getD 186 0 = 198; rw [s186]; decide⟩
  · exact ⟨225, by norm_num, by show (pre 224).getD 224 0 = 199; rw [s224]; decide⟩
  · exact ⟨202, by norm_num, by show (pre 201).getD 201 0 = 200; rw [s201]; decide⟩

theorem main : H1 → H2 → OMA.R_oeis_a092842_R1.H2 := by
  intro h1 h2 n hn h1n
  rcases Nat.lt_or_ge 200 n with h | h
  · exact h2 n h h1n
  · exact h1 n hn h

end OMA.R_oeis_a092842_R1_H2_R1
