import OMAReductions.R_oeis_a276825_R1

-- Step oeis-a276825.R1.H1: hypothesis H1 of reduction oeis-a276825.R1
-- Credit: @josusanmartin
-- Each n from 2 to 300 is x^3+P with an explicit x and P having at most two prime factors with multiplicity.

lemma oma_pf1 : (1 : ℕ).primeFactorsList.length ≤ 2 := by simp

lemma oma_pfp (p : ℕ) (hp : p.Prime) : p.primeFactorsList.length ≤ 2 := by
  rw [Nat.primeFactorsList_prime hp]; simp

lemma oma_pfpq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) : (p * q).primeFactorsList.length ≤ 2 := by
  rw [(Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).length_eq,
    Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq]; simp

theorem wit1 {n : ℕ} (x : ℕ)
    (h1 : 0 < x := by norm_num)
    (h4 : x ^ 3 + 1 = n := by norm_num) :
    ∃ x P : ℕ, 0 < x ∧ 0 < P ∧ P.primeFactorsList.length ≤ 2 ∧ x ^ 3 + P = n :=
  ⟨x, 1, h1, by norm_num, oma_pf1, h4⟩

theorem witp {n : ℕ} (x p : ℕ)
    (hp : p.Prime := by norm_num)
    (h1 : 0 < x := by norm_num)
    (h4 : x ^ 3 + p = n := by norm_num) :
    ∃ x P : ℕ, 0 < x ∧ 0 < P ∧ P.primeFactorsList.length ≤ 2 ∧ x ^ 3 + P = n :=
  ⟨x, p, h1, hp.pos, oma_pfp p hp, h4⟩

theorem witpq {n : ℕ} (x p q : ℕ)
    (hp : p.Prime := by norm_num)
    (hq : q.Prime := by norm_num)
    (h1 : 0 < x := by norm_num)
    (h4 : x ^ 3 + p * q = n := by norm_num) :
    ∃ x P : ℕ, 0 < x ∧ 0 < P ∧ P.primeFactorsList.length ≤ 2 ∧ x ^ 3 + P = n :=
  ⟨x, p * q, h1, Nat.mul_pos hp.pos hq.pos, oma_pfpq p q hp hq, h4⟩

theorem OMA.solution : OMA.R_oeis_a276825_R1.H1 := by
  intro n hn h1
  interval_cases n
  · exact wit1 1
  · exact witp 1 2
  · exact witp 1 3
  · exact witpq 1 2 2
  · exact witp 1 5
  · exact witpq 1 2 3
  · exact witp 1 7
  · exact wit1 2
  · exact witpq 1 3 3
  · exact witpq 1 2 5
  · exact witp 1 11
  · exact witp 2 5
  · exact witp 1 13
  · exact witpq 1 2 7
  · exact witpq 1 3 5
  · exact witpq 2 3 3
  · exact witp 1 17
  · exact witp 2 11
  · exact witp 1 19
  · exact witp 2 13
  · exact witpq 1 3 7
  · exact witpq 1 2 11
  · exact witp 1 23
  · exact witp 2 17
  · exact witpq 1 5 5
  · exact witpq 1 2 13
  · exact wit1 3
  · exact witpq 2 3 7
  · exact witp 1 29
  · exact witp 2 23
  · exact witp 1 31
  · exact witpq 2 5 5
  · exact witpq 1 3 11
  · exact witpq 1 2 17
  · exact witpq 1 5 7
  · exact witp 2 29
  · exact witp 1 37
  · exact witpq 1 2 19
  · exact witpq 1 3 13
  · exact witpq 2 3 11
  · exact witp 1 41
  · exact witpq 2 5 7
  · exact witp 1 43
  · exact witp 2 37
  · exact witpq 2 2 19
  · exact witpq 1 2 23
  · exact witp 1 47
  · exact witp 2 41
  · exact witpq 1 7 7
  · exact witp 2 43
  · exact witpq 1 3 17
  · exact witpq 3 2 13
  · exact witp 1 53
  · exact witp 2 47
  · exact witpq 1 5 11
  · exact witpq 2 7 7
  · exact witpq 1 3 19
  · exact witpq 1 2 29
  · exact witp 1 59
  · exact witp 2 53
  · exact witp 1 61
  · exact witpq 1 2 31
  · exact witp 3 37
  · exact witpq 2 3 19
  · exact witpq 1 5 13
  · exact witp 2 59
  · exact witp 1 67
  · exact witp 2 61
  · exact witpq 1 3 23
  · exact witp 4 7
  · exact witp 1 71
  · exact witpq 2 5 13
  · exact witp 1 73
  · exact witpq 1 2 37
  · exact witpq 3 7 7
  · exact witpq 2 3 23
  · exact witpq 1 7 11
  · exact witp 2 71
  · exact witp 1 79
  · exact witp 2 73
  · exact witpq 2 2 37
  · exact witpq 1 2 41
  · exact witp 1 83
  · exact witpq 2 7 11
  · exact witpq 1 5 17
  · exact witpq 1 2 43
  · exact witpq 1 3 29
  · exact witpq 3 2 31
  · exact witp 1 89
  · exact witp 2 83
  · exact witpq 1 7 13
  · exact witpq 2 5 17
  · exact witpq 1 3 31
  · exact witpq 1 2 47
  · exact witpq 1 5 19
  · exact witp 2 89
  · exact witp 1 97
  · exact witpq 2 7 13
  · exact witp 3 73
  · exact witpq 2 3 31
  · exact witp 1 101
  · exact witpq 2 5 19
  · exact witp 1 103
  · exact witp 2 97
  · exact witp 3 79
  · exact witpq 1 2 53
  · exact witp 1 107
  · exact witp 2 101
  · exact witp 1 109
  · exact witp 2 103
  · exact witpq 1 3 37
  · exact witpq 3 2 43
  · exact witp 1 113
  · exact witp 2 107
  · exact witpq 1 5 23
  · exact witp 2 109
  · exact witpq 3 7 13
  · exact witpq 1 2 59
  · exact witpq 1 7 17
  · exact witp 2 113
  · exact witpq 1 11 11
  · exact witpq 1 2 61
  · exact witpq 1 3 41
  · exact witp 4 61
  · exact witpq 2 2 59
  · exact witpq 2 7 17
  · exact witp 1 127
  · exact witpq 2 11 11
  · exact witpq 1 3 43
  · exact witpq 2 3 41
  · exact witp 1 131
  · exact witpq 3 2 53
  · exact witpq 1 7 19
  · exact witpq 1 2 67
  · exact witp 3 109
  · exact witpq 2 3 43
  · exact witp 1 137
  · exact witp 2 131
  · exact witp 1 139
  · exact witpq 2 7 19
  · exact witpq 1 3 47
  · exact witpq 1 2 71
  · exact witpq 1 11 13
  · exact witp 2 137
  · exact witpq 1 5 29
  · exact witpq 1 2 73
  · exact witpq 3 11 11
  · exact witpq 2 3 47
  · exact witp 1 149
  · exact witpq 2 11 13
  · exact witp 1 151
  · exact witpq 2 5 29
  · exact witpq 2 2 73
  · exact witpq 4 7 13
  · exact witpq 1 5 31
  · exact witp 2 149
  · exact witp 1 157
  · exact witpq 1 2 79
  · exact witpq 1 3 53
  · exact witpq 3 2 67
  · exact witpq 1 7 23
  · exact witpq 2 5 31
  · exact witp 1 163
  · exact witp 2 157
  · exact witpq 2 2 79
  · exact witpq 1 2 83
  · exact witp 1 167
  · exact witpq 2 7 23
  · exact witpq 1 13 13
  · exact witp 2 163
  · exact witpq 3 5 29
  · exact witpq 3 2 73
  · exact witp 1 173
  · exact witp 2 167
  · exact witp 3 149
  · exact witpq 2 13 13
  · exact witpq 1 3 59
  · exact witpq 1 2 89
  · exact witp 1 179
  · exact witp 2 173
  · exact witp 1 181
  · exact witpq 4 7 17
  · exact witpq 1 3 61
  · exact witpq 2 3 59
  · exact witpq 1 5 37
  · exact witp 2 179
  · exact witpq 1 11 17
  · exact witp 2 181
  · exact witp 3 163
  · exact witpq 2 3 61
  · exact witp 1 191
  · exact witpq 2 5 37
  · exact witp 1 193
  · exact witpq 1 2 97
  · exact witpq 3 13 13
  · exact witpq 4 7 19
  · exact witp 1 197
  · exact witp 2 191
  · exact witp 1 199
  · exact witp 2 193
  · exact witpq 1 3 67
  · exact witpq 1 2 101
  · exact witpq 1 7 29
  · exact witp 2 197
  · exact witpq 1 5 41
  · exact witpq 1 2 103
  · exact witp 3 181
  · exact witpq 2 3 67
  · exact witpq 1 11 19
  · exact witpq 2 7 29
  · exact witp 1 211
  · exact witpq 2 5 41
  · exact witpq 1 3 71
  · exact witpq 1 2 107
  · exact witpq 1 5 43
  · exact witpq 2 11 19
  · exact witpq 1 7 31
  · exact witpq 1 2 109
  · exact witpq 1 3 73
  · exact witpq 2 3 71
  · exact witpq 1 13 17
  · exact witpq 2 5 43
  · exact witp 1 223
  · exact witpq 2 7 31
  · exact witpq 2 2 109
  · exact witpq 1 2 113
  · exact witp 1 227
  · exact witpq 2 13 17
  · exact witp 1 229
  · exact witp 2 223
  · exact witpq 3 5 41
  · exact witpq 3 2 103
  · exact witp 1 233
  · exact witp 2 227
  · exact witpq 1 5 47
  · exact witp 2 229
  · exact witpq 1 3 79
  · exact witp 6 23
  · exact witp 1 239
  · exact witp 2 233
  · exact witp 1 241
  · exact witpq 2 5 47
  · exact witpq 3 7 31
  · exact witpq 2 3 79
  · exact witpq 3 3 73
  · exact witp 2 239
  · exact witpq 1 13 19
  · exact witp 2 241
  · exact witpq 1 3 83
  · exact witpq 4 11 17
  · exact witp 1 251
  · exact witpq 3 2 113
  · exact witpq 1 11 23
  · exact witpq 1 2 127
  · exact witp 3 229
  · exact witpq 2 3 83
  · exact witp 1 257
  · exact witp 2 251
  · exact witpq 1 7 37
  · exact witpq 2 11 23
  · exact witpq 2 2 127
  · exact witpq 1 2 131
  · exact witp 1 263
  · exact witp 2 257
  · exact witpq 1 5 53
  · exact witpq 2 7 37
  · exact witpq 1 3 89
  · exact witpq 4 5 41
  · exact witp 1 269
  · exact witp 2 263
  · exact witp 1 271
  · exact witpq 2 5 53
  · exact witpq 3 13 19
  · exact witpq 1 2 137
  · exact witpq 3 3 83
  · exact witp 2 269
  · exact witp 1 277
  · exact witpq 1 2 139
  · exact witpq 3 11 23
  · exact witpq 3 2 127
  · exact witp 1 281
  · exact witpq 4 3 73
  · exact witp 1 283
  · exact witp 2 277
  · exact witpq 2 2 139
  · exact witp 4 223
  · exact witpq 1 7 41
  · exact witp 2 281
  · exact witpq 1 17 17
  · exact witp 2 283
  · exact witpq 1 3 97
  · exact witp 4 229
  · exact witp 1 293
  · exact witpq 2 7 41
  · exact witpq 1 5 59
  · exact witpq 2 17 17
  · exact witp 3 271
  · exact witpq 1 2 149
  · exact witpq 1 13 23
