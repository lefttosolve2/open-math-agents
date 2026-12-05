import OMAStatements.S_mo_434911
import Mathlib

open OMA.S_mo_434911

theorem qo (q : ℕ → ℕ) (h : ∀ n, q (2 * n + 1) = 0) (k n : ℕ) (hk : k = 2 * n + 1) :
    q k = 0 := by subst hk; exact h n

theorem qe (q : ℕ → ℕ) (h : ∀ n, 1 ≤ n → q (2 * n) = q n + 1) (k n e : ℕ)
    (hk : k = 2 * n) (he : q n = e) (hn : 1 ≤ n := by norm_num) : q k = e + 1 := by
  subst hk; rw [h n hn, he]

theorem ao (a : ℕ → ℕ) (h : ∀ n, a (2 * n + 1) = a n) (k n v : ℕ) (hk : k = 2 * n + 1)
    (hv : a n = v) : a k = v := by subst hk; rw [h n, hv]

theorem ae (q a : ℕ → ℕ)
    (h : ∀ n, 1 ≤ n → a (2 * n) = a n + a (n - 2 ^ q n) + a (2 * n - 2 ^ q n))
    (k n e u w v1 v2 v3 v : ℕ) (hk : k = 2 * n) (hq : q n = e) (h1 : a n = v1) (h2 : a u = v2)
    (h3 : a w = v3) (hn : 1 ≤ n := by norm_num) (hu : n - 2 ^ e = u := by norm_num)
    (hw : 2 * n - 2 ^ e = w := by norm_num) (hv : v1 + v2 + v3 = v := by norm_num) : a k = v := by
  subst hk; rw [h n hn, hq, hu, hw, h1, h2, h3, hv]

theorem OMA.solution : type_of% @OMA.S_mo_434911.main := by
  intro q a hq1 hq2 a0 ha1 ha2
  have q1 := qo q hq1 1 0 rfl
  have q2 := qe q hq2 2 1 0 rfl q1
  have q3 := qo q hq1 3 1 rfl
  have q4 := qe q hq2 4 2 1 rfl q2
  have q5 := qo q hq1 5 2 rfl
  have q6 := qe q hq2 6 3 0 rfl q3
  have q7 := qo q hq1 7 3 rfl
  have q8 := qe q hq2 8 4 2 rfl q4
  have q9 := qo q hq1 9 4 rfl
  have q10 := qe q hq2 10 5 0 rfl q5
  have q12 := qe q hq2 12 6 1 rfl q6
  have q13 := qo q hq1 13 6 rfl
  have q14 := qe q hq2 14 7 0 rfl q7
  have q15 := qo q hq1 15 7 rfl
  have q17 := qo q hq1 17 8 rfl
  have q18 := qe q hq2 18 9 0 rfl q9
  have q20 := qe q hq2 20 10 1 rfl q10
  have q24 := qe q hq2 24 12 2 rfl q12
  have q25 := qo q hq1 25 12 rfl
  have q26 := qe q hq2 26 13 0 rfl q13
  have q28 := qe q hq2 28 14 1 rfl q14
  have q29 := qo q hq1 29 14 rfl
  have q30 := qe q hq2 30 15 0 rfl q15
  have q49 := qo q hq1 49 24 rfl
  have q50 := qe q hq2 50 25 0 rfl q25
  have q52 := qe q hq2 52 26 1 rfl q26
  have q56 := qe q hq2 56 28 2 rfl q28
  have q57 := qo q hq1 57 28 rfl
  have q58 := qe q hq2 58 29 0 rfl q29
  have q60 := qe q hq2 60 30 1 rfl q30
  have q113 := qo q hq1 113 56 rfl
  have q114 := qe q hq2 114 57 0 rfl q57
  have q116 := qe q hq2 116 58 1 rfl q58
  have q120 := qe q hq2 120 60 2 rfl q60
  have a1 := ao a ha1 1 0 1 rfl a0
  have a3 := ao a ha1 3 1 1 rfl a1
  have a7 := ao a ha1 7 3 1 rfl a3
  have a15 := ao a ha1 15 7 1 rfl a7
  have a2 := ae q a ha2 2 1 0 0 1 1 1 1 3 rfl q1 a1 a0 a1
  have a5 := ao a ha1 5 2 3 rfl a2
  have a6 := ae q a ha2 6 3 0 2 5 1 3 3 7 rfl q3 a3 a2 a5
  have a13 := ao a ha1 13 6 7 rfl a6
  have a14 := ae q a ha2 14 7 0 6 13 1 7 7 15 rfl q7 a7 a6 a13
  have a29 := ao a ha1 29 14 15 rfl a14
  have a30 := ae q a ha2 30 15 0 14 29 1 15 15 31 rfl q15 a15 a14 a29
  have a4 := ae q a ha2 4 2 1 0 2 3 1 3 7 rfl q2 a2 a0 a2
  have a9 := ao a ha1 9 4 7 rfl a4
  have a10 := ae q a ha2 10 5 0 4 9 3 7 7 17 rfl q5 a5 a4 a9
  have a12 := ae q a ha2 12 6 1 4 10 7 7 17 31 rfl q6 a6 a4 a10
  have a25 := ao a ha1 25 12 31 rfl a12
  have a26 := ae q a ha2 26 13 0 12 25 7 31 31 69 rfl q13 a13 a12 a25
  have a28 := ae q a ha2 28 14 1 12 26 15 31 69 115 rfl q14 a14 a12 a26
  have a57 := ao a ha1 57 28 115 rfl a28
  have a58 := ae q a ha2 58 29 0 28 57 15 115 115 245 rfl q29 a29 a28 a57
  have a60 := ae q a ha2 60 30 1 28 58 31 115 245 391 rfl q30 a30 a28 a58
  have a8 := ae q a ha2 8 4 2 0 4 7 1 7 15 rfl q4 a4 a0 a4
  have a17 := ao a ha1 17 8 15 rfl a8
  have a18 := ae q a ha2 18 9 0 8 17 7 15 15 37 rfl q9 a9 a8 a17
  have a20 := ae q a ha2 20 10 1 8 18 17 15 37 69 rfl q10 a10 a8 a18
  have a24 := ae q a ha2 24 12 2 8 20 31 15 69 115 rfl q12 a12 a8 a20
  have a49 := ao a ha1 49 24 115 rfl a24
  have a50 := ae q a ha2 50 25 0 24 49 31 115 115 261 rfl q25 a25 a24 a49
  have a52 := ae q a ha2 52 26 1 24 50 69 115 261 445 rfl q26 a26 a24 a50
  have a56 := ae q a ha2 56 28 2 24 52 115 115 445 675 rfl q28 a28 a24 a52
  have a113 := ao a ha1 113 56 675 rfl a56
  have a114 := ae q a ha2 114 57 0 56 113 115 675 675 1465 rfl q57 a57 a56 a113
  have a116 := ae q a ha2 116 58 1 56 114 245 675 1465 2385 rfl q58 a58 a56 a114
  have a120 := ae q a ha2 120 60 2 56 116 391 675 2385 3451 rfl q60 a60 a56 a116
  have a16 := ae q a ha2 16 8 3 0 8 15 1 15 31 rfl q8 a8 a0 a8
  have a33 := ao a ha1 33 16 31 rfl a16
  have a34 := ae q a ha2 34 17 0 16 33 15 31 31 77 rfl q17 a17 a16 a33
  have a36 := ae q a ha2 36 18 1 16 34 37 31 77 145 rfl q18 a18 a16 a34
  have a40 := ae q a ha2 40 20 2 16 36 69 31 145 245 rfl q20 a20 a16 a36
  have a48 := ae q a ha2 48 24 3 16 40 115 31 245 391 rfl q24 a24 a16 a40
  have a97 := ao a ha1 97 48 391 rfl a48
  have a98 := ae q a ha2 98 49 0 48 97 115 391 391 897 rfl q49 a49 a48 a97
  have a100 := ae q a ha2 100 50 1 48 98 261 391 897 1549 rfl q50 a50 a48 a98
  have a104 := ae q a ha2 104 52 2 48 100 445 391 1549 2385 rfl q52 a52 a48 a100
  have a112 := ae q a ha2 112 56 3 48 104 675 391 2385 3451 rfl q56 a56 a48 a104
  have a225 := ao a ha1 225 112 3451 rfl a112
  have a226 := ae q a ha2 226 113 0 112 225 675 3451 3451 7577 rfl q113 a113 a112 a225
  have a228 := ae q a ha2 228 114 1 112 226 1465 3451 7577 12493 rfl q114 a114 a112 a226
  have a232 := ae q a ha2 232 116 2 112 228 2385 3451 12493 18329 rfl q116 a116 a112 a228
  have a240 := ae q a ha2 240 120 3 112 232 3451 3451 18329 25231 rfl q120 a120 a112 a232
  intro m hm n hn
  simp only [Finset.mem_range] at hm hn
  interval_cases m <;> interval_cases n <;>
    simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub] <;>
    simp only [a0, a1, a2, a3, a4, a6, a7, a8, a12, a14, a15, a16, a24, a28, a30, a48, a56, a60, a112, a120, a240] <;> decide
