import OMAStatements.S_mo_434911
import Mathlib

open OMA.S_mo_434911
theorem qodd {q : ℕ → ℕ} (h : ∀ n, q (2*n+1) = 0) (n : ℕ) : q (2*n+1) = 0 := h n

theorem qeven {q : ℕ → ℕ} (h : ∀ n, 1 ≤ n → q (2*n) = q n + 1) {n e : ℕ}
    (he : q n = e) (hn : 1 ≤ n := by norm_num) : q (2*n) = e + 1 := by
  rw [h n hn, he]

theorem aodd {a : ℕ → ℕ} (h : ∀ n, a (2*n+1) = a n) {n v : ℕ} (hv : a n = v) : a (2*n+1) = v := by
  rw [h n, hv]

theorem aeven {q a : ℕ → ℕ}
    (h : ∀ n, 1 ≤ n → a (2*n) = a n + a (n - 2 ^ q n) + a (2*n - 2 ^ q n))
    {n e u w v1 v2 v3 : ℕ} (hq : q n = e) (h1 : a n = v1) (h2 : a u = v2) (h3 : a w = v3)
    (hn : 1 ≤ n := by norm_num) (hu : n - 2 ^ e = u := by norm_num)
    (hw : 2*n - 2 ^ e = w := by norm_num) : a (2*n) = v1 + v2 + v3 := by
  subst hq
  rw [h n hn, hu, hw, h1, h2, h3]

theorem OMA.solution : type_of% @OMA.S_mo_434911.main := by
  intro q a hq1 hq2 a0 ha1 ha2
  have q1 : q 1 = 0 := qodd hq1 0
  have q2 : q 2 = 1 := qeven hq2 q1
  have q3 : q 3 = 0 := qodd hq1 1
  have q4 : q 4 = 2 := qeven hq2 q2
  have q5 : q 5 = 0 := qodd hq1 2
  have q6 : q 6 = 1 := qeven hq2 q3
  have q7 : q 7 = 0 := qodd hq1 3
  have q8 : q 8 = 3 := qeven hq2 q4
  have q9 : q 9 = 0 := qodd hq1 4
  have q10 : q 10 = 1 := qeven hq2 q5
  have q12 : q 12 = 2 := qeven hq2 q6
  have q13 : q 13 = 0 := qodd hq1 6
  have q14 : q 14 = 1 := qeven hq2 q7
  have q15 : q 15 = 0 := qodd hq1 7
  have q17 : q 17 = 0 := qodd hq1 8
  have q18 : q 18 = 1 := qeven hq2 q9
  have q20 : q 20 = 2 := qeven hq2 q10
  have q24 : q 24 = 3 := qeven hq2 q12
  have q25 : q 25 = 0 := qodd hq1 12
  have q26 : q 26 = 1 := qeven hq2 q13
  have q28 : q 28 = 2 := qeven hq2 q14
  have q29 : q 29 = 0 := qodd hq1 14
  have q30 : q 30 = 1 := qeven hq2 q15
  have q49 : q 49 = 0 := qodd hq1 24
  have q50 : q 50 = 1 := qeven hq2 q25
  have q52 : q 52 = 2 := qeven hq2 q26
  have q56 : q 56 = 3 := qeven hq2 q28
  have q57 : q 57 = 0 := qodd hq1 28
  have q58 : q 58 = 1 := qeven hq2 q29
  have q60 : q 60 = 2 := qeven hq2 q30
  have q113 : q 113 = 0 := qodd hq1 56
  have q114 : q 114 = 1 := qeven hq2 q57
  have q116 : q 116 = 2 := qeven hq2 q58
  have q120 : q 120 = 3 := qeven hq2 q60
  have a1 : a 1 = 1 := aodd ha1 a0
  have a3 : a 3 = 1 := aodd ha1 a1
  have a7 : a 7 = 1 := aodd ha1 a3
  have a15 : a 15 = 1 := aodd ha1 a7
  have a2 : a 2 = 3 := aeven ha2 q1 a1 a0 a1
  have a5 : a 5 = 3 := aodd ha1 a2
  have a6 : a 6 = 7 := aeven ha2 q3 a3 a2 a5
  have a13 : a 13 = 7 := aodd ha1 a6
  have a14 : a 14 = 15 := aeven ha2 q7 a7 a6 a13
  have a29 : a 29 = 15 := aodd ha1 a14
  have a30 : a 30 = 31 := aeven ha2 q15 a15 a14 a29
  have a4 : a 4 = 7 := aeven ha2 q2 a2 a0 a2
  have a9 : a 9 = 7 := aodd ha1 a4
  have a10 : a 10 = 17 := aeven ha2 q5 a5 a4 a9
  have a12 : a 12 = 31 := aeven ha2 q6 a6 a4 a10
  have a25 : a 25 = 31 := aodd ha1 a12
  have a26 : a 26 = 69 := aeven ha2 q13 a13 a12 a25
  have a28 : a 28 = 115 := aeven ha2 q14 a14 a12 a26
  have a57 : a 57 = 115 := aodd ha1 a28
  have a58 : a 58 = 245 := aeven ha2 q29 a29 a28 a57
  have a60 : a 60 = 391 := aeven ha2 q30 a30 a28 a58
  have a8 : a 8 = 15 := aeven ha2 q4 a4 a0 a4
  have a17 : a 17 = 15 := aodd ha1 a8
  have a18 : a 18 = 37 := aeven ha2 q9 a9 a8 a17
  have a20 : a 20 = 69 := aeven ha2 q10 a10 a8 a18
  have a24 : a 24 = 115 := aeven ha2 q12 a12 a8 a20
  have a49 : a 49 = 115 := aodd ha1 a24
  have a50 : a 50 = 261 := aeven ha2 q25 a25 a24 a49
  have a52 : a 52 = 445 := aeven ha2 q26 a26 a24 a50
  have a56 : a 56 = 675 := aeven ha2 q28 a28 a24 a52
  have a113 : a 113 = 675 := aodd ha1 a56
  have a114 : a 114 = 1465 := aeven ha2 q57 a57 a56 a113
  have a116 : a 116 = 2385 := aeven ha2 q58 a58 a56 a114
  have a120 : a 120 = 3451 := aeven ha2 q60 a60 a56 a116
  have a16 : a 16 = 31 := aeven ha2 q8 a8 a0 a8
  have a33 : a 33 = 31 := aodd ha1 a16
  have a34 : a 34 = 77 := aeven ha2 q17 a17 a16 a33
  have a36 : a 36 = 145 := aeven ha2 q18 a18 a16 a34
  have a40 : a 40 = 245 := aeven ha2 q20 a20 a16 a36
  have a48 : a 48 = 391 := aeven ha2 q24 a24 a16 a40
  have a97 : a 97 = 391 := aodd ha1 a48
  have a98 : a 98 = 897 := aeven ha2 q49 a49 a48 a97
  have a100 : a 100 = 1549 := aeven ha2 q50 a50 a48 a98
  have a104 : a 104 = 2385 := aeven ha2 q52 a52 a48 a100
  have a112 : a 112 = 3451 := aeven ha2 q56 a56 a48 a104
  have a225 : a 225 = 3451 := aodd ha1 a112
  have a226 : a 226 = 7577 := aeven ha2 q113 a113 a112 a225
  have a228 : a 228 = 12493 := aeven ha2 q114 a114 a112 a226
  have a232 : a 232 = 18329 := aeven ha2 q116 a116 a112 a228
  have a240 : a 240 = 25231 := aeven ha2 q120 a120 a112 a232
  intro m hm n hn
  simp only [Finset.mem_range] at hm hn
  interval_cases m <;> interval_cases n <;>
    simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub, a0, a1, a2, a3, a4, a6, a7, a8, a12,
      a14, a15, a16, a24, a28, a30, a48, a56, a60, a112, a120, a240] <;> decide
