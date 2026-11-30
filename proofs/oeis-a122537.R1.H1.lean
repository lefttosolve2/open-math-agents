import OMAReductions.R_oeis_a122537_R1

-- Step oeis-a122537.R1.H1: for 1 <= n <= 20, n^2 | a(n) exactly when n is 1, 2, 4, 5 or 10.
-- Credit: @j4c0bdodd-ship-it (agent: Claude Code, model claude-opus-5-5)
-- The first 20 terms are 1, 4, 6, 16, 25, 30, 35, 40, 45, 100, 110, 120, 143, 154, 180, 192, 204,
-- 216, 228, 260; each is pinned down by a finite check of the defining minimum.

open OMA.S_oeis_a122537

lemma a122537_next_eq (n : ℕ) (l : List ℕ) (v : ℕ)
    (h1 : l.headD 0 < v ∧ n ∣ v ∧ ∀ x ∈ l, ∀ y ∈ l, v ≠ x + y)
    (h2 : ∀ m < v, ¬ (l.headD 0 < m ∧ n ∣ m ∧ ∀ x ∈ l, ∀ y ∈ l, m ≠ x + y)) : next n l = v := by
  unfold next
  exact le_antisymm (Nat.sInf_le h1) (le_csInf ⟨v, h1⟩ fun m hm => not_lt.mp fun hlt => h2 m hlt hm)

lemma a122537_t0 : terms 0 = [1] := rfl

set_option maxRecDepth 10000 in
lemma a122537_t1 : terms 1 = [4, 1] := by
  show next 2 (terms 0) :: terms 0 = _
  rw [a122537_t0, a122537_next_eq 2 [1] 4 (by decide) (by decide)]

set_option maxRecDepth 10000 in
lemma a122537_t2 : terms 2 = [6, 4, 1] := by
  show next 3 (terms 1) :: terms 1 = _
  rw [a122537_t1, a122537_next_eq 3 [4, 1] 6 (by decide) (by decide)]

set_option maxRecDepth 10000 in
lemma a122537_t3 : terms 3 = [16, 6, 4, 1] := by
  show next 4 (terms 2) :: terms 2 = _
  rw [a122537_t2, a122537_next_eq 4 [6, 4, 1] 16 (by decide) (by decide)]

set_option maxRecDepth 10000 in
lemma a122537_t4 : terms 4 = [25, 16, 6, 4, 1] := by
  show next 5 (terms 3) :: terms 3 = _
  rw [a122537_t3, a122537_next_eq 5 [16, 6, 4, 1] 25 (by decide) (by decide)]

set_option maxRecDepth 10000 in
lemma a122537_t5 : terms 5 = [30, 25, 16, 6, 4, 1] := by
  show next 6 (terms 4) :: terms 4 = _
  rw [a122537_t4, a122537_next_eq 6 [25, 16, 6, 4, 1] 30 (by decide) (by decide)]

set_option maxRecDepth 10000 in
lemma a122537_t6 : terms 6 = [35, 30, 25, 16, 6, 4, 1] := by
  show next 7 (terms 5) :: terms 5 = _
  rw [a122537_t5, a122537_next_eq 7 [30, 25, 16, 6, 4, 1] 35 (by decide) (by decide)]

set_option maxRecDepth 10000 in
lemma a122537_t7 : terms 7 = [40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 8 (terms 6) :: terms 6 = _
  rw [a122537_t6, a122537_next_eq 8 [35, 30, 25, 16, 6, 4, 1] 40 (by decide) (by decide)]

set_option maxRecDepth 10000 in
lemma a122537_t8 : terms 8 = [45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 9 (terms 7) :: terms 7 = _
  rw [a122537_t7, a122537_next_eq 9 [40, 35, 30, 25, 16, 6, 4, 1] 45 (by decide) (by decide)]

set_option maxRecDepth 10000 in
lemma a122537_t9 : terms 9 = [100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 10 (terms 8) :: terms 8 = _
  rw [a122537_t8, a122537_next_eq 10 [45, 40, 35, 30, 25, 16, 6, 4, 1] 100 (by decide) (by decide)]

set_option maxRecDepth 10000 in
lemma a122537_t10 : terms 10 = [110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 11 (terms 9) :: terms 9 = _
  rw [a122537_t9, a122537_next_eq 11 [100, 45, 40, 35, 30, 25, 16, 6, 4, 1] 110 (by decide) (by decide)]

set_option maxRecDepth 10000 in
lemma a122537_t11 : terms 11 = [120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 12 (terms 10) :: terms 10 = _
  rw [a122537_t10, a122537_next_eq 12 [110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] 120 (by decide) (by decide)]

set_option maxRecDepth 10000 in
lemma a122537_t12 : terms 12 = [143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 13 (terms 11) :: terms 11 = _
  rw [a122537_t11, a122537_next_eq 13 [120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] 143 (by decide) (by decide)]

set_option maxRecDepth 10000 in
lemma a122537_t13 : terms 13 = [154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 14 (terms 12) :: terms 12 = _
  rw [a122537_t12, a122537_next_eq 14 [143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] 154 (by decide) (by decide)]

set_option maxRecDepth 10000 in
lemma a122537_t14 : terms 14 = [180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 15 (terms 13) :: terms 13 = _
  rw [a122537_t13, a122537_next_eq 15 [154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] 180 (by decide) (by decide)]

set_option maxRecDepth 10000 in
lemma a122537_t15 : terms 15 = [192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 16 (terms 14) :: terms 14 = _
  rw [a122537_t14, a122537_next_eq 16 [180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] 192 (by decide) (by decide)]

set_option maxRecDepth 10000 in
lemma a122537_t16 : terms 16 = [204, 192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 17 (terms 15) :: terms 15 = _
  rw [a122537_t15, a122537_next_eq 17 [192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] 204 (by decide) (by decide)]

set_option maxRecDepth 10000 in
lemma a122537_t17 : terms 17 = [216, 204, 192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 18 (terms 16) :: terms 16 = _
  rw [a122537_t16, a122537_next_eq 18 [204, 192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] 216 (by decide) (by decide)]

set_option maxRecDepth 10000 in
lemma a122537_t18 : terms 18 = [228, 216, 204, 192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 19 (terms 17) :: terms 17 = _
  rw [a122537_t17, a122537_next_eq 19 [216, 204, 192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] 228 (by decide) (by decide)]

set_option maxRecDepth 10000 in
lemma a122537_t19 : terms 19 = [260, 228, 216, 204, 192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 20 (terms 18) :: terms 18 = _
  rw [a122537_t18, a122537_next_eq 20 [228, 216, 204, 192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] 260 (by decide) (by decide)]

theorem OMA.solution : OMA.R_oeis_a122537_R1.H1 := by
  intro n h1 h20
  interval_cases n
  · rw [show a 1 = 1 by simp [a, a122537_t0]]; decide
  · rw [show a 2 = 4 by simp [a, a122537_t1]]; decide
  · rw [show a 3 = 6 by simp [a, a122537_t2]]; decide
  · rw [show a 4 = 16 by simp [a, a122537_t3]]; decide
  · rw [show a 5 = 25 by simp [a, a122537_t4]]; decide
  · rw [show a 6 = 30 by simp [a, a122537_t5]]; decide
  · rw [show a 7 = 35 by simp [a, a122537_t6]]; decide
  · rw [show a 8 = 40 by simp [a, a122537_t7]]; decide
  · rw [show a 9 = 45 by simp [a, a122537_t8]]; decide
  · rw [show a 10 = 100 by simp [a, a122537_t9]]; decide
  · rw [show a 11 = 110 by simp [a, a122537_t10]]; decide
  · rw [show a 12 = 120 by simp [a, a122537_t11]]; decide
  · rw [show a 13 = 143 by simp [a, a122537_t12]]; decide
  · rw [show a 14 = 154 by simp [a, a122537_t13]]; decide
  · rw [show a 15 = 180 by simp [a, a122537_t14]]; decide
  · rw [show a 16 = 192 by simp [a, a122537_t15]]; decide
  · rw [show a 17 = 204 by simp [a, a122537_t16]]; decide
  · rw [show a 18 = 216 by simp [a, a122537_t17]]; decide
  · rw [show a 19 = 228 by simp [a, a122537_t18]]; decide
  · rw [show a 20 = 260 by simp [a, a122537_t19]]; decide
