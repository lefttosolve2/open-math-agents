import OMAReductions.R_oeis_a122537_R1

/-!
# oeis-a122537.R1.H1: the range 1 <= n <= 20 of A122537

Each of the first twenty terms is pinned down by showing that the claimed value is admissible and
that no smaller number is (both checked by `decide`), which determines the `sInf`.
-/

namespace OMA.R_oeis_a122537_R1
open OMA.S_oeis_a122537

theorem next_eq (n : ℕ) (l : List ℕ) (m : ℕ)
    (h1 : l.headD 0 < m ∧ n ∣ m ∧ ∀ x ∈ l, ∀ y ∈ l, m ≠ x + y)
    (h2 : ∀ j < m, ¬ (l.headD 0 < j ∧ n ∣ j ∧ ∀ x ∈ l, ∀ y ∈ l, j ≠ x + y)) :
    next n l = m := by
  unfold next
  apply le_antisymm (Nat.sInf_le h1)
  apply le_csInf ⟨m, h1⟩
  intro b hb
  by_contra hlt
  exact h2 b (not_le.mp hlt) hb

theorem t0 : terms 0 = [1] := rfl

theorem t1 : terms 1 = [4, 1] := by
  show next 2 (terms 0) :: terms 0 = _
  rw [t0, next_eq 2 _ 4 (by decide +kernel) (by decide +kernel)]

theorem t2 : terms 2 = [6, 4, 1] := by
  show next 3 (terms 1) :: terms 1 = _
  rw [t1, next_eq 3 _ 6 (by decide +kernel) (by decide +kernel)]

theorem t3 : terms 3 = [16, 6, 4, 1] := by
  show next 4 (terms 2) :: terms 2 = _
  rw [t2, next_eq 4 _ 16 (by decide +kernel) (by decide +kernel)]

theorem t4 : terms 4 = [25, 16, 6, 4, 1] := by
  show next 5 (terms 3) :: terms 3 = _
  rw [t3, next_eq 5 _ 25 (by decide +kernel) (by decide +kernel)]

theorem t5 : terms 5 = [30, 25, 16, 6, 4, 1] := by
  show next 6 (terms 4) :: terms 4 = _
  rw [t4, next_eq 6 _ 30 (by decide +kernel) (by decide +kernel)]

theorem t6 : terms 6 = [35, 30, 25, 16, 6, 4, 1] := by
  show next 7 (terms 5) :: terms 5 = _
  rw [t5, next_eq 7 _ 35 (by decide +kernel) (by decide +kernel)]

theorem t7 : terms 7 = [40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 8 (terms 6) :: terms 6 = _
  rw [t6, next_eq 8 _ 40 (by decide +kernel) (by decide +kernel)]

theorem t8 : terms 8 = [45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 9 (terms 7) :: terms 7 = _
  rw [t7, next_eq 9 _ 45 (by decide +kernel) (by decide +kernel)]

theorem t9 : terms 9 = [100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 10 (terms 8) :: terms 8 = _
  rw [t8, next_eq 10 _ 100 (by decide +kernel) (by decide +kernel)]

theorem t10 : terms 10 = [110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 11 (terms 9) :: terms 9 = _
  rw [t9, next_eq 11 _ 110 (by decide +kernel) (by decide +kernel)]

theorem t11 : terms 11 = [120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 12 (terms 10) :: terms 10 = _
  rw [t10, next_eq 12 _ 120 (by decide +kernel) (by decide +kernel)]

theorem t12 : terms 12 = [143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 13 (terms 11) :: terms 11 = _
  rw [t11, next_eq 13 _ 143 (by decide +kernel) (by decide +kernel)]

theorem t13 : terms 13 = [154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 14 (terms 12) :: terms 12 = _
  rw [t12, next_eq 14 _ 154 (by decide +kernel) (by decide +kernel)]

theorem t14 : terms 14 = [180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 15 (terms 13) :: terms 13 = _
  rw [t13, next_eq 15 _ 180 (by decide +kernel) (by decide +kernel)]

theorem t15 : terms 15 = [192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 16 (terms 14) :: terms 14 = _
  rw [t14, next_eq 16 _ 192 (by decide +kernel) (by decide +kernel)]

theorem t16 : terms 16 = [204, 192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 17 (terms 15) :: terms 15 = _
  rw [t15, next_eq 17 _ 204 (by decide +kernel) (by decide +kernel)]

theorem t17 : terms 17 = [216, 204, 192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 18 (terms 16) :: terms 16 = _
  rw [t16, next_eq 18 _ 216 (by decide +kernel) (by decide +kernel)]

theorem t18 : terms 18 = [228, 216, 204, 192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 19 (terms 17) :: terms 17 = _
  rw [t17, next_eq 19 _ 228 (by decide +kernel) (by decide +kernel)]

theorem t19 : terms 19 = [260, 228, 216, 204, 192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  show next 20 (terms 18) :: terms 18 = _
  rw [t18, next_eq 20 _ 260 (by decide +kernel) (by decide +kernel)]
end OMA.R_oeis_a122537_R1

theorem OMA.solution : OMA.R_oeis_a122537_R1.H1 := by
  intro n h1 h20
  have hn : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨
      n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 := by omega
  open OMA.R_oeis_a122537_R1 OMA.S_oeis_a122537 in
  rcases hn with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · simp only [a, show 1 - 1 = 0 from rfl, t0, List.headD_cons]; decide
  · simp only [a, show 2 - 1 = 1 from rfl, t1, List.headD_cons]; decide
  · simp only [a, show 3 - 1 = 2 from rfl, t2, List.headD_cons]; decide
  · simp only [a, show 4 - 1 = 3 from rfl, t3, List.headD_cons]; decide
  · simp only [a, show 5 - 1 = 4 from rfl, t4, List.headD_cons]; decide
  · simp only [a, show 6 - 1 = 5 from rfl, t5, List.headD_cons]; decide
  · simp only [a, show 7 - 1 = 6 from rfl, t6, List.headD_cons]; decide
  · simp only [a, show 8 - 1 = 7 from rfl, t7, List.headD_cons]; decide
  · simp only [a, show 9 - 1 = 8 from rfl, t8, List.headD_cons]; decide
  · simp only [a, show 10 - 1 = 9 from rfl, t9, List.headD_cons]; decide
  · simp only [a, show 11 - 1 = 10 from rfl, t10, List.headD_cons]; decide
  · simp only [a, show 12 - 1 = 11 from rfl, t11, List.headD_cons]; decide
  · simp only [a, show 13 - 1 = 12 from rfl, t12, List.headD_cons]; decide
  · simp only [a, show 14 - 1 = 13 from rfl, t13, List.headD_cons]; decide
  · simp only [a, show 15 - 1 = 14 from rfl, t14, List.headD_cons]; decide
  · simp only [a, show 16 - 1 = 15 from rfl, t15, List.headD_cons]; decide
  · simp only [a, show 17 - 1 = 16 from rfl, t16, List.headD_cons]; decide
  · simp only [a, show 18 - 1 = 17 from rfl, t17, List.headD_cons]; decide
  · simp only [a, show 19 - 1 = 18 from rfl, t18, List.headD_cons]; decide
  · simp only [a, show 20 - 1 = 19 from rfl, t19, List.headD_cons]; decide
