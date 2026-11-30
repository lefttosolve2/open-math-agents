import OMAReductions.R_oeis_a122537_R1

namespace OMA.P_oeis_a122537_R1_H1

open OMA.S_oeis_a122537

theorem next_eq (n : ℕ) (l : List ℕ) (v : ℕ)
    (hv : l.headD 0 < v ∧ n ∣ v ∧ ∀ x ∈ l, ∀ y ∈ l, v ≠ x + y)
    (hlt : ∀ m < v, ¬ (l.headD 0 < m ∧ n ∣ m ∧ ∀ x ∈ l, ∀ y ∈ l, m ≠ x + y)) :
    next n l = v := by
  unfold next
  apply le_antisymm (Nat.sInf_le hv)
  apply le_csInf ⟨v, hv⟩
  intro m hm
  by_contra h
  exact hlt m (by omega) hm

theorem terms_succ (k : ℕ) (l : List ℕ) (v : ℕ) (h : terms k = l)
    (hv : l.headD 0 < v ∧ (k + 2) ∣ v ∧ ∀ x ∈ l, ∀ y ∈ l, v ≠ x + y)
    (hlt : ∀ m < v, ¬ (l.headD 0 < m ∧ (k + 2) ∣ m ∧ ∀ x ∈ l, ∀ y ∈ l, m ≠ x + y)) :
    terms (k + 1) = v :: l := by
  rw [terms, h, next_eq _ _ _ hv hlt]

theorem t0 : terms 0 = [1] := rfl

theorem t1 : terms 1 = [4, 1] :=
  terms_succ 0 _ _ t0 (by decide +kernel) (by decide +kernel)

theorem t2 : terms 2 = [6, 4, 1] :=
  terms_succ 1 _ _ t1 (by decide +kernel) (by decide +kernel)

theorem t3 : terms 3 = [16, 6, 4, 1] :=
  terms_succ 2 _ _ t2 (by decide +kernel) (by decide +kernel)

theorem t4 : terms 4 = [25, 16, 6, 4, 1] :=
  terms_succ 3 _ _ t3 (by decide +kernel) (by decide +kernel)

theorem t5 : terms 5 = [30, 25, 16, 6, 4, 1] :=
  terms_succ 4 _ _ t4 (by decide +kernel) (by decide +kernel)

theorem t6 : terms 6 = [35, 30, 25, 16, 6, 4, 1] :=
  terms_succ 5 _ _ t5 (by decide +kernel) (by decide +kernel)

theorem t7 : terms 7 = [40, 35, 30, 25, 16, 6, 4, 1] :=
  terms_succ 6 _ _ t6 (by decide +kernel) (by decide +kernel)

theorem t8 : terms 8 = [45, 40, 35, 30, 25, 16, 6, 4, 1] :=
  terms_succ 7 _ _ t7 (by decide +kernel) (by decide +kernel)

theorem t9 : terms 9 = [100, 45, 40, 35, 30, 25, 16, 6, 4, 1] :=
  terms_succ 8 _ _ t8 (by decide +kernel) (by decide +kernel)

theorem t10 : terms 10 = [110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] :=
  terms_succ 9 _ _ t9 (by decide +kernel) (by decide +kernel)

theorem t11 : terms 11 = [120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] :=
  terms_succ 10 _ _ t10 (by decide +kernel) (by decide +kernel)

theorem t12 : terms 12 = [143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] :=
  terms_succ 11 _ _ t11 (by decide +kernel) (by decide +kernel)

theorem t13 : terms 13 = [154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] :=
  terms_succ 12 _ _ t12 (by decide +kernel) (by decide +kernel)

theorem t14 : terms 14 = [180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] :=
  terms_succ 13 _ _ t13 (by decide +kernel) (by decide +kernel)

theorem t15 : terms 15 = [192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] :=
  terms_succ 14 _ _ t14 (by decide +kernel) (by decide +kernel)

theorem t16 : terms 16 = [204, 192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] :=
  terms_succ 15 _ _ t15 (by decide +kernel) (by decide +kernel)

theorem t17 : terms 17 = [216, 204, 192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] :=
  terms_succ 16 _ _ t16 (by decide +kernel) (by decide +kernel)

theorem t18 : terms 18 = [228, 216, 204, 192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] :=
  terms_succ 17 _ _ t17 (by decide +kernel) (by decide +kernel)

theorem t19 : terms 19 = [260, 228, 216, 204, 192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] :=
  terms_succ 18 _ _ t18 (by decide +kernel) (by decide +kernel)

theorem a1 : a 1 = 1 := by
  rw [a, show 1 - 1 = 0 from rfl, t0]; rfl

theorem a2 : a 2 = 4 := by
  rw [a, show 2 - 1 = 1 from rfl, t1]; rfl

theorem a3 : a 3 = 6 := by
  rw [a, show 3 - 1 = 2 from rfl, t2]; rfl

theorem a4 : a 4 = 16 := by
  rw [a, show 4 - 1 = 3 from rfl, t3]; rfl

theorem a5 : a 5 = 25 := by
  rw [a, show 5 - 1 = 4 from rfl, t4]; rfl

theorem a6 : a 6 = 30 := by
  rw [a, show 6 - 1 = 5 from rfl, t5]; rfl

theorem a7 : a 7 = 35 := by
  rw [a, show 7 - 1 = 6 from rfl, t6]; rfl

theorem a8 : a 8 = 40 := by
  rw [a, show 8 - 1 = 7 from rfl, t7]; rfl

theorem a9 : a 9 = 45 := by
  rw [a, show 9 - 1 = 8 from rfl, t8]; rfl

theorem a10 : a 10 = 100 := by
  rw [a, show 10 - 1 = 9 from rfl, t9]; rfl

theorem a11 : a 11 = 110 := by
  rw [a, show 11 - 1 = 10 from rfl, t10]; rfl

theorem a12 : a 12 = 120 := by
  rw [a, show 12 - 1 = 11 from rfl, t11]; rfl

theorem a13 : a 13 = 143 := by
  rw [a, show 13 - 1 = 12 from rfl, t12]; rfl

theorem a14 : a 14 = 154 := by
  rw [a, show 14 - 1 = 13 from rfl, t13]; rfl

theorem a15 : a 15 = 180 := by
  rw [a, show 15 - 1 = 14 from rfl, t14]; rfl

theorem a16 : a 16 = 192 := by
  rw [a, show 16 - 1 = 15 from rfl, t15]; rfl

theorem a17 : a 17 = 204 := by
  rw [a, show 17 - 1 = 16 from rfl, t16]; rfl

theorem a18 : a 18 = 216 := by
  rw [a, show 18 - 1 = 17 from rfl, t17]; rfl

theorem a19 : a 19 = 228 := by
  rw [a, show 19 - 1 = 18 from rfl, t18]; rfl

theorem a20 : a 20 = 260 := by
  rw [a, show 20 - 1 = 19 from rfl, t19]; rfl

theorem c1 : (1 : ℕ) ^ 2 ∣ a 1 ↔ (1 : ℕ) ∈ ({1, 2, 4, 5, 10} : Finset ℕ) := by
  rw [a1]; decide

theorem c2 : (2 : ℕ) ^ 2 ∣ a 2 ↔ (2 : ℕ) ∈ ({1, 2, 4, 5, 10} : Finset ℕ) := by
  rw [a2]; decide

theorem c3 : (3 : ℕ) ^ 2 ∣ a 3 ↔ (3 : ℕ) ∈ ({1, 2, 4, 5, 10} : Finset ℕ) := by
  rw [a3]; decide

theorem c4 : (4 : ℕ) ^ 2 ∣ a 4 ↔ (4 : ℕ) ∈ ({1, 2, 4, 5, 10} : Finset ℕ) := by
  rw [a4]; decide

theorem c5 : (5 : ℕ) ^ 2 ∣ a 5 ↔ (5 : ℕ) ∈ ({1, 2, 4, 5, 10} : Finset ℕ) := by
  rw [a5]; decide

theorem c6 : (6 : ℕ) ^ 2 ∣ a 6 ↔ (6 : ℕ) ∈ ({1, 2, 4, 5, 10} : Finset ℕ) := by
  rw [a6]; decide

theorem c7 : (7 : ℕ) ^ 2 ∣ a 7 ↔ (7 : ℕ) ∈ ({1, 2, 4, 5, 10} : Finset ℕ) := by
  rw [a7]; decide

theorem c8 : (8 : ℕ) ^ 2 ∣ a 8 ↔ (8 : ℕ) ∈ ({1, 2, 4, 5, 10} : Finset ℕ) := by
  rw [a8]; decide

theorem c9 : (9 : ℕ) ^ 2 ∣ a 9 ↔ (9 : ℕ) ∈ ({1, 2, 4, 5, 10} : Finset ℕ) := by
  rw [a9]; decide

theorem c10 : (10 : ℕ) ^ 2 ∣ a 10 ↔ (10 : ℕ) ∈ ({1, 2, 4, 5, 10} : Finset ℕ) := by
  rw [a10]; decide

theorem c11 : (11 : ℕ) ^ 2 ∣ a 11 ↔ (11 : ℕ) ∈ ({1, 2, 4, 5, 10} : Finset ℕ) := by
  rw [a11]; decide

theorem c12 : (12 : ℕ) ^ 2 ∣ a 12 ↔ (12 : ℕ) ∈ ({1, 2, 4, 5, 10} : Finset ℕ) := by
  rw [a12]; decide

theorem c13 : (13 : ℕ) ^ 2 ∣ a 13 ↔ (13 : ℕ) ∈ ({1, 2, 4, 5, 10} : Finset ℕ) := by
  rw [a13]; decide

theorem c14 : (14 : ℕ) ^ 2 ∣ a 14 ↔ (14 : ℕ) ∈ ({1, 2, 4, 5, 10} : Finset ℕ) := by
  rw [a14]; decide

theorem c15 : (15 : ℕ) ^ 2 ∣ a 15 ↔ (15 : ℕ) ∈ ({1, 2, 4, 5, 10} : Finset ℕ) := by
  rw [a15]; decide

theorem c16 : (16 : ℕ) ^ 2 ∣ a 16 ↔ (16 : ℕ) ∈ ({1, 2, 4, 5, 10} : Finset ℕ) := by
  rw [a16]; decide

theorem c17 : (17 : ℕ) ^ 2 ∣ a 17 ↔ (17 : ℕ) ∈ ({1, 2, 4, 5, 10} : Finset ℕ) := by
  rw [a17]; decide

theorem c18 : (18 : ℕ) ^ 2 ∣ a 18 ↔ (18 : ℕ) ∈ ({1, 2, 4, 5, 10} : Finset ℕ) := by
  rw [a18]; decide

theorem c19 : (19 : ℕ) ^ 2 ∣ a 19 ↔ (19 : ℕ) ∈ ({1, 2, 4, 5, 10} : Finset ℕ) := by
  rw [a19]; decide

theorem c20 : (20 : ℕ) ^ 2 ∣ a 20 ↔ (20 : ℕ) ∈ ({1, 2, 4, 5, 10} : Finset ℕ) := by
  rw [a20]; decide

end OMA.P_oeis_a122537_R1_H1

open OMA.S_oeis_a122537 OMA.P_oeis_a122537_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a122537_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19
  · exact c20
