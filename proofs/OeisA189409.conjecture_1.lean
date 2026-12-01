import FormalConjectures.OEIS.«189409»

-- Disproof: the term with n = 9 is not squarefree. The ninth primorial is
-- 2·3·5·7·11·13·17·19·23 = 223092870, and 223092870^2 + 1 = 29^2 · 53 · 1116604864937.
-- Credit: @dogaozden

theorem OMA.A189409d.sP (k k' v : ℕ) (e : k' = k + 1) (h : k'.Prime) (hv : Nat.primeCounting k = v) :
    Nat.primeCounting k' = v + 1 := by
  subst e
  rw [← hv, ← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_succ, if_pos h, Finset.card_insert_of_notMem (Nat.notMem_primesLE k)]

theorem OMA.A189409d.sN (k k' v : ℕ) (e : k' = k + 1) (h : ¬ k'.Prime) (hv : Nat.primeCounting k = v) :
    Nat.primeCounting k' = v := by
  subst e
  rw [← hv, ← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_succ, if_neg h]

theorem OMA.A189409d.pc0 : Nat.primeCounting 0 = 0 := Nat.primeCounting_zero
theorem OMA.A189409d.pc1 : Nat.primeCounting 1 = 0 := OMA.A189409d.sN 0 1 0 rfl (by norm_num) OMA.A189409d.pc0
theorem OMA.A189409d.pc2 : Nat.primeCounting 2 = 1 := OMA.A189409d.sP 1 2 0 rfl (by norm_num) OMA.A189409d.pc1
theorem OMA.A189409d.pc3 : Nat.primeCounting 3 = 2 := OMA.A189409d.sP 2 3 1 rfl (by norm_num) OMA.A189409d.pc2
theorem OMA.A189409d.pc4 : Nat.primeCounting 4 = 2 := OMA.A189409d.sN 3 4 2 rfl (by norm_num) OMA.A189409d.pc3
theorem OMA.A189409d.pc5 : Nat.primeCounting 5 = 3 := OMA.A189409d.sP 4 5 2 rfl (by norm_num) OMA.A189409d.pc4
theorem OMA.A189409d.pc6 : Nat.primeCounting 6 = 3 := OMA.A189409d.sN 5 6 3 rfl (by norm_num) OMA.A189409d.pc5
theorem OMA.A189409d.pc7 : Nat.primeCounting 7 = 4 := OMA.A189409d.sP 6 7 3 rfl (by norm_num) OMA.A189409d.pc6
theorem OMA.A189409d.pc8 : Nat.primeCounting 8 = 4 := OMA.A189409d.sN 7 8 4 rfl (by norm_num) OMA.A189409d.pc7
theorem OMA.A189409d.pc9 : Nat.primeCounting 9 = 4 := OMA.A189409d.sN 8 9 4 rfl (by norm_num) OMA.A189409d.pc8
theorem OMA.A189409d.pc10 : Nat.primeCounting 10 = 4 := OMA.A189409d.sN 9 10 4 rfl (by norm_num) OMA.A189409d.pc9
theorem OMA.A189409d.pc11 : Nat.primeCounting 11 = 5 := OMA.A189409d.sP 10 11 4 rfl (by norm_num) OMA.A189409d.pc10
theorem OMA.A189409d.pc12 : Nat.primeCounting 12 = 5 := OMA.A189409d.sN 11 12 5 rfl (by norm_num) OMA.A189409d.pc11
theorem OMA.A189409d.pc13 : Nat.primeCounting 13 = 6 := OMA.A189409d.sP 12 13 5 rfl (by norm_num) OMA.A189409d.pc12
theorem OMA.A189409d.pc14 : Nat.primeCounting 14 = 6 := OMA.A189409d.sN 13 14 6 rfl (by norm_num) OMA.A189409d.pc13
theorem OMA.A189409d.pc15 : Nat.primeCounting 15 = 6 := OMA.A189409d.sN 14 15 6 rfl (by norm_num) OMA.A189409d.pc14
theorem OMA.A189409d.pc16 : Nat.primeCounting 16 = 6 := OMA.A189409d.sN 15 16 6 rfl (by norm_num) OMA.A189409d.pc15
theorem OMA.A189409d.pc17 : Nat.primeCounting 17 = 7 := OMA.A189409d.sP 16 17 6 rfl (by norm_num) OMA.A189409d.pc16
theorem OMA.A189409d.pc18 : Nat.primeCounting 18 = 7 := OMA.A189409d.sN 17 18 7 rfl (by norm_num) OMA.A189409d.pc17
theorem OMA.A189409d.pc19 : Nat.primeCounting 19 = 8 := OMA.A189409d.sP 18 19 7 rfl (by norm_num) OMA.A189409d.pc18
theorem OMA.A189409d.pc20 : Nat.primeCounting 20 = 8 := OMA.A189409d.sN 19 20 8 rfl (by norm_num) OMA.A189409d.pc19
theorem OMA.A189409d.pc21 : Nat.primeCounting 21 = 8 := OMA.A189409d.sN 20 21 8 rfl (by norm_num) OMA.A189409d.pc20
theorem OMA.A189409d.pc22 : Nat.primeCounting 22 = 8 := OMA.A189409d.sN 21 22 8 rfl (by norm_num) OMA.A189409d.pc21

theorem OMA.A189409d.nthP (q i : ℕ) (hq : q.Prime) (h : Nat.primeCounting (q - 1) = i) :
    Nat.nth Nat.Prime i = q := by
  rw [← h, Nat.primeCounting_sub_one]
  exact Nat.nth_count hq

theorem OMA.disproof : ¬ (type_of% @OeisA189409.conjecture_1) := by
  intro h
  have e0 := OMA.A189409d.nthP 2 0 (by norm_num) OMA.A189409d.pc1
  have e1 := OMA.A189409d.nthP 3 1 (by norm_num) OMA.A189409d.pc2
  have e2 := OMA.A189409d.nthP 5 2 (by norm_num) OMA.A189409d.pc4
  have e3 := OMA.A189409d.nthP 7 3 (by norm_num) OMA.A189409d.pc6
  have e4 := OMA.A189409d.nthP 11 4 (by norm_num) OMA.A189409d.pc10
  have e5 := OMA.A189409d.nthP 13 5 (by norm_num) OMA.A189409d.pc12
  have e6 := OMA.A189409d.nthP 17 6 (by norm_num) OMA.A189409d.pc16
  have e7 := OMA.A189409d.nthP 19 7 (by norm_num) OMA.A189409d.pc18
  have e8 := OMA.A189409d.nthP 23 8 (by norm_num) OMA.A189409d.pc22
  have ha : OeisA189409.a 9 = 49770428644836901 := by
    simp only [OeisA189409.a, Nat.kthPrimorial, Finset.prod_range_succ, Finset.prod_range_zero,
      e0, e1, e2, e3, e4, e5, e6, e7, e8]
    norm_num
  have h9 := h 9
  rw [ha] at h9
  have hu := h9 29 (Dvd.intro 59180057841661 (by norm_num))
  rw [Nat.isUnit_iff] at hu
  norm_num at hu
