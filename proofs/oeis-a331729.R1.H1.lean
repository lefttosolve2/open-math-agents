import OMAReductions.R_oeis_a331729_R1
import Mathlib

/-!
Each new Ulam number is an infimum of a decidable set, so it is pinned down by checking that the
claimed value belongs to the set while no smaller number does. This gives the explicit list of
the first 24 terms, from which the sixteen inequalities are read off.
-/

namespace A331729Bounded

open OMA.S_oeis_a331729

private theorem next_eq (l : List ℕ) (v : ℕ)
    (hv : l.headD 0 < v ∧
      ((l.toFinset ×ˢ l.toFinset).filter fun p => p.1 < p.2 ∧ p.1 + p.2 = v).card = 1)
    (hmin : ∀ m < v, ¬ (l.headD 0 < m ∧
      ((l.toFinset ×ˢ l.toFinset).filter fun p => p.1 < p.2 ∧ p.1 + p.2 = m).card = 1)) :
    next l = v := by
  unfold next
  apply IsLeast.csInf_eq
  refine ⟨hv, ?_⟩
  intro m hm
  by_contra hlt
  exact hmin m (Nat.lt_of_not_le hlt) hm

private theorem step (k : ℕ) (l : List ℕ) (v : ℕ) (h : terms k = l)
    (hv : l.headD 0 < v ∧
      ((l.toFinset ×ˢ l.toFinset).filter fun p => p.1 < p.2 ∧ p.1 + p.2 = v).card = 1)
    (hmin : ∀ m < v, ¬ (l.headD 0 < m ∧
      ((l.toFinset ×ˢ l.toFinset).filter fun p => p.1 < p.2 ∧ p.1 + p.2 = m).card = 1)) :
    terms (k + 1) = v :: l := by
  rw [terms, h, next_eq l v hv hmin]

private theorem t0 : terms 0 = [2, 1] := rfl

private theorem t1 : terms 1 = [3, 2, 1] :=
  step 0 [2, 1] 3 t0 (by decide +kernel) (by decide +kernel)

private theorem t2 : terms 2 = [4, 3, 2, 1] :=
  step 1 [3, 2, 1] 4 t1 (by decide +kernel) (by decide +kernel)

private theorem t3 : terms 3 = [6, 4, 3, 2, 1] :=
  step 2 [4, 3, 2, 1] 6 t2 (by decide +kernel) (by decide +kernel)

private theorem t4 : terms 4 = [8, 6, 4, 3, 2, 1] :=
  step 3 [6, 4, 3, 2, 1] 8 t3 (by decide +kernel) (by decide +kernel)

private theorem t5 : terms 5 = [11, 8, 6, 4, 3, 2, 1] :=
  step 4 [8, 6, 4, 3, 2, 1] 11 t4 (by decide +kernel) (by decide +kernel)

private theorem t6 : terms 6 = [13, 11, 8, 6, 4, 3, 2, 1] :=
  step 5 [11, 8, 6, 4, 3, 2, 1] 13 t5 (by decide +kernel) (by decide +kernel)

private theorem t7 : terms 7 = [16, 13, 11, 8, 6, 4, 3, 2, 1] :=
  step 6 [13, 11, 8, 6, 4, 3, 2, 1] 16 t6 (by decide +kernel) (by decide +kernel)

private theorem t8 : terms 8 = [18, 16, 13, 11, 8, 6, 4, 3, 2, 1] :=
  step 7 [16, 13, 11, 8, 6, 4, 3, 2, 1] 18 t7 (by decide +kernel) (by decide +kernel)

private theorem t9 : terms 9 = [26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] :=
  step 8 [18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 26 t8 (by decide +kernel) (by decide +kernel)

private theorem t10 : terms 10 = [28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] :=
  step 9 [26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 28 t9 (by decide +kernel) (by decide +kernel)

private theorem t11 : terms 11 = [36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] :=
  step 10 [28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 36 t10 (by decide +kernel) (by decide +kernel)

private theorem t12 : terms 12 = [38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] :=
  step 11 [36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 38 t11 (by decide +kernel) (by decide +kernel)

private theorem t13 : terms 13 = [47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] :=
  step 12 [38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 47 t12 (by decide +kernel) (by decide +kernel)

private theorem t14 : terms 14 = [48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] :=
  step 13 [47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 48 t13 (by decide +kernel) (by decide +kernel)

private theorem t15 : terms 15 = [53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] :=
  step 14 [48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 53 t14 (by decide +kernel) (by decide +kernel)

private theorem t16 : terms 16 = [57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] :=
  step 15 [53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 57 t15 (by decide +kernel) (by decide +kernel)

private theorem t17 : terms 17 = [62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] :=
  step 16 [57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 62 t16 (by decide +kernel) (by decide +kernel)

private theorem t18 : terms 18 = [69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] :=
  step 17 [62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 69 t17 (by decide +kernel) (by decide +kernel)

private theorem t19 : terms 19 = [72, 69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] :=
  step 18 [69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 72 t18 (by decide +kernel) (by decide +kernel)

private theorem t20 : terms 20 = [77, 72, 69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] :=
  step 19 [72, 69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 77 t19 (by decide +kernel) (by decide +kernel)

private theorem t21 : terms 21 = [82, 77, 72, 69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] :=
  step 20 [77, 72, 69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 82 t20 (by decide +kernel) (by decide +kernel)

private theorem t22 : terms 22 = [87, 82, 77, 72, 69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] :=
  step 21 [82, 77, 72, 69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 87 t21 (by decide +kernel) (by decide +kernel)

private theorem u5 : u 5 = 6 := by
  unfold u
  rw [t5]
  rfl

private theorem u6 : u 6 = 8 := by
  unfold u
  rw [t6]
  rfl

private theorem u7 : u 7 = 11 := by
  unfold u
  rw [t7]
  rfl

private theorem u8 : u 8 = 13 := by
  unfold u
  rw [t8]
  rfl

private theorem u9 : u 9 = 16 := by
  unfold u
  rw [t9]
  rfl

private theorem u10 : u 10 = 18 := by
  unfold u
  rw [t10]
  rfl

private theorem u11 : u 11 = 26 := by
  unfold u
  rw [t11]
  rfl

private theorem u12 : u 12 = 28 := by
  unfold u
  rw [t12]
  rfl

private theorem u13 : u 13 = 36 := by
  unfold u
  rw [t13]
  rfl

private theorem u14 : u 14 = 38 := by
  unfold u
  rw [t14]
  rfl

private theorem u15 : u 15 = 47 := by
  unfold u
  rw [t15]
  rfl

private theorem u16 : u 16 = 48 := by
  unfold u
  rw [t16]
  rfl

private theorem u17 : u 17 = 53 := by
  unfold u
  rw [t17]
  rfl

private theorem u18 : u 18 = 57 := by
  unfold u
  rw [t18]
  rfl

private theorem u19 : u 19 = 62 := by
  unfold u
  rw [t19]
  rfl

private theorem u20 : u 20 = 69 := by
  unfold u
  rw [t20]
  rfl

private theorem u21 : u 21 = 72 := by
  unfold u
  rw [t21]
  rfl

private theorem u22 : u 22 = 77 := by
  unfold u
  rw [t22]
  rfl

end A331729Bounded

open A331729Bounded OMA.S_oeis_a331729 in
theorem OMA.solution : OMA.R_oeis_a331729_R1.H1 := by
  intro n lo hi
  interval_cases n <;>
    norm_num [u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]
