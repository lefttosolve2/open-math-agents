import OMAStatements.S_oeis_a123120
import Mathlib

namespace A9

open OMA.S_oeis_a123120

theorem castS {n n' m m' : ℕ} (h : IsSumPosSquares n m) (hn : n = n') (hm : m = m') :
    IsSumPosSquares n' m' := by
  subst hn; subst hm; exact h

theorem z0 : IsSumPosSquares 0 0 :=
  ⟨fun _ => 1, fun _ => Nat.one_pos, by simp⟩

theorem stp {n m : ℕ} (k : ℕ) (hk : 0 < k) (h : IsSumPosSquares n m) :
    IsSumPosSquares (n + 1) (m + k ^ 2) := by
  obtain ⟨f, hf, hs⟩ := h
  refine ⟨@Fin.cons n (fun _ => ℕ) k f, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa using hk
    | succ j => simpa using hf j
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega

theorem s1 {n m : ℕ} (h : IsSumPosSquares n m) : IsSumPosSquares (n + 1) (m + 1) :=
  castS (stp 1 (by norm_num) h) rfl (by norm_num)

theorem s2 {n m : ℕ} (h : IsSumPosSquares n m) : IsSumPosSquares (n + 1) (m + 4) :=
  castS (stp 2 (by norm_num) h) rfl (by norm_num)

theorem s3 {n m : ℕ} (h : IsSumPosSquares n m) : IsSumPosSquares (n + 1) (m + 9) :=
  castS (stp 3 (by norm_num) h) rfl (by norm_num)

theorem s4 {n m : ℕ} (h : IsSumPosSquares n m) : IsSumPosSquares (n + 1) (m + 16) :=
  castS (stp 4 (by norm_num) h) rfl (by norm_num)

theorem s5 {n m : ℕ} (h : IsSumPosSquares n m) : IsSumPosSquares (n + 1) (m + 25) :=
  castS (stp 5 (by norm_num) h) rfl (by norm_num)

theorem ones : ∀ n : ℕ, IsSumPosSquares n n
  | 0 => z0
  | n + 1 => s1 (ones n)

theorem sq_cases (k : ℕ) (hk : 0 < k) : k ^ 2 = 1 ∨ k ^ 2 = 4 ∨ k ^ 2 = 9 ∨ 16 ≤ k ^ 2 := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with h | h | h | h
  · subst h; left; norm_num
  · subst h; right; left; norm_num
  · subst h; right; right; left; norm_num
  · right; right; right
    have h2 : 4 ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left h 2
    have h3 : (4 : ℕ) ^ 2 = 16 := by norm_num
    omega

theorem fwd : ∀ n m : ℕ, IsSumPosSquares n m →
    n ≤ m ∧ m ≠ n + 1 ∧ m ≠ n + 2 ∧ m ≠ n + 4 ∧ m ≠ n + 5 ∧
      m ≠ n + 7 ∧ m ≠ n + 10 ∧ m ≠ n + 13 := by
  intro n
  induction n with
  | zero =>
    rintro m ⟨f, hf, hs⟩
    have h0 : m = 0 := by rw [← hs]; simp
    omega
  | succ n ih =>
    rintro m ⟨f, hf, hs⟩
    rw [Fin.sum_univ_succ] at hs
    have key : ∀ a t : ℕ, a + t = m → IsSumPosSquares n t →
        (a = 1 ∨ a = 4 ∨ a = 9 ∨ 16 ≤ a) →
        (n + 1 ≤ m ∧ m ≠ n + 1 + 1 ∧ m ≠ n + 1 + 2 ∧ m ≠ n + 1 + 4 ∧ m ≠ n + 1 + 5 ∧
          m ≠ n + 1 + 7 ∧ m ≠ n + 1 + 10 ∧ m ≠ n + 1 + 13) := by
      intro a t e1 e2 e3
      have h1 := ih t e2
      omega
    exact key _ _ hs ⟨fun i => f i.succ, fun i => hf i.succ, rfl⟩ (sq_cases (f 0) (hf 0))

theorem opt {J x : ℕ} (k : ℕ) (h : ∃ j, j ≤ J ∧ IsSumPosSquares j x) :
    ∃ j, j ≤ J + 1 ∧ IsSumPosSquares j (x + k ^ 2) := by
  obtain ⟨j, hj, hs⟩ := h
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    exact ⟨j, by omega, castS hs rfl (by norm_num)⟩
  · exact ⟨j + 1, by omega, stp k hk hs⟩

theorem six_big (m : ℕ) (h : 26 ≤ m) : IsSumPosSquares 6 m := by
  obtain ⟨a, b, c, d, he⟩ := Nat.sum_four_squares (m - 26)
  have h0 : ∃ j, j ≤ 0 ∧ IsSumPosSquares j 0 := ⟨0, le_refl 0, z0⟩
  obtain ⟨j, hj, hs⟩ := opt d (opt c (opt b (opt a h0)))
  have hx : 0 + a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = m - 26 := by omega
  rw [hx] at hs
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with e | e | e | e | e
  · subst e; exact castS (s3 (s2 (s2 (s2 (s2 (s1 hs)))))) (by omega) (by omega)
  · subst e; exact castS (s4 (s2 (s2 (s1 (s1 hs))))) (by omega) (by omega)
  · subst e; exact castS (s3 (s3 (s2 (s2 hs)))) (by omega) (by omega)
  · subst e; exact castS (s4 (s3 (s1 hs))) (by omega) (by omega)
  · subst e; exact castS (s5 (s1 hs)) (by omega) (by omega)

theorem six_ge (m : ℕ) (h : 20 ≤ m) : IsSumPosSquares 6 m := by
  rcases (by omega : m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 ∨ m = 24 ∨ m = 25 ∨ 26 ≤ m)
    with e | e | e | e | e | e | e
  · exact castS (s3 (s2 (s2 (s1 (s1 (s1 z0)))))) (by omega) (by omega)
  · exact castS (s4 (s1 (s1 (s1 (s1 (s1 z0)))))) (by omega) (by omega)
  · exact castS (s3 (s3 (s1 (s1 (s1 (s1 z0)))))) (by omega) (by omega)
  · exact castS (s3 (s2 (s2 (s2 (s1 (s1 z0)))))) (by omega) (by omega)
  · exact castS (s2 (s2 (s2 (s2 (s2 (s2 z0)))))) (by omega) (by omega)
  · exact castS (s3 (s3 (s2 (s1 (s1 (s1 z0)))))) (by omega) (by omega)
  · exact six_big m e

theorem big : ∀ d m : ℕ, 6 + d + 14 ≤ m → IsSumPosSquares (6 + d) m
  | 0, m, h => six_ge m (by omega)
  | d + 1, m, h => castS (s1 (big d (m - 1) (by omega))) (by omega) (by omega)

theorem bwd (n m : ℕ) (hn : 6 ≤ n) (h0 : n ≤ m) (h1 : m ≠ n + 1) (h2 : m ≠ n + 2)
    (h4 : m ≠ n + 4) (h5 : m ≠ n + 5) (h7 : m ≠ n + 7) (h10 : m ≠ n + 10)
    (h13 : m ≠ n + 13) : IsSumPosSquares n m := by
  rcases (by omega : m = n ∨ m = n + 3 ∨ m = n + 6 ∨ m = n + 8 ∨ m = n + 9 ∨ m = n + 11 ∨
    m = n + 12 ∨ n + 14 ≤ m) with e | e | e | e | e | e | e | e
  · exact castS (ones n) rfl (by omega)
  · exact castS (s2 (ones (n - 1))) (by omega) (by omega)
  · exact castS (s2 (s2 (ones (n - 2)))) (by omega) (by omega)
  · exact castS (s3 (ones (n - 1))) (by omega) (by omega)
  · exact castS (s2 (s2 (s2 (ones (n - 3))))) (by omega) (by omega)
  · exact castS (s3 (s2 (ones (n - 2)))) (by omega) (by omega)
  · exact castS (s2 (s2 (s2 (s2 (ones (n - 4)))))) (by omega) (by omega)
  · exact castS (big (n - 6) m (by omega)) (by omega) rfl

end A9

theorem OMA.solution : type_of% @OMA.S_oeis_a123120.main := by
  intro n hn m hm
  constructor
  · exact A9.fwd n m
  · rintro ⟨h0, h1, h2, h4, h5, h7, h10, h13⟩
    exact A9.bwd n m hn h0 h1 h2 h4 h5 h7 h10 h13
