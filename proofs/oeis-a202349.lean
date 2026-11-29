import OMAStatements.S_oeis_a202349
import Mathlib

-- Problem: A202349: a sequence equal to its third differences; it and its first two difference
-- sequences have pairwise disjoint values.
-- Upstream: formal-conjectures statements/oeis-a202349.lean:0 (declaration OMA.S_oeis_a202349.main)
-- Credit: @npnelson (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof. The recurrence a(n+3) = 3a(n+2) - 3a(n+1) + 2a(n) says exactly that the third difference
of a is a. Its characteristic polynomial is (x - 2)(x^2 - x + 1), so E(n) = 3a(n) - 7 * 2^n has
period 6: E = -4, -5, -1, 4, 5, 1, ... (shown through a(n+3) + a(n) = 21 * 2^n). Hence

  3 a(n) = 7 * 2^n + x,   3 d1(n) = 7 * 2^n + y,   3 d2(n) = 7 * 2^n + z,

where (x, y, z) is one of (-4,-1,5), (-5,4,1), (-1,5,-4), (4,1,-5), (5,-4,-1), (1,-5,4): three
distinct numbers of absolute value at most 5. An equality between values of two of the sequences
at indices i and j gives 7 |2^i - 2^j| <= 10, so i = j or {i, j} = {0, 1}. For i = j the offsets
differ, and the cases {0, 1} are checked directly.
-/

namespace ThirdDiffProof

open OMA.S_oeis_a202349

theorem a_rec (n : ℕ) : a (n + 3) = 3 * a (n + 2) - 3 * a (n + 1) + 2 * a n := by
  rw [a]

theorem a_add_aux (n : ℕ) :
    a (n + 3) + a n = 21 * 2 ^ n ∧ a (n + 4) + a (n + 1) = 21 * 2 ^ (n + 1) ∧
      a (n + 5) + a (n + 2) = 21 * 2 ^ (n + 2) := by
  induction n with
  | zero => exact ⟨by decide, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    refine ⟨h1, h2, ?_⟩
    have e1 : a (n + 6) = 3 * a (n + 5) - 3 * a (n + 4) + 2 * a (n + 3) := a_rec (n + 3)
    have e2 := a_rec n
    show a (n + 6) + a (n + 3) = 21 * 2 ^ (n + 3)
    linear_combination e1 + 3 * h2 - 3 * h1 + 2 * h0 + e2

/-- The periodic part of `a`. -/
def E (n : ℕ) : ℤ := 3 * a n - 7 * 2 ^ n

theorem E_neg (n : ℕ) : E (n + 3) = -E n := by
  have h := (a_add_aux n).1
  unfold E
  linear_combination 3 * h

theorem E_cases (n : ℕ) :
    (E n = -4 ∧ E (n + 1) = -5 ∧ E (n + 2) = -1) ∨ (E n = -5 ∧ E (n + 1) = -1 ∧ E (n + 2) = 4) ∨
    (E n = -1 ∧ E (n + 1) = 4 ∧ E (n + 2) = 5) ∨ (E n = 4 ∧ E (n + 1) = 5 ∧ E (n + 2) = 1) ∨
    (E n = 5 ∧ E (n + 1) = 1 ∧ E (n + 2) = -4) ∨ (E n = 1 ∧ E (n + 1) = -4 ∧ E (n + 2) = -5) := by
  induction n with
  | zero => exact Or.inl ⟨by decide, by decide, by decide⟩
  | succ n ih =>
    have h3 : E (n + 3) = -E n := E_neg n
    rcases ih with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨h0, h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, h2, h3.trans (by linarith)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3.trans (by linarith)⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3.trans (by linarith)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3.trans (by linarith)⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3.trans (by linarith)⟩))))
    · exact Or.inl ⟨h1, h2, h3.trans (by linarith)⟩

theorem tri (n : ℕ) :
    (-5 ≤ E n ∧ E n ≤ 5) ∧ (-5 ≤ E (n + 1) - E n ∧ E (n + 1) - E n ≤ 5) ∧
      (-5 ≤ E (n + 2) - 2 * E (n + 1) + E n ∧ E (n + 2) - 2 * E (n + 1) + E n ≤ 5) ∧
      E n ≠ E (n + 1) - E n ∧ E n ≠ E (n + 2) - 2 * E (n + 1) + E n ∧
      E (n + 1) - E n ≠ E (n + 2) - 2 * E (n + 1) + E n := by
  rcases E_cases n with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
    ⟨h0, h1, h2⟩ <;> omega

theorem fa (n : ℕ) : 3 * a n = 7 * 2 ^ n + E n := by
  unfold E
  ring

theorem f1 (n : ℕ) : 3 * d1 n = 7 * 2 ^ n + (E (n + 1) - E n) := by
  unfold d1 E
  ring

theorem f2 (n : ℕ) : 3 * d2 n = 7 * 2 ^ n + (E (n + 2) - 2 * E (n + 1) + E n) := by
  show 3 * (a (n + 2) - a (n + 1) - (a (n + 1) - a n)) = _
  unfold E
  ring

theorem key_lt (i j : ℕ) (e e' : ℤ) (hlt : i < j) (h : 7 * 2 ^ i + e = 7 * 2 ^ j + e')
    (h1 : e - e' ≤ 10) : i = 0 ∧ j = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = i + 1 + k := ⟨j - i - 1, by omega⟩
  have hx : (1 : ℤ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have hy : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  rw [pow_add, pow_add, pow_one] at h
  have hxy : 0 ≤ (2 : ℤ) ^ i * ((2 : ℤ) ^ k - 1) := mul_nonneg (by linarith) (by linarith)
  have hx1 : (2 : ℤ) ^ i ≤ 1 := by nlinarith
  have hy1 : (2 : ℤ) ^ k ≤ 1 := by nlinarith
  have hi : i = 0 := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · exact h0
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      have : (1 : ℤ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
      rw [pow_succ] at hx1
      linarith
  have hk : k = 0 := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exact h0
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have : (1 : ℤ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
      rw [pow_succ] at hy1
      linarith
  omega

theorem key (i j : ℕ) (e e' : ℤ) (h : 7 * 2 ^ i + e = 7 * 2 ^ j + e') (h1 : e - e' ≤ 10)
    (h2 : e' - e ≤ 10) : i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · exact Or.inr (Or.inl (key_lt i j e e' hlt h h1))
  · exact Or.inl heq
  · have := key_lt j i e' e hgt h.symm h2
    exact Or.inr (Or.inr ⟨this.2, this.1⟩)

end ThirdDiffProof

theorem OMA.solution : type_of% @OMA.S_oeis_a202349.main := by
  constructor
  · intro n
    have h := ThirdDiffProof.a_rec n
    show OMA.S_oeis_a202349.a (n + 3) - OMA.S_oeis_a202349.a (n + 2) -
        (OMA.S_oeis_a202349.a (n + 2) - OMA.S_oeis_a202349.a (n + 1)) -
        (OMA.S_oeis_a202349.a (n + 2) - OMA.S_oeis_a202349.a (n + 1) -
          (OMA.S_oeis_a202349.a (n + 1) - OMA.S_oeis_a202349.a n)) = OMA.S_oeis_a202349.a n
    linarith
  · intro i j
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, n1, n2, n3⟩ := ThirdDiffProof.tri i
    obtain ⟨⟨a1', a2'⟩, ⟨b1', b2'⟩, ⟨c1', c2'⟩, -, -, -⟩ := ThirdDiffProof.tri j
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have h3 : 7 * 2 ^ i + ThirdDiffProof.E i =
          7 * 2 ^ j + (ThirdDiffProof.E (j + 1) - ThirdDiffProof.E j) := by
        rw [← ThirdDiffProof.fa, ← ThirdDiffProof.f1, h]
      rcases ThirdDiffProof.key i j _ _ h3 (by linarith) (by linarith) with
        rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact n1 (by linarith)
      · revert h
        decide
      · revert h
        decide
    · intro h
      have h3 : 7 * 2 ^ i + ThirdDiffProof.E i =
          7 * 2 ^ j + (ThirdDiffProof.E (j + 2) - 2 * ThirdDiffProof.E (j + 1) +
            ThirdDiffProof.E j) := by
        rw [← ThirdDiffProof.fa, ← ThirdDiffProof.f2, h]
      rcases ThirdDiffProof.key i j _ _ h3 (by linarith) (by linarith) with
        rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact n2 (by linarith)
      · revert h
        decide
      · revert h
        decide
    · intro h
      have h3 : 7 * 2 ^ i + (ThirdDiffProof.E (i + 1) - ThirdDiffProof.E i) =
          7 * 2 ^ j + (ThirdDiffProof.E (j + 2) - 2 * ThirdDiffProof.E (j + 1) +
            ThirdDiffProof.E j) := by
        rw [← ThirdDiffProof.f1, ← ThirdDiffProof.f2, h]
      rcases ThirdDiffProof.key i j _ _ h3 (by linarith) (by linarith) with
        rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact n3 (by linarith)
      · revert h
        decide
      · revert h
        decide
