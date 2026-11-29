import OMAStatements.S_mo_132182
import Mathlib

namespace OMA.S_mo_132182

theorem flipLem (e f g : ℝ) (he : |e| ≤ 1 / 2) (hf : |f| ≤ |e|) (hg : |g| ≤ |e|)
    (s : ℝ) (hs : s = 1 ∨ s = -1) (hse : 0 ≤ s * e) : (e - s) ^ 2 + f ^ 2 + g ^ 2 ≤ 1 := by
  have hse' : s * e = |e| := by
    rcases hs with rfl | rfl
    · simp at hse ⊢; exact (abs_of_nonneg hse).symm
    · simp at hse ⊢; rw [abs_of_nonpos hse]
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h1 : f ^ 2 ≤ e ^ 2 := sq_le_sq.mpr hf
  have h2 : g ^ 2 ≤ e ^ 2 := sq_le_sq.mpr hg
  have h3 : (e - s) ^ 2 = e ^ 2 - 2 * |e| + 1 := by
    have : (e - s) ^ 2 = e ^ 2 - 2 * (s * e) + s ^ 2 := by ring
    rw [this, hse', hs2]
  have h4 : e ^ 2 = |e| ^ 2 := (sq_abs e).symm
  nlinarith [abs_nonneg e]

theorem sdLem (x y z : ℝ) (a b c : ℤ) (h : Even (a + b + c)) :
    ∃ i j k : ℤ, sqDist x y z i j k = (x - a) ^ 2 + (y - b) ^ 2 + (z - c) ^ 2 := by
  obtain ⟨t, ht⟩ := h
  refine ⟨-t, a - t, -c, ?_⟩
  unfold sqDist
  have e1 : (-(-t) + (a - t) : ℤ) = a := by ring
  have e2 : (-(-t) - (a - t) + -c : ℤ) = b := by omega
  have e3 : (-(-c) : ℤ) = c := by ring
  have e4 : (-(-c : ℤ)) = c := by ring
  simp only [e1, e3]
  have e2' : (-(-t) - (a - t) + -c : ℤ) = b := e2
  rw [e2']

theorem lowerLem (p q s : ℤ) (h : Odd (p + q + s)) : 1 ≤ p ^ 2 + q ^ 2 + s ^ 2 := by
  by_cases hp : p = 0
  · by_cases hq : q = 0
    · have : s ≠ 0 := by
        rintro rfl
        subst hp; subst hq
        simp at h
      have : 0 < s ^ 2 := by positivity
      nlinarith [sq_nonneg p, sq_nonneg q]
    · have : 0 < q ^ 2 := by positivity
      nlinarith [sq_nonneg p, sq_nonneg s]
  · have : 0 < p ^ 2 := by positivity
    nlinarith [sq_nonneg q, sq_nonneg s]

end OMA.S_mo_132182

theorem OMA.solution : type_of% @OMA.S_mo_132182.main := by
  open OMA.S_mo_132182 in
  constructor
  · refine ⟨by norm_num, fun x y z => ?_⟩
    have hx := abs_sub_round x
    have hy := abs_sub_round y
    have hz := abs_sub_round z
    set a := round x
    set b := round y
    set c := round z
    rcases Int.even_or_odd (a + b + c) with he | ho
    · obtain ⟨i, j, k, hk⟩ := sdLem x y z a b c he
      refine ⟨i, j, k, ?_⟩
      rw [hk]
      have h1 : (x - a) ^ 2 ≤ 1 / 4 := by
        have := abs_le.mp hx; nlinarith
      have h2 : (y - b) ^ 2 ≤ 1 / 4 := by
        have := abs_le.mp hy; nlinarith
      have h3 : (z - c) ^ 2 ≤ 1 / 4 := by
        have := abs_le.mp hz; nlinarith
      nlinarith
    · rcases le_total |y - b| |x - a| with h1 | h1
      · rcases le_total |z - c| |x - a| with h2 | h2
        · -- flip a
          by_cases hs : 0 ≤ x - a
          · obtain ⟨i, j, k, hk⟩ := sdLem x y z (a + 1) b c (by rcases ho with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩)
            refine ⟨i, j, k, ?_⟩
            rw [hk]
            have := flipLem (x - a) (y - b) (z - c) hx h1 h2 1 (Or.inl rfl) (by simpa using hs)
            push_cast
            nlinarith
          · obtain ⟨i, j, k, hk⟩ := sdLem x y z (a - 1) b c (by rcases ho with ⟨m, hm⟩; exact ⟨m, by omega⟩)
            refine ⟨i, j, k, ?_⟩
            rw [hk]
            have := flipLem (x - a) (y - b) (z - c) hx h1 h2 (-1) (Or.inr rfl) (by linarith [not_le.mp hs])
            push_cast
            nlinarith
        · -- |x-a| ≤ |z-c|, |y-b| ≤ |x-a| ≤ |z-c| : flip c
          by_cases hs : 0 ≤ z - c
          · obtain ⟨i, j, k, hk⟩ := sdLem x y z a b (c + 1) (by rcases ho with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩)
            refine ⟨i, j, k, ?_⟩
            rw [hk]
            have := flipLem (z - c) (x - a) (y - b) hz h2 (h1.trans h2) 1 (Or.inl rfl) (by simpa using hs)
            push_cast
            nlinarith
          · obtain ⟨i, j, k, hk⟩ := sdLem x y z a b (c - 1) (by rcases ho with ⟨m, hm⟩; exact ⟨m, by omega⟩)
            refine ⟨i, j, k, ?_⟩
            rw [hk]
            have := flipLem (z - c) (x - a) (y - b) hz h2 (h1.trans h2) (-1) (Or.inr rfl) (by linarith [not_le.mp hs])
            push_cast
            nlinarith
      · -- |x-a| ≤ |y-b|
        rcases le_total |z - c| |y - b| with h2 | h2
        · by_cases hs : 0 ≤ y - b
          · obtain ⟨i, j, k, hk⟩ := sdLem x y z a (b + 1) c (by rcases ho with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩)
            refine ⟨i, j, k, ?_⟩
            rw [hk]
            have := flipLem (y - b) (x - a) (z - c) hy h1 h2 1 (Or.inl rfl) (by simpa using hs)
            push_cast
            nlinarith
          · obtain ⟨i, j, k, hk⟩ := sdLem x y z a (b - 1) c (by rcases ho with ⟨m, hm⟩; exact ⟨m, by omega⟩)
            refine ⟨i, j, k, ?_⟩
            rw [hk]
            have := flipLem (y - b) (x - a) (z - c) hy h1 h2 (-1) (Or.inr rfl) (by linarith [not_le.mp hs])
            push_cast
            nlinarith
        · by_cases hs : 0 ≤ z - c
          · obtain ⟨i, j, k, hk⟩ := sdLem x y z a b (c + 1) (by rcases ho with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩)
            refine ⟨i, j, k, ?_⟩
            rw [hk]
            have := flipLem (z - c) (x - a) (y - b) hz (h1.trans h2) h2 1 (Or.inl rfl) (by simpa using hs)
            push_cast
            nlinarith
          · obtain ⟨i, j, k, hk⟩ := sdLem x y z a b (c - 1) (by rcases ho with ⟨m, hm⟩; exact ⟨m, by omega⟩)
            refine ⟨i, j, k, ?_⟩
            rw [hk]
            have := flipLem (z - c) (x - a) (y - b) hz (h1.trans h2) h2 (-1) (Or.inr rfl) (by linarith [not_le.mp hs])
            push_cast
            nlinarith
  · rintro r ⟨hr0, hr⟩
    obtain ⟨i, j, k, hk⟩ := hr 1 0 0
    unfold OMA.S_mo_132182.sqDist at hk
    have hodd : Odd ((1 - (-i + j)) + (0 - (-i - j + k)) + (0 - (-k)) : ℤ) :=
      ⟨i, by ring⟩
    have := OMA.S_mo_132182.lowerLem _ _ _ hodd
    have h2 : (1 : ℝ) ≤ ((1 - (-i + j) : ℤ) : ℝ) ^ 2 + ((0 - (-i - j + k) : ℤ) : ℝ) ^ 2 + ((0 - (-k) : ℤ) : ℝ) ^ 2 := by
      exact_mod_cast this
    push_cast at h2 hk
    nlinarith
