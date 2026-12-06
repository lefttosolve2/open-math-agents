import OMAStatements.S_arxiv_1909_06707
import Mathlib

-- Example 4.11 (i)-(iii) of arXiv:1909.06707. Each polynomial is written as a sum of products of
-- nonnegative terms, so a zero forces every term to vanish; the cases are then read off.

namespace OMA.Proof_arxiv_1909_06707

open OMA.S_arxiv_1909_06707

lemma sq_cases {y c : ℝ} (h : y ^ 2 = c ^ 2) : y = c ∨ y = -c := sq_eq_sq_iff_eq_or_eq_neg.mp h

lemma two_vec2 (x : Fin 2 → ℝ) : x = ![x 0, x 1] := by
  ext i; fin_cases i <;> rfl

lemma s2 : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma half_cases {y c : ℝ} (h : y ^ 2 = c ^ 2 / 2) : y = c * (1 / √2) ∨ y = -(c * (1 / √2)) := by
  apply sq_cases
  rw [mul_pow, s2]; linarith

lemma L1 {c y z : ℝ} (h : 1 / 2 * c ^ 4 + y ^ 4 + z ^ 4 - 2 * y * z * c ^ 2 = 0) :
    y * z = c ^ 2 / 2 ∧ y ^ 2 = z ^ 2 := by
  have h1 : 2 * (y * z - c ^ 2 / 2) ^ 2 + (y ^ 2 - z ^ 2) ^ 2 = 0 := by nlinarith [h]
  have a1 : (y * z - c ^ 2 / 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (y * z - c ^ 2 / 2), sq_nonneg (y ^ 2 - z ^ 2)]
  have a2 : (y ^ 2 - z ^ 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (y * z - c ^ 2 / 2), sq_nonneg (y ^ 2 - z ^ 2)]
  have := (pow_eq_zero_iff (two_ne_zero)).mp a1
  have := (pow_eq_zero_iff (two_ne_zero)).mp a2
  constructor <;> linarith

lemma L1' {c y z : ℝ} (hc : c ≠ 0) (h : 1 / 2 * c ^ 4 + y ^ 4 + z ^ 4 - 2 * y * z * c ^ 2 = 0) :
    (y = c * (1 / √2) ∧ z = c * (1 / √2)) ∨ (y = -(c * (1 / √2)) ∧ z = -(c * (1 / √2))) := by
  obtain ⟨h1, h2⟩ := L1 h
  have hc2 : 0 < c ^ 2 := by positivity
  rcases sq_cases h2 with h3 | h3
  · subst h3
    rcases half_cases (by nlinarith : y ^ 2 = c ^ 2 / 2) with h | h
    · exact Or.inl ⟨h, h⟩
    · exact Or.inr ⟨h, h⟩
  · subst h3
    nlinarith

lemma c0_1 {c y z : ℝ} (h : 1 / 2 * c ^ 4 + y ^ 4 + z ^ 4 - 2 * y * z * c ^ 2 = 0) (hc : c = 0) :
    y = 0 ∧ z = 0 := by
  subst hc
  have a := sq_nonneg (y ^ 2)
  have b := sq_nonneg (z ^ 2)
  constructor
  · apply (pow_eq_zero_iff (n := 4) (by norm_num)).mp; nlinarith
  · apply (pow_eq_zero_iff (n := 4) (by norm_num)).mp; nlinarith

lemma ne_zero_pt {p : Fin 3 → ℝ} (h : ∃ i, p i ≠ 0) {t : ℝ} (ht : t ≠ 0) : t • p ≠ 0 := by
  obtain ⟨i, hi⟩ := h
  intro h0
  have := congrFun h0 i
  simp at this
  tauto

lemma vec_ne {x : Fin 3 → ℝ} (h : x ≠ 0) : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
  by_contra hc
  simp only [not_or, not_not] at hc
  exact h (by ext i; fin_cases i <;> simp [hc.1, hc.2.1, hc.2.2])

lemma E (x : Fin 3 → ℝ) (h1 : x 1 ^ 2 = x 0 ^ 2) (h2 : x 2 ^ 2 = x 0 ^ 2) :
    ∃ p ∈ ({![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1]} : Set (Fin 3 → ℝ)),
      x = x 0 • p := by
  rcases sq_cases h1 with e1 | e1 <;> rcases sq_cases h2 with e2 | e2
  · exact ⟨![1, 1, 1], by simp, by ext i; fin_cases i <;> simp [e1, e2]⟩
  · exact ⟨![1, 1, -1], by simp, by ext i; fin_cases i <;> simp [e1, e2]⟩
  · exact ⟨![1, -1, 1], by simp, by ext i; fin_cases i <;> simp [e1, e2]⟩
  · exact ⟨![1, -1, -1], by simp, by ext i; fin_cases i <;> simp [e1, e2]⟩

theorem part1 :
    {x | f1 x = 0} = {![1 / √2, 1 / √2], ![-(1 / √2), -(1 / √2)]} ∧
      {x | x ≠ 0 ∧ g1 x = 0} =
        cone {![1, 1 / √2, 1 / √2], ![1, -(1 / √2), -(1 / √2)]} := by
  have e : ((√2)⁻¹) ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have e4 : ((√2)⁻¹) ^ 4 = 1 / 4 := by rw [show ((√2)⁻¹) ^ 4 = (((√2)⁻¹) ^ 2) ^ 2 by ring, e]; norm_num
  constructor
  · ext x
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, f1]
    constructor
    · intro h
      have := L1' (c := 1) one_ne_zero (y := x 0) (z := x 1) (by linarith)
      rw [two_vec2 x]
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [h1, h2]; simp
      · right; rw [h1, h2]; simp
    · rintro (h | h) <;> subst h <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_div] <;> generalize (√2)⁻¹ = k at e4 e ⊢ <;> linear_combination 2 * e4 - 2 * e
  · ext x
    simp only [Set.mem_setOf_eq, cone, Set.mem_insert_iff, Set.mem_singleton_iff, g1]
    constructor
    · rintro ⟨hx, h⟩
      have hc : x 0 ≠ 0 := by
        intro hc
        have := c0_1 (c := x 0) (y := x 1) (z := x 2) (by linarith) hc
        exact hx (by ext i; fin_cases i <;> simp [hc, this.1, this.2])
      rcases L1' hc (y := x 1) (z := x 2) (by linarith) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨x 0, hc, _, Or.inl rfl, ?_⟩
        ext i; fin_cases i <;> simp [h1, h2]
      · refine ⟨x 0, hc, _, Or.inr rfl, ?_⟩
        ext i; fin_cases i <;> simp [h1, h2]
    · rintro ⟨t, ht, p, hp, rfl⟩
      rcases hp with rfl | rfl
      · refine ⟨ne_zero_pt ⟨0, by simp⟩ ht, ?_⟩
        simp; generalize (√2)⁻¹ = k at e4 e ⊢; linear_combination (2 * t ^ 4) * e4 - (2 * t ^ 4) * e
      · refine ⟨ne_zero_pt ⟨0, by simp⟩ ht, ?_⟩
        simp; generalize (√2)⁻¹ = k at e4 e ⊢; linear_combination (2 * t ^ 4) * e4 - (2 * t ^ 4) * e

lemma L2 {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    (h : a * (b - c) ^ 2 / 2 + (a - c) ^ 2 * (a + 2 * c) / 6 = 0) :
    (a = 0 ∧ c = 0) ∨ (a = c ∧ b = c ∧ 0 < c) := by
  have t1 : 0 ≤ a * (b - c) ^ 2 / 2 := by positivity
  have t2 : 0 ≤ (a - c) ^ 2 * (a + 2 * c) / 6 := by positivity
  have h1 : a * (b - c) ^ 2 = 0 := by linarith
  have h2 : (a - c) ^ 2 * (a + 2 * c) = 0 := by linarith
  rcases eq_or_lt_of_le ha with h0 | h0
  · subst h0
    left
    refine ⟨rfl, ?_⟩
    have : c ^ 3 = 0 := by nlinarith
    exact (pow_eq_zero_iff (by norm_num)).mp this
  · right
    have hb : b = c := by
      have : (b - c) ^ 2 = 0 := by
        rcases mul_eq_zero.mp h1 with h | h
        · linarith
        · exact h
      have := (pow_eq_zero_iff two_ne_zero).mp this
      linarith
    have hac : a = c := by
      rcases mul_eq_zero.mp h2 with h | h
      · have := (pow_eq_zero_iff two_ne_zero).mp h
        linarith
      · linarith
    exact ⟨hac, hb, by linarith⟩

theorem part2 :
    {x | f2 x = 0} = {![1, 1], ![1, -1], ![-1, 1], ![-1, -1]} ∧
      {x | x ≠ 0 ∧ g2 x = 0} =
        cone {![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1], ![0, 0, 1]} := by
  constructor
  · ext x
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, f2]
    constructor
    · intro h
      have := L2 (c := 1) (a := x 0 ^ 2) (b := x 1 ^ 2) zero_le_one (sq_nonneg _) (by nlinarith [h])
      have h1 : x 0 ^ 2 = 1 ^ 2 := by
        rcases this with ⟨_, h⟩ | ⟨h, _⟩
        · norm_num at h
        · linarith
      have h2 : x 1 ^ 2 = 1 ^ 2 := by
        rcases this with ⟨_, h⟩ | ⟨_, h, _⟩
        · norm_num at h
        · linarith
      rw [two_vec2 x]
      rcases sq_cases h1 with e1 | e1 <;> rcases sq_cases h2 with e2 | e2 <;> rw [e1, e2] <;> simp
    · rintro (h | h | h | h) <;> subst h <;> simp <;> norm_num
  · ext x
    simp only [Set.mem_setOf_eq, cone, Set.mem_insert_iff, Set.mem_singleton_iff, g2]
    constructor
    · rintro ⟨hx, h⟩
      have := L2 (c := x 0 ^ 2) (a := x 1 ^ 2) (b := x 2 ^ 2) (sq_nonneg _) (sq_nonneg _)
        (by nlinarith [h])
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · have a1 : x 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp h1
        have a0 : x 0 = 0 := (pow_eq_zero_iff two_ne_zero).mp h2
        have a2 : x 2 ≠ 0 := by
          rcases vec_ne hx with h | h | h
          · exact absurd a0 h
          · exact absurd a1 h
          · exact h
        refine ⟨x 2, a2, ![0, 0, 1], by simp, ?_⟩
        ext i; fin_cases i <;> simp [a0, a1]
      · have hc : x 0 ≠ 0 := by
          intro h0; rw [h0] at h3; norm_num at h3
        obtain ⟨p, hp, hxp⟩ := E x h1 h2
        exact ⟨x 0, hc, p, by simp at hp ⊢; tauto, hxp⟩
    · rintro ⟨t, ht, p, hp, rfl⟩
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact ⟨ne_zero_pt ⟨0, by simp⟩ ht, by simp; ring⟩
      · exact ⟨ne_zero_pt ⟨0, by simp⟩ ht, by simp; ring⟩
      · exact ⟨ne_zero_pt ⟨0, by simp⟩ ht, by simp; ring⟩
      · exact ⟨ne_zero_pt ⟨0, by simp⟩ ht, by simp; ring⟩
      · exact ⟨ne_zero_pt ⟨2, by simp⟩ ht, by simp⟩

lemma L3u {c u v : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : c ^ 3 + u ^ 4 * v ^ 2 + u ^ 2 * v ^ 4 - 3 * u ^ 2 * v ^ 2 * c = 0) :
    (u * v = 0 ∧ c = 0) ∨ (u = v ∧ c = u * v ∧ 0 < u * v) := by
  have key : (c - u * v) ^ 2 * (c + 2 * (u * v)) + (u * v) ^ 2 * (u - v) ^ 2 = 0 := by
    rw [← h]; ring
  have p : 0 ≤ u * v := mul_nonneg hu hv
  have t1 : 0 ≤ (c - u * v) ^ 2 * (c + 2 * (u * v)) := by positivity
  have t2 : 0 ≤ (u * v) ^ 2 * (u - v) ^ 2 := by positivity
  have h1 : (c - u * v) ^ 2 * (c + 2 * (u * v)) = 0 := by linarith
  have h2 : (u * v) ^ 2 * (u - v) ^ 2 = 0 := by linarith
  rcases eq_or_lt_of_le p with h0 | h0
  · left
    refine ⟨h0.symm, ?_⟩
    rw [← h0] at h1
    have : c ^ 3 = 0 := by nlinarith
    exact (pow_eq_zero_iff (by norm_num)).mp this
  · right
    have h3 : u = v := by
      rcases mul_eq_zero.mp h2 with h | h
      · have : 0 < (u * v) ^ 2 := by positivity
        linarith
      · have := (pow_eq_zero_iff two_ne_zero).mp h
        linarith
    refine ⟨h3, ?_, h0⟩
    rcases mul_eq_zero.mp h1 with h | h
    · have := (pow_eq_zero_iff two_ne_zero).mp h
      linarith
    · linarith

lemma L3 {c y z : ℝ} (hc : 0 ≤ c)
    (h : c ^ 3 + y ^ 4 * z ^ 2 + y ^ 2 * z ^ 4 - 3 * y ^ 2 * z ^ 2 * c = 0) :
    (y * z = 0 ∧ c = 0) ∨ (y ^ 2 = z ^ 2 ∧ c = y ^ 2 ∧ 0 < y ^ 2) := by
  have hy : |y| ^ 2 = y ^ 2 := sq_abs y
  have hz : |z| ^ 2 = z ^ 2 := sq_abs z
  have h' : c ^ 3 + |y| ^ 4 * |z| ^ 2 + |y| ^ 2 * |z| ^ 4 - 3 * |y| ^ 2 * |z| ^ 2 * c = 0 := by
    rw [show |y| ^ 4 = (|y| ^ 2) ^ 2 by ring, show |z| ^ 4 = (|z| ^ 2) ^ 2 by ring, hy, hz]
    rw [← h]; ring
  rcases L3u hc (abs_nonneg y) (abs_nonneg z) h' with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · left
    refine ⟨?_, h2⟩
    rw [← abs_mul] at h1
    exact abs_eq_zero.mp h1
  · right
    have e : y ^ 2 = z ^ 2 := by rw [← hy, ← hz, h1]
    refine ⟨e, ?_, ?_⟩
    · rw [h2, ← h1, ← sq, hy]
    · rw [← h1, ← sq, hy] at h3
      exact h3

theorem part3 :
    {x | f3 x = 0} = {![1, 1], ![1, -1], ![-1, 1], ![-1, -1]} ∧
      {x | x ≠ 0 ∧ g3 x = 0} =
        cone {![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1], ![0, 1, 0], ![0, 0, 1]} := by
  constructor
  · ext x
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, f3]
    constructor
    · intro h
      have := L3 (c := 1) (y := x 0) (z := x 1) zero_le_one (by linarith)
      have h1 : x 0 ^ 2 = 1 ^ 2 := by
        rcases this with ⟨_, h⟩ | ⟨_, h, _⟩
        · norm_num at h
        · linarith
      have h2 : x 1 ^ 2 = 1 ^ 2 := by
        rcases this with ⟨_, h⟩ | ⟨h, h', _⟩
        · norm_num at h
        · linarith
      rw [two_vec2 x]
      rcases sq_cases h1 with e1 | e1 <;> rcases sq_cases h2 with e2 | e2 <;> rw [e1, e2] <;> simp
    · rintro (h | h | h | h) <;> subst h <;> simp <;> norm_num
  · ext x
    simp only [Set.mem_setOf_eq, cone, Set.mem_insert_iff, Set.mem_singleton_iff, g3]
    constructor
    · rintro ⟨hx, h⟩
      have := L3 (c := x 0 ^ 2) (y := x 1) (z := x 2) (sq_nonneg _) (by nlinarith [h])
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · have a0 : x 0 = 0 := (pow_eq_zero_iff two_ne_zero).mp h2
        rcases mul_eq_zero.mp h1 with a1 | a2
        · have a2 : x 2 ≠ 0 := by
            rcases vec_ne hx with h | h | h
            · exact absurd a0 h
            · exact absurd a1 h
            · exact h
          refine ⟨x 2, a2, ![0, 0, 1], by simp, ?_⟩
          ext i; fin_cases i <;> simp [a0, a1]
        · have a1 : x 1 ≠ 0 := by
            rcases vec_ne hx with h | h | h
            · exact absurd a0 h
            · exact h
            · exact absurd a2 h
          refine ⟨x 1, a1, ![0, 1, 0], by simp, ?_⟩
          ext i; fin_cases i <;> simp [a0, a2]
      · have hc : x 0 ≠ 0 := by
          intro h0; rw [h0] at h2; rw [← h2] at h3; norm_num at h3
        have h1' : x 1 ^ 2 = x 0 ^ 2 := h2.symm
        have h2' : x 2 ^ 2 = x 0 ^ 2 := by rw [← h1, h2]
        obtain ⟨p, hp, hxp⟩ := E x h1' h2'
        exact ⟨x 0, hc, p, by simp at hp ⊢; tauto, hxp⟩
    · rintro ⟨t, ht, p, hp, rfl⟩
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨ne_zero_pt ⟨0, by simp⟩ ht, by simp; ring⟩
      · exact ⟨ne_zero_pt ⟨0, by simp⟩ ht, by simp; ring⟩
      · exact ⟨ne_zero_pt ⟨0, by simp⟩ ht, by simp; ring⟩
      · exact ⟨ne_zero_pt ⟨0, by simp⟩ ht, by simp; ring⟩
      · exact ⟨ne_zero_pt ⟨1, by simp⟩ ht, by simp⟩
      · exact ⟨ne_zero_pt ⟨2, by simp⟩ ht, by simp⟩

end OMA.Proof_arxiv_1909_06707

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_06707.main :=
  ⟨OMA.Proof_arxiv_1909_06707.part1, OMA.Proof_arxiv_1909_06707.part2, OMA.Proof_arxiv_1909_06707.part3⟩

