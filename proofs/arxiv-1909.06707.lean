import OMAStatements.S_arxiv_1909_06707
import Mathlib

/-!
Each polynomial is a sum of nonnegative terms (sum of squares, or squares times positive
factors after replacing coordinates by their absolute values), so a zero forces each term to
vanish, which pins down the coordinates. For the homogenizations the case `x 0 = 0` is
handled separately, and otherwise the point is `x 0` times one of the listed points.
-/

open OMA.S_arxiv_1909_06707 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1909_06707.main := by
  have k2 : ∀ (x : Fin 2 → ℝ) (a b : ℝ), x = ![a, b] ↔ x 0 = a ∧ x 1 = b := by
    intro x a b
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩
      ext i
      fin_cases i
      · exact h0
      · exact h1
  have k3 : ∀ (x : Fin 3 → ℝ) (t a b c : ℝ),
      x = t • ![a, b, c] ↔ x 0 = t * a ∧ x 1 = t * b ∧ x 2 = t * c := by
    intro x t a b c
    constructor
    · rintro rfl
      exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨h0, h1, h2⟩
      ext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
  have z3 : ∀ x : Fin 3 → ℝ, x 0 = 0 → x 1 = 0 → x 2 = 0 → x = 0 := by
    intro x h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have mk : ∀ (x : Fin 3 → ℝ) (P : Set (Fin 3 → ℝ)) (t a b c : ℝ), t ≠ 0 → ![a, b, c] ∈ P →
      x 0 = t * a → x 1 = t * b → x 2 = t * c → x ∈ cone P := by
    intro x P t a b c ht hP h0 h1 h2
    exact ⟨t, ht, _, hP, (k3 x t a b c).mpr ⟨h0, h1, h2⟩⟩
  have co : ∀ (t a b c : ℝ), (t • ![a, b, c]) 0 = t * a ∧ (t • ![a, b, c]) 1 = t * b ∧
      (t • ![a, b, c]) 2 = t * c := fun t a b c => (k3 _ t a b c).mp rfl
  have nz : ∀ (t a b c : ℝ), t ≠ 0 → (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) → t • ![a, b, c] ≠ 0 := by
    intro t a b c ht h e
    have e0 : t * a = 0 := congrFun e 0
    have e1 : t * b = 0 := congrFun e 1
    have e2 : t * c = 0 := congrFun e 2
    rcases h with h | h | h
    · exact h ((mul_eq_zero.mp e0).resolve_left ht)
    · exact h ((mul_eq_zero.mp e1).resolve_left ht)
    · exact h ((mul_eq_zero.mp e2).resolve_left ht)
  have hu : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- f1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, k2]
    rw [f1]
    constructor
    · intro h
      have key : (x 0 ^ 2 - x 1 ^ 2) ^ 2 + 2 * (x 0 * x 1 - 1 / 2) ^ 2 = 0 := by
        linear_combination h
      have e1 : (x 0 ^ 2 - x 1 ^ 2) ^ 2 = 0 := by
        linarith [sq_nonneg (x 0 ^ 2 - x 1 ^ 2), sq_nonneg (x 0 * x 1 - 1 / 2)]
      have e2 : (x 0 * x 1 - 1 / 2) ^ 2 = 0 := by
        linarith [sq_nonneg (x 0 ^ 2 - x 1 ^ 2), sq_nonneg (x 0 * x 1 - 1 / 2)]
      have hab : x 0 ^ 2 - x 1 ^ 2 = 0 := (pow_eq_zero_iff two_ne_zero).mp e1
      have hp : x 0 * x 1 - 1 / 2 = 0 := (pow_eq_zero_iff two_ne_zero).mp e2
      have h4 : (x 0 ^ 2 - 1 / 2) * (x 0 ^ 2 + 1 / 2) = 0 := by
        linear_combination x 0 ^ 2 * hab + (x 0 * x 1 + 1 / 2) * hp
      have ha2 : x 0 ^ 2 = 1 / 2 := by
        rcases mul_eq_zero.mp h4 with h | h
        · linarith
        · linarith [sq_nonneg (x 0)]
      have hb : x 1 = x 0 := by
        have h5 : (x 0 - x 1) ^ 2 = 0 := by linear_combination 2 * ha2 - hab - 2 * hp
        have := (pow_eq_zero_iff two_ne_zero).mp h5
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ha2.trans hu.symm) with h0 | h0
      · exact Or.inl ⟨h0, hb.trans h0⟩
      · exact Or.inr ⟨h0, hb.trans h0⟩
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> rw [h0, h1] <;>
        linear_combination (2 * (1 / √2) ^ 2 - 1) * hu
  · -- g1
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, h⟩
      rw [g1] at h
      have key : (x 1 ^ 2 - x 2 ^ 2) ^ 2 + 2 * (x 1 * x 2 - x 0 ^ 2 / 2) ^ 2 = 0 := by
        linear_combination h
      have e1 : (x 1 ^ 2 - x 2 ^ 2) ^ 2 = 0 := by
        linarith [sq_nonneg (x 1 ^ 2 - x 2 ^ 2), sq_nonneg (x 1 * x 2 - x 0 ^ 2 / 2)]
      have e2 : (x 1 * x 2 - x 0 ^ 2 / 2) ^ 2 = 0 := by
        linarith [sq_nonneg (x 1 ^ 2 - x 2 ^ 2), sq_nonneg (x 1 * x 2 - x 0 ^ 2 / 2)]
      have hbc : x 1 ^ 2 - x 2 ^ 2 = 0 := (pow_eq_zero_iff two_ne_zero).mp e1
      have hp : x 1 * x 2 - x 0 ^ 2 / 2 = 0 := (pow_eq_zero_iff two_ne_zero).mp e2
      have ha : x 0 ≠ 0 := by
        intro ha
        apply hx
        rw [ha] at hp
        have hb : x 1 = 0 := by
          have h6 : x 1 ^ 4 = 0 := by linear_combination x 1 ^ 2 * hbc + x 1 * x 2 * hp
          exact (pow_eq_zero_iff (by norm_num)).mp h6
        have hc : x 2 = 0 := by
          have h6 : x 2 ^ 4 = 0 := by linear_combination -(x 2 ^ 2) * hbc + x 1 * x 2 * hp
          exact (pow_eq_zero_iff (by norm_num)).mp h6
        exact z3 x ha hb hc
      have ha0 : 0 < x 0 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 ha))
      have hb2 : x 1 ^ 2 = x 0 ^ 2 / 2 := by
        have h4 : (x 1 ^ 2 - x 0 ^ 2 / 2) * (x 1 ^ 2 + x 0 ^ 2 / 2) = 0 := by
          linear_combination x 1 ^ 2 * hbc + (x 1 * x 2 + x 0 ^ 2 / 2) * hp
        rcases mul_eq_zero.mp h4 with h | h
        · linarith
        · linarith [sq_nonneg (x 1)]
      have hcb : x 2 = x 1 := by
        have h5 : (x 1 - x 2) ^ 2 = 0 := by linear_combination 2 * hb2 - hbc - 2 * hp
        have := (pow_eq_zero_iff two_ne_zero).mp h5
        linarith
      have hsq : x 1 ^ 2 = (x 0 * (1 / √2)) ^ 2 := by
        rw [mul_pow, hu]
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h1
      · exact mk x _ (x 0) 1 (1 / √2) (1 / √2) ha (by simp) (by ring) h1 (hcb.trans h1)
      · exact mk x _ (x 0) 1 (-(1 / √2)) (-(1 / √2)) ha (by simp) (by ring)
          (by rw [h1]; ring) (by rw [hcb, h1]; ring)
    · rintro ⟨t, ht, p, hp, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · refine ⟨nz _ _ _ _ ht (by norm_num), ?_⟩
        obtain ⟨c0, c1, c2⟩ := co t 1 (1 / √2) (1 / √2)
        rw [g1, c0, c1, c2]
        linear_combination (2 * t ^ 4 * ((1 / √2) ^ 2 - 1 / 2)) * hu
      · refine ⟨nz _ _ _ _ ht (by norm_num), ?_⟩
        obtain ⟨c0, c1, c2⟩ := co t 1 (-(1 / √2)) (-(1 / √2))
        rw [g1, c0, c1, c2]
        linear_combination (2 * t ^ 4 * ((1 / √2) ^ 2 - 1 / 2)) * hu
  · -- f2
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, k2]
    rw [f2]
    constructor
    · intro h
      have key : (x 0 ^ 2 - 1) ^ 2 * x 0 ^ 2 + 2 * (x 0 ^ 2 - 1) ^ 2
          + 3 * (x 0 ^ 2 * (x 1 ^ 2 - 1) ^ 2) = 0 := by
        linear_combination 6 * h
      have e1 : (x 0 ^ 2 - 1) ^ 2 = 0 := by
        linarith [mul_nonneg (sq_nonneg (x 0 ^ 2 - 1)) (sq_nonneg (x 0)),
          mul_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1 ^ 2 - 1)), sq_nonneg (x 0 ^ 2 - 1)]
      have hs1 : x 0 ^ 2 = 1 := by
        have := (pow_eq_zero_iff two_ne_zero).mp e1
        linarith
      have e2 : x 0 ^ 2 * (x 1 ^ 2 - 1) ^ 2 = 0 := by
        linarith [mul_nonneg (sq_nonneg (x 0 ^ 2 - 1)) (sq_nonneg (x 0)),
          mul_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1 ^ 2 - 1)), sq_nonneg (x 0 ^ 2 - 1)]
      rw [hs1, one_mul] at e2
      have hr1 : x 1 ^ 2 = 1 := by
        have := (pow_eq_zero_iff two_ne_zero).mp e2
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs1.trans (one_pow 2).symm) with h0 | h0 <;>
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hr1.trans (one_pow 2).symm) with h1 | h1 <;>
        norm_num [h0, h1]
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩) <;> rw [h0, h1] <;> norm_num
  · -- g2
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, h⟩
      rw [g2] at h
      have hq : (0 : ℝ) ≤ x 1 ^ 2 + 2 * x 0 ^ 2 := by positivity
      have key : (x 1 ^ 2 - x 0 ^ 2) ^ 2 * (x 1 ^ 2 + 2 * x 0 ^ 2)
          + 3 * (x 1 ^ 2 * (x 2 ^ 2 - x 0 ^ 2) ^ 2) = 0 := by
        linear_combination 6 * h
      have e1 : (x 1 ^ 2 - x 0 ^ 2) ^ 2 * (x 1 ^ 2 + 2 * x 0 ^ 2) = 0 := by
        linarith [mul_nonneg (sq_nonneg (x 1 ^ 2 - x 0 ^ 2)) hq,
          mul_nonneg (sq_nonneg (x 1)) (sq_nonneg (x 2 ^ 2 - x 0 ^ 2))]
      have e2 : x 1 ^ 2 * (x 2 ^ 2 - x 0 ^ 2) ^ 2 = 0 := by
        linarith [mul_nonneg (sq_nonneg (x 1 ^ 2 - x 0 ^ 2)) hq,
          mul_nonneg (sq_nonneg (x 1)) (sq_nonneg (x 2 ^ 2 - x 0 ^ 2))]
      by_cases ha : x 0 = 0
      · have hb : x 1 = 0 := by
          rw [ha] at e1
          have h6 : x 1 ^ 6 = 0 := by linear_combination e1
          exact (pow_eq_zero_iff (by norm_num)).mp h6
        have hc : x 2 ≠ 0 := fun hc => hx (z3 x ha hb hc)
        exact mk x _ (x 2) 0 0 1 hc (by simp) (by rw [ha]; ring) (by rw [hb]; ring) (by ring)
      · have ha0 : 0 < x 0 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 ha))
        have hpos : 0 < x 1 ^ 2 + 2 * x 0 ^ 2 := by linarith [sq_nonneg (x 1)]
        have hb2 : x 1 ^ 2 = x 0 ^ 2 := by
          have h7 := (mul_eq_zero.mp e1).resolve_right hpos.ne'
          have := (pow_eq_zero_iff two_ne_zero).mp h7
          linarith
        have hb0 : x 1 ≠ 0 := by
          intro hb
          rw [hb] at hb2
          linarith
        have hc2 : x 2 ^ 2 = x 0 ^ 2 := by
          have h7 := (mul_eq_zero.mp e2).resolve_left (pow_ne_zero 2 hb0)
          have := (pow_eq_zero_iff two_ne_zero).mp h7
          linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb2 with h1 | h1 <;>
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc2 with h2 | h2
        · exact mk x _ (x 0) 1 1 1 ha (by simp) (by ring) (by rw [h1]; ring) (by rw [h2]; ring)
        · exact mk x _ (x 0) 1 1 (-1) ha (by simp) (by ring) (by rw [h1]; ring)
            (by rw [h2]; ring)
        · exact mk x _ (x 0) 1 (-1) 1 ha (by simp) (by ring) (by rw [h1]; ring)
            (by rw [h2]; ring)
        · exact mk x _ (x 0) 1 (-1) (-1) ha (by simp) (by ring) (by rw [h1]; ring)
            (by rw [h2]; ring)
    · rintro ⟨t, ht, p, hp, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        refine ⟨nz _ _ _ _ ht (by norm_num), ?_⟩ <;>
        rw [g2, (co _ _ _ _).1, (co _ _ _ _).2.1, (co _ _ _ _).2.2] <;> ring
  · -- f3
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, k2]
    rw [f3]
    constructor
    · intro h
      have h' : 1 + (x 0 ^ 2) ^ 2 * x 1 ^ 2 + x 0 ^ 2 * (x 1 ^ 2) ^ 2
          - 3 * x 0 ^ 2 * x 1 ^ 2 = 0 := by linear_combination h
      rw [← sq_abs (x 0), ← sq_abs (x 1)] at h'
      have hP := abs_nonneg (x 0)
      have hQ := abs_nonneg (x 1)
      have hPQ : 0 ≤ |x 0| * |x 1| := mul_nonneg hP hQ
      have hl : (0 : ℝ) < 2 * (|x 0| * |x 1|) + 1 := by linarith
      have key : (|x 0| * |x 1|) ^ 2 * (|x 0| - |x 1|) ^ 2
          + (|x 0| * |x 1| - 1) ^ 2 * (2 * (|x 0| * |x 1|) + 1) = 0 := by
        linear_combination h'
      have e1 : (|x 0| * |x 1| - 1) ^ 2 * (2 * (|x 0| * |x 1|) + 1) = 0 := by
        linarith [mul_nonneg (sq_nonneg (|x 0| * |x 1|)) (sq_nonneg (|x 0| - |x 1|)),
          mul_nonneg (sq_nonneg (|x 0| * |x 1| - 1)) hl.le]
      have e2 : (|x 0| * |x 1|) ^ 2 * (|x 0| - |x 1|) ^ 2 = 0 := by
        linarith [mul_nonneg (sq_nonneg (|x 0| * |x 1|)) (sq_nonneg (|x 0| - |x 1|)),
          mul_nonneg (sq_nonneg (|x 0| * |x 1| - 1)) hl.le]
      have hpq : |x 0| * |x 1| = 1 := by
        have h7 := (mul_eq_zero.mp e1).resolve_right hl.ne'
        have := (pow_eq_zero_iff two_ne_zero).mp h7
        linarith
      rw [hpq, one_pow, one_mul] at e2
      have hpq' : |x 0| = |x 1| := by
        have := (pow_eq_zero_iff two_ne_zero).mp e2
        linarith
      have hP1 : |x 0| = 1 := by
        rw [← hpq'] at hpq
        have h8 : (|x 0| - 1) * (|x 0| + 1) = 0 := by linear_combination hpq
        rcases mul_eq_zero.mp h8 with h9 | h9
        · linarith
        · linarith
      have hQ1 : |x 1| = 1 := hpq'.symm.trans hP1
      rcases (abs_eq zero_le_one).mp hP1 with h0 | h0 <;>
        rcases (abs_eq zero_le_one).mp hQ1 with h1 | h1 <;>
        norm_num [h0, h1]
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩) <;> rw [h0, h1] <;> norm_num
  · -- g3
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, h⟩
      rw [g3] at h
      have h' : (x 0 ^ 2) ^ 3 + (x 1 ^ 2) ^ 2 * x 2 ^ 2 + x 1 ^ 2 * (x 2 ^ 2) ^ 2
          - 3 * x 1 ^ 2 * x 2 ^ 2 * x 0 ^ 2 = 0 := by linear_combination h
      rw [← sq_abs (x 0), ← sq_abs (x 1), ← sq_abs (x 2)] at h'
      have hR := abs_nonneg (x 0)
      have hP := abs_nonneg (x 1)
      have hQ := abs_nonneg (x 2)
      have hPQ : 0 ≤ |x 1| * |x 2| := mul_nonneg hP hQ
      have hl : (0 : ℝ) ≤ 2 * (|x 1| * |x 2|) + |x 0| ^ 2 := by positivity
      have key : (|x 1| * |x 2|) ^ 2 * (|x 1| - |x 2|) ^ 2
          + (|x 1| * |x 2| - |x 0| ^ 2) ^ 2 * (2 * (|x 1| * |x 2|) + |x 0| ^ 2) = 0 := by
        linear_combination h'
      have e1 : (|x 1| * |x 2|) ^ 2 * (|x 1| - |x 2|) ^ 2 = 0 := by
        linarith [mul_nonneg (sq_nonneg (|x 1| * |x 2|)) (sq_nonneg (|x 1| - |x 2|)),
          mul_nonneg (sq_nonneg (|x 1| * |x 2| - |x 0| ^ 2)) hl]
      have e2 : (|x 1| * |x 2| - |x 0| ^ 2) ^ 2 * (2 * (|x 1| * |x 2|) + |x 0| ^ 2) = 0 := by
        linarith [mul_nonneg (sq_nonneg (|x 1| * |x 2|)) (sq_nonneg (|x 1| - |x 2|)),
          mul_nonneg (sq_nonneg (|x 1| * |x 2| - |x 0| ^ 2)) hl]
      by_cases hpq : |x 1| * |x 2| = 0
      · rw [hpq] at e2
        have h6 : |x 0| ^ 6 = 0 := by linear_combination e2
        have ha : x 0 = 0 := abs_eq_zero.mp ((pow_eq_zero_iff (by norm_num)).mp h6)
        rcases mul_eq_zero.mp hpq with hb | hc
        · have hb' : x 1 = 0 := abs_eq_zero.mp hb
          have hc : x 2 ≠ 0 := fun hc => hx (z3 x ha hb' hc)
          exact mk x _ (x 2) 0 0 1 hc (by simp) (by rw [ha]; ring) (by rw [hb']; ring)
            (by ring)
        · have hc' : x 2 = 0 := abs_eq_zero.mp hc
          have hb : x 1 ≠ 0 := fun hb => hx (z3 x ha hb hc')
          exact mk x _ (x 1) 0 1 0 hb (by simp) (by rw [ha]; ring) (by ring)
            (by rw [hc']; ring)
      · have hpos : 0 < |x 1| * |x 2| := lt_of_le_of_ne hPQ (Ne.symm hpq)
        have hl' : 0 < 2 * (|x 1| * |x 2|) + |x 0| ^ 2 := by positivity
        have hr : |x 1| * |x 2| = |x 0| ^ 2 := by
          have h7 := (mul_eq_zero.mp e2).resolve_right hl'.ne'
          have := (pow_eq_zero_iff two_ne_zero).mp h7
          linarith
        have hpq' : |x 1| = |x 2| := by
          have h7 := (mul_eq_zero.mp e1).resolve_left (pow_ne_zero 2 hpq)
          have := (pow_eq_zero_iff two_ne_zero).mp h7
          linarith
        have ha : x 0 ≠ 0 := by
          intro ha
          rw [ha, abs_zero] at hr
          linarith
        have hb2 : x 1 ^ 2 = x 0 ^ 2 := by
          rw [← sq_abs (x 1), ← sq_abs (x 0), ← hr, ← hpq']
          ring
        have hc2 : x 2 ^ 2 = x 0 ^ 2 := by
          rw [← sq_abs (x 2), ← sq_abs (x 0), ← hr, ← hpq']
          ring
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb2 with h1 | h1 <;>
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc2 with h2 | h2
        · exact mk x _ (x 0) 1 1 1 ha (by simp) (by ring) (by rw [h1]; ring) (by rw [h2]; ring)
        · exact mk x _ (x 0) 1 1 (-1) ha (by simp) (by ring) (by rw [h1]; ring)
            (by rw [h2]; ring)
        · exact mk x _ (x 0) 1 (-1) 1 ha (by simp) (by ring) (by rw [h1]; ring)
            (by rw [h2]; ring)
        · exact mk x _ (x 0) 1 (-1) (-1) ha (by simp) (by ring) (by rw [h1]; ring)
            (by rw [h2]; ring)
    · rintro ⟨t, ht, p, hp, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        refine ⟨nz _ _ _ _ ht (by norm_num), ?_⟩ <;>
        rw [g3, (co _ _ _ _).1, (co _ _ _ _).2.1, (co _ _ _ _).2.2] <;> ring
