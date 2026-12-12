import OMAStatements.S_mo_315111
import Mathlib

/-!
Everything is an explicit computation in coordinates.  The pullback identities are
polynomial identities checked by `ring`.  The Hayashida-Nishi form is
`(2 x1^2 - 10 x1 y2 + 15 y2^2) + (10 x2^2 + 10 x2 y1 + 3 y1^2)`, a sum of two positive
definite binary forms, which never takes the value `1` (size bounds plus congruences).
A pullback of it to the product polarization would represent `1` in its `a` entry.
-/

open OMA.S_mo_315111 in
theorem OMA.solution : type_of% @OMA.S_mo_315111.main := by
  have hk : ∀ m n : ℕ, kunnethProduct m n = (m * n, 0, 0) := by
    intro m n
    simp [kunnethProduct, ellipticCohom]
  have hmn : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → (m * n = 1 ↔ m = 1 ∧ n = 1) := by
    intro m n hm hn
    constructor
    · intro h
      constructor <;> nlinarith
    · rintro ⟨rfl, rfl⟩
      rfl
  have eI : ∀ x1 x2 y1 y2 : ℤ, hermEval irredPol ⟨x1, x2⟩ ⟨y1, y2⟩ =
      2 * x1 ^ 2 - 10 * (x1 * y2) + 15 * y2 ^ 2 +
        (10 * x2 ^ 2 + 10 * (x2 * y1) + 3 * y1 ^ 2) := by
    intro x1 x2 y1 y2
    simp only [hermEval, irredPol, zMul, zConj, zNorm]
    ring
  have eP : ∀ x1 x2 y1 y2 : ℤ, hermEval prodPol ⟨x1, x2⟩ ⟨y1, y2⟩ =
      x1 ^ 2 + 5 * x2 ^ 2 + (y1 ^ 2 + 5 * y2 ^ 2) := by
    intro x1 x2 y1 y2
    simp only [hermEval, prodPol, zMul, zConj, zNorm]
    ring
  have key : ∀ p q r p' q' r' : ℤ,
      2 * p - 10 * q + 15 * r + (10 * p' + 10 * q' + 3 * r') = 1 → r = 0 → 0 ≤ r' → r' ≤ 2 →
      0 ≤ 2 * p - 10 * q + 15 * r → 0 ≤ 10 * p' + 10 * q' + 3 * r' → False := by
    intro p q r p' q' r' h1 h2 h3 h4 h5 h6
    omega
  have hne : ∀ x y : ZSqrtNeg5, hermEval irredPol x y ≠ 1 := by
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩ h
    rw [eI] at h
    have hy2 : y2 ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (2 * x1 - 5 * y2), sq_nonneg y2, sq_nonneg (10 * x2 + 5 * y1),
        sq_nonneg y1]
    have hy1 : y1 ^ 2 ≤ 2 := by
      nlinarith [sq_nonneg (2 * x1 - 5 * y2), sq_nonneg y2, sq_nonneg (10 * x2 + 5 * y1),
        sq_nonneg y1]
    exact key (x1 ^ 2) (x1 * y2) (y2 ^ 2) (x2 ^ 2) (x2 * y1) (y1 ^ 2) h
      (le_antisymm hy2 (sq_nonneg y2)) (sq_nonneg y1) hy1
      (by nlinarith [sq_nonneg (2 * x1 - 5 * y2), sq_nonneg y2])
      (by nlinarith [sq_nonneg (10 * x2 + 5 * y1), sq_nonneg y1])
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, hne, ?_⟩
  · intro m n hm hn
    refine ⟨hk m n, ?_, ?_, ?_⟩
    · simp only [hk, eulerChar, productSelfInter]
      push_cast
      ring
    · rw [hk]
      exact hmn m n hm hn
    · unfold productSelfInter
      constructor
      · intro h
        have h1 : (m : ℤ) * n = 1 := by linarith
        have h2 : m * n = 1 := by exact_mod_cast h1
        exact (hmn m n hm hn).mp h2
      · rintro ⟨rfl, rfl⟩
        norm_num
  · exact hk 1 1
  · norm_num [productSelfInter]
  · rintro ⟨⟨g1, g2⟩, ⟨g3, g4⟩, ⟨g5, g6⟩, ⟨g7, g8⟩⟩ ⟨a, ⟨b1, b2⟩, c⟩ ⟨x1, x2⟩ ⟨y1, y2⟩
    simp only [hermEval, hermPullback, matAct, zMul, zAdd, zConj, zNorm]
    ring
  · rintro ⟨⟨g1, g2⟩, ⟨g3, g4⟩, ⟨g5, g6⟩, ⟨g7, g8⟩⟩ ⟨a, ⟨b1, b2⟩, c⟩
    simp only [hermDet, hermEval, hermPullback, matDet, zMul, zAdd, zNeg, zConj, zNorm]
    ring
  · norm_num [hermDet, prodPol, zNorm]
  · rintro ⟨x1, x2⟩ ⟨y1, y2⟩
    rw [eP]
    refine ⟨by positivity, ?_⟩
    constructor
    · intro h
      have a1 : x1 ^ 2 = 0 := by nlinarith [sq_nonneg x1, sq_nonneg x2, sq_nonneg y1, sq_nonneg y2]
      have a2 : x2 ^ 2 = 0 := by nlinarith [sq_nonneg x1, sq_nonneg x2, sq_nonneg y1, sq_nonneg y2]
      have a3 : y1 ^ 2 = 0 := by nlinarith [sq_nonneg x1, sq_nonneg x2, sq_nonneg y1, sq_nonneg y2]
      have a4 : y2 ^ 2 = 0 := by nlinarith [sq_nonneg x1, sq_nonneg x2, sq_nonneg y1, sq_nonneg y2]
      rw [(pow_eq_zero_iff two_ne_zero).mp a1, (pow_eq_zero_iff two_ne_zero).mp a2,
        (pow_eq_zero_iff two_ne_zero).mp a3, (pow_eq_zero_iff two_ne_zero).mp a4]
      exact ⟨rfl, rfl⟩
    · intro h
      have h1 := congrArg ZSqrtNeg5.re h.1
      have h2 := congrArg ZSqrtNeg5.im h.1
      have h3 := congrArg ZSqrtNeg5.re h.2
      have h4 := congrArg ZSqrtNeg5.im h.2
      simp only at h1 h2 h3 h4
      rw [h1, h2, h3, h4]
      norm_num
  · norm_num [hermEval, prodPol, zMul, zConj, zNorm]
  · norm_num [hermDet, irredPol, zNorm]
  · rintro ⟨x1, x2⟩ ⟨y1, y2⟩
    rw [eI]
    refine ⟨by nlinarith [sq_nonneg (2 * x1 - 5 * y2), sq_nonneg y2,
      sq_nonneg (10 * x2 + 5 * y1), sq_nonneg y1], ?_⟩
    constructor
    · intro h
      have a1 : (2 * x1 - 5 * y2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (2 * x1 - 5 * y2), sq_nonneg y2, sq_nonneg (10 * x2 + 5 * y1),
          sq_nonneg y1]
      have a2 : y2 ^ 2 = 0 := by
        nlinarith [sq_nonneg (2 * x1 - 5 * y2), sq_nonneg y2, sq_nonneg (10 * x2 + 5 * y1),
          sq_nonneg y1]
      have a3 : (10 * x2 + 5 * y1) ^ 2 = 0 := by
        nlinarith [sq_nonneg (2 * x1 - 5 * y2), sq_nonneg y2, sq_nonneg (10 * x2 + 5 * y1),
          sq_nonneg y1]
      have a4 : y1 ^ 2 = 0 := by
        nlinarith [sq_nonneg (2 * x1 - 5 * y2), sq_nonneg y2, sq_nonneg (10 * x2 + 5 * y1),
          sq_nonneg y1]
      have b1 := (pow_eq_zero_iff two_ne_zero).mp a1
      have b2 := (pow_eq_zero_iff two_ne_zero).mp a2
      have b3 := (pow_eq_zero_iff two_ne_zero).mp a3
      have b4 := (pow_eq_zero_iff two_ne_zero).mp a4
      have c1 : x1 = 0 := by omega
      have c2 : x2 = 0 := by omega
      rw [c1, c2, b2, b4]
      exact ⟨rfl, rfl⟩
    · intro h
      have h1 := congrArg ZSqrtNeg5.re h.1
      have h2 := congrArg ZSqrtNeg5.im h.1
      have h3 := congrArg ZSqrtNeg5.re h.2
      have h4 := congrArg ZSqrtNeg5.im h.2
      simp only at h1 h2 h3 h4
      rw [h1, h2, h3, h4]
      norm_num
  · rintro ⟨g, hg⟩
    have h1 : hermEval irredPol g.m11 g.m21 = 1 := congrArg Herm2.a hg
    exact hne _ _ h1
