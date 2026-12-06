import OMAStatements.S_mo_281382
import Mathlib

open OMA.S_mo_281382

private lemma mem_pts_iff_int {a b d N : ℤ} (hd : d ≠ 0) (p : ℤ × ℤ) :
    p ∈ pts ((a : ℚ) / d, (b : ℚ) / d) ((N : ℚ) / (d : ℚ) ^ 2) ↔
      (d * p.1 - a) ^ 2 + (d * p.2 - b) ^ 2 = N := by
  have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  simp only [pts, Set.mem_setOf_eq]
  constructor
  · intro h
    have hq : ((d : ℚ) * p.1 - a) ^ 2 + ((d : ℚ) * p.2 - b) ^ 2 = N := by
      have h1 := congrArg (fun z : ℚ => z * (d : ℚ) ^ 2) h
      field_simp [hdq] at h1 ⊢
      linarith
    exact_mod_cast hq
  · intro h
    have hq : ((d : ℚ) * p.1 - a) ^ 2 + ((d : ℚ) * p.2 - b) ^ 2 = N := by
      exact_mod_cast h
    field_simp [hdq]
    linarith

private lemma bound_of_sq_add_sq {a b d N xmin : ℤ} {K : ℕ}
    (hd : 0 < d)
    (hlo : N < (d * (xmin - 1) - a) ^ 2)
    (hhi : N < (d * (xmin + K) - a) ^ 2)
    (hlo_neg : d * (xmin - 1) - a ≤ 0)
    (hhi_pos : 0 ≤ d * (xmin + K) - a)
    {x y : ℤ} (h : (d * x - a) ^ 2 + (d * y - b) ^ 2 = N) :
    xmin ≤ x ∧ x < xmin + K := by
  have hx2 : (d * x - a) ^ 2 ≤ N := by nlinarith [sq_nonneg (d * y - b)]
  constructor
  · by_contra hlt
    have hx1 : x ≤ xmin - 1 := by omega
    have hdx : d * x - a ≤ d * (xmin - 1) - a := by nlinarith
    nlinarith
  · by_contra hge
    have hx1 : xmin + K ≤ x := by omega
    have hdx : d * (xmin + K) - a ≤ d * x - a := by nlinarith
    nlinarith

private lemma y_eq_cert_cases {a b d N x y s : ℤ} (hd : d ≠ 0)
    (h : (d * x - a) ^ 2 + (d * y - b) ^ 2 = N)
    (hs0 : 0 ≤ s)
    (hlo : s ^ 2 ≤ N - (d * x - a) ^ 2)
    (hhi : N - (d * x - a) ^ 2 < (s + 1) ^ 2) :
    y = (b + s) / d ∨ y = (b - s) / d := by
  have hsq : (d * y - b) ^ 2 = N - (d * x - a) ^ 2 := by linarith
  have habs2 : |d * y - b| ^ 2 = N - (d * x - a) ^ 2 := by rw [sq_abs, hsq]
  have habs0 : 0 ≤ |d * y - b| := abs_nonneg _
  have hge : s ≤ |d * y - b| := by nlinarith
  have hlt : |d * y - b| < s + 1 := by nlinarith
  have heq : |d * y - b| = s := by omega
  rcases abs_eq hs0 |>.mp heq with hpos | hneg
  · left
    have hdy : d * y = b + s := by linarith
    rw [← hdy, Int.mul_ediv_cancel_left y hd]
  · right
    have hdy : d * y = b - s := by linarith
    rw [← hdy, Int.mul_ediv_cancel_left y hd]

private lemma ncard_pts_eq {a b d N : ℤ} (xmin : ℤ) (ms : List ℤ)
    (S : Finset (ℤ × ℤ))
    (hpre : 0 < d ∧ N < (d * (xmin - 1) - a) ^ 2 ∧ N < (d * (xmin + ms.length) - a) ^ 2 ∧
      d * (xmin - 1) - a ≤ 0 ∧ 0 ≤ d * (xmin + ms.length) - a)
    (hS_sub : ∀ p ∈ S, (d * p.1 - a) ^ 2 + (d * p.2 - b) ^ 2 = N)
    (hcheck : ∀ k : Fin ms.length,
      let x := xmin + (k.val : ℤ)
      let s := ms.getD k.val 0
      0 ≤ s ∧
      s ^ 2 ≤ N - (d * x - a) ^ 2 ∧
      N - (d * x - a) ^ 2 < (s + 1) ^ 2 ∧
      ((d * x - a) ^ 2 + (d * ((b + s) / d) - b) ^ 2 = N → (x, (b + s) / d) ∈ S) ∧
      ((d * x - a) ^ 2 + (d * ((b - s) / d) - b) ^ 2 = N → (x, (b - s) / d) ∈ S)) :
    (pts ((a : ℚ) / d, (b : ℚ) / d) ((N : ℚ) / (d : ℚ) ^ 2)).ncard = S.card := by
  have hd : d ≠ 0 := by omega
  have hset : pts ((a : ℚ) / d, (b : ℚ) / d) ((N : ℚ) / (d : ℚ) ^ 2) = (S : Set (ℤ × ℤ)) := by
    ext ⟨x, y⟩
    rw [mem_pts_iff_int hd, Finset.mem_coe]
    constructor
    · intro hp
      dsimp only at hp
      obtain ⟨hlo, hhi⟩ := bound_of_sq_add_sq hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1 hpre.2.2.2.2 hp
      let k : Fin ms.length := ⟨(x - xmin).toNat, by omega⟩
      have hkx : xmin + (k.val : ℤ) = x := by
        change xmin + ((x - xmin).toNat : ℤ) = x
        omega
      have hc := hcheck k
      dsimp only at hc
      rw [hkx] at hc
      rcases y_eq_cert_cases hd hp hc.1 hc.2.1 hc.2.2.1 with hy | hy
      · rw [hy]
        exact hc.2.2.2.1 (by rwa [← hy])
      · rw [hy]
        exact hc.2.2.2.2 (by rwa [← hy])
    · intro hp
      exact hS_sub (x, y) hp
  rw [hset, Set.ncard_coe_finset]

private lemma row1 : (pts (1/2, 1/2) (1/2)).ncard = 4 := by
  have h := ncard_pts_eq (a := 1) (b := 1) (d := 2) (N := 2) 0
    [1, 1]
    {(0, 0), (0, 1), (1, 0), (1, 1)}
    (by decide) (by decide) (by decide)
  convert h using 2 <;> norm_num

private lemma row2 : (pts (1/6, 1/6) (625/18)).ncard = 5 := by
  have h := ncard_pts_eq (a := 1) (b := 1) (d := 6) (N := 1250) (-5)
    [17, 25, 29, 32, 34, 35, 35, 33, 31, 26, 20, 5]
    {(-5, 3), (-4, -4), (1, 6), (3, -5), (6, 1)}
    (by decide) (by decide) (by decide)
  convert h using 2 <;> norm_num

private lemma row3 : (pts (1/2, 0) (25/4)).ncard = 6 := by
  have h := ncard_pts_eq (a := 1) (b := 0) (d := 2) (N := 25) (-2)
    [0, 4, 4, 4, 4, 0]
    {(-2, 0), (-1, -2), (-1, 2), (2, -2), (2, 2), (3, 0)}
    (by decide) (by decide) (by decide)
  convert h using 2 <;> norm_num

private lemma row4 : (pts (9/22, 5/22) (138125/242)).ncard = 7 := by
  have h := ncard_pts_eq (a := 9) (b := 5) (d := 22) (N := 276250) (-23)
    [105, 182, 233, 273, 306, 335, 359, 382, 401, 419, 435, 449, 461, 473, 483, 491, 499, 506,
     511, 516, 520, 522, 524, 525, 525, 524, 522, 519, 515, 511, 505, 498, 490, 481, 471, 459,
     446, 432, 416, 398, 378, 355, 330, 300, 266, 225, 171, 83]
    {(-23, 5), (-18, -15), (-13, 20), (6, -23), (22, -10), (23, 8), (24, 4)}
    (by decide) (by decide) (by decide)
  convert h using 2 <;> norm_num

private lemma row5 : (pts (1/2, 1/2) (5/2)).ncard = 8 := by
  have h := ncard_pts_eq (a := 1) (b := 1) (d := 2) (N := 10) (-1)
    [1, 3, 3, 1]
    {(-1, 0), (-1, 1), (0, -1), (0, 2), (1, -1), (1, 2), (2, 0), (2, 1)}
    (by decide) (by decide) (by decide)
  convert h using 2 <;> norm_num

private lemma row6 : (pts (1/6, 1/6) (4225/18)).ncard = 9 := by
  have h := ncard_pts_eq (a := 1) (b := 1) (d := 6) (N := 8450) (-15)
    [13, 35, 47, 55, 62, 68, 73, 77, 81, 84, 86, 88, 89, 91, 91, 91, 91, 91, 90, 89, 87, 85,
     82, 79, 75, 70, 65, 58, 50, 39, 23]
    {(-15, -2), (-14, 6), (-13, 8), (-2, -15), (4, 15), (6, -14), (8, -13), (11, 11), (15, 4)}
    (by decide) (by decide) (by decide)
  convert h using 2 <;> norm_num

private lemma row7 : (pts (1/2, 0) (625/4)).ncard = 10 := by
  have h := ncard_pts_eq (a := 1) (b := 0) (d := 2) (N := 625) (-12)
    [0, 9, 13, 16, 18, 20, 21, 22, 23, 24, 24, 24, 24, 24, 24, 24, 24, 23, 22, 21, 20, 18,
     16, 13, 9, 0]
    {(-12, 0), (-7, -10), (-7, 10), (-3, -12), (-3, 12), (4, -12), (4, 12), (8, -10), (8, 10), (13, 0)}
    (by decide) (by decide) (by decide)
  convert h using 2 <;> norm_num

theorem OMA.solution : type_of% @OMA.S_mo_281382.main :=
  ⟨row1, row2, row3, row4, row5, row6, row7⟩
