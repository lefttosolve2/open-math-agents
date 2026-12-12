import OMAStatements.S_mo_446227

namespace OMA.P_mo_446227

open OMA.S_mo_446227

section FieldHelpers

private theorem sq_sub' {F : Type} [CommRing F] (a b : F) :
    (a - b) ^ 2 = a ^ 2 - 2 * a * b + b ^ 2 := by
  rw [sq, sq, sq, sub_mul, mul_sub, mul_sub, two_mul, add_mul]
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
    neg_add_rev, neg_add_rev, neg_neg, mul_comm b a]
  ac_rfl

private theorem three_eq_one_add_one_add_one {F : Type} [Field F] :
    (3 : F) = 1 + 1 + 1 := by
  rw [show (3 : F) = ((1 + 1 + 1 : ℕ) : F) from rfl,
    Nat.cast_add, Nat.cast_add, Nat.cast_one]

private theorem frobSq3_weyl_identity {F : Type} [Field F] (A : Fin 3 → Fin 3 → F)
    (h3 : (3 : F) ≠ 0) :
    frobSq3 (weylPart3 A) = frobSq3 A - (trace3 A) ^ 2 / 3 := by
  let s := trace3 A
  let c := s / 3
  have hc3 : 3 * c = s := mul_div_cancel₀ s h3
  have hdiag : (A 0 0 - c) ^ 2 + (A 1 1 - c) ^ 2 + (A 2 2 - c) ^ 2 =
      A 0 0 ^ 2 + A 1 1 ^ 2 + A 2 2 ^ 2 - s ^ 2 / 3 := by
    have h0 : (A 0 0 - c) ^ 2 = A 0 0 ^ 2 - 2 * A 0 0 * c + c ^ 2 := sq_sub' _ _
    have h1 : (A 1 1 - c) ^ 2 = A 1 1 ^ 2 - 2 * A 1 1 * c + c ^ 2 := sq_sub' _ _
    have h2 : (A 2 2 - c) ^ 2 = A 2 2 ^ 2 - 2 * A 2 2 * c + c ^ 2 := sq_sub' _ _
    rw [h0, h1, h2]
    have hsum_c : c ^ 2 + c ^ 2 + c ^ 2 = 3 * c ^ 2 := by
      rw [three_eq_one_add_one_add_one, add_mul, add_mul, one_mul]
    have hsum_cross : 2 * A 0 0 * c + 2 * A 1 1 * c + 2 * A 2 2 * c = 2 * s * c := by
      simp only [s, trace3, mul_add, add_mul]
    have h3c2 : -(2 * s * c) + 3 * c ^ 2 = -(s ^ 2 / 3) := by
      have hsc : s * c = 3 * c ^ 2 := by
        rw [← hc3, mul_assoc, sq]
      rw [mul_assoc 2 s c, hsc, two_mul, neg_add_rev]
      have hcancel : -(3 * c ^ 2) + -(3 * c ^ 2) + 3 * c ^ 2 = -(3 * c ^ 2) := by
        rw [add_assoc, neg_add_cancel, add_zero]
      rw [hcancel]
      congr 1
      have hs2 : s ^ 2 / 3 = (3 * c) ^ 2 / 3 := by rw [hc3]
      rw [hs2, mul_pow, sq (3 : F), mul_assoc (3 : F) 3 (c ^ 2), mul_div_cancel_left₀ _ h3]
    calc (A 0 0 ^ 2 - 2 * A 0 0 * c + c ^ 2) + (A 1 1 ^ 2 - 2 * A 1 1 * c + c ^ 2) +
          (A 2 2 ^ 2 - 2 * A 2 2 * c + c ^ 2)
        = (A 0 0 ^ 2 + A 1 1 ^ 2 + A 2 2 ^ 2) +
            (-(2 * A 0 0 * c + 2 * A 1 1 * c + 2 * A 2 2 * c) + (c ^ 2 + c ^ 2 + c ^ 2)) := by
          simp only [sub_eq_add_neg, neg_add_rev]
          ac_rfl
      _ = (A 0 0 ^ 2 + A 1 1 ^ 2 + A 2 2 ^ 2) + (-(2 * s * c) + 3 * c ^ 2) := by
          rw [hsum_cross, hsum_c]
      _ = A 0 0 ^ 2 + A 1 1 ^ 2 + A 2 2 ^ 2 - s ^ 2 / 3 := by
          rw [h3c2, sub_eq_add_neg]
  dsimp only [frobSq3, weylPart3]
  have h01 : (if (0 : Fin 3) = 1 then A 0 1 - c else A 0 1) = A 0 1 := if_neg (by decide)
  have h02 : (if (0 : Fin 3) = 2 then A 0 2 - c else A 0 2) = A 0 2 := if_neg (by decide)
  have h10 : (if (1 : Fin 3) = 0 then A 1 0 - c else A 1 0) = A 1 0 := if_neg (by decide)
  have h12 : (if (1 : Fin 3) = 2 then A 1 2 - c else A 1 2) = A 1 2 := if_neg (by decide)
  have h20 : (if (2 : Fin 3) = 0 then A 2 0 - c else A 2 0) = A 2 0 := if_neg (by decide)
  have h21 : (if (2 : Fin 3) = 1 then A 2 1 - c else A 2 1) = A 2 1 := if_neg (by decide)
  rw [if_pos rfl, if_pos rfl, if_pos rfl, h01, h02, h10, h12, h20, h21]
  have hlhs : (A 0 0 - c) ^ 2 + A 0 1 ^ 2 + A 0 2 ^ 2 +
      A 1 0 ^ 2 + (A 1 1 - c) ^ 2 + A 1 2 ^ 2 +
      A 2 0 ^ 2 + A 2 1 ^ 2 + (A 2 2 - c) ^ 2 =
      ((A 0 0 - c) ^ 2 + (A 1 1 - c) ^ 2 + (A 2 2 - c) ^ 2) +
      (A 0 1 ^ 2 + A 0 2 ^ 2 + A 1 0 ^ 2 + A 1 2 ^ 2 + A 2 0 ^ 2 + A 2 1 ^ 2) := by ac_rfl
  have hrhs : A 0 0 ^ 2 + A 0 1 ^ 2 + A 0 2 ^ 2 +
      A 1 0 ^ 2 + A 1 1 ^ 2 + A 1 2 ^ 2 +
      A 2 0 ^ 2 + A 2 1 ^ 2 + A 2 2 ^ 2 - s ^ 2 / 3 =
      (A 0 0 ^ 2 + A 1 1 ^ 2 + A 2 2 ^ 2 - s ^ 2 / 3) +
      (A 0 1 ^ 2 + A 0 2 ^ 2 + A 1 0 ^ 2 + A 1 2 ^ 2 + A 2 0 ^ 2 + A 2 1 ^ 2) := by
    simp only [sub_eq_add_neg]; ac_rfl
  rw [hlhs, hrhs, hdiag]

private theorem frobSq3_nonneg {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (M : Fin 3 → Fin 3 → F) : 0 ≤ frobSq3 M := by
  dsimp only [frobSq3]
  apply add_nonneg; apply add_nonneg; apply add_nonneg; apply add_nonneg
  apply add_nonneg; apply add_nonneg; apply add_nonneg; apply add_nonneg
  all_goals exact sq_nonneg _

private theorem add_eq_zero_of_nonneg {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 0) : a = 0 ∧ b = 0 := by
  have ha0 : a ≤ 0 := by
    have h1 := le_add_of_nonneg_right (a := a) hb
    rwa [hab] at h1
  have hb0 : b ≤ 0 := by
    have h1 := le_add_of_nonneg_left (a := b) ha
    rwa [hab] at h1
  exact ⟨le_antisymm ha0 ha, le_antisymm hb0 hb⟩

private theorem frobSq3_eq_zero_iff {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (M : Fin 3 → Fin 3 → F) :
    frobSq3 M = 0 ↔ ∀ i j : Fin 3, M i j = 0 := by
  constructor
  · intro h i j
    dsimp only [frobSq3] at h
    have hn : ∀ x y : Fin 3, 0 ≤ M x y ^ 2 := fun x y => sq_nonneg _
    have hs1 : 0 ≤ M 0 0 ^ 2 + M 0 1 ^ 2 := add_nonneg (hn 0 0) (hn 0 1)
    have hs2 : 0 ≤ M 0 0 ^ 2 + M 0 1 ^ 2 + M 0 2 ^ 2 := add_nonneg hs1 (hn 0 2)
    have hs3 : 0 ≤ M 0 0 ^ 2 + M 0 1 ^ 2 + M 0 2 ^ 2 + M 1 0 ^ 2 := add_nonneg hs2 (hn 1 0)
    have hs4 : 0 ≤ M 0 0 ^ 2 + M 0 1 ^ 2 + M 0 2 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2 :=
      add_nonneg hs3 (hn 1 1)
    have hs5 : 0 ≤ M 0 0 ^ 2 + M 0 1 ^ 2 + M 0 2 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2 + M 1 2 ^ 2 :=
      add_nonneg hs4 (hn 1 2)
    have hs6 : 0 ≤ M 0 0 ^ 2 + M 0 1 ^ 2 + M 0 2 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2 + M 1 2 ^ 2 +
        M 2 0 ^ 2 := add_nonneg hs5 (hn 2 0)
    have hs7 : 0 ≤ M 0 0 ^ 2 + M 0 1 ^ 2 + M 0 2 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2 + M 1 2 ^ 2 +
        M 2 0 ^ 2 + M 2 1 ^ 2 := add_nonneg hs6 (hn 2 1)
    rcases add_eq_zero_of_nonneg hs7 (hn 2 2) h with ⟨h7, h22⟩
    rcases add_eq_zero_of_nonneg hs6 (hn 2 1) h7 with ⟨h6, h21⟩
    rcases add_eq_zero_of_nonneg hs5 (hn 2 0) h6 with ⟨h5, h20⟩
    rcases add_eq_zero_of_nonneg hs4 (hn 1 2) h5 with ⟨h4, h12⟩
    rcases add_eq_zero_of_nonneg hs3 (hn 1 1) h4 with ⟨h3, h11⟩
    rcases add_eq_zero_of_nonneg hs2 (hn 1 0) h3 with ⟨h2, h10⟩
    rcases add_eq_zero_of_nonneg hs1 (hn 0 2) h2 with ⟨h1, h02⟩
    rcases add_eq_zero_of_nonneg (hn 0 0) (hn 0 1) h1 with ⟨h00, h01⟩
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    match i, j with
    | 0, 0 => exact sq_eq_zero_iff.mp h00
    | 0, 1 => exact sq_eq_zero_iff.mp h01
    | 0, 2 => exact sq_eq_zero_iff.mp h02
    | 1, 0 => exact sq_eq_zero_iff.mp h10
    | 1, 1 => exact sq_eq_zero_iff.mp h11
    | 1, 2 => exact sq_eq_zero_iff.mp h12
    | 2, 0 => exact sq_eq_zero_iff.mp h20
    | 2, 1 => exact sq_eq_zero_iff.mp h21
    | 2, 2 => exact sq_eq_zero_iff.mp h22
    | _ + 3, _ => omega
    | _, _ + 3 => omega
  · intro h
    simp [frobSq3, h]

end FieldHelpers

section Part1To4

private theorem part1_decomp {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (Ap Am B : Fin 3 → Fin 3 → F) (h3 : (3 : F) ≠ 0) (htr : trace3 Ap = trace3 Am) :
    gb4 Ap Am B =
      frobSq3 (weylPart3 Ap) + frobSq3 (weylPart3 Am) -
        2 * frobSq3 B + 2 * (trace3 Ap) ^ 2 / 3 := by
  have hp := frobSq3_weyl_identity Ap h3
  have hm := frobSq3_weyl_identity Am h3
  rw [← htr] at hm
  dsimp only [gb4]
  rw [hp, hm]
  set d := (trace3 Ap) ^ 2 / 3
  have hd2 : 2 * (trace3 Ap) ^ 2 / 3 = 2 * d := (mul_div_assoc' (2 : F) ((trace3 Ap) ^ 2) 3).symm
  rw [hd2, two_mul d]
  simp only [sub_eq_add_neg]
  have hcancel : (frobSq3 Ap + -d) + (frobSq3 Am + -d) + -(2 * frobSq3 B) + (d + d) =
      frobSq3 Ap + frobSq3 Am + -(2 * frobSq3 B) + ((-d + d) + (-d + d)) := by ac_rfl
  rw [hcancel, neg_add_cancel, add_zero, add_zero]

private theorem part1_einstein {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (Ap Am : Fin 3 → Fin 3 → F) (h3 : (3 : F) ≠ 0) (htr : trace3 Ap = trace3 Am) :
    0 ≤ gb4 Ap Am (fun _ _ => 0) ∧
    (gb4 Ap Am (fun _ _ => 0) = 0 ↔
      (∀ i j : Fin 3, weylPart3 Ap i j = 0) ∧
      (∀ i j : Fin 3, weylPart3 Am i j = 0) ∧
      trace3 Ap = 0) := by
  have hdec := part1_decomp Ap Am (fun _ _ => 0) h3 htr
  have hB0 : frobSq3 (fun _ _ : Fin 3 => (0 : F)) = 0 := by simp [frobSq3]
  rw [hB0, mul_zero, sub_zero] at hdec
  have hwp : 0 ≤ frobSq3 (weylPart3 Ap) := frobSq3_nonneg _
  have hwm : 0 ≤ frobSq3 (weylPart3 Am) := frobSq3_nonneg _
  have hs : 0 ≤ 2 * (trace3 Ap) ^ 2 / 3 :=
    div_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (Nat.cast_nonneg 3)
  refine ⟨by rw [hdec]; exact add_nonneg (add_nonneg hwp hwm) hs, ?_⟩
  constructor
  · intro h0
    rw [hdec] at h0
    rcases add_eq_zero_of_nonneg (add_nonneg hwp hwm) hs h0 with ⟨h12, hs0⟩
    rcases add_eq_zero_of_nonneg hwp hwm h12 with ⟨hw1, hw2⟩
    have hs_sq : (trace3 Ap) ^ 2 = 0 := by
      have h23 : (2 : F) ≠ 0 := ne_of_gt zero_lt_two
      have h1 : 2 * (trace3 Ap) ^ 2 = 0 := by
        have := congr_arg (· * 3) hs0
        rw [div_mul_cancel₀ _ h3, zero_mul] at this
        exact this
      exact (mul_eq_zero.mp h1).resolve_left h23
    exact ⟨(frobSq3_eq_zero_iff _).mp hw1, (frobSq3_eq_zero_iff _).mp hw2, sq_eq_zero_iff.mp hs_sq⟩
  · rintro ⟨hp, hm, hs0⟩
    rw [hdec, (frobSq3_eq_zero_iff _).mpr hp, (frobSq3_eq_zero_iff _).mpr hm, hs0]
    simp

private theorem diag3_frobSq3 {F : Type} [Field F] (d : Fin 3 → F) :
    frobSq3 (diag3 d) = d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 := by
  simp [frobSq3, diag3]

private theorem add_mul_sub_sq' {F : Type} [CommRing F] (a b : F) :
    (a + b) * (a - b) = a ^ 2 - b ^ 2 := by
  rw [add_mul, mul_sub, mul_sub, mul_comm b a]
  simp only [sub_eq_add_neg]
  have h : a * a + -(a * b) + (a * b + -(b * b)) =
      a * a + -(b * b) + (-(a * b) + a * b) := by ac_rfl
  rw [h, neg_add_cancel, add_zero, sq, sq]

private theorem pair_identity {F : Type} [CommRing F] (x y z : F) :
    (x + y + 2 * z) * (x + y - 2 * z) + (x - y) ^ 2 = 2 * (x ^ 2 + y ^ 2 - 2 * z ^ 2) := by
  rw [add_mul_sub_sq' (x + y) (2 * z), sq_sub' x y]
  have hxy : (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by
    rw [sq, add_mul, mul_add, mul_add, mul_comm y x, two_mul, add_mul, sq, sq]
    simp only [add_assoc, add_left_comm]
  have hz : (2 * z) ^ 2 = 2 * (2 * z ^ 2) := by
    rw [mul_pow, sq 2, mul_assoc]
  rw [hxy, hz, mul_sub, mul_add, two_mul (x ^ 2), two_mul (y ^ 2)]
  simp only [sub_eq_add_neg]
  have hre : x ^ 2 + 2 * x * y + y ^ 2 + -(2 * (2 * z ^ 2)) +
      (x ^ 2 + -(2 * x * y) + y ^ 2) =
      (x ^ 2 + x ^ 2 + (y ^ 2 + y ^ 2) + -(2 * (2 * z ^ 2))) +
        (2 * x * y + -(2 * x * y)) := by ac_rfl
  rw [hre, add_neg_cancel, add_zero]

private theorem pair_ineq_nonneg {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (x y z : F) (h : (0 ≤ x + y + 2 * z ∧ 0 ≤ x + y - 2 * z) ∨
      (x + y + 2 * z ≤ 0 ∧ x + y - 2 * z ≤ 0)) :
    0 ≤ x ^ 2 + y ^ 2 - 2 * z ^ 2 := by
  have hprod : 0 ≤ (x + y + 2 * z) * (x + y - 2 * z) := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mul_nonneg h1 h2
    · exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  have hdiff_sq : 0 ≤ (x - y) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 2 * (x ^ 2 + y ^ 2 - 2 * z ^ 2) := by
    rw [← pair_identity x y z]
    exact add_nonneg hprod hdiff_sq
  by_contra hlt
  have hneg : x ^ 2 + y ^ 2 - 2 * z ^ 2 < 0 := lt_of_not_ge hlt
  have h2neg : 2 * (x ^ 2 + y ^ 2 - 2 * z ^ 2) < 0 := mul_neg_of_pos_of_neg zero_lt_two hneg
  exact absurd h2 (not_le_of_gt h2neg)

private theorem pair_ineq_pos {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (x y z : F) (h : (0 < x + y + 2 * z ∧ 0 < x + y - 2 * z) ∨
      (x + y + 2 * z < 0 ∧ x + y - 2 * z < 0)) :
    0 < x ^ 2 + y ^ 2 - 2 * z ^ 2 := by
  have hprod : 0 < (x + y + 2 * z) * (x + y - 2 * z) := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mul_pos h1 h2
    · exact mul_pos_of_neg_of_neg h1 h2
  have hdiff_sq : 0 ≤ (x - y) ^ 2 := sq_nonneg _
  have h2 : 0 < 2 * (x ^ 2 + y ^ 2 - 2 * z ^ 2) := by
    rw [← pair_identity x y z]
    exact add_pos_of_pos_of_nonneg hprod hdiff_sq
  by_contra hle
  have hnonpos : x ^ 2 + y ^ 2 - 2 * z ^ 2 ≤ 0 := le_of_not_gt hle
  have h2nonpos : 2 * (x ^ 2 + y ^ 2 - 2 * z ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos zero_le_two hnonpos
  exact absurd h2 (not_lt_of_ge h2nonpos)

private theorem part2_bishop_goldberg_1_1 {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (lp lm b : Fin 3 → F) :
    (((∀ a : Fin 3, 0 ≤ lp a + lm a + 2 * b a ∧ 0 ≤ lp a + lm a - 2 * b a) ∨
      (∀ a : Fin 3, lp a + lm a + 2 * b a ≤ 0 ∧ lp a + lm a - 2 * b a ≤ 0)) →
      0 ≤ gb4 (diag3 lp) (diag3 lm) (diag3 b)) ∧
    (((∀ a : Fin 3, 0 < lp a + lm a + 2 * b a ∧ 0 < lp a + lm a - 2 * b a) ∨
      (∀ a : Fin 3, lp a + lm a + 2 * b a < 0 ∧ lp a + lm a - 2 * b a < 0)) →
      0 < gb4 (diag3 lp) (diag3 lm) (diag3 b)) := by
  have hgb : gb4 (diag3 lp) (diag3 lm) (diag3 b) =
      (lp 0 ^ 2 + lm 0 ^ 2 - 2 * b 0 ^ 2) +
      (lp 1 ^ 2 + lm 1 ^ 2 - 2 * b 1 ^ 2) +
      (lp 2 ^ 2 + lm 2 ^ 2 - 2 * b 2 ^ 2) := by
    dsimp only [gb4]
    rw [diag3_frobSq3 lp, diag3_frobSq3 lm, diag3_frobSq3 b]
    simp only [sub_eq_add_neg, mul_add, neg_add_rev]
    ac_rfl
  constructor
  · intro h
    have h0 : 0 ≤ lp 0 ^ 2 + lm 0 ^ 2 - 2 * b 0 ^ 2 :=
      pair_ineq_nonneg _ _ _ (h.imp (fun ha => ha 0) (fun ha => ha 0))
    have h1 : 0 ≤ lp 1 ^ 2 + lm 1 ^ 2 - 2 * b 1 ^ 2 :=
      pair_ineq_nonneg _ _ _ (h.imp (fun ha => ha 1) (fun ha => ha 1))
    have h2 : 0 ≤ lp 2 ^ 2 + lm 2 ^ 2 - 2 * b 2 ^ 2 :=
      pair_ineq_nonneg _ _ _ (h.imp (fun ha => ha 2) (fun ha => ha 2))
    rw [hgb]
    exact add_nonneg (add_nonneg h0 h1) h2
  · intro h
    have h0 : 0 < lp 0 ^ 2 + lm 0 ^ 2 - 2 * b 0 ^ 2 :=
      pair_ineq_pos _ _ _ (h.imp (fun ha => ha 0) (fun ha => ha 0))
    have h1 : 0 < lp 1 ^ 2 + lm 1 ^ 2 - 2 * b 1 ^ 2 :=
      pair_ineq_pos _ _ _ (h.imp (fun ha => ha 1) (fun ha => ha 1))
    have h2 : 0 < lp 2 ^ 2 + lm 2 ^ 2 - 2 * b 2 ^ 2 :=
      pair_ineq_pos _ _ _ (h.imp (fun ha => ha 2) (fun ha => ha 2))
    rw [hgb]
    exact add_pos (add_pos h0 h1) h2

private theorem part3_gray_6d {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (h : Fin 3 → F) (c01 c02 c12 : F) :
    ((∀ i : Fin 3, 0 ≤ h i) → 0 ≤ c01 → 0 ≤ c02 → 0 ≤ c12 →
      0 ≤ gb6KahlerCritical h c01 c02 c12) ∧
    ((∀ i : Fin 3, h i ≤ 0) → c01 ≤ 0 → c02 ≤ 0 → c12 ≤ 0 →
      gb6KahlerCritical h c01 c02 c12 ≤ 0) := by
  constructor
  · intro hh hc01 hc02 hc12
    dsimp only [gb6KahlerCritical]
    have t1 : 0 ≤ h 0 * h 1 * h 2 := mul_nonneg (mul_nonneg (hh 0) (hh 1)) (hh 2)
    have t2 : 0 ≤ h 0 * c12 ^ 2 := mul_nonneg (hh 0) (sq_nonneg _)
    have t3 : 0 ≤ h 1 * c02 ^ 2 := mul_nonneg (hh 1) (sq_nonneg _)
    have t4 : 0 ≤ h 2 * c01 ^ 2 := mul_nonneg (hh 2) (sq_nonneg _)
    have t5 : 0 ≤ 2 * c01 * c02 * c12 :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hc01) hc02) hc12
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg t1 t2) t3) t4) t5
  · intro hh hc01 hc02 hc12
    dsimp only [gb6KahlerCritical]
    have t1 : h 0 * h 1 * h 2 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos (hh 0) (hh 1)) (hh 2)
    have t2 : h 0 * c12 ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hh 0) (sq_nonneg _)
    have t3 : h 1 * c02 ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hh 1) (sq_nonneg _)
    have t4 : h 2 * c01 ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hh 2) (sq_nonneg _)
    have t5 : 2 * c01 * c02 * c12 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos zero_le_two hc01) hc02)
        hc12
    exact add_nonpos (add_nonpos (add_nonpos (add_nonpos t1 t2) t3) t4) t5

private theorem part4_parity {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (m : ℕ) :
    (2 ∣ m → ((-1 : F) ^ m = 1)) ∧ (¬ 2 ∣ m → ((-1 : F) ^ m = -1)) := by
  constructor
  · rintro ⟨k, rfl⟩
    rw [pow_mul, neg_one_sq, one_pow]
  · intro hnd
    have hodd : m % 2 = 1 := by omega
    have hm : m = 2 * (m / 2) + 1 := by omega
    rw [hm, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]

private theorem part4_witness {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    ∃ lp lm b : Fin 3 → F, gb4 (diag3 lp) (diag3 lm) (diag3 b) < 0 := by
  refine ⟨fun _ => 0, fun _ => 0, fun i => if i = 0 then (1 : F) else 0, ?_⟩
  dsimp only [gb4]
  rw [diag3_frobSq3, diag3_frobSq3]
  have h10 : (if (1 : Fin 3) = 0 then (1 : F) else 0) = 0 := if_neg (by decide)
  have h20 : (if (2 : Fin 3) = 0 then (1 : F) else 0) = 0 := if_neg (by decide)
  rw [if_pos rfl, h10, h20]
  simp [neg_lt_zero.mpr (zero_lt_two (α := F))]

end Part1To4

end OMA.P_mo_446227

theorem OMA.solution : type_of% @OMA.S_mo_446227.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _ _ _ Ap Am B h3 htr
    exact OMA.P_mo_446227.part1_decomp Ap Am B h3 htr
  · intro F _ _ _ Ap Am h3 htr
    exact OMA.P_mo_446227.part1_einstein Ap Am h3 htr
  · intro F _ _ _ lp lm b _
    exact OMA.P_mo_446227.part2_bishop_goldberg_1_1 lp lm b
  · intro F _ _ _ h c01 c02 c12
    exact OMA.P_mo_446227.part3_gray_6d h c01 c02 c12
  · intro F _ _ _ m
    exact OMA.P_mo_446227.part4_parity m
  · intro F _ _ _
    exact OMA.P_mo_446227.part4_witness
