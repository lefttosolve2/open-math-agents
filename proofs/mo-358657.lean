import OMAStatements.S_mo_358657

/-!
Disproof of MathOverflow 358657 (OMA.S_mo_358657.main).
Credit: @thechendev-tech

We construct two strictly simple 11-gons P and Q = P ∘ pi on the same 11-point set
in Q(sqrt 5)^2 (an affine sheared pentagram together with its center, scaled by 4 so
all coordinates lie in Z[sqrt 5]).

All 55 vertex pairs determine only 10 distinct slopes mod pi. At every critical rotation
for each of the 10 slopes, the transition permutation sp_k * sm_k⁻¹ commutes with the
involution pi, hence reprSet P = reprSet Q. However, the ratio of maximum to minimum
squared edge length is strictly less than 93 / 11 < 8.5 for P and strictly greater than
158 / 10 = 15.8 for Q, so P and Q are not similar polygons.
-/

namespace OMA.P_mo_358657

open OMA.S_mo_358657

/-! ### Exact arithmetic in Z[sqrt 5] -/

private abbrev Z5 := ℤ × ℤ

private noncomputable def Z5.val (z : Z5) : ℝ :=
  (z.1 : ℝ) + (z.2 : ℝ) * Real.sqrt 5

private def Z5.add (x y : Z5) : Z5 := (x.1 + y.1, x.2 + y.2)
private def Z5.sub (x y : Z5) : Z5 := (x.1 - y.1, x.2 - y.2)
private def Z5.neg (x : Z5) : Z5 := (-x.1, -x.2)
private def Z5.mul (x y : Z5) : Z5 := (x.1 * y.1 + 5 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
private def Z5.ofInt (n : ℤ) : Z5 := (n, 0)

private def Z5.isZero (z : Z5) : Bool := z.1 == 0 && z.2 == 0

private def Z5.isPos (z : Z5) : Bool :=
  if 0 ≤ z.1 then
    if 0 ≤ z.2 then decide (0 < z.1) || decide (0 < z.2)
    else decide (5 * z.2 * z.2 < z.1 * z.1)
  else
    if 0 ≤ z.2 then decide (z.1 * z.1 < 5 * z.2 * z.2)
    else false

private def Z5.isNeg (z : Z5) : Bool := Z5.isPos (Z5.neg z)
private def Z5.isNeZero (z : Z5) : Bool := Z5.isPos z || Z5.isNeg z

private lemma Z5.val_add (x y : Z5) : (Z5.add x y).val = x.val + y.val := by
  simp only [Z5.add, Z5.val, Int.cast_add]; ring

private lemma Z5.val_sub (x y : Z5) : (Z5.sub x y).val = x.val - y.val := by
  simp only [Z5.sub, Z5.val, Int.cast_sub]; ring

private lemma Z5.val_neg (x : Z5) : (Z5.neg x).val = -x.val := by
  simp only [Z5.neg, Z5.val, Int.cast_neg]; ring

private lemma Z5.val_mul (x y : Z5) : (Z5.mul x y).val = x.val * y.val := by
  simp only [Z5.mul, Z5.val, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  linear_combination -(x.2 : ℝ) * (y.2 : ℝ) * h5

private lemma Z5.val_ofInt (n : ℤ) : (Z5.ofInt n).val = (n : ℝ) := by
  simp [Z5.ofInt, Z5.val]

private lemma Z5.val_eq_zero_of_isZero {z : Z5} (h : z.isZero = true) : z.val = 0 := by
  simp only [Z5.isZero, Bool.and_eq_true, beq_iff_eq] at h
  simp [Z5.val, h.1, h.2]

private lemma Z5.val_pos_of_isPos {z : Z5} (h : z.isPos = true) : 0 < z.val := by
  rcases z with ⟨a, b⟩
  simp only [Z5.val]
  have hs_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  unfold Z5.isPos at h
  by_cases ha : 0 ≤ a
  · rw [if_pos ha] at h
    by_cases hb : 0 ≤ b
    · rw [if_pos hb] at h
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      have hbR : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      rcases h with ha' | hb'
      · have : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha'
        nlinarith
      · have : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb'
        nlinarith
    · rw [if_neg hb] at h
      simp only [decide_eq_true_eq] at h
      have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      have hbR : (b : ℝ) < 0 := by exact_mod_cast (Int.not_le.mp hb)
      have hsq : 5 * (b : ℝ) * (b : ℝ) < (a : ℝ) * (a : ℝ) := by exact_mod_cast h
      nlinarith
  · rw [if_neg ha] at h
    by_cases hb : 0 ≤ b
    · rw [if_pos hb] at h
      simp only [decide_eq_true_eq] at h
      have haR : (a : ℝ) < 0 := by exact_mod_cast (Int.not_le.mp ha)
      have hbR : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      have hsq : (a : ℝ) * (a : ℝ) < 5 * (b : ℝ) * (b : ℝ) := by exact_mod_cast h
      have hprod : ((b : ℝ) * Real.sqrt 5 + (a : ℝ)) * ((b : ℝ) * Real.sqrt 5 - (a : ℝ)) =
          5 * (b : ℝ) * (b : ℝ) - (a : ℝ) * (a : ℝ) := by
        linear_combination (b : ℝ) ^ 2 * hs_sq
      have hdiff : 0 < (b : ℝ) * Real.sqrt 5 - (a : ℝ) := by nlinarith
      nlinarith
    · rw [if_neg hb] at h
      simp at h

private lemma Z5.val_neg_of_isNeg {z : Z5} (h : z.isNeg = true) : z.val < 0 := by
  have h' : 0 < (Z5.neg z).val := Z5.val_pos_of_isPos h
  rw [Z5.val_neg] at h'
  linarith

private lemma Z5.val_ne_zero_of_isNeZero {z : Z5} (h : z.isNeZero = true) : z.val ≠ 0 := by
  simp only [Z5.isNeZero, Bool.or_eq_true] at h
  rcases h with hp | hn
  · exact ne_of_gt (Z5.val_pos_of_isPos hp)
  · exact ne_of_lt (Z5.val_neg_of_isNeg hn)

/-! ### Planar geometry over Z[sqrt 5] -/

private abbrev Pt5 := Z5 × Z5

private noncomputable def Pt5.val (p : Pt5) : ℝ × ℝ := (p.1.val, p.2.val)

private def orient5 (a b c : Pt5) : Z5 :=
  Z5.sub (Z5.mul (Z5.sub b.1 a.1) (Z5.sub c.2 a.2))
         (Z5.mul (Z5.sub b.2 a.2) (Z5.sub c.1 a.1))

private lemma orient5_val (a b c : Pt5) :
    (orient5 a b c).val = orient a.val b.val c.val := by
  simp only [orient5, orient, Pt5.val, Z5.val_sub, Z5.val_mul]

private def dot5 (u v : Pt5) : Z5 :=
  Z5.add (Z5.mul u.1 v.1) (Z5.mul u.2 v.2)

private lemma dot5_val (u v : Pt5) :
    (dot5 u v).val = u.val.1 * v.val.1 + u.val.2 * v.val.2 := by
  simp only [dot5, Pt5.val, Z5.val_add, Z5.val_mul]

private def cross5 (u v : Pt5) : Z5 :=
  Z5.sub (Z5.mul u.1 v.2) (Z5.mul u.2 v.1)

private lemma cross5_val (u v : Pt5) :
    (cross5 u v).val = u.val.1 * v.val.2 - u.val.2 * v.val.1 := by
  simp only [cross5, Pt5.val, Z5.val_sub, Z5.val_mul]

private def distSq (a b : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2

private def distSq5 (a b : Pt5) : Z5 :=
  Z5.add (Z5.mul (Z5.sub b.1 a.1) (Z5.sub b.1 a.1))
         (Z5.mul (Z5.sub b.2 a.2) (Z5.sub b.2 a.2))

private lemma distSq5_val (a b : Pt5) :
    (distSq5 a b).val = distSq a.val b.val := by
  simp only [distSq5, distSq, Pt5.val, Z5.val_add, Z5.val_mul, Z5.val_sub]
  ring

/-! ### Segment disjointness via affine separation -/

private lemma disjoint_segment_of_affine (α β γ : ℝ) (a b c d : ℝ × ℝ)
    (ha : α * a.1 + β * a.2 + γ ≤ 0) (hb : α * b.1 + β * b.2 + γ ≤ 0)
    (hc : 0 < α * c.1 + β * c.2 + γ) (hd : 0 < α * d.1 + β * d.2 + γ) :
    Disjoint (segment ℝ a b) (segment ℝ c d) := by
  rw [Set.disjoint_left]
  intro x hxab hxcd
  rcases hxab with ⟨u, v, hu, hv, huv, rfl⟩
  rcases hxcd with ⟨u', v', hu', hv', huv', heq⟩
  have hx1 : (u • a + v • b).1 = u * a.1 + v * b.1 := by simp
  have hx2 : (u • a + v • b).2 = u * a.2 + v * b.2 := by simp
  have hy1 : (u' • c + v' • d).1 = u' * c.1 + v' * d.1 := by simp
  have hy2 : (u' • c + v' • d).2 = u' * c.2 + v' * d.2 := by simp
  have h1 : u * a.1 + v * b.1 = u' * c.1 + v' * d.1 := by
    rw [← hx1, ← hy1, heq]
  have h2 : u * a.2 + v * b.2 = u' * c.2 + v' * d.2 := by
    rw [← hx2, ← hy2, heq]
  have hle : α * (u * a.1 + v * b.1) + β * (u * a.2 + v * b.2) + γ ≤ 0 := by
    have : α * (u * a.1 + v * b.1) + β * (u * a.2 + v * b.2) + γ =
        u * (α * a.1 + β * a.2 + γ) + v * (α * b.1 + β * b.2 + γ) := by
      linear_combination -γ * huv
    rw [this]; nlinarith
  have hgt : 0 < α * (u' * c.1 + v' * d.1) + β * (u' * c.2 + v' * d.2) + γ := by
    have : α * (u' * c.1 + v' * d.1) + β * (u' * c.2 + v' * d.2) + γ =
        u' * (α * c.1 + β * c.2 + γ) + v' * (α * d.1 + β * d.2 + γ) := by
      linear_combination -γ * huv'
    rw [this]
    have hcases : 0 < u' ∨ 0 < v' := by
      by_contra h
      push Not at h
      linarith
    rcases hcases with hu'_pos | hv'_pos
    · nlinarith
    · nlinarith
  rw [h1, h2] at hle
  linarith

private def sepSeg5 (a b c d : Pt5) : Bool :=
  (Z5.isPos (orient5 a b c) && Z5.isPos (orient5 a b d)) ||
  (Z5.isNeg (orient5 a b c) && Z5.isNeg (orient5 a b d)) ||
  (Z5.isPos (orient5 c d a) && Z5.isPos (orient5 c d b)) ||
  (Z5.isNeg (orient5 c d a) && Z5.isNeg (orient5 c d b)) ||
  (Z5.isPos (Z5.sub c.1 a.1) && Z5.isPos (Z5.sub d.1 a.1) &&
   Z5.isPos (Z5.sub c.1 b.1) && Z5.isPos (Z5.sub d.1 b.1)) ||
  (Z5.isPos (Z5.sub a.1 c.1) && Z5.isPos (Z5.sub b.1 c.1) &&
   Z5.isPos (Z5.sub a.1 d.1) && Z5.isPos (Z5.sub b.1 d.1)) ||
  (Z5.isPos (Z5.sub c.2 a.2) && Z5.isPos (Z5.sub d.2 a.2) &&
   Z5.isPos (Z5.sub c.2 b.2) && Z5.isPos (Z5.sub d.2 b.2)) ||
  (Z5.isPos (Z5.sub a.2 c.2) && Z5.isPos (Z5.sub b.2 c.2) &&
   Z5.isPos (Z5.sub a.2 d.2) && Z5.isPos (Z5.sub b.2 d.2))

private lemma disjoint_segment_of_sepSeg5 {a b c d : Pt5} (h : sepSeg5 a b c d = true) :
    Disjoint (segment ℝ a.val b.val) (segment ℝ c.val d.val) := by
  unfold sepSeg5 at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8)
  · have hc := Z5.val_pos_of_isPos h1.1
    have hd := Z5.val_pos_of_isPos h1.2
    rw [orient5_val] at hc hd
    refine disjoint_segment_of_affine (-(b.val.2 - a.val.2)) (b.val.1 - a.val.1)
      (a.val.1 * (b.val.2 - a.val.2) - a.val.2 * (b.val.1 - a.val.1))
      a.val b.val c.val d.val ?_ ?_ ?_ ?_
    · linarith
    · linarith
    · unfold orient at hc; linarith
    · unfold orient at hd; linarith
  · have hc := Z5.val_neg_of_isNeg h2.1
    have hd := Z5.val_neg_of_isNeg h2.2
    rw [orient5_val] at hc hd
    refine disjoint_segment_of_affine (b.val.2 - a.val.2) (-(b.val.1 - a.val.1))
      (a.val.2 * (b.val.1 - a.val.1) - a.val.1 * (b.val.2 - a.val.2))
      a.val b.val c.val d.val ?_ ?_ ?_ ?_
    · linarith
    · linarith
    · unfold orient at hc; linarith
    · unfold orient at hd; linarith
  · have ha := Z5.val_pos_of_isPos h3.1
    have hb := Z5.val_pos_of_isPos h3.2
    rw [orient5_val] at ha hb
    refine (disjoint_segment_of_affine (-(d.val.2 - c.val.2)) (d.val.1 - c.val.1)
      (c.val.1 * (d.val.2 - c.val.2) - c.val.2 * (d.val.1 - c.val.1))
      c.val d.val a.val b.val ?_ ?_ ?_ ?_).symm
    · linarith
    · linarith
    · unfold orient at ha; linarith
    · unfold orient at hb; linarith
  · have ha := Z5.val_neg_of_isNeg h4.1
    have hb := Z5.val_neg_of_isNeg h4.2
    rw [orient5_val] at ha hb
    refine (disjoint_segment_of_affine (d.val.2 - c.val.2) (-(d.val.1 - c.val.1))
      (c.val.2 * (d.val.1 - c.val.1) - c.val.1 * (d.val.2 - c.val.2))
      c.val d.val a.val b.val ?_ ?_ ?_ ?_).symm
    · linarith
    · linarith
    · unfold orient at ha; linarith
    · unfold orient at hb; linarith
  · have hca := Z5.val_pos_of_isPos h5.1.1.1; rw [Z5.val_sub] at hca
    have hda := Z5.val_pos_of_isPos h5.1.1.2; rw [Z5.val_sub] at hda
    have hcb := Z5.val_pos_of_isPos h5.1.2; rw [Z5.val_sub] at hcb
    have hdb := Z5.val_pos_of_isPos h5.2; rw [Z5.val_sub] at hdb
    refine disjoint_segment_of_affine 1 0 (-max a.val.1 b.val.1)
      a.val b.val c.val d.val ?_ ?_ ?_ ?_
    · simp only [one_mul, zero_mul, add_zero]; linarith [le_max_left a.val.1 b.val.1]
    · simp only [one_mul, zero_mul, add_zero]; linarith [le_max_right a.val.1 b.val.1]
    · simp only [Pt5.val, one_mul, zero_mul, add_zero]; linarith [max_lt (sub_pos.mp hca) (sub_pos.mp hcb)]
    · simp only [Pt5.val, one_mul, zero_mul, add_zero]; linarith [max_lt (sub_pos.mp hda) (sub_pos.mp hdb)]
  · have hac := Z5.val_pos_of_isPos h6.1.1.1; rw [Z5.val_sub] at hac
    have hbc := Z5.val_pos_of_isPos h6.1.1.2; rw [Z5.val_sub] at hbc
    have had := Z5.val_pos_of_isPos h6.1.2; rw [Z5.val_sub] at had
    have hbd := Z5.val_pos_of_isPos h6.2; rw [Z5.val_sub] at hbd
    refine (disjoint_segment_of_affine 1 0 (-max c.val.1 d.val.1)
      c.val d.val a.val b.val ?_ ?_ ?_ ?_).symm
    · simp only [one_mul, zero_mul, add_zero]; linarith [le_max_left c.val.1 d.val.1]
    · simp only [one_mul, zero_mul, add_zero]; linarith [le_max_right c.val.1 d.val.1]
    · simp only [Pt5.val, one_mul, zero_mul, add_zero]; linarith [max_lt (sub_pos.mp hac) (sub_pos.mp had)]
    · simp only [Pt5.val, one_mul, zero_mul, add_zero]; linarith [max_lt (sub_pos.mp hbc) (sub_pos.mp hbd)]
  · have hca := Z5.val_pos_of_isPos h7.1.1.1; rw [Z5.val_sub] at hca
    have hda := Z5.val_pos_of_isPos h7.1.1.2; rw [Z5.val_sub] at hda
    have hcb := Z5.val_pos_of_isPos h7.1.2; rw [Z5.val_sub] at hcb
    have hdb := Z5.val_pos_of_isPos h7.2; rw [Z5.val_sub] at hdb
    refine disjoint_segment_of_affine 0 1 (-max a.val.2 b.val.2)
      a.val b.val c.val d.val ?_ ?_ ?_ ?_
    · simp only [zero_mul, one_mul, zero_add]; linarith [le_max_left a.val.2 b.val.2]
    · simp only [zero_mul, one_mul, zero_add]; linarith [le_max_right a.val.2 b.val.2]
    · simp only [Pt5.val, zero_mul, one_mul, zero_add]; linarith [max_lt (sub_pos.mp hca) (sub_pos.mp hcb)]
    · simp only [Pt5.val, zero_mul, one_mul, zero_add]; linarith [max_lt (sub_pos.mp hda) (sub_pos.mp hdb)]
  · have hac := Z5.val_pos_of_isPos h8.1.1.1; rw [Z5.val_sub] at hac
    have hbc := Z5.val_pos_of_isPos h8.1.1.2; rw [Z5.val_sub] at hbc
    have had := Z5.val_pos_of_isPos h8.1.2; rw [Z5.val_sub] at had
    have hbd := Z5.val_pos_of_isPos h8.2; rw [Z5.val_sub] at hbd
    refine (disjoint_segment_of_affine 0 1 (-max c.val.2 d.val.2)
      c.val d.val a.val b.val ?_ ?_ ?_ ?_).symm
    · simp only [zero_mul, one_mul, zero_add]; linarith [le_max_left c.val.2 d.val.2]
    · simp only [zero_mul, one_mul, zero_add]; linarith [le_max_right c.val.2 d.val.2]
    · simp only [Pt5.val, zero_mul, one_mul, zero_add]; linarith [max_lt (sub_pos.mp hac) (sub_pos.mp had)]
    · simp only [Pt5.val, zero_mul, one_mul, zero_add]; linarith [max_lt (sub_pos.mp hbc) (sub_pos.mp hbd)]

/-! ### The 11-vertex counterexample polygons P and Q -/

private def P5 (i : Fin 11) : Pt5 :=
  match i.1 with
  | 0 => ((8, 0), (0, 0))
  | 1 => ((0, 0), (0, 0))
  | 2 => ((-40, 20), (-8, 4))
  | 3 => ((12, 0), (4, 0))
  | 4 => ((34, -14), (6, -2))
  | 5 => ((-14, 6), (-2, 2))
  | 6 => ((-12, 4), (0, 0))
  | 7 => ((10, -10), (2, -2))
  | 8 => ((-18, 6), (-6, 2))
  | 9 => ((-16, 4), (-4, 0))
  | _ => ((36, -16), (8, -4))

private def piFun (i : Fin 11) : Fin 11 :=
  match i.1 with
  | 0 => 6
  | 1 => 1
  | 2 => 7
  | 3 => 8
  | 4 => 9
  | 5 => 10
  | 6 => 0
  | 7 => 2
  | 8 => 3
  | 9 => 4
  | _ => 5

private lemma piFun_invol : ∀ i : Fin 11, piFun (piFun i) = i := by decide

private def piPerm : Equiv.Perm (Fin 11) :=
  ⟨piFun, piFun, piFun_invol, piFun_invol⟩

private def Q5 (i : Fin 11) : Pt5 := P5 (piPerm i)

private noncomputable def P (i : Fin 11) : ℝ × ℝ := (P5 i).val
private noncomputable def Q (i : Fin 11) : ℝ × ℝ := (Q5 i).val

private lemma Q_eq_P_comp (i : Fin 11) : Q i = P (piPerm i) := rfl

private lemma P5_x_distinct :
    ∀ i j : Fin 11, i ≠ j → Z5.isNeZero (Z5.sub (P5 j).1 (P5 i).1) = true := by
  decide

private lemma P5_orient_ne :
    ∀ i : Fin 11, Z5.isNeZero (orient5 (P5 (prevIdx i)) (P5 i) (P5 (nextIdx i))) = true := by
  decide

private lemma Q5_orient_ne :
    ∀ i : Fin 11, Z5.isNeZero (orient5 (Q5 (prevIdx i)) (Q5 i) (Q5 (nextIdx i))) = true := by
  decide

private lemma P5_sep :
    ∀ i j : Fin 11, i ≠ j → nextIdx i ≠ j → nextIdx j ≠ i →
      sepSeg5 (P5 i) (P5 (nextIdx i)) (P5 j) (P5 (nextIdx j)) = true := by
  decide

private lemma Q5_sep :
    ∀ i j : Fin 11, i ≠ j → nextIdx i ≠ j → nextIdx j ≠ i →
      sepSeg5 (Q5 i) (Q5 (nextIdx i)) (Q5 j) (Q5 (nextIdx j)) = true := by
  decide

private lemma P_x_injective : Function.Injective (fun i => (P i).1) := by
  intro i j hij
  by_contra hne
  have hne0 := Z5.val_ne_zero_of_isNeZero (P5_x_distinct i j hne)
  rw [Z5.val_sub] at hne0
  exact hne0 (sub_eq_zero.mpr hij.symm)

private lemma Q_x_injective : Function.Injective (fun i => (Q i).1) := by
  intro i j hij
  exact piPerm.injective (P_x_injective hij)

private lemma P_inP : InP P := by
  refine ⟨⟨by omega, ?_, ?_, ?_⟩, P_x_injective⟩
  · intro i j hij
    exact P_x_injective (congrArg Prod.fst hij)
  · intro i
    have h := Z5.val_ne_zero_of_isNeZero (P5_orient_ne i)
    rwa [orient5_val] at h
  · intro i j h1 h2 h3
    exact disjoint_segment_of_sepSeg5 (P5_sep i j h1 h2 h3)

private lemma Q_inP : InP Q := by
  refine ⟨⟨by omega, ?_, ?_, ?_⟩, Q_x_injective⟩
  · intro i j hij
    exact Q_x_injective (congrArg Prod.fst hij)
  · intro i
    have h := Z5.val_ne_zero_of_isNeZero (Q5_orient_ne i)
    rwa [orient5_val] at h
  · intro i j h1 h2 h3
    exact disjoint_segment_of_sepSeg5 (Q5_sep i j h1 h2 h3)

/-! ### The 10 critical slopes and their transition permutations -/

private def slopeVec (k : Fin 10) : Pt5 :=
  match k.1 with
  | 0 => ((0, 0), (-8, 0))
  | 1 => ((8, -4), (-48, 20))
  | 2 => ((-4, 0), (4, 0))
  | 3 => ((-2, 2), (2, -10))
  | 4 => ((4, 0), (-24, 4))
  | 5 => ((8, -4), (-40, 20))
  | 6 => ((-4, 0), (12, 0))
  | 7 => ((-6, 2), (34, -14))
  | 8 => ((2, -2), (-14, 6))
  | _ => ((-12, 4), (52, -20))

private def smFun (k : Fin 10) (i : Fin 11) : Fin 11 :=
  match k.1 with
  | 0 => match i.1 with
    | 0 => 3 | 1 => 5 | 2 => 4 | 3 => 2 | 4 => 6 | 5 => 1 | 6 => 0 | 7 => 10 | 8 => 8 | 9 => 7 | _ => 9
  | 1 => match i.1 with
    | 0 => 3 | 1 => 5 | 2 => 4 | 3 => 2 | 4 => 0 | 5 => 1 | 6 => 6 | 7 => 10 | 8 => 8 | 9 => 7 | _ => 9
  | 2 => match i.1 with
    | 0 => 3 | 1 => 0 | 2 => 2 | 3 => 4 | 4 => 10 | 5 => 1 | 6 => 5 | 7 => 6 | 8 => 8 | 9 => 9 | _ => 7
  | 3 => match i.1 with
    | 0 => 5 | 1 => 3 | 2 => 4 | 3 => 6 | 4 => 2 | 5 => 1 | 6 => 7 | 7 => 8 | 8 => 10 | 9 => 0 | _ => 9
  | 4 => match i.1 with
    | 0 => 5 | 1 => 7 | 2 => 6 | 3 => 4 | 4 => 3 | 5 => 1 | 6 => 8 | 7 => 2 | 8 => 10 | 9 => 9 | _ => 0
  | 5 => match i.1 with
    | 0 => 9 | 1 => 0 | 2 => 10 | 3 => 8 | 4 => 2 | 5 => 1 | 6 => 7 | 7 => 6 | 8 => 4 | 9 => 3 | _ => 5
  | 6 => match i.1 with
    | 0 => 0 | 1 => 9 | 2 => 10 | 3 => 2 | 4 => 3 | 5 => 1 | 6 => 8 | 7 => 4 | 8 => 6 | 9 => 7 | _ => 5
  | 7 => match i.1 with
    | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 10 | 4 => 4 | 5 => 1 | 6 => 9 | 7 => 8 | 8 => 6 | 9 => 5 | _ => 7
  | 8 => match i.1 with
    | 0 => 3 | 1 => 0 | 2 => 2 | 3 => 4 | 4 => 5 | 5 => 1 | 6 => 10 | 7 => 6 | 8 => 8 | 9 => 9 | _ => 7
  | _ => match i.1 with
    | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 10 | 4 => 9 | 5 => 1 | 6 => 4 | 7 => 8 | 8 => 6 | 9 => 5 | _ => 7

private def spFun (k : Fin 10) (i : Fin 11) : Fin 11 :=
  match k.1 with
  | 0 => match i.1 with
    | 0 => 3 | 1 => 5 | 2 => 4 | 3 => 2 | 4 => 0 | 5 => 1 | 6 => 6 | 7 => 10 | 8 => 8 | 9 => 7 | _ => 9
  | 1 => match i.1 with
    | 0 => 3 | 1 => 0 | 2 => 2 | 3 => 4 | 4 => 5 | 5 => 1 | 6 => 10 | 7 => 6 | 8 => 8 | 9 => 9 | _ => 7
  | 2 => match i.1 with
    | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 10 | 4 => 4 | 5 => 1 | 6 => 9 | 7 => 8 | 8 => 6 | 9 => 5 | _ => 7
  | 3 => match i.1 with
    | 0 => 3 | 1 => 5 | 2 => 4 | 3 => 2 | 4 => 6 | 5 => 1 | 6 => 0 | 7 => 10 | 8 => 8 | 9 => 7 | _ => 9
  | 4 => match i.1 with
    | 0 => 5 | 1 => 3 | 2 => 4 | 3 => 6 | 4 => 7 | 5 => 1 | 6 => 2 | 7 => 8 | 8 => 10 | 9 => 0 | _ => 9
  | 5 => match i.1 with
    | 0 => 9 | 1 => 0 | 2 => 10 | 3 => 8 | 4 => 7 | 5 => 1 | 6 => 2 | 7 => 6 | 8 => 4 | 9 => 3 | _ => 5
  | 6 => match i.1 with
    | 0 => 0 | 1 => 9 | 2 => 10 | 3 => 2 | 4 => 8 | 5 => 1 | 6 => 3 | 7 => 4 | 8 => 6 | 9 => 7 | _ => 5
  | 7 => match i.1 with
    | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 10 | 4 => 9 | 5 => 1 | 6 => 4 | 7 => 8 | 8 => 6 | 9 => 5 | _ => 7
  | 8 => match i.1 with
    | 0 => 3 | 1 => 0 | 2 => 2 | 3 => 4 | 4 => 10 | 5 => 1 | 6 => 5 | 7 => 6 | 8 => 8 | 9 => 9 | _ => 7
  | _ => match i.1 with
    | 0 => 0 | 1 => 9 | 2 => 10 | 3 => 2 | 4 => 3 | 5 => 1 | 6 => 8 | 7 => 4 | 8 => 6 | 9 => 7 | _ => 5

private def findPre11 (f : Fin 11 → Fin 11) (y : Fin 11) : Fin 11 :=
  if f 0 = y then 0
  else if f 1 = y then 1
  else if f 2 = y then 2
  else if f 3 = y then 3
  else if f 4 = y then 4
  else if f 5 = y then 5
  else if f 6 = y then 6
  else if f 7 = y then 7
  else if f 8 = y then 8
  else if f 9 = y then 9
  else 10

private lemma smFun_left_inv : ∀ k : Fin 10, ∀ i : Fin 11, findPre11 (smFun k) (smFun k i) = i := by
  decide

private lemma smFun_right_inv : ∀ k : Fin 10, ∀ i : Fin 11, smFun k (findPre11 (smFun k) i) = i := by
  decide

private lemma spFun_left_inv : ∀ k : Fin 10, ∀ i : Fin 11, findPre11 (spFun k) (spFun k i) = i := by
  decide

private lemma spFun_right_inv : ∀ k : Fin 10, ∀ i : Fin 11, spFun k (findPre11 (spFun k) i) = i := by
  decide

private def smPerm (k : Fin 10) : Equiv.Perm (Fin 11) :=
  ⟨smFun k, findPre11 (smFun k), smFun_left_inv k, smFun_right_inv k⟩

private def spPerm (k : Fin 10) : Equiv.Perm (Fin 11) :=
  ⟨spFun k, findPre11 (spFun k), spFun_left_inv k, spFun_right_inv k⟩

private def revFun (i : Fin 11) : Fin 11 := ⟨10 - i.1, by omega⟩

private lemma revFun_invol : ∀ i : Fin 11, revFun (revFun i) = i := by decide

private def revPerm : Equiv.Perm (Fin 11) :=
  ⟨revFun, revFun, revFun_invol, revFun_invol⟩

private lemma slope_covers_pairs :
    ∀ i j : Fin 11, i ≠ j →
      ∃ k : Fin 10,
        Z5.isZero (dot5 (Z5.sub (P5 j).1 (P5 i).1, Z5.sub (P5 j).2 (P5 i).2) (slopeVec k)) = true := by
  decide

private lemma slopeVec_ne_zero :
    ∀ k : Fin 10,
      Z5.isPos (dot5 (slopeVec k) (slopeVec k)) = true := by
  decide

private def xProj5 (k : Fin 10) (i : Fin 11) : Z5 := dot5 (P5 i) (slopeVec k)
private def yProj5 (k : Fin 10) (i : Fin 11) : Z5 := cross5 (slopeVec k) (P5 i)

private lemma sm_ordered_check :
    ∀ k : Fin 10, ∀ a : Fin 10,
      let i := smFun k ⟨a.1, by omega⟩
      let j := smFun k ⟨a.1 + 1, by omega⟩
      let dx := Z5.sub (xProj5 k j) (xProj5 k i)
      let dy := Z5.sub (yProj5 k j) (yProj5 k i)
      ((Z5.isPos dx && Z5.isPos (Z5.add (Z5.mul (Z5.ofInt 200) dx) dy)) ||
       (Z5.isZero dx && Z5.isPos dy)) = true := by
  decide

private lemma sp_ordered_check :
    ∀ k : Fin 10, ∀ a : Fin 10,
      let i := spFun k ⟨a.1, by omega⟩
      let j := spFun k ⟨a.1 + 1, by omega⟩
      let dx := Z5.sub (xProj5 k j) (xProj5 k i)
      let dy := Z5.sub (yProj5 k j) (yProj5 k i)
      ((Z5.isPos dx && Z5.isPos (Z5.sub (Z5.mul (Z5.ofInt 200) dx) dy)) ||
       (Z5.isZero dx && Z5.isNeg dy)) = true := by
  decide

private lemma trans_comm_pi_fun :
    ∀ k : Fin 10, ∀ x : Fin 11,
      piFun (spFun k (findPre11 (smFun k) (piFun x))) =
        spFun k (findPre11 (smFun k) x) := by
  decide

private lemma trans_comm_pi (k : Fin 10) :
    piPerm * (spPerm k * (smPerm k)⁻¹) * piPerm⁻¹ = spPerm k * (smPerm k)⁻¹ := by
  apply Equiv.ext
  intro x
  exact trans_comm_pi_fun k x

/-! ### Representation set invariance under pi -/

private lemma rot_add_fst (τ θ : Real.Angle) (p : ℝ × ℝ) :
    (rot (τ + θ) p).1 = (rot τ p).1 * Real.Angle.cos θ - (rot τ p).2 * Real.Angle.sin θ := by
  simp only [rot, Real.Angle.cos_add, Real.Angle.sin_add]
  ring

private lemma rot_sub_fst (τ θ : Real.Angle) (p : ℝ × ℝ) :
    (rot (τ - θ) p).1 = (rot τ p).1 * Real.Angle.cos θ + (rot τ p).2 * Real.Angle.sin θ := by
  rw [sub_eq_add_neg, rot_add_fst, Real.Angle.cos_neg, Real.Angle.sin_neg]
  ring

private lemma isXOrder_unique {n : ℕ} {f : Fin n → ℝ × ℝ} {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (h1 : IsXOrder f σ₁) (h2 : IsXOrder f σ₂) : σ₁ = σ₂ := by
  set τ : Equiv.Perm (Fin n) := σ₁⁻¹ * σ₂
  have hinv_app : ∀ x : Fin n, τ (τ⁻¹ x) = x := by
    intro x
    rw [Equiv.Perm.inv_def]
    exact τ.apply_symm_apply x
  have hmono : ∀ a b : Fin n, a < b → τ a < τ b := by
    intro a b hab
    by_contra hle
    have hle' : τ b ≤ τ a := le_of_not_gt hle
    have hlt2 : (f (σ₂ a)).1 < (f (σ₂ b)).1 := h2 a b hab
    have hrew : ∀ x : Fin n, σ₁ (τ x) = σ₂ x := by
      intro x; dsimp only [τ]; simp [Equiv.Perm.mul_apply]
    rcases eq_or_lt_of_le hle' with heq | hlt
    · have : b = a := τ.injective heq
      exact ne_of_lt hab this.symm
    · have hlt1 : (f (σ₁ (τ b))).1 < (f (σ₁ (τ a))).1 := h1 _ _ hlt
      rw [hrew, hrew] at hlt1
      linarith
  have hle_self : ∀ (g : Equiv.Perm (Fin n)), (∀ a b : Fin n, a < b → g a < g b) →
      ∀ i : Fin n, i ≤ g i := by
    intro g hg i
    rcases i with ⟨m, hm⟩
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hm' : m < n := by omega
      have h1' : (⟨m, hm'⟩ : Fin n) ≤ g ⟨m, hm'⟩ := ih hm'
      have h2' : g ⟨m, hm'⟩ < g ⟨m + 1, hm⟩ := hg ⟨m, hm'⟩ ⟨m + 1, hm⟩ (by simp [Fin.lt_def])
      change m + 1 ≤ (g ⟨m + 1, hm⟩).1
      have : m ≤ (g ⟨m, hm'⟩).1 := h1'
      have : (g ⟨m, hm'⟩).1 < (g ⟨m + 1, hm⟩).1 := h2'
      omega
  have hmono_inv : ∀ a b : Fin n, a < b → τ⁻¹ a < τ⁻¹ b := by
    intro a b hab
    by_contra hle
    have hle' : τ⁻¹ b ≤ τ⁻¹ a := le_of_not_gt hle
    rcases eq_or_lt_of_le hle' with heq | hlt
    · exact ne_of_lt hab (τ⁻¹.injective heq).symm
    · have := hmono _ _ hlt
      rw [hinv_app, hinv_app] at this
      exact not_lt_of_gt hab this
  have hτ_eq : τ = 1 := by
    ext i
    have hle1 : i ≤ τ i := hle_self _ hmono i
    have hle2 : i ≤ τ⁻¹ i := hle_self _ hmono_inv i
    have hle3 : τ i ≤ i := by
      rcases eq_or_lt_of_le hle2 with heq | hlt
      · have : τ i = τ (τ⁻¹ i) := congrArg τ heq
        rw [hinv_app] at this
        exact le_of_eq this
      · have := hmono _ _ hlt
        rw [hinv_app] at this
        exact le_of_lt this
    exact le_antisymm hle3 hle1
  have : σ₁ * τ = σ₁ * 1 := congrArg (σ₁ * ·) hτ_eq
  dsimp only [τ] at this
  simpa using this.symm

private lemma strictMono_of_lt_succ {n : ℕ} {f : Fin n → ℝ}
    (h : ∀ a : ℕ, (ha : a + 1 < n) → f ⟨a, by omega⟩ < f ⟨a + 1, ha⟩) :
    ∀ i j : Fin n, i < j → f i < f j := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab
  change a < b at hab
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hab) with hlt | heq
    · exact lt_trans (ih (by omega) hlt) (h b hb)
    · subst heq
      exact h a hb

private lemma mem_reprSet_Q_iff (τ : Real.Angle) (σ : Equiv.Perm (Fin 11)) :
    (τ, σ) ∈ reprSet Q ↔ (τ, piPerm * σ * piPerm⁻¹) ∈ reprSet P := by
  constructor
  · rintro ⟨hni, ε, hε, hδ⟩
    refine ⟨?_, ε, hε, ?_⟩
    · intro hinj
      apply hni
      intro i j hij
      exact piPerm.injective (hinj hij)
    · intro δ hδ0 hδε
      obtain ⟨σm, σp, hm, hp, hσ⟩ := hδ δ hδ0 hδε
      refine ⟨piPerm * σm, piPerm * σp, ?_, ?_, ?_⟩
      · intro i j hij; exact hm i j hij
      · intro i j hij; exact hp i j hij
      · dsimp only at hσ ⊢
        rw [hσ]; group
  · rintro ⟨hni, ε, hε, hδ⟩
    refine ⟨?_, ε, hε, ?_⟩
    · intro hinj
      apply hni
      intro i j hij
      have := hinj (show (rot τ (Q (piPerm⁻¹ i))).1 = (rot τ (Q (piPerm⁻¹ j))).1 by
        simpa [Q_eq_P_comp] using hij)
      exact piPerm⁻¹.injective this
    · intro δ hδ0 hδε
      obtain ⟨σm, σp, hm, hp, hσ⟩ := hδ δ hδ0 hδε
      refine ⟨piPerm⁻¹ * σm, piPerm⁻¹ * σp, ?_, ?_, ?_⟩
      · intro i j hij
        simpa [Q_eq_P_comp, Equiv.Perm.mul_apply] using hm i j hij
      · intro i j hij
        simpa [Q_eq_P_comp, Equiv.Perm.mul_apply] using hp i j hij
      · dsimp only at hσ ⊢
        have h1 : σ = piPerm⁻¹ * (piPerm * σ * piPerm⁻¹) * piPerm := by group
        rw [h1, hσ]; group

private lemma reprSet_P_comm (τ : Real.Angle) (σ : Equiv.Perm (Fin 11))
    (h : (τ, σ) ∈ reprSet P) : piPerm * σ * piPerm⁻¹ = σ := by
  rcases h with ⟨hni, ε, hε, hδ⟩
  have hex : ∃ i j : Fin 11, i ≠ j ∧ (rot τ (P i)).1 = (rot τ (P j)).1 := by
    by_contra hall
    push Not at hall
    apply hni
    intro i j hij
    by_contra hne
    exact hall i j hne hij
  obtain ⟨i₀, j₀, hne, hxeq⟩ := hex
  obtain ⟨k, hdot0⟩ := slope_covers_pairs i₀ j₀ hne
  have hdotR : ((P j₀).1 - (P i₀).1) * (slopeVec k).val.1 +
      ((P j₀).2 - (P i₀).2) * (slopeVec k).val.2 = 0 := by
    have := Z5.val_eq_zero_of_isZero hdot0
    rw [dot5_val] at this
    simpa [P, Pt5.val, Z5.val_sub] using this
  have hdx_ne : (P j₀).1 - (P i₀).1 ≠ 0 := by
    intro h0
    exact hne (P_x_injective (sub_eq_zero.mp h0).symm)
  set c := Real.Angle.cos τ
  set s := Real.Angle.sin τ
  have hv_dot : ((P j₀).1 - (P i₀).1) * c + ((P j₀).2 - (P i₀).2) * (-s) = 0 := by
    simp only [rot] at hxeq
    linarith
  set u1 := (slopeVec k).val.1
  set u2 := (slopeVec k).val.2
  have hdet : c * u2 - (-s) * u1 = 0 := by
    have hmul : ((P j₀).1 - (P i₀).1) * (c * u2 - (-s) * u1) = 0 := by
      have : ((P j₀).1 - (P i₀).1) * (c * u2 - (-s) * u1) =
          (((P j₀).1 - (P i₀).1) * c + ((P j₀).2 - (P i₀).2) * (-s)) * u2 -
          (((P j₀).1 - (P i₀).1) * u1 + ((P j₀).2 - (P i₀).2) * u2) * (-s) := by ring
      rw [this, hv_dot, hdotR]; ring
    exact (mul_eq_zero.mp hmul).resolve_left hdx_ne
  have hnorm_pos : 0 < u1 * u1 + u2 * u2 := by
    have := Z5.val_pos_of_isPos (slopeVec_ne_zero k)
    rwa [dot5_val] at this
  set r := (c * u1 + (-s) * u2) / (u1 * u1 + u2 * u2)
  have hne_n : u1 * u1 + u2 * u2 ≠ 0 := ne_of_gt hnorm_pos
  have hc_eq : c = r * u1 := by
    apply mul_right_cancel₀ hne_n
    have hru : r * u1 * (u1 * u1 + u2 * u2) = (c * u1 + -s * u2) * u1 := by
      dsimp only [r]
      rw [mul_right_comm, div_mul_cancel₀ _ hne_n]
    rw [hru]
    linear_combination u2 * hdet
  have hs_eq : -s = r * u2 := by
    apply mul_right_cancel₀ hne_n
    have hru : r * u2 * (u1 * u1 + u2 * u2) = (c * u1 + -s * u2) * u2 := by
      dsimp only [r]
      rw [mul_right_comm, div_mul_cancel₀ _ hne_n]
    rw [hru]
    linear_combination -u1 * hdet
  have hcs_sq : c ^ 2 + s ^ 2 = 1 := Real.Angle.cos_sq_add_sin_sq τ
  have hr_ne : r ≠ 0 := by
    intro hr0
    rw [hr0, zero_mul] at hc_eq hs_eq
    have hs0 : s = 0 := by linarith
    rw [hc_eq, hs0] at hcs_sq
    norm_num at hcs_sq
  have hrot1 : ∀ i : Fin 11, (rot τ (P i)).1 = r * (xProj5 k i).val := by
    intro i
    rw [xProj5, dot5_val]
    change (P i).1 * c - (P i).2 * s = r * ((P i).1 * u1 + (P i).2 * u2)
    linear_combination (P i).1 * hc_eq + (P i).2 * hs_eq
  have hrot2 : ∀ i : Fin 11, (rot τ (P i)).2 = r * (yProj5 k i).val := by
    intro i
    rw [yProj5, cross5_val]
    change (P i).1 * s + (P i).2 * c = r * (u1 * (P i).2 - u2 * (P i).1)
    linear_combination (P i).2 * hc_eq - (P i).1 * hs_eq
  set δ : ℝ := min (ε / 2) (1 / 500)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hδ_le : δ ≤ 1 / 500 := min_le_right _ _
  have hsin_pos : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_gt_three])
  have hsin_lt : Real.sin δ < δ := Real.sin_lt hδ_pos
  have hcos_pos : 0 < Real.cos δ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hcos_gt : (1 : ℝ) / 2 < Real.cos δ := by
    have hsq := Real.sin_sq_add_cos_sq δ
    nlinarith only [hsq, hsin_pos, hsin_lt, hδ_le, hcos_pos]
  have hratio : 200 * Real.sin δ < Real.cos δ := by linarith only [hsin_lt, hδ_le, hcos_gt]
  have hδ_cos : Real.Angle.cos (δ : Real.Angle) = Real.cos δ := Real.Angle.cos_coe δ
  have hδ_sin : Real.Angle.sin (δ : Real.Angle) = Real.sin δ := Real.Angle.sin_coe δ
  have hsm_step : ∀ a : ℕ, (ha : a + 1 < 11) →
      Real.cos δ * (xProj5 k (smFun k ⟨a, by omega⟩)).val +
        Real.sin δ * (yProj5 k (smFun k ⟨a, by omega⟩)).val <
      Real.cos δ * (xProj5 k (smFun k ⟨a + 1, ha⟩)).val +
        Real.sin δ * (yProj5 k (smFun k ⟨a + 1, ha⟩)).val := by
    intro a ha
    have hchk := sm_ordered_check k ⟨a, by omega⟩
    dsimp only at hchk
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hdx, hbd⟩ | ⟨hdx0, hdy⟩
    · have hdxR := Z5.val_pos_of_isPos hdx
      have hbdR := Z5.val_pos_of_isPos hbd
      rw [Z5.val_sub] at hdxR
      rw [Z5.val_add, Z5.val_mul, Z5.val_ofInt, Z5.val_sub, Z5.val_sub] at hbdR
      norm_cast at hbdR
      nlinarith only [hdxR, hbdR, hratio, hsin_pos]
    · have hdxR := Z5.val_eq_zero_of_isZero hdx0
      have hdyR := Z5.val_pos_of_isPos hdy
      rw [Z5.val_sub] at hdxR hdyR
      have hxeq' := sub_eq_zero.mp hdxR
      rw [hxeq']
      nlinarith only [hdyR, hsin_pos]
  have hsp_step : ∀ a : ℕ, (ha : a + 1 < 11) →
      Real.cos δ * (xProj5 k (spFun k ⟨a, by omega⟩)).val -
        Real.sin δ * (yProj5 k (spFun k ⟨a, by omega⟩)).val <
      Real.cos δ * (xProj5 k (spFun k ⟨a + 1, ha⟩)).val -
        Real.sin δ * (yProj5 k (spFun k ⟨a + 1, ha⟩)).val := by
    intro a ha
    have hchk := sp_ordered_check k ⟨a, by omega⟩
    dsimp only at hchk
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hdx, hbd⟩ | ⟨hdx0, hdy⟩
    · have hdxR := Z5.val_pos_of_isPos hdx
      have hbdR := Z5.val_pos_of_isPos hbd
      rw [Z5.val_sub] at hdxR
      rw [Z5.val_sub, Z5.val_mul, Z5.val_ofInt, Z5.val_sub, Z5.val_sub] at hbdR
      norm_cast at hbdR
      nlinarith only [hdxR, hbdR, hratio, hsin_pos]
    · have hdxR := Z5.val_eq_zero_of_isZero hdx0
      have hdyR := Z5.val_neg_of_isNeg hdy
      rw [Z5.val_sub] at hdxR hdyR
      have hxeq' := sub_eq_zero.mp hdxR
      rw [hxeq']
      nlinarith only [hdyR, hsin_pos]
  have hsm_all := strictMono_of_lt_succ (f := fun idx : Fin 11 =>
      Real.cos δ * (xProj5 k (smFun k idx)).val + Real.sin δ * (yProj5 k (smFun k idx)).val) hsm_step
  have hsp_all := strictMono_of_lt_succ (f := fun idx : Fin 11 =>
      Real.cos δ * (xProj5 k (spFun k idx)).val - Real.sin δ * (yProj5 k (spFun k idx)).val) hsp_step
  obtain ⟨σm, σp, hσm, hσp, hσ⟩ := hδ δ hδ_pos hδ_lt_ε
  dsimp only at hσm hσp hσ
  have hσ_eq : σ = spPerm k * (smPerm k)⁻¹ := by
    rcases lt_or_gt_of_ne hr_ne with hr_neg | hr_pos
    · have hm_ord : IsXOrder (fun i => rot (τ - (δ : Real.Angle)) (P i)) (smPerm k * revPerm) := by
        intro i j hij
        rw [rot_sub_fst, rot_sub_fst, hδ_cos, hδ_sin, hrot1, hrot1, hrot2, hrot2]
        have hrev : revPerm j < revPerm i := by
          change 10 - j.1 < 10 - i.1
          have : i.1 < j.1 := hij
          omega
        have hlt := hsm_all (revPerm j) (revPerm i) hrev
        change Real.cos δ * (xProj5 k (smPerm k (revPerm j))).val +
            Real.sin δ * (yProj5 k (smPerm k (revPerm j))).val <
            Real.cos δ * (xProj5 k (smPerm k (revPerm i))).val +
            Real.sin δ * (yProj5 k (smPerm k (revPerm i))).val at hlt
        simp only [Equiv.Perm.mul_apply]
        nlinarith only [hr_neg, hlt]
      have hp_ord : IsXOrder (fun i => rot (τ + (δ : Real.Angle)) (P i)) (spPerm k * revPerm) := by
        intro i j hij
        rw [rot_add_fst, rot_add_fst, hδ_cos, hδ_sin, hrot1, hrot1, hrot2, hrot2]
        have hrev : revPerm j < revPerm i := by
          change 10 - j.1 < 10 - i.1
          have : i.1 < j.1 := hij
          omega
        have hlt := hsp_all (revPerm j) (revPerm i) hrev
        change Real.cos δ * (xProj5 k (spPerm k (revPerm j))).val -
            Real.sin δ * (yProj5 k (spPerm k (revPerm j))).val <
            Real.cos δ * (xProj5 k (spPerm k (revPerm i))).val -
            Real.sin δ * (yProj5 k (spPerm k (revPerm i))).val at hlt
        simp only [Equiv.Perm.mul_apply]
        nlinarith only [hr_neg, hlt]
      have hm_eq := isXOrder_unique hσm hm_ord
      have hp_eq := isXOrder_unique hσp hp_ord
      rw [hσ, hm_eq, hp_eq]
      group
    · have hm_ord : IsXOrder (fun i => rot (τ - (δ : Real.Angle)) (P i)) (smPerm k) := by
        intro i j hij
        rw [rot_sub_fst, rot_sub_fst, hδ_cos, hδ_sin, hrot1, hrot1, hrot2, hrot2]
        have hlt := hsm_all i j hij
        change Real.cos δ * (xProj5 k (smPerm k i)).val +
            Real.sin δ * (yProj5 k (smPerm k i)).val <
            Real.cos δ * (xProj5 k (smPerm k j)).val +
            Real.sin δ * (yProj5 k (smPerm k j)).val at hlt
        nlinarith only [hr_pos, hlt]
      have hp_ord : IsXOrder (fun i => rot (τ + (δ : Real.Angle)) (P i)) (spPerm k) := by
        intro i j hij
        rw [rot_add_fst, rot_add_fst, hδ_cos, hδ_sin, hrot1, hrot1, hrot2, hrot2]
        have hlt := hsp_all i j hij
        change Real.cos δ * (xProj5 k (spPerm k i)).val -
            Real.sin δ * (yProj5 k (spPerm k i)).val <
            Real.cos δ * (xProj5 k (spPerm k j)).val -
            Real.sin δ * (yProj5 k (spPerm k j)).val at hlt
        nlinarith only [hr_pos, hlt]
      have hm_eq := isXOrder_unique hσm hm_ord
      have hp_eq := isXOrder_unique hσp hp_ord
      rw [hσ, hm_eq, hp_eq]
  rw [hσ_eq]
  exact trans_comm_pi k

private lemma reprSet_P_eq_Q : reprSet P = reprSet Q := by
  ext ⟨τ, σ⟩
  constructor
  · intro h
    rw [mem_reprSet_Q_iff, reprSet_P_comm τ σ h]
    exact h
  · intro h
    rw [mem_reprSet_Q_iff] at h
    have hc := reprSet_P_comm τ (piPerm * σ * piPerm⁻¹) h
    have hinv : piPerm * σ * piPerm⁻¹ = σ := by
      have : piPerm⁻¹ * (piPerm * (piPerm * σ * piPerm⁻¹) * piPerm⁻¹) * piPerm =
          piPerm⁻¹ * (piPerm * σ * piPerm⁻¹) * piPerm := by rw [hc]
      simpa [mul_assoc] using this
    rwa [hinv] at h

/-! ### Non-similarity of P and Q via edge-length ratios -/

private lemma P5_edge_bounds :
    ∀ k : Fin 11,
      Z5.isPos (Z5.sub (distSq5 (P5 k) (P5 (nextIdx k))) (Z5.ofInt 11)) = true ∧
      Z5.isPos (Z5.sub (Z5.ofInt 93) (distSq5 (P5 k) (P5 (nextIdx k)))) = true := by
  decide

private lemma Q5_edge1_gt :
    Z5.isPos (Z5.sub (distSq5 (Q5 1) (Q5 (nextIdx 1))) (Z5.ofInt 158)) = true := by
  decide

private lemma Q5_edge0_lt :
    Z5.isPos (Z5.sub (Z5.ofInt 10) (distSq5 (Q5 0) (Q5 (nextIdx 0)))) = true := by
  decide

private lemma nextIdx_prevIdx_11 : ∀ i : Fin 11, nextIdx (prevIdx i) = i := by decide
private lemma prevIdx_nextIdx_11 : ∀ i : Fin 11, prevIdx (nextIdx i) = i := by decide
private lemma prevIdx_ne_nextIdx_11 : ∀ i : Fin 11, prevIdx i ≠ nextIdx i := by decide

private lemma not_similar_P_Q : ¬ SimilarPolygons P Q := by
  rintro ⟨c, θ, ref, t, d, hc, hd, hsim⟩
  have hdist : ∀ i j : Fin 11, distSq (Q (d i)) (Q (d j)) = c ^ 2 * distSq (P i) (P j) := by
    intro i j
    have hi := hsim i
    have hj := hsim j
    simp only [distSq, hi, hj, rot]
    have hcs : Real.Angle.cos θ ^ 2 + Real.Angle.sin θ ^ 2 = 1 :=
      Real.Angle.cos_sq_add_sin_sq θ
    cases ref
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have : (c * ((P j).1 * Real.Angle.cos θ - (P j).2 * Real.Angle.sin θ) + t.1 -
            (c * ((P i).1 * Real.Angle.cos θ - (P i).2 * Real.Angle.sin θ) + t.1)) ^ 2 +
          (c * ((P j).1 * Real.Angle.sin θ + (P j).2 * Real.Angle.cos θ) + t.2 -
            (c * ((P i).1 * Real.Angle.sin θ + (P i).2 * Real.Angle.cos θ) + t.2)) ^ 2 =
          c ^ 2 * (((P j).1 - (P i).1) ^ 2 + ((P j).2 - (P i).2) ^ 2) *
            (Real.Angle.cos θ ^ 2 + Real.Angle.sin θ ^ 2) := by ring
      rw [this, hcs, mul_one]
    · simp only [↓reduceIte]
      have : (c * ((P j).1 * Real.Angle.cos θ - -(P j).2 * Real.Angle.sin θ) + t.1 -
            (c * ((P i).1 * Real.Angle.cos θ - -(P i).2 * Real.Angle.sin θ) + t.1)) ^ 2 +
          (c * ((P j).1 * Real.Angle.sin θ + -(P j).2 * Real.Angle.cos θ) + t.2 -
            (c * ((P i).1 * Real.Angle.sin θ + -(P i).2 * Real.Angle.cos θ) + t.2)) ^ 2 =
          c ^ 2 * (((P j).1 - (P i).1) ^ 2 + ((P j).2 - (P i).2) ^ 2) *
            (Real.Angle.cos θ ^ 2 + Real.Angle.sin θ ^ 2) := by ring
      rw [this, hcs, mul_one]
  have hedge : ∀ m : Fin 11, ∃ k : Fin 11,
      distSq (Q m) (Q (nextIdx m)) = c ^ 2 * distSq (P k) (P (nextIdx k)) := by
    intro m
    set i := d⁻¹ m
    have hdi : d i = m := by
      dsimp only [i]
      rw [Equiv.Perm.inv_def]
      exact d.apply_symm_apply m
    rcases hd i with hnext | hprev
    · refine ⟨i, ?_⟩
      rw [← hdi, ← hnext]
      exact hdist i (nextIdx i)
    · have hdprev := hd (prevIdx i)
      rw [nextIdx_prevIdx_11, hdi] at hdprev
      rcases hdprev with hbad | hgood
      · exfalso
        have h1 : d (prevIdx i) = prevIdx m := by
          have := congrArg prevIdx hbad
          rw [prevIdx_nextIdx_11] at this
          exact this.symm
        have h2 : d (prevIdx i) = d (nextIdx i) := by rw [h1, hprev, hdi]
        exact prevIdx_ne_nextIdx_11 i (d.injective h2)
      · have hdp : d (prevIdx i) = nextIdx m := by
          have := congrArg nextIdx hgood
          rw [nextIdx_prevIdx_11] at this
          exact this.symm
        refine ⟨prevIdx i, ?_⟩
        have hcomm : distSq (Q m) (Q (nextIdx m)) = distSq (Q (nextIdx m)) (Q m) := by
          simp only [distSq]; ring
        rw [hcomm, ← hdp, ← hdi]
        have h1 := hdist (prevIdx i) (nextIdx (prevIdx i))
        rw [nextIdx_prevIdx_11] at h1
        rw [nextIdx_prevIdx_11]
        exact h1
  obtain ⟨k₁, hk₁⟩ := hedge 1
  obtain ⟨k₀, hk₀⟩ := hedge 0
  have hQ1 : (158 : ℝ) < distSq (Q 1) (Q (nextIdx 1)) := by
    have h := Z5.val_pos_of_isPos Q5_edge1_gt
    rw [Z5.val_sub, distSq5_val, Z5.val_ofInt] at h
    change (0 : ℝ) < distSq (Q 1) (Q (nextIdx 1)) - ((158 : ℤ) : ℝ) at h
    norm_num at h
    linarith
  have hQ0 : distSq (Q 0) (Q (nextIdx 0)) < 10 := by
    have h := Z5.val_pos_of_isPos Q5_edge0_lt
    rw [Z5.val_sub, distSq5_val, Z5.val_ofInt] at h
    change (0 : ℝ) < ((10 : ℤ) : ℝ) - distSq (Q 0) (Q (nextIdx 0)) at h
    norm_num at h
    linarith
  have hP1 : distSq (P k₁) (P (nextIdx k₁)) < 93 := by
    have h := Z5.val_pos_of_isPos (P5_edge_bounds k₁).2
    rw [Z5.val_sub, distSq5_val, Z5.val_ofInt] at h
    change (0 : ℝ) < ((93 : ℤ) : ℝ) - distSq (P k₁) (P (nextIdx k₁)) at h
    norm_num at h
    linarith
  have hP0 : (11 : ℝ) < distSq (P k₀) (P (nextIdx k₀)) := by
    have h := Z5.val_pos_of_isPos (P5_edge_bounds k₀).1
    rw [Z5.val_sub, distSq5_val, Z5.val_ofInt] at h
    change (0 : ℝ) < distSq (P k₀) (P (nextIdx k₀)) - ((11 : ℤ) : ℝ) at h
    norm_num at h
    linarith
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  nlinarith

end OMA.P_mo_358657

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358657.main) := by
  intro h
  exact OMA.P_mo_358657.not_similar_P_Q
    (h 11 OMA.P_mo_358657.P OMA.P_mo_358657.Q
      OMA.P_mo_358657.P_inP OMA.P_mo_358657.Q_inP OMA.P_mo_358657.reprSet_P_eq_Q)
