import OMAStatements.S_oeis_a275344

/-!
# Two-range reduction for OEIS A275344
Credit: @sunidhiashtekar

At most 241, use explicit witnesses. Above the cutoff, turn two signed
representations into ordered nonnegative representations by the strict linear
sum bound. The two hypotheses isolate the signed large-index construction and
the remaining finite interval.
-/

namespace SquareLinearFourSquares

open OMA.S_oeis_a275344 (P a)

private theorem finite_representations (n : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  apply (((Set.finite_Iic n).prod ((Set.finite_Iic n).prod
    ((Set.finite_Iic n).prod (Set.finite_Iic n)))).subset)
  rintro ⟨x, y, z, w⟩ ⟨_, hnorm⟩
  change x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ w ≤ n
  change x ^ 2 + y ^ 2 + z ^ 2 + 2 * w ^ 2 = n at hnorm
  have hle (v : ℕ) : v ≤ v ^ 2 := by
    cases v with
    | zero => simp
    | succ v => nlinarith
  have hx := hle x
  have hy := hle y
  have hz := hle z
  have hw := hle w
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem one_ordered_representation {n : ℕ} {t : ℕ × ℕ × ℕ × ℕ}
    (ht : P n t.1 t.2.1 t.2.2.1 t.2.2.2) : 0 < a n :=
  (Set.ncard_pos (finite_representations n)).2 ⟨t, ht⟩

theorem two_ordered_representations {n : ℕ} {t u : ℕ × ℕ × ℕ × ℕ}
    (ht : P n t.1 t.2.1 t.2.2.1 t.2.2.2) (hu : P n u.1 u.2.1 u.2.2.1 u.2.2.2)
    (hne : t ≠ u) : 1 < a n :=
  (Set.one_lt_ncard (finite_representations n)).2 ⟨t, ht, u, hu, hne⟩

/-- Representations with different weighted sums count as distinct ordered tuples. -/
theorem two_weighted_sums {n r₁ r₂ : ℕ} (hne : r₁ ≠ r₂)
    (h₁ : ∃ x y z w : ℕ, P n x y z w ∧ x + 2 * y + 3 * z = r₁)
    (h₂ : ∃ x y z w : ℕ, P n x y z w ∧ x + 2 * y + 3 * z = r₂) : 1 < a n := by
  obtain ⟨x₁, y₁, z₁, w₁, hp₁, hs₁⟩ := h₁
  obtain ⟨x₂, y₂, z₂, w₂, hp₂, hs₂⟩ := h₂
  apply two_ordered_representations (t := (x₁, y₁, z₁, w₁)) (u := (x₂, y₂, z₂, w₂)) hp₁ hp₂
  intro h
  cases h
  exact hne (hs₁.symm.trans hs₂)

/-- Positive ternary counts at two different shifts imply two ordered tuples. -/
theorem two_fourth_coordinates {n w₁ w₂ : ℕ} (hne : w₁ ≠ w₂)
    (h₁ : ∃ x y z : ℕ, IsSquare (x + 2 * y + 3 * z) ∧
      x ^ 2 + y ^ 2 + z ^ 2 + 2 * w₁ ^ 2 = n)
    (h₂ : ∃ x y z : ℕ, IsSquare (x + 2 * y + 3 * z) ∧
      x ^ 2 + y ^ 2 + z ^ 2 + 2 * w₂ ^ 2 = n) : 1 < a n := by
  obtain ⟨x₁, y₁, z₁, hs₁, hn₁⟩ := h₁
  obtain ⟨x₂, y₂, z₂, hs₂, hn₂⟩ := h₂
  apply two_ordered_representations (t := (x₁, y₁, z₁, w₁)) (u := (x₂, y₂, z₂, w₂))
    ⟨hs₁, hn₁⟩ ⟨hs₂, hn₂⟩
  intro h
  exact hne (congrArg (fun (t : ℕ × ℕ × ℕ × ℕ) => t.2.2.2) h)

private theorem square_le_square_of_nonneg {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ^ 2 ≤ b ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ b + a by linarith)]

/-- A large weighted sum forces each of the first three coordinates of a signed
representation to be positive. -/
theorem nonnegative_representation {n s : ℕ} {X Y Z w : ℤ}
    (hsum : X + 2 * Y + 3 * Z = (s : ℤ) ^ 2)
    (hnorm : X ^ 2 + Y ^ 2 + Z ^ 2 + 2 * w ^ 2 = (n : ℤ))
    (hlarge : 13 * (n : ℤ) < (s : ℤ) ^ 4) :
    ∃ x y z' w' : ℕ, P n x y z' w' ∧ x + 2 * y + 3 * z' = s ^ 2 := by
  have hX : 0 < X := by
    by_contra! hX
    have hle : (s : ℤ) ^ 2 ≤ 2 * Y + 3 * Z := by linarith
    have hsq := square_le_square_of_nonneg (sq_nonneg (s : ℤ)) hle
    nlinarith only [hsq, sq_nonneg (3 * Y - 2 * Z), sq_nonneg X, sq_nonneg w, hnorm, hlarge]
  have hY : 0 < Y := by
    by_contra! hY
    have hle : (s : ℤ) ^ 2 ≤ X + 3 * Z := by linarith
    have hsq := square_le_square_of_nonneg (sq_nonneg (s : ℤ)) hle
    nlinarith only [hsq, sq_nonneg (3 * X - Z), sq_nonneg X, sq_nonneg Y, sq_nonneg Z,
      sq_nonneg w, hnorm, hlarge]
  have hZ : 0 < Z := by
    by_contra! hZ
    have hle : (s : ℤ) ^ 2 ≤ X + 2 * Y := by linarith
    have hsq := square_le_square_of_nonneg (sq_nonneg (s : ℤ)) hle
    nlinarith only [hsq, sq_nonneg (2 * X - Y), sq_nonneg X, sq_nonneg Y, sq_nonneg Z,
      sq_nonneg w, hnorm, hlarge]
  have cast_X : (X.toNat : ℤ) = X := Int.toNat_of_nonneg hX.le
  have cast_Y : (Y.toNat : ℤ) = Y := Int.toNat_of_nonneg hY.le
  have cast_Z : (Z.toNat : ℤ) = Z := Int.toNat_of_nonneg hZ.le
  have cast_w : ((|w|.toNat : ℕ) : ℤ) = |w| := Int.toNat_of_nonneg (abs_nonneg w)
  have hsum_nat : X.toNat + 2 * Y.toNat + 3 * Z.toNat = s ^ 2 := by
    exact_mod_cast (show (X.toNat : ℤ) + 2 * (Y.toNat : ℤ) + 3 * (Z.toNat : ℤ) =
      (s : ℤ) ^ 2 by rw [cast_X, cast_Y, cast_Z, hsum])
  have hnorm_nat : X.toNat ^ 2 + Y.toNat ^ 2 + Z.toNat ^ 2 + 2 * |w|.toNat ^ 2 = n := by
    exact_mod_cast (show (X.toNat : ℤ) ^ 2 + (Y.toNat : ℤ) ^ 2 + (Z.toNat : ℤ) ^ 2 +
      2 * ((|w|.toNat : ℕ) : ℤ) ^ 2 = (n : ℤ) by
        rw [cast_X, cast_Y, cast_Z, cast_w, sq_abs, hnorm])
  refine ⟨X.toNat, Y.toNat, Z.toNat, |w|.toNat, ⟨?_, hnorm_nat⟩, hsum_nat⟩
  exact ⟨s, by rw [hsum_nat, pow_two]⟩

end SquareLinearFourSquares

namespace SquareLinearFourSquares

open OMA.S_oeis_a275344 (P a)

private theorem checked_row {row : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat} (h : (
  let (n, x, y, z, w, s, a, b, c, d, t) := row
  decide (x^2+y^2+z^2+2*w^2=n) && decide (x+2*y+3*z=s^2) &&
    decide (a^2+b^2+c^2+2*d^2=n) && decide (a+2*b+3*c=t^2) &&
    (decide ((x,y,z,w) ≠ (a,b,c,d)) ||
      [0,1,3,5,7,14,15,16,25,30,33,84,169,225].contains n)) = true) :
    0 < a row.1 ∧ (a row.1 = 1 →
      row.1 ∈ ({0, 1, 3, 5, 7, 14, 15, 16, 25, 30, 33, 84, 169, 225} : Finset ℕ)) := by
  rcases row with ⟨n, x, y, z, w, s, x', y', z', w', s'⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have hnorm : x ^ 2 + y ^ 2 + z ^ 2 + 2 * w ^ 2 = n := by tauto
  have hsq : x + 2 * y + 3 * z = s ^ 2 := by tauto
  have hnorm' : x' ^ 2 + y' ^ 2 + z' ^ 2 + 2 * w' ^ 2 = n := by tauto
  have hsq' : x' + 2 * y' + 3 * z' = s' ^ 2 := by tauto
  have hp : P n x y z w := ⟨⟨s, by rw [hsq, pow_two]⟩, hnorm⟩
  have hp' : P n x' y' z' w' := ⟨⟨s', by rw [hsq', pow_two]⟩, hnorm'⟩
  refine ⟨one_ordered_representation (t := (x, y, z, w)) hp, ?_⟩
  intro hn
  by_cases hne : (x, y, z, w) ≠ (x', y', z', w')
  · have hh := two_ordered_representations (t := (x, y, z, w)) (u := (x', y', z', w')) hp hp' hne
    change a n = 1 at hn
    omega
  · have hm : [0, 1, 3, 5, 7, 14, 15, 16, 25, 30, 33, 84, 169, 225].contains n = true := by tauto
    simpa using (List.contains_iff_mem.mp hm)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem small_indices {n : ℕ} (hn : n < 242) :
    0 < a n ∧ (a n = 1 →
      n ∈ ({0, 1, 3, 5, 7, 14, 15, 16, 25, 30, 33, 84, 169, 225} : Finset ℕ)) := by
  let rows : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) := [
  (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
  (1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1),
  (2, 0, 0, 0, 1, 0, 1, 0, 1, 0, 2),
  (3, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1),
  (4, 0, 2, 0, 0, 2, 1, 0, 1, 1, 2),
  (5, 2, 1, 0, 0, 2, 2, 1, 0, 0, 2),
  (6, 0, 2, 0, 1, 2, 1, 1, 2, 0, 3),
  (7, 2, 1, 0, 1, 2, 2, 1, 0, 1, 2),
  (8, 0, 0, 0, 2, 0, 1, 1, 2, 1, 3),
  (9, 0, 0, 3, 0, 3, 1, 0, 0, 2, 1),
  (10, 0, 3, 1, 0, 3, 1, 0, 1, 2, 2),
  (11, 0, 0, 3, 1, 3, 2, 2, 1, 1, 3),
  (12, 0, 2, 0, 2, 2, 0, 3, 1, 1, 3),
  (13, 2, 1, 0, 2, 2, 3, 0, 2, 0, 3),
  (14, 1, 1, 2, 2, 3, 1, 1, 2, 2, 3),
  (15, 3, 0, 2, 1, 3, 3, 0, 2, 1, 3),
  (16, 4, 0, 0, 0, 2, 4, 0, 0, 0, 2),
  (17, 0, 0, 3, 2, 3, 1, 4, 0, 0, 3),
  (18, 0, 0, 0, 3, 0, 0, 3, 1, 2, 3),
  (19, 1, 0, 0, 3, 1, 1, 3, 3, 0, 4),
  (20, 0, 2, 4, 0, 4, 1, 0, 1, 3, 2),
  (21, 1, 3, 3, 1, 4, 2, 1, 4, 0, 4),
  (22, 0, 2, 0, 3, 2, 0, 2, 4, 1, 4),
  (23, 2, 1, 0, 3, 2, 2, 1, 4, 1, 4),
  (24, 1, 1, 2, 3, 3, 2, 4, 2, 0, 4),
  (25, 1, 4, 0, 2, 3, 1, 4, 0, 2, 3),
  (26, 1, 0, 5, 0, 4, 2, 4, 2, 1, 4),
  (27, 0, 0, 3, 3, 3, 1, 3, 3, 2, 4),
  (28, 0, 2, 4, 2, 4, 0, 3, 1, 3, 3),
  (29, 0, 5, 2, 0, 4, 2, 1, 4, 2, 4),
  (30, 3, 2, 3, 2, 4, 3, 2, 3, 2, 4),
  (31, 0, 5, 2, 1, 4, 3, 0, 2, 3, 3),
  (32, 0, 0, 0, 4, 0, 2, 4, 2, 2, 4),
  (33, 1, 0, 0, 4, 1, 1, 0, 0, 4, 1),
  (34, 1, 0, 1, 4, 2, 1, 0, 5, 2, 4),
  (35, 1, 4, 0, 3, 3, 3, 5, 1, 0, 4),
  (36, 0, 2, 0, 4, 2, 3, 3, 0, 3, 3),
  (37, 0, 5, 2, 2, 4, 1, 3, 3, 3, 4),
  (38, 0, 2, 4, 3, 4, 1, 1, 2, 4, 3),
  (39, 2, 1, 4, 3, 4, 6, 0, 1, 1, 3),
  (40, 1, 6, 1, 1, 4, 3, 2, 3, 3, 4),
  (41, 0, 0, 3, 4, 3, 2, 2, 1, 4, 3),
  (42, 0, 3, 1, 4, 3, 2, 4, 2, 3, 4),
  (43, 3, 5, 1, 2, 4, 5, 1, 3, 2, 4),
  (44, 1, 0, 5, 3, 4, 5, 4, 1, 1, 4),
  (45, 2, 4, 5, 0, 5, 3, 0, 2, 4, 3),
  (46, 1, 3, 6, 0, 5, 1, 6, 1, 2, 4),
  (47, 0, 5, 2, 3, 4, 2, 4, 5, 1, 5),
  (48, 1, 3, 6, 1, 5, 4, 0, 0, 4, 2),
  (49, 1, 4, 0, 4, 3, 3, 2, 6, 0, 5),
  (50, 0, 0, 0, 5, 0, 0, 5, 5, 0, 5),
  (51, 1, 0, 0, 5, 1, 1, 3, 3, 4, 4),
  (52, 0, 2, 4, 4, 4, 0, 5, 5, 1, 5),
  (53, 0, 2, 7, 0, 5, 1, 6, 4, 0, 5),
  (54, 0, 2, 0, 5, 2, 1, 3, 6, 2, 5),
  (55, 0, 2, 7, 1, 5, 1, 6, 4, 1, 5),
  (56, 1, 1, 2, 5, 3, 1, 6, 1, 3, 4),
  (57, 3, 2, 6, 2, 5, 5, 4, 4, 0, 5),
  (58, 0, 5, 5, 2, 5, 1, 0, 5, 4, 4),
  (59, 0, 0, 3, 5, 3, 2, 2, 1, 5, 3),
  (60, 0, 3, 1, 5, 3, 4, 6, 0, 2, 4),
  (61, 0, 2, 7, 2, 5, 0, 5, 2, 4, 4),
  (62, 2, 1, 7, 2, 5, 2, 7, 3, 0, 5),
  (63, 2, 4, 5, 3, 5, 3, 0, 2, 5, 3),
  (64, 0, 8, 0, 0, 4, 1, 3, 6, 3, 5),
  (65, 1, 0, 8, 0, 5, 4, 0, 7, 0, 5),
  (66, 0, 8, 0, 1, 4, 4, 0, 0, 5, 2),
  (67, 1, 0, 8, 1, 5, 1, 4, 0, 5, 3),
  (68, 0, 5, 5, 3, 5, 3, 3, 0, 5, 3),
  (69, 1, 3, 3, 5, 4, 4, 6, 3, 2, 5),
  (70, 0, 2, 4, 5, 4, 1, 6, 1, 4, 4),
  (71, 0, 2, 7, 3, 5, 1, 6, 4, 3, 5),
  (72, 0, 0, 0, 6, 0, 0, 8, 0, 2, 4),
  (73, 0, 8, 3, 0, 5, 1, 0, 0, 6, 1),
  (74, 1, 0, 1, 6, 2, 2, 4, 2, 5, 4),
  (75, 0, 8, 3, 1, 5, 5, 4, 4, 3, 5),
  (76, 0, 2, 0, 6, 2, 1, 0, 5, 5, 4),
  (77, 2, 1, 0, 6, 2, 2, 4, 5, 4, 5),
  (78, 1, 1, 2, 6, 3, 1, 3, 6, 4, 5),
  (79, 0, 5, 2, 5, 4, 3, 8, 2, 1, 5),
  (80, 2, 7, 3, 3, 5, 5, 1, 6, 3, 5),
  (81, 0, 0, 3, 6, 3, 0, 8, 3, 2, 5),
  (82, 0, 3, 1, 6, 3, 0, 5, 5, 4, 5),
  (83, 1, 0, 8, 3, 5, 4, 0, 7, 3, 5),
  (84, 4, 6, 0, 4, 4, 4, 6, 0, 4, 4),
  (85, 0, 2, 7, 4, 5, 1, 6, 4, 4, 5),
  (86, 1, 9, 2, 0, 5, 2, 1, 7, 4, 5),
  (87, 6, 0, 1, 5, 3, 7, 0, 6, 1, 5),
  (88, 1, 6, 1, 5, 4, 1, 9, 2, 1, 5),
  (89, 1, 4, 0, 6, 3, 5, 4, 4, 4, 5),
  (90, 3, 3, 0, 6, 3, 4, 1, 1, 6, 3),
  (91, 0, 8, 3, 3, 5, 1, 3, 3, 6, 4),
  (92, 0, 2, 4, 6, 4, 5, 4, 1, 5, 4),
  (93, 2, 1, 4, 6, 4, 2, 5, 8, 0, 6),
  (94, 1, 9, 2, 2, 5, 2, 7, 3, 4, 5),
  (95, 2, 4, 5, 5, 5, 2, 5, 8, 1, 6),
  (96, 0, 8, 0, 4, 4, 1, 3, 6, 5, 5),
  (97, 1, 0, 8, 4, 5, 4, 0, 7, 4, 5),
  (98, 0, 0, 0, 7, 0, 1, 0, 5, 6, 4),
  (99, 1, 0, 0, 7, 1, 1, 7, 7, 0, 6),
  (100, 0, 5, 5, 5, 5, 0, 6, 8, 0, 6),
  (101, 0, 5, 2, 6, 4, 1, 7, 7, 1, 6),
  (102, 0, 2, 0, 7, 2, 0, 6, 8, 1, 6),
  (103, 0, 2, 7, 5, 5, 1, 6, 4, 5, 5),
  (104, 1, 1, 2, 7, 3, 1, 9, 2, 3, 5),
  (105, 0, 8, 3, 4, 5, 2, 10, 1, 0, 5),
  (106, 1, 4, 9, 2, 6, 2, 8, 6, 1, 6),
  (107, 0, 0, 3, 7, 3, 1, 7, 7, 2, 6),
  (108, 0, 3, 1, 7, 3, 0, 6, 8, 2, 6),
  (109, 0, 3, 10, 0, 6, 3, 8, 2, 4, 5),
  (110, 1, 6, 1, 6, 4, 2, 2, 10, 1, 6),
  (111, 0, 3, 10, 1, 6, 2, 5, 8, 3, 6),
  (112, 2, 7, 3, 5, 5, 2, 8, 6, 2, 6),
  (113, 2, 10, 1, 2, 5, 9, 0, 0, 4, 3),
  (114, 0, 8, 0, 5, 4, 4, 0, 0, 7, 2),
  (115, 1, 0, 8, 5, 5, 1, 4, 0, 7, 3),
  (116, 1, 4, 9, 3, 6, 2, 2, 10, 2, 6),
  (117, 0, 3, 10, 2, 6, 0, 9, 6, 0, 6),
  (118, 0, 2, 4, 7, 4, 0, 6, 8, 3, 6),
  (119, 0, 9, 6, 1, 6, 2, 1, 4, 7, 4),
  (120, 3, 2, 3, 7, 4, 6, 5, 3, 5, 5),
  (121, 3, 2, 6, 6, 5, 7, 6, 2, 4, 5),
  (122, 0, 5, 5, 6, 5, 0, 11, 1, 0, 5),
  (123, 0, 8, 3, 5, 5, 1, 1, 11, 0, 6),
  (124, 0, 11, 1, 1, 5, 1, 0, 5, 7, 4),
  (125, 0, 2, 7, 6, 5, 0, 9, 6, 2, 6),
  (126, 1, 10, 5, 0, 6, 2, 1, 7, 6, 5),
  (127, 0, 3, 10, 3, 6, 0, 5, 2, 7, 4),
  (128, 0, 0, 0, 8, 0, 1, 10, 5, 1, 6),
  (129, 1, 0, 0, 8, 1, 5, 4, 4, 6, 5),
  (130, 0, 11, 1, 2, 5, 1, 0, 1, 8, 2),
  (131, 1, 1, 11, 2, 6, 1, 7, 7, 4, 6),
  (132, 0, 2, 0, 8, 2, 0, 6, 8, 4, 6),
  (133, 2, 1, 0, 8, 2, 3, 5, 1, 7, 4),
  (134, 1, 1, 2, 8, 3, 1, 10, 5, 2, 6),
  (135, 0, 9, 6, 3, 6, 4, 1, 10, 3, 6),
  (136, 0, 8, 0, 6, 4, 1, 6, 1, 7, 4),
  (137, 0, 0, 3, 8, 3, 1, 0, 8, 6, 5),
  (138, 0, 3, 1, 8, 3, 3, 0, 11, 2, 6),
  (139, 7, 1, 9, 2, 6, 7, 6, 2, 5, 5),
  (140, 0, 11, 1, 3, 5, 2, 2, 10, 4, 6),
  (141, 0, 3, 10, 4, 6, 1, 1, 11, 3, 6),
  (142, 5, 2, 9, 4, 6, 6, 2, 2, 7, 4),
  (143, 2, 4, 5, 7, 5, 2, 5, 8, 5, 6),
  (144, 0, 0, 12, 0, 6, 1, 3, 6, 7, 5),
  (145, 0, 8, 3, 6, 5, 1, 4, 0, 8, 3),
  (146, 0, 0, 12, 1, 6, 3, 3, 0, 8, 3),
  (147, 1, 3, 3, 8, 4, 1, 12, 0, 1, 5),
  (148, 0, 2, 4, 8, 4, 0, 5, 5, 7, 5),
  (149, 0, 9, 6, 4, 6, 1, 7, 7, 5, 6),
  (150, 0, 6, 8, 5, 6, 3, 2, 3, 8, 4),
  (151, 0, 2, 7, 7, 5, 1, 6, 4, 7, 5),
  (152, 0, 0, 12, 2, 6, 2, 1, 7, 7, 5),
  (153, 1, 12, 0, 2, 5, 9, 0, 0, 6, 3),
  (154, 0, 11, 1, 4, 5, 1, 0, 5, 8, 4),
  (155, 1, 1, 11, 4, 6, 2, 10, 1, 5, 5),
  (156, 7, 0, 3, 7, 4, 11, 1, 4, 3, 5),
  (157, 0, 5, 2, 8, 4, 4, 3, 2, 8, 4),
  (158, 1, 9, 2, 6, 5, 1, 10, 5, 4, 6),
  (159, 0, 3, 10, 5, 6, 2, 11, 4, 3, 6),
  (160, 0, 12, 4, 0, 6, 2, 7, 3, 7, 5),
  (161, 7, 6, 2, 6, 5, 8, 4, 3, 6, 5),
  (162, 0, 0, 0, 9, 0, 0, 0, 12, 3, 6),
  (163, 1, 0, 0, 9, 1, 1, 0, 8, 7, 5),
  (164, 1, 0, 1, 9, 2, 3, 12, 3, 1, 6),
  (165, 2, 5, 8, 6, 6, 3, 9, 5, 5, 6),
  (166, 0, 2, 0, 9, 2, 1, 6, 1, 8, 4),
  (167, 0, 9, 6, 5, 6, 2, 1, 0, 9, 2),
  (168, 0, 12, 4, 2, 6, 1, 1, 2, 9, 3),
  (169, 10, 6, 1, 4, 5, 10, 6, 1, 4, 5),
  (170, 1, 4, 9, 6, 6, 3, 12, 3, 2, 6),
  (171, 0, 0, 3, 9, 3, 0, 8, 3, 7, 5),
  (172, 0, 3, 1, 9, 3, 0, 6, 8, 6, 6),
  (173, 1, 1, 11, 5, 6, 2, 4, 5, 8, 5),
  (174, 1, 3, 6, 8, 5, 2, 7, 11, 0, 7),
  (175, 3, 0, 2, 9, 3, 3, 8, 2, 7, 5),
  (176, 0, 0, 12, 4, 6, 1, 10, 5, 5, 6),
  (177, 1, 12, 0, 4, 5, 2, 10, 1, 6, 5),
  (178, 0, 5, 5, 8, 5, 0, 12, 4, 3, 6),
  (179, 1, 4, 0, 9, 3, 1, 13, 3, 0, 6),
  (180, 2, 2, 10, 6, 6, 3, 0, 11, 5, 6),
  (181, 0, 2, 7, 8, 5, 0, 3, 10, 6, 6),
  (182, 0, 2, 4, 9, 4, 1, 9, 10, 0, 7),
  (183, 1, 6, 12, 1, 7, 2, 1, 4, 9, 4),
  (184, 1, 9, 2, 7, 5, 1, 9, 10, 1, 7),
  (185, 0, 8, 11, 0, 7, 2, 10, 9, 0, 7),
  (186, 2, 4, 2, 9, 4, 3, 5, 12, 2, 7),
  (187, 0, 8, 11, 1, 7, 1, 13, 3, 2, 6),
  (188, 1, 0, 5, 9, 4, 8, 1, 5, 7, 5),
  (189, 0, 9, 6, 6, 6, 1, 6, 12, 2, 7),
  (190, 1, 9, 10, 2, 7, 2, 7, 3, 8, 5),
  (191, 0, 5, 2, 9, 4, 2, 4, 13, 1, 7),
  (192, 0, 8, 0, 8, 4, 0, 12, 4, 4, 6),
  (193, 0, 8, 11, 2, 7, 1, 0, 8, 8, 5),
  (194, 0, 0, 12, 5, 6, 0, 5, 13, 0, 7),
  (195, 1, 1, 11, 6, 6, 1, 12, 0, 5, 5),
  (196, 0, 5, 13, 1, 7, 1, 4, 9, 7, 6),
  (197, 1, 7, 7, 7, 6, 1, 13, 3, 3, 6),
  (198, 0, 6, 8, 7, 6, 1, 10, 5, 6, 6),
  (199, 1, 6, 12, 3, 7, 4, 7, 6, 7, 6),
  (200, 0, 0, 0, 10, 0, 1, 6, 1, 9, 4),
  (201, 0, 8, 3, 8, 5, 1, 0, 0, 10, 1),
  (202, 0, 5, 13, 2, 7, 0, 11, 9, 0, 7),
  (203, 0, 8, 11, 3, 7, 2, 10, 1, 7, 5),
  (204, 0, 2, 0, 10, 2, 0, 11, 9, 1, 7),
  (205, 2, 1, 0, 10, 2, 3, 8, 2, 8, 5),
  (206, 1, 1, 2, 10, 3, 1, 3, 14, 0, 7),
  (207, 0, 3, 10, 7, 6, 2, 4, 5, 9, 5),
  (208, 1, 3, 6, 9, 5, 1, 3, 14, 1, 7),
  (209, 0, 0, 3, 10, 3, 1, 12, 8, 0, 7),
  (210, 0, 3, 1, 10, 3, 0, 11, 9, 2, 7),
  (211, 1, 12, 8, 1, 7, 1, 13, 3, 4, 6),
  (212, 0, 5, 5, 9, 5, 0, 5, 13, 3, 7),
  (213, 1, 6, 12, 4, 7, 2, 11, 4, 6, 6),
  (214, 1, 3, 14, 2, 7, 1, 9, 2, 8, 5),
  (215, 0, 2, 7, 9, 5, 0, 9, 6, 7, 6),
  (216, 0, 0, 12, 6, 6, 2, 1, 7, 9, 5),
  (217, 0, 8, 11, 4, 7, 1, 4, 0, 10, 3),
  (218, 3, 3, 0, 10, 3, 4, 1, 1, 10, 3),
  (219, 1, 3, 3, 10, 4, 5, 4, 4, 9, 5),
  (220, 0, 2, 4, 10, 4, 0, 11, 1, 7, 5),
  (221, 1, 1, 11, 7, 6, 2, 1, 4, 10, 4),
  (222, 2, 13, 7, 0, 7, 2, 14, 2, 3, 6),
  (223, 3, 8, 10, 5, 7, 4, 6, 3, 9, 5),
  (224, 1, 3, 14, 3, 7, 1, 10, 5, 7, 6),
  (225, 10, 6, 9, 2, 7, 10, 6, 9, 2, 7),
  (226, 0, 5, 13, 4, 7, 0, 8, 0, 9, 4),
  (227, 1, 0, 8, 9, 5, 1, 7, 7, 8, 6),
  (228, 0, 6, 8, 8, 6, 3, 0, 11, 7, 6),
  (229, 0, 2, 15, 0, 7, 0, 5, 2, 10, 4),
  (230, 2, 1, 15, 0, 7, 2, 13, 7, 2, 7),
  (231, 0, 2, 15, 1, 7, 0, 15, 2, 1, 6),
  (232, 0, 12, 4, 6, 6, 1, 9, 10, 5, 7),
  (233, 2, 10, 1, 8, 5, 8, 4, 11, 4, 7),
  (234, 0, 11, 9, 4, 7, 3, 12, 3, 6, 6),
  (235, 0, 8, 3, 9, 5, 0, 8, 11, 5, 7),
  (236, 2, 2, 10, 8, 6, 2, 14, 2, 4, 6),
  (237, 0, 2, 15, 2, 7, 0, 3, 10, 8, 6),
  (238, 1, 3, 14, 4, 7, 1, 6, 1, 10, 4),
  (239, 2, 4, 13, 5, 7, 2, 11, 4, 7, 6),
  (240, 2, 13, 7, 3, 7, 5, 1, 14, 3, 7),
  (241, 1, 12, 8, 4, 7, 3, 2, 14, 4, 7)
]
  let valid (row : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
    let (n, x, y, z, w, s, a, b, c, d, t) := row
    decide (x^2+y^2+z^2+2*w^2=n) && decide (x+2*y+3*z=s^2) &&
      decide (a^2+b^2+c^2+2*d^2=n) && decide (a+2*b+3*c=t^2) &&
      (decide ((x,y,z,w) ≠ (a,b,c,d)) ||
        [0,1,3,5,7,14,15,16,25,30,33,84,169,225].contains n)
  have hRange : rows.map Prod.fst = List.range 242 := by rfl
  have hRows : rows.all valid = true := by rfl
  have hm : n ∈ rows.map Prod.fst := by
    rw [hRange]
    exact List.mem_range.mpr hn
  obtain ⟨witness, hw, rfl⟩ := List.mem_map.mp hm
  exact checked_row (List.all_eq_true.mp hRows witness hw)

end SquareLinearFourSquares

namespace OMA.R_oeis_a275344_R1

open OMA.S_oeis_a275344 (a)
open SquareLinearFourSquares

/-- At large indices, find two distinct squared linear sums and signed
quadruples. The strict lower bound forces the first three coordinates to
be positive after decoding. -/
def H1 : Prop :=
  ∀ n : ℕ, 841000000000 ≤ n → ∃ s t : ℕ, s ≠ t ∧
    13 * n < s ^ 4 ∧ 13 * n < t ^ 4 ∧
    (∃ x y z w : ℤ, x + 2 * y + 3 * z = (s : ℤ) ^ 2 ∧
      x ^ 2 + y ^ 2 + z ^ 2 + 2 * w ^ 2 = (n : ℤ)) ∧
    (∃ x y z w : ℤ, x + 2 * y + 3 * z = (t : ℤ) ^ 2 ∧
      x ^ 2 + y ^ 2 + z ^ 2 + 2 * w ^ 2 = (n : ℤ))

/-- Check the finite interval between the explicit small witnesses and the
large-index construction. -/
def H2 : Prop :=
  ∀ n : ℕ, 242 ≤ n → n < 841000000000 → 1 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275344.main := by
  intro upper middle n
  by_cases hn : n < 242
  · exact SquareLinearFourSquares.small_indices hn
  · have htwo : 1 < a n := by
      by_cases hcut : n < 841000000000
      · exact middle n (by omega) hcut
      obtain ⟨s, t, hst, hs, ht, ⟨x, y, z, w, hlin, hnorm⟩,
        ⟨x', y', z', w', hlin', hnorm'⟩⟩ := upper n (by omega)
      have hsquares : s ^ 2 ≠ t ^ 2 := by
        rcases lt_or_gt_of_ne hst with h | h
        · exact (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)).ne
        · exact (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)).ne.symm
      exact two_weighted_sums hsquares
        (nonnegative_representation hlin hnorm (by exact_mod_cast hs))
        (nonnegative_representation hlin' hnorm' (by exact_mod_cast ht))
    exact ⟨by omega, fun h => by omega⟩

end OMA.R_oeis_a275344_R1
