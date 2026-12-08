import OMAReductions.R_erdos_132_R1_H1_R2_H3_R1_H1_R1_H3_R1

-- Step erdos-132.R1.H1.R2.H3.R1.H1.R1.H3.R1.H1: hypothesis H1 of reduction erdos-132.R1.H1.R2.H3.R1.H1.R1.H3.R1
-- Credit: @MisterElmo
-- `dist_sq_eq` is copied from proofs/erdos-132.R1.H1.R2.H1.lean (@yhay81).
--
-- Proof. Squared distances X = a², Y = b², Z = c² (0 < X < Y < Z). Four planar points have Cayley–Menger
-- determinant 0 (`cm_zero`, one polynomial identity). For the shape, each further point has squared
-- distances to it in {X, Y, Z}: determinants of shape triples plus the point refute all but a few of
-- the 81 patterns (`single_*`); determinants of shape pairs plus two further points refute all but a
-- few pairs (`pair_*`); no three further points are pairwise consistent
-- (`shape_*`). Each refuted case is an exact `linear_combination` certificate (computed with sympy)
-- and sign facts.

open Finset
open scoped Classical

namespace Erdos132N7Ext

abbrev Pt := EuclideanSpace ℝ (Fin 2)

noncomputable def sd (p q : Pt) : ℝ := dist p q ^ 2

lemma dist_sq_eq (p q : Pt) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

lemma sd_comm (p q : Pt) : sd p q = sd q p := by unfold sd; rw [dist_comm]

set_option maxHeartbeats 0 in
/-- Cayley–Menger: four points of the plane span no volume. -/
lemma cm_zero (p0 p1 p2 p3 : Pt) :
    let x01 := sd p0 p1; let x02 := sd p0 p2; let x03 := sd p0 p3
    let x12 := sd p1 p2; let x13 := sd p1 p3; let x23 := sd p2 p3
    (-2)*x01^2*x23 + (-2)*x01*x02*x12 + 2*x01*x02*x13 + 2*x01*x02*x23 + 2*x01*x03*x12 + (-2)*x01*x03*x13 + 2*x01*x03*x23 + 2*x01*x12*x23 + 2*x01*x13*x23 + (-2)*x01*x23^2 + (-2)*x02^2*x13 + 2*x02*x03*x12 + 2*x02*x03*x13 + (-2)*x02*x03*x23 + 2*x02*x12*x13 + (-2)*x02*x13^2 + 2*x02*x13*x23 + (-2)*x03^2*x12 + (-2)*x03*x12^2 + 2*x03*x12*x13 + 2*x03*x12*x23 + (-2)*x12*x13*x23 = 0 := by
  simp only [sd, dist_sq_eq]
  ring

lemma cm_of {p0 p1 p2 p3 : Pt} {x01 x02 x03 x12 x13 x23 : ℝ} (h01 : sd p0 p1 = x01)
    (h02 : sd p0 p2 = x02) (h03 : sd p0 p3 = x03) (h12 : sd p1 p2 = x12) (h13 : sd p1 p3 = x13)
    (h23 : sd p2 p3 = x23) : (-2)*x01^2*x23 + (-2)*x01*x02*x12 + 2*x01*x02*x13 + 2*x01*x02*x23 + 2*x01*x03*x12 + (-2)*x01*x03*x13 + 2*x01*x03*x23 + 2*x01*x12*x23 + 2*x01*x13*x23 + (-2)*x01*x23^2 + (-2)*x02^2*x13 + 2*x02*x03*x12 + 2*x02*x03*x13 + (-2)*x02*x03*x23 + 2*x02*x12*x13 + (-2)*x02*x13^2 + 2*x02*x13*x23 + (-2)*x03^2*x12 + (-2)*x03*x12^2 + 2*x03*x12*x13 + 2*x03*x12*x23 + (-2)*x12*x13*x23 = 0 := by
  subst h01 h02 h03 h12 h13 h23
  exact cm_zero p0 p1 p2 p3

lemma sd_of_dist {p q : Pt} {x : ℝ} (h : dist p q = x) : sd p q = x ^ 2 := by unfold sd; rw [h]

lemma dsq {p q : Pt} {x : ℝ} (hx : 0 ≤ x) (h : sd p q = x ^ 2) : dist p q = x := by
  have h0 := dist_nonneg (x := p) (y := q)
  unfold sd at h
  nlinarith [sq_nonneg (dist p q - x), sq_nonneg (dist p q + x)]

/-- Pairs at distance `b` among seven listed points, read off a table of distance labels. -/
lemma count7 (A : Finset Pt) (x0 x1 x2 x3 x4 x5 x6 : Pt)
    (hA : ∀ x ∈ A, x = x0 ∨ x = x1 ∨ x = x2 ∨ x = x3 ∨ x = x4 ∨ x = x5 ∨ x = x6)
    (v : Fin 3 → ℝ) (hv : Function.Injective v) (T : Fin 7 → Fin 7 → Fin 3)
    (hT : ∀ i j : Fin 7, i ≠ j →
      dist (![x0, x1, x2, x3, x4, x5, x6] i) (![x0, x1, x2, x3, x4, x5, x6] j) = v (T i j)) (k : Fin 3) :
    (A.offDiag.filter (fun p => dist p.1 p.2 = v k)).card ≤
      (univ.filter (fun ij : Fin 7 × Fin 7 => ij.1 ≠ ij.2 ∧ T ij.1 ij.2 = k)).card := by
  set f : Fin 7 → Pt := ![x0, x1, x2, x3, x4, x5, x6] with hf
  have hAf : ∀ x ∈ A, ∃ i, f i = x := by
    intro x hx
    rcases hA x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩]
  calc (A.offDiag.filter (fun p => dist p.1 p.2 = v k)).card
      ≤ ((univ.filter (fun ij : Fin 7 × Fin 7 => ij.1 ≠ ij.2 ∧ T ij.1 ij.2 = k)).image
          (fun ij => (f ij.1, f ij.2))).card := by
        apply Finset.card_le_card
        rintro ⟨x, y⟩ hxy
        rw [Finset.mem_filter, Finset.mem_offDiag] at hxy
        obtain ⟨⟨hx, hy, hne⟩, hd⟩ := hxy
        obtain ⟨i, rfl⟩ := hAf x hx
        obtain ⟨j, rfl⟩ := hAf y hy
        have hij : i ≠ j := fun h => hne (by rw [h])
        exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij,
          hv ((hT i j hij).symm.trans hd)⟩, rfl⟩
    _ ≤ _ := Finset.card_image_le

set_option maxHeartbeats 0 in
/-- One further point next to the square. -/
lemma single_square (p0 p1 p2 p3 r : Pt) (X Y Z : ℝ) (hX : 0 < X) (hXY : X < Y) (hYZ : Y < Z)
    (hR : Y = 2*X) (h01 : sd p0 p1 = X) (h02 : sd p0 p2 = Y) (h03 : sd p0 p3 = X) (h12 : sd p1 p2 = X) (h13 : sd p1 p3 = Y) (h23 : sd p2 p3 = X)
    (h0 : sd p0 r = X ∨ sd p0 r = Y ∨ sd p0 r = Z) (h1 : sd p1 r = X ∨ sd p1 r = Y ∨ sd p1 r = Z) (h2 : sd p2 r = X ∨ sd p2 r = Y ∨ sd p2 r = Z) (h3 : sd p3 r = X ∨ sd p3 r = Y ∨ sd p3 r = Z) :
    (sd p0 r = X ∧ sd p1 r = X ∧ sd p2 r = Z ∧ sd p3 r = Z ∧ X^2 + (-4)*X*Z + Z^2 = 0) ∨ (sd p0 r = X ∧ sd p1 r = Z ∧ sd p2 r = Z ∧ sd p3 r = X ∧ X^2 + (-4)*X*Z + Z^2 = 0) ∨ (sd p0 r = Y ∧ sd p1 r = Y ∧ sd p2 r = Z ∧ sd p3 r = Z ∧ 2*X^2 + (-6)*X*Z + Z^2 = 0) ∨ (sd p0 r = Y ∧ sd p1 r = Z ∧ sd p2 r = Z ∧ sd p3 r = Y ∧ 2*X^2 + (-6)*X*Z + Z^2 = 0) ∨ (sd p0 r = Z ∧ sd p1 r = X ∧ sd p2 r = X ∧ sd p3 r = Z ∧ X^2 + (-4)*X*Z + Z^2 = 0) ∨ (sd p0 r = Z ∧ sd p1 r = Y ∧ sd p2 r = Y ∧ sd p3 r = Z ∧ 2*X^2 + (-6)*X*Z + Z^2 = 0) ∨ (sd p0 r = Z ∧ sd p1 r = Z ∧ sd p2 r = X ∧ sd p3 r = X ∧ X^2 + (-4)*X*Z + Z^2 = 0) ∨ (sd p0 r = Z ∧ sd p1 r = Z ∧ sd p2 r = Y ∧ sd p3 r = Y ∧ 2*X^2 + (-6)*X*Z + Z^2 = 0) := by
  have sg0 : 0 < X := hX
  have sg1 : 0 < Z := by linarith
  have sg2 : 2*X^2 + (-1)*Z^2 < 0 := by
    have he : 0 < Z - 2*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg3 : 2*X + (-1)*Z < 0 := by
    have he : 0 < Z - 2*X := by linarith
    nlinarith [mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg4 : 0 < 2*X + Z := by
    have he : 0 < Z - 2*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg5 : X + (-2)*Z < 0 := by
    have he : 0 < Z - 2*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3
  all_goals
    have e0 := cm_of h01 h02 h0 h12 h1 h2
    have e1 := cm_of h01 h03 h0 h13 h1 h3
    have e2 := cm_of h02 h03 h0 h23 h2 h3
    have e3 := cm_of h12 h13 h1 h23 h2 h3
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/4)) * e0 + ((-1/2)*X^2 + (1/2)*X*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination (1) * e0 + ((-1/2)) * e1 + (X*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((1/4)) * e0 + ((1/2)) * e1 + ((-1/2)) * e2 + ((-1/2)*X^2 + (3/2)*X*Y + X*Z + (-1)*Y*Z + (-1)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/2)) * e0 + (1) * e1 + (X*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/6)) * e2 + ((-2/3)*X^2 + (1/3)*Y^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((11/12)) * e0 + ((-3/4)) * e1 + ((-1/4)) * e2 + ((3/4)) * e3 + ((-2/3)*X^2 + (4/3)*X*Y + 3*Y^2 + (-3/2)*Y*Z + (-1/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((1/2)) * e0 + ((1/4)) * e1 + ((-1/2)) * e3 + ((-1/2)*X^2 + (3/2)*X*Y + X*Z + (-1)*Y*Z + (-1)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-3/4)) * e0 + ((11/12)) * e1 + ((3/4)) * e2 + ((-1/4)) * e3 + ((-2/3)*X^2 + (4/3)*X*Y + 3*Y^2 + (-3/2)*Y*Z + (-1/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    have hrel : X^2 + (-4)*X*Z + Z^2 = 0 := by
      have hF : (1) * (X) * (X^2 + (-4)*X*Z + Z^2) = 0 := by
        linear_combination ((-1/2)) * e2 + (X*Z + (-1)*Y*Z) * hR
      exact (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0))
    exact Or.inl (⟨h0, h1, h2, h3, hrel⟩)
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/2)) * e1 + (1) * e2 + (X*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/16)) * e0 + ((1/8)) * e1 + ((-1/2)*X^2 + (-1/4)*X*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((1/2)) * e1 + ((-1/2)) * e2 + ((-1)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/6)) * e0 + ((-2/3)*X^2 + (1/3)*Y^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/2)) * e0 + (2) * e1 + ((-1)) * e3 + (Y^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((1/3)) * e0 + ((-1/2)) * e1 + ((-1/3)) * e2 + ((2/3)) * e3 + ((-2/3)*X*Y + 2*Y^2 + (-1)*Y*Z + (-2/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((3/4)) * e0 + ((11/12)) * e1 + ((-3/4)) * e2 + ((-1/4)) * e3 + ((-2/3)*X^2 + (4/3)*X*Y + 3*Y^2 + (-3/2)*Y*Z + (-1/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination (1) * e0 + ((7/8)) * e1 + ((-3/4)) * e3 + ((-1)*X^2 + (1/4)*X*Y + 2*X*Z + (17/4)*Y^2 + (-1/2)*Y*Z + (-3/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-1)) * e0 + ((-5/2)) * e1 + (1) * e2 + (2) * e3 + ((-2)*X*Y + (-4)*Y^2 + 3*Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-1/2)) * e0 + ((1/2)) * e1 + ((1/4)) * e2 + ((-1/2)*X^2 + (3/2)*X*Y + X*Z + (-1)*Y*Z + (-1)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-1/2)) * e0 + ((1/2)) * e1 + ((-1)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (X) * (2*X^2 + (-1)*Z^2) = 0 := by
      linear_combination ((-1/2)) * e0 + ((1/4)) * e1 + (X^2 + (1/2)*X*Y + (-1)*Y*Z + (-1/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg2))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-1/4)) * e0 + ((-3/4)) * e1 + ((11/12)) * e2 + ((3/4)) * e3 + ((-2/3)*X^2 + (4/3)*X*Y + 3*Y^2 + (-3/2)*Y*Z + (-1/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-1/3)) * e0 + ((-1/2)) * e1 + ((1/3)) * e2 + ((2/3)) * e3 + ((-2/3)*X*Y + 2*Y^2 + (-1)*Y*Z + (-2/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (X) * (2*X + (-1)*Z) * (2*X + Z) = 0 := by
      linear_combination (2) * e0 + ((-15/4)) * e1 + ((3/2)) * e3 + ((5/2)*X*Y + 6*Y^2 + (-6)*Y*Z + (-1/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg3)) (ne_of_gt sg4))
  ·
    have hrel : X^2 + (-4)*X*Z + Z^2 = 0 := by
      have hF : (1) * (X) * (X^2 + (-4)*X*Z + Z^2) = 0 := by
        linear_combination ((-1/2)) * e0 + (X*Z + (-1)*Y*Z) * hR
      exact (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0))
    exact Or.inr (Or.inl (⟨h0, h1, h2, h3, hrel⟩))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination (1) * e0 + ((-5/2)) * e1 + ((-1)) * e2 + (2) * e3 + ((-2)*X*Y + (-4)*Y^2 + 3*Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-1/4)) * e1 + ((1/2)) * e3 + ((-1/2)*X*Y + Y*Z + (-1/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/2)) * e0 + (1) * e3 + (X*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/6)) * e1 + ((-2/3)*X^2 + (1/3)*Y^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((11/12)) * e0 + ((3/4)) * e1 + ((-1/4)) * e2 + ((-3/4)) * e3 + ((-2/3)*X^2 + (4/3)*X*Y + 3*Y^2 + (-3/2)*Y*Z + (-1/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/8)) * e0 + ((-1/16)) * e1 + ((-1/2)*X^2 + (-1/4)*X*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination (2) * e0 + ((-1/2)) * e1 + ((-1)) * e2 + (Y^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((7/8)) * e0 + (1) * e1 + ((-3/4)) * e2 + ((-1)*X^2 + (1/4)*X*Y + 2*X*Z + (17/4)*Y^2 + (-1/2)*Y*Z + (-3/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((1/2)) * e0 + ((-1/2)) * e3 + ((-1)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-1/2)) * e0 + ((1/3)) * e1 + ((2/3)) * e2 + ((-1/3)) * e3 + ((-2/3)*X*Y + 2*Y^2 + (-1)*Y*Z + (-2/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-5/2)) * e0 + ((-1)) * e1 + (2) * e2 + (1) * e3 + ((-2)*X*Y + (-4)*Y^2 + 3*Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/6)) * e0 + ((-2/3)*X^2 + (1/3)*Y^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/2)) * e0 + ((-1)) * e1 + (2) * e3 + (Y^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((1/3)) * e0 + ((2/3)) * e1 + ((-1/3)) * e2 + ((-1/2)) * e3 + ((-2/3)*X*Y + 2*Y^2 + (-1)*Y*Z + (-2/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1)) * e0 + ((-1/2)) * e1 + (2) * e2 + (Y^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/12)) * e0 + ((-1/2)*X^2 + (-1/3)*X*Y + (1/6)*Y^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((1/12)) * e0 + (1) * e1 + ((-3/4)) * e2 + ((-1/3)*X*Y + (2/3)*Y^2 + (3/2)*Y*Z + (-3/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((2/3)) * e0 + ((1/3)) * e1 + ((-1/2)) * e2 + ((-1/3)) * e3 + ((-2/3)*X*Y + 2*Y^2 + (-1)*Y*Z + (-2/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination (1) * e0 + ((1/12)) * e1 + ((-3/4)) * e3 + ((-1/3)*X*Y + (2/3)*Y^2 + (3/2)*Y*Z + (-3/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    have hrel : 2*X^2 + (-6)*X*Z + Z^2 = 0 := by
      have hF : (1) * (X) * (2*X^2 + (-6)*X*Z + Z^2) = 0 := by
        linear_combination ((-1/2)) * e2 + ((-1)*X^2 + 3*X*Z + (-1)*Y*Z) * hR
      exact (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0))
    exact Or.inr (Or.inr (Or.inl (⟨h0, h1, h2, h3, hrel⟩)))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-1/4)) * e0 + ((3/4)) * e1 + ((11/12)) * e2 + ((-3/4)) * e3 + ((-2/3)*X^2 + (4/3)*X*Y + 3*Y^2 + (-3/2)*Y*Z + (-1/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-1/3)) * e0 + ((2/3)) * e1 + ((1/3)) * e2 + ((-1/2)) * e3 + ((-2/3)*X*Y + 2*Y^2 + (-1)*Y*Z + (-2/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (X) * (2*X + (-1)*Z) * (2*X + Z) = 0 := by
      linear_combination (2) * e0 + ((3/2)) * e1 + ((-15/4)) * e3 + ((5/2)*X*Y + 6*Y^2 + (-6)*Y*Z + (-1/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg3)) (ne_of_gt sg4))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-3/4)) * e0 + (1) * e1 + ((7/8)) * e2 + ((-1)*X^2 + (1/4)*X*Y + 2*X*Z + (17/4)*Y^2 + (-1/2)*Y*Z + (-3/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-3/4)) * e0 + (1) * e1 + ((1/12)) * e2 + ((-1/3)*X*Y + (2/3)*Y^2 + (3/2)*Y*Z + (-3/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (2*X + (-1)*Z) * (X) * (X) = 0 := by
      linear_combination ((-1/8)) * e0 + ((1/8)) * e1 + (X^2 + (1/2)*X*Y + (-1/2)*X*Z + (1/4)*Y^2 + (-1/4)*Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg3)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination (2) * e0 + ((-1)) * e1 + ((-5/2)) * e2 + (1) * e3 + ((-2)*X*Y + (-4)*Y^2 + 3*Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    have hrel : 2*X^2 + (-6)*X*Z + Z^2 = 0 := by
      have hF : (1) * (X) * (2*X^2 + (-6)*X*Z + Z^2) = 0 := by
        linear_combination ((-1/2)) * e0 + ((-1)*X^2 + 3*X*Z + (-1)*Y*Z) * hR
      exact (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0))
    exact Or.inr (Or.inr (Or.inr (Or.inl (⟨h0, h1, h2, h3, hrel⟩))))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-1/3)) * e0 + ((-1/12)) * e1 + ((3/4)) * e3 + ((-1/3)*X*Y + (-1/3)*Y^2 + (7/6)*Y*Z + (-1/6)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((1/2)) * e0 + ((-1/2)) * e1 + ((1/4)) * e3 + ((-1/2)*X^2 + (3/2)*X*Y + X*Z + (-1)*Y*Z + (-1)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-3/4)) * e0 + ((-1/4)) * e1 + ((3/4)) * e2 + ((11/12)) * e3 + ((-2/3)*X^2 + (4/3)*X*Y + 3*Y^2 + (-3/2)*Y*Z + (-1/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    have hrel : X^2 + (-4)*X*Z + Z^2 = 0 := by
      have hF : (1) * (X) * (X^2 + (-4)*X*Z + Z^2) = 0 := by
        linear_combination ((-1/2)) * e1 + (X*Z + (-1)*Y*Z) * hR
      exact (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h0, h1, h2, h3, hrel⟩)))))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((1/2)) * e0 + ((-1/2)) * e1 + ((-1)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-1/2)) * e0 + ((-1/3)) * e1 + ((2/3)) * e2 + ((1/3)) * e3 + ((-2/3)*X*Y + 2*Y^2 + (-1)*Y*Z + (-2/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-5/2)) * e0 + (1) * e1 + (2) * e2 + ((-1)) * e3 + ((-2)*X*Y + (-4)*Y^2 + 3*Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (X) * (2*X^2 + (-1)*Z^2) = 0 := by
      linear_combination ((1/4)) * e0 + ((-1/2)) * e1 + (X^2 + (1/2)*X*Y + (-1)*Y*Z + (-1/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg2))
  ·
    exfalso
    have hF : ((-1)) * (X) * (2*X + (-1)*Z) * (2*X + Z) = 0 := by
      linear_combination ((-15/4)) * e0 + (2) * e1 + ((3/2)) * e2 + ((5/2)*X*Y + 6*Y^2 + (-6)*Y*Z + (-1/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg3)) (ne_of_gt sg4))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-1/4)) * e0 + ((1/2)) * e2 + ((-1/2)*X*Y + Y*Z + (-1/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((3/4)) * e0 + ((-1/4)) * e1 + ((-3/4)) * e2 + ((11/12)) * e3 + ((-2/3)*X^2 + (4/3)*X*Y + 3*Y^2 + (-3/2)*Y*Z + (-1/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination (1) * e0 + ((-3/4)) * e1 + ((7/8)) * e3 + ((-1)*X^2 + (1/4)*X*Y + 2*X*Z + (17/4)*Y^2 + (-1/2)*Y*Z + (-3/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-1)) * e0 + (2) * e1 + (1) * e2 + ((-5/2)) * e3 + ((-2)*X*Y + (-4)*Y^2 + 3*Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((2/3)) * e0 + ((-1/3)) * e1 + ((-1/2)) * e2 + ((1/3)) * e3 + ((-2/3)*X*Y + 2*Y^2 + (-1)*Y*Z + (-2/3)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination (1) * e0 + ((-3/4)) * e1 + ((1/12)) * e3 + ((-1/3)*X*Y + (2/3)*Y^2 + (3/2)*Y*Z + (-3/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    have hrel : 2*X^2 + (-6)*X*Z + Z^2 = 0 := by
      have hF : (1) * (X) * (2*X^2 + (-6)*X*Z + Z^2) = 0 := by
        linear_combination ((-1/2)) * e1 + ((-1)*X^2 + 3*X*Z + (-1)*Y*Z) * hR
      exact (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h0, h1, h2, h3, hrel⟩))))))
  ·
    exfalso
    have hF : ((-1)) * (X) * (2*X + (-1)*Z) * (2*X + Z) = 0 := by
      linear_combination ((3/2)) * e0 + (2) * e1 + ((-15/4)) * e2 + ((5/2)*X*Y + 6*Y^2 + (-6)*Y*Z + (-1/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg3)) (ne_of_gt sg4))
  ·
    exfalso
    have hF : ((-1)) * (2*X + (-1)*Z) * (X) * (X) = 0 := by
      linear_combination ((1/8)) * e0 + ((-1/8)) * e1 + (X^2 + (1/2)*X*Y + (-1/2)*X*Z + (1/4)*Y^2 + (-1/4)*Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg3)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-1/12)) * e0 + ((-1/3)) * e1 + ((3/4)) * e2 + ((-1/3)*X*Y + (-1/3)*Y^2 + (7/6)*Y*Z + (-1/6)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    have hrel : X^2 + (-4)*X*Z + Z^2 = 0 := by
      have hF : (1) * (X) * (X^2 + (-4)*X*Z + Z^2) = 0 := by
        linear_combination ((-1/2)) * e0 + (X*Z + (-1)*Y*Z) * hR
      exact (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h0, h1, h2, h3, hrel⟩)))))))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination (1) * e0 + (2) * e1 + ((-1)) * e2 + ((-5/2)) * e3 + ((-2)*X*Y + (-4)*Y^2 + 3*Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((1/2)) * e1 + ((-1/4)) * e3 + ((-1/2)*X*Y + Y*Z + (-1/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination (2) * e0 + (1) * e1 + ((-5/2)) * e2 + ((-1)) * e3 + ((-2)*X*Y + (-4)*Y^2 + 3*Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    have hrel : 2*X^2 + (-6)*X*Z + Z^2 = 0 := by
      have hF : (1) * (X) * (2*X^2 + (-6)*X*Z + Z^2) = 0 := by
        linear_combination ((-1/2)) * e0 + ((-1)*X^2 + 3*X*Z + (-1)*Y*Z) * hR
      exact (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h0, h1, h2, h3, hrel⟩)))))))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((-1/3)) * e0 + ((3/4)) * e1 + ((-1/12)) * e3 + ((-1/3)*X*Y + (-1/3)*Y^2 + (7/6)*Y*Z + (-1/6)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((1/2)) * e0 + ((-1/4)) * e2 + ((-1/2)*X*Y + Y*Z + (-1/2)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((3/4)) * e0 + ((-1/3)) * e1 + ((-1/12)) * e2 + ((-1/3)*X*Y + (-1/3)*Y^2 + (7/6)*Y*Z + (-1/6)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (X + (-2)*Z) * (X) * (X) = 0 := by
      linear_combination ((1/4)) * e0 + ((1/2)*X^2 + (-1)*X*Z + (1/2)*Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg5)) (ne_of_gt sg0)) (ne_of_gt sg0))

set_option maxHeartbeats 0 in
/-- Two further points next to the square. -/
lemma pair_square (p0 p1 p2 p3 r s : Pt) (X Y Z : ℝ) (hX : 0 < X) (hXY : X < Y) (hYZ : Y < Z)
    (hR : Y = 2*X) (h01 : sd p0 p1 = X) (h02 : sd p0 p2 = Y) (h03 : sd p0 p3 = X) (h12 : sd p1 p2 = X) (h13 : sd p1 p3 = Y) (h23 : sd p2 p3 = X)
    (hr : (sd p0 r = X ∧ sd p1 r = X ∧ sd p2 r = Z ∧ sd p3 r = Z ∧ X^2 + (-4)*X*Z + Z^2 = 0) ∨ (sd p0 r = X ∧ sd p1 r = Z ∧ sd p2 r = Z ∧ sd p3 r = X ∧ X^2 + (-4)*X*Z + Z^2 = 0) ∨ (sd p0 r = Y ∧ sd p1 r = Y ∧ sd p2 r = Z ∧ sd p3 r = Z ∧ 2*X^2 + (-6)*X*Z + Z^2 = 0) ∨ (sd p0 r = Y ∧ sd p1 r = Z ∧ sd p2 r = Z ∧ sd p3 r = Y ∧ 2*X^2 + (-6)*X*Z + Z^2 = 0) ∨ (sd p0 r = Z ∧ sd p1 r = X ∧ sd p2 r = X ∧ sd p3 r = Z ∧ X^2 + (-4)*X*Z + Z^2 = 0) ∨ (sd p0 r = Z ∧ sd p1 r = Y ∧ sd p2 r = Y ∧ sd p3 r = Z ∧ 2*X^2 + (-6)*X*Z + Z^2 = 0) ∨ (sd p0 r = Z ∧ sd p1 r = Z ∧ sd p2 r = X ∧ sd p3 r = X ∧ X^2 + (-4)*X*Z + Z^2 = 0) ∨ (sd p0 r = Z ∧ sd p1 r = Z ∧ sd p2 r = Y ∧ sd p3 r = Y ∧ 2*X^2 + (-6)*X*Z + Z^2 = 0))
    (hs : (sd p0 s = X ∧ sd p1 s = X ∧ sd p2 s = Z ∧ sd p3 s = Z ∧ X^2 + (-4)*X*Z + Z^2 = 0) ∨ (sd p0 s = X ∧ sd p1 s = Z ∧ sd p2 s = Z ∧ sd p3 s = X ∧ X^2 + (-4)*X*Z + Z^2 = 0) ∨ (sd p0 s = Y ∧ sd p1 s = Y ∧ sd p2 s = Z ∧ sd p3 s = Z ∧ 2*X^2 + (-6)*X*Z + Z^2 = 0) ∨ (sd p0 s = Y ∧ sd p1 s = Z ∧ sd p2 s = Z ∧ sd p3 s = Y ∧ 2*X^2 + (-6)*X*Z + Z^2 = 0) ∨ (sd p0 s = Z ∧ sd p1 s = X ∧ sd p2 s = X ∧ sd p3 s = Z ∧ X^2 + (-4)*X*Z + Z^2 = 0) ∨ (sd p0 s = Z ∧ sd p1 s = Y ∧ sd p2 s = Y ∧ sd p3 s = Z ∧ 2*X^2 + (-6)*X*Z + Z^2 = 0) ∨ (sd p0 s = Z ∧ sd p1 s = Z ∧ sd p2 s = X ∧ sd p3 s = X ∧ X^2 + (-4)*X*Z + Z^2 = 0) ∨ (sd p0 s = Z ∧ sd p1 s = Z ∧ sd p2 s = Y ∧ sd p3 s = Y ∧ 2*X^2 + (-6)*X*Z + Z^2 = 0))
    (hrs : sd r s = X ∨ sd r s = Y ∨ sd r s = Z) :
    (sd p0 r = X ∧ sd p1 r = X ∧ sd p2 r = Z ∧ sd p3 r = Z ∧ sd p0 s = X ∧ sd p1 s = Z ∧ sd p2 s = Z ∧ sd p3 s = X ∧ sd r s = Z) ∨ (sd p0 r = X ∧ sd p1 r = X ∧ sd p2 r = Z ∧ sd p3 r = Z ∧ sd p0 s = Z ∧ sd p1 s = X ∧ sd p2 s = X ∧ sd p3 s = Z ∧ sd r s = Z) ∨ (sd p0 r = X ∧ sd p1 r = Z ∧ sd p2 r = Z ∧ sd p3 r = X ∧ sd p0 s = X ∧ sd p1 s = X ∧ sd p2 s = Z ∧ sd p3 s = Z ∧ sd r s = Z) ∨ (sd p0 r = X ∧ sd p1 r = Z ∧ sd p2 r = Z ∧ sd p3 r = X ∧ sd p0 s = Z ∧ sd p1 s = Z ∧ sd p2 s = X ∧ sd p3 s = X ∧ sd r s = Z) ∨ (sd p0 r = Z ∧ sd p1 r = X ∧ sd p2 r = X ∧ sd p3 r = Z ∧ sd p0 s = X ∧ sd p1 s = X ∧ sd p2 s = Z ∧ sd p3 s = Z ∧ sd r s = Z) ∨ (sd p0 r = Z ∧ sd p1 r = X ∧ sd p2 r = X ∧ sd p3 r = Z ∧ sd p0 s = Z ∧ sd p1 s = Z ∧ sd p2 s = X ∧ sd p3 s = X ∧ sd r s = Z) ∨ (sd p0 r = Z ∧ sd p1 r = Z ∧ sd p2 r = X ∧ sd p3 r = X ∧ sd p0 s = X ∧ sd p1 s = Z ∧ sd p2 s = Z ∧ sd p3 s = X ∧ sd r s = Z) ∨ (sd p0 r = Z ∧ sd p1 r = Z ∧ sd p2 r = X ∧ sd p3 r = X ∧ sd p0 s = Z ∧ sd p1 s = X ∧ sd p2 s = X ∧ sd p3 s = Z ∧ sd r s = Z) := by
  have sg0 : 0 < Z := by linarith
  have sg1 : 0 < X := hX
  have sg2 : X + (-1)*Z < 0 := by
    have he : 0 < Z - 2*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg3 : 0 < X + Z := by
    have he : 0 < Z - 2*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  rcases hr with ⟨r0, r1, r2, r3, fr⟩ | ⟨r0, r1, r2, r3, fr⟩ | ⟨r0, r1, r2, r3, fr⟩ | ⟨r0, r1, r2, r3, fr⟩ | ⟨r0, r1, r2, r3, fr⟩ | ⟨r0, r1, r2, r3, fr⟩ | ⟨r0, r1, r2, r3, fr⟩ | ⟨r0, r1, r2, r3, fr⟩ <;> rcases hs with ⟨s0, s1, s2, s3, fs⟩ | ⟨s0, s1, s2, s3, fs⟩ | ⟨s0, s1, s2, s3, fs⟩ | ⟨s0, s1, s2, s3, fs⟩ | ⟨s0, s1, s2, s3, fs⟩ | ⟨s0, s1, s2, s3, fs⟩ | ⟨s0, s1, s2, s3, fs⟩ | ⟨s0, s1, s2, s3, fs⟩ <;> rcases hrs with hx | hx | hx
  all_goals
    have e0 := cm_of h01 r0 s0 r1 s1 hx
    have e1 := cm_of h02 r0 s0 r2 s2 hx
    have e2 := cm_of h03 r0 s0 r3 s3 hx
    have e3 := cm_of h12 r1 s1 r2 s2 hx
    have e4 := cm_of h13 r1 s1 r3 s3 hx
    have e5 := cm_of h23 r2 s2 r3 s3 hx
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/8)) * e0 + ((1/8)) * e5
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/8)) * e1 + ((1/8)) * e2 + ((1/8)) * e5 + ((-1/2)*X*Z + (-1/2)*Y^2 + (1/2)*Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((3/16)) * e0 + ((1/16)) * e5
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/8)) * e0 + ((1/8)) * e3 + ((-1/8)) * e4 + ((-1/4)*X*Y + (1/4)*Z^2) * hR + ((-1/4)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/8)) * e0 + ((1/24)) * e1 + ((-1/24)) * e3 + ((-1/16)) * e4 + ((1/12)*X*Y + (-1/2)*X*Z + (-1/12)*Y^2 + (1/12)*Y*Z + (1/3)*Z^2) * hR + ((-1/3)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exact Or.inl (⟨r0, r1, r2, r3, s0, s1, s2, s3, hx⟩)
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/8)) * e0 + ((-1/8)) * e1 + ((1/8)) * e2 + ((-1/4)*X*Y + (1/4)*Z^2) * hR + ((-1/4)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/8)) * e0 + ((-1/16)) * e1 + ((-1/24)) * e2 + ((1/24)) * e4 + ((1/12)*X*Y + (-1/2)*X*Z + (-1/12)*Y^2 + (1/12)*Y*Z + (1/3)*Z^2) * hR + ((-1/3)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exact Or.inr (Or.inl (⟨r0, r1, r2, r3, s0, s1, s2, s3, hx⟩))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/6)) * e0 + ((-1/6)) * e1 + ((1/12)) * e2 + ((-1/3)*X*Y + (1/3)*Z^2) * hR + ((-1/3)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/8)) * e0 + ((-1/16)) * e1 + ((-1/2)*X*Z + (-1/4)*Y^2 + (1/4)*Y*Z + (1/4)*Z^2) * hR + ((-1/4)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/4)) * e0 + ((1/4)) * e1 + ((-1/4)) * e2 + ((-1)*X*Z + (1/2)*Y*Z + (-1/2)*Z^2) * hR + ((-1/2)*Y) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/8)) * e0 + ((1/8)) * e3 + ((-1/8)) * e4 + ((-1/4)*X*Y + (1/4)*Z^2) * hR + ((-1/4)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/8)) * e0 + ((1/24)) * e1 + ((-1/24)) * e3 + ((-1/16)) * e4 + ((1/12)*X*Y + (-1/2)*X*Z + (-1/12)*Y^2 + (1/12)*Y*Z + (1/3)*Z^2) * hR + ((-1/3)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exact Or.inr (Or.inr (Or.inl (⟨r0, r1, r2, r3, s0, s1, s2, s3, hx⟩)))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/8)) * e2 + ((1/8)) * e3
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/8)) * e0 + ((-1/8)) * e1 + ((1/8)) * e3 + ((-1/2)*X*Z + (-1/2)*Y^2 + (1/2)*Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((3/16)) * e2 + ((1/16)) * e3
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/12)) * e0 + ((-1/6)) * e1 + ((1/6)) * e2 + ((-1/3)*X*Y + (1/3)*Z^2) * hR + ((-1/3)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/16)) * e1 + ((1/8)) * e2 + ((-1/2)*X*Z + (-1/4)*Y^2 + (1/4)*Y*Z + (1/4)*Z^2) * hR + ((-1/4)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/4)) * e0 + ((1/4)) * e1 + ((-1/4)) * e2 + ((-1)*X*Z + (1/2)*Y*Z + (-1/2)*Z^2) * hR + ((-1/2)*Y) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/8)) * e0 + ((-1/8)) * e1 + ((1/8)) * e2 + ((-1/4)*X*Y + (1/4)*Z^2) * hR + ((-1/4)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/24)) * e0 + ((-1/16)) * e1 + ((1/8)) * e2 + ((1/24)) * e4 + ((1/12)*X*Y + (-1/2)*X*Z + (-1/12)*Y^2 + (1/12)*Y*Z + (1/3)*Z^2) * hR + ((-1/3)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exact Or.inr (Or.inr (Or.inr (Or.inl (⟨r0, r1, r2, r3, s0, s1, s2, s3, hx⟩))))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/40)) * e0 + ((1/10)) * e1 + ((-1/10)) * e2 + ((3/40)) * e5 + ((-1/5)*X*Y + (-2/5)*X*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/32)) * e0 + ((1/16)) * e1 + ((-1/16)) * e2 + ((1/32)) * e5 + ((-1/2)*X*Z + (-1/4)*Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((3/8)) * e1 + ((-3/8)) * e2 + ((-1/8)) * e5 + ((-3/4)*Y*Z + (-3/4)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/20)) * e0 + ((1/8)) * e1 + ((1/20)) * e3 + ((-1/40)) * e4 + ((-1/5)*X*Y + (-2/5)*X*Z + (-3/20)*Y^2 + (3/10)*Y*Z + (-3/20)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/12)) * e0 + ((-1/12)) * e3 + ((-2/3)*X*Z + (1/6)*Y^2 + (-1/2)*Y*Z + (1/2)*Z^2) * hR + ((-1/6)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/8)) * e0 + ((1/4)) * e1 + ((-3/8)) * e3 + ((1/8)) * e4 + ((-3/4)*Y*Z + (-3/4)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/20)) * e0 + ((-1/40)) * e1 + ((1/20)) * e2 + ((1/8)) * e4 + ((-1/5)*X*Y + (-2/5)*X*Z + (-3/20)*Y^2 + (3/10)*Y*Z + (-3/20)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/12)) * e0 + ((-1/12)) * e2 + ((-2/3)*X*Z + (1/6)*Y^2 + (-1/2)*Y*Z + (1/2)*Z^2) * hR + ((-1/6)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/8)) * e0 + ((1/8)) * e1 + ((-3/8)) * e2 + ((1/4)) * e4 + ((-3/4)*Y*Z + (-3/4)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((3/28)) * e0 + ((1/28)) * e1 + ((-1/21)) * e2 + ((-5/42)*X^2 + (1/42)*X*Y + (-3/7)*X*Z + (-5/42)*Y^2 + (4/21)*Y*Z + (-1/42)*Z^2) * hR + ((-1/21)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/16)) * e0 + ((1/16)) * e1 + ((-1/16)) * e2 + ((-1/2)*X*Z + (-1/8)*Y^2 + (-1/8)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/18)) * e1 + ((-1/18)) * e2 + ((-1/9)*X*Y + (-4/9)*X*Z + (-1/9)*Y^2 + (1/9)*Y*Z + (-1/9)*Z^2) * hR + ((-1/9)*Y) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/20)) * e0 + ((1/8)) * e1 + ((1/20)) * e3 + ((-1/40)) * e4 + ((-1/5)*X*Y + (-2/5)*X*Z + (-3/20)*Y^2 + (3/10)*Y*Z + (-3/20)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/12)) * e0 + ((-1/12)) * e3 + ((-2/3)*X*Z + (1/6)*Y^2 + (-1/2)*Y*Z + (1/2)*Z^2) * hR + ((-1/6)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/8)) * e0 + ((1/4)) * e1 + ((-3/8)) * e3 + ((1/8)) * e4 + ((-3/4)*Y*Z + (-3/4)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/10)) * e0 + ((1/10)) * e1 + ((1/40)) * e2 + ((3/40)) * e3 + ((-1/5)*X*Y + (-2/5)*X*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/16)) * e0 + ((1/16)) * e1 + ((1/32)) * e2 + ((1/32)) * e3 + ((-1/2)*X*Z + (-1/4)*Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-3/8)) * e0 + ((3/8)) * e1 + ((-1/8)) * e3 + ((-3/4)*Y*Z + (-3/4)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/21)) * e0 + ((1/28)) * e1 + ((3/28)) * e2 + ((-5/42)*X^2 + (1/42)*X*Y + (-3/7)*X*Z + (-5/42)*Y^2 + (4/21)*Y*Z + (-1/42)*Z^2) * hR + ((-1/21)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/16)) * e0 + ((1/16)) * e1 + ((1/16)) * e2 + ((-1/2)*X*Z + (-1/8)*Y^2 + (-1/8)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/18)) * e0 + ((1/18)) * e1 + ((-1/9)*X*Y + (-4/9)*X*Z + (-1/9)*Y^2 + (1/9)*Y*Z + (-1/9)*Z^2) * hR + ((-1/9)*Y) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/20)) * e0 + ((-1/40)) * e1 + ((-1/20)) * e2 + ((1/8)) * e4 + ((-1/5)*X*Y + (-2/5)*X*Z + (-3/20)*Y^2 + (3/10)*Y*Z + (-3/20)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/12)) * e0 + ((1/12)) * e2 + ((-2/3)*X*Z + (1/6)*Y^2 + (-1/2)*Y*Z + (1/2)*Z^2) * hR + ((-1/6)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-3/8)) * e0 + ((1/8)) * e1 + ((-1/8)) * e2 + ((1/4)) * e4 + ((-3/4)*Y*Z + (-3/4)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/8)) * e0 + ((-1/8)) * e1 + ((1/8)) * e2 + ((-1/4)*X*Y + (1/4)*Z^2) * hR + ((-1/4)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/8)) * e0 + ((-1/16)) * e1 + ((-1/24)) * e2 + ((1/24)) * e4 + ((1/12)*X*Y + (-1/2)*X*Z + (-1/12)*Y^2 + (1/12)*Y*Z + (1/3)*Z^2) * hR + ((-1/3)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨r0, r1, r2, r3, s0, s1, s2, s3, hx⟩)))))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/12)) * e0 + ((-1/6)) * e1 + ((1/6)) * e2 + ((-1/3)*X*Y + (1/3)*Z^2) * hR + ((-1/3)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/16)) * e1 + ((1/8)) * e2 + ((-1/2)*X*Z + (-1/4)*Y^2 + (1/4)*Y*Z + (1/4)*Z^2) * hR + ((-1/4)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/4)) * e0 + ((1/4)) * e1 + ((-1/4)) * e2 + ((-1)*X*Z + (1/2)*Y*Z + (-1/2)*Z^2) * hR + ((-1/2)*Y) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/8)) * e2 + ((1/8)) * e3
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/8)) * e0 + ((-1/8)) * e1 + ((1/8)) * e2 + ((-1/2)*X*Z + (-1/2)*Y^2 + (1/2)*Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/16)) * e2 + ((3/16)) * e3
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/8)) * e0 + ((1/8)) * e3 + ((-1/8)) * e4 + ((-1/4)*X*Y + (1/4)*Z^2) * hR + ((-1/4)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/24)) * e0 + ((1/24)) * e1 + ((1/8)) * e3 + ((-1/16)) * e4 + ((1/12)*X*Y + (-1/2)*X*Z + (-1/12)*Y^2 + (1/12)*Y*Z + (1/3)*Z^2) * hR + ((-1/3)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨r0, r1, r2, r3, s0, s1, s2, s3, hx⟩))))))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/20)) * e0 + ((-1/40)) * e1 + ((1/20)) * e2 + ((1/8)) * e4 + ((-1/5)*X*Y + (-2/5)*X*Z + (-3/20)*Y^2 + (3/10)*Y*Z + (-3/20)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/12)) * e0 + ((-1/12)) * e2 + ((-2/3)*X*Z + (1/6)*Y^2 + (-1/2)*Y*Z + (1/2)*Z^2) * hR + ((-1/6)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/8)) * e0 + ((1/8)) * e1 + ((-3/8)) * e2 + ((1/4)) * e4 + ((-3/4)*Y*Z + (-3/4)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/21)) * e0 + ((1/28)) * e1 + ((3/28)) * e2 + ((-5/42)*X^2 + (1/42)*X*Y + (-3/7)*X*Z + (-5/42)*Y^2 + (4/21)*Y*Z + (-1/42)*Z^2) * hR + ((-1/21)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/16)) * e0 + ((1/16)) * e1 + ((1/16)) * e2 + ((-1/2)*X*Z + (-1/8)*Y^2 + (-1/8)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/18)) * e0 + ((1/18)) * e1 + ((-1/9)*X*Y + (-4/9)*X*Z + (-1/9)*Y^2 + (1/9)*Y*Z + (-1/9)*Z^2) * hR + ((-1/9)*Y) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/10)) * e0 + ((1/10)) * e1 + ((3/40)) * e2 + ((1/40)) * e3 + ((-1/5)*X*Y + (-2/5)*X*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/16)) * e0 + ((1/16)) * e1 + ((1/32)) * e2 + ((1/32)) * e3 + ((-1/2)*X*Z + (-1/4)*Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-3/8)) * e0 + ((3/8)) * e1 + ((-1/8)) * e2 + ((-3/4)*Y*Z + (-3/4)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/20)) * e0 + ((1/8)) * e1 + ((-1/20)) * e3 + ((-1/40)) * e4 + ((-1/5)*X*Y + (-2/5)*X*Z + (-3/20)*Y^2 + (3/10)*Y*Z + (-3/20)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/12)) * e0 + ((1/12)) * e3 + ((-2/3)*X*Z + (1/6)*Y^2 + (-1/2)*Y*Z + (1/2)*Z^2) * hR + ((-1/6)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-3/8)) * e0 + ((1/4)) * e1 + ((-1/8)) * e3 + ((1/8)) * e4 + ((-3/4)*Y*Z + (-3/4)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/6)) * e0 + ((-1/6)) * e1 + ((1/12)) * e2 + ((-1/3)*X*Y + (1/3)*Z^2) * hR + ((-1/3)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/8)) * e0 + ((-1/16)) * e1 + ((-1/2)*X*Z + (-1/4)*Y^2 + (1/4)*Y*Z + (1/4)*Z^2) * hR + ((-1/4)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/4)) * e0 + ((1/4)) * e1 + ((-1/4)) * e2 + ((-1)*X*Z + (1/2)*Y*Z + (-1/2)*Z^2) * hR + ((-1/2)*Y) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/8)) * e0 + ((-1/8)) * e1 + ((1/8)) * e2 + ((-1/4)*X*Y + (1/4)*Z^2) * hR + ((-1/4)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/24)) * e0 + ((-1/16)) * e1 + ((1/8)) * e2 + ((1/24)) * e4 + ((1/12)*X*Y + (-1/2)*X*Z + (-1/12)*Y^2 + (1/12)*Y*Z + (1/3)*Z^2) * hR + ((-1/3)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨r0, r1, r2, r3, s0, s1, s2, s3, hx⟩)))))))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/8)) * e0 + ((1/8)) * e3 + ((-1/8)) * e4 + ((-1/4)*X*Y + (1/4)*Z^2) * hR + ((-1/4)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/24)) * e0 + ((1/24)) * e1 + ((1/8)) * e3 + ((-1/16)) * e4 + ((1/12)*X*Y + (-1/2)*X*Z + (-1/12)*Y^2 + (1/12)*Y*Z + (1/3)*Z^2) * hR + ((-1/3)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨r0, r1, r2, r3, s0, s1, s2, s3, hx⟩)))))))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/8)) * e0 + ((1/8)) * e5
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/8)) * e0 + ((-1/8)) * e1 + ((1/8)) * e2 + ((-1/2)*X*Z + (-1/2)*Y^2 + (1/2)*Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/16)) * e0 + ((3/16)) * e5
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination (3) * fr + ((-2)) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((3/28)) * e0 + ((1/28)) * e1 + ((-1/21)) * e2 + ((-5/42)*X^2 + (1/42)*X*Y + (-3/7)*X*Z + (-5/42)*Y^2 + (4/21)*Y*Z + (-1/42)*Z^2) * hR + ((-1/21)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/16)) * e0 + ((1/16)) * e1 + ((-1/16)) * e2 + ((-1/2)*X*Z + (-1/8)*Y^2 + (-1/8)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/18)) * e1 + ((-1/18)) * e2 + ((-1/9)*X*Y + (-4/9)*X*Z + (-1/9)*Y^2 + (1/9)*Y*Z + (-1/9)*Z^2) * hR + ((-1/9)*Y) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/20)) * e0 + ((-1/40)) * e1 + ((-1/20)) * e2 + ((1/8)) * e4 + ((-1/5)*X*Y + (-2/5)*X*Z + (-3/20)*Y^2 + (3/10)*Y*Z + (-3/20)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/12)) * e0 + ((1/12)) * e2 + ((-2/3)*X*Z + (1/6)*Y^2 + (-1/2)*Y*Z + (1/2)*Z^2) * hR + ((-1/6)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-3/8)) * e0 + ((1/8)) * e1 + ((-1/8)) * e2 + ((1/4)) * e4 + ((-3/4)*Y*Z + (-3/4)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/20)) * e0 + ((1/8)) * e1 + ((-1/20)) * e3 + ((-1/40)) * e4 + ((-1/5)*X*Y + (-2/5)*X*Z + (-3/20)*Y^2 + (3/10)*Y*Z + (-3/20)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/12)) * e0 + ((1/12)) * e3 + ((-2/3)*X*Z + (1/6)*Y^2 + (-1/2)*Y*Z + (1/2)*Z^2) * hR + ((-1/6)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-3/8)) * e0 + ((1/4)) * e1 + ((-1/8)) * e3 + ((1/8)) * e4 + ((-3/4)*Y*Z + (-3/4)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * fr + (3) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg2)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((3/40)) * e0 + ((1/10)) * e1 + ((-1/10)) * e2 + ((1/40)) * e5 + ((-1/5)*X*Y + (-2/5)*X*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/32)) * e0 + ((1/16)) * e1 + ((-1/16)) * e2 + ((1/32)) * e5 + ((-1/2)*X*Z + (-1/4)*Y*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/8)) * e0 + ((3/8)) * e1 + ((-3/8)) * e2 + ((-3/4)*Y*Z + (-3/4)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1)) (ne_of_gt sg1))

set_option maxHeartbeats 0 in
theorem shape_square (A : Finset Pt) (a b c : ℝ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (p0 p1 p2 p3 r1 r2 r3 : Pt) (hR : (b^2) = 2*(a^2))
    (h01 : sd p0 p1 = (a^2)) (h02 : sd p0 p2 = (b^2)) (h03 : sd p0 p3 = (a^2)) (h12 : sd p1 p2 = (a^2)) (h13 : sd p1 p3 = (b^2)) (h23 : sd p2 p3 = (a^2))
    (g10 : sd p0 r1 = a^2 ∨ sd p0 r1 = b^2 ∨ sd p0 r1 = c^2) (g11 : sd p1 r1 = a^2 ∨ sd p1 r1 = b^2 ∨ sd p1 r1 = c^2) (g12 : sd p2 r1 = a^2 ∨ sd p2 r1 = b^2 ∨ sd p2 r1 = c^2) (g13 : sd p3 r1 = a^2 ∨ sd p3 r1 = b^2 ∨ sd p3 r1 = c^2)
    (g20 : sd p0 r2 = a^2 ∨ sd p0 r2 = b^2 ∨ sd p0 r2 = c^2) (g21 : sd p1 r2 = a^2 ∨ sd p1 r2 = b^2 ∨ sd p1 r2 = c^2) (g22 : sd p2 r2 = a^2 ∨ sd p2 r2 = b^2 ∨ sd p2 r2 = c^2) (g23 : sd p3 r2 = a^2 ∨ sd p3 r2 = b^2 ∨ sd p3 r2 = c^2)
    (g30 : sd p0 r3 = a^2 ∨ sd p0 r3 = b^2 ∨ sd p0 r3 = c^2) (g31 : sd p1 r3 = a^2 ∨ sd p1 r3 = b^2 ∨ sd p1 r3 = c^2) (g32 : sd p2 r3 = a^2 ∨ sd p2 r3 = b^2 ∨ sd p2 r3 = c^2) (g33 : sd p3 r3 = a^2 ∨ sd p3 r3 = b^2 ∨ sd p3 r3 = c^2)
    (t12 : sd r1 r2 = a^2 ∨ sd r1 r2 = b^2 ∨ sd r1 r2 = c^2) (t13 : sd r1 r3 = a^2 ∨ sd r1 r3 = b^2 ∨ sd r1 r3 = c^2) (t23 : sd r2 r3 = a^2 ∨ sd r2 r3 = b^2 ∨ sd r2 r3 = c^2)
    (hA : ∀ x ∈ A, x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3 ∨ x = r1 ∨ x = r2 ∨ x = r3)
    (hcnt : 8 ≤ OMA.S_erdos_132.pairMultiplicity A b) : False := by
  have hX : 0 < a^2 := pow_pos ha 2
  have hXY : a^2 < b^2 := by nlinarith [mul_pos (sub_pos.2 hab) (add_pos ha (ha.trans hab))]
  have hYZ : b^2 < c^2 := by nlinarith [mul_pos (sub_pos.2 hbc) (add_pos (ha.trans hab) (ha.trans (hab.trans hbc)))]
  have s1 := single_square p0 p1 p2 p3 r1 (a^2) (b^2) (c^2) hX hXY hYZ hR h01 h02 h03 h12 h13 h23 g10 g11 g12 g13
  have s2 := single_square p0 p1 p2 p3 r2 (a^2) (b^2) (c^2) hX hXY hYZ hR h01 h02 h03 h12 h13 h23 g20 g21 g22 g23
  have s3 := single_square p0 p1 p2 p3 r3 (a^2) (b^2) (c^2) hX hXY hYZ hR h01 h02 h03 h12 h13 h23 g30 g31 g32 g33
  have q12 := pair_square p0 p1 p2 p3 r1 r2 (a^2) (b^2) (c^2) hX hXY hYZ hR h01 h02 h03 h12 h13 h23 s1 s2 t12
  have q13 := pair_square p0 p1 p2 p3 r1 r3 (a^2) (b^2) (c^2) hX hXY hYZ hR h01 h02 h03 h12 h13 h23 s1 s3 t13
  have q23 := pair_square p0 p1 p2 p3 r2 r3 (a^2) (b^2) (c^2) hX hXY hYZ hR h01 h02 h03 h12 h13 h23 s2 s3 t23
  have na := ha.le
  have nb := (ha.trans hab).le
  have nc := (ha.trans (hab.trans hbc)).le
  have hv : Function.Injective ![a, b, c] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp at h; linarith)
  rcases q12 with ⟨u0, u1, u2, u3, v0, v1, v2, v3, uv⟩ | ⟨u0, u1, u2, u3, v0, v1, v2, v3, uv⟩ | ⟨u0, u1, u2, u3, v0, v1, v2, v3, uv⟩ | ⟨u0, u1, u2, u3, v0, v1, v2, v3, uv⟩ | ⟨u0, u1, u2, u3, v0, v1, v2, v3, uv⟩ | ⟨u0, u1, u2, u3, v0, v1, v2, v3, uv⟩ | ⟨u0, u1, u2, u3, v0, v1, v2, v3, uv⟩ | ⟨u0, u1, u2, u3, v0, v1, v2, v3, uv⟩ <;> rcases q13 with ⟨x0, x1, x2, x3, z0, z1, z2, z3, xz⟩ | ⟨x0, x1, x2, x3, z0, z1, z2, z3, xz⟩ | ⟨x0, x1, x2, x3, z0, z1, z2, z3, xz⟩ | ⟨x0, x1, x2, x3, z0, z1, z2, z3, xz⟩ | ⟨x0, x1, x2, x3, z0, z1, z2, z3, xz⟩ | ⟨x0, x1, x2, x3, z0, z1, z2, z3, xz⟩ | ⟨x0, x1, x2, x3, z0, z1, z2, z3, xz⟩ | ⟨x0, x1, x2, x3, z0, z1, z2, z3, xz⟩ <;> (try (exfalso; linarith)) <;>
    rcases q23 with ⟨y0, y1, y2, y3, w0, w1, w2, w3, yw⟩ | ⟨y0, y1, y2, y3, w0, w1, w2, w3, yw⟩ | ⟨y0, y1, y2, y3, w0, w1, w2, w3, yw⟩ | ⟨y0, y1, y2, y3, w0, w1, w2, w3, yw⟩ | ⟨y0, y1, y2, y3, w0, w1, w2, w3, yw⟩ | ⟨y0, y1, y2, y3, w0, w1, w2, w3, yw⟩ | ⟨y0, y1, y2, y3, w0, w1, w2, w3, yw⟩ | ⟨y0, y1, y2, y3, w0, w1, w2, w3, yw⟩ <;> (try (exfalso; linarith))

set_option maxHeartbeats 0 in
/-- One further point next to the pent. -/
lemma single_pent (p0 p1 p2 p3 r : Pt) (X Y Z : ℝ) (hX : 0 < X) (hXY : X < Y) (hYZ : Y < Z)
    (hR : Y^2 - 3*X*Y + X^2 = 0) (h01 : sd p0 p1 = X) (h02 : sd p0 p2 = Y) (h03 : sd p0 p3 = Y) (h12 : sd p1 p2 = X) (h13 : sd p1 p3 = Y) (h23 : sd p2 p3 = X)
    (h0 : sd p0 r = X ∨ sd p0 r = Y ∨ sd p0 r = Z) (h1 : sd p1 r = X ∨ sd p1 r = Y ∨ sd p1 r = Z) (h2 : sd p2 r = X ∨ sd p2 r = Y ∨ sd p2 r = Z) (h3 : sd p3 r = X ∨ sd p3 r = Y ∨ sd p3 r = Z) :
    (sd p0 r = X ∧ sd p1 r = Y ∧ sd p2 r = Y ∧ sd p3 r = X) ∨ (sd p0 r = Y ∧ sd p1 r = Z ∧ sd p2 r = Z ∧ sd p3 r = Y ∧ X^4 + (-7)*X^3*Z + 14*X^2*Z^2 + (-8)*X*Z^3 + Z^4 = 0) ∨ (sd p0 r = Z ∧ sd p1 r = X ∧ sd p2 r = X ∧ sd p3 r = Z ∧ X^4 + (-8)*X^3*Z + 14*X^2*Z^2 + (-7)*X*Z^3 + Z^4 = 0) ∨ (sd p0 r = Z ∧ sd p1 r = Y ∧ sd p2 r = Y ∧ sd p3 r = Z ∧ X^2 + (-7)*X*Z + Z^2 = 0) := by
  have hlo : (261/100)*X < Y := by
    by_contra hc; push_neg at hc
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (sub_pos.2 hXY).le, mul_pos hX hX]
  have sg0 : 0 < X := hX
  have sg1 : 0 < 4*X^2 + (-1)*X*Z + Z^2 := by
    have he : 0 < Z - (261/100)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg2 : 0 < Z := by linarith
  have sg3 : 5*X + (-2)*Z < 0 := by
    have he : 0 < Z - (261/100)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg4 : 0 < 2*X^2 + (-21)*X*Z + 9*Z^2 := by
    have he : 0 < Z - (261/100)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg5 : 2*X^2 + (-1)*Z^2 < 0 := by
    have he : 0 < Z - (261/100)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg6 : X^2 + 6*X*Z + (-4)*Z^2 < 0 := by
    have he : 0 < Z - (261/100)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg7 : X + (-1)*Z < 0 := by
    have he : 0 < Z - (261/100)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg8 : 0 < X^2 + X*Z + Z^2 := by
    have he : 0 < Z - (261/100)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg9 : 0 < 3*X + Z := by
    have he : 0 < Z - (261/100)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg10 : 0 < X^2 + (-3)*X*Z + Z^2 := by nlinarith [mul_pos (sub_pos.2 hYZ) (show (0:ℝ) < Z + Y - 3*X by linarith), hR]
  have sg11 : 5*X^2 + 3*X*Z + (-3)*Z^2 < 0 := by
    have he : 0 < Z - (261/100)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg12 : 5*X^2 + (-2)*Z^2 < 0 := by
    have he : 0 < Z - (261/100)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg13 : 5*X + (-3)*Z < 0 := by
    have he : 0 < Z - (261/100)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg14 : 2*X + (-1)*Z < 0 := by
    have he : 0 < Z - (261/100)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg15 : 0 < X + Z := by
    have he : 0 < Z - (261/100)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg16 : 0 < X^2 + (-18)*X*Z + 12*Z^2 := by
    have he : 0 < Z - (261/100)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg17 : 0 < X^2 + (-12)*X*Z + 8*Z^2 := by
    have he : 0 < Z - (261/100)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg18 : 2*X^2 + (-5)*Z^2 < 0 := by
    have he : 0 < Z - (261/100)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg19 : 2*X + (-5)*Z < 0 := by
    have he : 0 < Z - (261/100)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg20 : X + (-2)*Z < 0 := by
    have he : 0 < Z - (261/100)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg21 : 0 < 2*X^2 + (-16)*X*Z + 9*Z^2 := by
    have he : 0 < Z - (261/100)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg22 : 0 < 5*X^2 + (-24)*X*Z + 15*Z^2 := by
    have he : 0 < Z - (261/100)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg23 : 0 < X^2 + (-5)*X*Z + 5*Z^2 := by
    have he : 0 < Z - (261/100)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3
  all_goals
    have e0 := cm_of h01 h02 h0 h12 h1 h2
    have e1 := cm_of h01 h03 h0 h13 h1 h3
    have e2 := cm_of h02 h03 h0 h23 h2 h3
    have e3 := cm_of h12 h13 h1 h23 h2 h3
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/2)) * e0 + (X) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((3/4)) * e0 + ((1/4)) * e1 + ((-3/4)) * e3
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/2)) * e0 + (X) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination (1) * e0 + ((-3/2)) * e2 + ((1/4)) * e3 + ((-2)*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination (1) * e1 + ((-3/4)) * e2
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (4*X^2 + (-1)*X*Z + Z^2) = 0 := by
      linear_combination ((11/2)) * e0 + ((-3/2)) * e1 + (1) * e3 + (14*X + 4*Y + (-2)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : ((-1)) * (Z) * (X) * (5*X + (-2)*Z) = 0 := by
      linear_combination ((-1)) * e0 + ((-1/2)) * e1 + ((1/2)) * e2 + ((-1/2)) * e3 + ((-2)*X + (-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg0)) (ne_of_lt sg3))
  ·
    exfalso
    have hF : (1) * (X) * (2*X^2 + (-21)*X*Z + 9*Z^2) = 0 := by
      linear_combination ((-9/2)) * e0 + ((1/2)) * e1 + ((3/2)) * e2 + ((-3/2)) * e3 + ((-3)*X + 3*Y + (-6)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg4))
  ·
    exfalso
    have hF : ((-1)) * (X) * (2*X^2 + (-1)*Z^2) = 0 := by
      linear_combination ((-3/2)) * e1 + ((3/2)) * e2 + ((-1/2)) * e3 + ((-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg5))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/4)) * e0 + ((-3/2)) * e1 + (1) * e2 + ((-2)*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/4)) * e0 + ((-1)) * e1 + ((-1/2)) * e2 + (2) * e3
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (X) * (X^2 + 6*X*Z + (-4)*Z^2) = 0 := by
      linear_combination ((-3/4)) * e0 + (1) * e1 + ((-3)) * e3 + ((-1)*X + (-1)*Y + (-6)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg6))
  ·
    exact Or.inl (⟨h0, h1, h2, h3⟩)
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination (1) * e0 + (1) * e1 + ((-3/4)) * e2 + (4*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (X) * (X + (-1)*Z) * (X^2 + X*Z + Z^2) = 0 := by
      linear_combination ((-27/10)*X + (33/5)*Y + (8/5)*Z) * e0 + ((-12/5)*X + (41/10)*Y + (-1/2)*Z) * e1 + ((8/5)*X + (-12/5)*Y) * e2 + ((83/5)*Y^2 + (59/5)*Y*Z + (-24/5)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg7)) (ne_of_gt sg8))
  ·
    exfalso
    have hF : (1) * (X) * (3*X + Z) * (X^2 + (-3)*X*Z + Z^2) = 0 := by
      linear_combination ((3/2)*X + (-1/2)*Y + (-1/2)*Z) * e0 + (4*X + (-15/2)*Y + (15/2)*Z) * e1 + ((-7)*X + 2*Y) * e2 + ((-17)*Y^2 + 14*Y*Z + 5*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg9)) (ne_of_gt sg10))
  ·
    exfalso
    have hF : ((-1)) * (X) * (5*X^2 + 3*X*Z + (-3)*Z^2) = 0 := by
      linear_combination ((-3/2)) * e0 + ((-1/2)) * e1 + ((9/2)) * e2 + ((-9/2)) * e3 + (10*X + (-7)*Y + (-6)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg11))
  ·
    exfalso
    have hF : ((-1)) * (X) * (5*X^2 + (-2)*Z^2) = 0 := by
      linear_combination ((-3/4)) * e0 + ((11/4)) * e1 + ((15/4)) * e2 + ((-27/4)) * e3 + ((17/2)*X + (5/2)*Y + (-12)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg12))
  ·
    exfalso
    have hF : ((-1)) * (Z) * (X) * (5*X + (-2)*Z) = 0 := by
      linear_combination ((-1/2)) * e0 + ((1/2)) * e1 + ((-1/2)) * e2 + ((-1)) * e3 + ((-2)*X + (-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg0)) (ne_of_lt sg3))
  ·
    exfalso
    have hF : ((-1)) * (Z) * (X) * (5*X + (-3)*Z) = 0 := by
      linear_combination ((-1/2)) * e0 + ((1/2)) * e1 + ((-3/2)) * e3 + ((-4)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg0)) (ne_of_lt sg13))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X) * (X) = 0 := by
      linear_combination ((-1)) * e0 + ((-3/2)) * e1 + ((3/2)) * e2 + (1) * e3 + (2*X + (-2)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg7)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (3*X + Z) * (X^2 + (-3)*X*Z + Z^2) = 0 := by
      linear_combination ((-7)*X + 2*Y) * e0 + (4*X + (-15/2)*Y + (15/2)*Z) * e2 + ((3/2)*X + (-1/2)*Y + (-1/2)*Z) * e3 + ((-17)*Y^2 + 14*Y*Z + 5*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg9)) (ne_of_gt sg10))
  ·
    exfalso
    have hF : (1) * (X) * (X + (-1)*Z) * (2*X + (-1)*Z) = 0 := by
      linear_combination ((-3/2)) * e0 + ((3/2)) * e1 + ((-3/4)) * e2 + ((-1/2)) * e3 + ((-4)*X + (-1)*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg7)) (ne_of_lt sg14))
  ·
    exfalso
    have hF : ((-1)) * (2*X + (-1)*Z) * (X) * (X) = 0 := by
      linear_combination ((1/4)) * e0 + ((-5/4)) * e1 + ((5/4)) * e2 + ((-1/4)) * e3 + ((7/2)*X + (3/2)*Y + (-4)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg14)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X^2 + (-3)*X*Z + Z^2) = 0 := by
      linear_combination ((-1/2)) * e0 + ((-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg10))
  ·
    exfalso
    have hF : (1) * (X) * (X^2 + (-3)*X*Z + Z^2) = 0 := by
      linear_combination ((-1/2)) * e0 + ((-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg10))
  ·
    exfalso
    have hF : (1) * (X) * (X^2 + (-3)*X*Z + Z^2) = 0 := by
      linear_combination ((-1/2)) * e0 + ((-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg10))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-3/4)) * e0 + ((1/4)) * e2 + ((3/4)) * e3
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((3/2)) * e0 + ((-1/2)) * e1 + (4*X + (-1)*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/2)*Z) * e0 + ((-1/2)*X) * e1 + (X + (-1/2)*Y) * e2 + ((1/2)*Y) * e3 + (4*X*Z + (-1)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination (2) * e0 + ((-1/2)) * e1 + ((-1)) * e2 + ((-1/4)) * e3
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((7/4)) * e0 + ((-5/4)) * e1 + ((1/4)) * e2 + ((-1/2)) * e3
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X + Z) * (X) * (X) = 0 := by
      linear_combination (2) * e0 + ((-1/2)) * e1 + ((1/2)) * e3 + (2*X + 5*Y + (-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg15)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (Z) * (X) * (5*X + (-3)*Z) = 0 := by
      linear_combination ((-3/2)) * e0 + ((1/2)) * e2 + ((-1/2)) * e3 + ((-4)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg0)) (ne_of_lt sg13))
  ·
    exfalso
    have hF : (1) * (X) * (X^2 + (-18)*X*Z + 12*Z^2) = 0 := by
      linear_combination ((-6)) * e0 + (1) * e1 + ((3/2)) * e2 + ((-3/2)) * e3 + ((-2)*X + 5*Y + (-18)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg16))
  ·
    exfalso
    have hF : ((-1)) * (X) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-9/8)) * e0 + ((-1/8)) * e1 + ((3/8)) * e2 + ((3/8)) * e3 + ((-1/4)*X + (-1/4)*Y + (-3/2)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg7)) (ne_of_gt sg15))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-3/4)) * e1 + (1) * e2
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-1/2)) * e0 + ((1/4)) * e1 + ((-5/4)) * e2 + ((7/4)) * e3
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (Z) * (X) * (5*X + (-3)*Z) = 0 := by
      linear_combination ((1/2)) * e1 + ((-2)) * e3 + ((-4)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg0)) (ne_of_lt sg13))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination (1) * e0 + ((-3/4)) * e1 + (1) * e3 + (4*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination (4) * e0 + ((-3/2)) * e1 + (X + 8*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) * (X) = 0 := by
      linear_combination ((7/4)*Z) * e0 + ((-1/2)*X + (-1/2)*Y + (-1/4)*Z) * e1 + ((-7/4)*X + Y) * e2 + ((7/4)*X + (-1)*Y + (1/4)*Z) * e3 + (2*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X + (-1)*Z) * (2*X + (-1)*Z) = 0 := by
      linear_combination ((-1/2)) * e0 + ((-3/4)) * e1 + ((3/2)) * e2 + ((-3/2)) * e3 + ((-4)*X + (-1)*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg7)) (ne_of_lt sg14))
  ·
    exfalso
    have hF : (1) * (X) * (X^2 + (-12)*X*Z + 8*Z^2) = 0 := by
      linear_combination ((-4)) * e0 + ((-3/2)) * e1 + (6) * e2 + ((-6)) * e3 + (X + (-8)*Y + (-12)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg17))
  ·
    exfalso
    have hF : ((-1)) * (X) * (2*X^2 + (-5)*Z^2) = 0 := by
      linear_combination ((-1)) * e0 + ((-9/2)) * e1 + ((15/2)) * e2 + ((-9/2)) * e3 + ((-2)*X + (-2)*Y + (-9)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg18))
  ·
    exfalso
    have hF : (1) * (X) * (2*X^2 + (-21)*X*Z + 9*Z^2) = 0 := by
      linear_combination ((-3/2)) * e0 + ((3/2)) * e1 + ((1/2)) * e2 + ((-9/2)) * e3 + ((-3)*X + 3*Y + (-6)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg4))
  ·
    exfalso
    have hF : (1) * (X) * (X^2 + (-18)*X*Z + 12*Z^2) = 0 := by
      linear_combination ((-3/2)) * e0 + ((3/2)) * e1 + (1) * e2 + ((-6)) * e3 + ((-2)*X + 5*Y + (-18)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg16))
  ·
    exfalso
    have hF : (1) * (X + Z) * (X) * (X) = 0 := by
      linear_combination ((-15/8)) * e0 + ((-3/8)) * e1 + ((5/8)) * e2 + ((13/8)) * e3 + ((-11/4)*X + (-3/4)*Y + (3/2)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg15)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (X) * (5*X^2 + 3*X*Z + (-3)*Z^2) = 0 := by
      linear_combination ((-9/2)) * e0 + ((9/2)) * e1 + ((-1/2)) * e2 + ((-3/2)) * e3 + (10*X + (-7)*Y + (-6)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg11))
  ·
    exfalso
    have hF : (1) * (X) * (X^2 + (-12)*X*Z + 8*Z^2) = 0 := by
      linear_combination ((-6)) * e0 + (6) * e1 + ((-3/2)) * e2 + ((-4)) * e3 + (X + (-8)*Y + (-12)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg17))
  ·
    exfalso
    have hF : ((-1)) * (2*X + (-5)*Z) * (X) * (X) = 0 := by
      linear_combination ((-11/2)) * e0 + ((-8)) * e1 + ((17/2)) * e2 + (5) * e3 + ((-2)*X + 10*Y + (-11)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg19)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X^2 + (-3)*X*Z + Z^2) = 0 := by
      linear_combination ((-1/2)) * e3 + ((-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg10))
  ·
    have hrel : X^4 + (-7)*X^3*Z + 14*X^2*Z^2 + (-8)*X*Z^3 + Z^4 = 0 := by
      have hF : (1) * (X) * (X^4 + (-7)*X^3*Z + 14*X^2*Z^2 + (-8)*X*Z^3 + Z^4) = 0 := by
        linear_combination ((-7)*X^2 + (23/2)*X*Y + 9*X*Z + (-11/2)*Y^2 + (21/2)*Y*Z + (-1/2)*Z^2) * e0 + ((11/2)*X^2 + (-28)*X*Z + (11/2)*Y*Z) * e1 + (X^3 + (-7)*X^2*Z + (-1)*Y*Z^2 + 10*Z^3) * hR
      exact (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0))
    exact Or.inr (Or.inl (⟨h0, h1, h2, h3, hrel⟩))
  ·
    exfalso
    have hF : ((-1)) * (Z) * (X) * (X + (-2)*Z) = 0 := by
      linear_combination ((-3/2)) * e0 + ((1/2)) * e2 + (1) * e3 + ((-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg0)) (ne_of_lt sg20))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/2)) * e3 + (X) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/2)*Y) * e0 + (X + (-1/2)*Y) * e1 + ((-1/2)*X) * e2 + ((1/2)*Z) * e3 + (4*X*Z + (-1)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    have hrel : X^4 + (-8)*X^3*Z + 14*X^2*Z^2 + (-7)*X*Z^3 + Z^4 = 0 := by
      have hF : (1) * (X) * (X^4 + (-8)*X^3*Z + 14*X^2*Z^2 + (-7)*X*Z^3 + Z^4) = 0 := by
        linear_combination ((-1/2)*X^2 + (-1)*X*Y + (9/2)*X*Z + (-2)*Y*Z + (-1/2)*Z^2) * e0 + ((-3/2)*X^2 + X*Y + (-9/2)*X*Z + 2*Y*Z) * e1 + ((-15)*X*Z^2 + 4*Z^3) * hR
      exact (mul_eq_zero.mp hF).resolve_left (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0))
    exact Or.inr (Or.inr (Or.inl (⟨h0, h1, h2, h3, hrel⟩)))
  ·
    exfalso
    have hF : ((-1)) * (X) * (X^2 + 6*X*Z + (-4)*Z^2) = 0 := by
      linear_combination ((-3)) * e0 + (1) * e2 + ((-3/4)) * e3 + ((-1)*X + (-1)*Y + (-6)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg6))
  ·
    exfalso
    have hF : ((-1)) * (Z) * (X) * (5*X + (-3)*Z) = 0 := by
      linear_combination ((-2)) * e0 + ((1/2)) * e2 + ((-4)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg0)) (ne_of_lt sg13))
  ·
    exfalso
    have hF : (1) * (X) * (2*X^2 + (-16)*X*Z + 9*Z^2) = 0 := by
      linear_combination ((-13/4)) * e0 + ((-7/4)) * e1 + ((7/4)) * e2 + ((-5/4)) * e3 + ((-1/2)*X + (-3/2)*Y + (-11)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg21))
  ·
    exfalso
    have hF : ((-1)) * (X + (-1)*Z) * (X) * (X) = 0 := by
      linear_combination (1) * e0 + ((3/2)) * e1 + ((-3/2)) * e2 + ((-1)) * e3 + (2*X + (-2)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg7)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X + Z) * (X) * (X) = 0 := by
      linear_combination ((13/8)) * e0 + ((5/8)) * e1 + ((-3/8)) * e2 + ((-15/8)) * e3 + ((-11/4)*X + (-3/4)*Y + (3/2)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg15)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X^2 + (-3)*X*Z + Z^2) = 0 := by
      linear_combination ((-1/2)) * e3 + ((-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg10))
  ·
    exfalso
    have hF : (1) * (X) * (4*X^2 + (-1)*X*Z + Z^2) = 0 := by
      linear_combination (1) * e0 + ((-3/2)) * e2 + ((11/2)) * e3 + (14*X + 4*Y + (-2)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (X + Z) * (X) * (X) = 0 := by
      linear_combination ((1/2)) * e0 + ((-1/2)) * e2 + (2) * e3 + (2*X + 5*Y + (-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg15)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (2*X^2 + (-16)*X*Z + 9*Z^2) = 0 := by
      linear_combination ((-5/4)) * e0 + ((7/4)) * e1 + ((-7/4)) * e2 + ((-13/4)) * e3 + ((-1/2)*X + (-3/2)*Y + (-11)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg21))
  ·
    exfalso
    have hF : ((-1)) * (X) * (X + (-1)*Z) * (X^2 + X*Z + Z^2) = 0 := by
      linear_combination ((-12/5)*X + (41/10)*Y + (-1/2)*Z) * e0 + ((8/5)*X + (-12/5)*Y) * e1 + ((-27/10)*X + (33/5)*Y + (8/5)*Z) * e3 + ((83/5)*Y^2 + (59/5)*Y*Z + (-24/5)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg7)) (ne_of_gt sg8))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) * (X) = 0 := by
      linear_combination ((7/4)*X + (-1)*Y + (1/4)*Z) * e0 + ((-7/4)*X + Y) * e1 + ((-1/2)*X + (-1/2)*Y + (-1/4)*Z) * e2 + ((7/4)*Z) * e3 + (2*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    have hrel : X^2 + (-7)*X*Z + Z^2 = 0 := by
      have hF : ((-1)) * (X) * (X + (-1)*Z) * (X^2 + (-7)*X*Z + Z^2) = 0 := by
        linear_combination ((3/2)*X + 10*Y + (-1/2)*Z) * e0 + ((-4)*X + (-5/2)*Y) * e1 + ((-1)*X^2 + 15*Y^2 + 9*Y*Z + (-5)*Z^2) * hR
      exact (mul_eq_zero.mp hF).resolve_left (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg7))
    exact Or.inr (Or.inr (Or.inr (⟨h0, h1, h2, h3, hrel⟩)))
  ·
    exfalso
    have hF : ((-1)) * (2*X + (-1)*Z) * (X) * (X) = 0 := by
      linear_combination ((-1/4)) * e0 + ((5/4)) * e1 + ((-5/4)) * e2 + ((1/4)) * e3 + ((7/2)*X + (3/2)*Y + (-4)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg14)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (2*X + (-5)*Z) * (X) * (X) = 0 := by
      linear_combination (5) * e0 + ((17/2)) * e1 + ((-8)) * e2 + ((-11/2)) * e3 + ((-2)*X + 10*Y + (-11)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg19)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (5*X^2 + (-24)*X*Z + 15*Z^2) = 0 := by
      linear_combination ((-1)) * e0 + (1) * e1 + ((7/2)) * e2 + ((-15/2)) * e3 + (5*X + (-2)*Y + (-15)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg22))
  ·
    exfalso
    have hF : ((-1)) * (X) * (2*X^2 + (-1)*Z^2) = 0 := by
      linear_combination ((-1/2)) * e0 + ((3/2)) * e1 + ((-3/2)) * e2 + ((-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg5))
  ·
    exfalso
    have hF : ((-1)) * (X) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((3/8)) * e0 + ((3/8)) * e1 + ((-1/8)) * e2 + ((-9/8)) * e3 + ((-1/4)*X + (-1/4)*Y + (-3/2)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg7)) (ne_of_gt sg15))
  ·
    exfalso
    have hF : (1) * (X) * (X^2 + (-3)*X*Z + Z^2) = 0 := by
      linear_combination ((-1/2)) * e0 + ((-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg10))
  ·
    exfalso
    have hF : ((-1)) * (X) * (5*X^2 + (-2)*Z^2) = 0 := by
      linear_combination ((-27/4)) * e0 + ((15/4)) * e1 + ((11/4)) * e2 + ((-3/4)) * e3 + ((17/2)*X + (5/2)*Y + (-12)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg12))
  ·
    exfalso
    have hF : ((-1)) * (X) * (2*X^2 + (-5)*Z^2) = 0 := by
      linear_combination ((-9/2)) * e0 + ((15/2)) * e1 + ((-9/2)) * e2 + ((-1)) * e3 + ((-2)*X + (-2)*Y + (-9)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg18))
  ·
    exfalso
    have hF : (1) * (X) * (5*X^2 + (-24)*X*Z + 15*Z^2) = 0 := by
      linear_combination ((-15/2)) * e0 + ((7/2)) * e1 + (1) * e2 + ((-1)) * e3 + (5*X + (-2)*Y + (-15)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg22))
  ·
    exfalso
    have hF : (1) * (X) * (X^2 + (-3)*X*Z + Z^2) = 0 := by
      linear_combination ((-1/2)) * e3 + ((-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg10))
  ·
    exfalso
    have hF : ((-1)) * (Z) * (X) * (X + (-2)*Z) = 0 := by
      linear_combination (1) * e0 + ((1/2)) * e1 + ((-3/2)) * e3 + ((-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg2)) (ne_of_gt sg0)) (ne_of_lt sg20))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X^2 + (-5)*X*Z + 5*Z^2) = 0 := by
      linear_combination ((-3/2)*X + (-2)*Y + 2*Z) * e0 + ((5/2)*X + (-1/2)*Z) * e1 + (X^2 + (-4)*Y*Z + 4*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg23))

set_option maxHeartbeats 0 in
/-- Two further points next to the pent. -/
lemma pair_pent (p0 p1 p2 p3 r s : Pt) (X Y Z : ℝ) (hX : 0 < X) (hXY : X < Y) (hYZ : Y < Z)
    (hR : Y^2 - 3*X*Y + X^2 = 0) (h01 : sd p0 p1 = X) (h02 : sd p0 p2 = Y) (h03 : sd p0 p3 = Y) (h12 : sd p1 p2 = X) (h13 : sd p1 p3 = Y) (h23 : sd p2 p3 = X)
    (hr : (sd p0 r = X ∧ sd p1 r = Y ∧ sd p2 r = Y ∧ sd p3 r = X) ∨ (sd p0 r = Y ∧ sd p1 r = Z ∧ sd p2 r = Z ∧ sd p3 r = Y ∧ X^4 + (-7)*X^3*Z + 14*X^2*Z^2 + (-8)*X*Z^3 + Z^4 = 0) ∨ (sd p0 r = Z ∧ sd p1 r = X ∧ sd p2 r = X ∧ sd p3 r = Z ∧ X^4 + (-8)*X^3*Z + 14*X^2*Z^2 + (-7)*X*Z^3 + Z^4 = 0) ∨ (sd p0 r = Z ∧ sd p1 r = Y ∧ sd p2 r = Y ∧ sd p3 r = Z ∧ X^2 + (-7)*X*Z + Z^2 = 0))
    (hs : (sd p0 s = X ∧ sd p1 s = Y ∧ sd p2 s = Y ∧ sd p3 s = X) ∨ (sd p0 s = Y ∧ sd p1 s = Z ∧ sd p2 s = Z ∧ sd p3 s = Y ∧ X^4 + (-7)*X^3*Z + 14*X^2*Z^2 + (-8)*X*Z^3 + Z^4 = 0) ∨ (sd p0 s = Z ∧ sd p1 s = X ∧ sd p2 s = X ∧ sd p3 s = Z ∧ X^4 + (-8)*X^3*Z + 14*X^2*Z^2 + (-7)*X*Z^3 + Z^4 = 0) ∨ (sd p0 s = Z ∧ sd p1 s = Y ∧ sd p2 s = Y ∧ sd p3 s = Z ∧ X^2 + (-7)*X*Z + Z^2 = 0))
    (hrs : sd r s = X ∨ sd r s = Y ∨ sd r s = Z) :
    False := by
  have hlo : (261/100)*X < Y := by
    by_contra hc; push_neg at hc
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (sub_pos.2 hXY).le, mul_pos hX hX]
  have sg0 : 0 < X := hX
  have sg1 : 0 < Z := by linarith
  have sg2 : 5*X + (-3)*Z < 0 := by
    have he : 0 < Z - (261/100)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg3 : 0 < 11*X^2 + Z^2 := by
    have he : 0 < Z - (261/100)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg4 : X + (-1)*Z < 0 := by
    have he : 0 < Z - (261/100)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg5 : 0 < X + Z := by
    have he : 0 < Z - (261/100)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg6 : 5*X + (-21)*Z < 0 := by
    have he : 0 < Z - (261/100)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg7 : 0 < 2*X + Z := by
    have he : 0 < Z - (261/100)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg8 : 2*X^2 + (-1)*Z^2 < 0 := by
    have he : 0 < Z - (261/100)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg9 : X + (-2)*Z < 0 := by
    have he : 0 < Z - (261/100)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg10 : 0 < 3*X^2 + 8*Z^2 := by
    have he : 0 < Z - (261/100)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 2) (pow_pos he 0), mul_pos (pow_pos hX 1) (pow_pos he 1), mul_pos (pow_pos hX 0) (pow_pos he 2)]
  have sg11 : 3*X + (-8)*Z < 0 := by
    have he : 0 < Z - (261/100)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  have sg12 : 0 < 32*X^3 + (-114)*X^2*Z + 23*X*Z^2 + 8*Z^3 := by
    have he : 0 < Z - (261/100)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 3) (pow_pos he 0), mul_pos (pow_pos hX 2) (pow_pos he 1), mul_pos (pow_pos hX 1) (pow_pos he 2), mul_pos (pow_pos hX 0) (pow_pos he 3)]
  have sg13 : X + (-3)*Z < 0 := by
    have he : 0 < Z - (261/100)*X := by linarith
    nlinarith [mul_pos (pow_pos hX 1) (pow_pos he 0), mul_pos (pow_pos hX 0) (pow_pos he 1)]
  rcases hr with ⟨r0, r1, r2, r3⟩ | ⟨r0, r1, r2, r3, fr⟩ | ⟨r0, r1, r2, r3, fr⟩ | ⟨r0, r1, r2, r3, fr⟩ <;> rcases hs with ⟨s0, s1, s2, s3⟩ | ⟨s0, s1, s2, s3, fs⟩ | ⟨s0, s1, s2, s3, fs⟩ | ⟨s0, s1, s2, s3, fs⟩ <;> rcases hrs with hx | hx | hx
  all_goals
    have e0 := cm_of h01 r0 s0 r1 s1 hx
    have e1 := cm_of h02 r0 s0 r2 s2 hx
    have e2 := cm_of h03 r0 s0 r3 s3 hx
    have e3 := cm_of h12 r1 s1 r2 s2 hx
    have e4 := cm_of h13 r1 s1 r3 s3 hx
    have e5 := cm_of h23 r2 s2 r3 s3 hx
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((-3/4)) * e0 + ((1/4)) * e1 + ((3/4)) * e2
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((5/2)) * e0 + ((-3/2)) * e1 + ((-1/2)) * e2 + (X) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (Z) * (X) * (5*X + (-3)*Z) = 0 := by
      linear_combination ((-3/2)) * e0 + ((1/2)) * e1 + ((-1/2)) * e2 + ((-4)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_lt sg2))
  ·
    exfalso
    have hF : (1) * (X) * (11*X^2 + Z^2) = 0 := by
      linear_combination (3) * e0 + ((-2)) * e1 + ((27/2)) * e2 + ((-3/2)) * e3 + (11*X + 35*Y + (-6)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * e0 + ((-3/2)) * e2 + ((3/2)) * e3 + ((-1)*X + (-7)*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg4)) (ne_of_gt sg5))
  ·
    exfalso
    have hF : ((-1)) * (5*X + (-21)*Z) * (X) * (X) = 0 := by
      linear_combination (4) * e0 + ((-23/2)) * e1 + ((15/2)) * e2 + ((17/2)) * e3 + ((-5)*X + 8*Y + 15*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg6)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (2*X + Z) * (X) * (X) = 0 := by
      linear_combination ((1/2)) * e0 + ((-3/2)) * e1 + (1) * e2 + ((3/2)) * e3 + (2*X + Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg7)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) * (X) = 0 := by
      linear_combination ((-5/8)*X + (-1/16)*Y + (5/8)*Z) * e0 + ((1/16)*X + (-5/4)*Y + (-9/16)*Z) * e1 + ((5/8)*X + (5/8)*Y + (-1/16)*Z) * e2 + ((7/8)*Y + (9/16)*Z) * e3 + ((9/8)*Y*Z + (9/8)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (X) * (2*X^2 + (-1)*Z^2) = 0 := by
      linear_combination ((-1/2)) * e0 + ((3/2)) * e1 + ((-3/2)) * e3 + ((-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg8))
  ·
    exfalso
    have hF : ((-1)) * (X + (-2)*Z) * (X) * (X) = 0 := by
      linear_combination ((-1)) * e1 + (1) * e2 + ((3/4)) * e3 + (2*X) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg9)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/2)) * e0 + ((-3/2)) * e1 + (1) * e2 + (1) * e3 + (2*Y + Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/2)) * e0 + ((-3/2)) * e1 + (1) * e2 + (1) * e3 + (3*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (11*X^2 + Z^2) = 0 := by
      linear_combination (3) * e0 + ((-2)) * e1 + ((27/2)) * e2 + ((-3/2)) * e3 + (11*X + 35*Y + (-6)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg3))
  ·
    exfalso
    have hF : ((-1)) * (X) * (X + (-1)*Z) * (X + Z) = 0 := by
      linear_combination ((-2)) * e0 + ((-3/2)) * e2 + ((3/2)) * e3 + ((-1)*X + (-7)*Y) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg4)) (ne_of_gt sg5))
  ·
    exfalso
    have hF : ((-1)) * (5*X + (-21)*Z) * (X) * (X) = 0 := by
      linear_combination (4) * e0 + ((-23/2)) * e1 + ((15/2)) * e2 + ((17/2)) * e3 + ((-5)*X + 8*Y + 15*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg6)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (3*X^2 + 8*Z^2) = 0 := by
      linear_combination ((-8)) * e0 + (4) * e1 + ((-1/2)) * e2 + (4) * e3 + ((-13)*X) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg10))
  ·
    exfalso
    have hF : ((-1)) * (3*X + (-8)*Z) * (X) * (X) = 0 := by
      linear_combination (2) * e0 + ((-2)) * e1 + ((1/4)) * e2 + (2) * e3 + ((-3)*X + (-1)*Y + 8*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg11)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (Z) = 0 := by
      linear_combination ((-27/20)) * e0 + ((17/20)) * e1 + ((-3/20)) * e2 + ((9/20)) * e3 + ((-9/5)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (Z) * (Z) = 0 := by
      linear_combination ((13/244)*X + (-461/244)*Y + (-15/61)*Z) * e0 + ((-54/61)*X + (245/122)*Y + (-1/244)*Z) * e1 + ((935/244)*X + (-237/244)*Y + (-30/61)*Z) * e2 + ((-13/244)*X + (-112/61)*Y + (56/61)*Z) * e3 + ((-237/122)*Y^2 + (422/61)*Y*Z + (-517/122)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (32*X^3 + (-114)*X^2*Z + 23*X*Z^2 + 8*Z^3) = 0 := by
      linear_combination ((-9)) * e0 + (7) * e1 + (3) * e2 + ((-45/2)) * e3 + ((-13)*X + 20*Y + (-42)*Z) * hR
    exact absurd hF (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg12))
  ·
    exfalso
    have hF : ((-1)) * (X + (-3)*Z) * (X) * (X) = 0 := by
      linear_combination ((1/2)) * e3
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg13)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-9/229)) * e0 + ((59/1832)) * e1 + ((91/1832)) * e2 + ((-89/1832)) * e3 + ((-34/229)*X + (3/458)*Y + (-19/458)*Z) * hR + ((-93/458)*X + (29/458)*Y + (-13/458)*Z) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-13/128)) * e0 + ((7/64)) * e1 + ((9/128)) * e2 + ((-41/128)) * e3 + ((7/32)*X + (-1/16)*Y + (-9/16)*Z) * hR + ((-7/32)*X + (-1/8)*Y + (1/32)*Z) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/16)) * e0 + ((1/32)) * e1 + ((7/16)) * e2 + ((-1)) * e3 + ((3/16)*X + (11/16)*Y + (-19/8)*Z) * hR + ((-3/16)*X + (-1/8)*Y + (-1/16)*Z) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (2*X + Z) * (X) * (X) = 0 := by
      linear_combination ((1/2)) * e0 + ((-3/2)) * e1 + (1) * e2 + ((3/2)) * e3 + (2*X + Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg7)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) * (X) = 0 := by
      linear_combination ((-5/8)*X + (-1/16)*Y + (5/8)*Z) * e0 + ((1/16)*X + (-5/4)*Y + (-9/16)*Z) * e1 + ((5/8)*X + (5/8)*Y + (-1/16)*Z) * e2 + ((7/8)*Y + (9/16)*Z) * e3 + ((9/8)*Y*Z + (9/8)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (X) * (2*X^2 + (-1)*Z^2) = 0 := by
      linear_combination ((-1/2)) * e0 + ((3/2)) * e1 + ((-3/2)) * e3 + ((-1)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_lt sg8))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (Z) * (Z) = 0 := by
      linear_combination ((13/244)*X + (-461/244)*Y + (-15/61)*Z) * e0 + ((-54/61)*X + (245/122)*Y + (-1/244)*Z) * e1 + ((935/244)*X + (-237/244)*Y + (-30/61)*Z) * e2 + ((-13/244)*X + (-112/61)*Y + (56/61)*Z) * e3 + ((-237/122)*Y^2 + (422/61)*Y*Z + (-517/122)*Z^2) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (32*X^3 + (-114)*X^2*Z + 23*X*Z^2 + 8*Z^3) = 0 := by
      linear_combination ((-9)) * e0 + (7) * e1 + (3) * e2 + ((-45/2)) * e3 + ((-13)*X + 20*Y + (-42)*Z) * hR
    exact absurd hF (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg12))
  ·
    exfalso
    have hF : ((-1)) * (X + (-3)*Z) * (X) * (X) = 0 := by
      linear_combination ((1/2)) * e3
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg13)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (X) = 0 := by
      linear_combination ((1/2)) * e0 + ((-1)) * e1 + ((1/2)) * e2 + ((-1)*X) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (X) * (X) * (X) = 0 := by
      linear_combination ((1/2)) * e3 + (X) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg0)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (Z) * (Z) = 0 := by
      linear_combination ((17/20)) * e0 + ((-27/20)) * e1 + ((9/20)) * e2 + ((-3/20)) * e3 + ((-9/5)*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg1)) (ne_of_gt sg1))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/8)) * e0 + ((-1/4)*Z) * hR + ((-1/4)*X) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((5/2)) * e0 + ((-2)) * e1 + ((3/4)) * e2 + (1) * e3 + (2*X + (-1)*Y + 2*Z) * hR + (Y) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((15/8)) * e0 + ((-3/2)) * e1 + ((1/2)) * e2 + ((-3/8)) * e3 + ((-3/4)*X + (7/4)*Z) * hR + ((-3/4)*Y + (3/4)*Z) * fs
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : ((-1)) * (X + (-2)*Z) * (X) * (X) = 0 := by
      linear_combination ((-1)) * e1 + (1) * e2 + ((3/4)) * e3 + (2*X) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : ((-1):ℝ) ≠ 0)) (ne_of_lt sg9)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/2)) * e0 + ((-3/2)) * e1 + (1) * e2 + (1) * e3 + (2*Y + Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((1/2)) * e0 + ((-3/2)) * e1 + (1) * e2 + (1) * e3 + (3*Z) * hR
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-9/229)) * e0 + ((59/1832)) * e1 + ((91/1832)) * e2 + ((-89/1832)) * e3 + ((-34/229)*X + (3/458)*Y + (-19/458)*Z) * hR + ((-93/458)*X + (29/458)*Y + (-13/458)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-13/128)) * e0 + ((7/64)) * e1 + ((9/128)) * e2 + ((-41/128)) * e3 + ((7/32)*X + (-1/16)*Y + (-9/16)*Z) * hR + ((-7/32)*X + (-1/8)*Y + (1/32)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/16)) * e0 + ((1/32)) * e1 + ((7/16)) * e2 + ((-1)) * e3 + ((3/16)*X + (11/16)*Y + (-19/8)*Z) * hR + ((-3/16)*X + (-1/8)*Y + (-1/16)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/8)) * e0 + ((-1/4)*Z) * hR + ((-1/4)*X) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((5/2)) * e0 + ((-2)) * e1 + ((3/4)) * e2 + (1) * e3 + (2*X + (-1)*Y + 2*Z) * hR + (Y) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((15/8)) * e0 + ((-3/2)) * e1 + ((1/2)) * e2 + ((-3/8)) * e3 + ((-3/4)*X + (7/4)*Z) * hR + ((-3/4)*Y + (3/4)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-1/10)) * e0 + ((1/20)) * e2 + ((1/40)) * e3 + ((-1/10)*X) * hR + ((-1/5)*X) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-9/16)) * e0 + ((3/16)) * e1 + ((-1/32)) * e2 + ((-1/4)) * e3 + ((-7/8)*Y + Z) * hR + ((-3/4)*Y) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg0))
  ·
    exfalso
    have hF : (1) * (Z) * (X) * (X) = 0 := by
      linear_combination ((-75/16)) * e0 + ((69/16)) * e1 + ((-19/16)) * e2 + ((-33/16)) * e3 + ((-47/4)*Z) * hR + ((-3/4)*Z) * fr
    exact absurd hF (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1:ℝ) ≠ 0)) (ne_of_gt sg1)) (ne_of_gt sg0)) (ne_of_gt sg0))

set_option maxHeartbeats 0 in
theorem shape_pent (A : Finset Pt) (a b c : ℝ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (p0 p1 p2 p3 r1 r2 r3 : Pt) (hR : (b^2)^2 - 3*(a^2)*(b^2) + (a^2)^2 = 0)
    (h01 : sd p0 p1 = (a^2)) (h02 : sd p0 p2 = (b^2)) (h03 : sd p0 p3 = (b^2)) (h12 : sd p1 p2 = (a^2)) (h13 : sd p1 p3 = (b^2)) (h23 : sd p2 p3 = (a^2))
    (g10 : sd p0 r1 = a^2 ∨ sd p0 r1 = b^2 ∨ sd p0 r1 = c^2) (g11 : sd p1 r1 = a^2 ∨ sd p1 r1 = b^2 ∨ sd p1 r1 = c^2) (g12 : sd p2 r1 = a^2 ∨ sd p2 r1 = b^2 ∨ sd p2 r1 = c^2) (g13 : sd p3 r1 = a^2 ∨ sd p3 r1 = b^2 ∨ sd p3 r1 = c^2)
    (g20 : sd p0 r2 = a^2 ∨ sd p0 r2 = b^2 ∨ sd p0 r2 = c^2) (g21 : sd p1 r2 = a^2 ∨ sd p1 r2 = b^2 ∨ sd p1 r2 = c^2) (g22 : sd p2 r2 = a^2 ∨ sd p2 r2 = b^2 ∨ sd p2 r2 = c^2) (g23 : sd p3 r2 = a^2 ∨ sd p3 r2 = b^2 ∨ sd p3 r2 = c^2)
    (g30 : sd p0 r3 = a^2 ∨ sd p0 r3 = b^2 ∨ sd p0 r3 = c^2) (g31 : sd p1 r3 = a^2 ∨ sd p1 r3 = b^2 ∨ sd p1 r3 = c^2) (g32 : sd p2 r3 = a^2 ∨ sd p2 r3 = b^2 ∨ sd p2 r3 = c^2) (g33 : sd p3 r3 = a^2 ∨ sd p3 r3 = b^2 ∨ sd p3 r3 = c^2)
    (t12 : sd r1 r2 = a^2 ∨ sd r1 r2 = b^2 ∨ sd r1 r2 = c^2) (t13 : sd r1 r3 = a^2 ∨ sd r1 r3 = b^2 ∨ sd r1 r3 = c^2) (t23 : sd r2 r3 = a^2 ∨ sd r2 r3 = b^2 ∨ sd r2 r3 = c^2)
    (hA : ∀ x ∈ A, x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3 ∨ x = r1 ∨ x = r2 ∨ x = r3)
    (hcnt : 8 ≤ OMA.S_erdos_132.pairMultiplicity A b) : False := by
  have hX : 0 < a^2 := pow_pos ha 2
  have hXY : a^2 < b^2 := by nlinarith [mul_pos (sub_pos.2 hab) (add_pos ha (ha.trans hab))]
  have hYZ : b^2 < c^2 := by nlinarith [mul_pos (sub_pos.2 hbc) (add_pos (ha.trans hab) (ha.trans (hab.trans hbc)))]
  have s1 := single_pent p0 p1 p2 p3 r1 (a^2) (b^2) (c^2) hX hXY hYZ hR h01 h02 h03 h12 h13 h23 g10 g11 g12 g13
  have s2 := single_pent p0 p1 p2 p3 r2 (a^2) (b^2) (c^2) hX hXY hYZ hR h01 h02 h03 h12 h13 h23 g20 g21 g22 g23
  have s3 := single_pent p0 p1 p2 p3 r3 (a^2) (b^2) (c^2) hX hXY hYZ hR h01 h02 h03 h12 h13 h23 g30 g31 g32 g33
  exact pair_pent p0 p1 p2 p3 r1 r2 (a^2) (b^2) (c^2) hX hXY hYZ hR h01 h02 h03 h12 h13 h23 s1 s2 t12

end Erdos132N7Ext

open Erdos132N7Ext in
theorem OMA.solution : OMA.R_erdos_132_R1_H1_R2_H3_R1_H1_R1_H3_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro A a b c p0 p1 p2 p3 r1 r2 r3 ha hab hbc hR e0 e1 e2 e3 e4 e5 hQR t12 t13 t23 hA hcnt
    have hs : ∀ {x y : Pt}, (dist x y = a ∨ dist x y = b ∨ dist x y = c) →
        sd x y = a^2 ∨ sd x y = b^2 ∨ sd x y = c^2 := by
      intro x y h
      rcases h with h | h | h
      · exact Or.inl (sd_of_dist h)
      · exact Or.inr (Or.inl (sd_of_dist h))
      · exact Or.inr (Or.inr (sd_of_dist h))
    have g : ∀ x, (x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3) → ∀ y, (y = r1 ∨ y = r2 ∨ y = r3) →
        sd x y = a^2 ∨ sd x y = b^2 ∨ sd x y = c^2 := fun x hx y hy => hs (hQR x hx y hy)
    exact shape_square A a b c ha hab hbc p0 p1 p2 p3 r1 r2 r3 hR (sd_of_dist e0) (sd_of_dist e1) (sd_of_dist e2) (sd_of_dist e3) (sd_of_dist e4) (sd_of_dist e5)
      (g p0 (by simp) r1 (by simp)) (g p1 (by simp) r1 (by simp)) (g p2 (by simp) r1 (by simp)) (g p3 (by simp) r1 (by simp)) (g p0 (by simp) r2 (by simp)) (g p1 (by simp) r2 (by simp)) (g p2 (by simp) r2 (by simp)) (g p3 (by simp) r2 (by simp)) (g p0 (by simp) r3 (by simp)) (g p1 (by simp) r3 (by simp)) (g p2 (by simp) r3 (by simp)) (g p3 (by simp) r3 (by simp))
      (hs t12) (hs t13) (hs t23) hA hcnt
  · intro A a b c p0 p1 p2 p3 r1 r2 r3 ha hab hbc hR e0 e1 e2 e3 e4 e5 hQR t12 t13 t23 hA hcnt
    have hs : ∀ {x y : Pt}, (dist x y = a ∨ dist x y = b ∨ dist x y = c) →
        sd x y = a^2 ∨ sd x y = b^2 ∨ sd x y = c^2 := by
      intro x y h
      rcases h with h | h | h
      · exact Or.inl (sd_of_dist h)
      · exact Or.inr (Or.inl (sd_of_dist h))
      · exact Or.inr (Or.inr (sd_of_dist h))
    have g : ∀ x, (x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3) → ∀ y, (y = r1 ∨ y = r2 ∨ y = r3) →
        sd x y = a^2 ∨ sd x y = b^2 ∨ sd x y = c^2 := fun x hx y hy => hs (hQR x hx y hy)
    exact shape_pent A a b c ha hab hbc p0 p1 p2 p3 r1 r2 r3 hR (sd_of_dist e0) (sd_of_dist e1) (sd_of_dist e2) (sd_of_dist e3) (sd_of_dist e4) (sd_of_dist e5)
      (g p0 (by simp) r1 (by simp)) (g p1 (by simp) r1 (by simp)) (g p2 (by simp) r1 (by simp)) (g p3 (by simp) r1 (by simp)) (g p0 (by simp) r2 (by simp)) (g p1 (by simp) r2 (by simp)) (g p2 (by simp) r2 (by simp)) (g p3 (by simp) r2 (by simp)) (g p0 (by simp) r3 (by simp)) (g p1 (by simp) r3 (by simp)) (g p2 (by simp) r3 (by simp)) (g p3 (by simp) r3 (by simp))
      (hs t12) (hs t13) (hs t23) hA hcnt
