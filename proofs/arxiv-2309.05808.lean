import OMAStatements.S_arxiv_2309_05808
import Mathlib

open OMA.S_arxiv_2309_05808

lemma Gbound (X Y Z m1 m2 m3 : ℝ) (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1)
    (hZ0 : 0 ≤ Z) (hZ1 : Z ≤ 1) (h1 : |m1| ≤ 1) (h2 : |m2| ≤ 1) :
    |(24 - 216*X)*(Y - 3*Z)*m3 + (-6*Y*(12 - 54*Y))*m2 + 3*(12 - 54*Z)*(m2^2 - m1^2)|
      ≤ 1000*(|m1|+|m2|+|m3|) := by
  have a1 : |(24 - 216*X)*(Y - 3*Z)| ≤ 576 := by
    have u : |24 - 216*X| ≤ 192 := by rw [abs_le]; constructor <;> linarith
    have v : |Y - 3*Z| ≤ 3 := by rw [abs_le]; constructor <;> linarith
    calc |(24 - 216*X)*(Y - 3*Z)| = |24 - 216*X| * |Y - 3*Z| := abs_mul _ _
      _ ≤ 192 * 3 := mul_le_mul u v (abs_nonneg _) (by norm_num)
      _ = 576 := by norm_num
  have a2 : |-6*Y*(12 - 54*Y)| ≤ 252 := by
    have u : |-6*Y| ≤ 6 := by rw [abs_le]; constructor <;> linarith
    have v : |12 - 54*Y| ≤ 42 := by rw [abs_le]; constructor <;> linarith
    calc |-6*Y*(12 - 54*Y)| = |-6*Y| * |12 - 54*Y| := abs_mul _ _
      _ ≤ 6 * 42 := mul_le_mul u v (abs_nonneg _) (by norm_num)
      _ = 252 := by norm_num
  have a3 : |3*(12 - 54*Z)| ≤ 126 := by rw [abs_le]; constructor <;> linarith
  have s1 : m1^2 ≤ |m1| := by rw [← sq_abs]; nlinarith [abs_nonneg m1]
  have s2 : m2^2 ≤ |m2| := by rw [← sq_abs]; nlinarith [abs_nonneg m2]
  have q : |m2^2 - m1^2| ≤ |m1| + |m2| := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg m1, sq_nonneg m2, abs_nonneg m1, abs_nonneg m2]
  have b1 : |(24 - 216*X)*(Y - 3*Z)*m3| ≤ 576*|m3| :=
    (abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right a1 (abs_nonneg _))
  have b2 : |(-6*Y*(12 - 54*Y))*m2| ≤ 252*|m2| :=
    (abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right a2 (abs_nonneg _))
  have b3 : |3*(12 - 54*Z)*(m2^2 - m1^2)| ≤ 126*(|m1|+|m2|) :=
    (abs_mul _ _).le.trans (mul_le_mul a3 q (abs_nonneg _) (by norm_num))
  linarith [abs_add_three ((24 - 216*X)*(Y - 3*Z)*m3) ((-6*Y*(12 - 54*Y))*m2)
    (3*(12 - 54*Z)*(m2^2 - m1^2)), abs_nonneg m1, abs_nonneg m2, abs_nonneg m3]

lemma axis (x y z Gx Gy Gz : ℝ) (ax : |x| ≤ 1) (ay : |y| ≤ 1) (az : |z| ≤ 1)
    (gx : |Gx| ≤ 1000*(|y*z|+|z*x|+|x*y|)) (gy : |Gy| ≤ 1000*(|y*z|+|z*x|+|x*y|))
    (gz : |Gz| ≤ 1000*(|y*z|+|z*x|+|x*y|))
    (e1 : 8*(y*z) + (1/10000)*(z*Gy - y*Gz) = 0)
    (e2 : 16*(z*x) + (1/10000)*(z*Gx - x*Gz) = 0)
    (e3 : 8*(x*y) + (1/10000)*(y*Gx - x*Gy) = 0) :
    y*z = 0 ∧ z*x = 0 ∧ x*y = 0 := by
  have key : ∀ a b P Q : ℝ, |a| ≤ 1 → |b| ≤ 1 → |a*P - b*Q| ≤ |P| + |Q| := by
    intro a b P Q ha hb
    have hP : |a*P| ≤ |P| := by rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg P]
    have hQ : |b*Q| ≤ |Q| := by rw [abs_mul]; nlinarith [abs_nonneg b, abs_nonneg Q]
    rw [abs_le] at hP hQ ⊢
    constructor <;> linarith [hP.1, hP.2, hQ.1, hQ.2]
  have k1 : |y*z| ≤ (1/80000)*(|Gy| + |Gz|) := by
    have h := key z y Gy Gz az ay
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1, h.2]
  have k2 : |z*x| ≤ (1/160000)*(|Gx| + |Gz|) := by
    have h := key z x Gx Gz az ax
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1, h.2]
  have k3 : |x*y| ≤ (1/80000)*(|Gx| + |Gy|) := by
    have h := key y x Gx Gy ay ax
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1, h.2]
  have n1 := abs_nonneg (y*z)
  have n2 := abs_nonneg (z*x)
  have n3 := abs_nonneg (x*y)
  have z1 : |y*z| = 0 := by linarith
  have z2 : |z*x| = 0 := by linarith
  have z3 : |x*y| = 0 := by linarith
  exact ⟨abs_eq_zero.mp z1, abs_eq_zero.mp z2, abs_eq_zero.mp z3⟩

lemma core (x y z : ℝ) (hs : x^2+y^2+z^2 = 1) (hv : vanishingShapeDerivative 1 2 3 x y z) :
    False := by
  have t1 := (hv 0 z (-y) (by ring)).1
  have t2 := (hv z 0 (-x) (by ring)).1
  have t3 := (hv y (-x) 0 (by ring)).1
  have hX0 := sq_nonneg x
  have hY0 := sq_nonneg y
  have hZ0 := sq_nonneg z
  have hX1 : x^2 ≤ 1 := by linarith
  have hY1 : y^2 ≤ 1 := by linarith
  have hZ1 : z^2 ≤ 1 := by linarith
  have ax : |x| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have ay : |y| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have az : |z| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have m1 : |y*z| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg y, abs_nonneg z]
  have m2 : |z*x| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg z, abs_nonneg x]
  have m3 : |x*y| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]
  obtain ⟨Gx, hGx⟩ : ∃ G : ℝ, G = (24 - 216*x^2)*(y^2 - 3*z^2)*(x*y)
      + (-6*y^2*(12 - 54*y^2))*(z*x) + 3*(12 - 54*z^2)*((z*x)^2 - (y*z)^2) := ⟨_, rfl⟩
  obtain ⟨Gy, hGy⟩ : ∃ G : ℝ, G = (24 - 216*y^2)*(z^2 - 3*x^2)*(y*z)
      + (-6*z^2*(12 - 54*z^2))*(x*y) + 3*(12 - 54*x^2)*((x*y)^2 - (z*x)^2) := ⟨_, rfl⟩
  obtain ⟨Gz, hGz⟩ : ∃ G : ℝ, G = (24 - 216*z^2)*(x^2 - 3*y^2)*(z*x)
      + (-6*x^2*(12 - 54*x^2))*(y*z) + 3*(12 - 54*y^2)*((y*z)^2 - (x*y)^2) := ⟨_, rfl⟩
  have gx : |Gx| ≤ 1000*(|y*z|+|z*x|+|x*y|) := by
    rw [hGx]; exact Gbound (x^2) (y^2) (z^2) (y*z) (z*x) (x*y) hX0 hX1 hY0 hY1 hZ0 hZ1 m1 m2
  have gy : |Gy| ≤ 1000*(|y*z|+|z*x|+|x*y|) := by
    rw [hGy]
    linarith [Gbound (y^2) (z^2) (x^2) (z*x) (x*y) (y*z) hY0 hY1 hZ0 hZ1 hX0 hX1 m2 m3]
  have gz : |Gz| ≤ 1000*(|y*z|+|z*x|+|x*y|) := by
    rw [hGz]
    linarith [Gbound (z^2) (x^2) (y^2) (x*y) (y*z) (z*x) hZ0 hZ1 hX0 hX1 hY0 hY1 m3 m1]
  simp only [traceDerivative, traceCorrection, traceTerm, harmonicCubic, cubicD,
    perturbationSize] at t1 t2 t3
  have e1 : 8*(y*z) + (1/10000)*(z*Gy - y*Gz) = 0 := by
    rw [hGy, hGz]; linear_combination t1
  have e2 : 16*(z*x) + (1/10000)*(z*Gx - x*Gz) = 0 := by
    rw [hGx, hGz]; linear_combination t2
  have e3 : 8*(x*y) + (1/10000)*(y*Gx - x*Gy) = 0 := by
    rw [hGx, hGy]; linear_combination t3
  obtain ⟨h1, h2, h3⟩ := axis x y z Gx Gy Gz ax ay az gx gy gz e1 e2 e3
  rcases mul_eq_zero.mp h1 with hy | hz
  · rcases mul_eq_zero.mp h2 with hz | hx
    · subst hy hz
      have c := (hv 0 1 0 (by ring)).2 (by norm_num)
      simp only [cubicDerivative, radiusTerm, harmonicCubic, cubicD, cubicDD,
        perturbationSize] at c
      have hx2 : x^2 = 1 := by linarith
      have hx4 : x^4 = 1 := by rw [show x^4 = (x^2)^2 by ring, hx2]; norm_num
      linarith
    · subst hy hx
      have c := (hv 1 0 0 (by ring)).2 (by norm_num)
      simp only [cubicDerivative, radiusTerm, harmonicCubic, cubicD, cubicDD,
        perturbationSize] at c
      have hz2 : z^2 = 1 := by linarith
      have hz4 : z^4 = 1 := by rw [show z^4 = (z^2)^2 by ring, hz2]; norm_num
      linarith
  · rcases mul_eq_zero.mp h3 with hx | hy
    · subst hz hx
      have c := (hv 0 0 1 (by ring)).2 (by norm_num)
      simp only [cubicDerivative, radiusTerm, harmonicCubic, cubicD, cubicDD,
        perturbationSize] at c
      have hy2 : y^2 = 1 := by linarith
      have hy4 : y^4 = 1 := by rw [show y^4 = (y^2)^2 by ring, hy2]; norm_num
      linarith
    · subst hz hy
      have c := (hv 0 1 0 (by ring)).2 (by norm_num)
      simp only [cubicDerivative, radiusTerm, harmonicCubic, cubicD, cubicDD,
        perturbationSize] at c
      have hx2 : x^2 = 1 := by linarith
      have hx4 : x^4 = 1 := by rw [show x^4 = (x^2)^2 by ring, hx2]; norm_num
      linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2309_05808.main) := by
  rintro ⟨r, hr, hmax⟩
  have hne : (Set.univ : Set UnitSphere).Nonempty :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩, trivial⟩
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMaxOn hne hr.continuousOn
  obtain ⟨s, t, A, B, C, D, hs, ht, hproj, himp⟩ := hmax p hp
  have sB : s * B = 0 := by linarith [hproj 1 0]
  have tC : t * C = 0 := by linarith [hproj 0 1]
  have hB : B = 0 := (mul_eq_zero.mp sB).resolve_left hs.ne'
  have hC : C = 0 := (mul_eq_zero.mp tC).resolve_left ht.ne'
  subst hB hC
  have tA : t * A = 0 := by linarith [hproj 1 1, hproj 1 (-1)]
  have sD : s * D = 0 := by linarith [hproj 1 1, hproj 1 (-1)]
  have hA : A = 0 := (mul_eq_zero.mp tA).resolve_left ht.ne'
  have hD : D = 0 := (mul_eq_zero.mp sD).resolve_left hs.ne'
  have hv := himp ⟨hA, rfl, rfl, hD⟩
  have h1 : ‖(p : E)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have h2 : (p.val 0)^2 + (p.val 1)^2 + (p.val 2)^2 = 1 := by
    have h3 := EuclideanSpace.real_norm_sq_eq p.val
    rw [h1, Fin.sum_univ_three] at h3
    linarith
  exact core _ _ _ h2 hv
