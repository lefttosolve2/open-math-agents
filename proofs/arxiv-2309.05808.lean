import OMAStatements.S_arxiv_2309_05808
import Mathlib

theorem OMA.a2309_mono (x y z : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (a b c : ℕ) : -1 ≤ x^a*y^b*z^c ∧ x^a*y^b*z^c ≤ 1 := by
  apply abs_le.mp
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
  have ha : |x| ^ a ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
  have hb : |y| ^ b ≤ 1 := pow_le_one₀ (abs_nonneg y) hy
  have hc : |z| ^ c ≤ 1 := pow_le_one₀ (abs_nonneg z) hz
  exact mul_le_one₀ (mul_le_one₀ ha (by positivity) hb) (by positivity) hc

def OMA.a2309R1 (x y z : ℝ) : ℝ :=
  (-204) * (x^0*y^0*z^3) +
    (60) * (x^0*y^1*z^2) +
    (-36) * (x^0*y^2*z^1) +
    (1350) * (x^0*y^2*z^3) +
    (24) * (x^0*y^3*z^0) +
    (162) * (x^0*y^4*z^1) +
    (156) * (x^1*y^0*z^2) +
    (-918) * (x^1*y^0*z^4) +
    (108) * (x^2*y^0*z^1) +
    (-36) * (x^2*y^1*z^0) +
    (-54) * (x^2*y^1*z^2) +
    (-810) * (x^2*y^2*z^1) +
    (-216) * (x^2*y^3*z^0) +
    (162) * (x^4*y^1*z^0)

theorem OMA.a2309R1_ge (x y z : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    -4296 ≤ OMA.a2309R1 x y z := by
  unfold OMA.a2309R1
  linarith [(OMA.a2309_mono x y z hx hy hz 0 0 3).1, (OMA.a2309_mono x y z hx hy hz 0 0 3).2, (OMA.a2309_mono x y z hx hy hz 0 1 2).1, (OMA.a2309_mono x y z hx hy hz 0 1 2).2, (OMA.a2309_mono x y z hx hy hz 0 2 1).1, (OMA.a2309_mono x y z hx hy hz 0 2 1).2, (OMA.a2309_mono x y z hx hy hz 0 2 3).1, (OMA.a2309_mono x y z hx hy hz 0 2 3).2, (OMA.a2309_mono x y z hx hy hz 0 3 0).1, (OMA.a2309_mono x y z hx hy hz 0 3 0).2, (OMA.a2309_mono x y z hx hy hz 0 4 1).1, (OMA.a2309_mono x y z hx hy hz 0 4 1).2, (OMA.a2309_mono x y z hx hy hz 1 0 2).1, (OMA.a2309_mono x y z hx hy hz 1 0 2).2, (OMA.a2309_mono x y z hx hy hz 1 0 4).1, (OMA.a2309_mono x y z hx hy hz 1 0 4).2, (OMA.a2309_mono x y z hx hy hz 2 0 1).1, (OMA.a2309_mono x y z hx hy hz 2 0 1).2, (OMA.a2309_mono x y z hx hy hz 2 1 0).1, (OMA.a2309_mono x y z hx hy hz 2 1 0).2, (OMA.a2309_mono x y z hx hy hz 2 1 2).1, (OMA.a2309_mono x y z hx hy hz 2 1 2).2, (OMA.a2309_mono x y z hx hy hz 2 2 1).1, (OMA.a2309_mono x y z hx hy hz 2 2 1).2, (OMA.a2309_mono x y z hx hy hz 2 3 0).1, (OMA.a2309_mono x y z hx hy hz 2 3 0).2, (OMA.a2309_mono x y z hx hy hz 4 1 0).1, (OMA.a2309_mono x y z hx hy hz 4 1 0).2]

def OMA.a2309R2 (x y z : ℝ) : ℝ :=
  (-108) * (x^0*y^1*z^2) +
    (36) * (x^1*y^0*z^2) +
    (-162) * (x^1*y^0*z^4) +
    (108) * (x^2*y^1*z^0) +
    (810) * (x^2*y^1*z^2) +
    (-24) * (x^3*y^0*z^0) +
    (216) * (x^3*y^0*z^2) +
    (-486) * (x^4*y^1*z^0)

theorem OMA.a2309R2_ge (x y z : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    -1950 ≤ OMA.a2309R2 x y z := by
  unfold OMA.a2309R2
  linarith [(OMA.a2309_mono x y z hx hy hz 0 1 2).1, (OMA.a2309_mono x y z hx hy hz 0 1 2).2, (OMA.a2309_mono x y z hx hy hz 1 0 2).1, (OMA.a2309_mono x y z hx hy hz 1 0 2).2, (OMA.a2309_mono x y z hx hy hz 1 0 4).1, (OMA.a2309_mono x y z hx hy hz 1 0 4).2, (OMA.a2309_mono x y z hx hy hz 2 1 0).1, (OMA.a2309_mono x y z hx hy hz 2 1 0).2, (OMA.a2309_mono x y z hx hy hz 2 1 2).1, (OMA.a2309_mono x y z hx hy hz 2 1 2).2, (OMA.a2309_mono x y z hx hy hz 3 0 0).1, (OMA.a2309_mono x y z hx hy hz 3 0 0).2, (OMA.a2309_mono x y z hx hy hz 3 0 2).1, (OMA.a2309_mono x y z hx hy hz 3 0 2).2, (OMA.a2309_mono x y z hx hy hz 4 1 0).1, (OMA.a2309_mono x y z hx hy hz 4 1 0).2]

def OMA.a2309R3 (x y z : ℝ) : ℝ :=
  (24) * (x^0*y^0*z^3) +
    (-36) * (x^0*y^2*z^1) +
    (-216) * (x^0*y^2*z^3) +
    (162) * (x^0*y^4*z^1) +
    (-108) * (x^1*y^0*z^2) +
    (486) * (x^1*y^0*z^4) +
    (36) * (x^1*y^2*z^0) +
    (-486) * (x^1*y^2*z^2)

theorem OMA.a2309R3_ge (x y z : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    -1554 ≤ OMA.a2309R3 x y z := by
  unfold OMA.a2309R3
  linarith [(OMA.a2309_mono x y z hx hy hz 0 0 3).1, (OMA.a2309_mono x y z hx hy hz 0 0 3).2, (OMA.a2309_mono x y z hx hy hz 0 2 1).1, (OMA.a2309_mono x y z hx hy hz 0 2 1).2, (OMA.a2309_mono x y z hx hy hz 0 2 3).1, (OMA.a2309_mono x y z hx hy hz 0 2 3).2, (OMA.a2309_mono x y z hx hy hz 0 4 1).1, (OMA.a2309_mono x y z hx hy hz 0 4 1).2, (OMA.a2309_mono x y z hx hy hz 1 0 2).1, (OMA.a2309_mono x y z hx hy hz 1 0 2).2, (OMA.a2309_mono x y z hx hy hz 1 0 4).1, (OMA.a2309_mono x y z hx hy hz 1 0 4).2, (OMA.a2309_mono x y z hx hy hz 1 2 0).1, (OMA.a2309_mono x y z hx hy hz 1 2 0).2, (OMA.a2309_mono x y z hx hy hz 1 2 2).1, (OMA.a2309_mono x y z hx hy hz 1 2 2).2]

open OMA.S_arxiv_2309_05808 in
theorem OMA.a2309_key (x y z : ℝ) :
    (x*y) * traceDerivative 1 2 3 x y z y (-x) 0 + (x*z) * traceDerivative 1 2 3 x y z z 0 (-x) +
      (y*z) * traceDerivative 1 2 3 x y z 0 z (-y) =
    (x*y)^2 * (8 + perturbationSize * OMA.a2309R1 x y z) +
      (x*z)^2 * (16 + perturbationSize * OMA.a2309R2 x y z) +
      (y*z)^2 * (8 + perturbationSize * OMA.a2309R3 x y z) := by
  unfold traceDerivative traceCorrection traceTerm harmonicCubic cubicD
    OMA.a2309R1 OMA.a2309R2 OMA.a2309R3
  ring

open OMA.S_arxiv_2309_05808 in
theorem OMA.a2309_products (x y z : ℝ) (h : x^2 + y^2 + z^2 = 1)
    (hv : vanishingShapeDerivative 1 2 3 x y z) :
    x * y = 0 ∧ x * z = 0 ∧ y * z = 0 := by
  have hx : |x| ≤ 1 := (sq_le_one_iff_abs_le_one x).mp (by nlinarith [sq_nonneg y, sq_nonneg z])
  have hy : |y| ≤ 1 := (sq_le_one_iff_abs_le_one y).mp (by nlinarith [sq_nonneg x, sq_nonneg z])
  have hz : |z| ≤ 1 := (sq_le_one_iff_abs_le_one z).mp (by nlinarith [sq_nonneg x, sq_nonneg y])
  have e1 := (hv y (-x) 0 (by ring)).1
  have e2 := (hv z 0 (-x) (by ring)).1
  have e3 := (hv 0 z (-y) (by ring)).1
  have key := OMA.a2309_key x y z
  rw [e1, e2, e3] at key
  have hε : perturbationSize = 1 / 10000 := rfl
  rw [hε] at key
  have b1 := OMA.a2309R1_ge x y z hx hy hz
  have b2 := OMA.a2309R2_ge x y z hx hy hz
  have b3 := OMA.a2309R3_ge x y z hx hy hz
  have c1 : 7 ≤ 8 + 1 / 10000 * OMA.a2309R1 x y z := by linarith
  have c2 : 7 ≤ 16 + 1 / 10000 * OMA.a2309R2 x y z := by linarith
  have c3 : 7 ≤ 8 + 1 / 10000 * OMA.a2309R3 x y z := by linarith
  have p1 := mul_le_mul_of_nonneg_left c1 (sq_nonneg (x*y))
  have p2 := mul_le_mul_of_nonneg_left c2 (sq_nonneg (x*z))
  have p3 := mul_le_mul_of_nonneg_left c3 (sq_nonneg (y*z))
  have s1 : (x*y)^2 = 0 := by nlinarith [sq_nonneg (x*y), sq_nonneg (x*z), sq_nonneg (y*z)]
  have s2 : (x*z)^2 = 0 := by nlinarith [sq_nonneg (x*y), sq_nonneg (x*z), sq_nonneg (y*z)]
  have s3 : (y*z)^2 = 0 := by nlinarith [sq_nonneg (x*y), sq_nonneg (x*z), sq_nonneg (y*z)]
  exact ⟨pow_eq_zero_iff (two_ne_zero) |>.mp s1, pow_eq_zero_iff (two_ne_zero) |>.mp s2,
    pow_eq_zero_iff (two_ne_zero) |>.mp s3⟩

open OMA.S_arxiv_2309_05808 in
theorem OMA.a2309_no_vanish (x y z : ℝ) (h : x^2 + y^2 + z^2 = 1) :
    ¬ vanishingShapeDerivative 1 2 3 x y z := by
  intro hv
  obtain ⟨hxy, hxz, hyz⟩ := OMA.a2309_products x y z h hv
  have hε : perturbationSize = 1 / 10000 := rfl
  by_cases hx0 : x = 0
  · subst hx0
    rcases mul_eq_zero.mp hyz with hy0 | hz0
    · subst hy0
      have hz2 : z^2 = 1 := by linarith
      have hc := (hv 1 0 0 (by ring)).2 (by norm_num)
      unfold cubicDerivative radiusTerm harmonicCubic cubicD cubicDD at hc
      rw [hε] at hc
      have hz4 : z^4 = 1 := by nlinarith
      nlinarith
    · subst hz0
      have hy2 : y^2 = 1 := by linarith
      have hc := (hv 0 0 1 (by ring)).2 (by norm_num)
      unfold cubicDerivative radiusTerm harmonicCubic cubicD cubicDD at hc
      rw [hε] at hc
      have hy4 : y^4 = 1 := by nlinarith
      nlinarith
  · have hy0 : y = 0 := (mul_eq_zero.mp hxy).resolve_left hx0
    have hz0 : z = 0 := (mul_eq_zero.mp hxz).resolve_left hx0
    subst hy0; subst hz0
    have hx2 : x^2 = 1 := by linarith
    have hc := (hv 0 1 0 (by ring)).2 (by norm_num)
    unfold cubicDerivative radiusTerm harmonicCubic cubicD cubicDD at hc
    rw [hε] at hc
    have hx4 : x^4 = 1 := by nlinarith
    nlinarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2309_05808.main) := by
  rintro ⟨r, hr, hmax⟩
  haveI : Nonempty OMA.S_arxiv_2309_05808.UnitSphere :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hr.continuousOn
  obtain ⟨s, t, A, B, C, D, hs, ht, hproj, himp⟩ := hmax p hp
  have hB : s * B = 0 := by have h := hproj 1 0; ring_nf at h; linarith
  have hC : t * C = 0 := by have h := hproj 0 1; ring_nf at h; linarith
  have hB0 : B = 0 := (mul_eq_zero.mp hB).resolve_left hs.ne'
  have hC0 : C = 0 := (mul_eq_zero.mp hC).resolve_left ht.ne'
  have h11 := hproj 1 1
  have h1m := hproj 1 (-1)
  subst hB0; subst hC0
  have hD : s * D = 0 := by ring_nf at h11 h1m; linarith
  have hD0 : D = 0 := (mul_eq_zero.mp hD).resolve_left hs.ne'
  subst hD0
  have hA : t * A = 0 := by ring_nf at h11; linarith
  have hA0 : A = 0 := (mul_eq_zero.mp hA).resolve_left ht.ne'
  have hv := himp ⟨hA0, rfl, rfl, rfl⟩
  have hn : ‖(p : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at hn
  simp only [Real.norm_eq_abs, sq_abs] at hn
  exact OMA.a2309_no_vanish _ _ _ hn hv
