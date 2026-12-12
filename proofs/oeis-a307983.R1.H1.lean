import OMAReductions.R_oeis_a307983_R1
import Mathlib

/-!
# Proof of oeis-a307983.R1.H1 (Pentagonal Bipyramid Attainment)

Exhibits the 7-point regular pentagonal bipyramid on `S²` and proves it is injective,
lies on the unit sphere, and has exact Coulomb energy
`1/2 + 5 * √2 * (1 + √(1/2 + 1/√5))`.
-/

namespace PentagonalBipyramid

open OMA.S_oeis_a307983

noncomputable def c1 : ℝ := (Real.sqrt 5 - 1) / 4
noncomputable def s1 : ℝ := Real.sqrt (10 + 2 * Real.sqrt 5) / 4
noncomputable def c2 : ℝ := -(Real.sqrt 5 + 1) / 4
noncomputable def s2 : ℝ := Real.sqrt (10 - 2 * Real.sqrt 5) / 4
noncomputable def d1 : ℝ := Real.sqrt ((5 - Real.sqrt 5) / 2)
noncomputable def d2 : ℝ := Real.sqrt ((5 + Real.sqrt 5) / 2)

lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma sqrt5_gt_two : (2 : ℝ) < Real.sqrt 5 := by
  have h : (2 : ℝ) ^ 2 < 5 := by norm_num
  exact (Real.lt_sqrt (by norm_num)).mpr h

lemma sqrt5_lt_three : Real.sqrt 5 < 3 := by
  have h : (5 : ℝ) < (3 : ℝ) ^ 2 := by norm_num
  exact (Real.sqrt_lt' (by norm_num)).mpr h

lemma ten_sub_pos : 0 < 10 - 2 * Real.sqrt 5 := by linarith [sqrt5_lt_three]
lemma ten_add_pos : 0 < 10 + 2 * Real.sqrt 5 := by linarith [sqrt5_gt_two]
lemma d1_arg_pos : 0 < (5 - Real.sqrt 5) / 2 := by linarith [sqrt5_lt_three]
lemma d2_arg_pos : 0 < (5 + Real.sqrt 5) / 2 := by linarith [sqrt5_gt_two]

lemma s1_pos : 0 < s1 := div_pos (Real.sqrt_pos.mpr ten_add_pos) (by norm_num)
lemma s2_pos : 0 < s2 := div_pos (Real.sqrt_pos.mpr ten_sub_pos) (by norm_num)
lemma c1_pos : 0 < c1 := by unfold c1; linarith [sqrt5_gt_two]
lemma c2_neg : c2 < 0 := by unfold c2; linarith [sqrt5_gt_two]
lemma d1_pos : 0 < d1 := Real.sqrt_pos.mpr d1_arg_pos
lemma d2_pos : 0 < d2 := Real.sqrt_pos.mpr d2_arg_pos

lemma s1_sq : s1 ^ 2 = (10 + 2 * Real.sqrt 5) / 16 := by
  unfold s1
  rw [div_pow, Real.sq_sqrt ten_add_pos.le]
  norm_num

lemma s2_sq : s2 ^ 2 = (10 - 2 * Real.sqrt 5) / 16 := by
  unfold s2
  rw [div_pow, Real.sq_sqrt ten_sub_pos.le]
  norm_num

lemma c1_sq_add_s1_sq : c1 ^ 2 + s1 ^ 2 = 1 := by
  rw [s1_sq]
  unfold c1
  linarith [sqrt5_sq]

lemma c2_sq_add_s2_sq : c2 ^ 2 + s2 ^ 2 = 1 := by
  rw [s2_sq]
  unfold c2
  linarith [sqrt5_sq]

lemma s1_mul_s2 : s1 * s2 = Real.sqrt 5 / 4 := by
  unfold s1 s2
  rw [div_mul_div_comm, ← Real.sqrt_mul ten_add_pos.le]
  have hprod : (10 + 2 * Real.sqrt 5) * (10 - 2 * Real.sqrt 5) = 4 ^ 2 * 5 := by
    nlinarith [sqrt5_sq]
  rw [hprod, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

lemma d1_sq : d1 ^ 2 = (5 - Real.sqrt 5) / 2 := Real.sq_sqrt d1_arg_pos.le
lemma d2_sq : d2 ^ 2 = (5 + Real.sqrt 5) / 2 := Real.sq_sqrt d2_arg_pos.le

lemma d1_mul_d2 : d1 * d2 = Real.sqrt 5 := by
  unfold d1 d2
  rw [← Real.sqrt_mul d1_arg_pos.le]
  have hprod : (5 - Real.sqrt 5) / 2 * ((5 + Real.sqrt 5) / 2) = 5 := by
    nlinarith [sqrt5_sq]
  rw [hprod]

lemma inv_d1_add_inv_d2 :
    1 / d1 + 1 / d2 = Real.sqrt 2 * Real.sqrt (1 / 2 + 1 / Real.sqrt 5) := by
  have h5pos : (0 : ℝ) < Real.sqrt 5 := by linarith [sqrt5_gt_two]
  have harg : (0 : ℝ) ≤ 1 / 2 + 1 / Real.sqrt 5 := by positivity
  have hlhs : 0 ≤ 1 / d1 + 1 / d2 := by positivity [d1_pos, d2_pos]
  have hrhs : 0 ≤ Real.sqrt 2 * Real.sqrt (1 / 2 + 1 / Real.sqrt 5) := by positivity
  apply (sq_eq_sq₀ hlhs hrhs).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt harg]
  have hsum : d1 ^ 2 + d2 ^ 2 = 5 := by rw [d1_sq, d2_sq]; ring
  have hsqprod : d1 ^ 2 * d2 ^ 2 = 5 := by
    have := congrArg (· ^ 2) d1_mul_d2
    rw [mul_pow, sqrt5_sq] at this
    exact this
  field_simp [d1_pos.ne', d2_pos.ne', h5pos.ne']
  nlinarith [hsum, hsqprod, d1_mul_d2, sqrt5_sq]

noncomputable def config : Fin 7 → EuclideanSpace ℝ (Fin 3)
  | 0 => !₂[0, 0, 1]
  | 1 => !₂[0, 0, -1]
  | 2 => !₂[1, 0, 0]
  | 3 => !₂[c1, s1, 0]
  | 4 => !₂[c2, s2, 0]
  | 5 => !₂[c2, -s2, 0]
  | 6 => !₂[c1, -s1, 0]

private lemma norm_vec3 (a b c : ℝ) :
    ‖(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))‖ = Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Real.norm_eq_abs, sq_abs]

private lemma dist_vec3 (a1 b1 c1 a2 b2 c2 : ℝ) :
    dist (!₂[a1, b1, c1] : EuclideanSpace ℝ (Fin 3)) !₂[a2, b2, c2] =
      Real.sqrt ((a1 - a2) ^ 2 + (b1 - b2) ^ 2 + (c1 - c2) ^ 2) := by
  rw [dist_eq_norm]
  have hsub : (!₂[a1, b1, c1] : EuclideanSpace ℝ (Fin 3)) - !₂[a2, b2, c2] =
      !₂[a1 - a2, b1 - b2, c1 - c2] := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  rw [hsub, norm_vec3]

lemma config_norm : ∀ i : Fin 7, ‖config i‖ = 1 := by
  intro i
  fin_cases i <;> dsimp [config] <;> rw [norm_vec3]
  · simp
  · simp
  · simp
  · rw [show c1 ^ 2 + s1 ^ 2 + 0 ^ 2 = 1 by linarith [c1_sq_add_s1_sq], Real.sqrt_one]
  · rw [show c2 ^ 2 + s2 ^ 2 + 0 ^ 2 = 1 by linarith [c2_sq_add_s2_sq], Real.sqrt_one]
  · rw [show c2 ^ 2 + (-s2) ^ 2 + 0 ^ 2 = 1 by nlinarith [c2_sq_add_s2_sq], Real.sqrt_one]
  · rw [show c1 ^ 2 + (-s1) ^ 2 + 0 ^ 2 = 1 by nlinarith [c1_sq_add_s1_sq], Real.sqrt_one]

lemma config_injective : Function.Injective config := by
  intro i j hij
  by_contra hne
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hij
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hij
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hij
  have hlt1 : c1 < 1 := by unfold c1; linarith [sqrt5_lt_three]
  fin_cases i <;> fin_cases j <;>
    dsimp [config] at h0 h1 h2 <;>
    (try exact absurd rfl hne) <;>
    linarith [c1_pos, c2_neg, s1_pos, s2_pos, hlt1]

private lemma adj_sq_1 (a b : ℝ) (ha : a = c1) (hb : b = s1) :
    (1 - a) ^ 2 + (0 - b) ^ 2 + 0 ^ 2 = (5 - Real.sqrt 5) / 2 := by
  subst ha hb
  have hs1 := c1_sq_add_s1_sq
  unfold c1 at hs1 ⊢
  nlinarith [hs1]

private lemma adj_sq_2 (sg : ℝ) (hsg : sg ^ 2 = 1) :
    (c1 - c2) ^ 2 + (sg * s1 - sg * s2) ^ 2 + 0 ^ 2 = (5 - Real.sqrt 5) / 2 := by
  have h1 : (sg * s1 - sg * s2) ^ 2 = sg ^ 2 * (s1 ^ 2 + s2 ^ 2 - 2 * (s1 * s2)) := by ring
  rw [h1, hsg, one_mul, s1_mul_s2]
  have hc1s1 := c1_sq_add_s1_sq
  have hc2s2 := c2_sq_add_s2_sq
  have hcc : c1 * c2 = -(1 / 4 : ℝ) := by unfold c1 c2; nlinarith [sqrt5_sq]
  linarith [hc1s1, hc2s2, hcc, show c1 = (Real.sqrt 5 - 1) / 4 from rfl]

private lemma diag_sq_1 (sg : ℝ) (hsg : sg ^ 2 = 1) :
    (1 - c2) ^ 2 + (0 - sg * s2) ^ 2 + 0 ^ 2 = (5 + Real.sqrt 5) / 2 := by
  have h1 : (0 - sg * s2) ^ 2 = sg ^ 2 * s2 ^ 2 := by ring
  rw [h1, hsg, one_mul]
  have hs2 := c2_sq_add_s2_sq
  unfold c2 at hs2 ⊢
  nlinarith [hs2]

private lemma diag_sq_2 (sg : ℝ) (hsg : sg ^ 2 = 1) :
    (c1 - c2) ^ 2 + (sg * s1 - -(sg * s2)) ^ 2 + 0 ^ 2 = (5 + Real.sqrt 5) / 2 := by
  have h1 : (sg * s1 - -(sg * s2)) ^ 2 = sg ^ 2 * (s1 ^ 2 + s2 ^ 2 + 2 * (s1 * s2)) := by ring
  rw [h1, hsg, one_mul, s1_mul_s2]
  have hc1s1 := c1_sq_add_s1_sq
  have hc2s2 := c2_sq_add_s2_sq
  have hcc : c1 * c2 = -(1 / 4 : ℝ) := by unfold c1 c2; nlinarith [sqrt5_sq]
  linarith [hc1s1, hc2s2, hcc]

private lemma dist_01 : dist (config 0) (config 1) = 2 := by
  dsimp [config]; rw [dist_vec3]; norm_num

private lemma dist_pole_eq (p a b : ℝ) (hp : p ^ 2 = 1) (hab : a ^ 2 + b ^ 2 = 1) :
    Real.sqrt ((0 - a) ^ 2 + (0 - b) ^ 2 + (p - 0) ^ 2) = Real.sqrt 2 := by
  congr 1; nlinarith

private lemma dist_02 : dist (config 0) (config 2) = Real.sqrt 2 := by
  dsimp [config]; rw [dist_vec3]; exact dist_pole_eq 1 1 0 (by norm_num) (by norm_num)
private lemma dist_03 : dist (config 0) (config 3) = Real.sqrt 2 := by
  dsimp [config]; rw [dist_vec3]; exact dist_pole_eq 1 c1 s1 (by norm_num) c1_sq_add_s1_sq
private lemma dist_04 : dist (config 0) (config 4) = Real.sqrt 2 := by
  dsimp [config]; rw [dist_vec3]; exact dist_pole_eq 1 c2 s2 (by norm_num) c2_sq_add_s2_sq
private lemma dist_05 : dist (config 0) (config 5) = Real.sqrt 2 := by
  dsimp [config]; rw [dist_vec3]
  exact dist_pole_eq 1 c2 (-s2) (by norm_num) (by nlinarith [c2_sq_add_s2_sq])
private lemma dist_06 : dist (config 0) (config 6) = Real.sqrt 2 := by
  dsimp [config]; rw [dist_vec3]
  exact dist_pole_eq 1 c1 (-s1) (by norm_num) (by nlinarith [c1_sq_add_s1_sq])

private lemma dist_12 : dist (config 1) (config 2) = Real.sqrt 2 := by
  dsimp [config]; rw [dist_vec3]; exact dist_pole_eq (-1) 1 0 (by norm_num) (by norm_num)
private lemma dist_13 : dist (config 1) (config 3) = Real.sqrt 2 := by
  dsimp [config]; rw [dist_vec3]; exact dist_pole_eq (-1) c1 s1 (by norm_num) c1_sq_add_s1_sq
private lemma dist_14 : dist (config 1) (config 4) = Real.sqrt 2 := by
  dsimp [config]; rw [dist_vec3]; exact dist_pole_eq (-1) c2 s2 (by norm_num) c2_sq_add_s2_sq
private lemma dist_15 : dist (config 1) (config 5) = Real.sqrt 2 := by
  dsimp [config]; rw [dist_vec3]
  exact dist_pole_eq (-1) c2 (-s2) (by norm_num) (by nlinarith [c2_sq_add_s2_sq])
private lemma dist_16 : dist (config 1) (config 6) = Real.sqrt 2 := by
  dsimp [config]; rw [dist_vec3]
  exact dist_pole_eq (-1) c1 (-s1) (by norm_num) (by nlinarith [c1_sq_add_s1_sq])

private lemma dist_23 : dist (config 2) (config 3) = d1 := by
  dsimp [config]; rw [dist_vec3, show (1 - c1) ^ 2 + (0 - s1) ^ 2 + (0 - 0) ^ 2 = (5 - Real.sqrt 5) / 2 by
    simpa using adj_sq_1 c1 s1 rfl rfl]; rfl
private lemma dist_26 : dist (config 2) (config 6) = d1 := by
  dsimp [config]; rw [dist_vec3, show (1 - c1) ^ 2 + (0 - -s1) ^ 2 + (0 - 0) ^ 2 = (5 - Real.sqrt 5) / 2 by
    have h := adj_sq_1 c1 s1 rfl rfl; linarith]; rfl
private lemma dist_34 : dist (config 3) (config 4) = d1 := by
  dsimp [config]; rw [dist_vec3]
  have h := adj_sq_2 1 (by norm_num)
  rw [show (c1 - c2) ^ 2 + (s1 - s2) ^ 2 + (0 - 0) ^ 2 = (5 - Real.sqrt 5) / 2 by linarith]; rfl
private lemma dist_45 : dist (config 4) (config 5) = d1 := by
  dsimp [config]; rw [dist_vec3]
  have h : (c2 - c2) ^ 2 + (s2 - -s2) ^ 2 + (0 - 0) ^ 2 = (5 - Real.sqrt 5) / 2 := by
    have := s2_sq; linarith
  rw [h]; rfl
private lemma dist_56 : dist (config 5) (config 6) = d1 := by
  dsimp [config]; rw [dist_vec3]
  have h := adj_sq_2 (-1) (by norm_num)
  have heq : (c2 - c1) ^ 2 + (-s2 - -s1) ^ 2 + (0 - 0) ^ 2 =
      (c1 - c2) ^ 2 + (-1 * s1 - -1 * s2) ^ 2 + 0 ^ 2 := by ring
  rw [heq, h]; rfl

private lemma dist_24 : dist (config 2) (config 4) = d2 := by
  dsimp [config]; rw [dist_vec3]
  have h := diag_sq_1 1 (by norm_num)
  rw [show (1 - c2) ^ 2 + (0 - s2) ^ 2 + (0 - 0) ^ 2 = (5 + Real.sqrt 5) / 2 by linarith]; rfl
private lemma dist_25 : dist (config 2) (config 5) = d2 := by
  dsimp [config]; rw [dist_vec3]
  have h := diag_sq_1 (-1) (by norm_num)
  rw [show (1 - c2) ^ 2 + (0 - -s2) ^ 2 + (0 - 0) ^ 2 = (5 + Real.sqrt 5) / 2 by linarith]; rfl
private lemma dist_36 : dist (config 3) (config 6) = d2 := by
  dsimp [config]; rw [dist_vec3]
  have h : (c1 - c1) ^ 2 + (s1 - -s1) ^ 2 + (0 - 0) ^ 2 = (5 + Real.sqrt 5) / 2 := by
    have := s1_sq; linarith
  rw [h]; rfl
private lemma dist_35 : dist (config 3) (config 5) = d2 := by
  dsimp [config]; rw [dist_vec3]
  have h := diag_sq_2 1 (by norm_num)
  rw [show (c1 - c2) ^ 2 + (s1 - -s2) ^ 2 + (0 - 0) ^ 2 = (5 + Real.sqrt 5) / 2 by linarith]; rfl
private lemma dist_46 : dist (config 4) (config 6) = d2 := by
  dsimp [config]; rw [dist_vec3]
  have h := diag_sq_2 (-1) (by norm_num)
  have heq : (c2 - c1) ^ 2 + (s2 - -s1) ^ 2 + (0 - 0) ^ 2 =
      (c1 - c2) ^ 2 + (-1 * s1 - -(-1 * s2)) ^ 2 + 0 ^ 2 := by ring
  rw [heq, h]; rfl

lemma config_energy : energy config = OMA.S_oeis_a307983.c := by
  have hexpand : energy config =
      (1 / dist (config 0) (config 1) + 1 / dist (config 0) (config 2) +
        1 / dist (config 0) (config 3) + 1 / dist (config 0) (config 4) +
        1 / dist (config 0) (config 5) + 1 / dist (config 0) (config 6)) +
      (1 / dist (config 1) (config 2) + 1 / dist (config 1) (config 3) +
        1 / dist (config 1) (config 4) + 1 / dist (config 1) (config 5) +
        1 / dist (config 1) (config 6)) +
      (1 / dist (config 2) (config 3) + 1 / dist (config 2) (config 4) +
        1 / dist (config 2) (config 5) + 1 / dist (config 2) (config 6)) +
      (1 / dist (config 3) (config 4) + 1 / dist (config 3) (config 5) +
        1 / dist (config 3) (config 6)) +
      (1 / dist (config 4) (config 5) + 1 / dist (config 4) (config 6)) +
      (1 / dist (config 5) (config 6)) := by
    unfold energy
    have hi0 : Finset.Ioi (0 : Fin 7) = {1, 2, 3, 4, 5, 6} := by decide
    have hi1 : Finset.Ioi (1 : Fin 7) = {2, 3, 4, 5, 6} := by decide
    have hi2 : Finset.Ioi (2 : Fin 7) = {3, 4, 5, 6} := by decide
    have hi3 : Finset.Ioi (3 : Fin 7) = {4, 5, 6} := by decide
    have hi4 : Finset.Ioi (4 : Fin 7) = {5, 6} := by decide
    have hi5 : Finset.Ioi (5 : Fin 7) = {6} := by decide
    have hi6 : Finset.Ioi (6 : Fin 7) = ∅ := by decide
    rw [Fin.sum_univ_seven, hi0, hi1, hi2, hi3, hi4, hi5, hi6]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton, Finset.sum_empty, add_zero]
    ring
  rw [hexpand, dist_01, dist_02, dist_03, dist_04, dist_05, dist_06,
    dist_12, dist_13, dist_14, dist_15, dist_16,
    dist_23, dist_24, dist_25, dist_26, dist_34, dist_35, dist_36, dist_45, dist_46, dist_56]
  have hsqrt2 : 10 * (1 / Real.sqrt 2) = 5 * Real.sqrt 2 := by
    have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [h2pos.ne']
    linarith [h2sq]
  have hsum :
      ((1 / (2 : ℝ) + 1 / Real.sqrt 2 + 1 / Real.sqrt 2 + 1 / Real.sqrt 2 +
          1 / Real.sqrt 2 + 1 / Real.sqrt 2) +
        (1 / Real.sqrt 2 + 1 / Real.sqrt 2 + 1 / Real.sqrt 2 + 1 / Real.sqrt 2 + 1 / Real.sqrt 2) +
        (1 / d1 + 1 / d2 + 1 / d2 + 1 / d1) +
        (1 / d1 + 1 / d2 + 1 / d2) +
        (1 / d1 + 1 / d2) +
        (1 / d1)) = 1 / 2 + 10 * (1 / Real.sqrt 2) + 5 * (1 / d1 + 1 / d2) := by ring
  rw [hsum, hsqrt2, inv_d1_add_inv_d2]
  unfold OMA.S_oeis_a307983.c
  ring

end PentagonalBipyramid

theorem OMA.solution : OMA.R_oeis_a307983_R1.H1 :=
  ⟨PentagonalBipyramid.config, PentagonalBipyramid.config_injective,
   PentagonalBipyramid.config_norm, PentagonalBipyramid.config_energy⟩
