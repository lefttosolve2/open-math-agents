import OMAStatements.S_mo_255832
import Mathlib

namespace W208B
open OMA.S_mo_255832

theorem o_wyz (x y z : ℝ) (h1 : y ≤ (x - y)) (h2 : z ≤ y) : brun (x, y, z) = ((x - y), y, z) := by
  have m1 : max (x - y) (max y z) = (x - y) := by simp only [max_def]; split_ifs <;> linarith
  have m2 : min (x - y) (min y z) = z := by simp only [min_def]; split_ifs <;> linarith
  rw [brun, m1, m2]; refine Prod.ext rfl (Prod.ext ?_ rfl); dsimp only; ring

theorem o_wzy (x y z : ℝ) (h1 : z ≤ (x - y)) (h2 : y ≤ z) : brun (x, y, z) = ((x - y), z, y) := by
  have m1 : max (x - y) (max y z) = (x - y) := by simp only [max_def]; split_ifs <;> linarith
  have m2 : min (x - y) (min y z) = y := by simp only [min_def]; split_ifs <;> linarith
  rw [brun, m1, m2]; refine Prod.ext rfl (Prod.ext ?_ rfl); dsimp only; ring

theorem o_ywz (x y z : ℝ) (h1 : (x - y) ≤ y) (h2 : z ≤ (x - y)) : brun (x, y, z) = (y, (x - y), z) := by
  have m1 : max (x - y) (max y z) = y := by simp only [max_def]; split_ifs <;> linarith
  have m2 : min (x - y) (min y z) = z := by simp only [min_def]; split_ifs <;> linarith
  rw [brun, m1, m2]; refine Prod.ext rfl (Prod.ext ?_ rfl); dsimp only; ring

theorem o_yzw (x y z : ℝ) (h1 : z ≤ y) (h2 : (x - y) ≤ z) : brun (x, y, z) = (y, z, (x - y)) := by
  have m1 : max (x - y) (max y z) = y := by simp only [max_def]; split_ifs <;> linarith
  have m2 : min (x - y) (min y z) = (x - y) := by simp only [min_def]; split_ifs <;> linarith
  rw [brun, m1, m2]; refine Prod.ext rfl (Prod.ext ?_ rfl); dsimp only; ring

theorem o_zwy (x y z : ℝ) (h1 : (x - y) ≤ z) (h2 : y ≤ (x - y)) : brun (x, y, z) = (z, (x - y), y) := by
  have m1 : max (x - y) (max y z) = z := by simp only [max_def]; split_ifs <;> linarith
  have m2 : min (x - y) (min y z) = y := by simp only [min_def]; split_ifs <;> linarith
  rw [brun, m1, m2]; refine Prod.ext rfl (Prod.ext ?_ rfl); dsimp only; ring

theorem o_zyw (x y z : ℝ) (h1 : y ≤ z) (h2 : (x - y) ≤ y) : brun (x, y, z) = (z, y, (x - y)) := by
  have m1 : max (x - y) (max y z) = z := by simp only [max_def]; split_ifs <;> linarith
  have m2 : min (x - y) (min y z) = (x - y) := by simp only [min_def]; split_ifs <;> linarith
  rw [brun, m1, m2]; refine Prod.ext rfl (Prod.ext ?_ rfl); dsimp only; ring

theorem steps (a : ℝ) (h1 : (125992104 / 100000000 : ℝ) < a) (h2 : a < 125992105 / 100000000)
    (h3 : (125992104 / 100000000 : ℝ) ^ 2 < a ^ 2) (h4 : a ^ 2 < (125992105 / 100000000 : ℝ) ^ 2) :
    brun^[19] (a ^ 2, a, 1) = (((-16:ℝ) + (19:ℝ) * a + (-5:ℝ) * a ^ 2), ((19:ℝ) + (-5:ℝ) * a + (-8:ℝ) * a ^ 2), ((6:ℝ) + (-35:ℝ) * a + (24:ℝ) * a ^ 2)) := by
  have e0 : brun (a ^ 2, a, 1) = (((0:ℝ) + (1:ℝ) * a + (0:ℝ) * a ^ 2), ((1:ℝ) + (0:ℝ) * a + (0:ℝ) * a ^ 2), ((0:ℝ) + (-1:ℝ) * a + (1:ℝ) * a ^ 2)) := by
    refine (W208B.o_yzw _ _ _ (by linarith) (by linarith)).trans ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have e1 : brun (((0:ℝ) + (1:ℝ) * a + (0:ℝ) * a ^ 2), ((1:ℝ) + (0:ℝ) * a + (0:ℝ) * a ^ 2), ((0:ℝ) + (-1:ℝ) * a + (1:ℝ) * a ^ 2)) = (((1:ℝ) + (0:ℝ) * a + (0:ℝ) * a ^ 2), ((0:ℝ) + (-1:ℝ) * a + (1:ℝ) * a ^ 2), ((-1:ℝ) + (1:ℝ) * a + (0:ℝ) * a ^ 2)) := by
    refine (W208B.o_yzw _ _ _ (by linarith) (by linarith)).trans ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have e2 : brun (((1:ℝ) + (0:ℝ) * a + (0:ℝ) * a ^ 2), ((0:ℝ) + (-1:ℝ) * a + (1:ℝ) * a ^ 2), ((-1:ℝ) + (1:ℝ) * a + (0:ℝ) * a ^ 2)) = (((1:ℝ) + (1:ℝ) * a + (-1:ℝ) * a ^ 2), ((0:ℝ) + (-1:ℝ) * a + (1:ℝ) * a ^ 2), ((-1:ℝ) + (1:ℝ) * a + (0:ℝ) * a ^ 2)) := by
    refine (W208B.o_wyz _ _ _ (by linarith) (by linarith)).trans ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have e3 : brun (((1:ℝ) + (1:ℝ) * a + (-1:ℝ) * a ^ 2), ((0:ℝ) + (-1:ℝ) * a + (1:ℝ) * a ^ 2), ((-1:ℝ) + (1:ℝ) * a + (0:ℝ) * a ^ 2)) = (((1:ℝ) + (2:ℝ) * a + (-2:ℝ) * a ^ 2), ((0:ℝ) + (-1:ℝ) * a + (1:ℝ) * a ^ 2), ((-1:ℝ) + (1:ℝ) * a + (0:ℝ) * a ^ 2)) := by
    refine (W208B.o_wyz _ _ _ (by linarith) (by linarith)).trans ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have e4 : brun (((1:ℝ) + (2:ℝ) * a + (-2:ℝ) * a ^ 2), ((0:ℝ) + (-1:ℝ) * a + (1:ℝ) * a ^ 2), ((-1:ℝ) + (1:ℝ) * a + (0:ℝ) * a ^ 2)) = (((0:ℝ) + (-1:ℝ) * a + (1:ℝ) * a ^ 2), ((-1:ℝ) + (1:ℝ) * a + (0:ℝ) * a ^ 2), ((1:ℝ) + (3:ℝ) * a + (-3:ℝ) * a ^ 2)) := by
    refine (W208B.o_yzw _ _ _ (by linarith) (by linarith)).trans ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have e5 : brun (((0:ℝ) + (-1:ℝ) * a + (1:ℝ) * a ^ 2), ((-1:ℝ) + (1:ℝ) * a + (0:ℝ) * a ^ 2), ((1:ℝ) + (3:ℝ) * a + (-3:ℝ) * a ^ 2)) = (((-1:ℝ) + (1:ℝ) * a + (0:ℝ) * a ^ 2), ((1:ℝ) + (-2:ℝ) * a + (1:ℝ) * a ^ 2), ((1:ℝ) + (3:ℝ) * a + (-3:ℝ) * a ^ 2)) := by
    refine (W208B.o_ywz _ _ _ (by linarith) (by linarith)).trans ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have e6 : brun (((-1:ℝ) + (1:ℝ) * a + (0:ℝ) * a ^ 2), ((1:ℝ) + (-2:ℝ) * a + (1:ℝ) * a ^ 2), ((1:ℝ) + (3:ℝ) * a + (-3:ℝ) * a ^ 2)) = (((-2:ℝ) + (3:ℝ) * a + (-1:ℝ) * a ^ 2), ((1:ℝ) + (-2:ℝ) * a + (1:ℝ) * a ^ 2), ((1:ℝ) + (3:ℝ) * a + (-3:ℝ) * a ^ 2)) := by
    refine (W208B.o_wyz _ _ _ (by linarith) (by linarith)).trans ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have e7 : brun (((-2:ℝ) + (3:ℝ) * a + (-1:ℝ) * a ^ 2), ((1:ℝ) + (-2:ℝ) * a + (1:ℝ) * a ^ 2), ((1:ℝ) + (3:ℝ) * a + (-3:ℝ) * a ^ 2)) = (((-3:ℝ) + (5:ℝ) * a + (-2:ℝ) * a ^ 2), ((1:ℝ) + (-2:ℝ) * a + (1:ℝ) * a ^ 2), ((1:ℝ) + (3:ℝ) * a + (-3:ℝ) * a ^ 2)) := by
    refine (W208B.o_wyz _ _ _ (by linarith) (by linarith)).trans ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have e8 : brun (((-3:ℝ) + (5:ℝ) * a + (-2:ℝ) * a ^ 2), ((1:ℝ) + (-2:ℝ) * a + (1:ℝ) * a ^ 2), ((1:ℝ) + (3:ℝ) * a + (-3:ℝ) * a ^ 2)) = (((1:ℝ) + (-2:ℝ) * a + (1:ℝ) * a ^ 2), ((-4:ℝ) + (7:ℝ) * a + (-3:ℝ) * a ^ 2), ((1:ℝ) + (3:ℝ) * a + (-3:ℝ) * a ^ 2)) := by
    refine (W208B.o_ywz _ _ _ (by linarith) (by linarith)).trans ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have e9 : brun (((1:ℝ) + (-2:ℝ) * a + (1:ℝ) * a ^ 2), ((-4:ℝ) + (7:ℝ) * a + (-3:ℝ) * a ^ 2), ((1:ℝ) + (3:ℝ) * a + (-3:ℝ) * a ^ 2)) = (((-4:ℝ) + (7:ℝ) * a + (-3:ℝ) * a ^ 2), ((1:ℝ) + (3:ℝ) * a + (-3:ℝ) * a ^ 2), ((5:ℝ) + (-9:ℝ) * a + (4:ℝ) * a ^ 2)) := by
    refine (W208B.o_yzw _ _ _ (by linarith) (by linarith)).trans ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have e10 : brun (((-4:ℝ) + (7:ℝ) * a + (-3:ℝ) * a ^ 2), ((1:ℝ) + (3:ℝ) * a + (-3:ℝ) * a ^ 2), ((5:ℝ) + (-9:ℝ) * a + (4:ℝ) * a ^ 2)) = (((-5:ℝ) + (4:ℝ) * a + (0:ℝ) * a ^ 2), ((1:ℝ) + (3:ℝ) * a + (-3:ℝ) * a ^ 2), ((5:ℝ) + (-9:ℝ) * a + (4:ℝ) * a ^ 2)) := by
    refine (W208B.o_wyz _ _ _ (by linarith) (by linarith)).trans ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have e11 : brun (((-5:ℝ) + (4:ℝ) * a + (0:ℝ) * a ^ 2), ((1:ℝ) + (3:ℝ) * a + (-3:ℝ) * a ^ 2), ((5:ℝ) + (-9:ℝ) * a + (4:ℝ) * a ^ 2)) = (((-6:ℝ) + (1:ℝ) * a + (3:ℝ) * a ^ 2), ((1:ℝ) + (3:ℝ) * a + (-3:ℝ) * a ^ 2), ((5:ℝ) + (-9:ℝ) * a + (4:ℝ) * a ^ 2)) := by
    refine (W208B.o_wyz _ _ _ (by linarith) (by linarith)).trans ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have e12 : brun (((-6:ℝ) + (1:ℝ) * a + (3:ℝ) * a ^ 2), ((1:ℝ) + (3:ℝ) * a + (-3:ℝ) * a ^ 2), ((5:ℝ) + (-9:ℝ) * a + (4:ℝ) * a ^ 2)) = (((1:ℝ) + (3:ℝ) * a + (-3:ℝ) * a ^ 2), ((5:ℝ) + (-9:ℝ) * a + (4:ℝ) * a ^ 2), ((-7:ℝ) + (-2:ℝ) * a + (6:ℝ) * a ^ 2)) := by
    refine (W208B.o_yzw _ _ _ (by linarith) (by linarith)).trans ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have e13 : brun (((1:ℝ) + (3:ℝ) * a + (-3:ℝ) * a ^ 2), ((5:ℝ) + (-9:ℝ) * a + (4:ℝ) * a ^ 2), ((-7:ℝ) + (-2:ℝ) * a + (6:ℝ) * a ^ 2)) = (((5:ℝ) + (-9:ℝ) * a + (4:ℝ) * a ^ 2), ((-4:ℝ) + (12:ℝ) * a + (-7:ℝ) * a ^ 2), ((-7:ℝ) + (-2:ℝ) * a + (6:ℝ) * a ^ 2)) := by
    refine (W208B.o_ywz _ _ _ (by linarith) (by linarith)).trans ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have e14 : brun (((5:ℝ) + (-9:ℝ) * a + (4:ℝ) * a ^ 2), ((-4:ℝ) + (12:ℝ) * a + (-7:ℝ) * a ^ 2), ((-7:ℝ) + (-2:ℝ) * a + (6:ℝ) * a ^ 2)) = (((-4:ℝ) + (12:ℝ) * a + (-7:ℝ) * a ^ 2), ((-7:ℝ) + (-2:ℝ) * a + (6:ℝ) * a ^ 2), ((9:ℝ) + (-21:ℝ) * a + (11:ℝ) * a ^ 2)) := by
    refine (W208B.o_yzw _ _ _ (by linarith) (by linarith)).trans ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have e15 : brun (((-4:ℝ) + (12:ℝ) * a + (-7:ℝ) * a ^ 2), ((-7:ℝ) + (-2:ℝ) * a + (6:ℝ) * a ^ 2), ((9:ℝ) + (-21:ℝ) * a + (11:ℝ) * a ^ 2)) = (((-7:ℝ) + (-2:ℝ) * a + (6:ℝ) * a ^ 2), ((9:ℝ) + (-21:ℝ) * a + (11:ℝ) * a ^ 2), ((3:ℝ) + (14:ℝ) * a + (-13:ℝ) * a ^ 2)) := by
    refine (W208B.o_yzw _ _ _ (by linarith) (by linarith)).trans ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have e16 : brun (((-7:ℝ) + (-2:ℝ) * a + (6:ℝ) * a ^ 2), ((9:ℝ) + (-21:ℝ) * a + (11:ℝ) * a ^ 2), ((3:ℝ) + (14:ℝ) * a + (-13:ℝ) * a ^ 2)) = (((9:ℝ) + (-21:ℝ) * a + (11:ℝ) * a ^ 2), ((3:ℝ) + (14:ℝ) * a + (-13:ℝ) * a ^ 2), ((-16:ℝ) + (19:ℝ) * a + (-5:ℝ) * a ^ 2)) := by
    refine (W208B.o_yzw _ _ _ (by linarith) (by linarith)).trans ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have e17 : brun (((9:ℝ) + (-21:ℝ) * a + (11:ℝ) * a ^ 2), ((3:ℝ) + (14:ℝ) * a + (-13:ℝ) * a ^ 2), ((-16:ℝ) + (19:ℝ) * a + (-5:ℝ) * a ^ 2)) = (((3:ℝ) + (14:ℝ) * a + (-13:ℝ) * a ^ 2), ((-16:ℝ) + (19:ℝ) * a + (-5:ℝ) * a ^ 2), ((6:ℝ) + (-35:ℝ) * a + (24:ℝ) * a ^ 2)) := by
    refine (W208B.o_yzw _ _ _ (by linarith) (by linarith)).trans ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have e18 : brun (((3:ℝ) + (14:ℝ) * a + (-13:ℝ) * a ^ 2), ((-16:ℝ) + (19:ℝ) * a + (-5:ℝ) * a ^ 2), ((6:ℝ) + (-35:ℝ) * a + (24:ℝ) * a ^ 2)) = (((-16:ℝ) + (19:ℝ) * a + (-5:ℝ) * a ^ 2), ((19:ℝ) + (-5:ℝ) * a + (-8:ℝ) * a ^ 2), ((6:ℝ) + (-35:ℝ) * a + (24:ℝ) * a ^ 2)) := by
    refine (W208B.o_ywz _ _ _ (by linarith) (by linarith)).trans ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18]

end W208B

theorem OMA.solution : type_of% @OMA.S_mo_255832.main := by
  set a : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3) with ha
  have a0 : 0 ≤ a := by positivity
  have h3 : a ^ 3 = 2 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h4 : (4 : ℝ) ^ ((1 : ℝ) / 3) = a ^ 2 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show (4:ℝ) = 2 ^ (2:ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have b1 : (125992104 / 100000000 : ℝ) < a := by
    by_contra h; push Not at h
    have := pow_le_pow_left₀ a0 h 3; norm_num [h3] at this
  have b2 : a < 125992105 / 100000000 := by
    by_contra h; push Not at h
    have := pow_le_pow_left₀ (by norm_num) h 3; norm_num [h3] at this
  have b3 : (125992104 / 100000000 : ℝ) ^ 2 < a ^ 2 := pow_lt_pow_left₀ b1 (by norm_num) (by norm_num)
  have b4 : a ^ 2 < (125992105 / 100000000 : ℝ) ^ 2 := pow_lt_pow_left₀ b2 a0 (by norm_num)
  have hs := W208B.steps a b1 b2 b3 b4
  have e0 : OMA.S_mo_255832.brun (a ^ 2, a, 1) = (a, 1, a ^ 2 - a) := by
    refine (W208B.o_yzw _ _ _ (by linarith) (by linarith)).trans ?_
    refine Prod.ext rfl (Prod.ext rfl ?_); dsimp only
  refine ⟨19 - 5 * a - 8 * a ^ 2, by nlinarith, ?_⟩
  rw [h4, hs, e0]
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  refine ⟨by linear_combination (8 : ℝ) * h3, by ring, by linear_combination (8 * a - 3) * h3⟩
