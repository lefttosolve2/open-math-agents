import OMAStatements.S_mo_198048
import Mathlib

open MeasureTheory Metric
open scoped Pointwise

namespace OMA.S_mo_198048

/-- Area of a closed disc of radius `s` in the Euclidean plane. -/
lemma vol_cb (s : ℝ) (hs : 0 ≤ s) :
    vol (closedBall (0 : EuclideanSpace ℝ (Fin 2)) s) = Real.pi * s ^ 2 := by
  unfold vol
  rw [EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hs, ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

/-- A closed disc of positive radius is a convex body. -/
lemma cb_body (s : ℝ) (hs : 0 < s) :
    IsConvexBody (closedBall (0 : EuclideanSpace ℝ (Fin 2)) s) := by
  refine ⟨isCompact_closedBall _ _, convex_closedBall _ _, ?_⟩
  rw [interior_closedBall _ hs.ne']
  exact ⟨0, mem_ball_self hs⟩

/-- The Steiner polynomial of the disc of radius `s` is `π (t + s)^2`. -/
lemma steiner_cb (s : ℝ) (hs : 0 ≤ s) :
    IsSteinerPolynomial (closedBall (0 : EuclideanSpace ℝ (Fin 2)) s)
      (Polynomial.C Real.pi * (Polynomial.X + Polynomial.C s) ^ 2) := by
  intro t ht
  rw [smul_unitClosedBall_of_nonneg ht, closedBall_add_closedBall hs ht, add_zero,
    vol_cb _ (add_nonneg hs ht)]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X]
  ring

/-- A Steiner polynomial is unique: two polynomials agreeing on `[0, ∞)` are equal. -/
lemma steiner_unique {K : Set (EuclideanSpace ℝ (Fin 2))} {p q : Polynomial ℝ}
    (hp : IsSteinerPolynomial K p) (hq : IsSteinerPolynomial K q) : p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ici_infinite (0 : ℝ)).mono
  intro t ht
  simp only [Set.mem_setOf_eq]
  rw [← hp t ht, ← hq t ht]

/-- `W_1` of the disc of radius `s` in the plane is `π s`. -/
lemma W_cb (s : ℝ) (hs : 0 ≤ s) :
    W 1 (closedBall (0 : EuclideanSpace ℝ (Fin 2)) s) = Real.pi * s := by
  have h : ∃ p : Polynomial ℝ,
      IsSteinerPolynomial (closedBall (0 : EuclideanSpace ℝ (Fin 2)) s) p :=
    ⟨_, steiner_cb s hs⟩
  unfold W
  rw [dif_pos h, steiner_unique (Classical.choose_spec h) (steiner_cb s hs)]
  have e : (Polynomial.C Real.pi * (Polynomial.X + Polynomial.C s) ^ 2 : Polynomial ℝ) =
      Polynomial.C Real.pi * Polynomial.X ^ 2 + Polynomial.C (2 * Real.pi * s) * Polynomial.X
        + Polynomial.C (Real.pi * s ^ 2) := by
    simp only [map_mul, map_pow, map_ofNat]
    ring
  rw [e]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num
  ring

end OMA.S_mo_198048

open OMA.S_mo_198048 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_198048.main) := by
  intro hmain
  obtain ⟨f, hf, hfb⟩ := hmain 2 1 (by norm_num)
  have hf1 : 0 < f 1 := hf 1 one_pos
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / f 1 := ⟨_, rfl⟩
  have hrpos : 0 < r := by rw [hr]; positivity
  have hfr : f 1 * r = 1 := by rw [hr]; field_simp
  have hpi : 0 < 1 / Real.pi := by positivity
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Real.sqrt (r ^ 2 + 1 / Real.pi) := ⟨_, rfl⟩
  have hRsq : R ^ 2 = r ^ 2 + 1 / Real.pi := by
    rw [hR]; exact Real.sq_sqrt (by positivity)
  have hrR : r < R := by
    rw [hR]; exact Real.lt_sqrt_of_sq_lt (by linarith)
  have hRpos : 0 < R := hrpos.trans hrR
  have hpiR : Real.pi * (R ^ 2 - r ^ 2) = 1 := by
    rw [hRsq]; field_simp; ring
  have hvol : vol (closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)
      - vol (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) = 1 := by
    rw [vol_cb _ hRpos.le, vol_cb _ hrpos.le]; linarith
  have h := hfb (closedBall 0 r) (closedBall 0 R) (cb_body r hrpos) (cb_body R hRpos)
    (closedBall_subset_closedBall hrR.le) (by linarith)
  rw [hvol, W_cb _ hRpos.le, W_cb _ hrpos.le] at h
  have h3 : f 1 * (R + r) ≤ (Real.pi * R - Real.pi * r) * (R + r) :=
    mul_le_mul_of_nonneg_right h (by positivity)
  have h4 : (Real.pi * R - Real.pi * r) * (R + r) = 1 := by
    rw [← hpiR]; ring
  nlinarith [mul_pos hf1 hRpos]
