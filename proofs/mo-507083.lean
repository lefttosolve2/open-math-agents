import OMAStatements.S_mo_507083
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_507083.main := by
  intro x y t L
  let F : MvPolynomial (Fin 3) ℝ := (∏ j, (L j + t)) + (∏ j, (L j - t))
  have hEval (z : Fin 3 → ℝ) :
      eval z F = (∏ j, eval z (L j + t)) + (∏ j, eval z (L j - t)) := by
    simp [F]
  have hPlane (u v : ℝ) :
      eval ![u, v, 0] F = 2 * ∏ j, eval ![u, v, 0] (L j) := by
    rw [hEval]
    simp [t, two_mul]
  refine ⟨F, hPlane, ?_, ?_⟩
  · intro z i
    rw [hEval]
    constructor
    · intro hi
      have hp : (∏ j, eval z (L j + t)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hi
      rw [hp, zero_add]
    · intro hi
      have hp : (∏ j, eval z (L j - t)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hi
      rw [hp, add_zero]
  · rintro ⟨c, a, b, d, hF⟩
    have hFactor (u v w : ℝ) :
        eval ![u, v, w] F = c * ∏ i, (a i * u + b i * v + d i * w) := by
      simp [hF, x, y, t]
    have hLine (u w : ℝ) :
        eval ![u, 0, w] F = 2 * w ^ 2 * (w ^ 2 + 16 * u ^ 2) := by
      rw [hEval]
      simp [Fin.prod_univ_four, L, x, y, t]
      ring
    have ha (i : Fin 4) : a i = 0 := by
      have hp : (∏ j, (a j * d i + b j * 0 + d j * (-a i))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by ring)
      have hz : 2 * (-a i) ^ 2 * ((-a i) ^ 2 + 16 * (d i) ^ 2) = 0 := by
        rw [← hLine, hFactor, hp, mul_zero]
      by_contra hn
      have hs : 0 < (-a i) ^ 2 := sq_pos_of_ne_zero (neg_ne_zero.mpr hn)
      have hpos : 0 < 2 * (-a i) ^ 2 * ((-a i) ^ 2 + 16 * (d i) ^ 2) := by
        positivity
      rw [hz] at hpos
      exact (lt_irrefl 0) hpos
    have hSame : eval ![2, 1, 0] F = eval ![0, 1, 0] F := by
      rw [hFactor, hFactor]
      simp [ha]
    rw [hPlane, hPlane] at hSame
    simp [Fin.prod_univ_four, L, x, y] at hSame; norm_num at hSame
