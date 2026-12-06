import OMAStatements.S_mo_421717
import Mathlib

/-!
# Binary monic quadratic polynomials over ℚ (MathOverflow 421717)

Shows `X^2 + C a * X + C b` with `a, b ∈ {0, 1}` is irreducible over `ℚ` if and only if
`b = 1`: for `b = 0` it factors as `X * (X + C a)`, while for `b = 1` any nontrivial degree-2
factorization would produce a rational root of `r^2 + 1 = 0` or `r^2 + r + 1 = 0`, contradicting
positivity.
-/

open Polynomial

private lemma irreducible_quad_of_no_root {p : ℚ[X]} (hp : p.natDegree = 2)
    (hroot : ∀ r : ℚ, p.eval r ≠ 0) : Irreducible p := by
  have hp0 : p ≠ 0 := by intro h; rw [h, natDegree_zero] at hp; omega
  refine ⟨fun h => by have := natDegree_eq_zero_of_isUnit h; omega, ?_⟩
  intro f g hfg
  have hf0 : f ≠ 0 := fun h => by simp [h] at hfg; exact hp0 hfg
  have hg0 : g ≠ 0 := fun h => by simp [h] at hfg; exact hp0 hfg
  have hdeg : f.natDegree + g.natDegree = 2 := by
    rw [← natDegree_mul hf0 hg0, ← hfg, hp]
  rcases Nat.eq_zero_or_pos f.natDegree with hf_deg | hf_pos
  · left
    exact isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hf0, hf_deg]; rfl)
  · rcases Nat.eq_zero_or_pos g.natDegree with hg_deg | hg_pos
    · right
      exact isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hg0, hg_deg]; rfl)
    · exfalso
      have hf1 : f.natDegree = 1 := by omega
      let r : ℚ := -f.coeff 0 / f.coeff 1
      have hc1 : f.coeff 1 ≠ 0 := by
        rw [← hf1]
        exact leadingCoeff_ne_zero.mpr hf0
      have hfr : f.eval r = 0 := by
        rw [eval_eq_sum_range' (by omega : f.natDegree < 2), Finset.sum_range_succ,
          Finset.sum_range_one]
        simp only [pow_zero, mul_one, pow_one, r]
        field_simp [hc1]
        ring
      have hpr : p.eval r = 0 := by rw [hfg, eval_mul, hfr, zero_mul]
      exact hroot r hpr

theorem OMA.solution : type_of% @OMA.S_mo_421717.main := by
  intro a b ha hb
  constructor
  · intro hirr
    rcases hb with rfl | rfl
    · exfalso
      have hfac : (X ^ 2 + C a * X + C 0 : ℚ[X]) = X * (X + C a) := by
        simp only [map_zero, add_zero]
        ring
      rcases hirr.isUnit_or_isUnit hfac with hu | hu
      · have := natDegree_eq_zero_of_isUnit hu
        simp at this
      · have := natDegree_eq_zero_of_isUnit hu
        simp at this
    · rfl
  · rintro rfl
    rcases ha with rfl | rfl
    · refine irreducible_quad_of_no_root (by compute_degree!) fun r => ?_
      simp
      nlinarith [sq_nonneg r]
    · refine irreducible_quad_of_no_root (by compute_degree!) fun r => ?_
      simp
      nlinarith [sq_nonneg (2 * r + 1)]
