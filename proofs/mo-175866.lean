import OMAStatements.S_mo_175866
import Mathlib

open Matrix OMA.S_mo_175866
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_175866.main := by
  classical
  intro d n P
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨l, hl⟩
    change ∀ i j, (P i ⬝ᵥ P j) = l i * l j at hl
    by_cases hz : l = 0
    · subst l
      refine ⟨0, 0, fun i k => ?_⟩
      have hi : P i = 0 := dotProduct_self_eq_zero.mp (by simpa [covariance] using hl i i)
      simpa using congrFun hi k
    · obtain ⟨j, hj⟩ : ∃ j, l j ≠ 0 := by
        by_contra! hn
        exact hz (funext hn)
      refine ⟨fun i => l i / l j, P j, fun i k => ?_⟩
      let v : Fin n → ℝ := P i - (l i / l j) • P j
      have hv : v = 0 := by
        apply dotProduct_self_eq_zero.mp
        dsimp [v]
        simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, hl]
        field_simp [hj]
        ring
      exact sub_eq_zero.mp (congrFun hv k)
  · rintro ⟨a, u, h⟩
    have hp (i : Fin d) : P i = a i • u := funext (h i)
    have hu : 0 ≤ u ⬝ᵥ u :=
      Finset.sum_nonneg fun k _ => mul_self_nonneg (u k)
    refine ⟨fun i => a i * Real.sqrt (u ⬝ᵥ u), fun i j => ?_⟩
    rw [covariance, hp i, hp j, smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul]
    linear_combination -(a i * a j) * Real.mul_self_sqrt hu
  · rintro j hj ⟨l, hl⟩ i k
    rw [hl] at hj
    rw [hl, hl, hl, hl]
    have hj' : Real.sqrt (l j * l j) ^ 2 = l j * l j := Real.sq_sqrt hj.le
    have hd : l j ≠ 0 := by
      intro h
      simp [h] at hj
    rw [div_mul_div_comm, ← pow_two, hj']
    field_simp [hd]
