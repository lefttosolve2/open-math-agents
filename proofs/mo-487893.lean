import OMAStatements.S_mo_487893
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487893.main := by
  intro x hx a δ s m
  have r0 : Fin.rev (0 : Fin 3) = 2 := by decide
  have r1 : Fin.rev (1 : Fin 3) = 1 := by decide
  have r2 : Fin.rev (2 : Fin 3) = 0 := by decide
  have ha : ∀ γ : Fin 3 → ℕ, a γ =
      x 0 ^ γ 2 * x 1 ^ γ 1 * x 2 ^ γ 0 - x 0 ^ γ 2 * x 1 ^ γ 0 * x 2 ^ γ 1 -
      x 0 ^ γ 1 * x 1 ^ γ 2 * x 2 ^ γ 0 + x 0 ^ γ 1 * x 1 ^ γ 0 * x 2 ^ γ 2 +
      x 0 ^ γ 0 * x 1 ^ γ 2 * x 2 ^ γ 1 - x 0 ^ γ 0 * x 1 ^ γ 1 * x 2 ^ γ 2 := by
    intro γ
    show (Matrix.of fun i j : Fin 3 => x i ^ γ (Fin.rev j)).det = _
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, r0, r1, r2]
    try ring
  have hδ0 : δ 0 = 2 := rfl
  have hδ1 : δ 1 = 1 := rfl
  have hδ2 : δ 2 = 0 := rfl
  have hδ : a δ = (x 1 - x 0) * (x 2 - x 0) * (x 2 - x 1) := by
    rw [ha, hδ0, hδ1, hδ2]; ring
  have h01 : x 0 ≠ x 1 := fun h => absurd (hx h) (by decide)
  have h02 : x 0 ≠ x 2 := fun h => absurd (hx h) (by decide)
  have h12 : x 1 ≠ x 2 := fun h => absurd (hx h) (by decide)
  have hD : a δ ≠ 0 := by
    rw [hδ]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h01.symm) (sub_ne_zero.mpr h02.symm))
      (sub_ne_zero.mpr h12.symm)
  have hadd : ∀ u v w : ℕ, (![u, v, w] + δ) 0 = u + 2 ∧ (![u, v, w] + δ) 1 = v + 1 ∧
      (![u, v, w] + δ) 2 = w + 0 := fun u v w => ⟨rfl, rfl, rfl⟩
  have n120 : a (![1, 2, 0] + δ) = 0 := by
    rw [ha, (hadd 1 2 0).1, (hadd 1 2 0).2.1, (hadd 1 2 0).2.2]; ring
  have n201 : a (![2, 0, 1] + δ) = 0 := by
    rw [ha, (hadd 2 0 1).1, (hadd 2 0 1).2.1, (hadd 2 0 1).2.2]; ring
  have n012 : a (![0, 1, 2] + δ) = 0 := by
    rw [ha, (hadd 0 1 2).1, (hadd 0 1 2).2.1, (hadd 0 1 2).2.2]; ring
  have n102 : a (![1, 0, 2] + δ) = -a (![1, 1, 1] + δ) := by
    rw [ha, ha, (hadd 1 0 2).1, (hadd 1 0 2).2.1, (hadd 1 0 2).2.2, (hadd 1 1 1).1, (hadd 1 1 1).2.1,
      (hadd 1 1 1).2.2]; ring
  have n021 : a (![0, 2, 1] + δ) = -a (![1, 1, 1] + δ) := by
    rw [ha, ha, (hadd 0 2 1).1, (hadd 0 2 1).2.1, (hadd 0 2 1).2.2, (hadd 1 1 1).1, (hadd 1 1 1).2.1,
      (hadd 1 1 1).2.2]; ring
  have nm : m * a δ = a (![2, 1, 0] + δ) - 2 * a (![1, 1, 1] + δ) := by
    rw [ha, ha, ha, (hadd 2 1 0).1, (hadd 2 1 0).2.1, (hadd 2 1 0).2.2, (hadd 1 1 1).1, (hadd 1 1 1).2.1,
      (hadd 1 1 1).2.2, hδ0, hδ1, hδ2]
    simp only [m]
    ring
  have e120 : s ![1, 2, 0] = 0 := by simp only [s]; rw [n120, zero_div]
  have e201 : s ![2, 0, 1] = 0 := by simp only [s]; rw [n201, zero_div]
  have e012 : s ![0, 1, 2] = 0 := by simp only [s]; rw [n012, zero_div]
  have e102 : s ![1, 0, 2] = -s ![1, 1, 1] := by simp only [s]; rw [n102, neg_div]
  have e021 : s ![0, 2, 1] = -s ![1, 1, 1] := by simp only [s]; rw [n021, neg_div]
  have em : m = s ![2, 1, 0] - 2 * s ![1, 1, 1] := by
    simp only [s]
    rw [mul_div_assoc', div_sub_div_same, eq_div_iff hD]
    exact nm
  refine ⟨e120, e201, e012, e102, e021, ?_, em⟩
  rw [e120, e201, e012, e102, e021, em]
  ring
