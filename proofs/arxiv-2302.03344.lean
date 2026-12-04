import OMAStatements.S_arxiv_2302_03344
import Mathlib

/-!
A direct two by two computation gives the stated formula for the coefficient matrix. It is
symmetric because the ratio hypothesis says `uR vL = vR uL`, so the two off-diagonal entries
agree. At `0` the two ratios are `1`, so `uR 0 = uL 0` and `vR 0 = vL 0` and the matrix vanishes.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_03344.main := by
  intro a b ha hb uL vL uR vR hu hv hratio horigin
  have L : ∀ p q r s : ℝ,
      (!![p, 0; 0, q] - !![r, 0; 0, s]) * !![0, -1; -1, 0] * !![r, 0; 0, s]
        = -!![0, s * (p - r); r * (q - s), 0] := by
    intro p q r s
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · show ((p - r) * 0 + (0 - 0) * -1) * r + ((p - r) * -1 + (0 - 0) * 0) * 0 = -0
      ring
    · show ((p - r) * 0 + (0 - 0) * -1) * 0 + ((p - r) * -1 + (0 - 0) * 0) * s
        = -(s * (p - r))
      ring
    · show ((0 - 0) * 0 + (q - s) * -1) * r + ((0 - 0) * -1 + (q - s) * 0) * 0
        = -(r * (q - s))
      ring
    · show ((0 - 0) * 0 + (q - s) * -1) * 0 + ((0 - 0) * -1 + (q - s) * 0) * s = -0
      ring
  have S : ∀ t : ℝ, (-!![0, t; t, 0] : Matrix (Fin 2) (Fin 2) ℝ).IsSymm := by
    intro t
    show (-!![0, t; t, 0] : Matrix (Fin 2) (Fin 2) ℝ).transpose = -!![0, t; t, 0]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have Z : (-!![(0 : ℝ), 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> exact neg_zero
  have hc : ∀ z, OMA.S_arxiv_2302_03344.coefficient uL vL uR vR z
      = -!![0, vR z * (uL z - uR z); uR z * (vL z - vR z), 0] :=
    fun z => L (uL z) (vL z) (uR z) (vR z)
  have hkey : ∀ z ∈ Set.Icc a b, vR z * (uL z - uR z) = uR z * (vL z - vR z) := by
    intro z hz
    have h := hratio z hz
    rw [div_eq_div_iff (hu z hz).ne' (hv z hz).ne'] at h
    linear_combination (-1 : ℝ) * h
  have h0 : (0 : ℝ) ∈ Set.Icc a b := ⟨ha.le, hb.le⟩
  refine ⟨fun z hz => ⟨hc z, ?_⟩, ?_⟩
  · rw [hc z, hkey z hz]
    exact S _
  · have h1 : uR 0 = uL 0 := (div_eq_one_iff_eq (hu 0 h0).ne').mp horigin
    have h2 : vR 0 = vL 0 := by
      have h := hratio 0 h0
      rw [horigin] at h
      exact (div_eq_one_iff_eq (hv 0 h0).ne').mp h.symm
    rw [hc 0, h1, h2, sub_self, sub_self, mul_zero, mul_zero]
    exact Z
