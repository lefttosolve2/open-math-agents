import OMAStatements.S_arxiv_2302_03344
import Mathlib

open OMA.S_arxiv_2302_03344

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_03344.main := by
  intro a b ha hb uL vL uR vR hu hv hratio horigin
  have hform : ∀ z, coefficient uL vL uR vR z =
      -!![0, vR z * (uL z - uR z); uR z * (vL z - vR z), 0] := by
    intro z
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coefficient, density, exchange, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hcross : ∀ z ∈ Set.Icc a b, vR z * uL z = uR z * vL z := by
    intro z hz
    have h1 := hu z hz
    have h2 := hv z hz
    have := hratio z hz
    rw [div_eq_div_iff h1.ne' h2.ne'] at this
    linarith
  refine ⟨fun z hz => ⟨hform z, ?_⟩, ?_⟩
  · rw [hform z]
    have := hcross z hz
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply] <;> linarith
  · have h0 : (0 : ℝ) ∈ Set.Icc a b := ⟨ha.le, hb.le⟩
    have hu0 := hu 0 h0
    have hv0 := hv 0 h0
    have e1 : uR 0 = uL 0 := by
      rw [div_eq_one_iff_eq hu0.ne'] at horigin
      exact horigin
    have e2 : vR 0 = vL 0 := by
      have := hratio 0 h0
      rw [horigin] at this
      have h' := this.symm
      rw [div_eq_one_iff_eq hv0.ne'] at h'
      exact h'
    rw [hform 0, e1, e2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
