import OMAStatements.S_mo_221751
import Mathlib

namespace OMA.Aux221751

theorem inv_eq (a b : ℝ) (hD : a + b + a * b ≠ 0) :
    (OMA.S_mo_221751.S + OMA.S_mo_221751.perturbation a b)⁻¹
      = (a + b + a * b)⁻¹ • (!![1 + b, -1; -1, 1 + a] : Matrix (Fin 2) (Fin 2) ℝ) := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OMA.S_mo_221751.S, OMA.S_mo_221751.perturbation, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
    field_simp <;> ring

theorem res_eq (a b : ℝ) (hD : a + b + a * b ≠ 0) :
    OMA.S_mo_221751.residual a b
      = (!![1 - b / (a + b + a * b), -(a / (a + b + a * b));
           -(b / (a + b + a * b)), 1 - a / (a + b + a * b)] : Matrix (Fin 2) (Fin 2) ℝ) := by
  unfold OMA.S_mo_221751.residual
  rw [inv_eq a b hD]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OMA.S_mo_221751.S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
    field_simp <;> ring

theorem norm_eq (a b : ℝ) (hD : a + b + a * b ≠ 0) :
    OMA.S_mo_221751.entryNorm (OMA.S_mo_221751.residual a b)
      = max (max |1 - b / (a + b + a * b)| |(-(a / (a + b + a * b)))|)
          (max |(-(b / (a + b + a * b)))| |1 - a / (a + b + a * b)|) := by
  rw [res_eq a b hD]
  rfl

theorem claim1 (a b : ℝ) (hf : OMA.S_mo_221751.feasible a b) :
    1 / 2 < OMA.S_mo_221751.entryNorm (OMA.S_mo_221751.residual a b) := by
  obtain ⟨ha, hb, hpd⟩ := hf
  have hdet := hpd.det_pos
  rw [Matrix.det_fin_two] at hdet
  simp [OMA.S_mo_221751.S, OMA.S_mo_221751.perturbation] at hdet
  have hD : 0 < a + b + a * b := by nlinarith [hdet]
  by_contra hle
  rw [not_lt, norm_eq a b hD.ne'] at hle
  simp only [max_le_iff] at hle
  obtain ⟨⟨h00, h01⟩, h10, h11⟩ := hle
  rw [abs_le] at h00 h01 h10 h11
  have hq : b / (a + b + a * b) = 1 / 2 := by linarith [h00.2, h10.1]
  have hp : a / (a + b + a * b) = 1 / 2 := by linarith [h11.2, h01.1]
  have hb' : b = 1 / 2 * (a + b + a * b) := (div_eq_iff hD.ne').mp hq
  have ha' : a = 1 / 2 * (a + b + a * b) := (div_eq_iff hD.ne').mp hp
  have hab : a * b = 0 := by linarith
  rcases mul_eq_zero.mp hab with h | h
  · exact ha h
  · exact hb h

theorem claim2 (ε : ℝ) (hε : 0 < ε) :
    ∃ a b, OMA.S_mo_221751.feasible a b ∧ OMA.S_mo_221751.entryNorm (OMA.S_mo_221751.residual a b) < 1 / 2 + ε := by
  have hD : (0 : ℝ) < ε + ε + ε * ε := by positivity
  refine ⟨ε, ε, ⟨hε.ne', hε.ne', ?_⟩, ?_⟩
  · have hS : (OMA.S_mo_221751.S).PosSemidef := by
      have h := Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin 2 => (1 : ℝ))
      have e : Matrix.vecMulVec (fun _ : Fin 2 => (1 : ℝ)) (star fun _ : Fin 2 => (1 : ℝ))
          = OMA.S_mo_221751.S := by
        ext i j
        simp [Matrix.vecMulVec, OMA.S_mo_221751.S]
      rw [e] at h
      exact h
    have hP : (OMA.S_mo_221751.perturbation ε ε).PosDef := by
      unfold OMA.S_mo_221751.perturbation
      rw [Matrix.posDef_diagonal_iff]
      intro i
      fin_cases i <;> simpa using hε
    exact Matrix.PosDef.posSemidef_add hS hP
  · have hq0 : 0 < ε / (ε + ε + ε * ε) := div_pos hε hD
    have hq1 : 1 / 2 - ε < ε / (ε + ε + ε * ε) := by
      rw [lt_div_iff₀ hD]
      nlinarith [mul_pos hε hε, mul_pos (mul_pos hε hε) hε]
    have hq2 : ε / (ε + ε + ε * ε) < 1 / 2 + ε := by
      rw [div_lt_iff₀ hD]
      nlinarith [mul_pos hε hε, mul_pos (mul_pos hε hε) hε]
    rw [norm_eq ε ε hD.ne']
    simp only [max_lt_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith

end OMA.Aux221751

theorem OMA.solution : type_of% @OMA.S_mo_221751.main :=
  ⟨fun a b hf => OMA.Aux221751.claim1 a b hf, fun ε hε => OMA.Aux221751.claim2 ε hε⟩
