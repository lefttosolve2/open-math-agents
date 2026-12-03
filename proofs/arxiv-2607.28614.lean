import OMAStatements.S_arxiv_2607_28614
import Mathlib

namespace OMA.S_arxiv_2607_28614

private theorem main_proof : ∀ (p l t s : ℝ), p ∈ Set.Icc 0 1 → l ∈ Set.Icc 0 1 →
    1 ≤ t → 1 ≤ s → ∀ x : Fin 2 → ℝ,
    Matrix.mulVec (driftMatrix p t s) x + driftOffset l t s = 0 ↔
      x = ![(2 * l - 1) * t * s / (t + s - (2 * p - 1) * t),
            (2 * l - 1) * s ^ 2 / (t + s - (2 * p - 1) * t)] := by
  intro p l t s hp _ ht hs x
  have hts : t + s ≠ 0 := by linarith
  have hden : t + s - (2 * p - 1) * t ≠ 0 := by
    have : 0 < t + s - (2 * p - 1) * t := by nlinarith [hp.1, hp.2]
    exact this.ne'
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      driftMatrix, driftOffset, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, add_zero] at h0 h1
    have hx0 : x 0 = (2 * l - 1) * t * s / (t + s - (2 * p - 1) * t) := by
      have h0' : ((2 * p - 1) * t - (t + s)) * x 0 + (2 * l - 1) * t * s = 0 := by
        have := congrArg (fun z => z * (t + s)) h0
        field_simp [hts] at this ⊢
        linarith
      rw [eq_div_iff hden]
      linarith
    have hx1 : x 1 = (2 * l - 1) * s ^ 2 / (t + s - (2 * p - 1) * t) := by
      rw [hx0] at h1
      rw [eq_div_iff hden]
      have h1' : (2 * p - 1) * s * ((2 * l - 1) * t * s) + (2 * l - 1) * s ^ 2 * (t + s - (2 * p - 1) * t) =
          x 1 * ((t + s) * (t + s - (2 * p - 1) * t)) := by
        have := congrArg (fun z => z * ((t + s) * (t + s - (2 * p - 1) * t))) h1
        field_simp [hts, hden] at this ⊢
        linarith
      have hfac : (t + s) * (x 1 * (t + s - (2 * p - 1) * t) - (2 * l - 1) * s ^ 2) = 0 := by
        linarith
      have := (mul_eq_zero.1 hfac).resolve_left hts
      linarith
    ext i
    fin_cases i
    · simpa using hx0
    · simpa using hx1
  · rintro rfl
    ext i
    match i with
    | 0 =>
      simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        driftMatrix, driftOffset, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, zero_mul, add_zero]
      field_simp [hts, hden]
      ring
    | 1 =>
      simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        driftMatrix, driftOffset, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one]
      field_simp [hts, hden]
      ring

end OMA.S_arxiv_2607_28614

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_28614.main := OMA.S_arxiv_2607_28614.main_proof
