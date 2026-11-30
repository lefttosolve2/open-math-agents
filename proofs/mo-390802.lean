import OMAStatements.S_mo_390802
import Mathlib

namespace OMA.P_mo_390802

open OMA.S_mo_390802

private def x0 : Fin 3 → ℝ := ![1, 0, 0]

private def A0 (s : ℝ) : Mat 3 3 :=
  ![![2, 1, s], ![1, 2, 1], ![s, 1, 2]]

private noncomputable def V0 (s : ℝ) : Mat 3 2 :=
  ![![1, 0], ![0, 1 / Real.sqrt (1 + s ^ 2)], ![0, s / Real.sqrt (1 + s ^ 2)]]

private lemma one_add_sq_pos (s : ℝ) : 0 < 1 + s ^ 2 := by positivity

private lemma A0_posDef {s : ℝ} (hs : |s| < 1 / 2) : (A0 s).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext a b
    rw [Matrix.conjTranspose_apply]
    fin_cases a <;> fin_cases b <;> simp [A0]
  · intro z hz
    have hne : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 > 0 := by
      by_contra h
      push Not at h
      have h0 : z 0 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)]
      have h1 : z 1 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)]
      have h2 : z 2 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)]
      apply hz
      ext i
      fin_cases i <;> assumption
    have hquad : star z ⬝ᵥ (A0 s).mulVec z =
        2 * z 0 ^ 2 + 2 * z 1 ^ 2 + 2 * z 2 ^ 2 +
        2 * z 0 * z 1 + 2 * z 1 * z 2 + 2 * s * z 0 * z 2 := by
      simp [dotProduct, Matrix.mulVec, A0, Fin.sum_univ_three]
      ring
    rw [hquad]
    have hs1 : -1 / 2 < s := by linarith [(abs_lt.mp hs).1]
    have hs2 : s < 1 / 2 := (abs_lt.mp hs).2
    have hcross : 2 * s * z 0 * z 2 ≥ -(z 0 ^ 2 + z 2 ^ 2) / 2 := by
      nlinarith [sq_nonneg (z 0 - z 2), sq_nonneg (z 0 + z 2)]
    nlinarith [sq_nonneg (z 0 + z 1), sq_nonneg (z 1 + z 2)]

private lemma V0_lanczos (s : ℝ) : lanczosBasis (A0 s) x0 (V0 s) := by
  have hpos : 0 < 1 + s ^ 2 := one_add_sq_pos s
  have hsq : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt hpos.le
  have hrt_ne : Real.sqrt (1 + s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [x0, Fin.sum_univ_three]
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [V0]
    field_simp [hrt_ne]
    linarith [hsq]
  · intro j hj a
    have hj0 : j = 0 := Fin.ext hj
    subst hj0
    fin_cases a <;> simp [V0, x0]
  · intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    refine ⟨fun _ => 2, Real.sqrt (1 + s ^ 2), Real.sqrt_pos.mpr hpos, ?_⟩
    intro a
    rw [show (Finset.Iic (0 : Fin 2)) = {0} by decide, Finset.sum_singleton]
    fin_cases a <;> simp [Matrix.mulVec, dotProduct, A0, V0, Fin.sum_univ_three]
    · field_simp [hrt_ne]
    · field_simp [hrt_ne]

private lemma A0_diff (a b : Fin 3) : DifferentiableAt ℝ (fun s => A0 s a b) 0 := by
  fin_cases a <;> fin_cases b <;> simp [A0]

private lemma V0_diff (a : Fin 3) (j : Fin 2) : DifferentiableAt ℝ (fun s => V0 s a j) 0 := by
  have hden : DifferentiableAt ℝ (fun s : ℝ => Real.sqrt (1 + s ^ 2)) 0 := by
    have h1 : DifferentiableAt ℝ (fun s : ℝ => 1 + s ^ 2) 0 := by fun_prop
    exact h1.sqrt (by norm_num)
  have hne : Real.sqrt (1 + (0 : ℝ) ^ 2) ≠ 0 := by norm_num
  fin_cases a <;> fin_cases j <;> simp [V0]
  · exact hden.inv hne
  · exact differentiableAt_id.div hden hne

private lemma quad_entry (s : ℝ) :
    ((V0 s).transpose * A0 s * V0 s) 1 1 = 2 + 2 * s / (1 + s ^ 2) := by
  have hpos : 0 < 1 + s ^ 2 := one_add_sq_pos s
  have hsq : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt hpos.le
  have hrt_ne : Real.sqrt (1 + s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Fin.isValue]
  simp only [V0, A0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp [hrt_ne]
  rw [hsq]
  ring

end OMA.P_mo_390802

open OMA.S_mo_390802 OMA.P_mo_390802 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390802.main) := by
  intro hmain
  have hnhds : ∀ᶠ s in nhds (0 : ℝ), (A0 s).PosDef ∧ lanczosBasis (A0 s) x0 (V0 s) := by
    have hopen : Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ∈ nhds (0 : ℝ) :=
      Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hopen] with s hs
    exact ⟨A0_posDef (abs_lt.mpr hs), V0_lanczos s⟩
  have heq := hmain 3 2 x0 A0 V0 0 hnhds A0_diff V0_diff 1 1
  have hlhs : deriv (fun s => ((V0 s).transpose * A0 s * V0 s) 1 1) 0 = 2 := by
    have hfun : (fun s => ((V0 s).transpose * A0 s * V0 s) 1 1) =
        fun s => 2 + 2 * s / (1 + s ^ 2) := funext quad_entry
    rw [hfun]
    have hd : HasDerivAt (fun s : ℝ => 2 + 2 * s / (1 + s ^ 2)) 2 0 := by
      have hnum : HasDerivAt (fun s : ℝ => 2 * s) 2 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
      have hden : HasDerivAt (fun s : ℝ => 1 + s ^ 2) 0 0 := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_add 1)
      have hdiv := hnum.div hden (by norm_num)
      simpa using hdiv.const_add 2
    exact hd.deriv
  have hrhs : ((V0 0).transpose *
      Matrix.of (fun a b => deriv (fun s => A0 s a b) 0) * V0 0) 1 1 = 0 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three,
      Fin.isValue]
    simp [V0, A0]
  linarith
