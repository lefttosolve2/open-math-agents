import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Normalization of a failed positive character test in OpenAI’s density increment, in the registry formulation by Thomas Fredrickson with Codex. -/
open Real Set
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro N _ f φ v a ε r p b hf hφ hv hε ha gap
  have ha0 := (exp_pos (-p)).trans_le ha
  have hb : b = true := by
    cases b with
    | true => rfl
    | false =>
      have z : (𝔼 u, ((1:ℝ)-(1+ε))*v u) ≤ 0 := by
        calc
          _ ≤ 𝔼 _ : ZMod N, (0:ℝ) := Finset.expect_le_expect (fun u _ =>
            mul_nonpos_of_nonpos_of_nonneg (by linarith) (hv u))
          _ = 0 := by simp
      simp only [Bool.false_eq_true,ite_false] at gap
      linarith [exp_pos (-r)]
  subst b
  simp only [ite_true] at gap
  let F := fun u => (1+φ u*(f u/a-1)-(1+ε))*v u
  let G := fun u => (f u-(1+ε)*a)*φ u*v u
  have le (u) : a*F u ≤ G u := by
    have identity : G u-a*F u = (a*ε)*(1-φ u)*v u := by
      dsimp [G,F]
      field_simp [ha0.ne']
      <;> ring
    have nonneg := mul_nonneg (mul_nonneg (mul_nonneg ha0.le hε.le)
      (sub_nonneg.mpr (hφ u).2)) (hv u)
    linarith
  have hscore : exp (-(r+p)) ≤ 𝔼 u,G u := by
    calc
      _ = exp (-p)*exp (-r) := by rw [← exp_add];congr 1;ring
      _ ≤ a*exp (-r) := mul_le_mul_of_nonneg_right ha (exp_pos _).le
      _ ≤ a*(𝔼 u,F u) := mul_le_mul_of_nonneg_left gap.le ha0.le
      _ = 𝔼 u,a*F u := Finset.mul_expect ..
      _ ≤ _ := Finset.expect_le_expect (fun u _ => le u)
  refine ⟨?_,hscore⟩
  by_contra! hlarge
  have hz : (𝔼 u,G u) ≤ 0 := by
    calc
      _ ≤ 𝔼 _ : ZMod N, (0:ℝ) := Finset.expect_le_expect (fun u _ =>
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr ((hf u).trans hlarge.le)) (hφ u).1) (hv u))
      _ = 0 := by simp
  linarith [exp_pos (-(r+p))]
