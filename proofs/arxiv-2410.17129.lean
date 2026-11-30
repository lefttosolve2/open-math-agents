import OMAStatements.S_arxiv_2410_17129
import Mathlib

open OMA.S_arxiv_2410_17129

namespace OMA.P_arxiv_2410_17129

/-- images of a, b -/
def fwd (n : ℕ) : Fin 2 → PresentedGroup (relBS n) :=
  ![PresentedGroup.of 0 * (PresentedGroup.of 1)⁻¹, PresentedGroup.of 1]

/-- images of x, t -/
def bwd (n : ℕ) : Fin 2 → PresentedGroup (relDA n) :=
  ![PresentedGroup.of 0 * PresentedGroup.of 1, PresentedGroup.of 1]

lemma relBS_eq (n : ℕ) :
    (PresentedGroup.of 0 : PresentedGroup (relBS n)) ^ n =
      PresentedGroup.of 1 * PresentedGroup.of 0 ^ n * (PresentedGroup.of 1)⁻¹ := by
  have h := PresentedGroup.one_of_mem (rels := relBS n) (Set.mem_singleton _)
  simp only [map_mul, map_pow, map_inv] at h
  exact mul_inv_eq_one.mp h

lemma relDA_eq (n : ℕ) :
    ((PresentedGroup.of 0 : PresentedGroup (relDA n)) * PresentedGroup.of 1) ^ n =
      (PresentedGroup.of 1 * PresentedGroup.of 0) ^ n := by
  have h := PresentedGroup.one_of_mem (rels := relDA n) (Set.mem_singleton _)
  simp only [map_mul, map_pow, map_inv] at h
  exact mul_inv_eq_one.mp h

lemma fwd_ok (n : ℕ) : ∀ r ∈ relDA n, FreeGroup.lift (fwd n) r = 1 := by
  intro r hr
  rw [Set.mem_singleton_iff.mp hr]
  simp only [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of, fwd, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [mul_inv_eq_one]
  simp only [inv_mul_cancel_right, ← mul_assoc]
  rw [conj_pow]
  exact relBS_eq n

lemma bwd_ok (n : ℕ) : ∀ r ∈ relBS n, FreeGroup.lift (bwd n) r = 1 := by
  intro r hr
  rw [Set.mem_singleton_iff.mp hr]
  simp only [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of, bwd, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [mul_inv_eq_one]
  -- (ab)^n = b (ab)^n b⁻¹
  have : (PresentedGroup.of 1 : PresentedGroup (relDA n)) *
      (PresentedGroup.of 0 * PresentedGroup.of 1) ^ n =
      (PresentedGroup.of 1 * PresentedGroup.of 0) ^ n * PresentedGroup.of 1 := by
    exact (SemiconjBy.pow_right (mul_assoc _ _ _).symm n).eq
  rw [this, mul_inv_cancel_right, relDA_eq]

end OMA.P_arxiv_2410_17129

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_17129.main := by
  intro n _
  let f := PresentedGroup.toGroup (OMA.P_arxiv_2410_17129.fwd_ok n)
  let g := PresentedGroup.toGroup (OMA.P_arxiv_2410_17129.bwd_ok n)
  have hgf : g.comp f = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro i
    fin_cases i <;>
      simp [f, g, PresentedGroup.toGroup.of, OMA.P_arxiv_2410_17129.fwd,
        OMA.P_arxiv_2410_17129.bwd]
  have hfg : f.comp g = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro i
    fin_cases i <;>
      simp [f, g, PresentedGroup.toGroup.of, OMA.P_arxiv_2410_17129.fwd,
        OMA.P_arxiv_2410_17129.bwd]
  refine ⟨MonoidHom.toMulEquiv f g hgf hfg, ?_, ?_⟩
  · simp [f, PresentedGroup.toGroup.of, OMA.P_arxiv_2410_17129.fwd]
  · simp [f, PresentedGroup.toGroup.of, OMA.P_arxiv_2410_17129.fwd]
