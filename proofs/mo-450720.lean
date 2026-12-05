import OMAStatements.S_mo_450720
import Mathlib

open Quaternion OMA.S_mo_450720

private lemma qi_ne : qi ≠ 0 := by
  intro h
  have := congrArg (fun x : ℍ[ℝ] => x.imI) h
  norm_num [qi] at this

theorem OMA.solution : type_of% @OMA.S_mo_450720.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q
    apply Quaternion.ext <;> simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add] <;> simp [φ] <;> ring /- -/
  · intro r q
    apply Quaternion.ext <;> simp only [Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul] <;> simp [φ]
  · ext <;> norm_num [φ]
  · intro p q
    apply Quaternion.ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> simp [φ] <;> ring
  · intro q
    ext <;> simp [φ]
  · intro q
    apply (eq_mul_inv_iff_mul_eq₀ qi_ne).2
    apply Quaternion.ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> simp [φ, qi]
