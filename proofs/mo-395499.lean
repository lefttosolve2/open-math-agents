import OMAStatements.S_mo_395499
import Mathlib

open scoped ENNReal Matrix.Norms.Frobenius
open OMA.S_mo_395499

private theorem ambient_le_intrinsic {n : ℕ} (A B : Mat n) :
    edist A B ≤ intrinsic A B := by
  apply le_iInf
  rintro ⟨f, _, hzero, hone, _⟩
  simpa [hzero, hone] using eVariationOn.edist_le f
    (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_395499.main) := by
  rintro ⟨c, hc⟩
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let τ := a * b
  have ha : Equiv.Perm.IsSwap a := ⟨0, 1, by decide, rfl⟩
  have hb : Equiv.Perm.IsSwap b := ⟨1, 2, by decide, rfl⟩
  have hcayley : cayley (1 : Equiv.Perm (Fin 3)) τ ≤ 2 := by
    apply Nat.sInf_le
    refine ⟨[a, b], rfl, ?_, by simp [τ]⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ha
    · exact hb
  have hcast : (cayley (1 : Equiv.Perm (Fin 3)) τ : ℝ≥0∞) ≤ 2 := by
    exact_mod_cast hcayley
  have hdist : edist (1 : Mat 3) (τ.permMatrix ℝ) ≤ 2 := by
    have h := (hc 3 1 τ).1.trans hcast
    rw [Matrix.permMatrix_one] at h
    exact (ambient_le_intrinsic _ _).trans h
  have hm : τ 0 = 1 ∧ τ 1 = 2 ∧ τ 2 = 0 := by decide
  have hnorm : ‖(1 : Mat 3) - τ.permMatrix ℝ‖ = Real.sqrt 6 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    congr 1
    simp only [Fin.sum_univ_three, Matrix.sub_apply, Matrix.one_apply,
      Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_some,
      hm.1, hm.2.1, hm.2.2, Real.norm_eq_abs]
    norm_num [Fin.ext_iff]
  have hreal : Real.sqrt 6 ≤ 2 := by
    rw [edist_dist, dist_eq_norm, hnorm] at hdist
    exact (ENNReal.ofReal_le_iff_le_toReal (by norm_num)).mp hdist
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_nonneg 6]
