import OMAStatements.S_mo_395499
import Mathlib

open scoped NNReal ENNReal Matrix.Norms.Frobenius

namespace Mo395499Proof

open OMA.S_mo_395499

lemma no_orth_path_det_opp :
    IsEmpty { f : ℝ → Mat 2 // ContinuousOn f (Set.Icc 0 1) ∧
      f 0 = (1 : Equiv.Perm (Fin 2)).permMatrix ℝ ∧
      f 1 = (Equiv.swap (0 : Fin 2) 1).permMatrix ℝ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (f t).transpose * f t = 1 } := by
  refine ⟨fun ⟨f, hf_cont, hf0, hf1, horth⟩ => ?_⟩
  let g : ℝ → ℝ := fun t => (f t).det
  have hcoord : ∀ (i j : Fin 2), ContinuousOn (fun t => f t i j) (Set.Icc 0 1) := by
    intro i j
    have h1 : Continuous (fun M : Mat 2 => M i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact h1.comp_continuousOn hf_cont
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    have heq : g = fun t => f t 0 0 * f t 1 1 - f t 0 1 * f t 1 0 := by
      funext t
      exact Matrix.det_fin_two (f t)
    rw [heq]
    exact ((hcoord 0 0).mul (hcoord 1 1)).sub ((hcoord 0 1).mul (hcoord 1 0))
  have hg0 : g 0 = 1 := by
    dsimp only [g]
    rw [hf0, Matrix.det_fin_two]
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  have hg1 : g 1 = -1 := by
    dsimp only [g]
    rw [hf1, Matrix.det_fin_two]
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (g 1) (g 0) := by
    rw [hg0, hg1]
    norm_num
  have hivt := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hg_cont h0_mem
  rcases hivt with ⟨t, ht, hgt⟩
  have hsq : g t * g t = 1 := by
    have hdet := congr_arg Matrix.det (horth t ht)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
    exact hdet
  rw [hgt] at hsq
  norm_num at hsq

end Mo395499Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_395499.main) := by
  rintro ⟨c, hc⟩
  have h := (hc 2 1 (Equiv.swap 0 1)).1
  have := Mo395499Proof.no_orth_path_det_opp
  have htop : OMA.S_mo_395499.intrinsic ((1 : Equiv.Perm (Fin 2)).permMatrix ℝ)
      ((Equiv.swap (0 : Fin 2) 1).permMatrix ℝ) = ⊤ := by
    unfold OMA.S_mo_395499.intrinsic
    exact iInf_of_empty _
  rw [htop] at h
  exact ENNReal.natCast_ne_top _ (top_unique h)
