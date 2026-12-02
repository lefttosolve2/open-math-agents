import OMAStatements.S_mo_358031
import Mathlib
theorem OMA.exp_fin1_nonneg (M : Matrix (Fin 1) (Fin 1) ℝ) :
    0 ≤ (NormedSpace.exp M) 0 0 := by
  have h : NormedSpace.exp M = NormedSpace.exp ((1/2 : ℝ) • M) * NormedSpace.exp ((1/2 : ℝ) • M) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    norm_num
  rw [h, Matrix.mul_apply, Fin.sum_univ_one]
  exact mul_self_nonneg _

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358031.main) := by
  intro h
  obtain ⟨f, -, ⟨n, a, b, -, hf⟩, hK⟩ := h 1 (fun x => -x) (fun x => -x) contDiff_neg contDiff_neg
    (fun x => neg_neg x) (fun x => neg_neg x) neg_zero {fun _ => 1} (isCompact_singleton) 0 1 one_pos
  have h1 := hK (fun _ => 1) rfl 0 le_rfl
  set A := iteratedFDeriv ℝ 0 f (fun _ => 1) - iteratedFDeriv ℝ 0 (fun x : Fin 1 → ℝ => -x) (fun _ => 1)
  have h2 : ‖A (fun i => Fin.elim0 i)‖ ≤ ‖A‖ := by
    have := A.le_opNorm (fun i => Fin.elim0 i)
    rwa [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at this
  have h3 : A (fun i => Fin.elim0 i) = f (fun _ => 1) - (-(fun _ => 1)) := by
    simp [A, iteratedFDeriv_zero_apply]
  have h4 : 0 ≤ f (fun _ => 1) 0 := by
    rw [hf, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    simpa using OMA.exp_fin1_nonneg _
  have h5 : |(A (fun i => Fin.elim0 i)) 0| ≤ ‖A (fun i => Fin.elim0 i)‖ := by
    exact (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm _ 0)
  rw [h3] at h5 h2
  simp only [Pi.sub_apply, Pi.neg_apply, sub_neg_eq_add] at h5 h2
  have : (1 : ℝ) ≤ |f (fun _ => 1) 0 + 1| := by
    rw [abs_of_nonneg (by linarith)]; linarith
  linarith
