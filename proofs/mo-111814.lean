import OMAStatements.S_mo_111814

/-!
Even scalar blocks with A = 1, B = 1/2, and C = D = 0 meet the hypotheses.
The first two entries in the first column of the k-th power are 1 and k/2.

Source: https://mathoverflow.net/questions/111814
-/

open Filter Matrix OMA.S_mo_111814
open scoped Topology

namespace OMA.MO111814

private def scalarBlock (c : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  diagonal (fun _ => c)

private theorem scalarBlock_diagonal (c : ℝ) : IsDiagonalizable (scalarBlock c) :=
  ⟨1, isUnit_one, fun _ => c, by simp [scalarBlock]⟩

private theorem scalarBlock_good : GoodA (scalarBlock 1) :=
  ⟨1, isUnit_one, fun _ => 1, by simp [scalarBlock], ⟨0, rfl⟩, fun _ => Or.inl rfl⟩

private abbrev BlockMatrix := Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℝ

private noncomputable def exampleMatrix : BlockMatrix :=
  blockM (scalarBlock 1) (scalarBlock (1 / 2)) (scalarBlock 0) (scalarBlock 0)

private theorem first_column (k : ℕ) :
    (exampleMatrix ^ k) (0,0) (0,0) = 1 ∧
      (exampleMatrix ^ k) (1,0) (0,0) = (k : ℝ) / 2 := by
  have rows : exampleMatrix (0,0) (0,0) = 1 ∧ exampleMatrix (0,0) (1,0) = 0 ∧
      exampleMatrix (0,0) (2,0) = 0 ∧ exampleMatrix (1,0) (0,0) = 1 / 2 ∧
      exampleMatrix (1,0) (1,0) = 1 ∧ exampleMatrix (1,0) (2,0) = 0 := by
    norm_num [exampleMatrix, blockM, scalarBlock,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide]
  rcases rows with ⟨h00, h01, h02, h10, h11, h12⟩
  induction k with
  | zero => simp
  | succ k ih =>
    constructor
    · rw [pow_succ', Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
      norm_num [Fin.sum_univ_one, h00, h01, h02, ih.1]
    · rw [pow_succ', Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
      norm_num [Fin.sum_univ_one, h10, h11, h12, ih.1, ih.2]
      ring

private theorem no_entrywise_limit (L : BlockMatrix) :
    ¬ Tendsto (fun k : ℕ => exampleMatrix ^ k) atTop (𝓝 L) := by
  intro h
  have hcont : Continuous (fun X : BlockMatrix => X (1,0) (0,0)) :=
    (continuous_apply (0,0)).comp (continuous_apply (1,0))
  have hlim : Tendsto (fun k : ℕ => (k : ℝ) / 2) atTop (𝓝 (L (1,0) (0,0))) := by
    simpa only [Function.comp_def, (first_column _).2] using hcont.continuousAt.tendsto.comp h
  have hupper := (tendsto_order.1 hlim).2 (L (1,0) (0,0) + 1) (by linarith)
  obtain ⟨K, hK⟩ := eventually_atTop.1 hupper
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (L (1,0) (0,0) + 1))
  have hh := hK (max K m) (le_max_left K m)
  have hcast : (m : ℝ) ≤ ((max K m : ℕ) : ℝ) := by exact_mod_cast le_max_right K m
  linarith

end OMA.MO111814

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_111814.main) := by
  intro h
  open OMA.MO111814 in
  obtain ⟨L, hL⟩ := h 1 (scalarBlock 1) (scalarBlock (1 / 2)) (scalarBlock 0) (scalarBlock 0)
    scalarBlock_good (scalarBlock_diagonal _) (scalarBlock_diagonal _) (scalarBlock_diagonal _)
  exact no_entrywise_limit L hL
