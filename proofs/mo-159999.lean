import OMAStatements.S_mo_159999
import Mathlib

open MvPolynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159999.main) := by
  intro h
  set F : Fin 2 → MvPolynomial (Fin 2) ℂ := fun i => X (if i = 0 then 1 else 0) with hF
  have hNR : OMA.S_mo_159999.Nonreducible F := by
    intro i
    refine ⟨fun _ => 0, fun j => if j = i then 0 else 1, by simp, ?_⟩
    fin_cases i <;> simp [hF]
  have hc : ∀ k i, ∃ j, OMA.S_mo_159999.coordinates F k i = X j := by
    intro k
    induction k with
    | zero => intro i; exact ⟨i, rfl⟩
    | succ k ih =>
      intro i
      obtain ⟨j, hj⟩ := ih (if i = 0 then 1 else 0)
      refine ⟨j, ?_⟩
      show eval₂Hom C (OMA.S_mo_159999.coordinates F k) (X (if i = 0 then 1 else 0)) = X j
      rw [eval₂Hom_X']
      exact hj
  have hd : ∀ k i, totalDegree (OMA.S_mo_159999.coordinates F k i) = 1 := by
    intro k i
    obtain ⟨j, hj⟩ := hc k i
    rw [hj, totalDegree_X]
  have h1 := h F hNR
  have h2 : (fun k => Real.log (totalDegree (OMA.S_mo_159999.coordinates F k 0) : ℝ) /
          Real.log (totalDegree (OMA.S_mo_159999.coordinates F k 1) : ℝ)) = fun _ => 0 := by
    funext k
    simp [hd]
  rw [h2] at h1
  have := tendsto_nhds_unique h1 tendsto_const_nhds
  norm_num at this
