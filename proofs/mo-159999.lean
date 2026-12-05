import OMAStatements.S_mo_159999
open OMA.S_mo_159999
open MvPolynomial
namespace OMAAux_S_mo_159999
open MvPolynomial
theorem main_aux : ¬ (∀ F : Fin 2 → MvPolynomial (Fin 2) ℂ,
    Nonreducible F →
      Filter.Tendsto
        (fun k => Real.log (totalDegree (coordinates F k 0) : ℝ) /
          Real.log (totalDegree (coordinates F k 1) : ℝ))
        Filter.atTop (nhds 1)) := by
  intro h
  let F : Fin 2 → MvPolynomial (Fin 2) ℂ := ![X 1, X 0]
  have hN : Nonreducible F := by
    intro i
    fin_cases i
    · refine ⟨![0, 0], ![0, 1], rfl, ?_⟩
      simp [F]
    · refine ⟨![0, 0], ![1, 0], rfl, ?_⟩
      simp [F]
  have hc : ∀ k, ∀ i, ∃ j : Fin 2, coordinates F k i = X j := by
    intro k
    induction k with
    | zero => exact fun i => ⟨i, rfl⟩
    | succ k ih =>
      intro i
      have e : coordinates F (k+1) i = eval₂Hom C (coordinates F k) (F i) := rfl
      fin_cases i
      · obtain ⟨j, hj⟩ := ih 1
        exact ⟨j, by rw [e]; simp [F, hj]⟩
      · obtain ⟨j, hj⟩ := ih 0
        exact ⟨j, by rw [e]; simp [F, hj]⟩
  have h0 : (fun k => Real.log (totalDegree (coordinates F k 0) : ℝ) /
      Real.log (totalDegree (coordinates F k 1) : ℝ)) = fun _ => 0 := by
    funext k
    obtain ⟨j, hj⟩ := hc k 0
    rw [hj, totalDegree_X]
    simp
  have := h F hN
  rw [h0] at this
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds this)
end OMAAux_S_mo_159999

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159999.main) := by exact @OMAAux_S_mo_159999.main_aux
