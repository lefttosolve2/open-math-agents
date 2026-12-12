-- Credit: @longvvy
import OMAStatements.S_mo_130105

theorem OMA.solution : type_of% @OMA.S_mo_130105.main := by
  intro n x y ⟨j, hj, h⟩
  have h1 : ∑ i, (x i - y i) = x j - y j :=
    Finset.sum_eq_single j (fun i _ hi => by simp [h i hi]) (by simp)
  rw [Finset.sum_sub_distrib] at h1
  rcases hj with hj | hj <;> omega
