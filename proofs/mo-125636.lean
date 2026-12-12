import OMAStatements.S_mo_125636

open OMA.S_mo_125636

private lemma finiteDimensional_of_subsingleton' (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [Subsingleton V] : FiniteDimensional ℝ V := by
  change Module.Finite ℝ V
  refine ⟨⟨∅, ?_⟩⟩
  apply Submodule.eq_top_iff'.2
  intro x
  have hx : x = 0 := Subsingleton.elim x 0
  rw [hx]
  exact Submodule.zero_mem _

theorem OMA.solution : type_of% @OMA.S_mo_125636.main := by
  intro V _ _ _ hInf C hCone _hSolid hMini _hRegular
  obtain ⟨u, hu⟩ := hMini (∅ : Finset V)
  have hC : C = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    have hz : ConeLE C u (u + z) := hu.2 (u + z) (by simp)
    simpa only [ConeLE, add_sub_cancel_left] using hz
  have hsub : Subsingleton V := by
    constructor
    intro x y
    have hxy : x - y = 0 := by
      apply hCone.2.2.2.1 (x - y)
      · rw [hC]
        exact Set.mem_univ _
      · rw [hC]
        exact Set.mem_univ _
    exact sub_eq_zero.mp hxy
  letI : Subsingleton V := hsub
  exact hInf (finiteDimensional_of_subsingleton' V)
