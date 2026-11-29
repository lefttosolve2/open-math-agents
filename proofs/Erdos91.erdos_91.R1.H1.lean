import OMAReductions.R_Erdos91_erdos_91_R1

-- Credit: @Oceanswave
/-! `minimalDistinctDistances` `sInf`-elimination and `UniqueMinimizer`-contradiction bridge
(`Erdos91.erdos_91.R1.H1`). -/

open Finset EuclideanGeometry Filter

private lemma isOptimal_of_le_all {A : Finset ℝ²} {n : ℕ} (hcard : A.card = n)
    (hmin : ∀ C : Finset ℝ², C.card = n → distinctDistances A ≤ distinctDistances C) :
    Erdos91.IsOptimal A n := by
  refine ⟨hcard, ?_⟩
  unfold minimalDistinctDistances
  have hleast : IsLeast {d : ℕ | ∃ points : Finset ℝ², points.card = n ∧ distinctDistances points = d}
      (distinctDistances A) := by
    refine ⟨⟨A, hcard, rfl⟩, ?_⟩
    rintro d ⟨C, hCcard, rfl⟩
    exact hmin C hCcard
  exact hleast.csInf_eq.symm

theorem OMA.solution : OMA.R_Erdos91_erdos_91_R1.H1 := by
  rintro ⟨N, hN⟩
  filter_upwards [eventually_ge_atTop N] with n hn huniq
  obtain ⟨A, B, hAcard, hBcard, _, _, hAmin, hBmin, hnsim⟩ := hN n hn
  have hAopt : Erdos91.IsOptimal A n := isOptimal_of_le_all hAcard hAmin
  have hBopt : Erdos91.IsOptimal B n := isOptimal_of_le_all hBcard hBmin
  exact hnsim (huniq A B hAopt hBopt)
