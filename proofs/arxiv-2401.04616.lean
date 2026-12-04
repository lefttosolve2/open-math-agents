import OMAStatements.S_arxiv_2401_04616

open OMA.S_arxiv_2401_04616

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_04616.main := by
  intro I _ G _ q a _ i
  have h1 : rootMonomial G q a i (-1) =
      y q a i (-2) + y q a i 0 - ∑ j ∈ Finset.univ.filter (G.Adj i), y q a j (-1) := by
    unfold rootMonomial
    rfl
  have h2 : y q a i (-2) = weight i + (psi q a i (-3) - psi q a i (-1)) := by
    unfold y; rfl
  have h3 : ∀ j : I, y q a j (-1) = weight j + (psi q a j (-2) - psi q a j 0) := fun j => by
    unfold y; rfl
  have h4 : tildePsi G q a i (-3) =
      -psi q a i (-3) + ∑ j ∈ Finset.univ.filter (G.Adj i), psi q a j (-2) := by
    unfold tildePsi; rfl
  have h5 : tildePsi G q a i (-1) =
      -psi q a i (-1) + ∑ j ∈ Finset.univ.filter (G.Adj i), psi q a j 0 := by
    unfold tildePsi; rfl
  rw [h1, h2, h4, h5]
  simp_rw [h3]
  unfold simpleRoot
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, two_nsmul]
  abel
