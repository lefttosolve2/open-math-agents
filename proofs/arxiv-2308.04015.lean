import OMAStatements.S_arxiv_2308_04015

open scoped BigOperators
open Polynomial OMA.S_arxiv_2308_04015

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2308_04015.main) := by
  classical
  intro h
  let μ : Fin 1 → ℕ := fun _ => 1
  have htype : allCycleLengths (1 : Equiv.Perm (Fin (edgeCount μ))) = faceLengths μ := by
    rw [allCycleLengths, Equiv.Perm.cycleType_one]
    rfl
  obtain ⟨_, _, hroot⟩ := h 1 1 μ (by decide) (fun _ => by decide) 1 htype
  have hz : dessin 1 μ 1 = 0 := by
    unfold dessin
    dsimp only
    rw [Finset.filter_eq_empty_iff.mpr]
    · simp
    · intro b _
      have hb : b = 1 := by
        apply Equiv.ext
        intro i
        exact @Subsingleton.elim _ (inferInstanceAs (Subsingleton (Fin 1))) _ _
      subst b
      rw [inv_one, one_mul, htype]
      simp [edgeCount, faceLengths, μ]
  let j : Fin 1 := 0
  let x : Fin (edgeCount (inc μ j)) := ⟨0, by decide⟩
  let y : Fin (edgeCount (inc μ j)) := ⟨1, by decide⟩
  have hxy : x ≠ y := by decide
  let τ := Equiv.swap x y
  have hcycle : τ.cycleType = {2} := by
    have hc := (Equiv.Perm.isCycle_swap hxy).cycleType
    rw [Equiv.Perm.support_swap hxy, Finset.card_pair hxy] at hc
    exact hc
  have htype' : allCycleLengths τ = faceLengths (inc μ j) := by
    rw [allCycleLengths, hcycle]
    rfl
  obtain ⟨_, ⟨_, _, _, hn, _⟩⟩ := hroot j τ htype'
  exact hn hz
