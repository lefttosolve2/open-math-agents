import OMAStatements.S_oeis_a243826

open OMA.S_oeis_a243826

private theorem one_square : maximum 1 = 0 := by
  classical
  apply le_antisymm _ (Nat.zero_le _)
  unfold maximum
  apply Finset.sup_le
  intro g hg
  have hl : legal g := (Finset.mem_filter.mp hg).2
  have hg0 : g = fun _ => false := by
    funext p
    have e : p = (0, 0) := Subsingleton.elim _ _
    subst p
    cases h : g (0, 0)
    · rfl
    · have hs : across g (0, 0) = true := by simp [across, h]
      have hf := (hl.2.1 (0, 0) hs).1
      simp [white] at hf
  rw [hg0]
  simp [clues, across, down]

private def allWhite : Grid 5 := fun _ => true

private theorem connected_to_corner (r c : ℕ) (hr : r < 5) (hc : c < 5) :
    Relation.ReflTransGen (adjacent allWhite) (0, 0) (⟨r, hr⟩, ⟨c, hc⟩) := by
  have along_row (r : ℕ) (hr : r < 5) :
      Relation.ReflTransGen (adjacent allWhite) (0, 0) (⟨r, hr⟩, 0) := by
    induction r with
    | zero => exact .refl
    | succ r ih =>
      exact (ih (by omega)).tail
        ⟨rfl, rfl, Or.inr ⟨rfl, Or.inl rfl⟩⟩
  induction c with
  | zero => exact along_row r hr
  | succ c ih =>
    exact (ih (by omega)).tail
      ⟨rfl, rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩

private theorem all_white_valid : legal allWhite := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · rintro ⟨⟨r, hr⟩, ⟨c, hc⟩⟩ ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ _ _
    have symm {p q : Fin 5 × Fin 5} (h : adjacent allWhite p q) : adjacent allWhite q p := by
      rcases h with ⟨hp, hq, ⟨he, hd⟩ | ⟨he, hd⟩⟩
      · exact ⟨hq, hp, Or.inl ⟨he.symm, hd.symm⟩⟩
      · exact ⟨hq, hp, Or.inr ⟨he.symm, hd.symm⟩⟩
    have rev {p q : Fin 5 × Fin 5}
        (h : Relation.ReflTransGen (adjacent allWhite) p q) :
        Relation.ReflTransGen (adjacent allWhite) q p := by
      induction h with
      | refl => exact .refl
      | tail _ e ih => exact (Relation.ReflTransGen.single (symm e)).trans ih
    exact (rev (connected_to_corner r c hr hc)).trans (connected_to_corner s t hs ht)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a243826.main) := by
  intro h
  classical
  have hfive : 10 ≤ maximum 5 := by
    have hm : allWhite ∈ Finset.univ.filter (fun g : Grid 5 => legal g) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, all_white_valid⟩
    have hc : clues allWhite = 10 := by decide
    rw [← hc]
    exact Finset.le_sup hm
  have hbad := h.1 5 (by decide) (by decide) (by decide) (by decide)
  norm_num [one_square] at hbad
  omega
