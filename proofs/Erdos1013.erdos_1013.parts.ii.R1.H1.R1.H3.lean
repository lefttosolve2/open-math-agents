import OMAReductions.R_Erdos1013_erdos_1013_parts_ii_R1_H1_R1

open SimpleGraph Erdos1013

private lemma truncateGraph {k n : ℕ} (G : SimpleGraph (Fin n))
    (hf : G.CliqueFree 3) (hc : ¬ G.Colorable k) :
    ∃ m ≤ n, ∃ H : SimpleGraph (Fin m), H.CliqueFree 3 ∧ H.chromaticNumber = ↑(k+1 : ℕ) := by
  induction n with
  | zero => exact (hc ⟨Coloring.ofIsEmpty⟩).elim
  | succ n ih =>
    let H := G.comap Fin.castSucc
    have ht : H.CliqueFree 3 :=
      hf.comap (SimpleGraph.Embedding.comap ⟨Fin.castSucc, Fin.castSucc_injective n⟩ G).isContained
    by_cases h : H.Colorable k
    · refine ⟨_, le_rfl, G, hf, ?_⟩
      rw [Nat.cast_add_one, chromaticNumber_eq_iff_colorable_not_colorable]
      obtain ⟨c⟩ := h
      refine ⟨⟨Coloring.mk (Fin.lastCases (Fin.last k) (fun i => (c i).castSucc)) ?_⟩, hc⟩
      intro i j
      cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp
      · exact fun _ => (Fin.castSucc_ne_last _).symm
      · exact fun h => c.valid h
    · obtain ⟨m, hm, hG⟩ := ih H ht h
      exact ⟨m, Nat.le.step hm, hG⟩

private lemma witnessGraph (k : ℕ) :
    ∃ n, ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = ↑(k+1 : ℕ) := by
  classical
  let I := Fin (Fintype.card (Set (Fin k)) + 1)
  let V := {p : I × I // p.1 < p.2}
  let G : SimpleGraph V := {
    Adj := fun x y => x.val.2 = y.val.1 ∨ y.val.2 = x.val.1
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun x h => x.property.ne' (h.elim id id)⟩ }
  have hf : G.CliqueFree 3 := by
    rw [cliqueFree_iff, isEmpty_iff]
    intro f
    have step (i j : Fin 3) (h : i ≠ j) :
        (f i).val.2 = (f j).val.1 ∨ (f j).val.2 = (f i).val.1 :=
      f.toHom.map_rel' h
    have a := (f 0).property
    have b := (f 1).property
    have c := (f 2).property
    have d := step 0 1 (by decide)
    have e := step 1 2 (by decide)
    have g := step 2 0 (by decide)
    unfold I at *
    omega
  have hc : ¬ G.Colorable k := by
    rintro ⟨c⟩
    let S (i : I) : Set (Fin k) := {a | ∃ x : V, x.val.1 = i ∧ c x = a}
    have sep (i j : I) (h : i < j) : S i ≠ S j := by
      intro he
      let x : V := ⟨(i,j), h⟩
      have hm : c x ∈ S i := ⟨x, rfl, rfl⟩
      rw [he] at hm
      obtain ⟨y, hy, heq⟩ := hm
      exact c.valid (show G.Adj x y from Or.inl hy.symm) heq.symm
    have hi : Function.Injective S := by
      intro i j he
      exact le_antisymm (le_of_not_gt fun h => sep j i h he.symm)
        (le_of_not_gt fun h => sep i j h he)
    simpa [I] using Fintype.card_le_of_injective S hi
  let e := (Fintype.equivFin V).symm
  let H := G.comap e
  have ht : H.CliqueFree 3 := hf.comap (SimpleGraph.Embedding.comap e.toEmbedding G).isContained
  obtain ⟨m, _, hm⟩ := truncateGraph H ht
    (fun h => hc (h.of_hom (SimpleGraph.Iso.comap e G).symm.toHom))
  exact ⟨m, hm⟩

theorem OMA.solution : OMA.R_Erdos1013_erdos_1013_parts_ii_R1_H1_R1.H3 := by
  apply monotone_nat_of_le_succ
  intro k
  have h : ∃ G : SimpleGraph (Fin (h3 (k+1))), G.CliqueFree 3 ∧
      G.chromaticNumber = ↑(k+1 : ℕ) := Nat.sInf_mem (witnessGraph k)
  obtain ⟨G, hf, hg⟩ := h
  cases k with
  | zero =>
    apply le_trans (b := 0) _ (Nat.zero_le _)
    apply h3_le (⊥ : SimpleGraph (Fin 0)) (cliqueFree_bot (by decide))
    exact le_antisymm (Colorable.chromaticNumber_le ⟨Coloring.ofIsEmpty⟩) (by simp)
  | succ k =>
    have hc : ¬ G.Colorable k := by
      intro h
      have hh := h.chromaticNumber_le
      rw [hg, Nat.cast_le] at hh
      omega
    obtain ⟨m, hm, H, ht, he⟩ := truncateGraph G hf hc
    exact (h3_le H ht he).trans hm
