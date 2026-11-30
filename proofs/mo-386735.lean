import OMAStatements.S_mo_386735

open OMA.S_mo_386735

private theorem rows_congr {G H : Graph} (e : Equiv.Perm (Fin 40))
    (f : Equiv.Perm (Fin 40)) (h : ∀ i j, G.Adj (e i) (e j) ↔ H.Adj (f i) (f j)) :
    rows G e = rows H f := by
  classical
  simp only [rows, List.ofFn_inj]
  funext i
  simp only [List.ofFn_inj]
  funext j
  rw [propext (h i j)]

theorem OMA.solution : type_of% @OMA.S_mo_386735.main := by
  classical
  let A (G : Graph) := Finset.univ.image (rows G)
  have A_ne (G : Graph) : (A G).Nonempty :=
    ⟨rows G (Equiv.refl _), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have A_coe (G : Graph) : (A G : Set (List (List Bool))) = Set.range (rows G) := by
    ext
    simp [A]
  let name (G : Graph) := (A G).min' (A_ne G)
  have hname (G : Graph) : IsLeast (Set.range (rows G)) (name G) := by
    rw [← A_coe]
    exact Finset.isLeast_min' _ _
  refine ⟨name, fun G _ => hname G, fun G H _ _ => ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨e, he⟩ := (hname G).1
    obtain ⟨f, hf⟩ := (hname H).1
    have hrs : rows G e = rows H f := he.trans (h.trans hf.symm)
    have hadj (i j : Fin 40) : G.Adj (e i) (e j) ↔ H.Adj (f i) (f j) := by
      simp only [rows, List.ofFn_inj] at hrs
      have hi := congrFun hrs i
      simp only [List.ofFn_inj] at hi
      have hj : decide (G.Adj (e i) (e j)) = decide (H.Adj (f i) (f j)) :=
        congrFun hi j
      simpa only [decide_eq_true_eq] using
        (show decide (G.Adj (e i) (e j)) = true ↔ decide (H.Adj (f i) (f j)) = true by
          rw [hj])
    refine ⟨⟨e.symm.trans f, ?_⟩⟩
    intro i j
    simpa using (hadj (e.symm i) (e.symm j)).symm
  · rintro ⟨iso⟩
    have same {G H : Graph} (f : G ≃g H) : Set.range (rows G) ⊆ Set.range (rows H) := by
      rintro _ ⟨e, rfl⟩
      refine ⟨e.trans f.toEquiv, (rows_congr _ _ ?_).symm⟩
      intro i j
      exact f.map_rel_iff.symm
    have hr := Set.Subset.antisymm (same iso) (same iso.symm)
    exact (hr ▸ hname G).unique (hname H)
