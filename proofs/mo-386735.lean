import OMAStatements.S_mo_386735

-- Credit: @Oceanswave
/-! Direct proof of `mo-386735`: the lexicographically least adjacency-matrix row listing over `Equiv.Perm (Fin 40)` is a complete graph isomorphism invariant. -/

theorem OMA.solution : type_of% @OMA.S_mo_386735.main := by
  classical
  let name : OMA.S_mo_386735.Graph → List (List Bool) := fun G =>
    ((Finset.univ : Finset (Equiv.Perm (Fin 40))).image (OMA.S_mo_386735.rows G)).min'
      (Finset.Nonempty.image ⟨1, Finset.mem_univ _⟩ _)
  have hleast : ∀ G, IsLeast (Set.range (OMA.S_mo_386735.rows G)) (name G) := fun G => by
    refine ⟨?_, ?_⟩
    · obtain ⟨e, -, he⟩ := Finset.mem_image.mp
        (Finset.min'_mem ((Finset.univ : Finset (Equiv.Perm (Fin 40))).image (OMA.S_mo_386735.rows G))
          (Finset.Nonempty.image ⟨1, Finset.mem_univ _⟩ _))
      exact ⟨e, he⟩
    · rintro _ ⟨e, rfl⟩
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))
  have hrows : ∀ G H e₁ e₂, OMA.S_mo_386735.rows G e₁ = OMA.S_mo_386735.rows H e₂ ↔
      ∀ i j, G.Adj (e₁ i) (e₁ j) ↔ H.Adj (e₂ i) (e₂ j) := fun G H e₁ e₂ => by
    simp only [OMA.S_mo_386735.rows, List.ofFn_inj, funext_iff, decide_eq_decide]
  refine ⟨name, fun G _ => hleast G, fun G H _ _ => ⟨fun h => ?_, fun ⟨φ⟩ => ?_⟩⟩
  · obtain ⟨e₁, he₁⟩ := (hleast G).1
    obtain ⟨e₂, he₂⟩ := (hleast H).1
    have hadj := (hrows G H e₁ e₂).mp (he₁.trans (h.trans he₂.symm))
    refine ⟨RelIso.mk (e₁.symm.trans e₂) fun {a b} => ?_⟩
    simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using (hadj (e₁.symm a) (e₁.symm b)).symm
  · have hr : Set.range (OMA.S_mo_386735.rows G) = Set.range (OMA.S_mo_386735.rows H) := Set.ext fun L => by
      refine ⟨fun ⟨e, he⟩ => ⟨e.trans φ.toEquiv, ?_⟩, fun ⟨e, he⟩ => ⟨e.trans φ.symm.toEquiv, ?_⟩⟩
      · exact ((hrows H G (e.trans φ.toEquiv) e).mpr fun i j => φ.map_adj_iff).trans he
      · exact ((hrows G H (e.trans φ.symm.toEquiv) e).mpr fun i j => φ.symm.map_adj_iff).trans he
    exact le_antisymm ((hleast G).2 (hr ▸ (hleast H).1)) ((hleast H).2 (hr.symm ▸ (hleast G).1))
