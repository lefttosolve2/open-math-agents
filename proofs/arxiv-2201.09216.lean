import OMAStatements.S_arxiv_2201_09216

namespace D8Relative

theorem whole :
    ∀ {K C : Type*} [Field K] [AddCommGroup C] [Module K C]
    (d : C →ₗ[K] C) (hd : d.comp d = 0) (C' : Submodule K C)
    (hC' : C' ≤ C'.comap d) (n : ℕ) (z : Fin n → LinearMap.ker d)
    (hz : LinearIndependent K
      (fun i => (LinearMap.range d ⊔ C').mkQ (z i : C))) (y : Fin n → K),
    ∃ ζ : C →ₗ[K] K,
      ζ.comp d = 0 ∧ (∀ x ∈ C', ζ x = 0) ∧ ∀ i, ζ (z i : C) = y i  := by
  intro K C _ _ _ d hd C' hC' n z hz y
  classical
  let W : Submodule K C := LinearMap.range d ⊔ C'
  let v : Fin n → C ⧸ W := fun i => W.mkQ (z i : C)
  have hv : LinearIndependent K v := hz
  let f : Submodule.span K (Set.range v) →ₗ[K] K :=
    (Finsupp.linearCombination K y).comp hv.repr
  obtain ⟨g,hg⟩ := f.exists_extend
  refine ⟨g.comp W.mkQ,?_,?_,?_⟩
  · ext x
    change g (W.mkQ (d x)) = 0
    have hx : d x ∈ W := (le_sup_left : LinearMap.range d ≤ W) ⟨x,rfl⟩
    have hq : W.mkQ (d x) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hx
    rw [hq,g.map_zero]
  · intro x hx
    change g (W.mkQ x) = 0
    have hq : W.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero W).mpr ((le_sup_right : C' ≤ W) hx)
    rw [hq,g.map_zero]
  · intro i
    let vi : Submodule.span K (Set.range v) := ⟨v i,Submodule.subset_span ⟨i,rfl⟩⟩
    have he := LinearMap.congr_fun hg vi
    change g (v i) = (Finsupp.linearCombination K y) (hv.repr vi) at he
    rw [hv.repr_eq_single i vi rfl] at he
    simpa [v,Finsupp.linearCombination_single] using he


end D8Relative

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_09216.main := by
  exact D8Relative.whole
