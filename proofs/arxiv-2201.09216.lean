import OMAStatements.S_arxiv_2201_09216

open Set Module

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_09216.main := by
  intro K C _ _ _ d _ C' _ n z hz y
  classical
  let Q := LinearMap.range d ⊔ C'
  let v : Fin n → C ⧸ Q := fun i => Q.mkQ (z i : C)
  have h : LinearIndependent K v := hz
  have hs := h.linearIndepOn_id
  let B := Basis.extend hs
  let a (k : hs.extend (subset_univ _)) : K :=
    if hk : k.1 ∈ range v then y ((Equiv.ofInjective v h.injective).symm ⟨k.1,hk⟩) else 0
  let f := B.constr K a
  refine ⟨f.comp Q.mkQ, ?_, ?_, ?_⟩
  · ext x
    have hm : d x ∈ Q := (le_sup_left : LinearMap.range d ≤ Q) ⟨x,rfl⟩
    change f (Q.mkQ (d x)) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero Q).mpr hm,map_zero]
  · intro x hx
    have hm : x ∈ Q := (le_sup_right : C' ≤ Q) hx
    change f (Q.mkQ x) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero Q).mpr hm,map_zero]
  · intro i
    let k : hs.extend (subset_univ _) := ⟨v i,hs.subset_extend _ (mem_range_self i)⟩
    have hk : B k = v i := Basis.extend_apply_self hs k
    change f (v i) = y i
    rw [← hk]
    simp [f,a,k]
