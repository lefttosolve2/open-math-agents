import OMAStatements.S_mo_419778

theorem OMA.solution : type_of% @OMA.S_mo_419778.main := by
  intro D E C ⟨v, hv⟩ ⟨z, hz⟩ hsing hiso
  obtain ⟨s, hs⟩ := hsing v
  have hcv : ∀ y : D, y ∈ OMA.S_mo_419778.closure E C v := by
    intro y
    right
    intro T _ _ hTv
    exact hTv y (hv y)
  have hcs : ∀ y : D, y ∈ OMA.S_mo_419778.closure E C s := by
    intro y
    right
    intro T _ hTtr hTs
    have hvT : v ∈ T := hTs v ((hs v).mpr rfl)
    exact hTtr y v (hv y) hvT
  have hgraph : OMA.S_mo_419778.GraphIso E C v s := by
    refine ⟨⟨fun a => ⟨a.1, hcs a.1⟩, fun b => ⟨b.1, hcv b.1⟩,
      fun a => Subtype.ext rfl, fun b => Subtype.ext rfl⟩, ?_⟩
    intro a b
    rfl
  have hvs : v = s := hiso v s hgraph
  have hzs : E z s := hvs ▸ hv z
  have hzv : z = v := (hs z).mp hzs
  exact hz v (hzv ▸ hv v)
