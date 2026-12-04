import OMAStatements.S_arxiv_2011_11077
import Mathlib

/-!
The injection is the map induced by the inclusion of `V` in `W`: its kernel is the image of
`comap V.subtype (ker B)` in the quotient, which is zero by construction. The intersection is
contained in the restricted radical, so the quotient map between the two quotients is surjective.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_11077.main := by
  intro R W _ _ _ B V ambient intersection restricted
  have hle : intersection ≤ restricted := by
    intro v hv
    have hv' : B v = 0 := hv
    show B.compl₁₂ V.subtype V.subtype v = 0
    ext w
    simp [hv']
  refine ⟨⟨Submodule.mapQ intersection ambient V.subtype le_rfl, ?_⟩,
    ⟨Submodule.factor hle, Submodule.factor_surjective hle⟩⟩
  rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ]
  exact Submodule.mkQ_map_self _
