import OMAStatements.S_mo_412219

-- Problem: Is $E(G)$ recursively presented for finitely presented $G$?
-- Upstream: formal-conjectures statements/mo-412219.lean:0 (declaration OMA.S_mo_412219.main)
-- Credit: @isaiahadams7 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_412219

theorem OMA.solution : type_of% @OMA.S_mo_412219.main := by
  intro G _
  refine ⟨?_, ?_, ?_⟩
  · intro _
    infer_instance
  · intro hG
    obtain ⟨S, hS⟩ := hG.out
    let c : G →* (G → G) :=
      { toFun := fun g _ => g, map_one' := rfl, map_mul' := fun _ _ => rfl }
    have hE : E G = Subgroup.closure ((c '' (S : Set G)) ∪ {fun x : G => x}) := by
      unfold E
      rw [Subgroup.closure_union, Subgroup.closure_union]
      congr 1
      rw [← MonoidHom.map_closure, hS, ← MonoidHom.range_eq_map]
      exact Subgroup.closure_eq c.range
    rw [Group.fg_iff_subgroup_fg, hE]
    exact (Subgroup.fg_iff _).2 ⟨_, rfl, ((S.finite_toSet).image c).union (Set.finite_singleton _)⟩
  · intro hG f hf
    have : ∃ x, (f : G → G) x ≠ 1 := by
      by_contra h
      push Not at h
      exact hf (Subtype.ext (funext h))
    obtain ⟨x, hx⟩ := this
    obtain ⟨M, hMn, hMf, hxM⟩ := hG _ hx
    let φ : E G →* G := (Pi.evalMonoidHom (fun _ : G => G) x).comp (E G).subtype
    refine ⟨M.comap φ, hMn.comap φ, ?_, hxM⟩
    exact ⟨by
      rw [Subgroup.index_comap]
      exact ne_zero_of_dvd_ne_zero hMf.index_ne_zero (Subgroup.relIndex_dvd_index_of_normal M _)⟩
