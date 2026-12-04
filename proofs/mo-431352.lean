import OMAStatements.S_mo_431352
import Mathlib

/-!
If `B ⊆ A` with `A` a stable basis, then `A \ B` is stable (since `ρ g⁻¹` undoes `ρ g` and `B` is
stable), linearly independent, and its span is a complement of `span B` by linear independence of
`A = B ∪ (A \ B)`. Conversely `B ∪ C` is a stable basis when `span C` is a complement of `span B`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_431352.main := by
  intro R G M _ _ _ _ _ _ ρ _ B hBst hBli
  constructor
  · rintro ⟨A, hBA, hAst, hAli, hAspan⟩
    have hU : B ∪ A \ B = A := Set.union_sdiff_cancel hBA
    have hli : LinearIndepOn R id (B ∪ A \ B) := by rw [hU]; exact hAli
    have hdisj := ((linearIndepOn_union_iff Set.disjoint_sdiff_right).1 hli).2.2
    rw [Set.image_id, Set.image_id] at hdisj
    have hst : OMA.S_mo_431352.Stable ρ (A \ B) := by
      intro g x hx
      refine (Set.mem_sdiff _).2 ⟨hAst g x hx.1, fun hgx => hx.2 ?_⟩
      have h1 := hBst g⁻¹ _ hgx
      have e : ρ g⁻¹ (ρ g x) = x := by
        show (ρ g⁻¹ * ρ g) x = x
        rw [← map_mul, inv_mul_cancel, map_one]
        rfl
      rwa [e] at h1
    refine ⟨Submodule.span R (A \ B), A \ B, ⟨hdisj, codisjoint_iff.mpr ?_⟩, ?_⟩
    · rw [← Submodule.span_union, hU, hAspan]
    · exact And.intro hst (And.intro (hAli.mono Set.sdiff_subset) rfl)
  · rintro ⟨N, C, hc, hCst, hCli, hCspan⟩
    refine ⟨B ∪ C, Set.subset_union_left, ?_⟩
    have hdj : Disjoint (Submodule.span R (id '' B)) (Submodule.span R (id '' C)) := by
      rw [Set.image_id, Set.image_id, hCspan]
      exact hc.disjoint
    have hst : OMA.S_mo_431352.Stable ρ (B ∪ C) := fun g x hx =>
      hx.elim (fun h => Or.inl (hBst g x h)) (fun h => Or.inr (hCst g x h))
    exact And.intro hst (And.intro (hBli.union hCli hdj)
      (by rw [Submodule.span_union, hCspan, hc.sup_eq_top]))
