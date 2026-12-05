import OMAStatements.S_mo_431352
import Mathlib
open OMA.S_mo_431352

theorem OMA.solution : type_of% @OMA.S_mo_431352.main := by
  classical
  intro R G M _ _ _ _ _ _ ρ hA B hB hBi
  constructor
  · rintro ⟨A, hBA, hAst, hAi, hAt⟩
    let N : Submodule R M := Submodule.span R (A \ B)
    refine ⟨N, A \ B, ?_, ?_⟩
    · let s : Set A := {x | (x : M) ∈ B}
      have hli : LinearIndependent R (fun x : A => (x : M)) := hAi
      have htop : Submodule.span R (Set.range (fun x : A => (x : M))) = ⊤ := by simpa using hAt
      have hc := hli.isCompl_span_image htop (isCompl_compl : IsCompl s sᶜ)
      have hs : (fun x : A => (x : M)) '' s = B := by
        ext x; constructor
        · rintro ⟨y, hy, rfl⟩; exact hy
        · intro hx; exact ⟨⟨x, hBA hx⟩, hx, rfl⟩
      have hu : (fun x : A => (x : M)) '' sᶜ = A \ B := by
        ext x; constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨y.property, fun hb => hy (by exact hb)⟩
        · rintro ⟨hx, hnx⟩
          exact ⟨⟨x, hx⟩, (by simpa [s] using hnx), rfl⟩
      rw [hs, hu] at hc
      exact hc
    · refine ⟨?_, hAi.mono Set.diff_subset, rfl⟩
      intro g x hx
      exact ⟨hAst g x hx.1, fun hh => hx.2 (by simpa [← map_mul] using hB g⁻¹ (ρ g x) hh)⟩
  · rintro ⟨N, C, hcompl, hC⟩
    refine ⟨B ∪ C, Set.subset_union_left, ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · intro g x hx
      rcases hx with hx | hx
      · exact Or.inl (hB g x hx)
      · exact Or.inr (hC.1 g x hx)
    · apply hBi.union hC.2.1
      have hd : Disjoint (Submodule.span R B) (Submodule.span R C) := by
        rw [hC.2.2]
        exact hcompl.1
      simpa [Set.image_id] using hd
    · have hc : Submodule.span R B ⊔ N = ⊤ := (codisjoint_iff).1 hcompl.2
      rw [Submodule.span_union, hC.2.2]
      exact hc
