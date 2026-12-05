import OMAStatements.S_mo_460020

/-!
# Proof for MathOverflow 460020

Characterization of continuity and compact-open subbasic neighborhoods for partial maps via the
Sierpinski-style extension `partialTarget Y` on `Option Y`.
-/

namespace OMA.S_mo_460020_Proof

private lemma totalize_of_mem {X Y : Type*} {D : Set X} {f : D → Y} {x : X} (hx : x ∈ D) :
    OMA.S_mo_460020.totalize D f x = some (f ⟨x, hx⟩) := by
  unfold OMA.S_mo_460020.totalize
  exact dif_pos hx

private lemma totalize_of_notMem {X Y : Type*} {D : Set X} {f : D → Y} {x : X} (hx : x ∉ D) :
    OMA.S_mo_460020.totalize D f x = none := by
  unfold OMA.S_mo_460020.totalize
  exact dif_neg hx

end OMA.S_mo_460020_Proof

theorem OMA.solution : type_of% @OMA.S_mo_460020.main := by
  intro X Y _ _ D f
  dsimp only
  let : TopologicalSpace (Option Y) := OMA.S_mo_460020.partialTarget Y
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hcont
    refine ⟨?_, ?_⟩
    · have hU_open : IsOpen (Set.range (Option.some : Y → Option Y)) := by
        refine ⟨?_, fun hn => ?_⟩
        · have hpre : Option.some ⁻¹' Set.range (Option.some : Y → Option Y) = Set.univ := by
            ext y
            simp
          rw [hpre]
          exact isOpen_univ
        · rcases hn with ⟨y, hy⟩
          cases hy
      have hpre_eq : OMA.S_mo_460020.totalize D f ⁻¹' Set.range (Option.some : Y → Option Y) = D := by
        ext x
        by_cases hx : x ∈ D
        · simp [OMA.S_mo_460020_Proof.totalize_of_mem hx, hx]
        · simp [OMA.S_mo_460020_Proof.totalize_of_notMem hx, hx]
      rw [← hpre_eq]
      exact hcont.isOpen_preimage _ hU_open
    · rw [continuous_def]
      intro V hV
      have hU_open : IsOpen (Option.some '' V) := by
        refine ⟨?_, fun hn => ?_⟩
        · rw [Set.preimage_image_eq V (Option.some_injective Y)]
          exact hV
        · rcases hn with ⟨y, _, hy⟩
          cases hy
      have hpre_V : f ⁻¹' V = Subtype.val ⁻¹' (OMA.S_mo_460020.totalize D f ⁻¹' (Option.some '' V)) := by
        ext ⟨x, hx⟩
        simp [OMA.S_mo_460020_Proof.totalize_of_mem hx]
      rw [hpre_V]
      exact (hcont.isOpen_preimage _ hU_open).preimage continuous_subtype_val
  · rintro ⟨hD, hf⟩
    rw [continuous_def]
    intro U hU
    by_cases hn : none ∈ U
    · have huniv : U = Set.univ := hU.2 hn
      rw [huniv, Set.preimage_univ]
      exact isOpen_univ
    · have hpre : IsOpen (f ⁻¹' (Option.some ⁻¹' U)) := hf.isOpen_preimage _ hU.1
      rw [isOpen_induced_iff] at hpre
      rcases hpre with ⟨W, hW, hWD⟩
      have heq : OMA.S_mo_460020.totalize D f ⁻¹' U = D ∩ W := by
        ext x
        by_cases hx : x ∈ D
        · have hmem : x ∈ W ↔ f ⟨x, hx⟩ ∈ Option.some ⁻¹' U := by
            have := Set.ext_iff.mp hWD ⟨x, hx⟩
            simpa using this
          simp [OMA.S_mo_460020_Proof.totalize_of_mem hx, hx, hmem]
        · simp [OMA.S_mo_460020_Proof.totalize_of_notMem hx, hx, hn]
      rw [heq]
      exact hD.inter hW
  · intro K _ U hU
    by_cases hn : none ∈ U
    · have huniv : U = Set.univ := hU.2 hn
      subst huniv
      simp
    · constructor
      · intro hsub
        right
        intro x hxK
        have hmem : OMA.S_mo_460020.totalize D f x ∈ U := hsub ⟨x, hxK, rfl⟩
        by_cases hxD : x ∈ D
        · rw [OMA.S_mo_460020_Proof.totalize_of_mem hxD] at hmem
          exact ⟨hxD, hmem⟩
        · rw [OMA.S_mo_460020_Proof.totalize_of_notMem hxD] at hmem
          exact False.elim (hn hmem)
      · rintro (rfl | h)
        · exact Set.subset_univ _
        · rintro _ ⟨x, hxK, rfl⟩
          obtain ⟨hxD, hfx⟩ := h x hxK
          rw [OMA.S_mo_460020_Proof.totalize_of_mem hxD]
          exact hfx
