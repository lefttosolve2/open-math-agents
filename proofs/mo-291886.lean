import OMAStatements.S_mo_291886

open OMA.S_mo_291886

theorem OMA.solution : type_of% @OMA.S_mo_291886.main := by
  intro n G _
  have hsound : ∀ f ∈ coveringLabelings G,
      ∃ C : SimpleGraph (Set.range f),
        (∀ x y, C.Adj x y ↔ quotientAdj G f x.val y.val) ∧
        IsCover G C (fun a => ⟨f a, ⟨a, rfl⟩⟩) ∧ ¬ Function.Injective f := by
    intro f hf
    rcases (Finset.mem_filter.mp hf).2 with ⟨⟨a, b, hab, heq⟩, hproper, hlocal⟩
    let C : SimpleGraph (Set.range f) :=
      { Adj := fun x y => quotientAdj G f x.val y.val
        symm := ⟨by
          rintro x y ⟨s, t, hst, hs, ht⟩
          exact ⟨t, s, G.adj_symm hst, ht, hs⟩⟩
        loopless := ⟨by
          rintro x ⟨s, t, hst, hs, ht⟩
          exact hproper s t hst (hs.trans ht.symm)⟩ }
    refine ⟨C, fun _ _ => Iff.rfl, ⟨?_, ?_, ?_⟩, fun hinj => hab (hinj heq)⟩
    · rintro ⟨x, a, rfl⟩
      exact ⟨a, rfl⟩
    · intro a b hab
      exact ⟨a, b, hab, rfl, rfl⟩
    · intro a y hy
      obtain ⟨w, hw, he, hu⟩ := hlocal a y.val hy
      exact ⟨w, hw, Subtype.ext he, fun t ht hty => hu t ht (congrArg Subtype.val hty)⟩
  refine ⟨hsound, ?_⟩
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨C, _, hcover, hn⟩ := hsound f hf
    refine ⟨Set.range f, C, _, hcover, ?_⟩
    exact fun h => hn fun a b hab => h (Subtype.ext hab)
  · rintro ⟨V, C, f, ⟨hs, he, hlocal⟩, hn⟩
    classical
    let rep : V → Fin n := Function.surjInv hs
    have hrep : Function.Injective rep := (Function.rightInverse_surjInv hs).injective
    let g : Fin n → Fin n := rep ∘ f
    refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hn
      exact ⟨a, b, hne, congrArg rep hab⟩
    · intro a b hab hg
      exact C.irrefl (hrep hg ▸ he a b hab)
    · intro a y hy
      obtain ⟨s, t, hst, hsa, hty⟩ := hy
      have hc : C.Adj (f a) (f t) := hrep hsa ▸ he s t hst
      obtain ⟨w, hw, hwf, hu⟩ := hlocal a (f t) hc
      refine ⟨w, hw, (congrArg rep hwf).trans hty, ?_⟩
      intro p hp hpy
      exact hu p hp (hrep (hpy.trans hty.symm))
