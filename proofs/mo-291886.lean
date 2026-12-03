import OMAStatements.S_mo_291886

-- Credit: @Oceanswave

/-!
Every labeling `f ∈ coveringLabelings G` separates adjacent vertices of `G`, so `quotientAdj G f`
defines a simple graph `C` on `Set.range f`, and the neighbor-lifting condition makes
`a ↦ ⟨f a, ⟨a, rfl⟩⟩` a non-injective graph covering `G → C`. Conversely, given any non-injective
covering `f : Fin n → V` onto a simple graph `C`, choosing a right inverse `s : V → Fin n` of the
surjection `f` yields a labeling `g = s ∘ f : Fin n → Fin n` in `coveringLabelings G`.
-/

open OMA.S_mo_291886

theorem OMA.solution : type_of% @OMA.S_mo_291886.main := by
  intro n G _
  have hpart1 : ∀ f ∈ coveringLabelings G,
      ∃ C : SimpleGraph (Set.range f),
        (∀ x y, C.Adj x y ↔ quotientAdj G f x.val y.val) ∧
        IsCover G C (fun a => ⟨f a, ⟨a, rfl⟩⟩) ∧ ¬ Function.Injective f := by
    intro f hf
    obtain ⟨_, hcoll, hsep, hlift⟩ := Finset.mem_filter.mp hf
    let C : SimpleGraph (Set.range f) :=
      { Adj := fun x y => quotientAdj G f x.val y.val
        symm := ⟨fun _ _ ⟨a, b, hab, ha, hb⟩ => ⟨b, a, G.adj_symm hab, hb, ha⟩⟩
        loopless := ⟨fun _ ⟨a, b, hab, ha, hb⟩ => hsep a b hab (ha.trans hb.symm)⟩ }
    refine ⟨C, fun _ _ => Iff.rfl, ⟨?_, ?_, ?_⟩, ?_⟩
    · rintro ⟨y, a, rfl⟩
      exact ⟨a, rfl⟩
    · intro a b hab
      exact ⟨a, b, hab, rfl, rfl⟩
    · intro a y hxy
      obtain ⟨w, haw, hfw, huniq⟩ := hlift a y.val hxy
      exact ⟨w, haw, Subtype.ext hfw, fun t hat hft => huniq t hat (congrArg Subtype.val hft)⟩
    · intro hinj
      obtain ⟨a, b, hab, hfab⟩ := hcoll
      exact hab (hinj hfab)
  refine ⟨hpart1, ?_⟩
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨C, _, hcov, hni⟩ := hpart1 f hf
    refine ⟨Set.range f, C, fun a => ⟨f a, ⟨a, rfl⟩⟩, hcov, ?_⟩
    intro hinj
    apply hni
    intro a b hab
    exact hinj (Subtype.ext hab)
  · rintro ⟨V, C, f, ⟨hsurj, hadj, hlift⟩, hni⟩
    let s : V → Fin n := fun v => Classical.choose (hsurj v)
    have hs : ∀ v, f (s v) = v := fun v => Classical.choose_spec (hsurj v)
    have hs_inj : Function.Injective s := by
      intro u v huv
      rw [← hs u, ← hs v, huv]
    let g : Fin n → Fin n := fun a => s (f a)
    refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩⟩
    · by_contra h
      push Not at h
      apply hni
      intro a b hab
      by_contra hne
      exact h a b hne (congrArg s hab)
    · intro a b hab hgab
      exact C.ne_of_adj (hadj a b hab) (hs_inj hgab)
    · rintro a y ⟨u, v, huv, hu, hv⟩
      have hfua : f u = f a := hs_inj hu
      have hcadj : C.Adj (f a) (f v) := hfua ▸ hadj u v huv
      obtain ⟨w, haw, hfw, huniq⟩ := hlift a (f v) hcadj
      refine ⟨w, haw, ?_, ?_⟩
      · show s (f w) = y
        rw [hfw]
        exact hv
      · intro t hat hgt
        have hftv : f t = f v := hs_inj (hgt.trans hv.symm)
        exact huniq t hat hftv
