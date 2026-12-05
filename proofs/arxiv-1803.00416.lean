import OMAStatements.S_arxiv_1803_00416

open OMA.S_arxiv_1803_00416

private lemma generatorsCommute {V : Type} {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) : Commute (generator G u) (generator G v) := by
  have hr := PresentedGroup.one_of_mem
    (show FreeGroup.of u * FreeGroup.of v * (FreeGroup.of v * FreeGroup.of u)⁻¹ ∈ relations G
      from ⟨u, v, h, rfl⟩)
  exact eq_of_mul_inv_eq_one (by simpa [generator, PresentedGroup.of] using hr)

private def artinLift {V : Type} {G : SimpleGraph V} {A : Type} [Group A]
    (f : V → A) (hf : ∀ u v, G.Adj u v → Commute (f u) (f v)) : ArtinGroup G →* A :=
  PresentedGroup.toGroup (f := f) fun _ ⟨u, v, h, e⟩ ↦ by
    rw [e]
    simp [map_mul, (hf u v h).eq]

private lemma artinLift_generator {V : Type} {G : SimpleGraph V} {A : Type} [Group A]
    (f : V → A) (hf : ∀ u v, G.Adj u v → Commute (f u) (f v)) (v : V) :
    artinLift f hf (generator G v) = f v :=
  PresentedGroup.toGroup.of _

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_00416.main := by
  intro V W G H f
  classical
  let i : ArtinGroup G →* ArtinGroup H := artinLift (fun v ↦ generator H (f v))
    (fun u v h ↦ generatorsCommute (f.map_adj_iff.mpr h))
  let back (w : W) : ArtinGroup G :=
    if h : ∃ v, f v = w then generator G (Classical.choose h) else 1
  have hback (v : V) : back (f v) = generator G v := by
    have h : ∃ u, f u = f v := ⟨v, rfl⟩
    simp only [back, dif_pos h, f.injective (Classical.choose_spec h)]
  let p : ArtinGroup H →* ArtinGroup G := artinLift back (fun u v huv ↦ by
    by_cases hu : ∃ x, f x = u
    · by_cases hv : ∃ x, f x = v
      · obtain ⟨x, rfl⟩ := hu
        obtain ⟨y, rfl⟩ := hv
        simpa only [hback] using generatorsCommute (f.map_adj_iff.mp huv)
      · simp [back, hv]
    · simp [back, hu])
  have hpi : p.comp i = MonoidHom.id (ArtinGroup G) := by
    apply PresentedGroup.ext
    intro v
    change p (i (generator G v)) = generator G v
    simp only [p, i, artinLift_generator, hback]
  have hi : Function.Injective i :=
    (show Function.LeftInverse p i from fun x ↦ DFunLike.congr_fun hpi x).injective
  let lift (a : ExtensionVertex G) : ExtensionVertex H := ⟨i a.val, by
    obtain ⟨v, g, hg⟩ := a.property
    exact ⟨f v, i g, by simp [hg, i, artinLift_generator]⟩⟩
  have hlift : Function.Injective lift := fun a b h ↦
    Subtype.ext (hi (congrArg Subtype.val h))
  refine ⟨{ toFun := lift, inj' := hlift, map_rel_iff' := ?_ }⟩
  intro a b
  change (lift a ≠ lift b ∧ Commute (i a.val) (i b.val)) ↔
    (a ≠ b ∧ Commute a.val b.val)
  exact ⟨fun h ↦ ⟨fun heq ↦ h.1 (congrArg lift heq),
    hi (by simpa only [map_mul] using h.2.eq)⟩,
    fun h ↦ ⟨hlift.ne h.1, h.2.map i⟩⟩
