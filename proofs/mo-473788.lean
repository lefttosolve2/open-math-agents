import OMAStatements.S_mo_473788

open CategoryTheory CategoryTheory.Limits OMA.S_mo_473788

theorem OMA.solution : type_of% @OMA.S_mo_473788.main := by
  intro I J _ _ X Y _ _ c d hc hd
  let e := boxCocone c d
  have hx := isColimitOfPreserves (forget TopCat) hc
  have hy := isColimitOfPreserves (forget TopCat) hd
  have hset : IsColimit ((forget TopCat).mapCocone e) := by
    apply Types.FilteredColimit.isColimitOf
    · intro p
      obtain ⟨i, a, ha⟩ := Types.jointly_surjective_of_isColimit hx p.1
      obtain ⟨j, b, hb⟩ := Types.jointly_surjective_of_isColimit hy p.2
      exact ⟨(i, j), (a, b), Prod.ext ha.symm hb.symm⟩
    · intro i j a b hab
      obtain ⟨k, f, g, h⟩ := (Types.FilteredColimit.isColimit_eq_iff _ hx).mp
        (congrArg Prod.fst hab)
      obtain ⟨l, r, s, t⟩ := (Types.FilteredColimit.isColimit_eq_iff _ hy).mp
        (congrArg Prod.snd hab)
      exact ⟨(k,l), (f,r), (g,s), Prod.ext h t⟩
  have rect (W : Set (c.pt × d.pt)) : IsOpen W ↔
      ∀ x y, (x, y) ∈ W → ∃ U V, stageOpen c U ∧ stageOpen d V ∧
        x ∈ U ∧ y ∈ V ∧ U ×ˢ V ⊆ W := by
    rw [isOpen_prod_iff]
    simp only [stageOpen, ← TopCat.isOpen_iff_of_isColimit c hc,
      ← TopCat.isOpen_iff_of_isColimit d hd]
  have iffTest : Nonempty (IsColimit e) ↔ rectangleTest c d := by
    constructor
    · rintro ⟨he⟩ W hW
      exact (rect W).1 ((TopCat.isOpen_iff_of_isColimit e he W).2 (fun s ↦ hW s.1 s.2))
    · intro ht
      apply (TopCat.nonempty_isColimit_iff_eq_coinduced e hset).2
      apply TopologicalSpace.ext
      funext W
      apply propext
      rw [isOpen_iSup_iff]
      exact ⟨fun ho s ↦ (e.ι.app s).hom.continuous.isOpen_preimage W ho,
        fun ho ↦ (rect W).2 (ht W (fun i j ↦ ho (i,j)))⟩
  refine ⟨iffTest, ?_⟩
  rintro ⟨i,s,hs⟩ ⟨j,t,ht⟩
  apply iffTest.2
  intro W hW
  apply (rect W).1
  have heq : (s.prodMap t) ⁻¹' (Prod.map (c.ι.app i) (d.ι.app j) ⁻¹' W) = W := by
    apply Set.ext
    rintro ⟨a, b⟩
    change (c.ι.app i (s a), d.ι.app j (t b)) ∈ W ↔ (a, b) ∈ W
    rw [hs a, ht b]
  rw [← heq]
  exact (s.prodMap t).continuous.isOpen_preimage _ (hW i j)
