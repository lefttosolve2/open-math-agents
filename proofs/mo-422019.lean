import OMAStatements.S_mo_422019

open CategoryTheory OMA.S_mo_422019 in
theorem OMA.solution : type_of% @OMA.S_mo_422019.main := by
  intro C _ A B _ _ _ _
  let W : MorphismProperty C := fun _ _ f =>
    ∀ V : MorphismProperty C, IsHomotopical V → A ≤ V → B ≤ V → V f
  refine ⟨W, ⟨fun X V hV _ _ => hV.1 X, ?_⟩,
    fun _ _ _ hf V _ hA _ => hA _ hf, fun _ _ _ hf V _ _ hB => hB _ hf,
    fun V hV hA hB _ _ _ h => h V hV hA hB⟩
  intro X Y Z T f g h hfg hgh
  have aux (V : MorphismProperty C) (hv : IsHomotopical V) (hA : A ≤ V) (hB : B ≤ V) :=
    hv.2 f g h (hfg V hv hA hB) (hgh V hv hA hB)
  exact ⟨fun V hv ha hb => (aux V hv ha hb).1, fun V hv ha hb => (aux V hv ha hb).2.1,
    fun V hv ha hb => (aux V hv ha hb).2.2.1, fun V hv ha hb => (aux V hv ha hb).2.2.2⟩
