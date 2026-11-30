import OMAStatements.S_arxiv_2208_12762

open OMA.S_arxiv_2208_12762

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_12762.main := by
  intro S _ F T s φ hT hF
  let e := (φ.prodCongr φ).mapSubgroup
  have hjoin (P : Subgroup S) :
      φ.mapSubgroup (P ⊔ Subgroup.closure {(s : S)}) =
        φ.mapSubgroup P ⊔ Subgroup.closure {φ s} := by
    change (P ⊔ Subgroup.closure {(s : S)}).map φ.toMonoidHom = _
    rw [Subgroup.map_sup, MonoidHom.map_closure, Set.image_singleton] <;> rfl
  have hprod (P Q : Subgroup S) :
      e (P.prod Q) = (φ.mapSubgroup P).prod (φ.mapSubgroup Q) := by
    ext x
    change x ∈ (P.prod Q).map (φ.prodCongr φ).toMonoidHom ↔
      x.1 ∈ P.map φ.toMonoidHom ∧ x.2 ∈ Q.map φ.toMonoidHom
    simp only [Subgroup.mem_map_equiv, Subgroup.mem_prod] <;> rfl
  have hfixed (R : Subgroup (S × S)) :
      (φ s, φ s) ∈ e R ↔ ((s : S), (s : S)) ∈ R := by
    change (φ.prodCongr φ) ((s : S), (s : S)) ∈ R.map (φ.prodCongr φ).toMonoidHom ↔ _
    exact Subgroup.mem_map_iff_mem (f := (φ.prodCongr φ).toMonoidHom)
      (φ.prodCongr φ).injective
  have hrange (R : Subgroup (S × S)) :
      (e R).map (MonoidHom.snd S S) = φ.mapSubgroup (R.map (MonoidHom.snd S S)) := by
    change (R.map (φ.prodCongr φ).toMonoidHom).map (MonoidHom.snd S S) =
      (R.map (MonoidHom.snd S S)).map φ.toMonoidHom
    rw [Subgroup.map_map, Subgroup.map_map] <;> rfl
  constructor
  · intro P Q R
    have hF' (E : Subgroup (S × S)) :
        e E ∈ F (φ.mapSubgroup P ⊔ Subgroup.closure {φ s})
          (φ.mapSubgroup Q ⊔ Subgroup.closure {φ s}) ↔
        E ∈ F (P ⊔ Subgroup.closure {(s : S)}) (Q ⊔ Subgroup.closure {(s : S)}) := by
      rw [← hjoin P, ← hjoin Q]
      exact hF _ _ _
    have hrestrict (E : Subgroup (S × S)) :
        e (E ⊓ P.prod Q) = e E ⊓ (φ.mapSubgroup P).prod (φ.mapSubgroup Q) := by
      rw [OrderIso.map_inf, hprod]
    change centralizerGraph F (φ s) (φ.mapSubgroup P) (φ.mapSubgroup Q) (e R) ↔ _
    constructor
    · rintro ⟨hRR, E', hE', hfix, hR⟩
      obtain ⟨E, rfl⟩ := e.surjective E'
      exact ⟨(hF P Q R).mp hRR, E, (hF' E).mp hE', (hfixed E).mp hfix,
        e.injective (hR.trans (hrestrict E).symm)⟩
    · rintro ⟨hRR, E, hE, hfix, rfl⟩
      refine ⟨(hF P Q _).mpr hRR, e E, (hF' E).mpr hE, (hfixed E).mpr hfix, hrestrict E⟩
  · intro R
    change weylStabilizerGraph F T (φ s) (e R) ↔ _
    have hmem : e R ∈ F T T ↔ R ∈ F T T := by
      have h := hF T T R
      rw [hT] at h
      exact h
    have hsurj : (e R).map (MonoidHom.snd S S) = T ↔ R.map (MonoidHom.snd S S) = T := by
      rw [hrange]
      exact ⟨fun h => φ.mapSubgroup.injective (h.trans hT.symm),
        fun h => (congrArg φ.mapSubgroup h).trans hT⟩
    simp only [weylStabilizerGraph, hmem, hsurj, hfixed]
