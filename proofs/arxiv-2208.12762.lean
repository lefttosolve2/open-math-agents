import OMAStatements.S_arxiv_2208_12762

open OMA.S_arxiv_2208_12762

private lemma mapSubgroup_closure_singleton {S : Type} [Group S] (φ : MulAut S) (s : S) :
    φ.mapSubgroup (Subgroup.closure ({s} : Set S)) = Subgroup.closure ({φ s} : Set S) := by
  change (Subgroup.closure ({s} : Set S)).map (φ : S →* S) = Subgroup.closure ({φ s} : Set S)
  rw [MonoidHom.map_closure, Set.image_singleton]
  rfl

private lemma mapSubgroup_prod {S : Type} [Group S] (φ : MulAut S) (P Q : Subgroup S) :
    (φ.prodCongr φ).mapSubgroup (P.prod Q) = (φ.mapSubgroup P).prod (φ.mapSubgroup Q) := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, hEq⟩
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
  · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
    exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_12762.main := by
  intro S _ F T s φ hT hF
  set Φ : MulAut (S × S) := φ.prodCongr φ
  have hmem_ss : ∀ (E : Subgroup (S × S)),
      (φ s, φ s) ∈ Φ.mapSubgroup E ↔ ((s : S), (s : S)) ∈ E := by
    intro E
    constructor
    · rintro ⟨⟨x, y⟩, hxy, hEq⟩
      rcases Prod.mk.inj hEq with ⟨hx, hy⟩
      have hx' : x = s := φ.injective hx
      have hy' : y = s := φ.injective hy
      subst hx'; subst hy'
      exact hxy
    · intro h
      exact ⟨((s : S), (s : S)), h, rfl⟩
  constructor
  · intro P Q R
    unfold centralizerGraph
    rw [hF P Q R]
    refine and_congr Iff.rfl ?_
    have hsupP : φ.mapSubgroup P ⊔ Subgroup.closure ({φ s} : Set S) =
        φ.mapSubgroup (P ⊔ Subgroup.closure ({(s : S)} : Set S)) := by
      rw [map_sup, mapSubgroup_closure_singleton]
    have hsupQ : φ.mapSubgroup Q ⊔ Subgroup.closure ({φ s} : Set S) =
        φ.mapSubgroup (Q ⊔ Subgroup.closure ({(s : S)} : Set S)) := by
      rw [map_sup, mapSubgroup_closure_singleton]
    rw [hsupP, hsupQ, ← mapSubgroup_prod φ P Q]
    constructor
    · rintro ⟨E', hE'F, hE's, hR⟩
      let E : Subgroup (S × S) := Φ.symm.mapSubgroup E'
      have hEE' : Φ.mapSubgroup E = E' := by
        ext p
        constructor
        · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩; simpa [E, Φ] using hr
        · intro hp; exact ⟨Φ.symm p, ⟨p, hp, rfl⟩, by simp [Φ]⟩
      rw [← hEE'] at hE'F hE's hR
      refine ⟨E, (hF _ _ E).1 hE'F, (hmem_ss E).1 hE's, ?_⟩
      rw [← map_inf] at hR
      exact Φ.mapSubgroup.injective hR
    · rintro ⟨E, hEF, hEs, hR⟩
      refine ⟨Φ.mapSubgroup E, (hF _ _ E).2 hEF, (hmem_ss E).2 hEs, ?_⟩
      rw [hR, map_inf]
  · intro R
    unfold weylStabilizerGraph
    have hFT : Φ.mapSubgroup R ∈ F T T ↔ R ∈ F T T := by
      have := hF T T R
      rwa [hT] at this
    have hsnd : (Φ.mapSubgroup R).map (MonoidHom.snd S S) = T ↔ R.map (MonoidHom.snd S S) = T := by
      have hcomm : (Φ.mapSubgroup R).map (MonoidHom.snd S S) =
          φ.mapSubgroup (R.map (MonoidHom.snd S S)) := by
        ext b
        constructor
        · rintro ⟨⟨a, b'⟩, ⟨⟨x, y⟩, hxy, hEq⟩, rfl⟩
          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact ⟨y, ⟨(x, y), hxy, rfl⟩, rfl⟩
        · rintro ⟨y, ⟨⟨x, y'⟩, hxy, rfl⟩, rfl⟩
          exact ⟨(φ x, φ y'), ⟨(x, y'), hxy, rfl⟩, rfl⟩
      rw [hcomm]
      constructor
      · intro h
        rw [← hT] at h
        exact φ.mapSubgroup.injective h
      · intro h
        rw [h, hT]
    rw [hFT, hsnd, hmem_ss R]
