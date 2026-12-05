import OMAStatements.S_arxiv_2208_12762
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2208_12762.main := by
  intro S _ F T s φ hT hF
  have hsup : ∀ P : Subgroup S, φ.mapSubgroup P ⊔ Subgroup.closure {φ (s : S)} =
      φ.mapSubgroup (P ⊔ Subgroup.closure {(s : S)}) := by
    intro P
    rw [map_sup]
    congr 1
    rw [MulEquiv.coe_mapSubgroup, MonoidHom.map_closure, Set.image_singleton]
    rfl
  have hprod : ∀ P Q : Subgroup S, (φ.mapSubgroup P).prod (φ.mapSubgroup Q) =
      (φ.prodCongr φ).mapSubgroup (P.prod Q) := by
    intro P Q
    ext ⟨a, b⟩
    simp only [MulEquiv.coe_mapSubgroup, Subgroup.mem_prod, Subgroup.mem_map_equiv]
    exact Iff.rfl
  have hmem : ∀ E : Subgroup (S × S), ((φ (s : S), φ (s : S)) ∈ (φ.prodCongr φ).mapSubgroup E) ↔
      ((s : S), (s : S)) ∈ E := by
    intro E
    rw [MulEquiv.coe_mapSubgroup, Subgroup.mem_map_equiv]
    have h0 : (φ.prodCongr φ).symm (φ (s : S), φ (s : S)) = ((s : S), (s : S)) :=
      Prod.ext (φ.symm_apply_apply _) (φ.symm_apply_apply _)
    rw [h0]
  constructor
  · intro P Q R
    unfold OMA.S_arxiv_2208_12762.centralizerGraph
    rw [hF P Q R]
    refine and_congr Iff.rfl ?_
    constructor
    · rintro ⟨E', hE', hs, hR⟩
      obtain ⟨E, rfl⟩ := (φ.prodCongr φ).mapSubgroup.surjective E'
      rw [hsup, hsup, hF] at hE'
      rw [hmem] at hs
      rw [hprod, ← map_inf (φ.prodCongr φ).mapSubgroup,
        (φ.prodCongr φ).mapSubgroup.injective.eq_iff] at hR
      exact ⟨E, hE', hs, hR⟩
    · rintro ⟨E, hE, hs, hR⟩
      refine ⟨(φ.prodCongr φ).mapSubgroup E, ?_, ?_, ?_⟩
      · rw [hsup, hsup, hF]; exact hE
      · rw [hmem]; exact hs
      · rw [hprod, ← map_inf (φ.prodCongr φ).mapSubgroup, hR]
  · intro R
    unfold OMA.S_arxiv_2208_12762.weylStabilizerGraph
    have h1 : (φ.prodCongr φ).mapSubgroup R ∈ F T T ↔ R ∈ F T T := by
      have := hF T T R
      rwa [hT] at this
    have h2 : ((φ.prodCongr φ).mapSubgroup R).map (MonoidHom.snd S S) = T ↔
        R.map (MonoidHom.snd S S) = T := by
      have h3 : ((φ.prodCongr φ).mapSubgroup R).map (MonoidHom.snd S S) =
          φ.mapSubgroup (R.map (MonoidHom.snd S S)) := by
        rw [MulEquiv.coe_mapSubgroup, MulEquiv.coe_mapSubgroup, Subgroup.map_map,
          Subgroup.map_map]
        exact congrArg (fun f => Subgroup.map f R) (MonoidHom.ext fun _ => rfl)
      rw [h3]
      constructor
      · intro h
        apply φ.mapSubgroup.injective
        rw [h, hT]
      · intro h
        rw [h, hT]
    rw [h1, h2, hmem]
