import OMAReductions.R_wp_mckay_conjecture_R1

-- Step wp-mckay-conjecture.R1.H1: hypothesis H1 of reduction wp-mckay-conjecture.R1
-- Credit: @ryanchard
-- p'Count is invariant under group isomorphism (restriction along an isomorphism is an
-- equivalence of FDRep categories); a regular-type embedding G into Perm (Fin (3 |G|))
-- transports the non-normal case, and the normal case has normalizer = top.

namespace OMA.McKayIsoRC

open OMA.S_wp_mckay_conjecture
open CategoryTheory

lemma mem_of_res {G H : Type} [Group G] [Group H] (e : G ≃* H) (p : ℕ) (χ : G → ℂ)
    (hχ : ∃ V : FDRep ℂ G, Simple V ∧ V.character = χ ∧ ¬ p ∣ Module.finrank ℂ V) :
    ∃ W : FDRep ℂ H, Simple W ∧ W.character = χ ∘ e.symm ∧ ¬ p ∣ Module.finrank ℂ W := by
  obtain ⟨V, hV, rfl, hp⟩ := hχ
  refine ⟨(Action.res _ e.symm.toMonoidHom).obj V, ?_, rfl, hp⟩
  have : (Action.res (FGModuleCat ℂ) e.symm.toMonoidHom).IsEquivalence :=
    (Action.resEquiv (FGModuleCat ℂ) e.symm).isEquivalence_functor
  exact simple_obj _ V

lemma pcount_eq {G H : Type} [Group G] [Group H] (e : G ≃* H) (p : ℕ) :
    p'Count G p = p'Count H p := by
  unfold p'Count
  have hset : {χ : H → ℂ | ∃ V : FDRep ℂ H, Simple V ∧ V.character = χ ∧
      ¬ p ∣ Module.finrank ℂ V} = (fun χ => χ ∘ e.symm) ''
      {χ : G → ℂ | ∃ V : FDRep ℂ G, Simple V ∧ V.character = χ ∧
      ¬ p ∣ Module.finrank ℂ V} := by
    ext χ
    constructor
    · intro hχ
      refine ⟨χ ∘ e, mem_of_res e.symm p χ hχ, ?_⟩
      funext h
      simp
    · rintro ⟨ψ, hψ, rfl⟩
      exact mem_of_res e p ψ hψ
  rw [hset, Set.ncard_image_of_injective]
  intro a b hab
  funext g
  have := congrFun hab (e g)
  simpa using this

theorem bridge :
    (∀ (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) (p : ℕ) [Fact p.Prime] (P : Sylow p H),
      3 ≤ n → p ∣ Nat.card H → ¬ (P : Subgroup H).Normal →
      p'Count H p = p'Count (Subgroup.normalizer (P : Set H)) p) →
    (∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G),
      p'Count G p = p'Count (Subgroup.normalizer (P : Set G)) p) := by
  intro h2 G _ _ p _ P
  by_cases hN : (P : Subgroup G).Normal
  · have htop : Subgroup.normalizer ((P : Subgroup G) : Set G) = ⊤ :=
      Subgroup.normalizer_eq_top_iff.mpr hN
    exact pcount_eq (Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr htop.symm)) p
  · classical
    have := Fintype.ofFinite G
    let e0 := Fintype.equivFin (G × Fin 3)
    let φ : G →* Equiv.Perm (Fin (Fintype.card (G × Fin 3))) :=
      { toFun := fun g => e0.permCongr (Equiv.prodCongr (Equiv.mulLeft g) (Equiv.refl (Fin 3)))
        map_one' := by
          ext i
          simp [Equiv.permCongr_apply]
        map_mul' := by
          intro a b
          ext i
          simp [Equiv.permCongr_apply, mul_assoc] ; rfl }
    have hφ : Function.Injective φ := by
      intro a b hab
      have := congrArg (fun σ : Equiv.Perm (Fin (Fintype.card (G × Fin 3))) =>
        (e0.symm (σ (e0 (1, 0)))).1) hab
      simpa [φ, Equiv.permCongr_apply] using this
    let e := MonoidHom.ofInjective hφ
    let Q : Sylow p φ.range := P.mapSurjective (f := e.toMonoidHom) e.surjective
    have hQ : (Q : Subgroup φ.range) = (P : Subgroup G).map e.toMonoidHom := rfl
    have hn : 3 ≤ Fintype.card (G × Fin 3) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      have := Fintype.card_pos (α := G)
      omega
    have hdvd : p ∣ Nat.card φ.range := by
      rw [← Nat.card_congr e.toEquiv]
      by_contra hnd
      apply hN
      rcases P.isPGroup'.card_eq_or_dvd with h1 | h1
      · rw [Subgroup.card_eq_one.mp h1]
        infer_instance
      · exact absurd (h1.trans (Subgroup.card_subgroup_dvd_card _)) hnd
    have hQN : ¬ (Q : Subgroup φ.range).Normal := by
      intro h
      apply hN
      have := h.comap e.toMonoidHom
      rwa [hQ, Subgroup.comap_map_eq_self_of_injective
        (show Function.Injective e.toMonoidHom from e.injective)] at this
    have key := h2 _ φ.range p Q hn hdvd hQN
    have hnorm : Subgroup.normalizer ((Q : Subgroup φ.range) : Set φ.range) =
        (Subgroup.normalizer ((P : Subgroup G) : Set G)).map e.toMonoidHom := by
      rw [Subgroup.map_equiv_normalizer_eq, hQ]
    exact (pcount_eq e p).trans (key.trans (pcount_eq
      (((Subgroup.normalizer ((P : Subgroup G) : Set G)).equivMapOfInjective e.toMonoidHom
        e.injective).trans (MulEquiv.subgroupCongr hnorm.symm)) p).symm)

end OMA.McKayIsoRC

theorem OMA.solution : OMA.R_wp_mckay_conjecture_R1.H1 :=
  OMA.McKayIsoRC.bridge
