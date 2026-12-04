import OMAReductions.R_wp_mckay_conjecture_R1

open CategoryTheory OMA.S_wp_mckay_conjecture

namespace OMA_McKay_H1

private lemma p'Count_congr {G H : Type} [Group G] [Group H] (e : G ≃* H) (p : ℕ) :
    p'Count G p = p'Count H p := by
  unfold p'Count
  let f : (H → ℂ) → (G → ℂ) := fun ψ g => ψ (e g)
  have hf_inj : Function.Injective f := by
    intro ψ₁ ψ₂ h
    funext x
    have := congrFun h (e.symm x)
    simpa [f] using this
  let E : FDRep ℂ H ≌ FDRep ℂ G := Action.resEquiv (FGModuleCat.{0} ℂ) e
  have hEq :
      {χ : G → ℂ | ∃ V : FDRep ℂ G, Simple V ∧ V.character = χ ∧ ¬ p ∣ Module.finrank ℂ V} =
      f '' {ψ : H → ℂ | ∃ W : FDRep ℂ H, Simple W ∧ W.character = ψ ∧ ¬ p ∣ Module.finrank ℂ W} := by
    ext χ
    constructor
    · rintro ⟨V, hV_simp, rfl, hV_dim⟩
      let W : FDRep ℂ H := E.inverse.obj V
      have hW_simp : Simple W := (simple_obj_iff E.inverse V).mpr hV_simp
      refine ⟨W.character, ⟨W, hW_simp, rfl, hV_dim⟩, ?_⟩
      funext g
      change LinearMap.trace ℂ V (V.ρ (e.symm (e g))) = LinearMap.trace ℂ V (V.ρ g)
      simp
    · rintro ⟨ψ, ⟨W, hW_simp, rfl, hW_dim⟩, rfl⟩
      let V : FDRep ℂ G := E.functor.obj W
      have hV_simp : Simple V := (simple_obj_iff E.functor W).mpr hW_simp
      exact ⟨V, hV_simp, rfl, hW_dim⟩
  rw [hEq, Set.ncard_image_of_injective _ hf_inj]

private noncomputable def mapSylow {G H : Type} [Group G] [Group H] (e : G ≃* H) (p : ℕ)
    (P : Sylow p G) : Sylow p H where
  toSubgroup := (P : Subgroup G).map e.toMonoidHom
  isPGroup' := P.isPGroup'.map e.toMonoidHom
  is_maximal' := by
    intro Q hQ hPQ
    apply le_antisymm _ hPQ
    intro x hxQ
    have hcomap_p : IsPGroup p (Q.comap e.toMonoidHom) :=
      hQ.of_injective
        ({ toFun := fun a => ⟨e a.1, a.2⟩
           map_one' := Subtype.ext (map_one e)
           map_mul' := fun a b => Subtype.ext (map_mul e a.1 b.1) } :
          (Q.comap e.toMonoidHom) →* Q)
        (fun a b hab => Subtype.ext (e.injective (congrArg Subtype.val hab)))
    have hP_le : (P : Subgroup G) ≤ Q.comap e.toMonoidHom := by
      intro g hg
      exact hPQ ⟨g, hg, rfl⟩
    have hle := P.is_maximal' hcomap_p hP_le
    exact ⟨e.symm x, hle ▸ (by simpa using hxQ), by simp⟩

private lemma normalizer_map_eq {G H : Type} [Group G] [Group H] (e : G ≃* H)
    (K : Subgroup G) :
    Subgroup.normalizer ((K.map e.toMonoidHom : Subgroup H) : Set H) =
    (Subgroup.normalizer (K : Set G)).map e.toMonoidHom := by
  ext y
  simp only [Subgroup.mem_normalizer_iff, Subgroup.mem_map, SetLike.mem_coe,
    MulEquiv.coe_toMonoidHom]
  constructor
  · intro hy
    refine ⟨e.symm y, ?_, by simp⟩
    intro g
    have h := hy (e g)
    constructor
    · intro hg
      have h1 : e (e.symm y * g * (e.symm y)⁻¹) ∈ K.map e.toMonoidHom := by
        have : e (e.symm y * g * (e.symm y)⁻¹) = y * e g * y⁻¹ := by simp
        rw [this]
        exact h.mp ⟨g, hg, rfl⟩
      rcases h1 with ⟨g', hg', heq⟩
      exact e.injective heq ▸ hg'
    · intro hconj
      have h1 : e g ∈ K.map e.toMonoidHom := by
        apply h.mpr
        refine ⟨e.symm y * g * (e.symm y)⁻¹, hconj, ?_⟩
        simp
      rcases h1 with ⟨g', hg', heq⟩
      exact e.injective heq ▸ hg'
  · rintro ⟨x, hx, rfl⟩ z
    have h := hx (e.symm z)
    constructor
    · rintro ⟨g, hg, rfl⟩
      have h1 : x * g * x⁻¹ ∈ K := (hx g).mp hg
      refine ⟨x * g * x⁻¹, h1, ?_⟩
      simp
    · rintro ⟨g, hg, hconj⟩
      have hge : g = x * e.symm z * x⁻¹ := by
        apply e.injective
        rw [hconj, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
      rw [hge] at hg
      exact ⟨e.symm z, h.mpr hg, by simp⟩

private lemma comm_of_card_le_two {G : Type} [Group G] [Finite G] (hcard : Nat.card G ≤ 2)
    (a b : G) : a * b = b * a := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  have hfc : Fintype.card G ≤ 2 := by simpa [Nat.card_eq_fintype_card] using hcard
  by_cases ha : a = 1
  · subst ha; simp
  · by_cases hb : b = 1
    · subst hb; simp
    · have hab : a = b := by
        by_contra hne
        have hsub : ({1, a, b} : Finset G).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
          simp [Ne.symm ha, Ne.symm hb]
        have hle := Finset.card_le_univ ({1, a, b} : Finset G)
        omega
      subst hab; rfl

end OMA_McKay_H1

theorem OMA.solution : OMA.R_wp_mckay_conjecture_R1.H1 := by
  open OMA_McKay_H1 in
  intro hcore G _ _ p _ P
  by_cases hnorm : (P : Subgroup G).Normal
  · have htop : Subgroup.normalizer (P : Set G) = ⊤ :=
      Subgroup.normalizer_eq_top_iff.mpr hnorm
    let e : (Subgroup.normalizer (P : Set G)) ≃* G :=
      (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
    exact (p'Count_congr e p).symm
  · have hcard3 : 3 ≤ Nat.card G := by
      by_contra hlt
      have hle2 : Nat.card G ≤ 2 := by omega
      apply hnorm
      constructor
      intro n hn g
      have hcomm : g * n = n * g := comm_of_card_le_two hle2 g n
      rw [hcomm, mul_inv_cancel_right]
      exact hn
    have hp_dvd : p ∣ Nat.card G := by
      by_contra hndvd
      obtain ⟨k, hk⟩ := P.isPGroup'.exists_card_eq
      have hdvd : Nat.card P ∣ Nat.card G := Subgroup.card_subgroup_dvd_card (P : Subgroup G)
      rw [hk] at hdvd
      have hk0 : k = 0 := by
        by_contra hk_ne
        exact hndvd ((dvd_pow_self p hk_ne).trans hdvd)
      rw [hk0, pow_zero] at hk
      have hbot : (P : Subgroup G) = ⊥ := by
        ext x
        simp only [Subgroup.mem_bot]
        constructor
        · intro hx
          have hsub : Subsingleton P := Finite.card_le_one_iff_subsingleton.mp (by omega)
          have heq : (⟨x, hx⟩ : P) = 1 := Subsingleton.elim _ _
          exact congrArg Subtype.val heq
        · rintro rfl
          exact (P : Subgroup G).one_mem
      apply hnorm
      rw [hbot]
      infer_instance
    set n : ℕ := Nat.card G
    have eqv : G ≃ Fin n := (Finite.equivFin G)
    let conjIso : Equiv.Perm G ≃* Equiv.Perm (Fin n) :=
      { toFun := fun σ => eqv.symm.trans (σ.trans eqv)
        invFun := fun τ => eqv.trans (τ.trans eqv.symm)
        left_inv := fun σ => by ext x; simp
        right_inv := fun τ => by ext i; simp
        map_mul' := fun σ₁ σ₂ => by ext i; simp }
    let emb : G →* Equiv.Perm (Fin n) :=
      conjIso.toMonoidHom.comp (MulAction.toPermHom G G)
    have hemb_inj : Function.Injective emb := by
      intro a b hab
      have h1 : MulAction.toPermHom G G a = MulAction.toPermHom G G b :=
        conjIso.injective hab
      have h2 := Equiv.ext_iff.mp h1 1
      simpa using h2
    let H : Subgroup (Equiv.Perm (Fin n)) := emb.range
    let e : G ≃* H := MulEquiv.ofBijective emb.rangeRestrict
      ⟨fun a b h => hemb_inj (congrArg Subtype.val h), emb.rangeRestrict_surjective⟩
    let P' : Sylow p H := mapSylow e p P
    have hcardH : Nat.card H = Nat.card G := Nat.card_congr e.symm.toEquiv
    have hp_dvdH : p ∣ Nat.card H := hcardH.symm ▸ hp_dvd
    have hnotnorm' : ¬ (P' : Subgroup H).Normal := by
      intro hN'
      apply hnorm
      constructor
      intro x hx g
      have hmem : e g * e x * (e g)⁻¹ ∈ (P' : Subgroup H) :=
        hN'.conj_mem (e x) ⟨x, hx, rfl⟩ (e g)
      rcases hmem with ⟨y, hy, heq⟩
      have hxy : y = g * x * g⁻¹ := by
        apply e.injective
        change e.toMonoidHom y = e (g * x * g⁻¹)
        rw [heq, map_mul, map_mul, map_inv]
      exact hxy ▸ hy
    have hH := hcore n H p P' hcard3 hp_dvdH hnotnorm'
    have hG_H : p'Count G p = p'Count H p := p'Count_congr e p
    have hN_eq : Subgroup.normalizer (P' : Set H) =
        (Subgroup.normalizer (P : Set G)).map e.toMonoidHom :=
      normalizer_map_eq e (P : Subgroup G)
    let eN : Subgroup.normalizer (P : Set G) ≃* Subgroup.normalizer (P' : Set H) :=
      (e.subgroupMap (Subgroup.normalizer (P : Set G))).trans (MulEquiv.subgroupCongr hN_eq.symm)
    have hNG_NH : p'Count (Subgroup.normalizer (P : Set G)) p =
        p'Count (Subgroup.normalizer (P' : Set H)) p := p'Count_congr eN p
    rw [hG_H, hH, hNG_NH]
