import OMAStatements.S_mo_32173

open CategoryTheory CategoryTheory.Limits

universe u

namespace OMA.S_mo_32173

/-! ## Step 1: Small abelian category `SmallVec` of `ZMod 2`-vector spaces of dimension ≤ 𝔠 -/

private abbrev U : Type u := ULift.{u} (ℕ → Bool)

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private structure SmallVec : Type u where
  carrier : Set U.{u}

private noncomputable def toMod (S : SmallVec.{u}) : ModuleCat.{u} (ZMod 2) :=
  ModuleCat.of (ZMod 2) (S.carrier →₀ ZMod 2)

private noncomputable instance : SmallCategory SmallVec.{u} where
  Hom S T := toMod S ⟶ toMod T
  id S := 𝟙 (toMod S)
  comp f g := f ≫ g

private noncomputable instance : Preadditive SmallVec.{u} where
  homGroup S T := inferInstanceAs (AddCommGroup (toMod S ⟶ toMod T))
  add_comp _ _ _ f f' g := Preadditive.add_comp (C := ModuleCat.{u} (ZMod 2)) _ _ _ f f' g
  comp_add _ _ _ f g g' := Preadditive.comp_add (C := ModuleCat.{u} (ZMod 2)) _ _ _ f g g'

private lemma U_infinite : Infinite U.{u} := by
  refine Infinite.of_injective (fun n : ℕ => ULift.up (fun k : ℕ => decide (k = n))) ?_
  intro m n h
  have h1 := congrFun (congrArg ULift.down h) m
  simp at h1
  exact h1

private lemma emb_sum_U : Nonempty ((U.{u} ⊕ U.{u}) ↪ U.{u}) := by
  refine ⟨⟨fun x => match x with
      | Sum.inl ⟨f⟩ => ULift.up (fun n => match n with | 0 => false | k + 1 => f k)
      | Sum.inr ⟨f⟩ => ULift.up (fun n => match n with | 0 => true | k + 1 => f k), ?_⟩⟩
  rintro (⟨f⟩ | ⟨f⟩) (⟨g⟩ | ⟨g⟩) h
  · congr 1; apply ULift.ext; funext k
    have := congrFun (congrArg ULift.down h) (k + 1)
    simpa using this
  · have := congrFun (congrArg ULift.down h) 0
    simp at this
  · have := congrFun (congrArg ULift.down h) 0
    simp at this
  · congr 1; apply ULift.ext; funext k
    have := congrFun (congrArg ULift.down h) (k + 1)
    simpa using this

private lemma zmod2_ne_zero_eq_one {c : ZMod 2} (hc : c ≠ 0) : c = 1 := by
  fin_cases c
  · exact absurd rfl hc
  · rfl

private lemma emb_finsupp_U (S : Set U.{u}) : Nonempty ((S →₀ ZMod 2) ↪ U.{u}) := by
  have h1 : (S →₀ ZMod 2) ↪ Finset U.{u} :=
    ⟨fun f => f.support.map ⟨Subtype.val, Subtype.val_injective⟩, by
      intro f g h
      ext s
      have hsupp : f.support = g.support := by
        ext x
        have hx := Finset.ext_iff.mp h x.1
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx
        constructor
        · intro hxf
          rcases hx.mp ⟨x, hxf, rfl⟩ with ⟨y, hyg, hyx⟩
          exact Subtype.ext hyx ▸ hyg
        · intro hxg
          rcases hx.mpr ⟨x, hxg, rfl⟩ with ⟨y, hyf, hyx⟩
          exact Subtype.ext hyx ▸ hyf
      by_cases hf : f s = 0
      · have hs : s ∉ g.support := hsupp ▸ (Finsupp.notMem_support_iff.mpr hf)
        rw [hf, Finsupp.notMem_support_iff.mp hs]
      · have hs : s ∈ g.support := hsupp ▸ (Finsupp.mem_support_iff.mpr hf)
        rw [zmod2_ne_zero_eq_one hf, zmod2_ne_zero_eq_one (Finsupp.mem_support_iff.mp hs)]⟩
  have : Infinite U.{u} := U_infinite
  have hcard : Cardinal.mk (Finset U.{u}) ≤ Cardinal.mk U.{u} := by
    rw [Cardinal.mk_finset_of_infinite]
  obtain ⟨h2⟩ := (Cardinal.le_def _ _).mp hcard
  exact ⟨h1.trans h2⟩

private lemma exists_smallVec_iso.{v} {M : Type v} [AddCommGroup M] [Module (ZMod 2) M]
    (hemb : Nonempty (M ↪ U.{u})) :
    ∃ (S : SmallVec.{u}), Nonempty ((S.carrier →₀ ZMod 2) ≃ₗ[ZMod 2] M) := by
  rcases hemb with ⟨eM⟩
  let b := Module.Basis.ofVectorSpace (ZMod 2) M
  let ι := Module.Basis.ofVectorSpaceIndex (ZMod 2) M
  let eι : ι ↪ U.{u} := ⟨fun i => eM i.1, fun i j h => Subtype.ext (eM.injective h)⟩
  let S : SmallVec.{u} := ⟨Set.range eι⟩
  let eqv : S.carrier ≃ ι :=
    (Equiv.ofInjective eι eι.injective).symm
  let lin1 : (S.carrier →₀ ZMod 2) ≃ₗ[ZMod 2] (ι →₀ ZMod 2) :=
    Finsupp.domLCongr eqv
  exact ⟨S, ⟨lin1.trans b.repr.symm⟩⟩

private instance : HasZeroObject SmallVec.{u} := by
  refine ⟨⟨⟨∅⟩, ?_⟩⟩
  rw [Limits.IsZero.iff_id_eq_zero]
  change 𝟙 (toMod ⟨∅⟩) = 0
  apply ModuleCat.hom_ext
  ext f
  let f' : (∅ : Set U.{u}) →₀ ZMod 2 := f
  change f' = 0
  apply Finsupp.ext
  rintro ⟨_, hx⟩
  exact False.elim hx

private instance : HasBinaryBiproducts SmallVec.{u} := by
  refine ⟨fun S T => ?_⟩
  rcases emb_sum_U.{u} with ⟨esum⟩
  let eST : (S.carrier ⊕ T.carrier) ↪ U.{u} :=
    ⟨fun x => match x with | Sum.inl s => esum (Sum.inl s.1) | Sum.inr t => esum (Sum.inr t.1),
      by
        rintro (s₁ | t₁) (s₂ | t₂) h
        · have := esum.injective h; injection this with h'; exact congrArg Sum.inl (Subtype.ext h')
        · have := esum.injective h; cases this
        · have := esum.injective h; cases this
        · have := esum.injective h; injection this with h'; exact congrArg Sum.inr (Subtype.ext h')⟩
  let P : SmallVec.{u} := ⟨Set.range eST⟩
  let eqv : P.carrier ≃ S.carrier ⊕ T.carrier := (Equiv.ofInjective eST eST.injective).symm
  let iso : (P.carrier →₀ ZMod 2) ≃ₗ[ZMod 2] (S.carrier →₀ ZMod 2) × (T.carrier →₀ ZMod 2) :=
    (Finsupp.domLCongr eqv).trans (Finsupp.sumFinsuppLEquivProdFinsupp (R := ZMod 2))
  let fstHom : P ⟶ S := ModuleCat.ofHom ((LinearMap.fst (ZMod 2) _ _).comp iso.toLinearMap)
  let sndHom : P ⟶ T := ModuleCat.ofHom ((LinearMap.snd (ZMod 2) _ _).comp iso.toLinearMap)
  let inlHom : S ⟶ P := ModuleCat.ofHom (iso.symm.toLinearMap.comp (LinearMap.inl (ZMod 2) _ _))
  let inrHom : T ⟶ P := ModuleCat.ofHom (iso.symm.toLinearMap.comp (LinearMap.inr (ZMod 2) _ _))
  refine ⟨⟨{
    pt := P
    fst := fstHom
    snd := sndHom
    inl := inlHom
    inr := inrHom
    inl_fst := by
      apply ModuleCat.hom_ext; ext x
      change (iso (iso.symm (x, 0))).1 = x
      rw [iso.apply_symm_apply]
    inl_snd := by
      apply ModuleCat.hom_ext; ext x
      change (iso (iso.symm (x, 0))).2 = 0
      rw [iso.apply_symm_apply]
    inr_fst := by
      apply ModuleCat.hom_ext; ext x
      change (iso (iso.symm (0, x))).1 = 0
      rw [iso.apply_symm_apply]
    inr_snd := by
      apply ModuleCat.hom_ext; ext x
      change (iso (iso.symm (0, x))).2 = x
      rw [iso.apply_symm_apply]
  }, {
    isLimit := BinaryFan.IsLimit.mk _
      (fun {W} f g => ModuleCat.ofHom (iso.symm.toLinearMap.comp (LinearMap.prod f.hom g.hom)))
      (fun {W} f g => by
        apply ModuleCat.hom_ext; ext w
        change (iso (iso.symm (f.hom w, g.hom w))).1 = f.hom w
        rw [iso.apply_symm_apply])
      (fun {W} f g => by
        apply ModuleCat.hom_ext; ext w
        change (iso (iso.symm (f.hom w, g.hom w))).2 = g.hom w
        rw [iso.apply_symm_apply])
      (fun {W} f g m hm₁ hm₂ => by
        apply ModuleCat.hom_ext; ext w
        apply iso.injective
        have h1 := congrArg (fun k : W ⟶ S => k.hom w) hm₁
        have h2 := congrArg (fun k : W ⟶ T => k.hom w) hm₂
        change (iso (m.hom w)).1 = f.hom w at h1
        change (iso (m.hom w)).2 = g.hom w at h2
        change iso (m.hom w) = iso (iso.symm (f.hom w, g.hom w))
        rw [iso.apply_symm_apply]
        exact Prod.ext h1 h2)
    isColimit := BinaryCofan.IsColimit.mk _
      (fun {W} f g => ModuleCat.ofHom ((LinearMap.coprod f.hom g.hom).comp iso.toLinearMap))
      (fun {W} f g => by
        apply ModuleCat.hom_ext; ext s
        let s' : S.carrier →₀ ZMod 2 := s
        change f.hom (iso (iso.symm (s', 0))).1 + g.hom (iso (iso.symm (s', 0))).2 = f.hom s'
        rw [iso.apply_symm_apply]
        exact (congrArg (f.hom s' + ·) g.hom.map_zero).trans (add_zero _))
      (fun {W} f g => by
        apply ModuleCat.hom_ext; ext t
        let t' : T.carrier →₀ ZMod 2 := t
        change f.hom (iso (iso.symm (0, t'))).1 + g.hom (iso (iso.symm (0, t'))).2 = g.hom t'
        rw [iso.apply_symm_apply]
        exact (congrArg (· + g.hom t') f.hom.map_zero).trans (zero_add _))
      (fun {W} f g m hm₁ hm₂ => by
        apply ModuleCat.hom_ext; ext p
        have h1 := congrArg (fun k : S ⟶ W => k.hom (iso p).1) hm₁
        have h2 := congrArg (fun k : T ⟶ W => k.hom (iso p).2) hm₂
        change m.hom (iso.symm ((iso p).1, 0)) = f.hom (iso p).1 at h1
        change m.hom (iso.symm (0, (iso p).2)) = g.hom (iso p).2 at h2
        have hsum : iso.symm ((iso p).1, 0) + iso.symm (0, (iso p).2) = p := by
          rw [← map_add]
          have hp : ((iso p).1, (0 : T.carrier →₀ ZMod 2)) + ((0 : S.carrier →₀ ZMod 2), (iso p).2) = iso p := by
            ext <;> simp
          rw [hp]
          exact iso.symm_apply_apply p
        change m.hom p = f.hom (iso p).1 + g.hom (iso p).2
        conv_lhs => rw [← hsum]
        exact (m.hom.map_add (iso.symm ((iso p).1, 0)) (iso.symm (0, (iso p).2))).trans
          (congrArg₂ (· + ·) h1 h2)) }⟩⟩

private instance : HasFiniteProducts SmallVec.{u} :=
  hasFiniteProducts_of_has_binary_and_terminal

private instance : HasKernels SmallVec.{u} := by
  refine ⟨fun {S T} f => ?_⟩
  let K : Submodule (ZMod 2) (S.carrier →₀ ZMod 2) := LinearMap.ker f.hom
  rcases emb_finsupp_U S.carrier with ⟨eS⟩
  have hembK : Nonempty (K ↪ U.{u}) :=
    ⟨⟨fun k => eS k.1, fun k₁ k₂ h => Subtype.ext (eS.injective h)⟩⟩
  obtain ⟨SK, ⟨isoK⟩⟩ := exists_smallVec_iso hembK
  let ι : SK ⟶ S := ModuleCat.ofHom (K.subtype.comp isoK.toLinearMap)
  have hιf : ι ≫ f = 0 := by
    apply ModuleCat.hom_ext; ext x
    change f.hom (isoK x).1 = 0
    exact (isoK x).2
  have hker_mem : ∀ {W : SmallVec.{u}} (k : W ⟶ S), k ≫ f = 0 → ∀ w, k.hom w ∈ K := by
    intro W k hk w
    have h0 := congrArg (fun m : W ⟶ T => m.hom w) hk
    change f.hom (k.hom w) = 0 at h0
    exact h0
  refine ⟨⟨KernelFork.ofι ι hιf, KernelFork.IsLimit.ofι _ _
    (fun {W} k hk => ModuleCat.ofHom (isoK.symm.toLinearMap.comp
      (k.hom.codRestrict K fun w => hker_mem k hk w)))
    (fun {W} k hk => by
      apply ModuleCat.hom_ext; ext w
      change (isoK (isoK.symm ⟨k.hom w, hker_mem k hk w⟩)).1 = k.hom w
      rw [isoK.apply_symm_apply])
    (fun {W} k hk m hm => by
      apply ModuleCat.hom_ext; ext w
      apply isoK.injective
      apply Subtype.ext
      have h1 := congrArg (fun g : W ⟶ S => g.hom w) hm
      change (isoK (m.hom w)).1 = k.hom w at h1
      change (isoK (m.hom w)).1 = (isoK (isoK.symm ⟨k.hom w, hker_mem k hk w⟩)).1
      rw [isoK.apply_symm_apply]
      exact h1)⟩⟩

private instance : HasCokernels SmallVec.{u} := by
  refine ⟨fun {S T} f => ?_⟩
  let Q := (T.carrier →₀ ZMod 2) ⧸ LinearMap.range f.hom
  rcases emb_finsupp_U T.carrier with ⟨eT⟩
  have hembQ : Nonempty (Q ↪ U.{u}) :=
    ⟨⟨fun q => eT (Quotient.out q), fun q₁ q₂ h => by
      have h1 := eT.injective h
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
      exact congrArg _ h1⟩⟩
  obtain ⟨SQ, ⟨isoQ⟩⟩ := exists_smallVec_iso hembQ
  let π : T ⟶ SQ := ModuleCat.ofHom (isoQ.symm.toLinearMap.comp (LinearMap.range f.hom).mkQ)
  have hfπ : f ≫ π = 0 := by
    apply ModuleCat.hom_ext; ext x
    change isoQ.symm ((LinearMap.range f.hom).mkQ (f.hom x)) = 0
    have h0 : (LinearMap.range f.hom).mkQ (f.hom x) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
    rw [h0, map_zero]
  have hrange_ker : ∀ {W : SmallVec.{u}} (k : T ⟶ W), f ≫ k = 0 →
      LinearMap.range f.hom ≤ LinearMap.ker k.hom := by
    intro W k hk
    rintro _ ⟨x, rfl⟩
    have h0 := congrArg (fun m : S ⟶ W => m.hom x) hk
    change k.hom (f.hom x) = 0 at h0
    exact h0
  refine ⟨⟨CokernelCofork.ofπ π hfπ, CokernelCofork.IsColimit.ofπ _ _
    (fun {W} k hk => ModuleCat.ofHom ((Submodule.liftQ (LinearMap.range f.hom) k.hom
      (hrange_ker k hk)).comp isoQ.toLinearMap))
    (fun {W} k hk => by
      apply ModuleCat.hom_ext; ext x
      change (Submodule.liftQ (LinearMap.range f.hom) k.hom (hrange_ker k hk))
        (isoQ (isoQ.symm ((LinearMap.range f.hom).mkQ x))) = k.hom x
      rw [isoQ.apply_symm_apply]
      rfl)
    (fun {W} k hk m hm => by
      apply ModuleCat.hom_ext; ext y
      obtain ⟨t, ht⟩ := Submodule.mkQ_surjective (LinearMap.range f.hom) (isoQ y)
      have hy : π.hom t = y := by
        change isoQ.symm ((LinearMap.range f.hom).mkQ t) = y
        rw [ht]
        exact isoQ.symm_apply_apply y
      have h1 := congrArg (fun g : T ⟶ W => g.hom t) hm
      change m.hom (π.hom t) = k.hom t at h1
      rw [hy] at h1
      change m.hom y = (Submodule.liftQ (LinearMap.range f.hom) k.hom (hrange_ker k hk)) (isoQ y)
      rw [← ht]
      exact h1)⟩⟩

private lemma smallVec_mono_imp_injective {S T : SmallVec.{u}} (f : S ⟶ T) [Mono f] :
    Function.Injective f.hom := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  let x' : S.carrier →₀ ZMod 2 := x
  let u0 : U.{u} := ULift.up (fun _ => false)
  let S1 : SmallVec.{u} := ⟨{u0}⟩
  let u0S1 : S1.carrier := ⟨u0, Set.mem_singleton u0⟩
  let gLin : (S1.carrier →₀ ZMod 2) →ₗ[ZMod 2] (S.carrier →₀ ZMod 2) :=
    { toFun := fun y => y u0S1 • x'
      map_add' := fun y₁ y₂ => by rw [Finsupp.add_apply, add_smul]
      map_smul' := fun r y => by
        change (r • y) u0S1 • x' = r • (y u0S1 • x')
        rw [Finsupp.smul_apply, smul_eq_mul, mul_smul] }
  let g : S1 ⟶ S := ModuleCat.ofHom gLin
  have hgf0 : g ≫ f = 0 := by
    apply ModuleCat.hom_ext; ext y
    let y' : S1.carrier →₀ ZMod 2 := y
    change f.hom (y' u0S1 • x) = 0
    exact (f.hom.map_smul (y' u0S1) x).trans (by rw [hx, smul_zero])
  have hg0 : g = 0 := (cancel_mono f).mp (hgf0.trans Limits.zero_comp.symm)
  have h1 := congrArg (fun m : S1 ⟶ S => m.hom (Finsupp.single u0S1 (1 : ZMod 2))) hg0
  change (Finsupp.single u0S1 (1 : ZMod 2)) u0S1 • x' = 0 at h1
  rw [Finsupp.single_eq_same, one_smul] at h1
  exact h1

private lemma smallVec_epi_imp_surjective {S T : SmallVec.{u}} (f : S ⟶ T) [Epi f] :
    Function.Surjective f.hom := by
  let Q := (T.carrier →₀ ZMod 2) ⧸ LinearMap.range f.hom
  rcases emb_finsupp_U T.carrier with ⟨eT⟩
  have hembQ : Nonempty (Q ↪ U.{u}) :=
    ⟨⟨fun q => eT (Quotient.out q), fun q₁ q₂ h => by
      have h1 := eT.injective h
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
      exact congrArg _ h1⟩⟩
  obtain ⟨SQ, ⟨isoQ⟩⟩ := exists_smallVec_iso hembQ
  let π : T ⟶ SQ := ModuleCat.ofHom (isoQ.symm.toLinearMap.comp (LinearMap.range f.hom).mkQ)
  have hfπ : f ≫ π = f ≫ 0 := by
    apply ModuleCat.hom_ext; ext x
    change isoQ.symm ((LinearMap.range f.hom).mkQ (f.hom x)) = 0
    have h0 : (LinearMap.range f.hom).mkQ (f.hom x) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
    rw [h0, map_zero]
  have hπ0 : π = 0 := cancel_epi f |>.mp hfπ
  intro t
  have ht0 := congrArg (fun m : T ⟶ SQ => isoQ (m.hom t)) hπ0
  change isoQ (isoQ.symm ((LinearMap.range f.hom).mkQ t)) = isoQ 0 at ht0
  rw [isoQ.apply_symm_apply, map_zero] at ht0
  exact (Submodule.Quotient.mk_eq_zero _).mp ht0

private noncomputable instance : IsNormalMonoCategory SmallVec.{u} where
  normalMonoOfMono := fun {S T} f _ => by
      have hinj : Function.Injective f.hom := smallVec_mono_imp_injective f
      let Q := (T.carrier →₀ ZMod 2) ⧸ LinearMap.range f.hom
      rcases emb_finsupp_U T.carrier with ⟨eT⟩
      have hembQ : Nonempty (Q ↪ U.{u}) :=
        ⟨⟨fun q => eT (Quotient.out q), fun q₁ q₂ h => by
          have h1 := eT.injective h
          rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
          exact congrArg _ h1⟩⟩
      obtain ⟨SQ, ⟨isoQ⟩⟩ := exists_smallVec_iso hembQ
      let π : T ⟶ SQ := ModuleCat.ofHom (isoQ.symm.toLinearMap.comp (LinearMap.range f.hom).mkQ)
      have hfπ : f ≫ π = 0 := by
        apply ModuleCat.hom_ext
        ext x
        change isoQ.symm ((LinearMap.range f.hom).mkQ (f.hom x)) = 0
        have h0 : (LinearMap.range f.hom).mkQ (f.hom x) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
        rw [h0, map_zero]
      have hmem : ∀ {W : SmallVec.{u}} (k : W ⟶ T), k ≫ π = 0 →
          ∀ w, k.hom w ∈ LinearMap.range f.hom := by
        intro W k hk w
        have h0 := congrArg (fun m : W ⟶ SQ => isoQ (m.hom w)) hk
        change isoQ (isoQ.symm ((LinearMap.range f.hom).mkQ (k.hom w))) = isoQ 0 at h0
        rw [isoQ.apply_symm_apply, map_zero] at h0
        exact (Submodule.Quotient.mk_eq_zero _).mp h0
      let eRange : (S.carrier →₀ ZMod 2) ≃ₗ[ZMod 2] LinearMap.range f.hom :=
        LinearEquiv.ofInjective f.hom hinj
      refine ⟨{
        Z := SQ
        g := π
        w := hfπ
        isLimit := KernelFork.IsLimit.ofι _ _
          (fun {W} k hk => ModuleCat.ofHom (eRange.symm.toLinearMap.comp
            (k.hom.codRestrict (LinearMap.range f.hom) fun w => hmem k hk w)))
          (fun {W} k hk => by
            apply ModuleCat.hom_ext
            ext w
            change f.hom (eRange.symm ⟨k.hom w, hmem k hk w⟩) = k.hom w
            exact congrArg Subtype.val (eRange.apply_symm_apply ⟨k.hom w, hmem k hk w⟩))
          (fun {W} k hk m hm => by
            apply ModuleCat.hom_ext
            ext w
            apply hinj
            have h1 := congrArg (fun g : W ⟶ T => g.hom w) hm
            change f.hom (m.hom w) = k.hom w at h1
            change f.hom (m.hom w) = f.hom (eRange.symm ⟨k.hom w, hmem k hk w⟩)
            exact h1.trans (congrArg Subtype.val (eRange.apply_symm_apply ⟨k.hom w, hmem k hk w⟩)).symm)
      }⟩

private noncomputable instance : IsNormalEpiCategory SmallVec.{u} where
  normalEpiOfEpi := fun {S T} f _ => by
      have hsurj : Function.Surjective f.hom := smallVec_epi_imp_surjective f
      let K : Submodule (ZMod 2) (S.carrier →₀ ZMod 2) := LinearMap.ker f.hom
      rcases emb_finsupp_U S.carrier with ⟨eS⟩
      have hembK : Nonempty (K ↪ U.{u}) :=
        ⟨⟨fun k => eS k.1, fun k₁ k₂ h => Subtype.ext (eS.injective h)⟩⟩
      obtain ⟨SK, ⟨isoK⟩⟩ := exists_smallVec_iso hembK
      let ι : SK ⟶ S := ModuleCat.ofHom (K.subtype.comp isoK.toLinearMap)
      have hιf : ι ≫ f = 0 := by
        apply ModuleCat.hom_ext
        ext x
        change f.hom (isoK x).1 = 0
        exact (isoK x).2
      let eQuot : ((S.carrier →₀ ZMod 2) ⧸ K) ≃ₗ[ZMod 2] (T.carrier →₀ ZMod 2) :=
        (Submodule.quotEquivOfEq _ _ rfl).trans
          ((LinearMap.quotKerEquivOfSurjective f.hom hsurj))
      have hker : ∀ {W : SmallVec.{u}} (k : S ⟶ W), ι ≫ k = 0 → K ≤ LinearMap.ker k.hom := by
        intro W k hk x hx
        have h0 := congrArg (fun m : SK ⟶ W => m.hom (isoK.symm ⟨x, hx⟩)) hk
        change k.hom (isoK (isoK.symm ⟨x, hx⟩)).1 = 0 at h0
        rw [isoK.apply_symm_apply] at h0
        exact h0
      refine ⟨{
        W := SK
        g := ι
        w := hιf
        isColimit := CokernelCofork.IsColimit.ofπ _ _
          (fun {W} k hk => ModuleCat.ofHom ((Submodule.liftQ K k.hom (hker k hk)).comp eQuot.symm.toLinearMap))
          (fun {W} k hk => by
            apply ModuleCat.hom_ext
            ext x
            change (Submodule.liftQ K k.hom (hker k hk)) (eQuot.symm (f.hom x)) = k.hom x
            have h1 : eQuot.symm (f.hom x) = K.mkQ x := by
              apply eQuot.injective
              exact (eQuot.apply_symm_apply (f.hom x)).trans rfl
            rw [h1]
            rfl)
          (fun {W} k hk m hm => by
            apply ModuleCat.hom_ext
            ext t
            rcases hsurj t with ⟨x, rfl⟩
            have h1 := congrArg (fun g : S ⟶ W => g.hom x) hm
            change m.hom (f.hom x) = k.hom x at h1
            change m.hom (f.hom x) = (Submodule.liftQ K k.hom (hker k hk)) (eQuot.symm (f.hom x))
            have h2 : eQuot.symm (f.hom x) = K.mkQ x := by
              apply eQuot.injective
              exact (eQuot.apply_symm_apply (f.hom x)).trans rfl
            rw [h2]
            exact h1)
      }⟩

private noncomputable instance : Abelian SmallVec.{u} where

/-! ## Step 2: Disproof via `A = SmallVecᵒᵖ` and the filtered colimit `(Fin n → ZMod 2)ᵒᵖ → (ℕ → ZMod 2)ᵒᵖ` -/

private lemma disproof_proof :
    ¬ ∀ (A : Type u) [CategoryTheory.SmallCategory A] [CategoryTheory.Abelian A],
      ∃ (R : Type u) (_ : Ring R) (V : CategoryTheory.Functor A (ModuleCat.{u} R)),
        V.Full ∧ V.Faithful ∧
        CategoryTheory.Limits.PreservesFiniteLimits V ∧
        CategoryTheory.Limits.PreservesFiniteColimits V ∧
        (∀ J : Type u,
          CategoryTheory.Limits.PreservesLimitsOfShape (CategoryTheory.Discrete J) V) ∧
        (∀ (J : Type u) [CategoryTheory.SmallCategory J] [CategoryTheory.IsFiltered J],
          CategoryTheory.Limits.PreservesColimitsOfShape J V) := by
  intro hall
  obtain ⟨R, hR, V, _, hV_faith, hV_flim, _, _, hV_filt⟩ := hall (SmallVec.{u}ᵒᵖ)
  -- Build objects in `SmallVec` isomorphic to `ℕ →₀ ZMod 2`, `Fin n → ZMod 2`, and `ℕ → ZMod 2`
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun a => by
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hemb_nat : Nonempty ((ℕ →₀ ZMod 2) ↪ U.{u}) := by
    let eN : ℕ ↪ U.{u} := ⟨fun n => ULift.up (fun k => decide (k = n)), fun m n h => by
      have := congrFun (congrArg ULift.down h) m; simp at this; exact this⟩
    have h1 : (ℕ →₀ ZMod 2) ≃ (Set.range eN →₀ ZMod 2) :=
      (Finsupp.domCongr (Equiv.ofInjective eN eN.injective)).toEquiv
    rcases emb_finsupp_U (Set.range eN) with ⟨e2⟩
    exact ⟨h1.toEmbedding.trans e2⟩
  obtain ⟨X, ⟨isoX⟩⟩ := exists_smallVec_iso hemb_nat
  have hemb_seq : Nonempty ((ℕ → ZMod 2) ↪ U.{u}) := by
    refine ⟨⟨fun f => ULift.up (fun n => decide (f n = 1)), fun f g h => ?_⟩⟩
    funext n
    have hn := congrFun (congrArg ULift.down h) n
    rcases h01 (f n) with hfn | hfn <;> rcases h01 (g n) with hgn | hgn <;> simp [hfn, hgn] at hn ⊢
  obtain ⟨Y, ⟨isoY⟩⟩ := exists_smallVec_iso hemb_seq
  have hemb_fin : ∀ n : ℕ, Nonempty ((Fin n → ZMod 2) ↪ U.{u}) := fun n => by
    refine ⟨⟨fun f => ULift.up (fun k => if hk : k < n then decide (f ⟨k, hk⟩ = 1) else false),
      fun f g h => ?_⟩⟩
    funext i
    have hi := congrFun (congrArg ULift.down h) i.1
    simp only [i.2, ↓reduceDIte] at hi
    rcases h01 (f i) with hfi | hfi <;> rcases h01 (g i) with hgi | hgi <;> simp [hfi, hgi] at hi ⊢
  choose Yn isoYn_ex using fun n => exists_smallVec_iso (hemb_fin n)
  let isoYn : ∀ n : ℕ, ((Yn n).carrier →₀ ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
    fun n => Classical.choice (isoYn_ex n)
  -- Truncation morphisms `trunc m n : Yn n ⟶ Yn m` for `m ≤ n`, and `proj n : Y ⟶ Yn n`
  let truncLin : ∀ {m n : ℕ}, m ≤ n → (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    fun hmn => { toFun := fun f i => f ⟨i.1, lt_of_lt_of_le i.2 hmn⟩,
                 map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let projLin : ∀ n : ℕ, (ℕ → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    fun n => { toFun := fun f i => f i.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let inclLin : (ℕ →₀ ZMod 2) →ₗ[ZMod 2] (ℕ → ZMod 2) :=
    { toFun := fun f => (f : ℕ → ZMod 2),
      map_add' := fun f g => Finsupp.coe_add f g,
      map_smul' := fun r f => Finsupp.coe_smul r f }
  -- Diagram `D : (ULift.{u} ℕ) ⥤ SmallVecᵒᵖ`
  let mkHom : ∀ {S T : SmallVec.{u}},
      ((S.carrier →₀ ZMod 2) →ₗ[ZMod 2] (T.carrier →₀ ZMod 2)) → (S ⟶ T) :=
    fun f => ModuleCat.ofHom f
  let J := ULift.{u} ℕ
  let D : J ⥤ SmallVec.{u}ᵒᵖ :=
    { obj := fun n => Opposite.op (Yn n.down)
      map := fun {m n} f => Quiver.Hom.op (mkHom
        ((isoYn m.down).symm.toLinearMap.comp
          ((truncLin (ULift.down_le.mpr (leOfHom f))).comp (isoYn n.down).toLinearMap)))
      map_id := fun n => by
        apply Quiver.Hom.unop_inj
        apply ModuleCat.hom_ext
        ext x
        change (isoYn n.down).symm (truncLin (le_refl n.down) (isoYn n.down x)) = x
        have ht : truncLin (le_refl n.down) (isoYn n.down x) = isoYn n.down x := by
          funext i; rfl
        rw [ht]
        exact (isoYn n.down).symm_apply_apply x
      map_comp := fun {a b c} f g => by
        apply Quiver.Hom.unop_inj
        apply ModuleCat.hom_ext
        ext x
        rw [CategoryTheory.unop_comp, Quiver.Hom.unop_op, Quiver.Hom.unop_op, Quiver.Hom.unop_op]
        let y : ((Yn c.down).carrier →₀ ZMod 2) := x
        have hL : (mkHom ((isoYn a.down).symm.toLinearMap.comp
            ((truncLin (ULift.down_le.mpr (leOfHom (f ≫ g)))).comp (isoYn c.down).toLinearMap))).hom y =
            (isoYn a.down).symm (truncLin (ULift.down_le.mpr (leOfHom (f ≫ g))) (isoYn c.down y)) := rfl
        have hR : (mkHom ((isoYn b.down).symm.toLinearMap.comp
              ((truncLin (ULift.down_le.mpr (leOfHom g))).comp (isoYn c.down).toLinearMap)) ≫
            mkHom ((isoYn a.down).symm.toLinearMap.comp
              ((truncLin (ULift.down_le.mpr (leOfHom f))).comp (isoYn b.down).toLinearMap))).hom y =
            (isoYn a.down).symm (truncLin (ULift.down_le.mpr (leOfHom f))
              (isoYn b.down ((isoYn b.down).symm
                (truncLin (ULift.down_le.mpr (leOfHom g)) (isoYn c.down y))))) := rfl
        change (mkHom ((isoYn a.down).symm.toLinearMap.comp
            ((truncLin (ULift.down_le.mpr (leOfHom (f ≫ g)))).comp (isoYn c.down).toLinearMap))).hom y =
          (mkHom ((isoYn b.down).symm.toLinearMap.comp
              ((truncLin (ULift.down_le.mpr (leOfHom g))).comp (isoYn c.down).toLinearMap)) ≫
            mkHom ((isoYn a.down).symm.toLinearMap.comp
              ((truncLin (ULift.down_le.mpr (leOfHom f))).comp (isoYn b.down).toLinearMap))).hom y
        rw [hL, hR, (isoYn b.down).apply_symm_apply]
        rfl }
  let c : Cocone D :=
    { pt := Opposite.op Y
      ι := {
        app := fun n => Quiver.Hom.op (mkHom
          ((isoYn n.down).symm.toLinearMap.comp
            ((projLin n.down).comp isoY.toLinearMap)))
        naturality := fun {m n} f => by
          refine Eq.trans ?_ (Category.comp_id _).symm
          apply Quiver.Hom.unop_inj
          apply ModuleCat.hom_ext
          ext x
          dsimp only [D]
          rw [CategoryTheory.unop_comp, Quiver.Hom.unop_op, Quiver.Hom.unop_op, Quiver.Hom.unop_op]
          let y : (Y.carrier →₀ ZMod 2) := x
          have hL : (mkHom ((isoYn n.down).symm.toLinearMap.comp ((projLin n.down).comp isoY.toLinearMap)) ≫
              mkHom ((isoYn m.down).symm.toLinearMap.comp
                ((truncLin (ULift.down_le.mpr (leOfHom f))).comp (isoYn n.down).toLinearMap))).hom y =
              (isoYn m.down).symm (truncLin (ULift.down_le.mpr (leOfHom f))
                (isoYn n.down ((isoYn n.down).symm (projLin n.down (isoY y))))) := rfl
          have hR : (mkHom ((isoYn m.down).symm.toLinearMap.comp ((projLin m.down).comp isoY.toLinearMap))).hom y =
              (isoYn m.down).symm (projLin m.down (isoY y)) := rfl
          change (mkHom ((isoYn n.down).symm.toLinearMap.comp ((projLin n.down).comp isoY.toLinearMap)) ≫
              mkHom ((isoYn m.down).symm.toLinearMap.comp
                ((truncLin (ULift.down_le.mpr (leOfHom f))).comp (isoYn n.down).toLinearMap))).hom y =
              (mkHom ((isoYn m.down).symm.toLinearMap.comp ((projLin m.down).comp isoY.toLinearMap))).hom y
          rw [hL, hR, (isoYn n.down).apply_symm_apply]
          rfl } }
  -- `c` is a colimit cocone in `SmallVecᵒᵖ`
  have hc : IsColimit c :=
    { desc := fun s => Quiver.Hom.op (ModuleCat.ofHom
        (isoY.symm.toLinearMap.comp
          ({ toFun := fun w k => (isoYn (k + 1) ((s.ι.app (ULift.up (k + 1))).unop.hom w)) ⟨k, Nat.lt_succ_self k⟩
             map_add' := fun w₁ w₂ => by
               funext k
               let g : (s.pt.unop.carrier →₀ ZMod 2) →ₗ[ZMod 2] ((Yn (k + 1)).carrier →₀ ZMod 2) :=
                 (s.ι.app (ULift.up (k + 1))).unop.hom
               change (isoYn (k + 1) (g (w₁ + w₂))) ⟨k, Nat.lt_succ_self k⟩ = _
               rw [g.map_add, (isoYn (k + 1)).map_add]
               rfl
             map_smul' := fun r w => by
               funext k
               let g : (s.pt.unop.carrier →₀ ZMod 2) →ₗ[ZMod 2] ((Yn (k + 1)).carrier →₀ ZMod 2) :=
                 (s.ι.app (ULift.up (k + 1))).unop.hom
               change (isoYn (k + 1) (g (r • w))) ⟨k, Nat.lt_succ_self k⟩ = _
               rw [g.map_smul, (isoYn (k + 1)).map_smul]
               rfl } :
            (s.pt.unop.carrier →₀ ZMod 2) →ₗ[ZMod 2] (ℕ → ZMod 2))))
      fac := fun s n => by
        apply Quiver.Hom.unop_inj
        apply ModuleCat.hom_ext
        ext w
        apply (isoYn n.down).injective
        funext i
        have hnat := s.ι.naturality (homOfLE (show ULift.up (i.1 + 1) ≤ n from
          ULift.up_le.mpr (Nat.succ_le_of_lt i.2)))
        have h1 := congrArg (fun (g : Opposite.op (Yn (i.1 + 1)) ⟶ s.pt) =>
          (isoYn (i.1 + 1) (g.unop.hom w)) ⟨i.1, Nat.lt_succ_self i.1⟩) hnat
        have h1L : (isoYn (i.1 + 1) ((D.map (homOfLE (show ULift.up (i.1 + 1) ≤ n from
            ULift.up_le.mpr (Nat.succ_le_of_lt i.2))) ≫ s.ι.app n).unop.hom w)) ⟨i.1, Nat.lt_succ_self i.1⟩ =
            (isoYn (i.1 + 1) ((isoYn (i.1 + 1)).symm (truncLin (Nat.succ_le_of_lt i.2)
              (isoYn n.down ((s.ι.app n).unop.hom w))))) ⟨i.1, Nat.lt_succ_self i.1⟩ := rfl
        rw [h1L, (isoYn (i.1 + 1)).apply_symm_apply] at h1
        have h1R : (isoYn (i.1 + 1) ((s.ι.app (ULift.up (i.1 + 1)) ≫
            ((Functor.const J).obj s.pt).map (homOfLE (show ULift.up (i.1 + 1) ≤ n from
              ULift.up_le.mpr (Nat.succ_le_of_lt i.2)))).unop.hom w)) ⟨i.1, Nat.lt_succ_self i.1⟩ =
            (isoYn (i.1 + 1) ((s.ι.app (ULift.up (i.1 + 1))).unop.hom w)) ⟨i.1, Nat.lt_succ_self i.1⟩ := by
          simp
        rw [h1R] at h1
        change (isoYn n.down ((isoYn n.down).symm (projLin n.down (isoY (isoY.symm
          (fun k => (isoYn (k + 1) ((s.ι.app (ULift.up (k + 1))).unop.hom w)) ⟨k, Nat.lt_succ_self k⟩)))))) i =
          (isoYn n.down ((s.ι.app n).unop.hom w)) i
        rw [(isoYn n.down).apply_symm_apply, isoY.apply_symm_apply]
        exact h1.symm
      uniq := fun s m hm => by
        apply Quiver.Hom.unop_inj
        apply ModuleCat.hom_ext
        ext w
        apply isoY.injective
        funext k
        have h1 := congrArg (fun (g : Opposite.op (Yn (k + 1)) ⟶ s.pt) =>
          (isoYn (k + 1) (g.unop.hom w)) ⟨k, Nat.lt_succ_self k⟩) (hm (ULift.up (k + 1)))
        change (isoYn (k + 1)) ((isoYn (k + 1)).symm (projLin (k + 1) (isoY (m.unop.hom w)))) ⟨k, Nat.lt_succ_self k⟩ = _ at h1
        rw [(isoYn (k + 1)).apply_symm_apply] at h1
        change isoY (m.unop.hom w) k =
          isoY (isoY.symm (fun k => (isoYn (k + 1) ((s.ι.app (ULift.up (k + 1))).unop.hom w)) ⟨k, Nat.lt_succ_self k⟩)) k
        rw [isoY.apply_symm_apply]
        exact h1 }
  -- Inclusion `π_unop : X ⟶ Y` (and `π := π_unop.op : op Y ⟶ op X`)
  let π_unop : X ⟶ Y := ModuleCat.ofHom (isoY.symm.toLinearMap.comp (inclLin.comp isoX.toLinearMap))
  let π : Opposite.op Y ⟶ Opposite.op X := Quiver.Hom.op π_unop
  -- For each `n : J`, `c.ι.app n ≫ π` is mono in `SmallVecᵒᵖ` (its unop is surjective!)
  have hmono_n : ∀ n : J, Mono (c.ι.app n ≫ π) := by
    intro n
    have hepi : Epi (π_unop ≫ (c.ι.app n).unop) := by
      refine ⟨fun {Z} g₁ g₂ heq => ?_⟩
      apply ModuleCat.hom_ext
      ext y
      let f : ℕ →₀ ZMod 2 :=
        ∑ i : Fin n.down, Finsupp.single i.1 (isoYn n.down y i)
      have hf_proj : projLin n.down (inclLin f) = isoYn n.down y := by
        funext i
        change (∑ j : Fin n.down, Finsupp.single j.1 (isoYn n.down y j)) i.1 = isoYn n.down y i
        rw [Finsupp.finset_sum_apply, Finset.sum_eq_single i]
        · exact Finsupp.single_eq_same
        · intro j _ hji
          rw [Finsupp.single_apply, if_neg (fun h => hji (Fin.ext h))]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hhit : (π_unop ≫ (c.ι.app n).unop).hom (isoX.symm f) = y := by
        change (isoYn n.down).symm (projLin n.down (isoY (isoY.symm (inclLin (isoX (isoX.symm f)))))) = y
        rw [isoX.apply_symm_apply, isoY.apply_symm_apply, hf_proj]
        exact (isoYn n.down).symm_apply_apply y
      have h1 := congrArg (fun m : X ⟶ Z => m.hom (isoX.symm f)) heq
      change g₁.hom ((π_unop ≫ (c.ι.app n).unop).hom (isoX.symm f)) =
             g₂.hom ((π_unop ≫ (c.ι.app n).unop).hom (isoX.symm f)) at h1
      rwa [hhit] at h1
    refine ⟨fun {Z} g₁ g₂ h => ?_⟩
    apply Quiver.Hom.unop_inj
    have h' : (π_unop ≫ (c.ι.app n).unop) ≫ g₁.unop = (π_unop ≫ (c.ι.app n).unop) ≫ g₂.unop := by
      simpa [π] using congrArg Quiver.Hom.unop h
    exact (cancel_epi (π_unop ≫ (c.ι.app n).unop)).mp h'
  -- Apply `V` (which preserves finite limits and filtered colimits)
  have : PreservesLimitsOfShape (CategoryTheory.Limits.WalkingCospan) V := inferInstance
  have : PreservesColimitsOfShape J V := hV_filt J
  have hcV : IsColimit (V.mapCocone c) := isColimitOfPreserves V hc
  have : PreservesColimitsOfShape J (forget (ModuleCat.{u} R)) :=
    PreservesFilteredColimitsOfSize.preserves_filtered_colimits J
  have hcT : IsColimit ((V ⋙ forget (ModuleCat.{u} R)).mapCocone c) :=
    isColimitOfPreserves (forget (ModuleCat.{u} R)) hcV
  -- Prove `V.map π` is injective hence mono
  have hVπ_inj : Function.Injective (V.map π).hom := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨n, y0, hy⟩ := Types.jointly_surjective_of_isColimit hcT x
    let y : V.obj (D.obj n) := y0
    have hmn : Mono (V.map (c.ι.app n ≫ π)) := by
      have := hmono_n n
      exact Functor.map_mono V (c.ι.app n ≫ π)
    have hinj_n : Function.Injective (V.map (c.ι.app n ≫ π)).hom :=
      (ModuleCat.mono_iff_injective _).mp hmn
    have hy0 : (V.map (c.ι.app n ≫ π)).hom y = 0 := by
      rw [Functor.map_comp]
      change (V.map π).hom ((V.map (c.ι.app n)).hom y) = 0
      have hy' : (V.map (c.ι.app n)).hom y = x := hy
      rw [hy', hx]
    have hyeq : y = 0 := hinj_n (by rw [map_zero]; exact hy0)
    have hy' : (V.map (c.ι.app n)).hom y = x := hy
    rw [← hy', hyeq, map_zero]
  have hVπ_mono : Mono (V.map π) := (ModuleCat.mono_iff_injective _).mpr hVπ_inj
  have hπ_mono : Mono π := V.mono_of_mono_map hVπ_mono
  have hπ_epi : Epi π_unop := by
    have : Epi π.unop := inferInstance
    exact this
  have hsurj : Function.Surjective π_unop.hom := smallVec_epi_imp_surjective π_unop
  rcases hsurj (isoY.symm (fun _ : ℕ => (1 : ZMod 2))) with ⟨x, hx⟩
  have h1 : inclLin (isoX x) = fun _ : ℕ => (1 : ZMod 2) := by
    have h0 := congrArg isoY hx
    change isoY (isoY.symm (inclLin (isoX x))) = isoY (isoY.symm (fun _ : ℕ => (1 : ZMod 2))) at h0
    simpa using h0
  let f : ℕ →₀ ZMod 2 := isoX x
  have hfin : (f.support : Set ℕ).Finite := f.support.finite_toSet
  obtain ⟨k, hk⟩ := Set.Infinite.nonempty (Set.infinite_univ.sdiff hfin)
  have hfk0 : f k = 0 := Finsupp.notMem_support_iff.mp hk.2
  have hfk1 : f k = 1 := congrFun h1 k
  rw [hfk0] at hfk1
  exact (by decide : (0 : ZMod 2) ≠ 1) hfk1

end OMA.S_mo_32173

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_32173.main) :=
  OMA.S_mo_32173.disproof_proof
