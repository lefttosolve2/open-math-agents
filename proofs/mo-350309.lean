import OMAStatements.S_mo_350309

/-!
# Disproof of MO 350309: No topos classifies Lawvere–Tierney topologies

We prove in every universe `u` that no `u`-Grothendieck topos `E` (indeed, no locally small
category `E` with finite limits at all, hence also no elementary topos) satisfies
`Geom(T, E) / ≅  ≃  LT(T)` for all `u`-Grothendieck topoi `T`, even without requiring the
bijection to be natural or order-preserving:

1. Every presheaf category `Cᵒᵖ ⥤ Type u` is a `u`-Grothendieck topos (sheaves for `⊥`), and its
   Lawvere–Tierney topologies on `Presheaf.classifier C` are in bijection with
   `GrothendieckTopology C`.
2. For every finite partial order `P`, `GrothendieckTopology P ≃ Set P` via the subset of
   non-coverable elements, so `|LT(Pᵒᵖ ⥤ Type u)| = 2 ^ |P|`.
3. For every finite category `D` and every category `E` with finite limits, constructing the right
   adjoint as a finite end (equalizer between finite products) in `E` yields
   `Geom(D ⥤ Type u, E) / ≅  ≃  (D ⥤ Q) / ≅`, where `Q = Geom(Type u, E)` is the category of
   points of `E`.
4. Evaluating `|(ULift P ⥤ Q) / ≅| = 2 ^ |P|` on five finite posets gives a contradiction:
   * `P = Fin 1` (`2^1 = 2`): `Q` has exactly two isomorphism classes of objects `a, b` (`a ≇ b`).
   * `P = Bool` (`2^2 = 4`): the four double-coset sets `MorQuot x y = (x ⟶ y) / (Aut x × Aut y)`
     for `x, y ∈ {a, b}` are finite with `n_{aa} + n_{ab} + n_{ba} + n_{bb} = 4` and
     `n_{aa}, n_{bb} ≥ 1`.
   * `P = VPoset` and `P = VPosetᵒᵈ` (`2^3 = 8` each):
     `(n_{aa} + n_{ab})^2 + (n_{bb} + n_{ba})^2 ≤ 8` and
     `(n_{aa} + n_{ba})^2 + (n_{bb} + n_{ab})^2 ≤ 8`, forcing either
     `(n_{aa}, n_{bb}, n_{ab}, n_{ba}) = (1, 1, 1, 1)` or `(2, 2, 0, 0)`.
   * In case `(1, 1, 1, 1)`, any `f : a ⟶ b` and `g : b ⟶ a` have `f ≫ g` and `g ≫ f` invertible,
     giving `a ≅ b`, contradiction.
   * In case `(2, 2, 0, 0)`, choosing non-isomorphisms `e_a : a ⟶ a` and `e_b : b ⟶ b` (so
     `e_a ≫ e_a` and `e_b ≫ e_b` are also non-isomorphisms) yields `10` pairwise non-isomorphic
     commutative squares in `{𝟙, e, e ≫ e}` on each of `a` and `b`, giving at least `20`
     non-isomorphic functors `ULift (Bool × Bool) ⥤ Q`, contradicting `2^4 = 16`.
-/

namespace MO350309

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_350309

universe u

/-! ### Section 1: Basic Grothendieck topos facts -/

noncomputable def presheafEquivSheafBot (C : Type u) [SmallCategory C] :
    (Cᵒᵖ ⥤ Type u) ≌ Sheaf (⊥ : GrothendieckTopology C) (Type u) where
  functor :=
    { obj := fun F => ⟨F, fun _ => Presieve.isSheaf_bot⟩
      map := fun f => ⟨f⟩ }
  inverse := sheafToPresheaf (⊥ : GrothendieckTopology C) (Type u)
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _)
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _)

lemma isGrothendieckTopos_presheaf (C : Type u) [SmallCategory C] :
    IsGrothendieckTopos.{u} (Cᵒᵖ ⥤ Type u) :=
  ⟨C, inferInstance, ⊥, ⟨presheafEquivSheafBot C⟩⟩

lemma hasFiniteLimits_of_isGrothendieckTopos {E : Type (u + 1)} [LargeCategory.{u} E]
    (hE : IsGrothendieckTopos.{u} E) : HasFiniteLimits E := by
  rcases hE with ⟨C, _, J, ⟨e⟩⟩
  exact ⟨fun K _ _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩

/-! ### Section 2: Lawvere–Tierney topologies on `Cᵒᵖ ⥤ Type u` correspond to
Grothendieck topologies on `C` -/

section PresheafLT

variable {C : Type u} [SmallCategory C]

noncomputable abbrev pFst (C : Type u) [SmallCategory C] :
    (Presheaf.classifier C).Ω ⨯ (Presheaf.classifier C).Ω ⟶ (Presheaf.classifier C).Ω :=
  Limits.prod.fst

noncomputable abbrev pSnd (C : Type u) [SmallCategory C] :
    (Presheaf.classifier C).Ω ⨯ (Presheaf.classifier C).Ω ⟶ (Presheaf.classifier C).Ω :=
  Limits.prod.snd

lemma prod_pointwise (X : Cᵒᵖ) :
    (∀ S T : Sieve X.unop, ∃ z : ((Presheaf.classifier C).Ω ⨯ (Presheaf.classifier C).Ω).obj X,
      (pFst C).app X z = S ∧ (pSnd C).app X z = T) ∧
    (∀ u v : ((Presheaf.classifier C).Ω ⨯ (Presheaf.classifier C).Ω).obj X,
      (pFst C).app X u = (pFst C).app X v → (pSnd C).app X u = (pSnd C).app X v → u = v) := by
  let c := Presheaf.classifier C
  let iso : (c.Ω ⨯ c.Ω).obj X ≅ (c.Ω.obj X × c.Ω.obj X) :=
    PreservesLimitPair.iso ((evaluation Cᵒᵖ (Type u)).obj X) c.Ω c.Ω ≪≫
      Types.binaryProductIso (c.Ω.obj X) (c.Ω.obj X)
  have hfst : ∀ z, (iso.hom z).1 = (pFst C).app X z := fun z => by
    have h : iso.hom ≫ TypeCat.ofHom Prod.fst = (pFst C).app X := by
      simp only [iso, pFst, Iso.trans_hom, PreservesLimitPair.iso_hom, Category.assoc,
        Types.binaryProductIso_hom_comp_fst]
      exact prodComparison_fst ((evaluation Cᵒᵖ (Type u)).obj X) c.Ω c.Ω
    exact ConcreteCategory.congr_hom h z
  have hsnd : ∀ z, (iso.hom z).2 = (pSnd C).app X z := fun z => by
    have h : iso.hom ≫ TypeCat.ofHom Prod.snd = (pSnd C).app X := by
      simp only [iso, pSnd, Iso.trans_hom, PreservesLimitPair.iso_hom, Category.assoc,
        Types.binaryProductIso_hom_comp_snd]
      exact prodComparison_snd ((evaluation Cᵒᵖ (Type u)).obj X) c.Ω c.Ω
    exact ConcreteCategory.congr_hom h z
  refine ⟨fun S T => ?_, fun u v h1 h2 => ?_⟩
  · let pt : c.Ω.obj X × c.Ω.obj X := (S, T)
    have hpt : iso.hom (iso.inv pt) = pt := ConcreteCategory.congr_hom iso.inv_hom_id pt
    exact ⟨iso.inv pt, (hfst _).symm.trans (congrArg Prod.fst hpt),
      (hsnd _).symm.trans (congrArg Prod.snd hpt)⟩
  · have heq : iso.hom u = iso.hom v := Prod.ext ((hfst u).trans (h1.trans (hfst v).symm))
      ((hsnd u).trans (h2.trans (hsnd v).symm))
    have hinv := congrArg iso.inv heq
    simpa using (ConcreteCategory.congr_hom iso.hom_inv_id u).symm.trans
      (hinv.trans (ConcreteCategory.congr_hom iso.hom_inv_id v))

lemma classifierMeet_presheaf_eq (X : Cᵒᵖ)
    (z : ((Presheaf.classifier C).Ω ⨯ (Presheaf.classifier C).Ω).obj X) :
    (show Sieve X.unop from (classifierMeet (Presheaf.classifier C)).app X z) =
      (show Sieve X.unop from (pFst C).app X z) ⊓
      (show Sieve X.unop from (pSnd C).app X z) := by
  let c := Presheaf.classifier C
  have : Mono c.truth := c.mono_truth
  let m : c.Ω₀ ⟶ c.Ω ⨯ c.Ω := Limits.prod.lift c.truth c.truth
  have : Mono m := mono_of_mono_fac (Limits.prod.lift_fst c.truth c.truth)
  have hmeet : classifierMeet c = Presheaf.χ m :=
    (c.uniq m (Presheaf.isPullback_χ_truth m)).symm
  apply Sieve.ext
  intro Y f
  have hlhs : ((show Sieve X.unop from (classifierMeet c).app X z)).arrows f ↔
      ∃ a : PUnit, (c.Ω ⨯ c.Ω).map f.op z = m.app (op Y) a := by
    rw [hmeet]; rfl
  rw [hlhs]
  change (∃ a : PUnit, (c.Ω ⨯ c.Ω).map f.op z = m.app (op Y) a) ↔
    ((show Sieve X.unop from (pFst C).app X z).arrows f ∧
     (show Sieve X.unop from (pSnd C).app X z).arrows f)
  have hfst_nat : (pFst C).app (op Y) ((c.Ω ⨯ c.Ω).map f.op z) =
      (show Sieve X.unop from (pFst C).app X z).pullback f :=
    ConcreteCategory.congr_hom ((pFst C).naturality f.op) z
  have hsnd_nat : (pSnd C).app (op Y) ((c.Ω ⨯ c.Ω).map f.op z) =
      (show Sieve X.unop from (pSnd C).app X z).pullback f :=
    ConcreteCategory.congr_hom ((pSnd C).naturality f.op) z
  have hm_fst : ∀ a, (show Sieve Y from (pFst C).app (op Y) (m.app (op Y) a)) = ⊤ := fun a =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (Limits.prod.lift_fst c.truth c.truth) (op Y)) a
  have hm_snd : ∀ a, (show Sieve Y from (pSnd C).app (op Y) (m.app (op Y) a)) = ⊤ := fun a =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (Limits.prod.lift_snd c.truth c.truth) (op Y)) a
  constructor
  · rintro ⟨a, ha⟩
    rw [Sieve.mem_iff_pullback_eq_top, Sieve.mem_iff_pullback_eq_top]
    exact ⟨hfst_nat.symm.trans (by rw [ha]; exact hm_fst a),
           hsnd_nat.symm.trans (by rw [ha]; exact hm_snd a)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨PUnit.unit, (prod_pointwise (C := C) (op Y)).2 _ _ ?_ ?_⟩
    · have ht1 : (show Sieve X.unop from (pFst C).app X z).pullback f = ⊤ :=
        (Sieve.mem_iff_pullback_eq_top f).1 h1
      exact hfst_nat.trans (ht1.trans (hm_fst PUnit.unit).symm)
    · have ht2 : (show Sieve X.unop from (pSnd C).app X z).pullback f = ⊤ :=
        (Sieve.mem_iff_pullback_eq_top f).1 h2
      exact hsnd_nat.trans (ht2.trans (hm_snd PUnit.unit).symm)

abbrev jEval (L : LawvereTierneyTopology (Presheaf.classifier C)) (X : C) (S : Sieve X) :
    Sieve X :=
  L.j.app (op X) S

lemma jEval_top (L : LawvereTierneyTopology (Presheaf.classifier C)) (X : C) :
    jEval L X ⊤ = ⊤ :=
  ConcreteCategory.congr_hom (NatTrans.congr_app L.truth_comp (op X)) PUnit.unit

lemma jEval_idem (L : LawvereTierneyTopology (Presheaf.classifier C)) (X : C) (S : Sieve X) :
    jEval L X (jEval L X S) = jEval L X S :=
  ConcreteCategory.congr_hom (NatTrans.congr_app L.idem (op X)) S

lemma jEval_pullback (L : LawvereTierneyTopology (Presheaf.classifier C))
    {X Y : C} (f : Y ⟶ X) (S : Sieve X) :
    jEval L Y (S.pullback f) = (jEval L X S).pullback f :=
  ConcreteCategory.congr_hom (L.j.naturality f.op) S

lemma jEval_inf (L : LawvereTierneyTopology (Presheaf.classifier C))
    (X : C) (S T : Sieve X) :
    jEval L X (S ⊓ T) = jEval L X S ⊓ jEval L X T := by
  rcases (prod_pointwise (C := C) (op X)).1 S T with ⟨z, hz1, hz2⟩
  have h : (show Sieve X from (classifierMeet (Presheaf.classifier C)).app (op X)
      ((Limits.prod.map L.j L.j).app (op X) z)) =
      jEval L X (show Sieve X from (classifierMeet (Presheaf.classifier C)).app (op X) z) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app L.map_meet (op X)) z
  rw [classifierMeet_presheaf_eq, classifierMeet_presheaf_eq] at h
  have hf1 : (show Sieve X from (pFst C).app (op X) ((Limits.prod.map L.j L.j).app (op X) z)) =
      jEval L X ((pFst C).app (op X) z) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Limits.prod.map_fst L.j L.j) (op X)) z
  have hf2 : (show Sieve X from (pSnd C).app (op X) ((Limits.prod.map L.j L.j).app (op X) z)) =
      jEval L X ((pSnd C).app (op X) z) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Limits.prod.map_snd L.j L.j) (op X)) z
  rw [hf1, hf2, hz1, hz2] at h
  exact h.symm

lemma jEval_mono (L : LawvereTierneyTopology (Presheaf.classifier C))
    (X : C) {S T : Sieve X} (hST : S ≤ T) :
    jEval L X S ≤ jEval L X T := by
  have h2 := jEval_inf L X S T
  rw [inf_eq_left.2 hST] at h2
  rw [h2]
  exact inf_le_right

def ltToGrothendieck (L : LawvereTierneyTopology (Presheaf.classifier C)) :
    GrothendieckTopology C where
  sieves X := {S | jEval L X S = ⊤}
  top_mem' X := jEval_top L X
  pullback_stable' {_ _} {S} f hS := by
    change jEval L _ (S.pullback f) = ⊤
    rw [jEval_pullback, hS, Sieve.pullback_top]
  transitive' {X} {S} hS R hR := by
    change jEval L X R = ⊤
    have hle : S ≤ jEval L X R := fun Y f hf => by
      rw [Sieve.mem_iff_pullback_eq_top, ← jEval_pullback]
      exact hR hf
    have h1 := jEval_mono L X hle
    change jEval L X S = ⊤ at hS
    rw [hS, jEval_idem] at h1
    exact top_unique h1

def grothendieckSieve (J : GrothendieckTopology C) {X : C} (S : Sieve X) : Sieve X where
  arrows Y f := S.pullback f ∈ J Y
  downward_closed hf g := by
    rw [Sieve.pullback_comp]
    exact J.pullback_stable g hf

def grothendieckNat (J : GrothendieckTopology C) :
    (Presheaf.classifier C).Ω ⟶ (Presheaf.classifier C).Ω where
  app X := TypeCat.ofHom fun (S : Sieve X.unop) => grothendieckSieve J S
  naturality _ _ f := by
    ext (S : Sieve _)
    apply Sieve.ext
    intro Z g
    change (S.pullback f.unop).pullback g ∈ J Z ↔ S.pullback (g ≫ f.unop) ∈ J Z
    rw [Sieve.pullback_comp]

noncomputable def grothendieckToLT (J : GrothendieckTopology C) :
    LawvereTierneyTopology (Presheaf.classifier C) where
  j := grothendieckNat J
  truth_comp := by
    ext X u
    apply Sieve.ext
    intro Y f
    change (⊤ : Sieve X.unop).pullback f ∈ J Y ↔ True
    simp [J.top_mem Y]
  idem := by
    ext X (S : Sieve X.unop)
    apply Sieve.ext
    intro Y f
    change (grothendieckSieve J S).pullback f ∈ J Y ↔ S.pullback f ∈ J Y
    constructor
    · intro h
      refine J.transitive h (S.pullback f) fun Z g hg => ?_
      change S.pullback (g ≫ f) ∈ J Z at hg
      rwa [Sieve.pullback_comp] at hg
    · intro h
      refine J.superset_covering (fun Z g hg => ?_) h
      change S.pullback (g ≫ f) ∈ J Z
      have htop : (S.pullback f).pullback g = ⊤ := (Sieve.mem_iff_pullback_eq_top g).1 hg
      rw [Sieve.pullback_comp, htop]
      exact J.top_mem Z
  map_meet := by
    ext X z
    apply Sieve.ext
    intro Y f
    have hlhs : (show Sieve X.unop from (classifierMeet (Presheaf.classifier C)).app X
        ((Limits.prod.map (grothendieckNat J) (grothendieckNat J)).app X z)) =
        grothendieckSieve J (show Sieve X.unop from (pFst C).app X z) ⊓
        grothendieckSieve J (show Sieve X.unop from (pSnd C).app X z) := by
      rw [classifierMeet_presheaf_eq]
      have h1 : (show Sieve X.unop from (pFst C).app X
          ((Limits.prod.map (grothendieckNat J) (grothendieckNat J)).app X z)) =
          grothendieckSieve J (show Sieve X.unop from (pFst C).app X z) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app
          (Limits.prod.map_fst (grothendieckNat J) (grothendieckNat J)) X) z
      have h2 : (show Sieve X.unop from (pSnd C).app X
          ((Limits.prod.map (grothendieckNat J) (grothendieckNat J)).app X z)) =
          grothendieckSieve J (show Sieve X.unop from (pSnd C).app X z) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app
          (Limits.prod.map_snd (grothendieckNat J) (grothendieckNat J)) X) z
      rw [h1, h2]
    have hrhs : (show Sieve X.unop from (grothendieckNat J).app X
        ((classifierMeet (Presheaf.classifier C)).app X z)) =
        grothendieckSieve J ((show Sieve X.unop from (pFst C).app X z) ⊓
          (show Sieve X.unop from (pSnd C).app X z)) := by
      change grothendieckSieve J (show Sieve X.unop from
        (classifierMeet (Presheaf.classifier C)).app X z) = _
      rw [classifierMeet_presheaf_eq]
    change (show Sieve X.unop from (classifierMeet (Presheaf.classifier C)).app X
        ((Limits.prod.map (grothendieckNat J) (grothendieckNat J)).app X z)).arrows f ↔
      (show Sieve X.unop from (grothendieckNat J).app X
        ((classifierMeet (Presheaf.classifier C)).app X z)).arrows f
    rw [hlhs, hrhs]
    set S1 : Sieve X.unop := (pFst C).app X z
    set S2 : Sieve X.unop := (pSnd C).app X z
    change (S1.pullback f ∈ J Y ∧ S2.pullback f ∈ J Y) ↔ (S1 ⊓ S2).pullback f ∈ J Y
    exact ⟨fun ⟨ha, hb⟩ => J.intersection_covering ha hb,
      fun hab => ⟨J.superset_covering (Sieve.pullback_monotone f inf_le_left) hab,
                  J.superset_covering (Sieve.pullback_monotone f inf_le_right) hab⟩⟩

noncomputable def ltEquivGrothendieck (C : Type u) [SmallCategory C] :
    LawvereTierneyTopology (Presheaf.classifier C) ≃ GrothendieckTopology C where
  toFun := ltToGrothendieck
  invFun := grothendieckToLT
  left_inv L := by
    cases L with
    | mk j htr hid hmt =>
      simp only [grothendieckToLT, LawvereTierneyTopology.mk.injEq]
      ext X (S : Sieve X.unop)
      apply Sieve.ext
      intro Y f
      change jEval ⟨j, htr, hid, hmt⟩ Y (S.pullback f) = ⊤ ↔
        (jEval ⟨j, htr, hid, hmt⟩ X.unop S).arrows f
      rw [jEval_pullback ⟨j, htr, hid, hmt⟩ f S, ← Sieve.mem_iff_pullback_eq_top]
  right_inv J := by
    ext X S
    change grothendieckSieve J S = ⊤ ↔ S ∈ J X
    constructor
    · intro h
      have h1 : (grothendieckSieve J S).arrows (𝟙 X) := by rw [h]; trivial
      change S.pullback (𝟙 X) ∈ J X at h1
      rwa [Sieve.pullback_id] at h1
    · intro h
      apply Sieve.ext
      intro Y f
      exact ⟨fun _ => trivial, fun _ => J.pullback_stable f h⟩

end PresheafLT

/-! ### Section 3: Grothendieck topologies on a finite poset `P` correspond to `Set P` -/

section FinitePosetGrothendieck

def setToPosetTopology {P : Type u} [PartialOrder P] (A : Set P) :
    GrothendieckTopology P where
  sieves x := {S | ∀ ⦃y : P⦄ (h : y ≤ x), y ∈ A → S.arrows (homOfLE h)}
  top_mem' _ _ _ _ := trivial
  pullback_stable' {_ _} {_} f hS _ hyz hyA := hS (le_trans hyz (leOfHom f)) hyA
  transitive' {_} {_} hS _ hR _ hyx hyA := hR (hS hyx hyA) (le_refl _) hyA

def posetTopologyToSet {P : Type u} [PartialOrder P] (J : GrothendieckTopology P) : Set P :=
  {x | ∀ S : Sieve x, S ∈ J x → S.arrows (𝟙 x)}

lemma mem_posetTopology_of_set {P : Type u} [PartialOrder P] [Fintype P] [DecidableLT P]
    (J : GrothendieckTopology P) :
    ∀ (n : ℕ) (x : P), (Finset.univ.filter (fun z : P => z < x)).card ≤ n →
      ∀ (S : Sieve x), S ∈ setToPosetTopology (posetTopologyToSet J) x → S ∈ J x
  | n, x, hcard, S, hS => by
    by_cases hx : x ∈ posetTopologyToSet J
    · have hS' : ∀ ⦃y : P⦄ (h : y ≤ x), y ∈ posetTopologyToSet J → S.arrows (homOfLE h) := hS
      have hid : S.arrows (𝟙 x) := hS' (le_refl x) hx
      have htop : S = ⊤ := by
        apply Sieve.ext
        intro y f
        exact ⟨fun _ => trivial, fun _ => by simpa using S.downward_closed hid f⟩
      rw [htop]
      exact J.top_mem x
    · change ¬ ∀ S : Sieve x, S ∈ J x → S.arrows (𝟙 x) at hx
      push Not at hx
      rcases hx with ⟨T, hTJ, hTnot⟩
      refine J.transitive hTJ S fun z f hTf => ?_
      have hzx : z ≤ x := leOfHom f
      have hne : z ≠ x := by
        rintro rfl
        exact hTnot (Subsingleton.elim f (𝟙 z) ▸ hTf)
      have hzlt : z < x := lt_of_le_of_ne hzx hne
      cases n with
      | zero =>
        exfalso
        have hpos : 0 < (Finset.univ.filter (fun w : P => w < x)).card :=
          Finset.card_pos.2 ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ z, hzlt⟩⟩
        omega
      | succ m =>
        have hss : Finset.univ.filter (fun w : P => w < z) ⊂
            Finset.univ.filter (fun w : P => w < x) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun w hw => Finset.mem_filter.2
            ⟨Finset.mem_univ w, lt_trans (Finset.mem_filter.1 hw).2 hzlt⟩, fun heq => ?_⟩
          have hzmem : z ∈ Finset.univ.filter (fun w : P => w < z) := by
            rw [heq]
            exact Finset.mem_filter.2 ⟨Finset.mem_univ z, hzlt⟩
          exact lt_irrefl z (Finset.mem_filter.1 hzmem).2
        have hlt := Finset.card_lt_card hss
        exact mem_posetTopology_of_set J m z (by omega) (S.pullback f)
          ((setToPosetTopology (posetTopologyToSet J)).pullback_stable f hS)

noncomputable def posetGrothendieckEquivSet (P : Type u) [PartialOrder P] [Fintype P] :
    GrothendieckTopology P ≃ Set P where
  toFun := posetTopologyToSet
  invFun := setToPosetTopology
  left_inv J := by
    classical
    ext x S
    refine ⟨fun hS => mem_posetTopology_of_set J
      (Finset.univ.filter (fun z : P => z < x)).card x le_rfl S hS, ?_⟩
    intro hS y hyx hyA
    have hyA' : ∀ T : Sieve y, T ∈ J y → T.arrows (𝟙 y) := hyA
    have hid := hyA' (S.pullback (homOfLE hyx)) (J.pullback_stable (homOfLE hyx) hS)
    simpa using hid
  right_inv A := by
    ext x
    refine ⟨fun hx => ?_, fun hxA S hS => ?_⟩
    · by_contra hxA
      let M : Sieve x :=
        { arrows := fun y _ => y < x
          downward_closed := fun hy g => lt_of_le_of_lt (leOfHom g) hy }
      have hM : M ∈ setToPosetTopology A x :=
        fun y hyx hyA => lt_of_le_of_ne hyx (fun h => hxA (by subst h; exact hyA))
      have hx' : ∀ S : Sieve x, S ∈ setToPosetTopology A x → S.arrows (𝟙 x) := hx
      exact lt_irrefl x (hx' M hM)
    · have hS' : ∀ ⦃y : P⦄ (h : y ≤ x), y ∈ A → S.arrows (homOfLE h) := hS
      exact hS' (le_refl x) hxA

end FinitePosetGrothendieck

/-! ### Section 4: Geometric morphisms `(D ⥤ Type u) → E` for a finite category `D`
correspond to functors `D ⥤ GeometricMorphism (Type u) E` -/

section FinitePresheafGeom

def funIsoSetoid (D : Type u) [SmallCategory D] (Q : Type (u + 1)) [SmallCategory Q] :
    Setoid (D ⥤ Q) where
  r F G := Nonempty (F ≅ G)
  iseqv := ⟨fun F => ⟨Iso.refl F⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

instance instCatGeomMorph (T E : Type (u + 1)) [LargeCategory.{u} T] [LargeCategory.{u} E] :
    SmallCategory (GeometricMorphism T E) where
  Hom f g := f.inverseImage ⟶ g.inverseImage
  id f := 𝟙 f.inverseImage
  comp α β := α ≫ β
  id_comp α := Category.id_comp α
  comp_id α := Category.comp_id α
  assoc α β γ := Category.assoc α β γ

def geomMorphIsoEquiv {T E : Type (u + 1)} [LargeCategory.{u} T] [LargeCategory.{u} E]
    (f g : GeometricMorphism T E) :
    (f ≅ g) ≃ (f.inverseImage ≅ g.inverseImage) where
  toFun e := { hom := e.hom, inv := e.inv, hom_inv_id := e.hom_inv_id, inv_hom_id := e.inv_hom_id }
  invFun e := { hom := e.hom, inv := e.inv, hom_inv_id := e.hom_inv_id, inv_hom_id := e.inv_hom_id }
  left_inv _ := rfl
  right_inv _ := rfl

def ranObj {D : Type u} [SmallCategory D] (d : D) : Type u ⥤ (D ⥤ Type u) where
  obj S :=
    { obj := fun d' => (d' ⟶ d) → S
      map := fun α => TypeCat.ofHom (fun k g => k (α ≫ g)) }
  map h :=
    { app := fun _ => TypeCat.ofHom (fun k g => h (k g)) }

def evalRanAdj {D : Type u} [SmallCategory D] (d : D) :
    (evaluation D (Type u)).obj d ⊣ ranObj d :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X S =>
        { toFun := fun φ =>
            { app := fun _ => TypeCat.ofHom (fun x g => φ (X.map g x))
              naturality := fun _ _ α => by
                ext x
                funext g
                exact congrArg φ (ConcreteCategory.congr_hom (X.map_comp α g) x).symm }
          invFun := fun η => TypeCat.ofHom (fun x => η.app d x (𝟙 d))
          left_inv := fun φ => by
            ext x
            exact congrArg φ (ConcreteCategory.congr_hom (X.map_id d) x)
          right_inv := fun η => by
            ext d' x
            funext g
            have h := congrFun (ConcreteCategory.congr_hom (η.naturality g) x) (𝟙 d)
            have hid : g ≫ 𝟙 d = g := Category.comp_id g
            exact h.trans (congrArg (η.app d' x) hid) }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

/-- Conjugate (mate) natural transformation `R₂ ⟶ R₁` induced by `τ : L₁ ⟶ L₂`. -/
def mateNatTrans {E : Type (u + 1)} [LargeCategory.{u} E]
    {L₁ L₂ : E ⥤ Type u} {R₁ R₂ : Type u ⥤ E}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (τ : L₁ ⟶ L₂) : R₂ ⟶ R₁ where
  app S := adj₁.homEquiv (R₂.obj S) S (τ.app (R₂.obj S) ≫ adj₂.counit.app S)
  naturality S S' h := by
    apply (adj₁.homEquiv (R₂.obj S) S').symm.injective
    have hc : L₂.map (R₂.map h) ≫ adj₂.counit.app S' = adj₂.counit.app S ≫ h :=
      adj₂.counit.naturality h
    rw [← Adjunction.homEquiv_naturality_right, Equiv.symm_apply_apply,
        Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply,
        Category.assoc, ← hc, ← Category.assoc, τ.naturality (R₂.map h), Category.assoc]

lemma mateNatTrans_homEquiv {E : Type (u + 1)} [LargeCategory.{u} E]
    {L₁ L₂ : E ⥤ Type u} {R₁ R₂ : Type u ⥤ E}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (τ : L₁ ⟶ L₂)
    (W : E) (S : Type u) (θ : L₂.obj W ⟶ S) :
    adj₁.homEquiv W S (τ.app W ≫ θ) = adj₂.homEquiv W S θ ≫ (mateNatTrans adj₁ adj₂ τ).app S := by
  apply (adj₁.homEquiv W S).symm.injective
  rw [Equiv.symm_apply_apply, mateNatTrans, Adjunction.homEquiv_naturality_left_symm,
      Equiv.symm_apply_apply, ← Category.assoc, τ.naturality, Category.assoc]
  congr 1
  have hc : L₂.map (adj₂.homEquiv W S θ) ≫ adj₂.counit.app S =
      (adj₂.homEquiv W S).symm (adj₂.homEquiv W S θ) := by
    rw [Adjunction.homEquiv_counit]
  rw [hc, Equiv.symm_apply_apply]

structure ArrowIdx (D : Type u) [SmallCategory D] where
  src : D
  tgt : D
  hom : src ⟶ tgt

instance instFiniteArrowIdx (D : Type u) [SmallCategory D] [Finite D]
    [∀ d₁ d₂ : D, Finite (d₁ ⟶ d₂)] : Finite (ArrowIdx D) := by
  let e : ArrowIdx D ≃ Σ d₁ : D, Σ d₂ : D, (d₁ ⟶ d₂) :=
    { toFun := fun a => ⟨a.src, a.tgt, a.hom⟩
      invFun := fun ⟨d₁, d₂, f⟩ => ⟨d₁, d₂, f⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  exact Finite.of_equiv _ e.symm

abbrev fMap {D : Type u} [SmallCategory D] {E : Type (u + 1)} [LargeCategory.{u} E]
    (F : D ⥤ GeometricMorphism (Type u) E) {d₁ d₂ : D} (α : d₁ ⟶ d₂) :
    (F.obj d₁).inverseImage ⟶ (F.obj d₂).inverseImage :=
  F.map α

def invFromFun {D : Type u} [SmallCategory D] {E : Type (u + 1)} [LargeCategory.{u} E]
    (F : D ⥤ GeometricMorphism (Type u) E) : E ⥤ (D ⥤ Type u) where
  obj W :=
    { obj := fun d => (F.obj d).inverseImage.obj W
      map := fun α => (fMap F α).app W
      map_id := fun d => by
        have h : fMap F (𝟙 d) = 𝟙 (F.obj d).inverseImage := F.map_id d
        rw [h]; rfl
      map_comp := fun α β => by
        have h : fMap F (α ≫ β) = fMap F α ≫ fMap F β := F.map_comp α β
        rw [h]; rfl }
  map k :=
    { app := fun d => (F.obj d).inverseImage.map k
      naturality := fun _ _ α => ((fMap F α).naturality k).symm }

lemma preservesFiniteLimits_invFromFun {D : Type u} [SmallCategory D]
    {E : Type (u + 1)} [LargeCategory.{u} E]
    (F : D ⥤ GeometricMorphism (Type u) E) :
    PreservesFiniteLimits (invFromFun F) := by
  refine ⟨fun J _ _ => ⟨fun {K} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩
  refine evaluationJointlyReflectsLimits _ fun d => ?_
  have := (F.obj d).preservesFiniteLimits
  exact isLimitOfPreserves (F.obj d).inverseImage hc

noncomputable def endLhs {D : Type u} [SmallCategory D] [Finite D]
    [∀ d₁ d₂ : D, Finite (d₁ ⟶ d₂)]
    {E : Type (u + 1)} [LargeCategory.{u} E] [HasFiniteLimits E]
    (F : D ⥤ GeometricMorphism (Type u) E) (X : D ⥤ Type u) :
    (∏ᶜ fun d : D => (F.obj d).directImage.obj (X.obj d)) ⟶
    (∏ᶜ fun a : ArrowIdx D => (F.obj a.src).directImage.obj (X.obj a.tgt)) :=
  Pi.lift fun a => Pi.π (fun d : D => (F.obj d).directImage.obj (X.obj d)) a.src ≫
    (F.obj a.src).directImage.map (X.map a.hom)

noncomputable def endRhs {D : Type u} [SmallCategory D] [Finite D]
    [∀ d₁ d₂ : D, Finite (d₁ ⟶ d₂)]
    {E : Type (u + 1)} [LargeCategory.{u} E] [HasFiniteLimits E]
    (F : D ⥤ GeometricMorphism (Type u) E) (X : D ⥤ Type u) :
    (∏ᶜ fun d : D => (F.obj d).directImage.obj (X.obj d)) ⟶
    (∏ᶜ fun a : ArrowIdx D => (F.obj a.src).directImage.obj (X.obj a.tgt)) :=
  Pi.lift fun a => Pi.π (fun d : D => (F.obj d).directImage.obj (X.obj d)) a.tgt ≫
    (mateNatTrans (F.obj a.src).adj (F.obj a.tgt).adj (fMap F a.hom)).app (X.obj a.tgt)

noncomputable def endObj {D : Type u} [SmallCategory D] [Finite D]
    [∀ d₁ d₂ : D, Finite (d₁ ⟶ d₂)]
    {E : Type (u + 1)} [LargeCategory.{u} E] [HasFiniteLimits E]
    (F : D ⥤ GeometricMorphism (Type u) E) (X : D ⥤ Type u) : E :=
  equalizer (endLhs F X) (endRhs F X)

noncomputable def endHomEquiv {D : Type u} [SmallCategory D] [Finite D]
    [∀ d₁ d₂ : D, Finite (d₁ ⟶ d₂)]
    {E : Type (u + 1)} [LargeCategory.{u} E] [HasFiniteLimits E]
    (F : D ⥤ GeometricMorphism (Type u) E) (W : E) (X : D ⥤ Type u) :
    ((invFromFun F).obj W ⟶ X) ≃ (W ⟶ endObj F X) := by
  have hcond_lift : ∀ θ : (invFromFun F).obj W ⟶ X,
      Pi.lift (fun d => (F.obj d).adj.homEquiv W (X.obj d) (θ.app d)) ≫ endLhs F X =
      Pi.lift (fun d => (F.obj d).adj.homEquiv W (X.obj d) (θ.app d)) ≫ endRhs F X := by
    intro θ
    apply Pi.hom_ext
    intro a
    simp only [endLhs, endRhs, Category.assoc, limit.lift_π, Fan.mk_pt, Fan.mk_π_app,
      limit.lift_π_assoc]
    have h1 : (F.obj a.src).adj.homEquiv W (X.obj a.src) (θ.app a.src) ≫
        (F.obj a.src).directImage.map (X.map a.hom) =
        (F.obj a.src).adj.homEquiv W (X.obj a.tgt) (θ.app a.src ≫ X.map a.hom) :=
      ((F.obj a.src).adj.homEquiv_naturality_right (θ.app a.src) (X.map a.hom)).symm
    have h2 : (F.obj a.tgt).adj.homEquiv W (X.obj a.tgt) (θ.app a.tgt) ≫
        (mateNatTrans (F.obj a.src).adj (F.obj a.tgt).adj (fMap F a.hom)).app (X.obj a.tgt) =
        (F.obj a.src).adj.homEquiv W (X.obj a.tgt) ((fMap F a.hom).app W ≫ θ.app a.tgt) :=
      (mateNatTrans_homEquiv (F.obj a.src).adj (F.obj a.tgt).adj (fMap F a.hom)
        W (X.obj a.tgt) (θ.app a.tgt)).symm
    exact h1.trans ((congrArg ((F.obj a.src).adj.homEquiv W (X.obj a.tgt))
      (θ.naturality a.hom).symm).trans h2.symm)
  refine
    { toFun := fun θ => equalizer.lift
        (Pi.lift fun d => (F.obj d).adj.homEquiv W (X.obj d) (θ.app d)) (hcond_lift θ)
      invFun := fun g =>
        { app := fun d => ((F.obj d).adj.homEquiv W (X.obj d)).symm
            (g ≫ equalizer.ι (endLhs F X) (endRhs F X) ≫
              Pi.π (fun d : D => (F.obj d).directImage.obj (X.obj d)) d)
          naturality := fun d₁ d₂ α => by
            let a : ArrowIdx D := ⟨d₁, d₂, α⟩
            apply ((F.obj d₁).adj.homEquiv W (X.obj d₂)).injective
            change (F.obj d₁).adj.homEquiv W (X.obj d₂) ((fMap F α).app W ≫ _) =
              (F.obj d₁).adj.homEquiv W (X.obj d₂) (_ ≫ X.map α)
            rw [mateNatTrans_homEquiv (F.obj d₁).adj (F.obj d₂).adj (fMap F α),
                Adjunction.homEquiv_naturality_right,
                Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            have hL : endLhs F X ≫
                Pi.π (fun b : ArrowIdx D => (F.obj b.src).directImage.obj (X.obj b.tgt)) a =
                Pi.π (fun d : D => (F.obj d).directImage.obj (X.obj d)) d₁ ≫
                  (F.obj d₁).directImage.map (X.map α) :=
              Pi.lift_π _ a
            have hR : endRhs F X ≫
                Pi.π (fun b : ArrowIdx D => (F.obj b.src).directImage.obj (X.obj b.tgt)) a =
                Pi.π (fun d : D => (F.obj d).directImage.obj (X.obj d)) d₂ ≫
                  (mateNatTrans (F.obj d₁).adj (F.obj d₂).adj (fMap F α)).app (X.obj d₂) :=
              Pi.lift_π _ a
            have hcond : (equalizer.ι (endLhs F X) (endRhs F X) ≫ endLhs F X) ≫
                Pi.π (fun b : ArrowIdx D => (F.obj b.src).directImage.obj (X.obj b.tgt)) a =
                (equalizer.ι (endLhs F X) (endRhs F X) ≫ endRhs F X) ≫
                Pi.π (fun b : ArrowIdx D => (F.obj b.src).directImage.obj (X.obj b.tgt)) a :=
              congrArg (fun k => k ≫ _) (equalizer.condition (endLhs F X) (endRhs F X))
            rw [Category.assoc, hL, Category.assoc, hR] at hcond
            let ι : endObj F X ⟶ (∏ᶜ fun d : D => (F.obj d).directImage.obj (X.obj d)) :=
              equalizer.ι (endLhs F X) (endRhs F X)
            let π₁ := Pi.π (fun d : D => (F.obj d).directImage.obj (X.obj d)) d₁
            let π₂ := Pi.π (fun d : D => (F.obj d).directImage.obj (X.obj d)) d₂
            have h1 : ι ≫ π₂ ≫
                (mateNatTrans (F.obj d₁).adj (F.obj d₂).adj (fMap F α)).app (X.obj d₂) =
                ι ≫ π₁ ≫ (F.obj d₁).directImage.map (X.map α) := hcond.symm
            calc
              (g ≫ ι ≫ π₂) ≫
                  (mateNatTrans (F.obj d₁).adj (F.obj d₂).adj (fMap F α)).app (X.obj d₂)
                  = g ≫ ι ≫ π₂ ≫
                      (mateNatTrans (F.obj d₁).adj (F.obj d₂).adj (fMap F α)).app (X.obj d₂) := by
                    simp only [Category.assoc]
              _ = g ≫ ι ≫ π₁ ≫ (F.obj d₁).directImage.map (X.map α) := by rw [h1]
              _ = (g ≫ ι ≫ π₁) ≫ (F.obj d₁).directImage.map (X.map α) := by
                    simp only [Category.assoc] }
      left_inv := fun θ => by
        ext d x
        have hproj : equalizer.lift
            (Pi.lift fun d => (F.obj d).adj.homEquiv W (X.obj d) (θ.app d)) (hcond_lift θ) ≫
            equalizer.ι (endLhs F X) (endRhs F X) ≫
            Pi.π (fun d : D => (F.obj d).directImage.obj (X.obj d)) d =
            (F.obj d).adj.homEquiv W (X.obj d) (θ.app d) := by
          rw [← Category.assoc, equalizer.lift_ι, Pi.lift_π]
        exact ConcreteCategory.congr_hom
          ((congrArg ((F.obj d).adj.homEquiv W (X.obj d)).symm hproj).trans
            (Equiv.symm_apply_apply _ _)) x
      right_inv := fun g => by
        apply equalizer.hom_ext
        apply Pi.hom_ext
        intro d
        rw [Category.assoc, equalizer.lift_ι_assoc, Pi.lift_π]
        exact (Equiv.apply_symm_apply _ _).trans (Category.assoc _ _ _).symm }

lemma endHomEquiv_naturality_left {D : Type u} [SmallCategory D] [Finite D]
    [∀ d₁ d₂ : D, Finite (d₁ ⟶ d₂)]
    {E : Type (u + 1)} [LargeCategory.{u} E] [HasFiniteLimits E]
    (F : D ⥤ GeometricMorphism (Type u) E) {W' W : E} (k : W' ⟶ W) (X : D ⥤ Type u)
    (g : W ⟶ endObj F X) :
    (endHomEquiv F W' X).symm (k ≫ g) = (invFromFun F).map k ≫ (endHomEquiv F W X).symm g := by
  ext d x
  have h1 : ((endHomEquiv F W' X).symm (k ≫ g)).app d =
      ((F.obj d).adj.homEquiv W' (X.obj d)).symm
        (k ≫ g ≫ equalizer.ι (endLhs F X) (endRhs F X) ≫
          Pi.π (fun d : D => (F.obj d).directImage.obj (X.obj d)) d) := by
    change ((F.obj d).adj.homEquiv W' (X.obj d)).symm ((k ≫ g) ≫ _) = _
    rw [Category.assoc]
  have h2 : ((invFromFun F).map k ≫ (endHomEquiv F W X).symm g).app d =
      (F.obj d).inverseImage.map k ≫ ((F.obj d).adj.homEquiv W (X.obj d)).symm
        (g ≫ equalizer.ι (endLhs F X) (endRhs F X) ≫
          Pi.π (fun d : D => (F.obj d).directImage.obj (X.obj d)) d) := rfl
  have h := Adjunction.homEquiv_naturality_left_symm (F.obj d).adj k
    (g ≫ equalizer.ι (endLhs F X) (endRhs F X) ≫
      Pi.π (fun d : D => (F.obj d).directImage.obj (X.obj d)) d)
  exact ConcreteCategory.congr_hom (h1.trans (h.trans h2.symm)) x

noncomputable def geomFromFun {D : Type u} [SmallCategory D] [Finite D]
    [∀ d₁ d₂ : D, Finite (d₁ ⟶ d₂)]
    {E : Type (u + 1)} [LargeCategory.{u} E] [HasFiniteLimits E]
    (F : D ⥤ GeometricMorphism (Type u) E) : GeometricMorphism (D ⥤ Type u) E :=
  let dir : (D ⥤ Type u) ⥤ E :=
    { obj := fun X => endObj F X
      map := fun {X Y} η =>
        endHomEquiv F (endObj F X) Y ((endHomEquiv F (endObj F X) X).symm (𝟙 _) ≫ η)
      map_id := fun X => by rw [Category.comp_id, Equiv.apply_symm_apply]
      map_comp := fun {X Y Z} η₁ η₂ => by
        apply (endHomEquiv F (endObj F X) Z).symm.injective
        rw [Equiv.symm_apply_apply, endHomEquiv_naturality_left, Equiv.symm_apply_apply]
        have h1 : (invFromFun F).map
            (endHomEquiv F (endObj F X) Y ((endHomEquiv F (endObj F X) X).symm (𝟙 _) ≫ η₁)) ≫
            (endHomEquiv F (endObj F Y) Y).symm (𝟙 _) =
            (endHomEquiv F (endObj F X) X).symm (𝟙 _) ≫ η₁ := by
          rw [← endHomEquiv_naturality_left, Category.comp_id, Equiv.symm_apply_apply]
        rw [← Category.assoc ((invFromFun F).map _), h1, Category.assoc] }
  { inverseImage := invFromFun F
    directImage := dir
    adj := Adjunction.mkOfHomEquiv
      { homEquiv := fun W X => endHomEquiv F W X
        homEquiv_naturality_left_symm := fun k g => endHomEquiv_naturality_left F k _ g
        homEquiv_naturality_right := fun {W X Y} θ η => by
          apply (endHomEquiv F W Y).symm.injective
          simp only [dir, Equiv.symm_apply_apply, endHomEquiv_naturality_left]
          rw [← Category.assoc ((invFromFun F).map _), ← endHomEquiv_naturality_left,
              Category.comp_id, Equiv.symm_apply_apply] }
    preservesFiniteLimits := preservesFiniteLimits_invFromFun F }

def funFromGeom {D : Type u} [SmallCategory D]
    {E : Type (u + 1)} [LargeCategory.{u} E]
    (f : GeometricMorphism (D ⥤ Type u) E) : D ⥤ GeometricMorphism (Type u) E where
  obj d :=
    { inverseImage := f.inverseImage ⋙ (evaluation D (Type u)).obj d
      directImage := ranObj d ⋙ f.directImage
      adj := f.adj.comp (evalRanAdj d)
      preservesFiniteLimits := by
        have := f.preservesFiniteLimits
        exact comp_preservesFiniteLimits _ _ }
  map α := Functor.whiskerLeft f.inverseImage ((evaluation D (Type u)).map α)

noncomputable def geomPresheafEquivFun (D : Type u) [SmallCategory D] [Finite D]
    [∀ d₁ d₂ : D, Finite (d₁ ⟶ d₂)]
    (E : Type (u + 1)) [LargeCategory.{u} E] [HasFiniteLimits E] :
    _root_.Quotient (geomMorphSetoid (D ⥤ Type u) E) ≃
    _root_.Quotient (funIsoSetoid D (GeometricMorphism (Type u) E)) where
  toFun := Quotient.lift (fun f => Quotient.mk _ (funFromGeom f)) (by
    rintro f g ⟨e⟩
    apply Quotient.sound
    refine ⟨NatIso.ofComponents
      (fun d => (geomMorphIsoEquiv _ _).symm
        (Functor.isoWhiskerRight e ((evaluation D (Type u)).obj d)))
      (fun α => ?_)⟩
    change Functor.whiskerLeft f.inverseImage ((evaluation D (Type u)).map α) ≫
        Functor.whiskerRight e.hom ((evaluation D (Type u)).obj _) =
      Functor.whiskerRight e.hom ((evaluation D (Type u)).obj _) ≫
        Functor.whiskerLeft g.inverseImage ((evaluation D (Type u)).map α)
    ext W x
    exact ConcreteCategory.congr_hom ((e.hom.app W).naturality α) x)
  invFun := Quotient.lift (fun F => Quotient.mk _ (geomFromFun F)) (by
    rintro F G ⟨e⟩
    apply Quotient.sound
    refine ⟨NatIso.ofComponents
      (fun W => NatIso.ofComponents
        (fun d => (geomMorphIsoEquiv _ _ (e.app d)).app W)
        (fun {d₁ d₂} α => ?_))
      (fun {W₁ W₂} k => ?_)⟩
    · have h : fMap F α ≫ (geomMorphIsoEquiv _ _ (e.app d₂)).hom =
          (geomMorphIsoEquiv _ _ (e.app d₁)).hom ≫ fMap G α := e.hom.naturality α
      exact NatTrans.congr_app h W
    · ext d x
      exact ConcreteCategory.congr_hom ((geomMorphIsoEquiv _ _ (e.app d)).hom.naturality k) x)
  left_inv := Quotient.ind fun f => Quotient.sound ⟨Iso.refl f.inverseImage⟩
  right_inv := Quotient.ind fun F => Quotient.sound
    ⟨NatIso.ofComponents
      (fun d => (geomMorphIsoEquiv ((funFromGeom (geomFromFun F)).obj d) (F.obj d)).symm
        (Iso.refl (F.obj d).inverseImage))
      (fun α => by
        change fMap F α ≫ 𝟙 (F.obj _).inverseImage = 𝟙 (F.obj _).inverseImage ≫ fMap F α
        rw [Category.comp_id, Category.id_comp])⟩

end FinitePresheafGeom

/-! ### Section 5: The 5-poset counting contradiction -/

section FivePosets

instance instPartialOrderULift (P : Type) [PartialOrder P] : PartialOrder (ULift.{u} P) :=
  PartialOrder.lift ULift.down (fun _ _ => ULift.ext _ _)

lemma card_funIso_poset {E : Type (u + 1)} [LargeCategory.{u} E] [HasFiniteLimits E]
    (hclass : ∀ (T : Type (u + 1)) [LargeCategory.{u} T] [HasFiniteLimits T],
      IsGrothendieckTopos.{u} T →
      ∀ (c : Subobject.Classifier T),
        Nonempty (_root_.Quotient (geomMorphSetoid T E) ≃ LawvereTierneyTopology c))
    (P : Type) [PartialOrder P] [Fintype P] :
    Nonempty (_root_.Quotient (funIsoSetoid (ULift.{u} P) (GeometricMorphism (Type u) E)) ≃
      Set (ULift.{u} P)) := by
  let D : Type u := (ULift.{u} (OrderDual P))ᵒᵖ
  let _ : Fintype (ULift.{u} (OrderDual P)) := Fintype.ofEquiv (OrderDual P) Equiv.ulift.symm
  have : Finite D := Finite.of_equiv (ULift.{u} (OrderDual P))
    { toFun := fun x => op x, invFun := fun x => unop x,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have : ∀ d₁ d₂ : D, Finite (d₁ ⟶ d₂) := fun _ _ => inferInstance
  rcases hclass (D ⥤ Type u) (isGrothendieckTopos_presheaf (ULift.{u} (OrderDual P)))
    (Presheaf.classifier (ULift.{u} (OrderDual P))) with ⟨eClass⟩
  let eGeom := geomPresheafEquivFun D E
  let eLT := ltEquivGrothendieck (ULift.{u} (OrderDual P))
  let eSet := posetGrothendieckEquivSet (ULift.{u} (OrderDual P))
  let catEq : D ≌ ULift.{u} P :=
    { functor :=
        { obj := fun d => ULift.up (OrderDual.ofDual d.unop.down)
          map := fun f => homOfLE (show _ ≤ _ from leOfHom f.unop) }
      inverse :=
        { obj := fun p => op (ULift.up (OrderDual.toDual p.down))
          map := fun f => (homOfLE (show _ ≤ _ from leOfHom f)).op }
      unitIso := NatIso.ofComponents (fun _ => Iso.refl _)
      counitIso := NatIso.ofComponents (fun _ => Iso.refl _) }
  let Q := GeometricMorphism (Type u) E
  let eFun : _root_.Quotient (funIsoSetoid D Q) ≃
      _root_.Quotient (funIsoSetoid (ULift.{u} P) Q) :=
    { toFun := Quotient.lift (fun F => Quotient.mk _ (catEq.inverse ⋙ F)) (by
        rintro F G ⟨e⟩; exact Quotient.sound ⟨Functor.isoWhiskerLeft catEq.inverse e⟩)
      invFun := Quotient.lift (fun F => Quotient.mk _ (catEq.functor ⋙ F)) (by
        rintro F G ⟨e⟩; exact Quotient.sound ⟨Functor.isoWhiskerLeft catEq.functor e⟩)
      left_inv := Quotient.ind fun F => Quotient.sound
        ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight catEq.unitIso.symm F ≪≫
          Functor.leftUnitor F⟩
      right_inv := Quotient.ind fun F => Quotient.sound
        ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight catEq.counitIso F ≪≫
          Functor.leftUnitor F⟩ }
  let eElem : ULift.{u} (OrderDual P) ≃ ULift.{u} P :=
    Equiv.ulift.trans (OrderDual.toDual.symm.trans Equiv.ulift.symm)
  let eSetP : Set (ULift.{u} (OrderDual P)) ≃ Set (ULift.{u} P) := Equiv.Set.congr eElem
  exact ⟨eFun.symm.trans (eGeom.symm.trans (eClass.trans (eLT.trans (eSet.trans eSetP))))⟩

lemma card_funIso_eq {Q : Type (u + 1)} [SmallCategory Q]
    (P : Type) [PartialOrder P] [Fintype P]
    (h : Nonempty (_root_.Quotient (funIsoSetoid (ULift.{u} P) Q) ≃ Set (ULift.{u} P))) :
    Finite (_root_.Quotient (funIsoSetoid (ULift.{u} P) Q)) ∧
      Nat.card (_root_.Quotient (funIsoSetoid (ULift.{u} P) Q)) = 2 ^ Fintype.card P := by
  rcases h with ⟨e⟩
  let _ : Fintype (ULift.{u} P) := Fintype.ofEquiv P Equiv.ulift.symm
  have hfin : Finite (_root_.Quotient (funIsoSetoid (ULift.{u} P) Q)) := Finite.of_equiv _ e.symm
  have hcard : Nat.card (_root_.Quotient (funIsoSetoid (ULift.{u} P) Q)) = 2 ^ Fintype.card P := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_set,
        Fintype.card_congr Equiv.ulift]
  exact ⟨hfin, hcard⟩

def morSetoid {Q : Type (u + 1)} [SmallCategory Q] (x y : Q) : Setoid (x ⟶ y) where
  r f g := ∃ (u : x ≅ x) (v : y ≅ y), u.hom ≫ g = f ≫ v.hom
  iseqv :=
    { refl := fun f => ⟨Iso.refl x, Iso.refl y, by simp⟩
      symm := fun {f g} ⟨u, v, h⟩ => ⟨u.symm, v.symm, by
        have h1 : u.inv ≫ (u.hom ≫ g) ≫ v.inv = u.inv ≫ (f ≫ v.hom) ≫ v.inv := by rw [h]
        simpa [Category.assoc] using h1.symm⟩
      trans := fun ⟨u₁, v₁, h₁⟩ ⟨u₂, v₂, h₂⟩ => ⟨u₁.trans u₂, v₁.trans v₂, by
        simp only [Iso.trans_hom, Category.assoc, h₂]
        rw [← Category.assoc, h₁, Category.assoc]⟩ }

abbrev MorQuot {Q : Type (u + 1)} [SmallCategory Q] (x y : Q) :=
  _root_.Quotient (morSetoid x y)

lemma morQuot_eq_id_iff_isIso {Q : Type (u + 1)} [SmallCategory Q] {x : Q} (f : x ⟶ x) :
    (Quotient.mk (morSetoid x x) f = Quotient.mk (morSetoid x x) (𝟙 x)) ↔ IsIso f := by
  refine ⟨fun hq => ?_, fun _ => Quotient.sound ⟨asIso f, Iso.refl x, by simp⟩⟩
  rcases Quotient.exact hq with ⟨u, v, h⟩
  rw [Category.comp_id] at h
  have hf : f = u.hom ≫ v.inv := by rw [h, Category.assoc, v.hom_inv_id, Category.comp_id]
  rw [hf]
  infer_instance

lemma iso_of_both_comp_isIso {Q : Type (u + 1)} [SmallCategory Q] {x y : Q}
    (f : x ⟶ y) (g : y ⟶ x) [IsIso (f ≫ g)] [IsIso (g ≫ f)] : Nonempty (x ≅ y) := by
  let r : y ⟶ x := g ≫ inv (f ≫ g)
  let l : y ⟶ x := inv (g ≫ f) ≫ g
  have hfr : f ≫ r = 𝟙 x := by simp [r, ← Category.assoc]
  have hlf : l ≫ f = 𝟙 y := by simp [l, Category.assoc]
  have hlr : l = r := by
    calc l = l ≫ 𝟙 x := (Category.comp_id l).symm
      _ = l ≫ (f ≫ r) := by rw [hfr]
      _ = (l ≫ f) ≫ r := (Category.assoc l f r).symm
      _ = 𝟙 y ≫ r := by rw [hlf]
      _ = r := Category.id_comp r
  exact ⟨⟨f, r, hfr, hlr ▸ hlf⟩⟩

lemma not_isIso_self_comp {Q : Type (u + 1)} [SmallCategory Q] {x : Q}
    {e : x ⟶ x} (he : ¬ IsIso e) : ¬ IsIso (e ≫ e) := by
  intro _
  let r : x ⟶ x := e ≫ inv (e ≫ e)
  let l : x ⟶ x := inv (e ≫ e) ≫ e
  have her : e ≫ r = 𝟙 x := by simp [r, ← Category.assoc]
  have hle : l ≫ e = 𝟙 x := by simp [l, Category.assoc]
  have hlr : l = r := by
    calc l = l ≫ (e ≫ r) := by rw [her, Category.comp_id]
      _ = r := by rw [← Category.assoc, hle, Category.id_comp]
  exact he ⟨⟨r, her, hlr ▸ hle⟩⟩

/-- The 3-element V-shaped poset `{bot, left, right}` with `bot < left` and `bot < right`. -/
inductive VPoset : Type
  | bot : VPoset
  | left : VPoset
  | right : VPoset
  deriving DecidableEq

def vposetEquivFin3 : VPoset ≃ Fin 3 where
  toFun | .bot => 0 | .left => 1 | .right => 2
  invFun | 0 => .bot | 1 => .left | 2 => .right
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype VPoset := Fintype.ofEquiv (Fin 3) vposetEquivFin3.symm

def vLe : VPoset → VPoset → Prop
  | .bot, _ => True
  | .left, .left => True
  | .right, .right => True
  | _, _ => False

instance : PartialOrder VPoset where
  le := vLe
  le_refl x := by cases x <;> trivial
  le_trans a b c := by cases a <;> cases b <;> cases c <;> simp [vLe]
  le_antisymm a b := by cases a <;> cases b <;> simp [vLe]

lemma two_objects {Q : Type (u + 1)} [SmallCategory Q]
    (h1 : Nonempty (_root_.Quotient (funIsoSetoid (ULift.{u} (Fin 1)) Q) ≃
      Set (ULift.{u} (Fin 1)))) :
    ∃ a b : Q, ¬ Nonempty (a ≅ b) ∧ ∀ x : Q, Nonempty (x ≅ a) ∨ Nonempty (x ≅ b) := by
  rcases card_funIso_eq (Q := Q) (Fin 1) h1 with ⟨hfin, hcard⟩
  have h2 : Nat.card (_root_.Quotient (funIsoSetoid (ULift.{u} (Fin 1)) Q)) = 2 := by
    simpa using hcard
  have : Finite (_root_.Quotient (funIsoSetoid (ULift.{u} (Fin 1)) Q)) := hfin
  let _ : Fintype (_root_.Quotient (funIsoSetoid (ULift.{u} (Fin 1)) Q)) := Fintype.ofFinite _
  let e : _root_.Quotient (funIsoSetoid (ULift.{u} (Fin 1)) Q) ≃ Fin 2 :=
    Fintype.equivFinOfCardEq (by rwa [← Nat.card_eq_fintype_card])
  let F0 : ULift.{u} (Fin 1) ⥤ Q := (e.symm 0).out
  let F1 : ULift.{u} (Fin 1) ⥤ Q := (e.symm 1).out
  refine ⟨F0.obj ⟨0⟩, F1.obj ⟨0⟩, ?_, ?_⟩
  · rintro ⟨i⟩
    have hq : Quotient.mk (funIsoSetoid (ULift.{u} (Fin 1)) Q) F0 =
        Quotient.mk (funIsoSetoid (ULift.{u} (Fin 1)) Q) F1 := by
      apply Quotient.sound
      refine ⟨NatIso.ofComponents
        (fun p => by
          have hp : p = ⟨0⟩ := ULift.ext _ _ (Subsingleton.elim _ _)
          subst hp; exact i)
        (fun {p q} f => by
          have hp : p = ⟨0⟩ := ULift.ext _ _ (Subsingleton.elim _ _)
          have hq' : q = ⟨0⟩ := ULift.ext _ _ (Subsingleton.elim _ _)
          subst hp; subst hq'
          have hf : f = 𝟙 _ := Subsingleton.elim _ _
          subst hf; simp)⟩
    rw [Quotient.out_eq, Quotient.out_eq] at hq
    have : (0 : Fin 2) = 1 := e.symm.injective hq
    omega
  · intro x
    let Fx : ULift.{u} (Fin 1) ⥤ Q := (Functor.const _).obj x
    let qx := Quotient.mk (funIsoSetoid (ULift.{u} (Fin 1)) Q) Fx
    have hi : e qx = 0 ∨ e qx = 1 := by
      have hlt := (e qx).isLt
      rcases e qx with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 := by omega
      rcases this with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hi with h0 | h1
    · left
      have hq : qx = Quotient.mk _ F0 := by
        rw [Quotient.out_eq]; exact e.injective (by simp [h0])
      rcases Quotient.exact hq with ⟨iso⟩
      exact ⟨iso.app ⟨0⟩⟩
    · right
      have hq : qx = Quotient.mk _ F1 := by
        rw [Quotient.out_eq]; exact e.injective (by simp [h1])
      rcases Quotient.exact hq with ⟨iso⟩
      exact ⟨iso.app ⟨0⟩⟩

def mkArrowFun {Q : Type (u + 1)} [SmallCategory Q] {x y : Q} (f : x ⟶ y) :
    ULift.{u} Bool ⥤ Q where
  obj p := match p.down with | false => x | true => y
  map {p q} h :=
    match p, q, (show p.down ≤ q.down from show p ≤ q from leOfHom h) with
    | ⟨false⟩, ⟨false⟩, _ => 𝟙 x
    | ⟨false⟩, ⟨true⟩, _ => f
    | ⟨true⟩, ⟨true⟩, _ => 𝟙 y
    | ⟨true⟩, ⟨false⟩, h => False.elim (not_lt_of_ge h Bool.false_lt_true)
  map_id p := by rcases p with ⟨_ | _⟩ <;> rfl
  map_comp {p q r} h₁ h₂ := by
    have h1 : p.down ≤ q.down := show p ≤ q from leOfHom h₁
    have h2 : q.down ≤ r.down := show q ≤ r from leOfHom h₂
    rcases p with ⟨_ | _⟩ <;> rcases q with ⟨_ | _⟩ <;> rcases r with ⟨_ | _⟩ <;>
      first
      | exact False.elim (not_lt_of_ge h1 Bool.false_lt_true)
      | exact False.elim (not_lt_of_ge h2 Bool.false_lt_true)
      | simp [Category.id_comp, Category.comp_id]

lemma mkArrowFun_congr {Q : Type (u + 1)} [SmallCategory Q] {x y : Q} {f g : x ⟶ y}
    (hfg : morSetoid x y f g) :
    Quotient.mk (funIsoSetoid (ULift.{u} Bool) Q) (mkArrowFun f) =
      Quotient.mk (funIsoSetoid (ULift.{u} Bool) Q) (mkArrowFun g) := by
  rcases hfg with ⟨u, v, h⟩
  refine Quotient.sound ⟨NatIso.ofComponents
    (fun p => match p with | ⟨false⟩ => u | ⟨true⟩ => v) ?_⟩
  rintro ⟨_ | _⟩ ⟨_ | _⟩ k
  · simp [mkArrowFun]
  · exact h.symm
  · exact False.elim (not_lt_of_ge (show true ≤ false from show (⟨true⟩ : ULift.{u} Bool) ≤ ⟨false⟩ from leOfHom k) Bool.false_lt_true)
  · simp [mkArrowFun]

noncomputable def fourMorEquivArrow {Q : Type (u + 1)} [SmallCategory Q] {a b : Q}
    (hab : ¬ Nonempty (a ≅ b))
    (hall : ∀ x : Q, Nonempty (x ≅ a) ∨ Nonempty (x ≅ b)) :
    ((MorQuot a a ⊕ MorQuot a b) ⊕ (MorQuot b a ⊕ MorQuot b b)) ≃
      _root_.Quotient (funIsoSetoid (ULift.{u} Bool) Q) := by
  let toQ : ((MorQuot a a ⊕ MorQuot a b) ⊕ (MorQuot b a ⊕ MorQuot b b)) →
      _root_.Quotient (funIsoSetoid (ULift.{u} Bool) Q)
    | .inl (.inl q) => Quotient.lift (fun f => Quotient.mk _ (mkArrowFun f))
        (fun _ _ => mkArrowFun_congr) q
    | .inl (.inr q) => Quotient.lift (fun f => Quotient.mk _ (mkArrowFun f))
        (fun _ _ => mkArrowFun_congr) q
    | .inr (.inl q) => Quotient.lift (fun f => Quotient.mk _ (mkArrowFun f))
        (fun _ _ => mkArrowFun_congr) q
    | .inr (.inr q) => Quotient.lift (fun f => Quotient.mk _ (mkArrowFun f))
        (fun _ _ => mkArrowFun_congr) q
  refine Equiv.ofBijective toQ ⟨?_, ?_⟩
  · have hrel : ∀ {x y x' y' : Q} (f : x ⟶ y) (g : x' ⟶ y'),
        Quotient.mk (funIsoSetoid (ULift.{u} Bool) Q) (mkArrowFun f) =
          Quotient.mk (funIsoSetoid (ULift.{u} Bool) Q) (mkArrowFun g) →
        ∃ (u : x ≅ x') (v : y ≅ y'), u.hom ≫ g = f ≫ v.hom := by
      intro x y x' y' f g hq
      rcases Quotient.exact hq with ⟨e⟩
      exact ⟨e.app ⟨false⟩, e.app ⟨true⟩,
        (e.hom.naturality (homOfLE (show (⟨false⟩ : ULift.{u} Bool) ≤ ⟨true⟩ from
          Bool.false_le true))).symm⟩
    rintro ((q1 | q1) | (q1 | q1)) ((q2 | q2) | (q2 | q2)) <;>
      refine Quotient.inductionOn₂ q1 q2 (fun f g h => ?_)
    all_goals
      rcases hrel f g h with ⟨u, v, huv⟩
      first
      | exact congrArg _ (congrArg _ (Quotient.sound ⟨u, v, huv⟩))
      | exact False.elim (hab ⟨u⟩)
      | exact False.elim (hab ⟨u.symm⟩)
      | exact False.elim (hab ⟨v⟩)
      | exact False.elim (hab ⟨v.symm⟩)
  · refine Quotient.ind fun F => ?_
    let k01 : (⟨false⟩ : ULift.{u} Bool) ⟶ ⟨true⟩ :=
      homOfLE (show (⟨false⟩ : ULift.{u} Bool) ≤ ⟨true⟩ from Bool.false_le true)
    have hiso : ∀ {x y : Q} (u : x ≅ F.obj ⟨false⟩) (v : y ≅ F.obj ⟨true⟩),
        Quotient.mk (funIsoSetoid (ULift.{u} Bool) Q)
          (mkArrowFun (u.hom ≫ F.map k01 ≫ v.inv)) = Quotient.mk _ F := by
      intro x y u v
      refine Quotient.sound ⟨NatIso.ofComponents
        (fun p => match p with | ⟨false⟩ => u | ⟨true⟩ => v) ?_⟩
      rintro ⟨_ | _⟩ ⟨_ | _⟩ k
      · have hk : k = 𝟙 _ := Subsingleton.elim _ _
        subst hk; simp [mkArrowFun]
      · have hk : k = k01 := Subsingleton.elim _ _
        subst hk; simp [mkArrowFun, Category.assoc]
      · exact False.elim (not_lt_of_ge (show true ≤ false from
          show (⟨true⟩ : ULift.{u} Bool) ≤ ⟨false⟩ from leOfHom k) Bool.false_lt_true)
      · have hk : k = 𝟙 _ := Subsingleton.elim _ _
        subst hk; simp [mkArrowFun]
    rcases hall (F.obj ⟨false⟩) with h0 | h0 <;> rcases hall (F.obj ⟨true⟩) with h1 | h1
    · rcases h0 with ⟨u⟩; rcases h1 with ⟨v⟩
      exact ⟨.inl (.inl (Quotient.mk _ (u.symm.hom ≫ F.map k01 ≫ v.symm.inv))),
        hiso u.symm v.symm⟩
    · rcases h0 with ⟨u⟩; rcases h1 with ⟨v⟩
      exact ⟨.inl (.inr (Quotient.mk _ (u.symm.hom ≫ F.map k01 ≫ v.symm.inv))),
        hiso u.symm v.symm⟩
    · rcases h0 with ⟨u⟩; rcases h1 with ⟨v⟩
      exact ⟨.inr (.inl (Quotient.mk _ (u.symm.hom ≫ F.map k01 ≫ v.symm.inv))),
        hiso u.symm v.symm⟩
    · rcases h0 with ⟨u⟩; rcases h1 with ⟨v⟩
      exact ⟨.inr (.inr (Quotient.mk _ (u.symm.hom ≫ F.map k01 ≫ v.symm.inv))),
        hiso u.symm v.symm⟩

def mkVFun {Q : Type (u + 1)} [SmallCategory Q] {x y₁ y₂ : Q}
    (f₁ : x ⟶ y₁) (f₂ : x ⟶ y₂) : ULift.{u} VPoset ⥤ Q where
  obj p := match p.down with | .bot => x | .left => y₁ | .right => y₂
  map {p q} h :=
    match p, q, (show vLe p.down q.down from show p ≤ q from leOfHom h) with
    | ⟨.bot⟩, ⟨.bot⟩, _ => 𝟙 x
    | ⟨.bot⟩, ⟨.left⟩, _ => f₁
    | ⟨.bot⟩, ⟨.right⟩, _ => f₂
    | ⟨.left⟩, ⟨.left⟩, _ => 𝟙 y₁
    | ⟨.right⟩, ⟨.right⟩, _ => 𝟙 y₂
    | ⟨.left⟩, ⟨.bot⟩, h => False.elim h
    | ⟨.left⟩, ⟨.right⟩, h => False.elim h
    | ⟨.right⟩, ⟨.bot⟩, h => False.elim h
    | ⟨.right⟩, ⟨.left⟩, h => False.elim h
  map_id p := by rcases p with ⟨_ | _ | _⟩ <;> rfl
  map_comp {p q r} h₁ h₂ := by
    have h1 : vLe p.down q.down := show p ≤ q from leOfHom h₁
    have h2 : vLe q.down r.down := show q ≤ r from leOfHom h₂
    rcases p with ⟨_ | _ | _⟩ <;> rcases q with ⟨_ | _ | _⟩ <;> rcases r with ⟨_ | _ | _⟩ <;>
      first | exact False.elim h1 | exact False.elim h2 | simp [Category.id_comp, Category.comp_id]

lemma vposet_bound {Q : Type (u + 1)} [SmallCategory Q] {a b : Q}
    (hab : ¬ Nonempty (a ≅ b))
    [Finite (MorQuot a a)] [Finite (MorQuot a b)]
    [Finite (MorQuot b a)] [Finite (MorQuot b b)]
    (hV : Nonempty (_root_.Quotient (funIsoSetoid (ULift.{u} VPoset) Q) ≃
      Set (ULift.{u} VPoset))) :
    (Nat.card (MorQuot a a) + Nat.card (MorQuot a b)) ^ 2 +
    (Nat.card (MorQuot b b) + Nat.card (MorQuot b a)) ^ 2 ≤ 8 := by
  rcases card_funIso_eq (Q := Q) VPoset hV with ⟨hfinV, hcardV⟩
  have h8 : Nat.card (_root_.Quotient (funIsoSetoid (ULift.{u} VPoset) Q)) = 8 := by
    have hc : Fintype.card VPoset = 3 := (Fintype.card_congr vposetEquivFin3).trans (Fintype.card_fin 3)
    rw [hcardV, hc]
    rfl
  let pickA : MorQuot a a ⊕ MorQuot a b → Σ y : Bool, (a ⟶ bif y then a else b)
    | .inl q => ⟨true, q.out⟩
    | .inr q => ⟨false, q.out⟩
  let pickB : MorQuot b b ⊕ MorQuot b a → Σ y : Bool, (b ⟶ bif y then b else a)
    | .inl q => ⟨true, q.out⟩
    | .inr q => ⟨false, q.out⟩
  let emb : (((MorQuot a a ⊕ MorQuot a b) × (MorQuot a a ⊕ MorQuot a b)) ⊕
             ((MorQuot b b ⊕ MorQuot b a) × (MorQuot b b ⊕ MorQuot b a))) →
      _root_.Quotient (funIsoSetoid (ULift.{u} VPoset) Q)
    | .inl (s₁, s₂) => Quotient.mk _ (mkVFun (pickA s₁).2 (pickA s₂).2)
    | .inr (s₁, s₂) => Quotient.mk _ (mkVFun (pickB s₁).2 (pickB s₂).2)
  have hinj : Function.Injective emb := by
    have hV_iso : ∀ {x y₁ y₂ x' y₁' y₂' : Q}
        (f₁ : x ⟶ y₁) (f₂ : x ⟶ y₂) (g₁ : x' ⟶ y₁') (g₂ : x' ⟶ y₂'),
        Quotient.mk (funIsoSetoid (ULift.{u} VPoset) Q) (mkVFun f₁ f₂) =
          Quotient.mk (funIsoSetoid (ULift.{u} VPoset) Q) (mkVFun g₁ g₂) →
        Nonempty (x ≅ x') ∧
          (∃ (u : x ≅ x') (v₁ : y₁ ≅ y₁'), u.hom ≫ g₁ = f₁ ≫ v₁.hom) ∧
          (∃ (u : x ≅ x') (v₂ : y₂ ≅ y₂'), u.hom ≫ g₂ = f₂ ≫ v₂.hom) := by
      intro x y₁ y₂ x' y₁' y₂' f₁ f₂ g₁ g₂ hq
      rcases Quotient.exact hq with ⟨e⟩
      have hn1 := e.hom.naturality
        (homOfLE (show (⟨.bot⟩ : ULift.{u} VPoset) ≤ ⟨.left⟩ from trivial))
      have hn2 := e.hom.naturality
        (homOfLE (show (⟨.bot⟩ : ULift.{u} VPoset) ≤ ⟨.right⟩ from trivial))
      exact ⟨⟨e.app ⟨.bot⟩⟩,
        ⟨e.app ⟨.bot⟩, e.app ⟨.left⟩, hn1.symm⟩,
        ⟨e.app ⟨.bot⟩, e.app ⟨.right⟩, hn2.symm⟩⟩
    have hA : ∀ s s' : MorQuot a a ⊕ MorQuot a b,
        (∃ (u : a ≅ a) (v : (bif (pickA s).1 then a else b) ≅ (bif (pickA s').1 then a else b)),
          u.hom ≫ (pickA s').2 = (pickA s).2 ≫ v.hom) → s = s' := by
      rintro (q | q) (q' | q') ⟨u, v, h⟩
      · refine congrArg Sum.inl ?_
        rw [← Quotient.out_eq q, ← Quotient.out_eq q']
        exact Quotient.sound ⟨u, v, h⟩
      · exact False.elim (hab ⟨v⟩)
      · exact False.elim (hab ⟨v.symm⟩)
      · refine congrArg Sum.inr ?_
        rw [← Quotient.out_eq q, ← Quotient.out_eq q']
        exact Quotient.sound ⟨u, v, h⟩
    have hB : ∀ s s' : MorQuot b b ⊕ MorQuot b a,
        (∃ (u : b ≅ b) (v : (bif (pickB s).1 then b else a) ≅ (bif (pickB s').1 then b else a)),
          u.hom ≫ (pickB s').2 = (pickB s).2 ≫ v.hom) → s = s' := by
      rintro (q | q) (q' | q') ⟨u, v, h⟩
      · refine congrArg Sum.inl ?_
        rw [← Quotient.out_eq q, ← Quotient.out_eq q']
        exact Quotient.sound ⟨u, v, h⟩
      · exact False.elim (hab ⟨v.symm⟩)
      · exact False.elim (hab ⟨v⟩)
      · refine congrArg Sum.inr ?_
        rw [← Quotient.out_eq q, ← Quotient.out_eq q']
        exact Quotient.sound ⟨u, v, h⟩
    rintro (⟨s₁, s₂⟩ | ⟨s₁, s₂⟩) (⟨t₁, t₂⟩ | ⟨t₁, t₂⟩) h
    · rcases hV_iso _ _ _ _ h with ⟨_, h1, h2⟩
      exact congrArg Sum.inl (Prod.ext (hA s₁ t₁ h1) (hA s₂ t₂ h2))
    · rcases hV_iso _ _ _ _ h with ⟨hx, _, _⟩
      exact False.elim (hab hx)
    · rcases hV_iso _ _ _ _ h with ⟨⟨ix⟩, _, _⟩
      exact False.elim (hab ⟨ix.symm⟩)
    · rcases hV_iso _ _ _ _ h with ⟨_, h1, h2⟩
      exact congrArg Sum.inr (Prod.ext (hB s₁ t₁ h1) (hB s₂ t₂ h2))
  have : Finite (_root_.Quotient (funIsoSetoid (ULift.{u} VPoset) Q)) := hfinV
  have hle := Nat.card_le_card_of_injective emb hinj
  rw [h8] at hle
  simp only [Nat.card_sum, Nat.card_prod] at hle
  nlinarith

lemma lambda_bound {Q : Type (u + 1)} [SmallCategory Q] {a b : Q}
    (hab : ¬ Nonempty (a ≅ b))
    [Finite (MorQuot a a)] [Finite (MorQuot a b)]
    [Finite (MorQuot b a)] [Finite (MorQuot b b)]
    (hL : Nonempty (_root_.Quotient (funIsoSetoid (ULift.{u} (OrderDual VPoset)) Q) ≃
      Set (ULift.{u} (OrderDual VPoset)))) :
    (Nat.card (MorQuot a a) + Nat.card (MorQuot b a)) ^ 2 +
    (Nat.card (MorQuot b b) + Nat.card (MorQuot a b)) ^ 2 ≤ 8 := by
  have hab_op : ¬ Nonempty ((op a : Qᵒᵖ) ≅ op b) := fun ⟨i⟩ => hab ⟨i.unop.symm⟩
  let opMorEquiv : ∀ x y : Q, MorQuot x y ≃ MorQuot (op y : Qᵒᵖ) (op x) := fun x y =>
    { toFun := Quotient.lift (fun f => Quotient.mk _ f.op) (by
        rintro f g ⟨u, v, h⟩
        refine Quotient.sound ⟨v.op.symm, u.op.symm, ?_⟩
        change (g ≫ v.inv).op = (u.inv ≫ f).op
        apply congrArg Quiver.Hom.op
        have h1 : u.inv ≫ (u.hom ≫ g) ≫ v.inv = u.inv ≫ (f ≫ v.hom) ≫ v.inv := by rw [h]
        simpa [Category.assoc] using h1)
      invFun := Quotient.lift (fun f => Quotient.mk _ f.unop) (by
        rintro f g ⟨u, v, h⟩
        refine Quotient.sound ⟨v.unop.symm, u.unop.symm, ?_⟩
        have hu : g.unop ≫ u.hom.unop = v.hom.unop ≫ f.unop := congrArg Quiver.Hom.unop h
        change v.inv.unop ≫ g.unop = f.unop ≫ u.inv.unop
        have h1 : v.inv.unop ≫ (g.unop ≫ u.hom.unop) ≫ u.inv.unop =
            v.inv.unop ≫ (v.hom.unop ≫ f.unop) ≫ u.inv.unop := by rw [hu]
        have hv : v.inv.unop ≫ v.hom.unop = 𝟙 x := congrArg Quiver.Hom.unop v.hom_inv_id
        have hu' : u.hom.unop ≫ u.inv.unop = 𝟙 y := congrArg Quiver.Hom.unop u.inv_hom_id
        rw [Category.assoc, hu', Category.comp_id,
            Category.assoc, ← Category.assoc v.inv.unop, hv, Category.id_comp] at h1
        exact h1)
      left_inv := Quotient.ind fun _ => rfl
      right_inv := Quotient.ind fun _ => rfl }
  have : Finite (MorQuot (op a : Qᵒᵖ) (op a)) := Finite.of_equiv _ (opMorEquiv a a)
  have : Finite (MorQuot (op a : Qᵒᵖ) (op b)) := Finite.of_equiv _ (opMorEquiv b a)
  have : Finite (MorQuot (op b : Qᵒᵖ) (op a)) := Finite.of_equiv _ (opMorEquiv a b)
  have : Finite (MorQuot (op b : Qᵒᵖ) (op b)) := Finite.of_equiv _ (opMorEquiv b b)
  rcases hL with ⟨eL⟩
  let dToV : ULift.{u} (OrderDual VPoset) ⥤ (ULift.{u} VPoset)ᵒᵖ :=
    { obj := fun p => op ⟨OrderDual.ofDual p.down⟩
      map := fun {p q} h => (homOfLE (show (⟨OrderDual.ofDual q.down⟩ : ULift.{u} VPoset) ≤
        ⟨OrderDual.ofDual p.down⟩ from show p ≤ q from leOfHom h)).op }
  let vToD : ULift.{u} VPoset ⥤ (ULift.{u} (OrderDual VPoset))ᵒᵖ :=
    { obj := fun p => op ⟨OrderDual.toDual p.down⟩
      map := fun {p q} h => (homOfLE (show (⟨OrderDual.toDual q.down⟩ :
        ULift.{u} (OrderDual VPoset)) ≤ ⟨OrderDual.toDual p.down⟩ from
          show p ≤ q from leOfHom h)).op }
  let eOp : _root_.Quotient (funIsoSetoid (ULift.{u} VPoset) Qᵒᵖ) ≃
      _root_.Quotient (funIsoSetoid (ULift.{u} (OrderDual VPoset)) Q) :=
    { toFun := Quotient.lift (fun F => Quotient.mk _ (dToV ⋙ F.leftOp)) (by
        rintro F G ⟨e⟩
        refine Quotient.sound ⟨Functor.isoWhiskerLeft dToV
          (NatIso.ofComponents (fun p => (e.app p.unop).unop.symm) fun {p q} h =>
            (congrArg Quiver.Hom.unop (e.inv.naturality h.unop)).symm)⟩)
      invFun := Quotient.lift (fun F => Quotient.mk _ (vToD ⋙ F.op)) (by
        rintro F G ⟨e⟩
        refine Quotient.sound ⟨Functor.isoWhiskerLeft vToD
          (NatIso.ofComponents (fun p => (e.app p.unop).op.symm) fun {p q} h =>
            congrArg Quiver.Hom.op (e.inv.naturality h.unop).symm)⟩)
      left_inv := Quotient.ind fun F => Quotient.sound
        ⟨NatIso.ofComponents (fun p => Iso.refl (F.obj p)) fun {p q} f => by
          change (F.map f).unop.op ≫ 𝟙 (F.obj q) = 𝟙 (F.obj p) ≫ F.map f
          rw [Category.comp_id, Category.id_comp]; rfl⟩
      right_inv := Quotient.ind fun F => Quotient.sound
        ⟨NatIso.ofComponents (fun p => Iso.refl (F.obj p)) fun {p q} f => by
          change (F.map f).op.unop ≫ 𝟙 (F.obj q) = 𝟙 (F.obj p) ≫ F.map f
          rw [Category.comp_id, Category.id_comp]; rfl⟩ }
  let eSet : Set (ULift.{u} (OrderDual VPoset)) ≃ Set (ULift.{u} VPoset) :=
    Equiv.Set.congr (Equiv.ulift.trans (OrderDual.toDual.symm.trans Equiv.ulift.symm))
  have hb := vposet_bound (Q := Qᵒᵖ) hab_op ⟨eOp.trans (eL.trans eSet)⟩
  rw [← Nat.card_congr (opMorEquiv a a), ← Nat.card_congr (opMorEquiv b a),
      ← Nat.card_congr (opMorEquiv a b), ← Nat.card_congr (opMorEquiv b b)] at hb
  exact hb

def mkDiamondFun {Q : Type (u + 1)} [SmallCategory Q] (x : Q)
    (f₁ g₁ f₂ g₂ : x ⟶ x) (hcomm : f₁ ≫ g₁ = f₂ ≫ g₂) :
    ULift.{u} (Bool × Bool) ⥤ Q where
  obj _ := x
  map {p q} _ :=
    match p.down, q.down with
    | (false, false), (true, false) => f₁
    | (true, false), (true, true) => g₁
    | (false, false), (false, true) => f₂
    | (false, true), (true, true) => g₂
    | (false, false), (true, true) => f₁ ≫ g₁
    | _, _ => 𝟙 x
  map_id p := by rcases p with ⟨⟨_ | _, _ | _⟩⟩ <;> rfl
  map_comp {p q r} h₁ h₂ := by
    have hpq : p.down ≤ q.down := show p ≤ q from leOfHom h₁
    have hqr : q.down ≤ r.down := show q ≤ r from leOfHom h₂
    rcases p with ⟨⟨_ | _, _ | _⟩⟩ <;> rcases q with ⟨⟨_ | _, _ | _⟩⟩ <;>
      rcases r with ⟨⟨_ | _, _ | _⟩⟩
    all_goals
      simp only [Prod.le_def, Bool.le_iff_imp] at hpq hqr
      try (exfalso; tauto)
      try simp [hcomm]

def tenSquares {Q : Type (u + 1)} [SmallCategory Q] (x : Q) (e : x ⟶ x) :
    Fin 10 → ULift.{u} (Bool × Bool) ⥤ Q
  | 0 => mkDiamondFun x (𝟙 x) (𝟙 x) (𝟙 x) (𝟙 x) rfl
  | 1 => mkDiamondFun x e (𝟙 x) e (𝟙 x) rfl
  | 2 => mkDiamondFun x e (𝟙 x) (𝟙 x) e (by simp)
  | 3 => mkDiamondFun x (𝟙 x) e e (𝟙 x) (by simp)
  | 4 => mkDiamondFun x (𝟙 x) e (𝟙 x) e rfl
  | 5 => mkDiamondFun x e e e e rfl
  | 6 => mkDiamondFun x e e (e ≫ e) (𝟙 x) (by simp)
  | 7 => mkDiamondFun x e e (𝟙 x) (e ≫ e) (by simp)
  | 8 => mkDiamondFun x (e ≫ e) (𝟙 x) e e (by simp)
  | 9 => mkDiamondFun x (𝟙 x) (e ≫ e) e e (by simp)

noncomputable def isoSig {Q : Type (u + 1)} [SmallCategory Q]
    (F : ULift.{u} (Bool × Bool) ⥤ Q) : Bool × Bool × Bool × Bool := by
  classical
  exact
    (decide (IsIso (F.map (homOfLE (show (⟨(false, false)⟩ : ULift.{u} (Bool × Bool)) ≤
        ⟨(true, false)⟩ from ⟨Bool.false_le _, le_rfl⟩)))),
     decide (IsIso (F.map (homOfLE (show (⟨(true, false)⟩ : ULift.{u} (Bool × Bool)) ≤
        ⟨(true, true)⟩ from ⟨le_rfl, Bool.false_le _⟩)))),
     decide (IsIso (F.map (homOfLE (show (⟨(false, false)⟩ : ULift.{u} (Bool × Bool)) ≤
        ⟨(false, true)⟩ from ⟨le_rfl, Bool.false_le _⟩)))),
     decide (IsIso (F.map (homOfLE (show (⟨(false, true)⟩ : ULift.{u} (Bool × Bool)) ≤
        ⟨(true, true)⟩ from ⟨Bool.false_le _, le_rfl⟩)))))

lemma isIso_iff_of_natIso {D : Type u} [SmallCategory D] {Q : Type (u + 1)} [SmallCategory Q]
    {F G : D ⥤ Q} (i : F ≅ G) {p q : D} (k : p ⟶ q) :
    IsIso (F.map k) ↔ IsIso (G.map k) := by
  have hfg : G.map k = i.inv.app p ≫ F.map k ≫ i.hom.app q := by
    rw [i.hom.naturality k, ← Category.assoc, i.inv_hom_id_app, Category.id_comp]
  have hgf : F.map k = i.hom.app p ≫ G.map k ≫ i.inv.app q := by
    rw [← Category.assoc, ← i.hom.naturality k, Category.assoc, i.hom_inv_id_app, Category.comp_id]
  exact ⟨fun _ => by rw [hfg]; infer_instance, fun _ => by rw [hgf]; infer_instance⟩

lemma isoSig_eq_of_iso {Q : Type (u + 1)} [SmallCategory Q]
    {F G : ULift.{u} (Bool × Bool) ⥤ Q} (i : F ≅ G) : isoSig F = isoSig G := by
  classical
  simp only [isoSig, isIso_iff_of_natIso i]

def expectedSig : Fin 10 → Bool × Bool × Bool × Bool
  | 0 => (true, true, true, true)
  | 1 => (false, true, false, true)
  | 2 => (false, true, true, false)
  | 3 => (true, false, false, true)
  | 4 => (true, false, true, false)
  | 5 => (false, false, false, false)
  | 6 => (false, false, false, true)
  | 7 => (false, false, true, false)
  | 8 => (false, true, false, false)
  | 9 => (true, false, false, false)

lemma isoSig_tenSquares {Q : Type (u + 1)} [SmallCategory Q] (x : Q) {e : x ⟶ x}
    (he : ¬ IsIso e) (i : Fin 10) : isoSig (tenSquares x e i) = expectedSig i := by
  classical
  have hee : ¬ IsIso (e ≫ e) := not_isIso_self_comp he
  have hid : IsIso (𝟙 x) := inferInstance
  fin_cases i <;> simp [tenSquares, isoSig, mkDiamondFun, expectedSig, he, hee, hid]

lemma tenSquares_sig_inj {Q : Type (u + 1)} [SmallCategory Q] (x : Q) {e : x ⟶ x}
    (he : ¬ IsIso e) :
    Function.Injective (fun i : Fin 10 => isoSig (tenSquares x e i)) := by
  intro i j hij
  dsimp only at hij
  rw [isoSig_tenSquares x he i, isoSig_tenSquares x he j] at hij
  revert i j hij
  decide

lemma diamond_contradiction {Q : Type (u + 1)} [SmallCategory Q] {a b : Q}
    (hab : ¬ Nonempty (a ≅ b))
    {ea : a ⟶ a} (hea : ¬ IsIso ea) {eb : b ⟶ b} (heb : ¬ IsIso eb)
    (hD : Nonempty (_root_.Quotient (funIsoSetoid (ULift.{u} (Bool × Bool)) Q) ≃
      Set (ULift.{u} (Bool × Bool)))) : False := by
  rcases card_funIso_eq (Q := Q) (Bool × Bool) hD with ⟨hfinD, hcardD⟩
  have h16 : Nat.card (_root_.Quotient (funIsoSetoid (ULift.{u} (Bool × Bool)) Q)) = 16 := by
    simpa using hcardD
  let emb : Bool × Fin 10 → _root_.Quotient (funIsoSetoid (ULift.{u} (Bool × Bool)) Q)
    | (true, i) => Quotient.mk _ (tenSquares a ea i)
    | (false, i) => Quotient.mk _ (tenSquares b eb i)
  have hobj_a : ∀ i, (tenSquares a ea i).obj ⟨(false, false)⟩ = a := fun i => by
    fin_cases i <;> rfl
  have hobj_b : ∀ i, (tenSquares b eb i).obj ⟨(false, false)⟩ = b := fun i => by
    fin_cases i <;> rfl
  have hinj : Function.Injective emb := by
    rintro ⟨_ | _, i⟩ ⟨_ | _, j⟩ h
    · rcases Quotient.exact h with ⟨iso⟩
      exact Prod.ext rfl (tenSquares_sig_inj b heb (isoSig_eq_of_iso iso))
    · rcases Quotient.exact h with ⟨iso⟩
      exact False.elim (hab ⟨eqToIso (hobj_a j).symm ≪≫
        (iso.app ⟨(false, false)⟩).symm ≪≫ eqToIso (hobj_b i)⟩)
    · rcases Quotient.exact h with ⟨iso⟩
      exact False.elim (hab ⟨eqToIso (hobj_a i).symm ≪≫
        iso.app ⟨(false, false)⟩ ≪≫ eqToIso (hobj_b j)⟩)
    · rcases Quotient.exact h with ⟨iso⟩
      exact Prod.ext rfl (tenSquares_sig_inj a hea (isoSig_eq_of_iso iso))
  have : Finite (_root_.Quotient (funIsoSetoid (ULift.{u} (Bool × Bool)) Q)) := hfinD
  have hle := Nat.card_le_card_of_injective emb hinj
  rw [h16] at hle
  simp at hle

lemma exists_nonIso_of_card_two {Q : Type (u + 1)} [SmallCategory Q] (x : Q)
    [Finite (MorQuot x x)] (hc : Nat.card (MorQuot x x) = 2) :
    ∃ e : x ⟶ x, ¬ IsIso e := by
  by_contra h
  push Not at h
  have : Subsingleton (MorQuot x x) :=
    ⟨Quotient.ind₂ fun f g => by
      rw [(morQuot_eq_id_iff_isIso f).2 (h f), (morQuot_eq_id_iff_isIso g).2 (h g)]⟩
  have h1 : Nat.card (MorQuot x x) ≤ 1 := Finite.card_le_one_iff_subsingleton.2 inferInstance
  omega

theorem no_classifier_of_hasFiniteLimits (E : Type (u + 1)) [LargeCategory.{u} E]
    [HasFiniteLimits E]
    (hclass : ∀ (T : Type (u + 1)) [LargeCategory.{u} T] [HasFiniteLimits T],
      IsGrothendieckTopos.{u} T →
      ∀ (c : Subobject.Classifier T),
        Nonempty (_root_.Quotient (geomMorphSetoid T E) ≃ LawvereTierneyTopology c)) : False := by
  let Q := GeometricMorphism (Type u) E
  rcases two_objects (Q := Q) (card_funIso_poset hclass (Fin 1)) with ⟨a, b, hab, hall⟩
  rcases card_funIso_eq (Q := Q) Bool (card_funIso_poset hclass Bool) with ⟨hfin2, hcard2⟩
  have h4 : Nat.card (_root_.Quotient (funIsoSetoid (ULift.{u} Bool) Q)) = 4 := by
    simpa using hcard2
  have : Finite (_root_.Quotient (funIsoSetoid (ULift.{u} Bool) Q)) := hfin2
  let e4 := fourMorEquivArrow hab hall
  have : Finite ((MorQuot a a ⊕ MorQuot a b) ⊕ (MorQuot b a ⊕ MorQuot b b)) :=
    Finite.of_equiv _ e4.symm
  have : Finite (MorQuot a a ⊕ MorQuot a b) :=
    Finite.of_injective (Sum.inl : _ → _ ⊕ (MorQuot b a ⊕ MorQuot b b)) Sum.inl_injective
  have : Finite (MorQuot b a ⊕ MorQuot b b) :=
    Finite.of_injective (Sum.inr : _ → (MorQuot a a ⊕ MorQuot a b) ⊕ _) Sum.inr_injective
  have : Finite (MorQuot a a) :=
    Finite.of_injective (Sum.inl : _ → _ ⊕ MorQuot a b) Sum.inl_injective
  have : Finite (MorQuot a b) :=
    Finite.of_injective (Sum.inr : _ → MorQuot a a ⊕ _) Sum.inr_injective
  have : Finite (MorQuot b a) :=
    Finite.of_injective (Sum.inl : _ → _ ⊕ MorQuot b b) Sum.inl_injective
  have : Finite (MorQuot b b) :=
    Finite.of_injective (Sum.inr : _ → MorQuot b a ⊕ _) Sum.inr_injective
  have hsum : (Nat.card (MorQuot a a) + Nat.card (MorQuot a b)) +
      (Nat.card (MorQuot b a) + Nat.card (MorQuot b b)) = 4 := by
    have hc := Nat.card_congr e4
    rw [h4] at hc
    simpa only [Nat.card_sum] using hc
  have haa_pos : 1 ≤ Nat.card (MorQuot a a) := @Nat.card_pos _ ⟨Quotient.mk _ (𝟙 a)⟩ _
  have hbb_pos : 1 ≤ Nat.card (MorQuot b b) := @Nat.card_pos _ ⟨Quotient.mk _ (𝟙 b)⟩ _
  have hVb := vposet_bound hab (card_funIso_poset hclass VPoset)
  have hLb := lambda_bound hab (card_funIso_poset hclass (OrderDual VPoset))
  set naa := Nat.card (MorQuot a a)
  set nab := Nat.card (MorQuot a b)
  set nba := Nat.card (MorQuot b a)
  set nbb := Nat.card (MorQuot b b)
  have hcases : (naa = 1 ∧ nbb = 1 ∧ nab = 1 ∧ nba = 1) ∨
      (naa = 2 ∧ nbb = 2 ∧ nab = 0 ∧ nba = 0) := by
    have h1 : naa + nab = 2 ∧ nbb + nba = 2 := by
      have : naa + nab = 1 ∨ naa + nab = 2 ∨ naa + nab = 3 := by omega
      rcases this with h | h | h
      · exfalso; nlinarith
      · omega
      · exfalso; nlinarith
    have h2 : naa + nba = 2 ∧ nbb + nab = 2 := by
      have : naa + nba = 1 ∨ naa + nba = 2 ∨ naa + nba = 3 := by omega
      rcases this with h | h | h
      · exfalso; nlinarith
      · omega
      · exfalso; nlinarith
    omega
  rcases hcases with ⟨h1, h2, h3, h4'⟩ | ⟨h1, h2, _, _⟩
  · have hne_ab : Nonempty (MorQuot a b) := (Nat.card_pos_iff.1 (by omega)).1
    have hne_ba : Nonempty (MorQuot b a) := (Nat.card_pos_iff.1 (by omega)).1
    let f : a ⟶ b := hne_ab.some.out
    let g : b ⟶ a := hne_ba.some.out
    have hsub_a : Subsingleton (MorQuot a a) := Finite.card_le_one_iff_subsingleton.1 (by omega)
    have hsub_b : Subsingleton (MorQuot b b) := Finite.card_le_one_iff_subsingleton.1 (by omega)
    have : IsIso (f ≫ g) := (morQuot_eq_id_iff_isIso (f ≫ g)).1 (Subsingleton.elim _ _)
    have : IsIso (g ≫ f) := (morQuot_eq_id_iff_isIso (g ≫ f)).1 (Subsingleton.elim _ _)
    exact hab (iso_of_both_comp_isIso f g)
  · rcases exists_nonIso_of_card_two a h1 with ⟨ea, hea⟩
    rcases exists_nonIso_of_card_two b h2 with ⟨eb, heb⟩
    exact diamond_contradiction hab hea heb (card_funIso_poset hclass (Bool × Bool))

end FivePosets

end MO350309

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350309.main) := by
  rintro ⟨E, hcat, hE, hclass⟩
  let _ := hcat
  have : CategoryTheory.Limits.HasFiniteLimits E :=
    MO350309.hasFiniteLimits_of_isGrothendieckTopos hE
  exact MO350309.no_classifier_of_hasFiniteLimits E hclass
