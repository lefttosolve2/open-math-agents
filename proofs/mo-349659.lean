import OMAStatements.S_mo_349659
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.CategoryTheory.Abelian.Ext
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Order.Cofinal
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.Lifting

namespace OMAProof

open CategoryTheory CategoryTheory.Limits Cardinal OMA.S_mo_349659

/-! ### Section 1: Countability, subgroup class, and cardinal/ordinal preliminaries -/

private lemma countable_subgroup_closure {G : Type} [Group G] {s : Set G} (hs : s.Countable) :
    Countable (Subgroup.closure s) := by
  have : Countable s := hs.to_subtype
  let step : s × Bool → G := fun p => if p.2 then p.1.1 else p.1.1⁻¹
  let evalWord : List (s × Bool) → G := fun l => (l.map step).prod
  have hinv : ∀ l : List (s × Bool),
      evalWord (l.reverse.map (fun p => (p.1, !p.2))) = (evalWord l)⁻¹ := by
    intro l
    induction l with
    | nil => simp [evalWord]
    | cons hd tl ih =>
      have hstep : step (hd.1, !hd.2) = (step hd)⁻¹ := by
        rcases hd with ⟨x, b⟩; cases b <;> simp [step]
      calc evalWord ((hd :: tl).reverse.map (fun p => (p.1, !p.2)))
          = evalWord (tl.reverse.map (fun p => (p.1, !p.2))) * step (hd.1, !hd.2) := by
            simp [evalWord, List.map_append, List.prod_append]
        _ = (evalWord tl)⁻¹ * (step hd)⁻¹ := by rw [ih, hstep]
        _ = (step hd * evalWord tl)⁻¹ := (mul_inv_rev (step hd) (evalWord tl)).symm
        _ = (evalWord (hd :: tl))⁻¹ := by simp [evalWord]
  let R : Subgroup G :=
    { carrier := Set.range evalWord
      one_mem' := ⟨[], rfl⟩
      mul_mem' := by
        rintro _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩
        exact ⟨l₁ ++ l₂, by simp [evalWord]⟩
      inv_mem' := by
        rintro _ ⟨l, rfl⟩
        exact ⟨l.reverse.map (fun p => (p.1, !p.2)), hinv l⟩ }
  have hle : Subgroup.closure s ≤ R := by
    rw [Subgroup.closure_le]
    intro x hx
    exact ⟨[(⟨x, hx⟩, true)], by simp [evalWord, step]⟩
  let f : {l : List (s × Bool) // evalWord l ∈ Subgroup.closure s} → Subgroup.closure s :=
    fun l => ⟨evalWord l.1, l.2⟩
  have hf : Function.Surjective f := by
    rintro ⟨g, hg⟩
    obtain ⟨l, rfl⟩ := hle hg
    exact ⟨⟨l, hg⟩, rfl⟩
  exact hf.countable

private noncomputable abbrev om1 : Ordinal.{0} := (aleph 1).ord
private abbrev Om2 : Type := (aleph.{0} 2).out

private lemma mk_Om2 : #Om2 = aleph 2 := mk_out (aleph 2)

private abbrev Om1 : Type := (aleph.{0} 1).out

private lemma mk_Om1 : #Om1 = aleph 1 := mk_out (aleph 1)

private noncomputable def om1Rel : Om1 → Om1 → Prop :=
  (exists_ord_eq Om1).choose

private noncomputable instance instIsWellOrderOm1 : IsWellOrder Om1 om1Rel :=
  (exists_ord_eq Om1).choose_spec.1

private lemma type_om1Rel : Ordinal.type om1Rel = om1 := by
  have h : (#Om1).ord = Ordinal.type om1Rel := (exists_ord_eq Om1).choose_spec.2
  exact h.symm.trans (congrArg Cardinal.ord mk_Om1)

private noncomputable def om1Val (x : Om1) : Ordinal.{0} :=
  Ordinal.typein om1Rel x

private lemma om1Val_lt (x : Om1) : om1Val x < om1 := by
  rw [← type_om1Rel]
  exact Ordinal.typein_lt_type om1Rel x

private lemma om1Val_inj : Function.Injective om1Val :=
  fun _ _ h => (Ordinal.typein_inj om1Rel).mp h

private noncomputable def om1Mk (a : Ordinal.{0}) (ha : a < om1) : Om1 :=
  Ordinal.enum om1Rel ⟨a, type_om1Rel.symm ▸ ha⟩

private lemma om1Val_mk (a : Ordinal.{0}) (ha : a < om1) : om1Val (om1Mk a ha) = a :=
  Ordinal.typein_enum om1Rel (h := type_om1Rel.symm ▸ ha)

private lemma om1Mk_val (x : Om1) : om1Mk (om1Val x) (om1Val_lt x) = x :=
  Ordinal.enum_typein om1Rel x

private noncomputable instance instLinearOrderOm1 : LinearOrder Om1 :=
  LinearOrder.lift' om1Val om1Val_inj

private lemma om1_le_iff {x y : Om1} : x ≤ y ↔ om1Val x ≤ om1Val y := Iff.rfl
private lemma om1_lt_iff {x y : Om1} : x < y ↔ om1Val x < om1Val y := Iff.rfl

private noncomputable instance instWellFoundedLTOm1 : WellFoundedLT Om1 :=
  ⟨InvImage.wf om1Val wellFounded_lt⟩

private lemma countable_om1_lt (a : Ordinal.{0}) (ha : a < om1) :
    Countable {x : Om1 // om1Val x < a} := by
  have hlt : a.card < aleph 1 := Cardinal.lt_ord.mp ha
  have hle : a.card ≤ aleph0 := by
    by_contra h
    have hs : Order.succ aleph0.{0} = aleph 1 := by
      rw [← aleph_zero, succ_aleph, zero_add]
    exact not_le_of_gt hlt (hs ▸ Order.succ_le_of_lt (lt_of_not_ge h))
  have hmk : #{x : Om1 // om1Val x < a} ≤ a.card := by
    have h1 : Cardinal.lift.{1, 0} #{x : Om1 // om1Val x < a} ≤
        Cardinal.lift.{1, 0} a.card := by
      rw [← Cardinal.mk_Iio_ordinal a]
      refine mk_le_of_injective (f := fun x : ULift.{1} {x : Om1 // om1Val x < a} =>
        (⟨om1Val x.down.1, x.down.2⟩ : Set.Iio a)) ?_
      intro u v h
      exact ULift.ext _ _ (Subtype.ext (om1Val_inj (congrArg Subtype.val h)))
    exact Cardinal.lift_le.mp h1
  exact mk_le_aleph0_iff.mp (le_trans hmk hle)

private lemma aleph0_lt_aleph1 : aleph0.{0} < aleph 1 := by
  rw [← aleph_zero]
  exact aleph_lt_aleph.mpr zero_lt_one

private lemma aleph1_lt_aleph2 : aleph.{0} 1 < aleph 2 :=
  aleph_lt_aleph.mpr one_lt_two

private lemma succ_aleph0 : Order.succ aleph0.{0} = aleph 1 := by
  rw [← aleph_zero, succ_aleph, zero_add]

private lemma succ_aleph1 : Order.succ (aleph.{0} 1) = aleph 2 := by
  rw [succ_aleph]
  norm_num

private abbrev WitnessGroup : Type := Multiplicative (Om1 →₀ ZMod 2)

private lemma mk_WitnessGroup : #WitnessGroup = aleph 1 := by
  have heq : #WitnessGroup = #(Om1 →₀ ZMod 2) := Cardinal.mk_congr Multiplicative.toAdd
  rw [heq]
  apply le_antisymm
  · have hle : #(Om1 →₀ ZMod 2) ≤ #(Σ s : Finset Om1, s → ZMod 2) := by
      refine mk_le_of_injective (f := fun f : Om1 →₀ ZMod 2 => ⟨f.support, fun x => f x.1⟩) ?_
      intro f g hfg
      have hs : f.support = g.support := congrArg Sigma.fst hfg
      ext a
      by_cases ha : a ∈ f.support
      · have haux : ∀ (s1 s2 : Finset Om1) (u : s1 → ZMod 2) (v : s2 → ZMod 2),
            (⟨s1, u⟩ : Σ s : Finset Om1, s → ZMod 2) = ⟨s2, v⟩ →
            ∀ (x : Om1) (h1 : x ∈ s1) (h2 : x ∈ s2), u ⟨x, h1⟩ = v ⟨x, h2⟩ := by
          rintro s1 _ u v h x h1 _; cases h; rfl
        exact haux f.support g.support _ _ hfg a ha (hs ▸ ha)
      · have hga : a ∉ g.support := hs ▸ ha
        rw [Finsupp.notMem_support_iff.mp ha, Finsupp.notMem_support_iff.mp hga]
    have : Infinite Om1 := by
      rw [← aleph0_le_mk_iff, mk_Om1]
      exact aleph0_lt_aleph1.le
    calc #(Om1 →₀ ZMod 2)
        ≤ #(Σ s : Finset Om1, s → ZMod 2) := hle
      _ = Cardinal.sum (fun s : Finset Om1 => #(s → ZMod 2)) := mk_sigma _
      _ ≤ Cardinal.sum (fun _ : Finset Om1 => aleph0.{0}) :=
          sum_le_sum _ _ fun _ => mk_le_aleph0_iff.mpr inferInstance
      _ = #(Finset Om1) * aleph0 := sum_const' _ _
      _ = aleph 1 * aleph0 := by rw [mk_finset_of_infinite, mk_Om1]
      _ = aleph 1 := mul_eq_left aleph0_lt_aleph1.le aleph0_lt_aleph1.le aleph0_pos.ne'
  · have hinj : Function.Injective (fun a : Om1 => Finsupp.single a (1 : ZMod 2)) := by
      intro a b hab
      by_contra hne
      have h1 : (Finsupp.single a (1 : ZMod 2)) a = (Finsupp.single b (1 : ZMod 2)) a :=
        congrFun (congrArg DFunLike.coe hab) a
      simp only [Finsupp.single_apply, if_true, if_neg (Ne.symm hne)] at h1
      exact one_ne_zero h1
    calc aleph 1 = #Om1 := mk_Om1.symm
      _ ≤ #(Om1 →₀ ZMod 2) := mk_le_of_injective hinj

private abbrev cntClass : ProperSubgroupClosedGroupClass where
  mem := fun G _ => Countable G
  iso_closed := fun {G₁ _} _ _ e h => by
    have : Countable G₁ := h; exact e.surjective.countable
  subgroup_closed := fun {G} _ _ h => by
    have : Countable G := h; exact Subtype.val_injective.countable
  nonempty_class := ⟨PUnit, inferInstance, inferInstance⟩
  proper_class := by
    refine ⟨WitnessGroup, inferInstance, fun hcnt => ?_⟩
    have hle : #WitnessGroup ≤ aleph0 := mk_le_aleph0_iff.mpr hcnt
    rw [mk_WitnessGroup] at hle
    exact not_le_of_gt aleph0_lt_aleph1 hle

private lemma mem_cnt {G : Type} [Group G] {H : Subgroup G} :
    H ∈ inducedFamily cntClass G ↔ Countable H := Iff.rfl

private lemma cntClass_isSubgroupFamily (G : Type) [Group G] :
    IsSubgroupFamily G (inducedFamily cntClass G) := by
  refine ⟨fun H hH K hKH => ?_, fun H hH g => ?_⟩
  · have : Countable H := mem_cnt.mp hH
    exact mem_cnt.mpr (Subgroup.inclusion_injective hKH).countable
  · let f : H → Subgroup.map (MulAut.conj g).toMonoidHom H :=
      fun x => ⟨MulAut.conj g x.1, Subgroup.mem_map_of_mem _ x.2⟩
    have hf : Function.Surjective f := by
      rintro ⟨_, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    have : Countable H := mem_cnt.mp hH
    exact mem_cnt.mpr hf.countable

private lemma cardinal_trichotomy (G : Type) :
    Countable G ∨ #G = aleph 1 ∨ aleph 2 ≤ #G := by
  by_cases h0 : #G ≤ aleph0
  · exact Or.inl (mk_le_aleph0_iff.mp h0)
  · right
    have hge1 : aleph 1 ≤ #G := succ_aleph0 ▸ Order.succ_le_of_lt (lt_of_not_ge h0)
    rcases eq_or_lt_of_le hge1 with heq | hgt1
    · exact Or.inl heq.symm
    · exact Or.inr (succ_aleph1 ▸ Order.succ_le_of_lt hgt1)

private lemma om1_pos : (0 : Ordinal.{0}) < om1 := by
  by_contra h
  have h0 : om1 = 0 := le_antisymm (not_lt.mp h) zero_le
  have hc : om1.card = aleph 1 := Cardinal.card_ord (aleph 1)
  rw [h0, Ordinal.card_zero] at hc
  exact (aleph_pos 1).ne hc

private lemma iSup_lt_om1 {ι : Type} [Countable ι] (f : ι → Ordinal.{0})
    (hf : ∀ i, f i < om1) : iSup f < om1 := by
  have hcf : #ι < om1.cof := by
    calc #ι ≤ aleph0 := mk_le_aleph0_iff.mpr inferInstance
      _ < aleph 1 := aleph0_lt_aleph1
      _ = om1.cof := isRegular_aleph_one.cof_ord.symm
  exact Ordinal.iSup_lt_of_lt_cof hcf hf

private lemma succ_lt_om1 {a : Ordinal.{0}} (ha : a < om1) : Order.succ a < om1 :=
  (Cardinal.isSuccLimit_ord aleph0_lt_aleph1.le).succ_lt ha

private lemma not_countable_of_lt_mk {α : Type} {s : Set α} (hs : s.Countable)
    (hα : aleph0 < #α) : ∃ x : α, x ∉ s := by
  by_contra hall
  push Not at hall
  have huniv : s = Set.univ := Set.eq_univ_of_forall hall
  have hcnt : Countable α := Set.countable_univ_iff.mp (huniv ▸ hs)
  exact not_le_of_gt hα (mk_le_aleph0_iff.mpr hcnt)

/-! ### Section 2: Projective dimension and exactness helpers in functor categories -/

private lemma finsupp_hom_ext {α : Type} {Y : AddCommGrpCat.{0}}
    {f g : AddCommGrpCat.of (α →₀ ℤ) ⟶ Y}
    (h : ∀ a : α, f.hom (Finsupp.single a 1) = g.hom (Finsupp.single a 1)) : f = g := by
  have heq : f.hom = g.hom := Finsupp.addHom_ext' fun a => AddMonoidHom.ext_int (h a)
  exact AddCommGrpCat.hom_ext heq

private lemma finsupp_lift_single {α M : Type} [AddCommGroup M] (f : α → M) (a : α) (c : ℤ) :
    (Finsupp.lift M ℤ α f) (Finsupp.single a c) = c • f a := by
  rw [Finsupp.lift_apply, Finsupp.sum_single_index (zero_smul ℤ (f a))]

private lemma finsupp_lift_single_one {α M : Type} [AddCommGroup M] (f : α → M) (a : α) :
    (Finsupp.lift M ℤ α f) (Finsupp.single a 1) = f a := by
  rw [finsupp_lift_single, one_smul]

private lemma epi_iff_surj_functor {J : Type} [SmallCategory J]
    {M N : J ⥤ AddCommGrpCat.{0}} (f : M ⟶ N) :
    Epi f ↔ ∀ j : J, Function.Surjective (f.app j) := by
  rw [NatTrans.epi_iff_epi_app]
  exact forall_congr' (fun j => AddCommGrpCat.epi_iff_surjective (f.app j))

private lemma mono_iff_inj_functor {J : Type} [SmallCategory J]
    {M N : J ⥤ AddCommGrpCat.{0}} (f : M ⟶ N) :
    Mono f ↔ ∀ j : J, Function.Injective (f.app j) := by
  rw [NatTrans.mono_iff_mono_app]
  exact forall_congr' (fun j => AddCommGrpCat.mono_iff_injective (f.app j))

private lemma shortExact_functor_of_app {J : Type} [SmallCategory J]
    {X₁ X₂ X₃ : J ⥤ AddCommGrpCat.{0}} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃)
    (hzero : f ≫ g = 0)
    (hinj : ∀ j : J, Function.Injective (f.app j))
    (hsurj : ∀ j : J, Function.Surjective (g.app j))
    (hexact : ∀ (j : J) (x : X₂.obj j), g.app j x = 0 → ∃ y : X₁.obj j, f.app j y = x) :
    (ShortComplex.mk f g hzero).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _
    (KernelFork.IsLimit.ofι _ _
      (fun {W} k hk =>
        let hgk : ∀ (j : J) (w : W.obj j), (g.app j).hom ((k.app j).hom w) = 0 :=
          fun j w => ConcreteCategory.congr_hom (NatTrans.congr_app hk j) w
        let liftW : ∀ (j : J) (w : W.obj j), X₁.obj j :=
          fun j w => (hexact j ((k.app j).hom w) (hgk j w)).choose
        have hliftW : ∀ (j : J) (w : W.obj j), (f.app j).hom (liftW j w) = (k.app j).hom w :=
          fun j w => (hexact j ((k.app j).hom w) (hgk j w)).choose_spec
        { app := fun j => AddCommGrpCat.ofHom
            { toFun := liftW j
              map_zero' := hinj j (by rw [hliftW, map_zero, map_zero])
              map_add' := fun a b => hinj j (by rw [map_add, hliftW, hliftW, hliftW, map_add]) }
          naturality := fun {j₁ j₂} φ => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun w => hinj j₂
            (by
            have hn1 : (f.app j₂).hom ((X₁.map φ).hom (liftW j₁ w)) =
                (X₂.map φ).hom ((f.app j₁).hom (liftW j₁ w)) :=
              ConcreteCategory.congr_hom (f.naturality φ) (liftW j₁ w)
            have hn2 : (k.app j₂).hom ((W.map φ).hom w) =
                (X₂.map φ).hom ((k.app j₁).hom w) :=
              ConcreteCategory.congr_hom (k.naturality φ) w
            change (f.app j₂).hom (liftW j₂ ((W.map φ).hom w)) =
              (f.app j₂).hom ((X₁.map φ).hom (liftW j₁ w))
            rw [hliftW, hn2, hn1, hliftW])) })
      (fun {W} k hk => by
        ext j : 2; apply AddCommGrpCat.hom_ext; ext w
        exact (hexact j ((k.app j).hom w)
          (ConcreteCategory.congr_hom (NatTrans.congr_app hk j) w)).choose_spec)
      (fun {W} k hk m hm => by
        ext j : 2; apply AddCommGrpCat.hom_ext; ext w
        apply hinj j
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hm j) w
        exact h1.trans (hexact j ((k.app j).hom w)
          (ConcreteCategory.congr_hom (NatTrans.congr_app hk j) w)).choose_spec.symm))
  mono_f := (mono_iff_inj_functor f).mpr hinj
  epi_g := (epi_iff_surj_functor g).mpr hsurj

private lemma shortExact_app_of_functor {J : Type} [SmallCategory J]
    {S : ShortComplex (J ⥤ AddCommGrpCat.{0})} (hS : S.ShortExact) (j : J) :
    Function.Injective (S.f.app j) ∧ Function.Surjective (S.g.app j) ∧
      ∀ x : S.X₂.obj j, S.g.app j x = 0 → ∃ y : S.X₁.obj j, S.f.app j y = x := by
  have hmono := hS.mono_f
  have hepi := hS.epi_g
  have hSj : (S.map ((evaluation J AddCommGrpCat.{0}).obj j)).Exact :=
    hS.exact.map ((evaluation J AddCommGrpCat.{0}).obj j)
  refine ⟨(mono_iff_inj_functor S.f).mp hmono j,
    (epi_iff_surj_functor S.g).mp hepi j, ?_⟩
  rw [ShortComplex.ab_exact_iff] at hSj
  exact hSj

private noncomputable def freeFuncMod {J : Type} [SmallCategory J] (I : Type) (ob : I → J) :
    J ⥤ AddCommGrpCat.{0} where
  obj j := AddCommGrpCat.of ((Σ i : I, ob i ⟶ j) →₀ ℤ)
  map f := AddCommGrpCat.ofHom
    (Finsupp.lmapDomain ℤ ℤ (fun x : Σ i : I, ob i ⟶ _ => ⟨x.1, x.2 ≫ f⟩)).toAddMonoidHom
  map_id _ := finsupp_hom_ext fun _ => by simp
  map_comp _ _ := finsupp_hom_ext fun _ => by simp [Category.assoc]

private lemma freeFuncMod_projective {J : Type} [SmallCategory J] (I : Type) (ob : I → J) :
    Projective (freeFuncMod I ob) := by
  refine ⟨fun {E X} f e he => ?_⟩
  have hsurj := (epi_iff_surj_functor e).mp he
  choose lift hlift using fun i : I =>
    hsurj (ob i) (f.app (ob i) (Finsupp.single ⟨i, 𝟙 (ob i)⟩ 1))
  refine ⟨{
    app := fun j => AddCommGrpCat.ofHom
      (Finsupp.lift (E.obj j) ℤ (Σ i : I, ob i ⟶ j)
        (fun x => (E.map x.2).hom (lift x.1))).toAddMonoidHom
    naturality := fun {j k} g => finsupp_hom_ext fun ⟨i, φ⟩ => by
      simp only [freeFuncMod, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply,
        AddCommGrpCat.hom_ofHom, LinearMap.toAddMonoidHom_coe, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, Finsupp.lift_apply, Finsupp.sum_single_index, one_smul,
        zero_smul, Functor.map_comp]
  }, ?_⟩
  ext j : 2
  refine finsupp_hom_ext fun ⟨i, φ⟩ => ?_
  have hnat : (e.app j).hom ((E.map φ).hom (lift i)) =
      (X.map φ).hom ((e.app (ob i)).hom (lift i)) :=
    ConcreteCategory.congr_hom (e.naturality φ) (lift i)
  have hfnat : (f.app j).hom (Finsupp.single ⟨i, φ⟩ 1) =
      (X.map φ).hom ((f.app (ob i)).hom (Finsupp.single ⟨i, 𝟙 (ob i)⟩ 1)) := by
    have h0 := ConcreteCategory.congr_hom (f.naturality φ)
      (Finsupp.single (⟨i, 𝟙 (ob i)⟩ : Σ a : I, ob a ⟶ ob i) (1 : ℤ))
    have h1 : (f.app j).hom (Finsupp.mapDomain (fun x : Σ a : I, ob a ⟶ ob i => ⟨x.1, x.2 ≫ φ⟩)
        (Finsupp.single ⟨i, 𝟙 (ob i)⟩ 1)) =
        (X.map φ).hom ((f.app (ob i)).hom (Finsupp.single ⟨i, 𝟙 (ob i)⟩ 1)) := h0
    rw [Finsupp.mapDomain_single] at h1
    simpa only [Category.id_comp] using h1
  have hlhs : (e.app j).hom ((Finsupp.lift (E.obj j) ℤ (Σ a : I, ob a ⟶ j)
      (fun x => (E.map x.2).hom (lift x.1))).toAddMonoidHom (Finsupp.single ⟨i, φ⟩ 1)) =
      (e.app j).hom ((E.map φ).hom (lift i)) := by
    exact congrArg (e.app j).hom (finsupp_lift_single_one (M := E.obj j) _ (⟨i, φ⟩ : Σ a : I,
      ob a ⟶ j))
  exact hlhs.trans (hnat.trans ((congrArg _ (hlift i)).trans hfnat.symm))

private lemma enoughProjectives_funcMod (J : Type) [SmallCategory J] :
    EnoughProjectives (J ⥤ AddCommGrpCat.{0}) := by
  refine ⟨fun M => ⟨{
    p := freeFuncMod (Σ j : J, M.obj j) Sigma.fst
    projective := freeFuncMod_projective _ _
    f := {
      app := fun j => AddCommGrpCat.ofHom
        (Finsupp.lift (M.obj j) ℤ (Σ x : Σ k : J, M.obj k, x.1 ⟶ j)
          (fun y => (M.map y.2).hom y.1.2)).toAddMonoidHom
      naturality := fun {_ _} g => finsupp_hom_ext fun ⟨_, _⟩ => by
        simp [freeFuncMod, Functor.map_comp] }
    epi := (epi_iff_surj_functor _).mpr fun j m =>
      ⟨Finsupp.single (⟨⟨j, m⟩, 𝟙 j⟩ : Σ x : Σ k : J, M.obj k, x.1 ⟶ j) 1,
        (finsupp_lift_single_one (M := M.obj j) _
          (⟨⟨j, m⟩, 𝟙 j⟩ : Σ x : Σ k : J, M.obj k, x.1 ⟶ j)).trans
          (by rw [M.map_id]; rfl)⟩ }⟩⟩

private lemma hasExt_funcMod (J : Type) [SmallCategory J] :
    HasExt.{0} (J ⥤ AddCommGrpCat.{0}) := by
  have := enoughProjectives_funcMod J
  exact hasExt_of_enoughProjectives.{0} (J ⥤ AddCommGrpCat.{0})

private lemma shortExact_projDimLE_iff {J : Type} [SmallCategory J]
    {S : ShortComplex (J ⥤ AddCommGrpCat.{0})} (hS : S.ShortExact) [Projective S.X₂] (m : ℕ) :
    HasProjectiveDimensionLE S.X₃ (m + 1) ↔ HasProjectiveDimensionLE S.X₁ m := by
  have := hasExt_funcMod J
  change HasProjectiveDimensionLT S.X₃ (m + 2) ↔ HasProjectiveDimensionLT S.X₁ (m + 1)
  rw [hasProjectiveDimensionLT_iff, hasProjectiveDimensionLT_iff]
  have hP : ∀ (k : ℕ), 1 ≤ k → ∀ ⦃Y : J ⥤ AddCommGrpCat.{0}⦄ (e : Abelian.Ext S.X₂ Y k),
      e = 0 := (hasProjectiveDimensionLT_iff S.X₂ 1).mp inferInstance
  constructor
  · intro h3 i hi Y e
    have hδ : hS.extClass.comp e (add_comm 1 i) = 0 := h3 (i + 1) (by omega) _
    obtain ⟨e₂, rfl⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS Y e (add_comm 1 i) hδ
    rw [hP i (by omega) e₂, Abelian.Ext.comp_zero]
  · intro h1 j hj Y e
    cases j with
    | zero => omega
    | succ i =>
      have hg0 : (Abelian.Ext.mk₀ S.g).comp e (zero_add (i + 1)) = 0 := hP (i + 1) (by omega) _
      obtain ⟨e₁, rfl⟩ :=
        Abelian.Ext.contravariant_sequence_exact₃ hS Y e hg0 (add_comm 1 i)
      rw [h1 i (by omega) e₁, Abelian.Ext.comp_zero]

private lemma projDimLE_zero_of_projective {J : Type} [SmallCategory J]
    (X : J ⥤ AddCommGrpCat.{0}) [Projective X] : HasProjectiveDimensionLE X 0 :=
  inferInstance

private def kerSubfunctor {J : Type} [SmallCategory J] {M N : J ⥤ AddCommGrpCat.{0}}
    (π : M ⟶ N) : J ⥤ AddCommGrpCat.{0} where
  obj j := AddCommGrpCat.of (π.app j).hom.ker
  map {j k} g := AddCommGrpCat.ofHom
    { toFun := fun x => ⟨(M.map g).hom x.1, by
        have hnat : (π.app k).hom ((M.map g).hom x.1) = (N.map g).hom ((π.app j).hom x.1) :=
          ConcreteCategory.congr_hom (π.naturality g) x.1
        change (π.app k).hom ((M.map g).hom x.1) = 0
        rw [hnat, x.2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1) }
  map_id j := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x =>
    Subtype.ext (ConcreteCategory.congr_hom (M.map_id j) x.1))
  map_comp f g := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x =>
    Subtype.ext (ConcreteCategory.congr_hom (M.map_comp f g) x.1))

private def kerSubfunctorIncl {J : Type} [SmallCategory J] {M N : J ⥤ AddCommGrpCat.{0}}
    (π : M ⟶ N) : kerSubfunctor π ⟶ M where
  app j := AddCommGrpCat.ofHom (π.app j).hom.ker.subtype
  naturality {_ _} _ := rfl

private lemma kerSubfunctor_shortExact {J : Type} [SmallCategory J]
    {M N : J ⥤ AddCommGrpCat.{0}} (π : M ⟶ N) [Epi π] :
    (ShortComplex.mk (kerSubfunctorIncl π) π
      (by ext j : 2; exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => x.2))).ShortExact :=
  shortExact_functor_of_app (kerSubfunctorIncl π) π _
    (fun _ => Subtype.val_injective)
    ((epi_iff_surj_functor π).mp inferInstance)
    (fun _ x hx => ⟨⟨x, hx⟩, rfl⟩)

private lemma projective_of_projDimLE_zero {J : Type} [SmallCategory J]
    (X : J ⥤ AddCommGrpCat.{0}) (h : HasProjectiveDimensionLE X 0) : Projective X := by
  have := hasExt_funcMod J
  refine ⟨fun {E Z} f e he => ?_⟩
  have hS := kerSubfunctor_shortExact e
  have h0 : (Abelian.Ext.mk₀ f).comp hS.extClass (zero_add 1) = 0 :=
    (hasProjectiveDimensionLT_iff X 1).mp h 1 le_rfl _
  obtain ⟨eE, heE⟩ :=
      Abelian.Ext.covariant_sequence_exact₃ X hS (Abelian.Ext.mk₀ f) (zero_add 1) h0
  obtain ⟨g, rfl⟩ := (Abelian.Ext.mk₀_bijective X E).2 eE
  refine ⟨g, (Abelian.Ext.mk₀_bijective X Z).1 ?_⟩
  simpa [Abelian.Ext.mk₀_comp_mk₀] using heE

private lemma projDimLE_mono {C : Type 1} [Category.{0, 1} C] [Abelian C]
    {X : C} {m n : ℕ} (hmn : m ≤ n) (h : HasProjectiveDimensionLE X m) :
    HasProjectiveDimensionLE X n :=
  ⟨fun i hi _ => @HasProjectiveDimensionLT.subsingleton' _ _ _ _ _ h i (by omega) _⟩

/-! ### Section 3: Countable-group case `cd = 0` -/

private lemma trivialOrbitMod_projective_of_countable (G : Type) [Group G] [Countable G] :
    Projective (trivialOrbitMod G (inducedFamily cntClass G)) := by
  let F := inducedFamily cntClass G
  let T : OrbitCat G F := ⟨⊤, mem_cnt.mpr inferInstance⟩
  have hsub : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  let toT : ∀ H : OrbitCat G F, H ⟶ T :=
    fun _ => ⟨fun _ => QuotientGroup.mk 1, fun _ _ => hsub.elim _ _⟩
  have huniq : ∀ {H : OrbitCat G F} (φ : H ⟶ T), φ = toT H := fun φ =>
    Subtype.ext (funext fun _ => hsub.elim _ _)
  refine ⟨fun {E X} f e he => ?_⟩
  obtain ⟨u, hu⟩ := (epi_iff_surj_functor e).mp he (Opposite.op T)
    (f.app (Opposite.op T) (1 : ℤ))
  refine ⟨{
    app := fun H => AddCommGrpCat.ofHom
      (zmultiplesHom (E.obj H) (E.map (toT H.unop).op u))
    naturality := fun {H K} g => by
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext_int
      simp only [trivialOrbitMod, Category.id_comp, AddCommGrpCat.hom_comp,
        AddMonoidHom.comp_apply, AddCommGrpCat.hom_ofHom, zmultiplesHom_apply, one_zsmul]
      change (E.map (toT K.unop).op).hom u = (E.map g).hom ((E.map (toT H.unop).op).hom u)
      have hop : (toT H.unop).op ≫ g = (g.unop ≫ toT H.unop).op := rfl
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hop, huniq (g.unop ≫ toT H.unop)]
  }, ?_⟩
  ext H : 2
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext_int
  have hnat : (e.app H) (E.map (toT H.unop).op u) =
      (X.map (toT H.unop).op) ((e.app (Opposite.op T)) u) :=
    ConcreteCategory.congr_hom (e.naturality (toT H.unop).op) u
  have hfnat : (f.app H) (1 : ℤ) =
      (X.map (toT H.unop).op) ((f.app (Opposite.op T)) (1 : ℤ)) :=
    ConcreteCategory.congr_hom (f.naturality (toT H.unop).op) (1 : ℤ)
  change (e.app H).hom ((zmultiplesHom (E.obj H) _) (1 : ℤ)) = (f.app H).hom (1 : ℤ)
  rw [zmultiplesHom_apply, one_zsmul]
  exact hnat.trans ((congrArg _ hu).trans hfnat.symm)

private lemma cohomDim_eq_zero_of_countable (G : Type) [Group G] [Countable G] :
    cohomDim G (inducedFamily cntClass G) = 0 := by
  have : Projective (trivialOrbitMod G (inducedFamily cntClass G)) :=
    trivialOrbitMod_projective_of_countable G
  apply le_antisymm _ bot_le
  exact sInf_le ⟨0, Nat.cast_zero, projDimLE_zero_of_projective _⟩

/-! ### Section 4: Poset modules over countable subsets and pullback from `OrbitMod` -/

private abbrev CntPoset (Ω : Type) : Type := {U : Set Ω // U.Countable}

private abbrev PosetMod (Ω : Type) : Type 1 := (CntPoset Ω)ᵒᵖ ⥤ AddCommGrpCat.{0}

private def posetConstZ (Ω : Type) : PosetMod Ω where
  obj _ := AddCommGrpCat.of ℤ
  map _ := 𝟙 (AddCommGrpCat.of ℤ)

private noncomputable abbrev freePosetMod {Ω : Type} (J : Type) (W : J → CntPoset Ω) :
    PosetMod Ω where
  obj A := AddCommGrpCat.of ({j : J // A.unop ≤ W j} →₀ ℤ)
  map {A _} h := AddCommGrpCat.ofHom
    (Finsupp.lmapDomain ℤ ℤ (fun x : {j : J // A.unop ≤ W j} =>
      ⟨x.1, le_trans h.unop.le x.2⟩)).toAddMonoidHom
  map_id _ := finsupp_hom_ext fun ⟨_, _⟩ => by simp
  map_comp _ _ := finsupp_hom_ext fun ⟨_, _⟩ => by simp

private lemma freePosetMod_map_single {Ω : Type} {J : Type} {W : J → CntPoset Ω}
    {U V : CntPoset Ω} (h : U ≤ V) (j : J) (hV : V ≤ W j) (c : ℤ) :
    (freePosetMod J W).map (homOfLE h).op (Finsupp.single ⟨j, hV⟩ c) =
      Finsupp.single ⟨j, le_trans h hV⟩ c := by
  exact Finsupp.mapDomain_single

private lemma freePosetMod_projective {Ω : Type} (J : Type) (W : J → CntPoset Ω) :
    Projective (freePosetMod J W) := by
  refine ⟨fun {E X} f e he => ?_⟩
  have hsurj := (epi_iff_surj_functor e).mp he
  choose lift hlift using fun j : J =>
    hsurj (Opposite.op (W j)) (f.app (Opposite.op (W j)) (Finsupp.single ⟨j, le_rfl⟩ 1))
  refine ⟨{
    app := fun A => AddCommGrpCat.ofHom
      (Finsupp.lift (E.obj A) ℤ {j : J // A.unop ≤ W j}
        (fun x => E.map (homOfLE x.2).op (lift x.1))).toAddMonoidHom
    naturality := fun {_ _} g => finsupp_hom_ext fun ⟨j, hj⟩ => by
      simp only [freePosetMod, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply,
        AddCommGrpCat.hom_ofHom, LinearMap.toAddMonoidHom_coe, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, Finsupp.lift_apply, Finsupp.sum_single_index, one_smul,
        zero_smul]
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
  }, ?_⟩
  ext A : 2
  refine finsupp_hom_ext fun ⟨j, hj⟩ => ?_
  have hnat : (e.app A) (E.map (homOfLE hj).op (lift j)) =
      (X.map (homOfLE hj).op) ((e.app (Opposite.op (W j))) (lift j)) :=
    ConcreteCategory.congr_hom (e.naturality (homOfLE hj).op) (lift j)
  have hfnat : (f.app A) (Finsupp.single ⟨j, hj⟩ 1) =
      (X.map (homOfLE hj).op) ((f.app (Opposite.op (W j)))
        (Finsupp.single (⟨j, le_rfl⟩ : {a : J // W j ≤ W a}) 1)) := by
    have h0 := ConcreteCategory.congr_hom (f.naturality (homOfLE hj).op)
      (Finsupp.single (⟨j, le_rfl⟩ : {a : J // W j ≤ W a}) (1 : ℤ))
    change (f.app A).hom (((freePosetMod J W).map (homOfLE hj).op).hom _) =
      (X.map (homOfLE hj).op).hom ((f.app _).hom _) at h0
    rwa [freePosetMod_map_single] at h0
  change (e.app A).hom ((Finsupp.lift (E.obj A) ℤ {a : J // A.unop ≤ W a} _)
    (Finsupp.single ⟨j, hj⟩ 1)) = (f.app A).hom (Finsupp.single ⟨j, hj⟩ 1)
  rw [finsupp_lift_single_one]
  exact hnat.trans ((congrArg _ (hlift j)).trans hfnat.symm)

private lemma projective_retract_of_freePosetMod {Ω : Type} (M : PosetMod Ω) [Projective M] :
    ∃ (J : Type) (W : J → CntPoset Ω) (ι : M ⟶ freePosetMod J W)
      (π : freePosetMod J W ⟶ M), ι ≫ π = 𝟙 M := by
  let J : Type := Σ A : CntPoset Ω, M.obj (Opposite.op A)
  let W : J → CntPoset Ω := Sigma.fst
  let π : freePosetMod J W ⟶ M :=
    { app := fun A => AddCommGrpCat.ofHom
        (Finsupp.lift (M.obj A) ℤ {j : J // A.unop ≤ W j}
          (fun x => M.map (homOfLE x.2).op x.1.2)).toAddMonoidHom
      naturality := fun {_ _} g => finsupp_hom_ext fun ⟨j, hj⟩ => by
        simp only [freePosetMod, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply,
          AddCommGrpCat.hom_ofHom, LinearMap.toAddMonoidHom_coe, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_single, Finsupp.lift_apply, Finsupp.sum_single_index, one_smul,
          zero_smul]
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl }
  have hπ : Epi π := (epi_iff_surj_functor π).mpr fun A m =>
    ⟨Finsupp.single (⟨⟨A.unop, m⟩, le_rfl⟩ : {j : J // A.unop ≤ W j}) 1,
      by refine (finsupp_lift_single_one (M := M.obj A) _ (⟨⟨A.unop, m⟩,
        le_rfl⟩ : {j : J // A.unop ≤ W j})).trans ?_; rw [show homOfLE (le_refl A.unop) =
          𝟙 A.unop from rfl, op_id, M.map_id]; rfl⟩
  exact ⟨J, W, Projective.factorThru (𝟙 M) π, π, Projective.factorThru_comp (𝟙 M) π⟩

private noncomputable def freeOrbitMod {G : Type} [Group G] {F : Set (Subgroup G)}
    (I : Type) (H : I → OrbitCat G F) : OrbitMod G F where
  obj K := AddCommGrpCat.of ((Σ i : I, K.unop ⟶ H i) →₀ ℤ)
  map {K _} g := AddCommGrpCat.ofHom
    (Finsupp.lmapDomain ℤ ℤ (fun x : Σ i : I, K.unop ⟶ H i =>
      ⟨x.1, g.unop ≫ x.2⟩)).toAddMonoidHom
  map_id _ := finsupp_hom_ext fun ⟨_, _⟩ => by simp
  map_comp _ _ := finsupp_hom_ext fun ⟨_, _⟩ => by simp [Category.assoc]

private lemma freeOrbitMod_projective {G : Type} [Group G] {F : Set (Subgroup G)}
    (I : Type) (H : I → OrbitCat G F) : Projective (freeOrbitMod I H) := by
  refine ⟨fun {E X} f e he => ?_⟩
  have hsurj := (epi_iff_surj_functor e).mp he
  choose lift hlift using fun i : I =>
    hsurj (Opposite.op (H i)) (f.app (Opposite.op (H i)) (Finsupp.single ⟨i, 𝟙 (H i)⟩ 1))
  refine ⟨{
    app := fun K => AddCommGrpCat.ofHom
      (Finsupp.lift (E.obj K) ℤ (Σ i : I, K.unop ⟶ H i)
        (fun x => E.map x.2.op (lift x.1))).toAddMonoidHom
    naturality := fun {_ _} g => finsupp_hom_ext fun ⟨i, φ⟩ => by
      simp only [freeOrbitMod, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply,
        AddCommGrpCat.hom_ofHom, LinearMap.toAddMonoidHom_coe, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, Finsupp.lift_apply, Finsupp.sum_single_index, one_smul,
        zero_smul, op_comp, Functor.map_comp]
      rfl
  }, ?_⟩
  ext K : 2
  refine finsupp_hom_ext fun ⟨i, φ⟩ => ?_
  have hnat : (e.app K) (E.map φ.op (lift i)) =
      (X.map φ.op) ((e.app (Opposite.op (H i))) (lift i)) :=
    ConcreteCategory.congr_hom (e.naturality φ.op) (lift i)
  have hfnat : (f.app K) (Finsupp.single ⟨i, φ⟩ 1) =
      (X.map φ.op) ((f.app (Opposite.op (H i)))
        (Finsupp.single (⟨i, 𝟙 (H i)⟩ : Σ a : I, H i ⟶ H a) 1)) := by
    have h0 := ConcreteCategory.congr_hom (f.naturality φ.op)
      (Finsupp.single (⟨i, 𝟙 (H i)⟩ : Σ a : I, H i ⟶ H a) (1 : ℤ))
    change (f.app K).hom (Finsupp.mapDomain _ (Finsupp.single _ 1)) =
      (X.map φ.op).hom ((f.app _).hom _) at h0
    rwa [Finsupp.mapDomain_single, Category.comp_id] at h0
  change (e.app K).hom ((Finsupp.lift (E.obj K) ℤ (Σ a : I, K.unop ⟶ H a) _)
    (Finsupp.single ⟨i, φ⟩ 1)) = (f.app K).hom (Finsupp.single ⟨i, φ⟩ 1)
  rw [finsupp_lift_single_one]
  exact hnat.trans ((congrArg _ (hlift i)).trans hfnat.symm)

private lemma orbitMod_exists_free_epi {G : Type} [Group G] {F : Set (Subgroup G)}
    (Q : OrbitMod G F) :
    ∃ (I : Type) (H : I → OrbitCat G F) (π : freeOrbitMod I H ⟶ Q), Epi π := by
  let I : Type := Σ K : OrbitCat G F, Q.obj (Opposite.op K)
  let H : I → OrbitCat G F := Sigma.fst
  let π : freeOrbitMod I H ⟶ Q :=
    { app := fun K => AddCommGrpCat.ofHom
        (Finsupp.lift (Q.obj K) ℤ (Σ i : I, K.unop ⟶ H i)
          (fun x => Q.map x.2.op x.1.2)).toAddMonoidHom
      naturality := fun {_ _} g => finsupp_hom_ext fun ⟨i, φ⟩ => by
        simp only [freeOrbitMod, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply,
          AddCommGrpCat.hom_ofHom, LinearMap.toAddMonoidHom_coe, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_single, Finsupp.lift_apply, Finsupp.sum_single_index, one_smul,
          zero_smul, op_comp, Functor.map_comp]
        rfl }
  refine ⟨I, H, π, (epi_iff_surj_functor π).mpr fun K q => ?_⟩
  exact ⟨Finsupp.single (⟨⟨K.unop, q⟩, 𝟙 K.unop⟩ : Σ i : I, K.unop ⟶ H i) 1,
    by refine (finsupp_lift_single_one (M := Q.obj K) _ (⟨⟨K.unop, q⟩, 𝟙 K.unop⟩ : Σ i : I,
      K.unop ⟶ H i)).trans ?_; rw [op_id, Q.map_id]; rfl⟩

private def cosetMapOfLe {G : Type} [Group G] {K H : Subgroup G} (h : K ≤ H) :
    G ⧸ K → G ⧸ H :=
  Quotient.lift (fun g : G => (QuotientGroup.mk g : G ⧸ H)) fun _ _ hab =>
    QuotientGroup.eq.mpr (h (QuotientGroup.leftRel_apply.mp hab))

private def orbitHomOfLe {G : Type} [Group G] {F : Set (Subgroup G)}
    {K H : OrbitCat G F} (h : K.1 ≤ H.1) : K ⟶ H :=
  ⟨cosetMapOfLe h, fun _ x => by obtain ⟨_, rfl⟩ := QuotientGroup.mk_surjective x; rfl⟩

private def orbitHomEquivFixed {G : Type} [Group G] {F : Set (Subgroup G)}
    (K H : OrbitCat G F) :
    (K ⟶ H) ≃ {c : G ⧸ H.1 // ∀ k ∈ K.1, k • c = c} where
  toFun f := ⟨f.1 (QuotientGroup.mk 1), fun k hk => by
    rw [← f.2 k (QuotientGroup.mk 1)]
    refine congrArg f.1 ?_
    change (QuotientGroup.mk (k * 1) : G ⧸ K.1) = QuotientGroup.mk 1
    rw [QuotientGroup.eq]
    simpa using hk⟩
  invFun c := ⟨Quotient.lift (fun g : G => g • c.1) (fun a b hab => by
      have hmem : a⁻¹ * b ∈ K.1 := QuotientGroup.leftRel_apply.mp hab
      calc a • c.1 = a • ((a⁻¹ * b) • c.1) := by rw [c.2 _ hmem]
        _ = b • c.1 := by rw [← mul_smul, mul_inv_cancel_left]),
    fun g x => by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      exact mul_smul g a c.1⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    change a • f.1 (QuotientGroup.mk 1) = f.1 (QuotientGroup.mk a)
    rw [← f.2 a (QuotientGroup.mk 1)]
    refine congrArg f.1 ?_
    change (QuotientGroup.mk (a * 1) : G ⧸ K.1) = QuotientGroup.mk a
    rw [mul_one]
  right_inv c := Subtype.ext (one_smul G c.1)

private def posetToOrbit {G : Type} [Group G] {Ω : Type} (emb : Ω ↪ G) :
    CntPoset Ω ⥤ OrbitCat G (inducedFamily cntClass G) where
  obj U := ⟨Subgroup.closure (emb '' U.1),
    mem_cnt.mpr (countable_subgroup_closure (U.2.image emb))⟩
  map h := orbitHomOfLe (Subgroup.closure_mono (Set.image_mono h.le))
  map_id _ := Subtype.ext (funext fun x => by
    obtain ⟨_, rfl⟩ := QuotientGroup.mk_surjective x; rfl)
  map_comp _ _ := Subtype.ext (funext fun x => by
    obtain ⟨_, rfl⟩ := QuotientGroup.mk_surjective x; rfl)

private def pullbackMod {G : Type} [Group G] {Ω : Type} (emb : Ω ↪ G) :
    OrbitMod G (inducedFamily cntClass G) ⥤ PosetMod Ω :=
  (Functor.whiskeringLeft _ _ _).obj (posetToOrbit emb).op

private lemma pullback_freeOrbitMod_projective {G : Type} [Group G] {Ω : Type} (emb : Ω ↪ G)
    (I : Type) (H : I → OrbitCat G (inducedFamily cntClass G)) :
    Projective ((pullbackMod emb).obj (freeOrbitMod I H)) := by
  let J : Type := Σ i : I, G ⧸ (H i).1
  have hcnt : ∀ j : J, {w : Ω | emb w • j.2 = j.2}.Countable := by
    rintro ⟨i, c⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    have : Countable (H i).1 := mem_cnt.mp (H i).2
    let S := {w : Ω | emb w • (QuotientGroup.mk g : G ⧸ (H i).1) = QuotientGroup.mk g}
    have hmem : ∀ w : S, g⁻¹ * emb w.1 * g ∈ (H i).1 := fun w => by
      have hw : QuotientGroup.mk (s := (H i).1) (emb w.1 * g) = QuotientGroup.mk g := w.2
      rw [QuotientGroup.eq] at hw
      simpa [mul_assoc] using (H i).1.inv_mem hw
    have hinj : Function.Injective (fun w : S => (⟨g⁻¹ * emb w.1 * g, hmem w⟩ : (H i).1)) := by
      intro a b hab
      have h1 : g⁻¹ * emb a.1 * g = g⁻¹ * emb b.1 * g := congrArg Subtype.val hab
      exact Subtype.ext (emb.injective (mul_left_cancel (mul_right_cancel h1)))
    exact @Set.to_countable _ S hinj.countable
  let W : J → CntPoset Ω := fun j => ⟨{w : Ω | emb w • j.2 = j.2}, hcnt j⟩
  have hiff : ∀ (U : CntPoset Ω) (j : J),
      (∀ k ∈ Subgroup.closure (emb '' U.1), k • j.2 = j.2) ↔ U ≤ W j := fun U j => by
    change (Subgroup.closure (emb '' U.1) ≤ MulAction.stabilizer G j.2) ↔
      U.1 ⊆ {w : Ω | emb w • j.2 = j.2}
    rw [Subgroup.closure_le]
    exact ⟨fun h w hw => h ⟨w, hw, rfl⟩, by rintro h _ ⟨w, hw, rfl⟩; exact h hw⟩
  let eqvIdx : ∀ U : CntPoset Ω,
      (Σ i : I, (posetToOrbit emb).obj U ⟶ H i) ≃ {j : J // U ≤ W j} := fun U =>
    { toFun := fun x =>
        let c := orbitHomEquivFixed _ _ x.2
        ⟨⟨x.1, c.1⟩, (hiff U ⟨x.1, c.1⟩).mp c.2⟩
      invFun := fun y =>
        ⟨y.1.1, (orbitHomEquivFixed _ _).symm ⟨y.1.2, (hiff U y.1).mpr y.2⟩⟩
      left_inv := fun ⟨i, φ⟩ => Sigma.ext rfl (heq_of_eq ((orbitHomEquivFixed _ _).left_inv φ))
      right_inv := fun ⟨⟨i, c⟩, _⟩ =>
        Subtype.ext (Sigma.ext rfl (heq_of_eq (one_smul G c))) }
  let iso : (pullbackMod emb).obj (freeOrbitMod I H) ≅ freePosetMod J W :=
    NatIso.ofComponents
      (fun A => AddEquiv.toAddCommGrpIso (Finsupp.domLCongr (eqvIdx A.unop)).toAddEquiv)
      (fun {A B} g => finsupp_hom_ext fun x => by
        let fAB : (Σ i : I, (posetToOrbit emb).obj A.unop ⟶ H i) →
            (Σ i : I, (posetToOrbit emb).obj B.unop ⟶ H i) :=
          fun y => ⟨y.1, ((posetToOrbit emb).map g.unop) ≫ y.2⟩
        let gAB : {j : J // A.unop ≤ W j} → {j : J // B.unop ≤ W j} :=
          fun y => ⟨y.1, le_trans g.unop.le y.2⟩
        have h1 : ((freeOrbitMod I H).map ((posetToOrbit emb).map g.unop).op).hom
            (Finsupp.single x 1) = Finsupp.single (fAB x) 1 := Finsupp.mapDomain_single
        have h2 : ((freePosetMod J W).map g).hom (Finsupp.single (eqvIdx A.unop x) 1) =
            Finsupp.single (gAB (eqvIdx A.unop x)) 1 := Finsupp.mapDomain_single
        change (Finsupp.domLCongr (R := ℤ) (M := ℤ) (eqvIdx B.unop))
          (((freeOrbitMod I H).map ((posetToOrbit emb).map g.unop).op).hom (Finsupp.single x 1)) =
          ((freePosetMod J W).map g).hom
            ((Finsupp.domLCongr (R := ℤ) (M := ℤ) (eqvIdx A.unop)) (Finsupp.single x 1))
        rw [h1, Finsupp.domLCongr_single, Finsupp.domLCongr_single, h2]
        apply congrArg (fun z : {j : J // B.unop ≤ W j} => Finsupp.single z (1 : ℤ))
        apply Subtype.ext; apply Sigma.ext rfl; apply heq_of_eq
        change x.2.1 (((posetToOrbit emb).map g.unop).1 (QuotientGroup.mk 1)) =
          x.2.1 (QuotientGroup.mk 1)
        rfl)
  exact @Projective.of_iso _ _ _ _ iso.symm (freePosetMod_projective J W)

private lemma pullback_projective {G : Type} [Group G] {Ω : Type} (emb : Ω ↪ G)
    (Q : OrbitMod G (inducedFamily cntClass G)) [Projective Q] :
    Projective ((pullbackMod emb).obj Q) := by
  obtain ⟨I, H, π, hπ⟩ := orbitMod_exists_free_epi Q
  let ι := Projective.factorThru (𝟙 Q) π
  have hcomp : ι ≫ π = 𝟙 Q := Projective.factorThru_comp (𝟙 Q) π
  have : Projective ((pullbackMod emb).obj (freeOrbitMod I H)) :=
    pullback_freeOrbitMod_projective emb I H
  refine ⟨fun {_ _} f e he => ?_⟩
  refine ⟨(pullbackMod emb).map ι ≫ Projective.factorThru ((pullbackMod emb).map π ≫ f) e, ?_⟩
  rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc,
    ← (pullbackMod emb).map_comp, hcomp, CategoryTheory.Functor.map_id, Category.id_comp]

private lemma pullback_shortExact {G : Type} [Group G] {Ω : Type} (emb : Ω ↪ G)
    {S : ShortComplex (OrbitMod G (inducedFamily cntClass G))} (hS : S.ShortExact) :
    (ShortComplex.mk ((pullbackMod emb).map S.f) ((pullbackMod emb).map S.g) (by
      rw [← (pullbackMod emb).map_comp, S.zero]; rfl)).ShortExact :=
  shortExact_functor_of_app _ _ _
    (fun A => (shortExact_app_of_functor hS ((posetToOrbit emb).op.obj A)).1)
    (fun A => (shortExact_app_of_functor hS ((posetToOrbit emb).op.obj A)).2.1)
    (fun A => (shortExact_app_of_functor hS ((posetToOrbit emb).op.obj A)).2.2)

private lemma pullback_projDimLE {G : Type} [Group G] {Ω : Type} (emb : Ω ↪ G) :
    ∀ (n : ℕ) (M : OrbitMod G (inducedFamily cntClass G)),
      HasProjectiveDimensionLE M n → HasProjectiveDimensionLE ((pullbackMod emb).obj M) n
  | 0, M, h => by
    have : Projective M := projective_of_projDimLE_zero M h
    have : Projective ((pullbackMod emb).obj M) := pullback_projective emb M
    exact projDimLE_zero_of_projective _
  | m + 1, M, h => by
    obtain ⟨I, H, π, hπ⟩ := orbitMod_exists_free_epi M
    have : Projective (freeOrbitMod I H) := freeOrbitMod_projective I H
    have hS := kerSubfunctor_shortExact π
    have hK : HasProjectiveDimensionLE (kerSubfunctor π) m :=
      (shortExact_projDimLE_iff hS m).mp h
    have hK' := pullback_projDimLE emb m (kerSubfunctor π) hK
    have : Projective ((pullbackMod emb).obj (freeOrbitMod I H)) :=
      pullback_projective emb (freeOrbitMod I H)
    exact (shortExact_projDimLE_iff (pullback_shortExact emb hS) m).mpr hK'

/-! ### Section 5: Bar resolution of `posetConstZ` -/

private noncomputable def barF0 (Ω : Type) : PosetMod Ω :=
  freePosetMod (CntPoset Ω) id

private noncomputable def barAugHom {Ω : Type} (A : CntPoset Ω) :
    ({U : CntPoset Ω // A ≤ U} →₀ ℤ) →+ ℤ :=
  (Finsupp.lift ℤ ℤ {U : CntPoset Ω // A ≤ U} (fun _ => (1 : ℤ))).toAddMonoidHom

private lemma barAugHom_single {Ω : Type} (A : CntPoset Ω) (u : {U : CntPoset Ω // A ≤ U})
    (c : ℤ) : barAugHom A (Finsupp.single u c) = c :=
  (finsupp_lift_single (M := ℤ) (fun _ : {U : CntPoset Ω // A ≤ U} => (1 : ℤ)) u c).trans
    (mul_one c)

private noncomputable def barAug (Ω : Type) : barF0 Ω ⟶ posetConstZ Ω where
  app A := AddCommGrpCat.ofHom (barAugHom A.unop)
  naturality {A B} g := finsupp_hom_ext fun u => by
    let f0 : {U : CntPoset Ω // A.unop ≤ U} → {U : CntPoset Ω // B.unop ≤ U} :=
      fun y => ⟨y.1, le_trans g.unop.le y.2⟩
    change barAugHom B.unop (Finsupp.mapDomain f0 (Finsupp.single u 1)) =
      barAugHom A.unop (Finsupp.single u 1)
    rw [Finsupp.mapDomain_single, barAugHom_single, barAugHom_single]

private lemma barAug_epi (Ω : Type) : Epi (barAug Ω) :=
  (epi_iff_surj_functor _).mpr fun A (n : ℤ) =>
    ⟨Finsupp.single (⟨A.unop, le_rfl⟩ : {U : CntPoset Ω // A.unop ≤ U}) n,
      (finsupp_lift_single (M := ℤ) _ (⟨A.unop,
        le_rfl⟩ : {U : CntPoset Ω // A.unop ≤ U}) n).trans (mul_one (n : ℤ))⟩

private noncomputable abbrev barK (Ω : Type) : PosetMod Ω :=
  kerSubfunctor (barAug Ω)

private lemma barK_projective_of_projDimLE_one {Ω : Type}
    (h : HasProjectiveDimensionLE (posetConstZ Ω) 1) : Projective (barK Ω) := by
  have : Epi (barAug Ω) := barAug_epi Ω
  have : Projective (barF0 Ω) := freePosetMod_projective _ _
  exact projective_of_projDimLE_zero _
    ((shortExact_projDimLE_iff (kerSubfunctor_shortExact (barAug Ω)) 0).mp h)

private abbrev barF1Idx (Ω : Type) : Type :=
  {p : CntPoset Ω × CntPoset Ω // p.1 ≤ p.2}

private noncomputable def barF1 (Ω : Type) : PosetMod Ω :=
  freePosetMod (barF1Idx Ω) (fun p => p.1.1)

private noncomputable def barD1Hom {Ω : Type} (A : CntPoset Ω) :
    ({p : barF1Idx Ω // A ≤ p.1.1} →₀ ℤ) →+ ({U : CntPoset Ω // A ≤ U} →₀ ℤ) :=
  (Finsupp.lift ({U : CntPoset Ω // A ≤ U} →₀ ℤ) ℤ {p : barF1Idx Ω // A ≤ p.1.1}
    (fun x => Finsupp.single ⟨x.1.1.1, x.2⟩ 1 -
      Finsupp.single ⟨x.1.1.2, le_trans x.2 x.1.2⟩ 1)).toAddMonoidHom

private lemma barD1Hom_single {Ω : Type} (A : CntPoset Ω) (p : barF1Idx Ω) (hp : A ≤ p.1.1)
    (c : ℤ) :
    barD1Hom A (Finsupp.single ⟨p, hp⟩ c) =
      Finsupp.single ⟨p.1.1, hp⟩ c - Finsupp.single ⟨p.1.2, le_trans hp p.2⟩ c := by
  refine (finsupp_lift_single (M := {U : CntPoset Ω // A ≤ U} →₀ ℤ) _
    (⟨p, hp⟩ : {q : barF1Idx Ω // A ≤ q.1.1}) c).trans ?_
  rw [zsmul_sub, Finsupp.smul_single, Finsupp.smul_single, zsmul_eq_mul, mul_one]; rfl

private noncomputable def barD1 (Ω : Type) : barF1 Ω ⟶ barF0 Ω where
  app A := AddCommGrpCat.ofHom (barD1Hom A.unop)
  naturality {A B} g := finsupp_hom_ext fun ⟨p, hp⟩ => by
    let f1 : {q : barF1Idx Ω // A.unop ≤ q.1.1} → {q : barF1Idx Ω // B.unop ≤ q.1.1} :=
      fun y => ⟨y.1, le_trans g.unop.le y.2⟩
    let f0 : {U : CntPoset Ω // A.unop ≤ U} → {U : CntPoset Ω // B.unop ≤ U} :=
      fun y => ⟨y.1, le_trans g.unop.le y.2⟩
    change barD1Hom B.unop (Finsupp.mapDomain f1 (Finsupp.single ⟨p, hp⟩ 1)) =
      Finsupp.mapDomain f0 (barD1Hom A.unop (Finsupp.single ⟨p, hp⟩ 1))
    rw [Finsupp.mapDomain_single, barD1Hom_single, barD1Hom_single,
      Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_single]

private lemma barD1Hom_mem_barK {Ω : Type} (A : (CntPoset Ω)ᵒᵖ)
    (x : {p : barF1Idx Ω // A.unop ≤ p.1.1} →₀ ℤ) :
    barAugHom A.unop (barD1Hom A.unop x) = 0 := by
  have hcomp : (barAugHom A.unop).comp (barD1Hom A.unop) = 0 :=
    AddMonoidHom.ext fun y => by
      rw [← Finsupp.sum_single y, Finsupp.sum, map_sum]
      refine Finset.sum_eq_zero fun ⟨p, hp⟩ _ => ?_
      change barAugHom A.unop (barD1Hom A.unop (Finsupp.single ⟨p, hp⟩ _)) = 0
      rw [barD1Hom_single, map_sub, barAugHom_single, barAugHom_single, sub_self]
  exact DFunLike.congr_fun hcomp x

private noncomputable def barD1ToK (Ω : Type) : barF1 Ω ⟶ barK Ω where
  app A := AddCommGrpCat.ofHom
    { toFun := fun x => ⟨barD1Hom A.unop x, barD1Hom_mem_barK A x⟩
      map_zero' := Subtype.ext (map_zero (barD1Hom A.unop))
      map_add' := fun x y => Subtype.ext (map_add (barD1Hom A.unop) x y) }
  naturality {_ _} g := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x =>
    Subtype.ext (ConcreteCategory.congr_hom ((barD1 Ω).naturality g) x))

private lemma barD1ToK_epi (Ω : Type) : Epi (barD1ToK Ω) := by
  rw [epi_iff_surj_functor]
  rintro A ⟨z, hz⟩
  let z' : {U : CntPoset Ω // A.unop ≤ U} →₀ ℤ := z
  let w : {q : barF1Idx Ω // A.unop ≤ q.1.1} →₀ ℤ := z'.sum (fun u c =>
    Finsupp.single (⟨⟨(A.unop, u.1), u.2⟩, le_rfl⟩ : {q : barF1Idx Ω // A.unop ≤ q.1.1}) (-c))
  refine ⟨w, Subtype.ext ?_⟩
  change barD1Hom A.unop w = z'
  have hsum : ∑ x ∈ z'.support, z' x = 0 := by
    have hz' : barAugHom A.unop z' = 0 := hz
    simpa [barAugHom, Finsupp.lift_apply, Finsupp.sum] using hz'
  have h1 : barD1Hom A.unop w =
      ∑ u ∈ z'.support, (Finsupp.single u (z' u) - Finsupp.single ⟨A.unop, le_rfl⟩ (z' u)) := by
    simp only [w, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [barD1Hom_single A.unop ⟨(A.unop, u.1), u.2⟩ le_rfl (-z' u)]
    simp only [Finsupp.single_neg]; abel
  rw [h1, Finset.sum_sub_distrib, ← Finsupp.single_finsetSum, hsum, Finsupp.single_zero,
    sub_zero]
  exact Finsupp.sum_single z'

private noncomputable abbrev barL (Ω : Type) : PosetMod Ω :=
  kerSubfunctor (barD1 Ω)

private lemma barL_projective_of_projDimLE_two {Ω : Type}
    (h : HasProjectiveDimensionLE (posetConstZ Ω) 2) : Projective (barL Ω) := by
  have : Epi (barAug Ω) := barAug_epi Ω
  have : Projective (barF0 Ω) := freePosetMod_projective _ _
  have h1 : HasProjectiveDimensionLE (barK Ω) 1 :=
    (shortExact_projDimLE_iff (kerSubfunctor_shortExact (barAug Ω)) 1).mp h
  have : Epi (barD1ToK Ω) := barD1ToK_epi Ω
  have : Projective (barF1 Ω) := freePosetMod_projective _ _
  have hS : (ShortComplex.mk (kerSubfunctorIncl (barD1 Ω)) (barD1ToK Ω) (by
      ext A : 2; exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => Subtype.ext
        x.2))).ShortExact :=
    shortExact_functor_of_app _ _ _
      (fun _ => Subtype.val_injective)
      ((epi_iff_surj_functor (barD1ToK Ω)).mp inferInstance)
      (fun _ x hx => ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩)
  exact projective_of_projDimLE_zero _ ((shortExact_projDimLE_iff hS 0).mp h1)

/-! ### Section 6: Mitchell `n = 1` lower bound for `aleph_1` -/

private lemma barK_Om1_not_projective : ¬ Projective (barK Om1) := by
  intro hproj
  obtain ⟨J, W, ι, π, hret⟩ := projective_retract_of_freePosetMod (barK Om1)
  let uJ : ∀ j : J, {U : CntPoset Om1 // W j ≤ U} →₀ ℤ := fun j =>
    (π.app (Opposite.op (W j)) (Finsupp.single ⟨j, le_rfl⟩ 1)).1
  have hπ_single : ∀ (A : CntPoset Om1) (j : J) (hA : A ≤ W j),
      (π.app (Opposite.op A) (Finsupp.single ⟨j, hA⟩ 1)).1 =
        (barF0 Om1).map (homOfLE hA).op (uJ j) := fun A j hA => by
    have hnat : π.app (Opposite.op A)
        ((freePosetMod J W).map (homOfLE hA).op
          (Finsupp.single (⟨j, le_rfl⟩ : {a : J // W j ≤ W a}) (1 : ℤ))) =
        (barK Om1).map (homOfLE hA).op
          (π.app (Opposite.op (W j)) (Finsupp.single ⟨j, le_rfl⟩ 1)) :=
      ConcreteCategory.congr_hom (π.naturality (homOfLE hA).op)
        (Finsupp.single (⟨j, le_rfl⟩ : {a : J // W j ≤ W a}) (1 : ℤ))
    rw [freePosetMod_map_single hA j le_rfl 1] at hnat
    exact congrArg Subtype.val hnat
  let spanJ : J → Set Om1 := fun j => (W j).1 ∪ ⋃ p ∈ (uJ j).support, p.1.1
  have hspan_cnt : ∀ j : J, (spanJ j).Countable := fun j =>
    (W j).2.union ((uJ j).support.countable_toSet.biUnion fun p _ => p.1.2)
  let C : ∀ a : Ordinal.{0}, a < om1 → CntPoset Om1 := fun a ha =>
    ⟨{x : Om1 | om1Val x < a},
      @Set.to_countable _ {x : Om1 | om1Val x < a} (countable_om1_lt a ha)⟩
  have hC_mono : ∀ {a b : Ordinal.{0}} (ha : a < om1) (hb : b < om1),
      a ≤ b → C a ha ≤ C b hb :=
        fun {a _} _ _ hab w hx => lt_of_lt_of_le (show om1Val w < a from hx) hab
  have hC_not_le : ∀ {a b : Ordinal.{0}} (ha : a < om1) (hb : b < om1),
      a < b → ¬ (C b hb ≤ C a ha) := fun {a b} ha hb hab hle => by
    have hmem : om1Mk a ha ∈ (C b hb).1 := by change om1Val (om1Mk a ha) < b; rwa [om1Val_mk]
    have hlt' : om1Val (om1Mk a ha) < a := hle hmem
    rw [om1Val_mk] at hlt'
    exact lt_irrefl a hlt'
  let s1 : ∀ {b a : Ordinal.{0}} (hb : b < om1) (ha : a < om1), b ≤ a →
      (barK Om1).obj (Opposite.op (C b hb)) := fun {b _} hb ha hba =>
    ⟨(Finsupp.single ⟨C b hb, le_rfl⟩ 1 - Finsupp.single ⟨C _ ha, hC_mono hb ha hba⟩ 1 :
        {U : CntPoset Om1 // C b hb ≤ U} →₀ ℤ),
      by
        change barAugHom (C b hb) _ = 0
        rw [map_sub, barAugHom_single, barAugHom_single, sub_self]⟩
  have hstep : ∀ g : Om1, ∃ d : Om1, g < d ∧
      ∀ j ∈ (ι.app (Opposite.op (C 0 om1_pos))
        (s1 om1_pos (om1Val_lt g) zero_le)).support,
        spanJ j.1 ⊆ (C (om1Val d) (om1Val_lt d)).1 := fun g => by
    let S := (ι.app (Opposite.op (C 0 om1_pos))
      (s1 om1_pos (om1Val_lt g) zero_le)).support
    let E : Set Om1 := ⋃ j ∈ S, spanJ j.1
    have : Countable E := (S.countable_toSet.biUnion fun j _ => hspan_cnt j.1).to_subtype
    let d0 := Order.succ (iSup fun x : E => om1Val x.1)
    have hd0 : d0 < om1 := succ_lt_om1 (iSup_lt_om1 _ fun x => om1Val_lt x.1)
    let d1 := Order.succ (max (om1Val g) d0)
    have hd1 : d1 < om1 := succ_lt_om1 (max_lt (om1Val_lt g) hd0)
    refine ⟨om1Mk d1 hd1, ?_, fun j hj x hx => ?_⟩
    · change om1Val g < om1Val (om1Mk d1 hd1)
      rw [om1Val_mk]; exact Order.lt_succ_of_le (le_max_left _ _)
    · change om1Val x < om1Val (om1Mk d1 hd1)
      rw [om1Val_mk]
      have hxd0 : om1Val x < d0 :=
        Order.lt_succ_of_le (le_ciSup (f := fun u : E => om1Val u.1) Ordinal.bddAbove_of_small ⟨x,
          Set.mem_biUnion hj hx⟩)
      exact lt_trans hxd0 (Order.lt_succ_of_le (le_max_right _ _))
  choose phi hphi_lt hphi_sub using hstep
  let xi : ℕ → Om1 := fun k => Nat.rec (om1Mk 0 om1_pos) (fun _ cur => phi cur) k
  have hxi_strict : StrictMono (fun k : ℕ => (om1Val (xi k))) :=
    strictMono_nat_of_lt_succ fun k => hphi_lt (xi k)
  let lam : Ordinal.{0} := iSup (fun k : ℕ => (om1Val (xi k)))
  have hlam : lam < om1 := iSup_lt_om1 _ fun k => (om1Val_lt (xi k))
  have hxi_lt_lam : ∀ k : ℕ, (om1Val (xi k)) < lam := fun k =>
    lt_of_lt_of_le (hxi_strict (Nat.lt_succ_self k)) (le_ciSup (f :=
      fun n : ℕ => (om1Val (xi n))) Ordinal.bddAbove_of_small (k + 1))
  let z_0lam : {j : J // C 0 om1_pos ≤ W j} →₀ ℤ :=
    ι.app (Opposite.op (C 0 om1_pos)) (s1 om1_pos hlam zero_le)
  have hpick : ∀ j : {j : J // C 0 om1_pos ≤ W j},
      ∃ k : ℕ, C (om1Val (xi k)) (om1Val_lt (xi k)) ≤ W j.1 → C lam hlam ≤ W j.1 := fun j => by
    by_cases h : C lam hlam ≤ W j.1
    · exact ⟨0, fun _ => h⟩
    · obtain ⟨x, hxL, hxW⟩ := Set.not_subset.mp h
      obtain ⟨k, hxk⟩ := Ordinal.lt_iSup_iff.mp (show om1Val x < lam from hxL)
      exact ⟨k, fun hle => (hxW (hle hxk)).elim⟩
  choose kOf hkOf using hpick
  let m : ℕ := z_0lam.support.sup kOf
  have hm_S0 : ∀ j ∈ z_0lam.support,
      C (om1Val (xi m)) (om1Val_lt (xi m)) ≤ W j.1 → C lam hlam ≤ W j.1 :=
    fun j hj hle => hkOf j (le_trans (hC_mono (om1Val_lt (xi (kOf j))) (om1Val_lt (xi m))
      (hxi_strict.monotone (Finset.le_sup hj))) hle)
  have hm_lt : (om1Val (xi m)) < lam := hxi_lt_lam m
  let h0m : C 0 om1_pos ≤ C (om1Val (xi m)) (om1Val_lt (xi m)) :=
      hC_mono om1_pos (om1Val_lt (xi m)) zero_le
  let hmL : C (om1Val (xi m)) (om1Val_lt (xi m)) ≤ C lam hlam :=
      hC_mono (om1Val_lt (xi m)) hlam hm_lt.le
  let z_m : {j : J // C (om1Val (xi m)) (om1Val_lt (xi m)) ≤ W j} →₀ ℤ :=
    ι.app (Opposite.op (C (om1Val (xi m)) (om1Val_lt (xi m)))) (s1 (om1Val_lt (xi m)) hlam
      hm_lt.le)
  let z_0m : {j : J // C 0 om1_pos ≤ W j} →₀ ℤ :=
    ι.app (Opposite.op (C 0 om1_pos)) (s1 om1_pos (om1Val_lt (xi m)) zero_le)
  have hcocyc : (freePosetMod J W).map (homOfLE h0m).op z_m = z_0lam - z_0m := by
    have hnat : (ι.app (Opposite.op (C 0 om1_pos))).hom
        ((barK Om1).map (homOfLE h0m).op (s1 (om1Val_lt (xi m)) hlam hm_lt.le)) =
        (freePosetMod J W).map (homOfLE h0m).op z_m :=
      ConcreteCategory.congr_hom (ι.naturality (homOfLE h0m).op)
        (s1 (om1Val_lt (xi m)) hlam hm_lt.le)
    rw [← hnat]
    change (ι.app (Opposite.op (C 0 om1_pos))).hom _ =
      (ι.app (Opposite.op (C 0 om1_pos))).hom _ - (ι.app (Opposite.op (C 0 om1_pos))).hom _
    rw [← map_sub]
    congr 1
    apply Subtype.ext
    let m0 : {U : CntPoset Om1 // C (om1Val (xi m)) (om1Val_lt (xi m)) ≤ U} →
        {U : CntPoset Om1 // C 0 om1_pos ≤ U} := fun y => ⟨y.1, le_trans h0m y.2⟩
    have hl : ((barK Om1).map (homOfLE h0m).op (s1 (om1Val_lt (xi m)) hlam hm_lt.le)).1 =
        Finsupp.mapDomain m0 (s1 (om1Val_lt (xi m)) hlam hm_lt.le).1 := rfl
    have hr : (s1 om1_pos hlam zero_le - s1 om1_pos (om1Val_lt (xi m)) zero_le).1 =
        (s1 om1_pos hlam zero_le).1 - (s1 om1_pos (om1Val_lt (xi m)) zero_le).1 := rfl
    rw [hl, hr]
    simp only [s1, m0, Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
    abel
  have hcoeff : ∀ x : {j : J // C (om1Val (xi m)) (om1Val_lt (xi m)) ≤ W j},
      z_m x = z_0lam ⟨x.1, le_trans h0m x.2⟩ - z_0m ⟨x.1, le_trans h0m x.2⟩ := fun x => by
    have hinj : Function.Injective (fun y : {j : J // C (om1Val (xi m)) (om1Val_lt (xi m)) ≤ W j}
        =>
        (⟨y.1, le_trans h0m y.2⟩ : {j : J // C 0 om1_pos ≤ W j})) :=
      fun _ _ h => Subtype.ext (Subtype.mk.inj h)
    have hlhs : ((freePosetMod J W).map (homOfLE h0m).op z_m) ⟨x.1, le_trans h0m x.2⟩ = z_m x :=
      Finsupp.mapDomain_apply hinj z_m x
    rw [← hlhs, hcocyc, Finsupp.coe_sub, Pi.sub_apply]
  classical
  let wPart : (freePosetMod J W).obj (Opposite.op (C lam hlam)) :=
    z_m.support.sum fun x =>
      if hL : C lam hlam ≤ W x.1 then
        Finsupp.single ⟨x.1, hL⟩ (z_0lam ⟨x.1, le_trans h0m x.2⟩)
      else 0
  let yPart : {j : J // C (om1Val (xi m)) (om1Val_lt (xi m)) ≤ W j} →₀ ℤ :=
    z_m.support.sum fun x => Finsupp.single x (-z_0m ⟨x.1, le_trans h0m x.2⟩)
  have hdecomp : z_m = (freePosetMod J W).map (homOfLE hmL).op wPart + yPart := by
    have hmap : (freePosetMod J W).map (homOfLE hmL).op wPart =
        z_m.support.sum fun x => Finsupp.single x (z_0lam ⟨x.1, le_trans h0m x.2⟩) := by
      simp only [wPart, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hL : C lam hlam ≤ W x.1
      · rw [dif_pos hL, freePosetMod_map_single hmL]
      · rw [dif_neg hL, map_zero]
        have hnot : (⟨x.1, le_trans h0m x.2⟩ : {j : J // C 0 om1_pos ≤ W j}) ∉ z_0lam.support :=
          fun hs => hL (hm_S0 _ hs x.2)
        rw [Finsupp.notMem_support_iff.mp hnot, Finsupp.single_zero]
    rw [hmap]
    simp only [yPart, ← Finset.sum_add_distrib, ← Finsupp.single_add, ← sub_eq_add_neg]
    conv_lhs => rw [← Finsupp.sum_single z_m]
    exact Finset.sum_congr rfl fun x _ => by rw [hcoeff x]
  let psi : ({U : CntPoset Om1 // C (om1Val (xi m)) (om1Val_lt (xi m)) ≤ U} →₀ ℤ) →+ ℤ :=
    (Finsupp.lift ℤ ℤ {U : CntPoset Om1 // C (om1Val (xi m)) (om1Val_lt (xi m)) ≤ U}
      (fun u => if C lam hlam ≤ u.1 then (1 : ℤ) else 0)).toAddMonoidHom
  have hlhs : psi (π.app (Opposite.op (C (om1Val (xi m)) (om1Val_lt (xi m)))) z_m).1 = -1 := by
    have h1 : π.app (Opposite.op (C (om1Val (xi m)) (om1Val_lt (xi m)))) z_m =
        s1 (om1Val_lt (xi m)) hlam hm_lt.le :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hret _) _
    rw [h1]; dsimp only [s1]; rw [map_sub]
    have h1' : psi (Finsupp.single ⟨C (om1Val (xi m)) (om1Val_lt (xi m)), le_rfl⟩ 1) = 0 :=
      (finsupp_lift_single_one (M :=
        ℤ) _ _).trans (if_neg (hC_not_le (om1Val_lt (xi m)) hlam hm_lt))
    have h2' : psi (Finsupp.single ⟨C lam hlam, hmL⟩ 1) = 1 :=
      (finsupp_lift_single_one (M := ℤ) _ _).trans (if_pos le_rfl)
    rw [h1', h2']; norm_num
  have hw0 : psi (π.app (Opposite.op (C (om1Val (xi m)) (om1Val_lt (xi m))))
      ((freePosetMod J W).map (homOfLE hmL).op wPart)).1 = 0 := by
    have hnat := ConcreteCategory.congr_hom (π.naturality (homOfLE hmL).op) wPart
    rw [show (π.app _ ((freePosetMod J W).map _ wPart)).1 =
      (barF0 Om1).map (homOfLE hmL).op (π.app (Opposite.op (C lam hlam)) wPart).1 from
      congrArg Subtype.val hnat]
    let v := π.app (Opposite.op (C lam hlam)) wPart
    let fm : ({U : CntPoset Om1 // C lam hlam ≤ U} →₀ ℤ) →+
        ({U : CntPoset Om1 // C (om1Val (xi m)) (om1Val_lt (xi m)) ≤ U} →₀ ℤ) :=
      (Finsupp.lmapDomain ℤ ℤ (fun u => ⟨u.1, le_trans hmL u.2⟩)).toAddMonoidHom
    have heq : ∀ q : {U : CntPoset Om1 // C lam hlam ≤ U} →₀ ℤ,
        psi (fm q) = barAugHom (C lam hlam) q := fun q => by
      induction q using Finsupp.induction_linear with
      | zero => rw [map_zero, map_zero, map_zero]
      | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]
      | single u c =>
        have hfm : fm (Finsupp.single u c) = Finsupp.single ⟨u.1, le_trans hmL u.2⟩ c :=
          Finsupp.mapDomain_single
        rw [hfm, barAugHom_single]
        exact (finsupp_lift_single (M := ℤ)
          (fun w : {U : CntPoset Om1 // C (om1Val (xi m)) (om1Val_lt (xi m)) ≤ U} =>
            if C lam hlam ≤ w.1 then (1 : ℤ) else 0) ⟨u.1, le_trans hmL u.2⟩ c).trans
          (by rw [if_pos u.2, smul_eq_mul, mul_one])
    exact (heq v.1).trans v.2
  have hy0 : psi (π.app (Opposite.op (C (om1Val (xi m)) (om1Val_lt (xi m)))) yPart).1 = 0 := by
    let πm := (π.app (Opposite.op (C (om1Val (xi m)) (om1Val_lt (xi m))))).hom
    change psi (πm yPart).1 = 0
    have hval : (πm yPart).1 =
        z_m.support.sum fun x =>
          (-z_0m ⟨x.1, le_trans h0m x.2⟩) • (πm (Finsupp.single x 1)).1 := by
      change (πm (z_m.support.sum _)).1 = _
      let vH : (barK Om1).obj (Opposite.op (C (om1Val (xi m)) (om1Val_lt (xi m)))) →+
          ({U : CntPoset Om1 // C (om1Val (xi m)) (om1Val_lt (xi m)) ≤ U} →₀ ℤ) :=
        { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
      change vH (πm (z_m.support.sum _)) = _
      rw [map_sum, map_sum vH]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [show Finsupp.single x (-z_0m ⟨x.1, le_trans h0m x.2⟩) = (-z_0m ⟨x.1,
        le_trans h0m x.2⟩) • Finsupp.single x (1 : ℤ) by simp,
        map_zsmul]
      rfl
    rw [hval]
    refine (map_sum psi _ z_m.support).trans (Finset.sum_eq_zero fun x _ => ?_)
    let x0 : {j : J // C 0 om1_pos ≤ W j} := ⟨x.1, le_trans h0m x.2⟩
    by_cases hs : x0 ∈ z_0m.support
    · refine (psi.map_zsmul _ _).trans ?_
      rw [hπ_single _ x.1 x.2]
      have hsub : spanJ x.1 ⊆ (C (om1Val (xi (m + 1))) (om1Val_lt (xi (m + 1)))).1 :=
          hphi_sub (xi m) x0 hs
      have hzero : psi ((barF0 Om1).map (homOfLE x.2).op (uJ x.1)) = 0 := by
        let fm : ({U : CntPoset Om1 // W x.1 ≤ U} →₀ ℤ) →+
            ({U : CntPoset Om1 // C (om1Val (xi m)) (om1Val_lt (xi m)) ≤ U} →₀ ℤ) :=
          (Finsupp.lmapDomain ℤ ℤ (fun u => ⟨u.1, le_trans x.2 u.2⟩)).toAddMonoidHom
        change psi (fm (uJ x.1)) = 0
        rw [← Finsupp.sum_single (uJ x.1), Finsupp.sum, map_sum fm, map_sum psi]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hpU : p.1.1 ⊆ (C (om1Val (xi (m + 1))) (om1Val_lt (xi (m + 1)))).1 := fun w hw =>
          hsub (Or.inr (Set.mem_biUnion hp hw))
        have hnot : ¬ (C lam hlam ≤ p.1) := fun hle =>
          hC_not_le (om1Val_lt (xi (m + 1))) hlam (hxi_lt_lam (m + 1)) (le_trans hle hpU)
        have hfm : fm (Finsupp.single p ((uJ x.1) p)) = Finsupp.single ⟨p.1,
            le_trans x.2 p.2⟩ ((uJ x.1) p) := Finsupp.mapDomain_single
        rw [hfm]; exact (finsupp_lift_single (M := ℤ) _ _ _).trans (by simp [hnot])
      rw [hzero, smul_zero]
    · rw [Finsupp.notMem_support_iff.mp hs, neg_zero, zero_smul]; exact psi.map_zero
  have htot : psi (π.app (Opposite.op (C (om1Val (xi m)) (om1Val_lt (xi m)))) z_m).1 = 0 := by
    conv_lhs => rw [hdecomp]
    have hadd : (π.app (Opposite.op (C (om1Val (xi m)) (om1Val_lt (xi m)))) ((freePosetMod J W).map
        (homOfLE hmL).op wPart + yPart)).1 =
          (π.app _ ((freePosetMod J W).map (homOfLE hmL).op wPart)).1 + (π.app _ yPart).1 :=
            congrArg Subtype.val ((π.app _).hom.map_add _ _)
    exact (congrArg psi hadd).trans ((psi.map_add _ _).trans (by rw [hw0, hy0, add_zero]))
  omega

private lemma not_projDimLE_one_of_aleph1_le {G : Type} [Group G] (hG : aleph 1 ≤ #G) :
    ¬ HasProjectiveDimensionLE (trivialOrbitMod G (inducedFamily cntClass G)) 1 := by
  intro h1
  obtain ⟨emb⟩ := (Cardinal.le_def _ _).mp (mk_Om1.symm ▸ hG : #Om1 ≤ #G)
  exact barK_Om1_not_projective (barK_projective_of_projDimLE_one
    (pullback_projDimLE emb 1 (trivialOrbitMod G (inducedFamily cntClass G)) h1))

/-! ### Section 7: Mitchell `n = 2` lower bound for `aleph_2` -/

private lemma barL_Om2_not_projective : ¬ Projective (barL Om2) := by
  intro hproj
  obtain ⟨J, W, ι, π, hret⟩ := projective_retract_of_freePosetMod (barL Om2)
  let uJ : ∀ j : J, {q : barF1Idx Om2 // W j ≤ q.1.1} →₀ ℤ := fun j =>
    (π.app (Opposite.op (W j)) (Finsupp.single ⟨j, le_rfl⟩ 1)).1
  have hπ_single : ∀ (A : CntPoset Om2) (j : J) (hA : A ≤ W j),
      (π.app (Opposite.op A) (Finsupp.single ⟨j, hA⟩ 1)).1 =
        (barF1 Om2).map (homOfLE hA).op (uJ j) := fun A j hA => by
    have hnat : π.app (Opposite.op A)
        ((freePosetMod J W).map (homOfLE hA).op
          (Finsupp.single (⟨j, le_rfl⟩ : {a : J // W j ≤ W a}) (1 : ℤ))) =
        (barL Om2).map (homOfLE hA).op
          (π.app (Opposite.op (W j)) (Finsupp.single ⟨j, le_rfl⟩ 1)) :=
      ConcreteCategory.congr_hom (π.naturality (homOfLE hA).op)
        (Finsupp.single (⟨j, le_rfl⟩ : {a : J // W j ≤ W a}) (1 : ℤ))
    rw [freePosetMod_map_single hA j le_rfl 1] at hnat
    exact congrArg Subtype.val hnat
  let spanJ : J → Set Om2 := fun j =>
    (W j).1 ∪ ⋃ p ∈ (uJ j).support, (p.1.1.1.1 ∪ p.1.1.2.1)
  have hspan_cnt : ∀ j : J, (spanJ j).Countable := fun j =>
    (W j).2.union ((uJ j).support.countable_toSet.biUnion fun p _ =>
      p.1.1.1.2.union p.1.1.2.2)
  let e1 : ∀ {A U V : CntPoset Om2}, A ≤ U → U ≤ V →
      ({q : barF1Idx Om2 // A ≤ q.1.1} →₀ ℤ) := fun {_ U V} hAU hUV =>
    Finsupp.single ⟨⟨(U, V), hUV⟩, hAU⟩ 1
  let tri : ∀ {U V Z : CntPoset Om2}, U ≤ V → V ≤ Z →
      (barL Om2).obj (Opposite.op U) := fun {U V Z} hUV hVZ =>
    ⟨e1 le_rfl hUV + e1 hUV hVZ - e1 le_rfl (le_trans hUV hVZ), by
      change barD1Hom U _ = 0
      rw [map_sub, map_add, barD1Hom_single, barD1Hom_single, barD1Hom_single]
      abel⟩
  have haleph0_lt_Om2 : aleph0 < #Om2 := mk_Om2.symm ▸ lt_trans aleph0_lt_aleph1 aleph1_lt_aleph2
  let freshElem : CntPoset Om2 → Om2 := fun U =>
    (not_countable_of_lt_mk U.2 haleph0_lt_Om2).choose
  have hfresh : ∀ U : CntPoset Om2, freshElem U ∉ U.1 := fun U =>
    (not_countable_of_lt_mk U.2 haleph0_lt_Om2).choose_spec
  classical
  let stepSet : ∀ (a : Ordinal.{0}) (ha : a < om1)
      (prev : ∀ b : Ordinal.{0}, b < a → CntPoset Om2), CntPoset Om2 := fun a ha prev =>
    if a = 0 then ⟨∅, Set.countable_empty⟩
    else if Order.IsSuccLimit a then
      have : Countable {x : Om1 // om1Val x < a} := countable_om1_lt a ha
      ⟨⋃ x : {x : Om1 // om1Val x < a}, (prev (om1Val x.1) x.2).1,
        Set.countable_iUnion fun x => (prev (om1Val x.1) x.2).2⟩
    else
      have : Countable {x : Om1 // om1Val x < a} := countable_om1_lt a ha
      let pre : Set Om2 := ⋃ x : {x : Om1 // om1Val x < a}, (prev (om1Val x.1) x.2).1
      have hpre : pre.Countable := Set.countable_iUnion fun x => (prev (om1Val x.1) x.2).2
      let I_a := {x : Om1 // om1Val x < a}
      let triU : Set Om2 :=
        ⋃ p : {q : I_a × I_a × I_a //
            prev (om1Val q.1.1) q.1.2 ≤ prev (om1Val q.2.1.1) q.2.1.2 ∧
              prev (om1Val q.2.1.1) q.2.1.2 ≤ prev (om1Val q.2.2.1) q.2.2.2},
          ⋃ j ∈ (ι.app (Opposite.op (prev (om1Val p.1.1.1) p.1.1.2))
            (tri p.2.1 p.2.2)).support, spanJ j.1
      have htriU : triU.Countable :=
        Set.countable_iUnion fun p =>
          (ι.app _ (tri p.2.1 p.2.2)).support.countable_toSet.biUnion fun j _ => hspan_cnt j.1
      ⟨(pre ∪ {freshElem ⟨pre, hpre⟩}) ∪ triU,
        (hpre.union (Set.countable_singleton _)).union htriU⟩
  let Cfn : (a : Ordinal.{0}) → a < om1 → CntPoset Om2 :=
    WellFounded.fix (C := fun a => a < om1 → CntPoset Om2)
      (wellFounded_lt : WellFounded ((· < ·) : Ordinal.{0} → Ordinal.{0} → Prop))
      (fun a ih ha => stepSet a ha (fun b hb => ih b hb (lt_trans hb ha)))
  let C : ∀ a : Ordinal.{0}, a < om1 → CntPoset Om2 := Cfn
  have hC_eq : ∀ (a : Ordinal.{0}) (ha : a < om1),
      C a ha = stepSet a ha (fun b hb => C b (lt_trans hb ha)) := fun a ha =>
    congrFun (WellFounded.fix_eq (C := fun a => a < om1 → CntPoset Om2)
      (wellFounded_lt : WellFounded ((· < ·) : Ordinal.{0} → Ordinal.{0} → Prop))
      (fun a ih ha => stepSet a ha (fun b hb => ih b hb (lt_trans hb ha))) a) ha
  have hC_lt_sub : ∀ {b a : Ordinal.{0}} (hb : b < om1) (ha : a < om1),
      b < a → C b hb ≤ C a ha := fun {b a} hb ha hba => by
    have ha0 : a ≠ 0 := (lt_of_le_of_lt zero_le hba).ne'
    rw [hC_eq a ha]
    by_cases hlim : Order.IsSuccLimit a
    · simp only [stepSet, if_neg ha0, if_pos hlim]
      intro w hx; refine Set.mem_iUnion.mpr ⟨⟨om1Mk b hb, by rwa [om1Val_mk]⟩,
        ?_⟩; simpa only [om1Val_mk] using hx
    · simp only [stepSet, if_neg ha0, if_neg hlim]
      intro w hx; refine Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨⟨om1Mk b hb, by rwa [om1Val_mk]⟩,
        ?_⟩)); simpa only [om1Val_mk] using hx
  have hC_mono : ∀ {b a : Ordinal.{0}} (hb : b < om1) (ha : a < om1),
      b ≤ a → C b hb ≤ C a ha := fun hb ha hba =>
    (eq_or_lt_of_le hba).elim (fun h => by subst h; exact le_rfl) (hC_lt_sub hb ha)
  have hC_strict : ∀ {b a : Ordinal.{0}} (hb : b < om1) (ha : a < om1),
      b < a → ¬ (C a ha ≤ C b hb) := fun {b a} hb ha hba hle => by
    let sb := Order.succ b
    have hsb : sb < om1 := succ_lt_om1 hb
    have hsb0 : sb ≠ 0 := (lt_of_le_of_lt zero_le (Order.lt_succ b)).ne'
    have hsb_nlim : ¬ Order.IsSuccLimit sb := Order.not_isSuccLimit_succ b
    have hpre_eq : (⋃ x : {x : Om1 // om1Val x < sb},
        (C (om1Val x.1) (lt_trans x.2 hsb)).1) = (C b hb).1 := by
      ext w
      simp only [Set.mem_iUnion]
      refine ⟨fun ⟨x, hx⟩ => hC_mono (lt_trans x.2 hsb) hb (Order.lt_succ_iff.mp x.2) hx,
        fun hw => ⟨⟨om1Mk b hb, by rw [om1Val_mk]; exact Order.lt_succ b⟩, ?_⟩⟩
      simpa only [om1Val_mk] using hw
    have hmem_sb : ∃ w ∈ (C sb hsb).1, w ∉ (C b hb).1 := by
      rw [hC_eq sb hsb]
      simp only [stepSet, if_neg hsb0, if_neg hsb_nlim]
      have : Countable {x : Om1 // om1Val x < sb} := countable_om1_lt sb hsb
      let pre : Set Om2 := ⋃ x : {x : Om1 // om1Val x < sb}, (C (om1Val x.1) (lt_trans x.2 hsb)).1
      have hpre : pre.Countable :=
          Set.countable_iUnion fun x => (C (om1Val x.1) (lt_trans x.2 hsb)).2
      refine ⟨freshElem ⟨pre, hpre⟩, Or.inl (Or.inr rfl), ?_⟩
      rw [← hpre_eq]
      exact hfresh ⟨pre, hpre⟩
    obtain ⟨w, hwsb, hwnb⟩ := hmem_sb
    exact hwnb (hle (hC_mono hsb ha (Order.succ_le_of_lt hba) hwsb))
  have hC_lim : ∀ {l : Ordinal.{0}} (hl : l < om1), Order.IsSuccLimit l →
      ∀ w ∈ (C l hl).1, ∃ (b : Ordinal.{0}) (hb : b < l), w ∈ (C b (lt_trans hb hl)).1 :=
    fun {l} hl hlim w hw => by
      have hl0 : l ≠ 0 := fun h => hlim.1 (fun _ _ => h ▸ zero_le)
      have hw' : w ∈ (stepSet l hl (fun b hb => C b (lt_trans hb hl))).1 := hC_eq l hl ▸ hw
      dsimp only [stepSet] at hw'
      rw [if_neg hl0, if_pos hlim] at hw'
      obtain ⟨⟨x, hx⟩, hwb⟩ := Set.mem_iUnion.mp hw'
      exact ⟨om1Val x, hx, hwb⟩
  let B : Set Om2 := ⋃ x : Om1, (C (om1Val x) (om1Val_lt x)).1
  have hC_sub_B : ∀ {a : Ordinal.{0}} (ha : a < om1), (C a ha).1 ⊆ B :=
    fun {a} ha _ hw => Set.mem_iUnion.mpr ⟨om1Mk a ha, by simpa only [om1Val_mk] using hw⟩
  have hC_tri : ∀ {b1 b2 g : Ordinal.{0}} (hb1 : b1 < om1) (hb2 : b2 < om1) (hg : g < om1)
      (h12 : b1 ≤ b2) (h23 : b2 ≤ g) (j : {j : J // C b1 hb1 ≤ W j}),
      j ∈ (ι.app (Opposite.op (C b1 hb1))
        (tri (hC_mono hb1 hb2 h12) (hC_mono hb2 hg h23))).support →
      spanJ j.1 ⊆ B := fun {b1 b2 g} hb1 hb2 hg h12 h23 j hj => by
    let sg := Order.succ g
    have hsg : sg < om1 := succ_lt_om1 hg
    have hsg0 : sg ≠ 0 := (lt_of_le_of_lt zero_le (Order.lt_succ g)).ne'
    suffices hsub : spanJ j.1 ⊆ (C sg hsg).1 from Set.Subset.trans hsub (hC_sub_B hsg)
    intro w hw
    rw [hC_eq sg hsg]
    dsimp only [stepSet]
    rw [if_neg hsg0, if_neg (Order.not_isSuccLimit_succ g)]
    right
    let x1 : {x : Om1 // om1Val x < sg} :=
      ⟨om1Mk b1 hb1, by rw [om1Val_mk]; exact lt_of_le_of_lt (le_trans h12 h23) (Order.lt_succ g)⟩
    let x2 : {x : Om1 // om1Val x < sg} :=
      ⟨om1Mk b2 hb2, by rw [om1Val_mk]; exact lt_of_le_of_lt h23 (Order.lt_succ g)⟩
    let x3 : {x : Om1 // om1Val x < sg} :=
      ⟨om1Mk g hg, by rw [om1Val_mk]; exact Order.lt_succ g⟩
    have h12' : C (om1Val x1.1) (lt_trans x1.2 hsg) ≤ C (om1Val x2.1) (lt_trans x2.2 hsg) :=
      hC_mono _ _ (by simp only [x1, x2, om1Val_mk]; exact h12)
    have h23' : C (om1Val x2.1) (lt_trans x2.2 hsg) ≤ C (om1Val x3.1) (lt_trans x3.2 hsg) :=
      hC_mono _ _ (by simp only [x2, x3, om1Val_mk]; exact h23)
    have heq_supp : ∃ j' ∈ (ι.app (Opposite.op (C (om1Val x1.1) (lt_trans x1.2 hsg)))
        (tri h12' h23')).support, j'.1 = j.1 := by
      have e1v : om1Val x1.1 = b1 := om1Val_mk b1 hb1
      have e2v : om1Val x2.1 = b2 := om1Val_mk b2 hb2
      have e3v : om1Val x3.1 = g := om1Val_mk g hg
      have aux : ∀ (a1 a2 a3 : Ordinal.{0}) (ha1 : a1 < om1) (ha2 : a2 < om1) (ha3 : a3 < om1)
          (k12 : C a1 ha1 ≤ C a2 ha2) (k23 : C a2 ha2 ≤ C a3 ha3),
          a1 = b1 → a2 = b2 → a3 = g →
          ∃ j' ∈ (ι.app (Opposite.op (C a1 ha1)) (tri k12 k23)).support, j'.1 = j.1 := by
        rintro _ _ _ _ _ _ _ _ rfl rfl rfl
        exact ⟨j, hj, rfl⟩
      exact aux _ _ _ _ _ _ h12' h23' e1v e2v e3v
    obtain ⟨j', hj', hjj⟩ := heq_supp
    exact Set.mem_iUnion.mpr ⟨⟨(x1, x2, x3), h12', h23'⟩, Set.mem_biUnion hj' (hjj.symm ▸ hw)⟩
  have hz_exists : ∃ z : Om2, z ∉ B := by
    have hB_le : #B ≤ aleph 1 := by
      let f : B → Σ x : Om1, (C (om1Val x) (om1Val_lt x)).1 := fun b =>
        ⟨(Set.mem_iUnion.mp b.2).choose, ⟨b.1, (Set.mem_iUnion.mp b.2).choose_spec⟩⟩
      have hinj : Function.Injective f := fun b1 b2 h => by
        have haux : ∀ {x y : Om1} (p : (C (om1Val x) (om1Val_lt x)).1) (q : (C (om1Val y)
            (om1Val_lt y)).1),
            (⟨x, p⟩ : Σ z : Om1, (C (om1Val z) (om1Val_lt z)).1) = ⟨y, q⟩ → p.1 = q.1 := by
          rintro x _ p q heq
          cases heq
          rfl
        exact Subtype.ext (haux _ _ h)
      have hinf : aleph0 ≤ aleph.{0} 1 := aleph0_lt_aleph1.le
      calc #B ≤ #(Σ x : Om1, (C (om1Val x) (om1Val_lt x)).1) := mk_le_of_injective hinj
        _ = Cardinal.sum (fun x : Om1 => #((C (om1Val x) (om1Val_lt x)).1)) := mk_sigma _
        _ ≤ Cardinal.sum (fun _ : Om1 => aleph0.{0}) :=
            sum_le_sum _ _ fun x => mk_le_aleph0_iff.mpr (C (om1Val x) (om1Val_lt x)).2.to_subtype
        _ = #Om1 * aleph0 := sum_const' _ _
        _ = aleph 1 * aleph0 := by rw [mk_Om1]
        _ = aleph 1 := mul_eq_left hinf hinf aleph0_pos.ne'
    by_contra hall
    push Not at hall
    have huniv : B = Set.univ := Set.eq_univ_of_forall hall
    have h2 : aleph 2 ≤ aleph 1 := by
      calc aleph 2 = #Om2 := mk_Om2.symm
        _ = #B := by rw [huniv, mk_univ]
        _ ≤ aleph 1 := hB_le
    exact not_le_of_gt aleph1_lt_aleph2 h2
  obtain ⟨zStar, hzStar⟩ := hz_exists
  have hz_not_C : ∀ {a : Ordinal.{0}} (ha : a < om1), zStar ∉ (C a ha).1 :=
    fun ha h => hzStar (hC_sub_B ha h)
  let D : ∀ a : Ordinal.{0}, a < om1 → CntPoset Om2 := fun a ha =>
    ⟨(C a ha).1 ∪ {zStar}, (C a ha).2.union (Set.countable_singleton zStar)⟩
  have hCD : ∀ {a : Ordinal.{0}} (ha : a < om1), C a ha ≤ D a ha := fun _ _ hw => Or.inl hw
  have hD_mono : ∀ {b a : Ordinal.{0}} (hb : b < om1) (ha : a < om1),
      b ≤ a → D b hb ≤ D a ha := fun hb ha hba _ hw => hw.imp (fun h => hC_mono hb ha hba h) id
  let sq : ∀ {b a : Ordinal.{0}} (hb : b < om1) (ha : a < om1), b ≤ a →
      (barL Om2).obj (Opposite.op (C b hb)) := fun {b _} hb ha hba =>
    ⟨e1 le_rfl (hC_mono hb ha hba) + e1 (hC_mono hb ha hba) (hCD ha) -
      e1 le_rfl (hCD hb) - e1 (hCD hb) (hD_mono hb ha hba), by
      change barD1Hom (C b hb) _ = 0
      simp only [e1, map_sub, map_add, barD1Hom_single]
      abel⟩
  have hsq_cocyc : ∀ {g a : Ordinal.{0}} (hg : g < om1) (ha : a < om1) (hga : g ≤ a),
      (barL Om2).map (homOfLE (hC_mono om1_pos hg zero_le)).op (sq hg ha hga) =
        sq om1_pos ha zero_le - sq om1_pos hg zero_le -
        (barL Om2).map (homOfLE (hCD om1_pos)).op
          (tri (hD_mono om1_pos hg zero_le) (hD_mono hg ha hga)) +
        tri (hC_mono om1_pos hg zero_le) (hC_mono hg ha hga) := fun {g a} hg ha hga => by
    apply Subtype.ext
    let m1 : {q : barF1Idx Om2 // C g hg ≤ q.1.1} → {q : barF1Idx Om2 // C 0 om1_pos ≤ q.1.1} :=
      fun y => ⟨y.1, le_trans (hC_mono om1_pos hg zero_le) y.2⟩
    let m2 : {q : barF1Idx Om2 // D 0 om1_pos ≤ q.1.1} →
        {q : barF1Idx Om2 // C 0 om1_pos ≤ q.1.1} :=
      fun y => ⟨y.1, le_trans (hCD om1_pos) y.2⟩
    refine Finsupp.ext fun x => ?_
    let hs : ∀ (U V : CntPoset Om2) (h1 : U ≤ V) (h2 : C 0 om1_pos ≤ U),
        (Finsupp.single (⟨⟨(U, V), h1⟩, h2⟩ : {q : barF1Idx Om2 // C 0 om1_pos ≤ q.1.1})
          (1 : ℤ)) x =
        @ite ℤ (U = x.1.1.1 ∧ V = x.1.1.2) (Classical.propDecidable _) 1 0 :=
      fun U V h1 h2 => by
        rw [Finsupp.single_apply]; split_ifs with ha hb hb
        · rfl
        · exact (hb ⟨congrArg (fun z => z.1.1.1) ha, congrArg (fun z => z.1.1.2) ha⟩).elim
        · exact (ha (Subtype.ext (Subtype.ext (Prod.ext hb.1 hb.2)))).elim
        · rfl
    let ev : (barL Om2).obj (Opposite.op (C 0 om1_pos)) →+ ℤ :=
      { toFun := fun y =>
          let f : {q : barF1Idx Om2 // C 0 om1_pos ≤ q.1.1} →₀ ℤ := y.1
          f x
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hev_map : ∀ {A : CntPoset Om2} (hA : C 0 om1_pos ≤ A) (y : (barL Om2).obj (Opposite.op
        A)),
        ev ((barL Om2).map (homOfLE hA).op y) =
        (Finsupp.mapDomain (fun q : {q : barF1Idx Om2 // A ≤ q.1.1} =>
          (⟨q.1, le_trans hA q.2⟩ : {q : barF1Idx Om2 // C 0 om1_pos ≤ q.1.1})) y.1) x :=
      fun _ _ => rfl
    have hev_val : ∀ (f : {q : barF1Idx Om2 // C 0 om1_pos ≤ q.1.1} →₀ ℤ) hf,
        ev ⟨f, hf⟩ = f x := fun _ _ => rfl
    change ev ((barL Om2).map (homOfLE (hC_mono om1_pos hg zero_le)).op (sq hg ha hga)) =
      ev (sq om1_pos ha zero_le - sq om1_pos hg zero_le -
        (barL Om2).map (homOfLE (hCD om1_pos)).op
          (tri (hD_mono om1_pos hg zero_le) (hD_mono hg ha hga)) +
        tri (hC_mono om1_pos hg zero_le) (hC_mono hg ha hga))
    rw [map_add, map_sub, map_sub, hev_map, hev_map, hev_val, hev_val, hev_val]
    dsimp only [sq, tri, e1]
    simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
      Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, hs]
    ring
  have hstep : ∀ g : Om1, ∃ d : Om1, g < d ∧
      ∀ j ∈ (ι.app (Opposite.op (C 0 om1_pos))
        (sq om1_pos (om1Val_lt g) zero_le)).support,
        spanJ j.1 ∩ B ⊆ (C (om1Val d) (om1Val_lt d)).1 := fun g => by
    let S := (ι.app (Opposite.op (C 0 om1_pos))
      (sq om1_pos (om1Val_lt g) zero_le)).support
    let E : Set Om2 := (⋃ j ∈ S, spanJ j.1) ∩ B
    have : Countable E :=
      ((S.countable_toSet.biUnion fun j _ => hspan_cnt j.1).mono Set.inter_subset_left).to_subtype
    choose idx hidx_mem using fun w : E => Set.mem_iUnion.mp w.2.2
    let d := Order.succ (max (om1Val g) (iSup fun w : E => om1Val (idx w)))
    have hd : d < om1 := succ_lt_om1 (max_lt (om1Val_lt g) (iSup_lt_om1 _ fun w => om1Val_lt _))
    refine ⟨om1Mk d hd, ?_, fun j hj w hw => ?_⟩
    · change om1Val g < om1Val (om1Mk d hd); rw [om1Val_mk]
      exact Order.lt_succ_of_le (le_max_left _ _)
    · have hwE : w ∈ E := ⟨Set.mem_biUnion hj hw.1, hw.2⟩
      have hle : om1Val (idx ⟨w, hwE⟩) ≤ om1Val (om1Mk d hd) := by
        rw [om1Val_mk]
        exact le_trans (le_ciSup (f := fun x : E => om1Val (idx x)) Ordinal.bddAbove_of_small ⟨w,
          hwE⟩)
          (le_trans (le_max_right _ _) (Order.le_succ _))
      exact hC_mono (om1Val_lt _) (om1Val_lt _) hle (hidx_mem ⟨w, hwE⟩)
  choose phi hphi_lt hphi_sub using hstep
  let xi : ℕ → Om1 := fun k => Nat.rec (om1Mk 0 om1_pos) (fun _ cur => phi cur) k
  have hxi_strict : StrictMono (fun k : ℕ => (om1Val (xi k))) :=
    strictMono_nat_of_lt_succ fun k => hphi_lt (xi k)
  let lam : Ordinal.{0} := iSup (fun k : ℕ => (om1Val (xi k)))
  have hlam : lam < om1 := iSup_lt_om1 _ fun k => (om1Val_lt (xi k))
  have hxi_lt_lam : ∀ k : ℕ, (om1Val (xi k)) < lam := fun k =>
    lt_of_lt_of_le (hxi_strict (Nat.lt_succ_self k)) (le_ciSup (f :=
      fun n : ℕ => (om1Val (xi n))) Ordinal.bddAbove_of_small (k + 1))
  have hlam_lim : Order.IsSuccLimit lam := by
    refine ⟨fun hmin => not_lt_of_ge (hmin (zero_le : 0 ≤ lam)) (lt_of_le_of_lt zero_le (hxi_lt_lam
      0)),
      fun a hcov => ?_⟩
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hcov.lt
    exact hcov.2 hk (hxi_lt_lam k)
  have hC_lam_union : ∀ w ∈ (C lam hlam).1, ∃ k : ℕ,
      w ∈ (C (om1Val (xi k)) (om1Val_lt (xi k))).1 := fun w hw => by
    obtain ⟨b, hbl, hwb⟩ := hC_lim hlam hlam_lim w hw
    obtain ⟨k, hbk⟩ := Ordinal.lt_iSup_iff.mp hbl
    exact ⟨k, hC_mono (lt_trans hbl hlam) (om1Val_lt (xi k)) hbk.le hwb⟩
  let z_0lam : {j : J // C 0 om1_pos ≤ W j} →₀ ℤ :=
    ι.app (Opposite.op (C 0 om1_pos)) (sq om1_pos hlam zero_le)
  have hpick : ∀ j : {j : J // C 0 om1_pos ≤ W j},
      ∃ k : ℕ, C (om1Val (xi k)) (om1Val_lt (xi k)) ≤ W j.1 → C lam hlam ≤ W j.1 := fun j => by
    by_cases h : C lam hlam ≤ W j.1
    · exact ⟨0, fun _ => h⟩
    · obtain ⟨w, hwL, hwW⟩ := Set.not_subset.mp h
      obtain ⟨k, hwk⟩ := hC_lam_union w hwL
      exact ⟨k, fun hle => (hwW (hle hwk)).elim⟩
  choose kOf hkOf using hpick
  let m : ℕ := z_0lam.support.sup kOf
  have hm_S0 : ∀ j ∈ z_0lam.support,
      C (om1Val (xi m)) (om1Val_lt (xi m)) ≤ W j.1 → C lam hlam ≤ W j.1 :=
    fun j hj hle => hkOf j (le_trans (hC_mono (om1Val_lt (xi (kOf j))) (om1Val_lt (xi m))
      (hxi_strict.monotone (Finset.le_sup hj))) hle)
  have hm_lt : (om1Val (xi m)) < lam := hxi_lt_lam m
  let h0m : C 0 om1_pos ≤ C (om1Val (xi m)) (om1Val_lt (xi m)) :=
      hC_mono om1_pos (om1Val_lt (xi m)) zero_le
  let hmL : C (om1Val (xi m)) (om1Val_lt (xi m)) ≤ C lam hlam :=
      hC_mono (om1Val_lt (xi m)) hlam hm_lt.le
  let z_m : {j : J // C (om1Val (xi m)) (om1Val_lt (xi m)) ≤ W j} →₀ ℤ :=
    ι.app (Opposite.op (C (om1Val (xi m)) (om1Val_lt (xi m)))) (sq (om1Val_lt (xi m)) hlam
      hm_lt.le)
  let z_0m : {j : J // C 0 om1_pos ≤ W j} →₀ ℤ :=
    ι.app (Opposite.op (C 0 om1_pos)) (sq om1_pos (om1Val_lt (xi m)) zero_le)
  let z_D := ι.app (Opposite.op (D 0 om1_pos))
    (tri (hD_mono om1_pos (om1Val_lt (xi m)) zero_le) (hD_mono (om1Val_lt (xi m)) hlam hm_lt.le))
  let z_D0 := (freePosetMod J W).map (homOfLE (hCD om1_pos)).op z_D
  let z_T := ι.app (Opposite.op (C 0 om1_pos)) (tri h0m hmL)
  have hcocyc : (freePosetMod J W).map (homOfLE h0m).op z_m = z_0lam - z_0m - z_D0 + z_T := by
    have hnat1 := ConcreteCategory.congr_hom (ι.naturality (homOfLE h0m).op)
      (sq (om1Val_lt (xi m)) hlam hm_lt.le)
    have hnat2 : ι.app (Opposite.op (C 0 om1_pos)) ((barL Om2).map (homOfLE (hCD om1_pos)).op
      (tri (hD_mono om1_pos (om1Val_lt (xi m)) zero_le) (hD_mono (om1Val_lt (xi m)) hlam
        hm_lt.le))) =
      z_D0 := ConcreteCategory.congr_hom (ι.naturality (homOfLE (hCD om1_pos)).op) _
    change (freePosetMod J W).map (homOfLE h0m).op z_m = _
    have hnat1' : (ι.app (Opposite.op (C 0 om1_pos))).hom
        ((barL Om2).map (homOfLE h0m).op (sq (om1Val_lt (xi m)) hlam hm_lt.le)) =
        (freePosetMod J W).map (homOfLE h0m).op z_m := hnat1
    rw [← hnat1', hsq_cocyc (om1Val_lt (xi m)) hlam hm_lt.le, map_add, map_sub, map_sub]
    exact congrArg (fun u => z_0lam - z_0m - u + z_T) hnat2
  have hD_lift : ∀ x : {j : J // C (om1Val (xi m)) (om1Val_lt (xi m)) ≤ W j},
      z_D0 ⟨x.1, le_trans h0m x.2⟩ ≠ 0 → D (om1Val (xi m)) (om1Val_lt (xi m)) ≤ W x.1 :=
        fun x hne => by
    by_cases hD0 : D 0 om1_pos ≤ W x.1
    · rintro w (hw | rfl)
      · exact x.2 hw
      · exact hD0 (Or.inr rfl)
    · exfalso
      apply hne
      change ((freePosetMod J W).map (homOfLE (hCD om1_pos)).op z_D) ⟨x.1, le_trans h0m x.2⟩ = 0
      rw [← Finsupp.sum_single z_D, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [freePosetMod_map_single, Finsupp.single_apply, if_neg]
      exact fun heq => hD0 (congrArg Subtype.val heq ▸ y.2)
  have hcoeff : ∀ x : {j : J // C (om1Val (xi m)) (om1Val_lt (xi m)) ≤ W j},
      z_m x = z_0lam ⟨x.1, le_trans h0m x.2⟩ + (-z_0m ⟨x.1, le_trans h0m x.2⟩) +
        (-z_D0 ⟨x.1, le_trans h0m x.2⟩) + z_T ⟨x.1, le_trans h0m x.2⟩ := fun x => by
    have hinj : Function.Injective (fun y : {j : J // C (om1Val (xi m)) (om1Val_lt (xi m)) ≤ W j}
        =>
        (⟨y.1, le_trans h0m y.2⟩ : {j : J // C 0 om1_pos ≤ W j})) :=
      fun _ _ h => Subtype.ext (Subtype.mk.inj h)
    have hlhs : ((freePosetMod J W).map (homOfLE h0m).op z_m) ⟨x.1, le_trans h0m x.2⟩ = z_m x :=
      Finsupp.mapDomain_apply hinj z_m x
    rw [← hlhs, hcocyc]
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply]
    ring
  classical
  let w2 : (freePosetMod J W).obj (Opposite.op (C lam hlam)) :=
    z_m.support.sum fun x =>
      if hL : C lam hlam ≤ W x.1 then
        Finsupp.single ⟨x.1, hL⟩ (z_0lam ⟨x.1, le_trans h0m x.2⟩)
      else 0
  let y1 : {j : J // C (om1Val (xi m)) (om1Val_lt (xi m)) ≤ W j} →₀ ℤ :=
    z_m.support.sum fun x => Finsupp.single x (-z_0m ⟨x.1, le_trans h0m x.2⟩)
  let w1 : (freePosetMod J W).obj (Opposite.op (D (om1Val (xi m)) (om1Val_lt (xi m)))) :=
    z_m.support.sum fun x =>
      if hDm : D (om1Val (xi m)) (om1Val_lt (xi m)) ≤ W x.1 then
        Finsupp.single ⟨x.1, hDm⟩ (-z_D0 ⟨x.1, le_trans h0m x.2⟩)
      else 0
  let y2 : {j : J // C (om1Val (xi m)) (om1Val_lt (xi m)) ≤ W j} →₀ ℤ :=
    z_m.support.sum fun x => Finsupp.single x (z_T ⟨x.1, le_trans h0m x.2⟩)
  have hdecomp : z_m =
      (freePosetMod J W).map (homOfLE hmL).op w2 + y1 +
      (freePosetMod J W).map (homOfLE (hCD (om1Val_lt (xi m)))).op w1 + y2 := by
    have hw2 : (freePosetMod J W).map (homOfLE hmL).op w2 =
        z_m.support.sum fun x => Finsupp.single x (z_0lam ⟨x.1, le_trans h0m x.2⟩) := by
      simp only [w2, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hL : C lam hlam ≤ W x.1
      · rw [dif_pos hL, freePosetMod_map_single hmL]
      · rw [dif_neg hL, map_zero]
        have hnot : (⟨x.1, le_trans h0m x.2⟩ : {j : J // C 0 om1_pos ≤ W j}) ∉ z_0lam.support :=
          fun hs => hL (hm_S0 _ hs x.2)
        rw [Finsupp.notMem_support_iff.mp hnot, Finsupp.single_zero]
    have hw1 : (freePosetMod J W).map (homOfLE (hCD (om1Val_lt (xi m)))).op w1 =
        z_m.support.sum fun x => Finsupp.single x (-z_D0 ⟨x.1, le_trans h0m x.2⟩) := by
      simp only [w1, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hDm : D (om1Val (xi m)) (om1Val_lt (xi m)) ≤ W x.1
      · rw [dif_pos hDm, freePosetMod_map_single (hCD (om1Val_lt (xi m)))]
      · rw [dif_neg hDm, map_zero]
        have hz0 : z_D0 ⟨x.1, le_trans h0m x.2⟩ = 0 := by
          by_contra hne; exact hDm (hD_lift x hne)
        rw [hz0, neg_zero, Finsupp.single_zero]
    rw [hw2, hw1]
    simp only [y1, y2, ← Finset.sum_add_distrib, ← Finsupp.single_add]
    conv_lhs => rw [← Finsupp.sum_single z_m]
    exact Finset.sum_congr rfl fun x _ => by rw [hcoeff x]
  let psi : ({p : barF1Idx Om2 // C (om1Val (xi m)) (om1Val_lt (xi m)) ≤ p.1.1} →₀ ℤ) →+ ℤ :=
    (Finsupp.lift ℤ ℤ {p : barF1Idx Om2 // C (om1Val (xi m)) (om1Val_lt (xi m)) ≤ p.1.1}
      (fun p => if C lam hlam ≤ p.1.1.1 ∧ zStar ∉ p.1.1.1.1 ∧ zStar ∈ p.1.1.2.1
        then (1 : ℤ) else 0)).toAddMonoidHom
  have hpsi_single : ∀ (p : barF1Idx Om2) (hp : C (om1Val (xi m)) (om1Val_lt (xi m)) ≤ p.1.1) (c :
      ℤ),
      psi (Finsupp.single ⟨p, hp⟩ c) =
        if C lam hlam ≤ p.1.1 ∧ zStar ∉ p.1.1.1 ∧ zStar ∈ p.1.2.1 then c else 0 :=
    fun _ _ _ => by simp [psi]
  have hlhs : psi (π.app (Opposite.op (C (om1Val (xi m)) (om1Val_lt (xi m)))) z_m).1 = 1 := by
    have h1 : π.app (Opposite.op (C (om1Val (xi m)) (om1Val_lt (xi m)))) z_m =
        sq (om1Val_lt (xi m)) hlam hm_lt.le :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hret _) _
    rw [h1]
    simp only [sq, e1, map_sub, map_add, hpsi_single]
    have h1' : zStar ∉ (C lam hlam).1 := hz_not_C hlam
    have h2' : zStar ∈ (D lam hlam).1 := Or.inr rfl
    have h3' : ¬ (C lam hlam ≤ C (om1Val (xi m)) (om1Val_lt (xi m))) :=
        hC_strict (om1Val_lt (xi m)) hlam hm_lt
    have h4' : zStar ∈ (D (om1Val (xi m)) (om1Val_lt (xi m))).1 := Or.inr rfl
    simp [h1', h2', h3', h4']
  have hw2_0 : psi (π.app (Opposite.op (C (om1Val (xi m)) (om1Val_lt (xi m))))
      ((freePosetMod J W).map (homOfLE hmL).op w2)).1 = 0 := by
    have hnat := ConcreteCategory.congr_hom (π.naturality (homOfLE hmL).op) w2
    rw [show (π.app _ ((freePosetMod J W).map _ w2)).1 =
      (barF1 Om2).map (homOfLE hmL).op (π.app (Opposite.op (C lam hlam)) w2).1 from
      congrArg Subtype.val hnat]
    let v := π.app (Opposite.op (C lam hlam)) w2
    let chi : ({U : CntPoset Om2 // C lam hlam ≤ U} →₀ ℤ) →+ ℤ :=
      (Finsupp.lift ℤ ℤ {U : CntPoset Om2 // C lam hlam ≤ U}
        (fun u => if zStar ∈ u.1.1 then (0 : ℤ) else 1)).toAddMonoidHom
    let fm : ({p : barF1Idx Om2 // C lam hlam ≤ p.1.1} →₀ ℤ) →+
        ({p : barF1Idx Om2 // C (om1Val (xi m)) (om1Val_lt (xi m)) ≤ p.1.1} →₀ ℤ) :=
      (Finsupp.lmapDomain ℤ ℤ (fun p => ⟨p.1, le_trans hmL p.2⟩)).toAddMonoidHom
    have hchi_s : ∀ (u : {U : CntPoset Om2 // C lam hlam ≤ U}) (c : ℤ),
        chi (Finsupp.single u c) = c * (if zStar ∈ u.1.1 then 0 else 1) := fun u c =>
      (finsupp_lift_single (M := ℤ) _ u c).trans (zsmul_eq_mul _ _)
    have heq : ∀ q : {p : barF1Idx Om2 // C lam hlam ≤ p.1.1} →₀ ℤ,
        psi (fm q) = chi (barD1Hom (C lam hlam) q) := fun q => by
      induction q using Finsupp.induction_linear with
      | zero => simp [map_zero]
      | add _ _ ha hb => rw [fm.map_add, psi.map_add, (barD1Hom _).map_add, chi.map_add, ha, hb]
      | single p c =>
        have hfm : fm (Finsupp.single p c) = Finsupp.single ⟨p.1, le_trans hmL p.2⟩ c :=
          Finsupp.mapDomain_single
        rw [hfm, hpsi_single p.1 (le_trans hmL p.2) c, barD1Hom_single (C lam hlam) p.1 p.2 c,
          map_sub, hchi_s, hchi_s]
        have hpL : C lam hlam ≤ p.1.1.1 := p.2
        by_cases hU : zStar ∈ p.1.1.1.1
        · have hV : zStar ∈ p.1.1.2.1 := p.1.2 hU
          simp [hpL, hU, hV]
        · by_cases hV : zStar ∈ p.1.1.2.1 <;> simp [hpL, hU, hV]
    exact (heq v.1).trans ((congrArg chi v.2).trans chi.map_zero)
  have hy1_0 : psi (π.app (Opposite.op (C (om1Val (xi m)) (om1Val_lt (xi m)))) y1).1 = 0 := by
    let πm := (π.app (Opposite.op (C (om1Val (xi m)) (om1Val_lt (xi m))))).hom
    change psi (πm y1).1 = 0
    have hval : (πm y1).1 =
        z_m.support.sum fun x =>
          (-z_0m ⟨x.1, le_trans h0m x.2⟩) • (πm (Finsupp.single x 1)).1 := by
      change (πm (z_m.support.sum _)).1 = _
      let vH : (barL Om2).obj (Opposite.op (C (om1Val (xi m)) (om1Val_lt (xi m)))) →+
          ({p : barF1Idx Om2 // C (om1Val (xi m)) (om1Val_lt (xi m)) ≤ p.1.1} →₀ ℤ) :=
        { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
      change vH (πm (z_m.support.sum _)) = _
      rw [map_sum, map_sum vH]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [show Finsupp.single x (-z_0m ⟨x.1, le_trans h0m x.2⟩) = (-z_0m ⟨x.1,
        le_trans h0m x.2⟩) • Finsupp.single x (1 : ℤ) by simp,
        map_zsmul]
      rfl
    rw [hval]
    refine (map_sum psi _ z_m.support).trans (Finset.sum_eq_zero fun x _ => ?_)
    let x0 : {j : J // C 0 om1_pos ≤ W j} := ⟨x.1, le_trans h0m x.2⟩
    by_cases hs : x0 ∈ z_0m.support
    · refine (psi.map_zsmul _ _).trans ?_
      rw [hπ_single _ x.1 x.2]
      have hsub : spanJ x.1 ∩ B ⊆ (C (om1Val (xi (m + 1))) (om1Val_lt (xi (m + 1)))).1 :=
          hphi_sub (xi m) x0 hs
      have hzero : psi ((barF1 Om2).map (homOfLE x.2).op (uJ x.1)) = 0 := by
        let fm : ({p : barF1Idx Om2 // W x.1 ≤ p.1.1} →₀ ℤ) →+
            ({p : barF1Idx Om2 // C (om1Val (xi m)) (om1Val_lt (xi m)) ≤ p.1.1} →₀ ℤ) :=
          (Finsupp.lmapDomain ℤ ℤ (fun u => ⟨u.1, le_trans x.2 u.2⟩)).toAddMonoidHom
        change psi (fm (uJ x.1)) = 0
        rw [← Finsupp.sum_single (uJ x.1), Finsupp.sum, map_sum fm, map_sum psi]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hfm : fm (Finsupp.single p ((uJ x.1) p)) = Finsupp.single ⟨p.1,
            le_trans x.2 p.2⟩ ((uJ x.1) p) := Finsupp.mapDomain_single
        rw [hfm, hpsi_single p.1 (le_trans x.2 p.2) ((uJ x.1) p)]
        have hnot : ¬ (C lam hlam ≤ p.1.1.1) := fun hle =>
          hC_strict (om1Val_lt (xi (m + 1))) hlam (hxi_lt_lam (m + 1)) fun w hw =>
            hsub ⟨Or.inr (Set.mem_biUnion hp (Or.inl (hle hw))), hC_sub_B hlam hw⟩
        simp [hnot]
      rw [hzero, smul_zero]
    · rw [Finsupp.notMem_support_iff.mp hs, neg_zero, zero_smul]; exact psi.map_zero
  have hw1_0 : psi (π.app (Opposite.op (C (om1Val (xi m)) (om1Val_lt (xi m))))
      ((freePosetMod J W).map (homOfLE (hCD (om1Val_lt (xi m)))).op w1)).1 = 0 := by
    have hnat := ConcreteCategory.congr_hom (π.naturality (homOfLE (hCD (om1Val_lt (xi m)))).op) w1
    rw [show (π.app _ ((freePosetMod J W).map _ w1)).1 =
      (barF1 Om2).map (homOfLE (hCD (om1Val_lt (xi m)))).op
        (π.app (Opposite.op (D (om1Val (xi m)) (om1Val_lt (xi m)))) w1).1 from congrArg Subtype.val
          hnat]
    let fm : ({p : barF1Idx Om2 // D (om1Val (xi m)) (om1Val_lt (xi m)) ≤ p.1.1} →₀ ℤ) →+
        ({p : barF1Idx Om2 // C (om1Val (xi m)) (om1Val_lt (xi m)) ≤ p.1.1} →₀ ℤ) :=
      (Finsupp.lmapDomain ℤ ℤ (fun p => ⟨p.1,
        le_trans (hCD (om1Val_lt (xi m))) p.2⟩)).toAddMonoidHom
    change psi (fm (π.app (Opposite.op (D (om1Val (xi m)) (om1Val_lt (xi m)))) w1).1) = 0
    generalize (π.app (Opposite.op (D (om1Val (xi m)) (om1Val_lt (xi m)))) w1).1 = q
    induction q using Finsupp.induction_linear with
    | zero => simp
    | add _ _ ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | single p c =>
      have hfm : fm (Finsupp.single p c) =
          Finsupp.single ⟨p.1, le_trans (hCD (om1Val_lt (xi m))) p.2⟩ c := Finsupp.mapDomain_single
      rw [hfm, hpsi_single p.1 (le_trans (hCD (om1Val_lt (xi m))) p.2) c]
      have hzU : zStar ∈ p.1.1.1.1 := p.2 (Or.inr rfl)
      simp [hzU]
  have hy2_0 : psi (π.app (Opposite.op (C (om1Val (xi m)) (om1Val_lt (xi m)))) y2).1 = 0 := by
    let πm := (π.app (Opposite.op (C (om1Val (xi m)) (om1Val_lt (xi m))))).hom
    change psi (πm y2).1 = 0
    have hval : (πm y2).1 =
        z_m.support.sum fun x =>
          (z_T ⟨x.1, le_trans h0m x.2⟩) • (πm (Finsupp.single x 1)).1 := by
      change (πm (z_m.support.sum _)).1 = _
      let vH : (barL Om2).obj (Opposite.op (C (om1Val (xi m)) (om1Val_lt (xi m)))) →+
          ({p : barF1Idx Om2 // C (om1Val (xi m)) (om1Val_lt (xi m)) ≤ p.1.1} →₀ ℤ) :=
        { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
      change vH (πm (z_m.support.sum _)) = _
      rw [map_sum, map_sum vH]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [show Finsupp.single x (z_T ⟨x.1, le_trans h0m x.2⟩) = (z_T ⟨x.1,
        le_trans h0m x.2⟩) • Finsupp.single x (1 : ℤ) by simp,
        map_zsmul]
      rfl
    rw [hval]
    refine (map_sum psi _ z_m.support).trans (Finset.sum_eq_zero fun x _ => ?_)
    let x0 : {j : J // C 0 om1_pos ≤ W j} := ⟨x.1, le_trans h0m x.2⟩
    by_cases hs : x0 ∈ z_T.support
    · refine (psi.map_zsmul _ _).trans ?_
      rw [hπ_single _ x.1 x.2]
      have hsub : spanJ x.1 ⊆ B :=
        hC_tri om1_pos (om1Val_lt (xi m)) hlam zero_le hm_lt.le x0 hs
      have hzero : psi ((barF1 Om2).map (homOfLE x.2).op (uJ x.1)) = 0 := by
        let fm : ({p : barF1Idx Om2 // W x.1 ≤ p.1.1} →₀ ℤ) →+
            ({p : barF1Idx Om2 // C (om1Val (xi m)) (om1Val_lt (xi m)) ≤ p.1.1} →₀ ℤ) :=
          (Finsupp.lmapDomain ℤ ℤ (fun u => ⟨u.1, le_trans x.2 u.2⟩)).toAddMonoidHom
        change psi (fm (uJ x.1)) = 0
        rw [← Finsupp.sum_single (uJ x.1), Finsupp.sum, map_sum fm, map_sum psi]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hfm : fm (Finsupp.single p ((uJ x.1) p)) = Finsupp.single ⟨p.1,
            le_trans x.2 p.2⟩ ((uJ x.1) p) := Finsupp.mapDomain_single
        rw [hfm, hpsi_single p.1 (le_trans x.2 p.2) ((uJ x.1) p)]
        have hzV : zStar ∉ p.1.1.2.1 := fun h =>
          hzStar (hsub (Or.inr (Set.mem_biUnion hp (Or.inr h))))
        simp [hzV]
      rw [hzero, smul_zero]
    · rw [Finsupp.notMem_support_iff.mp hs, zero_smul]; exact psi.map_zero
  have htot : psi (π.app (Opposite.op (C (om1Val (xi m)) (om1Val_lt (xi m)))) z_m).1 = 0 := by
    conv_lhs => rw [hdecomp]
    let vH : (barL Om2).obj (Opposite.op (C (om1Val (xi m)) (om1Val_lt (xi m)))) →+
        ({p : barF1Idx Om2 // C (om1Val (xi m)) (om1Val_lt (xi m)) ≤ p.1.1} →₀ ℤ) :=
      { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
    let πm := (π.app (Opposite.op (C (om1Val (xi m)) (om1Val_lt (xi m))))).hom
    let gH := psi.comp (vH.comp πm)
    have hsum4 : ∀ a b c d, gH (a + b + c + d) = gH a + gH b + gH c + gH d := fun a b c d => by
      rw [gH.map_add, gH.map_add, gH.map_add]
    refine (hsum4 _ _ _ _).trans ?_
    exact by rw [show gH _ = _ from hw2_0, show gH _ = _ from hy1_0, show gH _ = _ from hw1_0,
      show gH _ = _ from hy2_0]; rfl
  omega

private lemma cohomDim_ne_two_of_aleph2_le {G : Type} [Group G] (hG : aleph 2 ≤ #G) :
    cohomDim G (inducedFamily cntClass G) ≠ 2 := by
  intro heq
  have hnot2 : ¬ HasProjectiveDimensionLE (trivialOrbitMod G (inducedFamily cntClass G)) 2 := by
    intro h2
    obtain ⟨emb⟩ := (Cardinal.le_def _ _).mp (mk_Om2.symm ▸ hG : #Om2 ≤ #G)
    exact barL_Om2_not_projective (barL_projective_of_projDimLE_two
      (pullback_projDimLE emb 2 (trivialOrbitMod G (inducedFamily cntClass G)) h2))
  have hge3 : (3 : ℕ∞) ≤ cohomDim G (inducedFamily cntClass G) := by
    refine le_sInf ?_
    rintro _ ⟨n, rfl, hn⟩
    by_cases h3 : 3 ≤ n
    · exact Nat.cast_le.mpr h3
    · exact (hnot2 (projDimLE_mono (by omega) hn)).elim
  rw [heq] at hge3
  exact absurd hge3 (by norm_num)

/-! ### Section 8: Filtration, cofinal ladders, and `cd = 2` for `#G = aleph_1` -/

private structure Aleph1Filtration (G : Type) [Group G] where
  sub : Om1 → Subgroup G
  cnt : ∀ a : Om1, Countable (sub a)
  mono : ∀ {a b : Om1}, a ≤ b → sub a ≤ sub b
  cover : ∀ g : G, ∃ a : Om1, g ∈ sub a

private noncomputable def mkAleph1Filtration (G : Type) [Group G] (hG : #G = aleph 1) :
    Aleph1Filtration G :=
  let e : Om1 ≃ G := Classical.choice (Cardinal.eq.mp (mk_Om1.trans hG.symm))
  { sub := fun a => Subgroup.closure (e '' {b : Om1 | b < a})
    cnt := fun a => countable_subgroup_closure
      ((@Set.to_countable _ {b : Om1 | b < a} (countable_om1_lt (om1Val a) (om1Val_lt a))).image e)
    mono := fun hab => Subgroup.closure_mono (Set.image_mono fun _ hx => lt_of_lt_of_le hx hab)
    cover := fun g =>
      let b := e.symm g
      ⟨om1Mk (Order.succ (om1Val b)) (succ_lt_om1 (om1Val_lt b)),
        Subgroup.subset_closure ⟨b, show b < om1Mk (Order.succ (om1Val b))
          (succ_lt_om1 (om1Val_lt b)) by rw [om1_lt_iff, om1Val_mk]; exact Order.lt_succ _,
          e.apply_symm_apply g⟩⟩ }

private lemma Aleph1Filtration.countable_le {G : Type} [Group G] (fil : Aleph1Filtration G)
    (K : Subgroup G) (hK : Countable K) : ∃ a : Om1, K ≤ fil.sub a := by
  have : Countable K := hK
  choose idx hidx using fun k : K => fil.cover k.1
  let a : Om1 := om1Mk (iSup fun k : K => om1Val (idx k))
    (iSup_lt_om1 _ fun k => om1Val_lt (idx k))
  refine ⟨a, fun g hg => ?_⟩
  refine fil.mono ?_ (hidx ⟨g, hg⟩)
  change om1Val (idx ⟨g, hg⟩) ≤ om1Val a
  rw [om1Val_mk]
  exact le_ciSup (f := fun x : K => om1Val (idx x)) Ordinal.bddAbove_of_small ⟨g, hg⟩

private noncomputable def finsetMaxOm1 {α : Type} (s : Finset α) (init : Om1) (f : α → Om1) :
    Om1 :=
  if h : s.Nonempty then max init (s.sup' h f) else init

private lemma finset_le_fold_max {α : Type} (s : Finset α) (init : Om1) (f : α → Om1) :
    init ≤ finsetMaxOm1 s init f ∧ ∀ x ∈ s, f x ≤ finsetMaxOm1 s init f := by
  by_cases h : s.Nonempty
  · simp only [finsetMaxOm1, dif_pos h]
    exact ⟨le_max_left _ _, fun x hx => le_trans (Finset.le_sup' f hx) (le_max_right _ _)⟩
  · simp only [finsetMaxOm1, dif_neg h]
    exact ⟨le_rfl, fun x hx => (h ⟨x, hx⟩).elim⟩

private lemma finset_fold_max_lt {α : Type} (s : Finset α) (init b : Om1) (f : α → Om1)
    (hi : init < b) (hf : ∀ x ∈ s, f x < b) : finsetMaxOm1 s init f < b := by
  by_cases h : s.Nonempty
  · simp only [finsetMaxOm1, dif_pos h]
    exact max_lt hi ((Finset.sup'_lt_iff h).mpr hf)
  · simpa [finsetMaxOm1, dif_neg h] using hi

private noncomputable def om1Succ (d : Om1) : Om1 :=
  om1Mk (Order.succ (om1Val d)) (succ_lt_om1 (om1Val_lt d))

private lemma om1Val_succ (d : Om1) : om1Val (om1Succ d) = Order.succ (om1Val d) :=
  om1Val_mk _ _

private lemma lt_om1Succ (d : Om1) : d < om1Succ d := by
  rw [om1_lt_iff, om1Val_succ]; exact Order.lt_succ _

private lemma lt_om1Succ_iff {a d : Om1} : a < om1Succ d ↔ a ≤ d := by
  rw [om1_lt_iff, om1Val_succ, Order.lt_succ_iff, om1_le_iff]

private lemma om1Succ_le_iff {a d : Om1} : om1Succ d ≤ a ↔ d < a := by
  rw [om1_le_iff, om1Val_succ, Order.succ_le_iff, om1_lt_iff]

private lemma om1Succ_inj : Function.Injective om1Succ := fun a b h =>
  om1Val_inj (Order.succ_injective (by rw [← om1Val_succ, h, om1Val_succ]))

private lemma exists_cofinal_seq (l : Om1) (hlim : Order.IsSuccLimit (om1Val l)) :
    ∃ s : ℕ → Om1, StrictMono s ∧ (∀ n, s n < l) ∧ ∀ b : Om1, b < l → ∃ n, b ≤ s n := by
  let Il := {x : Om1 // x < l}
  have : Countable Il := countable_om1_lt (om1Val l) (om1Val_lt l)
  have : Nonempty Il := ⟨⟨om1Mk 0 om1_pos, by
    rw [om1_lt_iff, om1Val_mk]
    exact lt_of_le_of_ne zero_le (Ne.symm fun h => hlim.1 fun _ _ => h ▸ zero_le)⟩⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat Il
  have hsucc_lt : ∀ x : Il, om1Succ x.1 < l := fun x => by
    rw [om1_lt_iff, om1Val_succ]; exact hlim.succ_lt x.2
  let raw : ℕ → Il := fun n =>
    Nat.rec (enum 0)
      (fun k cur => ⟨max (om1Succ cur.1) (enum (k + 1)).1,
        max_lt (hsucc_lt cur) (enum (k + 1)).2⟩) n
  let seq : ℕ → Om1 := fun n => (raw n).1
  refine ⟨seq, strictMono_nat_of_lt_succ fun k =>
    lt_of_lt_of_le (lt_om1Succ (raw k).1) (le_max_left _ _),
    fun n => (raw n).2, fun b hb => ?_⟩
  obtain ⟨n, hn⟩ := henum ⟨b, hb⟩
  cases n with
  | zero => exact ⟨0, (congrArg Subtype.val hn).ge⟩
  | succ k =>
    refine ⟨k + 1, ?_⟩
    change b ≤ max (om1Succ (raw k).1) (enum (k + 1)).1
    rw [congrArg Subtype.val hn]
    exact le_max_right _ _

private abbrev LimOm1 : Type := {l : Om1 // Order.IsSuccLimit (om1Val l)}

private noncomputable def cfSeq (l : LimOm1) : ℕ → Om1 :=
  (exists_cofinal_seq l.1 l.2).choose

private lemma cfSeq_strictMono (l : LimOm1) : StrictMono (cfSeq l) :=
  (exists_cofinal_seq l.1 l.2).choose_spec.1

private lemma cfSeq_lt (l : LimOm1) (n : ℕ) : cfSeq l n < l.1 :=
  (exists_cofinal_seq l.1 l.2).choose_spec.2.1 n

private lemma cfSeq_cofinal (l : LimOm1) {b : Om1} (hb : b < l.1) : ∃ n : ℕ, b ≤ cfSeq l n :=
  (exists_cofinal_seq l.1 l.2).choose_spec.2.2 b hb

private lemma om1_trichotomy (b : Om1) :
    om1Val b = 0 ∨ (∃ d : Om1, b = om1Succ d) ∨ Order.IsSuccLimit (om1Val b) := by
  by_cases h0 : om1Val b = 0
  · exact Or.inl h0
  · by_cases hlim : Order.IsSuccLimit (om1Val b)
    · exact Or.inr (Or.inr hlim)
    · right; left
      rw [Order.isSuccLimit_iff] at hlim
      have hnm : ¬ IsMin (om1Val b) := fun hm => h0 (le_antisymm (hm zero_le) zero_le)
      have hnp : ¬ Order.IsSuccPrelimit (om1Val b) := fun hp => hlim ⟨hnm, hp⟩
      rw [Order.IsSuccPrelimit] at hnp
      push Not at hnp
      obtain ⟨d, hdb⟩ := hnp
      let dm := om1Mk d (lt_trans hdb.lt (om1Val_lt b))
      refine ⟨dm, om1Val_inj ?_⟩
      rw [om1Val_succ, om1Val_mk]
      exact (Order.succ_eq_of_covBy hdb).symm

private inductive BasicStep : Type
  | succ (d : Om1) : BasicStep
  | lim (l : LimOm1) (n : ℕ) : BasicStep

private noncomputable abbrev BasicStep.src : BasicStep → Om1
  | .succ d => d
  | .lim l n => cfSeq l n

private noncomputable abbrev BasicStep.dst : BasicStep → Om1
  | .succ d => om1Succ d
  | .lim l _ => l.1

private lemma BasicStep.src_lt_dst (e : BasicStep) : e.src < e.dst := by
  cases e with
  | succ d => exact lt_om1Succ d
  | lim l n => exact cfSeq_lt l n

private noncomputable def firstCfIdx (l : LimOm1) (a : Om1) (ha : a < l.1) : ℕ := by
  classical exact Nat.find (cfSeq_cofinal l ha)

private lemma firstCfIdx_spec (l : LimOm1) (a : Om1) (ha : a < l.1) :
    a ≤ cfSeq l (firstCfIdx l a ha) := by
  classical exact Nat.find_spec (cfSeq_cofinal l ha)

private noncomputable def gammaSteps (a : Om1) : Om1 → List BasicStep :=
  WellFoundedLT.fix (motive := fun _ => List BasicStep) fun b ih => by
    classical
    exact if hlt : a < b then
      if hlim : Order.IsSuccLimit (om1Val b) then
        let l : LimOm1 := ⟨b, hlim⟩
        let n := firstCfIdx l a hlt
        ih (cfSeq l n) (cfSeq_lt l n) ++ [BasicStep.lim l n]
      else
        have hpred : ∃ d : Om1, b = om1Succ d := by
          rcases om1_trichotomy b with h0 | hs | hl
          · exact (not_lt_of_ge (show om1Val b ≤ om1Val a from h0 ▸ zero_le) hlt).elim
          · exact hs
          · exact (hlim hl).elim
        let d := hpred.choose
        ih d (hpred.choose_spec.symm ▸ lt_om1Succ d) ++ [BasicStep.succ d]
    else []

private lemma gammaSteps_spec (a b : Om1) (hab : a ≤ b) :
    (∀ e ∈ gammaSteps a b, a ≤ e.src ∧ e.dst ≤ b) ∧
    List.IsChain (fun e₁ e₂ : BasicStep => e₁.dst = e₂.src) (gammaSteps a b) ∧
    (a = b → gammaSteps a b = []) ∧
    (a < b → ∃ he : gammaSteps a b ≠ [],
      ((gammaSteps a b).head he).src = a ∧ ((gammaSteps a b).getLast he).dst = b) := by
  revert hab
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro hab
    have hunf : gammaSteps a b = _ := WellFoundedLT.fix_eq _ b
    rcases eq_or_lt_of_le hab with rfl | hlt
    · have h0 : gammaSteps a a = [] := by rw [hunf]; simp
      simp [h0]
    · by_cases hlim : Order.IsSuccLimit (om1Val b)
      · let l : LimOm1 := ⟨b, hlim⟩
        let n := firstCfIdx l a hlt
        have hstep : gammaSteps a b = gammaSteps a (cfSeq l n) ++ [BasicStep.lim l n] := by
          rw [hunf, dif_pos hlt, dif_pos hlim]; rfl
        have han : a ≤ cfSeq l n := firstCfIdx_spec l a hlt
        have hnb : cfSeq l n < b := cfSeq_lt l n
        obtain ⟨hbnd, hch, heq0, hpos⟩ := ih (cfSeq l n) hnb han
        rw [hstep]
        refine ⟨?_, ?_, fun h => (hlt.ne h).elim, fun _ =>
          ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_,
            by simp [BasicStep.dst, l]⟩⟩
        · intro e he
          rcases List.mem_append.mp he with h1 | h2
          · exact ⟨(hbnd e h1).1, le_trans (hbnd e h1).2 hnb.le⟩
          · rw [List.mem_singleton.mp h2]; exact ⟨han, le_rfl⟩
        · rcases eq_or_lt_of_le han with heq | hlt'
          · rw [heq0 heq]; simp
          · obtain ⟨hne', _, hlast⟩ := hpos hlt'
            refine List.IsChain.append hch (List.isChain_singleton _) fun x hx y hy => ?_
            rw [List.getLast?_eq_some_getLast hne'] at hx
            have hx' : x = (gammaSteps a (cfSeq l n)).getLast hne' := (Option.some.inj hx).symm
            have hy' : y = BasicStep.lim l n := Option.some.inj hy.symm
            rw [hx', hy', hlast, BasicStep.src]
        · rcases eq_or_lt_of_le han with heq | hlt'
          · rw [heq0 heq]; simp [BasicStep.src, ← heq]
          · obtain ⟨hne', hhead, _⟩ := hpos hlt'
            rwa [List.head_append_of_ne_nil hne']
      · have hpred : ∃ d : Om1, b = om1Succ d := by
          rcases om1_trichotomy b with h0 | hs | hl
          · exact (not_lt_of_ge (show om1Val b ≤ om1Val a from h0 ▸ zero_le) hlt).elim
          · exact hs
          · exact (hlim hl).elim
        let d := hpred.choose
        have hd_eq : b = om1Succ d := hpred.choose_spec
        have hdb : d < b := hd_eq.symm ▸ lt_om1Succ d
        have had : a ≤ d := lt_om1Succ_iff.mp (hd_eq ▸ hlt)
        have hstep : gammaSteps a b = gammaSteps a d ++ [BasicStep.succ d] := by
          rw [hunf, dif_pos hlt, dif_neg hlim]; rfl
        have hdst_d : (BasicStep.succ d).dst = b := hd_eq.symm
        obtain ⟨hbnd, hch, heq0, hpos⟩ := ih d hdb had
        rw [hstep]
        refine ⟨?_, ?_, fun h => (hlt.ne h).elim, fun _ =>
          ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_,
            by simp [hdst_d]⟩⟩
        · intro e he
          rcases List.mem_append.mp he with h1 | h2
          · exact ⟨(hbnd e h1).1, le_trans (hbnd e h1).2 hdb.le⟩
          · rw [List.mem_singleton.mp h2]; exact ⟨had, hdst_d.le⟩
        · rcases eq_or_lt_of_le had with heq | hlt'
          · rw [heq0 heq]; simp
          · obtain ⟨hne', _, hlast⟩ := hpos hlt'
            refine List.IsChain.append hch (List.isChain_singleton _) fun x hx y hy => ?_
            rw [List.getLast?_eq_some_getLast hne'] at hx
            have hx' : x = (gammaSteps a d).getLast hne' := (Option.some.inj hx).symm
            have hy' : y = BasicStep.succ d := Option.some.inj hy.symm
            rw [hx', hy', hlast, BasicStep.src]
        · rcases eq_or_lt_of_le had with heq | hlt'
          · rw [heq0 heq]; simp [BasicStep.src, ← heq]
          · obtain ⟨hne', hhead, _⟩ := hpos hlt'
            rwa [List.head_append_of_ne_nil hne']

private lemma projDimLE_two_of_exact4 {G : Type} [Group G]
    {F : Set (Subgroup G)} (P0 P1 P2 : OrbitMod G F)
    [Projective P0] [Projective P1] [Projective P2]
    (aug : P0 ⟶ trivialOrbitMod G F) (d1 : P1 ⟶ P0) (d2 : P2 ⟶ P1)
    (hd1_aug : d1 ≫ aug = 0) (hd2_d1 : d2 ≫ d1 = 0)
    (haug_surj : ∀ K, Function.Surjective (aug.app K))
    (hex0 : ∀ K (z : P0.obj K), aug.app K z = 0 → ∃ y : P1.obj K, d1.app K y = z)
    (hd2_inj : ∀ K, Function.Injective (d2.app K))
    (hex1 : ∀ K (y : P1.obj K), d1.app K y = 0 → ∃ w : P2.obj K, d2.app K w = y) :
    HasProjectiveDimensionLE (trivialOrbitMod G F) 2 := by
  have : Epi aug := (epi_iff_surj_functor aug).mpr haug_surj
  let d1ToK : P1 ⟶ kerSubfunctor aug :=
    { app := fun K => AddCommGrpCat.ofHom
        { toFun := fun y => ⟨d1.app K y,
          ConcreteCategory.congr_hom (NatTrans.congr_app hd1_aug K) y⟩
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun a b => Subtype.ext (map_add _ a b) }
      naturality := fun {_ _} g => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun y =>
        Subtype.ext (ConcreteCategory.congr_hom (d1.naturality g) y)) }
  have hS1 : (ShortComplex.mk d2 d1ToK (by
      ext K : 2; exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun w =>
        Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app hd2_d1 K) w)))).ShortExact :=
    shortExact_functor_of_app d2 d1ToK _ hd2_inj
      (fun K ⟨z, hz⟩ => by obtain ⟨y, rfl⟩ := hex0 K z hz; exact ⟨y, rfl⟩)
      (fun K y hy => hex1 K y (congrArg Subtype.val hy))
  have hK : HasProjectiveDimensionLE (kerSubfunctor aug) 1 :=
    (shortExact_projDimLE_iff hS1 0).mpr (projDimLE_zero_of_projective P2)
  exact (shortExact_projDimLE_iff (kerSubfunctor_shortExact aug) 1).mpr hK

private def filOb {G : Type} [Group G] (fil : Aleph1Filtration G) (a : Om1) :
    OrbitCat G (inducedFamily cntClass G) :=
  ⟨fil.sub a, mem_cnt.mpr (fil.cnt a)⟩

private def filTr {G : Type} [Group G] (fil : Aleph1Filtration G) {a b : Om1} (h : a ≤ b) :
    filOb fil a ⟶ filOb fil b :=
  orbitHomOfLe (fil.mono h)

private lemma filTr_comp {G : Type} [Group G] (fil : Aleph1Filtration G) {a b c : Om1}
    (h1 : a ≤ b) (h2 : b ≤ c) :
    filTr fil h1 ≫ filTr fil h2 = filTr fil (le_trans h1 h2) :=
  Subtype.ext (funext fun x => by obtain ⟨_, rfl⟩ := QuotientGroup.mk_surjective x; rfl)

private lemma filTr_id {G : Type} [Group G] (fil : Aleph1Filtration G) (a : Om1) :
    filTr fil (le_refl a) = 𝟙 (filOb fil a) :=
  Subtype.ext (funext fun x => by obtain ⟨_, rfl⟩ := QuotientGroup.mk_surjective x; rfl)

private noncomputable def filChainSum {G : Type} [Group G] (fil : Aleph1Filtration G)
    (K : OrbitCat G (inducedFamily cntClass G)) (a b : Om1) (hab : a ≤ b)
    (φ : K ⟶ filOb fil a) : (Σ e : BasicStep, K ⟶ filOb fil e.src) →₀ ℤ :=
  ((gammaSteps a b).attach.map fun e =>
    Finsupp.single (⟨e.1, φ ≫ filTr fil ((gammaSteps_spec a b hab).1 e.1 e.2).1⟩ :
      Σ s : BasicStep, K ⟶ filOb fil s.src) (1 : ℤ)).sum

private lemma filChainSum_supp {G : Type} [Group G] (fil : Aleph1Filtration G)
    (K : OrbitCat G (inducedFamily cntClass G)) (a b : Om1) (hab : a ≤ b)
    (φ : K ⟶ filOb fil a) (u : Σ s : BasicStep, K ⟶ filOb fil s.src)
    (hu : u ∈ (filChainSum fil K a b hab φ).support) : u.1.dst ≤ b := by
  classical
  by_contra hgt
  have h0 : filChainSum fil K a b hab φ u = 0 := by
    have hls : ∀ L : List ((Σ s : BasicStep, K ⟶ filOb fil s.src) →₀ ℤ),
        L.sum u = (L.map fun f => f u).sum := fun L => by
      induction L with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    simp only [filChainSum, hls, List.map_map]
    apply List.sum_eq_zero
    intro z hz
    rw [List.mem_map] at hz
    rcases hz with ⟨e, _, rfl⟩
    dsimp only [Function.comp_apply]
    rw [Finsupp.single_apply, if_neg]
    exact fun heq => hgt (congrArg (fun s : Σ t : BasicStep, K ⟶ filOb fil t.src => s.1.dst) heq ▸
      ((gammaSteps_spec a b hab).1 e.1 e.2).2)
  exact Finsupp.mem_support_iff.mp hu h0

private noncomputable def filD1Fn {G : Type} [Group G] (fil : Aleph1Filtration G)
    (K : OrbitCat G (inducedFamily cntClass G))
    (x : Σ e : BasicStep, K ⟶ filOb fil e.src) : (Σ a : Om1, K ⟶ filOb fil a) →₀ ℤ :=
  Finsupp.single ⟨x.1.dst, x.2 ≫ filTr fil x.1.src_lt_dst.le⟩ 1 -
    Finsupp.single ⟨x.1.src, x.2⟩ 1

private noncomputable def filD1H {G : Type} [Group G] (fil : Aleph1Filtration G)
    (K : OrbitCat G (inducedFamily cntClass G)) :
    ((Σ e : BasicStep, K ⟶ filOb fil e.src) →₀ ℤ) →+ ((Σ a : Om1, K ⟶ filOb fil a) →₀ ℤ) :=
  (Finsupp.lift _ ℤ _ (filD1Fn fil K)).toAddMonoidHom

private lemma filD1H_single {G : Type} [Group G] (fil : Aleph1Filtration G)
    (K : OrbitCat G (inducedFamily cntClass G))
    (x : Σ e : BasicStep, K ⟶ filOb fil e.src) (c : ℤ) :
    filD1H fil K (Finsupp.single x c) = c • filD1Fn fil K x :=
  finsupp_lift_single (filD1Fn fil K) x c

private lemma filD1H_chain {G : Type} [Group G] (fil : Aleph1Filtration G)
    (K : OrbitCat G (inducedFamily cntClass G)) (a b : Om1) (hab : a ≤ b)
    (φ : K ⟶ filOb fil a) :
    filD1H fil K (filChainSum fil K a b hab φ) =
      Finsupp.single ⟨b, φ ≫ filTr fil hab⟩ 1 - Finsupp.single ⟨a, φ⟩ 1 := by
  let Idx0 := Σ c : Om1, K ⟶ filOb fil c
  let Idx1 := Σ e : BasicStep, K ⟶ filOb fil e.src
  have haux : ∀ (x y : Om1) (hx : a ≤ x) (hy : a ≤ y), x = y →
      (⟨x, φ ≫ filTr fil hx⟩ : Idx0) = ⟨y, φ ≫ filTr fil hy⟩ := by
    rintro x _ _ _ rfl; rfl
  obtain ⟨hbnd, hch, heq0, hpos⟩ := gammaSteps_spec a b hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hnil : (gammaSteps a a).attach = [] := by simp [heq0 rfl]
    have hc0 : filChainSum fil K a a hab φ = 0 := by dsimp only [filChainSum]; rw [hnil]; rfl
    rw [hc0, map_zero, filTr_id, Category.comp_id, sub_self]
  · obtain ⟨hne, hhead, hlast⟩ := hpos hlt
    have hlist : ∀ (L : List BasicStep) (hL : L ≠ []) (hLb : ∀ e ∈ L, a ≤ e.src),
        List.IsChain (fun e₁ e₂ : BasicStep => e₁.dst = e₂.src) L →
        filD1H fil K ((L.attach.map fun e =>
          Finsupp.single (⟨e.1, φ ≫ filTr fil (hLb e.1 e.2)⟩ : Idx1) (1 : ℤ)).sum) =
          Finsupp.single ⟨(L.getLast hL).dst,
            φ ≫ filTr fil (le_trans (hLb _ (List.getLast_mem hL)) (L.getLast hL).src_lt_dst.le)⟩ 1
              -
          Finsupp.single ⟨(L.head hL).src, φ ≫ filTr fil (hLb _ (List.head_mem hL))⟩ 1 := by
      intro L; induction L with
      | nil => intro h; exact (h rfl).elim
      | cons e tl ihL =>
        intro _ hLb hLc
        cases tl with
        | nil =>
          simp only [List.attach_cons, List.attach_nil, List.map_nil, List.map_cons,
            List.sum_cons, List.sum_nil, add_zero]
          refine (filD1H_single fil K ⟨e,
            φ ≫ filTr fil (hLb e (List.mem_cons_self ..))⟩ 1).trans ?_
          rw [one_zsmul]; dsimp only [filD1Fn]
          rw [Category.assoc, filTr_comp]; rfl
        | cons e2 rest =>
          have hne2 : e2 :: rest ≠ [] := List.cons_ne_nil _ _
          have hlink : e.dst = e2.src := (List.isChain_cons_cons.mp hLc).1
          have hrec := ihL hne2 (fun x hx => hLb x (List.mem_cons_of_mem e hx))
            (List.isChain_cons_cons.mp hLc).2
          have he_m : e ∈ e :: e2 :: rest := List.mem_cons_self ..
          have he2_m : e2 ∈ e :: e2 :: rest := List.mem_cons_of_mem e (List.mem_cons_self ..)
          have hcons : ((e :: e2 :: rest).attach.map fun x =>
              Finsupp.single (⟨x.1, φ ≫ filTr fil (hLb x.1 x.2)⟩ : Idx1) (1 : ℤ)).sum =
              Finsupp.single ⟨e, φ ≫ filTr fil (hLb e he_m)⟩ 1 +
              ((e2 :: rest).attach.map fun x =>
                Finsupp.single (⟨x.1, φ ≫ filTr fil (hLb x.1 (List.mem_cons_of_mem e x.2))⟩ :
                  Idx1) 1).sum := by
            rw [List.attach_cons, List.map_cons, List.sum_cons, List.map_map]; rfl
          rw [hcons, map_add, hrec, filD1H_single, one_zsmul]; dsimp only [filD1Fn]
          rw [Category.assoc, filTr_comp,
            haux e.dst e2.src (le_trans (hLb e he_m) e.src_lt_dst.le) (hLb e2 he2_m) hlink]
          simp only [List.head_cons]; abel
    refine (hlist (gammaSteps a b) hne (fun e he => (hbnd e he).1) hch).trans ?_
    rw [
      haux _ b _ hab hlast,
      (haux _ a _ le_rfl hhead).trans (by rw [filTr_id, Category.comp_id])]

private noncomputable def filD2Fn {G : Type} [Group G] (fil : Aleph1Filtration G)
    (K : OrbitCat G (inducedFamily cntClass G))
    (x : Σ p : LimOm1 × ℕ, K ⟶ filOb fil (cfSeq p.1 p.2)) :
    (Σ e : BasicStep, K ⟶ filOb fil e.src) →₀ ℤ :=
  let hnn : cfSeq x.1.1 x.1.2 ≤ cfSeq x.1.1 (x.1.2 + 1) :=
    (cfSeq_strictMono x.1.1 (Nat.lt_succ_self x.1.2)).le
  filChainSum fil K _ _ hnn x.2 +
    Finsupp.single ⟨BasicStep.lim x.1.1 (x.1.2 + 1), x.2 ≫ filTr fil hnn⟩ 1 -
    Finsupp.single ⟨BasicStep.lim x.1.1 x.1.2, x.2⟩ 1

private noncomputable def filD2H {G : Type} [Group G] (fil : Aleph1Filtration G)
    (K : OrbitCat G (inducedFamily cntClass G)) :
    ((Σ p : LimOm1 × ℕ, K ⟶ filOb fil (cfSeq p.1 p.2)) →₀ ℤ) →+
      ((Σ e : BasicStep, K ⟶ filOb fil e.src) →₀ ℤ) :=
  (Finsupp.lift _ ℤ _ (filD2Fn fil K)).toAddMonoidHom

private lemma filD2H_single {G : Type} [Group G] (fil : Aleph1Filtration G)
    (K : OrbitCat G (inducedFamily cntClass G))
    (x : Σ p : LimOm1 × ℕ, K ⟶ filOb fil (cfSeq p.1 p.2)) (c : ℤ) :
    filD2H fil K (Finsupp.single x c) = c • filD2Fn fil K x :=
  finsupp_lift_single (filD2Fn fil K) x c

private lemma filD2_comp_D1 {G : Type} [Group G] (fil : Aleph1Filtration G)
    (K : OrbitCat G (inducedFamily cntClass G))
    (w : (Σ p : LimOm1 × ℕ, K ⟶ filOb fil (cfSeq p.1 p.2)) →₀ ℤ) :
    filD1H fil K (filD2H fil K w) = 0 := by
  have hcomp : (filD1H fil K).comp (filD2H fil K) = 0 :=
    Finsupp.addHom_ext' fun ⟨⟨l, n⟩, φ⟩ => AddMonoidHom.ext_int <| by
      have hnn : cfSeq l n ≤ cfSeq l (n + 1) := (cfSeq_strictMono l (Nat.lt_succ_self n)).le
      change filD1H fil K (filD2H fil K (Finsupp.single ⟨(l, n), φ⟩ 1)) = 0
      rw [filD2H_single, one_zsmul]; dsimp only [filD2Fn]
      rw [map_sub, map_add, filD1H_chain, filD1H_single, filD1H_single, one_zsmul, one_zsmul]
      dsimp only [filD1Fn, BasicStep.src, BasicStep.dst]
      rw [Category.assoc, filTr_comp fil hnn (cfSeq_lt l (n + 1)).le]; abel
  exact DFunLike.congr_fun hcomp w

private lemma filPush {G : Type} [Group G] (fil : Aleph1Filtration G)
    (K : OrbitCat G (inducedFamily cntClass G)) (l : LimOm1) (n M : ℕ) (h : n ≤ M)
    (φ : K ⟶ filOb fil (cfSeq l n)) :
    ∃ (w : (Σ p : LimOm1 × ℕ, K ⟶ filOb fil (cfSeq p.1 p.2)) →₀ ℤ)
      (low : (Σ e : BasicStep, K ⟶ filOb fil e.src) →₀ ℤ),
      (∀ x ∈ low.support, x.1.dst ≤ cfSeq l M) ∧
      Finsupp.single (⟨BasicStep.lim l n, φ⟩ : Σ e : BasicStep, K ⟶ filOb fil e.src) 1 +
        filD2H fil K w =
        Finsupp.single ⟨BasicStep.lim l M,
          φ ≫ filTr fil ((cfSeq_strictMono l).monotone h)⟩ 1 + low := by
  classical
  induction M with
  | zero =>
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero h
    refine ⟨0, 0, by simp, ?_⟩; rw [map_zero, add_zero,
      add_zero]; exact congrArg (fun ψ => Finsupp.single (⟨BasicStep.lim l _, ψ⟩ : Σ e : BasicStep,
        K ⟶ filOb fil e.src) 1) ((congrArg (φ ≫ ·) (filTr_id fil _)).trans (Category.comp_id
          φ)).symm
  | succ k ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · refine ⟨0, 0, by simp, ?_⟩; rw [map_zero, add_zero,
        add_zero]; exact congrArg (fun ψ => Finsupp.single (⟨BasicStep.lim l _,
          ψ⟩ : Σ e : BasicStep,
            K ⟶ filOb fil e.src) 1) ((congrArg (φ ≫ ·) (filTr_id fil _)).trans (Category.comp_id
              φ)).symm
    · have hnk : n ≤ k := Nat.lt_succ_iff.mp hlt
      obtain ⟨w1, low1, hlow1, heq1⟩ := ih hnk
      let φk := φ ≫ filTr fil ((cfSeq_strictMono l).monotone hnk)
      have hkk : cfSeq l k ≤ cfSeq l (k + 1) := (cfSeq_strictMono l (Nat.lt_succ_self k)).le
      refine ⟨w1 + Finsupp.single ⟨(l, k), φk⟩ 1,
        low1 + filChainSum fil K _ _ hkk φk, fun x hx => ?_, ?_⟩
      · rcases Finset.mem_union.mp (Finsupp.support_add hx) with h1 | h2
        · exact le_trans (hlow1 x h1) hkk
        · exact filChainSum_supp fil K _ _ hkk φk x h2
      · rw [map_add, ← add_assoc, heq1, filD2H_single, one_zsmul]
        dsimp only [filD2Fn]
        have hφ : φk ≫ filTr fil hkk = φ ≫ filTr fil ((cfSeq_strictMono l).monotone h) := by
          dsimp only [φk]; rw [Category.assoc, filTr_comp]
        rw [hφ]; abel

private lemma filD2_inj {G : Type} [Group G] (fil : Aleph1Filtration G)
    (K : OrbitCat G (inducedFamily cntClass G)) :
    Function.Injective (filD2H fil K) := by
  classical
  let Idx1 := Σ e : BasicStep, K ⟶ filOb fil e.src
  let Idx2 := Σ p : LimOm1 × ℕ, K ⟶ filOb fil (cfSeq p.1 p.2)
  rw [injective_iff_map_eq_zero]
  intro w hw
  by_contra hne
  obtain ⟨xMax, hxMax,
      hmax_l⟩ := w.support.exists_maximalFor (fun x : Idx2 => x.1.1.1)
        (Finsupp.support_nonempty_iff.mpr hne)
  let l0 : LimOm1 := xMax.1.1
  let S_l : Finset Idx2 := w.support.filter (fun x => x.1.1 = l0)
  have hSne : S_l.Nonempty := ⟨xMax, Finset.mem_filter.mpr ⟨hxMax, rfl⟩⟩
  obtain ⟨x0, hx0S, hmin_n⟩ := S_l.exists_minimalFor (fun x : Idx2 => x.1.2) hSne
  have hx0 : x0 ∈ w.support := (Finset.mem_filter.mp hx0S).1
  have hx0_l : x0.1.1 = l0 := (Finset.mem_filter.mp hx0S).2
  let target : Idx1 := ⟨BasicStep.lim x0.1.1 x0.1.2, x0.2⟩
  have hcoeff0 : (filD2H fil K w) target = 0 := by rw [hw]; rfl
  have hexp : (filD2H fil K w) target = -w x0 := by
    conv_lhs => rw [← Finsupp.sum_single w]
    rw [Finsupp.sum, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single x0]
    · have hnn : cfSeq x0.1.1 x0.1.2 ≤ cfSeq x0.1.1 (x0.1.2 + 1) :=
        (cfSeq_strictMono x0.1.1 (Nat.lt_succ_self x0.1.2)).le
      have hch0 : filChainSum fil K _ _ hnn x0.2 target = 0 := by
        by_contra hc
        exact not_lt_of_ge (filChainSum_supp fil K _ _ hnn x0.2 target
          (Finsupp.mem_support_iff.mpr hc)) (cfSeq_lt x0.1.1 (x0.1.2 + 1))
      have hnext0 : (Finsupp.single (⟨BasicStep.lim x0.1.1 (x0.1.2 + 1),
          x0.2 ≫ filTr fil hnn⟩ : Idx1) (1 : ℤ)) target = 0 :=
        Finsupp.single_eq_of_ne fun heq => by
          have := (BasicStep.lim.inj (congrArg Sigma.fst heq)).2; omega
      rw [filD2H_single]; dsimp only [filD2Fn]
      rw [zsmul_sub, zsmul_add]; simp only [Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, hch0, hnext0, target, Finsupp.single_eq_same,
          smul_eq_mul, mul_zero, mul_one, add_zero, zero_sub]
    · intro y hy hne_y
      have hnn : cfSeq y.1.1 y.1.2 ≤ cfSeq y.1.1 (y.1.2 + 1) :=
        (cfSeq_strictMono y.1.1 (Nat.lt_succ_self y.1.2)).le
      have hyl : y.1.1.1 ≤ l0.1 := by
        by_contra hgt; exact not_lt_of_ge (hmax_l hy (lt_of_not_ge hgt).le) (lt_of_not_ge hgt)
      have hch0 : filChainSum fil K _ _ hnn y.2 target = 0 := by
        by_contra hc
        have hsupp : x0.1.1.1 ≤ cfSeq y.1.1 (y.1.2 + 1) :=
          filChainSum_supp fil K _ _ hnn y.2 target (Finsupp.mem_support_iff.mpr hc)
        exact not_lt_of_ge hsupp (lt_of_lt_of_le (cfSeq_lt y.1.1 (y.1.2 + 1)) (hx0_l.symm ▸ hyl))
      have h1 : (Finsupp.single (⟨BasicStep.lim y.1.1 (y.1.2 + 1),
          y.2 ≫ filTr fil hnn⟩ : Idx1) (1 : ℤ)) target = 0 :=
        Finsupp.single_eq_of_ne fun heq => by
          obtain ⟨hl, hn⟩ := BasicStep.lim.inj (congrArg Sigma.fst heq)
          have hle : x0.1.2 ≤ y.1.2 :=
            hmin_n (Finset.mem_filter.mpr ⟨hy, hl.symm.trans hx0_l⟩) (by
              change y.1.2 ≤ x0.1.2; omega)
          omega
      have h2 : (Finsupp.single (⟨BasicStep.lim y.1.1 y.1.2, y.2⟩ : Idx1) (1 : ℤ)) target = 0 :=
        Finsupp.single_eq_of_ne fun heq => hne_y (by
          rcases y with ⟨⟨ly, ny⟩, φy⟩; rcases x0 with ⟨⟨lx, nx⟩, φx⟩
          dsimp [target] at heq
          have hfst := BasicStep.lim.inj (congrArg Sigma.fst heq)
          obtain rfl : ly = lx := hfst.1.symm
          obtain rfl : ny = nx := hfst.2.symm
          cases eq_of_heq (Sigma.mk.inj heq).2; rfl)
      rw [filD2H_single]; dsimp only [filD2Fn]
      simp [hch0, h1, h2]
    · exact fun h => (h hx0).elim
  exact Finsupp.mem_support_iff.mp hx0 (neg_eq_zero.mp (hexp.symm.trans hcoeff0))

private lemma filD1_exact {G : Type} [Group G] (fil : Aleph1Filtration G)
    (K : OrbitCat G (inducedFamily cntClass G))
    (y : (Σ e : BasicStep, K ⟶ filOb fil e.src) →₀ ℤ) (hy : filD1H fil K y = 0) :
    ∃ w, filD2H fil K w = y := by
  classical
  let Idx0 := Σ a : Om1, K ⟶ filOb fil a
  let Idx1 := Σ e : BasicStep, K ⟶ filOb fil e.src
  let Idx2 := Σ p : LimOm1 × ℕ, K ⟶ filOb fil (cfSeq p.1 p.2)
  let pFn : ∀ m : Om1, Idx0 → ((K ⟶ filOb fil m) →₀ ℤ) := fun m u =>
    if h : u.1 ≤ m then Finsupp.single (u.2 ≫ filTr fil h) 1 else 0
  let projAt : ∀ m : Om1, (Idx0 →₀ ℤ) →+ ((K ⟶ filOb fil m) →₀ ℤ) := fun m =>
    (Finsupp.lift _ ℤ Idx0 (pFn m)).toAddMonoidHom
  have hproj_s : ∀ m u c, projAt m (Finsupp.single u c) = c • pFn m u :=
    fun m u c => finsupp_lift_single (pFn m) u c
  have hproj_low : ∀ (m : Om1) (x : Idx1) (c : ℤ), x.1.dst ≤ m →
      projAt m (filD1H fil K (Finsupp.single x c)) = 0 := fun m x c hxm => by
    have hsm : x.1.src ≤ m := le_trans x.1.src_lt_dst.le hxm
    rw [filD1H_single]; dsimp only [filD1Fn]
    rw [zsmul_sub, Finsupp.smul_single, Finsupp.smul_single, zsmul_eq_mul, mul_one,
      map_sub, hproj_s, hproj_s]
    simp only [pFn, dif_pos hxm, dif_pos hsm, Category.assoc, filTr_comp, sub_self]
  have hproj_top : ∀ (e : BasicStep) (φ : K ⟶ filOb fil e.src) (c : ℤ),
      projAt e.src (filD1H fil K (Finsupp.single ⟨e, φ⟩ c)) = -Finsupp.single φ c :=
    fun e φ c => by
      have hnot : ¬ e.dst ≤ e.src := not_le_of_gt e.src_lt_dst
      rw [filD1H_single]; dsimp only [filD1Fn]
      rw [zsmul_sub, Finsupp.smul_single, Finsupp.smul_single, zsmul_eq_mul, mul_one,
        map_sub, hproj_s, hproj_s]
      simp only [pFn, dif_neg hnot, dif_pos (le_refl e.src), filTr_id, Category.comp_id,
        smul_zero, zero_sub, Finsupp.smul_single, zsmul_eq_mul, mul_one]; rfl
  suffices hmain : ∀ (b : Om1) (y : Idx1 →₀ ℤ),
      (∀ x ∈ y.support, x.1.dst ≤ b) → filD1H fil K y = 0 → ∃ w : Idx2 →₀ ℤ,
        filD2H fil K w = y from
    hmain (finsetMaxOm1 y.support (om1Mk 0 om1_pos) fun x => x.1.dst) y
      (finset_le_fold_max y.support (om1Mk 0 om1_pos) _).2 hy
  intro b; induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro y hyb hy0
    by_cases hne : y = 0
    · exact ⟨0, by simp [hne]⟩
    · rcases om1_trichotomy b with hb0 | ⟨m, hbm⟩ | hlim
      · obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hne
        exact (not_lt_of_ge (hb0 ▸ om1_le_iff.mp (hyb x hx))
          (lt_of_le_of_lt zero_le (om1_lt_iff.mp x.1.src_lt_dst))).elim
      · refine ih m (hbm.symm ▸ lt_om1Succ m) y (fun x hx => ?_) hy0
        by_contra hgt
        have hxb : x.1.dst = b := le_antisymm (hyb x hx)
          (hbm.symm ▸ om1Succ_le_iff.mpr (lt_of_not_ge hgt))
        rcases x with ⟨ex, φx⟩
        cases ex with
        | lim l _ =>
          have hv : om1Val l.1 = Order.succ (om1Val m) := by
            rw [← om1Val_succ, ← hbm]; exact congrArg om1Val hxb
          exact (Order.not_isSuccLimit_succ (om1Val m) (hv ▸ l.2)).elim
        | succ m' =>
          have hm' : m = m' := (om1Succ_inj (hxb.trans hbm)).symm; subst m'
          have h0 : (projAt m (filD1H fil K y)) φx = 0 := by rw [hy0, map_zero]; rfl
          have hcalc : (projAt m (filD1H fil K y)) φx = -y ⟨BasicStep.succ m, φx⟩ := by
            conv_lhs => rw [← Finsupp.sum_single y]
            rw [Finsupp.sum, map_sum, map_sum, Finsupp.finsetSum_apply,
              Finset.sum_eq_single ⟨BasicStep.succ m, φx⟩]
            · exact (congrArg (fun f : (K ⟶ filOb fil m) →₀ ℤ => f φx) (hproj_top (BasicStep.succ
                m) φx (y ⟨BasicStep.succ m, φx⟩))).trans (by simp)
            · intro z hz hzx
              rcases lt_or_eq_of_le (hyb z hz) with hlt | heq
              · rw [hproj_low m z (y z) (lt_om1Succ_iff.mp (hbm ▸ hlt))]; rfl
              · rcases z with ⟨ez, φz⟩
                cases ez with
                | lim l _ =>
                  have hv : om1Val l.1 = Order.succ (om1Val m) := by
                    rw [← om1Val_succ, ← hbm]; exact congrArg om1Val heq
                  exact (Order.not_isSuccLimit_succ (om1Val m) (hv ▸ l.2)).elim
                | succ mz =>
                  have hmz : m = mz := (om1Succ_inj (heq.trans hbm)).symm; subst mz
                  have hneφ : φx ≠ φz :=
                      fun h => hzx (congrArg (Sigma.mk (BasicStep.succ m)) h.symm)
                  exact (congrArg (fun f : (K ⟶ filOb fil m) →₀ ℤ => f φx) (hproj_top
                    (BasicStep.succ m) φz (y ⟨BasicStep.succ m, φz⟩))).trans (by simp [hneφ])
            · exact fun h => (h hx).elim
          exact Finsupp.mem_support_iff.mp hx (neg_eq_zero.mp (hcalc.symm.trans h0))
      · let l : LimOm1 := ⟨b, hlim⟩
        let topS := y.support.filter fun x => x.1.dst = b
        let lowS := y.support.filter fun x => x.1.dst < b
        let nIdx : Idx1 → ℕ := fun x => match x.1 with | .lim _ n => n | .succ _ => 0
        let bLow := finsetMaxOm1 lowS (cfSeq l 0) fun u => u.1.dst
        have hbLow_lt : bLow < b :=
            finset_fold_max_lt lowS (cfSeq l 0) b (fun u => u.1.dst) (cfSeq_lt l 0)
          fun _ hu => (Finset.mem_filter.mp hu).2
        obtain ⟨Nlow, hNlow⟩ := cfSeq_cofinal l hbLow_lt
        let M : ℕ := max (topS.sup nIdx) Nlow
        have hbLow_M : bLow ≤ cfSeq l M :=
          le_trans hNlow ((cfSeq_strictMono l).monotone (le_max_right _ _))
        have hpush_each : ∀ x : {x // x ∈ topS},
            ∃ (wx : Idx2 →₀ ℤ) (lx : Idx1 →₀ ℤ) (φM : K ⟶ filOb fil (cfSeq l M)),
              (∀ u ∈ lx.support, u.1.dst ≤ cfSeq l M) ∧
              Finsupp.single x.1 (y x.1) + filD2H fil K wx =
                Finsupp.single ⟨BasicStep.lim l M, φM⟩ (y x.1) + lx := by
          rintro ⟨⟨e, φ⟩, hx⟩
          have hdst : e.dst = b := (Finset.mem_filter.mp hx).2
          cases e with
          | succ ms =>
            have hv : om1Val b = Order.succ (om1Val ms) := by
              rw [← om1Val_succ]; exact (congrArg om1Val hdst).symm
            exact (Order.not_isSuccLimit_succ _ (hv ▸ hlim)).elim
          | lim l' n =>
            obtain rfl : l' = l := Subtype.ext hdst
            have hnM : n ≤ M := le_trans (Finset.le_sup (f := nIdx) hx) (le_max_left _ _)
            obtain ⟨w0, l0, hl0, heq0⟩ := filPush fil K l n M hnM φ
            refine ⟨y ⟨BasicStep.lim l n, φ⟩ • w0, y ⟨BasicStep.lim l n, φ⟩ • l0,
              φ ≫ filTr fil ((cfSeq_strictMono l).monotone hnM),
              fun u hu => hl0 u (Finsupp.support_smul hu), ?_⟩
            have hc := congrArg (fun q : Idx1 →₀ ℤ => y ⟨BasicStep.lim l n, φ⟩ • q) heq0
            simp only [smul_add, Finsupp.smul_single, zsmul_eq_mul, mul_one, ← map_zsmul] at hc
            exact hc
        choose wx lx φM hlx hwx using hpush_each
        let wTot : Idx2 →₀ ℤ := topS.attach.sum wx
        let yTop : Idx1 →₀ ℤ := topS.attach.sum fun x =>
          Finsupp.single ⟨BasicStep.lim l M, φM x⟩ (y x.1)
        let yLow : Idx1 →₀ ℤ := (lowS.sum fun x => Finsupp.single x (y x)) + topS.attach.sum lx
        have hy_add : y + filD2H fil K wTot = yTop + yLow := by
          have hdisj : Disjoint topS lowS := Finset.disjoint_left.mpr fun _ h1 h2 =>
            ((Finset.mem_filter.mp h2).2.ne (Finset.mem_filter.mp h1).2).elim
          have hunion : topS ∪ lowS = y.support := by
            ext x; simp only [topS, lowS, Finset.mem_union, Finset.mem_filter]
            exact ⟨fun h => h.elim And.left And.left,
              fun hx => (lt_or_eq_of_le (hyb x hx)).elim (fun h => Or.inr ⟨hx, h⟩)
                (fun h => Or.inl ⟨hx, h⟩)⟩
          have hsplit : y = (topS.attach.sum fun x => Finsupp.single x.1 (y x.1)) +
              (lowS.sum fun x => Finsupp.single x (y x)) := by
            rw [Finset.sum_attach topS (fun x => Finsupp.single x (y x)),
              ← Finset.sum_union hdisj, hunion]
            exact (Finsupp.sum_single y).symm
          have htop : (topS.attach.sum fun x => Finsupp.single x.1 (y x.1)) + filD2H fil K wTot =
              yTop + topS.attach.sum lx := by
            simp only [wTot, yTop, map_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun x _ => hwx x
          calc y + filD2H fil K wTot
              = ((topS.attach.sum fun x => Finsupp.single x.1 (y x.1)) + filD2H fil K wTot) +
                  (lowS.sum fun x => Finsupp.single x (y x)) := by (conv_lhs => rw [hsplit]); abel
            _ = yTop + yLow := by rw [htop]; dsimp only [yLow]; abel
        have hyLow_le : ∀ u ∈ yLow.support, u.1.dst ≤ cfSeq l M := fun u hu => by
          rcases Finset.mem_union.mp (Finsupp.support_add hu) with h1 | h2
          · obtain ⟨x, hx, hux⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h1)
            have hux' : u = x := by
              by_contra hne'; exact Finsupp.mem_support_iff.mp hux (Finsupp.single_eq_of_ne hne')
            exact hux' ▸ le_trans ((finset_le_fold_max lowS (cfSeq l 0) _).2 x hx) hbLow_M
          · obtain ⟨x, _, hux⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h2)
            exact hlx x u hux
        have hd1_sum : filD1H fil K (yTop + yLow) = 0 := by
          rw [← hy_add, map_add, hy0, zero_add]; exact filD2_comp_D1 fil K wTot
        have hyTop0 : yTop = 0 := by
          have hlow0 : projAt (cfSeq l M) (filD1H fil K yLow) = 0 := by
            rw [← Finsupp.sum_single yLow, Finsupp.sum, map_sum, map_sum]
            exact Finset.sum_eq_zero fun u hu => hproj_low _ u (yLow u) (hyLow_le u hu)
          have htop0 : projAt (cfSeq l M) (filD1H fil K yTop) = 0 := by
            have h0 : projAt (cfSeq l M) (filD1H fil K (yTop + yLow)) = 0 := by
              rw [hd1_sum, map_zero]
            rwa [map_add, map_add, hlow0, add_zero] at h0
          have hform : ∀ u ∈ yTop.support,
              ∃ χ : K ⟶ filOb fil (cfSeq l M), u = ⟨BasicStep.lim l M, χ⟩ := fun u hu => by
            obtain ⟨x, _, hux⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hu)
            refine ⟨φM x, ?_⟩
            by_contra hne'; exact Finsupp.mem_support_iff.mp hux (Finsupp.single_eq_of_ne hne')
          ext q; by_contra hq
          obtain ⟨χ, rfl⟩ := hform q (Finsupp.mem_support_iff.mpr hq)
          have hval : (projAt (cfSeq l M) (filD1H fil K yTop)) χ =
              -yTop ⟨BasicStep.lim l M, χ⟩ := by
            conv_lhs => rw [← Finsupp.sum_single yTop]
            rw [Finsupp.sum, map_sum, map_sum, Finsupp.finsetSum_apply,
              Finset.sum_eq_single ⟨BasicStep.lim l M, χ⟩]
            · exact (congrArg (fun f : (K ⟶ filOb fil (cfSeq l M)) →₀ ℤ => f χ) (hproj_top
                (BasicStep.lim l M) χ (yTop ⟨BasicStep.lim l M, χ⟩))).trans (by simp)
            · intro u hu hne_u
              obtain ⟨χ', rfl⟩ := hform u hu
              have hneχ : χ ≠ χ' := fun h => hne_u (congrArg (Sigma.mk (BasicStep.lim l M)) h.symm)
              exact (congrArg (fun f : (K ⟶ filOb fil (cfSeq l M)) →₀ ℤ => f χ) (hproj_top
                (BasicStep.lim l M) χ' (yTop ⟨BasicStep.lim l M, χ'⟩))).trans (by simp [hneχ])
            · exact fun h => (h (Finsupp.mem_support_iff.mpr hq)).elim
          have h0χ : (projAt (cfSeq l M) (filD1H fil K yTop)) χ = 0 := by rw [htop0]; rfl
          exact hq (neg_eq_zero.mp (hval.symm.trans h0χ))
        have hyLow_eq : y + filD2H fil K wTot = yLow := by rw [hy_add, hyTop0, zero_add]
        have hd1_low : filD1H fil K yLow = 0 := by rwa [hyTop0, zero_add] at hd1_sum
        obtain ⟨wRec, hwRec⟩ := ih (cfSeq l M) (cfSeq_lt l M) yLow hyLow_le hd1_low
        exact ⟨wRec - wTot, by rw [map_sub, hwRec, ← hyLow_eq]; abel⟩

private lemma projDimLE_two_of_aleph1 {G : Type} [Group G] (hG : #G = aleph 1) :
    HasProjectiveDimensionLE (trivialOrbitMod G (inducedFamily cntClass G)) 2 := by
  classical
  let F := inducedFamily cntClass G
  let fil := mkAleph1Filtration G hG
  let P0 : OrbitMod G F := freeOrbitMod Om1 (filOb fil)
  let P1 : OrbitMod G F := freeOrbitMod BasicStep (fun e => filOb fil e.src)
  let P2 : OrbitMod G F := freeOrbitMod (LimOm1 × ℕ) (fun p => filOb fil (cfSeq p.1 p.2))
  let augH : ∀ K : OrbitCat G F, ((Σ a : Om1, K ⟶ filOb fil a) →₀ ℤ) →+ ℤ := fun K =>
    (Finsupp.lift ℤ ℤ _ (fun _ => (1 : ℤ))).toAddMonoidHom
  let aug : P0 ⟶ trivialOrbitMod G F :=
    { app := fun K => AddCommGrpCat.ofHom (augH K.unop)
      naturality := fun {K L} g => finsupp_hom_ext fun u => by
        let f0 : (Σ a : Om1, K.unop ⟶ filOb fil a) → Σ a : Om1, L.unop ⟶ filOb fil a :=
          fun y => ⟨y.1, g.unop ≫ y.2⟩
        change augH L.unop (Finsupp.mapDomain f0 (Finsupp.single u 1)) =
          augH K.unop (Finsupp.single u 1)
        rw [Finsupp.mapDomain_single]
        exact (finsupp_lift_single_one (M := ℤ) (fun _ => (1 : ℤ)) (f0 u)).trans
          (finsupp_lift_single_one (M := ℤ) (fun _ => (1 : ℤ)) u).symm }
  let d1 : P1 ⟶ P0 :=
    { app := fun K => AddCommGrpCat.ofHom (filD1H fil K.unop)
      naturality := fun {K L} g => finsupp_hom_ext fun x => by
        let f1 : (Σ e : BasicStep, K.unop ⟶ filOb fil e.src) →
            Σ e : BasicStep, L.unop ⟶ filOb fil e.src := fun y => ⟨y.1, g.unop ≫ y.2⟩
        let f0 : (Σ a : Om1, K.unop ⟶ filOb fil a) → Σ a : Om1, L.unop ⟶ filOb fil a :=
          fun y => ⟨y.1, g.unop ≫ y.2⟩
        change filD1H fil L.unop (Finsupp.mapDomain f1 (Finsupp.single x 1)) =
          Finsupp.mapDomain f0 (filD1H fil K.unop (Finsupp.single x 1))
        rw [Finsupp.mapDomain_single, filD1H_single, filD1H_single, one_zsmul, one_zsmul]
        simp only [filD1Fn, f1, f0, Finsupp.mapDomain_sub, Finsupp.mapDomain_single,
          Category.assoc] }
  let d2 : P2 ⟶ P1 :=
    { app := fun K => AddCommGrpCat.ofHom (filD2H fil K.unop)
      naturality := fun {K L} g => finsupp_hom_ext fun x => by
        let f2 : (Σ p : LimOm1 × ℕ, K.unop ⟶ filOb fil (cfSeq p.1 p.2)) →
            Σ p : LimOm1 × ℕ, L.unop ⟶ filOb fil (cfSeq p.1 p.2) := fun y => ⟨y.1, g.unop ≫ y.2⟩
        let f1 : (Σ e : BasicStep, K.unop ⟶ filOb fil e.src) →
            Σ e : BasicStep, L.unop ⟶ filOb fil e.src := fun y => ⟨y.1, g.unop ≫ y.2⟩
        change filD2H fil L.unop (Finsupp.mapDomain f2 (Finsupp.single x 1)) =
          (Finsupp.lmapDomain ℤ ℤ f1) (filD2H fil K.unop (Finsupp.single x 1))
        rw [Finsupp.mapDomain_single, filD2H_single, filD2H_single, one_zsmul, one_zsmul]
        simp only [filD2Fn, f2, f1, map_sub, map_add, filChainSum, map_list_sum, List.map_map,
          Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Category.assoc, Function.comp_def] }
  have hd1_aug : d1 ≫ aug = 0 := by
    ext K : 2; refine finsupp_hom_ext fun x => ?_
    change augH K.unop (filD1H fil K.unop (Finsupp.single x 1)) = 0
    rw [filD1H_single, one_zsmul]; dsimp only [filD1Fn]; rw [map_sub]
    exact sub_eq_zero.mpr ((finsupp_lift_single_one (M := ℤ) (fun _ => (1 : ℤ)) _).trans
      (finsupp_lift_single_one (M := ℤ) (fun _ => (1 : ℤ)) _).symm)
  have hd2_d1 : d2 ≫ d1 = 0 := by
    ext K : 2; exact AddCommGrpCat.hom_ext (AddMonoidHom.ext (filD2_comp_D1 fil K.unop))
  have haug_surj : ∀ K, Function.Surjective (aug.app K) := fun K (m : ℤ) => by
    obtain ⟨a, ha⟩ := fil.countable_le K.unop.1 (mem_cnt.mp K.unop.2)
    exact ⟨Finsupp.single (⟨a, orbitHomOfLe ha⟩ : Σ b : Om1, K.unop ⟶ filOb fil b) m,
      (finsupp_lift_single (M := ℤ) (fun _ => (1 : ℤ)) _ m).trans (mul_one m)⟩
  have hex0 : ∀ K (z : P0.obj K), aug.app K z = 0 → ∃ y : P1.obj K, d1.app K y = z := by
    intro K z0 hz
    let z : (Σ a : Om1, K.unop ⟶ filOb fil a) →₀ ℤ := z0
    obtain ⟨a0, ha0⟩ := fil.countable_le K.unop.1 (mem_cnt.mp K.unop.2)
    have hjoin : ∀ u : Σ a : Om1, K.unop ⟶ filOb fil a,
        ∃ (b : Om1) (h0b : a0 ≤ b) (hub : u.1 ≤ b),
          u.2 ≫ filTr fil hub =
            (orbitHomOfLe ha0 : K.unop ⟶ filOb fil a0) ≫ filTr fil h0b := fun u => by
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (u.2.1 (QuotientGroup.mk 1))
      obtain ⟨bg, hbg⟩ := fil.cover g
      let b : Om1 := max (max a0 u.1) bg
      have h0b : a0 ≤ b := le_trans (le_max_left _ _) (le_max_left _ _)
      have hub : u.1 ≤ b := le_trans (le_max_right _ _) (le_max_left _ _)
      have hgb : g ∈ fil.sub b := fil.mono (le_max_right _ _) hbg
      refine ⟨b, h0b, hub, Subtype.ext (funext fun q => ?_)⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      have h1 : (u.2 ≫ filTr fil hub).1 (QuotientGroup.mk x) =
          x • (filTr fil hub).1 (u.2.1 (QuotientGroup.mk 1)) := by
        change (u.2 ≫ filTr fil hub).1 (QuotientGroup.mk x) =
          x • (u.2 ≫ filTr fil hub).1 (QuotientGroup.mk 1)
        rw [← (u.2 ≫ filTr fil hub).2 x (QuotientGroup.mk 1)]
        exact congrArg (u.2 ≫ filTr fil hub).1 (by
          change QuotientGroup.mk x = QuotientGroup.mk (x * 1); rw [mul_one])
      rw [h1, ← hg]
      change QuotientGroup.mk (s := fil.sub b) (x * g) = QuotientGroup.mk x
      rw [QuotientGroup.eq]
      simpa [mul_assoc] using (fil.sub b).inv_mem hgb
    choose bOf h0b hub hcomm using hjoin
    let bMax : Om1 := finsetMaxOm1 z.support a0 bOf
    obtain ⟨ha0_max, hmem_max⟩ := finset_le_fold_max z.support a0 bOf
    let φStar : K.unop ⟶ filOb fil bMax :=
      (orbitHomOfLe ha0 : K.unop ⟶ filOb fil a0) ≫ filTr fil ha0_max
    have hu_eq : ∀ u : {u // u ∈ z.support},
        u.1.2 ≫ filTr fil (le_trans (hub u.1) (hmem_max u.1 u.2)) = φStar := fun u => by
      dsimp only [φStar]
      rw [← filTr_comp fil (h0b u.1) (hmem_max u.1 u.2), ← Category.assoc, ← hcomm u.1,
        Category.assoc, filTr_comp]
    let y : (Σ e : BasicStep, K.unop ⟶ filOb fil e.src) →₀ ℤ :=
      z.support.attach.sum fun u =>
        (-z u.1) • filChainSum fil K.unop u.1.1 bMax
          (le_trans (hub u.1) (hmem_max u.1 u.2)) u.1.2
    refine ⟨y, ?_⟩
    change filD1H fil K.unop y = z
    dsimp only [y]; rw [map_sum]
    have hstep : ∀ u : {u // u ∈ z.support},
        filD1H fil K.unop ((-z u.1) • filChainSum fil K.unop u.1.1 bMax
          (le_trans (hub u.1) (hmem_max u.1 u.2)) u.1.2) =
          Finsupp.single u.1 (z u.1) - Finsupp.single ⟨bMax, φStar⟩ (z u.1) := fun u => by
      rw [map_zsmul, filD1H_chain, hu_eq u, zsmul_sub, neg_smul, neg_smul,
        Finsupp.smul_single, Finsupp.smul_single, zsmul_eq_mul, mul_one, Sigma.eta]
      simp only [sub_eq_add_neg, neg_neg, add_comm]; rfl
    simp_rw [hstep, Finset.sum_sub_distrib,
      Finset.sum_attach z.support (fun u => Finsupp.single u (z u)),
      Finset.sum_attach z.support (fun u =>
        Finsupp.single (⟨bMax, φStar⟩ : Σ a : Om1, K.unop ⟶ filOb fil a) (z u)),
      ← Finsupp.single_finsetSum]
    have hsum : ∑ u ∈ z.support, z u = 0 := by
      have hz' : augH K.unop z = 0 := hz
      simpa [augH, Finsupp.lift_apply, Finsupp.sum] using hz'
    rw [hsum, Finsupp.single_zero, sub_zero]
    exact Finsupp.sum_single z
  have : Projective P0 := freeOrbitMod_projective _ _
  have : Projective P1 := freeOrbitMod_projective _ _
  have : Projective P2 := freeOrbitMod_projective _ _
  exact projDimLE_two_of_exact4 P0 P1 P2 aug d1 d2 hd1_aug hd2_d1 haug_surj hex0
    (fun K => filD2_inj fil K.unop) (fun K y hy => filD1_exact fil K.unop y hy)

private lemma witness_cohomDim_eq_two :
    cohomDim WitnessGroup (inducedFamily cntClass WitnessGroup) = 2 := by
  have hle : cohomDim WitnessGroup (inducedFamily cntClass WitnessGroup) ≤ 2 :=
    sInf_le ⟨2, rfl, projDimLE_two_of_aleph1 mk_WitnessGroup⟩
  have hnot1 : ¬ HasProjectiveDimensionLE
      (trivialOrbitMod WitnessGroup (inducedFamily cntClass WitnessGroup)) 1 :=
    not_projDimLE_one_of_aleph1_le mk_WitnessGroup.ge
  have hge : (2 : ℕ∞) ≤ cohomDim WitnessGroup (inducedFamily cntClass WitnessGroup) := by
    refine le_sInf ?_
    rintro _ ⟨n, rfl, hn⟩
    by_cases h2 : 2 ≤ n
    · exact Nat.cast_le.mpr h2
    · exact (hnot1 (projDimLE_mono (by omega) hn)).elim
  exact le_antisymm hle hge

/-! ### Section 9: Geometric dimension lower bound `2 ≤ gd` for `#G = aleph_1` -/

private lemma uncountable_Om1_univ : ¬ (Set.univ : Set Om1).Countable := by
  intro h
  have hcnt : Countable Om1 := Set.countable_univ_iff.mp h
  have hle : #Om1 ≤ aleph0 := mk_le_aleph0_iff.mpr hcnt
  rw [mk_Om1] at hle
  exact not_le_of_gt aleph0_lt_aleph1 hle

private lemma uncountable_nat_pigeonhole {S : Set Om1} (hS : ¬ S.Countable) (f : Om1 → ℕ) :
    ∃ m : ℕ, ¬ {a ∈ S | f a = m}.Countable := by
  by_contra hall
  push Not at hall
  apply hS
  have heq : S = ⋃ m : ℕ, {a ∈ S | f a = m} := by
    ext a
    simp
  rw [heq]
  exact Set.countable_iUnion hall

private lemma fixed_set_countable_of_top_empty {G : Type} [Group G] (fil : Aleph1Filtration G)
    {X : Type} [MulAction G X] (htop : IsEmpty (fixedPointSet X (⊤ : Subgroup G))) (x : X) :
    {a : Om1 | x ∈ fixedPointSet X (fil.sub a)}.Countable := by
  by_contra hunc
  refine htop.false ⟨x, fun g _ => ?_⟩
  obtain ⟨b, hb⟩ := fil.cover g
  have : Countable {a : Om1 | om1Val a < om1Val b} := countable_om1_lt (om1Val b) (om1Val_lt b)
  have hlow : {a : Om1 | a < b}.Countable := Set.to_countable _
  have hnot_sub : ¬ ({a : Om1 | x ∈ fixedPointSet X (fil.sub a)} ⊆ {a : Om1 | a < b}) :=
    fun hsub => hunc (hlow.mono hsub)
  obtain ⟨a, hax, hba⟩ := Set.not_subset.mp hnot_sub
  exact hax g (fil.mono (le_of_not_gt hba) hb)

private lemma skel_eq_of_hasDimLE {G : Type} [Group G] {X : Type} [TopologicalSpace X]
    [MulAction G X] (cw : GCWComplex G X) {n : ℕ} (hd : cw.HasDimLE n) :
    ∀ k : ℕ, n + 1 ≤ k → cw.skel k = cw.skel (n + 1) := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => rfl
  | succ m ih =>
    have ihm : cw.skel (n + 1 + m) = cw.skel (n + 1) := ih (Nat.le_add_right _ m)
    apply Set.Subset.antisymm _ (fun x hx => cw.skel_mono (n + 1 + m) (ihm.symm ▸ hx))
    intro x hx
    rcases cw.skel_succ_cover (n + 1 + m) ⟨x, hx⟩ with hmem | ⟨i, _, _, _, _⟩
    · change x ∈ cw.skel (n + 1 + m) at hmem; rwa [ihm] at hmem
    · exact (hd (n + 1 + m) (by omega)).elim i

private lemma skel_univ_of_hasDimLE {G : Type} [Group G] {X : Type} [TopologicalSpace X]
    [MulAction G X] (cw : GCWComplex G X) {n : ℕ} (hd : cw.HasDimLE n) :
    cw.skel (n + 1) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨k, hk⟩ := cw.skel_cover x
  by_cases hle : k ≤ n + 1
  · have hmono : ∀ {a b : ℕ}, a ≤ b → cw.skel a ⊆ cw.skel b := by
      intro a b hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => exact Set.Subset.rfl
      | succ d ihd => exact Set.Subset.trans (ihd (Nat.le_add_right a d)) (cw.skel_mono (a + d))
    exact hmono hle hk
  · rwa [skel_eq_of_hasDimLE cw hd k (by omega)] at hk

private lemma skel_incl_continuous {G : Type} [Group G] {X : Type} [TopologicalSpace X]
    [MulAction G X] (cw : GCWComplex G X) :
    ∀ {a b : ℕ} (h : a ≤ b),
      Continuous (fun y : cw.skel a => (⟨y.1, by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
        clear h
        induction d with
        | zero => exact y.2
        | succ d ih => exact cw.skel_mono (a + d) ih⟩ : cw.skel b)) := by
  intro a b h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact continuous_id
  | succ d ih =>
    have hstep : Continuous (fun z : cw.skel (a + d) =>
        (⟨z.1, cw.skel_mono (a + d) z.2⟩ : cw.skel (a + d + 1))) :=
      continuous_def.mpr fun U hU => ((cw.skel_succ_isOpen (a + d) U).mp hU).1
    exact hstep.comp (ih (Nat.le_add_right a d))

private lemma isOpen_of_skel_hasDimLE {G : Type} [Group G] {X : Type} [TopologicalSpace X]
    [MulAction G X] (cw : GCWComplex G X) {n : ℕ} (hd : cw.HasDimLE n) (U : Set X)
    (hU : IsOpen ((Subtype.val : cw.skel (n + 1) → X) ⁻¹' U)) : IsOpen U := by
  rw [cw.weak_isOpen]
  intro k
  by_cases hle : k ≤ n + 1
  · exact hU.preimage (skel_incl_continuous cw hle)
  · have heq : cw.skel k = cw.skel (n + 1) := skel_eq_of_hasDimLE cw hd k (by omega)
    let f : cw.skel k → cw.skel (n + 1) := fun y => ⟨y.1, heq ▸ y.2⟩
    have hf : Continuous f := continuous_induced_rng.mpr continuous_subtype_val
    exact hU.preimage hf

private lemma skel1_discrete {G : Type} [Group G] {X : Type} [TopologicalSpace X]
    [MulAction G X] (cw : GCWComplex G X) (U : Set (cw.skel 1)) : IsOpen U := by
  rw [cw.skel_succ_isOpen 0]
  refine ⟨?_, fun i c => ?_⟩
  · have hemp : IsEmpty (cw.skel 0) := ⟨fun y => by rw [cw.skel_zero] at y; exact y.2⟩
    exact isOpen_discrete _
  · have hsub : Subsingleton (EuclideanDisk 0) :=
      ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩
    exact isOpen_discrete _

private lemma not_classifying_dim0_of_aleph1 {G : Type} [Group G] (hG : #G = aleph 1)
    (X : Type) [TopologicalSpace X] [MulAction G X] (cw : GCWComplex G X)
    (hd : cw.HasDimLE 0) (hcl : IsClassifyingGCWSpace G (inducedFamily cntClass G) X) :
    False := by
  let F := inducedFamily cntClass G
  let fil := mkAleph1Filtration G hG
  have htop_not : (⊤ : Subgroup G) ∉ F := by
    intro hcnt
    have : Countable (⊤ : Subgroup G) := mem_cnt.mp hcnt
    have hcntG : Countable G := Subgroup.topEquiv.toEquiv.surjective.countable
    exact not_le_of_gt aleph0_lt_aleph1 (hG ▸ mk_le_aleph0_iff.mpr hcntG)
  have hdisc : DiscreteTopology X := discreteTopology_iff_forall_isOpen.mpr fun U =>
    isOpen_of_skel_hasDimLE cw hd U (skel1_discrete cw _)
  let a0 : Om1 := om1Mk 0 om1_pos
  have h0_contr : ContractibleSpace (fixedPointSet X (fil.sub a0)) :=
    hcl.1 _ (mem_cnt.mpr (fil.cnt a0))
  obtain ⟨x0, hx0⟩ := (inferInstance : Nonempty (fixedPointSet X (fil.sub a0)))
  have hsub0 : Subsingleton (fixedPointSet X (fil.sub a0)) := by
    refine ⟨fun u v => ?_⟩
    have : Subsingleton (fixedPointSet X (fil.sub a0)) := ⟨fun a b => by
      have hcl : IsClopen ({a} : Set (fixedPointSet X (fil.sub a0))) :=
        ⟨isClosed_discrete _, isOpen_discrete _⟩
      rcases isClopen_iff.mp hcl with h0 | h1
      · exact (Set.notMem_empty a (h0 ▸ Set.mem_singleton a)).elim
      · exact (Set.mem_singleton_iff.mp (h1 ▸ Set.mem_univ b)).symm⟩
    exact Subsingleton.elim u v
  have hall : ∀ a : Om1, x0 ∈ fixedPointSet X (fil.sub a) := fun a => by
    have ha_contr : ContractibleSpace (fixedPointSet X (fil.sub a)) :=
      hcl.1 _ (mem_cnt.mpr (fil.cnt a))
    obtain ⟨xa, hxa⟩ := (inferInstance : Nonempty (fixedPointSet X (fil.sub a)))
    have hxa0 : xa ∈ fixedPointSet X (fil.sub a0) :=
      fun g hg => hxa g (fil.mono (by rw [om1_le_iff, om1Val_mk]; exact zero_le) hg)
    have heq : xa = x0 := congrArg Subtype.val (hsub0.elim ⟨xa, hxa0⟩ ⟨x0, hx0⟩)
    exact heq ▸ hxa
  have hcnt := fixed_set_countable_of_top_empty fil (hcl.2 ⊤ htop_not) x0
  have huniv : {a : Om1 | x0 ∈ fixedPointSet X (fil.sub a)} = Set.univ :=
    Set.eq_univ_of_forall hall
  exact uncountable_Om1_univ (huniv ▸ hcnt)

private noncomputable def disk1OfReal (t : ℝ) (ht : |t| ≤ 1) : EuclideanDisk 1 :=
  ⟨EuclideanSpace.single 0 t, by
    rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs]
    exact ht⟩

private noncomputable def sphere1Neg : EuclideanSphere 1 :=
  ⟨EuclideanSpace.single 0 (-1), by
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs]
    norm_num⟩

private noncomputable def sphere1Pos : EuclideanSphere 1 :=
  ⟨EuclideanSpace.single 0 1, by
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs]
    norm_num⟩

private lemma disk1_coord_norm (d : EuclideanDisk 1) : ‖d.1‖ = |d.1 0| := by
  have heq : d.1 = EuclideanSpace.single 0 (d.1 0) := by
    ext i; fin_cases i; simp
  conv_lhs => rw [heq]
  rw [PiLp.norm_single, Real.norm_eq_abs]

private lemma disk1_boundary_cases (d : EuclideanDisk 1) (hd : d ∉ openEuclideanDisk 1) :
    d = sphereToDisk sphere1Neg ∨ d = sphereToDisk sphere1Pos := by
  have hge : 1 ≤ ‖d.1‖ := not_lt.mp hd
  have hle : ‖d.1‖ ≤ 1 := mem_closedBall_zero_iff.mp d.2
  have habs : |d.1 0| = 1 := by rw [← disk1_coord_norm]; exact le_antisymm hle hge
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with hpos | hneg
  · right; apply Subtype.ext; ext i; fin_cases i; simpa [sphereToDisk, sphere1Pos] using hpos
  · left; apply Subtype.ext; ext i; fin_cases i; simpa [sphereToDisk, sphere1Neg] using hneg

private lemma circle_exp_eq_iff (a b : ℝ) :
    Circle.exp a = Circle.exp b ↔ ∃ k : ℤ, a - b = k * (2 * Real.pi) := by
  rw [← Circle.coe_inj, Circle.coe_exp, Circle.coe_exp, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    simp [Complex.mul_im, Complex.ofReal_im] at him
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    apply Complex.ext
    · simp
    · simp; linarith

private lemma int_valued_const {Y : Type} [TopologicalSpace Y] [PreconnectedSpace Y]
    (f : Y → ℝ) (hf : Continuous f) (hint : ∀ y, ∃ k : ℤ, f y = k) (y₁ y₂ : Y) :
    f y₁ = f y₂ := by
  choose kOf hkOf using hint
  have hk_cont : Continuous kOf := by
    rw [continuous_discrete_rng]
    intro n
    have heq : kOf ⁻¹' {n} = f ⁻¹' Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 1) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioo, hkOf y]
      norm_cast
      omega
    rw [heq]
    exact isOpen_Ioo.preimage hf
  have hkeq : kOf y₁ = kOf y₂ := isPreconnected_univ.constant hk_cont.continuousOn trivial trivial
  rw [hkOf y₁, hkOf y₂, hkeq]

private lemma loop_lift_eq_of_contractible {X : Type} [TopologicalSpace X] [ContractibleSpace X]
    (p : X → Circle) (hp : Continuous p) (α : unitInterval → X) (hα : Continuous α)
    (hloop : α 0 = α 1) (L : C(unitInterval, ℝ))
    (hL : ∀ t : unitInterval, p (α t) = Circle.exp (L t)) :
    L 1 = L 0 := by
  obtain ⟨x0, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic X).mp inferInstance
  let K : C(unitInterval × unitInterval, Circle) :=
    ⟨fun q => p (H (q.1, α q.2)), hp.comp (H.continuous.comp (continuous_id.prodMap hα))⟩
  have hK0 : ∀ t : unitInterval, K (0, t) = Circle.exp (L t) := fun t => by
    change p (H (0, α t)) = Circle.exp (L t)
    rw [H.apply_zero]
    exact hL t
  let Klift := Circle.isCoveringMap_exp.liftHomotopy K L hK0
  have hproj : ∀ q, Circle.exp (Klift q) = K q := fun q =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts K L hK0) q
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hdiff : ∀ s : unitInterval, ∃ k : ℤ, (Klift (s, 1) - Klift (s, 0)) / (2 * Real.pi) = k :=
    fun s => by
      have heq : Circle.exp (Klift (s, 1)) = Circle.exp (Klift (s, 0)) := by
        rw [hproj, hproj]; change p (H (s, α 1)) = p (H (s, α 0)); rw [hloop]
      obtain ⟨k, hk⟩ := (circle_exp_eq_iff _ _).mp heq
      exact ⟨k, (div_eq_iff hpi).mpr hk⟩
  have h01 : (Klift (0, 1) - Klift (0, 0)) / (2 * Real.pi) =
      (Klift (1, 1) - Klift (1, 0)) / (2 * Real.pi) :=
    int_valued_const (fun s => (Klift (s, 1) - Klift (s, 0)) / (2 * Real.pi))
      (((Klift.continuous.comp (continuous_id.prodMk continuous_const)).sub
        (Klift.continuous.comp (continuous_id.prodMk continuous_const))).div_const _)
      hdiff 0 1
  have htop : ∀ t : unitInterval, ∃ k : ℤ, (Klift (1, t) - Klift (1, 0)) / (2 * Real.pi) = k :=
    fun t => by
      have heq : Circle.exp (Klift (1, t)) = Circle.exp (Klift (1, 0)) := by
        rw [hproj, hproj]
        change p (H (1, α t)) = p (H (1, α 0))
        rw [H.apply_one, H.apply_one]; rfl
      obtain ⟨k, hk⟩ := (circle_exp_eq_iff _ _).mp heq
      exact ⟨k, (div_eq_iff hpi).mpr hk⟩
  have h11 : (Klift (1, 1) - Klift (1, 0)) / (2 * Real.pi) =
      (Klift (1, 0) - Klift (1, 0)) / (2 * Real.pi) :=
    int_valued_const (fun t => (Klift (1, t) - Klift (1, 0)) / (2 * Real.pi))
      (((Klift.continuous.comp (continuous_const.prodMk continuous_id)).sub
        continuous_const).div_const _)
      htop 1 0
  have hK0_eq : ∀ t : unitInterval, Klift (0, t) = L t :=
    Circle.isCoveringMap_exp.liftHomotopy_zero K L hK0
  rw [h11, sub_self, zero_div, hK0_eq 1, hK0_eq 0, div_eq_zero_iff] at h01
  rcases h01 with hsub | hbad
  · linarith
  · exact (hpi hbad).elim

private def graphWalk {V E : Type} (ep0 ep1 : E → V) : V → V → List (E × Bool) → Prop
  | u, w, [] => u = w
  | u, w, s :: tl => (if s.2 then ep0 s.1 else ep1 s.1) = u ∧
      graphWalk ep0 ep1 (if s.2 then ep1 s.1 else ep0 s.1) w tl

private lemma disk1_single_cont {α : Type} [TopologicalSpace α] (f : α → ℝ) (hf : Continuous f)
    (hb : ∀ a, |f a| ≤ 1) : Continuous (fun a => disk1OfReal (f a) (hb a)) := by
  refine Continuous.subtype_mk ?_ _
  have heq : (fun a => EuclideanSpace.single (0 : Fin 1) (f a)) =
      fun a => (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => f a) := by
    ext a i; fin_cases i; simp [EuclideanSpace.single]
  rw [heq]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).symm.continuous.comp
    (continuous_pi fun _ => hf)

private lemma not_classifying_dim1_of_aleph1 {G : Type} [Group G] (hG : #G = aleph 1)
    (X : Type) [TopologicalSpace X] [MulAction G X] (cw : GCWComplex G X)
    (hd : cw.HasDimLE 1) (hcl : IsClassifyingGCWSpace G (inducedFamily cntClass G) X) :
    False := by
  classical
  let F := inducedFamily cntClass G
  let fil := mkAleph1Filtration G hG
  have htop_not : (⊤ : Subgroup G) ∉ F := fun hcnt => by
    have : Countable (⊤ : Subgroup G) := mem_cnt.mp hcnt
    have hcntG : Countable G := Subgroup.topEquiv.toEquiv.surjective.countable
    exact not_le_of_gt aleph0_lt_aleph1 (hG ▸ mk_le_aleph0_iff.mpr hcntG)
  have hbot_mem : (⊥ : Subgroup G) ∈ F := mem_cnt.mpr inferInstance
  have hX_contr : ContractibleSpace X := by
    have : ContractibleSpace (fixedPointSet X ⊥) := hcl.1 ⊥ hbot_mem
    have huniv : ∀ x : X, x ∈ fixedPointSet X (⊥ : Subgroup G) := fun x g hg => by
      rw [Subgroup.mem_bot.mp hg, one_smul]
    let e : fixedPointSet X (⊥ : Subgroup G) ≃ₜ X :=
      { toFun := Subtype.val
        invFun := fun x => ⟨x, huniv x⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_subtype_val
        continuous_invFun := continuous_induced_rng.mpr continuous_id }
    exact e.symm.contractibleSpace
  have hskel2 : cw.skel 2 = Set.univ := skel_univ_of_hasDimLE cw hd
  let V := cw.skel 1
  let E := Σ i : cw.cell 1, G ⧸ cw.stab 1 i
  let ep0 : E → V := fun e => cw.attach 1 e.1 e.2 sphere1Neg
  let ep1 : E → V := fun e => cw.attach 1 e.1 e.2 sphere1Pos
  let ch1 : E → EuclideanDisk 1 → X := fun e d => (cw.charMap 1 e.1 e.2 d).1
  have hch1_cont : ∀ e : E, Continuous (ch1 e) := fun e =>
    continuous_subtype_val.comp (cw.charMap_continuous 1 e.1 e.2)
  have hch1_neg : ∀ e : E, ch1 e (sphereToDisk sphere1Neg) = (ep0 e).1 := fun e =>
    cw.charMap_boundary 1 e.1 e.2 sphere1Neg
  have hch1_pos : ∀ e : E, ch1 e (sphereToDisk sphere1Pos) = (ep1 e).1 := fun e =>
    cw.charMap_boundary 1 e.1 e.2 sphere1Pos
  have hpush : ∀ {Z : Type} [TopologicalSpace Z] (fV : V → Z) (fE : E → EuclideanDisk 1 → Z),
      (∀ e : E, Continuous (fE e)) →
      (∀ e : E, fE e (sphereToDisk sphere1Neg) = fV (ep0 e)) →
      (∀ e : E, fE e (sphereToDisk sphere1Pos) = fV (ep1 e)) →
      ∃ f : X → Z, Continuous f ∧ (∀ v : V, f v.1 = fV v) ∧
        (∀ (e : E) (d : EuclideanDisk 1), f (ch1 e d) = fE e d) := by
    intro Z _ fV fE hcont hb0 hb1
    have hcell : ∀ x : X, x ∉ cw.skel 1 →
        ∃ (e : E) (d : EuclideanDisk 1), d ∈ openEuclideanDisk 1 ∧ ch1 e d = x := fun x hx => by
      rcases cw.skel_succ_cover 1 ⟨x, hskel2 ▸ Set.mem_univ x⟩ with h1 | ⟨i, c, d, hd', heq⟩
      · exact (hx h1).elim
      · exact ⟨⟨i, c⟩, d, hd', congrArg Subtype.val heq⟩
    let f : X → Z := fun x =>
      if hx : x ∈ cw.skel 1 then fV ⟨x, hx⟩
      else fE (hcell x hx).choose (hcell x hx).choose_spec.choose
    have hfV : ∀ v : V, f v.1 = fV v := fun v => dif_pos v.2
    have hfE : ∀ (e : E) (d : EuclideanDisk 1), f (ch1 e d) = fE e d := fun e d => by
      by_cases hdo : d ∈ openEuclideanDisk 1
      · have hnot : ch1 e d ∉ cw.skel 1 := cw.openCell_disjoint_skel 1 e.1 e.2 hdo
        simp only [f, dif_neg hnot]
        let e' := (hcell (ch1 e d) hnot).choose
        let d' := (hcell (ch1 e d) hnot).choose_spec.choose
        obtain ⟨hd'o, heq'⟩ := (hcell (ch1 e d) hnot).choose_spec.choose_spec
        obtain ⟨hi, hc, hd_eq⟩ := cw.openCell_injective 1 hd'o hdo heq'
        have haux : ∀ {i1 i2 : cw.cell 1} (c1 : G ⧸ cw.stab 1 i1) (c2 : G ⧸ cw.stab 1 i2)
            (h : i1 = i2), h ▸ c1 = c2 → (⟨i1, c1⟩ : E) = ⟨i2, c2⟩ := by
          rintro i1 _ c1 c2 rfl rfl; rfl
        have hee : e' = e := haux e'.2 e.2 hi hc
        change fE e' d' = fE e d
        exact congrArg₂ fE hee hd_eq
      · rcases disk1_boundary_cases d hdo with rfl | rfl
        · rw [hch1_neg, hfV, hb0]
        · rw [hch1_pos, hfV, hb1]
    refine ⟨f, continuous_def.mpr fun U hU => ?_, hfV, hfE⟩
    refine isOpen_of_skel_hasDimLE cw hd _ ((cw.skel_succ_isOpen 1 _).mpr ⟨skel1_discrete cw _,
      ?_⟩)
    intro i c
    have hpre : cw.charMap 1 i c ⁻¹' ((Subtype.val : cw.skel 2 → X) ⁻¹' (f ⁻¹' U)) =
        fE ⟨i, c⟩ ⁻¹' U := by
      ext d; simp [ch1, hfE ⟨i, c⟩ d]
    rw [hpre]
    exact hU.preimage (hcont ⟨i, c⟩)
  let srcS : E × Bool → V := fun s => if s.2 then ep0 s.1 else ep1 s.1
  let dstS : E × Bool → V := fun s => if s.2 then ep1 s.1 else ep0 s.1
  let flipS : E × Bool → E × Bool := fun s => (s.1, !s.2)
  let validW : V → V → List (E × Bool) → Prop := graphWalk ep0 ep1
  have validW_append : ∀ {u v w : V} {L₁ L₂ : List (E × Bool)},
      validW u v L₁ → validW v w L₂ → validW u w (L₁ ++ L₂) := by
    intro u v w L₁
    induction L₁ generalizing u with
    | nil => intro _ h1 h2; subst h1; exact h2
    | cons s tl ih => intro _ ⟨hs, htl⟩ h2; exact ⟨hs, ih htl h2⟩
  have validW_split : ∀ {u w : V} {L₁ L₂ : List (E × Bool)},
      validW u w (L₁ ++ L₂) → ∃ v : V, validW u v L₁ ∧ validW v w L₂ := by
    intro u w L₁
    induction L₁ generalizing u with
    | nil => intro _ h; exact ⟨u, rfl, h⟩
    | cons s tl ih =>
      intro _ ⟨hs, htl⟩
      obtain ⟨v, h1, h2⟩ := ih htl
      exact ⟨v, ⟨hs, h1⟩, h2⟩
  let revW : List (E × Bool) → List (E × Bool) := fun L => L.reverse.map flipS
  have validW_rev : ∀ {u w : V} {L : List (E × Bool)},
      validW u w L → validW w u (revW L) := by
    intro u w L
    induction L generalizing u with
    | nil => intro h; exact h.symm
    | cons s tl ih =>
      intro ⟨hs, htl⟩
      simp only [revW, List.reverse_cons, List.map_append, List.map_singleton]
      refine validW_append (ih htl) ⟨?_, ?_⟩
      · rcases s with ⟨es, bs⟩; cases bs <;> simp [flipS]
      · rcases s with ⟨es, bs⟩; cases bs <;> (simp [flipS] at hs ⊢; exact hs)
  let noBack : List (E × Bool) → Prop := List.IsChain (fun s₁ s₂ => s₂ ≠ flipS s₁)
  have noBack_rev : ∀ {L : List (E × Bool)}, noBack L → noBack (revW L) := by
    intro L hL
    have hmap : List.IsChain (fun a b => b ≠ flipS a) (L.reverse.map flipS) := by
      rw [List.isChain_map, List.isChain_reverse]
      refine hL.imp fun a b hab hbad => hab ?_
      rcases a with ⟨ea, ba⟩; rcases b with ⟨eb, bb⟩
      cases ba <;> cases bb <;> simp [flipS] at hbad ⊢ <;> exact hbad.symm
    exact hmap
  have walk_path : ∀ {u w : V} (L : List (E × Bool)), validW u w L →
      (p : X → Circle) → (∀ s ∈ L, ∀ d, p (ch1 s.1 d) = 1) → (∀ v : V, p v.1 = 1) →
      ∃ γ : Path u.1 w.1, ∀ t, p (γ t) = 1 := by
    intro u w L
    induction L generalizing u with
    | nil =>
      intro h p _ hpV
      subst h
      exact ⟨Path.refl u.1, fun _ => hpV u⟩
    | cons s tl ih =>
      intro ⟨hs, htl⟩ p hpE hpV
      obtain ⟨γ2, hγ2⟩ := ih htl p (fun r hr => hpE r (List.mem_cons_of_mem s hr)) hpV
      let stepFn : unitInterval → EuclideanDisk 1 := fun t =>
        if s.2 then disk1OfReal (2 * (t : ℝ) - 1) (abs_le.mpr ⟨by linarith [t.2.1],
          by linarith [t.2.2]⟩)
        else disk1OfReal (1 - 2 * (t : ℝ)) (abs_le.mpr ⟨by linarith [t.2.2],
          by linarith [t.2.1]⟩)
      have hstep_cont : Continuous stepFn := by
        cases hb : s.2
        · have hfn : stepFn = fun t : unitInterval =>
              disk1OfReal (1 - 2 * (t : ℝ)) (abs_le.mpr ⟨by linarith [t.2.2],
                by linarith [t.2.1]⟩) := funext fun t => by dsimp only [stepFn]; rw [hb]; rfl
          rw [hfn]
          exact disk1_single_cont _
            (continuous_const.sub (continuous_const.mul continuous_subtype_val)) _
        · have hfn : stepFn = fun t : unitInterval =>
              disk1OfReal (2 * (t : ℝ) - 1) (abs_le.mpr ⟨by linarith [t.2.1],
                by linarith [t.2.2]⟩) := funext fun t => by dsimp only [stepFn]; rw [hb]; rfl
          rw [hfn]
          exact disk1_single_cont _
            ((continuous_const.mul continuous_subtype_val).sub continuous_const) _
      have h0_eq : ch1 s.1 (stepFn 0) = u.1 := by
        rw [← hs]
        by_cases hb : s.2
        · have hd : stepFn 0 = sphereToDisk sphere1Neg := by
            apply Subtype.ext; ext i; fin_cases i
            simp [stepFn, hb, disk1OfReal, sphereToDisk, sphere1Neg]; try norm_num
          rw [hd, hch1_neg]; simp [hb]
        · have hd : stepFn 0 = sphereToDisk sphere1Pos := by
            apply Subtype.ext; ext i; fin_cases i
            simp [stepFn, hb, disk1OfReal, sphereToDisk, sphere1Pos]; try norm_num
          rw [hd, hch1_pos]; simp [hb]
      have h1_eq : ch1 s.1 (stepFn 1) = (dstS s).1 := by
        by_cases hb : s.2
        · have hd : stepFn 1 = sphereToDisk sphere1Pos := by
            apply Subtype.ext; ext i; fin_cases i
            simp [stepFn, hb, disk1OfReal, sphereToDisk, sphere1Pos]; try norm_num
          rw [hd, hch1_pos]; simp [dstS, hb]
        · have hd : stepFn 1 = sphereToDisk sphere1Neg := by
            apply Subtype.ext; ext i; fin_cases i
            simp [stepFn, hb, disk1OfReal, sphereToDisk, sphere1Neg]; try norm_num
          rw [hd, hch1_neg]; simp [dstS, hb]
      let γ1 : Path u.1 (dstS s).1 :=
        { toContinuousMap := ⟨fun t => ch1 s.1 (stepFn t), (hch1_cont s.1).comp hstep_cont⟩
          source' := h0_eq
          target' := h1_eq }
      refine ⟨γ1.trans γ2, fun t => ?_⟩
      rw [Path.trans_apply]
      split_ifs
      · exact hpE s (List.mem_cons_self ..) _
      · exact hγ2 _
  have no_simple_loop : ∀ (e0 : E) (tl : List (E × Bool)) (u : V),
      validW u u ((e0, true) :: tl) → (∀ s ∈ tl, s.1 ≠ e0) → False := by
    intro e0 tl u ⟨hsrc, htl⟩ havoid
    let fE : E → EuclideanDisk 1 → Circle := fun e d =>
      if e = e0 then Circle.exp (Real.pi * (d.1 0 + 1)) else 1
    have hfE_cont : ∀ e : E, Continuous (fE e) := fun e => by
      by_cases he : e = e0
      · simp only [fE, if_pos he]
        exact Circle.exp.continuous.comp (continuous_const.mul
          ((((continuous_apply (0 : Fin 1)).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 =>
            ℝ)).continuous).comp continuous_subtype_val).add continuous_const))
      · simp only [fE, if_neg he]; exact continuous_const
    obtain ⟨p, hp_cont, hpV, hpE⟩ := hpush (fun _ => (1 : Circle)) fE hfE_cont
      (fun e => by
        by_cases he : e = e0
        · simp [fE, he, sphereToDisk, sphere1Neg]
        · simp [fE, he])
      (fun e => by
        by_cases he : e = e0
        · simp only [fE, if_pos he, sphereToDisk, sphere1Pos, PiLp.single_apply,
            if_true]
          exact ((circle_exp_eq_iff _ 0).mpr ⟨1, by push_cast; ring⟩).trans Circle.exp_zero
        · simp [fE, he])
    obtain ⟨γ2, hγ2⟩ := walk_path tl htl p
      (fun s hs d => by rw [hpE]; simp [fE, havoid s hs]) hpV
    let dFn : unitInterval → EuclideanDisk 1 := fun t =>
      disk1OfReal (2 * (t : ℝ) - 1) (abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩)
    let γ1 : Path u.1 (ep1 e0).1 :=
      { toContinuousMap := ⟨fun t => ch1 e0 (dFn t), (hch1_cont e0).comp
          (disk1_single_cont _ ((continuous_const.mul continuous_subtype_val).sub continuous_const)
            _)⟩
        source' := by
          have hd : dFn 0 = sphereToDisk sphere1Neg := by
            apply Subtype.ext; ext i; fin_cases i; simp [dFn, disk1OfReal, sphereToDisk,
              sphere1Neg]
          change ch1 e0 (dFn 0) = u.1; rw [hd, hch1_neg]; exact congrArg Subtype.val hsrc
        target' := by
          have hd : dFn 1 = sphereToDisk sphere1Pos := by
            apply Subtype.ext; ext i; fin_cases i; simp [dFn, disk1OfReal, sphereToDisk,
              sphere1Pos]; norm_num
          change ch1 e0 (dFn 1) = (ep1 e0).1; rw [hd, hch1_pos] }
    let α := γ1.trans (show Path (ep1 e0).1 u.1 from γ2)
    let L : C(unitInterval, ℝ) :=
      ⟨fun t => if (t : ℝ) ≤ 1 / 2 then 4 * Real.pi * (t : ℝ) else 2 * Real.pi,
        Continuous.if_le (continuous_const.mul continuous_subtype_val) continuous_const
          continuous_subtype_val continuous_const
          (fun _ ht => by rw [ht]; ring)⟩
    have hL : ∀ t : unitInterval, p (α t) = Circle.exp (L t) := fun t => by
      change p ((γ1.trans γ2) t) = Circle.exp _
      rw [Path.trans_apply]
      split_ifs with ht
      · change p (ch1 e0 (dFn ⟨2 * (t : ℝ), _⟩)) = Circle.exp (L t)
        rw [hpE]
        simp only [fE, if_true, dFn, disk1OfReal, PiLp.single_apply]
        have hl : L t = 4 * Real.pi * (t : ℝ) := if_pos ht
        rw [hl]; congr 1
        change (Real.pi * (2 * (2 * (t : ℝ)) - 1 + 1) : ℝ) = 4 * Real.pi * (t : ℝ); ring
      · rw [hγ2]
        have hLt : L t = 2 * Real.pi := if_neg ht
        rw [hLt]
        exact (((circle_exp_eq_iff _ 0).mpr ⟨1, by push_cast; ring⟩).trans Circle.exp_zero).symm
    have heq := loop_lift_eq_of_contractible p hp_cont α α.continuous
      (α.source.trans α.target.symm) L hL
    have hL1 : L 1 = 2 * Real.pi := if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2))
    have hL0 : L 0 = 0 := by
      change (if (0 : ℝ) ≤ 1 / 2 then (4 * Real.pi * 0 : ℝ) else _) = _; norm_num
    rw [hL1, hL0] at heq
    linarith [Real.pi_pos]
  have no_reduced_loop : ∀ (n : ℕ) (L : List (E × Bool)) (u : V),
      L.length = n → L ≠ [] → validW u u L → noBack L → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro L u hlen hne hval hnb
      cases L with
      | nil => exact hne rfl
      | cons s tl =>
        have htl_avoid : ∀ r ∈ tl, r.1 ≠ s.1 := by
          intro r hr heq
          obtain ⟨p, q, rfl⟩ := List.append_of_mem hr
          obtain ⟨v, hp, hq⟩ := validW_split hval.2
          have hr_eq : r = s ∨ r = flipS s := by
            have hr1 : r.1 = s.1 := heq
            by_cases hr2 : r.2 = s.2
            · exact Or.inl (Prod.ext hr1 hr2)
            · refine Or.inr (Prod.ext hr1 ?_)
              cases hb1 : r.2 <;> cases hb2 : s.2
              · exact (hr2 (hb1.trans hb2.symm)).elim
              · simp only [flipS, hb2, Bool.not_true]
              · simp only [flipS, hb2, Bool.not_false]
              · exact (hr2 (hb1.trans hb2.symm)).elim
          rcases hr_eq with hr_s | hr_fs
          · rw [hr_s] at hq hnb hlen
            cases q with
            | nil =>
              have huv : dstS s = u := hq.2
              have h1 : validW u u [s] := ⟨hval.1, huv⟩
              have hlt : 1 < n := by simp [← hlen]
              exact ih 1 hlt [s] u rfl (List.cons_ne_nil _ _) h1 (List.isChain_singleton s)
            | cons _ q' =>
              have hvu : v = u := hq.1.symm.trans hval.1
              have hlt : (s :: p).length < n := by simp [← hlen]
              have hnb' : noBack (s :: p) :=
                (List.isChain_append.mp (show List.IsChain _ ((s :: p) ++ (s :: _ :: q')) from
                  hnb)).1
              exact ih _ hlt (s :: p) u rfl (List.cons_ne_nil _ _) ⟨hval.1, hvu ▸ hp⟩ hnb'
          · rw [hr_fs] at hq hnb hlen
            cases p with
            | nil =>
              exact (List.isChain_cons_cons.mp hnb).1 rfl
            | cons a p' =>
              have hsrc_f : srcS (flipS s) = dstS s := by
                rcases s with ⟨_, b⟩; cases b <;> simp [flipS, srcS, dstS]
              have hveq : v = dstS s := hq.1.symm.trans hsrc_f
              subst hveq
              have hlt : (a :: p').length < n := by simp [← hlen]
              have hnb1 := (List.isChain_append.mp
                (show List.IsChain _ ((s :: a :: p') ++ (flipS s :: q)) from hnb)).1
              exact ih _ hlt (a :: p') (dstS s) rfl (List.cons_ne_nil _ _) hp
                ((List.isChain_cons_cons.mp hnb1).2)
        rcases s with ⟨e0, b0⟩
        cases b0
        · have hrev : validW u u (revW ((e0, false) :: tl)) := validW_rev hval
          have hrev_eq : revW ((e0, false) :: tl) = revW tl ++ [(e0, true)] := by
            simp [revW, flipS]
          rw [hrev_eq] at hrev
          obtain ⟨v, h1, h2⟩ := validW_split hrev
          have hrot : validW v v ((e0, true) :: revW tl) := ⟨h2.1, h2.2.symm ▸ h1⟩
          refine no_simple_loop e0 (revW tl) v hrot fun r hr => ?_
          simp only [revW, List.mem_map, List.mem_reverse] at hr
          obtain ⟨r0, hr0, rfl⟩ := hr
          exact htl_avoid r0 hr0
        · exact no_simple_loop e0 tl u hval htl_avoid
  let reduceStep : E × Bool → List (E × Bool) → List (E × Bool)
    | s, [] => [s]
    | s, t :: rest => if t = flipS s then rest else s :: t :: rest
  let reduceW : List (E × Bool) → List (E × Bool) := List.foldr reduceStep []
  have reduceW_spec : ∀ {u w : V} (L : List (E × Bool)), validW u w L →
      validW u w (reduceW L) ∧ noBack (reduceW L) ∧
      ∀ s ∈ reduceW L, s ∈ L := by
    intro u w L
    induction L generalizing u with
    | nil => intro h; exact ⟨h, List.isChain_nil, fun _ h => h⟩
    | cons s tl ih =>
      intro ⟨hs, htl⟩
      obtain ⟨hv, hnb, hsub⟩ := ih htl
      change validW u w (reduceStep s (reduceW tl)) ∧ noBack (reduceStep s (reduceW tl)) ∧
        ∀ r ∈ reduceStep s (reduceW tl), r ∈ s :: tl
      cases heq : reduceW tl with
      | nil =>
        rw [heq] at hv
        exact ⟨⟨hs, hv⟩, List.isChain_singleton s,
          fun r hr => (List.mem_singleton.mp hr).symm ▸ List.mem_cons_self ..⟩
      | cons t rest =>
        rw [heq] at hv hnb
        by_cases htf : t = flipS s
        · simp only [reduceStep, if_pos htf]
          have hdst_t : dstS t = u := by
            rw [htf, ← hs]; rcases s with ⟨_, b⟩; cases b <;> simp [flipS, dstS]
          exact ⟨hdst_t ▸ hv.2, hnb.tail,
            fun r hr => List.mem_cons_of_mem s (hsub r (heq.symm ▸ List.mem_cons_of_mem t hr))⟩
        · simp only [reduceStep, if_neg htf]
          refine ⟨⟨hs, hv⟩, List.isChain_cons_cons.mpr ⟨htf, hnb⟩, fun r hr => ?_⟩
          rcases List.mem_cons.mp hr with rfl | hmem
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem s (hsub r (heq.symm ▸ hmem))
  have exists_reduced : ∀ u w : V, ∃ L : List (E × Bool), validW u w L ∧ noBack L := by
    intro u w
    let C : Set V := {z | ∃ L, validW u z L}
    have hedge : ∀ e : E, ep0 e ∈ C ↔ ep1 e ∈ C := fun e =>
      ⟨fun ⟨L, hL⟩ => ⟨L ++ [(e, true)], validW_append hL ⟨rfl, rfl⟩⟩,
       fun ⟨L, hL⟩ => ⟨L ++ [(e, false)], validW_append hL ⟨rfl, rfl⟩⟩⟩
    obtain ⟨q, hq_cont, hqV, hqE⟩ := hpush
      (fun z : V => if z ∈ C then (0 : ℝ) else 1)
      (fun e _ => if ep0 e ∈ C then (0 : ℝ) else 1)
      (fun _ => continuous_const)
      (fun _ => rfl)
      (fun e => by simp [hedge e])
    have huC : u ∈ C := ⟨[], rfl⟩
    by_contra hw
    have hnotC : w ∉ C := fun ⟨L, hL⟩ =>
      hw ⟨reduceW L, (reduceW_spec L hL).1, (reduceW_spec L hL).2.1⟩
    obtain ⟨γ⟩ := PathConnectedSpace.joined u.1 w.1
    have hγ0 : γ 0 = u.1 := γ.source; have hγ1 : γ 1 = w.1 := γ.target
    have h0 : q (γ 0) = 0 := by rw [hγ0, hqV]; exact if_pos huC
    have h1 : q (γ 1) = 1 := by rw [hγ1, hqV]; exact if_neg hnotC
    have hmid : (1 / 2 : ℝ) ∈ (q ∘ γ) '' Set.univ :=
      isPreconnected_univ.intermediate_value (Set.mem_univ 0) (Set.mem_univ 1)
        (hq_cont.comp γ.continuous).continuousOn ⟨by rw [Function.comp_apply, h0]; norm_num,
          by rw [Function.comp_apply, h1]; norm_num⟩
    obtain ⟨t, _, ht⟩ := hmid
    rcases cw.skel_succ_cover 1 ⟨γ t, hskel2 ▸ Set.mem_univ _⟩ with hv1 | ⟨i, c, d, _, heq⟩
    · have := hqV ⟨γ t, hv1⟩
      dsimp at ht; rw [this] at ht; split_ifs at ht <;> norm_num at ht
    · have hval : γ t = ch1 ⟨i, c⟩ d := (congrArg Subtype.val heq).symm
      dsimp at ht
      rw [hval, hqE] at ht; split_ifs at ht <;> norm_num at ht
  have unique_reduced : ∀ {u w : V} {L₁ L₂ : List (E × Bool)},
      validW u w L₁ → noBack L₁ → validW u w L₂ → noBack L₂ → L₁ = L₂ := by
    intro u w L₁
    induction L₁ generalizing u with
    | nil =>
      intro L₂ h1 _ h2 hnb2
      subst h1
      by_cases hne : L₂ = []
      · exact hne.symm
      · exact (no_reduced_loop L₂.length L₂ u rfl hne h2 hnb2).elim
    | cons s₁ tl₁ ih =>
      intro L₂ ⟨hs1, htl1⟩ hnb1 h2 hnb2
      cases L₂ with
      | nil =>
        subst h2
        exact (no_reduced_loop (s₁ :: tl₁).length (s₁ :: tl₁) u rfl (List.cons_ne_nil _ _)
          ⟨hs1, htl1⟩ hnb1).elim
      | cons s₂ tl₂ =>
        by_cases hs : s₁ = s₂
        · subst hs
          exact congrArg (s₁ :: ·) (ih htl1 hnb1.tail h2.2 hnb2.tail)
        · exfalso
          let loop := revW (s₁ :: tl₁) ++ (s₂ :: tl₂)
          have hvl : validW w w loop := validW_append (validW_rev ⟨hs1, htl1⟩) h2
          have hnbl : noBack loop := by
            refine List.IsChain.append (noBack_rev hnb1) hnb2 fun x hx y hy => ?_
            have hx' : x = flipS s₁ := by
              have hx0 : (revW (s₁ :: tl₁)).getLast? = some (flipS s₁) := by simp [revW]
              rw [hx0] at hx; exact Option.some.inj hx.symm
            have hy' : y = s₂ := Option.some.inj hy.symm
            rw [hx', hy']
            intro hbad
            apply hs
            rcases s₁ with ⟨e1, b1⟩; rcases s₂ with ⟨e2, b2⟩
            cases b1 <;> cases b2 <;> simp [flipS] at hbad ⊢ <;> exact hbad.symm
          exact no_reduced_loop loop.length loop w rfl (by simp [loop]) hvl hnbl
  have fixed_walk : ∀ {H : Subgroup G}, H ∈ F → ∀ {u w : V},
      u.1 ∈ fixedPointSet X H → w.1 ∈ fixedPointSet X H →
      ∀ {L : List (E × Bool)}, validW u w L → noBack L →
      ∀ s ∈ L, (srcS s).1 ∈ fixedPointSet X H := by
    intro H hHF u w hu hw L hL hnb s hs
    have he_fix : ∀ h ∈ H, h • s.1.2 = s.1.2 := by
      by_contra hnot
      push Not at hnot
      obtain ⟨h0, hh0, hne_c⟩ := hnot
      let eStar := s.1
      let A : Set V := {z | ∃ L', validW u z L' ∧ ∀ r ∈ L', r.1 ≠ eStar}
      have huA : u ∈ A := ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim⟩
      have hwA : w ∉ A := by
        rintro ⟨L', hL', hav⟩
        obtain ⟨hvr, hnbr, hsubr⟩ := reduceW_spec L' hL'
        have heq := unique_reduced hL hnb hvr hnbr
        exact hav s (hsubr s (heq ▸ hs)) rfl
      have hedgeA : ∀ e : E, e ≠ eStar → (ep0 e ∈ A ↔ ep1 e ∈ A) := fun e he =>
        ⟨fun ⟨L', hL', hav⟩ => ⟨L' ++ [(e, true)], validW_append hL' ⟨rfl, rfl⟩,
          fun r hr => (List.mem_append.mp hr).elim (hav r)
            (fun h => List.mem_singleton.mp h ▸ he)⟩,
         fun ⟨L', hL', hav⟩ => ⟨L' ++ [(e, false)], validW_append hL' ⟨rfl, rfl⟩,
          fun r hr => (List.mem_append.mp hr).elim (hav r)
            (fun h => List.mem_singleton.mp h ▸ he)⟩⟩
      let fV : V → ℝ := fun z => if z ∈ A then 0 else 1
      let fE : E → EuclideanDisk 1 → ℝ := fun e d =>
        ((1 - d.1 0) / 2) * fV (ep0 e) + ((1 + d.1 0) / 2) * fV (ep1 e)
      have hfE_cont : ∀ e : E, Continuous (fE e) := fun e => by
        dsimp only [fE]
        have hc : Continuous (fun d : EuclideanDisk 1 => d.1 0) :=
          ((continuous_apply (0 : Fin 1)).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 =>
            ℝ)).continuous).comp continuous_subtype_val
        exact (((continuous_const.sub hc).div_const _).mul continuous_const).add
          (((continuous_const.add hc).div_const _).mul continuous_const)
      obtain ⟨q, hq_cont, hqV, hqE⟩ := hpush fV fE hfE_cont
        (fun e => by simp [fE, sphereToDisk, sphere1Neg])
        (fun e => by simp [fE, sphereToDisk, sphere1Pos])
      have : ContractibleSpace (fixedPointSet X H) := hcl.1 H hHF
      obtain ⟨γ⟩ := PathConnectedSpace.joined
        (⟨u.1, hu⟩ : fixedPointSet X H) ⟨w.1, hw⟩
      have hq0 : q (γ 0).1 = 0 := by rw [show γ 0 = ⟨u.1, hu⟩ from γ.source, hqV]; exact if_pos huA
      have hq1 : q (γ 1).1 = 1 := by rw [show γ 1 = ⟨w.1, hw⟩ from γ.target, hqV]; exact if_neg hwA
      have hmemI : (1 / 2 : ℝ) ∈ Set.Icc (q (γ 0).1) (q (γ 1).1) :=
        ⟨by rw [hq0]; norm_num, by rw [hq1]; norm_num⟩
      obtain ⟨t, _, ht⟩ := isPreconnected_univ.intermediate_value (a := (0 : unitInterval))
        (b := (1 : unitInterval)) (Set.mem_univ 0) (Set.mem_univ 1)
        (f := fun t => q (γ t).1)
        (hq_cont.comp (continuous_subtype_val.comp γ.continuous)).continuousOn hmemI
      dsimp at ht
      rcases cw.skel_succ_cover 1 ⟨(γ t).1, hskel2 ▸ Set.mem_univ _⟩ with hv1 | ⟨i, c, d, hdo, heq⟩
      · rw [hqV ⟨(γ t).1, hv1⟩] at ht; simp only [fV] at ht; split_ifs at ht <;> norm_num at ht
      · have hxc : (γ t).1 = ch1 ⟨i, c⟩ d := (congrArg Subtype.val heq).symm
        by_cases he : (⟨i, c⟩ : E) = eStar
        · have hfix : h0 • ch1 eStar d = ch1 eStar d := by
            rw [← he, ← hxc]; exact (γ t).2 h0 hh0
          have hsm : h0 • ch1 eStar d = ch1 ⟨eStar.1, h0 • eStar.2⟩ d :=
            (cw.charMap_smul 1 eStar.1 h0 eStar.2 d).symm
          rw [hsm] at hfix
          obtain ⟨_, hc_eq, _⟩ := cw.openCell_injective 1 hdo hdo hfix
          exact hne_c hc_eq
        · rw [hxc, hqE] at ht
          have heqV : fV (ep0 ⟨i, c⟩) = fV (ep1 ⟨i, c⟩) := by simp [fV, hedgeA ⟨i, c⟩ he]
          have hsimp : fE ⟨i, c⟩ d = fV (ep0 ⟨i, c⟩) := by dsimp [fE]; rw [heqV]; ring
          rw [hsimp] at ht; simp only [fV] at ht; split_ifs at ht <;> norm_num at ht
    intro h hh
    by_cases hb : s.2
    · simp only [srcS, if_pos hb, ep0]
      rw [← cw.attach_smul 1 s.1.1 h s.1.2 sphere1Neg, he_fix h hh]
    · simp only [srcS, if_neg hb, ep1]
      rw [← cw.attach_smul 1 s.1.1 h s.1.2 sphere1Pos, he_fix h hh]
  have fixed_vert : ∀ a : Om1, ∃ v : V, v.1 ∈ fixedPointSet X (fil.sub a) := fun a => by
    have : ContractibleSpace (fixedPointSet X (fil.sub a)) := hcl.1 _ (fil.cnt a)
    obtain ⟨x, hx⟩ := (inferInstance : Nonempty (fixedPointSet X (fil.sub a)))
    rcases cw.skel_succ_cover 1 ⟨x, hskel2 ▸ Set.mem_univ x⟩ with hv1 | ⟨i, c, d, hdo, heq⟩
    · exact ⟨⟨x, hv1⟩, hx⟩
    · refine ⟨ep0 ⟨i, c⟩, fun h hh => ?_⟩
      have hfix : (cw.charMap 1 i (h • c) d).1 = (cw.charMap 1 i c d).1 := by
        rw [cw.charMap_smul, congrArg Subtype.val heq, hx h hh]
      obtain ⟨hi_eq, hc_eq, _⟩ := cw.openCell_injective 1 hdo hdo hfix
      cases hi_eq; dsimp only [ep0] at hc_eq ⊢
      have hcc : h • c = c := hc_eq
      have has := cw.attach_smul 1 i h c sphere1Neg
      rw [hcc] at has; exact has.symm
  choose vOf hvOf using fixed_vert
  let v0 : V := vOf (om1Mk 0 om1_pos)
  choose gOf hgOf_val hgOf_nb using fun a : Om1 => exists_reduced v0 (vOf a)
  obtain ⟨m, hS_unc⟩ := uncountable_nat_pigeonhole uncountable_Om1_univ (fun a => (gOf a).length)
  let S : Set Om1 := {a ∈ Set.univ | (gOf a).length = m}
  let vertAt : Om1 → ℕ → V := fun a k =>
    match (gOf a).drop k with
    | [] => vOf a
    | s :: _ => srcS s
  have hvert0 : ∀ a : Om1, vertAt a 0 = v0 := fun a => by
    dsimp only [vertAt, List.drop_zero]
    cases h : gOf a with
    | nil => have hv := hgOf_val a; rw [h] at hv; exact hv.symm
    | cons s _ => have hv := hgOf_val a; rw [h] at hv; exact hv.1
  have hvertm : ∀ a ∈ S, vertAt a m = vOf a := fun a ha => by
    have hlen : (gOf a).length = m := ha.2
    simp [vertAt, List.drop_eq_nil_of_le hlen.le]
  let P : ℕ → Prop := fun k => ∃ (w : V) (S' : Set Om1),
    ¬ S'.Countable ∧ S' ⊆ S ∧ ∀ a ∈ S', vertAt a k = w
  have hP0 : P 0 := ⟨v0, S, hS_unc, Set.Subset.rfl, fun a _ => hvert0 a⟩
  have hnotPm : ¬ P m := by
    rintro ⟨w, S', hS'u, hS'S, hS'w⟩
    refine hS'u ((fixed_set_countable_of_top_empty fil (hcl.2 ⊤ htop_not) w.1).mono fun a ha => ?_)
    have heq : w = vOf a := (hS'w a ha).symm.trans (hvertm a (hS'S ha))
    exact heq ▸ hvOf a
  have hex_k : ∃ k < m, P k ∧ ¬ P (k + 1) := by
    by_contra hall
    push Not at hall
    have hall_le : ∀ k ≤ m, P k := by
      intro k
      induction k with
      | zero => exact fun _ => hP0
      | succ k ih => exact fun hk => hall k (Nat.lt_of_succ_le hk) (ih (Nat.le_of_succ_le hk))
    exact hnotPm (hall_le m le_rfl)
  obtain ⟨k, hkm, ⟨wStar, S', hS'u, hS'S, hS'w⟩, hnotPk1⟩ := hex_k
  have hw_fix : ∀ a ∈ S', wStar.1 ∈ fixedPointSet X (fil.sub a) := fun a ha => by
    have hfib_cnt : {b ∈ S' | vertAt b (k + 1) = vertAt a (k + 1)}.Countable := by
      by_contra hu
      exact hnotPk1 ⟨vertAt a (k + 1), _, hu, fun b hb => hS'S hb.1, fun _ hb => hb.2⟩
    have hle_cnt : {b ∈ S' | b ≤ a}.Countable := by
      have : Countable {b : Om1 | om1Val b < om1Val (om1Succ a)} :=
          countable_om1_lt _ (om1Val_lt (om1Succ a))
      have hcnt : {b : Om1 | b < om1Succ a}.Countable := Set.to_countable _
      exact hcnt.mono fun b hb => lt_om1Succ_iff.mpr hb.2
    have hnot_sub : ¬ (S' ⊆ {b ∈ S' | vertAt b (k + 1) = vertAt a (k + 1)} ∪ {b ∈ S' | b ≤ a}) :=
      fun hsub => hS'u ((hfib_cnt.union hle_cnt).mono hsub)
    obtain ⟨b, hb, hnot_or⟩ := Set.not_subset.mp hnot_sub
    have hne_v : vertAt b (k + 1) ≠ vertAt a (k + 1) := fun h => hnot_or (Or.inl ⟨hb, h⟩)
    have hab : a < b := lt_of_not_ge fun h => hnot_or (Or.inr ⟨hb, h⟩)
    have htail_spec : ∀ c ∈ S', ∃ (s : E × Bool) (q : List (E × Bool)),
        (gOf c).drop k = s :: q ∧ srcS s = wStar ∧ dstS s = vertAt c (k + 1) ∧
        validW wStar (vOf c) (s :: q) ∧ noBack (s :: q) := fun c hc => by
      have hlen : k < (gOf c).length := (hS'S hc).2.symm ▸ hkm
      cases hdrop : (gOf c).drop k with
      | nil =>
        exfalso
        exact not_le_of_gt hlen (List.drop_eq_nil_iff.mp hdrop)
      | cons sc qc =>
        have hsrc_c : srcS sc = wStar := by
          have := hS'w c hc; simp only [vertAt, hdrop] at this; exact this
        have hsplit : gOf c = (gOf c).take k ++ (sc :: qc) := by
          rw [← hdrop, List.take_append_drop]
        have hvc := hgOf_val c; rw [hsplit] at hvc
        obtain ⟨vm, _, hv2⟩ := validW_split hvc
        have hvm : vm = wStar := hv2.1.symm.trans hsrc_c
        have hnbc : noBack (sc :: qc) :=
          (List.isChain_append.mp (show List.IsChain _ _ from hsplit ▸ hgOf_nb c)).2.1
        have hdrop1 : (gOf c).drop (k + 1) = qc := by
          rw [← List.drop_drop, hdrop, List.drop_succ_cons, List.drop_zero]
        have hdst_c : dstS sc = vertAt c (k + 1) := by
          simp only [vertAt, hdrop1]
          cases qc with
          | nil => exact hv2.2
          | cons t _ => exact hv2.2.1.symm
        exact ⟨sc, qc, rfl, hsrc_c, hdst_c, by rw [← hvm]; exact hv2, hnbc⟩
    obtain ⟨sa, qa, _, hsa_src, hsa_dst, hva, hnba⟩ := htail_spec a ha
    obtain ⟨sb, qb, _, hsb_src, hsb_dst, hvb, hnbb⟩ := htail_spec b hb
    have hs_ne : sb ≠ sa := fun h => hne_v (hsb_dst.symm.trans ((congrArg dstS h).trans hsa_dst))
    let bridge := revW (sa :: qa) ++ (sb :: qb)
    have hv_br : validW (vOf a) (vOf b) bridge := validW_append (validW_rev hva) hvb
    have hnb_br : noBack bridge := by
      refine List.IsChain.append (noBack_rev hnba) hnbb fun x hx y hy => ?_
      have hx' : x = flipS sa := by
        have hx0 : (revW (sa :: qa)).getLast? = some (flipS sa) := by simp [revW]
        rw [hx0] at hx; exact Option.some.inj hx.symm
      have hy' : y = sb := Option.some.inj hy.symm
      rw [hx', hy']
      intro hbad
      apply hs_ne
      rcases sa with ⟨ea, ba⟩; rcases sb with ⟨eb, bb⟩
      cases ba <;> cases bb <;> simp [flipS] at hbad ⊢ <;> exact hbad
    have hvb_fix : (vOf b).1 ∈ fixedPointSet X (fil.sub a) :=
      fun g hg => hvOf b g (fil.mono hab.le hg)
    have hmem_sb : sb ∈ bridge := List.mem_append_right _ (List.mem_cons_self ..)
    rw [← hsb_src]
    exact fixed_walk (fil.cnt a) (hvOf a) hvb_fix hv_br hnb_br sb hmem_sb
  exact hS'u ((fixed_set_countable_of_top_empty fil (hcl.2 ⊤ htop_not) wStar.1).mono hw_fix)

private lemma two_le_geomDim_of_aleph1 {G : Type} [Group G] (hG : #G = aleph 1) :
    (2 : ℕ∞) ≤ geomDim G (inducedFamily cntClass G) := by
  refine le_sInf ?_
  rintro _ ⟨n, X, tX, aX, cw, rfl, hd, hcl⟩
  by_cases h2 : 2 ≤ n
  · exact Nat.cast_le.mpr h2
  · interval_cases n
    · exact (@not_classifying_dim0_of_aleph1 G _ hG X tX aX cw hd hcl).elim
    · exact (@not_classifying_dim1_of_aleph1 G _ hG X tX aX cw hd hcl).elim

/-! ### Section 10: Simplicial 2-complexes, collapsibility, and `gd ≤ 2` for `#G = aleph_1` -/

private abbrev StdSimp (k : ℕ) : Type :=
  {t : Fin (k + 1) → ℝ // (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1}

private def stdSimpInt (k : ℕ) : Set (StdSimp k) :=
  {t | ∀ i, 0 < t.1 i}

private lemma stdSimp_isClosed (k : ℕ) :
    IsClosed {t : Fin (k + 1) → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1} := by
  have heq : {t : Fin (k + 1) → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1} =
      (⋂ i : Fin (k + 1), {t | 0 ≤ t i}) ∩ {t | ∑ i, t i = 1} := by
    ext t; simp
  rw [heq]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

private instance instCompactSpaceStdSimp (k : ℕ) : CompactSpace (StdSimp k) :=
  isCompact_iff_compactSpace.mp <|
    (isCompact_univ_pi fun _ : Fin (k + 1) => (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)))
      |>.of_isClosed_subset (stdSimp_isClosed k) fun _ ht i _ =>
        ⟨ht.1 i, ht.2 ▸ Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ i)⟩

private def stdSimp0Pt : StdSimp 0 := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩

private noncomputable def disk0Pt : EuclideanDisk 0 := ⟨0, by simp⟩

private noncomputable def stdSimp1Homeo : StdSimp 1 ≃ₜ EuclideanDisk 1 := by
  refine Continuous.homeoOfEquivCompactToT2 (f :=
    { toFun := fun t => disk1OfReal (t.1 1 - t.1 0) (by
        have hsum : t.1 0 + t.1 1 = 1 := by simpa [Fin.sum_univ_two] using t.2.2
        exact abs_le.mpr ⟨by linarith [t.2.1 0, t.2.1 1], by linarith [t.2.1 0, t.2.1 1]⟩)
      invFun := fun d => ⟨![(1 - d.1 0) / 2, (1 + d.1 0) / 2], by
        have habs : |d.1 0| ≤ 1 := by
          rw [← disk1_coord_norm]; exact mem_closedBall_zero_iff.mp d.2
        obtain ⟨hl, hu⟩ := abs_le.mp habs
        refine ⟨fun i => by fin_cases i <;> (dsimp; linarith), ?_⟩
        simp [Fin.sum_univ_two]; ring⟩
      left_inv := fun t => by
        have hsum : t.1 0 + t.1 1 = 1 := by simpa [Fin.sum_univ_two] using t.2.2
        apply Subtype.ext; ext i; fin_cases i <;> (simp [disk1OfReal]; linarith)
      right_inv := fun d => by
        apply Subtype.ext; ext i; fin_cases i; simp [disk1OfReal]; ring }) ?_
  exact disk1_single_cont (fun t : StdSimp 1 => t.1 1 - t.1 0)
    (((continuous_apply 1).comp continuous_subtype_val).sub
      ((continuous_apply 0).comp continuous_subtype_val)) fun t => by
      have hsum : t.1 0 + t.1 1 = 1 := by simpa [Fin.sum_univ_two] using t.2.2
      exact abs_le.mpr ⟨by linarith [t.2.1 0, t.2.1 1], by linarith [t.2.1 0, t.2.1 1]⟩

private lemma stdSimp1Homeo_int (t : StdSimp 1) :
    stdSimp1Homeo t ∈ openEuclideanDisk 1 ↔ t ∈ stdSimpInt 1 := by
  have hsum : t.1 0 + t.1 1 = 1 := by simpa [Fin.sum_univ_two] using t.2.2
  change ‖(stdSimp1Homeo t).1‖ < 1 ↔ ∀ i : Fin 2, 0 < t.1 i
  rw [disk1_coord_norm]
  have hval : (stdSimp1Homeo t).1 0 = t.1 1 - t.1 0 := by simp [stdSimp1Homeo,
      Continuous.homeoOfEquivCompactToT2, disk1OfReal]
  rw [hval, abs_lt, Fin.forall_fin_two]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩; exact ⟨by linarith, by linarith⟩

private def triRho (u : Fin 3 → ℝ) : ℝ :=
  3 * max (-u 0) (max (-u 1) (-u 2))

private noncomputable def triPhi (u : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![u 0, u 1 - u 2]

private noncomputable def triPsi (w : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  ![w 0, (-w 0 + w 1) / 2, (-w 0 - w 1) / 2]

private lemma triRho_smul {c : ℝ} (hc : 0 ≤ c) (u : Fin 3 → ℝ) :
    triRho (c • u) = c * triRho u := by
  simp only [triRho, Pi.smul_apply, smul_eq_mul]
  have h1 : ∀ x : ℝ, -(c * x) = c * (-x) := fun _ => by ring
  rw [h1, h1, h1, ← mul_max_of_nonneg _ _ hc, ← mul_max_of_nonneg _ _ hc]
  ring

private lemma triRho_pos_of_ne {u : Fin 3 → ℝ} (hsum : u 0 + u 1 + u 2 = 0) (hne : u ≠ 0) :
    0 < triRho u := by
  by_contra hle
  have h0 : -u 0 ≤ 0 := by
    have : max (-u 0) (max (-u 1) (-u 2)) ≤ 0 := by unfold triRho at hle; linarith
    exact le_trans (le_max_left _ _) this
  have h12 : max (-u 1) (-u 2) ≤ 0 := by
    have : max (-u 0) (max (-u 1) (-u 2)) ≤ 0 := by unfold triRho at hle; linarith
    exact le_trans (le_max_right _ _) this
  have h1 : -u 1 ≤ 0 := le_trans (le_max_left _ _) h12
  have h2 : -u 2 ≤ 0 := le_trans (le_max_right _ _) h12
  apply hne
  ext i; fin_cases i <;> (dsimp; linarith)

private noncomputable def stdSimp2Homeo : StdSimp 2 ≃ₜ EuclideanDisk 2 := by
  classical
  let toE : StdSimp 2 → EuclideanSpace ℝ (Fin 2) := fun t =>
    let u : Fin 3 → ℝ := fun i => t.1 i - 1 / 3
    if u = 0 then 0 else (triRho u / ‖triPhi u‖) • triPhi u
  have hnorm_toE : ∀ t : StdSimp 2, ‖toE t‖ = triRho (fun i => t.1 i - 1 / 3) := fun t => by
    let u : Fin 3 → ℝ := fun i => t.1 i - 1 / 3
    have hsum : u 0 + u 1 + u 2 = 0 := by
      have h3 : t.1 0 + t.1 1 + t.1 2 = 1 := by simpa [Fin.sum_univ_three] using t.2.2
      have e0 : u 0 = t.1 0 - 1 / 3 := rfl; have e1 : u 1 = t.1 1 - 1 / 3 :=
          rfl; have e2 : u 2 = t.1 2 - 1 / 3 := rfl; linarith
    by_cases hu : u = 0
    · change ‖if u = 0 then _ else _‖ = triRho u
      rw [if_pos hu, hu, norm_zero]; simp [triRho]
    · have hphi_ne : triPhi u ≠ 0 := fun h0 => hu (by
        have h00 : u 0 = 0 := congrFun (congrArg (WithLp.equiv 2 _) h0) 0
        have h01 : u 1 - u 2 = 0 := congrFun (congrArg (WithLp.equiv 2 _) h0) 1
        ext i; fin_cases i <;> (dsimp; linarith))
      have hr : 0 < triRho u := triRho_pos_of_ne hsum hu
      rw [show toE t = (triRho u / ‖triPhi u‖) • triPhi u from if_neg hu, norm_smul,
        Real.norm_of_nonneg (div_nonneg hr.le (norm_nonneg _)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hphi_ne)]
  have htoE_le : ∀ t : StdSimp 2, ‖toE t‖ ≤ 1 := fun t => by
    rw [hnorm_toE]
    have h0 := t.2.1 0; have h1 := t.2.1 1; have h2 := t.2.1 2
    simp only [triRho]
    have hm : max (-(t.1 0 - 1 / 3)) (max (-(t.1 1 - 1 / 3)) (-(t.1 2 - 1 / 3))) ≤ 1 / 3 :=
      max_le (by linarith) (max_le (by linarith) (by linarith))
    linarith
  have hcont : Continuous toE := by
    rw [continuous_iff_continuousAt]
    intro t0
    let uFn : StdSimp 2 → (Fin 3 → ℝ) := fun t i => t.1 i - 1 / 3
    have hu_cont : Continuous uFn :=
      continuous_pi fun i => ((continuous_apply i).comp continuous_subtype_val).sub
        continuous_const
    have hrho_cont : Continuous (fun t => triRho (uFn t)) := by
      unfold triRho
      exact continuous_const.mul
        (((continuous_apply 0).comp hu_cont).neg.max
          (((continuous_apply 1).comp hu_cont).neg.max ((continuous_apply 2).comp hu_cont).neg))
    have hphi_cont : Continuous (fun t => triPhi (uFn t)) := by
      refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.continuous.comp
        (continuous_pi fun i => ?_)
      fin_cases i
      · exact (continuous_apply (0 : Fin 3)).comp hu_cont
      · exact ((continuous_apply (1 : Fin 3)).comp hu_cont).sub ((continuous_apply (2 : Fin
          3)).comp hu_cont)
    by_cases hu0 : uFn t0 = 0
    · rw [Metric.continuousAt_iff]
      intro ε hε
      have h0 : triRho (uFn t0) = 0 := by rw [hu0]; simp [triRho]
      have hrc := Metric.continuousAt_iff.mp (hrho_cont.continuousAt (x := t0)) ε hε
      obtain ⟨δ, hδ, hball⟩ := hrc
      refine ⟨δ, hδ, fun t ht => ?_⟩
      have hto0 : toE t0 = 0 := if_pos hu0
      rw [hto0, dist_zero_right, hnorm_toE]
      have hd := hball ht
      rw [h0, Real.dist_eq, sub_zero,
        abs_of_nonneg (by rw [← hnorm_toE]; exact norm_nonneg _)] at hd
      exact hd
    · have hphi0 : ‖triPhi (uFn t0)‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0 => hu0 (by
        have hsum : uFn t0 0 + uFn t0 1 + uFn t0 2 = 0 := by
          have h3 : t0.1 0 + t0.1 1 + t0.1 2 = 1 := by simpa [Fin.sum_univ_three] using t0.2.2
          have e0 : uFn t0 0 = t0.1 0 - 1 / 3 := rfl; have e1 : uFn t0 1 = t0.1 1 - 1 / 3 :=
              rfl; have e2 : uFn t0 2 = t0.1 2 - 1 / 3 := rfl; linarith
        have h00 : uFn t0 0 = 0 := congrFun (congrArg (WithLp.equiv 2 _) h0) 0
        have h01 : uFn t0 1 - uFn t0 2 = 0 := congrFun (congrArg (WithLp.equiv 2 _) h0) 1
        ext i; fin_cases i <;> (dsimp; linarith))
      let raw : StdSimp 2 → EuclideanSpace ℝ (Fin 2) := fun t =>
        (triRho (uFn t) / ‖triPhi (uFn t)‖) • triPhi (uFn t)
      have hraw : ContinuousAt raw t0 :=
        (hrho_cont.continuousAt.div hphi_cont.norm.continuousAt hphi0).smul hphi_cont.continuousAt
      refine hraw.congr ?_
      filter_upwards [hu_cont.continuousAt.eventually_ne hu0] with t ht
      exact (if_neg ht).symm
  let invF : EuclideanDisk 2 → StdSimp 2 := fun d =>
    ⟨fun i => 1 / 3 + if d.1 = 0 then 0 else (‖d.1‖ / triRho (triPsi d.1)) * triPsi d.1 i, by
      have hdle : ‖d.1‖ ≤ 1 := mem_closedBall_zero_iff.mp d.2
      have hpsi_sum : triPsi d.1 0 + triPsi d.1 1 + triPsi d.1 2 = 0 := by dsimp [triPsi]; ring
      refine ⟨fun i => ?_, ?_⟩
      · by_cases hd : d.1 = 0
        · simp [hd]
        · simp only [if_neg hd]
          have hpsi_ne : triPsi d.1 ≠ 0 := fun h0 => hd (by
            have h00 : d.1 0 = 0 := congrFun h0 0
            have h01 : (-d.1 0 + d.1 1) / 2 = 0 := congrFun h0 1
            ext j; fin_cases j
            · exact h00
            · change d.1 1 = 0; linarith)
          have hr : 0 < triRho (triPsi d.1) := triRho_pos_of_ne hpsi_sum hpsi_ne
          have hneg_le : -triPsi d.1 i ≤ triRho (triPsi d.1) / 3 := by
            unfold triRho
            fin_cases i
            · have h := le_max_left (-triPsi d.1 0) (max (-triPsi d.1 1) (-triPsi d.1 2)); dsimp
              linarith
            · have h := le_trans (le_max_left (-triPsi d.1 1) (-triPsi d.1 2)) (le_max_right
                (-triPsi d.1 0) _); dsimp; linarith
            · have h := le_trans (le_max_right (-triPsi d.1 1) (-triPsi d.1 2)) (le_max_right
                (-triPsi d.1 0) _); dsimp; linarith
          have hmul : (‖d.1‖ / triRho (triPsi d.1)) * (-triPsi d.1 i) ≤ 1 / 3 := by
            calc (‖d.1‖ / triRho (triPsi d.1)) * (-triPsi d.1 i)
                ≤ (‖d.1‖ / triRho (triPsi d.1)) * (triRho (triPsi d.1) / 3) :=
                  mul_le_mul_of_nonneg_left hneg_le (div_nonneg (norm_nonneg _) hr.le)
              _ = ‖d.1‖ / 3 := by field_simp
              _ ≤ 1 / 3 := by linarith
          linarith
      · by_cases hd : d.1 = 0
        · simp [hd]
        · simp only [if_neg hd]
          have hlin : (3⁻¹ + ‖d.1‖ / triRho (triPsi d.1) * triPsi d.1 0) +
              (3⁻¹ + ‖d.1‖ / triRho (triPsi d.1) * triPsi d.1 1) +
              (3⁻¹ + ‖d.1‖ / triRho (triPsi d.1) * triPsi d.1 2) = 1 := by
            calc _ = 1 + (‖d.1‖ / triRho (triPsi d.1)) *
                  (triPsi d.1 0 + triPsi d.1 1 + triPsi d.1 2) := by ring
              _ = 1 := by rw [hpsi_sum, mul_zero, add_zero]
          rw [Fin.sum_univ_three]; simpa only [one_div] using hlin⟩
  refine Continuous.homeoOfEquivCompactToT2 (f :=
    { toFun := fun t => ⟨toE t, by
        rw [Metric.mem_closedBall, dist_zero_right]; exact htoE_le t⟩
      invFun := invF
      left_inv := fun t => by
        let u : Fin 3 → ℝ := fun i => t.1 i - 1 / 3
        have hsum : u 0 + u 1 + u 2 = 0 := by
          have h3 : t.1 0 + t.1 1 + t.1 2 = 1 := by simpa [Fin.sum_univ_three] using t.2.2
          have e0 : u 0 = t.1 0 - 1 / 3 := rfl; have e1 : u 1 = t.1 1 - 1 / 3 :=
              rfl; have e2 : u 2 = t.1 2 - 1 / 3 := rfl; linarith
        apply Subtype.ext; ext i
        by_cases hu : u = 0
        · have hti : t.1 i = 1 / 3 := by have := congrFun hu i; dsimp [u] at this; linarith
          have hto0 : toE t = 0 := if_pos hu
          simp [invF, hto0, hti]
        · have hr : 0 < triRho u := triRho_pos_of_ne hsum hu
          have hne_e : toE t ≠ 0 := by
            intro h0; have := hnorm_toE t; rw [h0, norm_zero] at this; linarith
          have hphi_ne : ‖triPhi u‖ ≠ 0 := by
            intro h0; apply hne_e; change (if u = 0 then _ else _) = 0; rw [if_neg hu, h0]; simp
          have hc_pos : 0 < triRho u / ‖triPhi u‖ :=
            div_pos hr (lt_of_le_of_ne (norm_nonneg _) hphi_ne.symm)
          have hpsi_e : triPsi (toE t) = (triRho u / ‖triPhi u‖) • u := by
            have heq : toE t = (triRho u / ‖triPhi u‖) • triPhi u := if_neg hu
            rw [heq]; ext j; fin_cases j
            · simp [triPsi, triPhi]
            · let c : ℝ := triRho u / ‖triPhi u‖
              change (-(c * u 0) + c * (u 1 - u 2)) / 2 = c * u 1
              have hu0 : u 0 = -u 1 - u 2 := by linarith
              rw [hu0]; ring
            · let c : ℝ := triRho u / ‖triPhi u‖
              change (-(c * u 0) - c * (u 1 - u 2)) / 2 = c * u 2
              have hu0 : u 0 = -u 1 - u 2 := by linarith
              rw [hu0]; ring
          change 1 / 3 + (if toE t = 0 then _ else _) = t.1 i
          rw [if_neg hne_e, hnorm_toE, hpsi_e, triRho_smul hc_pos.le]
          simp only [Pi.smul_apply, smul_eq_mul]
          have hcr : triRho u ≠ 0 := hr.ne'
          have hcc : triRho u / ‖triPhi u‖ ≠ 0 := hc_pos.ne'
          have hsimp : triRho u / (triRho u / ‖triPhi u‖ * triRho u) *
              (triRho u / ‖triPhi u‖ * u i) = u i := by field_simp
          rw [hsimp]; dsimp [u]; ring
      right_inv := fun d => by
        apply Subtype.ext
        by_cases hd : d.1 = 0
        · have hu0 : (fun i => (invF d).1 i - 1 / 3) = 0 := by ext i; simp [invF, hd]
          change toE (invF d) = d.1
          rw [show toE (invF d) = 0 from if_pos hu0, hd]
        · have hpsi_sum : triPsi d.1 0 + triPsi d.1 1 + triPsi d.1 2 = 0 := by
            dsimp [triPsi]; ring
          have hpsi_ne : triPsi d.1 ≠ 0 := fun h0 => hd (by
            have h00 : d.1 0 = 0 := congrFun h0 0
            have h01 : (-d.1 0 + d.1 1) / 2 = 0 := congrFun h0 1
            ext j; fin_cases j
            · exact h00
            · change d.1 1 = 0; linarith)
          have hr : 0 < triRho (triPsi d.1) := triRho_pos_of_ne hpsi_sum hpsi_ne
          have hc_pos : 0 < ‖d.1‖ / triRho (triPsi d.1) :=
            div_pos (norm_pos_iff.mpr hd) hr
          have hu_eq : (fun i => (invF d).1 i - 1 / 3) =
              (‖d.1‖ / triRho (triPsi d.1)) • triPsi d.1 := by
            ext i; simp [invF, hd]
          have hu_ne : (fun i => (invF d).1 i - 1 / 3) ≠ 0 := by
            rw [hu_eq]; exact smul_ne_zero hc_pos.ne' hpsi_ne
          have hphi_psi : triPhi ((‖d.1‖ / triRho (triPsi d.1)) • triPsi d.1) =
              (‖d.1‖ / triRho (triPsi d.1)) • d.1 := by
            ext j; fin_cases j <;> simp [triPhi, triPsi, WithLp.equiv_symm_apply]; ring
          change (if (fun i => (invF d).1 i - 1 / 3) = 0 then _ else _) = d.1
          rw [if_neg hu_ne, hu_eq, triRho_smul hc_pos.le, hphi_psi, norm_smul,
            Real.norm_of_nonneg hc_pos.le, smul_smul]
          have h1 : ‖d.1‖ ≠ 0 := norm_ne_zero_iff.mpr hd
          have h2 : triRho (triPsi d.1) ≠ 0 := hr.ne'
          have hcoeff : ‖d.1‖ / triRho (triPsi d.1) * triRho (triPsi d.1) /
              (‖d.1‖ / triRho (triPsi d.1) * ‖d.1‖) * (‖d.1‖ / triRho (triPsi d.1)) = 1 := by
            field_simp
          rw [hcoeff, one_smul] })
    (Continuous.subtype_mk hcont fun t => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact htoE_le t)

private lemma stdSimp2Homeo_int (t : StdSimp 2) :
    stdSimp2Homeo t ∈ openEuclideanDisk 2 ↔ t ∈ stdSimpInt 2 := by
  let u : Fin 3 → ℝ := fun i => t.1 i - 1 / 3
  have hsum : u 0 + u 1 + u 2 = 0 := by
    have h3 : t.1 0 + t.1 1 + t.1 2 = 1 := by simpa [Fin.sum_univ_three] using t.2.2
    have e0 : u 0 = t.1 0 - 1 / 3 := rfl; have e1 : u 1 = t.1 1 - 1 / 3 :=
        rfl; have e2 : u 2 = t.1 2 - 1 / 3 := rfl; linarith
  have hval : (stdSimp2Homeo t).1 =
      (if u = 0 then 0 else (triRho u / ‖triPhi u‖) • triPhi u) := by
    simp [stdSimp2Homeo, Continuous.homeoOfEquivCompactToT2, u]
  have hnorm : ‖(stdSimp2Homeo t).1‖ = triRho u := by
    rw [hval]
    by_cases hu : u = 0
    · rw [if_pos hu, hu, norm_zero]; simp [triRho]
    · have hphi_ne : triPhi u ≠ 0 := fun h0 => hu (by
        have h00 : u 0 = 0 := congrFun (congrArg (WithLp.equiv 2 _) h0) 0
        have h01 : u 1 - u 2 = 0 := congrFun (congrArg (WithLp.equiv 2 _) h0) 1
        ext i; fin_cases i <;> (dsimp; linarith))
      have hr : 0 < triRho u := triRho_pos_of_ne hsum hu
      rw [if_neg hu, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le (norm_nonneg _)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hphi_ne)]
  change ‖(stdSimp2Homeo t).1‖ < 1 ↔ ∀ i : Fin 3, 0 < t.1 i
  rw [hnorm, Fin.forall_fin_succ, Fin.forall_fin_two]
  simp only [triRho, u]
  constructor
  · intro h
    have hm : max (-(t.1 0 - 1 / 3)) (max (-(t.1 1 - 1 / 3)) (-(t.1 2 - 1 / 3))) < 1 / 3 := by
      linarith
    obtain ⟨h0, h12⟩ := max_lt_iff.mp hm
    obtain ⟨h1, h2⟩ := max_lt_iff.mp h12
    exact ⟨by linarith, by dsimp; linarith, by dsimp; linarith⟩
  · rintro ⟨h0, h1, h2⟩
    have hm : max (-(t.1 0 - 1 / 3)) (max (-(t.1 1 - 1 / 3)) (-(t.1 2 - 1 / 3))) < 1 / 3 :=
      max_lt (by linarith) (max_lt (by dsimp at h1; linarith) (by dsimp at h2; linarith))
    linarith

/-! ### Prism boundary extension into any contractible space -/

private def prismBdry (k : ℕ) : Set (unitInterval × StdSimp k) :=
  {p | (p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1 ∨ ∃ i : Fin (k + 1), p.2.1 i = 0}

private lemma prismBdry_isClosed (k : ℕ) : IsClosed (prismBdry k) := by
  have hs0 : IsClosed {p : unitInterval × StdSimp k | (p.1 : ℝ) = 0} :=
    isClosed_eq (continuous_subtype_val.comp continuous_fst) continuous_const
  have hs1 : IsClosed {p : unitInterval × StdSimp k | (p.1 : ℝ) = 1} :=
    isClosed_eq (continuous_subtype_val.comp continuous_fst) continuous_const
  have hti : IsClosed {p : unitInterval × StdSimp k | ∃ i : Fin (k + 1), p.2.1 i = 0} := by
    have heq : {p : unitInterval × StdSimp k | ∃ i, p.2.1 i = 0} =
        ⋃ i : Fin (k + 1), {p | p.2.1 i = 0} := by ext p; simp
    rw [heq]
    exact isClosed_iUnion_of_finite fun i =>
      isClosed_eq ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
        continuous_const
  exact hs0.union (hs1.union hti)

private lemma extend_prism_of_contractible {k : ℕ} {Y : Type} [TopologicalSpace Y]
    [ContractibleSpace Y] (g : prismBdry k → Y) (hg : Continuous g) :
    ∃ G : unitInterval × StdSimp k → Y, Continuous G ∧ ∀ p : prismBdry k, G p.1 = g p := by
  classical
  obtain ⟨y0, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic Y).mp inferInstance
  have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  let rad : unitInterval × StdSimp k → ℝ := fun p =>
    max (2 * |(p.1 : ℝ) - 1 / 2|)
      (Finset.univ.sup' Finset.univ_nonempty fun i : Fin (k + 1) => 1 - (k + 1 : ℝ) * p.2.1 i)
  have hrad_cont : Continuous rad := by
    refine Continuous.max ?_ ?_
    · exact continuous_const.mul
        (((continuous_subtype_val.comp continuous_fst).sub continuous_const).abs)
    · exact Continuous.finset_sup'_apply _ fun i _ => continuous_const.sub
        (continuous_const.mul
          ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)))
  have hrad_mem : ∀ p, rad p ∈ Set.Icc (0 : ℝ) 1 := fun p => by
    refine ⟨le_trans (by positivity) (le_max_left _ _), max_le ?_ ?_⟩
    · rw [← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← abs_mul]
      exact abs_le.mpr ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩
    · refine Finset.sup'_le _ _ fun i _ => ?_
      have : 0 ≤ (k + 1 : ℝ) * p.2.1 i := mul_nonneg hk1.le (p.2.2.1 i)
      linarith
  have hrad_one : ∀ p, p ∈ prismBdry k → rad p = 1 := fun p hp => by
    apply le_antisymm (hrad_mem p).2
    rcases hp with h0 | h1 | ⟨i, hi⟩
    · refine le_trans ?_ (le_max_left _ _); rw [h0]; norm_num
    · refine le_trans ?_ (le_max_left _ _); rw [h1]; norm_num
    · refine le_trans ?_ (le_max_right _ _)
      refine le_trans ?_ (Finset.le_sup' (fun j => 1 - (k + 1 : ℝ) * p.2.1 j) (Finset.mem_univ i))
      rw [hi]; linarith
  let projS : unitInterval × StdSimp k → ℝ := fun p =>
    1 / 2 + ((p.1 : ℝ) - 1 / 2) / rad p
  let projT : unitInterval × StdSimp k → Fin (k + 1) → ℝ := fun p i =>
    (1 - 1 / rad p) / (k + 1 : ℝ) + p.2.1 i / rad p
  have hproj_valid : ∀ p, rad p ≠ 0 →
      projS p ∈ Set.Icc (0 : ℝ) 1 ∧
      ((∀ i, 0 ≤ projT p i) ∧ ∑ i, projT p i = 1) := fun p hr => by
    have hrp : 0 < rad p := lt_of_le_of_ne (hrad_mem p).1 hr.symm
    have hs_bd : 2 * |(p.1 : ℝ) - 1 / 2| ≤ rad p := le_max_left _ _
    have habs : |((p.1 : ℝ) - 1 / 2) / rad p| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hrp, div_le_iff₀ hrp]; linarith
    obtain ⟨hl, hu⟩ := abs_le.mp habs
    refine ⟨⟨by dsimp [projS]; linarith, by dsimp [projS]; linarith⟩, fun i => ?_, ?_⟩
    · have hi_bd : 1 - (k + 1 : ℝ) * p.2.1 i ≤ rad p :=
        le_trans (Finset.le_sup' (fun j => 1 - (k + 1 : ℝ) * p.2.1 j) (Finset.mem_univ i))
          (le_max_right _ _)
      have heq : projT p i = (rad p - (1 - (k + 1 : ℝ) * p.2.1 i)) / ((k + 1 : ℝ) * rad p) := by
        dsimp [projT]; field_simp; ring
      rw [heq]
      exact div_nonneg (by linarith) (mul_pos hk1 hrp).le
    · simp only [projT, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_div, p.2.2.2]
      have hkc : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hkc]; field_simp; ring
  have hproj_bdry : ∀ (p : unitInterval × StdSimp k) (hr : rad p ≠ 0),
      (⟨⟨projS p, (hproj_valid p hr).1⟩, ⟨projT p, (hproj_valid p hr).2⟩⟩ :
        unitInterval × StdSimp k) ∈ prismBdry k := fun p hr => by
    have hrp : 0 < rad p := lt_of_le_of_ne (hrad_mem p).1 hr.symm
    rcases max_choice (2 * |(p.1 : ℝ) - 1 / 2|)
      (Finset.univ.sup' Finset.univ_nonempty fun i => 1 - (k + 1 : ℝ) * p.2.1 i) with h1 | h2
    · have heq : |(p.1 : ℝ) - 1 / 2| = rad p / 2 := by change rad p = _ at h1; linarith
      rcases eq_or_eq_neg_of_abs_eq heq with hp' | hn'
      · right; left; change projS p = 1; dsimp [projS]; rw [hp']; field_simp; ring
      · left; change projS p = 0; dsimp [projS]; rw [hn']; field_simp; ring
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j : Fin (k + 1) => 1 - (k + 1 : ℝ) * p.2.1 j)
      have hri : rad p = 1 - (k + 1 : ℝ) * p.2.1 i := h2.trans hi
      right; right; refine ⟨i, ?_⟩
      change projT p i = 0; dsimp [projT]
      have : (k + 1 : ℝ) * p.2.1 i = 1 - rad p := by linarith
      field_simp; linarith
  let projB : ∀ p, rad p ≠ 0 → prismBdry k := fun p hr =>
    ⟨(⟨projS p, (hproj_valid p hr).1⟩, ⟨projT p, (hproj_valid p hr).2⟩), hproj_bdry p hr⟩
  let invRad : unitInterval × StdSimp k → unitInterval := fun p =>
    ⟨1 - rad p, ⟨by linarith [(hrad_mem p).2], by linarith [(hrad_mem p).1]⟩⟩
  have hinv_cont : Continuous invRad := Continuous.subtype_mk (continuous_const.sub hrad_cont) _
  let G : unitInterval × StdSimp k → Y := fun p =>
    if hr : rad p = 0 then y0 else H (invRad p, g (projB p hr))
  have hG_bdry : ∀ p : prismBdry k, G p.1 = g p := fun p => by
    have hr1 : rad p.1 = 1 := hrad_one p.1 p.2
    have hrne : rad p.1 ≠ 0 := by rw [hr1]; exact one_ne_zero
    simp only [G, dif_neg hrne]
    have hinv0 : invRad p.1 = 0 := Subtype.ext (by change 1 - rad p.1 = 0; rw [hr1]; ring)
    have hpb : projB p.1 hrne = p := by
      apply Subtype.ext; apply Prod.ext
      · apply Subtype.ext; change projS p.1 = (p.1.1 : ℝ); simp [projS, hr1]
      · apply Subtype.ext; ext i; change projT p.1 i = p.1.2.1 i; simp [projT, hr1]
    rw [hinv0, hpb, H.apply_zero]; rfl
  refine ⟨G, continuous_iff_continuousAt.mpr fun p0 => ?_, hG_bdry⟩
  by_cases hr0 : rad p0 = 0
  · have hGp0 : G p0 = y0 := dif_pos hr0
    change ∀ U ∈ nhds (G p0), G ⁻¹' U ∈ nhds p0
    rw [hGp0]
    intro U hU
    obtain ⟨U', hU'sub, hU'open, hy0U'⟩ := mem_nhds_iff.mp hU
    have : CompactSpace (prismBdry k) := isCompact_iff_compactSpace.mp
      ((prismBdry_isClosed k).isCompact)
    let Φ : unitInterval × prismBdry k → Y := fun q => H (q.1, g q.2)
    have hΦ : Continuous Φ := H.continuous.comp (continuous_id.prodMap hg)
    have hsub : ({1} : Set unitInterval) ×ˢ (Set.univ : Set (prismBdry k)) ⊆ Φ ⁻¹' U' := by
      rintro ⟨s, b⟩ ⟨hs, _⟩
      have hs1 : s = 1 := Set.mem_singleton_iff.mp hs
      subst hs1
      change H (1, g b) ∈ U'
      rw [H.apply_one]; exact hy0U'
    obtain ⟨V, W, hVopen, _, h1V, hWuniv, hVW⟩ := generalized_tube_lemma isCompact_singleton
      isCompact_univ (hU'open.preimage hΦ) hsub
    have hmem : invRad ⁻¹' V ∈ nhds p0 :=
      (hVopen.preimage hinv_cont).mem_nhds (by
        have h1 : invRad p0 = 1 := Subtype.ext (by change 1 - rad p0 = 1; rw [hr0]; ring)
        change invRad p0 ∈ V; rw [h1]; exact h1V (Set.mem_singleton 1))
    exact Filter.mem_of_superset hmem fun p (hp : invRad p ∈ V) => hU'sub (by
      by_cases hr : rad p = 0
      · simp only [G, dif_pos hr]; exact hy0U'
      · simp only [G,
          dif_neg hr]; exact hVW (Set.mk_mem_prod hp (hWuniv (Set.mem_univ (projB p hr)))))
  · let openU : Set (unitInterval × StdSimp k) := {p | rad p ≠ 0}
    have hopen : IsOpen openU := isOpen_ne.preimage hrad_cont
    let pMap : openU → prismBdry k := fun q => projB q.1 q.2
    have hpMap : Continuous pMap := by
      refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _)
        (Continuous.subtype_mk (continuous_pi fun i => ?_) _)) _
      · refine continuous_const.add (Continuous.div ?_ (hrad_cont.comp continuous_subtype_val)
          fun q => q.2)
        exact (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).sub
          continuous_const
      · refine (Continuous.div ?_ continuous_const fun _ => hk1.ne').add
          (Continuous.div
            ((continuous_apply i).comp
              (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
            (hrad_cont.comp continuous_subtype_val) fun q => q.2)
        exact continuous_const.sub (Continuous.div continuous_const
          (hrad_cont.comp continuous_subtype_val) fun q => q.2)
    have hloc : Continuous (fun q : openU => G q.1) := by
      have heq : (fun q : openU => G q.1) =
          fun q : openU => H (invRad q.1, g (pMap q)) := by
        ext q; exact dif_neg q.2
      rw [heq]
      exact H.continuous.comp ((hinv_cont.comp continuous_subtype_val).prodMk (hg.comp hpMap))
    exact (continuousOn_iff_continuous_domRestrict.mpr hloc).continuousAt (hopen.mem_nhds hr0)

/-! ### Ordered 2-dimensional abstract simplicial complexes and weak realization -/

private structure OrdSC2 where
  V : Type
  ord : V → Om1
  E : Set (V × V)
  T : Set (V × V × V)
  edge_lt : ∀ {p}, p ∈ E → ord p.1 < ord p.2
  tri_edges : ∀ {q}, q ∈ T → (q.1, q.2.1) ∈ E ∧ (q.2.1, q.2.2) ∈ E ∧ (q.1, q.2.2) ∈ E

private noncomputable def ptFun {V : Type} (u : V) : V → ℝ := by
  classical exact fun z => if z = u then 1 else 0

private noncomputable def edgeFun {V : Type} (p : V × V) (t : StdSimp 1) : V → ℝ := by
  classical exact fun z => (if z = p.1 then t.1 0 else 0) + (if z = p.2 then t.1 1 else 0)

private noncomputable def triFun {V : Type} (q : V × V × V) (t : StdSimp 2) : V → ℝ := by
  classical
  exact fun z => (if z = q.1 then t.1 0 else 0) + (if z = q.2.1 then t.1 1 else 0) +
    (if z = q.2.2 then t.1 2 else 0)

private def isSC2Point (K : OrdSC2) (x : K.V → ℝ) : Prop :=
  (∃ u : K.V, x = ptFun u) ∨
  (∃ p ∈ K.E, ∃ t : StdSimp 1, x = edgeFun p t) ∨
  (∃ q ∈ K.T, ∃ t : StdSimp 2, x = triFun q t)

private def SCRealiz (K : OrdSC2) : Type := {x : K.V → ℝ // isSC2Point K x}

private noncomputable def scMap0 (K : OrdSC2) (u : K.V) : SCRealiz K :=
  ⟨ptFun u, Or.inl ⟨u, rfl⟩⟩

private noncomputable def scMap1 (K : OrdSC2) (p : K.E) (t : StdSimp 1) : SCRealiz K :=
  ⟨edgeFun p.1 t, Or.inr (Or.inl ⟨p.1, p.2, t, rfl⟩)⟩

private noncomputable def scMap2 (K : OrdSC2) (q : K.T) (t : StdSimp 2) : SCRealiz K :=
  ⟨triFun q.1 t, Or.inr (Or.inr ⟨q.1, q.2, t, rfl⟩)⟩

private noncomputable instance instTopSCRealiz (K : OrdSC2) : TopologicalSpace (SCRealiz K) :=
  (⨆ u : K.V, TopologicalSpace.coinduced (fun _ : StdSimp 0 => scMap0 K u) inferInstance) ⊔
  (⨆ p : K.E, TopologicalSpace.coinduced (scMap1 K p) inferInstance) ⊔
  (⨆ q : K.T, TopologicalSpace.coinduced (scMap2 K q) inferInstance)

private lemma scRealiz_isOpen_iff (K : OrdSC2) (U : Set (SCRealiz K)) :
    IsOpen U ↔ (∀ p : K.E, IsOpen (scMap1 K p ⁻¹' U)) ∧
      (∀ q : K.T, IsOpen (scMap2 K q ⁻¹' U)) := by
  let t0 : TopologicalSpace (SCRealiz K) :=
    ⨆ u : K.V, TopologicalSpace.coinduced (fun _ : StdSimp 0 => scMap0 K u) inferInstance
  let t1 : TopologicalSpace (SCRealiz K) :=
    ⨆ p : K.E, TopologicalSpace.coinduced (scMap1 K p) inferInstance
  let t2 : TopologicalSpace (SCRealiz K) :=
    ⨆ q : K.T, TopologicalSpace.coinduced (scMap2 K q) inferInstance
  have hsup : ∀ a b : TopologicalSpace (SCRealiz K),
      @IsOpen _ (a ⊔ b) U ↔ @IsOpen _ a U ∧ @IsOpen _ b U := fun a b => by
    rw [show a ⊔ b = ⨆ cond : Bool, bif cond then a else b by
      apply le_antisymm (sup_le (le_iSup (fun c : Bool => bif c then a else b) true)
        (le_iSup (fun c : Bool => bif c then a else b) false))
        (iSup_le fun c => by cases c <;> [exact le_sup_right; exact le_sup_left]),
      isOpen_iSup_iff, Bool.forall_bool, and_comm]
  change @IsOpen (SCRealiz K) ((t0 ⊔ t1) ⊔ t2) U ↔ _
  rw [hsup (t0 ⊔ t1) t2, hsup t0 t1]
  simp only [t0, t1, t2, isOpen_iSup_iff]
  simp only [isOpen_coinduced]
  have h0 : ∀ u : K.V, IsOpen ((fun _ : StdSimp 0 => scMap0 K u) ⁻¹' U) := fun u => by
    by_cases hu : scMap0 K u ∈ U
    · convert isOpen_univ; exact Set.eq_univ_of_forall fun _ => hu
    · convert isOpen_empty; exact Set.eq_empty_of_forall_notMem fun _ => hu
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h0, h.1⟩, h.2⟩⟩

private lemma scMap1_continuous (K : OrdSC2) (p : K.E) : Continuous (scMap1 K p) :=
  continuous_def.mpr fun U hU => ((scRealiz_isOpen_iff K U).mp hU).1 p

private lemma scMap2_continuous (K : OrdSC2) (q : K.T) : Continuous (scMap2 K q) :=
  continuous_def.mpr fun U hU => ((scRealiz_isOpen_iff K U).mp hU).2 q

private lemma scRealiz_continuous_iff {K : OrdSC2} {Z : Type} [TopologicalSpace Z]
    {f : SCRealiz K → Z} :
    Continuous f ↔ (∀ p : K.E, Continuous (f ∘ scMap1 K p)) ∧
      (∀ q : K.T, Continuous (f ∘ scMap2 K q)) := by
  refine ⟨fun hf => ⟨fun p => hf.comp (scMap1_continuous K p),
    fun q => hf.comp (scMap2_continuous K q)⟩, fun ⟨h1, h2⟩ => ?_⟩
  rw [continuous_def]
  intro U hU
  rw [scRealiz_isOpen_iff]
  exact ⟨fun p => hU.preimage (h1 p), fun q => hU.preimage (h2 q)⟩

private lemma sub_mk_eq {α : Type} {P : α → Prop} {v : α} {hv : P v} {u : {x // P x}} :
    (⟨v, hv⟩ : {x // P x}) = u ↔ v = u.1 := Subtype.ext_iff

private lemma sub_eq_mk {α : Type} {P : α → Prop} {v : {x // P x}} {u : α} {hu : P u} :
    v = (⟨u, hu⟩ : {x // P x}) ↔ v.1 = u := Subtype.ext_iff

private lemma ite_sub_val {α β : Type} {P : α → Prop} {v : α} {hv : P v} {u : {x // P x}}
    {d1 : Decidable ((⟨v, hv⟩ : {x // P x}) = u)} {d2 : Decidable (v = u.1)} (a b : β) :
    @ite _ ((⟨v, hv⟩ : {x // P x}) = u) d1 a b = @ite _ (v = u.1) d2 a b := by
  cases d1 with
  | isFalse h1 => cases d2 with
    | isFalse _ => rfl
    | isTrue h2 => exact (h1 (Subtype.ext h2)).elim
  | isTrue h1 => cases d2 with
    | isFalse h2 => exact (h2 (congrArg Subtype.val h1)).elim
    | isTrue _ => rfl

private lemma ite_sub_mk2 {α β : Type} {P : α → Prop} {v u : α} {hv : P v} {hu : P u}
    {d1 : Decidable ((⟨v, hv⟩ : {x // P x}) = ⟨u, hu⟩)} {d2 : Decidable (v = u)} (a b : β) :
    @ite _ ((⟨v, hv⟩ : {x // P x}) = ⟨u, hu⟩) d1 a b = @ite _ (v = u) d2 a b :=
  ite_sub_val (u := ⟨u, hu⟩) a b

private lemma ite_val_sub {α β : Type} {P : α → Prop} {v : {x // P x}} {u : α} {hu : P u}
    {d1 : Decidable (v = ⟨u, hu⟩)} {d2 : Decidable (v.1 = u)} (a b : β) :
    @ite _ (v = ⟨u, hu⟩) d1 a b = @ite _ (v.1 = u) d2 a b := by
  cases d1 with
  | isFalse h1 => cases d2 with
    | isFalse _ => rfl
    | isTrue h2 => exact (h1 (Subtype.ext h2)).elim
  | isTrue h1 => cases d2 with
    | isFalse h2 => exact (h2 (congrArg Subtype.val h1)).elim
    | isTrue _ => rfl

private lemma scRealiz_prod_continuous {K : OrdSC2} {Z : Type} [TopologicalSpace Z]
    (H : unitInterval × SCRealiz K → Z)
    (h0 : ∀ u : K.V, Continuous (fun s : unitInterval => H (s, scMap0 K u)))
    (h1 : ∀ p : K.E, Continuous (fun st : unitInterval × StdSimp 1 => H (st.1, scMap1 K p st.2)))
    (h2 : ∀ q : K.T, Continuous (fun st : unitInterval × StdSimp 2 => H (st.1, scMap2 K q st.2))) :
    Continuous H := by
  have hcur : ∀ x : SCRealiz K, Continuous (fun s : unitInterval => H (s, x)) := by
    rintro ⟨x, ⟨u, rfl⟩ | ⟨p, hp, t, rfl⟩ | ⟨q, hq, t, rfl⟩⟩
    · exact h0 u
    · exact (h1 ⟨p, hp⟩).comp (continuous_id.prodMk continuous_const)
    · exact (h2 ⟨q, hq⟩).comp (continuous_id.prodMk continuous_const)
  let f : SCRealiz K → C(unitInterval, Z) := fun x => ⟨fun s => H (s, x), hcur x⟩
  have hf : Continuous f := by
    rw [continuous_def]
    intro U hU
    rw [scRealiz_isOpen_iff]
    refine ⟨fun p => ?_, fun q => ?_⟩
    · let g1 : C(StdSimp 1 × unitInterval, Z) :=
        ⟨fun ts => H (ts.2, scMap1 K p ts.1), (h1 p).comp continuous_swap⟩
      exact hU.preimage g1.curry.continuous
    · let g2 : C(StdSimp 2 × unitInterval, Z) :=
        ⟨fun ts => H (ts.2, scMap2 K q ts.1), (h2 q).comp continuous_swap⟩
      exact hU.preimage g2.curry.continuous
  have hunc : Continuous (fun xs : SCRealiz K × unitInterval => (f xs.1) xs.2) :=
    ContinuousMap.continuous_uncurry_of_continuous ⟨f, hf⟩
  exact hunc.comp continuous_swap

/-! ### Finite subcomplexes, elementary simplicial collapses, and contractibility -/

private structure FinSub (K : OrdSC2) where
  V0 : Finset K.V
  E1 : Finset (K.V × K.V)
  T2 : Finset (K.V × K.V × K.V)
  e_sub : ∀ {p}, p ∈ E1 → p ∈ K.E
  t_sub : ∀ {q}, q ∈ T2 → q ∈ K.T
  e_verts : ∀ {p}, p ∈ E1 → p.1 ∈ V0 ∧ p.2 ∈ V0
  t_edges : ∀ {q}, q ∈ T2 → (q.1, q.2.1) ∈ E1 ∧ (q.2.1, q.2.2) ∈ E1 ∧ (q.1, q.2.2) ∈ E1

private lemma FinSub.ext_iff {K : OrdSC2} {A B : FinSub K} :
    A = B ↔ A.V0 = B.V0 ∧ A.E1 = B.E1 ∧ A.T2 = B.T2 := by
  cases A; cases B; simp

private def FinSub.Le {K : OrdSC2} (A B : FinSub K) : Prop :=
  A.V0 ⊆ B.V0 ∧ A.E1 ⊆ B.E1 ∧ A.T2 ⊆ B.T2

private lemma FinSub.le_refl {K : OrdSC2} (A : FinSub K) : A.Le A :=
  ⟨Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl⟩

private lemma FinSub.le_trans {K : OrdSC2} {A B C : FinSub K} (h1 : A.Le B) (h2 : B.Le C) :
    A.Le C :=
  ⟨Finset.Subset.trans h1.1 h2.1, Finset.Subset.trans h1.2.1 h2.2.1,
    Finset.Subset.trans h1.2.2 h2.2.2⟩

open Classical in
private noncomputable def FinSub.union {K : OrdSC2} (A B : FinSub K) : FinSub K :=
    { V0 := A.V0 ∪ B.V0
      E1 := A.E1 ∪ B.E1
      T2 := A.T2 ∪ B.T2
      e_sub := fun hp => (Finset.mem_union.mp hp).elim A.e_sub B.e_sub
      t_sub := fun hq => (Finset.mem_union.mp hq).elim A.t_sub B.t_sub
      e_verts := fun hp => (Finset.mem_union.mp hp).elim
        (fun h => ⟨Finset.mem_union_left _ (A.e_verts h).1,
          Finset.mem_union_left _ (A.e_verts h).2⟩)
        (fun h => ⟨Finset.mem_union_right _ (B.e_verts h).1,
          Finset.mem_union_right _ (B.e_verts h).2⟩)
      t_edges := fun hq => (Finset.mem_union.mp hq).elim
        (fun h => ⟨Finset.mem_union_left _ (A.t_edges h).1,
          Finset.mem_union_left _ (A.t_edges h).2.1,
          Finset.mem_union_left _ (A.t_edges h).2.2⟩)
        (fun h => ⟨Finset.mem_union_right _ (B.t_edges h).1,
          Finset.mem_union_right _ (B.t_edges h).2.1,
          Finset.mem_union_right _ (B.t_edges h).2.2⟩) }

open Classical in
private lemma FinSub.mem_union_V0 {K : OrdSC2} {A B : FinSub K} {v : K.V} :
    v ∈ (A.union B).V0 ↔ v ∈ A.V0 ∨ v ∈ B.V0 := Finset.mem_union

open Classical in
private lemma FinSub.mem_union_E1 {K : OrdSC2} {A B : FinSub K} {p : K.V × K.V} :
    p ∈ (A.union B).E1 ↔ p ∈ A.E1 ∨ p ∈ B.E1 := Finset.mem_union

open Classical in
private lemma FinSub.mem_union_T2 {K : OrdSC2} {A B : FinSub K} {q : K.V × K.V × K.V} :
    q ∈ (A.union B).T2 ↔ q ∈ A.T2 ∨ q ∈ B.T2 := Finset.mem_union

private lemma FinSub.le_union_left {K : OrdSC2} (A B : FinSub K) : A.Le (A.union B) := by
  classical
  exact ⟨Finset.subset_union_left, Finset.subset_union_left, Finset.subset_union_left⟩

private lemma FinSub.le_union_right {K : OrdSC2} (A B : FinSub K) : B.Le (A.union B) := by
  classical
  exact ⟨Finset.subset_union_right, Finset.subset_union_right, Finset.subset_union_right⟩

private lemma FinSub.union_le {K : OrdSC2} {A B C : FinSub K} (hA : A.Le C) (hB : B.Le C) :
    (A.union B).Le C := by
  classical
  exact ⟨Finset.union_subset hA.1 hB.1, Finset.union_subset hA.2.1 hB.2.1,
    Finset.union_subset hA.2.2 hB.2.2⟩

private def FinSub.point (K : OrdSC2) (v : K.V) : FinSub K where
  V0 := {v}
  E1 := ∅
  T2 := ∅
  e_sub h := (Finset.notMem_empty _ h).elim
  t_sub h := (Finset.notMem_empty _ h).elim
  e_verts h := (Finset.notMem_empty _ h).elim
  t_edges h := (Finset.notMem_empty _ h).elim

private noncomputable def FinSub.ofEdge (K : OrdSC2) (p : K.E) : FinSub K := by
  classical
  exact
    { V0 := {p.1.1, p.1.2}
      E1 := {p.1}
      T2 := ∅
      e_sub := fun h => Finset.mem_singleton.mp h ▸ p.2
      t_sub := fun h => (Finset.notMem_empty _ h).elim
      e_verts := fun h => by rw [Finset.mem_singleton.mp h]; simp
      t_edges := fun h => (Finset.notMem_empty _ h).elim }

private noncomputable def FinSub.ofTri (K : OrdSC2) (q : K.T) : FinSub K := by
  classical
  exact
    { V0 := {q.1.1, q.1.2.1, q.1.2.2}
      E1 := {(q.1.1, q.1.2.1), (q.1.2.1, q.1.2.2), (q.1.1, q.1.2.2)}
      T2 := {q.1}
      e_sub := fun h => by
        have ht := K.tri_edges q.2
        rcases Finset.mem_insert.mp h with rfl | h1
        · exact ht.1
        · rcases Finset.mem_insert.mp h1 with rfl | h2
          · exact ht.2.1
          · rw [Finset.mem_singleton.mp h2]; exact ht.2.2
      t_sub := fun h => Finset.mem_singleton.mp h ▸ q.2
      e_verts := fun h => by
        rcases Finset.mem_insert.mp h with rfl | h1
        · simp
        · rcases Finset.mem_insert.mp h1 with rfl | h2
          · simp
          · rw [Finset.mem_singleton.mp h2]; simp
      t_edges := fun h => by rw [Finset.mem_singleton.mp h]; simp }

private abbrev FinSub.toSC {K : OrdSC2} (F : FinSub K) : OrdSC2 where
  V := {v : K.V // v ∈ F.V0}
  ord v := K.ord v.1
  E := {p | (p.1.1, p.2.1) ∈ F.E1}
  T := {q | (q.1.1, q.2.1.1, q.2.2.1) ∈ F.T2}
  edge_lt hp := K.edge_lt (F.e_sub hp)
  tri_edges hq := F.t_edges hq

private noncomputable def FinSub.incl {K : OrdSC2} (F : FinSub K) (x : SCRealiz F.toSC) :
    SCRealiz K := by
  classical
  refine ⟨fun v => if hv : v ∈ F.V0 then x.1 ⟨v, hv⟩ else 0, ?_⟩
  rcases x.2 with ⟨u, hx⟩ | ⟨p, hp, t, hx⟩ | ⟨q, hq, t, hx⟩
  · left; refine ⟨u.1, funext fun v => ?_⟩
    by_cases hv : v ∈ F.V0
    · simp [hv, hx, ptFun, sub_mk_eq]
    · have hne : v ≠ u.1 := fun h => hv (h ▸ u.2)
      simp [hv, ptFun, hne]
  · right; left; refine ⟨(p.1.1, p.2.1), F.e_sub hp, t, funext fun v => ?_⟩
    by_cases hv : v ∈ F.V0
    · simp [hv, hx, edgeFun, sub_mk_eq]
    · have h1 : v ≠ p.1.1 := fun h => hv (h ▸ p.1.2)
      have h2 : v ≠ p.2.1 := fun h => hv (h ▸ p.2.2)
      simp [hv, edgeFun, h1, h2]
  · right; right; refine ⟨(q.1.1, q.2.1.1, q.2.2.1), F.t_sub hq, t, funext fun v => ?_⟩
    by_cases hv : v ∈ F.V0
    · simp [hv, hx, triFun, sub_mk_eq]
    · have h1 : v ≠ q.1.1 := fun h => hv (h ▸ q.1.2)
      have h2 : v ≠ q.2.1.1 := fun h => hv (h ▸ q.2.1.2)
      have h3 : v ≠ q.2.2.1 := fun h => hv (h ▸ q.2.2.2)
      simp [hv, triFun, h1, h2, h3]

private lemma FinSub.incl_continuous {K : OrdSC2} (F : FinSub K) : Continuous F.incl := by
  rw [scRealiz_continuous_iff]
  refine ⟨fun p => ?_, fun q => ?_⟩
  · have heq : F.incl ∘ scMap1 F.toSC p = scMap1 K ⟨(p.1.1.1, p.1.2.1), F.e_sub p.2⟩ := by
      ext t : 1; apply Subtype.ext; ext v
      classical
      by_cases hv : v ∈ F.V0
      · simp [FinSub.incl, scMap1, edgeFun, hv, sub_mk_eq]
      · have h1 : v ≠ p.1.1.1 := fun h => hv (h ▸ p.1.1.2)
        have h2 : v ≠ p.1.2.1 := fun h => hv (h ▸ p.1.2.2)
        simp [FinSub.incl, scMap1, edgeFun, hv, h1, h2]
    rw [heq]; exact scMap1_continuous K _
  · have heq : F.incl ∘ scMap2 F.toSC q =
        scMap2 K ⟨(q.1.1.1, q.1.2.1.1, q.1.2.2.1), F.t_sub q.2⟩ := by
      ext t : 1; apply Subtype.ext; ext v
      classical
      by_cases hv : v ∈ F.V0
      · simp [FinSub.incl, scMap2, triFun, hv, sub_mk_eq]
      · have h1 : v ≠ q.1.1.1 := fun h => hv (h ▸ q.1.1.2)
        have h2 : v ≠ q.1.2.1.1 := fun h => hv (h ▸ q.1.2.1.2)
        have h3 : v ≠ q.1.2.2.1 := fun h => hv (h ▸ q.1.2.2.2)
        simp [FinSub.incl, scMap2, triFun, hv, h1, h2, h3]
    rw [heq]; exact scMap2_continuous K _

private lemma FinSub.incl_injective {K : OrdSC2} (F : FinSub K) : Function.Injective F.incl := by
  intro x y h
  apply Subtype.ext; ext ⟨v, hv⟩
  have hv' := congrFun (congrArg Subtype.val h) v
  classical simpa [FinSub.incl, dif_pos hv] using hv'

private noncomputable def FinSub.inclLe {K : OrdSC2} {A B : FinSub K} (h : A.Le B)
    (x : SCRealiz A.toSC) : SCRealiz B.toSC := by
  classical
  refine ⟨fun v => if hv : v.1 ∈ A.V0 then x.1 ⟨v.1, hv⟩ else 0, ?_⟩
  rcases x.2 with ⟨u, hx⟩ | ⟨p, hp, t, hx⟩ | ⟨q, hq, t, hx⟩
  · left; refine ⟨⟨u.1, h.1 u.2⟩, funext fun v => ?_⟩
    by_cases hv : v.1 ∈ A.V0
    · simp [hv, hx, ptFun, sub_mk_eq, sub_eq_mk]
    · have hne : v.1 ≠ u.1 := fun he => hv (he ▸ u.2)
      simp [hv, ptFun, sub_eq_mk, hne]
  · right; left; refine ⟨(⟨p.1.1, h.1 p.1.2⟩, ⟨p.2.1, h.1 p.2.2⟩), h.2.1 hp, t, funext fun v => ?_⟩
    by_cases hv : v.1 ∈ A.V0
    · simp [hv, hx, edgeFun, sub_mk_eq, sub_eq_mk]
    · have h1 : v.1 ≠ p.1.1 := fun he => hv (he ▸ p.1.2)
      have h2 : v.1 ≠ p.2.1 := fun he => hv (he ▸ p.2.2)
      simp [hv, edgeFun, sub_eq_mk, h1, h2]
  · right; right
    refine ⟨(⟨q.1.1, h.1 q.1.2⟩, ⟨q.2.1.1, h.1 q.2.1.2⟩, ⟨q.2.2.1, h.1 q.2.2.2⟩),
      h.2.2 hq, t, funext fun v => ?_⟩
    by_cases hv : v.1 ∈ A.V0
    · simp [hv, hx, triFun, sub_mk_eq, sub_eq_mk]
    · have h1 : v.1 ≠ q.1.1 := fun he => hv (he ▸ q.1.2)
      have h2 : v.1 ≠ q.2.1.1 := fun he => hv (he ▸ q.2.1.2)
      have h3 : v.1 ≠ q.2.2.1 := fun he => hv (he ▸ q.2.2.2)
      simp [hv, triFun, sub_eq_mk, h1, h2, h3]

private lemma FinSub.inclLe_continuous {K : OrdSC2} {A B : FinSub K} (h : A.Le B) :
    Continuous (FinSub.inclLe h) := by
  rw [scRealiz_continuous_iff]
  refine ⟨fun p => ?_, fun q => ?_⟩
  · have heq : FinSub.inclLe h ∘ scMap1 A.toSC p =
        scMap1 B.toSC ⟨(⟨p.1.1.1, h.1 p.1.1.2⟩, ⟨p.1.2.1, h.1 p.1.2.2⟩), h.2.1 p.2⟩ := by
      ext t : 1; apply Subtype.ext; ext v; classical
      by_cases hv : v.1 ∈ A.V0
      · simp [FinSub.inclLe, scMap1, edgeFun, hv, sub_mk_eq, sub_eq_mk]
      · have h1 : v.1 ≠ p.1.1.1 := fun he => hv (he ▸ p.1.1.2)
        have h2 : v.1 ≠ p.1.2.1 := fun he => hv (he ▸ p.1.2.2)
        simp [FinSub.inclLe, scMap1, edgeFun, hv, sub_mk_eq, sub_eq_mk, h1, h2]
    rw [heq]; exact scMap1_continuous B.toSC _
  · have heq : FinSub.inclLe h ∘ scMap2 A.toSC q =
        scMap2 B.toSC ⟨(⟨q.1.1.1, h.1 q.1.1.2⟩, ⟨q.1.2.1.1, h.1 q.1.2.1.2⟩,
          ⟨q.1.2.2.1, h.1 q.1.2.2.2⟩), h.2.2 q.2⟩ := by
      ext t : 1; apply Subtype.ext; ext v; classical
      by_cases hv : v.1 ∈ A.V0
      · simp [FinSub.inclLe, scMap2, triFun, hv, sub_mk_eq, sub_eq_mk]
      · have h1 : v.1 ≠ q.1.1.1 := fun he => hv (he ▸ q.1.1.2)
        have h2 : v.1 ≠ q.1.2.1.1 := fun he => hv (he ▸ q.1.2.1.2)
        have h3 : v.1 ≠ q.1.2.2.1 := fun he => hv (he ▸ q.1.2.2.2)
        simp [FinSub.inclLe, scMap2, triFun, hv, sub_mk_eq, sub_eq_mk, h1, h2, h3]
    rw [heq]; exact scMap2_continuous B.toSC _

private lemma FinSub.incl_inclLe {K : OrdSC2} {A B : FinSub K} (h : A.Le B) (x : SCRealiz A.toSC) :
    B.incl (FinSub.inclLe h x) = A.incl x := by
  apply Subtype.ext; ext v; classical
  by_cases hvA : v ∈ A.V0
  · simp [FinSub.incl, FinSub.inclLe, hvA, h.1 hvA]
  · by_cases hvB : v ∈ B.V0 <;> simp [FinSub.incl, FinSub.inclLe, hvA, hvB]

private lemma contractible_of_retract_homotopy {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [ContractibleSpace Y] (i : Y → X) (hi : Continuous i)
    (r : X → Y) (hr : Continuous r) (H : unitInterval × X → X) (hH : Continuous H)
    (hH0 : ∀ x, H (0, x) = x) (hH1 : ∀ x, H (1, x) = i (r x)) :
    ContractibleSpace X := by
  obtain ⟨y0, ⟨G⟩⟩ := (contractible_iff_id_nullhomotopic Y).mp inferInstance
  have : Nonempty X := ⟨i y0⟩
  let firstHalf : unitInterval → unitInterval := fun s =>
    ⟨min (2 * (s : ℝ)) 1, ⟨le_min (mul_nonneg zero_le_two s.2.1) zero_le_one, min_le_right _ _⟩⟩
  let secondHalf : unitInterval → unitInterval := fun s =>
    ⟨max (2 * (s : ℝ) - 1) 0, ⟨le_max_right _ _, max_le (by linarith [s.2.2]) zero_le_one⟩⟩
  have hf_cont : Continuous firstHalf := Continuous.subtype_mk
    ((continuous_const.mul continuous_subtype_val).min continuous_const) _
  have hs_cont : Continuous secondHalf := Continuous.subtype_mk
    (((continuous_const.mul continuous_subtype_val).sub continuous_const).max continuous_const) _
  let K : unitInterval × X → X := fun sx =>
    if (sx.1 : ℝ) ≤ 1 / 2 then H (firstHalf sx.1, sx.2)
    else i (G (secondHalf sx.1, r sx.2))
  have hK : Continuous K := Continuous.if_le
    (hH.comp ((hf_cont.comp continuous_fst).prodMk continuous_snd))
    (hi.comp (G.continuous.comp ((hs_cont.comp continuous_fst).prodMk (hr.comp continuous_snd))))
    (continuous_subtype_val.comp continuous_fst) continuous_const fun sx hs => by
      have hf1 : firstHalf sx.1 = 1 :=
          Subtype.ext (by change min (2 * (sx.1 : ℝ)) 1 = 1; rw [hs]; norm_num)
      have hs0 : secondHalf sx.1 = 0 :=
          Subtype.ext (by change max (2 * (sx.1 : ℝ) - 1) 0 = 0; rw [hs]; norm_num)
      rw [hf1, hs0, hH1, G.apply_zero]; rfl
  refine (contractible_iff_id_nullhomotopic X).mpr ⟨i y0, ⟨{
    toContinuousMap := ⟨K, hK⟩
    map_zero_left := fun x => by
      change K (0, x) = x
      simp only [K, Set.Icc.coe_zero, show (0 : ℝ) ≤ 1 / 2 by norm_num, if_true]
      have : firstHalf 0 = 0 := Subtype.ext (by change min (2 * (0 : ℝ)) 1 = 0; norm_num)
      rw [this, hH0]
    map_one_left := fun x => by
      change K (1, x) = i y0
      simp only [K, Set.Icc.coe_one, show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, if_false]
      have : secondHalf 1 = 1 := Subtype.ext (by change max (2 * (1 : ℝ) - 1) 0 = 1; norm_num)
      rw [this, G.apply_one]; rfl }⟩⟩

private inductive IsCollapsibleTo {K : OrdSC2} : FinSub K → K.V → Prop
  | point (r : K.V) : IsCollapsibleTo (FinSub.point K r) r
  | addLeaf {F' F : FinSub K} {r u w : K.V} {p0 : K.V × K.V} :
      IsCollapsibleTo F' r →
      u ∉ F'.V0 → w ∈ F'.V0 → p0 ∈ K.E → (p0 = (u, w) ∨ p0 = (w, u)) →
      (∀ v, v ∈ F.V0 ↔ v = u ∨ v ∈ F'.V0) →
      (∀ p, p ∈ F.E1 ↔ p = p0 ∨ p ∈ F'.E1) →
      F.T2 = F'.T2 →
      IsCollapsibleTo F r
  | addTri {F' F : FinSub K} {r a b c : K.V} :
      IsCollapsibleTo F' r →
      (a, b, c) ∈ K.T → (a, b) ∈ F'.E1 → (b, c) ∈ F'.E1 → (a, c) ∉ F'.E1 →
      F.V0 = F'.V0 →
      (∀ p, p ∈ F.E1 ↔ p = (a, c) ∨ p ∈ F'.E1) →
      (∀ q, q ∈ F.T2 ↔ q = (a, b, c) ∨ q ∈ F'.T2) →
      IsCollapsibleTo F r

private lemma IsCollapsibleTo.root_mem {K : OrdSC2} {F : FinSub K} {r : K.V}
    (h : IsCollapsibleTo F r) : r ∈ F.V0 := by
  induction h with
  | point r => exact Finset.mem_singleton_self r
  | @addLeaf _ _ r' _ _ _ _ _ _ _ _ hV _ _ ih => exact (hV r').mpr (Or.inr ih)
  | addTri _ _ _ _ _ hV _ _ ih => rw [hV]; exact ih

private lemma IsCollapsibleTo.graft {K : OrdSC2} {Q1 Q2 : FinSub K} {r : K.V}
    (h1 : IsCollapsibleTo Q1 r) (h2 : IsCollapsibleTo Q2 r)
    (hinter : ∀ v, v ∈ Q1.V0 → v ∈ Q2.V0 → v = r) :
    IsCollapsibleTo (Q1.union Q2) r := by
  classical
  revert h1 hinter
  induction h2 with
  | point r =>
    intro h1 _
    have heq : Q1.union (FinSub.point K r) = Q1 := by
      rw [FinSub.ext_iff]
      refine ⟨Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr h1.root_mem), ?_, ?_⟩ <;>
        simp [FinSub.union, FinSub.point]
    rwa [heq]
  | @addLeaf F' F r u w p0 hF' hu hw hp0 hdir hV hE hT ih =>
    intro h1 hinter
    have hur : u ≠ r := fun h => hu (h ▸ hF'.root_mem)
    have hu1 : u ∉ Q1.V0 := fun h => hur (hinter u h ((hV u).mpr (Or.inl rfl)))
    have hinter' : ∀ v, v ∈ Q1.V0 → v ∈ F'.V0 → v = r :=
      fun v hv1 hv2 => hinter v hv1 ((hV v).mpr (Or.inr hv2))
    refine IsCollapsibleTo.addLeaf (F' := Q1.union F') (u := u) (w := w) (p0 := p0)
      (ih h1 hinter') (by simp [FinSub.union, hu1, hu])
      (Finset.mem_union_right _ hw) hp0 hdir
      (fun v => by simp only [FinSub.union, Finset.mem_union, hV v]; tauto)
      (fun p => by simp only [FinSub.union, Finset.mem_union, hE p]; tauto)
      (by simp [FinSub.union, hT])
  | @addTri F' F r a b c hF' hKT hab hbc hnac hV hE hT ih =>
    intro h1 hinter
    have hinter' : ∀ v, v ∈ Q1.V0 → v ∈ F'.V0 → v = r :=
      fun v hv1 hv2 => hinter v hv1 (hV.symm ▸ hv2)
    have hnac1 : (a, c) ∉ Q1.E1 := fun hac1 => by
      have ha : a = r := hinter' a (Q1.e_verts hac1).1 (F'.e_verts hab).1
      have hc : c = r := hinter' c (Q1.e_verts hac1).2 (F'.e_verts hbc).2
      have hlt : K.ord a < K.ord c := K.edge_lt (Q1.e_sub hac1)
      rw [ha, hc] at hlt; exact lt_irrefl _ hlt
    refine IsCollapsibleTo.addTri (F' := Q1.union F') (a := a) (b := b) (c := c)
      (ih h1 hinter') hKT (Finset.mem_union_right _ hab) (Finset.mem_union_right _ hbc)
      (by simp [FinSub.union, hnac1, hnac])
      (by simp [FinSub.union, hV])
      (fun p => by simp only [FinSub.union, Finset.mem_union, hE p]; tauto)
      (fun q => by simp only [FinSub.union, Finset.mem_union, hT q]; tauto)

private lemma stdSimp1_cont_of_coords {α : Type} [TopologicalSpace α]
    (f : α → StdSimp 1) (h0 : Continuous (fun a => (f a).1 0))
    (h1 : Continuous (fun a => (f a).1 1)) : Continuous f :=
  Continuous.subtype_mk (continuous_pi fun i => by fin_cases i; exacts [h0, h1]) _

private lemma stdSimp2_cont_of_coords {α : Type} [TopologicalSpace α]
    (f : α → StdSimp 2) (h0 : Continuous (fun a => (f a).1 0))
    (h1 : Continuous (fun a => (f a).1 1)) (h2 : Continuous (fun a => (f a).1 2)) :
    Continuous f :=
  Continuous.subtype_mk (continuous_pi fun i => by fin_cases i; exacts [h0, h1, h2]) _

private lemma IsCollapsibleTo.contractible {K : OrdSC2} {F : FinSub K} {r : K.V}
    (h : IsCollapsibleTo F r) : ContractibleSpace (SCRealiz F.toSC) := by
  classical
  induction h with
  | point r =>
    let x0 : SCRealiz (FinSub.point K r).toSC :=
      scMap0 _ ⟨r, Finset.mem_singleton_self r⟩
    have : Nonempty (SCRealiz (FinSub.point K r).toSC) := ⟨x0⟩
    have : Subsingleton (SCRealiz (FinSub.point K r).toSC) := ⟨by
      have huniq : ∀ x : SCRealiz (FinSub.point K r).toSC, x = x0 := by
        rintro ⟨x, ⟨⟨v, hv⟩, rfl⟩ | ⟨p, hp, _, _⟩ | ⟨q, hq, _, _⟩⟩
        · have hvr : v = r := Finset.mem_singleton.mp hv; subst hvr; rfl
        · exact (Finset.notMem_empty _ hp).elim
        · exact (Finset.notMem_empty _ hq).elim
      exact fun a b => (huniq a).trans (huniq b).symm⟩
    infer_instance
  | @addLeaf F' F _ u w p0 _ hu hw _ hdir hV hE hT ih =>
    have hle : F'.Le F := ⟨fun v hv => (hV v).mpr (Or.inr hv),
      fun p hp => (hE p).mpr (Or.inr hp), hT.symm.subset⟩
    have huF : u ∈ F.V0 := (hV u).mpr (Or.inl rfl)
    have hwF : w ∈ F.V0 := hle.1 hw
    have huw : u ≠ w := fun h => hu (h ▸ hw)
    let uV : F.toSC.V := ⟨u, huF⟩
    let wV : F.toSC.V := ⟨w, hwF⟩
    let wV' : F'.toSC.V := ⟨w, hw⟩
    let retRaw : SCRealiz F.toSC → F'.toSC.V → ℝ := fun x z =>
      x.1 ⟨z.1, hle.1 z.2⟩ + if z.1 = w then x.1 uV else 0
    have hret_mem : ∀ x : SCRealiz F.toSC, isSC2Point F'.toSC (retRaw x) := fun x => by
      rcases x.2 with ⟨v, hx⟩ | ⟨p, hp, t, hx⟩ | ⟨q, hq, t, hx⟩
      · rcases (hV v.1).mp v.2 with hv_u | hv'
        · left; refine ⟨wV', funext fun z => ?_⟩
          have hvu : v = uV := Subtype.ext hv_u
          have hzu : z.1 ≠ u := fun h => hu (h ▸ z.2)
          simp [retRaw, hx, hvu, ptFun, uV, wV', sub_eq_mk, hzu]
        · left; refine ⟨⟨v.1, hv'⟩, funext fun z => ?_⟩
          have hvu : u ≠ v.1 := fun h => hu (h ▸ hv')
          simp [retRaw, hx, ptFun, uV, sub_mk_eq, sub_eq_mk, hvu]
      · rcases (hE (p.1.1, p.2.1)).mp hp with hp_eq | hp'
        · left; refine ⟨wV', funext fun z => ?_⟩
          have hsum : t.1 0 + t.1 1 = 1 := by simpa [Fin.sum_univ_two] using t.2.2
          have hzu : z.1 ≠ u := fun h => hu (h ▸ z.2)
          rcases hdir with h1 | h2
          · have h12 := hp_eq.trans h1
            have hp1 : p.1.1 = u := (Prod.mk.inj h12).1
            have hp2 : p.2.1 = w := (Prod.mk.inj h12).2
            by_cases hzw : z.1 = w
            · simp [retRaw, hx, edgeFun, ptFun, uV, wV', sub_mk_eq, sub_eq_mk, hp1, hp2, hzw,
                huw, huw.symm]; linarith [hsum]
            · simp [retRaw, hx, edgeFun, ptFun, uV, wV', sub_mk_eq, sub_eq_mk, hp1, hp2, hzu, hzw]
          · have h12 := hp_eq.trans h2
            have hp1 : p.1.1 = w := (Prod.mk.inj h12).1
            have hp2 : p.2.1 = u := (Prod.mk.inj h12).2
            by_cases hzw : z.1 = w
            · simp [retRaw, hx, edgeFun, ptFun, uV, wV', sub_mk_eq, sub_eq_mk, hp1, hp2, hzw,
                huw, huw.symm]; linarith [hsum]
            · simp [retRaw, hx, edgeFun, ptFun, uV, wV', sub_mk_eq, sub_eq_mk, hp1, hp2, hzu, hzw]
        · right; left
          have h1' : p.1.1 ∈ F'.V0 := (F'.e_verts hp').1
          have h2' : p.2.1 ∈ F'.V0 := (F'.e_verts hp').2
          have hu1 : u ≠ p.1.1 := fun h => hu (h ▸ h1')
          have hu2 : u ≠ p.2.1 := fun h => hu (h ▸ h2')
          refine ⟨(⟨p.1.1, h1'⟩, ⟨p.2.1, h2'⟩), hp', t, funext fun z => ?_⟩
          simp [retRaw, hx, edgeFun, uV, sub_mk_eq, sub_eq_mk, hu1, hu2]
      · right; right
        have hq' : (q.1.1, q.2.1.1, q.2.2.1) ∈ F'.T2 := hT ▸ hq
        have ht' := F'.t_edges hq'
        have h1' := (F'.e_verts ht'.1).1
        have h2' := (F'.e_verts ht'.1).2
        have h3' := (F'.e_verts ht'.2.1).2
        have hu1 : u ≠ q.1.1 := fun h => hu (h ▸ h1')
        have hu2 : u ≠ q.2.1.1 := fun h => hu (h ▸ h2')
        have hu3 : u ≠ q.2.2.1 := fun h => hu (h ▸ h3')
        refine ⟨(⟨q.1.1, h1'⟩, ⟨q.2.1.1, h2'⟩, ⟨q.2.2.1, h3'⟩), hq', t, funext fun z => ?_⟩
        simp [retRaw, hx, triFun, uV, sub_mk_eq, sub_eq_mk, hu1, hu2, hu3]
    let ret : SCRealiz F.toSC → SCRealiz F'.toSC := fun x => ⟨retRaw x, hret_mem x⟩
    have hret_cont : Continuous ret := by
      rw [scRealiz_continuous_iff]
      refine ⟨fun p => ?_, fun q => ?_⟩
      · rcases (hE (p.1.1.1, p.1.2.1)).mp p.2 with hp_eq | hp'
        · have hconst : ret ∘ scMap1 F.toSC p = fun _ => scMap0 F'.toSC wV' := by
            ext t : 1; apply Subtype.ext; ext z
            have hsum : t.1 0 + t.1 1 = 1 := by simpa [Fin.sum_univ_two] using t.2.2
            have hzu : z.1 ≠ u := fun h => hu (h ▸ z.2)
            rcases hdir with h1 | h2
            · have hp1 := (Prod.mk.inj (hp_eq.trans h1)).1
              have hp2 := (Prod.mk.inj (hp_eq.trans h1)).2
              change (ret (scMap1 F.toSC p t)).1 z = _
              by_cases hzw : z.1 = w
              · simp [ret, retRaw, scMap1, scMap0, edgeFun, ptFun, uV, wV', sub_mk_eq, sub_eq_mk,
                  hp1, hp2, hzw, huw, huw.symm]; linarith [hsum]
              · simp [ret, retRaw, scMap1, scMap0, edgeFun, ptFun, uV, wV', sub_mk_eq, sub_eq_mk,
                  hp1, hp2, hzu, hzw]
            · have hp1 := (Prod.mk.inj (hp_eq.trans h2)).1
              have hp2 := (Prod.mk.inj (hp_eq.trans h2)).2
              change (ret (scMap1 F.toSC p t)).1 z = _
              by_cases hzw : z.1 = w
              · simp [ret, retRaw, scMap1, scMap0, edgeFun, ptFun, uV, wV', sub_mk_eq, sub_eq_mk,
                  hp1, hp2, hzw, huw, huw.symm]; linarith [hsum]
              · simp [ret, retRaw, scMap1, scMap0, edgeFun, ptFun, uV, wV', sub_mk_eq, sub_eq_mk,
                  hp1, hp2, hzu, hzw]
          rw [hconst]; exact continuous_const
        · have h1' := (F'.e_verts hp').1; have h2' := (F'.e_verts hp').2
          have hu1 : u ≠ p.1.1.1 := fun h => hu (h ▸ h1')
          have hu2 : u ≠ p.1.2.1 := fun h => hu (h ▸ h2')
          have hid : ret ∘ scMap1 F.toSC p =
              scMap1 F'.toSC ⟨(⟨p.1.1.1, h1'⟩, ⟨p.1.2.1, h2'⟩), hp'⟩ := by
            ext t : 1; apply Subtype.ext; ext z; change (ret (scMap1 F.toSC p t)).1 z = _
            simp [ret, retRaw, scMap1, edgeFun, uV, sub_mk_eq, sub_eq_mk, hu1, hu2]
          rw [hid]; exact scMap1_continuous F'.toSC _
      · have hq' : (q.1.1.1, q.1.2.1.1, q.1.2.2.1) ∈ F'.T2 := hT ▸ q.2
        have ht' := F'.t_edges hq'
        have h1' := (F'.e_verts ht'.1).1; have h2' := (F'.e_verts ht'.1).2
        have h3' := (F'.e_verts ht'.2.1).2
        have hu1 : u ≠ q.1.1.1 := fun h => hu (h ▸ h1')
        have hu2 : u ≠ q.1.2.1.1 := fun h => hu (h ▸ h2')
        have hu3 : u ≠ q.1.2.2.1 := fun h => hu (h ▸ h3')
        have hid : ret ∘ scMap2 F.toSC q =
            scMap2 F'.toSC ⟨(⟨q.1.1.1, h1'⟩, ⟨q.1.2.1.1, h2'⟩, ⟨q.1.2.2.1, h3'⟩), hq'⟩ := by
          ext t : 1; apply Subtype.ext; ext z; change (ret (scMap2 F.toSC q t)).1 z = _
          simp [ret, retRaw, scMap2, triFun, uV, sub_mk_eq, sub_eq_mk, hu1, hu2, hu3]
        rw [hid]; exact scMap2_continuous F'.toSC _
    let hRaw : unitInterval × SCRealiz F.toSC → F.toSC.V → ℝ := fun sx z =>
      if z.1 = u then (1 - (sx.1 : ℝ)) * sx.2.1 uV
      else sx.2.1 z + if z.1 = w then (sx.1 : ℝ) * sx.2.1 uV else 0
    let slide0 : unitInterval × StdSimp 1 → StdSimp 1 := fun st =>
      ⟨![(1 - (st.1 : ℝ)) * st.2.1 0, st.2.1 1 + (st.1 : ℝ) * st.2.1 0],
        fun i => by
          have hs0 := st.1.2.1; have hs1 := st.1.2.2
          fin_cases i <;> dsimp
          · exact mul_nonneg (by linarith) (st.2.2.1 0)
          · exact add_nonneg (st.2.2.1 1) (mul_nonneg hs0 (st.2.2.1 0)),
        by have h2 : st.2.1 0 + st.2.1 1 = 1 := by simpa [Fin.sum_univ_two] using st.2.2.2
           rw [Fin.sum_univ_two]; dsimp; linarith⟩
    let slide1 : unitInterval × StdSimp 1 → StdSimp 1 := fun st =>
      ⟨![st.2.1 0 + (st.1 : ℝ) * st.2.1 1, (1 - (st.1 : ℝ)) * st.2.1 1],
        fun i => by
          have hs0 := st.1.2.1; have hs1 := st.1.2.2
          fin_cases i <;> dsimp
          · exact add_nonneg (st.2.2.1 0) (mul_nonneg hs0 (st.2.2.1 1))
          · exact mul_nonneg (by linarith) (st.2.2.1 1),
        by have h2 : st.2.1 0 + st.2.1 1 = 1 := by simpa [Fin.sum_univ_two] using st.2.2.2
           rw [Fin.sum_univ_two]; dsimp; linarith⟩
    have hslide0 : Continuous slide0 := stdSimp1_cont_of_coords slide0
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)))
      (((continuous_apply 1).comp (continuous_subtype_val.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).mul
          ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd))))
    have hslide1 : Continuous slide1 := stdSimp1_cont_of_coords slide1
      (((continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).mul
          ((continuous_apply 1).comp (continuous_subtype_val.comp continuous_snd))))
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_apply 1).comp (continuous_subtype_val.comp continuous_snd)))
    have hp0F : p0 ∈ F.E1 := (hE p0).mpr (Or.inl rfl)
    have hRaw_uw : ∀ (hp : (u, w) ∈ F.E1) (s : unitInterval) (t : StdSimp 1),
        hRaw (s, scMap1 F.toSC ⟨(uV, wV), hp⟩ t) = edgeFun (uV, wV) (slide0 (s, t)) := by
      intro _ s t; ext z
      by_cases hzu : z.1 = u
      · have hzw : z.1 ≠ w := fun h => huw (hzu.symm.trans h)
        simp [hRaw, scMap1, edgeFun, slide0, uV, wV, sub_eq_mk, hzu, huw]
      · by_cases hzw : z.1 = w <;>
          simp [hRaw, scMap1, edgeFun, slide0, uV, wV, sub_eq_mk, hzu, hzw, huw, huw.symm]
    have hRaw_wu : ∀ (hp : (w, u) ∈ F.E1) (s : unitInterval) (t : StdSimp 1),
        hRaw (s, scMap1 F.toSC ⟨(wV, uV), hp⟩ t) = edgeFun (wV, uV) (slide1 (s, t)) := by
      intro _ s t; ext z
      by_cases hzu : z.1 = u
      · have hzw : z.1 ≠ w := fun h => huw (hzu.symm.trans h)
        simp [hRaw, scMap1, edgeFun, slide1, uV, wV, sub_eq_mk, hzu, huw]
      · by_cases hzw : z.1 = w <;>
          simp [hRaw, scMap1, edgeFun, slide1, uV, wV, sub_eq_mk, hzu, hzw, huw, huw.symm]
    have hRaw_fix : ∀ (s : unitInterval) (x : SCRealiz F.toSC), x.1 uV = 0 →
        hRaw (s, x) = x.1 := fun s x hx0 => by
      ext z
      by_cases hzu : z.1 = u
      · have hz : z = uV := Subtype.ext hzu
        simp [hRaw, hz, hx0]
      · simp [hRaw, hzu, hx0]
    have hRaw_mem : ∀ sx, isSC2Point F.toSC (hRaw sx) := fun ⟨s, x⟩ => by
      rcases x.2 with ⟨v, hx⟩ | ⟨p, hp, t, hx⟩ | ⟨q, hq, t, hx⟩
      · rcases (hV v.1).mp v.2 with hvu | hv'
        · have hv_eq : v = uV := Subtype.ext hvu
          let t10 : StdSimp 1 := ⟨![1, 0], fun i => by fin_cases i <;> norm_num,
            by simp [Fin.sum_univ_two]⟩
          let t01 : StdSimp 1 := ⟨![0, 1], fun i => by fin_cases i <;> norm_num,
            by simp [Fin.sum_univ_two]⟩
          rcases hdir with h1 | h2
          · have huwE : (u, w) ∈ F.E1 := h1 ▸ hp0F
            have hxe : x = scMap1 F.toSC ⟨(uV, wV), huwE⟩ t10 := by
              apply Subtype.ext; ext z; simp [hx, hv_eq, ptFun, scMap1, edgeFun, t10]
            rw [hxe, hRaw_uw huwE]; exact Or.inr (Or.inl ⟨(uV, wV), huwE, _, rfl⟩)
          · have hwuE : (w, u) ∈ F.E1 := h2 ▸ hp0F
            have hxe : x = scMap1 F.toSC ⟨(wV, uV), hwuE⟩ t01 := by
              apply Subtype.ext; ext z; simp [hx, hv_eq, ptFun, scMap1, edgeFun, t01]
            rw [hxe, hRaw_wu hwuE]; exact Or.inr (Or.inl ⟨(wV, uV), hwuE, _, rfl⟩)
        · have hx0 : x.1 uV = 0 := by
            have : u ≠ v.1 := fun h => hu (h ▸ hv')
            simp [hx, ptFun, uV, sub_mk_eq, this]
          rw [hRaw_fix s x hx0]; exact x.2
      · rcases (hE (p.1.1, p.2.1)).mp hp with hp_eq | hp'
        · rcases hdir with h1 | h2
          · have hp_uw : p = (uV, wV) := Prod.ext (Subtype.ext (Prod.mk.inj (hp_eq.trans h1)).1)
              (Subtype.ext (Prod.mk.inj (hp_eq.trans h1)).2)
            subst hp_uw
            have hxe : x = scMap1 F.toSC ⟨(uV, wV), hp⟩ t := Subtype.ext hx
            rw [hxe, hRaw_uw hp]; exact Or.inr (Or.inl ⟨(uV, wV), hp, _, rfl⟩)
          · have hp_wu : p = (wV, uV) := Prod.ext (Subtype.ext (Prod.mk.inj (hp_eq.trans h2)).1)
              (Subtype.ext (Prod.mk.inj (hp_eq.trans h2)).2)
            subst hp_wu
            have hxe : x = scMap1 F.toSC ⟨(wV, uV), hp⟩ t := Subtype.ext hx
            rw [hxe, hRaw_wu hp]; exact Or.inr (Or.inl ⟨(wV, uV), hp, _, rfl⟩)
        · have hu1 : u ≠ p.1.1 := fun h => hu (h ▸ (F'.e_verts hp').1)
          have hu2 : u ≠ p.2.1 := fun h => hu (h ▸ (F'.e_verts hp').2)
          rw [hRaw_fix s x (by simp [hx, edgeFun, uV, sub_mk_eq, hu1, hu2])]; exact x.2
      · have hq' : (q.1.1, q.2.1.1, q.2.2.1) ∈ F'.T2 := hT ▸ hq
        have ht' := F'.t_edges hq'
        have hu1 : u ≠ q.1.1 := fun h => hu (h ▸ (F'.e_verts ht'.1).1)
        have hu2 : u ≠ q.2.1.1 := fun h => hu (h ▸ (F'.e_verts ht'.1).2)
        have hu3 : u ≠ q.2.2.1 := fun h => hu (h ▸ (F'.e_verts ht'.2.1).2)
        rw [hRaw_fix s x (by simp [hx, triFun, uV, sub_mk_eq, hu1, hu2, hu3])]; exact x.2
    let H : unitInterval × SCRealiz F.toSC → SCRealiz F.toSC := fun sx => ⟨hRaw sx, hRaw_mem sx⟩
    have hH_cont : Continuous H := by
      refine scRealiz_prod_continuous H (fun v => ?_) (fun p => ?_) (fun q => ?_)
      · rcases (hV v.1).mp v.2 with hvu | hv'
        · have hv_eq : v = uV := Subtype.ext hvu
          subst hv_eq
          let t10 : StdSimp 1 := ⟨![1, 0], fun i => by fin_cases i <;> norm_num,
            by simp [Fin.sum_univ_two]⟩
          let t01 : StdSimp 1 := ⟨![0, 1], fun i => by fin_cases i <;> norm_num,
            by simp [Fin.sum_univ_two]⟩
          rcases hdir with h1 | h2
          · have huwE : (u, w) ∈ F.E1 := h1 ▸ hp0F
            have heq : (fun s => H (s, scMap0 F.toSC uV)) =
                fun s => scMap1 F.toSC ⟨(uV, wV), huwE⟩ (slide0 (s, t10)) := by
              ext s : 1; apply Subtype.ext; ext z
              have h01 : scMap0 F.toSC uV = scMap1 F.toSC ⟨(uV, wV), huwE⟩ t10 := by
                apply Subtype.ext; ext y; dsimp only [scMap0, scMap1, ptFun, edgeFun, t10]; simp
              change hRaw (s, scMap0 F.toSC uV) z = _; rw [h01, hRaw_uw huwE]; rfl
            rw [heq]
            exact (scMap1_continuous F.toSC _).comp
              (hslide0.comp (continuous_id.prodMk continuous_const))
          · have hwuE : (w, u) ∈ F.E1 := h2 ▸ hp0F
            have heq : (fun s => H (s, scMap0 F.toSC uV)) =
                fun s => scMap1 F.toSC ⟨(wV, uV), hwuE⟩ (slide1 (s, t01)) := by
              ext s : 1; apply Subtype.ext; ext z
              have h01 : scMap0 F.toSC uV = scMap1 F.toSC ⟨(wV, uV), hwuE⟩ t01 := by
                apply Subtype.ext; ext y; dsimp only [scMap0, scMap1, ptFun, edgeFun, t01]; simp
              change hRaw (s, scMap0 F.toSC uV) z = _; rw [h01, hRaw_wu hwuE]; rfl
            rw [heq]
            exact (scMap1_continuous F.toSC _).comp
              (hslide1.comp (continuous_id.prodMk continuous_const))
        · have heq : (fun s => H (s, scMap0 F.toSC v)) = fun _ => scMap0 F.toSC v := by
            ext s : 1; apply Subtype.ext
            refine hRaw_fix s _ ?_
            have : u ≠ v.1 := fun h => hu (h ▸ hv')
            simp [scMap0, ptFun, uV, sub_mk_eq, this]
          rw [heq]; exact continuous_const
      · rcases (hE (p.1.1.1, p.1.2.1)).mp p.2 with hp_eq | hp'
        · rcases hdir with h1 | h2
          · have hp_uw : p.1 = (uV, wV) :=
              Prod.ext (Subtype.ext (Prod.mk.inj (hp_eq.trans h1)).1)
                (Subtype.ext (Prod.mk.inj (hp_eq.trans h1)).2)
            have heq : (fun st : unitInterval × StdSimp 1 => H (st.1, scMap1 F.toSC p st.2)) =
                fun st => scMap1 F.toSC p (slide0 st) := by
              rcases p with ⟨p1, hp2⟩; dsimp at hp_uw; subst hp_uw
              ext ⟨s, t⟩ : 1; exact Subtype.ext (hRaw_uw hp2 s t)
            rw [heq]; exact (scMap1_continuous F.toSC p).comp hslide0
          · have hp_wu : p.1 = (wV, uV) :=
              Prod.ext (Subtype.ext (Prod.mk.inj (hp_eq.trans h2)).1)
                (Subtype.ext (Prod.mk.inj (hp_eq.trans h2)).2)
            have heq : (fun st : unitInterval × StdSimp 1 => H (st.1, scMap1 F.toSC p st.2)) =
                fun st => scMap1 F.toSC p (slide1 st) := by
              rcases p with ⟨p1, hp2⟩; dsimp at hp_wu; subst hp_wu
              ext ⟨s, t⟩ : 1; exact Subtype.ext (hRaw_wu hp2 s t)
            rw [heq]; exact (scMap1_continuous F.toSC p).comp hslide1
        · have hu1 : u ≠ p.1.1.1 := fun h => hu (h ▸ (F'.e_verts hp').1)
          have hu2 : u ≠ p.1.2.1 := fun h => hu (h ▸ (F'.e_verts hp').2)
          have heq : (fun st : unitInterval × StdSimp 1 => H (st.1, scMap1 F.toSC p st.2)) =
              fun st => scMap1 F.toSC p st.2 := by
            ext ⟨s, t⟩ : 1; apply Subtype.ext
            exact hRaw_fix s _ (by simp [scMap1, edgeFun, uV, sub_mk_eq, hu1, hu2])
          rw [heq]; exact (scMap1_continuous F.toSC p).comp continuous_snd
      · have hq' : (q.1.1.1, q.1.2.1.1, q.1.2.2.1) ∈ F'.T2 := hT ▸ q.2
        have ht' := F'.t_edges hq'
        have hu1 : u ≠ q.1.1.1 := fun h => hu (h ▸ (F'.e_verts ht'.1).1)
        have hu2 : u ≠ q.1.2.1.1 := fun h => hu (h ▸ (F'.e_verts ht'.1).2)
        have hu3 : u ≠ q.1.2.2.1 := fun h => hu (h ▸ (F'.e_verts ht'.2.1).2)
        have heq : (fun st : unitInterval × StdSimp 2 => H (st.1, scMap2 F.toSC q st.2)) =
            fun st => scMap2 F.toSC q st.2 := by
          ext ⟨s, t⟩ : 1; apply Subtype.ext
          exact hRaw_fix s _ (by simp [scMap2, triFun, uV, sub_mk_eq, hu1, hu2, hu3])
        rw [heq]; exact (scMap2_continuous F.toSC q).comp continuous_snd
    exact @contractible_of_retract_homotopy _ _ _ _ ih (FinSub.inclLe hle)
      (FinSub.inclLe_continuous hle) ret hret_cont H hH_cont
      (fun x => by
        apply Subtype.ext; ext z
        by_cases hzu : z.1 = u
        · have hz : z = uV := Subtype.ext hzu; simp [H, hRaw, hz]
        · simp [H, hRaw, hzu])
      (fun x => by
        apply Subtype.ext; ext z
        by_cases hzu : z.1 = u
        · have hzF' : z.1 ∉ F'.V0 := hzu.symm ▸ hu
          simp [H, hRaw, FinSub.inclLe, ret, retRaw, uV, hzu, hu]
        · have hzF' : z.1 ∈ F'.V0 := ((hV z.1).mp z.2).resolve_left hzu
          simp [H, hRaw, FinSub.inclLe, ret, retRaw, uV, hzu, hzF'])
  | @addTri F' F _ a b c _ hKT hab hbc hnac hV hE hT ih =>
    have hle : F'.Le F := ⟨hV.symm.subset, fun p hp => (hE p).mpr (Or.inr hp),
      fun q hq => (hT q).mpr (Or.inr hq)⟩
    have ha' : a ∈ F'.V0 := (F'.e_verts hab).1
    have hb' : b ∈ F'.V0 := (F'.e_verts hab).2
    have hc' : c ∈ F'.V0 := (F'.e_verts hbc).2
    have hab_lt : K.ord a < K.ord b := K.edge_lt (K.tri_edges hKT).1
    have hbc_lt : K.ord b < K.ord c := K.edge_lt (K.tri_edges hKT).2.1
    have hab_ne : a ≠ b := fun h => hab_lt.ne (congrArg K.ord h)
    have hbc_ne : b ≠ c := fun h => hbc_lt.ne (congrArg K.ord h)
    have hac_ne : a ≠ c := fun h => (lt_trans hab_lt hbc_lt).ne (congrArg K.ord h)
    let aV : F.toSC.V := ⟨a, hle.1 ha'⟩
    let bV : F.toSC.V := ⟨b, hle.1 hb'⟩
    let cV : F.toSC.V := ⟨c, hle.1 hc'⟩
    let aV' : F'.toSC.V := ⟨a, ha'⟩
    let bV' : F'.toSC.V := ⟨b, hb'⟩
    let cV' : F'.toSC.V := ⟨c, hc'⟩
    let hRaw : unitInterval × SCRealiz F.toSC → F.toSC.V → ℝ := fun sx z =>
      let m := (sx.1 : ℝ) * min (sx.2.1 aV) (sx.2.1 cV)
      if z.1 = a then sx.2.1 z - m
      else if z.1 = b then sx.2.1 z + 2 * m
      else if z.1 = c then sx.2.1 z - m
      else sx.2.1 z
    let horn2 : unitInterval × StdSimp 2 → StdSimp 2 := fun st =>
      let m := (st.1 : ℝ) * min (st.2.1 0) (st.2.1 2)
      ⟨![st.2.1 0 - m, st.2.1 1 + 2 * m, st.2.1 2 - m],
        fun i => by
          have hs1 := st.1.2.2; have hs0 := st.1.2.1
          have hm0 : 0 ≤ m := mul_nonneg hs0 (le_min (st.2.2.1 0) (st.2.2.1 2))
          have hle0 : m ≤ st.2.1 0 :=
            le_trans (mul_le_of_le_one_left (le_min (st.2.2.1 0) (st.2.2.1 2)) hs1)
              (min_le_left _ _)
          have hle2 : m ≤ st.2.1 2 :=
            le_trans (mul_le_of_le_one_left (le_min (st.2.2.1 0) (st.2.2.1 2)) hs1)
              (min_le_right _ _)
          fin_cases i <;> (dsimp; linarith [st.2.2.1 1]),
        by
          have h3 : st.2.1 0 + st.2.1 1 + st.2.1 2 = 1 := by
            simpa [Fin.sum_univ_three] using st.2.2.2
          simp [Fin.sum_univ_three]; linarith⟩
    have hhorn2 : Continuous horn2 := by
      have hc0 : Continuous (fun st : unitInterval × StdSimp 2 => st.2.1 0) :=
        (continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)
      have hc1 : Continuous (fun st : unitInterval × StdSimp 2 => st.2.1 1) :=
        (continuous_apply 1).comp (continuous_subtype_val.comp continuous_snd)
      have hc2 : Continuous (fun st : unitInterval × StdSimp 2 => st.2.1 2) :=
        (continuous_apply 2).comp (continuous_subtype_val.comp continuous_snd)
      have hcm : Continuous (fun st : unitInterval × StdSimp 2 =>
          (st.1 : ℝ) * min (st.2.1 0) (st.2.1 2)) :=
        (continuous_subtype_val.comp continuous_fst).mul (hc0.min hc2)
      exact stdSimp2_cont_of_coords horn2 (hc0.sub hcm) (hc1.add (continuous_const.mul hcm))
        (hc2.sub hcm)
    let lift12 : StdSimp 1 → StdSimp 2 := fun t =>
      ⟨![t.1 0, 0, t.1 1],
        fun i => by fin_cases i <;> dsimp; exacts [t.2.1 0, le_rfl, t.2.1 1],
        by have h2 : t.1 0 + t.1 1 = 1 := by simpa [Fin.sum_univ_two] using t.2.2
           simp [Fin.sum_univ_three]; linarith⟩
    have hlift12 : Continuous lift12 := stdSimp2_cont_of_coords lift12
      ((continuous_apply (0 : Fin 2)).comp continuous_subtype_val) continuous_const
      ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val)
    have hqF : (a, b, c) ∈ F.T2 := (hT (a, b, c)).mpr (Or.inl rfl)
    have hRaw_tri : ∀ (s : unitInterval) (t : StdSimp 2),
        hRaw (s, scMap2 F.toSC ⟨(aV, bV, cV), hqF⟩ t) =
          triFun (aV, bV, cV) (horn2 (s, t)) := fun s t => by
      ext z
      have hxa : (scMap2 F.toSC ⟨(aV, bV, cV), hqF⟩ t).1 aV = t.1 0 := by
        simp [scMap2, triFun, aV, bV, cV, sub_eq_mk, hab_ne, hac_ne]
      have hxc : (scMap2 F.toSC ⟨(aV, bV, cV), hqF⟩ t).1 cV = t.1 2 := by
        simp [scMap2, triFun, aV, bV, cV, sub_eq_mk, hac_ne.symm, hbc_ne.symm]
      by_cases hza : z.1 = a
      · simp [hRaw, scMap2, hac_ne.symm, hbc_ne.symm, triFun, horn2, aV, bV, cV, sub_eq_mk, hza,
          hab_ne, hac_ne]
      · by_cases hzb : z.1 = b
        · simp [hRaw, scMap2, hab_ne, hac_ne, hac_ne.symm, hbc_ne.symm, triFun, horn2, aV, bV, cV,
            sub_eq_mk, hzb, hab_ne.symm, hbc_ne]
        · by_cases hzc : z.1 = c <;>
            simp [hRaw, scMap2, hab_ne, hac_ne, triFun, horn2, aV, bV, cV, sub_eq_mk, hza, hzb,
              hzc, hac_ne.symm, hbc_ne.symm]
    have hRaw_fix : ∀ (s : unitInterval) (x : SCRealiz F.toSC),
        x.1 aV = 0 ∨ x.1 cV = 0 → hRaw (s, x) = x.1 := fun s x h0 => by
      have hm : min (x.1 aV) (x.1 cV) = 0 := by
        rcases h0 with ha0 | hc0
        · rw [ha0]; exact min_eq_left (by
            rcases x.2 with ⟨_, hx⟩ | ⟨_, _, t, hx⟩ | ⟨_, _, t, hx⟩
            · simp only [hx, ptFun]; split_ifs <;> norm_num
            · simp only [hx, edgeFun]
              exact add_nonneg (by split_ifs <;> [exact t.2.1 0; exact le_rfl])
                (by split_ifs <;> [exact t.2.1 1; exact le_rfl])
            · simp only [hx, triFun]
              exact add_nonneg (add_nonneg (by split_ifs <;> [exact t.2.1 0; exact le_rfl])
                (by split_ifs <;> [exact t.2.1 1; exact le_rfl]))
                (by split_ifs <;> [exact t.2.1 2; exact le_rfl]))
        · rw [hc0]; exact min_eq_right (by
            rcases x.2 with ⟨_, hx⟩ | ⟨_, _, t, hx⟩ | ⟨_, _, t, hx⟩
            · simp only [hx, ptFun]; split_ifs <;> norm_num
            · simp only [hx, edgeFun]
              exact add_nonneg (by split_ifs <;> [exact t.2.1 0; exact le_rfl])
                (by split_ifs <;> [exact t.2.1 1; exact le_rfl])
            · simp only [hx, triFun]
              exact add_nonneg (add_nonneg (by split_ifs <;> [exact t.2.1 0; exact le_rfl])
                (by split_ifs <;> [exact t.2.1 1; exact le_rfl]))
                (by split_ifs <;> [exact t.2.1 2; exact le_rfl]))
      ext z; simp only [hRaw, hm, mul_zero, sub_zero, add_zero]; split_ifs <;> rfl
    have hedge_zero : ∀ {p : F.toSC.V × F.toSC.V}, (p.1.1, p.2.1) ∈ F'.E1 →
        ∀ t : StdSimp 1, edgeFun p t aV = 0 ∨ edgeFun p t cV = 0 := fun {p} hp' t => by
      by_cases ha_in : a = p.1.1 ∨ a = p.2.1
      · right
        have hc1 : c ≠ p.1.1 := fun hc1 => by
          rcases ha_in with ha1 | ha2
          · exact hac_ne (ha1.trans hc1.symm)
          · have hlt := K.edge_lt (F'.e_sub hp')
            rw [← hc1, ← ha2] at hlt
            exact not_lt_of_gt (lt_trans hab_lt hbc_lt) hlt
        have hc2 : c ≠ p.2.1 := fun hc2 => by
          rcases ha_in with ha1 | ha2
          · exact hnac (show (a, c) ∈ F'.E1 by rw [ha1, hc2]; exact hp')
          · exact hac_ne (ha2.trans hc2.symm)
        simp [edgeFun, cV, sub_mk_eq, hc1, hc2]
      · left; push Not at ha_in; simp [edgeFun, aV, sub_mk_eq, ha_in.1, ha_in.2]
    have htri_zero : ∀ {q : F.toSC.V × F.toSC.V × F.toSC.V},
        (q.1.1, q.2.1.1, q.2.2.1) ∈ F'.T2 →
        ∀ t : StdSimp 2, triFun q t aV = 0 ∨ triFun q t cV = 0 := fun {q} hq' t => by
      have hte := F'.t_edges hq'
      have h12 := K.edge_lt (F'.e_sub hte.1)
      have h23 := K.edge_lt (F'.e_sub hte.2.1)
      have hac_lt := lt_trans hab_lt hbc_lt
      by_cases ha_in : a = q.1.1 ∨ a = q.2.1.1 ∨ a = q.2.2.1
      · right
        have hnc : c ≠ q.1.1 ∧ c ≠ q.2.1.1 ∧ c ≠ q.2.2.1 := by
          refine ⟨fun hc1 => ?_, fun hc2 => ?_, fun hc3 => ?_⟩
          · rcases ha_in with h1 | h2 | h3
            · exact hac_ne (h1.trans hc1.symm)
            · exact not_lt_of_gt hac_lt (by dsimp at h12; rwa [← hc1, ← h2] at h12)
            · refine not_lt_of_gt hac_lt ?_
              change K.ord q.1.1 < K.ord q.2.1.1 at h12
              change K.ord q.2.1.1 < K.ord q.2.2.1 at h23
              rw [← hc1] at h12; rw [← h3] at h23
              exact lt_trans h12 h23
          · rcases ha_in with h1 | h2 | h3
            · exact hnac (by rw [h1, hc2]; exact hte.1)
            · exact hac_ne (h2.trans hc2.symm)
            · exact not_lt_of_gt hac_lt (by dsimp at h23; rwa [← hc2, ← h3] at h23)
          · rcases ha_in with h1 | h2 | h3
            · exact hnac (by rw [h1, hc3]; exact hte.2.2)
            · exact hnac (by rw [h2, hc3]; exact hte.2.1)
            · exact hac_ne (h3.trans hc3.symm)
        simp [triFun, cV, sub_mk_eq, hnc.1, hnc.2.1, hnc.2.2]
      · left; push Not at ha_in
        simp [triFun, aV, sub_mk_eq, ha_in.1, ha_in.2.1, ha_in.2.2]
    have hac_as_tri : ∀ (hp : (a, c) ∈ F.E1) (t : StdSimp 1),
        scMap1 F.toSC ⟨(aV, cV), hp⟩ t = scMap2 F.toSC ⟨(aV, bV, cV), hqF⟩ (lift12 t) := by
      intro _ t; apply Subtype.ext; ext z
      dsimp only [scMap1, scMap2, edgeFun, triFun, lift12]; simp
      congr 1 <;> split_ifs <;> rfl
    have hRaw_mem : ∀ sx, isSC2Point F.toSC (hRaw sx) := fun ⟨s, x⟩ => by
      rcases x.2 with ⟨v, hx⟩ | ⟨p, hp, t, hx⟩ | ⟨q, hq, t, hx⟩
      · have h0 : x.1 aV = 0 ∨ x.1 cV = 0 := by
          by_cases hva : a = v.1
          · right; simp [hx, ptFun, cV, sub_mk_eq, show c ≠ v.1 from fun h =>
              hac_ne (hva.trans h.symm)]
          · left; simp [hx, ptFun, aV, sub_mk_eq, hva]
        rw [hRaw_fix s x h0]; exact x.2
      · rcases (hE (p.1.1, p.2.1)).mp hp with hp_eq | hp'
        · have hp_ac : p = (aV, cV) := Prod.ext (Subtype.ext (Prod.mk.inj hp_eq).1)
            (Subtype.ext (Prod.mk.inj hp_eq).2)
          subst hp_ac
          rw [show x = scMap1 F.toSC ⟨(aV, cV), hp⟩ t from Subtype.ext hx,
            hac_as_tri hp t, hRaw_tri]
          exact Or.inr (Or.inr ⟨(aV, bV, cV), hqF, _, rfl⟩)
        · rw [hRaw_fix s x (by rw [hx]; exact hedge_zero hp' t)]; exact x.2
      · rcases (hT (q.1.1, q.2.1.1, q.2.2.1)).mp hq with hq_eq | hq'
        · have h1 := (Prod.mk.inj hq_eq).1
          have h2 := (Prod.mk.inj (Prod.mk.inj hq_eq).2).1
          have h3 := (Prod.mk.inj (Prod.mk.inj hq_eq).2).2
          have hq_abc : q = (aV, bV, cV) :=
            Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext h2) (Subtype.ext h3))
          subst hq_abc
          rw [show x = scMap2 F.toSC ⟨(aV, bV, cV), hq⟩ t from Subtype.ext hx, hRaw_tri]
          exact Or.inr (Or.inr ⟨(aV, bV, cV), hqF, _, rfl⟩)
        · rw [hRaw_fix s x (by rw [hx]; exact htri_zero hq' t)]; exact x.2
    let H : unitInterval × SCRealiz F.toSC → SCRealiz F.toSC := fun sx => ⟨hRaw sx, hRaw_mem sx⟩
    have hH_cont : Continuous H := by
      refine scRealiz_prod_continuous H (fun v => ?_) (fun p => ?_) (fun q => ?_)
      · have heq : (fun s => H (s, scMap0 F.toSC v)) = fun _ => scMap0 F.toSC v := by
          ext s : 1; apply Subtype.ext; apply hRaw_fix
          by_cases hva : a = v.1
          · right; simp [scMap0, ptFun, cV, sub_mk_eq, show c ≠ v.1 from fun h =>
              hac_ne (hva.trans h.symm)]
          · left; simp [scMap0, ptFun, aV, sub_mk_eq, hva]
        rw [heq]; exact continuous_const
      · rcases (hE (p.1.1.1, p.1.2.1)).mp p.2 with hp_eq | hp'
        · have heq : (fun st : unitInterval × StdSimp 1 => H (st.1, scMap1 F.toSC p st.2)) =
              fun st => scMap2 F.toSC ⟨(aV, bV, cV), hqF⟩ (horn2 (st.1, lift12 st.2)) := by
            rcases p with ⟨p1, hp2⟩
            have hp_ac : p1 = (aV, cV) := Prod.ext (Subtype.ext (Prod.mk.inj hp_eq).1)
              (Subtype.ext (Prod.mk.inj hp_eq).2)
            subst hp_ac
            ext ⟨s, t⟩ : 1; apply Subtype.ext
            ext z; change hRaw (s, scMap1 F.toSC ⟨(aV, cV), hp2⟩ t) z = _
            rw [hac_as_tri hp2 t, hRaw_tri]; rfl
          rw [heq]
          exact (scMap2_continuous F.toSC _).comp
            (hhorn2.comp (continuous_id.prodMap hlift12))
        · have heq : (fun st : unitInterval × StdSimp 1 => H (st.1, scMap1 F.toSC p st.2)) =
              fun st => scMap1 F.toSC p st.2 := by
            ext ⟨s, t⟩ : 1; exact Subtype.ext (hRaw_fix s _ (hedge_zero hp' t))
          rw [heq]; exact (scMap1_continuous F.toSC p).comp continuous_snd
      · rcases (hT (q.1.1.1, q.1.2.1.1, q.1.2.2.1)).mp q.2 with hq_eq | hq'
        · have heq : (fun st : unitInterval × StdSimp 2 => H (st.1, scMap2 F.toSC q st.2)) =
              fun st => scMap2 F.toSC ⟨(aV, bV, cV), hqF⟩ (horn2 st) := by
            rcases q with ⟨q1, hq2⟩
            have h1 := (Prod.mk.inj hq_eq).1
            have h2 := (Prod.mk.inj (Prod.mk.inj hq_eq).2).1
            have h3 := (Prod.mk.inj (Prod.mk.inj hq_eq).2).2
            have hq_abc : q1 = (aV, bV, cV) :=
              Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext h2) (Subtype.ext h3))
            subst hq_abc
            ext ⟨s, t⟩ : 1; exact Subtype.ext (hRaw_tri s t)
          rw [heq]; exact (scMap2_continuous F.toSC _).comp hhorn2
        · have heq : (fun st : unitInterval × StdSimp 2 => H (st.1, scMap2 F.toSC q st.2)) =
              fun st => scMap2 F.toSC q st.2 := by
            ext ⟨s, t⟩ : 1; exact Subtype.ext (hRaw_fix s _ (htri_zero hq' t))
          rw [heq]; exact (scMap2_continuous F.toSC q).comp continuous_snd
    let retRaw : SCRealiz F.toSC → F'.toSC.V → ℝ := fun x z => hRaw (1, x) ⟨z.1, hle.1 z.2⟩
    have hhorn_ret : ∀ t : StdSimp 2,
        isSC2Point F'.toSC (fun z => triFun (aV, bV, cV) (horn2 (1, t)) ⟨z.1, hle.1 z.2⟩) := by
      intro t
      by_cases h02 : t.1 0 ≤ t.1 2
      · have hm : (horn2 (1, t)).1 0 = 0 := by simp [horn2, min_eq_left h02]
        let t' : StdSimp 1 := ⟨![(horn2 (1, t)).1 1, (horn2 (1, t)).1 2],
          fun i => by fin_cases i; exacts [(horn2 (1, t)).2.1 1, (horn2 (1, t)).2.1 2],
          by have h3 : (horn2 (1, t)).1 0 + (horn2 (1, t)).1 1 + (horn2 (1, t)).1 2 = 1 := by
               simpa [Fin.sum_univ_three] using (horn2 (1, t)).2.2
             simp [Fin.sum_univ_two]; linarith⟩
        refine Or.inr (Or.inl ⟨(bV', cV'), hbc, t', funext fun z => ?_⟩)
        simp [triFun, edgeFun, t', hm, aV, bV, cV, bV', cV', sub_eq_mk]
      · have h20 : t.1 2 ≤ t.1 0 := le_of_not_ge h02
        have hm : (horn2 (1, t)).1 2 = 0 := by simp [horn2, min_eq_right h20]
        let t' : StdSimp 1 := ⟨![(horn2 (1, t)).1 0, (horn2 (1, t)).1 1],
          fun i => by fin_cases i; exacts [(horn2 (1, t)).2.1 0, (horn2 (1, t)).2.1 1],
          by have h3 : (horn2 (1, t)).1 0 + (horn2 (1, t)).1 1 + (horn2 (1, t)).1 2 = 1 := by
               simpa [Fin.sum_univ_three] using (horn2 (1, t)).2.2
             simp [Fin.sum_univ_two]; linarith⟩
        refine Or.inr (Or.inl ⟨(aV', bV'), hab, t', funext fun z => ?_⟩)
        simp [triFun, edgeFun, t', hm, aV, bV, cV, aV', bV', sub_eq_mk]
    have hret_mem : ∀ x : SCRealiz F.toSC, isSC2Point F'.toSC (retRaw x) := fun x => by
      rcases x.2 with ⟨v, hx⟩ | ⟨p, hp, t, hx⟩ | ⟨q, hq, t, hx⟩
      · have hfix : hRaw (1, x) = x.1 := hRaw_fix 1 x (by
          by_cases hva : a = v.1
          · right; simp [hx, ptFun, cV, sub_mk_eq, show c ≠ v.1 from fun h =>
              hac_ne (hva.trans h.symm)]
          · left; simp [hx, ptFun, aV, sub_mk_eq, hva])
        left; refine ⟨⟨v.1, hV ▸ v.2⟩, funext fun z => ?_⟩
        simp [retRaw, hfix, hx, ptFun, sub_mk_eq, sub_eq_mk]
      · rcases (hE (p.1.1, p.2.1)).mp hp with hp_eq | hp'
        · have hp_ac : p = (aV, cV) := Prod.ext (Subtype.ext (Prod.mk.inj hp_eq).1)
            (Subtype.ext (Prod.mk.inj hp_eq).2)
          subst hp_ac
          have heq : retRaw x =
              fun z => triFun (aV, bV, cV) (horn2 (1, lift12 t)) ⟨z.1, hle.1 z.2⟩ := by
            ext z; change hRaw (1, x) _ = _
            rw [show x = scMap1 F.toSC ⟨(aV, cV), hp⟩ t from Subtype.ext hx,
              hac_as_tri hp t, hRaw_tri]
          rw [heq]; exact hhorn_ret (lift12 t)
        · have hfix : hRaw (1, x) = x.1 := hRaw_fix 1 x (by rw [hx]; exact hedge_zero hp' t)
          right; left
          refine ⟨(⟨p.1.1, hV ▸ p.1.2⟩, ⟨p.2.1, hV ▸ p.2.2⟩), hp', t, funext fun z => ?_⟩
          simp [retRaw, hfix, hx, edgeFun, sub_mk_eq, sub_eq_mk]
      · rcases (hT (q.1.1, q.2.1.1, q.2.2.1)).mp hq with hq_eq | hq'
        · have h1 := (Prod.mk.inj hq_eq).1
          have h2 := (Prod.mk.inj (Prod.mk.inj hq_eq).2).1
          have h3 := (Prod.mk.inj (Prod.mk.inj hq_eq).2).2
          have hq_abc : q = (aV, bV, cV) :=
            Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext h2) (Subtype.ext h3))
          subst hq_abc
          have heq : retRaw x =
              fun z => triFun (aV, bV, cV) (horn2 (1, t)) ⟨z.1, hle.1 z.2⟩ := by
            ext z; change hRaw (1, x) _ = _
            rw [show x = scMap2 F.toSC ⟨(aV, bV, cV), hq⟩ t from Subtype.ext hx, hRaw_tri]
          rw [heq]; exact hhorn_ret t
        · have hfix : hRaw (1, x) = x.1 := hRaw_fix 1 x (by rw [hx]; exact htri_zero hq' t)
          right; right
          refine ⟨(⟨q.1.1, hV ▸ q.1.2⟩, ⟨q.2.1.1, hV ▸ q.2.1.2⟩, ⟨q.2.2.1, hV ▸ q.2.2.2⟩),
            hq', t, funext fun z => ?_⟩
          simp [retRaw, hfix, hx, triFun, sub_mk_eq, sub_eq_mk]
    let ret : SCRealiz F.toSC → SCRealiz F'.toSC := fun x => ⟨retRaw x, hret_mem x⟩
    let hornF : StdSimp 2 → SCRealiz F'.toSC := fun t =>
      ⟨fun z => triFun (aV, bV, cV) (horn2 (1, t)) ⟨z.1, hle.1 z.2⟩, hhorn_ret t⟩
    have hhorn_cont : Continuous hornF := by
      let fBC : {t : StdSimp 2 // t.1 0 ≤ t.1 2} → SCRealiz F'.toSC := fun t =>
        scMap1 F'.toSC ⟨(bV', cV'), hbc⟩
          ⟨![t.1.1 1 + 2 * t.1.1 0, t.1.1 2 - t.1.1 0],
            fun i => by fin_cases i <;> (dsimp; linarith [t.1.2.1 0, t.1.2.1 1, t.2]),
            by
              have h3 : t.1.1 0 + t.1.1 1 + t.1.1 2 = 1 := by
                simpa [Fin.sum_univ_three] using t.1.2.2
              simp [Fin.sum_univ_two]; linarith [t.2]⟩
      let fAB : {t : StdSimp 2 // t.1 2 ≤ t.1 0} → SCRealiz F'.toSC := fun t =>
        scMap1 F'.toSC ⟨(aV', bV'), hab⟩
          ⟨![t.1.1 0 - t.1.1 2, t.1.1 1 + 2 * t.1.1 2],
            fun i => by fin_cases i <;> (dsimp; linarith [t.1.2.1 1, t.1.2.1 2, t.2]),
            by
              have h3 : t.1.1 0 + t.1.1 1 + t.1.1 2 = 1 := by
                simpa [Fin.sum_univ_three] using t.1.2.2
              simp [Fin.sum_univ_two]; linarith [t.2]⟩
      have c0 : Continuous (fun t : StdSimp 2 => t.1 0) :=
        (continuous_apply 0).comp continuous_subtype_val
      have c1 : Continuous (fun t : StdSimp 2 => t.1 1) :=
        (continuous_apply 1).comp continuous_subtype_val
      have c2 : Continuous (fun t : StdSimp 2 => t.1 2) :=
        (continuous_apply 2).comp continuous_subtype_val
      have hBC : Continuous (fun t : StdSimp 2 =>
          scMap1 F'.toSC ⟨(bV', cV'), hbc⟩
            ⟨![t.1 1 + t.1 0 + min (t.1 0) (t.1 2), t.1 2 - min (t.1 0) (t.1 2)],
              fun i => by
                have hm0 : 0 ≤ min (t.1 0) (t.1 2) := le_min (t.2.1 0) (t.2.1 2)
                fin_cases i <;>
                  (dsimp; linarith [t.2.1 0, t.2.1 1, t.2.1 2, hm0, min_le_right (t.1 0) (t.1 2)]),
              by have h3 : t.1 0 + t.1 1 + t.1 2 = 1 := by simpa [Fin.sum_univ_three] using t.2.2
                 rw [Fin.sum_univ_two]; dsimp; linarith⟩) :=
        (scMap1_continuous F'.toSC _).comp (stdSimp1_cont_of_coords _
          ((c1.add c0).add (c0.min c2)) (c2.sub (c0.min c2)))
      have hAB : Continuous (fun t : StdSimp 2 =>
          scMap1 F'.toSC ⟨(aV', bV'), hab⟩
            ⟨![t.1 0 - min (t.1 0) (t.1 2), t.1 1 + t.1 2 + min (t.1 0) (t.1 2)],
              fun i => by
                have hm0 : 0 ≤ min (t.1 0) (t.1 2) := le_min (t.2.1 0) (t.2.1 2)
                fin_cases i <;>
                  (dsimp; linarith [t.2.1 0, t.2.1 1, t.2.1 2, hm0, min_le_left (t.1 0) (t.1 2)]),
              by have h3 : t.1 0 + t.1 1 + t.1 2 = 1 := by simpa [Fin.sum_univ_three] using t.2.2
                 rw [Fin.sum_univ_two]; dsimp; linarith⟩) :=
        (scMap1_continuous F'.toSC _).comp (stdSimp1_cont_of_coords _
          (c0.sub (c0.min c2)) ((c1.add c2).add (c0.min c2)))
      have hif : Continuous (fun t : StdSimp 2 => if t.1 0 ≤ t.1 2 then
          scMap1 F'.toSC ⟨(bV', cV'), hbc⟩
            ⟨![t.1 1 + t.1 0 + min (t.1 0) (t.1 2), t.1 2 - min (t.1 0) (t.1 2)],
              fun i => by
                have hm0 : 0 ≤ min (t.1 0) (t.1 2) := le_min (t.2.1 0) (t.2.1 2)
                fin_cases i <;>
                  (dsimp; linarith [t.2.1 0, t.2.1 1, t.2.1 2, hm0, min_le_right (t.1 0) (t.1 2)]),
              by have h3 : t.1 0 + t.1 1 + t.1 2 = 1 := by simpa [Fin.sum_univ_three] using t.2.2
                 rw [Fin.sum_univ_two]; dsimp; linarith⟩
        else
          scMap1 F'.toSC ⟨(aV', bV'), hab⟩
            ⟨![t.1 0 - min (t.1 0) (t.1 2), t.1 1 + t.1 2 + min (t.1 0) (t.1 2)],
              fun i => by
                have hm0 : 0 ≤ min (t.1 0) (t.1 2) := le_min (t.2.1 0) (t.2.1 2)
                fin_cases i <;>
                  (dsimp; linarith [t.2.1 0, t.2.1 1, t.2.1 2, hm0, min_le_left (t.1 0) (t.1 2)]),
              by have h3 : t.1 0 + t.1 1 + t.1 2 = 1 := by simpa [Fin.sum_univ_three] using t.2.2
                 rw [Fin.sum_univ_two]; dsimp; linarith⟩) :=
        Continuous.if_le hBC hAB c0 c2 fun t ht => by
          apply Subtype.ext; ext z
          simp [scMap1, edgeFun, ht, aV', bV', cV', sub_eq_mk]
      refine hif.congr fun t => ?_
      have h1coe : ((1 : unitInterval) : ℝ) = 1 := rfl
      have hv2 : ∀ p q r : ℝ, (![p, q, r] : Fin 3 → ℝ) 2 = r := fun _ _ _ => rfl
      by_cases ht : t.1 0 ≤ t.1 2
      · rw [if_pos ht]; apply Subtype.ext; ext z
        dsimp only [hornF, horn2, scMap1, triFun, edgeFun, aV, bV, cV, aV', bV', cV']
        simp only [min_eq_left ht, h1coe, one_mul, sub_eq_mk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hv2]
        split_ifs <;> ring
      · have ht' : t.1 2 ≤ t.1 0 := le_of_not_ge ht
        rw [if_neg ht]; apply Subtype.ext; ext z
        dsimp only [hornF, horn2, scMap1, triFun, edgeFun, aV, bV, cV, aV', bV', cV']
        simp only [min_eq_right ht', h1coe, one_mul, sub_eq_mk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hv2]
        split_ifs <;> ring
    have hret_cont : Continuous ret := by
      rw [scRealiz_continuous_iff]
      refine ⟨fun p => ?_, fun q => ?_⟩
      · rcases (hE (p.1.1.1, p.1.2.1)).mp p.2 with hp_eq | hp'
        · suffices ret ∘ scMap1 F.toSC p = hornF ∘ lift12 by
            rw [this]; exact hhorn_cont.comp hlift12
          ext t : 1
          rcases p with ⟨p1, hp2⟩
          have hp_ac : p1 = (aV, cV) := Prod.ext (Subtype.ext (Prod.mk.inj hp_eq).1)
            (Subtype.ext (Prod.mk.inj hp_eq).2)
          subst hp_ac
          apply Subtype.ext; ext z
          change hRaw (1, scMap1 F.toSC ⟨(aV, cV), hp2⟩ t) _ = triFun _ _ _
          rw [hac_as_tri hp2 t, hRaw_tri]
        · refine (scMap1_continuous F'.toSC
            ⟨(⟨p.1.1.1, hV ▸ p.1.1.2⟩, ⟨p.1.2.1, hV ▸ p.1.2.2⟩), hp'⟩).congr fun t => ?_
          apply Subtype.ext; ext z
          have hfix := hRaw_fix 1 (scMap1 F.toSC p t) (hedge_zero hp' t)
          change _ = hRaw (1, scMap1 F.toSC p t) _
          rw [hfix]; simp [scMap1, edgeFun, sub_mk_eq, sub_eq_mk]
      · rcases (hT (q.1.1.1, q.1.2.1.1, q.1.2.2.1)).mp q.2 with hq_eq | hq'
        · suffices ret ∘ scMap2 F.toSC q = hornF by rw [this]; exact hhorn_cont
          ext t : 1
          rcases q with ⟨q1, hq2⟩
          have h1 := (Prod.mk.inj hq_eq).1
          have h2 := (Prod.mk.inj (Prod.mk.inj hq_eq).2).1
          have h3 := (Prod.mk.inj (Prod.mk.inj hq_eq).2).2
          have hq_abc : q1 = (aV, bV, cV) :=
            Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext h2) (Subtype.ext h3))
          subst hq_abc
          apply Subtype.ext; ext z
          change hRaw (1, scMap2 F.toSC ⟨(aV, bV, cV), hq2⟩ t) _ = triFun _ _ _
          rw [hRaw_tri]
        · refine (scMap2_continuous F'.toSC
            ⟨(⟨q.1.1.1, hV ▸ q.1.1.2⟩, ⟨q.1.2.1.1, hV ▸ q.1.2.1.2⟩,
              ⟨q.1.2.2.1, hV ▸ q.1.2.2.2⟩), hq'⟩).congr fun t => ?_
          apply Subtype.ext; ext z
          have hfix := hRaw_fix 1 (scMap2 F.toSC q t) (htri_zero hq' t)
          change _ = hRaw (1, scMap2 F.toSC q t) _
          rw [hfix]; simp [scMap2, triFun, sub_mk_eq, sub_eq_mk]
    exact @contractible_of_retract_homotopy _ _ _ _ ih (FinSub.inclLe hle)
      (FinSub.inclLe_continuous hle) ret hret_cont H hH_cont
      (fun x => by apply Subtype.ext; ext z; simp only [H, hRaw, Set.Icc.coe_zero, zero_mul,
        sub_zero, add_zero, mul_zero]; split_ifs <;> rfl)
      (fun x => by
        apply Subtype.ext; ext z
        have hz' : z.1 ∈ F'.V0 := hV ▸ z.2
        dsimp only [H, FinSub.inclLe, ret, retRaw]; rw [dif_pos hz'])

/-! ### Locally collapsible 2-complexes are contractible -/

private lemma contractible_of_locally_collapsible (K : OrdSC2) (v0 : K.V)
    (hloc : ∀ F : FinSub K, ∃ (Q : FinSub K) (r : K.V), F.Le Q ∧ IsCollapsibleTo Q r) :
    ContractibleSpace (SCRealiz K) := by
  classical
  let fVert : K.V → FinSub K := fun v => (FinSub.point K v0).union (FinSub.point K v)
  choose Q0 r0 hQ0_le hQ0_col using fun v : K.V => hloc (fVert v)
  have hpath0 : ∀ v : K.V, ∃ g : C(unitInterval, SCRealiz (Q0 v).toSC),
      (Q0 v).incl (g 0) = scMap0 K v ∧ (Q0 v).incl (g 1) = scMap0 K v0 := fun v => by
    have : ContractibleSpace (SCRealiz (Q0 v).toSC) := (hQ0_col v).contractible
    have hv0 : v0 ∈ (Q0 v).V0 :=
        (hQ0_le v).1 (Finset.mem_union_left _ (Finset.mem_singleton_self _))
    have hv : v ∈ (Q0 v).V0 :=
        (hQ0_le v).1 (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    obtain ⟨γ⟩ := PathConnectedSpace.joined
      (scMap0 (Q0 v).toSC ⟨v, hv⟩) (scMap0 (Q0 v).toSC ⟨v0, hv0⟩)
    refine ⟨γ, ?_, ?_⟩
    · change (Q0 v).incl (γ 0) = _; rw [show γ 0 = _ from γ.source]
      apply Subtype.ext; ext z; by_cases hz : z ∈ (Q0 v).V0
      · simp [FinSub.incl, scMap0, ptFun, hz]
      · simp [FinSub.incl, scMap0, ptFun, hz, show z ≠ v from fun h => hz (h ▸ hv)]
    · change (Q0 v).incl (γ 1) = _; rw [show γ 1 = _ from γ.target]
      apply Subtype.ext; ext z; by_cases hz : z ∈ (Q0 v).V0
      · simp [FinSub.incl, scMap0, ptFun, hz]
      · simp [FinSub.incl, scMap0, ptFun, hz, show z ≠ v0 from fun h => hz (h ▸ hv0)]
  choose g0 hg0_0 hg0_1 using hpath0
  let H0 : K.V → unitInterval → SCRealiz K := fun v s => (Q0 v).incl (g0 v s)
  let fEdge : K.E → FinSub K := fun p =>
    ((FinSub.point K v0).union (FinSub.ofEdge K p)).union ((Q0 p.1.1).union (Q0 p.1.2))
  choose Q1 r1 hQ1_le hQ1_col using fun p : K.E => hloc (fEdge p)
  have hext1 : ∀ p : K.E, ∃ g : unitInterval × StdSimp 1 → SCRealiz (Q1 p).toSC,
      Continuous g ∧
      (∀ t, (Q1 p).incl (g (0, t)) = scMap1 K p t) ∧
      (∀ t, (Q1 p).incl (g (1, t)) = scMap0 K v0) ∧
      (∀ (s : unitInterval) (t : StdSimp 1), t.1 1 = 0 → (Q1 p).incl (g (s, t)) = H0 p.1.1 s) ∧
      (∀ (s : unitInterval) (t : StdSimp 1), t.1 0 = 0 → (Q1 p).incl (g (s, t)) = H0 p.1.2 s) := by
    intro p
    have : ContractibleSpace (SCRealiz (Q1 p).toSC) := (hQ1_col p).contractible
    have hle_pt : (FinSub.point K v0).Le (Q1 p) := FinSub.le_trans
      (FinSub.le_trans (FinSub.le_union_left _ _) (FinSub.le_union_left _ _)) (hQ1_le p)
    have hle_e : (FinSub.ofEdge K p).Le (Q1 p) := FinSub.le_trans
      (FinSub.le_trans (FinSub.le_union_right _ _) (FinSub.le_union_left _ _)) (hQ1_le p)
    have hle_u : (Q0 p.1.1).Le (Q1 p) := FinSub.le_trans
      (FinSub.le_trans (FinSub.le_union_left _ _) (FinSub.le_union_right _ _)) (hQ1_le p)
    have hle_w : (Q0 p.1.2).Le (Q1 p) := FinSub.le_trans
      (FinSub.le_trans (FinSub.le_union_right _ _) (FinSub.le_union_right _ _)) (hQ1_le p)
    have hv0 : v0 ∈ (Q1 p).V0 := hle_pt.1 (Finset.mem_singleton_self v0)
    have hpQ : p.1 ∈ (Q1 p).E1 := hle_e.2.1 (Finset.mem_singleton_self p.1)
    let pQ : (Q1 p).toSC.E :=
      ⟨(⟨p.1.1, ((Q1 p).e_verts hpQ).1⟩, ⟨p.1.2, ((Q1 p).e_verts hpQ).2⟩), hpQ⟩
    let b0 : unitInterval × StdSimp 1 → SCRealiz (Q1 p).toSC := fun q => scMap1 (Q1 p).toSC pQ q.2
    let b1 : unitInterval × StdSimp 1 → SCRealiz (Q1 p).toSC :=
      fun _ => scMap0 (Q1 p).toSC ⟨v0, hv0⟩
    let bu : unitInterval × StdSimp 1 → SCRealiz (Q1 p).toSC :=
      fun q => FinSub.inclLe hle_u (g0 p.1.1 q.1)
    let bw : unitInterval × StdSimp 1 → SCRealiz (Q1 p).toSC :=
      fun q => FinSub.inclLe hle_w (g0 p.1.2 q.1)
    have hincl_b0 : ∀ q, (Q1 p).incl (b0 q) = scMap1 K p q.2 := fun q => by
      apply Subtype.ext; ext z; by_cases hz : z ∈ (Q1 p).V0
      · simp [b0, pQ, FinSub.incl, scMap1, edgeFun, hz]
      · simp [b0, pQ, FinSub.incl, scMap1, edgeFun, hz,
          show z ≠ p.1.1 from fun h => hz (h ▸ ((Q1 p).e_verts hpQ).1),
          show z ≠ p.1.2 from fun h => hz (h ▸ ((Q1 p).e_verts hpQ).2)]
    have hincl_b1 : ∀ q, (Q1 p).incl (b1 q) = scMap0 K v0 := fun _ => by
      apply Subtype.ext; ext z; by_cases hz : z ∈ (Q1 p).V0
      · simp [b1, FinSub.incl, scMap0, ptFun, hz]
      · simp [b1, FinSub.incl, scMap0, ptFun, hz, show z ≠ v0 from fun h => hz (h ▸ hv0)]
    have hincl_bu : ∀ q, (Q1 p).incl (bu q) = H0 p.1.1 q.1 := fun q =>
      FinSub.incl_inclLe hle_u (g0 p.1.1 q.1)
    have hincl_bw : ∀ q, (Q1 p).incl (bw q) = H0 p.1.2 q.1 := fun q =>
      FinSub.incl_inclLe hle_w (g0 p.1.2 q.1)
    let C0 : Set (prismBdry 1) := {x | (x.1.1 : ℝ) = 0}
    let C1 : Set (prismBdry 1) := {x | (x.1.1 : ℝ) = 1}
    let Cu : Set (prismBdry 1) := {x | x.1.2.1 1 = 0}
    let Cw : Set (prismBdry 1) := {x | x.1.2.1 0 = 0}
    have hC0 : IsClosed C0 :=
      isClosed_eq (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
        continuous_const
    have hC1 : IsClosed C1 :=
      isClosed_eq (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
        continuous_const
    have hCu : IsClosed Cu := isClosed_eq
      ((continuous_apply 1).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
      continuous_const
    have hCw : IsClosed Cw := isClosed_eq
      ((continuous_apply 0).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
      continuous_const
    let bdry : prismBdry 1 → SCRealiz (Q1 p).toSC := fun x =>
      if x ∈ C0 then b0 x.1 else if x ∈ C1 then b1 x.1 else if x ∈ Cu then bu x.1 else bw x.1
    have hsum1 : ∀ t : StdSimp 1, t.1 0 + t.1 1 = 1 := fun t => by
      simpa [Fin.sum_univ_two] using t.2.2
    have ht_u : ∀ t : StdSimp 1, t.1 1 = 0 → scMap1 K p t = scMap0 K p.1.1 := fun t ht => by
      have ht0 : t.1 0 = 1 := by linarith [hsum1 t]
      apply Subtype.ext; ext z; simp [scMap1, scMap0, edgeFun, ptFun, ht, ht0]
    have ht_w : ∀ t : StdSimp 1, t.1 0 = 0 → scMap1 K p t = scMap0 K p.1.2 := fun t ht => by
      have ht1 : t.1 1 = 1 := by linarith [hsum1 t]
      apply Subtype.ext; ext z; simp [scMap1, scMap0, edgeFun, ptFun, ht, ht1]
    have hb_C0 : ∀ x ∈ C0, bdry x = b0 x.1 := fun x hx => if_pos hx
    have hb_C1 : ∀ x ∈ C1, bdry x = b1 x.1 := fun x hx => by
      have hn0 : x ∉ C0 := fun h0 => one_ne_zero ((hx : (x.1.1 : ℝ) = 1).symm.trans h0)
      simp [bdry, hn0, hx]
    have hb_Cu : ∀ x ∈ Cu, bdry x = bu x.1 := fun x hx => by
      apply (Q1 p).incl_injective
      by_cases h0 : x ∈ C0
      · have hs : x.1.1 = 0 := Subtype.ext h0
        simp [bdry, h0, hincl_b0, hincl_bu, ht_u x.1.2 hx, hs, H0, hg0_0]
      · by_cases h1 : x ∈ C1
        · have hs : x.1.1 = 1 := Subtype.ext h1
          simp [bdry, h0, h1, hincl_b1, hincl_bu, hs, H0, hg0_1]
        · simp [bdry, h0, h1, hx]
    have hb_Cw : ∀ x ∈ Cw, bdry x = bw x.1 := fun x hx => by
      apply (Q1 p).incl_injective
      by_cases h0 : x ∈ C0
      · have hs : x.1.1 = 0 := Subtype.ext h0
        simp [bdry, h0, hincl_b0, hincl_bw, ht_w x.1.2 hx, hs, H0, hg0_0]
      · by_cases h1 : x ∈ C1
        · have hs : x.1.1 = 1 := Subtype.ext h1
          simp [bdry, h0, h1, hincl_b1, hincl_bw, hs, H0, hg0_1]
        · by_cases hu : x ∈ Cu
          · linarith [hsum1 x.1.2, show x.1.2.1 0 = 0 from hx, show x.1.2.1 1 = 0 from hu]
          · simp [bdry, h0, h1, hu]
    have hbdry_cont : Continuous bdry := by
      rw [continuous_iff_isClosed]
      intro S hS
      have hcover : bdry ⁻¹' S =
          (C0 ∩ (fun x : prismBdry 1 => b0 x.1) ⁻¹' S) ∪
          (C1 ∩ (fun x : prismBdry 1 => b1 x.1) ⁻¹' S) ∪
          (Cu ∩ (fun x : prismBdry 1 => bu x.1) ⁻¹' S) ∪
          (Cw ∩ (fun x : prismBdry 1 => bw x.1) ⁻¹' S) := by
        ext x
        have hmem : x ∈ C0 ∨ x ∈ C1 ∨ x ∈ Cu ∨ x ∈ Cw := by
          rcases x.2 with h0 | h1 | ⟨i, hi⟩
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · fin_cases i
            · exact Or.inr (Or.inr (Or.inr hi))
            · exact Or.inr (Or.inr (Or.inl hi))
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff]
        constructor
        · intro hxS
          rcases hmem with h | h | h | h
          · exact Or.inl (Or.inl (Or.inl ⟨h, hb_C0 x h ▸ hxS⟩))
          · exact Or.inl (Or.inl (Or.inr ⟨h, hb_C1 x h ▸ hxS⟩))
          · exact Or.inl (Or.inr ⟨h, hb_Cu x h ▸ hxS⟩)
          · exact Or.inr ⟨h, hb_Cw x h ▸ hxS⟩
        · rintro (((⟨h, hS'⟩ | ⟨h, hS'⟩) | ⟨h, hS'⟩) | ⟨h, hS'⟩)
          · rwa [hb_C0 x h]
          · rwa [hb_C1 x h]
          · rwa [hb_Cu x h]
          · rwa [hb_Cw x h]
      rw [hcover]
      have hc0 : Continuous (fun x : prismBdry 1 => b0 x.1) :=
        (scMap1_continuous _ _).comp (continuous_snd.comp continuous_subtype_val)
      have hc1 : Continuous (fun x : prismBdry 1 => b1 x.1) := continuous_const
      have hcu : Continuous (fun x : prismBdry 1 => bu x.1) :=
        (FinSub.inclLe_continuous hle_u).comp
          ((g0 p.1.1).continuous.comp (continuous_fst.comp continuous_subtype_val))
      have hcw : Continuous (fun x : prismBdry 1 => bw x.1) :=
        (FinSub.inclLe_continuous hle_w).comp
          ((g0 p.1.2).continuous.comp (continuous_fst.comp continuous_subtype_val))
      exact (((hC0.inter (hS.preimage hc0)).union (hC1.inter (hS.preimage hc1))).union
        (hCu.inter (hS.preimage hcu))).union (hCw.inter (hS.preimage hcw))
    obtain ⟨g, hg_cont, hg_bdry⟩ := extend_prism_of_contractible bdry hbdry_cont
    refine ⟨g, hg_cont, fun t => ?_, fun t => ?_, fun s t ht => ?_, fun s t ht => ?_⟩
    · have hm : ((0 : unitInterval), t) ∈ prismBdry 1 := Or.inl rfl
      rw [show (Q1 p).incl (g (0, t)) = (Q1 p).incl (g (⟨(0, t), hm⟩ : prismBdry 1).1) from rfl,
        hg_bdry ⟨(0, t), hm⟩, hb_C0 ⟨(0, t), hm⟩ rfl, hincl_b0 _]
    · have hm : ((1 : unitInterval), t) ∈ prismBdry 1 := Or.inr (Or.inl rfl)
      rw [show (Q1 p).incl (g (1, t)) = (Q1 p).incl (g (⟨(1, t), hm⟩ : prismBdry 1).1) from rfl,
        hg_bdry ⟨(1, t), hm⟩, hb_C1 ⟨(1, t), hm⟩ rfl, hincl_b1 (1, t)]
    · have hm : (s, t) ∈ prismBdry 1 := Or.inr (Or.inr ⟨1, ht⟩)
      rw [show (Q1 p).incl (g (s, t)) = (Q1 p).incl (g (⟨(s, t), hm⟩ : prismBdry 1).1) from rfl,
        hg_bdry ⟨(s, t), hm⟩, hb_Cu ⟨(s, t), hm⟩ ht, hincl_bu _]
    · have hm : (s, t) ∈ prismBdry 1 := Or.inr (Or.inr ⟨0, ht⟩)
      rw [show (Q1 p).incl (g (s, t)) = (Q1 p).incl (g (⟨(s, t), hm⟩ : prismBdry 1).1) from rfl,
        hg_bdry ⟨(s, t), hm⟩, hb_Cw ⟨(s, t), hm⟩ ht, hincl_bw _]
  choose g1 hg1_cont hg1_0 hg1_1 hg1_u hg1_w using hext1
  let H1 : ∀ p : K.E, unitInterval × StdSimp 1 → SCRealiz K := fun p q => (Q1 p).incl (g1 p q)
  have hH1_cont : ∀ p : K.E, Continuous (H1 p) := fun p =>
    (Q1 p).incl_continuous.comp (hg1_cont p)
  let face0 : {t : StdSimp 2 // t.1 0 = 0} → StdSimp 1 := fun t =>
    ⟨![t.1.1 1, t.1.1 2], fun i => by fin_cases i; exacts [t.1.2.1 1, t.1.2.1 2], by
      have h3 : t.1.1 0 + t.1.1 1 + t.1.1 2 = 1 := by simpa [Fin.sum_univ_three] using t.1.2.2
      have h0 : t.1.1 0 = 0 := t.2
      simp [Fin.sum_univ_two]; linarith⟩
  let face1 : {t : StdSimp 2 // t.1 1 = 0} → StdSimp 1 := fun t =>
    ⟨![t.1.1 0, t.1.1 2], fun i => by fin_cases i; exacts [t.1.2.1 0, t.1.2.1 2], by
      have h3 : t.1.1 0 + t.1.1 1 + t.1.1 2 = 1 := by simpa [Fin.sum_univ_three] using t.1.2.2
      have h0 : t.1.1 1 = 0 := t.2
      simp [Fin.sum_univ_two]; linarith⟩
  let face2 : {t : StdSimp 2 // t.1 2 = 0} → StdSimp 1 := fun t =>
    ⟨![t.1.1 0, t.1.1 1], fun i => by fin_cases i; exacts [t.1.2.1 0, t.1.2.1 1], by
      have h3 : t.1.1 0 + t.1.1 1 + t.1.1 2 = 1 := by simpa [Fin.sum_univ_three] using t.1.2.2
      have h0 : t.1.1 2 = 0 := t.2
      simp [Fin.sum_univ_two]; linarith⟩
  have hext2 : ∀ q : K.T, ∃ H2 : unitInterval × StdSimp 2 → SCRealiz K,
      Continuous H2 ∧
      (∀ t, H2 (0, t) = scMap2 K q t) ∧
      (∀ t, H2 (1, t) = scMap0 K v0) ∧
      (∀ (s : unitInterval) (t : StdSimp 2) (ht : t.1 0 = 0),
        H2 (s, t) = H1 ⟨(q.1.2.1, q.1.2.2), (K.tri_edges q.2).2.1⟩ (s, face0 ⟨t, ht⟩)) ∧
      (∀ (s : unitInterval) (t : StdSimp 2) (ht : t.1 1 = 0),
        H2 (s, t) = H1 ⟨(q.1.1, q.1.2.2), (K.tri_edges q.2).2.2⟩ (s, face1 ⟨t, ht⟩)) ∧
      (∀ (s : unitInterval) (t : StdSimp 2) (ht : t.1 2 = 0),
        H2 (s, t) = H1 ⟨(q.1.1, q.1.2.1), (K.tri_edges q.2).1⟩ (s, face2 ⟨t, ht⟩)) := by
    intro q
    let e2 : K.E := ⟨(q.1.1, q.1.2.1), (K.tri_edges q.2).1⟩
    let e0 : K.E := ⟨(q.1.2.1, q.1.2.2), (K.tri_edges q.2).2.1⟩
    let e1 : K.E := ⟨(q.1.1, q.1.2.2), (K.tri_edges q.2).2.2⟩
    let fT := ((FinSub.point K v0).union (FinSub.ofTri K q)).union
      (((Q1 e0).union (Q1 e1)).union (Q1 e2))
    obtain ⟨Q2, r2, hQ2_le, hQ2_col⟩ := hloc fT
    have : ContractibleSpace (SCRealiz Q2.toSC) := hQ2_col.contractible
    have hle_pt : (FinSub.point K v0).Le Q2 := FinSub.le_trans
      (FinSub.le_trans (FinSub.le_union_left _ _) (FinSub.le_union_left _ _)) hQ2_le
    have hle_t : (FinSub.ofTri K q).Le Q2 := FinSub.le_trans
      (FinSub.le_trans (FinSub.le_union_right _ _) (FinSub.le_union_left _ _)) hQ2_le
    have hle0 : (Q1 e0).Le Q2 := FinSub.le_trans (FinSub.le_trans
      (FinSub.le_trans (FinSub.le_union_left _ _) (FinSub.le_union_left _ _))
      (FinSub.le_union_right _ _)) hQ2_le
    have hle1 : (Q1 e1).Le Q2 := FinSub.le_trans (FinSub.le_trans
      (FinSub.le_trans (FinSub.le_union_right _ _) (FinSub.le_union_left _ _))
      (FinSub.le_union_right _ _)) hQ2_le
    have hle2 : (Q1 e2).Le Q2 := FinSub.le_trans
      (FinSub.le_trans (FinSub.le_union_right _ _) (FinSub.le_union_right _ _)) hQ2_le
    have hv0 : v0 ∈ Q2.V0 := hle_pt.1 (Finset.mem_singleton_self v0)
    have hqQ : q.1 ∈ Q2.T2 := hle_t.2.2 (Finset.mem_singleton_self q.1)
    have hqte := Q2.t_edges hqQ
    let qQ : Q2.toSC.T := ⟨(⟨q.1.1, (Q2.e_verts hqte.1).1⟩, ⟨q.1.2.1, (Q2.e_verts hqte.1).2⟩,
      ⟨q.1.2.2, (Q2.e_verts hqte.2.1).2⟩), hqQ⟩
    let C0 : Set (prismBdry 2) := {x | (x.1.1 : ℝ) = 0}
    let C1 : Set (prismBdry 2) := {x | (x.1.1 : ℝ) = 1}
    let F0 : Set (prismBdry 2) := {x | x.1.2.1 0 = 0}
    let F1 : Set (prismBdry 2) := {x | x.1.2.1 1 = 0}
    let F2 : Set (prismBdry 2) := {x | x.1.2.1 2 = 0}
    have hC0 : IsClosed C0 :=
      isClosed_eq (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
        continuous_const
    have hC1 : IsClosed C1 :=
      isClosed_eq (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
        continuous_const
    have hFi : ∀ i : Fin 3, IsClosed {x : prismBdry 2 | x.1.2.1 i = 0} := fun i =>
      isClosed_eq ((continuous_apply i).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
        continuous_const
    let b0 : C0 → SCRealiz Q2.toSC := fun x => scMap2 Q2.toSC qQ x.1.1.2
    let b1 : C1 → SCRealiz Q2.toSC := fun _ => scMap0 Q2.toSC ⟨v0, hv0⟩
    let bf0 : F0 → SCRealiz Q2.toSC := fun x =>
      FinSub.inclLe hle0 (g1 e0 (x.1.1.1, face0 ⟨x.1.1.2, x.2⟩))
    let bf1 : F1 → SCRealiz Q2.toSC := fun x =>
      FinSub.inclLe hle1 (g1 e1 (x.1.1.1, face1 ⟨x.1.1.2, x.2⟩))
    let bf2 : F2 → SCRealiz Q2.toSC := fun x =>
      FinSub.inclLe hle2 (g1 e2 (x.1.1.1, face2 ⟨x.1.1.2, x.2⟩))
    have hincl_b0 : ∀ x : C0, Q2.incl (b0 x) = scMap2 K q x.1.1.2 := fun x => by
      apply Subtype.ext; ext z; by_cases hz : z ∈ Q2.V0
      · simp [b0, qQ, FinSub.incl, scMap2, triFun, hz]
      · simp [b0, qQ, FinSub.incl, scMap2, triFun, hz,
          show z ≠ q.1.1 from fun h => hz (h ▸ (Q2.e_verts hqte.1).1),
          show z ≠ q.1.2.1 from fun h => hz (h ▸ (Q2.e_verts hqte.1).2),
          show z ≠ q.1.2.2 from fun h => hz (h ▸ (Q2.e_verts hqte.2.1).2)]
    have hincl_b1 : ∀ x : C1, Q2.incl (b1 x) = scMap0 K v0 := fun _ => by
      apply Subtype.ext; ext z; by_cases hz : z ∈ Q2.V0
      · simp [b1, FinSub.incl, scMap0, ptFun, hz]
      · simp [b1, FinSub.incl, scMap0, ptFun, hz, show z ≠ v0 from fun h => hz (h ▸ hv0)]
    let bdry : prismBdry 2 → SCRealiz Q2.toSC := fun x =>
      if h0 : x ∈ C0 then b0 ⟨x, h0⟩
      else if h1 : x ∈ C1 then b1 ⟨x, h1⟩
      else if hf0 : x ∈ F0 then bf0 ⟨x, hf0⟩
      else if hf1 : x ∈ F1 then bf1 ⟨x, hf1⟩
      else if hf2 : x ∈ F2 then bf2 ⟨x, hf2⟩
      else scMap0 Q2.toSC ⟨v0, hv0⟩
    have hb_C0 : ∀ (x : prismBdry 2) (h : x ∈ C0), bdry x = b0 ⟨x, h⟩ := fun x h => dif_pos h
    have hb_C1 : ∀ (x : prismBdry 2) (h : x ∈ C1), bdry x = b1 ⟨x, h⟩ := fun x h => by
      have hn0 : x ∉ C0 := fun h0 => one_ne_zero ((h : (x.1.1 : ℝ) = 1).symm.trans h0)
      simp [bdry, hn0, h]
    have hb_F0 : ∀ (x : prismBdry 2) (h : x ∈ F0), bdry x = bf0 ⟨x, h⟩ := fun x h => by
      apply Q2.incl_injective
      by_cases h0 : x ∈ C0
      · have hs : x.1.1 = 0 := Subtype.ext h0
        simp only [bdry, dif_pos h0, hincl_b0, bf0, FinSub.incl_inclLe, hs, hg1_0]
        apply Subtype.ext; ext z
        change triFun q.1 x.1.2 z = edgeFun e0.1 (face0 ⟨x.1.2, h⟩) z
        have hx0 : x.1.2.1 0 = 0 := h
        simp [triFun, edgeFun, e0, face0, hx0]
      · by_cases h1 : x ∈ C1
        · have hs : x.1.1 = 1 := Subtype.ext h1
          simp [bdry, h0, h1, hincl_b1, bf0, FinSub.incl_inclLe, hs, hg1_1]
        · simp [bdry, h0, h1, h]
    have hb_F1 : ∀ (x : prismBdry 2) (h : x ∈ F1), bdry x = bf1 ⟨x, h⟩ := fun x h => by
      apply Q2.incl_injective
      by_cases h0 : x ∈ C0
      · have hs : x.1.1 = 0 := Subtype.ext h0
        simp only [bdry, dif_pos h0, hincl_b0, bf1, FinSub.incl_inclLe, hs, hg1_0]
        apply Subtype.ext; ext z
        have hx1 : x.1.2.1 1 = 0 := h
        simp [scMap2, scMap1, triFun, edgeFun, e1, face1, hx1]
      · by_cases h1 : x ∈ C1
        · have hs : x.1.1 = 1 := Subtype.ext h1
          simp [bdry, h0, h1, hincl_b1, bf1, FinSub.incl_inclLe, hs, hg1_1]
        · by_cases hf0 : x ∈ F0
          · simp only [bdry, dif_neg h0, dif_neg h1, dif_pos hf0, bf0, bf1, FinSub.incl_inclLe]
            rw [hg1_w e0 x.1.1 _ (show (face0 ⟨x.1.2, hf0⟩).1 0 = 0 from h),
              hg1_w e1 x.1.1 _ (show (face1 ⟨x.1.2, h⟩).1 0 = 0 from hf0)]
          · simp [bdry, h0, h1, hf0, h]
    have hb_F2 : ∀ (x : prismBdry 2) (h : x ∈ F2), bdry x = bf2 ⟨x, h⟩ := fun x h => by
      apply Q2.incl_injective
      by_cases h0 : x ∈ C0
      · have hs : x.1.1 = 0 := Subtype.ext h0
        simp only [bdry, dif_pos h0, hincl_b0, bf2, FinSub.incl_inclLe, hs, hg1_0]
        apply Subtype.ext; ext z
        have hx2 : x.1.2.1 2 = 0 := h
        simp [scMap2, scMap1, triFun, edgeFun, e2, face2, hx2]
      · by_cases h1 : x ∈ C1
        · have hs : x.1.1 = 1 := Subtype.ext h1
          simp [bdry, h0, h1, hincl_b1, bf2, FinSub.incl_inclLe, hs, hg1_1]
        · by_cases hf0 : x ∈ F0
          · simp only [bdry, dif_neg h0, dif_neg h1, dif_pos hf0, bf0, bf2, FinSub.incl_inclLe]
            rw [hg1_u e0 x.1.1 _ (show (face0 ⟨x.1.2, hf0⟩).1 1 = 0 from h),
              hg1_w e2 x.1.1 _ (show (face2 ⟨x.1.2, h⟩).1 0 = 0 from hf0)]
          · by_cases hf1 : x ∈ F1
            · simp only [bdry, dif_neg h0, dif_neg h1, dif_neg hf0, dif_pos hf1, bf1, bf2,
                FinSub.incl_inclLe]
              rw [hg1_u e1 x.1.1 _ (show (face1 ⟨x.1.2, hf1⟩).1 1 = 0 from h),
                hg1_u e2 x.1.1 _ (show (face2 ⟨x.1.2, h⟩).1 1 = 0 from hf1)]
            · simp [bdry, h0, h1, hf0, hf1, h]
    have hbdry_cont : Continuous bdry := by
      rw [continuous_iff_isClosed]
      intro S hS
      have hpiece : ∀ {A : Set (prismBdry 2)} (hA : IsClosed A) (fn : A → SCRealiz Q2.toSC),
          Continuous fn → IsClosed (Subtype.val '' (fn ⁻¹' S)) := fun hA _ hfn =>
        hA.isClosedEmbedding_subtypeVal.isClosedMap _ (hS.preimage hfn)
      have heq : bdry ⁻¹' S =
          Subtype.val '' (b0 ⁻¹' S) ∪ Subtype.val '' (b1 ⁻¹' S) ∪
          Subtype.val '' (bf0 ⁻¹' S) ∪ Subtype.val '' (bf1 ⁻¹' S) ∪
          Subtype.val '' (bf2 ⁻¹' S) := by
        ext x
        have hmem : x ∈ C0 ∨ x ∈ C1 ∨ x ∈ F0 ∨ x ∈ F1 ∨ x ∈ F2 := by
          rcases x.2 with h0 | h1 | ⟨i, hi⟩
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · fin_cases i
            · exact Or.inr (Or.inr (Or.inl hi))
            · exact Or.inr (Or.inr (Or.inr (Or.inl hi)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr hi)))
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_image]
        constructor
        · intro hx
          rcases hmem with h | h | h | h | h
          · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨x, h⟩, by rwa [← hb_C0 x h], rfl⟩)))
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨x, h⟩, by rwa [← hb_C1 x h], rfl⟩)))
          · exact Or.inl (Or.inl (Or.inr ⟨⟨x, h⟩, by rwa [← hb_F0 x h], rfl⟩))
          · exact Or.inl (Or.inr ⟨⟨x, h⟩, by rwa [← hb_F1 x h], rfl⟩)
          · exact Or.inr ⟨⟨x, h⟩, by rwa [← hb_F2 x h], rfl⟩
        · rintro ((((⟨y, hx, rfl⟩ | ⟨y, hx, rfl⟩) | ⟨y, hx, rfl⟩) | ⟨y, hx, rfl⟩) | ⟨y, hx, rfl⟩)
          · rwa [hb_C0 y y.2]
          · rwa [hb_C1 y y.2]
          · rwa [hb_F0 y y.2]
          · rwa [hb_F1 y y.2]
          · rwa [hb_F2 y y.2]
      rw [heq]
      have cts_t : ∀ {A : Set (prismBdry 2)} (i : Fin 3),
          Continuous (fun x : A => x.1.1.2.1 i) := fun i =>
        (continuous_apply i).comp (continuous_subtype_val.comp
          (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))
      have cts_s : ∀ {A : Set (prismBdry 2)}, Continuous (fun x : A => x.1.1.1) :=
        continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
      have hc0 : Continuous b0 := (scMap2_continuous _ _).comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
      have hcf0 : Continuous bf0 := (FinSub.inclLe_continuous hle0).comp
        ((hg1_cont e0).comp (cts_s.prodMk (stdSimp1_cont_of_coords _ (cts_t 1) (cts_t 2))))
      have hcf1 : Continuous bf1 := (FinSub.inclLe_continuous hle1).comp
        ((hg1_cont e1).comp (cts_s.prodMk (stdSimp1_cont_of_coords _ (cts_t 0) (cts_t 2))))
      have hcf2 : Continuous bf2 := (FinSub.inclLe_continuous hle2).comp
        ((hg1_cont e2).comp (cts_s.prodMk (stdSimp1_cont_of_coords _ (cts_t 0) (cts_t 1))))
      exact ((((hpiece hC0 b0 hc0).union (hpiece hC1 b1 continuous_const)).union
        (hpiece (hFi 0) bf0 hcf0)).union (hpiece (hFi 1) bf1 hcf1)).union
        (hpiece (hFi 2) bf2 hcf2)
    obtain ⟨g, hg_cont, hg_bdry⟩ := extend_prism_of_contractible bdry hbdry_cont
    refine ⟨fun x => Q2.incl (g x), Q2.incl_continuous.comp hg_cont,
      fun t => ?_, fun t => ?_, fun s t ht => ?_, fun s t ht => ?_, fun s t ht => ?_⟩
    · have hm : ((0 : unitInterval), t) ∈ prismBdry 2 := Or.inl rfl
      change Q2.incl (g (0, t)) = _
      rw [hg_bdry ⟨(0, t), hm⟩, hb_C0 ⟨(0, t), hm⟩ rfl, hincl_b0]
    · have hm : ((1 : unitInterval), t) ∈ prismBdry 2 := Or.inr (Or.inl rfl)
      change Q2.incl (g (1, t)) = _
      rw [hg_bdry ⟨(1, t), hm⟩, hb_C1 ⟨(1, t), hm⟩ rfl, hincl_b1 ⟨⟨(1, t), hm⟩, rfl⟩]
    · have hm : (s, t) ∈ prismBdry 2 := Or.inr (Or.inr ⟨0, ht⟩)
      change Q2.incl (g (s, t)) = _
      rw [hg_bdry ⟨(s, t), hm⟩, hb_F0 ⟨(s, t), hm⟩ ht]; exact FinSub.incl_inclLe hle0 _
    · have hm : (s, t) ∈ prismBdry 2 := Or.inr (Or.inr ⟨1, ht⟩)
      change Q2.incl (g (s, t)) = _
      rw [hg_bdry ⟨(s, t), hm⟩, hb_F1 ⟨(s, t), hm⟩ ht]; exact FinSub.incl_inclLe hle1 _
    · have hm : (s, t) ∈ prismBdry 2 := Or.inr (Or.inr ⟨2, ht⟩)
      change Q2.incl (g (s, t)) = _
      rw [hg_bdry ⟨(s, t), hm⟩, hb_F2 ⟨(s, t), hm⟩ ht]; exact FinSub.incl_inclLe hle2 _
  choose H2 hH2_cont hH2_0 hH2_1 hH2_f0 hH2_f1 hH2_f2 using hext2
  have hcell : ∀ x : SCRealiz K,
      (∃ u : K.V, x = scMap0 K u) ∨
      (∃ (p : K.E) (t : StdSimp 1), t ∈ stdSimpInt 1 ∧ x = scMap1 K p t) ∨
      (∃ (q : K.T) (t : StdSimp 2), t ∈ stdSimpInt 2 ∧ x = scMap2 K q t) := by
    rintro ⟨x, ⟨u, rfl⟩ | ⟨p, hp, t, rfl⟩ | ⟨q, hq, t, rfl⟩⟩
    · exact Or.inl ⟨u, rfl⟩
    · by_cases ht0 : t.1 0 = 0
      · have ht1 : t.1 1 = 1 := by
          linarith [show t.1 0 + t.1 1 = 1 from by simpa [Fin.sum_univ_two] using t.2.2]
        refine Or.inl ⟨p.2, Subtype.ext (funext fun z => ?_)⟩
        simp [edgeFun, scMap0, ptFun, ht0, ht1]
      · by_cases ht1 : t.1 1 = 0
        · have ht0' : t.1 0 = 1 := by
            linarith [show t.1 0 + t.1 1 = 1 from by simpa [Fin.sum_univ_two] using t.2.2]
          refine Or.inl ⟨p.1, Subtype.ext (funext fun z => ?_)⟩
          simp [edgeFun, scMap0, ptFun, ht0', ht1]
        · refine Or.inr (Or.inl ⟨⟨p, hp⟩, t, fun i => ?_, rfl⟩)
          fin_cases i
          · exact lt_of_le_of_ne (t.2.1 0) (Ne.symm ht0)
          · exact lt_of_le_of_ne (t.2.1 1) (Ne.symm ht1)
    · have reduce1 : ∀ (p : K.E) (t1 : StdSimp 1),
          edgeFun p.1 t1 = triFun q t →
          (∃ u, (⟨triFun q t, Or.inr (Or.inr ⟨q, hq, t, rfl⟩)⟩ : SCRealiz K) = scMap0 K u) ∨
          (∃ (p' : K.E) (t' : StdSimp 1), t' ∈ stdSimpInt 1 ∧
            (⟨triFun q t, Or.inr (Or.inr ⟨q, hq, t, rfl⟩)⟩ : SCRealiz K) = scMap1 K p' t') := by
        intro p t1 heq
        by_cases h0 : t1.1 0 = 0
        · have h1 : t1.1 1 = 1 :=
            by linarith [show t1.1 0 + t1.1 1 = 1 from by simpa [Fin.sum_univ_two] using t1.2.2]
          refine Or.inl ⟨p.1.2, Subtype.ext (funext fun z => ?_)⟩
          exact (congrFun heq z).symm.trans (by simp [edgeFun, scMap0, ptFun, h0, h1])
        · by_cases h1 : t1.1 1 = 0
          · have h0' : t1.1 0 = 1 := by
              linarith [show t1.1 0 + t1.1 1 = 1 from by simpa [Fin.sum_univ_two] using t1.2.2]
            refine Or.inl ⟨p.1.1, Subtype.ext (funext fun z => ?_)⟩
            exact (congrFun heq z).symm.trans (by simp [edgeFun, scMap0, ptFun, h0', h1])
          · refine Or.inr ⟨p, t1, fun i => ?_, Subtype.ext heq.symm⟩
            fin_cases i
            · exact lt_of_le_of_ne (t1.2.1 0) (Ne.symm h0)
            · exact lt_of_le_of_ne (t1.2.1 1) (Ne.symm h1)
      by_cases ht0 : t.1 0 = 0
      · rcases reduce1 ⟨(q.2.1, q.2.2), (K.tri_edges hq).2.1⟩ (face0 ⟨t, ht0⟩)
          (funext fun z => by simp [edgeFun, triFun, face0, ht0]) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · by_cases ht1 : t.1 1 = 0
        · rcases reduce1 ⟨(q.1, q.2.2), (K.tri_edges hq).2.2⟩ (face1 ⟨t, ht1⟩)
            (funext fun z => by simp [edgeFun, triFun, face1, ht1]) with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · by_cases ht2 : t.1 2 = 0
          · rcases reduce1 ⟨(q.1, q.2.1), (K.tri_edges hq).1⟩ (face2 ⟨t, ht2⟩)
              (funext fun z => by simp [edgeFun, triFun, face2, ht2]) with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · refine Or.inr (Or.inr ⟨⟨q, hq⟩, t, fun i => ?_, rfl⟩)
            fin_cases i
            · exact lt_of_le_of_ne (t.2.1 0) (Ne.symm ht0)
            · exact lt_of_le_of_ne (t.2.1 1) (Ne.symm ht1)
            · exact lt_of_le_of_ne (t.2.1 2) (Ne.symm ht2)
  have hsupp0 : ∀ u z, 0 < (scMap0 K u).1 z ↔ z = u := fun u z => by
    simp only [scMap0, ptFun]; split_ifs with h <;> simp [h]
  have hsupp1 : ∀ (p : K.E) (t : StdSimp 1), t ∈ stdSimpInt 1 →
      ∀ z, 0 < (scMap1 K p t).1 z ↔ z = p.1.1 ∨ z = p.1.2 := fun p t ht z => by
    have hne : p.1.1 ≠ p.1.2 := fun h => (K.edge_lt p.2).ne (congrArg K.ord h)
    have h0 := ht 0; have h1 := ht 1
    by_cases h1' : z = p.1.1
    · simp [scMap1, edgeFun, h1', hne, h0]
    · by_cases h2' : z = p.1.2 <;> simp [scMap1, edgeFun, h1', h2', h1, hne.symm]
  have hsupp2 : ∀ (q : K.T) (t : StdSimp 2), t ∈ stdSimpInt 2 →
      ∀ z, 0 < (scMap2 K q t).1 z ↔ z = q.1.1 ∨ z = q.1.2.1 ∨ z = q.1.2.2 := fun q t ht z => by
    have h12 := K.edge_lt (K.tri_edges q.2).1
    have h23 := K.edge_lt (K.tri_edges q.2).2.1
    have hne12 : q.1.1 ≠ q.1.2.1 := fun h => h12.ne (congrArg K.ord h)
    have hne23 : q.1.2.1 ≠ q.1.2.2 := fun h => h23.ne (congrArg K.ord h)
    have hne13 : q.1.1 ≠ q.1.2.2 := fun h => (lt_trans h12 h23).ne (congrArg K.ord h)
    have h0 := ht 0; have h1 := ht 1; have h2 := ht 2
    by_cases ha : z = q.1.1
    · simp [scMap2, triFun, ha, hne12, hne13, h0]
    · by_cases hb : z = q.1.2.1
      · simp [scMap2, triFun, hb, hne12.symm, hne23, h1]
      · by_cases hc : z = q.1.2.2 <;>
          simp [scMap2, triFun, ha, hb, hc, hne13.symm, hne23.symm, h2]
  have h0_inj : ∀ {u w : K.V}, scMap0 K u = scMap0 K w → u = w := fun {u w} h =>
    (hsupp0 w u).mp (h ▸ (hsupp0 u u).mpr rfl)
  have h1_inj : ∀ {p p' : K.E} {t t' : StdSimp 1}, t ∈ stdSimpInt 1 → t' ∈ stdSimpInt 1 →
      scMap1 K p t = scMap1 K p' t' → p = p' ∧ t = t' := fun {p p' t t'} ht ht' heq => by
    have hset : ∀ z, z = p.1.1 ∨ z = p.1.2 ↔ z = p'.1.1 ∨ z = p'.1.2 := fun z =>
      by rw [← hsupp1 p t ht z, heq, hsupp1 p' t' ht' z]
    have hlt := K.edge_lt p.2; have hlt' := K.edge_lt p'.2
    have h1 : p.1.1 = p'.1.1 := by
      rcases (hset p.1.1).mp (Or.inl rfl) with h | h
      · exact h
      · rcases (hset p'.1.1).mpr (Or.inl rfl) with h' | h'
        · exact h'.symm
        · exfalso; exact not_lt_of_gt hlt (by rw [h, ← h']; exact hlt')
    have h2 : p.1.2 = p'.1.2 := by
      rcases (hset p.1.2).mp (Or.inr rfl) with h | h
      · exfalso; rw [h, h1] at hlt; exact lt_irrefl _ hlt
      · exact h
    have hpp : p = p' := Subtype.ext (Prod.ext h1 h2)
    subst hpp
    have hne : p.1.1 ≠ p.1.2 := fun h => hlt.ne (congrArg K.ord h)
    refine ⟨rfl, Subtype.ext (funext fun i => ?_)⟩
    fin_cases i
    · have := congrFun (congrArg Subtype.val heq) p.1.1
      simpa [scMap1, edgeFun, hne] using this
    · have := congrFun (congrArg Subtype.val heq) p.1.2
      simpa [scMap1, edgeFun, hne.symm] using this
  have h2_inj : ∀ {q q' : K.T} {t t' : StdSimp 2}, t ∈ stdSimpInt 2 → t' ∈ stdSimpInt 2 →
      scMap2 K q t = scMap2 K q' t' → q = q' ∧ t = t' := fun {q q' t t'} ht ht' heq => by
    have hset : ∀ z, z = q.1.1 ∨ z = q.1.2.1 ∨ z = q.1.2.2 ↔
        z = q'.1.1 ∨ z = q'.1.2.1 ∨ z = q'.1.2.2 := fun z =>
      by rw [← hsupp2 q t ht z, heq, hsupp2 q' t' ht' z]
    have h12 := K.edge_lt (K.tri_edges q.2).1; have h23 := K.edge_lt (K.tri_edges q.2).2.1
    have h12' := K.edge_lt (K.tri_edges q'.2).1; have h23' := K.edge_lt (K.tri_edges q'.2).2.1
    have hle_min : ∀ z, z = q'.1.1 ∨ z = q'.1.2.1 ∨ z = q'.1.2.2 → K.ord q'.1.1 ≤ K.ord z := by
      rintro _ (rfl | rfl | rfl); exacts [le_rfl, h12'.le, (lt_trans h12' h23').le]
    have hle_minL : ∀ z, z = q.1.1 ∨ z = q.1.2.1 ∨ z = q.1.2.2 → K.ord q.1.1 ≤ K.ord z := by
      rintro _ (rfl | rfl | rfl); exacts [le_rfl, h12.le, (lt_trans h12 h23).le]
    have hord1 : K.ord q.1.1 = K.ord q'.1.1 := le_antisymm
      (hle_minL _ ((hset _).mpr (Or.inl rfl))) (hle_min _ ((hset _).mp (Or.inl rfl)))
    have h1 : q.1.1 = q'.1.1 := by
      rcases (hset q.1.1).mp (Or.inl rfl) with h | h | h
      · exact h
      · exfalso; exact h12'.ne (hord1.symm.trans (congrArg K.ord h))
      · exfalso; exact (lt_trans h12' h23').ne (hord1.symm.trans (congrArg K.ord h))
    have hle_max : ∀ z, z = q'.1.1 ∨ z = q'.1.2.1 ∨ z = q'.1.2.2 → K.ord z ≤ K.ord q'.1.2.2 := by
      rintro _ (rfl | rfl | rfl); exacts [(lt_trans h12' h23').le, h23'.le, le_rfl]
    have hle_maxL : ∀ z, z = q.1.1 ∨ z = q.1.2.1 ∨ z = q.1.2.2 → K.ord z ≤ K.ord q.1.2.2 := by
      rintro _ (rfl | rfl | rfl); exacts [(lt_trans h12 h23).le, h23.le, le_rfl]
    have hord3 : K.ord q.1.2.2 = K.ord q'.1.2.2 := le_antisymm
      (hle_max _ ((hset _).mp (Or.inr (Or.inr rfl))))
      (hle_maxL _ ((hset _).mpr (Or.inr (Or.inr rfl))))
    have h3 : q.1.2.2 = q'.1.2.2 := by
      rcases (hset q.1.2.2).mp (Or.inr (Or.inr rfl)) with h | h | h
      · exfalso; exact (lt_trans h12' h23').ne ((congrArg K.ord h).symm.trans hord3)
      · exfalso; exact h23'.ne ((congrArg K.ord h).symm.trans hord3)
      · exact h
    have h2 : q.1.2.1 = q'.1.2.1 := by
      rcases (hset q.1.2.1).mp (Or.inr (Or.inl rfl)) with h | h | h
      · exfalso; exact h12.ne (h1.trans h.symm |> congrArg K.ord)
      · exact h
      · exfalso; exact h23.ne (h.trans h3.symm |> congrArg K.ord)
    have hqq : q = q' := Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))
    subst hqq
    have hne12 : q.1.1 ≠ q.1.2.1 := fun h => h12.ne (congrArg K.ord h)
    have hne23 : q.1.2.1 ≠ q.1.2.2 := fun h => h23.ne (congrArg K.ord h)
    have hne13 : q.1.1 ≠ q.1.2.2 := fun h => (lt_trans h12 h23).ne (congrArg K.ord h)
    refine ⟨rfl, Subtype.ext (funext fun i => ?_)⟩
    fin_cases i
    · simpa [scMap2, triFun, hne12, hne13] using congrFun (congrArg Subtype.val heq) q.1.1
    · simpa [scMap2, triFun, hne12.symm, hne23] using congrFun (congrArg Subtype.val heq) q.1.2.1
    · simpa [scMap2, triFun, hne13.symm, hne23.symm] using
        congrFun (congrArg Subtype.val heq) q.1.2.2
  have h01_ne : ∀ u (p : K.E) t, t ∈ stdSimpInt 1 → scMap0 K u ≠ scMap1 K p t :=
    fun u p t ht h => by
      have h1 : p.1.1 = u := (hsupp0 u p.1.1).mp (h.symm ▸ (hsupp1 p t ht p.1.1).mpr (Or.inl rfl))
      have h2 : p.1.2 = u := (hsupp0 u p.1.2).mp (h.symm ▸ (hsupp1 p t ht p.1.2).mpr (Or.inr rfl))
      exact (K.edge_lt p.2).ne (congrArg K.ord (h1.trans h2.symm))
  have h02_ne : ∀ u (q : K.T) t, t ∈ stdSimpInt 2 → scMap0 K u ≠ scMap2 K q t :=
    fun u q t ht h => by
      have h1 : q.1.1 = u := (hsupp0 u _).mp (h.symm ▸ (hsupp2 q t ht _).mpr (Or.inl rfl))
      have h2 : q.1.2.1 = u :=
        (hsupp0 u _).mp (h.symm ▸ (hsupp2 q t ht _).mpr (Or.inr (Or.inl rfl)))
      exact (K.edge_lt (K.tri_edges q.2).1).ne (congrArg K.ord (h1.trans h2.symm))
  have h12_ne : ∀ (p : K.E) t1 (q : K.T) t2, t1 ∈ stdSimpInt 1 → t2 ∈ stdSimpInt 2 →
      scMap1 K p t1 ≠ scMap2 K q t2 := fun p t1 q t2 ht1 ht2 h => by
    have h1 := (hsupp1 p t1 ht1 q.1.1).mp (h.symm ▸ (hsupp2 q t2 ht2 _).mpr (Or.inl rfl))
    have h2 := (hsupp1 p t1 ht1 q.1.2.1).mp (h.symm ▸ (hsupp2 q t2 ht2 _).mpr (Or.inr (Or.inl
        rfl)))
    have h3 := (hsupp1 p t1 ht1 q.1.2.2).mp (h.symm ▸ (hsupp2 q t2 ht2 _).mpr (Or.inr (Or.inr
        rfl)))
    have ne12 : q.1.1 ≠ q.1.2.1 := fun e => (K.edge_lt (K.tri_edges q.2).1).ne (congrArg K.ord e)
    have ne23 : q.1.2.1 ≠ q.1.2.2 :=
      fun e => (K.edge_lt (K.tri_edges q.2).2.1).ne (congrArg K.ord e)
    have ne13 : q.1.1 ≠ q.1.2.2 :=
      fun e => (K.edge_lt (K.tri_edges q.2).2.2).ne (congrArg K.ord e)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    · exact ne12 (h1.trans h2.symm)
    · exact ne12 (h1.trans h2.symm)
    · exact ne13 (h1.trans h3.symm)
    · exact ne23 (h2.trans h3.symm)
    · exact ne23 (h2.trans h3.symm)
    · exact ne13 (h1.trans h3.symm)
    · exact ne12 (h1.trans h2.symm)
    · exact ne12 (h1.trans h2.symm)
  let Htot : unitInterval × SCRealiz K → SCRealiz K := fun ⟨s, x⟩ =>
    if h0 : ∃ u, x = scMap0 K u then H0 h0.choose s
    else if h1 : ∃ (p : K.E) (t : StdSimp 1), t ∈ stdSimpInt 1 ∧ x = scMap1 K p t then
      H1 h1.choose (s, h1.choose_spec.choose)
    else
      have h2 : ∃ (q : K.T) (t : StdSimp 2), t ∈ stdSimpInt 2 ∧ x = scMap2 K q t :=
        ((hcell x).resolve_left h0).resolve_left h1
      H2 h2.choose (s, h2.choose_spec.choose)
  have hH_on0 : ∀ s u, Htot (s, scMap0 K u) = H0 u s := fun s u => by
    have h0 : ∃ w, scMap0 K u = scMap0 K w := ⟨u, rfl⟩
    simp only [Htot, dif_pos h0]
    exact congrArg (fun w => H0 w s) (h0_inj h0.choose_spec).symm
  have hH_on1 : ∀ s (p : K.E) t, Htot (s, scMap1 K p t) = H1 p (s, t) := fun s p t => by
    by_cases ht0 : t.1 0 = 0
    · have ht1 : t.1 1 = 1 :=
        by linarith [show t.1 0 + t.1 1 = 1 from by simpa [Fin.sum_univ_two] using t.2.2]
      have heq : scMap1 K p t = scMap0 K p.1.2 := by
        apply Subtype.ext; ext z; simp [scMap1, scMap0, edgeFun, ptFun, ht0, ht1]
      rw [heq, hH_on0, ← hg1_w p s t ht0]
    · by_cases ht1 : t.1 1 = 0
      · have ht0' : t.1 0 = 1 :=
          by linarith [show t.1 0 + t.1 1 = 1 from by simpa [Fin.sum_univ_two] using t.2.2]
        have heq : scMap1 K p t = scMap0 K p.1.1 := by
          apply Subtype.ext; ext z; simp [scMap1, scMap0, edgeFun, ptFun, ht0', ht1]
        rw [heq, hH_on0, ← hg1_u p s t ht1]
      · have hint : t ∈ stdSimpInt 1 := fun i => by
          fin_cases i
          · exact lt_of_le_of_ne (t.2.1 0) (Ne.symm ht0)
          · exact lt_of_le_of_ne (t.2.1 1) (Ne.symm ht1)
        have hn0 : ¬ ∃ u, scMap1 K p t = scMap0 K u := fun ⟨u, hu⟩ => h01_ne u p t hint hu.symm
        have h1 : ∃ (p' : K.E) (t' : StdSimp 1),
            t' ∈ stdSimpInt 1 ∧ scMap1 K p t = scMap1 K p' t' :=
          ⟨p, t, hint, rfl⟩
        simp only [Htot, dif_neg hn0, dif_pos h1]
        obtain ⟨hp', ht'⟩ := h1_inj hint h1.choose_spec.choose_spec.1 h1.choose_spec.choose_spec.2
        exact congrArg₂ (fun p0 t0 => H1 p0 (s, t0)) hp'.symm ht'.symm
  have hH_on2 : ∀ s (q : K.T) t, Htot (s, scMap2 K q t) = H2 q (s, t) := fun s q t => by
    by_cases ht0 : t.1 0 = 0
    · have heq : scMap2 K q t = scMap1 K ⟨(q.1.2.1, q.1.2.2), (K.tri_edges q.2).2.1⟩
          (face0 ⟨t, ht0⟩) := by
        apply Subtype.ext; ext z; simp [scMap2, scMap1, triFun, edgeFun, face0, ht0]
      rw [heq, hH_on1, hH2_f0 q s t ht0]
    · by_cases ht1 : t.1 1 = 0
      · have heq : scMap2 K q t = scMap1 K ⟨(q.1.1, q.1.2.2), (K.tri_edges q.2).2.2⟩
            (face1 ⟨t, ht1⟩) := by
          apply Subtype.ext; ext z; simp [scMap2, scMap1, triFun, edgeFun, face1, ht1]
        rw [heq, hH_on1, hH2_f1 q s t ht1]
      · by_cases ht2 : t.1 2 = 0
        · have heq : scMap2 K q t = scMap1 K ⟨(q.1.1, q.1.2.1), (K.tri_edges q.2).1⟩
              (face2 ⟨t, ht2⟩) := by
            apply Subtype.ext; ext z; simp [scMap2, scMap1, triFun, edgeFun, face2, ht2]
          rw [heq, hH_on1, hH2_f2 q s t ht2]
        · have hint : t ∈ stdSimpInt 2 := fun i => by
            fin_cases i
            · exact lt_of_le_of_ne (t.2.1 0) (Ne.symm ht0)
            · exact lt_of_le_of_ne (t.2.1 1) (Ne.symm ht1)
            · exact lt_of_le_of_ne (t.2.1 2) (Ne.symm ht2)
          have hn0 : ¬ ∃ u, scMap2 K q t = scMap0 K u := fun ⟨u, hu⟩ => h02_ne u q t hint hu.symm
          have hn1 : ¬ ∃ (p : K.E) (t1 : StdSimp 1),
              t1 ∈ stdSimpInt 1 ∧ scMap2 K q t = scMap1 K p t1 :=
            fun ⟨p, t1, ht1', hu⟩ => h12_ne p t1 q t ht1' hint hu.symm
          have h2 : ∃ (q' : K.T) (t' : StdSimp 2),
              t' ∈ stdSimpInt 2 ∧ scMap2 K q t = scMap2 K q' t' :=
            ((hcell (scMap2 K q t)).resolve_left hn0).resolve_left hn1
          simp only [Htot, dif_neg hn0, dif_neg hn1]
          obtain ⟨hq', ht'⟩ :=
              h2_inj hint h2.choose_spec.choose_spec.1 h2.choose_spec.choose_spec.2
          exact congrArg₂ (fun q0 t0 => H2 q0 (s, t0)) hq'.symm ht'.symm
  have hHtot_cont : Continuous Htot := scRealiz_prod_continuous Htot
    (fun u => ((Q0 u).incl_continuous.comp (g0 u).continuous).congr fun s => (hH_on0 s u).symm)
    (fun p => (hH1_cont p).congr fun ⟨s, t⟩ => (hH_on1 s p t).symm)
    (fun q => (hH2_cont q).congr fun ⟨s, t⟩ => (hH_on2 s q t).symm)
  have : Nonempty (SCRealiz K) := ⟨scMap0 K v0⟩
  refine (contractible_iff_id_nullhomotopic (SCRealiz K)).mpr ⟨scMap0 K v0, ⟨{
    toContinuousMap := ⟨Htot, hHtot_cont⟩
    map_zero_left := fun x => by
      rcases x with ⟨x, ⟨u, rfl⟩ | ⟨p, hp, t, rfl⟩ | ⟨q, hq, t, rfl⟩⟩
      · exact (hH_on0 0 u).trans (hg0_0 u)
      · exact (hH_on1 0 ⟨p, hp⟩ t).trans (hg1_0 ⟨p, hp⟩ t)
      · exact (hH_on2 0 ⟨q, hq⟩ t).trans (hH2_0 ⟨q, hq⟩ t)
    map_one_left := fun x => by
      rcases x with ⟨x, ⟨u, rfl⟩ | ⟨p, hp, t, rfl⟩ | ⟨q, hq, t, rfl⟩⟩
      · exact (hH_on0 1 u).trans (hg0_1 u)
      · exact (hH_on1 1 ⟨p, hp⟩ t).trans (hg1_1 ⟨p, hp⟩ t)
      · exact (hH_on2 1 ⟨q, hq⟩ t).trans (hH2_1 ⟨q, hq⟩ t) }⟩⟩

/-! ### The 2-dimensional classifying `G`-CW complex for `#G = aleph_1` -/

private noncomputable abbrev ordStepSteps (l : LimOm1) (n : ℕ) : List BasicStep :=
  gammaSteps (cfSeq l n) (cfSeq l (n + 1))

private def ordTSet : Set (Om1 × Om1 × Om1) :=
  {q | ∃ (l : LimOm1) (n : ℕ) (e : BasicStep),
    e ∈ ordStepSteps l n ∧ q = (e.src, e.dst, l.1)}

private def ordESet : Set (Om1 × Om1) :=
  {p | (∃ d : Om1, p = (d, om1Succ d)) ∨
    (∃ (l : LimOm1) (n : ℕ) (e : BasicStep), e ∈ ordStepSteps l n ∧ p = (e.src, l.1))}

private lemma ordESet_lt {p : Om1 × Om1} (hp : p ∈ ordESet) : p.1 < p.2 := by
  rcases hp with ⟨d, rfl⟩ | ⟨l, n, e, he, rfl⟩
  · exact lt_om1Succ d
  · have hnn : cfSeq l n ≤ cfSeq l (n + 1) := (cfSeq_strictMono l (Nat.lt_succ_self n)).le
    have hed : e.dst ≤ cfSeq l (n + 1) := ((gammaSteps_spec _ _ hnn).1 e he).2
    exact lt_trans e.src_lt_dst (lt_of_le_of_lt hed (cfSeq_lt l (n + 1)))

private lemma basicStep_mem_ordESet (e : BasicStep) : (e.src, e.dst) ∈ ordESet := by
  cases e with
  | succ d => exact Or.inl ⟨d, rfl⟩
  | lim l n =>
    have hlt : cfSeq l n < cfSeq l (n + 1) := cfSeq_strictMono l (Nat.lt_succ_self n)
    obtain ⟨hne, hhead, _⟩ := (gammaSteps_spec _ _ hlt.le).2.2.2 hlt
    refine Or.inr ⟨l, n, (ordStepSteps l n).head hne, List.head_mem hne, ?_⟩
    simp [BasicStep.src, BasicStep.dst, ordStepSteps, hhead]

private lemma isChain_next_or_last {L : List BasicStep}
    (hch : List.IsChain (fun a b : BasicStep => a.dst = b.src) L)
    {e : BasicStep} (he : e ∈ L) :
    (∃ e' ∈ L, e.dst = e'.src) ∨ ∃ hne : L ≠ [], e.dst = (L.getLast hne).dst := by
  induction L with
  | nil => exact (List.not_mem_nil he).elim
  | cons a tl ih =>
    cases tl with
    | nil =>
      rw [List.mem_singleton.mp he]
      exact Or.inr ⟨List.cons_ne_nil _ _, rfl⟩
    | cons b rest =>
      rcases List.mem_cons.mp he with rfl | hmem
      · exact Or.inl ⟨b, List.mem_cons_of_mem _ (List.mem_cons_self ..),
          (List.isChain_cons_cons.mp hch).1⟩
      · rcases ih (List.isChain_cons_cons.mp hch).2 hmem with ⟨e', he', heq⟩ | ⟨hne', heq⟩
        · exact Or.inl ⟨e', List.mem_cons_of_mem _ he', heq⟩
        · exact Or.inr ⟨List.cons_ne_nil _ _,
            heq.trans (congrArg BasicStep.dst (List.getLast_cons hne').symm)⟩

private lemma ordTSet_edges {q : Om1 × Om1 × Om1} (hq : q ∈ ordTSet) :
    (q.1, q.2.1) ∈ ordESet ∧ (q.2.1, q.2.2) ∈ ordESet ∧ (q.1, q.2.2) ∈ ordESet := by
  obtain ⟨l, n, e, he, rfl⟩ := hq
  refine ⟨basicStep_mem_ordESet e, ?_, Or.inr ⟨l, n, e, he, rfl⟩⟩
  have hlt : cfSeq l n < cfSeq l (n + 1) := cfSeq_strictMono l (Nat.lt_succ_self n)
  obtain ⟨_, hch, _, hpos⟩ := gammaSteps_spec _ _ hlt.le
  rcases isChain_next_or_last hch he with ⟨e', he', heq⟩ | ⟨hne, heq⟩
  · exact Or.inr ⟨l, n, e', he', Prod.ext heq rfl⟩
  · have hlast : ((gammaSteps (cfSeq l n) (cfSeq l (n + 1))).getLast hne).dst = cfSeq l (n + 1) :=
      (hpos hlt).2.2
    rw [heq, hlast]
    exact basicStep_mem_ordESet (BasicStep.lim l (n + 1))

private abbrev groupSC {G : Type} [Group G] (fil : Aleph1Filtration G) : OrdSC2 where
  V := Σ a : Om1, G ⧸ fil.sub a
  ord v := v.1
  E := {p | (p.1.1, p.2.1) ∈ ordESet ∧
    ∃ h : p.1.1 ≤ p.2.1, cosetMapOfLe (fil.mono h) p.1.2 = p.2.2}
  T := {q | (q.1.1, q.2.1.1, q.2.2.1) ∈ ordTSet ∧
    (∃ h : q.1.1 ≤ q.2.1.1, cosetMapOfLe (fil.mono h) q.1.2 = q.2.1.2) ∧
    (∃ h : q.1.1 ≤ q.2.2.1, cosetMapOfLe (fil.mono h) q.1.2 = q.2.2.2)}
  edge_lt hp := ordESet_lt hp.1
  tri_edges {q} hq := by
    obtain ⟨hT, ⟨h12, hc12⟩, ⟨h13, hc13⟩⟩ := hq
    obtain ⟨he12, he23, he13⟩ := ordTSet_edges hT
    refine ⟨⟨he12, h12, hc12⟩, ⟨he23, (ordESet_lt he23).le, ?_⟩, ⟨he13, h13, hc13⟩⟩
    rw [← hc12, ← hc13]
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective q.1.2
    rw [← hg]; rfl

private lemma cosetMapOfLe_smul {G : Type} [Group G] {K H : Subgroup G} (h : K ≤ H)
    (g : G) (c : G ⧸ K) : cosetMapOfLe h (g • c) = g • cosetMapOfLe h c := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c; rfl

private lemma cosetMapOfLe_comp {G : Type} [Group G] {A B C : Subgroup G}
    (h1 : A ≤ B) (h2 : B ≤ C) (c : G ⧸ A) :
    cosetMapOfLe h2 (cosetMapOfLe h1 c) = cosetMapOfLe (le_trans h1 h2) c := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c; rfl

private def gscSmulV {G : Type} [Group G] {fil : Aleph1Filtration G} (g : G)
    (v : (groupSC fil).V) : (groupSC fil).V :=
  ⟨v.1, g • v.2⟩

private lemma gscSmulV_edge {G : Type} [Group G] {fil : Aleph1Filtration G} (g : G)
    {p : (groupSC fil).V × (groupSC fil).V} (hp : p ∈ (groupSC fil).E) :
    (gscSmulV g p.1, gscSmulV g p.2) ∈ (groupSC fil).E := by
  obtain ⟨he, h, hc⟩ := hp
  exact ⟨he, h, (cosetMapOfLe_smul (fil.mono h) g p.1.2).trans (congrArg (g • ·) hc)⟩

private lemma gscSmulV_tri {G : Type} [Group G] {fil : Aleph1Filtration G} (g : G)
    {q : (groupSC fil).V × (groupSC fil).V × (groupSC fil).V} (hq : q ∈ (groupSC fil).T) :
    (gscSmulV g q.1, gscSmulV g q.2.1, gscSmulV g q.2.2) ∈ (groupSC fil).T := by
  obtain ⟨ht, ⟨h12, hc12⟩, ⟨h13, hc13⟩⟩ := hq
  exact ⟨ht, ⟨h12, (cosetMapOfLe_smul _ g q.1.2).trans (congrArg (g • ·) hc12)⟩,
    ⟨h13, (cosetMapOfLe_smul _ g q.1.2).trans (congrArg (g • ·) hc13)⟩⟩

private noncomputable instance instMulActionGroupSC {G : Type} [Group G]
    (fil : Aleph1Filtration G) : MulAction G (SCRealiz (groupSC fil)) where
  smul g x := ⟨fun v => x.1 (gscSmulV g⁻¹ v), by
    have hiff : ∀ v u : (groupSC fil).V, gscSmulV g⁻¹ v = u ↔ v = gscSmulV g u := fun v u => by
      rcases v with ⟨av, cv⟩; rcases u with ⟨au, cu⟩
      simp only [gscSmulV, Sigma.mk.inj_iff]
      constructor
      · rintro ⟨rfl, hc⟩; exact ⟨rfl, by rw [← eq_of_heq hc, smul_inv_smul]⟩
      · rintro ⟨rfl, hc⟩; exact ⟨rfl, heq_of_eq (by rw [eq_of_heq hc, inv_smul_smul])⟩
    classical
    rcases x.2 with ⟨u, hx⟩ | ⟨p, hp, t, hx⟩ | ⟨q, hq, t, hx⟩
    · exact Or.inl ⟨gscSmulV g u, funext fun v => by simp [hx, ptFun, hiff]⟩
    · exact Or.inr (Or.inl ⟨(gscSmulV g p.1, gscSmulV g p.2), gscSmulV_edge g hp, t,
        funext fun v => by simp [hx, edgeFun, hiff]⟩)
    · exact Or.inr (Or.inr ⟨(gscSmulV g q.1, gscSmulV g q.2.1, gscSmulV g q.2.2),
        gscSmulV_tri g hq, t, funext fun v => by simp [hx, triFun, hiff]⟩)⟩
  one_smul x := Subtype.ext (funext fun v => by
    rcases v with ⟨av, cv⟩; change x.1 ⟨av, (1 : G)⁻¹ • cv⟩ = x.1 ⟨av, cv⟩; simp)
  mul_smul g₁ g₂ x := Subtype.ext (funext fun v => by
    change x.1 ⟨v.1, (g₁ * g₂)⁻¹ • v.2⟩ = x.1 ⟨v.1, g₂⁻¹ • (g₁⁻¹ • v.2)⟩
    rw [mul_inv_rev, mul_smul])

private noncomputable def groupGCW {G : Type} [Group G] (fil : Aleph1Filtration G) :
    GCWComplex G (SCRealiz (groupSC fil)) := by
  classical
  let K := groupSC fil
  let X := SCRealiz K
  have hsmul_iff : ∀ (g : G) (v u : K.V), gscSmulV g⁻¹ v = u ↔ v = gscSmulV g u := fun g v u => by
    rcases v with ⟨av, cv⟩; rcases u with ⟨au, cu⟩
    simp only [gscSmulV]
    constructor
    · intro h; obtain ⟨h1, h2⟩ := Sigma.mk.inj h; cases h1
      exact Sigma.ext rfl (heq_of_eq (by rw [← eq_of_heq h2, smul_inv_smul]))
    · intro h; obtain ⟨h1, h2⟩ := Sigma.mk.inj h; cases h1
      exact Sigma.ext rfl (heq_of_eq (by rw [eq_of_heq h2, inv_smul_smul]))
  have hsmul0 : ∀ (g : G) (u : K.V), g • scMap0 K u = scMap0 K (gscSmulV g u) := fun g u =>
    Subtype.ext (funext fun v => by change ptFun u (gscSmulV g⁻¹ v) = _; simp [scMap0, ptFun,
      hsmul_iff])
  have hsmul1 : ∀ (g : G) (p : K.E) (t : StdSimp 1),
      g • scMap1 K p t = scMap1 K ⟨(gscSmulV g p.1.1, gscSmulV g p.1.2), gscSmulV_edge g p.2⟩ t :=
    fun g p t => Subtype.ext (funext fun v => by
      change edgeFun p.1 t (gscSmulV g⁻¹ v) = _; simp [scMap1, edgeFun, hsmul_iff])
  have hsmul2 : ∀ (g : G) (q : K.T) (t : StdSimp 2),
      g • scMap2 K q t = scMap2 K ⟨(gscSmulV g q.1.1, gscSmulV g q.1.2.1, gscSmulV g q.1.2.2),
        gscSmulV_tri g q.2⟩ t := fun g q t => Subtype.ext (funext fun v => by
      change triFun q.1 t (gscSmulV g⁻¹ v) = _; simp [scMap2, triFun, hsmul_iff])
  let sk : ℕ → Set X
    | 0 => ∅
    | 1 => {x | ∃ u : K.V, x = scMap0 K u}
    | 2 => {x | (∃ u : K.V, x = scMap0 K u) ∨ (∃ (p : K.E) (t : StdSimp 1), x = scMap1 K p t)}
    | _ + 3 => Set.univ
  have hsk_mono : ∀ k : ℕ, sk k ⊆ sk (k + 1) := by
    rintro (_ | _ | _ | _)
    · exact Set.empty_subset _
    · exact fun _ h => Or.inl h
    · exact fun _ _ => Set.mem_univ _
    · exact fun _ _ => Set.mem_univ _
  let cellT : ℕ → Type
    | 0 => Om1
    | 1 => ordESet
    | 2 => ordTSet
    | _ + 3 => PEmpty
  let stabT : ∀ k, cellT k → Subgroup G
    | 0, a => fil.sub a
    | 1, p => fil.sub p.1.1
    | 2, q => fil.sub q.1.1
    | _ + 3, i => i.elim
  let mkE : ∀ (p : ordESet) (c : G ⧸ fil.sub p.1.1), K.E := fun p c =>
    ⟨(⟨p.1.1, c⟩, ⟨p.1.2, cosetMapOfLe (fil.mono (ordESet_lt p.2).le) c⟩),
      p.2, (ordESet_lt p.2).le, rfl⟩
  let mkT : ∀ (q : ordTSet) (c : G ⧸ fil.sub q.1.1), K.T := fun q c =>
    have h12 : q.1.1 ≤ q.1.2.1 := (ordESet_lt (ordTSet_edges q.2).1).le
    have h13 : q.1.1 ≤ q.1.2.2 := (ordESet_lt (ordTSet_edges q.2).2.2).le
    ⟨(⟨q.1.1, c⟩, ⟨q.1.2.1, cosetMapOfLe (fil.mono h12) c⟩,
      ⟨q.1.2.2, cosetMapOfLe (fil.mono h13) c⟩), q.2, ⟨h12, rfl⟩, ⟨h13, rfl⟩⟩
  let chT : ∀ k (i : cellT k), G ⧸ stabT k i → EuclideanDisk k → sk (k + 1)
    | 0, a, c, _ => ⟨scMap0 K ⟨a, c⟩, ⟨⟨a, c⟩, rfl⟩⟩
    | 1, p, c, d => ⟨scMap1 K (mkE p c) (stdSimp1Homeo.symm d),
        Or.inr ⟨mkE p c, stdSimp1Homeo.symm d, rfl⟩⟩
    | 2, q, c, d => ⟨scMap2 K (mkT q c) (stdSimp2Homeo.symm d), Set.mem_univ _⟩
    | _ + 3, i, _, _ => i.elim
  have hbdry_in_sk : ∀ k (i : cellT k) (c : G ⧸ stabT k i) (u : EuclideanSphere k),
      (chT k i c (sphereToDisk u)).1 ∈ sk k := by
    intro k i c u
    have hnot : sphereToDisk u ∉ openEuclideanDisk k := by
      change ¬ ‖u.1‖ < 1
      have : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      linarith
    match k with
    | 0 =>
      have hu : u.1 = 0 := Subsingleton.elim _ _
      have : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      rw [hu, norm_zero] at this; norm_num at this
    | 1 =>
      let t := stdSimp1Homeo.symm (sphereToDisk u)
      have ht : t ∉ stdSimpInt 1 := fun h => hnot (by
        have := (stdSimp1Homeo_int t).mpr h; rwa [stdSimp1Homeo.apply_symm_apply] at this)
      change ∃ v : K.V, scMap1 K (mkE i c) t = scMap0 K v
      have hsum : t.1 0 + t.1 1 = 1 := by simpa [Fin.sum_univ_two] using t.2.2
      by_cases h0 : t.1 0 = 0
      · have h1 : t.1 1 = 1 := by linarith
        exact ⟨(mkE i c).1.2, Subtype.ext (funext fun z => by
          simp [scMap1, scMap0, edgeFun, ptFun, h0, h1])⟩
      · have h1 : t.1 1 = 0 := by
          by_contra h1
          exact ht fun j => by
            fin_cases j
            · exact lt_of_le_of_ne (t.2.1 0) (Ne.symm h0)
            · exact lt_of_le_of_ne (t.2.1 1) (Ne.symm h1)
        have h0' : t.1 0 = 1 := by linarith
        exact ⟨(mkE i c).1.1, Subtype.ext (funext fun z => by
          simp [scMap1, scMap0, edgeFun, ptFun, h0', h1])⟩
    | 2 =>
      let t := stdSimp2Homeo.symm (sphereToDisk u)
      have ht : t ∉ stdSimpInt 2 := fun h => hnot (by
        have := (stdSimp2Homeo_int t).mpr h; rwa [stdSimp2Homeo.apply_symm_apply] at this)
      right
      have hsum : t.1 0 + t.1 1 + t.1 2 = 1 := by simpa [Fin.sum_univ_three] using t.2.2
      have hte := K.tri_edges (mkT i c).2
      by_cases h0 : t.1 0 = 0
      · refine ⟨⟨((mkT i c).1.2.1, (mkT i c).1.2.2), hte.2.1⟩, ⟨![t.1 1, t.1 2],
          fun j => by fin_cases j; exacts [t.2.1 1, t.2.1 2],
          by simp [Fin.sum_univ_two]; linarith⟩,
          Subtype.ext (funext fun z => by
            change triFun (mkT i c).1 t z = edgeFun _ _ z
            dsimp only [triFun, edgeFun]
            simp [h0]; try (congr 1 <;> split_ifs <;> rfl))⟩
      · by_cases h1 : t.1 1 = 0
        · refine ⟨⟨((mkT i c).1.1, (mkT i c).1.2.2), hte.2.2⟩, ⟨![t.1 0, t.1 2],
            fun j => by fin_cases j; exacts [t.2.1 0, t.2.1 2],
            by simp [Fin.sum_univ_two]; linarith⟩,
            Subtype.ext (funext fun z => by
              change triFun (mkT i c).1 t z = edgeFun _ _ z
              dsimp only [triFun, edgeFun]
              simp [h1]; try (congr 1 <;> split_ifs <;> rfl))⟩
        · have h2 : t.1 2 = 0 := by
            by_contra h2
            exact ht fun j => by
              fin_cases j
              · exact lt_of_le_of_ne (t.2.1 0) (Ne.symm h0)
              · exact lt_of_le_of_ne (t.2.1 1) (Ne.symm h1)
              · exact lt_of_le_of_ne (t.2.1 2) (Ne.symm h2)
          refine ⟨⟨((mkT i c).1.1, (mkT i c).1.2.1), hte.1⟩, ⟨![t.1 0, t.1 1],
            fun j => by fin_cases j; exacts [t.2.1 0, t.2.1 1],
            by simp [Fin.sum_univ_two]; linarith⟩,
            Subtype.ext (funext fun z => by
              change triFun (mkT i c).1 t z = edgeFun _ _ z
              dsimp only [triFun, edgeFun]
              simp [h2]; try (congr 1 <;> split_ifs <;> rfl))⟩
    | _ + 3 => exact i.elim
  have hch_cont : ∀ k (i : cellT k) (c : G ⧸ stabT k i), Continuous (chT k i c) := by
    intro k i c
    refine continuous_induced_rng.mpr ?_
    match k with
    | 0 => exact continuous_const
    | 1 => exact (scMap1_continuous K (mkE i c)).comp stdSimp1Homeo.symm.continuous
    | 2 => exact (scMap2_continuous K (mkT i c)).comp stdSimp2Homeo.symm.continuous
    | _ + 3 => exact i.elim
  have hch_smul : ∀ k (i : cellT k) (g : G) (c : G ⧸ stabT k i) (d : EuclideanDisk k),
      (chT k i (g • c) d).1 = g • (chT k i c d).1 := by
    intro k i g c d
    match k with
    | 0 => exact (hsmul0 g ⟨i, c⟩).symm
    | 1 =>
      change scMap1 K (mkE i (g • c)) _ = g • scMap1 K (mkE i c) _
      rw [hsmul1]; congr 1; apply Subtype.ext
      simp [mkE, gscSmulV, cosetMapOfLe_smul]
    | 2 =>
      change scMap2 K (mkT i (g • c)) _ = g • scMap2 K (mkT i c) _
      rw [hsmul2]; congr 1; apply Subtype.ext
      simp [mkT, gscSmulV, cosetMapOfLe_smul]
    | _ + 3 => exact i.elim
  have hsupp_card : ∀ (x : X),
      (x ∈ sk 1 → ∀ a b : K.V, 0 < x.1 a → 0 < x.1 b → a = b) ∧
      (x ∈ sk 2 → ∀ a b c : K.V, 0 < x.1 a → 0 < x.1 b → 0 < x.1 c →
        a = b ∨ b = c ∨ a = c) := fun x => by
    refine ⟨?_, ?_⟩
    · rintro ⟨u, rfl⟩ a b ha hb
      simp only [scMap0, ptFun] at ha hb
      have h1 : a = u := by by_contra h; simp [h] at ha
      have h2 : b = u := by by_contra h; simp [h] at hb
      exact h1.trans h2.symm
    · rintro (⟨u, rfl⟩ | ⟨p, t, rfl⟩) a b c ha hb hc
      · have h1 : a = u := by by_contra h; simp [scMap0, ptFun, h] at ha
        have h2 : b = u := by by_contra h; simp [scMap0, ptFun, h] at hb
        exact Or.inl (h1.trans h2.symm)
      · have hmem : ∀ z, 0 < edgeFun p.1 t z → z = p.1.1 ∨ z = p.1.2 := fun z hz => by
          by_contra hn; simp only [not_or] at hn; simp [edgeFun, hn.1, hn.2] at hz
        rcases hmem a ha with rfl | rfl <;> rcases hmem b hb with rfl | rfl <;>
          rcases hmem c hc with rfl | rfl <;> simp
  have hsk1_open : ∀ U : Set (sk 1), IsOpen U := fun U => by
    let S : Set X := {x | (∃ h : x ∈ sk 1, (⟨x, h⟩ : sk 1) ∈ U) ∨ x ∉ sk 1}
    have hS : IsOpen S := by
      rw [scRealiz_isOpen_iff]
      have hend1 : ∀ p : K.E, IsOpen {t : StdSimp 1 | scMap1 K p t ∈ S} := fun p => by
        have hsub : {t : StdSimp 1 | scMap1 K p t ∉ S} ⊆
            {t | t.1 0 = 0} ∪ {t | t.1 1 = 0} := fun t ht => by
          by_contra hn; simp only [Set.mem_union, not_or] at hn
          have ht0 : 0 < t.1 0 := lt_of_le_of_ne (t.2.1 0) (Ne.symm hn.1)
          have ht1 : 0 < t.1 1 := lt_of_le_of_ne (t.2.1 1) (Ne.symm hn.2)
          have hsk1 : scMap1 K p t ∈ sk 1 := by by_contra h; exact ht (Or.inr h)
          have hne : p.1.1 ≠ p.1.2 := fun h => (K.edge_lt p.2).ne (congrArg K.ord h)
          have ha : 0 < (scMap1 K p t).1 p.1.1 := by simp [scMap1, edgeFun, hne, ht0]
          have hb : 0 < (scMap1 K p t).1 p.1.2 := by simp [scMap1, edgeFun, hne.symm, ht1]
          exact hne ((hsupp_card _).1 hsk1 _ _ ha hb)
        rw [← isClosed_compl_iff]
        have hfin : ({t : StdSimp 1 | t.1 0 = 0} ∪ {t | t.1 1 = 0}).Finite := by
          have hf0 : {t : StdSimp 1 | t.1 0 = 0}.Subsingleton := fun a ha b hb =>
            Subtype.ext (funext fun i => by
              have sa : a.1 0 + a.1 1 = 1 := by simpa [Fin.sum_univ_two] using a.2.2
              have sb : b.1 0 + b.1 1 = 1 := by simpa [Fin.sum_univ_two] using b.2.2
              fin_cases i <;> (dsimp at *; linarith))
          have hf1 : {t : StdSimp 1 | t.1 1 = 0}.Subsingleton := fun a ha b hb =>
            Subtype.ext (funext fun i => by
              have sa : a.1 0 + a.1 1 = 1 := by simpa [Fin.sum_univ_two] using a.2.2
              have sb : b.1 0 + b.1 1 = 1 := by simpa [Fin.sum_univ_two] using b.2.2
              fin_cases i <;> (dsimp at *; linarith))
          exact hf0.finite.union hf1.finite
        exact (hfin.subset hsub).isClosed
      refine ⟨hend1, fun q => ?_⟩
      rw [← isClosed_compl_iff]
      have hsub : {t : StdSimp 2 | scMap2 K q t ∉ S} ⊆
          {t | t.1 1 = 0 ∧ t.1 2 = 0} ∪ {t | t.1 0 = 0 ∧ t.1 2 = 0} ∪
          {t | t.1 0 = 0 ∧ t.1 1 = 0} := fun t ht => by
        have hsk1 : scMap2 K q t ∈ sk 1 := by by_contra h; exact ht (Or.inr h)
        have h12 := K.edge_lt (K.tri_edges q.2).1
        have h23 := K.edge_lt (K.tri_edges q.2).2.1
        have ne12 : q.1.1 ≠ q.1.2.1 := fun h => h12.ne (congrArg K.ord h)
        have ne23 : q.1.2.1 ≠ q.1.2.2 := fun h => h23.ne (congrArg K.ord h)
        have ne13 : q.1.1 ≠ q.1.2.2 := fun h => (lt_trans h12 h23).ne (congrArg K.ord h)
        have hp0 : t.1 0 ≠ 0 → 0 < (scMap2 K q t).1 q.1.1 := fun h => by
          have := lt_of_le_of_ne (t.2.1 0) (Ne.symm h); simp [scMap2, triFun, ne12, ne13, this]
        have hp1 : t.1 1 ≠ 0 → 0 < (scMap2 K q t).1 q.1.2.1 := fun h => by
          have := lt_of_le_of_ne (t.2.1 1) (Ne.symm h); simp [scMap2, triFun, ne12.symm, ne23,
              this]
        have hp2 : t.1 2 ≠ 0 → 0 < (scMap2 K q t).1 q.1.2.2 := fun h => by
          have := lt_of_le_of_ne (t.2.1 2) (Ne.symm h)
          simp [scMap2, triFun, ne13.symm, ne23.symm, this]
        by_cases h0 : t.1 0 = 0
        · by_cases h1 : t.1 1 = 0
          · exact Or.inr ⟨h0, h1⟩
          · exact Or.inl (Or.inr ⟨h0, by
              by_contra h2; exact ne23 ((hsupp_card _).1 hsk1 _ _ (hp1 h1) (hp2 h2))⟩)
        · exact Or.inl (Or.inl ⟨by
            by_contra h1; exact ne12 ((hsupp_card _).1 hsk1 _ _ (hp0 h0) (hp1 h1)), by
            by_contra h2; exact ne13 ((hsupp_card _).1 hsk1 _ _ (hp0 h0) (hp2 h2))⟩)
      have hss : ∀ (i j : Fin 3), i ≠ j →
          {t : StdSimp 2 | t.1 i = 0 ∧ t.1 j = 0}.Subsingleton := fun i j hij a ha b hb =>
        Subtype.ext (funext fun r => by
          have sa := a.2.2; have sb := b.2.2
          have sa' : a.1 0 + a.1 1 + a.1 2 = 1 := by simpa [Fin.sum_univ_three] using sa
          have sb' : b.1 0 + b.1 1 + b.1 2 = 1 := by simpa [Fin.sum_univ_three] using sb
          fin_cases i <;> fin_cases j <;> (try exact (hij rfl).elim) <;>
            fin_cases r <;> (dsimp at *; linarith [ha.1, ha.2, hb.1, hb.2]))
      exact ((((hss 1 2 (by omega)).finite.union (hss 0 2 (by omega)).finite).union
        (hss 0 1 (by omega)).finite).subset hsub).isClosed
    have hpre : (Subtype.val : sk 1 → X) ⁻¹' S = U := by
      ext ⟨x, hx⟩; simp [S]
    rw [← hpre]; exact hS.preimage continuous_subtype_val
  have hsk2_open : ∀ U : Set (sk 2),
      (∀ (i : cellT 1) (c : G ⧸ stabT 1 i), IsOpen (chT 1 i c ⁻¹' U)) → IsOpen U :=
    fun U hchU => by
      have hpU : ∀ p : K.E, IsOpen {t : StdSimp 1 |
          (⟨scMap1 K p t, Or.inr ⟨p, t, rfl⟩⟩ : sk 2) ∈ U} := fun p => by
        obtain ⟨he, hle, hc⟩ := p.2
        have hpeq : p = mkE ⟨(p.1.1.1, p.1.2.1), he⟩ p.1.1.2 :=
          Subtype.ext (Prod.ext rfl (Sigma.ext rfl (heq_of_eq hc.symm)))
        rw [hpeq]
        have := (hchU ⟨(p.1.1.1, p.1.2.1), he⟩ p.1.1.2).preimage stdSimp1Homeo.continuous
        convert this using 1; ext t; simp [chT]
      let S : Set X := {x | (∃ h : x ∈ sk 2, (⟨x, h⟩ : sk 2) ∈ U) ∨ x ∉ sk 2}
      have hS : IsOpen S := by
        rw [scRealiz_isOpen_iff]
        refine ⟨fun p => ?_, fun q => ?_⟩
        · convert hpU p using 1; ext t
          have hmem : scMap1 K p t ∈ sk 2 := Or.inr ⟨p, t, rfl⟩
          exact ⟨fun h => by rcases h with ⟨_, hu⟩ | hn; exacts [hu, (hn hmem).elim],
            fun h => Or.inl ⟨hmem, h⟩⟩
        · rw [← isClosed_compl_iff]
          let Z : Set (StdSimp 2) := {t | scMap2 K q t ∉ S}
          have hte := K.tri_edges q.2
          let e0 : K.E := ⟨(q.1.2.1, q.1.2.2), hte.2.1⟩
          let e1 : K.E := ⟨(q.1.1, q.1.2.2), hte.2.2⟩
          let e2 : K.E := ⟨(q.1.1, q.1.2.1), hte.1⟩
          let A0 : Set (StdSimp 2) := {t | t.1 0 = 0}
          let A1 : Set (StdSimp 2) := {t | t.1 1 = 0}
          let A2 : Set (StdSimp 2) := {t | t.1 2 = 0}
          have hZ_sub : Z ⊆ A0 ∪ A1 ∪ A2 := fun t ht => by
            have hsk2 : scMap2 K q t ∈ sk 2 := by by_contra h; exact ht (Or.inr h)
            by_contra hn; simp only [Set.mem_union, not_or] at hn
            have h12 := K.edge_lt hte.1; have h23 := K.edge_lt hte.2.1
            have ne12 : q.1.1 ≠ q.1.2.1 := fun h => h12.ne (congrArg K.ord h)
            have ne23 : q.1.2.1 ≠ q.1.2.2 := fun h => h23.ne (congrArg K.ord h)
            have ne13 : q.1.1 ≠ q.1.2.2 := fun h => (lt_trans h12 h23).ne (congrArg K.ord h)
            have p0 : 0 < (scMap2 K q t).1 q.1.1 := by
              have := lt_of_le_of_ne (t.2.1 0) (Ne.symm hn.1.1)
              simp [scMap2, triFun, ne12, ne13, this]
            have p1 : 0 < (scMap2 K q t).1 q.1.2.1 := by
              have := lt_of_le_of_ne (t.2.1 1) (Ne.symm hn.1.2)
              simp [scMap2, triFun, ne12.symm, ne23, this]
            have p2 : 0 < (scMap2 K q t).1 q.1.2.2 := by
              have := lt_of_le_of_ne (t.2.1 2) (Ne.symm hn.2)
              simp [scMap2, triFun, ne13.symm, ne23.symm, this]
            rcases (hsupp_card _).2 hsk2 _ _ _ p0 p1 p2 with h | h | h
            · exact ne12 h
            · exact ne23 h
            · exact ne13 h
          have hZ_eq : Z = (Z ∩ A0) ∪ (Z ∩ A1) ∪ (Z ∩ A2) := by
            ext t; simp only [Set.mem_union, Set.mem_inter_iff]
            exact ⟨fun ht => by
              rcases hZ_sub ht with (h | h) | h
              · exact Or.inl (Or.inl ⟨ht, h⟩)
              · exact Or.inl (Or.inr ⟨ht, h⟩)
              · exact Or.inr ⟨ht, h⟩,
              fun h => by rcases h with ((⟨ht, _⟩ | ⟨ht, _⟩) | ⟨ht, _⟩) <;> exact ht⟩
          change IsClosed Z; rw [hZ_eq]
          have hcl0 : IsClosed (Z ∩ A0) := by
            have hA : IsClosed A0 :=
              isClosed_eq ((continuous_apply 0).comp continuous_subtype_val) continuous_const
            let fn : A0 → StdSimp 1 := fun t => ⟨![t.1.1 1, t.1.1 2],
              fun j => by fin_cases j; exacts [t.1.2.1 1, t.1.2.1 2],
              by
                have h3 : t.1.1 0 + t.1.1 1 + t.1.1 2 = 1 := by
                  simpa [Fin.sum_univ_three] using t.1.2.2
                have h0 : t.1.1 0 = 0 := t.2
                simp [Fin.sum_univ_two]; linarith⟩
            have hfn : Continuous fn := stdSimp1_cont_of_coords fn
              ((continuous_apply 1).comp (continuous_subtype_val.comp continuous_subtype_val))
              ((continuous_apply 2).comp (continuous_subtype_val.comp continuous_subtype_val))
            have himg : Z ∩ A0 = Subtype.val ''
                (fn ⁻¹' {s : StdSimp 1 | (⟨scMap1 K e0 s, Or.inr ⟨e0, s, rfl⟩⟩ : sk 2) ∉ U}) := by
              ext t; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_preimage]
              refine ⟨fun ⟨htZ, htA⟩ => ⟨⟨t, htA⟩, fun hU => htZ (Or.inl ?_), rfl⟩,
                fun ⟨⟨_, htA⟩, hnU, rfl⟩ => ⟨fun hS' => hnU ?_, htA⟩⟩
              · have heq : scMap2 K q t = scMap1 K e0 (fn ⟨t, htA⟩) :=
                  Subtype.ext (funext fun z => by
                    have : t.1 0 = 0 := htA; dsimp only [scMap2, scMap1, triFun, edgeFun, e0,
                        fn]; simp [this]; try (congr 1 <;> split_ifs <;> rfl))
                exact ⟨heq ▸ Or.inr ⟨e0, _, rfl⟩, by convert hU using 1; exact Subtype.ext heq⟩
              · have heq : scMap2 K q t = scMap1 K e0 (fn ⟨t, htA⟩) :=
                  Subtype.ext (funext fun z => by
                    have : t.1 0 = 0 := htA; dsimp only [scMap2, scMap1, triFun, edgeFun, e0,
                        fn]; simp [this]; try (congr 1 <;> split_ifs <;> rfl))
                rcases hS' with ⟨_, hU⟩ | hn
                · convert hU using 1; exact Subtype.ext heq.symm
                · exact (hn (heq ▸ Or.inr ⟨e0, _, rfl⟩)).elim
            rw [himg]
            exact hA.isClosedEmbedding_subtypeVal.isClosedMap _ ((hpU e0).isClosed_compl.preimage
              hfn)
          have hcl1 : IsClosed (Z ∩ A1) := by
            have hA : IsClosed A1 :=
              isClosed_eq ((continuous_apply 1).comp continuous_subtype_val) continuous_const
            let fn : A1 → StdSimp 1 := fun t => ⟨![t.1.1 0, t.1.1 2],
              fun j => by fin_cases j; exacts [t.1.2.1 0, t.1.2.1 2],
              by
                have h3 : t.1.1 0 + t.1.1 1 + t.1.1 2 = 1 := by
                  simpa [Fin.sum_univ_three] using t.1.2.2
                have h0 : t.1.1 1 = 0 := t.2
                simp [Fin.sum_univ_two]; linarith⟩
            have hfn : Continuous fn := stdSimp1_cont_of_coords fn
              ((continuous_apply (0 : Fin 3)).comp (continuous_subtype_val.comp
                continuous_subtype_val))
              ((continuous_apply (2 : Fin 3)).comp (continuous_subtype_val.comp
                continuous_subtype_val))
            have himg : Z ∩ A1 = Subtype.val ''
                (fn ⁻¹' {s : StdSimp 1 | (⟨scMap1 K e1 s, Or.inr ⟨e1, s, rfl⟩⟩ : sk 2) ∉ U}) := by
              ext t; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_preimage]
              have heq_of : ∀ htA : t ∈ A1, scMap2 K q t = scMap1 K e1 (fn ⟨t, htA⟩) := fun htA =>
                Subtype.ext (funext fun z => by
                  have : t.1 1 = 0 := htA; dsimp only [scMap2, scMap1, triFun, edgeFun, e1,
                      fn]; simp [this]; try (congr 1 <;> split_ifs <;> rfl))
              refine ⟨fun ⟨htZ, htA⟩ => ⟨⟨t, htA⟩, fun hU => htZ (Or.inl
                ⟨heq_of htA ▸ Or.inr ⟨e1, _, rfl⟩,
                  by convert hU using 1; exact Subtype.ext (heq_of htA)⟩), rfl⟩,
                fun ⟨⟨_, htA⟩, hnU, rfl⟩ => ⟨fun hS' => hnU (by
                  rcases hS' with ⟨_, hU⟩ | hn
                  · convert hU using 1; exact Subtype.ext (heq_of htA).symm
                  · exact (hn (heq_of htA ▸ Or.inr ⟨e1, _, rfl⟩)).elim), htA⟩⟩
            rw [himg]
            exact hA.isClosedEmbedding_subtypeVal.isClosedMap _ ((hpU e1).isClosed_compl.preimage
              hfn)
          have hcl2 : IsClosed (Z ∩ A2) := by
            have hA : IsClosed A2 :=
              isClosed_eq ((continuous_apply 2).comp continuous_subtype_val) continuous_const
            let fn : A2 → StdSimp 1 := fun t => ⟨![t.1.1 0, t.1.1 1],
              fun j => by fin_cases j; exacts [t.1.2.1 0, t.1.2.1 1],
              by
                have h3 : t.1.1 0 + t.1.1 1 + t.1.1 2 = 1 := by
                  simpa [Fin.sum_univ_three] using t.1.2.2
                have h0 : t.1.1 2 = 0 := t.2
                simp [Fin.sum_univ_two]; linarith⟩
            have hfn : Continuous fn := stdSimp1_cont_of_coords fn
              ((continuous_apply (0 : Fin 3)).comp (continuous_subtype_val.comp
                continuous_subtype_val))
              ((continuous_apply (1 : Fin 3)).comp (continuous_subtype_val.comp
                continuous_subtype_val))
            have himg : Z ∩ A2 = Subtype.val ''
                (fn ⁻¹' {s : StdSimp 1 | (⟨scMap1 K e2 s, Or.inr ⟨e2, s, rfl⟩⟩ : sk 2) ∉ U}) := by
              ext t; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_preimage]
              have heq_of : ∀ htA : t ∈ A2, scMap2 K q t = scMap1 K e2 (fn ⟨t, htA⟩) := fun htA =>
                Subtype.ext (funext fun z => by
                  have : t.1 2 = 0 := htA; dsimp only [scMap2, scMap1, triFun, edgeFun, e2,
                      fn]; simp [this]; try (congr 1 <;> split_ifs <;> rfl))
              refine ⟨fun ⟨htZ, htA⟩ => ⟨⟨t, htA⟩, fun hU => htZ (Or.inl
                ⟨heq_of htA ▸ Or.inr ⟨e2, _, rfl⟩,
                  by convert hU using 1; exact Subtype.ext (heq_of htA)⟩), rfl⟩,
                fun ⟨⟨_, htA⟩, hnU, rfl⟩ => ⟨fun hS' => hnU (by
                  rcases hS' with ⟨_, hU⟩ | hn
                  · convert hU using 1; exact Subtype.ext (heq_of htA).symm
                  · exact (hn (heq_of htA ▸ Or.inr ⟨e2, _, rfl⟩)).elim), htA⟩⟩
            rw [himg]
            exact hA.isClosedEmbedding_subtypeVal.isClosedMap _ ((hpU e2).isClosed_compl.preimage
              hfn)
          exact (hcl0.union hcl1).union hcl2
      have hpre : (Subtype.val : sk 2 → X) ⁻¹' S = U := by ext ⟨x, hx⟩; simp [S]
      rw [← hpre]; exact hS.preimage continuous_subtype_val
  refine
    { continuous_smul := fun g => scRealiz_continuous_iff.mpr
        ⟨fun p => (scMap1_continuous K _).congr fun t => (hsmul1 g p t).symm,
         fun q => (scMap2_continuous K _).congr fun t => (hsmul2 g q t).symm⟩
      skel := sk
      skel_zero := rfl
      skel_mono := hsk_mono
      skel_cover := fun _ => ⟨3, Set.mem_univ _⟩
      skel_smul := fun k g {x} hx => by
        match k with
        | 0 => exact hx
        | 1 => obtain ⟨u, rfl⟩ := hx; exact ⟨gscSmulV g u, hsmul0 g u⟩
        | 2 =>
          rcases hx with ⟨u, rfl⟩ | ⟨p, t, rfl⟩
          · exact Or.inl ⟨gscSmulV g u, hsmul0 g u⟩
          · exact Or.inr ⟨_, t, hsmul1 g p t⟩
        | _ + 3 => exact Set.mem_univ _
      cell := cellT
      stab := stabT
      attach := fun k i c u => ⟨(chT k i c (sphereToDisk u)).1, hbdry_in_sk k i c u⟩
      attach_smul := fun k i g c u => hch_smul k i g c (sphereToDisk u)
      attach_continuous := fun k i c => continuous_induced_rng.mpr
        ((continuous_subtype_val.comp (hch_cont k i c)).comp
          (show Continuous (sphereToDisk (k := k)) from
            Continuous.subtype_mk continuous_subtype_val _))
      charMap := chT
      charMap_smul := hch_smul
      charMap_continuous := hch_cont
      charMap_boundary := fun _ _ _ _ => rfl
      openCell_disjoint_skel := fun k i c {d} hd hmem => by
        match k with
        | 0 => exact hmem
        | 1 =>
          let t := stdSimp1Homeo.symm d
          have ht : t ∈ stdSimpInt 1 := (stdSimp1Homeo_int t).mp (by simpa [t] using hd)
          let p := mkE i c
          have hne : p.1.1 ≠ p.1.2 := fun h => (K.edge_lt p.2).ne (congrArg K.ord h)
          exact hne ((hsupp_card _).1 hmem p.1.1 p.1.2
            (by change 0 < edgeFun p.1 t p.1.1; simp [edgeFun, hne, ht 0])
            (by change 0 < edgeFun p.1 t p.1.2; simp [edgeFun, hne.symm, ht 1]))
        | 2 =>
          let t := stdSimp2Homeo.symm d
          have ht : t ∈ stdSimpInt 2 := (stdSimp2Homeo_int t).mp (by simpa [t] using hd)
          let q := mkT i c
          have h12 := K.edge_lt (K.tri_edges q.2).1
          have h23 := K.edge_lt (K.tri_edges q.2).2.1
          have ne12 : q.1.1 ≠ q.1.2.1 := fun h => h12.ne (congrArg K.ord h)
          have ne23 : q.1.2.1 ≠ q.1.2.2 := fun h => h23.ne (congrArg K.ord h)
          have ne13 : q.1.1 ≠ q.1.2.2 := fun h => (lt_trans h12 h23).ne (congrArg K.ord h)
          rcases (hsupp_card _).2 hmem q.1.1 q.1.2.1 q.1.2.2
            (by change 0 < triFun q.1 t q.1.1; simp [triFun, ne12, ne13, ht 0])
            (by change 0 < triFun q.1 t q.1.2.1; simp [triFun, ne12.symm, ne23, ht 1])
            (by change 0 < triFun q.1 t q.1.2.2; simp [triFun, ne13.symm, ne23.symm, ht 2]) with
            h | h | h
          · exact ne12 h
          · exact ne23 h
          · exact ne13 h
        | _ + 3 => exact i.elim
      openCell_injective := fun k {i j c1 c2 d1 d2} hd1 hd2 heq => by
        match k with
        | 0 =>
          have hv : (⟨i, c1⟩ : K.V) = ⟨j, c2⟩ := by
            have := congrFun (congrArg Subtype.val heq) ⟨i, c1⟩
            simp only [chT, scMap0, ptFun, if_true] at this
            by_contra hne; simp [hne] at this
          cases hv
          exact ⟨rfl, rfl, Subtype.ext (Subsingleton.elim _ _)⟩
        | 1 =>
          let t1 := stdSimp1Homeo.symm d1; let t2 := stdSimp1Homeo.symm d2
          have ht1 : t1 ∈ stdSimpInt 1 := (stdSimp1Homeo_int t1).mp (by simpa [t1] using hd1)
          have ht2 : t2 ∈ stdSimpInt 1 := (stdSimp1Homeo_int t2).mp (by simpa [t2] using hd2)
          have hpos : ∀ (p : K.E) (t : StdSimp 1), t ∈ stdSimpInt 1 →
              ∀ z, 0 < (scMap1 K p t).1 z ↔ z = p.1.1 ∨ z = p.1.2 := fun p t ht z => by
            have hne : p.1.1 ≠ p.1.2 := fun h => (K.edge_lt p.2).ne (congrArg K.ord h)
            have a0 := ht 0; have a1 := ht 1
            by_cases z1 : z = p.1.1
            · simp [scMap1, edgeFun, z1, hne, a0]
            · by_cases z2 : z = p.1.2 <;> simp [scMap1, edgeFun, z1, z2, hne.symm, a1]
          have hset : ∀ z, z = (mkE i c1).1.1 ∨ z = (mkE i c1).1.2 ↔
              z = (mkE j c2).1.1 ∨ z = (mkE j c2).1.2 := fun z =>
            (hpos _ _ ht1 z).symm.trans ((show 0 < (chT 1 i c1 d1).1.1 z ↔
              0 < (chT 1 j c2 d2).1.1 z by rw [heq]).trans (hpos _ _ ht2 z))
          have hlt1 := ordESet_lt i.2; have hlt2 := ordESet_lt j.2
          have hv1 : (mkE i c1).1.1 = (mkE j c2).1.1 := by
            rcases (hset _).mp (Or.inl rfl) with h | h
            · exact h
            · rcases (hset _).mpr (Or.inl rfl) with h' | h'
              · exact h'.symm
              · exfalso
                have o1 : i.1.1 = j.1.2 := congrArg Sigma.fst h
                have o2 : j.1.1 = i.1.2 := congrArg Sigma.fst h'
                exact not_lt_of_gt hlt1 (by rw [o1, ← o2]; exact hlt2)
          have hv2 : (mkE i c1).1.2 = (mkE j c2).1.2 := by
            rcases (hset _).mp (Or.inr rfl) with h | h
            · exfalso
              have o1 : i.1.2 = j.1.1 := congrArg Sigma.fst h
              have o2 : i.1.1 = j.1.1 := congrArg Sigma.fst hv1
              exact hlt1.ne (o2.trans o1.symm)
            · exact h
          have hij : i = j := Subtype.ext (Prod.ext (congrArg Sigma.fst hv1)
            (congrArg Sigma.fst hv2))
          subst hij
          have hc : c1 = c2 := eq_of_heq (Sigma.mk.inj hv1).2
          subst hc
          have hne : (mkE i c1).1.1 ≠ (mkE i c1).1.2 :=
            fun h => hlt1.ne (congrArg Sigma.fst h)
          have htt : t1 = t2 := Subtype.ext (funext fun r => by
            fin_cases r
            · simpa [chT, scMap1, edgeFun, hne] using
                congrFun (congrArg Subtype.val heq) (mkE i c1).1.1
            · simpa [chT, scMap1, edgeFun, hne.symm] using
                congrFun (congrArg Subtype.val heq) (mkE i c1).1.2)
          exact ⟨rfl, rfl, stdSimp1Homeo.symm.injective htt⟩
        | 2 =>
          let t1 := stdSimp2Homeo.symm d1; let t2 := stdSimp2Homeo.symm d2
          have ht1 : t1 ∈ stdSimpInt 2 := (stdSimp2Homeo_int t1).mp (by simpa [t1] using hd1)
          have ht2 : t2 ∈ stdSimpInt 2 := (stdSimp2Homeo_int t2).mp (by simpa [t2] using hd2)
          have hpos : ∀ (q : K.T) (t : StdSimp 2), t ∈ stdSimpInt 2 →
              ∀ z, 0 < (scMap2 K q t).1 z ↔ z = q.1.1 ∨ z = q.1.2.1 ∨ z = q.1.2.2 :=
            fun q t ht z => by
              have e12 := K.edge_lt (K.tri_edges q.2).1
              have e23 := K.edge_lt (K.tri_edges q.2).2.1
              have n12 : q.1.1 ≠ q.1.2.1 := fun h => e12.ne (congrArg K.ord h)
              have n23 : q.1.2.1 ≠ q.1.2.2 := fun h => e23.ne (congrArg K.ord h)
              have n13 : q.1.1 ≠ q.1.2.2 := fun h => (lt_trans e12 e23).ne (congrArg K.ord h)
              have a0 := ht 0; have a1 := ht 1; have a2 := ht 2
              by_cases z1 : z = q.1.1
              · simp [scMap2, triFun, z1, n12, n13, a0]
              · by_cases z2 : z = q.1.2.1
                · simp [scMap2, triFun, z2, n12.symm, n23, a1]
                · by_cases z3 : z = q.1.2.2 <;> simp [scMap2, triFun, z1, z2, z3, n13.symm,
                    n23.symm, a2]
          let q1 := mkT i c1; let q2 := mkT j c2
          have hset : ∀ z, z = q1.1.1 ∨ z = q1.1.2.1 ∨ z = q1.1.2.2 ↔
              z = q2.1.1 ∨ z = q2.1.2.1 ∨ z = q2.1.2.2 := fun z =>
            (hpos q1 t1 ht1 z).symm.trans ((show 0 < (chT 2 i c1 d1).1.1 z ↔
              0 < (chT 2 j c2 d2).1.1 z by rw [heq]).trans (hpos q2 t2 ht2 z))
          have a12 := ordESet_lt (ordTSet_edges i.2).1
          have a23 := ordESet_lt (ordTSet_edges i.2).2.1
          have b12 := ordESet_lt (ordTSet_edges j.2).1
          have b23 := ordESet_lt (ordTSet_edges j.2).2.1
          have hmin : i.1.1 = j.1.1 := le_antisymm
            (by rcases (hset q2.1.1).mpr (Or.inl rfl) with h | h | h <;>
                [exact (congrArg Sigma.fst h).ge;
                exact le_trans a12.le (congrArg Sigma.fst h).ge;
                exact le_trans (lt_trans a12 a23).le (congrArg Sigma.fst h).ge])
            (by rcases (hset q1.1.1).mp (Or.inl rfl) with h | h | h <;>
                [exact (congrArg Sigma.fst h).ge;
                exact le_trans b12.le (congrArg Sigma.fst h).ge;
                exact le_trans (lt_trans b12 b23).le (congrArg Sigma.fst h).ge])
          have hv1 : q1.1.1 = q2.1.1 := by
            rcases (hset q1.1.1).mp (Or.inl rfl) with h | h | h
            · exact h
            · exfalso; exact b12.ne (hmin.symm.trans (congrArg Sigma.fst h))
            · exfalso; exact (lt_trans b12 b23).ne (hmin.symm.trans (congrArg Sigma.fst h))
          have hmax : i.1.2.2 = j.1.2.2 := le_antisymm
            (by rcases (hset q1.1.2.2).mp (Or.inr (Or.inr rfl)) with h | h | h <;>
                [exact le_trans (congrArg Sigma.fst h).le (lt_trans b12 b23).le;
                exact le_trans (congrArg Sigma.fst h).le b23.le;
                exact (congrArg Sigma.fst h).le])
            (by rcases (hset q2.1.2.2).mpr (Or.inr (Or.inr rfl)) with h | h | h <;>
                [exact le_trans (congrArg Sigma.fst h).le (lt_trans a12 a23).le;
                exact le_trans (congrArg Sigma.fst h).le a23.le;
                exact (congrArg Sigma.fst h).le])
          have hmid : i.1.2.1 = j.1.2.1 := by
            rcases (hset q1.1.2.1).mp (Or.inr (Or.inl rfl)) with h | h | h
            · exfalso; exact a12.ne (hmin.trans (congrArg Sigma.fst h).symm)
            · exact congrArg Sigma.fst h
            · exfalso; exact a23.ne ((congrArg Sigma.fst h).trans hmax.symm)
          have hij : i = j := Subtype.ext (Prod.ext hmin (Prod.ext hmid hmax))
          subst hij
          have hc : c1 = c2 := eq_of_heq (Sigma.mk.inj hv1).2
          subst hc
          have n12 : q1.1.1 ≠ q1.1.2.1 := fun h => a12.ne (congrArg Sigma.fst h)
          have n23 : q1.1.2.1 ≠ q1.1.2.2 := fun h => a23.ne (congrArg Sigma.fst h)
          have n13 : q1.1.1 ≠ q1.1.2.2 := fun h => (lt_trans a12 a23).ne (congrArg Sigma.fst h)
          have htt : t1 = t2 := Subtype.ext (funext fun r => by
            fin_cases r
            · simpa [chT, scMap2, triFun, q1, n12, n13] using
                congrFun (congrArg Subtype.val heq) q1.1.1
            · simpa [chT, scMap2, triFun, q1, n12.symm, n23] using
                congrFun (congrArg Subtype.val heq) q1.1.2.1
            · simpa [chT, scMap2, triFun, q1, n13.symm, n23.symm] using
                congrFun (congrArg Subtype.val heq) q1.1.2.2)
          exact ⟨rfl, rfl, stdSimp2Homeo.symm.injective htt⟩
        | _ + 3 => exact i.elim
      skel_succ_cover := fun k x => by
        match k with
        | 0 =>
          obtain ⟨u, hu⟩ := x.2
          exact Or.inr ⟨u.1, u.2, disk0Pt, by simp [openEuclideanDisk, disk0Pt],
            Subtype.ext hu.symm⟩
        | 1 =>
          rcases x.2 with h1 | ⟨p, t, hx⟩
          · exact Or.inl h1
          · by_cases ht : t ∈ stdSimpInt 1
            · obtain ⟨he, _, hc⟩ := p.2
              have hp : p = mkE ⟨(p.1.1.1, p.1.2.1), he⟩ p.1.1.2 :=
                Subtype.ext (Prod.ext rfl (Sigma.ext rfl (heq_of_eq hc.symm)))
              refine Or.inr ⟨⟨(p.1.1.1, p.1.2.1), he⟩, p.1.1.2, stdSimp1Homeo t,
                (stdSimp1Homeo_int t).mpr ht, Subtype.ext ?_⟩
              simp [chT, ← hp, hx]
            · left
              have hsum : t.1 0 + t.1 1 = 1 := by simpa [Fin.sum_univ_two] using t.2.2
              by_cases h0 : t.1 0 = 0
              · have h1 : t.1 1 = 1 := by linarith
                exact ⟨p.1.2, hx.trans (Subtype.ext (funext fun z => by
                  simp [scMap1, scMap0, edgeFun, ptFun, h0, h1]))⟩
              · have h1 : t.1 1 = 0 := by
                  by_contra h1; exact ht fun j => by
                    fin_cases j
                    · exact lt_of_le_of_ne (t.2.1 0) (Ne.symm h0)
                    · exact lt_of_le_of_ne (t.2.1 1) (Ne.symm h1)
                have h0' : t.1 0 = 1 := by linarith
                exact ⟨p.1.1, hx.trans (Subtype.ext (funext fun z => by
                  simp [scMap1, scMap0, edgeFun, ptFun, h0', h1]))⟩
        | 2 =>
          rcases x.1.2 with ⟨u, hx⟩ | ⟨p, hp, t, hx⟩ | ⟨q, hq, t, hx⟩
          · exact Or.inl (Or.inl ⟨u, Subtype.ext hx⟩)
          · exact Or.inl (Or.inr ⟨⟨p, hp⟩, t, Subtype.ext hx⟩)
          · by_cases ht : t ∈ stdSimpInt 2
            · have hq0 := hq; obtain ⟨hT, ⟨_, hc12⟩, ⟨_, hc13⟩⟩ := hq
              let i : ordTSet := ⟨(q.1.1, q.2.1.1, q.2.2.1), hT⟩
              have hq_eq : (⟨q, hq0⟩ : K.T) = mkT i q.1.2 := Subtype.ext
                (Prod.ext rfl (Prod.ext (Sigma.ext rfl (heq_of_eq hc12.symm))
                  (Sigma.ext rfl (heq_of_eq hc13.symm))))
              refine Or.inr ⟨i, q.1.2, stdSimp2Homeo t, (stdSimp2Homeo_int t).mpr ht,
                Subtype.ext ?_⟩
              change scMap2 K (mkT i q.1.2) (stdSimp2Homeo.symm (stdSimp2Homeo t)) = x.1
              rw [stdSimp2Homeo.symm_apply_apply, ← hq_eq]; exact Subtype.ext hx.symm
            · left; right
              have hsum : t.1 0 + t.1 1 + t.1 2 = 1 := by simpa [Fin.sum_univ_three] using t.2.2
              have hte := K.tri_edges hq
              by_cases h0 : t.1 0 = 0
              · exact ⟨⟨(q.2.1, q.2.2), hte.2.1⟩, ⟨![t.1 1, t.1 2],
                  fun j => by fin_cases j; exacts [t.2.1 1, t.2.1 2],
                  by simp [Fin.sum_univ_two]; linarith⟩,
                  Subtype.ext (hx.trans (funext fun z => by
                    dsimp only [scMap1, triFun, edgeFun]
                    simp [h0]; try (congr 1 <;> split_ifs <;> rfl)))⟩
              · by_cases h1 : t.1 1 = 0
                · exact ⟨⟨(q.1, q.2.2), hte.2.2⟩, ⟨![t.1 0, t.1 2],
                    fun j => by fin_cases j; exacts [t.2.1 0, t.2.1 2],
                    by simp [Fin.sum_univ_two]; linarith⟩,
                    Subtype.ext (hx.trans (funext fun z => by
                      dsimp only [scMap1, triFun, edgeFun]
                      simp [h1]; try (congr 1 <;> split_ifs <;> rfl)))⟩
                · have h2 : t.1 2 = 0 := by
                    by_contra h2; exact ht fun j => by
                      fin_cases j
                      · exact lt_of_le_of_ne (t.2.1 0) (Ne.symm h0)
                      · exact lt_of_le_of_ne (t.2.1 1) (Ne.symm h1)
                      · exact lt_of_le_of_ne (t.2.1 2) (Ne.symm h2)
                  exact ⟨⟨(q.1, q.2.1), hte.1⟩, ⟨![t.1 0, t.1 1],
                    fun j => by fin_cases j; exacts [t.2.1 0, t.2.1 1],
                    by simp [Fin.sum_univ_two]; linarith⟩,
                    Subtype.ext (hx.trans (funext fun z => by
                      dsimp only [scMap1, triFun, edgeFun]
                      simp [h2]; try (congr 1 <;> split_ifs <;> rfl)))⟩
        | _ + 3 => exact Or.inl (Set.mem_univ _)
      skel_succ_isOpen := fun k U => by
        refine ⟨fun hU => ⟨hU.preimage (Continuous.subtype_mk continuous_subtype_val _),
          fun i c => hU.preimage (hch_cont k i c)⟩, fun ⟨hprev, hcells⟩ => ?_⟩
        match k with
        | 0 => exact hsk1_open U
        | 1 => exact hsk2_open U hcells
        | 2 =>
          let V : Set X := {x | (⟨x, Set.mem_univ x⟩ : sk 3) ∈ U}
          have hV : IsOpen V := by
            rw [scRealiz_isOpen_iff]
            refine ⟨fun p => ?_, fun q => ?_⟩
            · have hc : Continuous (fun t : StdSimp 1 =>
                  (⟨scMap1 K p t, Or.inr ⟨p, t, rfl⟩⟩ : sk 2)) :=
                continuous_induced_rng.mpr (scMap1_continuous K p)
              exact hprev.preimage hc
            · obtain ⟨hT, ⟨_, hc12⟩, ⟨_, hc13⟩⟩ := q.2
              let i : ordTSet := ⟨(q.1.1.1, q.1.2.1.1, q.1.2.2.1), hT⟩
              have hq_eq : q = mkT i q.1.1.2 := Subtype.ext
                (Prod.ext rfl (Prod.ext (Sigma.ext rfl (heq_of_eq hc12.symm))
                  (Sigma.ext rfl (heq_of_eq hc13.symm))))
              rw [hq_eq]
              convert (hcells i q.1.1.2).preimage stdSimp2Homeo.continuous using 1
              ext t; change (⟨scMap2 K (mkT i q.1.1.2) t, Set.mem_univ _⟩ : sk 3) ∈ U ↔
                chT 2 i q.1.1.2 (stdSimp2Homeo t) ∈ U
              have he : (⟨scMap2 K (mkT i q.1.1.2) t, Set.mem_univ _⟩ : sk 3) =
                  chT 2 i q.1.1.2 (stdSimp2Homeo t) :=
                Subtype.ext (by dsimp only [chT]; rw [stdSimp2Homeo.symm_apply_apply])
              rw [he]
          have hpre : (Subtype.val : sk 3 → X) ⁻¹' V = U := by ext ⟨x, _⟩; rfl
          rw [← hpre]; exact hV.preimage continuous_subtype_val
        | _ + 3 => exact hprev
      weak_isOpen := fun U =>
        ⟨fun hU k => hU.preimage continuous_subtype_val,
         fun hall => by
           obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.mp (hall 3)
           have heq : W = U := by
             ext x
             have := Set.ext_iff.mp hWU ⟨x, Set.mem_univ x⟩
             simpa using this
           exact heq ▸ hW⟩ }

private lemma groupGCW_hasDimLE_two {G : Type} [Group G] (fil : Aleph1Filtration G) :
    (groupGCW fil).HasDimLE 2 := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  exact (PEmpty.instIsEmpty : IsEmpty PEmpty.{1})

/-! ### Fixed-point subspaces and local collapsibility of `groupSC` -/

private abbrev fixedGroupSC {G : Type} [Group G] (fil : Aleph1Filtration G) (H : Subgroup G) :
    OrdSC2 where
  V := {v : (groupSC fil).V // ∀ h ∈ H, h • v.2 = v.2}
  ord v := v.1.1
  E := {p | (p.1.1, p.2.1) ∈ (groupSC fil).E}
  T := {q | (q.1.1, q.2.1.1, q.2.2.1) ∈ (groupSC fil).T}
  edge_lt hp := (groupSC fil).edge_lt hp
  tri_edges hq := (groupSC fil).tri_edges hq

private noncomputable abbrev fixedGroupSCHomeo {G : Type} [Group G] (fil : Aleph1Filtration G)
    (H : Subgroup G) :
    SCRealiz (fixedGroupSC fil H) ≃ₜ fixedPointSet (SCRealiz (groupSC fil)) H := by
  classical
  let K := groupSC fil
  let KH := fixedGroupSC fil H
  let isFix : K.V → Prop := fun v => ∀ h ∈ H, h • v.2 = v.2
  have hfix_smul : ∀ (v : K.V) (h : G), h ∈ H → isFix v → gscSmulV h⁻¹ v = v :=
    fun v h hh hf => Sigma.ext rfl (heq_of_eq (by
      have := hf h⁻¹ (H.inv_mem hh); exact this))
  have hpos_fix : ∀ x : fixedPointSet (SCRealiz K) H, ∀ v : K.V, x.1.1 v ≠ 0 → isFix v :=
    fun ⟨x, hx⟩ v hne h hh => by
      have heq : x.1 (gscSmulV h v) = x.1 v := by
        have := congrFun (congrArg Subtype.val (hx h⁻¹ (H.inv_mem hh))) v
        change x.1 (gscSmulV (h⁻¹)⁻¹ v) = x.1 v at this
        simpa only [inv_inv] using this
      have hsame_ord : ∀ a b : K.V, x.1 a ≠ 0 → x.1 b ≠ 0 → a.1 = b.1 → a = b := by
        rcases x.2 with ⟨u, hxu⟩ | ⟨p, hp, t, hxu⟩ | ⟨q, hq, t, hxu⟩
        · intro a b ha hb _
          have h1 : a = u := by by_contra hn; simp [hxu, ptFun, hn] at ha
          have h2 : b = u := by by_contra hn; simp [hxu, ptFun, hn] at hb
          exact h1.trans h2.symm
        · have hlt := K.edge_lt hp
          intro a b ha hb ho
          have hm : ∀ z, x.1 z ≠ 0 → z = p.1 ∨ z = p.2 := fun z hz => by
            by_contra hn; simp only [not_or] at hn; simp [hxu, edgeFun, hn.1, hn.2] at hz
          rcases hm a ha with rfl | rfl <;> rcases hm b hb with rfl | rfl
          · rfl
          · exact (hlt.ne ho).elim
          · exact (hlt.ne ho.symm).elim
          · rfl
        · have h12 := K.edge_lt (K.tri_edges hq).1
          have h23 := K.edge_lt (K.tri_edges hq).2.1
          have h13 := lt_trans h12 h23
          intro a b ha hb ho
          have hm : ∀ z, x.1 z ≠ 0 → z = q.1 ∨ z = q.2.1 ∨ z = q.2.2 := fun z hz => by
            by_contra hn; simp only [not_or] at hn; simp [hxu, triFun, hn.1, hn.2.1, hn.2.2] at hz
          rcases hm a ha with rfl | rfl | rfl <;> rcases hm b hb with rfl | rfl | rfl <;>
            first
              | rfl
              | exact (h12.ne ho).elim
              | exact (h12.ne ho.symm).elim
              | exact (h23.ne ho).elim
              | exact (h23.ne ho.symm).elim
              | exact (h13.ne ho).elim
              | exact (h13.ne ho.symm).elim
      have hv_eq := hsame_ord (gscSmulV h v) v (heq.symm ▸ hne) hne rfl
      exact eq_of_heq (Sigma.mk.inj hv_eq).2
  let toX : SCRealiz KH → SCRealiz K := fun y =>
    ⟨fun v => if hv : isFix v then y.1 ⟨v, hv⟩ else 0, by
      rcases y.2 with ⟨u, hy⟩ | ⟨p, hp, t, hy⟩ | ⟨q, hq, t, hy⟩
      · refine Or.inl ⟨u.1, funext fun v => ?_⟩
        by_cases hv : isFix v
        · simp [hv, hy, ptFun]; exact ite_sub_val _ _
        · simp [hv, ptFun, show v ≠ u.1 from fun h => hv (h ▸ u.2)]
      · refine Or.inr (Or.inl ⟨(p.1.1, p.2.1), hp, t, funext fun v => ?_⟩)
        by_cases hv : isFix v
        · simp [hv, hy,
            edgeFun]; try (repeat' first
              | exact ite_sub_mk2 _ _
              | exact ite_sub_val _ _
              | exact ite_val_sub _ _
              | exact (ite_val_sub _ _).symm
              | exact (ite_sub_val _ _).symm
              | refine congrArg₂ (· + ·) ?_ ?_)
        · simp [hv, edgeFun, show v ≠ p.1.1 from fun h => hv (h ▸ p.1.2),
            show v ≠ p.2.1 from fun h => hv (h ▸ p.2.2)]
      · refine Or.inr (Or.inr ⟨(q.1.1, q.2.1.1, q.2.2.1), hq, t, funext fun v => ?_⟩)
        by_cases hv : isFix v
        · simp [hv, hy,
            triFun]; try (repeat' first
              | exact ite_sub_mk2 _ _
              | exact ite_sub_val _ _
              | exact ite_val_sub _ _
              | exact (ite_val_sub _ _).symm
              | exact (ite_sub_val _ _).symm
              | refine congrArg₂ (· + ·) ?_ ?_)
        · simp [hv, triFun, show v ≠ q.1.1 from fun h => hv (h ▸ q.1.2),
            show v ≠ q.2.1.1 from fun h => hv (h ▸ q.2.1.2),
            show v ≠ q.2.2.1 from fun h => hv (h ▸ q.2.2.2)]⟩
  have htoX_fix : ∀ y, toX y ∈ fixedPointSet (SCRealiz K) H := fun y h hh => by
    apply Subtype.ext; ext v
    change (toX y).1 (gscSmulV h⁻¹ v) = (toX y).1 v
    by_cases hv : isFix v
    · change (if hv' : isFix (gscSmulV h⁻¹ v) then y.1 ⟨gscSmulV h⁻¹ v, hv'⟩ else 0) = _
      have heq : gscSmulV h⁻¹ v = v := hfix_smul v h hh hv
      simp only [heq, toX, dif_pos hv]
    · have hv' : ¬ isFix (gscSmulV h⁻¹ v) := fun hf => hv fun k hk => by
        have := hf (h⁻¹ * k * h) (H.mul_mem (H.mul_mem (H.inv_mem hh) hk) hh)
        dsimp [gscSmulV] at this
        have h1 : h • ((h⁻¹ * k * h) • (h⁻¹ • v.2)) = h • (h⁻¹ • v.2) := congrArg (h • ·) this
        simpa [mul_smul] using h1
      simp [toX, hv, hv']
  have htoX_cont : Continuous toX := by
    rw [scRealiz_continuous_iff]
    refine ⟨fun p => (scMap1_continuous K ⟨(p.1.1.1, p.1.2.1), p.2⟩).congr fun t => ?_,
      fun q => (scMap2_continuous K ⟨(q.1.1.1, q.1.2.1.1, q.1.2.2.1), q.2⟩).congr fun t => ?_⟩
    · apply Subtype.ext; ext v
      by_cases hv : isFix v
      · dsimp only [toX, Function.comp]; rw [dif_pos hv]; simp only [scMap1,
          edgeFun]; try (repeat' first
            | exact ite_sub_mk2 _ _
            | exact ite_sub_val _ _
            | exact ite_val_sub _ _
            | exact (ite_val_sub _ _).symm
            | exact (ite_sub_val _ _).symm
            | refine congrArg₂ (· + ·) ?_ ?_)
      · dsimp only [toX, Function.comp]; rw [dif_neg hv]; simp [scMap1, edgeFun,
          show v ≠ p.1.1.1 from fun h => hv (h ▸ p.1.1.2),
          show v ≠ p.1.2.1 from fun h => hv (h ▸ p.1.2.2)]
    · apply Subtype.ext; ext v
      by_cases hv : isFix v
      · dsimp only [toX, Function.comp]; rw [dif_pos hv]; simp only [scMap2,
          triFun]; try (repeat' first
            | exact ite_sub_mk2 _ _
            | exact ite_sub_val _ _
            | exact ite_val_sub _ _
            | exact (ite_val_sub _ _).symm
            | exact (ite_sub_val _ _).symm
            | refine congrArg₂ (· + ·) ?_ ?_)
      · dsimp only [toX, Function.comp]; rw [dif_neg hv]; simp [scMap2, triFun,
          show v ≠ q.1.1.1 from fun h => hv (h ▸ q.1.1.2),
          show v ≠ q.1.2.1.1 from fun h => hv (h ▸ q.1.2.1.2),
          show v ≠ q.1.2.2.1 from fun h => hv (h ▸ q.1.2.2.2)]
  have hinv_mem : ∀ x : fixedPointSet (SCRealiz K) H, isSC2Point KH (fun v => x.1.1 v.1) := by
    intro x
    have hf := hpos_fix x
    have fromEdge : ∀ (p : K.V × K.V), p ∈ K.E → ∀ t : StdSimp 1, x.1.1 = edgeFun p t →
        isSC2Point KH (fun v => x.1.1 v.1) := fun p hp t hx => by
      have hne : p.1 ≠ p.2 := fun h => (K.edge_lt hp).ne (congrArg K.ord h)
      have hsum : t.1 0 + t.1 1 = 1 := by simpa [Fin.sum_univ_two] using t.2.2
      by_cases h0 : t.1 0 = 0
      · have h1 : t.1 1 = 1 := by linarith
        have hf2 : isFix p.2 := hf p.2 (by simp [hx, edgeFun, hne.symm, h1])
        exact Or.inl ⟨⟨p.2, hf2⟩, funext fun v => by
          simp [hx, edgeFun, ptFun, h0, h1]; exact (ite_val_sub _ _).symm⟩
      · by_cases h1 : t.1 1 = 0
        · have h0' : t.1 0 = 1 := by linarith
          have hf1 : isFix p.1 := hf p.1 (by simp [hx, edgeFun, hne, h0'])
          exact Or.inl ⟨⟨p.1, hf1⟩, funext fun v => by
            simp [hx, edgeFun, ptFun, h0', h1]; exact (ite_val_sub _ _).symm⟩
        · have hf1 : isFix p.1 := hf p.1 (by simp [hx, edgeFun, hne, h0])
          have hf2 : isFix p.2 := hf p.2 (by simp [hx, edgeFun, hne.symm, h1])
          refine Or.inr (Or.inl ⟨(⟨p.1, hf1⟩, ⟨p.2, hf2⟩), hp, t, funext fun v => ?_⟩)
          simp [hx, edgeFun]
          try (repeat' first
            | exact ite_sub_mk2 _ _
            | exact ite_sub_val _ _
            | exact ite_val_sub _ _
            | exact (ite_val_sub _ _).symm
            | exact (ite_sub_val _ _).symm
            | refine congrArg₂ (· + ·) ?_ ?_)
    rcases x.1.2 with ⟨u, hx⟩ | ⟨p, hp, t, hx⟩ | ⟨q, hq, t, hx⟩
    · have hfu : isFix u := hf u (by simp [hx, ptFun])
      exact Or.inl ⟨⟨u, hfu⟩, funext fun v => by simp [hx, ptFun]; exact (ite_val_sub _ _).symm⟩
    · exact fromEdge p hp t hx
    · have hte := K.tri_edges hq
      have hsum : t.1 0 + t.1 1 + t.1 2 = 1 := by simpa [Fin.sum_univ_three] using t.2.2
      by_cases h0 : t.1 0 = 0
      · exact fromEdge (q.2.1, q.2.2) hte.2.1 ⟨![t.1 1, t.1 2],
          fun j => by fin_cases j; exacts [t.2.1 1, t.2.1 2],
          by simp [Fin.sum_univ_two]; linarith⟩
          (hx.trans (funext fun z => by
            dsimp only [scMap1, triFun, edgeFun]
            simp [h0]; try (congr 1 <;> split_ifs <;> rfl)))
      · by_cases h1 : t.1 1 = 0
        · exact fromEdge (q.1, q.2.2) hte.2.2 ⟨![t.1 0, t.1 2],
            fun j => by fin_cases j; exacts [t.2.1 0, t.2.1 2],
            by simp [Fin.sum_univ_two]; linarith⟩
            (hx.trans (funext fun z => by
              dsimp only [scMap1, triFun, edgeFun]
              simp [h1]; try (congr 1 <;> split_ifs <;> rfl)))
        · by_cases h2 : t.1 2 = 0
          · exact fromEdge (q.1, q.2.1) hte.1 ⟨![t.1 0, t.1 1],
              fun j => by fin_cases j; exacts [t.2.1 0, t.2.1 1],
              by simp [Fin.sum_univ_two]; linarith⟩
              (hx.trans (funext fun z => by
                dsimp only [scMap1, triFun, edgeFun]
                simp [h2]; try (congr 1 <;> split_ifs <;> rfl)))
          · have h12 := K.edge_lt hte.1; have h23 := K.edge_lt hte.2.1
            have n12 : q.1 ≠ q.2.1 := fun h => h12.ne (congrArg K.ord h)
            have n23 : q.2.1 ≠ q.2.2 := fun h => h23.ne (congrArg K.ord h)
            have n13 : q.1 ≠ q.2.2 := fun h => (lt_trans h12 h23).ne (congrArg K.ord h)
            have hf1 := hf q.1 (by simp [hx, triFun, n12, n13, show t.1 0 ≠ 0 from h0])
            have hf2 := hf q.2.1 (by simp [hx, triFun, n12.symm, n23, show t.1 1 ≠ 0 from h1])
            have hf3 := hf q.2.2 (by simp [hx, triFun, n13.symm, n23.symm, show t.1 2 ≠ 0 from h2])
            refine Or.inr (Or.inr ⟨(⟨q.1, hf1⟩, ⟨q.2.1, hf2⟩, ⟨q.2.2, hf3⟩), hq, t,
              funext fun v => ?_⟩)
            simp [hx, triFun]
            try (repeat' first
              | exact ite_sub_mk2 _ _
              | exact ite_sub_val _ _
              | exact ite_val_sub _ _
              | exact (ite_val_sub _ _).symm
              | exact (ite_sub_val _ _).symm
              | refine congrArg₂ (· + ·) ?_ ?_)
  let eqv : SCRealiz KH ≃ fixedPointSet (SCRealiz K) H :=
    { toFun := fun y => ⟨toX y, htoX_fix y⟩
      invFun := fun x => ⟨fun v => x.1.1 v.1, hinv_mem x⟩
      left_inv := fun y => Subtype.ext (funext fun ⟨v, hv⟩ => by dsimp only [toX]; rw [dif_pos hv])
      right_inv := fun x => Subtype.ext (Subtype.ext (funext fun v => by
        by_cases hv : isFix v
        · simp [toX, hv]
        · have h0 : x.1.1 v = 0 := by by_contra hne; exact hv (hpos_fix x v hne)
          simp [toX, hv, h0])) }
  refine
    { toEquiv := eqv
      continuous_toFun := continuous_induced_rng.mpr htoX_cont
      continuous_invFun := by
        rw [continuous_iff_isClosed]
        intro Z hZ
        let S : Set (SCRealiz K) := {x | ∃ hx : x ∈ fixedPointSet (SCRealiz K) H,
          eqv.symm ⟨x, hx⟩ ∈ Z}
        have hpre : (Subtype.val : fixedPointSet (SCRealiz K) H → SCRealiz K) ⁻¹' S =
            eqv.symm ⁻¹' Z := by ext ⟨x, hx⟩; simp [S]
        change IsClosed (eqv.symm ⁻¹' Z); rw [← hpre]
        refine IsClosed.preimage continuous_subtype_val ?_
        rw [← isOpen_compl_iff, scRealiz_isOpen_iff]
        have hZ1 : ∀ p : KH.E, IsClosed (scMap1 KH p ⁻¹' Z) := fun p =>
          hZ.preimage (scMap1_continuous KH p)
        have hZ2 : ∀ q : KH.T, IsClosed (scMap2 KH q ⁻¹' Z) := fun q =>
          hZ.preimage (scMap2_continuous KH q)
        have hedge_cl : ∀ p : K.E, IsClosed (scMap1 K p ⁻¹' S) := fun p => by
          by_cases hf1 : isFix p.1.1
          · by_cases hf2 : isFix p.1.2
            · have heq : scMap1 K p ⁻¹' S = scMap1 KH ⟨(⟨p.1.1, hf1⟩, ⟨p.1.2, hf2⟩),
                p.2⟩ ⁻¹' Z := by
                ext t
                have hto : toX (scMap1 KH ⟨(⟨p.1.1, hf1⟩, ⟨p.1.2, hf2⟩),
                    p.2⟩ t) = scMap1 K p t := by
                  apply Subtype.ext; ext v
                  by_cases hv : isFix v
                  · dsimp only [toX, Function.comp]; rw [dif_pos hv]; simp only [scMap1,
                      edgeFun]; try (repeat' first
                        | exact ite_sub_mk2 _ _
                        | exact ite_sub_val _ _
                        | exact ite_val_sub _ _
                        | exact (ite_val_sub _ _).symm
                        | exact (ite_sub_val _ _).symm
                        | refine congrArg₂ (· + ·) ?_ ?_)
                  · dsimp only [toX, Function.comp]; rw [dif_neg hv]; simp [scMap1, edgeFun,
                      show v ≠ p.1.1 from fun h => hv (h ▸ hf1),
                      show v ≠ p.1.2 from fun h => hv (h ▸ hf2)]
                simp only [Set.mem_preimage, S]
                refine ⟨fun ⟨hx, h⟩ => ?_, fun h => ⟨hto ▸ htoX_fix _, ?_⟩⟩
                · have he : eqv.symm ⟨scMap1 K p t, hx⟩ =
                      scMap1 KH ⟨(⟨p.1.1, hf1⟩, ⟨p.1.2, hf2⟩), p.2⟩ t :=
                    eqv.injective ((eqv.apply_symm_apply _).trans (Subtype.ext hto.symm))
                  exact he ▸ h
                · have he : eqv.symm ⟨scMap1 K p t, hto ▸ htoX_fix _⟩ =
                      scMap1 KH ⟨(⟨p.1.1, hf1⟩, ⟨p.1.2, hf2⟩), p.2⟩ t :=
                    eqv.injective ((eqv.apply_symm_apply _).trans (Subtype.ext hto.symm))
                  exact he.symm ▸ h
              rw [heq]; exact hZ1 _
            · have hsub : scMap1 K p ⁻¹' S ⊆ {t : StdSimp 1 | t.1 1 = 0} := fun t ⟨hx, _⟩ => by
                by_contra h1
                have hne : p.1.1 ≠ p.1.2 := fun h => (K.edge_lt p.2).ne (congrArg K.ord h)
                exact hf2 (hpos_fix ⟨_, hx⟩ p.1.2 (by change t.1 1 ≠ 0 at h1; simp [scMap1,
                  edgeFun, hne.symm, h1]))
              have hss : {t : StdSimp 1 | t.1 1 = 0}.Subsingleton := fun a ha b hb =>
                Subtype.ext (funext fun j => by
                  have sa : a.1 0 + a.1 1 = 1 := by simpa [Fin.sum_univ_two] using a.2.2
                  have sb : b.1 0 + b.1 1 = 1 := by simpa [Fin.sum_univ_two] using b.2.2
                  fin_cases j <;> (dsimp at *; linarith))
              exact (hss.finite.subset hsub).isClosed
          · have hsub : scMap1 K p ⁻¹' S ⊆ {t : StdSimp 1 | t.1 0 = 0} := fun t ⟨hx, _⟩ => by
              by_contra h0
              have hne : p.1.1 ≠ p.1.2 := fun h => (K.edge_lt p.2).ne (congrArg K.ord h)
              exact hf1 (hpos_fix ⟨_, hx⟩ p.1.1 (by change t.1 0 ≠ 0 at h0; simp [scMap1, edgeFun,
                hne, h0]))
            have hss : {t : StdSimp 1 | t.1 0 = 0}.Subsingleton := fun a ha b hb =>
              Subtype.ext (funext fun j => by
                have sa : a.1 0 + a.1 1 = 1 := by simpa [Fin.sum_univ_two] using a.2.2
                have sb : b.1 0 + b.1 1 = 1 := by simpa [Fin.sum_univ_two] using b.2.2
                fin_cases j <;> (dsimp at *; linarith))
            exact (hss.finite.subset hsub).isClosed
        refine ⟨fun p => (hedge_cl p).isOpen_compl,
          fun q => @IsClosed.isOpen_compl _ _ (scMap2 K q ⁻¹' S) ?_⟩
        have hte := K.tri_edges q.2
        have h12 := K.edge_lt hte.1; have h23 := K.edge_lt hte.2.1
        have n12 : q.1.1 ≠ q.1.2.1 := fun h => h12.ne (congrArg K.ord h)
        have n23 : q.1.2.1 ≠ q.1.2.2 := fun h => h23.ne (congrArg K.ord h)
        have n13 : q.1.1 ≠ q.1.2.2 := fun h => (lt_trans h12 h23).ne (congrArg K.ord h)
        have hface_cl : ∀ (i : Fin 3),
            IsClosed ((scMap2 K q ⁻¹' S) ∩ {t | t.1 i = 0}) := fun i => by
          have hA : IsClosed {t : StdSimp 2 | t.1 i = 0} :=
            isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const
          fin_cases i
          · let fn : {t : StdSimp 2 | t.1 0 = 0} → StdSimp 1 := fun t => ⟨![t.1.1 1, t.1.1 2],
              fun j => by fin_cases j; exacts [t.1.2.1 1, t.1.2.1 2],
              by
                have h3 : t.1.1 0 + t.1.1 1 + t.1.1 2 = 1 := by
                  simpa [Fin.sum_univ_three] using t.1.2.2
                have h0 : t.1.1 0 = 0 := t.2
                simp [Fin.sum_univ_two]; linarith⟩
            have hfn : Continuous fn := stdSimp1_cont_of_coords fn
              ((continuous_apply 1).comp (continuous_subtype_val.comp continuous_subtype_val))
              ((continuous_apply 2).comp (continuous_subtype_val.comp continuous_subtype_val))
            let e0 : K.E := ⟨(q.1.2.1, q.1.2.2), hte.2.1⟩
            have himg : (scMap2 K q ⁻¹' S) ∩ {t | t.1 0 = 0} =
                Subtype.val '' (fn ⁻¹' (scMap1 K e0 ⁻¹' S)) := by
              ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
              have heq_f : ∀ h0 : t.1 0 = 0, scMap2 K q t = scMap1 K e0 (fn ⟨t, h0⟩) := fun h0 =>
                Subtype.ext (funext fun z => by
                  dsimp only [scMap2, scMap1, triFun, edgeFun, e0, fn]
                  simp [h0]; try (congr 1 <;> split_ifs <;> rfl))
              refine ⟨fun ⟨hS', h0⟩ => ⟨⟨t, h0⟩, heq_f h0 ▸ hS', rfl⟩, ?_⟩
              rintro ⟨y, hS', rfl⟩
              exact ⟨(heq_f y.2).symm ▸ hS', y.2⟩
            have hA' : IsClosed {t : StdSimp 2 | t.1 0 = 0} := hA
            change IsClosed ((scMap2 K q ⁻¹' S) ∩ {t | t.1 0 = 0})
            rw [himg]
            exact hA'.isClosedEmbedding_subtypeVal.isClosedMap _ ((hedge_cl e0).preimage hfn)
          · let fn : {t : StdSimp 2 | t.1 1 = 0} → StdSimp 1 := fun t => ⟨![t.1.1 0, t.1.1 2],
              fun j => by fin_cases j; exacts [t.1.2.1 0, t.1.2.1 2],
              by
                have h3 : t.1.1 0 + t.1.1 1 + t.1.1 2 = 1 := by
                  simpa [Fin.sum_univ_three] using t.1.2.2
                have h0 : t.1.1 1 = 0 := t.2
                simp [Fin.sum_univ_two]; linarith⟩
            have hfn : Continuous fn := stdSimp1_cont_of_coords fn
              ((continuous_apply (0 : Fin 3)).comp (continuous_subtype_val.comp
                continuous_subtype_val))
              ((continuous_apply (2 : Fin 3)).comp (continuous_subtype_val.comp
                continuous_subtype_val))
            let e1 : K.E := ⟨(q.1.1, q.1.2.2), hte.2.2⟩
            have himg : (scMap2 K q ⁻¹' S) ∩ {t | t.1 1 = 0} =
                Subtype.val '' (fn ⁻¹' (scMap1 K e1 ⁻¹' S)) := by
              ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
              have heq_f : ∀ h1 : t.1 1 = 0, scMap2 K q t = scMap1 K e1 (fn ⟨t, h1⟩) := fun h1 =>
                Subtype.ext (funext fun z => by
                  dsimp only [scMap2, scMap1, triFun, edgeFun, e1, fn]
                  simp [h1]; try (congr 1 <;> split_ifs <;> rfl))
              refine ⟨fun ⟨hS', h1⟩ => ⟨⟨t, h1⟩, heq_f h1 ▸ hS', rfl⟩, ?_⟩
              rintro ⟨y, hS', rfl⟩
              exact ⟨(heq_f y.2).symm ▸ hS', y.2⟩
            have hA' : IsClosed {t : StdSimp 2 | t.1 1 = 0} := hA
            change IsClosed ((scMap2 K q ⁻¹' S) ∩ {t | t.1 1 = 0})
            rw [himg]
            exact hA'.isClosedEmbedding_subtypeVal.isClosedMap _ ((hedge_cl e1).preimage hfn)
          · let fn : {t : StdSimp 2 | t.1 2 = 0} → StdSimp 1 := fun t => ⟨![t.1.1 0, t.1.1 1],
              fun j => by fin_cases j; exacts [t.1.2.1 0, t.1.2.1 1],
              by
                have h3 : t.1.1 0 + t.1.1 1 + t.1.1 2 = 1 := by
                  simpa [Fin.sum_univ_three] using t.1.2.2
                have h0 : t.1.1 2 = 0 := t.2
                simp [Fin.sum_univ_two]; linarith⟩
            have hfn : Continuous fn := stdSimp1_cont_of_coords fn
              ((continuous_apply (0 : Fin 3)).comp (continuous_subtype_val.comp
                continuous_subtype_val))
              ((continuous_apply (1 : Fin 3)).comp (continuous_subtype_val.comp
                continuous_subtype_val))
            let e2 : K.E := ⟨(q.1.1, q.1.2.1), hte.1⟩
            have himg : (scMap2 K q ⁻¹' S) ∩ {t | t.1 2 = 0} =
                Subtype.val '' (fn ⁻¹' (scMap1 K e2 ⁻¹' S)) := by
              ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
              have heq_f : ∀ h2 : t.1 2 = 0, scMap2 K q t = scMap1 K e2 (fn ⟨t, h2⟩) := fun h2 =>
                Subtype.ext (funext fun z => by
                  dsimp only [scMap2, scMap1, triFun, edgeFun, e2, fn]
                  simp [h2]; try (congr 1 <;> split_ifs <;> rfl))
              refine ⟨fun ⟨hS', h2⟩ => ⟨⟨t, h2⟩, heq_f h2 ▸ hS', rfl⟩, ?_⟩
              rintro ⟨y, hS', rfl⟩
              exact ⟨(heq_f y.2).symm ▸ hS', y.2⟩
            have hA' : IsClosed {t : StdSimp 2 | t.1 2 = 0} := hA
            change IsClosed ((scMap2 K q ⁻¹' S) ∩ {t | t.1 2 = 0})
            rw [himg]
            exact hA'.isClosedEmbedding_subtypeVal.isClosedMap _ ((hedge_cl e2).preimage hfn)
        by_cases hf1 : isFix q.1.1
        · by_cases hf2 : isFix q.1.2.1
          · by_cases hf3 : isFix q.1.2.2
            · let qH : KH.T := ⟨(⟨q.1.1, hf1⟩, ⟨q.1.2.1, hf2⟩, ⟨q.1.2.2, hf3⟩), q.2⟩
              have heq : scMap2 K q ⁻¹' S = scMap2 KH qH ⁻¹' Z := by
                ext t
                have hto : toX (scMap2 KH qH t) = scMap2 K q t := by
                  apply Subtype.ext; ext v
                  by_cases hv : isFix v
                  · dsimp only [toX, qH]; rw [dif_pos hv]; simp only [scMap2,
                      triFun]; try (repeat' first
                        | exact ite_sub_mk2 _ _
                        | exact ite_sub_val _ _
                        | exact ite_val_sub _ _
                        | exact (ite_val_sub _ _).symm
                        | exact (ite_sub_val _ _).symm
                        | refine congrArg₂ (· + ·) ?_ ?_)
                  · simp [toX, scMap2, triFun, hv, show v ≠ q.1.1 from fun h => hv (h ▸ hf1),
                      show v ≠ q.1.2.1 from fun h => hv (h ▸ hf2),
                        show v ≠ q.1.2.2 from fun h => hv (h ▸ hf3)]
                simp only [Set.mem_preimage, S]
                have heqv : ∀ hx, eqv.symm ⟨scMap2 K q t, hx⟩ = scMap2 KH qH t := fun _ =>
                  eqv.injective ((eqv.apply_symm_apply _).trans (Subtype.ext hto.symm))
                exact ⟨fun ⟨hx, h⟩ => heqv hx ▸ h,
                  fun h => ⟨hto ▸ htoX_fix _, (heqv _).symm ▸ h⟩⟩
              rw [heq]; exact hZ2 qH
            · have heq : scMap2 K q ⁻¹' S = (scMap2 K q ⁻¹' S) ∩ {t | t.1 2 = 0} :=
                Set.left_eq_inter.mpr fun t ⟨hx, _⟩ => by
                  by_contra h2
                  exact hf3 (hpos_fix ⟨_, hx⟩ q.1.2.2 (by
                    simp [scMap2, triFun, n13.symm, n23.symm, show t.1 2 ≠ 0 from h2]))
              rw [heq]; exact hface_cl 2
          · have heq : scMap2 K q ⁻¹' S = (scMap2 K q ⁻¹' S) ∩ {t | t.1 1 = 0} :=
              Set.left_eq_inter.mpr fun t ⟨hx, _⟩ => by
                by_contra h1
                exact hf2 (hpos_fix ⟨_, hx⟩ q.1.2.1 (by simp [scMap2, triFun, n12.symm, n23,
                  show t.1 1 ≠ 0 from h1]))
            rw [heq]; exact hface_cl 1
        · have heq : scMap2 K q ⁻¹' S = (scMap2 K q ⁻¹' S) ∩ {t | t.1 0 = 0} :=
            Set.left_eq_inter.mpr fun t ⟨hx, _⟩ => by
              by_contra h0
              exact hf1 (hpos_fix ⟨_, hx⟩ q.1.1 (by simp [scMap2, triFun, n12, n13,
                show t.1 0 ≠ 0 from h0]))
          rw [heq]; exact hface_cl 0 }

open Classical in
private lemma fixedGroupSC_locally_collapsible {G : Type} [Group G] (fil : Aleph1Filtration G)
    (H : Subgroup G) (hH : Countable H) :
    ∃ _ : (fixedGroupSC fil H).V, ∀ F : FinSub (fixedGroupSC fil H),
      ∃ (Q : FinSub (fixedGroupSC fil H)) (r : (fixedGroupSC fil H).V),
        F.Le Q ∧ IsCollapsibleTo Q r := by
  classical
  let KH := fixedGroupSC fil H
  let vUp : ∀ (v : KH.V) {b : Om1}, v.1.1 ≤ b → KH.V := fun v {b} h =>
    ⟨⟨b, cosetMapOfLe (fil.mono h) v.1.2⟩, fun g hg => by
      rw [← cosetMapOfLe_smul, v.2 g hg]⟩
  have hvUp_self : ∀ (v : KH.V) (h : v.1.1 ≤ v.1.1), vUp v h = v := fun v _ => by
    rcases v with ⟨⟨av, cv⟩, _⟩; apply Subtype.ext
    refine Sigma.ext rfl (heq_of_eq ?_)
    obtain ⟨_, rfl⟩ := QuotientGroup.mk_surjective cv; rfl
  have hvUp_trans : ∀ (v : KH.V) {b c : Om1} (h1 : v.1.1 ≤ b) (h2 : b ≤ c),
      vUp (vUp v h1) h2 = vUp v (le_trans h1 h2) := fun v {_ _} h1 h2 =>
    Subtype.ext (Sigma.ext rfl (heq_of_eq (cosetMapOfLe_comp (fil.mono h1) (fil.mono h2) v.1.2)))
  let belowV : KH.V → KH.V → Prop := fun u r => ∃ h : u.1.1 ≤ r.1.1, vUp u h = r
  have hbelow_refl : ∀ r : KH.V, belowV r r := fun r => ⟨le_rfl, hvUp_self r le_rfl⟩
  have hcast_vUp : ∀ {x y : KH.V} (e : x = y) {c : Om1} (h : x.1.1 ≤ c) (h' : y.1.1 ≤ c),
      vUp x h = vUp y h' := by rintro x _ rfl _ _ _; rfl
  have hbelow_trans : ∀ {u w r : KH.V}, belowV u w → belowV w r → belowV u r :=
    fun ⟨h1, e1⟩ ⟨h2, e2⟩ =>
      ⟨le_trans h1 h2, (hvUp_trans _ h1 h2).symm.trans ((hcast_vUp e1 h2 h2).trans e2)⟩
  have hbelow_of_edge : ∀ {p : KH.V × KH.V}, p ∈ KH.E → belowV p.1 p.2 :=
    fun ⟨_, h, hc⟩ => ⟨h, Subtype.ext (Sigma.ext rfl (heq_of_eq hc))⟩
  have hbelow_factor : ∀ {u r : KH.V} {m : Om1}, belowV u r →
      (h1 : u.1.1 ≤ m) → (h2 : m ≤ r.1.1) → belowV (vUp u h1) r :=
    fun ⟨_, er⟩ h1 h2 => ⟨h2, (hvUp_trans _ h1 h2).trans er⟩
  let restrictBelow : FinSub KH → KH.V → FinSub KH := fun F w =>
    { V0 := F.V0.filter fun u => belowV u w
      E1 := F.E1.filter fun p => belowV p.2 w
      T2 := F.T2.filter fun q => belowV q.2.2 w
      e_sub := fun hp => F.e_sub (Finset.mem_filter.mp hp).1
      t_sub := fun hq => F.t_sub (Finset.mem_filter.mp hq).1
      e_verts := fun hp => by
        obtain ⟨hpF, hbw⟩ := Finset.mem_filter.mp hp
        exact ⟨Finset.mem_filter.mpr ⟨(F.e_verts hpF).1,
          hbelow_trans (hbelow_of_edge (F.e_sub hpF)) hbw⟩,
          Finset.mem_filter.mpr ⟨(F.e_verts hpF).2, hbw⟩⟩
      t_edges := fun hq => by
        obtain ⟨hqF, hbw⟩ := Finset.mem_filter.mp hq
        have hte := F.t_edges hqF
        exact ⟨Finset.mem_filter.mpr ⟨hte.1, hbelow_trans (hbelow_of_edge (F.e_sub hte.2.1)) hbw⟩,
          Finset.mem_filter.mpr ⟨hte.2.1, hbw⟩, Finset.mem_filter.mpr ⟨hte.2.2, hbw⟩⟩ }
  have hbelow_disj : ∀ {w1 w2 u : KH.V}, w1.1.1 = w2.1.1 → belowV u w1 → belowV u w2 →
      w1 = w2 := fun {w1 w2 u} ho ⟨h1, e1⟩ ⟨h2, e2⟩ => by
    have : vUp u h1 = vUp u h2 := by
      rcases w1 with ⟨⟨a1, c1⟩, f1⟩; rcases w2 with ⟨⟨a2, c2⟩, f2⟩
      dsimp at ho; subst ho; rfl
    exact e1.symm.trans (this.trans e2)
  have hstar_graft : ∀ (r : KH.V) (m : Om1) (S : Finset KH.V)
      (hSm : ∀ w ∈ S, w.1.1 = m ∧ (w, r) ∈ KH.E)
      (Qof : ∀ w ∈ S, FinSub KH)
      (hQcol : ∀ (w : KH.V) (hw : w ∈ S), IsCollapsibleTo (Qof w hw) w)
      (hQbel : ∀ (w : KH.V) (hw : w ∈ S) (u : KH.V), u ∈ (Qof w hw).V0 → belowV u w),
      ∃ Qb : FinSub KH, IsCollapsibleTo Qb r ∧ r ∈ Qb.V0 ∧
        (∀ u ∈ Qb.V0, u = r ∨ ∃ (w : KH.V) (hw : w ∈ S), u ∈ (Qof w hw).V0) ∧
        (∀ p ∈ Qb.E1, p.2 = r → ∃ w ∈ S, p = (w, r)) ∧
        (∀ (w : KH.V) (hw : w ∈ S), (Qof w hw).Le Qb ∧ (w, r) ∈ Qb.E1) := by
    intro r m S
    induction S using Finset.induction_on with
    | empty =>
      intro _ _ _ _
      refine ⟨FinSub.point KH r, IsCollapsibleTo.point r, Finset.mem_singleton_self r,
        fun u hu => Or.inl (Finset.mem_singleton.mp hu),
        fun p hp => (Finset.notMem_empty _ hp).elim,
        fun _ hw => (Finset.notMem_empty _ hw).elim⟩
    | insert w0 T hw0 ih =>
      intro hSm Qof hQcol hQbel
      obtain ⟨Qb', hcol', hr', hV', hE', hsub'⟩ := ih
        (fun w hw => hSm w (Finset.mem_insert_of_mem hw))
        (fun w hw => Qof w (Finset.mem_insert_of_mem hw))
        (fun w hw => hQcol w (Finset.mem_insert_of_mem hw))
        (fun w hw => hQbel w (Finset.mem_insert_of_mem hw))
      have hw0_in : w0 ∈ insert w0 T := Finset.mem_insert_self w0 T
      have hw0E : (w0, r) ∈ KH.E := (hSm w0 hw0_in).2
      have hmr : m < r.1.1 := (hSm w0 hw0_in).1 ▸ KH.edge_lt hw0E
      have hdisj : ∀ u ∈ (Qof w0 hw0_in).V0, u ∉ Qb'.V0 := fun u hu hQb => by
        have hbu := hQbel w0 hw0_in u hu
        rcases hV' u hQb with rfl | ⟨w, hwT, huw⟩
        · exact not_lt_of_ge hbu.1 ((hSm w0 hw0_in).1.symm ▸ hmr)
        · have heq := hbelow_disj
            ((hSm w0 hw0_in).1.trans (hSm w (Finset.mem_insert_of_mem hwT)).1.symm)
            hbu (hQbel w (Finset.mem_insert_of_mem hwT) u huw)
          exact hw0 (heq ▸ hwT)
      let Qleaf : FinSub KH := (Qof w0 hw0_in).union (FinSub.ofEdge KH ⟨(w0, r), hw0E⟩)
      have hw0_mem : w0 ∈ (Qof w0 hw0_in).V0 := (hQcol w0 hw0_in).root_mem
      have hr_not : r ∉ (Qof w0 hw0_in).V0 := fun h => hdisj r h hr'
      have hQleaf_col : IsCollapsibleTo Qleaf r := by
        have hreroot : ∀ {Q : FinSub KH} {w : KH.V}, IsCollapsibleTo Q w →
            r ∉ Q.V0 → ∀ (hwE : (w, r) ∈ KH.E),
            IsCollapsibleTo (Q.union (FinSub.ofEdge KH ⟨(w, r), hwE⟩)) r := by
          intro Q w hcol; induction hcol with
          | point w =>
            intro hrn hwE
            have hwr : w ≠ r := fun h => hrn (h ▸ Finset.mem_singleton_self w)
            exact IsCollapsibleTo.addLeaf (IsCollapsibleTo.point r)
              (by simp [FinSub.point, hwr]) (Finset.mem_singleton_self r) hwE (Or.inl rfl)
              (fun v => by simp [FinSub.mem_union_V0, FinSub.point, FinSub.ofEdge])
              (fun p => by simp [FinSub.mem_union_E1, FinSub.point, FinSub.ofEdge])
              (by ext q; simp [FinSub.mem_union_T2, FinSub.point, FinSub.ofEdge])
          | @addLeaf F' F w u z p0 hcol' hu hz hp0 hdir hV hE hT ih =>
            intro hrn hwE
            have hrn' : r ∉ F'.V0 := fun h => hrn ((hV r).mpr (Or.inr h))
            have hur : u ≠ r := fun h => hrn ((hV r).mpr (Or.inl h.symm))
            have hwu : w ≠ u := fun h => hu (h ▸ hcol'.root_mem)
            exact IsCollapsibleTo.addLeaf (ih hrn' hwE)
              (fun h => by
                rcases FinSub.mem_union_V0.mp h with h1 | h2
                · exact hu h1
                · rcases (by simpa [FinSub.ofEdge] using h2 : u = w ∨ u = r) with rfl | rfl
                  · exact hwu rfl
                  · exact hur rfl)
              (FinSub.mem_union_V0.mpr (Or.inl hz)) hp0 hdir
              (fun v => by simp only [FinSub.mem_union_V0, hV, or_assoc])
              (fun p => by simp only [FinSub.mem_union_E1, hE, or_assoc])
              (by ext q; simp only [FinSub.mem_union_T2, hT])
          | @addTri F' F w a b c _ hq hab hbc hac hV hE hT ih =>
            intro hrn hwE
            have hne_wr : (a, c) ≠ (w, r) := fun h =>
              hrn (hV ▸ (Prod.mk.inj h).2 ▸ (F'.e_verts hbc).2)
            exact IsCollapsibleTo.addTri (ih (hV ▸ hrn) hwE) hq
              (FinSub.mem_union_E1.mpr (Or.inl hab))
              (FinSub.mem_union_E1.mpr (Or.inl hbc))
              (fun h => by
                rcases FinSub.mem_union_E1.mp h with h1 | h2
                · exact hac h1
                · exact hne_wr (by simpa [FinSub.ofEdge] using h2))
              (by ext v; simp only [FinSub.mem_union_V0, hV])
              (fun p => by simp only [FinSub.mem_union_E1, hE, or_assoc])
              (fun q => by simp only [FinSub.mem_union_T2, hT, or_assoc])
        exact hreroot (hQcol w0 hw0_in) hr_not hw0E
      have hQb_col : IsCollapsibleTo (Qb'.union Qleaf) r :=
        hcol'.graft hQleaf_col fun v hv1 hv2 => by
          rcases FinSub.mem_union_V0.mp hv2 with hvQ | hvE
          · exact (hdisj v hvQ hv1).elim
          · have hvE' : v = w0 ∨ v = r := by simpa [FinSub.ofEdge] using hvE
            rcases hvE' with hvw | hvr
            · exact (hdisj w0 hw0_mem (hvw ▸ hv1)).elim
            · exact hvr
      refine ⟨Qb'.union Qleaf, hQb_col, FinSub.mem_union_V0.mpr (Or.inl hr'), fun u hu => ?_,
        fun p hp hpr => ?_, fun w hw => ?_⟩
      · rcases FinSub.mem_union_V0.mp hu with h1 | h2
        · rcases hV' u h1 with rfl | ⟨w, hwT, huw⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨w, Finset.mem_insert_of_mem hwT, huw⟩
        · rcases FinSub.mem_union_V0.mp h2 with hQ | hE
          · exact Or.inr ⟨w0, hw0_in, hQ⟩
          · have hE' : u = w0 ∨ u = r := by simpa [FinSub.ofEdge] using hE
            rcases hE' with huw | hur
            · exact Or.inr ⟨w0, hw0_in, huw ▸ hw0_mem⟩
            · exact Or.inl hur
      · rcases FinSub.mem_union_E1.mp hp with h1 | h2
        · obtain ⟨w, hwT, hpw⟩ := hE' p h1 hpr
          exact ⟨w, Finset.mem_insert_of_mem hwT, hpw⟩
        · rcases FinSub.mem_union_E1.mp h2 with hQ | hE
          · exfalso; exact hr_not (hpr ▸ ((Qof w0 hw0_in).e_verts hQ).2)
          · exact ⟨w0, hw0_in, Finset.mem_singleton.mp hE⟩
      · rcases Finset.mem_insert.mp hw with rfl | hwT
        · exact ⟨FinSub.le_trans (FinSub.le_union_left _ _) (FinSub.le_union_right _ _),
            FinSub.mem_union_E1.mpr (Or.inr (FinSub.mem_union_E1.mpr
              (Or.inr (Finset.mem_singleton_self _))))⟩
        · exact ⟨FinSub.le_trans (hsub' w hwT).1 (FinSub.le_union_left _ _),
            FinSub.mem_union_E1.mpr (Or.inl (hsub' w hwT).2)⟩
  have hmain : ∀ (d : Om1) (r : KH.V), r.1.1 = d → ∀ F : FinSub KH,
      (∀ u ∈ F.V0, belowV u r) →
      ∃ Q : FinSub KH, F.Le Q ∧ (∀ u ∈ Q.V0, belowV u r) ∧ IsCollapsibleTo Q r := by
    intro d
    induction d using WellFoundedLT.induction with
    | ind d ih =>
      intro r hrd F hFbel
      rcases om1_trichotomy d with hd0 | ⟨m, hdm⟩ | hlim
      · refine ⟨FinSub.point KH r, ⟨fun u hu => ?_, fun p hp => ?_, fun q hq => ?_⟩,
          fun u hu => Finset.mem_singleton.mp hu ▸ hbelow_refl r, IsCollapsibleTo.point r⟩
        · obtain ⟨hle, heq⟩ := hFbel u hu
          have h0 : om1Val u.1.1 = 0 :=
            le_antisymm (hd0 ▸ hrd ▸ om1_le_iff.mp hle) zero_le
          have hud : u.1.1 = r.1.1 := om1Val_inj (h0.trans (hrd.symm ▸ hd0).symm)
          have hur : u = r := by
            rcases u with ⟨⟨au, cu⟩, fu⟩; rcases r with ⟨⟨ar, cr⟩, fr⟩
            dsimp at hud; subst hud
            exact (hvUp_self ⟨⟨au, cu⟩, fu⟩ le_rfl).symm.trans heq
          exact Finset.mem_singleton.mpr hur
        · exfalso
          have hlt := KH.edge_lt (F.e_sub hp)
          have hle := (hFbel p.2 (F.e_verts hp).2).1
          have : om1Val p.2.1.1 ≤ 0 := hd0 ▸ hrd ▸ om1_le_iff.mp hle
          exact not_lt_of_ge this (lt_of_le_of_lt zero_le (om1_lt_iff.mp hlt))
        · exfalso
          have hp := (F.t_edges hq).1
          have hlt := KH.edge_lt (F.e_sub hp)
          have hle := (hFbel _ (F.e_verts hp).2).1
          have : om1Val q.2.1.1.1 ≤ 0 := hd0 ▸ hrd ▸ om1_le_iff.mp hle
          exact not_lt_of_ge this (lt_of_le_of_lt zero_le (om1_lt_iff.mp hlt))
      · have hmd : m < d := hdm.symm ▸ lt_om1Succ m
        have hum : ∀ u ∈ F.V0, u ≠ r → u.1.1 ≤ m := fun u hu hne => by
          obtain ⟨hle, heq⟩ := hFbel u hu
          rcases eq_or_lt_of_le hle with ho | hlt
          · exfalso; apply hne
            rcases u with ⟨⟨au, cu⟩, fu⟩; rcases r with ⟨⟨ar, cr⟩, fr⟩
            dsimp at ho; subst ho
            exact (hvUp_self _ le_rfl).symm.trans heq
          · exact lt_om1Succ_iff.mp (hdm ▸ hrd ▸ hlt)
        let lowV := F.V0.filter fun u => u ≠ r
        let projM : {u // u ∈ lowV} → KH.V := fun u =>
          vUp u.1 (hum u.1 (Finset.mem_filter.mp u.2).1 (Finset.mem_filter.mp u.2).2)
        let S : Finset KH.V := lowV.attach.image projM
        have hSm : ∀ w ∈ S, w.1.1 = m ∧ (w, r) ∈ KH.E := fun w hw => by
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hw
          have hbw : belowV (projM u) r := hbelow_factor
            (hFbel u.1 (Finset.mem_filter.mp u.2).1)
            (hum u.1 (Finset.mem_filter.mp u.2).1 (Finset.mem_filter.mp u.2).2)
            (hrd.symm ▸ hmd.le)
          obtain ⟨h1, h2⟩ := hbw
          exact ⟨rfl, Or.inl ⟨m, Prod.ext rfl (by rw [hrd, hdm])⟩, h1,
            eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h2)).2⟩
        have hih_w : ∀ (w : KH.V), w ∈ S →
            ∃ Qw : FinSub KH, (restrictBelow F w).Le Qw ∧
              (∀ u ∈ Qw.V0, belowV u w) ∧ IsCollapsibleTo Qw w := fun w hw =>
          ih m hmd w (hSm w hw).1 (restrictBelow F w) fun _ hu => (Finset.mem_filter.mp hu).2
        choose Qw hQw_le hQw_bel hQw_col using hih_w
        obtain ⟨Qb, hQb_col, hrQb, hQb_V, _, hQb_sub⟩ :=
          hstar_graft r m S hSm Qw hQw_col hQw_bel
        refine ⟨Qb, ⟨fun u hu => ?_, fun p hp => ?_, fun q hq => ?_⟩, fun u hu => ?_, hQb_col⟩
        · by_cases hur : u = r
          · exact hur ▸ hrQb
          · have huL : u ∈ lowV := Finset.mem_filter.mpr ⟨hu, hur⟩
            let w := projM ⟨u, huL⟩
            have hwS : w ∈ S := Finset.mem_image_of_mem projM (Finset.mem_attach _ _)
            have huR : u ∈ (restrictBelow F w).V0 :=
              Finset.mem_filter.mpr ⟨hu, hum u hu hur, rfl⟩
            exact (hQb_sub w hwS).1.1 ((hQw_le w hwS).1 huR)
        · by_cases hpr : p.2 = r
          · have hpe := F.e_sub hp
            rcases hpe.1 with ⟨m', hm'⟩ | ⟨l, _, _, _, hl⟩
            · have hmm : m' = m :=
                om1Succ_inj ((Prod.mk.inj hm').2.symm.trans (hpr ▸ hrd.trans hdm))
              have hp1m : p.1.1.1 = m := (Prod.mk.inj hm').1.trans hmm
              have hne : p.1 ≠ r :=
                  fun h => (KH.edge_lt hpe).ne (congrArg KH.ord (h.trans hpr.symm))
              have hpL : p.1 ∈ lowV := Finset.mem_filter.mpr ⟨(F.e_verts hp).1, hne⟩
              have hpw : projM ⟨p.1, hpL⟩ = p.1 := by
                have haux : ∀ (v : KH.V) (hv : v ∈ lowV), v.1.1 = m → projM ⟨v, hv⟩ = v := by
                  rintro ⟨⟨av, cv⟩, fv⟩ hv hm'; dsimp [projM] at hm' ⊢; subst hm'
                  exact hvUp_self (⟨⟨av, cv⟩, fv⟩ : KH.V) le_rfl
                exact haux p.1 hpL hp1m
              have hwS : p.1 ∈ S := hpw ▸ Finset.mem_image_of_mem projM (Finset.mem_attach _ _)
              exact (show p = (p.1, r) from Prod.ext rfl hpr) ▸ (hQb_sub p.1 hwS).2
            · exfalso
              have hv : om1Val l.1 = Order.succ (om1Val m) := by
                rw [← om1Val_succ, ← hdm, ← hrd, ← hpr, (Prod.mk.inj hl).2]
              exact Order.not_isSuccLimit_succ (om1Val m) (hv ▸ l.2)
          · have hp2L : p.2 ∈ lowV := Finset.mem_filter.mpr ⟨(F.e_verts hp).2, hpr⟩
            let w := projM ⟨p.2, hp2L⟩
            have hwS : w ∈ S := Finset.mem_image_of_mem projM (Finset.mem_attach _ _)
            exact (hQb_sub w hwS).1.2.1 ((hQw_le w hwS).2.1
              (Finset.mem_filter.mpr ⟨hp, hum p.2 (F.e_verts hp).2 hpr, rfl⟩))
        · have hqt := F.t_sub hq
          have hq3_ne : q.2.2 ≠ r := fun hqr => by
            obtain ⟨l, _, _, _, hl⟩ := hqt.1
            have hv : om1Val l.1 = Order.succ (om1Val m) := by
              rw [← om1Val_succ, ← hdm, ← hrd, ← hqr, (Prod.mk.inj (Prod.mk.inj hl).2).2]
            exact Order.not_isSuccLimit_succ (om1Val m) (hv ▸ l.2)
          have hqL : q.2.2 ∈ lowV := Finset.mem_filter.mpr ⟨(F.e_verts (F.t_edges hq).2.1).2,
              hq3_ne⟩
          let w := projM ⟨q.2.2, hqL⟩
          have hwS : w ∈ S := Finset.mem_image_of_mem projM (Finset.mem_attach _ _)
          exact (hQb_sub w hwS).1.2.2 ((hQw_le w hwS).2.2
            (Finset.mem_filter.mpr ⟨hq, hum _ (F.e_verts (F.t_edges hq).2.1).2 hq3_ne, rfl⟩))
        · rcases hQb_V u hu with rfl | ⟨w, hwS, huw⟩
          · exact hbelow_refl u
          · exact hbelow_trans (hQw_bel w hwS u huw) (hbelow_of_edge (hSm w hwS).2)
      · let l : LimOm1 := ⟨d, hlim⟩
        let lowV := F.V0.filter fun u => u ≠ r
        have hlow_lt : ∀ u ∈ lowV, u.1.1 < l.1 := fun u hu => by
          obtain ⟨huF, hne⟩ := Finset.mem_filter.mp hu
          obtain ⟨hle, heq⟩ := hFbel u huF
          rcases eq_or_lt_of_le hle with ho | hlt
          · exfalso; apply hne
            rcases u with ⟨⟨au, cu⟩, fu⟩; rcases r with ⟨⟨ar, cr⟩, fr⟩
            dsimp at ho; subst ho; exact (hvUp_self _ le_rfl).symm.trans heq
          · change u.1.1 < d; rwa [← hrd]
        let bMax := finsetMaxOm1 lowV (cfSeq l 0) (fun u => u.1.1)
        have hbMax_lt : bMax < l.1 := finset_fold_max_lt lowV (cfSeq l 0) l.1 _
          (cfSeq_lt l 0) hlow_lt
        obtain ⟨N0, hN0⟩ := cfSeq_cofinal l hbMax_lt
        let N : ℕ := N0 + 1
        have hlow_N : ∀ u ∈ lowV, u.1.1 ≤ cfSeq l N := fun u hu =>
          le_trans ((finset_le_fold_max lowV (cfSeq l 0) _).2 u hu)
            (le_trans hN0 (cfSeq_strictMono l (Nat.lt_succ_self N0)).le)
        have hlow_strict : ∀ u ∈ lowV, u.1.1 < cfSeq l N := fun u hu =>
          lt_of_le_of_lt (le_trans ((finset_le_fold_max lowV (cfSeq l 0) _).2 u hu) hN0)
            (cfSeq_strictMono l (Nat.lt_succ_self N0))
        let fanSteps : List BasicStep := (List.range N).flatMap (ordStepSteps l)
        have hfan_chain : ∀ k : ℕ, k > 0 →
            let L := (List.range k).flatMap (ordStepSteps l)
            ∃ hne : L ≠ [],
              List.IsChain (fun a b : BasicStep => a.dst = b.src) L ∧
              (L.head hne).src = cfSeq l 0 ∧ (L.getLast hne).dst = cfSeq l k ∧
              (∀ e ∈ L, ∃ n < k, e ∈ ordStepSteps l n) := by
          intro k hk
          induction k with
          | zero => omega
          | succ j ihj =>
            have hlt_j : cfSeq l j < cfSeq l (j + 1) := cfSeq_strictMono l (Nat.lt_succ_self j)
            obtain ⟨_, hch_j, _, hpos_j⟩ := gammaSteps_spec _ _ hlt_j.le
            obtain ⟨hne_j, hhead_j, hlast_j⟩ := hpos_j hlt_j
            cases j with
            | zero =>
              have hr1 : (List.range 1).flatMap (ordStepSteps l) = ordStepSteps l 0 := by
                rw [List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil]
              rw [hr1]
              exact ⟨hne_j, hch_j, hhead_j, hlast_j, fun e he => ⟨0, Nat.zero_lt_one, he⟩⟩
            | succ j' =>
              obtain ⟨hne1, hch1, hhead1, hlast1, hmem1⟩ := ihj (Nat.succ_pos j')
              have hrw : (List.range (j' + 1 + 1)).flatMap (ordStepSteps l) =
                  (List.range (j' + 1)).flatMap (ordStepSteps l) ++ ordStepSteps l (j' + 1) := by
                rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                  List.append_nil]
              simp only [hrw]
              refine ⟨List.append_ne_nil_of_right_ne_nil _ hne_j, ?_, ?_, ?_, ?_⟩
              · refine List.IsChain.append hch1 hch_j fun x hx y hy => ?_
                rw [List.getLast?_eq_some_getLast hne1] at hx
                rw [List.head?_eq_some_head hne_j] at hy
                rw [← Option.some.inj hx, ← Option.some.inj hy, hlast1, hhead_j]
              · rw [List.head_append_of_ne_nil hne1]; exact hhead1
              · rw [List.getLast_append_of_ne_nil _ hne_j]; exact hlast_j
              · intro e he
                rcases List.mem_append.mp he with h1 | h2
                · obtain ⟨n, hn, hen⟩ := hmem1 e h1; exact ⟨n, Nat.lt_succ_of_lt hn, hen⟩
                · exact ⟨j' + 1, Nat.lt_succ_self _, h2⟩
        obtain ⟨hfan_ne, hfan_ch, _, hfan_last, hfan_mem⟩ := hfan_chain N (Nat.succ_pos N0)
        have hfan_edst : ∀ e ∈ fanSteps, e.dst ≤ cfSeq l N := fun e he => by
          obtain ⟨n, hn, hen⟩ := hfan_mem e he
          have hnn : cfSeq l n ≤ cfSeq l (n + 1) := (cfSeq_strictMono l (Nat.lt_succ_self n)).le
          exact le_trans ((gammaSteps_spec _ _ hnn).1 e hen).2
            ((cfSeq_strictMono l).monotone (Nat.succ_le_of_lt hn))
        have hfan_tri : ∀ e ∈ fanSteps, (e.src, e.dst, l.1) ∈ ordTSet := fun e he => by
          obtain ⟨n, _, hen⟩ := hfan_mem e he; exact ⟨l, n, e, hen, rfl⟩
        have htopE_in_fan : ∀ p ∈ F.E1, p.2 = r → ∃ e ∈ fanSteps, p.1.1.1 = e.src := by
          intro p hp hpr
          have h1L : p.1 ∈ lowV := Finset.mem_filter.mpr ⟨(F.e_verts hp).1,
            fun h => (KH.edge_lt (F.e_sub hp)).ne (congrArg KH.ord (h.trans hpr.symm))⟩
          have h1lt : p.1.1.1 < cfSeq l N := hlow_strict p.1 h1L
          rcases (F.e_sub hp).1 with ⟨m', hm'⟩ | ⟨l', n, e, he, heq⟩
          · exfalso
            have hv : om1Val l.1 = Order.succ (om1Val m') := by
              change om1Val d = _; rw [← hrd, ← hpr, (Prod.mk.inj hm').2, om1Val_succ]
            exact Order.not_isSuccLimit_succ (om1Val m') (hv ▸ hlim)
          · have hll : l' = l := Subtype.ext ((Prod.mk.inj heq).2.symm.trans (hpr ▸ hrd))
            subst hll
            have hsrc : p.1.1.1 = e.src := (Prod.mk.inj heq).1
            have hnn : cfSeq l n ≤ cfSeq l (n + 1) := (cfSeq_strictMono l (Nat.lt_succ_self n)).le
            have hn_lt : n < N := by
              by_contra hge
              have hle' : cfSeq l N ≤ e.src := le_trans
                ((cfSeq_strictMono l).monotone (le_of_not_gt hge))
                ((gammaSteps_spec _ _ hnn).1 e he).1
              exact not_lt_of_ge hle' (hsrc ▸ h1lt)
            exact ⟨e, List.mem_flatMap.mpr ⟨n, List.mem_range.mpr hn_lt, he⟩, hsrc⟩
        have htopT_in_fan : ∀ q ∈ F.T2, q.2.2 = r →
            ∃ e ∈ fanSteps, q.1.1.1 = e.src ∧ q.2.1.1.1 = e.dst := by
          intro q hq hqr
          have h1L : q.1 ∈ lowV := Finset.mem_filter.mpr ⟨(F.e_verts (F.t_edges hq).1).1,
            fun h => (KH.edge_lt (F.e_sub (F.t_edges hq).2.2)).ne
              (congrArg KH.ord (h.trans hqr.symm))⟩
          obtain ⟨l', n, e, he, heq⟩ := (F.t_sub hq).1
          have h1 := (Prod.mk.inj heq).1
          have h2 := (Prod.mk.inj (Prod.mk.inj heq).2).1
          have h3 := (Prod.mk.inj (Prod.mk.inj heq).2).2
          have hll : l' = l := Subtype.ext (h3.symm.trans (hqr ▸ hrd))
          subst hll
          have hnn : cfSeq l n ≤ cfSeq l (n + 1) := (cfSeq_strictMono l (Nat.lt_succ_self n)).le
          have hn_lt : n < N := by
            by_contra hge
            exact not_lt_of_ge (le_trans ((cfSeq_strictMono l).monotone (le_of_not_gt hge))
              ((gammaSteps_spec _ _ hnn).1 e he).1) (h1 ▸ hlow_strict q.1 h1L)
          exact ⟨e, List.mem_flatMap.mpr ⟨n, List.mem_range.mpr hn_lt, he⟩, h1, h2⟩
        have hcMem : ∀ (a : Om1) (u : {z : KH.V // z ∈ lowV.filter fun w => w.1.1 ≤ a}),
            u.1 ∈ lowV ∧ u.1.1.1 ≤ a := fun _ u => Finset.mem_filter.mp u.2
        let cProj : (a : Om1) → {z : KH.V // z ∈ lowV.filter fun w => w.1.1 ≤ a} → KH.V :=
          fun a u => vUp u.1 (hcMem a u).2
        let cAt : Om1 → Finset KH.V := fun a =>
          (lowV.filter fun w => w.1.1 ≤ a).attach.image (cProj a)
        have hcAt_spec : ∀ (a : Om1) (v : KH.V), v ∈ cAt a →
            a ≤ l.1 → v.1.1 = a ∧ belowV v r := fun a v hv hal => by
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
          have huF : u.1 ∈ F.V0 := (Finset.mem_filter.mp (hcMem a u).1).1
          exact ⟨rfl, hbelow_factor (hFbel u.1 huF) (hcMem a u).2 (hrd.symm ▸ hal)⟩
        have hcAt_mem : ∀ u ∈ lowV, ∀ (a : Om1) (h : u.1.1 ≤ a), vUp u h ∈ cAt a :=
          fun u hu a h => by
            have hm : u ∈ lowV.filter (fun w => w.1.1 ≤ a) := Finset.mem_filter.mpr ⟨hu, h⟩
            exact Finset.mem_image_of_mem (cProj a) (Finset.mem_attach _ ⟨u, hm⟩)
        have hcAt_step : ∀ {a b : Om1} {v : KH.V}, v ∈ cAt a → ∀ (hvb : v.1.1 ≤ b),
            vUp v hvb ∈ cAt b := fun {a b v} hv hvb => by
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
          dsimp only [cProj]
          have hab : a ≤ b := hvb
          rw [hvUp_trans u.1 (hcMem a u).2 hab]
          exact hcAt_mem u.1 (hcMem a u).1 b (le_trans (hcMem a u).2 hab)
        let eUp : BasicStep → KH.V → KH.V := fun e v =>
          if h : v.1.1 ≤ e.dst then vUp v h else v
        have heUp_eq : ∀ (e : BasicStep) (v : KH.V) (h : v.1.1 ≤ e.dst),
            eUp e v = vUp v h := fun e v h => dif_pos h
        have hcAt_fst : ∀ {a : Om1} {v : KH.V}, v ∈ cAt a → v.1.1 = a := fun hv => by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hv; rfl
        let stepE : BasicStep → Finset (KH.V × KH.V) := fun e =>
          (cAt e.src).attach.image fun v =>
            (v.1, vUp v.1 ((hcAt_fst v.2).le.trans e.src_lt_dst.le))
        let baseEdges : Finset (KH.V × KH.V) :=
          fanSteps.foldr (fun e acc => stepE e ∪ acc) ∅
        have hmem_baseE : ∀ e ∈ fanSteps, ∀ (v : KH.V) (hv : v ∈ cAt e.src),
            (v, vUp v ((hcAt_fst hv).le.trans e.src_lt_dst.le)) ∈ baseEdges := by
          intro e he v hv
          have : ∀ L : List BasicStep, e ∈ L →
              stepE e ⊆ L.foldr (fun s acc => stepE s ∪ acc) ∅ := by
            intro L; induction L with
            | nil => intro h; exact (List.not_mem_nil h).elim
            | cons s tl ihL =>
              intro h; rcases List.mem_cons.mp h with rfl | hm
              · exact Finset.subset_union_left
              · exact Finset.Subset.trans (ihL hm) Finset.subset_union_right
          exact this fanSteps he (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨v, hv⟩))
        have hbaseE_spec : ∀ p ∈ baseEdges,
            p ∈ KH.E ∧ p.1.1.1 ≤ cfSeq l N ∧ p.2.1.1 ≤ cfSeq l N ∧
            belowV p.1 r ∧ belowV p.2 r := by
          have : ∀ L : List BasicStep, (∀ e ∈ L, e ∈ fanSteps) →
              ∀ p ∈ L.foldr (fun s acc => stepE s ∪ acc) ∅,
              p ∈ KH.E ∧ p.1.1.1 ≤ cfSeq l N ∧ p.2.1.1 ≤ cfSeq l N ∧
              belowV p.1 r ∧ belowV p.2 r := by
            intro L; induction L with
            | nil => intro _ _ h; exact (Finset.notMem_empty _ h).elim
            | cons e tl ihL =>
              intro hsub p hp
              rcases Finset.mem_union.mp hp with h1 | h2
              · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h1
                have heF := hsub e (List.mem_cons_self ..)
                have hdN := hfan_edst e heF
                have hsN := le_trans e.src_lt_dst.le hdN
                have hvs := hcAt_spec e.src v.1 v.2 (le_trans hsN (cfSeq_lt l N).le)
                have hvd : v.1.1.1 ≤ e.dst := (hcAt_fst v.2).le.trans e.src_lt_dst.le
                have hpe : (v.1, vUp v.1 hvd) ∈ KH.E :=
                  ⟨hvs.1.symm ▸ basicStep_mem_ordESet e, hvd, rfl⟩
                exact ⟨hpe, hvs.1.symm ▸ hsN, hdN, hvs.2,
                  hbelow_factor hvs.2 hvd (hrd.symm ▸ le_trans hdN (cfSeq_lt l N).le)⟩
              · exact ihL (fun s hs => hsub s (List.mem_cons_of_mem e hs)) p h2
          exact this fanSteps fun _ h => h
        let mTop := cfSeq l N
        let Flow : FinSub KH :=
          { V0 := lowV ∪ cAt mTop ∪ baseEdges.image Prod.fst ∪ baseEdges.image Prod.snd
            E1 := (F.E1.filter fun p => p.2 ≠ r) ∪ baseEdges
            T2 := F.T2.filter fun q => q.2.2 ≠ r
            e_sub := fun hp => (Finset.mem_union.mp hp).elim
              (fun h => F.e_sub (Finset.mem_filter.mp h).1) (fun h => (hbaseE_spec _ h).1)
            t_sub := fun hq => F.t_sub (Finset.mem_filter.mp hq).1
            e_verts := fun {p} hp => by
              rcases Finset.mem_union.mp hp with h1 | h2
              · obtain ⟨hpF, hne2⟩ := Finset.mem_filter.mp h1
                have hne1 : p.1 ≠ r := fun h =>
                  not_lt_of_ge (hFbel p.2 (F.e_verts hpF).2).1 (h ▸ KH.edge_lt (F.e_sub hpF))
                exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(F.e_verts hpF).1, hne1⟩))),
                  Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(F.e_verts hpF).2, hne2⟩)))⟩
              · exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_image_of_mem Prod.fst h2)),
                  Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd h2)⟩
            t_edges := fun {q} hq => by
              obtain ⟨hqF, hne3⟩ := Finset.mem_filter.mp hq
              have hte := F.t_edges hqF
              have hne2 : q.2.1 ≠ r := fun h => not_lt_of_ge
                (hFbel q.2.2 (F.e_verts hte.2.1).2).1 (h ▸ KH.edge_lt (F.e_sub hte.2.1))
              exact ⟨Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hte.1, hne2⟩),
                Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hte.2.1, hne3⟩),
                Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hte.2.2, hne3⟩)⟩ }
        have hFlow_le : ∀ u ∈ Flow.V0, u.1.1 ≤ mTop ∧ belowV u r := fun u hu => by
          rcases Finset.mem_union.mp hu with h123 | h4
          · rcases Finset.mem_union.mp h123 with h12 | h3
            · rcases Finset.mem_union.mp h12 with h1 | h2
              · exact ⟨hlow_N u h1, hFbel u (Finset.mem_filter.mp h1).1⟩
              · have hs := hcAt_spec mTop u h2 (cfSeq_lt l N).le
                exact ⟨hs.1.le, hs.2⟩
            · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h3
              exact ⟨(hbaseE_spec p hp).2.1, (hbaseE_spec p hp).2.2.2.1⟩
          · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h4
            exact ⟨(hbaseE_spec p hp).2.2.1, (hbaseE_spec p hp).2.2.2.2⟩
        let S : Finset KH.V := Flow.V0.attach.image fun u => vUp u.1 (hFlow_le u.1 u.2).1
        have hSm : ∀ w ∈ S, w.1.1 = mTop ∧ (w, r) ∈ KH.E := fun w hw => by
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hw
          obtain ⟨h1, h2⟩ := hbelow_factor (hFlow_le u.1 u.2).2 (hFlow_le u.1 u.2).1
            (hrd.symm ▸ (cfSeq_lt l N).le)
          have he0 : (mTop, r.1.1) ∈ ordESet := by
            rw [hrd]; exact basicStep_mem_ordESet (BasicStep.lim l N)
          exact ⟨rfl, he0, h1, eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h2)).2⟩
        have hcAtN_sub_S : cAt mTop ⊆ S := fun w hw => by
          have hwF : w ∈ Flow.V0 := Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ hw))
          have hwm : w.1.1 = mTop := (hcAt_spec mTop w hw (cfSeq_lt l N).le).1
          have heq : vUp w (hFlow_le w hwF).1 = w := by
            rcases w with ⟨⟨aw, cw⟩, fw⟩; dsimp at hwm; subst hwm
            exact hvUp_self (⟨⟨mTop, cw⟩, fw⟩ : KH.V) le_rfl
          exact heq ▸ Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨w, hwF⟩)
        choose Qw hQw_le hQw_bel hQw_col using fun (w : KH.V) (hw : w ∈ S) =>
          ih mTop (cfSeq_lt l N) w (hSm w hw).1 (restrictBelow Flow w)
            fun _ hu => (Finset.mem_filter.mp hu).2
        obtain ⟨Qb, hQb_col, hrQb, hQb_V, hQb_topE, hQb_sub⟩ :=
          hstar_graft r mTop S hSm Qw hQw_col hQw_bel
        have hFlow_Qb : Flow.Le Qb := by
          refine ⟨fun u hu => ?_, fun p hp => ?_, fun q hq => ?_⟩
          · let w := vUp u (hFlow_le u hu).1
            have hwS : w ∈ S := Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨u, hu⟩)
            exact (hQb_sub w hwS).1.1 ((hQw_le w hwS).1
              (Finset.mem_filter.mpr ⟨hu, (hFlow_le u hu).1, rfl⟩))
          · have hp2 : p.2 ∈ Flow.V0 := (Flow.e_verts hp).2
            let w := vUp p.2 (hFlow_le p.2 hp2).1
            have hwS : w ∈ S := Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨p.2, hp2⟩)
            exact (hQb_sub w hwS).1.2.1 ((hQw_le w hwS).2.1
              (Finset.mem_filter.mpr ⟨hp, (hFlow_le p.2 hp2).1, rfl⟩))
          · have hq3 : q.2.2 ∈ Flow.V0 := (Flow.e_verts (Flow.t_edges hq).2.1).2
            let w := vUp q.2.2 (hFlow_le q.2.2 hq3).1
            have hwS : w ∈ S := Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨q.2.2, hq3⟩)
            exact (hQb_sub w hwS).1.2.2 ((hQw_le w hwS).2.2
              (Finset.mem_filter.mpr ⟨hq, (hFlow_le q.2.2 hq3).1, rfl⟩))
        have hQb_bel : ∀ u ∈ Qb.V0, belowV u r := fun u hu => by
          rcases hQb_V u hu with rfl | ⟨w, hwS, huw⟩
          · exact hbelow_refl u
          · exact hbelow_trans (hQw_bel w hwS u huw) (hbelow_of_edge (hSm w hwS).2)
        have hstep_clean : ∀ (e : BasicStep), e ∈ fanSteps →
            ∀ (Qcur : FinSub KH), Qb.Le Qcur → Qcur.V0 = Qb.V0 →
            IsCollapsibleTo Qcur r →
            (∀ w ∈ cAt e.dst, (w, r) ∈ Qcur.E1) →
            (∀ p ∈ Qcur.E1, p.2 = r → e.dst ≤ p.1.1.1) →
            ∀ C : Finset KH.V, C ⊆ cAt e.src →
            ∃ Qnext : FinSub KH, Qcur.Le Qnext ∧ Qnext.V0 = Qb.V0 ∧
              IsCollapsibleTo Qnext r ∧
              (∀ v ∈ C, (v, r) ∈ Qnext.E1 ∧ (v, eUp e v, r) ∈ Qnext.T2) ∧
              (∀ p ∈ Qnext.E1, p.2 = r → (p.1 ∈ C ∧ p = (p.1, r)) ∨ e.dst ≤ p.1.1.1) := by
          intro e heF Qcur hQb_cur hVcur hcol_cur hdst_in hcur_ge C
          induction C using Finset.induction_on with
          | empty =>
            intro _
            exact ⟨Qcur, FinSub.le_refl Qcur, hVcur, hcol_cur,
              fun _ h => (Finset.notMem_empty _ h).elim,
              fun p hp hpr => Or.inr (hcur_ge p hp hpr)⟩
          | insert v C' hv_not ihC =>
            intro hCsub
            obtain ⟨Q1, hle1, hV1, hcol1, hmem1, htop1⟩ := ihC
              (Finset.Subset.trans (Finset.subset_insert v C') hCsub)
            have hvC : v ∈ cAt e.src := hCsub (Finset.mem_insert_self v C')
            have hdN := hfan_edst e heF
            have hvs := hcAt_spec e.src v hvC
              (le_trans (le_trans e.src_lt_dst.le hdN) (cfSeq_lt l N).le)
            have hvd : v.1.1 ≤ e.dst := (hcAt_fst hvC).le.trans e.src_lt_dst.le
            let w := eUp e v
            have hw_eq : w = vUp v hvd := heUp_eq e v hvd
            have hvw_in : (v, w) ∈ Q1.E1 := hle1.2.1 (hQb_cur.2.1
              (hFlow_Qb.2.1 (Finset.mem_union_right _ ((hw_eq.symm ▸ hmem_baseE e heF v hvC)))))
            have hwr_in : (w, r) ∈ Q1.E1 := hle1.2.1 (hdst_in w (hw_eq.symm ▸ hcAt_step hvC hvd))
            have htriK : (v, w, r) ∈ KH.T :=
              ⟨by have hwd : w.1.1 = e.dst := by rw [hw_eq]
                  change (v.1.1, w.1.1, r.1.1) ∈ ordTSet
                  rw [hvs.1, hwd, hrd]; exact hfan_tri e heF,
                (by show ∃ h : v.1.1 ≤ w.1.1, cosetMapOfLe (fil.mono h) v.1.2 = w.1.2
                    rw [hw_eq]; exact ⟨hvd, rfl⟩),
                ⟨hvs.2.1, eq_of_heq (Sigma.mk.inj (congrArg Subtype.val hvs.2.2)).2⟩⟩
            have hvr_not : (v, r) ∉ Q1.E1 := fun hvr => by
              rcases htop1 (v, r) hvr rfl with ⟨hv', _⟩ | hge
              · exact hv_not hv'
              · exact not_lt_of_ge hge (hvs.1.symm ▸ e.src_lt_dst)
            let Q2 : FinSub KH :=
              { V0 := Q1.V0
                E1 := insert (v, r) Q1.E1
                T2 := insert (v, w, r) Q1.T2
                e_sub := fun hp => (Finset.mem_insert.mp hp).elim
                  (fun h => h ▸ (KH.tri_edges htriK).2.2) Q1.e_sub
                t_sub := fun hq => (Finset.mem_insert.mp hq).elim (fun h => h ▸ htriK) Q1.t_sub
                e_verts := fun hp => (Finset.mem_insert.mp hp).elim
                  (fun h => h ▸ ⟨(Q1.e_verts hvw_in).1, (Q1.e_verts hwr_in).2⟩) Q1.e_verts
                t_edges := fun hq => (Finset.mem_insert.mp hq).elim
                  (fun h => h ▸ ⟨Finset.mem_insert_of_mem hvw_in,
                    Finset.mem_insert_of_mem hwr_in, Finset.mem_insert_self _ _⟩)
                  fun h => ⟨Finset.mem_insert_of_mem (Q1.t_edges h).1,
                    Finset.mem_insert_of_mem (Q1.t_edges h).2.1,
                    Finset.mem_insert_of_mem (Q1.t_edges h).2.2⟩ }
            refine ⟨Q2, FinSub.le_trans hle1 ⟨Finset.Subset.rfl, Finset.subset_insert _ _,
              Finset.subset_insert _ _⟩, hV1,
              IsCollapsibleTo.addTri hcol1 htriK hvw_in hwr_in hvr_not rfl
                (fun _ => Finset.mem_insert) (fun _ => Finset.mem_insert),
              fun u hu => ?_, fun p hp hpr => ?_⟩
            · rcases Finset.mem_insert.mp hu with rfl | hu'
              · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
              · exact ⟨Finset.mem_insert_of_mem (hmem1 u hu').1,
                  Finset.mem_insert_of_mem (hmem1 u hu').2⟩
            · rcases Finset.mem_insert.mp hp with rfl | hp'
              · exact Or.inl ⟨Finset.mem_insert_self v C', rfl⟩
              · rcases htop1 p hp' hpr with ⟨hm, heq⟩ | hge
                · exact Or.inl ⟨Finset.mem_insert_of_mem hm, heq⟩
                · exact Or.inr hge
        have hfan_fold : ∀ (L : List BasicStep) (hL : L ≠ []),
            (∀ e ∈ L, e ∈ fanSteps) →
            List.IsChain (fun a b : BasicStep => a.dst = b.src) L →
            (L.getLast hL).dst = mTop →
            ∃ Qf : FinSub KH, Qb.Le Qf ∧ Qf.V0 = Qb.V0 ∧ IsCollapsibleTo Qf r ∧
              (∀ e ∈ L, ∀ v ∈ cAt e.src,
                (v, r) ∈ Qf.E1 ∧ (v, eUp e v, r) ∈ Qf.T2) ∧
              (∀ p ∈ Qf.E1, p.2 = r → (L.head hL).src ≤ p.1.1.1) := by
          intro L
          induction L with
          | nil => intro h; exact (h rfl).elim
          | cons e tl ihL =>
            intro _ hsub hch hlast
            have heF : e ∈ fanSteps := hsub e (List.mem_cons_self ..)
            cases tl with
            | nil =>
              have hed : e.dst = mTop := hlast
              obtain ⟨Qn, hle, hVn, hcoln, hmemn, htopn⟩ := hstep_clean e heF Qb
                (FinSub.le_refl Qb) rfl hQb_col
                (fun w hw => (hQb_sub w (hcAtN_sub_S (hed ▸ hw))).2)
                (fun p hp hpr => by
                  obtain ⟨w, hwS, rfl⟩ := hQb_topE p hp hpr
                  rw [hed, (hSm w hwS).1])
                (cAt e.src) Finset.Subset.rfl
              refine ⟨Qn, hle, hVn, hcoln, fun s hs => List.mem_singleton.mp hs ▸ hmemn,
                fun p hp hpr => ?_⟩
              rcases htopn p hp hpr with ⟨hm, _⟩ | hge
              · rw [(hcAt_spec e.src p.1 hm
                  (le_trans (le_trans e.src_lt_dst.le (hfan_edst e heF)) (cfSeq_lt l N).le)).1]
                exact le_rfl
              · exact le_trans e.src_lt_dst.le hge
            | cons e2 rest =>
              have hne2 : e2 :: rest ≠ [] := List.cons_ne_nil _ _
              obtain ⟨Qrest, hle_r, hVr, hcolr, hmemr, htopr⟩ := ihL hne2
                (fun s hs => hsub s (List.mem_cons_of_mem e hs)) (List.IsChain.tail hch)
                (by simpa [List.getLast_cons hne2] using hlast)
              have hlink : e.dst = e2.src := hch.rel
              obtain ⟨Qn, hle, hVn, hcoln, hmemn, htopn⟩ := hstep_clean e heF Qrest
                hle_r hVr hcolr
                (fun w hw => (hmemr e2 (List.mem_cons_self ..) w (hlink ▸ hw)).1)
                (fun p hp hpr => hlink.symm ▸ htopr p hp hpr)
                (cAt e.src) Finset.Subset.rfl
              refine ⟨Qn, FinSub.le_trans hle_r hle, hVn, hcoln, fun s hs => ?_,
                fun p hp hpr => ?_⟩
              · rcases List.mem_cons.mp hs with rfl | htl
                · exact hmemn
                · exact fun v hv => ⟨hle.2.1 (hmemr s htl v hv).1, hle.2.2 (hmemr s htl v hv).2⟩
              · rcases htopn p hp hpr with ⟨hm, _⟩ | hge
                · rw [(hcAt_spec e.src p.1 hm
                    (le_trans (le_trans e.src_lt_dst.le (hfan_edst e heF)) (cfSeq_lt l N).le)).1]
                  exact le_rfl
                · exact le_trans e.src_lt_dst.le hge
        obtain ⟨Qf, hQb_Qf, hVQf, hcolQf, hmemQf, _⟩ :=
          hfan_fold fanSteps hfan_ne (fun _ h => h) hfan_ch hfan_last
        have hFlow_Qf : Flow.Le Qf := FinSub.le_trans hFlow_Qb hQb_Qf
        refine ⟨Qf, ⟨fun u hu => ?_, fun p hp => ?_, fun q hq => ?_⟩,
          fun u hu => hQb_bel u (hVQf ▸ hu), hcolQf⟩
        · by_cases hur : u = r
          · exact hur ▸ hQb_Qf.1 hrQb
          · exact hFlow_Qf.1 (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hur⟩))))
        · by_cases hpr : p.2 = r
          · obtain ⟨e, heF, hsrc⟩ := htopE_in_fan p hp hpr
            have h1L : p.1 ∈ lowV := Finset.mem_filter.mpr ⟨(F.e_verts hp).1,
              fun h => (KH.edge_lt (F.e_sub hp)).ne (congrArg KH.ord (h.trans hpr.symm))⟩
            have hp1_in : p.1 ∈ cAt e.src := by
              have := hcAt_mem p.1 h1L e.src hsrc.le
              have heq : vUp p.1 hsrc.le = p.1 := by
                have haux : ∀ (z : KH.V) {a : Om1} (hz : z.1.1 = a), vUp z hz.le = z := by
                  rintro ⟨⟨az, cz⟩, fz⟩ _ rfl; exact hvUp_self (⟨⟨az, cz⟩, fz⟩ : KH.V) le_rfl
                exact haux p.1 hsrc
              exact heq ▸ this
            exact (show p = (p.1, r) from Prod.ext rfl hpr) ▸ (hmemQf e heF p.1 hp1_in).1
          · exact hFlow_Qf.2.1 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hpr⟩))
        · by_cases hqr : q.2.2 = r
          · obtain ⟨e, heF, hsrc, hdst⟩ := htopT_in_fan q hq hqr
            have h1L : q.1 ∈ lowV := Finset.mem_filter.mpr ⟨(F.e_verts (F.t_edges hq).1).1,
              fun h => (KH.edge_lt (F.e_sub (F.t_edges hq).2.2)).ne
                (congrArg KH.ord (h.trans hqr.symm))⟩
            have hq1_in : q.1 ∈ cAt e.src := by
              have := hcAt_mem q.1 h1L e.src hsrc.le
              have heq : vUp q.1 hsrc.le = q.1 := by
                have haux : ∀ (z : KH.V) {a : Om1} (hz : z.1.1 = a), vUp z hz.le = z := by
                  rintro ⟨⟨az, cz⟩, fz⟩ _ rfl; exact hvUp_self (⟨⟨az, cz⟩, fz⟩ : KH.V) le_rfl
                exact haux q.1 hsrc
              exact heq ▸ this
            have hq1d : q.1.1.1 ≤ e.dst := by
              have hqs : q.1.1.1 = e.src := by assumption
              exact hqs.le.trans e.src_lt_dst.le
            have hq2_eq : eUp e q.1 = q.2.1 := by
              rw [heUp_eq e q.1 hq1d]
              obtain ⟨_, h12, hc12⟩ := (F.e_sub (F.t_edges hq).1)
              apply Subtype.ext; apply Sigma.ext hdst.symm
              have : ∀ (b1 b2 : Om1) (hb1 : q.1.1.1 ≤ b1) (hb2 : q.1.1.1 ≤ b2),
                  b1 = b2 → cosetMapOfLe (fil.mono hb1) q.1.1.2 ≍
                    cosetMapOfLe (fil.mono hb2) q.1.1.2 := by
                rintro b1 _ _ _ rfl; exact HEq.rfl
              exact (this _ _ hq1d h12 hdst.symm).trans (heq_of_eq hc12)
            have hq_eq : q = (q.1, eUp e q.1, r) :=
              Prod.ext rfl (Prod.ext hq2_eq.symm hqr)
            exact hq_eq ▸ (hmemQf e heF q.1 hq1_in).2
          · exact hFlow_Qf.2.2 (Finset.mem_filter.mpr ⟨hq, hqr⟩)
  obtain ⟨a0, ha0⟩ := fil.countable_le H hH
  have hfix1 : ∀ (a : Om1), H ≤ fil.sub a →
      ∀ h ∈ H, h • (QuotientGroup.mk 1 : G ⧸ fil.sub a) = QuotientGroup.mk 1 := fun a ha h hh => by
    change (QuotientGroup.mk (h * 1) : G ⧸ fil.sub a) = QuotientGroup.mk 1
    rw [QuotientGroup.eq]; simpa using ha hh
  refine ⟨⟨⟨a0, QuotientGroup.mk 1⟩, hfix1 a0 ha0⟩, fun F => ?_⟩
  have hrep : ∀ u : KH.V, ∃ (b : Om1) (hab : a0 ≤ b), u.1.1 ≤ b ∧
      belowV u ⟨⟨b, QuotientGroup.mk 1⟩, hfix1 b (le_trans ha0 (fil.mono hab))⟩ :=
    fun u => by
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective u.1.2
      obtain ⟨bg, hbg⟩ := fil.cover g
      let b : Om1 := max (max a0 u.1.1) bg
      have h0b : a0 ≤ b := le_trans (le_max_left _ _) (le_max_left _ _)
      have hub : u.1.1 ≤ b := le_trans (le_max_right _ _) (le_max_left _ _)
      have hgb : g ∈ fil.sub b := fil.mono (le_max_right _ _) hbg
      refine ⟨b, h0b, hub, hub, Subtype.ext (Sigma.ext rfl (heq_of_eq ?_))⟩
      change cosetMapOfLe (fil.mono hub) u.1.2 = QuotientGroup.mk 1
      rw [← hg]
      change (QuotientGroup.mk g : G ⧸ fil.sub b) = QuotientGroup.mk 1
      rw [QuotientGroup.eq]; simpa using (fil.sub b).inv_mem hgb
  choose bOf h0b _ hbelOf using hrep
  let dTop : Om1 := finsetMaxOm1 F.V0 a0 bOf
  obtain ⟨ha0_d, hu_d⟩ := finset_le_fold_max F.V0 a0 bOf
  let rTop : KH.V := ⟨⟨dTop, QuotientGroup.mk 1⟩, hfix1 dTop (le_trans ha0 (fil.mono ha0_d))⟩
  have hF_rTop : ∀ u ∈ F.V0, belowV u rTop := fun u hu => by
    refine hbelow_trans (hbelOf u) ⟨hu_d u hu, Subtype.ext (Sigma.ext rfl (heq_of_eq rfl))⟩
  obtain ⟨Q, hFQ, _, hcol⟩ := hmain dTop rTop rfl F hF_rTop
  exact ⟨Q, rTop, hFQ, hcol⟩

private lemma groupSC_isClassifying {G : Type} [Group G] (fil : Aleph1Filtration G) :
    IsClassifyingGCWSpace G (inducedFamily cntClass G) (SCRealiz (groupSC fil)) := by
  refine ⟨fun H hH => ?_, fun H hH => ⟨fun ⟨x, hx⟩ => hH ?_⟩⟩
  · have hcnt : Countable H := mem_cnt.mp hH
    obtain ⟨v0, hloc⟩ := fixedGroupSC_locally_collapsible fil H hcnt
    have : ContractibleSpace (SCRealiz (fixedGroupSC fil H)) :=
      contractible_of_locally_collapsible (fixedGroupSC fil H) v0 hloc
    exact (fixedGroupSCHomeo fil H).symm.contractibleSpace
  · have hex : ∃ v : (groupSC fil).V, x.1 v ≠ 0 := by
      classical
      rcases x.2 with ⟨u, hxu⟩ | ⟨p, hp, t, hxu⟩ | ⟨q, hq, t, hxu⟩
      · exact ⟨u, by simp [hxu, ptFun]⟩
      · have hne : p.1 ≠ p.2 := fun h => ((groupSC fil).edge_lt hp).ne (congrArg Sigma.fst h)
        by_cases h0 : t.1 0 = 0
        · have h1 : t.1 1 = 1 :=
            by linarith [show t.1 0 + t.1 1 = 1 from by simpa [Fin.sum_univ_two] using t.2.2]
          exact ⟨p.2, by simp [hxu, edgeFun, hne.symm, h1]⟩
        · exact ⟨p.1, by simp [hxu, edgeFun, hne, h0]⟩
      · have hte := (groupSC fil).tri_edges hq
        have h12 := (groupSC fil).edge_lt hte.1; have h23 := (groupSC fil).edge_lt hte.2.1
        have n12 : q.1 ≠ q.2.1 := fun h => h12.ne (congrArg Sigma.fst h)
        have n23 : q.2.1 ≠ q.2.2 := fun h => h23.ne (congrArg Sigma.fst h)
        have n13 : q.1 ≠ q.2.2 := fun h => (lt_trans h12 h23).ne (congrArg Sigma.fst h)
        by_cases h0 : t.1 0 = 0
        · by_cases h1 : t.1 1 = 0
          · have h2 : t.1 2 = 1 := by
              linarith [show t.1 0 + t.1 1 + t.1 2 =
                1 from by simpa [Fin.sum_univ_three] using t.2.2]
            exact ⟨q.2.2, by simp [hxu, triFun, n13.symm, n23.symm, h2]⟩
          · exact ⟨q.2.1, by simp [hxu, triFun, n12.symm, n23, h1]⟩
        · exact ⟨q.1, by simp [hxu, triFun, n12, n13, h0]⟩
    have hfix : ∀ v : (groupSC fil).V, x.1 v ≠ 0 → ∀ h ∈ H, h • v.2 = v.2 := by
      have := fixedGroupSCHomeo fil H
      intro v hne h hh
      have heq : x.1 (gscSmulV h v) = x.1 v := by
        have h0 : x.1 (gscSmulV h⁻¹ (gscSmulV h v)) = x.1 (gscSmulV h v) :=
          congrFun (congrArg Subtype.val (hx h hh)) (gscSmulV h v)
        have hid : gscSmulV h⁻¹ (gscSmulV h v) = v := by
          rcases v with ⟨av, cv⟩; dsimp [gscSmulV]; rw [inv_smul_smul]
        exact (hid ▸ h0).symm
      classical
      have hsame : ∀ a b : (groupSC fil).V, x.1 a ≠ 0 → x.1 b ≠ 0 → a.1 = b.1 → a = b := by
        rcases x.2 with ⟨u, hxu⟩ | ⟨p, hp, t, hxu⟩ | ⟨q, hq, t, hxu⟩
        · intro a b ha hb _
          have e1 : a = u := by by_contra hn; simp [hxu, ptFun, hn] at ha
          have e2 : b = u := by by_contra hn; simp [hxu, ptFun, hn] at hb
          exact e1.trans e2.symm
        · have hlt := (groupSC fil).edge_lt hp
          intro a b ha hb ho
          have hm : ∀ z, x.1 z ≠ 0 → z = p.1 ∨ z = p.2 := fun z hz => by
            by_contra hn; simp only [not_or] at hn; simp [hxu, edgeFun, hn.1, hn.2] at hz
          rcases hm a ha with rfl | rfl <;> rcases hm b hb with rfl | rfl <;>
            first | rfl | exact (hlt.ne ho).elim | exact (hlt.ne ho.symm).elim
        · have h12 := (groupSC fil).edge_lt ((groupSC fil).tri_edges hq).1
          have h23 := (groupSC fil).edge_lt ((groupSC fil).tri_edges hq).2.1
          have h13 := lt_trans h12 h23
          intro a b ha hb ho
          have hm : ∀ z, x.1 z ≠ 0 → z = q.1 ∨ z = q.2.1 ∨ z = q.2.2 := fun z hz => by
            by_contra hn; simp only [not_or] at hn; simp [hxu, triFun, hn.1, hn.2.1, hn.2.2] at hz
          rcases hm a ha with rfl | rfl | rfl <;> rcases hm b hb with rfl | rfl | rfl <;>
            first
              | rfl
              | exact (h12.ne ho).elim
              | exact (h12.ne ho.symm).elim
              | exact (h23.ne ho).elim
              | exact (h23.ne ho.symm).elim
              | exact (h13.ne ho).elim
              | exact (h13.ne ho.symm).elim
      exact eq_of_heq (Sigma.mk.inj (hsame (gscSmulV h v) v (heq.symm ▸ hne) hne rfl)).2
    obtain ⟨⟨a, c⟩, hne⟩ := hex
    have hfc := hfix ⟨a, c⟩ hne
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    have : Countable (fil.sub a) := fil.cnt a
    have hmem : ∀ h : H, g⁻¹ * h.1 * g ∈ fil.sub a := fun h => by
      have hw : (QuotientGroup.mk (h.1 * g) : G ⧸ fil.sub a) = QuotientGroup.mk g := hfc h.1 h.2
      rw [QuotientGroup.eq] at hw
      simpa [mul_assoc] using (fil.sub a).inv_mem hw
    have hinj : Function.Injective (fun h : H => (⟨g⁻¹ * h.1 * g, hmem h⟩ : fil.sub a)) :=
      fun h1 h2 heq => Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val heq)))
    exact mem_cnt.mpr hinj.countable

private lemma geomDim_eq_two_of_aleph1 {G : Type} [Group G] (hG : #G = aleph 1) :
    geomDim G (inducedFamily cntClass G) = 2 := by
  let fil := mkAleph1Filtration G hG
  have hle : geomDim G (inducedFamily cntClass G) ≤ 2 :=
    sInf_le ⟨2, SCRealiz (groupSC fil), inferInstance, inferInstance, groupGCW fil,
      rfl, groupGCW_hasDimLE_two fil, groupSC_isClassifying fil⟩
  exact le_antisymm hle (two_le_geomDim_of_aleph1 hG)

end OMAProof

theorem OMA.solution : type_of% @OMA.S_mo_349659.main := by
  refine ⟨OMAProof.cntClass, OMAProof.cntClass_isSubgroupFamily,
    ⟨OMAProof.WitnessGroup, inferInstance, OMAProof.witness_cohomDim_eq_two⟩, ?_⟩
  intro G _ hcd
  rcases OMAProof.cardinal_trichotomy G with hcnt | h1 | h2
  · have : Countable G := hcnt
    rw [OMAProof.cohomDim_eq_zero_of_countable G] at hcd
    exact absurd hcd (by norm_num)
  · exact OMAProof.geomDim_eq_two_of_aleph1 h1
  · exact (OMAProof.cohomDim_ne_two_of_aleph2_le h2 hcd).elim
