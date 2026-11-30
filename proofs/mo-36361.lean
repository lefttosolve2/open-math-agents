import OMAStatements.S_mo_36361

namespace ChainAux

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open OMA.S_mo_36361

universe u v

variable {R M : Type u} [Ring R] [AddCommGroup M] [Module R M]

lemma quotient_self_has_dimension (A : Submodule R M) (n : ℕ) :
    HasProjectiveDimensionLE (chainQuot A A) n := by
  have : HasProjectiveDimensionLT (chainQuot A A) 0 := by
    have htop : A.comap A.subtype = ⊤ := by
      exact eq_top_iff.mpr fun x _ => x.prop
    unfold chainQuot
    rw [htop]
    exact (ModuleCat.isZero_iff_subsingleton.mpr inferInstance).hasProjectiveDimensionLT_zero
  exact hasProjectiveDimensionLT_of_ge _ 0 _ (Nat.zero_le _)

lemma ext_shift {X : ModuleCat.{u} R} {S : ShortComplex (ModuleCat.{u} R)}
    (hS : S.ShortExact) [Injective S.X₂] (n : ℕ) :
    Subsingleton (Ext X S.X₁ (n+1+1)) ↔ Subsingleton (Ext X S.X₃ (n+1)) := by
  constructor
  · intro h
    apply subsingleton_of_forall_eq 0
    intro e
    obtain ⟨a, ha⟩ := Ext.covariant_sequence_exact₃ X hS e rfl (Subsingleton.elim _ _)
    rw [← ha, Ext.eq_zero_of_injective a, Ext.zero_comp]
  · intro h
    apply subsingleton_of_forall_eq 0
    intro e
    obtain ⟨a, ha⟩ := Ext.covariant_sequence_exact₁ X hS e
      (Ext.eq_zero_of_injective _) rfl
    rw [← ha, (Subsingleton.elim a 0), Ext.zero_comp]

lemma lift_iff_ext {X : ModuleCat.{u} R} {S : ShortComplex (ModuleCat.{u} R)}
    (hS : S.ShortExact) [Injective S.X₂] :
    (∀ g : X ⟶ S.X₃, ∃ f : X ⟶ S.X₂, f ≫ S.g = g) ↔
      Subsingleton (Ext X S.X₁ 1) := by
  constructor
  · intro hl
    apply subsingleton_of_forall_eq 0
    intro e
    obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₁ X hS e
      (Ext.eq_zero_of_injective _) (zero_add 1)
    obtain ⟨f, hf⟩ := hl (Ext.homEquiv₀ z)
    rw [← hz, ← Ext.mk₀_homEquiv₀_apply z, ← hf, ← Ext.mk₀_comp_mk₀,
      Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
  · intro h g
    obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₃ X hS (Ext.mk₀ g) (zero_add 1)
      (Subsingleton.elim _ _)
    refine ⟨Ext.homEquiv₀ z, ?_⟩
    apply Ext.homEquiv₀.symm.injective
    change Ext.mk₀ (_ ≫ _) = Ext.mk₀ g
    rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply, hz]

structure StageLift {Y Z : ModuleCat.{u} R} (p : Y ⟶ Z) (g : M →ₗ[R] Z)
    (U : Submodule R M) where
  map : U →ₗ[R] Y
  comm (x : U) : p.hom (map x) = g x

lemma stage_ext {Y Z : ModuleCat.{u} R} {p : Y ⟶ Z} {g : M →ₗ[R] Z} {U : Submodule R M}
    {a b : StageLift p g U} (h : a.map = b.map) : a = b := by
  cases a
  cases b
  cases h
  rfl

def StageLift.restrict {Y Z : ModuleCat.{u} R} {p : Y ⟶ Z} {g : M →ₗ[R] Z}
    {U V : Submodule R M} (h : U ≤ V) (a : StageLift p g V) : StageLift p g U :=
  ⟨a.map.comp (Submodule.inclusion h), fun x => a.comm (Submodule.inclusion h x)⟩

/-- Extend a lift by correcting an injective extension with a lift from the quotient. -/
lemma extend_stage {Y Z : ModuleCat.{u} R} [Injective Y] {p : Y ⟶ Z}
    {g : M →ₗ[R] Z} {U V : Submodule R M} (hUV : U ≤ V)
    (hl : ∀ γ : chainQuot U V ⟶ Z, ∃ φ : chainQuot U V ⟶ Y, φ ≫ p = γ)
    (a : StageLift p g U) : ∃ b : StageLift p g V, b.restrict hUV = a := by
  let i : ModuleCat.of R U ⟶ ModuleCat.of R V := ModuleCat.ofHom (Submodule.inclusion hUV)
  have : Mono i := (ModuleCat.mono_iff_injective i).mpr (Submodule.inclusion_injective hUV)
  obtain ⟨e, he⟩ := Injective.factors (ModuleCat.ofHom a.map) i
  let P := U.comap V.subtype
  let d := g.comp V.subtype - p.hom.comp e.hom
  have hPd : P ≤ LinearMap.ker d := by
    intro x hx
    let y : U := ⟨x.val, hx⟩
    have hey : e.hom x = a.map y :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) y
    change g x.val - p.hom (e.hom x) = 0
    rw [hey, a.comm, sub_self]
  let γ : chainQuot U V ⟶ Z := ModuleCat.ofHom (P.liftQ d hPd)
  obtain ⟨φ, hφ⟩ := hl γ
  refine ⟨⟨e.hom + φ.hom.comp P.mkQ, fun x => ?_⟩, ?_⟩
  · have hφx : p.hom (φ.hom (P.mkQ x)) = d x :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hφ) (P.mkQ x)
    change p.hom (e.hom x + φ.hom (P.mkQ x)) = g x.val
    rw [map_add, hφx]
    change p.hom (e.hom x) + (g x.val - p.hom (e.hom x)) = g x.val
    abel
  · apply stage_ext
    ext x
    have hi : P.mkQ (Submodule.inclusion hUV x) = 0 :=
      (Submodule.Quotient.mk_eq_zero P).mpr x.prop
    have hex : e.hom (Submodule.inclusion hUV x) = a.map x :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) x
    change e.hom (Submodule.inclusion hUV x) + φ.hom (P.mkQ (Submodule.inclusion hUV x)) = a.map x
    rw [hi, map_zero, add_zero, hex]

/-- Compatible lifts on a chain glue to a lift on its union. -/
lemma glue_stage {J : Type*} [LinearOrder J] [Nonempty J]
    (A : J → Submodule R M) (hA : Monotone A)
    {V : Submodule R M} (hV : V = ⨆ j, A j)
    {Y Z : ModuleCat.{u} R} {p : Y ⟶ Z} {g : M →ₗ[R] Z}
    (l : ∀ j, StageLift p g (A j))
    (hc : ∀ i j (hij : i ≤ j), (l j).restrict (hA hij) = l i) :
    ∃ b : StageLift p g V, ∀ i, b.restrict (hV ▸ le_iSup A i) = l i := by
  classical
  have hdir : Directed (· ≤ ·) A := fun i j => ⟨max i j, hA (le_max_left _ _), hA (le_max_right _ _)⟩
  have hstage (x : V) : ∃ j, x.val ∈ A j :=
    (Submodule.mem_iSup_of_directed A hdir).mp (hV ▸ x.prop)
  let F : V → Y := fun x => (l (hstage x).choose).map ⟨x.val, (hstage x).choose_spec⟩
  have hcompat (x : V) (i : J) (hi : x.val ∈ A i) : F x = (l i).map ⟨x.val, hi⟩ := by
    let j := (hstage x).choose
    have hj := (hstage x).choose_spec
    have hstep (i j : J) (hij : i ≤ j) (hi : x.val ∈ A i) :
        (l j).map ⟨x.val, hA hij hi⟩ = (l i).map ⟨x.val, hi⟩ :=
      DFunLike.congr_fun (congrArg StageLift.map (hc i j hij)) ⟨x.val, hi⟩
    exact (hstep j (max i j) (le_max_right _ _) hj).symm.trans
      (hstep i (max i j) (le_max_left _ _) hi)
  let f : V →ₗ[R] Y :=
    { toFun := F
      map_add' := by
        intro x y
        let i := max (hstage x).choose (hstage y).choose
        have hx : x.val ∈ A i := hA (le_max_left _ _) (hstage x).choose_spec
        have hy : y.val ∈ A i := hA (le_max_right _ _) (hstage y).choose_spec
        exact (hcompat (x+y) i ((A i).add_mem hx hy)).trans
          (((l i).map.map_add ⟨x.val, hx⟩ ⟨y.val, hy⟩).trans
            (congrArg₂ (· + ·) (hcompat x i hx).symm (hcompat y i hy).symm))
      map_smul' := by
        intro c x
        let i := (hstage x).choose
        have hx : x.val ∈ A i := (hstage x).choose_spec
        exact (hcompat (c • x) i ((A i).smul_mem c hx)).trans
          (((l i).map.map_smul c ⟨x.val, hx⟩).trans
            (congrArg (c • ·) (hcompat x i hx).symm)) }
  refine ⟨⟨f, fun x => (l (hstage x).choose).comm _⟩, ?_⟩
  intro i
  apply stage_ext
  ext x
  exact hcompat _ i x.prop

def liftSystem {J : Type*} [Preorder J]
    (A : J → Submodule R M) (hA : Monotone A)
    {Y Z : ModuleCat.{u} R} (p : Y ⟶ Z) (g : M →ₗ[R] Z) : Jᵒᵖ ⥤ Type u where
  obj j := StageLift p g (A j.unop)
  map f := ↾fun a => a.restrict (hA (leOfHom f.unop))
  map_id j := by
    ext a
    apply stage_ext
    ext x
    rfl
  map_comp f₁ f₂ := by
    ext a
    apply stage_ext
    ext x
    rfl

set_option maxHeartbeats 1000000 in
lemma lift_through_chain (A : Ordinal.{v} → Submodule R M) (hA : Monotone A)
    (hcont : ∀ j, Order.IsSuccLimit j → A j = ⨆ i : Set.Iio j, A i.val)
    (jmax : Ordinal.{v}) (hmax : A jmax = ⊤)
    {Y Z : ModuleCat.{u} R} [Injective Y] (p : Y ⟶ Z)
    (h₀ : ∀ γ : ModuleCat.of R (A 0) ⟶ Z, ∃ φ : ModuleCat.of R (A 0) ⟶ Y, φ ≫ p = γ)
    (hs : ∀ j (γ : chainQuot (A j) (A (Order.succ j)) ⟶ Z),
      ∃ φ : chainQuot (A j) (A (Order.succ j)) ⟶ Y, φ ≫ p = γ)
    (γ : ModuleCat.of R M ⟶ Z) : ∃ φ : ModuleCat.of R M ⟶ Y, φ ≫ p = γ := by
  classical
  let F := liftSystem A hA p γ.hom
  have hs' (j : Ordinal.{v}) (a : F.obj (op j)) :
      ∃ b : F.obj (op (Order.succ j)), F.map (homOfLE (Order.le_succ j)).op b = a :=
    extend_stage (hA (Order.le_succ j)) (hs j) a
  have hl' (j : Ordinal.{v}) (hj : Order.IsSuccLimit j)
      (family : ((OrderHom.Subtype.val (· ∈ Set.Iio j)).monotone.functor.op ⋙ F).sections) :
      ∃ (b : F.obj (op j)), ∀ (i : Ordinal.{v}) (hi : i < j),
        F.map (homOfLE hi.le).op b = family.val (op ⟨i, hi⟩) := by
    let : Nonempty (Set.Iio j) := ⟨⟨0, hj.bot_lt⟩⟩
    let D : Set.Iio j → Submodule R M := fun i => A i.val
    have hm : Monotone D := fun _ _ h => hA h
    let b (i : Set.Iio j) : StageLift p γ.hom (D i) := family.val (op i)
    have hb (i k : Set.Iio j) (hik : i ≤ k) : (b k).restrict (hm hik) = b i :=
      family.property (homOfLE hik).op
    obtain ⟨z, hz⟩ := glue_stage D hm (hcont j hj) b hb
    exact ⟨z, fun i hi => hz ⟨i, hi⟩⟩
  let d := Functor.WellOrderInductionData.ofExists (F := F) (fun j _ a => hs' j a) hl'
  obtain ⟨φ₀, hφ₀⟩ := h₀ (ModuleCat.ofHom (γ.hom.comp (A 0).subtype))
  let z₀ : F.obj (op ⊥) :=
    ⟨φ₀.hom, fun x => DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hφ₀) x⟩
  let z := (d.sectionsMk z₀).val (op jmax)
  let toA : M →ₗ[R] A jmax := ((LinearEquiv.ofTop _ hmax).symm : M ≃ₗ[R] A jmax).toLinearMap
  refine ⟨ModuleCat.ofHom (z.map.comp toA), ?_⟩
  ext x
  exact z.comm (toA x)

set_option maxHeartbeats 1000000 in
lemma ext_chain (A : Ordinal.{v} → Submodule R M) (hA : Monotone A)
    (hcont : ∀ j, Order.IsSuccLimit j → A j = ⨆ i : Set.Iio j, A i.val)
    (jmax : Ordinal.{v}) (hmax : A jmax = ⊤)
    (n : ℕ) (Y : ModuleCat.{u} R)
    (h₀ : Subsingleton (Ext (ModuleCat.of R (A 0)) Y (n+1)))
    (hs : ∀ j, Subsingleton (Ext (chainQuot (A j) (A (Order.succ j))) Y (n+1))) :
    Subsingleton (Ext (ModuleCat.of R M) Y (n+1)) := by
  induction n generalizing Y with
  | zero =>
    let ⟨p⟩ := EnoughInjectives.presentation Y
    let S := ShortComplex.mk p.f (cokernel.π p.f) (cokernel.condition p.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel p.f }
    exact (lift_iff_ext hS).mp
      (lift_through_chain A hA hcont jmax hmax S.g
        ((lift_iff_ext hS).mpr h₀) (fun j => (lift_iff_ext hS).mpr (hs j)))
  | succ n ih =>
    let ⟨p⟩ := EnoughInjectives.presentation Y
    let S := ShortComplex.mk p.f (cokernel.π p.f) (cokernel.condition p.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel p.f }
    exact (ext_shift hS n).mpr
      (ih S.X₃ ((ext_shift hS n).mp h₀) (fun j => (ext_shift hS n).mp (hs j)))

end ChainAux

open CategoryTheory CategoryTheory.Abelian OMA.S_mo_36361 ChainAux in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_36361.main := by
  classical
  intro R L _ _ _ n len hlen A hmono hlim hsup hzero hsucc
  let B : Ordinal → Submodule R L := fun a => if a < len then A a else ⊤
  have hB (a) (ha : a < len) : B a = A a := if_pos ha
  have hBt (a) (ha : len ≤ a) : B a = ⊤ := if_neg ha.not_gt
  have hmon : Monotone B := by
    intro a b hab
    by_cases hb : b < len
    · rw [hB b hb, hB a (hab.trans_lt hb)]
      exact hmono hab hb
    · simp [hBt b (le_of_not_gt hb)]
  have hcont (b) (hb : Order.IsSuccLimit b) : B b = ⨆ a : Set.Iio b, B a.val := by
    by_cases h : b < len
    · rw [hB b h, hlim b h hb]
      congr 1
      funext a
      exact (hB a.val (a.prop.trans h)).symm
    · rw [hBt b (le_of_not_gt h)]
      rcases (le_of_not_gt h).eq_or_lt with rfl | hlt
      · rw [← hsup]
        congr 1
        funext a
        exact (hB a.val a.prop).symm
      · exact (top_unique (hBt len le_rfl ▸ le_iSup (fun a : Set.Iio b => B a.val) ⟨len, hlt⟩)).symm
  have hstep (a) : HasProjectiveDimensionLE (chainQuot (B a) (B (Order.succ a))) n := by
    by_cases ha : a < len
    · by_cases hsa : Order.succ a < len
      · rw [hB a ha, hB (Order.succ a) hsa]
        exact hsucc a hsa
      · have heq : Order.succ a = len := (Order.succ_le_of_lt ha).antisymm (le_of_not_gt hsa)
        have ha_top : A a = ⊤ := by
          rw [← hsup]
          refine le_antisymm (le_iSup (fun b : Set.Iio len => A b.val) ⟨a, ha⟩) (iSup_le fun b => ?_)
          exact hmono ((Order.lt_succ_iff_of_not_isMax (not_isMax_iff.mpr ⟨len, ha⟩)).mp
            (heq.symm ▸ b.prop)) ha
        rw [hB a ha, ha_top, hBt (Order.succ a) (le_of_not_gt hsa)]
        exact quotient_self_has_dimension _ _
    · rw [hBt a (le_of_not_gt ha), hBt (Order.succ a) ((le_of_not_gt ha).trans (Order.le_succ a))]
      exact quotient_self_has_dimension _ _
  have hzero' : HasProjectiveDimensionLE (ModuleCat.of R (B 0)) n := by
    rw [hB 0 hlen]
    exact hzero
  apply hasProjectiveDimensionLT_of_enoughInjectives
  intro Y
  exact ext_chain B hmon hcont len (hBt len le_rfl) n Y
    (HasProjectiveDimensionLT.subsingleton _ (n+1) _ le_rfl Y)
    (fun a => by
      have := hstep a
      exact HasProjectiveDimensionLT.subsingleton _ (n+1) _ le_rfl Y)
