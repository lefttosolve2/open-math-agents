import OMAStatements.S_mo_474425
import Mathlib

-- Problem: mo-474425
-- Upstream: https://mathoverflow.net/questions/474425
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped unitInterval
open WeakDual


namespace OMA.Aux_mo_474425

open OMA.S_mo_474425
open WeakDual CharacterSpace Topology Set
open scoped unitInterval

noncomputable section

def characterMap {A Y : Type*} [CStarAlgebra A] [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] (φ : A →⋆ₐ[ℂ] C(Y, ℂ)) : C(Y, characterSpace ℂ A) :=
  (compContinuousMap φ).comp (homeoEval Y ℂ : C(Y, _))

theorem characterMap_apply {A Y : Type*} [CStarAlgebra A] [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] (φ : A →⋆ₐ[ℂ] C(Y, ℂ)) (y : Y) (b : A) :
    characterMap φ y b = φ b y := rfl

def pullCharacters {A Y : Type*} [CStarAlgebra A] [TopologicalSpace Y]
    (f : C(Y, characterSpace ℂ A)) : A →⋆ₐ[ℂ] C(Y, ℂ) where
  __ := ((f.compStarAlgHom' ℂ ℂ).toAlgHom).comp (gelfandTransform ℂ A)
  map_star' b := ContinuousMap.ext fun y => map_star (f y) b

theorem pullCharacters_apply {A Y : Type*} [CStarAlgebra A] [TopologicalSpace Y]
    (f : C(Y, characterSpace ℂ A)) (b : A) (y : Y) :
    pullCharacters f b y = f y b := rfl

def fgHomeo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : FundamentalGroup X x ≃* FundamentalGroup Y (e x) := by
  let f : C(X, Y) := e
  let g : C(Y, X) := e.symm
  have h : g (f x) = x := e.symm_apply_apply x
  let F := FundamentalGroup.map f x
  let G := FundamentalGroup.mapOfEq g h
  have left : Function.LeftInverse G F := by
    intro p
    change FundamentalGroup.mapOfEq g h (FundamentalGroup.map f x p) = p
    rw [FundamentalGroup.mapOfEq_apply]
    change (((p.toPath.map f).map g).cast h.symm h.symm) = p.toPath
    have H := (Path.Homotopic.Quotient.map_comp (p := p.toPath) (f := f) (g := g)).symm
    rw [H]
    rcases p.toPath with ⟨p⟩
    change Path.Homotopic.Quotient.mk ((p.map (g.comp f).continuous).cast h.symm h.symm) =
      Path.Homotopic.Quotient.mk p
    congr 1
    ext t
    exact e.symm_apply_apply (p t)
  have right : Function.RightInverse G F := by
    intro p
    change FundamentalGroup.map f x (FundamentalGroup.mapOfEq g h p) = p
    rw [FundamentalGroup.mapOfEq_apply]
    change ((p.toPath.map g).cast h.symm h.symm).map f = p.toPath
    rw [Path.Homotopic.Quotient.map_cast, ← Path.Homotopic.Quotient.map_comp]
    rcases p.toPath with ⟨p⟩
    change Path.Homotopic.Quotient.mk ((p.map (f.comp g).continuous).cast _ _) =
      Path.Homotopic.Quotient.mk p
    congr 1
    ext t
    exact e.apply_symm_apply (p t)
  exact MulEquiv.ofBijective F ⟨left.injective, right.surjective⟩

theorem closedIdeal_closed (A : Type*) [CStarAlgebra A] :
    IsClosed (closedCommutatorIdeal A : Set A) := by
  have he : (closedCommutatorIdeal A : Set A) =
      ⋂ (J : TwoSidedIdeal A) (_ : IsClosed (J : Set A) ∧ ∀ x y : A, x * y - y * x ∈ J),
        (J : Set A) := by
    ext x
    simp [closedCommutatorIdeal, TwoSidedIdeal.mem_sInf]
  rw [he]
  exact isClosed_iInter fun J => isClosed_iInter fun h => h.1

theorem commutator_mem {A : Type*} [CStarAlgebra A] (x y : A) :
    x * y - y * x ∈ closedCommutatorIdeal A :=
  (TwoSidedIdeal.mem_sInf A).mpr fun _J h => h.2 x y

theorem ab_surj (A : Type*) [CStarAlgebra A] : Function.Surjective (abelianizationMap A) :=
  Ideal.Quotient.mkₐ_surjective ℂ _

theorem ab_comm (A : Type*) [CStarAlgebra A] (x y : Abelianization A) : x * y = y * x := by
  obtain ⟨x, rfl⟩ := ab_surj A x
  obtain ⟨y, rfl⟩ := ab_surj A y
  rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (commutator_mem x y)

theorem character_vanishes {A : Type*} [CStarAlgebra A] (a : characterSpace ℂ A)
    (x : A) (hx : x ∈ (closedCommutatorIdeal A).asIdeal) : a x = 0 := by
  let J := TwoSidedIdeal.ker (CharacterSpace.toAlgHom a).toRingHom
  have he : (J : Set A) = {z | a z = 0} := by
    ext z
    exact TwoSidedIdeal.mem_ker (CharacterSpace.toAlgHom a).toRingHom
  have hj : IsClosed (J : Set A) ∧ ∀ x y : A, x * y - y * x ∈ J := by
    rw [he]
    exact ⟨isClosed_eq (map_continuous a) continuous_const, fun x y => by
      apply (TwoSidedIdeal.mem_ker (CharacterSpace.toAlgHom a).toRingHom).mpr
      change a (x * y - y * x) = 0
      rw [map_sub, map_mul, map_mul, mul_comm (a x) (a y), sub_self]⟩
  exact (TwoSidedIdeal.mem_ker (CharacterSpace.toAlgHom a).toRingHom).mp ((TwoSidedIdeal.mem_sInf A).mp hx J hj)

def quotientCharacter {A : Type*} [CStarAlgebra A] (a : characterSpace ℂ A) :
    AbelianizationCharacter A :=
  ⟨Ideal.Quotient.liftₐ _ (CharacterSpace.toAlgHom a) (character_vanishes a)⟩

def quotientPullback {A : Type*} [CStarAlgebra A] (a : AbelianizationCharacter A) :
    characterSpace ℂ A :=
  equivAlgHom.symm (a.toAlgHom.comp (abelianizationMap A))

theorem quotient_pullback_apply {A : Type*} [CStarAlgebra A] (a : AbelianizationCharacter A)
    (x : A) : quotientPullback a x = a.toAlgHom (abelianizationMap A x) := rfl

def quotientHomeo (A : Type*) [CStarAlgebra A] :
    AbelianizationCharacter A ≃ₜ characterSpace ℂ A where
  toFun := quotientPullback
  invFun := quotientCharacter
  left_inv a := by
    have hinj : Function.Injective (AbelianizationCharacter.toAlgHom (A := A)) := by
      intro b c h
      cases b
      cases c
      congr
    apply hinj
    apply AlgHom.ext
    intro x
    obtain ⟨y, rfl⟩ := ab_surj A x
    rfl
  right_inv a := CharacterSpace.ext fun x => rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_of_continuous_eval fun x => ?_) _
    change Continuous fun a : AbelianizationCharacter A => a.toAlgHom (abelianizationMap A x)
    exact (continuous_apply _).comp continuous_induced_dom
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro x
    obtain ⟨y, rfl⟩ := ab_surj A x
    change Continuous fun a : characterSpace ℂ A => a y
    exact (gelfandTransform ℂ A y).continuous

theorem quotient_noChar (A : Type*) [CStarAlgebra A] (h : Subsingleton (Abelianization A)) :
    IsEmpty (characterSpace ℂ A) := by
  refine ⟨fun a => zero_ne_one (α := ℂ) ?_⟩
  let f := (quotientCharacter a).toAlgHom
  simpa only [map_zero, map_one] using congrArg f (h.elim 0 1)

def surjCharHomeo {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] (q : A →⋆ₐ[ℂ] B)
    (hs : Function.Surjective q)
    (hk : RingHom.ker q.toAlgHom.toRingHom = (closedCommutatorIdeal A).asIdeal) :
    characterSpace ℂ B ≃ₜ characterSpace ℂ A := by
  let f : C(characterSpace ℂ B, characterSpace ℂ A) := compContinuousMap q
  have hb : Function.Bijective f := by
    constructor
    · intro a b h
      apply CharacterSpace.ext
      intro y
      obtain ⟨x, rfl⟩ := hs y
      exact congrArg (fun c : characterSpace ℂ A => c x) h
    · intro a
      let g : B →ₐ[ℂ] ℂ :=
        (Ideal.Quotient.liftₐ _ (CharacterSpace.toAlgHom a) (fun x hx => character_vanishes a x (hk ▸ hx))).comp
          (Ideal.quotientKerAlgEquivOfSurjective (f := q.toAlgHom) hs).symm.toAlgHom
      refine ⟨equivAlgHom.symm g, CharacterSpace.ext fun x => ?_⟩
      change g (q x) = a x
      change (Ideal.Quotient.liftₐ _ (CharacterSpace.toAlgHom a)
          (fun y hy => character_vanishes a y (hk ▸ hy)))
        ((Ideal.quotientKerAlgEquivOfSurjective (f := q.toAlgHom) hs).symm (q.toAlgHom x)) = a x
      rw [Ideal.quotientKerAlgEquivOfSurjective_symm_apply]
      rfl
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) f.continuous

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def intervalCircleEquiv : AddCircle (1 : ℝ) ≃ₜ Circle :=
  AddCircle.homeomorphCircle one_ne_zero

def circleParam : C(I, Circle) :=
  ⟨fun t => intervalCircleEquiv (t.val : AddCircle (1 : ℝ)),
    intervalCircleEquiv.continuous.comp ((AddCircle.continuous_mk' _).comp continuous_subtype_val)⟩

theorem circleParam_zero : circleParam 0 = 1 := by
  change intervalCircleEquiv ((0 : ℝ) : AddCircle (1 : ℝ)) = 1
  rw [intervalCircleEquiv, AddCircle.homeomorphCircle_apply]
  simp

theorem circleParam_one : circleParam 1 = 1 := by
  change intervalCircleEquiv ((1 : ℝ) : AddCircle (1 : ℝ)) = 1
  rw [AddCircle.coe_period]
  exact circleParam_zero

theorem circleParam_surj : Function.Surjective circleParam := by
  intro z
  have hz : intervalCircleEquiv.symm z ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Icc 0 (0 + 1) := by
    rw [AddCircle.coe_image_Icc_eq]
    exact mem_univ _
  obtain ⟨r, hr, he⟩ := hz
  exact ⟨⟨r, by simpa only [zero_add] using hr⟩, (congrArg intervalCircleEquiv he).trans
    (intervalCircleEquiv.apply_symm_apply z)⟩

theorem circleParam_factors {X : Type*} (f : I → X) (hf : f 0 = f 1) :
    Function.FactorsThrough f circleParam := by
  classical
  let norm : I → I := fun t => if t = 1 then 0 else t
  have hz (t : I) : f (norm t) = f t := by
    by_cases h : t = 1
    · subst t
      simpa [norm] using hf
    · simp [norm, h]
  have hq (t : I) : circleParam (norm t) = circleParam t := by
    by_cases h : t = 1
    · simp [norm, h, circleParam_zero, circleParam_one]
    · simp [norm, h]
  have hi (t : I) : (norm t).val ∈ Ico (0 : ℝ) (0 + 1) := by
    by_cases h : t = 1
    · simp [norm, h]
    · have hlt : t.val < 1 := lt_of_le_of_ne t.property.2 fun he => h (Subtype.ext he)
      simpa only [norm, if_neg h, zero_add, mem_Ico] using And.intro t.property.1 hlt
  intro t s h
  have he : norm t = norm s := by
    apply Subtype.ext
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (hi t) (hi s)).mp
    apply intervalCircleEquiv.injective
    exact (hq t).trans (h.trans (hq s).symm)
  exact (hz t).symm.trans ((congrArg f he).trans (hz s))

def cylinderParam : C(I × I, I × Circle) :=
  ⟨fun p => (p.1, circleParam p.2), continuous_fst.prodMk
    (circleParam.continuous.comp continuous_snd)⟩

theorem cylinderParam_surj : Function.Surjective cylinderParam := by
  rintro ⟨t, z⟩
  obtain ⟨s, rfl⟩ := circleParam_surj z
  exact ⟨(t, s), rfl⟩

def descendLoop {X : Type*} [TopologicalSpace X] {x : X} (p : Path x x) : C(Circle, X) :=
  (IsQuotientMap.of_surjective_continuous circleParam_surj circleParam.continuous).lift
    p.toContinuousMap (circleParam_factors p (p.source.trans p.target.symm))

theorem descendLoop_apply {X : Type*} [TopologicalSpace X] {x : X} (p : Path x x) (t : I) :
    descendLoop p (circleParam t) = p t :=
  show (descendLoop p).comp circleParam t = p t by
    unfold descendLoop
    rw [IsQuotientMap.lift_comp]
    rfl

theorem homotopy_factors {X : Type*} [TopologicalSpace X] {x : X} {p q : Path x x}
    (H : p.Homotopy q) : Function.FactorsThrough H.toHomotopy.toContinuousMap cylinderParam := by
  rintro ⟨t, u⟩ ⟨s, v⟩ he
  have ht : t = s := congrArg Prod.fst he
  subst s
  exact circleParam_factors (fun w => H (t, w)) (by simp) (congrArg Prod.snd he)

theorem cylinderParam_quotient : IsQuotientMap cylinderParam :=
  IsQuotientMap.of_surjective_continuous cylinderParam_surj cylinderParam.continuous

def descendHomotopy {X : Type*} [TopologicalSpace X] {x : X} {p q : Path x x}
    (H : p.Homotopy q) : C(I × Circle, X) :=
  cylinderParam_quotient.lift H.toHomotopy.toContinuousMap (homotopy_factors H)

theorem descendHomotopy_apply {X : Type*} [TopologicalSpace X] {x : X} {p q : Path x x}
    (H : p.Homotopy q) (t s : I) : descendHomotopy H (t, circleParam s) = H (t, s) :=
  ContinuousMap.congr_fun
    (cylinderParam_quotient.lift_comp H.toHomotopy.toContinuousMap (homotopy_factors H)) (t, s)

def toLoop {A : Type*} [CStarAlgebra A] {a : characterSpace ℂ A}
    (φ : BasedHom a (1 : Circle)) : Path a a where
  toContinuousMap := (characterMap φ.val).comp circleParam
  source' := by
    change characterMap φ.val (circleParam 0) = a
    rw [circleParam_zero]
    exact CharacterSpace.ext (φ.prop)
  target' := by
    change characterMap φ.val (circleParam 1) = a
    rw [circleParam_one]
    exact CharacterSpace.ext (φ.prop)

def fromLoop {A : Type*} [CStarAlgebra A] {a : characterSpace ℂ A}
    (p : Path a a) : BasedHom a (1 : Circle) :=
  ⟨pullCharacters (descendLoop p), fun b => by
    rw [pullCharacters_apply, ← circleParam_zero, descendLoop_apply, p.source]⟩

theorem toLoop_fromLoop {A : Type*} [CStarAlgebra A] {a : characterSpace ℂ A} (p : Path a a) :
    toLoop (fromLoop p) = p := by
  apply Path.ext
  funext t
  apply CharacterSpace.ext
  intro b
  change descendLoop p (circleParam t) b = p t b
  rw [descendLoop_apply]

theorem loop_homotopic_iff {A : Type*} [CStarAlgebra A] {a : characterSpace ℂ A}
    (φ ψ : BasedHom a (1 : Circle)) :
    (toLoop φ).Homotopic (toLoop ψ) ↔ BasedHomotopic φ ψ := by
  constructor
  · rintro ⟨H⟩
    refine ⟨pullCharacters (descendHomotopy H), ?_, ?_, ?_⟩
    · intro b z
      obtain ⟨s, rfl⟩ := circleParam_surj z
      rw [pullCharacters_apply, descendHomotopy_apply]
      exact congrArg (fun c : characterSpace ℂ A => c b) (H.toHomotopy.map_zero_left s)
    · intro b z
      obtain ⟨s, rfl⟩ := circleParam_surj z
      rw [pullCharacters_apply, descendHomotopy_apply]
      exact congrArg (fun c : characterSpace ℂ A => c b) (H.toHomotopy.map_one_left s)
    · intro b t
      rw [pullCharacters_apply, ← circleParam_zero, descendHomotopy_apply, H.source]
  · rintro ⟨H, h₀, h₁, hb⟩
    refine ⟨{ toContinuousMap := (characterMap H).comp cylinderParam
              map_zero_left := fun s => CharacterSpace.ext fun b => h₀ b (circleParam s)
              map_one_left := fun s => CharacterSpace.ext fun b => h₁ b (circleParam s)
              prop' := ?_ }⟩
    intro t s hs
    rcases hs with hs | hs
    · subst s
      apply CharacterSpace.ext
      intro b
      change H b (t, circleParam 0) = φ.val b (circleParam 0)
      rw [circleParam_zero, hb, φ.prop]
    · have hs' : s = 1 := hs
      subst s
      apply CharacterSpace.ext
      intro b
      change H b (t, circleParam 1) = φ.val b (circleParam 1)
      rw [circleParam_one, hb, φ.prop]

theorem circle_formula {A : Type*} [CStarAlgebra A] (a : characterSpace ℂ A) :
    ∃ encode : BasedHom a (1 : Circle) → AlgebraFundamentalGroup a,
      Function.Surjective encode ∧
        ∀ φ ψ, encode φ = encode ψ ↔ BasedHomotopic φ ψ := by
  refine ⟨fun φ => Path.Homotopic.Quotient.mk (toLoop φ), ?_, ?_⟩
  · change ∀ p : Path.Homotopic.Quotient a a, _
    rintro ⟨p⟩
    exact ⟨fromLoop p, congrArg Path.Homotopic.Quotient.mk (toLoop_fromLoop p)⟩
  · intro φ ψ
    exact ⟨fun h => (loop_homotopic_iff φ ψ).mp (Quotient.exact h),
      fun h => Quotient.sound ((loop_homotopic_iff φ ψ).mpr h)⟩

theorem example_subsingleton : Subsingleton (FundamentalGroup ExampleSpace examplePoint) := by
  let : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  let : SimplyConnectedSpace I := SimplyConnectedSpace.ofContractible I
  have hall : ∀ p : Path.Homotopic.Quotient examplePoint examplePoint,
      p = Path.Homotopic.Quotient.refl examplePoint := by
    rintro ⟨p⟩
    let r : C(ExampleSpace, I) :=
      ⟨Sum.elim id fun _ => 0, continuous_sum_dom.mpr ⟨continuous_id, continuous_const⟩⟩
    let e : C(I, ExampleSpace) := ⟨Sum.inl, continuous_inl⟩
    have hr : range p ⊆ range (Sum.inl : I → ExampleSpace) :=
      (isPreconnected_range p.continuous).subset_isClopen isClopen_range_inl
        ⟨examplePoint, ⟨0, p.source⟩, ⟨0, rfl⟩⟩
    have he (t : I) : e (r (p t)) = p t := by
      obtain ⟨u, hu⟩ := hr (mem_range_self t)
      rw [← hu]
      rfl
    let pI : Path (0 : I) 0 := p.map r.continuous
    have hloop : pI.Homotopic (Path.refl (0 : I)) :=
      (simply_connected_iff_loops_nullhomotopic.mp inferInstance).2 0 pI
    let pE : Path examplePoint examplePoint := pI.map e.continuous
    let qE : Path examplePoint examplePoint := (Path.refl (0 : I)).map e.continuous
    have hm : pE.Homotopic qE := hloop.map e
    have hp : pE = p := Path.ext (funext he)
    have hconst : qE = Path.refl examplePoint := Path.ext (funext fun _ => rfl)
    rw [hp, hconst] at hm
    exact Quotient.sound hm
  exact ⟨fun p q => (hall p).trans (hall q).symm⟩

theorem circle_nontrivial : Nontrivial (FundamentalGroup Circle 1) := by
  let E := Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv
    (x := (1 : Circle)) ⟨0, Circle.exp_zero⟩
  let v : AddSubgroup.zmultiples (2 * Real.pi) :=
    ⟨2 * Real.pi, AddSubgroup.mem_zmultiples_iff.mpr ⟨1, one_zsmul _⟩⟩
  let w : (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)))ᵐᵒᵖ :=
    MulOpposite.op (Multiplicative.ofAdd v)
  refine ⟨⟨1, E.symm w, fun he => ?_⟩⟩
  have h : (0 : ℝ) = 2 * Real.pi := by
    have h' : (1 : (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)))ᵐᵒᵖ) = w := by
      rw [← E.map_one, he, E.apply_symm_apply]
    exact congrArg (fun z => (Multiplicative.toAdd z.unop).val) h'
  exact (ne_of_lt (by positivity : 0 < 2 * Real.pi)) h

theorem circle_no_contraction (F : C(I × Circle, Circle))
    (h₀ : ∀ z, F (0, z) = z) (h₁ : ∀ z, F (1, z) = 1) : False := by
  let := circle_nontrivial
  have hclass : ∀ p : Path.Homotopic.Quotient (1 : Circle) 1, p = .refl 1 := by
    rintro ⟨p⟩
    let H : C(I × I, Circle) :=
      ⟨fun u => (F (u.1, 1))⁻¹ * F (u.1, p u.2), by fun_prop⟩
    have hh : p.Homotopy (Path.refl 1) :=
      { toContinuousMap := H
        map_zero_left := fun s => show (F (0, 1))⁻¹ * F (0, p s) = p s by simp [h₀]
        map_one_left := fun s => show (F (1, 1))⁻¹ * F (1, p s) = 1 by simp [h₁]
        prop' := by
          intro t s hs
          have hp : p s = 1 := by
            rcases hs with hs | hs
            · exact (congrArg p (show s = 0 from hs)).trans p.source
            · exact (congrArg p (show s = 1 from hs)).trans p.target
          change (F (t, 1))⁻¹ * F (t, p s) = p s
          simp [hp] }
    exact Quotient.sound ⟨hh⟩
  obtain ⟨p, q, hpq⟩ := exists_pair_ne (FundamentalGroup Circle (1 : Circle))
  exact hpq ((hclass p).trans (hclass q).symm)

theorem example_homs :
    ∃ φ ψ : BasedHom (homeoEval Circle ℂ 1) examplePoint, ¬ BasedHomotopic φ ψ := by
  let f : C(ExampleSpace, Circle) :=
    ⟨Sum.elim (fun _ => 1) id, continuous_sum_dom.mpr ⟨continuous_const, continuous_id⟩⟩
  let g : C(ExampleSpace, Circle) := ContinuousMap.const _ 1
  refine ⟨⟨f.compStarAlgHom' ℂ ℂ, fun _ => rfl⟩, ⟨g.compStarAlgHom' ℂ ℂ, fun _ => rfl⟩, ?_⟩
  rintro ⟨H, h₀, h₁, _⟩
  let e : Circle ≃ₜ characterSpace ℂ C(Circle, ℂ) := homeoEval Circle ℂ
  let j : C(I × Circle, I × ExampleSpace) :=
    ⟨fun p => (p.1, Sum.inr p.2), continuous_fst.prodMk (continuous_inr.comp continuous_snd)⟩
  let F : C(I × Circle, Circle) := (e.symm : C(_, _)).comp ((characterMap H).comp j)
  apply circle_no_contraction F
  · intro z
    apply e.injective
    change e (e.symm (characterMap H (0, Sum.inr z))) = e z
    rw [e.apply_symm_apply]
    exact CharacterSpace.ext fun b => h₀ b (Sum.inr z)
  · intro z
    apply e.injective
    change e (e.symm (characterMap H (1, Sum.inr z))) = e 1
    rw [e.apply_symm_apply]
    exact CharacterSpace.ext fun b => h₁ b (Sum.inr z)

end

end OMA.Aux_mo_474425

open OMA.S_mo_474425 OMA.Aux_mo_474425 WeakDual in
theorem OMA.solution : type_of% @OMA.S_mo_474425.main := by
  refine ⟨?_, ?_, ⟨?_, example_homs⟩, ?_, ?_⟩
  · intro X _ _ _ x
    exact ⟨fgHomeo (CharacterSpace.homeoEval X ℂ) x⟩
  · intro A _ a
    exact circle_formula a
  · let e := fgHomeo (CharacterSpace.homeoEval ExampleSpace ℂ) examplePoint
    exact ⟨fun p q => e.symm.injective (example_subsingleton.elim _ _)⟩
  · intro A _
    refine ⟨closedIdeal_closed A, ab_comm A, ⟨quotientHomeo A, ?_, ?_⟩, quotient_noChar A⟩
    · exact quotient_pullback_apply
    · intro a
      let e := quotientHomeo A
      refine ⟨e.symm a, e.apply_symm_apply a, ?_⟩
      have E := fgHomeo e (e.symm a)
      rw [e.apply_symm_apply] at E
      exact ⟨E⟩
  · intro A B _ _ q hs hk
    let e := surjCharHomeo q hs hk
    exact ⟨e, fun _ _ => rfl, fun b => ⟨fgHomeo e b, fun _ => rfl⟩⟩
