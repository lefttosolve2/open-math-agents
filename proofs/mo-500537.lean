import OMAStatements.S_mo_500537

open Function Set Topology

namespace OMA.S_mo_500537

variable {G : Type*} [Group G] (H : Subgroup G)

variable {H}
variable {X Y Z : Type*} [MulAction H X] [MulAction H Y] [MulAction H Z]

theorem mk_eq {p q : G × X} :
    mk (H := H) p = mk q ↔ ∃ h : H, q.1 = p.1 * (h : G) ∧ p.2 = h • q.2 :=
  ⟨Quotient.exact, fun h => @Quotient.sound _ (orbitSetoid H X) p q h⟩

theorem mk_surjective : Surjective (mk (H := H) (X := X)) :=
  @Quotient.mk'_surjective _ (orbitSetoid H X)

@[simp] theorem leftMultiply_mk (g : G) (p : G × X) :
    leftMultiply g (mk (H := H) p) = mk (g * p.1, p.2) := rfl

abbrev leftAction : MulAction G (Induced H X) where
  smul := leftMultiply
  one_smul x := by
    obtain ⟨p, rfl⟩ := mk_surjective x
    change leftMultiply 1 (mk p) = mk p
    simp
  mul_smul g h x := by
    obtain ⟨p, rfl⟩ := mk_surjective x
    change leftMultiply (g * h) (mk p) = leftMultiply g (leftMultiply h (mk p))
    simp [mul_assoc]

@[simp] theorem lift_mk (f : X → Y) (hf : ∀ (h : H) x, f (h • x) = h • f x)
    (p : G × X) : lift f hf (mk p) = mk (p.1, f p.2) := rfl

section Topology

variable [TopologicalSpace G] [IsTopologicalGroup G]
variable [TopologicalSpace X] [TopologicalSpace Y]

omit [IsTopologicalGroup G] in
theorem quotient_mk : IsQuotientMap (mk (H := H) (X := X)) :=
  @isQuotientMap_quotient_mk' _ _ (orbitSetoid H X)

theorem openQuotient_mk [ContinuousSMul H X] : IsOpenQuotientMap (mk (H := H) (X := X)) := by
  apply IsOpenQuotientMap.of_isOpenMap_isQuotientMap _ quotient_mk
  intro U hU
  let shift (h : H) (p : G × X) : G × X := (p.1 * (h : G), h⁻¹ • p.2)
  have heq : mk (H := H) ⁻¹' (mk '' U) = ⋃ h : H, shift h ⁻¹' U := by
    ext p
    constructor
    · rintro ⟨q, hq, he⟩
      obtain ⟨h, hg, hx⟩ := mk_eq.mp he.symm
      have hshift : q = shift h p := by
        apply Prod.ext hg
        change q.2 = h⁻¹ • p.2
        rw [hx, smul_smul, inv_mul_cancel, one_smul]
      exact mem_iUnion.mpr ⟨h, by change shift h p ∈ U; exact hshift ▸ hq⟩
    · intro hp
      obtain ⟨h, hh⟩ := mem_iUnion.mp hp
      refine ⟨shift h p, hh, (mk_eq.mpr ⟨h, rfl, ?_⟩).symm⟩
      change p.2 = h • (h⁻¹ • p.2)
      rw [smul_smul, mul_inv_cancel, one_smul]
  apply quotient_mk.isOpen_preimage.mp
  rw [heq]
  exact isOpen_iUnion fun h => hU.preimage
    ((continuous_fst.mul continuous_const).prodMk (continuous_const.smul continuous_snd))

theorem continuous_leftMultiply [ContinuousSMul H X] :
    Continuous (fun p : G × Induced H X => leftMultiply p.1 p.2) := by
  apply ((IsOpenQuotientMap.id (X := G)).prodMap
    (openQuotient_mk (H := H) (X := X))).isQuotientMap.continuous_iff.mpr
  change Continuous (fun p : G × (G × X) => mk (H := H) (p.1 * p.2.1, p.2.2))
  exact quotient_mk.continuous.comp
    ((continuous_fst.mul (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))

omit [IsTopologicalGroup G] in
theorem continuous_lift (f : X → Y) (hf : ∀ (h : H) x, f (h • x) = h • f x)
    (hcont : Continuous f) : Continuous (lift f hf) := by
  apply quotient_mk.continuous_iff.mpr
  exact (quotient_mk (H := H) (X := Y)).continuous.comp
    (continuous_fst.prodMk (hcont.comp continuous_snd))

end Topology

section Pullback

variable (f : X → Z) (g : Y → Z)
variable (hf : ∀ (h : H) x, f (h • x) = h • f x)
variable (hg : ∀ (h : H) y, g (h • y) = h • g y)

theorem fiberMk_surjective : Surjective (fiberMk f g hf hg) :=
  @mk_surjective G _ H (Fiber f g) (fiberAction f g hf hg)

abbrev Matching := {p : (G × X) × (G × Y) // lift f hf (mk p.1) = lift g hg (mk p.2)}

theorem comparison_injective : Injective (comparison f g hf hg) := by
  intro a b hab
  obtain ⟨⟨ga, a⟩, rfl⟩ := fiberMk_surjective f g hf hg a
  obtain ⟨⟨gb, b⟩, rfl⟩ := fiberMk_surjective f g hf hg b
  have hx := congrArg (fun r : IndFiber f g hf hg => r.1.1) hab
  have hy := congrArg (fun r : IndFiber f g hf hg => r.1.2) hab
  obtain ⟨h, hgh, hh⟩ := mk_eq.mp hx
  obtain ⟨k, hgk, hk⟩ := mk_eq.mp hy
  have hk_eq : h = k := Subtype.ext (mul_left_cancel (hgh.symm.trans hgk))
  exact (@mk_eq G _ H (Fiber f g) (fiberAction f g hf hg) _ _).mpr
    ⟨h, hgh, Subtype.ext (Prod.ext hh (hk_eq.symm ▸ hk))⟩

def matchingQuotient (p : Matching f g hf hg) : IndFiber f g hf hg :=
  ⟨(mk p.1.1, mk p.1.2), p.2⟩

theorem matchingQuotient_surjective : Surjective (matchingQuotient f g hf hg) := by
  rintro ⟨⟨a, b⟩, hab⟩
  obtain ⟨a, rfl⟩ := mk_surjective a
  obtain ⟨b, rfl⟩ := mk_surjective b
  exact ⟨⟨(a, b), hab⟩, rfl⟩

def alignment (p : Matching f g hf hg) : H :=
  ⟨p.1.1.1⁻¹ * p.1.2.1, by
    have he := p.2
    simp only [lift_mk] at he
    obtain ⟨h, hgh, _⟩ := mk_eq.mp he
    change p.1.1.1⁻¹ * p.1.2.1 ∈ H
    rw [hgh, ← mul_assoc, inv_mul_cancel, one_mul]
    exact h.2⟩

theorem alignment_spec (p : Matching f g hf hg) :
    p.1.2.1 = p.1.1.1 * (alignment f g hf hg p : G) ∧
      f p.1.1.2 = alignment f g hf hg p • g p.1.2.2 := by
  have hp := p.2
  simp only [lift_mk] at hp
  obtain ⟨h, he, hh⟩ := mk_eq.mp hp
  have hh' : alignment f g hf hg p = h := by
    apply Subtype.ext
    change p.1.1.1⁻¹ * p.1.2.1 = (h : G)
    rw [he, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [hh']
  exact ⟨he, hh⟩

def align (p : Matching f g hf hg) : G × Fiber f g :=
  (p.1.1.1, ⟨(p.1.1.2, alignment f g hf hg p • p.1.2.2), by
    change f p.1.1.2 = g (alignment f g hf hg p • p.1.2.2)
    rw [hg]
    exact (alignment_spec f g hf hg p).2⟩)

theorem comparison_align (p : Matching f g hf hg) :
    comparison f g hf hg (fiberMk f g hf hg (align f g hf hg p)) =
      matchingQuotient f g hf hg p := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact mk_eq.mpr ⟨alignment f g hf hg p, (alignment_spec f g hf hg p).1, rfl⟩

theorem comparison_surjective : Surjective (comparison f g hf hg) := by
  intro a
  obtain ⟨p, rfl⟩ := matchingQuotient_surjective f g hf hg a
  exact ⟨fiberMk f g hf hg (align f g hf hg p), comparison_align f g hf hg p⟩

variable [TopologicalSpace G] [IsTopologicalGroup G]
variable [TopologicalSpace X] [TopologicalSpace Y]
variable [ContinuousSMul H X] [ContinuousSMul H Y]

omit [IsTopologicalGroup G] [ContinuousSMul H X] [ContinuousSMul H Y] in
theorem fiberQuotient : IsQuotientMap (fiberMk f g hf hg) := by
  let _ : MulAction H (Fiber f g) := fiberAction f g hf hg
  exact quotient_mk

theorem matchingQuotient_isQuotientMap : IsQuotientMap (matchingQuotient f g hf hg) := by
  let source : Matching f g hf hg → (G × X) × (G × Y) := Subtype.val
  let target : IndFiber f g hf hg → Induced H X × Induced H Y := Subtype.val
  let product : (G × X) × (G × Y) → Induced H X × Induced H Y := Prod.map mk mk
  apply isQuotientMap_of_isOpenQuotientMap_of_isInducing source target _ product rfl
    IsInducing.subtypeVal (matchingQuotient_surjective f g hf hg)
    (openQuotient_mk.prodMap openQuotient_mk) IsEmbedding.subtypeVal
  rintro p ⟨q, ⟨q, rfl⟩, he⟩
  change (mk q.1.1, mk q.1.2) = (mk p.1, mk p.2) at he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  exact ⟨⟨p, (congrArg (lift f hf) hx).symm.trans (q.2.trans (congrArg (lift g hg) hy))⟩, rfl⟩

omit [ContinuousSMul H X] in
theorem continuous_align : Continuous (align f g hf hg) := by
  have ha : Continuous (alignment f g hf hg) := by
    apply Continuous.subtype_mk
    change Continuous (fun p : Matching f g hf hg => p.1.1.1⁻¹ * p.1.2.1)
    fun_prop
  change Continuous (fun p : Matching f g hf hg =>
    (p.1.1.1, (⟨(p.1.1.2, alignment f g hf hg p • p.1.2.2), _⟩ : Fiber f g)))
  exact (by fun_prop : Continuous (fun p : Matching f g hf hg => p.1.1.1)).prodMk
    (((by fun_prop : Continuous (fun p : Matching f g hf hg => p.1.1.2)).prodMk
      (ha.smul (by fun_prop))).subtype_mk _)

omit [IsTopologicalGroup G] [ContinuousSMul H X] [ContinuousSMul H Y] in
theorem continuous_comparison : Continuous (comparison f g hf hg) := by
  apply (fiberQuotient f g hf hg).continuous_iff.mpr
  have hx : Continuous (fun p : G × Fiber f g => (p.1, p.2.1.1)) := by fun_prop
  have hy : Continuous (fun p : G × Fiber f g => (p.1, p.2.1.2)) := by fun_prop
  exact ((quotient_mk.continuous.comp hx).prodMk (quotient_mk.continuous.comp hy)).subtype_mk _

/-- Induction of group actions preserves the fiber product of equivariant maps. -/
noncomputable def comparisonHomeomorph : IndOfFiber f g hf hg ≃ₜ IndFiber f g hf hg := by
  let comparisonEquiv := Equiv.ofBijective (comparison f g hf hg)
    ⟨comparison_injective f g hf hg, comparison_surjective f g hf hg⟩
  refine ⟨comparisonEquiv, continuous_comparison f g hf hg, ?_⟩
  apply (matchingQuotient_isQuotientMap f g hf hg).continuous_iff.mpr
  have hcomp : comparisonEquiv.symm ∘ matchingQuotient f g hf hg =
      fiberMk f g hf hg ∘ align f g hf hg := by
    funext p
    apply comparisonEquiv.injective
    change comparisonEquiv (comparisonEquiv.symm (matchingQuotient f g hf hg p)) =
      comparison f g hf hg (fiberMk f g hf hg (align f g hf hg p))
    rw [Equiv.apply_symm_apply, comparison_align]
  change Continuous (comparisonEquiv.symm ∘ matchingQuotient f g hf hg)
  rw [hcomp]
  exact (fiberQuotient f g hf hg).continuous.comp (continuous_align f g hf hg)

end Pullback

section Order

variable [PartialOrder X]

theorem precedes_mk (monotone_smul : ∀ h : H, Monotone (fun x : X => h • x))
    (a b : G × X) : precedes (mk (H := H) a) (mk b) ↔
      ∃ h : H, b.1 = a.1 * (h : G) ∧ a.2 ≤ h • b.2 := by
  constructor
  · rintro ⟨g, x, y, hxy, ha, hb⟩
    obtain ⟨h, hga, hxa⟩ := mk_eq.mp ha
    obtain ⟨k, hgb, hxb⟩ := mk_eq.mp hb
    refine ⟨h * k⁻¹, ?_, ?_⟩
    · change g = a.1 * (h : G) at hga
      change g = b.1 * (k : G) at hgb
      rw [Subgroup.coe_mul, Subgroup.coe_inv, ← mul_assoc, ← hga, hgb, mul_assoc,
        mul_inv_cancel, mul_one]
    · change a.2 = h • x at hxa
      change b.2 = k • y at hxb
      rw [hxa, hxb, mul_smul, inv_smul_smul]
      exact monotone_smul h hxy
  · rintro ⟨h, hg, hx⟩
    refine ⟨a.1, a.2, h • b.2, hx, rfl, ?_⟩
    symm
    apply mk_eq.mpr
    exact ⟨h, hg, rfl⟩

/-- The quotient is ordered only within a single `G/H` fiber. -/
abbrev inducedOrder (monotone_smul : ∀ h : H, Monotone (fun x : X => h • x)) :
    PartialOrder (Induced H X) where
  le := precedes
  le_refl a := by
    obtain ⟨⟨g, x⟩, rfl⟩ := mk_surjective a
    exact ⟨g, x, x, le_rfl, rfl, rfl⟩
  le_trans a b c hab hbc := by
    obtain ⟨a, rfl⟩ := mk_surjective a
    obtain ⟨b, rfl⟩ := mk_surjective b
    obtain ⟨c, rfl⟩ := mk_surjective c
    obtain ⟨h, hga, hxa⟩ := (precedes_mk monotone_smul a b).mp hab
    obtain ⟨k, hgb, hxb⟩ := (precedes_mk monotone_smul b c).mp hbc
    apply (precedes_mk monotone_smul a c).mpr
    refine ⟨h * k, by rw [hgb, hga, Subgroup.coe_mul, mul_assoc], ?_⟩
    rw [mul_smul]
    exact hxa.trans (monotone_smul h hxb)
  le_antisymm a b hab hba := by
    obtain ⟨a, rfl⟩ := mk_surjective a
    obtain ⟨b, rfl⟩ := mk_surjective b
    obtain ⟨h, hga, hxa⟩ := (precedes_mk monotone_smul a b).mp hab
    obtain ⟨k, hgb, hxb⟩ := (precedes_mk monotone_smul b a).mp hba
    have hhk : h * k = 1 := by
      apply Subtype.ext
      apply mul_left_cancel (a := a.1)
      rw [Subgroup.coe_mul, Subgroup.coe_one, ← mul_assoc, ← hga, ← hgb, mul_one]
    apply mk_eq.mpr
    refine ⟨h, hga, le_antisymm hxa ?_⟩
    calc
      h • b.2 ≤ h • (k • a.2) := monotone_smul h hxb
      _ = a.2 := by rw [← mul_smul, hhk, one_smul]

theorem precedes_leftMultiply (g : G) {a b : Induced H X} (h : precedes a b) :
    precedes (leftMultiply g a) (leftMultiply g b) := by
  obtain ⟨t, x, y, hxy, rfl, rfl⟩ := h
  exact ⟨g * t, x, y, hxy, rfl, rfl⟩

section Arrows

variable {A : Type*} [MulAction H A]
variable (s t : A → X)
variable (hs : ∀ (h : H) a, s (h • a) = h • s a)
variable (ht : ∀ (h : H) a, t (h • a) = h • t a)
variable (rel : ∀ x y : X, x ≤ y ↔ ∃ a : A, s a = x ∧ t a = y)

theorem arrowToComparison_bijective (thin : Injective (fun a => (s a, t a))) :
    Bijective (arrowToComparison s t hs ht rel) := by
  constructor
  · intro a b hab
    obtain ⟨⟨ga, a⟩, rfl⟩ := mk_surjective a
    obtain ⟨⟨gb, b⟩, rfl⟩ := mk_surjective b
    have hsa := congrArg (fun r : Comparisons (H := H) (X := X) => r.1.1) hab
    have hta := congrArg (fun r : Comparisons (H := H) (X := X) => r.1.2) hab
    obtain ⟨h, hgh, hsh⟩ := mk_eq.mp hsa
    obtain ⟨k, hgk, htk⟩ := mk_eq.mp hta
    have he : h = k := Subtype.ext (mul_left_cancel (hgh.symm.trans hgk))
    apply mk_eq.mpr
    refine ⟨h, hgh, thin (Prod.ext ?_ ?_)⟩
    · exact hsh.trans (hs _ _).symm
    · exact (he.symm ▸ htk).trans (ht _ _).symm
  · rintro ⟨⟨a, b⟩, h⟩
    obtain ⟨g, x, y, hxy, ha, hb⟩ := h
    obtain ⟨c, hcs, hct⟩ := (rel _ _).mp hxy
    refine ⟨mk (g, c), Subtype.ext (Prod.ext ?_ ?_)⟩
    · change mk (H := H) (g, s c) = a
      rw [hcs]
      exact ha.symm
    · change mk (H := H) (g, t c) = b
      rw [hct]
      exact hb.symm

variable [TopologicalSpace G] [TopologicalSpace A]

noncomputable def arrowsHomeomorph (thin : Injective (fun a => (s a, t a))) :
    @Homeomorph (Induced H A) (Comparisons (H := H) (X := X)) inferInstance
      (comparisonTopology s t hs ht rel) := by
  letI : TopologicalSpace (Comparisons (H := H) (X := X)) := comparisonTopology s t hs ht rel
  let e := Equiv.ofBijective _ (arrowToComparison_bijective s t hs ht rel thin)
  refine ⟨e, continuous_coinduced_rng, ?_⟩
  apply continuous_coinduced_dom.mpr
  change Continuous (e.symm ∘ e)
  rw [e.symm_comp_self]
  exact continuous_id

end Arrows

end Order

section Model

variable {A : Type*} [MulAction H A] [PartialOrder X]
variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [TopologicalSpace A]
variable [ContinuousSMul H X] [ContinuousSMul H A]

/-- The explicit model of the induced internal poset, with its original arrow topology. -/
theorem generalPosetModel
    (monotone_smul : ∀ h : H, Monotone (fun x : X => h • x))
    (s t : A → X) (hs : ∀ (h : H) a, s (h • a) = h • s a)
    (ht : ∀ (h : H) a, t (h • a) = h • t a)
    (rel : ∀ x y : X, x ≤ y ↔ ∃ a : A, s a = x ∧ t a = y)
    (thin : Injective (fun a => (s a, t a)))
    (identity : X → A) (hi : ∀ (h : H) x, identity (h • x) = h • identity x)
    (hic : Continuous identity)
    (comp : Fiber t s → A)
    (hcomp : letI : MulAction H (Fiber t s) := fiberAction t s ht hs
      ∀ (h : H) p, comp (h • p) = h • comp p)
    (hcc : Continuous comp) :
    (∃ order : PartialOrder (Induced H X),
      (∀ a b : G × X, @LE.le _ order.toLE (mk a) (mk b) ↔
        ∃ h : H, b.1 = a.1 * (h : G) ∧ a.2 ≤ h • b.2) ∧
      (∀ g : G, ∀ a b : Induced H X, @LE.le _ order.toLE a b →
        @LE.le _ order.toLE (leftMultiply g a) (leftMultiply g b))) ∧
    Continuous (fun p : G × Induced H X => leftMultiply p.1 p.2) ∧
    (∃ arrows : @Homeomorph (Induced H A) (Comparisons (H := H) (X := X)) _
        (comparisonTopology s t hs ht rel),
      ∀ a, arrows a = arrowToComparison s t hs ht rel a) ∧
    (∃ identityG : Induced H X → Induced H A,
      Continuous identityG ∧ ∀ g x, identityG (mk (g, x)) = mk (g, identity x)) ∧
    (∃ compG : IndFiber t s ht hs → Induced H A,
      Continuous compG ∧ ∀ p : G × Fiber t s,
        compG (comparison t s ht hs (fiberMk t s ht hs p)) = mk (p.1, comp p.2)) := by
  refine ⟨⟨inducedOrder monotone_smul, precedes_mk monotone_smul, ?_⟩,
    continuous_leftMultiply, ⟨arrowsHomeomorph s t hs ht rel thin, fun _ => rfl⟩,
    ⟨lift identity hi, continuous_lift identity hi hic, fun _ _ => rfl⟩, ?_⟩
  · intro g a b h
    exact precedes_leftMultiply g h
  · let _ : MulAction H (Fiber t s) := fiberAction t s ht hs
    let pullback := comparisonHomeomorph t s ht hs
    refine ⟨lift comp hcomp ∘ pullback.symm,
      (continuous_lift comp hcomp hcc).comp pullback.symm.continuous, ?_⟩
    intro p
    change lift comp hcomp (pullback.symm (pullback (fiberMk t s ht hs p))) = _
    rw [pullback.symm_apply_apply]
    rfl

end Model

end OMA.S_mo_500537

theorem OMA.solution : type_of% @OMA.S_mo_500537.main :=
  @OMA.S_mo_500537.generalPosetModel
