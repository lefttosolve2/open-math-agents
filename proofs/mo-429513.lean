import OMAStatements.S_mo_429513

/-!
# Homotopy domination by a space of infinite discrete homotopy type

For a domination f : D → A, g : A → D with D discrete, the homotopy
f ∘ g ∼ id becomes an equality after postcomposition with g. Thus A has
the homotopy type of the subspace g(A) of D. For D infinite, the product
g(A) × D is homeomorphic to D. In particular we can take the *same*
complement X in the product decomposition of X for every dominated A.

The question does not require X to be connected. The examples are
disconnected, unlike either of the two excluded families in positive degrees.
-/

open scoped ContinuousMap
open OMA.S_mo_429513

namespace OMA.MO429513

universe u v w

variable {X : Type u} {A : Type v} {Y : Type w}
  [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace Y]

/-- Transport domination along an equivalence on the dominating side. -/
theorem transport (e : X ≃ₕ Y) (h : Dominated A Y) : Dominated A X := by
  obtain ⟨f, g, hfg⟩ := h
  refine ⟨f.comp e.toFun, e.invFun.comp g, ?_⟩
  exact ((ContinuousMap.Homotopic.refl f).comp
    (e.right_inv.comp (.refl g))).trans hfg

/-- Collapsing the second wedge summand is a retraction onto the first. -/
theorem wedgeRetraction (a : A) (b : Y) : Dominated A (Wedge a b) := by
  let r : A ⊕ Y → A ⊕ Y → Prop := fun x y => x = Sum.inl a ∧ y = Sum.inr b
  let collapse : A ⊕ Y → A := Sum.elim id (fun _ => a)
  have respects : ∀ x y, r x y → collapse x = collapse y := by
    rintro x y ⟨rfl, rfl⟩
    rfl
  have hc : Continuous collapse := continuous_sum_dom.mpr ⟨continuous_id, continuous_const⟩
  let f : C(Wedge a b, A) := ⟨Quot.lift collapse respects, continuous_quot_lift respects hc⟩
  let g : C(A, Wedge a b) :=
    ⟨fun x => Quot.mk r (Sum.inl x), continuous_quot_mk.comp continuous_inl⟩
  exact ⟨f, g, .refl (ContinuousMap.id A)⟩

theorem dominatedOfSplits (h : Splits X A) : Dominated A X := by
  obtain ⟨B, tB, hB⟩ := h
  rcases hB with ⟨⟨b⟩, ⟨e⟩⟩ | ⟨a, b, ⟨e⟩⟩
  · exact transport e ⟨⟨Prod.fst, continuous_fst⟩,
      ⟨fun x => (x, b), continuous_id.prodMk continuous_const⟩, .refl (ContinuousMap.id A)⟩
  · exact transport e (wedgeRetraction a b)

/-- A second sufficient condition, also applicable to connected spaces.
If every homotopy idempotent of X is homotopic to the identity or to a
constant map, any dominated space is equivalent to X or is contractible.
In both cases the decomposition can be taken to be a product. -/
theorem idempotentCriterion
    (hX : ∀ p : C(X, X), (p.comp p).Homotopic p →
      p.Homotopic (ContinuousMap.id X) ∨ ∃ x, p.Homotopic (ContinuousMap.const X x)) :
    Dominated A X ↔ Splits X A := by
  refine ⟨?_, dominatedOfSplits⟩
  rintro ⟨f, g, h⟩
  have hsq : ((g.comp f).comp (g.comp f)).Homotopic (g.comp f) :=
    (ContinuousMap.Homotopic.refl g).comp (h.comp (.refl f))
  rcases hX (g.comp f) hsq with hid | ⟨x, hc⟩
  · let e : X ≃ₕ A := ⟨f, g, hid, h⟩
    exact ⟨PUnit, inferInstance, Or.inl ⟨inferInstance,
      ⟨e.trans (Homeomorph.prodPUnit A).symm.toHomotopyEquiv⟩⟩⟩
  · have hcon : (ContinuousMap.const A (f x)).Homotopic (ContinuousMap.id A) :=
      ((ContinuousMap.Homotopic.refl f).comp (hc.symm.comp (.refl g))).trans (h.comp h)
    let s : C(X, A × X) := (ContinuousMap.const X (f x)).prodMk (ContinuousMap.id X)
    let e : X ≃ₕ A × X := ⟨s, ContinuousMap.snd, .refl (ContinuousMap.id X),
      hcon.prodMap (.refl (ContinuousMap.id X))⟩
    exact ⟨X, inferInstance, Or.inl ⟨⟨x⟩, ⟨e⟩⟩⟩

/-- Homotopic maps into a totally disconnected space agree pointwise. -/
theorem rigid [TotallyDisconnectedSpace X] {f g : C(A, X)} (h : f.Homotopic g) (a : A) :
    f a = g a := by
  obtain ⟨H⟩ := h
  have hc : Continuous (fun t : unitInterval => H (t, a)) :=
    H.continuous.comp (continuous_id.prodMk continuous_const)
  exact (isPreconnected_range hc).subsingleton
    ⟨0, H.apply_zero a⟩ ⟨1, H.apply_one a⟩

/-- The corestriction of g is an equivalence, even if g is not injective. -/
theorem rangeEquiv [TotallyDisconnectedSpace X] (f : C(X, A)) (g : C(A, X))
    (h : (f.comp g).Homotopic (ContinuousMap.id A)) :
    Nonempty (A ≃ₕ Set.range g) := by
  let toRange : C(A, Set.range g) :=
    ⟨fun a => ⟨g a, a, rfl⟩, g.continuous.subtype_mk _⟩
  let fromRange : C(Set.range g, A) :=
    ⟨fun x => f x.val, f.continuous.comp continuous_subtype_val⟩
  have hr : toRange.comp fromRange = ContinuousMap.id (Set.range g) := by
    ext ⟨_, a, rfl⟩
    exact rigid ((ContinuousMap.Homotopic.refl g).comp h) a
  exact ⟨⟨toRange, fromRange, h, hr ▸ .refl _⟩⟩

/-- An infinite discrete space absorbs every nonempty subspace as a product factor. -/
theorem absorb [Infinite X] [DiscreteTopology X] (s : Set X) [Nonempty s] :
    Nonempty (X ≃ₕ (s × X)) := by
  have h : Cardinal.mk (s × X) = Cardinal.mk X := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.mul_eq_right (Cardinal.aleph0_le_mk X) (Cardinal.mk_set_le s)
      (Cardinal.mk_ne_zero s)
  obtain ⟨e⟩ := Cardinal.eq.mp h.symm
  exact ⟨e.toHomeomorphOfDiscrete.toHomotopyEquiv⟩

/-- A sufficient condition on X alone, with no separation or size assumption on A. -/
theorem productOfDomination {D : Type w} [TopologicalSpace D] [DiscreteTopology D]
    [Infinite D] (e : X ≃ₕ D) (h : Dominated A X) : Nonempty (X ≃ₕ (A × X)) := by
  obtain ⟨f, g, hfg⟩ := transport e.symm h
  obtain ⟨d⟩ := (inferInstance : Nonempty D)
  have : Nonempty (Set.range g) := ⟨⟨g (f d), f d, rfl⟩⟩
  obtain ⟨q⟩ := rangeEquiv f g hfg
  obtain ⟨k⟩ := absorb (Set.range g)
  exact ⟨(e.trans k).trans (q.symm.prodCongr e.symm)⟩

theorem discreteCriterion [Infinite X] [DiscreteTopology X] :
    Dominated A X ↔ Splits X A := by
  refine ⟨fun h => ?_, dominatedOfSplits⟩
  exact ⟨X, inferInstance, Or.inl ⟨inferInstance,
    productOfDomination (ContinuousMap.HomotopyEquiv.refl X) h⟩⟩

theorem disconnected (X : Type u) [TopologicalSpace X] [DiscreteTopology X] [Infinite X] :
    ¬ PathConnectedSpace X := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact hxy (isPreconnected_univ.subsingleton (Set.mem_univ x) (Set.mem_univ y))

theorem notMoore (X : Type u) [TopologicalSpace X] [DiscreteTopology X] [Infinite X] :
    ¬ IsMoore X := by
  intro h
  have := h.1
  exact disconnected X inferInstance

end OMA.MO429513

open OMA.MO429513

theorem OMA.solution : type_of% @OMA.S_mo_429513.main := by
  exact ⟨ULift ℕ, inferInstance, notMoore _, fun h => disconnected _ h.1,
    fun _ _ => discreteCriterion⟩
