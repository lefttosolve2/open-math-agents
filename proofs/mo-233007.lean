import OMAStatements.S_mo_233007

/-!
A discrete two-point space has a fibrant replacement Y with two
separate path components. If every space were cofibrant, any two-part
labeling of a cocountable space would be realized by a continuous map
to those components. On two sufficiently large halves, the two
uncountable fibers of such a map cannot be separated by open sets.
-/

namespace OMA.S_mo_233007

open CategoryTheory HomotopicalAlgebra
open scoped Topology

open Set

/-- The topology whose nonempty open sets have countable complements. -/
abbrev cocountableTopology (α : Type*) : TopologicalSpace α where
  IsOpen s := s = ∅ ∨ sᶜ.Countable
  isOpen_univ := Or.inr (by simp)
  isOpen_inter s t hs ht := by
    rcases hs with rfl | hs
    · simp
    rcases ht with rfl | ht
    · simp
    exact Or.inr (by rw [compl_inter]; exact hs.union ht)
  isOpen_sUnion S hS := by
    by_cases h : ⋃₀ S = ∅
    · exact Or.inl h
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr h
    obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp hx
    rcases hS U hU with hEmpty | hCountable
    · simp [hEmpty] at hxU
    exact Or.inr (hCountable.mono (compl_subset_compl.mpr (subset_sUnion_of_mem hU)))

/-- A copy of a type on which we put the cocountable topology. -/
structure Cocountable (α : Type*) where
  val : α

namespace Cocountable

variable {α : Type*}

instance : TopologicalSpace (Cocountable α) := cocountableTopology _

theorem isOpen_iff {s : Set (Cocountable α)} :
    IsOpen s ↔ s = ∅ ∨ sᶜ.Countable :=
  Iff.rfl

theorem countable_compl_of_isOpen {s : Set (Cocountable α)} (hs : IsOpen s)
    (hne : s.Nonempty) : sᶜ.Countable :=
  (isOpen_iff.mp hs).resolve_left hne.ne_empty

theorem isClosed_of_countable {s : Set (Cocountable α)} (hs : s.Countable) : IsClosed s :=
  isOpen_compl_iff.mp (isOpen_iff.mpr (Or.inr (by simpa using hs)))

theorem isDiscrete_of_countable {s : Set (Cocountable α)} (hs : s.Countable) : IsDiscrete s :=
  isDiscrete_iff_forall_mem_exists_isClosed.mpr fun t ht =>
    ⟨t, isClosed_of_countable (hs.mono ht), inter_eq_left.mpr ht⟩

theorem finite_of_isCompact {s : Set (Cocountable α)} (hs : IsCompact s) : s.Finite := by
  by_contra hinf
  obtain ⟨t, hts, htCountable, htInfinite⟩ := Set.Infinite.exists_subset_countable_infinite hinf
  have htCompact : IsCompact t :=
    hs.of_isClosed_subset (isClosed_of_countable htCountable) hts
  let : DiscreteTopology t := isDiscrete_iff_discreteTopology.mp
    (isDiscrete_of_countable htCountable)
  let : CompactSpace t := isCompact_iff_compactSpace.mp htCompact
  exact htInfinite (Set.finite_coe_iff.mp (Finite.of_finite_univ
    (isCompact_iff_finite.mp (isCompact_univ (X := t)))))

theorem continuous_constant {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [PreconnectedSpace X] {f : X → Cocountable α} (hf : Continuous f) (x y : X) :
    f x = f y := by
  have hfin := finite_of_isCompact (isCompact_range hf)
  have hrange := isPreconnected_range hf
  have hsub := hrange.isDiscrete_iff_subsingleton.mp
    (isDiscrete_of_countable hfin.countable)
  exact hsub (mem_range_self x) (mem_range_self y)

theorem eq_of_joined {x y : Cocountable α} (h : Joined x y) : x = y := by
  obtain ⟨p⟩ := h
  simpa only [p.source, p.target] using continuous_constant p.continuous 0 1

end Cocountable

namespace Cocountable

abbrev discreteSource (α : Type) : TopCat := TopCat.discrete.obj (Cocountable α)

abbrev space (α : Type) : TopCat := TopCat.of (Cocountable α)

/-- The identity map from the discrete topology to the cocountable topology. -/
def fromDiscrete (α : Type) : discreteSource α ⟶ space α :=
  ConcreteCategory.ofHom (C := TopCat)
    (⟨id, continuous_of_discreteTopology⟩ : C(discreteSource α, space α))

@[simp] theorem fromDiscrete_apply {α : Type} (x : discreteSource α) :
    (fromDiscrete α).hom x = x := rfl

theorem weakHE_fromDiscrete (α : Type) : weakHE (fromDiscrete α).hom := by
  refine ⟨fun y => ⟨y, Joined.refl y⟩, ?_, ?_⟩
  · intro x y h
    have hxy : x = y := eq_of_joined h
    subst y
    exact Joined.refl x
  intro n x
  let z₀ : Q n := fun _ => 0
  have hz₀ : z₀ ∈ Cube.boundary (Fin (n + 1)) := ⟨0, Or.inl rfl⟩
  refine ⟨?_, ?_⟩
  · intro b hb
    let a : C(Q n, discreteSource α) := ContinuousMap.const _ x
    have hba : (fromDiscrete α).hom.comp a = b := by
      ext z
      calc
        (fromDiscrete α).hom (a z) = (fromDiscrete α).hom x := rfl
        _ = b z₀ := (hb z₀ hz₀).symm
        _ = b z := continuous_constant b.continuous z₀ z
    refine ⟨a, fun _ _ => rfl, ?_⟩
    rw [hba]
    exact ContinuousMap.HomotopicRel.refl b
  · intro a b ha hb _
    have hab : a = b := by
      ext z
      calc
        a z = a z₀ := PreconnectedSpace.constant inferInstance a.continuous
        _ = x := ha z₀ hz₀
        _ = b z₀ := (hb z₀ hz₀).symm
        _ = b z := PreconnectedSpace.constant inferInstance b.continuous
    subst b
    exact ContinuousMap.HomotopicRel.refl a

end Cocountable

open Set Function

theorem has_uncountable_fiber {Y : Type} (f : Set (Y × ℕ) → Y) :
    ∃ y, ¬ (f ⁻¹' {y}).Countable := by
  classical
  by_contra! h
  have hc (y : Y) : Countable {x // f x = y} := by
    exact (h y).to_subtype
  let e (y : Y) : {x // f x = y} ↪ ℕ :=
    Classical.choice (countable_iff_nonempty_embedding.mp (hc y))
  let emb : Set (Y × ℕ) ↪ Y × ℕ :=
    ((Equiv.sigmaFiberEquiv f).symm.toEmbedding.trans (Embedding.sigmaMap (Embedding.refl Y) e)).trans
      (Equiv.sigmaEquivProd Y ℕ).toEmbedding
  exact Function.cantor_injective emb emb.injective

theorem labels_inseparable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (coCountOpen : ∀ A : Set X, IsOpen A → A.Nonempty → Aᶜ.Countable)
    (f : C(X,Y)) {a b : Y} (ha : ¬ (f ⁻¹' {a}).Countable)
    (hb : ¬ (f ⁻¹' {b}).Countable) : Inseparable a b := by
  classical
  rw [inseparable_iff_forall_isOpen]
  have direction {p q : Y} (hp : ¬ (f ⁻¹' {p}).Countable)
      (hq : ¬ (f ⁻¹' {q}).Countable) {U : Set Y} (ho : IsOpen U) (hm : p ∈ U) : q ∈ U := by
    by_contra hqU
    have hpn : (f ⁻¹' {p}).Nonempty := by
      by_contra he
      exact hp (by simp [not_nonempty_iff_eq_empty.mp he])
    obtain ⟨x,hx⟩ := hpn
    have heq : f x = p := by simpa using hx
    have hco := coCountOpen (f ⁻¹' U) (ho.preimage f.continuous) ⟨x, by simpa [heq] using hm⟩
    exact hq (hco.mono fun y hy => by
      have he : f y = q := by simpa using hy
      simpa [he] using hqU)
  intro U ho
  exact ⟨direction ha hb ho, direction hb ha ho⟩

theorem labels_joined {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (coCountOpen : ∀ A : Set X, IsOpen A → A.Nonempty → Aᶜ.Countable)
    (f : C(X,Y)) {a b : Y} (ha : ¬ (f ⁻¹' {a}).Countable)
    (hb : ¬ (f ⁻¹' {b}).Countable) : Joined a b :=
  joinedIn_univ.mp ((labels_inseparable coCountOpen f ha hb).joinedIn (mem_univ _) (mem_univ _))

theorem cocountable_components_collide {Y : Type} [TopologicalSpace Y]
    (f : C(Cocountable (Set (Y × ℕ) × Bool), Y)) (a b : Y)
    (labels : ∀ s bit, Joined (if bit then b else a) (f ⟨(s,bit)⟩)) : Joined a b := by
  let half (bit : Bool) : Set (Y × ℕ) → Cocountable (Set (Y × ℕ) × Bool) :=
    fun s => ⟨(s,bit)⟩
  have hhalf (bit : Bool) : Injective (half bit) := fun _ _ h =>
    congrArg (fun p : Cocountable (Set (Y × ℕ) × Bool) => p.val.1) h
  obtain ⟨a',ha⟩ := has_uncountable_fiber (f ∘ half false)
  obtain ⟨b',hb⟩ := has_uncountable_fiber (f ∘ half true)
  have hfull {y : Y} {bit : Bool} (h : ¬ ((f ∘ half bit) ⁻¹' {y}).Countable) :
      ¬ (f ⁻¹' {y}).Countable := fun hc => h (hc.preimage (hhalf bit))
  have hjoined := labels_joined (fun _ hopen hn =>
    Cocountable.countable_compl_of_isOpen hopen hn) f (hfull ha) (hfull hb)
  have connectHalf {y : Y} {bit : Bool} (hy : ¬ ((f ∘ half bit) ⁻¹' {y}).Countable) :
      Joined (if bit then b else a) y := by
    have hnonempty : ((f ∘ half bit) ⁻¹' {y}).Nonempty := by
      by_contra hempty
      exact hy (by simp [not_nonempty_iff_eq_empty.mp hempty])
    obtain ⟨s,hs⟩ := hnonempty
    change f ⟨(s,bit)⟩ ∈ ({y} : Set Y) at hs
    rw [mem_singleton_iff] at hs
    rw [← hs]
    exact labels s bit
  exact (connectHalf ha).trans (hjoined.trans (connectHalf hb).symm)

open CategoryTheory.Limits

theorem discrete_joined_eq {α : Type} [TopologicalSpace α] [DiscreteTopology α]
    {a b : α} (joined : Joined a b) : a = b := by
  obtain ⟨p⟩ := joined
  simpa using (PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
    p.continuous (x := 0) (y := 1))

theorem fibrant_two_components [ModelCategory TopCat]
    (correct : ∀ {X Y : TopCat} (f : X ⟶ Y), WeakEquivalence f ↔ weakHE f.hom) :
    ∃ (Y : TopCat) (_ : IsFibrant Y) (a b : Y), ¬ Joined a b := by
  let D : TopCat := TopCat.of Bool
  let r := MorphismProperty.factorizationData (trivialCofibrations TopCat) (fibrations TopCat)
    (terminal.from D)
  let _ : IsFibrant r.Z := (isFibrant_iff_of_isTerminal r.p terminalIsTerminal).mpr inferInstance
  refine ⟨r.Z, inferInstance, r.i false, r.i true, ?_⟩
  intro h
  exact Bool.false_ne_true (discrete_joined_eq (((correct r.i).mp inferInstance).2.1 _ _ h))

theorem realize_components [ModelCategory TopCat] {D X Y : TopCat}
    (correct : ∀ {S T : TopCat} (f : S ⟶ T), WeakEquivalence f ↔ weakHE f.hom)
    [IsCofibrant D] [IsCofibrant X] [IsFibrant Y] (e : D ⟶ X) [WeakEquivalence e]
    (labels : D ⟶ Y) : ∃ f : X ⟶ Y, ∀ d : D, Joined (labels d) (f (e d)) := by
  let h : CofibrantBrownFactorization e := Classical.arbitrary _
  have sq : CommSq labels h.i (terminal.from Y) (terminal.from h.Z) := {}
  let f : X ⟶ Y := h.s ≫ sq.lift
  refine ⟨f, fun d => ?_⟩
  have hp : Joined (h.p (h.i d)) (h.p (h.s (e d))) := by
    have hi := congrArg (fun a : D ⟶ X => a d) h.fac
    have hs := congrArg (fun a : X ⟶ X => a (e d)) h.s_p
    change h.p (h.i d) = e d at hi
    change h.p (h.s (e d)) = e d at hs
    rw [hi, hs]
  have hj := (correct h.p).mp inferInstance |>.2.1 _ _ hp
  have hmap := hj.map sq.lift.hom.continuous
  have hl := congrArg (fun a : D ⟶ Y => a d) sq.fac_left
  change sq.lift (h.i d) = labels d at hl
  change Joined (sq.lift (h.i d)) (sq.lift (h.s (e d))) at hmap
  rw [hl] at hmap
  exact hmap

end OMA.S_mo_233007

open CategoryTheory HomotopicalAlgebra OMA.S_mo_233007 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233007.main) := by
  classical
  rintro ⟨M, h⟩
  letI : ModelCategory TopCat := M
  obtain ⟨cof, correct⟩ := h
  obtain ⟨Y, hY, a, b, hab⟩ := fibrant_two_components correct
  let α := Set (Y × ℕ) × Bool
  let D := Cocountable.discreteSource α
  let X := Cocountable.space α
  let e : D ⟶ X := Cocountable.fromDiscrete α
  let _ : IsCofibrant D := cof D
  let _ : IsCofibrant X := cof X
  let _ : IsFibrant Y := hY
  let _ : WeakEquivalence e := (correct e).2 (Cocountable.weakHE_fromDiscrete α)
  let labels : D ⟶ Y := ConcreteCategory.ofHom (C := TopCat)
    (⟨fun d => if d.val.2 then b else a, continuous_of_discreteTopology⟩ : C(D, Y))
  obtain ⟨f, hf⟩ := realize_components correct e labels
  apply hab
  refine cocountable_components_collide f.hom a b ?_
  intro s bit
  exact hf (⟨(s,bit)⟩ : D)
