import OMAStatements.S_mo_463279
import Mathlib

/-!
(1) A map out of the free action on X is determined by its values on the points (true, x).
(2) Currying. (3) The identity and a constant map of Free Unit are two distinct maps.
(4) If Ω represented invariant subsets, the three invariant subsets of Free Unit would inject
into Set Unit, which has only two elements.
-/

theorem OMA.solution : type_of% @OMA.S_mo_463279.main := by
  have h1 : ∀ (X : Type) (A : OMA.S_mo_463279.Act),
      Nonempty (OMA.S_mo_463279.Map (OMA.S_mo_463279.Free X) A ≃ (X → A.X)) := by
    intro X A
    exact ⟨{
      toFun := fun f x => f.1 (true, x)
      invFun := fun h => ⟨fun t : Bool × X => if t.1 then h t.2 else A.p (h t.2), by
        rintro ⟨b, x⟩
        cases b
        · exact (A.idem (h x)).symm
        · rfl⟩
      left_inv := by
        rintro ⟨f, hf⟩
        apply Subtype.ext
        funext t
        rcases t with ⟨b, x⟩
        cases b
        · exact (hf (true, x)).symm
        · rfl
      right_inv := fun _ => rfl }⟩
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro X Y
    exact ⟨{
      toFun := fun f x b => f (b, x)
      invFun := fun g t => g t.2 t.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }⟩
  · intro h
    obtain ⟨u⟩ := h (OMA.S_mo_463279.Free Unit)
    have e : (⟨id, fun _ => rfl⟩ : OMA.S_mo_463279.Map (OMA.S_mo_463279.Free Unit)
        (OMA.S_mo_463279.Free Unit)) = ⟨fun _ => (false, ()), fun _ => rfl⟩ :=
      (u.uniq _).trans (u.uniq _).symm
    have h2 := congrArg Prod.fst (congrFun (congrArg Subtype.val e) (true, ()))
    exact absurd (show (true : Bool) = false from h2) (by decide)
  · rintro Ω hΩ ⟨e⟩
    obtain ⟨e1⟩ := h1 Unit Ω
    obtain ⟨e2⟩ := hΩ (OMA.S_mo_463279.Free Unit)
    let φ : OMA.S_mo_463279.Sub (OMA.S_mo_463279.Free Unit) → Set Unit :=
      fun s => e (e1 (e2.symm s) ())
    have hφ : Function.Injective φ := by
      intro s t hst
      apply e2.symm.injective
      apply e1.injective
      funext u
      cases u
      exact e.injective hst
    let s0 : OMA.S_mo_463279.Sub (OMA.S_mo_463279.Free Unit) :=
      ⟨∅, fun _ hx => absurd hx (Set.notMem_empty _)⟩
    let s1 : OMA.S_mo_463279.Sub (OMA.S_mo_463279.Free Unit) :=
      ⟨{t : Bool × Unit | t.1 = false}, fun _ _ => rfl⟩
    let s2 : OMA.S_mo_463279.Sub (OMA.S_mo_463279.Free Unit) :=
      ⟨Set.univ, fun _ _ => trivial⟩
    have d01 : s0 ≠ s1 := by
      intro h
      have : ((false, ()) : Bool × Unit) ∈ s1.1 := rfl
      rw [← h] at this
      exact this
    have d02 : s0 ≠ s2 := by
      intro h
      have : ((false, ()) : Bool × Unit) ∈ s2.1 := trivial
      rw [← h] at this
      exact this
    have d12 : s1 ≠ s2 := by
      intro h
      have : ((true, ()) : Bool × Unit) ∈ s2.1 := trivial
      rw [← h] at this
      exact absurd (show (true : Bool) = false from this) (by decide)
    have dich : ∀ S : Set Unit, S = ∅ ∨ S = Set.univ := by
      intro S
      by_cases h : () ∈ S
      · right
        exact Set.eq_univ_of_forall fun u => by cases u; exact h
      · left
        exact Set.eq_empty_of_forall_notMem fun u => by cases u; exact h
    rcases dich (φ s0) with ha | ha <;> rcases dich (φ s1) with hb | hb <;>
      rcases dich (φ s2) with hc | hc
    all_goals first
      | exact d01 (hφ (ha.trans hb.symm))
      | exact d02 (hφ (ha.trans hc.symm))
      | exact d12 (hφ (hb.trans hc.symm))
