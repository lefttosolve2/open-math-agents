import OMAStatements.S_mo_54348
import Mathlib

namespace OMA54348

/-- Collapse the set `A` to a single point. -/
def collapse {X : Type} (A : Set X) : Setoid X where
  r x y := x = y ∨ (x ∈ A ∧ y ∈ A)
  iseqv := ⟨fun x => Or.inl rfl,
    fun {x y} h => h.elim (fun e => Or.inl e.symm) (fun h => Or.inr ⟨h.2, h.1⟩),
    fun {x y z} h1 h2 => by
      rcases h1 with rfl | ⟨a, b⟩
      · exact h2
      · rcases h2 with rfl | ⟨c, d⟩
        · exact Or.inr ⟨a, b⟩
        · exact Or.inr ⟨a, d⟩⟩

theorem mk_eq_iff {X : Type} (A : Set X) (x y : X) :
    (Quotient.mk (collapse A) x = Quotient.mk (collapse A) y) ↔ x = y ∨ (x ∈ A ∧ y ∈ A) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem closedMap {X : Type} [TopologicalSpace X] (A : Set X) (hA : IsClosed A) :
    IsClosedMap (Quotient.mk (collapse A)) := by
  intro S hS
  have hq : Topology.IsQuotientMap (Quotient.mk (collapse A)) := isQuotientMap_quotient_mk'
  rw [← hq.isClosed_preimage]
  by_cases h : (S ∩ A).Nonempty
  · have e : Quotient.mk (collapse A) ⁻¹' (Quotient.mk (collapse A) '' S) = S ∪ A := by
      ext y
      constructor
      · rintro ⟨x, hx, hxy⟩
        rcases (mk_eq_iff A x y).1 hxy with rfl | ⟨_, hy⟩
        · exact Or.inl hx
        · exact Or.inr hy
      · rintro (hy | hy)
        · exact ⟨y, hy, rfl⟩
        · obtain ⟨a, haS, haA⟩ := h
          exact ⟨a, haS, (mk_eq_iff A a y).2 (Or.inr ⟨haA, hy⟩)⟩
    rw [e]
    exact hS.union hA
  · have e : Quotient.mk (collapse A) ⁻¹' (Quotient.mk (collapse A) '' S) = S := by
      ext y
      constructor
      · rintro ⟨x, hx, hxy⟩
        rcases (mk_eq_iff A x y).1 hxy with rfl | ⟨hxA, _⟩
        · exact hx
        · exact (h ⟨x, hx, hxA⟩).elim
      · intro hy
        exact ⟨y, hy, rfl⟩
    rw [e]
    exact hS

theorem t4 {X : Type} [TopologicalSpace X] [T4Space X] (A : Set X) (hA : IsClosed A) :
    T4Space (Quotient (collapse A)) := by
  have hcl := closedMap A hA
  have hc : Continuous (Quotient.mk (collapse A)) := continuous_quotient_mk'
  have h1 : T1Space (Quotient (collapse A)) := by
    refine ⟨fun q => ?_⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    have := hcl {x} isClosed_singleton
    rwa [Set.image_singleton] at this
  have h2 : NormalSpace (Quotient (collapse A)) := by
    refine ⟨fun C D hC hD hCD => ?_⟩
    obtain ⟨U, V, hU, hV, hCU, hDV, hUV⟩ :=
      normal_separation (hC.preimage hc) (hD.preimage hc) (hCD.preimage _)
    refine ⟨(Quotient.mk (collapse A) '' Uᶜ)ᶜ, (Quotient.mk (collapse A) '' Vᶜ)ᶜ,
      (hcl _ hU.isClosed_compl).isOpen_compl, (hcl _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
    · rintro q hq ⟨x, hx, rfl⟩
      exact hx (hCU hq)
    · rintro q hq ⟨x, hx, rfl⟩
      exact hx (hDV hq)
    · rw [Set.disjoint_left]
      intro q hqU hqV
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      have hxU : x ∈ U := by
        by_contra h
        exact hqU ⟨x, h, rfl⟩
      have hxV : x ∈ V := by
        by_contra h
        exact hqV ⟨x, h, rfl⟩
      exact Set.disjoint_left.1 hUV hxU hxV
  exact T4Space.mk

end OMA54348

theorem OMA.solution : type_of% @OMA.S_mo_54348.main := by
  intro X _ _ hX
  have h1 : ¬ CompactSpace X := fun h => hX h.isCompact_univ
  have h2 : ∃ (ι : Type) (A : ι → Set X), (∀ i, IsClosed (A i)) ∧ ⋂ i, A i = ∅ ∧
      ∀ u : Finset ι, ⋂ i ∈ u, A i ≠ ∅ := by
    by_contra hcon
    apply h1
    apply compactSpace_of_finite_subfamily_closed
    intro ι t ht hti
    by_contra hu
    exact hcon ⟨ι, t, ht, hti, fun u hu' => hu ⟨u, hu'⟩⟩
  obtain ⟨ι, A, hA, hAe, hAf⟩ := h2
  have hout : ∀ x : X, ∃ i, x ∉ A i := by
    intro x
    by_contra hx
    have : x ∈ ⋂ i, A i := Set.mem_iInter.2 fun i => by_contra fun h => hx ⟨i, h⟩
    rw [hAe] at this
    exact this
  refine ⟨ι, fun i => Quotient (OMA54348.collapse (A i)), fun i => inferInstance, fun i => OMA54348.t4 (A i) (hA i),
    fun i => Quotient.mk (OMA54348.collapse (A i)), fun i => isQuotientMap_quotient_mk', ?_, ?_, ?_⟩
  · intro x y h
    by_contra hxy
    obtain ⟨i, hi⟩ := hout x
    rcases (OMA54348.mk_eq_iff (A i) x y).1 (congrFun h i) with e | ⟨hx, _⟩
    · exact hxy e
    · exact hi hx
  · intro x
    obtain ⟨i, hi⟩ := hout x
    refine ⟨i, (A i)ᶜ, (hA i).isOpen_compl, hi, ?_⟩
    intro a ha b hb hab
    rcases (OMA54348.mk_eq_iff (A i) a b).1 hab with e | ⟨h1, _⟩
    · exact e
    · exact (ha h1).elim
  · intro s hinj
    classical
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 (hAf s)
    obtain ⟨j, hj⟩ := hout x
    obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.2 (hAf (insert j s))
    rw [Set.mem_iInter₂] at hx hy
    have hxy : x = y := hinj (funext fun i =>
      (OMA54348.mk_eq_iff (A i) x y).2 (Or.inr ⟨hx i i.2, hy i (Finset.mem_insert_of_mem i.2)⟩))
    exact hj (hxy ▸ hy j (Finset.mem_insert_self j s))
