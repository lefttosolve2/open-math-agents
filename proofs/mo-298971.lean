import OMAStatements.S_mo_298971
import Mathlib

open OMA.S_mo_298971

theorem OMA.mo298971_closed {A : Type*} (f g : Operation A) (S : Set A)
    (hD : Distributes f g) (hg : ClosedUnder g S) :
    ClosedUnder g (OMA.S_mo_298971.closure f S) := by
  classical
  have key : ∀ (T : Finset (Fin g.1)) (y : Fin g.1 → A),
      (∀ i ∈ T, Generated f S (y i)) → (∀ i, i ∉ T → y i ∈ S) →
        Generated f S (g.2 y) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro y _ h2
      exact Generated.base (hg y (fun i => h2 i (Finset.notMem_empty i)))
    | insert i T' hi ih =>
      intro y h1 h2
      have inner : ∀ a, Generated f S a →
          Generated f S (g.2 (Function.update y i a)) := by
        intro a ha
        induction ha with
        | base hS =>
          apply ih
          · intro j hj
            have hne : j ≠ i := fun h => hi (h ▸ hj)
            rw [Function.update_of_ne hne]
            exact h1 j (Finset.mem_insert_of_mem hj)
          · intro j hj
            by_cases hji : j = i
            · rw [hji, Function.update_self]
              exact hS
            · rw [Function.update_of_ne hji]
              apply h2
              intro hmem
              rcases Finset.mem_insert.mp hmem with h | h
              · exact hji h
              · exact hj h
        | step x hx ih2 =>
          rw [hD y i x]
          exact Generated.step _ ih2
      have h3 := inner (y i) (h1 i (Finset.mem_insert_self i T'))
      rwa [Function.update_eq_self] at h3
  intro x hx
  exact key Finset.univ x (fun i _ => hx i)
    (fun i hi => absurd (Finset.mem_univ i) hi)

theorem OMA.mo298971_self {A : Type*} (f : Operation A) (S : Set A) :
    ClosedUnder f (OMA.S_mo_298971.closure f S) :=
  fun x hx => Generated.step x hx

theorem OMA.mo298971_foldl {A : Type*} (g : Operation A) (fs : List (Operation A)) :
    ∀ (T : Set A), ClosedUnder g T → (∀ f ∈ fs, Distributes f g) →
      ClosedUnder g (fs.foldl (fun T f => OMA.S_mo_298971.closure f T) T) := by
  induction fs with
  | nil =>
    intro T hT _
    simpa using hT
  | cons f fs' ih =>
    intro T hT hD
    rw [List.foldl_cons]
    exact ih (OMA.S_mo_298971.closure f T)
      (OMA.mo298971_closed f g T (hD f List.mem_cons_self) hT)
      (fun f' hf' => hD f' (List.mem_cons_of_mem _ hf'))

theorem OMA.solution : type_of% @OMA.S_mo_298971.main := by
  refine ⟨fun f g S hD hg => OMA.mo298971_closed f g S hD hg, ?_⟩
  intro A fs
  induction fs with
  | nil =>
    intro S _ g hg
    simp at hg
  | cons f fs' ih =>
    intro S hP g hg
    rw [List.pairwise_cons] at hP
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact OMA.mo298971_foldl g fs' _ (OMA.mo298971_self g S) hP.1
    · exact ih _ hP.2 g hg'
