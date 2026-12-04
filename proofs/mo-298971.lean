import OMAStatements.S_mo_298971

namespace OMA.X_mo_298971
open OMA.S_mo_298971
lemma preserve {A : Type*} (f g : Operation A) (S : Set A) (hd : Distributes f g)
    (hg : ClosedUnder g S) : ClosedUnder g (closure f S) := by
  classical
  have partialResult (K : Finset (Fin g.1)) (y : Fin g.1 → A)
      (hgen : ∀ i ∈ K, Generated f S (y i)) (hbase : ∀ i ∉ K, y i ∈ S) :
      Generated f S (g.2 y) := by
    induction K using Finset.induction_on generalizing y with
    | empty => exact .base (hg y (fun i => hbase i (by simp)))
    | @insert i K hi ih =>
      have extend (a : A) (ha : Generated f S a) : Generated f S (g.2 (Function.update y i a)) := by
        induction ha with
        | base ha =>
          apply ih
          · intro j hj
            rw [Function.update_of_ne (by aesop : j ≠ i)]
            exact hgen j (Finset.mem_insert_of_mem hj)
          · intro j hj
            by_cases he : j = i
            · simpa [he] using ha
            · rw [Function.update_of_ne he]
              exact hbase j (by simp [he,hj])
        | step x _ hx =>
          rw [hd]
          exact Generated.step _ hx
      simpa using extend (y i) (hgen i (by simp))
  intro y hy
  exact partialResult Finset.univ y (fun i _ => hy i) (by simp)
lemma remain {A : Type*} (g : Operation A) (ops : List (Operation A)) (S : Set A)
    (hg : ClosedUnder g S) (hd : ∀ f ∈ ops, Distributes f g) :
    ClosedUnder g (ops.foldl (fun T f => closure f T) S) := by
  induction ops generalizing S with
  | nil => exact hg
  | cons f fs ih =>
    apply ih _ (preserve f g _ (hd f (by simp)) hg) (fun q hq => hd q (by simp [hq]))
end OMA.X_mo_298971

open OMA.S_mo_298971 OMA.X_mo_298971 in
theorem OMA.solution : type_of% @OMA.S_mo_298971.main := by
  refine ⟨preserve, ?_⟩
  intro A fs S hp
  induction fs generalizing S with
  | nil => simp
  | cons f fs ih =>
    obtain ⟨hd,ht⟩ := List.pairwise_cons.mp hp
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · apply remain _ _ _ (fun x hx => Generated.step x hx) hd
    · exact ih (closure f S) ht g hg
