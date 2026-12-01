import OMAStatements.S_arxiv_1902_10378
import Mathlib

namespace OMA.PEndpoints

open OMA.S_arxiv_1902_10378

theorem colorCount_eq {k : ℕ} {Arc Endpoint : Type*} [Fintype Endpoint]
    (T : EndpointData k Arc Endpoint) (s : Bool) :
    colorCount T s = (Finset.univ.filter fun e : Endpoint => (T.ends.symm e).2 = s).card := by
  classical
  unfold colorCount
  rw [Finset.card_eq_sum_card_fiberwise (f := T.boundary) (t := Finset.univ) (by simp)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.filter_filter]

theorem card_true_eq_false {k : ℕ} {Arc Endpoint : Type*} [Fintype Endpoint]
    (T : EndpointData k Arc Endpoint) :
    (Finset.univ.filter fun e : Endpoint => (T.ends.symm e).2 = true).card =
      (Finset.univ.filter fun e : Endpoint => (T.ends.symm e).2 = false).card := by
  let σ : Endpoint → Endpoint := fun e => T.ends ((T.ends.symm e).1, !(T.ends.symm e).2)
  have hσ : ∀ e, (T.ends.symm (σ e)).2 = !(T.ends.symm e).2 := by
    intro e
    simp [σ]
  have hσσ : ∀ e, σ (σ e) = e := by
    intro e
    simp [σ]
  apply Finset.card_nbij' σ σ
  · intro a ha
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
    rw [hσ, ha]
    rfl
  · intro a ha
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
    rw [hσ, ha]
    rfl
  · intro a _
    exact hσσ a
  · intro a _
    exact hσσ a

end OMA.PEndpoints

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_10378.main := by
  intro k Arc Endpoint _ T
  rw [OMA.PEndpoints.colorCount_eq, OMA.PEndpoints.colorCount_eq]
  exact OMA.PEndpoints.card_true_eq_false T
