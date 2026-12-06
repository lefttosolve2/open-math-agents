import OMAStatements.S_mo_315352
import Mathlib

namespace OMA.P_mo_315352

open OMA.S_mo_315352

lemma bySum_cons (a : ℤ) (xs : List ℤ) : bySum (a :: xs) =
    (bySum xs).merge ((bySum xs).map fun p => (a + p.1, a :: p.2)) (fun u v => decide (u.1 ≤ v.1)) := by
  rfl

lemma bySum_perm (xs : List ℤ) : ((bySum xs).map Prod.snd).Perm xs.sublists' := by
  induction xs with
  | nil => simp [bySum]
  | cons a xs ih =>
    rw [bySum_cons, List.sublists'_cons]
    refine ((List.merge_perm_append _).map Prod.snd).trans ?_
    rw [List.map_append, List.map_map]
    refine ih.append ?_
    have : (Prod.snd ∘ fun p : ℤ × List ℤ => (a + p.1, a :: p.2)) = (List.cons a) ∘ Prod.snd := rfl
    rw [this, ← List.map_map]
    exact ih.map _

lemma bySum_sum (xs : List ℤ) : ∀ p ∈ bySum xs, p.1 = p.2.sum := by
  induction xs with
  | nil => intro p hp; simp [bySum] at hp; subst hp; rfl
  | cons a xs ih =>
    intro p hp
    rw [bySum_cons, List.mem_merge] at hp
    rcases hp with hp | hp
    · exact ih p hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      simp [ih q hq]

lemma bySum_sorted (xs : List ℤ) : (bySum xs).Pairwise (fun u v => decide (u.1 ≤ v.1) = true) := by
  induction xs with
  | nil => simp [bySum]
  | cons a xs ih =>
    rw [bySum_cons]
    apply List.pairwise_merge
    · intro x y z hxy hyz; simp only [decide_eq_true_eq] at *; exact le_trans hxy hyz
    · intro x y; simpa using le_total x.1 y.1
    · exact ih
    · rw [List.pairwise_map]
      exact ih.imp fun h => by simpa using h

end OMA.P_mo_315352

open OMA.P_mo_315352 in
theorem OMA.solution : type_of% @OMA.S_mo_315352.main := by
  intro xs
  refine ⟨?_, ?_⟩
  · unfold OMA.S_mo_315352.selections
    exact ((bySum_perm xs).filter _).trans ((List.sublists_perm_sublists' xs).symm.filter _)
  · unfold OMA.S_mo_315352.selections
    apply List.Pairwise.filter
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (bySum_sorted xs)
    intro u v hu hv h
    rw [← bySum_sum xs u hu, ← bySum_sum xs v hv]
    simpa using h
