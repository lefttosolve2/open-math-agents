import OMAStatements.S_mo_368779
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-368779`: Soundness and optimality of exact reachability graph search

1. For any list `l : List α` containing every element of `α`, every `S : Finset α` appears in
   `l.sublists.map List.toFinset` (witnessed by `l.filter (fun x => decide (x ∈ S))`).
2. Consequently, `reach E a b = true ↔ Path E a b`: forward by evaluating the test on the
   successor-closed finset `{x | Path E a x}`, and backward by induction on
   `Relation.ReflTransGen`.
3. Applying (1) to `(List.finRange n).product (List.finRange n)` shows
   `E ∈ candidates A B N ↔ Feasible A B N E`, and (2) gives `score E = interactions E`.
4. Finally, `List.argmax_eq_none`, `List.argmax_mem`, and `List.le_of_mem_argmax` yield both
   the infeasibility characterization and optimality of any graph returned by `best A B N`.
-/

open OMA.S_mo_368779

private lemma mem_sublists_map_toFinset {α : Type*} [DecidableEq α] {l : List α}
    (hl : ∀ x : α, x ∈ l) (S : Finset α) :
    S ∈ l.sublists.map List.toFinset := by
  refine List.mem_map.mpr ⟨l.filter (fun x => decide (x ∈ S)),
    List.mem_sublists.mpr List.filter_sublist, ?_⟩
  ext x
  simp [hl x]

private lemma reach_eq_true_iff_path {n : ℕ} (E : Edges n) (a b : Fin n) :
    reach E a b = true ↔ Path E a b := by
  constructor
  · intro hreach
    classical
    let S : Finset (Fin n) := Finset.univ.filter (fun x => Path E a x)
    have hSmem : S ∈ (List.finRange n).sublists.map List.toFinset :=
      mem_sublists_map_toFinset List.mem_finRange S
    dsimp only [reach] at hreach
    have hdec := (List.all_eq_true.mp hreach) S hSmem
    rw [decide_eq_true_eq] at hdec
    have haS : a ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Relation.ReflTransGen.refl
    have hclosed : ∀ x y : Fin n, x ∈ S → (x, y) ∈ E → y ∈ S := by
      intro x y hx hxy
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact Relation.ReflTransGen.tail hx hxy
    have hbS : b ∈ S := hdec ⟨haS, hclosed⟩
    exact (Finset.mem_filter.mp hbS).2
  · intro hp
    dsimp only [reach]
    rw [List.all_eq_true]
    intro S _
    rw [decide_eq_true_eq]
    rintro ⟨haS, hclosed⟩
    induction hp with
    | refl => exact haS
    | tail _ hstep ih => exact hclosed _ _ ih hstep

private lemma reach_eq_false_iff_not_path {n : ℕ} (E : Edges n) (a b : Fin n) :
    reach E a b = false ↔ ¬ Path E a b := by
  rw [Bool.eq_false_iff, ne_eq, reach_eq_true_iff_path]

private lemma mem_candidates_iff {n : ℕ} (A B : Finset (Fin n)) (N : ℕ) (E : Edges n) :
    E ∈ candidates A B N ↔ Feasible A B N E := by
  dsimp only [candidates, Feasible]
  rw [List.mem_filter, decide_eq_true_eq]
  have hmem : E ∈ ((List.finRange n).product (List.finRange n)).sublists.map List.toFinset :=
    mem_sublists_map_toFinset
      (fun p => List.mem_product.mpr ⟨List.mem_finRange p.1, List.mem_finRange p.2⟩) E
  simp only [hmem, true_and, reach_eq_true_iff_path, reach_eq_false_iff_not_path]

private lemma score_eq_interactions {n : ℕ} (E : Edges n) :
    score E = interactions E := by
  dsimp only [score, interactions]
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
    reach_eq_true_iff_path]

theorem OMA.solution : type_of% @OMA.S_mo_368779.main := by
  intro n N A B _ _ _ _
  constructor
  · dsimp only [best]
    rw [List.argmax_eq_none, List.eq_nil_iff_forall_not_mem]
    simp only [mem_candidates_iff, not_exists]
  · intro E hE
    refine ⟨(mem_candidates_iff A B N E).mp (List.argmax_mem hE), fun F hF => ?_⟩
    rw [← score_eq_interactions F, ← score_eq_interactions E]
    exact List.le_of_mem_argmax ((mem_candidates_iff A B N F).mpr hF) hE
