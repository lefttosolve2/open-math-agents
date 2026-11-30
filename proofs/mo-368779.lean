import OMAStatements.S_mo_368779

open OMA.S_mo_368779

private theorem allSubsets {α : Type} [DecidableEq α] (l : List α)
    (h : ∀ a : α, a ∈ l) (S : Finset α) :
    S ∈ l.sublists.map List.toFinset := by
  have hs : (l.filter (· ∈ S)).Sublist l := List.filter_sublist
  refine List.mem_map.mpr ⟨_, List.mem_sublists.mpr hs, ?_⟩
  ext a
  simp [h]

private theorem reach_correct {n : ℕ} (E : Edges n) (a b : Fin n) :
    reach E a b = true ↔ Path E a b := by
  classical
  simp only [reach, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    let S : Finset (Fin n) := Finset.univ.filter (Path E a)
    have hS (v : Fin n) : v ∈ S ↔ Path E a v := by simp [S]
    apply (hS b).mp
    apply h S (allSubsets _ List.mem_finRange S)
    refine ⟨(hS a).mpr .refl, fun x y hx hxy => (hS y).mpr ?_⟩
    exact (hS x).mp hx |>.tail hxy
  · intro hab S _ hS
    induction hab with
    | refl => exact hS.1
    | tail _ hxy ih => exact hS.2 _ _ ih hxy

private theorem candidates_correct {n N : ℕ} {A B : Finset (Fin n)} {E : Edges n} :
    E ∈ candidates A B N ↔ Feasible A B N E := by
  have henumerate : E ∈ ((List.finRange n).product (List.finRange n)).sublists.map
      List.toFinset :=
    allSubsets _ (fun ⟨a, b⟩ => List.mem_product.mpr ⟨List.mem_finRange a, List.mem_finRange b⟩) E
  have hfalse (a b : Fin n) : reach E a b = false ↔ ¬ Path E a b := by
    rw [← reach_correct]
    cases reach E a b <;> simp
  simp [candidates, Feasible, henumerate, reach_correct, hfalse]

private theorem interactions_eq_score {n : ℕ} (E : Edges n) :
    interactions E = score E := by
  classical
  rw [interactions, score, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp [reach_correct]

theorem OMA.solution : type_of% @OMA.S_mo_368779.main := by
  intro n N A B _ _ _ _
  constructor
  · rw [best, List.argmax_eq_none]
    constructor
    · rintro h ⟨E, hE⟩
      have hmem := candidates_correct.mpr hE
      rw [h] at hmem
      exact List.not_mem_nil hmem
    · intro h
      cases hl : candidates A B N with
      | nil => rfl
      | cons E l =>
        exact (h ⟨E, candidates_correct.mp (hl ▸ List.mem_cons_self)⟩).elim
  · intro E hE
    refine ⟨candidates_correct.mp (List.argmax_mem hE), fun F hF => ?_⟩
    rw [interactions_eq_score, interactions_eq_score]
    exact List.le_of_mem_argmax (candidates_correct.mpr hF) hE
