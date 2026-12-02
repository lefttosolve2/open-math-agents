import OMAStatements.S_mo_368779

namespace OMA.X_mo_368779
open OMA.S_mo_368779
lemma allsets {α : Type*} [DecidableEq α] (l : List α) (hl : ∀ x, x ∈ l) (S : Finset α) :
    S ∈ l.sublists.map List.toFinset := by
  refine List.mem_map.mpr ⟨l.filter (· ∈ S), List.mem_sublists.mpr List.filter_sublist, ?_⟩
  ext x
  simp [hl]
lemma path_iff {n} (E : Edges n) (a b : Fin n) : reach E a b = true ↔ Path E a b := by
  classical
  simp only [reach,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    let S := Finset.univ.filter (Path E a)
    have hs (x) : x ∈ S ↔ Path E a x := by simp [S]
    apply (hs b).mp
    apply h S (allsets _ (by simp) S)
    exact ⟨(hs a).mpr .refl,fun x y hx hy => (hs y).mpr ((hs x).mp hx |>.tail hy)⟩
  · intro h S _ hS
    induction h with
    | refl => exact hS.1
    | tail h e ih => exact hS.2 _ _ ih e
lemma candidate {n} (A B : Finset (Fin n)) (N : ℕ) (E : Edges n) :
    E ∈ candidates A B N ↔ Feasible A B N E := by
  have he := allsets ((List.finRange n).product (List.finRange n)) (by simp) E
  simp [candidates,he,Feasible,← Bool.not_eq_true,path_iff]
lemma value {n} (E : Edges n) : score E = interactions E := by
  classical
  unfold interactions score
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [path_iff]
end OMA.X_mo_368779
open OMA.S_mo_368779 OMA.X_mo_368779 in
theorem OMA.solution : type_of% @OMA.S_mo_368779.main := by
  intro n N A B _ _ _ _
  constructor
  · rw [best,List.argmax_eq_none,List.eq_nil_iff_forall_not_mem]
    simp [candidate]
  · intro E hE
    exact ⟨(candidate _ _ _ _).mp (List.argmax_mem hE),fun F hF => by
      simpa only [← value] using (List.le_of_mem_argmax ((candidate _ _ _ _).mpr hF) hE)⟩
