import OMAStatements.S_mo_475389
import Mathlib.Tactic

namespace OMA.P_mo_475389

open OMA.S_mo_475389

private def arrInt (l : Words) (m : Fin 256) : Int :=
  (l.map fun p => if p.1 = m.val then p.2 else 0).sum

private lemma arr_eq_cast (l : Words) (m : Fin 256) : arr l m = (arrInt l m : ℝ) := rfl

private lemma arrInt_cons (p : Nat × Int) (l : Words) (m : Fin 256) :
    arrInt (p :: l) m = (if p.1 = m.val then p.2 else 0) + arrInt l m := rfl

private lemma arrInt_scaleW (c : Int) (l : Words) (m : Fin 256) :
    arrInt (scaleW c l) m = c * arrInt l m := by
  induction l with
  | nil => simp [arrInt, scaleW]
  | cons p ps ih =>
    simp only [scaleW, List.map_cons, arrInt_cons] at ih ⊢
    rw [ih]
    split_ifs <;> ring

private lemma arrInt_insertW (p : Nat × Int) (l : Words) (m : Fin 256) :
    arrInt (insertW p l) m = (if p.1 = m.val then p.2 else 0) + arrInt l m := by
  induction l with
  | nil => simp [arrInt, insertW]
  | cons q qs ih =>
    simp only [insertW]
    by_cases hle : p.1 ≤ q.1
    · simp only [hle, ↓reduceIte, arrInt_cons]
    · simp only [hle, ↓reduceIte, arrInt_cons, ih]
      ring

private lemma arrInt_sortW (l : Words) (m : Fin 256) :
    arrInt (sortW l) m = arrInt l m := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [sortW, List.foldr_cons]
    rw [arrInt_insertW]
    change (if p.1 = m.val then p.2 else 0) + arrInt (sortW ps) m = _
    rw [ih]
    rfl

private def mergeAdj (cur : Nat × Int) : Words → Words
  | [] => if cur.2 = 0 then [] else [cur]
  | q :: rest =>
    if cur.1 = q.1 then mergeAdj (cur.1, cur.2 + q.2) rest
    else if cur.2 = 0 then mergeAdj q rest
    else cur :: mergeAdj q rest

private def mergeSorted : Words → Words
  | [] => []
  | p :: rest => mergeAdj p rest

private lemma arrInt_mergeAdj (cur : Nat × Int) (l : Words) (m : Fin 256) :
    arrInt (mergeAdj cur l) m = (if cur.1 = m.val then cur.2 else 0) + arrInt l m := by
  induction l generalizing cur with
  | nil =>
    simp only [mergeAdj]
    by_cases h0 : cur.2 = 0
    · simp [h0, arrInt]
    · simp [h0, arrInt]
  | cons q rest ih =>
    simp only [mergeAdj]
    by_cases h1 : cur.1 = q.1
    · simp only [h1, ↓reduceIte, ih, arrInt_cons]
      split_ifs <;> ring
    · simp only [h1, ↓reduceIte]
      by_cases h2 : cur.2 = 0
      · simp only [h2, ↓reduceIte, ih, arrInt_cons]
        split_ifs <;> ring
      · simp only [h2, ↓reduceIte, arrInt_cons, ih]

private lemma arrInt_mergeSorted (l : Words) (m : Fin 256) :
    arrInt (mergeSorted l) m = arrInt l m := by
  cases l with
  | nil => rfl
  | cons p rest => exact arrInt_mergeAdj p rest m

private def canon (l : Words) : Words := mergeSorted (sortW l)

private lemma arrInt_canon (l : Words) (m : Fin 256) : arrInt (canon l) m = arrInt l m := by
  rw [canon, arrInt_mergeSorted, arrInt_sortW]

private lemma arr_eq_of_canon {l₁ l₂ : Words} (h : canon l₁ = canon l₂) : arr l₁ = arr l₂ := by
  ext m
  rw [arr_eq_cast, arr_eq_cast, ← arrInt_canon l₁ m, ← arrInt_canon l₂ m, h]

private lemma arr_eq_neg_of_canon {l₁ l₂ : Words} (h : canon l₁ = scaleW (-1) (canon l₂)) :
    arr l₁ = -arr l₂ := by
  ext m
  rw [Pi.neg_apply, arr_eq_cast, arr_eq_cast, ← arrInt_canon l₁ m, ← arrInt_canon l₂ m, h,
    arrInt_scaleW]
  simp

private def matchGen (w : Words) : Bool :=
  generators.any fun g => decide (canon w = canon g) || decide (canon w = scaleW (-1) (canon g))

private lemma all_rot_match :
    (List.finRange 8).all (fun i => (List.finRange 8).all (fun j =>
      !(i < j) || matchGen (rot i j))) = true := by
  decide

private def matchRot (g : Words) : Bool :=
  (List.finRange 8).any fun j =>
    decide ((0 : Fin 8) < j) &&
      (decide (canon g = canon (rot 0 j)) || decide (canon g = scaleW (-1) (canon (rot 0 j))))

private lemma all_gen_match : generators.all matchRot = true := by
  decide

lemma main_proof : type_of% @OMA.S_mo_475389.main := by
  apply le_antisymm
  · rw [seven, Submodule.span_le]
    rintro v ⟨i, j, hij, rfl⟩
    have h1 := List.all_eq_true.mp all_rot_match i (List.mem_finRange i)
    have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, hij,
      not_true_eq_false, false_or] at h2
    unfold matchGen at h2
    obtain ⟨g, hg, hmatch⟩ := List.any_eq_true.mp h2
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hmatch
    have hgmem : arr g ∈ Submodule.span ℝ (arr '' {l | l ∈ generators}) :=
      Submodule.subset_span ⟨g, hg, rfl⟩
    rcases hmatch with heq | hneg
    · rw [arr_eq_of_canon heq]; exact hgmem
    · rw [arr_eq_neg_of_canon hneg]; exact Submodule.neg_mem _ hgmem
  · rw [Submodule.span_le]
    rintro v ⟨g, hg, rfl⟩
    have h1 := List.all_eq_true.mp all_gen_match g hg
    unfold matchRot at h1
    obtain ⟨j, _, hmatch⟩ := List.any_eq_true.mp h1
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hmatch
    obtain ⟨hj, hrel⟩ := hmatch
    have hrmem : arr (rot 0 j) ∈ seven :=
      Submodule.subset_span ⟨0, j, hj, rfl⟩
    rcases hrel with heq | hneg
    · rw [arr_eq_of_canon heq]; exact hrmem
    · rw [arr_eq_neg_of_canon hneg]; exact Submodule.neg_mem _ hrmem

end OMA.P_mo_475389

theorem OMA.solution : type_of% @OMA.S_mo_475389.main :=
  OMA.P_mo_475389.main_proof
