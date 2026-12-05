import OMAStatements.S_arxiv_2409_02801
import Mathlib

open OMA.S_arxiv_2409_02801

namespace OMA.Aux2409

def le' (x y : Node) : Bool := x.col < y.col || (x.col == y.col && y.row ≤ x.row)

def raw (n i j k : Nat) (p : Partition) : List Node :=
  (List.range (p.length + 1)).flatMap fun row =>
    [true, false].filterMap fun add =>
      let length := p[row]?.getD 0
      let col := if add then length + 1 else length
      if col != 0 && residue n i (row + 1) col == j &&
          valid (2*n+1) i (change p row add) then some ⟨k, row, col, add⟩
      else none

theorem nodes_def (n i j k : Nat) (p : Partition) :
    nodes n i j k p = (raw n i j k p).mergeSort le' := rfl

theorem raw_mem {n i j k : Nat} {p : Partition} {a : Node} (h : a ∈ raw n i j k p) :
    a.part = k ∧ a.col = (if a.add then p[a.row]?.getD 0 + 1 else p[a.row]?.getD 0) := by
  unfold raw at h
  rw [List.mem_flatMap] at h
  obtain ⟨row, -, h⟩ := h
  rw [List.mem_filterMap] at h
  obtain ⟨add, -, h⟩ := h
  cases add
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
      simp
    · cases h
  · simp only [↓reduceIte] at h
    split at h
    · cases h
      simp
    · cases h

theorem le_trans' (a b c : Node) (h1 : le' a b = true) (h2 : le' b c = true) : le' a c = true := by
  simp only [le', Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
  omega

theorem le_total' (a b : Node) : (le' a b || le' b a) = true := by
  simp only [le', Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

theorem sort_eq (L : List Node)
    (h : ∀ a b, a ∈ L → b ∈ L → le' a b = true → le' b a = true → a = b) :
    L.mergeSort le' = L.insertionSort (fun a b => le' a b = true) := by
  have : Std.Total (fun a b : Node => le' a b = true) :=
    ⟨fun a b => by simpa using le_total' a b⟩
  have : IsTrans Node (fun a b : Node => le' a b = true) := ⟨le_trans'⟩
  have hp : (L.mergeSort le').Perm (L.insertionSort (fun a b => le' a b = true)) :=
    (List.mergeSort_perm L le').trans (List.perm_insertionSort _ L).symm
  have h1 : (L.mergeSort le').Pairwise (fun a b => le' a b = true) :=
    List.pairwise_mergeSort le_trans' le_total' L
  have h2 := List.pairwise_insertionSort (fun a b : Node => le' a b = true) L
  refine List.Perm.eq_of_pairwise ?_ h1 h2 hp
  intro a b ha hb hab hba
  exact h a b ((List.mergeSort_perm L le').mem_iff.mp ha)
    ((List.perm_insertionSort _ L).mem_iff.mp hb) hab hba

theorem nodes_eq (n i j k : Nat) (p : Partition) :
    nodes n i j k p = (raw n i j k p).insertionSort (fun a b => le' a b = true) := by
  rw [nodes_def]
  apply sort_eq
  intro a b ha hb hab hba
  obtain ⟨ha1, ha2⟩ := raw_mem ha
  obtain ⟨hb1, hb2⟩ := raw_mem hb
  simp only [le', Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hab hba
  have hr : a.row = b.row := by omega
  have hc : a.col = b.col := by omega
  obtain ⟨ap, ar, ac, aa⟩ := a
  obtain ⟨bp, br, bc, ba⟩ := b
  simp only at ha1 ha2 hb1 hb2 hr hc
  subst hr hc ha1 hb1
  have hadd : aa = ba := by
    cases aa <;> cases ba <;> simp at ha2 hb2 <;> first | rfl | omega
  subst hadd
  rfl

theorem key : (spinWord 1 [0,0] [0,0,1,0]).isSome = false := by
  delta spinWord completeSignature doubleZero
  simp only [nodes_eq]
  decide +kernel

theorem key2 : (crystalWord 1 [0,0] [0,0,1,0]).isSome = true := by
  decide +kernel

end OMA.Aux2409

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2409_02801.main) := by
  intro h
  have hv : validWord 1 [0, 0, 1, 0] := by
    unfold validWord
    decide
  have h1 := (h 1 (by norm_num) [0, 0] (by simp) (by simp) (by simp)).1 [0, 0, 1, 0] hv
  rw [OMA.Aux2409.key, OMA.Aux2409.key2] at h1
  exact Bool.false_ne_true h1
