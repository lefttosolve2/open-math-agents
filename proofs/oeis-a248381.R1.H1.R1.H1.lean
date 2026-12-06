import OMAReductions.R_oeis_a248381_R1_H1_R1

namespace A248381Prefix

open OMA.S_oeis_a248381

private def admissible (L : List ℕ) (m : ℕ) : Prop :=
  2 ≤ m ∧ m ∉ L ∧ ∀ j : Fin L.length,
    L.length + 1 ≤ 2 * (j.val + 1) → Nat.Coprime m (L.getD j.val 0)

private instance (L : List ℕ) (m : ℕ) : Decidable (admissible L m) := by
  unfold admissible
  infer_instance

private theorem next_eq {L : List ℕ} {m : ℕ} (h : admissible L m)
    (hmin : ∀ r : Fin m, ¬ admissible L r.val) : next L = m := by
  let S : Set ℕ := {x : ℕ | 2 ≤ x ∧ x ∉ L ∧
    ∀ j : ℕ, j < L.length → L.length + 1 ≤ 2 * (j + 1) → Nat.Coprime x (L.getD j 0)}
  have hmem : m ∈ S := ⟨h.1, h.2.1, fun j hj => h.2.2 ⟨j, hj⟩⟩
  have hnext : next L ∈ S := Nat.sInf_mem ⟨m, hmem⟩
  have hn : admissible L (next L) :=
    ⟨hnext.1, hnext.2.1, fun j => hnext.2.2 j.val j.isLt⟩
  refine le_antisymm (Nat.sInf_le hmem) ?_
  by_contra! hlt
  exact hmin ⟨next L, hlt⟩ hn

private theorem prefix0 : terms 0 = [2] := rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem prefix1 : terms 1 = [2, 3] := by
  rw [terms, prefix0,
    next_eq (L := [2]) (m := 3) (by decide) (by decide)]
  rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem prefix2 : terms 2 = [2, 3, 4] := by
  rw [terms, prefix1,
    next_eq (L := [2, 3]) (m := 4) (by decide) (by decide)]
  rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem prefix3 : terms 3 = [2, 3, 4, 5] := by
  rw [terms, prefix2,
    next_eq (L := [2, 3, 4]) (m := 5) (by decide) (by decide)]
  rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem prefix4 : terms 4 = [2, 3, 4, 5, 7] := by
  rw [terms, prefix3,
    next_eq (L := [2, 3, 4, 5]) (m := 7) (by decide) (by decide)]
  rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem prefix5 : terms 5 = [2, 3, 4, 5, 7, 9] := by
  rw [terms, prefix4,
    next_eq (L := [2, 3, 4, 5, 7]) (m := 9) (by decide) (by decide)]
  rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem prefix6 : terms 6 = [2, 3, 4, 5, 7, 9, 8] := by
  rw [terms, prefix5,
    next_eq (L := [2, 3, 4, 5, 7, 9]) (m := 8) (by decide) (by decide)]
  rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem prefix7 : terms 7 = [2, 3, 4, 5, 7, 9, 8, 11] := by
  rw [terms, prefix6,
    next_eq (L := [2, 3, 4, 5, 7, 9, 8]) (m := 11) (by decide) (by decide)]
  rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem prefix8 : terms 8 = [2, 3, 4, 5, 7, 9, 8, 11, 13] := by
  rw [terms, prefix7,
    next_eq (L := [2, 3, 4, 5, 7, 9, 8, 11]) (m := 13) (by decide) (by decide)]
  rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem prefix9 : terms 9 = [2, 3, 4, 5, 7, 9, 8, 11, 13, 17] := by
  rw [terms, prefix8,
    next_eq (L := [2, 3, 4, 5, 7, 9, 8, 11, 13]) (m := 17) (by decide) (by decide)]
  rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem prefix10 : terms 10 = [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19] := by
  rw [terms, prefix9,
    next_eq (L := [2, 3, 4, 5, 7, 9, 8, 11, 13, 17]) (m := 19) (by decide) (by decide)]
  rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem prefix11 : terms 11 = [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19, 23] := by
  rw [terms, prefix10,
    next_eq (L := [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19]) (m := 23) (by decide) (by decide)]
  rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem prefix12 : terms 12 = [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19, 23, 15] := by
  rw [terms, prefix11,
    next_eq (L := [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19, 23]) (m := 15) (by decide) (by decide)]
  rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem prefix13 : terms 13 = [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19, 23, 15, 29] := by
  rw [terms, prefix12,
    next_eq (L := [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19, 23, 15]) (m := 29) (by decide) (by decide)]
  rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem prefix14 : terms 14 = [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19, 23, 15, 29, 14] := by
  rw [terms, prefix13,
    next_eq (L := [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19, 23, 15, 29]) (m := 14) (by decide) (by decide)]
  rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem prefix15 : terms 15 = [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19, 23, 15, 29, 14, 31] := by
  rw [terms, prefix14,
    next_eq (L := [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19, 23, 15, 29, 14]) (m := 31) (by decide) (by decide)]
  rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem prefix16 : terms 16 = [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19, 23, 15, 29, 14, 31, 37] := by
  rw [terms, prefix15,
    next_eq (L := [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19, 23, 15, 29, 14, 31]) (m := 37) (by decide) (by decide)]
  rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem prefix17 : terms 17 = [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19, 23, 15, 29, 14, 31, 37, 41] := by
  rw [terms, prefix16,
    next_eq (L := [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19, 23, 15, 29, 14, 31, 37]) (m := 41) (by decide) (by decide)]
  rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem prefix18 : terms 18 = [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19, 23, 15, 29, 14, 31, 37, 41, 43] := by
  rw [terms, prefix17,
    next_eq (L := [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19, 23, 15, 29, 14, 31, 37, 41]) (m := 43) (by decide) (by decide)]
  rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem prefix19 : terms 19 = [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19, 23, 15, 29, 14, 31, 37, 41, 43, 47] := by
  rw [terms, prefix18,
    next_eq (L := [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19, 23, 15, 29, 14, 31, 37, 41, 43]) (m := 47) (by decide) (by decide)]
  rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem prefix20 : terms 20 = [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19, 23, 15, 29, 14, 31, 37, 41, 43, 47, 53] := by
  rw [terms, prefix19,
    next_eq (L := [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19, 23, 15, 29, 14, 31, 37, 41, 43, 47]) (m := 53) (by decide) (by decide)]
  rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem prefix21 : terms 21 = [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19, 23, 15, 29, 14, 31, 37, 41, 43, 47, 53, 59] := by
  rw [terms, prefix20,
    next_eq (L := [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19, 23, 15, 29, 14, 31, 37, 41, 43, 47, 53]) (m := 59) (by decide) (by decide)]
  rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem prefix22 : terms 22 = [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19, 23, 15, 29, 14, 31, 37, 41, 43, 47, 53, 59, 61] := by
  rw [terms, prefix21,
    next_eq (L := [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19, 23, 15, 29, 14, 31, 37, 41, 43, 47, 53, 59]) (m := 61) (by decide) (by decide)]
  rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem prefix23 : terms 23 = [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19, 23, 15, 29, 14, 31, 37, 41, 43, 47, 53, 59, 61, 67] := by
  rw [terms, prefix22,
    next_eq (L := [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19, 23, 15, 29, 14, 31, 37, 41, 43, 47, 53, 59, 61]) (m := 67) (by decide) (by decide)]
  rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem prefix24 : terms 24 = [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19, 23, 15, 29, 14, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71] := by
  rw [terms, prefix23,
    next_eq (L := [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19, 23, 15, 29, 14, 31, 37, 41, 43, 47, 53, 59, 61, 67]) (m := 71) (by decide) (by decide)]
  rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem prefix25 : terms 25 = [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19, 23, 15, 29, 14, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73] := by
  rw [terms, prefix24,
    next_eq (L := [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19, 23, 15, 29, 14, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]) (m := 73) (by decide) (by decide)]
  rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem prefix26 : terms 26 = [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19, 23, 15, 29, 14, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 25] := by
  rw [terms, prefix25,
    next_eq (L := [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19, 23, 15, 29, 14, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]) (m := 25) (by decide) (by decide)]
  rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem prefix27 : terms 27 = [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19, 23, 15, 29, 14, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 25, 27] := by
  rw [terms, prefix26,
    next_eq (L := [2, 3, 4, 5, 7, 9, 8, 11, 13, 17, 19, 23, 15, 29, 14, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 25]) (m := 27) (by decide) (by decide)]
  rfl

theorem base : OMA.R_oeis_a248381_R1_H1_R1.H1 := by
  change 3 ∣ (terms 27).getLastD 0
  rw [prefix27]
  decide

end A248381Prefix

theorem OMA.solution : OMA.R_oeis_a248381_R1_H1_R1.H1 := A248381Prefix.base
