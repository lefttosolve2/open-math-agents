import OMAStatements.S_oeis_a334745
import Mathlib.Tactic

namespace OMA.P_oeis_a334745
open OMA.S_oeis_a334745

private lemma offR (r : ℕ) (u v : ℤ) (h : u.natAbs + v.natAbs ≠ r) : wave r u v = 0 := by
  cases r with
  | zero =>
    have : ¬ (u = 0 ∧ v = 0) := by rintro ⟨rfl, rfl⟩; exact h rfl
    simp [wave, this]
  | succ r => simp [wave, h]

private lemma rot (r : ℕ) (u v : ℤ) : wave r v (-u) = wave r u v := by
  induction r generalizing u v with
  | zero => simp [wave, and_comm]
  | succ r ih =>
    simp only [wave, Int.natAbs_neg, Nat.add_comm v.natAbs u.natAbs]
    split
    · rw [show -u-1 = -(u+1) by omega, show -u+1 = -(u-1) by omega, ih u (v-1), ih u (v+1), ih (u+1) v, ih (u-1) v]; omega
    · rfl

private lemma quad (r u v : ℕ) (h : u+v = r) : wave r u v = r.choose u := by
  induction r generalizing u v with
  | zero =>
    obtain rfl : u = 0 := by omega
    obtain rfl : v = 0 := by omega
    decide
  | succ r ih =>
    have axis : wave (r+1) (r+1 : ℕ) 0 = 1 := by
      have a := ih r 0 (by omega)
      have b := offR r ((r+2 : ℕ) : ℤ) 0 (by change r+2+0 ≠ r; omega)
      have c := offR r ((r+1 : ℕ) : ℤ) (-1) (by change r+1+1 ≠ r; omega)
      have d := offR r ((r+1 : ℕ) : ℤ) 1 (by change r+1+1 ≠ r; omega)
      simp only [Nat.cast_zero, Nat.choose_self] at a
      rw [wave, if_pos (by change r+1+0 = r+1; omega),
        show ((r+1 : ℕ) : ℤ)-1 = (r : ℤ) by omega, show ((r+1 : ℕ) : ℤ)+1 = ((r+2 : ℕ) : ℤ) by omega, a, b]
      change 1+0+wave r _ (-1)+wave r _ 1 = 1; rw [c, d]
    cases u with
    | zero =>
      obtain rfl : v = r+1 := by omega
      simpa only [Nat.cast_zero, Nat.choose_zero_right, neg_zero] using (rot (r+1) 0 (r+1 : ℕ)).symm.trans (by simpa only [neg_zero] using axis)
    | succ i => cases v with
      | zero =>
        obtain rfl : i = r := by omega
        simpa using axis
      | succ j =>
        have a := ih i (j+1) (by omega); have b := ih (i+1) j (by omega)
        have c := offR r ((i+2 : ℕ) : ℤ) (j+1 : ℕ) (by change i+2+(j+1) ≠ r; omega)
        have d := offR r (i+1 : ℕ) ((j+2 : ℕ) : ℤ) (by change i+1+(j+2) ≠ r; omega)
        rw [wave, if_pos (by exact h), Nat.choose_succ_succ,
          show ((i+1 : ℕ) : ℤ)-1 = (i : ℤ) by omega, show ((j+1 : ℕ) : ℤ)-1 = (j : ℤ) by omega,
          show ((i+1 : ℕ) : ℤ)+1 = ((i+2 : ℕ) : ℤ) by omega, show ((j+1 : ℕ) : ℤ)+1 = ((j+2 : ℕ) : ℤ) by omega, a, b, c, d]
        simp only [Nat.succ_eq_add_one, Nat.add_zero]

private def ER (r : ℕ) : Prop := ∀ j < r, table (2*r) j = r.choose j ∧ table (2*r) (r+j) = r.choose j

private lemma oL (r : ℕ) (he : ER r) (j : ℕ) (hj : j ≤ r) : table (2*r+1) j = r.choose j := by
  rw [table]
  by_cases hz : j = 0; · subst j; simp
  rw [if_neg hz, if_neg (by omega : j+1 ≠ 2*r+1), if_pos (by omega : (2*r+1)%2 = 1), if_pos (by omega : j ≤ (2*r+1)/2)]
  by_cases hlt : j < r; · exact (he j hlt).1
  obtain rfl : j = r := by omega
  simpa only [Nat.add_zero, Nat.choose_zero_right, Nat.choose_self] using (he 0 (by omega)).2

private lemma eN (r : ℕ) (he : ER r) : ER (r+1) := fun j hj => by
  have ent (i : ℕ) (hi : i = j ∨ i = r+1+j) : table (2*(r+1)) i = (r+1).choose j := by
    rw [show 2*(r+1) = (2*r+1)+1 by omega, table]
    simp only [if_neg (by omega : (2*r+1+1)%2 ≠ 1), show (2*r+1+1)/2 = r+1 by omega,
      show (if i < r+1 then i else i-(r+1)) = j by split <;> omega, show (2*r+1+1+1)/2 = r+1 by omega]
    split_ifs with hzero hend hk
    · obtain rfl : j = 0 := by omega
      simp
    · obtain rfl : j = r := by omega
      simp [Nat.choose_succ_self_right]
    · rw [hk, Nat.choose_zero_right]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [Nat.succ_sub_one, oL r he k (by omega), oL r he (k+1) (by omega)]; rfl
  exact ⟨ent j (Or.inl rfl), ent _ (Or.inr rfl)⟩

private lemma eR : ∀ r, ER r
  | 0 => fun _ hj => by omega
  | r+1 => eN r (eR r)

private lemma oR (r j : ℕ) (hj : 0 < j) (hr : j ≤ r) : table (2*r+1) (r+j) = (r+1).choose j := by
  rw [table]
  simp only [if_pos (by omega : (2*r+1)%2 = 1), show (2*r+1)/2 = r by omega, show (2*r+1+1)/2 = r+1 by omega,
    if_neg (show ¬r+j ≤ r by omega), if_neg (show r+j ≠ 0 by omega)]
  split_ifs with h
  · obtain rfl : j = r := by omega
    simp [Nat.choose_succ_self_right]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [show r+k.succ-1 = r+k by omega, (eR r k (by omega)).2, (eR r (k+1) (by omega)).2]; rfl

private def intr (r : ℕ) : List ℕ := (List.range r).map fun j => (r+1).choose (j+1)
private def blk (r : ℕ) : List ℕ := (List.range r).map (Nat.choose r)

private lemma blkS (r : ℕ) : blk (r+1) = 1 :: intr r := by
  simp [blk, List.range_succ_eq_map, intr, List.map_map, Function.comp_def]

private lemma rowE (r : ℕ) : (List.range (2*r)).map (table (2*r)) = blk r ++ blk r := by
  rw [show List.range (2*r) = List.range r ++ (List.range r).map (r+·) by simpa only [two_mul] using List.range_add (n := r) (m := r),
    List.map_append, List.map_map]
  exact congrArg₂ (· ++ ·) (List.map_congr_left fun j hj => (eR r j (List.mem_range.mp hj)).1)
    (List.map_congr_left fun j hj => (eR r j (List.mem_range.mp hj)).2)

private lemma rowO (r : ℕ) : (List.range (2*r+1)).map (table (2*r+1)) = (blk r ++ [1]) ++ intr r := by
  rw [show List.range (2*r+1) = List.range (r+1) ++ (List.range r).map (r+1+·) by
      convert List.range_add (n := r+1) (m := r) using 2; omega,
    List.map_append, List.map_map]
  congr 1
  · rw [List.range_succ, List.map_append, List.map_singleton, oL r (eR r) r (by omega), Nat.choose_self]
    exact congrArg (· ++ [1]) (List.map_congr_left fun j hj => oL r (eR r) j (by have := List.mem_range.mp hj; omega))
  · exact List.map_congr_left fun j hj => by
      have := List.mem_range.mp hj
      change table (2*r+1) (r+1+j) = (r+1).choose (j+1)
      rw [show r+1+j = r+(j+1) by omega]; exact oR _ _ (by omega) (by omega)

private lemma edge1 (r : ℕ) : edge (r+1) (wave (r+1)) = intr r ++ [1] := by
  unfold edge
  have ent : (List.range (r+1)).map (fun j => wave (r+1) (j+1 : ℕ) (r+1-(j+1) : ℕ)) = (List.range (r+1)).map (fun j => (r+1).choose (j+1)) :=
    List.map_congr_left fun j hj => quad _ _ _ (by have := List.mem_range.mp hj; omega)
  rw [ent, List.range_succ, List.map_append, List.map_singleton, Nat.choose_self]; rfl

private lemma rng (r : ℕ) : let side := intr r ++ [1]; spiral (r+1) = spiral r ++ side ++ side ++ side ++ side := by
  dsimp only; rw [spiral]
  have h1 (u v : ℤ) := rot (r+1) u v
  have h2 (u v : ℤ) : wave (r+1) (-u) (-v) = wave (r+1) u v := (h1 v (-u)).trans (h1 u v)
  have h3 (u v : ℤ) : wave (r+1) (-v) u = wave (r+1) u v := by simpa only [neg_neg] using (h1 (-u) (-v)).trans (h2 u v)
  simp only [h1, h3, edge1]

private lemma cmp (r : ℕ) : rows (2*r+1) = spiral r ++ intr r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [show 2*(r+1)+1 = ((2*r+1)+1)+1 by omega, rows, rows, ih,
      show 2*r+1+1 = 2*(r+1) by omega, rowE, rowO, rng, blkS]
    simp [List.append_assoc]

end OMA.P_oeis_a334745

theorem OMA.solution : type_of% @OMA.S_oeis_a334745.main := fun r => ⟨_, (OMA.P_oeis_a334745.cmp r).symm⟩
