import OMAStatements.S_mo_503509
import Mathlib.Data.List.FinRange

open OMA.S_mo_503509

-- Crux: for the candidate p4 (constant coefficient one on comparable pairs
-- and linear coefficient one on the six listed pairs), prove
-- ∀ (y w : Perm 4), bruhatLt y w = true → ∀ (k : Nat), k ≤ 6 →
--   polySub (polyRev (invLen w - invLen y) (p4 y w)) (p4 y w) k =
--     klRhs 4 p4 y w k.

namespace OMA

local instance permDecidableEq (n : Nat) : DecidableEq (Perm n) := Perm.decEq n

private theorem lt_length {n : Nat} {y w : Perm n}
    (h : bruhatLt y w = true) : invLen y < invLen w := by
  simp [bruhatLt] at h
  exact h.2

private theorem low_coefficient {n : Nat} {P : Perm n → Perm n → Poly}
    (hP : IsKLFamily n P) {y w : Perm n} (h : bruhatLt y w = true)
    {k : Nat} (hk : 2 * k < invLen w - invLen y) :
    P y w k = -klRhs n P y w k := by
  have hz := hP.deg_bound y w h (invLen w - invLen y - k) (by omega)
  have hbar := hP.bar_inv y w h k
  simp only [polySub, polyRev, if_pos (show k ≤ invLen w - invLen y by omega),
    hz, Int.zero_sub] at hbar
  omega

private theorem unique_coefficients {n : Nat} {P Q : Perm n → Perm n → Poly}
    (hP : IsKLFamily n P) (hQ : IsKLFamily n Q) (w : Perm n) :
    ∀ (d : Nat) (y : Perm n), invLen w - invLen y = d →
      bruhatLt y w = true → ∀ k : Nat, P y w k = Q y w k := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro y hd h k
    by_cases hk : d ≤ 2 * k
    · rw [hP.deg_bound y w h k (hd.trans_le hk),
        hQ.deg_bound y w h k (hd.trans_le hk)]
    · rw [low_coefficient hP h (by omega), low_coefficient hQ h (by omega)]
      congr 1
      unfold klRhs
      apply congrArg listIntSum
      apply List.map_congr_left
      intro z _
      by_cases hyz : bruhatLt y z = true
      · by_cases hzw : z = w
        · subst z
          rw [show P w w = Q w w from funext fun j => (hP.diag w j).trans (hQ.diag w j).symm]
        · by_cases hlt : bruhatLt z w = true
          · have hlen₁ := lt_length hyz
            have hlen₂ := lt_length hlt
            rw [show P z w = Q z w from funext
              (ih (invLen w - invLen z) (by omega) z rfl hlt)]
          · simp [hzw, hyz, Bool.eq_false_iff.mpr hlt]
      · simp [Bool.eq_false_iff.mpr hyz]

private def exceptional (y w : Perm 4) : Prop :=
  (y = perm1324 ∧ w = perm3412) ∨
  (y = perm2143 ∧ w = perm4231) ∨
  (y = perm1234 ∧ w = perm3412) ∨
  (y = perm1243 ∧ w = perm4231) ∨
  (y = perm2134 ∧ w = perm4231) ∨
  (y = perm1234 ∧ w = perm4231)

private instance exceptionalDecidable (y w : Perm 4) : Decidable (exceptional y w) := by
  unfold exceptional
  infer_instance

private def smallPoly {n : Nat} (extra : Perm n → Perm n → Bool)
    (y w : Perm n) (k : Nat) : Int :=
  if bruhatLe y w && (decide (k = 0) || (decide (k = 1) && extra y w)) then 1 else 0

private def p3 : Perm 3 → Perm 3 → Poly := smallPoly (fun _ _ => false)

private def p4 : Perm 4 → Perm 4 → Poly :=
  smallPoly (fun y w => decide (exceptional y w))

private theorem bruhat_refl {n : Nat} (w : Perm n) : bruhatLe w w = true := by
  simp [bruhatLe, List.all_eq_true]

private theorem lt_le {n : Nat} {y w : Perm n}
    (h : bruhatLt y w = true) : bruhatLe y w = true := by
  simp [bruhatLt] at h
  exact h.1

private theorem small_zero {n : Nat} (extra : Perm n → Perm n → Bool)
    (y w : Perm n) (h : bruhatLe y w = false) (k : Nat) :
    smallPoly extra y w k = 0 := by
  simp [smallPoly, h]

private theorem small_constant {n : Nat} (extra : Perm n → Perm n → Bool)
    (y w : Perm n) (h : bruhatLe y w = true) :
    smallPoly extra y w 0 = 1 := by
  simp [smallPoly, h]

private theorem small_high {n : Nat} (extra : Perm n → Perm n → Bool)
    (y w : Perm n) {k : Nat} (hk : 1 < k) : smallPoly extra y w k = 0 := by
  simp [smallPoly, show k ≠ 0 by omega, show k ≠ 1 by omega]

private theorem p4_linear {y w : Perm 4} (h : bruhatLe y w = true)
    {k : Nat} (hk : 0 < k) :
    p4 y w k ≠ 0 ↔ k = 1 ∧ exceptional y w := by
  simp [p4, smallPoly, h, show k ≠ 0 by omega]

private theorem p3_positive (y w : Perm 3) {k : Nat} (hk : 0 < k) :
    p3 y w k = 0 := by
  simp [p3, smallPoly, show k ≠ 0 by omega]

private theorem exceptional_gap {y w : Perm 4} (h : exceptional y w) :
    2 < invLen w - invLen y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private theorem perm_ext {n : Nat} {p q : Perm n}
    (h : ∀ i, p.toFun i = q.toFun i) : p = q := by
  have ht := funext h
  have hi : p.invFun = q.invFun := by
    funext i
    have hh := p.left_inv (q.invFun i)
    rw [ht, q.right_inv] at hh
    exact hh
  cases p
  cases q
  cases ht
  cases hi
  rfl

private def liftPos {n : Nat} (pos : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  ⟨if i.val < pos.val then i.val else i.val + 1, by split <;> omega⟩

private theorem lift_ne {n : Nat} (pos : Fin (n + 1)) (i : Fin n) :
    liftPos pos i ≠ pos := by
  intro h
  have hv := congrArg Fin.val h
  simp only [liftPos] at hv
  split at hv <;> omega

private def lowerPos {n : Nat} (pos i : Fin (n + 1)) (hi : i ≠ pos) : Fin n :=
  have hv : i.val ≠ pos.val := fun h => hi (Fin.ext h)
  ⟨if i.val < pos.val then i.val else i.val - 1, by split <;> omega⟩

private theorem lower_lift {n : Nat} (pos : Fin (n + 1)) (i : Fin n)
    (h : liftPos pos i ≠ pos) : lowerPos pos (liftPos pos i) h = i := by
  apply Fin.ext
  simp only [lowerPos, liftPos]
  split <;> (try split) <;> omega

private theorem lift_lower {n : Nat} (pos i : Fin (n + 1)) (hi : i ≠ pos) :
    liftPos pos (lowerPos pos i hi) = i := by
  have hv : i.val ≠ pos.val := fun h => hi (Fin.ext h)
  apply Fin.ext
  simp only [liftPos, lowerPos]
  split <;> (try split) <;> omega

private def removeTop {n : Nat} (p : Perm (n + 1)) : Perm n :=
  let pos := p.invFun (Fin.last n)
  have htop (i : Fin n) : (p.toFun (liftPos pos i)).val < n := by
    have hne : (p.toFun (liftPos pos i)).val ≠ n := by
      intro he
      have he' : p.toFun (liftPos pos i) = Fin.last n := Fin.ext he
      exact lift_ne pos i ((p.left_inv (liftPos pos i)).symm.trans (congrArg p.invFun he'))
    omega
  have hinv (j : Fin n) : p.invFun j.castSucc ≠ pos := by
    intro h
    have hh := congrArg p.toFun h
    dsimp only [pos] at hh
    rw [p.right_inv, p.right_inv] at hh
    have hv := congrArg Fin.val hh
    change j.val = n at hv
    omega
  { toFun := fun i => ⟨(p.toFun (liftPos pos i)).val, htop i⟩
    invFun := fun j => lowerPos pos (p.invFun j.castSucc) (hinv j)
    left_inv := by
      intro i
      apply Fin.ext
      change (if (p.invFun (p.toFun (liftPos pos i))).val < pos.val
        then (p.invFun (p.toFun (liftPos pos i))).val
        else (p.invFun (p.toFun (liftPos pos i))).val - 1) = i.val
      rw [p.left_inv]
      exact congrArg Fin.val (lower_lift pos i (lift_ne pos i))
    right_inv := by
      intro j
      apply Fin.ext
      change (p.toFun (liftPos pos (lowerPos pos (p.invFun j.castSucc) (hinv j)))).val = j.val
      rw [lift_lower, p.right_inv]
      rfl }

private theorem insert_at_pos {n : Nat} (q : Perm n) (pos : Fin (n + 1)) :
    (Perm.insertAt q pos).toFun pos = Fin.last n := by
  apply Fin.ext
  simp [Perm.insertAt]

private theorem insert_at_lift {n : Nat} (q : Perm n) (pos : Fin (n + 1)) (i : Fin n) :
    (Perm.insertAt q pos).toFun (liftPos pos i) = (q.toFun i).castSucc := by
  apply Fin.ext
  by_cases hi : i.val < pos.val
  · simp only [Perm.insertAt, liftPos, if_pos hi, dif_pos hi]
    rfl
  · have h₁ : ¬ i.val + 1 < pos.val := by omega
    have h₂ : i.val + 1 ≠ pos.val := by omega
    simp only [Perm.insertAt, liftPos, if_neg hi, dif_neg h₁, dif_neg h₂,
      Nat.add_sub_cancel]
    rfl

private theorem reinsert {n : Nat} (p : Perm (n + 1)) :
    Perm.insertAt (removeTop p) (p.invFun (Fin.last n)) = p := by
  let pos := p.invFun (Fin.last n)
  apply perm_ext
  intro i
  change (Perm.insertAt (removeTop p) pos).toFun i = p.toFun i
  by_cases hi : i = pos
  · subst i
    exact (insert_at_pos _ _).trans (p.right_inv (Fin.last n)).symm
  · nth_rw 1 [← lift_lower pos i hi]
    rw [insert_at_lift]
    change p.toFun (liftPos pos (lowerPos pos i hi)) = p.toFun i
    rw [lift_lower]

private theorem allPerms_complete (n : Nat) (p : Perm n) : p ∈ allPerms n := by
  induction n with
  | zero =>
    have hp : p = Perm.id 0 := perm_ext fun i => Fin.elim0 i
    simp [allPerms, hp]
  | succ n ih =>
    rw [allPerms, List.mem_flatMap]
    refine ⟨removeTop p, ih _, List.mem_map.mpr ?_⟩
    exact ⟨p.invFun (Fin.last n), List.mem_finRange _, reinsert p⟩

private theorem allPerms_index (n : Nat) (p : Perm n) :
    ∃ i : Fin (allPerms n).length, (allPerms n).get i = p :=
  List.mem_iff_get.mp (allPerms_complete n p)

private theorem sum_map_zero {α : Type} (l : List α) (f : α → Int)
    (h : ∀ x ∈ l, f x = 0) : listIntSum (l.map f) = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listIntSum, h x (List.mem_cons_self), Int.zero_add]
    exact ih fun y hy => h y (List.mem_cons_of_mem x hy)

private theorem mul_tail (f g : Poly) {a b k : Nat}
    (hf : ∀ j, a < j → f j = 0) (hg : ∀ j, b < j → g j = 0)
    (hk : a + b < k) : polyMul f g k = 0 := by
  unfold polyMul
  apply sum_map_zero
  intro j _
  by_cases hj : a < j
  · simp [hf j hj]
  · simp [hg (k - j) (by omega)]

private theorem r_aux_tail {n : Nat} (fuel : Nat) (y w : Perm n) (k : Nat)
    (hk : fuel < k) : klRAux fuel y w k = 0 := by
  induction fuel generalizing y w k with
  | zero =>
    rw [klRAux]
    split <;> simp [polyOne, polyZero, show k ≠ 0 by omega]
  | succ fuel ih =>
    rw [klRAux]
    by_cases hb : (!bruhatLe y w) = true
    · rw [if_pos hb]
      rfl
    rw [if_neg hb]
    by_cases he : y = w
    · rw [if_pos he]
      simp [polyOne, show k ≠ 0 by omega]
    rw [if_neg he]
    simp only [Bool.false_eq_true, if_false]
    cases hd : firstDescentAux w n with
    | none => rfl
    | some idx =>
      rcases idx with ⟨i, hi⟩
      dsimp only
      split
      · exact ih _ _ _ (by omega)
      · cases k with
        | zero => omega
        | succ k =>
          simp only [polyAdd, polyShift1, polyMulQSub1,
            ih _ _ k (by omega), ih _ _ (k + 1) (by omega), Int.sub_self, Int.add_zero]

private theorem small_diag {n : Nat} (extra : Perm n → Perm n → Bool)
    (h : ∀ w, extra w w = false) (w : Perm n) (k : Nat) :
    smallPoly extra w w k = polyOne k := by
  simp [smallPoly, polyOne, bruhat_refl, h]

private theorem rhs_tail {n : Nat} {extra : Perm n → Perm n → Bool}
    (hd : ∀ w, extra w w = false) (y w : Perm n) (k : Nat)
    (hk : invLen w < k) : klRhs n (smallPoly extra) y w k = 0 := by
  unfold klRhs
  apply sum_map_zero
  intro z _
  by_cases he : z = w
  · subst z
    have hp : polyMul (klR y w) (smallPoly extra w w) k = 0 := by
      apply mul_tail (a := invLen w) (b := 0)
      · exact r_aux_tail (invLen w) y w
      · intro j hj
        simp [small_diag extra hd, polyOne, show j ≠ 0 by omega]
      · simpa using hk
    simp [hp]
  · by_cases hzw : bruhatLt z w = true
    · rw [if_neg he]
      have hlen := lt_length hzw
      have hp : polyMul (klR y z) (smallPoly extra z w) k = 0 := by
        apply mul_tail (a := invLen z) (b := 1)
        · exact r_aux_tail (invLen z) y z
        · exact fun _ hj => small_high extra z w hj
        · omega
      simp [hp]
    · simp [he, Bool.eq_false_iff.mpr hzw]

private theorem small_bar_tail {n : Nat} {extra : Perm n → Perm n → Bool}
    (hd : ∀ w, extra w w = false) (y w : Perm n) (k : Nat)
    (hk : invLen w < k) (h1 : 1 < k) :
    polySub (polyRev (invLen w - invLen y) (smallPoly extra y w)) (smallPoly extra y w) k =
      klRhs n (smallPoly extra) y w k := by
  rw [rhs_tail hd y w k hk]
  simp [polySub, polyRev, show ¬ k ≤ invLen w - invLen y by omega, small_high extra y w h1]

private def FiniteBar (n B : Nat) (P : Perm n → Perm n → Poly) (w : Perm n) : Prop :=
  ∀ (iy : Fin (allPerms n).length) (ik : Fin (B + 1)),
    let y := (allPerms n).get iy
    bruhatLt y w = true →
    polySub (polyRev (invLen w - invLen y) (P y w)) (P y w) ik.val =
      klRhs n P y w ik.val

private theorem small_bar {n B : Nat} {extra : Perm n → Perm n → Bool}
    (hd : ∀ w, extra w w = false) (hB : 1 ≤ B)
    (hLen : ∀ iw : Fin (allPerms n).length, invLen ((allPerms n).get iw) ≤ B)
    (hCheck : ∀ iw : Fin (allPerms n).length,
      FiniteBar n B (smallPoly extra) ((allPerms n).get iw))
    (y w : Perm n) (h : bruhatLt y w = true) (k : Nat) :
    polySub (polyRev (invLen w - invLen y) (smallPoly extra y w)) (smallPoly extra y w) k =
      klRhs n (smallPoly extra) y w k := by
  obtain ⟨iw, rfl⟩ := allPerms_index n w
  by_cases hk : k ≤ B
  · obtain ⟨iy, rfl⟩ := allPerms_index n y
    exact hCheck iw iy ⟨k, by omega⟩ h
  · have hw := hLen iw
    exact small_bar_tail hd y _ k (by omega) (by omega)

private theorem length3 (i : Fin (allPerms 3).length) :
    invLen ((allPerms 3).get i) ≤ 3 := by
  revert i
  decide +kernel

private theorem length4 (i : Fin (allPerms 4).length) :
    invLen ((allPerms 4).get i) ≤ 6 := by
  revert i
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem bar3 (i : Fin (allPerms 3).length) :
    FiniteBar 3 3 p3 ((allPerms 3).get i) := by
  unfold FiniteBar
  revert i
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem bar4 (i : Fin (allPerms 4).length) :
    FiniteBar 4 6 p4 ((allPerms 4).get i) := by
  unfold FiniteBar
  revert i
  decide +kernel

private theorem avoids_iff (w : Perm 4) :
    avoids3412and4231 w ↔ w ≠ perm3412 ∧ w ≠ perm4231 := by
  obtain ⟨i, rfl⟩ := allPerms_index 4 w
  unfold avoids3412and4231
  revert i
  decide +kernel

private theorem p4_diagonal (w : Perm 4) : decide (exceptional w w) = false := by
  have h : ¬ exceptional w w := by
    intro he
    have hh := exceptional_gap he
    omega
  simp [h]

private theorem p3_family : IsKLFamily 3 p3 := by
  refine ⟨small_zero _, small_diag _ (fun _ => rfl), ?_,
    small_bar (B := 3) (fun _ => rfl) (by omega) length3 bar3⟩
  intro y w h k hk
  have hlen := lt_length h
  exact p3_positive y w (by omega)

private theorem p4_family : IsKLFamily 4 p4 := by
  refine ⟨small_zero _, small_diag _ p4_diagonal, ?_,
    small_bar (B := 6) p4_diagonal (by omega) length4 bar4⟩
  intro y w h k hk
  have hlen := lt_length h
  by_cases hi : k = 1
  · by_contra hn
    have hex := ((p4_linear (lt_le h) (k := k) (by omega)).1 hn).2
    have hgap := exceptional_gap hex
    omega
  · exact small_high _ y w (by omega)

end OMA

open OMA in
theorem OMA.solution : type_of% @OMA.S_mo_503509.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n P Q hP hQ y w h k
    exact unique_coefficients hP hQ w _ y rfl h k
  · intro n P hP y w h
    exact ⟨fun _ hk => low_coefficient hP h hk,
      fun hd i hi => hP.deg_bound y w h i (by omega)⟩
  · exact ⟨p3, p3_family, fun y w h =>
      ⟨small_constant _ y w h, fun _ hk => p3_positive y w hk⟩⟩
  · refine ⟨p4, p4_family, ?_, ?_, fun y w h => small_constant _ y w h⟩
    · intro w
      rw [avoids_iff]
      constructor
      · intro h
        constructor
        · rintro rfl
          have hle : bruhatLe perm1234 perm3412 = true := by decide
          have hp := (p4_linear hle (k := 1) (by omega)).2
            ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
          exact hp (h perm1234 hle 1 (by omega))
        · rintro rfl
          have hle : bruhatLe perm1234 perm4231 = true := by decide
          have hp := (p4_linear hle (k := 1) (by omega)).2
            ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩
          exact hp (h perm1234 hle 1 (by omega))
      · intro ⟨h3412, h4231⟩ y hle i hi
        by_contra hp
        have he := ((p4_linear hle hi).1 hp).2
        rcases he with ⟨_, hw⟩ | ⟨_, hw⟩ | ⟨_, hw⟩ |
          ⟨_, hw⟩ | ⟨_, hw⟩ | ⟨_, hw⟩ <;> contradiction
    · intro y w h i hi
      exact p4_linear (lt_le h) hi
  · intro P hP
    have h : bruhatLt perm1234 perm4231 = true := by decide
    have heq := unique_coefficients hP p4_family perm4231 _ perm1234 rfl h
    exact ⟨h, by decide, (heq 2).trans (small_high _ _ _ (by omega)),
      (heq 1).trans (by decide)⟩
