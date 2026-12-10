import OMAStatements.S_mo_310829

open OMA.S_mo_310829

/-! ### Part 0: Basic `sumRange` and integer arithmetic lemmas -/

private theorem sumRange_add (lo : Int) (a b : Nat) (f : Int → Int) :
    sumRange lo (a + b) f = sumRange lo a f + sumRange (lo + (a : Int)) b f := by
  induction b with
  | zero =>
    change sumRange lo a f = sumRange lo a f + 0
    omega
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := Nat.add_assoc a b 1
    rw [h1]
    dsimp only [sumRange]
    rw [ih]
    have hidx : lo + ((a + b : Nat) : Int) = lo + (a : Int) + (b : Int) := by omega
    rw [hidx]
    omega

private theorem sumRange_congr (lo : Int) (n : Nat) (f g : Int → Int)
    (h : ∀ j : Nat, j < n → f (lo + (j : Int)) = g (lo + (j : Int))) :
    sumRange lo n f = sumRange lo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [sumRange]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

private theorem sumRange_eq_zero (lo : Int) (n : Nat) (f : Int → Int)
    (h : ∀ j : Nat, j < n → f (lo + (j : Int)) = 0) :
    sumRange lo n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [sumRange]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]
    omega

private theorem sumRange_add_fn (lo : Int) (n : Nat) (f g : Int → Int) :
    sumRange lo n (fun m => f m + g m) = sumRange lo n f + sumRange lo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [sumRange]
    rw [ih]
    omega

private theorem sumRange_sub_fn (lo : Int) (n : Nat) (f g : Int → Int) :
    sumRange lo n (fun m => f m - g m) = sumRange lo n f - sumRange lo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [sumRange]
    rw [ih]
    omega

private theorem sumRange_indicator_in (lo : Int) (n : Nat) (k : Int) (w : Int → Int)
    (hlo : lo ≤ k) (hhi : k < lo + (n : Int)) :
    sumRange lo n (fun m => if m = k then w m else 0) = w k := by
  induction n with
  | zero => omega
  | succ n ih =>
    dsimp only [sumRange]
    rcases Decidable.em (lo + (n : Int) = k) with hlast | hlast
    · have hzero : sumRange lo n (fun m => if m = k then w m else 0) = 0 := by
        apply sumRange_eq_zero
        intro j hj
        have hne : lo + (j : Int) ≠ k := by omega
        rw [if_neg hne]
      rw [hzero, if_pos hlast, hlast]
      omega
    · have hlt : k < lo + (n : Int) := by omega
      rw [ih hlt, if_neg hlast]
      omega

private theorem sumRange_neg_one (L : Nat) (w : Int → Int) :
    sumRange (-(L : Int)) L w =
      sumRange 0 L (fun i => w (-i - 1)) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    have h1 : (L + 1 : Nat) = 1 + L := Nat.add_comm L 1
    rw [h1, sumRange_add]
    have hshift : -((1 + L : Nat) : Int) + ((1 : Nat) : Int) = -(L : Int) := by omega
    rw [hshift, ih]
    dsimp only [sumRange]
    have hlast : (0 : Int) + (L : Int) = (L : Int) := by omega
    have hfirst : -((1 + L : Nat) : Int) + ((0 : Nat) : Int) = -(L : Int) - 1 := by omega
    rw [hfirst]
    have h2 : sumRange 0 (1 + L) (fun i => w (-i - 1)) =
        sumRange 0 L (fun i => w (-i - 1)) + w (-(L : Int) - 1) := by
      have hcomm : 1 + L = L + 1 := Nat.add_comm 1 L
      rw [hcomm]
      dsimp only [sumRange]
      rw [hlast]
    rw [h2]
    omega

/-! ### Part 1: Partition and Maya diagram properties -/

private theorem getElem?_eq_some_of_lt {α : Type} (l : List α) {i : Nat} (hi : i < l.length) :
    l[i]? = some l[i] :=
  List.getElem?_eq_getElem hi

private theorem partAt_pos (lam : Partition) {i : Nat} (hi : i < lam.parts.length) :
    0 < lam.partAt i := by
  unfold Partition.partAt
  rw [getElem?_eq_some_of_lt lam.parts hi]
  exact lam.pos lam.parts[i] (List.getElem_mem hi)

private theorem pairwise_ge_getElem {l : List Nat} (hp : List.Pairwise (· ≥ ·) l)
    {i j : Nat} (hij : i ≤ j) (hj : j < l.length) :
    l[j] ≤ l[i] := by
  induction l generalizing i j with
  | nil => cases hj
  | cons a xs ih =>
    cases hp with
    | cons hhead htail =>
      cases i with
      | zero =>
        cases j with
        | zero => exact Nat.le_refl a
        | succ j' =>
          have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
          exact hhead xs[j'] (List.getElem_mem hj')
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          exact ih htail (Nat.le_of_succ_le_succ hij) (Nat.lt_of_succ_lt_succ hj)

private theorem partAt_antitone (lam : Partition) {i j : Nat}
    (hij : i ≤ j) (hj : j < lam.parts.length) :
    lam.partAt j ≤ lam.partAt i := by
  have hi : i < lam.parts.length := Nat.lt_of_le_of_lt hij hj
  unfold Partition.partAt
  rw [getElem?_eq_some_of_lt lam.parts hi, getElem?_eq_some_of_lt lam.parts hj]
  exact pairwise_ge_getElem lam.sorted hij hj

private theorem partAt_le_headBound (lam : Partition) {i : Nat} (hi : i < lam.parts.length) :
    lam.partAt i ≤ lam.headBound :=
  partAt_antitone lam (Nat.zero_le i) hi

private def mayaVal (lam : Partition) (i : Nat) : Int :=
  (lam.partAt i : Int) - (i : Int) - 1

private theorem mayaVal_strict_anti (lam : Partition) {i j : Nat}
    (hij : i < j) (hj : j < lam.parts.length) :
    mayaVal lam j < mayaVal lam i := by
  have hle : lam.partAt j ≤ lam.partAt i := partAt_antitone lam (Nat.le_of_lt hij) hj
  unfold mayaVal
  omega

private theorem mayaVal_bounds (lam : Partition) {i : Nat} (hi : i < lam.parts.length) :
    -(lam.parts.length : Int) ≤ mayaVal lam i ∧ mayaVal lam i < (lam.headBound : Int) := by
  have hpos := partAt_pos lam hi
  have hle := partAt_le_headBound lam hi
  unfold mayaVal
  omega

private theorem mayaHitPrefix_eq_true_iff (lam : Partition) (m : Int) (k : Nat) :
    mayaHitPrefix lam m k = true ↔ ∃ i : Nat, i < k ∧ mayaVal lam i = m := by
  induction k with
  | zero =>
    constructor
    · intro h; cases h
    · rintro ⟨i, hi, _⟩; omega
  | succ k ih =>
    dsimp only [mayaHitPrefix]
    rw [Bool.or_eq_true, decide_eq_true_eq, ih]
    constructor
    · intro h
      cases h with
      | inl heq => exact ⟨k, Nat.lt_succ_self k, heq⟩
      | inr hex =>
        obtain ⟨i, hi, heq⟩ := hex
        exact ⟨i, Nat.lt_succ_of_lt hi, heq⟩
    · rintro ⟨i, hi, heq⟩
      rcases Decidable.em (i = k) with hik | hik
      · subst hik; exact Or.inl heq
      · exact Or.inr ⟨i, by omega, heq⟩

private theorem mayaHitPrefix_false_of_ge (lam : Partition) {m : Int}
    (hm : (lam.headBound : Int) ≤ m) (k : Nat) (hk : k ≤ lam.parts.length) :
    mayaHitPrefix lam m k = false := by
  cases h : mayaHitPrefix lam m k with
  | false => rfl
  | true =>
    obtain ⟨i, hi, heq⟩ := (mayaHitPrefix_eq_true_iff lam m k).mp h
    have hb := (mayaVal_bounds lam (Nat.lt_of_lt_of_le hi hk)).2
    omega

private theorem eDiag_eq_zero_of_lt (lam : Partition) {m : Int}
    (hm : m < -(lam.parts.length : Int)) : eDiag m lam = 0 := by
  have hneg : ¬ (0 ≤ m) := by omega
  unfold eDiag mayaMem
  rw [if_neg hneg, if_pos hm]
  rfl

private theorem eDiag_eq_zero_of_ge (lam : Partition) {m : Int}
    (hm : (lam.headBound : Int) ≤ m) : eDiag m lam = 0 := by
  have hnonneg : 0 ≤ m := by omega
  have hnotlt : ¬ (m < -(lam.parts.length : Int)) := by omega
  unfold eDiag mayaMem
  rw [if_pos hnonneg, if_neg hnotlt, mayaHitPrefix_false_of_ge lam hm lam.parts.length (Nat.le_refl _)]
  rfl

private theorem sumRange_eDiag_eq_linearDiagOp (w : Int → Int) (lam : Partition)
    (lo : Int) (count : Nat)
    (hlo : lo ≤ -(lam.parts.length : Int))
    (hhi : (lam.headBound : Int) ≤ lo + (count : Int)) :
    sumRange lo count (fun m => w m * eDiag m lam) = linearDiagOp w lam := by
  let L := lam.parts.length
  let H := lam.headBound
  let d1 : Nat := (-(L : Int) - lo).toNat
  let d2 : Nat := (lo + (count : Int) - (H : Int)).toNat
  have hd1 : lo + (d1 : Int) = -(L : Int) := by omega
  have hcnt : count = d1 + ((L + H) + d2) := by omega
  rw [hcnt, sumRange_add, hd1, sumRange_add]
  have hleft : sumRange lo d1 (fun m => w m * eDiag m lam) = 0 := by
    apply sumRange_eq_zero
    intro j hj
    have hlt : lo + (j : Int) < -(L : Int) := by omega
    rw [eDiag_eq_zero_of_lt lam hlt]
    omega
  have hright : sumRange (-(L : Int) + ((L + H : Nat) : Int)) d2 (fun m => w m * eDiag m lam) = 0 := by
    apply sumRange_eq_zero
    intro j _
    have hge : (H : Int) ≤ -(L : Int) + ((L + H : Nat) : Int) + (j : Int) := by omega
    rw [eDiag_eq_zero_of_ge lam hge]
    omega
  rw [hleft, hright]
  unfold linearDiagOp
  change 0 + (sumRange (-(lam.parts.length : Int)) (lam.parts.length + lam.headBound) (fun m => w m * eDiag m lam) + 0) =
    sumRange (-(lam.parts.length : Int)) (lam.parts.length + lam.headBound) (fun m => w m * eDiag m lam)
  omega

private theorem sumRange_mayaHitPrefix (lam : Partition) (w : Int → Int)
    (k : Nat) (hk : k ≤ lam.parts.length) :
    sumRange (-(lam.parts.length : Int)) (lam.parts.length + lam.headBound)
      (fun m => if mayaHitPrefix lam m k then w m else 0) =
    sumRange 0 k (fun i => w (mayaVal lam i.toNat)) := by
  induction k with
  | zero =>
    dsimp only [sumRange]
    apply sumRange_eq_zero
    intro j _
    rfl
  | succ k ih =>
    have hk' : k ≤ lam.parts.length := Nat.le_of_succ_le hk
    have hsplit :
        ∀ j : Nat, j < lam.parts.length + lam.headBound →
          (if mayaHitPrefix lam (-(lam.parts.length : Int) + (j : Int)) (k + 1)
           then w (-(lam.parts.length : Int) + (j : Int)) else 0) =
          (if mayaHitPrefix lam (-(lam.parts.length : Int) + (j : Int)) k
           then w (-(lam.parts.length : Int) + (j : Int)) else 0) +
          (if -(lam.parts.length : Int) + (j : Int) = mayaVal lam k
           then w (-(lam.parts.length : Int) + (j : Int)) else 0) := by
      intro j _
      let m : Int := -(lam.parts.length : Int) + (j : Int)
      change (if mayaHitPrefix lam m (k + 1) then w m else 0) = (if mayaHitPrefix lam m k then w m else 0) + (if m = mayaVal lam k then w m else 0)
      have hstep : mayaHitPrefix lam m (k + 1) =
          (decide ((lam.partAt k : Int) - (k : Int) - 1 = m) || mayaHitPrefix lam m k) := rfl
      rcases Decidable.em (mayaVal lam k = m) with hmk | hmk
      · have hprev : mayaHitPrefix lam m k = false := by
          cases hp : mayaHitPrefix lam m k with
          | false => rfl
          | true =>
            obtain ⟨i, hi, heq⟩ := (mayaHitPrefix_eq_true_iff lam m k).mp hp
            have hlt := mayaVal_strict_anti lam hi hk
            omega
        have hd : decide ((lam.partAt k : Int) - (k : Int) - 1 = m) = true :=
          decide_eq_true hmk
        rw [hstep, hd, Bool.true_or, hprev, if_pos rfl, if_neg (by decide), if_pos hmk.symm]
        omega
      · have hd : decide ((lam.partAt k : Int) - (k : Int) - 1 = m) = false :=
          decide_eq_false hmk
        have hne : m ≠ mayaVal lam k := fun h => hmk h.symm
        rw [hstep, hd, Bool.false_or, if_neg hne]
        omega
    rw [sumRange_congr _ _ _
          (fun m => (if mayaHitPrefix lam m k then w m else 0) +
            (if m = mayaVal lam k then w m else 0)) hsplit,
        sumRange_add_fn, ih hk']
    have hb := mayaVal_bounds lam hk
    have hpt :
        sumRange (-(lam.parts.length : Int)) (lam.parts.length + lam.headBound)
          (fun m => if m = mayaVal lam k then w m else 0) = w (mayaVal lam k) := by
      apply sumRange_indicator_in
      · exact hb.1
      · omega
    rw [hpt]
    dsimp only [sumRange]
    have h0k : ((0 : Int) + (k : Int)).toNat = k := by omega
    rw [h0k]

private theorem linearDiagOp_eq_row_diff_sum (w : Int → Int) (lam : Partition) :
    linearDiagOp w lam =
      sumRange 0 lam.parts.length (fun i => w (mayaVal lam i.toNat)) -
      sumRange 0 lam.parts.length (fun i => w (-i - 1)) := by
  unfold linearDiagOp
  have hpoint :
      ∀ j : Nat, j < lam.parts.length + lam.headBound →
        w (-(lam.parts.length : Int) + (j : Int)) *
          eDiag (-(lam.parts.length : Int) + (j : Int)) lam =
        (if mayaHitPrefix lam (-(lam.parts.length : Int) + (j : Int)) lam.parts.length
         then w (-(lam.parts.length : Int) + (j : Int)) else 0) -
        (if -(lam.parts.length : Int) + (j : Int) < 0
         then w (-(lam.parts.length : Int) + (j : Int)) else 0) := by
    intro j _
    let m : Int := -(lam.parts.length : Int) + (j : Int)
    change w m * eDiag m lam = (if mayaHitPrefix lam m lam.parts.length then w m else 0) - (if m < 0 then w m else 0)
    have hnotlt : ¬ (m < -(lam.parts.length : Int)) := by omega
    unfold eDiag mayaMem
    rw [if_neg hnotlt]
    rcases Decidable.em (0 ≤ m) with hm | hm
    · have hnotneg : ¬ (m < 0) := by omega
      rw [if_pos hm, if_neg hnotneg]
      cases mayaHitPrefix lam m lam.parts.length <;> simp
    · have hneg : m < 0 := by omega
      rw [if_neg hm, if_pos hneg]
      cases mayaHitPrefix lam m lam.parts.length <;> simp
  rw [sumRange_congr _ _ _
        (fun m => (if mayaHitPrefix lam m lam.parts.length then w m else 0) -
          (if m < 0 then w m else 0)) hpoint,
      sumRange_sub_fn]
  rw [sumRange_mayaHitPrefix lam w lam.parts.length (Nat.le_refl _)]
  have hneg_sum :
      sumRange (-(lam.parts.length : Int)) (lam.parts.length + lam.headBound)
        (fun m => if m < 0 then w m else 0) =
      sumRange 0 lam.parts.length (fun i => w (-i - 1)) := by
    rw [sumRange_add]
    have hpos_zero :
        sumRange (-(lam.parts.length : Int) + (lam.parts.length : Int)) lam.headBound
          (fun m => if m < 0 then w m else 0) = 0 := by
      apply sumRange_eq_zero
      intro j _
      have hge : ¬ (-(lam.parts.length : Int) + (lam.parts.length : Int) + (j : Int) < 0) := by
        omega
      rw [if_neg hge]
    rw [hpos_zero]
    have hleft :
        sumRange (-(lam.parts.length : Int)) lam.parts.length
          (fun m => if m < 0 then w m else 0) =
        sumRange (-(lam.parts.length : Int)) lam.parts.length w := by
      apply sumRange_congr
      intro j hj
      have hlt : -(lam.parts.length : Int) + (j : Int) < 0 := by omega
      rw [if_pos hlt]
    rw [hleft, sumRange_neg_one]
    omega
  rw [hneg_sum]

private theorem rowContentSum_eq_diff (g Δ : Int → Int)
    (hΔ : ∀ m : Int, Δ m - Δ (m - 1) = g m) (rowIdx rowLen : Nat) :
    rowContentSum g rowIdx rowLen =
      Δ ((rowLen : Int) - (rowIdx : Int) - 1) - Δ (-(rowIdx : Int) - 1) := by
  induction rowLen with
  | zero =>
    dsimp only [rowContentSum]
    have h0 : ((0 : Nat) : Int) - (rowIdx : Int) - 1 = -(rowIdx : Int) - 1 := by omega
    rw [h0]
    omega
  | succ r ih =>
    dsimp only [rowContentSum]
    rw [ih]
    have hstep := hΔ ((r : Int) - (rowIdx : Int))
    have h1 : (r : Int) - (rowIdx : Int) - 1 = ((r : Nat) : Int) - (rowIdx : Int) - 1 := rfl
    have h2 : ((r + 1 : Nat) : Int) - (rowIdx : Int) - 1 = (r : Int) - (rowIdx : Int) := by omega
    rw [h2]
    omega

private theorem rowsContentSum_eq_sumRange (g Δ : Int → Int)
    (hΔ : ∀ m : Int, Δ m - Δ (m - 1) = g m) :
    ∀ (xs : List Nat) (start : Nat),
      rowsContentSum g start xs =
        sumRange 0 xs.length (fun i =>
          Δ ((((xs[i.toNat]?).getD 0 : Nat) : Int) - ((start + i.toNat : Nat) : Int) - 1) -
          Δ (-((start + i.toNat : Nat) : Int) - 1)) := by
  intro xs
  induction xs with
  | nil =>
    intro start
    rfl
  | cons r rs ih =>
    intro start
    dsimp only [rowsContentSum]
    rw [rowContentSum_eq_diff g Δ hΔ start r, ih (start + 1)]
    have hlen : (r :: rs).length = 1 + rs.length := Nat.add_comm rs.length 1
    rw [hlen, sumRange_add]
    have hhead :
        sumRange 0 1 (fun i =>
          Δ (((((r :: rs)[i.toNat]?).getD 0 : Nat) : Int) - ((start + i.toNat : Nat) : Int) - 1) -
          Δ (-((start + i.toNat : Nat) : Int) - 1)) =
        Δ ((r : Int) - (start : Int) - 1) - Δ (-(start : Int) - 1) := by
      dsimp only [sumRange]
      have h0 : ((0 : Int) + ((0 : Nat) : Int)).toNat = 0 := rfl
      rw [h0]
      simp
    rw [hhead]
    have htail :
        sumRange (0 + ((1 : Nat) : Int)) rs.length (fun i =>
          Δ (((((r :: rs)[i.toNat]?).getD 0 : Nat) : Int) - ((start + i.toNat : Nat) : Int) - 1) -
          Δ (-((start + i.toNat : Nat) : Int) - 1)) =
        sumRange 0 rs.length (fun i =>
          Δ ((((rs[i.toNat]?).getD 0 : Nat) : Int) - ((start + 1 + i.toNat : Nat) : Int) - 1) -
          Δ (-((start + 1 + i.toNat : Nat) : Int) - 1)) := by
      clear hhead hlen ih
      induction rs.length with
      | zero => rfl
      | succ n ihn =>
        dsimp only [sumRange]
        rw [ihn]
        have hi1 : (0 + ((1 : Nat) : Int) + (n : Int)).toNat = n + 1 := by omega
        have hi0 : ((0 : Int) + (n : Int)).toNat = n := by omega
        rw [hi1, hi0]
        have hidx : start + (n + 1) = start + 1 + n := by omega
        rw [hidx]
        rfl
    rw [htail]

private theorem contentSum_eq_linearDiagOp (g Δ : Int → Int)
    (hΔ : ∀ m : Int, Δ m - Δ (m - 1) = g m) (lam : Partition) :
    contentSum g lam = linearDiagOp Δ lam := by
  unfold contentSum
  rw [rowsContentSum_eq_sumRange g Δ hΔ lam.parts 0]
  rw [linearDiagOp_eq_row_diff_sum Δ lam, ← sumRange_sub_fn]
  apply sumRange_congr
  intro j _
  have hj0 : ((0 : Int) + (j : Int)).toNat = j := by omega
  have hj1 : -((0 : Int) + (j : Int)) - 1 = -((0 + j : Nat) : Int) - 1 := by omega
  rw [hj0, hj1]
  have hj2 : 0 + j = j := Nat.zero_add j
  rw [hj2]
  rfl

private theorem rowContentSum_const (c : Int) (rowIdx rowLen : Nat) :
    rowContentSum (fun _ => c) rowIdx rowLen = (rowLen : Int) * c := by
  induction rowLen with
  | zero =>
    dsimp only [rowContentSum]
    omega
  | succ r ih =>
    dsimp only [rowContentSum]
    rw [ih]
    have hmul : ((r + 1 : Nat) : Int) * c = (r : Int) * c + c := by
      have : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
      rw [this, Int.add_mul, Int.one_mul]
    omega

private theorem rowsContentSum_const (c : Int) (rowIdx : Nat) (xs : List Nat) :
    rowsContentSum (fun _ => c) rowIdx xs = (listSum xs : Int) * c := by
  induction xs generalizing rowIdx with
  | nil =>
    dsimp only [rowsContentSum, listSum]
    omega
  | cons r rs ih =>
    dsimp only [rowsContentSum, listSum]
    rw [rowContentSum_const, ih (rowIdx + 1)]
    have hadd : ((r + listSum rs : Nat) : Int) * c = (r : Int) * c + (listSum rs : Int) * c := by
      have : ((r + listSum rs : Nat) : Int) = (r : Int) + (listSum rs : Int) := by omega
      rw [this, Int.add_mul]
    omega

private theorem contentSum_const (c : Int) (lam : Partition) :
    contentSum (fun _ => c) lam = (lam.size : Int) * c :=
  rowsContentSum_const c 0 lam.parts

private theorem linearDiagOp_wCharge (lam : Partition) :
    linearDiagOp wCharge lam = 0 := by
  rw [← contentSum_eq_linearDiagOp (fun _ => 0) wCharge (fun _ => by unfold wCharge; omega) lam]
  rw [contentSum_const]
  omega

private theorem linearDiagOp_wEnergy2 (lam : Partition) :
    linearDiagOp wEnergy2 lam = 2 * (lam.size : Int) := by
  rw [← contentSum_eq_linearDiagOp (fun _ => 2) wEnergy2 (fun m => by unfold wEnergy2; omega) lam]
  rw [contentSum_const]
  omega

private def wSize (m : Int) : Int := m + 1

private theorem linearDiagOp_wSize (lam : Partition) :
    linearDiagOp wSize lam = (lam.size : Int) := by
  rw [← contentSum_eq_linearDiagOp (fun _ => 1) wSize (fun m => by unfold wSize; omega) lam]
  rw [contentSum_const]
  omega

private theorem two_mul_wFrob (m : Int) : 2 * wFrob m = m * (m + 1) := by
  unfold wFrob
  have hmod : m * (m + 1) % 2 = 0 := by
    have h : m % 2 = 0 ∨ m % 2 = 1 := by omega
    cases h with
    | inl h0 =>
      have hk : m = 2 * (m / 2) := by omega
      rw [hk]
      have : 2 * (m / 2) * (2 * (m / 2) + 1) = 2 * ((m / 2) * (2 * (m / 2) + 1)) := by
        rw [Int.mul_assoc]
      rw [this]
      omega
    | inr h1 =>
      have hk : m + 1 = 2 * (m / 2 + 1) := by omega
      rw [hk]
      have : m * (2 * (m / 2 + 1)) = 2 * (m * (m / 2 + 1)) := by
        rw [← Int.mul_assoc, Int.mul_comm m 2, Int.mul_assoc]
      rw [this]
      omega
  omega

private theorem wFrob_diff (m : Int) : wFrob m - wFrob (m - 1) = m := by
  have h1 := two_mul_wFrob m
  have h2 := two_mul_wFrob (m - 1)
  have hdiff : m * (m + 1) - (m - 1) * (m - 1 + 1) = 2 * m := by
    have ha : m * (m + 1) = m * m + m := by rw [Int.mul_add, Int.mul_one]
    have hb : (m - 1) * (m - 1 + 1) = (m - 1) * m := by
      have : m - 1 + 1 = m := by omega
      rw [this]
    have hc : (m - 1) * m = m * m - m := by rw [Int.sub_mul, Int.one_mul]
    rw [ha, hb, hc]
    omega
  omega

private theorem six_mul_wSq (m : Int) : 6 * wSq m = m * (m + 1) * (2 * m + 1) := by
  unfold wSq
  have hmod : m * (m + 1) * (2 * m + 1) % 6 = 0 := by
    have hrem : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by
      omega
    let q := m / 6
    have hm : m = 6 * q + m % 6 := by omega
    rcases hrem with r | r | r | r | r | r <;> rw [r] at hm <;> rw [hm]
    · have : (6 * q + 0) * (6 * q + 0 + 1) * (2 * (6 * q + 0) + 1) =
          6 * (q * (6 * q + 1) * (12 * q + 1)) := by
        have h1 : 6 * q + 0 = 6 * q := by omega
        have h2 : 2 * (6 * q) + 1 = 12 * q + 1 := by omega
        rw [h1, h2]
        simp only [Int.mul_assoc]
      rw [this]; omega
    · have h1 : 6 * q + 1 + 1 = 2 * (3 * q + 1) := by omega
      have h2 : 2 * (6 * q + 1) + 1 = 3 * (4 * q + 1) := by omega
      rw [h1, h2]
      have h3 : (6 * q + 1) * (2 * (3 * q + 1)) * (3 * (4 * q + 1)) =
          6 * ((6 * q + 1) * (3 * q + 1) * (4 * q + 1)) := by
        calc (6 * q + 1) * (2 * (3 * q + 1)) * (3 * (4 * q + 1))
            = (2 * 3) * ((6 * q + 1) * (3 * q + 1) * (4 * q + 1)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
          _ = 6 * ((6 * q + 1) * (3 * q + 1) * (4 * q + 1)) := rfl
      rw [h3]; omega
    · have h1 : 6 * q + 2 = 2 * (3 * q + 1) := by omega
      have h2 : 6 * q + 2 + 1 = 3 * (2 * q + 1) := by omega
      rw [h2, h1]
      have h3 : 2 * (3 * q + 1) * (3 * (2 * q + 1)) * (2 * (2 * (3 * q + 1)) + 1) =
          6 * ((3 * q + 1) * (2 * q + 1) * (2 * (2 * (3 * q + 1)) + 1)) := by
        calc 2 * (3 * q + 1) * (3 * (2 * q + 1)) * (2 * (2 * (3 * q + 1)) + 1)
            = (2 * 3) * ((3 * q + 1) * (2 * q + 1) * (2 * (2 * (3 * q + 1)) + 1)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
          _ = 6 * ((3 * q + 1) * (2 * q + 1) * (2 * (2 * (3 * q + 1)) + 1)) := rfl
      rw [h3]; omega
    · have h1 : 6 * q + 3 = 3 * (2 * q + 1) := by omega
      have h2 : 6 * q + 3 + 1 = 2 * (3 * q + 2) := by omega
      rw [h2, h1]
      have h3 : 3 * (2 * q + 1) * (2 * (3 * q + 2)) * (2 * (3 * (2 * q + 1)) + 1) =
          6 * ((2 * q + 1) * (3 * q + 2) * (2 * (3 * (2 * q + 1)) + 1)) := by
        calc 3 * (2 * q + 1) * (2 * (3 * q + 2)) * (2 * (3 * (2 * q + 1)) + 1)
            = (3 * 2) * ((2 * q + 1) * (3 * q + 2) * (2 * (3 * (2 * q + 1)) + 1)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
          _ = 6 * ((2 * q + 1) * (3 * q + 2) * (2 * (3 * (2 * q + 1)) + 1)) := rfl
      rw [h3]; omega
    · have h1 : 6 * q + 4 = 2 * (3 * q + 2) := by omega
      have h2 : 2 * (6 * q + 4) + 1 = 3 * (4 * q + 3) := by omega
      rw [h2, h1]
      have h3 : 2 * (3 * q + 2) * (2 * (3 * q + 2) + 1) * (3 * (4 * q + 3)) =
          6 * ((3 * q + 2) * (2 * (3 * q + 2) + 1) * (4 * q + 3)) := by
        calc 2 * (3 * q + 2) * (2 * (3 * q + 2) + 1) * (3 * (4 * q + 3))
            = (2 * 3) * ((3 * q + 2) * (2 * (3 * q + 2) + 1) * (4 * q + 3)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
          _ = 6 * ((3 * q + 2) * (2 * (3 * q + 2) + 1) * (4 * q + 3)) := rfl
      rw [h3]; omega
    · have h1 : 6 * q + 5 + 1 = 6 * (q + 1) := by omega
      rw [h1]
      have h3 : (6 * q + 5) * (6 * (q + 1)) * (2 * (6 * q + 5) + 1) =
          6 * ((6 * q + 5) * (q + 1) * (2 * (6 * q + 5) + 1)) := by
        simp only [Int.mul_left_comm, Int.mul_comm]
      rw [h3]; omega
  omega

private theorem wSq_diff (m : Int) : wSq m - wSq (m - 1) = m * m := by
  have h1 := six_mul_wSq m
  have h2 := six_mul_wSq (m - 1)
  have hdiff : m * (m + 1) * (2 * m + 1) - (m - 1) * (m - 1 + 1) * (2 * (m - 1) + 1) =
      6 * (m * m) := by
    have ha : m * (m + 1) * (2 * m + 1) = 2 * (m * m * m) + 3 * (m * m) + m := by
      have e1 : m * (m + 1) = m * m + m := by rw [Int.mul_add, Int.mul_one]
      rw [e1, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_one]
      have e2 : m * m * (2 * m) = 2 * (m * m * m) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have e3 : m * (2 * m) = 2 * (m * m) := by
        simp only [Int.mul_assoc, Int.mul_comm]
      rw [e2, e3]
      omega
    have hb : (m - 1) * (m - 1 + 1) * (2 * (m - 1) + 1) =
        2 * (m * m * m) - 3 * (m * m) + m := by
      have e0 : m - 1 + 1 = m := by omega
      have e0' : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
      rw [e0, e0']
      have e1 : (m - 1) * m = m * m - m := by rw [Int.sub_mul, Int.one_mul]
      rw [e1, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one]
      have e2 : m * m * (2 * m) = 2 * (m * m * m) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have e3 : m * (2 * m) = 2 * (m * m) := by
        simp only [Int.mul_assoc, Int.mul_comm]
      rw [e2, e3]
      omega
    rw [ha, hb]
    omega
  omega

private theorem f2Op_eq_linear (lam : Partition) : f2Op lam = linearDiagOp wFrob lam :=
  contentSum_eq_linearDiagOp (fun c => c) wFrob wFrob_diff lam

private theorem s2Op_eq_linear (lam : Partition) : s2Op lam = linearDiagOp wSq lam :=
  contentSum_eq_linearDiagOp (fun c => c * c) wSq wSq_diff lam

/-! ### Part 2: Sharp linear obstruction at size 8 and across sizes 2 and 4 -/

private def mkPart (parts : List Nat)
    (hpos : ∀ p ∈ parts, 0 < p) (hsort : List.Pairwise (· ≥ ·) parts) : Partition :=
  ⟨parts, hpos, hsort⟩

private def p4211 : Partition := mkPart [4, 2, 1, 1] (by decide) (by decide)
private def p332 : Partition := mkPart [3, 3, 2] (by decide) (by decide)
private def p422 : Partition := mkPart [4, 2, 2] (by decide) (by decide)
private def p3311 : Partition := mkPart [3, 3, 1, 1] (by decide) (by decide)

private theorem eDiag_obstruction_8 (m : Int) :
    eDiag m p4211 + eDiag m p332 = eDiag m p422 + eDiag m p3311 := by
  rcases Decidable.em (m < -4) with hlo | hlo
  · rw [eDiag_eq_zero_of_lt p4211 hlo,
        eDiag_eq_zero_of_lt p332 (by change m < -3; omega),
        eDiag_eq_zero_of_lt p422 (by change m < -3; omega),
        eDiag_eq_zero_of_lt p3311 hlo]
  · by_cases hhi : 4 ≤ m
    · rw [eDiag_eq_zero_of_ge p4211 hhi,
          eDiag_eq_zero_of_ge p332 (by change (3 : Int) ≤ m; omega),
          eDiag_eq_zero_of_ge p422 hhi,
          eDiag_eq_zero_of_ge p3311 (by change (3 : Int) ≤ m; omega)]
    · have hcases : m = -4 ∨ m = -3 ∨ m = -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by
        omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem linearDiagOp_obstruction_8 (w : Int → Int) :
    linearDiagOp w p4211 + linearDiagOp w p332 =
    linearDiagOp w p422 + linearDiagOp w p3311 := by
  rw [← sumRange_eDiag_eq_linearDiagOp w p4211 (-4) 8 (by decide) (by decide),
      ← sumRange_eDiag_eq_linearDiagOp w p332 (-4) 8 (by decide) (by decide),
      ← sumRange_eDiag_eq_linearDiagOp w p422 (-4) 8 (by decide) (by decide),
      ← sumRange_eDiag_eq_linearDiagOp w p3311 (-4) 8 (by decide) (by decide),
      ← sumRange_add_fn, ← sumRange_add_fn]
  apply sumRange_congr
  intro j _
  have he := eDiag_obstruction_8 ((-4 : Int) + (j : Int))
  rw [← Int.mul_add, ← Int.mul_add, he]

private def p2 : Partition := mkPart [2] (by decide) (by decide)
private def p11 : Partition := mkPart [1, 1] (by decide) (by decide)
private def p22 : Partition := mkPart [2, 2] (by decide) (by decide)

private theorem eDiag_obstruction_4 (m : Int) :
    eDiag m p22 = eDiag m p2 + eDiag m p11 := by
  rcases Decidable.em (m < -2) with hlo | hlo
  · rw [eDiag_eq_zero_of_lt p22 hlo,
        eDiag_eq_zero_of_lt p2 (by change m < -1; omega),
        eDiag_eq_zero_of_lt p11 hlo]
    rfl
  · by_cases hhi : 2 ≤ m
    · rw [eDiag_eq_zero_of_ge p22 hhi,
          eDiag_eq_zero_of_ge p2 hhi,
          eDiag_eq_zero_of_ge p11 (by change (1 : Int) ≤ m; omega)]
      rfl
    · have hcases : m = -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> rfl

/-! ### Part 3: Divisibility, quadratic identities, and `InDiagAlgebra` membership -/

private theorem two_dvd_mul_pred (x : Int) : x * (x - 1) % 2 = 0 := by
  have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  cases h with
  | inl h0 =>
    have hx : x = 2 * (x / 2) := by omega
    rw [hx]
    have : 2 * (x / 2) * (2 * (x / 2) - 1) = 2 * ((x / 2) * (2 * (x / 2) - 1)) := by
      rw [Int.mul_assoc]
    rw [this]; omega
  | inr h1 =>
    have hx : x - 1 = 2 * (x / 2) := by omega
    rw [hx]
    have : x * (2 * (x / 2)) = 2 * (x * (x / 2)) := by
      rw [← Int.mul_assoc, Int.mul_comm x 2, Int.mul_assoc]
    rw [this]; omega

private theorem rowContentSum_even (g : Int → Int) (hg : ∀ c : Int, g c % 2 = 0)
    (rowIdx rowLen : Nat) : rowContentSum g rowIdx rowLen % 2 = 0 := by
  induction rowLen with
  | zero => rfl
  | succ r ih =>
    dsimp only [rowContentSum]
    have h1 := hg ((r : Int) - (rowIdx : Int))
    omega

private theorem rowsContentSum_even (g : Int → Int) (hg : ∀ c : Int, g c % 2 = 0)
    (rowIdx : Nat) (xs : List Nat) : rowsContentSum g rowIdx xs % 2 = 0 := by
  induction xs generalizing rowIdx with
  | nil => rfl
  | cons r rs ih =>
    dsimp only [rowsContentSum]
    have h1 := rowContentSum_even g hg rowIdx r
    have h2 := ih (rowIdx + 1)
    omega

private theorem rowContentSum_sub (f g : Int → Int) (rowIdx rowLen : Nat) :
    rowContentSum (fun c => f c - g c) rowIdx rowLen =
      rowContentSum f rowIdx rowLen - rowContentSum g rowIdx rowLen := by
  induction rowLen with
  | zero => rfl
  | succ r ih =>
    dsimp only [rowContentSum]
    rw [ih]
    omega

private theorem rowsContentSum_sub (f g : Int → Int) (rowIdx : Nat) (xs : List Nat) :
    rowsContentSum (fun c => f c - g c) rowIdx xs =
      rowsContentSum f rowIdx xs - rowsContentSum g rowIdx xs := by
  induction xs generalizing rowIdx with
  | nil => rfl
  | cons r rs ih =>
    dsimp only [rowsContentSum]
    rw [rowContentSum_sub, ih (rowIdx + 1)]
    omega

private theorem s2_sub_f2_even (lam : Partition) : (s2Op lam - f2Op lam) % 2 = 0 := by
  unfold s2Op f2Op contentSum
  rw [← rowsContentSum_sub]
  apply rowsContentSum_even
  intro c
  have h : c * c - c = c * (c - 1) := by rw [Int.mul_sub, Int.mul_one]
  rw [h]
  exact two_dvd_mul_pred c

private theorem two_mul_f3Op (lam : Partition) :
    2 * f3Op lam = 2 * s2Op lam - (lam.size : Int) * ((lam.size : Int) - 1) := by
  unfold f3Op
  have hmod := two_dvd_mul_pred (lam.size : Int)
  omega

private theorem two_mul_f22Op (lam : Partition) :
    2 * f22Op lam =
      f2Op lam * f2Op lam - 3 * s2Op lam + (lam.size : Int) * ((lam.size : Int) - 1) := by
  unfold f22Op
  have h1 := two_dvd_mul_pred (f2Op lam)
  have h1' : (f2Op lam * f2Op lam - f2Op lam) % 2 = 0 := by
    have : f2Op lam * f2Op lam - f2Op lam = f2Op lam * (f2Op lam - 1) := by
      rw [Int.mul_sub, Int.mul_one]
    rw [this]; exact h1
  have h2 := s2_sub_f2_even lam
  have h3 := two_dvd_mul_pred (lam.size : Int)
  have hnum :
      (f2Op lam * f2Op lam - 3 * s2Op lam + (lam.size : Int) * ((lam.size : Int) - 1)) % 2 = 0 := by
    omega
  omega

private theorem f2_sq_identity (lam : Partition) :
    f2Op lam * f2Op lam =
      (lam.size : Int) * ((lam.size : Int) - 1) / 2 + 3 * f3Op lam + 2 * f22Op lam := by
  have h3 := two_mul_f3Op lam
  have h22 := two_mul_f22Op lam
  have hmod := two_dvd_mul_pred (lam.size : Int)
  omega

private theorem inDiagAlgebra_two_f3 : InDiagAlgebra (fun lam => 2 * f3Op lam) := by
  have heq : (fun lam => 2 * f3Op lam) =
      (fun lam => (linearDiagOp wSq lam + linearDiagOp wSq lam) +
        -(linearDiagOp wSize lam * (linearDiagOp wSize lam + (-1)))) := by
    funext lam
    rw [two_mul_f3Op, s2Op_eq_linear, linearDiagOp_wSize]
    have hs : (lam.size : Int) + (-1) = (lam.size : Int) - 1 := by omega
    rw [hs]
    omega
  rw [heq]
  exact InDiagAlgebra.add
    (InDiagAlgebra.add (InDiagAlgebra.linear wSq) (InDiagAlgebra.linear wSq))
    (InDiagAlgebra.neg
      (InDiagAlgebra.mul (InDiagAlgebra.linear wSize)
        (InDiagAlgebra.add (InDiagAlgebra.linear wSize) (InDiagAlgebra.const (-1)))))

private theorem inDiagAlgebra_two_f22 : InDiagAlgebra (fun lam => 2 * f22Op lam) := by
  have heq : (fun lam => 2 * f22Op lam) =
      (fun lam =>
        (linearDiagOp wFrob lam * linearDiagOp wFrob lam +
          -(linearDiagOp wSq lam + linearDiagOp wSq lam + linearDiagOp wSq lam)) +
        linearDiagOp wSize lam * (linearDiagOp wSize lam + (-1))) := by
    funext lam
    rw [two_mul_f22Op, f2Op_eq_linear, s2Op_eq_linear, linearDiagOp_wSize]
    have hs : (lam.size : Int) + (-1) = (lam.size : Int) - 1 := by omega
    rw [hs]
    omega
  rw [heq]
  exact InDiagAlgebra.add
    (InDiagAlgebra.add
      (InDiagAlgebra.mul (InDiagAlgebra.linear wFrob) (InDiagAlgebra.linear wFrob))
      (InDiagAlgebra.neg
        (InDiagAlgebra.add
          (InDiagAlgebra.add (InDiagAlgebra.linear wSq) (InDiagAlgebra.linear wSq))
          (InDiagAlgebra.linear wSq))))
    (InDiagAlgebra.mul (InDiagAlgebra.linear wSize)
      (InDiagAlgebra.add (InDiagAlgebra.linear wSize) (InDiagAlgebra.const (-1))))

private def discreteAntideriv (g : Int → Int) (m : Int) : Int :=
  if 0 ≤ m then
    sumRange 0 (m.toNat + 1) g
  else
    -sumRange (m + 1) ((-1 - m).toNat) g

private theorem discreteAntideriv_diff (g : Int → Int) (m : Int) :
    discreteAntideriv g m - discreteAntideriv g (m - 1) = g m := by
  unfold discreteAntideriv
  rcases Decidable.em (0 ≤ m) with hm | hm
  · by_cases hm0 : m = 0
    · subst hm0
      rw [if_pos (by decide : (0 : Int) ≤ 0), if_neg (by decide : ¬ ((0 : Int) ≤ 0 - 1))]
      have h0 : ((0 : Int).toNat + 1) = 1 := rfl
      have h1 : (-1 - ((0 : Int) - 1)).toNat = 0 := rfl
      rw [h0, h1]
      dsimp only [sumRange]
      have hz : (0 : Int) + ((0 : Nat) : Int) = 0 := rfl
      rw [hz]
      omega
    · have hm1 : 0 ≤ m - 1 := by omega
      rw [if_pos hm, if_pos hm1]
      have hnat : m.toNat = (m - 1).toNat + 1 := by omega
      rw [hnat]
      dsimp only [sumRange]
      have hidx : (0 : Int) + (((m - 1).toNat + 1 : Nat) : Int) = m := by omega
      rw [hidx]
      omega
  · have hm1 : ¬ (0 ≤ m - 1) := by omega
    rw [if_neg hm, if_neg hm1]
    have hnat : (-1 - (m - 1)).toNat = 1 + (-1 - m).toNat := by omega
    rw [hnat, sumRange_add]
    have hshift : m - 1 + 1 + ((1 : Nat) : Int) = m + 1 := by omega
    rw [hshift]
    dsimp only [sumRange]
    have hfirst : m - 1 + 1 + ((0 : Nat) : Int) = m := by omega
    rw [hfirst]
    omega

/-! ### Part 4: All five partitions of `S_4` -/

private def p4 : Partition := mkPart [4] (by decide) (by decide)
private def p31 : Partition := mkPart [3, 1] (by decide) (by decide)
private def p211 : Partition := mkPart [2, 1, 1] (by decide) (by decide)
private def p1111 : Partition := mkPart [1, 1, 1, 1] (by decide) (by decide)

/-! ### Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_310829.main := by
  refine ⟨?part1, ?part2, ?part3, ?part4⟩
  · refine ⟨sumRange_eDiag_eq_linearDiagOp, ?_, contentSum_eq_linearDiagOp, ?_⟩
    · intro lam
      exact ⟨linearDiagOp_wCharge lam, linearDiagOp_wEnergy2 lam⟩
    · intro lam
      exact ⟨f2Op_eq_linear lam, s2Op_eq_linear lam⟩
  · refine ⟨?obs8, ?nolin8, ?obs4⟩
    · refine ⟨p4211, p332, p422, p3311, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_,
        eDiag_obstruction_8, ?_⟩
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
      · decide
    · intro w c0
      constructor
      · intro h
        have h1 := h p4211 rfl
        have h2 := h p332 rfl
        have h3 := h p422 rfl
        have h4 := h p3311 rfl
        have hl := linearDiagOp_obstruction_8 w
        have hv1 : f22Op p4211 = -14 := rfl
        have hv2 : f22Op p332 = 10 := rfl
        have hv3 : f22Op p422 = 0 := rfl
        have hv4 : f22Op p3311 = 0 := rfl
        omega
      · intro h
        have h1 := h p4211 rfl
        have h2 := h p332 rfl
        have h3 := h p422 rfl
        have h4 := h p3311 rfl
        have hl := linearDiagOp_obstruction_8 w
        have hv1 : f22Op p4211 = -14 := rfl
        have hv2 : f22Op p332 = 10 := rfl
        have hv3 : f22Op p422 = 0 := rfl
        have hv4 : f22Op p3311 = 0 := rfl
        omega
    · refine ⟨p2, p11, p22, rfl, rfl, rfl, ?_, eDiag_obstruction_4, rfl, rfl, rfl⟩
      intro h; cases h
  · refine ⟨?_, inDiagAlgebra_two_f3, inDiagAlgebra_two_f22, ?_⟩
    · intro lam
      exact ⟨two_mul_f3Op lam, two_mul_f22Op lam, f2_sq_identity lam⟩
    · intro r
      refine ⟨discreteAntideriv (fun c => intPow c r), ?_, ?_⟩
      · intro lam
        exact contentSum_eq_linearDiagOp (fun c => intPow c r)
          (discreteAntideriv (fun c => intPow c r))
          (discreteAntideriv_diff (fun c => intPow c r)) lam
      · have heq : (fun lam => contentSum (fun c => intPow c r) lam) =
            linearDiagOp (discreteAntideriv (fun c => intPow c r)) := by
          funext lam
          exact contentSum_eq_linearDiagOp (fun c => intPow c r)
            (discreteAntideriv (fun c => intPow c r))
            (discreteAntideriv_diff (fun c => intPow c r)) lam
        rw [heq]
        exact InDiagAlgebra.linear _
  · refine ⟨p4, p31, p22, p211, p1111, rfl, rfl, rfl, rfl, rfl,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
