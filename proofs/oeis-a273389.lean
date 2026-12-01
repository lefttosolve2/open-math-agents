import OMAStatements.S_oeis_a273389

namespace OMA.P_oeis_a273389

open OMA.S_oeis_a273389 Finset

abbrev c (t : ℕ) (x y : ℤ) : Bool := cell 662 t x y

lemma cell_zero_outside (t : ℕ) (x y : ℤ) (h : (t : ℤ) < |x| + |y|) : c t x y = false := by
  induction t generalizing x y with
  | zero =>
    simp only [c, cell, decide_eq_false_iff_not, not_and]
    rintro rfl rfl; simp at h
  | succ t ih =>
    push_cast at h
    have ha (z : ℤ) : |z| ≤ |z + 1| + 1 := by simpa using abs_sub (z + 1) 1
    have hs (z : ℤ) : |z| ≤ |z - 1| + 1 := by simpa using abs_add_le (z - 1) 1
    dsimp only [c] at ih ⊢; simp only [cell]
    rw [ih x y (by omega), ih (x + 1) y (by linarith [ha x]), ih (x - 1) y (by linarith [hs x]),
      ih x (y + 1) (by linarith [ha y]), ih x (y - 1) (by linarith [hs y])]
    decide

lemma cell_neg_x (t : ℕ) (x y : ℤ) : c t (-x) y = c t x y := by
  induction t generalizing x y with
  | zero => simp [c, cell]
  | succ t ih =>
    dsimp only [c] at ih ⊢; simp only [cell]
    rw [show -x + 1 = -(x - 1) by ring, show -x - 1 = -(x + 1) by ring,
      ih x y, ih (x - 1) y, ih (x + 1) y, ih x (y + 1), ih x (y - 1)]
    congr 2; omega

lemma cell_neg_y (t : ℕ) (x y : ℤ) : c t x (-y) = c t x y := by
  induction t generalizing x y with
  | zero => simp [c, cell]
  | succ t ih =>
    dsimp only [c] at ih ⊢; simp only [cell]
    rw [show -y + 1 = -(y - 1) by ring, show -y - 1 = -(y + 1) by ring,
      ih x y, ih (x + 1) y, ih (x - 1) y, ih x (y - 1), ih x (y + 1)]
    congr 2; omega

lemma cell_swap (t : ℕ) (x y : ℤ) : c t y x = c t x y := by
  induction t generalizing x y with
  | zero => simp [c, cell, and_comm]
  | succ t ih =>
    dsimp only [c] at ih ⊢; simp only [cell]
    rw [ih x y, ih x (y + 1), ih x (y - 1), ih (x + 1) y, ih (x - 1) y]
    congr 2; omega

lemma cell_abs (t : ℕ) (x y : ℤ) : c t |x| |y| = c t x y := by
  rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy]
  · rw [abs_of_nonneg hx, abs_of_neg hy, cell_neg_y]
  · rw [abs_of_neg hx, abs_of_nonneg hy, cell_neg_x]
  · rw [abs_of_neg hx, abs_of_neg hy, cell_neg_x, cell_neg_y]

lemma cell_local {t1 t2 : ℕ} {x1 y1 x2 y2 : ℤ}
    (h0 : c t1 x1 y1 = c t2 x2 y2) (h1 : c t1 (x1 + 1) y1 = c t2 (x2 + 1) y2)
    (h2 : c t1 (x1 - 1) y1 = c t2 (x2 - 1) y2) (h3 : c t1 x1 (y1 + 1) = c t2 x2 (y2 + 1))
    (h4 : c t1 x1 (y1 - 1) = c t2 x2 (y2 - 1)) : c (t1 + 1) x1 y1 = c (t2 + 1) x2 y2 := by
  dsimp only [c] at *; simp only [cell, h0, h1, h2, h3, h4]

lemma rule662_bit (b e w n s : Bool) :
    (662 : ℕ).testBit (b.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat)) =
      xor (xor b (xor (xor n s) (xor e w))) (xor (xor (n && s) (e && w)) ((xor n s) && (xor e w))) := by
  cases b <;> cases e <;> cases w <;> cases n <;> cases s <;> decide

def getRow (rs : List ℕ) (y : ℕ) : ℕ := rs.getD y 0

def stepRow (b n s : ℕ) : ℕ :=
  let e := b >>> 1
  let w := (b <<< 1) ||| ((b >>> 1) &&& 1)
  let u0 := n ^^^ s; let u1 := n &&& s
  let v0 := e ^^^ w; let v1 := e &&& w
  b ^^^ (u0 ^^^ v0) ^^^ (u1 ^^^ v1 ^^^ (u0 &&& v0))

def stepRowsAux (prev : ℕ) : List ℕ → List ℕ
  | [] => [stepRow 0 0 prev]
  | b :: rest => stepRow b (rest.headD 0) prev :: stepRowsAux b rest

def stepRows : List ℕ → List ℕ
  | [] => []
  | r0 :: rest => stepRow r0 (rest.headD 0) (rest.headD 0) :: stepRowsAux r0 rest

lemma getRow_stepRowsAux (prev : ℕ) (xs : List ℕ) (k : ℕ) :
    getRow (stepRowsAux prev xs) k =
      stepRow (getRow xs k) (getRow xs (k + 1)) (if k = 0 then prev else getRow xs (k - 1)) := by
  induction xs generalizing prev k with
  | nil => cases k <;> simp [stepRowsAux, getRow, show stepRow 0 0 0 = 0 by decide]
  | cons b rest ih =>
    rcases k with _ | _ | k
    · cases rest <;> simp [stepRowsAux, getRow]
    · simpa [stepRowsAux, getRow] using ih b 0
    · simpa [stepRowsAux, getRow] using ih b (k + 1)

lemma getRow_stepRows (r0 : ℕ) (rest : List ℕ) (y : ℕ) :
    getRow (stepRows (r0 :: rest)) y =
      stepRow (getRow (r0 :: rest) y) (getRow (r0 :: rest) (y + 1))
        (if y = 0 then getRow (r0 :: rest) 1 else getRow (r0 :: rest) (y - 1)) := by
  rcases y with _ | _ | k
  · cases rest <;> simp [stepRows, getRow]
  · simpa [stepRows, getRow] using getRow_stepRowsAux r0 rest 0
  · simpa [stepRows, getRow] using getRow_stepRowsAux r0 rest (k + 1)

def rowsAt : ℕ → List ℕ
  | 0 => [1]
  | t + 1 => stepRows (rowsAt t)

lemma rowsAt_ne_nil (t : ℕ) : rowsAt t ≠ [] := by
  induction t with
  | zero => simp [rowsAt]
  | succ t ih => cases h : rowsAt t <;> [exact (ih h).elim; simp [rowsAt, h, stepRows]]

lemma testBit_one_succ (k : ℕ) : (1 : ℕ).testBit (k + 1) = false :=
  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)))

lemma testBit_stepRow (b n s x : ℕ) :
    (stepRow b n s).testBit x =
      (662 : ℕ).testBit ((b.testBit x).toNat + 2 * ((b.testBit (x + 1)).toNat +
        (if x = 0 then b.testBit 1 else b.testBit (x - 1)).toNat +
        (n.testBit x).toNat + (s.testBit x).toNat)) := by
  have he : (b >>> 1).testBit x = b.testBit (x + 1) := by rw [Nat.testBit_shiftRight, Nat.add_comm]
  have hw : ((b <<< 1) ||| ((b >>> 1) &&& 1)).testBit x =
      if x = 0 then b.testBit 1 else b.testBit (x - 1) := by
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    cases x <;> simp [testBit_one_succ]
  simp only [stepRow, Nat.testBit_xor, Nat.testBit_and, he, hw]
  exact (rule662_bit _ _ _ _ _).symm

lemma cell_eq_rowsAt (t x y : ℕ) : c t (x : ℤ) (y : ℤ) = (getRow (rowsAt t) y).testBit x := by
  induction t generalizing x y with
  | zero =>
    cases y with
    | zero => cases x <;> [decide; (simp [c, cell, rowsAt, getRow, testBit_one_succ]; omega)]
    | succ y => simp [c, cell, rowsAt, getRow]; omega
  | succ t ih =>
    cases hr : rowsAt t with
    | nil => exact (rowsAt_ne_nil t hr).elim
    | cons r0 rest =>
      have hrow : getRow (rowsAt (t + 1)) y = stepRow (getRow (rowsAt t) y) (getRow (rowsAt t) (y + 1))
          (if y = 0 then getRow (rowsAt t) 1 else getRow (rowsAt t) (y - 1)) := by
        simp only [rowsAt, hr]; exact getRow_stepRows r0 rest y
      rw [hrow, testBit_stepRow]
      dsimp only [c] at ih ⊢; simp only [cell]
      have hw : cell 662 t ((x : ℤ) - 1) y =
          if x = 0 then (getRow (rowsAt t) y).testBit 1 else (getRow (rowsAt t) y).testBit (x - 1) := by
        cases x with
        | zero => simpa [show cell 662 t (-1) y = cell 662 t 1 y from cell_neg_x t 1 y] using ih 1 y
        | succ k => simpa [show ((k + 1 : ℕ) : ℤ) - 1 = k by push_cast; ring] using ih k y
      have hs : cell 662 t x ((y : ℤ) - 1) =
          (if y = 0 then getRow (rowsAt t) 1 else getRow (rowsAt t) (y - 1)).testBit x := by
        cases y with
        | zero => simpa [show cell 662 t x (-1) = cell 662 t x 1 from cell_neg_y t x 1] using ih x 1
        | succ k => simpa [show ((k + 1 : ℕ) : ℤ) - 1 = k by push_cast; ring] using ih x k
      rw [ih x y, show ((x : ℤ) + 1) = ((x + 1 : ℕ) : ℤ) by push_cast; ring, ih (x + 1) y, hw,
        show ((y : ℤ) + 1) = ((y + 1 : ℕ) : ℤ) by push_cast; ring, ih x (y + 1), hs]

def stepN : ℕ → List ℕ → List ℕ
  | 0, rs => rs
  | k + 1, rs => stepN k (stepRows rs)

lemma stepN_succ' (k : ℕ) (rs : List ℕ) : stepN (k + 1) rs = stepRows (stepN k rs) := by
  induction k generalizing rs with
  | zero => rfl
  | succ k ih => exact ih (stepRows rs)

lemma rowsAt_add (k t : ℕ) : rowsAt (k + t) = stepN k (rowsAt t) := by
  induction k with
  | zero => simp [stepN]
  | succ k ih => rw [Nat.succ_add, rowsAt, ih, stepN_succ']

def r30 : List ℕ :=
  [1343292485,573186080,268763137,134744712,67125312,35782786,16847889,8388776,4211968,2236424,
   1052993,524296,263232,139778,65808,32768,16453,8738,4100,2058,1025,546,256,128,64,34,16,8,5,2,1]

def r63 : List ℕ :=
  [15713531536327159759,7451899888427038069,4189942678322588331,2025878614878052317,
   1020886560237349482,537994713133176278,262261825947418299,126476089535321581,
   63876054714871723,33624531592893789,16391226143783915,7904755595957597,
   3992253419679466,2101533224555863,1024451633986490,494047224747357,
   249515838729963,131345826534710,64028227124203,30877951546717,15594739920618,
   8209114158423,4001764195258,1929871971677,974671245035,513069634870,
   250110262251,120616998237,60916952810,32066852183,15631891386,7538562397,
   3807309547,2004178230,976993259,471160157,237956842,125261143,61062074,
   29447517,14872299,7828790,3816427,1840477,929514,489303,238522,115029,
   58093,30578,14892,7194,3625,1910,930,448,226,119,58,29,13,6,3,1]

lemma rowsAt_30 : rowsAt 30 = r30 := by decide +kernel

lemma rowsAt_63 : rowsAt 63 = r63 := by
  rw [show (63 : ℕ) = 33 + 30 from rfl, rowsAt_add, rowsAt_30]; decide +kernel

def histFrom : ℕ → List ℕ → List (List ℕ)
  | 0, rs => [rs]
  | k + 1, rs => rs :: histFrom k (stepRows rs)

lemma histFrom_getD (k d t : ℕ) (hd : d ≤ k) :
    (histFrom k (rowsAt t)).getD d [] = rowsAt (t + d) := by
  induction d generalizing k t with
  | zero => cases k <;> simp [histFrom]
  | succ d ih =>
    rcases k with _ | k
    · omega
    · simp only [histFrom, List.getD_cons_succ]
      change (histFrom k (rowsAt (t + 1))).getD d [] = _
      rw [ih k (t + 1) (by omega), show t + 1 + d = t + (d + 1) by omega]

def checkInt (r1 r2 : List ℕ) (t : ℕ) : Bool :=
  (List.range (t - 22 + 1)).all fun y =>
    let k := t - 22 - y + 1
    getRow r1 y % 2 ^ k == getRow r2 y % 2 ^ k

def checkUp (r1 r2 : List ℕ) (t : ℕ) : Bool :=
  (List.range (t + 1)).all fun y =>
    if y < 11 then true else getRow r1 (y + 8) == getRow r2 y

def checkVper (r : List ℕ) (t : ℕ) : Bool :=
  (List.range (t - 28 + 1)).all fun y =>
    if y < 10 then true else
      let k := t - 28 - y + 1
      getRow r (y + 8) % 2 ^ k == getRow r y % 2 ^ k

def checkDper (r : List ℕ) (t : ℕ) : Bool :=
  (List.range (t + 1)).all fun y =>
    if y < 10 then true else (getRow r y >>> 18) == (getRow r (y + 8) >>> 10)

def countBits (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => countBits r k + (if r.testBit k then 1 else 0)

def countQuad (rs : List ℕ) (t : ℕ) : ℕ :=
  let rw (y : ℕ) : ℕ := (if (getRow rs y).testBit 0 then 1 else 0) + 2 * countBits (getRow rs y >>> 1) t
  rw 0 + 2 * ((List.range t).map fun k => rw (k + 1)).sum

def countSq11_18 (rs : List ℕ) : ℕ :=
  ((List.range 8).map fun dy => countBits (getRow rs (dy + 11) >>> 11) 8).sum

def checkEverything : Bool :=
  let h := histFrom 18 r63
  ((List.range 8).all fun i =>
    let t := 66 + i
    let rt := h.getD (3 + i) []
    let rt8 := h.getD (11 + i) []
    checkInt rt8 rt t && checkUp rt8 rt t && checkVper rt t && checkDper rt t)
  && (countQuad (h.getD 0 []) 63 == 5037)
  && (countQuad (h.getD 8 []) 71 == 6393)
  && (countQuad (h.getD 16 []) 79 == 7909)
  && (countSq11_18 (h.getD 8 []) == 40)

lemma check_everything_ok : checkEverything = true := by decide +kernel

def HInt (t : ℕ) : Prop := ∀ x y : ℤ, |x| + |y| ≤ (t : ℤ) - 22 → c (t + 8) x y = c t x y
def HUp (t : ℕ) : Prop := ∀ x y : ℤ, 11 ≤ y → c (t + 8) x (y + 8) = c t x y
def HVper (t : ℕ) : Prop := ∀ x y : ℤ, 10 ≤ y → |x| + y + 8 ≤ (t : ℤ) - 20 → c t x (y + 8) = c t x y
def HDper (t : ℕ) : Prop := ∀ x y : ℤ, 10 ≤ x → 10 ≤ y → c t (x + 8) y = c t x (y + 8)

lemma hRight_of_hUp {t : ℕ} (h : HUp t) (x y : ℤ) (hx : 11 ≤ x) : c (t + 8) (x + 8) y = c t x y := by
  rw [← cell_swap (t + 8) (x + 8) y, ← cell_swap t x y]; exact h y x hx

lemma checkInt_sound {t : ℕ} (ht : 22 ≤ t) (h : checkInt (rowsAt (t + 8)) (rowsAt t) t = true) : HInt t := by
  intro x y hxy
  rw [← cell_abs (t + 8) x y, ← cell_abs t x y]
  lift |x| to ℕ using abs_nonneg x with nx hnx
  lift |y| to ℕ using abs_nonneg y with ny hny
  rw [cell_eq_rowsAt, cell_eq_rowsAt]
  have hrow := List.all_eq_true.1 h ny (List.mem_range.2 (by omega))
  simp only [beq_iff_eq] at hrow
  have hkx : nx < t - 22 - ny + 1 := by omega
  have hm (r : List ℕ) : (getRow r ny % 2 ^ (t - 22 - ny + 1)).testBit nx = (getRow r ny).testBit nx := by
    rw [Nat.testBit_mod_two_pow]; simp [hkx]
  rw [← hm (rowsAt (t + 8)), ← hm (rowsAt t), hrow]

lemma checkUp_sound {t : ℕ} (h : checkUp (rowsAt (t + 8)) (rowsAt t) t = true) : HUp t := by
  intro x y hy
  rw [← cell_abs (t + 8) x (y + 8), ← cell_abs t x y, abs_of_nonneg (by omega : 0 ≤ y + 8), abs_of_nonneg (by omega : 0 ≤ y)]
  lift |x| to ℕ using abs_nonneg x with nx hnx
  lift y to ℕ using (by omega) with ny hny
  by_cases hyt : ny ≤ t
  · have hrow := List.all_eq_true.1 h ny (List.mem_range.2 (by omega))
    simp only [show ¬ny < 11 by omega, ↓reduceIte, beq_iff_eq] at hrow
    rw [show (ny : ℤ) + 8 = ((ny + 8 : ℕ) : ℤ) by push_cast; ring, cell_eq_rowsAt, cell_eq_rowsAt, hrow]
  · rw [cell_zero_outside (t + 8) nx (ny + 8) (by rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega),
      cell_zero_outside t nx ny (by rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)]

lemma checkVper_sound {t : ℕ} (ht : 28 ≤ t) (h : checkVper (rowsAt t) t = true) : HVper t := by
  intro x y hy hxy
  rw [← cell_abs t x (y + 8), ← cell_abs t x y, abs_of_nonneg (by omega : 0 ≤ y + 8), abs_of_nonneg (by omega : 0 ≤ y)]
  lift |x| to ℕ using abs_nonneg x with nx hnx
  lift y to ℕ using (by omega) with ny hny
  rw [show (ny : ℤ) + 8 = ((ny + 8 : ℕ) : ℤ) by push_cast; ring, cell_eq_rowsAt, cell_eq_rowsAt]
  have hrow := List.all_eq_true.1 h ny (List.mem_range.2 (by omega))
  simp only [show ¬ny < 10 by omega, ↓reduceIte, beq_iff_eq] at hrow
  have hkx : nx < t - 28 - ny + 1 := by omega
  have hm (m : ℕ) : (getRow (rowsAt t) m % 2 ^ (t - 28 - ny + 1)).testBit nx = (getRow (rowsAt t) m).testBit nx := by
    rw [Nat.testBit_mod_two_pow]; simp [hkx]
  rw [← hm (ny + 8), ← hm ny, hrow]

lemma checkDper_sound {t : ℕ} (h : checkDper (rowsAt t) t = true) : HDper t := by
  intro x y hx hy
  lift x to ℕ using (by omega) with nx hnx
  lift y to ℕ using (by omega) with ny hny
  by_cases hyt : ny ≤ t
  · have hrow := List.all_eq_true.1 h ny (List.mem_range.2 (by omega))
    simp only [show ¬ny < 10 by omega, ↓reduceIte, beq_iff_eq] at hrow
    obtain ⟨k, rfl⟩ : ∃ k, nx = k + 10 := ⟨nx - 10, by omega⟩
    rw [show ((k + 10 : ℕ) : ℤ) + 8 = ((k + 18 : ℕ) : ℤ) by push_cast; ring,
      show (ny : ℤ) + 8 = ((ny + 8 : ℕ) : ℤ) by push_cast; ring, cell_eq_rowsAt, cell_eq_rowsAt,
      show (getRow (rowsAt t) ny).testBit (k + 18) = (getRow (rowsAt t) ny >>> 18).testBit k by rw [Nat.testBit_shiftRight, Nat.add_comm 18 k],
      show (getRow (rowsAt t) (ny + 8)).testBit (k + 10) = (getRow (rowsAt t) (ny + 8) >>> 10).testBit k by rw [Nat.testBit_shiftRight, Nat.add_comm 10 k],
      hrow]
  · rw [cell_zero_outside t (nx + 8) ny (by rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega),
      cell_zero_outside t nx (ny + 8) (by rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)]

lemma base_invariants (t : ℕ) (ht1 : 66 ≤ t) (ht2 : t ≤ 73) : HInt t ∧ HUp t ∧ HVper t ∧ HDper t := by
  have hall := check_everything_ok
  simp only [checkEverything, ← rowsAt_63, Bool.and_eq_true] at hall
  have hstep := List.all_eq_true.1 hall.1.1.1.1 (t - 66) (List.mem_range.2 (by omega))
  simp only [show 66 + (t - 66) = t by omega, show 3 + (t - 66) = t - 63 by omega,
    show 11 + (t - 66) = t + 8 - 63 by omega, Bool.and_eq_true] at hstep
  rw [histFrom_getD 18 (t - 63) 63 (by omega), histFrom_getD 18 (t + 8 - 63) 63 (by omega),
    show 63 + (t - 63) = t by omega, show 63 + (t + 8 - 63) = t + 8 by omega] at hstep
  exact ⟨checkInt_sound (by omega) hstep.1.1.1, checkUp_sound hstep.1.1.2,
    checkVper_sound (by omega) hstep.1.2, checkDper_sound hstep.2⟩

lemma all_invariants (t : ℕ) (ht : 66 ≤ t) : HInt t ∧ HUp t ∧ HVper t ∧ HDper t := by
  induction t using Nat.strong_induction_on with | h m ih =>
  by_cases hbase : m ≤ 73
  · exact base_invariants m ht hbase
  · obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
    obtain ⟨hInt_t, hUp_t, hVper_t, hDper_t⟩ := ih t (by omega) (by omega)
    obtain ⟨hInt_7, hUp_7, hVper_7, hDper_7⟩ := ih (t - 7) (by omega) (by omega)
    have h7 : t - 7 + 8 = t + 1 := by omega
    have hInt7 : ∀ x y : ℤ, |x| + |y| ≤ ((t - 7 : ℕ) : ℤ) - 22 → c (t + 1) x y = c (t - 7) x y := by simpa [HInt, h7] using hInt_7
    have hUp7 : ∀ x y : ℤ, 11 ≤ y → c (t + 1) x (y + 8) = c (t - 7) x y := by simpa [HUp, h7] using hUp_7
    have hRight7 : ∀ x y : ℤ, 11 ≤ x → c (t + 1) (x + 8) y = c (t - 7) x y := fun x y hx => by simpa [h7] using hRight_of_hUp hUp_7 x y hx
    have hVper_next : HVper (t + 1) := fun x y hy hxy => by
      rw [← cell_abs (t + 1) x (y + 8), ← cell_abs (t + 1) x y, abs_of_nonneg (by omega : 0 ≤ y + 8), abs_of_nonneg (by omega : 0 ≤ y)]
      set ax := |x|; have hax0 : 0 ≤ ax := abs_nonneg x
      by_cases hy19 : 19 ≤ y
      · rw [hUp7 ax y (by omega), show c (t + 1) ax y = c (t - 7) ax (y - 8) by simpa [sub_add_cancel] using hUp7 ax (y - 8) (by omega)]
        simpa [sub_add_cancel] using hVper_7 ax (y - 8) (by omega) (by rw [abs_of_nonneg hax0]; omega)
      · by_cases hx19 : 19 ≤ ax
        · rw [show c (t + 1) ax (y + 8) = c (t - 7) (ax - 8) (y + 8) by simpa [sub_add_cancel] using hRight7 (ax - 8) (y + 8) (by omega),
            show c (t + 1) ax y = c (t - 7) (ax - 8) y by simpa [sub_add_cancel] using hRight7 (ax - 8) y (by omega)]
          exact hVper_7 (ax - 8) y hy (by rw [abs_of_nonneg (by omega)]; omega)
        · rw [hInt7 ax (y + 8) (by rw [abs_of_nonneg hax0, abs_of_nonneg (by omega)]; omega),
            hInt7 ax y (by rw [abs_of_nonneg hax0, abs_of_nonneg (by omega)]; omega)]
          exact hVper_7 ax y hy (by rw [abs_of_nonneg hax0]; omega)
    have hDper_next : HDper (t + 1) := fun x y hx hy => by
      by_cases h11 : 11 ≤ x ∧ 11 ≤ y
      · rw [hRight7 x y h11.1, hUp7 x y h11.2]
      · by_cases hy19 : 19 ≤ y
        · rw [show c (t + 1) (x + 8) y = c (t - 7) (x + 8) (y - 8) by simpa [sub_add_cancel] using hUp7 (x + 8) (y - 8) (by omega),
            hUp7 x y (by omega)]
          simpa [sub_add_cancel] using hDper_7 x (y - 8) hx (by omega)
        · by_cases hx19 : 19 ≤ x
          · rw [hRight7 x y (by omega),
              show c (t + 1) x (y + 8) = c (t - 7) (x - 8) (y + 8) by simpa [sub_add_cancel] using hRight7 (x - 8) (y + 8) (by omega)]
            simpa [sub_add_cancel] using hDper_7 (x - 8) y (by omega) hy
          · rw [hInt7 (x + 8) y (by rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega),
              hInt7 x (y + 8) (by rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)]
            exact hDper_7 x y hx hy
    have hInt_next : HInt (t + 1) := fun x y hxy => by
      have hpt : ∀ u v : ℤ, |u| + |v| ≤ (t : ℤ) - 20 → c (t + 8) u v = c t u v := fun u v huv => by
        by_cases hin : |u| + |v| ≤ (t : ℤ) - 22
        · exact hInt_t u v hin
        · rw [← cell_abs (t + 8) u v, ← cell_abs t u v]
          have hsym (a b : ℤ) (ha : 0 ≤ a) (hb : 19 ≤ b) (hab : a + b ≤ (t : ℤ) - 20) : c (t + 8) a b = c t a b := by
            rw [show c (t + 8) a b = c t a (b - 8) by simpa [sub_add_cancel] using hUp_t a (b - 8) (by omega)]
            symm; simpa [sub_add_cancel] using hVper_t a (b - 8) (by omega) (by rw [abs_of_nonneg ha]; omega)
          rcases le_total |u| |v| with h | h
          · exact hsym |u| |v| (abs_nonneg u) (by omega) huv
          · rw [← cell_swap (t + 8) |u| |v|, ← cell_swap t |u| |v|]
            exact hsym |v| |u| (abs_nonneg v) (by omega) (by omega)
      have hnb (dx dy : ℤ) (hd : |dx| + |dy| ≤ 1) : |x + dx| + |y + dy| ≤ (t : ℤ) - 20 := by
        push_cast at hxy; linarith [abs_add_le x dx, abs_add_le y dy]
      exact cell_local (hpt x y (by omega))
        (hpt (x + 1) y (by simpa using hnb 1 0 (by norm_num)))
        (hpt (x - 1) y (by simpa [sub_eq_add_neg] using hnb (-1) 0 (by norm_num)))
        (hpt x (y + 1) (by simpa using hnb 0 1 (by norm_num)))
        (hpt x (y - 1) (by simpa [sub_eq_add_neg] using hnb 0 (-1) (by norm_num)))
    have hUp_next : HUp (t + 1) := fun x y hy => by
      have hpt : ∀ u v : ℤ, 10 ≤ v → c (t + 8) u (v + 8) = c t u v := fun u v hv => by
        by_cases hv11 : 11 ≤ v
        · exact hUp_t u v hv11
        · obtain rfl : v = 10 := by omega
          rw [← cell_abs (t + 8) u (10 + 8), ← cell_abs t u 10,
            abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 10 + 8), abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 10)]
          set au := |u|; have hau0 : 0 ≤ au := abs_nonneg u
          by_cases hau19 : 19 ≤ au
          · rw [show c (t + 8) au (10 + 8) = c t (au - 8) (10 + 8) by simpa [sub_add_cancel] using hRight_of_hUp hUp_t (au - 8) (10 + 8) (by omega)]
            symm; simpa [sub_add_cancel] using hDper_t (au - 8) 10 (by omega) (by omega)
          · rw [hInt_t au (10 + 8) (by rw [abs_of_nonneg hau0, abs_of_nonneg (by norm_num)]; omega)]
            exact hVper_t au 10 (by omega) (by rw [abs_of_nonneg hau0]; omega)
      exact cell_local (hpt x y (by omega)) (hpt (x + 1) y (by omega)) (hpt (x - 1) y (by omega))
        (by simpa [add_assoc, add_comm, add_left_comm] using hpt x (y + 1) (by omega))
        (by simpa [show y - 1 + 8 = y + 8 - 1 by ring] using hpt x (y - 1) (by omega))
    exact ⟨hInt_next, hUp_next, hVper_next, hDper_next⟩

def wt (k : ℕ) : ℕ := if k = 0 then 1 else 2
def qf (t x y : ℕ) : ℕ := if c t x y then wt x * wt y else 0
def qBox (t a1 a2 b1 b2 : ℕ) : ℕ := ∑ x ∈ Ico a1 a2, ∑ y ∈ Ico b1 b2, qf t x y

lemma sum_symm (t : ℕ) (g : ℤ → ℕ) (hg : ∀ z, g (-z) = g z) :
    (∑ i ∈ range (2 * t + 1), g ((i : ℤ) - t)) = ∑ k ∈ range (t + 1), wt k * g k := by
  rw [show 2 * t + 1 = t + (t + 1) by omega, sum_range_add]
  have h1 : (∑ i ∈ range t, g ((i : ℤ) - t)) = ∑ k ∈ range t, g ((k + 1 : ℕ) : ℤ) :=
    sum_bij (fun i _ => t - 1 - i)
      (fun i hi => mem_range.2 (by rw [mem_range] at hi; omega))
      (fun i1 h1 i2 h2 h => by rw [mem_range] at h1 h2; omega)
      (fun k hk => ⟨t - 1 - k, mem_range.2 (by rw [mem_range] at hk; omega), by rw [mem_range] at hk; omega⟩)
      fun i hi => by rw [mem_range] at hi; rw [← hg]; congr 1; omega
  have h2 : (∑ i ∈ range (t + 1), g (((t + i : ℕ) : ℤ) - t)) = g 0 + ∑ k ∈ range t, g ((k + 1 : ℕ) : ℤ) := by
    rw [sum_range_succ']; simp [add_comm]
  rw [h1, h2, sum_range_succ']
  simp only [wt, ↓reduceIte, Nat.succ_ne_zero, one_mul, ← mul_sum, Nat.cast_zero]; ring

lemma onCount_eq_qBox (t : ℕ) : onCount 662 t = qBox t 0 (t + 1) 0 (t + 1) := by
  unfold onCount qBox
  simp only [← range_eq_Ico]
  rw [sum_symm t (fun z => ∑ j ∈ range (2 * t + 1), if cell 662 t z ((j : ℤ) - t) then 1 else 0)
    fun x => sum_congr rfl fun j _ => by simp only [← cell_neg_x t x]]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_symm t (fun z => if cell 662 t x z then 1 else 0) fun y => by simp only [← cell_neg_y t x y], mul_sum]
  refine sum_congr rfl fun y _ => ?_
  unfold qf c; split_ifs <;> ring

lemma qBox_swap (t a1 a2 b1 b2 : ℕ) : qBox t a1 a2 b1 b2 = qBox t b1 b2 a1 a2 := by
  unfold qBox; rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [qf, cell_swap, mul_comm]

lemma qBox_split_x (t a b d b1 b2 : ℕ) (hab : a ≤ b) (hbd : b ≤ d) :
    qBox t a d b1 b2 = qBox t a b b1 b2 + qBox t b d b1 b2 :=
  (sum_Ico_consecutive _ hab hbd).symm

lemma qBox_split_y (t a1 a2 a b d : ℕ) (hab : a ≤ b) (hbd : b ≤ d) :
    qBox t a1 a2 a d = qBox t a1 a2 a b + qBox t a1 a2 b d := by
  rw [qBox_swap, qBox_split_x _ _ _ _ _ _ hab hbd, qBox_swap t a b, qBox_swap t b d]

lemma qBox_ext_x {t m : ℕ} (htm : t + 1 ≤ m) (b1 b2 : ℕ) : qBox t 0 m b1 b2 = qBox t 0 (t + 1) b1 b2 := by
  rw [qBox_split_x t 0 (t + 1) m b1 b2 (by omega) htm,
    show qBox t (t + 1) m b1 b2 = 0 from sum_eq_zero fun x hx => sum_eq_zero fun y _ => by
      rw [mem_Ico] at hx
      simp [qf, cell_zero_outside t x y (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; omega)],
    add_zero]

lemma qBox_up {t : ℕ} (ht : 66 ≤ t) (a1 a2 b1 b2 : ℕ) (hb : 11 ≤ b1) :
    qBox (t + 8) a1 a2 (b1 + 8) (b2 + 8) = qBox t a1 a2 b1 b2 := by
  unfold qBox
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_Ico_add' (fun y => qf (t + 8) x y) b1 b2 8]
  refine sum_congr rfl fun y hy => ?_
  rw [mem_Ico] at hy
  have hup := (all_invariants t ht).2.1 x y (by omega)
  simp only [qf, show ((y + 8 : ℕ) : ℤ) = (y : ℤ) + 8 by push_cast; ring, hup, show wt (y + 8) = wt y by simp [wt]; omega]

lemma qBox_right {t : ℕ} (ht : 66 ≤ t) (a1 a2 b1 b2 : ℕ) (ha : 11 ≤ a1) :
    qBox (t + 8) (a1 + 8) (a2 + 8) b1 b2 = qBox t a1 a2 b1 b2 := by
  rw [qBox_swap, qBox_up ht b1 b2 a1 a2 ha, qBox_swap]

lemma qBox_int {t : ℕ} (ht : 66 ≤ t) {a1 a2 b1 b2 : ℕ} (ha : a2 ≤ 19) (hb : b2 ≤ 19) :
    qBox (t + 8) a1 a2 b1 b2 = qBox t a1 a2 b1 b2 := by
  unfold qBox
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  rw [mem_Ico] at hx hy
  simp only [qf, (all_invariants t ht).1 x y (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; omega)]

lemma onCount_step8 {t : ℕ} (ht : 66 ≤ t) :
    onCount 662 (t + 8) = onCount 662 t + qBox t 0 (t + 1) 11 19 + qBox t 11 19 0 19 := by
  rw [onCount_eq_qBox (t + 8), onCount_eq_qBox t]
  have h1 := qBox_split_y (t + 8) 0 (t + 8 + 1) 0 19 (t + 8 + 1) (by omega) (by omega)
  have h2 : qBox (t + 8) 0 (t + 8 + 1) 19 (t + 8 + 1) = qBox t 0 (t + 1) 11 (t + 1) := by
    rw [show (19 : ℕ) = 11 + 8 from rfl, qBox_up ht 0 (t + 8 + 1) 11 (t + 1) (by omega), qBox_ext_x (by omega)]
  have h3 := qBox_split_x (t + 8) 0 19 (t + 8 + 1) 0 19 (by omega) (by omega)
  have h4 : qBox (t + 8) 19 (t + 8 + 1) 0 19 = qBox t 11 (t + 1) 0 19 := by
    rw [show (19 : ℕ) = 11 + 8 from rfl, qBox_right ht 11 (t + 1) 0 19 (by omega)]
  have h5 := qBox_int ht (a1 := 0) (b1 := 0) (le_refl 19) (le_refl 19)
  have h6 := qBox_split_y t 0 (t + 1) 0 19 (t + 1) (by omega) (by omega)
  have h7 := qBox_split_y t 0 (t + 1) 11 19 (t + 1) (by omega) (by omega)
  have h8 := qBox_split_x t 0 19 (t + 1) 0 19 (by omega) (by omega)
  have h9 := qBox_split_x t 11 19 (t + 1) 0 19 (by omega) (by omega)
  omega

lemma strip_step8 {t : ℕ} (ht : 66 ≤ t) :
    qBox (t + 8) 0 (t + 8 + 1) 11 19 = qBox t 0 (t + 1) 11 19 + qBox t 11 19 11 19 := by
  have h1 := qBox_split_x (t + 8) 0 19 (t + 8 + 1) 11 19 (by omega) (by omega)
  have h2 := qBox_int ht (a1 := 0) (b1 := 11) (le_refl 19) (le_refl 19)
  have h3 : qBox (t + 8) 19 (t + 8 + 1) 11 19 = qBox t 11 (t + 1) 11 19 := by
    rw [show (19 : ℕ) = 11 + 8 from rfl, qBox_right ht 11 (t + 1) 11 19 (by omega)]
  have h4 := qBox_split_x t 0 19 (t + 1) 11 19 (by omega) (by omega)
  have h5 := qBox_split_x t 11 19 (t + 1) 11 19 (by omega) (by omega)
  omega

lemma onCount_second_diff {t : ℕ} (ht : 66 ≤ t) :
    onCount 662 (t + 16) + onCount 662 t = 2 * onCount 662 (t + 8) + qBox t 11 19 11 19 := by
  have h1 := onCount_step8 ht
  have h2 := onCount_step8 (t := t + 8) (by omega)
  have h3 := strip_step8 ht
  have h4 := qBox_int ht (a1 := 11) (b1 := 0) (le_refl 19) (le_refl 19)
  rw [show t + 8 + 8 = t + 16 by omega] at h2
  omega

lemma sq_const (k : ℕ) (hk : 8 ≤ k) : qBox (8 * k + 7) 11 19 11 19 = qBox 71 11 19 11 19 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 8 := ⟨k - 8, by omega⟩
  clear hk
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 8 * (m + 1 + 8) + 7 = (8 * (m + 8) + 7) + 8 by omega,
      qBox_int (by omega) (le_refl 19) (le_refl 19), ih]

lemma countBits_eq_sum (r m : ℕ) : countBits r m = ∑ k ∈ range m, if r.testBit k then 1 else 0 := by
  induction m with
  | zero => simp [countBits]
  | succ m ih => rw [countBits, sum_range_succ, ih]

lemma list_sum_map_range (n : ℕ) (f : ℕ → ℕ) : ((List.range n).map f).sum = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, sum_range_succ, ih]; simp

lemma onCount_eq_countQuad (t : ℕ) : onCount 662 t = countQuad (rowsAt t) t := by
  rw [onCount_eq_qBox]; unfold qBox countQuad
  simp only [← range_eq_Ico]
  rw [sum_comm, sum_range_succ', list_sum_map_range]
  have hrow (y : ℕ) : (∑ x ∈ range (t + 1), qf t x y) =
      wt y * ((if (getRow (rowsAt t) y).testBit 0 then 1 else 0) + 2 * countBits (getRow (rowsAt t) y >>> 1) t) := by
    rw [sum_range_succ', countBits_eq_sum]
    have h0 : qf t 0 y = wt y * if (getRow (rowsAt t) y).testBit 0 then 1 else 0 := by
      unfold qf; simp only [wt, ↓reduceIte, one_mul, cell_eq_rowsAt t 0 y]; split_ifs <;> ring
    have hs : (∑ k ∈ range t, qf t (k + 1) y) = wt y * (2 * ∑ k ∈ range t, if (getRow (rowsAt t) y >>> 1).testBit k then 1 else 0) := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      unfold qf; simp only [wt, Nat.succ_ne_zero, ↓reduceIte, cell_eq_rowsAt t (k + 1) y, Nat.testBit_shiftRight, Nat.add_comm 1 k]
      split_ifs <;> ring
    rw [h0, hs, mul_add, add_comm]
  rw [hrow 0, mul_sum, add_comm]; simp only [wt, ↓reduceIte, one_mul]
  exact congrArg (_ + ·) (sum_congr rfl fun k _ => by rw [hrow (k + 1)]; simp [wt])

lemma qBox_sq_eq (t : ℕ) : qBox t 11 19 11 19 = 4 * countSq11_18 (rowsAt t) := by
  unfold qBox countSq11_18
  rw [sum_comm, show (19 : ℕ) = 8 + 11 from rfl,
    ← sum_Ico_add' (fun y => ∑ x ∈ Ico 11 (8 + 11), qf t x y) 0 8 11, ← range_eq_Ico,
    list_sum_map_range, mul_sum]
  refine sum_congr rfl fun dy _ => ?_
  rw [← sum_Ico_add' (fun x => qf t x (dy + 11)) 0 8 11, ← range_eq_Ico, countBits_eq_sum, mul_sum]
  refine sum_congr rfl fun dx _ => ?_
  unfold qf wt
  simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
  rw [cell_eq_rowsAt t (dx + 11) (dy + 11), Nat.testBit_shiftRight, Nat.add_comm 11 dx]
  split_ifs <;> rfl

lemma base_counts :
    onCount 662 63 = 5037 ∧ onCount 662 71 = 6393 ∧ onCount 662 79 = 7909 ∧ qBox 71 11 19 11 19 = 160 := by
  have hall := check_everything_ok
  simp only [checkEverything, ← rowsAt_63, Bool.and_eq_true, beq_iff_eq] at hall
  rw [histFrom_getD 18 0 63 (by omega), histFrom_getD 18 8 63 (by omega), histFrom_getD 18 16 63 (by omega)] at hall
  rw [onCount_eq_countQuad 63, onCount_eq_countQuad 71, onCount_eq_countQuad 79, qBox_sq_eq 71]
  exact ⟨hall.1.1.1.2, hall.1.1.2, hall.1.2, by linarith [hall.2]⟩

lemma onCount_8k_7 (k : ℕ) (hk : 7 ≤ k) : onCount 662 (8 * k + 7) = 80 * k ^ 2 + 156 * k + 25 := by
  obtain ⟨h63, h71, h79, hsq71⟩ := base_counts
  rcases eq_or_ne k 7 with rfl | h7
  · exact h63
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 8 := ⟨k - 8, by omega⟩
    clear hk h7
    induction m using Nat.strong_induction_on with | h m ih =>
    match m with
    | 0 => exact h71
    | 1 => exact h79
    | r + 2 =>
      have hr0 := ih r (by omega)
      have hr1 := ih (r + 1) (by omega)
      have hsd := onCount_second_diff (t := 8 * (r + 8) + 7) (by omega)
      rw [sq_const (r + 8) (by omega), hsq71,
        show 8 * (r + 8) + 7 + 16 = 8 * (r + 2 + 8) + 7 by omega,
        show 8 * (r + 8) + 7 + 8 = 8 * (r + 1 + 8) + 7 by omega, hr0, hr1] at hsd
      nlinarith

end OMA.P_oeis_a273389

theorem OMA.solution : type_of% @OMA.S_oeis_a273389.main := fun n hn => by
  unfold OMA.S_oeis_a273389.a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  have hm : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have hm6 : 2 ^ (m + 6) = 64 * 2 ^ m := by ring
  rw [show 2 ^ (m + 6) - 1 = 8 * (8 * 2 ^ m - 1) + 7 by omega,
    OMA.P_oeis_a273389.onCount_8k_7 (8 * 2 ^ m - 1) (by omega),
    show m + 6 - 1 = m + 5 by omega]
  push_cast [show 1 ≤ 8 * 2 ^ m by omega]
  rw [show (4 : ℚ) ^ (m + 5) = ((2 : ℚ) ^ (m + 5)) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
    show (2 : ℚ) ^ (m + 5) = 32 * (2 : ℚ) ^ m by ring]
  ring
