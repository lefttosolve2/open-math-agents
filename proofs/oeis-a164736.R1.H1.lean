import OMAReductions.R_oeis_a164736_R1
import Mathlib

namespace A164736

structure CVec where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  c6 : ℕ
  c7 : ℕ
  c8 : ℕ
  c9 : ℕ
  deriving DecidableEq

lemma CVec.ext {a b : CVec}
    (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3) (h4 : a.c4 = b.c4)
    (h5 : a.c5 = b.c5) (h6 : a.c6 = b.c6) (h7 : a.c7 = b.c7) (h8 : a.c8 = b.c8) (h9 : a.c9 = b.c9) :
    a = b := by
  cases a; cases b; simp_all

namespace CVec

def sum (v : CVec) : ℕ :=
  v.c0 + v.c1 + v.c2 + v.c3 + v.c4 + v.c5 + v.c6 + v.c7 + v.c8 + v.c9

def posSum (v : CVec) : ℕ :=
  v.c1 + v.c2 + v.c3 + v.c4 + v.c5 + v.c6 + v.c7 + v.c8 + v.c9

def get (v : CVec) : ℕ → ℕ
  | 0 => v.c0 | 1 => v.c1 | 2 => v.c2 | 3 => v.c3 | 4 => v.c4
  | 5 => v.c5 | 6 => v.c6 | 7 => v.c7 | 8 => v.c8 | 9 => v.c9
  | _ => 0

def dMin (v : CVec) : ℕ :=
  if v.c1 > 0 then 1 else if v.c2 > 0 then 2 else if v.c3 > 0 then 3 else
  if v.c4 > 0 then 4 else if v.c5 > 0 then 5 else if v.c6 > 0 then 6 else
  if v.c7 > 0 then 7 else if v.c8 > 0 then 8 else 9

def dMax (v : CVec) : ℕ :=
  if v.c9 > 0 then 9 else if v.c8 > 0 then 8 else if v.c7 > 0 then 7 else
  if v.c6 > 0 then 6 else if v.c5 > 0 then 5 else if v.c4 > 0 then 4 else
  if v.c3 > 0 then 3 else if v.c2 > 0 then 2 else 1

def ofList (L : List ℕ) : CVec :=
  { c0 := L.count 0, c1 := L.count 1, c2 := L.count 2, c3 := L.count 3, c4 := L.count 4,
    c5 := L.count 5, c6 := L.count 6, c7 := L.count 7, c8 := L.count 8, c9 := L.count 9 }

def toAscList (v : CVec) : List ℕ :=
  List.replicate v.c0 0 ++ List.replicate v.c1 1 ++ List.replicate v.c2 2 ++
  List.replicate v.c3 3 ++ List.replicate v.c4 4 ++ List.replicate v.c5 5 ++
  List.replicate v.c6 6 ++ List.replicate v.c7 7 ++ List.replicate v.c8 8 ++
  List.replicate v.c9 9

lemma length_toAscList (v : CVec) : v.toAscList.length = v.sum := by
  simp [toAscList, sum]; omega

def diffSeq (m : ℕ) (S : List ℕ) : List ℕ :=
  (List.range m).map fun i => S.getD (S.length - 1 - i) 0 - S.getD i 0
end CVec
end A164736

namespace A164736
namespace CVec
lemma dMin_bounds (v : CVec) : 1 ≤ v.dMin ∧ v.dMin ≤ 9 := by
  unfold dMin; split_ifs <;> omega
lemma dMax_bounds (v : CVec) : 1 ≤ v.dMax ∧ v.dMax ≤ 9 := by
  unfold dMax; split_ifs <;> omega
lemma dMin_pos {v : CVec} (hpos : 0 < v.posSum) : 0 < v.get v.dMin := by
  unfold dMin posSum at *
  split_ifs <;> simp_all [get]
lemma dMax_pos {v : CVec} (hpos : 0 < v.posSum) : 0 < v.get v.dMax := by
  unfold dMax posSum at *
  split_ifs <;> simp_all [get]
lemma dMin_le_dMax {v : CVec} (hpos : 0 < v.posSum) : v.dMin ≤ v.dMax := by
  unfold dMin dMax posSum at *
  split_ifs <;> omega
lemma get_eq_zero_of_lt_dMin {v : CVec} {k : ℕ} (hk1 : 1 ≤ k) (hk : k < v.dMin) :
    v.get k = 0 := by
  have hk9 : k < 9 := lt_of_lt_of_le hk (dMin_bounds v).2
  unfold dMin at hk
  split_ifs at hk <;> interval_cases k <;> simp_all [get]
lemma get_eq_zero_of_gt_dMax {v : CVec} {k : ℕ} (hk9 : k ≤ 9) (hk : v.dMax < k) :
    v.get k = 0 := by
  have hk1 : 1 < k := lt_of_le_of_lt (dMax_bounds v).1 hk
  unfold dMax at hk
  split_ifs at hk <;> interval_cases k <;> simp_all [get]
lemma ite_dMin_le {v : CVec} (hpos : 0 < v.posSum) (k : ℕ) :
    (if v.dMin = k then 1 else 0) ≤ v.get k := by
  split_ifs with h
  · subst h; exact dMin_pos hpos
  · exact Nat.zero_le _
lemma ite_dMax_le {v : CVec} (hpos : 0 < v.posSum) (k : ℕ) :
    (if v.dMax = k then 1 else 0) ≤ v.get k := by
  split_ifs with h
  · subst h; exact dMax_pos hpos
  · exact Nat.zero_le _
def digitCounts (p : ℕ) (v : CVec) : CVec :=
  let dm := v.dMin
  let dx := v.dMax
  { c0 := (v.c9 - if dx = 9 then 1 else 0) + (if dm = 1 then 1 else 0)
    c1 := (if dx = 9 then 1 else 0) + (v.c8 - if dx = 8 then 1 else 0) +
          (if dm = 2 then 1 else 0) + (v.c1 - if dm = 1 then 1 else 0)
    c2 := (if dx = 8 then 1 else 0) + (v.c7 - if dx = 7 then 1 else 0) +
          (if dm = 3 then 1 else 0) + (v.c2 - if dm = 2 then 1 else 0)
    c3 := (if dx = 7 then 1 else 0) + (v.c6 - if dx = 6 then 1 else 0) +
          (if dm = 4 then 1 else 0) + (v.c3 - if dm = 3 then 1 else 0)
    c4 := (if dx = 6 then 1 else 0) + (v.c5 - if dx = 5 then 1 else 0) +
          (if dm = 5 then 1 else 0) + (v.c4 - if dm = 4 then 1 else 0)
    c5 := (if dx = 5 then 1 else 0) + (v.c4 - if dx = 4 then 1 else 0) +
          (if dm = 6 then 1 else 0) + (v.c5 - if dm = 5 then 1 else 0)
    c6 := (if dx = 4 then 1 else 0) + (v.c3 - if dx = 3 then 1 else 0) +
          (if dm = 7 then 1 else 0) + (v.c6 - if dm = 6 then 1 else 0)
    c7 := (if dx = 3 then 1 else 0) + (v.c2 - if dx = 2 then 1 else 0) +
          (if dm = 8 then 1 else 0) + (v.c7 - if dm = 7 then 1 else 0)
    c8 := (if dx = 2 then 1 else 0) + (v.c1 - if dx = 1 then 1 else 0) +
          (if dm = 9 then 1 else 0) + (v.c8 - if dm = 8 then 1 else 0)
    c9 := (if dx = 1 then 1 else 0) + (2 * v.c0 + p) + (v.c9 - if dm = 9 then 1 else 0) }
lemma sum_digitCounts {p : ℕ} {v : CVec} (hpos : 0 < v.posSum) :
    (digitCounts p v).sum = 2 * v.sum + p := by
  have ⟨hdm1, hdm9⟩ := dMin_bounds v
  have ⟨hdx1, hdx9⟩ := dMax_bounds v
  have m1 := ite_dMin_le hpos 1; have m2 := ite_dMin_le hpos 2; have m3 := ite_dMin_le hpos 3
  have m4 := ite_dMin_le hpos 4; have m5 := ite_dMin_le hpos 5; have m6 := ite_dMin_le hpos 6
  have m7 := ite_dMin_le hpos 7; have m8 := ite_dMin_le hpos 8; have m9 := ite_dMin_le hpos 9
  have x1 := ite_dMax_le hpos 1; have x2 := ite_dMax_le hpos 2; have x3 := ite_dMax_le hpos 3
  have x4 := ite_dMax_le hpos 4; have x5 := ite_dMax_le hpos 5; have x6 := ite_dMax_le hpos 6
  have x7 := ite_dMax_le hpos 7; have x8 := ite_dMax_le hpos 8; have x9 := ite_dMax_le hpos 9
  simp only [get] at m1 m2 m3 m4 m5 m6 m7 m8 m9 x1 x2 x3 x4 x5 x6 x7 x8 x9
  unfold digitCounts sum
  dsimp only
  generalize v.dMin = dm at *
  generalize v.dMax = dx at *
  omega

def nextCVec (p : ℕ) (v : CVec) : CVec :=
  ofList (diffSeq v.sum (digitCounts p v).toAscList)

def addDiff (acc : CVec) (d k : ℕ) : CVec :=
  match d with
  | 0 => { acc with c0 := acc.c0 + k }
  | 1 => { acc with c1 := acc.c1 + k }
  | 2 => { acc with c2 := acc.c2 + k }
  | 3 => { acc with c3 := acc.c3 + k }
  | 4 => { acc with c4 := acc.c4 + k }
  | 5 => { acc with c5 := acc.c5 + k }
  | 6 => { acc with c6 := acc.c6 + k }
  | 7 => { acc with c7 := acc.c7 + k }
  | 8 => { acc with c8 := acc.c8 + k }
  | _ => { acc with c9 := acc.c9 + k }
def mergeBlocks : ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → CVec → CVec
  | 0, _, _, _, acc => acc
  | _ + 1, _, [], _, acc => acc
  | _ + 1, _, _, [], acc => acc
  | fuel + 1, rem, (h, ch) :: hs, (l, cl) :: ls, acc =>
      if rem = 0 then acc
      else if ch = 0 then mergeBlocks fuel rem hs ((l, cl) :: ls) acc
      else if cl = 0 then mergeBlocks fuel rem ((h, ch) :: hs) ls acc
      else if ch ≤ cl then
        if rem ≤ ch then addDiff acc (h - l) rem
        else mergeBlocks fuel (rem - ch) hs ((l, cl - ch) :: ls) (addDiff acc (h - l) ch)
      else
        if rem ≤ cl then addDiff acc (h - l) rem
        else mergeBlocks fuel (rem - cl) ((h, ch - cl) :: hs) ls (addDiff acc (h - l) cl)
lemma mb_nil_h (fuel rem : ℕ) (L : List (ℕ × ℕ)) (acc : CVec) :
    mergeBlocks fuel rem [] L acc = acc := by
  cases fuel <;> rfl
lemma mb_nil_l (fuel rem : ℕ) (H : List (ℕ × ℕ)) (acc : CVec) :
    mergeBlocks fuel rem H [] acc = acc := by
  cases fuel <;> cases H <;> rfl
lemma mb_done (fuel : ℕ) (H L : List (ℕ × ℕ)) (acc : CVec) :
    mergeBlocks (fuel + 1) 0 H L acc = acc := by
  cases H with
  | nil => rfl
  | cons hd tl =>
    cases hd
    cases L with
    | nil => rfl
    | cons hd2 tl2 =>
      cases hd2
      simp [mergeBlocks]
lemma mb_skip_h (fuel rem h : ℕ) (hs : List (ℕ × ℕ)) (l cl : ℕ) (ls : List (ℕ × ℕ)) (acc : CVec) :
    mergeBlocks (fuel + 1) rem ((h, 0) :: hs) ((l, cl) :: ls) acc =
      mergeBlocks fuel rem hs ((l, cl) :: ls) acc := by
  rcases Nat.eq_zero_or_pos rem with rfl | hpos
  · rw [mb_done]
    cases fuel with
    | zero => rfl
    | succ f => exact (mb_done f hs ((l, cl) :: ls) acc).symm
  · conv_lhs => unfold mergeBlocks
    rw [if_neg (by omega), if_pos rfl]
lemma mb_skip_l (fuel rem h ch : ℕ) (hs : List (ℕ × ℕ)) (l : ℕ) (ls : List (ℕ × ℕ)) (acc : CVec) :
    mergeBlocks (fuel + 1) rem ((h, ch) :: hs) ((l, 0) :: ls) acc =
      mergeBlocks fuel rem ((h, ch) :: hs) ls acc := by
  rcases Nat.eq_zero_or_pos rem with rfl | hpos
  · rw [mb_done]
    cases fuel with
    | zero => rfl
    | succ f => exact (mb_done f ((h, ch) :: hs) ls acc).symm
  · conv_lhs => unfold mergeBlocks
    rw [if_neg (by omega)]
    rcases Nat.eq_zero_or_pos ch with rfl | hch
    · rw [if_pos rfl]
      cases fuel with
      | zero => rfl
      | succ f =>
        cases hs with
        | nil =>
          rw [mb_nil_h]
          cases ls with
          | nil => rw [mb_nil_l]
          | cons q qs =>
            cases q
            rw [mb_skip_h, mb_nil_h]
        | cons p1 ps1 =>
          cases p1
          rw [mb_skip_l]
          cases ls with
          | nil => rw [mb_nil_l, mb_nil_l]
          | cons q qs =>
            cases q
            conv_rhs => unfold mergeBlocks
            rw [if_neg (by omega), if_pos rfl]
    · rw [if_neg (by omega), if_pos rfl]
lemma mb_end {fuel rem h ch l cl : ℕ} {hs ls : List (ℕ × ℕ)} {acc : CVec}
    (hrem : 0 < rem) (hch : rem ≤ ch) (hcl : rem ≤ cl) :
    mergeBlocks (fuel + 1) rem ((h, ch) :: hs) ((l, cl) :: ls) acc =
      addDiff acc (h - l) rem := by
  conv_lhs => unfold mergeBlocks
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  by_cases hle : ch ≤ cl <;> simp [hle, hch, hcl]
lemma mb_step_h {fuel rem h ch l cl : ℕ} {hs ls : List (ℕ × ℕ)} {acc : CVec}
    (hch : 0 < ch) (hle : ch ≤ cl) (hcont : ch < rem) :
    mergeBlocks (fuel + 1) rem ((h, ch) :: hs) ((l, cl) :: ls) acc =
      mergeBlocks fuel (rem - ch) hs ((l, cl - ch) :: ls) (addDiff acc (h - l) ch) := by
  conv_lhs => unfold mergeBlocks
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hle, if_neg (by omega)]
lemma mb_step_eq {fuel rem h ch l cl : ℕ} {hs ls : List (ℕ × ℕ)} {acc : CVec}
    (hch : 0 < ch) (heq : ch = cl) (hcont : ch < rem) :
    mergeBlocks (fuel + 2) rem ((h, ch) :: hs) ((l, cl) :: ls) acc =
      mergeBlocks fuel (rem - ch) hs ls (addDiff acc (h - l) ch) := by
  subst heq
  rw [mb_step_h hch (Nat.le_refl _) hcont, Nat.sub_self]
  cases hs with
  | nil => rw [mb_nil_h, mb_nil_h]
  | cons p1 ps1 =>
    cases p1
    rw [mb_skip_l]
lemma mb_step_l {fuel rem h ch l cl : ℕ} {hs ls : List (ℕ × ℕ)} {acc : CVec}
    (hcl : 0 < cl) (hlt : cl < ch) (hcont : cl < rem) :
    mergeBlocks (fuel + 1) rem ((h, ch) :: hs) ((l, cl) :: ls) acc =
      mergeBlocks fuel (rem - cl) ((h, ch - cl) :: hs) ls (addDiff acc (h - l) cl) := by
  conv_lhs => unfold mergeBlocks
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
def addList (acc : CVec) (xs : List ℕ) : CVec :=
  ⟨acc.c0 + xs.count 0, acc.c1 + xs.count 1, acc.c2 + xs.count 2, acc.c3 + xs.count 3,
   acc.c4 + xs.count 4, acc.c5 + xs.count 5, acc.c6 + xs.count 6, acc.c7 + xs.count 7,
   acc.c8 + xs.count 8, acc.c9 + xs.count 9⟩
def expandBlocks : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (d, k) :: rest => List.replicate k d ++ expandBlocks rest
lemma addList_nil (acc : CVec) : addList acc [] = acc := by
  apply CVec.ext <;> simp [addList]
lemma addList_zero (xs : List ℕ) : addList ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ xs = ofList xs := by
  apply CVec.ext <;> simp [addList, ofList]
lemma addList_append (acc : CVec) (xs ys : List ℕ) :
    addList acc (xs ++ ys) = addList (addList acc xs) ys := by
  apply CVec.ext <;> simp [addList, List.count_append, Nat.add_assoc]
lemma addList_replicate (acc : CVec) {d : ℕ} (hd : d < 10) (k : ℕ) :
    addList acc (List.replicate k d) = addDiff acc d k := by
  interval_cases d <;> (apply CVec.ext <;> simp [addList, addDiff, List.count_replicate])
lemma zipWith_sub_replicate_append (k a b : ℕ) (xs ys : List ℕ) :
    List.zipWith (· - ·) (List.replicate k a ++ xs) (List.replicate k b ++ ys) =
      List.replicate k (a - b) ++ List.zipWith (· - ·) xs ys := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]
lemma take_replicate_append_of_le {k m : ℕ} (h : m ≤ k) (v : ℕ) (xs : List ℕ) :
    (List.replicate k v ++ xs).take m = List.replicate m v := by
  rw [List.take_append_of_le_length (by simp [h]), List.take_replicate, Nat.min_eq_left h]
lemma take_replicate_append_of_ge {k m : ℕ} (h : k ≤ m) (v : ℕ) (xs : List ℕ) :
    (List.replicate k v ++ xs).take m = List.replicate k v ++ xs.take (m - k) := by
  rw [List.take_append]
  simp [Nat.min_eq_right h]
lemma mergeBlocks_eq_addList :
    ∀ (fuel rem : ℕ) (H L : List (ℕ × ℕ)) (acc : CVec),
      H.length + L.length ≤ fuel →
      (∀ x ∈ H, x.1 < 10) →
      rem ≤ (expandBlocks H).length →
      rem ≤ (expandBlocks L).length →
      mergeBlocks fuel rem H L acc =
        addList acc ((List.zipWith (· - ·) (expandBlocks H) (expandBlocks L)).take rem)
  | 0, rem, H, L, acc, hfuel, _, _, _ => by
      cases H with
      | nil =>
        cases L with
        | nil => simp [mergeBlocks, expandBlocks, addList_nil]
        | cons _ _ => simp at hfuel
      | cons _ _ => simp at hfuel
  | fuel + 1, rem, [], L, acc, _, _, hremH, _ => by
      simp [expandBlocks] at hremH
      subst hremH
      simp [mergeBlocks, addList_nil]
  | fuel + 1, rem, (h, ch) :: hs, [], acc, _, _, _, hremL => by
      simp [expandBlocks] at hremL
      subst hremL
      simp [mergeBlocks, addList_nil]
  | fuel + 1, rem, (h, ch) :: hs, (l, cl) :: ls, acc, hfuel, hH10, hremH, hremL => by
      have hh10 : h < 10 := hH10 (h, ch) (by simp)
      have hhs10 : ∀ x ∈ hs, x.1 < 10 := fun x hx => hH10 x (by simp [hx])
      have hhl10 : h - l < 10 := Nat.lt_of_le_of_lt (Nat.sub_le h l) hh10
      simp only [List.length_cons] at hfuel
      rw [mergeBlocks]
      split_ifs with hrem0 hch0 hcl0 hle hrem_ch hrem_cl
      · subst hrem0
        simp [addList_nil]
      · subst hch0
        rw [mergeBlocks_eq_addList fuel rem hs ((l, cl) :: ls) acc (by simp; omega) hhs10]
        · simp [expandBlocks]
        · simpa [expandBlocks] using hremH
        · exact hremL
      · subst hcl0
        rw [mergeBlocks_eq_addList fuel rem ((h, ch) :: hs) ls acc (by simp; omega) hH10 hremH]
        · simp [expandBlocks]
        · simpa [expandBlocks] using hremL
      · have hrep : List.replicate cl l = List.replicate ch l ++ List.replicate (cl - ch) l := by
          rw [← List.replicate_add, Nat.add_sub_cancel' hle]
        simp only [expandBlocks]
        rw [hrep, List.append_assoc, zipWith_sub_replicate_append,
          take_replicate_append_of_le hrem_ch, addList_replicate acc hhl10]
      · have hch_rem : ch ≤ rem := Nat.le_of_not_ge hrem_ch
        have hrep : List.replicate cl l = List.replicate ch l ++ List.replicate (cl - ch) l := by
          rw [← List.replicate_add, Nat.add_sub_cancel' hle]
        simp only [expandBlocks] at hremH hremL ⊢
        simp only [List.length_append, List.length_replicate] at hremH hremL
        rw [hrep, List.append_assoc, zipWith_sub_replicate_append,
          take_replicate_append_of_ge hch_rem, addList_append, addList_replicate acc hhl10]
        rw [mergeBlocks_eq_addList fuel (rem - ch) hs ((l, cl - ch) :: ls)
          (addDiff acc (h - l) ch) (by simp; omega) hhs10 (by omega)
          (by simp [expandBlocks]; omega)]
        simp [expandBlocks]
      · have hcl_ch : cl ≤ ch := Nat.le_of_not_ge hle
        have hrep : List.replicate ch h = List.replicate cl h ++ List.replicate (ch - cl) h := by
          rw [← List.replicate_add, Nat.add_sub_cancel' hcl_ch]
        simp only [expandBlocks]
        rw [hrep, List.append_assoc, zipWith_sub_replicate_append,
          take_replicate_append_of_le hrem_cl, addList_replicate acc hhl10]
      · have hcl_ch : cl ≤ ch := Nat.le_of_not_ge hle
        have hcl_rem : cl ≤ rem := Nat.le_of_not_ge hrem_cl
        have hrep : List.replicate ch h = List.replicate cl h ++ List.replicate (ch - cl) h := by
          rw [← List.replicate_add, Nat.add_sub_cancel' hcl_ch]
        simp only [expandBlocks] at hremH hremL ⊢
        simp only [List.length_append, List.length_replicate] at hremH hremL
        rw [hrep, List.append_assoc, zipWith_sub_replicate_append,
          take_replicate_append_of_ge hcl_rem, addList_append, addList_replicate acc hhl10]
        rw [mergeBlocks_eq_addList fuel (rem - cl) ((h, ch - cl) :: hs) ls
          (addDiff acc (h - l) cl) (by simp; omega)
          (fun x hx => by simp at hx; rcases hx with rfl | hx; exact hh10; exact hhs10 x hx)
          (by simp [expandBlocks]; omega) (by omega)]
        simp [expandBlocks]
lemma diffSeq_eq_take_zipWith (m : ℕ) (S : List ℕ) (hm : m ≤ S.length) :
    diffSeq m S = (List.zipWith (· - ·) S.reverse S).take m := by
  apply List.ext_getElem
  · simp [diffSeq, Nat.min_eq_left hm]
  · intro i hi1 hi2
    simp only [diffSeq, List.length_map, List.length_range] at hi1
    simp only [diffSeq, List.getElem_map, List.getElem_range, List.getElem_take,
      List.getElem_zipWith, List.getElem_reverse]
    have h1 : S.getD (S.length - 1 - i) 0 = S[S.length - 1 - i]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have h2 : S.getD i 0 = S[i]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [h1, h2]
lemma expandBlocks_asc (D : CVec) :
    expandBlocks [(0, D.c0), (1, D.c1), (2, D.c2), (3, D.c3), (4, D.c4),
      (5, D.c5), (6, D.c6), (7, D.c7), (8, D.c8), (9, D.c9)] = D.toAscList := by
  simp [expandBlocks, toAscList, List.append_assoc]
lemma expandBlocks_desc (D : CVec) :
    expandBlocks [(9, D.c9), (8, D.c8), (7, D.c7), (6, D.c6), (5, D.c5),
      (4, D.c4), (3, D.c3), (2, D.c2), (1, D.c1), (0, D.c0)] = D.toAscList.reverse := by
  simp [expandBlocks, toAscList, List.reverse_append, List.reverse_replicate, List.append_assoc]

lemma nextCVec_eq_mergeBlocks (p : ℕ) (v : CVec) {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 : ℕ}
    (hpos : 0 < v.posSum)
    (hD : digitCounts p v = ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩) :
    nextCVec p v =
      mergeBlocks 20 v.sum
        [(9, d9), (8, d8), (7, d7), (6, d6), (5, d5),
         (4, d4), (3, d3), (2, d2), (1, d1), (0, d0)]
        [(0, d0), (1, d1), (2, d2), (3, d3), (4, d4),
         (5, d5), (6, d6), (7, d7), (8, d8), (9, d9)]
        ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  unfold nextCVec
  rw [hD]
  set D : CVec := ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩
  have hm : v.sum ≤ D.toAscList.length := by
    rw [length_toAscList]; have := sum_digitCounts (p := p) hpos; rw [hD] at this; omega
  rw [mergeBlocks_eq_addList 20 v.sum _ _ _ (by simp) (by simp)
    (by rw [expandBlocks_desc D, List.length_reverse]; exact hm)
    (by rw [expandBlocks_asc D]; exact hm)]
  rw [expandBlocks_desc D, expandBlocks_asc D, addList_zero, ← diffSeq_eq_take_zipWith v.sum _ hm]

end CVec
end A164736

namespace A164736.CVec

def isValidCVec (v : CVec) : Prop := 0 < v.posSum ∧ ¬(v.posSum = 1 ∧ v.dMax = 1)

def ofFn (u : ℕ → ℕ) : CVec :=
  ⟨u 0, u 1, u 2, u 3, u 4, u 5, u 6, u 7, u 8, u 9⟩

lemma ofFn_get {u : ℕ → ℕ} (hu10 : ∀ d ≥ 10, u d = 0) : (ofFn u).get = u := by
  funext d
  rcases Nat.lt_or_ge d 10 with hd | hd
  · interval_cases d <;> rfl
  · rw [hu10 d hd]
    match d, hd with | _ + 10, _ => rfl

lemma get_inj {a b : CVec} (h : a.get = b.get) : a = b := by
  apply CVec.ext
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 2
  · exact congrFun h 3
  · exact congrFun h 4
  · exact congrFun h 5
  · exact congrFun h 6
  · exact congrFun h 7
  · exact congrFun h 8
  · exact congrFun h 9

def fnM (v : ℕ → ℕ) : ℕ := v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9
def fnPos (v : ℕ → ℕ) : ℕ := v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9
def fnDMin (v : ℕ → ℕ) : ℕ := if v 1 > 0 then 1 else if v 2 > 0 then 2 else if v 3 > 0 then 3 else
  if v 4 > 0 then 4 else if v 5 > 0 then 5 else if v 6 > 0 then 6 else if v 7 > 0 then 7 else if v 8 > 0 then 8 else 9
def fnDMax (v : ℕ → ℕ) : ℕ := if v 9 > 0 then 9 else if v 8 > 0 then 8 else if v 7 > 0 then 7 else
  if v 6 > 0 then 6 else if v 5 > 0 then 5 else if v 4 > 0 then 4 else if v 3 > 0 then 3 else if v 2 > 0 then 2 else 1
def fnValid (v : ℕ → ℕ) : Prop := 0 < fnPos v ∧ ¬(fnPos v = 1 ∧ fnDMax v = 1)
def fnDc (p : ℕ) (v : ℕ → ℕ) (d : ℕ) : ℕ :=
  let dm := fnDMin v; let dx := fnDMax v; let e (q r : ℕ) := if q = r then 1 else 0
  if d = 0 then (v 9 - e dx 9) + e dm 1
  else if d ≤ 8 then e dx (10 - d) + (v (9 - d) - e dx (9 - d)) + e dm (d + 1) + (v d - e dm d)
  else if d = 9 then e dx 1 + (2 * v 0 + p) + (v 9 - e dm 9) else 0
def fnNext (p : ℕ) (v : ℕ → ℕ) (d : ℕ) : ℕ :=
  let S := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].flatMap fun k => List.replicate (fnDc p v k) k
  if d < 10 then ((List.range (fnM v)).map fun i => S.getD (S.length - 1 - i) 0 - S.getD i 0).count d else 0

lemma fnDc_get (p : ℕ) (v : CVec) : fnDc p v.get = (digitCounts p v).get := by
  funext d
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | d + 10 => rfl

lemma flatMap_dc_eq_toAscList (D : CVec) :
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9].flatMap fun k => List.replicate (D.get k) k) = D.toAscList := by
  simp [toAscList, get, List.append_assoc]

lemma ofList_get (L : List ℕ) (d : ℕ) :
    (ofList L).get d = if d < 10 then L.count d else 0 := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | d + 10 => rfl

lemma fnNext_get {p : ℕ} {v : CVec} (_hpos : 0 < v.posSum) :
    fnNext p v.get = (nextCVec p v).get := by
  unfold fnNext nextCVec diffSeq
  rw [fnDc_get, flatMap_dc_eq_toAscList]
  funext d
  rw [ofList_get]
  rfl

lemma fnNext_iter_get_of_fn {p : ℕ} {w : CVec}
    (hpos : ∀ i < 5, 0 < fnPos ((fnNext p)^[i] w.get)) :
    ∀ i ≤ 5, (fnNext p)^[i] w.get = ((nextCVec p)^[i] w).get := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have hlt : i < 5 := by omega
    have hprev := ih (by omega)
    have hpos_i : 0 < ((nextCVec p)^[i] w).posSum := by
      have hp := hpos i hlt
      rwa [hprev] at hp
    rw [Function.iterate_succ_apply', hprev, fnNext_get hpos_i, ← Function.iterate_succ_apply' (nextCVec p) i w]

end A164736.CVec


namespace A164736.CVec
abbrev s8(v:CVec):ℕ:=v.c1+v.c8
abbrev s7(v:CVec):ℕ:=v.c2+v.c7
abbrev s6(v:CVec):ℕ:=v.c3+v.c6
abbrev s5(v:CVec):ℕ:=v.c4+v.c5
lemma sd(v:CVec):v.s8=v.c1+v.c8∧v.s7=v.c2+v.c7∧v.s6=v.c3+v.c6∧v.s5=v.c4+v.c5:=⟨rfl,rfl,rfl,rfl⟩
lemma addDiff_zero(acc:CVec)(d:ℕ):addDiff acc d 0=acc:=by unfold addDiff;split<;>simp
lemma mb_step_h0{fuel rem h ch l cl:ℕ}{hs ls:List (ℕ×ℕ)}{acc:CVec}(hle:ch≤cl)(hcont:ch<rem):
 mergeBlocks (fuel+1) rem ((h,ch)::hs) ((l,cl)::ls) acc=mergeBlocks fuel (rem-ch) hs ((l,cl-ch)::ls) (addDiff acc (h-l) ch):=by
 rcases Nat.eq_zero_or_pos ch with rfl|hpos
 · rw [mb_skip_h,Nat.sub_zero,Nat.sub_zero,addDiff_zero]
 · exact mb_step_h hpos hle hcont
lemma mb_step_l0{fuel rem h ch l cl:ℕ}{hs ls:List (ℕ×ℕ)}{acc:CVec}(hlt:cl<ch)(hcont:cl<rem):
 mergeBlocks (fuel+1) rem ((h,ch)::hs) ((l,cl)::ls) acc=mergeBlocks fuel (rem-cl) ((h,ch-cl)::hs) ls (addDiff acc (h-l) cl):=by
 rcases Nat.eq_zero_or_pos cl with rfl|hpos
 · rw [mb_skip_l,Nat.sub_zero,Nat.sub_zero,addDiff_zero]
 · exact mb_step_l hpos hlt hcont

structure ZVec where (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℤ)
def ofCVec(v:CVec):ZVec:=⟨v.c0,v.c1,v.c2,v.c3,v.c4,v.c5,v.c6,v.c7,v.c8,v.c9⟩
def sub10 : ℕ → ℕ → ℕ | a, 0 => a | 0, _ + 1 => 0 | a + 1, b + 1 => sub10 a b
lemma sub10_eq (a b : ℕ) : a - b = sub10 a b := by
 induction a generalizing b with | zero => cases b <;> simp [sub10] | succ a ih => cases b with | zero => rfl | succ b => simp only [Nat.succ_sub_succ_eq_sub, sub10, ih]
def addDZ : ℕ → ZVec → ℤ → ZVec
  | 0, ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩, n => ⟨x0+n,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩
  | 1, ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩, n => ⟨x0,x1+n,x2,x3,x4,x5,x6,x7,x8,x9⟩
  | 2, ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩, n => ⟨x0,x1,x2+n,x3,x4,x5,x6,x7,x8,x9⟩
  | 3, ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩, n => ⟨x0,x1,x2,x3+n,x4,x5,x6,x7,x8,x9⟩
  | 4, ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩, n => ⟨x0,x1,x2,x3,x4+n,x5,x6,x7,x8,x9⟩
  | 5, ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩, n => ⟨x0,x1,x2,x3,x4,x5+n,x6,x7,x8,x9⟩
  | 6, ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩, n => ⟨x0,x1,x2,x3,x4,x5,x6+n,x7,x8,x9⟩
  | 7, ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩, n => ⟨x0,x1,x2,x3,x4,x5,x6,x7+n,x8,x9⟩
  | 8, ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩, n => ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8+n,x9⟩
  | _ + 9, ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩, n => ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9+n⟩
lemma ofCVec_addDiff(a:CVec)(d n:ℕ):ofCVec (addDiff a d n)=addDZ d (ofCVec a) (n:ℤ):=by
 cases a; unfold addDiff ofCVec
 match d with
 | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | d + 9 => dsimp [addDZ]; simp [Nat.cast_add]
lemma ofCVec_addDiff_sub(a:CVec)(hv lv n:ℕ):ofCVec (addDiff a (hv - lv) n)=addDZ (sub10 hv lv) (ofCVec a) (n:ℤ):=by
 rw [ofCVec_addDiff, sub10_eq]

def eq1Z : ℕ → ℕ → ℤ | 0, 0 => 1 | 0, _ + 1 => 0 | _ + 1, 0 => 0 | a + 1, b + 1 => eq1Z a b
lemma eq1Z_iff(a b:ℕ):eq1Z a b = if a = b then 1 else 0:=by
 induction a generalizing b with | zero => cases b <;> rfl | succ a ih => cases b with | zero => rfl | succ b => simp only [eq1Z, ih, Nat.succ.injEq]

inductive MOp | h | l | u | d | e | z
open MOp
def opsCondZ : List MOp → Bool → ℤ → ℤ → ℤ → List (ℕ × ℤ) → List (ℕ × ℤ) → Prop
  | h :: cs, false, m, th, tl, (_, dh) :: hs, (lv, dl) :: ls => dh = 0 ∧ opsCondZ cs false m th tl hs ((lv, dl) :: ls)
  | l :: cs, false, m, th, tl, (hv, dh) :: hs, (_, dl) :: ls => tl + dl = th ∧ opsCondZ cs false m th (tl + dl) ((hv, dh) :: hs) ls
  | u :: cs, false, m, th, tl, (_, dh) :: hs, (lv, dl) :: ls => th + dh ≤ tl + dl ∧ th + dh < m ∧ opsCondZ cs false m (th + dh) tl hs ((lv, dl) :: ls)
  | d :: cs, false, m, th, tl, (hv, dh) :: hs, (_, dl) :: ls => tl + dl < th + dh ∧ tl + dl < m ∧ opsCondZ cs true m th (tl + dl) ((hv, dh) :: hs) ls
  | [e], false, m, th, tl, (_, dh) :: _, (_, dl) :: _ => th < m ∧ m ≤ th + dh ∧ m ≤ tl + dl
  | [z], false, m, th, _, _ :: _, _ :: _ => m = th
  | h :: cs, true, m, th, tl, (_, dh) :: hs, (lv, dl) :: ls => th + dh = tl ∧ opsCondZ cs false m (th + dh) tl hs ((lv, dl) :: ls)
  | l :: cs, true, m, th, tl, (hv, dh) :: hs, (_, dl) :: ls => dl = 0 ∧ opsCondZ cs true m th tl ((hv, dh) :: hs) ls
  | u :: cs, true, m, th, tl, (_, dh) :: hs, (lv, dl) :: ls => th + dh ≤ tl + dl ∧ th + dh < m ∧ opsCondZ cs false m (th + dh) tl hs ((lv, dl) :: ls)
  | d :: cs, true, m, th, tl, (hv, dh) :: hs, (_, dl) :: ls => tl + dl < th + dh ∧ tl + dl < m ∧ opsCondZ cs true m th (tl + dl) ((hv, dh) :: hs) ls
  | [e], true, m, th, tl, (_, dh) :: _, (_, dl) :: _ => tl < m ∧ m ≤ th + dh ∧ m ≤ tl + dl
  | [z], true, m, _, tl, _ :: _, _ :: _ => m = tl
  | _, _, _, _, _, _, _ => False

def opsOutZ : List MOp → Bool → ℤ → ℤ → ℤ → List (ℕ × ℤ) → List (ℕ × ℤ) → ZVec → ZVec
  | h :: cs, false, m, th, tl, _ :: hs, (lv, dl) :: ls, acc => opsOutZ cs false m th tl hs ((lv, dl) :: ls) acc
  | l :: cs, false, m, th, tl, (hv, dh) :: hs, (_, dl) :: ls, acc => opsOutZ cs false m th (tl + dl) ((hv, dh) :: hs) ls acc
  | u :: cs, false, m, th, tl, (hv, dh) :: hs, (lv, dl) :: ls, acc => opsOutZ cs false m (th + dh) tl hs ((lv, dl) :: ls) (addDZ (sub10 hv lv) acc dh)
  | d :: cs, false, m, th, tl, (hv, dh) :: hs, (lv, dl) :: ls, acc => opsOutZ cs true m th (tl + dl) ((hv, dh) :: hs) ls (addDZ (sub10 hv lv) acc (tl + dl - th))
  | [e], false, m, th, _, (hv, _) :: _, (lv, _) :: _, acc => addDZ (sub10 hv lv) acc (m - th)
  | [z], false, _, _, _, _ :: _, _ :: _, acc => acc
  | h :: cs, true, m, th, tl, (_, dh) :: hs, (lv, dl) :: ls, acc => opsOutZ cs false m (th + dh) tl hs ((lv, dl) :: ls) acc
  | l :: cs, true, m, th, tl, (hv, dh) :: hs, _ :: ls, acc => opsOutZ cs true m th tl ((hv, dh) :: hs) ls acc
  | u :: cs, true, m, th, tl, (hv, dh) :: hs, (lv, dl) :: ls, acc => opsOutZ cs false m (th + dh) tl hs ((lv, dl) :: ls) (addDZ (sub10 hv lv) acc (th + dh - tl))
  | d :: cs, true, m, th, tl, (hv, dh) :: hs, (lv, dl) :: ls, acc => opsOutZ cs true m th (tl + dl) ((hv, dh) :: hs) ls (addDZ (sub10 hv lv) acc dl)
  | [e], true, m, _, tl, (hv, _) :: _, (lv, _) :: _, acc => addDZ (sub10 hv lv) acc (m - tl)
  | [z], true, _, _, _, _ :: _, _ :: _, acc => acc
  | _, _, _, _, _, _, _, acc => acc

def mapZ(xs:List (ℕ×ℕ)):List (ℕ×ℤ):=xs.map (fun p=>(p.1,(p.2:ℤ)))
lemma ops_nil_HZ (cs : List MOp) (md : Bool) (m th tl : ℤ) (L : List (ℕ × ℤ)) : ¬ opsCondZ cs md m th tl [] L := by
  cases cs with | nil => cases md <;> simp [opsCondZ] | cons op cs' => cases md <;> cases op <;> cases cs' <;> cases L <;> simp [opsCondZ]
lemma ops_nil_LZ (cs : List MOp) (md : Bool) (m th tl : ℤ) (H : List (ℕ × ℤ)) : ¬ opsCondZ cs md m th tl H [] := by
  cases cs with | nil => cases md <;> simp [opsCondZ] | cons op cs' => cases md <;> cases op <;> cases cs' <;> cases H <;> simp [opsCondZ]

lemma opsZ_sound (cmds : List MOp) : ∀ (md : Bool) (f m th tl : ℕ) (H L : List (ℕ × ℕ)) (acc : CVec),
    cmds.length ≤ f → opsCondZ cmds md m th tl (mapZ H) (mapZ L) →
    (md = false → ∀ hv dh hs lv dl ls, H = (hv, dh) :: hs → L = (lv, dl) :: ls → tl ≤ th → th ≤ tl + dl → th ≤ m →
      ofCVec (mergeBlocks f (m - th) ((hv, dh) :: hs) ((lv, tl + dl - th) :: ls) acc) = opsOutZ cmds false m th tl (mapZ ((hv, dh) :: hs)) (mapZ ((lv, dl) :: ls)) (ofCVec acc)) ∧
    (md = true → ∀ hv dh hs lv dl ls, H = (hv, dh) :: hs → L = (lv, dl) :: ls → th ≤ tl → tl ≤ th + dh → tl ≤ m →
      ofCVec (mergeBlocks f (m - tl) ((hv, th + dh - tl) :: hs) ((lv, dl) :: ls) acc) = opsOutZ cmds true m th tl (mapZ ((hv, dh) :: hs)) (mapZ ((lv, dl) :: ls)) (ofCVec acc)) := by
  induction cmds with
  | nil => intro md _ _ _ _ _ _ _ _ hc; cases md <;> simp [opsCondZ] at hc
  | cons op cs ih =>
    intro md f m th tl H L acc hlen hc; cases f with
    | zero => simp at hlen
    | succ f =>
      have hl' : cs.length ≤ f := by simpa using hlen
      refine ⟨?_, ?_⟩
      · rintro rfl hv dh hs lv dl ls rfl rfl h1 h2 h3
        cases op with
        | h =>
          simp only [mapZ, List.map_cons, opsCondZ, Nat.cast_eq_zero] at hc
          rcases hc with ⟨rfl, hr⟩; rw [mb_skip_h]; dsimp only [mapZ, List.map_cons, opsOutZ]
          cases hs with
          | nil => exact False.elim (ops_nil_HZ _ _ _ _ _ _ hr)
          | cons hp2 hs2 => rcases hp2 with ⟨hv2, dh2⟩; exact (ih false f m th tl ((hv2, dh2) :: hs2) ((lv, dl) :: ls) acc hl' hr).1 rfl hv2 dh2 hs2 lv dl ls rfl rfl h1 h2 h3
        | l =>
          simp only [mapZ, List.map_cons, opsCondZ] at hc
          rcases hc with ⟨heq, hr⟩; rw [show tl + dl - th = 0 by omega, mb_skip_l]; dsimp only [mapZ, List.map_cons, opsOutZ]
          cases ls with
          | nil => exact False.elim (ops_nil_LZ _ _ _ _ _ _ hr)
          | cons lp2 ls2 =>
            rcases lp2 with ⟨lv2, dl2⟩
            have hrec := (ih false f m th (tl + dl) ((hv, dh) :: hs) ((lv2, dl2) :: ls2) acc hl' (by rw [Nat.cast_add]; exact hr)).1 rfl hv dh hs lv2 dl2 ls2 rfl rfl (by omega) (by omega) h3
            rw [Nat.cast_add, show tl + dl + dl2 - th = dl2 by omega] at hrec; exact hrec
        | u =>
          simp only [mapZ, List.map_cons, opsCondZ] at hc
          rcases hc with ⟨hle, hlt, hr⟩
          rw [mb_step_h0 (by omega) (by omega), show m - th - dh = m - (th + dh) by omega, show tl + dl - th - dh = tl + dl - (th + dh) by omega]; dsimp only [mapZ, List.map_cons, opsOutZ]
          cases hs with
          | nil => exact False.elim (ops_nil_HZ _ _ _ _ _ _ hr)
          | cons hp2 hs2 =>
            rcases hp2 with ⟨hv2, dh2⟩
            have hrec := (ih false f m (th + dh) tl ((hv2, dh2) :: hs2) ((lv, dl) :: ls) (addDiff acc (hv - lv) dh) hl' (by rw [Nat.cast_add]; exact hr)).1 rfl hv2 dh2 hs2 lv dl ls rfl rfl (by omega) (by omega) (by omega)
            rw [Nat.cast_add, ofCVec_addDiff_sub] at hrec; exact hrec
        | d =>
          simp only [mapZ, List.map_cons, opsCondZ] at hc
          rcases hc with ⟨hlt, hcr, hr⟩
          rw [mb_step_l0 (by omega) (by omega), show m - th - (tl + dl - th) = m - (tl + dl) by omega, show dh - (tl + dl - th) = th + dh - (tl + dl) by omega]; dsimp only [mapZ, List.map_cons, opsOutZ]
          cases ls with
          | nil => exact False.elim (ops_nil_LZ _ _ _ _ _ _ hr)
          | cons lp2 ls2 =>
            rcases lp2 with ⟨lv2, dl2⟩
            have hrec := (ih true f m th (tl + dl) ((hv, dh) :: hs) ((lv2, dl2) :: ls2) (addDiff acc (hv - lv) (tl + dl - th)) hl' (by rw [Nat.cast_add]; exact hr)).2 rfl hv dh hs lv2 dl2 ls2 rfl rfl (by omega) (by omega) (by omega)
            have hcast : ((tl + dl - th : ℕ) : ℤ) = (tl : ℤ) + dl - th := by omega
            rw [Nat.cast_add, ofCVec_addDiff_sub, hcast] at hrec; exact hrec
        | e =>
          cases cs with
          | nil =>
            simp only [mapZ, List.map_cons, opsCondZ] at hc
            rw [mb_end (by omega) (by omega) (by omega), ofCVec_addDiff_sub]
            dsimp only [mapZ, List.map_cons, opsOutZ]; congr 1; omega
          | cons _ _ => simp only [mapZ, List.map_cons, opsCondZ] at hc
        | z =>
          cases cs with
          | nil => simp only [mapZ, List.map_cons, opsCondZ] at hc; rw [show m - th = 0 by omega, mb_done]; rfl
          | cons _ _ => simp only [mapZ, List.map_cons, opsCondZ] at hc
      · rintro rfl hv dh hs lv dl ls rfl rfl h1 h2 h3
        cases op with
        | h =>
          simp only [mapZ, List.map_cons, opsCondZ] at hc
          rcases hc with ⟨heq, hr⟩; rw [show th + dh - tl = 0 by omega, mb_skip_h]; dsimp only [mapZ, List.map_cons, opsOutZ]
          cases hs with
          | nil => exact False.elim (ops_nil_HZ _ _ _ _ _ _ hr)
          | cons hp2 hs2 =>
            rcases hp2 with ⟨hv2, dh2⟩
            have hrec := (ih false f m (th + dh) tl ((hv2, dh2) :: hs2) ((lv, dl) :: ls) acc hl' (by rw [Nat.cast_add]; exact hr)).1 rfl hv2 dh2 hs2 lv dl ls rfl rfl (by omega) (by omega) (by omega)
            rw [Nat.cast_add, show tl + dl - (th + dh) = dl by omega, show m - (th + dh) = m - tl by omega] at hrec; exact hrec
        | l =>
          simp only [mapZ, List.map_cons, opsCondZ, Nat.cast_eq_zero] at hc
          rcases hc with ⟨rfl, hr⟩; rw [mb_skip_l]; dsimp only [mapZ, List.map_cons, opsOutZ]
          cases ls with
          | nil => exact False.elim (ops_nil_LZ _ _ _ _ _ _ hr)
          | cons lp2 ls2 => rcases lp2 with ⟨lv2, dl2⟩; exact (ih true f m th tl ((hv, dh) :: hs) ((lv2, dl2) :: ls2) acc hl' hr).2 rfl hv dh hs lv2 dl2 ls2 rfl rfl h1 h2 h3
        | u =>
          simp only [mapZ, List.map_cons, opsCondZ] at hc
          rcases hc with ⟨hle, hlt, hr⟩
          rw [mb_step_h0 (by omega) (by omega), show m - tl - (th + dh - tl) = m - (th + dh) by omega, show dl - (th + dh - tl) = tl + dl - (th + dh) by omega]; dsimp only [mapZ, List.map_cons, opsOutZ]
          cases hs with
          | nil => exact False.elim (ops_nil_HZ _ _ _ _ _ _ hr)
          | cons hp2 hs2 =>
            rcases hp2 with ⟨hv2, dh2⟩
            have hrec := (ih false f m (th + dh) tl ((hv2, dh2) :: hs2) ((lv, dl) :: ls) (addDiff acc (hv - lv) (th + dh - tl)) hl' (by rw [Nat.cast_add]; exact hr)).1 rfl hv2 dh2 hs2 lv dl ls rfl rfl (by omega) (by omega) (by omega)
            have hcast : ((th + dh - tl : ℕ) : ℤ) = (th : ℤ) + dh - tl := by omega
            rw [Nat.cast_add, ofCVec_addDiff_sub, hcast] at hrec; exact hrec
        | d =>
          simp only [mapZ, List.map_cons, opsCondZ] at hc
          rcases hc with ⟨hlt, hcr, hr⟩
          rw [mb_step_l0 (by omega) (by omega), show m - tl - dl = m - (tl + dl) by omega, show th + dh - tl - dl = th + dh - (tl + dl) by omega]; dsimp only [mapZ, List.map_cons, opsOutZ]
          cases ls with
          | nil => exact False.elim (ops_nil_LZ _ _ _ _ _ _ hr)
          | cons lp2 ls2 =>
            rcases lp2 with ⟨lv2, dl2⟩
            have hrec := (ih true f m th (tl + dl) ((hv, dh) :: hs) ((lv2, dl2) :: ls2) (addDiff acc (hv - lv) dl) hl' (by rw [Nat.cast_add]; exact hr)).2 rfl hv dh hs lv2 dl2 ls2 rfl rfl (by omega) (by omega) (by omega)
            rw [Nat.cast_add, ofCVec_addDiff_sub] at hrec; exact hrec
        | e =>
          cases cs with
          | nil =>
            simp only [mapZ, List.map_cons, opsCondZ] at hc
            rw [mb_end (by omega) (by omega) (by omega), ofCVec_addDiff_sub]
            dsimp only [mapZ, List.map_cons, opsOutZ]
            congr 1; omega
          | cons _ _ => simp only [mapZ, List.map_cons, opsCondZ] at hc
        | z =>
          cases cs with
          | nil => simp only [mapZ, List.map_cons, opsCondZ] at hc; rw [show m - tl = 0 by omega, mb_done]; rfl
          | cons _ _ => simp only [mapZ, List.map_cons, opsCondZ] at hc

def eqOutZ(a:ZVec)(w:CVec):Prop:=match a with | ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩ => (w.c0:ℤ)=x0∧(w.c1:ℤ)=x1∧(w.c2:ℤ)=x2∧(w.c3:ℤ)=x3∧(w.c4:ℤ)=x4∧(w.c5:ℤ)=x5∧(w.c6:ℤ)=x6∧(w.c7:ℤ)=x7∧(w.c8:ℤ)=x8∧(w.c9:ℤ)=x9
lemma mk_eqOutZ{a:ZVec}{w:CVec}(h:ofCVec w=a):eqOutZ a w:=by subst h;exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def fastDCZ(p dm dx:ℕ)(v:CVec):ZVec:=
 ⟨(v.c9:ℤ)-eq1Z dx 9+eq1Z dm 1,(v.s8:ℤ)+eq1Z dx 9+eq1Z dm 2-eq1Z dx 8-eq1Z dm 1,(v.s7:ℤ)+eq1Z dx 8+eq1Z dm 3-eq1Z dx 7-eq1Z dm 2,(v.s6:ℤ)+eq1Z dx 7+eq1Z dm 4-eq1Z dx 6-eq1Z dm 3,(v.s5:ℤ)+eq1Z dx 6+eq1Z dm 5-eq1Z dx 5-eq1Z dm 4,(v.s5:ℤ)+eq1Z dx 5+eq1Z dm 6-eq1Z dx 4-eq1Z dm 5,(v.s6:ℤ)+eq1Z dx 4+eq1Z dm 7-eq1Z dx 3-eq1Z dm 6,(v.s7:ℤ)+eq1Z dx 3+eq1Z dm 8-eq1Z dx 2-eq1Z dm 7,(v.s8:ℤ)+eq1Z dx 2+eq1Z dm 9-eq1Z dx 1-eq1Z dm 8,eq1Z dx 1+(2*(v.c0:ℤ)+(p:ℤ))+((v.c9:ℤ)-eq1Z dm 9)⟩
def toHZ(D:ZVec):List (ℕ×ℤ):=[(9,D.c9),(8,D.c8),(7,D.c7),(6,D.c6),(5,D.c5),(4,D.c4),(3,D.c3),(2,D.c2),(1,D.c1),(0,D.c0)]
def toKZ(D:ZVec):List (ℕ×ℤ):=[(0,D.c0),(1,D.c1),(2,D.c2),(3,D.c3),(4,D.c4),(5,D.c5),(6,D.c6),(7,D.c7),(8,D.c8),(9,D.c9)]
def fSumZ(v:CVec):ℤ:=(v.c0:ℤ)+v.s8+v.s7+v.s6+v.s5+v.c9

lemma gt1(v:CVec):v.get 1=v.c1:=rfl
lemma gt2(v:CVec):v.get 2=v.c2:=rfl
lemma gt3(v:CVec):v.get 3=v.c3:=rfl
lemma gt4(v:CVec):v.get 4=v.c4:=rfl
lemma gt5(v:CVec):v.get 5=v.c5:=rfl
lemma gt6(v:CVec):v.get 6=v.c6:=rfl
lemma gt7(v:CVec):v.get 7=v.c7:=rfl
lemma gt8(v:CVec):v.get 8=v.c8:=rfl
lemma gt9(v:CVec):v.get 9=v.c9:=rfl

lemma digitCounts_eq_fastDCZ(p:ℕ){v:CVec}(hpos:0<v.posSum){dm dx:ℕ}(hdm:v.dMin=dm)(hdx:v.dMax=dx):ofCVec (digitCounts p v)=fastDCZ p dm dx v:=by
 have ⟨_,_⟩:=dMin_bounds v;have ⟨_,_⟩:=dMax_bounds v;have:=dMin_le_dMax hpos
 have m1:=ite_dMin_le hpos 1;have m2:=ite_dMin_le hpos 2;have m3:=ite_dMin_le hpos 3;have m4:=ite_dMin_le hpos 4;have m5:=ite_dMin_le hpos 5;have m6:=ite_dMin_le hpos 6;have m7:=ite_dMin_le hpos 7;have m8:=ite_dMin_le hpos 8;have m9:=ite_dMin_le hpos 9
 have x1:=ite_dMax_le hpos 1;have x2:=ite_dMax_le hpos 2;have x3:=ite_dMax_le hpos 3;have x4:=ite_dMax_le hpos 4;have x5:=ite_dMax_le hpos 5;have x6:=ite_dMax_le hpos 6;have x7:=ite_dMax_le hpos 7;have x8:=ite_dMax_le hpos 8;have x9:=ite_dMax_le hpos 9
 simp only [gt1,gt2,gt3,gt4,gt5,gt6,gt7,gt8,gt9,hdm,hdx] at m1 m2 m3 m4 m5 m6 m7 m8 m9 x1 x2 x3 x4 x5 x6 x7 x8 x9
 unfold digitCounts fastDCZ ofCVec s8 s7 s6 s5;simp only [eq1Z_iff,hdm,hdx]
 have hif : ∀ a b : ℕ, ((if a = b then (1 : ℕ) else 0 : ℕ) : ℤ) = if a = b then 1 else 0 := fun a b => by split_ifs <;> rfl
 congr 1 <;> (simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub x9, Nat.cast_sub x8, Nat.cast_sub x7, Nat.cast_sub x6, Nat.cast_sub x5, Nat.cast_sub x4, Nat.cast_sub x3, Nat.cast_sub x2, Nat.cast_sub x1, Nat.cast_sub m9, Nat.cast_sub m8, Nat.cast_sub m7, Nat.cast_sub m6, Nat.cast_sub m5, Nat.cast_sub m4, Nat.cast_sub m3, Nat.cast_sub m2, Nat.cast_sub m1, hif] <;> omega)

def Pm : ℕ → CVec → Prop
  | 0, _ => False
  | 1, v => 1 ≤ v.c1
  | 2, v => v.c1 = 0 ∧ 1 ≤ v.c2
  | 3, v => v.c1+v.c2 = 0 ∧ 1 ≤ v.c3
  | 4, v => v.c1+v.c2+v.c3 = 0 ∧ 1 ≤ v.c4
  | 5, v => v.c1+v.c2+v.c3+v.c4 = 0 ∧ 1 ≤ v.c5
  | 6, v => v.c1+v.c2+v.c3+v.c4+v.c5 = 0 ∧ 1 ≤ v.c6
  | 7, v => v.c1+v.c2+v.c3+v.c4+v.c5+v.c6 = 0 ∧ 1 ≤ v.c7
  | 8, v => v.c1+v.c2+v.c3+v.c4+v.c5+v.c6+v.c7 = 0 ∧ 1 ≤ v.c8
  | 9, v => v.c1+v.c2+v.c3+v.c4+v.c5+v.c6+v.c7+v.c8 = 0 ∧ 1 ≤ v.c9
  | _ + 10, _ => False

def Px : ℕ → CVec → Prop
  | 0, _ => False
  | 1, v => v.c2+v.c3+v.c4+v.c5+v.c6+v.c7+v.c8+v.c9 = 0 ∧ 1 ≤ v.c1
  | 2, v => v.c3+v.c4+v.c5+v.c6+v.c7+v.c8+v.c9 = 0 ∧ 1 ≤ v.c2
  | 3, v => v.c4+v.c5+v.c6+v.c7+v.c8+v.c9 = 0 ∧ 1 ≤ v.c3
  | 4, v => v.c5+v.c6+v.c7+v.c8+v.c9 = 0 ∧ 1 ≤ v.c4
  | 5, v => v.c6+v.c7+v.c8+v.c9 = 0 ∧ 1 ≤ v.c5
  | 6, v => v.c7+v.c8+v.c9 = 0 ∧ 1 ≤ v.c6
  | 7, v => v.c8+v.c9 = 0 ∧ 1 ≤ v.c7
  | 8, v => v.c9 = 0 ∧ 1 ≤ v.c8
  | 9, v => 1 ≤ v.c9
  | _ + 10, _ => False

lemma pm_imp{dm:ℕ}{v:CVec}(hp:Pm dm v):0<v.posSum∧v.dMin=dm:=by
 match dm with
 | 1 => dsimp [Pm] at hp;exact ⟨by unfold posSum;omega,by unfold dMin;rw [if_pos (by omega)]⟩
 | 2 => dsimp [Pm] at hp;exact ⟨by unfold posSum;omega,by unfold dMin;rw [if_neg (by omega),if_pos (by omega)]⟩
 | 3 => dsimp [Pm] at hp;exact ⟨by unfold posSum;omega,by unfold dMin;rw [if_neg (by omega),if_neg (by omega),if_pos (by omega)]⟩
 | 4 => dsimp [Pm] at hp;exact ⟨by unfold posSum;omega,by unfold dMin;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]⟩
 | 5 => dsimp [Pm] at hp;exact ⟨by unfold posSum;omega,by unfold dMin;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]⟩
 | 6 => dsimp [Pm] at hp;exact ⟨by unfold posSum;omega,by unfold dMin;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]⟩
 | 7 => dsimp [Pm] at hp;exact ⟨by unfold posSum;omega,by unfold dMin;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]⟩
 | 8 => dsimp [Pm] at hp;exact ⟨by unfold posSum;omega,by unfold dMin;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]⟩
 | 9 => dsimp [Pm] at hp;exact ⟨by unfold posSum;omega,by unfold dMin;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]⟩
 | 0 => exact False.elim hp
 | n + 10 => exact False.elim hp

lemma px_imp{dx:ℕ}{v:CVec}(hp:Px dx v):v.dMax=dx:=by
 match dx with
 | 1 => dsimp [Px] at hp;unfold dMax;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
 | 2 => dsimp [Px] at hp;unfold dMax;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
 | 3 => dsimp [Px] at hp;unfold dMax;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
 | 4 => dsimp [Px] at hp;unfold dMax;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
 | 5 => dsimp [Px] at hp;unfold dMax;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
 | 6 => dsimp [Px] at hp;unfold dMax;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
 | 7 => dsimp [Px] at hp;unfold dMax;rw [if_neg (by omega),if_neg (by omega),if_pos (by omega)]
 | 8 => dsimp [Px] at hp;unfold dMax;rw [if_neg (by omega),if_pos (by omega)]
 | 9 => dsimp [Px] at hp;unfold dMax;rw [if_pos (by omega)]
 | 0 => exact False.elim hp
 | n + 10 => exact False.elim hp

structure NStep(p:ℕ)(v w:CVec):Prop where (eq:nextCVec p v=w)
def GpZ(p dm dx:ℕ)(cs:List MOp)(v:CVec):Prop:=Pm dm v∧Px dx v∧opsCondZ cs false (fSumZ v) 0 0 (toHZ (fastDCZ p dm dx v)) (toKZ (fastDCZ p dm dx v))

lemma JZ(p dm dx:ℕ)(cs:List MOp){v w:CVec}{P:Prop}(hw_s:NStep p v w)
 (_hl:cs.length≤20:=by decide)
 (_g:GpZ p dm dx cs v:=by have:=sd v;dsimp only [GpZ,Pm,Px,opsCondZ,toHZ,toKZ,fastDCZ,fSumZ,eq1Z];omega)
 (_k:eqOutZ (opsOutZ cs false (fSumZ v) 0 0 (toHZ (fastDCZ p dm dx v)) (toKZ (fastDCZ p dm dx v)) ⟨0,0,0,0,0,0,0,0,0,0⟩) w → P:=by dsimp only [opsOutZ,toHZ,toKZ,fastDCZ,fSumZ,eq1Z,sub10,addDZ,eqOutZ];intro;have:=sd v;omega):P:=by
 have hw:=hw_s.eq;rcases pm_imp _g.1 with ⟨hpos,hdm⟩;have hdx:=px_imp _g.2.1
 set D := digitCounts p v
 have hDZ : ofCVec D = fastDCZ p dm dx v := digitCounts_eq_fastDCZ p hpos hdm hdx
 have hD : digitCounts p v = ⟨D.c0,D.c1,D.c2,D.c3,D.c4,D.c5,D.c6,D.c7,D.c8,D.c9⟩ := rfl
 have hsZ : (v.sum : ℤ) = fSumZ v := by unfold sum fSumZ s8 s7 s6 s5; omega
 rw [nextCVec_eq_mergeBlocks p v hpos hD] at hw
 have hmH : mapZ [(9,D.c9),(8,D.c8),(7,D.c7),(6,D.c6),(5,D.c5),(4,D.c4),(3,D.c3),(2,D.c2),(1,D.c1),(0,D.c0)] = toHZ (fastDCZ p dm dx v) := by
   rw [← hDZ]; rfl
 have hmK : mapZ [(0,D.c0),(1,D.c1),(2,D.c2),(3,D.c3),(4,D.c4),(5,D.c5),(6,D.c6),(7,D.c7),(8,D.c8),(9,D.c9)] = toKZ (fastDCZ p dm dx v) := by
   rw [← hDZ]; rfl
 have hcZ : opsCondZ cs false (v.sum : ℤ) (0 : ℕ) (0 : ℕ) (mapZ [(9,D.c9),(8,D.c8),(7,D.c7),(6,D.c6),(5,D.c5),(4,D.c4),(3,D.c3),(2,D.c2),(1,D.c1),(0,D.c0)]) (mapZ [(0,D.c0),(1,D.c1),(2,D.c2),(3,D.c3),(4,D.c4),(5,D.c5),(6,D.c6),(7,D.c7),(8,D.c8),(9,D.c9)]) := by
   simpa only [hsZ, hmH, hmK, Nat.cast_zero] using _g.2.2
 have hmb := (opsZ_sound cs false 20 v.sum 0 0 [(9,D.c9),(8,D.c8),(7,D.c7),(6,D.c6),(5,D.c5),(4,D.c4),(3,D.c3),(2,D.c2),(1,D.c1),(0,D.c0)] [(0,D.c0),(1,D.c1),(2,D.c2),(3,D.c3),(4,D.c4),(5,D.c5),(6,D.c6),(7,D.c7),(8,D.c8),(9,D.c9)] ⟨0,0,0,0,0,0,0,0,0,0⟩ _hl hcZ).1 rfl 9 D.c9 _ 0 D.c0 _ rfl rfl (by omega) (by omega) (by omega)
 simp only [Nat.sub_zero, Nat.zero_add] at hmb
 rw [hw, hsZ, hmH, hmK] at hmb
 exact _k (mk_eqOutZ hmb)


structure NoC2Dx5(v:CVec):Prop where (imp:v.c0=2 → v.c6+v.c7+v.c8+v.c9=0 → v.c5=0)
structure InvP0S(c0max:ℕ)(v:CVec):Prop where (lin:v.c0≤c0max∧v.c9≤1∧2≤v.c1+2*(v.c2+v.c3+v.c4+v.c5+v.c6+v.c7+v.c8+v.c9)) (nd:NoC2Dx5 v)
lemma invP0_of_valid{v:CVec}{c0max:ℕ}(hv:isValidCVec v)(hc0:v.c0≤c0max)(hc9:v.c9≤1)(hfc:v.c0+(if v.dMax=5 then 1 else 0)≤2):InvP0S c0max v:=by
 rcases hv with ⟨hpos,hnot1⟩;refine ⟨⟨hc0,hc9,?_⟩,⟨fun hc2 hz6=>?_⟩⟩
 · by_cases hz:v.c2+v.c3+v.c4+v.c5+v.c6+v.c7+v.c8+v.c9=0
   · by_contra hlt2;exact hnot1 ⟨by unfold posSum at hpos ⊢;omega,px_imp (dx:=1) ⟨hz,by unfold posSum at hpos;omega⟩⟩
   · omega
 · by_contra hc5z;have hdx5:v.dMax=5:=px_imp (dx:=5) ⟨hz6,by omega⟩;rw [if_pos hdx5] at hfc;omega
structure NoDx5(v:CVec):Prop where (imp:v.c6+v.c7+v.c8+v.c9=0 → v.c5=0)
structure InvBS(v:CVec):Prop where (lin:v.c0=0∧v.c9≤1∧2≤v.c1+2*(v.c2+v.c3+v.c4+v.c5+v.c6+v.c7+v.c8+v.c9)) (nd:NoDx5 v)
abbrev Steps5(p:ℕ)(a b c g k:CVec):Prop:=NStep p a b∧NStep p b c∧NStep p c g∧NStep p g k∧NStep p k a
abbrev CycA0(a b c g k:CVec):Prop:=Steps5 0 a b c g k∧InvP0S 0 a∧InvP0S 0 b∧InvP0S 0 c∧InvP0S 0 g∧InvP0S 0 k
abbrev CycA2B(a b c g k:CVec):Prop:=Steps5 0 a b c g k∧InvP0S 2 a∧InvP0S 2 b∧InvP0S 2 c∧InvP0S 2 g∧InvP0S 0 k
abbrev CycB(a b c g k:CVec):Prop:=Steps5 1 a b c g k∧InvBS a∧InvBS b∧InvBS c∧InvBS g∧InvBS k
abbrev LinS(c0max:ℕ)(v:CVec):Prop:=v.c0≤c0max∧v.c9≤1∧2≤v.c1+2*(v.c2+v.c3+v.c4+v.c5+v.c6+v.c7+v.c8+v.c9)
abbrev LinB(v:CVec):Prop:=v.c0=0∧v.c9≤1∧2≤v.c1+2*(v.c2+v.c3+v.c4+v.c5+v.c6+v.c7+v.c8+v.c9)
abbrev Sd(v:CVec):Prop:=v.s8=v.c1+v.c8∧v.s7=v.c2+v.c7∧v.s6=v.c3+v.c6∧v.s5=v.c4+v.c5
theorem upA0{a b c g k}(_c:CycA0 a b c g k):Steps5 0 a b c g k∧InvP0S 0 a∧InvP0S 0 b∧InvP0S 0 c∧InvP0S 0 g∧InvP0S 0 k∧LinS 0 a∧LinS 0 b∧LinS 0 c∧LinS 0 g∧LinS 0 k∧Sd a∧Sd b∧Sd c∧Sd g∧Sd k:=⟨_c.1,_c.2.1,_c.2.2.1,_c.2.2.2.1,_c.2.2.2.2.1,_c.2.2.2.2.2,_c.2.1.lin,_c.2.2.1.lin,_c.2.2.2.1.lin,_c.2.2.2.2.1.lin,_c.2.2.2.2.2.lin,sd a,sd b,sd c,sd g,sd k⟩
theorem upA2{a b c g k}(_c:CycA2B a b c g k):Steps5 0 a b c g k∧InvP0S 2 a∧InvP0S 2 b∧InvP0S 2 c∧InvP0S 2 g∧InvP0S 0 k∧LinS 2 a∧LinS 2 b∧LinS 2 c∧LinS 2 g∧LinS 0 k∧Sd a∧Sd b∧Sd c∧Sd g∧Sd k:=⟨_c.1,_c.2.1,_c.2.2.1,_c.2.2.2.1,_c.2.2.2.2.1,_c.2.2.2.2.2,_c.2.1.lin,_c.2.2.1.lin,_c.2.2.2.1.lin,_c.2.2.2.2.1.lin,_c.2.2.2.2.2.lin,sd a,sd b,sd c,sd g,sd k⟩
theorem upB{a b c g k}(_c:CycB a b c g k):Steps5 1 a b c g k∧InvBS a∧InvBS b∧InvBS c∧InvBS g∧InvBS k∧LinB a∧LinB b∧LinB c∧LinB g∧LinB k∧Sd a∧Sd b∧Sd c∧Sd g∧Sd k:=⟨_c.1,_c.2.1,_c.2.2.1,_c.2.2.2.1,_c.2.2.2.2.1,_c.2.2.2.2.2,_c.2.1.lin,_c.2.2.1.lin,_c.2.2.2.1.lin,_c.2.2.2.2.1.lin,_c.2.2.2.2.2.lin,sd a,sd b,sd c,sd g,sd k⟩
abbrev BS12_0(v:CVec):Prop:=v.c0=0∧v.c2=0∧v.c4=0∧v.c6=0∧v.c8=0∧v.c9=0
abbrev BS12_1(v:CVec):Prop:=v.c0=0∧v.c2=0∧v.c4=0∧v.c6=0∧v.c8=0∧v.c9=1
abbrev BS12_2(v:CVec):Prop:=v.c0=0∧v.c2=1∧v.c4=1∧v.c6=0∧v.c8=0∧v.c9=0
abbrev BS12_3(v:CVec):Prop:=v.c0=0∧v.c2=1∧v.c4=0∧v.c6=1∧v.c8=0∧v.c9=0
abbrev BS12_4(v:CVec):Prop:=v.c0=0∧v.c2=1∧v.c4=0∧v.c6=0∧v.c8=1∧v.c9=0
abbrev BS12_5(v:CVec):Prop:=v.c0=0∧v.c2=0∧v.c4=1∧v.c6=1∧v.c8=0∧v.c9=0
abbrev BS12_6(v:CVec):Prop:=v.c0=0∧v.c2=0∧v.c4=1∧v.c6=0∧v.c8=1∧v.c9=0
abbrev BS12_7(v:CVec):Prop:=v.c0=0∧v.c2=0∧v.c4=0∧v.c6=1∧v.c8=1∧v.c9=0
abbrev BS12_8(v:CVec):Prop:=v.c0=1∧v.c2=0∧v.c4=0∧v.c6=0∧v.c8=1∧v.c9=0
abbrev BS12_9(v:CVec):Prop:=v.c0=1∧v.c2=0∧v.c4=0∧v.c6=1∧v.c8=0∧v.c9=0
abbrev BS12_10(v:CVec):Prop:=v.c0=1∧v.c2=0∧v.c4=1∧v.c6=0∧v.c7=0∧v.c8=0∧v.c9=0
abbrev BS12_11(v:CVec):Prop:=v.c0=1∧v.c2=1∧v.c4=0∧v.c5=0∧v.c6=0∧v.c7=0∧v.c8=0∧v.c9=0
def BAny12(v:CVec):Prop:=BS12_0 v∨BS12_1 v∨BS12_2 v∨BS12_3 v∨BS12_4 v∨BS12_5 v∨BS12_6 v∨BS12_7 v∨BS12_8 v∨BS12_9 v∨BS12_10 v∨BS12_11 v
lemma L0{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c8=0∧1≤v.c1∧1≤v.c7∧v.s8≤1∧v.s6+v.s5≤0:=by omega):w.c4=v.s6+v.s5+1∧w.c5+1=v.s7∧w.c8=v.s8∧w.c0+w.c1+w.c2+w.c3+w.c6+w.c7+w.c9=0:=JZ 0 1 7 [h,u,l,l,d,e] hw
abbrev R1(v w:CVec):Prop:=v.c0+v.c9+v.c8+v.c4+v.c5=0∧1≤v.c1∧1≤v.c7∧v.s8≤1∧1≤v.s6+v.s5∧w.c3=v.s6+v.s5∧w.c4=1∧w.c5+1=v.s7∧w.c8=v.s8∧w.c0+w.c1+w.c2+w.c6+w.c7+w.c9=0
lemma L1{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c8+v.c4+v.c5=0∧1≤v.c1∧1≤v.c7∧v.s8≤1∧1≤v.s6+v.s5:=by omega):R1 v w:=JZ 0 1 7 [h,u,l,l,d,u,e] hw
lemma L2{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c8=0∧1≤v.c1∧1≤v.c7∧v.s8≤1∧1≤v.s6+v.s5∧1≤v.s5:=by omega):w.c1=v.s5∧w.c3=v.s6∧w.c4=1∧w.c5+1=v.s7∧w.c8=v.s8∧w.c0+w.c2+w.c6+w.c7+w.c9=0:=JZ 0 1 7 [h,u,l,l,d,u,u,l,e] hw
abbrev R3(v w:CVec):Prop:=v.c0+v.c9+v.c8=0∧1≤v.c1∧1≤v.c7∧2≤v.s8∧v.s6+v.s5≤0∧w.c4=v.s6+v.s5+1∧w.c5+1=v.s7∧w.c7+1=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c3+w.c6+w.c9=0
lemma L3{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c8=0∧1≤v.c1∧1≤v.c7∧2≤v.s8∧v.s6+v.s5≤0:=by omega):R3 v w:=JZ 0 1 7 [h,d,u,l,d,e] hw
abbrev R4(v w:CVec):Prop:=v.c0+v.c9+v.c8+v.c4+v.c5=0∧1≤v.c1∧1≤v.c7∧2≤v.s8∧1≤v.s6+v.s5∧w.c3=v.s6+v.s5∧w.c4=1∧w.c5+1=v.s7∧w.c7+1=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c6+w.c9=0
lemma L4{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c8+v.c4+v.c5=0∧1≤v.c1∧1≤v.c7∧2≤v.s8∧1≤v.s6+v.s5:=by omega):R4 v w:=JZ 0 1 7 [h,d,u,l,d,u,e] hw
lemma L5{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c8=0∧1≤v.c1∧1≤v.c7∧2≤v.s8∧1≤v.s6+v.s5∧1≤v.s5:=by omega):w.c1=v.s5∧w.c3=v.s6∧w.c4=1∧w.c5+1=v.s7∧w.c7+1=v.s8∧w.c8=1∧w.c0+w.c2+w.c6+w.c9=0:=JZ 0 1 7 [h,d,u,l,d,u,u,l,e] hw
lemma L6{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c6+v.c7+v.c8+v.c2=0∧1≤v.c1∧1≤v.c5∧v.s8≤1:=by omega):w.c0=v.s7+1∧w.c1+1=v.s5∧w.c3=v.s6∧w.c8=v.s8∧w.c2+w.c4+w.c5+w.c6+w.c7+w.c9=0:=JZ 0 1 5 [h,u,h,l,l,l,u,l,d,e] hw
lemma L7{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c6+v.c7+v.c8+v.c2=0∧1≤v.c1∧1≤v.c5∧2≤v.s8:=by omega):w.c0=v.s7+1∧w.c1+1=v.s5∧w.c3=v.s6∧w.c7+1=v.s8∧w.c8=1∧w.c2+w.c4+w.c5+w.c6+w.c9=0:=JZ 0 1 5 [h,d,u,h,l,l,u,l,d,e] hw
lemma L8{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c4+v.c5+v.c6+v.c7+v.c8+v.c2=0∧1≤v.c1∧1≤v.c3∧v.s8≤1∧v.s6+v.s5≤1:=by omega):w.c4=v.s7+v.s6+v.s5∧w.c8=v.s8∧w.c0+w.c1+w.c2+w.c3+w.c5+w.c6+w.c7+w.c9=0:=JZ 0 1 3 [h,u,l,l,l,e] hw
lemma L9{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c4+v.c5+v.c6+v.c7+v.c8+v.c2=0∧1≤v.c1∧1≤v.c3∧v.s8≤1∧2≤v.s6+v.s5:=by omega):w.c3+1=v.s6+v.s5∧w.c4=v.s7+1∧w.c8=v.s8∧w.c0+w.c1+w.c2+w.c5+w.c6+w.c7+w.c9=0:=JZ 0 1 3 [h,u,l,l,l,u,e] hw
lemma L10{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c4+v.c5+v.c6+v.c7+v.c8+v.c2=0∧1≤v.c1∧1≤v.c3∧2≤v.s8∧v.s6+v.s5≤1:=by omega):w.c4=v.s7+v.s6+v.s5∧w.c7+1=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c3+w.c5+w.c6+w.c9=0:=JZ 0 1 3 [h,d,u,l,l,e] hw
lemma L11{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c4+v.c5+v.c6+v.c7+v.c8+v.c2=0∧1≤v.c1∧1≤v.c3∧2≤v.s8∧2≤v.s6+v.s5:=by omega):w.c3+1=v.s6+v.s5∧w.c4=v.s7+1∧w.c7+1=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c5+w.c6+w.c9=0:=JZ 0 1 3 [h,d,u,l,l,u,e] hw
lemma L12{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c2+v.c3+v.c4+v.c5+v.c6+v.c7+v.c8=0∧2≤v.c1:=by omega):w.c7+1=v.s8+v.s7+v.s6+v.s5∧w.c9=1∧w.c0+w.c1+w.c2+w.c3+w.c4+w.c5+w.c6+w.c8=0:=JZ 0 1 1 [u,l,e] hw
lemma L13{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c8=0∧1≤v.c3∧1≤v.c7∧v.s8+v.s5≤0:=by omega):w.c3=v.s8+v.s6+v.s5∧w.c5=v.s7∧w.c0+w.c1+w.c2+w.c4+w.c6+w.c7+w.c8+w.c9=0:=JZ 0 3 7 [h,h,l,l,u,l,e] hw
lemma L14{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c8=0∧1≤v.c3∧1≤v.c7∧1≤v.s8+v.s5:=by omega):w.c1=v.s8+v.s5∧w.c3=v.s6∧w.c5=v.s7∧w.c0+w.c2+w.c4+w.c6+w.c7+w.c8+w.c9=0:=JZ 0 3 7 [h,h,l,l,u,l,u,l,e] hw
lemma L15{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c6+v.c7+v.c8=0∧1≤v.c3∧1≤v.c5∧v.s6≤v.s7+1:=by omega):w.c0=v.s8+v.s7+1∧w.c1+1=v.s5∧w.c4=v.s6∧w.c2+w.c3+w.c5+w.c6+w.c7+w.c8+w.c9=0:=JZ 0 3 5 [h,h,h,l,l,u,l,l,d,e] hw
lemma L16{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c6+v.c7+v.c8=0∧1≤v.c3∧1≤v.c5∧v.s7+2≤v.s6:=by omega):w.c0=v.s8+v.s7+1∧w.c1+1=v.s5∧w.c3+v.s7+1=v.s6∧w.c4=v.s7+1∧w.c2+w.c5+w.c6+w.c7+w.c8+w.c9=0:=JZ 0 3 5 [h,h,h,l,l,d,u,l,d,e] hw
lemma L17{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c4+v.c5+v.c6+v.c7+v.c8=0∧1≤v.c3∧v.s8+v.s6+v.s5≤1:=by omega):w.c5=v.s8+v.s7+v.s6+v.s5∧w.c0+w.c1+w.c2+w.c3+w.c4+w.c6+w.c7+w.c8+w.c9=0:=JZ 0 3 3 [h,h,l,l,e] hw
lemma L18{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c4+v.c5+v.c6+v.c7+v.c8=0∧1≤v.c3∧2≤v.s8+v.s6+v.s5:=by omega):w.c3+1=v.s8+v.s6+v.s5∧w.c5=v.s7+1∧w.c0+w.c1+w.c2+w.c4+w.c6+w.c7+w.c8+w.c9=0:=JZ 0 3 3 [h,h,l,l,u,l,e] hw
lemma L19{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c8+v.c6=0∧1≤v.c5∧1≤v.c7∧v.s5≤1:=by omega):w.c0=v.s8+v.s6+1∧w.c1+1=v.s5∧w.c4=1∧w.c5+1=v.s7∧w.c2+w.c3+w.c6+w.c7+w.c8+w.c9=0:=JZ 0 5 7 [h,h,l,l,d,u,h,l,u,e] hw
lemma L20{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c8+v.c6=0∧1≤v.c5∧1≤v.c7∧2≤v.s5:=by omega):w.c0=v.s8+v.s6+1∧w.c1+1=v.s5∧w.c4=1∧w.c5+1=v.s7∧w.c2+w.c3+w.c6+w.c7+w.c8+w.c9=0:=JZ 0 5 7 [h,h,l,l,d,u,h,l,u,e] hw
lemma L21{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c6+v.c7+v.c8=0∧1≤v.c5:=by omega):w.c1=v.s8+v.s7+v.s6+v.s5∧w.c0+w.c2+w.c3+w.c4+w.c5+w.c6+w.c7+w.c8+w.c9=0:=JZ 0 5 5 [h,h,h,h,l,l,l,l,e] hw
lemma L22{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c5+v.c6+v.c8=0∧1≤v.c7:=by omega):w.c3=v.s8+v.s6+v.s5+1∧w.c5+1=v.s7∧w.c0+w.c1+w.c2+w.c4+w.c6+w.c7+w.c8+w.c9=0:=JZ 0 7 7 [h,h,l,l,u,l,e] hw
lemma L23{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c7+v.c6=0∧1≤v.c4∧1≤v.c8∧v.s8≤1∧v.s5≤v.s6+1:=by omega):w.c2=v.s7+v.s6+v.s5∧w.c6=v.s8∧w.c0+w.c1+w.c3+w.c4+w.c5+w.c7+w.c8+w.c9=0:=JZ 0 4 8 [h,l,l,u,h,h,l,e] hw
lemma L24{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c7+v.c6=0∧1≤v.c4∧1≤v.c8∧v.s8≤1∧v.s6+2≤v.s5:=by omega):w.c1+1=v.s7+v.s5∧w.c2=v.s6+1∧w.c6=v.s8∧w.c0+w.c3+w.c4+w.c5+w.c7+w.c8+w.c9=0:=JZ 0 4 8 [h,l,l,u,h,h,l,d,e] hw
lemma L25{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c7+v.c8=0∧1≤v.c2∧1≤v.c6∧v.s7≤v.s8+1∧v.s6≤1∧v.s8+v.s5≤0:=by omega):w.c2=v.s8+v.s6+v.s5∧w.c6=v.s7∧w.c0+w.c1+w.c3+w.c4+w.c5+w.c7+w.c8+w.c9=0:=JZ 0 2 6 [h,h,l,u,l,l,l,e] hw
lemma L26{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c7+v.c8+v.c4+v.c5=0∧1≤v.c1∧1≤v.c6∧v.s8≤1∧v.s6≤1:=by omega):w.c2=v.s6+v.s5∧w.c5=v.s7∧w.c8=v.s8∧w.c0+w.c1+w.c3+w.c4+w.c6+w.c7+w.c9=0:=JZ 0 1 6 [h,u,l,l,u,l,l,e] hw
lemma L27{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c7+v.c8+v.c4+v.c5=0∧1≤v.c1∧1≤v.c6∧2≤v.s8∧v.s6≤1:=by omega):w.c2=v.s6+v.s5∧w.c5=v.s7∧w.c7+1=v.s8∧w.c8=1∧w.c0+w.c1+w.c3+w.c4+w.c6+w.c9=0:=JZ 0 1 6 [h,d,u,l,u,l,l,e] hw
lemma L28{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c3+v.c6=0∧1≤v.c2∧1≤v.c8∧1≤v.s6+v.s5:=by omega):w.c1=v.s6+v.s5∧w.c5=v.s7∧w.c7=v.s8∧w.c0+w.c2+w.c3+w.c4+w.c6+w.c8+w.c9=0:=JZ 0 2 8 [h,l,u,l,u,h,l,l,e] hw
lemma L29{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c8+v.c3+v.c6=0∧1≤v.c1∧1≤v.c7∧v.s8≤1∧v.s7≤1∧1≤v.s6+v.s5:=by omega):w.c1=v.s6+v.s5∧w.c4=v.s7∧w.c8=v.s8∧w.c0+w.c2+w.c3+w.c5+w.c6+w.c7+w.c9=0:=JZ 0 1 7 [h,u,l,l,l,u,h,l,e] hw
lemma L30{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c7=0∧1≤v.c3∧1≤v.c8∧v.s8≤1∧v.s8+v.s6≤v.s7+2∧1≤v.s7+v.s5:=by omega):w.c1=v.s7+v.s5∧w.c4=v.s6∧w.c6=v.s8∧w.c0+w.c2+w.c3+w.c5+w.c7+w.c8+w.c9=0:=JZ 0 3 8 [h,l,l,u,h,u,l,l,e] hw
lemma L31{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c7=0∧1≤v.c3∧1≤v.c8∧v.s8≤1∧v.s7+3≤v.s8+v.s6∧1≤v.s7+v.s5:=by omega):w.c1=v.s7+v.s5∧w.c3+v.s7+2=v.s8+v.s6∧w.c4+v.s8=v.s7+2∧w.c6=v.s8∧w.c0+w.c2+w.c5+w.c7+w.c8+w.c9=0:=JZ 0 3 8 [h,l,l,u,h,d,u,l,e] hw
lemma L32{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c7+v.c8+v.c2=0∧1≤v.c1∧1≤v.c6∧v.s8≤1∧v.s6≤1∧1≤v.s7+v.s5:=by omega):w.c1=v.s7+v.s5∧w.c2=v.s6∧w.c8=v.s8∧w.c0+w.c3+w.c4+w.c5+w.c6+w.c7+w.c9=0:=JZ 0 1 6 [h,u,h,l,l,l,l,u,e] hw
lemma L33{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c7+v.c8+v.c2=0∧1≤v.c1∧1≤v.c6∧2≤v.s8∧v.s6≤1∧1≤v.s7+v.s5:=by omega):w.c1=v.s7+v.s5∧w.c2=v.s6∧w.c7+1=v.s8∧w.c8=1∧w.c0+w.c3+w.c4+w.c5+w.c6+w.c9=0:=JZ 0 1 6 [h,d,u,h,l,l,l,u,e] hw
lemma L34{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9=0∧1≤v.c1∧1≤v.c8∧v.s8≤2∧1≤v.s7+v.s6+v.s5∧v.s6+v.s5≤0:=by omega):w.c5=v.s7+v.s6+v.s5∧w.c6+1=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c3+w.c4+w.c7+w.c9=0:=JZ 0 1 8 [h,d,l,u,e] hw
lemma L35{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c7=0∧1≤v.c5∧1≤v.c8∧v.s8≤1∧v.s5≤1:=by omega):w.c0=v.s7+v.s5∧w.c3=v.s6∧w.c6=v.s8∧w.c1+w.c2+w.c4+w.c5+w.c7+w.c8+w.c9=0:=JZ 0 5 8 [h,l,l,u,h,l,u,h,l,e] hw
lemma L36{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c7=0∧1≤v.c5∧1≤v.c8∧v.s8≤1∧2≤v.s5:=by omega):w.c0=v.s7+1∧w.c1+1=v.s5∧w.c3=v.s6∧w.c6=v.s8∧w.c2+w.c4+w.c5+w.c7+w.c8+w.c9=0:=JZ 0 5 8 [h,l,l,u,h,l,u,l,u,e] hw
lemma L37{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c7+v.c8+v.c2=0∧1≤v.c1∧1≤v.c6∧v.s8≤1∧1≤v.s7+v.s5:=by omega):w.c1=v.s7+v.s5∧w.c2=1∧w.c3+1=v.s6∧w.c8=v.s8∧w.c0+w.c4+w.c5+w.c6+w.c7+w.c9=0:=JZ 0 1 6 [h,u,h,l,l,l,d,u,e] hw
lemma L38{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c7+v.c8+v.c2=0∧1≤v.c1∧1≤v.c6∧2≤v.s8∧1≤v.s7+v.s5:=by omega):w.c1=v.s7+v.s5∧w.c2=1∧w.c3+1=v.s6∧w.c7+1=v.s8∧w.c8=1∧w.c0+w.c4+w.c5+w.c6+w.c9=0:=JZ 0 1 6 [h,d,u,h,l,l,d,u,e] hw
lemma L39{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c4+v.c5=0∧1≤v.c1∧1≤v.c8∧v.s8≤2∧1≤v.s7+v.s6+v.s5∧1≤v.s6+v.s5:=by omega):w.c3=v.s6+v.s5∧w.c5=v.s7∧w.c6+1=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c4+w.c7+w.c9=0:=JZ 0 1 8 [h,d,l,u,u,l,e] hw
lemma L40{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c2+v.c7=0∧1≤v.c1∧1≤v.c8∧1≤v.s7+v.s6+v.s5∧1≤v.s7+v.s5:=by omega):w.c1=v.s7+v.s5∧w.c3=v.s6∧w.c6=1∧w.c7+2=v.s8∧w.c8=1∧w.c0+w.c2+w.c4+w.c5+w.c9=0:=JZ 0 1 8 [h,d,d,u,h,l,u,l,e] hw
abbrev R41(v w:CVec):Prop:=v.c0+v.c9+v.c4+v.c5=0∧1≤v.c1∧1≤v.c8∧1≤v.s7+v.s6+v.s5∧1≤v.s6+v.s5∧w.c3=v.s6+v.s5∧w.c5=v.s7∧w.c6=1∧w.c7+2=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c4+w.c9=0
lemma L41{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c4+v.c5=0∧1≤v.c1∧1≤v.c8∧1≤v.s7+v.s6+v.s5∧1≤v.s6+v.s5:=by omega):R41 v w:=JZ 0 1 8 [h,d,d,u,u,l,e] hw
lemma L42{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c4+v.c5=0∧1≤v.c3∧1≤v.c8∧v.s8≤1∧3≤v.s8+v.s6:=by omega):w.c3+2=v.s8+v.s6+v.s5∧w.c4+v.s8=2∧w.c5=v.s7∧w.c6=v.s8∧w.c0+w.c1+w.c2+w.c7+w.c8+w.c9=0:=JZ 0 3 8 [h,l,l,u,u,d,e] hw
lemma L43{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2=0∧1≤v.c3∧1≤v.c8∧v.s8≤1∧3≤v.s8+v.s6∧1≤v.s5:=by omega):w.c1=v.s5∧w.c3+2=v.s8+v.s6∧w.c4+v.s8=2∧w.c5=v.s7∧w.c6=v.s8∧w.c0+w.c2+w.c7+w.c8+w.c9=0:=JZ 0 3 8 [h,l,l,u,u,d,u,l,e] hw
lemma L44{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c7+v.c8=0∧1≤v.c3∧1≤v.c6∧1≤v.s8+v.s7+v.s5:=by omega):w.c1=v.s8+v.s7+v.s5∧w.c2+v.s7=1∧w.c3+2=v.s6∧w.c4=v.s7+1∧w.c0+w.c5+w.c6+w.c7+w.c8+w.c9=0:=JZ 0 3 6 [h,h,h,l,l,d,d,u,e] hw
lemma L45{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c6=0∧1≤v.c4∧1≤v.c8∧v.s8≤1∧v.s5≤v.s6+1:=by omega):w.c2=v.s6+v.s5∧w.c5=v.s7∧w.c6=v.s8∧w.c0+w.c1+w.c3+w.c4+w.c7+w.c8+w.c9=0:=JZ 0 4 8 [h,l,l,u,u,h,l,e] hw
abbrev R46(v w:CVec):Prop:=v.c0+v.c9+v.c1+v.c2+v.c3+v.c6=0∧1≤v.c4∧1≤v.c8∧v.s8≤1∧v.s6+2≤v.s5∧w.c1+1=v.s5∧w.c2=v.s6+1∧w.c5=v.s7∧w.c6=v.s8∧w.c0+w.c3+w.c4+w.c7+w.c8+w.c9=0
lemma L46{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c6=0∧1≤v.c4∧1≤v.c8∧v.s8≤1∧v.s6+2≤v.s5:=by omega):R46 v w:=JZ 0 4 8 [h,l,l,u,u,h,l,d,e] hw
lemma L47{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c7+v.c8=0∧1≤v.c2∧1≤v.c6∧v.s7≤v.s8+1∧v.s6≤1∧1≤v.s8+v.s5:=by omega):w.c1=v.s8+v.s5∧w.c2=v.s6∧w.c6=v.s7∧w.c0+w.c3+w.c4+w.c5+w.c7+w.c8+w.c9=0:=JZ 0 2 6 [h,h,l,u,l,l,l,u,e] hw
lemma L48{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c7+v.c8=0∧1≤v.c1∧1≤v.c6∧v.s8≤1∧v.s6≤1∧1≤v.s5:=by omega):w.c1=v.s5∧w.c2=v.s6∧w.c5=v.s7∧w.c8=v.s8∧w.c0+w.c3+w.c4+w.c6+w.c7+w.c9=0:=JZ 0 1 6 [h,u,l,l,u,l,l,u,e] hw
lemma L49{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c7+v.c8=0∧1≤v.c1∧1≤v.c6∧2≤v.s8∧v.s6≤1∧1≤v.s5:=by omega):w.c1=v.s5∧w.c2=v.s6∧w.c5=v.s7∧w.c7+1=v.s8∧w.c8=1∧w.c0+w.c3+w.c4+w.c6+w.c9=0:=JZ 0 1 6 [h,d,u,l,u,l,l,u,e] hw
lemma L50{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c3+v.c6=0∧1≤v.c1∧1≤v.c8∧1≤v.s7+v.s6+v.s5∧1≤v.s6+v.s5:=by omega):w.c1=v.s6+v.s5∧w.c5=v.s7∧w.c6=1∧w.c7+2=v.s8∧w.c8=1∧w.c0+w.c2+w.c3+w.c4+w.c9=0:=JZ 0 1 8 [h,d,d,u,u,h,l,l,e] hw
lemma L51{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9=0∧1≤v.c1∧1≤v.c8∧v.s8≤2∧1≤v.s7+v.s6+v.s5∧1≤v.s6+v.s5∧1≤v.s5:=by omega):w.c1=v.s5∧w.c3=v.s6∧w.c5=v.s7∧w.c6+1=v.s8∧w.c8=1∧w.c0+w.c2+w.c4+w.c7+w.c9=0:=JZ 0 1 8 [h,d,l,u,u,l,u,l,e] hw
lemma L52{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2=0∧1≤v.c3∧1≤v.c8∧v.s8≤1∧v.s8+v.s6≤2∧1≤v.s5:=by omega):w.c1=v.s5∧w.c4=v.s6∧w.c5=v.s7∧w.c6=v.s8∧w.c0+w.c2+w.c3+w.c7+w.c8+w.c9=0:=JZ 0 3 8 [h,l,l,u,u,u,l,l,e] hw
lemma L53{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9=0∧1≤v.c1∧1≤v.c8∧1≤v.s7+v.s6+v.s5∧v.s6+v.s5≤0:=by omega):w.c5=v.s7+v.s6+v.s5∧w.c6=1∧w.c7+2=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c3+w.c4+w.c9=0:=JZ 0 1 8 [h,d,d,u,e] hw
lemma L54{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4=0∧1≤v.c5∧1≤v.c8∧v.s8≤1∧v.s5≤1:=by omega):w.c0=v.s5∧w.c3=v.s6∧w.c5=v.s7∧w.c6=v.s8∧w.c1+w.c2+w.c4+w.c7+w.c8+w.c9=0:=JZ 0 5 8 [h,l,l,u,u,l,u,h,l,e] hw
lemma L55{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4=0∧1≤v.c5∧1≤v.c8∧v.s8≤1∧2≤v.s5:=by omega):w.c0=1∧w.c1+1=v.s5∧w.c3=v.s6∧w.c5=v.s7∧w.c6=v.s8∧w.c2+w.c4+w.c7+w.c8+w.c9=0:=JZ 0 5 8 [h,l,l,u,u,l,u,l,u,e] hw
abbrev R56(v w:CVec):Prop:=v.c0+v.c9=0∧1≤v.c1∧1≤v.c8∧1≤v.s7+v.s6+v.s5∧1≤v.s6+v.s5∧1≤v.s5∧w.c1=v.s5∧w.c3=v.s6∧w.c5=v.s7∧w.c6=1∧w.c7+2=v.s8∧w.c8=1∧w.c0+w.c2+w.c4+w.c9=0
lemma L56{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9=0∧1≤v.c1∧1≤v.c8∧1≤v.s7+v.s6+v.s5∧1≤v.s6+v.s5∧1≤v.s5:=by omega):R56 v w:=JZ 0 1 8 [h,d,d,u,u,l,u,l,e] hw
lemma L57{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c1+v.c2+v.c3+v.c4+v.c5+v.c6+v.c8=0∧v.c9=1∧1≤v.c7:=by omega):w.c4=v.s8+v.s6+v.s5+1∧w.c5+1=v.s7∧w.c8=1∧w.c0+w.c1+w.c2+w.c3+w.c6+w.c7+w.c9=0:=JZ 0 7 9 [l,u,h,l,u,e] hw
lemma L58{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c6+v.c7+v.c8=0∧1≤v.c3∧1≤v.c5∧v.s6≤v.s7+1∧v.s5≤1:=by omega):w.c0=v.s8+v.s7+v.s5∧w.c4=v.s6∧w.c1+w.c2+w.c3+w.c5+w.c6+w.c7+w.c8+w.c9=0:=JZ 0 3 5 [h,h,h,l,l,u,l,l,l,e] hw
lemma L59{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c6+v.c7+v.c8=0∧1≤v.c3∧1≤v.c5∧v.s7+2≤v.s6∧v.s5≤1:=by omega):w.c0=v.s8+v.s7+v.s5∧w.c3+v.s7+1=v.s6∧w.c4=v.s7+1∧w.c1+w.c2+w.c5+w.c6+w.c7+w.c8+w.c9=0:=JZ 0 3 5 [h,h,h,l,l,d,u,l,l,e] hw
lemma L60{v w:CVec}(hw:NStep 0 v w)(_g:v.c0=0∧v.c9=1∧1≤v.c1∧v.s7+v.s6+v.s5≤0:=by omega):w.c7=v.s8+v.s7+v.s6+v.s5∧w.c9=1∧w.c0+w.c1+w.c2+w.c3+w.c4+w.c5+w.c6+w.c8=0:=JZ 0 1 9 [u,l,e] hw
lemma L61{v w:CVec}(hw:NStep 0 v w)(_g:v.c0=0∧v.c9=1∧1≤v.c1∧1≤v.s7+v.s6+v.s5∧v.s6+v.s5≤0:=by omega):w.c5=v.s7+v.s6+v.s5∧w.c7=v.s8∧w.c9=1∧w.c0+w.c1+w.c2+w.c3+w.c4+w.c6+w.c8=0:=JZ 0 1 9 [u,l,u,l,e] hw
abbrev R62(v w:CVec):Prop:=v.c0+v.c4+v.c5=0∧v.c9=1∧1≤v.c1∧1≤v.s7+v.s6+v.s5∧1≤v.s6+v.s5∧w.c3=v.s6+v.s5∧w.c5=v.s7∧w.c7=v.s8∧w.c9=1∧w.c0+w.c1+w.c2+w.c4+w.c6+w.c8=0
lemma L62{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c4+v.c5=0∧v.c9=1∧1≤v.c1∧1≤v.s7+v.s6+v.s5∧1≤v.s6+v.s5:=by omega):R62 v w:=JZ 0 1 9 [u,l,u,l,u,l,e] hw
abbrev R63(v w:CVec):Prop:=v.c0=0∧v.c9=1∧1≤v.c1∧1≤v.s7+v.s6+v.s5∧1≤v.s6+v.s5∧1≤v.s5∧w.c1=v.s5∧w.c3=v.s6∧w.c5=v.s7∧w.c7=v.s8∧w.c9=1∧w.c0+w.c2+w.c4+w.c6+w.c8=0
lemma L63{v w:CVec}(hw:NStep 0 v w)(_g:v.c0=0∧v.c9=1∧1≤v.c1∧1≤v.s7+v.s6+v.s5∧1≤v.s6+v.s5∧1≤v.s5:=by omega):R63 v w:=JZ 0 1 9 [u,l,u,l,u,l,u,l,e] hw
lemma L64{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c1+v.c2+v.c8=0∧v.c9=1∧1≤v.c3∧v.s6≤1∧v.s8+v.s5≤0:=by omega):w.c4=v.s8+v.s6+v.s5∧w.c5=v.s7∧w.c8=1∧w.c0+w.c1+w.c2+w.c3+w.c6+w.c7+w.c9=0:=JZ 0 3 9 [l,u,h,l,u,e] hw
lemma L65{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c1+v.c2+v.c8=0∧v.c9=1∧1≤v.c3∧v.s6≤1∧1≤v.s8+v.s5:=by omega):w.c1=v.s8+v.s5∧w.c4=v.s6∧w.c5=v.s7∧w.c8=1∧w.c0+w.c2+w.c3+w.c6+w.c7+w.c9=0:=JZ 0 3 9 [l,u,h,l,u,u,l,l,e] hw
abbrev R66(v w:CVec):Prop:=v.c0+v.c1+v.c2+v.c8=0∧v.c9=1∧1≤v.c3∧2≤v.s6∧v.s8+v.s5≤0∧w.c3+1=v.s8+v.s6+v.s5∧w.c4=1∧w.c5=v.s7∧w.c8=1∧w.c0+w.c1+w.c2+w.c6+w.c7+w.c9=0
lemma L66{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c1+v.c2+v.c8=0∧v.c9=1∧1≤v.c3∧2≤v.s6∧v.s8+v.s5≤0:=by omega):R66 v w:=JZ 0 3 9 [l,u,h,l,u,d,e] hw
lemma L67{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c1+v.c2+v.c8=0∧v.c9=1∧1≤v.c3∧2≤v.s6∧1≤v.s8+v.s5:=by omega):w.c1=v.s8+v.s5∧w.c3+1=v.s6∧w.c4=1∧w.c5=v.s7∧w.c8=1∧w.c0+w.c2+w.c6+w.c7+w.c9=0:=JZ 0 3 9 [l,u,h,l,u,d,u,l,e] hw
lemma L68{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c1+v.c2+v.c3+v.c4+v.c8+v.c6=0∧v.c9=1∧1≤v.c5∧v.s5≤1:=by omega):w.c0=v.s8+v.s6+1∧w.c1+1=v.s5∧w.c5=v.s7∧w.c8=1∧w.c2+w.c3+w.c4+w.c6+w.c7+w.c9=0:=JZ 0 5 9 [l,u,h,l,u,h,l,l,u,e] hw
lemma L69{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c1+v.c2+v.c3+v.c4+v.c8+v.c6=0∧v.c9=1∧1≤v.c5∧2≤v.s5:=by omega):w.c0=v.s8+v.s6+1∧w.c1+1=v.s5∧w.c5=v.s7∧w.c8=1∧w.c2+w.c3+w.c4+w.c6+w.c7+w.c9=0:=JZ 0 5 9 [l,u,h,l,u,h,l,l,u,e] hw
lemma L70{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c1+v.c2+v.c3+v.c4+v.c5+v.c6+v.c7+v.c8=0∧v.c9=1:=by omega):w.c7=v.s8+v.s7+v.s6+v.s5+1∧w.c0+w.c1+w.c2+w.c3+w.c4+w.c5+w.c6+w.c8+w.c9=0:=JZ 0 9 9 [h,l,e] hw
lemma L71{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c2+v.c7+v.c3+v.c6=0∧1≤v.c1∧1≤v.c8∧1≤v.s7+v.s6+v.s5:=by omega):w.c1=v.s7+v.s6+v.s5∧w.c6=1∧w.c7+2=v.s8∧w.c8=1∧w.c0+w.c2+w.c3+w.c4+w.c5+w.c9=0:=JZ 0 1 8 [h,d,d,u,h,h,l,l,e] hw
lemma L72{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c7+v.c8=0∧1≤v.c3∧1≤v.c6∧v.s6≤2∧1≤v.s8+v.s7+v.s5:=by omega):w.c1=v.s8+v.s7+v.s5∧w.c2+v.s7+1=v.s6∧w.c4=v.s7+1∧w.c0+w.c3+w.c5+w.c6+w.c7+w.c8+w.c9=0:=JZ 0 3 6 [h,h,h,l,l,d,l,u,e] hw
lemma L73{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c5+v.c6+v.c8=0∧1≤v.c7∧v.s7≤1:=by omega):w.c3=v.s8+v.s7+v.s6+v.s5∧w.c0+w.c1+w.c2+w.c4+w.c5+w.c6+w.c7+w.c8+w.c9=0:=JZ 0 7 7 [h,h,h,l,l,l,e] hw
lemma L74{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c6+v.c7+v.c8=0∧1≤v.c1∧1≤v.c5∧v.s8≤1:=by omega):w.c0=1∧w.c1+1=v.s5∧w.c3=v.s6∧w.c5=v.s7∧w.c8=v.s8∧w.c2+w.c4+w.c6+w.c7+w.c9=0:=JZ 0 1 5 [h,u,l,l,u,l,u,l,d,e] hw
lemma L75{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c6+v.c7+v.c8=0∧1≤v.c1∧1≤v.c5∧2≤v.s8:=by omega):w.c0=1∧w.c1+1=v.s5∧w.c3=v.s6∧w.c5=v.s7∧w.c7+1=v.s8∧w.c8=1∧w.c2+w.c4+w.c6+w.c9=0:=JZ 0 1 5 [h,d,u,l,u,l,u,l,d,e] hw
lemma L76{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c5+v.c6+v.c7+v.c8=0∧1≤v.c1∧1≤v.c4∧v.s8≤1∧v.s5≤1:=by omega):w.c2=v.s5∧w.c3=v.s6∧w.c5=v.s7∧w.c8=v.s8∧w.c0+w.c1+w.c4+w.c6+w.c7+w.c9=0:=JZ 0 1 4 [h,u,l,l,u,l,d,e] hw
lemma L77{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c5+v.c6+v.c7+v.c8=0∧1≤v.c1∧1≤v.c4∧2≤v.s8∧v.s5≤1:=by omega):w.c2=v.s5∧w.c3=v.s6∧w.c5=v.s7∧w.c7+1=v.s8∧w.c8=1∧w.c0+w.c1+w.c4+w.c6+w.c9=0:=JZ 0 1 4 [h,d,u,l,u,l,d,e] hw
abbrev R78(v w:CVec):Prop:=v.c0+v.c9+v.c1+v.c8=0∧1≤v.c2∧1≤v.c7∧1≤v.s8+v.s6+v.s5∧1≤v.s8+v.s5∧w.c1=v.s8+v.s5∧w.c3=v.s6∧w.c4+v.s8=1∧w.c5+2=v.s7∧w.c6=v.s8+1∧w.c0+w.c2+w.c7+w.c8+w.c9=0
lemma L78{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c8=0∧1≤v.c2∧1≤v.c7∧1≤v.s8+v.s6+v.s5∧1≤v.s8+v.s5:=by omega):R78 v w:=JZ 0 2 7 [h,h,l,d,d,u,u,l,e] hw
lemma L79{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c6+v.c7+v.c8=0∧1≤v.c2∧1≤v.c5∧v.s7≤v.s8+1:=by omega):w.c0=v.s8+1∧w.c1+1=v.s5∧w.c3=v.s6∧w.c6=v.s7∧w.c2+w.c4+w.c5+w.c7+w.c8+w.c9=0:=JZ 0 2 5 [h,h,l,u,l,l,u,l,d,e] hw
lemma L80{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c5+v.c6+v.c7+v.c8=0∧1≤v.c2∧1≤v.c4∧v.s7≤v.s8+1∧v.s8+v.s5≤1:=by omega):w.c2=v.s8+v.s5∧w.c3=v.s6∧w.c6=v.s7∧w.c0+w.c1+w.c4+w.c5+w.c7+w.c8+w.c9=0:=JZ 0 2 4 [h,h,l,u,l,l,d,e] hw
lemma L81{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1=0∧1≤v.c2∧1≤v.c8∧1≤v.s6+v.s5∧1≤v.s5:=by omega):w.c1=v.s5∧w.c3=v.s6∧w.c5=v.s7∧w.c7=v.s8∧w.c0+w.c2+w.c4+w.c6+w.c8+w.c9=0:=JZ 0 2 8 [h,l,u,l,u,l,u,l,e] hw
lemma L82{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c8=0∧1≤v.c1∧1≤v.c7∧v.s8≤1∧v.s7≤1∧1≤v.s6+v.s5∧1≤v.s5:=by omega):w.c1=v.s5∧w.c3=v.s6∧w.c4=v.s7∧w.c8=v.s8∧w.c0+w.c2+w.c5+w.c6+w.c7+w.c9=0:=JZ 0 1 7 [h,u,l,l,l,u,u,l,e] hw
lemma L83{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c2+v.c7=0∧1≤v.c1∧1≤v.c8∧v.s8≤2∧1≤v.s7+v.s6+v.s5∧1≤v.s7+v.s5:=by omega):w.c1=v.s7+v.s5∧w.c3=v.s6∧w.c6+1=v.s8∧w.c8=1∧w.c0+w.c2+w.c4+w.c5+w.c7+w.c9=0:=JZ 0 1 8 [h,d,l,u,h,l,u,l,e] hw
lemma L84{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c2+v.c7=0∧1≤v.c1∧1≤v.c8∧v.s8≤2∧1≤v.s7+v.s6+v.s5∧v.s7+v.s5≤0:=by omega):w.c3=v.s7+v.s6+v.s5∧w.c6+1=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c4+w.c5+w.c7+w.c9=0:=JZ 0 1 8 [h,d,l,u,h,l,e] hw
lemma L85{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c7+v.c8=0∧1≤v.c2∧1≤v.c6∧v.s7≤v.s8+1∧v.s8+v.s5≤0:=by omega):w.c2=v.s8+v.s5+1∧w.c3+1=v.s6∧w.c6=v.s7∧w.c0+w.c1+w.c4+w.c5+w.c7+w.c8+w.c9=0:=JZ 0 2 6 [h,h,l,u,l,l,d,e] hw
lemma L86{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c7+v.c8+v.c4+v.c5=0∧1≤v.c1∧1≤v.c6∧v.s8≤1:=by omega):w.c2=v.s5+1∧w.c3+1=v.s6∧w.c5=v.s7∧w.c8=v.s8∧w.c0+w.c1+w.c4+w.c6+w.c7+w.c9=0:=JZ 0 1 6 [h,u,l,l,u,l,d,e] hw
lemma L87{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c7+v.c8=0∧1≤v.c1∧1≤v.c6∧v.s8≤1∧1≤v.s5:=by omega):w.c1=v.s5∧w.c2=1∧w.c3+1=v.s6∧w.c5=v.s7∧w.c8=v.s8∧w.c0+w.c4+w.c6+w.c7+w.c9=0:=JZ 0 1 6 [h,u,l,l,u,l,d,u,e] hw
lemma L88{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c7+v.c8+v.c4+v.c5=0∧1≤v.c1∧1≤v.c6∧2≤v.s8:=by omega):w.c2=v.s5+1∧w.c3+1=v.s6∧w.c5=v.s7∧w.c7+1=v.s8∧w.c8=1∧w.c0+w.c1+w.c4+w.c6+w.c9=0:=JZ 0 1 6 [h,d,u,l,u,l,d,e] hw
lemma L89{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c7+v.c8=0∧1≤v.c1∧1≤v.c6∧2≤v.s8∧1≤v.s5:=by omega):w.c1=v.s5∧w.c2=1∧w.c3+1=v.s6∧w.c5=v.s7∧w.c7+1=v.s8∧w.c8=1∧w.c0+w.c4+w.c6+w.c9=0:=JZ 0 1 6 [h,d,u,l,u,l,d,u,e] hw
lemma L90{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c8=0∧1≤v.c2∧1≤v.c7∧1≤v.s8+v.s6+v.s5∧v.s8+v.s5≤0:=by omega):w.c3=v.s8+v.s6+v.s5∧w.c4+v.s8=1∧w.c5+2=v.s7∧w.c6=v.s8+1∧w.c0+w.c1+w.c2+w.c7+w.c8+w.c9=0:=JZ 0 2 7 [h,h,l,d,d,u,e] hw
lemma L91{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c7+v.c8=0∧1≤v.c2∧1≤v.c6∧v.s7≤v.s8+1∧1≤v.s8+v.s5:=by omega):w.c1=v.s8+v.s5∧w.c2=1∧w.c3+1=v.s6∧w.c6=v.s7∧w.c0+w.c4+w.c5+w.c7+w.c8+w.c9=0:=JZ 0 2 6 [h,h,l,u,l,l,d,u,e] hw
lemma L92{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c7=0∧1≤v.c3∧1≤v.c8∧v.s8≤1∧v.s7+3≤v.s8+v.s6∧v.s7+v.s5≤0:=by omega):w.c3+2=v.s8+v.s6+v.s5∧w.c4+v.s8=v.s7+2∧w.c6=v.s8∧w.c0+w.c1+w.c2+w.c5+w.c7+w.c8+w.c9=0:=JZ 0 3 8 [h,l,l,u,h,d,e] hw
lemma L93{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c2+v.c7=0∧1≤v.c1∧1≤v.c8∧1≤v.s7+v.s6+v.s5∧v.s7+v.s5≤0:=by omega):w.c3=v.s7+v.s6+v.s5∧w.c6=1∧w.c7+2=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c4+w.c5+w.c9=0:=JZ 0 1 8 [h,d,d,u,h,l,e] hw
lemma L94{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1=0∧1≤v.c2∧1≤v.c8∧v.s6+v.s5≤0:=by omega):w.c5=v.s7+v.s6+v.s5∧w.c7=v.s8∧w.c0+w.c1+w.c2+w.c3+w.c4+w.c6+w.c8+w.c9=0:=JZ 0 2 8 [h,l,u,l,e] hw
lemma L95{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c4+v.c5=0∧1≤v.c2∧1≤v.c8∧1≤v.s6+v.s5:=by omega):w.c3=v.s6+v.s5∧w.c5=v.s7∧w.c7=v.s8∧w.c0+w.c1+w.c2+w.c4+w.c6+w.c8+w.c9=0:=JZ 0 2 8 [h,l,u,l,u,l,e] hw
lemma L96{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4=0∧1≤v.c5∧1≤v.c8∧v.s8≤1∧v.s5≤1:=by omega):w.c0=1∧w.c1+1=v.s5∧w.c3=v.s6∧w.c5=v.s7∧w.c6=v.s8∧w.c2+w.c4+w.c7+w.c8+w.c9=0:=JZ 0 5 8 [h,l,l,u,u,l,u,l,u,e] hw
lemma L97{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c8+v.c6=0∧1≤v.c5∧1≤v.c7∧v.s7≤1∧v.s5≤1:=by omega):w.c0=v.s8+v.s6+1∧w.c1+1=v.s5∧w.c4=v.s7∧w.c2+w.c3+w.c5+w.c6+w.c7+w.c8+w.c9=0:=JZ 0 5 7 [h,h,l,l,l,u,h,l,u,e] hw
lemma L98{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c8+v.c6=0∧1≤v.c5∧1≤v.c7∧v.s7≤1∧2≤v.s5:=by omega):w.c0=v.s8+v.s6+1∧w.c1+1=v.s5∧w.c4=v.s7∧w.c2+w.c3+w.c5+w.c6+w.c7+w.c8+w.c9=0:=JZ 0 5 7 [h,h,l,l,l,u,h,l,u,e] hw
lemma L99{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c6+v.c7+v.c8+v.c2=0∧1≤v.c1∧1≤v.c5∧v.s8≤1∧v.s5≤1:=by omega):w.c0=v.s7+v.s5∧w.c3=v.s6∧w.c8=v.s8∧w.c1+w.c2+w.c4+w.c5+w.c6+w.c7+w.c9=0:=JZ 0 1 5 [h,u,h,l,l,l,u,l,l,e] hw
lemma L100{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c6+v.c7+v.c8+v.c2=0∧1≤v.c1∧1≤v.c5∧2≤v.s8∧v.s5≤1:=by omega):w.c0=v.s7+v.s5∧w.c3=v.s6∧w.c7+1=v.s8∧w.c8=1∧w.c1+w.c2+w.c4+w.c5+w.c6+w.c9=0:=JZ 0 1 5 [h,d,u,h,l,l,u,l,l,e] hw
lemma L101{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c8=0∧1≤v.c1∧1≤v.c7∧2≤v.s8∧v.s7≤1∧1≤v.s6+v.s5∧1≤v.s5:=by omega):w.c1=v.s5∧w.c3=v.s6∧w.c4=v.s7∧w.c7+1=v.s8∧w.c8=1∧w.c0+w.c2+w.c5+w.c6+w.c9=0:=JZ 0 1 7 [h,d,u,l,l,u,u,l,e] hw
lemma L102{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c8=0∧1≤v.c4∧1≤v.c7∧v.s5≤1:=by omega):w.c2=v.s8+v.s5∧w.c3=v.s6∧w.c4=1∧w.c5+1=v.s7∧w.c0+w.c1+w.c6+w.c7+w.c8+w.c9=0:=JZ 0 4 7 [h,h,l,l,d,u,u,e] hw
lemma L103{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c8=0∧1≤v.c4∧1≤v.c7∧2≤v.s5:=by omega):w.c1+1=v.s8+v.s5∧w.c2=1∧w.c3=v.s6∧w.c4=1∧w.c5+1=v.s7∧w.c0+w.c6+w.c7+w.c8+w.c9=0:=JZ 0 4 7 [h,h,l,l,d,u,u,d,e] hw
lemma L104{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c7+v.c8=0∧1≤v.c4∧1≤v.c6:=by omega):w.c1=v.s8+v.s7+v.s5∧w.c3=v.s6∧w.c0+w.c2+w.c4+w.c5+w.c6+w.c7+w.c8+w.c9=0:=JZ 0 4 6 [h,h,h,l,l,l,u,l,e] hw
lemma L105{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c2+v.c7+v.c3+v.c6=0∧1≤v.c1∧1≤v.c8∧v.s8≤2∧1≤v.s7+v.s6+v.s5:=by omega):w.c1=v.s7+v.s6+v.s5∧w.c6+1=v.s8∧w.c8=1∧w.c0+w.c2+w.c3+w.c4+w.c5+w.c7+w.c9=0:=JZ 0 1 8 [h,d,l,u,h,h,l,l,e] hw
lemma L106{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c5=0∧1≤v.c6∧1≤v.c8∧v.s8≤1∧v.s6≤1:=by omega):w.c2=v.s6+v.s5∧w.c5=v.s7∧w.c6=v.s8∧w.c0+w.c1+w.c3+w.c4+w.c7+w.c8+w.c9=0:=JZ 0 6 8 [h,l,l,u,u,h,l,e] hw
lemma L217{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c1+v.c4+v.c5=0∧v.c9=1∧1≤v.c2∧v.s7≤1∧1≤v.s6+v.s5:=by omega):w.c3=v.s6+v.s5∧w.c6=v.s7∧w.c7=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c4+w.c5+w.c9=0:=JZ 0 2 9 [l,u,u,u,l,l,e] hw
lemma L218{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c1=0∧v.c9=1∧1≤v.c2∧v.s7≤1∧1≤v.s6+v.s5∧1≤v.s5:=by omega):w.c1=v.s5∧w.c3=v.s6∧w.c6=v.s7∧w.c7=v.s8∧w.c8=1∧w.c0+w.c2+w.c4+w.c5+w.c9=0:=JZ 0 2 9 [l,u,u,u,l,l,u,l,e] hw
lemma L219{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c1+v.c4+v.c5=0∧v.c9=1∧1≤v.c2∧2≤v.s7∧1≤v.s6+v.s5:=by omega):w.c3=v.s6+v.s5∧w.c5+1=v.s7∧w.c6=1∧w.c7=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c4+w.c9=0:=JZ 0 2 9 [l,u,u,d,u,l,e] hw
lemma L220{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c1=0∧v.c9=1∧1≤v.c2∧2≤v.s7∧1≤v.s6+v.s5∧1≤v.s5:=by omega):w.c1=v.s5∧w.c3=v.s6∧w.c5+1=v.s7∧w.c6=1∧w.c7=v.s8∧w.c8=1∧w.c0+w.c2+w.c4+w.c9=0:=JZ 0 2 9 [l,u,u,d,u,l,u,l,e] hw
lemma L281{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c1+v.c2=0∧v.c9=1∧1≤v.c3∧2≤v.s6∧1≤v.s5:=by omega):w.c1=v.s5∧w.c3+1=v.s6∧w.c4=1∧w.c5=v.s7∧w.c7=v.s8∧w.c8=1∧w.c0+w.c2+w.c6+w.c9=0:=JZ 0 3 9 [l,u,u,l,u,d,u,l,e] hw
lemma L466{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c8=0∧1≤v.c2∧1≤v.c7∧v.s8+v.s6+v.s5≤0:=by omega):w.c4=v.s6+v.s5+1∧w.c5+2=v.s7∧w.c6=v.s8+1∧w.c0+w.c1+w.c2+w.c3+w.c7+w.c8+w.c9=0:=JZ 0 2 7 [h,h,l,d,d,e] hw
lemma L930{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c3+v.c4+v.c5+v.c6+v.c7+v.c8=0∧1≤v.c1∧1≤v.c2∧v.s7+v.s6+v.s5≤1:=by omega):w.c6=v.s7+v.s6+v.s5∧w.c7+1=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c3+w.c4+w.c5+w.c9=0:=JZ 0 1 2 [h,d,d,e] hw
lemma L931{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c3+v.c4+v.c5+v.c6+v.c7+v.c8=0∧1≤v.c1∧1≤v.c2∧2≤v.s7+v.s6+v.s5:=by omega):w.c5+1=v.s7+v.s6+v.s5∧w.c6=1∧w.c7+1=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c3+w.c4+w.c9=0:=JZ 0 1 2 [h,d,d,u,e] hw
lemma L932{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c4+v.c5+v.c6+v.c7+v.c8=0∧1≤v.c1∧1≤v.c3∧v.s8≤1∧v.s6+v.s5≤1:=by omega):w.c4=v.s6+v.s5∧w.c5=v.s7∧w.c8=v.s8∧w.c0+w.c1+w.c2+w.c3+w.c6+w.c7+w.c9=0:=JZ 0 1 3 [h,u,l,l,d,e] hw
lemma L933{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c4+v.c5+v.c6+v.c7+v.c8=0∧1≤v.c1∧1≤v.c3∧v.s8≤1∧2≤v.s6+v.s5:=by omega):w.c3+1=v.s6+v.s5∧w.c4=1∧w.c5=v.s7∧w.c8=v.s8∧w.c0+w.c1+w.c2+w.c6+w.c7+w.c9=0:=JZ 0 1 3 [h,u,l,l,d,u,e] hw
lemma L934{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c4+v.c5+v.c6+v.c7+v.c8=0∧1≤v.c1∧1≤v.c3∧2≤v.s8∧v.s6+v.s5≤1:=by omega):w.c4=v.s6+v.s5∧w.c5=v.s7∧w.c7+1=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c3+w.c6+w.c9=0:=JZ 0 1 3 [h,d,u,l,d,e] hw
lemma L935{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c4+v.c5+v.c6+v.c7+v.c8=0∧1≤v.c1∧1≤v.c3∧2≤v.s8∧2≤v.s6+v.s5:=by omega):w.c3+1=v.s6+v.s5∧w.c4=1∧w.c5=v.s7∧w.c7+1=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c6+w.c9=0:=JZ 0 1 3 [h,d,u,l,d,u,e] hw
lemma L936{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c5+v.c6+v.c7+v.c8=0∧1≤v.c1∧1≤v.c4∧v.s8≤1∧2≤v.s5:=by omega):w.c1+1=v.s5∧w.c2=1∧w.c3=v.s6∧w.c5=v.s7∧w.c8=v.s8∧w.c0+w.c4+w.c6+w.c7+w.c9=0:=JZ 0 1 4 [h,u,l,l,u,l,d,u,e] hw
lemma L937{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c5+v.c6+v.c7+v.c8=0∧1≤v.c1∧1≤v.c4∧2≤v.s8∧2≤v.s5:=by omega):w.c1+1=v.s5∧w.c2=1∧w.c3=v.s6∧w.c5=v.s7∧w.c7+1=v.s8∧w.c8=1∧w.c0+w.c4+w.c6+w.c9=0:=JZ 0 1 4 [h,d,u,l,u,l,d,u,e] hw
lemma L938{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9=0∧1≤v.c1∧1≤v.c8∧v.s7+v.s6+v.s5≤0:=by omega):w.c6=v.s7+v.s6+v.s5+1∧w.c7+2=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c3+w.c4+w.c5+w.c9=0:=JZ 0 1 8 [h,d,d,e] hw
lemma L939{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c3+v.c4+v.c5+v.c6+v.c7+v.c8=0∧1≤v.c2∧v.s7+v.s6+v.s5≤1:=by omega):w.c7=v.s8+v.s7+v.s6+v.s5∧w.c0+w.c1+w.c2+w.c3+w.c4+w.c5+w.c6+w.c8+w.c9=0:=JZ 0 2 2 [h,l,e] hw
lemma L940{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c3+v.c4+v.c5+v.c6+v.c7+v.c8=0∧1≤v.c2∧2≤v.s7+v.s6+v.s5:=by omega):w.c5+1=v.s7+v.s6+v.s5∧w.c7=v.s8+1∧w.c0+w.c1+w.c2+w.c3+w.c4+w.c6+w.c8+w.c9=0:=JZ 0 2 2 [h,l,u,l,e] hw
lemma L941{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c4+v.c5+v.c6+v.c7+v.c8=0∧1≤v.c2∧1≤v.c3∧v.s8+v.s6+v.s5≤1:=by omega):w.c4=v.s6+v.s5∧w.c5+1=v.s7∧w.c6=v.s8+1∧w.c0+w.c1+w.c2+w.c3+w.c7+w.c8+w.c9=0:=JZ 0 2 3 [h,h,l,d,d,e] hw
lemma L942{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c4+v.c5+v.c6+v.c7+v.c8=0∧1≤v.c2∧1≤v.c3∧2≤v.s8+v.s6+v.s5:=by omega):w.c3+1=v.s8+v.s6+v.s5∧w.c4+v.s8=1∧w.c5+1=v.s7∧w.c6=v.s8+1∧w.c0+w.c1+w.c2+w.c7+w.c8+w.c9=0:=JZ 0 2 3 [h,h,l,d,d,u,e] hw
lemma L943{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c5+v.c6+v.c7+v.c8=0∧1≤v.c2∧1≤v.c4∧v.s7≤v.s8+1∧2≤v.s8+v.s5:=by omega):w.c1+1=v.s8+v.s5∧w.c2=1∧w.c3=v.s6∧w.c6=v.s7∧w.c0+w.c4+w.c5+w.c7+w.c8+w.c9=0:=JZ 0 2 4 [h,h,l,u,l,l,d,u,e] hw
lemma L944{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c5+v.c6+v.c7+v.c8=0∧1≤v.c2∧1≤v.c4∧v.s8+2≤v.s7∧v.s8+v.s5≤1:=by omega):w.c2=v.s8+v.s5∧w.c3=v.s6∧w.c5+v.s8+1=v.s7∧w.c6=v.s8+1∧w.c0+w.c1+w.c4+w.c7+w.c8+w.c9=0:=JZ 0 2 4 [h,h,l,d,u,l,d,e] hw
lemma L945{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c5+v.c6+v.c7+v.c8=0∧1≤v.c2∧1≤v.c4∧v.s8+2≤v.s7∧2≤v.s8+v.s5:=by omega):w.c1+1=v.s8+v.s5∧w.c2=1∧w.c3=v.s6∧w.c5+v.s8+1=v.s7∧w.c6=v.s8+1∧w.c0+w.c4+w.c7+w.c8+w.c9=0:=JZ 0 2 4 [h,h,l,d,u,l,d,u,e] hw
lemma L946{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c6+v.c7+v.c8=0∧1≤v.c2∧1≤v.c5∧v.s8+2≤v.s7:=by omega):w.c0=v.s8+1∧w.c1+1=v.s5∧w.c3=v.s6∧w.c5+v.s8+1=v.s7∧w.c6=v.s8+1∧w.c2+w.c4+w.c7+w.c8+w.c9=0:=JZ 0 2 5 [h,h,l,d,u,l,u,l,d,e] hw
lemma L947{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c7+v.c8=0∧1≤v.c2∧1≤v.c6∧v.s8+2≤v.s7∧v.s8+v.s5≤0:=by omega):w.c2=v.s8+v.s5+1∧w.c3+1=v.s6∧w.c5+v.s8+1=v.s7∧w.c6=v.s8+1∧w.c0+w.c1+w.c4+w.c7+w.c8+w.c9=0:=JZ 0 2 6 [h,h,l,d,u,l,d,e] hw
lemma L948{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c7+v.c8=0∧1≤v.c2∧1≤v.c6∧v.s8+2≤v.s7∧1≤v.s8+v.s5:=by omega):w.c1=v.s8+v.s5∧w.c2=1∧w.c3+1=v.s6∧w.c5+v.s8+1=v.s7∧w.c6=v.s8+1∧w.c0+w.c4+w.c7+w.c8+w.c9=0:=JZ 0 2 6 [h,h,l,d,u,l,d,u,e] hw
lemma L949{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c5+v.c6+v.c7+v.c8=0∧1≤v.c3∧1≤v.c4∧v.s8+v.s7+v.s5≤1:=by omega):w.c2=v.s8+v.s5∧w.c3+1=v.s6∧w.c4=v.s7+1∧w.c0+w.c1+w.c5+w.c6+w.c7+w.c8+w.c9=0:=JZ 0 3 4 [h,h,h,l,l,d,d,e] hw
lemma L950{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c5+v.c6+v.c7+v.c8=0∧1≤v.c3∧1≤v.c4∧2≤v.s8+v.s7+v.s5:=by omega):w.c1+1=v.s8+v.s7+v.s5∧w.c2+v.s7=1∧w.c3+1=v.s6∧w.c4=v.s7+1∧w.c0+w.c5+w.c6+w.c7+w.c8+w.c9=0:=JZ 0 3 4 [h,h,h,l,l,d,d,u,e] hw
lemma L951{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c7+v.c8=0∧1≤v.c3∧1≤v.c6∧v.s8+v.s7+v.s5≤0:=by omega):w.c2=v.s8+v.s5+1∧w.c3+2=v.s6∧w.c4=v.s7+1∧w.c0+w.c1+w.c5+w.c6+w.c7+w.c8+w.c9=0:=JZ 0 3 6 [h,h,h,l,l,d,d,e] hw
lemma L952{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c4+v.c5=0∧1≤v.c3∧1≤v.c8∧v.s6≤1:=by omega):w.c4=v.s6+v.s5∧w.c5=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c0+w.c1+w.c2+w.c3+w.c8+w.c9=0:=JZ 0 3 8 [h,l,d,u,u,e] hw
lemma L953{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2=0∧1≤v.c3∧1≤v.c8∧v.s6≤1∧1≤v.s5:=by omega):w.c1=v.s5∧w.c4=v.s6∧w.c5=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c0+w.c2+w.c3+w.c8+w.c9=0:=JZ 0 3 8 [h,l,d,u,u,u,l,l,e] hw
lemma L954{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c4+v.c5=0∧1≤v.c3∧1≤v.c8∧2≤v.s6:=by omega):w.c3+1=v.s6+v.s5∧w.c4=1∧w.c5=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c0+w.c1+w.c2+w.c8+w.c9=0:=JZ 0 3 8 [h,l,d,u,u,d,e] hw
lemma L955{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2=0∧1≤v.c3∧1≤v.c8∧2≤v.s6∧1≤v.s5:=by omega):w.c1=v.s5∧w.c3+1=v.s6∧w.c4=1∧w.c5=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c0+w.c2+w.c8+w.c9=0:=JZ 0 3 8 [h,l,d,u,u,d,u,l,e] hw
lemma L956{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c5+v.c6+v.c7+v.c8=0∧1≤v.c4∧v.s8+v.s7+v.s5≤1:=by omega):w.c3=v.s8+v.s7+v.s6+v.s5∧w.c0+w.c1+w.c2+w.c4+w.c5+w.c6+w.c7+w.c8+w.c9=0:=JZ 0 4 4 [h,h,h,l,l,l,e] hw
lemma L957{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c5+v.c6+v.c7+v.c8=0∧1≤v.c4∧2≤v.s8+v.s7+v.s5:=by omega):w.c1+1=v.s8+v.s7+v.s5∧w.c3=v.s6+1∧w.c0+w.c2+w.c4+w.c5+w.c6+w.c7+w.c8+w.c9=0:=JZ 0 4 4 [h,h,h,l,l,l,u,l,e] hw
lemma L958{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c6+v.c7+v.c8=0∧1≤v.c4∧1≤v.c5:=by omega):w.c0=v.s8+v.s7+1∧w.c1+2=v.s5∧w.c2=v.s6+1∧w.c3+w.c4+w.c5+w.c6+w.c7+w.c8+w.c9=0:=JZ 0 4 5 [h,h,h,h,l,l,l,d,d,e] hw
lemma L959{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3=0∧1≤v.c4∧1≤v.c8∧v.s5≤1:=by omega):w.c2=v.s5∧w.c3=v.s6∧w.c5=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c0+w.c1+w.c4+w.c8+w.c9=0:=JZ 0 4 8 [h,l,d,u,u,l,u,e] hw
lemma L960{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3=0∧1≤v.c4∧1≤v.c8∧2≤v.s5:=by omega):w.c1+1=v.s5∧w.c2=1∧w.c3=v.s6∧w.c5=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c0+w.c4+w.c8+w.c9=0:=JZ 0 4 8 [h,l,d,u,u,l,u,d,e] hw
lemma L961{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c7+v.c8=0∧1≤v.c5∧1≤v.c6:=by omega):w.c0=v.s8+v.s7+1∧w.c1+1=v.s5∧w.c2=1∧w.c3+1=v.s6∧w.c4+w.c5+w.c6+w.c7+w.c8+w.c9=0:=JZ 0 5 6 [h,h,h,l,l,l,d,u,u,e] hw
lemma L962{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c8=0∧1≤v.c5∧1≤v.c7∧v.s5≤1:=by omega):w.c0=v.s8+1∧w.c1+1=v.s5∧w.c3=v.s6∧w.c4=1∧w.c5+1=v.s7∧w.c2+w.c6+w.c7+w.c8+w.c9=0:=JZ 0 5 7 [h,h,l,l,d,u,u,l,u,e] hw
lemma L963{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c8=0∧1≤v.c5∧1≤v.c7∧2≤v.s5:=by omega):w.c0=v.s8+1∧w.c1+1=v.s5∧w.c3=v.s6∧w.c4=1∧w.c5+1=v.s7∧w.c2+w.c6+w.c7+w.c8+w.c9=0:=JZ 0 5 7 [h,h,l,l,d,u,u,l,u,e] hw
lemma L964{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4=0∧1≤v.c5∧1≤v.c8∧v.s5≤1:=by omega):w.c0=1∧w.c1+1=v.s5∧w.c3=v.s6∧w.c5=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c2+w.c4+w.c8+w.c9=0:=JZ 0 5 8 [h,l,d,u,u,l,u,l,u,e] hw
lemma L965{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4=0∧1≤v.c5∧1≤v.c8∧2≤v.s5:=by omega):w.c0=1∧w.c1+1=v.s5∧w.c3=v.s6∧w.c5=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c2+w.c4+w.c8+w.c9=0:=JZ 0 5 8 [h,l,d,u,u,l,u,l,u,e] hw
lemma L966{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c5+v.c7+v.c8=0∧1≤v.c6:=by omega):w.c1=v.s8+v.s7+v.s5+1∧w.c3+1=v.s6∧w.c0+w.c2+w.c4+w.c5+w.c6+w.c7+w.c8+w.c9=0:=JZ 0 6 6 [h,h,h,l,l,l,u,l,e] hw
lemma L967{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c5+v.c8=0∧1≤v.c6∧1≤v.c7:=by omega):w.c2=v.s8+v.s5+1∧w.c3+1=v.s6∧w.c4=1∧w.c5+1=v.s7∧w.c0+w.c1+w.c6+w.c7+w.c8+w.c9=0:=JZ 0 6 7 [h,h,l,l,d,u,u,e] hw
lemma L968{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c5=0∧1≤v.c6∧1≤v.c8:=by omega):w.c2=v.s5+1∧w.c3+1=v.s6∧w.c5=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c0+w.c1+w.c4+w.c8+w.c9=0:=JZ 0 6 8 [h,l,d,u,u,l,u,e] hw
lemma L969{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c5+v.c6=0∧1≤v.c7∧1≤v.c8:=by omega):w.c4=v.s6+v.s5+1∧w.c5+1=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c0+w.c1+w.c2+w.c3+w.c8+w.c9=0:=JZ 0 7 8 [h,l,d,u,u,e] hw
lemma L970{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c5+v.c6+v.c7=0∧1≤v.c8:=by omega):w.c5=v.s7+v.s6+v.s5+1∧w.c7+1=v.s8∧w.c0+w.c1+w.c2+w.c3+w.c4+w.c6+w.c8+w.c9=0:=JZ 0 8 8 [h,l,u,l,e] hw
lemma L971{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c1=0∧v.c9=1∧1≤v.c2∧v.s7≤1∧v.s6+v.s5≤0:=by omega):w.c6=v.s7+v.s6+v.s5∧w.c7=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c3+w.c4+w.c5+w.c9=0:=JZ 0 2 9 [l,u,u,e] hw
lemma L972{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c1=0∧v.c9=1∧1≤v.c2∧2≤v.s7∧v.s6+v.s5≤0:=by omega):w.c5+1=v.s7+v.s6+v.s5∧w.c6=1∧w.c7=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c3+w.c4+w.c9=0:=JZ 0 2 9 [l,u,u,d,e] hw
lemma L973{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c1+v.c2+v.c4+v.c5=0∧v.c9=1∧1≤v.c3∧v.s6≤1:=by omega):w.c4=v.s6+v.s5∧w.c5=v.s7∧w.c7=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c3+w.c6+w.c9=0:=JZ 0 3 9 [l,u,u,l,u,e] hw
lemma L974{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c1+v.c2=0∧v.c9=1∧1≤v.c3∧v.s6≤1∧1≤v.s5:=by omega):w.c1=v.s5∧w.c4=v.s6∧w.c5=v.s7∧w.c7=v.s8∧w.c8=1∧w.c0+w.c2+w.c3+w.c6+w.c9=0:=JZ 0 3 9 [l,u,u,l,u,u,l,l,e] hw
lemma L975{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c1+v.c2+v.c4+v.c5=0∧v.c9=1∧1≤v.c3∧2≤v.s6:=by omega):w.c3+1=v.s6+v.s5∧w.c4=1∧w.c5=v.s7∧w.c7=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c6+w.c9=0:=JZ 0 3 9 [l,u,u,l,u,d,e] hw
lemma L976{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c1+v.c2+v.c3=0∧v.c9=1∧1≤v.c4∧v.s5≤1:=by omega):w.c2=v.s5∧w.c3=v.s6∧w.c5=v.s7∧w.c7=v.s8∧w.c8=1∧w.c0+w.c1+w.c4+w.c6+w.c9=0:=JZ 0 4 9 [l,u,u,l,u,l,u,e] hw
lemma L977{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c1+v.c2+v.c3=0∧v.c9=1∧1≤v.c4∧2≤v.s5:=by omega):w.c1+1=v.s5∧w.c2=1∧w.c3=v.s6∧w.c5=v.s7∧w.c7=v.s8∧w.c8=1∧w.c0+w.c4+w.c6+w.c9=0:=JZ 0 4 9 [l,u,u,l,u,l,u,d,e] hw
lemma L978{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c1+v.c2+v.c3+v.c4=0∧v.c9=1∧1≤v.c5∧v.s5≤1:=by omega):w.c0=1∧w.c1+1=v.s5∧w.c3=v.s6∧w.c5=v.s7∧w.c7=v.s8∧w.c8=1∧w.c2+w.c4+w.c6+w.c9=0:=JZ 0 5 9 [l,u,u,l,u,l,u,l,u,e] hw
lemma L979{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c1+v.c2+v.c3+v.c4=0∧v.c9=1∧1≤v.c5∧2≤v.s5:=by omega):w.c0=1∧w.c1+1=v.s5∧w.c3=v.s6∧w.c5=v.s7∧w.c7=v.s8∧w.c8=1∧w.c2+w.c4+w.c6+w.c9=0:=JZ 0 5 9 [l,u,u,l,u,l,u,l,u,e] hw
lemma L980{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c1+v.c2+v.c3+v.c4+v.c5=0∧v.c9=1∧1≤v.c6:=by omega):w.c2=v.s5+1∧w.c3+1=v.s6∧w.c5=v.s7∧w.c7=v.s8∧w.c8=1∧w.c0+w.c1+w.c4+w.c6+w.c9=0:=JZ 0 6 9 [l,u,u,l,u,l,u,e] hw
lemma L981{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c1+v.c2+v.c3+v.c4+v.c5+v.c6=0∧v.c9=1∧1≤v.c7:=by omega):w.c4=v.s6+v.s5+1∧w.c5+1=v.s7∧w.c7=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c3+w.c6+w.c9=0:=JZ 0 7 9 [l,u,u,l,u,e] hw
lemma L982{v w:CVec}(hw:NStep 0 v w)(_g:v.c0+v.c1+v.c2+v.c3+v.c4+v.c5+v.c6+v.c7=0∧v.c9=1∧1≤v.c8:=by omega):w.c6=v.s7+v.s6+v.s5+1∧w.c7+1=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c3+w.c4+w.c5+w.c9=0:=JZ 0 8 9 [l,u,u,e] hw
set_option maxHeartbeats 1000000 in
lemma x0{a b c g k} (_c:CycA0 a b c g k) (_s:BS12_0 a) (hne:b≠a) (_0:R1 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=upA0 _c
 by_cases _h:b.s8+b.s6≤b.s7+2
 · have:=L30 h2
   by_cases _h:c.s8≤1
   · have:=L32 h3;have:=L34 h4;have:=L35 h5;omega
   · have:=L33 h3;have:=L34 h4;have:=L36 h5;omega
 · have:=L31 h2
   by_cases _h:c.s8≤1
   · have:=L37 h3;have:=L39 h4;have:=L31 h5;omega
   · have:=L38 h3;have:=L39 h4;have:=L31 h5;omega
set_option maxHeartbeats 1000000 in
lemma x1{a b c g k} (_c:CycA0 a b c g k) (_s:BS12_0 a) (hne:b≠a) (_0:R3 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=upA0 _c
 by_cases _h:b.s5≤b.s6+1
 · have:=L45 h2
   have:=L47 h3
   by_cases _h:g.s8≤1
   · have:=L26 h4;have:=L28 h5;omega
   · have:=L27 h4;have:=L28 h5;omega
 · have:=L46 h2
   by_cases _h:c.s8≤1
   · have:=L48 h3;have:=L50 h4;have:=L51 h5;omega
   · have:=L49 h3;have:=L50 h4;have:=L51 h5;omega
set_option maxHeartbeats 1000000 in
lemma x2{a b c g k} (_c:CycA0 a b c g k) (_s:BS12_0 a) (hne:b≠a) (_0:R4 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=upA0 _c
 by_cases _h:b.s8+b.s6≤2
 · have:=L52 h2
   by_cases _h:c.s8≤1
   · have:=L32 h3;have:=L53 h4;have:=L54 h5;omega
   · have:=L33 h3;have:=L53 h4;have:=L55 h5;omega
 · have:=L43 h2
   by_cases _h:c.s8≤1
   · have:=L37 h3;have:=L41 h4;have:=L43 h5;omega
   · have:=L38 h3;have:=L41 h4;have:=L43 h5;omega
set_option maxHeartbeats 1000000 in
lemma x3{a b c g k} (_c:CycA0 a b c g k) (_s:BS12_1 a) (hne:b≠a) (_0:R62 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=upA0 _c
 by_cases _h:b.s6≤1
 · by_cases _h:b.s8+b.s5≤0
   · have:=L64 h2
     have:=L24 h3
     by_cases _h:g.s8≤1
     · have:=L26 h4;have:=L28 h5;omega
     · have:=L27 h4;have:=L28 h5;omega
   · have:=L65 h2
     have:=L71 h3
     have:=L41 h4
     by_cases _h:k.s5≤0
     · have:=L42 h5;omega
     · have:=L43 h5;omega
 · by_cases _h:b.s8+b.s5≤0
   · have:=L66 h2
     by_cases _h:c.s8+c.s6≤c.s7+2
     · have:=L30 h3;have:=L33 h4;have:=L34 h5;omega
     · have:=L31 h3;have:=L38 h4;have:=L39 h5;omega
   · have:=L67 h2
     have:=L40 h3
     have:=L41 h4
     by_cases _h:k.s5≤0
     · have:=L42 h5;omega
     · have:=L43 h5;omega
set_option maxHeartbeats 1000000 in
lemma x4{a b c g k} (_c:CycA0 a b c g k) (_s:BS12_1 a) (hne:b≠a) (_0:R63 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=upA0 _c
 by_cases _h:b.s6+b.s5≤0
 · have:=L61 h2
   by_cases _h:c.s5≤1
   · have:=L68 h3;omega
   · have:=L69 h3;omega
 · by_cases _h:b.s5≤0
   · have:=L62 h2
     by_cases _h:c.s6≤1
     · have:=L65 h3;have:=L71 h4;have:=L41 h5;omega
     · have:=L67 h3;have:=L40 h4;have:=L41 h5;omega
   · have:=L63 h2;have:=L63 h3;have:=L63 h4;have:=L63 h5;exact hne (by apply CVec.ext <;> omega)
set_option maxHeartbeats 1000000 in
lemma x5{a b c g k} (_c:CycA0 a b c g k) (_s:BS12_1 a) (hne:b≠a) (_0:R66 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=upA0 _c
 by_cases _h:b.s8+b.s6≤b.s7+2
 · have:=L30 h2
   by_cases _h:c.s8≤1
   · have:=L32 h3;have:=L34 h4;have:=L35 h5;omega
   · have:=L33 h3;have:=L34 h4;have:=L36 h5;omega
 · have:=L31 h2
   by_cases _h:c.s8≤1
   · have:=L37 h3;have:=L39 h4;have:=L31 h5;omega
   · have:=L38 h3;have:=L39 h4;have:=L31 h5;omega
set_option maxHeartbeats 1000000 in
lemma x6{a b c g k} (_c:CycA0 a b c g k) (_s:BS12_2 a) (hne:b≠a) (_0:R78 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=upA0 _c
 by_cases _h:b.s8≤1
 · have:=L37 h2
   by_cases _h:c.s6+c.s5≤0
   · have:=L53 h3;have:=L54 h4;omega
   · have:=L41 h3;have:=L43 h4;have:=L37 h5;omega
 · have:=L38 h2
   by_cases _h:c.s6+c.s5≤0
   · have:=L53 h3;have:=L55 h4;omega
   · have:=L41 h3;have:=L43 h4;have:=L38 h5;omega
set_option maxHeartbeats 1000000 in
lemma x8{a b c g k} (_c:CycA0 a b c g k) (_s:BS12_4 a) (hne:b≠a) (_0:R56 a b) (_1:R56 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=upA0 _c
 by_cases _h:c.s5≤0
 · have:=L41 h3
   by_cases _h:g.s5≤0
   · have:=L42 h4;have:=L44 h5;omega
   · have:=L43 h4
     by_cases _h:k.s8≤1
     · have:=L37 h5;omega
     · have:=L38 h5;omega
 · have:=L56 h3
   by_cases _h:g.s5≤0
   · have:=L41 h4
     by_cases _h:k.s5≤0
     · have:=L42 h5;omega
     · have:=L43 h5;omega
   · have:=L56 h4
     by_cases _h:k.s5≤0
     · have:=L41 h5;omega
     · have:=L56 h5;omega
lemma x7{a b c g k} (_c:CycA0 a b c g k) (_s:BS12_4 a) (hne:b≠a) (_0:R56 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=upA0 _c
 have _1:=L56 h2;exact x8 _c _s hne _0 _1
set_option maxHeartbeats 1000000 in
lemma x10{a b c g k} (_c:CycA0 a b c g k) (_s:BS12_6 a) (hne:b≠a) (_0:R56 a b) (_1:R56 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=upA0 _c
 by_cases _h:c.s5≤0
 · have:=L41 h3
   by_cases _h:g.s5≤0
   · have:=L42 h4;have:=L44 h5;omega
   · have:=L43 h4
     by_cases _h:k.s8≤1
     · have:=L37 h5;omega
     · have:=L38 h5;omega
 · have:=L56 h3
   by_cases _h:g.s5≤0
   · have:=L41 h4
     by_cases _h:k.s5≤0
     · have:=L42 h5;omega
     · have:=L43 h5;omega
   · have:=L56 h4
     by_cases _h:k.s5≤0
     · have:=L41 h5;omega
     · have:=L56 h5;omega
set_option maxHeartbeats 1000000 in
lemma x9{a b c g k} (_c:CycA0 a b c g k) (_s:BS12_6 a) (hne:b≠a) (_0:R56 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=upA0 _c
 by_cases _h:b.s5≤0
 · have:=L41 h2
   by_cases _h:c.s5≤0
   · have:=L42 h3
     have:=L44 h4
     by_cases _h:k.s8≤1
     · have:=L76 h5;omega
     · have:=L77 h5;omega
   · have:=L43 h3
     by_cases _h:g.s8≤1
     · have:=L37 h4;have:=L41 h5;omega
     · have:=L38 h4;have:=L41 h5;omega
 · have _1:=L56 h2;exact x10 _c _s hne _0 _1
set_option maxHeartbeats 1000000 in
lemma x11{a b c g k} (_c:CycA0 a b c g k) (_s:BS12_6 a) (hne:b≠a) (_0:R46 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=upA0 _c
 by_cases _h:b.s8≤1
 · by_cases _h:b.s5≤0
   · have:=L26 h2;have:=L28 h3;have:=L29 h4;have:=L105 h5;omega
   · have:=L48 h2
     have:=L50 h3
     have:=L51 h4
     by_cases _h:k.s7+k.s5≤0
     · have:=L84 h5;omega
     · have:=L83 h5;omega
 · by_cases _h:b.s5≤0
   · have:=L27 h2;have:=L28 h3;have:=L29 h4;have:=L71 h5;omega
   · have:=L49 h2
     have:=L50 h3
     have:=L51 h4
     by_cases _h:k.s7+k.s5≤0
     · have:=L93 h5;omega
     · have:=L40 h5;omega
set_option maxHeartbeats 1000000 in
lemma x12{a b c g k} (_c:CycA0 a b c g k) (_s:BS12_7 a) (hne:b≠a) (_0:R41 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=upA0 _c
 by_cases _h:b.s5≤0
 · have:=L42 h2
   have:=L44 h3
   by_cases _h:g.s8≤1
   · have:=L76 h4;have:=L81 h5;omega
   · have:=L77 h4;have:=L81 h5;omega
 · have:=L43 h2
   by_cases _h:c.s8≤1
   · have:=L37 h3;have:=L41 h4;have:=L43 h5;omega
   · have:=L38 h3;have:=L41 h4;have:=L43 h5;omega
set_option maxHeartbeats 1000000 in
lemma x14{a b c g k} (_c:CycA0 a b c g k) (_s:BS12_7 a) (hne:b≠a) (_0:R56 a b) (_1:R56 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=upA0 _c
 by_cases _h:c.s5≤0
 · have:=L41 h3
   by_cases _h:g.s5≤0
   · have:=L42 h4;have:=L44 h5;omega
   · have:=L43 h4
     by_cases _h:k.s8≤1
     · have:=L37 h5;omega
     · have:=L38 h5;omega
 · have:=L56 h3
   by_cases _h:g.s5≤0
   · have:=L41 h4
     by_cases _h:k.s5≤0
     · have:=L42 h5;omega
     · have:=L43 h5;omega
   · have:=L56 h4
     by_cases _h:k.s5≤0
     · have:=L41 h5;omega
     · have:=L56 h5;omega
set_option maxHeartbeats 1000000 in
lemma x13{a b c g k} (_c:CycA0 a b c g k) (_s:BS12_7 a) (hne:b≠a) (_0:R56 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=upA0 _c
 by_cases _h:b.s5≤0
 · have:=L41 h2
   by_cases _h:c.s5≤0
   · have:=L42 h3
     have:=L44 h4
     by_cases _h:k.s8≤1
     · have:=L76 h5;omega
     · have:=L77 h5;omega
   · have:=L43 h3
     by_cases _h:g.s8≤1
     · have:=L37 h4;have:=L41 h5;omega
     · have:=L38 h4;have:=L41 h5;omega
 · have _1:=L56 h2;exact x14 _c _s hne _0 _1
lemma s0_0_1_1{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 1 a∧Px 1 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 have:=L12 h1;unfold BAny12;right;left;omega
lemma s0_0_1_2{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 1 a∧Px 2 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.s7+a.s6+a.s5≤1
 · have:=L930 h1;unfold BAny12;right;right;right;right;right;right;right;left;omega
 · have:=L931 h1;unfold BAny12;right;right;right;right;right;right;right;left;omega
lemma s0_0_1_3{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 1 a∧Px 3 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.s8≤1
 · by_cases _h:a.s6+a.s5≤1
   · have:=L932 h1;unfold BAny12;right;right;right;right;right;right;left;omega
   · have:=L933 h1;unfold BAny12;right;right;right;right;right;right;left;omega
 · by_cases _h:a.s6+a.s5≤1
   · have:=L934 h1;unfold BAny12;right;right;right;right;right;right;left;omega
   · have:=L935 h1;unfold BAny12;right;right;right;right;right;right;left;omega
lemma s0_0_1_4{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 1 a∧Px 4 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.s8≤1
 · by_cases _h:a.s5≤1
   · have:=L76 h1;unfold BAny12;right;right;right;right;left;omega
   · have:=L936 h1;unfold BAny12;right;right;right;right;left;omega
 · by_cases _h:a.s5≤1
   · have:=L77 h1;unfold BAny12;right;right;right;right;left;omega
   · have:=L937 h1;unfold BAny12;right;right;right;right;left;omega
lemma s0_0_1_5{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 1 a∧Px 5 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.s8≤1
 · have:=L74 h1;unfold BAny12;right;right;right;right;right;right;right;right;left;omega
 · have:=L75 h1;unfold BAny12;right;right;right;right;right;right;right;right;left;omega
lemma s0_0_1_6{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 1 a∧Px 6 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.s8≤1
 · by_cases _h:a.s5≤0
   · have:=L86 h1;unfold BAny12;right;right;right;right;left;omega
   · have:=L87 h1;unfold BAny12;right;right;right;right;left;omega
 · by_cases _h:a.s5≤0
   · have:=L88 h1;unfold BAny12;right;right;right;right;left;omega
   · have:=L89 h1;unfold BAny12;right;right;right;right;left;omega
lemma s0_0_1_7{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 1 a∧Px 7 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.s8≤1
 · by_cases _h:a.s6+a.s5≤0
   · have:=L0 h1;unfold BAny12;right;right;right;right;right;right;left;omega
   · by_cases _h:a.s5≤0
     · have:=L1 h1;unfold BAny12;right;right;right;right;right;right;left;omega
     · have:=L2 h1;unfold BAny12;right;right;right;right;right;right;left;omega
 · by_cases _h:a.s6+a.s5≤0
   · have:=L3 h1;unfold BAny12;right;right;right;right;right;right;left;omega
   · by_cases _h:a.s5≤0
     · have:=L4 h1;unfold BAny12;right;right;right;right;right;right;left;omega
     · have:=L5 h1;unfold BAny12;right;right;right;right;right;right;left;omega
lemma s0_0_1_8{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 1 a∧Px 8 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.s7+a.s6+a.s5≤0
 · have:=L938 h1;unfold BAny12;right;right;right;right;right;right;right;left;omega
 · by_cases _h:a.s6+a.s5≤0
   · have:=L53 h1;unfold BAny12;right;right;right;right;right;right;right;left;omega
   · by_cases _h:a.s5≤0
     · have:=L41 h1;unfold BAny12;right;right;right;right;right;right;right;left;omega
     · have:=L56 h1;unfold BAny12;right;right;right;right;right;right;right;left;omega
lemma s0_0_2_2{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 2 a∧Px 2 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.s7+a.s6+a.s5≤1
 · have:=L939 h1;unfold BAny12;left;omega
 · have:=L940 h1;unfold BAny12;left;omega
lemma s0_0_2_3{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 2 a∧Px 3 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.s8+a.s6+a.s5≤1
 · have:=L941 h1;unfold BAny12;right;right;right;right;right;left;omega
 · have:=L942 h1;unfold BAny12;right;right;right;right;right;left;omega
lemma s0_0_2_4{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 2 a∧Px 4 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.s7≤a.s8+1
 · by_cases _h:a.s8+a.s5≤1
   · have:=L80 h1;unfold BAny12;right;right;right;left;omega
   · have:=L943 h1;unfold BAny12;right;right;right;left;omega
 · by_cases _h:a.s8+a.s5≤1
   · have:=L944 h1;unfold BAny12;right;right;right;left;omega
   · have:=L945 h1;unfold BAny12;right;right;right;left;omega
lemma s0_0_2_5{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 2 a∧Px 5 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.s7≤a.s8+1
 · have:=L79 h1;unfold BAny12;right;right;right;right;right;right;right;right;right;left;omega
 · have:=L946 h1;unfold BAny12;right;right;right;right;right;right;right;right;right;left;omega
lemma s0_0_2_6{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 2 a∧Px 6 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.s7≤a.s8+1
 · by_cases _h:a.s8+a.s5≤0
   · have:=L85 h1;unfold BAny12;right;right;right;left;omega
   · have:=L91 h1;unfold BAny12;right;right;right;left;omega
 · by_cases _h:a.s8+a.s5≤0
   · have:=L947 h1;unfold BAny12;right;right;right;left;omega
   · have:=L948 h1;unfold BAny12;right;right;right;left;omega
lemma s0_0_2_7{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 2 a∧Px 7 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.s8+a.s6+a.s5≤0
 · have:=L466 h1;unfold BAny12;right;right;right;right;right;left;omega
 · by_cases _h:a.s8+a.s5≤0
   · have:=L90 h1;unfold BAny12;right;right;right;right;right;left;omega
   · have:=L78 h1;unfold BAny12;right;right;right;right;right;left;omega
lemma s0_0_2_8{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 2 a∧Px 8 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.s6+a.s5≤0
 · have:=L94 h1;unfold BAny12;left;omega
 · by_cases _h:a.s5≤0
   · have:=L95 h1;unfold BAny12;left;omega
   · have:=L81 h1;unfold BAny12;left;omega
lemma s0_0_3_3{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 3 a∧Px 3 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.s8+a.s6+a.s5≤1
 · have:=L17 h1;unfold BAny12;left;omega
 · have:=L18 h1;unfold BAny12;left;omega
lemma s0_0_3_4{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 3 a∧Px 4 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.s8+a.s7+a.s5≤1
 · have:=L949 h1;unfold BAny12;right;right;left;omega
 · have:=L950 h1;unfold BAny12;right;right;left;omega
lemma s0_0_3_5{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 3 a∧Px 5 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.s6≤a.s7+1
 · have:=L15 h1;unfold BAny12;right;right;right;right;right;right;right;right;right;right;left;omega
 · have:=L16 h1;unfold BAny12;right;right;right;right;right;right;right;right;right;right;left;omega
lemma s0_0_3_6{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 3 a∧Px 6 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.s8+a.s7+a.s5≤0
 · have:=L951 h1;unfold BAny12;right;right;left;omega
 · have:=L44 h1;unfold BAny12;right;right;left;omega
lemma s0_0_3_7{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 3 a∧Px 7 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.s8+a.s5≤0
 · have:=L13 h1;unfold BAny12;left;omega
 · have:=L14 h1;unfold BAny12;left;omega
lemma s0_0_3_8{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 3 a∧Px 8 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.s6≤1
 · by_cases _h:a.s5≤0
   · have:=L952 h1;unfold BAny12;right;right;right;right;right;left;omega
   · have:=L953 h1;unfold BAny12;right;right;right;right;right;left;omega
 · by_cases _h:a.s5≤0
   · have:=L954 h1;unfold BAny12;right;right;right;right;right;left;omega
   · have:=L955 h1;unfold BAny12;right;right;right;right;right;left;omega
lemma s0_0_4_4{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 4 a∧Px 4 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.s8+a.s7+a.s5≤1
 · have:=L956 h1;unfold BAny12;left;omega
 · have:=L957 h1;unfold BAny12;left;omega
lemma s0_0_4_5{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 4 a∧Px 5 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 have:=L958 h1;unfold BAny12;right;right;right;right;right;right;right;right;right;right;right;omega
lemma s0_0_4_6{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 4 a∧Px 6 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 have:=L104 h1;unfold BAny12;left;omega
lemma s0_0_4_7{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 4 a∧Px 7 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.s5≤1
 · have:=L102 h1;unfold BAny12;right;right;left;omega
 · have:=L103 h1;unfold BAny12;right;right;left;omega
lemma s0_0_4_8{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 4 a∧Px 8 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.s5≤1
 · have:=L959 h1;unfold BAny12;right;right;right;left;omega
 · have:=L960 h1;unfold BAny12;right;right;right;left;omega
lemma s0_0_5_5{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 5 a∧Px 5 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 have:=L21 h1;unfold BAny12;left;omega
lemma s0_0_5_6{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 5 a∧Px 6 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 have:=L961 h1;unfold BAny12;right;right;right;right;right;right;right;right;right;right;right;omega
lemma s0_0_5_7{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 5 a∧Px 7 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.s5≤1
 · have:=L962 h1;unfold BAny12;right;right;right;right;right;right;right;right;right;right;left;omega
 · have:=L963 h1;unfold BAny12;right;right;right;right;right;right;right;right;right;right;left;omega
lemma s0_0_5_8{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 5 a∧Px 8 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.s5≤1
 · have:=L964 h1;unfold BAny12;right;right;right;right;right;right;right;right;right;left;omega
 · have:=L965 h1;unfold BAny12;right;right;right;right;right;right;right;right;right;left;omega
lemma s0_0_6_6{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 6 a∧Px 6 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 have:=L966 h1;unfold BAny12;left;omega
lemma s0_0_6_7{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 6 a∧Px 7 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 have:=L967 h1;unfold BAny12;right;right;left;omega
lemma s0_0_6_8{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 6 a∧Px 8 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 have:=L968 h1;unfold BAny12;right;right;right;left;omega
lemma s0_0_7_7{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 7 a∧Px 7 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 have:=L22 h1;unfold BAny12;left;omega
lemma s0_0_7_8{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 7 a∧Px 8 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 have:=L969 h1;unfold BAny12;right;right;right;right;right;left;omega
lemma s0_0_8_8{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=0∧Pm 8 a∧Px 8 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 have:=L970 h1;unfold BAny12;left;omega
lemma s0_1_1_9{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=1∧Pm 1 a∧Px 9 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.s7+a.s6+a.s5≤0
 · have:=L60 h1;unfold BAny12;right;left;omega
 · by_cases _h:a.s6+a.s5≤0
   · have:=L61 h1;unfold BAny12;right;left;omega
   · by_cases _h:a.s5≤0
     · have:=L62 h1;unfold BAny12;right;left;omega
     · have:=L63 h1;unfold BAny12;right;left;omega
lemma s0_1_2_9{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=1∧Pm 2 a∧Px 9 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.s7≤1
 · by_cases _h:a.s6+a.s5≤0
   · have:=L971 h1;unfold BAny12;right;right;right;right;right;right;right;left;omega
   · by_cases _h:a.s5≤0
     · have:=L217 h1;unfold BAny12;right;right;right;right;right;right;right;left;omega
     · have:=L218 h1;unfold BAny12;right;right;right;right;right;right;right;left;omega
 · by_cases _h:a.s6+a.s5≤0
   · have:=L972 h1;unfold BAny12;right;right;right;right;right;right;right;left;omega
   · by_cases _h:a.s5≤0
     · have:=L219 h1;unfold BAny12;right;right;right;right;right;right;right;left;omega
     · have:=L220 h1;unfold BAny12;right;right;right;right;right;right;right;left;omega
lemma s0_1_3_9{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=1∧Pm 3 a∧Px 9 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.s6≤1
 · by_cases _h:a.s5≤0
   · have:=L973 h1;unfold BAny12;right;right;right;right;right;right;left;omega
   · have:=L974 h1;unfold BAny12;right;right;right;right;right;right;left;omega
 · by_cases _h:a.s5≤0
   · have:=L975 h1;unfold BAny12;right;right;right;right;right;right;left;omega
   · have:=L281 h1;unfold BAny12;right;right;right;right;right;right;left;omega
lemma s0_1_4_9{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=1∧Pm 4 a∧Px 9 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.s5≤1
 · have:=L976 h1;unfold BAny12;right;right;right;right;left;omega
 · have:=L977 h1;unfold BAny12;right;right;right;right;left;omega
lemma s0_1_5_9{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=1∧Pm 5 a∧Px 9 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.s5≤1
 · have:=L978 h1;unfold BAny12;right;right;right;right;right;right;right;right;left;omega
 · have:=L979 h1;unfold BAny12;right;right;right;right;right;right;right;right;left;omega
lemma s0_1_6_9{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=1∧Pm 6 a∧Px 9 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 have:=L980 h1;unfold BAny12;right;right;right;right;left;omega
lemma s0_1_7_9{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=1∧Pm 7 a∧Px 9 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 have:=L981 h1;unfold BAny12;right;right;right;right;right;right;left;omega
lemma s0_1_8_9{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=1∧Pm 8 a∧Px 9 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 have:=L982 h1;unfold BAny12;right;right;right;right;right;right;right;left;omega
lemma s0_1_9_9{a b}(h1:NStep 0 a b)(_p:a.c0=0∧a.c9=1∧Pm 9 a∧Px 9 a)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 have:=L70 h1;unfold BAny12;left;omega
set_option maxHeartbeats 1000000 in
lemma no_a1_s0{a b c g k}(_c:CycA0 a b c g k)(_s:BS12_0 a)(hne:b≠a):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=upA0 _c
 by_cases _h:1≤a.c1
 · by_cases _h:1≤a.c7
   · by_cases _h:a.s8≤1
     · by_cases _h:a.s6+a.s5≤0
       · have:=L0 h1
         by_cases _h:b.s5≤b.s6+1
         · have:=L23 h2;have:=L25 h3;have:=L25 h4;have:=L25 h5;omega
         · have:=L24 h2
           by_cases _h:c.s8≤1
           · have:=L26 h3;have:=L28 h4;have:=L29 h5;omega
           · have:=L27 h3;have:=L28 h4;have:=L29 h5;omega
       · by_cases _h:a.s5≤0
         · have _0:=L1 h1;exact x0 _c _s hne _0
         · have:=L2 h1
           have:=L40 h2
           have:=L41 h3
           by_cases _h:g.s5≤0
           · have:=L42 h4;have:=L44 h5;omega
           · have:=L43 h4
             by_cases _h:k.s8≤1
             · have:=L37 h5;omega
             · have:=L38 h5;omega
     · by_cases _h:a.s6+a.s5≤0
       · have _0:=L3 h1;exact x1 _c _s hne _0
       · by_cases _h:a.s5≤0
         · have _0:=L4 h1;exact x2 _c _s hne _0
         · have:=L5 h1
           have:=L56 h2
           have:=L56 h3
           by_cases _h:g.s5≤0
           · have:=L41 h4
             by_cases _h:k.s5≤0
             · have:=L42 h5;omega
             · have:=L43 h5;omega
           · have:=L56 h4
             by_cases _h:k.s5≤0
             · have:=L41 h5;omega
             · have:=L56 h5;omega
   · by_cases _h:1≤a.c5
     · by_cases _h:a.s8≤1
       · have:=L6 h1;omega
       · have:=L7 h1;omega
     · by_cases _h:1≤a.c3
       · by_cases _h:a.s8≤1
         · by_cases _h:a.s6+a.s5≤1
           · have:=L8 h1;have:=L23 h2;have:=L25 h3;have:=L25 h4;have:=L25 h5;omega
           · have:=L9 h1
             by_cases _h:b.s8+b.s6≤b.s7+2
             · have:=L30 h2;have:=L32 h3;have:=L34 h4;have:=L35 h5;omega
             · have:=L31 h2;have:=L37 h3;have:=L39 h4;have:=L31 h5;omega
         · by_cases _h:a.s6+a.s5≤1
           · have:=L10 h1
             have:=L45 h2
             have:=L47 h3
             by_cases _h:g.s8≤1
             · have:=L26 h4;have:=L28 h5;omega
             · have:=L27 h4;have:=L28 h5;omega
           · have:=L11 h1
             by_cases _h:b.s8+b.s6≤2
             · have:=L52 h2;have:=L32 h3;have:=L53 h4;have:=L54 h5;omega
             · have:=L43 h2;have:=L37 h3;have:=L41 h4;have:=L43 h5;omega
       · have:=L12 h1
         have:=L57 h2
         by_cases _h:c.s5≤c.s6+1
         · have:=L23 h3;have:=L25 h4;have:=L25 h5;omega
         · have:=L24 h3
           by_cases _h:g.s8≤1
           · have:=L26 h4;have:=L28 h5;omega
           · have:=L27 h4;have:=L28 h5;omega
 · by_cases _h:1≤a.c3
   · by_cases _h:1≤a.c7
     · by_cases _h:a.s8+a.s5≤0
       · have:=L13 h1
         by_cases _h:b.s6≤b.s7+1
         · have:=L15 h2;omega
         · have:=L16 h2;omega
       · have:=L14 h1
         by_cases _h:b.s8≤1
         · have:=L6 h2;omega
         · have:=L7 h2;omega
     · by_cases _h:1≤a.c5
       · by_cases _h:a.s6≤a.s7+1
         · have:=L15 h1;omega
         · have:=L16 h1;omega
       · by_cases _h:a.s8+a.s6+a.s5≤1
         · have:=L17 h1;have:=L21 h2;omega
         · have:=L18 h1
           by_cases _h:b.s6≤b.s7+1
           · have:=L58 h2;omega
           · have:=L59 h2;omega
   · by_cases _h:1≤a.c5
     · by_cases _h:1≤a.c7
       · by_cases _h:a.s5≤1
         · have:=L19 h1;omega
         · have:=L20 h1;omega
       · have:=L21 h1
         have:=L12 h2
         have:=L57 h3
         by_cases _h:g.s5≤g.s6+1
         · have:=L23 h4;have:=L25 h5;omega
         · have:=L24 h4
           by_cases _h:k.s8≤1
           · have:=L26 h5;omega
           · have:=L27 h5;omega
     · by_cases _h:1≤a.c7
       · have:=L22 h1
         by_cases _h:1≤b.c5
         · have:=L15 h2;omega
         · have:=L17 h2;have:=L21 h3;omega
       · omega
set_option maxHeartbeats 1000000 in
lemma no_a1_s1{a b c g k}(_c:CycA0 a b c g k)(_s:BS12_1 a)(hne:b≠a):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=upA0 _c
 by_cases _h:1≤a.c1
 · by_cases _h:a.s7+a.s6+a.s5≤0
   · have:=L60 h1
     have:=L57 h2
     by_cases _h:c.s5≤c.s6+1
     · have:=L23 h3;have:=L25 h4;have:=L25 h5;omega
     · have:=L24 h3
       by_cases _h:g.s8≤1
       · have:=L26 h4;have:=L28 h5;omega
       · have:=L27 h4;have:=L28 h5;omega
   · by_cases _h:a.s6+a.s5≤0
     · have:=L61 h1
       by_cases _h:b.s5≤1
       · have:=L68 h2;omega
       · have:=L69 h2;omega
     · by_cases _h:a.s5≤0
       · have _0:=L62 h1;exact x3 _c _s hne _0
       · have _0:=L63 h1;exact x4 _c _s hne _0
 · by_cases _h:1≤a.c3
   · by_cases _h:a.s6≤1
     · by_cases _h:a.s8+a.s5≤0
       · have:=L64 h1
         by_cases _h:b.s5≤b.s6+1
         · have:=L23 h2;have:=L25 h3;have:=L25 h4;have:=L25 h5;omega
         · have:=L24 h2
           by_cases _h:c.s8≤1
           · have:=L26 h3;have:=L28 h4;have:=L29 h5;omega
           · have:=L27 h3;have:=L28 h4;have:=L29 h5;omega
       · have:=L65 h1
         have:=L71 h2
         have:=L41 h3
         by_cases _h:g.s5≤0
         · have:=L42 h4;have:=L72 h5;omega
         · have:=L43 h4
           by_cases _h:k.s8≤1
           · have:=L37 h5;omega
           · have:=L38 h5;omega
     · by_cases _h:a.s8+a.s5≤0
       · have _0:=L66 h1;exact x5 _c _s hne _0
       · have:=L67 h1
         have:=L40 h2
         have:=L41 h3
         by_cases _h:g.s5≤0
         · have:=L42 h4;have:=L44 h5;omega
         · have:=L43 h4
           by_cases _h:k.s8≤1
           · have:=L37 h5;omega
           · have:=L38 h5;omega
   · by_cases _h:1≤a.c5
     · by_cases _h:a.s5≤1
       · have:=L68 h1;omega
       · have:=L69 h1;omega
     · by_cases _h:1≤a.c7
       · have:=L57 h1
         by_cases _h:b.s5≤b.s6+1
         · have:=L23 h2;have:=L25 h3;have:=L25 h4;have:=L25 h5;omega
         · have:=L24 h2
           by_cases _h:c.s8≤1
           · have:=L26 h3;have:=L28 h4;have:=L29 h5;omega
           · have:=L27 h3;have:=L28 h4;have:=L29 h5;omega
       · have:=L70 h1;have:=L73 h2;have:=L17 h3;have:=L21 h4;omega
set_option maxHeartbeats 1000000 in
lemma no_a1_s2{a b c g k}(_c:CycA0 a b c g k)(_s:BS12_2 a)(hne:b≠a):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=upA0 _c
 by_cases _h:1≤a.c1
 · by_cases _h:1≤a.c7
   · by_cases _h:a.s8≤1
     · have:=L2 h1
       have:=L40 h2
       have:=L41 h3
       by_cases _h:g.s5≤0
       · have:=L42 h4;have:=L44 h5;omega
       · have:=L43 h4
         by_cases _h:k.s8≤1
         · have:=L37 h5;omega
         · have:=L38 h5;omega
     · have:=L5 h1
       have:=L56 h2
       have:=L56 h3
       by_cases _h:g.s5≤0
       · have:=L41 h4;have:=L43 h5;omega
       · have:=L56 h4;have:=L56 h5;omega
   · by_cases _h:1≤a.c5
     · by_cases _h:a.s8≤1
       · have:=L74 h1;omega
       · have:=L75 h1;omega
     · by_cases _h:a.s8≤1
       · have:=L76 h1;have:=L81 h2;have:=L82 h3;have:=L83 h4;have:=L84 h5;omega
       · have:=L77 h1;have:=L81 h2;have:=L82 h3;have:=L40 h4;have:=L39 h5;omega
 · by_cases _h:1≤a.c7
   · have _0:=L78 h1;exact x6 _c _s hne _0
   · by_cases _h:1≤a.c5
     · have:=L79 h1;omega
     · have:=L80 h1;have:=L85 h2;have:=L85 h3;have:=L85 h4;have:=L85 h5;omega
set_option maxHeartbeats 1000000 in
lemma no_a1_s3{a b c g k}(_c:CycA0 a b c g k)(_s:BS12_3 a)(hne:b≠a):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=upA0 _c
 by_cases _h:1≤a.c1
 · by_cases _h:1≤a.c7
   · by_cases _h:a.s8≤1
     · by_cases _h:a.s5≤0
       · have:=L1 h1
         by_cases _h:b.s8+b.s6≤b.s7+2
         · have:=L30 h2;have:=L33 h3;have:=L34 h4;have:=L36 h5;omega
         · have:=L31 h2;have:=L38 h3;have:=L39 h4;have:=L31 h5;omega
       · have:=L2 h1
         have:=L40 h2
         have:=L41 h3
         by_cases _h:g.s5≤0
         · have:=L42 h4;have:=L44 h5;omega
         · have:=L43 h4
           by_cases _h:k.s8≤1
           · have:=L37 h5;omega
           · have:=L38 h5;omega
     · by_cases _h:a.s5≤0
       · have:=L4 h1
         by_cases _h:b.s8+b.s6≤2
         · have:=L52 h2;have:=L33 h3;have:=L53 h4;have:=L55 h5;omega
         · have:=L43 h2;have:=L38 h3;have:=L41 h4;have:=L43 h5;omega
       · have:=L5 h1
         have:=L56 h2
         have:=L56 h3
         by_cases _h:g.s5≤0
         · have:=L41 h4;have:=L43 h5;omega
         · have:=L56 h4;have:=L56 h5;omega
   · by_cases _h:a.s8≤1
     · by_cases _h:a.s5≤0
       · have:=L86 h1;have:=L81 h2;have:=L82 h3;have:=L83 h4;have:=L84 h5;omega
       · have:=L87 h1
         have:=L56 h2
         have:=L51 h3
         by_cases _h:g.s7+g.s5≤0
         · have:=L84 h4;have:=L92 h5;omega
         · have:=L83 h4;have:=L93 h5;omega
     · by_cases _h:a.s5≤0
       · have:=L88 h1;have:=L81 h2;have:=L82 h3;have:=L40 h4;have:=L39 h5;omega
       · have:=L89 h1
         have:=L56 h2
         have:=L51 h3
         by_cases _h:g.s7+g.s5≤0
         · have:=L93 h4;have:=L42 h5;omega
         · have:=L40 h4;have:=L41 h5;omega
 · by_cases _h:1≤a.c7
   · by_cases _h:a.s8+a.s5≤0
     · have:=L90 h1
       have:=L44 h2
       by_cases _h:c.s8≤1
       · have:=L76 h3;have:=L81 h4;have:=L82 h5;omega
       · have:=L77 h3;have:=L81 h4;have:=L82 h5;omega
     · have:=L78 h1
       by_cases _h:b.s8≤1
       · have:=L37 h2;have:=L41 h3;have:=L43 h4;have:=L37 h5;omega
       · have:=L38 h2;have:=L41 h3;have:=L43 h4;have:=L38 h5;omega
   · by_cases _h:a.s8+a.s5≤0
     · have:=L85 h1;have:=L85 h2;have:=L85 h3;have:=L85 h4;have:=L85 h5;exact hne (by apply CVec.ext <;> omega)
     · have:=L91 h1
       by_cases _h:b.s8≤1
       · have:=L86 h2;have:=L81 h3;have:=L82 h4;have:=L83 h5;omega
       · have:=L88 h2;have:=L81 h3;have:=L82 h4;have:=L40 h5;omega
set_option maxHeartbeats 1000000 in
lemma no_a1_s4{a b c g k}(_c:CycA0 a b c g k)(_s:BS12_4 a)(hne:b≠a):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=upA0 _c
 by_cases _h:1≤a.c1
 · by_cases _h:a.s6+a.s5≤0
   · have:=L53 h1
     by_cases _h:b.s5≤1
     · have:=L96 h2;omega
     · have:=L55 h2;omega
   · by_cases _h:a.s5≤0
     · have:=L41 h1
       have:=L43 h2
       by_cases _h:c.s8≤1
       · have:=L37 h3;have:=L41 h4;have:=L43 h5;omega
       · have:=L38 h3;have:=L41 h4;have:=L43 h5;omega
     · have _0:=L56 h1;exact x7 _c _s hne _0
 · by_cases _h:a.s6+a.s5≤0
   · have:=L94 h1
     by_cases _h:b.s5≤1
     · have:=L97 h2;omega
     · have:=L98 h2;omega
   · by_cases _h:a.s5≤0
     · have:=L95 h1
       have:=L14 h2
       by_cases _h:c.s8≤1
       · have:=L99 h3;omega
       · have:=L100 h3;omega
     · have:=L81 h1
       by_cases _h:b.s8≤1
       · have:=L82 h2
         have:=L40 h3
         have:=L39 h4
         by_cases _h:k.s7+k.s5≤0
         · have:=L92 h5;omega
         · have:=L31 h5;omega
       · have:=L101 h2
         have:=L56 h3
         have:=L51 h4
         by_cases _h:k.s7+k.s5≤0
         · have:=L93 h5;omega
         · have:=L40 h5;omega
set_option maxHeartbeats 1000000 in
lemma no_a1_s5{a b c g k}(_c:CycA0 a b c g k)(_s:BS12_5 a)(hne:b≠a):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=upA0 _c
 by_cases _h:1≤a.c1
 · by_cases _h:1≤a.c7
   · by_cases _h:a.s8≤1
     · have:=L2 h1
       have:=L40 h2
       have:=L41 h3
       by_cases _h:g.s5≤0
       · have:=L42 h4;have:=L44 h5;omega
       · have:=L43 h4
         by_cases _h:k.s8≤1
         · have:=L37 h5;omega
         · have:=L38 h5;omega
     · have:=L5 h1
       have:=L56 h2
       have:=L56 h3
       by_cases _h:g.s5≤0
       · have:=L41 h4
         by_cases _h:k.s5≤0
         · have:=L42 h5;omega
         · have:=L43 h5;omega
       · have:=L56 h4
         by_cases _h:k.s5≤0
         · have:=L41 h5;omega
         · have:=L56 h5;omega
   · by_cases _h:a.s8≤1
     · have:=L37 h1
       by_cases _h:b.s6+b.s5≤0
       · have:=L53 h2;have:=L54 h3;omega
       · have:=L41 h2;have:=L43 h3;have:=L37 h4;have:=L41 h5;omega
     · have:=L38 h1
       by_cases _h:b.s6+b.s5≤0
       · have:=L53 h2;have:=L55 h3;omega
       · have:=L41 h2;have:=L43 h3;have:=L38 h4;have:=L41 h5;omega
 · by_cases _h:1≤a.c3
   · by_cases _h:1≤a.c7
     · have:=L14 h1
       by_cases _h:b.s8≤1
       · have:=L6 h2;omega
       · have:=L7 h2;omega
     · have:=L44 h1
       by_cases _h:b.s8≤1
       · have:=L76 h2;have:=L81 h3;have:=L82 h4;have:=L83 h5;omega
       · have:=L77 h2;have:=L81 h3;have:=L82 h4;have:=L40 h5;omega
   · by_cases _h:1≤a.c7
     · by_cases _h:a.s5≤1
       · have:=L102 h1
         by_cases _h:1≤b.c5
         · have:=L79 h2;omega
         · have:=L80 h2;have:=L85 h3;have:=L85 h4;have:=L85 h5;omega
       · have:=L103 h1
         by_cases _h:1≤b.c5
         · by_cases _h:b.s8≤1
           · have:=L74 h2;omega
           · have:=L75 h2;omega
         · by_cases _h:b.s8≤1
           · have:=L76 h2;have:=L81 h3;have:=L82 h4;have:=L83 h5;omega
           · have:=L77 h2;have:=L81 h3;have:=L82 h4;have:=L40 h5;omega
     · have:=L104 h1
       by_cases _h:b.s8≤1
       · have:=L8 h2;have:=L23 h3;have:=L25 h4;have:=L25 h5;omega
       · have:=L10 h2
         have:=L45 h3
         have:=L47 h4
         by_cases _h:k.s8≤1
         · have:=L26 h5;omega
         · have:=L27 h5;omega
set_option maxHeartbeats 1000000 in
lemma no_a1_s6{a b c g k}(_c:CycA0 a b c g k)(_s:BS12_6 a)(hne:b≠a):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=upA0 _c
 by_cases _h:1≤a.c1
 · have _0:=L56 h1;exact x9 _c _s hne _0
 · by_cases _h:1≤a.c3
   · by_cases _h:a.s8+a.s6≤2
     · have:=L52 h1
       by_cases _h:b.s8≤1
       · have:=L32 h2;have:=L53 h3;have:=L54 h4;omega
       · have:=L33 h2;have:=L53 h3;have:=L55 h4;omega
     · have:=L43 h1
       by_cases _h:b.s8≤1
       · have:=L37 h2;have:=L41 h3;have:=L43 h4;have:=L37 h5;omega
       · have:=L38 h2;have:=L41 h3;have:=L43 h4;have:=L38 h5;omega
   · by_cases _h:a.s5≤a.s6+1
     · have:=L45 h1
       by_cases _h:b.s8+b.s5≤0
       · have:=L25 h2;have:=L25 h3;have:=L25 h4;have:=L25 h5;omega
       · have:=L47 h2
         by_cases _h:c.s8≤1
         · have:=L26 h3;have:=L28 h4;have:=L29 h5;omega
         · have:=L27 h3;have:=L28 h4;have:=L29 h5;omega
     · have _0:=L46 h1;exact x11 _c _s hne _0
set_option maxHeartbeats 1000000 in
lemma no_a1_s7{a b c g k}(_c:CycA0 a b c g k)(_s:BS12_7 a)(hne:b≠a):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=upA0 _c
 by_cases _h:1≤a.c1
 · by_cases _h:a.s5≤0
   · have _0:=L41 h1;exact x12 _c _s hne _0
   · have _0:=L56 h1;exact x13 _c _s hne _0
 · by_cases _h:1≤a.c3
   · by_cases _h:a.s5≤0
     · have:=L42 h1
       have:=L44 h2
       by_cases _h:c.s8≤1
       · have:=L76 h3;have:=L81 h4;have:=L82 h5;omega
       · have:=L77 h3;have:=L81 h4;have:=L82 h5;omega
     · have:=L43 h1
       by_cases _h:b.s8≤1
       · have:=L37 h2;have:=L41 h3;have:=L43 h4;have:=L37 h5;omega
       · have:=L38 h2;have:=L41 h3;have:=L43 h4;have:=L38 h5;omega
   · by_cases _h:1≤a.c5
     · by_cases _h:a.s5≤1
       · have:=L96 h1;omega
       · have:=L55 h1;omega
     · have:=L106 h1
       by_cases _h:b.s8+b.s5≤0
       · have:=L25 h2;have:=L25 h3;have:=L25 h4;have:=L25 h5;omega
       · have:=L47 h2
         by_cases _h:c.s8≤1
         · have:=L26 h3;have:=L28 h4;have:=L29 h5;omega
         · have:=L27 h3;have:=L28 h4;have:=L29 h5;omega
lemma dispatch_s0{a b:CVec}(h1:NStep 0 a b)(_i:InvP0S 0 a)(_y:b.c9≤1):BAny12 b:=by
 have:=_i.lin
 by_cases _hc9:a.c9≤0
 · by_cases _hm:1≤a.c1
   · by_cases _hx:1≤a.c8
     · exact s0_0_1_8 h1 (by dsimp only [Pm, Px];omega) _i _y
     · by_cases _hx:1≤a.c7
       · exact s0_0_1_7 h1 (by dsimp only [Pm, Px];omega) _i _y
       · by_cases _hx:1≤a.c6
         · exact s0_0_1_6 h1 (by dsimp only [Pm, Px];omega) _i _y
         · by_cases _hx:1≤a.c5
           · exact s0_0_1_5 h1 (by dsimp only [Pm, Px];omega) _i _y
           · by_cases _hx:1≤a.c4
             · exact s0_0_1_4 h1 (by dsimp only [Pm, Px];omega) _i _y
             · by_cases _hx:1≤a.c3
               · exact s0_0_1_3 h1 (by dsimp only [Pm, Px];omega) _i _y
               · by_cases _hx:1≤a.c2
                 · exact s0_0_1_2 h1 (by dsimp only [Pm, Px];omega) _i _y
                 · exact s0_0_1_1 h1 (by dsimp only [Pm, Px];omega) _i _y
   · by_cases _hm:1≤a.c2
     · by_cases _hx:1≤a.c8
       · exact s0_0_2_8 h1 (by dsimp only [Pm, Px];omega) _i _y
       · by_cases _hx:1≤a.c7
         · exact s0_0_2_7 h1 (by dsimp only [Pm, Px];omega) _i _y
         · by_cases _hx:1≤a.c6
           · exact s0_0_2_6 h1 (by dsimp only [Pm, Px];omega) _i _y
           · by_cases _hx:1≤a.c5
             · exact s0_0_2_5 h1 (by dsimp only [Pm, Px];omega) _i _y
             · by_cases _hx:1≤a.c4
               · exact s0_0_2_4 h1 (by dsimp only [Pm, Px];omega) _i _y
               · by_cases _hx:1≤a.c3
                 · exact s0_0_2_3 h1 (by dsimp only [Pm, Px];omega) _i _y
                 · exact s0_0_2_2 h1 (by dsimp only [Pm, Px];omega) _i _y
     · by_cases _hm:1≤a.c3
       · by_cases _hx:1≤a.c8
         · exact s0_0_3_8 h1 (by dsimp only [Pm, Px];omega) _i _y
         · by_cases _hx:1≤a.c7
           · exact s0_0_3_7 h1 (by dsimp only [Pm, Px];omega) _i _y
           · by_cases _hx:1≤a.c6
             · exact s0_0_3_6 h1 (by dsimp only [Pm, Px];omega) _i _y
             · by_cases _hx:1≤a.c5
               · exact s0_0_3_5 h1 (by dsimp only [Pm, Px];omega) _i _y
               · by_cases _hx:1≤a.c4
                 · exact s0_0_3_4 h1 (by dsimp only [Pm, Px];omega) _i _y
                 · exact s0_0_3_3 h1 (by dsimp only [Pm, Px];omega) _i _y
       · by_cases _hm:1≤a.c4
         · by_cases _hx:1≤a.c8
           · exact s0_0_4_8 h1 (by dsimp only [Pm, Px];omega) _i _y
           · by_cases _hx:1≤a.c7
             · exact s0_0_4_7 h1 (by dsimp only [Pm, Px];omega) _i _y
             · by_cases _hx:1≤a.c6
               · exact s0_0_4_6 h1 (by dsimp only [Pm, Px];omega) _i _y
               · by_cases _hx:1≤a.c5
                 · exact s0_0_4_5 h1 (by dsimp only [Pm, Px];omega) _i _y
                 · exact s0_0_4_4 h1 (by dsimp only [Pm, Px];omega) _i _y
         · by_cases _hm:1≤a.c5
           · by_cases _hx:1≤a.c8
             · exact s0_0_5_8 h1 (by dsimp only [Pm, Px];omega) _i _y
             · by_cases _hx:1≤a.c7
               · exact s0_0_5_7 h1 (by dsimp only [Pm, Px];omega) _i _y
               · by_cases _hx:1≤a.c6
                 · exact s0_0_5_6 h1 (by dsimp only [Pm, Px];omega) _i _y
                 · exact s0_0_5_5 h1 (by dsimp only [Pm, Px];omega) _i _y
           · by_cases _hm:1≤a.c6
             · by_cases _hx:1≤a.c8
               · exact s0_0_6_8 h1 (by dsimp only [Pm, Px];omega) _i _y
               · by_cases _hx:1≤a.c7
                 · exact s0_0_6_7 h1 (by dsimp only [Pm, Px];omega) _i _y
                 · exact s0_0_6_6 h1 (by dsimp only [Pm, Px];omega) _i _y
             · by_cases _hm:1≤a.c7
               · by_cases _hx:1≤a.c8
                 · exact s0_0_7_8 h1 (by dsimp only [Pm, Px];omega) _i _y
                 · exact s0_0_7_7 h1 (by dsimp only [Pm, Px];omega) _i _y
               · by_cases _hm:1≤a.c8
                 · exact s0_0_8_8 h1 (by dsimp only [Pm, Px];omega) _i _y
                 · omega
 · by_cases _hm:1≤a.c1
   · exact s0_1_1_9 h1 (by dsimp only [Pm, Px];omega) _i _y
   · by_cases _hm:1≤a.c2
     · exact s0_1_2_9 h1 (by dsimp only [Pm, Px];omega) _i _y
     · by_cases _hm:1≤a.c3
       · exact s0_1_3_9 h1 (by dsimp only [Pm, Px];omega) _i _y
       · by_cases _hm:1≤a.c4
         · exact s0_1_4_9 h1 (by dsimp only [Pm, Px];omega) _i _y
         · by_cases _hm:1≤a.c5
           · exact s0_1_5_9 h1 (by dsimp only [Pm, Px];omega) _i _y
           · by_cases _hm:1≤a.c6
             · exact s0_1_6_9 h1 (by dsimp only [Pm, Px];omega) _i _y
             · by_cases _hm:1≤a.c7
               · exact s0_1_7_9 h1 (by dsimp only [Pm, Px];omega) _i _y
               · by_cases _hm:1≤a.c8
                 · exact s0_1_8_9 h1 (by dsimp only [Pm, Px];omega) _i _y
                 · exact s0_1_9_9 h1 (by dsimp only [Pm, Px];omega) _i _y

theorem solve_H1 : OMA.R_oeis_a164736_R1.H1 := by
  intro u hu10 h5 hall
  change (fnNext 0)^[5] u = u at h5
  change ∀ i < 5, fnValid ((fnNext 0)^[i] u) ∧ ((fnNext 0)^[i] u) 0 = 0 ∧ ((fnNext 0)^[i] u) 9 ≤ 1 at hall
  change fnNext 0 u = u
  set w := ofFn u
  have hw_get : w.get = u := ofFn_get hu10
  have hpos_fn : ∀ i < 5, 0 < fnPos ((fnNext 0)^[i] w.get) := by
    intro i hi; rw [hw_get]; exact (hall i hi).1.1
  have hit := fnNext_iter_get_of_fn hpos_fn
  have hval : ∀ i < 5, isValidCVec ((nextCVec 0)^[i] w) := fun i hi => by
    have h := (hall i hi).1; rw [← hw_get, hit i (by omega)] at h; exact h
  have hc0 : ∀ i < 5, ((nextCVec 0)^[i] w).c0 = 0 := fun i hi => by
    have h := (hall i hi).2.1; rw [← hw_get, hit i (by omega)] at h; exact h
  have hc9 : ∀ i < 5, ((nextCVec 0)^[i] w).c9 ≤ 1 := fun i hi => by
    have h := (hall i hi).2.2; rw [← hw_get, hit i (by omega)] at h; exact h
  have h5w : (nextCVec 0)^[5] w = w := by
    apply get_inj; rw [← hit 5 (by decide), hw_get]; exact h5
  by_contra hne_fn
  have hne : nextCVec 0 w ≠ w := by
    intro heq; apply hne_fn
    change fnNext 0 u = u
    have h0 : 0 < w.posSum := (hval 0 (by decide)).1
    rw [← hw_get, fnNext_get h0, heq]
  set u0 := w; set u1 := nextCVec 0 u0; set u2 := nextCVec 0 u1
  set u3 := nextCVec 0 u2; set u4 := nextCVec 0 u3
  have hu5 : nextCVec 0 u4 = u0 := h5w
  have n1 : NStep 0 u0 u1 := ⟨rfl⟩
  have n2 : NStep 0 u1 u2 := ⟨rfl⟩
  have n3 : NStep 0 u2 u3 := ⟨rfl⟩
  have n4 : NStep 0 u3 u4 := ⟨rfl⟩
  have n5 : NStep 0 u4 u0 := ⟨hu5⟩
  have mk0 : ∀ i < 5, InvP0S 0 ((nextCVec 0)^[i] w) := fun i hi =>
    invP0_of_valid (hval i hi) (by rw [hc0 i hi]) (hc9 i hi) (by rw [hc0 i hi]; split_ifs <;> omega)
  have iv0 : InvP0S 0 u0 := mk0 0 (by decide)
  have iv1 : InvP0S 0 u1 := mk0 1 (by decide)
  have iv2 : InvP0S 0 u2 := mk0 2 (by decide)
  have iv3 : InvP0S 0 u3 := mk0 3 (by decide)
  have iv4 : InvP0S 0 u4 := mk0 4 (by decide)
  have ne1 : u2 ≠ u1 := fun h => hne (by
    have h3 : u3 = u1 := by change nextCVec 0 u2 = u1; rw [h]; exact h
    have h4 : u4 = u1 := by change nextCVec 0 u3 = u1; rw [h3]; exact h
    have h0 : u0 = u1 := by rw [← hu5, h4]; exact h
    exact h0.symm)
  have cyc0 : CycA0 u1 u2 u3 u4 u0 := ⟨⟨n2, n3, n4, n5, n1⟩, iv1, iv2, iv3, iv4, iv0⟩
  have hz1 : u1.c0 = 0 := hc0 1 (by decide)
  rcases dispatch_s0 n1 iv0 iv1.lin.2.1 with s|s|s|s|s|s|s|s|s|s|s|s
  · exact no_a1_s0 cyc0 s ne1
  · exact no_a1_s1 cyc0 s ne1
  · exact no_a1_s2 cyc0 s ne1
  · exact no_a1_s3 cyc0 s ne1
  · exact no_a1_s4 cyc0 s ne1
  · exact no_a1_s5 cyc0 s ne1
  · exact no_a1_s6 cyc0 s ne1
  · exact no_a1_s7 cyc0 s ne1
  · omega
  · omega
  · omega
  · omega

end A164736.CVec

theorem OMA.solution : OMA.R_oeis_a164736_R1.H1 := A164736.CVec.solve_H1
