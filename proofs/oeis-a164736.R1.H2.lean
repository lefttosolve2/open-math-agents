import OMAReductions.R_oeis_a164736_R1
import Mathlib
namespace A164736
structure CVec where
  A : ℕ
  B : ℕ
  C : ℕ
  D : ℕ
  E : ℕ
  F : ℕ
  H : ℕ
  I : ℕ
  K : ℕ
  M : ℕ
  deriving DecidableEq
lemma CVec.ext {a b : CVec}
    (h0 : a.A = b.A) (h1 : a.B = b.B) (h2 : a.C = b.C) (h3 : a.D = b.D) (h4 : a.E = b.E)
    (h5 : a.F = b.F) (h6 : a.H = b.H) (h7 : a.I = b.I) (h8 : a.K = b.K) (h9 : a.M = b.M) :
    a = b := by
  cases a; cases b; simp_all
namespace CVec
def sum (v : CVec) : ℕ :=
  v.A + v.B + v.C + v.D + v.E + v.F + v.H + v.I + v.K + v.M
def posSum (v : CVec) : ℕ :=
  v.B + v.C + v.D + v.E + v.F + v.H + v.I + v.K + v.M
def get (v : CVec) : ℕ → ℕ
  | 0 => v.A | 1 => v.B | 2 => v.C | 3 => v.D | 4 => v.E
  | 5 => v.F | 6 => v.H | 7 => v.I | 8 => v.K | 9 => v.M
  | _ => 0
def dMin (v : CVec) : ℕ :=
  if v.B > 0 then 1 else if v.C > 0 then 2 else if v.D > 0 then 3 else
  if v.E > 0 then 4 else if v.F > 0 then 5 else if v.H > 0 then 6 else
  if v.I > 0 then 7 else if v.K > 0 then 8 else 9
def dMax (v : CVec) : ℕ :=
  if v.M > 0 then 9 else if v.K > 0 then 8 else if v.I > 0 then 7 else
  if v.H > 0 then 6 else if v.F > 0 then 5 else if v.E > 0 then 4 else
  if v.D > 0 then 3 else if v.C > 0 then 2 else 1
def ofList (L : List ℕ) : CVec :=
  { A := L.count 0, B := L.count 1, C := L.count 2, D := L.count 3, E := L.count 4,
    F := L.count 5, H := L.count 6, I := L.count 7, K := L.count 8, M := L.count 9 }
def toAscList (v : CVec) : List ℕ :=
  List.replicate v.A 0 ++ List.replicate v.B 1 ++ List.replicate v.C 2 ++
  List.replicate v.D 3 ++ List.replicate v.E 4 ++ List.replicate v.F 5 ++
  List.replicate v.H 6 ++ List.replicate v.I 7 ++ List.replicate v.K 8 ++
  List.replicate v.M 9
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
  { A := (v.M - if dx = 9 then 1 else 0) + (if dm = 1 then 1 else 0)
    B := (if dx = 9 then 1 else 0) + (v.K - if dx = 8 then 1 else 0) +
          (if dm = 2 then 1 else 0) + (v.B - if dm = 1 then 1 else 0)
    C := (if dx = 8 then 1 else 0) + (v.I - if dx = 7 then 1 else 0) +
          (if dm = 3 then 1 else 0) + (v.C - if dm = 2 then 1 else 0)
    D := (if dx = 7 then 1 else 0) + (v.H - if dx = 6 then 1 else 0) +
          (if dm = 4 then 1 else 0) + (v.D - if dm = 3 then 1 else 0)
    E := (if dx = 6 then 1 else 0) + (v.F - if dx = 5 then 1 else 0) +
          (if dm = 5 then 1 else 0) + (v.E - if dm = 4 then 1 else 0)
    F := (if dx = 5 then 1 else 0) + (v.E - if dx = 4 then 1 else 0) +
          (if dm = 6 then 1 else 0) + (v.F - if dm = 5 then 1 else 0)
    H := (if dx = 4 then 1 else 0) + (v.D - if dx = 3 then 1 else 0) +
          (if dm = 7 then 1 else 0) + (v.H - if dm = 6 then 1 else 0)
    I := (if dx = 3 then 1 else 0) + (v.C - if dx = 2 then 1 else 0) +
          (if dm = 8 then 1 else 0) + (v.I - if dm = 7 then 1 else 0)
    K := (if dx = 2 then 1 else 0) + (v.B - if dx = 1 then 1 else 0) +
          (if dm = 9 then 1 else 0) + (v.K - if dm = 8 then 1 else 0)
    M := (if dx = 1 then 1 else 0) + (2 * v.A + p) + (v.M - if dm = 9 then 1 else 0) }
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
  | 0 => { acc with A := acc.A + k }
  | 1 => { acc with B := acc.B + k }
  | 2 => { acc with C := acc.C + k }
  | 3 => { acc with D := acc.D + k }
  | 4 => { acc with E := acc.E + k }
  | 5 => { acc with F := acc.F + k }
  | 6 => { acc with H := acc.H + k }
  | 7 => { acc with I := acc.I + k }
  | 8 => { acc with K := acc.K + k }
  | _ => { acc with M := acc.M + k }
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
  ⟨acc.A + xs.count 0, acc.B + xs.count 1, acc.C + xs.count 2, acc.D + xs.count 3,
   acc.E + xs.count 4, acc.F + xs.count 5, acc.H + xs.count 6, acc.I + xs.count 7,
   acc.K + xs.count 8, acc.M + xs.count 9⟩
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
    expandBlocks [(0, D.A), (1, D.B), (2, D.C), (3, D.D), (4, D.E),
      (5, D.F), (6, D.H), (7, D.I), (8, D.K), (9, D.M)] = D.toAscList := by
  simp [expandBlocks, toAscList, List.append_assoc]
lemma expandBlocks_desc (D : CVec) :
    expandBlocks [(9, D.M), (8, D.K), (7, D.I), (6, D.H), (5, D.F),
      (4, D.E), (3, D.D), (2, D.C), (1, D.B), (0, D.A)] = D.toAscList.reverse := by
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
abbrev R(v:CVec):ℕ:=v.B+v.K
abbrev Q(v:CVec):ℕ:=v.C+v.I
abbrev U(v:CVec):ℕ:=v.D+v.H
abbrev V(v:CVec):ℕ:=v.E+v.F
lemma sd(v:CVec):v.R=v.B+v.K∧v.Q=v.C+v.I∧v.U=v.D+v.H∧v.V=v.E+v.F:=⟨rfl,rfl,rfl,rfl⟩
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
structure ZVec where (A B C D E F H I K M : ℤ)
def ofCVec(v:CVec):ZVec:=⟨v.A,v.B,v.C,v.D,v.E,v.F,v.H,v.I,v.K,v.M⟩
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
def eqOutZ(a:ZVec)(w:CVec):Prop:=match a with | ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩ => (w.A:ℤ)=x0∧(w.B:ℤ)=x1∧(w.C:ℤ)=x2∧(w.D:ℤ)=x3∧(w.E:ℤ)=x4∧(w.F:ℤ)=x5∧(w.H:ℤ)=x6∧(w.I:ℤ)=x7∧(w.K:ℤ)=x8∧(w.M:ℤ)=x9
lemma mk_eqOutZ{a:ZVec}{w:CVec}(h:ofCVec w=a):eqOutZ a w:=by subst h;exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
def fastDCZ(p dm dx:ℕ)(v:CVec):ZVec:=
 ⟨(v.M:ℤ)-eq1Z dx 9+eq1Z dm 1,(v.R:ℤ)+eq1Z dx 9+eq1Z dm 2-eq1Z dx 8-eq1Z dm 1,(v.Q:ℤ)+eq1Z dx 8+eq1Z dm 3-eq1Z dx 7-eq1Z dm 2,(v.U:ℤ)+eq1Z dx 7+eq1Z dm 4-eq1Z dx 6-eq1Z dm 3,(v.V:ℤ)+eq1Z dx 6+eq1Z dm 5-eq1Z dx 5-eq1Z dm 4,(v.V:ℤ)+eq1Z dx 5+eq1Z dm 6-eq1Z dx 4-eq1Z dm 5,(v.U:ℤ)+eq1Z dx 4+eq1Z dm 7-eq1Z dx 3-eq1Z dm 6,(v.Q:ℤ)+eq1Z dx 3+eq1Z dm 8-eq1Z dx 2-eq1Z dm 7,(v.R:ℤ)+eq1Z dx 2+eq1Z dm 9-eq1Z dx 1-eq1Z dm 8,eq1Z dx 1+(2*(v.A:ℤ)+(p:ℤ))+((v.M:ℤ)-eq1Z dm 9)⟩
def toHZ(D:ZVec):List (ℕ×ℤ):=[(9,D.M),(8,D.K),(7,D.I),(6,D.H),(5,D.F),(4,D.E),(3,D.D),(2,D.C),(1,D.B),(0,D.A)]
def toKZ(D:ZVec):List (ℕ×ℤ):=[(0,D.A),(1,D.B),(2,D.C),(3,D.D),(4,D.E),(5,D.F),(6,D.H),(7,D.I),(8,D.K),(9,D.M)]
def fSumZ(v:CVec):ℤ:=(v.A:ℤ)+v.R+v.Q+v.U+v.V+v.M
lemma gt1(v:CVec):v.get 1=v.B:=rfl
lemma gt2(v:CVec):v.get 2=v.C:=rfl
lemma gt3(v:CVec):v.get 3=v.D:=rfl
lemma gt4(v:CVec):v.get 4=v.E:=rfl
lemma gt5(v:CVec):v.get 5=v.F:=rfl
lemma gt6(v:CVec):v.get 6=v.H:=rfl
lemma gt7(v:CVec):v.get 7=v.I:=rfl
lemma gt8(v:CVec):v.get 8=v.K:=rfl
lemma gt9(v:CVec):v.get 9=v.M:=rfl
lemma digitCounts_eq_fastDCZ(p:ℕ){v:CVec}(hpos:0<v.posSum){dm dx:ℕ}(hdm:v.dMin=dm)(hdx:v.dMax=dx):ofCVec (digitCounts p v)=fastDCZ p dm dx v:=by
 have ⟨_,_⟩:=dMin_bounds v;have ⟨_,_⟩:=dMax_bounds v;have:=dMin_le_dMax hpos
 have m1:=ite_dMin_le hpos 1;have m2:=ite_dMin_le hpos 2;have m3:=ite_dMin_le hpos 3;have m4:=ite_dMin_le hpos 4;have m5:=ite_dMin_le hpos 5;have m6:=ite_dMin_le hpos 6;have m7:=ite_dMin_le hpos 7;have m8:=ite_dMin_le hpos 8;have m9:=ite_dMin_le hpos 9
 have x1:=ite_dMax_le hpos 1;have x2:=ite_dMax_le hpos 2;have x3:=ite_dMax_le hpos 3;have x4:=ite_dMax_le hpos 4;have x5:=ite_dMax_le hpos 5;have x6:=ite_dMax_le hpos 6;have x7:=ite_dMax_le hpos 7;have x8:=ite_dMax_le hpos 8;have x9:=ite_dMax_le hpos 9
 simp only [gt1,gt2,gt3,gt4,gt5,gt6,gt7,gt8,gt9,hdm,hdx] at m1 m2 m3 m4 m5 m6 m7 m8 m9 x1 x2 x3 x4 x5 x6 x7 x8 x9
 unfold digitCounts fastDCZ ofCVec R Q U V;simp only [eq1Z_iff,hdm,hdx]
 have hif : ∀ a b : ℕ, ((if a = b then (1 : ℕ) else 0 : ℕ) : ℤ) = if a = b then 1 else 0 := fun a b => by split_ifs <;> rfl
 congr 1 <;> (simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub x9, Nat.cast_sub x8, Nat.cast_sub x7, Nat.cast_sub x6, Nat.cast_sub x5, Nat.cast_sub x4, Nat.cast_sub x3, Nat.cast_sub x2, Nat.cast_sub x1, Nat.cast_sub m9, Nat.cast_sub m8, Nat.cast_sub m7, Nat.cast_sub m6, Nat.cast_sub m5, Nat.cast_sub m4, Nat.cast_sub m3, Nat.cast_sub m2, Nat.cast_sub m1, hif] <;> omega)
def Pm : ℕ → CVec → Prop
  | 0, _ => False
  | 1, v => 1 ≤ v.B
  | 2, v => v.B = 0 ∧ 1 ≤ v.C
  | 3, v => v.B+v.C = 0 ∧ 1 ≤ v.D
  | 4, v => v.B+v.C+v.D = 0 ∧ 1 ≤ v.E
  | 5, v => v.B+v.C+v.D+v.E = 0 ∧ 1 ≤ v.F
  | 6, v => v.B+v.C+v.D+v.E+v.F = 0 ∧ 1 ≤ v.H
  | 7, v => v.B+v.C+v.D+v.E+v.F+v.H = 0 ∧ 1 ≤ v.I
  | 8, v => v.B+v.C+v.D+v.E+v.F+v.H+v.I = 0 ∧ 1 ≤ v.K
  | 9, v => v.B+v.C+v.D+v.E+v.F+v.H+v.I+v.K = 0 ∧ 1 ≤ v.M
  | _ + 10, _ => False
def Px : ℕ → CVec → Prop
  | 0, _ => False
  | 1, v => v.C+v.D+v.E+v.F+v.H+v.I+v.K+v.M = 0 ∧ 1 ≤ v.B
  | 2, v => v.D+v.E+v.F+v.H+v.I+v.K+v.M = 0 ∧ 1 ≤ v.C
  | 3, v => v.E+v.F+v.H+v.I+v.K+v.M = 0 ∧ 1 ≤ v.D
  | 4, v => v.F+v.H+v.I+v.K+v.M = 0 ∧ 1 ≤ v.E
  | 5, v => v.H+v.I+v.K+v.M = 0 ∧ 1 ≤ v.F
  | 6, v => v.I+v.K+v.M = 0 ∧ 1 ≤ v.H
  | 7, v => v.K+v.M = 0 ∧ 1 ≤ v.I
  | 8, v => v.M = 0 ∧ 1 ≤ v.K
  | 9, v => 1 ≤ v.M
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
 (_g:GpZ p dm dx cs v:=by have:=sd v;dsimp only [GpZ,fastDCZ,eq1Z];dsimp only [Pm,Px,opsCondZ,toHZ,toKZ,fSumZ];omega)
 (_k:eqOutZ (opsOutZ cs false (fSumZ v) 0 0 (toHZ (fastDCZ p dm dx v)) (toKZ (fastDCZ p dm dx v)) ⟨0,0,0,0,0,0,0,0,0,0⟩) w → P:=by dsimp only [fastDCZ,eq1Z];dsimp only [opsOutZ,toHZ,toKZ,fSumZ,sub10,addDZ,eqOutZ];rintro ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9⟩;simp only [← Int.ofNat_inj,← Int.ofNat_le];simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9];clear e0 e1 e2 e3 e4 e5 e6 e7 e8 e9;(try ring_nf);(try simp only [true_and,and_true]);first|done|trivial|grind|omega|(have:=sd v;omega)):P:=by
 have hw:=hw_s.eq;rcases pm_imp _g.1 with ⟨hpos,hdm⟩;have hdx:=px_imp _g.2.1
 set D := digitCounts p v
 have hDZ : ofCVec D = fastDCZ p dm dx v := digitCounts_eq_fastDCZ p hpos hdm hdx
 have hD : digitCounts p v = ⟨D.A,D.B,D.C,D.D,D.E,D.F,D.H,D.I,D.K,D.M⟩ := rfl
 have hsZ : (v.sum : ℤ) = fSumZ v := by unfold sum fSumZ R Q U V; omega
 rw [nextCVec_eq_mergeBlocks p v hpos hD] at hw
 have hmH : mapZ [(9,D.M),(8,D.K),(7,D.I),(6,D.H),(5,D.F),(4,D.E),(3,D.D),(2,D.C),(1,D.B),(0,D.A)] = toHZ (fastDCZ p dm dx v) := by
   rw [← hDZ]; rfl
 have hmK : mapZ [(0,D.A),(1,D.B),(2,D.C),(3,D.D),(4,D.E),(5,D.F),(6,D.H),(7,D.I),(8,D.K),(9,D.M)] = toKZ (fastDCZ p dm dx v) := by
   rw [← hDZ]; rfl
 have hcZ : opsCondZ cs false (v.sum : ℤ) (0 : ℕ) (0 : ℕ) (mapZ [(9,D.M),(8,D.K),(7,D.I),(6,D.H),(5,D.F),(4,D.E),(3,D.D),(2,D.C),(1,D.B),(0,D.A)]) (mapZ [(0,D.A),(1,D.B),(2,D.C),(3,D.D),(4,D.E),(5,D.F),(6,D.H),(7,D.I),(8,D.K),(9,D.M)]) := by
   simpa only [hsZ, hmH, hmK, Nat.cast_zero] using _g.2.2
 have hmb := (opsZ_sound cs false 20 v.sum 0 0 [(9,D.M),(8,D.K),(7,D.I),(6,D.H),(5,D.F),(4,D.E),(3,D.D),(2,D.C),(1,D.B),(0,D.A)] [(0,D.A),(1,D.B),(2,D.C),(3,D.D),(4,D.E),(5,D.F),(6,D.H),(7,D.I),(8,D.K),(9,D.M)] ⟨0,0,0,0,0,0,0,0,0,0⟩ _hl hcZ).1 rfl 9 D.M _ 0 D.A _ rfl rfl (by omega) (by omega) (by omega)
 simp only [Nat.sub_zero, Nat.zero_add] at hmb
 rw [hw, hsZ, hmH, hmK] at hmb
 exact _k (mk_eqOutZ hmb)
structure NoC2Dx5(v:CVec):Prop where (imp:v.A=2 → v.H+v.I+v.K+v.M=0 → v.F=0)
structure InvP0S(c0max:ℕ)(v:CVec):Prop where (lin:v.A≤c0max∧v.M≤1∧2≤v.B+2*(v.C+v.D+v.E+v.F+v.H+v.I+v.K+v.M)) (nd:NoC2Dx5 v)
lemma invP0_of_valid{v:CVec}{c0max:ℕ}(hv:isValidCVec v)(hc0:v.A≤c0max)(hc9:v.M≤1)(hfc:v.A+(if v.dMax=5 then 1 else 0)≤2):InvP0S c0max v:=by
 rcases hv with ⟨hpos,hnot1⟩;refine ⟨⟨hc0,hc9,?_⟩,⟨fun hc2 hz6=>?_⟩⟩
 · by_cases hz:v.C+v.D+v.E+v.F+v.H+v.I+v.K+v.M=0
   · by_contra hlt2;exact hnot1 ⟨by unfold posSum at hpos ⊢;omega,px_imp (dx:=1) ⟨hz,by unfold posSum at hpos;omega⟩⟩
   · omega
 · by_contra hc5z;have hdx5:v.dMax=5:=px_imp (dx:=5) ⟨hz6,by omega⟩;rw [if_pos hdx5] at hfc;omega
structure NoDx5(v:CVec):Prop where (imp:v.H+v.I+v.K+v.M=0 → v.F=0)
structure InvBS(v:CVec):Prop where (lin:v.A=0∧v.M≤1∧2≤v.B+2*(v.C+v.D+v.E+v.F+v.H+v.I+v.K+v.M)) (nd:NoDx5 v)
abbrev Steps5(p:ℕ)(a b c g k:CVec):Prop:=NStep p a b∧NStep p b c∧NStep p c g∧NStep p g k∧NStep p k a
abbrev CycA2B(a b c g k:CVec):Prop:=Steps5 0 a b c g k∧InvP0S 2 a∧InvP0S 2 b∧InvP0S 2 c∧InvP0S 2 g∧InvP0S 0 k
abbrev CycB(a b c g k:CVec):Prop:=Steps5 1 a b c g k∧InvBS a∧InvBS b∧InvBS c∧InvBS g∧InvBS k
abbrev CV:=CVec
abbrev N0:=NStep 0
lemma q1{T0 G:Prop}(a0:T0)(pf:T0→G:=by intro a0;clear * - a0;first|grind (splits := 20)|((try dsimp only [R,Q,U,V] at *);(repeat' apply And.intro)<;>omega)):G:=pf a0
lemma q2{T0 T1 G:Prop}(a0:T0) (a1:T1)(pf:T0→T1→G:=by intro a0 a1;clear * - a0 a1;first|grind (splits := 20)|((try dsimp only [R,Q,U,V] at *);(repeat' apply And.intro)<;>omega)):G:=pf a0 a1
lemma q3{T0 T1 T2 G:Prop}(a0:T0) (a1:T1) (a2:T2)(pf:T0→T1→T2→G:=by intro a0 a1 a2;clear * - a0 a1 a2;first|grind (splits := 20)|((try dsimp only [R,Q,U,V] at *);(repeat' apply And.intro)<;>omega)):G:=pf a0 a1 a2
lemma q4{T0 T1 T2 T3 G:Prop}(a0:T0) (a1:T1) (a2:T2) (a3:T3)(pf:T0→T1→T2→T3→G:=by intro a0 a1 a2 a3;clear * - a0 a1 a2 a3;first|grind (splits := 20)|((try dsimp only [R,Q,U,V] at *);(repeat' apply And.intro)<;>omega)):G:=pf a0 a1 a2 a3
lemma q5{T0 T1 T2 T3 T4 G:Prop}(a0:T0) (a1:T1) (a2:T2) (a3:T3) (a4:T4)(pf:T0→T1→T2→T3→T4→G:=by intro a0 a1 a2 a3 a4;clear * - a0 a1 a2 a3 a4;first|grind (splits := 20)|((try dsimp only [R,Q,U,V] at *);(repeat' apply And.intro)<;>omega)):G:=pf a0 a1 a2 a3 a4
lemma q6{T0 T1 T2 T3 T4 T5 G:Prop}(a0:T0) (a1:T1) (a2:T2) (a3:T3) (a4:T4) (a5:T5)(pf:T0→T1→T2→T3→T4→T5→G:=by intro a0 a1 a2 a3 a4 a5;clear * - a0 a1 a2 a3 a4 a5;first|grind (splits := 20)|((try dsimp only [R,Q,U,V] at *);(repeat' apply And.intro)<;>omega)):G:=pf a0 a1 a2 a3 a4 a5
lemma q7{T0 T1 T2 T3 T4 T5 T6 G:Prop}(a0:T0) (a1:T1) (a2:T2) (a3:T3) (a4:T4) (a5:T5) (a6:T6)(pf:T0→T1→T2→T3→T4→T5→T6→G:=by intro a0 a1 a2 a3 a4 a5 a6;clear * - a0 a1 a2 a3 a4 a5 a6;first|grind (splits := 20)|((try dsimp only [R,Q,U,V] at *);(repeat' apply And.intro)<;>omega)):G:=pf a0 a1 a2 a3 a4 a5 a6
lemma q8{T0 T1 T2 T3 T4 T5 T6 T7 G:Prop}(a0:T0) (a1:T1) (a2:T2) (a3:T3) (a4:T4) (a5:T5) (a6:T6) (a7:T7)(pf:T0→T1→T2→T3→T4→T5→T6→T7→G:=by intro a0 a1 a2 a3 a4 a5 a6 a7;clear * - a0 a1 a2 a3 a4 a5 a6 a7;first|grind (splits := 20)|((try dsimp only [R,Q,U,V] at *);(repeat' apply And.intro)<;>omega)):G:=pf a0 a1 a2 a3 a4 a5 a6 a7
lemma q9{T0 T1 T2 T3 T4 T5 T6 T7 T8 G:Prop}(a0:T0) (a1:T1) (a2:T2) (a3:T3) (a4:T4) (a5:T5) (a6:T6) (a7:T7) (a8:T8)(pf:T0→T1→T2→T3→T4→T5→T6→T7→T8→G:=by intro a0 a1 a2 a3 a4 a5 a6 a7 a8;clear * - a0 a1 a2 a3 a4 a5 a6 a7 a8;first|grind (splits := 20)|((try dsimp only [R,Q,U,V] at *);(repeat' apply And.intro)<;>omega)):G:=pf a0 a1 a2 a3 a4 a5 a6 a7 a8
abbrev BS12_0(v:CVec):Prop:=v.A=0∧v.C=0∧v.E=0∧v.H=0∧v.K=0∧v.M=0
abbrev BS12_1(v:CVec):Prop:=v.A=0∧v.C=0∧v.E=0∧v.H=0∧v.K=0∧v.M=1
abbrev BS12_2(v:CVec):Prop:=v.A=0∧v.C=1∧v.E=1∧v.H=0∧v.K=0∧v.M=0
abbrev BS12_3(v:CVec):Prop:=v.A=0∧v.C=1∧v.E=0∧v.H=1∧v.K=0∧v.M=0
abbrev BS12_4(v:CVec):Prop:=v.A=0∧v.C=1∧v.E=0∧v.H=0∧v.K=1∧v.M=0
abbrev BS12_5(v:CVec):Prop:=v.A=0∧v.C=0∧v.E=1∧v.H=1∧v.K=0∧v.M=0
abbrev BS12_6(v:CVec):Prop:=v.A=0∧v.C=0∧v.E=1∧v.H=0∧v.K=1∧v.M=0
abbrev BS12_7(v:CVec):Prop:=v.A=0∧v.C=0∧v.E=0∧v.H=1∧v.K=1∧v.M=0
abbrev BS12_8(v:CVec):Prop:=v.A=1∧v.C=0∧v.E=0∧v.H=0∧v.K=1∧v.M=0
abbrev BS12_9(v:CVec):Prop:=v.A=1∧v.C=0∧v.E=0∧v.H=1∧v.K=0∧v.M=0
abbrev BS12_10(v:CVec):Prop:=v.A=1∧v.C=0∧v.E=1∧v.H=0∧v.I=0∧v.K=0∧v.M=0
abbrev BS12_11(v:CVec):Prop:=v.A=1∧v.C=1∧v.E=0∧v.F=0∧v.H=0∧v.I=0∧v.K=0∧v.M=0
def BAny12(v:CVec):Prop:=BS12_0 v∨BS12_1 v∨BS12_2 v∨BS12_3 v∨BS12_4 v∨BS12_5 v∨BS12_6 v∨BS12_7 v∨BS12_8 v∨BS12_9 v∨BS12_10 v∨BS12_11 v
lemma b0{v w:CV}(m:N0 v w)(g:v.A+v.M+v.K=0∧1≤v.B∧1≤v.I∧v.R≤1∧v.U+v.V≤0:=by omega):w.E=v.U+v.V+1∧w.F+1=v.Q∧w.K=v.R∧w.A+w.B+w.C+w.D+w.H+w.I+w.M=0:=by exact JZ 0 1 7 [h,u,l,l,d,e] m
abbrev R1(v w:CV):Prop:=v.A+v.M+v.K+v.E+v.F=0∧1≤v.B∧1≤v.I∧v.R≤1∧1≤v.U+v.V∧w.D=v.U+v.V∧w.E=1∧w.F+1=v.Q∧w.K=v.R∧w.A+w.B+w.C+w.H+w.I+w.M=0
lemma b1{v w:CV}(m:N0 v w)(g:v.A+v.M+v.K+v.E+v.F=0∧1≤v.B∧1≤v.I∧v.R≤1∧1≤v.U+v.V:=by omega):R1 v w:=by exact ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.1,g.2.2.2.2,JZ 0 1 7 [h,u,l,l,d,u,e] m⟩
lemma b2{v w:CV}(m:N0 v w)(g:v.A+v.M+v.K=0∧1≤v.B∧1≤v.I∧v.R≤1∧1≤v.V:=by omega):w.B=v.V∧w.D=v.U∧w.E=1∧w.F+1=v.Q∧w.K=v.R∧w.A+w.C+w.H+w.I+w.M=0:=by exact JZ 0 1 7 [h,u,l,l,d,u,u,l,e] m
abbrev R3(v w:CV):Prop:=v.A+v.M+v.K=0∧1≤v.I∧2≤v.R∧v.U+v.V≤0∧w.E=v.U+v.V+1∧w.F+1=v.Q∧w.I+1=v.R∧w.K=1∧w.A+w.B+w.C+w.D+w.H+w.M=0
lemma b3{v w:CV}(m:N0 v w)(g:v.A+v.M+v.K=0∧1≤v.I∧2≤v.R∧v.U+v.V≤0:=by omega):R3 v w:=by exact ⟨g.1,g.2.1,g.2.2.1,g.2.2.2,JZ 0 1 7 [h,d,u,l,d,e] m⟩
abbrev R4(v w:CV):Prop:=v.A+v.M+v.K+v.E+v.F=0∧1≤v.I∧2≤v.R∧1≤v.U+v.V∧w.D=v.U+v.V∧w.E=1∧w.F+1=v.Q∧w.I+1=v.R∧w.K=1∧w.A+w.B+w.C+w.H+w.M=0
lemma b4{v w:CV}(m:N0 v w)(g:v.A+v.M+v.K+v.E+v.F=0∧1≤v.I∧2≤v.R∧1≤v.U+v.V:=by omega):R4 v w:=by exact ⟨g.1,g.2.1,g.2.2.1,g.2.2.2,JZ 0 1 7 [h,d,u,l,d,u,e] m⟩
lemma b5{v w:CV}(m:N0 v w)(g:v.A+v.M+v.K=0∧1≤v.I∧2≤v.R∧1≤v.V:=by omega):w.B=v.V∧w.D=v.U∧w.E=1∧w.F+1=v.Q∧w.I+1=v.R∧w.K=1∧w.A+w.C+w.H+w.M=0:=by exact JZ 0 1 7 [h,d,u,l,d,u,u,l,e] m
lemma b6{v w:CV}(m:N0 v w)(g:v.A+v.M+v.H+v.I+v.K+v.C=0∧1≤v.B∧1≤v.F∧v.R≤1):w.A=v.Q+1∧w.B+1=v.V∧w.D=v.U∧w.K=v.R∧w.C+w.E+w.F+w.H+w.I+w.M=0:=by exact JZ 0 1 5 [h,u,h,l,l,l,u,l,d,e] m
lemma b7{v w:CV}(m:N0 v w)(g:v.A+v.M+v.H+v.I+v.K+v.C=0∧1≤v.F∧2≤v.R):w.A=v.Q+1∧w.B+1=v.V∧w.D=v.U∧w.K=1∧w.C+w.E+w.F+w.H+w.M=0:=by exact JZ 0 1 5 [h,d,u,h,l,l,u,l,d,e] m
lemma b8{v w:CV}(m:N0 v w)(g:v.A+v.M+v.E+v.F+v.H+v.I+v.K+v.C=0∧1≤v.B∧1≤v.D∧v.R≤1∧v.U+v.V≤1):w.E=v.Q+v.U+v.V∧w.K=v.R∧w.A+w.B+w.C+w.D+w.F+w.H+w.I+w.M=0:=by exact JZ 0 1 3 [h,u,l,l,l,e] m
lemma b9{v w:CV}(m:N0 v w)(g:v.A+v.M+v.E+v.F+v.H+v.I+v.K+v.C=0∧1≤v.D∧2≤v.R∧v.U+v.V≤1):w.E=v.Q+v.U+v.V∧w.K=1∧w.A+w.B+w.C+w.D+w.F+w.H+w.M=0:=by exact JZ 0 1 3 [h,d,u,l,l,e] m
lemma ba{v w:CV}(m:N0 v w)(g:v.A+v.M+v.C+v.D+v.E+v.F+v.H+v.I+v.K=0∧2≤v.B:=by omega):w.I+1=v.R+v.Q+v.U+v.V∧w.M=1∧w.A+w.B+w.C+w.D+w.E+w.F+w.H+w.K=0:=by exact JZ 0 1 1 [u,l,e] m
lemma bb{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.K=0∧1≤v.D∧1≤v.I∧v.R+v.V≤0:=by omega):w.D=v.R+v.U+v.V∧w.F=v.Q∧w.A+w.B+w.C+w.E+w.H+w.I+w.K+w.M=0:=by exact JZ 0 3 7 [h,h,l,l,u,l,e] m
lemma bc{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.K=0∧1≤v.D∧1≤v.I∧1≤v.R+v.V:=by omega):w.B=v.R+v.V∧w.D=v.U∧w.F=v.Q∧w.A+w.C+w.E+w.H+w.I+w.K+w.M=0:=by exact JZ 0 3 7 [h,h,l,l,u,l,u,l,e] m
lemma bd{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.H+v.I+v.K=0∧1≤v.D∧1≤v.F∧v.U≤v.Q+1:=by omega):w.A=v.R+v.Q+1∧w.B+1=v.V∧w.E=v.U∧w.C+w.D+w.F+w.H+w.I+w.K+w.M=0:=by exact JZ 0 3 5 [h,h,h,l,l,u,l,l,d,e] m
lemma be{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.H+v.I+v.K=0∧1≤v.F∧v.Q+2≤v.U:=by omega):w.A=v.R+v.Q+1∧w.B+1=v.V∧w.D+v.Q+1=v.U∧w.E=v.Q+1∧w.C+w.F+w.H+w.I+w.K+w.M=0:=by exact JZ 0 3 5 [h,h,h,l,l,d,u,l,d,e] m
lemma bf{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.E+v.F+v.H+v.I+v.K=0∧1≤v.D∧v.R+v.U+v.V≤1:=by omega):w.F=v.R+v.Q+v.U+v.V∧w.A+w.B+w.C+w.D+w.E+w.H+w.I+w.K+w.M=0:=by exact JZ 0 3 3 [h,h,l,l,e] m
lemma bg{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.E+v.F+v.H+v.I+v.K=0∧2≤v.R+v.U+v.V:=by omega):w.D+1=v.R+v.U+v.V∧w.F=v.Q+1∧w.A+w.B+w.C+w.E+w.H+w.I+w.K+w.M=0:=by exact JZ 0 3 3 [h,h,l,l,u,l,e] m
lemma bh{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.D+v.E+v.H+v.I+v.K=0∧1≤v.F:=by omega):w.B=v.R+v.Q+v.U+v.V∧w.A+w.C+w.D+w.E+w.F+w.H+w.I+w.K+w.M=0:=by exact JZ 0 5 5 [h,h,h,h,l,l,l,l,e] m
lemma bi{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.D+v.E+v.F+v.H+v.K=0∧1≤v.I:=by omega):w.D=v.R+v.U+v.V+1∧w.F+1=v.Q∧w.A+w.B+w.C+w.E+w.H+w.I+w.K+w.M=0:=by exact JZ 0 7 7 [h,h,l,l,u,l,e] m
lemma bj{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.D+v.I+v.H=0∧1≤v.E∧1≤v.K∧v.R≤1∧v.V≤v.U+1):w.C=v.Q+v.U+v.V:=by exact JZ 0 4 8 [h,l,l,u,h,h,l,e] m
lemma bk{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.I+v.K=0∧1≤v.C∧1≤v.H∧v.Q≤v.R+1∧v.U≤1∧v.R+v.V≤0):w.C=v.R+v.U+v.V∧w.H=v.Q∧w.A+w.B+w.D+w.E+w.F+w.I+w.K+w.M=0:=by exact JZ 0 2 6 [h,h,l,u,l,l,l,e] m
lemma bl{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.D+v.H=0∧1≤v.C∧1≤v.K∧1≤v.U+v.V):w.B=v.U+v.V∧w.F=v.Q∧w.I=v.R∧w.A+w.C+w.D+w.E+w.H+w.K+w.M=0:=by exact JZ 0 2 8 [h,l,u,l,u,h,l,l,e] m
lemma bm{v w:CV}(m:N0 v w)(g:v.A+v.M+v.K+v.D+v.H=0∧1≤v.B∧1≤v.I∧v.R≤1∧v.Q≤1∧1≤v.U+v.V):w.B=v.U+v.V∧w.E=v.Q∧w.K=v.R∧w.A+w.C+w.D+w.F+w.H+w.I+w.M=0:=by exact JZ 0 1 7 [h,u,l,l,l,u,h,l,e] m
lemma bn{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.I=0∧1≤v.D∧1≤v.K∧v.R+v.U≤v.Q+2∧1≤v.Q+v.V):w.B=v.Q+v.V∧w.E=v.U∧w.H=v.R∧w.A+w.C+w.D+w.F+w.I+w.K+w.M=0:=by exact JZ 0 3 8 [h,l,l,u,h,u,l,l,e] m
lemma bo{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.I=0∧1≤v.D∧1≤v.K∧v.R≤1∧v.Q+3≤v.R+v.U∧1≤v.Q+v.V):w.B=v.Q+v.V∧w.D+v.Q+2=v.R+v.U∧w.E+v.R=v.Q+2∧w.H=v.R∧w.A+w.C+w.F+w.I+w.K+w.M=0:=by exact JZ 0 3 8 [h,l,l,u,h,d,u,l,e] m
lemma bp{v w:CV}(m:N0 v w)(g:v.A+v.M+v.I+v.K+v.C=0∧1≤v.B∧1≤v.H∧v.R≤1∧v.U≤1∧1≤v.Q+v.V):w.B=v.Q+v.V∧w.C=v.U∧w.K=v.R∧w.A+w.D+w.E+w.F+w.H+w.I+w.M=0:=by exact JZ 0 1 6 [h,u,h,l,l,l,l,u,e] m
lemma bq{v w:CV}(m:N0 v w)(g:v.A+v.M+v.I+v.K+v.C=0∧1≤v.H∧2≤v.R∧v.U≤1∧1≤v.Q+v.V):w.B=v.Q+v.V∧w.C=v.U∧w.I+1=v.R∧w.K=1∧w.A+w.D+w.E+w.F+w.H+w.M=0:=by exact JZ 0 1 6 [h,d,u,h,l,l,l,u,e] m
lemma br{v w:CV}(m:N0 v w)(g:v.A+v.M=0∧1≤v.B∧1≤v.K∧v.R≤2∧1≤v.Q+v.U+v.V∧v.U+v.V≤0):w.F=v.Q+v.U+v.V∧w.H+1=v.R∧w.K=1∧w.A+w.B+w.C+w.D+w.E+w.I+w.M=0:=by exact JZ 0 1 8 [h,d,l,u,e] m
lemma bs{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.D+v.E+v.I=0∧1≤v.F∧1≤v.K∧v.R≤1∧v.V≤1):w.D=v.U:=by exact JZ 0 5 8 [h,l,l,u,h,l,u,h,l,e] m
lemma bt{v w:CV}(m:N0 v w)(g:v.A+v.M+v.I+v.K+v.C=0∧1≤v.B∧1≤v.H∧v.R≤1∧1≤v.Q+v.V):w.B=v.Q+v.V∧w.C=1∧w.D+1=v.U∧w.K=v.R∧w.A+w.E+w.F+w.H+w.I+w.M=0:=by exact JZ 0 1 6 [h,u,h,l,l,l,d,u,e] m
lemma bu{v w:CV}(m:N0 v w)(g:v.A+v.M+v.I+v.K+v.C=0∧1≤v.H∧2≤v.R∧1≤v.Q+v.V):w.B=v.Q+v.V∧w.C=1∧w.D+1=v.U∧w.I+1=v.R∧w.K=1∧w.A+w.E+w.F+w.H+w.M=0:=by exact JZ 0 1 6 [h,d,u,h,l,l,d,u,e] m
lemma bv{v w:CV}(m:N0 v w)(g:v.A+v.M+v.E+v.F=0∧1≤v.B∧1≤v.K∧v.R≤2∧1≤v.U+v.V):w.D=v.U+v.V∧w.F=v.Q∧w.H+1=v.R∧w.K=1∧w.A+w.B+w.C+w.E+w.I+w.M=0:=by exact JZ 0 1 8 [h,d,l,u,u,l,e] m
lemma bw{v w:CV}(m:N0 v w)(g:v.A+v.M+v.C+v.I=0∧1≤v.B∧1≤v.K∧1≤v.Q+v.V):w.B=v.Q+v.V∧w.D=v.U∧w.H=1∧w.I+2=v.R∧w.K=1∧w.A+w.C+w.E+w.F+w.M=0:=by exact JZ 0 1 8 [h,d,d,u,h,l,u,l,e] m
abbrev R41(v w:CV):Prop:=v.A+v.M+v.E+v.F=0∧1≤v.B∧1≤v.K∧1≤v.U+v.V∧w.D=v.U+v.V∧w.F=v.Q∧w.H=1∧w.I+2=v.R∧w.K=1∧w.A+w.B+w.C+w.E+w.M=0
lemma bx{v w:CV}(m:N0 v w)(g:v.A+v.M+v.E+v.F=0∧1≤v.B∧1≤v.K∧1≤v.U+v.V:=by omega):R41 v w:=by exact ⟨g.1,g.2.1,g.2.2.1,g.2.2.2,JZ 0 1 8 [h,d,d,u,u,l,e] m⟩
lemma bz{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.E+v.F=0∧1≤v.D∧1≤v.K∧v.R≤1∧3≤v.R+v.U):w.D+2=v.R+v.U+v.V∧w.E+v.R=2∧w.F=v.Q∧w.H=v.R∧w.A+w.B+w.C+w.I+w.K+w.M=0:=by exact JZ 0 3 8 [h,l,l,u,u,d,e] m
lemma bA{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C=0∧1≤v.D∧1≤v.K∧v.R≤1∧3≤v.R+v.U∧1≤v.V):w.B=v.V∧w.D+2=v.R+v.U∧w.E+v.R=2∧w.F=v.Q∧w.H=v.R∧w.A+w.C+w.I+w.K+w.M=0:=by exact JZ 0 3 8 [h,l,l,u,u,d,u,l,e] m
lemma bB{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.I+v.K=0∧1≤v.D∧1≤v.H∧1≤v.R+v.Q+v.V:=by omega):w.B=v.R+v.Q+v.V∧w.C+v.Q=1∧w.D+2=v.U∧w.E=v.Q+1∧w.A+w.F+w.H+w.I+w.K+w.M=0:=by exact JZ 0 3 6 [h,h,h,l,l,d,d,u,e] m
lemma bC{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.D+v.H=0∧1≤v.E∧1≤v.K∧v.R≤1∧v.V≤v.U+1):w.C=v.U+v.V:=by exact JZ 0 4 8 [h,l,l,u,u,h,l,e] m
lemma bD{v w:CV}(m:N0 v w)(g:v.A+v.M+v.D+v.H=0∧1≤v.B∧1≤v.K∧1≤v.U+v.V):w.B=v.U+v.V∧w.F=v.Q∧w.H=1∧w.I+2=v.R∧w.K=1∧w.A+w.C+w.D+w.E+w.M=0:=by exact JZ 0 1 8 [h,d,d,u,u,h,l,l,e] m
lemma bE{v w:CV}(m:N0 v w)(g:v.A+v.M=0∧1≤v.B∧1≤v.K∧v.R≤2∧1≤v.V):w.B=v.V∧w.D=v.U∧w.F=v.Q∧w.H+1=v.R∧w.K=1∧w.A+w.C+w.E+w.I+w.M=0:=by exact JZ 0 1 8 [h,d,l,u,u,l,u,l,e] m
lemma bF{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C=0∧1≤v.D∧1≤v.K∧v.R+v.U≤2∧1≤v.V):w.B=v.V∧w.E=v.U∧w.H=v.R∧w.A+w.C+w.D+w.I+w.K+w.M=0:=by exact JZ 0 3 8 [h,l,l,u,u,u,l,l,e] m
lemma bG{v w:CV}(m:N0 v w)(g:v.A+v.M=0∧1≤v.B∧1≤v.K∧1≤v.Q+v.U+v.V∧v.U+v.V≤0:=by omega):w.F=v.Q+v.U+v.V∧w.H=1∧w.I+2=v.R∧w.K=1∧w.A+w.B+w.C+w.D+w.E+w.M=0:=by exact JZ 0 1 8 [h,d,d,u,e] m
lemma bH{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.D+v.E=0∧1≤v.K∧v.R≤1∧2≤v.V):w.B+1=v.V:=by exact JZ 0 5 8 [h,l,l,u,u,l,u,l,u,e] m
abbrev R56(v w:CV):Prop:=v.A+v.M=0∧1≤v.B∧1≤v.K∧1≤v.V∧w.B=v.V∧w.D=v.U∧w.F=v.Q∧w.H=1∧w.I+2=v.R∧w.K=1∧w.A+w.C+w.E+w.M=0
lemma bI{v w:CV}(m:N0 v w)(g:v.A+v.M=0∧1≤v.B∧1≤v.K∧1≤v.V:=by omega):R56 v w:=by exact ⟨g.1,g.2.1,g.2.2.1,g.2.2.2,JZ 0 1 8 [h,d,d,u,u,l,u,l,e] m⟩
lemma bJ{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.H+v.I+v.K=0∧1≤v.F∧v.Q+2≤v.U∧v.V≤1):w.A=v.R+v.Q+v.V:=by exact JZ 0 3 5 [h,h,h,l,l,d,u,l,l,e] m
lemma bK{v w:CV}(m:N0 v w)(g:v.A=0∧v.M=1∧1≤v.B∧v.Q+v.U+v.V≤0:=by omega):w.I=v.R+v.Q+v.U+v.V∧w.M=1∧w.A+w.B+w.C+w.D+w.E+w.F+w.H+w.K=0:=by exact JZ 0 1 9 [u,l,e] m
lemma bL{v w:CV}(m:N0 v w)(g:v.A=0∧v.M=1∧1≤v.B∧1≤v.Q+v.U+v.V∧v.U+v.V≤0:=by omega):w.F=v.Q+v.U+v.V∧w.I=v.R∧w.M=1∧w.A+w.B+w.C+w.D+w.E+w.H+w.K=0:=by exact JZ 0 1 9 [u,l,u,l,e] m
abbrev R62(v w:CV):Prop:=v.A+v.E+v.F=0∧v.M=1∧1≤v.B∧1≤v.U+v.V∧w.D=v.U+v.V∧w.F=v.Q∧w.I=v.R∧w.M=1∧w.A+w.B+w.C+w.E+w.H+w.K=0
lemma bM{v w:CV}(m:N0 v w)(g:v.A+v.E+v.F=0∧v.M=1∧1≤v.B∧1≤v.U+v.V:=by omega):R62 v w:=by exact ⟨g.1,g.2.1,g.2.2.1,g.2.2.2,JZ 0 1 9 [u,l,u,l,u,l,e] m⟩
abbrev R63(v w:CV):Prop:=v.A=0∧v.M=1∧1≤v.B∧1≤v.V∧w.B=v.V∧w.D=v.U∧w.F=v.Q∧w.I=v.R∧w.M=1∧w.A+w.C+w.E+w.H+w.K=0
lemma bN{v w:CV}(m:N0 v w)(g:v.A=0∧v.M=1∧1≤v.B∧1≤v.V:=by omega):R63 v w:=by exact ⟨g.1,g.2.1,g.2.2.1,g.2.2.2,JZ 0 1 9 [u,l,u,l,u,l,u,l,e] m⟩
lemma bO{v w:CV}(m:N0 v w)(g:v.A+v.B+v.C+v.K=0∧v.M=1∧1≤v.D∧v.U≤1∧1≤v.R+v.V):w.B=v.R+v.V∧w.E=v.U∧w.F=v.Q∧w.K=1∧w.A+w.C+w.D+w.H+w.I+w.M=0:=by exact JZ 0 3 9 [l,u,h,l,u,u,l,l,e] m
abbrev R66(v w:CV):Prop:=w.D+1=v.R+v.U+v.V∧w.E=1∧w.F=v.Q∧w.K=1∧w.A+w.B+w.C+w.H+w.I+w.M=0
lemma bP{v w:CV}(m:N0 v w)(g:v.A+v.B+v.C+v.K=0∧v.M=1∧1≤v.D∧2≤v.U∧v.R+v.V≤0):R66 v w:=by unfold R66;exact JZ 0 3 9 [l,u,h,l,u,d,e] m
lemma bQ{v w:CV}(m:N0 v w)(g:v.A+v.B+v.C+v.K=0∧v.M=1∧1≤v.D∧2≤v.U∧1≤v.R+v.V):w.B=v.R+v.V∧w.D+1=v.U∧w.E=1∧w.F=v.Q∧w.K=1∧w.A+w.C+w.H+w.I+w.M=0:=by exact JZ 0 3 9 [l,u,h,l,u,d,u,l,e] m
lemma bR{v w:CV}(m:N0 v w)(g:v.A+v.B+v.C+v.D+v.E+v.K+v.H=0∧v.M=1∧2≤v.V):w.A=v.R+v.U+1:=by exact JZ 0 5 9 [l,u,h,l,u,h,l,l,u,e] m
lemma bS{v w:CV}(m:N0 v w)(g:v.A+v.B+v.C+v.D+v.E+v.F+v.H+v.I+v.K=0∧v.M=1:=by omega):w.I=v.R+v.Q+v.U+v.V+1∧w.A+w.B+w.C+w.D+w.E+w.F+w.H+w.K+w.M=0:=by exact JZ 0 9 9 [h,l,e] m
lemma bT{v w:CV}(m:N0 v w)(g:v.A+v.M+v.C+v.I+v.D+v.H=0∧1≤v.B∧1≤v.K∧1≤v.Q+v.U+v.V):w.B=v.Q+v.U+v.V∧w.H=1∧w.I+2=v.R∧w.K=1∧w.A+w.C+w.D+w.E+w.F+w.M=0:=by exact JZ 0 1 8 [h,d,d,u,h,h,l,l,e] m
lemma bU{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.I+v.K=0∧1≤v.D∧1≤v.H∧v.U≤2∧1≤v.R+v.Q+v.V):w.B=v.R+v.Q+v.V∧w.C+v.Q+1=v.U∧w.E=v.Q+1∧w.A+w.D+w.F+w.H+w.I+w.K+w.M=0:=by exact JZ 0 3 6 [h,h,h,l,l,d,l,u,e] m
lemma bV{v w:CV}(m:N0 v w)(g:v.A+v.M+v.H+v.I+v.K=0∧1≤v.B∧1≤v.F∧v.R≤1:=by omega):w.A=1∧w.B+1=v.V∧w.D=v.U∧w.F=v.Q∧w.K=v.R∧w.C+w.E+w.H+w.I+w.M=0:=by exact JZ 0 1 5 [h,u,l,l,u,l,u,l,d,e] m
lemma bW{v w:CV}(m:N0 v w)(g:v.A+v.M+v.H+v.I+v.K=0∧1≤v.F∧2≤v.R:=by omega):w.A=1∧w.B+1=v.V∧w.D=v.U∧w.F=v.Q∧w.I+1=v.R∧w.K=1∧w.C+w.E+w.H+w.M=0:=by exact JZ 0 1 5 [h,d,u,l,u,l,u,l,d,e] m
lemma bX{v w:CV}(m:N0 v w)(g:v.A+v.M+v.F+v.H+v.I+v.K=0∧1≤v.B∧1≤v.E∧v.R≤1∧v.V≤1:=by omega):w.C=v.V∧w.D=v.U∧w.F=v.Q∧w.K=v.R∧w.A+w.B+w.E+w.H+w.I+w.M=0:=by exact JZ 0 1 4 [h,u,l,l,u,l,d,e] m
lemma bY{v w:CV}(m:N0 v w)(g:v.A+v.M+v.F+v.H+v.I+v.K=0∧1≤v.E∧2≤v.R∧v.V≤1:=by omega):w.C=v.V∧w.D=v.U∧w.F=v.Q∧w.I+1=v.R∧w.K=1∧w.A+w.B+w.E+w.H+w.M=0:=by exact JZ 0 1 4 [h,d,u,l,u,l,d,e] m
abbrev R78(v w:CV):Prop:=v.A+v.M+v.B+v.K=0∧1≤v.C∧1≤v.I∧1≤v.R+v.V∧w.B=v.R+v.V∧w.D=v.U∧w.E+v.R=1∧w.F+2=v.Q∧w.H=v.R+1∧w.A+w.C+w.I+w.K+w.M=0
lemma bZ{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.K=0∧1≤v.C∧1≤v.I∧1≤v.R+v.V:=by omega):R78 v w:=by exact ⟨g.1,g.2.1,g.2.2.1,g.2.2.2,JZ 0 2 7 [h,h,l,d,d,u,u,l,e] m⟩
lemma da{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.H+v.I+v.K=0∧1≤v.C∧1≤v.F∧v.Q≤v.R+1:=by omega):w.A=v.R+1∧w.B+1=v.V∧w.D=v.U∧w.H=v.Q∧w.C+w.E+w.F+w.I+w.K+w.M=0:=by exact JZ 0 2 5 [h,h,l,u,l,l,u,l,d,e] m
lemma db{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.F+v.H+v.I+v.K=0∧1≤v.C∧1≤v.E∧v.Q≤v.R+1∧v.R+v.V≤1:=by omega):w.C=v.R+v.V∧w.D=v.U∧w.H=v.Q∧w.A+w.B+w.E+w.F+w.I+w.K+w.M=0:=by exact JZ 0 2 4 [h,h,l,u,l,l,d,e] m
lemma dc{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B=0∧1≤v.C∧1≤v.K∧1≤v.V:=by omega):w.B=v.V∧w.D=v.U∧w.F=v.Q∧w.I=v.R∧w.A+w.C+w.E+w.H+w.K+w.M=0:=by exact JZ 0 2 8 [h,l,u,l,u,l,u,l,e] m
lemma dd{v w:CV}(m:N0 v w)(g:v.A+v.M+v.K=0∧1≤v.B∧1≤v.I∧v.R≤1∧v.Q≤1∧1≤v.V):w.B=v.V∧w.D=v.U∧w.E=v.Q∧w.K=v.R∧w.A+w.C+w.F+w.H+w.I+w.M=0:=by exact JZ 0 1 7 [h,u,l,l,l,u,u,l,e] m
lemma de{v w:CV}(m:N0 v w)(g:v.A+v.M+v.C+v.I=0∧1≤v.B∧1≤v.K∧v.R≤2∧1≤v.Q+v.V):w.B=v.Q+v.V∧w.D=v.U∧w.H+1=v.R∧w.K=1∧w.A+w.C+w.E+w.F+w.I+w.M=0:=by exact JZ 0 1 8 [h,d,l,u,h,l,u,l,e] m
lemma df{v w:CV}(m:N0 v w)(g:v.A+v.M+v.C+v.I=0∧1≤v.B∧1≤v.K∧v.R≤2∧1≤v.Q+v.U+v.V∧v.Q+v.V≤0):w.D=v.Q+v.U+v.V∧w.H+1=v.R∧w.K=1∧w.A+w.B+w.C+w.E+w.F+w.I+w.M=0:=by exact JZ 0 1 8 [h,d,l,u,h,l,e] m
lemma dg{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.I+v.K=0∧1≤v.C∧1≤v.H∧v.Q≤v.R+1∧v.R+v.V≤0:=by omega):w.C=v.R+v.V+1∧w.D+1=v.U∧w.H=v.Q∧w.A+w.B+w.E+w.F+w.I+w.K+w.M=0:=by exact JZ 0 2 6 [h,h,l,u,l,l,d,e] m
lemma di{v w:CV}(m:N0 v w)(g:v.A+v.M+v.I+v.K+v.E+v.F=0∧1≤v.B∧1≤v.H∧v.R≤1:=by omega):w.C=v.V+1∧w.D+1=v.U∧w.F=v.Q∧w.K=v.R∧w.A+w.B+w.E+w.H+w.I+w.M=0:=by exact JZ 0 1 6 [h,u,l,l,u,l,d,e] m
lemma dj{v w:CV}(m:N0 v w)(g:v.A+v.M+v.I+v.K=0∧1≤v.B∧1≤v.H∧v.R≤1∧1≤v.V:=by omega):w.B=v.V∧w.C=1∧w.D+1=v.U∧w.F=v.Q∧w.K=v.R∧w.A+w.E+w.H+w.I+w.M=0:=by exact JZ 0 1 6 [h,u,l,l,u,l,d,u,e] m
lemma dk{v w:CV}(m:N0 v w)(g:v.A+v.M+v.I+v.K+v.E+v.F=0∧1≤v.H∧2≤v.R:=by omega):w.C=v.V+1∧w.D+1=v.U∧w.F=v.Q∧w.I+1=v.R∧w.K=1∧w.A+w.B+w.E+w.H+w.M=0:=by exact JZ 0 1 6 [h,d,u,l,u,l,d,e] m
lemma dn{v w:CV}(m:N0 v w)(g:v.A+v.M+v.I+v.K=0∧1≤v.H∧2≤v.R∧1≤v.V:=by omega):w.B=v.V∧w.C=1∧w.D+1=v.U∧w.F=v.Q∧w.I+1=v.R∧w.K=1∧w.A+w.E+w.H+w.M=0:=by exact JZ 0 1 6 [h,d,u,l,u,l,d,u,e] m
lemma dp{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.K=0∧1≤v.C∧1≤v.I∧1≤v.R+v.U+v.V∧v.R+v.V≤0:=by omega):w.D=v.R+v.U+v.V∧w.E+v.R=1∧w.F+2=v.Q∧w.H=v.R+1∧w.A+w.B+w.C+w.I+w.K+w.M=0:=by exact JZ 0 2 7 [h,h,l,d,d,u,e] m
lemma dq{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.I+v.K=0∧1≤v.C∧1≤v.H∧v.Q≤v.R+1∧1≤v.R+v.V:=by omega):w.B=v.R+v.V∧w.C=1∧w.D+1=v.U∧w.H=v.Q∧w.A+w.E+w.F+w.I+w.K+w.M=0:=by exact JZ 0 2 6 [h,h,l,u,l,l,d,u,e] m
lemma dr{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.I=0∧1≤v.D∧1≤v.K∧v.R≤1∧v.Q+3≤v.R+v.U∧v.Q+v.V≤0):w.D+2=v.R+v.U+v.V∧w.E+v.R=v.Q+2∧w.H=v.R∧w.A+w.B+w.C+w.F+w.I+w.K+w.M=0:=by exact JZ 0 3 8 [h,l,l,u,h,d,e] m
lemma ds{v w:CV}(m:N0 v w)(g:v.A+v.M+v.C+v.I=0∧1≤v.B∧1≤v.K∧1≤v.Q+v.U+v.V∧v.Q+v.V≤0):w.D=v.Q+v.U+v.V∧w.H=1∧w.I+2=v.R∧w.K=1∧w.A+w.B+w.C+w.E+w.F+w.M=0:=by exact JZ 0 1 8 [h,d,d,u,h,l,e] m
lemma dt{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B=0∧1≤v.C∧1≤v.K∧v.U+v.V≤0:=by omega):w.F=v.Q+v.U+v.V∧w.I=v.R∧w.A+w.B+w.C+w.D+w.E+w.H+w.K+w.M=0:=by exact JZ 0 2 8 [h,l,u,l,e] m
lemma du{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.E+v.F=0∧1≤v.C∧1≤v.K∧1≤v.U+v.V:=by omega):w.D=v.U+v.V∧w.F=v.Q∧w.I=v.R∧w.A+w.B+w.C+w.E+w.H+w.K+w.M=0:=by exact JZ 0 2 8 [h,l,u,l,u,l,e] m
lemma dv{v w:CV}(m:N0 v w)(g:v.A+v.M+v.H+v.I+v.K+v.C=0∧1≤v.B∧1≤v.F∧v.R≤1∧v.V≤1):w.D=v.U:=by exact JZ 0 1 5 [h,u,h,l,l,l,u,l,l,e] m
lemma dw{v w:CV}(m:N0 v w)(g:v.A+v.M+v.K=0∧1≤v.I∧2≤v.R∧v.Q≤1∧1≤v.V):w.B=v.V∧w.E=v.Q∧w.K=1∧w.A+w.C+w.F+w.H+w.M=0:=by exact JZ 0 1 7 [h,d,u,l,l,u,u,l,e] m
lemma dy{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.D+v.K=0∧1≤v.E∧1≤v.I∧v.V≤1:=by omega):w.C=v.R+v.V∧w.D=v.U∧w.E=1∧w.F+1=v.Q∧w.A+w.B+w.H+w.I+w.K+w.M=0:=by exact JZ 0 4 7 [h,h,l,l,d,u,u,e] m
lemma dz{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.D+v.K=0∧1≤v.E∧1≤v.I∧2≤v.V:=by omega):w.B+1=v.R+v.V∧w.C=1∧w.D=v.U∧w.E=1∧w.F+1=v.Q∧w.A+w.H+w.I+w.K+w.M=0:=by exact JZ 0 4 7 [h,h,l,l,d,u,u,d,e] m
lemma dA{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.D+v.I+v.K=0∧1≤v.E∧1≤v.H:=by omega):w.B=v.R+v.Q+v.V∧w.D=v.U∧w.A+w.C+w.E+w.F+w.H+w.I+w.K+w.M=0:=by exact JZ 0 4 6 [h,h,h,l,l,l,u,l,e] m
lemma dB{v w:CV}(m:N0 v w)(g:v.A+v.M+v.C+v.I+v.D+v.H=0∧1≤v.B∧1≤v.K∧v.R≤2∧1≤v.Q+v.U+v.V):w.B=v.Q+v.U+v.V∧w.H+1=v.R∧w.K=1∧w.A+w.C+w.D+w.E+w.F+w.I+w.M=0:=by exact JZ 0 1 8 [h,d,l,u,h,h,l,l,e] m
abbrev R107(v w:CV):Prop:=w.A=1∧w.B+2=v.V∧w.C=2∧w.D+2=v.U∧w.E=2∧w.H=3∧w.K=1∧w.M=1
lemma dC{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧2≤v.Q∧2≤v.U∧2≤v.V):R107 v w:=by unfold R107;exact JZ 0 1 8 [d,u,d,u,d,u,d,u,d,e] m
lemma dD{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧2≤v.Q∧2≤v.U∧v.V≤1∧2≤2*v.V):w.B=1∧w.C=v.V∧w.D+2=v.U∧w.E=2∧w.F+2=v.Q∧w.H=3∧w.M=1∧w.A=0:=by exact JZ 0 1 8 [d,u,d,u,d,u,d,d,e] m
abbrev R109(v w:CV):Prop:=3≤v.R∧2*v.V≤1∧w.A+v.V=1∧w.B=v.V∧w.C=v.V∧w.D+2=v.U∧w.E=2∧w.H=3∧w.I+3=v.R∧w.K=1∧w.M=1
lemma dE{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧2≤v.Q∧2≤v.U∧2*v.V≤1):R109 v w:=by exact ⟨g.2.2.2.2.1,g.2.2.2.2.2.2.2,JZ 0 1 8 [d,u,d,u,d,u,d,d,d,e] m⟩
abbrev R110(v w:CV):Prop:=3≤v.R∧v.U≤1∧w.A=1∧w.B+2=v.V∧w.C=v.U∧w.D+v.U=2∧w.E=v.U∧w.F+2=v.Q∧w.H=3∧w.I+3=v.R∧w.K=1∧w.M=1
lemma dF{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧2≤v.Q∧v.U≤1∧2≤v.V):R110 v w:=by exact ⟨g.2.2.2.2.1,g.2.2.2.2.2.2.1,JZ 0 1 8 [d,u,d,u,d,d,u,u,d,e] m⟩
lemma dG{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧2≤v.Q∧v.U≤1∧2≤v.U+v.V∧v.V≤1):w.B=1∧w.D+v.U=2∧w.E=v.U∧w.H=3∧w.M=1∧w.A=0:=by exact JZ 0 1 8 [d,u,d,u,d,d,u,d,e] m
abbrev R112(v w:CV):Prop:=v.U+v.V≤1∧2≤v.U+2*v.V∧w.C=1∧w.D=v.V∧w.F+2=v.Q∧w.H=3∧w.K=1∧w.M=1∧w.A+w.B=0
lemma dH{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧2≤v.Q∧v.U+v.V≤1∧2≤v.U+2*v.V):R112 v w:=by exact ⟨g.2.2.2.2.2.2.1,g.2.2.2.2.2.2.2,JZ 0 1 8 [d,u,d,u,d,d,d,e] m⟩
lemma dI{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧2≤v.Q∧v.U+2*v.V≤1∧2≤2*v.U+2*v.V):w.B+v.V=1∧w.E=v.U∧w.H=3∧w.M=1∧w.A=0:=by exact JZ 0 1 8 [d,u,d,u,d,d,d,d,e] m
abbrev R114(v w:CV):Prop:=3≤v.R∧2*v.U+2*v.V≤1∧w.A+v.U+v.V=1∧w.B=v.U∧w.C=v.V∧w.D=v.V∧w.E=v.U∧w.H=3∧w.I+3=v.R∧w.K=1∧w.M=1
lemma dJ{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧2≤v.Q∧2*v.U+2*v.V≤1):R114 v w:=by exact ⟨g.2.2.2.2.1,g.2.2.2.2.2.2,JZ 0 1 8 [d,u,d,u,d,d,d,d,d,e] m⟩
abbrev R115(v w:CV):Prop:=2≤v.V∧w.A=1∧w.B+2=v.V∧w.C=2∧w.D+2=v.U∧w.E=v.Q∧w.F+v.Q=2∧w.H=v.Q+1∧w.I+3=v.R∧w.K=1∧w.M=1
lemma dK{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧v.Q≤1∧2≤v.U∧2≤v.V):R115 v w:=by exact ⟨g.2.2.2.2.2.2.2,JZ 0 1 8 [d,u,d,d,u,u,d,u,d,e] m⟩
lemma dL{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧v.Q≤1∧2≤v.U∧v.V≤1∧2≤2*v.V):w.B=1∧w.C=v.V∧w.D+2=v.U∧w.E=v.Q∧w.F+v.Q=2∧w.H=v.Q+1∧w.K=1∧w.M=1∧w.A=0:=by exact JZ 0 1 8 [d,u,d,d,u,u,d,d,e] m
abbrev R117(v w:CV):Prop:=3≤v.R∧v.Q≤1∧2*v.V≤1∧w.A+v.V=1∧w.B=v.V∧w.C=v.V∧w.D+2=v.U∧w.E=v.Q∧w.F+v.Q=2∧w.H=v.Q+1∧w.I+3=v.R∧w.K=1∧w.M=1
lemma dM{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧v.Q≤1∧2≤v.U∧2*v.V≤1):R117 v w:=by exact ⟨g.2.2.2.2.1,g.2.2.2.2.2.1,g.2.2.2.2.2.2.2,JZ 0 1 8 [d,u,d,d,u,u,d,d,d,e] m⟩
abbrev R118(v w:CV):Prop:=v.Q≤1∧2≤v.Q+v.U∧v.U≤1∧w.A=1∧w.C=v.U∧w.D+v.U=2∧w.E+2=v.Q+v.U∧w.F+v.Q=2∧w.H=v.Q+1∧w.I+3=v.R∧w.K=1∧w.M=1
lemma dN{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧v.Q≤1∧2≤v.Q+v.U∧v.U≤1∧2≤v.V):R118 v w:=by exact ⟨g.2.2.2.2.2.1,g.2.2.2.2.2.2.1,g.2.2.2.2.2.2.2.1,JZ 0 1 8 [d,u,d,d,u,d,u,u,d,e] m⟩
lemma dO{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧v.Q≤1∧2≤v.Q+v.U∧v.U≤1∧2≤v.U+v.V∧v.V≤1):w.B=1∧w.D+v.U=2∧w.E+2=v.Q+v.U∧w.F+v.Q=2∧w.H=v.Q+1∧w.M=1∧w.A=0:=by exact JZ 0 1 8 [d,u,d,d,u,d,u,d,e] m
lemma dP{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧v.Q≤1∧2≤v.Q+v.U∧v.U+v.V≤1):w.B=1∧w.E+2=v.Q+v.U∧w.F+v.Q=2∧w.H=v.Q+1∧w.M=1∧w.A+w.C=0:=by exact JZ 0 1 8 [d,u,d,d,u,d,d,l,e] m
abbrev R121(v w:CV):Prop:=3≤v.R∧v.Q+v.U≤1∧w.A=1∧w.B+2=v.V∧w.C=v.U∧w.D=v.Q∧w.E+v.Q+v.U=2∧w.F=v.U∧w.H=v.Q+1∧w.I+3=v.R∧w.K=1∧w.M=1
lemma dQ{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧v.Q+v.U≤1∧2≤v.V):R121 v w:=by exact ⟨g.2.2.2.2.1,g.2.2.2.2.2.1,JZ 0 1 8 [d,u,d,d,d,u,u,u,d,e] m⟩
lemma dR{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧v.Q+v.U≤1∧2≤v.U+v.V∧v.V≤1):w.B=1∧w.C+2=v.U+v.V∧w.D=v.Q∧w.E+v.Q+v.U=2∧w.F=v.U∧w.H=v.Q+1∧w.I+3=v.R∧w.M=1∧w.A=0:=by exact JZ 0 1 8 [d,u,d,d,d,u,u,d,e] m
lemma dS{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧v.Q+v.U≤1∧2≤v.Q+v.U+v.V∧v.U+v.V≤1):w.C=1∧w.E+v.Q+v.U=2∧w.F=v.U∧w.H=v.Q+1∧w.K=1∧w.M=1∧w.A+w.B=0:=by exact JZ 0 1 8 [d,u,d,d,d,u,d,e] m
lemma dT{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧v.Q+v.U+v.V≤1∧2≤v.Q+v.U+2*v.V):w.D=1∧w.E=v.V∧w.F=v.U∧w.H=v.Q+1∧w.K=1∧w.M=1∧w.A+w.B+w.C=0:=by exact JZ 0 1 8 [d,u,d,d,d,d,e] m
lemma dU{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧v.Q+v.U+2*v.V≤1∧2≤v.Q+2*v.U+2*v.V):w.C+v.V=1∧w.E=v.V∧w.F=v.U∧w.H=v.Q+1∧w.K=1∧w.M=1∧w.A+w.B=0:=by exact JZ 0 1 8 [d,u,d,d,d,d,d,e] m
lemma dV{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧v.Q+2*v.U+2*v.V≤1∧2≤2*v.Q+2*v.U+2*v.V):w.B+v.U+v.V=1∧w.C=v.U∧w.D=v.V∧w.E=v.V∧w.F=v.U∧w.H=v.Q+1∧w.I+3=v.R∧w.K=1∧w.M=1∧w.A=0:=by exact JZ 0 1 8 [d,u,d,d,d,d,d,d,e] m
abbrev R127(v w:CV):Prop:=2*v.Q+2*v.U+2*v.V≤1∧w.A+v.Q+v.U+v.V=1∧w.B=v.Q∧w.C=v.U∧w.D=v.V∧w.E=v.V∧w.F=v.U∧w.H=v.Q+1∧w.I+3=v.R∧w.K=1∧w.M=1
lemma dW{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧2*v.Q+2*v.U+2*v.V≤1):R127 v w:=by exact ⟨g.2.2.2.2.2,JZ 0 1 8 [d,u,d,d,d,d,d,d,d,e] m⟩
abbrev R128(v w:CV):Prop:=1≤v.B∧v.R≤2∧w.A=1∧w.B+2=v.V∧w.C=2∧w.E=2∧w.H=v.R∧w.I+v.R=3∧w.K+2=v.R∧w.M=1
lemma dX{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧2≤v.Q∧2≤v.U∧2≤v.V):R128 v w:=by exact ⟨g.2.2.1,g.2.2.2.2.1,JZ 0 1 8 [d,d,u,u,d,u,d,u,d,e] m⟩
lemma dY{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧2≤v.Q∧2≤v.U∧v.V≤1∧2≤2*v.V):w.B=1∧w.C=v.V∧w.E=2∧w.F+2=v.Q∧w.I+v.R=3∧w.M=1∧w.A=0:=by exact JZ 0 1 8 [d,d,u,u,d,u,d,d,e] m
abbrev R130(v w:CV):Prop:=1≤v.B∧v.R≤2∧2*v.V≤1∧w.A+v.V=1∧w.B=v.V∧w.C=v.V∧w.D+2=v.U∧w.E=2∧w.H=v.R∧w.I+v.R=3∧w.K+2=v.R∧w.M=1
lemma dZ{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧2≤v.Q∧2≤v.U∧2*v.V≤1):R130 v w:=by exact ⟨g.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.2.2,JZ 0 1 8 [d,d,u,u,d,u,d,d,d,e] m⟩
abbrev R131(v w:CV):Prop:=1≤v.B∧v.R≤2∧v.U≤1∧w.A=1∧w.B+2=v.V∧w.C=v.U∧w.D+v.U=2∧w.E=v.U∧w.F+2=v.Q∧w.H=v.R∧w.I+v.R=3∧w.K+2=v.R∧w.M=1
lemma ea{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧2≤v.Q∧v.U≤1∧2≤v.V):R131 v w:=by exact ⟨g.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.2.1,JZ 0 1 8 [d,d,u,u,d,d,u,u,d,e] m⟩
lemma eb{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧2≤v.Q∧v.U≤1∧2≤v.U+v.V∧v.V≤1):w.B=1∧w.E=v.U∧w.H=v.R∧w.I+v.R=3∧w.M=1∧w.A=0:=by exact JZ 0 1 8 [d,d,u,u,d,d,u,d,e] m
lemma ec{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧2≤v.Q∧v.U+v.V≤1∧2≤v.U+2*v.V):w.C=1∧w.D=v.V∧w.F+2=v.Q∧w.H=v.R∧w.I+v.R=3∧w.K+2=v.R∧w.M=1∧w.A+w.B=0:=by exact JZ 0 1 8 [d,d,u,u,d,d,d,e] m
lemma ed{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧2≤v.Q∧v.U+2*v.V≤1∧2≤2*v.U+2*v.V):w.B+v.V=1∧w.E=v.U∧w.H=v.R∧w.I+v.R=3∧w.M=1∧w.A=0:=by exact JZ 0 1 8 [d,d,u,u,d,d,d,d,e] m
abbrev R135(v w:CV):Prop:=1≤v.B∧v.R≤2∧2*v.U+2*v.V≤1∧w.A+v.U+v.V=1∧w.B=v.U∧w.C=v.V∧w.D=v.V∧w.E=v.U∧w.H=v.R∧w.I+v.R=3∧w.K+2=v.R∧w.M=1
lemma ee{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧2≤v.Q∧2*v.U+2*v.V≤1):R135 v w:=by exact ⟨g.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.2,JZ 0 1 8 [d,d,u,u,d,d,d,d,d,e] m⟩
abbrev R136(v w:CV):Prop:=1≤v.B∧v.R≤2∧w.A=1∧w.C=2∧w.D+2=v.U∧w.E=v.Q∧w.F+v.Q=2∧w.I+v.R=3∧w.K+2=v.R∧w.M=1
lemma ef{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧v.Q≤1∧2≤v.U∧2≤v.V):R136 v w:=by exact ⟨g.2.2.1,g.2.2.2.2.1,JZ 0 1 8 [d,d,u,d,u,u,d,u,d,e] m⟩
lemma eg{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧v.Q≤1∧2≤v.U∧v.V≤1∧2≤2*v.V):w.B=1∧w.C=v.V∧w.E=v.Q∧w.F+v.Q=2∧w.M=1∧w.A=0:=by exact JZ 0 1 8 [d,d,u,d,u,u,d,d,e] m
abbrev R138(v w:CV):Prop:=1≤v.B∧v.R≤2∧v.Q≤1∧2*v.V≤1∧w.A+v.V=1∧w.B=v.V∧w.C=v.V∧w.D+2=v.U∧w.E=v.Q∧w.F+v.Q=2∧w.H+2=v.R+v.Q∧w.I+v.R=3∧w.K+2=v.R∧w.M=1
lemma eh{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧v.Q≤1∧2≤v.U∧2*v.V≤1):R138 v w:=by exact ⟨g.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.1,g.2.2.2.2.2.2.2,JZ 0 1 8 [d,d,u,d,u,u,d,d,d,e] m⟩
lemma ei{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧v.Q≤1∧2≤v.Q+v.U∧v.U≤1∧2≤v.V):w.A=1∧w.C=v.U∧w.D+v.U=2∧w.E+2=v.Q+v.U∧w.F+v.Q=2∧w.H+2=v.R+v.Q∧w.I+v.R=3∧w.K+2=v.R∧w.M=1:=by exact JZ 0 1 8 [d,d,u,d,u,d,u,u,d,e] m
lemma ej{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧v.Q≤1∧2≤v.Q+v.U∧v.U≤1∧2≤v.U+v.V∧v.V≤1):w.B=1∧w.D+v.U=2∧w.F+v.Q=2∧w.H+2=v.R+v.Q∧w.I+v.R=3∧w.M=1∧w.A=0:=by exact JZ 0 1 8 [d,d,u,d,u,d,u,d,e] m
lemma ek{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧v.Q≤1∧2≤v.Q+v.U∧v.U+v.V≤1):w.B=1∧w.F+v.Q=2∧w.I+v.R=3∧w.M=1∧w.A+w.C=0:=by exact JZ 0 1 8 [d,d,u,d,u,d,d,l,e] m
abbrev R142(v w:CV):Prop:=1≤v.B∧v.R≤2∧v.Q+v.U≤1∧w.A=1∧w.C=v.U∧w.D=v.Q∧w.E+v.Q+v.U=2∧w.F=v.U∧w.H+2=v.R+v.Q∧w.I+v.R=3∧w.K+2=v.R∧w.M=1
lemma el{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧v.Q+v.U≤1∧2≤v.V):R142 v w:=by exact ⟨g.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.1,JZ 0 1 8 [d,d,u,d,d,u,u,u,d,e] m⟩
lemma em{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧v.Q+v.U≤1∧2≤v.U+v.V∧v.V≤1):w.B=1∧w.D=v.Q∧w.E+v.Q+v.U=2∧w.F=v.U∧w.H+2=v.R+v.Q∧w.I+v.R=3∧w.M=1∧w.A=0:=by exact JZ 0 1 8 [d,d,u,d,d,u,u,d,e] m
lemma en{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧v.Q+v.U≤1∧2≤v.Q+v.U+v.V∧v.U+v.V≤1):w.C=1∧w.E+v.Q+v.U=2∧w.F=v.U∧w.H+2=v.R+v.Q∧w.I+v.R=3∧w.K+2=v.R∧w.M=1∧w.A+w.B=0:=by exact JZ 0 1 8 [d,d,u,d,d,u,d,e] m
lemma eo{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧v.Q+v.U+v.V≤1∧2≤v.Q+v.U+2*v.V):w.D=1∧w.E=v.V∧w.F=v.U∧w.H+2=v.R+v.Q∧w.K+2=v.R∧w.M=1∧w.A+w.B+w.C=0:=by exact JZ 0 1 8 [d,d,u,d,d,d,e] m
lemma ep{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧v.Q+v.U+2*v.V≤1∧2≤v.Q+2*v.U+2*v.V):w.C+v.V=1∧w.D=v.V∧w.E=v.V∧w.F=v.U∧w.H+2=v.R+v.Q∧w.I+v.R=3∧w.K+2=v.R∧w.M=1∧w.A+w.B=0:=by exact JZ 0 1 8 [d,d,u,d,d,d,d,e] m
lemma er{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧v.Q+2*v.U+2*v.V≤1∧2≤2*v.Q+2*v.U+2*v.V):w.B+v.U+v.V=1∧w.C=v.U∧w.D=v.V∧w.E=v.V∧w.F=v.U∧w.H+2=v.R+v.Q∧w.I+v.R=3∧w.M=1∧w.A=0:=by exact JZ 0 1 8 [d,d,u,d,d,d,d,d,e] m
lemma es{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧2*v.Q+2*v.U+2*v.V≤1):w.A+v.Q+v.U+v.V=1∧w.B=v.Q∧w.C=v.U∧w.D=v.V∧w.E=v.V∧w.F=v.U∧w.H+2=v.R+v.Q∧w.I+v.R=3∧w.K+2=v.R∧w.M=1:=by exact JZ 0 1 8 [d,d,u,d,d,d,d,d,d,e] m
abbrev R149(v w:CV):Prop:=v.M+v.B+v.C=0∧w.A=v.R∧w.C=v.R+1∧w.D+v.R+1=v.U∧w.E=v.R∧w.H=v.R∧w.I=2∧w.K+w.M=0
lemma et{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C=0∧v.A=1∧1≤v.D∧1≤v.K∧v.R≤1∧v.R≤v.Q∧v.R+1≤v.U∧v.R+1≤v.V):R149 v w:=by exact ⟨g.1,JZ 0 3 8 [l,l,u,u,d,u,d,u,d,e] m⟩
lemma eu{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C=0∧v.A=1∧1≤v.D∧v.R≤1∧v.R≤v.Q∧v.R+1≤v.U∧v.V≤v.R∧v.R+1≤2*v.V):w.B=v.R∧w.E=v.R∧w.H=v.R∧w.I=2∧w.A+w.K+w.M=0:=by exact JZ 0 3 8 [l,l,u,u,d,u,d,d,e] m
abbrev R151(v w:CV):Prop:=v.M+v.B+v.C=0∧2*v.V≤v.R∧w.A+v.V=v.R∧w.B=v.V∧w.C=v.V∧w.D+v.R+1=v.U∧w.E=v.R∧w.H=v.R∧w.I=2∧w.K+w.M=0
lemma ev{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C=0∧v.A=1∧1≤v.D∧1≤v.K∧v.R≤1∧v.R≤v.Q∧v.R+1≤v.U∧2*v.V≤v.R):R151 v w:=by exact ⟨g.1,g.2.2.2.2.2.2.2,JZ 0 3 8 [l,l,u,u,d,u,d,d,d,e] m⟩
abbrev R152(v w:CV):Prop:=v.M+v.B+v.C=0∧1≤v.D∧v.U≤v.R∧w.A=v.R∧w.C=v.U∧w.D+v.U=v.R+1∧w.H=v.R∧w.I=2∧w.K+w.M=0
lemma ew{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C=0∧v.A=1∧1≤v.D∧v.R≤1∧v.R≤v.Q∧v.U≤v.R∧v.R+1≤v.V):R152 v w:=by exact ⟨g.1,g.2.2.1,g.2.2.2.2.2.1,JZ 0 3 8 [l,l,u,u,d,d,u,u,d,e] m⟩
lemma ex{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C=0∧v.A=1∧1≤v.D∧v.R≤1∧v.R≤v.Q∧v.U≤v.R∧v.R+1≤v.U+v.V∧v.V≤v.R):w.B=v.R∧w.D+v.U=v.R+1∧w.H=v.R∧w.I=2∧w.A+w.K+w.M=0:=by exact JZ 0 3 8 [l,l,u,u,d,d,u,d,e] m
lemma ey{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C=0∧v.A=1∧1≤v.D∧v.R≤1∧v.R≤v.Q∧v.U+v.V≤v.R):w.B=v.R∧w.D=v.V∧w.H=v.R∧w.I=2∧w.A+w.C+w.K+w.M=0:=by exact JZ 0 3 8 [l,l,u,u,d,d,d,l,e] m
abbrev R155(v w:CV):Prop:=v.M+v.B+v.C=0∧v.Q+1≤v.R∧w.A=v.R∧w.C+v.Q=v.R+1∧w.D+v.R+1=v.Q+v.U∧w.F+v.Q=v.R∧w.H=v.Q∧w.I=2∧w.E+w.K+w.M=0
lemma ez{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C=0∧v.A=1∧1≤v.D∧v.R≤1∧v.Q+1≤v.R∧v.R+1≤v.Q+v.U∧v.R+1≤v.Q+v.V):R155 v w:=by exact ⟨g.1,g.2.2.2.2.1,JZ 0 3 8 [l,l,u,d,u,h,d,u,d,e] m⟩
lemma eA{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C=0∧v.A=1∧1≤v.D∧v.R≤1∧v.R+1≤v.Q+v.U∧v.Q+v.V≤v.R∧v.R+1≤v.Q+2*v.V):w.B=v.R∧w.D+v.R+1=v.Q+v.U∧w.F+v.Q=v.R∧w.H=v.Q∧w.I=2∧w.A+w.E+w.K+w.M=0:=by exact JZ 0 3 8 [l,l,u,d,u,h,d,d,e] m
lemma eB{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C=0∧v.A=1∧1≤v.D∧v.R≤1∧v.Q+1≤v.R∧v.R+1≤v.Q+v.U∧v.Q+2*v.V≤v.R):w.A+v.V=v.R∧w.B=v.V∧w.C=v.V∧w.D+v.R+1=v.Q+v.U∧w.F+v.Q=v.R∧w.H=v.Q∧w.I=2∧w.E+w.K+w.M=0:=by exact JZ 0 3 8 [l,l,u,d,u,h,d,d,d,e] m
abbrev R158(v w:CV):Prop:=v.M+v.B+v.C=0∧1≤v.D∧v.Q+v.U≤v.R∧w.A=v.R∧w.C=v.U∧w.E+v.Q+v.U=v.R+1∧w.F+1=v.U∧w.H=v.Q∧w.I=2∧w.D+w.K+w.M=0
lemma eC{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C=0∧v.A=1∧1≤v.D∧v.R≤1∧v.Q+v.U≤v.R∧v.R+1≤v.Q+v.V):R158 v w:=by exact ⟨g.1,g.2.2.1,g.2.2.2.2.1,JZ 0 3 8 [l,l,u,d,d,u,h,u,d,e] m⟩
lemma eD{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C=0∧v.A=1∧1≤v.D∧v.R≤1∧v.Q+v.U≤v.R∧v.R+1≤v.Q+v.U+v.V∧v.Q+v.V≤v.R):w.B=v.R∧w.E+v.Q+v.U=v.R+1∧w.F+1=v.U∧w.H=v.Q∧w.I=2∧w.A+w.D+w.K+w.M=0:=by exact JZ 0 3 8 [l,l,u,d,d,u,h,d,e] m
lemma eE{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C=0∧v.A=1∧1≤v.D∧v.R≤1∧v.Q+v.U+v.V≤v.R):w.C=v.R∧w.E=v.V∧w.F+1=v.U∧w.H=v.Q∧w.I=2∧w.A+w.B+w.D+w.K+w.M=0:=by exact JZ 0 3 8 [l,l,u,d,d,d,l,e] m
lemma eF{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D+v.E+v.H=0∧v.A=1∧1≤v.F∧1≤v.K∧v.R≤1∧v.R+1≤v.Q∧v.U+v.V≤1):w.D=v.R+v.U+v.V∧w.H=v.R∧w.I=2∧w.A+w.B+w.C+w.E+w.K+w.M=0:=by exact JZ 0 5 8 [l,l,u,u,d,l,e] m
abbrev R162(v w:CV):Prop:=v.M+v.B+v.C+v.D+v.E+v.H=0∧2≤v.U+v.V∧w.B+1=v.U+v.V∧w.D=v.R+1∧w.H=v.R∧w.I=2∧w.A+w.C+w.E+w.K+w.M=0
lemma eG{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D+v.E+v.H=0∧v.A=1∧1≤v.K∧v.R≤1∧v.R+1≤v.Q∧2≤v.U+v.V):R162 v w:=by exact ⟨g.1,g.2.2.2.2.2,JZ 0 5 8 [l,l,u,u,d,l,u,h,e] m⟩
lemma eH{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D+v.E+v.H=0∧v.A=1∧1≤v.F∧v.R≤1∧1≤v.Q∧v.Q≤v.R∧v.U+v.V≤1):w.D+1=v.Q+v.U+v.V∧w.E+v.Q=v.R+1∧w.H+1=v.Q∧w.I=2∧w.A+w.B+w.C+w.F+w.K+w.M=0:=by exact JZ 0 5 8 [l,l,u,d,l,u,e] m
lemma eI{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D+v.E+v.H=0∧v.A=1∧v.R≤1∧1≤v.Q∧v.Q≤v.R∧2≤v.U+v.V):w.B+1=v.U+v.V∧w.D=v.Q∧w.E+v.Q=v.R+1∧w.I=2∧w.A+w.C+w.F+w.K+w.M=0:=by exact JZ 0 5 8 [l,l,u,d,l,u,u,h,e] m
lemma eJ{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D+v.E+v.I+v.H=0∧v.A=1∧1≤v.F∧1≤v.K∧v.R≤1∧v.Q+v.U+v.V≤1):w.E+1=v.R+v.Q+v.U+v.V∧w.F+v.Q=1∧w.I=v.Q+1∧w.A+w.B+w.C+w.D+w.H+w.K+w.M=0:=by exact JZ 0 5 8 [l,l,d,l,u,e] m
lemma eK{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D+v.E+v.I+v.H=0∧v.A=1∧1≤v.K∧v.R≤1∧2≤v.Q+v.U+v.V):w.B+1=v.Q+v.U+v.V∧w.E=v.R∧w.F+v.Q=1∧w.I=v.Q+1∧w.A+w.C+w.D+w.H+w.K+w.M=0:=by exact JZ 0 5 8 [l,l,d,l,u,u,h,h,e] m
lemma eL{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D+v.E+v.F+v.H=0∧v.A=1∧1≤v.K∧v.R≤1∧v.R+1≤v.Q):w.B=v.R+v.U+v.V∧w.H=v.R∧w.I=2∧w.A+w.C+w.D+w.E+w.K+w.M=0:=by exact JZ 0 7 8 [l,l,u,u,d,l,l,l,e] m
lemma eM{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D+v.E+v.F+v.H=0∧v.A=1∧1≤v.I∧v.R≤1∧v.Q≤v.R):w.C=v.R+v.U+v.V∧w.H+1=v.Q∧w.I=2∧w.A+w.B+w.D+w.E+w.F+w.K+w.M=0:=by exact JZ 0 7 8 [l,l,u,d,l,l,l,e] m
lemma eN{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D+v.E+v.F+v.H+v.I=0∧v.A=1∧1≤v.K∧v.R≤1):w.C=v.R+v.U+v.V∧w.I=v.Q+1∧w.A+w.B+w.D+w.E+w.F+w.H+w.K+w.M=0:=by exact JZ 0 8 8 [l,l,d,l,l,l,l,e] m
lemma eO{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧2≤v.Q∧2≤v.U∧2≤v.V):w.A=1∧w.B+2=v.V∧w.C=2∧w.D+2=v.U∧w.E=2∧w.F+2=v.Q∧w.H=2∧w.K=2∧w.M=1:=by exact JZ 0 1 9 [d,u,d,u,d,u,d,u,d,e] m
lemma eP{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧1≤v.R∧v.R≤1∧v.R+1≤v.Q∧v.R+1≤v.U∧v.R+1≤v.V):w.A=v.R∧w.B+v.R+1=v.V∧w.C=v.R+1∧w.D+v.R+1=v.U∧w.E=v.R+1∧w.F+v.R+1=v.Q∧w.H=v.R∧w.K=3∧w.I+w.M=0:=by exact JZ 0 2 9 [l,u,l,u,d,u,d,u,d,e] m
lemma eQ{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧1≤v.R∧2≤v.Q∧2≤v.U∧2≤v.V):w.A=1∧w.B+2=v.V∧w.C=2∧w.D+2=v.U∧w.E=2∧w.H=1∧w.K=3∧w.M=0:=by exact JZ 0 2 9 [l,u,d,u,d,u,d,u,d,e] m
lemma eR{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧2≤v.R∧2≤v.Q∧2≤v.U∧2≤v.V):w.A=1:=by exact JZ 0 2 8 [l,u,d,u,d,u,d,u,d,e] m
lemma eS{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧2≤v.Q∧v.Q≤2∧v.Q≤v.U∧v.Q≤v.V):w.A+1=v.Q∧w.B+v.Q=v.V∧w.C=v.Q∧w.E=v.Q∧w.H=3∧w.I+3=v.R∧w.K=1∧w.M=1∧w.F=0:=by exact JZ 0 1 8 [d,u,d,u,l,u,d,u,d,e] m
lemma eT{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧2≤v.R∧2≤v.Q∧v.Q≤2∧v.Q≤v.U∧v.Q≤v.V):w.A+1=v.Q∧w.B+v.Q=v.V∧w.C=v.Q∧w.E=v.Q∧w.H=2∧w.K=2∧w.F+w.M=0:=by exact JZ 0 2 8 [l,u,d,u,l,u,d,u,d,e] m
lemma eU{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧2≤v.Q∧2≤v.U∧2≤v.V∧v.V≤2):w.A+1=v.V∧w.C=2∧w.E=2∧w.F+2=v.Q∧w.H=2∧w.K=2∧w.M=1∧w.B=0:=by exact JZ 0 1 9 [d,u,d,u,d,u,d,u,l,e] m
lemma eV{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧1≤v.R∧v.R≤1∧v.R+1≤v.Q∧v.R+1≤v.U∧v.R+1≤v.V∧v.V≤v.R+1):w.A+1=v.V∧w.C=v.R+1∧w.E=v.R+1∧w.F+v.R+1=v.Q∧w.H=v.R∧w.K=3∧w.B+w.I+w.M=0:=by exact JZ 0 2 9 [l,u,l,u,d,u,d,u,l,e] m
lemma eW{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧2≤v.Q∧2≤v.U∧2≤v.V∧v.V≤2):w.A+1=v.V:=by exact JZ 0 1 8 [d,u,d,u,d,u,d,u,l,e] m
lemma eX{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧2≤v.R∧v.R≤2∧v.R≤v.Q∧v.R≤v.U∧v.R≤v.V∧v.V≤v.R):w.A+1=v.V∧w.C=v.R∧w.E=v.R∧w.H=v.R∧w.K=2∧w.B+w.I+w.M=0:=by exact JZ 0 2 8 [l,u,l,u,d,u,d,u,l,e] m
abbrev R180(v w:CV):Prop:=v.B+v.C=0∧1≤v.D∧w.A=1∧w.B+2=v.V∧w.C=2∧w.D+2=v.U∧w.E=1∧w.F+1=v.Q∧w.H=v.R∧w.I+v.R=2∧w.K=v.R+1∧w.M=0
lemma eY{v w:CV}(m:N0 v w)(g:v.B+v.C=0∧v.A=1∧v.M=1∧1≤v.D∧v.R≤1∧1≤v.Q∧2≤v.U∧2≤v.V):R180 v w:=by exact ⟨g.1,g.2.2.2.1,JZ 0 3 9 [l,d,u,u,d,u,d,u,d,e] m⟩
lemma eZ{v w:CV}(m:N0 v w)(g:v.B+v.C+v.I=0∧v.A=1∧v.M=1∧1≤v.D∧v.R≤1∧1≤v.R+v.Q∧2≤v.Q+v.U∧2≤v.Q+v.V):w.A=1∧w.B+2=v.Q+v.V∧w.C+v.Q=2∧w.D+2=v.Q+v.U∧w.F+v.Q=1∧w.H+1=v.R+v.Q∧w.I+v.R=2∧w.K=v.R+1∧w.E+w.M=0:=by exact JZ 0 3 9 [l,d,u,d,u,h,d,u,d,e] m
lemma f0{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D=0∧v.A=1∧v.M=1∧1≤v.E∧v.R≤1∧2≤v.Q∧1≤v.U∧2≤v.V):w.A=1∧w.B+2=v.V∧w.C=1∧w.D+1=v.U∧w.E=2∧w.H=v.R∧w.I+v.R=2∧w.K=v.R+1∧w.M=0:=by exact JZ 0 4 9 [l,d,u,u,d,u,d,u,d,e] m
lemma f1{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D=0∧v.A=1∧v.M=1∧1≤v.E∧v.R≤1∧2≤v.R+v.Q∧v.Q≤1∧1≤v.U∧2≤v.V):w.A=1∧w.B+2=v.V∧w.C=1∧w.D+1=v.U∧w.E=v.Q∧w.F+v.Q=2∧w.H+2=v.R+v.Q∧w.I+v.R=2∧w.K=v.R+1∧w.M=0:=by exact JZ 0 4 9 [l,d,u,d,u,u,d,u,d,e] m
lemma f2{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.I=0∧v.A=1∧v.M=1∧1≤v.E∧v.R≤1∧1≤v.Q+v.U∧2≤v.Q+v.V):w.A=1∧w.B+2=v.Q+v.V∧w.C+v.Q=1∧w.D+1=v.Q+v.U∧w.F=v.R∧w.H+v.R+v.Q=2∧w.I=v.Q∧w.K=v.R+1∧w.E+w.M=0:=by exact JZ 0 4 9 [l,d,d,u,u,h,d,u,d,e] m
lemma f3{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧2≤v.R∧v.R≤2∧v.R≤v.Q∧v.R≤v.U∧v.R≤v.V):w.A+1=v.R∧w.B+v.R=v.V∧w.C=v.R∧w.D+v.R=v.U∧w.E=v.R∧w.H=v.R∧w.K=2∧w.I+w.M=0:=by exact JZ 0 2 8 [l,u,l,u,d,u,d,u,d,e] m
lemma f4{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧v.R≤2∧v.R≤v.Q∧v.R≤v.U∧v.V+1≤v.R∧v.R≤2*v.V):w.B+1=v.R∧w.C=v.V∧w.E=v.R∧w.K=2∧w.A+w.I+w.M=0:=by exact JZ 0 2 8 [l,u,l,u,d,u,d,d,e] m
lemma f5{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧2≤v.R∧v.R≤2∧v.R≤v.Q∧v.Q≤v.R∧v.Q≤v.U∧v.Q≤v.V):w.A+1=v.Q∧w.B+v.Q=v.V∧w.C=v.Q∧w.E=v.Q∧w.H=v.R∧w.K=2∧w.F+w.I+w.M=0:=by exact JZ 0 2 8 [l,u,l,u,l,u,d,u,d,e] m
lemma f6{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧2≤v.Q∧v.Q≤2∧v.Q≤v.U∧v.Q≤v.V∧v.V≤v.Q):w.A+1=v.V:=by exact JZ 0 1 8 [d,u,d,u,l,u,d,u,l,e] m
lemma f7{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧2≤v.R∧v.R≤2∧v.R≤v.Q∧v.Q≤v.R∧v.Q≤v.U∧v.Q≤v.V∧v.V≤v.Q):w.A+1=v.V:=by exact JZ 0 2 8 [l,u,l,u,l,u,d,u,l,e] m
lemma f8{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧2≤v.Q∧v.Q≤2∧v.Q≤v.U∧v.U≤v.Q∧v.U≤v.V∧v.V≤v.U):w.A+1=v.V∧w.C=v.U∧w.E=v.Q∧w.H=3∧w.K=1∧w.M=1∧w.B+w.D+w.F=0:=by exact JZ 0 1 8 [d,u,d,u,l,u,l,u,l,e] m
lemma f9{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧2≤v.R∧v.R≤2∧v.R≤v.Q∧v.Q≤v.R∧v.Q≤v.U∧v.U≤v.Q∧v.U≤v.V∧v.V≤v.U):w.A+1=v.V∧w.C=v.U∧w.E=v.Q∧w.H=v.R∧w.K=2∧w.B+w.D+w.F+w.I+w.M=0:=by exact JZ 0 2 8 [l,u,l,u,l,u,l,u,l,e] m
lemma fa{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧v.R≤2∧v.Q+1≤v.R∧v.R≤v.U∧v.V+1≤v.R∧v.R≤2*v.V):w.B+1=v.R∧w.C=v.V∧w.E=v.Q∧w.F+v.Q=v.R∧w.K=2∧w.A+w.I+w.M=0:=by exact JZ 0 2 8 [l,u,l,d,u,u,d,d,e] m
lemma fb{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧2≤v.Q∧2≤v.U∧v.V≤1∧2≤2*v.V):w.B=1∧w.C=v.V∧w.D+2=v.U∧w.E=2∧w.H=2∧w.I+2=v.R∧w.K=2∧w.M=1∧w.A=0:=by exact JZ 0 1 9 [d,u,d,u,d,u,d,d,e] m
abbrev R194(v w:CV):Prop:=2≤v.Q∧2*v.V≤1∧w.A+v.V=1∧w.B=v.V∧w.C=v.V∧w.D+2=v.U∧w.E=2∧w.H=2∧w.I+2=v.R∧w.K=2∧w.M=1
lemma fc{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧2≤v.Q∧2≤v.U∧2*v.V≤1):R194 v w:=by exact ⟨g.2.2.2.2.1,g.2.2.2.2.2.2,JZ 0 1 9 [d,u,d,u,d,u,d,d,d,e] m⟩
lemma fd{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧v.Q≤1∧2≤v.U∧2≤v.V):w.A=1∧w.B+2=v.V∧w.C=2∧w.D+2=v.U∧w.E=v.Q∧w.F+v.Q=2∧w.H=v.Q∧w.K=2∧w.M=1:=by exact JZ 0 1 9 [d,u,d,d,u,u,d,u,d,e] m
lemma fe{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧v.Q≤1∧2≤v.U∧v.V≤1∧2≤2*v.V):w.B=1∧w.C=v.V∧w.D+2=v.U∧w.E=v.Q∧w.F+v.Q=2∧w.H=v.Q∧w.I+2=v.R∧w.K=2∧w.M=1∧w.A=0:=by exact JZ 0 1 9 [d,u,d,d,u,u,d,d,e] m
lemma ff{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧v.Q≤1∧2≤v.U∧2*v.V≤1):w.A+v.V=1∧w.B=v.V∧w.C=v.V∧w.D+2=v.U∧w.E=v.Q∧w.F+v.Q=2∧w.H=v.Q∧w.I+2=v.R∧w.K=2∧w.M=1:=by exact JZ 0 1 9 [d,u,d,d,u,u,d,d,d,e] m
lemma fg{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧v.R≤1∧v.R+1≤v.Q∧v.R+1≤v.U∧v.V≤v.R∧v.R+1≤2*v.V):w.B=v.R∧w.C=v.V∧w.D+v.R+1=v.U∧w.E=v.R+1∧w.H=v.R∧w.K=3∧w.A+w.I+w.M=0:=by exact JZ 0 2 9 [l,u,l,u,d,u,d,d,e] m
lemma fh{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧v.R≤1∧v.Q≤v.R∧v.R+1≤v.U∧v.R+1≤v.V):w.A=v.R∧w.B+v.R+1=v.V∧w.C=v.R+1∧w.D+v.R+1=v.U∧w.E=v.Q∧w.F+v.Q=v.R+1∧w.H+1=v.Q∧w.K=3∧w.I+w.M=0:=by exact JZ 0 2 9 [l,u,l,d,u,u,d,u,d,e] m
lemma fi{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧v.R≤1∧v.Q≤v.R∧v.R+1≤v.U∧v.V≤v.R∧v.R+1≤2*v.V):w.B=v.R∧w.C=v.V∧w.D+v.R+1=v.U∧w.E=v.Q∧w.F+v.Q=v.R+1∧w.K=3∧w.A+w.I+w.M=0:=by exact JZ 0 2 9 [l,u,l,d,u,u,d,d,e] m
lemma fj{v w:CV}(m:N0 v w)(g:v.B+v.C=0∧v.A=1∧v.M=1∧1≤v.D∧v.R≤1∧1≤v.Q∧2≤v.U∧v.V≤1∧2≤2*v.V):w.B=1∧w.C=v.V∧w.D+2=v.U∧w.E=1∧w.K=v.R+1∧w.A+w.M=0:=by exact JZ 0 3 9 [l,d,u,u,d,u,d,d,e] m
lemma fk{v w:CV}(m:N0 v w)(g:v.B+v.C=0∧v.A=1∧v.M=1∧1≤v.D∧v.R≤1∧1≤v.Q∧2≤v.U∧2*v.V≤1):w.A+v.V=1∧w.B=v.V∧w.C=v.V∧w.D+2=v.U∧w.E=1∧w.F+1=v.Q∧w.I+v.R=2∧w.K=v.R+1∧w.M=0:=by exact JZ 0 3 9 [l,d,u,u,d,u,d,d,d,e] m
lemma fl{v w:CV}(m:N0 v w)(g:v.B+v.C+v.I=0∧v.A=1∧v.M=1∧1≤v.D∧v.R≤1∧1≤v.R+v.Q∧2≤v.Q+v.U∧v.Q+v.V≤1∧2≤v.Q+2*v.V):w.B=1∧w.C=v.V∧w.D+2=v.Q+v.U∧w.F+v.Q=1∧w.K=v.R+1∧w.A+w.E+w.M=0:=by exact JZ 0 3 9 [l,d,u,d,u,h,d,d,e] m
lemma fm{v w:CV}(m:N0 v w)(g:v.B+v.C+v.I=0∧v.A=1∧v.M=1∧1≤v.D∧v.R≤1∧1≤v.R+v.Q∧2≤v.Q+v.U∧v.Q+2*v.V≤1):w.A+v.V=1∧w.B=v.V∧w.C=v.V∧w.D+2=v.Q+v.U∧w.F+v.Q=1∧w.I+v.R=2∧w.K=v.R+1∧w.E+w.M=0:=by exact JZ 0 3 9 [l,d,u,d,u,h,d,d,d,e] m
lemma fn{v w:CV}(m:N0 v w)(g:v.B+v.C=0∧v.A=1∧v.M=1∧1≤v.D∧2≤v.R∧v.R≤2∧v.R≤v.Q+1∧v.R≤v.U∧v.R≤v.V):w.A+1=v.R∧w.C=v.R∧w.D+v.R=v.U∧w.E+1=v.R∧w.H=v.R∧w.K=3∧w.I+w.M=0:=by exact JZ 0 3 9 [l,u,l,u,d,u,d,u,d,e] m
lemma fo{v w:CV}(m:N0 v w)(g:v.B+v.C=0∧v.A=1∧v.M=1∧1≤v.D∧v.R≤2∧v.Q+2≤v.R∧v.R≤v.Q+v.U∧v.R≤v.Q+v.V):w.A+1=v.R∧w.C+v.Q=v.R∧w.D+v.R=v.Q+v.U∧w.F+v.Q+1=v.R∧w.K=3∧w.E+w.I+w.M=0:=by exact JZ 0 3 9 [l,u,l,d,u,h,d,u,d,e] m
lemma fp{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧v.Q≤2∧v.Q≤v.U∧v.V+1≤v.Q∧v.Q≤2*v.V):w.B+1=v.Q∧w.C=v.V∧w.E=v.Q∧w.I+3=v.R∧w.M=1∧w.A+w.F=0:=by exact JZ 0 1 8 [d,u,d,u,l,u,d,d,e] m
lemma fq{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧2≤v.R∧v.Q≤2∧v.Q≤v.U∧v.V+1≤v.Q∧v.Q≤2*v.V):w.B+1=v.Q∧w.E=v.Q∧w.H=2∧w.K=2∧w.A+w.F+w.M=0:=by exact JZ 0 2 8 [l,u,d,u,l,u,d,d,e] m
lemma fr{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧1≤v.R∧2≤v.Q∧2≤v.U∧2≤v.V∧v.V≤2):w.A+1=v.V∧w.C=2∧w.D+2=v.U∧w.E=2∧w.H=1∧w.K=3∧w.B+w.M=0:=by exact JZ 0 2 9 [l,u,d,u,d,u,d,u,l,e] m
lemma fs{v w:CV}(m:N0 v w)(g:v.B+v.C=0∧v.A=1∧v.M=1∧1≤v.D∧2≤v.R∧v.R≤2∧v.R≤v.Q+1∧v.R≤v.U∧v.R≤v.V∧v.V≤v.R):w.A+1=v.V∧w.C=v.R∧w.E+1=v.R∧w.H=v.R∧w.K=3∧w.B+w.I+w.M=0:=by exact JZ 0 3 9 [l,u,l,u,d,u,d,u,l,e] m
lemma ft{v w:CV}(m:N0 v w)(g:v.B+v.C=0∧v.A=1∧v.M=1∧1≤v.D∧v.R≤2∧v.Q+2≤v.R∧v.R≤v.Q+v.U∧v.R≤v.Q+v.V∧v.Q+v.V≤v.R):w.A+1=v.Q+v.V∧w.C+v.Q=v.R∧w.D+v.R=v.Q+v.U∧w.F+v.Q+1=v.R∧w.H=v.Q+1∧w.K=3∧w.B+w.E+w.I+w.M=0:=by exact JZ 0 3 9 [l,u,l,d,u,h,d,u,l,e] m
lemma fu{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧2≤v.R∧2≤v.Q∧v.Q≤2∧v.Q≤v.U∧v.U≤v.Q∧v.U≤v.V∧v.V≤v.U):w.A+1=v.V∧w.C=v.U∧w.E=v.Q∧w.H=2∧w.K=2∧w.B+w.D+w.F+w.M=0:=by exact JZ 0 2 8 [l,u,d,u,l,u,l,u,l,e] m
lemma fv{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧2≤v.R∧v.R≤2∧v.R≤v.Q∧v.R≤v.U∧v.U≤v.R∧v.U≤v.V∧v.V≤v.U):w.A+1=v.V:=by exact JZ 0 2 8 [l,u,l,u,d,u,l,u,l,e] m
lemma fw{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C=0∧v.A=1∧1≤v.D∧1≤v.K∧v.R≤2∧1≤v.Q∧v.Q≤1∧v.Q+1≤v.U∧v.Q+1≤v.V):w.A=v.Q∧w.C=v.Q+1∧w.E=v.Q∧w.H=v.R∧w.I+v.R=3∧w.K+1=v.R∧w.F+w.M=0:=by exact JZ 0 3 8 [l,d,u,u,l,u,d,u,d,e] m
lemma fx{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C=0∧v.A=1∧1≤v.D∧1≤v.K∧v.R≤2∧v.Q≤1∧v.Q+1≤v.U∧v.V≤v.Q∧v.Q+1≤2*v.V):w.B=v.Q∧w.C=v.V∧w.D+v.Q+1=v.U∧w.E=v.Q∧w.I+v.R=3∧w.K+1=v.R∧w.A+w.F+w.M=0:=by exact JZ 0 3 8 [l,d,u,u,l,u,d,d,e] m
lemma fy{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧1≤v.K∧v.R≤1∧2≤v.Q∧2≤v.U∧v.V≤1∧2≤2*v.V):w.B=1∧w.C=v.V∧w.E=2∧w.F+2=v.Q∧w.I+v.R=2∧w.K=v.R∧w.A+w.M=0:=by exact JZ 0 2 8 [l,d,u,u,d,u,d,d,e] m
lemma fz{v w:CV}(m:N0 v w)(g:v.A+v.B+v.E+v.F=0∧v.M=1∧1≤v.C∧v.Q≤1∧1≤v.U+v.V:=by omega):w.D=v.U+v.V∧w.H=v.Q∧w.I=v.R∧w.K=1∧w.A+w.B+w.C+w.E+w.F+w.M=0:=by exact JZ 0 2 9 [l,u,u,u,l,l,e] m
lemma fA{v w:CV}(m:N0 v w)(g:v.A+v.B=0∧v.M=1∧1≤v.C∧v.Q≤1∧1≤v.V:=by omega):w.B=v.V∧w.D=v.U∧w.H=v.Q∧w.I=v.R∧w.K=1∧w.A+w.C+w.E+w.F+w.M=0:=by exact JZ 0 2 9 [l,u,u,u,l,l,u,l,e] m
lemma fB{v w:CV}(m:N0 v w)(g:v.A+v.B+v.E+v.F=0∧v.M=1∧1≤v.C∧2≤v.Q∧1≤v.U+v.V:=by omega):w.D=v.U+v.V∧w.F+1=v.Q∧w.H=1∧w.I=v.R∧w.K=1∧w.A+w.B+w.C+w.E+w.M=0:=by exact JZ 0 2 9 [l,u,u,d,u,l,e] m
lemma fC{v w:CV}(m:N0 v w)(g:v.A+v.B=0∧v.M=1∧1≤v.C∧2≤v.Q∧1≤v.V:=by omega):w.B=v.V∧w.D=v.U∧w.F+1=v.Q∧w.H=1∧w.I=v.R∧w.K=1∧w.A+w.C+w.E+w.M=0:=by exact JZ 0 2 9 [l,u,u,d,u,l,u,l,e] m
lemma fD{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.E=0∧v.A=1∧v.M=1∧1≤v.F∧v.R≤1∧2≤v.Q∧2≤v.U∧v.V≤1):w.C=v.V+1∧w.E=2∧w.K=v.R+1∧w.A+w.B+w.M=0:=by exact JZ 0 5 9 [l,d,u,u,d,u,d,e] m
lemma fE{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.E=0∧v.A=1∧v.M=1∧v.R≤1∧2≤v.Q∧2≤v.U∧2≤v.V):w.B+1=v.V∧w.C=2∧w.D+2=v.U∧w.E=2∧w.K=v.R+1∧w.A+w.M=0:=by exact JZ 0 5 9 [l,d,u,u,d,u,d,u,e] m
lemma fF{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.E=0∧v.A=1∧v.M=1∧1≤v.F∧v.R≤1∧2≤v.R+v.Q∧v.Q≤1∧2≤v.U∧v.V≤1):w.C=v.V+1∧w.E=v.Q∧w.F+v.Q=2∧w.K=v.R+1∧w.A+w.B+w.M=0:=by exact JZ 0 5 9 [l,d,u,d,u,u,d,e] m
lemma fG{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.E=0∧v.A=1∧v.M=1∧v.R≤1∧2≤v.R+v.Q∧v.Q≤1∧2≤v.U∧2≤v.V):w.B+1=v.V∧w.C=2∧w.D+2=v.U∧w.F+v.Q=2∧w.K=v.R+1∧w.A+w.M=0:=by exact JZ 0 5 9 [l,d,u,d,u,u,d,u,e] m
lemma fH{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.E+v.I=0∧v.A=1∧v.M=1∧1≤v.F∧v.R≤1∧2≤v.Q+v.U∧v.Q+v.V≤1):w.C=v.V+1∧w.D+2=v.Q+v.U∧w.F=v.R∧w.K=v.R+1∧w.A+w.B+w.E+w.M=0:=by exact JZ 0 5 9 [l,d,d,u,u,h,d,e] m
lemma fI{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.E+v.I=0∧v.A=1∧v.M=1∧v.R≤1∧2≤v.Q+v.U∧2≤v.Q+v.V):w.B+1=v.Q+v.V∧w.C+v.Q=2∧w.D+2=v.Q+v.U∧w.F=v.R∧w.K=v.R+1∧w.A+w.E+w.M=0:=by exact JZ 0 5 9 [l,d,d,u,u,h,d,u,e] m
lemma fJ{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.E+v.F=0∧v.A=1∧v.M=1∧v.R≤1∧2≤v.Q∧2≤v.U):w.B=v.V+1∧w.E=2∧w.I+v.R=2∧w.K=v.R+1∧w.A+w.C+w.M=0:=by exact JZ 0 6 9 [l,d,u,u,d,u,d,l,e] m
lemma fK{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.E+v.F=0∧v.A=1∧v.M=1∧v.R≤1∧2≤v.R+v.Q∧v.Q≤1∧2≤v.U):w.B=v.V+1∧w.F+v.Q=2∧w.I+v.R=2∧w.K=v.R+1∧w.A+w.C+w.M=0:=by exact JZ 0 6 9 [l,d,u,d,u,u,d,l,e] m
lemma fL{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.E+v.F+v.I=0∧v.A=1∧v.M=1∧v.R≤1∧2≤v.Q+v.U):w.B=v.V+1∧w.D+2=v.Q+v.U∧w.F=v.R∧w.H+v.R+v.Q=2∧w.I=v.Q∧w.K=v.R+1∧w.A+w.C+w.E+w.M=0:=by exact JZ 0 6 9 [l,d,d,u,u,h,d,l,e] m
abbrev R230(v w:CV):Prop:=1≤v.B∧v.U≤1∧w.A+1=v.V∧w.C=v.U∧w.D+v.U=2∧w.E=v.U∧w.F+2=v.Q∧w.H=2∧w.K=2∧w.M=1∧w.B=0
lemma fM{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧2≤v.Q∧v.U≤1∧2≤v.V∧v.V≤2):R230 v w:=by exact ⟨g.2.2.1,g.2.2.2.2.2.1,JZ 0 1 9 [d,u,d,u,d,d,u,u,l,e] m⟩
abbrev R231(v w:CV):Prop:=v.B=0∧v.R+1≤v.Q∧v.U≤v.R∧w.A+1=v.V∧w.C=v.U∧w.D+v.U=v.R+1∧w.E=v.U∧w.F+v.R+1=v.Q∧w.H=v.R∧w.K=3∧w.B+w.I+w.M=0
lemma fN{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧1≤v.R∧v.R≤1∧v.R+1≤v.Q∧v.U≤v.R∧v.R+1≤v.V∧v.V≤v.R+1):R231 v w:=by exact ⟨g.1,g.2.2.2.2.2.2.1,g.2.2.2.2.2.2.2.1,JZ 0 2 9 [l,u,l,u,d,d,u,u,l,e] m⟩
lemma fO{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧2≤v.R∧2≤v.Q∧v.U≤1∧2≤v.V):w.A=1:=by exact JZ 0 2 8 [l,u,d,u,d,d,u,u,d,e] m
lemma fP{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧1≤v.R∧2≤v.Q∧2≤v.U∧v.V≤1∧2≤2*v.V):w.B=1∧w.C=v.V∧w.D+2=v.U∧w.E=2∧w.H=1∧w.I+1=v.R∧w.K=3∧w.A+w.M=0:=by exact JZ 0 2 9 [l,u,d,u,d,u,d,d,e] m
lemma fQ{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧1≤v.R∧v.Q≤1∧2≤v.U∧2≤v.V):w.A=1∧w.C=2∧w.D+2=v.U∧w.E=v.Q∧w.F+v.Q=2∧w.H+1=v.Q∧w.K=3∧w.M=0:=by exact JZ 0 2 9 [l,u,d,d,u,u,d,u,d,e] m
lemma fR{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧1≤v.R∧v.Q≤1∧2≤v.U∧v.V≤1∧2≤2*v.V):w.B=1∧w.C=v.V∧w.E=v.Q∧w.I+1=v.R∧w.K=3∧w.A+w.M=0:=by exact JZ 0 2 9 [l,u,d,d,u,u,d,d,e] m
lemma fS{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧2≤v.Q∧2≤v.U∧v.U≤2∧v.U≤v.V):w.A+1=v.U:=by exact JZ 0 1 8 [d,u,d,u,d,u,l,u,d,e] m
lemma fT{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧2≤v.R∧2≤v.Q∧2≤v.U∧v.U≤2∧v.U≤v.V):w.A+1=v.U:=by exact JZ 0 2 8 [l,u,d,u,d,u,l,u,d,e] m
lemma fU{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧2≤v.Q∧v.U≤1∧2≤v.V∧v.V≤2):w.A+1=v.V∧w.C=v.U∧w.E=v.U∧w.F+2=v.Q∧w.H=3∧w.K=1∧w.M=1∧w.B=0:=by exact JZ 0 1 8 [d,u,d,u,d,d,u,u,l,e] m
lemma fV{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧2≤v.R∧2≤v.Q∧v.U≤1∧2≤v.V∧v.V≤2):w.A+1=v.V:=by exact JZ 0 2 8 [l,u,d,u,d,d,u,u,l,e] m
lemma fW{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧2≤v.R∧2≤v.Q∧v.Q≤2∧v.U+1≤v.Q∧v.Q≤v.V):w.A+1=v.Q∧w.B+v.Q=v.V∧w.C=v.U∧w.D+v.U=v.Q∧w.E=v.U∧w.H=2∧w.I+2=v.R∧w.K=2∧w.F+w.M=0:=by exact JZ 0 2 8 [l,u,d,u,l,d,u,u,d,e] m
lemma fX{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧v.R≤2∧v.Q≤v.R∧v.Q≤v.U∧v.V+1≤v.Q∧v.Q≤2*v.V):w.B+1=v.Q∧w.C=v.V∧w.D+v.Q=v.U∧w.E=v.Q∧w.H=v.R∧w.K=2∧w.A+w.F+w.I+w.M=0:=by exact JZ 0 2 8 [l,u,l,u,l,u,d,d,e] m
lemma fY{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧2≤v.R∧v.Q≤1∧2≤v.U∧v.U≤2∧v.U≤v.V):w.A+1=v.U∧w.C=v.U∧w.E=v.Q∧w.F+v.Q=2∧w.H=v.Q∧w.K=2∧w.D+w.M=0:=by exact JZ 0 2 8 [l,u,d,d,u,u,l,u,d,e] m
lemma fZ{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧2≤v.R∧v.Q≤1∧v.U≤2∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.C=v.V∧w.E=v.Q∧w.I+2=v.R∧w.K=2∧w.A+w.D+w.M=0:=by exact JZ 0 2 8 [l,u,d,d,u,u,l,d,e] m
lemma i0{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧2≤v.R∧v.R≤2∧v.R≤v.Q∧v.U+1≤v.R∧v.R≤v.V∧v.V≤v.R):w.A+1=v.V∧w.C=v.U∧w.D+v.U=v.R∧w.E=v.U∧w.F+v.R=v.Q∧w.H=v.R∧w.K=2∧w.B+w.I+w.M=0:=by exact JZ 0 2 8 [l,u,l,u,d,d,u,u,l,e] m
abbrev R245(v w:CV):Prop:=v.B+v.C=0∧w.A+1=v.V∧w.C=2∧w.D+2=v.U∧w.E=1∧w.F+1=v.Q∧w.H=v.R∧w.I+v.R=2∧w.K=v.R+1∧w.B+w.M=0
lemma i1{v w:CV}(m:N0 v w)(g:v.B+v.C=0∧v.A=1∧v.M=1∧1≤v.D∧v.R≤1∧1≤v.Q∧2≤v.U∧2≤v.V∧v.V≤2):R245 v w:=by exact ⟨g.1,JZ 0 3 9 [l,d,u,u,d,u,d,u,l,e] m⟩
lemma i2{v w:CV}(m:N0 v w)(g:v.B+v.C+v.I=0∧v.A=1∧v.M=1∧1≤v.D∧v.R≤1∧1≤v.R+v.Q∧2≤v.Q+v.U∧2≤v.Q+v.V∧v.Q+v.V≤2):w.A+1=v.Q+v.V∧w.C+v.Q=2∧w.D+2=v.Q+v.U∧w.F+v.Q=1∧w.H+1=v.R+v.Q∧w.I+v.R=2∧w.K=v.R+1∧w.B+w.E+w.M=0:=by exact JZ 0 3 9 [l,d,u,d,u,h,d,u,l,e] m
lemma i3{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D=0∧v.A=1∧v.M=1∧1≤v.E∧v.R≤1∧2≤v.Q∧1≤v.U∧2≤v.V∧v.V≤2):w.A+1=v.V∧w.C=1∧w.D+1=v.U∧w.E=2∧w.H=v.R∧w.I+v.R=2∧w.K=v.R+1∧w.B+w.M=0:=by exact JZ 0 4 9 [l,d,u,u,d,u,d,u,l,e] m
lemma i4{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D=0∧v.A=1∧v.M=1∧1≤v.E∧v.R≤1∧2≤v.R+v.Q∧v.Q≤1∧1≤v.U∧2≤v.V∧v.V≤2):w.A+1=v.V∧w.C=1∧w.D+1=v.U∧w.E=v.Q∧w.F+v.Q=2∧w.H+2=v.R+v.Q∧w.I+v.R=2∧w.K=v.R+1∧w.B+w.M=0:=by exact JZ 0 4 9 [l,d,u,d,u,u,d,u,l,e] m
lemma i5{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.I=0∧v.A=1∧v.M=1∧1≤v.E∧v.R≤1∧1≤v.Q+v.U∧2≤v.Q+v.V∧v.Q+v.V≤2):w.A+1=v.Q+v.V∧w.C+v.Q=1∧w.D+1=v.Q+v.U∧w.F=v.R∧w.H+v.R+v.Q=2∧w.I=v.Q∧w.K=v.R+1∧w.B+w.E+w.M=0:=by exact JZ 0 4 9 [l,d,d,u,u,h,d,u,l,e] m
lemma i6{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.E=0∧v.A=1∧v.M=1∧v.R≤1∧2≤v.Q∧v.U≤1∧2≤v.V):w.B+1=v.V∧w.C=v.U∧w.E=v.U∧w.K=v.R+1∧w.A+w.M=0:=by exact JZ 0 5 9 [l,d,u,u,d,d,u,u,e] m
lemma i7{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.E=0∧v.A=1∧v.M=1∧v.R≤1∧2≤v.R+v.Q∧v.Q≤1∧2≤v.Q+v.U∧v.Q+v.U≤2∧2≤v.V):w.B+1=v.V∧w.C=v.U∧w.F+v.Q=2∧w.K=v.R+1∧w.A+w.E+w.M=0:=by exact JZ 0 5 9 [l,d,u,d,u,l,u,u,e] m
lemma i8{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.E+v.I=0∧v.A=1∧v.M=1∧v.R≤1∧2≤v.R+v.Q+v.U∧v.R+v.Q+v.U≤2∧2≤v.Q+v.V):w.B+1=v.Q+v.V∧w.C=v.U∧w.E=v.R∧w.I=v.Q∧w.K=v.R+1∧w.A+w.D+w.F+w.M=0:=by exact JZ 0 5 9 [l,d,d,u,l,u,h,u,e] m
lemma i9{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧2≤v.R∧v.R≤2∧v.R≤v.Q∧v.U+1≤v.R∧v.R≤v.V):w.A+1=v.R∧w.B+v.R=v.V∧w.C=v.U∧w.E=v.U∧w.F+v.R=v.Q∧w.H=v.R∧w.K=2∧w.I+w.M=0:=by exact JZ 0 2 8 [l,u,l,u,d,d,u,u,d,e] m
lemma ia{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧v.R≤2∧v.R≤v.Q∧v.U+1≤v.R∧v.R≤v.U+v.V∧v.V+1≤v.R):w.B+1=v.R∧w.C+v.R=v.U+v.V∧w.D+v.U=v.R∧w.E=v.U∧w.H=v.R∧w.K=2∧w.A+w.I+w.M=0:=by exact JZ 0 2 8 [l,u,l,u,d,d,u,d,e] m
lemma ib{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧v.Q≤1∧2≤v.U∧2≤v.V∧v.V≤2):w.A+1=v.V:=by exact JZ 0 1 8 [d,u,d,d,u,u,d,u,l,e] m
lemma ic{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧v.R≤2∧v.Q+1≤v.R∧v.R≤v.U∧v.R≤v.V∧v.V≤v.R):w.A+1=v.V:=by exact JZ 0 2 8 [l,u,l,d,u,u,d,u,l,e] m
lemma id{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧2≤v.R∧v.R≤2∧v.R≤v.Q∧v.U+1≤v.R∧v.R≤v.U+v.V∧v.V≤1):w.B+1=v.U+v.V∧w.D+v.U=v.R∧w.E=v.U∧w.F+v.R=v.Q∧w.K=2∧w.A+w.C+w.I+w.M=0:=by exact JZ 0 2 8 [l,u,l,u,d,d,u,l,e] m
lemma ie{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧v.R≤2∧v.R≤v.Q∧v.U+v.V+1≤v.R∧v.R≤v.U+2*v.V):w.C+1=v.R∧w.E=v.U∧w.F+v.R=v.Q∧w.K=2∧w.A+w.B+w.I+w.M=0:=by exact JZ 0 2 8 [l,u,l,u,d,d,d,e] m
lemma ig{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧2≤v.R∧v.R≤2∧v.R≤v.Q∧v.Q≤v.R∧v.Q≤v.U∧v.U≤v.Q∧v.U≤v.V):w.A+1=v.U∧w.C=v.U∧w.E=v.Q∧w.H=v.R∧w.K=2∧w.D+w.F+w.I+w.M=0:=by exact JZ 0 2 8 [l,u,l,u,l,u,l,u,d,e] m
lemma ii{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧2≤v.R∧v.R≤2∧v.R≤v.Q∧v.Q≤v.R∧v.U+1≤v.Q∧v.Q≤v.V∧v.V≤v.Q):w.A+1=v.V∧w.C=v.U∧w.E=v.U∧w.H=v.R∧w.K=2∧w.B+w.F+w.I+w.M=0:=by exact JZ 0 2 8 [l,u,l,u,l,d,u,u,l,e] m
lemma ij{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧v.R≤2∧v.Q+1≤v.R∧v.U≤v.R∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.C=v.V∧w.E=v.Q∧w.K=2∧w.A+w.D+w.I+w.M=0:=by exact JZ 0 2 8 [l,u,l,d,u,u,l,d,e] m
lemma ik{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧v.Q≤1∧2≤v.Q+v.U∧v.U≤1∧2≤v.V∧v.V≤2):w.A+1=v.V∧w.C=v.U∧w.D+v.U=2∧w.E+2=v.Q+v.U∧w.F+v.Q=2∧w.H=v.Q∧w.K=2∧w.M=1∧w.B=0:=by exact JZ 0 1 9 [d,u,d,d,u,d,u,u,l,e] m
lemma il{v w:CV}(m:N0 v w)(g:v.C+v.I=0∧v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧v.Q+v.U≤1∧2≤v.Q+v.V∧v.Q+v.V≤2):w.A+1=v.Q+v.V∧w.C=v.U∧w.E+v.Q+v.U=2∧w.F=v.U∧w.H=v.Q∧w.K=2∧w.M=1∧w.B+w.D=0:=by exact JZ 0 1 9 [d,u,d,d,d,u,h,u,l,e] m
lemma im{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧v.R≤1∧v.Q≤v.R∧v.R+1≤v.Q+v.U∧v.Q+v.U≤v.R+1∧v.Q+v.U≤v.V∧v.V≤v.Q+v.U):w.A+1=v.V∧w.C=v.U∧w.D=v.Q∧w.F+v.Q=v.R+1∧w.H+1=v.Q∧w.K=3∧w.B+w.E+w.I+w.M=0:=by exact JZ 0 2 9 [l,u,l,d,u,l,u,u,l,e] m
lemma io{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D=0∧v.A=1∧v.M=1∧1≤v.E∧v.R≤1∧2≤v.Q∧1≤v.U∧v.U≤1∧v.U+1≤v.V∧v.V≤v.U+1):w.A+1=v.V∧w.C=v.U∧w.E=2∧w.F+2=v.Q∧w.H=v.R∧w.I+v.R=2∧w.K=v.R+1∧w.B+w.D+w.M=0:=by exact JZ 0 4 9 [l,d,u,u,d,u,l,u,l,e] m
lemma ip{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D=0∧v.A=1∧v.M=1∧1≤v.E∧v.R≤1∧2≤v.R+v.Q∧v.Q≤1∧1≤v.U∧v.U≤1∧v.U+1≤v.V∧v.V≤v.U+1):w.A+1=v.V∧w.C=v.U∧w.E=v.Q∧w.F+v.Q=2∧w.H+2=v.R+v.Q∧w.I+v.R=2∧w.K=v.R+1∧w.B+w.D+w.M=0:=by exact JZ 0 4 9 [l,d,u,d,u,u,l,u,l,e] m
lemma iq{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.I=0∧v.A=1∧v.M=1∧1≤v.E∧v.R≤1∧1≤v.Q+v.U∧v.Q+v.U≤1∧v.U+1≤v.V∧v.V≤v.U+1):w.A+1=v.Q+v.V∧w.C=v.U∧w.F=v.R∧w.H+v.R+v.Q=2∧w.I=v.Q∧w.K=v.R+1∧w.B+w.D+w.E+w.M=0:=by exact JZ 0 4 9 [l,d,d,u,u,h,l,u,l,e] m
lemma ir{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧1≤v.R∧2≤v.Q∧v.U≤2∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.C=v.V∧w.E=2∧w.H=1∧w.K=3∧w.A+w.D+w.M=0:=by exact JZ 0 2 9 [l,u,d,u,d,u,l,d,e] m
lemma it{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧1≤v.R∧v.Q≤1∧v.U≤2∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.C=v.V∧w.E=v.Q∧w.H+1=v.Q∧w.K=3∧w.A+w.D+w.M=0:=by exact JZ 0 2 9 [l,u,d,d,u,u,l,d,e] m
lemma iu{v w:CV}(m:N0 v w)(g:v.B+v.D+v.H=0∧v.A=1∧v.M=1∧1≤v.C∧1≤v.R∧2≤v.Q∧2≤v.V∧v.V≤2):w.A+1=v.U+v.V∧w.D=2∧w.I+1=v.R∧w.K=3∧w.B+w.C+w.E+w.M=0:=by exact JZ 0 2 9 [l,u,d,u,d,l,u,h,l,e] m
lemma iv{v w:CV}(m:N0 v w)(g:v.B+v.D+v.H=0∧v.A=1∧v.M=1∧1≤v.C∧1≤v.R∧v.Q≤1∧2≤v.V∧v.V≤2):w.A+1=v.U+v.V∧w.D=v.Q∧w.E+v.Q=2∧w.H+1=v.Q∧w.I+1=v.R∧w.K=3∧w.B+w.C+w.F+w.M=0:=by exact JZ 0 2 9 [l,u,d,d,l,u,u,h,l,e] m
lemma iw{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C=0∧v.A=1∧1≤v.D∧3≤v.R∧v.R≤3∧v.R≤v.Q+2∧v.Q+2≤v.R∧v.Q+1≤v.U∧v.Q+1≤v.V):w.A=v.Q:=by exact JZ 0 3 8 [l,u,l,u,l,u,d,u,d,e] m
lemma ix{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C=0∧v.A=1∧1≤v.D∧v.R≤3∧v.Q+2≤v.R∧v.Q+1≤v.U∧v.V≤v.Q∧v.Q+1≤2*v.V):w.B=v.Q∧w.E=v.Q∧w.K=2∧w.A+w.F+w.I+w.M=0:=by exact JZ 0 3 8 [l,u,l,u,l,u,d,d,e] m
lemma iy{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C=0∧v.A=1∧1≤v.D∧3≤v.R∧v.R≤3∧v.R≤v.Q+2∧v.Q+2≤v.R∧v.Q+1≤v.U∧2*v.V≤v.Q):w.A+v.V=v.Q:=by exact JZ 0 3 8 [l,u,l,u,l,u,d,d,d,e] m
lemma iz{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C=0∧v.A=1∧1≤v.D∧3≤v.R∧v.R≤3∧v.R≤v.Q+2∧v.Q+2≤v.R∧v.U≤1∧v.Q≤v.V∧v.V≤v.Q):w.B+1=v.U+v.V∧w.D=v.Q∧w.K=2∧w.A+w.C+w.E+w.F+w.I+w.M=0:=by exact JZ 0 3 8 [l,u,l,u,l,l,u,l,e] m
lemma iA{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧2≤v.R∧v.Q≤1∧2≤v.Q+v.U∧v.Q+v.U≤2∧v.Q≤v.V∧v.V≤v.Q):w.B+1=v.U+v.V∧w.F+v.Q=2∧w.I+2=v.R∧w.K=2∧w.A+w.C+w.E+w.M=0:=by exact JZ 0 2 8 [l,u,d,d,u,l,u,l,e] m
lemma iB{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧2≤v.R∧v.R≤2∧v.R≤v.Q∧v.Q≤v.R∧v.U+1≤v.Q∧v.Q≤v.V):w.A+1=v.Q∧w.B+v.Q=v.V∧w.C=v.U∧w.E=v.U∧w.H=v.R∧w.K=2∧w.F+w.I+w.M=0:=by exact JZ 0 2 8 [l,u,l,u,l,d,u,u,d,e] m
lemma iC{v w:CV}(m:N0 v w)(g:v.M+v.B+v.D+v.H=0∧v.A=1∧1≤v.C∧2≤v.R∧v.R≤2∧v.R≤v.Q∧v.Q≤v.R∧v.Q≤v.V∧v.V≤v.Q):w.A+1=v.U+v.V∧w.D=v.Q∧w.K=2∧w.B+w.C+w.E+w.F+w.I+w.M=0:=by exact JZ 0 2 8 [l,u,l,u,l,l,u,h,l,e] m
lemma iD{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.I+v.E+v.F=0∧v.A=1∧1≤v.D∧1≤v.K∧v.R≤2∧2≤v.Q+v.U):w.A=v.V+1:=by exact JZ 0 3 8 [l,d,u,d,u,h,d,l,l,e] m
lemma iE{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧v.R≤2∧v.Q+1≤v.R∧v.R≤v.Q+v.U∧v.Q+v.U≤v.R∧v.Q≤v.V∧v.V≤v.Q):w.B+1=v.U+v.V∧w.D=v.Q∧w.F+v.Q=v.R∧w.K=2∧w.A+w.C+w.E+w.I+w.M=0:=by exact JZ 0 2 8 [l,u,l,d,u,l,u,l,e] m
lemma iF{v w:CV}(m:N0 v w)(g:v.A+v.B+v.C=0∧v.M=1∧1≤v.D∧2≤v.U∧1≤v.V:=by omega):w.B=v.V∧w.D+1=v.U∧w.E=1∧w.F=v.Q∧w.I=v.R∧w.K=1∧w.A+w.C+w.H+w.M=0:=by exact JZ 0 3 9 [l,u,u,l,u,d,u,l,e] m
lemma iG{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.E+v.F=0∧v.A=1∧v.M=1∧1≤v.H∧v.R≤1∧2≤v.Q∧v.U≤1):w.C=v.V+1∧w.E=v.U∧w.K=v.R+1∧w.A+w.B+w.D+w.M=0:=by exact JZ 0 6 9 [l,d,u,u,d,d,l,e] m
lemma iH{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.E+v.F=0∧v.A=1∧v.M=1∧1≤v.H∧v.R≤1∧2≤v.R+v.Q∧v.Q+v.U≤2):w.C+1=v.Q+v.U+v.V∧w.F+v.Q=2∧w.H+2=v.R+v.Q∧w.K=v.R+1∧w.A+w.B+w.D+w.E+w.M=0:=by exact JZ 0 6 9 [l,d,u,d,u,l,l,e] m
lemma iI{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.E+v.F=0∧v.A=1∧v.M=1∧1≤v.H∧v.R≤1∧2≤v.R+v.Q+v.U∧v.Q+v.U+v.V≤1):w.D+1=v.R+v.Q+v.U+v.V∧w.H+v.R+v.Q=2∧w.I=v.Q∧w.K=v.R+1∧w.A+w.B+w.C+w.E+w.F+w.M=0:=by exact JZ 0 6 9 [l,d,d,u,l,l,e] m
lemma iJ{v w:CV}(m:N0 v w)(g:v.A+v.M+v.K+v.D+v.H=0∧1≤v.B∧1≤v.I∧v.R≤1∧1≤v.U+v.V):w.B=v.U+v.V∧w.E=1∧w.F+1=v.Q∧w.K=v.R∧w.A+w.C+w.D+w.H+w.I+w.M=0:=by exact JZ 0 1 7 [h,u,l,l,d,u,h,l,e] m
lemma iK{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.I=0∧1≤v.D∧1≤v.K∧v.Q+2≤v.U∧v.Q+v.V≤0):w.D+1=v.U+v.V∧w.E=v.Q+1∧w.I+1=v.R∧w.A+w.B+w.C+w.F+w.K+w.M=0:=by exact JZ 0 3 8 [h,l,d,u,h,d,e] m
abbrev R287(v w:CV):Prop:=1≤v.B∧v.R≤1∧w.A=1∧w.B+2=v.V∧w.C=2∧w.E=2∧w.F+2=v.Q∧w.H=v.R∧w.I+v.R=2∧w.K=v.R∧w.M=1
lemma iL{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧v.R≤1∧2≤v.Q∧2≤v.U∧2≤v.V):R287 v w:=by exact ⟨g.2.2.1,g.2.2.2.1,JZ 0 1 9 [d,d,u,u,d,u,d,u,d,e] m⟩
abbrev R288(v w:CV):Prop:=v.B+v.K=0∧w.A=1∧w.B+2=v.R+v.V∧w.C+v.R=2∧w.E+v.R=2∧w.F+2=v.R+v.Q∧w.I+v.R=1∧w.K=v.R+2∧w.H+w.M=0
lemma iM{v w:CV}(m:N0 v w)(g:v.B+v.K=0∧v.A=1∧v.M=1∧1≤v.C∧2≤v.R+v.Q∧2≤v.R+v.U∧2≤v.R+v.V):R288 v w:=by exact ⟨g.1,JZ 0 2 9 [l,d,u,h,d,u,d,u,d,e] m⟩
abbrev R289(v w:CV):Prop:=v.U≤1∧w.A=1∧w.B+2=v.V∧w.C=v.U∧w.D+v.U=2∧w.E=v.U∧w.F+2=v.Q∧w.H=2∧w.I+2=v.R∧w.K=2∧w.M=1
lemma iN{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧2≤v.Q∧v.U≤1∧2≤v.V):R289 v w:=by exact ⟨g.2.2.2.2.2.1,JZ 0 1 9 [d,u,d,u,d,d,u,u,d,e] m⟩
lemma iO{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧1≤v.R∧v.R≤1∧v.R+1≤v.Q∧v.U≤v.R∧v.R+1≤v.V):w.A=v.R∧w.B+v.R+1=v.V∧w.C=v.U∧w.D+v.U=v.R+1∧w.E=v.U∧w.F+v.R+1=v.Q∧w.H=v.R∧w.K=3∧w.I+w.M=0:=by exact JZ 0 2 9 [l,u,l,u,d,d,u,u,d,e] m
lemma iP{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧v.Q≤1∧2≤v.U∧2≤v.V∧v.V≤2):w.A+1=v.V∧w.C=2∧w.D+2=v.U∧w.E=v.Q∧w.F+v.Q=2∧w.H=v.Q∧w.K=2∧w.M=1∧w.B=0:=by exact JZ 0 1 9 [d,u,d,d,u,u,d,u,l,e] m
lemma iQ{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧2≤v.Q∧v.Q≤2∧v.U+1≤v.Q∧v.Q≤v.V):w.A+1=v.Q∧w.B+v.Q=v.V∧w.C=v.U∧w.D+v.U=v.Q∧w.E=v.U∧w.H=3∧w.I+3=v.R∧w.K=1∧w.M=1∧w.F=0:=by exact JZ 0 1 8 [d,u,d,u,l,d,u,u,d,e] m
lemma iR{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧v.Q≤1∧2≤v.U∧v.U≤2∧v.U≤v.V∧v.V≤v.U):w.A+1=v.V∧w.C=v.U∧w.E=v.Q∧w.F+v.Q=2∧w.H=v.Q+1∧w.K=1∧w.M=1∧w.B+w.D=0:=by exact JZ 0 1 8 [d,u,d,d,u,u,l,u,l,e] m
lemma iS{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧v.R≤2∧v.R≤v.Q∧v.R≤v.U∧v.R≤v.V):w.A+1=v.R∧w.B+v.R=v.V∧w.C=v.R∧w.E=v.R∧w.H=v.R∧w.K=2∧w.M=1∧w.I=0:=by exact JZ 0 1 9 [d,u,l,u,d,u,d,u,d,e] m
lemma iT{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧v.R≤2∧v.R≤v.Q∧v.R≤v.U∧v.R≤v.V∧v.V≤v.R):w.A+1=v.V∧w.C=v.R∧w.E=v.R∧w.H=v.R∧w.K=2∧w.M=1∧w.B+w.I=0:=by exact JZ 0 1 9 [d,u,l,u,d,u,d,u,l,e] m
lemma iU{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧v.R≤2∧v.R≤v.Q∧v.R≤v.U∧v.V+1≤v.R∧v.R≤2*v.V):w.B+1=v.R∧w.E=v.R∧w.M=1∧w.A+w.I=0:=by exact JZ 0 1 9 [d,u,l,u,d,u,d,d,e] m
lemma iV{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧v.R≤2∧v.Q+1≤v.R∧v.R≤v.U∧v.R≤v.V∧v.V≤v.R):w.A+1=v.V∧w.C=v.R∧w.E=v.Q∧w.F+v.Q=v.R∧w.H=v.Q∧w.K=2∧w.M=1∧w.B+w.I=0:=by exact JZ 0 1 9 [d,u,l,d,u,u,d,u,l,e] m
lemma iW{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧v.R≤2∧v.Q+1≤v.R∧v.R≤v.U∧v.V+1≤v.R∧v.R≤2*v.V):w.B+1=v.R∧w.C=v.V∧w.D+v.R=v.U∧w.E=v.Q∧w.F+v.Q=v.R∧w.H=v.Q∧w.M=1∧w.A+w.I=0:=by exact JZ 0 1 9 [d,u,l,d,u,u,d,d,e] m
lemma iX{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧v.R≤3∧v.R≤v.Q+1∧v.Q+1≤v.R∧v.Q≤v.U∧v.Q≤v.V):w.A+1=v.Q:=by exact JZ 0 1 8 [d,u,l,u,l,u,d,u,d,e] m
lemma iY{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧v.R≤3∧v.Q+2≤v.R∧v.R≤v.U+1∧v.R≤v.V+1∧v.V+1≤v.R):w.A+1=v.V:=by exact JZ 0 1 8 [d,u,l,d,u,u,d,u,l,e] m
lemma iZ{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤3∧v.Q+2≤v.R∧v.R≤v.U+1∧v.V+2≤v.R∧v.R≤2*v.V+1):w.B+2=v.R∧w.C=v.V∧w.D+v.R=v.U+1∧w.E=v.Q∧w.F+v.Q+1=v.R∧w.H=v.Q+1∧w.M=1∧w.A+w.I=0:=by exact JZ 0 1 8 [d,u,l,d,u,u,d,d,e] m
abbrev R302(v w:CV):Prop:=v.B+v.C+v.K=0∧1≤v.D∧w.A=v.R+v.Q∧w.B+v.Q+1=v.V∧w.C=v.Q+1∧w.D+v.Q+1=v.U∧w.E=v.Q∧w.I+v.R=2∧w.K=v.R+1∧w.F+w.H+w.M=0
lemma j0{v w:CV}(m:N0 v w)(g:v.B+v.C+v.K=0∧v.A=1∧v.M=1∧1≤v.D∧1≤v.R+v.Q∧v.R+v.Q≤1∧v.Q+1≤v.U∧v.Q+1≤v.V):R302 v w:=by exact ⟨g.1,g.2.2.2.1,JZ 0 3 9 [l,d,u,h,l,u,d,u,d,e] m⟩
lemma j1{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.K=0∧v.A=1∧v.M=1∧1≤v.E∧v.R+v.Q≤1∧1≤v.R+v.U∧2≤v.R+v.V):w.A=1∧w.B+2=v.R+v.V∧w.C+v.R=1∧w.D+1=v.R+v.U∧w.E=v.Q∧w.H+v.R+v.Q=2∧w.I=v.Q∧w.K=v.R+1∧w.F+w.M=0:=by exact JZ 0 4 9 [l,d,d,u,h,u,d,u,d,e] m
lemma j2{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧2≤v.Q∧v.U≤1∧2≤v.U+v.V∧v.V≤1):w.B+1=v.U+v.V∧w.D+v.U=2∧w.E=v.U∧w.H=3∧w.M=1∧w.A+w.C=0:=by exact JZ 0 1 8 [d,u,d,u,d,d,u,l,e] m
lemma j3{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧2≤v.Q∧v.U≤1∧2≤v.U+v.V∧v.V≤1):w.B+1=v.U+v.V∧w.E=v.U∧w.I+v.R=3∧w.M=1∧w.A+w.C=0:=by exact JZ 0 1 8 [d,d,u,u,d,d,u,l,e] m
lemma j4{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧1≤v.K∧v.R≤1∧2≤v.Q∧v.U≤1∧2≤v.U+v.V∧v.V≤1):w.B+1=v.U+v.V∧w.D+v.U=2∧w.E=v.U∧w.F+2=v.Q∧w.H=v.R∧w.I+v.R=2∧w.K=v.R∧w.A+w.C+w.M=0:=by exact JZ 0 2 8 [l,d,u,u,d,d,u,l,e] m
lemma j5{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧v.Q≤2∧v.U≤v.Q∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.C=v.V∧w.E=v.Q∧w.H=3∧w.M=1∧w.A+w.D+w.F=0:=by exact JZ 0 1 8 [d,u,d,u,l,u,l,d,e] m
lemma j6{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧v.Q≤2∧v.U≤v.Q∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.C=v.V∧w.E=v.Q∧w.I+v.R=3∧w.M=1∧w.A+w.D+w.F=0:=by exact JZ 0 1 8 [d,d,u,u,l,u,l,d,e] m
lemma j7{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧1≤v.K∧v.R≤1∧v.Q≤2∧v.U≤v.Q∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.C=v.V∧w.E=v.Q∧w.I+v.R=2∧w.K=v.R∧w.A+w.D+w.F+w.M=0:=by exact JZ 0 2 8 [l,d,u,u,l,u,l,d,e] m
lemma j8{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧2≤v.Q∧v.Q≤2∧v.Q≤v.U∧v.Q≤v.V):w.A+1=v.Q∧w.C=v.Q∧w.D+v.Q=v.U∧w.E=v.Q∧w.H=2∧w.K=2∧w.M=1∧w.F=0:=by exact JZ 0 1 9 [d,u,d,u,l,u,d,u,d,e] m
lemma j9{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧v.Q≤2∧v.Q≤v.U∧v.V+1≤v.Q∧v.Q≤2*v.V):w.B+1=v.Q∧w.C=v.V∧w.E=v.Q∧w.K=2∧w.M=1∧w.A+w.F=0:=by exact JZ 0 1 9 [d,u,d,u,l,u,d,d,e] m
lemma ja{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧v.R≤1∧2≤v.Q∧v.Q≤2∧v.Q≤v.U∧v.Q≤v.V):w.A+1=v.Q∧w.C=v.Q∧w.D+v.Q=v.U∧w.E=v.Q∧w.H=v.R∧w.K=v.R∧w.M=1∧w.F=0:=by exact JZ 0 1 9 [d,d,u,u,l,u,d,u,d,e] m
lemma jb{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧v.R≤1∧v.Q≤2∧v.Q≤v.U∧v.V+1≤v.Q∧v.Q≤2*v.V):w.B+1=v.Q∧w.C=v.V∧w.E=v.Q∧w.K=v.R∧w.M=1∧w.A+w.F=0:=by exact JZ 0 1 9 [d,d,u,u,l,u,d,d,e] m
lemma jc{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧v.R≤1∧2≤v.R+v.Q∧v.Q≤1∧2≤v.U∧2≤v.V):w.A=1∧w.C=2∧w.D+2=v.U∧w.E=v.Q∧w.F+v.Q=2∧w.H+2=v.R+v.Q∧w.K=v.R∧w.M=1:=by exact JZ 0 1 9 [d,d,u,d,u,u,d,u,d,e] m
lemma jd{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧v.R≤1∧2≤v.R+v.Q∧v.Q≤1∧2≤v.U∧v.V≤1∧2≤2*v.V):w.B=1∧w.C=v.V∧w.E=v.Q∧w.K=v.R∧w.M=1∧w.A=0:=by exact JZ 0 1 9 [d,d,u,d,u,u,d,d,e] m
lemma je{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧v.R≤1∧2≤v.R+v.Q∧v.Q≤1∧2≤v.U∧2*v.V≤1):w.A+v.V=1∧w.B=v.V∧w.C=v.V∧w.D+2=v.U∧w.E=v.Q∧w.F+v.Q=2∧w.H+2=v.R+v.Q∧w.I+v.R=2∧w.K=v.R∧w.M=1:=by exact JZ 0 1 9 [d,d,u,d,u,u,d,d,d,e] m
lemma jf{v w:CV}(m:N0 v w)(g:v.B+v.K=0∧v.A=1∧v.M=1∧1≤v.C∧2≤v.R+v.Q∧v.R+v.Q≤2∧v.Q≤v.U∧v.Q≤v.V):w.A+1=v.R+v.Q∧w.C=v.Q∧w.D+v.Q=v.U∧w.E=v.Q∧w.I+v.R=1∧w.K=v.R+2∧w.F+w.H+w.M=0:=by exact JZ 0 2 9 [l,d,u,h,l,u,d,u,d,e] m
lemma jg{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.C∧v.R+v.Q≤2∧v.Q≤v.U∧v.V+1≤v.Q∧v.Q≤2*v.V):w.B+1=v.R+v.Q∧w.C=v.V∧w.D+v.Q=v.U∧w.E=v.Q∧w.K=v.R+2∧w.A+w.F+w.H+w.M=0:=by exact JZ 0 2 9 [l,d,u,h,l,u,d,d,e] m
lemma jh{v w:CV}(m:N0 v w)(g:v.B+v.C+v.K=0∧v.A=1∧v.M=1∧1≤v.D∧v.R+v.Q≤1∧v.Q+1≤v.U∧v.V≤v.Q∧v.Q+1≤2*v.V):w.B=v.R+v.Q∧w.C=v.V∧w.D+v.Q+1=v.U∧w.E=v.Q∧w.K=v.R+1∧w.A+w.F+w.H+w.M=0:=by exact JZ 0 3 9 [l,d,u,h,l,u,d,d,e] m
lemma ji{v w:CV}(m:N0 v w)(g:v.B+v.C+v.K=0∧v.A=1∧v.M=1∧1≤v.D∧1≤v.R+v.Q∧v.R+v.Q≤1∧v.Q+1≤v.U∧2*v.V≤v.Q):w.A+v.V=v.R+v.Q∧w.B=v.V∧w.C=v.V∧w.D+v.Q+1=v.U∧w.E=v.Q∧w.I+v.R=2∧w.K=v.R+1∧w.F+w.H+w.M=0:=by exact JZ 0 3 9 [l,d,u,h,l,u,d,d,d,e] m
lemma jj{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧2≤v.R∧v.Q≤2∧v.U≤v.Q∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.E=v.Q∧w.H=2∧w.K=2∧w.A+w.D+w.F+w.M=0:=by exact JZ 0 2 8 [l,u,d,u,l,u,l,d,e] m
lemma jk{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧2≤v.Q∧2≤v.U∧v.U≤2∧v.U≤v.V∧v.V≤v.U):w.A+1=v.V∧w.C=v.U∧w.E=2∧w.H=2∧w.K=2∧w.M=1∧w.B+w.D=0:=by exact JZ 0 1 9 [d,u,d,u,d,u,l,u,l,e] m
lemma jl{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧1≤v.R∧v.R≤1∧v.R+1≤v.Q∧v.R+1≤v.U∧v.U≤v.R+1∧v.U≤v.V∧v.V≤v.U):w.A+1=v.V∧w.C=v.U∧w.E=v.R+1∧w.H=v.R∧w.K=3∧w.B+w.D+w.I+w.M=0:=by exact JZ 0 2 9 [l,u,l,u,d,u,l,u,l,e] m
lemma jm{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧1≤v.R∧2≤v.Q∧2≤v.U∧v.U≤2∧v.U≤v.V):w.A+1=v.U∧w.C=v.U∧w.E=2∧w.H=1∧w.K=3∧w.D+w.M=0:=by exact JZ 0 2 9 [l,u,d,u,d,u,l,u,d,e] m
lemma jn{v w:CV}(m:N0 v w)(g:v.B+v.C=0∧v.A=1∧v.M=1∧1≤v.D∧v.R≤1∧1≤v.Q∧v.Q≤1∧v.Q+1≤v.U∧v.U≤v.Q+1∧v.U≤v.V∧v.V≤v.U):w.A+1=v.V∧w.C=v.U∧w.E=v.Q∧w.H=v.R∧w.I+v.R=2∧w.K=v.R+1∧w.B+w.D+w.F+w.M=0:=by exact JZ 0 3 9 [l,d,u,u,l,u,l,u,l,e] m
lemma jo{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧v.R≤1∧v.Q≤v.R∧v.R+1≤v.U∧v.R+1≤v.V∧v.V≤v.R+1):w.A+1=v.V∧w.C=v.R+1∧w.D+v.R+1=v.U∧w.E=v.Q∧w.F+v.Q=v.R+1∧w.H+1=v.Q∧w.K=3∧w.B+w.I+w.M=0:=by exact JZ 0 2 9 [l,u,l,d,u,u,d,u,l,e] m
lemma jp{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧2≤v.Q∧v.U≤2∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.C=v.V∧w.E=2∧w.F+2=v.Q∧w.H=3∧w.M=1∧w.A+w.D=0:=by exact JZ 0 1 8 [d,u,d,u,d,u,l,d,e] m
lemma jq{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧2≤v.Q∧v.U≤2∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.C=v.V∧w.E=2∧w.F+2=v.Q∧w.I+v.R=3∧w.M=1∧w.A+w.D=0:=by exact JZ 0 1 8 [d,d,u,u,d,u,l,d,e] m
lemma jr{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧1≤v.K∧v.R≤1∧2≤v.Q∧v.U≤2∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.C=v.V∧w.E=2∧w.F+2=v.Q∧w.I+v.R=2∧w.K=v.R∧w.A+w.D+w.M=0:=by exact JZ 0 2 8 [l,d,u,u,d,u,l,d,e] m
lemma js{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C=0∧v.A=1∧1≤v.D∧v.R≤1∧v.R≤v.Q∧v.U≤v.R+1∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.C=v.V∧w.E=v.R∧w.I=2∧w.A+w.D+w.K+w.M=0:=by exact JZ 0 3 8 [l,l,u,u,d,u,l,d,e] m
lemma jt{v w:CV}(m:N0 v w)(g:v.A+v.B+v.K=0∧v.M=1∧1≤v.C∧v.R+2≤v.Q∧1≤v.R+v.U+v.V∧v.R+v.V≤0):w.D=v.R+v.U+v.V∧w.F+v.R+1=v.Q∧w.H=v.R+1∧w.K=1∧w.A+w.B+w.C+w.E+w.I+w.M=0:=by exact JZ 0 2 9 [l,u,h,d,u,l,e] m
lemma ju{v w:CV}(m:N0 v w)(g:v.A+v.B+v.K=0∧v.M=1∧1≤v.C∧v.R+2≤v.Q∧1≤v.R+v.V):w.B=v.R+v.V∧w.D=v.U∧w.F+v.R+1=v.Q∧w.H=v.R+1∧w.K=1∧w.A+w.C+w.E+w.I+w.M=0:=by exact JZ 0 2 9 [l,u,h,d,u,l,u,l,e] m
lemma jv{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.E+v.K=0∧v.A=1∧v.M=1∧1≤v.F∧v.R+v.Q≤1∧2≤v.R+v.U∧v.R+v.U≤2∧v.R+v.V≤1):w.C+1=v.R+v.U+v.V∧w.E=v.Q∧w.H+v.R+v.Q=2∧w.K=v.R+1∧w.A+w.B+w.D+w.F+w.M=0:=by exact JZ 0 5 9 [l,d,d,u,h,u,l,e] m
lemma jw{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.E+v.K=0∧v.A=1∧v.M=1∧v.R+v.Q≤1∧2≤v.R+v.U∧v.R+v.U≤2∧2≤v.R+v.V):w.B+1=v.R+v.V∧w.C=v.U∧w.E=v.Q∧w.K=v.R+1∧w.A+w.D+w.F+w.M=0:=by exact JZ 0 5 9 [l,d,d,u,h,u,l,u,e] m
lemma jx{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.E+v.F+v.K=0∧v.A=1∧v.M=1∧v.R+v.Q≤1∧2≤v.R+v.U∧v.R+v.U≤2):w.B+1=v.R+v.U+v.V∧w.E=v.Q∧w.I=v.Q∧w.K=v.R+1∧w.A+w.C+w.D+w.F+w.M=0:=by exact JZ 0 6 9 [l,d,d,u,h,u,l,l,e] m
lemma jy{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧v.R≤1∧2≤v.Q∧2≤v.U∧2≤v.V∧v.V≤2):w.A+1=v.V∧w.C=2∧w.E=2∧w.F+2=v.Q∧w.H=v.R∧w.I+v.R=2∧w.K=v.R∧w.M=1∧w.B=0:=by exact JZ 0 1 9 [d,d,u,u,d,u,d,u,l,e] m
lemma jz{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧v.R≤1∧2≤v.Q∧v.U≤1∧2≤v.V∧v.V≤2):w.A+1=v.V∧w.C=v.U∧w.D+v.U=2∧w.E=v.U∧w.F+2=v.Q∧w.H=v.R∧w.I+v.R=2∧w.K=v.R∧w.M=1∧w.B=0:=by exact JZ 0 1 9 [d,d,u,u,d,d,u,u,l,e] m
lemma jA{v w:CV}(m:N0 v w)(g:v.B+v.K=0∧v.A=1∧v.M=1∧1≤v.C∧2≤v.R+v.Q∧2≤v.R+v.U∧2≤v.R+v.V∧v.R+v.V≤2):w.A+1=v.R+v.V∧w.C+v.R=2∧w.E+v.R=2∧w.F+2=v.R+v.Q∧w.I+v.R=1∧w.K=v.R+2∧w.B+w.H+w.M=0:=by exact JZ 0 2 9 [l,d,u,h,d,u,d,u,l,e] m
lemma jB{v w:CV}(m:N0 v w)(g:v.B+v.K=0∧v.A=1∧v.M=1∧1≤v.C∧2≤v.R+v.Q∧v.R+v.U≤1∧2≤v.R+v.V∧v.R+v.V≤2):w.A+1=v.R+v.V∧w.C=v.U∧w.D+v.R+v.U=2∧w.E=v.U∧w.F+2=v.R+v.Q∧w.I+v.R=1∧w.K=v.R+2∧w.B+w.H+w.M=0:=by exact JZ 0 2 9 [l,d,u,h,d,d,u,u,l,e] m
lemma jC{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧1≤v.R∧v.Q≤1∧2≤v.U∧2≤v.V∧v.V≤2):w.A+1=v.V∧w.C=2∧w.D+2=v.U∧w.E=v.Q∧w.F+v.Q=2∧w.H+1=v.Q∧w.K=3∧w.B+w.M=0:=by exact JZ 0 2 9 [l,u,d,d,u,u,d,u,l,e] m
lemma jD{v w:CV}(m:N0 v w)(g:v.B+v.C=0∧v.A=1∧v.M=1∧1≤v.D∧v.R≤2∧v.R≤v.Q+1∧v.R≤v.U∧v.V+1≤v.R∧v.R≤2*v.V):w.B+1=v.R∧w.C=v.V∧w.D+v.R=v.U∧w.E+1=v.R∧w.H=v.R∧w.K=3∧w.A+w.I+w.M=0:=by exact JZ 0 3 9 [l,u,l,u,d,u,d,d,e] m
lemma jE{v w:CV}(m:N0 v w)(g:v.B+v.C=0∧v.A=1∧v.M=1∧1≤v.D∧v.R≤2∧v.R≤v.Q+v.U∧v.Q+v.V+1≤v.R∧v.R≤v.Q+2*v.V):w.B+1=v.R∧w.C=v.V∧w.D+v.R=v.Q+v.U∧w.F+v.Q+1=v.R∧w.H=v.Q+1∧w.K=3∧w.A+w.E+w.I+w.M=0:=by exact JZ 0 3 9 [l,u,l,d,u,h,d,d,e] m
lemma jF{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧1≤v.R∧v.R≤1∧v.R+1≤v.Q∧v.Q≤v.R+1∧v.Q≤v.U∧v.U≤v.Q∧v.U≤v.V∧v.V≤v.U):w.A+1=v.V∧w.C=v.U∧w.E=v.Q∧w.H=v.R∧w.K=3∧w.B+w.D+w.F+w.I+w.M=0:=by exact JZ 0 2 9 [l,u,l,u,l,u,l,u,l,e] m
lemma jG{v w:CV}(m:N0 v w)(g:v.B+v.C=0∧v.A=1∧v.M=1∧1≤v.D∧v.R≤1∧v.Q≤1∧v.Q+1≤v.U∧v.V≤v.Q∧v.Q+1≤2*v.V):w.B=v.Q∧w.C=v.V∧w.E=v.Q∧w.I+v.R=2∧w.K=v.R+1∧w.A+w.F+w.M=0:=by exact JZ 0 3 9 [l,d,u,u,l,u,d,d,e] m
lemma jH{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧2≤v.R∧2≤v.Q∧v.Q≤2∧v.U+1≤v.Q∧v.Q≤v.V∧v.V≤v.Q):w.A+1=v.V∧w.C=v.U∧w.D+v.U=v.Q∧w.E=v.U∧w.H=2∧w.I+2=v.R∧w.K=2∧w.B+w.F+w.M=0:=by exact JZ 0 2 8 [l,u,d,u,l,d,u,u,l,e] m
lemma jI{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C=0∧v.A=1∧1≤v.D∧1≤v.K∧v.R≤2∧v.Q≤1∧v.U≤v.Q+1∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.C=v.V∧w.E=v.Q∧w.H=v.R∧w.I+v.R=3∧w.K+1=v.R∧w.A+w.D+w.F+w.M=0:=by exact JZ 0 3 8 [l,d,u,u,l,u,l,d,e] m
lemma jJ{v w:CV}(m:N0 v w)(g:v.B+v.C+v.K=0∧v.A=1∧v.M=1∧1≤v.D∧1≤v.R+v.Q∧v.R+v.Q≤1∧v.Q+1≤v.U∧v.Q+1≤v.V∧v.V≤v.Q+1):w.A+1=v.R+v.V∧w.C=v.Q+1∧w.D+v.Q+1=v.U∧w.E=v.Q∧w.I+v.R=2∧w.K=v.R+1∧w.B+w.F+w.H+w.M=0:=by exact JZ 0 3 9 [l,d,u,h,l,u,d,u,l,e] m
lemma jK{v w:CV}(m:N0 v w)(g:v.B+v.C+v.K=0∧v.A=1∧v.M=1∧1≤v.D∧v.R+v.Q≤1∧v.U≤v.Q∧v.Q+1≤v.V∧v.V≤v.Q+1):w.A+1=v.R+v.V∧w.C=v.U∧w.D+v.U=v.Q+1∧w.E+1=v.U∧w.I+v.R=2∧w.K=v.R+1∧w.B+w.F+w.H+w.M=0:=by exact JZ 0 3 9 [l,d,u,h,l,d,u,u,l,e] m
lemma jL{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.K=0∧v.A=1∧v.M=1∧1≤v.E∧v.R+v.Q≤1∧1≤v.R+v.U∧v.R+v.U≤1∧v.U+1≤v.V∧v.V≤v.U+1):w.A+1=v.R+v.V∧w.C=v.U∧w.E=v.Q∧w.H+v.R+v.Q=2∧w.I=v.Q∧w.K=v.R+1∧w.B+w.D+w.F+w.M=0:=by exact JZ 0 4 9 [l,d,d,u,h,u,l,u,l,e] m
lemma jM{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.E+v.H+v.K=0∧v.A=1∧v.M=1∧v.R+v.Q≤1∧2≤v.R+v.U+v.V):w.B+1=v.R+v.U+v.V∧w.D=v.Q∧w.F+v.R+v.Q=2∧w.I=v.Q∧w.K=v.R+1∧w.A+w.C+w.E+w.H+w.M=0:=by exact JZ 0 5 9 [l,d,d,l,u,h,u,h,e] m
lemma jN{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧1≤v.K∧v.R≤1∧2≤v.Q∧v.U+v.V≤1∧2≤v.U+2*v.V):w.C=1∧w.F+2=v.Q∧w.I+v.R=2∧w.K=v.R∧w.A+w.B+w.M=0:=by exact JZ 0 2 8 [l,d,u,u,d,d,d,e] m
lemma jO{v w:CV}(m:N0 v w)(g:v.M+v.B+v.E+v.F=0∧v.A=1∧1≤v.C∧1≤v.K∧v.R≤1∧2≤v.Q∧v.U≤1∧2≤2*v.U):w.B=v.V+1∧w.E=v.U∧w.H=v.R∧w.I+v.R=2∧w.K=v.R∧w.A+w.C+w.D+w.M=0:=by exact JZ 0 2 8 [l,d,u,u,d,d,l,l,e] m
lemma jP{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧1≤v.K∧v.R≤1∧2≤v.Q∧v.Q≤2∧v.U+1≤v.Q∧v.Q≤v.U+v.V∧v.V≤1):w.B+1=v.U+v.V∧w.D+v.U=v.Q∧w.E=v.U∧w.H=v.R∧w.I+v.R=2∧w.K=v.R∧w.A+w.C+w.F+w.M=0:=by exact JZ 0 2 8 [l,d,u,u,l,d,u,l,e] m
lemma jQ{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧v.Q≤2∧v.U≤v.Q∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.C=v.V∧w.E=v.Q∧w.K=2∧w.M=1∧w.A+w.D+w.F=0:=by exact JZ 0 1 9 [d,u,d,u,l,u,l,d,e] m
lemma jR{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧v.R≤1∧v.Q≤2∧v.U≤v.Q∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.C=v.V∧w.E=v.Q∧w.K=v.R∧w.M=1∧w.A+w.D+w.F=0:=by exact JZ 0 1 9 [d,d,u,u,l,u,l,d,e] m
lemma jS{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.C∧v.R+v.Q≤2∧v.U≤v.Q∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.R+v.U∧w.C=v.V∧w.E=v.Q∧w.K=v.R+2∧w.A+w.D+w.F+w.H+w.M=0:=by exact JZ 0 2 9 [l,d,u,h,l,u,l,d,e] m
lemma jT{v w:CV}(m:N0 v w)(g:v.D+v.H=0∧v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧2≤v.Q∧v.Q≤2∧v.Q≤v.V∧v.V≤v.Q):w.A+1=v.U+v.V∧w.D=v.Q∧w.H=2∧w.I+2=v.R∧w.K=2∧w.M=1∧w.B+w.C+w.E+w.F=0:=by exact JZ 0 1 9 [d,u,d,u,l,l,u,h,l,e] m
lemma jU{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧v.Q≤1∧v.U≤2∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.C=v.V∧w.E=v.Q∧w.K=2∧w.M=1∧w.A+w.D=0:=by exact JZ 0 1 9 [d,u,d,d,u,u,l,d,e] m
lemma jV{v w:CV}(m:N0 v w)(g:v.D+v.H=0∧v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧v.Q≤1∧2≤v.U+v.V∧v.U+v.V≤2):w.A+1=v.U+v.V∧w.D=v.Q∧w.E+v.Q+v.U=2∧w.F=v.U∧w.H=v.Q∧w.K=2∧w.M=1∧w.B+w.C=0:=by exact JZ 0 1 9 [d,u,d,d,d,u,u,h,l,e] m
lemma jW{v w:CV}(m:N0 v w)(g:v.D+v.H=0∧v.A=1∧v.M=1∧1≤v.B∧v.R≤1∧2≤v.Q∧v.Q≤2∧v.Q≤v.V∧v.V≤v.Q):w.A+1=v.U+v.V∧w.D=v.Q∧w.H=v.R∧w.I+v.R=2∧w.K=v.R∧w.M=1∧w.B+w.C+w.E+w.F=0:=by exact JZ 0 1 9 [d,d,u,u,l,l,u,h,l,e] m
lemma jX{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧v.R≤1∧2≤v.R+v.Q∧v.Q≤1∧v.U≤2∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.C=v.V∧w.E=v.Q∧w.H+2=v.R+v.Q∧w.K=v.R∧w.M=1∧w.A+w.D=0:=by exact JZ 0 1 9 [d,d,u,d,u,u,l,d,e] m
lemma jY{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧v.R≤1∧2≤v.R+v.Q∧v.Q+v.U≤1∧2≤v.U+v.V∧v.U+v.V≤2):w.A+1=v.U+v.V∧w.D=v.Q∧w.E+v.Q+v.U=2∧w.F=v.U∧w.H+2=v.R+v.Q∧w.I+v.R=2∧w.K=v.R∧w.M=1∧w.B+w.C=0:=by exact JZ 0 1 9 [d,d,u,d,d,u,u,h,l,e] m
lemma jZ{v w:CV}(m:N0 v w)(g:v.B+v.K+v.D+v.H=0∧v.A=1∧v.M=1∧1≤v.C∧2≤v.R+v.Q∧v.R+v.Q≤2∧v.Q≤v.V∧v.V≤v.Q):w.A+1=v.R+v.U+v.V∧w.D=v.Q∧w.I+v.R=1∧w.K=v.R+2∧w.B+w.C+w.E+w.F+w.H+w.M=0:=by exact JZ 0 2 9 [l,d,u,h,l,l,u,h,l,e] m
lemma l0{v w:CV}(m:N0 v w)(g:v.B+v.C+v.K=0∧v.A=1∧v.M=1∧1≤v.D∧v.R+v.Q≤1∧v.U≤v.Q+1∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.R+v.U∧w.C=v.V∧w.E=v.Q∧w.K=v.R+1∧w.A+w.D+w.F+w.H+w.M=0:=by exact JZ 0 3 9 [l,d,u,h,l,u,l,d,e] m
lemma l1{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.K+v.H=0∧v.A=1∧v.M=1∧1≤v.E∧v.R+v.Q≤1∧1≤v.R+v.Q+v.U∧v.Q+1≤v.V∧v.V≤v.Q+1):w.A+1=v.R+v.U+v.V∧w.D=v.Q∧w.H+v.R+v.Q=2∧w.I=v.Q∧w.K=v.R+1∧w.B+w.C+w.E+w.F+w.M=0:=by exact JZ 0 4 9 [l,d,d,u,h,l,u,h,l,e] m
lemma l2{v w:CV}(m:N0 v w)(g:v.B+v.C+v.E+v.F=0∧v.A=1∧v.M=1∧1≤v.D∧2≤v.R∧v.R≤2∧v.R≤v.Q+1∧v.R≤v.U):w.A+1=v.R+v.V∧w.D+v.R=v.U∧w.E+1=v.R∧w.H=v.R∧w.K=3∧w.B+w.C+w.I+w.M=0:=by exact JZ 0 3 9 [l,u,l,u,d,u,d,l,l,e] m
lemma l3{v w:CV}(m:N0 v w)(g:v.B+v.C+v.E+v.F=0∧v.A=1∧v.M=1∧1≤v.D∧v.R≤2∧v.Q+2≤v.R∧v.R≤v.Q+v.U):w.A+1=v.R+v.V∧w.D+v.R=v.Q+v.U∧w.F+v.Q+1=v.R∧w.K=3∧w.B+w.C+w.E+w.I+w.M=0:=by exact JZ 0 3 9 [l,u,l,d,u,h,d,l,l,e] m
lemma l4{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C=0∧v.A=1∧1≤v.D∧v.R≤3∧v.Q+3≤v.R∧v.R≤v.Q+v.U+1∧v.R≤v.Q+v.V+1):w.A+2=v.R∧w.C+v.Q+1=v.R∧w.F+v.Q+2=v.R∧w.H=v.Q+2∧w.K=2∧w.E+w.I+w.M=0:=by exact JZ 0 3 8 [l,u,l,d,u,h,d,u,d,e] m
lemma l5{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C=0∧v.A=1∧1≤v.D∧v.R≤3∧v.R≤v.Q+v.U+1∧v.Q+v.V+2≤v.R∧v.R≤v.Q+2*v.V+1):w.B+2=v.R∧w.C=v.V∧w.D+v.R=v.Q+v.U+1∧w.F+v.Q+2=v.R∧w.H=v.Q+2∧w.K=2∧w.A+w.E+w.I+w.M=0:=by exact JZ 0 3 8 [l,u,l,d,u,h,d,d,e] m
lemma l6{v w:CV}(m:N0 v w)(g:v.B+v.C=0∧v.A=1∧v.M=1∧1≤v.D∧v.R≤2∧v.R≤v.Q+1∧v.U≤v.R∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.C=v.V∧w.E+1=v.R∧w.H=v.R∧w.K=3∧w.A+w.D+w.I+w.M=0:=by exact JZ 0 3 9 [l,u,l,u,d,u,l,d,e] m
lemma l7{v w:CV}(m:N0 v w)(g:v.B+v.C=0∧v.A=1∧v.M=1∧1≤v.D∧v.R≤2∧v.Q+v.U≤v.R∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.Q+v.U∧w.C=v.V∧w.F+v.Q+1=v.R∧w.H=v.Q+1∧w.K=3∧w.A+w.D+w.E+w.I+w.M=0:=by exact JZ 0 3 9 [l,u,l,d,u,h,l,d,e] m
lemma l8{v w:CV}(m:N0 v w)(g:v.B+v.C+v.E+v.F=0∧v.A=1∧v.M=1∧1≤v.D∧v.R≤1∧1≤v.Q∧v.Q≤1∧v.Q+1≤v.U):w.A=v.Q+v.V∧w.D+v.Q+1=v.U∧w.E=v.Q∧w.H=v.R∧w.I+v.R=2∧w.K=v.R+1∧w.B+w.C+w.F+w.M=0:=by exact JZ 0 3 9 [l,d,u,u,l,u,d,l,l,e] m
lemma l9{v w:CV}(m:N0 v w)(g:v.A+v.D+v.H=0∧v.M=1∧1≤v.B∧1≤v.U+v.V):w.B=v.U+v.V∧w.F=v.Q∧w.I=v.R∧w.M=1∧w.A+w.C+w.D+w.E+w.H+w.K=0:=by exact JZ 0 1 9 [u,l,u,l,u,h,l,l,e] m
lemma la{v w:CV}(m:N0 v w)(g:v.B+v.C=0∧v.A=1∧v.M=1∧1≤v.D∧v.R≤1∧1≤v.Q∧v.Q≤1∧v.U≤1∧v.Q≤v.V∧v.V≤v.Q):w.B+1=v.U+v.V∧w.D=v.Q∧w.H=v.R∧w.I+v.R=2∧w.K=v.R+1∧w.A+w.C+w.E+w.F+w.M=0:=by exact JZ 0 3 9 [l,d,u,u,l,l,u,l,e] m
lemma lb{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.E+v.F=0∧v.A=1∧1≤v.D∧1≤v.K∧v.R≤2∧1≤v.Q∧v.Q≤1∧v.Q+1≤v.U∧v.U≤v.Q+1):w.A+1=v.U+v.V∧w.E=v.Q∧w.H=v.R∧w.I+v.R=3∧w.K+1=v.R∧w.B+w.C+w.D+w.F+w.M=0:=by exact JZ 0 3 8 [l,d,u,u,l,u,l,l,l,e] m
lemma lc{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D=0∧v.A=1∧1≤v.E∧1≤v.K∧v.R≤1∧1≤v.Q∧v.Q≤1∧v.R+v.Q≤v.U+1∧v.V≤1):w.B+2=v.R+v.Q+v.V∧w.E=v.Q∧w.F=v.R∧w.I=2∧w.A+w.C+w.H+w.K+w.M=0:=by exact JZ 0 4 8 [l,l,u,l,u,u,d,l,e] m
lemma ld{v w:CV}(m:N0 v w)(g:v.A+v.M+v.D+v.H=0∧1≤v.B∧1≤v.K∧v.R≤2∧1≤v.U+v.V):w.B=v.U+v.V∧w.F=v.Q∧w.H+1=v.R∧w.K=1∧w.A+w.C+w.D+w.E+w.I+w.M=0:=by exact JZ 0 1 8 [h,d,l,u,u,h,l,l,e] m
lemma le{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.E+v.F=0∧v.A=1∧1≤v.D∧1≤v.K∧v.R≤1∧v.R≤v.Q∧v.Q≤v.R∧v.Q+1≤v.U∧v.U≤v.Q+1):w.A+1=v.U+v.V∧w.E=v.Q∧w.H=v.R∧w.I=2∧w.B+w.C+w.D+w.F+w.K+w.M=0:=by exact JZ 0 3 8 [l,l,u,u,l,u,l,l,l,e] m
lemma lf{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D+v.K=0∧v.A=1∧1≤v.E∧1≤v.I∧v.Q≤2∧1≤v.U∧v.U≤1∧v.V≤1):w.B+1=v.R+v.U+v.V∧w.E=v.Q∧w.I+1=v.Q∧w.A+w.C+w.D+w.F+w.K+w.M=0:=by exact JZ 0 4 7 [l,l,d,u,h,u,l,l,e] m
lemma lg{v w:CV}(m:N0 v w)(g:v.A+v.B+v.K+v.D+v.H=0∧v.M=1∧1≤v.C∧v.R+2≤v.Q∧1≤v.R+v.U+v.V):w.B=v.R+v.U+v.V∧w.F+v.R+1=v.Q∧w.H=v.R+1∧w.K=1∧w.A+w.C+w.D+w.E+w.I+w.M=0:=by exact JZ 0 2 9 [l,u,h,d,u,h,l,l,e] m
lemma lh{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.E+v.F+v.H=0∧v.A=1∧v.M=1∧1≤v.I∧v.R+v.Q≤1):w.D=v.U+v.V+1∧w.I=v.Q∧w.K=v.R+1∧w.A+w.B+w.C+w.E+w.F+w.H+w.M=0:=by exact JZ 0 7 9 [l,d,d,l,l,l,e] m
lemma li{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.E+v.F=0∧1≤v.D∧1≤v.K∧v.R+v.U≤2):w.E=v.U+v.V∧w.F=v.Q∧w.H=v.R∧w.A+w.B+w.C+w.D+w.I+w.K+w.M=0:=by exact JZ 0 3 8 [h,l,l,u,u,e] m
abbrev R383(v w:CV):Prop:=w.A=1∧w.C=2∧w.D+2=v.U∧w.E=3∧w.F+3=v.Q∧w.H=2∧w.K=1∧w.M=1
lemma lj{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.I∧2≤v.R∧3≤v.Q∧2≤v.U∧2≤v.V):R383 v w:=by unfold R383;exact JZ 0 1 7 [d,u,d,u,d,u,d,u,d,e] m
lemma lk{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.I∧2≤v.R∧3≤v.Q∧2≤v.U∧v.V≤1∧2≤2*v.V):w.B=1∧w.C=v.V∧w.D+2=v.U∧w.E=3∧w.H=2∧w.M=1∧w.A=0:=by exact JZ 0 1 7 [d,u,d,u,d,u,d,d,e] m
abbrev R385(v w:CV):Prop:=v.U≤1∧w.A=1∧w.C=v.U∧w.D+v.U=2∧w.E=v.U+1∧w.F+3=v.Q∧w.H=2∧w.K=1∧w.M=1
lemma ll{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.I∧2≤v.R∧3≤v.Q∧v.U≤1∧2≤v.V):R385 v w:=by exact ⟨g.2.2.2.2.2.1,JZ 0 1 7 [d,u,d,u,d,d,u,u,d,e] m⟩
lemma lm{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.I∧2≤v.R∧3≤v.Q∧v.U≤1∧2≤v.U+v.V∧v.V≤1):w.B=1∧w.D+v.U=2∧w.E=v.U+1∧w.H=2∧w.I+2=v.R∧w.M=1∧w.A=0:=by exact JZ 0 1 7 [d,u,d,u,d,d,u,d,e] m
abbrev R387(v w:CV):Prop:=1≤v.B∧v.R≤1∧w.A=1∧w.C=2∧w.E=3∧w.F+3=v.Q∧w.H=v.R∧w.I+v.R=2∧w.K+1=v.R∧w.M=1
lemma ln{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.B∧1≤v.I∧v.R≤1∧3≤v.Q∧2≤v.U∧2≤v.V):R387 v w:=by exact ⟨g.2.2.1,g.2.2.2.2.1,JZ 0 1 7 [d,d,u,u,d,u,d,u,d,e] m⟩
lemma lo{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.B∧1≤v.I∧v.R≤1∧3≤v.Q∧2≤v.U∧v.V≤1∧2≤2*v.V):w.B=1∧w.C=v.V∧w.E=3∧w.M=1∧w.A=0:=by exact JZ 0 1 7 [d,d,u,u,d,u,d,d,e] m
abbrev R389(v w:CV):Prop:=1≤v.B∧v.R≤1∧v.U≤1∧w.A=1∧w.C=v.U∧w.D+v.U=2∧w.E=v.U+1∧w.F+3=v.Q∧w.H=v.R∧w.I+v.R=2∧w.K+1=v.R∧w.M=1
lemma lp{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.B∧1≤v.I∧v.R≤1∧3≤v.Q∧v.U≤1∧2≤v.V):R389 v w:=by exact ⟨g.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.2.1,JZ 0 1 7 [d,d,u,u,d,d,u,u,d,e] m⟩
lemma lq{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.B∧1≤v.I∧v.R≤1∧3≤v.Q∧v.U≤1∧2≤v.U+v.V∧v.V≤1):w.B=1∧w.E=v.U+1∧w.I+v.R=2∧w.M=1∧w.A=0:=by exact JZ 0 1 7 [d,d,u,u,d,d,u,d,e] m
abbrev R391(v w:CV):Prop:=v.M+v.B+v.K=0∧w.A=1∧w.C+v.R=2∧w.E+v.R=3∧w.F+3=v.R+v.Q∧w.I+v.R=1∧w.K=v.R+1∧w.H+w.M=0
lemma lr{v w:CV}(m:N0 v w)(g:v.M+v.B+v.K=0∧v.A=1∧1≤v.C∧1≤v.I∧3≤v.R+v.Q∧2≤v.R+v.U∧2≤v.R+v.V):R391 v w:=by exact ⟨g.1,JZ 0 2 7 [l,d,u,h,d,u,d,u,d,e] m⟩
lemma lt{v w:CV}(m:N0 v w)(g:v.M+v.B+v.K=0∧v.A=1∧1≤v.C∧1≤v.I∧3≤v.R+v.Q∧2≤v.R+v.U∧v.R+v.V≤1∧2≤v.R+2*v.V):w.B=1∧w.C=v.V∧w.D+2=v.R+v.U∧w.E+v.R=3∧w.K=v.R+1∧w.A+w.H+w.M=0:=by exact JZ 0 2 7 [l,d,u,h,d,u,d,d,e] m
abbrev R393(v w:CV):Prop:=v.M+v.B+v.K=0∧v.R+v.U≤1∧w.A=1∧w.C=v.U∧w.D+v.R+v.U=2∧w.E=v.U+1∧w.F+3=v.R+v.Q∧w.I+v.R=1∧w.K=v.R+1∧w.H+w.M=0
lemma lu{v w:CV}(m:N0 v w)(g:v.M+v.B+v.K=0∧v.A=1∧1≤v.C∧1≤v.I∧3≤v.R+v.Q∧v.R+v.U≤1∧2≤v.R+v.V):R393 v w:=by exact ⟨g.1,g.2.2.2.2.2.1,JZ 0 2 7 [l,d,u,h,d,d,u,u,d,e] m⟩
lemma lw{v w:CV}(m:N0 v w)(g:v.M+v.B+v.K=0∧v.A=1∧1≤v.C∧1≤v.I∧3≤v.R+v.Q∧v.R+v.U≤1∧2≤v.R+v.U+v.V∧v.R+v.V≤1):w.B=1∧w.C+2=v.R+v.U+v.V∧w.D+v.R+v.U=2∧w.E=v.U+1∧w.I+v.R=1∧w.K=v.R+1∧w.A+w.H+w.M=0:=by exact JZ 0 2 7 [l,d,u,h,d,d,u,d,e] m
lemma lx{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧2≤v.Q∧v.Q≤2∧v.Q≤v.U∧v.U≤v.Q∧v.U≤v.V):w.A+1=v.U∧w.C=v.U∧w.E=v.Q∧w.H=3∧w.K=1∧w.M=1∧w.D+w.F=0:=by exact JZ 0 1 8 [d,u,d,u,l,u,l,u,d,e] m
lemma ly{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧2≤v.Q∧v.Q≤2∧v.U+1≤v.Q∧v.Q≤v.V∧v.V≤v.Q):w.A+1=v.V∧w.C=v.U∧w.E=v.U∧w.H=3∧w.I+3=v.R∧w.K=1∧w.M=1∧w.B+w.F=0:=by exact JZ 0 1 8 [d,u,d,u,l,d,u,u,l,e] m
lemma lz{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧v.R≤1∧2≤v.Q∧v.U≤1∧2≤v.V):w.A=1∧w.B+2=v.V∧w.C=v.U∧w.D+v.U=2∧w.E=v.U∧w.F+2=v.Q∧w.H=v.R∧w.I+v.R=2∧w.K=v.R∧w.M=1:=by exact JZ 0 1 9 [d,d,u,u,d,d,u,u,d,e] m
lemma lA{v w:CV}(m:N0 v w)(g:v.B+v.K=0∧v.A=1∧v.M=1∧1≤v.C∧2≤v.R+v.Q∧v.R+v.U≤1∧2≤v.R+v.V):w.A=1∧w.B+2=v.R+v.V∧w.C=v.U∧w.D+v.R+v.U=2∧w.E=v.U∧w.F+2=v.R+v.Q∧w.I+v.R=1∧w.K=v.R+2∧w.H+w.M=0:=by exact JZ 0 2 9 [l,d,u,h,d,d,u,u,d,e] m
lemma lB{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧2≤v.Q∧v.Q≤2∧v.Q≤v.U∧v.U≤v.Q∧v.U≤v.V∧v.V≤v.U):w.A+1=v.V∧w.C=v.U∧w.E=v.Q∧w.H=2∧w.K=2∧w.M=1∧w.B+w.D+w.F=0:=by exact JZ 0 1 9 [d,u,d,u,l,u,l,u,l,e] m
lemma lC{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧2≤v.Q∧v.Q≤2∧v.Q≤v.U∧v.U≤v.Q∧v.U≤v.V):w.A+1=v.U∧w.B+v.U=v.V∧w.C=v.U∧w.E=v.Q∧w.H=2∧w.K=2∧w.M=1∧w.D+w.F=0:=by exact JZ 0 1 9 [d,u,d,u,l,u,l,u,d,e] m
lemma lD{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧v.R≤1∧2≤v.Q∧v.Q≤2∧v.Q≤v.U∧v.U≤v.Q∧v.U≤v.V):w.A+1=v.U∧w.B+v.U=v.V∧w.C=v.U∧w.E=v.Q∧w.H=v.R∧w.I+v.R=2∧w.K=v.R∧w.M=1∧w.D+w.F=0:=by exact JZ 0 1 9 [d,d,u,u,l,u,l,u,d,e] m
lemma lE{v w:CV}(m:N0 v w)(g:v.B+v.K=0∧v.A=1∧v.M=1∧1≤v.C∧2≤v.R+v.Q∧v.R+v.Q≤2∧v.Q≤v.U∧v.U≤v.Q∧v.U≤v.V):w.A+1=v.R+v.U∧w.B+v.U=v.V∧w.C=v.U∧w.E=v.Q∧w.I+v.R=1∧w.K=v.R+2∧w.D+w.F+w.H+w.M=0:=by exact JZ 0 2 9 [l,d,u,h,l,u,l,u,d,e] m
abbrev R403(v w:CV):Prop:=v.R≤v.Q∧v.U+1≤v.R∧w.A+1=v.V∧w.C=v.U∧w.D+v.U=v.R∧w.E=v.U∧w.F+v.R=v.Q∧w.H=v.R∧w.K=2∧w.M=1∧w.B+w.I=0
lemma lF{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧v.R≤2∧v.R≤v.Q∧v.U+1≤v.R∧v.R≤v.V∧v.V≤v.R):R403 v w:=by exact ⟨g.2.2.2.2.2.1,g.2.2.2.2.2.2.1,JZ 0 1 9 [d,u,l,u,d,d,u,u,l,e] m⟩
lemma lG{v w:CV}(m:N0 v w)(g:v.M+v.D+v.H=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧v.R≤3∧v.R≤v.Q+1∧v.R≤v.V+1∧v.V+1≤v.R):w.A+1=v.U+v.V:=by exact JZ 0 1 8 [d,u,l,u,d,l,u,h,l,e] m
lemma lH{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧1≤v.K∧v.R≤1∧2≤v.Q∧2≤v.U∧2≤v.V):w.A=1∧w.B+2=v.V∧w.C=2∧w.E=2∧w.K=v.R∧w.M=0:=by exact JZ 0 2 8 [l,d,u,u,d,u,d,u,d,e] m
lemma lI{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧1≤v.K∧v.R≤1∧2≤v.Q∧v.U≤1∧2≤v.V):w.A=1∧w.B+2=v.V∧w.C=v.U∧w.D+v.U=2∧w.E=v.U∧w.F+2=v.Q∧w.H=v.R∧w.I+v.R=2∧w.K=v.R∧w.M=0:=by exact JZ 0 2 8 [l,d,u,u,d,d,u,u,d,e] m
lemma lJ{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧v.R≤2∧v.R≤v.Q∧v.Q≤v.R∧v.Q≤v.U∧v.Q≤v.V∧v.V≤v.Q):w.A+1=v.V:=by exact JZ 0 1 9 [d,u,l,u,l,u,d,u,l,e] m
lemma lK{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧v.R≤3∧v.R≤v.Q+1∧v.R≤v.U+1∧v.R≤v.V+1):w.A+2=v.R∧w.B+v.R=v.V+1∧w.C+1=v.R∧w.E+1=v.R∧w.H=v.R∧w.K=1∧w.M=1∧w.I=0:=by exact JZ 0 1 8 [d,u,l,u,d,u,d,u,d,e] m
lemma lL{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧v.R≤3∧v.R≤v.Q+1∧v.U+2≤v.R∧v.R≤v.V+1):w.A+2=v.R∧w.B+v.R=v.V+1∧w.C=v.U∧w.E=v.U∧w.F+v.R=v.Q+1∧w.H=v.R∧w.K=1∧w.M=1∧w.I=0:=by exact JZ 0 1 8 [d,u,l,u,d,d,u,u,d,e] m
lemma lM{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧v.R≤3∧v.R≤v.Q+1∧v.Q+1≤v.R∧v.Q≤v.U∧v.U≤v.Q∧v.U≤v.V∧v.V≤v.U):w.A+1=v.V:=by exact JZ 0 1 8 [d,u,l,u,l,u,l,u,l,e] m
lemma lN{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧2≤v.Q∧v.Q≤2∧v.U+1≤v.Q∧v.Q≤v.V):w.A+1=v.Q∧w.B+v.Q=v.V∧w.C=v.U∧w.E=v.U∧w.H=v.R∧w.I+v.R=3∧w.K+2=v.R∧w.M=1∧w.F=0:=by exact JZ 0 1 8 [d,d,u,u,l,d,u,u,d,e] m
lemma lO{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧1≤v.K∧v.R≤1∧2≤v.Q∧v.Q≤2∧v.U+1≤v.Q∧v.Q≤v.V):w.A+1=v.Q∧w.B+v.Q=v.V∧w.C=v.U∧w.D+v.U=v.Q∧w.E=v.U∧w.H=v.R∧w.I+v.R=2∧w.K=v.R∧w.F+w.M=0:=by exact JZ 0 2 8 [l,d,u,u,l,d,u,u,d,e] m
lemma lP{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧v.Q≤v.R∧v.U≤v.Q∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.E=v.Q∧w.M=1∧w.A+w.D+w.F+w.K=0:=by exact JZ 0 1 8 [d,l,u,u,l,u,l,d,e] m
abbrev R414(v w:CV):Prop:=v.M+v.B+v.C+v.K=0∧w.A+1=v.R+v.Q∧w.C=v.Q∧w.E=v.Q∧w.I=2∧w.F+w.H+w.K+w.M=0
lemma lQ{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.K=0∧v.A=1∧1≤v.D∧2≤v.Q∧v.Q≤2∧v.Q≤v.U∧v.Q≤v.V):R414 v w:=by exact ⟨g.1,JZ 0 3 7 [l,l,u,h,l,u,d,u,d,e] m⟩
lemma lR{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.K=0∧v.A=1∧1≤v.D∧v.Q≤2∧v.Q≤v.U∧v.V+1≤v.Q∧v.Q≤2*v.V):w.B+1=v.R+v.Q∧w.D+v.Q=v.U∧w.E=v.Q∧w.I=2∧w.A+w.F+w.H+w.K+w.M=0:=by exact JZ 0 3 7 [l,l,u,h,l,u,d,d,e] m
lemma lS{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D+v.K=0∧v.A=1∧1≤v.E∧1≤v.I∧v.Q≤2∧1≤v.U∧v.U≤1∧v.U+1≤v.V):w.A=v.R+v.U∧w.C=v.U∧w.E=v.Q∧w.H+v.Q=3∧w.I+1=v.Q∧w.D+w.F+w.K+w.M=0:=by exact JZ 0 4 7 [l,l,d,u,h,u,l,u,d,e] m
lemma lT{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D+v.K=0∧v.A=1∧1≤v.E∧1≤v.I∧v.Q≤2∧v.U≤1∧v.V≤v.U):w.B=v.R+v.U∧w.C+1=v.V∧w.E=v.Q∧w.I+1=v.Q∧w.A+w.D+w.F+w.K+w.M=0:=by exact JZ 0 4 7 [l,l,d,u,h,u,l,d,e] m
lemma lU{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.I∧2≤v.R∧3≤v.Q∧2≤v.U∧2≤v.V∧v.V≤2):w.A+1=v.V∧w.C=2∧w.E=3∧w.H=2∧w.K=1∧w.M=1∧w.B=0:=by exact JZ 0 1 7 [d,u,d,u,d,u,d,u,l,e] m
lemma lV{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.I∧2≤v.R∧3≤v.Q∧v.U≤1∧2≤v.V∧v.V≤2):w.A+1=v.V∧w.C=v.U∧w.D+v.U=2∧w.E=v.U+1∧w.F+3=v.Q∧w.H=2∧w.K=1∧w.M=1∧w.B=0:=by exact JZ 0 1 7 [d,u,d,u,d,d,u,u,l,e] m
lemma lW{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.B∧1≤v.I∧v.R≤1∧3≤v.Q∧2≤v.U∧2≤v.V∧v.V≤2):w.A+1=v.V∧w.C=2∧w.E=3∧w.K+1=v.R∧w.M=1∧w.B=0:=by exact JZ 0 1 7 [d,d,u,u,d,u,d,u,l,e] m
lemma lX{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.B∧1≤v.I∧v.R≤1∧3≤v.Q∧v.U≤1∧2≤v.V∧v.V≤2):w.A+1=v.V∧w.C=v.U∧w.D+v.U=2∧w.E=v.U+1∧w.F+3=v.Q∧w.H=v.R∧w.I+v.R=2∧w.K+1=v.R∧w.M=1∧w.B=0:=by exact JZ 0 1 7 [d,d,u,u,d,d,u,u,l,e] m
lemma lY{v w:CV}(m:N0 v w)(g:v.M+v.B+v.K=0∧v.A=1∧1≤v.C∧1≤v.I∧3≤v.R+v.Q∧2≤v.R+v.U∧2≤v.R+v.V∧v.R+v.V≤2):w.A+1=v.R+v.V∧w.C+v.R=2∧w.E+v.R=3∧w.K=v.R+1∧w.B+w.H+w.M=0:=by exact JZ 0 2 7 [l,d,u,h,d,u,d,u,l,e] m
lemma lZ{v w:CV}(m:N0 v w)(g:v.M+v.B+v.K=0∧v.A=1∧1≤v.C∧1≤v.I∧3≤v.R+v.Q∧v.R+v.U≤1∧2≤v.R+v.V∧v.R+v.V≤2):w.A+1=v.R+v.V∧w.C=v.U∧w.D+v.R+v.U=2∧w.E=v.U+1∧w.F+3=v.R+v.Q∧w.I+v.R=1∧w.K=v.R+1∧w.B+w.H+w.M=0:=by exact JZ 0 2 7 [l,d,u,h,d,d,u,u,l,e] m
lemma m0{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C=0∧v.A=1∧1≤v.D∧1≤v.K∧v.R≤1∧v.R≤v.Q∧v.Q≤v.R∧v.Q+1≤v.U∧v.U≤v.Q+1∧v.U≤v.V∧v.V≤v.U):w.A+1=v.V∧w.C=v.U∧w.E=v.Q∧w.H=v.R∧w.I=2∧w.B+w.D+w.F+w.K+w.M=0:=by exact JZ 0 3 8 [l,l,u,u,l,u,l,u,l,e] m
lemma ma{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.I∧2≤v.R∧v.Q≤2∧2≤v.Q+v.U∧v.U≤1∧2≤v.V∧v.V≤2):w.A+1=v.V∧w.C=v.U∧w.D+v.U=2∧w.E+2=v.Q+v.U∧w.F+v.Q=3∧w.H+1=v.Q∧w.K=1∧w.M=1∧w.B=0:=by exact JZ 0 1 7 [d,u,d,d,u,d,u,u,l,e] m
lemma mb{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.B∧1≤v.I∧v.R≤1∧3≤v.R+v.Q∧v.R+v.Q≤3∧v.U+2≤v.R+v.Q∧v.R+v.Q≤v.V+1∧v.V+1≤v.R+v.Q):w.A+1=v.V∧w.C=v.U∧w.D+v.U+1=v.R+v.Q∧w.E+v.R=v.U+1∧w.F=v.R∧w.I+v.R=2∧w.K+1=v.R∧w.M=1∧w.B+w.H=0:=by exact JZ 0 1 7 [d,d,u,l,u,d,u,u,l,e] m
lemma mc{v w:CV}(m:N0 v w)(g:v.M+v.B+v.K=0∧v.A=1∧1≤v.C∧1≤v.I∧v.Q≤2∧v.R+v.U+1≤v.Q∧v.Q≤v.R+v.V∧v.R+v.V≤v.Q):w.A+1=v.R+v.V∧w.C=v.U∧w.D+v.R+v.U=v.Q∧w.E=v.R+v.U∧w.H+v.R=1∧w.K=v.R+1∧w.B+w.F+w.I+w.M=0:=by exact JZ 0 2 7 [l,d,l,u,h,d,u,u,l,e] m
lemma me{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧v.R≤1∧v.Q≤v.R∧v.R+1≤v.U∧v.U≤v.R+1∧v.U≤v.V∧v.V≤v.U):w.A+1=v.V∧w.C=v.U∧w.E=v.Q∧w.F+v.Q=v.R+1∧w.H+1=v.Q∧w.K=3∧w.B+w.D+w.I+w.M=0:=by exact JZ 0 2 9 [l,u,l,d,u,u,l,u,l,e] m
lemma mf{v w:CV}(m:N0 v w)(g:v.B+v.K=0∧v.A=1∧v.M=1∧1≤v.C∧2≤v.R+v.Q∧v.R+v.Q≤2∧v.U+1≤v.Q∧v.Q≤v.V∧v.V≤v.Q):w.A+1=v.R+v.V∧w.C=v.U∧w.D+v.U=v.Q∧w.E=v.U∧w.I+v.R=1∧w.K=v.R+2∧w.B+w.F+w.H+w.M=0:=by exact JZ 0 2 9 [l,d,u,h,l,d,u,u,l,e] m
lemma mg{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧1≤v.K∧v.R+v.Q≤2∧v.U≤v.R+v.Q∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.E=v.Q∧w.F=v.R∧w.K=v.R∧w.A+w.D+w.H+w.M=0:=by exact JZ 0 2 8 [l,d,u,l,u,u,l,d,e] m
lemma mh{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.I∧2≤v.R∧3≤v.Q∧v.Q≤3∧v.Q≤v.U+1∧v.U+1≤v.Q∧v.U≤v.V):w.A+1=v.U∧w.C=v.U∧w.E=v.Q∧w.H=2∧w.K=1∧w.M=1∧w.D+w.F=0:=by exact JZ 0 1 7 [d,u,d,u,l,u,l,u,d,e] m
lemma mi{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.I∧2≤v.R∧v.Q≤3∧v.U+1≤v.Q∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.C=v.V∧w.E=v.Q∧w.M=1∧w.A+w.D+w.F=0:=by exact JZ 0 1 7 [d,u,d,u,l,u,l,d,e] m
lemma mj{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.I∧2≤v.R∧3≤v.Q∧v.Q≤3∧v.Q≤v.U+1∧v.U+1≤v.Q∧2*v.V+1≤v.U):w.A+v.V+1=v.U∧w.B=v.V∧w.C=v.V∧w.E=v.Q∧w.H=2∧w.K=1∧w.M=1∧w.D+w.F=0:=by exact JZ 0 1 7 [d,u,d,u,l,u,l,d,d,e] m
lemma ml{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.B∧1≤v.I∧v.R≤1∧3≤v.Q∧v.Q≤3∧v.Q≤v.U+1∧v.U+1≤v.Q∧v.U≤v.V):w.A+1=v.U∧w.C=v.U∧w.E=v.Q∧w.H=v.R∧w.I+v.R=2∧w.K+1=v.R∧w.M=1∧w.D+w.F=0:=by exact JZ 0 1 7 [d,d,u,u,l,u,l,u,d,e] m
lemma mm{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.B∧1≤v.I∧v.R≤1∧v.Q≤3∧v.U+1≤v.Q∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.C=v.V∧w.E=v.Q∧w.M=1∧w.A+w.D+w.F=0:=by exact JZ 0 1 7 [d,d,u,u,l,u,l,d,e] m
lemma mn{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.B∧1≤v.I∧v.R≤1∧3≤v.Q∧v.Q≤3∧v.Q≤v.U+1∧v.U+1≤v.Q∧2*v.V+1≤v.U):w.A+v.V+1=v.U∧w.B=v.V∧w.C=v.V∧w.E=v.Q∧w.H=v.R∧w.I+v.R=2∧w.K+1=v.R∧w.M=1∧w.D+w.F=0:=by exact JZ 0 1 7 [d,d,u,u,l,u,l,d,d,e] m
abbrev R437(v w:CV):Prop:=v.M+v.B+v.K=0∧w.A+1=v.R+v.U∧w.C=v.U∧w.E=v.Q∧w.I+v.R=1∧w.K=v.R+1∧w.D+w.F+w.H+w.M=0
lemma mo{v w:CV}(m:N0 v w)(g:v.M+v.B+v.K=0∧v.A=1∧1≤v.C∧1≤v.I∧3≤v.R+v.Q∧v.R+v.Q≤3∧v.Q≤v.U+1∧v.U+1≤v.Q∧v.U≤v.V):R437 v w:=by exact ⟨g.1,JZ 0 2 7 [l,d,u,h,l,u,l,u,d,e] m⟩
lemma mp{v w:CV}(m:N0 v w)(g:v.M+v.B+v.K=0∧v.A=1∧1≤v.C∧1≤v.I∧v.R+v.Q≤3∧v.U+1≤v.Q∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.R+v.U∧w.C=v.V∧w.E=v.Q∧w.K=v.R+1∧w.A+w.D+w.F+w.H+w.M=0:=by exact JZ 0 2 7 [l,d,u,h,l,u,l,d,e] m
lemma mq{v w:CV}(m:N0 v w)(g:v.M+v.B+v.K=0∧v.A=1∧1≤v.C∧1≤v.I∧3≤v.R+v.Q∧v.R+v.Q≤3∧v.Q≤v.U+1∧v.U+1≤v.Q∧2*v.V+1≤v.U):w.A+v.V+1=v.R+v.U∧w.B=v.V∧w.C=v.V∧w.E=v.Q∧w.I+v.R=1∧w.K=v.R+1∧w.D+w.F+w.H+w.M=0:=by exact JZ 0 2 7 [l,d,u,h,l,u,l,d,d,e] m
lemma mr{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧2≤v.Q∧2≤v.U∧v.U≤2∧v.U≤v.V):w.A+1=v.U∧w.B+v.U=v.V∧w.C=v.U∧w.E=2∧w.H=2∧w.K=2∧w.M=1∧w.D=0:=by exact JZ 0 1 9 [d,u,d,u,d,u,l,u,d,e] m
lemma ms{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧1≤v.R∧v.R≤1∧v.R+1≤v.Q∧v.R+1≤v.U∧v.U≤v.R+1∧v.U≤v.V):w.A+1=v.U∧w.B+v.U=v.V∧w.C=v.U∧w.E=v.R+1∧w.H=v.R∧w.K=3∧w.D+w.I+w.M=0:=by exact JZ 0 2 9 [l,u,l,u,d,u,l,u,d,e] m
lemma mt{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧v.R≤3∧v.R≤v.Q+1∧v.Q+1≤v.R∧v.Q≤v.U∧v.U≤v.Q∧v.U≤v.V):w.A+1=v.U∧w.C=v.U∧w.E=v.Q∧w.H=v.R∧w.K=1∧w.M=1∧w.D+w.F+w.I=0:=by exact JZ 0 1 8 [d,u,l,u,l,u,l,u,d,e] m
lemma mu{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧v.R≤3∧v.R≤v.Q+1∧v.Q+1≤v.R∧v.U+1≤v.Q∧v.Q≤v.V∧v.V≤v.Q):w.A+1=v.V∧w.C=v.U∧w.E=v.U∧w.H=v.R∧w.K=1∧w.M=1∧w.B+w.F+w.I=0:=by exact JZ 0 1 8 [d,u,l,u,l,d,u,u,l,e] m
lemma mv{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤3∧v.Q+2≤v.R∧v.U+1≤v.R∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.C=v.V∧w.E=v.Q∧w.F+v.Q+1=v.R∧w.H=v.Q+1∧w.M=1∧w.A+w.D+w.I=0:=by exact JZ 0 1 8 [d,u,l,d,u,u,l,d,e] m
lemma mw{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧v.R≤2∧v.R≤v.Q∧v.Q≤v.R∧v.Q≤v.U∧v.U≤v.Q∧v.U≤v.V∧v.V≤v.U):w.A+1=v.V∧w.C=v.U∧w.E=v.Q∧w.H=v.R∧w.K=2∧w.M=1∧w.B+w.D+w.F+w.I=0:=by exact JZ 0 1 9 [d,u,l,u,l,u,l,u,l,e] m
lemma mx{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.K=0∧v.A=1∧v.M=1∧1≤v.E∧v.R+v.Q≤1∧1≤v.R+v.U∧v.R+v.U≤1∧v.U+1≤v.V):w.A=v.R+v.U∧w.B+v.U+1=v.V∧w.C=v.U∧w.E=v.Q∧w.H+v.R+v.Q=2∧w.I=v.Q∧w.K=v.R+1∧w.D+w.F+w.M=0:=by exact JZ 0 4 9 [l,d,d,u,h,u,l,u,d,e] m
lemma my{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧v.R≤v.Q∧v.Q≤v.R∧v.U+1≤v.Q∧v.Q≤v.U+v.V∧v.V≤1):w.B+1=v.U+v.V∧w.E=v.U∧w.M=1∧w.A+w.C+w.F+w.K=0:=by exact JZ 0 1 8 [d,l,u,u,l,d,u,l,e] m
lemma mz{v w:CV}(m:N0 v w)(g:v.M+v.D+v.H=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧2≤v.Q∧2≤v.V):w.A=v.U+1∧w.B+2=v.V∧w.D=2∧w.F+2=v.Q∧w.K=1∧w.M=1∧w.C+w.E=0:=by exact JZ 0 1 8 [d,u,d,u,d,l,u,h,d,e] m
lemma mA{v w:CV}(m:N0 v w)(g:v.M+v.D+v.H=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧2≤v.Q∧2≤v.V):w.A=v.U+1∧w.B+2=v.V∧w.D=2∧w.F+2=v.Q∧w.I+v.R=3∧w.K+2=v.R∧w.M=1∧w.C+w.E=0:=by exact JZ 0 1 8 [d,d,u,u,d,l,u,h,d,e] m
lemma mB{v w:CV}(m:N0 v w)(g:v.M+v.B+v.D+v.H=0∧v.A=1∧1≤v.C∧1≤v.K∧v.R≤1∧2≤v.Q∧2≤v.V):w.A=v.U+1∧w.B+2=v.V∧w.D=2∧w.F+2=v.Q∧w.I+v.R=2∧w.K=v.R∧w.C+w.E+w.M=0:=by exact JZ 0 2 8 [l,d,u,u,d,l,u,h,d,e] m
lemma mC{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧v.R≤1∧v.R+v.Q≤2∧v.R+v.Q≤v.U∧v.V+1≤v.R+v.Q∧v.R+v.Q≤2*v.V):w.B+1=v.R+v.Q∧w.C=v.V∧w.E=v.Q∧w.K=v.R∧w.M=1∧w.A+w.H=0:=by exact JZ 0 1 9 [d,d,u,l,u,u,d,d,e] m
lemma mD{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧v.Q+1≤v.R∧v.R≤v.U∧v.V+1≤v.R∧v.R≤2*v.V):w.B+1=v.R∧w.E=v.Q∧w.M=1∧w.A+w.K=0:=by exact JZ 0 1 8 [d,l,u,d,u,u,d,d,e] m
lemma mE{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D=0∧v.A=1∧1≤v.E∧v.R≤1∧1≤v.Q∧v.Q≤1∧v.U+1≤v.R∧v.Q+1≤v.V):w.A=v.Q+v.U∧w.B+v.Q+1=v.V∧w.D=v.Q∧w.F=v.R∧w.I=2∧w.C+w.E+w.H+w.K+w.M=0:=by exact JZ 0 4 8 [l,l,u,l,u,l,u,h,d,e] m
lemma mF{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.B∧1≤v.I∧v.R≤1∧2≤v.Q∧v.Q≤2∧v.U+2≤v.R+v.Q∧v.R+v.Q≤v.U+v.V+1∧v.V≤1):w.B+1=v.U+v.V∧w.E+v.R=v.U+1∧w.M=1∧w.A+w.C+w.H+w.K=0:=by exact JZ 0 1 7 [d,l,u,l,u,d,u,l,e] m
lemma mG{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.I∧2≤v.R∧3≤v.Q∧v.U≤1∧2≤v.U+v.V∧v.V≤1):w.B+1=v.U+v.V∧w.D+v.U=2∧w.E=v.U+1∧w.H=2∧w.M=1∧w.A+w.C=0:=by exact JZ 0 1 7 [d,u,d,u,d,d,u,l,e] m
lemma mH{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.I∧2≤v.R∧3≤v.Q∧v.U+v.V≤1∧2≤v.U+2*v.V):w.C=1∧w.D=v.V∧w.E=v.U+1∧w.H=2∧w.K=1∧w.M=1∧w.A+w.B=0:=by exact JZ 0 1 7 [d,u,d,u,d,d,d,e] m
lemma mI{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.B∧1≤v.I∧v.R≤1∧3≤v.Q∧v.U≤1∧2≤v.U+v.V∧v.V≤1):w.B+1=v.U+v.V∧w.E=v.U+1∧w.I+v.R=2∧w.M=1∧w.A+w.C=0:=by exact JZ 0 1 7 [d,d,u,u,d,d,u,l,e] m
lemma mJ{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.B∧1≤v.I∧v.R≤1∧3≤v.Q∧v.U+v.V≤1∧2≤v.U+2*v.V):w.C=1∧w.D=v.V∧w.E=v.U+1∧w.H=v.R∧w.I+v.R=2∧w.K+1=v.R∧w.M=1∧w.A+w.B=0:=by exact JZ 0 1 7 [d,d,u,u,d,d,d,e] m
lemma mK{v w:CV}(m:N0 v w)(g:v.M+v.B+v.K=0∧v.A=1∧1≤v.C∧1≤v.I∧3≤v.R+v.Q∧v.R+v.U≤1∧2≤v.R+v.U+v.V∧v.R+v.V≤1):w.B+1=v.R+v.U+v.V∧w.D+v.R+v.U=2∧w.E=v.U+1∧w.I+v.R=1∧w.K=v.R+1∧w.A+w.C+w.H+w.M=0:=by exact JZ 0 2 7 [l,d,u,h,d,d,u,l,e] m
lemma mL{v w:CV}(m:N0 v w)(g:v.M+v.B+v.K=0∧v.A=1∧1≤v.C∧1≤v.I∧3≤v.R+v.Q∧v.R+v.U+v.V≤1∧2≤v.R+v.U+2*v.V):w.C=1∧w.E=v.U+1∧w.F+3=v.R+v.Q∧w.K=v.R+1∧w.A+w.B+w.H+w.M=0:=by exact JZ 0 2 7 [l,d,u,h,d,d,d,e] m
lemma mM{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.K=0∧v.A=1∧1≤v.D∧v.Q≤2∧v.U+1≤v.Q∧v.Q≤v.U+v.V∧v.U+v.V≤v.Q):w.B+1=v.R+v.U+v.V∧w.D+v.U=v.Q∧w.E=v.U∧w.I=2∧w.A+w.C+w.F+w.H+w.K+w.M=0:=by exact JZ 0 3 7 [l,l,u,h,l,d,u,l,e] m
lemma mN{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D+v.E+v.K=0∧v.A=1∧1≤v.F∧v.Q≤2∧2≤v.Q+v.U∧v.R+v.U+v.V≤1):w.D+1=v.R+v.Q+v.U+v.V∧w.I+1=v.Q∧w.A+w.B+w.C+w.E+w.F+w.K+w.M=0:=by exact JZ 0 5 7 [l,l,d,u,h,l,e] m
lemma mO{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.I∧2≤v.R∧v.Q≤3∧v.U+v.V+2≤v.Q∧v.Q≤v.U+2*v.V+1):w.C+2=v.Q∧w.D=v.V∧w.E=v.U+1∧w.H=2∧w.K=1∧w.M=1∧w.A+w.B+w.F=0:=by exact JZ 0 1 7 [d,u,d,u,l,d,d,e] m
lemma mP{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.B∧1≤v.I∧v.R≤1∧v.Q≤3∧v.U+v.V+2≤v.Q∧v.Q≤v.U+2*v.V+1):w.C+2=v.Q∧w.D=v.V∧w.E=v.U+1∧w.H=v.R∧w.I+v.R=2∧w.K+1=v.R∧w.M=1∧w.A+w.B+w.F=0:=by exact JZ 0 1 7 [d,d,u,u,l,d,d,e] m
lemma mQ{v w:CV}(m:N0 v w)(g:v.M+v.B+v.K=0∧v.A=1∧1≤v.C∧1≤v.I∧v.R+v.Q≤3∧v.U+v.V+2≤v.Q∧v.Q≤v.U+2*v.V+1):w.C+2=v.R+v.Q∧w.E=v.U+1∧w.K=v.R+1∧w.A+w.B+w.F+w.H+w.M=0:=by exact JZ 0 2 7 [l,d,u,h,l,d,d,e] m
lemma mR{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.K=0∧1≤v.C∧1≤v.I∧v.R+v.U+v.V≤0:=by omega):w.E=v.U+v.V+1∧w.F+2=v.Q∧w.H=v.R+1∧w.A+w.B+w.C+w.D+w.I+w.K+w.M=0:=by exact JZ 0 2 7 [h,h,l,d,d,e] m
lemma mS{v w:CV}(m:N0 v w)(g:v.M+v.F+v.H+v.I+v.K+v.C=0∧v.A=1∧1≤v.B∧1≤v.E∧v.R≤1∧v.R+1≤v.U∧v.U≤v.R+1∧v.V≤1):w.A+1=v.Q+v.U:=by exact JZ 0 1 4 [d,l,l,u,u,h,l,d,l,e] m
lemma mT{v w:CV}(m:N0 v w)(g:v.M+v.C+v.I+v.E+v.F=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧v.R≤v.U):w.A+1=v.R+v.Q+v.V:=by exact JZ 0 1 8 [d,l,u,l,u,h,d,l,l,e] m
lemma mU{v w:CV}(m:N0 v w)(g:v.M+v.E+v.F=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧v.R≤v.Q∧v.R≤v.U):w.A+1=v.R+v.V:=by exact JZ 0 1 8 [d,l,u,u,d,u,d,l,l,e] m
lemma mV{v w:CV}(m:N0 v w)(g:v.M+v.E+v.F=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧v.Q+1≤v.R∧v.R≤v.U):w.A+1=v.R+v.V:=by exact JZ 0 1 8 [d,l,u,d,u,u,d,l,l,e] m
lemma mW{v w:CV}(m:N0 v w)(g:v.M+v.C+v.I+v.E+v.F=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧v.U+1≤v.R∧v.R≤2*v.U):w.C+1=v.R+v.Q+v.V∧w.F=v.U∧w.I=1∧w.M=1∧w.A+w.B+w.D+w.E+w.H+w.K=0:=by exact JZ 0 1 8 [d,l,u,l,d,l,l,e] m
lemma mX{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.D+v.K+v.H=0∧1≤v.E∧1≤v.I∧v.Q≤1∧v.U+3≤v.Q+v.V):w.B+2=v.R+v.Q+v.V∧w.C+v.Q=v.U+2∧w.E=v.Q∧w.A+w.D+w.F+w.H+w.I+w.K+w.M=0:=by exact JZ 0 4 7 [h,h,l,l,l,u,h,d,e] m
lemma mY{v w:CV}(m:N0 v w)(g:v.A+v.M+v.F+v.H+v.I+v.K+v.D=0∧1≤v.B∧1≤v.E∧v.R≤1∧v.V≤1):w.C=v.U+v.V∧w.F=v.Q∧w.K=v.R∧w.A+w.B+w.D+w.E+w.H+w.I+w.M=0:=by exact JZ 0 1 4 [h,u,l,l,u,l,l,e] m
lemma mZ{v w:CV}(m:N0 v w)(g:v.A+v.M+v.K+v.D+v.H=0∧1≤v.I∧2≤v.R∧v.Q≤1∧1≤v.U+v.V):w.B=v.U+v.V∧w.E=v.Q∧w.I+1=v.R∧w.K=1∧w.A+w.C+w.D+w.F+w.H+w.M=0:=by exact JZ 0 1 7 [h,d,u,l,l,u,h,l,e] m
lemma n0{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.K=0∧1≤v.C∧1≤v.I∧v.Q≤2∧v.R+v.U+v.V≤0):w.E+1=v.Q+v.U+v.V∧w.H=v.R+1∧w.A+w.B+w.C+w.D+w.F+w.I+w.K+w.M=0:=by exact JZ 0 2 7 [h,h,l,d,l,e] m
abbrev R476(v w:CV):Prop:=2*v.V≤1∧w.A+v.V=1∧w.B=v.V∧w.C=v.V∧w.D+2=v.U∧w.E=3∧w.H=2∧w.I+2=v.R∧w.K=1∧w.M=1
lemma n6{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.I∧2≤v.R∧3≤v.Q∧2≤v.U∧2*v.V≤1):R476 v w:=by exact ⟨g.2.2.2.2.2.2,JZ 0 1 7 [d,u,d,u,d,u,d,d,d,e] m⟩
lemma n7{v w:CV}(m:N0 v w)(g:v.M+v.K+v.E+v.F=0∧v.A=1∧1≤v.I∧2≤v.R∧3≤v.Q∧v.U≤1∧2≤2*v.U+v.V):w.B=1∧w.E=v.U+1∧w.H=2∧w.I+2=v.R∧w.M=1∧w.A+w.C=0:=by exact JZ 0 1 7 [d,u,d,u,d,d,d,l,e] m
abbrev R478(v w:CV):Prop:=w.A=1∧w.B+2=v.V∧w.C=2∧w.D+2=v.U∧w.E=v.Q∧w.F+v.Q=3∧w.H+1=v.Q∧w.I+2=v.R∧w.K=1∧w.M=1
lemma n8{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.I∧2≤v.R∧v.Q≤2∧2≤v.U∧2≤v.V):R478 v w:=by unfold R478;exact JZ 0 1 7 [d,u,d,d,u,u,d,u,d,e] m
lemma n9{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.I∧2≤v.R∧v.Q≤2∧2≤v.U∧v.V≤1∧2≤2*v.V):w.B=1∧w.C=v.V∧w.E=v.Q∧w.F+v.Q=3∧w.I+2=v.R∧w.M=1∧w.A=0:=by exact JZ 0 1 7 [d,u,d,d,u,u,d,d,e] m
abbrev R480(v w:CV):Prop:=1≤v.I∧2≤v.R∧v.Q≤2∧2*v.V≤1∧w.A+v.V=1∧w.B=v.V∧w.C=v.V∧w.D+2=v.U∧w.E=v.Q∧w.F+v.Q=3∧w.H+1=v.Q∧w.I+2=v.R∧w.K=1∧w.M=1
lemma na{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.I∧2≤v.R∧v.Q≤2∧2≤v.U∧2*v.V≤1):R480 v w:=by exact ⟨g.2.2.1,g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.2,JZ 0 1 7 [d,u,d,d,u,u,d,d,d,e] m⟩
abbrev R481(v w:CV):Prop:=2≤v.R∧v.Q≤2∧v.U≤1∧w.A=1∧w.C=v.U∧w.D+v.U=2∧w.E+2=v.Q+v.U∧w.F+v.Q=3∧w.H+1=v.Q∧w.I+2=v.R∧w.K=1∧w.M=1
lemma nb{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.I∧2≤v.R∧v.Q≤2∧2≤v.Q+v.U∧v.U≤1∧2≤v.V):R481 v w:=by exact ⟨g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.2.1,JZ 0 1 7 [d,u,d,d,u,d,u,u,d,e] m⟩
lemma nc{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.I∧2≤v.R∧v.Q≤2∧v.U≤1∧2≤v.U+v.V∧v.V≤1):w.B=1∧w.C+2=v.U+v.V∧w.D+v.U=2∧w.E+2=v.Q+v.U∧w.F+v.Q=3∧w.I+2=v.R∧w.M=1∧w.A=0:=by exact JZ 0 1 7 [d,u,d,d,u,d,u,d,e] m
lemma ne{v w:CV}(m:N0 v w)(g:v.M+v.K+v.E+v.F=0∧v.A=1∧1≤v.I∧2≤v.R∧v.Q≤2∧v.U≤1∧2≤2*v.U+v.V):w.B=1∧w.D=v.V∧w.E+2=v.Q+v.U∧w.F+v.Q=3∧w.H+1=v.Q∧w.I+2=v.R∧w.K=1∧w.M=1∧w.A+w.C=0:=by exact JZ 0 1 7 [d,u,d,d,u,d,d,l,e] m
abbrev R484(v w:CV):Prop:=1≤v.B∧v.R≤1∧2*v.V≤1∧w.A+v.V=1∧w.B=v.V∧w.C=v.V∧w.D+2=v.U∧w.E=3∧w.H=v.R∧w.I+v.R=2∧w.K+1=v.R∧w.M=1
lemma nf{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.B∧1≤v.I∧v.R≤1∧3≤v.Q∧2≤v.U∧2*v.V≤1):R484 v w:=by exact ⟨g.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.2.2,JZ 0 1 7 [d,d,u,u,d,u,d,d,d,e] m⟩
lemma ng{v w:CV}(m:N0 v w)(g:v.M+v.K+v.E+v.F=0∧v.A=1∧1≤v.B∧1≤v.I∧v.R≤1∧3≤v.Q∧v.U≤1∧2≤2*v.U+v.V):w.B=1∧w.E=v.U+1∧w.I+v.R=2∧w.M=1∧w.A+w.C=0:=by exact JZ 0 1 7 [d,d,u,u,d,d,d,l,e] m
abbrev R486(v w:CV):Prop:=v.R≤1∧3≤v.R+v.Q∧v.Q≤2∧w.A=1∧w.C=2∧w.D+2=v.U∧w.E=v.Q∧w.F+v.Q=3∧w.I+v.R=2∧w.K+1=v.R∧w.M=1
lemma nh{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.I∧v.R≤1∧3≤v.R+v.Q∧v.Q≤2∧2≤v.U∧2≤v.V):R486 v w:=by exact ⟨g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.1,JZ 0 1 7 [d,d,u,d,u,u,d,u,d,e] m⟩
lemma ni{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.I∧v.R≤1∧3≤v.R+v.Q∧v.Q≤2∧2≤v.U∧v.V≤1∧2≤2*v.V):w.B=1∧w.C=v.V∧w.E=v.Q∧w.M=1∧w.A=0:=by exact JZ 0 1 7 [d,d,u,d,u,u,d,d,e] m
abbrev R488(v w:CV):Prop:=1≤v.I∧v.R≤1∧3≤v.R+v.Q∧v.Q≤2∧2*v.V≤1∧w.A+v.V=1∧w.B=v.V∧w.C=v.V∧w.D+2=v.U∧w.E=v.Q∧w.F+v.Q=3∧w.H+3=v.R+v.Q∧w.I+v.R=2∧w.K+1=v.R∧w.M=1
lemma nj{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.I∧v.R≤1∧3≤v.R+v.Q∧v.Q≤2∧2≤v.U∧2*v.V≤1):R488 v w:=by exact ⟨g.2.2.1,g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.1,g.2.2.2.2.2.2.2,JZ 0 1 7 [d,d,u,d,u,u,d,d,d,e] m⟩
abbrev R489(v w:CV):Prop:=v.R≤1∧3≤v.R+v.Q∧v.Q≤2∧v.U≤1∧w.A=1∧w.C=v.U∧w.D+v.U=2∧w.E+2=v.Q+v.U∧w.F+v.Q=3∧w.H+3=v.R+v.Q∧w.I+v.R=2∧w.K+1=v.R∧w.M=1
lemma nk{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.I∧v.R≤1∧3≤v.R+v.Q∧v.Q≤2∧v.U≤1∧2≤v.V):R489 v w:=by exact ⟨g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.1,g.2.2.2.2.2.2.1,JZ 0 1 7 [d,d,u,d,u,d,u,u,d,e] m⟩
lemma nl{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.I∧v.R≤1∧3≤v.R+v.Q∧v.Q≤2∧v.U≤1∧2≤v.U+v.V∧v.V≤1):w.B=1∧w.E+2=v.Q+v.U∧w.F+v.Q=3∧w.I+v.R=2∧w.M=1∧w.A=0:=by exact JZ 0 1 7 [d,d,u,d,u,d,u,d,e] m
lemma nm{v w:CV}(m:N0 v w)(g:v.M+v.K+v.E+v.F=0∧v.A=1∧1≤v.I∧v.R≤1∧3≤v.R+v.Q∧v.Q≤2∧v.U≤1∧2≤2*v.U+v.V):w.B=1∧w.D=v.V∧w.E+2=v.Q+v.U∧w.F+v.Q=3∧w.H+3=v.R+v.Q∧w.I+v.R=2∧w.M=1∧w.A+w.C=0:=by exact JZ 0 1 7 [d,d,u,d,u,d,d,l,e] m
abbrev R492(v w:CV):Prop:=1≤v.B∧1≤v.I∧v.R+v.Q≤2∧w.A=1∧w.C=2∧w.D+2=v.U∧w.E=v.Q∧w.F=v.R∧w.H+v.R+v.Q=3∧w.I+1=v.Q∧w.K+1=v.R∧w.M=1
lemma nn{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.B∧1≤v.I∧v.R+v.Q≤2∧2≤v.U∧2≤v.V):R492 v w:=by exact ⟨g.2.2.1,g.2.2.2.1,g.2.2.2.2.1,JZ 0 1 7 [d,d,d,u,u,u,d,u,d,e] m⟩
lemma no{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.B∧1≤v.I∧v.R+v.Q≤2∧2≤v.U∧v.V≤1∧2≤2*v.V):w.B=1∧w.C=v.V∧w.E=v.Q∧w.F=v.R∧w.M=1∧w.A=0:=by exact JZ 0 1 7 [d,d,d,u,u,u,d,d,e] m
lemma np{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.B∧1≤v.I∧v.R+v.Q≤2∧2≤v.U∧2*v.V≤1):w.A+v.V=1∧w.B=v.V∧w.C=v.V∧w.E=v.Q∧w.F=v.R∧w.H+v.R+v.Q=3∧w.I+1=v.Q∧w.K+1=v.R∧w.M=1:=by exact JZ 0 1 7 [d,d,d,u,u,u,d,d,d,e] m
lemma nq{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.B∧1≤v.I∧v.R+v.Q≤2∧2≤v.Q+v.U∧v.U≤1∧2≤v.V):w.A=1∧w.C=v.U∧w.D+v.U=2∧w.E+2=v.Q+v.U∧w.F=v.R∧w.H+v.R+v.Q=3∧w.I+1=v.Q∧w.K+1=v.R∧w.M=1:=by exact JZ 0 1 7 [d,d,d,u,u,d,u,u,d,e] m
lemma nr{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.B∧1≤v.I∧v.R+v.Q≤2∧v.U≤1∧2≤v.U+v.V∧v.V≤1):w.B=1∧w.C+2=v.U+v.V∧w.D+v.U=2∧w.F=v.R∧w.H+v.R+v.Q=3∧w.I+1=v.Q∧w.K+1=v.R∧w.M=1∧w.A=0:=by exact JZ 0 1 7 [d,d,d,u,u,d,u,d,e] m
lemma ns{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.B∧1≤v.I∧v.R+v.Q≤2∧2≤v.Q+v.U∧v.U+v.V≤1):w.B=1∧w.D=v.V∧w.F=v.R∧w.H+v.R+v.Q=3∧w.I+1=v.Q∧w.K+1=v.R∧w.M=1∧w.A+w.C=0:=by exact JZ 0 1 7 [d,d,d,u,u,d,d,l,e] m
abbrev R498(v w:CV):Prop:=v.M+v.I+v.K+v.C=0∧w.A=v.Q+1∧w.B+2=v.V∧w.C=3∧w.F=2∧w.I+2=v.R∧w.K=1∧w.M=1∧w.E+w.H=0
lemma nt{v w:CV}(m:N0 v w)(g:v.M+v.I+v.K+v.C=0∧v.A=1∧1≤v.H∧2≤v.R∧3≤v.U∧2≤v.V):R498 v w:=by exact ⟨g.1,JZ 0 1 6 [d,u,d,l,u,h,d,u,d,e] m⟩
lemma nu{v w:CV}(m:N0 v w)(g:v.M+v.I+v.K+v.C=0∧v.A=1∧1≤v.H∧2≤v.R∧3≤v.U∧v.V≤1∧2≤2*v.V):w.B=v.Q+1∧w.C=v.V+1∧w.D+3=v.U∧w.F=2∧w.M=1∧w.A+w.E+w.H=0:=by exact JZ 0 1 6 [d,u,d,l,u,h,d,d,e] m
abbrev R500(v w:CV):Prop:=v.M+v.I+v.K+v.C=0∧2≤v.R∧2*v.V≤1∧w.A+v.V=v.Q+1∧w.B=v.V∧w.C=v.V+1∧w.D+3=v.U∧w.F=2∧w.I+2=v.R∧w.K=1∧w.M=1∧w.E+w.H=0
lemma nv{v w:CV}(m:N0 v w)(g:v.M+v.I+v.K+v.C=0∧v.A=1∧1≤v.H∧2≤v.R∧3≤v.U∧2*v.V≤1):R500 v w:=by exact ⟨g.1,g.2.2.2.1,g.2.2.2.2.2,JZ 0 1 6 [d,u,d,l,u,h,d,d,d,e] m⟩
abbrev R501(v w:CV):Prop:=v.M+v.I+v.K+v.C=0∧2≤v.R∧v.U≤2∧w.A=v.Q+1∧w.C=v.U∧w.E+v.U=3∧w.F+1=v.U∧w.I+2=v.R∧w.K=1∧w.M=1∧w.D+w.H=0
lemma nw{v w:CV}(m:N0 v w)(g:v.M+v.I+v.K+v.C=0∧v.A=1∧1≤v.H∧2≤v.R∧v.U≤2∧2≤v.V):R501 v w:=by exact ⟨g.1,g.2.2.2.1,g.2.2.2.2.1,JZ 0 1 6 [d,u,d,l,d,u,h,u,d,e] m⟩
lemma nx{v w:CV}(m:N0 v w)(g:v.M+v.I+v.K+v.C=0∧v.A=1∧1≤v.H∧2≤v.R∧v.U≤2∧v.V≤1∧2≤2*v.V):w.B=v.Q+1∧w.E+v.U=3∧w.K=1∧w.M=1∧w.A+w.D+w.H=0:=by exact JZ 0 1 6 [d,u,d,l,d,u,h,d,e] m
abbrev R503(v w:CV):Prop:=v.M+v.I+v.K+v.C=0∧2≤v.R∧v.U≤2∧2*v.V≤1∧w.A+v.V=v.Q+1∧w.B=v.V∧w.C+2=v.U+v.V∧w.E+v.U=3∧w.F+1=v.U∧w.I+2=v.R∧w.K=1∧w.M=1∧w.D+w.H=0
lemma ny{v w:CV}(m:N0 v w)(g:v.M+v.I+v.K+v.C=0∧v.A=1∧1≤v.H∧2≤v.R∧v.U≤2∧2≤v.U+v.V∧2*v.V≤1):R503 v w:=by exact ⟨g.1,g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.2,JZ 0 1 6 [d,u,d,l,d,u,h,d,d,e] m⟩
lemma nz{v w:CV}(m:N0 v w)(g:v.M+v.I+v.K+v.C=0∧v.A=1∧1≤v.H∧2≤v.R∧v.U+v.V≤1):w.C=v.Q+1∧w.E=v.V+1∧w.F+1=v.U∧w.K=1∧w.M=1∧w.A+w.B+w.D+w.H=0:=by exact JZ 0 1 6 [d,u,d,l,d,d,l,e] m
abbrev R505(v w:CV):Prop:=v.M+v.I+v.K+v.C=0∧1≤v.B∧v.R≤1∧w.A=v.Q+1∧w.C=3∧w.D+3=v.U∧w.F=v.R∧w.H+v.R=2∧w.K+1=v.R∧w.M=1∧w.E+w.I=0
lemma nA{v w:CV}(m:N0 v w)(g:v.M+v.I+v.K+v.C=0∧v.A=1∧1≤v.B∧1≤v.H∧v.R≤1∧3≤v.U∧2≤v.V):R505 v w:=by exact ⟨g.1,g.2.2.1,g.2.2.2.2.1,JZ 0 1 6 [d,d,l,u,u,h,d,u,d,e] m⟩
lemma nB{v w:CV}(m:N0 v w)(g:v.M+v.I+v.K+v.C=0∧v.A=1∧1≤v.B∧1≤v.H∧v.R≤1∧3≤v.U∧v.V≤1∧2≤2*v.V):w.B=v.Q+1∧w.C=v.V+1∧w.D+3=v.U∧w.F=v.R∧w.H+v.R=2∧w.M=1∧w.A+w.E+w.I=0:=by exact JZ 0 1 6 [d,d,l,u,u,h,d,d,e] m
lemma nC{v w:CV}(m:N0 v w)(g:v.M+v.I+v.K+v.C=0∧v.A=1∧1≤v.B∧1≤v.H∧v.R≤1∧3≤v.U∧2*v.V≤1):w.A+v.V=v.Q+1∧w.B=v.V∧w.C=v.V+1∧w.F=v.R∧w.H+v.R=2∧w.K+1=v.R∧w.M=1∧w.E+w.I=0:=by exact JZ 0 1 6 [d,d,l,u,u,h,d,d,d,e] m
abbrev R508(v w:CV):Prop:=v.M+v.I+v.K+v.C=0∧v.R≤1∧3≤v.R+v.U∧v.U≤2∧w.A=v.Q+1∧w.C=v.U∧w.E+v.U=3∧w.F+3=v.R+v.U∧w.H+v.R=2∧w.K+1=v.R∧w.M=1∧w.D+w.I=0
lemma nD{v w:CV}(m:N0 v w)(g:v.M+v.I+v.K+v.C=0∧v.A=1∧1≤v.H∧v.R≤1∧3≤v.R+v.U∧v.U≤2∧2≤v.V):R508 v w:=by exact ⟨g.1,g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.1,JZ 0 1 6 [d,d,l,u,d,u,h,u,d,e] m⟩
lemma nE{v w:CV}(m:N0 v w)(g:v.M+v.I+v.K+v.C=0∧v.A=1∧1≤v.H∧v.R≤1∧3≤v.R+v.U∧v.U≤2∧v.V≤1∧2≤2*v.V):w.B=v.Q+1∧w.C+2=v.U+v.V∧w.E+v.U=3∧w.M=1∧w.A+w.D+w.I=0:=by exact JZ 0 1 6 [d,d,l,u,d,u,h,d,e] m
lemma nF{v w:CV}(m:N0 v w)(g:v.M+v.I+v.K+v.C=0∧v.A=1∧1≤v.H∧v.R≤1∧3≤v.R+v.U∧v.U≤2∧2*v.V≤1):w.A+v.V=v.Q+1∧w.B=v.V∧w.C+2=v.U+v.V∧w.E+v.U=3∧w.F+3=v.R+v.U∧w.H+v.R=2∧w.K+1=v.R∧w.M=1∧w.D+w.I=0:=by exact JZ 0 1 6 [d,d,l,u,d,u,h,d,d,e] m
abbrev R511(v w:CV):Prop:=v.M+v.I+v.K+v.C=0∧1≤v.B∧v.R+v.U≤2∧w.A=v.Q+1∧w.C=v.U∧w.E=v.R∧w.F+v.R+v.U=3∧w.H+1=v.U∧w.K+1=v.R∧w.M=1∧w.D+w.I=0
lemma nG{v w:CV}(m:N0 v w)(g:v.M+v.I+v.K+v.C=0∧v.A=1∧1≤v.B∧1≤v.H∧v.R+v.U≤2∧2≤v.V):R511 v w:=by exact ⟨g.1,g.2.2.1,g.2.2.2.2.1,JZ 0 1 6 [d,d,l,d,u,u,h,u,d,e] m⟩
lemma nH{v w:CV}(m:N0 v w)(g:v.M+v.I+v.K+v.C=0∧v.A=1∧1≤v.B∧1≤v.H∧v.R+v.U≤2∧2≤v.U+v.V∧v.V≤1):w.B=v.Q+1∧w.C+2=v.U+v.V∧w.E=v.R∧w.H+1=v.U∧w.K+1=v.R∧w.M=1∧w.A+w.D+w.I=0:=by exact JZ 0 1 6 [d,d,l,d,u,u,h,d,e] m
lemma nI{v w:CV}(m:N0 v w)(g:v.M+v.I+v.K+v.C=0∧v.A=1∧1≤v.B∧1≤v.H∧v.R≤1∧v.U+v.V≤1):w.C=v.Q+1∧w.E+2=v.R+v.U+v.V∧w.F+v.R+v.U=3∧w.H+1=v.U∧w.K+1=v.R∧w.M=1∧w.A+w.B+w.D+w.I=0:=by exact JZ 0 1 6 [d,d,l,d,u,d,l,e] m
abbrev R514(v w:CV):Prop:=v.M+v.B+v.C+v.K=0∧w.A=v.R+1∧w.C=2∧w.E=2∧w.I=2∧w.H+w.K+w.M=0
lemma nJ{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.K=0∧v.A=1∧1≤v.D∧2≤v.Q∧2≤v.U∧2≤v.V):R514 v w:=by exact ⟨g.1,JZ 0 3 7 [l,l,u,h,d,u,d,u,d,e] m⟩
lemma nK{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.K=0∧v.A=1∧1≤v.D∧2≤v.Q∧2≤v.U∧v.V≤1∧2≤2*v.V):w.B=v.R+1∧w.E=2∧w.I=2∧w.A+w.H+w.K+w.M=0:=by exact JZ 0 3 7 [l,l,u,h,d,u,d,d,e] m
abbrev R516(v w:CV):Prop:=v.M+v.B+v.C+v.K=0∧2*v.V≤1∧w.A+v.V=v.R+1∧w.B=v.V∧w.C=v.V∧w.D+2=v.U∧w.E=2∧w.I=2∧w.H+w.K+w.M=0
lemma nL{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.K=0∧v.A=1∧1≤v.D∧2≤v.Q∧2≤v.U∧2*v.V≤1):R516 v w:=by exact ⟨g.1,g.2.2.2.2.2,JZ 0 3 7 [l,l,u,h,d,u,d,d,d,e] m⟩
abbrev R517(v w:CV):Prop:=v.M+v.B+v.C+v.K=0∧1≤v.I∧v.Q≤1∧w.A=v.R+1∧w.C=2∧w.D+2=v.U∧w.E=v.Q∧w.H+v.Q=2∧w.I=v.Q∧w.F+w.K+w.M=0
lemma nM{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.K=0∧v.A=1∧1≤v.D∧1≤v.I∧v.Q≤1∧2≤v.U∧2≤v.V):R517 v w:=by exact ⟨g.1,g.2.2.2.1,g.2.2.2.2.1,JZ 0 3 7 [l,l,d,u,h,u,d,u,d,e] m⟩
lemma nN{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.K=0∧v.A=1∧1≤v.D∧1≤v.I∧v.Q≤1∧2≤v.U∧v.V≤1∧2≤2*v.V):w.B=v.R+1∧w.D+2=v.U∧w.E=v.Q∧w.H+v.Q=2∧w.I=v.Q∧w.A+w.F+w.K+w.M=0:=by exact JZ 0 3 7 [l,l,d,u,h,u,d,d,e] m
lemma nO{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.K=0∧v.A=1∧1≤v.D∧1≤v.I∧v.Q≤1∧2≤v.U∧2*v.V≤1):w.A+v.V=v.R+1∧w.B=v.V∧w.C=v.V∧w.E=v.Q∧w.H+v.Q=2∧w.I=v.Q∧w.F+w.K+w.M=0:=by exact JZ 0 3 7 [l,l,d,u,h,u,d,d,d,e] m
abbrev R520(v w:CV):Prop:=v.M+v.B+v.C+v.I+v.K=0∧w.A=v.R+1∧w.C+v.Q=3∧w.H+v.Q=1∧w.I=v.Q+1∧w.E+w.F+w.K+w.M=0
lemma nP{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.I+v.K=0∧v.A=1∧1≤v.D∧1≤v.H∧3≤v.Q+v.U∧2≤v.Q+v.V):R520 v w:=by exact ⟨g.1,JZ 0 3 6 [l,l,d,u,h,h,d,u,d,e] m⟩
lemma nQ{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.I+v.K=0∧v.A=1∧1≤v.D∧1≤v.H∧3≤v.Q+v.U∧v.Q+v.V≤1∧2≤v.Q+2*v.V):w.B=v.R+1∧w.C=v.V+1∧w.D+3=v.Q+v.U∧w.H+v.Q=1∧w.I=v.Q+1∧w.A+w.E+w.F+w.K+w.M=0:=by exact JZ 0 3 6 [l,l,d,u,h,h,d,d,e] m
abbrev R522(v w:CV):Prop:=v.M+v.B+v.C+v.I+v.K=0∧v.Q+2*v.V≤1∧w.A+v.V=v.R+1∧w.B=v.V∧w.C=v.V+1∧w.H+v.Q=1∧w.I=v.Q+1∧w.E+w.F+w.K+w.M=0
lemma nR{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.I+v.K=0∧v.A=1∧1≤v.D∧1≤v.H∧3≤v.Q+v.U∧v.Q+2*v.V≤1):R522 v w:=by exact ⟨g.1,g.2.2.2.2.2,JZ 0 3 6 [l,l,d,u,h,h,d,d,d,e] m⟩
abbrev R523(v w:CV):Prop:=v.M+v.B+v.C+v.I+v.K=0∧1≤v.D∧v.Q+v.U≤2∧w.A=v.R+1∧w.C=v.U∧w.F+v.Q+v.U=3∧w.H+2=v.U∧w.I=v.Q+1∧w.D+w.E+w.K+w.M=0
lemma nS{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.I+v.K=0∧v.A=1∧1≤v.D∧1≤v.H∧v.Q+v.U≤2∧2≤v.Q+v.V):R523 v w:=by exact ⟨g.1,g.2.2.1,g.2.2.2.2.1,JZ 0 3 6 [l,l,d,d,u,h,h,u,d,e] m⟩
lemma nT{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.I+v.K=0∧v.A=1∧1≤v.D∧1≤v.H∧v.Q+v.U≤2∧v.Q+v.V≤1∧2≤v.Q+2*v.V):w.B=v.R+1∧w.F+v.Q+v.U=3∧w.H+2=v.U∧w.I=v.Q+1∧w.A+w.D+w.E+w.K+w.M=0:=by exact JZ 0 3 6 [l,l,d,d,u,h,h,d,e] m
lemma nU{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.I+v.K=0∧v.A=1∧1≤v.D∧1≤v.H∧v.Q+v.U≤2∧v.Q+2*v.V≤1):w.A+v.V=v.R+1∧w.B=v.V∧w.C+2=v.Q+v.U+v.V∧w.F+v.Q+v.U=3∧w.H+2=v.U∧w.I=v.Q+1∧w.D+w.E+w.K+w.M=0:=by exact JZ 0 3 6 [l,l,d,d,u,h,h,d,d,e] m
lemma nV{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D+v.E+v.K=0∧v.A=1∧3≤v.Q∧v.U≤1∧2≤v.R+v.U+v.V∧v.R+v.V≤1):w.C+1=v.R+v.U+v.V∧w.D+v.U=2∧w.E=v.U+1∧w.I=2∧w.A+w.B+w.H+w.K+w.M=0:=by exact JZ 0 5 7 [l,l,u,h,d,d,u,e] m
lemma nW{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D+v.E+v.K=0∧v.A=1∧3≤v.Q∧v.U≤1∧2≤v.R+v.V):w.B+1=v.R+v.V∧w.D+v.U=2∧w.E=v.U+1∧w.I=2∧w.A+w.H+w.K+w.M=0:=by exact JZ 0 5 7 [l,l,u,h,d,d,u,u,e] m
lemma nX{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D+v.E+v.K=0∧v.A=1∧1≤v.I∧v.Q≤2∧v.U≤1∧2≤v.R+v.U+v.V∧v.R+v.V≤1):w.C+1=v.R+v.U+v.V∧w.D+v.U=2∧w.E+2=v.Q+v.U∧w.H+v.Q=3∧w.I+1=v.Q∧w.A+w.B+w.F+w.K+w.M=0:=by exact JZ 0 5 7 [l,l,d,u,h,d,u,e] m
abbrev R529(v w:CV):Prop:=v.M+v.B+v.C+v.D+v.E+v.K=0∧v.Q≤2∧2≤v.R+v.V∧w.B+1=v.R+v.V∧w.C=v.U∧w.D+v.U=2∧w.E+2=v.Q+v.U∧w.H+v.Q=3∧w.I+1=v.Q∧w.A+w.F+w.K+w.M=0
lemma nY{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D+v.E+v.K=0∧v.A=1∧v.Q≤2∧2≤v.Q+v.U∧v.U≤1∧2≤v.R+v.V):R529 v w:=by exact ⟨g.1,g.2.2.1,g.2.2.2.2.2,JZ 0 5 7 [l,l,d,u,h,d,u,u,e] m⟩
lemma nZ{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D+v.E+v.I+v.K=0∧v.A=1∧1≤v.F∧1≤v.H∧v.U≤1∧v.R+v.Q+v.V≤1):w.C+1=v.R+v.Q+v.U+v.V∧w.F=2∧w.A+w.B+w.D+w.E+w.H+w.I+w.K+w.M=0:=by exact JZ 0 5 6 [l,l,l,l,u,h,h,e] m
abbrev R531(v w:CV):Prop:=v.M+v.B+v.C+v.D+v.E+v.I+v.K=0∧2≤v.R+v.Q+v.V∧w.B+1=v.R+v.Q+v.V∧w.C=v.U∧w.F=2∧w.A+w.D+w.E+w.H+w.I+w.K+w.M=0
lemma o0{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D+v.E+v.I+v.K=0∧v.A=1∧1≤v.H∧v.U≤1∧2≤v.R+v.Q+v.V):R531 v w:=by exact ⟨g.1,g.2.2.2.2,JZ 0 5 6 [l,l,l,l,u,h,h,u,e] m⟩
lemma o1{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D+v.E+v.F+v.K=0∧v.A=1∧1≤v.H∧3≤v.Q∧v.U≤1):w.C=v.R+v.V+1∧w.E=v.U+1∧w.I=2∧w.A+w.B+w.D+w.H+w.K+w.M=0:=by exact JZ 0 6 7 [l,l,u,h,d,d,l,e] m
lemma o2{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D+v.E+v.F+v.K=0∧v.A=1∧1≤v.H∧1≤v.I∧v.Q≤2∧v.U≤1):w.C=v.R+v.V+1∧w.E+2=v.Q+v.U∧w.H+v.Q=3∧w.I+1=v.Q∧w.A+w.B+w.D+w.F+w.K+w.M=0:=by exact JZ 0 6 7 [l,l,d,u,h,d,l,e] m
lemma o3{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D+v.E+v.F+v.I+v.K=0∧v.A=1∧1≤v.H∧v.U≤1):w.E=v.R+v.Q+v.U∧w.F=v.V+1∧w.A+w.B+w.C+w.D+w.H+w.I+w.K+w.M=0:=by exact JZ 0 6 6 [l,l,l,l,d,e] m
lemma o4{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧v.Q≤1∧v.U≤2∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.C=v.V∧w.E=v.Q∧w.H=v.Q+1∧w.M=1∧w.A+w.D=0:=by exact JZ 0 1 8 [d,u,d,d,u,u,l,d,e] m
lemma o5{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧1≤v.R∧2≤v.Q∧2≤v.U∧v.U≤2∧v.U≤v.V∧v.V≤v.U):w.A+1=v.V∧w.C=v.U∧w.E=2∧w.F+2=v.Q∧w.H=1∧w.K=3∧w.B+w.D+w.M=0:=by exact JZ 0 2 9 [l,u,d,u,d,u,l,u,l,e] m
lemma o6{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧2≤v.R∧2≤v.Q∧v.Q≤2∧v.Q≤v.U∧v.U≤v.Q∧v.U≤v.V):w.A+1=v.U∧w.C=v.U∧w.E=v.Q∧w.H=2∧w.K=2∧w.D+w.F+w.M=0:=by exact JZ 0 2 8 [l,u,d,u,l,u,l,u,d,e] m
lemma o7{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧2≤v.Q∧2≤v.U∧v.U≤2∧v.U≤v.V∧v.V≤v.U):w.A+1=v.V:=by exact JZ 0 1 8 [d,u,d,u,d,u,l,u,l,e] m
lemma o8{v w:CV}(m:N0 v w)(g:v.B+v.C=0∧v.A=1∧v.M=1∧1≤v.D∧2≤v.R∧v.R≤2∧v.R≤v.Q+1∧v.Q+1≤v.R∧v.Q+1≤v.U∧v.Q+1≤v.V):w.A=v.Q:=by exact JZ 0 3 9 [l,u,l,u,l,u,d,u,d,e] m
lemma o9{v w:CV}(m:N0 v w)(g:v.B+v.C=0∧v.A=1∧v.M=1∧1≤v.D∧2≤v.R∧v.R≤2∧v.R≤v.Q+1∧v.Q+1≤v.R∧v.Q+1≤v.U∧v.Q+1≤v.V∧v.V≤v.Q+1):w.A+1=v.V:=by exact JZ 0 3 9 [l,u,l,u,l,u,d,u,l,e] m
lemma oa{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧v.R≤1∧v.Q≤v.R+1∧v.Q≤v.U∧v.V+1≤v.Q∧v.Q≤2*v.V):w.B+1=v.Q∧w.C=v.V∧w.E=v.Q∧w.K=3∧w.A+w.F+w.I+w.M=0:=by exact JZ 0 2 9 [l,u,l,u,l,u,d,d,e] m
lemma ob{v w:CV}(m:N0 v w)(g:v.B+v.C=0∧v.A=1∧v.M=1∧1≤v.D∧v.R≤1∧1≤v.Q∧v.U≤1∧2≤v.V):w.A=1∧w.B+2=v.V∧w.C=v.U∧w.D+v.U=2∧w.E+1=v.U∧w.F+1=v.Q∧w.H=v.R∧w.I+v.R=2∧w.K=v.R+1∧w.M=0:=by exact JZ 0 3 9 [l,d,u,u,d,d,u,u,d,e] m
lemma oc{v w:CV}(m:N0 v w)(g:v.B+v.C+v.I=0∧v.A=1∧v.M=1∧1≤v.D∧v.R≤1∧1≤v.R+v.Q∧v.Q+v.U≤1∧2≤v.Q+v.V):w.A=1∧w.B+2=v.Q+v.V∧w.C=v.U∧w.E+v.Q+v.U=2∧w.F+1=v.U∧w.H+1=v.R+v.Q∧w.I+v.R=2∧w.K=v.R+1∧w.D+w.M=0:=by exact JZ 0 3 9 [l,d,u,d,d,u,h,u,d,e] m
lemma od{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D=0∧v.A=1∧v.M=1∧1≤v.E∧v.R≤1∧2≤v.Q∧1≤v.U∧v.U≤1∧v.U+1≤v.V):w.A=v.U∧w.B+v.U+1=v.V∧w.C=v.U∧w.E=2∧w.F+2=v.Q∧w.H=v.R∧w.I+v.R=2∧w.K=v.R+1∧w.D+w.M=0:=by exact JZ 0 4 9 [l,d,u,u,d,u,l,u,d,e] m
lemma oe{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.H=0∧v.A=1∧v.M=1∧1≤v.E∧v.R≤1∧2≤v.Q∧2≤v.U+v.V):w.A=1∧w.B+2=v.U+v.V∧w.D+v.U=1∧w.E=v.U+1∧w.F+2=v.Q∧w.H=v.R∧w.I+v.R=2∧w.K=v.R+1∧w.C+w.M=0:=by exact JZ 0 4 9 [l,d,u,u,d,d,u,h,d,e] m
lemma og{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D=0∧v.A=1∧v.M=1∧1≤v.E∧v.R≤1∧2≤v.R+v.Q∧v.Q≤1∧1≤v.U∧v.U≤1∧v.U+1≤v.V):w.A=v.U∧w.B+v.U+1=v.V∧w.C=v.U∧w.E=v.Q∧w.F+v.Q=2∧w.H+2=v.R+v.Q∧w.I+v.R=2∧w.K=v.R+1∧w.D+w.M=0:=by exact JZ 0 4 9 [l,d,u,d,u,u,l,u,d,e] m
lemma oh{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.H=0∧v.A=1∧v.M=1∧1≤v.E∧v.R≤1∧2≤v.R+v.Q∧v.Q≤1∧2≤v.U+v.V):w.A=1∧w.B+2=v.U+v.V∧w.D+v.U=1∧w.E+1=v.Q+v.U∧w.F+v.Q=2∧w.H+2=v.R+v.Q∧w.I+v.R=2∧w.K=v.R+1∧w.C+w.M=0:=by exact JZ 0 4 9 [l,d,u,d,u,d,u,h,d,e] m
lemma oi{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.I=0∧v.A=1∧v.M=1∧1≤v.E∧v.R≤1∧1≤v.Q+v.U∧v.Q+v.U≤1∧v.U+1≤v.V):w.A=v.Q+v.U∧w.B+v.U+1=v.V∧w.C=v.U∧w.F=v.R∧w.H+v.R+v.Q=2∧w.I=v.Q∧w.K=v.R+1∧w.D+w.E+w.M=0:=by exact JZ 0 4 9 [l,d,d,u,u,h,l,u,d,e] m
lemma oj{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D=0∧v.A=1∧v.M=1∧1≤v.E∧v.R≤1∧1≤v.R+v.Q+v.U∧v.Q+v.U≤0∧2≤v.Q+v.U+v.V):w.A=1∧w.B+2=v.Q+v.U+v.V∧w.E+v.Q+v.U=1∧w.F+1=v.R+v.Q+v.U∧w.H+v.R+v.Q=2∧w.I=v.Q∧w.K=v.R+1∧w.C+w.D+w.M=0:=by exact JZ 0 4 9 [l,d,d,u,d,u,h,h,d,e] m
lemma ok{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤3∧v.R≤v.Q+1∧v.R≤v.U+1∧v.V+2≤v.R∧v.R≤2*v.V+1):w.B+2=v.R∧w.C=v.V∧w.E+1=v.R∧w.M=1∧w.A+w.I=0:=by exact JZ 0 1 8 [d,u,l,u,d,u,d,d,e] m
lemma ol{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤3∧v.R≤v.Q+1∧v.U+2≤v.R∧v.R≤v.U+v.V+1∧v.V+2≤v.R):w.B+2=v.R∧w.C+v.R=v.U+v.V+1∧w.D+v.U+1=v.R∧w.E=v.U∧w.H=v.R∧w.M=1∧w.A+w.I=0:=by exact JZ 0 1 8 [d,u,l,u,d,d,u,d,e] m
lemma om{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧1≤v.R∧v.R≤1∧v.R+1≤v.Q∧v.Q≤v.R+1∧v.Q≤v.U∧v.Q≤v.V):w.A+1=v.Q:=by exact JZ 0 2 9 [l,u,l,u,l,u,d,u,d,e] m
lemma on{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧1≤v.R∧v.R≤1∧v.Q≤1∧v.R+v.Q≤v.U∧v.R+v.Q≤v.V∧v.V≤v.R+v.Q):w.A+1=v.V:=by exact JZ 0 2 9 [l,u,l,l,u,u,d,u,l,e] m
lemma oo{v w:CV}(m:N0 v w)(g:v.A+v.C+v.I=0∧v.M=1∧1≤v.B∧1≤v.Q+v.V):w.B=v.Q+v.V∧w.D=v.U∧w.I=v.R∧w.M=1∧w.A+w.C+w.E+w.F+w.H+w.K=0:=by exact JZ 0 1 9 [u,l,u,h,l,l,u,l,e] m
lemma oq{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤3∧v.Q+1≤v.R∧v.U≤v.Q∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.C=v.V∧w.E=v.Q∧w.M=1∧w.A+w.D+w.F+w.I=0:=by exact JZ 0 1 8 [d,u,l,u,l,u,l,d,e] m
lemma os{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧v.R≤3∧v.R≤v.Q+1∧v.Q+1≤v.R∧v.Q≤v.U∧v.U≤v.Q∧2*v.V+1≤v.U):w.A+v.V+1=v.U∧w.B=v.V∧w.C=v.V∧w.E=v.Q∧w.H=v.R∧w.K=1∧w.M=1∧w.D+w.F+w.I=0:=by exact JZ 0 1 8 [d,u,l,u,l,u,l,d,d,e] m
lemma ot{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧2≤v.Q∧v.Q≤2∧v.Q≤v.U∧v.Q≤v.V∧v.V≤v.Q):w.A+1=v.V∧w.C=v.Q∧w.E=v.Q∧w.H=2∧w.K=2∧w.M=1∧w.B+w.F=0:=by exact JZ 0 1 9 [d,u,d,u,l,u,d,u,l,e] m
lemma ou{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧1≤v.R∧v.R≤1∧v.R+1≤v.Q∧v.Q≤v.R+1∧v.Q≤v.U∧v.Q≤v.V∧v.V≤v.Q):w.A+1=v.V:=by exact JZ 0 2 9 [l,u,l,u,l,u,d,u,l,e] m
lemma ov{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.I=0∧v.A=1∧v.M=1∧1≤v.E∧v.R≤1∧1≤v.U∧2≤v.V∧v.V≤2):w.A+1=v.Q+v.V:=by exact JZ 0 4 9 [l,d,l,u,u,h,d,u,l,e] m
lemma ow{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧v.R≤3∧v.R≤v.Q+1∧v.U+2≤v.R∧v.R≤v.U+v.V+1∧v.V≤1):w.B+1=v.U+v.V∧w.D+v.U+1=v.R∧w.E=v.U∧w.H=v.R∧w.M=1∧w.A+w.C+w.I=0:=by exact JZ 0 1 8 [d,u,l,u,d,d,u,l,e] m
lemma ox{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤3∧v.R≤v.Q+1∧v.U+v.V+2≤v.R∧v.R≤v.U+2*v.V+1):w.C+2=v.R∧w.D=v.V∧w.E=v.U∧w.F+v.R=v.Q+1∧w.H=v.R∧w.M=1∧w.A+w.B+w.I=0:=by exact JZ 0 1 8 [d,u,l,u,d,d,d,e] m
lemma oy{v w:CV}(m:N0 v w)(g:v.M+v.D+v.H=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤3∧v.Q+1≤v.R∧v.V+1≤v.Q∧v.Q≤2*v.V):w.C+1=v.Q+v.U∧w.D=v.V∧w.H=v.R∧w.M=1∧w.A+w.B+w.E+w.F+w.I=0:=by exact JZ 0 1 8 [d,u,l,u,l,l,d,e] m
lemma oz{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧v.R≤3∧v.R≤v.Q+1∧v.Q+1≤v.R∧v.U+1≤v.Q∧v.Q≤v.V):w.A+1=v.Q∧w.B+v.Q=v.V∧w.C=v.U∧w.E=v.U∧w.H=v.R∧w.K=1∧w.M=1∧w.F+w.I=0:=by exact JZ 0 1 8 [d,u,l,u,l,d,u,u,d,e] m
lemma oA{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧v.R≤1∧v.Q≤1∧v.R+v.Q≤v.U∧v.V+1≤v.R+v.Q∧v.R+v.Q≤2*v.V):w.B+1=v.R+v.Q∧w.E=v.Q∧w.F=v.R∧w.K=3∧w.A+w.H+w.I+w.M=0:=by exact JZ 0 2 9 [l,u,l,l,u,u,d,d,e] m
lemma oB{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧v.R≤3∧v.Q+2≤v.R∧v.R≤v.U+1∧v.U+1≤v.R∧v.U≤v.V):w.A+1=v.U∧w.C=v.U∧w.E=v.Q∧w.F+v.Q+1=v.R∧w.H=v.Q+1∧w.K=1∧w.M=1∧w.D+w.I=0:=by exact JZ 0 1 8 [d,u,l,d,u,u,l,u,d,e] m
lemma oC{v w:CV}(m:N0 v w)(g:v.M+v.D+v.H=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧v.R≤3∧v.R≤v.Q+1∧v.Q+1≤v.R∧v.Q≤v.V∧v.V≤v.Q):w.A+1=v.U+v.V∧w.D=v.Q∧w.H=v.R∧w.K=1∧w.M=1∧w.B+w.C+w.E+w.F+w.I=0:=by exact JZ 0 1 8 [d,u,l,u,l,l,u,h,l,e] m
lemma oD{v w:CV}(m:N0 v w)(g:v.B+v.C+v.I+v.E+v.F=0∧v.A=1∧v.M=1∧1≤v.D∧v.R≤1∧1≤v.R+v.Q∧v.R+1≤v.U):w.A=v.R+v.Q+v.V:=by exact JZ 0 3 9 [l,d,u,l,u,h,d,l,l,e] m
lemma oE{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤3∧v.Q+2≤v.R∧v.R≤v.Q+v.U+1∧v.V≤v.Q∧v.U≤v.V):w.B+1=v.U+v.V∧w.D=v.Q∧w.F+v.Q+1=v.R∧w.H=v.Q+1∧w.M=1∧w.A+w.C+w.E+w.I=0:=by exact JZ 0 1 8 [d,u,l,d,u,l,u,l,e] m
lemma oF{v w:CV}(m:N0 v w)(g:v.M+v.C+v.I=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧v.R≤3∧v.Q+v.U+2≤v.R∧v.R≤v.Q+v.U+v.V+1∧v.Q+v.V≤1):w.B+1=v.Q+v.U+v.V∧w.E+v.Q+v.U+1=v.R∧w.H=v.Q+1∧w.M=1∧w.A+w.C+w.D+w.I=0:=by exact JZ 0 1 8 [d,u,l,d,d,u,h,l,e] m
lemma oG{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧v.Q≤1∧2≤v.U∧v.U≤2∧v.U≤v.V∧v.V≤v.U):w.A+1=v.V∧w.C=v.U∧w.E=v.Q∧w.F+v.Q=2∧w.H=v.Q∧w.K=2∧w.M=1∧w.B+w.D=0:=by exact JZ 0 1 9 [d,u,d,d,u,u,l,u,l,e] m
lemma oH{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧v.R≤1∧v.Q≤v.R∧v.R+1≤v.Q+v.U∧v.U≤v.R∧v.R+1≤v.V∧v.V≤v.R+1):w.A+1=v.V∧w.C=v.U∧w.D+v.U=v.R+1∧w.E+v.R+1=v.Q+v.U∧w.F+v.Q=v.R+1∧w.H+1=v.Q∧w.K=3∧w.B+w.I+w.M=0:=by exact JZ 0 2 9 [l,u,l,d,u,d,u,u,l,e] m
lemma oI{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧1≤v.R∧2≤v.Q∧v.U≤1∧2≤v.V∧v.V≤2):w.A+1=v.V∧w.C=v.U∧w.D+v.U=2∧w.E=v.U∧w.F+2=v.Q∧w.H=1∧w.I+1=v.R∧w.K=3∧w.B+w.M=0:=by exact JZ 0 2 9 [l,u,d,u,d,d,u,u,l,e] m
lemma oJ{v w:CV}(m:N0 v w)(g:v.M+v.B+v.D+v.H=0∧v.A=1∧1≤v.C∧2≤v.R∧2≤v.Q∧v.Q≤2∧v.Q≤v.V∧v.V≤v.Q):w.A+1=v.U+v.V∧w.D=v.Q∧w.I+2=v.R∧w.K=2∧w.B+w.C+w.E+w.F+w.M=0:=by exact JZ 0 2 8 [l,u,d,u,l,l,u,h,l,e] m
lemma oK{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.E+v.F=0∧v.A=1∧1≤v.D∧1≤v.K∧v.R≤2∧1≤v.Q∧v.Q≤1∧v.Q+1≤v.U):w.A=v.Q+v.V:=by exact JZ 0 3 8 [l,d,u,u,l,u,d,l,l,e] m
lemma oL{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧2≤v.Q∧v.Q≤2∧v.U+1≤v.Q∧v.Q≤v.U+v.V∧v.V≤1):w.B+1=v.U+v.V∧w.D+v.U=v.Q∧w.E=v.U∧w.H=3∧w.M=1∧w.A+w.C+w.F=0:=by exact JZ 0 1 8 [d,u,d,u,l,d,u,l,e] m
lemma oM{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧2≤v.Q∧v.Q≤2∧v.U+1≤v.Q∧v.Q≤v.U+v.V∧v.V≤1):w.B+1=v.U+v.V∧w.E=v.U∧w.H=v.R∧w.I+v.R=3∧w.M=1∧w.A+w.C+w.F=0:=by exact JZ 0 1 8 [d,d,u,u,l,d,u,l,e] m
lemma oN{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧2≤v.R∧v.Q≤1∧2≤v.U∧v.U≤2∧v.U≤v.V∧v.V≤v.U):w.A+1=v.V:=by exact JZ 0 2 8 [l,u,d,d,u,u,l,u,l,e] m
lemma oO{v w:CV}(m:N0 v w)(g:v.M+v.D+v.H=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧2≤v.Q∧2≤v.V∧v.V≤2):w.A+1=v.U+v.V∧w.D=2∧w.F+2=v.Q∧w.H=3∧w.K=1∧w.M=1∧w.B+w.C+w.E=0:=by exact JZ 0 1 8 [d,u,d,u,d,l,u,h,l,e] m
lemma oP{v w:CV}(m:N0 v w)(g:v.M+v.B+v.D+v.H=0∧v.A=1∧1≤v.C∧2≤v.R∧v.R≤2∧v.R≤v.Q∧v.R≤v.V∧v.V≤v.R):w.A+1=v.U+v.V∧w.D=v.R∧w.F+v.R=v.Q∧w.H=v.R∧w.K=2∧w.B+w.C+w.E+w.I+w.M=0:=by exact JZ 0 2 8 [l,u,l,u,d,l,u,h,l,e] m
lemma oQ{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.I=0∧v.A=1∧1≤v.D∧1≤v.K∧v.R≤2∧2≤v.Q+v.U∧v.Q+v.V≤1∧2≤v.Q+2*v.V):w.B=1∧w.D+2=v.Q+v.U∧w.F+v.Q=1∧w.H+1=v.R+v.Q∧w.K+1=v.R∧w.A+w.E+w.M=0:=by exact JZ 0 3 8 [l,d,u,d,u,h,d,d,e] m
lemma oR{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧v.R≤2∧v.R≤v.Q∧v.U+1≤v.R∧v.R≤v.V):w.A+1=v.R∧w.B+v.R=v.V∧w.C=v.U∧w.E=v.U∧w.F+v.R=v.Q∧w.H=v.R∧w.K=2∧w.M=1∧w.I=0:=by exact JZ 0 1 9 [d,u,l,u,d,d,u,u,d,e] m
lemma oS{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧1≤v.R∧2≤v.Q∧v.Q≤2∧v.Q≤v.U∧v.U≤v.Q∧v.U≤v.V∧v.V≤v.U):w.A+1=v.V:=by exact JZ 0 2 9 [l,u,d,u,l,u,l,u,l,e] m
lemma oT{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧v.R≤2∧v.R≤v.Q∧v.Q≤v.R∧v.Q≤v.U∧v.Q≤v.V):w.A+1=v.Q:=by exact JZ 0 1 9 [d,u,l,u,l,u,d,u,d,e] m
lemma oU{v w:CV}(m:N0 v w)(g:v.B+v.C+v.K=0∧v.A=1∧v.M=1∧1≤v.D∧v.R+v.Q≤1∧v.U≤v.Q∧v.Q+1≤v.V):w.A=v.R+v.Q∧w.B+v.Q+1=v.V∧w.C=v.U∧w.D+v.U=v.Q+1∧w.E+1=v.U∧w.I+v.R=2∧w.K=v.R+1∧w.F+w.H+w.M=0:=by exact JZ 0 3 9 [l,d,u,h,l,d,u,u,d,e] m
lemma oV{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.K+v.H=0∧v.A=1∧v.M=1∧1≤v.E∧v.R+v.Q≤1∧1≤v.R+v.Q+v.U∧v.Q+1≤v.V):w.A=v.R+v.Q+v.U∧w.B+v.Q+1=v.V∧w.D=v.Q∧w.H+v.R+v.Q=2∧w.I=v.Q∧w.K=v.R+1∧w.C+w.E+w.F+w.M=0:=by exact JZ 0 4 9 [l,d,d,u,h,l,u,h,d,e] m
lemma oW{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧v.R≤v.Q∧v.R≤v.U∧v.V+1≤v.R∧v.R≤2*v.V):w.B+1=v.R∧w.C=v.V∧w.E=v.R∧w.I=1∧w.M=1∧w.A+w.K=0:=by exact JZ 0 1 8 [d,l,u,u,d,u,d,d,e] m
lemma oX{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧v.R≤v.Q∧v.U+1≤v.R∧v.R≤v.U+v.V∧v.V≤1):w.B+1=v.U+v.V∧w.D+v.U=v.R∧w.E=v.U∧w.H=v.R∧w.I=1∧w.M=1∧w.A+w.C+w.K=0:=by exact JZ 0 1 8 [d,l,u,u,d,d,u,l,e] m
lemma oY{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧v.R≤v.Q∧v.U+v.V+1≤v.R∧v.R≤v.U+2*v.V):w.C+1=v.R∧w.D=v.V∧w.F+v.R=v.Q∧w.H=v.R∧w.I=1∧w.M=1∧w.A+w.B+w.K=0:=by exact JZ 0 1 8 [d,l,u,u,d,d,d,e] m
lemma oZ{v w:CV}(m:N0 v w)(g:v.M+v.E+v.F=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧v.R≤v.Q∧v.U+1≤v.R∧v.R≤2*v.U):w.B+1=v.R+v.V∧w.E=v.U∧w.H=v.R∧w.I=1∧w.M=1∧w.A+w.C+w.D+w.K=0:=by exact JZ 0 1 8 [d,l,u,u,d,d,l,l,e] m
lemma q0{v w:CV}(m:N0 v w)(g:v.M+v.E+v.F=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧v.Q+1≤v.R∧v.R≤v.U∧v.U≤v.R):w.A+1=v.U+v.V∧w.E=v.Q∧w.F+v.Q=v.R∧w.H=v.Q∧w.I=1∧w.M=1∧w.B+w.C+w.D+w.K=0:=by exact JZ 0 1 8 [d,l,u,d,u,u,l,l,l,e] m
lemma qa{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧2≤v.Q∧v.Q≤2∧v.U+1≤v.Q∧v.Q≤v.V∧v.V≤v.Q):w.A+1=v.V∧w.C=v.U∧w.E=v.U∧w.H=2∧w.K=2∧w.M=1∧w.B+w.F=0:=by exact JZ 0 1 9 [d,u,d,u,l,d,u,u,l,e] m
lemma qb{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧v.R≤1∧2≤v.Q∧v.Q≤2∧v.U+1≤v.Q∧v.Q≤v.V∧v.V≤v.Q):w.A+1=v.V∧w.C=v.U∧w.D+v.U=v.Q∧w.E=v.U∧w.H=v.R∧w.I+v.R=2∧w.K=v.R∧w.M=1∧w.B+w.F=0:=by exact JZ 0 1 9 [d,d,u,u,l,d,u,u,l,e] m
lemma qc{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧v.R≤1∧v.Q≤v.R+1∧v.U≤v.Q∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.C=v.V∧w.E=v.Q∧w.H=v.R∧w.K=3∧w.A+w.D+w.F+w.I+w.M=0:=by exact JZ 0 2 9 [l,u,l,u,l,u,l,d,e] m
lemma qd{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧2≤v.R∧v.R≤2∧v.R≤v.Q∧v.Q≤v.R∧v.U+1≤v.Q∧v.Q≤v.U+v.V∧v.V≤1):w.B+1=v.U+v.V∧w.D+v.U=v.Q∧w.E=v.U∧w.H=v.R∧w.K=2∧w.A+w.C+w.F+w.I+w.M=0:=by exact JZ 0 2 8 [l,u,l,u,l,d,u,l,e] m
lemma qe{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧v.R≤1∧2≤v.Q∧v.Q≤2∧v.Q≤v.U∧v.Q≤v.V∧v.V≤v.Q):w.A+1=v.V∧w.C=v.Q∧w.E=v.Q∧w.H=v.R∧w.I+v.R=2∧w.K=v.R∧w.M=1∧w.B+w.F=0:=by exact JZ 0 1 9 [d,d,u,u,l,u,d,u,l,e] m
lemma qf{v w:CV}(m:N0 v w)(g:v.B+v.K=0∧v.A=1∧v.M=1∧1≤v.C∧2≤v.R+v.Q∧v.R+v.Q≤2∧v.Q≤v.U∧v.Q≤v.V∧v.V≤v.Q):w.A+1=v.R+v.V∧w.C=v.Q∧w.D+v.Q=v.U∧w.E=v.Q∧w.I+v.R=1∧w.K=v.R+2∧w.B+w.F+w.H+w.M=0:=by exact JZ 0 2 9 [l,d,u,h,l,u,d,u,l,e] m
lemma qg{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.D∧v.R+v.Q≤0∧2≤v.R+v.Q+v.U∧2≤v.R+v.Q+v.V∧v.R+v.Q+v.V≤2):w.A+1=v.R+v.Q+v.V∧w.C+v.R+v.Q=2∧w.D+2=v.R+v.Q+v.U∧w.H+v.R+v.Q=1∧w.I=v.Q+1∧w.K=v.R+1∧w.B+w.E+w.F+w.M=0:=by exact JZ 0 3 9 [l,d,d,u,h,h,d,u,l,e] m
lemma qh{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.I+v.K=0∧v.A=1∧v.M=1∧1≤v.E∧1≤v.R+v.U∧v.R+v.U≤1∧v.U+1≤v.V∧v.V≤v.U+1):w.A+1=v.R+v.Q+v.V∧w.C=v.U∧w.H+v.R=2∧w.K=v.R+1∧w.B+w.D+w.E+w.F+w.I+w.M=0:=by exact JZ 0 4 9 [l,d,l,u,h,h,l,u,l,e] m
lemma qi{v w:CV}(m:N0 v w)(g:v.M+v.B+v.E+v.F=0∧v.A=1∧1≤v.C∧1≤v.K∧v.R≤1∧2≤v.Q∧2≤v.U):w.A=v.V+1∧w.E=2∧w.F+2=v.Q∧w.H=v.R∧w.I+v.R=2∧w.K=v.R∧w.B+w.C+w.M=0:=by exact JZ 0 2 8 [l,d,u,u,d,u,d,l,l,e] m
lemma qj{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C=0∧v.A=1∧1≤v.D∧1≤v.K∧v.R≤1∧v.R≤v.Q∧v.Q≤v.R∧v.Q+1≤v.U∧v.Q+1≤v.V):w.A=v.Q∧w.B+v.Q+1=v.V∧w.C=v.Q+1∧w.E=v.Q∧w.H=v.R∧w.I=2∧w.F+w.K+w.M=0:=by exact JZ 0 3 8 [l,l,u,u,l,u,d,u,d,e] m
lemma qk{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D=0∧v.A=1∧1≤v.E∧1≤v.K∧v.R≤1∧1≤v.Q∧v.Q≤1∧v.R+v.Q≤v.U+1∧v.U+1≤v.R+v.Q∧v.U+1≤v.V):w.A=v.U:=by exact JZ 0 4 8 [l,l,u,l,u,u,l,u,d,e] m
lemma ql{v w:CV}(m:N0 v w)(g:v.M+v.B+v.E+v.F=0∧v.A=1∧1≤v.C∧1≤v.K∧v.R+v.Q≤2∧v.R+v.Q≤v.U∧v.U≤v.R+v.Q):w.A+1=v.U+v.V∧w.E=v.Q∧w.F=v.R∧w.I+v.R=2∧w.K=v.R∧w.B+w.C+w.D+w.H+w.M=0:=by exact JZ 0 2 8 [l,d,u,l,u,u,l,l,l,e] m
lemma qm{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D=0∧v.A=1∧1≤v.E∧v.R≤1∧1≤v.Q∧v.Q≤1∧v.U+1≤v.R∧v.Q+1≤v.V∧v.V≤v.Q+1):w.A+1=v.U+v.V:=by exact JZ 0 4 8 [l,l,u,l,u,l,u,h,l,e] m
lemma qn{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧v.R≤1∧v.R+v.Q≤2∧v.U≤v.R+v.Q∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.C=v.V∧w.E=v.Q∧w.K=v.R∧w.M=1∧w.A+w.D+w.H=0:=by exact JZ 0 1 9 [d,d,u,l,u,u,l,d,e] m
lemma qo{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.C∧v.Q≤1∧v.R+v.U≤v.Q+1∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.R+v.U∧w.C=v.V∧w.E=v.Q∧w.H+v.R=1∧w.K=v.R+2∧w.A+w.D+w.F+w.I+w.M=0:=by exact JZ 0 2 9 [l,d,l,u,h,u,l,d,e] m
lemma qp{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧v.R≤1∧v.Q+v.U≤v.R∧v.R+1≤v.U+v.V∧v.U+v.V≤v.R+1):w.A+1=v.U+v.V∧w.D=v.Q∧w.E+v.Q+v.U=v.R+1∧w.F=v.U∧w.H+1=v.Q∧w.K=3∧w.B+w.C+w.I+w.M=0:=by exact JZ 0 2 9 [l,u,l,d,d,u,u,h,l,e] m
lemma qq{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C=0∧v.A=1∧1≤v.D∧v.R≤3∧v.Q+3≤v.R∧v.R≤v.Q+v.U+1∧v.Q+2*v.V+2≤v.R):w.A+v.V+2=v.R∧w.B=v.V∧w.C=v.V∧w.D+v.R=v.Q+v.U+1∧w.F+v.Q+2=v.R∧w.H=v.Q+2∧w.K=2∧w.E+w.I+w.M=0:=by exact JZ 0 3 8 [l,u,l,d,u,h,d,d,d,e] m
lemma qr{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧2≤v.R∧2≤v.Q∧v.Q≤2∧v.Q≤v.U∧v.Q≤v.V∧v.V≤v.Q):w.A+1=v.V∧w.C=v.Q∧w.E=v.Q∧w.H=2∧w.K=2∧w.B+w.F+w.M=0:=by exact JZ 0 2 8 [l,u,d,u,l,u,d,u,l,e] m
lemma qt{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C=0∧v.A=1∧1≤v.D∧v.R≤3∧v.Q+3≤v.R∧v.U≤1∧v.R≤v.Q+v.V+2∧v.Q+v.V+2≤v.R):w.B+1=v.Q+v.U+v.V∧w.E+v.Q+2=v.R∧w.H=v.Q+2∧w.K=2∧w.A+w.C+w.D+w.F+w.I+w.M=0:=by exact JZ 0 3 8 [l,u,l,d,l,u,h,l,e] m
abbrev R610(v w:CV):Prop:=w.A+1=v.U+v.V∧w.D=2∧w.F+2=v.Q∧w.H=2∧w.K=2∧w.M=1∧w.B+w.C+w.E=0
lemma qu{v w:CV}(m:N0 v w)(g:v.D+v.H=0∧v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧2≤v.Q∧2≤v.V∧v.V≤2):R610 v w:=by unfold R610;exact JZ 0 1 9 [d,u,d,u,d,l,u,h,l,e] m
lemma qv{v w:CV}(m:N0 v w)(g:v.D+v.H=0∧v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧v.Q≤1∧2≤v.V∧v.V≤2):w.A+1=v.U+v.V∧w.D=v.Q∧w.E+v.Q=2∧w.H=v.Q∧w.K=2∧w.M=1∧w.B+w.C+w.F=0:=by exact JZ 0 1 9 [d,u,d,d,l,u,u,h,l,e] m
abbrev R612(v w:CV):Prop:=w.A+1=v.U+v.V∧w.D=v.R+1∧w.F+v.R+1=v.Q∧w.H=v.R∧w.K=3∧w.B+w.C+w.E+w.I+w.M=0
lemma qw{v w:CV}(m:N0 v w)(g:v.B+v.D+v.H=0∧v.A=1∧v.M=1∧1≤v.C∧1≤v.R∧v.R≤1∧v.R+1≤v.Q∧v.R+1≤v.V∧v.V≤v.R+1):R612 v w:=by unfold R612;exact JZ 0 2 9 [l,u,l,u,d,l,u,h,l,e] m
lemma qx{v w:CV}(m:N0 v w)(g:v.B+v.D+v.H=0∧v.A=1∧v.M=1∧1≤v.C∧v.R≤1∧v.Q≤v.R∧v.R+1≤v.V∧v.V≤v.R+1):w.A+1=v.U+v.V∧w.D=v.Q∧w.E+v.Q=v.R+1∧w.H+1=v.Q∧w.K=3∧w.B+w.C+w.F+w.I+w.M=0:=by exact JZ 0 2 9 [l,u,l,d,l,u,u,h,l,e] m
lemma qy{v w:CV}(m:N0 v w)(g:v.B+v.C=0∧v.A=1∧v.M=1∧1≤v.D∧2≤v.R∧v.R≤2∧v.R≤v.Q+1∧v.R≤v.U∧2*v.V+1≤v.R):w.A+v.V+1=v.R∧w.B=v.V∧w.C=v.V∧w.D+v.R=v.U∧w.E+1=v.R∧w.K=3∧w.I+w.M=0:=by exact JZ 0 3 9 [l,u,l,u,d,u,d,d,d,e] m
lemma qz{v w:CV}(m:N0 v w)(g:v.B+v.C=0∧v.A=1∧v.M=1∧1≤v.D∧v.R≤2∧v.Q+2≤v.R∧v.R≤v.Q+v.U∧v.Q+2*v.V+1≤v.R):w.A+v.V+1=v.R∧w.B=v.V∧w.C=v.V∧w.D+v.R=v.Q+v.U∧w.F+v.Q+1=v.R∧w.K=3∧w.E+w.I+w.M=0:=by exact JZ 0 3 9 [l,u,l,d,u,h,d,d,d,e] m
lemma qA{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.H=0∧v.A=1∧v.M=1∧1≤v.E∧v.R≤1∧2≤v.Q∧2≤v.U+v.V∧v.U+v.V≤2):w.A+1=v.U+v.V∧w.D+v.U=1∧w.E=v.U+1∧w.F+2=v.Q∧w.H=v.R∧w.I+v.R=2∧w.K=v.R+1∧w.B+w.C+w.M=0:=by exact JZ 0 4 9 [l,d,u,u,d,d,u,h,l,e] m
lemma qB{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D=0∧v.A=1∧v.M=1∧1≤v.E∧v.R≤1∧2≤v.R+v.Q∧v.Q+v.U≤1∧v.Q+1≤v.V∧v.V≤v.Q+1):w.A+1=v.U+v.V∧w.D=v.Q∧w.F+v.Q=2∧w.H+2=v.R+v.Q∧w.I+v.R=2∧w.K=v.R+1∧w.B+w.C+w.E+w.M=0:=by exact JZ 0 4 9 [l,d,u,d,u,l,u,h,l,e] m
lemma qC{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.I+v.H=0∧v.A=1∧v.M=1∧1≤v.E∧v.R≤1∧1≤v.R+v.Q+v.U∧v.R+1≤v.V∧v.V≤v.R+1):w.A+1=v.Q+v.U+v.V∧w.E=v.R∧w.H+v.R+v.Q=2∧w.I=v.Q∧w.K=v.R+1∧w.B+w.C+w.D+w.F+w.M=0:=by exact JZ 0 4 9 [l,d,d,u,l,u,h,h,l,e] m
lemma qD{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C=0∧v.A=1∧1≤v.D∧1≤v.K∧v.R≤2∧1≤v.Q∧v.Q≤1∧v.Q+1≤v.U∧v.U≤v.Q+1∧v.U≤v.V):w.A+1=v.U∧w.C=v.U∧w.E=v.Q∧w.H=v.R∧w.I+v.R=3∧w.K+1=v.R∧w.D+w.F+w.M=0:=by exact JZ 0 3 8 [l,d,u,u,l,u,l,u,d,e] m
lemma qE{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C=0∧v.A=1∧1≤v.D∧1≤v.K∧v.R≤2∧1≤v.Q∧v.Q≤1∧v.U≤1∧v.Q≤v.V∧v.V≤v.Q):w.B+1=v.U+v.V∧w.D=v.Q∧w.H=v.R∧w.I+v.R=3∧w.K+1=v.R∧w.A+w.C+w.E+w.F+w.M=0:=by exact JZ 0 3 8 [l,d,u,u,l,l,u,l,e] m
lemma qF{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D+v.I=0∧v.A=1∧1≤v.E∧v.R≤2∧2≤v.R+v.Q∧v.R≤v.U+1∧v.U+1≤v.R∧v.V≤1):w.B+1=v.Q+v.U+v.V∧w.F=v.R∧w.I+v.R=3∧w.K+1=v.R∧w.A+w.C+w.D+w.E+w.H+w.M=0:=by exact JZ 0 4 8 [l,d,u,l,u,h,l,l,e] m
lemma qG{v w:CV}(m:N0 v w)(g:v.A+v.B+v.D+v.H=0∧v.M=1∧1≤v.C∧v.Q≤1∧1≤v.U+v.V):w.B=v.U+v.V∧w.H=v.Q∧w.I=v.R∧w.K=1∧w.A+w.C+w.D+w.E+w.F+w.M=0:=by exact JZ 0 2 9 [l,u,u,u,h,l,l,l,e] m
lemma qH{v w:CV}(m:N0 v w)(g:v.A+v.B+v.D+v.H=0∧v.M=1∧1≤v.C∧2≤v.Q∧1≤v.U+v.V):w.B=v.U+v.V∧w.F+1=v.Q∧w.H=1∧w.I=v.R∧w.K=1∧w.A+w.C+w.D+w.E+w.M=0:=by exact JZ 0 2 9 [l,u,u,d,u,h,l,l,e] m
lemma qI{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧2≤v.Q∧v.U≤1∧2≤v.U+v.V∧v.V≤1):w.B+1=v.U+v.V∧w.D+v.U=2∧w.E=v.U∧w.H=2∧w.K=2∧w.M=1∧w.A+w.C=0:=by exact JZ 0 1 9 [d,u,d,u,d,d,u,l,e] m
lemma qJ{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧v.R≤1∧2≤v.Q∧2≤v.U∧v.V≤1∧2≤2*v.V):w.B=1∧w.C=v.V∧w.E=2∧w.K=v.R∧w.M=1∧w.A=0:=by exact JZ 0 1 9 [d,d,u,u,d,u,d,d,e] m
lemma qK{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧v.R≤1∧2≤v.Q∧v.U≤1∧2≤v.U+v.V∧v.V≤1):w.B+1=v.U+v.V∧w.E=v.U∧w.I+v.R=2∧w.K=v.R∧w.M=1∧w.A+w.C=0:=by exact JZ 0 1 9 [d,d,u,u,d,d,u,l,e] m
lemma qL{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.C∧2≤v.R+v.Q∧2≤v.R+v.U∧v.R+v.V≤1∧2≤v.R+2*v.V):w.B=1∧w.C=v.V∧w.D+2=v.R+v.U∧w.E+v.R=2∧w.K=v.R+2∧w.A+w.H+w.M=0:=by exact JZ 0 2 9 [l,d,u,h,d,u,d,d,e] m
lemma qM{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.C∧2≤v.R+v.Q∧v.R+v.U≤1∧2≤v.R+v.U+v.V∧v.R+v.V≤1):w.B+1=v.R+v.U+v.V∧w.D+v.R+v.U=2∧w.E=v.U∧w.I+v.R=1∧w.K=v.R+2∧w.A+w.C+w.H+w.M=0:=by exact JZ 0 2 9 [l,d,u,h,d,d,u,l,e] m
lemma qN{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.C∧v.Q≤1∧v.Q+1≤v.R+v.U∧v.R+v.V≤v.Q∧v.Q+1≤v.R+2*v.V):w.B=v.Q∧w.C=v.V∧w.E=v.Q∧w.K=v.R+2∧w.A+w.F+w.I+w.M=0:=by exact JZ 0 2 9 [l,d,l,u,h,u,d,d,e] m
lemma qO{v w:CV}(m:N0 v w)(g:v.B+v.K=0∧v.A=1∧v.M=1∧1≤v.C∧v.Q≤1∧1≤v.R+v.U∧v.R+v.U≤v.Q∧v.Q+1≤v.R+v.U+v.V∧v.R+v.U+v.V≤v.Q+1):w.B+1=v.R+v.U+v.V∧w.D+v.R+v.U=v.Q+1∧w.E+1=v.R+v.U∧w.H+v.R=1∧w.K=v.R+2∧w.A+w.C+w.F+w.I+w.M=0:=by exact JZ 0 2 9 [l,d,l,u,h,d,u,l,e] m
lemma qP{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧2≤v.Q∧v.Q≤2∧v.U+1≤v.Q∧v.Q≤v.U+v.V∧v.V≤1):w.B+1=v.U+v.V∧w.D+v.U=v.Q∧w.E=v.U∧w.H=2∧w.K=2∧w.M=1∧w.A+w.C+w.F=0:=by exact JZ 0 1 9 [d,u,d,u,l,d,u,l,e] m
lemma qQ{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧v.R≤1∧2≤v.Q∧v.Q≤2∧v.U+1≤v.Q∧v.Q≤v.U+v.V∧v.V≤1):w.B+1=v.U+v.V∧w.E=v.U∧w.I+v.R=2∧w.K=v.R∧w.M=1∧w.A+w.C+w.F=0:=by exact JZ 0 1 9 [d,d,u,u,l,d,u,l,e] m
lemma qR{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.C∧2≤v.R+v.Q∧v.R+v.Q≤2∧v.U+1≤v.Q∧v.Q≤v.U+v.V∧v.R+v.V≤1):w.B+1=v.R+v.U+v.V∧w.D+v.U=v.Q∧w.E=v.U∧w.I+v.R=1∧w.K=v.R+2∧w.A+w.C+w.F+w.H+w.M=0:=by exact JZ 0 2 9 [l,d,u,h,l,d,u,l,e] m
lemma qS{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.I+v.K=0∧v.A=1∧v.M=1∧1≤v.E∧1≤v.R+v.U∧v.R+v.U≤1∧v.V≤1):w.B+1=v.R+v.Q+v.U+v.V∧w.H+v.R=2∧w.K=v.R+1∧w.A+w.C+w.D+w.E+w.F+w.I+w.M=0:=by exact JZ 0 4 9 [l,d,l,u,h,h,l,l,e] m
lemma qT{v w:CV}(m:N0 v w)(g:v.D+v.H=0∧v.A=1∧v.M=1∧1≤v.B∧v.R≤1∧2≤v.R+v.Q∧v.R+v.Q≤2∧v.R+v.Q≤v.V∧v.V≤v.R+v.Q):w.A+1=v.U+v.V∧w.D=v.Q∧w.E=v.R∧w.I+v.R=2∧w.K=v.R∧w.M=1∧w.B+w.C+w.F+w.H=0:=by exact JZ 0 1 9 [d,d,u,l,l,u,u,h,l,e] m
lemma qU{v w:CV}(m:N0 v w)(g:v.B+v.K+v.D+v.H=0∧v.A=1∧v.M=1∧1≤v.C∧v.Q≤1∧v.Q+1≤v.R+v.V∧v.R+v.V≤v.Q+1):w.A+1=v.R+v.U+v.V∧w.D=v.Q∧w.F+v.R=1∧w.K=v.R+2∧w.B+w.C+w.E+w.H+w.I+w.M=0:=by exact JZ 0 2 9 [l,d,l,l,u,h,u,h,l,e] m
lemma qV{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.I=0∧v.A=1∧1≤v.D∧1≤v.K∧v.R≤2∧v.U≤1∧1≤v.Q+v.V∧v.Q+v.V≤1):w.B+1=v.Q+v.U+v.V∧w.E+v.Q=1∧w.H+1=v.R+v.Q∧w.I+v.R=3∧w.K+1=v.R∧w.A+w.C+w.D+w.F+w.M=0:=by exact JZ 0 3 8 [l,d,u,d,l,u,h,l,e] m
lemma qW{v w:CV}(m:N0 v w)(g:v.A+v.C+v.I+v.D+v.H=0∧v.M=1∧1≤v.B∧1≤v.Q+v.U+v.V):w.B=v.Q+v.U+v.V∧w.I=v.R∧w.M=1∧w.A+w.C+w.D+w.E+w.F+w.H+w.K=0:=by exact JZ 0 1 9 [u,l,u,h,h,l,l,l,e] m
lemma qX{v w:CV}(m:N0 v w)(g:v.A+v.B+v.C+v.D+v.E+v.K+v.H=0∧v.M=1∧1≤v.F∧v.V≤1):w.A=v.R+v.U+v.V:=by exact JZ 0 5 9 [l,u,h,l,u,h,h,l,l,e] m
lemma qY{v w:CV}(m:N0 v w)(g:v.A+v.B+v.K+v.D+v.H=0∧v.M=1∧1≤v.C∧v.Q≤v.R+1∧1≤v.R+v.U+v.V):w.B=v.R+v.U+v.V∧w.H=v.Q∧w.K=1∧w.A+w.C+w.D+w.E+w.F+w.I+w.M=0:=by exact JZ 0 2 9 [l,u,h,u,h,l,l,l,e] m
lemma qZ{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧v.R≤2∧v.R≤v.Q∧v.U≤v.R∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.E=v.R∧w.K=2∧w.A+w.D+w.I+w.M=0:=by exact JZ 0 2 8 [l,u,l,u,d,u,l,d,e] m
lemma r0{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧v.R≤1∧2≤v.R+v.Q∧v.Q≤1∧2≤v.U∧2≤v.V∧v.V≤2):w.A+1=v.V∧w.C=2∧w.D+2=v.U∧w.E=v.Q∧w.F+v.Q=2∧w.H+2=v.R+v.Q∧w.K=v.R∧w.M=1∧w.B=0:=by exact JZ 0 1 9 [d,d,u,d,u,u,d,u,l,e] m
lemma r1{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧v.Q≤1∧2≤v.U∧v.U≤2∧v.U≤v.V∧v.V≤v.U):w.A+1=v.V∧w.C=v.U∧w.E=v.Q∧w.F+v.Q=2∧w.H+2=v.R+v.Q∧w.K+2=v.R∧w.M=1∧w.B+w.D=0:=by exact JZ 0 1 8 [d,d,u,d,u,u,l,u,l,e] m
lemma r2{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.K=0∧v.A=1∧1≤v.D∧v.Q≤2∧v.U+1≤v.Q∧v.Q≤v.V):w.A+1=v.R+v.Q∧w.C=v.U∧w.D+v.U=v.Q∧w.E=v.U∧w.I=2∧w.F+w.H+w.K+w.M=0:=by exact JZ 0 3 7 [l,l,u,h,l,d,u,u,d,e] m
lemma r3{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D+v.K+v.H=0∧v.A=1∧1≤v.E∧1≤v.I∧v.Q≤2∧2≤v.U+v.V):w.A=v.R+1∧w.D+v.U=1∧w.E+1=v.Q+v.U∧w.H+v.Q=3∧w.I+1=v.Q∧w.C+w.F+w.K+w.M=0:=by exact JZ 0 4 7 [l,l,d,u,h,d,u,h,d,e] m
lemma r4{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.I∧2≤v.R∧3≤v.Q∧v.Q≤3∧v.U+2≤v.Q∧v.Q≤v.U+v.V+1∧v.V≤1):w.B+1=v.U+v.V∧w.D+v.U+1=v.Q∧w.E=v.U+1∧w.H=2∧w.M=1∧w.A+w.C+w.F=0:=by exact JZ 0 1 7 [d,u,d,u,l,d,u,l,e] m
lemma r5{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.B∧1≤v.I∧v.R≤1∧3≤v.Q∧v.Q≤3∧v.U+2≤v.Q∧v.Q≤v.U+v.V+1∧v.V≤1):w.B+1=v.U+v.V∧w.E=v.U+1∧w.I+v.R=2∧w.M=1∧w.A+w.C+w.F=0:=by exact JZ 0 1 7 [d,d,u,u,l,d,u,l,e] m
lemma r6{v w:CV}(m:N0 v w)(g:v.M+v.B+v.K=0∧v.A=1∧1≤v.C∧1≤v.I∧3≤v.R+v.Q∧v.R+v.Q≤3∧v.U+2≤v.Q∧v.Q≤v.U+v.V+1∧v.R+v.V≤1):w.B+1=v.R+v.U+v.V∧w.D+v.U+1=v.Q∧w.E=v.U+1∧w.I+v.R=1∧w.K=v.R+1∧w.A+w.C+w.F+w.H+w.M=0:=by exact JZ 0 2 7 [l,d,u,h,l,d,u,l,e] m
lemma r7{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.I∧2≤v.R∧v.Q≤1∧v.U≤v.Q+1∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.C=v.V∧w.E=v.Q∧w.M=1∧w.A+w.D+w.H=0:=by exact JZ 0 1 7 [d,u,d,l,u,u,l,d,e] m
lemma r8{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.B∧1≤v.I∧v.R≤1∧v.Q≤1∧v.U≤v.Q+1∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.C=v.V∧w.E=v.Q∧w.M=1∧w.A+w.D+w.I=0:=by exact JZ 0 1 7 [d,d,l,u,u,u,l,d,e] m
lemma r9{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.K=0∧v.A=1∧1≤v.D∧1≤v.I∧v.Q≤1∧v.U≤2∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.R+v.U∧w.E=v.Q∧w.I=v.Q∧w.A+w.D+w.F+w.K+w.M=0:=by exact JZ 0 3 7 [l,l,d,u,h,u,l,d,e] m
lemma ra{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.I∧2≤v.R∧v.Q≤3∧v.Q≤v.U+1∧v.V+2≤v.Q∧v.Q≤2*v.V+1):w.B+2=v.Q∧w.C=v.V∧w.E=v.Q∧w.M=1∧w.A+w.F=0:=by exact JZ 0 1 7 [d,u,d,u,l,u,d,d,e] m
lemma rb{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.B∧1≤v.I∧v.R≤1∧v.Q≤3∧v.Q≤v.U+1∧v.V+2≤v.Q∧v.Q≤2*v.V+1):w.B+2=v.Q∧w.C=v.V∧w.E=v.Q∧w.M=1∧w.A+w.F=0:=by exact JZ 0 1 7 [d,d,u,u,l,u,d,d,e] m
lemma rc{v w:CV}(m:N0 v w)(g:v.M+v.B+v.K=0∧v.A=1∧1≤v.C∧1≤v.I∧v.R+v.Q≤3∧v.Q≤v.U+1∧v.V+2≤v.Q∧v.Q≤2*v.V+1):w.B+2=v.R+v.Q∧w.C=v.V∧w.E=v.Q∧w.K=v.R+1∧w.A+w.F+w.H+w.M=0:=by exact JZ 0 2 7 [l,d,u,h,l,u,d,d,e] m
lemma rd{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D+v.K=0∧v.A=1∧1≤v.E∧1≤v.I∧v.Q≤1∧v.Q≤v.U∧v.U≤v.Q∧v.V≤1):w.B+1=v.R+v.U+v.V∧w.E=v.Q∧w.H=2∧w.A+w.C+w.D+w.F+w.I+w.K+w.M=0:=by exact JZ 0 4 7 [l,l,l,u,h,u,l,l,e] m
abbrev R656(v w:CV):Prop:=w.A=v.V+1∧w.E=3∧w.F+3=v.Q∧w.H=2∧w.K=1∧w.M=1∧w.B+w.C=0
lemma re{v w:CV}(m:N0 v w)(g:v.M+v.K+v.E+v.F=0∧v.A=1∧1≤v.I∧2≤v.R∧3≤v.Q∧2≤v.U):R656 v w:=by unfold R656;exact JZ 0 1 7 [d,u,d,u,d,u,d,l,l,e] m
lemma rf{v w:CV}(m:N0 v w)(g:v.M+v.K+v.E+v.F=0∧v.A=1∧1≤v.I∧2≤v.R∧3≤v.Q∧v.U≤1∧2≤2*v.U):w.B=v.V+1∧w.E=v.U+1∧w.H=2∧w.M=1∧w.A+w.C+w.D=0:=by exact JZ 0 1 7 [d,u,d,u,d,d,l,l,e] m
lemma rg{v w:CV}(m:N0 v w)(g:v.M+v.K+v.E+v.F=0∧v.A=1∧1≤v.B∧1≤v.I∧v.R≤1∧3≤v.Q∧2≤v.U):w.A=v.V+1∧w.E=3∧w.F+3=v.Q∧w.H=v.R∧w.I+v.R=2∧w.K+1=v.R∧w.M=1∧w.B+w.C=0:=by exact JZ 0 1 7 [d,d,u,u,d,u,d,l,l,e] m
lemma rh{v w:CV}(m:N0 v w)(g:v.M+v.K+v.E+v.F=0∧v.A=1∧1≤v.B∧1≤v.I∧v.R≤1∧3≤v.Q∧v.U≤1∧2≤2*v.U):w.B=v.V+1∧w.E=v.U+1∧w.I+v.R=2∧w.M=1∧w.A+w.C+w.D=0:=by exact JZ 0 1 7 [d,d,u,u,d,d,l,l,e] m
lemma ri{v w:CV}(m:N0 v w)(g:v.M+v.B+v.K+v.E+v.F=0∧v.A=1∧1≤v.C∧1≤v.I∧3≤v.R+v.Q∧2≤v.R+v.U):w.A=v.V+1∧w.E+v.R=3∧w.F+3=v.R+v.Q∧w.I+v.R=1∧w.K=v.R+1∧w.B+w.C+w.H+w.M=0:=by exact JZ 0 2 7 [l,d,u,h,d,u,d,l,l,e] m
lemma rj{v w:CV}(m:N0 v w)(g:v.M+v.B+v.K+v.E+v.F=0∧v.A=1∧1≤v.C∧1≤v.I∧3≤v.R+v.Q∧v.R+v.U≤1∧2≤v.R+2*v.U):w.B=v.V+1∧w.E=v.U+1∧w.I+v.R=1∧w.K=v.R+1∧w.A+w.C+w.D+w.H+w.M=0:=by exact JZ 0 2 7 [l,d,u,h,d,d,l,l,e] m
lemma rk{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧v.R≤3∧v.R≤v.Q+1∧v.Q+1≤v.R∧v.U+1≤v.Q∧v.Q≤v.U+v.V∧v.V≤1):w.B+1=v.U+v.V∧w.E=v.U∧w.M=1∧w.A+w.C+w.F+w.I=0:=by exact JZ 0 1 8 [d,u,l,u,l,d,u,l,e] m
lemma rl{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C=0∧v.A=1∧1≤v.D∧v.R≤1∧v.Q≤v.R∧v.U≤v.Q∧v.Q+1≤v.V):w.A=v.Q∧w.B+v.Q+1=v.V∧w.C=v.U∧w.D+v.U=v.Q+1∧w.E+1=v.U∧w.H=v.R∧w.I=2∧w.F+w.K+w.M=0:=by exact JZ 0 3 8 [l,l,u,u,l,d,u,u,d,e] m
lemma rm{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.I∧v.R≤2∧v.R+1≤v.Q∧v.R≤v.U∧v.V+1≤v.R∧v.R≤2*v.V):w.B+1=v.R∧w.E=v.R+1∧w.M=1∧w.A+w.I=0:=by exact JZ 0 1 7 [d,u,l,u,d,u,d,d,e] m
lemma rn{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.I∧2≤v.R∧v.R≤2∧v.R+1≤v.Q∧v.U+1≤v.R∧v.R≤v.U+v.V∧v.V≤1):w.B+1=v.U+v.V∧w.E=v.U+1∧w.M=1∧w.A+w.C+w.I=0:=by exact JZ 0 1 7 [d,u,l,u,d,d,u,l,e] m
lemma ro{v w:CV}(m:N0 v w)(g:v.M+v.K+v.E+v.F=0∧v.A=1∧1≤v.I∧2≤v.R∧v.R≤2∧v.R+1≤v.Q∧v.Q≤v.R+1∧v.Q≤v.U+1∧v.U+1≤v.Q):w.A+1=v.U+v.V:=by exact JZ 0 1 7 [d,u,l,u,l,u,l,l,l,e] m
lemma rp{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.I∧2≤v.R∧v.R≤2∧v.Q≤v.R∧v.U+1≤v.R∧v.R≤v.U+v.V∧v.V≤1):w.B+1=v.U+v.V∧w.E+v.R=v.Q+v.U∧w.M=1∧w.A+w.C+w.I=0:=by exact JZ 0 1 7 [d,u,l,d,u,d,u,l,e] m
lemma rq{v w:CV}(m:N0 v w)(g:v.M+v.B+v.K+v.E+v.F=0∧v.A=1∧1≤v.C∧1≤v.I∧v.Q≤2∧v.Q≤v.R+v.U):w.A+1=v.Q+v.V∧w.E=v.Q∧w.H+v.R=1∧w.K=v.R+1∧w.B+w.C+w.F+w.I+w.M=0:=by exact JZ 0 2 7 [l,d,l,u,h,u,d,l,l,e] m
lemma rr{v w:CV}(m:N0 v w)(g:v.M+v.B+v.K+v.E+v.F=0∧v.A=1∧1≤v.C∧1≤v.I∧v.Q≤2∧v.R+v.U+1≤v.Q∧v.Q≤v.R+2*v.U):w.B+1=v.Q+v.V∧w.E=v.R+v.U∧w.H+v.R=1∧w.K=v.R+1∧w.A+w.C+w.D+w.F+w.I+w.M=0:=by exact JZ 0 2 7 [l,d,l,u,h,d,l,l,e] m
lemma rs{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.I=0∧v.A=1∧1≤v.D∧1≤v.K∧v.R≤1∧v.R+1≤v.U∧v.R+1≤v.V∧v.V≤v.R+1):w.A+1=v.Q+v.V∧w.C=v.R+1∧w.F=v.R∧w.I=2∧w.B+w.E+w.H+w.K+w.M=0:=by exact JZ 0 3 8 [l,l,u,l,u,h,d,u,l,e] m
lemma rt{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D+v.I=0∧v.A=1∧1≤v.E∧1≤v.K∧v.R≤1∧v.R≤v.Q+v.U∧v.Q+v.U≤v.R∧v.U+1≤v.V∧v.V≤v.U+1):w.A+1=v.Q+v.V∧w.C=v.U∧w.F=v.R∧w.H+v.Q=1∧w.I=v.Q+1∧w.B+w.D+w.E+w.K+w.M=0:=by exact JZ 0 4 8 [l,l,d,u,u,h,l,u,l,e] m
lemma ru{v w:CV}(m:N0 v w)(g:v.M+v.B+v.K=0∧v.A=1∧1≤v.C∧1≤v.I∧v.Q≤2∧v.R+v.U+1≤v.Q∧v.Q≤v.R+v.U+v.V∧v.R+v.V≤1):w.B+1=v.R+v.U+v.V∧w.D+v.R+v.U=v.Q∧w.E=v.R+v.U∧w.K=v.R+1∧w.A+w.C+w.F+w.I+w.M=0:=by exact JZ 0 2 7 [l,d,l,u,h,d,u,l,e] m
lemma rv{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D+v.E+v.K+v.H=0∧v.A=1∧1≤v.F∧1≤v.I∧v.Q≤1∧v.R+v.U+v.V≤1):w.D+1=v.R+v.Q+v.U+v.V∧w.F+v.U=1∧w.H=v.U+1∧w.A+w.B+w.C+w.E+w.I+w.K+w.M=0:=by exact JZ 0 5 7 [l,l,l,d,u,h,e] m
lemma rx{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.K=0∧1≤v.C∧1≤v.I∧v.Q≤2∧1≤v.R+v.V):w.B=v.R+v.V∧w.D=v.U∧w.E+v.R+1=v.Q∧w.H=v.R+1∧w.A+w.C+w.F+w.I+w.K+w.M=0:=by exact JZ 0 2 7 [h,h,l,d,l,u,u,l,e] m
lemma ry{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.H+v.I+v.K+v.D=0∧1≤v.C∧1≤v.F∧v.Q≤v.R+1):w.A=v.R+v.U+1∧w.B+1=v.V∧w.H=v.Q∧w.C+w.D+w.E+w.F+w.I+w.K+w.M=0:=by exact JZ 0 2 5 [h,h,l,u,h,l,l,l,d,e] m
lemma rz{v w:CV}(m:N0 v w)(g:v.M+v.I+v.K+v.C+v.E+v.F=0∧v.A=1∧1≤v.B∧1≤v.H∧v.R≤1∧v.U≤1):w.C+1=v.R+v.Q+v.U+v.V∧w.F=1∧w.M=1∧w.A+w.B+w.D+w.E+w.H+w.I+w.K=0:=by exact JZ 0 1 6 [d,l,l,l,u,l,l,e] m
lemma rA{v w:CV}(m:N0 v w)(g:v.A+v.M+v.H+v.I+v.K+v.D=0∧1≤v.B∧1≤v.F∧v.R≤1):w.A=v.U+1∧w.B+1=v.V∧w.F=v.Q∧w.K=v.R∧w.C+w.D+w.E+w.H+w.I+w.M=0:=by exact JZ 0 1 5 [h,u,l,l,u,h,l,l,d,e] m
lemma rB{v w:CV}(m:N0 v w)(g:v.A+v.M+v.H+v.I+v.K+v.D=0∧1≤v.F∧2≤v.R):w.A=v.U+1∧w.B+1=v.V∧w.F=v.Q∧w.I+1=v.R∧w.K=1∧w.C+w.D+w.E+w.H+w.M=0:=by exact JZ 0 1 5 [h,d,u,l,u,h,l,l,d,e] m
lemma rC{v w:CV}(m:N0 v w)(g:v.M+v.C+v.I+v.D+v.H=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧v.V+1≤v.R∧v.R≤2*v.V):w.D+1=v.R+v.Q+v.U∧w.E=v.V∧w.M=1∧w.A+w.B+w.C+w.F+w.H+w.K=0:=by exact JZ 0 1 8 [d,l,u,l,l,d,e] m
lemma rD{v w:CV}(m:N0 v w)(g:v.M+v.D+v.H=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧v.R≤v.Q∧v.V+1≤v.R∧v.R≤2*v.V):w.C+1=v.R+v.U∧w.D=v.V∧w.H=v.R∧w.I=1∧w.M=1∧w.A+w.B+w.E+w.K=0:=by exact JZ 0 1 8 [d,l,u,u,d,l,d,e] m
lemma rE{v w:CV}(m:N0 v w)(g:v.M+v.D+v.H=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧v.Q+1≤v.R∧v.R≤v.Q+v.V∧v.U+v.V≤1):w.C+1=v.Q+v.U+v.V∧w.E+v.Q=v.R∧w.I=1∧w.M=1∧w.A+w.B+w.D+w.F+w.K=0:=by exact JZ 0 1 8 [d,l,u,d,l,u,l,e] m
lemma rF{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.K+v.D+v.H=0∧1≤v.C∧1≤v.I∧1≤v.R+v.U+v.V):w.B=v.R+v.U+v.V∧w.E+v.R=1∧w.H=v.R+1∧w.A+w.C+w.D+w.I+w.K+w.M=0:=by exact JZ 0 2 7 [h,h,l,d,d,u,h,l,e] m
lemma rG{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.D+v.H+v.I+v.K=0∧1≤v.E∧1≤v.F∧v.V≤2):w.A+1=v.R+v.Q+v.V∧w.C=v.U+1∧w.B+w.D+w.E+w.F+w.H+w.I+w.K+w.M=0:=by exact JZ 0 4 5 [h,h,h,h,l,l,l,d,l,e] m
lemma rH{v w:CV}(m:N0 v w)(g:v.M+v.B+v.D+v.E+v.F+v.H+v.I+v.K=0∧v.A=1∧1≤v.C∧v.Q≤1):w.B=v.Q+v.U+v.V∧w.K=v.R+1∧w.A+w.C+w.D+w.E+w.F+w.H+w.I+w.M=0:=by exact JZ 0 2 2 [l,d,l,l,l,l,l,l,e] m
lemma rI{v w:CV}(m:N0 v w)(g:v.A+v.M=0∧1≤v.B∧1≤v.K∧v.R≤2∧v.Q+v.U+v.V≤0):w.H+1=v.R+v.Q+v.U+v.V∧w.K=1∧w.A+w.B+w.C+w.D+w.E+w.F+w.I+w.M=0:=by exact JZ 0 1 8 [h,d,l,e] m
lemma rJ{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.D+v.E+v.F+v.I=0∧1≤v.H∧1≤v.K∧v.R≤1∧v.U≤1):w.C=v.Q+v.U+v.V∧w.H=v.R∧w.A+w.B+w.D+w.E+w.F+w.I+w.K+w.M=0:=by exact JZ 0 6 8 [h,l,l,u,h,h,l,e] m
abbrev R687(v w:CV):Prop:=3≤v.V∧w.A=v.Q+2∧w.B+3=v.V∧w.C=2∧w.D+2=v.U∧w.F=2∧w.I+2=v.R∧w.K=1∧w.M=1∧w.E+w.H=0
lemma rK{v w:CV}(m:N0 v w)(g:v.M+v.H+v.I+v.K+v.C=0∧v.A=1∧1≤v.F∧2≤v.R∧2≤v.U∧3≤v.V):R687 v w:=by exact ⟨g.2.2.2.2.2,JZ 0 1 5 [d,u,d,l,u,h,d,u,d,e] m⟩
abbrev R688(v w:CV):Prop:=1≤v.F∧2≤v.R∧2≤v.U∧v.V≤2∧w.A+1=v.Q+v.V∧w.B+v.V=3∧w.C+1=v.V∧w.D+2=v.U∧w.F=2∧w.I+2=v.R∧w.K=1∧w.M=1∧w.E+w.H=0
lemma rL{v w:CV}(m:N0 v w)(g:v.M+v.H+v.I+v.K+v.C=0∧v.A=1∧1≤v.F∧2≤v.R∧2≤v.U∧v.V≤2∧2≤v.Q+v.V):R688 v w:=by exact ⟨g.2.2.1,g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.1,JZ 0 1 5 [d,u,d,l,u,h,d,d,u,e] m⟩
abbrev R689(v w:CV):Prop:=2≤v.R∧v.U≤1∧3≤v.V∧w.A=v.Q+2∧w.C=v.U∧w.E+v.U=2∧w.F=v.U∧w.I+2=v.R∧w.K=1∧w.M=1∧w.D+w.H=0
lemma rM{v w:CV}(m:N0 v w)(g:v.M+v.H+v.I+v.K+v.C=0∧v.A=1∧1≤v.F∧2≤v.R∧v.U≤1∧3≤v.V):R689 v w:=by exact ⟨g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2,JZ 0 1 5 [d,u,d,l,d,u,h,u,d,e] m⟩
abbrev R690(v w:CV):Prop:=1≤v.F∧2≤v.R∧v.U≤1∧v.V≤2∧w.A+1=v.Q+v.V∧w.B+v.V=3∧w.C+3=v.U+v.V∧w.E+v.U=2∧w.F=v.U∧w.I+2=v.R∧w.K=1∧w.M=1∧w.D+w.H=0
lemma rN{v w:CV}(m:N0 v w)(g:v.M+v.H+v.I+v.K+v.C=0∧v.A=1∧1≤v.F∧2≤v.R∧v.U≤1∧3≤v.U+v.V∧v.V≤2):R690 v w:=by exact ⟨g.2.2.1,g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.2,JZ 0 1 5 [d,u,d,l,d,u,h,d,u,e] m⟩
lemma rO{v w:CV}(m:N0 v w)(g:v.M+v.H+v.I+v.K+v.C+v.D=0∧v.A=1∧1≤v.F∧2≤v.R∧v.U+v.V≤2∧2≤v.Q+v.U+v.V):w.A+1=v.Q+v.U+v.V∧w.D+v.U+v.V=3∧w.E+1=v.V∧w.F=v.U∧w.I+2=v.R∧w.K=1∧w.M=1∧w.B+w.C+w.H=0:=by exact JZ 0 1 5 [d,u,d,l,d,d,u,h,h,e] m
abbrev R692(v w:CV):Prop:=1≤v.B∧v.R≤1∧w.A=v.Q+2∧w.C=2∧w.D+2=v.U∧w.F=v.R∧w.H+v.R=2∧w.K+1=v.R∧w.M=1∧w.E+w.I=0
lemma rP{v w:CV}(m:N0 v w)(g:v.M+v.H+v.I+v.K+v.C=0∧v.A=1∧1≤v.B∧1≤v.F∧v.R≤1∧2≤v.U∧3≤v.V):R692 v w:=by exact ⟨g.2.2.1,g.2.2.2.2.1,JZ 0 1 5 [d,d,l,u,u,h,d,u,d,e] m⟩
lemma rQ{v w:CV}(m:N0 v w)(g:v.M+v.H+v.I+v.K+v.C=0∧v.A=1∧1≤v.B∧1≤v.F∧v.R≤1∧2≤v.U∧v.V≤2∧2≤v.Q+v.V):w.A+1=v.Q+v.V∧w.B+v.V=3∧w.C+1=v.V∧w.F=v.R∧w.H+v.R=2∧w.K+1=v.R∧w.M=1∧w.E+w.I=0:=by exact JZ 0 1 5 [d,d,l,u,u,h,d,d,u,e] m
abbrev R694(v w:CV):Prop:=v.R≤1∧2≤v.R+v.U∧v.U≤1∧w.A=v.Q+2∧w.C=v.U∧w.E+v.U=2∧w.F+2=v.R+v.U∧w.H+v.R=2∧w.K+1=v.R∧w.M=1∧w.D+w.I=0
lemma rR{v w:CV}(m:N0 v w)(g:v.M+v.H+v.I+v.K+v.C=0∧v.A=1∧1≤v.F∧v.R≤1∧2≤v.R+v.U∧v.U≤1∧3≤v.V):R694 v w:=by exact ⟨g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.1,JZ 0 1 5 [d,d,l,u,d,u,h,u,d,e] m⟩
lemma rS{v w:CV}(m:N0 v w)(g:v.M+v.H+v.I+v.K+v.C=0∧v.A=1∧1≤v.B∧1≤v.F∧v.R≤1∧v.U≤1∧3≤v.U+v.V∧v.V≤2):w.A+1=v.Q+v.V∧w.B+v.V=3∧w.C+3=v.U+v.V∧w.E+v.U=2∧w.F+2=v.R+v.U∧w.H+v.R=2∧w.K+1=v.R∧w.M=1∧w.D+w.I=0:=by exact JZ 0 1 5 [d,d,l,u,d,u,h,d,u,e] m
abbrev R696(v w:CV):Prop:=1≤v.B∧v.R+v.U≤1∧w.A=v.Q+2∧w.E=v.R∧w.F+v.R+v.U=2∧w.H=v.U∧w.K+1=v.R∧w.M=1∧w.C+w.D+w.I=0
lemma rT{v w:CV}(m:N0 v w)(g:v.M+v.H+v.I+v.K+v.C=0∧v.A=1∧1≤v.B∧1≤v.F∧v.R+v.U≤1∧3≤v.U+v.V):R696 v w:=by exact ⟨g.2.2.1,g.2.2.2.2.1,JZ 0 1 5 [d,d,l,d,u,u,h,h,d,e] m⟩
lemma rU{v w:CV}(m:N0 v w)(g:v.M+v.H+v.I+v.K+v.C=0∧v.A=1∧1≤v.F∧v.R+v.U≤1∧3≤v.R+v.U+v.V∧v.U+v.V≤2):w.A+1=v.Q+v.U+v.V∧w.D+v.U+v.V=3∧w.E+3=v.R+v.U+v.V∧w.F+v.R+v.U=2∧w.H=v.U∧w.K+1=v.R∧w.M=1∧w.B+w.C+w.I=0:=by exact JZ 0 1 5 [d,d,l,d,u,d,u,h,h,e] m
abbrev R698(v w:CV):Prop:=v.M+v.F+v.H+v.I+v.K+v.C=0∧2≤v.R∧w.A=v.Q+1∧w.C=v.V∧w.D+2=v.U∧w.F=2∧w.I+2=v.R∧w.K=1∧w.M=1∧w.B+w.E+w.H=0
lemma rV{v w:CV}(m:N0 v w)(g:v.M+v.F+v.H+v.I+v.K+v.C=0∧v.A=1∧1≤v.E∧2≤v.R∧2≤v.U∧v.V≤1):R698 v w:=by exact ⟨g.1,g.2.2.2.1,JZ 0 1 4 [d,u,d,l,u,h,d,d,l,e] m⟩
abbrev R699(v w:CV):Prop:=v.M+v.F+v.H+v.I+v.K+v.C=0∧2≤v.R∧v.U≤1∧2≤v.U+v.V∧w.A+1=v.Q+v.U+v.V∧w.E+v.U=2∧w.F=v.U∧w.I+2=v.R∧w.K=1∧w.M=1∧w.B+w.C+w.D+w.H=0
lemma rW{v w:CV}(m:N0 v w)(g:v.M+v.F+v.H+v.I+v.K+v.C=0∧v.A=1∧2≤v.R∧v.U≤1∧2≤v.U+v.V∧v.V≤1):R699 v w:=by exact ⟨g.1,g.2.2.1,g.2.2.2.1,g.2.2.2.2.1,JZ 0 1 4 [d,u,d,l,d,u,h,l,l,e] m⟩
lemma rX{v w:CV}(m:N0 v w)(g:v.M+v.F+v.H+v.I+v.K+v.C=0∧v.A=1∧1≤v.E∧2≤v.R∧v.U+v.V≤1):w.C=v.Q+1∧w.E=v.V∧w.F=v.U∧w.K=1∧w.M=1∧w.A+w.B+w.D+w.H=0:=by exact JZ 0 1 4 [d,u,d,l,d,d,l,e] m
lemma rY{v w:CV}(m:N0 v w)(g:v.M+v.F+v.H+v.I+v.K+v.C=0∧v.A=1∧1≤v.B∧1≤v.E∧v.R≤1∧2≤v.U∧v.V≤1):w.A=v.Q+1∧w.C=v.V∧w.F=v.R∧w.H+v.R=2∧w.K+1=v.R∧w.M=1∧w.B+w.E+w.I=0:=by exact JZ 0 1 4 [d,d,l,u,u,h,d,d,l,e] m
lemma rZ{v w:CV}(m:N0 v w)(g:v.M+v.F+v.H+v.I+v.K+v.C=0∧v.A=1∧1≤v.E∧v.R≤1∧2≤v.R+v.U∧v.U+v.V≤2):w.A+1=v.Q+v.U+v.V∧w.E+v.U=2∧w.F+2=v.R+v.U∧w.H+v.R=2∧w.K+1=v.R∧w.M=1∧w.B+w.C+w.D+w.I=0:=by exact JZ 0 1 4 [d,d,l,u,d,u,h,l,l,e] m
lemma t0{v w:CV}(m:N0 v w)(g:v.M+v.F+v.H+v.I+v.K+v.C=0∧v.A=1∧1≤v.B∧1≤v.E∧v.R+v.U+v.V≤2):w.C+1=v.R+v.Q+v.U+v.V∧w.F+v.R+v.U=2∧w.H=v.U∧w.K+1=v.R∧w.M=1∧w.A+w.B+w.D+w.E+w.I=0:=by exact JZ 0 1 4 [d,d,l,d,u,l,l,e] m
abbrev R704(v w:CV):Prop:=v.M+v.B+v.C+v.H+v.I+v.K=0∧w.A=v.R+2∧w.C+v.Q=2∧w.H+v.Q=1∧w.I=v.Q+1∧w.E+w.F+w.K+w.M=0
lemma t1{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.H+v.I+v.K=0∧v.A=1∧1≤v.F∧2≤v.Q+v.U∧3≤v.Q+v.V):R704 v w:=by exact ⟨g.1,JZ 0 3 5 [l,l,d,u,h,h,d,u,d,e] m⟩
abbrev R705(v w:CV):Prop:=v.M+v.B+v.C+v.H+v.I+v.K=0∧1≤v.F∧v.Q+v.V≤2∧w.A+1=v.R+v.Q+v.V∧w.B+v.Q+v.V=3∧w.C+1=v.V∧w.H+v.Q=1∧w.I=v.Q+1∧w.E+w.F+w.K+w.M=0
lemma t2{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.H+v.I+v.K=0∧v.A=1∧1≤v.F∧2≤v.Q+v.U∧v.Q+v.V≤2∧2≤v.R+v.Q+v.V):R705 v w:=by exact ⟨g.1,g.2.2.1,g.2.2.2.2.1,JZ 0 3 5 [l,l,d,u,h,h,d,d,u,e] m⟩
abbrev R706(v w:CV):Prop:=v.M+v.B+v.C+v.H+v.I+v.K=0∧1≤v.D∧v.Q+v.U≤1∧w.A=v.R+2∧w.C=v.U∧w.F+v.Q+v.U=2∧w.H+1=v.U∧w.I=v.Q+1∧w.D+w.E+w.K+w.M=0
lemma t3{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.H+v.I+v.K=0∧v.A=1∧1≤v.D∧1≤v.F∧v.Q+v.U≤1∧3≤v.Q+v.V):R706 v w:=by exact ⟨g.1,g.2.2.1,g.2.2.2.2.1,JZ 0 3 5 [l,l,d,d,u,h,h,u,d,e] m⟩
lemma t4{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.H+v.I+v.K=0∧v.A=1∧1≤v.F∧v.Q+v.U≤1∧3≤v.Q+v.U+v.V∧v.Q+v.V≤2):w.A+1=v.R+v.Q+v.V∧w.B+v.Q+v.V=3∧w.C+3=v.Q+v.U+v.V∧w.F+v.Q+v.U=2∧w.H+1=v.U∧w.I=v.Q+1∧w.D+w.E+w.K+w.M=0:=by exact JZ 0 3 5 [l,l,d,d,u,h,h,d,u,e] m
abbrev R708(v w:CV):Prop:=v.M+v.B+v.C+v.F+v.H+v.I+v.K=0∧w.A=v.R+1∧w.C=v.V∧w.H+v.Q=1∧w.I=v.Q+1∧w.B+w.E+w.F+w.K+w.M=0
lemma t5{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.F+v.H+v.I+v.K=0∧v.A=1∧1≤v.E∧2≤v.Q+v.U∧v.V≤1):R708 v w:=by exact ⟨g.1,JZ 0 3 4 [l,l,d,u,h,h,d,d,l,e] m⟩
lemma t6{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.F+v.H+v.I+v.K=0∧v.A=1∧1≤v.D∧1≤v.E∧v.Q+v.U+v.V≤2):w.A+1=v.R+v.Q+v.U+v.V∧w.F+v.Q+v.U=2∧w.H+1=v.U∧w.I=v.Q+1∧w.B+w.C+w.D+w.E+w.K+w.M=0:=by exact JZ 0 3 4 [l,l,d,d,u,h,h,l,l,e] m
abbrev R710(v w:CV):Prop:=v.M+v.B+v.C+v.D+v.H+v.I+v.K=0∧w.A=v.R+v.Q+2∧w.F+v.U=1∧w.H=v.U+1∧w.C+w.D+w.E+w.I+w.K+w.M=0
lemma t7{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D+v.H+v.I+v.K=0∧v.A=1∧1≤v.E∧1≤v.F∧3≤v.U+v.V):R710 v w:=by exact ⟨g.1,JZ 0 4 5 [l,l,l,d,u,h,h,h,d,e] m⟩
lemma t8{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D+v.H+v.I+v.K=0∧v.A=1∧1≤v.E∧1≤v.F∧v.U+v.V≤2):w.A+1=v.R+v.Q+v.U+v.V∧w.E+v.U+v.V=3∧w.F+2=v.V∧w.H=v.U+1∧w.B+w.C+w.D+w.I+w.K+w.M=0:=by exact JZ 0 4 5 [l,l,l,d,d,u,h,h,h,e] m
lemma t9{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D+v.F+v.H+v.I+v.K=0∧v.A=1∧1≤v.E∧v.V≤1):w.D=v.R+v.Q+v.V∧w.H=v.U+1∧w.A+w.B+w.C+w.E+w.F+w.I+w.K+w.M=0:=by exact JZ 0 4 4 [l,l,l,d,l,l,e] m
lemma ta{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧4≤v.R∧4≤v.Q∧4≤v.U∧4≤2*v.V∧v.V≤2):w.B=2∧w.C=v.V∧w.D+4=v.U∧w.E=4∧w.H=4∧w.M=1∧w.A=0:=by exact JZ 0 1 9 [d,u,d,u,d,u,d,d,e] m
lemma tb{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧4≤v.R∧4≤v.Q∧v.U≤3∧4≤v.U+v.V∧4≤2*v.V∧v.V≤2):w.B=2∧w.C+4=v.U+v.V∧w.D+v.U=4∧w.E=v.U∧w.H=4∧w.M=1∧w.A=0:=by exact JZ 0 1 9 [d,u,d,u,d,d,u,d,e] m
lemma tc{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧4≤v.R∧4≤v.Q∧4≤v.U+2*v.V∧v.U+v.V≤2):w.C=2∧w.D=v.V∧w.E=v.U∧w.F+4=v.Q∧w.H=4∧w.K=4∧w.M=1∧w.A+w.B=0:=by exact JZ 0 1 9 [d,u,d,u,d,d,d,e] m
lemma td{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧4≤v.R∧4≤v.Q∧v.U+v.V≤3∧3≤v.U+v.V∧4≤2*v.V∧v.V≤2):w.B+2=v.U+v.V∧w.C+v.U+v.V=4∧w.E=v.U∧w.H=4∧w.M=1∧w.A=0:=by exact JZ 0 1 9 [d,u,d,u,d,d,d,u,e] m
lemma te{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧4≤v.R∧v.Q≤3∧4≤v.U∧4≤2*v.V∧v.V≤2):w.B=2∧w.C=v.V∧w.E=v.Q∧w.K=4∧w.M=1∧w.A=0:=by exact JZ 0 1 9 [d,u,d,d,u,u,d,d,e] m
lemma tf{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧4≤v.R∧v.Q≤3∧4≤v.Q+v.U∧v.U≤3∧4≤v.U+v.V∧4≤2*v.V∧v.V≤2):w.B=2∧w.D+v.U=4∧w.F+v.Q=4∧w.H=v.Q∧w.K=4∧w.M=1∧w.A=0:=by exact JZ 0 1 9 [d,u,d,d,u,d,u,d,e] m
lemma tg{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧4≤v.R∧v.Q≤3∧4≤v.Q+v.U∧v.U+v.V≤3∧4≤2*v.V):w.B+2=v.U+v.V∧w.C+v.U+v.V=4∧w.F+v.Q=4∧w.K=4∧w.M=1∧w.A=0:=by exact JZ 0 1 9 [d,u,d,d,u,d,d,u,e] m
lemma ti{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧4≤v.R∧v.Q≤3∧4≤v.Q+v.U+v.V∧4≤v.U+2*v.V∧v.U+v.V≤2):w.C=2∧w.E+v.Q+v.U=4∧w.K=4∧w.M=1∧w.A+w.B=0:=by exact JZ 0 1 9 [d,u,d,d,d,u,d,e] m
lemma tj{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧4≤v.R∧v.Q+v.U≤3∧4≤v.Q+v.U+v.V∧v.U+v.V≤3∧3≤v.U+v.V∧4≤2*v.V∧v.V≤2):w.B+2=v.U+v.V∧w.C+v.U+v.V=4∧w.E+v.Q+v.U=4∧w.K=4∧w.M=1∧w.A=0:=by exact JZ 0 1 9 [d,u,d,d,d,u,d,u,e] m
lemma tk{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧v.R≤3∧4≤v.Q∧4≤v.U∧4≤2*v.V∧v.V≤2):w.B=2∧w.C=v.V∧w.D+4=v.U∧w.E=4∧w.H=v.R∧w.M=1∧w.A=0:=by exact JZ 0 1 9 [d,d,u,u,d,u,d,d,e] m
lemma tm{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧v.R≤3∧4≤v.Q∧v.U≤3∧4≤v.U+v.V∧4≤2*v.V∧v.V≤2):w.B=2∧w.D+v.U=4∧w.E=v.U∧w.F+4=v.Q∧w.H=v.R∧w.I+v.R=4∧w.K=v.R∧w.M=1∧w.A=0:=by exact JZ 0 1 9 [d,d,u,u,d,d,u,d,e] m
lemma tn{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧v.R≤3∧4≤v.Q∧4≤v.U+2*v.V∧v.U+v.V≤2):w.C=2∧w.D=v.V∧w.H=v.R∧w.I+v.R=4∧w.K=v.R∧w.M=1∧w.A+w.B=0:=by exact JZ 0 1 9 [d,d,u,u,d,d,d,e] m
lemma tp{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧v.R≤3∧4≤v.Q∧v.U+v.V≤3∧3≤v.U+v.V∧4≤2*v.V∧v.V≤2):w.B+2=v.U+v.V∧w.C+v.U+v.V=4∧w.D=v.V∧w.E=v.U∧w.H=v.R∧w.M=1∧w.A=0:=by exact JZ 0 1 9 [d,d,u,u,d,d,d,u,e] m
lemma tq{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧v.R≤3∧4≤v.R+v.Q∧v.Q≤3∧4≤v.U∧4≤2*v.V∧v.V≤2):w.B=2∧w.C=v.V∧w.E=v.Q∧w.K=v.R∧w.M=1∧w.A=0:=by exact JZ 0 1 9 [d,d,u,d,u,u,d,d,e] m
lemma tr{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧v.R≤3∧4≤v.R+v.Q∧v.Q≤3∧4≤v.Q+v.U∧v.U≤3∧4≤v.U+v.V∧4≤2*v.V∧v.V≤2):w.B=2∧w.F+v.Q=4∧w.I+v.R=4∧w.K=v.R∧w.M=1∧w.A=0:=by exact JZ 0 1 9 [d,d,u,d,u,d,u,d,e] m
lemma ts{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧v.R≤3∧v.Q≤3∧4≤v.Q+v.U∧v.U+v.V≤3∧4≤2*v.V):w.B+2=v.U+v.V∧w.C+v.U+v.V=4∧w.E+4=v.Q+v.U∧w.F+v.Q=4∧w.M=1∧w.A=0:=by exact JZ 0 1 9 [d,d,u,d,u,d,d,u,e] m
lemma tt{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧v.R≤3∧4≤v.R+v.Q∧v.Q≤3∧4≤v.Q+v.U+v.V∧4≤v.U+2*v.V∧v.U+v.V≤2):w.C=2∧w.E+v.Q+v.U=4∧w.F=v.U∧w.K=v.R∧w.M=1∧w.A+w.B=0:=by exact JZ 0 1 9 [d,d,u,d,d,u,d,e] m
lemma tu{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧v.R≤3∧4≤v.R+v.Q∧v.Q+v.U≤3∧v.U+v.V≤3∧3≤v.U+v.V∧4≤2*v.V∧v.V≤2):w.B+2=v.U+v.V∧w.C+v.U+v.V=4∧w.E+v.Q+v.U=4∧w.K=v.R∧w.M=1∧w.A=0:=by exact JZ 0 1 9 [d,d,u,d,d,u,d,u,e] m
lemma tv{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=2∧v.M=1∧1≤v.C∧v.R≤2∧4≤v.Q∧4≤v.U∧4≤2*v.V∧v.V≤2):w.B=2∧w.C=v.V∧w.E=4∧w.K=v.R+2∧w.A+w.M=0:=by exact JZ 0 2 9 [l,d,u,u,d,u,d,d,e] m
lemma tw{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=2∧v.M=1∧1≤v.C∧v.R≤2∧4≤v.Q∧v.U≤3∧4≤v.U+v.V∧4≤2*v.V∧v.V≤2):w.B=2∧w.E=v.U∧w.I+v.R=3∧w.K=v.R+2∧w.A+w.M=0:=by exact JZ 0 2 9 [l,d,u,u,d,d,u,d,e] m
lemma tx{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=2∧v.M=1∧1≤v.C∧v.R≤2∧4≤v.Q∧4≤v.U+2*v.V∧v.U+v.V≤2):w.C=2∧w.D=v.V∧w.K=v.R+2∧w.A+w.B+w.M=0:=by exact JZ 0 2 9 [l,d,u,u,d,d,d,e] m
lemma ty{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=2∧v.M=1∧1≤v.C∧v.R≤2∧4≤v.Q∧v.U+v.V≤3∧3≤v.U+v.V∧4≤2*v.V∧v.V≤2):w.B+2=v.U+v.V∧w.C+v.U+v.V=4∧w.E=v.U∧w.K=v.R+2∧w.A+w.M=0:=by exact JZ 0 2 9 [l,d,u,u,d,d,d,u,e] m
lemma tz{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=2∧v.M=1∧1≤v.C∧v.R≤2∧4≤v.R+v.Q∧v.Q≤3∧4≤v.U∧4≤2*v.V∧v.V≤2):w.B=2∧w.C=v.V∧w.D+4=v.U∧w.E=v.Q∧w.H+4=v.R+v.Q∧w.K=v.R+2∧w.A+w.M=0:=by exact JZ 0 2 9 [l,d,u,d,u,u,d,d,e] m
lemma tA{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=2∧v.M=1∧1≤v.C∧v.R≤2∧4≤v.R+v.Q∧v.Q≤3∧v.U≤3∧4≤v.U+v.V∧4≤2*v.V∧v.V≤2):w.B=2∧w.D+v.U=4∧w.E+4=v.Q+v.U∧w.F+v.Q=4∧w.H+4=v.R+v.Q∧w.I+v.R=3∧w.K=v.R+2∧w.A+w.M=0:=by exact JZ 0 2 9 [l,d,u,d,u,d,u,d,e] m
lemma tB{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=2∧v.M=1∧1≤v.C∧v.R≤2∧4≤v.R+v.Q∧v.Q≤3∧4≤v.Q+v.U∧v.U+v.V≤3∧4≤2*v.V):w.B+2=v.U+v.V∧w.C+v.U+v.V=4∧w.E+4=v.Q+v.U∧w.F+v.Q=4∧w.K=v.R+2∧w.A+w.M=0:=by exact JZ 0 2 9 [l,d,u,d,u,d,d,u,e] m
lemma tC{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=2∧v.M=1∧1≤v.C∧v.R≤2∧4≤v.R+v.Q∧v.Q≤3∧4≤v.U+2*v.V∧v.U+v.V≤2):w.C=2∧w.D+4=v.Q+v.U+v.V∧w.E+v.Q+v.U=4∧w.F=v.U∧w.H+4=v.R+v.Q∧w.K=v.R+2∧w.A+w.B+w.M=0:=by exact JZ 0 2 9 [l,d,u,d,d,u,d,e] m
lemma tD{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=2∧v.M=1∧1≤v.C∧v.R+v.Q≤3∧4≤v.U∧4≤2*v.V∧v.V≤2):w.B=2∧w.C=v.V∧w.E=v.Q∧w.K=v.R+2∧w.A+w.M=0:=by exact JZ 0 2 9 [l,d,d,u,u,u,d,d,e] m
lemma tE{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=2∧v.M=1∧1≤v.C∧v.R+v.Q≤3∧4≤v.Q+v.U∧v.U≤3∧4≤v.U+v.V∧4≤2*v.V∧v.V≤2):w.B=2∧w.F=v.R∧w.I+1=v.Q∧w.K=v.R+2∧w.A+w.M=0:=by exact JZ 0 2 9 [l,d,d,u,u,d,u,d,e] m
lemma tF{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=2∧v.M=1∧1≤v.C∧v.R+v.Q≤3∧4≤v.R+v.Q+v.U∧v.Q+v.U≤3∧v.U+v.V≤3∧4≤2*v.V):w.B+2=v.U+v.V∧w.C+v.U+v.V=4∧w.D+4=v.Q+v.U+v.V∧w.E+v.Q+v.U=4∧w.F+4=v.R+v.Q+v.U∧w.H+v.R+v.Q=4∧w.K=v.R+2∧w.A+w.M=0:=by exact JZ 0 2 9 [l,d,d,u,d,u,d,u,e] m
lemma tG{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=2∧v.M=1∧1≤v.C∧v.R+v.Q≤3∧4≤v.Q+v.U+v.V∧v.Q≤v.V∧v.U+v.V≤2):w.C+2=v.Q+v.U+v.V∧w.E=v.R∧w.F+v.R+v.Q+v.U=4∧w.H=v.U∧w.K=v.R+2∧w.A+w.B+w.D+w.M=0:=by exact JZ 0 2 9 [l,d,d,d,u,u,l,e] m
lemma tH{v w:CV}(m:N0 v w)(g:v.A+v.M+v.K+v.D+v.H=0∧1≤v.I∧2≤v.R∧1≤v.U+v.V):w.B=v.U+v.V∧w.E=1∧w.F+1=v.Q∧w.I+1=v.R∧w.K=1∧w.A+w.C+w.D+w.H+w.M=0:=by exact JZ 0 1 7 [h,d,u,l,d,u,h,l,e] m
lemma tI{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧v.R≤2∧v.Q+1≤v.R∧v.R≤v.Q+v.U∧v.U+1≤v.R∧v.R≤v.V∧v.V≤v.R):w.A+1=v.V∧w.C=v.U∧w.D+v.U=v.R∧w.E+v.R=v.Q+v.U∧w.F+v.Q=v.R∧w.H=v.Q∧w.K=2∧w.M=1∧w.B+w.I=0:=by exact JZ 0 1 9 [d,u,l,d,u,d,u,u,l,e] m
lemma tJ{v w:CV}(m:N0 v w)(g:v.D+v.H=0∧v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧v.R≤2∧v.Q+1≤v.R∧v.R≤v.U+v.V∧v.U+v.V≤v.R):w.A+1=v.U+v.V∧w.D=v.Q∧w.E+v.Q+v.U=v.R∧w.F=v.U∧w.H=v.Q∧w.K=2∧w.M=1∧w.B+w.C+w.I=0:=by exact JZ 0 1 9 [d,u,l,d,d,u,u,h,l,e] m
lemma tK{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧1≤v.R∧2≤v.Q∧v.Q≤2∧v.Q≤v.U∧v.Q≤v.V):w.A+1=v.Q∧w.C=v.Q∧w.E=v.Q∧w.K=3∧w.F+w.M=0:=by exact JZ 0 2 9 [l,u,d,u,l,u,d,u,d,e] m
lemma tL{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧2≤v.R∧2≤v.Q∧2≤v.U∧2≤v.V∧v.V≤2):w.A+1=v.V:=by exact JZ 0 2 8 [l,u,d,u,d,u,d,u,l,e] m
lemma tM{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧1≤v.R∧v.Q≤1∧v.Q+1≤v.U∧v.Q+1≤v.V):w.A=v.Q∧w.C=v.Q+1∧w.D+v.Q+1=v.U∧w.E=v.Q∧w.F=1∧w.K=3∧w.H+w.M=0:=by exact JZ 0 2 9 [l,u,d,l,u,u,d,u,d,e] m
lemma tN{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧1≤v.R∧v.Q≤1∧v.Q+1≤v.U∧v.V≤v.Q∧v.Q+1≤2*v.V):w.B=v.Q∧w.C=v.V∧w.E=v.Q∧w.I+1=v.R∧w.K=3∧w.A+w.H+w.M=0:=by exact JZ 0 2 9 [l,u,d,l,u,u,d,d,e] m
lemma tO{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧1≤v.R∧2≤v.Q∧v.Q≤2∧v.Q≤v.U∧v.Q≤v.V∧v.V≤v.Q):w.A+1=v.V∧w.C=v.Q∧w.E=v.Q∧w.K=3∧w.B+w.F+w.M=0:=by exact JZ 0 2 9 [l,u,d,u,l,u,d,u,l,e] m
lemma tP{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧1≤v.R∧2≤v.Q∧v.Q≤2∧v.U+1≤v.Q∧v.Q≤v.V∧v.V≤v.Q):w.A+1=v.V∧w.C=v.U∧w.D+v.U=v.Q∧w.E=v.U∧w.H=1∧w.I+1=v.R∧w.K=3∧w.B+w.F+w.M=0:=by exact JZ 0 2 9 [l,u,d,u,l,d,u,u,l,e] m
lemma tQ{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧1≤v.R∧v.Q≤1∧v.U≤v.Q+1∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.C=v.V∧w.E=v.Q∧w.K=3∧w.A+w.D+w.H+w.M=0:=by exact JZ 0 2 9 [l,u,d,l,u,u,l,d,e] m
lemma tR{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧4≤v.R∧4≤v.Q∧4≤2*v.V∧v.U+v.V≤2):w.C=v.U+2∧w.D=v.V∧w.H=4∧w.K=4∧w.M=1∧w.A+w.B+w.E=0:=by exact JZ 0 1 9 [d,u,d,u,d,l,d,e] m
lemma tS{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧4≤v.R∧v.Q≤3∧4≤v.Q+v.V∧4≤2*v.V∧v.U+v.V≤2):w.C=v.U+2∧w.E+v.Q=4∧w.H=v.Q∧w.K=4∧w.M=1∧w.A+w.B+w.F=0:=by exact JZ 0 1 9 [d,u,d,d,l,u,d,e] m
lemma tT{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧4≤v.R∧4≤v.Q+2*v.V∧v.Q+v.U+v.V≤2):w.D=v.U+2∧w.E=v.V∧w.K=4∧w.M=1∧w.A+w.B+w.C+w.F=0:=by exact JZ 0 1 9 [d,u,d,d,l,d,e] m
lemma tU{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧4≤v.R∧v.Q+v.V≤3∧3≤v.Q+v.U+v.V∧4≤2*v.V∧v.U+v.V≤2):w.C+2=v.Q+v.U+v.V∧w.D+v.Q+v.V=4∧w.E=v.V∧w.H=v.Q∧w.K=4∧w.M=1∧w.A+w.B+w.F=0:=by exact JZ 0 1 9 [d,u,d,d,l,d,u,e] m
lemma tV{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧v.R≤3∧4≤v.Q∧4≤2*v.V∧v.U+v.V≤2):w.C=v.U+2∧w.D=v.V∧w.H=v.R∧w.I+v.R=4∧w.K=v.R∧w.M=1∧w.A+w.B+w.E=0:=by exact JZ 0 1 9 [d,d,u,u,d,l,d,e] m
lemma tW{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧v.R≤3∧4≤v.R+v.Q∧v.Q≤3∧4≤v.Q+v.V∧4≤2*v.V∧v.U+v.V≤2):w.C=v.U+2∧w.E+v.Q=4∧w.K=v.R∧w.M=1∧w.A+w.B+w.F=0:=by exact JZ 0 1 9 [d,d,u,d,l,u,d,e] m
lemma tX{v w:CV}(m:N0 v w)(g:v.D+v.H=0∧v.A=2∧v.M=1∧1≤v.B∧v.R≤3∧4≤v.R+v.Q∧v.Q+v.V≤3∧4≤2*v.V):w.C+2=v.Q+v.U+v.V∧w.D+v.Q+v.V=4∧w.E=v.V∧w.I+v.R=4∧w.K=v.R∧w.M=1∧w.A+w.B+w.F=0:=by exact JZ 0 1 9 [d,d,u,d,l,d,u,e] m
lemma tY{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧v.R≤3∧4≤v.R+v.Q+v.V∧4≤v.Q+2*v.V∧v.Q+v.U+v.V≤2):w.D=v.U+2∧w.F+v.R+v.Q=4∧w.I=v.Q∧w.K=v.R∧w.M=1∧w.A+w.B+w.C+w.H=0:=by exact JZ 0 1 9 [d,d,d,l,u,d,e] m
lemma tZ{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧v.R+v.Q≤3∧v.Q+v.V≤3∧3≤v.Q+v.U+v.V∧4≤2*v.V∧v.U+v.V≤2):w.C+2=v.Q+v.U+v.V∧w.D+v.Q+v.V=4∧w.E+4=v.R+v.Q+v.V∧w.I=v.Q∧w.K=v.R∧w.M=1∧w.A+w.B+w.H=0:=by exact JZ 0 1 9 [d,d,d,l,u,d,u,e] m
lemma u5{v w:CV}(m:N0 v w)(g:v.B+v.D+v.H=0∧v.A=2∧v.M=1∧1≤v.C∧v.R≤2∧4≤v.Q∧4≤2*v.V∧v.U+v.V≤2):w.C=v.U+2∧w.D=v.V∧w.K=v.R+2∧w.A+w.B+w.E+w.M=0:=by exact JZ 0 2 9 [l,d,u,u,d,l,d,e] m
lemma u6{v w:CV}(m:N0 v w)(g:v.B+v.D+v.H=0∧v.A=2∧v.M=1∧1≤v.C∧v.R≤2∧4≤v.R+v.Q∧v.Q≤3∧4≤2*v.V∧v.U+v.V≤2):w.C=v.U+2∧w.E+v.Q=4∧w.K=v.R+2∧w.A+w.B+w.F+w.M=0:=by exact JZ 0 2 9 [l,d,u,d,l,u,d,e] m
lemma u7{v w:CV}(m:N0 v w)(g:v.B+v.D+v.H=0∧v.A=2∧v.M=1∧1≤v.C∧v.R+v.Q≤3∧4≤v.Q+v.V∧v.Q≤v.V∧v.U+v.V≤2):w.C+2=v.Q+v.U+v.V∧w.E=v.R∧w.F+v.R+v.Q=4∧w.K=v.R+2∧w.A+w.B+w.D+w.H+w.M=0:=by exact JZ 0 2 9 [l,d,d,l,u,u,l,e] m
lemma u8{v w:CV}(m:N0 v w)(g:v.B+v.D+v.H=0∧v.A=2∧v.M=1∧1≤v.C∧v.R≤2∧4≤v.R+v.Q+v.V∧v.Q+v.V≤3∧4≤2*v.V):w.C+2=v.Q+v.U+v.V∧w.F+v.R+v.Q=4∧w.I+1=v.Q∧w.K=v.R+2∧w.A+w.B+w.H+w.M=0:=by exact JZ 0 2 9 [l,d,d,l,u,d,u,e] m
lemma u9{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D=0∧v.A=2∧v.M=1∧1≤v.E∧v.R≤3∧4≤v.Q∧4≤v.U+2*v.V∧v.U+v.V≤2):w.C=2∧w.E=v.U+1∧w.K=v.R+1∧w.A+w.B+w.M=0:=by exact JZ 0 4 9 [l,d,u,u,d,d,d,e] m
lemma ua{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D=0∧v.A=2∧v.M=1∧1≤v.E∧v.R≤3∧4≤v.R+v.Q∧3≤v.Q+v.U∧v.Q+1≤2*v.V∧v.U+v.V≤2):w.C+1=v.Q+v.U∧w.F+v.Q=4∧w.K=v.R+1∧w.A+w.B+w.E+w.M=0:=by exact JZ 0 4 9 [l,d,u,d,u,l,d,e] m
lemma ub{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D=0∧v.A=2∧v.M=1∧1≤v.E∧3≤v.R+v.Q+v.U∧v.R+1≤v.V∧v.Q≤v.V∧v.U+v.V≤2):w.C+2=v.Q+v.U+v.V∧w.E=v.R∧w.K=v.R+1∧w.A+w.B+w.D+w.F+w.M=0:=by exact JZ 0 4 9 [l,d,d,u,l,u,l,e] m
lemma uc{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D=0∧v.A=2∧v.M=1∧1≤v.E∧v.R+v.Q+v.U≤2∧4≤v.R+v.Q+v.U+v.V∧3≤v.Q+v.U+v.V∧v.U+v.V≤2):w.C+2=v.Q+v.U+v.V∧w.F+v.R+v.Q+v.U=3∧w.K=v.R+1∧w.A+w.B+w.E+w.M=0:=by exact JZ 0 4 9 [l,d,d,d,u,l,u,e] m
lemma ud{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D=0∧v.A=2∧v.M=1∧1≤v.E∧v.R+v.Q+v.U+v.V≤3∧3≤v.R+v.Q+v.U+v.V∧4≤v.Q+v.U+2*v.V∧v.Q+v.U+v.V≤2):w.D+2=v.R+v.Q+v.U+v.V∧w.E+v.R+v.Q+v.U+v.V=4∧w.F+1=v.V∧w.H=v.U+1∧w.I=v.Q∧w.K=v.R+1∧w.A+w.B+w.C+w.M=0:=by exact JZ 0 4 9 [l,d,d,d,d,u,e] m
lemma ue{v w:CV}(m:N0 v w)(g:v.A+v.B+v.C+v.I=0∧v.M=1∧1≤v.D∧v.Q+2≤v.U∧1≤v.Q+v.V):w.B=v.Q+v.V∧w.D+v.Q+1=v.U∧w.E=v.Q+1∧w.I=v.R∧w.K=1∧w.A+w.C+w.F+w.H+w.M=0:=by exact JZ 0 3 9 [l,u,u,h,l,d,u,l,e] m
lemma uf{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.I=0∧1≤v.D∧1≤v.K∧v.Q+2≤v.U∧1≤v.Q+v.V):w.B=v.Q+v.V∧w.E=v.Q+1∧w.I+1=v.R∧w.A+w.C+w.F+w.K+w.M=0:=by exact JZ 0 3 8 [h,l,d,u,h,d,u,l,e] m
abbrev R773(v w:CV):Prop:=v.R≤v.Q∧w.A+1=v.U+v.V∧w.D=v.R∧w.F+v.R=v.Q∧w.H=v.R∧w.K=2∧w.M=1∧w.B+w.C+w.E+w.I=0
lemma ug{v w:CV}(m:N0 v w)(g:v.D+v.H=0∧v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧v.R≤2∧v.R≤v.Q∧v.R≤v.V∧v.V≤v.R):R773 v w:=by exact ⟨g.2.2.2.2.2.2.1,JZ 0 1 9 [d,u,l,u,d,l,u,h,l,e] m⟩
lemma uh{v w:CV}(m:N0 v w)(g:v.D+v.H=0∧v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧v.R≤2∧v.Q+1≤v.R∧v.R≤v.V∧v.V≤v.R):w.A+1=v.U+v.V∧w.D=v.Q∧w.E+v.Q=v.R∧w.H=v.Q∧w.K=2∧w.M=1∧w.B+w.C+w.F+w.I=0:=by exact JZ 0 1 9 [d,u,l,d,l,u,u,h,l,e] m
lemma ui{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.I=0∧v.A=1∧v.M=1∧1≤v.E∧v.R≤2∧v.U+2≤v.R∧v.R≤v.U+v.V∧v.U+v.V≤v.R):w.A+1=v.Q+v.U+v.V∧w.E+v.U+1=v.R∧w.F=v.U+1∧w.K=3∧w.B+w.C+w.D+w.H+w.I+w.M=0:=by exact JZ 0 4 9 [l,u,l,l,d,u,h,h,l,e] m
lemma uj{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D=0∧v.A=1∧1≤v.E∧v.R≤3∧v.Q+v.U+3≤v.R∧v.R≤v.Q+v.U+v.V+1∧v.Q+v.U+v.V+1≤v.R):w.A+1=v.Q+v.U+v.V:=by exact JZ 0 4 8 [l,u,l,d,d,u,h,h,l,e] m
lemma uk{v w:CV}(m:N0 v w)(g:v.B+v.C=0∧v.A=1∧v.M=1∧1≤v.D∧v.R≤1∧1≤v.Q∧v.U≤1∧1≤v.V∧v.V≤1):w.B+1=v.U+v.V∧w.D=1∧w.H=v.R∧w.I+v.R=2∧w.K=v.R+1∧w.A+w.C+w.E+w.M=0:=by exact JZ 0 3 9 [l,d,u,u,d,l,u,l,e] m
lemma ul{v w:CV}(m:N0 v w)(g:v.B+v.C+v.I=0∧v.A=1∧v.M=1∧1≤v.D∧v.R≤1∧1≤v.R+v.Q∧v.U≤1∧1≤v.Q+v.V∧v.Q+v.V≤1):w.B+1=v.Q+v.U+v.V∧w.E+v.Q=1∧w.H+1=v.R+v.Q∧w.I+v.R=2∧w.K=v.R+1∧w.A+w.C+w.D+w.F+w.M=0:=by exact JZ 0 3 9 [l,d,u,d,l,u,h,l,e] m
lemma um{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧4≤v.R∧v.Q≤3∧4≤v.U∧2*v.V≤3):w.A+v.V=2∧w.B=v.V∧w.E=v.Q∧w.F+v.Q=4∧w.H=v.Q∧w.K=4∧w.M=1:=by exact JZ 0 1 9 [d,u,d,d,u,u,d,d,d,e] m
lemma un{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧4≤v.R∧v.Q≤3∧4≤v.Q+v.U∧v.U≤3∧4≤v.U+v.V∧v.U+v.V≤4∧v.V+1≤v.U):w.A+2=v.U∧w.B=v.V∧w.D+v.U=4∧w.E+4=v.Q+v.U∧w.F+v.Q=4∧w.H=v.Q∧w.K=4∧w.M=1:=by exact JZ 0 1 9 [d,u,d,d,u,d,u,l,d,e] m
lemma uo{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧4≤v.R∧v.Q≤3∧4≤v.Q+v.U∧v.U≤3∧4≤v.U+2*v.V∧v.U+2*v.V≤4):w.A+2=v.U+v.V∧w.C+v.U+v.V=4∧w.D=v.V∧w.E+4=v.Q+v.U∧w.F+v.Q=4∧w.H=v.Q∧w.K=4∧w.M=1∧w.B=0:=by exact JZ 0 1 9 [d,u,d,d,u,d,d,u,l,e] m
lemma up{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧4≤v.R∧v.Q+v.U≤3∧4≤v.Q+v.U+v.V∧v.V+1≤v.Q∧v.Q≤v.U+v.V):w.B+2=v.Q+v.U∧w.C=v.V∧w.E+v.Q+v.U=4∧w.K=4∧w.M=1∧w.A+w.D=0:=by exact JZ 0 1 9 [d,u,d,d,d,u,l,d,e] m
lemma uq{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧v.R≤3∧4≤v.R+v.Q∧v.Q≤3∧4≤v.U∧2*v.V≤3):w.A+v.V=2∧w.B=v.V∧w.C=v.V∧w.E=v.Q∧w.F+v.Q=4∧w.H+4=v.R+v.Q∧w.I+v.R=4∧w.K=v.R∧w.M=1:=by exact JZ 0 1 9 [d,d,u,d,u,u,d,d,d,e] m
lemma ur{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧v.R≤3∧4≤v.R+v.Q∧v.Q≤3∧v.U≤3∧4≤v.U+v.V∧v.U+v.V≤4∧v.V+1≤v.U):w.A+2=v.U∧w.B=v.V∧w.D+v.U=4∧w.E+4=v.Q+v.U∧w.F+v.Q=4∧w.H+4=v.R+v.Q∧w.I+v.R=4∧w.K=v.R∧w.M=1∧w.C=0:=by exact JZ 0 1 9 [d,d,u,d,u,d,u,l,d,e] m
lemma us{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧v.R≤3∧4≤v.R+v.Q∧v.Q≤3∧4≤v.Q+v.U∧v.U≤3∧4≤v.U+2*v.V∧v.U+2*v.V≤4):w.A+2=v.U+v.V∧w.C+v.U+v.V=4∧w.D=v.V∧w.E+4=v.Q+v.U∧w.F+v.Q=4∧w.H+4=v.R+v.Q∧w.I+v.R=4∧w.K=v.R∧w.M=1∧w.B=0:=by exact JZ 0 1 9 [d,d,u,d,u,d,d,u,l,e] m
lemma ut{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧v.R≤3∧4≤v.R+v.Q∧v.Q+v.U≤3∧4≤v.Q+v.U+v.V∧v.V+1≤v.Q∧v.Q≤v.U+v.V):w.B+2=v.Q+v.U∧w.C=v.V∧w.E+v.Q+v.U=4∧w.K=v.R∧w.M=1∧w.A+w.D=0:=by exact JZ 0 1 9 [d,d,u,d,d,u,l,d,e] m
lemma uu{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧v.R+v.Q≤3∧4≤v.U∧2*v.V≤3):w.A+v.V=2∧w.B=v.V∧w.C=v.V∧w.E=v.Q∧w.F=v.R∧w.H+v.R+v.Q=4∧w.I=v.Q∧w.K=v.R∧w.M=1:=by exact JZ 0 1 9 [d,d,d,u,u,u,d,d,d,e] m
lemma uv{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧v.R+v.Q≤3∧4≤v.Q+v.U∧v.U≤3∧4≤v.U+v.V∧v.U+v.V≤4∧v.V+1≤v.U):w.A+2=v.U∧w.B=v.V∧w.D+v.U=4∧w.E+4=v.Q+v.U∧w.F=v.R∧w.H+v.R+v.Q=4∧w.I=v.Q∧w.K=v.R∧w.M=1∧w.C=0:=by exact JZ 0 1 9 [d,d,d,u,u,d,u,l,d,e] m
lemma uw{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧v.R+v.Q≤3∧4≤v.Q+v.U∧v.U+v.V≤3∧4≤v.U+2*v.V):w.A+2=v.U+v.V∧w.C+v.U+v.V=4∧w.D=v.V∧w.E+4=v.Q+v.U∧w.F=v.R∧w.H+v.R+v.Q=4∧w.I=v.Q∧w.K=v.R∧w.M=1∧w.B=0:=by exact JZ 0 1 9 [d,d,d,u,u,d,d,u,l,e] m
lemma ux{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧v.R+v.Q≤3∧v.Q+v.U≤3∧4≤v.Q+v.U+v.V∧v.V+1≤v.Q):w.B+2=v.Q+v.U∧w.C=v.V∧w.E+v.Q+v.U=4∧w.K=v.R∧w.M=1∧w.A+w.D=0:=by exact JZ 0 1 9 [d,d,d,u,d,u,l,d,e] m
lemma uy{v w:CV}(m:N0 v w)(g:v.B+v.K=0∧v.A=2∧v.M=1∧1≤v.C∧v.R+v.Q≤3∧4≤v.R+v.U∧v.R+2*v.V≤3):w.A+v.V=2∧w.B=v.V∧w.C=v.V∧w.E=v.Q∧w.H+v.R+v.Q=4∧w.I+1=v.Q∧w.K=v.R+2∧w.F+w.M=0:=by exact JZ 0 2 9 [l,d,d,u,h,u,d,d,d,e] m
lemma uz{v w:CV}(m:N0 v w)(g:v.B+v.K=0∧v.A=2∧v.M=1∧1≤v.C∧v.R+v.Q≤3∧v.R+v.U≤3∧4≤v.R+v.U+v.V∧v.R+v.U+v.V≤4∧v.V+1≤v.U):w.A+2=v.R+v.U∧w.B=v.V∧w.D+v.R+v.U=4∧w.E+4=v.R+v.Q+v.U∧w.H+v.R+v.Q=4∧w.I+1=v.Q∧w.K=v.R+2∧w.C+w.F+w.M=0:=by exact JZ 0 2 9 [l,d,d,u,h,d,u,l,d,e] m
lemma uA{v w:CV}(m:N0 v w)(g:v.B+v.K=0∧v.A=2∧v.M=1∧1≤v.C∧v.R+v.Q≤3∧4≤v.R+v.Q+v.U∧v.R+v.U≤3∧4≤v.R+v.U+2*v.V∧v.R+v.U+2*v.V≤4):w.A+2=v.R+v.U+v.V∧w.C+v.R+v.U+v.V=4∧w.D=v.V∧w.E+4=v.R+v.Q+v.U∧w.H+v.R+v.Q=4∧w.I+1=v.Q∧w.K=v.R+2∧w.B+w.F+w.M=0:=by exact JZ 0 2 9 [l,d,d,u,h,d,d,u,l,e] m
lemma uB{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.C∧v.R+v.Q+v.U≤3∧4≤v.R+v.Q+v.U+v.V∧v.V+1≤v.Q∧v.Q≤v.U+v.V):w.B+2=v.R+v.Q+v.U∧w.C=v.V∧w.F+v.R+v.Q+v.U=4∧w.H=v.U∧w.K=v.R+2∧w.A+w.D+w.E+w.M=0:=by exact JZ 0 2 9 [l,d,d,d,u,h,l,d,e] m
lemma uC{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧2≤v.Q∧v.Q≤2∧v.U+1≤v.Q∧v.Q≤v.V):w.A+1=v.Q∧w.B+v.Q=v.V∧w.C=v.U∧w.E=v.U∧w.H=2∧w.I+2=v.R∧w.K=2∧w.M=1∧w.F=0:=by exact JZ 0 1 9 [d,u,d,u,l,d,u,u,d,e] m
lemma uD{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧v.Q≤1∧2≤v.U∧v.U≤2∧v.U≤v.V):w.A+1=v.U∧w.B+v.U=v.V∧w.C=v.U∧w.E=v.Q∧w.F+v.Q=2∧w.H=v.Q∧w.K=2∧w.M=1∧w.D=0:=by exact JZ 0 1 9 [d,u,d,d,u,u,l,u,d,e] m
lemma uE{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧v.R≤1∧v.R+1≤v.Q∧v.U≤v.R+1∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.C=v.V∧w.E=v.R+1∧w.H=v.R∧w.K=3∧w.A+w.D+w.I+w.M=0:=by exact JZ 0 2 9 [l,u,l,u,d,u,l,d,e] m
lemma uF{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧3≤v.R∧v.R≤3∧v.R≤v.Q+1∧v.Q+1≤v.R∧v.Q≤v.U∧v.Q≤v.V∧v.V≤v.Q):w.A+1=v.V∧w.C=v.Q∧w.E=v.Q∧w.H=v.R∧w.K=1∧w.M=1∧w.B+w.F+w.I=0:=by exact JZ 0 1 8 [d,u,l,u,l,u,d,u,l,e] m
lemma uG{v w:CV}(m:N0 v w)(g:v.M+v.B+v.E+v.F=0∧v.A=1∧1≤v.C∧2≤v.R∧v.R≤2∧v.R≤v.Q∧v.Q≤v.R∧v.Q≤v.U):w.A+1=v.Q+v.V∧w.D+v.Q=v.U∧w.E=v.Q∧w.H=v.R∧w.K=2∧w.B+w.C+w.F+w.I+w.M=0:=by exact JZ 0 2 8 [l,u,l,u,l,u,d,l,l,e] m
lemma uH{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.I=0∧v.A=1∧1≤v.D∧1≤v.K∧v.R≤2∧2≤v.Q+v.U∧2≤v.Q+v.V∧v.Q+v.V≤2):w.A+1=v.Q+v.V:=by exact JZ 0 3 8 [l,d,u,d,u,h,d,u,l,e] m
lemma uI{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧v.R+v.Q≤2∧v.R≤v.U∧v.U+1≤v.R+v.Q∧v.R+v.Q≤v.U+v.V∧v.U+v.V≤v.R+v.Q):w.B+1=v.U+v.V∧w.F=v.R∧w.I+v.R=2∧w.K=v.R∧w.M=1∧w.A+w.C+w.H=0:=by exact JZ 0 1 9 [d,d,u,l,u,d,u,l,e] m
lemma uJ{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧4≤v.R∧v.Q+v.U≤3∧4≤v.Q+v.U+2*v.V∧3≤v.Q+v.U+v.V∧v.Q≤v.U∧v.U+v.V≤2):w.B+2=v.Q+v.U+v.V∧w.D+v.Q+v.U+v.V=4∧w.E=v.V∧w.H=v.Q∧w.K=4∧w.M=1∧w.A+w.C=0:=by exact JZ 0 1 9 [d,u,d,d,d,d,u,l,e] m
lemma uK{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧v.R≤3∧4≤v.R+v.Q∧v.U+1≤v.R∧v.R≤v.U+2*v.V∧v.U+2*v.V≤v.R∧v.Q≤v.U):w.B+2=v.Q+v.U+v.V∧w.E=v.V∧w.I+v.R=4∧w.K=v.R∧w.M=1∧w.A+w.C+w.H=0:=by exact JZ 0 1 9 [d,d,u,l,d,d,u,l,e] m
lemma uL{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧v.R+v.Q≤3∧4≤v.R+v.Q+v.U∧v.R≤2*v.V∧2*v.V≤v.R∧v.U+v.V≤2):w.B+2=v.Q+v.U+v.V∧w.E=v.V∧w.I=v.Q∧w.K=v.R∧w.M=1∧w.A+w.C+w.F=0:=by exact JZ 0 1 9 [d,d,d,u,l,d,u,l,e] m
lemma uM{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧v.R≤v.V∧3≤v.Q+v.U+v.V∧v.Q≤v.U∧v.U+v.V≤2):w.B+2=v.Q+v.U+v.V∧w.F+v.R+v.Q+v.U=4∧w.I=v.Q∧w.K=v.R∧w.M=1∧w.A+w.C+w.E=0:=by exact JZ 0 1 9 [d,d,d,d,u,l,u,l,e] m
lemma uN{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.C∧v.R+v.U+v.V≤2∧3≤v.R+v.U+2*v.V∧v.Q≤v.U):w.B+2=v.R+v.Q+v.U+v.V∧w.E+v.R+v.U+v.V=3∧w.H=v.U∧w.K=v.R+2∧w.A+w.C+w.D+w.I+w.M=0:=by exact JZ 0 2 9 [l,d,l,d,d,u,h,l,e] m
lemma uO{v w:CV}(m:N0 v w)(g:v.C+v.I=0∧v.A=1∧v.M=1∧1≤v.B∧v.R≤1∧2≤v.R+v.U∧v.R+v.U≤2∧v.R≤v.V∧v.V≤v.R):w.B+1=v.Q+v.U+v.V∧w.E=v.R∧w.H+v.R=2∧w.K=v.R∧w.M=1∧w.A+w.C+w.D+w.F+w.I=0:=by exact JZ 0 1 9 [d,d,l,u,l,u,h,l,e] m
lemma uP{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧4≤v.R∧4≤2*v.V∧v.Q+v.U+v.V≤2):w.D=v.Q+v.U+2∧w.E=v.V∧w.K=4∧w.M=1∧w.A+w.B+w.C+w.F+w.H=0:=by exact JZ 0 1 9 [d,u,d,l,l,d,e] m
lemma uQ{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.B∧v.R≤3∧4≤v.R+v.V∧4≤2*v.V∧v.Q+v.U+v.V≤2):w.D=v.Q+v.U+2∧w.F+v.R=4∧w.K=v.R∧w.M=1∧w.A+w.B+w.C+w.H+w.I=0:=by exact JZ 0 1 9 [d,d,l,l,u,d,e] m
lemma uR{v w:CV}(m:N0 v w)(g:v.C+v.I+v.D+v.H=0∧v.A=2∧v.M=1∧1≤v.B∧v.R+v.V≤3∧4≤2*v.V):w.D+2=v.R+v.Q+v.U+v.V∧w.E+v.R+v.V=4∧w.K=v.R∧w.M=1∧w.A+w.B+w.C+w.H+w.I=0:=by exact JZ 0 1 9 [d,d,l,l,d,u,e] m
lemma uS{v w:CV}(m:N0 v w)(g:v.A=2∧v.M=1∧1≤v.E∧4≤v.R+v.U+2*v.V∧v.R+v.Q+v.U+v.V≤2):w.E=v.Q+2∧w.F+1=v.V∧w.H=v.U+1∧w.K=v.R+1∧w.A+w.B+w.C+w.D+w.I+w.M=0:=by exact JZ 0 4 9 [l,d,l,d,d,e] m
lemma uT{v w:CV}(m:N0 v w)(g:v.A+v.B+v.C+v.I=0∧v.M=1∧1≤v.D∧v.U≤v.Q+1∧1≤v.Q+v.V):w.B=v.Q+v.V∧w.E=v.U∧w.I=v.R∧w.K=1∧w.A+w.C+w.D+w.F+w.H+w.M=0:=by exact JZ 0 3 9 [l,u,u,h,l,u,l,l,e] m
lemma uU{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.D+v.I=0∧1≤v.E∧1≤v.K∧v.R≤1∧2≤v.V):w.B+1=v.Q+v.V∧w.C=1∧w.D=v.U∧w.H=v.R∧w.A+w.E+w.F+w.I+w.K+w.M=0:=by exact JZ 0 4 8 [h,l,l,u,h,l,u,d,e] m
lemma uV{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.D∧v.R+v.Q≤0∧v.U≤1∧1≤v.R+v.Q+v.V∧v.R+v.Q+v.V≤1):w.B+1=v.R+v.Q+v.U+v.V∧w.F+v.R+v.Q=1∧w.I=v.Q+1∧w.K=v.R+1∧w.A+w.C+w.D+w.E+w.H+w.M=0:=by exact JZ 0 3 9 [l,d,d,l,u,h,h,l,e] m
abbrev R815(v w:CV):Prop:=w.A=v.V+2∧w.E=v.Q∧w.F+v.Q=5∧w.H+1=v.Q∧w.K=3∧w.M=1∧w.B+w.C=0
lemma uW{v w:CV}(m:N0 v w)(g:v.M+v.K+v.E+v.F=0∧v.A=2∧1≤v.I∧4≤v.R∧v.Q≤4∧4≤v.U):R815 v w:=by unfold R815;exact JZ 0 1 7 [d,u,d,d,u,u,d,l,l,e] m
lemma uX{v w:CV}(m:N0 v w)(g:v.M+v.K+v.E+v.F=0∧v.A=2∧1≤v.I∧4≤v.R∧v.Q≤4∧4≤v.Q+v.U∧4≤2*v.U∧v.U+v.V≤2):w.B=v.V+2∧w.E+4=v.Q+v.U∧w.H+1=v.Q∧w.M=1∧w.A+w.C+w.D=0:=by exact JZ 0 1 7 [d,u,d,d,u,d,l,l,e] m
lemma uY{v w:CV}(m:N0 v w)(g:v.M+v.K+v.E+v.F=0∧v.A=2∧1≤v.I∧4≤v.R∧v.Q≤4∧v.U≤3∧3≤v.U+v.V):w.A+2=v.U+v.V∧w.B+v.U=4∧w.E+4=v.Q+v.U∧w.F+v.Q=5∧w.H+1=v.Q∧w.K=3∧w.M=1∧w.C+w.D=0:=by exact JZ 0 1 7 [d,u,d,d,u,d,l,l,u,e] m
lemma uZ{v w:CV}(m:N0 v w)(g:v.M+v.K+v.E+v.F=0∧v.A=2∧1≤v.I∧4≤v.R∧v.Q≤4∧4≤v.Q+v.U∧2*v.U≤3):w.A+v.U=v.V+2∧w.B=v.U∧w.E+4=v.Q+v.U∧w.F+v.Q=5∧w.H+1=v.Q∧w.K=3∧w.M=1∧w.C+w.D=0:=by exact JZ 0 1 7 [d,u,d,d,u,d,l,l,d,e] m
abbrev R819(v w:CV):Prop:=v.R≤3∧5≤v.R+v.Q∧w.A=v.V+2∧w.E=v.Q∧w.F+v.Q=5∧w.H+5=v.R+v.Q∧w.I+v.R=4∧w.K+1=v.R∧w.M=1∧w.B+w.C=0
lemma v0{v w:CV}(m:N0 v w)(g:v.M+v.K+v.E+v.F=0∧v.A=2∧1≤v.I∧v.R≤3∧5≤v.R+v.Q∧v.Q≤4∧4≤v.U):R819 v w:=by exact ⟨g.2.2.2.1,g.2.2.2.2.1,JZ 0 1 7 [d,d,u,d,u,u,d,l,l,e] m⟩
lemma v1{v w:CV}(m:N0 v w)(g:v.M+v.K+v.E+v.F=0∧v.A=2∧1≤v.I∧v.R≤3∧5≤v.R+v.Q∧v.Q≤4∧4≤2*v.U∧v.U+v.V≤2):w.B=v.V+2∧w.E+4=v.Q+v.U∧w.I+v.R=4∧w.M=1∧w.A+w.C+w.D=0:=by exact JZ 0 1 7 [d,d,u,d,u,d,l,l,e] m
lemma v2{v w:CV}(m:N0 v w)(g:v.M+v.K+v.E+v.F=0∧v.A=2∧1≤v.I∧v.R≤3∧5≤v.R+v.Q∧v.Q≤4∧v.U≤3∧3≤v.U+v.V):w.A+2=v.U+v.V∧w.B+v.U=4∧w.E+4=v.Q+v.U∧w.F+v.Q=5∧w.H+5=v.R+v.Q∧w.I+v.R=4∧w.K+1=v.R∧w.M=1∧w.C+w.D=0:=by exact JZ 0 1 7 [d,d,u,d,u,d,l,l,u,e] m
lemma v3{v w:CV}(m:N0 v w)(g:v.M+v.K+v.E+v.F=0∧v.A=2∧1≤v.I∧v.R≤3∧5≤v.R+v.Q∧v.Q≤4∧4≤v.Q+v.U∧2*v.U≤3):w.A+v.U=v.V+2∧w.B=v.U∧w.E+4=v.Q+v.U∧w.F+v.Q=5∧w.H+5=v.R+v.Q∧w.I+v.R=4∧w.K+1=v.R∧w.M=1∧w.C+w.D=0:=by exact JZ 0 1 7 [d,d,u,d,u,d,l,l,d,e] m
abbrev R823(v w:CV):Prop:=1≤v.B∧v.R+v.Q≤4∧w.A=v.V+2∧w.E=v.Q∧w.F=v.R∧w.H+v.R+v.Q=5∧w.I+1=v.Q∧w.K+1=v.R∧w.M=1∧w.B+w.C=0
lemma v4{v w:CV}(m:N0 v w)(g:v.M+v.K+v.E+v.F=0∧v.A=2∧1≤v.B∧1≤v.I∧v.R+v.Q≤4∧4≤v.U):R823 v w:=by exact ⟨g.2.2.1,g.2.2.2.2.1,JZ 0 1 7 [d,d,d,u,u,u,d,l,l,e] m⟩
lemma v5{v w:CV}(m:N0 v w)(g:v.M+v.K+v.E+v.F=0∧v.A=2∧1≤v.B∧1≤v.I∧v.R+v.Q≤4∧4≤v.Q+v.U∧4≤2*v.U∧v.U+v.V≤2):w.B=v.V+2∧w.E+4=v.Q+v.U∧w.I+1=v.Q∧w.M=1∧w.A+w.C+w.D=0:=by exact JZ 0 1 7 [d,d,d,u,u,d,l,l,e] m
lemma v6{v w:CV}(m:N0 v w)(g:v.M+v.K+v.E+v.F=0∧v.A=2∧1≤v.B∧1≤v.I∧v.R+v.Q≤4∧v.U≤3∧3≤v.U+v.V):w.A+2=v.U+v.V∧w.B+v.U=4∧w.E+4=v.Q+v.U∧w.F=v.R∧w.H+v.R+v.Q=5∧w.I+1=v.Q∧w.K+1=v.R∧w.M=1∧w.C+w.D=0:=by exact JZ 0 1 7 [d,d,d,u,u,d,l,l,u,e] m
lemma v7{v w:CV}(m:N0 v w)(g:v.M+v.K+v.E+v.F=0∧v.A=2∧1≤v.B∧1≤v.I∧v.R+v.Q≤4∧4≤v.Q+v.U∧2*v.U≤3):w.A+v.U=v.V+2∧w.B=v.U∧w.E+4=v.Q+v.U∧w.F=v.R∧w.H+v.R+v.Q=5∧w.I+1=v.Q∧w.K+1=v.R∧w.M=1∧w.C+w.D=0:=by exact JZ 0 1 7 [d,d,d,u,u,d,l,l,d,e] m
lemma v8{v w:CV}(m:N0 v w)(g:v.M+v.B+v.K+v.E+v.F=0∧v.A=2∧1≤v.C∧1≤v.I∧v.R+v.Q≤4∧4≤v.R+v.U):w.A=v.V+2∧w.E=v.Q∧w.H+v.R+v.Q=5∧w.I+2=v.Q∧w.K=v.R+1∧w.B+w.C+w.F+w.M=0:=by exact JZ 0 2 7 [l,d,d,u,h,u,d,l,l,e] m
lemma v9{v w:CV}(m:N0 v w)(g:v.M+v.B+v.K+v.E+v.F=0∧v.A=2∧1≤v.C∧1≤v.I∧v.R+v.Q≤4∧4≤v.R+2*v.U∧v.R+v.U+v.V≤2):w.B=v.V+2∧w.E+4=v.R+v.Q+v.U∧w.I+2=v.Q∧w.K=v.R+1∧w.A+w.C+w.D+w.F+w.M=0:=by exact JZ 0 2 7 [l,d,d,u,h,d,l,l,e] m
lemma va{v w:CV}(m:N0 v w)(g:v.M+v.B+v.K+v.E+v.F=0∧v.A=2∧1≤v.C∧1≤v.I∧v.R+v.Q≤4∧v.R+v.U≤3∧3≤v.R+v.U+v.V):w.A+2=v.R+v.U+v.V∧w.B+v.R+v.U=4∧w.E+4=v.R+v.Q+v.U∧w.H+v.R+v.Q=5∧w.I+2=v.Q∧w.K=v.R+1∧w.C+w.D+w.F+w.M=0:=by exact JZ 0 2 7 [l,d,d,u,h,d,l,l,u,e] m
lemma vb{v w:CV}(m:N0 v w)(g:v.M+v.B+v.K+v.E+v.F=0∧v.A=2∧1≤v.C∧1≤v.I∧v.R+v.Q≤4∧4≤v.R+v.Q+v.U∧v.R+2*v.U≤3):w.A+v.U=v.V+2∧w.B=v.U∧w.E+4=v.R+v.Q+v.U∧w.H+v.R+v.Q=5∧w.I+2=v.Q∧w.K=v.R+1∧w.C+w.D+w.F+w.M=0:=by exact JZ 0 2 7 [l,d,d,u,h,d,l,l,d,e] m
lemma vc{v w:CV}(m:N0 v w)(g:v.B+v.C=0∧v.A=2∧v.M=1∧1≤v.D∧v.R≤3∧3≤v.Q∧4≤v.U∧4≤v.V):w.A=2∧w.B+4=v.V∧w.C=4∧w.E=3∧w.H=v.R∧w.K=v.R+1∧w.M=0:=by exact JZ 0 3 9 [l,d,u,u,d,u,d,u,d,e] m
lemma vd{v w:CV}(m:N0 v w)(g:v.B+v.C=0∧v.A=2∧v.M=1∧1≤v.D∧v.R≤3∧3≤v.Q∧v.U≤3∧4≤v.V):w.A=2∧w.B+4=v.V∧w.C=v.U∧w.D+v.U=4∧w.E+1=v.U∧w.H=v.R∧w.I+v.R=4∧w.K=v.R+1∧w.M=0:=by exact JZ 0 3 9 [l,d,u,u,d,d,u,u,d,e] m
lemma ve{v w:CV}(m:N0 v w)(g:v.B+v.C=0∧v.A=2∧v.M=1∧1≤v.D∧v.R≤3∧3≤v.R+v.Q∧v.Q≤2∧4≤v.U∧4≤v.V):w.A=2∧w.B+4=v.V∧w.C=4∧w.E=v.Q∧w.F+v.Q=3∧w.K=v.R+1∧w.M=0:=by exact JZ 0 3 9 [l,d,u,d,u,u,d,u,d,e] m
lemma vf{v w:CV}(m:N0 v w)(g:v.B+v.C=0∧v.A=2∧v.M=1∧1≤v.D∧v.R≤3∧3≤v.R+v.Q∧v.Q≤2∧4≤v.Q+v.U∧v.U≤3∧4≤v.V):w.A=2∧w.B+4=v.V∧w.C=v.U∧w.D+v.U=4∧w.E+4=v.Q+v.U∧w.F+v.Q=3∧w.H+3=v.R+v.Q∧w.I+v.R=4∧w.K=v.R+1∧w.M=0:=by exact JZ 0 3 9 [l,d,u,d,u,d,u,u,d,e] m
lemma vg{v w:CV}(m:N0 v w)(g:v.B+v.C+v.I=0∧v.A=2∧v.M=1∧1≤v.D∧v.R≤3∧3≤v.R+v.Q∧v.Q+v.U≤3∧4≤v.Q+v.V):w.A=2∧w.B+4=v.Q+v.V∧w.C=v.U∧w.E+v.Q+v.U=4∧w.F+1=v.U∧w.H+3=v.R+v.Q∧w.I+v.R=4∧w.K=v.R+1∧w.D+w.M=0:=by exact JZ 0 3 9 [l,d,u,d,d,u,h,u,d,e] m
lemma vh{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D=0∧v.A=2∧v.M=1∧1≤v.E∧v.R≤3∧4≤v.Q∧v.U≤2∧4≤v.V):w.A=2∧w.B+4=v.V∧w.C=v.U∧w.D+v.U=3∧w.E=v.U+1∧w.H=v.R∧w.I+v.R=4∧w.K=v.R+1∧w.M=0:=by exact JZ 0 4 9 [l,d,u,u,d,d,u,u,d,e] m
lemma vi{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D=0∧v.A=2∧v.M=1∧1≤v.E∧v.R≤3∧4≤v.R+v.Q∧v.Q≤3∧3≤v.Q+v.U∧v.U≤2∧4≤v.V):w.A=2∧w.B+4=v.V∧w.C=v.U∧w.D+v.U=3∧w.E+3=v.Q+v.U∧w.F+v.Q=4∧w.H+4=v.R+v.Q∧w.I+v.R=4∧w.K=v.R+1∧w.M=0:=by exact JZ 0 4 9 [l,d,u,d,u,d,u,u,d,e] m
lemma vj{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.I=0∧v.A=2∧v.M=1∧1≤v.E∧v.R≤3∧3≤v.R+v.Q+v.U∧v.Q+v.U≤2∧4≤v.Q+v.V):w.A=2∧w.B+4=v.Q+v.V∧w.C=v.U∧w.E+v.Q+v.U=3∧w.F+3=v.R+v.Q+v.U∧w.H+v.R+v.Q=4∧w.I=v.Q∧w.K=v.R+1∧w.D+w.M=0:=by exact JZ 0 4 9 [l,d,d,u,d,u,h,u,d,e] m
lemma vk{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=2∧1≤v.B∧1≤v.K∧5≤v.R∧v.R≤5∧v.R≤v.Q+1∧v.R≤v.U+1∧v.R≤v.V+1):w.A+3=v.R:=by exact JZ 0 1 8 [d,u,l,u,d,u,d,u,d,e] m
lemma vl{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=2∧1≤v.B∧1≤v.K∧v.R≤5∧v.R≤v.Q+1∧v.R≤v.U+1∧v.V+2≤v.R∧3≤v.V):w.A+2=v.V:=by exact JZ 0 1 8 [d,u,l,u,d,u,d,d,u,e] m
lemma vm{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=2∧1≤v.B∧1≤v.K∧5≤v.R∧v.R≤5∧v.R≤v.Q+1∧v.U+2≤v.R∧v.R≤v.V+1):w.A+3=v.R:=by exact JZ 0 1 8 [d,u,l,u,d,d,u,u,d,e] m
lemma vn{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=2∧1≤v.B∧1≤v.K∧v.R≤5∧v.R≤v.Q+1∧v.U+2≤v.R∧v.R≤v.U+v.V+1∧v.V+2≤v.R∧3≤v.V):w.A+2=v.V:=by exact JZ 0 1 8 [d,u,l,u,d,d,u,d,u,e] m
lemma vo{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=2∧1≤v.B∧1≤v.K∧5≤v.R∧v.R≤5∧v.R≤v.Q+1∧v.Q+1≤v.R∧v.Q≤v.U∧v.U≤v.Q∧v.U≤v.V):w.A+2=v.U:=by exact JZ 0 1 8 [d,u,l,u,l,u,l,u,d,e] m
lemma vp{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=2∧1≤v.B∧1≤v.K∧5≤v.R∧v.R≤v.Q+1∧v.Q≤v.U∧v.U≤2*v.V∧v.V≤2):w.B+2=v.U∧w.E=v.Q∧w.M=1∧w.A+w.D+w.F+w.I=0:=by exact JZ 0 1 8 [d,u,l,u,l,u,l,d,e] m
lemma vq{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=2∧1≤v.B∧1≤v.K∧v.R≤5∧v.Q+1≤v.R∧v.U≤v.Q∧v.V+1≤v.U∧3≤v.V):w.A+2=v.V:=by exact JZ 0 1 8 [d,u,l,u,l,u,l,d,u,e] m
lemma vr{v w:CV}(m:N0 v w)(g:v.M+v.D+v.H=0∧v.A=2∧1≤v.B∧1≤v.K∧v.R≤5∧v.R≤v.Q+1∧v.U+v.V+2≤v.R∧3≤v.U+v.V):w.A+2=v.U+v.V:=by exact JZ 0 1 8 [d,u,l,u,d,d,d,u,h,e] m
lemma vs{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=2∧1≤v.B∧1≤v.K∧5≤v.R∧v.R≤v.Q+1∧v.U+1≤v.Q∧v.Q≤v.U+v.V∧v.Q≤2*v.V∧v.V≤2):w.B+2=v.Q∧w.E=v.U∧w.M=1∧w.A+w.F+w.I=0:=by exact JZ 0 1 8 [d,u,l,u,l,d,u,d,e] m
lemma vt{v w:CV}(m:N0 v w)(g:v.M+v.D+v.H=0∧v.A=2∧1≤v.B∧1≤v.K∧v.R≤5∧v.Q+1≤v.R∧v.V+1≤v.Q∧3≤v.U+v.V):w.A+2=v.U+v.V:=by exact JZ 0 1 8 [d,u,l,u,l,l,d,u,h,e] m
lemma vu{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=2∧1≤v.B∧1≤v.K∧5≤v.R∧v.R≤5∧v.Q+2≤v.R∧v.R≤v.U+1∧v.U+1≤v.R∧v.U≤v.V):w.A+2=v.U:=by exact JZ 0 1 8 [d,u,l,d,u,u,l,u,d,e] m
lemma vv{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=2∧1≤v.B∧1≤v.K∧v.R≤5∧v.Q+2≤v.R∧v.U+1≤v.R∧v.V+1≤v.U∧3≤v.V):w.A+2=v.V:=by exact JZ 0 1 8 [d,u,l,d,u,u,l,d,u,e] m
lemma vw{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=2∧1≤v.B∧1≤v.K∧v.R≤5∧v.Q+2≤v.R∧v.R≤v.Q+v.U+1∧v.U+2≤v.R∧v.V+2≤v.R∧3≤v.V):w.A+2=v.V:=by exact JZ 0 1 8 [d,u,l,d,u,d,u,d,u,e] m
lemma vx{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=2∧1≤v.B∧1≤v.K∧v.R≤5∧v.Q+v.U+2≤v.R∧v.U+v.V+1≤v.R∧3≤v.V∧1≤v.U):w.A+2=v.V:=by exact JZ 0 1 8 [d,u,l,d,d,u,u,l,u,e] m
lemma vy{v w:CV}(m:N0 v w)(g:v.B+v.C=0∧v.A=2∧v.M=1∧1≤v.D∧3≤v.R+v.Q∧v.R+v.Q≤3∧v.R+v.Q+1≤v.U∧v.R+v.Q+1≤v.V):w.A+1=v.R+v.Q∧w.B+v.R+v.Q+1=v.V∧w.C=v.R+v.Q+1∧w.E=v.Q∧w.F=v.R∧w.K=v.R+1∧w.H+w.M=0:=by exact JZ 0 3 9 [l,d,u,l,u,u,d,u,d,e] m
lemma vz{v w:CV}(m:N0 v w)(g:v.B+v.C=0∧v.A=2∧v.M=1∧1≤v.D∧3≤v.R+v.Q∧v.R+v.Q≤3∧v.R+1≤v.U∧v.U≤v.R+v.Q∧v.R+v.Q+1≤v.V):w.A+1=v.R+v.Q∧w.B+v.R+v.Q+1=v.V∧w.C=v.U∧w.D+v.U=v.R+v.Q+1∧w.E+v.R+1=v.U∧w.F=v.R∧w.I+v.R=4∧w.K=v.R+1∧w.H+w.M=0:=by exact JZ 0 3 9 [l,d,u,l,u,d,u,u,d,e] m
lemma vA{v w:CV}(m:N0 v w)(g:v.B+v.C=0∧v.A=2∧v.M=1∧1≤v.D∧3≤v.R+v.Q∧v.R+v.Q≤3∧v.U≤v.R∧v.R+v.Q+1≤v.V):w.A+1=v.R+v.Q∧w.B+v.R+v.Q+1=v.V∧w.C=v.U∧w.D=v.Q∧w.E+v.U=v.R+1∧w.F+1=v.U∧w.I+v.R=4∧w.K=v.R+1∧w.H+w.M=0:=by exact JZ 0 3 9 [l,d,u,l,d,u,u,u,d,e] m
lemma vB{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D=0∧v.A=2∧v.M=1∧1≤v.E∧v.R+v.Q≤3∧3≤v.R+v.Q+v.U∧v.Q+v.U≤2∧4≤v.V):w.A=2∧w.B+4=v.V∧w.C=v.U∧w.D=v.Q∧w.E+v.Q+v.U=3∧w.F+3=v.R+v.Q+v.U∧w.H+v.R+v.Q=4∧w.I=v.Q∧w.K=v.R+1∧w.M=0:=by exact JZ 0 4 9 [l,d,d,u,d,u,u,u,d,e] m
lemma vC{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=2∧1≤v.B∧1≤v.K∧v.R≤4∧4≤v.Q∧4≤v.U∧v.V≤3∧3≤v.V):w.A+2=v.V:=by exact JZ 0 1 8 [d,d,u,u,d,u,d,d,u,e] m
lemma vD{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=2∧1≤v.B∧1≤v.K∧v.R≤4∧4≤v.Q∧v.U≤3∧4≤v.U+v.V∧v.V≤3∧3≤v.V):w.A+2=v.V:=by exact JZ 0 1 8 [d,d,u,u,d,d,u,d,u,e] m
lemma vE{v w:CV}(m:N0 v w)(g:v.M+v.D+v.H=0∧v.A=2∧1≤v.B∧1≤v.K∧v.R≤4∧4≤v.Q∧v.U+v.V≤3∧3≤v.U+v.V):w.A+2=v.U+v.V:=by exact JZ 0 1 8 [d,d,u,u,d,d,d,u,h,e] m
lemma vF{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=2∧1≤v.B∧1≤v.K∧v.R≤4∧4≤v.Q∧v.U+v.V≤3∧3≤v.U+v.V∧4≤2*v.V∧v.V≤2):w.B+2=v.U+v.V∧w.E=v.U∧w.M=1∧w.A=0:=by exact JZ 0 1 8 [d,d,u,u,d,d,d,u,e] m
lemma vG{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=2∧1≤v.B∧1≤v.K∧v.R≤4∧4≤v.Q∧v.U+v.V≤3∧4≤v.U+2*v.V∧2*v.V≤3):w.A+v.V=2:=by exact JZ 0 1 8 [d,d,u,u,d,d,d,u,d,e] m
lemma vH{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=2∧1≤v.B∧1≤v.K∧v.R≤4∧v.U+v.V+1≤v.Q∧3≤v.U+v.V∧v.Q≤2*v.V∧v.V≤2):w.B+2=v.U+v.V∧w.E=v.U∧w.M=1∧w.A+w.F=0:=by exact JZ 0 1 8 [d,d,u,u,l,d,d,u,e] m
lemma vI{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=2∧1≤v.B∧1≤v.K∧v.R≤4∧4≤v.Q∧v.Q≤4∧v.U+v.V+1≤v.Q∧v.Q≤v.U+2*v.V∧2*v.V+1≤v.Q):w.A+v.V+2=v.Q:=by exact JZ 0 1 8 [d,d,u,u,l,d,d,u,d,e] m
lemma vJ{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=2∧1≤v.B∧1≤v.K∧v.R≤4∧v.Q≤3∧4≤v.Q+v.U∧4≤v.U+v.V∧v.U≤v.V∧v.V≤2):w.B+2=v.U+v.V∧w.F+v.Q=4∧w.M=1∧w.A+w.C=0:=by exact JZ 0 1 8 [d,d,u,d,u,d,u,l,e] m
lemma vK{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=2∧1≤v.B∧1≤v.K∧v.R≤4∧4≤v.R+v.Q∧v.Q≤3∧4≤v.Q+v.U∧v.U≤3∧4≤v.U+v.V∧v.U+v.V≤4∧v.V+1≤v.U):w.A+2=v.U:=by exact JZ 0 1 8 [d,d,u,d,u,d,u,l,d,e] m
lemma vL{v w:CV}(m:N0 v w)(g:v.D+v.H=0∧v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧2≤v.Q∧v.Q≤2∧v.Q≤v.V):w.A+1=v.Q+v.U∧w.B+v.Q=v.V∧w.D=v.Q∧w.I+2=v.R∧w.M=1∧w.C+w.E+w.F=0:=by exact JZ 0 1 9 [d,u,d,u,l,l,u,h,d,e] m
lemma vM{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧v.Q≤1∧2≤v.Q+v.U∧v.Q+v.U≤2∧v.Q+v.U≤v.V):w.A+1=v.Q+v.U∧w.B+v.Q+v.U=v.V∧w.C=v.U∧w.D=v.Q∧w.F+v.Q=2∧w.H=v.Q∧w.I+2=v.R∧w.M=1∧w.E=0:=by exact JZ 0 1 9 [d,u,d,d,u,l,u,u,d,e] m
lemma vN{v w:CV}(m:N0 v w)(g:v.C+v.I+v.E+v.F=0∧v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧2≤v.U):w.A=v.Q+v.V+1:=by exact JZ 0 1 9 [d,u,d,l,u,h,d,l,l,e] m
lemma vO{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧2≤v.R∧v.Q≤1∧2≤v.Q+v.U∧v.Q+v.U≤2∧v.Q+v.U≤v.V∧v.V≤v.Q+v.U):w.A+1=v.V∧w.C=v.U∧w.D=v.Q∧w.F+v.Q=2∧w.H=v.Q∧w.I+2=v.R∧w.K=2∧w.M=1∧w.B+w.E=0:=by exact JZ 0 1 9 [d,u,d,d,u,l,u,u,l,e] m
lemma vP{v w:CV}(m:N0 v w)(g:v.B=0∧v.A=1∧v.M=1∧1≤v.C∧1≤v.R∧v.Q≤2∧v.U≤v.Q∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.E=v.Q∧w.K=3∧w.A+w.D+w.F+w.M=0:=by exact JZ 0 2 9 [l,u,d,u,l,u,l,d,e] m
lemma vQ{v w:CV}(m:N0 v w)(g:v.B+v.C+v.K=0∧v.A=2∧v.M=1∧1≤v.D∧v.R+v.Q≤2∧4≤v.R+v.U∧4≤v.R+v.V∧v.R+v.V≤4):w.A+2=v.R+v.V∧w.C+v.R=4∧w.E=v.Q∧w.H+v.R+v.Q=3∧w.K=v.R+1∧w.B+w.F+w.M=0:=by exact JZ 0 3 9 [l,d,d,u,h,u,d,u,l,e] m
lemma vR{v w:CV}(m:N0 v w)(g:v.B+v.C+v.K=0∧v.A=2∧v.M=1∧1≤v.D∧v.R+v.Q≤2∧4≤v.R+v.Q+v.U∧v.R+v.U≤3∧4≤v.R+v.V∧v.R+v.V≤4):w.A+2=v.R+v.V∧w.C=v.U∧w.D+v.R+v.U=4∧w.E+4=v.R+v.Q+v.U∧w.H+v.R+v.Q=3∧w.I=v.Q+1∧w.K=v.R+1∧w.B+w.F+w.M=0:=by exact JZ 0 3 9 [l,d,d,u,h,d,u,u,l,e] m
lemma vS{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.K=0∧v.A=2∧v.M=1∧1≤v.E∧3≤v.R+v.Q+v.U∧v.R+v.Q+v.U≤3∧v.Q+v.U+1≤v.V∧v.V≤v.Q+v.U+1):w.A+2=v.R+v.V∧w.C=v.U∧w.D=v.Q∧w.H+v.R+v.Q=4∧w.I=v.Q∧w.K=v.R+1∧w.B+w.E+w.F+w.M=0:=by exact JZ 0 4 9 [l,d,d,u,h,l,u,u,l,e] m
lemma vT{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=2∧1≤v.C∧1≤v.K∧v.R≤3∧4≤v.Q∧4≤v.U∧4≤2*v.V∧v.V≤2):w.B=2∧w.E=4∧w.K=v.R∧w.A+w.M=0:=by exact JZ 0 2 8 [l,d,u,u,d,u,d,d,e] m
lemma vU{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=2∧1≤v.C∧1≤v.K∧v.R≤3∧4≤v.Q∧v.U≤3∧4≤v.U+v.V∧4≤2*v.V∧v.V≤2):w.B=2∧w.E=v.U∧w.K=v.R∧w.A+w.M=0:=by exact JZ 0 2 8 [l,d,u,u,d,d,u,d,e] m
lemma vV{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=2∧1≤v.C∧1≤v.K∧v.R≤3∧4≤v.Q∧v.U+v.V≤3∧3≤v.U+v.V∧4≤2*v.V∧v.V≤2):w.B+2=v.U+v.V∧w.E=v.U∧w.K=v.R∧w.A+w.M=0:=by exact JZ 0 2 8 [l,d,u,u,d,d,d,u,e] m
lemma vW{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=2∧1≤v.C∧1≤v.K∧v.R≤3∧4≤v.Q∧v.U≤3∧4≤v.U+2*v.V∧3≤v.U+v.V∧v.U+2*v.V≤4):w.A+2=v.U+v.V:=by exact JZ 0 2 8 [l,d,u,u,d,d,d,u,l,e] m
lemma vX{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=2∧1≤v.C∧1≤v.K∧v.R≤3∧4≤v.Q∧v.U+2*v.V≤3∧3≤v.U+v.V):w.A+2=v.U+v.V:=by exact JZ 0 2 8 [l,d,u,u,d,d,d,d,u,e] m
lemma vY{v w:CV}(m:N0 v w)(g:v.M+v.B+v.E+v.F=0∧v.A=2∧1≤v.C∧1≤v.K∧4≤v.R+v.Q∧v.R+v.Q≤4∧v.R+v.Q≤v.U∧v.U≤v.R+v.Q):w.A+2=v.U+v.V:=by exact JZ 0 2 8 [l,d,u,l,u,u,l,l,l,e] m
lemma vZ{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧v.R≤1∧2≤v.Q∧v.Q≤2∧v.U+1≤v.Q∧v.Q≤v.V):w.A+1=v.Q∧w.B+v.Q=v.V∧w.C=v.U∧w.D+v.U=v.Q∧w.E=v.U∧w.H=v.R∧w.I+v.R=2∧w.K=v.R∧w.M=1∧w.F=0:=by exact JZ 0 1 9 [d,d,u,u,l,d,u,u,d,e] m
lemma xa{v w:CV}(m:N0 v w)(g:v.A=1∧v.M=1∧1≤v.B∧v.R≤2∧v.Q≤v.R∧v.U≤v.Q∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.E=v.Q∧w.M=1∧w.A+w.D+w.F+w.I=0:=by exact JZ 0 1 9 [d,u,l,u,l,u,l,d,e] m
lemma xb{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C=0∧v.A=2∧1≤v.D∧v.R≤1∧v.Q≤1∧v.R+3≤v.U∧v.V≤v.R+2∧3≤v.V):w.A+2=v.V∧w.B+v.V=v.R+3∧w.C=v.V∧w.E=v.Q∧w.F=v.R∧w.I=v.Q+2∧w.K+w.M=0:=by exact JZ 0 3 8 [l,l,d,u,u,u,d,d,u,e] m
lemma xc{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C=0∧v.A=2∧1≤v.D∧v.R≤1∧v.Q≤1∧v.R+3≤v.Q+v.U∧v.U≤v.R+2∧v.V≤v.R+2∧3≤v.V):w.A+2=v.V∧w.B+v.V=v.R+3∧w.D+v.U=v.R+3∧w.E+v.R+3=v.Q+v.U∧w.F=v.R∧w.H+v.Q=2∧w.I=v.Q+2∧w.K+w.M=0:=by exact JZ 0 3 8 [l,l,d,u,u,d,u,d,u,e] m
lemma xd{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D=0∧v.A=2∧1≤v.E∧v.R≤1∧v.Q≤2∧v.Q+v.U≤v.R+2∧v.V≤v.Q+v.U∧3≤v.V):w.A+2=v.V∧w.B+v.V=v.Q+v.U+1∧w.C+v.Q+1=v.V∧w.F=v.R∧w.H+v.Q=3∧w.I=v.Q+1∧w.E+w.K+w.M=0:=by exact JZ 0 4 8 [l,l,d,u,u,l,u,d,u,e] m
lemma xe{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.B∧1≤v.I∧v.R≤1∧v.R+2≤v.Q∧v.R+1≤v.U∧v.R+1≤v.V∧v.V≤v.R+1):w.A+1=v.V:=by exact JZ 0 1 7 [d,l,u,u,d,u,d,u,l,e] m
lemma xf{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.B∧1≤v.I∧v.R≤1∧v.R+2≤v.Q∧v.U≤v.R∧v.R+1≤v.V∧v.V≤v.R+1):w.A+1=v.V:=by exact JZ 0 1 7 [d,l,u,u,d,d,u,u,l,e] m
lemma xg{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.I∧v.R≤1∧v.R+2≤v.Q∧v.U≤v.R+1∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.E=v.R+2∧w.M=1∧w.A+w.D+w.K=0:=by exact JZ 0 1 7 [d,l,u,u,d,u,l,d,e] m
lemma xh{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=1∧1≤v.I∧v.R≤1∧v.Q≤v.R+2∧v.Q≤v.U+1∧v.V+2≤v.Q∧v.Q≤2*v.V+1):w.B+2=v.Q∧w.E=v.Q∧w.M=1∧w.A+w.F+w.K=0:=by exact JZ 0 1 7 [d,l,u,u,l,u,d,d,e] m
lemma xi{v w:CV}(m:N0 v w)(g:v.M=0∧v.A=1∧1≤v.B∧1≤v.K∧v.R≤2∧v.Q+1≤v.R∧v.R≤v.U∧v.U≤v.R∧v.U≤v.V∧v.V≤v.U):w.A+1=v.V∧w.C=v.U∧w.E=v.Q∧w.F+v.Q=v.R∧w.H=v.Q∧w.M=1∧w.B+w.D+w.K=0:=by exact JZ 0 1 8 [d,l,u,d,u,u,l,u,l,e] m
abbrev R890(v w:CV):Prop:=w.A+2=v.R+v.Q+v.V∧w.E=v.Q∧w.F=v.R∧w.I=1∧w.M=1∧w.B+w.C+w.H+w.K=0
lemma xj{v w:CV}(m:N0 v w)(g:v.M+v.K+v.E+v.F=0∧v.A=1∧1≤v.B∧1≤v.I∧v.R≤1∧2≤v.Q∧v.Q≤2∧v.R+v.Q≤v.U+1):R890 v w:=by unfold R890;exact JZ 0 1 7 [d,l,u,l,u,u,d,l,l,e] m
lemma xk{v w:CV}(m:N0 v w)(g:v.M+v.K+v.E+v.F=0∧v.A=1∧1≤v.I∧v.R≤1∧v.Q≤2∧v.U+2≤v.R+v.Q∧v.R+v.Q≤2*v.U+1):w.B+2=v.R+v.Q+v.V∧w.E+v.R=v.U+1∧w.I=1∧w.M=1∧w.A+w.C+w.D+w.H+w.K=0:=by exact JZ 0 1 7 [d,l,u,l,u,d,l,l,e] m
lemma xl{v w:CV}(m:N0 v w)(g:v.M+v.K+v.D+v.H=0∧v.A=2∧1≤v.I∧4≤v.R∧v.Q+v.U≤3∧4≤v.Q+v.U+2*v.V∧v.Q+v.U+2*v.V≤4):w.A+2=v.Q+v.U+v.V∧w.D+v.Q+v.U+v.V=4∧w.E=v.V∧w.F=v.U+1∧w.H+1=v.Q∧w.K=3∧w.M=1∧w.B+w.C=0:=by exact JZ 0 1 7 [d,u,d,d,d,d,u,l,l,e] m
lemma xm{v w:CV}(m:N0 v w)(g:v.M+v.K=0∧v.A=2∧1≤v.I∧v.R≤3∧5≤v.R+v.Q∧v.R+v.Q≤5∧v.U+v.V+2≤v.R∧v.R≤v.U+2*v.V+1):w.A+2=v.Q+v.U+v.V∧w.D+v.U+v.V+1=v.R∧w.E=v.V∧w.F=v.U+1∧w.I+v.R=4∧w.K+1=v.R∧w.M=1∧w.B+w.C+w.H=0:=by exact JZ 0 1 7 [d,d,u,l,d,d,u,l,l,e] m
lemma xn{v w:CV}(m:N0 v w)(g:v.M+v.K+v.D+v.H=0∧v.A=2∧1≤v.B∧1≤v.I∧v.R+v.Q≤4∧4≤v.R+v.Q+v.U∧v.R≤2*v.V∧2*v.V≤v.R):w.A+2=v.Q+v.U+v.V∧w.D+v.V=v.R∧w.E=v.V∧w.H+v.R+v.Q=5∧w.I+1=v.Q∧w.K+1=v.R∧w.M=1∧w.B+w.C+w.F=0:=by exact JZ 0 1 7 [d,d,d,u,l,d,u,l,l,e] m
lemma xo{v w:CV}(m:N0 v w)(g:v.M+v.K+v.D+v.H=0∧v.A=2∧1≤v.B∧1≤v.I∧4≤v.R+v.Q+v.U+v.V∧v.R+v.Q+v.U+v.V≤4∧v.R≤v.V∧v.V≤v.R):w.A+2=v.Q+v.U+v.V∧w.D=v.R∧w.F+v.R+v.Q+v.U=4∧w.H=v.U+1∧w.I+1=v.Q∧w.K+1=v.R∧w.M=1∧w.B+w.C+w.E=0:=by exact JZ 0 1 7 [d,d,d,d,u,l,u,l,l,e] m
lemma xp{v w:CV}(m:N0 v w)(g:v.M+v.B+v.K=0∧v.A=2∧1≤v.C∧1≤v.I∧v.Q≤2∧v.R+v.U+v.V≤1∧2≤v.R+v.U+2*v.V):w.A+2=v.R+v.Q+v.U+v.V∧w.E+v.R+v.U+v.V=2∧w.F=v.V∧w.H=v.U+1∧w.K=v.R+1∧w.B+w.C+w.D+w.I+w.M=0:=by exact JZ 0 2 7 [l,d,l,d,d,u,h,l,l,e] m
lemma xq{v w:CV}(m:N0 v w)(g:v.B+v.C=0∧v.A=1∧v.M=1∧1≤v.D∧2≤v.R∧1≤v.Q∧2≤v.U∧v.U≤2∧v.U≤v.V∧v.V≤v.U):w.A+1=v.V∧w.C=v.U∧w.E=1∧w.H=2∧w.K=3∧w.B+w.D+w.M=0:=by exact JZ 0 3 9 [l,u,d,u,d,u,l,u,l,e] m
lemma xr{v w:CV}(m:N0 v w)(g:v.B+v.C+v.I=0∧v.A=1∧v.M=1∧1≤v.D∧2≤v.R∧2≤v.Q+v.U∧v.Q+v.U≤2∧v.U≤v.V∧v.V≤v.U):w.A+1=v.Q+v.V∧w.C=v.U∧w.F+v.Q=1∧w.H=v.Q+1∧w.K=3∧w.B+w.D+w.E+w.M=0:=by exact JZ 0 3 9 [l,u,d,d,u,h,l,u,l,e] m
lemma xt{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧2≤v.R∧2≤v.Q∧v.U≤2∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.E=2∧w.K=2∧w.A+w.D+w.M=0:=by exact JZ 0 2 8 [l,u,d,u,d,u,l,d,e] m
lemma xu{v w:CV}(m:N0 v w)(g:v.M+v.B=0∧v.A=1∧1≤v.C∧2≤v.R∧2≤v.Q∧v.U≤1∧2≤v.U+v.V∧v.V≤1):w.B+1=v.U+v.V∧w.E=v.U∧w.K=2∧w.A+w.C+w.M=0:=by exact JZ 0 2 8 [l,u,d,u,d,d,u,l,e] m
lemma xv{v w:CV}(m:N0 v w)(g:v.B+v.C=0∧v.A=1∧v.M=1∧1≤v.D∧2≤v.R∧v.R≤2∧v.R≤v.Q+1∧v.Q+1≤v.R∧v.U≤1∧v.Q+v.U≤v.V∧v.V≤v.Q+v.U):w.A+1=v.V∧w.C=v.U∧w.H=v.R∧w.K=3∧w.B+w.E+w.F+w.I+w.M=0:=by exact JZ 0 3 9 [l,u,l,u,l,l,u,u,l,e] m
lemma xw{v w:CV}(m:N0 v w)(g:v.M+v.B+v.E+v.F=0∧v.A=1∧1≤v.C∧2≤v.R∧v.Q≤1∧2≤v.U):w.A=v.V+1:=by exact JZ 0 2 8 [l,u,d,d,u,u,d,l,l,e] m
lemma xx{v w:CV}(m:N0 v w)(g:v.B+v.C=0∧v.A=1∧v.M=1∧1≤v.D∧v.R≤1∧v.Q≤1∧v.U≤v.Q+1∧v.V+1≤v.U∧v.U≤2*v.V):w.B+1=v.U∧w.C=v.V∧w.E=v.Q∧w.K=v.R+1∧w.A+w.D+w.F+w.M=0:=by exact JZ 0 3 9 [l,d,u,u,l,u,l,d,e] m
lemma xy{v w:CV}(m:N0 v w)(g:v.M+v.K+v.D+v.H=0∧v.A=1∧1≤v.B∧1≤v.I∧v.R≤1∧v.Q≤1∧v.R≤v.V∧v.V≤v.R):w.C+1=v.Q+v.U+v.V∧w.E=v.R∧w.H=1∧w.M=1∧w.A+w.B+w.D+w.F+w.I+w.K=0:=by exact JZ 0 1 7 [d,l,l,u,l,u,l,e] m
lemma xz{v w:CV}(m:N0 v w)(g:v.A+v.B+v.K=0∧v.M=1∧1≤v.C∧v.Q≤v.R+1∧1≤v.R+v.V):w.B=v.R+v.V∧w.D=v.U∧w.H=v.Q∧w.K=1∧w.A+w.C+w.E+w.F+w.I+w.M=0:=by exact JZ 0 2 9 [l,u,h,u,l,l,u,l,e] m
lemma xA{v w:CV}(m:N0 v w)(g:v.M+v.I+v.K+v.C=0∧v.A=2∧1≤v.H∧4≤v.R∧v.U≤1∧2*v.V≤2∧3≤v.U+2*v.V):w.C+v.V=v.Q+v.U+1∧w.D=v.V∧w.E=v.V+1∧w.K=3∧w.M=1∧w.A+w.B+w.F+w.H=0:=by exact JZ 0 1 6 [d,u,d,l,l,d,d,e] m
lemma xB{v w:CV}(m:N0 v w)(g:v.M+v.I+v.K+v.C=0∧v.A=2∧1≤v.H∧v.R≤3∧v.U≤1∧3≤v.R+v.V∧2*v.V≤2∧3≤v.U+2*v.V):w.C+v.V=v.Q+v.U+1∧w.D=v.V∧w.F+v.R=4∧w.K+1=v.R∧w.M=1∧w.A+w.B+w.H+w.I=0:=by exact JZ 0 1 6 [d,d,l,l,u,d,d,e] m
lemma xC{v w:CV}(m:N0 v w)(g:v.M+v.I+v.K+v.C=0∧v.A=2∧1≤v.B∧1≤v.H∧v.U≤1∧v.R+v.V≤2∧3≤v.R+2*v.V):w.C+2=v.R+v.Q+v.U+v.V∧w.E+v.R+v.V=3∧w.K+1=v.R∧w.M=1∧w.A+w.B+w.D+w.H+w.I=0:=by exact JZ 0 1 6 [d,d,l,l,d,u,l,e] m
lemma xD{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D+v.E+v.I+v.K=0∧v.A=2∧1≤v.F∧1≤v.H∧v.U≤1∧v.V≤1):w.D=v.R+v.Q+v.U∧w.F=v.V+2∧w.A+w.B+w.C+w.E+w.H+w.I+w.K+w.M=0:=by exact JZ 0 5 6 [l,l,l,l,d,l,e] m
lemma xE{v w:CV}(m:N0 v w)(g:v.M+v.F+v.H+v.I+v.K+v.C+v.D=0∧v.A=1∧1≤v.E∧v.R≤2∧v.V+1≤v.R):w.C+1=v.R+v.Q+v.U∧w.E=v.V∧w.M=1∧w.A+w.B+w.D+w.F+w.H+w.I=0:=by exact JZ 0 1 4 [d,u,l,l,l,d,l,e] m
lemma xF{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D+v.I+v.K=0∧v.A=1∧1≤v.E∧1≤v.H∧v.U+v.V≤2):w.B+1=v.R+v.Q+v.U+v.V∧w.F+v.U=2∧w.H=v.U∧w.A+w.C+w.D+w.E+w.I+w.K+w.M=0:=by exact JZ 0 4 6 [l,l,l,d,u,h,h,l,e] m
lemma xG{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.I+v.K=0∧1≤v.D∧1≤v.H∧v.U≤2∧v.R+v.Q+v.V≤0):w.C+1=v.R+v.U+v.V∧w.E=v.Q+1∧w.A+w.B+w.D+w.F+w.H+w.I+w.K+w.M=0:=by exact JZ 0 3 6 [h,h,h,l,l,d,l,e] m
lemma xH{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.F+v.H+v.I+v.K+v.D=0∧1≤v.C∧1≤v.E∧v.Q≤v.R+1∧v.R+v.V≤1):w.C=v.R+v.U+v.V∧w.H=v.Q∧w.A+w.B+w.D+w.E+w.F+w.I+w.K+w.M=0:=by exact JZ 0 2 4 [h,h,l,u,l,l,l,e] m
abbrev R914(v w:CV):Prop:=2≤v.R∧w.A=v.V+1∧w.D+3=v.U∧w.E=v.Q+1∧w.F+v.Q=2∧w.H=v.Q∧w.I+2=v.R∧w.K=1∧w.M=1∧w.B+w.C=0
lemma xI{v w:CV}(m:N0 v w)(g:v.M+v.E+v.F+v.H+v.I+v.K=0∧v.A=1∧2≤v.R∧v.Q≤1∧3≤v.U):R914 v w:=by exact ⟨g.2.2.1,JZ 0 1 3 [d,u,d,d,u,u,d,l,l,e] m⟩
lemma xJ{v w:CV}(m:N0 v w)(g:v.M+v.E+v.F+v.H+v.I+v.K=0∧v.A=1∧2≤v.R∧v.Q≤1∧v.U≤2∧4≤2*v.U):w.B=v.V+1∧w.E+2=v.Q+v.U∧w.F+v.Q=2∧w.H=v.Q∧w.I+2=v.R∧w.M=1∧w.A+w.C+w.D=0:=by exact JZ 0 1 3 [d,u,d,d,u,d,l,l,e] m
abbrev R916(v w:CV):Prop:=2≤v.Q+v.U∧2*v.U≤3∧w.A+v.U=v.V+2∧w.B+1=v.U∧w.E+2=v.Q+v.U∧w.F+v.Q=2∧w.H=v.Q∧w.I+2=v.R∧w.K=1∧w.M=1∧w.C+w.D=0
lemma xK{v w:CV}(m:N0 v w)(g:v.M+v.E+v.F+v.H+v.I+v.K=0∧v.A=1∧2≤v.R∧v.Q≤1∧2≤v.Q+v.U∧2*v.U≤3):R916 v w:=by exact ⟨g.2.2.2.2.1,g.2.2.2.2.2,JZ 0 1 3 [d,u,d,d,u,d,l,l,d,e] m⟩
abbrev R917(v w:CV):Prop:=1≤v.B∧v.R≤1∧v.R+v.Q+1≤v.U∧w.A+1=v.R+v.Q+v.V∧w.D+v.R+v.Q+1=v.U∧w.E=v.Q+1∧w.F=v.R∧w.I+v.R=2∧w.K+1=v.R∧w.M=1∧w.B+w.C+w.H=0
lemma xL{v w:CV}(m:N0 v w)(g:v.M+v.E+v.F+v.H+v.I+v.K=0∧v.A=1∧1≤v.B∧v.R≤1∧2≤v.R+v.Q∧v.R+v.Q≤2∧v.R+v.Q+1≤v.U):R917 v w:=by exact ⟨g.2.2.1,g.2.2.2.1,g.2.2.2.2.2.2,JZ 0 1 3 [d,d,u,l,u,u,d,l,l,e] m⟩
lemma xM{v w:CV}(m:N0 v w)(g:v.M+v.E+v.F+v.H+v.I+v.K=0∧v.A=1∧1≤v.B∧v.R≤1∧v.R+v.Q≤2∧v.U≤v.R+v.Q∧v.R+v.Q+2≤2*v.U):w.B+1=v.R+v.Q+v.V∧w.E+v.R=v.U∧w.F=v.R∧w.I+v.R=2∧w.M=1∧w.A+w.C+w.D+w.H=0:=by exact JZ 0 1 3 [d,d,u,l,u,d,l,l,e] m
lemma xN{v w:CV}(m:N0 v w)(g:v.M+v.E+v.F+v.H+v.I+v.K=0∧v.A=1∧1≤v.B∧1≤v.D∧v.R≤1∧2≤v.R+v.Q∧v.R+v.Q≤2∧2*v.U≤v.R+v.Q+1):w.A+v.U=v.R+v.Q+v.V∧w.B+1=v.U∧w.E+v.R=v.U∧w.F=v.R∧w.I+v.R=2∧w.K+1=v.R∧w.M=1∧w.C+w.D+w.H=0:=by exact JZ 0 1 3 [d,d,u,l,u,d,l,l,d,e] m
abbrev R920(v w:CV):Prop:=v.M+v.D+v.E+v.F+v.H+v.I+v.K=0∧w.A=v.U+v.V+1∧w.H=v.Q∧w.I+2=v.R∧w.K=1∧w.M=1∧w.B+w.C+w.D+w.E+w.F=0
lemma xO{v w:CV}(m:N0 v w)(g:v.M+v.D+v.E+v.F+v.H+v.I+v.K=0∧v.A=1∧1≤v.C∧2≤v.R∧v.Q≤1):R920 v w:=by exact ⟨g.1,JZ 0 1 2 [d,u,d,d,l,l,l,l,l,e] m⟩
lemma xP{v w:CV}(m:N0 v w)(g:v.M+v.D+v.E+v.F+v.H+v.I+v.K=0∧v.A=1∧1≤v.B∧1≤v.C∧v.R+v.Q≤2):w.A+1=v.R+v.Q+v.U+v.V∧w.I+v.R=2∧w.K+1=v.R∧w.M=1∧w.B+w.C+w.D+w.E+w.F+w.H=0:=by exact JZ 0 1 2 [d,d,u,l,l,l,l,l,l,e] m
abbrev R922(v w:CV):Prop:=v.M+v.B+v.E+v.F+v.H+v.I+v.K=0∧w.A=v.Q+v.V∧w.E=v.Q+1∧w.H+v.R=1∧w.K=v.R+1∧w.B+w.C+w.F+w.I+w.M=0
lemma xQ{v w:CV}(m:N0 v w)(g:v.M+v.B+v.E+v.F+v.H+v.I+v.K=0∧v.A=1∧1≤v.C∧v.Q≤1∧v.Q+2≤v.R+v.U):R922 v w:=by exact ⟨g.1,JZ 0 2 3 [l,d,l,u,h,u,d,l,l,e] m⟩
lemma xR{v w:CV}(m:N0 v w)(g:v.M+v.B+v.E+v.F+v.H+v.I+v.K=0∧v.A=1∧v.Q≤1∧v.R+v.U≤v.Q+1∧v.Q+3≤v.R+2*v.U):w.B=v.Q+v.V∧w.E+1=v.R+v.U∧w.H+v.R=1∧w.K=v.R+1∧w.A+w.C+w.D+w.F+w.I+w.M=0:=by exact JZ 0 2 3 [l,d,l,u,h,d,l,l,e] m
lemma xS{v w:CV}(m:N0 v w)(g:v.M+v.B+v.E+v.F+v.H+v.I+v.K=0∧v.A=1∧1≤v.C∧1≤v.D∧v.Q≤1∧v.R+2*v.U≤v.Q+2):w.A+v.U=v.Q+v.V+1∧w.B+1=v.U∧w.E+1=v.R+v.U∧w.H+v.R=1∧w.K=v.R+1∧w.C+w.D+w.F+w.I+w.M=0:=by exact JZ 0 2 3 [l,d,l,u,h,d,l,l,d,e] m
lemma xT{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.E=0∧v.A=1∧v.M=1∧v.R≤1∧2≤v.Q∧v.U≤1∧2≤v.U+v.V∧v.V≤1):w.C+1=v.U+v.V∧w.E=v.U∧w.K=v.R+1∧w.A+w.B+w.M=0:=by exact JZ 0 5 9 [l,d,u,u,d,d,u,e] m
lemma xU{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.E=0∧v.A=1∧v.M=1∧1≤v.F∧v.R≤1∧2≤v.R+v.Q∧v.Q≤1∧2≤v.Q+v.U∧v.Q+v.U≤2∧v.V≤1):w.C+1=v.U+v.V∧w.D=v.Q∧w.F+v.Q=2∧w.H+2=v.R+v.Q∧w.K=v.R+1∧w.A+w.B+w.E+w.M=0:=by exact JZ 0 5 9 [l,d,u,d,u,l,u,e] m
lemma xV{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.E+v.I=0∧v.A=1∧v.M=1∧1≤v.F∧v.R≤1∧2≤v.R+v.Q+v.U∧v.R+v.Q+v.U≤2∧v.Q+v.V≤1):w.C+1=v.Q+v.U+v.V∧w.E=v.R∧w.I=v.Q∧w.K=v.R+1∧w.A+w.B+w.D+w.F+w.M=0:=by exact JZ 0 5 9 [l,d,d,u,l,u,h,e] m
lemma xW{v w:CV}(m:N0 v w)(g:v.B+v.C+v.D+v.E+v.H+v.K=0∧v.A=1∧v.M=1∧v.R+v.Q≤1∧2≤v.R+v.Q+v.U+v.V∧v.R+v.U+v.V≤1):w.D+1=v.R+v.Q+v.U+v.V∧w.F+v.R+v.Q=2∧w.K=v.R+1∧w.A+w.B+w.C+w.E+w.H+w.M=0:=by exact JZ 0 5 9 [l,d,d,l,u,h,e] m
lemma xX{v w:CV}(m:N0 v w)(g:v.M+v.B+v.C+v.D+v.E+v.F+v.I=0∧v.A=1∧1≤v.H∧1≤v.K∧v.R≤1∧v.Q+v.U≤1):w.D+1=v.R+v.Q+v.U+v.V∧w.H+v.Q=1∧w.I=v.Q+1∧w.A+w.B+w.C+w.E+w.F+w.K+w.M=0:=by exact JZ 0 6 8 [l,l,d,u,l,l,e] m
lemma xY{v w:CV}(m:N0 v w)(g:v.A+v.M+v.D+v.E+v.F+v.H+v.I+v.K=0∧1≤v.B∧1≤v.C∧v.Q+v.U+v.V≤1:=by omega):w.H=v.Q+v.U+v.V∧w.I+1=v.R∧w.K=1∧w.A+w.B+w.C+w.D+w.E+w.F+w.M=0:=by exact JZ 0 1 2 [h,d,d,e] m
lemma xZ{v w:CV}(m:N0 v w)(g:v.A+v.M+v.D+v.E+v.F+v.H+v.I+v.K=0∧1≤v.B∧2≤v.Q+v.U+v.V:=by omega):w.F+1=v.Q+v.U+v.V∧w.H=1∧w.I+1=v.R∧w.K=1∧w.A+w.B+w.C+w.D+w.E+w.M=0:=by exact JZ 0 1 2 [h,d,d,u,e] m
lemma y0{v w:CV}(m:N0 v w)(g:v.A+v.M+v.E+v.F+v.H+v.I+v.K=0∧1≤v.B∧1≤v.D∧v.R≤1∧v.U+v.V≤1:=by omega):w.E=v.U+v.V∧w.F=v.Q∧w.K=v.R∧w.A+w.B+w.C+w.D+w.H+w.I+w.M=0:=by exact JZ 0 1 3 [h,u,l,l,d,e] m
lemma y1{v w:CV}(m:N0 v w)(g:v.A+v.M+v.E+v.F+v.H+v.I+v.K=0∧1≤v.B∧v.R≤1∧2≤v.U+v.V:=by omega):w.D+1=v.U+v.V∧w.E=1∧w.F=v.Q∧w.K=v.R∧w.A+w.B+w.C+w.H+w.I+w.M=0:=by exact JZ 0 1 3 [h,u,l,l,d,u,e] m
lemma y2{v w:CV}(m:N0 v w)(g:v.A+v.M+v.E+v.F+v.H+v.I+v.K=0∧1≤v.D∧2≤v.R∧v.U+v.V≤1:=by omega):w.E=v.U+v.V∧w.F=v.Q∧w.I+1=v.R∧w.K=1∧w.A+w.B+w.C+w.D+w.H+w.M=0:=by exact JZ 0 1 3 [h,d,u,l,d,e] m
lemma y3{v w:CV}(m:N0 v w)(g:v.A+v.M+v.E+v.F+v.H+v.I+v.K=0∧2≤v.R∧2≤v.U+v.V:=by omega):w.D+1=v.U+v.V∧w.E=1∧w.F=v.Q∧w.I+1=v.R∧w.K=1∧w.A+w.B+w.C+w.H+w.M=0:=by exact JZ 0 1 3 [h,d,u,l,d,u,e] m
lemma y4{v w:CV}(m:N0 v w)(g:v.A+v.M+v.F+v.H+v.I+v.K=0∧1≤v.B∧v.R≤1∧2≤v.V:=by omega):w.B+1=v.V∧w.C=1∧w.D=v.U∧w.F=v.Q∧w.K=v.R∧w.A+w.E+w.H+w.I+w.M=0:=by exact JZ 0 1 4 [h,u,l,l,u,l,d,u,e] m
lemma y5{v w:CV}(m:N0 v w)(g:v.A+v.M+v.F+v.H+v.I+v.K=0∧2≤v.R∧2≤v.V:=by omega):w.B+1=v.V∧w.C=1∧w.D=v.U∧w.F=v.Q∧w.I+1=v.R∧w.K=1∧w.A+w.E+w.H+w.M=0:=by exact JZ 0 1 4 [h,d,u,l,u,l,d,u,e] m
lemma y6{v w:CV}(m:N0 v w)(g:v.A+v.M=0∧1≤v.B∧1≤v.K∧v.Q+v.U+v.V≤0:=by omega):w.H=v.Q+v.U+v.V+1∧w.I+2=v.R∧w.K=1∧w.A+w.B+w.C+w.D+w.E+w.F+w.M=0:=by exact JZ 0 1 8 [h,d,d,e] m
lemma y7{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.D+v.E+v.F+v.H+v.I+v.K=0∧1≤v.C∧v.Q+v.U+v.V≤1:=by omega):w.I=v.R+v.Q+v.U+v.V∧w.A+w.B+w.C+w.D+w.E+w.F+w.H+w.K+w.M=0:=by exact JZ 0 2 2 [h,l,e] m
lemma y8{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.D+v.E+v.F+v.H+v.I+v.K=0∧2≤v.Q+v.U+v.V:=by omega):w.F+1=v.Q+v.U+v.V∧w.I=v.R+1∧w.A+w.B+w.C+w.D+w.E+w.H+w.K+w.M=0:=by exact JZ 0 2 2 [h,l,u,l,e] m
lemma y9{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.E+v.F+v.H+v.I+v.K=0∧1≤v.C∧1≤v.D∧v.R+v.U+v.V≤1:=by omega):w.E=v.U+v.V∧w.F+1=v.Q∧w.H=v.R+1∧w.A+w.B+w.C+w.D+w.I+w.K+w.M=0:=by exact JZ 0 2 3 [h,h,l,d,d,e] m
lemma ya{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.E+v.F+v.H+v.I+v.K=0∧1≤v.C∧2≤v.R+v.U+v.V:=by omega):w.D+1=v.R+v.U+v.V∧w.E+v.R=1∧w.F+1=v.Q∧w.H=v.R+1∧w.A+w.B+w.C+w.I+w.K+w.M=0:=by exact JZ 0 2 3 [h,h,l,d,d,u,e] m
lemma yb{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.F+v.H+v.I+v.K=0∧1≤v.C∧v.Q≤v.R+1∧2≤v.R+v.V:=by omega):w.B+1=v.R+v.V∧w.C=1∧w.D=v.U∧w.H=v.Q∧w.A+w.E+w.F+w.I+w.K+w.M=0:=by exact JZ 0 2 4 [h,h,l,u,l,l,d,u,e] m
lemma yc{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.F+v.H+v.I+v.K=0∧1≤v.E∧v.R+2≤v.Q∧v.R+v.V≤1:=by omega):w.C=v.R+v.V∧w.D=v.U∧w.F+v.R+1=v.Q∧w.H=v.R+1∧w.A+w.B+w.E+w.I+w.K+w.M=0:=by exact JZ 0 2 4 [h,h,l,d,u,l,d,e] m
lemma yd{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.F+v.H+v.I+v.K=0∧v.R+2≤v.Q∧2≤v.R+v.V:=by omega):w.B+1=v.R+v.V∧w.C=1∧w.D=v.U∧w.F+v.R+1=v.Q∧w.H=v.R+1∧w.A+w.E+w.I+w.K+w.M=0:=by exact JZ 0 2 4 [h,h,l,d,u,l,d,u,e] m
lemma ye{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.H+v.I+v.K=0∧1≤v.F∧v.R+2≤v.Q:=by omega):w.A=v.R+1∧w.B+1=v.V∧w.D=v.U∧w.F+v.R+1=v.Q∧w.H=v.R+1∧w.C+w.E+w.I+w.K+w.M=0:=by exact JZ 0 2 5 [h,h,l,d,u,l,u,l,d,e] m
lemma yf{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.I+v.K=0∧1≤v.H∧v.R+2≤v.Q∧v.R+v.V≤0:=by omega):w.C=v.R+v.V+1∧w.D+1=v.U∧w.F+v.R+1=v.Q∧w.H=v.R+1∧w.A+w.B+w.E+w.I+w.K+w.M=0:=by exact JZ 0 2 6 [h,h,l,d,u,l,d,e] m
lemma yg{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.I+v.K=0∧1≤v.H∧v.R+2≤v.Q∧1≤v.R+v.V:=by omega):w.B=v.R+v.V∧w.C=1∧w.D+1=v.U∧w.F+v.R+1=v.Q∧w.H=v.R+1∧w.A+w.E+w.I+w.K+w.M=0:=by exact JZ 0 2 6 [h,h,l,d,u,l,d,u,e] m
lemma yh{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.F+v.H+v.I+v.K=0∧1≤v.D∧1≤v.E∧v.R+v.Q+v.V≤1:=by omega):w.C=v.R+v.V∧w.D+1=v.U∧w.E=v.Q+1∧w.A+w.B+w.F+w.H+w.I+w.K+w.M=0:=by exact JZ 0 3 4 [h,h,h,l,l,d,d,e] m
lemma yi{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.F+v.H+v.I+v.K=0∧1≤v.D∧2≤v.R+v.Q+v.V:=by omega):w.B+1=v.R+v.Q+v.V∧w.C+v.Q=1∧w.D+1=v.U∧w.E=v.Q+1∧w.A+w.F+w.H+w.I+w.K+w.M=0:=by exact JZ 0 3 4 [h,h,h,l,l,d,d,u,e] m
lemma yj{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.I+v.K=0∧1≤v.D∧1≤v.H∧v.R+v.Q+v.V≤0:=by omega):w.C=v.R+v.V+1∧w.D+2=v.U∧w.E=v.Q+1∧w.A+w.B+w.F+w.H+w.I+w.K+w.M=0:=by exact JZ 0 3 6 [h,h,h,l,l,d,d,e] m
lemma yk{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.E+v.F=0∧1≤v.D∧1≤v.K∧v.U≤1:=by omega):w.E=v.U+v.V∧w.F=v.Q∧w.H=1∧w.I+1=v.R∧w.A+w.B+w.C+w.D+w.K+w.M=0:=by exact JZ 0 3 8 [h,l,d,u,u,e] m
lemma yl{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C=0∧1≤v.D∧1≤v.K∧v.U≤1∧1≤v.V:=by omega):w.B=v.V∧w.E=v.U∧w.F=v.Q∧w.H=1∧w.I+1=v.R∧w.A+w.C+w.D+w.K+w.M=0:=by exact JZ 0 3 8 [h,l,d,u,u,u,l,l,e] m
lemma ym{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.E+v.F=0∧1≤v.D∧1≤v.K∧2≤v.U:=by omega):w.D+1=v.U+v.V∧w.E=1∧w.F=v.Q∧w.H=1∧w.I+1=v.R∧w.A+w.B+w.C+w.K+w.M=0:=by exact JZ 0 3 8 [h,l,d,u,u,d,e] m
lemma yn{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C=0∧1≤v.D∧1≤v.K∧2≤v.U∧1≤v.V:=by omega):w.B=v.V∧w.D+1=v.U∧w.E=1∧w.F=v.Q∧w.H=1∧w.I+1=v.R∧w.A+w.C+w.K+w.M=0:=by exact JZ 0 3 8 [h,l,d,u,u,d,u,l,e] m
lemma yo{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.D+v.F+v.H+v.I+v.K=0∧1≤v.E∧v.R+v.Q+v.V≤1:=by omega):w.D=v.R+v.Q+v.U+v.V∧w.A+w.B+w.C+w.E+w.F+w.H+w.I+w.K+w.M=0:=by exact JZ 0 4 4 [h,h,h,l,l,l,e] m
lemma yp{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.D+v.F+v.H+v.I+v.K=0∧2≤v.R+v.Q+v.V:=by omega):w.B+1=v.R+v.Q+v.V∧w.D=v.U+1∧w.A+w.C+w.E+w.F+w.H+w.I+w.K+w.M=0:=by exact JZ 0 4 4 [h,h,h,l,l,l,u,l,e] m
lemma yq{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.D+v.H+v.I+v.K=0∧1≤v.E∧1≤v.F:=by omega):w.A=v.R+v.Q+1∧w.B+2=v.V∧w.C=v.U+1∧w.D+w.E+w.F+w.H+w.I+w.K+w.M=0:=by exact JZ 0 4 5 [h,h,h,h,l,l,l,d,d,e] m
lemma yr{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.D=0∧1≤v.E∧1≤v.K∧v.V≤1:=by omega):w.C=v.V∧w.D=v.U∧w.F=v.Q∧w.H=1∧w.I+1=v.R∧w.A+w.B+w.E+w.K+w.M=0:=by exact JZ 0 4 8 [h,l,d,u,u,l,u,e] m
lemma yt{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.D=0∧1≤v.E∧1≤v.K∧2≤v.V:=by omega):w.B+1=v.V∧w.C=1∧w.D=v.U∧w.F=v.Q∧w.H=1∧w.I+1=v.R∧w.A+w.E+w.K+w.M=0:=by exact JZ 0 4 8 [h,l,d,u,u,l,u,d,e] m
lemma yu{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.D+v.E+v.I+v.K=0∧1≤v.F∧1≤v.H:=by omega):w.A=v.R+v.Q+1∧w.B+1=v.V∧w.C=1∧w.D+1=v.U∧w.E+w.F+w.H+w.I+w.K+w.M=0:=by exact JZ 0 5 6 [h,h,h,l,l,l,d,u,u,e] m
lemma yv{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.D+v.E+v.K=0∧1≤v.F∧1≤v.I∧v.V≤1:=by omega):w.A=v.R+1∧w.B+1=v.V∧w.D=v.U∧w.E=1∧w.F+1=v.Q∧w.C+w.H+w.I+w.K+w.M=0:=by exact JZ 0 5 7 [h,h,l,l,d,u,u,l,u,e] m
lemma yw{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.D+v.E+v.K=0∧1≤v.I∧2≤v.V:=by omega):w.A=v.R+1∧w.B+1=v.V∧w.D=v.U∧w.E=1∧w.F+1=v.Q∧w.C+w.H+w.I+w.K+w.M=0:=by exact JZ 0 5 7 [h,h,l,l,d,u,u,l,u,e] m
lemma yx{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.D+v.E=0∧1≤v.F∧1≤v.K∧v.V≤1:=by omega):w.A=1∧w.B+1=v.V∧w.D=v.U∧w.F=v.Q∧w.H=1∧w.I+1=v.R∧w.C+w.E+w.K+w.M=0:=by exact JZ 0 5 8 [h,l,d,u,u,l,u,l,u,e] m
lemma yy{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.D+v.E=0∧1≤v.K∧2≤v.V:=by omega):w.A=1∧w.B+1=v.V∧w.D=v.U∧w.F=v.Q∧w.H=1∧w.I+1=v.R∧w.C+w.E+w.K+w.M=0:=by exact JZ 0 5 8 [h,l,d,u,u,l,u,l,u,e] m
lemma yz{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.D+v.E+v.F+v.I+v.K=0∧1≤v.H:=by omega):w.B=v.R+v.Q+v.V+1∧w.D+1=v.U∧w.A+w.C+w.E+w.F+w.H+w.I+w.K+w.M=0:=by exact JZ 0 6 6 [h,h,h,l,l,l,u,l,e] m
lemma yA{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.D+v.E+v.F+v.K=0∧1≤v.H∧1≤v.I:=by omega):w.C=v.R+v.V+1∧w.D+1=v.U∧w.E=1∧w.F+1=v.Q∧w.A+w.B+w.H+w.I+w.K+w.M=0:=by exact JZ 0 6 7 [h,h,l,l,d,u,u,e] m
lemma yB{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.D+v.E+v.F=0∧1≤v.H∧1≤v.K:=by omega):w.C=v.V+1∧w.D+1=v.U∧w.F=v.Q∧w.H=1∧w.I+1=v.R∧w.A+w.B+w.E+w.K+w.M=0:=by exact JZ 0 6 8 [h,l,d,u,u,l,u,e] m
lemma yC{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.D+v.E+v.F+v.H=0∧1≤v.I∧1≤v.K:=by omega):w.E=v.U+v.V+1∧w.F+1=v.Q∧w.H=1∧w.I+1=v.R∧w.A+w.B+w.C+w.D+w.K+w.M=0:=by exact JZ 0 7 8 [h,l,d,u,u,e] m
lemma yD{v w:CV}(m:N0 v w)(g:v.A+v.M+v.B+v.C+v.D+v.E+v.F+v.H+v.I=0∧1≤v.K:=by omega):w.F=v.Q+v.U+v.V+1∧w.I+1=v.R∧w.A+w.B+w.C+w.D+w.E+w.H+w.K+w.M=0:=by exact JZ 0 8 8 [h,l,u,l,e] m
lemma yE{v w:CV}(m:N0 v w)(g:v.A+v.B=0∧v.M=1∧1≤v.C∧v.Q≤1∧v.U+v.V≤0:=by omega):w.H=v.Q+v.U+v.V∧w.I=v.R∧w.K=1∧w.A+w.B+w.C+w.D+w.E+w.F+w.M=0:=by exact JZ 0 2 9 [l,u,u,e] m
lemma yF{v w:CV}(m:N0 v w)(g:v.A+v.B=0∧v.M=1∧1≤v.C∧2≤v.Q∧v.U+v.V≤0:=by omega):w.F+1=v.Q+v.U+v.V∧w.H=1∧w.I=v.R∧w.K=1∧w.A+w.B+w.C+w.D+w.E+w.M=0:=by exact JZ 0 2 9 [l,u,u,d,e] m
lemma yG{v w:CV}(m:N0 v w)(g:v.A+v.B+v.C+v.E+v.F=0∧v.M=1∧1≤v.D∧v.U≤1:=by omega):w.E=v.U+v.V∧w.F=v.Q∧w.I=v.R∧w.K=1∧w.A+w.B+w.C+w.D+w.H+w.M=0:=by exact JZ 0 3 9 [l,u,u,l,u,e] m
lemma yH{v w:CV}(m:N0 v w)(g:v.A+v.B+v.C=0∧v.M=1∧1≤v.D∧v.U≤1∧1≤v.V:=by omega):w.B=v.V∧w.E=v.U∧w.F=v.Q∧w.I=v.R∧w.K=1∧w.A+w.C+w.D+w.H+w.M=0:=by exact JZ 0 3 9 [l,u,u,l,u,u,l,l,e] m
lemma yI{v w:CV}(m:N0 v w)(g:v.A+v.B+v.C+v.E+v.F=0∧v.M=1∧1≤v.D∧2≤v.U:=by omega):w.D+1=v.U+v.V∧w.E=1∧w.F=v.Q∧w.I=v.R∧w.K=1∧w.A+w.B+w.C+w.H+w.M=0:=by exact JZ 0 3 9 [l,u,u,l,u,d,e] m
lemma yJ{v w:CV}(m:N0 v w)(g:v.A+v.B+v.C+v.D=0∧v.M=1∧1≤v.E∧v.V≤1:=by omega):w.C=v.V∧w.D=v.U∧w.F=v.Q∧w.I=v.R∧w.K=1∧w.A+w.B+w.E+w.H+w.M=0:=by exact JZ 0 4 9 [l,u,u,l,u,l,u,e] m
lemma yK{v w:CV}(m:N0 v w)(g:v.A+v.B+v.C+v.D=0∧v.M=1∧1≤v.E∧2≤v.V:=by omega):w.B+1=v.V∧w.C=1∧w.D=v.U∧w.F=v.Q∧w.I=v.R∧w.K=1∧w.A+w.E+w.H+w.M=0:=by exact JZ 0 4 9 [l,u,u,l,u,l,u,d,e] m
lemma yL{v w:CV}(m:N0 v w)(g:v.A+v.B+v.C+v.D+v.E=0∧v.M=1∧1≤v.F∧v.V≤1:=by omega):w.A=1∧w.B+1=v.V∧w.D=v.U∧w.F=v.Q∧w.I=v.R∧w.K=1∧w.C+w.E+w.H+w.M=0:=by exact JZ 0 5 9 [l,u,u,l,u,l,u,l,u,e] m
lemma yM{v w:CV}(m:N0 v w)(g:v.A+v.B+v.C+v.D+v.E=0∧v.M=1∧2≤v.V:=by omega):w.A=1∧w.B+1=v.V∧w.D=v.U∧w.F=v.Q∧w.I=v.R∧w.K=1∧w.C+w.E+w.H+w.M=0:=by exact JZ 0 5 9 [l,u,u,l,u,l,u,l,u,e] m
lemma yN{v w:CV}(m:N0 v w)(g:v.A+v.B+v.C+v.D+v.E+v.F=0∧v.M=1∧1≤v.H:=by omega):w.C=v.V+1∧w.D+1=v.U∧w.F=v.Q∧w.I=v.R∧w.K=1∧w.A+w.B+w.E+w.H+w.M=0:=by exact JZ 0 6 9 [l,u,u,l,u,l,u,e] m
lemma yO{v w:CV}(m:N0 v w)(g:v.A+v.B+v.C+v.D+v.E+v.F+v.H=0∧v.M=1∧1≤v.I:=by omega):w.E=v.U+v.V+1∧w.F+1=v.Q∧w.I=v.R∧w.K=1∧w.A+w.B+w.C+w.D+w.H+w.M=0:=by exact JZ 0 7 9 [l,u,u,l,u,e] m
lemma yP{v w:CV}(m:N0 v w)(g:v.A+v.B+v.C+v.D+v.E+v.F+v.H+v.I=0∧v.M=1∧1≤v.K:=by omega):w.H=v.Q+v.U+v.V+1∧w.I+1=v.R∧w.K=1∧w.A+w.B+w.C+w.D+w.E+w.F+w.M=0:=by exact JZ 0 8 9 [l,u,u,e] m
set_option maxHeartbeats 0 in
lemma x15{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R107 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤b.B
 · have F:=eO h2 (q2 _0 E)
   by_cases H:1≤c.B
   · have I:=eO h3 (q2 F H)
     by_cases K:1≤g.B
     · have M:=eO h4 (q2 I K);have ⟨N,_,_⟩:=_ivk.lin;exact q2 M N
     · have M:=eQ h4 (q2 K I);have ⟨N,_,_⟩:=_ivk.lin;exact q2 M N
   · have I:=eQ h3 (q2 H F)
     by_cases K:1≤g.B
     · have M:=dC h4 (q4 I K _0 F);have ⟨N,_,_⟩:=_ivk.lin;exact q2 M N
     · have M:=eR h4 (q4 I K _0 F);have ⟨N,_,_⟩:=_ivk.lin;exact q2 M N
 · have F:=eP h2 (q2 E _0)
   by_cases H:1≤c.B
   · have I:=eS h3 (q4 F _0 E H)
     by_cases K:1≤g.B
     · have M:=eU h4 (q5 _0 E F I K);have ⟨N,_,_⟩:=_ivk.lin;exact q5 _0 F I M N
     · have M:=eV h4 (q5 K _0 E F I);have ⟨N,_,_⟩:=_ivk.lin;exact q5 _0 F I M N
   · have I:=eT h3 (q4 F H _0 E)
     by_cases K:1≤g.B
     · have M:=eW h4 (q5 I _0 E F K);have ⟨N,_,_⟩:=_ivk.lin;exact q5 _0 F I M N
     · have M:=eX h4 (q5 I K _0 E F);have ⟨N,_,_⟩:=_ivk.lin;exact q5 _0 F I M N
set_option maxHeartbeats 0 in
lemma x17{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R109 a b) (_1:R180 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤c.B
 · by_cases F:2≤c.V
   · have H:=dC h3 (q4 _1 E _0 F)
     by_cases I:1≤g.B
     · have K:=eO h4 (q2 H I);have ⟨M,_,_⟩:=_ivk.lin;exact q2 K M
     · have K:=eP h4 (q2 I H);have ⟨M,_,_⟩:=_ivk.lin;exact q3 H K M
   · have H:=dD h3 (q4 _1 E _0 F);have I:=bN h4 (q1 H);have K:=bN h5 (q3 I _1 H);exact q2 _s K
 · by_cases F:c.R≤c.V
   · have H:=f3 h3 (q4 _1 E _0 F)
     by_cases I:1≤g.B
     · have K:=eS h4 (q5 H _0 _1 E I);have ⟨M,_,_⟩:=_ivk.lin;exact q5 _0 _1 H K M
     · have K:=f5 h4 (q5 H I _0 _1 E);have ⟨M,_,_⟩:=_ivk.lin;exact q5 _0 _1 H K M
   · have H:=f4 h3 (q4 _1 E _0 F);have I:=bI h4 (q3 H _0 _1);have K:=bI h5 (q3 I _1 H);exact q2 _s K
set_option maxHeartbeats 0 in
lemma x16{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R109 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤b.D
 · by_cases F:1≤b.Q
   · have _1:=eY h2 (q3 _0 E F);exact x17 _c _s hne _0 _1
   · have H:=eZ h2 (q3 _0 F E)
     by_cases I:1≤c.B
     · have K:=dD h3 (q5 H I _0 F E);have M:=bN h4 (q1 K);have N:=bN h5 (q4 M F H K);exact q2 _s N
     · have K:=f4 h3 (q4 H I _0 E);have M:=bI h4 (q3 K _0 H);have N:=bI h5 (q4 M F H K);exact q2 _s N
 · by_cases F:2≤b.R+b.Q
   · by_cases H:2≤b.Q
     · have I:=f0 h2 (q3 _0 E H)
       by_cases K:1≤c.B
       · have M:=eS h3 (q3 I K _0)
         by_cases N:1≤g.B
         · have O:=eU h4 (q5 _0 I M N K);have ⟨S,_,_⟩:=_ivk.lin;exact q5 _0 I M O S
         · have O:=eV h4 (q4 N _0 I M);have ⟨S,_,_⟩:=_ivk.lin;exact q5 _0 I M O S
       · have M:=f5 h3 (q3 I K _0)
         by_cases N:1≤g.B
         · have O:=f6 h4 (q4 M _0 I N);have ⟨S,_,_⟩:=_ivk.lin;exact q5 _0 I M O S
         · have O:=f7 h4 (q4 M N _0 I);have ⟨S,_,_⟩:=_ivk.lin;exact q5 _0 I M O S
     · have I:=f1 h2 (q4 _0 E F H)
       by_cases K:1≤c.B
       · have M:=f8 h3 (q5 I K _0 E H);have N:=eV h4 (q3 M I _0);have ⟨O,_,_⟩:=_ivk.lin;exact q5 _0 I M N O
       · have M:=f9 h3 (q5 I K _0 E H);have N:=f9 h4 (q6 M I _0 E H K);have ⟨O,_,_⟩:=_ivk.lin;exact q5 _0 I M N O
   · have H:=f2 h2 (q3 _0 E F)
     by_cases I:1≤c.B
     · have K:=dL h3 (q4 H I _0 F);have M:=bN h4 (q1 K);have N:=bN h5 (q4 M _0 H K);exact q2 _s N
     · have K:=fa h3 (q4 H I _0 F);have M:=bI h4 (q3 K _0 H);have N:=bI h5 (q4 M _0 H K);exact q2 _s N
set_option maxHeartbeats 0 in
lemma x19{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R110 a b) (_1:R194 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:c.R≤c.Q+1
 · have F:=fn h3 (q3 _1 _0 E)
   by_cases H:1≤g.B
   · by_cases I:g.Q≤g.V
     · have K:=eS h4 (q4 F _1 H I);have ⟨M,_,_⟩:=_ivk.lin;exact q4 _1 F K M
     · have K:=fp h4 (q4 F _1 H I);have M:=bN h5 (q3 K _1 F);exact q2 _s M
   · by_cases I:g.Q≤g.V
     · have K:=eT h4 (q4 F H _1 I);have ⟨M,_,_⟩:=_ivk.lin;exact q4 _1 F K M
     · have K:=fq h4 (q4 F H _1 I);have M:=bI h5 (q3 K _1 F);exact q2 _s M
 · have F:=fo h3 (q3 _1 _0 E)
   by_cases H:1≤g.B
   · have I:=fp h4 (q5 F _1 H _0 E);have K:=bN h5 (q3 I E F);exact q2 _s K
   · have I:=fq h4 (q5 F H _1 _0 E);have K:=bI h5 (q3 I E F);exact q2 _s K
set_option maxHeartbeats 0 in
lemma x20{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R110 a b) (_1:R180 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤c.B
 · by_cases F:2≤c.V
   · have H:=dC h3 (q4 _1 E _0 F)
     by_cases I:1≤g.B
     · have K:=eO h4 (q2 H I);have ⟨M,_,_⟩:=_ivk.lin;exact q2 K M
     · have K:=eP h4 (q2 I H);have ⟨M,_,_⟩:=_ivk.lin;exact q3 H K M
   · have H:=dD h3 (q4 _1 E _0 F);have I:=bN h4 (q1 H);have K:=bN h5 (q3 I _1 H);exact q2 _s K
 · by_cases F:c.R≤c.V
   · have H:=f3 h3 (q4 _1 E _0 F)
     by_cases I:1≤g.B
     · have K:=eS h4 (q5 H _0 _1 E I);have ⟨M,_,_⟩:=_ivk.lin;exact q5 _0 _1 H K M
     · have K:=f5 h4 (q5 H I _0 _1 E);have ⟨M,_,_⟩:=_ivk.lin;exact q5 _0 _1 H K M
   · have H:=f4 h3 (q4 _1 E _0 F);have I:=bI h4 (q3 H _0 _1);have K:=bI h5 (q3 I _1 H);exact q2 _s K
set_option maxHeartbeats 0 in
lemma x18{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R110 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:2≤b.Q
   · by_cases H:2≤b.V
     · have I:=eO h2 (q4 _0 E F H)
       by_cases K:1≤c.B
       · have M:=eO h3 (q2 I K)
         by_cases N:1≤g.B
         · have O:=eO h4 (q2 M N);have ⟨S,_,_⟩:=_ivk.lin;exact q2 O S
         · have O:=eQ h4 (q2 N M);have ⟨S,_,_⟩:=_ivk.lin;exact q2 O S
       · have M:=eQ h3 (q2 K I)
         by_cases N:1≤g.B
         · have O:=dC h4 (q4 M N _0 I);have ⟨S,_,_⟩:=_ivk.lin;exact q2 O S
         · have O:=eR h4 (q4 M N _0 I);have ⟨S,_,_⟩:=_ivk.lin;exact q2 O S
     · by_cases I:2≤2*b.V
       · have K:=fb h2 (q5 _0 E F H I);have M:=bN h3 (q1 K);have N:=bN h4 (q3 M I K);have O:=bN h5 (q2 N M);exact q2 _s O
       · have _1:=fc h2 (q4 _0 E F I);exact x19 _c _s hne _0 _1
   · by_cases H:2≤b.V
     · have I:=fd h2 (q4 _0 E F H)
       by_cases K:1≤c.B
       · have M:=eU h3 (q3 I K _0);have N:=eQ h4 (q2 M I);have ⟨O,_,_⟩:=_ivk.lin;exact q2 N O
       · have M:=fr h3 (q3 K I _0);have N:=eR h4 (q3 M I _0);have ⟨O,_,_⟩:=_ivk.lin;exact q2 N O
     · by_cases I:2≤2*b.V
       · have K:=fe h2 (q5 _0 E F H I);have M:=bN h3 (q1 K);have N:=bN h4 (q3 M I K);have O:=bN h5 (q2 N M);exact q2 _s O
       · have K:=ff h2 (q4 _0 E F I)
         by_cases M:c.R≤c.Q+1
         · have N:=fs h3 (q4 I K _0 M)
           by_cases O:g.Q≤g.V
           · have S:=eT h4 (q4 N K I O);have ⟨T,_,_⟩:=_ivk.lin;exact q4 K N S T
           · have S:=fq h4 (q4 N K I O);have T:=bI h5 (q3 S K N);exact q2 _s T
         · have N:=ft h3 (q4 I K _0 M);have O:=fq h4 (q5 N I K M _0);have S:=bI h5 (q3 O M N);exact q2 _s S
 · by_cases F:1≤b.C
   · by_cases H:b.R+1≤b.Q
     · by_cases I:b.R+1≤b.V
       · have K:=eP h2 (q5 E _0 F H I)
         by_cases M:1≤c.B
         · have N:=eS h3 (q4 K _0 E M)
           by_cases O:1≤g.B
           · have S:=eU h4 (q5 _0 E K N O);have ⟨T,_,_⟩:=_ivk.lin;exact q5 _0 K N S T
           · have S:=eV h4 (q5 O _0 E K N);have ⟨T,_,_⟩:=_ivk.lin;exact q5 _0 K N S T
         · have N:=eT h3 (q4 K M _0 E)
           by_cases O:1≤g.B
           · have S:=eW h4 (q5 N _0 E K O);have ⟨T,_,_⟩:=_ivk.lin;exact q5 _0 K N S T
           · have S:=eX h4 (q5 N O _0 E K);have ⟨T,_,_⟩:=_ivk.lin;exact q5 _0 K N S T
       · have K:=fg h2 (q5 E _0 F H I);have M:=bI h3 (q2 K _0);have N:=bI h4 (q4 M _0 F K);have O:=bE h5 (q6 N _0 E I K M);exact q2 _s O
     · by_cases I:b.R+1≤b.V
       · have K:=fh h2 (q5 E _0 F H I)
         by_cases M:1≤c.B
         · have N:=f8 h3 (q6 K _0 E M F H);have O:=eV h4 (q4 N _0 E K);have ⟨S,_,_⟩:=_ivk.lin;exact q5 _0 K N O S
         · have N:=fu h3 (q6 K M _0 E F H);have O:=fv h4 (q4 N _0 E K);have ⟨S,_,_⟩:=_ivk.lin;exact q5 _0 K N O S
       · have K:=fi h2 (q5 E _0 F H I);have M:=bI h3 (q2 K _0);have N:=bI h4 (q4 M _0 F K);have O:=bE h5 (q6 N _0 E I K M);exact q2 _s O
   · by_cases H:1≤b.Q
     · by_cases I:2≤b.V
       · have _1:=eY h2 (q5 E F _0 H I);exact x20 _c _s hne _0 _1
       · by_cases K:2≤2*b.V
         · have M:=fj h2 (q6 E F _0 H I K);have N:=bI h3 (q1 M);have O:=bI h4 (q3 N K M);have S:=bI h5 (q4 O _0 M N);exact q2 _s S
         · have M:=fk h2 (q5 E F _0 H K)
           by_cases N:c.Q+1≤c.V
           · have O:=fw h3 (q6 K M _0 E F N)
             by_cases S:1≤g.B
             · by_cases T:3≤g.R
               · have W:=dD h4 (q7 O _0 E K M S T);have X:=bN h5 (q1 W);exact q2 _s X
               · have W:=dY h4 (q6 O _0 M S T E);have X:=bN h5 (q1 W);exact q2 _s X
             · have T:=fy h4 (q6 O S _0 E K M);have W:=bE h5 (q6 T _0 M O K S);exact q2 _s W
           · have O:=fx h3 (q6 K M _0 E F N);have S:=bE h4 (q5 O _0 E M K);have T:=de h5 (q6 S _0 E M O K);exact q2 _s T
     · by_cases I:2≤b.Q+b.V
       · have K:=eZ h2 (q4 E H _0 I)
         by_cases M:1≤c.B
         · have N:=dD h3 (q5 K M _0 E H);have O:=bN h4 (q1 N);have S:=bN h5 (q4 O H K N);exact q2 _s S
         · have N:=f4 h3 (q5 K M _0 E H);have O:=bI h4 (q3 N _0 K);have S:=bI h5 (q4 O H K N);exact q2 _s S
       · by_cases K:2≤b.Q+2*b.V
         · have M:=fl h2 (q5 E H _0 I K);have N:=bI h3 (q2 M H);have O:=bE h4 (q3 N M K);have S:=bw h5 (q5 O K M N _0);exact q2 _s S
         · have M:=fm h2 (q4 E H _0 K);have N:=fx h3 (q5 K M _0 E H);have O:=bE h4 (q5 N _0 E M K);have S:=de h5 (q7 O _0 E M N K H);exact q2 _s S
set_option maxHeartbeats 0 in
lemma x21{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R112 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:b.Q≤1
 · by_cases F:b.V≤0
   · have H:=fz h2 (q3 _0 F E);have I:=bz h3 (q2 H _0);have K:=bB h4 (q3 I _0 H);have M:=bY h5 (q4 K _0 H I);exact q2 _s M
   · have H:=fA h2 (q3 _0 E F);have I:=bx h3 (q3 H F _0);have K:=bA h4 (q3 I _0 H);have M:=bt h5 (q4 K _0 H I);exact q2 _s M
 · by_cases F:b.V≤0
   · have H:=fB h2 (q3 _0 F E)
     have I:=bA h3 (q3 H _0 E)
     by_cases K:g.R≤1
     · have M:=bt h4 (q4 I E H K);have N:=bx h5 (q5 M H I E _0);exact q2 _s N
     · have M:=bu h4 (q3 I H K);have N:=bx h5 (q4 M H I _0);exact q2 _s N
   · have H:=fC h2 (q3 _0 E F)
     have I:=bI h3 (q3 H F E)
     have K:=bI h4 (q3 I _0 H)
     by_cases M:k.V≤0
     · have N:=bv h5 (q5 K M _0 H I);exact q2 _s N
     · have N:=bE h5 (q5 K _0 H I M);exact q2 _s N
set_option maxHeartbeats 0 in
lemma x22{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R114 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:1≤b.F
 · by_cases F:2≤b.R+b.Q
   · by_cases H:2≤b.Q
     · by_cases I:b.V≤1
       · have K:=fD h2 (q4 _0 E I H);have M:=dc h3 (q1 K);have N:=b5 h4 (q2 M K);have O:=bI h5 (q3 N K M);exact q2 _s O
       · have K:=fE h2 (q3 _0 H I);have M:=bI h3 (q2 K I);have N:=bI h4 (q2 M K);have O:=bI h5 (q4 N _0 K M);exact q2 _s O
     · by_cases I:b.V≤1
       · have K:=fF h2 (q5 _0 E I F H);have M:=dc h3 (q1 K);have N:=b5 h4 (q2 M K);have O:=bI h5 (q3 N K M);exact q2 _s O
       · have K:=fG h2 (q4 _0 F H I);have M:=bI h3 (q3 K I H);have N:=bI h4 (q2 M K);have O:=bI h5 (q4 N _0 K M);exact q2 _s O
   · by_cases H:b.Q+b.V≤1
     · have I:=fH h2 (q4 _0 F E H);have K:=dc h3 (q2 I _0);have M:=b2 h4 (q4 K _0 I F);have N:=bw h5 (q4 M I K _0);exact q2 _s N
     · have I:=fI h2 (q3 _0 F H);have K:=bI h3 (q3 I H _0);have M:=bE h4 (q3 K F I);have N:=bw h5 (q4 M F I K);exact q2 _s N
 · by_cases F:2≤b.R+b.Q
   · by_cases H:2≤b.Q
     · have I:=fJ h2 (q3 _0 E H);have K:=bI h3 (q1 I);have M:=bI h4 (q3 K _0 I);have N:=bE h5 (q4 M _0 I K);exact q2 _s N
     · have I:=fK h2 (q4 _0 E F H);have K:=bI h3 (q2 I H);have M:=bI h4 (q3 K _0 I);have N:=bE h5 (q4 M _0 I K);exact q2 _s N
   · have H:=fL h2 (q3 _0 E F);have I:=bw h3 (q3 _0 F H);have K:=bv h4 (q4 I _0 H F);have M:=bo h5 (q4 K I H _0);exact q2 _s M
set_option maxHeartbeats 0 in
lemma x24{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R115 a b) (_1:R230 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:2≤c.Q
 · by_cases F:2≤c.V
   · have H:=eQ h3 (q4 _1 _0 E F)
     by_cases I:1≤g.B
     · have K:=fS h4 (q4 H I _1 _0);have ⟨M,_,_⟩:=_ivk.lin;exact q4 _1 H K M
     · have K:=fT h4 (q4 H I _1 _0);have ⟨M,_,_⟩:=_ivk.lin;exact q4 _1 H K M
   · have H:=fP h3 (q4 _1 _0 E F);have I:=bI h4 (q1 H);have K:=bI h5 (q3 I _1 H);exact q2 _s K
 · by_cases F:2≤c.V
   · have H:=fQ h3 (q4 _1 _0 E F)
     by_cases I:1≤g.B
     · have K:=fU h4 (q5 H I _0 _1 E);have ⟨M,_,_⟩:=_ivk.lin;exact q3 H K M
     · have K:=fV h4 (q5 H I _0 _1 E);have ⟨M,_,_⟩:=_ivk.lin;exact q3 H K M
   · have H:=fR h3 (q4 _1 _0 E F);have I:=bI h4 (q3 H _0 _1);have K:=bI h5 (q3 I _1 H);exact q2 _s K
set_option maxHeartbeats 0 in
lemma x23{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R115 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:2≤b.U
   · have H:=eU h2 (q3 _0 E F)
     have I:=eQ h3 (q2 H _0)
     by_cases K:1≤g.B
     · by_cases M:2≤g.U
       · have N:=dC h4 (q3 I K M);have ⟨O,_,_⟩:=_ivk.lin;exact q2 N O
       · have N:=dF h4 (q3 I K M);have ⟨O,_,_⟩:=_ivk.lin;exact q2 N O
     · by_cases M:2≤g.U
       · have N:=eR h4 (q3 I K M);have ⟨O,_,_⟩:=_ivk.lin;exact q2 N O
       · have N:=fO h4 (q3 I K M);have ⟨O,_,_⟩:=_ivk.lin;exact q2 N O
   · have _1:=fM h2 (q3 _0 E F);exact x24 _c _s hne _0 _1
 · by_cases F:b.R+1≤b.U
   · have H:=eV h2 (q3 E _0 F)
     by_cases I:c.Q≤c.U
     · have K:=eT h3 (q4 H _0 E I)
       by_cases M:1≤g.B
       · have N:=eW h4 (q5 K _0 E H M);have ⟨O,_,_⟩:=_ivk.lin;exact q5 _0 H K N O
       · have N:=eX h4 (q5 K M _0 E H);have ⟨O,_,_⟩:=_ivk.lin;exact q5 _0 H K N O
     · have K:=fW h3 (q4 H _0 E I)
       by_cases M:1≤g.B
       · have N:=fp h4 (q6 K _0 E H M I);have O:=bN h5 (q4 N _0 H K);exact q2 _s O
       · have N:=fX h4 (q6 K M _0 E H I);have O:=bI h5 (q4 N _0 H K);exact q2 _s O
   · have H:=fN h2 (q3 E _0 F)
     by_cases I:c.U≤c.V
     · have K:=fY h3 (q3 H _0 I)
       by_cases M:1≤g.B
       · have N:=fU h4 (q4 K _0 H M);have ⟨O,_,_⟩:=_ivk.lin;exact q3 K N O
       · have N:=i0 h4 (q4 K M _0 H);have ⟨O,_,_⟩:=_ivk.lin;exact q3 K N O
     · have K:=fZ h3 (q3 H _0 I);have M:=bI h4 (q3 K _0 H);have N:=bI h5 (q3 M H K);exact q2 _s N
set_option maxHeartbeats 0 in
lemma x26{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R117 a b) (_1:R245 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:c.R≤c.U
 · by_cases F:c.R≤c.V
   · have H:=f3 h3 (q4 _1 _0 E F)
     by_cases I:1≤g.B
     · have K:=eS h4 (q4 H _0 _1 I);have ⟨M,_,_⟩:=_ivk.lin;exact q5 _0 _1 H K M
     · have K:=f5 h4 (q4 H I _0 _1);have ⟨M,_,_⟩:=_ivk.lin;exact q5 _0 _1 H K M
   · have H:=f4 h3 (q4 _1 _0 E F);have I:=bI h4 (q3 H _0 _1);have K:=bI h5 (q3 I _1 H);exact q2 _s K
 · by_cases F:c.R≤c.V
   · have H:=i9 h3 (q4 _1 _0 E F)
     by_cases I:1≤g.B
     · have K:=ib h4 (q5 H _0 _1 I E);have ⟨M,_,_⟩:=_ivk.lin;exact q4 _1 H K M
     · have K:=ic h4 (q5 H I _0 _1 E);have ⟨M,_,_⟩:=_ivk.lin;exact q4 _1 H K M
   · have H:=ia h3 (q4 _1 _0 E F);have I:=bw h4 (q5 _0 _1 E F H);have K:=bx h5 (q4 I _0 _1 H);exact q2 _s K
set_option maxHeartbeats 0 in
lemma x25{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R117 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤b.D
 · by_cases F:1≤b.Q
   · have _1:=i1 h2 (q3 _0 E F);exact x26 _c _s hne _0 _1
   · have H:=i2 h2 (q3 _0 F E)
     by_cases I:c.R≤c.U
     · have K:=f4 h3 (q4 H _0 F I);have M:=bI h4 (q3 K _0 H);have N:=bI h5 (q4 M F H K);exact q2 _s N
     · by_cases K:c.R≤c.U+c.V
       · have M:=id h3 (q5 H _0 F I K);have N:=bw h4 (q5 M _0 H K E);have O:=bx h5 (q5 N _0 E H M);exact q2 _s O
       · have M:=ie h3 (q5 H _0 F K E);have N:=dc h4 (q4 M _0 H E);have O:=b2 h5 (q6 N _0 E H M K);exact q2 _s O
 · by_cases F:1≤b.E
   · by_cases H:2≤b.R+b.Q
     · by_cases I:2≤b.Q
       · have K:=i3 h2 (q4 _0 E F I)
         have M:=ig h3 (q4 K _0 F E)
         by_cases N:1≤g.B
         · have O:=f8 h4 (q6 M _0 E F K N);have ⟨S,_,_⟩:=_ivk.lin;exact q5 _0 K M O S
         · have O:=f9 h4 (q6 M N _0 E F K);have ⟨S,_,_⟩:=_ivk.lin;exact q5 _0 K M O S
       · have K:=i4 h2 (q5 _0 E F H I);have M:=ii h3 (q4 K _0 E I);have N:=fa h4 (q6 M K _0 F E I);have O:=bI h5 (q2 N M);exact q2 _s O
     · have I:=i5 h2 (q4 _0 E H F);have K:=ij h3 (q5 I _0 H E F);have M:=bI h4 (q5 K _0 F H I);have N:=bI h5 (q4 M _0 I K);exact q2 _s N
   · by_cases H:2≤b.R+b.Q
     · by_cases I:2≤b.Q
       · have K:=i6 h2 (q4 _0 E F I);have M:=bI h3 (q2 K _0);have N:=bI h4 (q3 M _0 K);have O:=bI h5 (q4 N _0 K M);exact q2 _s O
       · have K:=i7 h2 (q5 _0 E F H I);have M:=bI h3 (q3 K _0 I);have N:=bE h4 (q4 M _0 H K);have O:=bw h5 (q4 N _0 K M);exact q2 _s O
     · have I:=i8 h2 (q4 _0 E F H);have K:=bI h3 (q2 I _0);have M:=bE h4 (q4 K H I _0);have N:=de h5 (q7 M _0 I K E F H);exact q2 _s N
set_option maxHeartbeats 0 in
lemma x27{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R118 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:2≤b.Q
   · have H:=fb h2 (q3 _0 E F);have I:=bN h3 (q1 H);have K:=bN h4 (q3 I _0 H);have M:=bN h5 (q2 K I);exact q2 _s M
   · have H:=fe h2 (q3 _0 E F);have I:=bN h3 (q1 H);have K:=bN h4 (q3 I _0 H);have M:=bN h5 (q2 K I);exact q2 _s M
 · by_cases F:b.R+1≤b.Q
   · have H:=fg h2 (q3 E _0 F);have I:=bI h3 (q2 H _0);have K:=bI h4 (q3 I _0 H);have M:=bE h5 (q4 K _0 H I);exact q2 _s M
   · have H:=fi h2 (q3 E _0 F);have I:=bI h3 (q2 H _0);have K:=bI h4 (q3 I _0 H);have M:=bE h5 (q4 K _0 H I);exact q2 _s M
set_option maxHeartbeats 0 in
lemma x29{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R121 a b) (_1:R230 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:2≤c.Q
 · by_cases F:2≤c.V
   · have H:=eQ h3 (q4 _1 _0 E F)
     by_cases I:1≤g.B
     · have K:=fS h4 (q4 H I _1 _0);have ⟨M,_,_⟩:=_ivk.lin;exact q4 _1 H K M
     · have K:=fT h4 (q4 H I _1 _0);have ⟨M,_,_⟩:=_ivk.lin;exact q4 _1 H K M
   · have H:=fP h3 (q4 _1 _0 E F);have I:=bI h4 (q1 H);have K:=bI h5 (q3 I _1 H);exact q2 _s K
 · by_cases F:2≤c.V
   · have H:=fQ h3 (q4 _1 _0 E F)
     by_cases I:1≤g.B
     · have K:=fU h4 (q5 H I _0 _1 E);have ⟨M,_,_⟩:=_ivk.lin;exact q3 H K M
     · have K:=fV h4 (q5 H I _0 _1 E);have ⟨M,_,_⟩:=_ivk.lin;exact q3 H K M
   · have H:=fR h3 (q4 _1 _0 E F);have I:=bI h4 (q3 H _0 _1);have K:=bI h5 (q3 I _1 H);exact q2 _s K
set_option maxHeartbeats 0 in
lemma x28{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R121 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:2≤b.Q
   · by_cases H:2≤b.U
     · have I:=fb h2 (q4 _0 E F H);have K:=bN h3 (q1 I);have M:=bN h4 (q3 K _0 I);have N:=bN h5 (q2 M K);exact q2 _s N
     · have _1:=fM h2 (q4 _0 E F H);exact x29 _c _s hne _0 _1
   · by_cases H:2≤b.Q+b.U
     · by_cases I:2≤b.U
       · have K:=fe h2 (q4 _0 E F I);have M:=bN h3 (q1 K);have N:=bN h4 (q3 M _0 K);have O:=bN h5 (q2 N M);exact q2 _s O
       · have K:=ik h2 (q5 _0 E F H I)
         by_cases M:2≤c.Q
         · have N:=ir h3 (q5 K _0 I M F);have O:=bI h4 (q3 N I K);have S:=bI h5 (q4 O _0 K N);exact q2 _s S
         · have N:=it h3 (q5 K _0 I M F);have O:=bD h4 (q4 M N I K);have S:=bI h5 (q4 O N _0 K);exact q2 _s S
     · have I:=il h2 (q3 _0 H E)
       by_cases K:2≤c.Q
       · have M:=iu h3 (q4 _0 H I K)
         by_cases N:g.Q+1≤g.V
         · have O:=iw h4 (q3 M I N);have ⟨S,_,_⟩:=_ivk.lin;exact q4 I M O S
         · by_cases O:g.Q+1≤2*g.V
           · have S:=ix h4 (q4 M I N O);have T:=bI h5 (q3 S I M);exact q2 _s T
           · have S:=iy h4 (q3 M I O);have ⟨T,_,_⟩:=_ivk.lin;exact q5 I M O S T
       · have M:=iv h3 (q4 _0 H I K);have N:=iz h4 (q3 M I K);have O:=ds h5 (q3 N M I);exact q2 _s O
 · by_cases F:1≤b.C
   · by_cases H:b.R+1≤b.Q
     · have I:=fN h2 (q4 E _0 F H)
       by_cases K:c.U≤c.V
       · have M:=fY h3 (q3 I _0 K)
         by_cases N:1≤g.B
         · have O:=fU h4 (q4 M _0 I N);have ⟨S,_,_⟩:=_ivk.lin;exact q3 M O S
         · have O:=i0 h4 (q4 M N _0 I);have ⟨S,_,_⟩:=_ivk.lin;exact q3 M O S
       · have M:=fZ h3 (q3 I _0 K);have N:=bI h4 (q3 M _0 I);have O:=bI h5 (q3 N I M);exact q2 _s O
     · have I:=im h2 (q4 E _0 F H);have K:=iA h3 (q5 I _0 F E H);have M:=bI h4 (q4 K _0 I F);have N:=bE h5 (q4 M _0 I K);exact q2 _s N
   · by_cases H:1≤b.D
     · by_cases I:1≤b.Q
       · have K:=fj h2 (q5 E F _0 H I);have M:=bI h3 (q1 K);have N:=bI h4 (q3 M _0 K);have O:=bI h5 (q4 N _0 K M);exact q2 _s O
       · have K:=fl h2 (q4 E I _0 H);have M:=bI h3 (q2 K I);have N:=bE h4 (q3 M K _0);have O:=bw h5 (q4 N _0 K M);exact q2 _s O
     · by_cases I:2≤b.R+b.Q
       · by_cases K:2≤b.Q
         · have M:=io h2 (q5 E F H _0 K)
           have N:=iB h3 (q4 M _0 H E)
           by_cases O:1≤g.B
           · have S:=dL h4 (q6 N _0 E H M O);have T:=bN h5 (q1 S);exact q2 _s T
           · have S:=fa h4 (q6 N O _0 E H M);have T:=bI h5 (q2 S N);exact q2 _s T
         · have M:=ip h2 (q6 E F H _0 I K);have N:=iC h3 (q5 _0 E K M H);have O:=iD h4 (q5 N _0 E K M);have ⟨S,_,_⟩:=_ivk.lin;exact q2 O S
       · have K:=iq h2 (q4 _0 H I E);have M:=iE h3 (q5 K _0 H I E);have N:=bw h4 (q5 M _0 I K H);have O:=bv h5 (q7 N _0 H I K M E);exact q2 _s O
set_option maxHeartbeats 0 in
lemma x30{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R127 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:2≤b.R+b.Q
 · by_cases F:2≤b.Q
   · have H:=iG h2 (q2 _0 F)
     have I:=dc h3 (q2 H _0)
     by_cases K:g.R≤1
     · have M:=b2 h4 (q4 I _0 H K);have N:=bw h5 (q4 M H I _0);exact q2 _s N
     · have M:=b5 h4 (q3 I H K);have N:=bI h5 (q3 M H I);exact q2 _s N
   · have H:=iH h2 (q3 _0 E F);have I:=bl h3 (q3 _0 F H);have K:=iJ h4 (q3 I _0 H);have M:=bT h5 (q4 K _0 H I);exact q2 _s M
 · have F:=iI h2 (q2 _0 E);have H:=iK h3 (q3 _0 E F);have I:=bc h4 (q3 H _0 F);have K:=dv h5 (q5 I H _0 F E);exact q5 _0 F H I K
set_option maxHeartbeats 0 in
lemma x32{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R128 a b) (_1:R287 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤c.B
 · by_cases F:2≤c.U
   · have H:=eO h3 (q3 _1 E F);have I:=eO h4 (q3 H _0 _1);have ⟨K,_,_⟩:=_ivk.lin;exact q2 I K
   · have H:=iN h3 (q3 _1 E F)
     by_cases I:2≤g.Q
     · have K:=eU h4 (q4 H _0 _1 I);have ⟨M,_,_⟩:=_ivk.lin;exact q4 _1 H K M
     · have K:=iP h4 (q4 H _0 _1 I);have ⟨M,_,_⟩:=_ivk.lin;exact q4 _1 H K M
 · by_cases F:c.R+1≤c.U
   · have H:=eP h3 (q3 E _1 F)
     by_cases I:g.Q≤g.U
     · have K:=eS h4 (q5 H _1 E _0 I);have ⟨M,_,_⟩:=_ivk.lin;exact q4 _1 H K M
     · have K:=iQ h4 (q5 H _1 E _0 I);have ⟨M,_,_⟩:=_ivk.lin;exact q4 _1 H K M
   · have H:=iO h3 (q3 E _1 F);have I:=iR h4 (q5 H _1 E _0 F);have ⟨K,_,_⟩:=_ivk.lin;exact q5 _1 E H I K
set_option maxHeartbeats 0 in
lemma x33{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R128 a b) (_1:R288 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤c.B
 · by_cases F:2≤c.U
   · have H:=dC h3 (q3 _1 E F);have I:=iS h4 (q3 H _0 _1);have ⟨K,_,_⟩:=_ivk.lin;exact q5 _0 _1 H I K
   · have H:=dF h3 (q3 _1 E F)
     by_cases I:g.R≤g.Q
     · by_cases K:g.R≤g.V
       · have M:=iT h4 (q5 H _0 _1 I K);have ⟨N,_,_⟩:=_ivk.lin;exact q6 _0 _1 H K M N
       · have M:=iU h4 (q5 H _0 _1 I K);have N:=bN h5 (q4 M _0 _1 H);exact q2 _s N
     · by_cases K:g.R≤g.V
       · have M:=iV h4 (q5 H _0 _1 I K);have ⟨N,_,_⟩:=_ivk.lin;exact q6 _0 _1 H K M N
       · have M:=iW h4 (q5 H _0 _1 I K);have N:=bN h5 (q4 M _0 _1 H);exact q2 _s N
 · by_cases F:c.R≤c.U
   · have H:=f3 h3 (q3 _1 E F);have I:=iX h4 (q4 H _1 E _0);have ⟨K,_,_⟩:=_ivk.lin;exact q4 _1 H I K
   · have H:=i9 h3 (q3 _1 E F)
     by_cases I:g.R≤g.V+1
     · have K:=iY h4 (q6 H _1 E _0 F I);have ⟨M,_,_⟩:=_ivk.lin;exact q7 _0 _1 E H I K M
     · have K:=iZ h4 (q6 H _1 E _0 F I);have M:=bN h5 (q5 K _0 _1 E H);exact q2 _s M
set_option maxHeartbeats 0 in
lemma x31{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R128 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:2≤b.R
   · have H:=eO h2 (q3 _0 E F)
     by_cases I:1≤c.B
     · have K:=eO h3 (q2 H I);have M:=eO h4 (q3 K _0 H);have ⟨N,_,_⟩:=_ivk.lin;exact q2 M N
     · have K:=eQ h3 (q2 I H)
       by_cases M:2≤g.U
       · have N:=dC h4 (q4 K _0 H M);have ⟨O,_,_⟩:=_ivk.lin;exact q2 N O
       · have N:=dF h4 (q4 K _0 H M);have ⟨O,_,_⟩:=_ivk.lin;exact q2 N O
   · have _1:=iL h2 (q3 _0 E F);exact x32 _c _s hne _0 _1
 · have _1:=iM h2 (q2 _0 E);exact x33 _c _s hne _0 _1
set_option maxHeartbeats 0 in
lemma x35{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R130 a b) (_1:R302 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:1≤c.B
 · by_cases F:3≤c.R
   · by_cases H:2≤c.U
     · have I:=dD h3 (q5 _1 _0 E F H);have K:=bN h4 (q1 I);have M:=bN h5 (q4 K _0 _1 I);exact q2 _s M
     · have I:=j2 h3 (q5 _1 _0 E F H)
       have K:=bN h4 (q3 I _0 _1)
       by_cases M:k.V≤0
       · have N:=bM h5 (q3 K M I);exact q2 _s N
       · have N:=bN h5 (q2 K M);exact q2 _s N
   · by_cases H:2≤c.U
     · have I:=dY h3 (q5 _1 _0 E F H);have K:=bN h4 (q1 I);have M:=bN h5 (q4 K _0 _1 I);exact q2 _s M
     · have I:=j3 h3 (q5 _1 _0 E F H);have K:=bN h4 (q3 I _0 _1);have M:=bN h5 (q3 K F I);exact q2 _s M
 · by_cases F:2≤c.U
   · have H:=fy h3 (q4 _1 E _0 F);have I:=bE h4 (q3 H _1 E);have K:=bw h5 (q4 I H _0 _1);exact q2 _s K
   · have H:=j4 h3 (q4 _1 E _0 F);have I:=bE h4 (q5 H _0 _1 E F);have K:=bw h5 (q4 I _1 H E);exact q2 _s K
set_option maxHeartbeats 0 in
lemma x34{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R130 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:1≤b.D
 · have _1:=j0 h2 (q2 _0 E);exact x35 _c _s hne _0 _1
 · have F:=j1 h2 (q2 _0 E)
   by_cases H:1≤c.B
   · by_cases I:3≤c.R
     · have K:=j5 h3 (q5 F H I _0 E);have M:=bN h4 (q3 K _0 F);have N:=bN h5 (q4 M _0 F K);exact q2 _s N
     · have K:=j6 h3 (q5 F H I _0 E);have M:=bN h4 (q5 K _0 F H I);have N:=bN h5 (q4 M _0 F K);exact q2 _s N
   · have I:=j7 h3 (q4 F H _0 E);have K:=bE h4 (q5 I _0 F H E);have M:=bw h5 (q4 K _0 F I);exact q2 _s M
set_option maxHeartbeats 0 in
lemma x36{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R131 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:2≤b.R
   · by_cases H:2≤b.Q
     · by_cases I:b.Q≤b.V
       · have K:=j8 h2 (q5 _0 E F H I)
         by_cases M:1≤c.B
         · have N:=eU h3 (q4 _0 H K M);have O:=eQ h4 (q4 N _0 H K);have ⟨S,_,_⟩:=_ivk.lin;exact q2 O S
         · have N:=fr h3 (q4 M _0 H K);have O:=fT h4 (q4 N _0 H K);have ⟨S,_,_⟩:=_ivk.lin;exact q5 _0 K N O S
       · have K:=j9 h2 (q5 _0 E F I H);have M:=bN h3 (q2 K H);have N:=bN h4 (q3 M _0 K);have O:=bN h5 (q2 N M);exact q2 _s O
     · by_cases I:2≤b.V
       · have K:=fd h2 (q5 _0 E F H I)
         by_cases M:1≤c.B
         · have N:=eU h3 (q3 K M _0);have O:=eQ h4 (q2 N K);have ⟨S,_,_⟩:=_ivk.lin;exact q2 O S
         · have N:=fr h3 (q3 M K _0);have O:=fT h4 (q3 N K _0);have ⟨S,_,_⟩:=_ivk.lin;exact q5 _0 K N O S
       · by_cases K:2≤2*b.V
         · have M:=fe h2 (q6 _0 E F H I K);have N:=bN h3 (q1 M);have O:=bN h4 (q3 N K M);have S:=bN h5 (q2 O N);exact q2 _s S
         · have M:=ff h2 (q5 _0 E F H K)
           by_cases N:c.R≤c.Q+1
           · have O:=fs h3 (q4 K M _0 N)
             by_cases S:g.Q≤g.V
             · have T:=eT h4 (q4 O M K S);have ⟨W,_,_⟩:=_ivk.lin;exact q4 M O T W
             · have T:=fq h4 (q4 O M K S);have W:=bI h5 (q3 T M O);exact q2 _s W
           · have O:=ft h3 (q4 K M _0 N);have S:=jj h4 (q5 O K M N _0);have T:=bI h5 (q4 S _0 M O);exact q2 _s T
   · by_cases H:2≤b.Q
     · by_cases I:b.Q≤b.V
       · have K:=ja h2 (q5 _0 E F H I)
         by_cases M:1≤c.B
         · have N:=jk h3 (q6 _0 H K M E F);have O:=jm h4 (q5 N _0 H K E);have ⟨S,_,_⟩:=_ivk.lin;exact q3 N O S
         · have N:=jl h3 (q6 M _0 H K E F);have O:=fW h4 (q7 N _0 H K E F M);have ⟨S,_,_⟩:=_ivk.lin;exact q6 _0 E K N O S
       · have K:=jb h2 (q5 _0 E F I H);have M:=bN h3 (q2 K H);have N:=bN h4 (q3 M _0 K);have O:=bN h5 (q2 N M);exact q2 _s O
     · by_cases I:2≤b.V
       · have K:=jc h2 (q5 _0 E F H I)
         by_cases M:1≤c.B
         · have N:=jk h3 (q5 K M E _0 F);have O:=jm h4 (q4 N K _0 E);have ⟨S,_,_⟩:=_ivk.lin;exact q3 N O S
         · have N:=jl h3 (q5 M K E F _0);have O:=fW h4 (q6 N K _0 E F M);have ⟨S,_,_⟩:=_ivk.lin;exact q6 _0 E K N O S
       · by_cases K:2≤2*b.V
         · have M:=jd h2 (q6 _0 E F H I K);have N:=bN h3 (q2 M _0);have O:=bN h4 (q3 N K M);have S:=bN h5 (q2 O N);exact q2 _s S
         · have M:=je h2 (q5 _0 E F H K);have N:=jn h3 (q5 K M _0 F E);have O:=id h4 (q5 N M _0 F K);have S:=bw h5 (q4 O M N _0);exact q2 _s S
 · by_cases F:1≤b.C
   · by_cases H:b.Q≤b.V
     · have I:=jf h2 (q4 _0 E F H)
       by_cases K:1≤c.B
       · have M:=fU h3 (q5 I _0 E F K)
         by_cases N:g.R+1≤g.Q
         · have O:=eV h4 (q6 M _0 F I N E);have ⟨S,_,_⟩:=_ivk.lin;exact q6 _0 E I M O S
         · have O:=jo h4 (q6 M _0 F I N E);have ⟨S,_,_⟩:=_ivk.lin;exact q6 _0 E I M O S
       · have M:=i0 h3 (q5 I K _0 E F);have N:=ic h4 (q6 M _0 F I E K);have ⟨O,_,_⟩:=_ivk.lin;exact q7 _0 E I K M N O
     · have I:=jg h2 (q4 _0 F E H);have K:=bI h3 (q3 I _0 F);have M:=bI h4 (q4 K _0 E I);have N:=bI h5 (q3 M I K);exact q2 _s N
   · by_cases H:b.Q+1≤b.V
     · have I:=j0 h2 (q4 _0 E F H)
       by_cases K:1≤c.B
       · by_cases M:3≤c.R
         · have N:=jp h3 (q4 I _0 K M);have O:=bN h4 (q3 N _0 I);have S:=bN h5 (q4 O _0 I N);exact q2 _s S
         · have N:=jq h3 (q4 I _0 K M);have O:=bN h4 (q3 N _0 I);have S:=bN h5 (q4 O _0 I N);exact q2 _s S
       · have M:=jr h3 (q3 I K _0);have N:=bE h4 (q4 M _0 I K);have O:=bw h5 (q4 N M _0 I);exact q2 _s O
     · by_cases I:b.Q+1≤2*b.V
       · have K:=jh h2 (q5 _0 E F H I);have M:=bE h3 (q4 K _0 E F);have N:=de h4 (q5 M _0 K F I);have O:=ds h5 (q5 N _0 I K M);exact q2 _s O
       · have K:=ji h2 (q4 _0 E F I);have M:=js h3 (q5 _0 F I K E);have N:=b2 h4 (q4 M _0 F K);have O:=bw h5 (q5 N K M _0 F);exact q2 _s O
set_option maxHeartbeats 0 in
lemma x37{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R135 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:1≤b.F
 · by_cases F:b.R+b.V≤1
   · have H:=jv h2 (q3 _0 E F);have I:=dc h3 (q2 H _0);have K:=dd h4 (q5 I _0 H E F);have M:=bw h5 (q4 K _0 H I);exact q2 _s M
   · have H:=jw h2 (q2 _0 F)
     have I:=bI h3 (q3 H F _0)
     have K:=bE h4 (q3 I _0 H)
     by_cases M:k.Q+k.V≤0
     · have N:=ds h5 (q5 K _0 H I M);exact q2 _s N
     · have N:=bw h5 (q5 K _0 H I M);exact q2 _s N
 · have F:=jx h2 (q2 _0 E);have H:=bE h3 (q3 F _0 E);have I:=de h4 (q3 H _0 F);have K:=df h5 (q4 I _0 F H);exact q2 _s K
set_option maxHeartbeats 0 in
lemma x38{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R136 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:2≤b.R
   · by_cases H:2≤b.U
     · have I:=eU h2 (q4 _0 E F H)
       have K:=eQ h3 (q2 I _0)
       by_cases M:2≤g.U
       · have N:=dC h4 (q4 K _0 I M);have ⟨O,_,_⟩:=_ivk.lin;exact q2 N O
       · have N:=dF h4 (q4 K _0 I M);have ⟨O,_,_⟩:=_ivk.lin;exact q2 N O
     · have I:=fM h2 (q4 _0 E F H)
       by_cases K:1≤c.C
       · by_cases M:2≤c.Q
         · have N:=fr h3 (q4 I _0 K M);have O:=fT h4 (q4 N _0 I K);have ⟨S,_,_⟩:=_ivk.lin;exact q4 I N O S
         · have N:=jC h3 (q4 I _0 K M);have O:=fV h4 (q5 N _0 I K M);have ⟨S,_,_⟩:=_ivk.lin;exact q3 N O S
       · by_cases M:c.R≤c.Q+1
         · have N:=jD h3 (q4 I K _0 M);have O:=bI h4 (q2 N I);have S:=bI h5 (q4 O _0 I N);exact q2 _s S
         · have N:=jE h3 (q4 I K _0 M);have O:=bI h4 (q3 N I M);have S:=bE h5 (q4 O I N _0);exact q2 _s S
   · by_cases H:2≤b.U
     · have I:=jy h2 (q4 _0 E F H)
       by_cases K:c.R+1≤c.U
       · have M:=eP h3 (q5 I _0 E F K)
         by_cases N:g.Q≤g.U
         · have O:=eS h4 (q6 M E F I _0 N);have ⟨S,_,_⟩:=_ivk.lin;exact q5 E I M O S
         · have O:=iQ h4 (q6 M E F I _0 N);have ⟨S,_,_⟩:=_ivk.lin;exact q5 E I M O S
       · have M:=iO h3 (q5 I _0 E F K);have N:=iR h4 (q6 M E F I _0 K);have ⟨O,_,_⟩:=_ivk.lin;exact q4 I M N O
     · have I:=jz h2 (q4 _0 E F H)
       by_cases K:1≤c.C
       · have M:=jF h3 (q6 I _0 K E F H);have N:=jH h4 (q7 M _0 H I K E F);have ⟨O,_,_⟩:=_ivk.lin;exact q6 F I K M N O
       · have M:=jG h3 (q6 I K _0 H F E);have N:=bI h4 (q3 M F I);have O:=bE h5 (q5 N E I K M);exact q2 _s O
 · by_cases F:2≤b.R+b.U
   · have H:=jA h2 (q3 _0 E F)
     by_cases I:c.R≤c.U
     · have K:=f3 h3 (q4 H _0 E I);have M:=iX h4 (q4 K _0 E H);have ⟨N,_,_⟩:=_ivk.lin;exact q4 H K M N
     · have K:=i9 h3 (q4 H _0 E I)
       by_cases M:g.R≤g.V+1
       · have N:=iY h4 (q6 K _0 E H I M);have ⟨O,_,_⟩:=_ivk.lin;exact q6 _0 H K M N O
       · have N:=iZ h4 (q6 K _0 E H I M);have O:=bN h5 (q5 N _0 E H K);exact q2 _s O
   · have H:=jB h2 (q3 _0 E F)
     by_cases I:1≤c.C
     · have K:=ii h3 (q5 H _0 E I F);have M:=fa h4 (q5 K _0 F H I);have N:=bI h5 (q2 M K);exact q2 _s N
     · have K:=jI h3 (q5 H I _0 E F);have M:=bE h4 (q5 K _0 E H I);have N:=de h5 (q6 M _0 E H K I);exact q2 _s N
set_option maxHeartbeats 0 in
lemma x39{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R138 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:1≤b.D
 · by_cases F:b.Q+1≤b.U
   · have H:=jJ h2 (q3 _0 E F)
     by_cases I:2≤c.U
     · have K:=fy h3 (q3 H _0 I);have M:=bE h4 (q3 K H _0);have N:=bw h5 (q4 M K _0 H);exact q2 _s N
     · by_cases K:2≤c.U+c.V
       · have M:=j4 h3 (q4 H _0 I K);have N:=bE h4 (q5 M K H _0 I);have O:=bw h5 (q4 N H M _0);exact q2 _s O
       · have M:=jN h3 (q3 H _0 K);have N:=dc h4 (q3 M H _0);have O:=dw h5 (q5 N H M _0 K);exact q2 _s O
   · have H:=jK h2 (q3 _0 E F);have I:=jO h3 (q3 _0 F H);have K:=bE h4 (q4 I H _0 F);have M:=bw h5 (q5 K F H I _0);exact q2 _s M
 · by_cases F:1≤b.E
   · have H:=jL h2 (q3 _0 E F);have I:=jP h3 (q4 H _0 F E);have K:=bE h4 (q3 I _0 H);have M:=de h5 (q4 K _0 H I);exact q2 _s M
   · have H:=jM h2 (q3 _0 E F);have I:=bE h3 (q4 H _0 E F);have K:=de h4 (q3 I _0 H);have M:=df h5 (q4 K _0 H I);exact q2 _s M
set_option maxHeartbeats 0 in
lemma x40{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R142 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:2≤b.R
   · by_cases H:2≤b.Q
     · have I:=jT h2 (q4 _0 H E F)
       by_cases K:c.R≤c.Q+1
       · have M:=l2 h3 (q4 I _0 H K)
         by_cases N:g.R≤g.Q+g.V+1
         · have O:=l4 h4 (q4 M I _0 N);have ⟨S,_,_⟩:=_ivk.lin;exact q3 M O S
         · have O:=l5 h4 (q4 M I _0 N);have S:=bI h5 (q2 O M);exact q2 _s S
       · have M:=l3 h3 (q4 I _0 H K);have N:=l5 h4 (q5 M I _0 H K);have O:=bI h5 (q2 N M);exact q2 _s O
     · by_cases I:2≤b.Q+b.U
       · by_cases K:2≤b.U
         · have M:=jU h2 (q5 _0 E F H K);have N:=bN h3 (q3 M K _0);have O:=bN h4 (q3 N _0 M);have S:=bN h5 (q2 O N);exact q2 _s S
         · exact q4 _0 H I K
       · have K:=jV h2 (q5 _0 I E F H)
         by_cases M:c.R≤c.Q+1
         · have N:=l6 h3 (q5 K _0 I M H);have O:=bI h4 (q3 N _0 K);have S:=bI h5 (q4 O H K N);exact q2 _s S
         · have N:=l7 h3 (q5 K _0 I H M);have O:=bI h4 (q4 N _0 K M);have S:=bE h5 (q4 O K N H);exact q2 _s S
   · by_cases H:2≤b.Q
     · have I:=jW h2 (q4 _0 H E F);have K:=l8 h3 (q5 I _0 H F E);have M:=jI h4 (q6 K E F I H _0);have N:=bE h5 (q7 M E H I K _0 F);exact q2 _s N
     · by_cases I:2≤b.Q+b.U
       · by_cases K:2≤b.U
         · have M:=jX h2 (q5 _0 E F H K);have N:=l9 h3 (q5 F H M K _0);have O:=l9 h4 (q3 N _0 M);have S:=l9 h5 (q5 O _0 M N E);exact q2 _s S
         · exact q4 _0 H I K
       · have K:=jY h2 (q4 _0 E F I);have M:=la h3 (q6 K _0 I F E H);have N:=bx h4 (q2 M K);have O:=bA h5 (q4 N F K M);exact q2 _s O
 · by_cases F:1≤b.C
   · have H:=jZ h2 (q3 _0 E F);have I:=lb h3 (q4 H _0 E F);have K:=lc h4 (q5 I _0 F H E);have M:=b2 h5 (q5 K _0 E H I);exact q2 _s M
   · by_cases H:1≤b.D
     · have I:=l0 h2 (q4 _0 E F H);have K:=ld h3 (q4 I _0 H E);have M:=de h4 (q4 K _0 I F);have N:=ds h5 (q4 M _0 I K);exact q2 _s N
     · have I:=l1 h2 (q4 _0 E F H);have K:=le h3 (q5 I _0 E H F);have M:=lf h4 (q5 K _0 E I F);have N:=dd h5 (q6 M _0 I K E F);exact q2 _s N
set_option maxHeartbeats 0 in
lemma x42{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R149 a b) (_1:R387 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤c.B
 · by_cases F:2≤c.R
   · by_cases H:2≤c.U
     · have I:=eO h3 (q4 _1 E F H);have K:=eO h4 (q2 I _1);have ⟨M,_,_⟩:=_ivk.lin;exact q2 K M
     · have I:=iN h3 (q4 _1 E F H)
       by_cases K:2≤g.Q
       · have M:=eU h4 (q3 I _1 K);have ⟨N,_,_⟩:=_ivk.lin;exact q4 _1 I M N
       · have M:=iP h4 (q3 I _1 K);have ⟨N,_,_⟩:=_ivk.lin;exact q4 _1 I M N
   · by_cases H:2≤c.U
     · have I:=iL h3 (q4 _1 E F H)
       by_cases K:2≤g.U
       · have M:=eO h4 (q3 I _1 K);have ⟨N,_,_⟩:=_ivk.lin;exact q2 M N
       · have M:=iN h4 (q3 I _1 K);have ⟨N,_,_⟩:=_ivk.lin;exact q2 M N
     · have I:=lz h3 (q4 _1 E F H);have K:=lB h4 (q7 I _1 _s _0 F E H);have ⟨M,_,_⟩:=_ivk.lin;exact q4 _1 I K M
 · by_cases F:2≤c.R+c.U
   · have H:=iM h3 (q3 _1 E F)
     by_cases I:2≤g.U
     · have K:=dC h4 (q3 H _1 I);have ⟨M,_,_⟩:=_ivk.lin;exact q2 K M
     · have K:=dF h4 (q3 H _1 I);have ⟨M,_,_⟩:=_ivk.lin;exact q2 K M
   · have H:=lA h3 (q3 _1 E F);have I:=ly h4 (q4 H _1 E F);have ⟨K,_,_⟩:=_ivk.lin;exact q4 _1 H I K
set_option maxHeartbeats 0 in
lemma x43{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R149 a b) (_1:R391 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤c.B
 · by_cases F:3≤c.R
   · by_cases H:2≤c.U
     · have I:=dC h3 (q4 _1 E F H);have K:=eO h4 (q2 I _1);have ⟨M,_,_⟩:=_ivk.lin;exact q2 K M
     · have I:=dF h3 (q4 _1 E F H)
       by_cases K:2≤g.Q
       · by_cases M:2≤g.V
         · have N:=eU h4 (q4 I _1 K M);have ⟨O,_,_⟩:=_ivk.lin;exact q3 M N O
         · have N:=fb h4 (q4 I _1 K M);have O:=bN h5 (q1 N);exact q2 _s O
       · by_cases M:2≤g.V
         · have N:=iP h4 (q4 I _1 K M);have ⟨O,_,_⟩:=_ivk.lin;exact q3 M N O
         · have N:=fe h4 (q4 I _1 K M);have O:=bN h5 (q1 N);exact q2 _s O
   · by_cases H:2≤c.U
     · have I:=dX h3 (q4 _1 E F H);have K:=iS h4 (q4 I _1 _s _0);have ⟨M,_,_⟩:=_ivk.lin;exact q6 _s _0 _1 I K M
     · have I:=ea h3 (q4 _1 E F H)
       by_cases K:g.R≤g.Q
       · have M:=lJ h4 (q5 I _1 _s _0 K);have ⟨N,_,_⟩:=_ivk.lin;exact q7 _s _0 _1 I K M N
       · have M:=iW h4 (q5 I _1 _s _0 K);have N:=bN h5 (q5 M _s _0 _1 I);exact q2 _s N
 · by_cases F:2≤c.U
   · have H:=lH h3 (q3 _1 E F)
     by_cases I:g.R≤g.U+1
     · have K:=lK h4 (q6 H _1 _s _0 E I);have ⟨M,_,_⟩:=_ivk.lin;exact q6 _s _0 _1 H K M
     · have K:=lL h4 (q6 H _1 _s _0 E I);have ⟨M,_,_⟩:=_ivk.lin;exact q6 _s _0 _1 H K M
   · have H:=lI h3 (q3 _1 E F)
     by_cases I:g.R≤g.Q+1
     · have K:=lM h4 (q7 H _1 _s _0 E I F);have ⟨M,_,_⟩:=_ivk.lin;exact q7 _s _0 _1 H I K M
     · have K:=iZ h4 (q7 H _1 _s _0 E I F);have M:=bN h5 (q5 K _s _0 _1 H);exact q2 _s M
set_option maxHeartbeats 0 in
lemma x44{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R149 a b) (_1:R393 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:1≤c.B
 · by_cases F:3≤c.R
   · have H:=iQ h3 (q5 _1 E F _s _0)
     by_cases I:g.R≤g.Q
     · have K:=iU h4 (q5 _s _0 _1 H I);have M:=bN h5 (q5 K _s _0 _1 H);exact q2 _s M
     · have K:=iW h4 (q5 _s _0 _1 H I);have M:=bN h5 (q5 K _s _0 _1 H);exact q2 _s M
   · have H:=lN h3 (q5 _1 E F _s _0);have I:=jb h4 (q5 _s _0 _1 H F);have K:=bN h5 (q4 I _1 F H);exact q2 _s K
 · have F:=lO h3 (q4 _1 E _s _0);have H:=lP h4 (q5 F _s _0 _1 E);have I:=bN h5 (q5 H _s _0 _1 F);exact q2 _s I
set_option maxHeartbeats 0 in
lemma x41{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R149 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:2≤b.R
   · by_cases H:2≤b.U
     · by_cases I:2≤b.V
       · have K:=lj h2 (q5 _0 _s F H I)
         by_cases M:1≤c.B
         · have N:=eO h3 (q2 K M);have O:=eO h4 (q2 N K);have ⟨S,_,_⟩:=_ivk.lin;exact q2 O S
         · have N:=eP h3 (q2 M K)
           by_cases O:g.Q≤g.U
           · have S:=eS h4 (q4 N K M O);have ⟨T,_,_⟩:=_ivk.lin;exact q4 K N S T
           · have S:=iQ h4 (q4 N K M O);have ⟨T,_,_⟩:=_ivk.lin;exact q4 K N S T
       · have K:=lk h2 (q5 _0 _s F H I);have M:=bN h3 (q1 K);have N:=bN h4 (q4 M _s _0 K);have O:=bN h5 (q2 N M);exact q2 _s O
     · by_cases I:2≤b.V
       · have K:=ll h2 (q5 _0 _s F H I)
         by_cases M:1≤c.B
         · by_cases N:2≤c.Q
           · have O:=eO h3 (q5 K M N _s _0);have S:=eO h4 (q4 O _s _0 K);have ⟨T,_,_⟩:=_ivk.lin;exact q2 S T
           · have O:=fd h3 (q5 K M N _s _0);have S:=jk h4 (q5 O _s _0 K N);have ⟨T,_,_⟩:=_ivk.lin;exact q3 O S T
         · by_cases N:c.R+1≤c.Q
           · have O:=eP h3 (q5 M K _s _0 N);have S:=lx h4 (q5 O K M _s _0);have ⟨T,_,_⟩:=_ivk.lin;exact q4 K O S T
           · have O:=fh h3 (q5 M K _s _0 N);have S:=ly h4 (q6 O K M _s _0 N);have ⟨T,_,_⟩:=_ivk.lin;exact q4 K O S T
       · have K:=lm h2 (q5 _0 _s F H I)
         have M:=bN h3 (q1 K)
         by_cases N:g.V≤0
         · have O:=bM h4 (q3 M N K);have S:=bQ h5 (q3 O K M);exact q2 _s S
         · have O:=bN h4 (q2 M N);have S:=bN h5 (q2 O M);exact q2 _s S
   · by_cases H:2≤b.U
     · by_cases I:2≤b.V
       · have _1:=ln h2 (q6 _0 _s E F H I);exact x42 _c _s hne _0 _1
       · have K:=lo h2 (q6 _0 _s E F H I);have M:=bN h3 (q1 K);have N:=bN h4 (q4 M _s _0 K);have O:=bN h5 (q2 N M);exact q2 _s O
     · by_cases I:2≤b.V
       · have K:=lp h2 (q6 _0 _s E F H I)
         by_cases M:1≤c.B
         · by_cases N:2≤c.R
           · have O:=lC h3 (q5 K M N _s _0);have S:=jk h4 (q4 _s _0 K O);have ⟨T,_,_⟩:=_ivk.lin;exact q5 _0 K O S T
           · have O:=lD h3 (q5 K M N _s _0);have S:=lF h4 (q6 _s _0 K O M N);have ⟨T,_,_⟩:=_ivk.lin;exact q5 _0 K O S T
         · have N:=lE h3 (q4 K M _s _0);have O:=lG h4 (q5 N _s _0 K M);have ⟨S,_,_⟩:=_ivk.lin;exact q5 _0 K N O S
       · have K:=lq h2 (q6 _0 _s E F H I);have M:=bN h3 (q1 K);have N:=bN h4 (q3 M F K);have O:=bN h5 (q2 N M);exact q2 _s O
 · by_cases F:2≤b.R+b.U
   · by_cases H:2≤b.R+b.V
     · have _1:=lr h2 (q5 _0 E _s F H);exact x43 _c _s hne _0 _1
     · have I:=lt h2 (q5 _0 E _s F H);have K:=bE h3 (q3 I _0 E);have M:=bw h4 (q5 K _0 E I _s);have N:=bx h5 (q5 M _s _0 I K);exact q2 _s N
   · by_cases H:2≤b.R+b.V
     · have _1:=lu h2 (q5 _0 E _s F H);exact x44 _c _s hne _0 _1
     · have I:=lw h2 (q5 _0 E _s F H);have K:=bE h3 (q3 I _0 E);have M:=bw h4 (q4 K I _s _0);have N:=bv h5 (q7 M _s _0 I K F H);exact q2 _s N
set_option maxHeartbeats 0 in
lemma x46{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R151 a b) (_1:R414 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤c.B
 · by_cases F:2≤c.R
   · by_cases H:2≤c.U
     · have I:=lU h3 (q4 _1 _0 F H);have K:=eP h4 (q3 I _0 _1);have ⟨M,_,_⟩:=_ivk.lin;exact q3 I K M
     · have I:=lV h3 (q4 _1 _0 F H)
       by_cases K:1≤g.C
       · by_cases M:g.R+1≤g.Q
         · have N:=eP h4 (q5 I _0 _1 K M);have ⟨O,_,_⟩:=_ivk.lin;exact q3 I N O
         · have N:=fh h4 (q5 I _0 _1 K M);have ⟨O,_,_⟩:=_ivk.lin;exact q3 I N O
       · by_cases M:1≤g.Q
         · have N:=i1 h4 (q6 I K _0 _1 H M);have ⟨O,_,_⟩:=_ivk.lin;exact q5 _0 _1 I N O
         · have N:=i2 h4 (q5 I M _0 _1 H);have ⟨O,_,_⟩:=_ivk.lin;exact q5 _0 _1 I N O
   · by_cases H:2≤c.U
     · have I:=lW h3 (q5 _1 _0 E F H)
       by_cases K:2≤g.R+g.U
       · have M:=iM h4 (q5 F I _0 _1 K);have ⟨N,_,_⟩:=_ivk.lin;exact q2 M N
       · have M:=lA h4 (q5 F I _0 _1 K);have ⟨N,_,_⟩:=_ivk.lin;exact q2 M N
     · have I:=lX h3 (q5 _1 _0 E F H)
       by_cases K:1≤g.C
       · have M:=lE h4 (q6 F I _0 _1 K H);have ⟨N,_,_⟩:=_ivk.lin;exact q4 H I M N
       · have M:=jJ h4 (q6 F I K _0 _1 H);have ⟨N,_,_⟩:=_ivk.lin;exact q5 _0 _1 I M N
 · by_cases F:2≤c.R+c.U
   · have H:=lY h3 (q4 _1 E _0 F)
     by_cases I:2≤g.U
     · have K:=lH h4 (q5 H _0 _1 E I);have ⟨M,_,_⟩:=_ivk.lin;exact q2 K M
     · have K:=lI h4 (q5 H _0 _1 E I);have ⟨M,_,_⟩:=_ivk.lin;exact q2 K M
   · have H:=lZ h3 (q4 _1 E _0 F)
     by_cases I:1≤g.C
     · have K:=lO h4 (q6 H _0 _1 E I F);have ⟨M,_,_⟩:=_ivk.lin;exact q5 _1 E H K M
     · have K:=m0 h4 (q6 H I _0 _1 E F);have ⟨M,_,_⟩:=_ivk.lin;exact q5 _0 _1 H K M
set_option maxHeartbeats 0 in
lemma x45{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R151 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤b.D
 · by_cases F:b.Q≤b.V
   · have _1:=lQ h2 (q4 _s _0 E F);exact x46 _c _s hne _0 _1
   · have H:=lR h2 (q4 _s _0 E F);have I:=b2 h3 (q3 H _0 _s);have K:=bw h4 (q3 I _0 H);have M:=bx h5 (q2 K I);exact q2 _s M
 · by_cases F:b.U+1≤b.V
   · have H:=lS h2 (q4 _s _0 E F)
     by_cases I:1≤c.B
     · by_cases K:2≤c.R
       · have M:=ma h3 (q5 H _s _0 E K)
         by_cases N:g.R+1≤g.Q
         · have O:=jl h4 (q6 M _0 H N _s E);have ⟨S,_,_⟩:=_ivk.lin;exact q5 _0 H M O S
         · have O:=me h4 (q6 M _0 H N _s E);have ⟨S,_,_⟩:=_ivk.lin;exact q5 _0 H M O S
       · have M:=mb h3 (q6 H _s _0 E I K);have N:=mf h4 (q6 K M _s _0 H E);have ⟨O,_,_⟩:=_ivk.lin;exact q4 H M N O
     · have K:=mc h3 (q5 H I _s _0 E);have M:=mg h4 (q6 K _s _0 H I E);have N:=ld h5 (q7 M _s _0 H I K E);exact q2 _s N
   · have H:=lT h2 (q4 _s _0 E F);have I:=dd h3 (q5 H _s _0 E F);have K:=bw h4 (q4 I H _s _0);have M:=bv h5 (q7 K _0 H I _s E F);exact q2 _s M
set_option maxHeartbeats 0 in
lemma x48{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R152 a b) (_1:R437 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:1≤c.B
 · by_cases F:3≤c.R
   · have H:=mz h3 (q5 _1 _s _0 E F)
     by_cases I:g.R≤g.Q
     · have K:=iU h4 (q5 _1 H _0 _s I);have M:=bN h5 (q4 K _0 _1 H);exact q2 _s M
     · have K:=iW h4 (q5 _1 H _0 _s I);have M:=bN h5 (q4 K _0 _1 H);exact q2 _s M
   · have H:=mA h3 (q5 _1 _s _0 E F);have I:=mC h4 (q5 _1 H _0 _s F);have K:=bN h5 (q5 I _0 _1 H F);exact q2 _s K
 · have F:=mB h3 (q4 _1 E _s _0);have H:=mD h4 (q5 F _1 _0 _s E);have I:=bN h5 (q5 H _0 _1 F E);exact q2 _s I
set_option maxHeartbeats 0 in
lemma x47{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R152 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:2≤b.R
   · by_cases H:b.U≤b.V
     · have I:=mh h2 (q4 _0 _s F H)
       by_cases K:1≤c.B
       · have M:=mr h3 (q4 _s _0 I K);have N:=mr h4 (q3 I M _0);have ⟨O,_,_⟩:=_ivk.lin;exact q3 M N O
       · have M:=ms h3 (q4 K _s _0 I);have N:=iQ h4 (q4 M I _0 K);have ⟨O,_,_⟩:=_ivk.lin;exact q4 I M N O
     · by_cases I:b.U≤2*b.V
       · have K:=mi h2 (q5 _0 _s F H I);have M:=bN h3 (q2 K _0);have N:=bN h4 (q3 M I K);have O:=bN h5 (q2 N M);exact q2 _s O
       · have K:=mj h2 (q4 _0 _s F I)
         by_cases M:2≤c.R+c.Q
         · by_cases N:2≤c.Q
           · have O:=f0 h3 (q5 _s _0 I K N);have S:=mt h4 (q5 O _0 K _s I);have ⟨T,_,_⟩:=_ivk.lin;exact q4 K O S T
           · have O:=f1 h3 (q6 _s _0 I K M N);have S:=mu h4 (q6 O _0 K _s I N);have ⟨T,_,_⟩:=_ivk.lin;exact q3 O S T
         · have N:=f2 h3 (q4 K M _s _0);have O:=mv h4 (q5 N _0 K _s M);have S:=bN h5 (q4 O K M N);exact q2 _s S
   · by_cases H:b.U≤b.V
     · have I:=ml h2 (q5 _0 _s E F H)
       by_cases K:1≤c.B
       · by_cases M:2≤c.R
         · have N:=iN h3 (q6 _s _0 I K M F)
           by_cases O:2≤g.Q
           · have S:=eU h4 (q5 N _0 I O _s);have ⟨T,_,_⟩:=_ivk.lin;exact q5 _0 I N S T
           · have S:=iP h4 (q5 N _0 I O _s);have ⟨T,_,_⟩:=_ivk.lin;exact q5 _0 I N S T
         · have N:=lz h3 (q6 _s _0 I K M F);have O:=mw h4 (q6 N _0 I K _s M);have ⟨S,_,_⟩:=_ivk.lin;exact q5 _0 I N O S
       · have M:=lA h3 (q5 F I K _s _0);have N:=mu h4 (q6 M _0 I _s F K);have ⟨O,_,_⟩:=_ivk.lin;exact q5 _0 I M N O
     · by_cases I:b.U≤2*b.V
       · have K:=mm h2 (q6 _0 _s E F H I);have M:=bN h3 (q2 K _0);have N:=bN h4 (q3 M I K);have O:=bN h5 (q2 N M);exact q2 _s O
       · have K:=mn h2 (q5 _0 _s E F I);have M:=mx h3 (q5 _s _0 F I K);have N:=my h4 (q5 M F K _0 _s);have O:=bN h5 (q4 N F K M);exact q2 _s O
 · by_cases F:b.U≤b.V
   · have _1:=mo h2 (q4 _0 E _s F);exact x48 _c _s hne _0 _1
   · by_cases H:b.U≤2*b.V
     · have I:=mp h2 (q5 _0 E _s F H);have K:=ld h3 (q4 I _0 _s E);have M:=bw h4 (q4 K _0 I H);have N:=bx h5 (q5 M _0 H I K);exact q2 _s N
     · have I:=mq h2 (q4 _0 E _s H);have K:=mE h3 (q5 _s _0 H I E);have M:=mF h4 (q6 K _s _0 E H I);have N:=bN h5 (q6 M I K _s _0 E);exact q2 _s N
set_option maxHeartbeats 0 in
lemma x49{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R155 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:2≤b.R
   · by_cases H:2≤b.U
     · have I:=lk h2 (q4 _0 _s F H);have K:=bN h3 (q1 I);have M:=bN h4 (q3 K _0 I);have N:=bN h5 (q2 M K);exact q2 _s N
     · by_cases I:2≤b.U+b.V
       · have K:=mG h2 (q5 _0 _s F H I)
         have M:=bN h3 (q2 K I)
         by_cases N:g.V≤0
         · have O:=bM h4 (q3 M N K);have S:=bQ h5 (q3 O K M);exact q2 _s S
         · have O:=bN h4 (q2 M N);have S:=bN h5 (q2 O M);exact q2 _s S
       · have K:=mH h2 (q4 _0 _s F I)
         by_cases M:c.Q≤1
         · have N:=fA h3 (q2 K M);have O:=bx h4 (q2 N K);have S:=bA h5 (q3 O K N);exact q2 _s S
         · have N:=fC h3 (q2 K M);have O:=bI h4 (q3 N K M);have S:=bI h5 (q3 O K N);exact q2 _s S
   · by_cases H:2≤b.U
     · have I:=lo h2 (q5 _0 _s E F H);have K:=bN h3 (q1 I);have M:=bN h4 (q3 K _0 I);have N:=bN h5 (q2 M K);exact q2 _s N
     · by_cases I:2≤b.U+b.V
       · have K:=mI h2 (q6 _0 _s E F H I);have M:=bN h3 (q2 K I);have N:=bN h4 (q3 M F K);have O:=bN h5 (q2 N M);exact q2 _s O
       · have K:=mJ h2 (q5 _0 _s E F I);have M:=ju h3 (q2 F K);have N:=bw h4 (q3 M K F);have O:=bv h5 (q4 N F K M);exact q2 _s O
 · by_cases F:2≤b.R+b.U
   · have H:=lt h2 (q4 _0 E _s F);have I:=bE h3 (q3 H _0 E);have K:=bw h4 (q4 I _0 E H);have M:=bx h5 (q4 K _0 H I);exact q2 _s M
   · by_cases H:2≤b.R+b.U+b.V
     · have I:=mK h2 (q5 _0 E _s F H);have K:=bE h3 (q6 I H _s _0 E F);have M:=bw h4 (q4 K I _0 E);have N:=bv h5 (q5 M _0 E I K);exact q2 _s N
     · have I:=mL h2 (q4 _0 E _s H);have K:=dc h3 (q1 I);have M:=dw h4 (q4 K I _0 E);have N:=bI h5 (q3 M I K);exact q2 _s N
set_option maxHeartbeats 0 in
lemma x50{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R158 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:2≤b.R
   · have H:=mO h2 (q3 _0 _s F)
     by_cases I:c.Q≤1
     · have K:=fA h3 (q3 H _0 I);have M:=bv h4 (q4 K H _s _0);have N:=bo h5 (q3 M H K);exact q2 _s N
     · have K:=fC h3 (q3 H _0 I);have M:=bE h4 (q5 K H _s _0 I);have N:=bw h5 (q4 M I K H);exact q2 _s N
   · have H:=mP h2 (q4 _0 _s E F);have I:=ju h3 (q3 F H _0);have K:=de h4 (q5 I H _s _0 F);have M:=df h5 (q6 K _0 F H I _s);exact q2 _s M
 · have F:=mQ h2 (q3 _0 E _s);have H:=dc h3 (q2 F _0);have I:=dd h4 (q5 H F _s _0 E);have K:=bw h5 (q4 I _0 F H);exact q2 _s K
set_option maxHeartbeats 0 in
lemma x51{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_8 a) (hne:b≠a) (_0:R162 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:b.R≤1
 · by_cases F:b.V≤0
   · have H:=b1 h2 (q3 _0 F E);have I:=bo h3 (q3 H _s _0);have K:=bu h4 (q3 I H _0);have M:=bv h5 (q5 K H I _s _0);exact q2 _s M
   · have H:=b2 h2 (q3 _0 E F)
     have I:=bw h3 (q3 H F _0)
     have K:=bx h4 (q2 I H)
     by_cases M:k.V≤0
     · have N:=bz h5 (q2 K M);exact q2 _s N
     · have N:=bA h5 (q2 K M);exact q2 _s N
 · by_cases F:b.V≤0
   · have H:=b4 h2 (q3 _0 F E);have I:=bA h3 (q3 H _s _0);have K:=bu h4 (q3 I H _0);have M:=bx h5 (q5 K H I _s _0);exact q2 _s M
   · have H:=b5 h2 (q3 _0 E F)
     have I:=bI h3 (q2 H F)
     have K:=bI h4 (q3 I E H)
     by_cases M:k.V≤0
     · have N:=bx h5 (q2 K M);exact q2 _s N
     · have N:=bI h5 (q2 K M);exact q2 _s N
set_option maxHeartbeats 0 in
lemma x52{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R383 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤b.B
 · have F:=eO h2 (q2 _0 E)
   have H:=eO h3 (q2 F _0)
   by_cases I:1≤g.B
   · have K:=eO h4 (q2 H I);have ⟨M,_,_⟩:=_ivk.lin;exact q2 K M
   · have K:=eQ h4 (q2 I H);have ⟨M,_,_⟩:=_ivk.lin;exact q2 K M
 · have F:=eP h2 (q2 E _0)
   by_cases H:c.Q≤c.U
   · have I:=eS h3 (q4 F _0 E H)
     by_cases K:1≤g.B
     · have M:=eU h4 (q5 _0 E F I K);have ⟨N,_,_⟩:=_ivk.lin;exact q5 _0 F I M N
     · have M:=eV h4 (q5 K _0 E F I);have ⟨N,_,_⟩:=_ivk.lin;exact q5 _0 F I M N
   · have I:=iQ h3 (q4 F _0 E H)
     by_cases K:1≤g.B
     · have M:=fb h4 (q6 _0 E F I K H);have N:=bN h5 (q1 M);exact q2 _s N
     · have M:=fg h4 (q6 K _0 E F I H);have N:=bI h5 (q2 M I);exact q2 _s N
set_option maxHeartbeats 0 in
lemma x53{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R476 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤b.D
 · by_cases F:1≤b.Q
   · have H:=eY h2 (q3 _0 E F)
     by_cases I:2≤c.V
     · have K:=dC h3 (q3 H _0 I)
       by_cases M:1≤g.B
       · have N:=eO h4 (q2 K M);have ⟨O,_,_⟩:=_ivk.lin;exact q2 N O
       · have N:=eP h4 (q2 M K);have ⟨O,_,_⟩:=_ivk.lin;exact q3 K N O
     · have K:=dD h3 (q3 H _0 I);have M:=bN h4 (q1 K);have N:=bN h5 (q3 M H K);exact q2 _s N
   · have H:=eZ h2 (q3 _0 F E)
     by_cases I:2≤c.U
     · have K:=dD h3 (q4 H _0 F I);have M:=bN h4 (q1 K);have N:=bN h5 (q4 M F H K);exact q2 _s N
     · have K:=j2 h3 (q5 H _0 F I E)
       have M:=bN h4 (q4 K _0 E H)
       by_cases N:k.V≤0
       · have O:=bM h5 (q3 M N K);exact q2 _s O
       · have O:=bN h5 (q2 M N);exact q2 _s O
 · by_cases F:2≤b.R+b.Q
   · by_cases H:2≤b.Q
     · have I:=f0 h2 (q3 _0 E H)
       have K:=lx h3 (q3 I _0 E)
       by_cases M:1≤g.B
       · have N:=eU h4 (q5 _0 E I K M);have ⟨O,_,_⟩:=_ivk.lin;exact q5 _0 I K N O
       · have N:=eV h4 (q5 M _0 E I K);have ⟨O,_,_⟩:=_ivk.lin;exact q5 _0 I K N O
     · have I:=f1 h2 (q4 _0 E F H)
       have K:=ly h3 (q4 I _0 E H)
       by_cases M:g.R+1≤g.Q
       · have N:=fg h4 (q6 K I _0 M E H);have O:=bI h5 (q2 N K);exact q2 _s O
       · have N:=fi h4 (q4 K I _0 M);have O:=bI h5 (q2 N K);exact q2 _s O
   · have H:=f2 h2 (q3 _0 E F);have I:=o4 h3 (q4 H _0 E F);have K:=bN h4 (q4 I _0 F H);have M:=bN h5 (q4 K _0 H I);exact q2 _s M
set_option maxHeartbeats 0 in
lemma x54{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R385 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:2≤b.Q
   · have H:=eO h2 (q4 _0 E F _s)
     by_cases I:1≤c.B
     · have K:=eO h3 (q2 H I)
       by_cases M:1≤g.B
       · have N:=eO h4 (q2 K M);have ⟨O,_,_⟩:=_ivk.lin;exact q2 N O
       · have N:=eQ h4 (q2 M K);have ⟨O,_,_⟩:=_ivk.lin;exact q2 N O
     · have K:=eQ h3 (q2 I H)
       by_cases M:1≤g.B
       · have N:=fS h4 (q5 K M _0 H _s);have ⟨O,_,_⟩:=_ivk.lin;exact q5 _0 H K N O
       · have N:=fT h4 (q5 K M _0 H _s);have ⟨O,_,_⟩:=_ivk.lin;exact q5 _0 H K N O
   · have H:=fd h2 (q4 _0 E F _s)
     by_cases I:1≤c.B
     · have K:=jk h3 (q5 H I _0 _s F);have M:=jm h4 (q3 K H _0);have ⟨N,_,_⟩:=_ivk.lin;exact q3 K M N
     · have K:=o5 h3 (q5 I H _0 _s F);have M:=fO h4 (q3 K H _0);have ⟨N,_,_⟩:=_ivk.lin;exact q2 M N
 · by_cases F:b.R+1≤b.Q
   · have H:=eP h2 (q4 E _0 _s F)
     by_cases I:1≤c.B
     · have K:=lx h3 (q5 H _0 E I _s)
       by_cases M:1≤g.B
       · have N:=eU h4 (q6 _s _0 H K M E);have ⟨O,_,_⟩:=_ivk.lin;exact q5 _0 H K N O
       · have N:=eV h4 (q6 M _s _0 H K E);have ⟨O,_,_⟩:=_ivk.lin;exact q5 _0 H K N O
     · have K:=o6 h3 (q5 H I _0 E _s)
       by_cases M:1≤g.B
       · have N:=o7 h4 (q6 K _s _0 H M E);have ⟨O,_,_⟩:=_ivk.lin;exact q5 _0 H K N O
       · have N:=fv h4 (q6 K M _s _0 H E);have ⟨O,_,_⟩:=_ivk.lin;exact q5 _0 H K N O
   · have H:=fh h2 (q4 E _0 _s F)
     by_cases I:1≤c.B
     · have K:=ly h3 (q6 H _0 E I _s F);have M:=fg h4 (q7 K _0 E H I _s F);have N:=bI h5 (q2 M K);exact q2 _s N
     · have K:=jH h3 (q6 H I _0 E _s F);have M:=fX h4 (q7 K _0 E H _s F I);have N:=bI h5 (q5 M _0 E H K);exact q2 _s N
set_option maxHeartbeats 0 in
lemma x56{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R478 a b) (_1:R289 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:2≤c.Q
 · by_cases F:2≤c.V
   · have H:=eO h3 (q4 _1 _0 E F)
     by_cases I:1≤g.B
     · have K:=eO h4 (q2 H I);have ⟨M,_,_⟩:=_ivk.lin;exact q2 K M
     · have K:=eQ h4 (q2 I H);have ⟨M,_,_⟩:=_ivk.lin;exact q2 K M
   · by_cases H:2≤2*c.V
     · have I:=fb h3 (q5 _1 _0 E F H);have K:=bN h4 (q1 I);have M:=bN h5 (q4 K _0 _1 I);exact q2 _s M
     · have I:=fc h3 (q4 _1 _0 E H);have K:=o8 h4 (q3 I _1 _0);have ⟨M,_,_⟩:=_ivk.lin;exact q5 _0 _1 I K M
 · by_cases F:2≤c.V
   · have H:=fd h3 (q4 _1 _0 E F)
     by_cases I:1≤g.B
     · have K:=eU h4 (q3 H I _1);have ⟨M,_,_⟩:=_ivk.lin;exact q3 H K M
     · have K:=fr h4 (q3 I H _1);have ⟨M,_,_⟩:=_ivk.lin;exact q3 H K M
   · by_cases H:2≤2*c.V
     · have I:=fe h3 (q5 _1 _0 E F H);have K:=bN h4 (q1 I);have M:=bN h5 (q4 K _0 _1 I);exact q2 _s M
     · have I:=ff h3 (q4 _1 _0 E H);have K:=o9 h4 (q4 H I _1 _0);have ⟨M,_,_⟩:=_ivk.lin;exact q3 I K M
set_option maxHeartbeats 0 in
lemma x55{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R478 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:2≤b.U
   · have H:=eO h2 (q3 _0 E F)
     have I:=eO h3 (q2 H _0)
     by_cases K:1≤g.B
     · have M:=eO h4 (q2 I K);have ⟨N,_,_⟩:=_ivk.lin;exact q2 M N
     · have M:=eQ h4 (q2 K I);have ⟨N,_,_⟩:=_ivk.lin;exact q2 M N
   · have _1:=iN h2 (q3 _0 E F);exact x56 _c _s hne _0 _1
 · by_cases F:b.R+1≤b.U
   · have H:=eP h2 (q3 E _0 F)
     by_cases I:c.Q≤c.U
     · have K:=eS h3 (q4 H _0 E I)
       by_cases M:1≤g.B
       · have N:=eU h4 (q5 _0 E H K M);have ⟨O,_,_⟩:=_ivk.lin;exact q5 _0 H K N O
       · have N:=eV h4 (q5 M _0 E H K);have ⟨O,_,_⟩:=_ivk.lin;exact q5 _0 H K N O
     · have K:=iQ h3 (q4 H _0 E I)
       by_cases M:1≤g.B
       · have N:=j9 h4 (q6 _0 E H K M I);have O:=bN h5 (q4 N _0 H K);exact q2 _s O
       · have N:=oa h4 (q6 M _0 E H K I);have O:=bI h5 (q4 N _0 H K);exact q2 _s O
   · have H:=iO h2 (q3 E _0 F)
     by_cases I:2≤c.V
     · have K:=dK h3 (q5 H _0 E F I)
       by_cases M:1≤g.B
       · have N:=jk h4 (q5 K M _0 H E);have ⟨O,_,_⟩:=_ivk.lin;exact q3 K N O
       · have N:=jl h4 (q5 M K _0 H E);have ⟨O,_,_⟩:=_ivk.lin;exact q3 K N O
     · by_cases K:2≤2*c.V
       · have M:=dL h3 (q6 H _0 E F I K);have N:=bN h4 (q1 M);have O:=bN h5 (q3 N K M);exact q2 _s O
       · have M:=dM h3 (q5 H _0 E F K);have N:=jn h4 (q4 M H _0 E);have ⟨O,_,_⟩:=_ivk.lin;exact q3 M N O
set_option maxHeartbeats 0 in
lemma x58{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R480 a b) (_1:R180 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:c.R≤c.U+1
 · by_cases F:c.R≤c.V+1
   · have H:=lK h3 (q4 _1 _0 E F)
     by_cases I:1≤g.B
     · have K:=j8 h4 (q4 _0 _1 H I);have ⟨M,_,_⟩:=_ivk.lin;exact q5 _0 _1 H K M
     · have K:=om h4 (q4 I _0 _1 H);have ⟨M,_,_⟩:=_ivk.lin;exact q5 _0 _1 H K M
   · have H:=ok h3 (q4 _1 _0 E F);have I:=bN h4 (q3 H _0 _1);have K:=bN h5 (q3 I _1 H);exact q2 _s K
 · by_cases F:c.R≤c.V+1
   · have H:=lL h3 (q4 _1 _0 E F)
     by_cases I:1≤g.B
     · have K:=iP h4 (q5 _0 _1 H I E);have ⟨M,_,_⟩:=_ivk.lin;exact q5 _0 _1 H K M
     · have K:=on h4 (q5 I _0 _1 H E);have ⟨M,_,_⟩:=_ivk.lin;exact q5 _0 _1 H K M
   · have H:=ol h3 (q4 _1 _0 E F);have I:=oo h4 (q5 _0 _1 E F H);have K:=bM h5 (q4 I _0 _1 H);exact q2 _s K
set_option maxHeartbeats 0 in
lemma x57{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R480 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤b.D
 · by_cases F:1≤b.Q
   · by_cases H:2≤b.U
     · have _1:=eY h2 (q4 _0 E F H);exact x58 _c _s hne _0 _1
     · have I:=ob h2 (q4 _0 E F H)
       by_cases K:c.U≤c.V
       · have M:=mt h3 (q4 I _0 H K)
         by_cases N:1≤g.B
         · have O:=ot h4 (q5 _0 H I M N);have ⟨S,_,_⟩:=_ivk.lin;exact q5 _0 I M O S
         · have O:=ou h4 (q5 N _0 H I M);have ⟨S,_,_⟩:=_ivk.lin;exact q5 _0 I M O S
       · by_cases M:c.U≤2*c.V
         · have N:=oq h3 (q5 I _0 H K M);have O:=bN h4 (q4 N _0 H I);have S:=bN h5 (q3 O M N);exact q2 _s S
         · have N:=os h3 (q4 I _0 H M);have O:=ov h4 (q5 _0 I M N H);have ⟨S,_,_⟩:=_ivk.lin;exact q5 _0 I N O S
   · by_cases H:2≤b.Q+b.U
     · have I:=eZ h2 (q4 _0 F E H)
       by_cases K:c.R≤c.U+1
       · have M:=ok h3 (q4 I _0 F K);have N:=bN h4 (q3 M _0 I);have O:=bN h5 (q4 N F I M);exact q2 _s O
       · by_cases M:c.R≤c.U+c.V+1
         · have N:=ow h3 (q5 I _0 F K M);have O:=oo h4 (q4 N _0 I M);have S:=bM h5 (q5 O _0 I M N);exact q2 _s S
         · have N:=ox h3 (q4 I _0 F M);have O:=fA h4 (q4 N _0 I F);have S:=bv h5 (q6 O _0 F I N M);exact q2 _s S
     · have I:=oc h2 (q4 _0 F E H);have K:=oy h3 (q4 _0 F I H);have M:=fz h4 (q3 K I H);have N:=bz h5 (q3 M I K);exact q2 _s N
 · by_cases F:2≤b.R+b.Q
   · by_cases H:2≤b.Q
     · by_cases I:1≤b.U
       · have K:=od h2 (q4 _0 E H I)
         have M:=oz h3 (q4 K _0 E I)
         by_cases N:1≤g.B
         · have O:=fe h4 (q6 _0 E I K M N);have S:=bN h5 (q1 O);exact q2 _s S
         · have O:=oA h4 (q5 N _0 E K M);have S:=bI h5 (q4 O _0 K M);exact q2 _s S
       · have K:=oe h2 (q3 _0 I H)
         by_cases M:c.U≤c.V
         · have N:=oB h3 (q4 K _0 I M)
           by_cases O:1≤g.B
           · have S:=lB h4 (q5 _0 I K N O);have ⟨T,_,_⟩:=_ivk.lin;exact q5 _0 K N S T
           · have S:=jF h4 (q5 O _0 I K N);have ⟨T,_,_⟩:=_ivk.lin;exact q5 _0 K N S T
         · have N:=mv h3 (q4 K _0 I M);have O:=bN h4 (q4 N _0 I K);have S:=bN h5 (q3 O K N);exact q2 _s S
     · by_cases I:1≤b.U
       · have K:=og h2 (q5 _0 E F H I);have M:=oC h3 (q5 _0 H K E I);have N:=oD h4 (q5 M _0 H K I);have ⟨O,_,_⟩:=_ivk.lin;exact q3 M N O
       · have K:=oh h2 (q4 _0 I F H);have M:=oE h3 (q4 K _0 I H);have N:=oo h4 (q3 M K _0);have O:=bM h5 (q4 N _0 K M);exact q2 _s O
   · by_cases H:1≤b.Q+b.U
     · have I:=oi h2 (q4 _0 E F H);have K:=oE h3 (q5 I _0 E F H);have M:=oo h4 (q5 K _0 F I E);have N:=bM h5 (q6 M _0 E F I K);exact q2 _s N
     · have I:=oj h2 (q4 _0 E F H);have K:=oF h3 (q4 _0 F I H);have M:=oo h4 (q3 K I _0);have N:=bM h5 (q4 M _0 I K);exact q2 _s N
set_option maxHeartbeats 0 in
lemma x60{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R481 a b) (_1:R230 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:2≤c.Q
 · by_cases F:2≤c.V
   · have H:=eQ h3 (q4 _1 _0 E F)
     by_cases I:1≤g.B
     · have K:=fS h4 (q4 H I _1 _0);have ⟨M,_,_⟩:=_ivk.lin;exact q4 _1 H K M
     · have K:=fT h4 (q4 H I _1 _0);have ⟨M,_,_⟩:=_ivk.lin;exact q4 _1 H K M
   · have H:=fP h3 (q4 _1 _0 E F);have I:=bI h4 (q1 H);have K:=bI h5 (q3 I _1 H);exact q2 _s K
 · by_cases F:2≤c.V
   · have H:=fQ h3 (q4 _1 _0 E F)
     by_cases I:1≤g.B
     · have K:=fU h4 (q5 H I _0 _1 E);have ⟨M,_,_⟩:=_ivk.lin;exact q3 H K M
     · have K:=fV h4 (q5 H I _0 _1 E);have ⟨M,_,_⟩:=_ivk.lin;exact q3 H K M
   · have H:=fR h3 (q4 _1 _0 E F);have I:=bI h4 (q3 H _0 _1);have K:=bI h5 (q3 I _1 H);exact q2 _s K
set_option maxHeartbeats 0 in
lemma x59{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R481 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:2≤b.Q
   · by_cases H:2≤b.U
     · have I:=jk h2 (q5 _0 E F H _s)
       have K:=jm h3 (q4 I _s _0 H)
       by_cases M:1≤g.B
       · have N:=dF h4 (q3 K I M);have ⟨O,_,_⟩:=_ivk.lin;exact q2 N O
       · have N:=fO h4 (q3 K M I);have ⟨O,_,_⟩:=_ivk.lin;exact q2 N O
     · have _1:=fM h2 (q5 _0 E F H _s);exact x60 _c _s hne _0 _1
   · by_cases H:2≤b.U
     · have I:=oG h2 (q5 _0 E F H _s)
       have K:=oI h3 (q5 I _s _0 H F)
       by_cases M:g.U≤g.V
       · have N:=o6 h4 (q6 K I _s _0 F M);have ⟨O,_,_⟩:=_ivk.lin;exact q5 F I K N O
       · have N:=jj h4 (q6 K I _s _0 F M);have O:=bI h5 (q4 N F I K);exact q2 _s O
     · have I:=ik h2 (q5 _0 E F H _s)
       by_cases K:2≤c.Q
       · have M:=ir h3 (q6 I _s _0 K F H);have N:=bI h4 (q3 M H I);have O:=bI h5 (q4 N _0 I M);exact q2 _s O
       · have M:=it h3 (q6 I _s _0 K F H);have N:=bD h4 (q4 K M H I);have O:=bI h5 (q4 N M _0 I);exact q2 _s O
 · by_cases F:b.R+1≤b.Q
   · by_cases H:b.R+1≤b.U
     · have I:=jl h2 (q5 E _0 _s F H)
       have K:=fW h3 (q4 I _s _0 H)
       by_cases M:1≤g.B
       · have N:=fp h4 (q7 K _s _0 H I M E);have O:=bN h5 (q4 N _0 I K);exact q2 _s O
       · have N:=fX h4 (q7 K M _s _0 H I E);have O:=bI h5 (q4 N _0 I K);exact q2 _s O
     · have I:=fN h2 (q5 E _0 _s F H)
       by_cases K:c.U≤c.V
       · have M:=fY h3 (q3 I _0 K)
         by_cases N:1≤g.B
         · have O:=fU h4 (q4 M _0 I N);have ⟨S,_,_⟩:=_ivk.lin;exact q3 M O S
         · have O:=i0 h4 (q4 M N _0 I);have ⟨S,_,_⟩:=_ivk.lin;exact q3 M O S
       · have M:=fZ h3 (q3 I _0 K);have N:=bI h4 (q3 M _0 I);have O:=bI h5 (q3 N I M);exact q2 _s O
   · by_cases H:b.R+1≤b.U
     · have I:=me h2 (q5 E _0 _s F H);have K:=oJ h3 (q6 _0 E F I _s H);have M:=oK h4 (q6 K _0 E F I H);have ⟨N,_,_⟩:=_ivk.lin;exact q4 I K M N
     · have I:=oH h2 (q5 E _0 _s F H);have K:=iA h3 (q6 I _s _0 E H F);have M:=bI h4 (q5 K _0 I E H);have N:=bE h5 (q4 M _0 I K);exact q2 _s N
set_option maxHeartbeats 0 in
lemma x62{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R387 a b) (_1:R288 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:2≤c.U
 · have F:=dC h3 (q3 _1 _0 E);have H:=iS h4 (q3 F _0 _1);have ⟨I,_,_⟩:=_ivk.lin;exact q5 _0 _1 F H I
 · have F:=dF h3 (q3 _1 _0 E)
   by_cases H:g.R≤g.Q
   · by_cases I:g.R≤g.V
     · have K:=iT h4 (q5 F _0 _1 H I);have ⟨M,_,_⟩:=_ivk.lin;exact q6 _0 _1 F I K M
     · have K:=iU h4 (q5 F _0 _1 H I);have M:=bN h5 (q4 K _0 _1 F);exact q2 _s M
   · by_cases I:g.R≤g.V
     · have K:=iV h4 (q5 F _0 _1 H I);have ⟨M,_,_⟩:=_ivk.lin;exact q6 _0 _1 F I K M
     · have K:=iW h4 (q5 F _0 _1 H I);have M:=bN h5 (q4 K _0 _1 F);exact q2 _s M
set_option maxHeartbeats 0 in
lemma x61{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R387 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:2≤b.R
   · by_cases H:2≤b.U
     · have I:=eO h2 (q4 _0 E F H);have K:=eO h3 (q2 I _0);have M:=eO h4 (q3 K _0 I);have ⟨N,_,_⟩:=_ivk.lin;exact q2 M N
     · have I:=iN h2 (q4 _0 E F H)
       by_cases K:2≤c.Q
       · have M:=eU h3 (q3 I _0 K);have N:=eQ h4 (q3 M _0 I);have ⟨O,_,_⟩:=_ivk.lin;exact q2 N O
       · have M:=iP h3 (q3 I _0 K);have N:=o5 h4 (q4 M _0 I K);have ⟨O,_,_⟩:=_ivk.lin;exact q3 M N O
   · by_cases H:2≤b.U
     · have I:=iL h2 (q4 _0 E F H)
       by_cases K:2≤c.U
       · have M:=eO h3 (q3 I _0 K);have N:=eO h4 (q3 M _0 I);have ⟨O,_,_⟩:=_ivk.lin;exact q2 N O
       · have M:=iN h3 (q3 I _0 K)
         by_cases N:2≤g.Q
         · have O:=eU h4 (q4 M _0 I N);have ⟨S,_,_⟩:=_ivk.lin;exact q4 I M O S
         · have O:=iP h4 (q4 M _0 I N);have ⟨S,_,_⟩:=_ivk.lin;exact q4 I M O S
     · have I:=lz h2 (q4 _0 E F H);have K:=lB h3 (q5 I _0 E F H);have M:=o5 h4 (q6 K _0 H I E F);have ⟨N,_,_⟩:=_ivk.lin;exact q6 _0 F I K M N
 · by_cases F:2≤b.R+b.U
   · have _1:=iM h2 (q3 _0 E F);exact x62 _c _s hne _0 _1
   · have H:=lA h2 (q3 _0 E F)
     have I:=ly h3 (q4 H _0 E F)
     by_cases K:g.R+1≤g.Q
     · have M:=fg h4 (q5 I _0 F H K);have N:=bI h5 (q2 M I);exact q2 _s N
     · have M:=fi h4 (q5 I _0 F H K);have N:=bI h5 (q2 M I);exact q2 _s N
set_option maxHeartbeats 0 in
lemma x64{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R484 a b) (_1:R302 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:3≤c.R
 · by_cases F:2≤c.U
   · have H:=dD h3 (q4 _1 _0 E F);have I:=bN h4 (q1 H);have K:=bN h5 (q4 I _0 _1 H);exact q2 _s K
   · by_cases H:2≤c.U+c.V
     · have I:=j2 h3 (q5 _1 _0 E F H)
       have K:=bN h4 (q4 I H _0 _1)
       by_cases M:k.V≤0
       · have N:=bM h5 (q3 K M I);exact q2 _s N
       · have N:=bN h5 (q2 K M);exact q2 _s N
     · have I:=dH h3 (q4 _1 _0 E H)
       by_cases K:g.Q≤1
       · have M:=fA h4 (q3 I K _1);have N:=bx h5 (q3 M _1 I);exact q2 _s N
       · have M:=fC h4 (q3 I K _1);have N:=bI h5 (q4 M _1 I K);exact q2 _s N
 · by_cases F:2≤c.U
   · have H:=dY h3 (q4 _1 _0 E F);have I:=bN h4 (q1 H);have K:=bN h5 (q4 I _0 _1 H);exact q2 _s K
   · by_cases H:2≤c.U+c.V
     · have I:=j3 h3 (q5 _1 _0 E F H);have K:=bN h4 (q4 I H _0 _1);have M:=bN h5 (q3 K E I);exact q2 _s M
     · have I:=ec h3 (q4 _1 _0 E H);have K:=ju h4 (q3 E I _1);have M:=bw h5 (q4 K _1 I E);exact q2 _s M
set_option maxHeartbeats 0 in
lemma x63{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R484 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:1≤b.D
 · have _1:=j0 h2 (q2 _0 E);exact x64 _c _s hne _0 _1
 · have F:=mx h2 (q2 _0 E)
   by_cases H:3≤c.R
   · have I:=oL h3 (q4 F _0 E H)
     have K:=bN h4 (q3 I _0 F)
     by_cases M:k.V≤0
     · have N:=bM h5 (q3 K M I);exact q2 _s N
     · have N:=bN h5 (q2 K M);exact q2 _s N
   · have I:=oM h3 (q4 F _0 E H);have K:=bN h4 (q5 I _0 E F H);have M:=bN h5 (q3 K H I);exact q2 _s M
set_option maxHeartbeats 0 in
lemma x65{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R389 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:2≤b.R
   · have H:=lC h2 (q4 _0 E F _s)
     by_cases I:1≤c.B
     · have K:=jk h3 (q4 _s _0 H I);have M:=jm h4 (q4 K _s _0 H);have ⟨N,_,_⟩:=_ivk.lin;exact q3 K M N
     · have K:=o5 h3 (q4 I _s _0 H);have M:=fO h4 (q4 K _s _0 H);have ⟨N,_,_⟩:=_ivk.lin;exact q2 M N
   · have H:=lD h2 (q4 _0 E F _s)
     by_cases I:1≤c.B
     · have K:=fM h3 (q6 _s _0 H I E F)
       by_cases M:2≤g.Q
       · have N:=fr h4 (q6 K _s _0 H E M);have ⟨O,_,_⟩:=_ivk.lin;exact q5 _0 H K N O
       · have N:=jC h4 (q6 K _s _0 H E M);have ⟨O,_,_⟩:=_ivk.lin;exact q5 _0 H K N O
     · have K:=fN h3 (q6 I _s _0 H E F);have M:=oN h4 (q6 K _s _0 H E F);have ⟨N,_,_⟩:=_ivk.lin;exact q5 _0 H K M N
 · have F:=lE h2 (q3 _0 E _s)
   by_cases H:1≤c.B
   · have I:=oO h3 (q5 F _s _0 E H)
     by_cases K:1≤g.Q
     · have M:=fj h4 (q6 I _s _0 F K E);have N:=bI h5 (q1 M);exact q2 _s N
     · have M:=fl h4 (q6 I K _s _0 F E);have N:=bI h5 (q2 M K);exact q2 _s N
   · have I:=oP h3 (q5 F H _s _0 E);have K:=oQ h4 (q6 I _s _0 F E H);have M:=bE h5 (q2 K I);exact q2 _s M
set_option maxHeartbeats 0 in
lemma x66{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R486 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:2≤b.R
   · by_cases H:2≤b.U
     · have I:=eO h2 (q4 _0 E F H);have K:=eO h3 (q2 I _0);have M:=eO h4 (q3 K _0 I);have ⟨N,_,_⟩:=_ivk.lin;exact q2 M N
     · have I:=iN h2 (q4 _0 E F H)
       by_cases K:2≤c.Q
       · by_cases M:2≤c.V
         · have N:=eU h3 (q4 I _0 K M);have O:=eQ h4 (q4 N _0 I M);have ⟨S,_,_⟩:=_ivk.lin;exact q2 O S
         · have N:=fb h3 (q4 I _0 K M);have O:=bN h4 (q1 N);have S:=bN h5 (q4 O _0 I N);exact q2 _s S
       · by_cases M:2≤c.V
         · have N:=iP h3 (q4 I _0 K M);have O:=o5 h4 (q5 N _0 I M K);have ⟨S,_,_⟩:=_ivk.lin;exact q3 N O S
         · have N:=fe h3 (q4 I _0 K M);have O:=bN h4 (q1 N);have S:=bN h5 (q4 O _0 I N);exact q2 _s S
   · by_cases H:2≤b.U
     · have I:=iL h2 (q4 _0 E F H)
       by_cases K:c.R≤c.U
       · have M:=iS h3 (q3 I _0 K);have N:=j8 h4 (q3 _0 I M);have ⟨O,_,_⟩:=_ivk.lin;exact q5 _0 I M N O
       · have M:=oR h3 (q3 I _0 K);have N:=iP h4 (q4 _0 I M K);have ⟨O,_,_⟩:=_ivk.lin;exact q5 _0 I M N O
     · have I:=lz h2 (q4 _0 E F H)
       by_cases K:c.R≤c.Q
       · have M:=mw h3 (q6 I _0 E F K H);have N:=oS h4 (q6 M _0 E H I K);have ⟨O,_,_⟩:=_ivk.lin;exact q6 _0 I K M N O
       · have M:=iW h3 (q5 I _0 F K H);have N:=bN h4 (q4 M _0 E I);have O:=bN h5 (q4 N _0 I M);exact q2 _s O
 · by_cases F:2≤b.R+b.U
   · have H:=iM h2 (q3 _0 E F)
     by_cases I:c.R≤c.U+1
     · have K:=lK h3 (q3 H _0 I);have M:=oT h4 (q3 _0 H K);have ⟨N,_,_⟩:=_ivk.lin;exact q5 _0 H K M N
     · have K:=lL h3 (q3 H _0 I)
       by_cases M:g.R≤g.V
       · have N:=iV h4 (q5 _0 H K I M);have ⟨O,_,_⟩:=_ivk.lin;exact q6 _0 H K M N O
       · have N:=iW h4 (q5 _0 H K I M);have O:=bN h5 (q4 N _0 H K);exact q2 _s O
   · have H:=lA h2 (q3 _0 E F)
     by_cases I:c.R≤c.Q+1
     · have K:=mu h3 (q5 H _0 E I F);have M:=oA h4 (q5 K _0 F H I);have N:=bI h5 (q4 M F H K);exact q2 _s N
     · have K:=mv h3 (q4 H _0 E I);have M:=bN h4 (q5 K _0 E H I);have N:=bN h5 (q4 M _0 H K);exact q2 _s N
set_option maxHeartbeats 0 in
lemma x67{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R488 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤b.D
 · by_cases F:b.Q+1≤b.U
   · have H:=j0 h2 (q3 _0 E F)
     by_cases I:c.R≤c.U
     · have K:=oW h3 (q3 H _0 I);have M:=bN h4 (q3 K _0 H);have N:=bN h5 (q2 M K);exact q2 _s N
     · by_cases K:c.R≤c.U+c.V
       · have M:=oX h3 (q4 H _0 I K);have N:=bN h4 (q4 M _0 H K);have O:=bN h5 (q2 N M);exact q2 _s O
       · have M:=oY h3 (q3 H _0 K);have N:=ju h4 (q3 M _0 H);have O:=bw h5 (q4 N _0 H M);exact q2 _s O
   · have H:=oU h2 (q3 _0 E F);have I:=oZ h3 (q3 _0 F H);have K:=bN h4 (q4 I _0 H F);have M:=bN h5 (q2 K I);exact q2 _s M
 · have F:=oV h2 (q2 _0 E);have H:=q0 h3 (q3 F _0 E);have I:=jL h4 (q3 H _0 F);have ⟨K,_,_⟩:=_ivk.lin;exact q5 _0 F H I K
set_option maxHeartbeats 0 in
lemma x68{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R489 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:2≤b.R
   · have H:=qa h2 (q4 _0 E F _s)
     by_cases I:2≤c.Q
     · have K:=fP h3 (q4 H _s _0 I);have M:=bI h4 (q1 K);have N:=bI h5 (q3 M H K);exact q2 _s N
     · have K:=fR h3 (q4 H _s _0 I);have M:=bI h4 (q3 K _0 H);have N:=bI h5 (q3 M H K);exact q2 _s N
   · have H:=qb h2 (q4 _0 E F _s);have I:=qc h3 (q5 H _s _0 F E);have K:=bI h4 (q5 I _s _0 E H);have M:=bI h5 (q4 K _0 H I);exact q2 _s M
 · have F:=mf h2 (q3 _0 E _s);have H:=qd h3 (q4 F _s _0 E);have I:=bw h4 (q4 H _s _0 F);have K:=bv h5 (q5 I _s _0 F H);exact q2 _s K
set_option maxHeartbeats 0 in
lemma x69{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R492 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:2≤b.R
   · by_cases H:b.Q≤b.U
     · have I:=ot h2 (q4 _0 E F H)
       have K:=fr h3 (q2 I _0)
       by_cases M:2≤g.U
       · have N:=eR h4 (q4 K _0 I M);have ⟨O,_,_⟩:=_ivk.lin;exact q2 N O
       · have N:=fO h4 (q4 K _0 I M);have ⟨O,_,_⟩:=_ivk.lin;exact q2 N O
     · have I:=qa h2 (q4 _0 E F H)
       by_cases K:2≤c.Q
       · have M:=fP h3 (q4 I _0 K H);have N:=bI h4 (q1 M);have O:=bI h5 (q3 N I M);exact q2 _s O
       · have M:=fR h3 (q4 I _0 K H);have N:=bI h4 (q3 M _0 I);have O:=bI h5 (q3 N I M);exact q2 _s O
   · by_cases H:b.Q≤b.U
     · have I:=qe h2 (q4 _0 E F H)
       by_cases K:c.R+1≤c.U
       · have M:=eV h3 (q5 I _0 E F K)
         by_cases N:g.Q≤g.U
         · have O:=eT h4 (q6 M _0 I E F N);have ⟨S,_,_⟩:=_ivk.lin;exact q5 E I M O S
         · have O:=fW h4 (q6 M _0 I E F N);have ⟨S,_,_⟩:=_ivk.lin;exact q5 E I M O S
       · have M:=fN h3 (q5 I _0 E F K);have N:=oN h4 (q5 M _0 I E F);have ⟨O,_,_⟩:=_ivk.lin;exact q5 _0 I M N O
     · have I:=qb h2 (q4 _0 E F H);have K:=qc h3 (q5 I _0 F E H);have M:=bI h4 (q5 K E H I _0);have N:=bI h5 (q4 M _0 I K);exact q2 _s N
 · by_cases F:b.Q≤b.U
   · have H:=qf h2 (q3 _0 E F)
     by_cases I:c.R≤c.U
     · have K:=eX h3 (q4 H _0 E I);have M:=f5 h4 (q4 K _0 H E);have ⟨N,_,_⟩:=_ivk.lin;exact q4 H K M N
     · have K:=i0 h3 (q4 H _0 E I)
       by_cases M:1≤g.C
       · have N:=ic h4 (q6 K _0 H M E I);have ⟨O,_,_⟩:=_ivk.lin;exact q7 _0 E H K M N O
       · have N:=oQ h4 (q6 K M _0 H I E);have O:=bE h5 (q3 N K M);exact q2 _s O
   · have H:=mf h2 (q3 _0 E F);have I:=qd h3 (q4 H _0 E F);have K:=bw h4 (q4 I _0 H F);have M:=bv h5 (q5 K F H I _0);exact q2 _s M
set_option maxHeartbeats 0 in
lemma x71{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R498 a b) (_1:R230 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤c.C
 · by_cases F:2≤c.Q
   · have H:=eQ h3 (q4 _1 _0 E F)
     by_cases I:1≤g.B
     · have K:=fS h4 (q4 H I _1 E);have ⟨M,_,_⟩:=_ivk.lin;exact q4 _1 H K M
     · have K:=fT h4 (q4 H I _1 E);have ⟨M,_,_⟩:=_ivk.lin;exact q4 _1 H K M
   · have H:=fQ h3 (q4 _1 _0 E F)
     by_cases I:1≤g.B
     · have K:=fU h4 (q5 H I _1 E F);have ⟨M,_,_⟩:=_ivk.lin;exact q3 H K M
     · have K:=fV h4 (q5 H I _1 E F);have ⟨M,_,_⟩:=_ivk.lin;exact q3 H K M
 · by_cases F:c.R≤c.Q+1
   · by_cases H:c.R≤c.V
     · have I:=fn h3 (q5 _1 E _0 F H)
       by_cases K:1≤g.B
       · by_cases M:g.Q≤g.V
         · have N:=eS h4 (q4 I _1 K M);have ⟨O,_,_⟩:=_ivk.lin;exact q4 _1 I N O
         · have N:=fp h4 (q4 I _1 K M);have O:=bN h5 (q3 N _1 I);exact q2 _s O
       · by_cases M:g.Q≤g.V
         · have N:=eT h4 (q4 I K _1 M);have ⟨O,_,_⟩:=_ivk.lin;exact q4 _1 I N O
         · have N:=fq h4 (q4 I K _1 M);have O:=bI h5 (q3 N _1 I);exact q2 _s O
     · have I:=jD h3 (q5 _1 E _0 F H);have K:=bI h4 (q2 I _1);have M:=bI h5 (q4 K _0 _1 I);exact q2 _s M
   · by_cases H:c.R≤c.Q+c.V
     · have I:=fo h3 (q5 _1 E _0 F H)
       by_cases K:1≤g.B
       · have M:=fp h4 (q4 I _1 K F);have N:=bN h5 (q3 M F I);exact q2 _s N
       · have M:=fq h4 (q4 I K _1 F);have N:=bI h5 (q3 M F I);exact q2 _s N
     · have I:=jE h3 (q4 _1 E _0 H);have K:=bI h4 (q3 I _1 F);have M:=bE h5 (q4 K _1 I _0);exact q2 _s M
set_option maxHeartbeats 0 in
lemma x72{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R498 a b) (_1:R231 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤c.C
 · have F:=fY h3 (q3 _1 _0 E)
   by_cases H:1≤g.B
   · have I:=fU h4 (q5 F _0 _1 E H);have ⟨K,_,_⟩:=_ivk.lin;exact q3 F I K
   · have I:=i0 h4 (q5 F H _0 _1 E);have ⟨K,_,_⟩:=_ivk.lin;exact q3 F I K
 · by_cases F:c.R≤c.Q+c.V+1
   · have H:=l4 h3 (q4 _1 E _0 F)
     by_cases I:1≤g.B
     · have K:=fp h4 (q4 H _1 I E);have M:=bN h5 (q4 K _1 E H);exact q2 _s M
     · have K:=fX h4 (q4 H I _1 E);have M:=bI h5 (q4 K _1 E H);exact q2 _s M
   · have H:=l5 h3 (q4 _1 E _0 F);have I:=bI h4 (q3 H _1 E);have K:=bE h5 (q4 I _1 H _0);exact q2 _s K
set_option maxHeartbeats 0 in
lemma x70{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R498 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:2≤b.U
   · have H:=eU h2 (q3 _0 E F)
     have I:=eQ h3 (q2 H _0)
     by_cases K:2≤g.U
     · have M:=dC h4 (q4 I _0 H K);have ⟨N,_,_⟩:=_ivk.lin;exact q2 M N
     · have M:=dF h4 (q4 I _0 H K);have ⟨N,_,_⟩:=_ivk.lin;exact q2 M N
   · have _1:=fM h2 (q3 _0 E F);exact x71 _c _s hne _0 _1
 · by_cases F:b.R+1≤b.U
   · have H:=eV h2 (q3 E _0 F)
     by_cases I:c.Q≤c.U
     · have K:=eT h3 (q4 H _0 E I);have M:=eW h4 (q4 K _0 E H);have ⟨N,_,_⟩:=_ivk.lin;exact q5 _0 H K M N
     · have K:=fW h3 (q4 H _0 E I);have M:=fp h4 (q5 K _0 E H I);have N:=bN h5 (q4 M _0 H K);exact q2 _s N
   · have _1:=fN h2 (q3 E _0 F);exact x72 _c _s hne _0 _1
set_option maxHeartbeats 0 in
lemma x74{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R500 a b) (_1:R231 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤c.C
 · by_cases F:c.U≤c.V
   · have H:=fY h3 (q4 _1 _0 E F)
     by_cases I:1≤g.B
     · have K:=fU h4 (q5 H _0 _1 E I);have ⟨M,_,_⟩:=_ivk.lin;exact q3 H K M
     · have K:=i0 h4 (q5 H I _0 _1 E);have ⟨M,_,_⟩:=_ivk.lin;exact q3 H K M
   · have H:=fZ h3 (q4 _1 _0 E F);have I:=bI h4 (q4 H _0 _1 E);have K:=bI h5 (q3 I _1 H);exact q2 _s K
 · by_cases F:c.R≤c.Q+c.V+1
   · have H:=l4 h3 (q4 _1 E _0 F)
     by_cases I:1≤g.B
     · have K:=fp h4 (q4 H _1 I E);have M:=bN h5 (q4 K _1 E H);exact q2 _s M
     · have K:=fX h4 (q4 H I _1 E);have M:=bI h5 (q4 K _1 E H);exact q2 _s M
   · by_cases H:c.R≤c.Q+2*c.V+1
     · have I:=l5 h3 (q5 _1 E _0 F H);have K:=bI h4 (q3 I _1 E);have M:=bE h5 (q4 K _1 I H);exact q2 _s M
     · have I:=qq h3 (q4 _1 E _0 H);have K:=oQ h4 (q5 _1 H I _0 E);have M:=bE h5 (q4 K I _1 H);exact q2 _s M
set_option maxHeartbeats 0 in
lemma x73{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R500 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:b.R+1≤b.Q
 · by_cases F:b.R+1≤b.U
   · have H:=eV h2 (q3 _0 E F)
     by_cases I:c.Q≤c.U
     · have K:=eT h3 (q3 H _0 I)
       by_cases M:1≤g.B
       · have N:=eW h4 (q4 K _0 H M);have ⟨O,_,_⟩:=_ivk.lin;exact q5 _0 H K N O
       · have N:=eX h4 (q4 K M _0 H);have ⟨O,_,_⟩:=_ivk.lin;exact q5 _0 H K N O
     · have K:=fW h3 (q3 H _0 I)
       by_cases M:1≤g.B
       · have N:=fp h4 (q5 K _0 H M I);have O:=bN h5 (q4 N _0 H K);exact q2 _s O
       · have N:=fX h4 (q5 K M _0 H I);have O:=bI h5 (q4 N _0 H K);exact q2 _s O
   · have _1:=fN h2 (q3 _0 E F);exact x74 _c _s hne _0 _1
 · by_cases F:b.R+1≤b.Q+b.U
   · by_cases H:b.R+1≤b.U
     · have I:=jo h2 (q3 _0 E H)
       by_cases K:c.Q≤c.U
       · have M:=qr h3 (q3 I _0 K);have N:=eX h4 (q3 M _0 I);have ⟨O,_,_⟩:=_ivk.lin;exact q5 _0 I M N O
       · have M:=jH h3 (q3 I _0 K)
         by_cases N:1≤g.C
         · have O:=fX h4 (q5 M _0 I N K);have S:=bI h5 (q4 O I M N);exact q2 _s S
         · have O:=oK h4 (q5 M N _0 I K);have ⟨S,_,_⟩:=_ivk.lin;exact q4 I M O S
     · have I:=oH h2 (q4 _0 E F H);have K:=iA h3 (q4 I _0 E H);have M:=bI h4 (q4 K _0 I H);have N:=bE h5 (q4 M E I K);exact q2 _s N
   · have H:=qp h2 (q2 _0 F);have I:=qt h3 (q4 H _0 F E);have K:=bw h4 (q3 I _0 H);have M:=bv h5 (q3 K H I);exact q2 _s M
set_option maxHeartbeats 0 in
lemma x76{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R501 a b) (_1:R610 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:c.R≤c.Q+1
 · by_cases F:c.R≤c.V
   · have H:=fn h3 (q4 _1 _0 E F)
     by_cases I:1≤g.B
     · by_cases K:g.Q≤g.V
       · have M:=eS h4 (q4 H _1 I K);have ⟨N,_,_⟩:=_ivk.lin;exact q4 _1 H M N
       · have M:=fp h4 (q4 H _1 I K);have N:=bN h5 (q3 M _1 H);exact q2 _s N
     · by_cases K:g.Q≤g.V
       · have M:=eT h4 (q4 H I _1 K);have ⟨N,_,_⟩:=_ivk.lin;exact q4 _1 H M N
       · have M:=fq h4 (q4 H I _1 K);have N:=bI h5 (q3 M _1 H);exact q2 _s N
   · by_cases H:c.R≤2*c.V
     · have I:=jD h3 (q5 _1 _0 E F H);have K:=bI h4 (q2 I _1);have M:=bI h5 (q3 K H I);exact q2 _s M
     · have I:=qy h3 (q4 _1 _0 E H)
       by_cases K:g.R≤g.Q+g.V+1
       · have M:=l4 h4 (q4 _1 H I K);have ⟨N,_,_⟩:=_ivk.lin;exact q3 I M N
       · have M:=l5 h4 (q4 _1 H I K);have N:=bI h5 (q2 M I);exact q2 _s N
 · by_cases F:c.R≤c.Q+c.V
   · have H:=fo h3 (q4 _1 _0 E F)
     by_cases I:1≤g.B
     · have K:=fp h4 (q4 H _1 I E);have M:=bN h5 (q3 K E H);exact q2 _s M
     · have K:=fq h4 (q4 H I _1 E);have M:=bI h5 (q3 K E H);exact q2 _s M
   · by_cases H:c.R≤c.Q+2*c.V
     · have I:=jE h3 (q4 _1 _0 F H);have K:=bI h4 (q3 I _1 E);have M:=bE h5 (q4 K _1 I H);exact q2 _s M
     · have I:=qz h3 (q4 _1 _0 E H);have K:=l5 h4 (q4 _1 H I E);have M:=bI h5 (q2 K I);exact q2 _s M
set_option maxHeartbeats 0 in
lemma x77{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R501 a b) (_1:R612 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:c.R≤c.Q+c.V+1
 · have F:=l4 h3 (q3 _1 _0 E)
   by_cases H:1≤g.B
   · have I:=fp h4 (q3 F _1 H);have K:=bN h5 (q3 I _1 F);exact q2 _s K
   · have I:=fX h4 (q3 F H _1);have K:=bI h5 (q3 I _1 F);exact q2 _s K
 · by_cases F:c.R≤c.Q+2*c.V+1
   · have H:=l5 h3 (q4 _1 _0 E F);have I:=bI h4 (q2 H _1);have K:=bE h5 (q4 I _1 H F);exact q2 _s K
   · have H:=qq h3 (q3 _1 _0 F);have I:=oQ h4 (q4 _1 F H _0);have K:=bE h5 (q4 I H _1 F);exact q2 _s K
set_option maxHeartbeats 0 in
lemma x75{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R501 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:2≤b.Q
   · have _1:=qu h2 (q3 _0 E F);exact x76 _c _s hne _0 _1
   · have H:=qv h2 (q3 _0 E F)
     by_cases I:c.R≤c.Q+1
     · have K:=l6 h3 (q4 H _0 I F);have M:=bI h4 (q3 K _0 H);have N:=bI h5 (q4 M F H K);exact q2 _s N
     · have K:=l7 h3 (q4 H _0 F I);have M:=bI h4 (q4 K _0 H I);have N:=bE h5 (q4 M H K F);exact q2 _s N
 · by_cases F:b.R+1≤b.Q
   · have _1:=qw h2 (q3 _0 E F);exact x77 _c _s hne _0 _1
   · have H:=qx h2 (q3 _0 E F);have I:=qt h3 (q4 H _0 E F);have K:=bw h4 (q3 I _0 H);have M:=bv h5 (q3 K H I);exact q2 _s M
set_option maxHeartbeats 0 in
lemma x78{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R503 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:2≤b.R+b.Q
 · by_cases F:2≤b.Q
   · have H:=qA h2 (q2 _0 F)
     by_cases I:c.U≤c.V
     · have K:=qD h3 (q3 H _0 I)
       by_cases M:1≤g.B
       · by_cases N:3≤g.R
         · have O:=jp h4 (q5 K _0 H M N);have S:=bN h5 (q4 O _0 H K);exact q2 _s S
         · have O:=jq h4 (q5 K _0 H M N);have S:=bN h5 (q4 O _0 H K);exact q2 _s S
       · have N:=jr h4 (q4 K M _0 H);have O:=bE h5 (q5 N _0 H K M);exact q2 _s O
     · have K:=jI h3 (q3 H _0 I);have M:=bE h4 (q3 K _0 H);have N:=de h5 (q4 M _0 H K);exact q2 _s N
   · have H:=qB h2 (q3 _0 E F);have I:=qE h3 (q3 H _0 F);have K:=bv h4 (q4 I H _0 F);have M:=bo h5 (q4 K I H _0);exact q2 _s M
 · have F:=qC h2 (q2 _0 E);have H:=qF h3 (q3 _0 E F);have I:=ld h4 (q4 H F _0 E);have K:=bw h5 (q4 I H E F);exact q2 _s K
set_option maxHeartbeats 0 in
lemma x79{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R505 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:2≤b.R
   · by_cases H:2≤b.U
     · have I:=fb h2 (q4 _0 E F H);have K:=bN h3 (q1 I);have M:=bN h4 (q3 K _0 I);have N:=bN h5 (q2 M K);exact q2 _s N
     · have I:=qI h2 (q4 _0 E F H)
       have K:=bN h3 (q2 I _0)
       by_cases M:g.V≤0
       · have N:=bM h4 (q3 K M I);have O:=bQ h5 (q3 N I K);exact q2 _s O
       · have N:=bN h4 (q2 K M);have O:=bN h5 (q2 N K);exact q2 _s O
   · by_cases H:2≤b.U
     · have I:=qJ h2 (q4 _0 E F H);have K:=bN h3 (q1 I);have M:=bN h4 (q3 K _0 I);have N:=bN h5 (q2 M K);exact q2 _s N
     · have I:=qK h2 (q4 _0 E F H);have K:=bN h3 (q2 I _0);have M:=bN h4 (q3 K F I);have N:=bN h5 (q2 M K);exact q2 _s N
 · by_cases F:2≤b.R+b.U
   · have H:=qL h2 (q3 _0 F E);have I:=bI h3 (q3 H _0 E);have K:=bI h4 (q3 I _0 H);have M:=bI h5 (q3 K H I);exact q2 _s M
   · have H:=qM h2 (q3 _0 F E);have I:=bI h3 (q2 H _0);have K:=bI h4 (q4 I _0 E H);have M:=bE h5 (q3 K H I);exact q2 _s M
set_option maxHeartbeats 0 in
lemma x80{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R508 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:2≤b.R
   · have H:=qP h2 (q3 _0 E F)
     have I:=bN h3 (q2 H _0)
     by_cases K:g.V≤0
     · have M:=bM h4 (q3 I K H);have N:=bQ h5 (q3 M H I);exact q2 _s N
     · have M:=bN h4 (q2 I K);have N:=bN h5 (q2 M I);exact q2 _s N
   · have H:=qQ h2 (q3 _0 E F);have I:=bN h3 (q2 H _0);have K:=bN h4 (q3 I F H);have M:=bN h5 (q2 K I);exact q2 _s M
 · have F:=qR h2 (q2 _0 E);have H:=bI h3 (q2 F _0);have I:=bE h4 (q4 H _0 F E);have K:=de h5 (q5 I _0 E F H);exact q2 _s K
set_option maxHeartbeats 0 in
lemma x81{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R511 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:2≤b.R
   · have H:=qv h2 (q3 _0 E F)
     by_cases I:c.R≤c.Q+1
     · have K:=l6 h3 (q3 H _0 I);have M:=bI h4 (q3 K _0 H);have N:=bI h5 (q4 M _0 H K);exact q2 _s N
     · have K:=l7 h3 (q3 H _0 I);have M:=bI h4 (q4 K _0 H I);have N:=bE h5 (q4 M H K _0);exact q2 _s N
   · have H:=qT h2 (q3 _0 E F);have I:=la h3 (q4 H _0 F E);have K:=bx h4 (q4 I _0 E H);have M:=bA h5 (q4 K F H I);exact q2 _s M
 · have F:=qU h2 (q2 _0 E);have H:=qV h3 (q3 F _0 E);have I:=bE h4 (q4 H _0 E F);have K:=de h5 (q5 I F H _0 E);exact q2 _s K
set_option maxHeartbeats 0 in
lemma x83{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R514 a b) (_1:R385 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤c.B
 · by_cases F:2≤c.Q
   · have H:=eO h3 (q4 _1 E F _0)
     by_cases I:1≤g.B
     · have K:=eO h4 (q2 H I);have ⟨M,_,_⟩:=_ivk.lin;exact q2 K M
     · have K:=eQ h4 (q2 I H);have ⟨M,_,_⟩:=_ivk.lin;exact q2 K M
   · have H:=fd h3 (q4 _1 E F _0)
     by_cases I:1≤g.B
     · have K:=jk h4 (q5 H I _1 _0 F);have ⟨M,_,_⟩:=_ivk.lin;exact q3 H K M
     · have K:=fr h4 (q3 I H _1);have ⟨M,_,_⟩:=_ivk.lin;exact q3 H K M
 · by_cases F:1≤c.C
   · by_cases H:c.R+1≤c.Q
     · have I:=eP h3 (q5 E _1 F H _0);have K:=lx h4 (q5 I _1 E _0 F);have ⟨M,_,_⟩:=_ivk.lin;exact q4 _1 I K M
     · have I:=fh h3 (q5 E _1 F H _0);have K:=ly h4 (q6 I _1 E _0 F H);have ⟨M,_,_⟩:=_ivk.lin;exact q4 _1 I K M
   · by_cases H:1≤c.Q
     · have I:=i1 h3 (q5 E F _1 H _0)
       by_cases K:g.R≤g.V
       · have M:=f3 h4 (q4 I _0 _1 K);have ⟨N,_,_⟩:=_ivk.lin;exact q4 _1 I M N
       · have M:=f4 h4 (q4 I _0 _1 K);have N:=bI h5 (q3 M _1 I);exact q2 _s N
     · have I:=i2 h3 (q4 E H _1 _0);have K:=qZ h4 (q5 I _0 _1 H E);have M:=bI h5 (q3 K _1 I);exact q2 _s M
set_option maxHeartbeats 0 in
lemma x84{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R514 a b) (_1:R387 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤c.B
 · by_cases F:2≤c.R
   · by_cases H:2≤c.U
     · have I:=eO h3 (q4 _1 E F H);have K:=eO h4 (q2 I _1);have ⟨M,_,_⟩:=_ivk.lin;exact q2 K M
     · have I:=iN h3 (q4 _1 E F H)
       by_cases K:2≤g.Q
       · have M:=eU h4 (q3 I _1 K);have ⟨N,_,_⟩:=_ivk.lin;exact q4 _1 I M N
       · have M:=iP h4 (q3 I _1 K);have ⟨N,_,_⟩:=_ivk.lin;exact q4 _1 I M N
   · by_cases H:2≤c.U
     · have I:=iL h3 (q4 _1 E F H)
       by_cases K:2≤g.U
       · have M:=eO h4 (q3 I _1 K);have ⟨N,_,_⟩:=_ivk.lin;exact q2 M N
       · have M:=iN h4 (q3 I _1 K);have ⟨N,_,_⟩:=_ivk.lin;exact q2 M N
     · have I:=lz h3 (q4 _1 E F H);have K:=lB h4 (q6 I _1 _0 F E H);have ⟨M,_,_⟩:=_ivk.lin;exact q4 _1 I K M
 · by_cases F:2≤c.R+c.U
   · have H:=iM h3 (q3 _1 E F)
     by_cases I:2≤g.U
     · have K:=dC h4 (q3 H _1 I);have ⟨M,_,_⟩:=_ivk.lin;exact q2 K M
     · have K:=dF h4 (q3 H _1 I);have ⟨M,_,_⟩:=_ivk.lin;exact q2 K M
   · have H:=lA h3 (q3 _1 E F);have I:=ly h4 (q4 H _1 E F);have ⟨K,_,_⟩:=_ivk.lin;exact q4 _1 H I K
set_option maxHeartbeats 0 in
lemma x85{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R514 a b) (_1:R389 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤c.B
 · by_cases F:2≤c.R
   · by_cases H:2≤c.Q
     · have I:=lC h3 (q4 _1 E F H);have K:=jk h4 (q4 _1 H I _0);have ⟨M,_,_⟩:=_ivk.lin;exact q5 _0 _1 I K M
     · have I:=iP h3 (q5 _1 E F H _0);have K:=o5 h4 (q4 I _0 _1 H);have ⟨M,_,_⟩:=_ivk.lin;exact q3 I K M
   · by_cases H:2≤c.Q
     · have I:=lD h3 (q4 _1 E F H);have K:=lF h4 (q6 _1 H I _0 E F);have ⟨M,_,_⟩:=_ivk.lin;exact q5 _0 _1 I K M
     · have I:=r0 h3 (q5 _1 E F H _0);have K:=fN h4 (q6 I _0 _1 H E F);have ⟨M,_,_⟩:=_ivk.lin;exact q3 I K M
 · by_cases F:1≤c.C
   · have H:=lE h3 (q3 _1 E F);have I:=lG h4 (q5 H _1 E F _0);have ⟨K,_,_⟩:=_ivk.lin;exact q5 _0 _1 H I K
   · have H:=jJ h3 (q4 _1 E F _0);have I:=j4 h4 (q5 H _0 _1 E F);have K:=bE h5 (q5 I _1 F H E);exact q2 _s K
set_option maxHeartbeats 0 in
lemma x86{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R514 a b) (_1:R391 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤c.B
 · by_cases F:3≤c.R
   · by_cases H:2≤c.U
     · have I:=dC h3 (q4 _1 E F H);have K:=eO h4 (q2 I _1);have ⟨M,_,_⟩:=_ivk.lin;exact q2 K M
     · have I:=dF h3 (q4 _1 E F H)
       by_cases K:2≤g.Q
       · by_cases M:2≤g.V
         · have N:=eU h4 (q4 I _1 K M);have ⟨O,_,_⟩:=_ivk.lin;exact q3 M N O
         · have N:=fb h4 (q4 I _1 K M);have O:=bN h5 (q1 N);exact q2 _s O
       · by_cases M:2≤g.V
         · have N:=iP h4 (q4 I _1 K M);have ⟨O,_,_⟩:=_ivk.lin;exact q3 M N O
         · have N:=fe h4 (q4 I _1 K M);have O:=bN h5 (q1 N);exact q2 _s O
   · by_cases H:2≤c.U
     · have I:=dX h3 (q4 _1 E F H);have K:=iS h4 (q3 I _1 _0);have ⟨M,_,_⟩:=_ivk.lin;exact q5 _0 _1 I K M
     · have I:=ea h3 (q4 _1 E F H)
       by_cases K:g.R≤g.Q
       · have M:=lJ h4 (q4 I _1 _0 K);have ⟨N,_,_⟩:=_ivk.lin;exact q6 _0 _1 I K M N
       · have M:=iW h4 (q4 I _1 _0 K);have N:=bN h5 (q4 M _0 _1 I);exact q2 _s N
 · by_cases F:2≤c.U
   · have H:=lH h3 (q3 _1 E F)
     by_cases I:g.R≤g.U+1
     · have K:=lK h4 (q5 H _1 _0 E I);have ⟨M,_,_⟩:=_ivk.lin;exact q5 _0 _1 H K M
     · have K:=lL h4 (q5 H _1 _0 E I);have ⟨M,_,_⟩:=_ivk.lin;exact q5 _0 _1 H K M
   · have H:=lI h3 (q3 _1 E F)
     by_cases I:g.R≤g.Q+1
     · have K:=lM h4 (q6 H _1 _0 E I F);have ⟨M,_,_⟩:=_ivk.lin;exact q6 _0 _1 H I K M
     · have K:=iZ h4 (q6 H _1 _0 E I F);have M:=bN h5 (q4 K _0 _1 H);exact q2 _s M
set_option maxHeartbeats 0 in
lemma x87{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R514 a b) (_1:R393 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤c.B
 · by_cases F:3≤c.R
   · by_cases H:2≤c.Q
     · have I:=iQ h3 (q4 _1 E F H)
       by_cases K:g.R≤g.Q
       · have M:=iU h4 (q5 _1 H I _0 K);have N:=bN h5 (q4 M _0 _1 I);exact q2 _s N
       · have M:=iW h4 (q5 _1 H I _0 K);have N:=bN h5 (q4 M _0 _1 I);exact q2 _s N
     · have I:=iR h3 (q5 _1 E F H _0);have K:=jl h4 (q4 I _0 _1 H);have ⟨M,_,_⟩:=_ivk.lin;exact q3 I K M
   · by_cases H:2≤c.Q
     · have I:=lN h3 (q4 _1 E F H);have K:=jb h4 (q5 _1 H I _0 F);have M:=bN h5 (q4 K _1 F I);exact q2 _s M
     · have I:=r1 h3 (q5 _1 E F H _0);have K:=jB h4 (q5 F I _0 _1 H);have ⟨M,_,_⟩:=_ivk.lin;exact q3 I K M
 · by_cases F:1≤c.C
   · have H:=lO h3 (q3 _1 E F);have I:=lP h4 (q5 H _1 F _0 E);have K:=bN h5 (q4 I _1 F H);exact q2 _s K
   · have H:=m0 h3 (q4 _1 E F _0);have I:=mK h4 (q5 H _0 _1 F E);have K:=bE h5 (q5 I _1 H E F);exact q2 _s K
set_option maxHeartbeats 0 in
lemma x82{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R514 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:2≤b.R
   · by_cases H:2≤b.U
     · have I:=lj h2 (q3 _0 F H)
       by_cases K:1≤c.B
       · have M:=eO h3 (q2 I K);have N:=eO h4 (q2 M I);have ⟨O,_,_⟩:=_ivk.lin;exact q2 N O
       · have M:=eP h3 (q2 K I)
         by_cases N:g.Q≤g.U
         · have O:=eS h4 (q4 M I K N);have ⟨S,_,_⟩:=_ivk.lin;exact q4 I M O S
         · have O:=iQ h4 (q4 M I K N);have ⟨S,_,_⟩:=_ivk.lin;exact q4 I M O S
     · have _1:=ll h2 (q3 _0 F H);exact x83 _c _s hne _0 _1
   · by_cases H:2≤b.U
     · have _1:=ln h2 (q4 _0 E F H);exact x84 _c _s hne _0 _1
     · have _1:=lp h2 (q4 _0 E F H);exact x85 _c _s hne _0 _1
 · by_cases F:2≤b.R+b.U
   · have _1:=lr h2 (q3 _0 E F);exact x86 _c _s hne _0 _1
   · have _1:=lu h2 (q3 _0 E F);exact x87 _c _s hne _0 _1
set_option maxHeartbeats 0 in
lemma x89{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R516 a b) (_1:R414 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤c.B
 · by_cases F:2≤c.R
   · by_cases H:2≤c.U
     · have I:=lU h3 (q4 _1 _0 F H);have K:=eP h4 (q3 I _0 _1);have ⟨M,_,_⟩:=_ivk.lin;exact q3 I K M
     · have I:=lV h3 (q4 _1 _0 F H)
       by_cases K:1≤g.C
       · by_cases M:g.R+1≤g.Q
         · have N:=eP h4 (q5 I _0 _1 K M);have ⟨O,_,_⟩:=_ivk.lin;exact q3 I N O
         · have N:=fh h4 (q5 I _0 _1 K M);have ⟨O,_,_⟩:=_ivk.lin;exact q3 I N O
       · by_cases M:1≤g.Q
         · have N:=i1 h4 (q6 I K _0 _1 H M);have ⟨O,_,_⟩:=_ivk.lin;exact q5 _0 _1 I N O
         · have N:=i2 h4 (q5 I M _0 _1 H);have ⟨O,_,_⟩:=_ivk.lin;exact q5 _0 _1 I N O
   · by_cases H:2≤c.U
     · have I:=lW h3 (q5 _1 _0 E F H)
       by_cases K:2≤g.R+g.U
       · have M:=iM h4 (q5 F I _0 _1 K);have ⟨N,_,_⟩:=_ivk.lin;exact q2 M N
       · have M:=lA h4 (q5 F I _0 _1 K);have ⟨N,_,_⟩:=_ivk.lin;exact q2 M N
     · have I:=lX h3 (q5 _1 _0 E F H)
       by_cases K:1≤g.C
       · have M:=lE h4 (q6 F I _0 _1 K H);have ⟨N,_,_⟩:=_ivk.lin;exact q4 H I M N
       · have M:=jJ h4 (q6 F I K _0 _1 H);have ⟨N,_,_⟩:=_ivk.lin;exact q5 _0 _1 I M N
 · by_cases F:2≤c.R+c.U
   · have H:=lY h3 (q4 _1 E _0 F)
     by_cases I:2≤g.U
     · have K:=lH h4 (q5 H _0 _1 E I);have ⟨M,_,_⟩:=_ivk.lin;exact q2 K M
     · have K:=lI h4 (q5 H _0 _1 E I);have ⟨M,_,_⟩:=_ivk.lin;exact q2 K M
   · have H:=lZ h3 (q4 _1 E _0 F)
     by_cases I:1≤g.C
     · have K:=lO h4 (q6 H _0 _1 E I F);have ⟨M,_,_⟩:=_ivk.lin;exact q5 _1 E H K M
     · have K:=m0 h4 (q6 H I _0 _1 E F);have ⟨M,_,_⟩:=_ivk.lin;exact q5 _0 _1 H K M
set_option maxHeartbeats 0 in
lemma x88{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R516 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:1≤b.D
 · by_cases F:b.Q≤b.U
   · have _1:=lQ h2 (q3 _0 E F);exact x89 _c _s hne _0 _1
   · have H:=r2 h2 (q3 _0 E F)
     by_cases I:1≤c.B
     · by_cases K:2≤c.R
       · have M:=r4 h3 (q5 H _0 K E F)
         have N:=bN h4 (q3 M _0 H)
         by_cases O:k.V≤0
         · have S:=bM h5 (q3 N O M);exact q2 _s S
         · have S:=bN h5 (q2 N O);exact q2 _s S
       · have M:=r5 h3 (q6 H _0 I K E F);have N:=bN h4 (q3 M _0 H);have O:=bN h5 (q3 N K M);exact q2 _s O
     · have K:=r6 h3 (q5 H I _0 E F);have M:=bE h4 (q4 K _0 H I);have N:=bw h5 (q4 M K H I);exact q2 _s N
 · have F:=r3 h2 (q2 _0 E)
   by_cases H:1≤c.B
   · by_cases I:2≤c.R
     · have K:=r7 h3 (q4 F _0 I E);have M:=l9 h4 (q4 K _0 E F);have N:=l9 h5 (q4 M _0 F K);exact q2 _s N
     · have K:=r8 h3 (q5 F _0 H I E);have M:=bN h4 (q4 K _0 E F);have N:=bN h5 (q4 M _0 F K);exact q2 _s N
   · have I:=r9 h3 (q4 F H _0 E);have K:=b2 h4 (q5 I _0 E F H);have M:=de h5 (q6 K _0 F I E H);exact q2 _s M
set_option maxHeartbeats 0 in
lemma x90{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R517 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:2≤b.R
   · by_cases H:b.Q≤b.U+1
     · have I:=ra h2 (q3 _0 F H);have K:=bN h3 (q2 I _0);have M:=bN h4 (q3 K _0 I);have N:=bN h5 (q2 M K);exact q2 _s N
     · have I:=r4 h2 (q3 _0 F H)
       have K:=bN h3 (q2 I _0)
       by_cases M:g.V≤0
       · have N:=bM h4 (q3 K M I);have O:=bQ h5 (q3 N I K);exact q2 _s O
       · have N:=bN h4 (q2 K M);have O:=bN h5 (q2 N K);exact q2 _s O
   · by_cases H:b.Q≤b.U+1
     · have I:=rb h2 (q4 _0 E F H);have K:=bN h3 (q2 I _0);have M:=bN h4 (q3 K _0 I);have N:=bN h5 (q2 M K);exact q2 _s N
     · have I:=r5 h2 (q4 _0 E F H);have K:=bN h3 (q2 I _0);have M:=bN h4 (q3 K F I);have N:=bN h5 (q2 M K);exact q2 _s N
 · by_cases F:b.Q≤b.U+1
   · have H:=rc h2 (q3 _0 E F);have I:=bE h3 (q3 H _0 E);have K:=bw h4 (q3 I _0 H);have M:=bx h5 (q4 K _0 H I);exact q2 _s M
   · have H:=r6 h2 (q3 _0 E F);have I:=bE h3 (q4 H _0 E F);have K:=bw h4 (q4 I H _0 E);have M:=bv h5 (q5 K _0 E H I);exact q2 _s M
set_option maxHeartbeats 0 in
lemma x92{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R520 a b) (_1:R656 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤c.D
 · by_cases F:1≤c.Q
   · have H:=eY h3 (q4 _1 _0 E F)
     by_cases I:2≤g.V
     · have K:=dC h4 (q3 H _1 I);have ⟨M,_,_⟩:=_ivk.lin;exact q2 K M
     · have K:=dD h4 (q3 H _1 I);have M:=bN h5 (q1 K);exact q2 _s M
   · have H:=eZ h3 (q4 _1 F _0 E)
     by_cases I:2≤g.U
     · have K:=dD h4 (q4 H _1 I F);have M:=bN h5 (q1 K);exact q2 _s M
     · have K:=j2 h4 (q4 H _1 I E);have M:=bN h5 (q4 K _1 E H);exact q2 _s M
 · by_cases F:2≤c.R+c.Q
   · by_cases H:2≤c.Q
     · have I:=f0 h3 (q4 _1 E _0 H);have K:=lx h4 (q3 I _1 E);have ⟨M,_,_⟩:=_ivk.lin;exact q4 _1 I K M
     · have I:=f1 h3 (q5 _1 E _0 F H);have K:=ly h4 (q4 I _1 E H);have ⟨M,_,_⟩:=_ivk.lin;exact q3 I K M
   · have H:=f2 h3 (q4 _1 E F _0);have I:=o4 h4 (q3 H _1 E);have K:=bN h5 (q3 I _1 H);exact q2 _s K
set_option maxHeartbeats 0 in
lemma x91{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R520 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:2≤b.R
   · by_cases H:2≤b.U
     · have _1:=re h2 (q3 _0 F H);exact x92 _c _s hne _0 _1
     · have I:=rf h2 (q3 _0 F H)
       have K:=bN h3 (q1 I)
       by_cases M:g.V≤0
       · have N:=bM h4 (q3 K M I);have O:=bQ h5 (q3 N I K);exact q2 _s O
       · have N:=bN h4 (q2 K M);have O:=bN h5 (q2 N K);exact q2 _s O
   · by_cases H:2≤b.U
     · have I:=rg h2 (q4 _0 E F H)
       by_cases K:1≤c.D
       · have M:=j0 h3 (q4 F I _0 K)
         by_cases N:g.R≤g.U+1
         · have O:=ok h4 (q4 M I _0 N);have S:=bN h5 (q4 O _0 I M);exact q2 _s S
         · by_cases O:g.R≤g.U+g.V+1
           · have S:=ow h4 (q5 M I _0 N O);have T:=oo h5 (q5 S _0 I M O);exact q2 _s T
           · have S:=ox h4 (q4 M I _0 O);have T:=fA h5 (q4 S _0 I M);exact q2 _s T
       · have M:=mx h3 (q4 F I K _0);have N:=rk h4 (q5 M F I K _0);have O:=oo h5 (q4 N F I M);exact q2 _s O
     · have I:=rh h2 (q4 _0 E F H);have K:=bN h3 (q1 I);have M:=bN h4 (q3 K F I);have N:=bN h5 (q2 M K);exact q2 _s N
 · by_cases F:2≤b.R+b.U
   · have H:=ri h2 (q3 _0 E F)
     by_cases I:1≤c.D
     · by_cases K:c.Q+1≤c.U
       · have M:=qj h3 (q5 H _0 I E K)
         by_cases N:g.R≤g.U
         · have O:=rm h4 (q5 M _0 E H N);have S:=bN h5 (q4 O _0 H M);exact q2 _s S
         · have O:=rn h4 (q5 M _0 E H N);have S:=oo h5 (q3 O H M);exact q2 _s S
       · have M:=rl h3 (q5 H _0 I E K);have N:=ro h4 (q5 H K M _0 E);have ⟨O,_,_⟩:=_ivk.lin;exact q4 H M N O
     · have K:=mE h3 (q4 H I _0 E);have M:=rp h4 (q5 K _0 E H I);have N:=oo h5 (q5 M H K _0 E);exact q2 _s N
   · have H:=rj h2 (q3 _0 E F);have I:=ld h3 (q3 H _0 E);have K:=bw h4 (q4 I H _0 E);have M:=bv h5 (q5 K _0 E H I);exact q2 _s M
set_option maxHeartbeats 0 in
lemma x93{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R522 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:b.Q≤b.R+b.U
 · have F:=rq h2 (q2 _0 E)
   by_cases H:1≤c.D
   · have I:=rs h3 (q3 F _0 H)
     by_cases K:2≤g.R+g.U
     · have M:=lt h4 (q4 I _0 F K);have N:=bE h5 (q2 M I);exact q2 _s N
     · by_cases M:2≤g.R+g.U+g.V
       · have N:=mK h4 (q5 I _0 F K M);have O:=bE h5 (q6 N M _0 F I K);exact q2 _s O
       · have N:=mL h4 (q4 I _0 F M);have O:=dc h5 (q1 N);exact q2 _s O
   · have I:=rt h3 (q3 F H _0);have K:=ru h4 (q4 I _0 F H);have M:=de h5 (q4 K F I _0);exact q2 _s M
 · have F:=rr h2 (q2 _0 E);have H:=de h3 (q2 F _0);have I:=df h4 (q4 H _0 F E);have K:=dr h5 (q4 I F H _0);exact q2 _s K
set_option maxHeartbeats 0 in
lemma x94{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R523 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:2≤b.R
   · have H:=mO h2 (q2 _0 F)
     by_cases I:c.Q≤1
     · have K:=fA h3 (q3 H _0 I);have M:=bv h4 (q3 K H _0);have N:=bo h5 (q3 M H K);exact q2 _s N
     · have K:=fC h3 (q3 H _0 I);have M:=bE h4 (q4 K H _0 I);have N:=bw h5 (q4 M I K H);exact q2 _s N
   · have H:=mP h2 (q3 _0 E F);have I:=ju h3 (q3 F H _0);have K:=de h4 (q4 I H _0 F);have M:=df h5 (q5 K _0 F H I);exact q2 _s M
 · have F:=mQ h2 (q2 _0 E);have H:=dc h3 (q2 F _0);have I:=dd h4 (q4 H F _0 E);have K:=bw h5 (q4 I _0 F H);exact q2 _s K
set_option maxHeartbeats 0 in
lemma x95{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R529 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:1≤b.I
 · by_cases F:b.R≤1
   · have H:=b2 h2 (q4 _0 E F _s);have I:=de h3 (q5 H _s _0 E F);have K:=ds h4 (q3 I H _0);have M:=bz h5 (q4 K _0 H I);exact q2 _s M
   · have H:=b5 h2 (q4 _0 E F _s);have I:=bE h3 (q4 H _s _0 E);have K:=bw h4 (q3 I H F);have M:=bx h5 (q4 K F H I);exact q2 _s M
 · by_cases F:b.R≤1
   · have H:=di h2 (q4 _s _0 E F);have I:=dc h3 (q2 H _0);have K:=dd h4 (q6 I _0 H _s E F);have M:=de h5 (q6 K H I _0 _s E);exact q2 _s M
   · have H:=dk h2 (q4 _s _0 E F);have I:=dc h3 (q2 H _0);have K:=dd h4 (q5 I _0 H _s E);have M:=bw h5 (q4 K H I _0);exact q2 _s M
set_option maxHeartbeats 0 in
lemma x96{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_9 a) (hne:b≠a) (_0:R531 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:b.R≤1
 · have F:=rA h2 (q2 _0 E);have H:=rC h3 (q4 F _0 E _s);have I:=bO h4 (q5 H _0 F E _s);have K:=dB h5 (q5 I _s _0 F H);exact q2 _s K
 · have F:=rB h2 (q2 _0 E)
   by_cases H:c.R≤c.Q
   · have I:=rD h3 (q4 F _0 H _s)
     by_cases K:g.R+g.V≤0
     · have M:=jt h4 (q4 I _0 F K);have N:=bo h5 (q4 M F I _0);exact q2 _s N
     · have M:=ju h4 (q4 I _0 F K);have N:=bw h5 (q5 M K _0 F I);exact q2 _s N
   · have I:=rE h3 (q5 F _0 H _s E);have K:=ju h4 (q6 I _s _0 E F H);have M:=de h5 (q7 K H I _0 E F _s);exact q2 _s M
set_option maxHeartbeats 0 in
lemma x97{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_10 a) (hne:b≠a) (_0:R687 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:4≤b.R
   · by_cases H:4≤b.Q
     · by_cases I:4≤b.U
       · have K:=ta h2 (q6 _s _0 E F H I);have M:=bN h3 (q1 K);have N:=bN h4 (q3 M _0 K);have O:=bN h5 (q2 N M);exact q2 _s O
       · by_cases K:4≤b.U+b.V
         · have M:=tb h2 (q7 _s _0 E F H I K)
           have N:=bN h3 (q2 M _0)
           by_cases O:g.V≤0
           · have S:=bM h4 (q3 N O M);have T:=bQ h5 (q3 S M N);exact q2 _s T
           · have S:=bN h4 (q2 N O);have T:=bN h5 (q2 S N);exact q2 _s T
         · by_cases M:b.U+b.V≤2
           · have N:=tc h2 (q6 _s _0 E F H M)
             by_cases O:c.V≤0
             · have S:=fB h3 (q2 N O)
               have T:=bA h4 (q2 S N)
               by_cases W:k.R≤1
               · have X:=bt h5 (q4 T N S W);exact q2 _s X
               · have X:=bu h5 (q3 T S W);exact q2 _s X
             · have S:=fC h3 (q2 N O);have T:=bI h4 (q3 S O N);have W:=bI h5 (q3 T N S);exact q2 _s W
           · have N:=td h2 (q7 _s _0 E F H K M);have O:=bN h3 (q3 N M _0);have S:=bN h4 (q3 O K N);have T:=bN h5 (q2 S O);exact q2 _s T
     · by_cases I:4≤b.Q+b.U
       · by_cases K:4≤b.U
         · have M:=te h2 (q6 _s _0 E F H K);have N:=bN h3 (q2 M _0);have O:=bN h4 (q3 N _0 M);have S:=bN h5 (q2 O N);exact q2 _s S
         · by_cases M:4≤b.U+b.V
           · have N:=tf h2 (q8 _s _0 E F H I K M)
             have O:=bN h3 (q2 N H)
             by_cases S:g.V≤0
             · have T:=bM h4 (q4 O S _0 N);have W:=bQ h5 (q4 T _0 N O);exact q2 _s W
             · have T:=bN h4 (q2 O S);have W:=bN h5 (q2 T O);exact q2 _s W
           · have N:=tg h2 (q7 _s _0 E F H I M);have O:=bN h3 (q4 N _0 H I);have S:=bN h4 (q3 O M N);have T:=bN h5 (q2 S O);exact q2 _s T
       · by_cases K:b.U+b.V≤2
         · have M:=ti h2 (q6 _s _0 E F H K);have N:=fC h3 (q2 M I);have O:=bI h4 (q3 N I M);have S:=bI h5 (q3 O M N);exact q2 _s S
         · have M:=tj h2 (q6 _s _0 E F I K);have N:=bN h3 (q3 M K I);have O:=bN h4 (q4 N _0 I M);have S:=bN h5 (q2 O N);exact q2 _s S
   · by_cases H:4≤b.Q
     · by_cases I:4≤b.U
       · have K:=tk h2 (q6 _s _0 E F H I);have M:=bN h3 (q1 K);have N:=bN h4 (q3 M _0 K);have O:=bN h5 (q2 N M);exact q2 _s O
       · by_cases K:4≤b.U+b.V
         · have M:=tm h2 (q7 _s _0 E F H I K);have N:=bN h3 (q3 M _0 K);have O:=bN h4 (q3 N F M);have S:=bN h5 (q2 O N);exact q2 _s S
         · by_cases M:b.U+b.V≤2
           · have N:=tn h2 (q6 _s _0 E F H M)
             by_cases O:c.V≤0
             · have S:=fB h3 (q3 N O _0);have T:=bA h4 (q3 S _0 N);have W:=bu h5 (q4 T S F N);exact q2 _s W
             · have S:=fC h3 (q2 N O);have T:=bI h4 (q3 S O N);have W:=bI h5 (q4 T _0 N S);exact q2 _s W
           · have N:=tp h2 (q7 _s _0 E F H K M);have O:=bN h3 (q3 N M _0);have S:=bN h4 (q3 O K N);have T:=bN h5 (q2 S O);exact q2 _s T
     · by_cases I:4≤b.Q+b.U
       · by_cases K:4≤b.U
         · have M:=tq h2 (q6 _s _0 E F H K);have N:=bN h3 (q2 M _0);have O:=bN h4 (q3 N _0 M);have S:=bN h5 (q2 O N);exact q2 _s S
         · by_cases M:4≤b.U+b.V
           · have N:=tr h2 (q8 _s _0 E F H I K M);have O:=bN h3 (q2 N H);have S:=bN h4 (q3 O F N);have T:=bN h5 (q2 S O);exact q2 _s T
           · have N:=ts h2 (q7 _s _0 E F H I M);have O:=bN h3 (q3 N _0 H);have S:=bN h4 (q3 O M N);have T:=bN h5 (q2 S O);exact q2 _s T
       · by_cases K:b.U+b.V≤2
         · have M:=tt h2 (q6 _s _0 E F H K);have N:=fC h3 (q2 M H);have O:=bI h4 (q3 N H M);have S:=bI h5 (q4 O _0 M N);exact q2 _s S
         · have M:=tu h2 (q6 _s _0 E F I K);have N:=bN h3 (q3 M K I);have O:=bN h4 (q4 N _0 I M);have S:=bN h5 (q2 O N);exact q2 _s S
 · by_cases F:4≤b.R+b.Q
   · by_cases H:4≤b.Q
     · by_cases I:4≤b.U
       · have K:=tv h2 (q5 E _s _0 H I);have M:=bI h3 (q1 K);have N:=bI h4 (q3 M _0 K);have O:=bI h5 (q3 N K M);exact q2 _s O
       · by_cases K:4≤b.U+b.V
         · have M:=tw h2 (q6 E _s _0 H I K);have N:=bI h3 (q3 M _0 K);have O:=bI h4 (q4 N _0 E M);have S:=bI h5 (q3 O M N);exact q2 _s S
         · by_cases M:b.U+b.V≤2
           · have N:=tx h2 (q5 E _s _0 H M)
             by_cases O:c.V≤0
             · have S:=du h3 (q3 N O _0);have T:=bc h4 (q3 S _0 N);have W:=b7 h5 (q3 T N S);exact q2 _s W
             · have S:=dc h3 (q2 N O)
               by_cases T:g.R≤1
               · have W:=b2 h4 (q4 S O N T);have X:=bw h5 (q4 W N S O);exact q2 _s X
               · have W:=b5 h4 (q3 S N T);have X:=bI h5 (q3 W N S);exact q2 _s X
           · have N:=ty h2 (q6 E _s _0 H K M);have O:=bI h3 (q3 N M _0);have S:=bI h4 (q3 O K N);have T:=bI h5 (q3 S N O);exact q2 _s T
     · by_cases I:4≤b.Q+b.U
       · by_cases K:4≤b.U
         · have M:=tz h2 (q6 E _s _0 F H K);have N:=bI h3 (q2 M _0);have O:=bI h4 (q3 N _0 M);have S:=bI h5 (q3 O M N);exact q2 _s S
         · by_cases M:4≤b.U+b.V
           · have N:=tA h2 (q7 E _s _0 F H K M);have O:=bI h3 (q2 N H);have S:=bI h4 (q4 O _0 E N);have T:=bI h5 (q3 S N O);exact q2 _s T
           · have N:=tB h2 (q7 E _s _0 F H I M);have O:=bI h3 (q3 N _0 H);have S:=bE h4 (q4 O _0 M N);have T:=bw h5 (q4 S M N O);exact q2 _s T
       · have K:=tC h2 (q6 E _s _0 F H I);have M:=dc h3 (q2 K H);have N:=b2 h4 (q5 M H K _0 E);have O:=bw h5 (q4 N K M H);exact q2 _s O
   · by_cases H:4≤b.R+b.Q+b.U
     · by_cases I:4≤b.Q+b.U
       · by_cases K:4≤b.U
         · have M:=tD h2 (q5 E _s _0 F K);have N:=bI h3 (q2 M _0);have O:=bI h4 (q3 N _0 M);have S:=bI h5 (q3 O M N);exact q2 _s S
         · have M:=tE h2 (q6 E _s _0 F I K);have N:=bI h3 (q2 M _0);have O:=bI h4 (q3 N _0 M);have S:=bI h5 (q3 O M N);exact q2 _s S
       · have K:=tF h2 (q6 E _s _0 F H I);have M:=bI h3 (q3 K _0 F);have N:=bE h4 (q5 M _0 E K I);have O:=bw h5 (q5 N _0 I K M);exact q2 _s O
     · have I:=tG h2 (q5 E _s _0 F H);have K:=bl h3 (q3 _0 H I);have M:=tH h4 (q4 K I _0 F);have N:=bD h5 (q4 M _0 I K);exact q2 _s N
set_option maxHeartbeats 0 in
lemma x99{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_10 a) (hne:b≠a) (_0:R688 a b) (_1:R403 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤c.C
 · by_cases F:c.Q+1≤c.V
   · have H:=tM h3 (q5 _1 _0 E _s F)
     by_cases I:1≤g.B
     · have K:=fU h4 (q6 H _s _0 _1 E I);have ⟨M,_,_⟩:=_ivk.lin;exact q4 E H K M
     · have K:=fV h4 (q6 H I _s _0 _1 E);have ⟨M,_,_⟩:=_ivk.lin;exact q4 E H K M
   · have H:=tN h3 (q5 _1 _0 E _s F);have I:=bI h4 (q2 H E);have K:=bI h5 (q3 I _1 H);exact q2 _s K
 · by_cases F:c.R≤c.Q+c.V
   · have H:=fo h3 (q4 _1 E _0 F)
     by_cases I:1≤g.B
     · have K:=fp h4 (q5 H _1 I _0 E);have M:=bN h5 (q4 K _1 E H);exact q2 _s M
     · have K:=fq h4 (q5 H I _1 _0 E);have M:=bI h5 (q4 K _1 E H);exact q2 _s M
   · by_cases H:c.R≤c.Q+2*c.V
     · have I:=jE h3 (q5 _1 E _0 F H);have K:=bI h4 (q3 I _1 E);have M:=bE h5 (q4 K _1 I H);exact q2 _s M
     · have I:=qz h3 (q4 _1 E _0 H);have K:=l5 h4 (q5 _1 H I _0 E);have M:=bI h5 (q2 K I);exact q2 _s M
set_option maxHeartbeats 0 in
lemma x98{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_10 a) (hne:b≠a) (_0:R688 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:b.R≤b.Q
 · by_cases F:b.R≤b.U
   · have H:=iT h2 (q4 _s _0 E F)
     have I:=tK h3 (q3 H _0 _s)
     by_cases K:1≤g.B
     · by_cases M:2≤g.U
       · have N:=eW h4 (q6 I _s _0 H K M);have ⟨O,_,_⟩:=_ivk.lin;exact q5 _0 H I N O
       · have N:=fU h4 (q6 I _s _0 H K M);have ⟨O,_,_⟩:=_ivk.lin;exact q5 _0 H I N O
     · by_cases M:2≤g.U
       · have N:=tL h4 (q6 I K _s _0 H M);have ⟨O,_,_⟩:=_ivk.lin;exact q5 _0 H I N O
       · have N:=fV h4 (q6 I K _s _0 H M);have ⟨O,_,_⟩:=_ivk.lin;exact q5 _0 H I N O
   · have _1:=lF h2 (q4 _s _0 E F);exact x99 _c _s hne _0 _1
 · by_cases F:b.R≤b.Q+b.U
   · by_cases H:b.R≤b.U
     · have I:=iV h2 (q4 _s _0 E H)
       by_cases K:c.Q≤c.U
       · have M:=tO h3 (q4 I _0 _s K)
         by_cases N:2≤g.U
         · have O:=tL h4 (q5 M _s _0 I N);have ⟨S,_,_⟩:=_ivk.lin;exact q5 _0 I M O S
         · have O:=fV h4 (q5 M _s _0 I N);have ⟨S,_,_⟩:=_ivk.lin;exact q5 _0 I M O S
       · have M:=tP h3 (q4 I _0 _s K);have N:=jj h4 (q5 M _s _0 I K);have O:=bI h5 (q4 N K M I);exact q2 _s O
     · have I:=tI h2 (q5 _s _0 E F H);have K:=tQ h3 (q5 I _0 E _s H);have M:=bD h4 (q4 K H I E);have N:=bI h5 (q4 M E I K);exact q2 _s N
   · have H:=tJ h2 (q4 _s _0 F E);have I:=l7 h3 (q5 H _s _0 F E);have K:=bI h4 (q4 I _s _0 H);have M:=bE h5 (q4 K H I E);exact q2 _s M
set_option maxHeartbeats 0 in
lemma x100{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_10 a) (hne:b≠a) (_0:R689 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:4≤b.R
   · by_cases H:4≤b.Q
     · have I:=tR h2 (q5 _s _0 E F H)
       by_cases K:c.V≤0
       · have M:=fB h3 (q2 I K)
         have N:=bA h4 (q2 M I)
         by_cases O:k.R≤1
         · have S:=bt h5 (q4 N I M O);exact q2 _s S
         · have S:=bu h5 (q3 N M O);exact q2 _s S
       · have M:=fC h3 (q2 I K);have N:=bI h4 (q3 M K I);have O:=bI h5 (q3 N I M);exact q2 _s O
     · by_cases I:4≤b.Q+b.V
       · have K:=tS h2 (q6 _s _0 E F H I);have M:=fC h3 (q2 K H);have N:=bI h4 (q3 M H K);have O:=bI h5 (q3 N K M);exact q2 _s O
       · by_cases K:b.Q+b.U+b.V≤2
         · have M:=tT h2 (q5 _s _0 E F K);have N:=iF h3 (q2 M _0);have O:=bI h4 (q3 N _0 M);have S:=bI h5 (q3 O M N);exact q2 _s S
         · have M:=tU h2 (q6 _s _0 E F I K)
           by_cases N:c.Q≤1
           · have O:=fA h3 (q4 M K N _0);have S:=bx h4 (q3 O _0 M);have T:=bA h5 (q3 S M O);exact q2 _s T
           · have O:=fC h3 (q4 M K N _0);have S:=bI h4 (q4 O _0 M N);have T:=bI h5 (q3 S M O);exact q2 _s T
   · by_cases H:4≤b.R+b.Q
     · by_cases I:4≤b.Q
       · have K:=tV h2 (q5 _s _0 E F I)
         by_cases M:c.V≤0
         · have N:=fB h3 (q3 K M _0);have O:=bA h4 (q3 N _0 K);have S:=bu h5 (q4 O N F K);exact q2 _s S
         · have N:=fC h3 (q2 K M);have O:=bI h4 (q3 N M K);have S:=bI h5 (q4 O _0 K N);exact q2 _s S
       · by_cases K:4≤b.Q+b.V
         · have M:=tW h2 (q7 _s _0 E F H I K);have N:=fC h3 (q2 M I);have O:=bI h4 (q3 N I M);have S:=bI h5 (q4 O _0 M N);exact q2 _s S
         · have M:=tX h2 (q6 _0 _s E F H K);have N:=fC h3 (q4 M _0 F H);have O:=bI h4 (q5 N _0 M F H);have S:=bE h5 (q6 O _0 H K M N);exact q2 _s S
     · by_cases I:b.Q+b.U+b.V≤2
       · have K:=tY h2 (q5 _s _0 E F I);have M:=ue h3 (q4 _0 I K F);have N:=bI h4 (q3 M F K);have O:=bE h5 (q5 N _0 I K M);exact q2 _s O
       · have K:=tZ h2 (q5 _s _0 E H I);have M:=fC h3 (q4 K I _0 E);have N:=bI h4 (q5 M _0 E I K);have O:=bE h5 (q6 N _0 E H K M);exact q2 _s O
 · by_cases F:1≤b.C
   · by_cases H:4≤b.R+b.Q
     · by_cases I:4≤b.Q
       · have K:=u5 h2 (q5 _0 E _s F I)
         by_cases M:c.V≤0
         · have N:=du h3 (q3 K M _0);have O:=bc h4 (q3 N _0 K);have S:=b7 h5 (q3 O K N);exact q2 _s S
         · have N:=dc h3 (q2 K M)
           by_cases O:g.R≤1
           · have S:=b2 h4 (q4 N M K O);have T:=bw h5 (q4 S K N M);exact q2 _s T
           · have S:=b5 h4 (q3 N K O);have T:=bI h5 (q3 S K N);exact q2 _s T
       · have K:=u6 h2 (q6 _0 E _s F H I);have M:=dc h3 (q2 K I);have N:=b2 h4 (q6 M I K _0 E H);have O:=bw h5 (q4 N K M I);exact q2 _s O
     · by_cases I:4≤b.Q+b.V
       · have K:=u7 h2 (q6 _0 E _s F H I);have M:=bl h3 (q3 K _0 F);have N:=tH h4 (q5 M K _0 H F);have O:=bD h5 (q5 N _0 F K M);exact q2 _s O
       · have K:=u8 h2 (q5 _0 E _s F I);have M:=dc h3 (q3 K _0 H);have N:=b5 h4 (q5 M K _0 E I);have O:=bE h5 (q5 N _0 K M I);exact q2 _s O
   · by_cases H:4≤b.R+b.Q
     · by_cases I:4≤b.Q
       · have K:=u9 h2 (q5 _0 E F _s I)
         have M:=dc h3 (q1 K)
         by_cases N:g.R≤1
         · have O:=b2 h4 (q3 M K N);have S:=bw h5 (q3 O K M);exact q2 _s S
         · have O:=b5 h4 (q3 M K N);have S:=bI h5 (q3 O K M);exact q2 _s S
       · have K:=ua h2 (q6 _0 E F _s H I);have M:=dc h3 (q5 K _0 E H I);have N:=b2 h4 (q6 M I K _0 E H);have O:=bw h5 (q7 N _0 E H K M I);exact q2 _s O
     · by_cases I:3≤b.R+b.Q+b.U
       · have K:=ub h2 (q6 _0 E F _s I H);have M:=dc h3 (q4 K _0 E I);have N:=b2 h4 (q5 M _0 K E I);have O:=bw h5 (q6 N _0 E I K M);exact q2 _s O
       · by_cases K:4≤b.R+b.Q+b.U+b.V
         · have M:=uc h2 (q6 _0 E F _s I K);have N:=dc h3 (q5 M _0 E K I);have O:=b2 h4 (q6 N I M _0 K E);have S:=bw h5 (q7 O _0 E K M N I);exact q2 _s S
         · have M:=ud h2 (q5 _0 E F _s K);have N:=uf h3 (q3 _0 K M);have O:=dw h4 (q4 N _0 M E);have S:=bE h5 (q5 O N _0 K M);exact q2 _s S
set_option maxHeartbeats 0 in
lemma x102{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_10 a) (hne:b≠a) (_0:R690 a b) (_1:R773 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:c.R≤c.Q+c.V
 · have F:=fo h3 (q3 _1 _0 E)
   by_cases H:1≤g.B
   · have I:=fp h4 (q4 F _1 H _0);have K:=bN h5 (q3 I _1 F);exact q2 _s K
   · have I:=fq h4 (q4 F H _1 _0);have K:=bI h5 (q3 I _1 F);exact q2 _s K
 · by_cases F:c.R≤c.Q+2*c.V
   · have H:=jE h3 (q4 _1 _0 E F);have I:=bI h4 (q2 H _1);have K:=bE h5 (q4 I _1 H F);exact q2 _s K
   · have H:=qz h3 (q3 _1 _0 F);have I:=l5 h4 (q4 _1 F H _0);have K:=bI h5 (q2 I H);exact q2 _s K
set_option maxHeartbeats 0 in
lemma x101{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_10 a) (hne:b≠a) (_0:R690 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:b.R≤b.Q
 · have _1:=ug h2 (q3 _0 _s E);exact x102 _c _s hne _0 _1
 · have F:=uh h2 (q3 _0 _s E)
   by_cases H:1≤c.D
   · have I:=l7 h3 (q4 F _0 H E);have K:=bI h4 (q3 I F H);have M:=bE h5 (q4 K F I E);exact q2 _s M
   · have I:=ui h3 (q4 F H _0 E);have K:=uj h4 (q4 I _0 F H);have ⟨M,_,_⟩:=_ivk.lin;exact q4 F I K M
set_option maxHeartbeats 0 in
lemma x103{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_10 a) (hne:b≠a) (_0:R692 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:4≤b.R
   · by_cases H:4≤b.Q+b.U
     · by_cases I:4≤b.U
       · have K:=um h2 (q5 _s _0 E F I)
         by_cases M:2≤c.Q
         · have N:=eO h3 (q3 _0 K M);have O:=eO h4 (q2 N K);have ⟨S,_,_⟩:=_ivk.lin;exact q2 O S
         · have N:=fd h3 (q3 _0 K M)
           by_cases O:2≤g.U
           · have S:=eU h4 (q3 N K O);have ⟨T,_,_⟩:=_ivk.lin;exact q3 N S T
           · have S:=fM h4 (q3 N K O);have ⟨T,_,_⟩:=_ivk.lin;exact q3 N S T
       · by_cases K:4≤b.U+b.V
         · have M:=un h2 (q7 _s _0 E F H I K)
           by_cases N:2≤c.Q
           · have O:=eO h3 (q5 _0 I K M N);have S:=eO h4 (q4 O _0 K M);have ⟨T,_,_⟩:=_ivk.lin;exact q2 S T
           · have O:=fd h3 (q5 _0 I K M N)
             by_cases S:2≤g.U
             · have T:=jk h4 (q6 O _0 K M S N);have ⟨W,_,_⟩:=_ivk.lin;exact q3 O T W
             · have T:=fM h4 (q5 O _0 K M S);have ⟨W,_,_⟩:=_ivk.lin;exact q3 O T W
         · have M:=uo h2 (q7 _s _0 E F H I K)
           by_cases N:2≤c.Q
           · have O:=fr h3 (q4 M _0 K N);have S:=fT h4 (q4 O _0 K M);have ⟨T,_,_⟩:=_ivk.lin;exact q5 _0 M O S T
           · have O:=jC h3 (q4 M _0 K N);have S:=fV h4 (q5 O _0 K M N);have ⟨T,_,_⟩:=_ivk.lin;exact q3 O S T
     · have I:=up h2 (q5 _s _0 E F H);have K:=bN h3 (q3 I _0 H);have M:=bN h4 (q3 K _0 I);have N:=bN h5 (q2 M K);exact q2 _s N
   · by_cases H:4≤b.R+b.Q
     · by_cases I:4≤b.Q+b.U
       · by_cases K:4≤b.U
         · have M:=uq h2 (q6 _s _0 E F H K)
           by_cases N:2≤c.U
           · have O:=eO h3 (q4 _0 M F N);have S:=eO h4 (q2 O M);have ⟨T,_,_⟩:=_ivk.lin;exact q2 S T
           · have O:=iN h3 (q4 _0 M F N)
             by_cases S:2≤g.Q
             · by_cases T:2≤g.V
               · have W:=eU h4 (q5 O M S T _0);have ⟨X,_,_⟩:=_ivk.lin;exact q3 T W X
               · have W:=fb h4 (q5 O M S T _0);have X:=bN h5 (q1 W);exact q2 _s X
             · have T:=fe h4 (q4 O M S _0);have W:=bN h5 (q1 T);exact q2 _s W
         · by_cases M:4≤b.U+b.V
           · have N:=ur h2 (q8 _s _0 E F H K M I)
             by_cases O:2≤c.Q
             · have S:=uC h3 (q5 _0 K M N O);have T:=j9 h4 (q6 _0 N O S M K);have W:=bN h5 (q5 T _0 K N S);exact q2 _s W
             · have S:=uD h3 (q6 _0 K M N O F);have T:=fM h4 (q7 _0 F K M N O S);have ⟨W,_,_⟩:=_ivk.lin;exact q3 S T W
           · have N:=us h2 (q8 _s _0 E F H I K M)
             by_cases O:2≤c.U
             · have S:=o5 h3 (q5 N _0 M F O);have T:=fV h4 (q5 S _0 M N O);have ⟨W,_,_⟩:=_ivk.lin;exact q3 S T W
             · have S:=oI h3 (q5 N _0 M F O);have T:=fu h4 (q5 S _0 M N O);have ⟨W,_,_⟩:=_ivk.lin;exact q6 _0 M N S T W
       · have K:=ut h2 (q6 _s _0 E F H I);have M:=bN h3 (q3 K _0 I);have N:=bN h4 (q3 M _0 K);have O:=bN h5 (q2 N M);exact q2 _s O
     · by_cases I:4≤b.Q+b.U
       · by_cases K:4≤b.U
         · have M:=uu h2 (q5 _s _0 E H K)
           by_cases N:c.R≤c.U
           · have O:=iS h3 (q5 _0 M E H N);have S:=j8 h4 (q5 _0 E H M O);have ⟨T,_,_⟩:=_ivk.lin;exact q6 _0 E M O S T
           · have O:=oR h3 (q5 _0 M E H N);have S:=iP h4 (q6 _0 E H M O N);have ⟨T,_,_⟩:=_ivk.lin;exact q6 _0 H M O S T
         · by_cases M:4≤b.U+b.V
           · have N:=uv h2 (q7 _s _0 E H I K M);have O:=mw h3 (q6 _0 K M N E H);have S:=oS h4 (q7 O _0 E H K M N);have ⟨T,_,_⟩:=_ivk.lin;exact q5 _0 N O S T
           · have N:=uw h2 (q6 _s _0 E H I M);have O:=uE h3 (q5 N _0 M H E);have S:=bI h4 (q4 O _0 H N);have T:=bI h5 (q4 S E N O);exact q2 _s T
       · have K:=ux h2 (q5 _s _0 E H I);have M:=bN h3 (q3 K _0 I);have N:=bN h4 (q3 M _0 K);have O:=bN h5 (q2 N M);exact q2 _s O
 · by_cases F:4≤b.R+b.Q+b.U
   · by_cases H:4≤b.R+b.U
     · have I:=uy h2 (q4 _0 E _s H);have K:=uF h3 (q3 I _0 E);have M:=ou h4 (q3 K _0 I);have ⟨N,_,_⟩:=_ivk.lin;exact q5 _0 I K M N
     · by_cases I:4≤b.R+b.U+b.V
       · have K:=uz h2 (q6 _0 E _s H I F);have M:=iZ h3 (q5 K _0 H I E);have N:=bN h4 (q3 M _0 K);have O:=bN h5 (q5 N _0 I K M);exact q2 _s O
       · have K:=uA h2 (q6 _0 E _s F H I);have M:=uG h3 (q4 _0 I K E);have N:=uH h4 (q5 M _0 K E I);have ⟨O,_,_⟩:=_ivk.lin;exact q6 _0 I K M N O
   · have H:=uB h2 (q3 _s _0 F);have I:=bI h3 (q3 H _0 F);have K:=bE h4 (q3 I H _0);have M:=bw h5 (q4 K _0 H I);exact q2 _s M
set_option maxHeartbeats 0 in
lemma x104{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_10 a) (hne:b≠a) (_0:R694 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:4≤b.R
   · have H:=uJ h2 (q4 _s _0 E F)
     have I:=bN h3 (q2 H _0)
     by_cases K:g.V≤0
     · have M:=bM h4 (q4 I K _0 H);have N:=bQ h5 (q4 M _0 H I);exact q2 _s N
     · have M:=bN h4 (q2 I K);have N:=bN h5 (q2 M I);exact q2 _s N
   · by_cases H:4≤b.R+b.Q
     · have I:=uK h2 (q5 _s _0 E F H);have K:=bN h3 (q2 I _0);have M:=bN h4 (q3 K F I);have N:=bN h5 (q2 M K);exact q2 _s N
     · by_cases I:4≤b.R+b.Q+b.U
       · have K:=uL h2 (q5 _s _0 E H I);have M:=bN h3 (q2 K _0);have N:=bN h4 (q3 M _0 K);have O:=bN h5 (q2 N M);exact q2 _s O
       · have K:=uM h2 (q4 _s _0 E I);have M:=bN h3 (q3 K _0 I);have N:=bN h4 (q3 M _0 K);have O:=bN h5 (q2 N M);exact q2 _s O
 · have F:=uN h2 (q3 _s _0 E);have H:=bw h3 (q3 F _0 E);have I:=bx h4 (q4 H _0 E F);have K:=bA h5 (q4 I _0 F H);exact q2 _s K
set_option maxHeartbeats 0 in
lemma x105{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_10 a) (hne:b≠a) (_0:R696 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:4≤b.R
   · have H:=uP h2 (q4 _s _0 E F);have I:=iF h3 (q2 H _0);have K:=bI h4 (q3 I _0 H);have M:=bI h5 (q3 K H I);exact q2 _s M
   · by_cases H:4≤b.R+b.V
     · have I:=uQ h2 (q5 _s _0 E F H);have K:=ue h3 (q2 I F);have M:=bI h4 (q3 K F I);have N:=bE h5 (q4 M I K E);exact q2 _s N
     · have I:=uR h2 (q4 _0 _s E H);have K:=uT h3 (q4 I _0 E H);have M:=bD h4 (q5 K H I _0 E);have N:=bE h5 (q6 M _0 E I K H);exact q2 _s N
 · have F:=uS h2 (q3 _s _0 E);have H:=uU h3 (q3 F _0 E);have I:=dk h4 (q3 H F _0);have K:=dc h5 (q2 I H);exact q2 _s K
set_option maxHeartbeats 0 in
lemma x107{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_10 a) (hne:b≠a) (_0:R698 a b) (_1:R231 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤c.C
 · by_cases F:c.U≤c.V
   · have H:=fY h3 (q4 _1 _0 E F)
     by_cases I:1≤g.B
     · have K:=fU h4 (q5 H _0 _1 E I);have ⟨M,_,_⟩:=_ivk.lin;exact q3 H K M
     · have K:=i0 h4 (q5 H I _0 _1 E);have ⟨M,_,_⟩:=_ivk.lin;exact q3 H K M
   · have H:=fZ h3 (q4 _1 _0 E F);have I:=bI h4 (q4 H _0 _1 E);have K:=bI h5 (q3 I _1 H);exact q2 _s K
 · by_cases F:c.R≤c.Q+c.V+1
   · have H:=l4 h3 (q4 _1 E _0 F)
     by_cases I:1≤g.B
     · have K:=fp h4 (q4 H _1 I E);have M:=bN h5 (q4 K _1 E H);exact q2 _s M
     · have K:=fX h4 (q4 H I _1 E);have M:=bI h5 (q4 K _1 E H);exact q2 _s M
   · by_cases H:c.R≤c.Q+2*c.V+1
     · have I:=l5 h3 (q5 _1 E _0 F H);have K:=bI h4 (q3 I _1 E);have M:=bE h5 (q4 K _1 I H);exact q2 _s M
     · have I:=qq h3 (q4 _1 E _0 H);have K:=oQ h4 (q5 _1 H I _0 E);have M:=bE h5 (q4 K I _1 H);exact q2 _s M
set_option maxHeartbeats 0 in
lemma x106{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_10 a) (hne:b≠a) (_0:R698 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:b.R+1≤b.Q
 · by_cases F:b.R+1≤b.U
   · have H:=eV h2 (q4 _0 _s E F)
     by_cases I:c.Q≤c.U
     · have K:=eT h3 (q3 H _0 I)
       by_cases M:1≤g.B
       · have N:=eW h4 (q4 K _0 H M);have ⟨O,_,_⟩:=_ivk.lin;exact q5 _0 H K N O
       · have N:=eX h4 (q4 K M _0 H);have ⟨O,_,_⟩:=_ivk.lin;exact q5 _0 H K N O
     · have K:=fW h3 (q3 H _0 I)
       by_cases M:1≤g.B
       · have N:=fp h4 (q5 K _0 H M I);have O:=bN h5 (q4 N _0 H K);exact q2 _s O
       · have N:=fX h4 (q5 K M _0 H I);have O:=bI h5 (q4 N _0 H K);exact q2 _s O
   · have _1:=fN h2 (q4 _0 _s E F);exact x107 _c _s hne _0 _1
 · by_cases F:b.R+1≤b.Q+b.U
   · by_cases H:b.R+1≤b.U
     · have I:=jo h2 (q4 _0 _s E H)
       by_cases K:c.Q≤c.U
       · have M:=qr h3 (q3 I _0 K);have N:=eX h4 (q3 M _0 I);have ⟨O,_,_⟩:=_ivk.lin;exact q5 _0 I M N O
       · have M:=jH h3 (q3 I _0 K)
         by_cases N:1≤g.C
         · have O:=fX h4 (q5 M _0 I N K);have S:=bI h5 (q4 O I M N);exact q2 _s S
         · have O:=oK h4 (q5 M N _0 I K);have ⟨S,_,_⟩:=_ivk.lin;exact q4 I M O S
     · have I:=oH h2 (q5 _0 _s E F H);have K:=iA h3 (q4 I _0 E H);have M:=bI h4 (q4 K _0 I H);have N:=bE h5 (q4 M E I K);exact q2 _s N
   · have H:=qp h2 (q3 _0 _s F);have I:=qt h3 (q4 H _0 F E);have K:=bw h4 (q3 I _0 H);have M:=bv h5 (q3 K H I);exact q2 _s M
set_option maxHeartbeats 0 in
lemma x108{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_10 a) (hne:b≠a) (_0:R699 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:2≤b.R+b.Q
 · by_cases F:2≤b.Q
   · have H:=qA h2 (q3 _0 _s F)
     by_cases I:c.U≤c.V
     · have K:=qD h3 (q3 H _0 I)
       by_cases M:1≤g.B
       · by_cases N:3≤g.R
         · have O:=jp h4 (q5 K _0 H M N);have S:=bN h5 (q4 O _0 H K);exact q2 _s S
         · have O:=jq h4 (q5 K _0 H M N);have S:=bN h5 (q4 O _0 H K);exact q2 _s S
       · have N:=jr h4 (q4 K M _0 H);have O:=bE h5 (q5 N _0 H K M);exact q2 _s O
     · have K:=jI h3 (q3 H _0 I);have M:=bE h4 (q3 K _0 H);have N:=de h5 (q4 M _0 H K);exact q2 _s N
   · have H:=qB h2 (q4 _0 _s E F);have I:=qE h3 (q3 H _0 F);have K:=bv h4 (q4 I H _0 F);have M:=bo h5 (q4 K I H _0);exact q2 _s M
 · have F:=qC h2 (q3 _0 E _s);have H:=qF h3 (q3 _0 E F);have I:=ld h4 (q3 H F _0);have K:=bw h5 (q4 I H _0 F);exact q2 _s K
set_option maxHeartbeats 0 in
lemma x110{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_10 a) (hne:b≠a) (_0:R704 a b) (_1:R815 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤c.D
 · by_cases F:3≤c.Q
   · by_cases H:4≤c.U
     · have I:=vc h3 (q5 _1 _0 E F H)
       by_cases K:g.R≤g.U+1
       · by_cases M:g.R≤g.V+1
         · have N:=vk h4 (q4 I _1 K M);have ⟨O,_,_⟩:=_ivk.lin;exact q4 _1 I N O
         · have N:=vl h4 (q4 I _1 K M);have ⟨O,_,_⟩:=_ivk.lin;exact q3 I N O
       · by_cases M:g.R≤g.V+1
         · have N:=vm h4 (q4 I _1 K M);have ⟨O,_,_⟩:=_ivk.lin;exact q4 _1 I N O
         · have N:=vn h4 (q4 I _1 K M);have ⟨O,_,_⟩:=_ivk.lin;exact q3 I N O
     · have I:=vd h3 (q5 _1 _0 E F H)
       by_cases K:g.U≤g.V
       · have M:=vo h4 (q6 I _1 _0 E H K);have ⟨N,_,_⟩:=_ivk.lin;exact q4 _1 I M N
       · by_cases M:g.V≤2
         · have N:=vp h4 (q6 I _1 _0 E H M);have O:=bN h5 (q3 N _1 I);exact q2 _s O
         · have N:=vq h4 (q7 I _1 H _0 E K M);have ⟨O,_,_⟩:=_ivk.lin;exact q3 M N O
   · by_cases H:4≤c.Q+c.U
     · by_cases I:4≤c.U
       · have K:=ve h3 (q5 _1 _0 E F I)
         by_cases M:g.R≤g.U+1
         · have N:=vl h4 (q3 K _1 M);have ⟨O,_,_⟩:=_ivk.lin;exact q3 K N O
         · by_cases N:g.R≤g.U+g.V+1
           · have O:=vn h4 (q4 K _1 M N);have ⟨S,_,_⟩:=_ivk.lin;exact q3 K O S
           · have O:=vr h4 (q3 _1 K N);have ⟨S,_,_⟩:=_ivk.lin;exact q3 K O S
       · have K:=vf h3 (q6 _1 _0 E F H I);have M:=vs h4 (q6 K _1 _0 E F I);have N:=bN h5 (q5 M _0 _1 K I);exact q2 _s N
     · have I:=vg h3 (q4 _0 _1 E H);have K:=vt h4 (q5 _0 _1 E H I);have ⟨M,_,_⟩:=_ivk.lin;exact q4 _1 I K M
 · by_cases F:4≤c.R+c.Q
   · by_cases H:4≤c.Q
     · have I:=vh h3 (q4 _1 E _0 H)
       by_cases K:g.U≤g.V
       · have M:=vu h4 (q5 I _1 _0 E K);have ⟨N,_,_⟩:=_ivk.lin;exact q4 _1 I M N
       · have M:=vv h4 (q5 I _1 _0 E K);have ⟨N,_,_⟩:=_ivk.lin;exact q5 _0 _1 I M N
     · have I:=vi h3 (q5 _1 E _0 F H);have K:=vw h4 (q5 I _1 _0 E H);have ⟨M,_,_⟩:=_ivk.lin;exact q5 _0 _1 I K M
   · have H:=vj h3 (q4 _1 E F _0);have I:=vx h4 (q5 H _1 F _0 E);have ⟨K,_,_⟩:=_ivk.lin;exact q4 _1 H I K
set_option maxHeartbeats 0 in
lemma x111{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_10 a) (hne:b≠a) (_0:R704 a b) (_1:R819 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤c.D
 · by_cases F:c.R+1≤c.U
   · by_cases H:c.R+c.Q+1≤c.U
     · have I:=vy h3 (q4 _1 _0 E H)
       by_cases K:4≤g.U
       · have M:=vC h4 (q3 I _1 K);have ⟨N,_,_⟩:=_ivk.lin;exact q4 _1 I M N
       · by_cases M:4≤g.U+g.V
         · have N:=vD h4 (q4 I _1 K M);have ⟨O,_,_⟩:=_ivk.lin;exact q4 _1 I N O
         · have N:=vE h4 (q3 _1 I M);have ⟨O,_,_⟩:=_ivk.lin;exact q4 _1 I N O
     · have I:=vz h3 (q5 _1 _0 E F H)
       by_cases K:4≤2*g.V
       · have M:=vF h4 (q4 I _1 K H);have N:=bN h5 (q4 M _1 I H);exact q2 _s N
       · have M:=vG h4 (q4 I _1 _0 K);have ⟨N,_,_⟩:=_ivk.lin;exact q3 K M N
   · have H:=vA h3 (q4 _1 _0 E F)
     by_cases I:g.Q≤2*g.V
     · have K:=vH h4 (q5 H _1 _0 E I);have M:=bN h5 (q3 K _1 H);exact q2 _s M
     · have K:=vI h4 (q6 H _1 _0 E F I);have ⟨M,_,_⟩:=_ivk.lin;exact q4 H I K M
 · have F:=vB h3 (q3 _1 E _0)
   by_cases H:g.U≤g.V
   · have I:=vJ h4 (q4 F _1 _0 H);have K:=bN h5 (q2 I F);exact q2 _s K
   · have I:=vK h4 (q4 F _1 _0 H);have ⟨K,_,_⟩:=_ivk.lin;exact q4 F H I K
set_option maxHeartbeats 0 in
lemma x112{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_10 a) (hne:b≠a) (_0:R704 a b) (_1:R823 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤c.D
 · by_cases F:4≤c.R+c.U
   · have H:=vQ h3 (q4 _0 _1 E F)
     by_cases I:4≤g.U
     · have K:=vT h4 (q4 H _0 _1 I);have M:=bI h5 (q2 K H);exact q2 _s M
     · by_cases K:4≤g.U+g.V
       · have M:=vU h4 (q5 H _0 _1 I K);have N:=bI h5 (q3 M H _1);exact q2 _s N
       · have M:=vV h4 (q4 H _0 _1 K);have N:=bE h5 (q5 M _0 _1 H K);exact q2 _s N
   · have H:=vR h3 (q4 _0 _1 E F)
     by_cases I:4≤g.U+2*g.V
     · have K:=vW h4 (q5 H _0 _1 I F);have ⟨M,_,_⟩:=_ivk.lin;exact q5 _0 _1 H K M
     · have K:=vX h4 (q4 H _0 _1 I);have ⟨M,_,_⟩:=_ivk.lin;exact q5 _0 _1 H K M
 · have F:=vS h3 (q3 _0 _1 E);have H:=vY h4 (q4 F _0 _1 E);have ⟨I,_,_⟩:=_ivk.lin;exact q5 _0 _1 F H I
set_option maxHeartbeats 0 in
lemma x109{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_10 a) (hne:b≠a) (_0:R704 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:4≤b.R
   · by_cases H:4≤b.U
     · have _1:=uW h2 (q3 _0 F H);exact x110 _c _s hne _0 _1
     · by_cases I:4≤2*b.U
       · by_cases K:b.U+b.V≤2
         · have M:=uX h2 (q4 _0 F I K)
           have N:=bN h3 (q3 M _0 I)
           by_cases O:g.V≤0
           · have S:=bM h4 (q4 N O _0 M);have T:=bQ h5 (q4 S _0 M N);exact q2 _s T
           · have S:=bN h4 (q2 N O);have T:=bN h5 (q2 S N);exact q2 _s T
         · have M:=uY h2 (q4 _0 F H K)
           by_cases N:2≤c.Q
           · have O:=mr h3 (q5 _0 H K M N);have S:=mr h4 (q3 _0 M O);have ⟨T,_,_⟩:=_ivk.lin;exact q3 O S T
           · have O:=uD h3 (q5 _0 H K M N);have S:=fM h4 (q4 _0 M O N);have ⟨T,_,_⟩:=_ivk.lin;exact q3 O S T
       · have K:=uZ h2 (q3 _0 F I)
         by_cases M:2≤c.Q
         · have N:=jk h3 (q4 _0 I K M);have O:=jm h4 (q4 N _0 I K);have ⟨S,_,_⟩:=_ivk.lin;exact q3 N O S
         · have N:=oG h3 (q4 _0 I K M);have O:=oI h4 (q5 N _0 I K M);have ⟨S,_,_⟩:=_ivk.lin;exact q3 N O S
   · by_cases H:5≤b.R+b.Q
     · by_cases I:4≤b.U
       · have _1:=v0 h2 (q4 _0 F H I);exact x111 _c _s hne _0 _1
       · by_cases K:4≤2*b.U
         · by_cases M:b.U+b.V≤2
           · have N:=v1 h2 (q5 _0 F H K M);have O:=bN h3 (q3 N _0 K);have S:=bN h4 (q3 O F N);have T:=bN h5 (q2 S O);exact q2 _s T
           · have N:=v2 h2 (q5 _0 F H I M)
             by_cases O:2≤c.Q
             · have S:=vL h3 (q5 _0 N O I M);have T:=vN h4 (q5 _0 M N O S);have ⟨W,_,_⟩:=_ivk.lin;exact q2 T W
             · have S:=vM h3 (q5 _0 I M N O);have T:=jQ h4 (q7 _0 N S M F I O);have W:=bN h5 (q6 T F N S _0 O);exact q2 _s W
         · have M:=v3 h2 (q4 _0 F H K)
           by_cases N:2≤c.Q
           · have O:=jT h3 (q4 _0 M N K);have S:=l3 h4 (q6 O _0 K M N F);have ⟨T,_,_⟩:=_ivk.lin;exact q3 O S T
           · have O:=vO h3 (q4 _0 K M N);have S:=vP h4 (q6 O _0 K M N F);have T:=bI h5 (q5 S F M O N);exact q2 _s T
     · by_cases I:4≤b.U
       · have _1:=v4 h2 (q4 _0 E H I);exact x112 _c _s hne _0 _1
       · by_cases K:4≤2*b.U
         · by_cases M:b.U+b.V≤2
           · have N:=v5 h2 (q5 _0 E H K M);have O:=bN h3 (q3 N _0 K);have S:=bN h4 (q3 O _0 N);have T:=bN h5 (q2 S O);exact q2 _s T
           · have N:=v6 h2 (q5 _0 E H I M);have O:=vZ h3 (q5 _0 I M N H);have S:=xa h4 (q6 _0 N O M H I);have T:=bN h5 (q6 S _0 I N O H);exact q2 _s T
         · have M:=v7 h2 (q4 _0 E H K);have N:=qQ h3 (q4 _0 K M H);have O:=bN h4 (q4 N _0 M H);have S:=bN h5 (q4 O K M N);exact q2 _s S
 · by_cases F:4≤b.R+b.U
   · have H:=v8 h2 (q3 _0 E F)
     by_cases I:1≤c.D
     · by_cases K:c.R+3≤c.U
       · have M:=xb h3 (q5 H _0 I E K)
         by_cases N:g.R+1≤g.U
         · have O:=xe h4 (q5 M _0 H E N);have ⟨S,_,_⟩:=_ivk.lin;exact q5 _0 H M O S
         · have O:=xf h4 (q5 M _0 H E N);have ⟨S,_,_⟩:=_ivk.lin;exact q5 _0 H M O S
       · have M:=xc h3 (q5 H _0 I E K);have N:=xg h4 (q5 M _0 H E K);have O:=bN h5 (q5 N _0 H K M);exact q2 _s O
     · have K:=xd h3 (q4 H I _0 E);have M:=xh h4 (q5 K _0 H I E);have N:=bN h5 (q4 M _0 H K);exact q2 _s N
   · by_cases H:4≤b.R+2*b.U
     · by_cases I:b.R+b.U+b.V≤2
       · have K:=v9 h2 (q4 _0 E H I);have M:=bI h3 (q3 K _0 H);have N:=bE h4 (q4 M _0 I K);have O:=de h5 (q4 N _0 K M);exact q2 _s O
       · have K:=va h2 (q4 _0 E F I);have M:=xi h3 (q5 K _0 F I E);have N:=jB h4 (q6 M _0 F I K E);have ⟨O,_,_⟩:=_ivk.lin;exact q5 F K M N O
     · have I:=vb h2 (q3 _0 E H);have K:=q0 h3 (q4 _0 E H I);have M:=jL h4 (q5 K _0 H I E);have ⟨N,_,_⟩:=_ivk.lin;exact q4 I K M N
set_option maxHeartbeats 0 in
lemma x114{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_10 a) (hne:b≠a) (_0:R705 a b) (_1:R890 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤c.D
 · by_cases F:c.Q+1≤c.U
   · have H:=j0 h3 (q4 _1 _0 E F)
     by_cases I:g.R≤g.U
     · have K:=oW h4 (q4 H _1 _0 I);have M:=bN h5 (q4 K _0 _1 H);exact q2 _s M
     · by_cases K:g.R≤g.U+g.V
       · have M:=oX h4 (q5 H _1 _0 I K);have N:=bN h5 (q5 M _0 _1 H K);exact q2 _s N
       · have M:=oY h4 (q4 H _1 _0 K);have N:=ju h5 (q4 M _0 _1 H);exact q2 _s N
   · have H:=oU h3 (q4 _1 _0 E F);have I:=oZ h4 (q4 _1 F H _0);have K:=bN h5 (q5 I _0 _1 H F);exact q2 _s K
 · have F:=oV h3 (q3 _1 E _0);have H:=q0 h4 (q4 F _1 E _0);have ⟨I,_,_⟩:=_ivk.lin;exact q4 _1 F H I
set_option maxHeartbeats 0 in
lemma x113{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_10 a) (hne:b≠a) (_0:R705 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:b.R+b.Q≤b.U+1
 · have _1:=xj h2 (q3 _0 _s E);exact x114 _c _s hne _0 _1
 · have F:=xk h2 (q3 _0 _s E);have H:=l9 h3 (q3 F _0 _s);have I:=l9 h4 (q4 H _s _0 F);have K:=l9 h5 (q4 I F H _0);exact q2 _s K
set_option maxHeartbeats 0 in
lemma x115{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_10 a) (hne:b≠a) (_0:R706 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:4≤b.R
   · have H:=xl h2 (q2 _0 F)
     by_cases I:1≤c.Q
     · have K:=xq h3 (q3 H _0 I)
       by_cases M:g.U≤g.V
       · have N:=fT h4 (q4 K _0 H M);have ⟨O,_,_⟩:=_ivk.lin;exact q3 K N O
       · have N:=xt h4 (q4 K _0 H M);have O:=bI h5 (q2 N K);exact q2 _s O
     · have K:=xr h3 (q3 H I _0);have M:=xu h4 (q4 K _0 H I);have N:=bI h5 (q2 M K);exact q2 _s N
   · by_cases H:5≤b.R+b.Q
     · have I:=xm h2 (q3 _0 F H);have K:=xv h3 (q4 I _0 H F);have M:=xw h4 (q5 K _0 I H F);have ⟨N,_,_⟩:=_ivk.lin;exact q2 M N
     · by_cases I:4≤b.R+b.Q+b.U
       · have K:=xn h2 (q4 _0 E H I);have M:=xx h3 (q4 K _0 I H);have N:=bI h4 (q3 M _0 K);have O:=bE h5 (q4 N _0 K M);exact q2 _s O
       · have K:=xo h2 (q3 _0 E I);have M:=l0 h3 (q3 _0 I K);have N:=ld h4 (q4 M K _0 I);have O:=de h5 (q5 N _0 K M I);exact q2 _s O
 · have F:=xp h2 (q2 _0 E);have H:=rt h3 (q3 F _0 E);have I:=ru h4 (q4 H _0 E F);have K:=de h5 (q5 I F H _0 E);exact q2 _s K
set_option maxHeartbeats 0 in
lemma x116{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_10 a) (hne:b≠a) (_0:R708 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:b.Q≤b.R+b.U
 · have F:=rq h2 (q3 _0 _s E)
   by_cases H:1≤c.D
   · have I:=rs h3 (q4 F _s _0 H)
     by_cases K:2≤g.R+g.U
     · have M:=lt h4 (q5 I _s _0 F K);have N:=bE h5 (q2 M I);exact q2 _s N
     · by_cases M:2≤g.R+g.U+g.V
       · have N:=mK h4 (q6 I _s _0 F K M);have O:=bE h5 (q6 N M _0 F I K);exact q2 _s O
       · have N:=mL h4 (q5 I _s _0 F M);have O:=dc h5 (q1 N);exact q2 _s O
   · have I:=rt h3 (q4 F H _s _0);have K:=ru h4 (q5 I _s _0 F H);have M:=de h5 (q4 K F I _0);exact q2 _s M
 · have F:=rr h2 (q3 _0 _s E);have H:=de h3 (q3 F _s _0);have I:=df h4 (q5 H _0 F _s E);have K:=dr h5 (q4 I F H _0);exact q2 _s K
set_option maxHeartbeats 0 in
lemma x117{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_10 a) (hne:b≠a) (_0:R710 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:1≤b.B
 · by_cases F:4≤b.R
   · have H:=xA h2 (q2 _0 F)
     by_cases I:c.Q≤1
     · have K:=fA h3 (q3 H _0 I);have M:=bx h4 (q2 K H);have N:=bA h5 (q3 M H K);exact q2 _s N
     · have K:=fC h3 (q3 H _0 I);have M:=bI h4 (q3 K H I);have N:=bI h5 (q3 M H K);exact q2 _s N
   · by_cases H:3≤b.R+b.V
     · have I:=xB h2 (q3 _0 F H);have K:=fA h3 (q3 I _0 F);have M:=bx h4 (q3 K F I);have N:=bA h5 (q5 M _0 H I K);exact q2 _s N
     · have I:=xC h2 (q3 _0 E H);have K:=qY h3 (q3 _0 H I);have M:=ds h4 (q3 K _0 I);have N:=bz h5 (q4 M _0 I K);exact q2 _s N
 · have F:=xD h2 (q2 _0 E);have H:=bd h3 (q3 F _0 E);have I:=xE h4 (q4 H F _0 E);have K:=qG h5 (q4 I _0 F H);exact q2 _s K
set_option maxHeartbeats 0 in
lemma x119{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_11 a) (hne:b≠a) (_0:R914 a b) (_1:R180 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:c.R≤c.U+1
 · by_cases F:c.R≤c.V+1
   · have H:=lK h3 (q4 _1 _0 E F)
     by_cases I:1≤g.B
     · have K:=j8 h4 (q4 _0 _1 H I);have ⟨M,_,_⟩:=_ivk.lin;exact q5 _0 _1 H K M
     · have K:=om h4 (q4 I _0 _1 H);have ⟨M,_,_⟩:=_ivk.lin;exact q5 _0 _1 H K M
   · have H:=ok h3 (q4 _1 _0 E F);have I:=bN h4 (q3 H _0 _1);have K:=bN h5 (q3 I _1 H);exact q2 _s K
 · by_cases F:c.R≤c.V+1
   · have H:=lL h3 (q4 _1 _0 E F)
     by_cases I:1≤g.B
     · have K:=iP h4 (q5 _0 _1 H I E);have ⟨M,_,_⟩:=_ivk.lin;exact q5 _0 _1 H K M
     · have K:=on h4 (q5 I _0 _1 H E);have ⟨M,_,_⟩:=_ivk.lin;exact q5 _0 _1 H K M
   · have H:=ol h3 (q4 _1 _0 E F);have I:=oo h4 (q5 _0 _1 E F H);have K:=bM h5 (q4 I _0 _1 H);exact q2 _s K
set_option maxHeartbeats 0 in
lemma x118{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_11 a) (hne:b≠a) (_0:R914 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤b.D
 · by_cases F:1≤b.Q
   · have _1:=eY h2 (q4 _0 _s E F);exact x119 _c _s hne _0 _1
   · have H:=eZ h2 (q4 _0 F _s E)
     by_cases I:c.R≤c.U+1
     · have K:=ok h3 (q4 H _0 F I);have M:=bN h4 (q3 K _0 H);have N:=bN h5 (q4 M F H K);exact q2 _s N
     · by_cases K:c.R≤c.U+c.V+1
       · have M:=ow h3 (q5 H _0 F I K);have N:=oo h4 (q4 M _0 H K);have O:=bM h5 (q5 N _0 H K M);exact q2 _s O
       · have M:=ox h3 (q4 H _0 F K);have N:=fA h4 (q6 M _0 H F _s E);have O:=bv h5 (q7 N _s _0 E H M K);exact q2 _s O
 · by_cases F:2≤b.R+b.Q
   · by_cases H:2≤b.Q
     · have I:=od h2 (q4 _0 E _s H)
       have K:=oz h3 (q4 I _s _0 E)
       by_cases M:1≤g.B
       · have N:=fe h4 (q6 _s _0 E I K M);have O:=bN h5 (q1 N);exact q2 _s O
       · have N:=oA h4 (q6 M _s _0 E I K);have O:=bI h5 (q4 N _0 I K);exact q2 _s O
     · have I:=og h2 (q5 _0 E _s F H);have K:=oC h3 (q5 _0 H I _s E);have M:=oD h4 (q4 K _0 H I);have ⟨N,_,_⟩:=_ivk.lin;exact q3 K M N
   · have H:=oi h2 (q4 _0 E F _s);have I:=oE h3 (q5 H _s _0 E F);have K:=oo h4 (q6 I _0 F H _s E);have M:=bM h5 (q7 K _s _0 E F H I);exact q2 _s M
set_option maxHeartbeats 0 in
lemma x120{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_11 a) (hne:b≠a) (_0:R916 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:2≤b.R+b.Q
 · by_cases F:2≤b.Q
   · have H:=xT h2 (q3 _s _0 F)
     have I:=dc h3 (q3 H _0 _s)
     by_cases K:g.R≤1
     · have M:=b2 h4 (q5 I _s _0 H K);have N:=bw h5 (q5 M _0 H I _s);exact q2 _s N
     · have M:=b5 h4 (q4 I H K _0);have N:=bI h5 (q4 M _0 H I);exact q2 _s N
   · have H:=xU h2 (q4 _s _0 E F);have I:=dc h3 (q3 H _0 F);have K:=b2 h4 (q4 I F H _0);have M:=bw h5 (q5 K _0 H I F);exact q2 _s M
 · have F:=xV h2 (q3 _s _0 E);have H:=dc h3 (q2 F _0);have I:=b2 h4 (q4 H _0 F E);have K:=de h5 (q6 I _0 F H _s E);exact q2 _s K
set_option maxHeartbeats 0 in
lemma x121{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_11 a) (hne:b≠a) (_0:R917 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤b.D
 · by_cases F:b.Q+1≤b.U
   · have H:=j0 h2 (q4 _0 _s E F)
     by_cases I:c.R≤c.U
     · have K:=oW h3 (q4 H _0 _s I);have M:=bN h4 (q4 K _s _0 H);have N:=bN h5 (q2 M K);exact q2 _s N
     · by_cases K:c.R≤c.U+c.V
       · have M:=oX h3 (q5 H _0 _s I K);have N:=bN h4 (q5 M _s _0 H K);have O:=bN h5 (q2 N M);exact q2 _s O
       · have M:=oY h3 (q4 H _0 _s K);have N:=ju h4 (q4 M _s _0 H);have O:=bw h5 (q5 N _s _0 H M);exact q2 _s O
   · have H:=oU h2 (q4 _0 _s E F);have I:=oZ h3 (q4 _0 F H _s);have K:=bN h4 (q5 I _s _0 H F);have M:=bN h5 (q2 K I);exact q2 _s M
 · have F:=oV h2 (q3 _0 E _s);have H:=q0 h3 (q4 F _0 E _s);have I:=jL h4 (q4 H _0 F _s);have ⟨K,_,_⟩:=_ivk.lin;exact q6 _s _0 F H I K
set_option maxHeartbeats 0 in
lemma x122{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_11 a) (hne:b≠a) (_0:R920 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:2≤b.R+b.Q
 · by_cases F:2≤b.Q
   · have H:=iG h2 (q3 _0 _s F)
     have I:=dc h3 (q3 H _s _0)
     by_cases K:g.R≤1
     · have M:=b2 h4 (q5 I _s _0 H K);have N:=bw h5 (q5 M H I _s _0);exact q2 _s N
     · have M:=b5 h4 (q3 I H K);have N:=bI h5 (q3 M H I);exact q2 _s N
   · have H:=iH h2 (q4 _0 _s E F);have I:=bl h3 (q4 _0 F H _s);have K:=iJ h4 (q4 I _0 H _s);have M:=bT h5 (q5 K _s _0 H I);exact q2 _s M
 · have F:=iI h2 (q3 _0 _s E);have H:=iK h3 (q4 _0 E F _s);have I:=bc h4 (q4 H _s _0 F);have K:=dv h5 (q5 I H _0 F E);exact q6 _s _0 F H I K
set_option maxHeartbeats 0 in
lemma x123{a b c g k:CV} (_c:CycA2B a b c g k) (_s:BS12_11 a) (hne:b≠a) (_0:R922 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:1≤b.D
 · have F:=rs h2 (q3 _0 _s E)
   by_cases H:2≤c.R+c.U
   · have I:=lt h3 (q4 F _s _0 H);have K:=bE h4 (q2 I F);have M:=bw h5 (q4 K F I _0);exact q2 _s M
   · by_cases I:2≤c.R+c.U+c.V
     · have K:=mK h3 (q5 F _s _0 H I);have M:=bE h4 (q5 K I _0 F H);have N:=bw h5 (q3 M K F);exact q2 _s N
     · have K:=mL h3 (q4 F _s _0 I);have M:=dc h4 (q1 K);have N:=dw h5 (q4 M K _0 F);exact q2 _s N
 · have F:=rt h2 (q3 _0 E _s);have H:=ru h3 (q4 F _s _0 E);have I:=de h4 (q3 H _0 F);have K:=df h5 (q4 I _0 F H);exact q2 _s K
lemma s0_0_1_1{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 1 a∧Px 1 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 have:=ba h1;unfold BAny12;right;left;omega
lemma s0_0_1_2{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 1 a∧Px 2 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.Q+a.U+a.V≤1
 · have:=xY h1;unfold BAny12;right;right;right;right;right;right;right;left;omega
 · have:=xZ h1;unfold BAny12;right;right;right;right;right;right;right;left;omega
lemma s0_0_1_3{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 1 a∧Px 3 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.R≤1
 · by_cases _h:a.U+a.V≤1
   · have:=y0 h1;unfold BAny12;right;right;right;right;right;right;left;omega
   · have:=y1 h1;unfold BAny12;right;right;right;right;right;right;left;omega
 · by_cases _h:a.U+a.V≤1
   · have:=y2 h1;unfold BAny12;right;right;right;right;right;right;left;omega
   · have:=y3 h1;unfold BAny12;right;right;right;right;right;right;left;omega
lemma s0_0_1_4{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 1 a∧Px 4 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.R≤1
 · by_cases _h:a.V≤1
   · have:=bX h1;unfold BAny12;right;right;right;right;left;omega
   · have:=y4 h1;unfold BAny12;right;right;right;right;left;omega
 · by_cases _h:a.V≤1
   · have:=bY h1;unfold BAny12;right;right;right;right;left;omega
   · have:=y5 h1;unfold BAny12;right;right;right;right;left;omega
lemma s0_0_1_5{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 1 a∧Px 5 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.R≤1
 · have:=bV h1;unfold BAny12;right;right;right;right;right;right;right;right;left;omega
 · have:=bW h1;unfold BAny12;right;right;right;right;right;right;right;right;left;omega
lemma s0_0_1_6{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 1 a∧Px 6 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.R≤1
 · by_cases _h:a.V≤0
   · have:=di h1;unfold BAny12;right;right;right;right;left;omega
   · have:=dj h1;unfold BAny12;right;right;right;right;left;omega
 · by_cases _h:a.V≤0
   · have:=dk h1;unfold BAny12;right;right;right;right;left;omega
   · have:=dn h1;unfold BAny12;right;right;right;right;left;omega
lemma s0_0_1_7{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 1 a∧Px 7 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.R≤1
 · by_cases _h:a.U+a.V≤0
   · have:=b0 h1;unfold BAny12;right;right;right;right;right;right;left;omega
   · by_cases _h:a.V≤0
     · have:=b1 h1;unfold BAny12;right;right;right;right;right;right;left;omega
     · have:=b2 h1;unfold BAny12;right;right;right;right;right;right;left;omega
 · by_cases _h:a.U+a.V≤0
   · have:=b3 h1;unfold BAny12;right;right;right;right;right;right;left;omega
   · by_cases _h:a.V≤0
     · have:=b4 h1;unfold BAny12;right;right;right;right;right;right;left;omega
     · have:=b5 h1;unfold BAny12;right;right;right;right;right;right;left;omega
lemma s0_0_1_8{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 1 a∧Px 8 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.Q+a.U+a.V≤0
 · have:=y6 h1;unfold BAny12;right;right;right;right;right;right;right;left;omega
 · by_cases _h:a.U+a.V≤0
   · have:=bG h1;unfold BAny12;right;right;right;right;right;right;right;left;omega
   · by_cases _h:a.V≤0
     · have:=bx h1;unfold BAny12;right;right;right;right;right;right;right;left;omega
     · have:=bI h1;unfold BAny12;right;right;right;right;right;right;right;left;omega
lemma s0_0_2_2{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 2 a∧Px 2 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.Q+a.U+a.V≤1
 · have:=y7 h1;unfold BAny12;left;omega
 · have:=y8 h1;unfold BAny12;left;omega
lemma s0_0_2_3{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 2 a∧Px 3 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.R+a.U+a.V≤1
 · have:=y9 h1;unfold BAny12;right;right;right;right;right;left;omega
 · have:=ya h1;unfold BAny12;right;right;right;right;right;left;omega
lemma s0_0_2_4{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 2 a∧Px 4 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.Q≤a.R+1
 · by_cases _h:a.R+a.V≤1
   · have:=db h1;unfold BAny12;right;right;right;left;omega
   · have:=yb h1;unfold BAny12;right;right;right;left;omega
 · by_cases _h:a.R+a.V≤1
   · have:=yc h1;unfold BAny12;right;right;right;left;omega
   · have:=yd h1;unfold BAny12;right;right;right;left;omega
lemma s0_0_2_5{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 2 a∧Px 5 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.Q≤a.R+1
 · have:=da h1;unfold BAny12;right;right;right;right;right;right;right;right;right;left;omega
 · have:=ye h1;unfold BAny12;right;right;right;right;right;right;right;right;right;left;omega
lemma s0_0_2_6{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 2 a∧Px 6 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.Q≤a.R+1
 · by_cases _h:a.R+a.V≤0
   · have:=dg h1;unfold BAny12;right;right;right;left;omega
   · have:=dq h1;unfold BAny12;right;right;right;left;omega
 · by_cases _h:a.R+a.V≤0
   · have:=yf h1;unfold BAny12;right;right;right;left;omega
   · have:=yg h1;unfold BAny12;right;right;right;left;omega
lemma s0_0_2_7{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 2 a∧Px 7 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.R+a.U+a.V≤0
 · have:=mR h1;unfold BAny12;right;right;right;right;right;left;omega
 · by_cases _h:a.R+a.V≤0
   · have:=dp h1;unfold BAny12;right;right;right;right;right;left;omega
   · have:=bZ h1;unfold BAny12;right;right;right;right;right;left;omega
lemma s0_0_2_8{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 2 a∧Px 8 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.U+a.V≤0
 · have:=dt h1;unfold BAny12;left;omega
 · by_cases _h:a.V≤0
   · have:=du h1;unfold BAny12;left;omega
   · have:=dc h1;unfold BAny12;left;omega
lemma s0_0_3_3{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 3 a∧Px 3 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.R+a.U+a.V≤1
 · have:=bf h1;unfold BAny12;left;omega
 · have:=bg h1;unfold BAny12;left;omega
lemma s0_0_3_4{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 3 a∧Px 4 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.R+a.Q+a.V≤1
 · have:=yh h1;unfold BAny12;right;right;left;omega
 · have:=yi h1;unfold BAny12;right;right;left;omega
lemma s0_0_3_5{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 3 a∧Px 5 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.U≤a.Q+1
 · have:=bd h1;unfold BAny12;right;right;right;right;right;right;right;right;right;right;left;omega
 · have:=be h1;unfold BAny12;right;right;right;right;right;right;right;right;right;right;left;omega
lemma s0_0_3_6{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 3 a∧Px 6 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.R+a.Q+a.V≤0
 · have:=yj h1;unfold BAny12;right;right;left;omega
 · have:=bB h1;unfold BAny12;right;right;left;omega
lemma s0_0_3_7{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 3 a∧Px 7 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.R+a.V≤0
 · have:=bb h1;unfold BAny12;left;omega
 · have:=bc h1;unfold BAny12;left;omega
lemma s0_0_3_8{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 3 a∧Px 8 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.U≤1
 · by_cases _h:a.V≤0
   · have:=yk h1;unfold BAny12;right;right;right;right;right;left;omega
   · have:=yl h1;unfold BAny12;right;right;right;right;right;left;omega
 · by_cases _h:a.V≤0
   · have:=ym h1;unfold BAny12;right;right;right;right;right;left;omega
   · have:=yn h1;unfold BAny12;right;right;right;right;right;left;omega
lemma s0_0_4_4{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 4 a∧Px 4 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.R+a.Q+a.V≤1
 · have:=yo h1;unfold BAny12;left;omega
 · have:=yp h1;unfold BAny12;left;omega
lemma s0_0_4_5{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 4 a∧Px 5 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 have:=yq h1;unfold BAny12;right;right;right;right;right;right;right;right;right;right;right;omega
lemma s0_0_4_6{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 4 a∧Px 6 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 have:=dA h1;unfold BAny12;left;omega
lemma s0_0_4_7{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 4 a∧Px 7 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.V≤1
 · have:=dy h1;unfold BAny12;right;right;left;omega
 · have:=dz h1;unfold BAny12;right;right;left;omega
lemma s0_0_4_8{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 4 a∧Px 8 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.V≤1
 · have:=yr h1;unfold BAny12;right;right;right;left;omega
 · have:=yt h1;unfold BAny12;right;right;right;left;omega
lemma s0_0_5_5{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 5 a∧Px 5 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 have:=bh h1;unfold BAny12;left;omega
lemma s0_0_5_6{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 5 a∧Px 6 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 have:=yu h1;unfold BAny12;right;right;right;right;right;right;right;right;right;right;right;omega
lemma s0_0_5_7{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 5 a∧Px 7 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.V≤1
 · have:=yv h1;unfold BAny12;right;right;right;right;right;right;right;right;right;right;left;omega
 · have:=yw h1;unfold BAny12;right;right;right;right;right;right;right;right;right;right;left;omega
lemma s0_0_5_8{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 5 a∧Px 8 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.V≤1
 · have:=yx h1;unfold BAny12;right;right;right;right;right;right;right;right;right;left;omega
 · have:=yy h1;unfold BAny12;right;right;right;right;right;right;right;right;right;left;omega
lemma s0_0_6_6{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 6 a∧Px 6 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 have:=yz h1;unfold BAny12;left;omega
lemma s0_0_6_7{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 6 a∧Px 7 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 have:=yA h1;unfold BAny12;right;right;left;omega
lemma s0_0_6_8{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 6 a∧Px 8 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 have:=yB h1;unfold BAny12;right;right;right;left;omega
lemma s0_0_7_7{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 7 a∧Px 7 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 have:=bi h1;unfold BAny12;left;omega
lemma s0_0_7_8{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 7 a∧Px 8 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 have:=yC h1;unfold BAny12;right;right;right;right;right;left;omega
lemma s0_0_8_8{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=0∧Pm 8 a∧Px 8 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 have:=yD h1;unfold BAny12;left;omega
lemma s0_1_1_9{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=1∧Pm 1 a∧Px 9 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.Q+a.U+a.V≤0
 · have:=bK h1;unfold BAny12;right;left;omega
 · by_cases _h:a.U+a.V≤0
   · have:=bL h1;unfold BAny12;right;left;omega
   · by_cases _h:a.V≤0
     · have:=bM h1;unfold BAny12;right;left;omega
     · have:=bN h1;unfold BAny12;right;left;omega
lemma s0_1_2_9{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=1∧Pm 2 a∧Px 9 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.Q≤1
 · by_cases _h:a.U+a.V≤0
   · have:=yE h1;unfold BAny12;right;right;right;right;right;right;right;left;omega
   · by_cases _h:a.V≤0
     · have:=fz h1;unfold BAny12;right;right;right;right;right;right;right;left;omega
     · have:=fA h1;unfold BAny12;right;right;right;right;right;right;right;left;omega
 · by_cases _h:a.U+a.V≤0
   · have:=yF h1;unfold BAny12;right;right;right;right;right;right;right;left;omega
   · by_cases _h:a.V≤0
     · have:=fB h1;unfold BAny12;right;right;right;right;right;right;right;left;omega
     · have:=fC h1;unfold BAny12;right;right;right;right;right;right;right;left;omega
lemma s0_1_3_9{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=1∧Pm 3 a∧Px 9 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.U≤1
 · by_cases _h:a.V≤0
   · have:=yG h1;unfold BAny12;right;right;right;right;right;right;left;omega
   · have:=yH h1;unfold BAny12;right;right;right;right;right;right;left;omega
 · by_cases _h:a.V≤0
   · have:=yI h1;unfold BAny12;right;right;right;right;right;right;left;omega
   · have:=iF h1;unfold BAny12;right;right;right;right;right;right;left;omega
lemma s0_1_4_9{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=1∧Pm 4 a∧Px 9 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.V≤1
 · have:=yJ h1;unfold BAny12;right;right;right;right;left;omega
 · have:=yK h1;unfold BAny12;right;right;right;right;left;omega
lemma s0_1_5_9{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=1∧Pm 5 a∧Px 9 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 by_cases _h:a.V≤1
 · have:=yL h1;unfold BAny12;right;right;right;right;right;right;right;right;left;omega
 · have:=yM h1;unfold BAny12;right;right;right;right;right;right;right;right;left;omega
lemma s0_1_6_9{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=1∧Pm 6 a∧Px 9 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 have:=yN h1;unfold BAny12;right;right;right;right;left;omega
lemma s0_1_7_9{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=1∧Pm 7 a∧Px 9 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 have:=yO h1;unfold BAny12;right;right;right;right;right;right;left;omega
lemma s0_1_8_9{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=1∧Pm 8 a∧Px 9 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 have:=yP h1;unfold BAny12;right;right;right;right;right;right;right;left;omega
lemma s0_1_9_9{a b}(h1:NStep 0 a b)(_p:a.A=0∧a.M=1∧Pm 9 a∧Px 9 a)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin;have:=sd a;have:=sd b;dsimp only [Pm, Px] at _p
 have:=bS h1;unfold BAny12;left;omega
set_option maxHeartbeats 0 in
lemma no_a2_s0{a b c g k:CV}(_c:CycA2B a b c g k)(_s:BS12_8 a)(hne:b≠a):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤a.B
 · by_cases F:3≤a.R
   · by_cases H:2≤a.Q
     · by_cases I:2≤a.U
       · by_cases K:2≤a.V
         · have _0:=dC h1 (q6 _s E F H I K);exact x15 _c _s hne _0
         · by_cases M:2≤2*a.V
           · have N:=dD h1 (q7 _s E F H I K M);have O:=bN h2 (q1 N);have S:=bN h3 (q3 O M N);have T:=bN h4 (q2 S O);have W:=bN h5 (q2 T S);exact q2 _s W
           · have _0:=dE h1 (q6 _s E F H I M);exact x16 _c _s hne _0
       · by_cases K:2≤a.U+a.V
         · by_cases M:2≤a.V
           · have _0:=dF h1 (q6 _s E F H I M);exact x18 _c _s hne _0
           · have N:=dG h1 (q7 _s E F H I K M)
             have O:=bN h2 (q3 N K M)
             by_cases S:c.V≤0
             · have T:=bM h3 (q3 O S N);have W:=bQ h4 (q3 T N O);have X:=bw h5 (q3 W O T);exact q2 _s X
             · have T:=bN h3 (q2 O S);have W:=bN h4 (q2 T O);have X:=bN h5 (q2 W T);exact q2 _s X
         · by_cases M:2≤a.U+2*a.V
           · have _0:=dH h1 (q6 _s E F H K M);exact x21 _c _s hne _0
           · by_cases N:2≤2*a.U+2*a.V
             · have O:=dI h1 (q6 _s E F H M N)
               have S:=bN h2 (q3 O M N)
               by_cases T:c.V≤0
               · have W:=bM h3 (q3 S T O);have X:=bQ h4 (q3 W O S);have Y:=bw h5 (q3 X S W);exact q2 _s Y
               · have W:=bN h3 (q2 S T);have X:=bN h4 (q2 W S);have Y:=bN h5 (q2 X W);exact q2 _s Y
             · have _0:=dJ h1 (q5 _s E F H N);exact x22 _c _s hne _0
     · by_cases I:2≤a.Q+a.U
       · by_cases K:2≤a.U
         · by_cases M:2≤a.V
           · have _0:=dK h1 (q6 _s E F H K M);exact x23 _c _s hne _0
           · by_cases N:2≤2*a.V
             · have O:=dL h1 (q7 _s E F H K M N);have S:=bN h2 (q1 O);have T:=bN h3 (q3 S N O);have W:=bN h4 (q2 T S);have X:=bN h5 (q2 W T);exact q2 _s X
             · have _0:=dM h1 (q6 _s E F H K N);exact x25 _c _s hne _0
         · by_cases M:2≤a.U+a.V
           · by_cases N:2≤a.V
             · have _0:=dN h1 (q7 _s E F H I K N);exact x27 _c _s hne _0
             · have O:=dO h1 (q8 _s E F H I K M N)
               have S:=bN h2 (q2 O H)
               by_cases T:c.V≤0
               · have W:=bM h3 (q3 S T O);have X:=bQ h4 (q4 W K O S);have Y:=bw h5 (q3 X S W);exact q2 _s Y
               · have W:=bN h3 (q2 S T);have X:=bN h4 (q2 W S);have Y:=bN h5 (q2 X W);exact q2 _s Y
           · have N:=dP h1 (q6 _s E F H I M)
             have O:=bN h2 (q2 N H)
             by_cases S:c.V≤0
             · have T:=bM h3 (q3 O S N);have W:=bQ h4 (q4 T K N O);have X:=bw h5 (q3 W O T);exact q2 _s X
             · have T:=bN h3 (q2 O S);have W:=bN h4 (q2 T O);have X:=bN h5 (q2 W T);exact q2 _s X
       · by_cases K:2≤a.Q+a.U+a.V
         · by_cases M:2≤a.U+a.V
           · by_cases N:2≤a.V
             · have _0:=dQ h1 (q5 _s E F I N);exact x28 _c _s hne _0
             · have O:=dR h1 (q6 _s E F I M N)
               have S:=bN h2 (q2 O H)
               by_cases T:c.V≤0
               · have W:=bM h3 (q3 S T O);have X:=bO h4 (q5 W I N O S);have Y:=bT h5 (q3 X S W);exact q2 _s Y
               · have W:=bN h3 (q2 S T);have X:=bN h4 (q2 W S);have Y:=bN h5 (q2 X W);exact q2 _s Y
           · have N:=dS h1 (q6 _s E F I K M)
             by_cases O:b.Q≤1
             · have S:=fA h2 (q3 N O H);have T:=bv h3 (q5 S H N K M);have W:=bo h4 (q3 T N S);have X:=bt h5 (q4 W N S T);exact q2 _s X
             · have S:=fC h2 (q3 N O H);have T:=bE h3 (q6 S H N K M O);have W:=bw h4 (q4 T O S N);have X:=bv h5 (q4 W N S T);exact q2 _s X
         · by_cases M:2≤a.Q+a.U+2*a.V
           · have N:=dT h1 (q5 _s E F K M);have O:=iF h2 (q3 N K M);have S:=bE h3 (q4 O K M N);have T:=bw h4 (q3 S O N);have W:=bv h5 (q4 T N O S);exact q2 _s W
           · by_cases N:2≤a.Q+2*a.U+2*a.V
             · have O:=dU h1 (q5 _s E F M N)
               by_cases S:b.Q≤1
               · have T:=fA h2 (q5 O M N S K);have W:=bv h3 (q4 T K N O);have X:=bo h4 (q3 W O T);have Y:=bt h5 (q4 X O T W);exact q2 _s Y
               · have T:=fC h2 (q5 O M N S K);have W:=bE h3 (q5 T K N O S);have X:=bw h4 (q4 W S T O);have Y:=bv h5 (q4 X O T W);exact q2 _s Y
             · by_cases O:2≤2*a.Q+2*a.U+2*a.V
               · have S:=dV h1 (q5 _s E F N O)
                 have T:=bM h2 (q3 N O S)
                 by_cases W:c.R+c.V≤0
                 · have X:=bP h3 (q4 T O S W);have Y:=bn h4 (q6 X O S T H W);have Z:=bq h5 (q5 Y X T O S);exact q2 _s Z
                 · have X:=bQ h3 (q4 T O S W);have Y:=bw h4 (q2 X W);have Z:=bx h5 (q2 Y X);exact q2 _s Z
               · have _0:=dW h1 (q4 _s E F O);exact x30 _c _s hne _0
   · by_cases H:2≤a.Q
     · by_cases I:2≤a.U
       · by_cases K:2≤a.V
         · have _0:=dX h1 (q6 _s E F H I K);exact x31 _c _s hne _0
         · by_cases M:2≤2*a.V
           · have N:=dY h1 (q7 _s E F H I K M);have O:=bN h2 (q1 N);have S:=bN h3 (q3 O F N);have T:=bN h4 (q2 S O);have W:=bN h5 (q2 T S);exact q2 _s W
           · have _0:=dZ h1 (q6 _s E F H I M);exact x34 _c _s hne _0
       · by_cases K:2≤a.U+a.V
         · by_cases M:2≤a.V
           · have _0:=ea h1 (q6 _s E F H I M);exact x36 _c _s hne _0
           · have N:=eb h1 (q7 _s E F H I K M);have O:=bN h2 (q3 N K M);have S:=bN h3 (q3 O F N);have T:=bN h4 (q2 S O);have W:=bN h5 (q2 T S);exact q2 _s W
         · by_cases M:2≤a.U+2*a.V
           · have N:=ec h1 (q6 _s E F H K M)
             by_cases O:b.R+b.V≤0
             · have S:=jt h2 (q3 F N O);have T:=bo h3 (q3 S N F);have W:=bt h4 (q4 T F N S);have X:=bv h5 (q5 W S T F N);exact q2 _s X
             · have S:=ju h2 (q3 F N O)
               have T:=bw h3 (q4 S O F N)
               have W:=bv h4 (q4 T F N S)
               by_cases X:k.Q+k.V≤0
               · have Y:=dr h5 (q4 W T S X);exact q2 _s Y
               · have Y:=bo h5 (q4 W T S X);exact q2 _s Y
           · by_cases N:2≤2*a.U+2*a.V
             · have O:=ed h1 (q6 _s E F H M N);have S:=bN h2 (q3 O M N);have T:=bN h3 (q3 S F O);have W:=bN h4 (q2 T S);have X:=bN h5 (q2 W T);exact q2 _s X
             · have _0:=ee h1 (q5 _s E F H N);exact x37 _c _s hne _0
     · by_cases I:2≤a.Q+a.U
       · by_cases K:2≤a.U
         · by_cases M:2≤a.V
           · have _0:=ef h1 (q6 _s E F H K M);exact x38 _c _s hne _0
           · by_cases N:2≤2*a.V
             · have O:=eg h1 (q7 _s E F H K M N);have S:=bN h2 (q1 O);have T:=bN h3 (q3 S N O);have W:=bN h4 (q2 T S);have X:=bN h5 (q2 W T);exact q2 _s X
             · have _0:=eh h1 (q6 _s E F H K N);exact x39 _c _s hne _0
         · by_cases M:2≤a.U+a.V
           · by_cases N:2≤a.V
             · have O:=ei h1 (q7 _s E F H I K N)
               by_cases S:1≤b.B
               · by_cases T:2≤b.R
                 · have W:=jQ h2 (q6 O S T K F H);have X:=bN h3 (q4 W K O F);have Y:=bN h4 (q4 X H O W);have Z:=bN h5 (q2 Y X);exact q2 _s Z
                 · have W:=jR h2 (q6 O S T K F H);have X:=bN h3 (q4 W K O F);have Y:=bN h4 (q4 X H O W);have Z:=bN h5 (q2 Y X);exact q2 _s Z
               · have T:=jS h2 (q5 O H K S F);have W:=bD h3 (q4 T K O F);have X:=bI h4 (q5 W F O T H);have Y:=bI h5 (q5 X K O T W);exact q2 _s Y
             · have O:=ej h1 (q8 _s E F H I K M N);have S:=bN h2 (q2 O H);have T:=bN h3 (q3 S F O);have W:=bN h4 (q2 T S);have X:=bN h5 (q2 W T);exact q2 _s X
           · have N:=ek h1 (q6 _s E F H I M);have O:=bN h2 (q2 N H);have S:=bN h3 (q3 O F N);have T:=bN h4 (q2 S O);have W:=bN h5 (q2 T S);exact q2 _s W
       · by_cases K:2≤a.Q+a.U+a.V
         · by_cases M:2≤a.U+a.V
           · by_cases N:2≤a.V
             · have _0:=el h1 (q5 _s E F I N);exact x40 _c _s hne _0
             · have O:=em h1 (q6 _s E F I M N);have S:=l9 h2 (q5 F I M N O);have T:=l9 h3 (q3 S O F);have W:=l9 h4 (q4 T F O S);have X:=l9 h5 (q4 W O S T);exact q2 _s X
           · have N:=en h1 (q6 _s E F I K M);have O:=ju h2 (q3 F N H);have S:=de h3 (q6 O H N F K M);have T:=df h4 (q4 S F N O);have W:=dr h5 (q4 T O S N);exact q2 _s W
         · by_cases M:2≤a.Q+a.U+2*a.V
           · have N:=eo h1 (q5 _s E F K M);have O:=bO h2 (q4 F N K M);have S:=dB h3 (q5 O K M N F);have T:=ds h4 (q5 S N O K M);have W:=bz h5 (q6 T K M N O S);exact q2 _s W
           · by_cases N:2≤a.Q+2*a.U+2*a.V
             · have O:=ep h1 (q5 _s E F M N);have S:=lg h2 (q4 F M N O);have T:=de h3 (q5 S N O F M);have W:=df h4 (q6 T F M N O S);have X:=dr h5 (q4 W S T O);exact q2 _s X
             · by_cases O:2≤2*a.Q+2*a.U+2*a.V
               · have S:=er h1 (q5 _s E F N O);have T:=bM h2 (q5 N O S _s E);have W:=bO h3 (q4 T F H S);have X:=dB h4 (q6 W F S T _s E);have Y:=ds h5 (q5 X T W F S);exact q2 _s Y
               · have S:=es h1 (q4 _s E F O);have T:=lh h2 (q3 F O S);have W:=li h3 (q4 T F O S);have X:=dA h4 (q2 W T);have Y:=b9 h5 (q6 X T W S F O);exact q2 _s Y
 · by_cases F:1≤a.D
   · by_cases H:a.R≤a.Q
     · by_cases I:a.R+1≤a.U
       · by_cases K:a.R+1≤a.V
         · have _0:=et h1 (q6 _s E F H I K);exact x41 _c _s hne _0
         · by_cases M:a.R+1≤2*a.V
           · have N:=eu h1 (q7 _s E F H I K M)
             have O:=b2 h2 (q3 N _s E)
             have S:=bw h3 (q3 O _s N)
             have T:=bx h4 (q2 S O)
             by_cases W:k.V≤0
             · have X:=bz h5 (q2 T W);exact q2 _s X
             · have X:=bA h5 (q2 T W);exact q2 _s X
           · have _0:=ev h1 (q6 _s E F H I M);exact x45 _c _s hne _0
       · by_cases K:a.R+1≤a.U+a.V
         · by_cases M:a.R+1≤a.V
           · have _0:=ew h1 (q6 _s E F H I M);exact x47 _c _s hne _0
           · have N:=ex h1 (q7 _s E F H I K M)
             by_cases O:b.V≤0
             · have S:=b1 h2 (q4 N O _s E);have T:=bo h3 (q3 S I N);have W:=bu h4 (q3 T S N);have X:=bv h5 (q5 W S T I N);exact q2 _s X
             · have S:=b2 h2 (q4 N _s E O)
               have T:=bw h3 (q4 S O _s N)
               have W:=bx h4 (q2 T S)
               by_cases X:k.V≤0
               · have Y:=bz h5 (q2 W X);exact q2 _s Y
               · have Y:=bA h5 (q2 W X);exact q2 _s Y
         · have M:=ey h1 (q5 _s E F H K)
           by_cases N:b.V≤0
           · have O:=b1 h2 (q4 M N _s E);have S:=bn h3 (q4 O F K M);have T:=bq h4 (q3 S O M);have W:=br h5 (q6 T O S F K M);exact q2 _s W
           · have O:=b2 h2 (q4 M _s E N)
             have S:=bw h3 (q4 O N _s M)
             have T:=bx h4 (q2 S O)
             by_cases W:k.V≤0
             · have X:=bz h5 (q2 T W);exact q2 _s X
             · have X:=bA h5 (q2 T W);exact q2 _s X
     · by_cases I:a.R+1≤a.Q+a.U
       · by_cases K:a.R+1≤a.Q+a.V
         · have _0:=ez h1 (q6 _s E F H I K);exact x49 _c _s hne _0
         · by_cases M:a.R+1≤a.Q+2*a.V
           · have N:=eA h1 (q6 _s E F I K M);have O:=b2 h2 (q4 N _s E H);have S:=de h3 (q5 O H N _s E);have T:=ds h4 (q4 S O _s N);have W:=bz h5 (q5 T _s N O S);exact q2 _s W
           · have N:=eB h1 (q6 _s E F H I M)
             by_cases O:1≤b.D
             · by_cases S:b.Q≤b.U
               · have T:=lR h2 (q7 _s E M N O S H);have W:=b2 h3 (q5 T N _s E M);have X:=bw h4 (q3 W N T);have Y:=bx h5 (q2 X W);exact q2 _s Y
               · have T:=mM h2 (q6 _s E M N O S);have W:=b2 h3 (q7 T _s N O E M S);have X:=de h4 (q8 W O T _s N E M S);have Y:=ds h5 (q4 X W N T);exact q2 _s Y
             · have S:=mN h2 (q6 _s E M N O H);have T:=bb h3 (q2 S N);have W:=bJ h4 (q6 T N S _s E M);have ⟨X,_,_⟩:=_ivk.lin;exact q5 N S T W X
       · by_cases K:a.R+1≤a.Q+a.U+a.V
         · by_cases M:a.R+1≤a.Q+a.V
           · have _0:=eC h1 (q5 _s E F I M);exact x50 _c _s hne _0
           · have N:=eD h1 (q6 _s E F I K M);have O:=iJ h2 (q4 _s E H N);have S:=dB h3 (q4 O _s N E);have T:=ds h4 (q4 S O _s N);have W:=bz h5 (q5 T _s N O S);exact q2 _s W
         · have M:=eE h1 (q4 _s E F K);have N:=mR h2 (q4 M _s E K);have O:=dA h3 (q1 N);have S:=b9 h4 (q4 O N _s M);have T:=bC h5 (q4 S N O M);exact q5 _s N O S T
   · by_cases H:1≤a.F
     · by_cases I:1≤a.Q
       · by_cases K:a.R+1≤a.Q
         · by_cases M:a.U+a.V≤1
           · have N:=eF h1 (q6 _s E F H K M)
             by_cases O:b.R+b.V≤0
             · have S:=bb h2 (q3 N _s O);have T:=be h3 (q3 S N _s);have W:=mS h4 (q8 T S N _s H E M O);have ⟨X,_,_⟩:=_ivk.lin;exact q7 _s H N S T W X
             · have S:=bc h2 (q3 N _s O)
               by_cases T:c.R≤1
               · have W:=b6 h3 (q4 S O N T);have X:=mT h4 (q6 W S N O T _s);have ⟨Y,_,_⟩:=_ivk.lin;exact q6 N O S W X Y
               · have W:=b7 h3 (q3 S N T)
                 by_cases X:g.R≤g.Q
                 · have Y:=mU h4 (q5 W S N X _s);have ⟨Z,_,_⟩:=_ivk.lin;exact q5 N S W Y Z
                 · have Y:=mV h4 (q5 W S N X _s);have ⟨Z,_,_⟩:=_ivk.lin;exact q5 N S W Y Z
           · have _0:=eG h1 (q5 _s E F K M);exact x51 _c _s hne _0
         · by_cases M:a.U+a.V≤1
           · have N:=eH h1 (q7 _s E F H I K M);have O:=bc h2 (q3 N H K);have S:=b6 h3 (q5 O K N _s E);have T:=mW h4 (q8 S O N K _s E M H);have W:=lg h5 (q6 T K N O S H);exact q2 _s W
           · have N:=eI h1 (q6 _s E F I K M)
             by_cases O:b.R≤1
             · have S:=b2 h2 (q4 N M O K);have T:=de h3 (q8 S K N M _s E I O);have W:=ds h4 (q4 T S _s N);have X:=bz h5 (q5 W _s N S T);exact q2 _s X
             · have S:=b5 h2 (q3 N O K);have T:=bE h3 (q6 S K N _s E I);have W:=bw h4 (q3 T S O);have X:=bx h5 (q4 W O S T);exact q2 _s X
       · by_cases K:a.Q+a.U+a.V≤1
         · have M:=eJ h1 (q6 _s E F I H K);have N:=mX h2 (q4 M _s H I);have O:=mY h3 (q7 N _s H M E K I);have S:=bl h4 (q6 O M N _s H I);have T:=bm h5 (q9 S I M N O _s H E K);exact q2 _s T
         · have M:=eK h1 (q5 _s E F I K)
           by_cases N:b.R≤1
           · have O:=bm h2 (q5 M K N I _s);have S:=bT h3 (q4 O _s M K);have T:=bv h4 (q4 S M O I);have W:=bo h5 (q7 T S M O _s I K);exact q2 _s W
           · have O:=mZ h2 (q4 M N I _s);have S:=bD h3 (q3 O _s M);have T:=bE h4 (q5 S M O I N);have W:=bw h5 (q7 T N O S _s I M);exact q2 _s W
     · by_cases I:1≤a.I
       · by_cases K:a.R+1≤a.Q
         · have M:=eL h1 (q5 _s E F H K)
           by_cases N:b.V≤0
           · have O:=b1 h2 (q6 M N _s E F H);have S:=bn h3 (q2 O M);have T:=bq h4 (q3 S O M);have W:=br h5 (q4 T O S M);exact q2 _s W
           · have O:=b2 h2 (q6 M _s E F H N)
             have S:=bw h3 (q4 O N _s M)
             have T:=bx h4 (q2 S O)
             by_cases W:k.V≤0
             · have X:=bz h5 (q2 T W);exact q2 _s X
             · have X:=bA h5 (q2 T W);exact q2 _s X
         · have M:=eM h1 (q6 _s E F H I K);have N:=mR h2 (q4 M _s E K);have O:=dA h3 (q1 N);have S:=b9 h4 (q4 O N _s M);have T:=bC h5 (q4 S N O M);exact q5 _s N O S T
       · have K:=eN h1 (q5 _s E F H I);have M:=n0 h2 (q6 K _s E F H I);have N:=dA h3 (q3 M _s K);have O:=b8 h4 (q8 N _s K M E F H I);have S:=bj h5 (q9 O M N _s K E F H I);exact q5 _s M N O S
set_option maxHeartbeats 0 in
lemma no_a2_s1{a b c g k:CV}(_c:CycA2B a b c g k)(_s:BS12_9 a)(hne:b≠a):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤a.B
 · by_cases F:1≤a.I
   · by_cases H:2≤a.R
     · by_cases I:3≤a.Q
       · by_cases K:2≤a.U
         · by_cases M:2≤a.V
           · have _0:=lj h1 (q6 _s F H I K M);exact x52 _c _s hne _0
           · by_cases N:2≤2*a.V
             · have O:=lk h1 (q7 _s F H I K M N);have S:=bN h2 (q1 O);have T:=bN h3 (q3 S N O);have W:=bN h4 (q2 T S);have X:=bN h5 (q2 W T);exact q2 _s X
             · have _0:=n6 h1 (q6 _s F H I K N);exact x53 _c _s hne _0
         · by_cases M:2≤a.U+a.V
           · by_cases N:2≤a.V
             · have _0:=ll h1 (q6 _s F H I K N);exact x54 _c _s hne _0
             · have O:=lm h1 (q7 _s F H I K M N)
               have S:=bN h2 (q1 O)
               by_cases T:c.V≤0
               · have W:=bM h3 (q3 S T O);have X:=bQ h4 (q3 W O S);have Y:=bw h5 (q3 X S W);exact q2 _s Y
               · have W:=bN h3 (q2 S T);have X:=bN h4 (q2 W S);have Y:=bN h5 (q2 X W);exact q2 _s Y
           · have N:=n7 h1 (q6 _s M F H I K)
             have O:=bN h2 (q1 N)
             by_cases S:c.V≤0
             · have T:=bM h3 (q3 O S N);have W:=bQ h4 (q3 T N O);have X:=bw h5 (q3 W O T);exact q2 _s X
             · have T:=bN h3 (q2 O S);have W:=bN h4 (q2 T O);have X:=bN h5 (q2 W T);exact q2 _s X
       · by_cases K:2≤a.U
         · by_cases M:2≤a.V
           · have _0:=n8 h1 (q6 _s F H I K M);exact x55 _c _s hne _0
           · by_cases N:2≤2*a.V
             · have O:=n9 h1 (q7 _s F H I K M N);have S:=bN h2 (q1 O);have T:=bN h3 (q3 S N O);have W:=bN h4 (q2 T S);have X:=bN h5 (q2 W T);exact q2 _s X
             · have _0:=na h1 (q6 _s F H I K N);exact x57 _c _s hne _0
         · by_cases M:2≤a.U+a.V
           · by_cases N:2≤a.V
             · have _0:=nb h1 (q6 _s F H I K N);exact x59 _c _s hne _0
             · have O:=nc h1 (q7 _s F H I K M N)
               have S:=bN h2 (q1 O)
               by_cases T:c.V≤0
               · have W:=bM h3 (q4 S T K O)
                 by_cases X:g.U≤1
                 · have Y:=bO h4 (q3 W X S);have Z:=bT h5 (q3 Y S W);exact q2 _s Z
                 · have Y:=bQ h4 (q3 W X S);have Z:=bw h5 (q3 Y S W);exact q2 _s Z
               · have W:=bN h3 (q2 S T);have X:=bN h4 (q2 W S);have Y:=bN h5 (q2 X W);exact q2 _s Y
           · have N:=ne h1 (q6 _s M F H I K)
             have O:=bN h2 (q1 N)
             by_cases S:c.U+c.V≤0
             · have T:=bL h3 (q2 O S);have W:=bR h4 (q3 T N O);have ⟨X,_,_⟩:=_ivk.lin;exact q2 W X
             · by_cases T:c.V≤0
               · have W:=bM h3 (q3 O T S);have X:=bO h4 (q6 W _s I M N O);have Y:=bT h5 (q3 X O W);exact q2 _s Y
               · have W:=bN h3 (q2 O T);have X:=bN h4 (q2 W O);have Y:=bN h5 (q2 X W);exact q2 _s Y
     · by_cases I:3≤a.R+a.Q
       · by_cases K:3≤a.Q
         · by_cases M:2≤a.U
           · by_cases N:2≤a.V
             · have _0:=ln h1 (q7 _s E F H K M N);exact x61 _c _s hne _0
             · by_cases O:2≤2*a.V
               · have S:=lo h1 (q8 _s E F H K M N O);have T:=bN h2 (q1 S);have W:=bN h3 (q3 T O S);have X:=bN h4 (q2 W T);have Y:=bN h5 (q2 X W);exact q2 _s Y
               · have _0:=nf h1 (q7 _s E F H K M O);exact x63 _c _s hne _0
           · by_cases N:2≤a.U+a.V
             · by_cases O:2≤a.V
               · have _0:=lp h1 (q7 _s E F H K M O);exact x65 _c _s hne _0
               · have S:=lq h1 (q8 _s E F H K M N O);have T:=bN h2 (q1 S);have W:=bN h3 (q3 T H S);have X:=bN h4 (q2 W T);have Y:=bN h5 (q2 X W);exact q2 _s Y
             · have O:=ng h1 (q7 _s N E F H K M);have S:=bN h2 (q1 O);have T:=bN h3 (q3 S H O);have W:=bN h4 (q2 T S);have X:=bN h5 (q2 W T);exact q2 _s X
         · by_cases M:2≤a.U
           · by_cases N:2≤a.V
             · have _0:=nh h1 (q7 _s F H I K M N);exact x66 _c _s hne _0
             · by_cases O:2≤2*a.V
               · have S:=ni h1 (q8 _s F H I K M N O);have T:=bN h2 (q2 S F);have W:=bN h3 (q3 T O S);have X:=bN h4 (q2 W T);have Y:=bN h5 (q2 X W);exact q2 _s Y
               · have _0:=nj h1 (q7 _s F H I K M O);exact x67 _c _s hne _0
           · by_cases N:2≤a.U+a.V
             · by_cases O:2≤a.V
               · have _0:=nk h1 (q7 _s F H I K M O);exact x68 _c _s hne _0
               · have S:=nl h1 (q8 _s F H I K M N O);have T:=bN h2 (q1 S);have W:=bN h3 (q3 T H S);have X:=bN h4 (q2 W T);have Y:=bN h5 (q2 X W);exact q2 _s Y
             · have O:=nm h1 (q7 _s N F H I K M);have S:=l9 h2 (q5 _s H K N O);have T:=l9 h3 (q3 S O H);have W:=l9 h4 (q4 T H O S);have X:=l9 h5 (q4 W O S T);exact q2 _s X
       · by_cases K:2≤a.U
         · by_cases M:2≤a.V
           · have _0:=nn h1 (q6 _s E F I K M);exact x69 _c _s hne _0
           · by_cases N:2≤2*a.V
             · have O:=no h1 (q7 _s E F I K M N);have S:=bN h2 (q2 O E);have T:=bN h3 (q3 S N O);have W:=bN h4 (q2 T S);have X:=bN h5 (q2 W T);exact q2 _s X
             · have O:=np h1 (q6 _s E F I K N)
               by_cases S:1≤b.D
               · have T:=qg h2 (q4 N O S I)
                 by_cases W:2≤c.U
                 · have X:=qi h3 (q5 T I O H W)
                   by_cases Y:1≤g.D
                   · have Z:=qj h4 (q5 X T Y H O);have ⟨z0,_,_⟩:=_ivk.lin;exact q6 H O T X Z z0
                   · have Z:=qk h4 (q5 X Y T H O);have ⟨z0,_,_⟩:=_ivk.lin;exact q4 T X Z z0
                 · have X:=jO h3 (q6 T I O H W S);have Y:=bE h4 (q6 X T H O I S);have Z:=bw h5 (q7 Y I O S T X H);exact q2 _s Z
               · have T:=qh h2 (q4 I N O S);have W:=ql h3 (q6 T I N O S H);have X:=qm h4 (q7 W H N O T I S);have ⟨Y,_,_⟩:=_ivk.lin;exact q6 I O T W X Y
         · by_cases M:2≤a.U+a.V
           · by_cases N:2≤a.V
             · have O:=nq h1 (q6 _s E F I K N)
               by_cases S:1≤b.B
               · by_cases T:2≤b.R
                 · have W:=jU h2 (q5 O S T I K);have X:=bN h3 (q4 W I K O);have Y:=bN h4 (q3 X O W);have Z:=bN h5 (q2 Y X);exact q2 _s Z
                 · have W:=qn h2 (q5 O S T I K);have X:=l9 h3 (q4 W I K O);have Y:=l9 h4 (q3 X O W);have Z:=l9 h5 (q6 Y O W X I K);exact q2 _s Z
               · have T:=qo h2 (q5 O _s I K S);have W:=bI h3 (q4 T I K O);have X:=bE h4 (q5 W I K O T);have Y:=de h5 (q6 X O T W I K);exact q2 _s Y
             · have O:=nr h1 (q7 _s E F I K M N);have S:=oo h2 (q4 I K N O);have T:=bM h3 (q3 S O I);have W:=bQ h4 (q5 T I K O S);have X:=de h5 (q5 W O S T H);exact q2 _s X
           · have N:=ns h1 (q5 _s E F I M);have O:=oo h2 (q2 I N);have S:=bM h3 (q3 O N I);have T:=bO h4 (q5 S _s M N O);have W:=dB h5 (q5 T N O S H);exact q2 _s W
   · by_cases H:2≤a.R
     · by_cases I:3≤a.U
       · by_cases K:2≤a.V
         · have _0:=nt h1 (q5 _s F H I K);exact x70 _c _s hne _0
         · by_cases M:2≤2*a.V
           · have N:=nu h1 (q6 _s F H I K M);have O:=bN h2 (q1 N);have S:=bN h3 (q2 O N);have T:=bN h4 (q2 S O);have W:=bN h5 (q2 T S);exact q2 _s W
           · have _0:=nv h1 (q5 _s F H I M);exact x73 _c _s hne _0
       · by_cases K:2≤a.U+a.V
         · by_cases M:2≤a.V
           · have _0:=nw h1 (q5 _s F H I M);exact x75 _c _s hne _0
           · by_cases N:2≤2*a.V
             · have O:=nx h1 (q6 _s F H I M N)
               have S:=l9 h2 (q2 O I)
               by_cases T:c.U+c.V≤0
               · have W:=bL h3 (q4 S I O T);have X:=bR h4 (q3 W O S);have ⟨Y,_,_⟩:=_ivk.lin;exact q2 X Y
               · have W:=l9 h3 (q4 S I O T);have X:=l9 h4 (q4 W T O S);have Y:=l9 h5 (q5 X O S W I);exact q2 _s Y
             · have _0:=ny h1 (q6 _s F H I K N);exact x78 _c _s hne _0
         · have M:=nz h1 (q4 _s F H K)
           by_cases N:b.Q≤1
           · have O:=qG h2 (q2 M N);have S:=bv h3 (q3 O M K);have T:=bo h4 (q3 S M O);have W:=bt h5 (q4 T M O S);exact q2 _s W
           · have O:=qH h2 (q2 M N);have S:=bE h3 (q4 O M K N);have T:=bw h4 (q4 S N O M);have W:=bv h5 (q4 T M O S);exact q2 _s W
     · by_cases I:3≤a.R+a.U
       · by_cases K:3≤a.U
         · by_cases M:2≤a.V
           · have _0:=nA h1 (q6 _s F E H K M);exact x79 _c _s hne _0
           · by_cases N:2≤2*a.V
             · have O:=nB h1 (q7 _s F E H K M N);have S:=bN h2 (q2 O E);have T:=bN h3 (q2 S O);have W:=bN h4 (q2 T S);have X:=bN h5 (q2 W T);exact q2 _s X
             · have O:=nC h1 (q6 _s F E H K N)
               by_cases S:b.Q+1≤b.R+b.U
               · have T:=qN h2 (q6 _s F N O S H);have W:=bI h3 (q2 T O);have X:=bE h4 (q4 W N O T);have Y:=de h5 (q5 X O T W H);exact q2 _s Y
               · have T:=qO h2 (q6 H N O _s F S);have W:=ds h3 (q4 T O N S);have X:=bz h4 (q3 W O T);have Y:=bB h5 (q4 X O T W);exact q2 _s Y
         · by_cases M:2≤a.V
           · have _0:=nD h1 (q6 _s F H I K M);exact x80 _c _s hne _0
           · by_cases N:2≤2*a.V
             · have O:=nE h1 (q7 _s F H I K M N);have S:=bN h2 (q2 O K);have T:=bN h3 (q5 S H I N O);have W:=bN h4 (q2 T S);have X:=bN h5 (q2 W T);exact q2 _s X
             · have O:=nF h1 (q6 _s F H I K N);have S:=qS h2 (q6 H K N O _s F);have T:=df h3 (q7 S O H K N _s F);have W:=dr h4 (q6 T _s F H O S);have X:=bB h5 (q3 W S T);exact q2 _s X
       · by_cases K:2≤a.U+a.V
         · by_cases M:2≤a.V
           · have _0:=nG h1 (q5 _s F E I M);exact x81 _c _s hne _0
           · have N:=nH h1 (q6 _s F E I K M);have O:=qW h2 (q3 I M N);have S:=bL h3 (q2 O N);have T:=qX h4 (q6 S N O _s F H);have ⟨W,_,_⟩:=_ivk.lin;exact q5 N O S T W
         · have M:=nI h1 (q5 _s F E H K);have N:=qY h2 (q4 I M _s F);have O:=df h3 (q4 N M H K);have S:=dr h4 (q3 O M N);have T:=bU h5 (q8 S M N O _s F H K);exact q2 _s T
 · by_cases F:1≤a.D
   · by_cases H:1≤a.I
     · by_cases I:2≤a.Q
       · by_cases K:2≤a.V
         · have _0:=nJ h1 (q5 _s E F I K);exact x82 _c _s hne _0
         · by_cases M:2≤2*a.V
           · have N:=nK h1 (q6 _s E F I K M);have O:=b2 h2 (q3 N _s E);have S:=bw h3 (q2 O N);have T:=bx h4 (q2 S O);have W:=bA h5 (q4 T N O S);exact q2 _s W
           · have _0:=nL h1 (q5 _s E F I M);exact x88 _c _s hne _0
       · by_cases K:2≤a.V
         · have _0:=nM h1 (q6 _s E F H I K);exact x90 _c _s hne _0
         · by_cases M:2≤2*a.V
           · have N:=nN h1 (q7 _s E F H I K M);have O:=b2 h2 (q4 N H _s E);have S:=de h3 (q6 O H N _s E I);have T:=ds h4 (q3 S O N);have W:=bz h5 (q4 T N O S);exact q2 _s W
           · have N:=nO h1 (q6 _s E F H I M)
             by_cases O:1≤b.D
             · have S:=nN h2 (q7 M N _s E O H I);have T:=b2 h3 (q4 S H N M);have W:=de h4 (q6 T H N S I M);have X:=ds h5 (q3 W T S);exact q2 _s X
             · have S:=rd h2 (q7 M N O _s E H I);have T:=bt h3 (q5 S N M O H);have W:=bv h4 (q7 T H N S I M O);have X:=bo h5 (q5 W S T H N);exact q2 _s X
     · by_cases I:3≤a.Q+a.U
       · by_cases K:2≤a.Q+a.V
         · have _0:=nP h1 (q6 _s E H F I K);exact x91 _c _s hne _0
         · by_cases M:2≤a.Q+2*a.V
           · have N:=nQ h1 (q7 _s E H F I K M)
             have O:=b1 h2 (q4 N _s E H)
             by_cases S:c.R+c.U≤c.Q+2
             · have T:=bn h3 (q2 O S);have W:=bq h4 (q3 T O N);have X:=br h5 (q4 W O T S);exact q2 _s X
             · have T:=bo h3 (q2 O S);have W:=bu h4 (q3 T O N);have X:=bv h5 (q4 W O T S);exact q2 _s X
           · have _0:=nR h1 (q6 _s E H F I M);exact x93 _c _s hne _0
       · by_cases K:2≤a.Q+a.V
         · have _0:=nS h1 (q6 _s E H F I K);exact x94 _c _s hne _0
         · by_cases M:2≤a.Q+2*a.V
           · have N:=nT h1 (q7 _s E H F I K M);have O:=iJ h2 (q5 I N _s E H);have S:=dB h3 (q5 O _s H N E);have T:=ds h4 (q5 S O _s H N);have W:=bz h5 (q6 T _s H N O S);exact q2 _s W
           · have N:=nU h1 (q6 _s E H F I M);have O:=rv h2 (q5 _s E I M N);have S:=bU h3 (q4 O N I M);have T:=mY h4 (q4 S I N O);have W:=bl h5 (q5 T S I N O);exact q2 _s W
   · by_cases H:1≤a.F
     · by_cases I:1≤a.I
       · by_cases K:3≤a.Q
         · by_cases M:a.R+a.V≤1
           · have N:=nV h1 (q6 _s E F K H M);have O:=bZ h2 (q3 N _s H);have S:=bu h3 (q3 O _s N);have T:=bx h4 (q5 S O _s F N);have W:=bA h5 (q2 T S);exact q2 _s W
           · have N:=nW h1 (q5 _s E F K M)
             by_cases O:b.R≤1
             · have S:=b2 h2 (q3 N M O);have T:=bw h3 (q3 S N M);have W:=bx h4 (q2 T S);have X:=bA h5 (q6 W _s M N S T);exact q2 _s X
             · have S:=b5 h2 (q2 N O);have T:=bI h3 (q2 S N);have W:=bI h4 (q3 T O S);have X:=bI h5 (q5 W _s N S T);exact q2 _s X
         · by_cases M:a.R+a.V≤1
           · have N:=nX h1 (q7 _s E F I K H M)
             by_cases O:1≤b.I
             · have S:=rx h2 (q7 N _s H O F K M);have T:=bt h3 (q7 S _s N O F K H);have W:=bv h4 (q9 T _s H N O S F K M);have X:=bo h5 (q6 W _s F N S T);exact q2 _s X
             · have S:=dg h2 (q7 N O _s H K F M);have T:=dg h3 (q6 S H N _s F O);have W:=dg h4 (q2 T S);have X:=dg h5 (q2 W T);exact q2 _s X
           · have _0:=nY h1 (q6 _s E F K I M);exact x95 _c _s hne _0
       · by_cases K:a.R+a.Q+a.V≤1
         · have M:=nZ h1 (q6 _s E F I H K);have N:=ry h2 (q5 M _s H F K);have O:=rz h3 (q6 N M _s H F K);have S:=qY h4 (q7 O _s H M N F K);have T:=df h5 (q6 S O _s H M N);exact q2 _s T
         · have _0:=o0 h1 (q5 _s E F I K);exact x96 _c _s hne _0
     · by_cases I:1≤a.I
       · by_cases K:3≤a.Q
         · have M:=o1 h1 (q5 _s E F H K);have N:=rF h2 (q1 M);have O:=bq h3 (q3 N _s M);have S:=bG h4 (q3 O M N);have T:=bH h5 (q5 S _s M N O);exact q7 _s E M N O S T
         · have M:=o2 h1 (q6 _s E F H I K)
           by_cases N:1≤b.I
           · have O:=rx h2 (q6 M N _s E H K);have S:=bt h3 (q6 O _s M N F K);have T:=bv h4 (q9 S M N O _s E F H K);have W:=bo h5 (q7 T K M O S _s N);exact q2 _s W
           · have O:=dg h2 (q7 M N K _s E H F);have S:=dg h3 (q5 O M _s F N);have T:=dg h4 (q2 S O);have W:=dg h5 (q2 T S);exact q2 _s W
       · have K:=o3 h1 (q5 _s E F H I);have M:=rG h2 (q6 K _s E F H I);have N:=rH h3 (q7 M _s E F H I K);have O:=rI h4 (q3 N M K);have S:=rJ h5 (q4 O M N K);exact q2 _s S
set_option maxHeartbeats 0 in
lemma no_a2_s2{a b c g k:CV}(_c:CycA2B a b c g k)(_s:BS12_10 a)(hne:b≠a):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c
 by_cases E:1≤a.B
 · by_cases F:1≤a.F
   · by_cases H:2≤a.R
     · by_cases I:2≤a.U
       · by_cases K:3≤a.V
         · have _0:=rK h1 (q5 _s F H I K);exact x97 _c _s hne _0
         · have _0:=rL h1 (q5 _s F H I K);exact x98 _c _s hne _0
       · by_cases K:3≤a.U+a.V
         · by_cases M:3≤a.V
           · have _0:=rM h1 (q5 _s F H I M);exact x100 _c _s hne _0
           · have _0:=rN h1 (q6 _s F H I K M);exact x101 _c _s hne _0
         · have M:=rO h1 (q4 _s F K H)
           by_cases N:1≤b.Q
           · have O:=uk h2 (q5 M _s F K N)
             by_cases S:c.V≤0
             · have T:=bx h3 (q3 O S M);have W:=bA h4 (q3 T M O);have X:=bt h5 (q4 W M O T);exact q2 _s X
             · have T:=bI h3 (q3 O M S);have W:=bI h4 (q3 T M O);have X:=bE h5 (q4 W M O T);exact q2 _s X
           · have O:=ul h2 (q5 M N _s F K);have S:=bD h3 (q3 M N O);have T:=bE h4 (q3 S M O);have W:=de h5 (q4 T M O S);exact q2 _s W
     · by_cases I:2≤a.R+a.U
       · by_cases K:2≤a.U
         · by_cases M:3≤a.V
           · have _0:=rP h1 (q6 _s E F H K M);exact x103 _c _s hne _0
           · have N:=rQ h1 (q6 _s E F H K M)
             by_cases O:b.R+b.Q≤b.U
             · have S:=mC h2 (q6 _s F M N H O);have T:=bN h3 (q4 S N _s F);have W:=bN h4 (q3 T N S);have X:=bN h5 (q2 W T);exact q2 _s X
             · have S:=uI h2 (q6 _s F M N H O);have T:=bN h3 (q3 S N M);have W:=bN h4 (q6 T _s F H N S);have X:=bN h5 (q2 W T);exact q2 _s X
         · by_cases M:3≤a.V
           · have _0:=rR h1 (q6 _s F H I K M);exact x104 _c _s hne _0
           · have N:=rS h1 (q7 _s E F H K I M);have O:=uO h2 (q6 K M N _s F H);have S:=oo h3 (q3 O N M);have T:=bM h4 (q7 S M N O _s F H);have W:=bO h5 (q3 T O S);exact q2 _s W
       · by_cases K:3≤a.U+a.V
         · have _0:=rT h1 (q5 _s E F I K);exact x105 _c _s hne _0
         · have M:=rU h1 (q5 _s F I E K);have N:=uV h2 (q5 _s F K M H);have O:=ld h3 (q3 N M H);have S:=de h4 (q4 O H M N);have T:=df h5 (q4 S N O M);exact q2 _s T
   · by_cases H:2≤a.R
     · by_cases I:2≤a.U
       · have _0:=rV h1 (q4 _s F H I);exact x106 _c _s hne _0
       · by_cases K:2≤a.U+a.V
         · have _0:=rW h1 (q5 _s F H I K);exact x108 _c _s hne _0
         · have M:=rX h1 (q4 _s F H K)
           by_cases N:b.Q≤1
           · have O:=qG h2 (q3 M N _s);have S:=bv h3 (q4 O _s M K);have T:=bo h4 (q4 S M O _s);have W:=bt h5 (q4 T M O S);exact q2 _s W
           · have O:=qH h2 (q3 M N _s);have S:=bE h3 (q5 O _s M K N);have T:=bw h4 (q4 S N O M);have W:=bv h5 (q4 T M O S);exact q2 _s W
     · by_cases I:2≤a.R+a.U
       · by_cases K:2≤a.U
         · have M:=rY h1 (q5 _s F E H K)
           by_cases N:b.Q+1≤b.R+b.U
           · have O:=qN h2 (q5 _s M F N H);have S:=bI h3 (q3 O _s M);have T:=bE h4 (q5 S _s F M O);have W:=de h5 (q5 T M O S H);exact q2 _s W
           · have O:=qO h2 (q5 H M _s F N);have S:=ds h3 (q5 O M _s F N);have T:=bz h4 (q4 S _s M O);have W:=bB h5 (q5 T _s M O S);exact q2 _s W
         · have M:=rZ h1 (q5 _s F H I K);have N:=qS h2 (q5 H M _s F K);have O:=df h3 (q3 N M H);have S:=dr h4 (q3 O M N);have T:=bB h5 (q3 S N O);exact q2 _s T
       · have K:=t0 h1 (q4 _s F E I);have M:=qY h2 (q4 I K _s F);have N:=df h3 (q3 M K _s);have O:=dr h4 (q4 N _s K M);have S:=bU h5 (q7 O _s K M N F I);exact q2 _s S
 · by_cases F:1≤a.D
   · by_cases H:1≤a.F
     · by_cases I:2≤a.Q+a.U
       · by_cases K:3≤a.Q+a.V
         · have _0:=t1 h1 (q5 _s E H I K);exact x109 _c _s hne _0
         · have _0:=t2 h1 (q5 _s E H I K);exact x113 _c _s hne _0
       · by_cases K:3≤a.Q+a.V
         · have _0:=t3 h1 (q6 _s E F H I K);exact x115 _c _s hne _0
         · have M:=t4 h1 (q6 _s E H I F K);have N:=xy h2 (q6 I M _s E H K);have O:=xz h3 (q4 N M I K);have S:=df h4 (q6 O K M N _s H);have T:=dr h5 (q4 S N O M);exact q2 _s T
     · by_cases I:2≤a.Q+a.U
       · have _0:=t5 h1 (q4 _s E H I);exact x116 _c _s hne _0
       · have K:=t6 h1 (q5 _s E H F I);have M:=rv h2 (q5 I K _s E H);have N:=bU h3 (q3 M K I);have O:=mY h4 (q4 N I K M);have S:=bl h5 (q5 O N I K M);exact q2 _s S
   · by_cases H:1≤a.F
     · by_cases I:3≤a.U+a.V
       · have _0:=t7 h1 (q5 _s E F H I);exact x117 _c _s hne _0
       · have K:=t8 h1 (q5 _s E F H I);have M:=xF h2 (q4 K _s E I);have N:=bp h3 (q4 M K _s F);have O:=br h4 (q5 N _s F K M);have S:=bs h5 (q6 O K M N _s F);exact q7 _s F K M N O S
     · have I:=t9 h1 (q4 _s E F H);have K:=xG h2 (q5 I _s E F H);have M:=xH h3 (q6 K _s I E F H);have N:=bk h4 (q7 M K _s I E F H);have O:=bk h5 (q8 N _s I K M E F H);exact q2 _s O
set_option maxHeartbeats 0 in
lemma no_a2_s3{a b c g k:CV}(_c:CycA2B a b c g k)(_s:BS12_11 a)(hne:b≠a):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c
 by_cases E:1≤a.B
 · by_cases F:1≤a.D
   · by_cases H:2≤a.R
     · by_cases I:3≤a.U
       · have _0:=xI h1 (q3 _s H I);exact x118 _c _s hne _0
       · by_cases K:4≤2*a.U
         · have M:=xJ h1 (q4 _s H I K)
           have N:=bN h2 (q2 M _s)
           by_cases O:c.V≤0
           · have S:=bM h3 (q4 N O _s M);have T:=bO h4 (q4 S _s M N);have W:=bT h5 (q3 T N S);exact q2 _s W
           · have S:=bN h3 (q2 N O);have T:=bN h4 (q2 S N);have W:=bN h5 (q2 T S);exact q2 _s W
         · have _0:=xK h1 (q4 _s H F K);exact x120 _c _s hne _0
     · by_cases I:a.R+a.Q+1≤a.U
       · have _0:=xL h1 (q4 _s E H I);exact x121 _c _s hne _0
       · by_cases K:a.R+a.Q+2≤2*a.U
         · have M:=xM h1 (q5 _s E H I K);have N:=l9 h2 (q3 M _s E);have O:=l9 h3 (q4 N E M H);have S:=l9 h4 (q6 O H M N _s E);have T:=l9 h5 (q6 S _s E M N O);exact q2 _s T
         · have M:=xN h1 (q5 _s E F H K);have N:=xW h2 (q4 _s H K M);have O:=bF h3 (q5 N M _s H K);have S:=bp h4 (q6 O _s H K M N);have T:=bG h5 (q7 S M N O _s H K);exact q2 _s T
   · by_cases H:2≤a.R
     · have _0:=xO h1 (q3 _s F H);exact x122 _c _s hne _0
     · have I:=xP h1 (q4 _s F E H);have K:=lh h2 (q4 I _s F H);have M:=li h3 (q3 K H I);have N:=dA h4 (q2 M K);have O:=b9 h5 (q5 N K M H I);exact q2 _s O
 · by_cases F:1≤a.D
   · by_cases H:a.Q+2≤a.R+a.U
     · have _0:=xQ h1 (q3 _s E H);exact x123 _c _s hne _0
     · by_cases I:a.Q+3≤a.R+2*a.U
       · have K:=xR h1 (q4 _s E H I);have M:=de h2 (q4 K _s E I);have N:=df h3 (q5 M _s I K H);have O:=dr h4 (q4 N K M _s);have S:=bB h5 (q5 O _s K M N);exact q2 _s S
       · have K:=xS h1 (q4 _s E F I);have M:=xX h2 (q4 _s E I K);have N:=bb h3 (q2 M K);have O:=bJ h4 (q3 N M K);have ⟨S,_,_⟩:=_ivk.lin;exact q4 M N O S
   · have H:=rH h1 (q3 _s E F);have I:=rI h2 (q4 H _s E F);have K:=rJ h3 (q5 I _s H E F);have M:=bk h4 (q6 K _s H I E F);have N:=bk h5 (q7 M I K _s H E F);exact q2 _s N
lemma dispatch_s0{a b:CVec}(h1:NStep 0 a b)(_i:InvP0S 0 a)(_y:b.M≤1):BAny12 b:=by
 have:=_i.lin
 by_cases _hc9:a.M≤0
 · by_cases _hm:1≤a.B
   · by_cases _hx:1≤a.K
     · exact s0_0_1_8 h1 (by dsimp only [Pm, Px];omega) _i _y
     · by_cases _hx:1≤a.I
       · exact s0_0_1_7 h1 (by dsimp only [Pm, Px];omega) _i _y
       · by_cases _hx:1≤a.H
         · exact s0_0_1_6 h1 (by dsimp only [Pm, Px];omega) _i _y
         · by_cases _hx:1≤a.F
           · exact s0_0_1_5 h1 (by dsimp only [Pm, Px];omega) _i _y
           · by_cases _hx:1≤a.E
             · exact s0_0_1_4 h1 (by dsimp only [Pm, Px];omega) _i _y
             · by_cases _hx:1≤a.D
               · exact s0_0_1_3 h1 (by dsimp only [Pm, Px];omega) _i _y
               · by_cases _hx:1≤a.C
                 · exact s0_0_1_2 h1 (by dsimp only [Pm, Px];omega) _i _y
                 · exact s0_0_1_1 h1 (by dsimp only [Pm, Px];omega) _i _y
   · by_cases _hm:1≤a.C
     · by_cases _hx:1≤a.K
       · exact s0_0_2_8 h1 (by dsimp only [Pm, Px];omega) _i _y
       · by_cases _hx:1≤a.I
         · exact s0_0_2_7 h1 (by dsimp only [Pm, Px];omega) _i _y
         · by_cases _hx:1≤a.H
           · exact s0_0_2_6 h1 (by dsimp only [Pm, Px];omega) _i _y
           · by_cases _hx:1≤a.F
             · exact s0_0_2_5 h1 (by dsimp only [Pm, Px];omega) _i _y
             · by_cases _hx:1≤a.E
               · exact s0_0_2_4 h1 (by dsimp only [Pm, Px];omega) _i _y
               · by_cases _hx:1≤a.D
                 · exact s0_0_2_3 h1 (by dsimp only [Pm, Px];omega) _i _y
                 · exact s0_0_2_2 h1 (by dsimp only [Pm, Px];omega) _i _y
     · by_cases _hm:1≤a.D
       · by_cases _hx:1≤a.K
         · exact s0_0_3_8 h1 (by dsimp only [Pm, Px];omega) _i _y
         · by_cases _hx:1≤a.I
           · exact s0_0_3_7 h1 (by dsimp only [Pm, Px];omega) _i _y
           · by_cases _hx:1≤a.H
             · exact s0_0_3_6 h1 (by dsimp only [Pm, Px];omega) _i _y
             · by_cases _hx:1≤a.F
               · exact s0_0_3_5 h1 (by dsimp only [Pm, Px];omega) _i _y
               · by_cases _hx:1≤a.E
                 · exact s0_0_3_4 h1 (by dsimp only [Pm, Px];omega) _i _y
                 · exact s0_0_3_3 h1 (by dsimp only [Pm, Px];omega) _i _y
       · by_cases _hm:1≤a.E
         · by_cases _hx:1≤a.K
           · exact s0_0_4_8 h1 (by dsimp only [Pm, Px];omega) _i _y
           · by_cases _hx:1≤a.I
             · exact s0_0_4_7 h1 (by dsimp only [Pm, Px];omega) _i _y
             · by_cases _hx:1≤a.H
               · exact s0_0_4_6 h1 (by dsimp only [Pm, Px];omega) _i _y
               · by_cases _hx:1≤a.F
                 · exact s0_0_4_5 h1 (by dsimp only [Pm, Px];omega) _i _y
                 · exact s0_0_4_4 h1 (by dsimp only [Pm, Px];omega) _i _y
         · by_cases _hm:1≤a.F
           · by_cases _hx:1≤a.K
             · exact s0_0_5_8 h1 (by dsimp only [Pm, Px];omega) _i _y
             · by_cases _hx:1≤a.I
               · exact s0_0_5_7 h1 (by dsimp only [Pm, Px];omega) _i _y
               · by_cases _hx:1≤a.H
                 · exact s0_0_5_6 h1 (by dsimp only [Pm, Px];omega) _i _y
                 · exact s0_0_5_5 h1 (by dsimp only [Pm, Px];omega) _i _y
           · by_cases _hm:1≤a.H
             · by_cases _hx:1≤a.K
               · exact s0_0_6_8 h1 (by dsimp only [Pm, Px];omega) _i _y
               · by_cases _hx:1≤a.I
                 · exact s0_0_6_7 h1 (by dsimp only [Pm, Px];omega) _i _y
                 · exact s0_0_6_6 h1 (by dsimp only [Pm, Px];omega) _i _y
             · by_cases _hm:1≤a.I
               · by_cases _hx:1≤a.K
                 · exact s0_0_7_8 h1 (by dsimp only [Pm, Px];omega) _i _y
                 · exact s0_0_7_7 h1 (by dsimp only [Pm, Px];omega) _i _y
               · by_cases _hm:1≤a.K
                 · exact s0_0_8_8 h1 (by dsimp only [Pm, Px];omega) _i _y
                 · omega
 · by_cases _hm:1≤a.B
   · exact s0_1_1_9 h1 (by dsimp only [Pm, Px];omega) _i _y
   · by_cases _hm:1≤a.C
     · exact s0_1_2_9 h1 (by dsimp only [Pm, Px];omega) _i _y
     · by_cases _hm:1≤a.D
       · exact s0_1_3_9 h1 (by dsimp only [Pm, Px];omega) _i _y
       · by_cases _hm:1≤a.E
         · exact s0_1_4_9 h1 (by dsimp only [Pm, Px];omega) _i _y
         · by_cases _hm:1≤a.F
           · exact s0_1_5_9 h1 (by dsimp only [Pm, Px];omega) _i _y
           · by_cases _hm:1≤a.H
             · exact s0_1_6_9 h1 (by dsimp only [Pm, Px];omega) _i _y
             · by_cases _hm:1≤a.I
               · exact s0_1_7_9 h1 (by dsimp only [Pm, Px];omega) _i _y
               · by_cases _hm:1≤a.K
                 · exact s0_1_8_9 h1 (by dsimp only [Pm, Px];omega) _i _y
                 · exact s0_1_9_9 h1 (by dsimp only [Pm, Px];omega) _i _y
lemma kill_a2b{a b c g k:CVec}(_c:CycA2B b c g k a)(h1:NStep 0 a b)(hp:1≤b.A)(hne:c≠b):False:=by
 have:=_c.2.1.lin
 rcases dispatch_s0 h1 _c.2.2.2.2.2 (by omega) with s|s|s|s|s|s|s|s|s|s|s|s
 · omega
 · omega
 · omega
 · omega
 · omega
 · omega
 · omega
 · omega
 · exact no_a2_s0 _c s hne
 · exact no_a2_s1 _c s hne
 · exact no_a2_s2 _c s hne
 · exact no_a2_s3 _c s hne
theorem solve_H2 : OMA.R_oeis_a164736_R1.H2 := by
  intro u hu10 h5 hu0 hu1 hall
  change (fnNext 0)^[5] u = u at h5
  change 1 ≤ fnNext 0 u 0 at hu1
  change ∀ i < 5, fnValid ((fnNext 0)^[i] u) ∧ ((fnNext 0)^[i] u) 0 + (if fnDMax ((fnNext 0)^[i] u) = 5 then 1 else 0) ≤ 2 ∧ ((fnNext 0)^[i] u) 9 ≤ 1 at hall
  change fnNext 0 u = u
  set w := ofFn u
  have hw_get : w.get = u := ofFn_get hu10
  have hpos_fn : ∀ i < 5, 0 < fnPos ((fnNext 0)^[i] w.get) := by
    intro i hi; rw [hw_get]; exact (hall i hi).1.1
  have hit := fnNext_iter_get_of_fn hpos_fn
  have hval : ∀ i < 5, isValidCVec ((nextCVec 0)^[i] w) := fun i hi => by
    have h := (hall i hi).1; rw [← hw_get, hit i (by omega)] at h; exact h
  have hfc : ∀ i < 5, ((nextCVec 0)^[i] w).A + (if ((nextCVec 0)^[i] w).dMax = 5 then 1 else 0) ≤ 2 := fun i hi => by
    have h := (hall i hi).2.1; rw [← hw_get, hit i (by omega)] at h; exact h
  have hc9 : ∀ i < 5, ((nextCVec 0)^[i] w).M ≤ 1 := fun i hi => by
    have h := (hall i hi).2.2; rw [← hw_get, hit i (by omega)] at h; exact h
  have h5w : (nextCVec 0)^[5] w = w := by
    apply get_inj; rw [← hit 5 (by decide), hw_get]; exact h5
  by_contra hne_fn
  have hne : nextCVec 0 w ≠ w := by
    intro heq; apply hne_fn
    change fnNext 0 u = u
    have h0 : 0 < w.posSum := (hval 0 (by decide)).1
    rw [← hw_get, fnNext_get h0, heq]
  have mk2 : ∀ i < 5, InvP0S 2 ((nextCVec 0)^[i] w) := fun i hi =>
    invP0_of_valid (hval i hi) (by have h := hfc i hi; split_ifs at h <;> omega) (hc9 i hi) (hfc i hi)
  set u0 := w; set u1 := nextCVec 0 u0; set u2 := nextCVec 0 u1
  set u3 := nextCVec 0 u2; set u4 := nextCVec 0 u3
  have hu5 : nextCVec 0 u4 = u0 := h5w
  have n1 : NStep 0 u0 u1 := ⟨rfl⟩
  have n2 : NStep 0 u1 u2 := ⟨rfl⟩
  have n3 : NStep 0 u2 u3 := ⟨rfl⟩
  have n4 : NStep 0 u3 u4 := ⟨rfl⟩
  have n5 : NStep 0 u4 u0 := ⟨hu5⟩
  have iv0 : InvP0S 2 u0 := mk2 0 (by decide)
  have iv1 : InvP0S 2 u1 := mk2 1 (by decide)
  have iv2 : InvP0S 2 u2 := mk2 2 (by decide)
  have iv3 : InvP0S 2 u3 := mk2 3 (by decide)
  have iv4 : InvP0S 2 u4 := mk2 4 (by decide)
  have hu0' : u0.A = 0 := hu0
  have hu1' : 1 ≤ u1.A := by
    have h1 : fnNext 0 u = u1.get := by
      have h := hit 1 (by decide)
      rw [hw_get] at h; exact h
    have h10 : fnNext 0 u 0 = u1.A := congrFun h1 0
    have hu1_ : 1 ≤ fnNext 0 u 0 := hu1
    omega
  have iv0_0 : InvP0S 0 u0 := ⟨⟨by omega, iv0.lin.2.1, iv0.lin.2.2⟩, iv0.nd⟩
  have ne1 : u2 ≠ u1 := fun h => hne (by
    have h3 : u3 = u1 := by change nextCVec 0 u2 = u1; rw [h]; exact h
    have h4 : u4 = u1 := by change nextCVec 0 u3 = u1; rw [h3]; exact h
    have h0 : u0 = u1 := by rw [← hu5, h4]; exact h
    exact h0.symm)
  exact kill_a2b ⟨⟨n2, n3, n4, n5, n1⟩, iv1, iv2, iv3, iv4, iv0_0⟩ n1 hu1' ne1
end A164736.CVec
theorem OMA.solution : OMA.R_oeis_a164736_R1.H2 := A164736.CVec.solve_H2
