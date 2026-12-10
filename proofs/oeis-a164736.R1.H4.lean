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
 (_k:eqOutZ (opsOutZ cs false (fSumZ v) 0 0 (toHZ (fastDCZ p dm dx v)) (toKZ (fastDCZ p dm dx v)) ⟨0,0,0,0,0,0,0,0,0,0⟩) w → P:=by dsimp only [fastDCZ,eq1Z];dsimp only [opsOutZ,toHZ,toKZ,fSumZ,sub10,addDZ,eqOutZ];rintro ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9⟩;simp only [← Int.ofNat_inj,← Int.ofNat_le];simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9];clear e0 e1 e2 e3 e4 e5 e6 e7 e8 e9;try ring_nf;try simp only [true_and,and_true];first|done|trivial|omega|(have:=sd v;omega)):P:=by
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
def preLen (D : CVec) : ℕ → ℕ
  | 0 => D.A
  | 1 => D.A + D.B
  | 2 => D.A + D.B + D.C
  | 3 => D.A + D.B + D.C + D.D
  | 4 => D.A + D.B + D.C + D.D + D.E
  | 5 => D.A + D.B + D.C + D.D + D.E + D.F
  | 6 => D.A + D.B + D.C + D.D + D.E + D.F + D.H
  | 7 => D.A + D.B + D.C + D.D + D.E + D.F + D.H + D.I
  | 8 => D.A + D.B + D.C + D.D + D.E + D.F + D.H + D.I + D.K
  | _ => D.sum
lemma getD_rep_lt {n d i : ℕ} {rest : List ℕ} (hi : i < n) :
    (List.replicate n d ++ rest).getD i 0 = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; exact hi),
      List.getElem?_replicate, if_pos hi, Option.getD_some]
lemma getD_rep_ge {n d i : ℕ} {rest : List ℕ} (hi : n ≤ i) :
    (List.replicate n d ++ rest).getD i 0 = rest.getD (i - n) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; exact hi),
      List.length_replicate, ← List.getD_eq_getElem?_getD]
lemma toAscList_bounds (D : CVec) {k i : ℕ} (hk : k ≤ 8) (hi : i < D.sum) :
    (i < preLen D k → D.toAscList.getD i 0 ≤ k) ∧
    (preLen D k ≤ i → k + 1 ≤ D.toAscList.getD i 0) := by
  have hsum : D.sum = D.A + D.B + D.C + D.D + D.E + D.F + D.H + D.I + D.K + D.M := rfl
  have hasc : D.toAscList = List.replicate D.A 0 ++ (List.replicate D.B 1 ++ (List.replicate D.C 2 ++
      (List.replicate D.D 3 ++ (List.replicate D.E 4 ++ (List.replicate D.F 5 ++
      (List.replicate D.H 6 ++ (List.replicate D.I 7 ++ (List.replicate D.K 8 ++
      List.replicate D.M 9)))))))) := by
    simp only [toAscList, List.append_assoc]
  rw [hasc]
  by_cases h0 : i < D.A
  · rw [getD_rep_lt h0]; interval_cases k <;> simp only [preLen] <;> omega
  · rw [getD_rep_ge (by omega)]
    by_cases h1 : i - D.A < D.B
    · rw [getD_rep_lt h1]; interval_cases k <;> simp only [preLen] <;> omega
    · rw [getD_rep_ge (by omega)]
      by_cases h2 : i - D.A - D.B < D.C
      · rw [getD_rep_lt h2]; interval_cases k <;> simp only [preLen] <;> omega
      · rw [getD_rep_ge (by omega)]
        by_cases h3 : i - D.A - D.B - D.C < D.D
        · rw [getD_rep_lt h3]; interval_cases k <;> simp only [preLen] <;> omega
        · rw [getD_rep_ge (by omega)]
          by_cases h4 : i - D.A - D.B - D.C - D.D < D.E
          · rw [getD_rep_lt h4]; interval_cases k <;> simp only [preLen] <;> omega
          · rw [getD_rep_ge (by omega)]
            by_cases h5 : i - D.A - D.B - D.C - D.D - D.E < D.F
            · rw [getD_rep_lt h5]; interval_cases k <;> simp only [preLen] <;> omega
            · rw [getD_rep_ge (by omega)]
              by_cases h6 : i - D.A - D.B - D.C - D.D - D.E - D.F < D.H
              · rw [getD_rep_lt h6]; interval_cases k <;> simp only [preLen] <;> omega
              · rw [getD_rep_ge (by omega)]
                by_cases h7 : i - D.A - D.B - D.C - D.D - D.E - D.F - D.H < D.I
                · rw [getD_rep_lt h7]; interval_cases k <;> simp only [preLen] <;> omega
                · rw [getD_rep_ge (by omega)]
                  by_cases h8 : i - D.A - D.B - D.C - D.D - D.E - D.F - D.H - D.I < D.K
                  · rw [getD_rep_lt h8]; interval_cases k <;> simp only [preLen] <;> omega
                  · rw [getD_rep_ge (by omega)]
                    have h9 : i - D.A - D.B - D.C - D.D - D.E - D.F - D.H - D.I - D.K < D.M := by omega
                    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos h9, Option.getD_some]
                    interval_cases k <;> simp only [preLen] <;> omega
lemma count_zero_diffSeq_lt {D : CVec} {m p c0 k : ℕ}
    (hsum : D.sum = 2 * m + p) (hc0 : 1 ≤ c0 ∧ c0 ≤ m) (h4 : preLen D 4 = m - c0)
    (hk : k ≤ 8 ∧ m - c0 < preLen D k ∧ preLen D k ≤ m + c0 + p - 1) :
    (ofList (diffSeq m D.toAscList)).A < c0 := by
  change ((List.range m).map fun i => D.toAscList.getD (D.toAscList.length - 1 - i) 0 - D.toAscList.getD i 0).count 0 < c0
  set f := fun i => D.toAscList.getD (D.toAscList.length - 1 - i) 0 - D.toAscList.getD i 0
  have hlen : D.toAscList.length = 2 * m + p := by rw [length_toAscList, hsum]
  have hf_pos : ∀ i < m - c0 + 1, f i ≠ 0 := by
    intro i hi
    have hiD : i < D.sum := by omega
    have hjD : D.toAscList.length - 1 - i < D.sum := by omega
    by_cases hlt : i < m - c0
    · have hb := (toAscList_bounds D (k := 4) (by decide) hiD).1 (by omega)
      have ht := (toAscList_bounds D (k := 4) (by decide) hjD).2 (by omega)
      change D.toAscList.getD (D.toAscList.length - 1 - i) 0 - D.toAscList.getD i 0 ≠ 0
      omega
    · have heq : i = m - c0 := by omega
      have hb := (toAscList_bounds D (k := k) hk.1 hiD).1 (by omega)
      have ht := (toAscList_bounds D (k := k) hk.1 hjD).2 (by omega)
      change D.toAscList.getD (D.toAscList.length - 1 - i) 0 - D.toAscList.getD i 0 ≠ 0
      omega
  have hm_eq : m = (m - c0 + 1) + (c0 - 1) := by omega
  rw [hm_eq, List.range_add, List.map_append, List.count_append]
  have hzero : ((List.range (m - c0 + 1)).map f).count 0 = 0 := by
    rw [List.count_eq_zero]
    intro hm
    rw [List.mem_map] at hm
    rcases hm with ⟨i, hi, hfi⟩
    rw [List.mem_range] at hi
    exact hf_pos i hi hfi
  have hle : (((List.range (c0 - 1)).map (m - c0 + 1 + ·)).map f).count 0 ≤ c0 - 1 := by
    calc (((List.range (c0 - 1)).map (m - c0 + 1 + ·)).map f).count 0
        ≤ (((List.range (c0 - 1)).map (m - c0 + 1 + ·)).map f).length := List.count_le_length
      _ = c0 - 1 := by simp
  omega
def sufZ (D : ZVec) : ℕ → ℤ
  | 5 => D.H + D.I + D.K + D.M
  | 6 => D.I + D.K + D.M
  | 7 => D.K + D.M
  | 8 => D.M
  | 0 | 1 | 2 | 3 | 4 | _ + 9 => 0
def KillCondZ (p dm dx k : ℕ) (v : CVec) : Prop :=
  Pm dm v ∧ Px dx v ∧ dm ≠ 5 ∧ dx ≠ 5 ∧ 5 ≤ k ∧ k ≤ 8 ∧ 1 ≤ v.A ∧
  fSumZ v - v.A + 1 ≤ sufZ (fastDCZ p dm dx v) k ∧
  sufZ (fastDCZ p dm dx v) k ≤ fSumZ v + v.A + p - 1
lemma c0_kill (p dm dx k : ℕ) {v w : CVec} (hw_s : NStep p v w)
    (_g : KillCondZ p dm dx k v := by have := sd v; dsimp only [KillCondZ, Pm, Px, sufZ, fastDCZ, fSumZ, eq1Z]; omega) :
    w.A < v.A := by
  rcases _g with ⟨hpm, hpx, hdm5, hdx5, hk5, hk8, hc01, hlo, hhi⟩
  rcases pm_imp hpm with ⟨hpos, hdm⟩
  have hdx := px_imp hpx
  set D := digitCounts p v
  have hDZ : ofCVec D = fastDCZ p dm dx v := digitCounts_eq_fastDCZ p hpos hdm hdx
  have hEq := mk_eqOutZ hDZ
  have hsum : D.sum = 2 * v.sum + p := sum_digitCounts hpos
  have hvs : (v.sum : ℤ) = fSumZ v := by unfold sum fSumZ R Q U V; omega
  have h4 : preLen D 4 = v.sum - v.A := by
    have hD4 : (preLen D 4 : ℤ) = (D.A : ℤ) + D.B + D.C + D.D + D.E := by simp only [preLen]; omega
    simp only [eqOutZ, fastDCZ, eq1Z_iff] at hEq
    have : (v.sum : ℤ) = (v.A : ℤ) + v.R + v.Q + v.U + v.V + v.M := by unfold sum R Q U V; omega
    have h1 : (if dm = 5 then (1 : ℤ) else 0) = 0 := if_neg hdm5
    have h2 : (if dx = 5 then (1 : ℤ) else 0) = 0 := if_neg hdx5
    omega
  have hk_b : k ≤ 8 ∧ v.sum - v.A < preLen D k ∧ preLen D k ≤ v.sum + v.A + p - 1 := by
    refine ⟨hk8, ?_⟩
    have hc0le : v.A ≤ v.sum := by unfold sum; omega
    have hDs : (D.sum : ℤ) = (D.A : ℤ) + D.B + D.C + D.D + D.E + D.F + D.H + D.I + D.K + D.M := by unfold sum; omega
    interval_cases k <;> (simp only [preLen, sufZ, eqOutZ] at hlo hhi hEq ⊢; omega)
  rw [← hw_s.eq]
  exact count_zero_diffSeq_lt hsum ⟨hc01, by unfold sum; omega⟩ h4 hk_b
def eq1:ℕ→ℕ→ℕ|0,0=>1|0,_+1=>0|_+1,0=>0|a+1,b+1=>eq1 a b
def KillCondN(p dm dx k:ℕ)(v:CVec):Prop:=Pm dm v∧Px dx v∧dm≠5∧dx≠5∧1≤v.A∧match k with
 | 5 => v.V+1+eq1 dm 6≤2*v.A+p+eq1 dx 4∧1+eq1 dx 4≤v.V+eq1 dm 6
 | 6 => v.U+v.V+1+eq1 dm 7≤2*v.A+p+eq1 dx 3∧1+eq1 dx 3≤v.U+v.V+eq1 dm 7
 | 7 => v.Q+v.U+v.V+1+eq1 dm 8≤2*v.A+p+eq1 dx 2∧1+eq1 dx 2≤v.Q+v.U+v.V+eq1 dm 8
 | 8 => v.R+v.Q+v.U+v.V+1+eq1 dm 9≤2*v.A+p+eq1 dx 1∧1+eq1 dx 1≤v.R+v.Q+v.U+v.V+eq1 dm 9
 | 0 | 1 | 2 | 3 | 4 | _ + 9 => False
lemma eq1_cast(a b:ℕ):(eq1 a b:ℤ)=eq1Z a b:=by
 induction a generalizing b with | zero => cases b <;> rfl | succ a ih => cases b with | zero => rfl | succ b => exact ih b
lemma killCondN_imp{p dm dx k:ℕ}{v:CVec}(h:KillCondN p dm dx k v):KillCondZ p dm dx k v:=by
 rcases h with ⟨hpm,hpx,hdm,hdx,ha,hk⟩
 have hkr:k=5∨k=6∨k=7∨k=8:=by match k with | 5 => simp | 6 => simp | 7 => simp | 8 => simp | 0 | 1 | 2 | 3 | 4 | _ + 9 => exact False.elim hk
 rcases hkr with rfl|rfl|rfl|rfl <;> (dsimp only [KillCondN] at hk;zify at hk;simp only [eq1_cast] at hk;dsimp only [KillCondZ,sufZ,fastDCZ,fSumZ,R,Q,U,V];exact ⟨hpm,hpx,hdm,hdx,by decide,by decide,ha,by omega,by omega⟩)
lemma ck{G:Prop}(p dm dx k:ℕ){v w:CVec}(hw:NStep p v w)(hc:w.A=v.A)(_g:KillCondN p dm dx k v):G:=False.elim (by have:=c0_kill p dm dx k hw (killCondN_imp _g);omega)
lemma ext0{a b:CVec}(h:a.A=b.A∧a.B=b.B∧a.C=b.C∧a.D=b.D∧a.E=b.E∧a.F=b.F∧a.H=b.H∧a.I=b.I∧a.K=b.K∧a.M=b.M:=by omega):a=b:=CVec.ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2
abbrev GoalH4(p:ℕ)(u:CVec):Prop:=u.B=0∧u.C=2*u.A+p∧u.E=2*u.A+p∧u.F≤1∧u.I≤1∧u.M=1∧((u.H=2*u.A+p+1∧u.K+1=2*u.A+p)∨(1≤u.D∧u.H=2*u.A+p∧u.K=2*u.A+p))
abbrev Steps5H4(p:ℕ)(a b c g k:CVec):Prop:=p≤1∧1≤2*a.A+p∧NStep p a b∧NStep p b c∧NStep p c g∧NStep p g k∧NStep p k a∧b.A=a.A∧c.A=a.A∧g.A=a.A∧k.A=a.A
abbrev CycH4_1(p:ℕ)(a b c g k:CVec):Prop:=Steps5H4 p a b c g k∧1≤a.B∧1≤a.M∧1≤b.B∧1≤b.M∧1≤c.B∧1≤c.M∧1≤g.B∧1≤g.M∧1≤k.B∧1≤k.M
abbrev CycH4_2(p:ℕ)(a b c g k:CVec):Prop:=Steps5H4 p a b c g k∧(a.B=0∧a.M=0∧b.B=0∧b.M=0∧c.B=0∧c.M=0∧g.B=0∧g.M=0∧k.B=0∧k.M=0)∧1≤a.C+a.D+a.E+a.F+a.H+a.I+a.K∧1≤b.C+b.D+b.E+b.F+b.H+b.I+b.K∧1≤c.C+c.D+c.E+c.F+c.H+c.I+c.K∧1≤g.C+g.D+g.E+g.F+g.H+g.I+g.K∧1≤k.C+k.D+k.E+k.F+k.H+k.I+k.K
abbrev CycH4_3(p:ℕ)(a b c g k:CVec):Prop:=Steps5H4 p a b c g k∧(a.M=1∧a.B=0∧b.M≤1∧c.M≤1∧g.M≤1∧k.M≤1)∧2≤b.B+2*(b.C+b.D+b.E+b.F+b.H+b.I+b.K+b.M)∧2≤c.B+2*(c.C+c.D+c.E+c.F+c.H+c.I+c.K+c.M)∧2≤g.B+2*(g.C+g.D+g.E+g.F+g.H+g.I+g.K+g.M)∧2≤k.B+2*(k.C+k.D+k.E+k.F+k.H+k.I+k.K+k.M)
abbrev No5(v:CVec):Prop:=(v.B+v.C+v.D+v.E=0 → v.F=0)∧(v.H+v.I+v.K+v.M=0 → v.F=0)
abbrev No5All(a b c g k:CVec):Prop:=No5 a∧No5 b∧No5 c∧No5 g∧No5 k
abbrev CV:=CVec
abbrev NS:=NStep
lemma q1{T0 G:Prop}(a0:T0)(pf:T0→G:=by intro a0;clear * - a0;first|grind|((try dsimp only [R,Q,U,V] at *);(repeat' apply And.intro)<;>omega)):G:=pf a0
lemma q2{T0 T1 G:Prop}(a0:T0) (a1:T1)(pf:T0→T1→G:=by intro a0 a1;clear * - a0 a1;first|grind|((try dsimp only [R,Q,U,V] at *);(repeat' apply And.intro)<;>omega)):G:=pf a0 a1
lemma q3{T0 T1 T2 G:Prop}(a0:T0) (a1:T1) (a2:T2)(pf:T0→T1→T2→G:=by intro a0 a1 a2;clear * - a0 a1 a2;first|grind|((try dsimp only [R,Q,U,V] at *);(repeat' apply And.intro)<;>omega)):G:=pf a0 a1 a2
lemma q4{T0 T1 T2 T3 G:Prop}(a0:T0) (a1:T1) (a2:T2) (a3:T3)(pf:T0→T1→T2→T3→G:=by intro a0 a1 a2 a3;clear * - a0 a1 a2 a3;first|grind|((try dsimp only [R,Q,U,V] at *);(repeat' apply And.intro)<;>omega)):G:=pf a0 a1 a2 a3
lemma q5{T0 T1 T2 T3 T4 G:Prop}(a0:T0) (a1:T1) (a2:T2) (a3:T3) (a4:T4)(pf:T0→T1→T2→T3→T4→G:=by intro a0 a1 a2 a3 a4;clear * - a0 a1 a2 a3 a4;first|grind|((try dsimp only [R,Q,U,V] at *);(repeat' apply And.intro)<;>omega)):G:=pf a0 a1 a2 a3 a4
lemma q6{T0 T1 T2 T3 T4 T5 G:Prop}(a0:T0) (a1:T1) (a2:T2) (a3:T3) (a4:T4) (a5:T5)(pf:T0→T1→T2→T3→T4→T5→G:=by intro a0 a1 a2 a3 a4 a5;clear * - a0 a1 a2 a3 a4 a5;first|grind|((try dsimp only [R,Q,U,V] at *);(repeat' apply And.intro)<;>omega)):G:=pf a0 a1 a2 a3 a4 a5
lemma q7{T0 T1 T2 T3 T4 T5 T6 G:Prop}(a0:T0) (a1:T1) (a2:T2) (a3:T3) (a4:T4) (a5:T5) (a6:T6)(pf:T0→T1→T2→T3→T4→T5→T6→G:=by intro a0 a1 a2 a3 a4 a5 a6;clear * - a0 a1 a2 a3 a4 a5 a6;first|grind|((try dsimp only [R,Q,U,V] at *);(repeat' apply And.intro)<;>omega)):G:=pf a0 a1 a2 a3 a4 a5 a6
lemma q8{T0 T1 T2 T3 T4 T5 T6 T7 G:Prop}(a0:T0) (a1:T1) (a2:T2) (a3:T3) (a4:T4) (a5:T5) (a6:T6) (a7:T7)(pf:T0→T1→T2→T3→T4→T5→T6→T7→G:=by intro a0 a1 a2 a3 a4 a5 a6 a7;clear * - a0 a1 a2 a3 a4 a5 a6 a7;first|grind|((try dsimp only [R,Q,U,V] at *);(repeat' apply And.intro)<;>omega)):G:=pf a0 a1 a2 a3 a4 a5 a6 a7
lemma q9{T0 T1 T2 T3 T4 T5 T6 T7 T8 G:Prop}(a0:T0) (a1:T1) (a2:T2) (a3:T3) (a4:T4) (a5:T5) (a6:T6) (a7:T7) (a8:T8)(pf:T0→T1→T2→T3→T4→T5→T6→T7→T8→G:=by intro a0 a1 a2 a3 a4 a5 a6 a7 a8;clear * - a0 a1 a2 a3 a4 a5 a6 a7 a8;first|grind|((try dsimp only [R,Q,U,V] at *);(repeat' apply And.intro)<;>omega)):G:=pf a0 a1 a2 a3 a4 a5 a6 a7 a8
lemma q10{T0 T1 T2 T3 T4 T5 T6 T7 T8 T9 G:Prop}(a0:T0) (a1:T1) (a2:T2) (a3:T3) (a4:T4) (a5:T5) (a6:T6) (a7:T7) (a8:T8) (a9:T9)(pf:T0→T1→T2→T3→T4→T5→T6→T7→T8→T9→G:=by intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9;clear * - a0 a1 a2 a3 a4 a5 a6 a7 a8 a9;first|grind|((try dsimp only [R,Q,U,V] at *);(repeat' apply And.intro)<;>omega)):G:=pf a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
lemma q11{T0 T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 G:Prop}(a0:T0) (a1:T1) (a2:T2) (a3:T3) (a4:T4) (a5:T5) (a6:T6) (a7:T7) (a8:T8) (a9:T9) (a10:T10)(pf:T0→T1→T2→T3→T4→T5→T6→T7→T8→T9→T10→G:=by intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10;clear * - a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10;first|grind|((try dsimp only [R,Q,U,V] at *);(repeat' apply And.intro)<;>omega)):G:=pf a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
lemma q12{T0 T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 G:Prop}(a0:T0) (a1:T1) (a2:T2) (a3:T3) (a4:T4) (a5:T5) (a6:T6) (a7:T7) (a8:T8) (a9:T9) (a10:T10) (a11:T11)(pf:T0→T1→T2→T3→T4→T5→T6→T7→T8→T9→T10→T11→G:=by intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11;clear * - a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11;first|grind|((try dsimp only [R,Q,U,V] at *);(repeat' apply And.intro)<;>omega)):G:=pf a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
lemma q13{T0 T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 G:Prop}(a0:T0) (a1:T1) (a2:T2) (a3:T3) (a4:T4) (a5:T5) (a6:T6) (a7:T7) (a8:T8) (a9:T9) (a10:T10) (a11:T11) (a12:T12)(pf:T0→T1→T2→T3→T4→T5→T6→T7→T8→T9→T10→T11→T12→G:=by intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12;clear * - a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12;first|grind|((try dsimp only [R,Q,U,V] at *);(repeat' apply And.intro)<;>omega)):G:=pf a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
lemma q14{T0 T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 G:Prop}(a0:T0) (a1:T1) (a2:T2) (a3:T3) (a4:T4) (a5:T5) (a6:T6) (a7:T7) (a8:T8) (a9:T9) (a10:T10) (a11:T11) (a12:T12) (a13:T13)(pf:T0→T1→T2→T3→T4→T5→T6→T7→T8→T9→T10→T11→T12→T13→G:=by intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13;clear * - a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13;first|grind|((try dsimp only [R,Q,U,V] at *);(repeat' apply And.intro)<;>omega)):G:=pf a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
lemma kc3{T0 T1 T2 G:Prop}(a0:T0) (a1:T1) (a2:T2)(pf:T0→T1→T2→G:=by intro a0 a1 a2;clear * - a0 a1 a2;dsimp only [KillCondN,Pm,Px,eq1] at *;first|grind|((try dsimp only [R,Q,U,V] at *);(repeat' apply And.intro)<;>omega)):G:=pf a0 a1 a2
lemma kc4{T0 T1 T2 T3 G:Prop}(a0:T0) (a1:T1) (a2:T2) (a3:T3)(pf:T0→T1→T2→T3→G:=by intro a0 a1 a2 a3;clear * - a0 a1 a2 a3;dsimp only [KillCondN,Pm,Px,eq1] at *;first|grind|((try dsimp only [R,Q,U,V] at *);(repeat' apply And.intro)<;>omega)):G:=pf a0 a1 a2 a3
lemma kc5{T0 T1 T2 T3 T4 G:Prop}(a0:T0) (a1:T1) (a2:T2) (a3:T3) (a4:T4)(pf:T0→T1→T2→T3→T4→G:=by intro a0 a1 a2 a3 a4;clear * - a0 a1 a2 a3 a4;dsimp only [KillCondN,Pm,Px,eq1] at *;first|grind|((try dsimp only [R,Q,U,V] at *);(repeat' apply And.intro)<;>omega)):G:=pf a0 a1 a2 a3 a4
lemma kc6{T0 T1 T2 T3 T4 T5 G:Prop}(a0:T0) (a1:T1) (a2:T2) (a3:T3) (a4:T4) (a5:T5)(pf:T0→T1→T2→T3→T4→T5→G:=by intro a0 a1 a2 a3 a4 a5;clear * - a0 a1 a2 a3 a4 a5;dsimp only [KillCondN,Pm,Px,eq1] at *;first|grind|((try dsimp only [R,Q,U,V] at *);(repeat' apply And.intro)<;>omega)):G:=pf a0 a1 a2 a3 a4 a5
lemma kc7{T0 T1 T2 T3 T4 T5 T6 G:Prop}(a0:T0) (a1:T1) (a2:T2) (a3:T3) (a4:T4) (a5:T5) (a6:T6)(pf:T0→T1→T2→T3→T4→T5→T6→G:=by intro a0 a1 a2 a3 a4 a5 a6;clear * - a0 a1 a2 a3 a4 a5 a6;dsimp only [KillCondN,Pm,Px,eq1] at *;first|grind|((try dsimp only [R,Q,U,V] at *);(repeat' apply And.intro)<;>omega)):G:=pf a0 a1 a2 a3 a4 a5 a6
lemma kc8{T0 T1 T2 T3 T4 T5 T6 T7 G:Prop}(a0:T0) (a1:T1) (a2:T2) (a3:T3) (a4:T4) (a5:T5) (a6:T6) (a7:T7)(pf:T0→T1→T2→T3→T4→T5→T6→T7→G:=by intro a0 a1 a2 a3 a4 a5 a6 a7;clear * - a0 a1 a2 a3 a4 a5 a6 a7;dsimp only [KillCondN,Pm,Px,eq1] at *;first|grind|((try dsimp only [R,Q,U,V] at *);(repeat' apply And.intro)<;>omega)):G:=pf a0 a1 a2 a3 a4 a5 a6 a7
lemma kc9{T0 T1 T2 T3 T4 T5 T6 T7 T8 G:Prop}(a0:T0) (a1:T1) (a2:T2) (a3:T3) (a4:T4) (a5:T5) (a6:T6) (a7:T7) (a8:T8)(pf:T0→T1→T2→T3→T4→T5→T6→T7→T8→G:=by intro a0 a1 a2 a3 a4 a5 a6 a7 a8;clear * - a0 a1 a2 a3 a4 a5 a6 a7 a8;dsimp only [KillCondN,Pm,Px,eq1] at *;first|grind|((try dsimp only [R,Q,U,V] at *);(repeat' apply And.intro)<;>omega)):G:=pf a0 a1 a2 a3 a4 a5 a6 a7 a8
lemma kc10{T0 T1 T2 T3 T4 T5 T6 T7 T8 T9 G:Prop}(a0:T0) (a1:T1) (a2:T2) (a3:T3) (a4:T4) (a5:T5) (a6:T6) (a7:T7) (a8:T8) (a9:T9)(pf:T0→T1→T2→T3→T4→T5→T6→T7→T8→T9→G:=by intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9;clear * - a0 a1 a2 a3 a4 a5 a6 a7 a8 a9;dsimp only [KillCondN,Pm,Px,eq1] at *;first|grind|((try dsimp only [R,Q,U,V] at *);(repeat' apply And.intro)<;>omega)):G:=pf a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
lemma kc11{T0 T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 G:Prop}(a0:T0) (a1:T1) (a2:T2) (a3:T3) (a4:T4) (a5:T5) (a6:T6) (a7:T7) (a8:T8) (a9:T9) (a10:T10)(pf:T0→T1→T2→T3→T4→T5→T6→T7→T8→T9→T10→G:=by intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10;clear * - a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10;dsimp only [KillCondN,Pm,Px,eq1] at *;first|grind|((try dsimp only [R,Q,U,V] at *);(repeat' apply And.intro)<;>omega)):G:=pf a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
lemma da{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧v.K+v.M=0∧1≤v.I∧2*v.A+p=1∧1+2*v.A+p≤v.Q∧2*v.A+p≤v.U∧1≤v.A+v.V∧v.V≤v.A+p):w.C=v.A+v.V∧w.D+2*v.A+p=v.U∧w.E=1+2*v.A+p∧w.F+1+2*v.A+p=v.Q∧w.H=2*v.A+p∧w.M=2*v.A+p+v.M∧w.A+w.B+w.K=0:=by exact JZ p 1 7 [u,l,d,u,d,u,d,e] m
lemma db{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧v.K+v.M=0∧1≤v.I∧2*v.A+p=1∧v.Q≤2*v.A+p∧2*v.A+p≤v.U∧1≤v.A+v.V∧v.V≤v.A+p):w.C=v.A+v.V∧w.D+2*v.A+p=v.U∧w.E=v.Q∧w.F+v.Q=1+2*v.A+p∧w.H+1=v.Q∧w.M=2*v.A+p+v.M∧w.A+w.B+w.K=0:=by exact JZ p 1 7 [u,l,d,d,u,u,d,e] m
lemma dc{p:ℕ}{v w:CV}(m:NS p v w)(g:v.K+v.M=0∧1≤v.I∧2*v.A+p≤v.R∧1+2*v.A+p≤v.Q∧2*v.A+p≤v.U∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=2*v.A+p∧w.E=1+2*v.A+p∧w.H=2*v.A+p∧w.K+1=2*v.A+p∧w.M=1+v.M:=by exact JZ p 1 7 [d,u,d,u,d,u,d,u,d,e] m
lemma dd{p:ℕ}{v w:CV}(m:NS p v w)(g:v.K+v.M=0∧1≤v.I∧2*v.A+p≤v.R∧1+2*v.A+p≤v.Q∧1+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=v.U∧w.D+v.U=2*v.A+p∧w.E=1+v.U∧w.F+1+2*v.A+p=v.Q∧w.H=2*v.A+p∧w.K+1=2*v.A+p∧w.M=1+v.M:=by exact JZ p 1 7 [d,u,d,u,d,d,u,u,d,e] m
lemma de{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧v.K+v.M=0∧1≤v.I∧1+v.R≤2*v.A+p∧1+2*v.A+p≤v.Q∧2*v.A+p≤v.U∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=2*v.A+p∧w.E=1+2*v.A+p∧w.F+1+2*v.A+p=v.Q∧w.H=v.R∧w.I+v.R=2*v.A+p∧w.K+1=v.R∧w.M=1+v.M:=by exact JZ p 1 7 [d,d,u,u,d,u,d,u,d,e] m
lemma df{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧v.K+v.M=0∧1≤v.I∧1+v.R≤2*v.A+p∧1+2*v.A+p≤v.Q∧1+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=v.U∧w.D+v.U=2*v.A+p∧w.E=1+v.U∧w.F+1+2*v.A+p=v.Q∧w.H=v.R∧w.I+v.R=2*v.A+p∧w.K+1=v.R∧w.M=1+v.M:=by exact JZ p 1 7 [d,d,u,u,d,d,u,u,d,e] m
lemma dg{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧v.K+v.M=0∧1≤v.I∧2*v.A+p=1∧1+2*v.A+p≤v.Q∧1+v.A+p≤v.U+v.V∧v.A+v.V≤0):w.D+v.A+p=v.U+v.V∧w.E=1+2*v.A+p∧w.M=2*v.A+p+v.M∧w.A+w.B+w.C+w.K=0:=by exact JZ p 1 7 [u,l,d,u,d,u,e] m
lemma di{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧v.M=0∧1≤v.K∧2*v.A+p=1∧2*v.A+p≤v.Q∧2*v.A+p≤v.U∧1≤v.A+v.V∧v.V≤v.A+p):w.C=v.A+v.V∧w.D+2*v.A+p=v.U∧w.E=2*v.A+p∧w.F+2*v.A+p=v.Q∧w.H=1+2*v.A+p∧w.I+1+2*v.A+p=v.R∧w.M=2*v.A+p+v.M∧w.A+w.B+w.K=0:=by exact JZ p 1 8 [u,l,d,u,d,u,d,e] m
lemma dj{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧v.M=0∧1≤v.K∧2*v.A+p=1∧2*v.A+p≤v.Q∧2*v.A+p≤v.U∧1+v.A+p≤v.V):w.B+v.A+p=v.V∧w.C=2*v.A+p∧w.D+2*v.A+p=v.U∧w.E=2*v.A+p∧w.F+2*v.A+p=v.Q∧w.H=1+2*v.A+p∧w.I+1+2*v.A+p=v.R∧w.M=2*v.A+p+v.M:=by exact JZ p 1 8 [u,l,d,u,d,u,d,u,e] m
lemma dk{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧v.M=0∧1≤v.K∧2*v.A+p=1∧2*v.A+p≤v.Q∧1≤v.A+v.V∧v.U+v.V≤v.A+p):w.D=v.A+v.V∧w.E=v.U∧w.F+2*v.A+p=v.Q∧w.H=1+2*v.A+p∧w.I+1+2*v.A+p=v.R∧w.M=2*v.A+p+v.M∧w.A+w.B+w.C+w.K=0:=by exact JZ p 1 8 [u,l,d,u,d,d,e] m
abbrev R134(p:ℕ)(v w:CV):Prop:=1+v.A+p≤v.U+v.V∧0=v.U∧w.B+v.A+p=v.U+v.V∧w.D+v.U=2*v.A+p∧w.E=v.U∧w.F+2*v.A+p=v.Q∧w.H=1+2*v.A+p∧w.I+1+2*v.A+p=v.R∧w.M=2*v.A+p+v.M∧w.A+w.C+w.K=0
lemma dn{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧v.M=0∧1≤v.K∧2*v.A+p=1∧2*v.A+p≤v.Q∧1+v.A+p≤v.U+v.V∧0=v.U):R134 p v w:=by exact ⟨g.2.2.2.2.2.1,g.2.2.2.2.2.2,JZ p 1 8 [u,l,d,u,d,d,u,h,e] m⟩
lemma dp{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧v.M=0∧1≤v.K∧2*v.A+p=1∧2*v.A+p≤v.Q+v.U∧1≤v.A+v.V∧v.Q+v.V≤v.A+p):w.C=v.A+v.V∧w.D+2*v.A+p=v.Q+v.U∧w.F+v.Q=2*v.A+p∧w.H=1+v.Q∧w.I+1+2*v.A+p=v.R∧w.M=2*v.A+p+v.M∧w.A+w.B+w.E+w.K=0:=by exact JZ p 1 8 [u,l,d,d,u,h,d,e] m
lemma dq{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧v.M=0∧1≤v.K∧2*v.A+p=1∧2*v.A+p≤v.Q+v.U∧0=v.Q∧1+v.A+p≤v.Q+v.V):w.B+v.A+p=v.Q+v.V∧w.C+v.Q=2*v.A+p∧w.D+2*v.A+p=v.Q+v.U∧w.F+v.Q=2*v.A+p∧w.H=1+v.Q∧w.I+1+2*v.A+p=v.R∧w.M=2*v.A+p+v.M∧w.A+w.E+w.K=0:=by exact JZ p 1 8 [u,l,d,d,u,h,d,u,e] m
lemma dr{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧v.M=0∧1≤v.K∧2*v.A+p=1∧1≤v.A+v.V∧v.Q+v.U+v.V≤v.A+p):w.E=v.A+v.V∧w.F=v.U∧w.H=1+v.Q∧w.I+1+2*v.A+p=v.R∧w.M=2*v.A+p+v.M∧w.A+w.B+w.C+w.D+w.K=0:=by exact JZ p 1 8 [u,l,d,d,d,e] m
lemma ds{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧v.M=0∧1≤v.K∧1+2*v.A+p≤v.R∧2*v.A+p≤v.Q∧2*v.A+p≤v.U∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=2*v.A+p∧w.D+2*v.A+p=v.U∧w.E=2*v.A+p∧w.F+2*v.A+p=v.Q∧w.H=1+2*v.A+p∧w.I+1+2*v.A+p=v.R∧w.K+1=2*v.A+p∧w.M=1+v.M:=by exact JZ p 1 8 [d,u,d,u,d,u,d,u,d,e] m
abbrev R140(p:ℕ)(v w:CV):Prop:=1≤v.B∧1+2*v.A+p≤v.R∧1+v.U≤2*v.A+p∧2*v.A+p≤v.V∧w.B+2*v.A+p=v.V∧w.C=v.U∧w.D+v.U=2*v.A+p∧w.E=v.U∧w.F+2*v.A+p=v.Q∧w.H=1+2*v.A+p∧w.I+1+2*v.A+p=v.R∧w.K+1=2*v.A+p∧w.M=1+v.M
lemma dt{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧v.M=0∧1≤v.K∧1+2*v.A+p≤v.R∧2*v.A+p≤v.Q∧1+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):R140 p v w:=by exact ⟨g.1,g.2.2.2.1,g.2.2.2.2.2.1,g.2.2.2.2.2.2.1,JZ p 1 8 [d,u,d,u,d,d,u,u,d,e] m⟩
lemma du{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧v.M=0∧1≤v.K∧1+2*v.A+p≤v.R∧1+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=2*v.A+p∧w.D+2*v.A+p=v.U∧w.E=v.Q∧w.F+v.Q=2*v.A+p∧w.H=1+v.Q∧w.I+1+2*v.A+p=v.R∧w.K+1=2*v.A+p∧w.M=1+v.M:=by exact JZ p 1 8 [d,u,d,d,u,u,d,u,d,e] m
lemma dv{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧v.M=0∧1≤v.K∧1+2*v.A+p≤v.R∧1+v.Q≤2*v.A+p∧2*v.A+p≤v.Q+v.U∧1+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=v.U∧w.E+2*v.A+p=v.Q+v.U∧w.F+v.Q=2*v.A+p∧w.M=1+v.M:=by exact JZ p 1 8 [d,u,d,d,u,d,u,u,d,e] m
lemma dw{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧v.M=0∧1≤v.K∧1+2*v.A+p≤v.R∧1+v.Q+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=v.U∧w.D=v.Q∧w.E+v.Q+v.U=2*v.A+p∧w.F=v.U∧w.H=1+v.Q∧w.I+1+2*v.A+p=v.R∧w.K+1=2*v.A+p∧w.M=1+v.M:=by exact JZ p 1 8 [d,u,d,d,d,u,u,u,d,e] m
abbrev R144(p:ℕ)(v w:CV):Prop:=1≤v.B∧v.R≤2*v.A+p∧2*v.A+p≤v.Q∧2*v.A+p≤v.U∧w.B+2*v.A+p=v.V∧w.C=2*v.A+p∧w.D+2*v.A+p=v.U∧w.E=2*v.A+p∧w.F+2*v.A+p=v.Q∧w.H=v.R∧w.I+v.R=1+2*v.A+p∧w.K+2=v.R∧w.M=1+v.M
lemma dy{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧v.M=0∧1≤v.K∧v.R≤2*v.A+p∧2*v.A+p≤v.Q∧2*v.A+p≤v.U∧2*v.A+p≤v.V∧1≤v.A):R144 p v w:=by exact ⟨g.1,g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.1,JZ p 1 8 [d,d,u,u,d,u,d,u,d,e] m⟩
abbrev R145(p:ℕ)(v w:CV):Prop:=1≤v.B∧v.R≤2*v.A+p∧1+v.U≤2*v.A+p∧w.B+2*v.A+p=v.V∧w.C=v.U∧w.D+v.U=2*v.A+p∧w.E=v.U∧w.F+2*v.A+p=v.Q∧w.H=v.R∧w.I+v.R=1+2*v.A+p∧w.K+2=v.R∧w.M=1+v.M
lemma dz{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧v.M=0∧1≤v.K∧v.R≤2*v.A+p∧2*v.A+p≤v.Q∧1+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):R145 p v w:=by exact ⟨g.1,g.2.2.2.1,g.2.2.2.2.2.1,JZ p 1 8 [d,d,u,u,d,d,u,u,d,e] m⟩
abbrev R146(p:ℕ)(v w:CV):Prop:=v.R≤2*v.A+p∧1+v.Q≤2*v.A+p∧w.B+2*v.A+p=v.V∧w.C=2*v.A+p∧w.D+2*v.A+p=v.U∧w.E=v.Q∧w.F+v.Q=2*v.A+p∧w.H+2*v.A+p=v.R+v.Q∧w.I+v.R=1+2*v.A+p∧w.K+2=v.R∧w.M=1+v.M
lemma dA{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧v.M=0∧1≤v.K∧v.R≤2*v.A+p∧2*v.A+p≤v.R+v.Q∧1+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧2*v.A+p≤v.V∧1≤v.A):R146 p v w:=by exact ⟨g.2.2.2.1,g.2.2.2.2.2.1,JZ p 1 8 [d,d,u,d,u,u,d,u,d,e] m⟩
lemma dB{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧v.M=0∧1≤v.K∧2*v.A+p=1∧2*v.A+p≤v.Q∧1≤v.A+v.U+v.V∧v.U+v.V≤v.A+p∧v.A+v.V≤0):w.E=v.A+v.U+v.V∧w.F+2*v.A+p=v.Q∧w.H=1+2*v.A+p∧w.I+1+2*v.A+p=v.R∧w.M=2*v.A+p+v.M∧w.A+w.B+w.C+w.D+w.K=0:=by exact JZ p 1 8 [u,l,d,u,d,e] m
lemma dC{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧v.M=0∧1≤v.K∧2*v.A+p=1∧2*v.A+p≤v.Q∧1+v.A+p≤v.U+v.V∧v.A+v.V≤0):w.D+v.A+p=v.U+v.V∧w.E=2*v.A+p∧w.F+2*v.A+p=v.Q∧w.H=1+2*v.A+p∧w.I+1+2*v.A+p=v.R∧w.M=2*v.A+p+v.M∧w.A+w.B+w.C+w.K=0:=by exact JZ p 1 8 [u,l,d,u,d,u,e] m
lemma dD{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧v.M=0∧1≤v.K∧2*v.A+p=1∧1≤v.A+v.U+v.V∧v.Q+v.U+v.V≤v.A+p∧v.A+v.V≤0):w.F=v.A+v.U+v.V∧w.A+w.B+w.C+w.D+w.E+w.K=0:=by exact JZ p 1 8 [u,l,d,d,e] m
lemma dE{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧v.M=0∧1≤v.K∧2*v.A+p=1∧1+v.A+p≤v.Q+v.U+v.V∧0=v.Q∧v.A+v.V≤0):w.D+v.A+p=v.Q+v.U+v.V∧w.F+v.Q=2*v.A+p∧w.H=1+v.Q∧w.M=2*v.A+p+v.M∧w.A+w.B+w.C+w.E+w.K=0:=by exact JZ p 1 8 [u,l,d,d,u,h,e] m
lemma dF{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧v.M=0∧1≤v.K∧1+2*v.A+p≤v.R∧2*v.A+p≤v.Q∧2*v.A+p≤v.U∧1≤v.A+v.V∧0=v.V):w.D+2*v.A+p=v.U∧w.E=2*v.A+p∧w.F+2*v.A+p=v.Q∧w.H=1+2*v.A+p∧w.I+1+2*v.A+p=v.R∧w.K+1=2*v.A+p∧w.M=1+v.M∧w.B+w.C=0:=by exact JZ p 1 8 [d,u,d,u,d,u,d,l,l,e] m
lemma dG{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧v.M=0∧1≤v.K∧1+2*v.A+p≤v.R∧1+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧1≤v.A+v.V∧0=v.V):w.D+2*v.A+p=v.U∧w.E=v.Q∧w.F+v.Q=2*v.A+p∧w.H=1+v.Q∧w.I+1+2*v.A+p=v.R∧w.K+1=2*v.A+p∧w.M=1+v.M∧w.B+w.C=0:=by exact JZ p 1 8 [d,u,d,d,u,u,d,l,l,e] m
lemma dH{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧v.M=0∧1≤v.K∧v.R≤2*v.A+p∧2*v.A+p≤v.Q∧2*v.A+p≤v.U∧1≤v.A+v.V∧0=v.V):w.D+2*v.A+p=v.U∧w.E=2*v.A+p∧w.F+2*v.A+p=v.Q∧w.H=v.R∧w.I+v.R=1+2*v.A+p∧w.K+2=v.R∧w.M=1+v.M∧w.B+w.C=0:=by exact JZ p 1 8 [d,d,u,u,d,u,d,l,l,e] m
lemma dI{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧v.M=0∧1≤v.K∧v.R≤2*v.A+p∧2*v.A+p≤v.R+v.Q∧1+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧1≤v.A+v.V∧0=v.V):w.D+2*v.A+p=v.U∧w.E=v.Q∧w.F+v.Q=2*v.A+p∧w.H+2*v.A+p=v.R+v.Q∧w.I+v.R=1+2*v.A+p∧w.K+2=v.R∧w.M=1+v.M∧w.B+w.C=0:=by exact JZ p 1 8 [d,d,u,d,u,u,d,l,l,e] m
lemma dJ{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧v.M=0∧1≤v.K∧2*v.A+p=1∧1+v.A+p≤v.Q+v.U+v.V∧v.A+v.U+v.V≤0):w.F+v.A+p=v.Q+v.U+v.V∧w.A+w.B+w.C+w.D+w.E+w.K=0:=by exact JZ p 1 8 [u,l,d,u,e] m
lemma dK{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧2*v.A+p≤v.R∧2*v.A+p≤v.Q∧2*v.A+p≤v.U∧1≤v.A+v.V∧v.V≤v.A+p∧v.A≤0):w.C=v.A+v.V∧w.D+2*v.A+p=v.U∧w.E=2*v.A+p∧w.F+2*v.A+p=v.Q∧w.H=2*v.A+p∧w.I+2*v.A+p=v.R∧w.K=2*v.A+p∧w.M=v.M∧w.A+w.B=0:=by exact JZ p 1 9 [d,u,d,u,d,u,d,e] m
lemma dL{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧1≤2*v.A+p∧2*v.A+p≤v.R∧2*v.A+p≤v.Q∧2*v.A+p≤v.U∧1+v.A+p≤v.V∧v.A≤0):w.B+v.A+p=v.V∧w.C=2*v.A+p∧w.D+2*v.A+p=v.U∧w.E=2*v.A+p∧w.F+2*v.A+p=v.Q∧w.H=2*v.A+p∧w.I+2*v.A+p=v.R∧w.K=2*v.A+p∧w.M=v.M:=by exact JZ p 1 9 [d,u,d,u,d,u,d,u,e] m
lemma dM{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧2*v.A+p≤v.R∧2*v.A+p≤v.Q∧2*v.A+p≤v.U∧2*v.A+p≤v.V∧1≤v.A):w.A=v.A∧w.B+2*v.A+p=v.V∧w.C=2*v.A+p∧w.D+2*v.A+p=v.U∧w.E=2*v.A+p∧w.F+2*v.A+p=v.Q∧w.H=2*v.A+p∧w.I+2*v.A+p=v.R∧w.K=2*v.A+p∧w.M=v.M:=by exact JZ p 1 9 [d,u,d,u,d,u,d,u,d,e] m
lemma dN{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧2*v.A+p≤v.R∧2*v.A+p≤v.Q∧1≤v.A+v.V∧v.U+v.V≤v.A+p∧v.A≤0):w.A+w.B+w.C=0:=by exact JZ p 1 9 [d,u,d,u,d,d,e] m
lemma dO{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧2*v.A+p≤v.R∧2*v.A+p≤v.Q∧1+v.U≤2*v.A+p∧1+v.A+p≤v.V∧v.A≤0):w.D+v.U=2*v.A+p∧w.H=2*v.A+p∧w.K=2*v.A+p:=by exact JZ p 1 9 [d,u,d,u,d,d,u,u,e] m
lemma dP{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧2*v.A+p≤v.R∧2*v.A+p≤v.Q∧1+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=v.U∧w.D+v.U=2*v.A+p∧w.E=v.U∧w.F+2*v.A+p=v.Q∧w.H=2*v.A+p∧w.I+2*v.A+p=v.R∧w.K=2*v.A+p∧w.M=v.M:=by exact JZ p 1 9 [d,u,d,u,d,d,u,u,d,e] m
lemma dQ{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧2*v.A+p≤v.R∧1+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧1≤v.A+v.V∧v.V≤v.A+p∧v.A≤0):w.C=v.A+v.V∧w.D+2*v.A+p=v.U∧w.E=v.Q∧w.F+v.Q=2*v.A+p∧w.M=v.M∧w.A+w.B=0:=by exact JZ p 1 9 [d,u,d,d,u,u,d,e] m
lemma dR{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧2*v.A+p≤v.R∧1+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧1+v.A+p≤v.V∧v.A≤0):w.C=2*v.A+p∧w.D+2*v.A+p=v.U∧w.E=v.Q∧w.F+v.Q=2*v.A+p:=by exact JZ p 1 9 [d,u,d,d,u,u,d,u,e] m
lemma dS{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧2*v.A+p≤v.R∧1+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=2*v.A+p∧w.D+2*v.A+p=v.U∧w.E=v.Q∧w.F+v.Q=2*v.A+p∧w.H=v.Q∧w.I+2*v.A+p=v.R∧w.K=2*v.A+p∧w.M=v.M:=by exact JZ p 1 9 [d,u,d,d,u,u,d,u,d,e] m
lemma dT{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧2*v.A+p≤v.R∧1+v.Q≤2*v.A+p∧2*v.A+p≤v.Q+v.U∧1+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.E+2*v.A+p=v.Q+v.U∧w.F+v.Q=2*v.A+p:=by exact JZ p 1 9 [d,u,d,d,u,d,u,u,d,e] m
lemma dU{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧2*v.A+p≤v.R∧1≤v.A+v.V∧v.Q+v.U+v.V≤v.A+p∧v.A≤0):w.A+w.B+w.C+w.D=0:=by exact JZ p 1 9 [d,u,d,d,d,e] m
lemma dV{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧2*v.A+p≤v.R∧1+v.Q+v.U≤2*v.A+p∧1+v.A+p≤v.V∧v.A≤0):w.D=v.Q∧w.E+v.Q+v.U=2*v.A+p∧w.F=v.U∧w.H=v.Q:=by exact JZ p 1 9 [d,u,d,d,d,u,u,u,e] m
lemma dW{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧2*v.A+p≤v.R∧1+v.Q+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.D=v.Q∧w.E+v.Q+v.U=2*v.A+p∧w.F=v.U∧w.H=v.Q∧w.K=2*v.A+p:=by exact JZ p 1 9 [d,u,d,d,d,u,u,u,d,e] m
abbrev R181(p:ℕ)(v w:CV):Prop:=1≤v.A∧w.B+2*v.A+p=v.V∧w.C=2*v.A+p∧w.D+2*v.A+p=v.U∧w.E=2*v.A+p∧w.F+2*v.A+p=v.Q∧w.H=v.R∧w.I+v.R=2*v.A+p∧w.K=v.R∧w.M=v.M
lemma dX{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧1+v.R≤2*v.A+p∧2*v.A+p≤v.Q∧2*v.A+p≤v.U∧2*v.A+p≤v.V∧1≤v.A):R181 p v w:=by exact ⟨g.2.2.2.2.2.2,JZ p 1 9 [d,d,u,u,d,u,d,u,d,e] m⟩
abbrev R182(p:ℕ)(v w:CV):Prop:=1≤v.A∧w.B+2*v.A+p=v.V∧w.C=v.U∧w.D+v.U=2*v.A+p∧w.E=v.U∧w.F+2*v.A+p=v.Q∧w.H=v.R∧w.I+v.R=2*v.A+p∧w.K=v.R∧w.M=v.M
lemma dY{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧1+v.R≤2*v.A+p∧2*v.A+p≤v.Q∧1+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):R182 p v w:=by exact ⟨g.2.2.2.2.2.2,JZ p 1 9 [d,d,u,u,d,d,u,u,d,e] m⟩
lemma dZ{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧1+v.R≤2*v.A+p∧2*v.A+p≤v.R+v.Q∧1+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=2*v.A+p∧w.D+2*v.A+p=v.U∧w.E=v.Q∧w.F+v.Q=2*v.A+p∧w.H+2*v.A+p=v.R+v.Q∧w.I+v.R=2*v.A+p∧w.K=v.R∧w.M=v.M:=by exact JZ p 1 9 [d,d,u,d,u,u,d,u,d,e] m
lemma ea{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧1+v.R≤2*v.A+p∧2*v.A+p≤v.R+v.Q∧1+v.Q≤2*v.A+p∧2*v.A+p≤v.Q+v.U∧1+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.E+2*v.A+p=v.Q+v.U∧w.F+v.Q=2*v.A+p:=by exact JZ p 1 9 [d,d,u,d,u,d,u,u,d,e] m
lemma eb{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧1+v.R≤2*v.A+p∧2*v.A+p≤v.R+v.Q∧1+v.Q+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.E+v.Q+v.U=2*v.A+p∧w.F=v.U:=by exact JZ p 1 9 [d,d,u,d,d,u,u,u,d,e] m
lemma ec{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧1+v.R+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧2*v.A+p≤v.V∧1≤v.A):w.E=v.Q∧w.F=v.R:=by exact JZ p 1 9 [d,d,d,u,u,u,d,u,d,e] m
lemma ed{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧1+v.R+v.Q≤2*v.A+p∧2*v.A+p≤v.Q+v.U∧1+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.E+2*v.A+p=v.Q+v.U∧w.F=v.R:=by exact JZ p 1 9 [d,d,d,u,u,d,u,u,d,e] m
lemma ee{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧1+v.R+v.Q≤2*v.A+p∧2*v.A+p≤v.R+v.Q+v.U∧1+v.Q+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.E+v.Q+v.U=2*v.A+p∧w.F+2*v.A+p=v.R+v.Q+v.U:=by exact JZ p 1 9 [d,d,d,u,d,u,u,u,d,e] m
lemma ef{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧1+v.R+v.Q+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=v.U∧w.D=v.Q∧w.E=v.R∧w.F+v.R+v.Q+v.U=2*v.A+p∧w.H=v.U∧w.I=v.Q∧w.K=v.R:=by exact JZ p 1 9 [d,d,d,d,u,u,u,u,d,e] m
lemma eg{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧2*v.A+p≤v.R∧2*v.A+p≤v.Q∧1≤v.A+v.U+v.V∧v.U+v.V≤v.A+p∧v.A+v.V≤0):w.A+w.B+w.C+w.D=0:=by exact JZ p 1 9 [d,u,d,u,d,e] m
lemma eh{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧1≤2*v.A+p∧2*v.A+p≤v.R∧2*v.A+p≤v.Q∧1+v.A+p≤v.U+v.V∧v.A+v.V≤0):w.D+v.A+p=v.U+v.V∧w.E=2*v.A+p∧w.H=2*v.A+p∧w.K=2*v.A+p∧w.M=v.M∧w.A+w.B+w.C=0:=by exact JZ p 1 9 [d,u,d,u,d,u,e] m
lemma ei{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧2*v.A+p≤v.R∧2*v.A+p≤v.Q∧2*v.A+p≤v.U∧1≤v.A+v.V∧0=v.V):w.B+w.C=0:=by exact JZ p 1 9 [d,u,d,u,d,u,d,l,l,e] m
lemma ej{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧2*v.A+p≤v.R∧1≤v.A+v.U+v.V∧v.Q+v.U+v.V≤v.A+p∧v.A+v.V≤0):w.A+w.B+w.C+w.D+w.E=0:=by exact JZ p 1 9 [d,u,d,d,e] m
lemma ek{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧2*v.A+p≤v.R∧1+v.Q≤2*v.A+p∧1+v.A+p≤v.U+v.V∧v.A+v.V≤0):w.D+v.A+p=v.U+v.V∧w.E=v.Q∧w.F+v.Q=2*v.A+p∧w.K=2*v.A+p∧w.M=v.M∧w.A+w.B+w.C=0:=by exact JZ p 1 9 [d,u,d,d,u,u,e] m
lemma el{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧2*v.A+p≤v.R∧1+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧1≤v.A+v.V∧0=v.V):w.B+w.C=0:=by exact JZ p 1 9 [d,u,d,d,u,u,d,l,l,e] m
lemma em{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧1+v.R≤2*v.A+p∧2*v.A+p≤v.Q∧2*v.A+p≤v.U∧1≤v.A+v.V∧0=v.V):w.B+w.C=0:=by exact JZ p 1 9 [d,d,u,u,d,u,d,l,l,e] m
lemma en{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧1+v.R≤2*v.A+p∧2*v.A+p≤v.R+v.Q∧1+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧1≤v.A+v.V∧0=v.V):w.B+w.C=0:=by exact JZ p 1 9 [d,d,u,d,u,u,d,l,l,e] m
lemma eo{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧1+v.R+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧1≤v.A+v.V∧0=v.V):w.B+w.C=0:=by exact JZ p 1 9 [d,d,d,u,u,u,d,l,l,e] m
lemma ep{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧2*v.A+p≤v.R∧1≤v.A+v.Q+v.U+v.V∧v.Q+v.U+v.V≤v.A+p∧v.A+v.U+v.V≤0):w.A+w.B+w.C+w.D+w.E+w.F=0:=by exact JZ p 1 9 [d,u,d,e] m
lemma er{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧1≤2*v.A+p∧2*v.A+p≤v.R∧1+v.A+p≤v.Q+v.U+v.V∧v.A+v.U+v.V≤0):w.A+w.B+w.C+w.D+w.E=0:=by exact JZ p 1 9 [d,u,d,u,e] m
lemma es{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧2*v.A+p≤v.R∧2*v.A+p≤v.Q∧1≤v.A+v.U+v.V∧0=v.U∧0=v.V):w.B+w.C+w.D+w.E=0:=by exact JZ p 1 9 [d,u,d,u,d,l,l,l,l,e] m
lemma et{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧1+v.R≤2*v.A+p∧2*v.A+p≤v.Q∧1≤v.A+v.U+v.V∧0=v.U∧0=v.V):w.B+w.C+w.D+w.E=0:=by exact JZ p 1 9 [d,d,u,u,d,l,l,l,l,e] m
lemma eu{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧v.R+v.Q+v.U+v.V≤v.A+p∧v.A+v.Q+v.U+v.V≤0):w.A+w.B+w.C+w.D+w.E+w.F+w.H+w.I=0:=by exact JZ p 1 9 [d,e] m
lemma ev{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧1≤2*v.A+p∧1+v.A+p≤v.R+v.Q+v.U+v.V∧v.A+v.Q+v.U+v.V≤0):w.A+w.B+w.C+w.D+w.E+w.F+w.H=0:=by exact JZ p 1 9 [d,u,e] m
lemma ew{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.B∧1≤v.M∧2*v.A+p≤v.R∧1≤v.A+v.Q+v.U+v.V∧0=v.Q∧0=v.U∧0=v.V):w.B+w.C+w.D+w.E+w.F+w.H=0:=by exact JZ p 1 9 [d,u,d,l,l,l,l,l,l,e] m
lemma ex{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧v.D+v.E+v.F+v.H+v.I+v.K+v.M=0∧1+v.A+p≤v.R+v.Q+v.U+v.V∧2*v.A+p=1+v.R∧v.Q+v.U+v.V≤1+v.A+p):w.H+v.A+p=v.R+v.Q+v.U+v.V∧w.K=2*v.A+p+v.M∧w.A+w.B+w.C+w.D+w.E+w.F+w.I+w.M=0:=by exact JZ p 2 2 [l,u,l,e] m
lemma ey{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧v.D+v.E+v.F+v.H+v.I+v.K+v.M=0∧2*v.A+p=1+v.R∧2+v.A+p≤v.Q+v.U+v.V):w.F+1+v.A+p=v.Q+v.U+v.V∧w.A+w.B+w.C+w.D+w.E+w.I+w.M=0:=by exact JZ p 2 2 [l,u,l,u,e] m
lemma ez{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧v.D+v.E+v.F+v.H+v.I+v.K+v.M=0∧1+2*v.A+p≤v.Q∧1≤v.A+v.U+v.V):w.H=1+v.R∧w.K=1+v.R+v.M∧w.B+w.C+w.D+w.E+w.M=0:=by exact JZ p 2 2 [l,d,u,u,d,l,l,l,l,e] m
lemma eA{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧v.D+v.E+v.F+v.H+v.I+v.K+v.M=0∧v.R+v.Q+v.U+v.V≤v.A+p∧v.A+v.Q+v.U+v.V≤1):w.K=v.A+v.R+v.Q+v.U+v.V+v.M∧w.A+w.B+w.C+w.D+w.E+w.F+w.H+w.I+w.M=0:=by exact JZ p 2 2 [l,e] m
lemma eB{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧v.E+v.F+v.H+v.I+v.K+v.M=0∧1≤v.D∧0=v.R∧2*v.A+p=1+v.R∧v.R+v.U+v.V≤1+v.A+p):w.E=v.A+v.U+v.V∧w.K=2*v.A+p+v.M∧w.A+w.B+w.C+w.D+w.H+w.I+w.M=0:=by exact JZ p 2 3 [l,u,h,l,d,e] m
lemma eC{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧v.E+v.F+v.H+v.I+v.K+v.M=0∧0=v.R∧2*v.A+p=1+v.R∧2+v.A+p≤v.R+v.U+v.V):w.D+1+v.A+p=v.R+v.U+v.V∧w.E+v.R=1+2*v.A+p∧w.K=2*v.A+p+v.M∧w.A+w.B+w.C+w.H+w.I+w.M=0:=by exact JZ p 2 3 [l,u,h,l,d,u,e] m
lemma eD{p:ℕ}{v w:CV}(m:NS p v w)(g:v.E+v.F+v.H+v.I+v.K+v.M=0∧2*v.A+p≤v.R+v.Q∧0=v.R∧1+2*v.A+p≤v.R+v.U∧1≤v.A+v.V):w.E+v.R=1+2*v.A+p∧w.I+1+v.R=2*v.A+p∧w.K=1+v.R+v.M∧w.B+w.C+w.H+w.M=0:=by exact JZ p 2 3 [l,d,u,h,d,u,d,l,l,e] m
lemma eE{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧v.E+v.F+v.H+v.I+v.K+v.M=0∧1+v.R+v.Q≤2*v.A+p∧0=v.R∧1+2*v.A+p≤v.R+v.U∧1≤v.A+v.V):w.E=1+v.Q∧w.H+v.R+v.Q=2*v.A+p∧w.I+1=v.Q∧w.K=1+v.R+v.M∧w.B+w.C+w.F+w.M=0:=by exact JZ p 2 3 [l,d,d,u,h,u,d,l,l,e] m
lemma eF{p:ℕ}{v w:CV}(m:NS p v w)(g:v.E+v.F+v.H+v.I+v.K+v.M=0∧2*v.A+p≤v.R+v.Q∧0=v.R∧1≤v.A+v.V∧1=v.U):w.E=v.U∧w.I+1+v.R=2*v.A+p∧w.K=1+v.R+v.M∧w.B+w.C+w.D+w.H+w.M=0:=by exact JZ p 2 3 [l,d,u,h,d,d,l,l,l,e] m
lemma eG{p:ℕ}{v w:CV}(m:NS p v w)(g:v.E+v.F+v.H+v.I+v.K+v.M=0∧1+v.A+p≤v.R+v.Q+v.U+v.V∧0=v.R∧2*v.A+p=v.R+v.Q+v.U∧1+2*v.A+p=v.R+v.Q+2*v.U+2*v.V):w.H+v.R+v.Q=2*v.A+p∧w.K=1+v.R+v.M∧w.B+w.C+w.D+w.E+w.F+w.M=0:=by exact JZ p 2 3 [l,d,d,u,h,l,l,l,l,e] m
lemma eH{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧v.F+v.H+v.I+v.K+v.M=0∧1≤v.E∧0=v.R∧2*v.A+p=1+v.R∧2*v.A+p≤v.R+v.U∧v.R+v.V≤1+v.A+p):w.C=v.A+v.V∧w.D+2*v.A+p=v.R+v.U∧w.E+v.R=2*v.A+p∧w.K=2*v.A+p+v.M∧w.A+w.B+w.H+w.I+w.M=0:=by exact JZ p 2 4 [l,u,h,l,d,u,d,e] m
lemma eI{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧v.F+v.H+v.I+v.K+v.M=0∧0=v.R∧2*v.A+p=1+v.R∧2*v.A+p≤v.R+v.U∧2+v.A+p≤v.R+v.V):w.B+1+v.A+p=v.R+v.V:=by exact JZ p 2 4 [l,u,h,l,d,u,d,u,e] m
lemma eJ{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧v.F+v.H+v.I+v.K+v.M=0∧0=v.R∧2*v.A+p=1+v.R∧1+v.R+v.U≤2*v.A+p∧1+v.A+p≤v.R+v.U+v.V∧v.R+v.V≤1+v.A+p):w.C+v.A+p=v.R+v.U+v.V∧w.D+v.R+v.U=2*v.A+p∧w.E=v.U∧w.F+2*v.A+p=v.R+v.Q∧w.K=2*v.A+p+v.M∧w.A+w.B+w.H+w.I+w.M=0:=by exact JZ p 2 4 [l,u,h,l,d,d,u,e] m
lemma eK{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧v.F+v.H+v.I+v.K+v.M=0∧0=v.R∧2*v.A+p=1+v.R∧1+v.R+v.U≤2*v.A+p∧2+v.A+p≤v.R+v.V):w.B+1+v.A+p=v.R+v.V:=by exact JZ p 2 4 [l,u,h,l,d,d,u,u,e] m
lemma eL{p:ℕ}{v w:CV}(m:NS p v w)(g:v.F+v.H+v.I+v.K+v.M=0∧2*v.A+p≤v.R+v.Q∧0=v.R∧2*v.A+p≤v.R+v.U∧1+2*v.A+p≤v.R+v.V∧1≤v.A):w.C+v.R=1+2*v.A+p∧w.E+v.R=2*v.A+p∧w.I+1+v.R=2*v.A+p∧w.K=1+v.R+v.M:=by exact JZ p 2 4 [l,d,u,h,d,u,d,u,d,e] m
lemma eM{p:ℕ}{v w:CV}(m:NS p v w)(g:v.F+v.H+v.I+v.K+v.M=0∧2*v.A+p≤v.R+v.Q∧0=v.R∧1+v.R+v.U≤2*v.A+p∧1+2*v.A+p≤v.R+v.V∧1≤v.A):w.C=1+v.U∧w.D+v.R+v.U=2*v.A+p∧w.E=v.U∧w.F+2*v.A+p=v.R+v.Q∧w.I+1+v.R=2*v.A+p∧w.K=1+v.R+v.M∧w.H+w.M=0:=by exact JZ p 2 4 [l,d,u,h,d,d,u,u,d,e] m
lemma eN{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧v.F+v.H+v.I+v.K+v.M=0∧1+v.R+v.Q≤2*v.A+p∧0=v.R∧2*v.A+p≤v.R+v.U∧1+2*v.A+p≤v.R+v.V∧1≤v.A):w.C+v.R=1+2*v.A+p∧w.E=v.Q∧w.K=1+v.R+v.M∧w.F+w.M=0:=by exact JZ p 2 4 [l,d,d,u,h,u,d,u,d,e] m
lemma eO{p:ℕ}{v w:CV}(m:NS p v w)(g:v.F+v.H+v.I+v.K+v.M=0∧1+v.R+v.Q≤2*v.A+p∧2*v.A+p≤v.R+v.Q+v.U∧0=v.R∧1+v.R+v.U≤2*v.A+p∧1+2*v.A+p≤v.R+v.V∧1≤v.A):w.C=1+v.U∧w.D+v.R+v.U=2*v.A+p∧w.E+2*v.A+p=v.R+v.Q+v.U∧w.H+v.R+v.Q=2*v.A+p∧w.I+1=v.Q∧w.K=1+v.R+v.M∧w.F+w.M=0:=by exact JZ p 2 4 [l,d,d,u,h,d,u,u,d,e] m
lemma eP{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧v.F+v.H+v.I+v.K+v.M=0∧1+v.R+v.Q+v.U≤2*v.A+p∧0=v.R∧1+2*v.A+p≤v.R+v.V∧1≤v.A):w.C=1+v.U∧w.F+v.R+v.Q+v.U=2*v.A+p∧w.K=1+v.R+v.M∧w.E+w.M=0:=by exact JZ p 2 4 [l,d,d,d,u,h,u,u,d,e] m
lemma eQ{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧v.F+v.H+v.I+v.K+v.M=0∧1≤v.E∧0=v.R∧2*v.A+p=1+v.R∧v.R+v.U+v.V≤v.A+p):w.D=v.A+v.V∧w.K=2*v.A+p+v.M∧w.A+w.B+w.C+w.H+w.I+w.M=0:=by exact JZ p 2 4 [l,u,h,l,d,d,e] m
lemma eR{p:ℕ}{v w:CV}(m:NS p v w)(g:v.F+v.H+v.I+v.K+v.M=0∧2*v.A+p≤v.R+v.Q∧0=v.R∧2*v.A+p≤v.R+v.U∧1≤v.A∧1=v.V):w.C=v.V∧w.E+v.R=2*v.A+p∧w.I+1+v.R=2*v.A+p∧w.K=1+v.R+v.M:=by exact JZ p 2 4 [l,d,u,h,d,u,d,d,l,e] m
lemma eS{p:ℕ}{v w:CV}(m:NS p v w)(g:v.F+v.H+v.I+v.K+v.M=0∧2*v.A+p≤v.R+v.Q∧0=v.R∧1+v.A+p≤v.R+v.U+v.V∧2*v.A+p=v.R+v.U+v.V∧1+2*v.A+p=v.R+v.U+2*v.V):w.D+v.R+v.U=2*v.A+p∧w.E=v.U∧w.I+1+v.R=2*v.A+p∧w.K=1+v.R+v.M∧w.B+w.C+w.H+w.M=0:=by exact JZ p 2 4 [l,d,u,h,d,d,u,l,l,e] m
lemma eT{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧v.F+v.H+v.I+v.K+v.M=0∧1+v.R+v.Q≤2*v.A+p∧0=v.R∧2*v.A+p≤v.R+v.U∧1≤v.A∧1=v.V):w.C=v.V∧w.E=v.Q∧w.K=1+v.R+v.M∧w.B+w.F+w.M=0:=by exact JZ p 2 4 [l,d,d,u,h,u,d,d,l,e] m
lemma eU{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧v.F+v.H+v.I+v.K+v.M=0∧1+v.R+v.Q≤2*v.A+p∧0=v.R∧1+v.A+p≤v.R+v.U+v.V∧2*v.A+p=v.R+v.U+v.V∧1+2*v.A+p=v.R+v.U+2*v.V):w.D+v.R+v.U=2*v.A+p∧w.E+2*v.A+p=v.R+v.Q+v.U∧w.H+v.R+v.Q=2*v.A+p∧w.I+1=v.Q∧w.K=1+v.R+v.M∧w.B+w.C+w.F+w.M=0:=by exact JZ p 2 4 [l,d,d,u,h,d,u,l,l,e] m
lemma eV{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧v.I+v.K+v.M=0∧1≤v.H∧0=v.R∧2*v.A+p=1+v.R∧1+2*v.A+p≤v.R+v.U∧v.R+v.V≤v.A+p):w.C=1+v.A+v.V∧w.E+v.R=2*v.A+p∧w.F+2*v.A+p=v.R+v.Q∧w.K=2*v.A+p+v.M∧w.A+w.B+w.H+w.I+w.M=0:=by exact JZ p 2 6 [l,u,h,l,d,u,d,e] m
lemma eW{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧v.I+v.K+v.M=0∧1≤v.H∧0=v.R∧2*v.A+p=1+v.R∧1+2*v.A+p≤v.R+v.U∧1+v.A+p≤v.R+v.V):w.B+v.A+p=v.R+v.V:=by exact JZ p 2 6 [l,u,h,l,d,u,d,u,e] m
lemma eX{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧v.I+v.K+v.M=0∧1≤v.H∧0=v.R∧2*v.A+p=1+v.R∧v.R+v.U≤2*v.A+p∧1+v.A+p≤v.R+v.U+v.V∧v.R+v.V≤v.A+p):w.C+v.A+p=v.R+v.U+v.V∧w.D+v.R+v.U=1+2*v.A+p∧w.E+1=v.U∧w.F+2*v.A+p=v.R+v.Q∧w.K=2*v.A+p+v.M∧w.A+w.B+w.H+w.I+w.M=0:=by exact JZ p 2 6 [l,u,h,l,d,d,u,e] m
lemma eY{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧v.I+v.K+v.M=0∧1≤v.H∧0=v.R∧2*v.A+p=1+v.R∧v.R+v.U≤2*v.A+p∧1+v.A+p≤v.R+v.V):w.B+v.A+p=v.R+v.V:=by exact JZ p 2 6 [l,u,h,l,d,d,u,u,e] m
lemma eZ{p:ℕ}{v w:CV}(m:NS p v w)(g:v.I+v.K+v.M=0∧1≤v.H∧2*v.A+p≤v.R+v.Q∧0=v.R∧1+2*v.A+p≤v.R+v.U∧2*v.A+p≤v.R+v.V∧1≤v.A):w.C+v.R=1+2*v.A+p∧w.E+v.R=2*v.A+p∧w.I+1+v.R=2*v.A+p∧w.K=1+v.R+v.M:=by exact JZ p 2 6 [l,d,u,h,d,u,d,u,d,e] m
lemma f0{p:ℕ}{v w:CV}(m:NS p v w)(g:v.I+v.K+v.M=0∧1≤v.H∧2*v.A+p≤v.R+v.Q∧0=v.R∧v.R+v.U≤2*v.A+p∧2*v.A+p≤v.R+v.V∧1≤v.A):w.C=v.U∧w.D+v.R+v.U=1+2*v.A+p∧w.E+1=v.U∧w.F+2*v.A+p=v.R+v.Q∧w.I+1+v.R=2*v.A+p∧w.K=1+v.R+v.M∧w.H+w.M=0:=by exact JZ p 2 6 [l,d,u,h,d,d,u,u,d,e] m
lemma f1{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧v.I+v.K+v.M=0∧1≤v.H∧1+v.R+v.Q≤2*v.A+p∧0=v.R∧1+2*v.A+p≤v.R+v.U∧2*v.A+p≤v.R+v.V∧1≤v.A):w.C+v.R=1+2*v.A+p∧w.E=v.Q∧w.K=1+v.R+v.M∧w.F+w.M=0:=by exact JZ p 2 6 [l,d,d,u,h,u,d,u,d,e] m
lemma f2{p:ℕ}{v w:CV}(m:NS p v w)(g:v.I+v.K+v.M=0∧1≤v.H∧1+v.R+v.Q≤2*v.A+p∧1+2*v.A+p≤v.R+v.Q+v.U∧0=v.R∧v.R+v.U≤2*v.A+p∧2*v.A+p≤v.R+v.V∧1≤v.A):w.C=v.U∧w.D+v.R+v.U=1+2*v.A+p∧w.E+1+2*v.A+p=v.R+v.Q+v.U∧w.H+v.R+v.Q=2*v.A+p∧w.I+1=v.Q∧w.K=1+v.R+v.M∧w.F+w.M=0:=by exact JZ p 2 6 [l,d,d,u,h,d,u,u,d,e] m
lemma f3{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧v.I+v.K+v.M=0∧1≤v.H∧v.R+v.Q+v.U≤2*v.A+p∧0=v.R∧2*v.A+p≤v.R+v.V∧1≤v.A):w.C=v.U∧w.F+v.R+v.Q+v.U=1+2*v.A+p∧w.K=1+v.R+v.M∧w.E+w.M=0:=by exact JZ p 2 6 [l,d,d,d,u,h,u,u,d,e] m
lemma f4{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧v.I+v.K+v.M=0∧1≤v.H∧0=v.R∧2*v.A+p=1+v.R∧v.R+v.U+v.V≤v.A+p):w.D=1+v.A+v.V∧w.E+1=v.U∧w.F+2*v.A+p=v.R+v.Q∧w.K=2*v.A+p+v.M∧w.A+w.B+w.C+w.H+w.I+w.M=0:=by exact JZ p 2 6 [l,u,h,l,d,d,e] m
lemma f5{p:ℕ}{v w:CV}(m:NS p v w)(g:v.I+v.K+v.M=0∧1≤v.H∧2*v.A+p≤v.R+v.Q∧0=v.R∧1+2*v.A+p≤v.R+v.U∧1≤v.A∧0=v.V):w.C=1+v.V∧w.E+v.R=2*v.A+p∧w.I+1+v.R=2*v.A+p∧w.K=1+v.R+v.M:=by exact JZ p 2 6 [l,d,u,h,d,u,d,d,l,e] m
lemma f6{p:ℕ}{v w:CV}(m:NS p v w)(g:v.I+v.K+v.M=0∧1≤v.H∧2*v.A+p≤v.R+v.Q∧0=v.R∧1+v.A+p≤v.R+v.U+v.V∧2*v.A+p=v.R+v.U+v.V∧2*v.A+p=v.R+v.U+2*v.V):w.D+v.R+v.U=1+2*v.A+p∧w.E+1=v.U∧w.F+2*v.A+p=v.R+v.Q∧w.I+1+v.R=2*v.A+p∧w.K=1+v.R+v.M∧w.B+w.C+w.H+w.M=0:=by exact JZ p 2 6 [l,d,u,h,d,d,u,l,l,e] m
lemma f7{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧v.I+v.K+v.M=0∧1≤v.H∧1+v.R+v.Q≤2*v.A+p∧0=v.R∧1+2*v.A+p≤v.R+v.U∧1≤v.A∧0=v.V):w.C=1+v.V∧w.E=v.Q∧w.K=1+v.R+v.M∧w.B+w.F+w.M=0:=by exact JZ p 2 6 [l,d,d,u,h,u,d,d,l,e] m
lemma f8{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧v.I+v.K+v.M=0∧1≤v.H∧1+v.R+v.Q≤2*v.A+p∧0=v.R∧1+v.A+p≤v.R+v.U+v.V∧2*v.A+p=v.R+v.U+v.V∧2*v.A+p=v.R+v.U+2*v.V):w.D+v.R+v.U=1+2*v.A+p∧w.E+1+2*v.A+p=v.R+v.Q+v.U∧w.H+v.R+v.Q=2*v.A+p∧w.I+1=v.Q∧w.K=1+v.R+v.M∧w.B+w.C+w.F+w.M=0:=by exact JZ p 2 6 [l,d,d,u,h,d,u,l,l,e] m
lemma f9{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧1≤v.I∧0=v.M∧0=v.R∧2*v.A+p=1+v.R∧2*v.A+p≤v.R+v.U∧1≤v.A+v.V∧v.R+v.V≤v.A+p):w.C=v.A+v.V∧w.D+2*v.A+p=v.R+v.U∧w.E+v.R=1+2*v.A+p∧w.K=2*v.A+p+v.M∧w.A+w.B+w.H+w.I+w.M=0:=by exact JZ p 2 7 [l,u,h,l,d,u,d,e] m
lemma fa{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧1≤v.I∧0=v.M∧0=v.R∧2*v.A+p=1+v.R∧2*v.A+p≤v.R+v.U∧1+v.A+p≤v.R+v.V):w.B+v.A+p=v.R+v.V:=by exact JZ p 2 7 [l,u,h,l,d,u,d,u,e] m
lemma fb{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧1≤v.I∧0=v.M∧0=v.R∧2*v.A+p=1+v.R∧1≤v.A+v.V∧v.R+v.U+v.V≤v.A+p):w.D=v.A+v.V∧w.E=1+v.U∧w.F+1+2*v.A+p=v.R+v.Q∧w.K=2*v.A+p+v.M∧w.A+w.B+w.C+w.H+w.I+w.M=0:=by exact JZ p 2 7 [l,u,h,l,d,d,e] m
lemma fc{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧1≤v.I∧0=v.M∧0=v.R∧2*v.A+p=1+v.R∧1+v.A+p≤v.R+v.U+v.V∧0=v.U):w.B+v.A+p=v.R+v.U+v.V:=by exact JZ p 2 7 [l,u,h,l,d,d,u,h,e] m
lemma fd{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧1≤v.I∧0=v.M∧1+2*v.A+p≤v.R+v.Q∧0=v.R∧2*v.A+p≤v.R+v.U∧2*v.A+p≤v.R+v.V∧1≤v.A):w.B+2*v.A+p=v.R+v.V∧w.C+v.R=2*v.A+p∧w.D+2*v.A+p=v.R+v.U∧w.E+v.R=1+2*v.A+p∧w.F+1+2*v.A+p=v.R+v.Q∧w.I+1+v.R=2*v.A+p∧w.K=1+v.R+v.M∧w.H+w.M=0:=by exact JZ p 2 7 [l,d,u,h,d,u,d,u,d,e] m
lemma fe{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧1≤v.I∧0=v.M∧1+2*v.A+p≤v.R+v.Q∧0=v.R∧1+v.R+v.U≤2*v.A+p∧2*v.A+p≤v.R+v.V∧1≤v.A):w.B+2*v.A+p=v.R+v.V∧w.C=v.U∧w.D+v.R+v.U=2*v.A+p∧w.E=1+v.U∧w.F+1+2*v.A+p=v.R+v.Q∧w.I+1+v.R=2*v.A+p∧w.K=1+v.R+v.M∧w.H+w.M=0:=by exact JZ p 2 7 [l,d,u,h,d,d,u,u,d,e] m
lemma ff{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧1≤v.I∧0=v.M∧v.R+v.Q≤2*v.A+p∧0=v.R∧2*v.A+p≤v.R+v.U∧2*v.A+p≤v.R+v.V∧1≤v.A):w.C+v.R=2*v.A+p∧w.D+2*v.A+p=v.R+v.U∧w.E=v.Q∧w.H+v.R+v.Q=1+2*v.A+p∧w.I+2=v.Q∧w.K=1+v.R+v.M∧w.F+w.M=0:=by exact JZ p 2 7 [l,d,d,u,h,u,d,u,d,e] m
lemma fg{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧1≤v.I∧0=v.M∧v.R+v.Q≤2*v.A+p∧2*v.A+p≤v.R+v.Q+v.U∧0=v.R∧1+v.R+v.U≤2*v.A+p∧2*v.A+p≤v.R+v.V∧1≤v.A):w.C=v.U∧w.D+v.R+v.U=2*v.A+p∧w.E+2*v.A+p=v.R+v.Q+v.U∧w.H+v.R+v.Q=1+2*v.A+p∧w.I+2=v.Q∧w.K=1+v.R+v.M∧w.F+w.M=0:=by exact JZ p 2 7 [l,d,d,u,h,d,u,u,d,e] m
lemma fh{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧1≤v.I∧0=v.M∧1+v.R+v.Q+v.U≤2*v.A+p∧0=v.R∧2*v.A+p≤v.R+v.V∧1≤v.A):w.D=v.Q∧w.F+v.R+v.Q+v.U=2*v.A+p∧w.K=1+v.R+v.M∧w.E+w.M=0:=by exact JZ p 2 7 [l,d,d,d,u,h,u,u,d,e] m
lemma fi{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧1≤v.I∧0=v.M∧0=v.R∧2*v.A+p=1+v.R∧v.R+v.U+v.V≤v.A+p∧v.A+v.V≤0):w.E=1+v.A+v.U+v.V∧w.F+1+2*v.A+p=v.R+v.Q∧w.K=2*v.A+p+v.M∧w.A+w.B+w.C+w.D+w.H+w.I+w.M=0:=by exact JZ p 2 7 [l,u,h,l,d,e] m
lemma fj{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧1≤v.I∧0=v.M∧0=v.R∧2*v.A+p=1+v.R∧1+v.A+p≤v.R+v.U+v.V∧v.A+v.V≤0):w.D+v.A+p=v.R+v.U+v.V∧w.E+v.R=1+2*v.A+p∧w.K=2*v.A+p+v.M∧w.A+w.B+w.C+w.H+w.I+w.M=0:=by exact JZ p 2 7 [l,u,h,l,d,u,e] m
lemma fk{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧1≤v.I∧0=v.M∧1+2*v.A+p≤v.R+v.Q∧0=v.R∧2*v.A+p≤v.R+v.U∧1≤v.A+v.V∧0=v.V):w.D+2*v.A+p=v.R+v.U∧w.E+v.R=1+2*v.A+p∧w.I+1+v.R=2*v.A+p∧w.K=1+v.R+v.M∧w.B+w.C+w.H+w.M=0:=by exact JZ p 2 7 [l,d,u,h,d,u,d,l,l,e] m
lemma fl{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧1≤v.I∧0=v.M∧v.R+v.Q≤2*v.A+p∧0=v.R∧2*v.A+p≤v.R+v.U∧1≤v.A+v.V∧0=v.V):w.D+2*v.A+p=v.R+v.U∧w.E=v.Q∧w.H+v.R+v.Q=1+2*v.A+p∧w.I+2=v.Q∧w.K=1+v.R+v.M∧w.B+w.C+w.F+w.M=0:=by exact JZ p 2 7 [l,d,d,u,h,u,d,l,l,e] m
lemma fm{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧1≤v.I∧0=v.M∧1+2*v.A+p≤v.R+v.Q∧0=v.R∧1≤v.A+v.V∧0=v.V∧0=v.U):w.E=1+v.U∧w.I+1+v.R=2*v.A+p∧w.K=1+v.R+v.M∧w.B+w.C+w.D+w.H+w.M=0:=by exact JZ p 2 7 [l,d,u,h,d,d,l,l,l,e] m
lemma fn{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.C∧1≤v.I∧0=v.M∧1+v.A+p≤v.R+v.Q+v.U+v.V∧0=v.R∧2*v.A+p=v.R+v.Q+v.U∧2*v.A+p=v.R+v.Q+2*v.U+2*v.V):w.H+v.R+v.Q=1+2*v.A+p∧w.K=1+v.R+v.M∧w.B+w.C+w.D+w.E+w.F+w.M=0:=by exact JZ p 2 7 [l,d,d,u,h,l,l,l,l,e] m
lemma fo{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧0=v.M∧2*v.A+p≤v.R∧2*v.A+p≤v.Q∧2*v.A+p≤v.U∧1≤v.A+v.V∧v.V≤v.A+p∧v.A≤0):w.C=v.A+v.V∧w.D+2*v.A+p=v.U∧w.E=2*v.A+p∧w.F+2*v.A+p=v.Q∧w.H=2*v.A+p∧w.I+2*v.A+p=v.R∧w.K=2*v.A+p+v.M∧w.A+w.B+w.M=0:=by exact JZ p 2 8 [l,u,d,u,d,u,d,e] m
lemma fp{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧0=v.M∧2*v.A+p≤v.R∧1≤2*v.A+p∧2*v.A+p≤v.Q∧2*v.A+p≤v.U∧1+v.A+p≤v.V∧v.A≤0):w.B+v.A+p=v.V∧w.C=2*v.A+p∧w.D+2*v.A+p=v.U∧w.E=2*v.A+p∧w.F+2*v.A+p=v.Q∧w.H=2*v.A+p∧w.I+2*v.A+p=v.R∧w.K=2*v.A+p+v.M∧w.A+w.M=0:=by exact JZ p 2 8 [l,u,d,u,d,u,d,u,e] m
lemma fq{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧0=v.M∧2*v.A+p≤v.R∧2*v.A+p≤v.Q∧2*v.A+p≤v.U∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=2*v.A+p∧w.D+2*v.A+p=v.U∧w.E=2*v.A+p∧w.F+2*v.A+p=v.Q∧w.H=2*v.A+p∧w.I+2*v.A+p=v.R∧w.K=2*v.A+p+v.M∧w.M=0:=by exact JZ p 2 8 [l,u,d,u,d,u,d,u,d,e] m
lemma fr{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧0=v.M∧2*v.A+p≤v.R∧2*v.A+p≤v.Q∧1≤v.A+v.V∧v.U+v.V≤v.A+p∧v.A≤0):w.D=v.A+v.V∧w.E=v.U∧w.F+2*v.A+p=v.Q∧w.H=2*v.A+p∧w.I+2*v.A+p=v.R∧w.K=2*v.A+p+v.M∧w.A+w.B+w.C+w.M=0:=by exact JZ p 2 8 [l,u,d,u,d,d,e] m
lemma fs{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧0=v.M∧2*v.A+p≤v.R∧2*v.A+p≤v.Q∧1+v.U≤2*v.A+p∧1+v.A+p≤v.V∧v.A≤0):w.B+v.A+p=v.V∧w.C=v.U∧w.D+v.U=2*v.A+p∧w.E=v.U∧w.F+2*v.A+p=v.Q∧w.H=2*v.A+p∧w.I+2*v.A+p=v.R∧w.K=2*v.A+p+v.M∧w.A+w.M=0:=by exact JZ p 2 8 [l,u,d,u,d,d,u,u,e] m
lemma ft{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧0=v.M∧2*v.A+p≤v.R∧2*v.A+p≤v.Q∧1+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=v.U∧w.D+v.U=2*v.A+p∧w.E=v.U∧w.F+2*v.A+p=v.Q∧w.H=2*v.A+p∧w.I+2*v.A+p=v.R∧w.K=2*v.A+p+v.M∧w.M=0:=by exact JZ p 2 8 [l,u,d,u,d,d,u,u,d,e] m
lemma fu{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧0=v.M∧2*v.A+p≤v.R∧1+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=2*v.A+p∧w.D+2*v.A+p=v.U∧w.E=v.Q∧w.F+v.Q=2*v.A+p∧w.H=v.Q∧w.I+2*v.A+p=v.R∧w.K=2*v.A+p+v.M∧w.M=0:=by exact JZ p 2 8 [l,u,d,d,u,u,d,u,d,e] m
lemma fv{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧0=v.M∧2*v.A+p≤v.R∧1+v.Q≤2*v.A+p∧2*v.A+p≤v.Q+v.U∧1+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=v.U∧w.E+2*v.A+p=v.Q+v.U∧w.F+v.Q=2*v.A+p∧w.K=2*v.A+p+v.M∧w.M=0:=by exact JZ p 2 8 [l,u,d,d,u,d,u,u,d,e] m
lemma fw{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧0=v.M∧2*v.A+p≤v.R∧1+v.Q+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=v.U∧w.D=v.Q∧w.E+v.Q+v.U=2*v.A+p∧w.F=v.U∧w.K=2*v.A+p+v.M∧w.M=0:=by exact JZ p 2 8 [l,u,d,d,d,u,u,u,d,e] m
abbrev R268(p:ℕ)(v w:CV):Prop:=v.B=0∧1+v.R≤2*v.A+p∧2*v.A+p≤v.U∧1≤v.A∧w.B+2*v.A+p=v.V∧w.C=2*v.A+p∧w.D+2*v.A+p=v.U∧w.E=2*v.A+p∧w.F+2*v.A+p=v.Q∧w.H=v.R∧w.I+v.R=2*v.A+p∧w.K=v.R+v.M∧w.M=0
lemma fx{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.K∧0=v.M∧1+v.R≤2*v.A+p∧2*v.A+p≤v.Q∧2*v.A+p≤v.U∧2*v.A+p≤v.V∧1≤v.A):R268 p v w:=by exact ⟨g.1,g.2.2.2.2.1,g.2.2.2.2.2.2.1,g.2.2.2.2.2.2.2.2,JZ p 2 8 [l,d,u,u,d,u,d,u,d,e] m⟩
abbrev R269(p:ℕ)(v w:CV):Prop:=v.B=0∧0=v.M∧1+v.R≤2*v.A+p∧1+v.U≤2*v.A+p∧1≤v.A∧w.B+2*v.A+p=v.V∧w.C=v.U∧w.D+v.U=2*v.A+p∧w.E=v.U∧w.F+2*v.A+p=v.Q∧w.H=v.R∧w.I+v.R=2*v.A+p∧w.K=v.R+v.M∧w.M=0
lemma fy{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.K∧0=v.M∧1+v.R≤2*v.A+p∧2*v.A+p≤v.Q∧1+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):R269 p v w:=by exact ⟨g.1,g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.2.1,g.2.2.2.2.2.2.2.2,JZ p 2 8 [l,d,u,u,d,d,u,u,d,e] m⟩
lemma fz{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧0=v.M∧1+v.R≤2*v.A+p∧2*v.A+p≤v.R+v.Q∧1+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=2*v.A+p∧w.D+2*v.A+p=v.U∧w.E=v.Q∧w.F+v.Q=2*v.A+p∧w.H+2*v.A+p=v.R+v.Q∧w.I+v.R=2*v.A+p∧w.K=v.R+v.M∧w.M=0:=by exact JZ p 2 8 [l,d,u,d,u,u,d,u,d,e] m
lemma fA{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧0=v.M∧1+v.R≤2*v.A+p∧2*v.A+p≤v.R+v.Q∧1+v.Q≤2*v.A+p∧2*v.A+p≤v.Q+v.U∧1+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.C=v.U∧w.E+2*v.A+p=v.Q+v.U∧w.F+v.Q=2*v.A+p∧w.K=v.R+v.M:=by exact JZ p 2 8 [l,d,u,d,u,d,u,u,d,e] m
lemma fB{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧0=v.M∧1+v.R≤2*v.A+p∧2*v.A+p≤v.R+v.Q∧1+v.Q+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=v.U∧w.D=v.Q∧w.E+v.Q+v.U=2*v.A+p∧w.F=v.U∧w.K=v.R+v.M∧w.M=0:=by exact JZ p 2 8 [l,d,u,d,d,u,u,u,d,e] m
lemma fC{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.K∧0=v.M∧1+v.R+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧2*v.A+p≤v.V∧1≤v.A):w.C=2*v.A+p∧w.E=v.Q∧w.F=v.R∧w.K=v.R+v.M:=by exact JZ p 2 8 [l,d,d,u,u,u,d,u,d,e] m
lemma fD{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.K∧0=v.M∧1+v.R+v.Q≤2*v.A+p∧2*v.A+p≤v.Q+v.U∧1+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.C=v.U∧w.E+2*v.A+p=v.Q+v.U∧w.F=v.R∧w.K=v.R+v.M:=by exact JZ p 2 8 [l,d,d,u,u,d,u,u,d,e] m
lemma fE{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧0=v.M∧1+v.R+v.Q≤2*v.A+p∧2*v.A+p≤v.R+v.Q+v.U∧1+v.Q+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.C=v.U∧w.E+v.Q+v.U=2*v.A+p∧w.F+2*v.A+p=v.R+v.Q+v.U∧w.K=v.R+v.M:=by exact JZ p 2 8 [l,d,d,u,d,u,u,u,d,e] m
lemma fF{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.K∧0=v.M∧1+v.R+v.Q+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.D=v.Q∧w.E=v.R∧w.F+v.R+v.Q+v.U=2*v.A+p∧w.K=v.R+v.M:=by exact JZ p 2 8 [l,d,d,d,u,u,u,u,d,e] m
lemma fG{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧0=v.M∧2*v.A+p≤v.R∧2*v.A+p≤v.Q∧1≤v.A+v.U+v.V∧v.U+v.V≤v.A+p∧v.A+v.V≤0):w.E=v.A+v.U+v.V∧w.F+2*v.A+p=v.Q∧w.H=2*v.A+p∧w.I+2*v.A+p=v.R∧w.K=2*v.A+p+v.M∧w.A+w.B+w.C+w.D+w.M=0:=by exact JZ p 2 8 [l,u,d,u,d,e] m
lemma fH{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧0=v.M∧2*v.A+p≤v.R∧1≤2*v.A+p∧2*v.A+p≤v.Q∧1+v.A+p≤v.U+v.V∧v.A+v.V≤0):w.D+v.A+p=v.U+v.V∧w.E=2*v.A+p∧w.F+2*v.A+p=v.Q∧w.H=2*v.A+p∧w.I+2*v.A+p=v.R∧w.K=2*v.A+p+v.M∧w.A+w.B+w.C+w.M=0:=by exact JZ p 2 8 [l,u,d,u,d,u,e] m
lemma fI{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧0=v.M∧2*v.A+p≤v.R∧2*v.A+p≤v.Q∧2*v.A+p≤v.U∧1≤v.A+v.V∧0=v.V):w.D+2*v.A+p=v.U∧w.E=2*v.A+p∧w.F+2*v.A+p=v.Q∧w.H=2*v.A+p∧w.I+2*v.A+p=v.R∧w.K=2*v.A+p+v.M∧w.B+w.C+w.M=0:=by exact JZ p 2 8 [l,u,d,u,d,u,d,l,l,e] m
abbrev R280(p:ℕ)(v w:CV):Prop:=1≤v.C∧1+v.Q≤2*v.A+p∧1≤v.A+v.V∧0=v.V∧w.D+2*v.A+p=v.U∧w.E=v.Q∧w.F+v.Q=2*v.A+p∧w.H=v.Q∧w.I+2*v.A+p=v.R∧w.K=2*v.A+p+v.M∧w.B+w.C+w.M=0
lemma fJ{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧0=v.M∧2*v.A+p≤v.R∧1+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧1≤v.A+v.V∧0=v.V):R280 p v w:=by exact ⟨g.2.1,g.2.2.2.2.1,g.2.2.2.2.2.2.1,g.2.2.2.2.2.2.2,JZ p 2 8 [l,u,d,d,u,u,d,l,l,e] m⟩
lemma fK{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.K∧0=v.M∧1+v.R≤2*v.A+p∧2*v.A+p≤v.Q∧2*v.A+p≤v.U∧1≤v.A+v.V∧0=v.V):w.D+2*v.A+p=v.U∧w.E=2*v.A+p∧w.F+2*v.A+p=v.Q∧w.H=v.R∧w.I+v.R=2*v.A+p∧w.K=v.R+v.M∧w.B+w.C+w.M=0:=by exact JZ p 2 8 [l,d,u,u,d,u,d,l,l,e] m
lemma fL{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧0=v.M∧1+v.R≤2*v.A+p∧2*v.A+p≤v.R+v.Q∧1+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧1≤v.A+v.V∧0=v.V):w.D+2*v.A+p=v.U∧w.E=v.Q∧w.F+v.Q=2*v.A+p∧w.H+2*v.A+p=v.R+v.Q∧w.I+v.R=2*v.A+p∧w.K=v.R+v.M∧w.B+w.C+w.M=0:=by exact JZ p 2 8 [l,d,u,d,u,u,d,l,l,e] m
lemma fM{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.K∧0=v.M∧1+v.R+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧1≤v.A+v.V∧0=v.V):w.D+2*v.A+p=v.U∧w.E=v.Q∧w.F=v.R∧w.K=v.R+v.M∧w.B+w.C+w.M=0:=by exact JZ p 2 8 [l,d,d,u,u,u,d,l,l,e] m
lemma fN{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧0=v.M∧2*v.A+p≤v.R∧v.Q+v.U+v.V≤v.A+p∧v.A+v.U+v.V≤0):w.H=v.A+v.Q+v.U+v.V∧w.K=2*v.A+p+v.M∧w.A+w.B+w.C+w.D+w.E+w.F+w.M=0:=by exact JZ p 2 8 [l,u,d,e] m
lemma fO{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧0=v.M∧2*v.A+p≤v.R∧1≤2*v.A+p∧1+v.A+p≤v.Q+v.U+v.V∧v.A+v.U+v.V≤0):w.F+v.A+p=v.Q+v.U+v.V∧w.A+w.B+w.C+w.D+w.E+w.M=0:=by exact JZ p 2 8 [l,u,d,u,e] m
lemma fP{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧0=v.M∧2*v.A+p≤v.R∧2*v.A+p≤v.Q∧1≤v.A+v.U+v.V∧0=v.U∧0=v.V):w.H=2*v.A+p∧w.K=2*v.A+p+v.M∧w.B+w.C+w.D+w.E+w.M=0:=by exact JZ p 2 8 [l,u,d,u,d,l,l,l,l,e] m
lemma fQ{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.K∧0=v.M∧1+v.R≤2*v.A+p∧2*v.A+p≤v.Q∧1≤v.A+v.U+v.V∧0=v.U∧0=v.V):w.H=v.R∧w.K=v.R+v.M∧w.B+w.C+w.D+w.E+w.M=0:=by exact JZ p 2 8 [l,d,u,u,d,l,l,l,l,e] m
abbrev R288(p:ℕ)(v w:CV):Prop:=1≤v.C∧1≤v.M∧2*v.A+p=1∧2*v.A+p≤v.U∧1≤v.A+v.V∧v.V≤v.A+p∧w.C=v.A+v.V∧w.D+2*v.A+p=v.U∧w.E=2*v.A+p∧w.F+2*v.A+p=v.Q∧w.I=v.R∧w.K=1+2*v.A+p∧w.M+1=v.M∧w.A+w.B+w.H=0
lemma fR{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.M∧2*v.A+p=1∧2*v.A+p≤v.U∧1≤v.A+v.V∧v.V≤v.A+p):R288 p v w:=by exact ⟨g.2.1,g.2.2.1,g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.1,g.2.2.2.2.2.2,JZ p 2 9 [d,u,u,l,d,u,d,e] m⟩
abbrev R289(p:ℕ)(v w:CV):Prop:=1≤v.C∧1≤v.M∧2*v.A+p=1∧2*v.A+p≤v.U∧1+v.A+p≤v.V∧w.B+v.A+p=v.V∧w.C=2*v.A+p∧w.D+2*v.A+p=v.U∧w.E=2*v.A+p∧w.F+2*v.A+p=v.Q∧w.I=v.R∧w.K=1+2*v.A+p∧w.M+1=v.M∧w.A+w.H=0
lemma fS{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.M∧2*v.A+p=1∧2*v.A+p≤v.U∧1+v.A+p≤v.V):R289 p v w:=by exact ⟨g.2.1,g.2.2.1,g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2,JZ p 2 9 [d,u,u,l,d,u,d,u,e] m⟩
abbrev R290(p:ℕ)(v w:CV):Prop:=2*v.A+p=1∧1≤v.A+v.V∧v.U+v.V≤v.A+p∧w.D=v.A+v.V∧w.K=1+2*v.A+p∧w.M+1=v.M∧w.A+w.B+w.C+w.H=0
lemma fT{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.M∧2*v.A+p=1∧1≤v.A+v.V∧v.U+v.V≤v.A+p):R290 p v w:=by exact ⟨g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2,JZ p 2 9 [d,u,u,l,d,d,e] m⟩
abbrev R291(p:ℕ)(v w:CV):Prop:=2*v.A+p=1∧1+v.A+p≤v.U+v.V∧0=v.U∧w.B+v.A+p=v.U+v.V∧w.D+v.U=2*v.A+p∧w.I=v.R∧w.K=1+2*v.A+p∧w.M+1=v.M∧w.A+w.C+w.H=0
lemma fU{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.M∧2*v.A+p=1∧1+v.A+p≤v.U+v.V∧0=v.U):R291 p v w:=by exact ⟨g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2,JZ p 2 9 [d,u,u,l,d,d,u,h,e] m⟩
abbrev R292(p:ℕ)(v w:CV):Prop:=1≤v.C∧1≤v.M∧2*v.A+p≤1+v.R∧2*v.A+p≤v.Q∧2*v.A+p≤v.U∧2*v.A+p≤v.V∧1≤v.A∧w.B+2*v.A+p=v.V∧w.C=2*v.A+p∧w.D+2*v.A+p=v.U∧w.E=2*v.A+p∧w.F+2*v.A+p=v.Q∧w.H+1=2*v.A+p∧w.I+2*v.A+p=1+v.R∧w.K=1+2*v.A+p∧w.M+1=v.M
lemma fV{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.M∧2*v.A+p≤1+v.R∧2*v.A+p≤v.Q∧2*v.A+p≤v.U∧2*v.A+p≤v.V∧1≤v.A):R292 p v w:=by exact ⟨g.2.1,g.2.2.1,g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.1,g.2.2.2.2.2.2.1,g.2.2.2.2.2.2.2,JZ p 2 9 [d,u,d,u,d,u,d,u,d,e] m⟩
abbrev R293(p:ℕ)(v w:CV):Prop:=1+v.U≤2*v.A+p∧1≤v.A∧w.B+2*v.A+p=v.V∧w.C=v.U∧w.D+v.U=2*v.A+p∧w.E=v.U∧w.F+2*v.A+p=v.Q∧w.H+1=2*v.A+p∧w.I+2*v.A+p=1+v.R∧w.K=1+2*v.A+p∧w.M+1=v.M
lemma fW{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.M∧2*v.A+p≤1+v.R∧2*v.A+p≤v.Q∧1+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):R293 p v w:=by exact ⟨g.2.2.2.2.2.1,g.2.2.2.2.2.2.2,JZ p 2 9 [d,u,d,u,d,d,u,u,d,e] m⟩
abbrev R294(p:ℕ)(v w:CV):Prop:=1≤v.C∧1+v.Q≤2*v.A+p∧1≤v.A∧w.B+2*v.A+p=v.V∧w.C=2*v.A+p∧w.D+2*v.A+p=v.U∧w.E=v.Q∧w.F+v.Q=2*v.A+p∧w.H+1=v.Q∧w.I+2*v.A+p=1+v.R∧w.K=1+2*v.A+p∧w.M+1=v.M
lemma fX{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.M∧2*v.A+p≤1+v.R∧1+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧2*v.A+p≤v.V∧1≤v.A):R294 p v w:=by exact ⟨g.2.1,g.2.2.2.2.1,g.2.2.2.2.2.2.2,JZ p 2 9 [d,u,d,d,u,u,d,u,d,e] m⟩
lemma fY{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.M∧2*v.A+p≤1+v.R∧1+v.Q≤2*v.A+p∧2*v.A+p≤v.Q+v.U∧1+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.C=v.U∧w.E+2*v.A+p=v.Q+v.U∧w.F+v.Q=2*v.A+p∧w.K=1+2*v.A+p∧w.M+1=v.M:=by exact JZ p 2 9 [d,u,d,d,u,d,u,u,d,e] m
lemma fZ{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.M∧2*v.A+p≤1+v.R∧1+v.Q+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.C=v.U∧w.D=v.Q∧w.E+v.Q+v.U=2*v.A+p∧w.F=v.U∧w.K=1+2*v.A+p∧w.M+1=v.M:=by exact JZ p 2 9 [d,u,d,d,d,u,u,u,d,e] m
abbrev R297(p:ℕ)(v w:CV):Prop:=2+v.R≤2*v.A+p∧1≤v.A∧w.B+2*v.A+p=v.V∧w.C=2*v.A+p∧w.D+2*v.A+p=v.U∧w.E=2*v.A+p∧w.F+2*v.A+p=v.Q∧w.H=v.R∧w.I+1+v.R=2*v.A+p∧w.K=2+v.R∧w.M+1=v.M
lemma i0{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.M∧2+v.R≤2*v.A+p∧2*v.A+p≤v.Q∧2*v.A+p≤v.U∧2*v.A+p≤v.V∧1≤v.A):R297 p v w:=by exact ⟨g.2.2.2.1,g.2.2.2.2.2.2.2,JZ p 2 9 [d,d,u,u,d,u,d,u,d,e] m⟩
abbrev R298(p:ℕ)(v w:CV):Prop:=2+v.R≤2*v.A+p∧1+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A∧w.B+2*v.A+p=v.V∧w.C=v.U∧w.D+v.U=2*v.A+p∧w.E=v.U∧w.F+2*v.A+p=v.Q∧w.H=v.R∧w.I+1+v.R=2*v.A+p∧w.K=2+v.R∧w.M+1=v.M
lemma i1{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.M∧2+v.R≤2*v.A+p∧2*v.A+p≤v.Q∧1+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):R298 p v w:=by exact ⟨g.2.2.2.1,g.2.2.2.2.2.1,g.2.2.2.2.2.2.1,g.2.2.2.2.2.2.2,JZ p 2 9 [d,d,u,u,d,d,u,u,d,e] m⟩
abbrev R299(p:ℕ)(v w:CV):Prop:=2+v.R≤2*v.A+p∧2*v.A+p≤v.R+v.Q∧1+v.Q≤2*v.A+p∧w.B+2*v.A+p=v.V∧w.C=2*v.A+p∧w.D+2*v.A+p=v.U∧w.E=v.Q∧w.F+v.Q=2*v.A+p∧w.H+2*v.A+p=v.R+v.Q∧w.I+1+v.R=2*v.A+p∧w.K=2+v.R∧w.M+1=v.M
lemma i2{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.M∧2+v.R≤2*v.A+p∧2*v.A+p≤v.R+v.Q∧1+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧2*v.A+p≤v.V∧1≤v.A):R299 p v w:=by exact ⟨g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.1,JZ p 2 9 [d,d,u,d,u,u,d,u,d,e] m⟩
lemma i3{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.M∧2+v.R≤2*v.A+p∧2*v.A+p≤v.R+v.Q∧1+v.Q≤2*v.A+p∧2*v.A+p≤v.Q+v.U∧1+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.C=v.U∧w.E+2*v.A+p=v.Q+v.U∧w.F+v.Q=2*v.A+p∧w.K=2+v.R∧w.M+1=v.M:=by exact JZ p 2 9 [d,d,u,d,u,d,u,u,d,e] m
lemma i4{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.M∧2+v.R≤2*v.A+p∧2*v.A+p≤v.R+v.Q∧1+v.Q+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.D=v.Q∧w.E+v.Q+v.U=2*v.A+p∧w.F=v.U∧w.K=2+v.R∧w.M+1=v.M:=by exact JZ p 2 9 [d,d,u,d,d,u,u,u,d,e] m
lemma i5{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.M∧1+v.R+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧2*v.A+p≤v.V∧1≤v.A):w.C=2*v.A+p∧w.E=v.Q∧w.F=v.R∧w.K=2+v.R∧w.M+1=v.M:=by exact JZ p 2 9 [d,d,d,u,u,u,d,u,d,e] m
lemma i6{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.M∧1+v.R+v.Q≤2*v.A+p∧2*v.A+p≤v.Q+v.U∧1+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=v.U∧w.D+v.U=2*v.A+p∧w.E+2*v.A+p=v.Q+v.U∧w.F=v.R∧w.H+v.R+v.Q=2*v.A+p∧w.I+1=v.Q∧w.K=2+v.R∧w.M+1=v.M:=by exact JZ p 2 9 [d,d,d,u,u,d,u,u,d,e] m
lemma i7{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.M∧1+v.R+v.Q≤2*v.A+p∧2*v.A+p≤v.R+v.Q+v.U∧1+v.Q+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.C=v.U∧w.E+v.Q+v.U=2*v.A+p∧w.F+2*v.A+p=v.R+v.Q+v.U∧w.K=2+v.R∧w.M+1=v.M:=by exact JZ p 2 9 [d,d,d,u,d,u,u,u,d,e] m
lemma i8{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.M∧1+v.R+v.Q+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.C=v.U∧w.D=v.Q∧w.E=v.R∧w.F+v.R+v.Q+v.U=2*v.A+p∧w.K=2+v.R∧w.M+1=v.M:=by exact JZ p 2 9 [d,d,d,d,u,u,u,u,d,e] m
lemma i9{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.M∧2*v.A+p=1∧1≤v.A+v.U+v.V∧v.U+v.V≤v.A+p∧v.A+v.V≤0):w.E=v.A+v.U+v.V∧w.K=1+2*v.A+p∧w.M+1=v.M∧w.A+w.B+w.C+w.D+w.H=0:=by exact JZ p 2 9 [d,u,u,l,d,e] m
lemma ia{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.M∧2*v.A+p=1∧1+v.A+p≤v.U+v.V∧v.A+v.V≤0):w.D+v.A+p=v.U+v.V∧w.E=2*v.A+p∧w.K=1+2*v.A+p∧w.M+1=v.M∧w.A+w.B+w.C+w.H=0:=by exact JZ p 2 9 [d,u,u,l,d,u,e] m
abbrev R308(p:ℕ)(v w:CV):Prop:=1≤v.A+v.V∧0=v.V∧w.E=2*v.A+p∧w.H+1=2*v.A+p∧w.K=1+2*v.A+p∧w.M+1=v.M∧w.B+w.C=0
lemma ib{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.M∧2*v.A+p≤1+v.R∧2*v.A+p≤v.Q∧2*v.A+p≤v.U∧1≤v.A+v.V∧0=v.V):R308 p v w:=by exact ⟨g.2.2.2.2.2.2.1,g.2.2.2.2.2.2.2,JZ p 2 9 [d,u,d,u,d,u,d,l,l,e] m⟩
abbrev R309(p:ℕ)(v w:CV):Prop:=1≤v.C∧1+v.Q≤2*v.A+p∧1≤v.A+v.V∧0=v.V∧w.E=v.Q∧w.F+v.Q=2*v.A+p∧w.H+1=v.Q∧w.K=1+2*v.A+p∧w.M+1=v.M∧w.B+w.C=0
lemma ic{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.M∧2*v.A+p≤1+v.R∧1+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧1≤v.A+v.V∧0=v.V):R309 p v w:=by exact ⟨g.2.1,g.2.2.2.2.1,g.2.2.2.2.2.2.1,g.2.2.2.2.2.2.2,JZ p 2 9 [d,u,d,d,u,u,d,l,l,e] m⟩
abbrev R310(p:ℕ)(v w:CV):Prop:=2+v.R≤2*v.A+p∧1≤v.A+v.V∧0=v.V∧w.E=2*v.A+p∧w.H=v.R∧w.I+1+v.R=2*v.A+p∧w.K=2+v.R∧w.M+1=v.M∧w.B+w.C=0
lemma id{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.M∧2+v.R≤2*v.A+p∧2*v.A+p≤v.Q∧2*v.A+p≤v.U∧1≤v.A+v.V∧0=v.V):R310 p v w:=by exact ⟨g.2.2.2.1,g.2.2.2.2.2.2.1,g.2.2.2.2.2.2.2,JZ p 2 9 [d,d,u,u,d,u,d,l,l,e] m⟩
lemma ie{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.M∧2+v.R≤2*v.A+p∧2*v.A+p≤v.R+v.Q∧1+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧1≤v.A+v.V∧0=v.V):w.E=v.Q∧w.F+v.Q=2*v.A+p∧w.H+2*v.A+p=v.R+v.Q∧w.I+1+v.R=2*v.A+p∧w.K=2+v.R∧w.M+1=v.M∧w.B+w.C=0:=by exact JZ p 2 9 [d,d,u,d,u,u,d,l,l,e] m
lemma ig{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.M∧1+v.R+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧1≤v.A+v.V∧0=v.V):w.E=v.Q∧w.F=v.R∧w.K=2+v.R∧w.M+1=v.M∧w.B+w.C=0:=by exact JZ p 2 9 [d,d,d,u,u,u,d,l,l,e] m
lemma ii{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.M∧v.R+v.Q+v.U+v.V≤v.A+p∧v.A+v.Q+v.U+v.V≤1):w.K=1+v.A+v.R+v.Q+v.U+v.V∧w.M+1=v.M∧w.A+w.B+w.C+w.D+w.E+w.F+w.H+w.I=0:=by exact JZ p 2 9 [d,e] m
lemma ij{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.M∧1+v.A+p≤v.R+v.Q+v.U+v.V∧v.Q+v.U+v.V≤v.A+p∧v.A+v.Q+v.U+v.V≤1):w.I+v.A+p=v.R+v.Q+v.U+v.V∧w.K=1+2*v.A+p∧w.M+1=v.M∧w.A+w.B+w.C+w.D+w.E+w.F+w.H=0:=by exact JZ p 2 9 [d,u,e] m
lemma ik{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.M∧1+v.A+p≤v.Q+v.U+v.V∧2*v.A+p=1∧v.A+v.U+v.V≤0):w.F+v.A+p=v.Q+v.U+v.V∧w.A+w.B+w.C+w.D+w.E+w.H=0:=by exact JZ p 2 9 [d,u,u,l,e] m
lemma il{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.M∧2*v.A+p≤1+v.R∧2*v.A+p≤v.Q∧1≤v.A+v.U+v.V∧0=v.U∧0=v.V):w.H+1=2*v.A+p∧w.K=1+2*v.A+p∧w.M+1=v.M∧w.B+w.C+w.D+w.E=0:=by exact JZ p 2 9 [d,u,d,u,d,l,l,l,l,e] m
lemma im{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B=0∧1≤v.C∧1≤v.M∧2+v.R≤2*v.A+p∧2*v.A+p≤v.Q∧1≤v.A+v.U+v.V∧0=v.U∧0=v.V):w.H=v.R∧w.I+1+v.R=2*v.A+p∧w.K=2+v.R∧w.M+1=v.M∧w.B+w.C+w.D+w.E=0:=by exact JZ p 2 9 [d,d,u,u,d,l,l,l,l,e] m
lemma io{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧v.E+v.F+v.H+v.I+v.K+v.M=0∧1+v.A+p≤v.R+v.Q+v.U+v.V∧2*v.A+p=1+v.R+v.Q∧v.R+v.U+v.V≤1+v.A+p):w.E+v.A+p=v.R+v.Q+v.U+v.V∧w.I=2*v.A+p+v.M∧w.A+w.B+w.C+w.D+w.F+w.H+w.K+w.M=0:=by exact JZ p 3 3 [l,l,u,h,l,e] m
lemma ip{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧v.E+v.F+v.H+v.I+v.K+v.M=0∧2*v.A+p=1+v.R+v.Q∧2+v.A+p≤v.R+v.U+v.V):w.D+1+v.A+p=v.R+v.U+v.V∧w.E=1+v.Q∧w.I=2*v.A+p+v.M∧w.A+w.B+w.C+w.F+w.H+w.K+w.M=0:=by exact JZ p 3 3 [l,l,u,h,l,u,e] m
lemma iq{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧v.E+v.F+v.H+v.I+v.K+v.M=0∧1+2*v.A+p≤v.R+v.U∧1≤v.A+v.V):w.E=1+v.Q∧w.I=1+v.R+v.Q+v.M∧w.B+w.C+w.F+w.K+w.M=0:=by exact JZ p 3 3 [l,l,d,u,h,u,d,l,l,e] m
lemma ir{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧v.E+v.F+v.H+v.I+v.K+v.M=0∧v.R+v.Q+v.U+v.V≤v.A+p∧v.A+v.U+v.V≤1):w.I=v.A+v.R+v.Q+v.U+v.V+v.M∧w.A+w.B+w.C+w.D+w.E+w.F+w.H+w.K+w.M=0:=by exact JZ p 3 3 [l,l,e] m
lemma it{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.D∧v.F+v.H+v.I+v.K+v.M=0∧1≤v.E∧0=v.R∧0=v.Q∧2*v.A+p=1+v.R+v.Q∧v.R+v.Q+v.V≤1+v.A+p):w.C=v.A+v.V∧w.I=2*v.A+p+v.M∧w.A+w.B+w.E+w.F+w.H+w.K+w.M=0:=by exact JZ p 3 4 [l,l,u,h,h,l,d,e] m
lemma iu{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.D∧v.F+v.H+v.I+v.K+v.M=0∧0=v.R∧0=v.Q∧2*v.A+p=1+v.R+v.Q∧2+v.A+p≤v.R+v.Q+v.V):w.B+1+v.A+p=v.R+v.Q+v.V:=by exact JZ p 3 4 [l,l,u,h,h,l,d,u,e] m
lemma iv{p:ℕ}{v w:CV}(m:NS p v w)(g:v.F+v.H+v.I+v.K+v.M=0∧2*v.A+p≤v.R+v.Q+v.U∧0=v.R∧0=v.Q∧1+2*v.A+p≤v.R+v.Q+v.V∧1≤v.A):w.C+v.R+v.Q=1+2*v.A+p∧w.H+1+v.R+v.Q=2*v.A+p∧w.I=1+v.R+v.Q+v.M∧w.E+w.F+w.K+w.M=0:=by exact JZ p 3 4 [l,l,d,u,h,h,d,u,d,e] m
lemma iw{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.D∧v.F+v.H+v.I+v.K+v.M=0∧1+v.R+v.Q+v.U≤2*v.A+p∧0=v.R∧0=v.Q∧1+2*v.A+p≤v.R+v.Q+v.V∧1≤v.A):w.C=1+v.U∧w.F+v.R+v.Q+v.U=2*v.A+p∧w.I=1+v.R+v.Q+v.M∧w.D+w.E+w.K+w.M=0:=by exact JZ p 3 4 [l,l,d,d,u,h,h,u,d,e] m
lemma ix{p:ℕ}{v w:CV}(m:NS p v w)(g:v.F+v.H+v.I+v.K+v.M=0∧2*v.A+p≤v.R+v.Q+v.U∧0=v.R∧0=v.Q∧1≤v.A∧1=v.V):w.C=v.V∧w.H+1+v.R+v.Q=2*v.A+p∧w.I=1+v.R+v.Q+v.M∧w.B+w.E+w.F+w.K+w.M=0:=by exact JZ p 3 4 [l,l,d,u,h,h,d,d,l,e] m
lemma iy{p:ℕ}{v w:CV}(m:NS p v w)(g:v.F+v.H+v.I+v.K+v.M=0∧1+v.A+p≤v.R+v.Q+v.U+v.V∧0=v.R∧0=v.Q∧2*v.A+p=v.R+v.Q+v.U+v.V∧1+2*v.A+p=v.R+v.Q+v.U+2*v.V):w.F+v.R+v.Q+v.U=2*v.A+p∧w.B+w.C+w.D+w.E+w.K+w.M=0:=by exact JZ p 3 4 [l,l,d,d,u,h,h,l,l,e] m
lemma iz{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.D∧1≤v.H∧0=v.M∧0=v.R∧0=v.Q∧2*v.A+p=1+v.R+v.Q∧v.R+v.Q+v.V≤v.A+p):w.C=1+v.A+v.V∧w.D+1+2*v.A+p=v.R+v.Q+v.U∧w.I=2*v.A+p+v.M∧w.A+w.B+w.E+w.F+w.H+w.K+w.M=0:=by exact JZ p 3 6 [l,l,u,h,h,l,d,e] m
lemma iA{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.D∧1≤v.H∧0=v.M∧0=v.R∧0=v.Q∧2*v.A+p=1+v.R+v.Q∧1+v.A+p≤v.R+v.Q+v.V):w.B+v.A+p=v.R+v.Q+v.V:=by exact JZ p 3 6 [l,l,u,h,h,l,d,u,e] m
lemma iB{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.D∧1≤v.H∧0=v.M∧1+2*v.A+p≤v.R+v.Q+v.U∧0=v.R∧0=v.Q∧2*v.A+p≤v.R+v.Q+v.V∧1≤v.A):w.C+v.R+v.Q=1+2*v.A+p∧w.H+1+v.R+v.Q=2*v.A+p∧w.I=1+v.R+v.Q+v.M∧w.E+w.F+w.K+w.M=0:=by exact JZ p 3 6 [l,l,d,u,h,h,d,u,d,e] m
lemma iC{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.D∧1≤v.H∧0=v.M∧v.R+v.Q+v.U≤2*v.A+p∧0=v.R∧0=v.Q∧2*v.A+p≤v.R+v.Q+v.V∧1≤v.A):w.C=v.U∧w.F+v.R+v.Q+v.U=1+2*v.A+p∧w.I=1+v.R+v.Q+v.M∧w.D+w.E+w.K+w.M=0:=by exact JZ p 3 6 [l,l,d,d,u,h,h,u,d,e] m
lemma iD{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.D∧1≤v.H∧0=v.M∧1+2*v.A+p≤v.R+v.Q+v.U∧0=v.R∧0=v.Q∧1≤v.A∧0=v.V):w.C=1+v.V∧w.D+1+2*v.A+p=v.R+v.Q+v.U∧w.H+1+v.R+v.Q=2*v.A+p∧w.I=1+v.R+v.Q+v.M∧w.B+w.E+w.F+w.K+w.M=0:=by exact JZ p 3 6 [l,l,d,u,h,h,d,d,l,e] m
lemma iE{p:ℕ}{v w:CV}(m:NS p v w)(g:1≤v.D∧1≤v.H∧0=v.M∧1+v.A+p≤v.R+v.Q+v.U+v.V∧0=v.R∧0=v.Q∧2*v.A+p=v.R+v.Q+v.U+v.V∧2*v.A+p=v.R+v.Q+v.U+2*v.V):w.F+v.R+v.Q+v.U=1+2*v.A+p∧w.B+w.C+w.D+w.E+w.K+w.M=0:=by exact JZ p 3 6 [l,l,d,d,u,h,h,l,l,e] m
lemma iF{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧0=v.M∧2*v.A+p≤v.R+v.Q∧0=v.R∧2*v.A+p≤v.R+v.U∧1≤v.A+v.V∧v.R+v.V≤v.A+p∧v.A≤0):w.C=v.A+v.V∧w.D+2*v.A+p=v.R+v.U∧w.E+v.R=2*v.A+p∧w.F+2*v.A+p=v.R+v.Q∧w.I=2*v.A+p+v.M∧w.A+w.B+w.H+w.K+w.M=0:=by exact JZ p 3 7 [l,l,u,h,d,u,d,e] m
lemma iG{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧0=v.M∧2*v.A+p≤v.R+v.Q∧0=v.R∧1+v.R≤2*v.A+p∧2*v.A+p≤v.R+v.U∧1+v.A+p≤v.R+v.V∧v.A≤0):w.B+v.A+p=v.R+v.V:=by exact JZ p 3 7 [l,l,u,h,d,u,d,u,e] m
lemma iH{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧0=v.M∧2*v.A+p≤v.R+v.Q∧0=v.R∧2*v.A+p≤v.R+v.U∧2*v.A+p≤v.R+v.V∧1≤v.A):w.C+v.R=2*v.A+p∧w.D+2*v.A+p=v.R+v.U∧w.E+v.R=2*v.A+p∧w.I=2*v.A+p+v.M∧w.H+w.K+w.M=0:=by exact JZ p 3 7 [l,l,u,h,d,u,d,u,d,e] m
lemma iI{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧0=v.M∧2*v.A+p≤v.R+v.Q∧0=v.R∧1+v.R+v.U≤2*v.A+p∧2*v.A+p≤v.R+v.V∧1≤v.A):w.C=v.U∧w.D+v.R+v.U=2*v.A+p∧w.E=v.U∧w.F+2*v.A+p=v.R+v.Q∧w.I=2*v.A+p+v.M∧w.H+w.K+w.M=0:=by exact JZ p 3 7 [l,l,u,h,d,d,u,u,d,e] m
lemma iJ{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.I∧0=v.M∧1+v.R+v.Q≤2*v.A+p∧0=v.R∧2*v.A+p≤v.R+v.U∧2*v.A+p≤v.R+v.V∧1≤v.A):w.C+v.R=2*v.A+p∧w.E=v.Q∧w.I=v.R+v.Q+v.M∧w.F+w.K+w.M=0:=by exact JZ p 3 7 [l,l,d,u,h,u,d,u,d,e] m
lemma iK{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧0=v.M∧1+v.R+v.Q≤2*v.A+p∧2*v.A+p≤v.R+v.Q+v.U∧0=v.R∧1+v.R+v.U≤2*v.A+p∧2*v.A+p≤v.R+v.V∧1≤v.A):w.C=v.U∧w.D+v.R+v.U=2*v.A+p∧w.E+2*v.A+p=v.R+v.Q+v.U∧w.H+v.R+v.Q=2*v.A+p∧w.I=v.R+v.Q+v.M∧w.F+w.K+w.M=0:=by exact JZ p 3 7 [l,l,d,u,h,d,u,u,d,e] m
lemma iL{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.I∧0=v.M∧1+v.R+v.Q+v.U≤2*v.A+p∧0=v.R∧2*v.A+p≤v.R+v.V∧1≤v.A):w.C=v.U∧w.F+v.R+v.Q+v.U=2*v.A+p∧w.I=v.R+v.Q+v.M∧w.E+w.K+w.M=0:=by exact JZ p 3 7 [l,l,d,d,u,h,u,u,d,e] m
lemma iM{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧0=v.M∧2*v.A+p≤v.R+v.Q∧0=v.R∧v.R+v.U+v.V≤v.A+p∧v.A+v.V≤0):w.E=v.A+v.U+v.V∧w.F+2*v.A+p=v.R+v.Q∧w.I=2*v.A+p+v.M∧w.A+w.B+w.C+w.D+w.H+w.K+w.M=0:=by exact JZ p 3 7 [l,l,u,h,d,e] m
lemma iN{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧0=v.M∧2*v.A+p≤v.R+v.Q∧0=v.R∧1+v.R≤2*v.A+p∧1+v.A+p≤v.R+v.U+v.V∧v.A+v.V≤0):w.D+v.A+p=v.R+v.U+v.V∧w.E+v.R=2*v.A+p∧w.F+2*v.A+p=v.R+v.Q∧w.I=2*v.A+p+v.M∧w.A+w.B+w.C+w.H+w.K+w.M=0:=by exact JZ p 3 7 [l,l,u,h,d,u,e] m
lemma iO{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧0=v.M∧2*v.A+p≤v.R+v.Q∧0=v.R∧2*v.A+p≤v.R+v.U∧1≤v.A+v.V∧0=v.V):w.E+v.R=2*v.A+p∧w.I=2*v.A+p+v.M∧w.B+w.C+w.H+w.K+w.M=0:=by exact JZ p 3 7 [l,l,u,h,d,u,d,l,l,e] m
lemma iP{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.I∧0=v.M∧1+v.R+v.Q≤2*v.A+p∧0=v.R∧2*v.A+p≤v.R+v.U∧1≤v.A+v.V∧0=v.V):w.D+2*v.A+p=v.R+v.U∧w.E=v.Q∧w.I=v.R+v.Q+v.M∧w.B+w.C+w.F+w.K+w.M=0:=by exact JZ p 3 7 [l,l,d,u,h,u,d,l,l,e] m
lemma iQ{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧0=v.M∧1+2*v.A+p≤v.R∧2*v.A+p=1∧1≤v.A+v.V∧v.V≤v.A+p):w.C=v.A+v.V∧w.D+2*v.A+p=v.U∧w.H=1+2*v.A+p∧w.I+1+2*v.A+p=v.R∧w.K=2*v.A+p+v.M∧w.A+w.B+w.E+w.M=0:=by exact JZ p 3 8 [l,u,d,u,u,l,d,e] m
lemma iR{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧0=v.M∧1+2*v.A+p≤v.R∧2*v.A+p=1∧1+v.A+p≤v.V):w.B+v.A+p=v.V∧w.C=2*v.A+p∧w.D+2*v.A+p=v.U∧w.H=1+2*v.A+p∧w.I+1+2*v.A+p=v.R∧w.K=2*v.A+p+v.M∧w.A+w.E+w.M=0:=by exact JZ p 3 8 [l,u,d,u,u,l,d,u,e] m
lemma iS{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧0=v.M∧1+2*v.A+p≤v.R∧2*v.A+p≤1+v.Q∧2*v.A+p≤v.U∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=2*v.A+p∧w.D+2*v.A+p=v.U∧w.E+1=2*v.A+p∧w.H=1+2*v.A+p∧w.I+1+2*v.A+p=v.R∧w.K=2*v.A+p+v.M∧w.M=0:=by exact JZ p 3 8 [l,u,d,u,d,u,d,u,d,e] m
lemma iT{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧0=v.M∧1+2*v.A+p≤v.R∧2*v.A+p≤1+v.Q∧1+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=v.U∧w.D+v.U=2*v.A+p∧w.E+1=v.U∧w.H=1+2*v.A+p∧w.I+1+2*v.A+p=v.R∧w.K=2*v.A+p+v.M∧w.M=0:=by exact JZ p 3 8 [l,u,d,u,d,d,u,u,d,e] m
lemma iU{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧0=v.M∧1+2*v.A+p≤v.R∧2+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=2*v.A+p∧w.E=v.Q∧w.F+1+v.Q=2*v.A+p∧w.K=2*v.A+p+v.M∧w.M=0:=by exact JZ p 3 8 [l,u,d,d,u,u,d,u,d,e] m
lemma iV{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧0=v.M∧1+2*v.A+p≤v.R∧2+v.Q≤2*v.A+p∧2*v.A+p≤v.Q+v.U∧1+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=v.U∧w.E+2*v.A+p=v.Q+v.U∧w.F+1+v.Q=2*v.A+p∧w.K=2*v.A+p+v.M∧w.M=0:=by exact JZ p 3 8 [l,u,d,d,u,d,u,u,d,e] m
lemma iW{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧0=v.M∧1+2*v.A+p≤v.R∧1+v.Q+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=v.U∧w.E+v.Q+v.U=2*v.A+p∧w.F+1=v.U∧w.K=2*v.A+p+v.M∧w.M=0:=by exact JZ p 3 8 [l,u,d,d,d,u,u,u,d,e] m
lemma iX{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.K∧0=v.M∧v.R≤2*v.A+p∧2*v.A+p=1∧1≤v.A+v.V∧v.V≤v.A+p):w.C=v.A+v.V∧w.D+2*v.A+p=v.U∧w.F=v.Q∧w.H=v.R∧w.I+v.R=1+2*v.A+p∧w.K+1=v.R+v.M∧w.A+w.B+w.E+w.M=0:=by exact JZ p 3 8 [l,d,u,u,u,l,d,e] m
lemma iY{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.K∧0=v.M∧v.R≤2*v.A+p∧2*v.A+p=1∧1+v.A+p≤v.V):w.B+v.A+p=v.V∧w.C=2*v.A+p∧w.D+2*v.A+p=v.U∧w.F=v.Q∧w.H=v.R∧w.I+v.R=1+2*v.A+p∧w.K+1=v.R+v.M∧w.A+w.E+w.M=0:=by exact JZ p 3 8 [l,d,u,u,u,l,d,u,e] m
abbrev R354(p:ℕ)(v w:CV):Prop:=2*v.A+p≤1+v.Q∧1≤v.A∧w.B+2*v.A+p=v.V∧w.C=2*v.A+p∧w.D+2*v.A+p=v.U∧w.E+1=2*v.A+p∧w.F+2*v.A+p=1+v.Q∧w.H=v.R∧w.I+v.R=1+2*v.A+p∧w.K+1=v.R+v.M∧w.M=0
lemma iZ{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.K∧0=v.M∧v.R≤2*v.A+p∧2*v.A+p≤1+v.Q∧2*v.A+p≤v.U∧2*v.A+p≤v.V∧1≤v.A):R354 p v w:=by exact ⟨g.2.2.2.2.2.1,g.2.2.2.2.2.2.2.2,JZ p 3 8 [l,d,u,u,d,u,d,u,d,e] m⟩
abbrev R355(p:ℕ)(v w:CV):Prop:=1≤v.D∧1≤v.K∧v.R≤2*v.A+p∧1+v.U≤2*v.A+p∧1≤v.A∧w.B+2*v.A+p=v.V∧w.C=v.U∧w.D+v.U=2*v.A+p∧w.E+1=v.U∧w.F+2*v.A+p=1+v.Q∧w.H=v.R∧w.I+v.R=1+2*v.A+p∧w.K+1=v.R+v.M∧w.M=0
lemma j0{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.K∧0=v.M∧v.R≤2*v.A+p∧2*v.A+p≤1+v.Q∧1+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):R355 p v w:=by exact ⟨g.2.1,g.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.2.1,g.2.2.2.2.2.2.2.2,JZ p 3 8 [l,d,u,u,d,d,u,u,d,e] m⟩
lemma j1{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧0=v.M∧v.R≤2*v.A+p∧2*v.A+p≤1+v.R+v.Q∧2+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=2*v.A+p∧w.E=v.Q∧w.F+1+v.Q=2*v.A+p∧w.I+v.R=1+2*v.A+p∧w.K+1=v.R+v.M∧w.M=0:=by exact JZ p 3 8 [l,d,u,d,u,u,d,u,d,e] m
lemma j2{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧0=v.M∧v.R≤2*v.A+p∧2*v.A+p≤1+v.R+v.Q∧2+v.Q≤2*v.A+p∧2*v.A+p≤v.Q+v.U∧1+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=v.U∧w.E+2*v.A+p=v.Q+v.U∧w.F+1+v.Q=2*v.A+p∧w.I+v.R=1+2*v.A+p∧w.K+1=v.R+v.M∧w.M=0:=by exact JZ p 3 8 [l,d,u,d,u,d,u,u,d,e] m
lemma j3{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧0=v.M∧v.R≤2*v.A+p∧2*v.A+p≤1+v.R+v.Q∧1+v.Q+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=v.U∧w.E+v.Q+v.U=2*v.A+p∧w.F+1=v.U∧w.I+v.R=1+2*v.A+p∧w.K+1=v.R+v.M∧w.M=0:=by exact JZ p 3 8 [l,d,u,d,d,u,u,u,d,e] m
lemma j4{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.K∧0=v.M∧2+v.R+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧2*v.A+p≤v.V∧1≤v.A):w.C=2*v.A+p∧w.E=v.Q∧w.F=v.R∧w.I=2+v.Q:=by exact JZ p 3 8 [l,d,d,u,u,u,d,u,d,e] m
lemma j5{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.K∧0=v.M∧2+v.R+v.Q≤2*v.A+p∧2*v.A+p≤v.Q+v.U∧1+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.C=v.U∧w.E+2*v.A+p=v.Q+v.U∧w.F=v.R∧w.I=2+v.Q:=by exact JZ p 3 8 [l,d,d,u,u,d,u,u,d,e] m
lemma j6{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧0=v.M∧2+v.R+v.Q≤2*v.A+p∧2*v.A+p≤v.R+v.Q+v.U∧1+v.Q+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.C=v.U∧w.E+v.Q+v.U=2*v.A+p∧w.F+2*v.A+p=v.R+v.Q+v.U∧w.I=2+v.Q:=by exact JZ p 3 8 [l,d,d,u,d,u,u,u,d,e] m
lemma j7{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.K∧0=v.M∧1+v.R+v.Q+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.C=v.U∧w.E=v.R∧w.F+v.R+v.Q+v.U=2*v.A+p∧w.I=2+v.Q:=by exact JZ p 3 8 [l,d,d,d,u,u,u,u,d,e] m
lemma j8{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧0=v.M∧1+2*v.A+p≤v.R∧v.Q+v.U+v.V≤v.A+p∧v.A+v.U+v.V≤1):w.H=1+v.A+v.Q+v.U+v.V∧w.I+1+2*v.A+p=v.R∧w.K=2*v.A+p+v.M∧w.A+w.B+w.C+w.D+w.E+w.F+w.M=0:=by exact JZ p 3 8 [l,u,d,e] m
lemma j9{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧0=v.M∧1+2*v.A+p≤v.R∧1+v.A+p≤v.Q+v.U+v.V∧v.U+v.V≤v.A+p∧v.A+v.U+v.V≤1):w.F+v.A+p=v.Q+v.U+v.V∧w.A+w.B+w.C+w.D+w.E+w.M=0:=by exact JZ p 3 8 [l,u,d,u,e] m
lemma ja{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧0=v.M∧1+2*v.A+p≤v.R∧1+v.A+p≤v.U+v.V∧2*v.A+p=1∧v.A+v.V≤0):w.D+v.A+p=v.U+v.V∧w.H=1+2*v.A+p∧w.I+1+2*v.A+p=v.R∧w.K=2*v.A+p+v.M∧w.A+w.B+w.C+w.E+w.M=0:=by exact JZ p 3 8 [l,u,d,u,u,l,e] m
lemma jb{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧0=v.M∧1+2*v.A+p≤v.R∧2*v.A+p≤1+v.Q∧2*v.A+p≤v.U∧1≤v.A+v.V∧0=v.V):w.D+2*v.A+p=v.U∧w.E+1=2*v.A+p∧w.H=1+2*v.A+p∧w.I+1+2*v.A+p=v.R∧w.K=2*v.A+p+v.M∧w.B+w.C+w.M=0:=by exact JZ p 3 8 [l,u,d,u,d,u,d,l,l,e] m
lemma jc{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧0=v.M∧1+2*v.A+p≤v.R∧2+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧1≤v.A+v.V∧0=v.V):w.D+2*v.A+p=v.U∧w.E=v.Q∧w.F+1+v.Q=2*v.A+p∧w.K=2*v.A+p+v.M∧w.B+w.C+w.M=0:=by exact JZ p 3 8 [l,u,d,d,u,u,d,l,l,e] m
lemma jd{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧0=v.M∧v.R≤2*v.A+p∧1+v.A+p≤v.R+v.Q+v.U+v.V∧v.Q+v.U+v.V≤v.A+p∧v.A+v.U+v.V≤1):w.H+v.A+p=v.R+v.Q+v.U+v.V∧w.I+v.R=1+2*v.A+p∧w.K+1=v.R+v.M∧w.A+w.B+w.C+w.D+w.E+w.F+w.M=0:=by exact JZ p 3 8 [l,d,u,e] m
lemma je{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.K∧0=v.M∧v.R≤2*v.A+p∧1+v.A+p≤v.Q+v.U+v.V∧v.A+v.U+v.V≤1):w.F+v.A+p=v.Q+v.U+v.V∧w.A+w.B+w.C+w.D+w.E+w.M=0:=by exact JZ p 3 8 [l,d,u,u,e] m
lemma jf{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.K∧0=v.M∧v.R≤2*v.A+p∧1+v.A+p≤v.U+v.V∧2*v.A+p=1∧v.A+v.V≤0):w.D+v.A+p=v.U+v.V∧w.F=v.Q∧w.H=v.R∧w.I+v.R=1+2*v.A+p∧w.K+1=v.R+v.M∧w.A+w.B+w.C+w.E+w.M=0:=by exact JZ p 3 8 [l,d,u,u,u,l,e] m
abbrev R371(p:ℕ)(v w:CV):Prop:=1≤v.K∧v.R≤2*v.A+p∧1≤v.A+v.V∧0=v.V∧w.D+2*v.A+p=v.U∧w.E+1=2*v.A+p∧w.F+2*v.A+p=1+v.Q∧w.H=v.R∧w.I+v.R=1+2*v.A+p∧w.K+1=v.R+v.M∧w.B+w.C+w.M=0
lemma jg{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.K∧0=v.M∧v.R≤2*v.A+p∧2*v.A+p≤1+v.Q∧2*v.A+p≤v.U∧1≤v.A+v.V∧0=v.V):R371 p v w:=by exact ⟨g.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.2.2.1,g.2.2.2.2.2.2.2.2,JZ p 3 8 [l,d,u,u,d,u,d,l,l,e] m⟩
lemma jh{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧0=v.M∧v.R≤2*v.A+p∧2*v.A+p≤1+v.R+v.Q∧2+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧1≤v.A+v.V∧0=v.V):w.D+2*v.A+p=v.U∧w.E=v.Q∧w.F+1+v.Q=2*v.A+p∧w.I+v.R=1+2*v.A+p∧w.K+1=v.R+v.M∧w.B+w.C+w.M=0:=by exact JZ p 3 8 [l,d,u,d,u,u,d,l,l,e] m
lemma ji{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.K∧0=v.M∧2+v.R+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧1≤v.A+v.V∧0=v.V):w.D+2*v.A+p=v.U∧w.E=v.Q∧w.F=v.R∧w.I=2+v.Q∧w.K+1=v.R+v.M∧w.B+w.C+w.M=0:=by exact JZ p 3 8 [l,d,d,u,u,u,d,l,l,e] m
abbrev R374(p:ℕ)(v w:CV):Prop:=v.B+v.C=0∧2*v.A+p=1∧1≤v.A+v.V∧w.C=v.A+v.V∧w.D+2*v.A+p=v.U∧w.H=2*v.A+p∧w.K=1+2*v.A+p∧w.M+1=v.M∧w.A+w.B+w.E=0
lemma jj{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.M∧2*v.A+p≤v.R∧2*v.A+p=1∧1≤v.A+v.V∧v.V≤v.A+p):R374 p v w:=by exact ⟨g.1,g.2.2.2.2.1,g.2.2.2.2.2.1,JZ p 3 9 [d,u,d,u,u,l,d,e] m⟩
abbrev R375(p:ℕ)(v w:CV):Prop:=v.B+v.C=0∧2*v.A+p=1∧1+v.A+p≤v.V∧w.B+v.A+p=v.V∧w.C=2*v.A+p∧w.D+2*v.A+p=v.U∧w.H=2*v.A+p∧w.K=1+2*v.A+p∧w.M+1=v.M∧w.A+w.E=0
lemma jk{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.M∧2*v.A+p≤v.R∧2*v.A+p=1∧1+v.A+p≤v.V):R375 p v w:=by exact ⟨g.1,g.2.2.2.2.1,g.2.2.2.2.2,JZ p 3 9 [d,u,d,u,u,l,d,u,e] m⟩
lemma jl{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.M∧2*v.A+p≤v.R∧2*v.A+p≤1+v.Q∧2*v.A+p≤v.U∧2*v.A+p≤v.V∧1≤v.A):w.C=2*v.A+p∧w.E+1=2*v.A+p∧w.H=2*v.A+p∧w.K=1+2*v.A+p∧w.M+1=v.M:=by exact JZ p 3 9 [d,u,d,u,d,u,d,u,d,e] m
abbrev R377(p:ℕ)(v w:CV):Prop:=v.B+v.C=0∧1≤v.D∧1+v.U≤2*v.A+p∧1≤v.A∧w.C=v.U∧w.D+v.U=2*v.A+p∧w.E+1=v.U∧w.H=2*v.A+p∧w.K=1+2*v.A+p∧w.M+1=v.M
lemma jm{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.M∧2*v.A+p≤v.R∧2*v.A+p≤1+v.Q∧1+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):R377 p v w:=by exact ⟨g.1,g.2.1,g.2.2.2.2.2.1,g.2.2.2.2.2.2.2,JZ p 3 9 [d,u,d,u,d,d,u,u,d,e] m⟩
lemma jn{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.M∧2*v.A+p≤v.R∧2+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧2*v.A+p≤v.V∧1≤v.A):w.C=2*v.A+p∧w.E=v.Q∧w.F+1+v.Q=2*v.A+p∧w.K=1+2*v.A+p∧w.M+1=v.M:=by exact JZ p 3 9 [d,u,d,d,u,u,d,u,d,e] m
lemma jo{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.M∧2*v.A+p≤v.R∧2+v.Q≤2*v.A+p∧2*v.A+p≤v.Q+v.U∧1+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.C=v.U∧w.E+2*v.A+p=v.Q+v.U∧w.F+1+v.Q=2*v.A+p∧w.K=1+2*v.A+p∧w.M+1=v.M:=by exact JZ p 3 9 [d,u,d,d,u,d,u,u,d,e] m
lemma jp{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.M∧2*v.A+p≤v.R∧1+v.Q+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.C=v.U∧w.E+v.Q+v.U=2*v.A+p∧w.F+1=v.U∧w.K=1+2*v.A+p∧w.M+1=v.M:=by exact JZ p 3 9 [d,u,d,d,d,u,u,u,d,e] m
abbrev R381(p:ℕ)(v w:CV):Prop:=v.B+v.C=0∧1+v.R≤2*v.A+p∧2*v.A+p=1∧1≤v.A+v.V∧v.V≤v.A+p∧w.C=v.A+v.V∧w.D+2*v.A+p=v.U∧w.F=v.Q∧w.I+v.R=2*v.A+p∧w.K=1+v.R∧w.M+1=v.M∧w.A+w.B+w.E=0
lemma jq{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.M∧1+v.R≤2*v.A+p∧2*v.A+p=1∧1≤v.A+v.V∧v.V≤v.A+p):R381 p v w:=by exact ⟨g.1,g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.1,g.2.2.2.2.2.2,JZ p 3 9 [d,d,u,u,u,l,d,e] m⟩
abbrev R382(p:ℕ)(v w:CV):Prop:=v.B+v.C=0∧1+v.R≤2*v.A+p∧2*v.A+p=1∧1+v.A+p≤v.V∧w.B+v.A+p=v.V∧w.C=2*v.A+p∧w.D+2*v.A+p=v.U∧w.F=v.Q∧w.I+v.R=2*v.A+p∧w.K=1+v.R∧w.M+1=v.M∧w.A+w.E=0
lemma jr{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.M∧1+v.R≤2*v.A+p∧2*v.A+p=1∧1+v.A+p≤v.V):R382 p v w:=by exact ⟨g.1,g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2,JZ p 3 9 [d,d,u,u,u,l,d,u,e] m⟩
abbrev R383(p:ℕ)(v w:CV):Prop:=v.B+v.C=0∧1+v.R≤2*v.A+p∧1≤v.A∧w.B+2*v.A+p=v.V∧w.C=2*v.A+p∧w.D+2*v.A+p=v.U∧w.E+1=2*v.A+p∧w.F+2*v.A+p=1+v.Q∧w.H=v.R∧w.I+v.R=2*v.A+p∧w.K=1+v.R∧w.M+1=v.M
lemma js{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.M∧1+v.R≤2*v.A+p∧2*v.A+p≤1+v.Q∧2*v.A+p≤v.U∧2*v.A+p≤v.V∧1≤v.A):R383 p v w:=by exact ⟨g.1,g.2.2.2.1,g.2.2.2.2.2.2.2,JZ p 3 9 [d,d,u,u,d,u,d,u,d,e] m⟩
abbrev R384(p:ℕ)(v w:CV):Prop:=v.B+v.C=0∧1≤v.D∧1+v.R≤2*v.A+p∧1+v.U≤2*v.A+p∧1≤v.A∧w.B+2*v.A+p=v.V∧w.C=v.U∧w.D+v.U=2*v.A+p∧w.E+1=v.U∧w.F+2*v.A+p=1+v.Q∧w.H=v.R∧w.I+v.R=2*v.A+p∧w.K=1+v.R∧w.M+1=v.M
lemma jt{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.M∧1+v.R≤2*v.A+p∧2*v.A+p≤1+v.Q∧1+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):R384 p v w:=by exact ⟨g.1,g.2.1,g.2.2.2.1,g.2.2.2.2.2.1,g.2.2.2.2.2.2.2,JZ p 3 9 [d,d,u,u,d,d,u,u,d,e] m⟩
lemma ju{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.M∧1+v.R≤2*v.A+p∧2*v.A+p≤1+v.R+v.Q∧2+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=2*v.A+p∧w.E=v.Q∧w.F+1+v.Q=2*v.A+p∧w.K=1+v.R∧w.M+1=v.M:=by exact JZ p 3 9 [d,d,u,d,u,u,d,u,d,e] m
lemma jv{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.M∧1+v.R≤2*v.A+p∧2*v.A+p≤1+v.R+v.Q∧2+v.Q≤2*v.A+p∧2*v.A+p≤v.Q+v.U∧1+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=v.U∧w.E+2*v.A+p=v.Q+v.U∧w.F+1+v.Q=2*v.A+p∧w.K=1+v.R∧w.M+1=v.M:=by exact JZ p 3 9 [d,d,u,d,u,d,u,u,d,e] m
lemma jw{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.M∧1+v.R≤2*v.A+p∧2*v.A+p≤1+v.R+v.Q∧1+v.Q+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.C=v.U∧w.E+v.Q+v.U=2*v.A+p∧w.F+1=v.U∧w.K=1+v.R∧w.M+1=v.M:=by exact JZ p 3 9 [d,d,u,d,d,u,u,u,d,e] m
abbrev R388(p:ℕ)(v w:CV):Prop:=v.B+v.C=0∧2+v.R+v.Q≤2*v.A+p∧1≤v.A∧w.C=2*v.A+p∧w.E=v.Q∧w.F=v.R∧w.H+1+v.R+v.Q=2*v.A+p∧w.I=1+v.Q∧w.K=1+v.R∧w.M+1=v.M
lemma jx{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.M∧2+v.R+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧2*v.A+p≤v.V∧1≤v.A):R388 p v w:=by exact ⟨g.1,g.2.2.2.1,g.2.2.2.2.2.2,JZ p 3 9 [d,d,d,u,u,u,d,u,d,e] m⟩
lemma jy{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.M∧2+v.R+v.Q≤2*v.A+p∧2*v.A+p≤v.Q+v.U∧1+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.C=v.U∧w.D+v.U=2*v.A+p∧w.E+2*v.A+p=v.Q+v.U∧w.F=v.R∧w.H+1+v.R+v.Q=2*v.A+p∧w.K=1+v.R∧w.M+1=v.M:=by exact JZ p 3 9 [d,d,d,u,u,d,u,u,d,e] m
lemma jz{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.M∧2+v.R+v.Q≤2*v.A+p∧2*v.A+p≤v.R+v.Q+v.U∧1+v.Q+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.C=v.U∧w.E+v.Q+v.U=2*v.A+p∧w.F+2*v.A+p=v.R+v.Q+v.U∧w.K=1+v.R∧w.M+1=v.M:=by exact JZ p 3 9 [d,d,d,u,d,u,u,u,d,e] m
lemma jA{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.M∧1+v.R+v.Q+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.C=v.U∧w.E=v.R∧w.F+v.R+v.Q+v.U=2*v.A+p∧w.K=1+v.R∧w.M+1=v.M:=by exact JZ p 3 9 [d,d,d,d,u,u,u,u,d,e] m
lemma jB{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.M∧2*v.A+p≤v.R∧v.Q+v.U+v.V≤v.A+p∧v.A+v.U+v.V≤1):w.H=v.A+v.Q+v.U+v.V∧w.K=1+2*v.A+p∧w.M+1=v.M∧w.A+w.B+w.C+w.D+w.E+w.F=0:=by exact JZ p 3 9 [d,u,d,e] m
lemma jC{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.M∧2*v.A+p≤v.R∧1≤2*v.A+p∧1+v.A+p≤v.Q+v.U+v.V∧v.A+v.U+v.V≤1):w.F+v.A+p=v.Q+v.U+v.V∧w.A+w.B+w.C+w.D+w.E=0:=by exact JZ p 3 9 [d,u,d,u,e] m
abbrev R394(p:ℕ)(v w:CV):Prop:=v.B+v.C=0∧1+v.A+p≤v.U+v.V∧2*v.A+p=1∧v.A+v.V≤0∧w.D+v.A+p=v.U+v.V∧w.H=2*v.A+p∧w.K=1+2*v.A+p∧w.M+1=v.M∧w.A+w.B+w.C+w.E=0
lemma jD{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.M∧2*v.A+p≤v.R∧1+v.A+p≤v.U+v.V∧2*v.A+p=1∧v.A+v.V≤0):R394 p v w:=by exact ⟨g.1,g.2.2.2.2.1,g.2.2.2.2.2.1,g.2.2.2.2.2.2,JZ p 3 9 [d,u,d,u,u,l,e] m⟩
abbrev R395(p:ℕ)(v w:CV):Prop:=v.B+v.C=0∧1≤v.A+v.V∧0=v.V∧w.E+1=2*v.A+p∧w.H=2*v.A+p∧w.K=1+2*v.A+p∧w.M+1=v.M∧w.B+w.C=0
lemma jE{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.M∧2*v.A+p≤v.R∧2*v.A+p≤1+v.Q∧2*v.A+p≤v.U∧1≤v.A+v.V∧0=v.V):R395 p v w:=by exact ⟨g.1,g.2.2.2.2.2.2.1,g.2.2.2.2.2.2.2,JZ p 3 9 [d,u,d,u,d,u,d,l,l,e] m⟩
lemma jF{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.M∧2*v.A+p≤v.R∧2+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧1≤v.A+v.V∧0=v.V):w.E=v.Q∧w.F+1+v.Q=2*v.A+p∧w.K=1+2*v.A+p∧w.M+1=v.M∧w.B+w.C=0:=by exact JZ p 3 9 [d,u,d,d,u,u,d,l,l,e] m
lemma jG{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.M∧v.R+v.Q+v.U+v.V≤v.A+p∧v.A+v.U+v.V≤1):w.I=v.A+v.Q+v.U+v.V∧w.K=1+v.R∧w.M+1=v.M∧w.A+w.B+w.C+w.D+w.E+w.F+w.H=0:=by exact JZ p 3 9 [d,d,e] m
lemma jH{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.M∧1+v.R≤2*v.A+p∧1+v.A+p≤v.Q+v.U+v.V∧v.A+v.U+v.V≤1):w.F+v.A+p=v.Q+v.U+v.V∧w.A+w.B+w.C+w.D+w.E=0:=by exact JZ p 3 9 [d,d,u,u,e] m
lemma jI{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.M∧1+v.R≤2*v.A+p∧1+v.A+p≤v.U+v.V∧2*v.A+p=1∧v.A+v.V≤0):w.D+v.A+p=v.U+v.V∧w.F=v.Q∧w.I+v.R=2*v.A+p∧w.K=1+v.R∧w.M+1=v.M∧w.A+w.B+w.C+w.E=0:=by exact JZ p 3 9 [d,d,u,u,u,l,e] m
abbrev R400(p:ℕ)(v w:CV):Prop:=v.B+v.C=0∧1+v.R≤2*v.A+p∧1≤v.A+v.V∧0=v.V∧w.D+2*v.A+p=v.U∧w.E+1=2*v.A+p∧w.H=v.R∧w.I+v.R=2*v.A+p∧w.K=1+v.R∧w.M+1=v.M∧w.B+w.C=0
lemma jJ{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.M∧1+v.R≤2*v.A+p∧2*v.A+p≤1+v.Q∧2*v.A+p≤v.U∧1≤v.A+v.V∧0=v.V):R400 p v w:=by exact ⟨g.1,g.2.2.2.1,g.2.2.2.2.2.2.1,g.2.2.2.2.2.2.2,JZ p 3 9 [d,d,u,u,d,u,d,l,l,e] m⟩
lemma jK{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.M∧1+v.R≤2*v.A+p∧2*v.A+p≤1+v.R+v.Q∧2+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧1≤v.A+v.V∧0=v.V):w.D+2*v.A+p=v.U∧w.E=v.Q∧w.F+1+v.Q=2*v.A+p∧w.K=1+v.R∧w.M+1=v.M∧w.B+w.C=0:=by exact JZ p 3 9 [d,d,u,d,u,u,d,l,l,e] m
lemma jL{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C=0∧1≤v.D∧1≤v.M∧2+v.R+v.Q≤2*v.A+p∧2*v.A+p≤v.U∧1≤v.A+v.V∧0=v.V):w.E=v.Q∧w.F=v.R∧w.H+1+v.R+v.Q=2*v.A+p∧w.I=1+v.Q∧w.K=1+v.R∧w.M+1=v.M∧w.B+w.C=0:=by exact JZ p 3 9 [d,d,d,u,u,u,d,l,l,e] m
lemma jM{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧v.F+v.H+v.I+v.K+v.M=0∧1+v.A+p≤v.R+v.Q+v.U+v.V∧2*v.A+p=1+v.R+v.Q+v.U∧v.R+v.Q+v.V≤1+v.A+p):w.C+v.A+p=v.R+v.Q+v.U+v.V∧w.H=2*v.A+p+v.M∧w.A+w.B+w.D+w.E+w.F+w.I+w.K+w.M=0:=by exact JZ p 4 4 [l,l,l,u,h,h,l,e] m
lemma jN{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧v.F+v.H+v.I+v.K+v.M=0∧2*v.A+p=1+v.R+v.Q+v.U∧2+v.A+p≤v.R+v.Q+v.V):w.B+1+v.A+p=v.R+v.Q+v.V:=by exact JZ p 4 4 [l,l,l,u,h,h,l,u,e] m
lemma jO{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧v.F+v.H+v.I+v.K+v.M=0∧1+2*v.A+p≤v.R+v.Q+v.V∧1≤v.A):w.C=1+v.U∧w.F+1+v.R+v.Q+v.U=2*v.A+p∧w.H=1+v.R+v.Q+v.U+v.M∧w.D+w.E+w.I+w.K+w.M=0:=by exact JZ p 4 4 [l,l,l,d,u,h,h,u,d,e] m
lemma jP{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧v.F+v.H+v.I+v.K+v.M=0∧v.R+v.Q+v.U+v.V≤v.A+p∧v.A+v.V≤1):w.H=v.A+v.R+v.Q+v.U+v.V+v.M∧w.A+w.B+w.C+w.D+w.E+w.F+w.I+w.K+w.M=0:=by exact JZ p 4 4 [l,l,l,e] m
lemma jQ{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧0=v.M∧2*v.A+p≤v.R+v.Q+v.U∧0=v.R∧0=v.Q∧v.R+v.Q+v.V≤v.A+p∧v.A≤0):w.C=v.A+v.V∧w.D+2*v.A+p=v.R+v.Q+v.U∧w.H=2*v.A+p+v.M∧w.A+w.B+w.E+w.F+w.I+w.K+w.M=0:=by exact JZ p 4 6 [l,l,l,u,h,h,d,e] m
lemma jR{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧0=v.M∧2*v.A+p≤v.R+v.Q+v.U∧0=v.R∧0=v.Q∧1+v.R+v.Q≤2*v.A+p∧1+v.A+p≤v.R+v.Q+v.V∧v.A≤0):w.B+v.A+p=v.R+v.Q+v.V:=by exact JZ p 4 6 [l,l,l,u,h,h,d,u,e] m
lemma jS{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧0=v.M∧2*v.A+p≤v.R+v.Q+v.U∧0=v.R∧0=v.Q∧2*v.A+p≤v.R+v.Q+v.V∧1≤v.A):w.C+v.R+v.Q=2*v.A+p∧w.H=2*v.A+p+v.M∧w.E+w.F+w.I+w.K+w.M=0:=by exact JZ p 4 6 [l,l,l,u,h,h,d,u,d,e] m
lemma jT{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.H∧0=v.M∧1+v.R+v.Q+v.U≤2*v.A+p∧0=v.R∧0=v.Q∧2*v.A+p≤v.R+v.Q+v.V∧1≤v.A):w.C=v.U∧w.F+v.R+v.Q+v.U=2*v.A+p∧w.H=v.R+v.Q+v.U+v.M∧w.D+w.E+w.I+w.K+w.M=0:=by exact JZ p 4 6 [l,l,l,d,u,h,h,u,d,e] m
lemma jU{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧0=v.M∧1+2*v.A+p≤v.R+v.Q∧0=v.R∧v.R+v.U+v.V≤v.A+p∧v.A+v.V≤1):w.E=1+v.A+v.U+v.V∧w.I=2*v.A+p+v.M∧w.A+w.B+w.C+w.D+w.H+w.K+w.M=0:=by exact JZ p 4 7 [l,l,u,h,d,e] m
lemma jV{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧0=v.M∧1+2*v.A+p≤v.R+v.Q∧0=v.R∧1+v.A+p≤v.R+v.U+v.V∧v.R+v.V≤v.A+p∧v.A+v.V≤1):w.D+v.A+p=v.R+v.U+v.V∧w.E+v.R=1+2*v.A+p∧w.I=2*v.A+p+v.M∧w.A+w.B+w.C+w.H+w.K+w.M=0:=by exact JZ p 4 7 [l,l,u,h,d,u,e] m
lemma jW{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧0=v.M∧1+2*v.A+p≤v.R+v.Q∧0=v.R∧1+v.A+p≤v.R+v.V∧2*v.A+p=1+v.R):w.B+v.A+p=v.R+v.V:=by exact JZ p 4 7 [l,l,u,h,d,u,u,l,e] m
lemma jX{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧0=v.M∧1+2*v.A+p≤v.R+v.Q∧0=v.R∧2*v.A+p≤1+v.R+v.U∧2*v.A+p≤v.R+v.V∧1≤v.A):w.C+1+v.R=2*v.A+p∧w.E+v.R=1+2*v.A+p∧w.I=2*v.A+p+v.M∧w.H+w.K+w.M=0:=by exact JZ p 4 7 [l,l,u,h,d,u,d,u,d,e] m
lemma jY{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧0=v.M∧1+2*v.A+p≤v.R+v.Q∧0=v.R∧2+v.R+v.U≤2*v.A+p∧2*v.A+p≤v.R+v.V∧1≤v.A):w.C=v.U∧w.D+1+v.R+v.U=2*v.A+p∧w.E=2+v.U∧w.I=2*v.A+p+v.M∧w.H+w.K+w.M=0:=by exact JZ p 4 7 [l,l,u,h,d,d,u,u,d,e] m
lemma jZ{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧0=v.M∧v.R+v.Q≤2*v.A+p∧1+v.A+p≤v.R+v.Q+v.U+v.V∧0=v.R∧v.R+v.U+v.V≤v.A+p∧v.A+v.V≤1):w.E+v.A+p=v.R+v.Q+v.U+v.V∧w.H+v.R+v.Q=1+2*v.A+p∧w.I+1=v.R+v.Q+v.M∧w.A+w.B+w.C+w.D+w.F+w.K+w.M=0:=by exact JZ p 4 7 [l,l,d,u,h,e] m
lemma l0{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.I∧0=v.M∧v.R+v.Q≤2*v.A+p∧0=v.R∧1+v.A+p≤v.R+v.U+v.V∧v.A+v.V≤1):w.D+v.A+p=v.R+v.U+v.V∧w.E=v.Q∧w.H+v.R+v.Q=1+2*v.A+p∧w.I+1=v.R+v.Q+v.M∧w.A+w.B+w.C+w.F+w.K+w.M=0:=by exact JZ p 4 7 [l,l,d,u,h,u,e] m
lemma l1{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.I∧0=v.M∧v.R+v.Q≤2*v.A+p∧0=v.R∧1+v.A+p≤v.R+v.V∧2*v.A+p=1+v.R):w.B+v.A+p=v.R+v.V:=by exact JZ p 4 7 [l,l,d,u,h,u,u,l,e] m
lemma l2{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.I∧0=v.M∧v.R+v.Q≤2*v.A+p∧0=v.R∧2*v.A+p≤1+v.R+v.U∧2*v.A+p≤v.R+v.V∧1≤v.A):w.C+1+v.R=2*v.A+p∧w.D+2*v.A+p=1+v.R+v.U∧w.E=v.Q∧w.H+v.R+v.Q=1+2*v.A+p∧w.I+1=v.R+v.Q+v.M∧w.F+w.K+w.M=0:=by exact JZ p 4 7 [l,l,d,u,h,u,d,u,d,e] m
lemma l3{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧0=v.M∧v.R+v.Q≤2*v.A+p∧2*v.A+p≤1+v.R+v.Q+v.U∧0=v.R∧2+v.R+v.U≤2*v.A+p∧2*v.A+p≤v.R+v.V∧1≤v.A):w.C=v.U∧w.D+1+v.R+v.U=2*v.A+p∧w.E+2*v.A+p=1+v.R+v.Q+v.U∧w.H+v.R+v.Q=1+2*v.A+p∧w.I+1=v.R+v.Q+v.M∧w.F+w.K+w.M=0:=by exact JZ p 4 7 [l,l,d,u,h,d,u,u,d,e] m
lemma l4{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.I∧0=v.M∧2+v.R+v.Q+v.U≤2*v.A+p∧0=v.R∧2*v.A+p≤v.R+v.V∧1≤v.A):w.D=v.Q∧w.F+1+v.R+v.Q+v.U=2*v.A+p∧w.H=2+v.U∧w.E+w.K+w.M=0:=by exact JZ p 4 7 [l,l,d,d,u,h,u,u,d,e] m
lemma l5{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧0=v.M∧1+2*v.A+p≤v.R∧2*v.A+p≤v.Q∧v.U+v.V≤v.A+p∧v.A+v.V≤1):w.E=v.A+v.U+v.V∧w.H=1+2*v.A+p∧w.I+1+2*v.A+p=v.R∧w.K=2*v.A+p+v.M∧w.A+w.B+w.C+w.D+w.M=0:=by exact JZ p 4 8 [l,u,d,u,d,e] m
lemma l6{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧0=v.M∧1+2*v.A+p≤v.R∧2*v.A+p≤v.Q∧1≤2*v.A+p∧1+v.A+p≤v.U+v.V∧v.A+v.V≤1):w.D+v.A+p=v.U+v.V∧w.E=2*v.A+p∧w.H=1+2*v.A+p∧w.I+1+2*v.A+p=v.R∧w.K=2*v.A+p+v.M∧w.A+w.B+w.C+w.M=0:=by exact JZ p 4 8 [l,u,d,u,d,u,e] m
lemma l7{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧0=v.M∧1+2*v.A+p≤v.R∧2*v.A+p≤v.Q∧1+v.A+p≤v.V∧2*v.A+p=1):w.B+v.A+p=v.V∧w.D=v.U∧w.E=2*v.A+p∧w.H=1+2*v.A+p∧w.I+1+2*v.A+p=v.R∧w.K=2*v.A+p+v.M∧w.A+w.C+w.M=0:=by exact JZ p 4 8 [l,u,d,u,d,u,u,l,e] m
lemma l8{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧0=v.M∧1+2*v.A+p≤v.R∧2*v.A+p≤v.Q∧2*v.A+p≤1+v.U∧2*v.A+p≤v.V∧1≤v.A):w.C+1=2*v.A+p∧w.E=2*v.A+p∧w.H=1+2*v.A+p∧w.I+1+2*v.A+p=v.R∧w.K=2*v.A+p+v.M∧w.M=0:=by exact JZ p 4 8 [l,u,d,u,d,u,d,u,d,e] m
lemma l9{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧0=v.M∧1+2*v.A+p≤v.R∧2*v.A+p≤v.Q∧2+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=v.U∧w.D+1+v.U=2*v.A+p∧w.E=1+v.U∧w.H=1+2*v.A+p∧w.I+1+2*v.A+p=v.R∧w.K=2*v.A+p+v.M∧w.M=0:=by exact JZ p 4 8 [l,u,d,u,d,d,u,u,d,e] m
lemma la{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧0=v.M∧1+2*v.A+p≤v.R∧v.Q+v.U+v.V≤v.A+p∧v.A+v.V≤1):w.F=v.A+v.U+v.V∧w.A+w.B+w.C+w.D+w.E+w.M=0:=by exact JZ p 4 8 [l,u,d,d,e] m
lemma lb{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧0=v.M∧1+2*v.A+p≤v.R∧1+v.Q≤2*v.A+p∧1+v.A+p≤v.U+v.V∧v.A+v.V≤1):w.D+v.A+p=v.U+v.V∧w.E=v.Q∧w.F+v.Q=2*v.A+p∧w.H=1+v.Q∧w.I+1+2*v.A+p=v.R∧w.K=2*v.A+p+v.M∧w.A+w.B+w.C+w.M=0:=by exact JZ p 4 8 [l,u,d,d,u,u,e] m
lemma lc{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧0=v.M∧1+2*v.A+p≤v.R∧1+v.Q≤2*v.A+p∧1+v.A+p≤v.V∧2*v.A+p=1):w.B+v.A+p=v.V∧w.D=v.U∧w.E=v.Q∧w.F+v.Q=2*v.A+p∧w.H=1+v.Q∧w.I+1+2*v.A+p=v.R∧w.K=2*v.A+p+v.M∧w.A+w.C+w.M=0:=by exact JZ p 4 8 [l,u,d,d,u,u,u,l,e] m
lemma ld{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧0=v.M∧1+2*v.A+p≤v.R∧1+v.Q≤2*v.A+p∧2*v.A+p≤1+v.U∧2*v.A+p≤v.V∧1≤v.A):w.C+1=2*v.A+p∧w.D+2*v.A+p=1+v.U∧w.E=v.Q∧w.F+v.Q=2*v.A+p∧w.H=1+v.Q∧w.I+1+2*v.A+p=v.R∧w.K=2*v.A+p+v.M∧w.M=0:=by exact JZ p 4 8 [l,u,d,d,u,u,d,u,d,e] m
lemma le{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧0=v.M∧1+2*v.A+p≤v.R∧1+v.Q≤2*v.A+p∧2*v.A+p≤1+v.Q+v.U∧2+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=v.U∧w.D+1+v.U=2*v.A+p∧w.E+2*v.A+p=1+v.Q+v.U∧w.F+v.Q=2*v.A+p∧w.K=2*v.A+p+v.M∧w.M=0:=by exact JZ p 4 8 [l,u,d,d,u,d,u,u,d,e] m
abbrev R432(p:ℕ)(v w:CV):Prop:=v.B+v.C+v.D=0∧2+v.Q+v.U≤2*v.A+p∧1≤v.A∧w.B+2*v.A+p=v.V∧w.C=v.U∧w.D=v.Q∧w.E+1+v.Q+v.U=2*v.A+p∧w.F=1+v.U∧w.H=1+v.Q∧w.I+1+2*v.A+p=v.R∧w.K=2*v.A+p+v.M∧w.M=0
lemma lf{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧0=v.M∧1+2*v.A+p≤v.R∧2+v.Q+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):R432 p v w:=by exact ⟨g.1,g.2.2.2.2.1,g.2.2.2.2.2.2,JZ p 4 8 [l,u,d,d,d,u,u,u,d,e] m⟩
lemma lg{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.K∧0=v.M∧v.R≤2*v.A+p∧2*v.A+p≤v.Q∧v.U+v.V≤v.A+p∧v.A+v.V≤1):w.E=v.A+v.U+v.V∧w.F+2*v.A+p=v.Q∧w.H=v.R∧w.I+v.R=1+2*v.A+p∧w.K+1=v.R+v.M∧w.A+w.B+w.C+w.D+w.M=0:=by exact JZ p 4 8 [l,d,u,u,d,e] m
lemma lh{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.K∧0=v.M∧v.R≤2*v.A+p∧2*v.A+p≤v.Q∧1+v.A+p≤v.U+v.V∧v.A+v.V≤1):w.D+v.A+p=v.U+v.V∧w.E=2*v.A+p∧w.F+2*v.A+p=v.Q∧w.H=v.R∧w.I+v.R=1+2*v.A+p∧w.K+1=v.R+v.M∧w.A+w.B+w.C+w.M=0:=by exact JZ p 4 8 [l,d,u,u,d,u,e] m
lemma li{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.K∧0=v.M∧v.R≤2*v.A+p∧2*v.A+p≤v.Q∧1+v.A+p≤v.V∧2*v.A+p=1):w.B+v.A+p=v.V∧w.D=v.U∧w.E=2*v.A+p∧w.F+2*v.A+p=v.Q∧w.H=v.R∧w.I+v.R=1+2*v.A+p∧w.K+1=v.R+v.M∧w.A+w.C+w.M=0:=by exact JZ p 4 8 [l,d,u,u,d,u,u,l,e] m
lemma lj{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.K∧0=v.M∧v.R≤2*v.A+p∧2*v.A+p≤v.Q∧2*v.A+p≤1+v.U∧2*v.A+p≤v.V∧1≤v.A):w.C+1=2*v.A+p∧w.D+2*v.A+p=1+v.U∧w.E=2*v.A+p∧w.H=v.R∧w.I+v.R=1+2*v.A+p∧w.K+1=v.R+v.M:=by exact JZ p 4 8 [l,d,u,u,d,u,d,u,d,e] m
abbrev R437(p:ℕ)(v w:CV):Prop:=v.B+v.C+v.D=0∧1≤v.K∧v.R≤2*v.A+p∧2+v.U≤2*v.A+p∧1≤v.A∧w.C=v.U∧w.D+1+v.U=2*v.A+p∧w.E=1+v.U∧w.F+2*v.A+p=v.Q∧w.H=v.R∧w.I+v.R=1+2*v.A+p∧w.K+1=v.R+v.M∧w.M=0
lemma lk{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.K∧0=v.M∧v.R≤2*v.A+p∧2*v.A+p≤v.Q∧2+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):R437 p v w:=by exact ⟨g.1,g.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.2.1,g.2.2.2.2.2.2.2.2,JZ p 4 8 [l,d,u,u,d,d,u,u,d,e] m⟩
lemma ll{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧0=v.M∧v.R≤2*v.A+p∧2*v.A+p≤v.R+v.Q∧v.Q+v.U+v.V≤v.A+p∧v.A+v.V≤1):w.F=v.A+v.U+v.V∧w.A+w.B+w.C+w.D+w.E+w.M=0:=by exact JZ p 4 8 [l,d,u,d,e] m
lemma lm{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧0=v.M∧v.R≤2*v.A+p∧2*v.A+p≤v.R+v.Q∧1+v.Q≤2*v.A+p∧1+v.A+p≤v.U+v.V∧v.A+v.V≤1):w.D+v.A+p=v.U+v.V∧w.E=v.Q∧w.F+v.Q=2*v.A+p∧w.H+2*v.A+p=v.R+v.Q∧w.I+v.R=1+2*v.A+p∧w.K+1=v.R+v.M∧w.A+w.B+w.C+w.M=0:=by exact JZ p 4 8 [l,d,u,d,u,u,e] m
lemma ln{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.K∧0=v.M∧v.R≤2*v.A+p∧1+v.Q≤2*v.A+p∧1+v.A+p≤v.V∧2*v.A+p=1):w.B+v.A+p=v.V∧w.D=v.U∧w.E=v.Q∧w.F+v.Q=2*v.A+p∧w.H+2*v.A+p=v.R+v.Q∧w.I+v.R=1+2*v.A+p∧w.K+1=v.R+v.M∧w.A+w.C+w.M=0:=by exact JZ p 4 8 [l,d,u,d,u,u,u,l,e] m
abbrev R441(p:ℕ)(v w:CV):Prop:=v.B+v.C+v.D=0∧v.R≤2*v.A+p∧2*v.A+p≤v.R+v.Q∧1+v.Q≤2*v.A+p∧1≤v.A∧w.B+2*v.A+p=v.V∧w.C+1=2*v.A+p∧w.D+2*v.A+p=1+v.U∧w.E=v.Q∧w.F+v.Q=2*v.A+p∧w.H+2*v.A+p=v.R+v.Q∧w.I+v.R=1+2*v.A+p∧w.K+1=v.R+v.M∧w.M=0
lemma lo{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧0=v.M∧v.R≤2*v.A+p∧2*v.A+p≤v.R+v.Q∧1+v.Q≤2*v.A+p∧2*v.A+p≤1+v.U∧2*v.A+p≤v.V∧1≤v.A):R441 p v w:=by exact ⟨g.1,g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.1,g.2.2.2.2.2.2.2.2,JZ p 4 8 [l,d,u,d,u,u,d,u,d,e] m⟩
lemma lp{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧0=v.M∧v.R≤2*v.A+p∧2*v.A+p≤v.R+v.Q∧1+v.Q≤2*v.A+p∧2*v.A+p≤1+v.Q+v.U∧2+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=v.U∧w.D+1+v.U=2*v.A+p∧w.E+2*v.A+p=1+v.Q+v.U∧w.F+v.Q=2*v.A+p∧w.I+v.R=1+2*v.A+p∧w.K+1=v.R+v.M∧w.M=0:=by exact JZ p 4 8 [l,d,u,d,u,d,u,u,d,e] m
lemma lq{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧0=v.M∧v.R≤2*v.A+p∧2*v.A+p≤v.R+v.Q∧2+v.Q+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=v.U∧w.D=v.Q∧w.E+1+v.Q+v.U=2*v.A+p∧w.F=1+v.U∧w.H+2*v.A+p=v.R+v.Q∧w.I+v.R=1+2*v.A+p∧w.K+1=v.R+v.M∧w.M=0:=by exact JZ p 4 8 [l,d,u,d,d,u,u,u,d,e] m
lemma lr{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.K∧0=v.M∧1+v.R+v.Q≤2*v.A+p∧2*v.A+p≤1+v.U∧2*v.A+p≤v.V∧1≤v.A):w.C+1=2*v.A+p∧w.E=v.Q∧w.F=v.R∧w.I=1+v.Q∧w.K+1=v.R+v.M:=by exact JZ p 4 8 [l,d,d,u,u,u,d,u,d,e] m
lemma lt{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.K∧0=v.M∧1+v.R+v.Q≤2*v.A+p∧2*v.A+p≤1+v.Q+v.U∧2+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.C=v.U∧w.E+2*v.A+p=1+v.Q+v.U∧w.F=v.R∧w.I=1+v.Q∧w.K+1=v.R+v.M:=by exact JZ p 4 8 [l,d,d,u,u,d,u,u,d,e] m
lemma lu{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧0=v.M∧1+v.R+v.Q≤2*v.A+p∧2*v.A+p≤1+v.R+v.Q+v.U∧2+v.Q+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.C=v.U∧w.D=v.Q∧w.E+1+v.Q+v.U=2*v.A+p∧w.F+2*v.A+p=1+v.R+v.Q+v.U∧w.I=1+v.Q∧w.K+1=v.R+v.M:=by exact JZ p 4 8 [l,d,d,u,d,u,u,u,d,e] m
lemma lw{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.K∧0=v.M∧2+v.R+v.Q+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.E=v.R∧w.F+1+v.R+v.Q+v.U=2*v.A+p∧w.I=1+v.Q:=by exact JZ p 4 8 [l,d,d,d,u,u,u,u,d,e] m
lemma lx{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.M∧2*v.A+p≤v.R∧2*v.A+p≤v.Q∧v.U+v.V≤v.A+p∧v.A+v.V≤1):w.E=v.A+v.U+v.V∧w.H=2*v.A+p∧w.K=1+2*v.A+p∧w.M+1=v.M∧w.A+w.B+w.C+w.D=0:=by exact JZ p 4 9 [d,u,d,u,d,e] m
lemma ly{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.M∧2*v.A+p≤v.R∧1≤2*v.A+p∧2*v.A+p≤v.Q∧1+v.A+p≤v.U+v.V∧v.A+v.V≤1):w.D+v.A+p=v.U+v.V∧w.E=2*v.A+p∧w.H=2*v.A+p∧w.K=1+2*v.A+p∧w.M+1=v.M∧w.A+w.B+w.C=0:=by exact JZ p 4 9 [d,u,d,u,d,u,e] m
abbrev R450(p:ℕ)(v w:CV):Prop:=v.B+v.C+v.D=0∧1+v.A+p≤v.V∧2*v.A+p=1∧w.B+v.A+p=v.V∧w.E=2*v.A+p∧w.H=2*v.A+p∧w.K=1+2*v.A+p∧w.M+1=v.M∧w.A+w.C=0
lemma lz{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.M∧2*v.A+p≤v.R∧2*v.A+p≤v.Q∧1+v.A+p≤v.V∧2*v.A+p=1):R450 p v w:=by exact ⟨g.1,g.2.2.2.2.2.1,g.2.2.2.2.2.2,JZ p 4 9 [d,u,d,u,d,u,u,l,e] m⟩
abbrev R451(p:ℕ)(v w:CV):Prop:=v.B+v.C+v.D=0∧1≤v.A∧w.C+1=2*v.A+p∧w.E=2*v.A+p∧w.H=2*v.A+p∧w.K=1+2*v.A+p∧w.M+1=v.M
lemma lA{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.M∧2*v.A+p≤v.R∧2*v.A+p≤v.Q∧2*v.A+p≤1+v.U∧2*v.A+p≤v.V∧1≤v.A):R451 p v w:=by exact ⟨g.1,g.2.2.2.2.2.2.2,JZ p 4 9 [d,u,d,u,d,u,d,u,d,e] m⟩
abbrev R452(p:ℕ)(v w:CV):Prop:=v.B+v.C+v.D=0∧2+v.U≤2*v.A+p∧1≤v.A∧w.C=v.U∧w.D+1+v.U=2*v.A+p∧w.E=1+v.U∧w.H=2*v.A+p∧w.K=1+2*v.A+p∧w.M+1=v.M
lemma lB{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.M∧2*v.A+p≤v.R∧2*v.A+p≤v.Q∧2+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):R452 p v w:=by exact ⟨g.1,g.2.2.2.2.2.1,g.2.2.2.2.2.2.2,JZ p 4 9 [d,u,d,u,d,d,u,u,d,e] m⟩
lemma lC{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.M∧2*v.A+p≤v.R∧v.Q+v.U+v.V≤v.A+p∧v.A+v.V≤1):w.F=v.A+v.U+v.V∧w.A+w.B+w.C+w.D+w.E=0:=by exact JZ p 4 9 [d,u,d,d,e] m
lemma lD{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.M∧2*v.A+p≤v.R∧1+v.Q≤2*v.A+p∧1+v.A+p≤v.U+v.V∧v.A+v.V≤1):w.D+v.A+p=v.U+v.V∧w.E=v.Q∧w.F+v.Q=2*v.A+p∧w.K=1+2*v.A+p∧w.M+1=v.M∧w.A+w.B+w.C=0:=by exact JZ p 4 9 [d,u,d,d,u,u,e] m
abbrev R455(p:ℕ)(v w:CV):Prop:=v.B+v.C+v.D=0∧1+v.Q≤2*v.A+p∧1+v.A+p≤v.V∧2*v.A+p=1∧w.B+v.A+p=v.V∧w.E=v.Q∧w.F+v.Q=2*v.A+p∧w.K=1+2*v.A+p∧w.M+1=v.M∧w.A+w.C=0
lemma lE{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.M∧2*v.A+p≤v.R∧1+v.Q≤2*v.A+p∧1+v.A+p≤v.V∧2*v.A+p=1):R455 p v w:=by exact ⟨g.1,g.2.2.2.2.1,g.2.2.2.2.2.1,g.2.2.2.2.2.2,JZ p 4 9 [d,u,d,d,u,u,u,l,e] m⟩
abbrev R456(p:ℕ)(v w:CV):Prop:=v.B+v.C+v.D=0∧1≤v.A∧w.C+1=2*v.A+p∧w.E=v.Q∧w.F+v.Q=2*v.A+p∧w.K=1+2*v.A+p∧w.M+1=v.M
lemma lF{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.M∧2*v.A+p≤v.R∧1+v.Q≤2*v.A+p∧2*v.A+p≤1+v.U∧2*v.A+p≤v.V∧1≤v.A):R456 p v w:=by exact ⟨g.1,g.2.2.2.2.2.2.2,JZ p 4 9 [d,u,d,d,u,u,d,u,d,e] m⟩
lemma lG{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.M∧2*v.A+p≤v.R∧1+v.Q≤2*v.A+p∧2*v.A+p≤1+v.Q+v.U∧2+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.C=v.U∧w.D+1+v.U=2*v.A+p∧w.E+2*v.A+p=1+v.Q+v.U∧w.F+v.Q=2*v.A+p∧w.K=1+2*v.A+p∧w.M+1=v.M:=by exact JZ p 4 9 [d,u,d,d,u,d,u,u,d,e] m
abbrev R458(p:ℕ)(v w:CV):Prop:=v.B+v.C+v.D=0∧2+v.Q+v.U≤2*v.A+p∧1≤v.A∧w.C=v.U∧w.D=v.Q∧w.E+1+v.Q+v.U=2*v.A+p∧w.F=1+v.U∧w.H=v.Q∧w.K=1+2*v.A+p∧w.M+1=v.M
lemma lH{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.M∧2*v.A+p≤v.R∧2+v.Q+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):R458 p v w:=by exact ⟨g.1,g.2.2.2.2.1,g.2.2.2.2.2.2,JZ p 4 9 [d,u,d,d,d,u,u,u,d,e] m⟩
lemma lI{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.M∧1+v.R≤2*v.A+p∧2*v.A+p≤v.Q∧v.U+v.V≤v.A+p∧v.A+v.V≤1):w.E=v.A+v.U+v.V∧w.H=v.R∧w.I+v.R=2*v.A+p∧w.K=1+v.R∧w.M+1=v.M∧w.A+w.B+w.C+w.D=0:=by exact JZ p 4 9 [d,d,u,u,d,e] m
lemma lJ{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.M∧1+v.R≤2*v.A+p∧2*v.A+p≤v.Q∧1+v.A+p≤v.U+v.V∧v.A+v.V≤1):w.D+v.A+p=v.U+v.V∧w.E=2*v.A+p∧w.I+v.R=2*v.A+p∧w.K=1+v.R∧w.M+1=v.M∧w.A+w.B+w.C=0:=by exact JZ p 4 9 [d,d,u,u,d,u,e] m
abbrev R461(p:ℕ)(v w:CV):Prop:=v.B+v.C+v.D=0∧1+v.R≤2*v.A+p∧1+v.A+p≤v.V∧2*v.A+p=1∧w.B+v.A+p=v.V∧w.D=v.U∧w.E=2*v.A+p∧w.I+v.R=2*v.A+p∧w.K=1+v.R∧w.M+1=v.M∧w.A+w.C=0
lemma lK{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.M∧1+v.R≤2*v.A+p∧2*v.A+p≤v.Q∧1+v.A+p≤v.V∧2*v.A+p=1):R461 p v w:=by exact ⟨g.1,g.2.2.2.1,g.2.2.2.2.2.1,g.2.2.2.2.2.2,JZ p 4 9 [d,d,u,u,d,u,u,l,e] m⟩
abbrev R462(p:ℕ)(v w:CV):Prop:=v.B+v.C+v.D=0∧1+v.R≤2*v.A+p∧1≤v.A∧w.B+2*v.A+p=v.V∧w.C+1=2*v.A+p∧w.D+2*v.A+p=1+v.U∧w.E=2*v.A+p∧w.H=v.R∧w.I+v.R=2*v.A+p∧w.K=1+v.R∧w.M+1=v.M
lemma lL{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.M∧1+v.R≤2*v.A+p∧2*v.A+p≤v.Q∧2*v.A+p≤1+v.U∧2*v.A+p≤v.V∧1≤v.A):R462 p v w:=by exact ⟨g.1,g.2.2.2.1,g.2.2.2.2.2.2.2,JZ p 4 9 [d,d,u,u,d,u,d,u,d,e] m⟩
abbrev R463(p:ℕ)(v w:CV):Prop:=v.B+v.C+v.D=0∧1+v.R≤2*v.A+p∧2+v.U≤2*v.A+p∧1≤v.A∧w.B+2*v.A+p=v.V∧w.C=v.U∧w.D+1+v.U=2*v.A+p∧w.E=1+v.U∧w.H=v.R∧w.I+v.R=2*v.A+p∧w.K=1+v.R∧w.M+1=v.M
lemma lM{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.M∧1+v.R≤2*v.A+p∧2*v.A+p≤v.Q∧2+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):R463 p v w:=by exact ⟨g.1,g.2.2.2.1,g.2.2.2.2.2.1,g.2.2.2.2.2.2.2,JZ p 4 9 [d,d,u,u,d,d,u,u,d,e] m⟩
abbrev R464(p:ℕ)(v w:CV):Prop:=v.B+v.C+v.D=0∧1+v.R≤2*v.A+p∧2*v.A+p≤v.R+v.Q∧1+v.Q≤2*v.A+p∧1≤v.A∧w.B+2*v.A+p=v.V∧w.C+1=2*v.A+p∧w.D+2*v.A+p=1+v.U∧w.E=v.Q∧w.F+v.Q=2*v.A+p∧w.H+2*v.A+p=v.R+v.Q∧w.I+v.R=2*v.A+p∧w.K=1+v.R∧w.M+1=v.M
lemma lN{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.M∧1+v.R≤2*v.A+p∧2*v.A+p≤v.R+v.Q∧1+v.Q≤2*v.A+p∧2*v.A+p≤1+v.U∧2*v.A+p≤v.V∧1≤v.A):R464 p v w:=by exact ⟨g.1,g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.1,g.2.2.2.2.2.2.2.2,JZ p 4 9 [d,d,u,d,u,u,d,u,d,e] m⟩
lemma lO{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.M∧1+v.R≤2*v.A+p∧2*v.A+p≤v.R+v.Q∧1+v.Q≤2*v.A+p∧2*v.A+p≤1+v.Q+v.U∧2+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=v.U∧w.D+1+v.U=2*v.A+p∧w.E+2*v.A+p=1+v.Q+v.U∧w.F+v.Q=2*v.A+p∧w.K=1+v.R∧w.M+1=v.M:=by exact JZ p 4 9 [d,d,u,d,u,d,u,u,d,e] m
lemma lP{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.M∧1+v.R≤2*v.A+p∧2*v.A+p≤v.R+v.Q∧2+v.Q+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=v.U∧w.D=v.Q∧w.E+1+v.Q+v.U=2*v.A+p∧w.F=1+v.U∧w.K=1+v.R∧w.M+1=v.M:=by exact JZ p 4 9 [d,d,u,d,d,u,u,u,d,e] m
lemma lQ{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.M∧v.R+v.Q+v.U+v.V≤v.A+p∧v.A+v.V≤1):w.H=v.A+v.U+v.V∧w.I=v.Q∧w.K=1+v.R∧w.M+1=v.M∧w.A+w.B+w.C+w.D+w.E+w.F=0:=by exact JZ p 4 9 [d,d,d,e] m
lemma lR{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.M∧1+v.R+v.Q≤2*v.A+p∧1+v.A+p≤v.U+v.V∧v.A+v.V≤1):w.D+v.A+p=v.U+v.V∧w.E=v.Q∧w.F=v.R∧w.H+v.R+v.Q=2*v.A+p∧w.I=v.Q∧w.K=1+v.R∧w.M+1=v.M∧w.A+w.B+w.C=0:=by exact JZ p 4 9 [d,d,d,u,u,u,e] m
lemma lS{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.M∧1+v.R+v.Q≤2*v.A+p∧1+v.A+p≤v.V∧2*v.A+p=1):w.B+v.A+p=v.V∧w.D=v.U∧w.E=v.Q∧w.F=v.R∧w.H+v.R+v.Q=2*v.A+p∧w.I=v.Q∧w.K=1+v.R∧w.M+1=v.M∧w.A+w.C=0:=by exact JZ p 4 9 [d,d,d,u,u,u,u,l,e] m
abbrev R470(p:ℕ)(v w:CV):Prop:=v.B+v.C+v.D=0∧1+v.R+v.Q≤2*v.A+p∧1≤v.A∧w.B+2*v.A+p=v.V∧w.C+1=2*v.A+p∧w.E=v.Q∧w.F=v.R∧w.H+v.R+v.Q=2*v.A+p∧w.I=v.Q∧w.K=1+v.R∧w.M+1=v.M
lemma lT{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.M∧1+v.R+v.Q≤2*v.A+p∧2*v.A+p≤1+v.U∧2*v.A+p≤v.V∧1≤v.A):R470 p v w:=by exact ⟨g.1,g.2.2.2.1,g.2.2.2.2.2.2,JZ p 4 9 [d,d,d,u,u,u,d,u,d,e] m⟩
lemma lU{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.M∧1+v.R+v.Q≤2*v.A+p∧2*v.A+p≤1+v.Q+v.U∧2+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.B+2*v.A+p=v.V∧w.C=v.U∧w.D+1+v.U=2*v.A+p∧w.E+2*v.A+p=1+v.Q+v.U∧w.F=v.R∧w.H+v.R+v.Q=2*v.A+p∧w.I=v.Q∧w.K=1+v.R∧w.M+1=v.M:=by exact JZ p 4 9 [d,d,d,u,u,d,u,u,d,e] m
lemma lV{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.M∧1+v.R+v.Q≤2*v.A+p∧2*v.A+p≤1+v.R+v.Q+v.U∧2+v.Q+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.C=v.U∧w.D=v.Q∧w.E+1+v.Q+v.U=2*v.A+p∧w.F+2*v.A+p=1+v.R+v.Q+v.U∧w.K=1+v.R∧w.M+1=v.M:=by exact JZ p 4 9 [d,d,d,u,d,u,u,u,d,e] m
lemma lW{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D=0∧1≤v.E∧1≤v.M∧2+v.R+v.Q+v.U≤2*v.A+p∧2*v.A+p≤v.V∧1≤v.A):w.C=v.U∧w.D=v.Q∧w.E=v.R∧w.F+1+v.R+v.Q+v.U=2*v.A+p∧w.K=1+v.R∧w.M+1=v.M:=by exact JZ p 4 9 [d,d,d,d,u,u,u,u,d,e] m
lemma lX{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F=0∧0=v.M∧1+2*v.A+p≤v.R+v.Q+v.U∧0=v.R∧0=v.Q∧1+v.R+v.Q≤2*v.A+p∧v.A≤0):w.C=1+v.A+v.V∧w.H=2*v.A+p+v.M∧w.A+w.B+w.E+w.F+w.I+w.K+w.M=0:=by exact JZ p 6 6 [l,l,l,u,h,h,d,e] m
lemma lY{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F=0∧1≤v.H∧0=v.R+v.Q+v.M∧v.R+v.Q+v.U≤2*v.A+p∧v.A≤0):w.F=1+v.A+v.V∧w.A+w.B+w.C+w.D+w.E+w.I+w.K+w.M=0:=by exact JZ p 6 6 [l,l,l,d,e] m
lemma lZ{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F=0∧1≤v.H∧0=v.M∧1+2*v.A+p≤v.R+v.Q∧0=v.R∧v.R+v.U+v.V≤v.A+p∧v.A+v.V≤0):w.E=1+v.A+v.U+v.V∧w.I=2*v.A+p+v.M∧w.A+w.B+w.C+w.D+w.H+w.K+w.M=0:=by exact JZ p 6 7 [l,l,u,h,d,e] m
lemma m0{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F=0∧0=v.M∧1+2*v.A+p≤v.R+v.Q∧0=v.R∧1+v.A+p≤v.R+v.U+v.V∧1+v.R+v.V≤v.A+p∧v.A+v.V≤0):w.D+v.A+p=v.R+v.U+v.V∧w.E+v.R=1+2*v.A+p∧w.I=2*v.A+p+v.M∧w.A+w.B+w.C+w.H+w.K+w.M=0:=by exact JZ p 6 7 [l,l,u,h,d,u,e] m
lemma ma{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F=0∧0=v.M∧v.R+v.Q≤2*v.A+p∧1+v.A+p≤v.R+v.Q+v.U+v.V∧0=v.R∧v.R+v.U+v.V≤v.A+p∧v.A+v.V≤0):w.E+v.A+p=v.R+v.Q+v.U+v.V∧w.H+v.R+v.Q=1+2*v.A+p∧w.I+1=v.R+v.Q+v.M∧w.A+w.B+w.C+w.D+w.F+w.K+w.M=0:=by exact JZ p 6 7 [l,l,d,u,h,e] m
lemma mb{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F=0∧1≤v.I∧0=v.M∧v.R+v.Q≤2*v.A+p∧0=v.R∧1+v.A+p≤v.R+v.U+v.V∧v.A+v.V≤0):w.D+v.A+p=v.R+v.U+v.V∧w.E=v.Q∧w.H+v.R+v.Q=1+2*v.A+p∧w.I+1=v.R+v.Q+v.M∧w.A+w.B+w.C+w.F+w.K+w.M=0:=by exact JZ p 6 7 [l,l,d,u,h,u,e] m
lemma mc{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F=0∧1≤v.H∧0=v.M∧1+2*v.A+p≤v.R∧2*v.A+p≤v.Q∧v.U+v.V≤v.A+p∧v.A+v.V≤0):w.E=v.A+v.U+v.V∧w.H=1+2*v.A+p∧w.I+1+2*v.A+p=v.R∧w.K=2*v.A+p+v.M∧w.A+w.B+w.C+w.D+w.M=0:=by exact JZ p 6 8 [l,u,d,u,d,e] m
lemma me{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F=0∧0=v.M∧1+2*v.A+p≤v.R∧2*v.A+p≤v.Q∧1≤2*v.A+p∧1+v.A+p≤v.U+v.V∧v.A+v.V≤0):w.D+v.A+p=v.U+v.V∧w.E=2*v.A+p∧w.H=1+2*v.A+p∧w.K=2*v.A+p+v.M∧w.A+w.B+w.C+w.M=0:=by exact JZ p 6 8 [l,u,d,u,d,u,e] m
lemma mf{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F=0∧1≤v.H∧0=v.M∧1+2*v.A+p≤v.R∧v.Q+v.U+v.V≤v.A+p∧v.A+v.V≤0):w.F=v.A+v.U+v.V∧w.A+w.B+w.C+w.D+w.E+w.M=0:=by exact JZ p 6 8 [l,u,d,d,e] m
lemma mg{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F=0∧0=v.M∧1+2*v.A+p≤v.R∧1+v.Q≤2*v.A+p∧1+v.A+p≤v.Q+v.U+v.V∧0=v.Q∧v.A+v.V≤0):w.D+v.A+p=v.Q+v.U+v.V∧w.F+v.Q=2*v.A+p∧w.H=1+v.Q∧w.K=2*v.A+p+v.M∧w.A+w.B+w.C+w.E+w.M=0:=by exact JZ p 6 8 [l,u,d,d,u,h,e] m
lemma mh{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F=0∧1≤v.H∧1≤v.K∧0=v.M∧v.R≤2*v.A+p∧2*v.A+p≤v.Q∧v.U+v.V≤v.A+p∧v.A+v.V≤0):w.E=v.A+v.U+v.V∧w.H=v.R∧w.I+v.R=1+2*v.A+p∧w.K+1=v.R+v.M∧w.A+w.B+w.C+w.D+w.M=0:=by exact JZ p 6 8 [l,d,u,u,d,e] m
lemma mi{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F=0∧1≤v.K∧0=v.M∧v.R≤2*v.A+p∧2*v.A+p≤v.Q∧1+v.A+p≤v.U+v.V∧v.A+v.V≤0):w.D+v.A+p=v.U+v.V∧w.E=2*v.A+p∧w.H=v.R∧w.I+v.R=1+2*v.A+p∧w.K+1=v.R+v.M∧w.A+w.B+w.C+w.M=0:=by exact JZ p 6 8 [l,d,u,u,d,u,e] m
lemma mj{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F=0∧1≤v.H∧0=v.M∧v.R≤2*v.A+p∧2*v.A+p≤v.R+v.Q∧v.Q+v.U+v.V≤v.A+p∧v.A+v.V≤0):w.F=v.A+v.U+v.V∧w.A+w.B+w.C+w.D+w.E+w.M=0:=by exact JZ p 6 8 [l,d,u,d,e] m
lemma ml{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F=0∧1≤v.K∧0=v.M∧v.R≤2*v.A+p∧2*v.A+p≤v.R+v.Q∧1+v.A+p≤v.Q+v.U+v.V∧0=v.Q∧v.A+v.V≤0):w.D+v.A+p=v.Q+v.U+v.V∧w.F+v.Q=2*v.A+p∧w.H+2*v.A+p=v.R+v.Q∧w.I+v.R=1+2*v.A+p∧w.K+1=v.R+v.M∧w.A+w.B+w.C+w.E+w.M=0:=by exact JZ p 6 8 [l,d,u,d,u,h,e] m
lemma mm{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F=0∧1≤v.H∧1≤v.M∧2*v.A+p≤v.R∧2*v.A+p≤v.Q∧v.U+v.V≤v.A+p∧v.A+v.V≤0):w.E=v.A+v.U+v.V∧w.H=2*v.A+p∧w.K=1+2*v.A+p∧w.M+1=v.M∧w.A+w.B+w.C+w.D=0:=by exact JZ p 6 9 [d,u,d,u,d,e] m
lemma mn{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F=0∧1≤v.M∧2*v.A+p≤v.R∧1≤2*v.A+p∧2*v.A+p≤v.Q∧1+v.A+p≤v.U+v.V∧v.A+v.V≤0):w.D+v.A+p=v.U+v.V∧w.E=2*v.A+p∧w.H=2*v.A+p∧w.K=1+2*v.A+p∧w.M+1=v.M∧w.A+w.B+w.C=0:=by exact JZ p 6 9 [d,u,d,u,d,u,e] m
lemma mo{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F=0∧1≤v.H∧1≤v.M∧2*v.A+p≤v.R∧v.Q+v.U+v.V≤v.A+p∧v.A+v.V≤0):w.F=v.A+v.U+v.V∧w.A+w.B+w.C+w.D+w.E=0:=by exact JZ p 6 9 [d,u,d,d,e] m
lemma mp{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F=0∧1≤v.M∧2*v.A+p≤v.R∧1≤2*v.A+p∧1+v.A+p≤v.Q+v.U+v.V∧0=v.Q∧v.A+v.V≤0):w.D+v.A+p=v.Q+v.U+v.V∧w.F+v.Q=2*v.A+p∧w.K=1+2*v.A+p∧w.M+1=v.M∧w.A+w.B+w.C+w.E=0:=by exact JZ p 6 9 [d,u,d,d,u,h,e] m
lemma mq{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F=0∧1≤v.H∧1≤v.M∧2*v.A+p≤v.R+v.Q∧0=v.R∧v.R+v.U+v.V≤v.A+p∧v.A+v.V≤0):w.E=v.A+v.U+v.V∧w.I+v.R=2*v.A+p∧w.K=1+v.R∧w.M+1=v.M∧w.A+w.B+w.C+w.D+w.H=0:=by exact JZ p 6 9 [d,d,u,h,d,e] m
lemma mr{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F=0∧1≤v.M∧1+v.R≤2*v.A+p∧2*v.A+p≤v.R+v.Q∧0=v.R∧1+v.A+p≤v.R+v.U+v.V∧v.A+v.V≤0):w.D+v.A+p=v.R+v.U+v.V∧w.E+v.R=2*v.A+p∧w.I+v.R=2*v.A+p∧w.K=1+v.R∧w.M+1=v.M∧w.A+w.B+w.C+w.H=0:=by exact JZ p 6 9 [d,d,u,h,d,u,e] m
lemma ms{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F=0∧1≤v.H∧1≤v.M∧v.R+v.Q+v.U+v.V≤v.A+p∧v.A+v.V≤0):w.H=v.A+v.U+v.V∧w.I=v.Q∧w.K=1+v.R∧w.M+1=v.M∧w.A+w.B+w.C+w.D+w.E+w.F=0:=by exact JZ p 6 9 [d,d,d,e] m
lemma mt{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F=0∧1≤v.M∧1+v.R≤2*v.A+p∧1+v.A+p≤v.R+v.Q+v.U+v.V∧0=v.R∧0=v.Q∧v.A+v.V≤0):w.D+v.A+p=v.R+v.Q+v.U+v.V∧w.H+v.R+v.Q=2*v.A+p∧w.I=v.Q∧w.K=1+v.R∧w.M+1=v.M∧w.A+w.B+w.C+w.E+w.F=0:=by exact JZ p 6 9 [d,d,d,u,h,h,e] m
lemma mu{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F+v.H=0∧0=v.M∧1+2*v.A+p≤v.R+v.Q∧0=v.R∧1+v.R≤2*v.A+p∧v.A+v.V≤0):w.E=1+v.A+v.U+v.V∧w.I=2*v.A+p+v.M∧w.A+w.B+w.C+w.D+w.H+w.K+w.M=0:=by exact JZ p 7 7 [l,l,u,h,d,e] m
lemma mv{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F+v.H=0∧1≤v.I∧0=v.R+v.M∧v.R+v.Q≤2*v.A+p∧v.A+v.V≤0):w.H=1+v.A+v.U+v.V∧w.I+1=v.R+v.Q+v.M∧w.A+w.B+w.C+w.D+w.E+w.F+w.K+w.M=0:=by exact JZ p 7 7 [l,l,d,e] m
lemma mw{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F+v.H=0∧1≤v.I∧0=v.M∧1+2*v.A+p≤v.R∧v.Q+v.U+v.V≤v.A+p∧v.A+v.U+v.V≤0):w.H=1+v.A+v.Q+v.U+v.V∧w.I+1+2*v.A+p=v.R∧w.K=2*v.A+p+v.M∧w.A+w.B+w.C+w.D+w.E+w.F+w.M=0:=by exact JZ p 7 8 [l,u,d,e] m
lemma mx{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F+v.H=0∧0=v.M∧1+2*v.A+p≤v.R∧1+v.A+p≤v.Q+v.U+v.V∧1+v.U+v.V≤v.A+p∧v.A+v.U+v.V≤0):w.F+v.A+p=v.Q+v.U+v.V∧w.A+w.B+w.C+w.D+w.E+w.M=0:=by exact JZ p 7 8 [l,u,d,u,e] m
lemma my{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F+v.H=0∧0=v.M∧v.R≤2*v.A+p∧1+v.A+p≤v.R+v.Q+v.U+v.V∧v.Q+v.U+v.V≤v.A+p∧v.A+v.U+v.V≤0):w.H+v.A+p=v.R+v.Q+v.U+v.V∧w.I+v.R=1+2*v.A+p∧w.K+1=v.R+v.M∧w.A+w.B+w.C+w.D+w.E+w.F+w.M=0:=by exact JZ p 7 8 [l,d,u,e] m
lemma mz{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F+v.H=0∧1≤v.K∧0=v.M∧v.R≤2*v.A+p∧1+v.A+p≤v.Q+v.U+v.V∧v.A+v.U+v.V≤0):w.F+v.A+p=v.Q+v.U+v.V∧w.A+w.B+w.C+w.D+w.E+w.M=0:=by exact JZ p 7 8 [l,d,u,u,e] m
lemma mA{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F+v.H=0∧1≤v.I∧1≤v.M∧2*v.A+p≤v.R∧v.Q+v.U+v.V≤v.A+p∧v.A+v.U+v.V≤0):w.H=v.A+v.Q+v.U+v.V∧w.K=1+2*v.A+p∧w.M+1=v.M∧w.A+w.B+w.C+w.D+w.E+w.F=0:=by exact JZ p 7 9 [d,u,d,e] m
lemma mB{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F+v.H=0∧1≤v.M∧2*v.A+p≤v.R∧1≤2*v.A+p∧1+v.A+p≤v.Q+v.U+v.V∧v.A+v.U+v.V≤0):w.F+v.A+p=v.Q+v.U+v.V∧w.A+w.B+w.C+w.D+w.E=0:=by exact JZ p 7 9 [d,u,d,u,e] m
lemma mC{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F+v.H=0∧1≤v.I∧1≤v.M∧v.R+v.Q+v.U+v.V≤v.A+p∧v.A+v.U+v.V≤0):w.I=v.A+v.Q+v.U+v.V∧w.K=1+v.R∧w.M+1=v.M∧w.A+w.B+w.C+w.D+w.E+w.F+w.H=0:=by exact JZ p 7 9 [d,d,e] m
lemma mD{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F+v.H=0∧1≤v.M∧1+v.R≤2*v.A+p∧1+v.A+p≤v.R+v.Q+v.U+v.V∧0=v.R∧v.A+v.U+v.V≤0):w.F+v.A+p=v.R+v.Q+v.U+v.V∧w.A+w.B+w.C+w.D+w.E+w.H=0:=by exact JZ p 7 9 [d,d,u,h,e] m
lemma mE{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F+v.H+v.I=0∧0=v.M∧1+2*v.A+p≤v.R∧1≤2*v.A+p∧v.A+v.U+v.V≤0):w.H=1+v.A+v.Q+v.U+v.V∧w.I+1+2*v.A+p=v.R∧w.K=2*v.A+p+v.M∧w.A+w.B+w.C+w.D+w.E+w.F+w.M=0:=by exact JZ p 8 8 [l,u,d,e] m
lemma mF{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F+v.H+v.I=0∧1≤v.K∧0=v.M∧v.R≤2*v.A+p∧v.A+v.U+v.V≤0):w.I=1+v.A+v.Q+v.U+v.V∧w.K+1=v.R+v.M∧w.A+w.B+w.C+w.D+w.E+w.F+w.H+w.M=0:=by exact JZ p 8 8 [l,d,e] m
lemma mG{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F+v.H+v.I=0∧1≤v.K∧1≤v.M∧v.R+v.Q+v.U+v.V≤v.A+p∧v.A+v.Q+v.U+v.V≤0):w.K=1+v.A+v.R+v.Q+v.U+v.V∧w.M+1=v.M∧w.A+w.B+w.C+w.D+w.E+w.F+w.H+w.I=0:=by exact JZ p 8 9 [d,e] m
lemma mH{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F+v.H+v.I=0∧1≤v.M∧1+v.A+p≤v.R+v.Q+v.U+v.V∧1+v.Q+v.U+v.V≤v.A+p∧v.A+v.Q+v.U+v.V≤0):w.I+v.A+p=v.R+v.Q+v.U+v.V∧w.K=1+2*v.A+p∧w.M+1=v.M∧w.A+w.B+w.C+w.D+w.E+w.F+w.H=0:=by exact JZ p 8 9 [d,u,e] m
lemma mI{p:ℕ}{v w:CV}(m:NS p v w)(g:v.B+v.C+v.D+v.E+v.F+v.H+v.I+v.K=0∧1≤v.M∧1≤2*v.A+p∧v.A+v.Q+v.U+v.V≤0):w.K=1+v.A+v.R+v.Q+v.U+v.V∧w.M+1=v.M∧w.A+w.B+w.C+w.D+w.E+w.F+w.H+w.I=0:=by exact JZ p 9 9 [d,e] m
set_option maxHeartbeats 0 in
lemma h4x0{p:ℕ}{a b c g k:CVec}(_c:CycH4_1 p a b c g k)(hne:c≠b)(_0:R181 p a b):False:=by
 have ⟨⟨_,_,h1,h2,h3,h4,h5,E⟩,F⟩:=_c
 by_cases H:2*b.A+p≤b.R
 ·by_cases I:2*b.A+p≤b.U
  ·have K:=dM h2 (q5 F H E _0 I);have M:=dM h3 (q4 F K E _0);have N:=dM h4 (q4 F M E _0);have O:=dM h5 (q4 F N E _0);exact q3 F _0 O
  ·have K:=dP h2 (q5 F H E _0 I)
   by_cases M:2*c.A+p≤c.Q
   ·have N:=dM h3 (q5 F E K M _0);have O:=dM h4 (q4 F N E _0);have S:=dM h5 (q4 F O E _0);exact q3 F _0 S
   ·have N:=dS h3 (q5 F E K M _0);have O:=dM h4 (q5 F E N K _0);exact q4 E F N O
 ·by_cases I:2*b.A+p≤b.U
  ·have K:=dX h2 (q5 F H E _0 I)
   by_cases M:2*c.A+p≤c.R
   ·by_cases N:2*c.A+p≤c.U
    ·have O:=dM h3 (q6 F M E K N _0);have S:=dM h4 (q4 F O E _0);have T:=dM h5 (q4 F S E _0);exact q3 F _0 T
    ·have O:=dP h3 (q6 F M E K N _0)
     by_cases S:2*g.A+p≤g.Q
     ·have T:=dM h4 (q6 F E O S K _0);have W:=dM h5 (q4 F T E _0);exact q3 F _0 W
     ·have T:=dS h4 (q6 F E O S K _0);have W:=dM h5 (q5 F E T O _0);exact q3 F _0 W
   ·by_cases N:2*c.A+p≤c.U
    ·have O:=dX h3 (q6 F M E K N _0)
     by_cases S:2*g.A+p≤g.U
     ·have T:=dM h4 (q6 F E _0 K O S);have W:=dM h5 (q4 F T E _0);exact q3 F _0 W
     ·have T:=dP h4 (q6 F E _0 K O S)
      by_cases W:2*k.A+p≤k.Q
      ·have X:=dM h5 (q6 F E T W O _0);exact q3 F _0 X
      ·have X:=dS h5 (q6 F E T W O _0);exact q3 F _0 X
    ·have O:=dY h3 (q6 F M E K N _0)
     by_cases S:2*g.A+p≤g.Q
     ·by_cases T:2*g.A+p≤g.U
      ·have W:=dM h4 (q7 F E _0 K O S T);have X:=dM h5 (q4 F W E _0);exact q3 F _0 X
      ·have W:=dP h4 (q7 F E _0 K O S T)
       by_cases X:2*k.A+p≤k.Q
       ·have Y:=dM h5 (q6 F E W X O _0);exact q3 F _0 Y
       ·have Y:=dS h5 (q6 F E W X O _0);exact q3 F _0 Y
     ·have T:=dS h4 (q6 F E _0 K O S);have W:=dM h5 (q5 F E T O _0);exact q3 F _0 W
  ·have K:=dY h2 (q5 F H E _0 I)
   by_cases M:2*c.A+p≤c.R
   ·by_cases N:2*c.A+p≤c.Q
    ·by_cases O:2*c.A+p≤c.U
     ·have S:=dM h3 (q7 F M N O E _0 K);have T:=dM h4 (q4 F S E _0);exact q5 E F K S T
     ·have S:=dP h3 (q7 F M N O E _0 K)
      by_cases T:2*g.A+p≤g.Q
      ·have W:=dM h4 (q6 F E S T K _0);exact q5 E F K S W
      ·have W:=dS h4 (q6 F E S T K _0);exact q5 E F K S W
    ·have O:=dS h3 (q6 F M N E K _0);have S:=dM h4 (q5 F E O K _0);exact q4 E F O S
   ·by_cases N:2*c.A+p≤c.Q
    ·by_cases O:2*c.A+p≤c.U
     ·have S:=dX h3 (q7 F M N O E _0 K)
      by_cases T:2*g.A+p≤g.R
      ·have W:=dP h4 (q7 F T E S K M _0);exact q5 E F K S W
      ·have W:=dY h4 (q7 F T E S K M _0);exact q5 E F K S W
     ·have S:=dY h3 (q7 F M N O E _0 K)
      by_cases T:2*g.A+p≤g.R
      ·by_cases W:2*g.A+p≤g.Q
       ·by_cases X:2*g.A+p≤g.U
        ·have Y:=dM h4 (q8 F T W X E K S _0);exact q5 E F K S Y
        ·have Y:=dP h4 (q8 F T W X E K S _0);exact q5 E F K S Y
       ·have X:=dS h4 (q7 F T W E S K _0);exact q5 E F K S X
      ·have W:=dY h4 (q6 F T E _0 K S);exact q5 E F K S W
    ·have O:=dZ h3 (q6 F M E K N _0)
     by_cases S:2*g.A+p≤g.R
     ·have T:=dP h4 (q7 F S E O K M _0);exact q4 E F O T
     ·have T:=dY h4 (q7 F S E O K M _0);exact q4 E F O T
set_option maxHeartbeats 0 in
lemma h4x1{p:ℕ}{a b c g k:CVec}(_c:CycH4_1 p a b c g k)(hne:c≠b)(_0:R182 p a b):False:=by
 have ⟨⟨_,_,h1,h2,h3,h4,h5,E⟩,F⟩:=_c
 by_cases H:2*b.A+p≤b.V
 ·by_cases I:2*b.A+p≤b.R
  ·by_cases K:2*b.A+p≤b.Q
   ·by_cases M:2*b.A+p≤b.U
    ·have N:=dM h2 (q7 F I K M H E _0);have O:=dM h3 (q4 F N E _0);exact q5 E F _0 N O
    ·have N:=dP h2 (q7 F I K M H E _0)
     by_cases O:2*c.A+p≤c.Q
     ·have S:=dM h3 (q5 F E N O _0);exact q5 E F _0 N S
     ·have S:=dS h3 (q5 F E N O _0);exact q5 E F _0 N S
   ·have M:=dS h2 (q6 F I K E _0 H);have N:=dM h3 (q4 F E M _0);exact q4 E F M N
  ·by_cases K:2*b.A+p≤b.Q
   ·by_cases M:2*b.A+p≤b.U
    ·have N:=dX h2 (q7 F I K M H E _0)
     by_cases O:2*c.A+p≤c.R
     ·have S:=dP h3 (q6 F O E N _0 I);exact q5 E F _0 N S
     ·have S:=dY h3 (q6 F O E N _0 I);exact q5 E F _0 N S
    ·have N:=dY h2 (q7 F I K M H E _0)
     by_cases O:2*c.A+p≤c.R
     ·by_cases S:2*c.A+p≤c.Q
      ·by_cases T:2*c.A+p≤c.U
       ·have W:=dM h3 (q7 F O S T E _0 N);exact q5 E F _0 N W
       ·have W:=dP h3 (q7 F O S T E _0 N);exact q5 E F _0 N W
      ·have T:=dS h3 (q6 F O S E N _0);exact q5 E F _0 N T
     ·by_cases S:2*c.A+p≤c.Q
      ·by_cases T:2*c.A+p≤c.U
       ·have W:=dX h3 (q7 F O S T E _0 N);exact q5 E F _0 N W
       ·have W:=dY h3 (q7 F O S T E _0 N);exact q5 E F _0 N W
      ·have T:=dZ h3 (q6 F O E N S _0);exact q5 E F _0 N T
   ·have M:=dZ h2 (q6 F I E _0 K H)
    by_cases N:2*c.A+p≤c.R
    ·have O:=dP h3 (q6 F N E M _0 I);exact q4 E F M O
    ·have O:=dY h3 (q6 F N E M _0 I);exact q4 E F M O
 ·by_cases I:b.V≤0
  ·by_cases K:2*b.A+p≤b.R
   ·have M:=el h2 (q5 F K E _0 I);exact q2 F M
   ·have M:=en h2 (q5 F K E _0 I);exact q2 F M
  ·exact ck p 1 9 5 h2 (q1 E) (kc5 F E _0 H I)
set_option maxHeartbeats 0 in
lemma h4x2{p:ℕ}{a b c g k:CVec}(_c:CycH4_2 p a b c g k)(_n5:No5All a b c g k)(hne14:k≠b)(_0:R280 p a b):False:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤b.D
 ·by_cases K:2*b.A+p≤1+b.Q
  ·by_cases M:2*b.A+p≤b.U
   ·have N:=iZ h2 (q6 _0 I H F K M)
    by_cases O:2*c.A+p≤c.V
    ·have S:=fx h3 (q5 H N _0 F O)
     by_cases T:2*g.A+p≤g.U
     ·have W:=fx h4 (q6 H S _0 N F T);exact q5 F H N S W
     ·have W:=fy h4 (q6 H S _0 N F T);exact q5 F H N S W
    ·exact ck p 2 8 5 h3 (q1 F) (kc5 H N _0 F O)
   ·have N:=j0 h2 (q6 _0 I H F K M)
    by_cases O:2*c.A+p≤c.V
    ·by_cases S:2*c.A+p≤c.Q
     ·have T:=fx h3 (q6 H N _0 F S O);have W:=fx h4 (q5 H T _0 N F);have X:=fy h5 (q6 H W F N T _0);exact q2 _0 X
     ·have T:=fz h3 (q6 H N F S _0 O);have W:=fx h4 (q6 H E F T N _0);have X:=fy h5 (q6 H W N T F _0);exact q2 _0 X
    ·exact ck p 2 8 5 h3 (q1 F) (kc5 H N _0 F O)
  ·by_cases M:2*b.A+p≤b.Q+b.U
   ·by_cases N:2*b.A+p≤b.U
    ·have O:=j1 h2 (q6 _0 I H F K N);exact ck p 2 8 5 h3 (q1 F) (kc4 H O _0 F)
    ·have O:=j2 h2 (q7 _0 I H F K M N);exact ck p 2 8 5 h3 (q1 F) (kc6 H O _0 F N I)
   ·have N:=j3 h2 (q5 _0 I H F M);exact ck p 2 8 5 h3 (q1 F) (kc5 H N _0 F I)
 ·by_cases K:2*b.A+p≤b.Q
  ·by_cases M:2*b.A+p≤1+b.U
   ·have N:=lj h2 (q6 _0 I H F K M);have O:=fx h3 (q4 H F _0 N);have S:=fy h4 (q6 H O _0 N F I);have T:=fx h5 (q6 H F N O S _0);exact q2 _0 T
   ·have N:=lk h2 (q6 _0 I H F K M)
    by_cases O:2*c.A+p≤c.V
    ·have S:=fz h3 (q5 H _0 N F O);have T:=fy h4 (q6 H E F S _0 N);have W:=fx h5 (q6 H F _0 N S T);exact q2 _0 W
    ·exact ck p 2 8 5 h3 (q1 F) (kc5 H _0 N F O)
  ·by_cases M:2*b.A+p≤1+b.Q+b.U
   ·by_cases N:2*b.A+p≤1+b.U
    ·have O:=lo h2 (q6 _0 I H F K N)
     have S:=fy h3 (q4 H O _0 F)
     by_cases T:1≤g.C
     ·exact ck p 2 8 5 h4 (q1 F) (kc6 H T _0 O S F)
     ·by_cases W:2*g.A+p≤1+g.Q
      ·have X:=jg h4 (q7 H T S _0 O F W);exact ck p 3 7 5 h5 (q1 F) (kc5 X S F H _0)
      ·have X:=jh h4 (q7 H T S F W _0 O);exact ck p 3 8 5 h5 (q1 F) (kc6 X F S H W _0)
    ·have O:=lp h2 (q7 _0 I H F K M N);exact ck p 2 8 5 h3 (q1 F) (kc5 H _0 O F N)
   ·have N:=lq h2 (q5 _0 I H F M)
    by_cases O:2*c.A+p≤c.V
    ·have S:=fB h3 (q6 H _0 N F M O);exact ck p 3 8 5 h4 (q1 F) (kc6 F H _0 N S M)
    ·exact ck p 2 8 5 h3 (q1 F) (kc5 H _0 N F O)
set_option maxHeartbeats 0 in
lemma h4x3{p:ℕ}{a b c g k:CVec}(_c:CycH4_2 p a b c g k)(_n5:No5All a b c g k)(hne14:k≠b)(_0:R355 p a b):False:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤b.K
 ·by_cases K:2*b.A+p≤b.V
  ·by_cases M:2*b.A+p≤b.Q
   ·by_cases N:2*b.A+p≤b.U
    ·have O:=fx h2 (q7 H _0 I F M N K)
     by_cases S:2*c.A+p≤c.U
     ·have T:=fx h3 (q6 H O I F S _0);have W:=fy h4 (q5 H T F _0 O);exact q5 F H O T W
     ·have T:=fy h3 (q6 H O I F S _0);have W:=fy h4 (q5 H F _0 O T);exact q5 F H O T W
    ·have O:=fy h2 (q7 H _0 I F M N K);have S:=fy h3 (q5 H _0 O I F);exact q5 F H _0 O S
   ·have N:=fz h2 (q5 H _0 F M K)
    by_cases O:2*c.A+p≤c.U
    ·have S:=fx h3 (q6 H E F N _0 O);have T:=fy h4 (q5 H S _0 N F);exact q5 F H N S T
    ·have S:=fy h3 (q6 H E F N _0 O);have T:=fy h4 (q5 H F _0 N S);exact q5 F H N S T
  ·by_cases M:b.V≤0
   ·by_cases N:2*b.A+p≤b.Q
    ·have O:=fK h2 (q6 H _0 I F N M)
     by_cases S:2*c.A+p≤c.U
     ·have T:=iZ h3 (q7 O H _0 I M F S);exact ck p 2 7 5 h4 (q1 F) (kc5 H T O F _0)
     ·have T:=j0 h3 (q7 O H _0 I M F S);exact ck p 2 7 5 h4 (q1 F) (kc5 H T O F _0)
    ·have O:=fL h2 (q5 H _0 F N M)
     by_cases S:2*c.A+p≤c.U
     ·have T:=j1 h3 (q6 O F _0 H N S);exact ck p 2 8 5 h4 (q1 F) (kc6 H T F _0 N O)
     ·have T:=j2 h3 (q6 O F _0 H N S);exact ck p 2 8 5 h4 (q1 F) (kc6 H T F _0 N O)
   ·exact ck p 2 8 5 h2 (q1 F) (kc6 H _0 I F K M)
 ·by_cases K:2*b.A+p≤b.V
  ·by_cases M:2*b.A+p≤b.R+b.U
   ·have N:=fd h2 (q6 _0 H F I M K);have O:=fy h3 (q5 H N F _0 I);exact q5 F H I N O
   ·have N:=fe h2 (q6 _0 H F I M K);have O:=fy h3 (q4 H _0 N F);exact q5 F H _0 N O
  ·by_cases M:b.V≤0
   ·have N:=fk h2 (q5 _0 H F I M);have O:=lp h3 (q5 F H _0 I N);exact q5 F H I N O
   ·exact ck p 2 7 5 h2 (q1 F) (kc6 H _0 I F K M)
set_option maxHeartbeats 0 in
lemma h4x4{p:ℕ}{a b c g k:CVec}(_c:CycH4_2 p a b c g k)(_n5:No5All a b c g k)(hne14:k≠b)(_0:R371 p a b):False:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤b.D
 ·by_cases K:1≤b.K
  ·by_cases M:2*b.A+p≤b.V
   ·by_cases N:2*b.A+p≤1+b.Q
    ·by_cases O:2*b.A+p≤b.U
     ·have S:=iZ h2 (q8 _0 I K H F N O M);exact ck p 2 7 5 h3 (q1 F) (kc4 H S F _0)
     ·have S:=j0 h2 (q8 _0 I K H F N O M);exact ck p 2 7 5 h3 (q1 F) (kc4 H S F _0)
    ·by_cases O:2*b.A+p≤b.U
     ·have S:=j1 h2 (q7 _0 I H F N O M);exact ck p 2 8 5 h3 (q1 F) (kc5 H S F _0 N)
     ·have S:=j2 h2 (q7 _0 I H F N O M);exact ck p 2 8 5 h3 (q1 F) (kc6 H S F _0 N O)
   ·exact ck p 3 8 5 h2 (q1 F) (kc6 _0 I H K F M)
  ·by_cases M:2*b.A+p≤b.V
   ·by_cases N:2*b.A+p≤b.R+b.U
    ·have O:=iH h2 (q7 _0 I H F K N M)
     by_cases S:2*c.A+p≤c.R+c.U
     ·have T:=fd h3 (q7 F H _0 O E S K)
      by_cases W:2*g.A+p≤g.U
      ·have X:=fx h4 (q6 H T F _0 O W);exact q5 F H O T X
      ·have X:=fy h4 (q6 H T F _0 O W);exact q5 F H O T X
     ·have T:=fe h3 (q7 F H _0 O E S K)
      by_cases W:1≤g.C
      ·have X:=fy h4 (q7 H W T F _0 O K);exact q6 F H K O T X
      ·have X:=iZ h4 (q8 H W S T F O K _0);exact ck p 2 7 5 h5 (q1 F) (kc5 H X F T _0)
    ·have O:=iI h2 (q7 _0 I H F K N M);exact ck p 2 7 5 h3 (q1 F) (kc6 H _0 O E F N)
   ·exact ck p 3 7 5 h2 (q1 F) (kc6 _0 I H K F M)
 ·by_cases K:1≤b.K
  ·by_cases M:2*b.A+p≤b.V
   ·by_cases N:2*b.A+p≤1+b.U
    ·have O:=lo h2 (q7 _0 I H F K N M)
     by_cases S:1≤c.K
     ·have T:=fy h3 (q5 H O S F _0)
      by_cases W:1≤g.C
      ·exact ck p 2 8 5 h4 (q1 F) (kc7 H W S T F _0 O)
      ·exact ck p 3 8 5 h4 (q1 F) (kc7 H W T S F _0 O)
     ·have T:=fe h3 (q5 O H F S _0)
      by_cases W:1≤g.C
      ·have X:=fy h4 (q6 H W T F O _0);exact ck p 2 8 5 h5 (q1 F) (kc6 H F O T X _0)
      ·exact ck p 3 8 5 h4 (q1 F) (kc6 H W _0 O T F)
    ·have O:=lp h2 (q7 _0 I H F K N M)
     by_cases S:1≤c.K
     ·exact ck p 2 8 5 h3 (q1 F) (kc6 H _0 O S F N)
     ·exact ck p 2 7 5 h3 (q1 F) (kc6 H _0 O S F N)
   ·exact ck p 4 8 5 h2 (q1 F) (kc6 _0 I H K F M)
  ·by_cases M:2*b.A+p≤b.V
   ·by_cases N:2*b.A+p≤1+b.R+b.U
    ·have O:=l2 h2 (q7 _0 I H F K N M);have S:=fg h3 (q6 F _0 K O H I);exact ck p 2 8 5 h4 (q1 F) (kc7 H F _0 O S I K)
    ·have O:=l3 h2 (q7 _0 I H F K N M);exact ck p 2 7 5 h3 (q1 F) (kc5 H _0 O F N)
   ·exact ck p 4 7 5 h2 (q1 F) (kc6 _0 I H K F M)
set_option maxHeartbeats 0 in
lemma h4x5{p:ℕ}{a b c g k:CVec}(_c:CycH4_2 p a b c g k)(_n5:No5All a b c g k)(hne14:k≠b)(_0:R432 p a b):False:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤b.C
 ·by_cases K:2*b.A+p≤b.V
  ·by_cases M:2*b.A+p≤b.Q
   ·have N:=ft h2 (q6 H I F _0 M K)
    by_cases O:2*c.A+p≤c.V
    ·have S:=fu h3 (q5 H _0 N F O);have T:=fq h4 (q6 H E F S N _0);have W:=fq h5 (q5 H E F T _0);exact q3 F _0 W
    ·exact ck p 2 8 5 h3 (q1 F) (kc6 H _0 N E F O)
   ·by_cases N:2*b.A+p≤b.Q+b.U
    ·have O:=fv h2 (q7 H I F _0 M N K);exact ck p 2 8 5 h3 (q1 F) (kc5 H _0 O E F)
    ·have O:=fw h2 (q6 H I F _0 N K);exact ck p 2 8 5 h3 (q1 F) (kc6 H _0 O E F I)
  ·exact ck p 2 8 5 h2 (q1 F) (kc5 H I _0 F K)
 ·by_cases K:1≤b.D
  ·exact ck p 3 8 5 h2 (q1 F) (kc5 H I K _0 F)
  ·by_cases M:2*b.A+p≤b.Q
   ·by_cases N:2*b.A+p≤1+b.U
    ·have O:=lj h2 (q7 H I K _0 F M N);have S:=fx h3 (q4 H F _0 O);have T:=fy h4 (q6 H S _0 O F K);have W:=fx h5 (q6 H F O S T _0);exact q2 _0 W
    ·have O:=lk h2 (q7 H I K _0 F M N)
     by_cases S:2*c.A+p≤c.V
     ·have T:=fz h3 (q5 H _0 O F S);have W:=fy h4 (q6 H E F T _0 O);have X:=fx h5 (q6 H F _0 O T W);exact q2 _0 X
     ·exact ck p 2 8 5 h3 (q1 F) (kc5 H _0 O F S)
   ·by_cases N:2*b.A+p≤1+b.Q+b.U
    ·by_cases O:2*b.A+p≤1+b.U
     ·have S:=lo h2 (q7 H I K _0 F M O)
      have T:=fy h3 (q4 H S _0 F)
      by_cases W:1≤g.C
      ·exact ck p 2 8 5 h4 (q1 F) (kc6 H W _0 S T F)
      ·have X:=jg h4 (q8 H W T _0 S F K O);exact ck p 3 7 5 h5 (q1 F) (kc5 X T F H _0)
     ·have S:=lp h2 (q8 H I K _0 F M N O);exact ck p 2 8 5 h3 (q1 F) (kc5 H _0 S F O)
    ·have O:=lq h2 (q6 H I K _0 F N)
     by_cases S:2*c.A+p≤c.V
     ·have T:=fB h3 (q6 H _0 O F N S);exact ck p 3 8 5 h4 (q1 F) (kc6 F H _0 O T N)
     ·exact ck p 2 8 5 h3 (q1 F) (kc5 H _0 O F S)
set_option maxHeartbeats 0 in
lemma h4x6{p:ℕ}{a b c g k:CVec}(_c:CycH4_2 p a b c g k)(_n5:No5All a b c g k)(hne14:k≠b)(_0:R437 p a b):False:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤b.C
 ·by_cases K:1≤b.K
  ·by_cases M:2*b.A+p≤b.V
   ·by_cases N:2*b.A+p≤b.Q
    ·by_cases O:2*b.A+p≤b.U
     ·have S:=fx h2 (q8 H I K F _0 N O M);have T:=fy h3 (q5 H S F _0 I);have W:=fx h4 (q6 H F _0 I S T);have X:=fy h5 (q7 H W F _0 I S T);exact q2 _0 X
     ·have S:=fy h2 (q8 H I K F _0 N O M);have T:=fy h3 (q5 H _0 S K F);have W:=fy h4 (q6 H S T K F _0);have X:=fy h5 (q7 H T W K S F _0);exact q2 _0 X
    ·have O:=fz h2 (q6 H I F _0 N M);have S:=fy h3 (q6 H E F O _0 I);have T:=fx h4 (q6 H F _0 I O S);have W:=fy h5 (q7 H T _0 I O S F);exact q2 _0 W
   ·exact ck p 2 8 5 h2 (q1 F) (kc6 H I K F _0 M)
  ·by_cases M:2*b.A+p≤b.V
   ·have N:=fe h2 (q6 I _0 H F K M);have O:=fy h3 (q4 H _0 N F);exact ck p 2 8 5 h4 (q1 F) (kc5 H F _0 N O)
   ·exact ck p 2 7 5 h2 (q1 F) (kc6 H I K _0 F M)
 ·by_cases K:1≤b.K
  ·by_cases M:2*b.A+p≤b.V
   ·by_cases N:2*b.A+p≤1+b.Q
    ·have O:=iZ h2 (q7 H I _0 K F N M);exact ck p 2 7 5 h3 (q1 F) (kc5 H O F _0 I)
    ·have O:=j1 h2 (q6 H I _0 F N M);exact ck p 2 8 5 h3 (q1 F) (kc5 H O F _0 N)
   ·exact ck p 3 8 5 h2 (q1 F) (kc6 H I _0 K F M)
  ·by_cases M:2*b.A+p≤b.V
   ·have N:=iH h2 (q6 H I _0 F K M);have O:=fe h3 (q6 F H _0 N E K);have S:=iZ h4 (q7 F H _0 K N O I);exact ck p 2 7 5 h5 (q1 F) (kc5 H S F O _0)
   ·exact ck p 3 7 5 h2 (q1 F) (kc6 H I _0 K F M)
set_option maxHeartbeats 0 in
lemma h4x7{p:ℕ}{a b c g k:CVec}(_c:CycH4_2 p a b c g k)(_n5:No5All a b c g k)(hne14:k≠b)(_0:R441 p a b):False:=by
 have ⟨⟨_,_,h1,h2,h3,h4,h5,E⟩,F,_,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases H:1≤b.K
 ·by_cases I:2*b.A+p≤b.U
  ·have K:=fx h2 (q5 F _0 H E I)
   by_cases M:2*c.A+p≤c.U
   ·have N:=fx h3 (q6 F K H E M _0)
    by_cases O:2*g.A+p≤g.U
    ·have S:=fx h4 (q6 F N E _0 K O);exact q5 E F K N S
    ·have S:=fy h4 (q6 F N E _0 K O);exact q5 E F K N S
   ·have N:=fy h3 (q6 F K H E M _0);have O:=fx h4 (q5 F E _0 K N);have S:=fy h5 (q6 F O E _0 K N);exact q2 _0 S
  ·have K:=fy h2 (q5 F _0 H E I)
   by_cases M:1≤c.C
   ·by_cases N:2*c.A+p≤c.V
    ·have O:=fy h3 (q7 F M H K E _0 N);have S:=fy h4 (q6 F K O H E _0);have T:=fy h5 (q7 F O S H K E _0);exact q2 _0 T
    ·exact ck p 2 8 5 h3 (q1 E) (kc7 F M H K E _0 N)
   ·by_cases N:c.V≤0
    ·by_cases O:2*c.A+p≤1+c.Q
     ·have S:=jg h3 (q8 F M K H E O _0 N);exact ck p 3 7 5 h4 (q1 E) (kc5 S K E F _0)
     ·have S:=jh h3 (q7 F M K E O _0 N);exact ck p 3 8 5 h4 (q1 E) (kc6 S E K F O _0)
    ·exact ck p 3 8 5 h3 (q1 E) (kc7 F M K H E _0 N)
 ·by_cases I:2*b.A+p≤b.R+b.U
  ·have K:=fd h2 (q5 _0 F E H I)
   by_cases M:2*c.A+p≤c.U
   ·have N:=fx h3 (q5 F K E _0 M);exact q5 E F _0 K N
   ·have N:=fy h3 (q5 F K E _0 M);exact q5 E F _0 K N
  ·have K:=fe h2 (q5 _0 F E H I)
   by_cases M:1≤c.C
   ·have N:=fy h3 (q5 F M K E _0);exact ck p 2 8 5 h4 (q1 E) (kc5 F E _0 K N)
   ·exact ck p 3 8 5 h3 (q1 E) (kc6 F M I K E _0)
set_option maxHeartbeats 0 in
lemma h4x8{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R288 p a b):GoalH4 p a:=by
 have ⟨⟨E,F,h1,h2,h3,h4,h5,H⟩,I,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases K:2*b.A+p≤b.U
 ·by_cases M:b.V≤b.A+p
  ·have N:=fo h2 (q4 _0 I K M)
   by_cases O:c.V≤c.A+p
   ·have S:=fo h3 (q5 N _0 F H O);have T:=fp h4 (q5 S F H N _0);have W:=di h5 (q8 _0 N S T F H I O);have:=fR h1 (q2 I _0);exact ⟨q1 I,q2 _0 M,q2 H W,q1 _0,q2 _0 M,q1 I,Or.inl (q5 H W _0 N O)⟩
   ·have S:=fp h3 (q5 N _0 F H O);have T:=dj h4 (q6 O S F H _0 N);have W:=dK h5 (q7 _0 N S T F H I);have:=fR h1 (q2 I _0);exact ⟨q1 I,q2 _0 M,q2 H W,q1 _0,q2 _0 M,q1 I,Or.inr (q4 _0 K W H)⟩
  ·have N:=fp h2 (q6 _0 I F H K M)
   by_cases O:c.V≤c.A+p
   ·have S:=di h3 (q6 M N F H _0 O)
    have T:=fS h4 (q5 S F H N _0)
    by_cases W:k.V≤k.A+p
    ·have X:=di h5 (q6 T I H _0 S W);have:=fR h1 (q2 I _0);exact ⟨q1 I,q3 _0 W X,q2 H X,q1 _0,q5 _0 N S T W,q1 I,Or.inl (q5 H X _0 N O)⟩
    ·have X:=dj h5 (q6 T I H _0 S W);exact q3 I W X
   ·have S:=dj h3 (q6 M N F H _0 O)
    have T:=dL h4 (q7 O S F H I _0 N)
    by_cases W:k.V≤k.A+p
    ·have X:=dK h5 (q7 H _0 N S T F W);have:=fR h1 (q2 I _0);exact ⟨q1 I,q3 _0 W X,q2 H X,q1 _0,q6 H _0 N S T W,q1 I,Or.inr (q4 _0 K X H)⟩
    ·have X:=dL h5 (q7 H _0 N S T F W);exact q3 I W X
 ·by_cases M:b.U+b.V≤b.A+p
  ·have N:=fr h2 (q3 _0 I M)
   by_cases O:2*c.A+p≤c.V
   ·by_cases S:c.V≤c.A+p
    ·have T:=iX h3 (q7 N _0 F H I O S);have W:=f9 h4 (q7 F H O T I _0 N);have X:=fp h5 (q7 W _0 N T F H I);exact q2 I X
    ·have T:=iY h3 (q6 N _0 F H I S);have W:=da h4 (q6 S T I _0 N H);have X:=fS h5 (q6 W _0 N T F H);exact q2 I X
   ·have S:=jf h3 (q6 N _0 F H I O);have T:=iF h4 (q5 S _0 N I H);have W:=f9 h5 (q8 _0 N S T F H E I);exact q2 I W
  ·have N:=fs h2 (q4 _0 I K M)
   by_cases O:2*c.A+p≤c.V
   ·by_cases S:c.V≤c.A+p
    ·have T:=di h3 (q9 E H K M N F _0 O S)
     have W:=fR h4 (q7 T F H O _0 K N)
     by_cases X:k.V≤k.A+p
     ·have Y:=fo h5 (q6 W I T X H _0);exact q2 I Y
     ·have Y:=fp h5 (q7 W I F H T X _0);exact q2 I Y
    ·have T:=dj h3 (q8 E H K M N F _0 S)
     have W:=dK h4 (q8 S T F H I _0 K N)
     by_cases X:k.V≤k.A+p
     ·have Y:=fR h5 (q6 W F H T _0 X);exact q2 I Y
     ·have Y:=fS h5 (q6 W F H T _0 X);exact q2 I Y
   ·have S:=dC h3 (q8 E H K M N F _0 O)
    have T:=jq h4 (q6 S F H N _0 K)
    by_cases W:2*k.A+p≤k.V
    ·by_cases X:k.V≤k.A+p
     ·have Y:=fo h5 (q8 T I S F H W X _0);exact q2 I Y
     ·have Y:=fp h5 (q7 T I F H S X _0);exact q2 I Y
    ·have X:=fH h5 (q8 T I F H N S _0 W);exact q2 I X
set_option maxHeartbeats 0 in
lemma h4x10{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R289 p a b)(_1:R134 p b c):GoalH4 p a:=by
 have ⟨⟨E,F,h1,h2,h3,h4,h5,H⟩,I,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases K:2*c.A+p≤c.V
 ·by_cases M:c.V≤c.A+p
  ·have N:=dK h3 (q7 _1 F H E _0 K M)
   by_cases O:g.V≤g.A+p
   ·have S:=fR h4 (q7 N F H K _1 _0 O)
    by_cases T:k.V≤k.A+p
    ·have W:=fo h5 (q7 S I _1 N T H _0);exact q2 I W
    ·have W:=fp h5 (q8 S I F H _1 N T _0);exact q2 I W
   ·have S:=fS h4 (q7 N F H K _1 _0 O)
    by_cases T:k.V≤k.A+p
    ·have W:=di h5 (q7 S I H _0 _1 N T);exact q3 _0 _1 W
    ·have W:=dj h5 (q7 S I H _0 _1 N T);exact q3 _0 _1 W
  ·have N:=dL h3 (q6 _1 F H E _0 M)
   by_cases O:g.V≤g.A+p
   ·have S:=dK h4 (q7 M N F H _1 O _0)
    by_cases T:k.V≤k.A+p
    ·have W:=fR h5 (q7 S F H N _1 _0 T);exact q2 I W
    ·have W:=fS h5 (q7 S F H N _1 _0 T);exact q2 I W
   ·have S:=dL h4 (q7 M N F H _1 O _0)
    by_cases T:k.V≤k.A+p
    ·have W:=dK h5 (q8 O S F H _1 N T _0);exact q4 _0 _1 M W
    ·have W:=dL h5 (q8 O S F H _1 N T _0);exact q6 H I _0 _1 M W
 ·have M:=eh h3 (q6 _1 F H E _0 K)
  by_cases N:g.V≤g.A+p
  ·have O:=jj h4 (q6 M _1 F H _0 N)
   by_cases S:2*k.A+p≤k.V
   ·by_cases T:k.V≤k.A+p
    ·have W:=fo h5 (q7 O I F H S T _0);exact q2 I W
    ·have W:=fp h5 (q6 O I F H T _0);exact q2 I W
   ·have T:=fH h5 (q8 O I F H _1 M _0 S);exact q2 I T
  ·have O:=jk h4 (q6 M _1 F H _0 N)
   by_cases S:2*k.A+p≤k.V
   ·by_cases T:k.V≤k.A+p
    ·have W:=di h5 (q7 O I H _0 F S T);exact q3 _0 _1 W
    ·have W:=dj h5 (q5 O I H _0 T);exact q3 _0 _1 W
   ·have T:=dC h5 (q7 O I H _0 _1 M S);exact q2 _0 T
set_option maxHeartbeats 0 in
lemma h4x9{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R289 p a b):GoalH4 p a:=by
 have ⟨⟨E,F,h1,h2,h3,h4,h5,H⟩,I,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases K:2*b.A+p≤b.U
 ·by_cases M:b.V≤b.A+p
  ·have N:=di h2 (q5 _0 I H K M)
   by_cases O:c.V≤c.A+p
   ·have S:=fR h3 (q5 N _0 F H O);have T:=fp h4 (q6 S I F H N _0);have W:=di h5 (q6 _0 N S T F H);have:=fS h1 (q2 I _0);exact ⟨q1 I,q2 _0 M,q2 H W,q4 F S T W,q2 _0 M,q1 I,Or.inl (q5 H W _0 N O)⟩
   ·have S:=fS h3 (q5 N _0 F H O);have T:=dj h4 (q5 S I H _0 N);have W:=dK h5 (q6 _0 N S T F H);have:=fS h1 (q2 I _0);exact ⟨q1 I,q2 _0 M,q2 H W,q5 _0 N S T W,q2 _0 M,q1 I,Or.inr (q4 H _0 K W)⟩
  ·have N:=dj h2 (q5 _0 I H K M)
   by_cases O:c.V≤c.A+p
   ·have S:=dK h3 (q7 M N F H I O _0)
    have T:=fS h4 (q5 S F H N _0)
    by_cases W:k.V≤k.A+p
    ·have X:=di h5 (q7 T I H _0 N S W);have:=fS h1 (q2 I _0);exact ⟨q1 I,q4 H _0 W X,q2 H X,q4 H S T X,q5 _0 N S T W,q1 I,Or.inl (q5 H X _0 N O)⟩
    ·have X:=dj h5 (q7 T I H _0 N S W);exact q3 I W X
   ·have S:=dL h3 (q7 M N F H I O _0)
    have T:=dL h4 (q6 O S F H N _0)
    by_cases W:k.V≤k.A+p
    ·have X:=dK h5 (q7 H _0 N S T F W);have:=fS h1 (q2 I _0);exact ⟨q1 I,q4 H _0 W X,q2 H X,q5 _0 N S T X,q6 H _0 N S T W,q1 I,Or.inr (q4 H _0 K X)⟩
    ·have X:=dL h5 (q7 H _0 N S T F W);exact q3 I W X
 ·by_cases M:b.U+b.V≤b.A+p
  ·have N:=dk h2 (q4 _0 I H M)
   by_cases O:2*c.A+p≤c.V
   ·by_cases S:c.V≤c.A+p
    ·have T:=jq h3 (q6 N _0 F H O S)
     by_cases W:g.V≤g.A+p
     ·have X:=fo h4 (q6 T I N _0 W H);have Y:=fp h5 (q6 X _0 N T F H);exact q2 I Y
     ·have X:=fp h4 (q7 T I F H N W _0);have Y:=dj h5 (q6 W X F H _0 T);exact q3 _0 K Y
    ·have T:=jr h3 (q5 N _0 F H S)
     by_cases W:g.V≤g.A+p
     ·have X:=di h4 (q6 T I H _0 N W);have Y:=fS h5 (q6 X _0 N T F H);exact q2 I Y
     ·have X:=dj h4 (q6 T I H _0 N W);have Y:=dL h5 (q7 W X F H I T _0);exact q6 I _0 K N S Y
   ·have S:=jI h3 (q5 N _0 F H O)
    by_cases T:g.V≤g.A+p
    ·have W:=iX h4 (q7 S N I F H _0 T);have X:=f9 h5 (q8 _0 N S W F H I E);exact q2 I X
    ·have W:=iY h4 (q7 S N I F H _0 T);have X:=da h5 (q9 T W I N S F H _0 E);exact q5 _0 N S W X
  ·have _1:=dn h2 (q5 _0 I H M K);exact h4x10 _c _n5 hne _0 _1
set_option maxHeartbeats 0 in
lemma h4x11{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R290 p a b):GoalH4 p a:=by
 have ⟨⟨E,F,h1,h2,h3,h4,h5,H⟩,I,_,_,_,_⟩:=_c;have ⟨_,_,nc,_,_⟩:=_n5
 by_cases K:2*b.A+p≤b.V
 ·by_cases M:b.V≤b.A+p
  ·have N:=iQ h2 (q6 _0 I H F K M)
   by_cases O:2*c.A+p≤c.V
   ·by_cases S:c.V≤c.A+p
    ·have T:=fo h3 (q7 N F H K O S _0);have W:=fo h4 (q7 T F H O _0 M N);have X:=fo h5 (q8 W F H T I _0 N S);exact q2 I X
    ·have T:=fp h3 (q6 N F H K S _0);have W:=di h4 (q7 S T F H _0 M N);have X:=fR h5 (q7 W F H T _0 I N);exact q2 I X
   ·have S:=fH h3 (q6 N F H K _0 O);have T:=iX h4 (q6 S N F H _0 M);have W:=fj h5 (q8 F H S T N E I _0);exact q2 I W
  ·have N:=iR h2 (q4 _0 I H M)
   by_cases O:2*c.A+p≤c.V
   ·by_cases S:c.V≤c.A+p
    ·have T:=di h3 (q7 M N F H _0 O S)
     have W:=fR h4 (q6 T F H O _0 N)
     by_cases X:k.V≤k.A+p
     ·have Y:=fo h5 (q6 W I T X H _0);exact q2 I Y
     ·have Y:=fp h5 (q7 W I F H T X _0);exact q2 I Y
    ·have T:=dj h3 (q6 M N F H _0 S)
     have W:=dK h4 (q7 S T F H I _0 N)
     by_cases X:k.V≤k.A+p
     ·have Y:=fR h5 (q6 W F H T _0 X);exact q2 I Y
     ·have Y:=fS h5 (q6 W F H T _0 X);exact q2 I Y
   ·have S:=dC h3 (q6 M N F H _0 O)
    have T:=jq h4 (q5 S N F H _0)
    by_cases W:2*k.A+p≤k.V
    ·by_cases X:k.V≤k.A+p
     ·have Y:=fo h5 (q8 T I S F H W X _0);exact q2 I Y
     ·have Y:=fp h5 (q7 T I F H S X _0);exact q2 I Y
    ·have X:=fH h5 (q8 T I F H N S _0 W);exact q2 I X
 ·by_cases M:b.Q+b.U+b.V≤b.A+p
  ·have N:=j8 h2 (q4 _0 I M K)
   have:=nc.1 (q1 N)
   have O:=ml h3 (q5 N F H I _0);have S:=iF h4 (q5 O _0 N I H);have T:=fb h5 (q9 H _0 N O S F E I M);exact q2 I T
  ·have N:=j9 h2 (q4 _0 I M K)
   have O:=nc.1 (q1 N)
   exact q3 M N O
set_option maxHeartbeats 0 in
lemma h4x12{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R291 p a b):GoalH4 p a:=by
 have ⟨⟨E,F,h1,h2,h3,h4,h5,H⟩,I,_,_,_,_⟩:=_c;have ⟨_,_,nc,_,_⟩:=_n5
 by_cases K:2*b.A+p≤b.V
 ·by_cases M:2*b.A+p≤b.Q
  ·by_cases N:b.V≤b.A+p
   ·have O:=di h2 (q7 _0 I H M F K N)
    by_cases S:c.V≤c.A+p
    ·have T:=fR h3 (q6 O F H K _0 S);have W:=fp h4 (q6 T I F H O _0);have X:=di h5 (q6 _0 O T W F H);exact q2 _0 X
    ·have T:=fS h3 (q6 O F H K _0 S);have W:=dj h4 (q5 T I H _0 O);have X:=dK h5 (q6 _0 O T W F H);exact q2 _0 X
   ·have O:=dj h2 (q5 _0 I H M N)
    by_cases S:c.V≤c.A+p
    ·have T:=dK h3 (q7 N O F H I S _0)
     have W:=fS h4 (q5 T F H O _0)
     by_cases X:k.V≤k.A+p
     ·have Y:=di h5 (q7 W I H _0 O T X);exact q2 _0 Y
     ·have Y:=dj h5 (q7 W I H _0 O T X);exact q2 _0 Y
    ·have T:=dL h3 (q7 N O F H I S _0)
     have W:=dL h4 (q6 S T F H O _0)
     by_cases X:k.V≤k.A+p
     ·have Y:=dK h5 (q7 H _0 O T W F X);exact q2 _0 Y
     ·have Y:=dL h5 (q7 H _0 O T W F X);exact q3 H _0 Y
  ·by_cases N:b.Q+b.V≤b.A+p
   ·have O:=dp h2 (q6 _0 I H F K N);have S:=fR h3 (q7 O F H K _0 E M);have T:=fs h4 (q5 S I _0 O H);have W:=dC h5 (q6 _0 O S T F H);exact q2 _0 W
   ·have O:=dq h2 (q5 _0 I H M N)
    have S:=dK h3 (q7 N O F H E _0 M)
    have T:=fS h4 (q6 S M O F H _0)
    by_cases W:k.U+k.V≤k.A+p
    ·have X:=dk h5 (q5 T I H _0 W);exact q2 _0 X
    ·have X:=dn h5 (q7 T I H _0 W O S);exact q2 I X
 ·by_cases M:2*b.A+p≤b.Q
  ·have N:=dB h2 (q5 _0 I H M K)
   by_cases O:c.V≤c.A+p
   ·have S:=lJ h3 (q5 N _0 F H O)
    by_cases T:g.V≤g.A+p
    ·have W:=iX h4 (q7 S N I F H _0 T);have X:=f9 h5 (q7 F H S W N I E);exact q2 I X
    ·have W:=iY h4 (q7 S N I F H _0 T);have X:=da h5 (q9 T W I N S F H _0 E);exact q2 _0 X
   ·have S:=lK h3 (q5 N _0 F H O)
    by_cases T:g.V≤g.A+p
    ·have W:=di h4 (q6 S I H _0 N T);have X:=fR h5 (q5 W S F H _0);exact q2 I X
    ·have W:=dj h4 (q6 S I H _0 N T);have X:=dK h5 (q7 T W F H I S _0);exact q2 _0 X
  ·have N:=dD h2 (q5 _0 I H K M)
   have O:=nc.1 (q1 N)
   exact q3 _0 N O
set_option maxHeartbeats 0 in
lemma h4x13{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R292 p a b):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤b.B
 ·by_cases K:2*b.A+p≤b.U
  ·have M:=ds h2 (q5 I H _0 F K)
   by_cases N:1≤c.B
   ·have O:=dM h3 (q4 N M F _0)
    by_cases S:1≤g.B
    ·have T:=dM h4 (q5 S M O F _0);have W:=dM h5 (q6 F _0 I M O T);have:=fV h1 (q2 H _0);exact ⟨q1 H,q1 W,q1 W,q6 H _0 M O T W,q6 H _0 M O T W,q1 H,Or.inr (q4 F _0 K W)⟩
    ·have T:=fV h4 (q6 S E F O M _0);have W:=ds h5 (q7 F _0 I M O T H);have:=fV h1 (q2 H _0);exact ⟨q1 H,q2 F W,q2 F W,q6 H _0 M O T W,q6 H _0 M O T W,q1 H,Or.inl (q7 F W H _0 M O S)⟩
   ·have O:=fV h3 (q4 N M F _0)
    by_cases S:1≤g.B
    ·have T:=ds h4 (q6 S H O F M _0);have W:=dM h5 (q6 F _0 I M O T);have:=fV h1 (q2 H _0);exact ⟨q1 H,q1 W,q1 W,q6 H _0 M O T W,q5 F _0 M N W,q1 H,Or.inr (q4 F _0 K W)⟩
    ·have T:=fq h4 (q6 S O H F M _0);have W:=ds h5 (q7 F _0 I M O T E);have:=fV h1 (q2 H _0);exact ⟨q1 H,q2 F W,q2 F W,q6 H _0 M O T W,q5 F _0 M N W,q1 H,Or.inl (q7 F W H _0 M O S)⟩
  ·have M:=dt h2 (q5 I H _0 F K)
   by_cases N:1≤c.B
   ·by_cases O:2*c.A+p≤c.V
    ·have S:=dM h3 (q5 N M F _0 O)
     by_cases T:1≤g.B
     ·have W:=dM h4 (q5 T M S F _0)
      by_cases X:1≤k.B
      ·have Y:=dM h5 (q6 X M S W F _0);exact q7 F H _0 M S T Y
      ·have Y:=fV h5 (q7 X E F W M S _0);exact q2 H Y
     ·have W:=fV h4 (q6 T E F S M _0)
      by_cases X:1≤k.B
      ·have Y:=ds h5 (q7 X H W F M S _0);exact q4 F _0 K Y
      ·have Y:=fq h5 (q7 X W H F M S _0);exact q2 H Y
    ·exact ck p 1 9 5 h3 (q1 F) (kc5 N M F _0 O)
   ·by_cases O:2*c.A+p≤c.V
    ·have S:=fV h3 (q5 N _0 M F O)
     by_cases T:1≤g.B
     ·have W:=ds h4 (q6 T H S F M _0)
      by_cases X:1≤k.B
      ·have Y:=dM h5 (q4 X W F _0);exact q7 F H _0 M S T Y
      ·have Y:=fV h5 (q4 X W F _0);exact q2 H Y
     ·have W:=fq h4 (q6 T S H F M _0)
      by_cases X:1≤k.B
      ·have Y:=ds h5 (q5 X W E F _0);exact q4 F _0 K Y
      ·have Y:=fq h5 (q5 X E F W _0);exact q2 H Y
    ·exact ck p 2 9 5 h3 (q1 F) (kc5 N _0 M F O)
 ·by_cases K:2*b.A+p≤b.U
  ·have M:=fq h2 (q5 I _0 H F K)
   by_cases N:1≤c.B
   ·have O:=ds h3 (q5 N M E F _0)
    by_cases S:1≤g.B
    ·have T:=dM h4 (q4 S O F _0);have W:=dM h5 (q5 F _0 M O T);have:=fV h1 (q2 H _0);exact ⟨q1 H,q1 W,q1 W,q3 _0 I W,q6 H _0 M O T W,q1 H,Or.inr (q4 F _0 K W)⟩
    ·have T:=fV h4 (q4 S O F _0);have W:=ds h5 (q6 F _0 M O T H);have:=fV h1 (q2 H _0);exact ⟨q1 H,q2 F W,q2 F W,q4 F _0 I W,q6 H _0 M O T W,q1 H,Or.inl (q7 F W H _0 M O S)⟩
   ·have O:=fq h3 (q5 N E F M _0)
    by_cases S:1≤g.B
    ·have T:=ds h4 (q5 S O E F _0);have W:=dM h5 (q5 F _0 M O T);have:=fV h1 (q2 H _0);exact ⟨q1 H,q1 W,q1 W,q3 _0 I W,q5 F _0 M N W,q1 H,Or.inr (q4 F _0 K W)⟩
    ·have T:=fq h4 (q5 S E F O _0);have W:=ds h5 (q6 F _0 M O T E);have:=fV h1 (q2 H _0);exact ⟨q1 H,q2 F W,q2 F W,q4 F _0 I W,q5 F _0 M N W,q1 H,Or.inl (q7 F W H _0 M O S)⟩
  ·have M:=ft h2 (q5 I _0 H F K)
   by_cases N:1≤c.B
   ·by_cases O:2*c.A+p≤c.V
    ·have S:=ds h3 (q6 N M E F _0 O)
     by_cases T:1≤g.B
     ·have W:=dM h4 (q4 T S F _0);have X:=fV h5 (q8 F _0 I K M S W E);exact q2 H X
     ·have W:=fV h4 (q4 T S F _0);have X:=fq h5 (q8 F _0 I K M S W H);exact q2 H X
    ·exact ck p 1 8 5 h3 (q1 F) (kc6 N M E F _0 O)
   ·by_cases O:2*c.A+p≤c.V
    ·have S:=fq h3 (q5 N _0 M F O)
     by_cases T:1≤g.B
     ·have W:=ds h4 (q5 T S E F _0);have X:=fV h5 (q7 F _0 I K M S W);exact q2 H X
     ·have W:=fq h4 (q5 T E F S _0);have X:=fq h5 (q8 F _0 I K M S W E);exact q2 H X
    ·exact ck p 2 8 5 h3 (q1 F) (kc6 N _0 M E F O)
set_option maxHeartbeats 0 in
lemma h4x14{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R293 p a b):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤b.B
 ·by_cases K:2*b.A+p≤b.V
  ·by_cases M:2*b.A+p≤b.Q
   ·have N:=ds h2 (q6 I H _0 F M K)
    by_cases O:1≤c.B
    ·have S:=dM h3 (q4 O N F _0)
     by_cases T:1≤g.B
     ·have W:=dM h4 (q5 T N S F _0);have X:=dM h5 (q6 F _0 I N S W);exact q2 _0 X
     ·have W:=fV h4 (q6 T E F S N _0);have X:=ds h5 (q7 F _0 I N S W H);exact q3 F _0 X
    ·have S:=fV h3 (q4 O N F _0)
     by_cases T:1≤g.B
     ·have W:=ds h4 (q6 T H S F N _0);have X:=dM h5 (q6 F _0 I N S W);exact q2 _0 X
     ·have W:=fq h4 (q6 T S H F N _0);have X:=ds h5 (q7 F _0 I N S W E);exact q3 F _0 X
   ·have N:=du h2 (q6 I H _0 F M K)
    by_cases O:1≤c.B
    ·have S:=dM h3 (q4 O N F _0)
     have T:=fV h4 (q5 F N S E _0)
     by_cases W:2*k.A+p≤k.U
     ·have X:=ds h5 (q8 F _0 I N S T H W);exact q3 F _0 X
     ·have X:=dt h5 (q8 F _0 I N S T H W);exact q3 F _0 X
    ·have S:=fV h3 (q4 O N F _0)
     by_cases T:2*g.A+p≤g.U
     ·have W:=fq h4 (q6 F N S H T _0);have X:=ds h5 (q7 F _0 I N S W E);exact q3 F _0 X
     ·have W:=ft h4 (q6 F N S H T _0);exact ck p 1 8 5 h5 (q1 F) (kc9 F _0 I N S W E O T)
  ·by_cases M:b.V≤0
   ·by_cases N:2*b.A+p≤b.Q
    ·have O:=dF h2 (q6 I H _0 F N M)
     by_cases S:2*c.A+p≤1+c.Q
     ·have T:=js h3 (q5 O F _0 M S)
      by_cases W:1≤g.B
      ·by_cases X:2*g.A+p≤g.V
       ·have Y:=ds h4 (q7 W H T F O X _0)
        by_cases Z:1≤k.B
        ·have z0:=dM h5 (q4 Z Y F _0);exact q2 _0 z0
        ·have z0:=fV h5 (q4 Z Y F _0);exact q2 H z0
       ·exact ck p 1 8 5 h4 (q1 F) (kc6 W H T F _0 X)
      ·by_cases X:2*g.A+p≤g.V
       ·have Y:=fq h4 (q7 W T H F O X _0)
        by_cases Z:1≤k.B
        ·have z0:=ds h5 (q5 Z Y E F _0);exact q3 F _0 z0
        ·have z0:=fq h5 (q5 Z E F Y _0);exact q2 H z0
       ·exact ck p 2 8 5 h4 (q1 F) (kc6 W T H F _0 X)
     ·have T:=ju h3 (q5 O F _0 M S)
      by_cases W:1≤g.B
      ·exact ck p 1 8 5 h4 (q1 F) (kc5 W H T F _0)
      ·exact ck p 2 8 5 h4 (q1 F) (kc5 W T H F _0)
    ·have O:=dG h2 (q6 I H _0 F N M)
     by_cases S:2*c.A+p≤1+c.Q
     ·have T:=js h3 (q5 O F _0 M S)
      by_cases W:2*g.A+p≤g.V
      ·by_cases X:2*g.A+p≤g.U
       ·have Y:=fq h4 (q7 O T H F X W _0)
        by_cases Z:1≤k.B
        ·have z0:=ds h5 (q5 Z Y E F _0);exact q3 F _0 z0
        ·have z0:=fq h5 (q5 Z E F Y _0);exact q2 H z0
       ·have Y:=ft h4 (q7 O T H F X W _0)
        by_cases Z:1≤k.B
        ·have z0:=du h5 (q8 Z Y E F O T X _0);exact q4 F _0 I z0
        ·have z0:=fu h5 (q7 Z O T Y F X _0);exact q2 H z0
      ·exact ck p 2 8 5 h4 (q1 F) (kc6 O T H F _0 W)
     ·have T:=ju h3 (q5 O F _0 M S);exact ck p 2 8 5 h4 (q1 F) (kc5 F O T H _0)
   ·exact ck p 1 8 5 h2 (q1 F) (kc6 I H _0 F K M)
 ·by_cases K:1≤b.C
  ·by_cases M:2*b.A+p≤b.V
   ·by_cases N:2*b.A+p≤b.Q
    ·have O:=fq h2 (q7 I K H _0 F N M)
     by_cases S:1≤c.B
     ·have T:=ds h3 (q5 S O E F _0)
      by_cases W:1≤g.B
      ·have X:=dM h4 (q4 W T F _0);have Y:=dM h5 (q5 F _0 O T X);exact q2 _0 Y
      ·have X:=fV h4 (q4 W T F _0);have Y:=ds h5 (q6 F _0 O T X H);exact q3 F _0 Y
     ·have T:=fq h3 (q5 S E F O _0)
      by_cases W:1≤g.B
      ·have X:=ds h4 (q5 W T E F _0);have Y:=dM h5 (q5 F _0 O T X);exact q2 _0 Y
      ·have X:=fq h4 (q5 W E F T _0);have Y:=ds h5 (q6 F _0 O T X E);exact q3 F _0 Y
    ·have O:=fu h2 (q7 I K H _0 F N M)
     by_cases S:1≤c.B
     ·by_cases T:2*c.A+p≤c.U
      ·have W:=ds h3 (q6 S O E F T _0);have X:=fV h4 (q4 F O W _0);have Y:=ds h5 (q6 F _0 O W X H);exact q3 F _0 Y
      ·have W:=dt h3 (q6 S O E F T _0)
       by_cases X:2*g.A+p≤g.Q
       ·have Y:=fV h4 (q5 F O W _0 X);have Z:=fq h5 (q7 F _0 I O W Y H);exact q2 H Z
       ·have Y:=fX h4 (q5 F O W _0 X);have Z:=fq h5 (q7 _0 I O W Y H F);exact q2 H Z
     ·by_cases T:2*c.A+p≤c.U
      ·have W:=fq h3 (q6 S E F O T _0);have X:=fq h4 (q5 F O W E _0);have Y:=ds h5 (q6 F _0 O W X E);exact q3 F _0 Y
      ·have W:=ft h3 (q6 S E F O T _0);have X:=fu h4 (q7 F O W _0 H S T);have Y:=fq h5 (q8 F _0 I O T W X E);exact q2 H Y
   ·exact ck p 2 8 5 h2 (q1 F) (kc6 I K H _0 F M)
  ·by_cases M:2*b.A+p≤b.V
   ·by_cases N:2*b.A+p≤1+b.Q
    ·have O:=iS h2 (q7 I K _0 H F N M)
     by_cases S:1≤c.B
     ·by_cases T:2*c.A+p≤c.V
      ·have W:=ds h3 (q5 S O F T _0)
       by_cases X:1≤g.B
       ·have Y:=dM h4 (q4 X W F _0);have Z:=fV h5 (q7 F _0 I O W Y E);exact q2 H Z
       ·have Y:=fV h4 (q4 X W F _0);have Z:=fq h5 (q7 F _0 I O W Y H);exact q2 H Z
      ·exact ck p 1 8 5 h3 (q1 F) (kc5 S O F _0 T)
     ·by_cases T:2*c.A+p≤c.V
      ·have W:=fq h3 (q5 S O F T _0)
       by_cases X:1≤g.B
       ·have Y:=ds h4 (q5 X W E F _0);have Z:=fV h5 (q6 F _0 I O W Y);exact q2 H Z
       ·have Y:=fq h4 (q5 X E F W _0);have Z:=fq h5 (q7 F _0 I O W Y E);exact q2 H Z
      ·exact ck p 2 8 5 h3 (q1 F) (kc5 S O F _0 T)
    ·have O:=iU h2 (q7 I K _0 H F N M)
     by_cases S:1≤c.B
     ·exact ck p 1 8 5 h3 (q1 F) (kc4 S O F _0)
     ·exact ck p 2 8 5 h3 (q1 F) (kc4 S O F _0)
   ·by_cases N:b.V≤0
    ·by_cases O:2*b.A+p≤1+b.Q
     ·have S:=jb h2 (q7 I K _0 H F O N)
      by_cases T:2*c.A+p≤c.V
      ·have W:=j1 h3 (q7 S F _0 K H I T)
       by_cases X:1≤g.B
       ·exact ck p 1 8 5 h4 (q1 F) (kc5 X W F _0 S)
       ·exact ck p 2 8 5 h4 (q1 F) (kc5 X W F _0 S)
      ·exact ck p 3 8 5 h3 (q1 F) (kc5 S F _0 K T)
     ·have S:=jc h2 (q7 I K _0 H F O N);exact ck p 3 8 5 h3 (q1 F) (kc4 S F _0 K)
    ·exact ck p 3 8 5 h2 (q1 F) (kc7 I K _0 H F M N)
set_option maxHeartbeats 0 in
lemma h4x16{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R294 p a b)(_1:R140 p b c):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤c.C
 ·by_cases K:2*c.A+p≤c.V
  ·by_cases M:2*c.A+p≤c.Q
   ·have N:=fV h3 (q6 F _0 _1 I M K)
    by_cases O:1≤g.B
    ·have S:=ds h4 (q6 O H N F _1 _0)
     by_cases T:1≤k.B
     ·have W:=dM h5 (q4 T S F _0);exact q2 _0 W
     ·have W:=fV h5 (q4 T S F _0);exact q2 H W
    ·have S:=fq h4 (q6 O N H F _1 _0)
     by_cases T:1≤k.B
     ·have W:=ds h5 (q5 T S E F _0);exact q3 F _0 W
     ·have W:=fq h5 (q5 T E F S _0);exact q2 H W
   ·have N:=fX h3 (q6 F _0 _1 I M K)
    by_cases O:1≤g.B
    ·have S:=ds h4 (q6 O H N F _1 _0);have T:=fV h5 (q4 F N S _0);exact q2 H T
    ·have S:=fq h4 (q6 O N H F _1 _0);have T:=fq h5 (q5 F N S E _0);exact q2 H T
  ·exact ck p 2 9 5 h3 (q1 F) (kc5 F _0 _1 I K)
 ·by_cases K:2*c.A+p≤c.V
  ·by_cases M:2*c.A+p≤1+c.Q
   ·have N:=js h3 (q6 F _0 _1 I M K)
    by_cases O:1≤g.B
    ·by_cases S:2*g.A+p≤g.V
     ·have T:=ds h4 (q7 O H N F _1 S _0)
      by_cases W:1≤k.B
      ·have X:=dM h5 (q4 W T F _0);exact q2 _0 X
      ·have X:=fV h5 (q4 W T F _0);exact q2 H X
     ·exact ck p 1 8 5 h4 (q1 F) (kc6 O H N F _0 S)
    ·by_cases S:2*g.A+p≤g.V
     ·have T:=fq h4 (q7 O N H F _1 S _0)
      by_cases W:1≤k.B
      ·have X:=ds h5 (q5 W T E F _0);exact q3 F _0 X
      ·have X:=fq h5 (q5 W E F T _0);exact q2 H X
     ·exact ck p 2 8 5 h4 (q1 F) (kc6 O N H F _0 S)
   ·have N:=ju h3 (q6 F _0 _1 I M K)
    by_cases O:1≤g.B
    ·exact ck p 1 8 5 h4 (q1 F) (kc5 O H N F _0)
    ·exact ck p 2 8 5 h4 (q1 F) (kc5 O N H F _0)
  ·by_cases M:c.V≤0
   ·by_cases N:2*c.A+p≤1+c.Q
    ·have O:=jJ h3 (q6 F _0 _1 I N M)
     by_cases S:2*g.A+p≤g.V
     ·by_cases T:2*g.A+p≤1+g.Q
      ·have W:=iZ h4 (q7 O F _1 H T S _0)
       by_cases X:1≤k.B
       ·exact ck p 1 8 5 h5 (q1 F) (kc6 X W F _1 O _0)
       ·exact ck p 2 8 5 h5 (q1 F) (kc6 X W F _1 O _0)
      ·have W:=j1 h4 (q7 O F _1 H T S _0)
       by_cases X:1≤k.B
       ·exact ck p 1 8 5 h5 (q1 F) (kc5 X W F O _0)
       ·exact ck p 2 8 5 h5 (q1 F) (kc5 X W F O _0)
     ·exact ck p 3 8 5 h4 (q1 F) (kc6 O F _1 H _0 S)
    ·have O:=jK h3 (q6 F _0 _1 I N M);exact ck p 3 8 5 h4 (q1 F) (kc5 O F _1 H _0)
   ·exact ck p 3 9 5 h3 (q1 F) (kc6 F _0 _1 I K M)
set_option maxHeartbeats 0 in
lemma h4x15{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R294 p a b):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤b.B
 ·by_cases K:2*b.A+p≤b.U
  ·have M:=ds h2 (q5 I H _0 F K)
   have N:=fV h3 (q3 F _0 M)
   by_cases O:1≤g.B
   ·have S:=ds h4 (q6 O H N F M _0);have T:=dM h5 (q6 _0 I M N S F);exact q2 _0 T
   ·have S:=fq h4 (q6 O N H F M _0);have T:=ds h5 (q7 _0 I M N S E F);exact q3 F _0 T
  ·have _1:=dt h2 (q5 I H _0 F K);exact h4x16 _c _n5 hne _0 _1
 ·by_cases K:2*b.A+p≤b.U
  ·have M:=fq h2 (q5 I _0 H F K)
   have N:=fq h3 (q4 F _0 M E)
   by_cases O:1≤g.B
   ·have S:=ds h4 (q5 O N E F _0);have T:=dM h5 (q5 F _0 M N S);exact q2 _0 T
   ·have S:=fq h4 (q5 O E F N _0);have T:=ds h5 (q6 F _0 M N S E);exact q3 F _0 T
  ·have M:=ft h2 (q5 I _0 H F K)
   by_cases N:1≤c.C
   ·by_cases O:2*c.A+p≤c.V
    ·by_cases S:2*c.A+p≤c.Q
     ·have T:=fq h3 (q6 F _0 M N S O)
      by_cases W:1≤g.B
      ·have X:=ds h4 (q5 W T E F _0);have Y:=fV h5 (q7 F _0 I K M T X);exact q2 H Y
      ·have X:=fq h4 (q5 W E F T _0);have Y:=fq h5 (q8 F _0 I K M T X E);exact q2 H Y
     ·have T:=fu h3 (q6 F _0 M N S O)
      by_cases W:1≤g.B
      ·have X:=ds h4 (q6 W T E F M _0);have Y:=fV h5 (q4 F T X _0);exact q2 H Y
      ·have X:=fq h4 (q6 W E F T M _0);have Y:=fq h5 (q5 F T X E _0);exact q2 H Y
    ·exact ck p 2 8 5 h3 (q1 F) (kc6 F _0 M N E O)
   ·by_cases O:2*c.A+p≤c.V
    ·by_cases S:2*c.A+p≤1+c.Q
     ·have T:=iZ h3 (q9 F _0 M N K E H S O)
      by_cases W:1≤g.B
      ·exact ck p 1 8 5 h4 (q1 F) (kc7 W T F M _0 I N)
      ·exact ck p 2 8 5 h4 (q1 F) (kc7 W T F M _0 I N)
     ·have T:=j1 h3 (q8 F _0 M N K H S O)
      by_cases W:1≤g.B
      ·exact ck p 1 8 5 h4 (q1 F) (kc5 W T _0 M F)
      ·exact ck p 2 8 5 h4 (q1 F) (kc5 W T _0 M F)
    ·by_cases S:c.V≤0
     ·by_cases T:2*c.A+p≤1+c.Q
      ·have W:=jg h3 (q9 F _0 M N K E H T S);exact ck p 3 8 5 h4 (q1 F) (kc5 W F M _0 I)
      ·have W:=jh h3 (q8 F _0 M N K H T S);exact ck p 3 8 5 h4 (q1 F) (kc4 W F M _0)
     ·exact ck p 3 8 5 h3 (q1 F) (kc8 F _0 M N K E O S)
set_option maxHeartbeats 0 in
lemma h4x18{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R297 p a b)(_1:R140 p b c):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤c.B
 ·by_cases K:2*c.A+p≤c.V
  ·by_cases M:2*c.A+p≤c.Q
   ·have N:=dM h3 (q6 I _1 F M K _0)
    by_cases O:1≤g.B
    ·have S:=dM h4 (q5 O _1 N F _0)
     by_cases T:1≤k.B
     ·have W:=dM h5 (q6 T _1 N S F _0);exact q2 _0 W
     ·have W:=fV h5 (q7 T E F S _1 N _0);exact q2 H W
    ·have S:=fV h4 (q6 O E F N _1 _0)
     by_cases T:1≤k.B
     ·have W:=ds h5 (q7 T H S F _1 N _0);exact q3 F _0 W
     ·have W:=fq h5 (q7 T S H F _1 N _0);exact q2 H W
   ·have N:=dS h3 (q6 I _1 F M K _0)
    by_cases O:1≤g.B
    ·have S:=dM h4 (q5 O _1 N F _0);have T:=fV h5 (q6 F N S E _1 _0);exact q2 H T
    ·have S:=fV h4 (q6 O E F N _1 _0);have T:=fq h5 (q6 F N S H _1 _0);exact q2 H T
  ·exact ck p 1 9 5 h3 (q1 F) (kc5 I _1 F _0 K)
 ·by_cases K:1≤c.C
  ·by_cases M:2*c.A+p≤c.V
   ·by_cases N:2*c.A+p≤c.Q
    ·have O:=fV h3 (q7 I K _1 F N M _0)
     by_cases S:1≤g.B
     ·have T:=ds h4 (q6 S H O F _1 _0)
      by_cases W:1≤k.B
      ·have X:=dM h5 (q4 W T F _0);exact q2 _0 X
      ·have X:=fV h5 (q4 W T F _0);exact q2 H X
     ·have T:=fq h4 (q6 S O H F _1 _0)
      by_cases W:1≤k.B
      ·have X:=ds h5 (q5 W T E F _0);exact q3 F _0 X
      ·have X:=fq h5 (q5 W E F T _0);exact q2 H X
    ·have O:=fX h3 (q7 I K _1 F N M _0)
     by_cases S:1≤g.B
     ·have T:=ds h4 (q6 S H O F _1 _0);have W:=fV h5 (q4 F O T _0);exact q2 H W
     ·have T:=fq h4 (q6 S O H F _1 _0);have W:=fq h5 (q5 F O T E _0);exact q2 H W
   ·exact ck p 2 9 5 h3 (q1 F) (kc6 I K _1 F _0 M)
  ·exact ck p 3 9 5 h3 (q1 F) (kc5 I K _1 F _0)
set_option maxHeartbeats 0 in
lemma h4x19{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R297 p a b)(_1:R144 p b c):GoalH4 p a:=by
 have ⟨⟨_,_,h1,h2,h3,h4,h5,E⟩,F,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases H:1≤c.B
 ·by_cases I:2*c.A+p≤c.R
  ·by_cases K:2*c.A+p≤c.U
   ·have M:=dM h3 (q6 H _1 I E K _0);have N:=dM h4 (q4 E _0 _1 M);have O:=dM h5 (q5 E _1 M N _0);exact q2 _0 O
   ·have M:=dP h3 (q6 H _1 I E K _0)
    by_cases N:2*g.A+p≤g.Q
    ·have O:=dM h4 (q5 E _0 _1 M N);have S:=dM h5 (q5 E _1 M O _0);exact q2 _0 S
    ·have O:=dS h4 (q5 E _0 _1 M N);have S:=dM h5 (q5 E _1 M O _0);exact q2 _0 S
  ·by_cases K:2*c.A+p≤c.U
   ·have M:=dX h3 (q6 H _1 I E K _0)
    by_cases N:2*g.A+p≤g.U
    ·have O:=dM h4 (q5 E _0 _1 M N);have S:=dM h5 (q5 E _1 M O _0);exact q2 _0 S
    ·have O:=dP h4 (q5 E _0 _1 M N)
     by_cases S:2*k.A+p≤k.Q
     ·have T:=dM h5 (q6 E _1 M O S _0);exact q2 _0 T
     ·have T:=dS h5 (q6 E _1 M O S _0);exact q2 _0 T
   ·have M:=dY h3 (q6 H _1 I E K _0)
    by_cases N:2*g.A+p≤g.Q
    ·by_cases O:2*g.A+p≤g.U
     ·have S:=dM h4 (q6 E _0 _1 M N O);have T:=dM h5 (q5 E _1 M S _0);exact q2 _0 T
     ·have S:=dP h4 (q6 E _0 _1 M N O)
      by_cases T:2*k.A+p≤k.Q
      ·have W:=dM h5 (q6 E _1 M S T _0);exact q2 _0 W
      ·have W:=dS h5 (q6 E _1 M S T _0);exact q2 _0 W
    ·have O:=dS h4 (q5 E _0 _1 M N);have S:=dM h5 (q5 E _1 M O _0);exact q2 _0 S
 ·by_cases I:2*c.A+p≤c.U
  ·have K:=i0 h3 (q5 H _1 E I _0)
   by_cases M:2*g.A+p≤g.U
   ·have N:=ds h4 (q6 E _0 _1 K F M);have O:=dM h5 (q5 E _1 K N _0);exact q2 _0 O
   ·have N:=dt h4 (q6 E _0 _1 K F M)
    by_cases O:2*k.A+p≤k.V
    ·by_cases S:2*k.A+p≤k.Q
     ·have T:=dM h5 (q7 E _1 K N S O _0);exact q2 _0 T
     ·have T:=dS h5 (q7 E _1 K N S O _0);exact q2 _0 T
    ·exact ck p 1 9 5 h5 (q1 E) (kc6 E _1 K N _0 O)
  ·have K:=i1 h3 (q5 H _1 E I _0);have M:=dt h4 (q6 E _0 _1 K F H);exact ck p 1 9 5 h5 (q1 E) (kc5 E _1 K M _0)
set_option maxHeartbeats 0 in
lemma h4x20{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R297 p a b)(_1:R145 p b c):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤c.B
 ·by_cases K:2*c.A+p≤c.V
  ·by_cases M:2*c.A+p≤c.R
   ·by_cases N:2*c.A+p≤c.Q
    ·by_cases O:2*c.A+p≤c.U
     ·have S:=dM h3 (q8 I _1 M N O K F _0)
      have T:=dM h4 (q4 F _0 _1 S)
      by_cases W:1≤k.B
      ·have X:=dM h5 (q6 W _1 S T F _0);exact q2 _0 X
      ·have X:=fV h5 (q7 W E F T _1 S _0);exact q2 H X
     ·have S:=dP h3 (q8 I _1 M N O K F _0)
      by_cases T:2*g.A+p≤g.Q
      ·have W:=dM h4 (q5 F _0 _1 S T);have X:=dM h5 (q5 F _1 S W _0);exact q2 _0 X
      ·have W:=dS h4 (q5 F _0 _1 S T);have X:=dM h5 (q5 F _1 S W _0);exact q2 _0 X
    ·have O:=dS h3 (q7 I _1 M N F K _0)
     by_cases S:1≤g.B
     ·have T:=dM h4 (q5 S _1 O F _0);have W:=fV h5 (q6 F O T E _1 _0);exact q2 H W
     ·have T:=fV h4 (q6 S E F O _1 _0);have W:=fq h5 (q6 F O T H _1 _0);exact q2 H W
   ·by_cases N:2*c.A+p≤c.Q
    ·by_cases O:2*c.A+p≤c.U
     ·have S:=dX h3 (q8 I _1 M N O K F _0)
      by_cases T:2*g.A+p≤g.R
      ·by_cases W:2*g.A+p≤g.U
       ·have X:=dM h4 (q6 F _0 _1 S T W);have Y:=fV h5 (q7 F _1 M S X E _0);exact q2 H Y
       ·have X:=dP h4 (q6 F _0 _1 S T W)
        by_cases Y:1≤k.B
        ·by_cases Z:2*k.A+p≤k.Q
         ·have z0:=dM h5 (q7 Y _1 S X F Z _0);exact q2 _0 z0
         ·have z0:=dS h5 (q7 Y _1 S X F Z _0);exact q2 _0 z0
        ·by_cases Z:2*k.A+p≤k.Q
         ·have z0:=fV h5 (q7 Y _0 _1 S X F Z);exact q2 H z0
         ·have z0:=fX h5 (q7 Y _0 _1 S X F Z);exact q2 H z0
      ·have W:=dY h4 (q5 F _0 _1 S T)
       by_cases X:1≤k.B
       ·by_cases Y:2*k.A+p≤k.R
        ·have Z:=dS h5 (q7 X _1 S W Y F _0);exact q2 _0 Z
        ·have Z:=dZ h5 (q7 X _1 S W Y F _0);exact q4 F _0 _1 Z
       ·by_cases Y:2*k.A+p≤1+k.R
        ·by_cases Z:2*k.A+p≤k.Q
         ·have z0:=fV h5 (q8 X _0 _1 S W Y Z F);exact q2 H z0
         ·have z0:=fX h5 (q8 X _0 _1 S W Y Z F);exact q2 H z0
        ·by_cases Z:2*k.A+p≤k.Q
         ·have z0:=i0 h5 (q8 X _0 _1 S W Y Z F);exact q2 H z0
         ·have z0:=i2 h5 (q8 X _0 _1 S W Y F Z);exact q2 H z0
     ·have S:=dY h3 (q8 I _1 M N O K F _0)
      by_cases T:2*g.A+p≤g.R
      ·by_cases W:2*g.A+p≤g.Q
       ·by_cases X:2*g.A+p≤g.U
        ·have Y:=dM h4 (q7 F _0 _1 S T W X);have Z:=dM h5 (q5 F _1 S Y _0);exact q2 _0 Z
        ·have Y:=dP h4 (q7 F _0 _1 S T W X)
         by_cases Z:2*k.A+p≤k.Q
         ·have z0:=dM h5 (q6 F _1 S Y Z _0);exact q2 _0 z0
         ·have z0:=dS h5 (q6 F _1 S Y Z _0);exact q2 _0 z0
       ·have X:=dS h4 (q6 F _0 _1 S T W);have Y:=dM h5 (q5 F _1 S X _0);exact q2 _0 Y
      ·have W:=dY h4 (q5 F _0 _1 S T)
       by_cases X:2*k.A+p≤k.R
       ·have Y:=dS h5 (q6 F _1 S W X _0);exact q2 _0 Y
       ·have Y:=dZ h5 (q6 F _1 S W X _0);exact q4 F _0 _1 Y
    ·have O:=dZ h3 (q7 I _1 M F N K _0)
     by_cases S:1≤g.B
     ·by_cases T:2*g.A+p≤g.R
      ·by_cases W:2*g.A+p≤g.U
       ·have X:=dM h4 (q7 S _1 O T F W _0);have Y:=fV h5 (q6 F O X E _1 _0);exact q2 H Y
       ·have X:=dP h4 (q7 S _1 O T F W _0)
        by_cases Y:2*k.A+p≤k.Q
        ·have Z:=fV h5 (q6 F O X _1 Y _0);exact q2 H Z
        ·have Z:=fX h5 (q6 F O X _1 Y _0);exact q2 H Z
      ·have W:=dY h4 (q6 S _1 O T F _0)
       by_cases X:2*k.A+p≤1+k.R
       ·by_cases Y:2*k.A+p≤k.Q
        ·have Z:=fV h5 (q8 F O W _1 X Y S _0);exact q2 H Z
        ·have Z:=fX h5 (q8 F O W _1 X Y S _0);exact q2 H Z
       ·by_cases Y:2*k.A+p≤k.Q
        ·have Z:=i0 h5 (q8 F O W _1 X Y S _0);exact q2 H Z
        ·have Z:=i2 h5 (q8 F O W _1 X Y S _0);exact q2 H Z
     ·by_cases T:2*g.A+p≤1+g.R
      ·have W:=fV h4 (q7 S E F O _1 T _0);have X:=ft h5 (q7 F O W H _1 M _0);exact q2 H X
      ·have W:=i1 h4 (q7 S E F O _1 T _0)
       by_cases X:2*k.A+p≤k.R
       ·have Y:=ft h5 (q8 F O W _1 H X S _0);exact q2 H Y
       ·have Y:=fy h5 (q8 F O W _1 H X S _0);exact q2 H Y
  ·exact ck p 1 9 5 h3 (q1 F) (kc5 I _1 F _0 K)
 ·by_cases K:1≤c.C
  ·by_cases M:2*c.A+p≤c.V
   ·by_cases N:2*c.A+p≤c.Q
    ·by_cases O:2*c.A+p≤c.U
     ·have S:=i0 h3 (q8 I K _1 F N O M _0)
      by_cases T:1+2*g.A+p≤g.R
      ·have W:=dt h4 (q6 F _0 _1 S H T)
       by_cases X:1≤k.B
       ·exact ck p 1 9 5 h5 (q1 F) (kc6 X W F _0 _1 S)
       ·by_cases Y:2*k.A+p≤k.Q
        ·have Z:=fV h5 (q7 X _0 _1 S W F Y);exact q2 H Z
        ·have Z:=fX h5 (q7 X _0 _1 S W F Y);exact q2 H Z
      ·have W:=dz h4 (q6 F _0 _1 S H T)
       by_cases X:1≤k.B
       ·exact ck p 1 9 5 h5 (q1 F) (kc6 X W F _0 _1 S)
       ·have Y:=i2 h5 (q6 X _0 _1 S W F);exact q2 H Y
     ·have S:=i1 h3 (q8 I K _1 F N O M _0)
      by_cases T:1+2*g.A+p≤g.R
      ·have W:=dt h4 (q7 F _0 _1 S H T I);exact ck p 1 9 5 h5 (q1 F) (kc5 F _1 S W _0)
      ·have W:=dz h4 (q7 F _0 _1 S H T I);exact ck p 1 9 5 h5 (q1 F) (kc5 F _1 S W _0)
    ·have O:=i2 h3 (q7 I K _1 F N M _0)
     by_cases S:1≤g.B
     ·by_cases T:1+2*g.A+p≤g.R
      ·have W:=dt h4 (q7 S H O T F _1 _0)
       by_cases X:2*k.A+p≤k.Q
       ·have Y:=fV h5 (q6 F O W _1 X _0);exact q2 H Y
       ·have Y:=fX h5 (q6 F O W _1 X _0);exact q2 H Y
      ·have W:=dz h4 (q7 S H O T F _1 _0);have X:=i2 h5 (q5 F O W _1 _0);exact q2 H X
     ·by_cases T:2*g.A+p≤g.R
      ·have W:=ft h4 (q7 S O H T F _1 _0);have X:=fu h5 (q6 F O W _1 S _0);exact q2 H X
      ·have W:=fy h4 (q7 S O H T F _1 _0);have X:=fz h5 (q5 F O W _1 _0);exact q2 H X
   ·exact ck p 2 9 5 h3 (q1 F) (kc6 I K _1 F _0 M)
  ·exact ck p 3 9 5 h3 (q1 F) (kc5 I K _1 F _0)
set_option maxHeartbeats 0 in
lemma h4x21{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R297 p a b)(_1:R268 p b c):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤c.B
 ·by_cases K:1+2*c.A+p≤c.R
  ·by_cases M:2*c.A+p≤c.U
   ·have N:=ds h3 (q6 I _1 _0 K F M);have O:=dM h4 (q4 F _0 _1 N);have S:=dM h5 (q5 F _1 N O _0);exact q2 _0 S
   ·have N:=dt h3 (q6 I _1 _0 K F M)
    by_cases O:2*g.A+p≤g.Q
    ·have S:=dM h4 (q5 F _0 _1 N O)
     by_cases T:1≤k.B
     ·have W:=dM h5 (q5 T N S F _0);exact q2 _0 W
     ·have W:=fV h5 (q6 T E F S N _0);exact q2 H W
    ·have S:=dS h4 (q5 F _0 _1 N O)
     by_cases T:1≤k.B
     ·have W:=dM h5 (q5 T N S F _0);exact q2 _0 W
     ·have W:=fV h5 (q6 T E F S N _0);exact q2 H W
  ·by_cases M:2*c.A+p≤c.U
   ·have N:=dy h3 (q6 I _1 _0 K F M)
    by_cases O:2*g.A+p≤g.U
    ·have S:=dM h4 (q5 F _0 _1 N O);have T:=dM h5 (q5 F _1 N S _0);exact q2 _0 T
    ·have S:=dP h4 (q5 F _0 _1 N O)
     by_cases T:2*k.A+p≤k.Q
     ·have W:=dM h5 (q6 F _1 N S T _0);exact q2 _0 W
     ·have W:=dS h5 (q6 F _1 N S T _0);exact q2 _0 W
   ·have N:=dz h3 (q6 I _1 _0 K F M)
    by_cases O:2*g.A+p≤g.Q
    ·by_cases S:2*g.A+p≤g.U
     ·have T:=dM h4 (q6 F _0 _1 N O S)
      by_cases W:1≤k.B
      ·have X:=dM h5 (q5 W N T F _0);exact q2 _0 X
      ·have X:=fV h5 (q6 W E F T N _0);exact q2 H X
     ·have T:=dP h4 (q6 F _0 _1 N O S)
      by_cases W:2*k.A+p≤k.Q
      ·have X:=dM h5 (q6 F _1 N T W _0);exact q2 _0 X
      ·have X:=dS h5 (q6 F _1 N T W _0);exact q2 _0 X
    ·have S:=dS h4 (q5 F _0 _1 N O)
     by_cases T:1≤k.B
     ·have W:=dM h5 (q5 T N S F _0);exact q2 _0 W
     ·have W:=fV h5 (q6 T E F S N _0);exact q2 H W
 ·by_cases K:2*c.A+p≤c.U
  ·have M:=fx h3 (q6 I _1 _0 F H K)
   by_cases N:2*g.A+p≤g.U
   ·have O:=ds h4 (q5 F _0 _1 M N);have S:=dM h5 (q5 F _1 M O _0);exact q2 _0 S
   ·have O:=dt h4 (q5 F _0 _1 M N);have S:=dS h5 (q6 F _1 M O H _0);exact q2 _0 S
  ·have M:=fy h3 (q6 I _1 _0 F H K)
   by_cases N:2*g.A+p≤g.U
   ·have O:=ds h4 (q6 F _0 _1 M H N);have S:=fV h5 (q6 F H _0 _1 M O);exact q2 H S
   ·have O:=dt h4 (q6 F _0 _1 M H N);have S:=dS h5 (q6 F _1 M O H _0);exact q2 _0 S
set_option maxHeartbeats 0 in
lemma h4x22{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R297 p a b)(_1:R269 p b c):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤c.B
 ·by_cases K:2*c.A+p≤c.V
  ·by_cases M:1+2*c.A+p≤c.R
   ·by_cases N:2*c.A+p≤c.Q
    ·by_cases O:2*c.A+p≤c.U
     ·have S:=ds h3 (q8 I _1 _0 M N O K F);have T:=dM h4 (q4 F _0 _1 S);have W:=fV h5 (q6 F _1 S T E _0);exact q2 H W
     ·have S:=dt h3 (q8 I _1 _0 M N O K F)
      by_cases T:2*g.A+p≤g.Q
      ·have W:=dM h4 (q5 F _0 _1 S T);have X:=fV h5 (q6 F _1 S W E _0);exact q2 H X
      ·have W:=dS h4 (q5 F _0 _1 S T);have X:=fV h5 (q6 F _1 S W E _0);exact q2 H X
    ·have O:=du h3 (q7 I _1 _0 M N F K);have S:=fV h4 (q5 F _0 _1 N O);have T:=fq h5 (q6 F O S H _1 _0);exact q2 H T
   ·by_cases N:2*c.A+p≤c.Q
    ·by_cases O:2*c.A+p≤c.U
     ·have S:=dy h3 (q8 I _1 _0 M N O K F)
      by_cases T:2*g.A+p≤g.U
      ·have W:=dX h4 (q5 F _0 _1 S T);have X:=fW h5 (q5 F _1 S W _0);exact q2 H X
      ·have W:=dY h4 (q5 F _0 _1 S T);have X:=i1 h5 (q6 F _1 S W _0 T);exact q2 H X
     ·have S:=dz h3 (q8 I _1 _0 M N O K F)
      by_cases T:2*g.A+p≤g.R
      ·by_cases W:2*g.A+p≤g.Q
       ·have X:=dM h4 (q6 F _0 _1 S T W);have Y:=fV h5 (q6 F _1 S X E _0);exact q2 H Y
       ·have X:=dS h4 (q6 F _0 _1 S T W);have Y:=fV h5 (q6 F _1 S X E _0);exact q2 H Y
      ·by_cases W:2*g.A+p≤g.U
       ·have X:=dX h4 (q6 F _0 _1 S T W);have Y:=fW h5 (q6 F _1 S X _0 T);exact q2 H Y
       ·have X:=dY h4 (q6 F _0 _1 S T W);have Y:=i1 h5 (q6 F _1 S X _0 W);exact q2 H Y
    ·have O:=dA h3 (q7 I _1 _0 M F N K)
     by_cases S:2*g.A+p≤g.U
     ·have T:=i0 h4 (q5 F _0 _1 O S);have W:=ft h5 (q6 F O T H _1 _0);exact q2 H W
     ·have T:=i1 h4 (q5 F _0 _1 O S);have W:=fy h5 (q6 F O T _1 H _0);exact q2 H W
  ·exact ck p 1 8 5 h3 (q1 F) (kc5 I _1 _0 F K)
 ·by_cases K:1≤c.C
  ·by_cases M:2*c.A+p≤c.V
   ·by_cases N:2*c.A+p≤c.Q
    ·by_cases O:2*c.A+p≤c.U
     ·have S:=fx h3 (q8 I K _0 _1 F N O M);have T:=dz h4 (q4 F _0 _1 S);have W:=i0 h5 (q5 F _1 S T _0);exact q2 H W
     ·have S:=fy h3 (q8 I K _0 _1 F N O M);have T:=dz h4 (q4 F _0 _1 S);have W:=i0 h5 (q5 F _1 S T _0);exact q2 H W
    ·have O:=fz h3 (q7 I K _1 F N M _0);have S:=fy h4 (q7 F _0 _1 N O E I);have T:=fx h5 (q5 F O S _0 _1);exact q2 H T
   ·exact ck p 2 8 5 h3 (q1 F) (kc6 I K _1 _0 F M)
  ·exact ck p 3 8 5 h3 (q1 F) (kc5 I K _1 _0 F)
set_option maxHeartbeats 0 in
lemma h4x17{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R297 p a b):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤b.B
 ·by_cases K:1+2*b.A+p≤b.R
  ·by_cases M:2*b.A+p≤b.U
   ·have N:=ds h2 (q6 I H _0 K F M)
    by_cases O:1≤c.B
    ·have S:=dM h3 (q4 O N F _0)
     have T:=dM h4 (q4 F _0 N S)
     by_cases W:1≤k.B
     ·have X:=dM h5 (q6 W N S T F _0);exact q2 _0 X
     ·have X:=fV h5 (q7 W E F T N S _0);exact q2 H X
    ·have S:=fV h3 (q4 O N F _0)
     have T:=ds h4 (q5 F _0 N S H)
     by_cases W:1≤k.B
     ·have X:=dM h5 (q4 W T F _0);exact q2 _0 X
     ·have X:=fV h5 (q4 W T F _0);exact q2 H X
   ·have _1:=dt h2 (q6 I H _0 K F M);exact h4x18 _c _n5 hne _0 _1
  ·by_cases M:2*b.A+p≤b.U
   ·have _1:=dy h2 (q6 I H _0 K F M);exact h4x19 _c _n5 hne _0 _1
   ·have _1:=dz h2 (q6 I H _0 K F M);exact h4x20 _c _n5 hne _0 _1
 ·by_cases K:2*b.A+p≤b.R
  ·by_cases M:2*b.A+p≤b.U
   ·have N:=fq h2 (q6 I _0 H K F M)
    by_cases O:1≤c.B
    ·have S:=ds h3 (q5 O N E F _0);have T:=dM h4 (q4 F _0 N S);have W:=fV h5 (q7 F _0 I N S T E);exact q2 H W
    ·have S:=fq h3 (q5 O E F N _0);have T:=ds h4 (q5 F _0 N S E);have W:=fV h5 (q6 F _0 I N S T);exact q2 H W
   ·have N:=ft h2 (q6 I _0 H K F M)
    by_cases O:1≤c.B
    ·by_cases S:2*c.A+p≤c.V
     ·have T:=du h3 (q8 O N E F _0 I M S);have W:=fV h4 (q6 F _0 I M N T);have X:=fq h5 (q6 F T W H N _0);exact q2 H X
     ·exact ck p 1 8 5 h3 (q1 F) (kc6 O N E F _0 S)
    ·by_cases S:1≤c.C
     ·by_cases T:2*c.A+p≤c.V
      ·have W:=fu h3 (q8 O S N F _0 I M T);have X:=fq h4 (q7 F _0 I M N W E);have Y:=fq h5 (q5 F W X E _0);exact q2 H Y
      ·exact ck p 2 8 5 h3 (q1 F) (kc7 O S N E F _0 T)
     ·exact ck p 3 8 5 h3 (q1 F) (kc7 O S M N E F _0)
  ·by_cases M:2*b.A+p≤b.U
   ·have _1:=fx h2 (q6 I _0 H K F M);exact h4x21 _c _n5 hne _0 _1
   ·have _1:=fy h2 (q6 I _0 H K F M);exact h4x22 _c _n5 hne _0 _1
set_option maxHeartbeats 0 in
lemma h4x23{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R298 p a b):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤b.B
 ·by_cases K:2*b.A+p≤b.V
  ·by_cases M:1+2*b.A+p≤b.R
   ·by_cases N:2*b.A+p≤b.Q
    ·have O:=dt h2 (q7 I H _0 M N F K)
     by_cases S:1≤c.B
     ·exact ck p 1 9 5 h3 (q1 F) (kc4 S O F _0)
     ·exact ck p 2 9 5 h3 (q1 F) (kc4 S _0 O F)
    ·have O:=du h2 (q7 I H _0 M N F K)
     by_cases S:1≤c.B
     ·have T:=dM h3 (q4 S O F _0)
      have W:=fV h4 (q5 F O T E _0)
      by_cases X:1≤k.B
      ·have Y:=dt h5 (q7 X H W F _0 O T);exact q3 F _0 Y
      ·have Y:=ft h5 (q7 X W H F _0 O T);exact q2 H Y
     ·have T:=fV h3 (q4 S O F _0)
      have W:=ft h4 (q5 F O T H _0)
      by_cases X:1≤k.B
      ·exact ck p 1 8 5 h5 (q1 F) (kc8 X W E F _0 O S T)
      ·exact ck p 2 8 5 h5 (q1 F) (kc8 X T W E F _0 O S)
   ·by_cases N:2*b.A+p≤b.Q
    ·have O:=dz h2 (q7 I H _0 M N F K)
     by_cases S:1≤c.B
     ·exact ck p 1 9 5 h3 (q1 F) (kc4 S O F _0)
     ·exact ck p 2 9 5 h3 (q1 F) (kc4 S _0 O F)
    ·have O:=dA h2 (q7 I H _0 M F N K)
     by_cases S:1≤c.B
     ·by_cases T:2*c.A+p≤c.R
      ·have W:=dP h3 (q5 S O T F _0)
       by_cases X:2*g.A+p≤g.Q
       ·have Y:=fV h4 (q5 F O W _0 X);have Z:=fq h5 (q6 F _0 O W Y H);exact q2 H Z
       ·have Y:=fX h4 (q5 F O W _0 X)
        by_cases Z:2*k.A+p≤k.U
        ·have z0:=fq h5 (q7 F _0 O W Y H Z);exact q2 H z0
        ·have z0:=ft h5 (q7 F _0 O W Y H Z);exact q2 H z0
      ·have W:=dY h3 (q5 S O T F _0)
       by_cases X:2*g.A+p≤1+g.R
       ·by_cases Y:2*g.A+p≤g.Q
        ·have Z:=fV h4 (q7 F O W _0 X Y S);have z0:=ft h5 (q6 F _0 O W Z H);exact q2 H z0
        ·have Z:=fX h4 (q7 F O W _0 X Y S);have z0:=ft h5 (q6 F _0 O W Z H);exact q2 H z0
       ·by_cases Y:2*g.A+p≤g.Q
        ·have Z:=i0 h4 (q7 F O W _0 X Y S)
         by_cases z0:2*k.A+p≤k.R
         ·have z1:=ft h5 (q7 F _0 O W Z H z0);exact q2 H z1
         ·have z1:=fy h5 (q7 F _0 O W Z H z0);exact q2 H z1
        ·have Z:=i2 h4 (q7 F O W _0 X Y S)
         by_cases z0:2*k.A+p≤k.R
         ·have z1:=ft h5 (q7 F _0 O W Z H z0);exact q2 H z1
         ·have z1:=fy h5 (q7 F _0 O W Z H z0);exact q2 H z1
     ·have T:=i1 h3 (q4 S O F _0)
      by_cases W:2*g.A+p≤g.R
      ·have X:=ft h4 (q7 F O T _0 H W S);exact ck p 2 8 5 h5 (q1 F) (kc6 F _0 O T X E)
      ·have X:=fy h4 (q7 F O T _0 H W S);exact ck p 2 8 5 h5 (q1 F) (kc5 F _0 O T X)
  ·by_cases M:b.V≤0
   ·by_cases N:1+2*b.A+p≤b.R
    ·have O:=dG h2 (q6 I H _0 N F M)
     by_cases S:1≤c.D
     ·by_cases T:2*c.A+p≤1+c.Q
      ·have W:=js h3 (q5 O S F T _0)
       by_cases X:2*g.A+p≤g.V
       ·have Y:=ft h4 (q6 O W H F _0 X)
        by_cases Z:1≤k.B
        ·have z0:=du h5 (q7 Z Y E F _0 O W);exact q2 _0 z0
        ·have z0:=fu h5 (q6 Z O W Y F _0);exact q2 H z0
       ·exact ck p 2 8 5 h4 (q1 F) (kc6 O W H F _0 X)
      ·have W:=ju h3 (q5 O S F T _0);exact ck p 2 8 5 h4 (q1 F) (kc5 F O W H _0)
     ·by_cases T:2*c.A+p≤c.R+c.Q
      ·by_cases W:2*c.A+p≤c.Q
       ·have X:=lL h3 (q5 O S _0 F W)
        have Y:=fq h4 (q5 O X H F _0)
        by_cases Z:1≤k.B
        ·have z0:=ds h5 (q5 Z Y E F _0);exact q3 F _0 z0
        ·have z0:=fq h5 (q5 Z E F Y _0);exact q2 H z0
       ·have X:=lN h3 (q6 O S _0 F T W);have Y:=ft h4 (q5 O X H F _0);exact ck p 2 8 5 h5 (q1 F) (kc6 F X Y _0 O E)
      ·have W:=lT h3 (q5 O S _0 T F);exact ck p 2 8 5 h4 (q1 F) (kc5 O W H F _0)
    ·have O:=dI h2 (q6 I H _0 N F M)
     by_cases S:1≤c.D
     ·have T:=jv h3 (q6 O S F _0 I N);exact ck p 2 8 5 h4 (q1 F) (kc6 F O T H _0 I)
     ·by_cases T:2*c.A+p≤1+c.U
      ·have W:=lT h3 (q5 O S _0 F T);exact ck p 2 8 5 h4 (q1 F) (kc5 O W H F _0)
      ·have W:=lU h3 (q5 O S _0 F T);exact ck p 2 8 5 h4 (q1 F) (kc5 F O W _0 H)
   ·exact ck p 1 8 5 h2 (q1 F) (kc6 I H _0 F K M)
 ·by_cases K:1≤b.C
  ·by_cases M:2*b.A+p≤b.V
   ·by_cases N:2*b.A+p≤b.R
    ·by_cases O:2*b.A+p≤b.Q
     ·have S:=ft h2 (q8 I K H _0 N O F M)
      by_cases T:1≤c.B
      ·exact ck p 1 8 5 h3 (q1 F) (kc5 T S E F _0)
      ·exact ck p 2 8 5 h3 (q1 F) (kc5 T _0 S E F)
     ·have S:=fu h2 (q8 I K H _0 N O F M)
      by_cases T:1≤c.B
      ·have W:=dt h3 (q5 T S E F _0);exact ck p 2 9 5 h4 (q1 F) (kc5 F S W _0 I)
      ·have W:=ft h3 (q5 T E F S _0);exact ck p 2 8 5 h4 (q1 F) (kc6 F S W _0 E I)
    ·by_cases O:2*b.A+p≤b.Q
     ·have S:=fy h2 (q8 I K _0 H N O F M)
      by_cases T:1≤c.B
      ·exact ck p 1 8 5 h3 (q1 F) (kc4 T S _0 F)
      ·exact ck p 2 8 5 h3 (q1 F) (kc4 T _0 S F)
     ·have S:=fz h2 (q8 I K H _0 N F O M)
      by_cases T:1≤c.B
      ·by_cases W:1+2*c.A+p≤c.R
       ·have X:=dt h3 (q5 T S _0 W F);exact ck p 2 9 5 h4 (q1 F) (kc4 F S X _0)
       ·have X:=dz h3 (q5 T S _0 W F);exact ck p 2 9 5 h4 (q1 F) (kc4 F S X _0)
      ·have W:=fy h3 (q7 T E F S _0 H N);exact ck p 2 8 5 h4 (q1 F) (kc4 F S W _0)
   ·exact ck p 2 8 5 h2 (q1 F) (kc6 I K H _0 F M)
  ·by_cases M:2*b.A+p≤b.V
   ·by_cases N:2*b.A+p≤1+b.Q
    ·have O:=iZ h2 (q7 I K _0 H F N M)
     by_cases S:1≤c.B
     ·exact ck p 1 8 5 h3 (q1 F) (kc4 S O _0 F)
     ·exact ck p 2 8 5 h3 (q1 F) (kc4 S O _0 F)
    ·have O:=j1 h2 (q7 I K _0 H F N M)
     by_cases S:1≤c.B
     ·exact ck p 1 8 5 h3 (q1 F) (kc4 S O _0 F)
     ·exact ck p 2 8 5 h3 (q1 F) (kc4 S O _0 F)
   ·by_cases N:b.V≤0
    ·by_cases O:2*b.A+p≤1+b.Q
     ·have S:=jg h2 (q7 I K _0 H F O N);exact ck p 4 8 5 h3 (q1 F) (kc3 F _0 S)
     ·have S:=jh h2 (q7 I K _0 H F O N);exact ck p 3 8 5 h3 (q1 F) (kc4 S F _0 O)
    ·exact ck p 3 8 5 h2 (q1 F) (kc7 I K _0 H F M N)
set_option maxHeartbeats 0 in
lemma h4x25{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R299 p a b)(_1:R145 p b c):GoalH4 p a:=by
 have ⟨⟨E,_,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤c.C
 ·by_cases K:2*c.A+p≤c.V
  ·by_cases M:2*c.A+p≤c.Q
   ·by_cases N:2*c.A+p≤c.U
    ·have O:=i0 h3 (q8 F _0 _1 I M N K E)
     by_cases S:1+2*g.A+p≤g.R
     ·have T:=dt h4 (q7 _0 _1 O H S F E)
      by_cases W:1≤k.B
      ·exact ck p 1 9 5 h5 (q1 F) (kc7 W T E F _0 _1 O)
      ·by_cases X:2*k.A+p≤k.Q
       ·have Y:=fV h5 (q8 W _0 _1 O T F X E);exact q2 H Y
       ·have Y:=fX h5 (q8 W _0 _1 O T F X E);exact q2 H Y
     ·have T:=dz h4 (q7 _0 _1 O H S F E)
      by_cases W:1≤k.B
      ·exact ck p 1 9 5 h5 (q1 F) (kc7 W T E F _0 _1 O)
      ·have X:=i2 h5 (q7 W _0 _1 O T F E);exact q2 H X
    ·have O:=i1 h3 (q8 F _0 _1 I M N K E)
     by_cases S:1+2*g.A+p≤g.R
     ·have T:=dt h4 (q7 _0 _1 O H S F E);exact ck p 1 9 5 h5 (q1 F) (kc6 F _1 O T E _0)
     ·have T:=dz h4 (q7 _0 _1 O H S F E);exact ck p 1 9 5 h5 (q1 F) (kc6 F _1 O T E _0)
   ·have N:=i2 h3 (q7 F _0 _1 I M K E)
    by_cases O:1≤g.B
    ·by_cases S:1+2*g.A+p≤g.R
     ·have T:=dt h4 (q8 O H N S F _1 E _0)
      by_cases W:2*k.A+p≤k.Q
      ·have X:=fV h5 (q7 F N T _1 W E _0);exact q2 H X
      ·have X:=fX h5 (q7 F N T _1 W E _0);exact q2 H X
     ·have T:=dz h4 (q8 O H N S F _1 E _0);have W:=i2 h5 (q6 F N T _1 E _0);exact q2 H W
    ·by_cases S:2*g.A+p≤g.R
     ·have T:=ft h4 (q8 O N H S F _1 E _0);have W:=fu h5 (q7 F N T _1 O E _0);exact q2 H W
     ·have T:=fy h4 (q8 O N H S F _1 E _0);have W:=fz h5 (q6 F N T _1 E _0);exact q2 H W
  ·exact ck p 2 9 5 h3 (q1 F) (kc6 F _0 _1 I E K)
 ·exact ck p 3 9 5 h3 (q1 F) (kc5 F _0 _1 I E)
set_option maxHeartbeats 0 in
lemma h4x24{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R299 p a b):GoalH4 p a:=by
 have ⟨⟨E,F,h1,h2,h3,h4,h5,H⟩,I,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases K:1≤b.B
 ·by_cases M:1+2*b.A+p≤b.R
  ·by_cases N:2*b.A+p≤b.U
   ·have O:=ds h2 (q7 K I _0 M H N E)
    have S:=fV h3 (q4 H _0 O E)
    have T:=ds h4 (q6 _0 O S I H E)
    by_cases W:1≤k.B
    ·have X:=dM h5 (q5 W T H E _0);exact q2 _0 X
    ·have X:=fV h5 (q5 W T H E _0);exact q2 I X
   ·have O:=dt h2 (q7 K I _0 M H N E)
    by_cases S:1≤c.C
    ·by_cases T:2*c.A+p≤c.V
     ·by_cases W:2*c.A+p≤c.Q
      ·have X:=fV h3 (q7 H _0 O S W T E)
       by_cases Y:1≤g.B
       ·have Z:=ds h4 (q7 Y I X H O E _0)
        by_cases z0:1≤k.B
        ·have z1:=dM h5 (q5 z0 Z H E _0);exact q2 _0 z1
        ·have z1:=fV h5 (q5 z0 Z H E _0);exact q2 I z1
       ·have Z:=fq h4 (q7 Y X I H O E _0)
        by_cases z0:1≤k.B
        ·have z1:=ds h5 (q6 z0 Z F H E _0);exact q3 H _0 z1
        ·have z1:=fq h5 (q6 z0 F H Z E _0);exact q2 I z1
      ·have X:=fX h3 (q7 H _0 O S W T E)
       by_cases Y:1≤g.B
       ·have Z:=ds h4 (q7 Y I X H O E _0);have z0:=fV h5 (q5 H X Z E _0);exact q2 I z0
       ·have Z:=fq h4 (q7 Y X I H O E _0);have z0:=fq h5 (q6 H X Z F E _0);exact q2 I z0
     ·exact ck p 2 9 5 h3 (q1 H) (kc6 H _0 O S E T)
    ·exact ck p 3 9 5 h3 (q1 H) (kc5 H _0 O S E)
  ·by_cases N:2*b.A+p≤b.U
   ·have O:=dy h2 (q7 K I _0 M H N E)
    by_cases S:2*c.A+p≤c.U
    ·have T:=i0 h3 (q5 H _0 O S E)
     by_cases W:2*g.A+p≤g.U
     ·have X:=ds h4 (q7 _0 O T I H W E);have Y:=dM h5 (q6 H O T X E _0);exact q2 _0 Y
     ·have X:=dt h4 (q7 _0 O T I H W E)
      by_cases Y:2*k.A+p≤k.V
      ·by_cases Z:2*k.A+p≤k.Q
       ·have z0:=dM h5 (q8 H O T X Z Y E _0);exact q2 _0 z0
       ·have z0:=dS h5 (q8 H O T X Z Y E _0);exact q2 _0 z0
      ·exact ck p 1 9 5 h5 (q1 H) (kc7 H O T X E _0 Y)
    ·have T:=i1 h3 (q5 H _0 O S E);have W:=dt h4 (q6 _0 O T I H E);exact ck p 1 9 5 h5 (q1 H) (kc6 H O T W E _0)
   ·have _1:=dz h2 (q7 K I _0 M H N E);exact h4x25 _c _n5 hne _0 _1
 ·by_cases M:2*b.A+p≤b.R
  ·by_cases N:2*b.A+p≤b.U
   ·have O:=fq h2 (q7 K _0 I M H N E);have S:=fq h3 (q5 H _0 O F E);have T:=ds h4 (q6 H _0 O S F E);have W:=fV h5 (q7 H _0 K O S T E);exact q2 I W
   ·have O:=ft h2 (q7 K _0 I M H N E)
    by_cases S:1≤c.C
    ·by_cases T:2*c.A+p≤c.V
     ·have W:=fu h3 (q8 H _0 O S K N T E);have X:=fq h4 (q8 H _0 K N O W F E);have Y:=fq h5 (q6 H W X F E _0);exact q2 I Y
     ·exact ck p 2 8 5 h3 (q1 H) (kc7 H _0 O S F E T)
    ·exact ck p 3 8 5 h3 (q1 H) (kc7 H _0 O S N F E)
  ·by_cases N:2*b.A+p≤b.U
   ·have O:=fx h2 (q7 K _0 I M H N E)
    by_cases S:2*c.A+p≤c.U
    ·have T:=fx h3 (q6 H _0 O I S E)
     by_cases W:2*g.A+p≤g.U
     ·have X:=ds h4 (q6 _0 O T H W E);have Y:=dM h5 (q6 H O T X E _0);exact q2 _0 Y
     ·have X:=dt h4 (q6 _0 O T H W E);have Y:=dS h5 (q7 H O T X I _0 E);exact q2 _0 Y
    ·have T:=fy h3 (q6 H _0 O I S E)
     by_cases W:2*g.A+p≤g.U
     ·have X:=ds h4 (q7 _0 O T H I W E);have Y:=fV h5 (q7 H I _0 O T X E);exact q2 I Y
     ·have X:=dt h4 (q7 _0 O T H I W E);have Y:=dS h5 (q7 H O T X I _0 E);exact q2 _0 Y
   ·have O:=fy h2 (q7 K _0 I M H N E)
    by_cases S:1≤c.C
    ·by_cases T:2*c.A+p≤c.V
     ·by_cases W:2*c.A+p≤c.Q
      ·by_cases X:2*c.A+p≤c.U
       ·have Y:=fx h3 (q8 H _0 O S W X T E);have Z:=dz h4 (q5 _0 O Y H E);have z0:=i0 h5 (q6 H O Y Z _0 E);exact q2 I z0
       ·have Y:=fy h3 (q8 H _0 O S W X T E);have Z:=dz h4 (q5 _0 O Y H E);have z0:=i0 h5 (q6 H O Y Z _0 E);exact q2 I z0
      ·have X:=fz h3 (q7 H _0 O S W T E);have Y:=fy h4 (q7 H _0 O W X F E);have Z:=fx h5 (q6 H X Y _0 O E);exact q2 I Z
     ·exact ck p 2 8 5 h3 (q1 H) (kc6 H _0 O S E T)
    ·exact ck p 3 8 5 h3 (q1 H) (kc5 H _0 O S E)
set_option maxHeartbeats 0 in
lemma h4x26{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R308 p a b):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤b.D
 ·by_cases K:2*b.A+p≤1+b.Q
  ·have M:=iS h2 (q5 _0 I H F K)
   by_cases N:1≤c.B
   ·by_cases O:2*c.A+p≤c.V
    ·have S:=ds h3 (q5 N M F O _0)
     by_cases T:1≤g.B
     ·have W:=dM h4 (q4 T S F _0);have X:=fV h5 (q6 F _0 M S W E);exact q2 H X
     ·have W:=fV h4 (q4 T S F _0);have X:=fq h5 (q6 F _0 M S W H);exact q2 H X
    ·exact ck p 1 8 5 h3 (q1 F) (kc5 N M F _0 O)
   ·by_cases O:2*c.A+p≤c.V
    ·have S:=fq h3 (q5 N M F O _0)
     by_cases T:1≤g.B
     ·have W:=ds h4 (q5 T S E F _0);have X:=fV h5 (q5 F _0 M S W);exact q2 H X
     ·have W:=fq h4 (q5 T E F S _0);have X:=fq h5 (q6 F _0 M S W E);exact q2 H X
    ·exact ck p 2 8 5 h3 (q1 F) (kc5 N M F _0 O)
  ·have M:=iU h2 (q5 _0 I H F K)
   by_cases N:1≤c.B
   ·exact ck p 1 8 5 h3 (q1 F) (kc4 N M F _0)
   ·exact ck p 2 8 5 h3 (q1 F) (kc4 N M F _0)
 ·by_cases K:2*b.A+p≤b.Q
  ·have M:=l8 h2 (q5 _0 I H F K)
   by_cases N:1≤c.B
   ·have O:=du h3 (q4 N M F _0)
    by_cases S:1≤g.B
    ·have T:=dM h4 (q5 S O F M _0);have W:=fV h5 (q5 F O T E _0);exact q2 H W
    ·have T:=fV h4 (q5 S O F M _0);have W:=fq h5 (q6 F O T H M _0);exact q2 H W
   ·have O:=fu h3 (q4 N F _0 M)
    by_cases S:1≤g.B
    ·have T:=ds h4 (q6 S O E F M _0);have W:=fV h5 (q4 F O T _0);exact q2 H W
    ·have T:=fq h4 (q6 S E F O M _0);have W:=fq h5 (q5 F O T E _0);exact q2 H W
  ·have M:=ld h2 (q5 _0 I H F K)
   by_cases N:1≤c.B
   ·by_cases O:2*c.A+p≤c.U
    ·have S:=du h3 (q5 N M F _0 O);have T:=fV h4 (q4 F M S _0);have W:=ft h5 (q8 F S T H _0 I K M);exact q2 H W
    ·have S:=dv h3 (q5 N M F _0 O);exact ck p 2 9 5 h4 (q1 F) (kc5 F M S _0 O)
   ·by_cases O:2*c.A+p≤c.U
    ·have S:=fu h3 (q5 N F _0 M O);have T:=ft h4 (q7 F M S E _0 I K);exact ck p 2 8 5 h5 (q1 F) (kc10 F S T _0 M E H I K N)
    ·have S:=fv h3 (q5 N F _0 M O);exact ck p 2 8 5 h4 (q1 F) (kc6 F M S E _0 O)
set_option maxHeartbeats 0 in
lemma h4x27{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R309 p a b):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤b.D
 ·by_cases K:2*b.A+p≤1+b.Q
  ·by_cases M:2*b.A+p≤b.U
   ·have N:=iS h2 (q6 _0 I H F K M)
    by_cases O:2*c.A+p≤c.V
    ·have S:=fq h3 (q4 F _0 N O)
     by_cases T:1≤g.B
     ·have W:=ds h4 (q5 T S E F _0);have X:=fV h5 (q5 F _0 N S W);exact q2 H X
     ·have W:=fq h4 (q5 T E F S _0);have X:=fq h5 (q6 F _0 N S W E);exact q2 H X
    ·exact ck p 2 8 5 h3 (q1 F) (kc4 F _0 N O)
   ·have N:=iT h2 (q6 _0 I H F K M)
    by_cases O:2*c.A+p≤c.V
    ·have S:=fu h3 (q5 F _0 N M O)
     by_cases T:1≤g.B
     ·have W:=ds h4 (q6 T S E F N _0);have X:=fV h5 (q4 F S W _0);exact q2 H X
     ·have W:=fq h4 (q6 T E F S N _0);have X:=fq h5 (q5 F S W E _0);exact q2 H X
    ·by_cases S:c.V≤0
     ·have T:=fJ h3 (q5 F _0 N M S);have W:=j1 h4 (q5 T F N H _0);exact ck p 2 8 5 h5 (q1 F) (kc4 F T W _0)
     ·exact ck p 2 8 5 h3 (q1 F) (kc5 F _0 N O S)
  ·by_cases M:2*b.A+p≤b.Q+b.U
   ·by_cases N:2*b.A+p≤b.U
    ·have O:=iU h2 (q6 _0 I H F K N);exact ck p 2 8 5 h3 (q1 F) (kc3 F _0 O)
    ·have O:=iV h2 (q7 _0 I H F K M N);exact ck p 2 8 5 h3 (q1 F) (kc5 F _0 O N K)
   ·have N:=iW h2 (q5 _0 I H F M);exact ck p 2 8 5 h3 (q1 F) (kc4 F _0 N K)
 ·by_cases K:2*b.A+p≤b.Q
  ·have M:=l9 h2 (q5 _0 I H F K)
   by_cases N:1≤c.C
   ·by_cases O:2*c.A+p≤c.V
    ·have S:=fu h3 (q5 F _0 M N O)
     by_cases T:1≤g.B
     ·have W:=ds h4 (q6 T S E F M _0);have X:=fV h5 (q4 F S W _0);exact q2 H X
     ·have W:=fq h4 (q6 T E F S M _0);have X:=fq h5 (q5 F S W E _0);exact q2 H X
    ·exact ck p 2 8 5 h3 (q1 F) (kc5 F _0 M N O)
   ·by_cases O:2*c.A+p≤c.V
    ·have S:=j1 h3 (q7 F _0 M N I H O)
     by_cases T:1≤g.B
     ·exact ck p 1 8 5 h4 (q1 F) (kc5 T S _0 M F)
     ·exact ck p 2 8 5 h4 (q1 F) (kc5 T S _0 M F)
    ·exact ck p 3 8 5 h3 (q1 F) (kc6 F _0 M N I O)
  ·by_cases M:2*b.A+p≤1+b.Q+b.U
   ·have N:=le h2 (q6 _0 I H F K M)
    by_cases O:1≤c.C
    ·exact ck p 2 8 5 h3 (q1 F) (kc5 F _0 N O I)
    ·exact ck p 3 8 5 h3 (q1 F) (kc5 F _0 N O I)
   ·have N:=lf h2 (q5 _0 I H F M)
    by_cases O:1≤c.C
    ·by_cases S:2*c.A+p≤c.V
     ·have T:=fw h3 (q5 F _0 N O S);exact ck p 2 8 5 h4 (q1 F) (kc6 F N T E _0 O)
     ·exact ck p 2 8 5 h3 (q1 F) (kc5 F _0 N O S)
    ·by_cases S:1≤c.D
     ·exact ck p 3 8 5 h3 (q1 F) (kc5 F _0 N O S)
     ·by_cases T:2*c.A+p≤1+c.Q+c.U
      ·have W:=lo h3 (q7 F _0 N O S H T);have X:=fy h4 (q4 N W F _0);have Y:=jg h5 (q8 _0 N W X F O S T);exact q2 H Y
      ·have W:=lq h3 (q7 F _0 N O S H T);have X:=fB h4 (q7 F N W H _0 O T);exact ck p 3 8 5 h5 (q1 F) (kc7 F H _0 N W X T)
set_option maxHeartbeats 0 in
lemma h4x28{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R310 p a b):GoalH4 p a:=by
 have ⟨⟨_,_,h1,h2,h3,h4,h5,E⟩,F,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases H:1≤b.D
 ·by_cases I:2*b.A+p≤1+b.Q
  ·by_cases K:2*b.A+p≤b.U
   ·have M:=iZ h2 (q6 _0 H F E I K)
    by_cases N:1≤c.B
    ·exact ck p 1 8 5 h3 (q1 E) (kc4 N M _0 E)
    ·exact ck p 2 8 5 h3 (q1 E) (kc4 N M _0 E)
   ·have M:=j0 h2 (q6 _0 H F E I K)
    by_cases N:1≤c.B
    ·by_cases O:c.V≤0
     ·by_cases S:1+2*c.A+p≤c.R
      ·have T:=dF h3 (q6 N M _0 S E O)
       by_cases W:2*g.A+p≤1+g.Q
       ·have X:=js h4 (q6 T _0 M O E W)
        by_cases Y:2*k.A+p≤k.V
        ·have Z:=fq h5 (q8 E _0 M O T X F Y);exact q2 F Z
        ·exact ck p 2 8 5 h5 (q1 E) (kc8 E _0 M O T X F Y)
       ·have X:=ju h4 (q6 T _0 M O E W);exact ck p 2 8 5 h5 (q1 E) (kc7 E _0 M O T X F)
      ·have T:=dH h3 (q6 N M _0 S E O)
       by_cases W:2*g.A+p≤1+g.Q
       ·by_cases X:2*g.A+p≤g.U
        ·have Y:=js h4 (q7 T _0 M O E W X);exact ck p 2 8 5 h5 (q1 E) (kc7 E _0 M O T Y F)
        ·have Y:=jt h4 (q7 T _0 M O E W X);exact ck p 2 8 5 h5 (q1 E) (kc6 E M T Y F _0)
       ·by_cases X:2*g.A+p≤g.U
        ·have Y:=ju h4 (q7 T _0 M O E W X);exact ck p 2 8 5 h5 (q1 E) (kc7 E _0 M O T Y F)
        ·have Y:=jv h4 (q7 T _0 M O E W X);exact ck p 2 8 5 h5 (q1 E) (kc8 E _0 M O T Y F X)
     ·exact ck p 1 8 5 h3 (q1 E) (kc5 N M _0 E O)
    ·by_cases O:c.V≤0
     ·have S:=fK h3 (q6 N M _0 E F O)
      by_cases T:2*g.A+p≤g.U
      ·have W:=iZ h4 (q8 S _0 M O E F N T);exact ck p 2 7 5 h5 (q1 E) (kc6 E M S W F _0)
      ·have W:=j0 h4 (q8 S _0 M O E F N T);exact ck p 2 7 5 h5 (q1 E) (kc5 E M S W _0)
     ·exact ck p 2 8 5 h3 (q1 E) (kc5 N M _0 E O)
  ·by_cases K:2*b.A+p≤b.U
   ·have M:=j1 h2 (q6 _0 H F E I K)
    by_cases N:1≤c.B
    ·exact ck p 1 8 5 h3 (q1 E) (kc4 N M _0 E)
    ·exact ck p 2 8 5 h3 (q1 E) (kc4 N M _0 E)
   ·have M:=j2 h2 (q6 _0 H F E I K)
    by_cases N:1≤c.B
    ·exact ck p 1 8 5 h3 (q1 E) (kc6 N M _0 E K I)
    ·exact ck p 2 8 5 h3 (q1 E) (kc6 N M _0 E K I)
 ·have I:=lp h2 (q4 _0 H F E)
  by_cases K:1≤c.B
  ·exact ck p 1 8 5 h3 (q1 E) (kc5 K I _0 E H)
  ·by_cases M:1≤c.C
   ·exact ck p 2 8 5 h3 (q1 E) (kc6 K M I _0 E H)
   ·exact ck p 3 8 5 h3 (q1 E) (kc6 K M E _0 H I)
set_option maxHeartbeats 0 in
lemma h4x29{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R374 p a b):GoalH4 p a:=by
 have ⟨⟨E,F,h1,h2,h3,h4,h5,H⟩,I,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases K:2*b.A+p≤b.V
 ·by_cases M:b.V≤b.A+p
  ·have N:=fo h2 (q6 _0 I F H K M)
   by_cases O:c.V≤c.A+p
   ·have S:=fo h3 (q6 N F H K _0 O);have T:=fp h4 (q6 S F H N _0 K);have W:=di h5 (q9 _0 K N S T F H I O);exact q3 _0 T W
   ·have S:=fp h3 (q6 N F H K _0 O);have T:=dj h4 (q7 O S F H _0 K N);have W:=dK h5 (q8 _0 K N S T F H I);exact q3 _0 T W
  ·have N:=fp h2 (q5 _0 I F H M)
   by_cases O:c.V≤c.A+p
   ·have S:=di h3 (q6 M N F H _0 O)
    have T:=fS h4 (q5 S F H N _0)
    by_cases W:k.V≤k.A+p
    ·have X:=di h5 (q6 T I H _0 S W);exact q3 _0 T X
    ·have X:=dj h5 (q6 T I H _0 S W);exact q3 H _0 X
   ·have S:=dj h3 (q6 M N F H _0 O)
    have T:=dL h4 (q7 O S F H I _0 N)
    by_cases W:k.V≤k.A+p
    ·have X:=dK h5 (q7 H _0 N S T F W);exact q3 _0 T X
    ·have X:=dL h5 (q7 H _0 N S T F W);exact q3 H _0 X
 ·by_cases M:b.U+b.V≤b.A+p
  ·have N:=fG h2 (q4 _0 I M K)
   by_cases O:c.V≤c.A+p
   ·have S:=lh h3 (q6 N _0 F H I O);have T:=iF h4 (q6 S _0 N I F H);have W:=f9 h5 (q8 F H S T E _0 N I);exact q2 I W
   ·have S:=li h3 (q6 N _0 F H I O);have T:=db h4 (q7 O S I _0 N H F);have W:=fS h5 (q6 T F H S _0 N);exact q2 I W
  ·have N:=fH h2 (q6 _0 I F H M K)
   by_cases O:c.V≤c.A+p
   ·have S:=iX h3 (q7 N M F H I _0 O);have T:=f9 h4 (q6 F H N S I _0);have W:=fp h5 (q8 T _0 N S F H M I);exact q2 I W
   ·have S:=iY h3 (q7 N M F H I _0 O);have T:=da h4 (q6 O S I _0 N H);have W:=fS h5 (q6 T _0 N S F H);exact q2 I W
set_option maxHeartbeats 0 in
lemma h4x30{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R375 p a b):GoalH4 p a:=by
 have ⟨⟨E,F,h1,h2,h3,h4,h5,H⟩,I,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases K:2*b.A+p≤b.V
 ·by_cases M:b.V≤b.A+p
  ·have N:=di h2 (q6 _0 I H F K M)
   by_cases O:c.V≤c.A+p
   ·have S:=fR h3 (q6 N F H K _0 O);have T:=fp h4 (q6 S I F H N _0);have W:=di h5 (q6 _0 N S T F H);exact q3 _0 T W
   ·have S:=fS h3 (q6 N F H K _0 O);have T:=dj h4 (q5 S I H _0 N);have W:=dK h5 (q6 _0 N S T F H);exact q3 _0 T W
  ·have N:=dj h2 (q4 _0 I H M)
   by_cases O:c.V≤c.A+p
   ·have S:=dK h3 (q7 M N F H I O _0)
    have T:=fS h4 (q5 S F H N _0)
    by_cases W:k.V≤k.A+p
    ·have X:=di h5 (q7 T I H _0 N S W);exact q3 _0 T X
    ·have X:=dj h5 (q7 T I H _0 N S W);exact q3 H _0 X
   ·have S:=dL h3 (q7 M N F H I O _0)
    have T:=dL h4 (q6 O S F H N _0)
    by_cases W:k.V≤k.A+p
    ·have X:=dK h5 (q7 H _0 N S T F W);exact q3 _0 T X
    ·have X:=dL h5 (q7 H _0 N S T F W);exact q3 H _0 X
 ·by_cases M:b.U+b.V≤b.A+p
  ·have N:=dB h2 (q5 _0 I H M K)
   by_cases O:c.V≤c.A+p
   ·have S:=lJ h3 (q5 N _0 F H O)
    by_cases T:g.V≤g.A+p
    ·have W:=iX h4 (q7 S N I F H _0 T);have X:=f9 h5 (q7 F H S W N I E);exact q2 I X
    ·have W:=iY h4 (q7 S N I F H _0 T);have X:=da h5 (q9 T W I N S F H _0 E);exact q4 _0 S W X
   ·have S:=lK h3 (q5 N _0 F H O)
    by_cases T:g.V≤g.A+p
    ·have W:=di h4 (q6 S I H _0 N T);have X:=fR h5 (q5 W S F H _0);exact q2 I X
    ·have W:=dj h4 (q6 S I H _0 N T);have X:=dK h5 (q7 T W F H I S _0);exact q3 _0 W X
  ·have N:=dC h2 (q5 _0 I H M K)
   by_cases O:c.V≤c.A+p
   ·have S:=jq h3 (q6 N M F H _0 O)
    by_cases T:g.V≤g.A+p
    ·have W:=fo h4 (q6 S I N _0 T H);have X:=fp h5 (q6 W _0 N S F H);exact q2 I X
    ·have W:=fp h4 (q7 S I F H N T _0);have X:=dj h5 (q6 T W F H _0 S);exact q3 H _0 X
   ·have S:=jr h3 (q6 N M F H _0 O)
    by_cases T:g.V≤g.A+p
    ·have W:=di h4 (q6 S I H _0 N T);have X:=fS h5 (q6 W _0 N S F H);exact q2 I X
    ·have W:=dj h4 (q6 S I H _0 N T);have X:=dL h5 (q7 T W F H I S _0);exact q3 H _0 X
set_option maxHeartbeats 0 in
lemma h4x31{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R377 p a b):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤b.B
 ·by_cases K:2*b.A+p≤b.V
  ·by_cases M:2*b.A+p≤b.Q
   ·have N:=ds h2 (q6 I H _0 F M K)
    by_cases O:1≤c.B
    ·have S:=dM h3 (q4 O N F _0)
     by_cases T:1≤g.B
     ·have W:=dM h4 (q5 T N S F _0);have X:=dM h5 (q6 F _0 I N S W);exact q2 _0 X
     ·have W:=fV h4 (q6 T E F S N _0);have X:=ds h5 (q7 F _0 I N S W H);exact q2 _0 X
    ·have S:=fV h3 (q4 O N F _0)
     by_cases T:1≤g.B
     ·have W:=ds h4 (q6 T H S F N _0);have X:=dM h5 (q6 F _0 I N S W);exact q2 _0 X
     ·have W:=fq h4 (q6 T S H F N _0);have X:=ds h5 (q7 F _0 I N S W E);exact q2 _0 X
   ·have N:=du h2 (q6 I H _0 F M K)
    by_cases O:1≤c.B
    ·have S:=dM h3 (q4 O N F _0);have T:=fV h4 (q5 F N S E _0);have W:=ds h5 (q7 F _0 I N S T H);exact q2 _0 W
    ·have S:=fV h3 (q4 O N F _0);have T:=fq h4 (q5 F N S H _0);have W:=ds h5 (q7 F _0 I N S T E);exact q2 _0 W
  ·by_cases M:b.V≤0
   ·by_cases N:2*b.A+p≤b.Q
    ·have O:=dF h2 (q6 I H _0 F N M)
     by_cases S:2*c.A+p≤1+c.Q
     ·have T:=js h3 (q4 O F _0 S)
      by_cases W:1≤g.B
      ·by_cases X:2*g.A+p≤g.V
       ·have Y:=ds h4 (q7 W H T F O X _0)
        by_cases Z:1≤k.B
        ·have z0:=dM h5 (q4 Z Y F _0);exact q2 _0 z0
        ·have z0:=fV h5 (q4 Z Y F _0);exact q2 H z0
       ·exact ck p 1 8 5 h4 (q1 F) (kc6 W H T F _0 X)
      ·by_cases X:2*g.A+p≤g.V
       ·have Y:=fq h4 (q7 W T H F O X _0)
        by_cases Z:1≤k.B
        ·have z0:=ds h5 (q5 Z Y E F _0);exact q2 _0 z0
        ·have z0:=fq h5 (q5 Z E F Y _0);exact q2 H z0
       ·exact ck p 2 8 5 h4 (q1 F) (kc6 W T H F _0 X)
     ·have T:=ju h3 (q4 O F _0 S)
      by_cases W:1≤g.B
      ·exact ck p 1 8 5 h4 (q1 F) (kc5 W H T F _0)
      ·exact ck p 2 8 5 h4 (q1 F) (kc5 W T H F _0)
    ·have O:=dG h2 (q6 I H _0 F N M)
     by_cases S:2*c.A+p≤1+c.Q
     ·have T:=js h3 (q4 O F _0 S)
      by_cases W:2*g.A+p≤g.V
      ·have X:=fq h4 (q6 O T H F _0 W)
       by_cases Y:1≤k.B
       ·have Z:=ds h5 (q5 Y X E F _0);exact q2 _0 Z
       ·have Z:=fq h5 (q5 Y E F X _0);exact q2 H Z
      ·exact ck p 2 8 5 h4 (q1 F) (kc6 O T H F _0 W)
     ·have T:=ju h3 (q4 O F _0 S);exact ck p 2 8 5 h4 (q1 F) (kc5 F O T H _0)
   ·exact ck p 1 8 5 h2 (q1 F) (kc6 I H _0 F K M)
 ·by_cases K:2*b.A+p≤b.V
  ·by_cases M:2*b.A+p≤b.Q
   ·have N:=fq h2 (q6 I _0 H F M K)
    by_cases O:1≤c.B
    ·have S:=ds h3 (q5 O N E F _0)
     by_cases T:1≤g.B
     ·have W:=dM h4 (q4 T S F _0);have X:=dM h5 (q5 F _0 N S W);exact q2 _0 X
     ·have W:=fV h4 (q4 T S F _0);have X:=ds h5 (q6 F _0 N S W H);exact q2 _0 X
    ·have S:=fq h3 (q5 O E F N _0)
     by_cases T:1≤g.B
     ·have W:=ds h4 (q5 T S E F _0);have X:=dM h5 (q5 F _0 N S W);exact q2 _0 X
     ·have W:=fq h4 (q5 T E F S _0);have X:=ds h5 (q6 F _0 N S W E);exact q2 _0 X
   ·have N:=fu h2 (q6 I _0 H F M K)
    by_cases O:1≤c.B
    ·have S:=ds h3 (q5 O N E F _0);have T:=fV h4 (q4 F N S _0);have W:=ds h5 (q6 F _0 N S T H);exact q2 _0 W
    ·have S:=fq h3 (q5 O E F N _0);have T:=fq h4 (q5 F N S E _0);have W:=ds h5 (q6 F _0 N S T E);exact q2 _0 W
  ·by_cases M:b.V≤0
   ·by_cases N:2*b.A+p≤b.Q
    ·have O:=fI h2 (q6 I _0 H F N M)
     by_cases S:2*c.A+p≤1+c.Q
     ·have T:=iZ h3 (q6 O F _0 E H S)
      by_cases W:1≤g.B
      ·exact ck p 1 8 5 h4 (q1 F) (kc6 W T F O _0 I)
      ·exact ck p 2 8 5 h4 (q1 F) (kc6 W T F O _0 I)
     ·have T:=j1 h3 (q5 O F _0 H S)
      by_cases W:1≤g.B
      ·exact ck p 1 8 5 h4 (q1 F) (kc5 W T F _0 O)
      ·exact ck p 2 8 5 h4 (q1 F) (kc5 W T F _0 O)
    ·have O:=fJ h2 (q6 I _0 H F N M)
     by_cases S:2*c.A+p≤1+c.Q
     ·have T:=iZ h3 (q5 O F _0 H S);exact ck p 2 8 5 h4 (q1 F) (kc5 F O T _0 I)
     ·have T:=j1 h3 (q5 O F _0 H S);exact ck p 2 8 5 h4 (q1 F) (kc4 F O T _0)
   ·exact ck p 2 8 5 h2 (q1 F) (kc6 I _0 H F K M)
set_option maxHeartbeats 0 in
lemma h4x32{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R381 p a b):GoalH4 p a:=by
 have ⟨⟨E,F,h1,h2,h3,h4,h5,H⟩,I,_,_,_,_⟩:=_c;have ⟨_,_,nc,_,_⟩:=_n5
 by_cases K:2*b.A+p≤b.V
 ·by_cases M:2*b.A+p≤b.U
  ·by_cases N:b.V≤b.A+p
   ·have O:=fo h2 (q7 _0 I M F H K N);have S:=fp h3 (q5 O F H K _0);have T:=di h4 (q6 _0 O S F H N);have W:=fR h5 (q7 T F H S _0 I O);exact q2 I W
   ·have O:=fp h2 (q6 _0 I F H M N)
    have S:=dj h3 (q5 N O F H _0)
    have T:=dK h4 (q5 _0 O S F H)
    by_cases W:k.V≤k.A+p
    ·have X:=fR h5 (q6 T F H S _0 W);exact q2 I X
    ·have X:=fS h5 (q6 T F H S _0 W);exact q2 I X
  ·by_cases N:b.U+b.V≤b.A+p
   ·have O:=fr h2 (q6 _0 I F H K N);have S:=iX h3 (q7 O F H K I _0 M);have T:=fj h4 (q6 _0 O S I K H);have W:=iY h5 (q8 T K O S F H _0 I);exact q2 I W
   ·have O:=fs h2 (q4 _0 I M N)
    have S:=dp h3 (q7 E H M N O F _0)
    have T:=fR h4 (q7 S _0 O F H E M)
    by_cases W:k.V≤k.A+p
    ·have X:=fo h5 (q7 T I O S W H _0);exact q2 I X
    ·have X:=fp h5 (q8 T I F H O S W _0);exact q2 I X
 ·by_cases M:2*b.A+p≤b.U+b.V
  ·by_cases N:b.U+b.V≤b.A+p
   ·have O:=fG h2 (q7 _0 I F H M N K);have S:=ln h3 (q6 O F H M I _0);have T:=db h4 (q7 _0 M O S I H F);have W:=fU h5 (q6 T F H S _0 O);exact q2 I W
   ·have O:=fH h2 (q6 _0 I F H N K);have S:=iY h3 (q6 O N F H I _0);have T:=dg h4 (q6 _0 O S I H N);have W:=jr h5 (q7 T N O S F H _0);exact q2 I W
  ·have N:=fO h2 (q5 _0 I F H M)
   have O:=nc.1 (q1 N)
   exact q3 _0 N O
set_option maxHeartbeats 0 in
lemma h4x33{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R382 p a b):GoalH4 p a:=by
 have ⟨⟨E,F,h1,h2,h3,h4,h5,H⟩,I,_,_,_,_⟩:=_c;have ⟨_,_,nc,_,_⟩:=_n5
 by_cases K:2*b.A+p≤b.V
 ·by_cases M:2*b.A+p≤b.U
  ·by_cases N:b.V≤b.A+p
   ·have O:=di h2 (q7 _0 I H M F K N)
    have S:=fS h3 (q5 O F H K _0)
    by_cases T:g.V≤g.A+p
    ·have W:=di h4 (q6 S I H _0 O T);have X:=fR h5 (q6 W S F H _0 O);exact q2 I X
    ·have W:=dj h4 (q6 S I H _0 O T);have X:=dK h5 (q8 T W F H I O S _0);exact q2 _0 X
   ·have O:=dj h2 (q5 _0 I H M N)
    have S:=dL h3 (q6 N O F H I _0)
    by_cases T:g.V≤g.A+p
    ·have W:=dK h4 (q6 H _0 O S F T)
     by_cases X:k.V≤k.A+p
     ·have Y:=fR h5 (q7 W F H S O _0 X);exact q2 I Y
     ·have Y:=fS h5 (q7 W F H S O _0 X);exact q2 I Y
    ·have W:=dL h4 (q6 H _0 O S F T)
     by_cases X:k.V≤k.A+p
     ·have Y:=dK h5 (q8 T W F H O S X _0);exact q2 _0 Y
     ·have Y:=dL h5 (q8 T W F H O S X _0);exact q3 H _0 Y
  ·by_cases N:b.U+b.V≤b.A+p
   ·have O:=dk h2 (q6 _0 I H F K N)
    have S:=jq h3 (q6 O F H K _0 M)
    by_cases T:2*g.A+p≤g.V
    ·by_cases W:g.V≤g.A+p
     ·have X:=fo h4 (q8 S I O F H T W _0);have Y:=fp h5 (q6 X F H T S _0);exact q2 I Y
     ·have X:=fp h4 (q7 S I F H O W _0);have Y:=dj h5 (q6 W X F H _0 S);exact q3 H _0 Y
    ·have W:=fH h4 (q8 S I F H K O _0 T);have X:=iY h5 (q8 W K O S F H I _0);exact q2 I X
   ·have O:=dn h2 (q5 _0 I H N M)
    by_cases S:2*c.A+p≤c.Q
    ·have T:=dK h3 (q6 O F H E S _0)
     by_cases W:g.V≤g.A+p
     ·have X:=fR h4 (q6 T _0 O F H W)
      by_cases Y:k.V≤k.A+p
      ·have Z:=fo h5 (q7 X I O T Y H _0);exact q2 I Z
      ·have Z:=fp h5 (q8 X I F H O T Y _0);exact q2 I Z
     ·have X:=fS h4 (q6 T _0 O F H W)
      by_cases Y:k.V≤k.A+p
      ·have Z:=di h5 (q7 X I H _0 O T Y);exact q3 _0 M Z
      ·have Z:=dj h5 (q7 X I H _0 O T Y);exact q3 H _0 Z
    ·have T:=dQ h3 (q6 O F H E S _0)
     have W:=fR h4 (q5 T _0 O F H)
     by_cases X:k.V≤k.A+p
     ·have Y:=fo h5 (q7 W I O T X H _0);exact q2 I Y
     ·have Y:=fp h5 (q8 W I F H O T X _0);exact q2 I Y
 ·by_cases M:2*b.A+p≤b.U+b.V
  ·by_cases N:b.U+b.V≤b.A+p
   ·have O:=dB h2 (q7 _0 I H F M N K)
    by_cases S:2*c.A+p≤c.R+c.Q
    ·have T:=lK h3 (q6 O F H M S _0)
     by_cases W:g.V≤g.A+p
     ·have X:=di h4 (q6 T I H _0 O W);have Y:=fR h5 (q5 X T F H _0);exact q2 I Y
     ·have X:=dj h4 (q6 T I H _0 O W);have Y:=dK h5 (q7 W X F H I T _0);exact q2 _0 Y
    ·have T:=lS h3 (q6 O F H M S _0);have W:=dE h4 (q8 _0 M O T I H E S);have X:=jq h5 (q7 W O T F H _0 S);exact q2 I X
   ·have O:=dC h2 (q5 _0 I H N K)
    have S:=jr h3 (q5 O N F H _0)
    by_cases T:2*g.A+p≤g.V
    ·by_cases W:g.V≤g.A+p
     ·have X:=di h4 (q8 S I H _0 O F T W);have Y:=fS h5 (q6 X F H T _0 S);exact q2 I Y
     ·have X:=dj h4 (q6 S I H _0 O W);have Y:=dL h5 (q7 W X F H I S _0);exact q3 H _0 Y
    ·have W:=dC h4 (q7 S I H _0 N O T);have X:=jr h5 (q7 W N O S F H _0);exact q2 I X
  ·have N:=dJ h2 (q4 _0 I H M)
   have O:=nc.1 (q1 N)
   exact q3 _0 N O
set_option maxHeartbeats 0 in
lemma h4x35{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R383 p a b)(_1:R140 p b c):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤c.B
 ·by_cases K:2*c.A+p≤c.Q
  ·have M:=dM h3 (q5 I _1 F K _0)
   by_cases N:1≤g.B
   ·have O:=dM h4 (q5 N _1 M F _0)
    by_cases S:1≤k.B
    ·have T:=dM h5 (q6 S _1 M O F _0);exact q2 _0 T
    ·have T:=fV h5 (q7 S E F O _1 M _0);exact q2 H T
   ·have O:=fV h4 (q6 N E F M _1 _0)
    by_cases S:1≤k.B
    ·have T:=ds h5 (q7 S H O F _1 M _0);exact q2 _0 T
    ·have T:=fq h5 (q7 S O H F _1 M _0);exact q2 H T
  ·have M:=dS h3 (q5 I _1 F K _0)
   by_cases N:1≤g.B
   ·have O:=dM h4 (q5 N _1 M F _0);have S:=fV h5 (q6 F M O E _1 _0);exact q2 H S
   ·have O:=fV h4 (q6 N E F M _1 _0);have S:=fq h5 (q6 F M O H _1 _0);exact q2 H S
 ·by_cases K:1≤c.C
  ·by_cases M:2*c.A+p≤c.Q
   ·have N:=fV h3 (q6 I K _1 F M _0)
    by_cases O:1≤g.B
    ·have S:=ds h4 (q6 O H N F _1 _0)
     by_cases T:1≤k.B
     ·have W:=dM h5 (q4 T S F _0);exact q2 _0 W
     ·have W:=fV h5 (q4 T S F _0);exact q2 H W
    ·have S:=fq h4 (q6 O N H F _1 _0)
     by_cases T:1≤k.B
     ·have W:=ds h5 (q5 T S E F _0);exact q2 _0 W
     ·have W:=fq h5 (q5 T E F S _0);exact q2 H W
   ·have N:=fX h3 (q6 I K _1 F M _0)
    by_cases O:1≤g.B
    ·have S:=ds h4 (q6 O H N F _1 _0);have T:=fV h5 (q4 F N S _0);exact q2 H T
    ·have S:=fq h4 (q6 O N H F _1 _0);have T:=fq h5 (q5 F N S E _0);exact q2 H T
  ·by_cases M:2*c.A+p≤1+c.Q
   ·have N:=js h3 (q6 I K _1 F M _0)
    by_cases O:2*g.A+p≤g.V
    ·have S:=fq h4 (q6 F _0 _1 N H O)
     by_cases T:1≤k.B
     ·have W:=ds h5 (q5 T S E F _0);exact q2 _0 W
     ·have W:=fq h5 (q5 T E F S _0);exact q2 H W
    ·exact ck p 2 8 5 h4 (q1 F) (kc6 F _0 _1 N H O)
   ·have N:=ju h3 (q6 I K _1 F M _0);exact ck p 2 8 5 h4 (q1 F) (kc6 F _0 _1 K N H)
set_option maxHeartbeats 0 in
lemma h4x36{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R383 p a b)(_1:R144 p b c):GoalH4 p a:=by
 have ⟨⟨_,_,h1,h2,h3,h4,h5,E⟩,F,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases H:1≤c.B
 ·by_cases I:2*c.A+p≤c.R
  ·by_cases K:2*c.A+p≤c.U
   ·have M:=dM h3 (q6 H _1 I E K _0);have N:=dM h4 (q4 E _0 _1 M);have O:=dM h5 (q5 E _1 M N _0);exact q2 _0 O
   ·have M:=dP h3 (q6 H _1 I E K _0)
    by_cases N:2*g.A+p≤g.Q
    ·have O:=dM h4 (q5 E _0 _1 M N);have S:=dM h5 (q5 E _1 M O _0);exact q2 _0 S
    ·have O:=dS h4 (q5 E _0 _1 M N);have S:=dM h5 (q5 E _1 M O _0);exact q2 _0 S
  ·by_cases K:2*c.A+p≤c.U
   ·have M:=dX h3 (q6 H _1 I E K _0)
    by_cases N:2*g.A+p≤g.U
    ·have O:=dM h4 (q5 E _0 _1 M N);have S:=dM h5 (q5 E _1 M O _0);exact q2 _0 S
    ·have O:=dP h4 (q5 E _0 _1 M N)
     by_cases S:2*k.A+p≤k.Q
     ·have T:=dM h5 (q6 E _1 M O S _0);exact q2 _0 T
     ·have T:=dS h5 (q6 E _1 M O S _0);exact q2 _0 T
   ·have M:=dY h3 (q6 H _1 I E K _0)
    by_cases N:2*g.A+p≤g.Q
    ·by_cases O:2*g.A+p≤g.U
     ·have S:=dM h4 (q6 E _0 _1 M N O);have T:=dM h5 (q5 E _1 M S _0);exact q2 _0 T
     ·have S:=dP h4 (q6 E _0 _1 M N O)
      by_cases T:2*k.A+p≤k.Q
      ·have W:=dM h5 (q6 E _1 M S T _0);exact q2 _0 W
      ·have W:=dS h5 (q6 E _1 M S T _0);exact q2 _0 W
    ·have O:=dS h4 (q5 E _0 _1 M N);have S:=dM h5 (q5 E _1 M O _0);exact q2 _0 S
 ·by_cases I:2*c.A+p≤c.U
  ·have K:=i0 h3 (q5 H _1 E I _0)
   by_cases M:2*g.A+p≤g.U
   ·have N:=ds h4 (q6 E _0 _1 K F M);have O:=dM h5 (q5 E _1 K N _0);exact q2 _0 O
   ·have N:=dt h4 (q6 E _0 _1 K F M)
    by_cases O:2*k.A+p≤k.V
    ·by_cases S:2*k.A+p≤k.Q
     ·have T:=dM h5 (q7 E _1 K N S O _0);exact q2 _0 T
     ·have T:=dS h5 (q7 E _1 K N S O _0);exact q2 _0 T
    ·exact ck p 1 9 5 h5 (q1 E) (kc6 E _1 K N _0 O)
  ·have K:=i1 h3 (q5 H _1 E I _0);have M:=dt h4 (q6 E _0 _1 K F H);exact ck p 1 9 5 h5 (q1 E) (kc5 E _1 K M _0)
set_option maxHeartbeats 0 in
lemma h4x37{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R383 p a b)(_1:R145 p b c):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤c.B
 ·by_cases K:2*c.A+p≤c.R
  ·by_cases M:2*c.A+p≤c.Q
   ·by_cases N:2*c.A+p≤c.U
    ·have O:=dM h3 (q7 I _1 K M N F _0)
     have S:=dM h4 (q4 F _0 _1 O)
     by_cases T:1≤k.B
     ·have W:=dM h5 (q6 T _1 O S F _0);exact q2 _0 W
     ·have W:=fV h5 (q7 T E F S _1 O _0);exact q2 H W
    ·have O:=dP h3 (q7 I _1 K M N F _0)
     by_cases S:2*g.A+p≤g.Q
     ·have T:=dM h4 (q5 F _0 _1 O S);have W:=dM h5 (q5 F _1 O T _0);exact q2 _0 W
     ·have T:=dS h4 (q5 F _0 _1 O S);have W:=dM h5 (q5 F _1 O T _0);exact q2 _0 W
   ·have N:=dS h3 (q6 I _1 K M F _0)
    by_cases O:1≤g.B
    ·have S:=dM h4 (q5 O _1 N F _0);have T:=fV h5 (q6 F N S E _1 _0);exact q2 H T
    ·have S:=fV h4 (q6 O E F N _1 _0);have T:=fq h5 (q6 F N S H _1 _0);exact q2 H T
  ·by_cases M:2*c.A+p≤c.Q
   ·by_cases N:2*c.A+p≤c.U
    ·have O:=dX h3 (q7 I _1 K M N F _0)
     by_cases S:2*g.A+p≤g.R
     ·by_cases T:2*g.A+p≤g.U
      ·have W:=dM h4 (q6 F _0 _1 O S T);have X:=fV h5 (q7 F _1 K O W E _0);exact q2 H X
      ·have W:=dP h4 (q6 F _0 _1 O S T)
       by_cases X:1≤k.B
       ·by_cases Y:2*k.A+p≤k.Q
        ·have Z:=dM h5 (q7 X _1 O W F Y _0);exact q2 _0 Z
        ·have Z:=dS h5 (q7 X _1 O W F Y _0);exact q2 _0 Z
       ·by_cases Y:2*k.A+p≤k.Q
        ·have Z:=fV h5 (q7 X F _0 _1 O W Y);exact q2 H Z
        ·have Z:=fX h5 (q7 X F _0 _1 O W Y);exact q2 H Z
     ·have T:=dY h4 (q5 F _0 _1 O S)
      by_cases W:1≤k.B
      ·by_cases X:2*k.A+p≤k.R
       ·have Y:=dS h5 (q7 W _1 O T X F _0);exact q2 _0 Y
       ·have Y:=dZ h5 (q7 W _1 O T X F _0);exact q2 _0 Y
      ·by_cases X:2*k.A+p≤1+k.R
       ·by_cases Y:2*k.A+p≤k.Q
        ·have Z:=fV h5 (q9 W I O T _1 X Y F _0);exact q2 H Z
        ·have Z:=fX h5 (q9 W I O T _1 X Y F _0);exact q2 H Z
       ·by_cases Y:2*k.A+p≤k.Q
        ·have Z:=i0 h5 (q9 W I O T _1 X Y F _0);exact q2 H Z
        ·have Z:=i2 h5 (q9 W I O T _1 X F Y _0);exact q2 H Z
    ·have O:=dY h3 (q7 I _1 K M N F _0)
     by_cases S:2*g.A+p≤g.R
     ·by_cases T:2*g.A+p≤g.Q
      ·by_cases W:2*g.A+p≤g.U
       ·have X:=dM h4 (q7 F _0 _1 O S T W);have Y:=dM h5 (q5 F _1 O X _0);exact q2 _0 Y
       ·have X:=dP h4 (q7 F _0 _1 O S T W)
        by_cases Y:2*k.A+p≤k.Q
        ·have Z:=dM h5 (q6 F _1 O X Y _0);exact q2 _0 Z
        ·have Z:=dS h5 (q6 F _1 O X Y _0);exact q2 _0 Z
      ·have W:=dS h4 (q6 F _0 _1 O S T);have X:=dM h5 (q5 F _1 O W _0);exact q2 _0 X
     ·have T:=dY h4 (q5 F _0 _1 O S)
      by_cases W:2*k.A+p≤k.R
      ·have X:=dS h5 (q6 F _1 O T W _0);exact q2 _0 X
      ·have X:=dZ h5 (q6 F _1 O T W _0);exact q2 _0 X
   ·have N:=dZ h3 (q6 I _1 K F M _0)
    by_cases O:1≤g.B
    ·by_cases S:2*g.A+p≤g.R
     ·by_cases T:2*g.A+p≤g.U
      ·have W:=dM h4 (q7 O _1 N S F T _0);have X:=fV h5 (q6 F N W E _1 _0);exact q2 H X
      ·have W:=dP h4 (q7 O _1 N S F T _0)
       by_cases X:2*k.A+p≤k.Q
       ·have Y:=fV h5 (q6 F N W _1 X _0);exact q2 H Y
       ·have Y:=fX h5 (q6 F N W _1 X _0);exact q2 H Y
     ·have T:=dY h4 (q6 O _1 N S F _0)
      by_cases W:2*k.A+p≤1+k.R
      ·by_cases X:2*k.A+p≤k.Q
       ·have Y:=fV h5 (q8 F N T _1 W X O _0);exact q2 H Y
       ·have Y:=fX h5 (q8 F N T _1 W X O _0);exact q2 H Y
      ·by_cases X:2*k.A+p≤k.Q
       ·have Y:=i0 h5 (q8 F N T _1 W X O _0);exact q2 H Y
       ·have Y:=i2 h5 (q8 F N T _1 W X O _0);exact q2 H Y
    ·by_cases S:2*g.A+p≤1+g.R
     ·have T:=fV h4 (q7 O E F N _1 S _0);have W:=ft h5 (q7 F N T H _1 K _0);exact q2 H W
     ·have T:=i1 h4 (q7 O E F N _1 S _0)
      by_cases W:2*k.A+p≤k.R
      ·have X:=ft h5 (q8 F N T _1 H W O _0);exact q2 H X
      ·have X:=fy h5 (q8 F N T _1 H W O _0);exact q2 H X
 ·by_cases K:1≤c.C
  ·by_cases M:2*c.A+p≤c.Q
   ·by_cases N:2*c.A+p≤c.U
    ·have O:=i0 h3 (q7 I K _1 F M N _0)
     by_cases S:1+2*g.A+p≤g.R
     ·have T:=dt h4 (q6 F _0 _1 O H S)
      by_cases W:1≤k.B
      ·exact ck p 1 9 5 h5 (q1 F) (kc6 W T F _0 _1 O)
      ·by_cases X:2*k.A+p≤k.Q
       ·have Y:=fV h5 (q7 W F _1 O T X _0);exact q2 H Y
       ·have Y:=fX h5 (q7 W F _1 O T X _0);exact q2 H Y
     ·have T:=dz h4 (q6 F _0 _1 O H S)
      by_cases W:1≤k.B
      ·exact ck p 1 9 5 h5 (q1 F) (kc6 W T F _0 _1 O)
      ·have X:=i2 h5 (q6 W F _1 O T _0);exact q2 H X
    ·have O:=i1 h3 (q7 I K _1 F M N _0)
     by_cases S:1+2*g.A+p≤g.R
     ·have T:=dt h4 (q7 F _0 _1 O H S I);exact ck p 1 9 5 h5 (q1 F) (kc5 F _1 O T _0)
     ·have T:=dz h4 (q7 F _0 _1 O H S I);exact ck p 1 9 5 h5 (q1 F) (kc5 F _1 O T _0)
   ·have N:=i2 h3 (q6 I K _1 F M _0)
    by_cases O:1≤g.B
    ·by_cases S:1+2*g.A+p≤g.R
     ·have T:=dt h4 (q7 O H N S F _1 _0)
      by_cases W:2*k.A+p≤k.Q
      ·have X:=fV h5 (q6 F N T _1 W _0);exact q2 H X
      ·have X:=fX h5 (q6 F N T _1 W _0);exact q2 H X
     ·have T:=dz h4 (q7 O H N S F _1 _0);have W:=i2 h5 (q5 F N T _1 _0);exact q2 H W
    ·by_cases S:2*g.A+p≤g.R
     ·have T:=ft h4 (q7 O N H S F _1 _0);have W:=fu h5 (q6 F N T _1 O _0);exact q2 H W
     ·have T:=fy h4 (q7 O N H S F _1 _0);have W:=fz h5 (q5 F N T _1 _0);exact q2 H W
  ·by_cases M:2*c.A+p≤1+c.Q
   ·have N:=js h3 (q6 I K _1 F M _0);exact ck p 2 8 5 h4 (q1 F) (kc5 F _0 _1 N H)
   ·have N:=ju h3 (q6 I K _1 F M _0);exact ck p 2 8 5 h4 (q1 F) (kc6 F _0 _1 K N H)
set_option maxHeartbeats 0 in
lemma h4x38{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R383 p a b)(_1:R268 p b c):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤c.B
 ·by_cases K:1+2*c.A+p≤c.R
  ·by_cases M:2*c.A+p≤c.U
   ·have N:=ds h3 (q6 I _1 _0 K F M);have O:=dM h4 (q4 F _0 _1 N);have S:=dM h5 (q5 F _1 N O _0);exact q2 _0 S
   ·have N:=dt h3 (q6 I _1 _0 K F M)
    by_cases O:2*g.A+p≤g.Q
    ·have S:=dM h4 (q5 F _0 _1 N O)
     by_cases T:1≤k.B
     ·have W:=dM h5 (q5 T N S F _0);exact q2 _0 W
     ·have W:=fV h5 (q6 T E F S N _0);exact q2 H W
    ·have S:=dS h4 (q5 F _0 _1 N O)
     by_cases T:1≤k.B
     ·have W:=dM h5 (q5 T N S F _0);exact q2 _0 W
     ·have W:=fV h5 (q6 T E F S N _0);exact q2 H W
  ·by_cases M:2*c.A+p≤c.U
   ·have N:=dy h3 (q6 I _1 _0 K F M)
    by_cases O:2*g.A+p≤g.U
    ·have S:=dM h4 (q5 F _0 _1 N O);have T:=dM h5 (q5 F _1 N S _0);exact q2 _0 T
    ·have S:=dP h4 (q5 F _0 _1 N O)
     by_cases T:2*k.A+p≤k.Q
     ·have W:=dM h5 (q6 F _1 N S T _0);exact q2 _0 W
     ·have W:=dS h5 (q6 F _1 N S T _0);exact q2 _0 W
   ·have N:=dz h3 (q6 I _1 _0 K F M)
    by_cases O:2*g.A+p≤g.Q
    ·by_cases S:2*g.A+p≤g.U
     ·have T:=dM h4 (q6 F _0 _1 N O S)
      by_cases W:1≤k.B
      ·have X:=dM h5 (q5 W N T F _0);exact q2 _0 X
      ·have X:=fV h5 (q6 W E F T N _0);exact q2 H X
     ·have T:=dP h4 (q6 F _0 _1 N O S)
      by_cases W:2*k.A+p≤k.Q
      ·have X:=dM h5 (q6 F _1 N T W _0);exact q2 _0 X
      ·have X:=dS h5 (q6 F _1 N T W _0);exact q2 _0 X
    ·have S:=dS h4 (q5 F _0 _1 N O)
     by_cases T:1≤k.B
     ·have W:=dM h5 (q5 T N S F _0);exact q2 _0 W
     ·have W:=fV h5 (q6 T E F S N _0);exact q2 H W
 ·by_cases K:2*c.A+p≤c.U
  ·have M:=fx h3 (q6 I _1 _0 F H K)
   by_cases N:2*g.A+p≤g.U
   ·have O:=ds h4 (q5 F _0 _1 M N);have S:=dM h5 (q5 F _1 M O _0);exact q2 _0 S
   ·have O:=dt h4 (q5 F _0 _1 M N);have S:=dS h5 (q6 F _1 M O H _0);exact q2 _0 S
  ·have M:=fy h3 (q6 I _1 _0 F H K)
   by_cases N:2*g.A+p≤g.U
   ·have O:=ds h4 (q6 F _0 _1 M H N);have S:=fV h5 (q6 F H _0 _1 M O);exact q2 H S
   ·have O:=dt h4 (q6 F _0 _1 M H N);have S:=dS h5 (q6 F _1 M O H _0);exact q2 _0 S
set_option maxHeartbeats 0 in
lemma h4x39{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R383 p a b)(_1:R269 p b c):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤c.B
 ·by_cases K:1+2*c.A+p≤c.R
  ·by_cases M:2*c.A+p≤c.Q
   ·by_cases N:2*c.A+p≤c.U
    ·have O:=ds h3 (q7 I _1 _0 K M N F);have S:=dM h4 (q4 F _0 _1 O);have T:=fV h5 (q6 F _1 O S E _0);exact q2 H T
    ·have O:=dt h3 (q7 I _1 _0 K M N F)
     by_cases S:2*g.A+p≤g.Q
     ·have T:=dM h4 (q5 F _0 _1 O S);have W:=fV h5 (q6 F _1 O T E _0);exact q2 H W
     ·have T:=dS h4 (q5 F _0 _1 O S);have W:=fV h5 (q6 F _1 O T E _0);exact q2 H W
   ·have N:=du h3 (q6 I _1 _0 K M F);have O:=fV h4 (q5 F _0 _1 M N);have S:=fq h5 (q6 F N O H _1 _0);exact q2 H S
  ·by_cases M:2*c.A+p≤c.Q
   ·by_cases N:2*c.A+p≤c.U
    ·have O:=dy h3 (q7 I _1 _0 K M N F)
     by_cases S:2*g.A+p≤g.U
     ·have T:=dX h4 (q5 F _0 _1 O S);have W:=fW h5 (q5 F _1 O T _0);exact q2 H W
     ·have T:=dY h4 (q5 F _0 _1 O S);have W:=i1 h5 (q6 F _1 O T _0 S);exact q2 H W
    ·have O:=dz h3 (q7 I _1 _0 K M N F)
     by_cases S:2*g.A+p≤g.R
     ·by_cases T:2*g.A+p≤g.Q
      ·have W:=dM h4 (q6 F _0 _1 O S T);have X:=fV h5 (q6 F _1 O W E _0);exact q2 H X
      ·have W:=dS h4 (q6 F _0 _1 O S T);have X:=fV h5 (q6 F _1 O W E _0);exact q2 H X
     ·by_cases T:2*g.A+p≤g.U
      ·have W:=dX h4 (q6 F _0 _1 O S T);have X:=fW h5 (q6 F _1 O W _0 S);exact q2 H X
      ·have W:=dY h4 (q6 F _0 _1 O S T);have X:=i1 h5 (q6 F _1 O W _0 T);exact q2 H X
   ·have N:=dA h3 (q6 I _1 _0 K F M)
    by_cases O:2*g.A+p≤g.U
    ·have S:=i0 h4 (q5 F _0 _1 N O);have T:=ft h5 (q6 F N S H _1 _0);exact q2 H T
    ·have S:=i1 h4 (q5 F _0 _1 N O);have T:=fy h5 (q6 F N S _1 H _0);exact q2 H T
 ·by_cases K:1≤c.C
  ·by_cases M:2*c.A+p≤c.Q
   ·by_cases N:2*c.A+p≤c.U
    ·have O:=fx h3 (q7 I K _0 _1 F M N);have S:=dz h4 (q4 F _0 _1 O);have T:=i0 h5 (q5 F _1 O S _0);exact q2 H T
    ·have O:=fy h3 (q7 I K _0 _1 F M N);have S:=dz h4 (q4 F _0 _1 O);have T:=i0 h5 (q5 F _1 O S _0);exact q2 H T
   ·have N:=fz h3 (q6 I K _1 F M _0);have O:=fy h4 (q7 F _0 _1 M N E I);have S:=fx h5 (q5 F N O _0 _1);exact q2 H S
  ·have M:=iZ h3 (q5 I K _1 _0 F);exact ck p 2 7 5 h4 (q1 F) (kc6 F _0 _1 K M I)
set_option maxHeartbeats 0 in
lemma h4x34{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R383 p a b):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤b.B
 ·by_cases K:2*b.A+p≤b.V
  ·by_cases M:1+2*b.A+p≤b.R
   ·by_cases N:2*b.A+p≤b.U
    ·have O:=ds h2 (q7 I H _0 M F N K)
     by_cases S:1≤c.B
     ·have T:=dM h3 (q4 S O F _0)
      have W:=dM h4 (q4 F _0 O T)
      by_cases X:1≤k.B
      ·have Y:=dM h5 (q6 X O T W F _0);exact q2 _0 Y
      ·have Y:=fV h5 (q7 X E F W O T _0);exact q2 H Y
     ·have T:=fV h3 (q4 S O F _0)
      have W:=ds h4 (q5 F _0 O T H)
      by_cases X:1≤k.B
      ·have Y:=dM h5 (q4 X W F _0);exact q2 _0 Y
      ·have Y:=fV h5 (q4 X W F _0);exact q2 H Y
    ·have _1:=dt h2 (q7 I H _0 M F N K);exact h4x35 _c _n5 hne _0 _1
   ·by_cases N:2*b.A+p≤b.U
    ·have _1:=dy h2 (q7 I H _0 M F N K);exact h4x36 _c _n5 hne _0 _1
    ·have _1:=dz h2 (q7 I H _0 M F N K);exact h4x37 _c _n5 hne _0 _1
  ·exact ck p 1 8 5 h2 (q1 F) (kc5 I H _0 F K)
 ·by_cases K:2*b.A+p≤b.V
  ·by_cases M:2*b.A+p≤b.R
   ·by_cases N:2*b.A+p≤b.U
    ·have O:=fq h2 (q7 I _0 H M F N K)
     by_cases S:1≤c.B
     ·have T:=ds h3 (q5 S O E F _0);have W:=dM h4 (q4 F _0 O T);have X:=fV h5 (q7 F _0 I O T W E);exact q2 H X
     ·have T:=fq h3 (q5 S E F O _0);have W:=ds h4 (q5 F _0 O T E);have X:=fV h5 (q6 F _0 I O T W);exact q2 H X
    ·have O:=ft h2 (q7 I _0 H M F N K)
     by_cases S:1≤c.B
     ·have T:=du h3 (q7 S O E F _0 I N);have W:=fV h4 (q6 F _0 I N O T);have X:=fq h5 (q6 F T W H O _0);exact q2 H X
     ·have T:=fu h3 (q6 S F _0 I O N);have W:=fq h4 (q7 F _0 I N O T E);have X:=fq h5 (q5 F T W E _0);exact q2 H X
   ·by_cases N:2*b.A+p≤b.U
    ·have _1:=fx h2 (q7 I _0 H M F N K);exact h4x38 _c _n5 hne _0 _1
    ·have _1:=fy h2 (q7 I _0 H M F N K);exact h4x39 _c _n5 hne _0 _1
  ·exact ck p 2 8 5 h2 (q1 F) (kc5 I _0 H F K)
set_option maxHeartbeats 0 in
lemma h4x41{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R384 p a b)(_1:R144 p b c):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤c.B
 ·by_cases K:2*c.A+p≤c.R
  ·by_cases M:2*c.A+p≤c.U
   ·have N:=dM h3 (q6 I _1 K F M _0);have O:=fV h4 (q5 F _0 _1 N E);have S:=dt h5 (q6 F _1 N O H _0);exact q3 F _0 S
   ·have N:=dP h3 (q6 I _1 K F M _0)
    by_cases O:2*g.A+p≤g.Q
    ·have S:=fV h4 (q5 F _0 _1 N O);have T:=ds h5 (q7 F _1 N S H M _0);exact q2 _0 T
    ·have S:=fX h4 (q5 F _0 _1 N O)
     by_cases T:2*k.A+p≤k.U
     ·have W:=ds h5 (q7 F _1 N S H T _0);exact q2 _0 W
     ·have W:=dt h5 (q7 F _1 N S H T _0);exact q3 F _0 W
  ·by_cases M:2*c.A+p≤c.U
   ·have N:=dX h3 (q6 I _1 K F M _0);have O:=fW h4 (q6 F _0 _1 N I K);have S:=du h5 (q6 F _1 N O H _0);exact q2 _0 S
   ·have N:=dY h3 (q6 I _1 K F M _0)
    by_cases O:2*g.A+p≤1+g.R
    ·by_cases S:2*g.A+p≤g.Q
     ·have T:=fV h4 (q7 F _0 _1 N O S M);have W:=dt h5 (q6 F _1 N T H _0);exact q3 F _0 W
     ·have T:=fX h4 (q7 F _0 _1 N O S M);have W:=dt h5 (q6 F _1 N T H _0);exact q3 F _0 W
    ·by_cases S:2*g.A+p≤g.Q
     ·by_cases T:2*g.A+p≤g.U
      ·have W:=i0 h4 (q7 F _0 _1 N O S T)
       by_cases X:1+2*k.A+p≤k.R
       ·have Y:=dt h5 (q7 F _1 N W H X _0);exact q3 F _0 Y
       ·have Y:=dz h5 (q7 F _1 N W H X _0);exact q2 _0 Y
      ·have W:=i1 h4 (q7 F _0 _1 N O S T)
       by_cases X:1+2*k.A+p≤k.R
       ·have Y:=dt h5 (q8 F _1 N W H X _0 I);exact q3 F _0 Y
       ·have Y:=dz h5 (q8 F _1 N W H X _0 I);exact q2 _0 Y
     ·have T:=i2 h4 (q6 F _0 _1 N O S)
      by_cases W:1+2*k.A+p≤k.R
      ·have X:=dt h5 (q7 F _1 N T H W _0);exact q3 F _0 X
      ·have X:=dz h5 (q7 F _1 N T H W _0);exact q2 _0 X
 ·by_cases K:2*c.A+p≤c.U
  ·have M:=i0 h3 (q5 I _1 F K _0);have N:=ft h4 (q5 F _0 _1 M H);exact ck p 1 8 5 h5 (q1 F) (kc6 F _1 M N E _0)
  ·have M:=i1 h3 (q5 I _1 F K _0);have N:=fy h4 (q6 F _0 _1 M H I);exact ck p 1 8 5 h5 (q1 F) (kc5 F _1 M N _0)
set_option maxHeartbeats 0 in
lemma h4x42{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R384 p a b)(_1:R145 p b c):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤c.B
 ·by_cases K:2*c.A+p≤c.R
  ·by_cases M:2*c.A+p≤c.Q
   ·by_cases N:2*c.A+p≤c.U
    ·have O:=dM h3 (q7 I _1 K M N F _0)
     have S:=fV h4 (q5 F _0 _1 O E)
     by_cases T:1≤k.B
     ·have W:=dt h5 (q7 T H S F _1 O _0);exact q3 F _0 W
     ·have W:=fq h5 (q7 T S H F _1 O _0);exact q2 H W
    ·have O:=dP h3 (q7 I _1 K M N F _0)
     by_cases S:2*g.A+p≤g.Q
     ·have T:=fV h4 (q5 F _0 _1 O S);have W:=ds h5 (q7 F _1 O T H N _0);exact q2 _0 W
     ·have T:=fX h4 (q5 F _0 _1 O S)
      by_cases W:2*k.A+p≤k.U
      ·have X:=ds h5 (q7 F _1 O T H W _0);exact q2 _0 X
      ·have X:=dt h5 (q7 F _1 O T H W _0);exact q3 F _0 X
   ·have N:=dS h3 (q6 I _1 K M F _0);have O:=fV h4 (q5 F _0 _1 N E);have S:=fq h5 (q6 F N O H _1 _0);exact q2 H S
  ·by_cases M:2*c.A+p≤c.Q
   ·by_cases N:2*c.A+p≤c.U
    ·have O:=dX h3 (q7 I _1 K M N F _0)
     by_cases S:2*g.A+p≤1+g.R
     ·by_cases T:2*g.A+p≤g.U
      ·have W:=fV h4 (q6 F _0 _1 O S T);have X:=ft h5 (q7 F _1 K O W H _0);exact q2 H X
      ·have W:=fW h4 (q6 F _0 _1 O S T);have X:=du h5 (q6 F _0 _1 O W H);exact q2 _0 X
     ·have T:=i1 h4 (q5 F _0 _1 O S)
      by_cases W:1≤k.B
      ·by_cases X:1+2*k.A+p≤k.R
       ·have Y:=du h5 (q8 W H T X F _1 O _0);exact q2 _0 Y
       ·have Y:=dA h5 (q8 W H T X F _1 O _0);exact q2 _0 Y
      ·by_cases X:2*k.A+p≤k.R
       ·have Y:=ft h5 (q9 W I O T H X F _0 _1);exact q2 H Y
       ·have Y:=fy h5 (q9 W I O T H X F _0 _1);exact q2 H Y
    ·have O:=dY h3 (q7 I _1 K M N F _0)
     by_cases S:2*g.A+p≤1+g.R
     ·by_cases T:2*g.A+p≤g.Q
      ·have W:=fV h4 (q7 F _0 _1 O S T N);have X:=dt h5 (q6 F _1 O W H _0);exact q3 F _0 X
      ·have W:=fX h4 (q7 F _0 _1 O S T N);have X:=dt h5 (q6 F _1 O W H _0);exact q3 F _0 X
     ·by_cases T:2*g.A+p≤g.Q
      ·by_cases W:2*g.A+p≤g.U
       ·have X:=i0 h4 (q7 F _0 _1 O S T W)
        by_cases Y:1+2*k.A+p≤k.R
        ·have Z:=dt h5 (q7 F _1 O X H Y _0);exact q3 F _0 Z
        ·have Z:=dz h5 (q7 F _1 O X H Y _0);exact q2 _0 Z
       ·have X:=i1 h4 (q7 F _0 _1 O S T W)
        by_cases Y:1+2*k.A+p≤k.R
        ·have Z:=dt h5 (q8 F _1 O X H Y _0 N);exact q3 F _0 Z
        ·have Z:=dz h5 (q8 F _1 O X H Y _0 N);exact q2 _0 Z
      ·have W:=i2 h4 (q6 F _0 _1 O S T)
       by_cases X:1+2*k.A+p≤k.R
       ·have Y:=dt h5 (q7 F _1 O W H X _0);exact q3 F _0 Y
       ·have Y:=dz h5 (q7 F _1 O W H X _0);exact q2 _0 Y
   ·have N:=dZ h3 (q6 I _1 K F _0 M)
    by_cases O:2*g.A+p≤1+g.R
    ·have S:=fV h4 (q6 F _0 _1 N E O);have T:=ft h5 (q7 F N S H _1 K _0);exact q2 H T
    ·have S:=i1 h4 (q6 F _0 _1 N E O)
     by_cases T:2*k.A+p≤k.R
     ·have W:=ft h5 (q7 F N S _1 H T _0);exact q2 H W
     ·have W:=fy h5 (q7 F N S _1 H T _0);exact q2 H W
 ·by_cases K:2*c.A+p≤c.Q
  ·by_cases M:2*c.A+p≤c.U
   ·have N:=i0 h3 (q6 I _0 _1 F K M)
    by_cases O:2*g.A+p≤g.R
    ·have S:=ft h4 (q6 F _0 _1 N H O);have T:=fu h5 (q6 F _0 _1 I N S);exact q2 H T
    ·have S:=fy h4 (q6 F _0 _1 N H O)
     by_cases T:1≤k.B
     ·exact ck p 1 8 5 h5 (q1 F) (kc6 T S N F _0 _1)
     ·have W:=fz h5 (q6 T F _1 N S _0);exact q2 H W
   ·have N:=i1 h3 (q6 I _0 _1 F K M);have O:=fy h4 (q6 F _0 _1 N H I);exact ck p 1 8 5 h5 (q1 F) (kc5 F _1 N O _0)
  ·have M:=i2 h3 (q5 I _0 _1 F K)
   by_cases N:2*g.A+p≤g.R
   ·have O:=ft h4 (q6 F _0 _1 M H N);have S:=fu h5 (q5 F M O _1 _0);exact q2 H S
   ·have O:=fy h4 (q6 F _0 _1 M H N);have S:=fz h5 (q5 F M O _1 _0);exact q2 H S
set_option maxHeartbeats 0 in
lemma h4x43{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R384 p a b)(_1:R146 p b c):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤c.B
 ·by_cases K:2*c.A+p≤c.R
  ·by_cases M:2*c.A+p≤c.U
   ·have N:=dM h3 (q6 I _1 K F M _0);have O:=fV h4 (q5 F _1 N E _0);have S:=dt h5 (q6 _1 N O H F _0);exact q3 F _0 S
   ·have N:=dP h3 (q6 I _1 K F M _0)
    by_cases O:2*g.A+p≤g.Q
    ·have S:=fV h4 (q5 F _1 N _0 O);have T:=ds h5 (q7 F _0 _1 N S H M);exact q2 _0 T
    ·have S:=fX h4 (q5 F _1 N _0 O)
     by_cases T:2*k.A+p≤k.U
     ·have W:=ds h5 (q7 F _0 _1 N S H T);exact q2 _0 W
     ·have W:=dt h5 (q7 F _0 _1 N S H T);exact q3 F _0 W
  ·by_cases M:2*c.A+p≤c.U
   ·have N:=dX h3 (q6 I _1 K F M _0);have O:=fW h4 (q6 F _1 N _0 I K);have S:=du h5 (q6 F _1 N O H _0);exact q2 _0 S
   ·have N:=dY h3 (q6 I _1 K F M _0)
    by_cases O:2*g.A+p≤1+g.R
    ·by_cases S:2*g.A+p≤g.Q
     ·have T:=fV h4 (q7 F _1 N _0 O S M);have W:=dt h5 (q6 F _0 _1 N T H);exact q3 F _0 W
     ·have T:=fX h4 (q7 F _1 N _0 O S M);have W:=dt h5 (q6 F _0 _1 N T H);exact q3 F _0 W
    ·by_cases S:2*g.A+p≤g.Q
     ·by_cases T:2*g.A+p≤g.U
      ·have W:=i0 h4 (q7 F _1 N _0 O S T)
       by_cases X:1+2*k.A+p≤k.R
       ·have Y:=dt h5 (q7 F _0 _1 N W H X);exact q3 F _0 Y
       ·have Y:=dz h5 (q7 F _0 _1 N W H X);exact q2 _0 Y
      ·have W:=i1 h4 (q7 F _1 N _0 O S T)
       by_cases X:1+2*k.A+p≤k.R
       ·have Y:=dt h5 (q8 F _0 _1 N W H X I);exact q3 F _0 Y
       ·have Y:=dz h5 (q8 F _0 _1 N W H X I);exact q2 _0 Y
     ·have T:=i2 h4 (q6 F _1 N _0 O S)
      by_cases W:1+2*k.A+p≤k.R
      ·have X:=dt h5 (q7 F _0 _1 N T H W);exact q3 F _0 X
      ·have X:=dz h5 (q7 F _0 _1 N T H W);exact q2 _0 X
 ·by_cases K:2*c.A+p≤c.U
  ·have M:=i0 h3 (q5 I _1 F K _0);have N:=ft h4 (q5 F _1 M H _0);exact ck p 1 8 5 h5 (q1 F) (kc6 _1 M N E F _0)
  ·have M:=i1 h3 (q5 I _1 F K _0);have N:=fy h4 (q6 F _1 M _0 H I);exact ck p 1 8 5 h5 (q1 F) (kc5 F _0 _1 M N)
set_option maxHeartbeats 0 in
lemma h4x44{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R384 p a b)(_1:R269 p b c):GoalH4 p a:=by
 have ⟨⟨_,_,h1,h2,h3,h4,h5,E⟩,F,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases H:1≤c.B
 ·by_cases I:1+2*c.A+p≤c.R
  ·by_cases K:2*c.A+p≤c.U
   ·have M:=ds h3 (q6 H _1 _0 I E K);have N:=fV h4 (q4 E _0 _1 M);have O:=fq h5 (q6 E _1 M N F _0);exact q2 F O
   ·have M:=dt h3 (q6 H _1 _0 I E K)
    by_cases N:2*g.A+p≤g.Q
    ·have O:=fV h4 (q5 E _0 _1 M N);have S:=fq h5 (q6 E _1 M O F _0);exact q2 F S
    ·have O:=fX h4 (q5 E _0 _1 M N);have S:=fq h5 (q6 E _1 M O F _0);exact q2 F S
  ·by_cases K:2*c.A+p≤c.U
   ·have M:=dy h3 (q6 H _1 _0 I E K)
    by_cases N:2*g.A+p≤g.U
    ·have O:=i0 h4 (q5 E _0 _1 M N);have S:=ft h5 (q6 E _1 M O F _0);exact q2 F S
    ·have O:=i1 h4 (q5 E _0 _1 M N);have S:=fy h5 (q6 E _1 M O F _0);exact q2 F S
   ·have M:=dz h3 (q6 H _1 _0 I E K)
    by_cases N:2*g.A+p≤g.Q
    ·by_cases O:2*g.A+p≤g.U
     ·have S:=i0 h4 (q6 E _0 _1 M N O)
      by_cases T:2*k.A+p≤k.R
      ·have W:=ft h5 (q7 E _1 M S F T _0);exact q2 F W
      ·have W:=fy h5 (q7 E _1 M S F T _0);exact q2 F W
     ·have S:=i1 h4 (q6 E _0 _1 M N O);have T:=fy h5 (q6 E _1 M S F _0);exact q2 F T
    ·have O:=i2 h4 (q5 E _0 _1 M N)
     by_cases S:2*k.A+p≤k.R
     ·have T:=ft h5 (q7 E _1 M O F S _0);exact q2 F T
     ·have T:=fy h5 (q7 E _1 M O F S _0);exact q2 F T
 ·by_cases I:2*c.A+p≤c.U
  ·have K:=fx h3 (q5 H _0 _1 E I);have M:=fy h4 (q4 E _0 _1 K);have N:=fx h5 (q5 E _1 K M _0);exact q2 F N
  ·have K:=fy h3 (q5 H _0 _1 E I);have M:=fy h4 (q4 E _0 _1 K);have N:=fy h5 (q5 E _1 K M _0);exact q2 F N
set_option maxHeartbeats 0 in
lemma h4x40{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R384 p a b):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤b.B
 ·by_cases K:2*b.A+p≤b.V
  ·by_cases M:1+2*b.A+p≤b.R
   ·by_cases N:2*b.A+p≤b.Q
    ·by_cases O:2*b.A+p≤b.U
     ·have S:=ds h2 (q8 I H _0 M N O K F)
      by_cases T:1≤c.B
      ·have W:=dM h3 (q4 T S F _0)
       have X:=fV h4 (q5 F _0 S W E)
       by_cases Y:1≤k.B
       ·have Z:=ds h5 (q7 Y H X F S W _0);exact q2 _0 Z
       ·have Z:=fq h5 (q7 Y X H F S W _0);exact q2 H Z
      ·have W:=fV h3 (q4 T S F _0)
       have X:=fq h4 (q5 F _0 S W H)
       by_cases Y:1≤k.B
       ·have Z:=ds h5 (q5 Y X E F _0);exact q2 _0 Z
       ·have Z:=fq h5 (q5 Y E F X _0);exact q2 H Z
     ·have S:=dt h2 (q8 I H _0 M N O K F)
      by_cases T:1≤c.B
      ·by_cases W:2*c.A+p≤c.Q
       ·have X:=dM h3 (q5 T S F W _0)
        have Y:=fV h4 (q5 F _0 S X E)
        by_cases Z:1≤k.B
        ·have z0:=ds h5 (q7 Z H Y F S X _0);exact q2 _0 z0
        ·have z0:=fq h5 (q7 Z Y H F S X _0);exact q2 H z0
       ·have X:=dS h3 (q5 T S F W _0);have Y:=fV h4 (q5 F _0 S X E);have Z:=fq h5 (q6 F X Y H S _0);exact q2 H Z
      ·by_cases W:2*c.A+p≤c.Q
       ·have X:=fV h3 (q5 T _0 S F W)
        have Y:=fq h4 (q5 F _0 S X H)
        by_cases Z:1≤k.B
        ·have z0:=ds h5 (q5 Z Y E F _0);exact q2 _0 z0
        ·have z0:=fq h5 (q5 Z E F Y _0);exact q2 H z0
       ·have X:=fX h3 (q5 T _0 S F W);have Y:=fq h4 (q5 F _0 S X H);have Z:=fq h5 (q5 F X Y E _0);exact q2 H Z
    ·have O:=du h2 (q7 I H _0 M N F K)
     by_cases S:1≤c.B
     ·have T:=dM h3 (q4 S O F _0)
      have W:=fV h4 (q5 F O T E _0)
      by_cases X:1≤k.B
      ·have Y:=ds h5 (q7 X H W F _0 O T);exact q2 _0 Y
      ·have Y:=fq h5 (q7 X W H F _0 O T);exact q2 H Y
     ·have T:=fV h3 (q4 S O F _0)
      have W:=fq h4 (q5 F O T H _0)
      by_cases X:1≤k.B
      ·have Y:=ds h5 (q5 X W E F _0);exact q2 _0 Y
      ·have Y:=fq h5 (q5 X E F W _0);exact q2 H Y
   ·by_cases N:2*b.A+p≤b.Q
    ·by_cases O:2*b.A+p≤b.U
     ·have _1:=dy h2 (q8 I H _0 M N O K F);exact h4x41 _c _n5 hne _0 _1
     ·have _1:=dz h2 (q8 I H _0 M N O K F);exact h4x42 _c _n5 hne _0 _1
    ·have _1:=dA h2 (q7 I H _0 M F N K);exact h4x43 _c _n5 hne _0 _1
  ·by_cases M:b.V≤0
   ·by_cases N:2*b.A+p≤b.U+b.V
    ·by_cases O:1+2*b.A+p≤b.R
     ·by_cases S:2*b.A+p≤b.Q
      ·have T:=dF h2 (q8 I H _0 O S M N F)
       by_cases W:2*c.A+p≤c.R+c.Q
       ·by_cases X:2*c.A+p≤c.Q
        ·have Y:=lL h3 (q4 F _0 T X)
         have Z:=fq h4 (q5 F _0 T Y H)
         by_cases z0:1≤k.B
         ·have z1:=ds h5 (q5 z0 Z E F _0);exact q2 _0 z1
         ·have z1:=fq h5 (q5 z0 E F Z _0);exact q2 H z1
        ·have Y:=lN h3 (q5 F _0 T W X)
         by_cases Z:2*g.A+p≤g.U
         ·have z0:=fq h4 (q6 F _0 T Y H Z);have z1:=fq h5 (q5 F Y z0 E _0);exact q2 H z1
         ·have z0:=ft h4 (q6 F _0 T Y H Z);exact ck p 2 8 5 h5 (q1 F) (kc7 F Y z0 T E _0 Z)
       ·have X:=lT h3 (q4 F _0 T W);exact ck p 2 8 5 h4 (q1 F) (kc5 F _0 T X H)
      ·have T:=dG h2 (q8 I H _0 O S M N F)
       by_cases W:2*c.A+p≤1+c.Q
       ·have X:=js h3 (q5 T F _0 S W)
        by_cases Y:2*g.A+p≤g.V
        ·have Z:=fq h4 (q6 T X H F _0 Y)
         by_cases z0:1≤k.B
         ·have z1:=ds h5 (q5 z0 Z E F _0);exact q2 _0 z1
         ·have z1:=fq h5 (q5 z0 E F Z _0);exact q2 H z1
        ·exact ck p 2 8 5 h4 (q1 F) (kc6 T X H F _0 Y)
       ·have X:=ju h3 (q5 T F _0 S W);exact ck p 2 8 5 h4 (q1 F) (kc5 F T X H _0)
     ·by_cases S:2*b.A+p≤b.Q
      ·have T:=dH h2 (q8 I H _0 O S M N F)
       by_cases W:2*c.A+p≤1+c.U
       ·have X:=lT h3 (q4 F _0 T W);exact ck p 2 8 5 h4 (q1 F) (kc5 F _0 T X H)
       ·have X:=lU h3 (q4 F _0 T W);exact ck p 2 8 5 h4 (q1 F) (kc5 F _0 T X H)
      ·have T:=dI h2 (q8 I H _0 O F S M N)
       by_cases W:2*c.A+p≤c.U
       ·have X:=ju h3 (q6 T F _0 S I W);exact ck p 2 8 5 h4 (q1 F) (kc5 F T X H _0)
       ·have X:=jv h3 (q6 T F _0 S I W);exact ck p 2 8 5 h4 (q1 F) (kc6 F T X H _0 O)
    ·exact ck p 1 8 6 h2 (q1 F) (kc5 I H _0 F N)
   ·exact ck p 1 8 5 h2 (q1 F) (kc6 I H _0 F K M)
 ·by_cases K:2*b.A+p≤b.V
  ·by_cases M:2*b.A+p≤b.R
   ·by_cases N:2*b.A+p≤b.Q
    ·have O:=fq h2 (q7 I _0 H M N K F)
     by_cases S:1≤c.B
     ·have T:=ds h3 (q5 S O E F _0);have W:=fV h4 (q4 F _0 O T);have X:=fq h5 (q7 F _0 I O T W H);exact q2 H X
     ·have T:=fq h3 (q5 S E F O _0);have W:=fq h4 (q5 F _0 O T E);have X:=fq h5 (q7 F _0 I O T W E);exact q2 H X
    ·have O:=fu h2 (q7 I _0 H M N K F)
     by_cases S:1≤c.B
     ·have T:=ds h3 (q5 S O E F _0);have W:=fV h4 (q4 F O T _0);have X:=fq h5 (q7 F _0 I O T W H);exact q2 H X
     ·have T:=fq h3 (q5 S E F O _0);have W:=fq h4 (q5 F O T E _0);have X:=fq h5 (q7 F _0 I O T W E);exact q2 H X
   ·by_cases N:2*b.A+p≤b.Q
    ·by_cases O:2*b.A+p≤b.U
     ·have S:=fx h2 (q8 I _0 H M N O K F)
      by_cases T:1≤c.B
      ·by_cases W:1+2*c.A+p≤c.R
       ·have X:=dt h3 (q5 T S _0 W F)
        by_cases Y:2*g.A+p≤g.Q
        ·have Z:=fV h4 (q5 F _0 S X Y);have z0:=fq h5 (q6 F _0 S X Z H);exact q2 H z0
        ·have Z:=fX h4 (q5 F _0 S X Y);have z0:=fq h5 (q6 F _0 S X Z H);exact q2 H z0
       ·have X:=dz h3 (q5 T S _0 W F)
        by_cases Y:2*g.A+p≤g.Q
        ·have Z:=i0 h4 (q5 F _0 S X Y)
         by_cases z0:2*k.A+p≤k.R
         ·have z1:=ft h5 (q7 F _0 S X Z H z0);exact q2 H z1
         ·have z1:=fy h5 (q7 F _0 S X Z H z0);exact q2 H z1
        ·have Z:=i2 h4 (q5 F _0 S X Y)
         by_cases z0:2*k.A+p≤k.R
         ·have z1:=ft h5 (q7 F _0 S X Z H z0);exact q2 H z1
         ·have z1:=fy h5 (q7 F _0 S X Z H z0);exact q2 H z1
      ·have W:=fy h3 (q5 T S _0 F H);have X:=fx h4 (q5 F _0 S W H);have Y:=fy h5 (q5 F _0 S W X);exact q2 H Y
     ·have _1:=fy h2 (q8 I _0 H M N O K F);exact h4x44 _c _n5 hne _0 _1
    ·have O:=fz h2 (q7 I _0 H M F N K)
     by_cases S:1≤c.B
     ·by_cases T:1+2*c.A+p≤c.R
      ·have W:=dt h3 (q6 S O _0 T F M)
       by_cases X:2*g.A+p≤g.Q
       ·have Y:=fV h4 (q5 F O W _0 X);have Z:=fq h5 (q6 F _0 O W Y H);exact q2 H Z
       ·have Y:=fX h4 (q5 F O W _0 X);have Z:=fq h5 (q6 F _0 O W Y H);exact q2 H Z
      ·have W:=dz h3 (q6 S O _0 T F M)
       by_cases X:2*g.A+p≤g.Q
       ·have Y:=i0 h4 (q5 F O W _0 X)
        by_cases Z:2*k.A+p≤k.R
        ·have z0:=ft h5 (q7 F _0 O W Y H Z);exact q2 H z0
        ·have z0:=fy h5 (q7 F _0 O W Y H Z);exact q2 H z0
       ·have Y:=i2 h4 (q5 F O W _0 X)
        by_cases Z:2*k.A+p≤k.R
        ·have z0:=ft h5 (q7 F _0 O W Y H Z);exact q2 H z0
        ·have z0:=fy h5 (q7 F _0 O W Y H Z);exact q2 H z0
     ·have T:=fy h3 (q7 S E F O _0 H M);have W:=fx h4 (q5 F O T _0 H);have X:=fy h5 (q5 F _0 O T W);exact q2 H X
  ·by_cases M:b.V≤0
   ·by_cases N:2*b.A+p≤b.U+b.V
    ·by_cases O:2*b.A+p≤b.R
     ·by_cases S:2*b.A+p≤b.Q
      ·have T:=fI h2 (q8 I _0 H O S M N F);have W:=lo h3 (q6 F _0 T E H I);have X:=fy h4 (q5 F _0 T W I);exact ck p 2 8 5 h5 (q1 F) (kc5 F W X T _0)
      ·have T:=fJ h2 (q8 I _0 H O S M N F);have W:=j1 h3 (q5 T F _0 H I);exact ck p 2 8 5 h4 (q1 F) (kc4 F T W _0)
     ·by_cases S:2*b.A+p≤b.Q
      ·have T:=fK h2 (q8 I _0 H O S M N F)
       by_cases W:2*c.A+p≤1+c.U
       ·have X:=lo h3 (q6 F _0 T E H W);have Y:=fy h4 (q4 F _0 T X);exact ck p 3 8 5 h5 (q1 F) (kc7 F H _0 O T X Y)
       ·have X:=lp h3 (q6 F _0 T E H W);exact ck p 2 8 5 h4 (q1 F) (kc5 F _0 T X W)
      ·have T:=fL h2 (q8 I _0 H O F S M N);have W:=j2 h3 (q6 T F _0 S H O);exact ck p 2 8 5 h4 (q1 F) (kc4 F T W _0)
    ·exact ck p 2 8 6 h2 (q1 F) (kc5 I _0 H F N)
   ·exact ck p 2 8 5 h2 (q1 F) (kc6 I _0 H F K M)
set_option maxHeartbeats 0 in
lemma h4x45{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R388 p a b):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤b.B
 ·by_cases K:b.V≤0
  ·by_cases M:2*b.A+p≤b.U+b.V
   ·by_cases N:1+2*b.A+p≤b.R
    ·have O:=dF h2 (q7 I H _0 N F K M)
     by_cases S:1≤c.D
     ·by_cases T:2*c.A+p≤1+c.Q
      ·have W:=js h3 (q5 O S F T _0)
       by_cases X:2*g.A+p≤g.V
       ·have Y:=ds h4 (q6 F _0 O W H X)
        by_cases Z:1≤k.B
        ·have z0:=dM h5 (q4 Z Y F _0);exact q2 _0 z0
        ·have z0:=fV h5 (q4 Z Y F _0);exact q2 H z0
       ·exact ck p 1 8 5 h4 (q1 F) (kc6 F _0 O W H X)
      ·have W:=ju h3 (q5 O S F T _0);exact ck p 1 8 5 h4 (q1 F) (kc5 F _0 O W H)
     ·by_cases T:2*c.A+p≤c.R+c.Q
      ·by_cases W:2*c.A+p≤c.Q
       ·have X:=lL h3 (q5 O S F W _0)
        have Y:=ds h4 (q5 F _0 O X H)
        by_cases Z:1≤k.B
        ·have z0:=dM h5 (q4 Z Y F _0);exact q2 _0 z0
        ·have z0:=fV h5 (q4 Z Y F _0);exact q2 H z0
       ·have X:=lN h3 (q6 O S F T W _0)
        by_cases Y:2*g.A+p≤g.U
        ·have Z:=ds h4 (q6 F _0 O X H Y);have z0:=fV h5 (q4 F X Z _0);exact q2 H z0
        ·have Z:=dt h4 (q6 F _0 O X H Y);exact ck p 2 9 5 h5 (q1 F) (kc5 F X Z O _0)
      ·have W:=lT h3 (q5 O S T F _0);exact ck p 1 8 5 h4 (q1 F) (kc5 F _0 O W H)
    ·have O:=dH h2 (q7 I H _0 N F K M)
     by_cases S:1≤c.D
     ·by_cases T:2*c.A+p≤1+c.Q
      ·by_cases W:2*c.A+p≤c.U
       ·have X:=js h3 (q6 O S F T W _0);exact ck p 1 8 5 h4 (q1 F) (kc5 F _0 O X H)
       ·have X:=jt h3 (q6 O S F T W _0);exact ck p 1 8 5 h4 (q1 F) (kc5 F _0 O X H)
      ·by_cases W:2*c.A+p≤c.U
       ·have X:=ju h3 (q6 O S F T W _0);exact ck p 1 8 5 h4 (q1 F) (kc5 F _0 O X H)
       ·have X:=jv h3 (q6 O S F T W _0);exact ck p 1 8 5 h4 (q1 F) (kc6 F _0 O X H W)
     ·by_cases T:2*c.A+p≤1+c.U
      ·have W:=lT h3 (q5 O S F T _0);exact ck p 1 8 5 h4 (q1 F) (kc5 F _0 O W H)
      ·have W:=lU h3 (q5 O S F T _0);exact ck p 1 8 5 h4 (q1 F) (kc5 F _0 O W H)
   ·exact ck p 1 8 6 h2 (q1 F) (kc5 I H _0 F M)
  ·exact ck p 1 8 5 h2 (q1 F) (kc5 I H _0 F K)
 ·by_cases K:b.V≤0
  ·by_cases M:2*b.A+p≤b.U+b.V
   ·have N:=fK h2 (q6 I _0 H F K M)
    by_cases O:1≤c.D
    ·by_cases S:2*c.A+p≤c.U
     ·have T:=iZ h3 (q8 N O _0 F H I K S);exact ck p 1 7 5 h4 (q1 F) (kc5 F _0 N T H)
     ·have T:=j0 h3 (q8 N O _0 F H I K S);exact ck p 1 7 5 h4 (q1 F) (kc5 F _0 N T H)
    ·by_cases S:2*c.A+p≤1+c.U
     ·have T:=lo h3 (q7 N O E F H _0 S);have W:=df h4 (q7 F _0 N T H I K);exact ck p 3 9 5 h5 (q1 F) (kc5 F N T W _0)
     ·have T:=lp h3 (q7 N O E F H _0 S);exact ck p 1 7 5 h4 (q1 F) (kc8 F _0 N T H I K S)
   ·exact ck p 2 8 6 h2 (q1 F) (kc5 I _0 H F M)
  ·exact ck p 2 8 5 h2 (q1 F) (kc5 I _0 H F K)
set_option maxHeartbeats 0 in
lemma h4x46{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R394 p a b):GoalH4 p a:=by
 have ⟨⟨E,F,h1,h2,h3,h4,h5,H⟩,I,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases K:2*b.A+p≤b.V
 ·by_cases M:b.V≤b.A+p
  ·have N:=iQ h2 (q6 _0 I F H K M)
   by_cases O:2*c.A+p≤c.V
   ·by_cases S:c.V≤c.A+p
    ·have T:=fo h3 (q7 N F H K O S _0);have W:=fo h4 (q7 T F H O _0 M N);have X:=fo h5 (q8 W F H T I _0 N S);exact q2 I X
    ·have T:=fp h3 (q6 N F H K S _0);have W:=di h4 (q7 S T F H _0 M N);have X:=fR h5 (q7 W F H T _0 I N);exact q2 I X
   ·have S:=fH h3 (q6 N F H K _0 O);have T:=iX h4 (q6 S N F H _0 M);have W:=fj h5 (q8 F H S T N E I _0);exact q2 I W
  ·have N:=iR h2 (q3 _0 I M)
   by_cases O:2*c.A+p≤c.V
   ·by_cases S:c.V≤c.A+p
    ·have T:=di h3 (q7 M N F H _0 O S)
     have W:=fR h4 (q6 T F H O _0 N)
     by_cases X:k.V≤k.A+p
     ·have Y:=fo h5 (q6 W I T X H _0);exact q2 I Y
     ·have Y:=fp h5 (q7 W I F H T X _0);exact q2 I Y
    ·have T:=dj h3 (q6 M N F H _0 S)
     have W:=dK h4 (q7 S T F H I _0 N)
     by_cases X:k.V≤k.A+p
     ·have Y:=fR h5 (q6 W F H T _0 X);exact q2 I Y
     ·have Y:=fS h5 (q6 W F H T _0 X);exact q2 I Y
   ·have S:=dC h3 (q6 M N F H _0 O)
    have T:=jq h4 (q5 S N F H _0)
    by_cases W:2*k.A+p≤k.V
    ·by_cases X:k.V≤k.A+p
     ·have Y:=fo h5 (q8 T I S F H W X _0);exact q2 I Y
     ·have Y:=fp h5 (q7 T I F H S X _0);exact q2 I Y
    ·have X:=fH h5 (q8 T I F H N S _0 W);exact q2 I X
 ·have M:=ja h2 (q3 _0 I K)
  by_cases N:2*c.A+p≤c.V
  ·by_cases O:c.V≤c.A+p
   ·have S:=iX h3 (q7 M _0 F H I N O);have T:=fj h4 (q7 F H N S I _0 M);have W:=iY h5 (q7 T M S F H _0 I);exact q2 I W
   ·have S:=iY h3 (q6 M _0 F H I O);have T:=dg h4 (q6 O S I _0 M H);have W:=jr h5 (q6 T M S F H _0);exact q2 I W
  ·have O:=jf h3 (q6 M _0 F H I N);have S:=iN h4 (q4 O M I _0);have T:=iF h5 (q6 S M O I _0 H);exact q2 I T
set_option maxHeartbeats 0 in
lemma h4x47{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R395 p a b):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤b.D
 ·by_cases K:2*b.A+p≤b.V
  ·by_cases M:2*b.A+p≤1+b.Q
   ·have N:=iS h2 (q6 _0 I H F M K)
    by_cases O:1≤c.B
    ·by_cases S:2*c.A+p≤c.V
     ·have T:=ds h3 (q5 O N F S _0)
      by_cases W:1≤g.B
      ·have X:=dM h4 (q4 W T F _0);have Y:=fV h5 (q6 F _0 N T X E);exact q2 H Y
      ·have X:=fV h4 (q4 W T F _0);have Y:=fq h5 (q6 F _0 N T X H);exact q2 H Y
     ·exact ck p 1 8 5 h3 (q1 F) (kc5 O N F _0 S)
    ·by_cases S:2*c.A+p≤c.V
     ·have T:=fq h3 (q5 O N F S _0)
      by_cases W:1≤g.B
      ·have X:=ds h4 (q5 W T E F _0);have Y:=fV h5 (q5 F _0 N T X);exact q2 H Y
      ·have X:=fq h4 (q5 W E F T _0);have Y:=fq h5 (q6 F _0 N T X E);exact q2 H Y
     ·exact ck p 2 8 5 h3 (q1 F) (kc5 O N F _0 S)
   ·have N:=iU h2 (q6 _0 I H F M K)
    by_cases O:1≤c.B
    ·exact ck p 1 8 5 h3 (q1 F) (kc4 O N F _0)
    ·exact ck p 2 8 5 h3 (q1 F) (kc4 O N F _0)
  ·exact ck p 3 8 5 h2 (q1 F) (kc5 _0 I H F K)
 ·by_cases K:2*b.A+p≤b.V
  ·by_cases M:2*b.A+p≤b.Q
   ·have N:=l8 h2 (q6 _0 I H F M K)
    by_cases O:1≤c.B
    ·have S:=du h3 (q4 O N F _0)
     by_cases T:1≤g.B
     ·have W:=dM h4 (q5 T S F N _0);have X:=fV h5 (q5 F S W E _0);exact q2 H X
     ·have W:=fV h4 (q5 T S F N _0);have X:=fq h5 (q6 F S W H N _0);exact q2 H X
    ·have S:=fu h3 (q4 O F _0 N)
     by_cases T:1≤g.B
     ·have W:=ds h4 (q6 T S E F N _0);have X:=fV h5 (q4 F S W _0);exact q2 H X
     ·have W:=fq h4 (q6 T E F S N _0);have X:=fq h5 (q5 F S W E _0);exact q2 H X
   ·have N:=ld h2 (q6 _0 I H F M K)
    by_cases O:1≤c.B
    ·by_cases S:2*c.A+p≤c.U
     ·have T:=du h3 (q5 O N F _0 S)
      have W:=fV h4 (q4 F N T _0)
      by_cases X:2*k.A+p≤k.U
      ·have Y:=fq h5 (q6 F T W H X _0);exact q2 H Y
      ·have Y:=ft h5 (q6 F T W H X _0);exact q2 H Y
     ·have T:=dv h3 (q5 O N F _0 S);exact ck p 2 9 5 h4 (q1 F) (kc5 F N T _0 S)
    ·by_cases S:2*c.A+p≤c.U
     ·have T:=fu h3 (q5 O F _0 N S)
      by_cases W:2*g.A+p≤g.U
      ·have X:=fq h4 (q6 F N T E W _0);have Y:=fq h5 (q5 F T X E _0);exact q2 H Y
      ·have X:=ft h4 (q6 F N T E W _0);exact ck p 2 8 5 h5 (q1 F) (kc9 F T X _0 N E H O W)
     ·have T:=fv h3 (q5 O F _0 N S);exact ck p 2 8 5 h4 (q1 F) (kc6 F N T E _0 S)
  ·exact ck p 4 8 5 h2 (q1 F) (kc5 _0 I H F K)
set_option maxHeartbeats 0 in
lemma h4x49{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R400 p a b)(_1:R354 p b c):GoalH4 p a:=by
 have ⟨⟨_,_,h1,h2,h3,h4,h5,E⟩,F,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases H:1≤c.B
 ·by_cases I:1≤c.K
  ·exact ck p 1 8 5 h3 (q1 E) (kc6 H _1 I E _0 F)
  ·by_cases K:2*c.A+p≤c.R
   ·by_cases M:2*c.A+p≤c.U
    ·have N:=dc h3 (q6 _1 I E _0 K M)
     have O:=fV h4 (q4 E _0 _1 N)
     by_cases S:2*k.A+p≤k.U
     ·have T:=ds h5 (q6 E N O F S _0);exact q2 _0 T
     ·have T:=dt h5 (q6 E N O F S _0);exact q4 _0 _1 I T
    ·have N:=dd h3 (q6 _1 I E _0 K M)
     by_cases O:2*g.A+p≤g.Q
     ·have S:=fV h4 (q5 E _0 _1 N O);have T:=ds h5 (q7 E _1 N S F M _0);exact q2 _0 T
     ·have S:=fX h4 (q5 E _0 _1 N O)
      by_cases T:2*k.A+p≤k.U
      ·have W:=ds h5 (q7 E _1 N S F T _0);exact q2 _0 W
      ·have W:=dt h5 (q7 E _1 N S F T _0);exact q4 _0 _1 I W
   ·by_cases M:2*c.A+p≤c.U
    ·have N:=de h3 (q7 H _1 I E _0 K M)
     by_cases O:2*g.A+p≤g.U
     ·have S:=i0 h4 (q6 E _0 _1 N K O)
      by_cases T:2*k.A+p≤k.U
      ·have W:=ds h5 (q7 E N S F _1 T _0);exact q2 _0 W
      ·have W:=dt h5 (q7 E N S F _1 T _0);exact q4 _0 _1 I W
     ·have S:=i1 h4 (q6 E _0 _1 N K O);have T:=dt h5 (q6 E N S F _1 _0);exact q4 _0 _1 I T
    ·have N:=df h3 (q7 H _1 I E _0 K M)
     by_cases O:2*g.A+p≤g.Q
     ·by_cases S:2*g.A+p≤g.U
      ·have T:=i0 h4 (q7 E _0 _1 N K O S)
       by_cases W:1+2*k.A+p≤k.R
       ·have X:=dt h5 (q7 E _1 N T F W _0);exact q4 _0 _1 I X
       ·have X:=dz h5 (q7 E _1 N T F W _0);exact q4 E _0 T X
      ·have T:=i1 h4 (q7 E _0 _1 N K O S)
       by_cases W:1+2*k.A+p≤k.R
       ·have X:=dt h5 (q7 E _1 N T F W _0);exact q4 _0 _1 I X
       ·have X:=dz h5 (q7 E _1 N T F W _0);exact q6 E _0 _1 N S X
     ·have S:=i2 h4 (q6 E _0 _1 N K O)
      by_cases T:1+2*k.A+p≤k.R
      ·have W:=dt h5 (q7 E _1 N S F T _0);exact q4 _0 _1 I W
      ·have W:=dz h5 (q7 E _1 N S F T _0);exact q7 E _0 _1 K N O W
 ·by_cases I:1≤c.K
  ·exact ck p 2 8 5 h3 (q1 E) (kc6 H _1 I E _0 F)
  ·by_cases K:2*c.A+p≤c.R+c.U
   ·have M:=fd h3 (q6 _1 E _0 H I K)
    by_cases N:2*g.A+p≤g.U
    ·have O:=fx h4 (q8 E F _0 _1 H M I N)
     by_cases S:2*k.A+p≤k.U
     ·have T:=ds h5 (q6 E _1 M O S _0);exact q2 _0 T
     ·have T:=dt h5 (q6 E _1 M O S _0);exact q4 _0 _1 I T
    ·have O:=fy h4 (q8 E F _0 _1 H M I N)
     by_cases S:2*k.A+p≤k.V
     ·by_cases T:2*k.A+p≤k.U
      ·have W:=ds h5 (q7 E _1 M O S T _0);exact q2 _0 W
      ·have W:=dt h5 (q7 E _1 M O S T _0);exact q4 _0 _1 I W
     ·exact ck p 1 8 5 h5 (q1 E) (kc7 E _1 M O _0 S I)
   ·have M:=fe h3 (q6 _1 E _0 H I K);have N:=fy h4 (q7 E F _0 _1 H M I);exact ck p 1 8 5 h5 (q1 E) (kc6 E _1 M N _0 I)
set_option maxHeartbeats 0 in
lemma h4x48{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R400 p a b):GoalH4 p a:=by
 have ⟨⟨_,_,h1,h2,h3,h4,h5,E⟩,F,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases H:1≤b.D
 ·by_cases I:2*b.A+p≤b.V
  ·by_cases K:2*b.A+p≤1+b.Q
   ·by_cases M:2*b.A+p≤b.U
    ·have _1:=iZ h2 (q7 _0 H F E K M I);exact h4x49 _c _n5 hne _0 _1
    ·have N:=j0 h2 (q7 _0 H F E K M I)
     by_cases O:1≤c.B
     ·by_cases S:1≤c.K
      ·exact ck p 1 8 5 h3 (q1 E) (kc5 O N S E _0)
      ·exact ck p 1 7 5 h3 (q1 E) (kc5 O N S E _0)
     ·by_cases S:1≤c.K
      ·exact ck p 2 8 5 h3 (q1 E) (kc5 O N S E _0)
      ·exact ck p 2 7 5 h3 (q1 E) (kc5 O N S E _0)
   ·by_cases M:2*b.A+p≤b.U
    ·have N:=j1 h2 (q7 _0 H F E K M I)
     by_cases O:1≤c.B
     ·exact ck p 1 8 5 h3 (q1 E) (kc4 O N E _0)
     ·exact ck p 2 8 5 h3 (q1 E) (kc4 O N E _0)
    ·have N:=j2 h2 (q7 _0 H F E K M I)
     by_cases O:1≤c.B
     ·exact ck p 1 8 5 h3 (q1 E) (kc6 O N E _0 M H)
     ·exact ck p 2 8 5 h3 (q1 E) (kc6 O N E _0 M H)
  ·exact ck p 3 8 5 h2 (q1 E) (kc5 _0 H F E I)
 ·by_cases I:2*b.A+p≤b.V
  ·by_cases K:2*b.A+p≤b.Q
   ·have M:=lk h2 (q6 _0 H F E K I)
    by_cases N:1≤c.B
    ·exact ck p 1 7 5 h3 (q1 E) (kc5 N E F _0 M)
    ·exact ck p 3 7 5 h3 (q1 E) (kc5 E _0 M N F)
   ·by_cases M:2*b.A+p≤1+b.U
    ·have N:=lo h2 (q7 _0 H F E K M I)
     by_cases O:1≤c.B
     ·by_cases S:1+2*c.A+p≤c.R
      ·have T:=dt h3 (q5 O N _0 S E);exact ck p 2 9 5 h4 (q1 E) (kc4 E N T _0)
      ·have T:=dz h3 (q5 O N _0 S E);exact ck p 2 9 5 h4 (q1 E) (kc4 E N T _0)
     ·have S:=fy h3 (q5 O N _0 E F);exact ck p 2 8 5 h4 (q1 E) (kc4 E N S _0)
    ·have N:=lp h2 (q7 _0 H F E K M I)
     by_cases O:1≤c.B
     ·exact ck p 1 8 5 h3 (q1 E) (kc6 O N E _0 K M)
     ·exact ck p 2 8 5 h3 (q1 E) (kc6 O E _0 K N M)
  ·exact ck p 4 8 5 h2 (q1 E) (kc5 _0 H F E I)
set_option maxHeartbeats 0 in
lemma h4x50{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R450 p a b):GoalH4 p a:=by
 have ⟨⟨E,F,h1,h2,h3,h4,h5,H⟩,I,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases K:2*b.A+p≤b.Q
 ·by_cases M:b.V≤b.A+p
  ·have N:=di h2 (q5 _0 I H K M)
   by_cases O:c.V≤c.A+p
   ·have S:=fR h3 (q5 N _0 F H O);have T:=fp h4 (q6 S I F H N _0);have W:=di h5 (q6 _0 N S T F H);exact q3 _0 T W
   ·have S:=fS h3 (q5 N _0 F H O);have T:=dj h4 (q5 S I H _0 N);have W:=dK h5 (q6 _0 N S T F H);exact q3 _0 T W
  ·have N:=dj h2 (q5 _0 I H K M)
   by_cases O:c.V≤c.A+p
   ·have S:=dK h3 (q7 M N F H I O _0)
    have T:=fS h4 (q5 S F H N _0)
    by_cases W:k.V≤k.A+p
    ·have X:=di h5 (q7 T I H _0 N S W);exact q3 _0 T X
    ·have X:=dj h5 (q7 T I H _0 N S W);exact q3 H _0 X
   ·have S:=dL h3 (q7 M N F H I O _0)
    have T:=dL h4 (q6 O S F H N _0)
    by_cases W:k.V≤k.A+p
    ·have X:=dK h5 (q7 H _0 N S T F W);exact q3 _0 T X
    ·have X:=dL h5 (q7 H _0 N S T F W);exact q3 H _0 X
 ·by_cases M:b.Q+b.V≤b.A+p
  ·have N:=dp h2 (q4 _0 I H M)
   have O:=fR h3 (q6 N _0 F H E K)
   by_cases S:2*g.A+p≤g.U
   ·have T:=fp h4 (q7 O I F H S _0 N);have W:=di h5 (q6 _0 N O T F H);exact q3 _0 T W
   ·have T:=fs h4 (q6 O I S _0 N H);have W:=dC h5 (q7 _0 N O T F H S);exact q3 _0 T W
  ·have N:=dq h2 (q5 _0 I H K M)
   have O:=dK h3 (q7 M N F H E _0 K)
   have S:=fS h4 (q6 O K N F H _0)
   by_cases T:2*k.A+p≤k.U
   ·by_cases W:k.V≤k.A+p
    ·have X:=di h5 (q6 S I H _0 T W);exact q3 _0 S X
    ·have X:=dj h5 (q6 S I H _0 T W);exact q3 H _0 X
   ·by_cases W:k.U+k.V≤k.A+p
    ·have X:=dk h5 (q5 S I H _0 W);exact q3 _0 S X
    ·have X:=dn h5 (q6 S I H _0 W T);exact q2 I X
set_option maxHeartbeats 0 in
lemma h4x51{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R451 p a b):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤b.B
 ·by_cases K:2*b.A+p≤b.Q
  ·have M:=ds h2 (q5 I H _0 F K)
   by_cases N:1≤c.B
   ·have O:=dM h3 (q4 N M F _0)
    by_cases S:1≤g.B
    ·have T:=dM h4 (q5 S M O F _0);have W:=dM h5 (q6 F _0 I M O T);exact q2 _0 W
    ·have T:=fV h4 (q6 S E F O M _0);have W:=ds h5 (q7 F _0 I M O T H);exact q2 _0 W
   ·have O:=fV h3 (q4 N M F _0)
    by_cases S:1≤g.B
    ·have T:=ds h4 (q6 S H O F M _0);have W:=dM h5 (q6 F _0 I M O T);exact q2 _0 W
    ·have T:=fq h4 (q6 S O H F M _0);have W:=ds h5 (q7 F _0 I M O T E);exact q2 _0 W
  ·have M:=du h2 (q5 I H _0 F K)
   by_cases N:1≤c.B
   ·have O:=dM h3 (q4 N M F _0)
    have S:=fV h4 (q5 F M O E _0)
    by_cases T:2*k.A+p≤k.U
    ·have W:=ds h5 (q8 F _0 I M O S H T);exact q2 _0 W
    ·have W:=dt h5 (q8 F _0 I M O S H T);exact q2 _0 W
   ·have O:=fV h3 (q4 N M F _0)
    by_cases S:2*g.A+p≤g.U
    ·have T:=fq h4 (q6 F M O H S _0);have W:=ds h5 (q7 F _0 I M O T E);exact q2 _0 W
    ·have T:=ft h4 (q6 F M O H S _0);exact ck p 1 8 5 h5 (q1 F) (kc9 F _0 I M O T E N S)
 ·by_cases K:2*b.A+p≤b.Q
  ·have M:=fq h2 (q5 I _0 H F K)
   by_cases N:1≤c.B
   ·have O:=ds h3 (q5 N M E F _0)
    by_cases S:1≤g.B
    ·have T:=dM h4 (q4 S O F _0);have W:=dM h5 (q5 F _0 M O T);exact q2 _0 W
    ·have T:=fV h4 (q4 S O F _0);have W:=ds h5 (q6 F _0 M O T H);exact q2 _0 W
   ·have O:=fq h3 (q5 N E F M _0)
    by_cases S:1≤g.B
    ·have T:=ds h4 (q5 S O E F _0);have W:=dM h5 (q5 F _0 M O T);exact q2 _0 W
    ·have T:=fq h4 (q5 S E F O _0);have W:=ds h5 (q6 F _0 M O T E);exact q2 _0 W
  ·have M:=fu h2 (q5 I _0 H F K)
   by_cases N:1≤c.B
   ·by_cases O:2*c.A+p≤c.U
    ·have S:=ds h3 (q6 N M E F O _0);have T:=fV h4 (q4 F M S _0);have W:=ds h5 (q6 F _0 M S T H);exact q2 _0 W
    ·have S:=dt h3 (q6 N M E F O _0)
     by_cases T:2*g.A+p≤g.Q
     ·have W:=fV h4 (q5 F M S _0 T);have X:=fq h5 (q7 F _0 I M S W H);exact q2 H X
     ·have W:=fX h4 (q5 F M S _0 T);have X:=fq h5 (q7 _0 I M S W H F);exact q2 H X
   ·by_cases O:2*c.A+p≤c.U
    ·have S:=fq h3 (q6 N E F M O _0);have T:=fq h4 (q5 F M S E _0);have W:=ds h5 (q6 F _0 M S T E);exact q2 _0 W
    ·have S:=ft h3 (q6 N E F M O _0);have T:=fu h4 (q7 F M S _0 H N O);have W:=fq h5 (q8 F _0 I M O S T E);exact q2 H W
set_option maxHeartbeats 0 in
lemma h4x52{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R452 p a b):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤b.B
 ·by_cases K:2*b.A+p≤b.V
  ·by_cases M:2*b.A+p≤b.Q
   ·have N:=ds h2 (q6 I H _0 F M K)
    by_cases O:1≤c.B
    ·have S:=dM h3 (q4 O N F _0)
     by_cases T:1≤g.B
     ·have W:=dM h4 (q5 T N S F _0);have X:=dM h5 (q6 F _0 I N S W);exact q2 _0 X
     ·have W:=fV h4 (q6 T E F S N _0);have X:=ds h5 (q7 F _0 I N S W H);exact q2 _0 X
    ·have S:=fV h3 (q4 O N F _0)
     by_cases T:1≤g.B
     ·have W:=ds h4 (q6 T H S F N _0);have X:=dM h5 (q6 F _0 I N S W);exact q2 _0 X
     ·have W:=fq h4 (q6 T S H F N _0);have X:=ds h5 (q7 F _0 I N S W E);exact q2 _0 X
   ·have N:=du h2 (q6 I H _0 F M K)
    by_cases O:1≤c.B
    ·have S:=dM h3 (q4 O N F _0)
     have T:=fV h4 (q5 F N S E _0)
     by_cases W:2*k.A+p≤k.U
     ·have X:=ds h5 (q8 F _0 I N S T H W);exact q2 _0 X
     ·have X:=dt h5 (q8 F _0 I N S T H W);exact q2 _0 X
    ·have S:=fV h3 (q4 O N F _0)
     by_cases T:2*g.A+p≤g.U
     ·have W:=fq h4 (q6 F N S H T _0);have X:=ds h5 (q7 F _0 I N S W E);exact q2 _0 X
     ·have W:=ft h4 (q6 F N S H T _0);exact ck p 1 8 5 h5 (q1 F) (kc9 F _0 I N S W E O T)
  ·exact ck p 1 8 5 h2 (q1 F) (kc5 I H _0 F K)
 ·by_cases K:1≤b.C
  ·by_cases M:2*b.A+p≤b.V
   ·by_cases N:2*b.A+p≤b.Q
    ·have O:=fq h2 (q7 I K H _0 F N M)
     by_cases S:1≤c.B
     ·have T:=ds h3 (q5 S O E F _0)
      by_cases W:1≤g.B
      ·have X:=dM h4 (q4 W T F _0);have Y:=dM h5 (q5 F _0 O T X);exact q2 _0 Y
      ·have X:=fV h4 (q4 W T F _0);have Y:=ds h5 (q6 F _0 O T X H);exact q2 _0 Y
     ·have T:=fq h3 (q5 S E F O _0)
      by_cases W:1≤g.B
      ·have X:=ds h4 (q5 W T E F _0);have Y:=dM h5 (q5 F _0 O T X);exact q2 _0 Y
      ·have X:=fq h4 (q5 W E F T _0);have Y:=ds h5 (q6 F _0 O T X E);exact q2 _0 Y
    ·have O:=fu h2 (q7 I K H _0 F N M)
     by_cases S:1≤c.B
     ·by_cases T:2*c.A+p≤c.U
      ·have W:=ds h3 (q6 S O E F T _0);have X:=fV h4 (q4 F O W _0);have Y:=ds h5 (q6 F _0 O W X H);exact q2 _0 Y
      ·have W:=dt h3 (q6 S O E F T _0)
       by_cases X:2*g.A+p≤g.Q
       ·have Y:=fV h4 (q5 F O W _0 X);have Z:=fq h5 (q7 F _0 I O W Y H);exact q2 H Z
       ·have Y:=fX h4 (q5 F O W _0 X);have Z:=fq h5 (q7 _0 I O W Y H F);exact q2 H Z
     ·by_cases T:2*c.A+p≤c.U
      ·have W:=fq h3 (q6 S E F O T _0);have X:=fq h4 (q5 F O W E _0);have Y:=ds h5 (q6 F _0 O W X E);exact q2 _0 Y
      ·have W:=ft h3 (q6 S E F O T _0);have X:=fu h4 (q7 F O W _0 H S T);have Y:=fq h5 (q8 F _0 I O T W X E);exact q2 H Y
   ·exact ck p 2 8 5 h2 (q1 F) (kc6 I K H _0 F M)
  ·by_cases M:2*b.A+p≤b.V
   ·by_cases N:2*b.A+p≤1+b.Q
    ·have O:=iS h2 (q7 I K _0 H F N M)
     by_cases S:1≤c.B
     ·by_cases T:2*c.A+p≤c.V
      ·have W:=ds h3 (q5 S O F T _0)
       by_cases X:1≤g.B
       ·have Y:=dM h4 (q4 X W F _0);have Z:=fV h5 (q7 F _0 I O W Y E);exact q2 H Z
       ·have Y:=fV h4 (q4 X W F _0);have Z:=fq h5 (q7 F _0 I O W Y H);exact q2 H Z
      ·exact ck p 1 8 5 h3 (q1 F) (kc5 S O F _0 T)
     ·by_cases T:2*c.A+p≤c.V
      ·have W:=fq h3 (q5 S O F T _0)
       by_cases X:1≤g.B
       ·have Y:=ds h4 (q5 X W E F _0);have Z:=fV h5 (q6 F _0 I O W Y);exact q2 H Z
       ·have Y:=fq h4 (q5 X E F W _0);have Z:=fq h5 (q7 F _0 I O W Y E);exact q2 H Z
      ·exact ck p 2 8 5 h3 (q1 F) (kc5 S O F _0 T)
    ·have O:=iU h2 (q7 I K _0 H F N M)
     by_cases S:1≤c.B
     ·exact ck p 1 8 5 h3 (q1 F) (kc4 S O F _0)
     ·exact ck p 2 8 5 h3 (q1 F) (kc4 S O F _0)
   ·exact ck p 3 8 5 h2 (q1 F) (kc6 I K _0 H F M)
set_option maxHeartbeats 0 in
lemma h4x53{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R455 p a b):GoalH4 p a:=by
 have ⟨⟨E,F,h1,h2,h3,h4,h5,H⟩,I,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases K:2*b.A+p≤b.Q
 ·by_cases M:2*b.A+p≤b.U
  ·have N:=di h2 (q5 _0 I H K M)
   by_cases O:c.V≤c.A+p
   ·have S:=fR h3 (q5 N _0 F H O);have T:=fp h4 (q6 S I F H N _0);have W:=di h5 (q6 _0 N S T F H);exact q3 _0 T W
   ·have S:=fS h3 (q5 N _0 F H O);have T:=dj h4 (q5 S I H _0 N);have W:=dK h5 (q6 _0 N S T F H);exact q3 _0 T W
  ·have N:=dk h2 (q5 _0 I H K M)
   by_cases O:2*c.A+p≤c.V
   ·by_cases S:c.V≤c.A+p
    ·have T:=jq h3 (q6 N _0 F H O S)
     by_cases W:g.V≤g.A+p
     ·have X:=fo h4 (q6 T I N _0 W H);have Y:=fp h5 (q6 X _0 N T F H);exact q2 I Y
     ·have X:=fp h4 (q7 T I F H N W _0);have Y:=dj h5 (q6 W X F H _0 T);exact q3 H _0 Y
    ·have T:=jr h3 (q5 N _0 F H S)
     by_cases W:g.V≤g.A+p
     ·have X:=di h4 (q6 T I H _0 N W);have Y:=fS h5 (q6 X _0 N T F H);exact q2 I Y
     ·have X:=dj h4 (q6 T I H _0 N W);have Y:=dL h5 (q7 W X F H I T _0);exact q3 H _0 Y
   ·have S:=jI h3 (q5 N _0 F H O)
    by_cases T:g.V≤g.A+p
    ·have W:=iX h4 (q7 S N I F H _0 T);have X:=f9 h5 (q8 _0 N S W F H I E);exact q2 I X
    ·have W:=iY h4 (q7 S N I F H _0 T);have X:=da h5 (q9 T W I N S F H _0 E);exact q4 _0 S W X
 ·by_cases M:2*b.A+p≤b.Q+b.U
  ·have N:=dp h2 (q5 _0 I H M K)
   have O:=fR h3 (q6 N _0 F H E K)
   by_cases S:2*g.A+p≤g.U
   ·have T:=fp h4 (q7 O I F H S _0 N);have W:=di h5 (q6 _0 N O T F H);exact q3 _0 T W
   ·have T:=fs h4 (q6 O I S _0 N H);have W:=dC h5 (q7 _0 N O T F H S);exact q3 _0 T W
  ·have N:=dr h2 (q4 _0 I H M)
   have O:=lJ h3 (q5 N _0 F H M)
   by_cases S:g.V≤g.A+p
   ·have T:=iX h4 (q7 O _0 N I F H S);have W:=f9 h5 (q7 F H O T N I E);exact q2 I W
   ·have T:=iY h4 (q7 O _0 N I F H S);have W:=da h5 (q9 S T I N O F H _0 E);exact q4 _0 O T W
set_option maxHeartbeats 0 in
lemma h4x55{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R456 p a b)(_1:R140 p b c):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤c.C
 ·by_cases K:2*c.A+p≤c.V
  ·by_cases M:2*c.A+p≤c.Q
   ·have N:=fV h3 (q6 F _0 _1 I M K)
    by_cases O:1≤g.B
    ·have S:=ds h4 (q6 O H N F _1 _0)
     by_cases T:1≤k.B
     ·have W:=dM h5 (q4 T S F _0);exact q2 _0 W
     ·have W:=fV h5 (q4 T S F _0);exact q2 H W
    ·have S:=fq h4 (q6 O N H F _1 _0)
     by_cases T:1≤k.B
     ·have W:=ds h5 (q5 T S E F _0);exact q2 _0 W
     ·have W:=fq h5 (q5 T E F S _0);exact q2 H W
   ·have N:=fX h3 (q6 F _0 _1 I M K)
    by_cases O:1≤g.B
    ·have S:=ds h4 (q6 O H N F _1 _0);have T:=fV h5 (q4 F N S _0);exact q2 H T
    ·have S:=fq h4 (q6 O N H F _1 _0);have T:=fq h5 (q5 F N S E _0);exact q2 H T
  ·exact ck p 2 9 5 h3 (q1 F) (kc5 F _0 _1 I K)
 ·by_cases K:2*c.A+p≤c.V
  ·by_cases M:2*c.A+p≤1+c.Q
   ·have N:=js h3 (q6 F _0 _1 I M K)
    by_cases O:1≤g.B
    ·by_cases S:2*g.A+p≤g.V
     ·have T:=ds h4 (q7 O H N F _1 S _0)
      by_cases W:1≤k.B
      ·have X:=dM h5 (q4 W T F _0);exact q2 _0 X
      ·have X:=fV h5 (q4 W T F _0);exact q2 H X
     ·exact ck p 1 8 5 h4 (q1 F) (kc6 O H N F _0 S)
    ·by_cases S:2*g.A+p≤g.V
     ·have T:=fq h4 (q7 O N H F _1 S _0)
      by_cases W:1≤k.B
      ·have X:=ds h5 (q5 W T E F _0);exact q2 _0 X
      ·have X:=fq h5 (q5 W E F T _0);exact q2 H X
     ·exact ck p 2 8 5 h4 (q1 F) (kc6 O N H F _0 S)
   ·have N:=ju h3 (q6 F _0 _1 I M K)
    by_cases O:1≤g.B
    ·exact ck p 1 8 5 h4 (q1 F) (kc5 O H N F _0)
    ·exact ck p 2 8 5 h4 (q1 F) (kc5 O N H F _0)
  ·by_cases M:c.V≤0
   ·by_cases N:2*c.A+p≤1+c.Q
    ·have O:=jJ h3 (q6 F _0 _1 I N M)
     by_cases S:2*g.A+p≤g.V
     ·by_cases T:2*g.A+p≤1+g.Q
      ·have W:=iZ h4 (q7 O F _1 H T S _0)
       by_cases X:1≤k.B
       ·exact ck p 1 8 5 h5 (q1 F) (kc6 X W F _1 O _0)
       ·exact ck p 2 8 5 h5 (q1 F) (kc6 X W F _1 O _0)
      ·have W:=j1 h4 (q7 O F _1 H T S _0)
       by_cases X:1≤k.B
       ·exact ck p 1 8 5 h5 (q1 F) (kc5 X W F O _0)
       ·exact ck p 2 8 5 h5 (q1 F) (kc5 X W F O _0)
     ·exact ck p 3 8 5 h4 (q1 F) (kc6 O F _1 H _0 S)
    ·have O:=jK h3 (q6 F _0 _1 I N M);exact ck p 3 8 5 h4 (q1 F) (kc5 O F _1 H _0)
   ·exact ck p 3 9 5 h3 (q1 F) (kc6 F _0 _1 I K M)
set_option maxHeartbeats 0 in
lemma h4x54{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R456 p a b):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤b.B
 ·by_cases K:2*b.A+p≤b.Q
  ·by_cases M:2*b.A+p≤b.U
   ·have N:=ds h2 (q6 I H _0 F K M)
    have O:=fV h3 (q3 F _0 N)
    by_cases S:1≤g.B
    ·have T:=ds h4 (q6 S H O F N _0);have W:=dM h5 (q6 _0 I N O T F);exact q2 _0 W
    ·have T:=fq h4 (q6 S O H F N _0);have W:=ds h5 (q7 _0 I N O T E F);exact q2 _0 W
   ·have _1:=dt h2 (q6 I H _0 F K M);exact h4x55 _c _n5 hne _0 _1
  ·by_cases M:2*b.A+p≤b.Q+b.U
   ·by_cases N:2*b.A+p≤b.U
    ·have O:=du h2 (q6 I H _0 F K N)
     have S:=fV h3 (q3 F _0 O)
     by_cases T:2*g.A+p≤g.U
     ·have W:=fq h4 (q6 F O S H T _0);have X:=ds h5 (q7 _0 I O S W E F);exact q2 _0 X
     ·have W:=ft h4 (q6 F O S H T _0);exact ck p 1 8 5 h5 (q1 F) (kc8 _0 I O S W E F T)
    ·have O:=dv h2 (q7 I H _0 F K M N);exact ck p 2 9 5 h3 (q1 F) (kc5 F _0 O K N)
   ·have N:=dw h2 (q5 I H _0 F M);exact ck p 3 9 5 h3 (q1 F) (kc5 _0 M N F K)
 ·by_cases K:2*b.A+p≤b.Q
  ·by_cases M:2*b.A+p≤b.U
   ·have N:=fq h2 (q6 I _0 H F K M)
    have O:=fq h3 (q4 F _0 N E)
    by_cases S:1≤g.B
    ·have T:=ds h4 (q5 S O E F _0);have W:=dM h5 (q5 F _0 N O T);exact q2 _0 W
    ·have T:=fq h4 (q5 S E F O _0);have W:=ds h5 (q6 F _0 N O T E);exact q2 _0 W
   ·have N:=ft h2 (q6 I _0 H F K M)
    by_cases O:1≤c.C
    ·by_cases S:2*c.A+p≤c.V
     ·by_cases T:2*c.A+p≤c.Q
      ·have W:=fq h3 (q6 F _0 N O T S)
       by_cases X:1≤g.B
       ·have Y:=ds h4 (q5 X W E F _0);have Z:=fV h5 (q7 F _0 I M N W Y);exact q2 H Z
       ·have Y:=fq h4 (q5 X E F W _0);have Z:=fq h5 (q8 F _0 I M N W Y E);exact q2 H Z
      ·have W:=fu h3 (q6 F _0 N O T S)
       by_cases X:1≤g.B
       ·have Y:=ds h4 (q6 X W E F N _0);have Z:=fV h5 (q4 F W Y _0);exact q2 H Z
       ·have Y:=fq h4 (q6 X E F W N _0);have Z:=fq h5 (q5 F W Y E _0);exact q2 H Z
     ·exact ck p 2 8 5 h3 (q1 F) (kc6 F _0 N O E S)
    ·by_cases S:2*c.A+p≤c.V
     ·by_cases T:2*c.A+p≤1+c.Q
      ·have W:=iZ h3 (q9 F _0 N O M E H T S)
       by_cases X:1≤g.B
       ·exact ck p 1 8 5 h4 (q1 F) (kc7 X W F N _0 I O)
       ·exact ck p 2 8 5 h4 (q1 F) (kc7 X W F N _0 I O)
      ·have W:=j1 h3 (q8 F _0 N O M H T S)
       by_cases X:1≤g.B
       ·exact ck p 1 8 5 h4 (q1 F) (kc5 X W _0 N F)
       ·exact ck p 2 8 5 h4 (q1 F) (kc5 X W _0 N F)
     ·by_cases T:c.V≤0
      ·by_cases W:2*c.A+p≤1+c.Q
       ·have X:=jg h3 (q9 F _0 N O M E H W T);exact ck p 3 8 5 h4 (q1 F) (kc5 X F N _0 I)
       ·have X:=jh h3 (q8 F _0 N O M H W T);exact ck p 3 8 5 h4 (q1 F) (kc4 X F N _0)
      ·exact ck p 3 8 5 h3 (q1 F) (kc8 F _0 N O M E S T)
  ·by_cases M:2*b.A+p≤b.Q+b.U
   ·by_cases N:2*b.A+p≤b.U
    ·have O:=fu h2 (q6 I _0 H F K N)
     by_cases S:2*c.A+p≤c.U
     ·have T:=fq h3 (q5 F _0 O E S);have W:=fq h4 (q5 F O T E _0);have X:=ds h5 (q6 _0 O T W E F);exact q2 _0 X
     ·have T:=ft h3 (q5 F _0 O E S);have W:=fu h4 (q6 F O T _0 H S);have X:=fq h5 (q8 F _0 I O S T W E);exact q2 H X
    ·have O:=fv h2 (q7 I _0 H F K M N);exact ck p 2 8 5 h3 (q1 F) (kc6 F _0 O K E N)
   ·have N:=fw h2 (q5 I _0 H F M);exact ck p 3 8 5 h3 (q1 F) (kc6 _0 M N E F K)
set_option maxHeartbeats 0 in
lemma h4x57{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R458 p a b)(_1:R140 p b c):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:2*c.A+p≤c.V
 ·by_cases K:2*c.A+p≤1+c.Q
  ·have M:=js h3 (q5 F _0 _1 K I)
   by_cases N:1≤g.B
   ·by_cases O:2*g.A+p≤g.V
    ·have S:=ds h4 (q7 N H M F _1 O _0)
     by_cases T:1≤k.B
     ·have W:=dM h5 (q4 T S F _0);exact q2 _0 W
     ·have W:=fV h5 (q4 T S F _0);exact q2 H W
    ·exact ck p 1 8 5 h4 (q1 F) (kc6 N H M F _0 O)
   ·by_cases O:2*g.A+p≤g.V
    ·have S:=fq h4 (q7 N M H F _1 O _0)
     by_cases T:1≤k.B
     ·have W:=ds h5 (q5 T S E F _0);exact q2 _0 W
     ·have W:=fq h5 (q5 T E F S _0);exact q2 H W
    ·exact ck p 2 8 5 h4 (q1 F) (kc6 N M H F _0 O)
  ·have M:=ju h3 (q5 F _0 _1 K I)
   by_cases N:1≤g.B
   ·exact ck p 1 8 5 h4 (q1 F) (kc5 N H M F _0)
   ·exact ck p 2 8 5 h4 (q1 F) (kc5 N M H F _0)
 ·by_cases K:c.V≤0
  ·by_cases M:2*c.A+p≤1+c.Q
   ·have N:=jJ h3 (q5 F _0 _1 M K)
    by_cases O:2*g.A+p≤g.V
    ·by_cases S:2*g.A+p≤1+g.Q
     ·have T:=iZ h4 (q7 N F _1 H S O _0)
      by_cases W:1≤k.B
      ·exact ck p 1 8 5 h5 (q1 F) (kc6 W T F _1 N _0)
      ·exact ck p 2 8 5 h5 (q1 F) (kc6 W T F _1 N _0)
     ·have T:=j1 h4 (q7 N F _1 H S O _0)
      by_cases W:1≤k.B
      ·exact ck p 1 8 5 h5 (q1 F) (kc5 W T F N _0)
      ·exact ck p 2 8 5 h5 (q1 F) (kc5 W T F N _0)
    ·exact ck p 3 8 5 h4 (q1 F) (kc6 N F _1 H _0 O)
   ·have N:=jK h3 (q5 F _0 _1 M K);exact ck p 3 8 5 h4 (q1 F) (kc5 N F _1 H _0)
  ·exact ck p 3 9 5 h3 (q1 F) (kc5 F _0 _1 I K)
set_option maxHeartbeats 0 in
lemma h4x56{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R458 p a b):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤b.B
 ·by_cases K:2*b.A+p≤b.V
  ·by_cases M:2*b.A+p≤b.Q
   ·have _1:=dt h2 (q6 I H _0 F M K);exact h4x57 _c _n5 hne _0 _1
   ·have N:=dw h2 (q6 I H _0 F K M)
    by_cases O:1≤c.D
    ·exact ck p 3 9 5 h3 (q1 F) (kc5 F _0 N O M)
    ·by_cases S:2*c.A+p≤c.Q
     ·by_cases T:2*c.A+p≤1+c.U
      ·have W:=lL h3 (q7 F _0 N O M S T)
       have X:=ft h4 (q5 N W H F _0)
       by_cases Y:1≤k.B
       ·exact ck p 1 8 5 h5 (q1 F) (kc7 Y X E F _0 N W)
       ·exact ck p 2 8 5 h5 (q1 F) (kc7 Y N W X E F _0)
      ·have W:=lM h3 (q7 F _0 N O M S T)
       by_cases X:2*g.A+p≤g.V
       ·have Y:=fu h4 (q6 N W H F X _0)
        by_cases Z:1≤k.B
        ·have z0:=dt h5 (q6 Z Y E F W _0);exact q2 _0 z0
        ·have z0:=ft h5 (q6 Z E F Y W _0);exact q2 H z0
       ·exact ck p 2 8 5 h4 (q1 F) (kc6 N W H F _0 X)
     ·by_cases T:2*c.A+p≤1+c.Q+c.U
      ·by_cases W:2*c.A+p≤1+c.U
       ·have X:=lN h3 (q8 F _0 N O M I S W);have Y:=ft h4 (q5 N X H F _0);have Z:=jh h5 (q6 F N X Y H _0);exact q2 H Z
       ·have X:=lO h3 (q9 F _0 N O M I S T W);exact ck p 2 8 5 h4 (q1 F) (kc6 F N X H _0 W)
      ·have W:=lP h3 (q7 F _0 N O M I T);exact ck p 2 8 5 h4 (q1 F) (kc6 F N W H _0 I)
  ·exact ck p 1 8 5 h2 (q1 F) (kc5 I H _0 F K)
 ·by_cases K:1≤b.C
  ·by_cases M:2*b.A+p≤b.V
   ·by_cases N:2*b.A+p≤b.Q
    ·have O:=ft h2 (q7 I K H _0 F N M)
     by_cases S:2*c.A+p≤c.V
     ·have T:=j1 h3 (q7 F _0 O H I K S)
      by_cases W:1≤g.B
      ·exact ck p 1 8 5 h4 (q1 F) (kc5 W T _0 O F)
      ·exact ck p 2 8 5 h4 (q1 F) (kc5 W T _0 O F)
     ·by_cases T:c.V≤0
      ·have W:=jh h3 (q7 F _0 O H I K T);exact ck p 3 8 5 h4 (q1 F) (kc4 W F O _0)
      ·exact ck p 3 8 5 h3 (q1 F) (kc6 F _0 O E S T)
    ·have O:=fw h2 (q7 I K H _0 F M N);exact ck p 3 8 5 h3 (q1 F) (kc6 F _0 O K E N)
   ·exact ck p 2 8 5 h2 (q1 F) (kc6 I K H _0 F M)
  ·by_cases M:1≤b.D
   ·exact ck p 3 8 5 h2 (q1 F) (kc6 I K M H _0 F)
   ·by_cases N:2*b.A+p≤b.Q
    ·have O:=l9 h2 (q7 I K M _0 H F N)
     by_cases S:2*c.A+p≤c.V
     ·have T:=j1 h3 (q6 F _0 O H I S)
      by_cases W:1≤g.B
      ·exact ck p 1 8 5 h4 (q1 F) (kc5 W T _0 O F)
      ·exact ck p 2 8 5 h4 (q1 F) (kc5 W T _0 O F)
     ·exact ck p 3 8 5 h3 (q1 F) (kc4 F _0 O S)
    ·by_cases O:2*b.A+p≤1+b.Q+b.U
     ·have S:=le h2 (q8 I K M _0 H F N O);exact ck p 3 8 5 h3 (q1 F) (kc3 F _0 S)
     ·have S:=lf h2 (q7 I K M _0 H F O)
      by_cases T:1≤c.D
      ·exact ck p 3 8 5 h3 (q1 F) (kc4 F _0 S T)
      ·by_cases W:2*c.A+p≤1+c.Q+c.U
       ·have X:=lo h3 (q6 F _0 S T H W);have Y:=fy h4 (q4 S X F _0);have Z:=jg h5 (q7 _0 S X Y F T W);exact q2 H Z
       ·have X:=lq h3 (q6 F _0 S T H W);have Y:=fB h4 (q6 F S X H _0 W);exact ck p 3 8 5 h5 (q1 F) (kc7 F H _0 S X Y W)
set_option maxHeartbeats 0 in
lemma h4x58{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R461 p a b):GoalH4 p a:=by
 have ⟨⟨E,F,h1,h2,h3,h4,h5,H⟩,I,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases K:2*b.A+p≤b.U
 ·by_cases M:b.V≤b.A+p
  ·have N:=di h2 (q5 _0 I H K M)
   have O:=fR h3 (q4 N _0 F H)
   by_cases S:g.V≤g.A+p
   ·have T:=fo h4 (q6 O I N S H _0);have W:=fo h5 (q6 T O F H N _0);exact q2 I W
   ·have T:=fp h4 (q7 O I F H N S _0);have W:=di h5 (q7 S T F H _0 N O);exact q3 _0 T W
  ·have N:=dj h2 (q5 _0 I H K M)
   have O:=dK h3 (q6 M N F H I _0)
   by_cases S:g.V≤g.A+p
   ·have T:=fR h4 (q6 O F H N _0 S)
    by_cases W:k.V≤k.A+p
    ·have X:=fo h5 (q7 T I N O W H _0);exact q2 I X
    ·have X:=fp h5 (q8 T I F H N O W _0);exact q2 I X
   ·have T:=fS h4 (q6 O F H N _0 S)
    by_cases W:k.V≤k.A+p
    ·have X:=di h5 (q7 T I H _0 N O W);exact q3 _0 T X
    ·have X:=dj h5 (q7 T I H _0 N O W);exact q3 H _0 X
 ·by_cases M:b.U+b.V≤b.A+p
  ·have N:=dk h2 (q4 _0 I H M)
   have O:=jI h3 (q5 N _0 F H K)
   by_cases S:2*g.A+p≤g.V
   ·by_cases T:g.V≤g.A+p
    ·have W:=iX h4 (q8 O N I F H _0 S T);have X:=f9 h5 (q8 F H S W N O I E);exact q2 I X
    ·have W:=iY h4 (q7 O N I F H _0 T);have X:=da h5 (q9 T W I N O F H _0 E);exact q3 _0 K X
   ·have T:=jf h4 (q7 O N I F H _0 S);have W:=iF h5 (q8 T _0 N O I E F H);exact q2 I W
  ·have N:=dn h2 (q5 _0 I H M K)
   by_cases O:2*c.A+p≤c.Q
   ·have S:=eh h3 (q6 N F H E O _0)
    by_cases T:g.V≤g.A+p
    ·have W:=jj h4 (q6 S N F H _0 T)
     by_cases X:2*k.A+p≤k.V
     ·by_cases Y:k.V≤k.A+p
      ·have Z:=fo h5 (q7 W I F H X Y _0);exact q2 I Z
      ·have Z:=fp h5 (q6 W I F H Y _0);exact q2 I Z
     ·have Y:=fH h5 (q8 W I F H N S _0 X);exact q2 I Y
    ·have W:=jk h4 (q6 S N F H _0 T)
     by_cases X:2*k.A+p≤k.V
     ·by_cases Y:k.V≤k.A+p
      ·have Z:=di h5 (q7 W I H _0 F X Y);exact q3 _0 K Z
      ·have Z:=dj h5 (q5 W I H _0 Y);exact q3 H _0 Z
     ·have Y:=dC h5 (q7 W I H _0 N S X);exact q3 _0 K Y
   ·have S:=ek h3 (q6 N F H E O _0)
    have T:=jj h4 (q5 S N F H _0)
    by_cases W:2*k.A+p≤k.V
    ·by_cases X:k.V≤k.A+p
     ·have Y:=fo h5 (q7 T I F H W X _0);exact q2 I Y
     ·have Y:=fp h5 (q6 T I F H X _0);exact q2 I Y
    ·have X:=fH h5 (q8 T I F H N S _0 W);exact q2 I X
set_option maxHeartbeats 0 in
lemma h4x60{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R462 p a b)(_1:R140 p b c):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤c.B
 ·by_cases K:2*c.A+p≤c.V
  ·by_cases M:2*c.A+p≤c.Q
   ·have N:=dM h3 (q6 I _1 F M K _0)
    by_cases O:1≤g.B
    ·have S:=dM h4 (q5 O _1 N F _0)
     by_cases T:1≤k.B
     ·have W:=dM h5 (q6 T _1 N S F _0);exact q2 _0 W
     ·have W:=fV h5 (q7 T E F S _1 N _0);exact q2 H W
    ·have S:=fV h4 (q6 O E F N _1 _0)
     by_cases T:1≤k.B
     ·have W:=ds h5 (q7 T H S F _1 N _0);exact q2 _0 W
     ·have W:=fq h5 (q7 T S H F _1 N _0);exact q2 H W
   ·have N:=dS h3 (q6 I _1 F M K _0)
    by_cases O:1≤g.B
    ·have S:=dM h4 (q5 O _1 N F _0);have T:=fV h5 (q6 F N S E _1 _0);exact q2 H T
    ·have S:=fV h4 (q6 O E F N _1 _0);have T:=fq h5 (q6 F N S H _1 _0);exact q2 H T
  ·exact ck p 1 9 5 h3 (q1 F) (kc5 I _1 F _0 K)
 ·by_cases K:1≤c.C
  ·by_cases M:2*c.A+p≤c.V
   ·by_cases N:2*c.A+p≤c.Q
    ·have O:=fV h3 (q7 I K _1 F N M _0)
     by_cases S:1≤g.B
     ·have T:=ds h4 (q6 S H O F _1 _0)
      by_cases W:1≤k.B
      ·have X:=dM h5 (q4 W T F _0);exact q2 _0 X
      ·have X:=fV h5 (q4 W T F _0);exact q2 H X
     ·have T:=fq h4 (q6 S O H F _1 _0)
      by_cases W:1≤k.B
      ·have X:=ds h5 (q5 W T E F _0);exact q2 _0 X
      ·have X:=fq h5 (q5 W E F T _0);exact q2 H X
    ·have O:=fX h3 (q7 I K _1 F N M _0)
     by_cases S:1≤g.B
     ·have T:=ds h4 (q6 S H O F _1 _0);have W:=fV h5 (q4 F O T _0);exact q2 H W
     ·have T:=fq h4 (q6 S O H F _1 _0);have W:=fq h5 (q5 F O T E _0);exact q2 H W
   ·exact ck p 2 9 5 h3 (q1 F) (kc6 I K _1 F _0 M)
  ·exact ck p 3 9 5 h3 (q1 F) (kc5 I K _1 F _0)
set_option maxHeartbeats 0 in
lemma h4x61{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R462 p a b)(_1:R144 p b c):GoalH4 p a:=by
 have ⟨⟨_,_,h1,h2,h3,h4,h5,E⟩,F,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases H:1≤c.B
 ·by_cases I:2*c.A+p≤c.R
  ·by_cases K:2*c.A+p≤c.U
   ·have M:=dM h3 (q6 H _1 I E K _0);have N:=dM h4 (q4 E _0 _1 M);have O:=dM h5 (q5 E _1 M N _0);exact q2 _0 O
   ·have M:=dP h3 (q6 H _1 I E K _0)
    by_cases N:2*g.A+p≤g.Q
    ·have O:=dM h4 (q5 E _0 _1 M N);have S:=dM h5 (q5 E _1 M O _0);exact q2 _0 S
    ·have O:=dS h4 (q5 E _0 _1 M N);have S:=dM h5 (q5 E _1 M O _0);exact q2 _0 S
  ·by_cases K:2*c.A+p≤c.U
   ·have M:=dX h3 (q6 H _1 I E K _0)
    by_cases N:2*g.A+p≤g.U
    ·have O:=dM h4 (q6 E _0 _1 M H N);have S:=dM h5 (q5 E _1 M O _0);exact q2 _0 S
    ·have O:=dP h4 (q6 E _0 _1 M H N)
     by_cases S:2*k.A+p≤k.Q
     ·have T:=dM h5 (q6 E _1 M O S _0);exact q2 _0 T
     ·have T:=dS h5 (q6 E _1 M O S _0);exact q2 _0 T
   ·have M:=dY h3 (q6 H _1 I E K _0)
    by_cases N:2*g.A+p≤g.Q
    ·by_cases O:2*g.A+p≤g.U
     ·have S:=dM h4 (q7 E _0 _1 M H N O);have T:=dM h5 (q5 E _1 M S _0);exact q2 _0 T
     ·have S:=dP h4 (q7 E _0 _1 M H N O)
      by_cases T:2*k.A+p≤k.Q
      ·have W:=dM h5 (q6 E _1 M S T _0);exact q2 _0 W
      ·have W:=dS h5 (q6 E _1 M S T _0);exact q2 _0 W
    ·have O:=dS h4 (q6 E _0 _1 M H N);have S:=dM h5 (q5 E _1 M O _0);exact q2 _0 S
 ·by_cases I:2*c.A+p≤c.U
  ·have K:=i0 h3 (q5 H _1 E I _0)
   by_cases M:2*g.A+p≤g.U
   ·have N:=ds h4 (q6 E _0 _1 K F M);have O:=dM h5 (q5 E _1 K N _0);exact q2 _0 O
   ·have N:=dt h4 (q6 E _0 _1 K F M)
    by_cases O:2*k.A+p≤k.V
    ·by_cases S:2*k.A+p≤k.Q
     ·have T:=dM h5 (q7 E _1 K N S O _0);exact q2 _0 T
     ·have T:=dS h5 (q7 E _1 K N S O _0);exact q2 _0 T
    ·exact ck p 1 9 5 h5 (q1 E) (kc6 E _1 K N _0 O)
  ·have K:=i1 h3 (q5 H _1 E I _0);have M:=dt h4 (q6 E _0 _1 K F H);exact ck p 1 9 5 h5 (q1 E) (kc5 E _1 K M _0)
set_option maxHeartbeats 0 in
lemma h4x62{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R462 p a b)(_1:R145 p b c):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤c.B
 ·by_cases K:2*c.A+p≤c.V
  ·by_cases M:2*c.A+p≤c.R
   ·by_cases N:2*c.A+p≤c.Q
    ·by_cases O:2*c.A+p≤c.U
     ·have S:=dM h3 (q8 I _1 M N O K F _0)
      by_cases T:1≤g.B
      ·have W:=dM h4 (q5 T _1 S F _0)
       by_cases X:1≤k.B
       ·have Y:=dM h5 (q6 X _1 S W F _0);exact q2 _0 Y
       ·have Y:=fV h5 (q7 X E F W _1 S _0);exact q2 H Y
      ·have W:=fV h4 (q6 T E F S _1 _0);have X:=fq h5 (q7 F _0 _1 S T W H);exact q2 H X
     ·have S:=dP h3 (q8 I _1 M N O K F _0)
      by_cases T:2*g.A+p≤g.Q
      ·have W:=dM h4 (q5 F _0 _1 S T);have X:=dM h5 (q5 F _1 S W _0);exact q2 _0 X
      ·have W:=dS h4 (q5 F _0 _1 S T);have X:=dM h5 (q5 F _1 S W _0);exact q2 _0 X
    ·have O:=dS h3 (q7 I _1 M N F K _0)
     by_cases S:1≤g.B
     ·have T:=dM h4 (q5 S _1 O F _0);have W:=fV h5 (q6 F O T E _1 _0);exact q2 H W
     ·have T:=fV h4 (q6 S E F O _1 _0);have W:=fq h5 (q6 F O T H _1 _0);exact q2 H W
   ·by_cases N:2*c.A+p≤c.Q
    ·by_cases O:2*c.A+p≤c.U
     ·have S:=dX h3 (q8 I _1 M N O K F _0)
      by_cases T:1≤g.B
      ·by_cases W:2*g.A+p≤g.R
       ·by_cases X:2*g.A+p≤g.U
        ·have Y:=dM h4 (q7 T _1 S W F X _0);have Z:=fV h5 (q7 F _1 M S Y E _0);exact q2 H Z
        ·have Y:=dP h4 (q7 T _1 S W F X _0)
         by_cases Z:1≤k.B
         ·by_cases z0:2*k.A+p≤k.Q
          ·have z1:=dM h5 (q7 Z _1 S Y F z0 _0);exact q2 _0 z1
          ·have z1:=dS h5 (q7 Z _1 S Y F z0 _0);exact q2 _0 z1
         ·by_cases z0:2*k.A+p≤k.Q
          ·have z1:=fV h5 (q7 Z F _0 _1 S Y z0);exact q2 H z1
          ·have z1:=fX h5 (q7 Z F _0 _1 S Y z0);exact q2 H z1
       ·have X:=dY h4 (q6 T _1 S W F _0)
        by_cases Y:1≤k.B
        ·by_cases Z:2*k.A+p≤k.R
         ·have z0:=dS h5 (q8 Y _1 S X Z F _0 T);exact q2 _0 z0
         ·have z0:=dZ h5 (q8 Y _1 S X Z F _0 T);exact q2 _0 z0
        ·by_cases Z:2*k.A+p≤1+k.R
         ·by_cases z0:2*k.A+p≤k.Q
          ·have z1:=fV h5 (q10 Y I S X _1 Z z0 F T _0);exact q2 H z1
          ·have z1:=fX h5 (q10 Y I S X _1 Z z0 F T _0);exact q2 H z1
         ·by_cases z0:2*k.A+p≤k.Q
          ·have z1:=i0 h5 (q10 Y I S X _1 Z z0 F T _0);exact q2 H z1
          ·have z1:=i2 h5 (q10 Y I S X _1 Z F z0 T _0);exact q2 H z1
      ·by_cases W:2*g.A+p≤1+g.R
       ·have X:=fV h4 (q6 T S _1 W F _0);have Y:=ft h5 (q7 F _1 M S X H _0);exact q2 H Y
       ·have X:=i1 h4 (q6 T S _1 W F _0)
        by_cases Y:2*k.A+p≤k.R
        ·have Z:=ft h5 (q9 F _0 _1 S T X I H Y);exact q2 H Z
        ·have Z:=fy h5 (q9 F _0 _1 S T X I H Y);exact q2 H Z
     ·have S:=dY h3 (q8 I _1 M N O K F _0)
      by_cases T:2*g.A+p≤g.R
      ·by_cases W:2*g.A+p≤g.Q
       ·by_cases X:2*g.A+p≤g.U
        ·have Y:=dM h4 (q7 F _0 _1 S T W X);have Z:=dM h5 (q5 F _1 S Y _0);exact q2 _0 Z
        ·have Y:=dP h4 (q7 F _0 _1 S T W X)
         by_cases Z:2*k.A+p≤k.Q
         ·have z0:=dM h5 (q6 F _1 S Y Z _0);exact q2 _0 z0
         ·have z0:=dS h5 (q6 F _1 S Y Z _0);exact q2 _0 z0
       ·have X:=dS h4 (q6 F _0 _1 S T W);have Y:=dM h5 (q5 F _1 S X _0);exact q2 _0 Y
      ·have W:=dY h4 (q5 F _0 _1 S T)
       by_cases X:2*k.A+p≤k.R
       ·have Y:=dS h5 (q6 F _1 S W X _0);exact q2 _0 Y
       ·have Y:=dZ h5 (q6 F _1 S W X _0);exact q2 _0 Y
    ·have O:=dZ h3 (q7 I _1 M F N K _0)
     by_cases S:1≤g.B
     ·by_cases T:2*g.A+p≤g.R
      ·by_cases W:2*g.A+p≤g.U
       ·have X:=dM h4 (q7 S _1 O T F W _0);have Y:=fV h5 (q6 F O X E _1 _0);exact q2 H Y
       ·have X:=dP h4 (q7 S _1 O T F W _0)
        by_cases Y:2*k.A+p≤k.Q
        ·have Z:=fV h5 (q6 F O X _1 Y _0);exact q2 H Z
        ·have Z:=fX h5 (q6 F O X _1 Y _0);exact q2 H Z
      ·have W:=dY h4 (q6 S _1 O T F _0)
       by_cases X:2*k.A+p≤1+k.R
       ·by_cases Y:2*k.A+p≤k.Q
        ·have Z:=fV h5 (q8 F O W _1 X Y S _0);exact q2 H Z
        ·have Z:=fX h5 (q8 F O W _1 X Y S _0);exact q2 H Z
       ·by_cases Y:2*k.A+p≤k.Q
        ·have Z:=i0 h5 (q8 F O W _1 X Y S _0);exact q2 H Z
        ·have Z:=i2 h5 (q8 F O W _1 X Y S _0);exact q2 H Z
     ·by_cases T:2*g.A+p≤1+g.R
      ·have W:=fV h4 (q7 S E F O _1 T _0);have X:=ft h5 (q7 F O W H _1 M _0);exact q2 H X
      ·have W:=i1 h4 (q7 S E F O _1 T _0)
       by_cases X:2*k.A+p≤k.R
       ·have Y:=ft h5 (q8 F O W _1 H X S _0);exact q2 H Y
       ·have Y:=fy h5 (q8 F O W _1 H X S _0);exact q2 H Y
  ·exact ck p 1 9 5 h3 (q1 F) (kc5 I _1 F _0 K)
 ·by_cases K:1≤c.C
  ·by_cases M:2*c.A+p≤c.V
   ·by_cases N:2*c.A+p≤c.Q
    ·by_cases O:2*c.A+p≤c.U
     ·have S:=i0 h3 (q8 I K _1 F N O M _0)
      by_cases T:1≤g.B
      ·by_cases W:1+2*g.A+p≤g.R
       ·have X:=dt h4 (q7 T H S W F _1 _0)
        by_cases Y:1≤k.B
        ·exact ck p 1 9 5 h5 (q1 F) (kc6 Y X F _0 _1 S)
        ·by_cases Z:2*k.A+p≤k.Q
         ·have z0:=fV h5 (q7 Y F _0 _1 S X Z);exact q2 H z0
         ·have z0:=fX h5 (q7 Y F _0 _1 S X Z);exact q2 H z0
       ·have X:=dz h4 (q7 T H S W F _1 _0)
        by_cases Y:1≤k.B
        ·exact ck p 1 9 5 h5 (q1 F) (kc6 Y X F _0 _1 S)
        ·have Z:=i2 h5 (q6 Y F _1 S X _0);exact q2 H Z
      ·by_cases W:2*g.A+p≤g.R
       ·have X:=ft h4 (q7 T S H W F _1 _0);have Y:=fu h5 (q6 F _0 _1 S T X);exact q2 H Y
       ·have X:=fy h4 (q7 T S H W F _1 _0);have Y:=fz h5 (q5 F _0 _1 S X);exact q2 H Y
     ·have S:=i1 h3 (q8 I K _1 F N O M _0)
      by_cases T:1+2*g.A+p≤g.R
      ·have W:=dt h4 (q7 F _0 _1 S H T I);exact ck p 1 9 5 h5 (q1 F) (kc5 F _1 S W _0)
      ·have W:=dz h4 (q7 F _0 _1 S H T I);exact ck p 1 9 5 h5 (q1 F) (kc5 F _1 S W _0)
    ·have O:=i2 h3 (q7 I K _1 F N M _0)
     by_cases S:1≤g.B
     ·by_cases T:1+2*g.A+p≤g.R
      ·have W:=dt h4 (q7 S H O T F _1 _0)
       by_cases X:2*k.A+p≤k.Q
       ·have Y:=fV h5 (q6 F O W _1 X _0);exact q2 H Y
       ·have Y:=fX h5 (q6 F O W _1 X _0);exact q2 H Y
      ·have W:=dz h4 (q7 S H O T F _1 _0);have X:=i2 h5 (q5 F O W _1 _0);exact q2 H X
     ·by_cases T:2*g.A+p≤g.R
      ·have W:=ft h4 (q7 S O H T F _1 _0);have X:=fu h5 (q6 F O W _1 S _0);exact q2 H X
      ·have W:=fy h4 (q7 S O H T F _1 _0);have X:=fz h5 (q5 F O W _1 _0);exact q2 H X
   ·exact ck p 2 9 5 h3 (q1 F) (kc6 I K _1 F _0 M)
  ·exact ck p 3 9 5 h3 (q1 F) (kc5 I K _1 F _0)
set_option maxHeartbeats 0 in
lemma h4x63{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R462 p a b)(_1:R268 p b c):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤c.B
 ·by_cases K:1+2*c.A+p≤c.R
  ·by_cases M:2*c.A+p≤c.U
   ·have N:=ds h3 (q6 I _1 _0 K F M);have O:=dM h4 (q4 F _0 _1 N);have S:=dM h5 (q5 F _1 N O _0);exact q2 _0 S
   ·have N:=dt h3 (q6 I _1 _0 K F M)
    by_cases O:2*g.A+p≤g.Q
    ·have S:=dM h4 (q5 F _0 _1 N O)
     by_cases T:1≤k.B
     ·have W:=dM h5 (q5 T N S F _0);exact q2 _0 W
     ·have W:=fV h5 (q6 T E F S N _0);exact q2 H W
    ·have S:=dS h4 (q5 F _0 _1 N O)
     by_cases T:1≤k.B
     ·have W:=dM h5 (q5 T N S F _0);exact q2 _0 W
     ·have W:=fV h5 (q6 T E F S N _0);exact q2 H W
  ·by_cases M:2*c.A+p≤c.U
   ·have N:=dy h3 (q6 I _1 _0 K F M)
    by_cases O:2*g.A+p≤g.R
    ·by_cases S:2*g.A+p≤g.U
     ·have T:=dM h4 (q6 F _0 _1 N O S);have W:=dM h5 (q5 F _1 N T _0);exact q2 _0 W
     ·have T:=dP h4 (q6 F _0 _1 N O S)
      by_cases W:2*k.A+p≤k.Q
      ·have X:=dM h5 (q6 F _1 N T W _0);exact q2 _0 X
      ·have X:=dS h5 (q6 F _1 N T W _0);exact q2 _0 X
    ·by_cases S:2*g.A+p≤g.U
     ·have T:=dX h4 (q6 F _0 _1 N O S)
      by_cases W:2*k.A+p≤k.U
      ·have X:=dM h5 (q6 F _1 N T _0 W);exact q2 _0 X
      ·have X:=dP h5 (q6 F _1 N T _0 W);exact q2 _0 X
     ·have T:=dY h4 (q6 F _0 _1 N O S)
      by_cases W:2*k.A+p≤k.Q
      ·have X:=dM h5 (q7 F _1 N T _0 W S);exact q2 _0 X
      ·have X:=dS h5 (q7 F _1 N T _0 W S);exact q2 _0 X
   ·have N:=dz h3 (q6 I _1 _0 K F M)
    by_cases O:2*g.A+p≤g.R
    ·by_cases S:2*g.A+p≤g.Q
     ·by_cases T:2*g.A+p≤g.U
      ·have W:=dM h4 (q7 F _0 _1 N O S T);have X:=dM h5 (q5 F _0 _1 N W);exact q2 _0 X
      ·have W:=dP h4 (q7 F _0 _1 N O S T)
       by_cases X:2*k.A+p≤k.Q
       ·have Y:=dM h5 (q6 F _1 N W X _0);exact q2 _0 Y
       ·have Y:=dS h5 (q6 F _1 N W X _0);exact q2 _0 Y
     ·have T:=dS h4 (q6 F _0 _1 N O S)
      by_cases W:1≤k.B
      ·have X:=dM h5 (q5 W N T F _0);exact q2 _0 X
      ·have X:=fV h5 (q6 W E F T N _0);exact q2 H X
    ·by_cases S:2*g.A+p≤g.U
     ·have T:=dX h4 (q6 F _0 _1 N O S)
      by_cases W:1≤k.B
      ·have X:=dP h5 (q7 W N T F _0 _1 O);exact q2 _0 X
      ·have X:=fV h5 (q6 W T N F _0 _1);exact q2 H X
     ·have T:=dY h4 (q6 F _0 _1 N O S)
      by_cases W:2*k.A+p≤k.Q
      ·have X:=dM h5 (q7 F _1 N T _0 W S);exact q2 _0 X
      ·have X:=dS h5 (q7 F _1 N T _0 W S);exact q2 _0 X
 ·by_cases K:2*c.A+p≤c.U
  ·have M:=fx h3 (q6 I _1 _0 F H K)
   by_cases N:2*g.A+p≤g.U
   ·have O:=dy h4 (q6 F _0 _1 M H N)
    by_cases S:2*k.A+p≤k.R
    ·have T:=dM h5 (q6 F _1 M O S _0);exact q2 _0 T
    ·have T:=dX h5 (q6 F _1 M O S _0);exact q2 _0 T
   ·have O:=dz h4 (q6 F _0 _1 M H N)
    by_cases S:2*k.A+p≤k.R
    ·by_cases T:2*k.A+p≤k.Q
     ·have W:=dM h5 (q7 F _1 M O S T _0);exact q2 _0 W
     ·have W:=dS h5 (q7 F _1 M O S T _0);exact q2 _0 W
    ·have T:=dX h5 (q6 F _1 M O S _0);exact q2 _0 T
  ·have M:=fy h3 (q6 I _1 _0 F H K)
   by_cases N:2*g.A+p≤g.U
   ·have O:=dy h4 (q6 F _0 _1 M H N);have S:=i0 h5 (q5 F _0 _1 M O);exact q2 H S
   ·have O:=dz h4 (q6 F _0 _1 M H N)
    by_cases S:2*k.A+p≤k.R
    ·have T:=dS h5 (q6 F _1 M O S _0);exact q2 _0 T
    ·have T:=dX h5 (q6 F _1 M O S _0);exact q2 _0 T
set_option maxHeartbeats 0 in
lemma h4x64{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R462 p a b)(_1:R269 p b c):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤c.B
 ·by_cases K:2*c.A+p≤c.V
  ·by_cases M:1+2*c.A+p≤c.R
   ·by_cases N:2*c.A+p≤c.U
    ·have O:=ds h3 (q7 I _1 _0 M F K N);have S:=fV h4 (q4 F _0 _1 O);have T:=fq h5 (q6 F _1 O S H _0);exact q2 H T
    ·have O:=dt h3 (q7 I _1 _0 M F K N)
     by_cases S:2*g.A+p≤g.Q
     ·have T:=dM h4 (q5 F _0 _1 O S);have W:=fV h5 (q6 F _1 O T E _0);exact q2 H W
     ·have T:=dS h4 (q5 F _0 _1 O S);have W:=fV h5 (q6 F _1 O T E _0);exact q2 H W
   ·by_cases N:2*c.A+p≤c.U
    ·have O:=dy h3 (q7 I _1 _0 M F K N)
     by_cases S:2*g.A+p≤g.U
     ·have T:=i0 h4 (q5 F _0 _1 O S);have W:=ft h5 (q6 F _1 O T H _0);exact q2 H W
     ·have T:=i1 h4 (q5 F _0 _1 O S);have W:=fy h5 (q6 F _1 O T H _0);exact q2 H W
    ·have O:=dz h3 (q7 I _1 _0 M F K N)
     by_cases S:2*g.A+p≤g.R
     ·have T:=dS h4 (q5 F _0 _1 O S);have W:=fV h5 (q6 F _1 O T E _0);exact q2 H W
     ·by_cases T:2*g.A+p≤g.U
      ·have W:=dX h4 (q6 F _0 _1 O S T)
       by_cases X:2*k.A+p≤1+k.R
       ·have Y:=fV h5 (q6 F _1 O W X _0);exact q2 H Y
       ·have Y:=i1 h5 (q6 F _1 O W X _0);exact q2 H Y
      ·have W:=dY h4 (q6 F _0 _1 O S T);have X:=i1 h5 (q5 F _1 O W _0);exact q2 H X
  ·exact ck p 1 8 5 h3 (q1 F) (kc5 I _1 _0 F K)
 ·by_cases K:1≤c.C
  ·by_cases M:2*c.A+p≤c.V
   ·by_cases N:2*c.A+p≤c.U
    ·have O:=fx h3 (q7 I K _0 _1 F M N);have S:=fy h4 (q4 F _0 _1 O);have T:=fx h5 (q5 F _1 O S _0);exact q2 H T
    ·have O:=fy h3 (q7 I K _0 _1 F M N);have S:=dz h4 (q4 F _0 _1 O);have T:=i0 h5 (q5 F _1 O S _0);exact q2 H T
   ·exact ck p 2 8 5 h3 (q1 F) (kc6 I K _1 _0 F M)
  ·exact ck p 3 8 5 h3 (q1 F) (kc5 I K _1 _0 F)
set_option maxHeartbeats 0 in
lemma h4x59{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R462 p a b):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤b.B
 ·by_cases K:1+2*b.A+p≤b.R
  ·by_cases M:2*b.A+p≤b.U
   ·have N:=ds h2 (q6 I H _0 K F M)
    by_cases O:1≤c.B
    ·have S:=dM h3 (q4 O N F _0)
     by_cases T:1≤g.B
     ·have W:=dM h4 (q5 T N S F _0)
      by_cases X:1≤k.B
      ·have Y:=dM h5 (q6 X N S W F _0);exact q2 _0 Y
      ·have Y:=fV h5 (q7 X E F W N S _0);exact q2 H Y
     ·have W:=fV h4 (q6 T E F S N _0)
      by_cases X:1≤k.B
      ·have Y:=ds h5 (q7 X H W F N S _0);exact q2 _0 Y
      ·have Y:=fq h5 (q7 X W H F N S _0);exact q2 H Y
    ·have S:=fV h3 (q4 O N F _0)
     by_cases T:1≤g.B
     ·have W:=ds h4 (q6 T H S F N _0)
      by_cases X:1≤k.B
      ·have Y:=dM h5 (q4 X W F _0);exact q2 _0 Y
      ·have Y:=fV h5 (q4 X W F _0);exact q2 H Y
     ·have W:=fq h4 (q6 T S H F N _0)
      by_cases X:1≤k.B
      ·have Y:=ds h5 (q5 X W E F _0);exact q2 _0 Y
      ·have Y:=fq h5 (q5 X E F W _0);exact q2 H Y
   ·have _1:=dt h2 (q6 I H _0 K F M);exact h4x60 _c _n5 hne _0 _1
  ·by_cases M:2*b.A+p≤b.U
   ·have _1:=dy h2 (q6 I H _0 K F M);exact h4x61 _c _n5 hne _0 _1
   ·have _1:=dz h2 (q6 I H _0 K F M);exact h4x62 _c _n5 hne _0 _1
 ·by_cases K:2*b.A+p≤b.R
  ·by_cases M:2*b.A+p≤b.U
   ·have N:=fq h2 (q6 I _0 H K F M)
    by_cases O:1≤c.B
    ·have S:=ds h3 (q5 O N E F _0);have T:=fV h4 (q5 F _0 I N S);have W:=fq h5 (q7 F _0 I N S T H);exact q2 H W
    ·have S:=fq h3 (q5 O E F N _0);have T:=fq h4 (q6 F _0 I N S E);have W:=fq h5 (q7 F _0 I N S T E);exact q2 H W
   ·have N:=ft h2 (q6 I _0 H K F M)
    by_cases O:1≤c.B
    ·exact ck p 1 8 5 h3 (q1 F) (kc7 O N E F _0 I M)
    ·exact ck p 2 8 5 h3 (q1 F) (kc7 O F _0 I N E M)
  ·by_cases M:2*b.A+p≤b.U
   ·have _1:=fx h2 (q6 I _0 H K F M);exact h4x63 _c _n5 hne _0 _1
   ·have _1:=fy h2 (q6 I _0 H K F M);exact h4x64 _c _n5 hne _0 _1
set_option maxHeartbeats 0 in
lemma h4x65{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R463 p a b):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤b.B
 ·by_cases K:2*b.A+p≤b.V
  ·by_cases M:1+2*b.A+p≤b.R
   ·by_cases N:2*b.A+p≤b.Q
    ·have O:=dt h2 (q7 I H _0 M N F K)
     by_cases S:1≤c.B
     ·exact ck p 1 9 5 h3 (q1 F) (kc4 S O F _0)
     ·exact ck p 2 9 5 h3 (q1 F) (kc4 S _0 O F)
    ·have O:=du h2 (q7 I H _0 M N F K)
     by_cases S:1≤c.B
     ·have T:=dM h3 (q4 S O F _0)
      have W:=fV h4 (q5 F O T E _0)
      by_cases X:1≤k.B
      ·have Y:=dt h5 (q7 X H W F _0 O T);exact q2 _0 Y
      ·have Y:=ft h5 (q7 X W H F _0 O T);exact q2 H Y
     ·have T:=fV h3 (q4 S O F _0)
      have W:=ft h4 (q5 F O T H _0)
      by_cases X:1≤k.B
      ·exact ck p 1 8 5 h5 (q1 F) (kc8 X W E F _0 O S T)
      ·exact ck p 2 8 5 h5 (q1 F) (kc8 X T W E F _0 O S)
   ·by_cases N:2*b.A+p≤b.Q
    ·have O:=dz h2 (q7 I H _0 M N F K)
     by_cases S:1≤c.B
     ·exact ck p 1 9 5 h3 (q1 F) (kc4 S O F _0)
     ·exact ck p 2 9 5 h3 (q1 F) (kc4 S _0 O F)
    ·have O:=dA h2 (q7 I H _0 M F N K)
     by_cases S:1≤c.B
     ·by_cases T:2*c.A+p≤c.R
      ·have W:=dP h3 (q5 S O T F _0)
       by_cases X:2*g.A+p≤g.Q
       ·have Y:=fV h4 (q5 F O W _0 X);have Z:=fq h5 (q6 F _0 O W Y H);exact q2 H Z
       ·have Y:=fX h4 (q5 F O W _0 X)
        by_cases Z:2*k.A+p≤k.U
        ·have z0:=fq h5 (q7 F _0 O W Y H Z);exact q2 H z0
        ·have z0:=ft h5 (q7 F _0 O W Y H Z);exact q2 H z0
      ·have W:=dY h3 (q5 S O T F _0)
       by_cases X:2*g.A+p≤1+g.R
       ·by_cases Y:2*g.A+p≤g.Q
        ·have Z:=fV h4 (q7 F O W _0 X Y S);have z0:=ft h5 (q6 F _0 O W Z H);exact q2 H z0
        ·have Z:=fX h4 (q7 F O W _0 X Y S);have z0:=ft h5 (q6 F _0 O W Z H);exact q2 H z0
       ·by_cases Y:2*g.A+p≤g.Q
        ·have Z:=i0 h4 (q7 F O W _0 X Y S)
         by_cases z0:2*k.A+p≤k.R
         ·have z1:=ft h5 (q7 F _0 O W Z H z0);exact q2 H z1
         ·have z1:=fy h5 (q7 F _0 O W Z H z0);exact q2 H z1
        ·have Z:=i2 h4 (q7 F O W _0 X Y S)
         by_cases z0:2*k.A+p≤k.R
         ·have z1:=ft h5 (q7 F _0 O W Z H z0);exact q2 H z1
         ·have z1:=fy h5 (q7 F _0 O W Z H z0);exact q2 H z1
     ·have T:=i1 h3 (q4 S O F _0)
      by_cases W:2*g.A+p≤g.R
      ·have X:=ft h4 (q7 F O T _0 H W S);exact ck p 2 8 5 h5 (q1 F) (kc6 F _0 O T X E)
      ·have X:=fy h4 (q7 F O T _0 H W S);exact ck p 2 8 5 h5 (q1 F) (kc5 F _0 O T X)
  ·exact ck p 1 8 5 h2 (q1 F) (kc5 I H _0 F K)
 ·by_cases K:1≤b.C
  ·by_cases M:2*b.A+p≤b.V
   ·by_cases N:2*b.A+p≤b.R
    ·have O:=fu h2 (q7 I K H _0 N F M)
     by_cases S:1≤c.B
     ·have T:=dt h3 (q5 S O E F _0);exact ck p 2 9 5 h4 (q1 F) (kc5 F O T _0 I)
     ·have T:=ft h3 (q5 S E F O _0);exact ck p 2 8 5 h4 (q1 F) (kc6 F O T _0 E I)
    ·by_cases O:2*b.A+p≤b.Q
     ·have S:=fy h2 (q8 I K _0 H N O F M)
      by_cases T:1≤c.B
      ·exact ck p 1 8 5 h3 (q1 F) (kc4 T S _0 F)
      ·exact ck p 2 8 5 h3 (q1 F) (kc4 T _0 S F)
     ·have S:=fz h2 (q8 I K H _0 N F O M)
      by_cases T:1≤c.B
      ·by_cases W:1+2*c.A+p≤c.R
       ·have X:=dt h3 (q5 T S _0 W F);exact ck p 2 9 5 h4 (q1 F) (kc4 F S X _0)
       ·have X:=dz h3 (q5 T S _0 W F);exact ck p 2 9 5 h4 (q1 F) (kc4 F S X _0)
      ·have W:=fy h3 (q7 T E F S _0 H N);exact ck p 2 8 5 h4 (q1 F) (kc4 F S W _0)
   ·exact ck p 2 8 5 h2 (q1 F) (kc6 I K H _0 F M)
  ·by_cases M:2*b.A+p≤b.V
   ·by_cases N:2*b.A+p≤1+b.Q
    ·by_cases O:2*b.A+p≤b.U
     ·have S:=iZ h2 (q8 I K _0 H F N O M)
      by_cases T:1≤c.B
      ·exact ck p 1 8 5 h3 (q1 F) (kc4 T S F _0)
      ·exact ck p 2 8 5 h3 (q1 F) (kc4 T S F _0)
     ·have S:=j0 h2 (q8 I K _0 H F N O M)
      by_cases T:1≤c.B
      ·exact ck p 1 7 5 h3 (q1 F) (kc7 T F H _0 I K S)
      ·exact ck p 2 7 5 h3 (q1 F) (kc7 T S F H _0 I K)
    ·have O:=j1 h2 (q7 I K _0 H F N M)
     by_cases S:1≤c.B
     ·exact ck p 1 8 5 h3 (q1 F) (kc4 S O F _0)
     ·exact ck p 2 8 5 h3 (q1 F) (kc4 S O F _0)
   ·exact ck p 3 8 5 h2 (q1 F) (kc6 I K _0 H F M)
set_option maxHeartbeats 0 in
lemma h4x67{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R464 p a b)(_1:R140 p b c):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤c.C
 ·by_cases K:2*c.A+p≤c.V
  ·by_cases M:2*c.A+p≤c.Q
   ·have N:=fV h3 (q6 F _0 _1 I M K)
    by_cases O:1≤g.B
    ·have S:=ds h4 (q6 O H N F _1 _0)
     by_cases T:1≤k.B
     ·have W:=dM h5 (q4 T S F _0);exact q2 _0 W
     ·have W:=fV h5 (q4 T S F _0);exact q2 H W
    ·have S:=fq h4 (q6 O N H F _1 _0)
     by_cases T:1≤k.B
     ·have W:=ds h5 (q5 T S E F _0);exact q2 _0 W
     ·have W:=fq h5 (q5 T E F S _0);exact q2 H W
   ·have N:=fX h3 (q6 F _0 _1 I M K)
    by_cases O:1≤g.B
    ·have S:=ds h4 (q6 O H N F _1 _0);have T:=fV h5 (q4 F N S _0);exact q2 H T
    ·have S:=fq h4 (q6 O N H F _1 _0);have T:=fq h5 (q5 F N S E _0);exact q2 H T
  ·exact ck p 2 9 5 h3 (q1 F) (kc5 F _0 _1 I K)
 ·by_cases K:c.V≤0
  ·by_cases M:2*c.A+p≤1+c.Q
   ·have N:=jJ h3 (q6 F _0 _1 I M K)
    by_cases O:2*g.A+p≤g.V
    ·by_cases S:2*g.A+p≤1+g.Q
     ·have T:=iZ h4 (q7 N F _1 H S O _0)
      by_cases W:1≤k.B
      ·exact ck p 1 8 5 h5 (q1 F) (kc6 W T F _1 N _0)
      ·exact ck p 2 8 5 h5 (q1 F) (kc6 W T F _1 N _0)
     ·have T:=j1 h4 (q7 N F _1 H S O _0)
      by_cases W:1≤k.B
      ·exact ck p 1 8 5 h5 (q1 F) (kc5 W T F N _0)
      ·exact ck p 2 8 5 h5 (q1 F) (kc5 W T F N _0)
    ·exact ck p 3 8 5 h4 (q1 F) (kc6 N F _1 H _0 O)
   ·have N:=jK h3 (q6 F _0 _1 I M K);exact ck p 3 8 5 h4 (q1 F) (kc5 N F _1 H _0)
  ·exact ck p 3 9 5 h3 (q1 F) (kc5 F _0 _1 I K)
set_option maxHeartbeats 0 in
lemma h4x68{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R464 p a b)(_1:R145 p b c):GoalH4 p a:=by
 have ⟨⟨_,_,h1,h2,h3,h4,h5,E⟩,F,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases H:1≤c.C
 ·by_cases I:2*c.A+p≤c.V
  ·by_cases K:2*c.A+p≤c.Q
   ·by_cases M:2*c.A+p≤c.U
    ·have N:=i0 h3 (q7 E _0 _1 H K M I)
     by_cases O:1≤g.B
     ·by_cases S:1+2*g.A+p≤g.R
      ·have T:=dt h4 (q7 O F N S E _1 _0)
       by_cases W:1≤k.B
       ·exact ck p 1 9 5 h5 (q1 E) (kc6 W T E _0 _1 N)
       ·by_cases X:2*k.A+p≤k.Q
        ·have Y:=fV h5 (q7 W _0 _1 N T E X);exact q2 F Y
        ·have Y:=fX h5 (q7 W _0 _1 N T E X);exact q2 F Y
      ·have T:=dz h4 (q7 O F N S E _1 _0)
       by_cases W:1≤k.B
       ·exact ck p 1 9 5 h5 (q1 E) (kc6 W T E _0 _1 N)
       ·have X:=i2 h5 (q6 W _0 _1 N T E);exact q2 F X
     ·by_cases S:2*g.A+p≤g.R
      ·have T:=ft h4 (q7 O N F S E _1 _0);have W:=fu h5 (q6 E _0 _1 N O T);exact q2 F W
      ·have T:=fy h4 (q7 O N F S E _1 _0);have W:=fz h5 (q5 E _0 _1 N T);exact q2 F W
    ·have N:=i1 h3 (q7 E _0 _1 H K M I)
     by_cases O:1+2*g.A+p≤g.R
     ·have S:=dt h4 (q6 E _0 _1 N F O);exact ck p 1 9 5 h5 (q1 E) (kc5 E _1 N S _0)
     ·have S:=dz h4 (q6 E _0 _1 N F O);exact ck p 1 9 5 h5 (q1 E) (kc5 E _1 N S _0)
   ·have M:=i2 h3 (q6 E _0 _1 H K I)
    by_cases N:1≤g.B
    ·by_cases O:1+2*g.A+p≤g.R
     ·have S:=dt h4 (q7 N F M O E _1 _0)
      by_cases T:2*k.A+p≤k.Q
      ·have W:=fV h5 (q6 E M S _1 T _0);exact q2 F W
      ·have W:=fX h5 (q6 E M S _1 T _0);exact q2 F W
     ·have S:=dz h4 (q7 N F M O E _1 _0);have T:=i2 h5 (q5 E M S _1 _0);exact q2 F T
    ·by_cases O:2*g.A+p≤g.R
     ·have S:=ft h4 (q7 N M F O E _1 _0);have T:=fu h5 (q6 E M S _1 N _0);exact q2 F T
     ·have S:=fy h4 (q7 N M F O E _1 _0);have T:=fz h5 (q5 E M S _1 _0);exact q2 F T
  ·exact ck p 2 9 5 h3 (q1 E) (kc5 E _0 _1 H I)
 ·exact ck p 3 9 5 h3 (q1 E) (kc4 E _0 _1 H)
set_option maxHeartbeats 0 in
lemma h4x66{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R464 p a b):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤b.B
 ·by_cases K:1+2*b.A+p≤b.R
  ·by_cases M:2*b.A+p≤b.U
   ·have N:=ds h2 (q6 I H _0 K F M)
    have O:=fV h3 (q3 F _0 N)
    by_cases S:1≤g.B
    ·have T:=ds h4 (q6 S H O F N _0)
     by_cases W:1≤k.B
     ·have X:=dM h5 (q4 W T F _0);exact q2 _0 X
     ·have X:=fV h5 (q4 W T F _0);exact q2 H X
    ·have T:=fq h4 (q6 S O H F N _0)
     by_cases W:1≤k.B
     ·have X:=ds h5 (q5 W T E F _0);exact q2 _0 X
     ·have X:=fq h5 (q5 W E F T _0);exact q2 H X
   ·have _1:=dt h2 (q6 I H _0 K F M);exact h4x67 _c _n5 hne _0 _1
  ·by_cases M:2*b.A+p≤b.U
   ·have N:=dy h2 (q6 I H _0 K F M)
    by_cases O:2*c.A+p≤c.U
    ·have S:=i0 h3 (q4 F _0 N O)
     by_cases T:2*g.A+p≤g.U
     ·have W:=ds h4 (q6 F _0 N S H T);have X:=dM h5 (q5 F N S W _0);exact q2 _0 X
     ·have W:=dt h4 (q6 F _0 N S H T)
      by_cases X:2*k.A+p≤k.V
      ·by_cases Y:2*k.A+p≤k.Q
       ·have Z:=dM h5 (q7 F N S W Y X _0);exact q2 _0 Z
       ·have Z:=dS h5 (q7 F N S W Y X _0);exact q2 _0 Z
      ·exact ck p 1 9 5 h5 (q1 F) (kc6 F N S W _0 X)
    ·have S:=i1 h3 (q4 F _0 N O);have T:=dt h4 (q5 F _0 N S H);exact ck p 1 9 5 h5 (q1 F) (kc5 F N S T _0)
   ·have _1:=dz h2 (q6 I H _0 K F M);exact h4x68 _c _n5 hne _0 _1
 ·by_cases K:2*b.A+p≤b.R
  ·by_cases M:2*b.A+p≤b.U
   ·have N:=fq h2 (q6 I _0 H K F M);have O:=fq h3 (q4 F _0 N E);have S:=fq h4 (q6 F _0 I N O E);have T:=fq h5 (q7 F _0 I N O S E);exact q2 H T
   ·have N:=ft h2 (q6 I _0 H K F M)
    by_cases O:1≤c.C
    ·exact ck p 2 8 5 h3 (q1 F) (kc7 F _0 N O E I M)
    ·have S:=jh h3 (q7 F _0 N O M H I);exact ck p 3 8 5 h4 (q1 F) (kc4 S F N _0)
  ·by_cases M:2*b.A+p≤b.U
   ·have N:=fx h2 (q6 I _0 H K F M)
    by_cases O:2*c.A+p≤c.U
    ·have S:=fx h3 (q5 F _0 N H O)
     by_cases T:2*g.A+p≤g.U
     ·have W:=dy h4 (q6 F _0 N S H T)
      by_cases X:2*k.A+p≤k.R
      ·have Y:=dM h5 (q6 F N S W X _0);exact q2 _0 Y
      ·have Y:=dX h5 (q6 F N S W X _0);exact q2 _0 Y
     ·have W:=dz h4 (q6 F _0 N S H T)
      by_cases X:2*k.A+p≤k.R
      ·by_cases Y:2*k.A+p≤k.Q
       ·have Z:=dM h5 (q7 F N S W X Y _0);exact q2 _0 Z
       ·have Z:=dS h5 (q7 F N S W X Y _0);exact q2 _0 Z
      ·have Y:=dX h5 (q6 F N S W X _0);exact q2 _0 Y
    ·have S:=fy h3 (q5 F _0 N H O)
     by_cases T:2*g.A+p≤g.U
     ·have W:=dy h4 (q6 F _0 N S H T);have X:=i0 h5 (q5 F _0 N S W);exact q2 H X
     ·have W:=dz h4 (q6 F _0 N S H T)
      by_cases X:2*k.A+p≤k.R
      ·have Y:=dS h5 (q6 F N S W X _0);exact q2 _0 Y
      ·have Y:=dX h5 (q6 F N S W X _0);exact q2 _0 Y
   ·have N:=fy h2 (q6 I _0 H K F M)
    by_cases O:1≤c.C
    ·by_cases S:2*c.A+p≤c.V
     ·by_cases T:2*c.A+p≤c.U
      ·have W:=fx h3 (q6 F _0 N O S T);have X:=fy h4 (q4 F _0 N W);have Y:=fx h5 (q5 F N W X _0);exact q2 H Y
      ·have W:=fy h3 (q6 F _0 N O S T);have X:=dz h4 (q4 F _0 N W);have Y:=i0 h5 (q5 F N W X _0);exact q2 H Y
     ·exact ck p 2 8 5 h3 (q1 F) (kc5 F _0 N O S)
    ·exact ck p 3 8 5 h3 (q1 F) (kc4 F _0 N O)
set_option maxHeartbeats 0 in
lemma h4x69{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(_0:R470 p a b):GoalH4 p a:=by
 have ⟨⟨_,E,h1,h2,h3,h4,h5,F⟩,H,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases I:1≤b.B
 ·by_cases K:b.V≤0
  ·by_cases M:1+2*b.A+p≤b.R
   ·have N:=dG h2 (q6 I H _0 M F K)
    by_cases O:1≤c.D
    ·by_cases S:2*c.A+p≤1+c.Q
     ·have T:=js h3 (q5 N O F S _0)
      by_cases W:2*g.A+p≤g.V
      ·have X:=fq h4 (q7 N T H F _0 O W)
       by_cases Y:1≤k.B
       ·have Z:=ds h5 (q5 Y X E F _0);exact q2 _0 Z
       ·have Z:=fq h5 (q5 Y E F X _0);exact q2 H Z
      ·exact ck p 2 8 5 h4 (q1 F) (kc6 N T H F _0 W)
     ·have T:=ju h3 (q5 N O F S _0);exact ck p 2 8 5 h4 (q1 F) (kc5 F N T H _0)
    ·by_cases S:2*c.A+p≤c.R+c.Q
     ·by_cases T:2*c.A+p≤c.Q
      ·have W:=lL h3 (q5 N O _0 F T)
       have X:=fq h4 (q5 N W H F _0)
       by_cases Y:1≤k.B
       ·have Z:=ds h5 (q5 Y X E F _0);exact q2 _0 Z
       ·have Z:=fq h5 (q5 Y E F X _0);exact q2 H Z
      ·have W:=lN h3 (q6 N O _0 F S T);have X:=ft h4 (q6 N W H F _0 K);exact ck p 2 8 5 h5 (q1 F) (kc7 F W X _0 N E K)
     ·have T:=lT h3 (q5 N O _0 S F);exact ck p 2 8 5 h4 (q1 F) (kc5 N T H F _0)
   ·have N:=dI h2 (q6 I H _0 M F K)
    by_cases O:1≤c.D
    ·by_cases S:2*c.A+p≤1+c.Q
     ·by_cases T:2*c.A+p≤c.U
      ·have W:=js h3 (q6 N O F S T _0);exact ck p 2 8 5 h4 (q1 F) (kc5 F N W H _0)
      ·have W:=jt h3 (q6 N O F S T _0);exact ck p 2 8 5 h4 (q1 F) (kc5 F N W H _0)
     ·by_cases T:2*c.A+p≤c.U
      ·have W:=ju h3 (q6 N O F S T _0);exact ck p 2 8 5 h4 (q1 F) (kc5 F N W H _0)
      ·have W:=jv h3 (q6 N O F S _0 T);exact ck p 2 8 5 h4 (q1 F) (kc7 F N W H _0 T O)
    ·by_cases S:2*c.A+p≤1+c.U
     ·have T:=lT h3 (q5 N O _0 F S);exact ck p 2 8 5 h4 (q1 F) (kc5 N T H F _0)
     ·have T:=lU h3 (q5 N O _0 F S);exact ck p 2 8 5 h4 (q1 F) (kc5 F N T _0 H)
  ·exact ck p 1 8 5 h2 (q1 F) (kc5 I H _0 F K)
 ·by_cases K:b.V≤0
  ·have M:=fL h2 (q5 I _0 H F K)
   by_cases N:1≤c.D
   ·by_cases O:2*c.A+p≤c.U
    ·have S:=iZ h3 (q8 M N _0 F H I K O);exact ck p 2 7 5 h4 (q1 F) (kc5 F M S H _0)
    ·have S:=j0 h3 (q8 M N _0 F H I K O)
     by_cases T:g.V≤0
     ·have W:=fk h4 (q6 S F H _0 M T);have X:=lp h5 (q6 F H _0 M S W);exact q2 H X
     ·exact ck p 2 7 5 h4 (q1 F) (kc6 F M S H _0 T)
   ·have O:=lp h3 (q7 M N _0 F H I K);exact ck p 3 7 5 h4 (q1 F) (kc8 F _0 I K M N O H)
  ·exact ck p 2 8 5 h2 (q1 F) (kc5 I _0 H F K)
set_option maxHeartbeats 0 in
lemma h4_sub1{p:ℕ}{a b c g k:CVec}(_c:CycH4_1 p a b c g k)(hne:c≠b):False:=by
 have ⟨⟨E,F,h1,h2,h3,h4,h5,H⟩,I⟩:=_c
 by_cases K:2*a.A+p≤a.V
 ·by_cases M:2*a.A+p≤a.R
  ·by_cases N:2*a.A+p≤a.Q
   ·by_cases O:2*a.A+p≤a.U
    ·by_cases S:a.V≤a.A+p
     ·have T:=dK h1 (q7 I M N O F K S);exact q2 I T
     ·by_cases T:a.A≤0
      ·have W:=dL h1 (q7 I F M N O S T)
       by_cases X:b.V≤b.A+p
       ·have Y:=dK h2 (q7 I E H T W F X);exact q2 I Y
       ·have Y:=dL h2 (q7 I F H E T W X)
        by_cases Z:c.V≤c.A+p
        ·have z0:=dK h3 (q7 I E H T Y F Z);exact q2 I z0
        ·have z0:=dL h3 (q7 I F H E T Y Z);have z1:=dL h4 (q8 I F H E T z0 W Y);have z2:=dL h5 (q8 I F H E T z1 Y z0);have:=dL h1 (q7 I F M N O S T);exact hne (ext0 (q6 H W Y z0 z1 z2))
      ·have W:=dM h1 (q6 I M N O K T);have X:=dM h2 (q4 I W H T);have Y:=dM h3 (q4 I X H T);have Z:=dM h4 (q4 I Y H T);have z0:=dM h5 (q4 I Z H T);have:=dM h1 (q6 I M N O K T);exact hne (ext0 (q6 H W X Y Z z0))
    ·by_cases S:a.U+a.V≤a.A+p
     ·have T:=dN h1 (q6 I M N F K S);exact q2 I T
     ·by_cases T:a.A≤0
      ·have W:=dO h1 (q7 I M N O E S T)
       by_cases X:2*b.A+p≤b.V
       ·by_cases Y:2*b.A+p≤b.Q
        ·by_cases Z:b.V≤b.A+p
         ·have z0:=dK h2 (q9 I E H T Y W F X Z);exact q2 I z0
         ·have z0:=dL h2 (q8 I F H E T Y W Z)
          by_cases z1:c.V≤c.A+p
          ·have z2:=dK h3 (q7 I E H T z0 F z1);exact q2 I z2
          ·have z2:=dL h3 (q7 I F H E T z0 z1);have z3:=dL h4 (q8 I F H E T z2 W z0);have z4:=dL h5 (q8 I F H E T z3 z0 z2);exact q3 H O z4
        ·by_cases Z:b.V≤b.A+p
         ·have z0:=dQ h2 (q9 I E H T Y W F X Z);exact q2 I z0
         ·have z0:=dR h2 (q7 I E H T Y W Z);have z1:=dK h3 (q8 I E H T z0 O W F);exact q2 I z1
       ·by_cases Y:2*b.A+p≤b.Q
        ·have Z:=eh h2 (q9 I F H E T Y O W X);exact q2 I Z
        ·have Z:=ek h2 (q8 I E H T Y O W X);exact q2 I Z
      ·have W:=dP h1 (q6 I M N O K T)
       by_cases X:2*b.A+p≤b.V
       ·by_cases Y:2*b.A+p≤b.Q
        ·have Z:=dM h2 (q6 I H W Y X T);have z0:=dM h3 (q4 I Z H T);have z1:=dM h4 (q4 I z0 H T);have z2:=dM h5 (q4 I z1 H T);exact q2 O z2
        ·have Z:=dS h2 (q6 I H W Y X T);have z0:=dM h3 (q5 I H Z W T);exact q4 H I Z z0
       ·by_cases Y:b.V≤0
        ·by_cases Z:2*b.A+p≤b.Q
         ·have z0:=ei h2 (q6 I H W Z T Y);exact q2 I z0
         ·have z0:=el h2 (q6 I H W Z T Y);exact q2 I z0
        ·exact ck p 1 9 5 h2 (q1 H) (kc5 I H T X Y)
   ·by_cases O:2*a.A+p≤a.Q+a.U
    ·by_cases S:2*a.A+p≤a.U
     ·by_cases T:a.V≤a.A+p
      ·have W:=dQ h1 (q7 I M N S F K T);exact q2 I W
      ·by_cases W:a.A≤0
       ·have X:=dR h1 (q6 I M N S T W)
        by_cases Y:2*b.A+p≤b.U
        ·have Z:=dK h2 (q7 I E H W X Y F);exact q2 I Z
        ·have Z:=dN h2 (q7 I E H W X F Y);exact q2 I Z
       ·have X:=dS h1 (q6 I M N S K W)
        by_cases Y:2*b.A+p≤b.U
        ·have Z:=dM h2 (q5 I H X Y W);exact q4 H I X Z
        ·have Z:=dP h2 (q5 I H X Y W);exact q4 H I X Z
     ·have T:=dT h1 (q7 I M N O S K E);exact ck p 1 9 5 h2 (q1 H) (kc7 I E H N O S T)
    ·by_cases S:a.Q+a.U+a.V≤a.A+p
     ·have T:=dU h1 (q5 I M F K S);exact q2 I T
     ·by_cases T:a.A≤0
      ·have W:=dV h1 (q6 I M O E S T)
       by_cases X:2*b.A+p≤b.Q
       ·have Y:=dN h2 (q7 I E H T X N W);exact q2 I Y
       ·have Y:=dU h2 (q7 I E H T N W X);exact q2 I Y
      ·have W:=dW h1 (q5 I M O K T)
       by_cases X:2*b.A+p≤b.V
       ·by_cases Y:2*b.A+p≤b.Q
        ·have Z:=dP h2 (q7 I H W Y F X T);exact q4 H I W Z
        ·have Z:=dW h2 (q6 I H W X Y T);exact q4 H I W Z
       ·exact ck p 1 9 5 h2 (q1 H) (kc6 I H T X N W)
  ·by_cases N:2*a.A+p≤a.R+a.Q
   ·by_cases O:2*a.A+p≤a.Q
    ·by_cases S:2*a.A+p≤a.U
     ·have _0:=dX h1 (q6 I M O S K E);exact h4x0 _c hne _0
     ·have _0:=dY h1 (q6 I M O S K E);exact h4x1 _c hne _0
    ·by_cases S:2*a.A+p≤a.Q+a.U
     ·by_cases T:2*a.A+p≤a.U
      ·have W:=dZ h1 (q7 I M N O T K E)
       by_cases X:2*b.A+p≤b.R
       ·by_cases Y:2*b.A+p≤b.U
        ·have Z:=dM h2 (q7 I X H W Y E M);exact q4 H I W Z
        ·have Z:=dP h2 (q7 I X H W Y E M);exact q4 H I W Z
       ·by_cases Y:2*b.A+p≤b.U
        ·have Z:=dX h2 (q6 I X H W Y E);exact q4 H I W Z
        ·have Z:=dY h2 (q6 I X H W Y E);exact q4 H I W Z
      ·have W:=ea h1 (q8 I M N O S T K E);exact ck p 1 9 5 h2 (q1 H) (kc7 I E H M T W O)
     ·have T:=eb h1 (q6 I M N S K E);exact ck p 1 9 5 h2 (q1 H) (kc7 I E H M N T O)
   ·by_cases O:2*a.A+p≤a.R+a.Q+a.U
    ·by_cases S:2*a.A+p≤a.Q+a.U
     ·by_cases T:2*a.A+p≤a.U
      ·have W:=ec h1 (q6 I N T K E M);exact ck p 1 9 5 h2 (q1 H) (kc6 I E H M N W)
      ·have W:=ed h1 (q6 I N S T K E);exact ck p 1 9 5 h2 (q1 H) (kc7 I E H N S T W)
     ·have T:=ee h1 (q7 I N O S K E M);exact ck p 1 9 5 h2 (q1 H) (kc5 I E H M T)
    ·have S:=ef h1 (q5 I O K E M)
     by_cases T:2*b.A+p≤b.V
     ·by_cases W:2*b.A+p≤b.R
      ·have X:=dW h2 (q8 I W F H S T E M);exact q4 H I S X
      ·have X:=ef h2 (q6 I H S T W E);exact q4 H I S X
     ·exact ck p 1 9 5 h2 (q1 H) (kc5 I E O S T)
 ·by_cases M:a.V≤0
  ·by_cases N:2*a.A+p≤a.U+a.V
   ·by_cases O:2*a.A+p≤a.R
    ·by_cases S:2*a.A+p≤a.Q
     ·by_cases T:a.U+a.V≤a.A+p
      ·have W:=eg h1 (q8 I O S F N T E K);exact q2 I W
      ·by_cases W:a.A+a.V≤0
       ·have X:=eh h1 (q6 I F O S T W);exact q2 I X
       ·have X:=ei h1 (q6 I O S M N W);exact q2 I X
     ·by_cases T:a.Q+a.U+a.V≤a.A+p
      ·have W:=ej h1 (q7 I O F N T E K);exact q2 I W
      ·by_cases W:a.A+a.V≤0
       ·have X:=ek h1 (q6 I O S E T W);exact q2 I X
       ·have X:=el h1 (q6 I O S M N W);exact q2 I X
    ·by_cases S:2*a.A+p≤a.R+a.Q
     ·by_cases T:2*a.A+p≤a.Q
      ·have W:=em h1 (q6 I O T M N E);exact q2 I W
      ·have W:=en h1 (q7 I O S T M N E);exact q2 I W
     ·have T:=eo h1 (q6 I S M N E O);exact q2 I T
   ·by_cases O:a.U+a.V≤0
    ·by_cases S:2*a.A+p≤a.Q+a.U+a.V
     ·by_cases T:2*a.A+p≤a.R
      ·by_cases W:a.Q+a.U+a.V≤a.A+p
       ·have X:=ep h1 (q7 I T F S W E N);exact q2 I X
       ·by_cases X:a.A+a.U+a.V≤0
        ·have Y:=er h1 (q5 I F T W X);exact q2 I Y
        ·have Y:=es h1 (q6 I T O S X M);exact q2 I Y
      ·have W:=et h1 (q6 I T O S E M);exact q2 I W
     ·by_cases T:a.Q+a.U+a.V≤0
      ·by_cases W:2*a.A+p≤a.R+a.Q+a.U+a.V
       ·by_cases X:a.R+a.Q+a.U+a.V≤a.A+p
        ·have Y:=eu h1 (q4 I X E W);exact q2 I Y
        ·by_cases Y:a.A+a.Q+a.U+a.V≤0
         ·have Z:=ev h1 (q4 I F X Y);exact q2 I Z
         ·have Z:=ew h1 (q6 I T W Y O M);exact q2 I Z
       ·exact ck p 1 9 8 h1 (q1 H) (kc3 I E W)
      ·exact ck p 1 9 7 h1 (q1 H) (kc4 I E S T)
    ·exact ck p 1 9 6 h1 (q1 H) (kc4 I E N O)
  ·exact ck p 1 9 5 h1 (q1 H) (kc4 I E K M)
set_option maxHeartbeats 0 in
lemma h4_sub2_t_t_t{p:ℕ}{a b c g k:CVec}(_c:CycH4_2 p a b c g k)(_n5:No5All a b c g k)(hne14:k≠b)(hc0:1≤a.C)(hc1:1≤a.K)(hc2:2*a.A+p≤a.V):False:=by
 have ⟨⟨E,F,h1,h2,h3,h4,h5,H⟩,I,_,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases K:2*a.A+p≤a.R
 ·by_cases M:2*a.A+p≤a.Q
  ·by_cases N:2*a.A+p≤a.U
   ·by_cases O:a.V≤a.A+p
    ·have S:=fo h1 (q8 I hc0 K M N F hc2 O)
     by_cases T:b.V≤b.A+p
     ·have W:=fo h2 (q7 I F hc2 S T H O)
      by_cases X:c.V≤c.A+p
      ·have Y:=fo h3 (q8 I F S W H X hc2 O);have Z:=fo h4 (q9 I F H W Y S T hc2 O);have:=fo h5 (q9 I F H Y Z W X hc2 O);have:=fo h1 (q8 I hc0 K M N F hc2 O);exact hne14 (ext0 (q10 H I hc2 O S T W Y Z X))
      ·have Y:=fp h3 (q8 I F S W H X hc2 O);exact q3 I X Y
     ·have W:=fp h2 (q7 I F hc2 S H T O);exact q3 I T W
    ·by_cases S:a.A≤0
     ·have T:=fp h1 (q8 I hc0 K F M N O S);exact q3 I O T
     ·have T:=fq h1 (q7 I hc0 K M N hc2 S);have W:=fq h2 (q5 I F T H S);have X:=fq h3 (q5 I F H W S);have Y:=fq h4 (q5 I F H X S);have:=fq h5 (q5 I F H Y S);have:=fq h1 (q7 I hc0 K M N hc2 S);exact hne14 (ext0 (q6 H I T Y W X))
   ·by_cases O:a.U+a.V≤a.A+p
    ·have S:=fr h1 (q7 I hc0 K M F hc2 O)
     by_cases T:2*b.A+p≤b.V
     ·by_cases W:b.V≤b.A+p
      ·have X:=iX h2 (q9 S F hc2 I H E O T W)
       by_cases Y:2*c.A+p≤c.V
       ·by_cases Z:c.R+c.V≤c.A+p
        ·have z0:=f9 h3 (q9 F H T X I S E Y Z);have z1:=fp h4 (q10 I F H Y z0 hc2 S X E O);exact q7 E H I S X z0 z1
        ·have z0:=fa h3 (q8 F H T X I S E Z);exact q3 I Z z0
       ·have Z:=fj h3 (q10 F H T X I S E hc2 O Y);have z0:=iY h4 (q9 Z hc2 S X F H I E O);exact q7 E H I S X Z z0
      ·have X:=iY h2 (q8 S F hc2 I H E O W);exact q3 I W X
     ·have W:=jf h2 (q8 S F hc2 I H E O T)
      by_cases X:2*c.A+p≤c.V
      ·by_cases Y:c.R+c.V≤c.A+p
       ·have Z:=iF h3 (q10 W F hc2 S I E H X Y O);have z0:=f9 h4 (q9 F H X Z I E hc2 S W);have z1:=fs h5 (q10 I H S W Z z0 E O T hc2);exact q2 N z1
       ·have Z:=iG h3 (q9 W F hc2 S I E H Y O);exact q3 I Y Z
      ·have Y:=iN h3 (q9 W F hc2 S I E H O X);have Z:=iF h4 (q7 Y hc2 S W I H O);have z0:=fb h5 (q11 H I S W Y Z F E O T X);exact q2 hc0 z0
    ·by_cases S:a.A≤0
     ·have T:=fs h1 (q8 I hc0 K M N E O S);exact q6 E H I N O T
     ·have T:=ft h1 (q7 I hc0 K M N hc2 S)
      by_cases W:1≤b.C
      ·by_cases X:2*b.A+p≤b.V
       ·by_cases Y:2*b.A+p≤b.Q
        ·have Z:=fq h2 (q7 I W H T Y X S);have z0:=fq h3 (q5 I F H Z S);have z1:=fq h4 (q5 I F H z0 S);have z2:=fq h5 (q5 I F H z1 S);exact q3 H N z2
        ·have Z:=fu h2 (q7 I W H T Y X S);have z0:=fq h3 (q6 I F H Z T S);have z1:=fq h4 (q5 I F H z0 S);have z2:=fq h5 (q5 I F H z1 S);exact q3 H N z2
       ·exact ck p 2 8 5 h2 (q1 H) (kc7 I W F T H S X)
      ·by_cases X:2*b.A+p≤b.V
       ·by_cases Y:2*b.A+p≤1+b.Q
        ·have Z:=iZ h2 (q9 I W N T F H Y X S)
         by_cases z0:2*c.A+p≤c.V
         ·have z1:=fx h3 (q6 I Z H T z0 S);have z2:=fx h4 (q7 I z1 H T Z N S);exact q5 H I Z z1 z2
         ·exact ck p 2 8 5 h3 (q1 H) (kc6 I Z H T S z0)
        ·have Z:=j1 h2 (q8 I W N T H Y X S);exact ck p 2 8 5 h3 (q1 H) (kc5 I Z S T H)
       ·by_cases Y:b.V≤0
        ·by_cases Z:2*b.A+p≤1+b.Q
         ·have z0:=jg h2 (q9 I W N T F H Z S Y)
          by_cases z1:2*c.A+p≤c.V
          ·by_cases z2:2*c.A+p≤1+c.Q
           ·have z3:=iZ h3 (q7 z0 H T I z2 z1 S);exact ck p 2 7 5 h4 (q1 H) (kc5 I z3 H z0 S)
           ·have z3:=j1 h3 (q7 z0 H T I z2 z1 S);exact ck p 2 8 5 h4 (q1 H) (kc6 I z3 H z0 z2 S)
          ·exact ck p 3 8 5 h3 (q1 H) (kc6 z0 H T I S z1)
         ·have z0:=jh h2 (q8 I W N T H Z S Y);exact ck p 3 8 5 h3 (q1 H) (kc5 z0 H T I S)
        ·exact ck p 3 8 5 h2 (q1 H) (kc9 I W N T F H S X Y)
  ·by_cases N:2*a.A+p≤a.Q+a.U
   ·by_cases O:2*a.A+p≤a.U
    ·have S:=fu h1 (q7 I hc0 K M O hc2 E)
     by_cases T:2*b.A+p≤b.U
     ·have W:=fq h2 (q8 I F S H T E hc0 M);have X:=fq h3 (q7 I F H W E hc0 M);have Y:=fq h4 (q7 I F H X E hc0 M);have Z:=fq h5 (q7 I F H Y E hc0 M);exact q3 H M Z
     ·have W:=ft h2 (q8 I F S H T E hc0 M)
      by_cases X:2*c.A+p≤c.V
      ·have Y:=fu h3 (q9 I hc0 S W H T X E M);have Z:=fq h4 (q8 I F H Y W E hc0 M);have z0:=fq h5 (q7 I F H Z E hc0 M);exact q3 H M z0
      ·exact ck p 2 8 5 h3 (q1 H) (kc9 I hc0 S W F H E M X)
    ·have S:=fv h1 (q8 I hc0 K M N O hc2 E);exact ck p 2 8 5 h2 (q1 H) (kc8 I M S F E H hc0 O)
   ·have O:=fw h1 (q7 I hc0 K N hc2 E M)
    by_cases S:1≤b.C
    ·exact ck p 2 8 5 h2 (q1 H) (kc9 I S F O E H hc0 N M)
    ·exact ck p 3 8 5 h2 (q1 H) (kc8 I S hc0 O F E H M)
 ·by_cases M:2*a.A+p≤a.R+a.Q
  ·by_cases N:2*a.A+p≤a.Q
   ·by_cases O:2*a.A+p≤a.U
    ·have S:=fx h1 (q8 I hc0 hc1 K N O hc2 E)
     by_cases T:2*b.A+p≤b.U
     ·have W:=fx h2 (q5 I S hc1 H T)
      by_cases X:2*c.A+p≤c.U
      ·have Y:=fx h3 (q6 I W hc1 S H X);exact q5 H I S W Y
      ·have Y:=fy h3 (q6 I W hc1 S H X);exact q5 H I S W Y
     ·have W:=fy h2 (q5 I S hc1 H T)
      by_cases X:2*c.A+p≤c.U
      ·have Y:=fx h3 (q6 I hc1 S W H X);have Z:=fy h4 (q6 I Y hc1 S W H);have z0:=fx h5 (q7 I hc1 S W Y Z H);exact q5 H I S W z0
      ·have Y:=fy h3 (q6 I hc1 S W H X);exact q5 H I S W Y
    ·have S:=fy h1 (q8 I hc0 hc1 K N O hc2 E)
     by_cases T:1≤b.C
     ·by_cases W:2*b.A+p≤b.V
      ·by_cases X:2*b.A+p≤b.Q
       ·by_cases Y:2*b.A+p≤b.U
        ·have Z:=fx h2 (q8 I T hc1 S H X Y W);have z0:=fy h3 (q5 I Z hc1 S H);have z1:=fx h4 (q6 I hc1 S Z z0 H);have z2:=fy h5 (q7 I z1 hc1 S Z z0 H);exact q4 H S Y z2
        ·have Z:=fy h2 (q8 I T hc1 S H X Y W);have z0:=fy h3 (q5 I S Z hc1 H);have z1:=fy h4 (q6 I Z z0 hc1 S H);have z2:=fy h5 (q7 I z0 z1 hc1 S Z H);have:=fy h1 (q8 I hc0 hc1 K N O hc2 S);exact hne14 (ext0 (q7 H I S z1 z2 Z z0))
       ·have Y:=fz h2 (q6 I T H S X W);have Z:=fy h3 (q6 I F H Y hc1 S);have z0:=fx h4 (q6 I H hc1 S Y Z);have z1:=fy h5 (q7 I z0 hc1 S Y Z H);exact q4 H S X z1
      ·exact ck p 2 8 5 h2 (q1 H) (kc6 I T hc1 S H W)
     ·by_cases W:2*b.A+p≤b.V
      ·by_cases X:2*b.A+p≤1+b.Q
       ·have Y:=iZ h2 (q7 I T S hc1 H X W);exact ck p 2 7 5 h3 (q1 H) (kc5 I Y H S T)
       ·have Y:=j1 h2 (q6 I T S H X W);exact ck p 2 8 5 h3 (q1 H) (kc7 I Y H S X hc1 K)
      ·by_cases X:b.V≤0
       ·by_cases Y:2*b.A+p≤1+b.Q
        ·have Z:=jg h2 (q7 I T S hc1 H Y X);exact ck p 3 7 5 h3 (q1 H) (kc4 Z S H I)
        ·have Z:=jh h2 (q6 I T S H Y X);exact ck p 3 8 5 h3 (q1 H) (kc7 Z H S I Y hc1 K)
       ·exact ck p 3 8 5 h2 (q1 H) (kc7 I T S hc1 H W X)
   ·by_cases O:2*a.A+p≤a.Q+a.U
    ·by_cases S:2*a.A+p≤a.U
     ·have T:=fz h1 (q9 I hc0 K M N S hc2 E hc1)
      by_cases W:2*b.A+p≤b.U
      ·have X:=fx h2 (q8 I F T hc1 H K W E)
       by_cases Y:2*c.A+p≤c.U
       ·have Z:=fx h3 (q6 I X hc1 T H Y);exact q5 H I T X Z
       ·have Z:=fy h3 (q6 I X hc1 T H Y);exact q5 H I T X Z
      ·have X:=fy h2 (q8 I F T hc1 H K W E)
       by_cases Y:1≤c.C
       ·by_cases Z:2*c.A+p≤c.V
        ·by_cases z0:2*c.A+p≤c.U
         ·have z1:=fx h3 (q8 I Y hc1 T X H Z z0);have z2:=fy h4 (q6 I z1 hc1 T X H);have z3:=fx h5 (q7 I hc1 T X z1 z2 H);exact q3 H N z3
         ·have z1:=fy h3 (q8 I Y hc1 T X H Z z0);exact q5 H I T X z1
        ·exact ck p 2 8 5 h3 (q1 H) (kc7 I Y hc1 T X H Z)
       ·exact ck p 3 8 5 h3 (q1 H) (kc6 I Y X hc1 T H)
     ·have T:=fA h1 (q10 I hc0 K M N O S hc2 E hc1);exact ck p 2 8 5 h2 (q1 H) (kc8 I N T hc1 E H K S)
    ·have S:=fB h1 (q8 I hc0 K M O hc2 E hc1)
     by_cases T:1≤b.C
     ·exact ck p 2 8 5 h2 (q1 H) (kc9 I T hc1 S E H hc0 O N)
     ·exact ck p 3 8 5 h2 (q1 H) (kc9 I T hc0 S hc1 E H K N)
  ·by_cases N:2*a.A+p≤a.R+a.Q+a.U
   ·by_cases O:2*a.A+p≤a.Q+a.U
    ·by_cases S:2*a.A+p≤a.U
     ·have T:=fC h1 (q7 I hc0 hc1 M S hc2 E);exact ck p 2 8 5 h2 (q1 H) (kc8 I F T hc1 E H hc0 M)
     ·have T:=fD h1 (q8 I hc0 hc1 M O S hc2 E);exact ck p 2 8 5 h2 (q1 H) (kc8 I M T hc1 E H hc0 S)
    ·have S:=fE h1 (q8 I hc0 M N O hc2 E hc1);exact ck p 2 8 5 h2 (q1 H) (kc8 I M S hc1 E H hc0 K)
   ·have O:=fF h1 (q7 I hc0 hc1 N hc2 E M)
    by_cases S:1≤b.C
    ·exact ck p 2 8 5 h2 (q1 H) (kc8 I S hc1 O E H hc0 M)
    ·exact ck p 3 8 5 h2 (q1 H) (kc8 I S hc0 O hc1 E H M)
set_option maxHeartbeats 0 in
lemma h4_sub2_t_t_f{p:ℕ}{a b c g k:CVec}(_c:CycH4_2 p a b c g k)(_n5:No5All a b c g k)(hne14:k≠b)(hc0:1≤a.C)(hc1:1≤a.K)(hc2:¬(2*a.A+p≤a.V)):False:=by
 have ⟨⟨E,F,h1,h2,h3,h4,h5,H⟩,I,_,_,_,_,_⟩:=_c;have ⟨_,nb,nc,_,_⟩:=_n5
 by_cases K:a.V≤0
 ·by_cases M:2*a.A+p≤a.U+a.V
  ·by_cases N:2*a.A+p≤a.R
   ·by_cases O:2*a.A+p≤a.Q
    ·by_cases S:a.U+a.V≤a.A+p
     ·have T:=fG h1 (q9 I hc0 N O F M S E hc2)
      by_cases W:2*b.A+p≤b.Q
      ·by_cases X:b.V≤b.A+p
       ·have Y:=lh h2 (q9 T F M I H W E S X)
        by_cases Z:c.R+c.V≤c.A+p
        ·have z0:=iF h3 (q9 Y F M T I E H Z S);have z1:=f9 h4 (q8 F H Y z0 I E M T);have z2:=fs h5 (q10 I H T Y z0 z1 E X M S);exact q4 E hc0 hc2 z2
        ·have z0:=iG h3 (q9 Y F M T I E H Z S);exact q3 I Z z0
       ·have Y:=li h2 (q9 T F M I H W X E S);exact q3 I X Y
      ·by_cases X:b.V≤b.A+p
       ·have Y:=lm h2 (q9 T F M I H W E S X);have Z:=iF h3 (q8 Y F M T I E H S);have z0:=fb h4 (q9 F H Y Z I E T W X);have z1:=iX h5 (q12 z0 H I T Y Z F E M S W X);exact q5 E I hc1 S z1
       ·have Y:=ln h2 (q9 T F M I H W X E S);exact q3 I X Y
     ·by_cases T:a.A+a.V≤0
      ·have W:=fH h1 (q7 I hc0 N F O S T)
       by_cases X:b.V≤b.A+p
       ·have Y:=iX h2 (q8 W S F I H E T X)
        by_cases Z:2*c.A+p≤c.V
        ·by_cases z0:c.R+c.V≤c.A+p
         ·have z1:=f9 h3 (q8 F W Y H I E Z z0);have z2:=fp h4 (q10 I F H Z z1 S W Y E T);exact q7 E H I W Y z1 z2
         ·have z1:=fa h3 (q7 F W Y H I E z0);exact q3 I z0 z1
        ·have z0:=fj h3 (q9 F W Y H I E S T Z);have z1:=iY h4 (q9 z0 S W Y F H I E T);exact q7 E H I W Y z0 z1
       ·have Y:=iY h2 (q8 W S F I H E T X);exact q3 I X Y
      ·have W:=fI h1 (q7 I hc0 N O K M T)
       by_cases X:1≤b.D
       ·by_cases Y:2*b.A+p≤1+b.Q
        ·have Z:=iZ h2 (q8 W X F I H Y K T)
         by_cases z0:2*c.A+p≤c.V
         ·have z1:=fx h3 (q7 I Z H W z0 K T);have z2:=fx h4 (q8 I z1 H W Z X K T);exact q5 H I Z z1 z2
         ·exact ck p 2 8 5 h3 (q1 H) (kc7 I Z H W K T z0)
        ·have Z:=j1 h2 (q7 W X I H Y K T);exact ck p 2 8 5 h3 (q1 H) (kc6 I Z K T W H)
       ·by_cases Y:2*b.A+p≤b.Q
        ·have Z:=lj h2 (q8 W X F I H Y K T);have z0:=fx h3 (q6 I H K T Z W);have z1:=fx h4 (q7 I z0 H W Z K T);have z2:=fy h5 (q9 I z1 H Z z0 W X K T);exact q3 hc0 K z2
        ·have Z:=lo h2 (q8 W X F I H Y K T)
         by_cases z0:2*c.A+p≤c.U
         ·have z1:=fx h3 (q7 I Z H W z0 K T);have z2:=fy h4 (q7 I z1 W Z H K T);have z3:=fx h5 (q7 I H Z z1 z2 K T);exact q3 H hc2 z3
         ·have z1:=fy h3 (q7 I Z H W z0 K T);exact ck p 2 8 5 h4 (q1 H) (kc7 I H W Z z1 K T)
    ·have _0:=fJ h1 (q7 I hc0 N O K M E);exact h4x2 _c _n5 hne14 _0
   ·by_cases O:2*a.A+p≤a.R+a.Q
    ·by_cases S:2*a.A+p≤a.Q
     ·have T:=fK h1 (q8 I hc0 hc1 N S K M E)
      by_cases W:1≤b.D
      ·by_cases X:2*b.A+p≤1+b.Q
       ·by_cases Y:2*b.A+p≤b.U
        ·have Z:=iZ h2 (q9 T W hc1 I H X Y E N);exact ck p 2 7 5 h3 (q1 H) (kc4 I Z T H)
        ·have Z:=j0 h2 (q8 T W hc1 I H X Y E);exact ck p 2 7 5 h3 (q1 H) (kc8 I Z T E H hc1 W Y)
       ·by_cases Y:2*b.A+p≤b.U
        ·have Z:=j1 h2 (q8 T W I H X Y E N);exact ck p 2 8 5 h3 (q1 H) (kc8 I Z H T X E N hc1)
        ·have Z:=j2 h2 (q8 T W I H X Y E N);exact ck p 2 8 5 h3 (q1 H) (kc9 I Z H T X E N Y W)
      ·by_cases X:2*b.A+p≤1+b.U
       ·have Y:=lo h2 (q9 T W F I H hc1 X E N)
        by_cases Z:1≤c.K
        ·have z0:=fy h3 (q5 I Y Z H T);exact ck p 3 8 5 h4 (q1 H) (kc7 I N T Y z0 Z H)
        ·have z0:=fe h3 (q6 Y I H Z N T);exact ck p 3 8 5 h4 (q1 H) (kc5 I T Y z0 H)
       ·have Y:=lp h2 (q8 T W F I H hc1 X E)
        by_cases Z:1≤c.K
        ·exact ck p 2 8 5 h3 (q1 H) (kc8 I T Y Z E H hc1 X)
        ·exact ck p 2 7 5 h3 (q1 H) (kc8 I T Y Z E H hc1 X)
     ·have T:=fL h1 (q9 I hc0 N O S K M E hc1)
      by_cases W:1≤b.D
      ·by_cases X:2*b.A+p≤1+b.Q
       ·by_cases Y:2*b.A+p≤b.U
        ·have Z:=iZ h2 (q9 T W hc1 I H X Y E N);exact ck p 2 7 5 h3 (q1 H) (kc4 I Z T H)
        ·have Z:=j0 h2 (q9 T W hc1 I H X Y E N)
         by_cases z0:c.V≤0
         ·have z1:=fk h3 (q5 Z I H T z0);have z2:=lp h4 (q5 H I T Z z1);exact q6 H I T Z z1 z2
         ·exact ck p 2 7 5 h3 (q1 H) (kc5 I Z T H z0)
       ·by_cases Y:2*b.A+p≤b.Q+b.U
        ·by_cases Z:2*b.A+p≤b.U
         ·have z0:=j1 h2 (q8 T W I H X Z E N);exact ck p 2 8 5 h3 (q1 H) (kc8 I z0 T X E H N hc1)
         ·have z0:=j2 h2 (q9 T W I H X Y Z E N);exact ck p 2 8 5 h3 (q1 H) (kc8 I z0 T X E H N Z)
        ·have Z:=j3 h2 (q8 T W I H Y E N X);exact ck p 2 8 5 h3 (q1 H) (kc7 I Z T X E H N)
      ·by_cases X:2*b.A+p≤1+b.Q+b.U
       ·have Y:=lp h2 (q10 T W hc0 I H hc1 X N S E)
        by_cases Z:1≤c.C
        ·exact ck p 2 8 5 h3 (q1 H) (kc9 I Z S T W Y E H N)
        ·exact ck p 3 7 5 h3 (q1 H) (kc10 I Z H N S T W Y E hc1)
       ·have Y:=lq h2 (q7 T W hc0 I H X E)
        by_cases Z:1≤c.C
        ·exact ck p 2 8 5 h3 (q1 H) (kc9 I Z X Y E H hc0 T N)
        ·exact ck p 3 8 5 h3 (q1 H) (kc9 I Z N T Y X E H hc0)
    ·have S:=fM h1 (q7 I hc0 hc1 O K M E)
     by_cases T:1≤b.D
     ·exact ck p 3 8 5 h2 (q1 H) (kc8 S T I hc1 E H hc0 O)
     ·exact ck p 4 8 5 h2 (q1 H) (kc8 S T hc0 I hc1 E H O)
  ·by_cases N:a.U+a.V≤0
   ·by_cases O:2*a.A+p≤a.Q+a.U+a.V
    ·by_cases S:2*a.A+p≤a.R
     ·by_cases T:a.Q+a.U+a.V≤a.A+p
      ·have W:=fN h1 (q6 I hc0 S T E O)
       have:=nb.1 (q1 W)
       by_cases X:2*b.A+p≤b.Q
       ·have Y:=mh h2 (q7 W hc0 F I H X T)
        by_cases Z:c.R+c.V≤c.A+p
        ·have z0:=l0 h3 (q9 Y hc0 W H I E O T Z);have z1:=iz h4 (q7 hc0 W Y z0 H I E);have z2:=fi h5 (q8 z1 F H I E Y Z z0);exact q2 hc0 z2
        ·have z0:=l1 h3 (q7 Y hc0 W H I E Z);exact q3 I Z z0
       ·have Y:=mj h2 (q7 W hc0 I H E T X)
        have Z:=nc.1 (q1 Y)
        exact q4 hc0 W Y Z
      ·by_cases W:a.A+a.U+a.V≤0
       ·have X:=fO h1 (q6 I hc0 S F T W)
        have Y:=nb.1 (q1 X)
        exact q3 T X Y
       ·have X:=fP h1 (q7 I hc0 S N O W K)
        have Y:=nb.1 (q1 X)
        exact ck p 6 8 5 h2 (q1 H) (kc7 X Y F I H N W)
     ·have T:=fQ h1 (q8 I hc0 hc1 S N O E K)
      have W:=nb.1 (q1 T)
      exact ck p 6 8 5 h2 (q1 H) (kc7 T W hc1 I E H S)
    ·exact ck p 2 8 7 h1 (q1 H) (kc5 I hc0 hc1 E O)
   ·exact ck p 2 8 6 h1 (q1 H) (kc6 I hc0 hc1 E M N)
 ·exact ck p 2 8 5 h1 (q1 H) (kc6 I hc0 hc1 E hc2 K)
set_option maxHeartbeats 0 in
lemma h4_sub2_t_f_t{p:ℕ}{a b c g k:CVec}(_c:CycH4_2 p a b c g k)(_n5:No5All a b c g k)(hne14:k≠b)(hc0:1≤a.C)(hc1:¬(1≤a.K))(hc2:1≤a.I):False:=by
 have ⟨⟨E,F,h1,h2,h3,h4,h5,H⟩,I,_,_,_,_,_⟩:=_c;have ⟨_,nb,nc,_,_⟩:=_n5
 by_cases K:2*a.A+p≤a.V
 ·by_cases M:2*a.A+p≤1+a.R
  ·by_cases N:2*a.A+p≤a.R+a.U
   ·by_cases O:a.R+a.V≤a.A+p
    ·have S:=f9 h1 (q9 hc0 hc2 I hc1 F M N K O)
     by_cases T:2*b.A+p≤b.U
     ·have W:=fp h2 (q8 I F K S H T hc1 O);exact q4 I hc1 S W
     ·have W:=fs h2 (q8 I F K S T hc1 H O);exact q4 I hc1 S W
    ·have S:=fa h1 (q8 hc0 hc2 I hc1 F M N O);exact q3 I O S
   ·by_cases O:a.R+a.U+a.V≤a.A+p
    ·have S:=fb h1 (q8 hc0 hc2 I hc1 F M K O)
     by_cases T:b.V≤b.A+p
     ·have W:=iX h2 (q8 S F K I H hc1 M T);have X:=fi h3 (q6 S W H I E O);have Y:=ln h4 (q8 X F H I E W hc1 M);exact q5 E I W X Y
     ·have W:=iY h2 (q8 S F K I H hc1 M T);exact q3 I T W
    ·have S:=fc h1 (q8 hc0 hc2 I hc1 F M O N);exact q3 I O S
  ·by_cases N:1+2*a.A+p≤a.R+a.Q
   ·by_cases O:2*a.A+p≤a.R+a.U
    ·have S:=fd h1 (q9 hc0 hc2 I N hc1 O K E M)
     by_cases T:2*b.A+p≤b.U
     ·have W:=fx h2 (q7 I S H M hc1 T E);exact q5 H I hc1 S W
     ·have W:=fy h2 (q7 I S H M hc1 T E);exact q5 H I hc1 S W
    ·have S:=fe h1 (q9 hc0 hc2 I N hc1 O K E M)
     by_cases T:1≤b.C
     ·by_cases W:2*b.A+p≤b.V
      ·have X:=fy h2 (q8 I T S H M hc1 W E);exact ck p 2 8 5 h3 (q1 H) (kc5 I H hc1 S X)
      ·exact ck p 2 8 5 h2 (q1 H) (kc5 I T S E W)
     ·by_cases W:2*b.A+p≤b.V
      ·have X:=iZ h2 (q9 I T O S H hc1 W E M);exact ck p 2 7 5 h3 (q1 H) (kc4 I X H S)
      ·exact ck p 3 8 5 h2 (q1 H) (kc8 I T O S E H M W)
   ·by_cases O:2*a.A+p≤a.R+a.Q+a.U
    ·by_cases S:2*a.A+p≤a.R+a.U
     ·have T:=ff h1 (q9 hc0 hc2 I N hc1 S K E M)
      by_cases W:2*b.A+p≤b.V
      ·by_cases X:2*b.A+p≤b.U
       ·have Y:=fx h2 (q8 I T H M hc1 X W E)
        by_cases Z:2*c.A+p≤c.U
        ·have z0:=fx h3 (q5 I Y T H Z)
         by_cases z1:2*g.A+p≤g.U
         ·have z2:=fx h4 (q6 I z0 T Y H z1);exact q5 H I Y z0 z2
         ·have z2:=fy h4 (q6 I z0 T Y H z1);exact q5 H I Y z0 z2
        ·have z0:=fy h3 (q5 I Y T H Z);have z1:=fx h4 (q5 I T Y z0 H);have z2:=fy h5 (q6 I z1 T Y z0 H);exact q4 H hc0 N z2
       ·have Y:=fy h2 (q8 I T H M hc1 X W E)
        by_cases Z:2*c.A+p≤c.V
        ·have z0:=fy h3 (q6 I H hc1 T Y Z);have z1:=fy h4 (q5 I Y z0 T H);have z2:=fy h5 (q6 I z0 z1 T Y H);exact q4 H hc0 N z2
        ·exact ck p 2 8 5 h3 (q1 H) (kc6 I H hc1 T Y Z)
      ·exact ck p 2 8 5 h2 (q1 H) (kc4 I T E W)
     ·have T:=fg h1 (q10 hc0 hc2 I N O hc1 S K E M)
      by_cases W:1≤b.C
      ·by_cases X:b.V≤0
       ·have Y:=fM h2 (q7 I W T H X hc1 E);exact ck p 3 8 5 h3 (q1 H) (kc8 Y H I hc1 T X E W)
       ·exact ck p 2 8 5 h2 (q1 H) (kc9 I W T E H M N S X)
      ·have X:=jh h2 (q9 I W S T H N hc1 E M);exact ck p 3 7 5 h3 (q1 H) (kc9 X H I hc1 N T W E M)
    ·have S:=fh h1 (q7 hc0 hc2 I O hc1 K E)
     by_cases T:1≤b.C
     ·exact ck p 2 8 5 h2 (q1 H) (kc8 I T S E H hc0 hc2 O)
     ·exact ck p 3 8 5 h2 (q1 H) (kc8 I T hc0 S E H hc2 O)
 ·by_cases M:a.V≤0
  ·by_cases N:2*a.A+p≤a.U+a.V
   ·by_cases O:2*a.A+p≤1+a.R
    ·by_cases S:a.R+a.U+a.V≤a.A+p
     ·have T:=fi h1 (q10 hc0 hc2 I hc1 F O S E K N);have W:=ln h2 (q7 T F I H N hc1 O);exact q4 I N T W
     ·have T:=fj h1 (q8 hc0 hc2 I hc1 F O S K);have W:=iY h2 (q7 T S F I H hc1 O);exact q4 I hc1 T W
    ·by_cases S:1+2*a.A+p≤a.R+a.Q
     ·have T:=fk h1 (q9 hc0 hc2 I S hc1 M N E O)
      by_cases W:1≤b.D
      ·by_cases X:2*b.A+p≤b.U
       ·have Y:=iZ h2 (q8 T W I H hc1 X E O);exact q3 I T Y
       ·have Y:=j0 h2 (q8 T W I H hc1 X E O);exact q3 I T Y
      ·have X:=lp h2 (q7 T W I H hc1 O E);exact q5 H I hc1 T X
     ·have T:=fl h1 (q9 hc0 hc2 I S hc1 M N E O)
      by_cases W:1≤b.D
      ·by_cases X:2*b.A+p≤b.V
       ·by_cases Y:2*b.A+p≤b.U
        ·have Z:=j1 h2 (q9 T W I H X S Y E O);exact ck p 2 7 5 h3 (q1 H) (kc7 I Z hc1 T H E O)
        ·have Z:=j2 h2 (q9 T W I H X S hc1 Y E);exact ck p 2 7 5 h3 (q1 H) (kc9 I Z hc1 T H E S W Y)
       ·exact ck p 3 8 5 h2 (q1 H) (kc5 T W I E X)
      ·by_cases X:2*b.A+p≤b.V
       ·by_cases Y:2*b.A+p≤1+b.U
        ·have Z:=lr h2 (q9 T W I H S Y X E O);exact ck p 2 7 5 h3 (q1 H) (kc8 I H O Z hc1 T E S)
        ·have Z:=lt h2 (q9 T W I H S hc1 Y X E);exact ck p 2 7 5 h3 (q1 H) (kc10 I S T Z hc1 E H Y O W)
       ·exact ck p 4 8 5 h2 (q1 H) (kc5 T W I E X)
   ·by_cases O:a.U+a.V≤0
    ·by_cases S:2*a.A+p≤a.Q+a.U+a.V
     ·by_cases T:2*a.A+p≤1+a.R
      ·have W:=fi h1 (q8 hc0 hc2 I hc1 F T O K)
       by_cases X:b.Q+b.U+b.V≤b.A+p
       ·have Y:=ll h2 (q6 W I H X hc1 T)
        have Z:=nc.1 (q1 Y)
        exact q3 W Y Z
       ·have Y:=ln h2 (q7 W F I H X hc1 T);exact q4 I W X Y
      ·by_cases W:1+2*a.A+p≤a.R+a.Q
       ·have X:=fm h1 (q9 hc0 hc2 I W hc1 E T M O)
        by_cases Y:2*b.A+p≤b.V
        ·have Z:=lp h2 (q7 X I H hc1 T Y E);exact ck p 3 7 5 h3 (q1 H) (kc6 I X Z H T E)
        ·exact ck p 4 8 5 h2 (q1 H) (kc6 X I E H T Y)
       ·have X:=fn h1 (q8 hc0 hc2 I E S hc1 O W)
        have:=nb.1 (q1 X)
        exact ck p 6 8 5 h2 (q1 H) (kc6 X W I E H T)
     ·exact ck p 2 7 7 h1 (q1 H) (kc6 I hc0 hc1 hc2 E S)
    ·exact ck p 2 7 6 h1 (q1 H) (kc7 I hc0 hc1 hc2 E N O)
  ·exact ck p 2 7 5 h1 (q1 H) (kc7 I hc0 hc1 hc2 E K M)
set_option maxHeartbeats 0 in
lemma h4_sub2_t_f_f_t{p:ℕ}{a b c g k:CVec}(_c:CycH4_2 p a b c g k)(_n5:No5All a b c g k)(hne14:k≠b)(hc0:1≤a.C)(hc1:¬(1≤a.K))(hc2:¬(1≤a.I))(hc3:1≤a.H):False:=by
 have ⟨⟨E,F,h1,h2,h3,h4,h5,H⟩,I,_,_,_,_,_⟩:=_c;have ⟨_,_,nc,_,_⟩:=_n5
 by_cases K:2*a.A+p≤a.V
 ·by_cases M:2*a.A+p≤1+a.R
  ·by_cases N:1+2*a.A+p≤a.R+a.U
   ·by_cases O:a.R+a.V≤a.A+p
    ·have S:=eV h1 (q9 hc0 I hc1 hc2 hc3 F M N O)
     by_cases T:2*b.A+p≤b.U
     ·by_cases W:b.V≤b.A+p
      ·have X:=fo h2 (q9 I S E T hc0 W H K O);have Y:=fp h3 (q9 I hc0 S X F H E K O);exact q5 I K S X Y
      ·have X:=fp h2 (q9 I S F H E T W K O);exact q3 I W X
     ·by_cases W:b.U+b.V≤b.A+p
      ·have X:=fr h2 (q8 I S E hc0 W H K O);have Y:=iX h3 (q11 X hc0 S F H I hc1 M K O T);have Z:=fj h4 (q8 K S X Y H I E hc0);have z0:=iY h5 (q11 Z hc0 S X Y F H I hc1 M E);exact q4 F hc1 hc2 z0
      ·have X:=fs h2 (q10 I S E T H hc1 M W K O);exact q6 E H I T W X
    ·have S:=eW h1 (q9 hc0 I hc1 hc2 hc3 F M N O);exact q3 I O S
   ·by_cases O:a.R+a.V≤a.A+p
    ·have S:=eX h1 (q10 hc0 I hc1 hc2 hc3 F M N K O)
     by_cases T:2*b.A+p≤b.V
     ·by_cases W:b.V≤b.A+p
      ·have X:=fo h2 (q10 I K S E N F H T W O);have Y:=fo h3 (q8 I F H T X O S K);have Z:=fo h4 (q9 I F H X Y S W K O);have z0:=fo h5 (q9 I F H Y Z O S X K);exact q3 F hc1 z0
      ·have X:=fp h2 (q9 I K S F H E N W O);exact q3 I W X
     ·have W:=fG h2 (q8 I K S E hc0 H T O);have X:=lm h3 (q9 W hc0 S I H F E O T);have Y:=iF h4 (q10 X hc0 S W I E H F K O);have Z:=fb h5 (q10 F H X Y I E W O S T);exact q2 hc0 Z
    ·have S:=eY h1 (q9 hc0 I hc1 hc2 hc3 F M N O);exact q3 I O S
  ·by_cases N:2*a.A+p≤a.R+a.Q
   ·by_cases O:1+2*a.A+p≤a.R+a.U
    ·have S:=eZ h1 (q9 I hc1 hc2 hc3 N O K E M)
     by_cases T:2*b.A+p≤b.U
     ·have W:=fx h2 (q7 I S H M hc1 T E)
      by_cases X:2*c.A+p≤c.U
      ·have Y:=fx h3 (q5 I W S H X);exact q6 H I hc1 S W Y
      ·have Y:=fy h3 (q5 I W S H X);exact q6 H I hc1 S W Y
     ·have W:=fy h2 (q7 I S H M hc1 T E)
      by_cases X:1≤c.C
      ·by_cases Y:2*c.A+p≤c.U
       ·have Z:=fx h3 (q7 I X S W H hc1 Y);exact q6 H I hc1 S W Z
       ·have Z:=fy h3 (q7 I X S W H hc1 Y);exact q6 H I hc1 S W Z
      ·have Y:=iZ h3 (q6 I X W S H hc1);exact ck p 2 7 5 h4 (q1 H) (kc6 I Y hc1 S W H)
    ·have S:=f0 h1 (q9 I hc1 hc2 hc3 N O K E M)
     by_cases T:2*b.A+p≤b.V
     ·by_cases W:2*b.A+p≤b.U
      ·have X:=fx h2 (q8 I S H M hc1 W T E);have Y:=fy h3 (q4 I X S H);have Z:=fx h4 (q5 I S X Y H);have z0:=fy h5 (q6 I Z S X Y H);exact q2 hc2 z0
      ·have X:=fy h2 (q8 I S H M hc1 W T E)
       by_cases Y:2*c.A+p≤c.U
       ·have Z:=fx h3 (q7 I O S X H hc1 Y);have z0:=fy h4 (q5 I Z S X H);have z1:=fx h5 (q6 I S X Z z0 H);exact q2 hc2 z1
       ·have Z:=fy h3 (q7 I O S X H hc1 Y);have z0:=fy h4 (q5 I X Z S H);have z1:=fy h5 (q6 I Z z0 S X H);exact q2 hc2 z1
     ·by_cases W:b.V≤0
      ·have X:=fK h2 (q7 I S H M hc1 W E)
       by_cases Y:2*c.A+p≤1+c.U
       ·have Z:=lo h3 (q8 H S X F I Y E M);have z0:=fe h4 (q5 Z I H S X);exact ck p 3 8 5 h5 (q1 H) (kc5 I X Z z0 H)
       ·have Z:=lp h3 (q7 H S X F I Y E);exact ck p 2 7 5 h4 (q1 H) (kc7 I X Z H S E Y)
      ·exact ck p 2 8 5 h2 (q1 H) (kc7 I S E H M T W)
   ·by_cases O:1+2*a.A+p≤a.R+a.Q+a.U
    ·by_cases S:1+2*a.A+p≤a.R+a.U
     ·have T:=f1 h1 (q10 hc0 I hc1 hc2 hc3 N S K E M);exact ck p 2 8 5 h2 (q1 H) (kc8 I hc1 T E H M N hc0)
     ·have T:=f2 h1 (q10 I hc1 hc2 hc3 N O S K E M)
      by_cases W:b.V≤0
      ·have X:=fK h2 (q7 I T H M hc1 W E)
       by_cases Y:2*c.A+p≤1+c.U
       ·have Z:=lo h3 (q8 H T X F I Y E M);have z0:=fe h4 (q5 Z I H T X);exact ck p 3 8 5 h5 (q1 H) (kc5 I X Z z0 H)
       ·have Z:=lp h3 (q7 H T X F I Y E);exact ck p 2 7 5 h4 (q1 H) (kc7 I X Z H T E Y)
      ·exact ck p 2 8 5 h2 (q1 H) (kc7 I T E H N S W)
    ·have S:=f3 h1 (q9 hc0 I hc1 hc2 hc3 O K E M);exact ck p 2 8 5 h2 (q1 H) (kc8 I hc3 S E H M hc0 O)
 ·by_cases M:a.V≤0
  ·by_cases N:2*a.A+p≤a.U+a.V
   ·by_cases O:2*a.A+p≤1+a.R
    ·by_cases S:1+2*a.A+p≤a.R+a.U
     ·have T:=eV h1 (q9 hc0 I hc1 hc2 hc3 F O S M)
      by_cases W:2*b.A+p≤b.U
      ·by_cases X:b.V≤b.A+p
       ·have Y:=fo h2 (q6 I T E W hc0 X);have Z:=fo h3 (q8 I hc0 T Y E F H K);have z0:=fo h4 (q7 I F H Y Z T X);have z1:=fo h5 (q8 I F H Z z0 K T Y);exact q3 F hc1 z1
       ·have Y:=fp h2 (q7 I T F H E W X);exact q3 I X Y
      ·by_cases X:b.U+b.V≤b.A+p
       ·have Y:=fr h2 (q5 I T E hc0 X);have Z:=jf h3 (q11 Y hc0 T F H I hc1 O E K W);have z0:=iN h4 (q7 Z hc0 T Y I E H);have z1:=iF h5 (q7 z0 hc0 T Y Z I H);exact q3 F hc2 z1
       ·have Y:=fs h2 (q8 I T E W H hc1 O X);exact q6 E H I W X Y
     ·have T:=f4 h1 (q9 hc0 I hc1 hc2 hc3 F O K S)
      by_cases W:2*b.A+p≤b.V
      ·by_cases X:b.V≤b.A+p
       ·have Y:=iX h2 (q8 T F I H hc1 O W X);have Z:=fi h3 (q8 F H W Y I T E K);have z0:=ln h4 (q8 Z F H I E Y hc1 O);exact q5 E I Y Z z0
       ·have Y:=iY h2 (q7 T F I H hc1 O X);exact q3 I X Y
      ·have X:=jd h2 (q6 T I H E K W)
       have:=nc.1 (q1 X)
       have Y:=ma h3 (q7 X I H T E K W);have Z:=jQ h4 (q8 Y T X I E H K W);have z0:=f4 h5 (q8 T X Y Z F H E I);exact q2 hc0 z0
    ·by_cases S:2*a.A+p≤a.R+a.Q
     ·by_cases T:1+2*a.A+p≤a.R+a.U
      ·have W:=f5 h1 (q9 I hc1 hc2 hc3 S T E O M)
       by_cases X:2*b.A+p≤b.U
       ·have Y:=fx h2 (q7 I W H O hc1 X E)
        by_cases Z:2*c.A+p≤c.U
        ·have z0:=fx h3 (q5 I Y W H Z)
         by_cases z1:2*g.A+p≤g.U
         ·have z2:=fx h4 (q6 I z0 W Y H z1);exact q5 H I Y z0 z2
         ·have z2:=fy h4 (q6 I z0 W Y H z1);exact q5 H I Y z0 z2
        ·have z0:=fy h3 (q5 I Y W H Z)
         by_cases z1:2*g.A+p≤g.U
         ·have z2:=fx h4 (q6 I W Y z0 H z1);have z3:=fy h5 (q6 I z2 W Y z0 H);exact q2 hc2 z3
         ·have z2:=fy h4 (q6 I W Y z0 H z1);exact q5 H I Y z0 z2
       ·have Y:=fy h2 (q7 I W H O hc1 X E)
        by_cases Z:1≤c.C
        ·exact ck p 2 8 5 h3 (q1 H) (kc6 I Z W Y H M)
        ·have z0:=jg h3 (q7 I Z Y W H hc1 M);exact ck p 3 7 5 h4 (q1 H) (kc4 z0 Y H I)
      ·have W:=f6 h1 (q10 I hc1 hc2 hc3 S E N O M T)
       by_cases X:2*b.A+p≤b.V
       ·have Y:=j0 h2 (q10 W T I H hc1 M N O X E);have Z:=fk h3 (q6 Y I H W M N);have z0:=lp h4 (q5 H I W Y Z);exact q6 H I W Y Z z0
       ·exact ck p 3 8 5 h2 (q1 H) (kc9 W T I E H O X M N)
     ·by_cases T:1+2*a.A+p≤a.R+a.U
      ·have W:=f7 h1 (q10 hc0 I hc1 hc2 hc3 S T E O M);exact ck p 2 8 5 h2 (q1 H) (kc7 I W E H O S hc0)
      ·have W:=f8 h1 (q11 hc0 I hc1 hc2 hc3 S E N O M T)
       by_cases X:b.V≤0
       ·by_cases Y:2*b.A+p≤1+b.R+b.Q
        ·have Z:=jh h2 (q10 W T I H Y S hc1 X E O)
         have z0:=nc.1 (q5 H M N W Z)
         exact q7 H M N O W Z z0
        ·have Z:=ji h2 (q8 W T I Y H hc1 X E)
         have z0:=nc.1 (q5 H M N W Z)
         exact q3 I Z z0
       ·exact ck p 3 8 5 h2 (q1 H) (kc7 W T I E H S X)
   ·exact ck p 2 6 6 h1 (q1 H) (kc7 I hc0 hc1 hc2 hc3 E N)
  ·exact ck p 2 6 5 h1 (q1 H) (kc8 I hc0 hc1 hc2 hc3 E K M)
set_option maxHeartbeats 0 in
lemma h4_sub2_t_f_f_f{p:ℕ}{a b c g k:CVec}(_c:CycH4_2 p a b c g k)(_n5:No5All a b c g k)(hne14:k≠b)(hc0:1≤a.C)(hc1:¬(1≤a.K))(hc2:¬(1≤a.I))(hc3:¬(1≤a.H)):False:=by
 have ⟨⟨E,F,h1,h2,h3,h4,h5,H⟩,I,K,_,_,_,_⟩:=_c;have ⟨na,nb,nc,ng,nk⟩:=_n5
 have M:=na.2 (q4 I hc1 hc2 hc3)
 by_cases N:1≤a.E
 ·by_cases O:1+2*a.A+p≤a.V
  ·by_cases S:2*a.A+p≤1+a.R
   ·by_cases T:2*a.A+p≤a.R+a.U
    ·by_cases W:a.R+a.V≤1+a.A+p
     ·have X:=eH h1 (q11 hc0 I hc1 hc2 hc3 M N F S T W)
      by_cases Y:2*b.A+p≤b.U
      ·by_cases Z:b.V≤b.A+p
       ·have z0:=fo h2 (q11 I N X E Y F hc1 Z H O W);have z1:=fp h3 (q8 I F hc1 X z0 H O W);exact q5 I O X z0 z1
       ·have z0:=fp h2 (q10 I N X F H E Y Z O W);exact q3 I Z z0
      ·by_cases Z:b.U+b.V≤b.A+p
       ·have z0:=fr h2 (q10 I N X E F hc1 Z H O W);have z1:=iX h3 (q10 z0 F I hc1 X H S O W Y);have z2:=fj h4 (q8 O X z0 z1 H I E hc1);have z3:=iY h5 (q10 z2 I hc1 X z0 z1 F H S E);exact q4 F hc1 hc2 z3
       ·have z0:=fs h2 (q11 I N X E Y H hc1 S Z O W);exact q6 E H I Y Z z0
     ·have X:=eI h1 (q10 hc0 I hc1 hc2 hc3 M F S T W);exact q3 I W X
    ·by_cases W:a.R+a.V≤1+a.A+p
     ·have X:=eJ h1 (q11 hc0 I hc1 hc2 hc3 M F S T O W)
      by_cases Y:2*b.A+p≤b.V
      ·by_cases Z:b.V≤b.A+p
       ·have z0:=fo h2 (q10 I O X E T F H Y Z W);have z1:=fo h3 (q8 I F H Y z0 W X O);have z2:=fo h4 (q9 I F H z0 z1 X Z O W);have z3:=fo h5 (q9 I F H z1 z2 W X z0 O);exact q3 F hc1 z3
       ·have z0:=fp h2 (q9 I O X F H E T Z W);exact q3 I Z z0
      ·have Z:=fG h2 (q8 I O X E hc0 H Y W);have z0:=lm h3 (q9 Z hc0 X I H F E W Y);have z1:=iF h4 (q10 z0 hc0 X Z I E H F O W);have z2:=fb h5 (q10 F H z0 z1 I E Z W X Y);exact q2 hc0 z2
     ·have X:=eK h1 (q10 hc0 I hc1 hc2 hc3 M F S T W);exact q3 I W X
   ·by_cases T:2*a.A+p≤a.R+a.Q
    ·by_cases W:2*a.A+p≤a.R+a.U
     ·have X:=eL h1 (q10 I hc1 hc2 hc3 M T W O E S)
      by_cases Y:2*b.A+p≤b.U
      ·have Z:=fx h2 (q7 I X H S hc1 Y E)
       by_cases z0:2*c.A+p≤c.U
       ·have z1:=fx h3 (q5 I Z X H z0);exact q6 H I hc1 X Z z1
       ·have z1:=fy h3 (q5 I Z X H z0);exact q6 H I hc1 X Z z1
      ·have Z:=fy h2 (q7 I X H S hc1 Y E)
       by_cases z0:1≤c.C
       ·by_cases z1:2*c.A+p≤c.U
        ·have z2:=fx h3 (q7 I z0 X Z H hc1 z1);exact q6 H I hc1 X Z z2
        ·have z2:=fy h3 (q7 I z0 X Z H hc1 z1);exact q6 H I hc1 X Z z2
       ·have z1:=iZ h3 (q6 I z0 Z X H hc1);exact ck p 2 7 5 h4 (q1 H) (kc6 I z1 hc1 X Z H)
     ·have X:=eM h1 (q10 I hc1 hc2 hc3 M T W O E S)
      by_cases Y:2*b.A+p≤b.V
      ·by_cases Z:2*b.A+p≤b.U
       ·have z0:=fx h2 (q8 I X H S hc1 Z Y E);have z1:=fy h3 (q4 I z0 X H);have z2:=fx h4 (q5 I X z0 z1 H);have z3:=fy h5 (q6 I z2 X z0 z1 H);exact q2 hc2 z3
       ·have z0:=fy h2 (q8 I X H S hc1 Z Y E)
        by_cases z1:2*c.A+p≤c.U
        ·have z2:=fx h3 (q7 I W X z0 H hc1 z1);have z3:=fy h4 (q5 I z2 X z0 H);have z4:=fx h5 (q6 I X z0 z2 z3 H);exact q2 hc2 z4
        ·have z2:=fy h3 (q7 I W X z0 H hc1 z1);have z3:=fy h4 (q5 I z0 z2 X H);have z4:=fy h5 (q6 I z2 z3 X z0 H);exact q2 hc2 z4
      ·by_cases Z:b.V≤0
       ·have z0:=fK h2 (q7 I X H S hc1 Z E)
        by_cases z1:2*c.A+p≤1+c.U
        ·have z2:=lo h3 (q8 H X z0 F I z1 E S);have z3:=fe h4 (q5 z2 I H X z0);exact ck p 3 8 5 h5 (q1 H) (kc5 I z0 z2 z3 H)
        ·have z2:=lp h3 (q7 H X z0 F I z1 E);exact ck p 2 7 5 h4 (q1 H) (kc7 I z0 z2 H X E z1)
       ·exact ck p 2 8 5 h2 (q1 H) (kc7 I X E H S Y Z)
    ·by_cases W:2*a.A+p≤a.R+a.Q+a.U
     ·by_cases X:2*a.A+p≤a.R+a.U
      ·have Y:=eN h1 (q11 hc0 I hc1 hc2 hc3 M T X O E S);exact ck p 2 8 5 h2 (q1 H) (kc8 I hc1 Y E H S T hc0)
      ·have Y:=eO h1 (q11 I hc1 hc2 hc3 M T W X O E S)
       by_cases Z:b.V≤0
       ·have z0:=fK h2 (q7 I Y H S hc1 Z E)
        by_cases z1:2*c.A+p≤1+c.U
        ·have z2:=lo h3 (q8 H Y z0 F I z1 E S);have z3:=fe h4 (q5 z2 I H Y z0);exact ck p 3 8 5 h5 (q1 H) (kc5 I z0 z2 z3 H)
        ·have z2:=lp h3 (q7 H Y z0 F I z1 E);exact ck p 2 7 5 h4 (q1 H) (kc7 I z0 z2 H Y E z1)
       ·exact ck p 2 8 5 h2 (q1 H) (kc7 I Y E H T X Z)
     ·have X:=eP h1 (q10 hc0 I hc1 hc2 hc3 M W O E S);exact ck p 2 8 5 h2 (q1 H) (kc7 I X E H S hc0 W)
  ·by_cases S:a.V≤1
   ·by_cases T:2*a.A+p≤a.U+a.V
    ·by_cases W:2*a.A+p≤1+a.R
     ·by_cases X:2*a.A+p≤a.R+a.U
      ·have Y:=eH h1 (q11 hc0 I hc1 hc2 hc3 M N F W X S)
       by_cases Z:2*b.A+p≤b.U
       ·by_cases z0:b.V≤b.A+p
        ·have z1:=fo h2 (q8 I N Y E Z F hc1 z0);have z2:=fo h3 (q7 I F hc1 Y z1 H O);have z3:=fo h4 (q7 I F H z1 z2 Y z0);have z4:=fo h5 (q8 I F H z2 z3 O Y z1);exact q3 F hc1 z4
        ·have z1:=fp h2 (q8 I N Y F H E Z z0);exact q3 I z0 z1
       ·by_cases z0:b.U+b.V≤b.A+p
        ·have z1:=fr h2 (q7 I N Y E F hc1 z0);have z2:=jf h3 (q10 z1 F I hc1 Y H W E O Z);have z3:=iN h4 (q7 z2 I hc1 Y z1 E H);have z4:=iF h5 (q7 z3 I hc1 Y z1 z2 H);exact q3 F hc2 z4
        ·have z1:=fs h2 (q9 I N Y E Z H hc1 W z0);exact q6 E H I Z z0 z1
      ·have Y:=eQ h1 (q11 hc0 I hc1 hc2 hc3 M N F W O X)
       by_cases Z:2*b.A+p≤b.V
       ·by_cases z0:b.V≤b.A+p
        ·have z1:=iX h2 (q9 Y N F I H hc1 W Z z0);have z2:=fi h3 (q8 F H Z z1 I Y E O);have z3:=ln h4 (q8 z2 F H I E z1 hc1 W);exact q5 E I z1 z2 z3
        ·have z1:=iY h2 (q8 Y N F I H hc1 W z0);exact q3 I z0 z1
       ·have z0:=jd h2 (q7 Y N I H E O Z)
        have:=nc.1 (q1 z0)
        have z1:=ma h3 (q8 z0 I H N Y E O Z);have z2:=jQ h4 (q9 z1 N Y z0 I E H O Z);have z3:=f4 h5 (q9 N Y z0 z1 z2 F H E I);exact q2 hc0 z3
     ·by_cases X:2*a.A+p≤a.R+a.Q
      ·by_cases Y:2*a.A+p≤a.R+a.U
       ·have Z:=eR h1 (q11 I hc1 hc2 hc3 M X Y E W N S)
        by_cases z0:2*b.A+p≤b.U
        ·have z1:=fx h2 (q8 I N Z H W hc1 z0 E)
         by_cases z2:2*c.A+p≤c.U
         ·have z3:=fx h3 (q5 I z1 Z H z2)
          by_cases z4:2*g.A+p≤g.U
          ·have z5:=fx h4 (q6 I z3 Z z1 H z4);exact q5 H I z1 z3 z5
          ·have z5:=fy h4 (q6 I z3 Z z1 H z4);exact q5 H I z1 z3 z5
         ·have z3:=fy h3 (q5 I z1 Z H z2)
          by_cases z4:2*g.A+p≤g.U
          ·have z5:=fx h4 (q6 I Z z1 z3 H z4);have z6:=fy h5 (q6 I z5 Z z1 z3 H);exact q2 hc2 z6
          ·have z5:=fy h4 (q6 I Z z1 z3 H z4);exact q5 H I z1 z3 z5
        ·have z1:=fy h2 (q8 I N Z H W hc1 z0 E)
         by_cases z2:1≤c.C
         ·exact ck p 2 8 5 h3 (q1 H) (kc6 I z2 Z z1 H S)
         ·have z3:=jg h3 (q7 I z2 z1 Z H hc1 S);exact ck p 3 7 5 h4 (q1 H) (kc4 z3 z1 H I)
       ·have Z:=eS h1 (q11 I hc1 hc2 hc3 M X E T W S Y)
        by_cases z0:2*b.A+p≤b.V
        ·have z1:=j0 h2 (q10 Z Y I H hc1 S T W z0 E);have z2:=fk h3 (q6 z1 I H Z S T);have z3:=lp h4 (q5 H I Z z1 z2);exact q6 H I Z z1 z2 z3
        ·exact ck p 3 8 5 h2 (q1 H) (kc9 Z Y I E H W z0 S T)
      ·by_cases Y:2*a.A+p≤a.R+a.U
       ·have Z:=eT h1 (q12 hc0 I hc1 hc2 hc3 M X Y E W N S);exact ck p 2 8 5 h2 (q1 H) (kc8 I N Z E H W X hc0)
       ·have Z:=eU h1 (q12 hc0 I hc1 hc2 hc3 M X E T W S Y)
        by_cases z0:b.V≤0
        ·by_cases z1:2*b.A+p≤1+b.R+b.Q
         ·have z2:=jh h2 (q10 Z Y I H z1 X hc1 z0 E W)
          have z3:=nc.1 (q5 H S T Z z2)
          exact q7 H S T W Z z2 z3
         ·have z2:=ji h2 (q8 Z Y I z1 H hc1 z0 E)
          have z3:=nc.1 (q5 H S T Z z2)
          exact q3 I z2 z3
        ·exact ck p 3 8 5 h2 (q1 H) (kc7 Z Y I E H X z0)
    ·exact ck p 2 4 6 h1 (q1 H) (kc9 I hc0 hc1 hc2 hc3 M N E T)
   ·exact ck p 2 4 5 h1 (q1 H) (kc10 I hc0 hc1 hc2 hc3 M N E O S)
 ·by_cases O:1≤a.D
  ·by_cases S:1+2*a.A+p≤a.U+a.V
   ·by_cases T:2*a.A+p≤1+a.R
    ·by_cases W:a.R+a.U+a.V≤1+a.A+p
     ·have X:=eB h1 (q11 hc0 I hc1 hc2 hc3 M N O F T W);have Y:=ln h2 (q8 X O F I H S hc1 T);exact q4 I S X Y
     ·have X:=eC h1 (q10 hc0 I hc1 hc2 hc3 M N F T W);have Y:=iY h2 (q7 X W F I H hc1 T);exact q4 I hc1 X Y
    ·by_cases W:2*a.A+p≤a.R+a.Q
     ·have X:=eD h1 (q10 I hc1 hc2 hc3 M N W S E T)
      by_cases Y:1≤b.D
      ·by_cases Z:2*b.A+p≤b.U
       ·have z0:=iZ h2 (q8 X Y I H hc1 Z E T);exact q3 I X z0
       ·have z0:=j0 h2 (q8 X Y I H hc1 Z E T);exact q3 I X z0
      ·have Z:=lp h2 (q7 X Y I H hc1 T E);exact q5 H I hc1 X Z
     ·have X:=eE h1 (q11 hc0 I hc1 hc2 hc3 M N W S E T)
      by_cases Y:1≤b.D
      ·by_cases Z:2*b.A+p≤b.V
       ·by_cases z0:2*b.A+p≤b.U
        ·have z1:=j1 h2 (q9 X Y I H Z W z0 E T);exact ck p 2 7 5 h3 (q1 H) (kc7 I z1 hc1 X H E T)
        ·have z1:=j2 h2 (q9 X Y I H Z W hc1 z0 E);exact ck p 2 7 5 h3 (q1 H) (kc9 I z1 hc1 X H E W Y z0)
       ·exact ck p 3 8 5 h2 (q1 H) (kc5 X Y I E Z)
      ·by_cases Z:2*b.A+p≤b.V
       ·by_cases z0:2*b.A+p≤1+b.U
        ·have z1:=lr h2 (q9 X Y I H W z0 Z E T);exact ck p 2 7 5 h3 (q1 H) (kc8 I H T z1 hc1 X E W)
        ·have z1:=lt h2 (q9 X Y I H W hc1 z0 Z E);exact ck p 2 7 5 h3 (q1 H) (kc10 I W X z1 hc1 E H z0 T Y)
       ·exact ck p 4 8 5 h2 (q1 H) (kc5 X Y I E Z)
   ·by_cases T:a.U+a.V≤1
    ·by_cases W:2*a.A+p≤a.Q+a.U+a.V
     ·by_cases X:2*a.A+p≤1+a.R
      ·have Y:=eB h1 (q11 hc0 I hc1 hc2 hc3 M N O F X T)
       by_cases Z:b.Q+b.U+b.V≤b.A+p
       ·have z0:=ll h2 (q7 Y O I H Z hc1 X)
        have z1:=nc.1 (q1 z0)
        exact q4 O Y z0 z1
       ·have z0:=ln h2 (q8 Y O F I H Z hc1 X);exact q4 I Y Z z0
      ·by_cases Y:2*a.A+p≤a.R+a.Q
       ·have Z:=eF h1 (q11 I hc1 hc2 hc3 M N Y E X O T)
        by_cases z0:2*b.A+p≤b.V
        ·have z1:=lp h2 (q8 Z O I H hc1 X z0 E);exact ck p 3 7 5 h3 (q1 H) (kc6 I Z z1 H X E)
        ·exact ck p 4 8 5 h2 (q1 H) (kc7 Z O I E H X z0)
       ·have Z:=eG h1 (q12 I hc1 hc2 hc3 M N E hc0 O W T Y)
        have:=nb.1 (q1 Z)
        exact ck p 6 8 5 h2 (q1 H) (kc6 Z Y I E H X)
     ·exact ck p 2 3 7 h1 (q1 H) (kc10 I hc0 hc1 hc2 hc3 M N O E W)
    ·exact ck p 2 3 6 h1 (q1 H) (kc11 I hc0 hc1 hc2 hc3 M N O E S T)
  ·by_cases S:1+2*a.A+p≤a.Q+a.U+a.V
   ·by_cases T:2*a.A+p≤1+a.R
    ·by_cases W:a.Q+a.U+a.V≤1+a.A+p
     ·have X:=ex h1 (q11 I hc1 hc2 hc3 M N O S F T W)
      have:=nb.1 (q1 X)
      have Y:=mj h2 (q7 X S I H F hc1 W)
      have Z:=nc.1 (q1 Y)
      exact q4 S X Y Z
     ·have X:=ey h1 (q10 I hc1 hc2 hc3 M N O F T W)
      have Y:=nb.1 (q1 X)
      exact q3 W X Y
    ·have W:=ez h1 (q10 I hc1 hc2 hc3 M N O S E T)
     have X:=nb.1 (q1 W)
     exact ck p 6 8 5 h2 (q1 H) (kc6 W X I E H T)
   ·by_cases T:a.Q+a.U+a.V≤1
    ·by_cases W:2*a.A+p≤a.R+a.Q+a.U+a.V
     ·have X:=eA h1 (q11 I hc0 hc1 hc2 hc3 M N O F T W)
      have:=nb.1 (q1 X)
      have Y:=mF h2 (q6 X K I H hc1 S)
      have:=nc.1 (q1 Y)
      have Z:=mv h3 (q7 Y E H I hc1 S X)
      have:=ng.1 (q1 Z)
      have z0:=lY h4 (q8 Z E H I hc1 S X Y)
      have z1:=nk.1 (q1 z0)
      exact q2 z0 z1
     ·exact ck p 2 2 8 h1 (q1 H) (kc11 I hc0 hc1 hc2 hc3 M N O E K W)
    ·exact ck p 2 2 7 h1 (q1 H) (kc11 I hc0 hc1 hc2 hc3 M N O E S T)
set_option maxHeartbeats 0 in
lemma h4_sub2_f_t_t_t{p:ℕ}{a b c g k:CVec}(_c:CycH4_2 p a b c g k)(_n5:No5All a b c g k)(hne14:k≠b)(hc0:¬(1≤a.C))(hc1:1≤a.D)(hc2:1≤a.K)(hc3:2*a.A+p≤a.V):False:=by
 have ⟨⟨E,F,h1,h2,h3,h4,h5,H⟩,I,_,_,_,_,_⟩:=_c;have ⟨_,_,_,_,_⟩:=_n5
 by_cases K:1+2*a.A+p≤a.R
 ·by_cases M:2*a.A+p≤1+a.Q
  ·by_cases N:2*a.A+p≤1
   ·by_cases O:a.V≤a.A+p
    ·have S:=iQ h1 (q8 I hc0 hc1 K F N hc3 O)
     by_cases T:2*b.A+p≤b.V
     ·by_cases W:b.V≤b.A+p
      ·have X:=fo h2 (q8 I F hc3 S H T W O)
       by_cases Y:c.V≤c.A+p
       ·have Z:=fo h3 (q8 I F H T X Y hc3 O);have z0:=fo h4 (q9 I F H X Z S W hc3 O);have z1:=fo h5 (q9 I F H Z z0 X Y hc3 O);exact q4 H I K z1
       ·have Z:=fp h3 (q8 I F H T X Y hc3 O);exact q3 I Y Z
      ·have X:=fp h2 (q7 I F hc3 S H W O);exact q3 I W X
     ·have W:=fH h2 (q8 I F hc3 S H E O T)
      by_cases X:c.V≤c.A+p
      ·have Y:=iX h3 (q7 W S F H I N X);have Z:=fj h4 (q7 F H W Y I E S);have z0:=iY h5 (q9 Z S W Y F H I N E);exact q3 F hc0 z0
      ·have Y:=iY h3 (q7 W S F H I N X);exact q3 I X Y
    ·have S:=iR h1 (q7 I hc0 hc1 K F N O);exact q3 I O S
   ·by_cases O:2*a.A+p≤a.U
    ·have S:=iS h1 (q9 I hc0 hc1 K M O hc3 E N)
     by_cases T:2*b.A+p≤b.V
     ·have W:=fq h2 (q6 I S H T E N);have X:=fq h3 (q6 I F H W E N);have Y:=fq h4 (q6 I F H X E N);have Z:=fq h5 (q6 I F H Y E N);exact q4 F H hc0 Z
     ·exact ck p 2 8 5 h2 (q1 H) (kc6 I S E H N T)
    ·have S:=iT h1 (q9 I hc0 hc1 K M O hc3 E N)
     by_cases T:2*b.A+p≤b.V
     ·by_cases W:2*b.A+p≤b.Q
      ·have X:=fq h2 (q7 I S H W T E N);have Y:=fq h3 (q6 I F H X E N);have Z:=fq h4 (q6 I F H Y E N);have z0:=fq h5 (q6 I F H Z E N);exact q4 F H hc0 z0
      ·have X:=fu h2 (q7 I S H W T E N);have Y:=fq h3 (q7 I F H X S E N);have Z:=fq h4 (q6 I F H Y E N);have z0:=fq h5 (q6 I F H Z E N);exact q4 F H hc0 z0
     ·by_cases W:b.V≤0
      ·by_cases X:2*b.A+p≤b.Q
       ·have Y:=fI h2 (q7 I S H X E N W);have Z:=j1 h3 (q6 Y H S I N E);exact ck p 2 8 5 h4 (q1 H) (kc6 I Z H N Y E)
       ·have Y:=fJ h2 (q7 I S H X E N W);have Z:=j1 h3 (q4 Y H S I);exact ck p 2 8 5 h4 (q1 H) (kc5 I Z Y H N)
      ·exact ck p 2 8 5 h2 (q1 H) (kc7 I S E H N T W)
  ·by_cases N:2*a.A+p≤a.Q+a.U
   ·by_cases O:2*a.A+p≤a.U
    ·have S:=iU h1 (q8 I hc0 hc1 K M O hc3 E);exact ck p 2 8 5 h2 (q1 H) (kc5 I S E H M)
    ·have S:=iV h1 (q9 I hc0 hc1 K M N O hc3 E);exact ck p 2 8 5 h2 (q1 H) (kc7 I S E H M N O)
   ·have O:=iW h1 (q8 I hc0 hc1 K N hc3 E M);exact ck p 2 8 5 h2 (q1 H) (kc5 I O E H M)
 ·by_cases M:2*a.A+p≤1+a.R+a.Q
  ·by_cases N:2*a.A+p≤1+a.Q
   ·by_cases O:2*a.A+p≤1
    ·by_cases S:a.V≤a.A+p
     ·have T:=iX h1 (q9 I hc0 hc1 hc2 K F O hc3 S)
      by_cases W:2*b.A+p≤b.V
      ·by_cases X:b.R+b.V≤b.A+p
       ·have Y:=f9 h2 (q9 F hc3 T K I E H W X)
        by_cases Z:2*c.A+p≤c.U
        ·have z0:=fp h3 (q11 I F H W Y Z E K T hc3 S);exact q7 E H I K T Y z0
        ·have z0:=fs h3 (q11 I F H W Y Z E K T hc3 S);exact q5 E I T Y z0
       ·have Y:=fa h2 (q8 F hc3 T K I E H X);exact q3 I X Y
      ·by_cases X:b.R+b.U+b.V≤b.A+p
       ·have Y:=fi h2 (q10 F hc3 T K I E H X S W);have Z:=ln h3 (q7 Y F H I E T O);exact q5 E I T Y Z
       ·have Y:=fj h2 (q10 F hc3 T K I E H X S W);have Z:=iY h3 (q9 Y X F H I O E K T);exact q7 E H I K T Y Z
     ·have T:=iY h1 (q8 I hc0 hc1 hc2 K F O S);exact q3 I S T
    ·by_cases S:2*a.A+p≤a.U
     ·have T:=iZ h1 (q10 I hc0 hc1 hc2 K N S hc3 E O)
      by_cases W:1≤b.K
      ·by_cases X:2*b.A+p≤b.V
       ·by_cases Y:2*b.A+p≤b.U
        ·have Z:=fx h2 (q7 I T W H K Y X)
         by_cases z0:2*c.A+p≤c.U
         ·have z1:=fx h3 (q6 I Z W H z0 T);exact q5 H I T Z z1
         ·have z1:=fy h3 (q6 I Z W H z0 T);exact q5 H I T Z z1
        ·have Z:=fy h2 (q7 I T W H K Y X);have z0:=fy h3 (q5 I T Z W H);exact q5 H I T Z z0
       ·exact ck p 2 8 5 h2 (q1 H) (kc5 I T W H X)
      ·by_cases X:2*b.A+p≤b.V
       ·by_cases Y:2*b.A+p≤b.R+b.U
        ·have Z:=fd h2 (q7 T K I H W Y X)
         by_cases z0:2*c.A+p≤c.U
         ·have z1:=fx h3 (q7 I Z H O W z0 T);exact q5 H I T Z z1
         ·have z1:=fy h3 (q7 I Z H O W z0 T);exact q5 H I T Z z1
        ·have Z:=fe h2 (q7 T K I H W Y X);have z0:=fy h3 (q6 I T Z H O W);exact q5 H I T Z z0
       ·exact ck p 2 7 5 h2 (q1 H) (kc6 I T W K H X)
     ·have _0:=j0 h1 (q10 I hc0 hc1 hc2 K N S hc3 E O);exact h4x3 _c _n5 hne14 _0
   ·by_cases O:2*a.A+p≤a.Q+a.U
    ·by_cases S:2*a.A+p≤a.U
     ·have T:=j1 h1 (q9 I hc0 hc1 K M N S hc3 E)
      by_cases W:1≤b.K
      ·exact ck p 2 8 5 h2 (q1 H) (kc6 I T W E H N)
      ·exact ck p 2 7 5 h2 (q1 H) (kc7 I T W K E H N)
     ·have T:=j2 h1 (q10 I hc0 hc1 K M N O S hc3 E)
      by_cases W:1≤b.K
      ·exact ck p 2 8 5 h2 (q1 H) (kc8 I T W E H N O S)
      ·exact ck p 2 7 5 h2 (q1 H) (kc9 I T W K E H N O S)
    ·have S:=j3 h1 (q9 I hc0 hc1 K M O hc3 E N)
     by_cases T:1≤b.K
     ·exact ck p 2 8 5 h2 (q1 H) (kc6 I S T E H N)
     ·exact ck p 2 7 5 h2 (q1 H) (kc7 I S T K E H N)
  ·by_cases N:2*a.A+p≤a.R+a.Q+a.U
   ·by_cases O:2*a.A+p≤a.Q+a.U
    ·by_cases S:2*a.A+p≤a.U
     ·have T:=j4 h1 (q8 I hc0 hc1 hc2 M S hc3 E)
      by_cases W:1≤b.K
      ·exact ck p 2 8 5 h2 (q1 H) (kc8 I F T W E H hc2 M)
      ·exact ck p 2 7 5 h2 (q1 H) (kc8 I F T W E H hc2 M)
     ·have T:=j5 h1 (q9 I hc0 hc1 hc2 M O S hc3 E)
      by_cases W:1≤b.K
      ·exact ck p 2 8 5 h2 (q1 H) (kc9 I hc1 T W E H hc2 M S)
      ·exact ck p 2 7 5 h2 (q1 H) (kc9 I hc1 T W E H hc2 M S)
    ·have S:=j6 h1 (q9 I hc0 hc1 M N O hc3 E hc2)
     by_cases T:1≤b.K
     ·exact ck p 2 8 5 h2 (q1 H) (kc8 I hc1 S T E H hc2 M)
     ·exact ck p 2 7 5 h2 (q1 H) (kc8 I hc1 S T E H hc2 M)
   ·have O:=j7 h1 (q8 I hc0 hc1 hc2 N hc3 E M)
    by_cases S:1≤b.K
    ·exact ck p 2 8 5 h2 (q1 H) (kc8 I hc1 O S E H hc2 M)
    ·exact ck p 2 7 5 h2 (q1 H) (kc8 I hc1 O S E H hc2 M)
set_option maxHeartbeats 0 in
lemma h4_sub2_f_t_t_f{p:ℕ}{a b c g k:CVec}(_c:CycH4_2 p a b c g k)(_n5:No5All a b c g k)(hne14:k≠b)(hc0:¬(1≤a.C))(hc1:1≤a.D)(hc2:1≤a.K)(hc3:¬(2*a.A+p≤a.V)):False:=by
 have ⟨⟨E,F,h1,h2,h3,h4,h5,H⟩,I,_,_,_,_,_⟩:=_c;have ⟨_,nb,_,_,_⟩:=_n5
 by_cases K:a.V≤0
 ·by_cases M:2*a.A+p≤a.U+a.V
  ·by_cases N:1+2*a.A+p≤a.R
   ·by_cases O:2*a.A+p≤1+a.Q
    ·by_cases S:a.Q+a.U+a.V≤a.A+p
     ·have T:=j8 h1 (q7 I hc0 hc1 N S E M)
      have:=nb.1 (q1 T)
      by_cases W:2*b.A+p≤b.Q
      ·have X:=mi h2 (q7 T F I H W E hc1)
       by_cases Y:c.R+c.V≤c.A+p
       ·have Z:=iF h3 (q10 X E hc1 T I H F Y M S);have z0:=f9 h4 (q8 F H X Z I E hc1 T);have z1:=fs h5 (q9 I H T X Z z0 E S M);exact q4 H I N z1
       ·have Z:=iG h3 (q9 X E hc1 T I H Y M S);exact q3 I Y Z
      ·have X:=ml h2 (q9 T F I H E hc1 M S W);have Y:=iF h3 (q9 X E hc1 T I H W M S);have Z:=fb h4 (q9 W X Y F H I E T S);have z0:=iX h5 (q10 Z H I T X Y F E M S);exact q4 H I N z0
     ·by_cases T:2*a.A+p≤1
      ·by_cases W:a.U+a.V≤a.A+p
       ·have X:=j9 h1 (q8 I hc0 hc1 N S W E M)
        have Y:=nb.1 (q1 X)
        exact q3 S X Y
       ·have X:=ja h1 (q8 I hc0 hc1 N W F T hc3)
        by_cases Y:2*b.A+p≤b.V
        ·by_cases Z:b.V≤b.A+p
         ·have z0:=iX h2 (q8 X W F I H T Y Z)
          by_cases z1:2*c.A+p≤c.V
          ·by_cases z2:c.R+c.V≤c.A+p
           ·have z3:=f9 h3 (q9 F H Y z0 I X E z1 z2);have z4:=fp h4 (q8 I F H z1 z3 X z0 E);exact q7 E H I X z0 z3 z4
           ·have z3:=fa h3 (q8 F H Y z0 I X E z2);exact q3 I z2 z3
          ·have z2:=fj h3 (q8 F H Y z0 I X E z1);have z3:=iY h4 (q8 z2 X z0 F H I T E);exact q7 E H I X z0 z2 z3
         ·have z0:=iY h2 (q7 X W F I H T Z);exact q3 I Z z0
        ·have Z:=jf h2 (q8 X W F I H T E Y)
         by_cases z0:2*c.A+p≤c.V
         ·by_cases z1:c.R+c.V≤c.A+p
          ·have z2:=iF h3 (q8 Z X I E H F z0 z1);have z3:=f9 h4 (q8 F H z0 z2 I E X Z);have z4:=fp h5 (q9 I H X Z z2 z3 F E W);exact q3 F hc0 z4
          ·have z2:=iG h3 (q6 Z X I E H z1);exact q3 I z1 z2
         ·have z1:=iN h3 (q6 Z X I E H z0);have z2:=iF h4 (q5 z1 X Z I H);have z3:=f9 h5 (q9 H I X Z z1 z2 F E W);exact q4 H I N z3
      ·have W:=jb h1 (q9 I hc0 hc1 N O K M E T)
       by_cases X:1≤b.D
       ·by_cases Y:2*b.A+p≤b.V
        ·by_cases Z:2*b.A+p≤1+b.Q
         ·have z0:=iZ h2 (q8 W X I H Z Y E T)
          by_cases z1:2*c.A+p≤c.V
          ·have z2:=fx h3 (q5 I z0 H W z1);have z3:=fx h4 (q5 I z2 H W z0);exact q5 H I z0 z2 z3
          ·exact ck p 2 8 5 h3 (q1 H) (kc5 I z0 H W z1)
         ·have z0:=j1 h2 (q8 W X I H Z Y E T);exact ck p 2 8 5 h3 (q1 H) (kc6 I z0 T W E H)
        ·exact ck p 3 8 5 h2 (q1 H) (kc7 W X I E H T Y)
       ·by_cases Y:2*b.A+p≤b.V
        ·by_cases Z:2*b.A+p≤b.Q
         ·have z0:=lj h2 (q8 W X T I H Z Y E);have z1:=fx h3 (q6 I H T z0 W E);have z2:=fx h4 (q5 I z1 H W z0);have z3:=fx h5 (q6 I z2 H z0 z1 W);exact q2 hc0 z3
         ·have z0:=lo h2 (q8 W X T I H Z Y E)
          by_cases z1:2*c.A+p≤c.U
          ·have z2:=fx h3 (q5 I z0 H W z1)
           by_cases z3:2*g.A+p≤g.U
           ·have z4:=fx h4 (q6 I z2 H W z0 z3);have z5:=fy h5 (q6 I z4 H z0 z2 W);exact q4 H I N z5
           ·have z4:=fy h4 (q6 I z2 H W z0 z3);have z5:=fx h5 (q5 I H z0 z2 z4);exact q2 hc0 z5
          ·have z2:=fy h3 (q5 I z0 H W z1);exact ck p 2 8 5 h4 (q1 H) (kc5 I H W z0 z2)
        ·exact ck p 4 8 5 h2 (q1 H) (kc7 W X T I E H Y)
    ·have S:=jc h1 (q8 I hc0 hc1 N O K M E)
     by_cases T:1≤b.D
     ·exact ck p 3 8 5 h2 (q1 H) (kc6 S T I E H O)
     ·by_cases W:1≤b.E
      ·exact ck p 4 8 5 h2 (q1 H) (kc7 S T W I E H O)
      ·have X:=nb.1 (q3 S T W)
       exact q3 O S X
   ·by_cases O:2*a.A+p≤1+a.R+a.Q
    ·by_cases S:2*a.A+p≤1+a.Q
     ·by_cases T:a.Q+a.U+a.V≤a.A+p
      ·have W:=jd h1 (q8 I hc0 hc1 N hc2 M T E)
       have:=nb.1 (q1 W)
       have X:=ma h2 (q7 W I H E hc1 N T);have Y:=jQ h3 (q9 X E hc1 W I H N T M);have Z:=f4 h4 (q8 E hc1 W X Y F H I);have z0:=jd h5 (q9 Z I H N T W X Y E);exact q2 hc1 z0
      ·by_cases W:2*a.A+p≤1
       ·by_cases X:a.U+a.V≤a.A+p
        ·have Y:=je h1 (q9 I hc0 hc1 hc2 N T E M X)
         have Z:=nb.1 (q1 Y)
         exact q3 T Y Z
        ·have Y:=jf h1 (q9 I hc0 hc1 hc2 N X F W hc3)
         by_cases Z:2*b.A+p≤b.V
         ·by_cases z0:b.R+b.V≤b.A+p
          ·have z1:=iF h2 (q9 Y X I E H N F Z z0)
           have z2:=f9 h3 (q9 F H Z z1 I E X Y N)
           by_cases z3:2*g.A+p≤g.U
           ·have z4:=fp h4 (q9 I N Y z1 z2 F H E z3);exact q4 I z1 z2 z4
           ·have z4:=fs h4 (q8 I N Y z1 z2 E z3 H);exact q4 I z1 z2 z4
          ·have z1:=iG h2 (q7 Y X I E H N z0);exact q3 I z0 z1
         ·have z0:=iN h2 (q8 Y X I E H N T Z)
          have z1:=iF h3 (q7 z0 E I T Y N H)
          by_cases z2:2*g.A+p≤g.R+g.U
          ·have z3:=f9 h4 (q9 N Y z0 z1 F H I E z2)
           by_cases z4:2*k.A+p≤k.U
           ·have z5:=fp h5 (q8 I F H z0 z1 z3 z4 Y);exact q3 F hc0 z5
           ·have z5:=fs h5 (q8 I F H z0 z1 z3 z4 Y);exact q10 E H I hc3 Y Z z0 z1 z2 z5
          ·have z3:=fb h4 (q9 N Y z0 z1 F H I E z2);have z4:=iX h5 (q10 z3 F H z0 z1 I W E Y z2);exact q7 E hc1 Y z0 z1 z2 z4
       ·have _0:=jg h1 (q10 I hc0 hc1 hc2 N S K M E W);exact h4x4 _c _n5 hne14 _0
     ·have T:=jh h1 (q9 I hc0 hc1 N O S K M E)
      by_cases W:1≤b.D
      ·by_cases X:1≤b.K
       ·exact ck p 3 8 5 h2 (q1 H) (kc7 T W I X E H S)
       ·exact ck p 3 7 5 h2 (q1 H) (kc8 T W I X N E H S)
      ·by_cases X:1≤b.E
       ·by_cases Y:1≤b.K
        ·exact ck p 4 8 5 h2 (q1 H) (kc8 T W X I Y E H S)
        ·exact ck p 4 7 5 h2 (q1 H) (kc9 T W X I Y N E H S)
       ·have Y:=nb.1 (q3 T W X)
        exact q3 S T Y
    ·have S:=ji h1 (q8 I hc0 hc1 hc2 O K M E)
     by_cases T:1≤b.D
     ·by_cases W:1≤b.K
      ·exact ck p 3 8 5 h2 (q1 H) (kc8 S T I W E H hc2 O)
      ·exact ck p 3 7 5 h2 (q1 H) (kc8 S T I W E H hc2 O)
     ·by_cases W:1≤b.E
      ·by_cases X:1≤b.K
       ·exact ck p 4 8 5 h2 (q1 H) (kc9 S T W I X E H hc2 O)
       ·exact ck p 4 7 5 h2 (q1 H) (kc9 S T W I X E H hc2 O)
      ·have X:=nb.1 (q3 S T W)
       exact q3 I S X
  ·exact ck p 3 8 6 h1 (q1 H) (kc6 I hc0 hc1 hc2 E M)
 ·exact ck p 3 8 5 h1 (q1 H) (kc7 I hc0 hc1 hc2 E hc3 K)
set_option maxHeartbeats 0 in
lemma h4_sub2_f_t_f{p:ℕ}{a b c g k:CVec}(_c:CycH4_2 p a b c g k)(_n5:No5All a b c g k)(hne14:k≠b)(hc0:¬(1≤a.C))(hc1:1≤a.D)(hc2:¬(1≤a.K)):False:=by
 have ⟨⟨E,F,h1,h2,h3,h4,h5,H⟩,I,K,_,_,_,_⟩:=_c;have ⟨na,nb,nc,ng,_⟩:=_n5
 by_cases M:1≤a.I
 ·by_cases N:2*a.A+p≤a.V
  ·by_cases O:2*a.A+p≤a.R+a.Q
   ·by_cases S:2*a.A+p≤a.R+a.U
    ·by_cases T:a.R+a.V≤a.A+p
     ·have W:=iF h1 (q9 I hc0 hc1 O hc2 S F N T)
      by_cases X:2*b.A+p≤b.R+b.U
      ·by_cases Y:b.R+b.V≤b.A+p
       ·have Z:=f9 h2 (q9 F N W I E H X hc2 Y)
        by_cases z0:2*c.A+p≤c.U
        ·have z1:=fp h3 (q9 I F hc2 W Z H z0 N T);exact q4 I W Z z1
        ·have z1:=fs h3 (q9 I F hc2 W Z z0 H N T);exact q4 I W Z z1
       ·have Z:=fa h2 (q8 F N W I E H X Y);exact q3 I Y Z
      ·by_cases Y:b.R+b.U+b.V≤b.A+p
       ·have Z:=fb h2 (q8 F N W I E H hc2 Y);have z0:=iX h3 (q10 Z F I hc2 W H E N T X);have z1:=fi h4 (q6 Z z0 H I E Y);have z2:=ln h5 (q8 z1 F H I E z0 N T);exact q3 hc1 z1 z2
       ·have Z:=fc h2 (q9 F N W I E H Y T X);exact q3 I Y Z
     ·by_cases W:a.A≤0
      ·have X:=iG h1 (q9 I hc0 hc1 O hc2 F S T W);exact q3 I T X
      ·have X:=iH h1 (q8 I hc0 hc1 O hc2 S N W)
       by_cases Y:2*b.A+p≤b.R+b.U
       ·have Z:=fd h2 (q7 F I hc2 X H Y W)
        by_cases z0:2*c.A+p≤c.U
        ·have z1:=fx h3 (q6 I Z H W X z0);exact q5 H I X Z z1
        ·have z1:=fy h3 (q6 I Z H W X z0);exact q5 H I X Z z1
       ·have Z:=fe h2 (q7 F I hc2 X H Y W)
        by_cases z0:1≤c.C
        ·have z1:=fy h3 (q7 I z0 Z H W X hc2);exact q6 H I hc2 X Z z1
        ·have z1:=iZ h3 (q8 I z0 Y Z H X hc2 W);exact ck p 2 7 5 h4 (q1 H) (kc5 I z1 H Z W)
    ·have T:=iI h1 (q8 I hc0 hc1 O hc2 S N E)
     by_cases W:2*b.A+p≤b.V
     ·have X:=fe h2 (q8 hc1 T F I H W E S);have Y:=fy h3 (q8 I S T X H hc2 E hc1);exact ck p 2 8 5 h4 (q1 H) (kc5 I H T X Y)
     ·exact ck p 2 7 5 h2 (q1 H) (kc8 I hc1 T F E H S W)
   ·by_cases S:2*a.A+p≤a.R+a.Q+a.U
    ·by_cases T:2*a.A+p≤a.R+a.U
     ·have W:=iJ h1 (q9 I hc0 hc1 M O hc2 T N E);exact ck p 2 7 5 h2 (q1 H) (kc8 I F hc2 W M E H O)
     ·have W:=iK h1 (q10 I hc0 hc1 O S hc2 T N E M)
      by_cases X:b.V≤0
      ·have Y:=fl h2 (q9 hc1 W M I H X hc2 E O)
       by_cases Z:2*c.A+p≤1+c.U
       ·have z0:=lr h3 (q8 H I W Y Z E M O);exact ck p 2 7 5 h4 (q1 H) (kc8 I H M O z0 W Y E)
       ·have z0:=lt h3 (q6 H I W Y Z E);exact ck p 2 7 5 h4 (q1 H) (kc7 I H W Y z0 E Z)
      ·exact ck p 2 7 5 h2 (q1 H) (kc9 I hc1 W M E H O T X)
    ·have T:=iL h1 (q8 I hc0 hc1 M S hc2 N E);exact ck p 2 7 5 h2 (q1 H) (kc7 I hc1 T M E H S)
  ·by_cases O:a.V≤0
   ·by_cases S:2*a.A+p≤a.U+a.V
    ·by_cases T:2*a.A+p≤a.R+a.Q
     ·by_cases W:a.R+a.U+a.V≤a.A+p
      ·have X:=iM h1 (q8 I hc0 hc1 T hc2 W E S)
       by_cases Y:b.R+b.U+b.V≤b.A+p
       ·have Z:=jZ h2 (q8 X hc1 I H Y E S W)
        have z0:=jQ h3 (q9 Z hc1 X I E H Y S W)
        have z1:=f4 h4 (q8 hc1 X Z z0 F H E I)
        have z2:=jd h5 (q8 z1 I H X Y Z z0 E)
        have:=na.1 (q1 z2)
        have:=ma h1 (q10 z2 I E hc1 X Y M S hc2 W);exact q2 hc1 z2
       ·have Z:=l1 h2 (q7 X hc1 F I H Y E);exact q4 I X Y Z
      ·by_cases X:a.A+a.V≤0
       ·have Y:=iN h1 (q8 I hc0 hc1 T hc2 F W X)
        by_cases Z:b.R+b.V≤b.A+p
        ·have z0:=iF h2 (q9 Y W I E F hc2 Z H X)
         by_cases z1:2*c.A+p≤c.R+c.U
         ·have z2:=f9 h3 (q8 F I hc2 Y z0 H E z1)
          by_cases z3:2*g.A+p≤g.U
          ·have z4:=fp h4 (q8 I F Y z0 z2 H z3 X);exact q4 I z0 z2 z4
          ·have z4:=fs h4 (q8 I F Y z0 z2 z3 H X);exact q4 I z0 z2 z4
         ·have z2:=fb h3 (q8 F I hc2 Y z0 H E z1);have z3:=iX h4 (q10 z2 F Y z0 H I E X Z z1);have z4:=fi h5 (q7 z2 z3 H I E Y z0);exact q2 hc1 z4
        ·have z0:=iG h2 (q8 Y W I F H E Z X);exact q3 I Z z0
       ·have Y:=iO h1 (q8 I hc0 hc1 T hc2 O S X)
        by_cases Z:1≤b.D
        ·by_cases z0:2*b.A+p≤b.R+b.U
         ·have z1:=iH h2 (q8 Y Z I H z0 hc2 O X)
          by_cases z2:2*c.A+p≤c.R+c.U
          ·have z3:=fd h3 (q8 F H Y z1 I z2 O X)
           by_cases z4:2*g.A+p≤g.U
           ·have z5:=fx h4 (q7 I z3 H O X z1 z4);exact q5 H I z1 z3 z5
           ·have z5:=fy h4 (q7 I z3 H O X z1 z4);exact q5 H I z1 z3 z5
          ·have z3:=fe h3 (q8 F H Y z1 I z2 O X)
           by_cases z4:1≤g.C
           ·have z5:=fy h4 (q8 I z4 z3 H O X z1 Y);exact q6 H I Y z1 z3 z5
           ·have z5:=iZ h4 (q9 I z4 z2 z3 H z1 Y O X);exact ck p 2 7 5 h5 (q1 H) (kc6 I z5 H z3 O X)
         ·have z1:=iI h2 (q8 Y Z I H z0 hc2 O X);exact ck p 2 7 5 h3 (q1 H) (kc9 I Z z1 F H O X Y z0)
        ·have z0:=l3 h2 (q8 Y Z F I hc2 H O X);exact ck p 3 7 5 h3 (q1 H) (kc7 I Y Z z0 H O X)
     ·have W:=iP h1 (q9 I hc0 hc1 M T hc2 O S E)
      by_cases X:1≤b.D
      ·exact ck p 3 7 5 h2 (q1 H) (kc6 W X M E H T)
      ·exact ck p 4 7 5 h2 (q1 H) (kc6 W X M E H T)
    ·exact ck p 3 7 6 h1 (q1 H) (kc7 I hc0 hc1 hc2 M E S)
   ·exact ck p 3 7 5 h1 (q1 H) (kc8 I hc0 hc1 hc2 M E N O)
 ·by_cases N:1≤a.H
  ·by_cases O:2*a.A+p≤a.V
   ·by_cases S:2*a.A+p≤1+a.R+a.Q
    ·by_cases T:a.R+a.Q+a.V≤a.A+p
     ·have W:=iz h1 (q9 hc1 N I hc2 hc0 M F S T)
      by_cases X:2*b.A+p≤b.U+b.V
      ·by_cases Y:b.R+b.U+b.V≤b.A+p
       ·have Z:=fi h2 (q6 W F I E H Y);have z0:=ln h3 (q10 Z F H I O W hc0 hc2 M S);exact q5 I O W Z z0
       ·have Z:=fj h2 (q6 W F I E H Y);have z0:=iY h3 (q10 Z Y F H I hc0 hc2 M S W);exact q4 I W Z z0
      ·have Y:=fi h2 (q6 W F I E H X);have Z:=ln h3 (q10 Y F H I O W hc0 hc2 M S);exact q5 I O W Y Z
     ·have W:=iA h1 (q9 hc1 N I hc2 hc0 M F S T);exact q3 I T W
    ·by_cases T:1+2*a.A+p≤a.R+a.Q+a.U
     ·have W:=iB h1 (q10 hc1 N I T hc2 hc0 M O E S)
      by_cases X:2*b.A+p≤b.U+b.V
      ·have Y:=fk h2 (q6 W I H X E S)
       by_cases Z:1≤c.D
       ·by_cases z0:2*c.A+p≤c.U
        ·have z1:=iZ h3 (q8 Y Z I H W z0 E S);exact q3 I Y z1
        ·have z1:=j0 h3 (q8 Y Z I H W z0 E S);exact q3 I Y z1
       ·have z0:=lp h3 (q7 Y Z I H W S E);exact q5 H I W Y z0
      ·exact ck p 2 7 6 h2 (q1 H) (kc6 I W E H S X)
     ·have W:=iC h1 (q10 hc1 N I T hc2 hc0 M O E S);exact ck p 2 7 5 h2 (q1 H) (kc8 I hc1 W E H S N T)
   ·by_cases S:a.V≤0
    ·by_cases T:2*a.A+p≤a.U+a.V
     ·by_cases W:2*a.A+p≤1+a.R+a.Q
      ·have X:=iz h1 (q9 hc1 N I hc2 hc0 M F W S)
       by_cases Y:2*b.A+p≤b.U+b.V
       ·by_cases Z:b.R+b.U+b.V≤b.A+p
        ·have z0:=fi h2 (q6 X F I E H Z);have z1:=ln h3 (q9 z0 F H I Y hc0 hc2 M W);exact q4 I Y z0 z1
        ·have z0:=fj h2 (q6 X F I E H Z);have z1:=iY h3 (q10 z0 Z F H I hc0 hc2 M W X);exact q4 I X z0 z1
       ·have Z:=fi h2 (q6 X F I E H Y)
        have z0:=ll h3 (q7 Z I H E O X Y)
        have z1:=ng.1 (q1 z0)
        exact q3 Z z0 z1
      ·by_cases X:1+2*a.A+p≤a.R+a.Q+a.U
       ·have Y:=iD h1 (q10 hc1 N I X hc2 hc0 M E W S)
        by_cases Z:2*b.A+p≤b.U+b.V
        ·have z0:=fl h2 (q7 Y I H S W Z E)
         by_cases z1:1≤c.D
         ·by_cases z2:2*c.A+p≤c.V
          ·have z3:=j1 h3 (q12 z0 z1 I H z2 S W Y hc0 hc2 M E);exact ck p 2 7 5 h4 (q1 H) (kc7 I z3 Y z0 H E W)
          ·exact ck p 3 8 5 h3 (q1 H) (kc5 z0 z1 I E z2)
         ·by_cases z2:2*c.A+p≤c.V
          ·have z3:=lr h3 (q12 z0 z1 I H S W Y hc0 hc2 M z2 E);exact ck p 2 7 5 h4 (q1 H) (kc8 I H W z3 Y z0 E S)
          ·exact ck p 4 8 5 h3 (q1 H) (kc5 z0 z1 I E z2)
        ·exact ck p 2 7 6 h2 (q1 H) (kc6 I Y E H W Z)
       ·have Y:=iE h1 (q10 hc1 N I E T hc2 hc0 M S X)
        have Z:=nb.1 (q1 Y)
        exact q3 X Y Z
     ·exact ck p 3 6 6 h1 (q1 H) (kc8 I hc0 hc1 hc2 M N E T)
    ·exact ck p 3 6 5 h1 (q1 H) (kc9 I hc0 hc1 hc2 M N E O S)
  ·have O:=na.2 (q4 I hc2 M N)
   by_cases S:1≤a.E
   ·by_cases T:1+2*a.A+p≤a.V
    ·by_cases W:2*a.A+p≤1+a.R+a.Q
     ·by_cases X:a.R+a.Q+a.V≤1+a.A+p
      ·have Y:=it h1 (q11 hc1 I hc2 M N O S hc0 F W X)
       by_cases Z:2*b.A+p≤b.U+b.V
       ·by_cases z0:b.R+b.U+b.V≤b.A+p
        ·have z1:=fi h2 (q7 S Y F I E H z0);have z2:=ln h3 (q10 z1 F H I T Y hc0 hc2 M W);exact q5 I T Y z1 z2
        ·have z1:=fj h2 (q7 S Y F I E H z0);have z2:=iY h3 (q10 z1 z0 F H I hc0 hc2 M W Y);exact q4 I Y z1 z2
       ·have z0:=fi h2 (q7 S Y F I E H Z);have z1:=ln h3 (q10 z0 F H I T Y hc0 hc2 M W);exact q5 I T Y z0 z1
      ·have Y:=iu h1 (q10 hc1 I hc2 M N O hc0 F W X);exact q3 I X Y
     ·by_cases X:2*a.A+p≤a.R+a.Q+a.U
      ·have Y:=iv h1 (q10 I hc2 M N O X hc0 T E W)
       by_cases Z:2*b.A+p≤b.U+b.V
       ·have z0:=fk h2 (q6 Y I H Z E W)
        by_cases z1:1≤c.D
        ·by_cases z2:2*c.A+p≤c.U
         ·have z3:=iZ h3 (q8 z0 z1 I H Y z2 E W);exact q3 I z0 z3
         ·have z3:=j0 h3 (q8 z0 z1 I H Y z2 E W);exact q3 I z0 z3
        ·have z2:=lp h3 (q7 z0 z1 I H Y W E);exact q5 H I Y z0 z2
       ·exact ck p 2 7 6 h2 (q1 H) (kc6 I Y E H W Z)
      ·have Y:=iw h1 (q11 hc1 I hc2 M N O X hc0 T E W);exact ck p 2 7 5 h2 (q1 H) (kc7 I Y E H W hc1 X)
    ·by_cases W:a.V≤1
     ·by_cases X:2*a.A+p≤a.U+a.V
      ·by_cases Y:2*a.A+p≤1+a.R+a.Q
       ·have Z:=it h1 (q11 hc1 I hc2 M N O S hc0 F Y W)
        by_cases z0:2*b.A+p≤b.U+b.V
        ·by_cases z1:b.R+b.U+b.V≤b.A+p
         ·have z2:=fi h2 (q7 S Z F I E H z1);have z3:=ln h3 (q9 z2 F H I z0 hc0 hc2 M Y);exact q4 I z0 z2 z3
         ·have z2:=fj h2 (q7 S Z F I E H z1);have z3:=iY h3 (q10 z2 z1 F H I hc0 hc2 M Y Z);exact q4 I Z z2 z3
        ·have z1:=fi h2 (q7 S Z F I E H z0)
         have z2:=ll h3 (q7 z1 I H E T Z z0)
         have z3:=ng.1 (q1 z2)
         exact q3 z1 z2 z3
       ·by_cases Z:2*a.A+p≤a.R+a.Q+a.U
        ·have z0:=ix h1 (q11 I hc2 M N O Z hc0 E Y S W)
         by_cases z1:2*b.A+p≤b.U+b.V
         ·have z2:=fl h2 (q8 S z0 I H W Y z1 E)
          by_cases z3:1≤c.D
          ·by_cases z4:2*c.A+p≤c.V
           ·have z5:=j1 h3 (q12 z2 z3 I H z4 W Y z0 hc0 hc2 M E);exact ck p 2 7 5 h4 (q1 H) (kc7 I z5 z0 z2 H E Y)
           ·exact ck p 3 8 5 h3 (q1 H) (kc5 z2 z3 I E z4)
          ·by_cases z4:2*c.A+p≤c.V
           ·have z5:=lr h3 (q12 z2 z3 I H W Y z0 hc0 hc2 M z4 E);exact ck p 2 7 5 h4 (q1 H) (kc8 I H Y z5 z0 z2 E W)
           ·exact ck p 4 8 5 h3 (q1 H) (kc5 z2 z3 I E z4)
         ·exact ck p 2 7 6 h2 (q1 H) (kc7 I S z0 E H Y z1)
        ·have z0:=iy h1 (q12 I hc2 M N O E hc1 S X hc0 W Z)
         have z1:=nb.1 (q1 z0)
         exact q3 Z z0 z1
      ·exact ck p 3 4 6 h1 (q1 H) (kc10 I hc0 hc1 hc2 M N O S E X)
     ·exact ck p 3 4 5 h1 (q1 H) (kc11 I hc0 hc1 hc2 M N O S E T W)
   ·by_cases T:1+2*a.A+p≤a.U+a.V
    ·by_cases W:2*a.A+p≤1+a.R+a.Q
     ·by_cases X:a.R+a.U+a.V≤1+a.A+p
      ·have Y:=io h1 (q11 I hc0 hc2 M N O S T F W X);have Z:=jZ h2 (q8 Y T I H F hc0 M X);have z0:=jQ h3 (q9 Z T Y I E H hc0 M X);have z1:=f4 h4 (q8 T Y Z z0 F H E I);have z2:=jd h5 (q9 z1 I H hc0 M X Y Z z0);exact q2 hc1 z2
      ·have Y:=ip h1 (q10 I hc0 hc2 M N O S F W X)
       have Z:=iF h2 (q8 Y X I E F H hc0 M)
       by_cases z0:2*c.A+p≤c.R+c.U
       ·have z1:=f9 h3 (q7 Y Z F H I E z0)
        by_cases z2:2*g.A+p≤g.U
        ·have z3:=fp h4 (q7 I F Y Z z1 H z2);exact q4 I Z z1 z3
        ·have z3:=fs h4 (q7 I F Y Z z1 z2 H);exact q4 I Z z1 z3
       ·have z1:=fb h3 (q7 Y Z F H I E z0);have z2:=iX h4 (q11 z1 F Y Z H I hc0 hc2 M W z0);have z3:=fi h5 (q7 z1 z2 H I E Y Z);exact q2 hc1 z3
     ·have X:=iq h1 (q10 I hc0 hc2 M N O S T E W)
      by_cases Y:1≤b.D
      ·exact ck p 3 7 5 h2 (q1 H) (kc5 X Y E H W)
      ·exact ck p 4 7 5 h2 (q1 H) (kc5 X Y E H W)
    ·by_cases W:a.U+a.V≤1
     ·by_cases X:2*a.A+p≤a.Q+a.U+a.V
      ·have Y:=ir h1 (q11 I hc0 hc1 hc2 M N O S F W X)
       have:=nb.1 (q1 Y)
       have Z:=mv h2 (q8 Y K H I hc0 hc2 M T)
       have:=nc.1 (q1 Z)
       have z0:=lY h3 (q9 Z E H I hc0 hc2 M T Y)
       have z1:=ng.1 (q1 z0)
       exact q2 z0 z1
      ·exact ck p 3 3 7 h1 (q1 H) (kc10 I hc0 hc1 hc2 M N O S E X)
     ·exact ck p 3 3 6 h1 (q1 H) (kc11 I hc0 hc1 hc2 M N O S E T W)
set_option maxHeartbeats 0 in
lemma h4_sub2_f_f_t_t{p:ℕ}{a b c g k:CVec}(_c:CycH4_2 p a b c g k)(_n5:No5All a b c g k)(hne14:k≠b)(hc0:¬(1≤a.C))(hc1:¬(1≤a.D))(hc2:1≤a.E)(hc3:1≤a.K):False:=by
 have ⟨⟨E,F,h1,h2,h3,h4,h5,H⟩,I,_,_,_,_,_⟩:=_c;have ⟨_,nb,_,_,_⟩:=_n5
 by_cases K:2*a.A+p≤a.V
 ·by_cases M:1+2*a.A+p≤a.R
  ·by_cases N:2*a.A+p≤a.Q
   ·by_cases O:2*a.A+p≤1+a.U
    ·by_cases S:a.U+a.V≤a.A+p
     ·have T:=l5 h1 (q9 I hc0 hc1 hc2 M N S E K)
      by_cases W:2*b.A+p≤b.Q
      ·by_cases X:b.V≤b.A+p
       ·have Y:=lh h2 (q10 T hc2 F I H W E K S X)
        by_cases Z:c.R+c.V≤c.A+p
        ·have z0:=iF h3 (q9 Y T I E H F Z K S);have z1:=f9 h4 (q7 F H Y z0 I E T);have z2:=fp h5 (q11 I H T Y z0 z1 F E hc2 K S);exact q3 F hc0 z2
        ·have z0:=iG h3 (q8 Y T I E H Z K S);exact q3 I Z z0
       ·have Y:=li h2 (q10 T hc2 F I H W X E K S);exact q3 I X Y
      ·by_cases X:b.V≤b.A+p
       ·have Y:=lm h2 (q9 T hc2 I H W E K S X);have Z:=iF h3 (q8 Y T I E H F K S);have z0:=f9 h4 (q8 F H Y Z I E hc2 T);have z1:=fs h5 (q11 I H T Y Z z0 E W X K S);exact q4 F hc0 hc1 z1
       ·have Y:=ln h2 (q10 T hc2 F I H W X E K S);exact q3 I X Y
     ·by_cases T:2*a.A+p≤1
      ·by_cases W:a.V≤a.A+p
       ·have X:=l6 h1 (q11 I hc0 hc1 hc2 M N F S E K W)
        by_cases Y:b.V≤b.A+p
        ·have Z:=iX h2 (q7 X S F I H T Y)
         by_cases z0:2*c.A+p≤c.V
         ·by_cases z1:c.R+c.V≤c.A+p
          ·have z2:=f9 h3 (q8 F X Z H I E z0 z1);have z3:=fp h4 (q10 I F H z0 z2 X Z E K W);exact q7 E H I X Z z2 z3
          ·have z2:=fa h3 (q7 F X Z H I E z1);exact q3 I z1 z2
         ·have z1:=fj h3 (q9 F X Z H I E K W z0);have z2:=iY h4 (q8 z1 X Z F H I T E);exact q7 E H I X Z z1 z2
        ·have Z:=iY h2 (q7 X S F I H T Y);exact q3 I Y Z
       ·have X:=l7 h1 (q9 I hc0 hc1 hc2 M N W F T);exact q3 I W X
      ·have W:=l8 h1 (q10 I hc0 hc1 hc2 M N O K E T)
       by_cases X:2*b.A+p≤b.Q
       ·have Y:=fq h2 (q6 I T W H X E);have Z:=fq h3 (q6 I F H Y E T);have z0:=fq h4 (q6 I F H Z E T);have z1:=fq h5 (q6 I F H z0 E T);exact q4 F H hc0 z1
       ·have Y:=fu h2 (q6 I T W H X E);have Z:=fq h3 (q7 I F H Y W E T);have z0:=fq h4 (q6 I F H Z E T);have z1:=fq h5 (q6 I F H z0 E T);exact q4 F H hc0 z1
    ·have S:=l9 h1 (q9 I hc0 hc1 hc2 M N O K E)
     by_cases T:1≤b.C
     ·by_cases W:2*b.A+p≤b.V
      ·by_cases X:2*b.A+p≤b.Q
       ·have Y:=fq h2 (q8 I T H S X W E O);have Z:=fq h3 (q8 I F H Y E O S T);have z0:=fq h4 (q8 I F H Z E O S T);have z1:=fq h5 (q8 I F H z0 E O S T);exact q4 F H hc0 z1
       ·have Y:=fu h2 (q8 I T H S X W E O);have Z:=fq h3 (q8 I F H Y S E O T);have z0:=fq h4 (q8 I F H Z E O S T);have z1:=fq h5 (q8 I F H z0 E O S T);exact q4 F H hc0 z1
      ·exact ck p 2 8 5 h2 (q1 H) (kc7 I T S E H O W)
     ·by_cases W:2*b.A+p≤b.V
      ·by_cases X:2*b.A+p≤1+b.Q
       ·have Y:=iZ h2 (q8 I T O S H X W E)
        by_cases Z:2*c.A+p≤c.V
        ·have z0:=fx h3 (q5 I Y H S Z);have z1:=fx h4 (q5 I z0 H S Y);exact q5 H I Y z0 z1
        ·exact ck p 2 8 5 h3 (q1 H) (kc5 I Y H S Z)
       ·have Y:=j1 h2 (q8 I T O S H X W E);exact ck p 2 8 5 h3 (q1 H) (kc6 I Y O S E H)
      ·exact ck p 3 8 5 h2 (q1 H) (kc7 I T O S E H W)
   ·by_cases O:2*a.A+p≤1+a.Q+a.U
    ·by_cases S:a.Q+a.U+a.V≤a.A+p
     ·have T:=la h1 (q8 I hc0 hc1 hc2 M S E K)
      have W:=nb.1 (q1 T)
      exact q3 hc2 T W
     ·by_cases T:2*a.A+p≤1+a.U
      ·by_cases W:2*a.A+p≤1
       ·by_cases X:a.V≤a.A+p
        ·have Y:=lb h1 (q11 I hc0 hc1 hc2 M N S W E K X)
         have Z:=iX h2 (q8 Y E H N S F I W)
         by_cases z0:2*c.A+p≤c.V
         ·by_cases z1:c.R+c.V≤c.A+p
          ·have z2:=f9 h3 (q8 F Y Z H I E z0 z1);have z3:=fp h4 (q11 I F H z0 z2 E S Y Z K X);exact q7 E H I Y Z z2 z3
          ·have z2:=fa h3 (q7 F Y Z H I E z1);exact q3 I z1 z2
         ·have z1:=fj h3 (q10 F Y Z H I E S K X z0);have z2:=iY h4 (q9 z1 S Y Z F H I W E);exact q7 E H I Y Z z1 z2
        ·have Y:=lc h1 (q9 I hc0 hc1 hc2 M N X F W);exact q3 I X Y
       ·have X:=ld h1 (q10 I hc0 hc1 hc2 M N T K E W)
        by_cases Y:2*b.A+p≤b.Q
        ·by_cases Z:2*b.A+p≤b.U
         ·have z0:=fq h2 (q7 I W X H Y Z E);have z1:=fq h3 (q6 I F H z0 E W);have z2:=fq h4 (q6 I F H z1 E W);have z3:=fq h5 (q6 I F H z2 E W);exact q4 F H hc0 z3
         ·have z0:=ft h2 (q7 I W X H Y Z E)
          by_cases z1:2*c.A+p≤c.V
          ·have z2:=fu h3 (q8 I X z0 H Z z1 E W);have z3:=fq h4 (q7 I F H z2 z0 E W);have z4:=fq h5 (q6 I F H z3 E W);exact q4 F H hc0 z4
          ·exact ck p 2 8 5 h3 (q1 H) (kc8 I X z0 F H E W z1)
        ·by_cases Z:2*b.A+p≤b.U
         ·have z0:=fu h2 (q7 I W X H Y Z E)
          by_cases z1:2*c.A+p≤c.U
          ·have z2:=fq h3 (q7 I F H z0 z1 E W);have z3:=fq h4 (q6 I F H z2 E W);have z4:=fq h5 (q6 I F H z3 E W);exact q4 F H hc0 z4
          ·have z2:=ft h3 (q7 I F H z0 z1 E W);exact ck p 2 8 5 h4 (q1 H) (kc9 I W X z0 z2 F H E z1)
         ·have z0:=fv h2 (q7 I W X H Y Z E);exact ck p 2 8 5 h3 (q1 H) (kc8 I X z0 F H E W Z)
      ·have W:=le h1 (q10 I hc0 hc1 hc2 M N O T K E)
       by_cases X:1≤b.C
       ·exact ck p 2 8 5 h2 (q1 H) (kc6 I X W E H T)
       ·exact ck p 3 8 5 h2 (q1 H) (kc6 I X T W E H)
    ·have _0:=lf h1 (q8 I hc0 hc1 hc2 M O K E);exact h4x5 _c _n5 hne14 _0
  ·by_cases N:2*a.A+p≤a.R+a.Q
   ·by_cases O:2*a.A+p≤a.Q
    ·by_cases S:2*a.A+p≤1+a.U
     ·by_cases T:a.U+a.V≤a.A+p
      ·have W:=lg h1 (q10 I hc0 hc1 hc2 hc3 M O T E K)
       by_cases X:b.R+b.V≤b.A+p
       ·have Y:=l0 h2 (q9 W hc2 M I H E K T X);have Z:=iz h3 (q6 E I hc2 W Y H);have z0:=fi h4 (q8 Z F H I E W X Y);have z1:=ln h5 (q11 z0 F H I E hc2 W Y Z K T);exact q5 H I hc3 O z1
       ·have Y:=l1 h2 (q7 W hc2 M I H E X);exact q3 I X Y
      ·by_cases W:2*a.A+p≤1
       ·by_cases X:a.V≤a.A+p
        ·have Y:=lh h1 (q11 I hc0 hc1 hc2 hc3 M O T E K X)
         by_cases Z:b.R+b.V≤b.A+p
         ·have z0:=iF h2 (q10 Y T I E H M F Z K X)
          have z1:=f9 h3 (q8 F Y z0 H I E T M)
          by_cases z2:2*g.A+p≤g.U
          ·have z3:=fp h4 (q11 I M Y z0 z1 F H E z2 K X);exact q4 I z0 z1 z3
          ·have z3:=fs h4 (q10 I M Y z0 z1 E z2 H K X);exact q4 I z0 z1 z3
         ·have z0:=iG h2 (q9 Y T I E H M Z K X);exact q3 I Z z0
        ·have Y:=li h1 (q10 I hc0 hc1 hc2 hc3 M O X F W);exact q3 I X Y
       ·have X:=lj h1 (q11 I hc0 hc1 hc2 hc3 M O S K E W)
        by_cases Y:1≤b.K
        ·by_cases Z:2*b.A+p≤b.U
         ·have z0:=fx h2 (q8 I W X Y H M Z E)
          by_cases z1:2*c.A+p≤c.U
          ·have z2:=fx h3 (q5 I z0 Y H z1)
           by_cases z3:2*g.A+p≤g.U
           ·have z4:=fx h4 (q6 I z2 H X z0 z3);exact q5 H I z0 z2 z4
           ·have z4:=fy h4 (q6 I z2 H X z0 z3);exact q5 H I z0 z2 z4
          ·have z2:=fy h3 (q5 I z0 Y H z1);have z3:=fx h4 (q5 I H X z0 z2);have z4:=fy h5 (q6 I z3 H X z0 z2);exact q2 hc1 z4
         ·have z0:=fy h2 (q8 I W X Y H M Z E);have z1:=fy h3 (q7 I X z0 Y H E Z);have z2:=fy h4 (q8 I z0 z1 Y H E X Z);have z3:=fy h5 (q9 I z1 z2 Y z0 H E X Z);exact q2 hc1 z3
        ·by_cases Z:2*b.A+p≤b.R+b.U
         ·have z0:=fd h2 (q8 W X M I H Y Z E)
          by_cases z1:2*c.A+p≤c.U
          ·have z2:=fx h3 (q7 I z0 H X z1 E W);exact q5 H I X z0 z2
          ·have z2:=fy h3 (q7 I z0 H X z1 E W);exact q5 H I X z0 z2
         ·have z0:=fe h2 (q8 W X M I H Y Z E);have z1:=fy h3 (q6 I X z0 H E W);exact ck p 2 8 5 h4 (q1 H) (kc5 I H X z0 z1)
     ·have _0:=lk h1 (q10 I hc0 hc1 hc2 hc3 M O S K E);exact h4x6 _c _n5 hne14 _0
    ·by_cases S:2*a.A+p≤1+a.Q+a.U
     ·by_cases T:a.Q+a.U+a.V≤a.A+p
      ·have W:=ll h1 (q9 I hc0 hc1 hc2 M N T E K)
       have X:=nb.1 (q1 W)
       exact q3 hc2 W X
      ·by_cases W:2*a.A+p≤1+a.U
       ·by_cases X:2*a.A+p≤1
        ·by_cases Y:a.V≤a.A+p
         ·have Z:=lm h1 (q12 I hc0 hc1 hc2 M N O T X E K Y)
          have z0:=iF h2 (q10 Z E H O T I M F K Y)
          by_cases z1:2*c.A+p≤c.R+c.U
          ·have z2:=f9 h3 (q8 F Z z0 H I E z1 M)
           by_cases z3:2*g.A+p≤g.U
           ·have z4:=fp h4 (q11 I M Z z0 z2 F H E z3 K Y);exact q4 I z0 z2 z4
           ·have z4:=fs h4 (q10 I M Z z0 z2 E z3 H K Y);exact q4 I z0 z2 z4
          ·have z2:=fb h3 (q8 F Z z0 H I E M z1);have z3:=iX h4 (q10 z2 M Z z0 F H I X E z1);have z4:=fi h5 (q7 z2 z3 H I E Z z0);exact q3 T Y z4
         ·have Z:=ln h1 (q10 I hc0 hc1 hc2 hc3 M O Y F X);exact q3 I Y Z
        ·have _0:=lo h1 (q11 I hc0 hc1 hc2 M N O W K E X);exact h4x7 _c _n5 hne14 _0
       ·have X:=lp h1 (q11 I hc0 hc1 hc2 M N O S W K E)
        by_cases Y:1≤b.C
        ·by_cases Z:1≤b.K
         ·exact ck p 2 8 5 h2 (q1 H) (kc7 I Y Z E H W X)
         ·exact ck p 2 7 5 h2 (q1 H) (kc8 I Y Z M X E H W)
        ·by_cases Z:1≤b.K
         ·exact ck p 3 8 5 h2 (q1 H) (kc7 I Y W X Z E H)
         ·exact ck p 3 7 5 h2 (q1 H) (kc8 I Y W X Z M E H)
     ·have T:=lq h1 (q9 I hc0 hc1 hc2 M N S K E)
      by_cases W:1≤b.C
      ·by_cases X:2*b.A+p≤b.V
       ·have Y:=fB h2 (q8 I W H M T S X E);exact ck p 3 8 5 h3 (q1 H) (kc8 H M T Y I S E W)
       ·exact ck p 2 8 5 h2 (q1 H) (kc7 I W S T E H X)
      ·by_cases X:1≤b.D
       ·exact ck p 3 8 5 h2 (q1 H) (kc7 I W X S T E H)
       ·by_cases Y:2*b.A+p≤1+b.Q+b.U
        ·have Z:=lp h2 (q9 I W X S T H Y M E);exact ck p 3 7 5 h3 (q1 H) (kc8 H M T Z I W E S)
        ·have Z:=lq h2 (q8 I W X S T H Y E);exact ck p 3 8 5 h3 (q1 H) (kc7 H M T Z I Y E)
   ·by_cases O:2*a.A+p≤1+a.R+a.Q+a.U
    ·by_cases S:2*a.A+p≤1+a.Q+a.U
     ·by_cases T:2*a.A+p≤1+a.U
      ·have W:=lr h1 (q9 I hc0 hc1 hc2 hc3 N T K E)
       by_cases X:1≤b.K
       ·exact ck p 2 8 5 h2 (q1 H) (kc6 I N W X E H)
       ·exact ck p 2 7 5 h2 (q1 H) (kc7 I N W X E H hc3)
      ·have W:=lt h1 (q10 I hc0 hc1 hc2 hc3 N S T K E)
       by_cases X:1≤b.K
       ·exact ck p 2 8 5 h2 (q1 H) (kc9 I N W X E H hc3 S T)
       ·exact ck p 2 7 5 h2 (q1 H) (kc9 I N W X E H hc3 S T)
     ·have T:=lu h1 (q10 I hc0 hc1 hc2 N O S K E hc3)
      by_cases W:1≤b.C
      ·by_cases X:1≤b.K
       ·exact ck p 2 8 5 h2 (q1 H) (kc8 I W X E H S T N)
       ·exact ck p 2 7 5 h2 (q1 H) (kc8 I W X T E H S N)
      ·by_cases X:1≤b.D
       ·by_cases Y:1≤b.K
        ·exact ck p 3 8 5 h2 (q1 H) (kc8 I W X Y E H N T)
        ·exact ck p 3 7 5 h2 (q1 H) (kc8 I W X Y T E H N)
       ·by_cases Y:1≤b.K
        ·exact ck p 4 8 5 h2 (q1 H) (kc9 I W X S T Y E H N)
        ·exact ck p 4 7 5 h2 (q1 H) (kc10 I W X S T Y E H hc3 N)
    ·have S:=lw h1 (q8 I hc0 hc1 hc2 hc3 O K E)
     by_cases T:1≤b.C
     ·by_cases W:1≤b.K
      ·exact ck p 2 8 5 h2 (q1 H) (kc8 I T W E H hc3 O S)
      ·exact ck p 2 7 5 h2 (q1 H) (kc8 I T W S E H hc3 O)
     ·by_cases W:1≤b.D
      ·by_cases X:1≤b.K
       ·exact ck p 3 8 5 h2 (q1 H) (kc9 I T W X E H hc3 O S)
       ·exact ck p 3 7 5 h2 (q1 H) (kc9 I T W X S E H hc3 O)
      ·by_cases X:1≤b.K
       ·exact ck p 4 8 5 h2 (q1 H) (kc9 I T W hc3 S X E H O)
       ·exact ck p 4 7 5 h2 (q1 H) (kc9 I T W hc3 S X E H O)
 ·exact ck p 4 8 5 h1 (q1 H) (kc7 I hc0 hc1 hc2 hc3 E K)
set_option maxHeartbeats 0 in
lemma h4_sub2_f_f_t_f{p:ℕ}{a b c g k:CVec}(_c:CycH4_2 p a b c g k)(_n5:No5All a b c g k)(hne14:k≠b)(hc0:¬(1≤a.C))(hc1:¬(1≤a.D))(hc2:1≤a.E)(hc3:¬(1≤a.K)):False:=by
 have ⟨⟨E,F,h1,h2,h3,h4,h5,H⟩,I,K,_,_,_,_⟩:=_c;have ⟨na,nb,nc,ng,nk⟩:=_n5
 by_cases M:1≤a.I
 ·by_cases N:2*a.A+p≤a.V
  ·by_cases O:1+2*a.A+p≤a.R+a.Q
   ·by_cases S:2*a.A+p≤1+a.R+a.U
    ·by_cases T:a.R+a.U+a.V≤a.A+p
     ·have W:=jU h1 (q9 I hc0 hc1 hc2 O hc3 T E N);have X:=l1 h2 (q6 W F I H E hc2);exact q5 E I hc2 W X
     ·by_cases W:2*a.A+p≤1+a.R
      ·by_cases X:a.R+a.V≤a.A+p
       ·have Y:=jV h1 (q10 I hc0 hc1 hc2 O hc3 T X E N);have Z:=iG h2 (q9 Y T I F H E hc3 N X);exact q4 I hc3 Y Z
       ·have Y:=jW h1 (q9 I hc0 hc1 hc2 O hc3 X F W);exact q3 I X Y
      ·have X:=jX h1 (q10 I hc0 hc1 hc2 O hc3 S N E W)
       by_cases Y:2*b.A+p≤b.R+b.U
       ·have Z:=fd h2 (q7 W X I H Y hc3 E);exact q5 H I hc3 X Z
       ·have Z:=fe h2 (q7 W X I H Y hc3 E);exact q5 H I hc3 X Z
    ·have T:=jY h1 (q9 I hc0 hc1 hc2 O hc3 S N E)
     by_cases W:1≤b.C
     ·by_cases X:2*b.A+p≤b.V
      ·have Y:=fe h2 (q7 W T I H X E S);exact ck p 2 8 5 h3 (q1 H) (kc8 I H hc3 T Y E S W)
      ·exact ck p 2 7 5 h2 (q1 H) (kc7 I W T E H S X)
     ·by_cases X:2*b.A+p≤b.V
      ·have Y:=iI h2 (q7 I W S T H X E);exact ck p 2 7 5 h3 (q1 H) (kc7 I S T Y F H E)
      ·exact ck p 3 7 5 h2 (q1 H) (kc6 I W S T E X)
   ·by_cases S:2*a.A+p≤1+a.R+a.Q+a.U
    ·by_cases T:2*a.A+p≤1+a.R+a.U
     ·by_cases W:a.R+a.U+a.V≤a.A+p
      ·have X:=jZ h1 (q10 I hc0 hc1 hc2 O M N hc3 W E)
       have Y:=jQ h2 (q8 X E H I hc2 O W N)
       have Z:=f4 h3 (q7 E H I hc2 X Y F)
       have z0:=jd h4 (q8 Z I H O W X Y E)
       have:=nk.1 (q1 z0)
       have z1:=ma h5 (q9 z0 I H Z E O W X Y);exact q6 E H I M z0 z1
      ·by_cases X:2*a.A+p≤1+a.R
       ·by_cases Y:a.R+a.V≤a.A+p
        ·have Z:=l0 h1 (q11 I hc0 hc1 hc2 M O hc3 W E N Y)
         have z0:=iz h2 (q6 W Z O I E H)
         by_cases z1:2*c.A+p≤c.U+c.V
         ·by_cases z2:c.R+c.U+c.V≤c.A+p
          ·have z3:=fi h3 (q6 z0 F H I E z2);have z4:=ln h4 (q9 z3 F H I E hc3 Z z0 X);exact q7 E I hc3 Z z0 z3 z4
          ·have z3:=fj h3 (q6 z0 F H I E z2);have z4:=iY h4 (q8 z3 z2 F H I hc3 X z0);exact q4 I z0 z3 z4
         ·have z2:=fi h3 (q6 z0 F H I E z1);have z3:=ln h4 (q9 z2 F H I E hc3 Z z0 X);exact q7 E I hc3 Z z0 z2 z3
        ·have Z:=l1 h1 (q10 I hc0 hc1 hc2 M O hc3 Y F X);exact q3 I Y Z
       ·have Y:=l2 h1 (q11 I hc0 hc1 hc2 M O hc3 T N E X)
        by_cases Z:1≤b.I
        ·by_cases z0:2*b.A+p≤b.V
         ·by_cases z1:1+2*b.A+p≤b.R+b.Q
          ·by_cases z2:2*b.A+p≤b.R+b.U
           ·have z3:=fd h2 (q10 X Y Z I z1 z2 z0 E H O)
            by_cases z4:2*c.A+p≤c.U
            ·have z5:=fx h3 (q8 I z3 H Y z4 E O z1);exact q5 H I Y z3 z5
            ·have z5:=fy h3 (q8 I z3 H Y z4 E O z1);exact q5 H I Y z3 z5
           ·have z3:=fe h2 (q10 X Y Z I z1 z2 z0 E H O)
            by_cases z4:2*c.A+p≤c.V
            ·have z5:=fy h3 (q9 I H hc3 Y z3 z4 E O z1);exact ck p 2 8 5 h4 (q1 H) (kc8 I H Y z3 z5 E O z1)
            ·exact ck p 2 8 5 h3 (q1 H) (kc9 I H hc3 Y z3 E O z1 z4)
          ·by_cases z2:2*b.A+p≤b.R+b.U
           ·have z3:=ff h2 (q9 X Y Z I z1 z2 z0 E H)
            by_cases z4:2*c.A+p≤c.U
            ·have z5:=fx h3 (q10 I z3 H O Y z4 hc3 Z E X)
             by_cases z6:2*g.A+p≤g.U
             ·have z7:=fx h4 (q5 I z5 z3 H z6)
              by_cases z8:2*k.A+p≤k.U
              ·have z9:=fx h5 (q6 I z7 z3 z5 H z8);exact q2 hc0 z9
              ·have z9:=fy h5 (q6 I z7 z3 z5 H z8);exact q2 hc1 z9
             ·have z7:=fy h4 (q5 I z5 z3 H z6);have z8:=fx h5 (q5 I z3 z5 z7 H);exact q2 hc0 z8
            ·have z5:=fy h3 (q10 I z3 H O Y z4 hc3 Z E X);exact ck p 2 8 5 h4 (q1 H) (kc6 I H Y z3 z5 z0)
           ·have z3:=fg h2 (q9 X Y Z I z1 H z2 z0 E);exact ck p 2 8 5 h3 (q1 H) (kc10 I O Y z3 E H X z1 z2 hc3)
         ·exact ck p 2 7 5 h2 (q1 H) (kc7 I X Y Z E hc3 z0)
        ·exact ck p 2 6 5 h2 (q1 H) (kc8 I X Y Z O E H hc3)
     ·have W:=l3 h1 (q10 I hc0 hc1 hc2 O S hc3 T N E)
      by_cases X:1≤b.C
      ·by_cases Y:1≤b.I
       ·by_cases Z:b.V≤0
        ·have z0:=fl h2 (q8 X Y I H W Z hc3 E);exact ck p 3 8 5 h3 (q1 H) (kc9 z0 H I hc3 W Z E T X)
        ·exact ck p 2 7 5 h2 (q1 H) (kc9 I X W Y E H T O Z)
       ·have Z:=f7 h2 (q8 X W Y O H I T E);exact ck p 2 8 5 h3 (q1 H) (kc8 I Z E H T W X Y)
      ·by_cases Y:1≤b.I
       ·by_cases Z:b.V≤0
        ·have z0:=iP h2 (q10 I X T W Y H O hc3 E Z);exact ck p 3 7 5 h3 (q1 H) (kc8 z0 H I hc3 W Z Y E)
        ·exact ck p 3 7 5 h2 (q1 H) (kc9 I X T W Y E H O Z)
       ·have Z:=iD h2 (q8 T W O I H X Y E);exact ck p 2 7 6 h3 (q1 H) (kc7 I Z E H T W Y)
    ·have T:=l4 h1 (q9 I hc0 hc1 hc2 M S hc3 N E)
     by_cases W:1≤b.C
     ·by_cases X:1≤b.I
      ·exact ck p 2 7 5 h2 (q1 H) (kc8 I W T X E H M S)
      ·exact ck p 2 6 5 h2 (q1 H) (kc8 I W T X E H M S)
     ·by_cases X:1≤b.I
      ·exact ck p 3 7 5 h2 (q1 H) (kc8 I W M T X E H S)
      ·exact ck p 3 6 5 h2 (q1 H) (kc8 I W M T X E H S)
  ·exact ck p 4 7 5 h1 (q1 H) (kc8 I hc0 hc1 hc2 hc3 M E N)
 ·by_cases N:1≤a.H
  ·by_cases O:2*a.A+p≤a.V
   ·by_cases S:2*a.A+p≤a.R+a.Q+a.U
    ·by_cases T:a.R+a.Q+a.V≤a.A+p
     ·have W:=jQ h1 (q9 I hc0 hc1 hc2 S hc3 M T O)
      by_cases X:1+2*b.A+p≤b.R+b.U
      ·have Y:=eV h2 (q6 hc2 W F E H X)
       by_cases Z:2*c.A+p≤c.U
       ·have z0:=fo h3 (q9 I Y E Z F H W T O);have z1:=fo h4 (q8 I F H W Y z0 O T);have z2:=fo h5 (q9 I F H z0 z1 T W Y O);exact q3 F hc3 z2
       ·have z0:=fr h3 (q9 I Y E F H W T Z O);have z1:=jf h4 (q10 z0 F H W Y I E O T Z);have z2:=iN h5 (q7 z1 W Y z0 I E H);exact q3 F M z2
      ·have Y:=f4 h2 (q6 hc2 W F E H X)
       have Z:=jd h3 (q7 Y I H T W X E)
       have:=ng.1 (q1 Z)
       have z0:=ma h4 (q8 Z I H Y E T W X);have z1:=jQ h5 (q10 z0 Y Z I E H T W X O);exact q2 hc2 z1
     ·by_cases W:a.A≤0
      ·have X:=jR h1 (q10 I hc0 hc1 hc2 S hc3 M F T W);exact q3 I T X
      ·have X:=jS h1 (q9 I hc0 hc1 hc2 S hc3 M O W)
       by_cases Y:1+2*b.A+p≤b.R+b.U
       ·have Z:=f5 h2 (q9 X F H I hc0 hc3 M Y W)
        by_cases z0:2*c.A+p≤c.U
        ·have z1:=fx h3 (q6 I Z H W X z0)
         by_cases z2:2*g.A+p≤g.U
         ·have z3:=fx h4 (q6 I z1 Z H z2 W)
          by_cases z4:2*k.A+p≤k.U
          ·have z5:=fx h5 (q7 I z3 Z z1 H z4 W);exact q2 hc0 z5
          ·have z5:=fy h5 (q7 I z3 Z z1 H z4 W);exact q2 hc1 z5
         ·have z3:=fy h4 (q6 I z1 Z H z2 W)
          by_cases z4:2*k.A+p≤k.U
          ·have z5:=fx h5 (q7 I Z z1 z3 H z4 W);exact q2 hc0 z5
          ·have z5:=fy h5 (q7 I Z z1 z3 H z4 W);exact q2 hc1 z5
        ·have z1:=fy h3 (q6 I Z H W X z0)
         by_cases z2:1≤g.C
         ·exact ck p 2 8 5 h4 (q1 H) (kc7 I z2 Z z1 H W X)
         ·have z3:=jg h4 (q7 I z2 z1 Z H X W);exact ck p 3 7 5 h5 (q1 H) (kc5 z3 z1 H I W)
       ·have Z:=f6 h2 (q9 X F H I hc0 hc3 M W Y);exact ck p 3 8 5 h3 (q1 H) (kc6 Z Y I H W X)
    ·have T:=jT h1 (q10 I hc0 hc1 hc2 N S hc3 M O E);exact ck p 2 6 5 h2 (q1 H) (kc6 I N T E H S)
   ·exact ck p 4 6 5 h1 (q1 H) (kc9 I hc0 hc1 hc2 hc3 M N E O)
  ·have O:=na.2 (q4 I hc3 M N)
   by_cases S:1+2*a.A+p≤a.V
   ·by_cases T:2*a.A+p≤1+a.R+a.Q+a.U
    ·by_cases W:a.R+a.Q+a.V≤1+a.A+p
     ·have X:=jM h1 (q11 I hc0 hc1 hc3 M N O S F T W)
      have Y:=f4 h2 (q6 S X F E H I)
      have Z:=jd h3 (q7 Y I H hc1 N W X)
      have:=ng.1 (q1 Z)
      have z0:=ma h4 (q9 Z I H Y E hc1 N W X);have z1:=jQ h5 (q11 z0 Y Z I E H hc1 N W X S);exact q2 hc2 z1
     ·have X:=jN h1 (q10 I hc0 hc1 hc3 M N O F T W);exact q3 I W X
    ·have W:=jO h1 (q10 I hc0 hc1 hc3 M N O S E T);exact ck p 2 6 5 h2 (q1 H) (kc5 I W E H T)
   ·by_cases T:a.V≤1
    ·by_cases W:2*a.A+p≤a.U+a.V
     ·have X:=jP h1 (q11 I hc0 hc1 hc2 hc3 M N O F T W)
      have:=nb.1 (q1 X)
      have Y:=lY h2 (q10 X K H I hc0 hc1 hc3 M N S)
      have Z:=nc.1 (q1 Y)
      exact q2 Y Z
     ·exact ck p 4 4 6 h1 (q1 H) (kc10 I hc0 hc1 hc2 hc3 M N O E W)
    ·exact ck p 4 4 5 h1 (q1 H) (kc11 I hc0 hc1 hc2 hc3 M N O E S T)
set_option maxHeartbeats 0 in
lemma h4_sub2_f_f_f{p:ℕ}{a b c g k:CVec}(_c:CycH4_2 p a b c g k)(_n5:No5All a b c g k)(hne14:k≠b)(hc0:¬(1≤a.C))(hc1:¬(1≤a.D))(hc2:¬(1≤a.E)):False:=by
 have ⟨⟨E,F,h1,h2,h3,h4,h5,H⟩,I,K,_,_,_,_⟩:=_c;have ⟨na,nb,nc,ng,nk⟩:=_n5
 have M:=na.1 (q4 I hc0 hc1 hc2)
 by_cases N:1≤a.H
 ·by_cases O:1≤a.K
  ·by_cases S:2*a.A+p≤1+a.V
   ·by_cases T:1+2*a.A+p≤a.R
    ·by_cases W:2*a.A+p≤a.Q
     ·by_cases X:a.U+a.V≤a.A+p
      ·have Y:=mc h1 (q11 I hc0 hc1 hc2 M N T W X E S)
       by_cases Z:2*b.A+p≤b.Q
       ·by_cases z0:b.V≤b.A+p
        ·have z1:=lh h2 (q10 Y N F I H Z hc2 M S z0)
         by_cases z2:c.R+c.V≤c.A+p
         ·have z3:=iF h3 (q10 z1 Y I E H F z2 N S X);have z4:=f9 h4 (q7 F H z1 z3 I E Y);have z5:=fp h5 (q11 I H Y z1 z3 z4 F E N S X);exact q3 F hc0 z5
         ·have z3:=iG h3 (q9 z1 Y I E H z2 N S X);exact q3 I z2 z3
        ·have z1:=li h2 (q10 Y N F I H Z z0 hc2 M S);exact q3 I z0 z1
       ·by_cases z0:b.V≤b.A+p
        ·have z1:=lm h2 (q9 Y N I H Z hc2 M S z0);have z2:=iF h3 (q9 z1 Y I E H F N S X);have z3:=f9 h4 (q8 F H z1 z2 I E N Y);have z4:=fs h5 (q12 I H Y z1 z2 z3 E Z z0 N S X);exact q4 F hc0 hc1 z4
        ·have z1:=ln h2 (q10 Y N F I H Z z0 hc2 M S);exact q3 I z0 z1
      ·have Y:=me h1 (q10 I hc0 hc1 hc2 M T W F X S)
       by_cases Z:b.V≤b.A+p
       ·have z0:=iX h2 (q9 Y X F I H hc2 M S Z)
        by_cases z1:2*c.A+p≤c.V
        ·by_cases z2:c.R+c.V≤c.A+p
         ·have z3:=f9 h3 (q8 F Y z0 H I E z1 z2);have z4:=fp h4 (q8 I F H z1 z3 Y z0 E);exact q7 E H I Y z0 z3 z4
         ·have z3:=fa h3 (q7 F Y z0 H I E z2);exact q3 I z2 z3
        ·have z2:=fj h3 (q7 F Y z0 H I E z1);have z3:=iY h4 (q10 z2 Y z0 F H I hc2 M S E);exact q7 E H I Y z0 z2 z3
       ·have z0:=iY h2 (q9 Y X F I H hc2 M S Z);exact q3 I Z z0
     ·by_cases X:a.Q+a.U+a.V≤a.A+p
      ·have Y:=mf h1 (q10 I hc0 hc1 hc2 M N T X E S)
       have Z:=nb.1 (q1 Y)
       exact q3 N Y Z
      ·have Y:=mg h1 (q9 I hc0 hc1 hc2 M T W X S)
       have Z:=iX h2 (q9 Y X F I H hc2 M S W)
       by_cases z0:2*c.A+p≤c.V
       ·by_cases z1:c.R+c.V≤c.A+p
        ·have z2:=f9 h3 (q9 W Y Z H I E F z0 z1);have z3:=fp h4 (q9 I F H z0 z2 E X Y Z);exact q7 E H I Y Z z2 z3
        ·have z2:=fa h3 (q7 W Y Z H I E z1);exact q3 I z1 z2
       ·have z1:=fj h3 (q8 W Y Z H I E X z0);have z2:=iY h4 (q11 z1 X Y Z F H I hc2 M S E);exact q7 E H I Y Z z1 z2
    ·by_cases W:2*a.A+p≤a.Q
     ·by_cases X:a.U+a.V≤a.A+p
      ·have Y:=mh h1 (q12 I hc0 hc1 hc2 M N O T W X E S)
       by_cases Z:b.R+b.V≤b.A+p
       ·have z0:=l0 h2 (q10 Y N T I H E hc2 M S Z);have z1:=iz h3 (q6 E I N Y z0 H);have z2:=fi h4 (q8 z1 F H I E Y Z z0);have z3:=ln h5 (q12 z2 F H I E N Y z0 z1 hc2 M S);exact q4 F hc2 M z3
       ·have z0:=l1 h2 (q7 Y N T I H E Z);exact q3 I Z z0
      ·have Y:=mi h1 (q10 I hc0 hc1 hc2 M O T W X S)
       by_cases Z:b.R+b.V≤b.A+p
       ·have z0:=iF h2 (q8 Y X I E H T F Z)
        have z1:=f9 h3 (q8 F Y z0 H I E X T)
        by_cases z2:2*g.A+p≤g.U
        ·have z3:=fp h4 (q9 I T Y z0 z1 F H E z2);exact q4 I z0 z1 z3
        ·have z3:=fs h4 (q8 I T Y z0 z1 E z2 H);exact q4 I z0 z1 z3
       ·have z0:=iG h2 (q7 Y X I E H T Z);exact q3 I Z z0
     ·by_cases X:a.Q+a.U+a.V≤a.A+p
      ·have Y:=mj h1 (q11 I hc0 hc1 hc2 M N T O S X E)
       have Z:=nb.1 (q1 Y)
       exact q3 N Y Z
      ·have Y:=ml h1 (q10 I hc0 hc1 hc2 M O T S X W)
       have Z:=iF h2 (q7 Y X I E H T W)
       by_cases z0:2*c.A+p≤c.R+c.U
       ·have z1:=f9 h3 (q9 W Y Z F H I E z0 T)
        by_cases z2:2*g.A+p≤g.U
        ·have z3:=fp h4 (q9 I T Y Z z1 F H E z2);exact q4 I Z z1 z3
        ·have z3:=fs h4 (q8 I T Y Z z1 E z2 H);exact q4 I Z z1 z3
       ·have z1:=fb h3 (q9 W Y Z F H I E T z0);have z2:=iX h4 (q12 z1 T Y Z F H I hc2 M S E z0);have z3:=fi h5 (q7 z1 z2 H I E Y Z);exact q2 hc2 z3
   ·exact ck p 6 8 5 h1 (q1 H) (kc9 I hc0 hc1 hc2 M N O E S)
  ·by_cases S:1≤a.I
   ·by_cases T:2*a.A+p≤1+a.V
    ·by_cases W:1+2*a.A+p≤a.R+a.Q
     ·by_cases X:a.R+a.U+a.V≤a.A+p
      ·have Y:=lZ h1 (q11 I hc0 hc1 hc2 M N W O X E T);have Z:=l1 h2 (q6 Y F I H E N);exact q5 E I N Y Z
      ·have Y:=m0 h1 (q10 I hc0 hc1 hc2 M W O X F T);have Z:=iG h2 (q7 Y X I F H E O);exact q4 I O Y Z
     ·by_cases X:a.R+a.U+a.V≤a.A+p
      ·have Y:=ma h1 (q12 I hc0 hc1 hc2 M W N S T O X E)
       have Z:=jQ h2 (q8 Y E H I N W X T)
       have z0:=f4 h3 (q7 E H I N Y Z F)
       have z1:=jd h4 (q8 z0 I H W X Y Z E)
       have:=nk.1 (q1 z1)
       have z2:=ma h5 (q9 z1 I H z0 E W X Y Z);exact q6 E H I hc2 S z2
      ·have Y:=mb h1 (q10 I hc0 hc1 hc2 M S W O X T)
       have Z:=iz h2 (q6 X Y W I E H)
       by_cases z0:2*c.A+p≤c.U+c.V
       ·by_cases z1:c.R+c.U+c.V≤c.A+p
        ·have z2:=fi h3 (q6 Z F H I E z1);have z3:=ln h4 (q11 z2 F H I E O Y Z hc2 M T);exact q7 E I O Y Z z2 z3
        ·have z2:=fj h3 (q6 Z F H I E z1);have z3:=iY h4 (q9 z2 z1 F H I hc2 M T Z);exact q4 I Z z2 z3
       ·have z1:=fi h3 (q6 Z F H I E z0);have z2:=ln h4 (q11 z1 F H I E O Y Z hc2 M T);exact q7 E I O Y Z z1 z2
    ·exact ck p 6 7 5 h1 (q1 H) (kc10 I hc0 hc1 hc2 M N O S E T)
   ·by_cases T:2*a.A+p≤1+a.V
    ·by_cases W:1+2*a.A+p≤a.R+a.Q+a.U
     ·have X:=lX h1 (q10 I hc0 hc1 hc2 M W O S F T)
      by_cases Y:1+2*b.A+p≤b.R+b.U
      ·have Z:=eV h2 (q5 X F E H Y)
       by_cases z0:2*c.A+p≤c.U
       ·have z1:=fo h3 (q9 I Z E z0 X F H hc2 M);have z2:=fo h4 (q6 I X Z z1 F H);have z3:=fo h5 (q9 I F H z1 z2 hc2 M X Z);exact q3 F hc2 z3
       ·have z1:=fr h3 (q8 I Z E X H hc2 M z0);have z2:=jf h4 (q10 z1 X Z F H I hc2 M T z0);have z3:=iN h5 (q7 z2 X Z z1 I E H);exact q2 N z3
      ·have Z:=f4 h2 (q5 X F E H Y)
       have z0:=jd h3 (q7 Z I H hc2 M X Y)
       have:=ng.1 (q1 z0)
       have z1:=ma h4 (q9 z0 I H Z E hc2 M X Y);have z2:=jQ h5 (q10 z1 Z z0 I E H hc2 M X Y);exact q5 I hc0 hc1 W z2
     ·have X:=lY h1 (q10 I hc0 hc1 hc2 M N O S W T)
      have Y:=nb.1 (q1 X)
      exact q2 X Y
    ·exact ck p 6 6 5 h1 (q1 H) (kc10 I hc0 hc1 hc2 M N O S E T)
 ·by_cases O:1≤a.I
  ·by_cases S:1≤a.K
   ·by_cases T:2*a.A+p≤1+a.U+a.V
    ·by_cases W:1+2*a.A+p≤a.R
     ·by_cases X:a.Q+a.U+a.V≤a.A+p
      ·have Y:=mw h1 (q11 I hc0 hc1 hc2 M N O W X E T)
       have:=nb.1 (q1 Y)
       by_cases Z:2*b.A+p≤b.Q
       ·have z0:=mi h2 (q7 Y F I H Z E O)
        by_cases z1:c.R+c.V≤c.A+p
        ·have z2:=iF h3 (q10 z0 E O Y I H F z1 T X);have z3:=f9 h4 (q8 F H z0 z2 I E O Y);have z4:=fs h5 (q10 I H Y z0 z2 z3 E X O T);exact q4 F hc0 hc1 z4
        ·have z2:=iG h3 (q9 z0 E O Y I H z1 T X);exact q3 I z1 z2
       ·have z0:=ml h2 (q12 Y F I H E O hc1 hc2 M N T Z);have z1:=iF h3 (q9 z0 E O Y I H Z T X);have z2:=fb h4 (q9 Z z0 z1 F H I E Y X);have z3:=iX h5 (q14 z2 H I Y z0 z1 F hc1 hc2 M N T E X);exact q3 I N z3
      ·have Y:=mx h1 (q10 I hc0 hc1 hc2 M N W X F T)
       have Z:=nb.1 (q1 Y)
       exact q3 X Y Z
     ·by_cases X:a.Q+a.U+a.V≤a.A+p
      ·have Y:=my h1 (q12 I hc0 hc1 hc2 M N W O S T X E)
       have:=nb.1 (q1 Y)
       have Z:=ma h2 (q7 Y I H E O W X);have z0:=jQ h3 (q9 Z E O Y I H W X T);have z1:=f4 h4 (q8 E O Y Z z0 F H I);have z2:=jd h5 (q9 z1 I H W X Y Z z0 E);exact q6 E H I N S z2
      ·have Y:=mz h1 (q10 I hc0 hc1 hc2 M N S W X T)
       have Z:=nb.1 (q1 Y)
       exact q3 X Y Z
    ·exact ck p 7 8 6 h1 (q1 H) (kc10 I hc0 hc1 hc2 M N O S E T)
   ·by_cases T:2*a.A+p≤1+a.U+a.V
    ·by_cases W:1+2*a.A+p≤a.R+a.Q
     ·have X:=mu h1 (q10 I hc0 hc1 hc2 M N W S F T)
      by_cases Y:b.R+b.U+b.V≤b.A+p
      ·have Z:=jZ h2 (q9 X I H Y hc1 hc2 M N T);have z0:=jQ h3 (q6 Z X I E H Y);have z1:=f4 h4 (q7 X Z z0 F H E I);have z2:=jd h5 (q8 z1 I H E X Y Z z0);exact q4 H I W z2
      ·have Z:=l1 h2 (q6 X F I H Y E);exact q4 I X Y Z
     ·have X:=mv h1 (q10 I hc0 hc1 hc2 M N O S W T)
      have:=nb.1 (q1 X)
      have Y:=lY h2 (q9 X E H I W hc1 hc2 M N)
      have Z:=nc.1 (q1 Y)
      exact q2 Y Z
    ·exact ck p 7 7 6 h1 (q1 H) (kc10 I hc0 hc1 hc2 M N O S E T)
  ·by_cases S:2*a.A+p≤1+a.Q+a.U+a.V
   ·by_cases T:1+2*a.A+p≤a.R
    ·have W:=mE h1 (q10 I hc0 hc1 hc2 M N O T F S)
     have:=nb.1 (q1 W)
     by_cases X:2*b.A+p≤b.Q
     ·have Y:=mh h2 (q11 W F I H X hc0 hc1 hc2 M N O)
      by_cases Z:c.R+c.V≤c.A+p
      ·have z0:=l0 h3 (q13 Y W H I E hc0 hc1 hc2 M N O S Z);have z1:=iz h4 (q6 W Y z0 H I E);have z2:=fi h5 (q8 z1 F H I E Y Z z0);exact q2 hc2 z2
      ·have z0:=l1 h3 (q6 Y W H I E Z);exact q3 I Z z0
     ·have Y:=mj h2 (q10 W I H hc0 hc1 hc2 M N O X)
      have Z:=nc.1 (q1 Y)
      exact q3 W Y Z
    ·have W:=mF h1 (q10 I hc0 hc1 hc2 M N O K T S)
     have:=nb.1 (q1 W)
     have X:=mv h2 (q11 W E H I T hc0 hc1 hc2 M N O)
     have:=nc.1 (q1 X)
     have Y:=lY h3 (q12 X E H I hc0 hc1 hc2 M N O T W)
     have Z:=ng.1 (q1 Y)
     exact q2 Y Z
   ·exact ck p 8 8 7 h1 (q1 H) (kc10 I hc0 hc1 hc2 M N O K E S)
set_option maxHeartbeats 0 in
lemma h4_sub3_t{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(hc0:1≤a.C):GoalH4 p a:=by
 have ⟨⟨E,F,h1,h2,h3,h4,h5,H⟩,I,_,_,_,_⟩:=_c;have ⟨_,nb,nc,ng,_⟩:=_n5
 by_cases K:2*a.A+p≤a.V
 ·by_cases M:2*a.A+p≤1+a.R
  ·by_cases N:2*a.A+p≤1
   ·by_cases O:2*a.A+p≤a.U
    ·by_cases S:a.V≤a.A+p
     ·have _0:=fR h1 (q7 I hc0 F N O K S);exact h4x8 _c _n5 hne _0
     ·have _0:=fS h1 (q6 I hc0 F N O S);exact h4x9 _c _n5 hne _0
    ·by_cases S:a.U+a.V≤a.A+p
     ·have _0:=fT h1 (q6 I hc0 F N K S);exact h4x11 _c _n5 hne _0
     ·have _0:=fU h1 (q6 I hc0 F N S O);exact h4x12 _c _n5 hne _0
   ·by_cases O:2*a.A+p≤a.Q
    ·by_cases S:2*a.A+p≤a.U
     ·have _0:=fV h1 (q8 I hc0 M O S K E N);exact h4x13 _c _n5 hne _0
     ·have _0:=fW h1 (q8 I hc0 M O S K E N);exact h4x14 _c _n5 hne _0
    ·by_cases S:2*a.A+p≤a.Q+a.U
     ·by_cases T:2*a.A+p≤a.U
      ·have _0:=fX h1 (q8 I hc0 M O T K E N);exact h4x15 _c _n5 hne _0
      ·have W:=fY h1 (q9 I hc0 M O S T K E N)
       by_cases X:1≤b.B
       ·exact ck p 1 8 5 h2 (q1 H) (kc8 X I W E H N T O)
       ·exact ck p 2 8 5 h2 (q1 H) (kc8 X O W I E H N T)
     ·have T:=fZ h1 (q7 I hc0 M S K E N)
      by_cases W:1≤b.B
      ·exact ck p 1 8 5 h2 (q1 H) (kc8 W I T E H N hc0 O)
      ·by_cases X:1≤b.C
       ·exact ck p 2 8 5 h2 (q1 H) (kc9 W X I T E H hc0 S O)
       ·exact ck p 3 8 5 h2 (q1 H) (kc9 W X hc0 T I E H N O)
  ·by_cases N:2*a.A+p≤a.R+a.Q
   ·by_cases O:2*a.A+p≤a.Q
    ·by_cases S:2*a.A+p≤a.U
     ·have _0:=i0 h1 (q7 I hc0 M O S K E);exact h4x17 _c _n5 hne _0
     ·have _0:=i1 h1 (q7 I hc0 M O S K E);exact h4x23 _c _n5 hne _0
    ·by_cases S:2*a.A+p≤a.Q+a.U
     ·by_cases T:2*a.A+p≤a.U
      ·have _0:=i2 h1 (q8 I hc0 M N O T K E);exact h4x24 _c _n5 hne _0
      ·have W:=i3 h1 (q9 I hc0 M N O S T K E)
       by_cases X:1≤b.B
       ·exact ck p 1 8 5 h2 (q1 H) (kc9 X I W E H M N O T)
       ·exact ck p 2 8 5 h2 (q1 H) (kc9 X O W I E H M N T)
     ·have T:=i4 h1 (q8 I hc0 M N S K E O)
      by_cases W:1≤b.B
      ·exact ck p 1 8 5 h2 (q1 H) (kc9 W I T E H M N O hc0)
      ·by_cases X:1≤b.C
       ·exact ck p 2 8 5 h2 (q1 H) (kc10 W X I T E H M N O hc0)
       ·exact ck p 3 8 5 h2 (q1 H) (kc10 W X hc0 T I E H M N O)
   ·by_cases O:2*a.A+p≤a.R+a.Q+a.U
    ·by_cases S:2*a.A+p≤a.Q+a.U
     ·by_cases T:2*a.A+p≤a.U
      ·have W:=i5 h1 (q7 I hc0 N T K E M)
       by_cases X:1≤b.B
       ·exact ck p 1 8 5 h2 (q1 H) (kc8 X I W E H M N hc0)
       ·exact ck p 2 8 5 h2 (q1 H) (kc9 X F W I E H M N hc0)
      ·have W:=i6 h1 (q8 I hc0 N S T K E M)
       by_cases X:1≤b.B
       ·by_cases Y:b.V≤0
        ·by_cases Z:1+2*b.A+p≤b.R
         ·have z0:=dG h2 (q8 X I W Z H Y E M)
          by_cases z1:2*c.A+p≤c.R+c.Q
          ·by_cases z2:2*c.A+p≤c.Q
           ·have z3:=lL h3 (q6 H W z0 M z2 E)
            have z4:=fq h4 (q5 z0 z3 I H W)
            by_cases z5:1≤k.B
            ·have z6:=ds h5 (q5 z5 z4 F H z3);exact q3 H M z6
            ·have z6:=fq h5 (q5 z5 F H z4 z3);exact q2 I z6
           ·have z3:=lN h3 (q7 H W z0 M z1 z2 E);have z4:=ft h4 (q5 z0 z3 I H W);exact ck p 2 8 5 h5 (q1 H) (kc6 H z3 z4 W z0 F)
          ·have z2:=lT h3 (q6 H W z0 M z1 E);exact ck p 2 8 5 h4 (q1 H) (kc4 z0 z2 I H)
         ·have z0:=dI h2 (q7 X I W Z H Y E)
          by_cases z1:2*c.A+p≤1+c.U
          ·have z2:=lT h3 (q8 H W z0 M z1 E X Z);exact ck p 2 8 5 h4 (q1 H) (kc8 z0 z2 I E H W X Z)
          ·have z2:=lU h3 (q8 H W z0 M z1 E X Z);exact ck p 2 8 5 h4 (q1 H) (kc8 H z0 z2 W I E X Z)
        ·exact ck p 1 8 5 h2 (q1 H) (kc8 X I W E H N T Y)
       ·by_cases Y:b.V≤0
        ·by_cases Z:2*b.A+p≤b.R
         ·have z0:=fJ h2 (q9 X N W I Z H Y E M);have z1:=lo h3 (q5 W z0 H I X);have z2:=fy h4 (q3 z0 z1 H);have z3:=jg h5 (q8 W X z0 z1 z2 H Y Z);exact q2 I z3
         ·have z0:=fL h2 (q8 X N W I Z H Y E);have z1:=lp h3 (q6 H W z0 I Z E);exact ck p 2 8 5 h4 (q1 H) (kc6 H z0 z1 W E Z)
        ·exact ck p 2 8 5 h2 (q1 H) (kc8 X N W I E H T Y)
     ·have T:=i7 h1 (q8 I hc0 N O S K E M)
      by_cases W:1≤b.B
      ·exact ck p 1 8 5 h2 (q1 H) (kc8 W I T E H M O S)
      ·exact ck p 2 8 5 h2 (q1 H) (kc9 W N T I E H M O S)
    ·have S:=i8 h1 (q6 I hc0 O K E M)
     by_cases T:1≤b.B
     ·exact ck p 1 8 5 h2 (q1 H) (kc8 T I S E H M hc0 O)
     ·by_cases W:1≤b.C
      ·exact ck p 2 8 5 h2 (q1 H) (kc8 T W I S E H hc0 O)
      ·exact ck p 3 8 5 h2 (q1 H) (kc9 T W hc0 S I E H M O)
 ·by_cases M:a.V≤0
  ·by_cases N:2*a.A+p≤a.U+a.V
   ·by_cases O:2*a.A+p≤1+a.R
    ·by_cases S:2*a.A+p≤1
     ·by_cases T:a.U+a.V≤a.A+p
      ·have W:=i9 h1 (q8 I hc0 F S N T E K)
       by_cases X:2*b.A+p≤b.Q
       ·by_cases Y:b.U+b.V≤b.A+p
        ·have Z:=l5 h2 (q8 W F N I X Y H S)
         by_cases z0:c.V≤c.A+p
         ·have z1:=lm h3 (q8 Z F N W I H S z0);have z2:=iF h4 (q9 z1 Z E I W F H N T);have z3:=f9 h5 (q9 F H z1 z2 E N W Z I);exact q2 I z3
         ·have z1:=ln h3 (q8 Z F N W H I z0 S);have z2:=db h4 (q9 z0 z1 E I W Z F H S);have z3:=fS h5 (q7 z2 F H z1 S E Z);exact q2 I z3
        ·have Z:=l7 h2 (q8 W F N I X Y H S)
         by_cases z0:c.Q+c.V≤c.A+p
         ·have z1:=dp h3 (q7 W Y Z F H S z0)
          have z2:=fR h4 (q7 z1 F H Z S E W)
          by_cases z3:k.V≤k.A+p
          ·have z4:=fo h5 (q8 z2 I Z z1 z3 H N T);exact q2 I z4
          ·have z4:=fp h5 (q9 z2 I F H Z z1 z3 N T);exact q2 I z4
         ·have z1:=dq h3 (q7 W Y Z F H S z0)
          have z2:=dK h4 (q9 z0 z1 F H E W Z N T)
          by_cases z3:k.V≤k.A+p
          ·have z4:=fR h5 (q8 z2 F H W Z z1 S z3);exact q2 I z4
          ·have z4:=fS h5 (q8 z2 F H W Z z1 S z3);exact q2 I z4
       ·by_cases Y:b.Q+b.U+b.V≤b.A+p
        ·have Z:=la h2 (q7 W F N I Y H S)
         have z0:=nc.1 (q1 Z)
         exact q5 F N W Z z0
        ·have Z:=lc h2 (q9 W F N I X E Y H S)
         have z0:=dp h3 (q8 E W X Y Z F H S)
         have z1:=fR h4 (q7 z0 F H Z S E W)
         by_cases z2:k.U+k.V≤k.A+p
         ·have z3:=fr h5 (q6 z1 I z2 H N T);exact q2 I z3
         ·have z3:=fs h5 (q10 z1 I W X Z z0 z2 H N T);exact q2 I z3
      ·have W:=ia h1 (q6 I hc0 F S T K)
       by_cases X:b.V≤b.A+p
       ·have Y:=iQ h2 (q7 W T I F H S X)
        by_cases Z:2*c.A+p≤c.V
        ·by_cases z0:c.V≤c.A+p
         ·have z1:=fo h3 (q6 Y F W H Z z0);have z2:=fo h4 (q7 z1 F H Z W X Y);have z3:=fo h5 (q8 z2 F H z1 I W Y z0);exact q2 I z3
         ·have z1:=fp h3 (q5 Y F W H z0);have z2:=di h4 (q8 z0 z1 F H S W X Y);have z3:=fR h5 (q8 z2 F H z1 S I W Y);exact q2 I z3
        ·have z0:=fH h3 (q6 Y F W H E Z);have z1:=iX h4 (q7 z0 Y F H S W X);have z2:=fj h5 (q8 F H z0 z1 Y E I W);exact q2 I z2
       ·have Y:=iR h2 (q7 W T I F H S X)
        by_cases Z:2*c.A+p≤c.V
        ·by_cases z0:c.V≤c.A+p
         ·have z1:=di h3 (q7 X Y F H S Z z0)
          have z2:=fR h4 (q7 z1 F H Z S W Y)
          by_cases z3:k.V≤k.A+p
          ·have z4:=fo h5 (q6 z2 I z1 z3 H W);exact q2 I z4
          ·have z4:=fp h5 (q7 z2 I F H z1 z3 W);exact q2 I z4
         ·have z1:=dj h3 (q6 X Y F H S z0)
          have z2:=dK h4 (q7 z0 z1 F H I W Y)
          by_cases z3:k.V≤k.A+p
          ·have z4:=fR h5 (q6 z2 F H z1 S z3);exact q2 I z4
          ·have z4:=fS h5 (q6 z2 F H z1 S z3);exact q2 I z4
        ·have z0:=dC h3 (q8 X Y F H S E W Z)
         have z1:=jq h4 (q6 z0 Y F H S W)
         by_cases z2:2*k.A+p≤k.V
         ·by_cases z3:k.V≤k.A+p
          ·have z4:=fo h5 (q8 z1 I z0 F H z2 z3 W);exact q2 I z4
          ·have z4:=fp h5 (q7 z1 I F H z0 z3 W);exact q2 I z4
         ·have z3:=fH h5 (q9 z1 I F H Y z0 E W z2);exact q2 I z3
     ·by_cases T:2*a.A+p≤a.Q
      ·have _0:=ib h1 (q8 I hc0 O T M N E S);exact h4x26 _c _n5 hne _0
      ·have _0:=ic h1 (q8 I hc0 O T M N E S);exact h4x27 _c _n5 hne _0
    ·by_cases S:2*a.A+p≤a.R+a.Q
     ·by_cases T:2*a.A+p≤a.Q
      ·have _0:=id h1 (q7 I hc0 O T M N E);exact h4x28 _c _n5 hne _0
      ·have W:=ie h1 (q8 I hc0 O S T M N E)
       by_cases X:1≤b.D
       ·by_cases Y:2*b.A+p≤b.Q+b.U
        ·by_cases Z:2*b.A+p≤b.U
         ·have z0:=j1 h2 (q9 W X I H O T Z E S);exact ck p 2 8 5 h3 (q1 H) (kc7 H W z0 E O S T)
         ·have z0:=j2 h2 (q10 W X I H O T Y Z E S);exact ck p 2 8 5 h3 (q1 H) (kc8 H W z0 E O S T Z)
        ·have Z:=j3 h2 (q9 W X I H O Y E S T);exact ck p 2 8 5 h3 (q1 H) (kc7 H W Z E O S T)
       ·have Y:=lq h2 (q8 W X I H O T E S)
        by_cases Z:1≤c.C
        ·exact ck p 2 8 5 h3 (q1 H) (kc8 H W Y Z E O S T)
        ·exact ck p 3 8 5 h3 (q1 H) (kc8 H W Y Z O E S T)
     ·have T:=ig h1 (q7 I hc0 S M N E O)
      by_cases W:1≤b.D
      ·exact ck p 3 8 5 h2 (q1 H) (kc8 T W I E H O S hc0)
      ·exact ck p 4 8 5 h2 (q1 H) (kc8 T W hc0 I E H O S)
   ·by_cases O:a.U+a.V≤0
    ·by_cases S:2*a.A+p≤a.Q+a.U+a.V
     ·by_cases T:2*a.A+p≤1+a.R
      ·by_cases W:a.R+a.Q+a.U+a.V≤a.A+p
       ·have X:=ii h1 (q5 I hc0 W E S)
        have:=nb.1 (q1 X)
        have Y:=mE h2 (q6 X I E hc0 F H)
        have:=nc.1 (q1 Y)
        have Z:=mj h3 (q6 Y I X F H W)
        have z0:=ng.1 (q1 Z)
        exact q3 Y Z z0
       ·by_cases X:2*a.A+p≤1
        ·by_cases Y:a.Q+a.U+a.V≤a.A+p
         ·have Z:=ij h1 (q6 I hc0 W Y E S)
          have:=nb.1 (q1 Z)
          by_cases z0:b.Q+b.U+b.V≤b.A+p
          ·have z1:=mw h2 (q4 Z W I z0)
           have:=nc.1 (q1 z1)
           have z2:=ml h3 (q7 z1 F H I Z E W);have z3:=iF h4 (q10 z2 E W Z z1 I F H S Y);have z4:=fb h5 (q9 F H Z z1 z2 z3 E I z0);exact q2 I z4
          ·have z1:=mx h2 (q5 Z I z0 F H)
           have z2:=nc.1 (q1 z1)
           exact q3 z0 z1 z2
         ·have Z:=ik h1 (q6 I hc0 Y F X N)
          have z0:=nb.1 (q1 Z)
          exact q3 Y Z z0
        ·have Y:=il h1 (q8 I hc0 T O S E X M)
         have Z:=nb.1 (q1 Y)
         exact ck p 6 8 5 h2 (q1 H) (kc6 Y Z X I E H)
      ·have W:=im h1 (q7 I hc0 T O S E M)
       have X:=nb.1 (q1 W)
       by_cases Y:1≤b.H
       ·exact ck p 6 8 5 h2 (q1 H) (kc7 W X Y I E H T)
       ·exact ck p 7 8 6 h2 (q1 H) (kc7 W X Y T I E H)
     ·exact ck p 2 9 7 h1 (q1 H) (kc4 I hc0 E S)
    ·exact ck p 2 9 6 h1 (q1 H) (kc5 I hc0 E N O)
  ·exact ck p 2 9 5 h1 (q1 H) (kc5 I hc0 E K M)
set_option maxHeartbeats 0 in
lemma h4_sub3_f_t{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(hc0:¬(1≤a.C))(hc1:1≤a.D):GoalH4 p a:=by
 have ⟨⟨E,F,h1,h2,h3,h4,h5,H⟩,I,_,_,_,_⟩:=_c;have ⟨_,nb,nc,_,_⟩:=_n5
 by_cases K:2*a.A+p≤a.V
 ·by_cases M:2*a.A+p≤a.R
  ·by_cases N:2*a.A+p≤1+a.Q
   ·by_cases O:2*a.A+p≤1
    ·by_cases S:a.V≤a.A+p
     ·have _0:=jj h1 (q8 I hc0 hc1 M F O K S);exact h4x29 _c _n5 hne _0
     ·have _0:=jk h1 (q7 I hc0 hc1 M F O S);exact h4x30 _c _n5 hne _0
    ·by_cases S:2*a.A+p≤a.U
     ·have T:=jl h1 (q9 I hc0 hc1 M N S K E O)
      by_cases W:1≤b.B
      ·by_cases X:2*b.A+p≤b.V
       ·have Y:=ds h2 (q7 W I T H X E O)
        by_cases Z:1≤c.B
        ·have z0:=dM h3 (q5 Z Y H E O)
         by_cases z1:1≤g.B
         ·have z2:=dM h4 (q6 z1 Y z0 E H O);have z3:=dM h5 (q8 H T W Y z0 z2 E O);exact q3 F hc0 z3
         ·have z2:=fV h4 (q7 z1 F H z0 Y E O);have z3:=ds h5 (q7 H T W Y z0 z2 I);exact q2 hc0 z3
        ·have z0:=fV h3 (q5 Z Y H E O)
         by_cases z1:1≤g.B
         ·have z2:=ds h4 (q5 z1 I z0 H Y);have z3:=dM h5 (q6 H T W Y z0 z2);exact q3 F hc0 z3
         ·have z2:=fq h4 (q5 z1 z0 I H Y);have z3:=ds h5 (q7 H T W Y z0 z2 F);exact q2 hc0 z3
       ·exact ck p 1 8 5 h2 (q1 H) (kc7 W I T E H O X)
      ·by_cases X:2*b.A+p≤b.V
       ·have Y:=fq h2 (q7 W T I H X E O)
        by_cases Z:1≤c.B
        ·have z0:=ds h3 (q6 Z Y F H E O)
         by_cases z1:1≤g.B
         ·have z2:=dM h4 (q5 z1 z0 H E O);have z3:=dM h5 (q7 H T Y z0 z2 E O);exact q3 F hc0 z3
         ·have z2:=fV h4 (q5 z1 z0 H E O);have z3:=ds h5 (q6 H T Y z0 z2 I);exact q2 hc0 z3
        ·have z0:=fq h3 (q6 Z F H Y E O)
         by_cases z1:1≤g.B
         ·have z2:=ds h4 (q6 z1 z0 F H E O);have z3:=dM h5 (q7 H T Y z0 z2 E O);exact q3 F hc0 z3
         ·have z2:=fq h4 (q6 z1 F H z0 E O);have z3:=ds h5 (q8 H T Y z0 z2 F E O);exact q2 hc0 z3
       ·exact ck p 2 8 5 h2 (q1 H) (kc7 W T I E H O X)
     ·have _0:=jm h1 (q9 I hc0 hc1 M N S K E O);exact h4x31 _c _n5 hne _0
   ·by_cases O:2*a.A+p≤a.Q+a.U
    ·by_cases S:2*a.A+p≤a.U
     ·have T:=jn h1 (q8 I hc0 hc1 M N S K E)
      by_cases W:1≤b.B
      ·exact ck p 1 8 5 h2 (q1 H) (kc6 W I T E H N)
      ·exact ck p 2 8 5 h2 (q1 H) (kc6 W T I E H N)
     ·have T:=jo h1 (q9 I hc0 hc1 M N O S K E)
      by_cases W:1≤b.B
      ·exact ck p 1 8 5 h2 (q1 H) (kc8 W I T E H N O S)
      ·exact ck p 2 8 5 h2 (q1 H) (kc8 W T I E H N O S)
    ·have S:=jp h1 (q8 I hc0 hc1 M O K E N)
     by_cases T:1≤b.B
     ·exact ck p 1 8 5 h2 (q1 H) (kc6 T I S E H N)
     ·exact ck p 2 8 5 h2 (q1 H) (kc6 T S I E H N)
  ·by_cases N:2*a.A+p≤1+a.R+a.Q
   ·by_cases O:2*a.A+p≤1+a.Q
    ·by_cases S:2*a.A+p≤1
     ·by_cases T:a.V≤a.A+p
      ·have _0:=jq h1 (q8 I hc0 hc1 M F S K T);exact h4x32 _c _n5 hne _0
      ·have _0:=jr h1 (q7 I hc0 hc1 M F S T);exact h4x33 _c _n5 hne _0
     ·by_cases T:2*a.A+p≤a.U
      ·have _0:=js h1 (q9 I hc0 hc1 M O T K E S);exact h4x34 _c _n5 hne _0
      ·have _0:=jt h1 (q9 I hc0 hc1 M O T K E S);exact h4x40 _c _n5 hne _0
    ·by_cases S:2*a.A+p≤a.Q+a.U
     ·by_cases T:2*a.A+p≤a.U
      ·have W:=ju h1 (q9 I hc0 hc1 M N O T K E)
       by_cases X:1≤b.B
       ·exact ck p 1 8 5 h2 (q1 H) (kc6 X I W E H O)
       ·exact ck p 2 8 5 h2 (q1 H) (kc6 X W I E H O)
      ·have W:=jv h1 (q10 I hc0 hc1 M N O S T K E)
       by_cases X:1≤b.B
       ·exact ck p 1 8 5 h2 (q1 H) (kc8 X I W E H O S T)
       ·exact ck p 2 8 5 h2 (q1 H) (kc8 X W I E H O S T)
     ·have T:=jw h1 (q9 I hc0 hc1 M N S K E O)
      by_cases W:1≤b.B
      ·exact ck p 1 8 5 h2 (q1 H) (kc6 W I T E H O)
      ·exact ck p 2 8 5 h2 (q1 H) (kc6 W T I E H O)
   ·by_cases O:2*a.A+p≤a.R+a.Q+a.U
    ·by_cases S:2*a.A+p≤a.Q+a.U
     ·by_cases T:2*a.A+p≤a.U
      ·have _0:=jx h1 (q7 I hc0 hc1 N T K E);exact h4x45 _c _n5 hne _0
      ·have W:=jy h1 (q9 I hc0 hc1 N S T K E O)
       by_cases X:1≤b.B
       ·by_cases Y:b.V≤0
        ·exact ck p 1 8 6 h2 (q1 H) (kc8 X I W E H N O T)
        ·exact ck p 1 8 5 h2 (q1 H) (kc9 X I W E H N O T Y)
       ·by_cases Y:b.V≤0
        ·exact ck p 2 8 6 h2 (q1 H) (kc8 X W I E H N O T)
        ·exact ck p 2 8 5 h2 (q1 H) (kc9 X W I E H N O T Y)
     ·have T:=jz h1 (q8 I hc0 hc1 N O S K E)
      by_cases W:1≤b.B
      ·exact ck p 1 8 5 h2 (q1 H) (kc9 W I T E H N O S M)
      ·exact ck p 2 8 5 h2 (q1 H) (kc10 W hc1 T I E H N O S M)
    ·have S:=jA h1 (q7 I hc0 hc1 O K E N)
     by_cases T:1≤b.B
     ·exact ck p 1 8 5 h2 (q1 H) (kc8 T I S E H N hc1 O)
     ·exact ck p 2 8 5 h2 (q1 H) (kc8 T hc1 S I E H N O)
 ·by_cases M:a.V≤0
  ·by_cases N:2*a.A+p≤a.U+a.V
   ·by_cases O:2*a.A+p≤a.R
    ·by_cases S:2*a.A+p≤1+a.Q
     ·by_cases T:a.Q+a.U+a.V≤a.A+p
      ·have W:=jB h1 (q7 I hc0 hc1 O T E N)
       have:=nb.1 (q1 W)
       by_cases X:2*b.A+p≤b.Q
       ·have Y:=mc h2 (q6 W hc1 I X H T)
        by_cases Z:c.V≤c.A+p
        ·have z0:=lm h3 (q10 Y hc1 W I F H E N T Z);have z1:=iF h4 (q9 z0 Y E I W F H N T);have z2:=f9 h5 (q9 F H z0 z1 E hc1 W Y I);exact q2 I z2
        ·have z0:=ln h3 (q10 Y hc1 W F H I Z E N T);have z1:=db h4 (q10 Z z0 E I W Y F H N T);have z2:=fS h5 (q8 z1 F H z0 E N T Y);exact q2 I z2
       ·have Y:=mf h2 (q7 W hc1 I E H T X)
        have Z:=nc.1 (q1 Y)
        exact q4 hc1 W Y Z
      ·by_cases W:2*a.A+p≤1
       ·by_cases X:a.U+a.V≤a.A+p
        ·have Y:=jC h1 (q9 I hc0 hc1 O F T E N X)
         have Z:=nb.1 (q1 Y)
         exact q3 T Y Z
        ·have _0:=jD h1 (q8 I hc0 hc1 O X F W K);exact h4x46 _c _n5 hne _0
       ·have _0:=jE h1 (q9 I hc0 hc1 O S M N E W);exact h4x47 _c _n5 hne _0
     ·have T:=jF h1 (q8 I hc0 hc1 O S M N E)
      by_cases W:1≤b.D
      ·exact ck p 3 8 5 h2 (q1 H) (kc6 T W I E H S)
      ·by_cases X:1≤b.E
       ·exact ck p 4 8 5 h2 (q1 H) (kc7 T W X I E H S)
       ·have Y:=nb.1 (q3 T W X)
        exact q3 S T Y
    ·by_cases S:2*a.A+p≤1+a.R+a.Q
     ·by_cases T:a.R+a.Q+a.U+a.V≤a.A+p
      ·have W:=jG h1 (q6 I hc0 hc1 T E N)
       have:=nb.1 (q1 W)
       have X:=my h2 (q7 W I H O E hc1 T)
       have:=nc.1 (q1 X)
       have Y:=ma h3 (q8 X I W E hc1 H O T);have Z:=jQ h4 (q9 Y E hc1 W X I H T N);have z0:=f4 h5 (q8 E hc1 W X Y Z F H);exact q2 I z0
      ·by_cases W:2*a.A+p≤1+a.Q
       ·by_cases X:2*a.A+p≤1
        ·by_cases Y:a.U+a.V≤a.A+p
         ·have Z:=jH h1 (q9 I hc0 hc1 O T X E N Y)
          have z0:=nb.1 (q1 Z)
          exact q6 E H O T Z z0
         ·have Z:=jI h1 (q8 I hc0 hc1 O Y F X K)
          by_cases z0:2*b.A+p≤b.V
          ·by_cases z1:b.V≤b.A+p
           ·have z2:=iX h2 (q9 Z Y I H O F X z0 z1)
            have z3:=f9 h3 (q8 F H z0 z2 O Z E I)
            by_cases z4:2*g.A+p≤g.U
            ·have z5:=fp h4 (q9 z3 O Z z2 F H E z4 I);have z6:=di h5 (q8 H I Z z2 z3 z5 F X);exact q2 K z6
            ·have z5:=fs h4 (q8 z3 O Z z2 E z4 H I);have z6:=dE h5 (q10 H I Z z2 z3 z5 F X E z4);exact q7 E hc1 Z z2 z3 z4 z6
           ·have z2:=iY h2 (q8 Z Y I H O F X z1)
            have z3:=da h3 (q9 z1 z2 E H I O Z F X)
            have z4:=fS h4 (q6 z3 Z z2 F H X)
            by_cases z5:2*k.A+p≤k.U
            ·by_cases z6:k.V≤k.A+p
             ·have z7:=di h5 (q7 z4 I F H X z5 z6);exact q2 K z7
             ·have z7:=dj h5 (q7 z4 I F H X z5 z6);exact q4 F H hc0 z7
            ·by_cases z6:k.U+k.V≤k.A+p
             ·have z7:=dk h5 (q6 z4 I F H X z6);exact q5 Z z2 z3 z4 z7
             ·have z7:=dn h5 (q7 z4 I F H X z6 z5);exact q2 I z7
          ·by_cases z1:b.U+b.V≤b.A+p
           ·have z2:=je h2 (q9 Z Y I H O E T X z1)
            have z3:=nc.1 (q1 z2)
            exact q7 E H O T Z z2 z3
           ·have z2:=jf h2 (q10 Z Y I H O z1 F X E z0)
            have z3:=iF h3 (q7 z2 z1 E H I O Z)
            have z4:=f9 h4 (q8 O Z z2 z3 F H E z1)
            by_cases z5:2*k.A+p≤k.U
            ·have z6:=fp h5 (q9 z4 H O Z z2 z3 F E z5);exact q2 I z6
            ·have z6:=fs h5 (q8 z4 H O Z z2 z3 E z5);exact q2 I z6
        ·have _0:=jJ h1 (q9 I hc0 hc1 O W M N E X);exact h4x48 _c _n5 hne _0
       ·have X:=jK h1 (q9 I hc0 hc1 O S W M N E)
        by_cases Y:1≤b.D
        ·exact ck p 3 8 5 h2 (q1 H) (kc6 X Y I E H W)
        ·by_cases Z:1≤b.E
         ·exact ck p 4 8 5 h2 (q1 H) (kc7 X Y Z I E H W)
         ·have z0:=nb.1 (q3 X Y Z)
          exact q3 W X z0
     ·have T:=jL h1 (q7 I hc0 hc1 S M N E)
      by_cases W:1≤b.D
      ·by_cases X:b.V≤0
       ·by_cases Y:2*b.A+p≤1+b.R+b.Q
        ·by_cases Z:2*b.A+p≤1+b.Q
         ·have z0:=jg h2 (q8 T W I H Z X E S)
          by_cases z1:1≤c.D
          ·exact ck p 3 7 5 h3 (q1 H) (kc5 z0 z1 I T H)
          ·exact ck p 4 7 5 h3 (q1 H) (kc5 z0 z1 I T H)
         ·have z0:=jh h2 (q8 T W I H Y Z X E)
          by_cases z1:1≤c.D
          ·exact ck p 3 7 5 h3 (q1 H) (kc9 z0 z1 I T X H E Z S)
          ·exact ck p 4 7 5 h3 (q1 H) (kc9 z0 z1 T I X H E Z S)
        ·have Z:=ji h2 (q7 T W I Y H X E)
         by_cases z0:1≤c.D
         ·exact ck p 3 7 5 h3 (q1 H) (kc8 Z z0 I T X E H Y)
         ·exact ck p 4 7 5 h3 (q1 H) (kc8 Z z0 T I X E H Y)
       ·exact ck p 3 8 5 h2 (q1 H) (kc7 T W I E H S X)
      ·by_cases X:1≤b.E
       ·exact ck p 4 8 5 h2 (q1 H) (kc7 T W X I E H S)
       ·have Y:=nb.1 (q3 T W X)
        exact ck p 6 8 5 h2 (q1 H) (kc8 T W X Y S I E H)
   ·exact ck p 3 9 6 h1 (q1 H) (kc5 I hc0 hc1 E N)
  ·exact ck p 3 9 5 h1 (q1 H) (kc6 I hc0 hc1 E K M)
set_option maxHeartbeats 0 in
lemma h4_sub3_f_f_t{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(hc0:¬(1≤a.C))(hc1:¬(1≤a.D))(hc2:1≤a.E):GoalH4 p a:=by
 have ⟨⟨E,F,h1,h2,h3,h4,h5,H⟩,I,_,_,_,_⟩:=_c;have ⟨_,nb,nc,_,_⟩:=_n5
 by_cases K:2*a.A+p≤a.V
 ·by_cases M:2*a.A+p≤a.R
  ·by_cases N:2*a.A+p≤a.Q
   ·by_cases O:2*a.A+p≤1+a.U
    ·by_cases S:a.U+a.V≤a.A+p
     ·have T:=lx h1 (q9 I hc0 hc1 hc2 M N S E K)
      by_cases W:2*b.A+p≤b.Q
      ·by_cases X:b.V≤b.A+p
       ·have Y:=l6 h2 (q10 T hc2 I W F H E K S X)
        by_cases Z:c.V≤c.A+p
        ·have z0:=iX h3 (q10 Y hc2 T F H I E K S Z);have z1:=fj h4 (q7 F H Y z0 I T E);have z2:=iY h5 (q10 z1 Y z0 F H E K S I T);exact q2 I z2
        ·have z0:=iY h3 (q10 Y hc2 T F H I E K S Z);have z1:=dg h4 (q10 Z z0 E I T Y F H K S);have z2:=jr h5 (q8 z1 Y z0 F H E K S);exact q2 I z2
       ·have Y:=l7 h2 (q10 T hc2 I W X E F H K S)
        by_cases Z:c.Q+c.V≤c.A+p
        ·have z0:=dp h3 (q8 X Y F H E K S Z)
         have z1:=fR h4 (q8 z0 F H Y E K S T)
         by_cases z2:k.V≤k.A+p
         ·have z3:=fo h5 (q8 z1 I Y z0 z2 H K S);exact q2 I z3
         ·have z3:=fp h5 (q9 z1 I F H Y z0 z2 K S);exact q2 I z3
        ·have z0:=dq h3 (q9 X Y F H E K S T Z)
         have z1:=dK h4 (q9 Z z0 F H E T Y K S)
         by_cases z2:k.V≤k.A+p
         ·have z3:=fR h5 (q10 z1 F H T Y z0 E K S z2);exact q2 I z3
         ·have z3:=fS h5 (q10 z1 F H T Y z0 E K S z2);exact q2 I z3
      ·by_cases X:b.V≤b.A+p
       ·have Y:=lb h2 (q9 T hc2 I W E H K S X);have Z:=iX h3 (q9 Y hc2 T F H I E K S);have z0:=fj h4 (q8 F H Y Z I T E hc2);have z1:=iY h5 (q11 z0 hc2 T Y Z F H E K S I);exact q2 I z1
       ·have Y:=lc h2 (q10 T hc2 I W X E F H K S)
        have Z:=dp h3 (q8 X Y F H E K S T)
        have z0:=fR h4 (q8 Z F H Y E K S T)
        by_cases z1:k.V≤k.A+p
        ·have z2:=fo h5 (q9 z0 I T Y Z z1 H K S);exact q2 I z2
        ·have z2:=fp h5 (q10 z0 I F H T Y Z z1 K S);exact q2 I z2
     ·by_cases T:2*a.A+p≤1
      ·by_cases W:a.V≤a.A+p
       ·have X:=ly h1 (q11 I hc0 hc1 hc2 M F N S E K W)
        by_cases Y:b.V≤b.A+p
        ·have Z:=iQ h2 (q7 X S I F H T Y)
         by_cases z0:2*c.A+p≤c.V
         ·by_cases z1:c.V≤c.A+p
          ·have z2:=fo h3 (q8 Z F X H z0 z1 K W);have z3:=fo h4 (q9 z2 F H z0 X Y Z K W);have z4:=fo h5 (q10 z3 F H z2 I X Z z1 K W);exact q2 I z4
          ·have z2:=fp h3 (q7 Z F X H z1 K W);have z3:=di h4 (q8 z1 z2 F H T X Y Z);have z4:=fR h5 (q8 z3 F H z2 T I X Z);exact q2 I z4
         ·have z1:=fH h3 (q8 Z F X H E K W z0);have z2:=iX h4 (q7 z1 Z F H T X Y);have z3:=fj h5 (q8 F H z1 z2 Z E I X);exact q2 I z3
        ·have Z:=iR h2 (q7 X S I F H T Y)
         by_cases z0:2*c.A+p≤c.V
         ·by_cases z1:c.V≤c.A+p
          ·have z2:=di h3 (q7 Y Z F H T z0 z1)
           have z3:=fR h4 (q7 z2 F H z0 T X Z)
           by_cases z4:k.V≤k.A+p
           ·have z5:=fo h5 (q7 z3 I z2 z4 H K W);exact q2 I z5
           ·have z5:=fp h5 (q8 z3 I F H z2 z4 K W);exact q2 I z5
          ·have z2:=dj h3 (q6 Y Z F H T z1)
           have z3:=dK h4 (q9 z1 z2 F H I X Z K W)
           by_cases z4:k.V≤k.A+p
           ·have z5:=fR h5 (q6 z3 F H z2 T z4);exact q2 I z5
           ·have z5:=fS h5 (q6 z3 F H z2 T z4);exact q2 I z5
         ·have z1:=dC h3 (q9 Y Z F H T E K W z0)
          have z2:=jq h4 (q6 z1 Z F H T X)
          by_cases z3:2*k.A+p≤k.V
          ·by_cases z4:k.V≤k.A+p
           ·have z5:=fo h5 (q9 z2 I z1 F H z3 z4 K W);exact q2 I z5
           ·have z5:=fp h5 (q8 z2 I F H z1 z4 K W);exact q2 I z5
          ·have z4:=fH h5 (q10 z2 I F H Z z1 E K W z3);exact q2 I z4
       ·have _0:=lz h1 (q9 I hc0 hc1 hc2 M N W F T);exact h4x50 _c _n5 hne _0
      ·have _0:=lA h1 (q10 I hc0 hc1 hc2 M N O K E T);exact h4x51 _c _n5 hne _0
    ·have _0:=lB h1 (q9 I hc0 hc1 hc2 M N O K E);exact h4x52 _c _n5 hne _0
   ·by_cases O:2*a.A+p≤1+a.Q+a.U
    ·by_cases S:a.Q+a.U+a.V≤a.A+p
     ·have T:=lC h1 (q8 I hc0 hc1 hc2 M S E K)
      have W:=nb.1 (q1 T)
      exact q3 hc2 T W
     ·by_cases T:2*a.A+p≤1+a.U
      ·by_cases W:2*a.A+p≤1
       ·by_cases X:a.V≤a.A+p
        ·have Y:=lD h1 (q11 I hc0 hc1 hc2 M N S W E K X)
         have Z:=iQ h2 (q8 Y E H N S I F W)
         by_cases z0:2*c.A+p≤c.V
         ·by_cases z1:c.V≤c.A+p
          ·have z2:=fo h3 (q8 Z F Y H z0 z1 K X);have z3:=fo h4 (q8 z2 F H z0 Y Z K X);have z4:=fo h5 (q10 z3 F H z2 I Y Z z1 K X);exact q2 I z4
          ·have z2:=fp h3 (q7 Z F Y H z1 K X);have z3:=di h4 (q7 z1 z2 F H W Y Z);have z4:=fR h5 (q8 z3 F H z2 W I Y Z);exact q2 I z4
         ·have z1:=fH h3 (q8 Z F Y H E K X z0);have z2:=iX h4 (q6 z1 Z F H W Y);have z3:=fj h5 (q8 F H z1 z2 Z E I Y);exact q2 I z3
        ·have _0:=lE h1 (q9 I hc0 hc1 hc2 M N X F W);exact h4x53 _c _n5 hne _0
       ·have _0:=lF h1 (q10 I hc0 hc1 hc2 M N T K E W);exact h4x54 _c _n5 hne _0
      ·have W:=lG h1 (q10 I hc0 hc1 hc2 M N O T K E)
       by_cases X:1≤b.B
       ·exact ck p 1 8 5 h2 (q1 H) (kc6 X I W E H T)
       ·by_cases Y:1≤b.C
        ·exact ck p 2 8 5 h2 (q1 H) (kc7 X Y I W E H T)
        ·exact ck p 3 8 5 h2 (q1 H) (kc7 X Y T W I E H)
    ·have _0:=lH h1 (q8 I hc0 hc1 hc2 M O K E);exact h4x56 _c _n5 hne _0
  ·by_cases N:2*a.A+p≤a.R+a.Q
   ·by_cases O:2*a.A+p≤a.Q
    ·by_cases S:2*a.A+p≤1+a.U
     ·by_cases T:a.U+a.V≤a.A+p
      ·have W:=lI h1 (q9 I hc0 hc1 hc2 M O T E K)
       by_cases X:b.U+b.V≤b.A+p
       ·have Y:=lg h2 (q9 W hc2 I H M E X K T);have Z:=l0 h3 (q8 Y hc2 W F H I E X);have z0:=iz h4 (q6 E hc2 W Y Z I);have z1:=fi h5 (q8 z0 F H E W X Y Z);exact q2 I z1
       ·have Y:=li h2 (q10 W hc2 I H M E X F K T)
        have Z:=db h3 (q9 H W X Y I F E K T)
        have z0:=fU h4 (q8 Z F H Y E K T W)
        by_cases z1:2*k.A+p≤k.V
        ·by_cases z2:k.Q+k.V≤k.A+p
         ·have z3:=dp h5 (q9 z0 I E F H K T z1 z2);exact q2 hc2 z3
         ·have z3:=dq h5 (q9 z0 I E F H K T Z z2);exact q2 hc2 z3
        ·have z2:=dD h5 (q9 z0 I E F H K T Z z1);exact q2 hc2 z2
      ·by_cases W:2*a.A+p≤1
       ·by_cases X:a.V≤a.A+p
        ·have Y:=lJ h1 (q10 I hc0 hc1 hc2 M O T E K X)
         by_cases Z:b.V≤b.A+p
         ·have z0:=iX h2 (q8 Y T I H M F W Z)
          have z1:=f9 h3 (q7 F Y z0 H M E I)
          by_cases z2:2*g.A+p≤g.U
          ·have z3:=fp h4 (q11 z1 M Y z0 F H E z2 I K X);have z4:=di h5 (q8 H I Y z0 z1 z3 F W);have:=fR h1 (q10 I F z3 z4 W E K T X hc2);exact q4 F hc0 z3 z4
          ·have z3:=fs h4 (q10 z1 M Y z0 E z2 H I K X);have z4:=dE h5 (q10 H I Y z0 z1 z3 F W E z2);exact q2 hc2 z4
         ·have z0:=iY h2 (q8 Y T I H M F W Z)
          have z1:=da h3 (q9 Z z0 E H I M Y F W)
          have z2:=fS h4 (q6 z1 Y z0 F H W)
          by_cases z3:2*k.A+p≤k.U
          ·by_cases z4:k.V≤k.A+p
           ·have z5:=di h5 (q7 z2 I F H W z3 z4);have:=fR h1 (q10 I z2 z5 F W E K T X hc2);exact q3 hc0 z2 z5
           ·have z5:=dj h5 (q7 z2 I F H W z3 z4);exact q4 F H hc0 z5
          ·by_cases z4:k.U+k.V≤k.A+p
           ·have z5:=dk h5 (q6 z2 I F H W z4);exact q3 hc1 z2 z5
           ·have z5:=dn h5 (q7 z2 I F H W z4 z3);exact q2 I z5
        ·have _0:=lK h1 (q9 I hc0 hc1 hc2 M O X F W);exact h4x58 _c _n5 hne _0
       ·have _0:=lL h1 (q10 I hc0 hc1 hc2 M O S K E W);exact h4x59 _c _n5 hne _0
     ·have _0:=lM h1 (q9 I hc0 hc1 hc2 M O S K E);exact h4x65 _c _n5 hne _0
    ·by_cases S:2*a.A+p≤1+a.Q+a.U
     ·by_cases T:2*a.A+p≤1+a.U
      ·have _0:=lN h1 (q10 I hc0 hc1 hc2 M N O T K E);exact h4x66 _c _n5 hne _0
      ·have W:=lO h1 (q11 I hc0 hc1 hc2 M N O S T K E)
       by_cases X:1≤b.B
       ·exact ck p 1 8 5 h2 (q1 H) (kc9 X I W E H M N O T)
       ·by_cases Y:1≤b.C
        ·exact ck p 2 8 5 h2 (q1 H) (kc7 X Y I W E H T)
        ·exact ck p 3 8 5 h2 (q1 H) (kc10 X Y T W I E H M N O)
     ·have T:=lP h1 (q9 I hc0 hc1 hc2 M N S K E)
      by_cases W:1≤b.B
      ·exact ck p 1 8 5 h2 (q1 H) (kc8 W I T E H M N S)
      ·by_cases X:1≤b.C
       ·exact ck p 2 8 5 h2 (q1 H) (kc9 W X I T E H M N S)
       ·exact ck p 3 8 5 h2 (q1 H) (kc9 W X M N T I E H S)
   ·by_cases O:2*a.A+p≤1+a.R+a.Q+a.U
    ·by_cases S:a.R+a.Q+a.U+a.V≤a.A+p
     ·have T:=lQ h1 (q7 I hc0 hc1 hc2 S E K)
      have:=nb.1 (q1 T)
      have W:=mj h2 (q7 T hc2 I H M E S)
      have X:=nc.1 (q1 W)
      exact q4 hc2 T W X
     ·by_cases T:2*a.A+p≤1+a.Q+a.U
      ·by_cases W:2*a.A+p≤1+a.U
       ·by_cases X:2*a.A+p≤1
        ·by_cases Y:a.V≤a.A+p
         ·have Z:=lR h1 (q10 I hc0 hc1 hc2 N S X E K Y)
          have z0:=jf h2 (q9 Z E H N S I M F X)
          have z1:=iN h3 (q8 z0 E N S Z H I M)
          have z2:=iF h4 (q9 z1 E S Z z0 H M K Y)
          by_cases z3:2*k.A+p≤k.R+k.U
          ·have z4:=f9 h5 (q9 H M Z z0 z1 z2 F E z3);exact q2 I z4
          ·have z4:=fb h5 (q9 H M Z z0 z1 z2 F E z3);exact q2 I z4
         ·have Z:=lS h1 (q8 I hc0 hc1 hc2 N Y F X)
          by_cases z0:b.Q+b.U+b.V≤b.A+p
          ·have z1:=dD h2 (q9 Y Z I F H X z0 E N)
           have z2:=nc.1 (q1 z1)
           exact q4 F Z z1 z2
          ·have z1:=dE h2 (q9 Y Z I F H X z0 E N)
           have z2:=jq h3 (q7 z1 z0 F H X N Z)
           by_cases z3:2*g.A+p≤g.V
           ·by_cases z4:g.V≤g.A+p
            ·have z5:=fo h4 (q9 z2 I z0 z1 F H z3 z4 Z);have z6:=fp h5 (q6 z5 F H z3 z2 Z);exact q2 I z6
            ·have z5:=fp h4 (q8 z2 I F H z0 z1 z4 Z);have z6:=dj h5 (q6 z4 z5 F H X z2);exact q4 F H hc0 z6
           ·by_cases z4:g.U+g.V≤g.A+p
            ·have z5:=fG h4 (q9 z2 I z0 z1 z4 E H Z z3);have z6:=ln h5 (q8 z5 z0 z1 z2 F H I X);exact q2 I z6
            ·have z5:=fH h4 (q8 z2 I F H z4 E Z z3);have z6:=iY h5 (q7 z5 z4 F H I z2 X);exact q2 I z6
        ·have _0:=lT h1 (q9 I hc0 hc1 hc2 N W K E X);exact h4x69 _c _n5 hne _0
       ·have X:=lU h1 (q9 I hc0 hc1 hc2 N T W K E)
        by_cases Y:1≤b.B
        ·by_cases Z:b.V≤0
         ·by_cases z0:1+2*b.A+p≤b.R
          ·have z1:=dG h2 (q8 Y I X z0 H Z E W)
           by_cases z2:2*c.A+p≤c.R+c.Q
           ·by_cases z3:2*c.A+p≤c.Q
            ·have z4:=lL h3 (q6 H X z1 W z3 E)
             have z5:=fq h4 (q5 z1 z4 I H X)
             by_cases z6:1≤k.B
             ·have z7:=ds h5 (q5 z6 z5 F H z4);exact q2 hc0 z7
             ·have z7:=fq h5 (q5 z6 F H z5 z4);exact q2 I z7
            ·have z4:=lN h3 (q7 H X z1 W z2 z3 E);have z5:=ft h4 (q5 z1 z4 I H X);exact ck p 2 8 5 h5 (q1 H) (kc6 H z4 z5 X z1 F)
           ·have z3:=lT h3 (q6 H X z1 W z2 E);exact ck p 2 8 5 h4 (q1 H) (kc4 z1 z3 I H)
          ·have z1:=dI h2 (q8 Y I X z0 H Z E W)
           by_cases z2:2*c.A+p≤1+c.U
           ·have z3:=lT h3 (q6 H X z1 W z2 E);exact ck p 2 8 5 h4 (q1 H) (kc4 z1 z3 I H)
           ·have z3:=lU h3 (q6 H X z1 W z2 E);exact ck p 2 8 5 h4 (q1 H) (kc7 H z1 z3 X I E z2)
         ·exact ck p 1 8 5 h2 (q1 H) (kc8 Y I X E H N W Z)
        ·by_cases Z:1≤b.C
         ·by_cases z0:b.V≤0
          ·have z1:=fL h2 (q9 Y Z I X H N W z0 E);have z2:=lp h3 (q8 H X z1 W I Y E Z);exact ck p 3 7 5 h4 (q1 H) (kc9 H X Y z1 z2 W I E Z)
          ·exact ck p 2 8 5 h2 (q1 H) (kc9 Y Z I X E H W N z0)
         ·have z0:=jg h2 (q9 Y Z W X I H M N E);exact ck p 4 7 5 h3 (q1 H) (kc5 H X z0 I Y)
      ·have W:=lV h1 (q9 I hc0 hc1 hc2 N O T K E)
       by_cases X:1≤b.B
       ·exact ck p 1 8 5 h2 (q1 H) (kc7 X I W E H T M)
       ·by_cases Y:1≤b.C
        ·exact ck p 2 8 5 h2 (q1 H) (kc8 X Y I W E H T M)
        ·by_cases Z:1≤b.D
         ·exact ck p 3 8 5 h2 (q1 H) (kc9 X Y Z I W E H T M)
         ·exact ck p 4 8 5 h2 (q1 H) (kc9 X Y Z T W I E H M)
    ·have S:=lW h1 (q7 I hc0 hc1 hc2 O K E)
     by_cases T:1≤b.B
     ·exact ck p 1 8 5 h2 (q1 H) (kc6 T I S E H O)
     ·by_cases W:1≤b.C
      ·exact ck p 2 8 5 h2 (q1 H) (kc7 T W I S E H O)
      ·by_cases X:1≤b.D
       ·exact ck p 3 8 5 h2 (q1 H) (kc8 T W X I S E H O)
       ·by_cases Y:1≤b.E
        ·exact ck p 4 8 5 h2 (q1 H) (kc9 T W X Y I S E H O)
        ·have Z:=nb.1 (q4 T W X Y)
         exact q3 O S Z
 ·exact ck p 4 9 5 h1 (q1 H) (kc6 I hc0 hc1 hc2 E K)
set_option maxHeartbeats 0 in
lemma h4_sub3_f_f_f{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(hc0:¬(1≤a.C))(hc1:¬(1≤a.D))(hc2:¬(1≤a.E)):GoalH4 p a:=by
 have ⟨⟨E,F,h1,h2,h3,h4,h5,H⟩,I,_,_,_,_⟩:=_c;have ⟨na,nb,nc,ng,nk⟩:=_n5
 have K:=na.1 (q4 I hc0 hc1 hc2)
 by_cases M:1≤a.H
 ·by_cases N:2*a.A+p≤1+a.V
  ·by_cases O:2*a.A+p≤a.R
   ·by_cases S:2*a.A+p≤a.Q
    ·by_cases T:a.U+a.V≤a.A+p
     ·have W:=mm h1 (q11 I hc0 hc1 hc2 K M O S T E N)
      by_cases X:2*b.A+p≤b.Q
      ·by_cases Y:b.V≤b.A+p
       ·have Z:=l6 h2 (q10 W M I X F H hc2 K N Y)
        by_cases z0:c.V≤c.A+p
        ·have z1:=iX h3 (q10 Z M W F H I hc2 K N z0);have z2:=fj h4 (q7 F H Z z1 I W E);have z3:=iY h5 (q11 z2 Z z1 F H hc2 K N E I W);exact q2 I z3
        ·have z1:=iY h3 (q10 Z M W F H I hc2 K N z0);have z2:=dg h4 (q11 z0 z1 E I W Z F H hc2 K N);have z3:=jr h5 (q8 z2 Z z1 F H hc2 K N);exact q2 I z3
       ·have Z:=l7 h2 (q10 W M I X Y F H hc2 K N)
        by_cases z0:c.Q+c.V≤c.A+p
        ·have z1:=dp h3 (q8 Y Z F H hc2 K N z0)
         have z2:=fR h4 (q9 z1 F H Z hc2 K N E W)
         by_cases z3:k.V≤k.A+p
         ·have z4:=fo h5 (q9 z2 I Z z1 z3 H M N T);exact q2 I z4
         ·have z4:=fp h5 (q10 z2 I F H Z z1 z3 M N T);exact q2 I z4
        ·have z1:=dq h3 (q9 Y Z F H hc2 K N W z0)
         have z2:=dK h4 (q10 z0 z1 F H E W Z M N T)
         by_cases z3:k.V≤k.A+p
         ·have z4:=fR h5 (q10 z2 F H W Z z1 hc2 K N z3);exact q2 I z4
         ·have z4:=fS h5 (q10 z2 F H W Z z1 hc2 K N z3);exact q2 I z4
      ·by_cases Y:b.V≤b.A+p
       ·have Z:=lb h2 (q9 W M I X H hc2 K N Y);have z0:=iX h3 (q9 Z M W F H I hc2 K N);have z1:=fj h4 (q8 F H Z z0 I W E M);have z2:=iY h5 (q12 z1 M W Z z0 F H hc2 K N E I);exact q2 I z2
       ·have Z:=lc h2 (q10 W M I X Y F H hc2 K N)
        have z0:=dp h3 (q9 Y Z F H hc2 K N E W)
        have z1:=fR h4 (q9 z0 F H Z hc2 K N E W)
        by_cases z2:k.V≤k.A+p
        ·have z3:=fo h5 (q10 z1 I W Z z0 z2 H M N T);exact q2 I z3
        ·have z3:=fp h5 (q11 z1 I F H W Z z0 z2 M N T);exact q2 I z3
     ·have W:=mn h1 (q10 I hc0 hc1 hc2 K O F S T N)
      by_cases X:b.V≤b.A+p
      ·have Y:=iQ h2 (q9 W T I F H hc2 K N X)
       by_cases Z:2*c.A+p≤c.V
       ·by_cases z0:c.V≤c.A+p
        ·have z1:=fo h3 (q6 Y F W H Z z0);have z2:=fo h4 (q7 z1 F H Z W X Y);have z3:=fo h5 (q8 z2 F H z1 I W Y z0);exact q2 I z3
        ·have z1:=fp h3 (q5 Y F W H z0);have z2:=di h4 (q10 z0 z1 F H hc2 K N W X Y);have z3:=fR h5 (q10 z2 F H z1 hc2 K N I W Y);exact q2 I z3
       ·have z0:=fH h3 (q6 Y F W H E Z);have z1:=iX h4 (q9 z0 Y F H hc2 K N W X);have z2:=fj h5 (q8 F H z0 z1 Y E I W);exact q2 I z2
      ·have Y:=iR h2 (q9 W T I F H hc2 K N X)
       by_cases Z:2*c.A+p≤c.V
       ·by_cases z0:c.V≤c.A+p
        ·have z1:=di h3 (q9 X Y F H hc2 K N Z z0)
         have z2:=fR h4 (q9 z1 F H Z hc2 K N W Y)
         by_cases z3:k.V≤k.A+p
         ·have z4:=fo h5 (q6 z2 I z1 z3 H W);exact q2 I z4
         ·have z4:=fp h5 (q7 z2 I F H z1 z3 W);exact q2 I z4
        ·have z1:=dj h3 (q8 X Y F H hc2 K N z0)
         have z2:=dK h4 (q7 z0 z1 F H I W Y)
         by_cases z3:k.V≤k.A+p
         ·have z4:=fR h5 (q8 z2 F H z1 hc2 K N z3);exact q2 I z4
         ·have z4:=fS h5 (q8 z2 F H z1 hc2 K N z3);exact q2 I z4
       ·have z0:=dC h3 (q10 X Y F H hc2 K N E W Z)
        have z1:=jq h4 (q8 z0 Y F H hc2 K N W)
        by_cases z2:2*k.A+p≤k.V
        ·by_cases z3:k.V≤k.A+p
         ·have z4:=fo h5 (q8 z1 I z0 F H z2 z3 W);exact q2 I z4
         ·have z4:=fp h5 (q7 z1 I F H z0 z3 W);exact q2 I z4
        ·have z3:=fH h5 (q9 z1 I F H Y z0 E W z2);exact q2 I z3
    ·by_cases T:a.Q+a.U+a.V≤a.A+p
     ·have W:=mo h1 (q10 I hc0 hc1 hc2 K M O T E N)
      have X:=nb.1 (q1 W)
      exact q3 M W X
     ·have W:=mp h1 (q10 I hc0 hc1 hc2 K O F T N S)
      have X:=iQ h2 (q9 W T I F H hc2 K N S)
      by_cases Y:2*c.A+p≤c.V
      ·by_cases Z:c.V≤c.A+p
       ·have z0:=fo h3 (q8 X S W E F H Y Z);have z1:=fo h4 (q6 z0 F H Y W X);have z2:=fo h5 (q8 z1 F H z0 I W X Z);exact q2 I z2
       ·have z0:=fp h3 (q7 X S W F H E Z);have z1:=di h4 (q9 Z z0 F H hc2 K N W X);have z2:=fR h5 (q10 z1 F H z0 hc2 K N I W X);exact q2 I z2
      ·have Z:=fH h3 (q7 X S W F H E Y);have z0:=iX h4 (q8 Z X F H hc2 K N W);have z1:=fj h5 (q8 F H Z z0 X E I W);exact q2 I z1
   ·by_cases S:2*a.A+p≤a.R+a.Q
    ·by_cases T:a.R+a.U+a.V≤a.A+p
     ·have W:=mq h1 (q11 I hc0 hc1 hc2 K M S N O T E)
      by_cases X:b.U+b.V≤b.A+p
      ·have Y:=lg h2 (q10 W M I H O E X hc2 K N);have Z:=l0 h3 (q8 Y M W F H I E X);have z0:=iz h4 (q6 E M W Y Z I);have z1:=fi h5 (q8 z0 F H E W X Y Z);exact q2 I z1
      ·have Y:=li h2 (q11 W M I H O E X F hc2 K N)
       have Z:=db h3 (q10 W X Y H I F hc2 K N E)
       have z0:=fU h4 (q8 Z F H Y hc2 K N W)
       by_cases z1:2*k.A+p≤k.V
       ·by_cases z2:k.Q+k.V≤k.A+p
        ·have z3:=dp h5 (q9 z0 I F H hc2 K N z1 z2);exact q2 T z3
        ·have z3:=dq h5 (q9 z0 I F H hc2 K N Z z2);exact q2 T z3
       ·have z2:=dD h5 (q12 z0 I F H hc2 K N Z z1 E M T);exact q3 K z0 z2
     ·have W:=mr h1 (q9 I hc0 hc1 hc2 K O S N T)
      by_cases X:b.V≤b.A+p
      ·have Y:=iX h2 (q10 W T I H O F hc2 K N X)
       have Z:=f9 h3 (q6 O W Y H E I)
       by_cases z0:2*g.A+p≤g.U
       ·have z1:=fp h4 (q9 Z O W Y F H E z0 I);have z2:=di h5 (q10 H I W Y Z z1 F hc2 K N);exact q3 F hc2 z2
       ·have z1:=fs h4 (q8 Z O W Y E z0 H I);have z2:=dE h5 (q12 H I W Y Z z1 F hc2 K N E z0);exact q4 F hc1 z1 z2
      ·have Y:=iY h2 (q10 W T I H O F hc2 K N X)
       have Z:=da h3 (q11 X Y E H I O W F hc2 K N)
       have z0:=fS h4 (q8 Z W Y F H hc2 K N)
       by_cases z1:2*k.A+p≤k.U
       ·by_cases z2:k.V≤k.A+p
        ·have z3:=di h5 (q9 z0 I F H hc2 K N z1 z2);exact q3 F hc2 z3
        ·have z3:=dj h5 (q9 z0 I F H hc2 K N z1 z2);exact q4 F H hc0 z3
       ·by_cases z2:k.U+k.V≤k.A+p
        ·have z3:=dk h5 (q8 z0 I F H hc2 K N z2);exact q3 hc1 z0 z3
        ·have z3:=dn h5 (q9 z0 I F H hc2 K N z2 z1);exact q2 I z3
    ·by_cases T:a.R+a.Q+a.U+a.V≤a.A+p
     ·have W:=ms h1 (q9 I hc0 hc1 hc2 K M T E N)
      have:=nb.1 (q1 W)
      have X:=mj h2 (q7 W M I H O E T)
      have Y:=nc.1 (q1 X)
      exact q4 M W X Y
     ·have W:=mt h1 (q9 I hc0 hc1 hc2 K O T N S)
      have X:=jf h2 (q11 W T I H O E S F hc2 K N)
      have Y:=iN h3 (q8 X E S T W H I O)
      have Z:=iF h4 (q7 Y E T W X H O)
      by_cases z0:2*k.A+p≤k.R+k.U
      ·have z1:=f9 h5 (q9 H O W X Y Z F E z0);exact q2 I z1
      ·have z1:=fb h5 (q9 H O W X Y Z F E z0);exact q2 I z1
  ·exact ck p 6 9 5 h1 (q1 H) (kc8 I hc0 hc1 hc2 K M E N)
 ·by_cases N:1≤a.I
  ·by_cases O:2*a.A+p≤1+a.U+a.V
   ·by_cases S:2*a.A+p≤a.R
    ·by_cases T:a.Q+a.U+a.V≤a.A+p
     ·have W:=mA h1 (q11 I hc0 hc1 hc2 K M N S T E O)
      have:=nb.1 (q1 W)
      by_cases X:2*b.A+p≤b.Q
      ·have Y:=mc h2 (q6 W N I X H T)
       by_cases Z:c.V≤c.A+p
       ·have z0:=lm h3 (q12 Y N W I F H hc1 hc2 K M O Z);have z1:=iF h4 (q10 z0 Y E I W F H N O T);have z2:=f9 h5 (q9 F H z0 z1 E N W Y I);exact q2 I z2
       ·have z0:=ln h3 (q12 Y N W F H I Z hc1 hc2 K M O);have z1:=db h4 (q13 Z z0 E I W Y F H hc1 hc2 K M O);have z2:=fS h5 (q11 z1 F H z0 hc1 hc2 K M O E Y);exact q2 I z2
      ·have Y:=mf h2 (q7 W N I E H T X)
       have Z:=nc.1 (q1 Y)
       exact q4 N W Y Z
     ·have W:=mB h1 (q10 I hc0 hc1 hc2 K M S F T O)
      have X:=nb.1 (q1 W)
      exact q3 T W X
    ·by_cases T:a.R+a.Q+a.U+a.V≤a.A+p
     ·have W:=mC h1 (q10 I hc0 hc1 hc2 K M N T E O)
      have:=nb.1 (q1 W)
      have X:=my h2 (q7 W I H S E N T)
      have:=nc.1 (q1 X)
      have Y:=ma h3 (q8 X I W E N H S T);have Z:=jQ h4 (q9 Y E N W X I H T O);have z0:=f4 h5 (q8 E N W X Y Z F H);exact q2 I z0
     ·have W:=mD h1 (q9 I hc0 hc1 hc2 K M S T O)
      have X:=nb.1 (q1 W)
      exact q3 T W X
   ·exact ck p 7 9 6 h1 (q1 H) (kc9 I hc0 hc1 hc2 K M N E O)
  ·by_cases O:1≤a.K
   ·by_cases S:2*a.A+p≤1+a.Q+a.U+a.V
    ·by_cases T:a.R+a.Q+a.U+a.V≤a.A+p
     ·have W:=mG h1 (q11 I hc0 hc1 hc2 K M N O T E S)
      have:=nb.1 (q1 W)
      have X:=mE h2 (q6 W I E O F H)
      have:=nc.1 (q1 X)
      have Y:=mj h3 (q6 X I W F H T)
      have Z:=ng.1 (q1 Y)
      exact q3 X Y Z
     ·have W:=mH h1 (q10 I hc0 hc1 hc2 K M N T F S)
      have:=nb.1 (q1 W)
      by_cases X:b.Q+b.U+b.V≤b.A+p
      ·have Y:=mw h2 (q4 W T I X)
       have:=nc.1 (q1 Y)
       have Z:=ml h3 (q7 Y F H I W E T);have z0:=iF h4 (q8 Z E T W Y I F H);have z1:=fb h5 (q9 F H W Y Z z0 E I X);exact q2 I z1
      ·have Y:=mx h2 (q5 W I X F H)
       have Z:=nc.1 (q1 Y)
       exact q3 X Y Z
    ·exact ck p 8 9 7 h1 (q1 H) (kc10 I hc0 hc1 hc2 K M N O E S)
   ·by_cases S:2*a.A+p≤1+a.R+a.Q+a.U+a.V
    ·have T:=mI h1 (q10 I hc0 hc1 hc2 K M N O F S)
     have:=nb.1 (q1 T)
     have W:=mF h2 (q11 T I F H hc0 hc1 hc2 K M N O)
     have:=nc.1 (q1 W)
     have X:=mv h3 (q12 W H I hc0 hc1 hc2 K M N O T F)
     have:=ng.1 (q1 X)
     have Y:=lY h4 (q13 X H I hc0 hc1 hc2 K M N O T W F)
     have Z:=nk.1 (q1 Y)
     exact q2 Y Z
    ·exact ck p 9 9 8 h1 (q1 H) (kc10 I hc0 hc1 hc2 K M N O E S)
lemma h4_sub2_t_t{p:ℕ}{a b c g k:CVec}(_c:CycH4_2 p a b c g k)(_n5:No5All a b c g k)(hne14:k≠b)(hc0:1≤a.C)(hc1:1≤a.K):False:=by
 by_cases hc2:2*a.A+p≤a.V
 · exact h4_sub2_t_t_t _c _n5 hne14 hc0 hc1 hc2
 · exact h4_sub2_t_t_f _c _n5 hne14 hc0 hc1 hc2
lemma h4_sub2_t_f_f{p:ℕ}{a b c g k:CVec}(_c:CycH4_2 p a b c g k)(_n5:No5All a b c g k)(hne14:k≠b)(hc0:1≤a.C)(hc1:¬(1≤a.K))(hc2:¬(1≤a.I)):False:=by
 by_cases hc3:1≤a.H
 · exact h4_sub2_t_f_f_t _c _n5 hne14 hc0 hc1 hc2 hc3
 · exact h4_sub2_t_f_f_f _c _n5 hne14 hc0 hc1 hc2 hc3
lemma h4_sub2_t_f{p:ℕ}{a b c g k:CVec}(_c:CycH4_2 p a b c g k)(_n5:No5All a b c g k)(hne14:k≠b)(hc0:1≤a.C)(hc1:¬(1≤a.K)):False:=by
 by_cases hc2:1≤a.I
 · exact h4_sub2_t_f_t _c _n5 hne14 hc0 hc1 hc2
 · exact h4_sub2_t_f_f _c _n5 hne14 hc0 hc1 hc2
lemma h4_sub2_t{p:ℕ}{a b c g k:CVec}(_c:CycH4_2 p a b c g k)(_n5:No5All a b c g k)(hne14:k≠b)(hc0:1≤a.C):False:=by
 by_cases hc1:1≤a.K
 · exact h4_sub2_t_t _c _n5 hne14 hc0 hc1
 · exact h4_sub2_t_f _c _n5 hne14 hc0 hc1
lemma h4_sub2_f_t_t{p:ℕ}{a b c g k:CVec}(_c:CycH4_2 p a b c g k)(_n5:No5All a b c g k)(hne14:k≠b)(hc0:¬(1≤a.C))(hc1:1≤a.D)(hc2:1≤a.K):False:=by
 by_cases hc3:2*a.A+p≤a.V
 · exact h4_sub2_f_t_t_t _c _n5 hne14 hc0 hc1 hc2 hc3
 · exact h4_sub2_f_t_t_f _c _n5 hne14 hc0 hc1 hc2 hc3
lemma h4_sub2_f_t{p:ℕ}{a b c g k:CVec}(_c:CycH4_2 p a b c g k)(_n5:No5All a b c g k)(hne14:k≠b)(hc0:¬(1≤a.C))(hc1:1≤a.D):False:=by
 by_cases hc2:1≤a.K
 · exact h4_sub2_f_t_t _c _n5 hne14 hc0 hc1 hc2
 · exact h4_sub2_f_t_f _c _n5 hne14 hc0 hc1 hc2
lemma h4_sub2_f_f_t{p:ℕ}{a b c g k:CVec}(_c:CycH4_2 p a b c g k)(_n5:No5All a b c g k)(hne14:k≠b)(hc0:¬(1≤a.C))(hc1:¬(1≤a.D))(hc2:1≤a.E):False:=by
 by_cases hc3:1≤a.K
 · exact h4_sub2_f_f_t_t _c _n5 hne14 hc0 hc1 hc2 hc3
 · exact h4_sub2_f_f_t_f _c _n5 hne14 hc0 hc1 hc2 hc3
lemma h4_sub2_f_f{p:ℕ}{a b c g k:CVec}(_c:CycH4_2 p a b c g k)(_n5:No5All a b c g k)(hne14:k≠b)(hc0:¬(1≤a.C))(hc1:¬(1≤a.D)):False:=by
 by_cases hc2:1≤a.E
 · exact h4_sub2_f_f_t _c _n5 hne14 hc0 hc1 hc2
 · exact h4_sub2_f_f_f _c _n5 hne14 hc0 hc1 hc2
lemma h4_sub2_f{p:ℕ}{a b c g k:CVec}(_c:CycH4_2 p a b c g k)(_n5:No5All a b c g k)(hne14:k≠b)(hc0:¬(1≤a.C)):False:=by
 by_cases hc1:1≤a.D
 · exact h4_sub2_f_t _c _n5 hne14 hc0 hc1
 · exact h4_sub2_f_f _c _n5 hne14 hc0 hc1
lemma h4_sub2{p:ℕ}{a b c g k:CVec}(_c:CycH4_2 p a b c g k)(_n5:No5All a b c g k)(hne14:k≠b):False:=by
 by_cases hc0:1≤a.C
 · exact h4_sub2_t _c _n5 hne14 hc0
 · exact h4_sub2_f _c _n5 hne14 hc0
lemma h4_sub3_f_f{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(hc0:¬(1≤a.C))(hc1:¬(1≤a.D)):GoalH4 p a:=by
 by_cases hc2:1≤a.E
 · exact h4_sub3_f_f_t _c _n5 hne hc0 hc1 hc2
 · exact h4_sub3_f_f_f _c _n5 hne hc0 hc1 hc2
lemma h4_sub3_f{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b)(hc0:¬(1≤a.C)):GoalH4 p a:=by
 by_cases hc1:1≤a.D
 · exact h4_sub3_f_t _c _n5 hne hc0 hc1
 · exact h4_sub3_f_f _c _n5 hne hc0 hc1
lemma h4_sub3{p:ℕ}{a b c g k:CVec}(_c:CycH4_3 p a b c g k)(_n5:No5All a b c g k)(hne:c≠b):GoalH4 p a:=by
 by_cases hc0:1≤a.C
 · exact h4_sub3_t _c _n5 hne hc0
 · exact h4_sub3_f _c _n5 hne hc0
lemma no5_of_ne {v : CVec} (hdm : v.dMin ≠ 5) (hdx : v.dMax ≠ 5) : No5 v := by
  refine ⟨fun h14 => ?_, fun h69 => ?_⟩
  · by_contra h5
    exact hdm (pm_imp (dm := 5) ⟨h14, by omega⟩).2
  · by_contra h5
    exact hdx (px_imp (dx := 5) ⟨h69, by omega⟩)
lemma valid_lin {v : CVec} (hv : isValidCVec v) :
    2 ≤ v.B + 2 * (v.C + v.D + v.E + v.F + v.H + v.I + v.K + v.M) := by
  rcases hv with ⟨hpos, hnot1⟩
  by_cases hz : v.C + v.D + v.E + v.F + v.H + v.I + v.K + v.M = 0
  · by_contra hlt2
    exact hnot1 ⟨by unfold posSum at hpos ⊢; omega, px_imp (dx := 1) ⟨hz, by unfold posSum at hpos; omega⟩⟩
  · omega
theorem solve_H4 : OMA.R_oeis_a164736_R1.H4 := by
  intro p hp u
  dsimp only
  intro hu10 h5 hne_fn hk0 hall hcases
  change (fnNext p)^[5] u = u at h5
  change fnNext p u ≠ u at hne_fn
  change 1 ≤ 2 * u 0 + p at hk0
  change ∀ i < 5, fnValid ((fnNext p)^[i] u) ∧ ((fnNext p)^[i] u) 0 = u 0 ∧ fnDMin ((fnNext p)^[i] u) ≠ 5 ∧ fnDMax ((fnNext p)^[i] u) ≠ 5 at hall
  change (∀ i < 5, 1 ≤ ((fnNext p)^[i] u) 1 ∧ 1 ≤ ((fnNext p)^[i] u) 9) ∨ (∀ i < 5, ((fnNext p)^[i] u) 1 = 0 ∧ ((fnNext p)^[i] u) 9 = 0) ∨ (u 9 = 1 ∧ u 1 = 0 ∧ ∀ i < 5, ((fnNext p)^[i] u) 9 ≤ 1) at hcases
  set w := ofFn u
  have hw_get : w.get = u := ofFn_get hu10
  have hpos_fn : ∀ i < 5, 0 < fnPos ((fnNext p)^[i] w.get) := by
    intro i hi; rw [hw_get]; exact (hall i hi).1.1
  have hit := fnNext_iter_get_of_fn hpos_fn
  have hval : ∀ i < 5, isValidCVec ((nextCVec p)^[i] w) := fun i hi => by
    have h := (hall i hi).1; rw [← hw_get, hit i (by omega)] at h; exact h
  have hc0 : ∀ i < 5, ((nextCVec p)^[i] w).A = w.A := fun i hi => by
    have h := (hall i hi).2.1; rw [← hw_get, hit i (by omega)] at h; exact h
  have hdm5 : ∀ i < 5, ((nextCVec p)^[i] w).dMin ≠ 5 := fun i hi => by
    have h := (hall i hi).2.2.1; rw [← hw_get, hit i (by omega)] at h; exact h
  have hdx5 : ∀ i < 5, ((nextCVec p)^[i] w).dMax ≠ 5 := fun i hi => by
    have h := (hall i hi).2.2.2; rw [← hw_get, hit i (by omega)] at h; exact h
  have h5w : (nextCVec p)^[5] w = w := by
    apply get_inj; rw [← hit 5 (by decide), hw_get]; exact h5
  have hne : nextCVec p w ≠ w := by
    intro heq; apply hne_fn
    have h0 : 0 < w.posSum := (hval 0 (by decide)).1
    rw [← hw_get, fnNext_get h0, heq]
  set u0 := w; set u1 := nextCVec p u0; set u2 := nextCVec p u1
  set u3 := nextCVec p u2; set u4 := nextCVec p u3
  have hu5 : nextCVec p u4 = u0 := h5w
  have hst : Steps5H4 p u0 u1 u2 u3 u4 :=
    ⟨by omega, hk0, ⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩, ⟨hu5⟩,
     hc0 1 (by decide), hc0 2 (by decide), hc0 3 (by decide), hc0 4 (by decide)⟩
  have hn5 : No5All u0 u1 u2 u3 u4 :=
    ⟨no5_of_ne (hdm5 0 (by decide)) (hdx5 0 (by decide)),
     no5_of_ne (hdm5 1 (by decide)) (hdx5 1 (by decide)),
     no5_of_ne (hdm5 2 (by decide)) (hdx5 2 (by decide)),
     no5_of_ne (hdm5 3 (by decide)) (hdx5 3 (by decide)),
     no5_of_ne (hdm5 4 (by decide)) (hdx5 4 (by decide))⟩
  have ne1 : u2 ≠ u1 := fun h => hne (by
    have h3 : u3 = u1 := by change nextCVec p u2 = u1; rw [h]; exact h
    have h4 : u4 = u1 := by change nextCVec p u3 = u1; rw [h3]; exact h
    have h0 : u0 = u1 := by rw [← hu5, h4]; exact h
    exact h0.symm)
  have ne14 : u4 ≠ u1 := fun h => ne1 (by
    have h02 : u0 = u2 := by rw [← hu5, h]
    have h13 : u1 = u3 := by change nextCVec p u0 = nextCVec p u2; rw [h02]
    have h24 : u2 = u4 := by change nextCVec p u1 = nextCVec p u3; rw [h13]
    exact h24.trans h)
  rcases hcases with hsc1 | hsc2 | hsc3
  · have h19 : ∀ i < 5, 1 ≤ ((nextCVec p)^[i] u0).B ∧ 1 ≤ ((nextCVec p)^[i] u0).M := fun i hi => by
      have h := hsc1 i hi; rw [← hw_get, hit i (by omega)] at h; exact h
    exact False.elim (h4_sub1 ⟨hst,
      (h19 0 (by decide)).1, (h19 0 (by decide)).2,
      (h19 1 (by decide)).1, (h19 1 (by decide)).2,
      (h19 2 (by decide)).1, (h19 2 (by decide)).2,
      (h19 3 (by decide)).1, (h19 3 (by decide)).2,
      (h19 4 (by decide)).1, (h19 4 (by decide)).2⟩ ne1)
  · have h19 : ∀ i < 5, ((nextCVec p)^[i] u0).B = 0 ∧ ((nextCVec p)^[i] u0).M = 0 := fun i hi => by
      have h := hsc2 i hi; rw [← hw_get, hit i (by omega)] at h; exact h
    have hp_i : ∀ i < 5, 1 ≤ ((nextCVec p)^[i] u0).C + ((nextCVec p)^[i] u0).D + ((nextCVec p)^[i] u0).E + ((nextCVec p)^[i] u0).F + ((nextCVec p)^[i] u0).H + ((nextCVec p)^[i] u0).I + ((nextCVec p)^[i] u0).K := fun i hi => by
      have hp0 := (hval i hi).1; have hz := h19 i hi; unfold posSum at hp0; omega
    exact False.elim (h4_sub2 ⟨hst,
      ⟨(h19 0 (by decide)).1, (h19 0 (by decide)).2,
       (h19 1 (by decide)).1, (h19 1 (by decide)).2,
       (h19 2 (by decide)).1, (h19 2 (by decide)).2,
       (h19 3 (by decide)).1, (h19 3 (by decide)).2,
       (h19 4 (by decide)).1, (h19 4 (by decide)).2⟩,
      hp_i 0 (by decide), hp_i 1 (by decide), hp_i 2 (by decide), hp_i 3 (by decide), hp_i 4 (by decide)⟩ hn5 ne14)
  · rcases hsc3 with ⟨hu9, hu1, hc9_fn⟩
    have hc9 : ∀ i < 5, ((nextCVec p)^[i] u0).M ≤ 1 := fun i hi => by
      have h := hc9_fn i hi; rw [← hw_get, hit i (by omega)] at h; exact h
    have hg := h4_sub3 ⟨hst, ⟨hu9, hu1,
      hc9 1 (by decide), hc9 2 (by decide), hc9 3 (by decide), hc9 4 (by decide)⟩,
      valid_lin (hval 1 (by decide)), valid_lin (hval 2 (by decide)),
      valid_lin (hval 3 (by decide)), valid_lin (hval 4 (by decide))⟩ hn5 ne1
    rcases hg with ⟨g1, g2, g4, g5, g7, g9, ⟨g6, g8⟩ | ⟨g3, g6, g8⟩⟩
    · exact ⟨g1, g2, g4, g5, g7, g9, Or.inl ⟨g6, by change u 8 + 1 = 2 * u 0 + p at g8; omega⟩⟩
    · exact ⟨g1, g2, g4, g5, g7, g9, Or.inr ⟨g3, g6, g8⟩⟩
end A164736.CVec
theorem OMA.solution : OMA.R_oeis_a164736_R1.H4 := A164736.CVec.solve_H4
