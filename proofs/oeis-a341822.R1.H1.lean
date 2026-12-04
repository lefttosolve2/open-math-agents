import OMAReductions.R_oeis_a341822_R1

namespace OMA_A341822_H1

open OMA.S_oeis_a341822

abbrev Pt := Nat × Nat × Nat

def nmax (a b : Nat) : Nat := if Nat.ble a b then b else a

def ptTwoLess (t u : Pt) : Bool :=
  (Nat.blt t.1 u.1 && Nat.blt t.2.1 u.2.1) ||
  (Nat.blt t.1 u.1 && Nat.blt t.2.2 u.2.2) ||
  (Nat.blt t.2.1 u.2.1 && Nat.blt t.2.2 u.2.2)

def ptLe (t u : Pt) : Bool :=
  Nat.ble t.1 u.1 && Nat.ble t.2.1 u.2.1 && Nat.ble t.2.2 u.2.2

def ptInBound (n : Nat) (p : Pt) : Prop :=
  p.1 < n ∧ p.2.1 < n ∧ p.2.2 < n

def unpackPt (n id : Nat) : Pt :=
  (id / (n * n), (id / n) % n, id % n)

def permPt (s : Nat) (p : Pt) : Pt :=
  match s with
  | 0 => (p.1, p.2.1, p.2.2)
  | 1 => (p.1, p.2.2, p.2.1)
  | 2 => (p.2.1, p.1, p.2.2)
  | 3 => (p.2.1, p.2.2, p.1)
  | 4 => (p.2.2, p.1, p.2.1)
  | _ => (p.2.2, p.2.1, p.1)

def revPt (n : Nat) (p : Pt) : Pt :=
  (n - 1 - p.1, n - 1 - p.2.1, n - 1 - p.2.2)

def symPt (n s : Nat) (p : Pt) : Pt :=
  if s < 6 then permPt s p else revPt n (permPt (s - 6) p)

def projPt (c : Nat) (p : Pt) : Pt :=
  match c with
  | 0 => (p.1, p.2.1, p.2.2)
  | 1 => (p.2.1, p.1, p.2.2)
  | _ => (p.2.2, p.1, p.2.1)

structure V7 (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  v4 : α
  v5 : α
  v6 : α

def V7.get {α : Type} (v : V7 α) (i : Nat) (d : α) : α :=
  match i with
  | 0 => v.v0
  | 1 => v.v1
  | 2 => v.v2
  | 3 => v.v3
  | 4 => v.v4
  | 5 => v.v5
  | 6 => v.v6
  | _ => d

def V7.modify {α : Type} (v : V7 α) (i : Nat) (f : α → α) : V7 α :=
  match v with
  | ⟨v0, v1, v2, v3, v4, v5, v6⟩ =>
    match i with
    | 0 => ⟨f v0, v1, v2, v3, v4, v5, v6⟩
    | 1 => ⟨v0, f v1, v2, v3, v4, v5, v6⟩
    | 2 => ⟨v0, v1, f v2, v3, v4, v5, v6⟩
    | 3 => ⟨v0, v1, v2, f v3, v4, v5, v6⟩
    | 4 => ⟨v0, v1, v2, v3, f v4, v5, v6⟩
    | 5 => ⟨v0, v1, v2, v3, v4, f v5, v6⟩
    | 6 => ⟨v0, v1, v2, v3, v4, v5, f v6⟩
    | _ => ⟨v0, v1, v2, v3, v4, v5, v6⟩

def V7.set {α : Type} (v : V7 α) (i : Nat) (x : α) : V7 α :=
  v.modify i (fun _ => x)

abbrev Row7 := V7 Bool
abbrev Grid2 := V7 Row7
abbrev Grid3 := V7 Grid2

def emptyRow : Row7 := ⟨false, false, false, false, false, false, false⟩
def emptyGrid2 : Grid2 := ⟨emptyRow, emptyRow, emptyRow, emptyRow, emptyRow, emptyRow, emptyRow⟩
def emptyGrid3 : Grid3 := ⟨emptyGrid2, emptyGrid2, emptyGrid2, emptyGrid2, emptyGrid2, emptyGrid2, emptyGrid2⟩

def grid2Get (g : Grid2) (y z : Nat) : Bool :=
  (g.get y emptyRow).get z false

def grid2Set (g : Grid2) (y z : Nat) : Grid2 :=
  g.modify y (fun r => r.set z true)

def grid3Get (g : Grid3) (p : Pt) : Bool :=
  grid2Get (g.get p.1 emptyGrid2) p.2.1 p.2.2

def grid3Set (g : Grid3) (p : Pt) : Grid3 :=
  g.modify p.1 (fun g2 => grid2Set g2 p.2.1 p.2.2)

def toGrid3 (S : List Pt) : Grid3 :=
  S.foldl grid3Set emptyGrid3

def toGrid3Proj (c : Nat) (S : List Pt) : Grid3 :=
  S.foldl (fun g p => grid3Set g (projPt c p)) emptyGrid3

def zeroNatRow : V7 Nat := ⟨0, 0, 0, 0, 0, 0, 0⟩

def dpRow (prev : V7 Nat) (row : Row7) : V7 Nat :=
  match prev, row with
  | ⟨p0, p1, p2, p3, p4, p5, p6⟩, ⟨b0, b1, b2, b3, b4, b5, b6⟩ =>
    let d0 := nmax p0 (if b0 then 1 else 0)
    let d1 := nmax (nmax p1 d0) (if b1 then p0 + 1 else 0)
    let d2 := nmax (nmax p2 d1) (if b2 then p1 + 1 else 0)
    let d3 := nmax (nmax p3 d2) (if b3 then p2 + 1 else 0)
    let d4 := nmax (nmax p4 d3) (if b4 then p3 + 1 else 0)
    let d5 := nmax (nmax p5 d4) (if b5 then p4 + 1 else 0)
    let d6 := nmax (nmax p6 d5) (if b6 then p5 + 1 else 0)
    ⟨d0, d1, d2, d3, d4, d5, d6⟩

def dpRows (g : Grid2) : Nat → V7 Nat
  | 0 => dpRow zeroNatRow g.v0
  | k + 1 => dpRow (dpRows g k) (g.get (k + 1) emptyRow)

def lisGrid2 (g : Grid2) : Nat :=
  (dpRows g 6).v6

def lisGrid3 (g : Grid3) : Nat :=
  lisGrid2 g.v0 + lisGrid2 g.v1 + lisGrid2 g.v2 + lisGrid2 g.v3 +
  lisGrid2 g.v4 + lisGrid2 g.v5 + lisGrid2 g.v6

def ubCoord (c : Nat) (S : List Pt) : Nat :=
  lisGrid3 (toGrid3Proj c S)

mutual
  inductive Cert where
    | L (c : Nat)
    | R (s idx : Nat)
    | F (kids : Kids)
    | FS (kids : Kids)
    | B (kids : Kids)
    | BS (kids : Kids)
  inductive Kids where
    | E
    | C (w : Nat) (c : Cert) (rest : Kids)
end

def kidsAnyDom (n : Nat) (isBwd : Bool) (v : Pt) : Kids → Bool
  | .E => false
  | .C w _ rest =>
    let wp := unpackPt n w
    let hit := if isBwd then ptLe v wp else ptLe wp v
    hit || kidsAnyDom n isBwd v rest

def listGetD {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => listGetD xs k

mutual
  def checkCert (n : Nat) (S : List Pt) (B : Nat) (cache : List (Grid3 × Nat)) (len : Nat) :
      Cert → Bool × List (Grid3 × Nat) × Nat
    | .L c =>
      (Nat.ble (ubCoord c S) B, cache, len)
    | .R s idx =>
      if idx < len then
        match listGetD cache (len - 1 - idx) with
        | none => (false, cache, len)
        | some (g', B') =>
          let ok := Nat.ble B' B && S.all (fun p => grid3Get g' (symPt n s p))
          (ok, cache, len)
      else
        (false, cache, len)
    | .F ks =>
      if B = 0 then (false, cache, len)
      else if S.all (fun v => kidsAnyDom n false v ks) then
        checkKids n S (B - 1) false cache len ks
      else (false, cache, len)
    | .FS ks =>
      if B = 0 then (false, cache, len)
      else if S.all (fun v => kidsAnyDom n false v ks) then
        let r := checkKids n S (B - 1) false cache len ks
        if r.1 then (true, (toGrid3 S, B) :: r.2.1, r.2.2 + 1)
        else (false, r.2.1, r.2.2)
      else (false, cache, len)
    | .B ks =>
      if B = 0 then (false, cache, len)
      else if S.all (fun v => kidsAnyDom n true v ks) then
        checkKids n S (B - 1) true cache len ks
      else (false, cache, len)
    | .BS ks =>
      if B = 0 then (false, cache, len)
      else if S.all (fun v => kidsAnyDom n true v ks) then
        let r := checkKids n S (B - 1) true cache len ks
        if r.1 then (true, (toGrid3 S, B) :: r.2.1, r.2.2 + 1)
        else (false, r.2.1, r.2.2)
      else (false, cache, len)

  def checkKids (n : Nat) (S : List Pt) (B : Nat) (isBwd : Bool)
      (cache : List (Grid3 × Nat)) (len : Nat) :
      Kids → Bool × List (Grid3 × Nat) × Nat
    | .E => (true, cache, len)
    | .C w c rest =>
      let wp := unpackPt n w
      let childS := S.filter (fun v => if isBwd then ptTwoLess v wp else ptTwoLess wp v)
      let r1 := checkCert n childS B cache len c
      if r1.1 then checkKids n S B isBwd r1.2.1 r1.2.2 rest
      else (false, r1.2.1, r1.2.2)
end

def allPtsAux (n : Nat) : Nat → List Pt
  | 0 => []
  | k + 1 => unpackPt n k :: allPtsAux n k

def allPts (n : Nat) : List Pt :=
  allPtsAux n (n * n * n)

def filterPath (n : Nat) (path : List (Bool × Nat)) (S : List Pt) : List Pt :=
  path.foldl (fun acc step =>
    let wp := unpackPt n step.2
    acc.filter (fun v => if step.1 then ptTwoLess v wp else ptTwoLess wp v)) S

def verifyTop (n B : Nat) (c : Cert) : Bool :=
  (checkCert n (allPts n) B [] 0 c).1

def Bounded (S : List Pt) (B : Nat) : Prop :=
  ∀ l : List Pt, l.Pairwise (fun t u => ptTwoLess t u = true) → (∀ t ∈ l, t ∈ S) → l.length ≤ B

def BoundedPred (P : Pt → Prop) (B : Nat) : Prop :=
  ∀ l : List Pt, l.Pairwise (fun t u => ptTwoLess t u = true) → (∀ t ∈ l, P t) → l.length ≤ B

def AllInBound (n : Nat) (S : List Pt) : Prop :=
  ∀ p ∈ S, ptInBound n p

def CacheOk (cache : List (Grid3 × Nat)) : Prop :=
  ∀ e ∈ cache, BoundedPred (fun p => grid3Get e.1 p = true) e.2

lemma le_nmax_left (x y : Nat) : x ≤ nmax x y := by
  unfold nmax
  split
  · exact Nat.le_of_ble_eq_true ‹_›
  · exact le_refl x

lemma le_nmax_right (x y : Nat) : y ≤ nmax x y := by
  unfold nmax
  split
  · exact le_refl y
  · rename_i h
    have hle : ¬ (x ≤ y) := fun hxy => h (Nat.ble_eq.mpr hxy)
    omega

lemma ptTwoLess_iff (t u : Pt) :
    ptTwoLess t u = true ↔
      (t.1 < u.1 ∧ t.2.1 < u.2.1) ∨ (t.1 < u.1 ∧ t.2.2 < u.2.2) ∨ (t.2.1 < u.2.1 ∧ t.2.2 < u.2.2) := by
  simp only [ptTwoLess, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq]
  tauto

lemma ptLe_iff (t u : Pt) :
    ptLe t u = true ↔ t.1 ≤ u.1 ∧ t.2.1 ≤ u.2.1 ∧ t.2.2 ≤ u.2.2 := by
  simp only [ptLe, Bool.and_eq_true, Nat.ble_eq]
  tauto

lemma ptLe_twoLess_left {w v u : Pt} (h1 : ptLe w v = true) (h2 : ptTwoLess v u = true) :
    ptTwoLess w u = true := by
  rw [ptLe_iff] at h1
  rw [ptTwoLess_iff] at h2 ⊢
  rcases h2 with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · left; exact ⟨by omega, by omega⟩
  · right; left; exact ⟨by omega, by omega⟩
  · right; right; exact ⟨by omega, by omega⟩

lemma ptLe_twoLess_right {u v w : Pt} (h1 : ptLe v w = true) (h2 : ptTwoLess u v = true) :
    ptTwoLess u w = true := by
  rw [ptLe_iff] at h1
  rw [ptTwoLess_iff] at h2 ⊢
  rcases h2 with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · left; exact ⟨by omega, by omega⟩
  · right; left; exact ⟨by omega, by omega⟩
  · right; right; exact ⟨by omega, by omega⟩

lemma permPt_twoLess {s : Nat} {t u : Pt} (h : ptTwoLess t u = true) :
    ptTwoLess (permPt s t) (permPt s u) = true := by
  rw [ptTwoLess_iff] at h ⊢
  match s with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 =>
    simp only [permPt]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto

lemma permPt_inBound {n s : Nat} {p : Pt} (h : ptInBound n p) :
    ptInBound n (permPt s p) := by
  rcases h with ⟨h1, h2, h3⟩
  match s with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 =>
    simp only [permPt, ptInBound]; exact ⟨by assumption, by assumption, by assumption⟩

lemma revPt_twoLess {n : Nat} {t u : Pt} (ht : ptInBound n t) (hu : ptInBound n u)
    (h : ptTwoLess t u = true) :
    ptTwoLess (revPt n u) (revPt n t) = true := by
  rcases ht with ⟨ht1, ht2, ht3⟩
  rcases hu with ⟨hu1, hu2, hu3⟩
  rw [ptTwoLess_iff] at h ⊢
  simp only [revPt]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨by omega, by omega⟩
  · right; left; exact ⟨by omega, by omega⟩
  · right; right; exact ⟨by omega, by omega⟩

lemma projPt_twoLess {c : Nat} {t u : Pt} (h : ptTwoLess t u = true) :
    ptTwoLess (projPt c t) (projPt c u) = true := by
  rw [ptTwoLess_iff] at h ⊢
  match c with
  | 0 | 1 | _ + 2 =>
    simp only [projPt]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto

lemma projPt_inBound {n c : Nat} {p : Pt} (h : ptInBound n p) :
    ptInBound n (projPt c p) := by
  rcases h with ⟨h1, h2, h3⟩
  match c with
  | 0 | 1 | _ + 2 =>
    simp only [projPt, ptInBound]; exact ⟨by assumption, by assumption, by assumption⟩

lemma ptInBound_mono {n m : Nat} {p : Pt} (hnm : n ≤ m) (hp : ptInBound n p) :
    ptInBound m p :=
  ⟨lt_of_lt_of_le hp.1 hnm, lt_of_lt_of_le hp.2.1 hnm, lt_of_lt_of_le hp.2.2 hnm⟩

lemma V7.get_modify_eq {α : Type} (v : V7 α) (i : Nat) (f : α → α) (d : α) (hi : i < 7) :
    (v.modify i f).get i d = f (v.get i d) := by
  rcases v with ⟨v0, v1, v2, v3, v4, v5, v6⟩
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl

lemma V7.modify_of_ge {α : Type} (v : V7 α) (i : Nat) (f : α → α) (hi : 7 ≤ i) :
    v.modify i f = v := by
  rcases v with ⟨v0, v1, v2, v3, v4, v5, v6⟩
  match i, hi with
  | _ + 7, _ => rfl

lemma V7.get_modify_ne {α : Type} (v : V7 α) (i j : Nat) (f : α → α) (d : α) (hne : i ≠ j) :
    (v.modify i f).get j d = v.get j d := by
  rcases v with ⟨v0, v1, v2, v3, v4, v5, v6⟩
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 => exact absurd rfl hne
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, _ + 7
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, _ + 7
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, 6 | 2, _ + 7
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5 | 3, 6 | 3, _ + 7
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, 6 | 4, _ + 7
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 6 | 5, _ + 7
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, _ + 7
  | _ + 7, _ => rfl

lemma grid3Set_get_self (g : Grid3) (p : Pt) (hp : ptInBound 7 p) :
    grid3Get (grid3Set g p) p = true := by
  rcases hp with ⟨h1, h2, h3⟩
  simp only [grid3Get, grid3Set, grid2Get, grid2Set, V7.set]
  rw [V7.get_modify_eq _ _ _ _ h1, V7.get_modify_eq _ _ _ _ h2, V7.get_modify_eq _ _ _ _ h3]

lemma grid3Set_get_mono (g : Grid3) (p q : Pt) (hq : grid3Get g q = true) :
    grid3Get (grid3Set g p) q = true := by
  simp only [grid3Get, grid3Set, grid2Get, grid2Set, V7.set] at hq ⊢
  by_cases h1 : p.1 = q.1
  · by_cases h1lt : p.1 < 7
    · rw [← h1, V7.get_modify_eq _ _ _ _ h1lt]
      by_cases h2 : p.2.1 = q.2.1
      · by_cases h2lt : p.2.1 < 7
        · rw [← h2, V7.get_modify_eq _ _ _ _ h2lt]
          by_cases h3 : p.2.2 = q.2.2
          · by_cases h3lt : p.2.2 < 7
            · rw [← h3, V7.get_modify_eq _ _ _ _ h3lt]
            · rw [V7.modify_of_ge _ _ _ (Nat.le_of_not_lt h3lt), h2, h1]; exact hq
          · rw [V7.get_modify_ne _ _ _ _ _ h3, h2, h1]; exact hq
        · rw [V7.modify_of_ge _ _ _ (Nat.le_of_not_lt h2lt), h1]; exact hq
      · rw [V7.get_modify_ne _ _ _ _ _ h2, h1]; exact hq
    · rw [V7.modify_of_ge _ _ _ (Nat.le_of_not_lt h1lt)]; exact hq
  · rw [V7.get_modify_ne _ _ _ _ _ h1]; exact hq

lemma grid3Set_get_elim (g : Grid3) (p q : Pt) (hq : grid3Get (grid3Set g p) q = true) :
    q = p ∨ grid3Get g q = true := by
  by_cases h1 : p.1 = q.1
  · by_cases h2 : p.2.1 = q.2.1
    · by_cases h3 : p.2.2 = q.2.2
      · exact Or.inl (Prod.ext h1.symm (Prod.ext h2.symm h3.symm))
      · right
        simp only [grid3Get, grid3Set, grid2Get, grid2Set, V7.set] at hq ⊢
        by_cases h1lt : p.1 < 7
        · rw [← h1, V7.get_modify_eq _ _ _ _ h1lt] at hq
          by_cases h2lt : p.2.1 < 7
          · rw [← h2, V7.get_modify_eq _ _ _ _ h2lt, V7.get_modify_ne _ _ _ _ _ h3, h2, h1] at hq
            exact hq
          · rw [V7.modify_of_ge _ _ _ (Nat.le_of_not_lt h2lt), h1] at hq
            exact hq
        · rw [V7.modify_of_ge _ _ _ (Nat.le_of_not_lt h1lt)] at hq
          exact hq
    · right
      simp only [grid3Get, grid3Set, grid2Get, grid2Set, V7.set] at hq ⊢
      by_cases h1lt : p.1 < 7
      · rw [← h1, V7.get_modify_eq _ _ _ _ h1lt, V7.get_modify_ne _ _ _ _ _ h2, h1] at hq
        exact hq
      · rw [V7.modify_of_ge _ _ _ (Nat.le_of_not_lt h1lt)] at hq
        exact hq
  · right
    simp only [grid3Get, grid3Set, grid2Get, grid2Set, V7.set] at hq ⊢
    rwa [V7.get_modify_ne _ _ _ _ _ h1] at hq

lemma grid3Get_empty (q : Pt) : grid3Get emptyGrid3 q = false := by
  simp only [grid3Get, grid2Get]
  have h1 : emptyGrid3.get q.1 emptyGrid2 = emptyGrid2 := by
    match q.1 with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl
  have h2 : emptyGrid2.get q.2.1 emptyRow = emptyRow := by
    match q.2.1 with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl
  have h3 : emptyRow.get q.2.2 false = false := by
    match q.2.2 with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl
  rw [h1, h2, h3]

lemma foldl_grid3Set_mono (S : List Pt) (f : Pt → Pt) (g : Grid3) (q : Pt)
    (hq : grid3Get g q = true) :
    grid3Get (S.foldl (fun acc p => grid3Set acc (f p)) g) q = true := by
  induction S generalizing g with
  | nil => exact hq
  | cons hd rest ih => exact ih (grid3Set g (f hd)) (grid3Set_get_mono g (f hd) q hq)

lemma foldl_grid3Set_mem (S : List Pt) (f : Pt → Pt) (g : Grid3) (p : Pt)
    (hp : p ∈ S) (hb : ptInBound 7 (f p)) :
    grid3Get (S.foldl (fun acc x => grid3Set acc (f x)) g) (f p) = true := by
  induction S generalizing g with
  | nil => cases hp
  | cons hd rest ih =>
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact foldl_grid3Set_mono rest f (grid3Set g (f p)) (f p) (grid3Set_get_self g (f p) hb)
    · exact ih (grid3Set g (f hd)) hmem

lemma foldl_grid3Set_elim (S : List Pt) (g : Grid3) (q : Pt)
    (hq : grid3Get (S.foldl grid3Set g) q = true) :
    q ∈ S ∨ grid3Get g q = true := by
  induction S generalizing g with
  | nil => exact Or.inr hq
  | cons hd rest ih =>
    rcases ih (grid3Set g hd) hq with hmem | hget
    · exact Or.inl (List.mem_cons_of_mem hd hmem)
    · rcases grid3Set_get_elim g hd q hget with rfl | hget0
      · exact Or.inl List.mem_cons_self
      · exact Or.inr hget0

lemma toGrid3_mem_of_get (S : List Pt) (q : Pt) (hq : grid3Get (toGrid3 S) q = true) :
    q ∈ S := by
  rcases foldl_grid3Set_elim S emptyGrid3 q hq with hmem | h0
  · exact hmem
  · rw [grid3Get_empty] at h0; cases h0

lemma toGrid3Proj_get_of_mem (c : Nat) (S : List Pt) (p : Pt)
    (hp : p ∈ S) (hb : ptInBound 7 p) :
    grid3Get (toGrid3Proj c S) (projPt c p) = true :=
  foldl_grid3Set_mem S (projPt c) emptyGrid3 p hp (projPt_inBound hb)

lemma dpRow_ge_prev (prev : V7 Nat) (row : Row7) (z : Nat) (hz : z < 7) :
    prev.get z 0 ≤ (dpRow prev row).get z 0 := by
  rcases prev with ⟨p0, p1, p2, p3, p4, p5, p6⟩
  rcases row with ⟨b0, b1, b2, b3, b4, b5, b6⟩
  match z, hz with
  | 0, _ => exact le_nmax_left _ _
  | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ =>
    exact le_trans (le_nmax_left _ _) (le_nmax_left _ _)

lemma dpRow_succ_le (prev : V7 Nat) (row : Row7) (z : Nat) (hz : z < 6) :
    (dpRow prev row).get z 0 ≤ (dpRow prev row).get (z + 1) 0 := by
  rcases prev with ⟨p0, p1, p2, p3, p4, p5, p6⟩
  rcases row with ⟨b0, b1, b2, b3, b4, b5, b6⟩
  match z, hz with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
    exact le_trans (le_nmax_right _ _) (le_nmax_left _ _)

lemma dpRow_mono (prev : V7 Nat) (row : Row7) (z1 z2 : Nat) (h12 : z1 ≤ z2) (hz2 : z2 < 7) :
    (dpRow prev row).get z1 0 ≤ (dpRow prev row).get z2 0 := by
  induction h12 with
  | refl => exact le_refl _
  | @step m hm ih => exact le_trans (ih (by omega)) (dpRow_succ_le prev row m (by omega))

lemma dpRow_pos (prev : V7 Nat) (row : Row7) (z : Nat) (hz : z < 7)
    (hrow : row.get z false = true) :
    1 ≤ (dpRow prev row).get z 0 := by
  rcases prev with ⟨p0, p1, p2, p3, p4, p5, p6⟩
  rcases row with ⟨b0, b1, b2, b3, b4, b5, b6⟩
  match z, hz with
  | 0, _ =>
    have h : b0 = true := hrow
    dsimp only [dpRow, V7.get]; rw [h]; exact le_nmax_right _ _
  | 1, _ =>
    have h : b1 = true := hrow
    dsimp only [dpRow, V7.get]; rw [h]; exact le_trans (Nat.le_add_left 1 _) (le_nmax_right _ _)
  | 2, _ =>
    have h : b2 = true := hrow
    dsimp only [dpRow, V7.get]; rw [h]; exact le_trans (Nat.le_add_left 1 _) (le_nmax_right _ _)
  | 3, _ =>
    have h : b3 = true := hrow
    dsimp only [dpRow, V7.get]; rw [h]; exact le_trans (Nat.le_add_left 1 _) (le_nmax_right _ _)
  | 4, _ =>
    have h : b4 = true := hrow
    dsimp only [dpRow, V7.get]; rw [h]; exact le_trans (Nat.le_add_left 1 _) (le_nmax_right _ _)
  | 5, _ =>
    have h : b5 = true := hrow
    dsimp only [dpRow, V7.get]; rw [h]; exact le_trans (Nat.le_add_left 1 _) (le_nmax_right _ _)
  | 6, _ =>
    have h : b6 = true := hrow
    dsimp only [dpRow, V7.get]; rw [h]; exact le_trans (Nat.le_add_left 1 _) (le_nmax_right _ _)

lemma dpRow_step (prev : V7 Nat) (row : Row7) (z1 z2 : Nat)
    (hprev_mono : ∀ x y, x ≤ y → y < 7 → prev.get x 0 ≤ prev.get y 0)
    (h12 : z1 < z2) (hz2 : z2 < 7) (hrow : row.get z2 false = true) :
    prev.get z1 0 + 1 ≤ (dpRow prev row).get z2 0 := by
  have hle : prev.get z1 0 + 1 ≤ prev.get (z2 - 1) 0 + 1 :=
    Nat.add_le_add_right (hprev_mono z1 (z2 - 1) (by omega) (by omega)) 1
  refine le_trans hle ?_
  rcases prev with ⟨p0, p1, p2, p3, p4, p5, p6⟩
  rcases row with ⟨b0, b1, b2, b3, b4, b5, b6⟩
  match z2, hz2 with
  | 0, _ => omega
  | 1, _ =>
    have h : b1 = true := hrow
    dsimp only [dpRow, V7.get]; rw [h]; exact le_nmax_right _ _
  | 2, _ =>
    have h : b2 = true := hrow
    dsimp only [dpRow, V7.get]; rw [h]; exact le_nmax_right _ _
  | 3, _ =>
    have h : b3 = true := hrow
    dsimp only [dpRow, V7.get]; rw [h]; exact le_nmax_right _ _
  | 4, _ =>
    have h : b4 = true := hrow
    dsimp only [dpRow, V7.get]; rw [h]; exact le_nmax_right _ _
  | 5, _ =>
    have h : b5 = true := hrow
    dsimp only [dpRow, V7.get]; rw [h]; exact le_nmax_right _ _
  | 6, _ =>
    have h : b6 = true := hrow
    dsimp only [dpRow, V7.get]; rw [h]; exact le_nmax_right _ _

def dpVal2 (g : Grid2) (y z : Nat) : Nat :=
  (dpRows g y).get z 0

lemma dpVal2_mono_z (g : Grid2) (y z1 z2 : Nat) (h12 : z1 ≤ z2) (hz2 : z2 < 7) :
    dpVal2 g y z1 ≤ dpVal2 g y z2 := by
  cases y with
  | zero => exact dpRow_mono zeroNatRow g.v0 z1 z2 h12 hz2
  | succ k => exact dpRow_mono (dpRows g k) (g.get (k + 1) emptyRow) z1 z2 h12 hz2

lemma dpVal2_mono_y (g : Grid2) (y1 y2 z : Nat) (h12 : y1 ≤ y2) (hz : z < 7) :
    dpVal2 g y1 z ≤ dpVal2 g y2 z := by
  induction h12 with
  | refl => exact le_refl _
  | @step m hm ih =>
    exact le_trans ih (dpRow_ge_prev (dpRows g m) (g.get (m + 1) emptyRow) z hz)

lemma dpVal2_pos (g : Grid2) (y z : Nat) (hz : z < 7)
    (hmem : grid2Get g y z = true) :
    1 ≤ dpVal2 g y z := by
  cases y with
  | zero => exact dpRow_pos zeroNatRow g.v0 z hz hmem
  | succ k => exact dpRow_pos (dpRows g k) (g.get (k + 1) emptyRow) z hz hmem

lemma dpVal2_strict (g : Grid2) (y1 y2 z1 z2 : Nat)
    (hy12 : y1 < y2) (hz12 : z1 < z2) (hz2 : z2 < 7)
    (hmem : grid2Get g y2 z2 = true) :
    dpVal2 g y1 z1 + 1 ≤ dpVal2 g y2 z2 := by
  cases y2 with
  | zero => omega
  | succ k =>
    have h1 : dpVal2 g y1 z1 ≤ dpVal2 g k z1 :=
      dpVal2_mono_y g y1 k z1 (by omega) (by omega)
    have h2 : dpVal2 g k z1 + 1 ≤ dpVal2 g (k + 1) z2 :=
      dpRow_step (dpRows g k) (g.get (k + 1) emptyRow) z1 z2
        (fun x y hxy hy => dpVal2_mono_z g k x y hxy hy) hz12 hz2 hmem
    omega

lemma dpVal2_le_lis (g : Grid2) (y z : Nat) (hy : y < 7) (hz : z < 7) :
    dpVal2 g y z ≤ lisGrid2 g := by
  calc dpVal2 g y z ≤ dpVal2 g y 6 := dpVal2_mono_z g y z 6 (by omega) (by omega)
    _ ≤ dpVal2 g 6 6 := dpVal2_mono_y g y 6 6 (by omega) (by omega)
    _ = lisGrid2 g := rfl

lemma lisGrid2_chain_aux (g : Grid2) (l : List (Nat × Nat))
    (hpw : l.Pairwise (fun x y => x.1 < y.1 ∧ x.2 < y.2))
    (hmem : ∀ p ∈ l, p.1 < 7 ∧ p.2 < 7 ∧ grid2Get g p.1 p.2 = true) :
    ∀ hd : Nat × Nat, hd.1 < 7 → hd.2 < 7 →
      (∀ p ∈ l, hd.1 < p.1 ∧ hd.2 < p.2) →
      dpVal2 g hd.1 hd.2 + l.length ≤ lisGrid2 g := by
  induction l with
  | nil =>
    intro hd ha1 ha2 _
    simpa using dpVal2_le_lis g hd.1 hd.2 ha1 ha2
  | cons b rest ih =>
    intro hd ha1 ha2 hlt
    rw [List.pairwise_cons] at hpw
    have hb := hmem b List.mem_cons_self
    have hab := hlt b List.mem_cons_self
    have hstep := dpVal2_strict g hd.1 b.1 hd.2 b.2 hab.1 hab.2 hb.2.1 hb.2.2
    have hih := ih hpw.2 (fun p hp => hmem p (List.mem_cons_of_mem b hp)) b hb.1 hb.2.1 hpw.1
    simp only [List.length_cons]
    omega

lemma lisGrid2_sound (g : Grid2) (l : List (Nat × Nat))
    (hpw : l.Pairwise (fun x y => x.1 < y.1 ∧ x.2 < y.2))
    (hmem : ∀ p ∈ l, p.1 < 7 ∧ p.2 < 7 ∧ grid2Get g p.1 p.2 = true) :
    l.length ≤ lisGrid2 g := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons hd rest =>
    rw [List.pairwise_cons] at hpw
    have ha := hmem hd List.mem_cons_self
    have hpos := dpVal2_pos g hd.1 hd.2 ha.2.1 ha.2.2
    have hrest := lisGrid2_chain_aux g rest hpw.2
      (fun p hp => hmem p (List.mem_cons_of_mem hd hp)) hd ha.1 ha.2.1 hpw.1
    simp only [List.length_cons]
    omega

lemma list_length_split7 (l : List Pt) (hb : ∀ p ∈ l, p.1 < 7) :
    l.length =
      (l.filter (fun p => p.1 == 0)).length +
      (l.filter (fun p => p.1 == 1)).length +
      (l.filter (fun p => p.1 == 2)).length +
      (l.filter (fun p => p.1 == 3)).length +
      (l.filter (fun p => p.1 == 4)).length +
      (l.filter (fun p => p.1 == 5)).length +
      (l.filter (fun p => p.1 == 6)).length := by
  induction l with
  | nil => rfl
  | cons hd rest ih =>
    have ha : hd.1 < 7 := hb hd List.mem_cons_self
    have hih := ih (fun p hp => hb p (List.mem_cons_of_mem hd hp))
    simp only [List.length_cons, List.filter_cons]
    rcases hd with ⟨x, y, z⟩
    simp only at ha ⊢
    match x, ha with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ =>
      simp only [beq_self_eq_true, Nat.reduceBEq, ↓reduceIte, Bool.false_eq_true, List.length_cons]
      omega

lemma layer_filter_le (g : Grid3) (x : Nat) (l : List Pt)
    (hpw : l.Pairwise (fun t u => ptTwoLess t u = true))
    (hmem : ∀ p ∈ l, ptInBound 7 p ∧ grid3Get g p = true) :
    (l.filter (fun p => p.1 == x)).length ≤ lisGrid2 (g.get x emptyGrid2) := by
  let lf := l.filter (fun p => p.1 == x)
  have hlen : lf.length = (lf.map (fun p => (p.2.1, p.2.2))).length := by simp
  rw [hlen]
  apply lisGrid2_sound
  · have hpwf : lf.Pairwise (fun t u => ptTwoLess t u = true) := hpw.filter _
    have hpw2 : lf.Pairwise (fun t u => t.2.1 < u.2.1 ∧ t.2.2 < u.2.2) := by
      apply hpwf.imp_of_mem
      intro t u ht hu htu
      have htx : t.1 = x := by simpa using (List.mem_filter.mp ht).2
      have hux : u.1 = x := by simpa using (List.mem_filter.mp hu).2
      rw [ptTwoLess_iff] at htu
      omega
    exact hpw2.map _ (fun _ _ h => h)
  · intro q hq
    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    have hpf := List.mem_filter.mp hp
    have hpx : p.1 = x := by simpa using hpf.2
    have hpm := hmem p hpf.1
    refine ⟨hpm.1.2.1, hpm.1.2.2, ?_⟩
    simpa [grid3Get, hpx] using hpm.2

lemma lisGrid3_sound (g : Grid3) (l : List Pt)
    (hpw : l.Pairwise (fun t u => ptTwoLess t u = true))
    (hmem : ∀ p ∈ l, ptInBound 7 p ∧ grid3Get g p = true) :
    l.length ≤ lisGrid3 g := by
  have hsp := list_length_split7 l (fun p hp => (hmem p hp).1.1)
  have h0 := layer_filter_le g 0 l hpw hmem
  have h1 := layer_filter_le g 1 l hpw hmem
  have h2 := layer_filter_le g 2 l hpw hmem
  have h3 := layer_filter_le g 3 l hpw hmem
  have h4 := layer_filter_le g 4 l hpw hmem
  have h5 := layer_filter_le g 5 l hpw hmem
  have h6 := layer_filter_le g 6 l hpw hmem
  simp only [V7.get] at h0 h1 h2 h3 h4 h5 h6
  simp only [lisGrid3]
  omega

lemma ubCoord_sound (c : Nat) (S : List Pt) (hS : AllInBound 7 S) :
    Bounded S (ubCoord c S) := by
  intro l hpw hmem
  let lp := l.map (projPt c)
  have hlen : l.length = lp.length := by simp [lp]
  rw [hlen]
  apply lisGrid3_sound (toGrid3Proj c S) lp
  · exact hpw.map _ (fun _ _ h => projPt_twoLess h)
  · intro q hq
    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    have hpS := hmem p hp
    have hpb := hS p hpS
    exact ⟨projPt_inBound hpb, toGrid3Proj_get_of_mem c S p hpS hpb⟩

lemma listGetD_mem {α : Type} {l : List α} {k : Nat} {x : α} (h : listGetD l k = some x) :
    x ∈ l := by
  induction l generalizing k with
  | nil => simp [listGetD] at h
  | cons hd rest ih =>
    cases k with
    | zero => simp [listGetD] at h; subst h; exact List.mem_cons_self
    | succ k' => exact List.mem_cons_of_mem hd (ih h)

lemma sym_bounded {n s B' B : Nat} {S : List Pt} {g' : Grid3}
    (hS : AllInBound n S) (hBB : B' ≤ B)
    (hg' : BoundedPred (fun p => grid3Get g' p = true) B')
    (hmap : ∀ p ∈ S, grid3Get g' (symPt n s p) = true) :
    Bounded S B := by
  intro l hpw hmem
  by_cases hs : s < 6
  · have hlen : l.length = (l.map (symPt n s)).length := by simp
    rw [hlen]
    refine le_trans (hg' (l.map (symPt n s)) ?_ ?_) hBB
    · exact hpw.map _ (fun _ _ h => by simpa [symPt, hs] using permPt_twoLess h)
    · intro q hq
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      exact hmap p (hmem p hp)
  · have hlen : l.length = (l.map (symPt n s)).reverse.length := by simp
    rw [hlen]
    refine le_trans (hg' (l.map (symPt n s)).reverse ?_ ?_) hBB
    · rw [List.pairwise_reverse]
      have hpw_rev : l.Pairwise (fun t u => ptTwoLess (symPt n s u) (symPt n s t) = true) := by
        apply hpw.imp_of_mem
        intro t u ht hu htu
        have htb := hS t (hmem t ht)
        have hub := hS u (hmem u hu)
        simp only [symPt, hs, ↓reduceIte]
        exact revPt_twoLess (permPt_inBound htb) (permPt_inBound hub) (permPt_twoLess htu)
      exact hpw_rev.map _ (fun _ _ h => h)
    · intro q hq
      rw [List.mem_reverse] at hq
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      exact hmap p (hmem p hp)

lemma bounded_of_fwd {n B : Nat} {S : List Pt} {ks : Kids}
    (hB : B ≠ 0)
    (hdom : ∀ v ∈ S, kidsAnyDom n false v ks = true)
    (hkids : ∀ v ∈ S, kidsAnyDom n false v ks = true →
      ∀ l : List Pt, l.Pairwise (fun t u => ptTwoLess t u = true) →
        (∀ u ∈ l, u ∈ S ∧ ptTwoLess v u = true) → l.length ≤ B - 1) :
    Bounded S B := by
  intro l hpw hmem
  cases l with
  | nil => exact Nat.zero_le _
  | cons v rest =>
    rw [List.pairwise_cons] at hpw
    have hvS := hmem v List.mem_cons_self
    have hrest := hkids v hvS (hdom v hvS) rest hpw.2
      (fun u hu => ⟨hmem u (List.mem_cons_of_mem v hu), hpw.1 u hu⟩)
    simp only [List.length_cons]
    omega

lemma bounded_of_bwd {n B : Nat} {S : List Pt} {ks : Kids}
    (hB : B ≠ 0)
    (hdom : ∀ v ∈ S, kidsAnyDom n true v ks = true)
    (hkids : ∀ v ∈ S, kidsAnyDom n true v ks = true →
      ∀ l : List Pt, l.Pairwise (fun t u => ptTwoLess t u = true) →
        (∀ u ∈ l, u ∈ S ∧ ptTwoLess u v = true) → l.length ≤ B - 1) :
    Bounded S B := by
  intro l hpw hmem
  cases h : l.reverse with
  | nil =>
    have : l = [] := by simpa using congrArg List.reverse h
    subst this; exact Nat.zero_le _
  | cons v rrest =>
    have hl : l = rrest.reverse ++ [v] := by
      have := congrArg List.reverse h
      simpa using this
    rw [hl] at hpw hmem ⊢
    rw [List.pairwise_append] at hpw
    have hvS : v ∈ S := hmem v (by simp)
    have hinit := hkids v hvS (hdom v hvS) rrest.reverse hpw.1
      (fun u hu => ⟨hmem u (by simp [hu]), hpw.2.2 u hu v (by simp)⟩)
    simp only [List.length_append, List.length_singleton]
    omega

lemma boundedPred_toGrid3 {S : List Pt} {B : Nat} (h : Bounded S B) :
    BoundedPred (fun p => grid3Get (toGrid3 S) p = true) B :=
  fun l hpw hl => h l hpw (fun p hp => toGrid3_mem_of_get S p (hl p hp))

lemma cacheOk_nil : CacheOk [] := fun _ h => by cases h

lemma cacheOk_cons_pred {g : Grid3} {B : Nat} {cache : List (Grid3 × Nat)}
    (h : BoundedPred (fun p => grid3Get g p = true) B) (hc : CacheOk cache) :
    CacheOk ((g, B) :: cache) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | hmem
  · exact h
  · exact hc e hmem

lemma cacheOk_cons {S : List Pt} {B : Nat} {cache : List (Grid3 × Nat)}
    (hB : Bounded S B) (hc : CacheOk cache) :
    CacheOk ((toGrid3 S, B) :: cache) :=
  cacheOk_cons_pred (boundedPred_toGrid3 hB) hc

mutual
  theorem checkCert_sound (n : Nat) (hn : n ≤ 7) (S : List Pt) (B : Nat)
      (cache : List (Grid3 × Nat)) (len : Nat) (c : Cert)
      (hS : AllInBound n S) (hc : CacheOk cache)
      (hok : (checkCert n S B cache len c).1 = true) :
      Bounded S B ∧ CacheOk (checkCert n S B cache len c).2.1 := by
    cases c with
    | L coord =>
      simp only [checkCert, Nat.ble_eq] at hok ⊢
      refine ⟨?_, hc⟩
      intro l hpw hmem
      exact le_trans (ubCoord_sound coord S (fun p hp => ptInBound_mono hn (hS p hp)) l hpw hmem) hok
    | R s idx =>
      simp only [checkCert] at hok ⊢
      split at hok
      · rename_i hlt
        cases hget : listGetD cache (len - 1 - idx) with
        | none => simp [hget] at hok
        | some e =>
          rcases e with ⟨g', B'⟩
          simp only [hget, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at hok
          refine ⟨sym_bounded hS hok.1 (hc (g', B') (listGetD_mem hget)) hok.2, ?_⟩
          simp [hlt, hc]
      · simp at hok
    | F ks =>
      simp only [checkCert] at hok ⊢
      split at hok
      · simp at hok
      · rename_i hB
        split at hok
        · rename_i hall
          have ih := checkKids_sound n hn S (B - 1) false cache len ks hS hc hok
          refine ⟨bounded_of_fwd hB (List.all_eq_true.mp hall) ?_, ?_⟩
          · intro v hv hd l hpw hl
            exact ih.1 v hv hd l hpw (fun u hu => by simpa using hl u hu)
          · simp [hB, hall]; exact ih.2
        · simp at hok
    | FS ks =>
      simp only [checkCert] at hok ⊢
      split at hok
      · simp at hok
      · rename_i hB
        split at hok
        · rename_i hall
          cases hr : (checkKids n S (B - 1) false cache len ks).1 with
          | false => simp [hr] at hok
          | true =>
            have ih := checkKids_sound n hn S (B - 1) false cache len ks hS hc hr
            have hBd : Bounded S B := bounded_of_fwd hB (List.all_eq_true.mp hall)
              (fun v hv hd l hpw hl => ih.1 v hv hd l hpw (fun u hu => by simpa using hl u hu))
            refine ⟨hBd, ?_⟩
            simp [hB, hall]
            exact cacheOk_cons hBd ih.2
        · simp at hok
    | B ks =>
      simp only [checkCert] at hok ⊢
      split at hok
      · simp at hok
      · rename_i hB
        split at hok
        · rename_i hall
          have ih := checkKids_sound n hn S (B - 1) true cache len ks hS hc hok
          refine ⟨bounded_of_bwd hB (List.all_eq_true.mp hall) ?_, ?_⟩
          · intro v hv hd l hpw hl
            exact ih.1 v hv hd l hpw (fun u hu => by simpa using hl u hu)
          · simp [hB, hall]; exact ih.2
        · simp at hok
    | BS ks =>
      simp only [checkCert] at hok ⊢
      split at hok
      · simp at hok
      · rename_i hB
        split at hok
        · rename_i hall
          cases hr : (checkKids n S (B - 1) true cache len ks).1 with
          | false => simp [hr] at hok
          | true =>
            have ih := checkKids_sound n hn S (B - 1) true cache len ks hS hc hr
            have hBd : Bounded S B := bounded_of_bwd hB (List.all_eq_true.mp hall)
              (fun v hv hd l hpw hl => ih.1 v hv hd l hpw (fun u hu => by simpa using hl u hu))
            refine ⟨hBd, ?_⟩
            simp [hB, hall]
            exact cacheOk_cons hBd ih.2
        · simp at hok

  theorem checkKids_sound (n : Nat) (hn : n ≤ 7) (S : List Pt) (B : Nat) (isBwd : Bool)
      (cache : List (Grid3 × Nat)) (len : Nat) (ks : Kids)
      (hS : AllInBound n S) (hc : CacheOk cache)
      (hok : (checkKids n S B isBwd cache len ks).1 = true) :
      (∀ v ∈ S, kidsAnyDom n isBwd v ks = true →
        ∀ l : List Pt, l.Pairwise (fun t u => ptTwoLess t u = true) →
          (∀ u ∈ l, u ∈ S ∧ (if isBwd then ptTwoLess u v = true else ptTwoLess v u = true)) →
          l.length ≤ B) ∧
      CacheOk (checkKids n S B isBwd cache len ks).2.1 := by
    cases ks with
    | E =>
      simp only [checkKids] at hok ⊢
      exact ⟨fun v _ hd => by simp [kidsAnyDom] at hd, hc⟩
    | C w c rest =>
      simp only [checkKids] at hok ⊢
      let wp := unpackPt n w
      let childS := S.filter (fun v => if isBwd then ptTwoLess v wp else ptTwoLess wp v)
      have hchildS : AllInBound n childS := fun p hp => hS p (List.mem_filter.mp hp).1
      cases hr1 : (checkCert n childS B cache len c).1 with
      | false => simp [wp, childS, hr1] at hok
      | true =>
        simp only [wp, childS, hr1, ↓reduceIte] at hok ⊢
        have ih1 := checkCert_sound n hn childS B cache len c hchildS hc hr1
        have ih2 := checkKids_sound n hn S B isBwd
          (checkCert n childS B cache len c).2.1
          (checkCert n childS B cache len c).2.2 rest hS ih1.2 hok
        refine ⟨?_, ih2.2⟩
        intro v hv hd l hpw hl
        simp only [kidsAnyDom, Bool.or_eq_true] at hd
        rcases hd with hhit | hrest
        · apply ih1.1 l hpw
          intro u hu
          have ⟨huS, htl⟩ := hl u hu
          rw [List.mem_filter]
          refine ⟨huS, ?_⟩
          cases isBwd <;> simp only [Bool.false_eq_true, ↓reduceIte] at hhit htl ⊢
          · exact ptLe_twoLess_left hhit htl
          · exact ptLe_twoLess_right hhit htl
        · exact ih2.1 v hv hrest l hpw hl
end

lemma chunk_sound {n B len : Nat} (hn : n ≤ 7) {S : List Pt} {cache : List (Grid3 × Nat)}
    (hS : AllInBound n S) (hc : CacheOk cache) (c : Cert)
    (hok : (checkCert n S B cache len c).1 = true) :
    BoundedPred (fun p => grid3Get (toGrid3 S) p = true) B :=
  boundedPred_toGrid3 (checkCert_sound n hn S B cache len c hS hc hok).1

lemma allInBound_filterPath {n : Nat} {path : List (Bool × Nat)} {S : List Pt}
    (hS : AllInBound n S) :
    AllInBound n (filterPath n path S) := by
  induction path generalizing S with
  | nil => exact hS
  | cons step rest ih =>
    apply ih
    intro p hp
    exact hS p (List.mem_filter.mp hp).1

lemma unpackPt_inBound {n id : Nat} (hn : 0 < n) (hid : id < n * n * n) :
    ptInBound n (unpackPt n id) := by
  simp only [ptInBound, unpackPt]
  refine ⟨?_, Nat.mod_lt _ hn, Nat.mod_lt _ hn⟩
  rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hn hn)]
  simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hid

lemma allPtsAux_inBound (n k : Nat) (hn : 0 < n) (hk : k ≤ n * n * n) :
    AllInBound n (allPtsAux n k) := by
  induction k with
  | zero => intro p hp; cases hp
  | succ k ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact unpackPt_inBound hn (by omega)
    · exact ih (by omega) p hmem

lemma mem_allPtsAux {n k : Nat} {id : Nat} (h : id < k) :
    unpackPt n id ∈ allPtsAux n k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | rfl
    · exact List.mem_cons_of_mem _ (ih hlt)
    · exact List.mem_cons_self

lemma mem_allPts {n : Nat} {p : Pt} (hp : ptInBound n p) :
    p ∈ allPts n := by
  rcases hp with ⟨hx, hy, hz⟩
  have hid : p.1 * (n * n) + p.2.1 * n + p.2.2 < n * n * n := by
    have h1 : p.2.1 * n + p.2.2 < n * n := by
      calc p.2.1 * n + p.2.2 < p.2.1 * n + n := Nat.add_lt_add_left hz _
        _ = (p.2.1 + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n hy
    calc p.1 * (n * n) + p.2.1 * n + p.2.2
        = p.1 * (n * n) + (p.2.1 * n + p.2.2) := by ring
      _ < p.1 * (n * n) + n * n := Nat.add_lt_add_left h1 _
      _ = (p.1 + 1) * (n * n) := by ring
      _ ≤ n * (n * n) := Nat.mul_le_mul_right (n * n) hx
      _ = n * n * n := by ring
  have hunp : unpackPt n (p.1 * (n * n) + p.2.1 * n + p.2.2) = p := by
    have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hx
    have h1 : p.2.1 * n + p.2.2 < n * n := by
      calc p.2.1 * n + p.2.2 < p.2.1 * n + n := Nat.add_lt_add_left hz _
        _ = (p.2.1 + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n hy
    have hq1 : (p.1 * (n * n) + p.2.1 * n + p.2.2) / (n * n) = p.1 := by
      have : p.1 * (n * n) + p.2.1 * n + p.2.2 = (p.2.1 * n + p.2.2) + (n * n) * p.1 := by ring
      rw [this, Nat.add_mul_div_left _ _ (Nat.mul_pos hpos hpos), Nat.div_eq_of_lt h1, Nat.zero_add]
    have hq2 : (p.1 * (n * n) + p.2.1 * n + p.2.2) / n % n = p.2.1 := by
      have : p.1 * (n * n) + p.2.1 * n + p.2.2 = p.2.2 + n * (p.1 * n + p.2.1) := by ring
      rw [this, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hz, Nat.zero_add]
      have : p.1 * n + p.2.1 = p.2.1 + n * p.1 := by ring
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
    have hq3 : (p.1 * (n * n) + p.2.1 * n + p.2.2) % n = p.2.2 := by
      have : p.1 * (n * n) + p.2.1 * n + p.2.2 = p.2.2 + n * (p.1 * n + p.2.1) := by ring
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]
    exact Prod.ext hq1 (Prod.ext hq2 hq3)
  rw [← hunp]
  exact mem_allPtsAux hid

lemma a_le_of_cert_cache {n B : Nat} (hn0 : 0 < n) (hn7 : n ≤ 7)
    {cache : List (Grid3 × Nat)} (hc : CacheOk cache) (len : Nat) (c : Cert)
    (hok : (checkCert n (allPts n) B cache len c).1 = true) :
    a n ≤ B := by
  have hBd : Bounded (allPts n) B :=
    (checkCert_sound n hn7 (allPts n) B cache len c
      (allPtsAux_inBound n (n * n * n) hn0 (le_refl _)) hc hok).1
  refine csSup_le ⟨0, [], rfl, by simp⟩ ?_
  intro k hk
  rcases hk with ⟨l, rfl, hinc⟩
  let lp : List Pt := l.map (fun t => (t.1.val, t.2.1.val, t.2.2.val))
  have hlen : l.length = lp.length := by simp [lp]
  rw [hlen]
  apply hBd lp
  · exact hinc.map _ (fun _ _ h => by
      simp only [TwoLess] at h
      rw [ptTwoLess_iff]
      exact h)
  · intro p hp
    rcases List.mem_map.mp hp with ⟨t, _, rfl⟩
    exact mem_allPts ⟨t.1.isLt, t.2.1.isLt, t.2.2.isLt⟩

lemma a_le_of_verifyTop {n B : Nat} (hn0 : 0 < n) (hn7 : n ≤ 7) (c : Cert)
    (hok : verifyTop n B c = true) :
    a n ≤ B :=
  a_le_of_cert_cache hn0 hn7 cacheOk_nil 0 c hok

lemma real_bound_of_a_le {n B : Nat} (ha : a n ≤ B) (hsq : B ^ 2 ≤ n ^ 3) :
    (a n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := by
  have hpower : ((n : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) = (n : ℝ) ^ (3 : ℕ) := by
    calc _ = (n : ℝ) ^ (((3 : ℝ) / 2) * ((2 : ℕ) : ℝ)) :=
          (Real.rpow_mul_natCast (by positivity) _ _).symm
      _ = (n : ℝ) ^ ((3 : ℕ) : ℝ) := by congr 1; norm_num
      _ = _ := Real.rpow_natCast _ _
  have ha2 : (a n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
    have : (a n) ^ 2 ≤ n ^ 3 := le_trans (Nat.pow_le_pow_left ha 2) hsq
    exact_mod_cast this
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [hpower]
  exact ha2


open Cert Kids in
def cert2 : Cert := (F (C 0 (B (C 7 (L 0) E)) E))

open Cert Kids in
def cert3 : Cert := (F (C 0 (B (C 26 (F (C 4 (L 0) (C 10 (L 1) (C 12 (L 2) E)))) E)) E))

open Cert Kids in
def cert4 : Cert := (F (C 0 (B (C 63 (F (C 5 (BS (C 43 (L 1) (C 46 (L 2) (C 58 (L 0) E)))) (C 17 (R 2 0) (C 20 (R 4 0) E)))) E)) E))

open Cert Kids in
def cert5 : Cert := (F (C 0 (B (C 124 (F (C 6 (FS (C 12 (F (C 18 (L 0) (C 28 (BS (C 94 (L 0) (C 98 (B (C 69 (L 0) (C 72 (L 2) (C 117 (L 0) E)))) (C 118 (L 0) E)))) (C 40 (R 1 0) E)))) (C 27 (BS (C 94 (F (C 13 (L 0) (C 33 (L 2) (C 53 (L 1) (C 57 (L 0) (C 60 (L 2) E)))))) (C 98 (B (C 69 (B (C 39 (L 2) (C 43 (L 0) (C 63 (L 1) (C 112 (L 0) E))))) (C 72 (L 1) (C 117 (F (C 13 (L 0) (C 33 (FS (C 14 (L 2) (C 54 (L 0) (C 60 (L 0) E)))) (C 53 (L 1) (C 57 (L 1) (C 60 (L 0) E)))))) E)))) (C 118 (B (C 89 (F (C 13 (L 0) (C 33 (L 0) (C 53 (L 1) (C 57 (L 2) (C 60 (L 2) E)))))) (C 97 (F (C 13 (L 0) (C 33 (R 2 1) (C 53 (L 1) (C 57 (L 1) (C 60 (L 0) E)))))) (C 112 (L 0) E)))) E)))) (C 35 (R 1 2) E)))) (C 26 (R 2 3) (C 30 (R 4 3) E)))) E)) E))

open Cert Kids in
def cert6 : Cert := (F (C 0 (B (C 215 (F (C 7 (FS (C 14 (F (C 21 (F (C 28 (L 0) (C 40 (BS (C 173 (L 0) (C 178 (B (C 137 (L 0) (C 141 (B (C 101 (L 0) (C 104 (L 2) (C 206 (L 0) E)))) (C 207 (L 0) E)))) (C 208 (L 0) E)))) (C 60 (R 1 0) E)))) (C 39 (BS (C 173 (B (C 131 (B (C 89 (L 2) (C 106 (L 1) (C 196 (FS (C 46 (L 0) (C 76 (L 1) (C 81 (L 0) (C 90 (L 0) E))))) E)))) (C 142 (FS (C 22 (L 0) (C 46 (FS (C 23 (L 0) (C 53 (FS (C 90 (F (C 97 (L 2) (C 127 (L 2) (C 132 (L 0) E)))) E)) (C 77 (L 0) (C 87 (L 1) (C 90 (F (C 97 (L 2) (C 123 (L 0) (C 127 (L 2) (C 132 (L 0) E))))) E)))))) (C 76 (L 1) (C 81 (L 1) (C 90 (B (C 100 (L 0) (C 105 (L 1) (C 135 (L 2) (C 201 (L 0) E))))) E)))))) (C 202 (FS (C 46 (FS (C 53 (F (C 90 (B (C 141 (FS (C 97 (L 2) (C 127 (L 2) (C 132 (L 0) E)))) (C 165 (B (C 140 (L 0) E)) E))) E)) (C 77 (L 0) (C 87 (L 0) (C 90 (F (C 97 (F (C 104 (L 0) (C 113 (L 0) (C 123 (L 0) (C 128 (L 2) (C 138 (L 0) E)))))) (C 113 (L 0) (C 123 (L 0) (C 127 (F (C 98 (L 2) (C 159 (L 0) (C 164 (L 2) E)))) (C 132 (L 0) E)))))) E))))) (C 76 (F (C 47 (F (C 89 (L 0) (C 123 (L 0) (C 126 (L 0) E)))) (C 113 (L 0) (C 117 (L 1) (C 126 (L 0) E))))) (C 81 (FS (C 52 (L 0) (C 112 (L 1) (C 123 (L 0) (C 126 (L 0) E))))) (C 90 (F (C 97 (F (C 104 (F (C 112 (L 1) (C 117 (L 0) E))) (C 112 (L 1) (C 117 (L 0) (C 128 (L 2) (C 138 (L 0) E)))))) (C 112 (L 1) (C 117 (L 0) (C 127 (L 2) (C 132 (L 0) E)))))) E))))) E)))) (C 178 (B (C 137 (FS (C 22 (L 0) (C 46 (FS (C 23 (L 0) (C 53 (F (C 90 (L 2) E)) (C 77 (L 0) (C 87 (L 1) (C 90 (L 2) E)))))) (C 76 (L 1) (C 81 (B (C 95 (L 2) (C 100 (L 1) (C 130 (L 1) (C 201 (L 0) E))))) (C 90 (L 2) E)))))) (C 141 (B (C 101 (R 9 1) (C 104 (L 1) (C 206 (F (C 22 (L 2) (C 46 (F (C 23 (L 2) (C 53 (F (C 90 (F (C 97 (L 1) (C 127 (L 0) (C 132 (L 2) E)))) E)) (C 77 (L 1) (C 87 (L 1) (C 90 (L 0) E)))))) (C 76 (B (C 95 (L 0) (C 164 (L 0) (C 169 (L 1) (C 199 (L 0) E))))) (C 81 (F (C 22 (L 0) (C 52 (BS (C 95 (L 0) (C 164 (L 0) (C 169 (L 1) (C 199 (L 0) E))))) (C 126 (L 1) E)))) (C 90 (L 0) E)))))) E)))) (C 207 (FS (C 22 (L 0) (C 46 (FS (C 23 (L 0) (C 53 (FS (C 90 (F (C 97 (F (C 104 (L 1) (C 128 (L 0) (C 138 (L 0) E)))) (C 127 (L 1) (C 132 (L 2) E)))) E)) (C 77 (F (C 119 (L 0) (C 123 (L 1) (C 126 (L 2) E)))) (C 87 (FS (C 23 (L 0) (C 94 (L 0) (C 113 (L 0) (C 124 (L 1) (C 126 (L 2) E)))))) (C 90 (FS (C 97 (F (C 104 (L 0) (C 113 (L 0) (C 123 (L 1) (C 128 (L 0) (C 138 (L 0) E)))))) (C 113 (L 0) (C 123 (L 1) (C 127 (L 0) (C 132 (L 2) E)))))) E)))))) (C 76 (FS (C 23 (L 0) (C 47 (F (C 89 (FS (C 126 (F (C 133 (L 2) (C 163 (L 2) (C 168 (L 0) E)))) E)) (C 123 (L 1) (C 126 (L 2) E)))) (C 113 (L 0) (C 117 (L 1) (C 126 (L 2) E)))))) (C 81 (F (C 22 (L 0) (C 52 (FS (C 23 (L 0) (C 89 (R 0 16) (C 94 (L 0) (C 113 (L 0) (C 126 (L 2) E)))))) (C 112 (L 1) (C 123 (L 1) (C 126 (L 2) E)))))) (C 90 (F (C 97 (F (C 104 (L 0) (C 112 (L 0) (C 117 (L 1) (C 128 (L 0) (C 138 (L 0) E)))))) (C 112 (L 0) (C 117 (L 1) (C 127 (L 0) (C 132 (L 2) E)))))) E)))))) E)))) (C 208 (B (C 167 (FS (C 22 (L 0) (C 46 (FS (C 53 (FS (C 90 (B (C 130 (L 0) (C 141 (R 0 5) E))) E)) (C 77 (L 0) (C 87 (L 0) (C 90 (B (C 125 (L 0) (C 130 (L 1) (C 141 (L 0) (C 160 (B (C 119 (L 0) (C 141 (R 0 5) E))) (C 195 (L 0) E)))))) E))))) (C 76 (F (C 47 (L 1) (C 113 (L 1) (C 117 (L 1) (C 126 (L 1) E))))) (C 81 (FS (C 22 (L 0) (C 52 (L 0) (C 112 (L 1) (C 123 (L 2) (C 126 (L 0) E)))))) (C 90 (F (C 97 (F (C 104 (R 4 16) (C 112 (L 1) (C 117 (L 0) (C 128 (L 2) (C 138 (L 0) E)))))) (C 112 (L 1) (C 117 (L 0) (C 127 (L 2) (C 132 (L 0) E)))))) E)))))) (C 177 (FS (C 22 (L 0) (C 46 (FS (C 23 (L 0) (C 53 (FS (C 90 (F (C 97 (L 1) (C 127 (F (C 98 (L 0) (C 164 (L 1) (C 168 (L 2) E)))) (C 132 (L 2) E)))) E)) (C 77 (F (C 119 (L 0) (C 123 (L 1) (C 126 (L 2) E)))) (C 87 (R 2 13) (C 90 (FS (C 97 (F (C 104 (L 0) (C 113 (L 2) (C 123 (L 1) (C 128 (L 1) (C 138 (L 2) E)))))) (C 113 (L 0) (C 123 (L 1) (C 127 (L 0) (C 132 (L 2) E)))))) E)))))) (C 76 (FS (C 23 (L 0) (C 47 (F (C 89 (R 2 16) (C 123 (L 1) (C 126 (L 2) E)))) (C 113 (L 0) (C 117 (L 1) (C 126 (L 2) E)))))) (C 81 (FS (C 22 (L 0) (C 52 (F (C 23 (L 0) (C 89 (R 2 16) (C 94 (L 0) (C 113 (L 0) (C 126 (L 2) E)))))) (C 112 (L 1) (C 123 (L 1) (C 126 (L 2) E)))))) (C 90 (F (C 97 (F (C 104 (L 0) (C 112 (L 2) (C 117 (L 1) (C 128 (L 1) (C 138 (L 2) E)))))) (C 112 (L 0) (C 117 (L 1) (C 127 (L 0) (C 132 (L 2) E)))))) E)))))) (C 201 (B (C 161 (F (C 46 (F (C 77 (L 0) (C 87 (L 0) (C 90 (L 0) E)))) (C 76 (F (C 47 (L 0) (C 113 (L 0) (C 117 (L 2) (C 126 (L 0) E))))) (C 81 (F (C 52 (L 0) (C 112 (L 1) (C 123 (L 0) (C 126 (L 0) E))))) (C 90 (L 0) E))))) (C 176 (F (C 46 (F (C 53 (B (C 134 (L 2) (C 139 (L 1) (C 169 (L 0) E)))) (C 77 (L 0) (C 87 (L 0) (C 90 (L 0) E))))) (C 76 (F (C 47 (B (C 125 (L 0) (C 134 (L 0) (C 139 (L 0) (C 169 (L 0) E))))) (C 113 (L 0) (C 117 (L 1) (C 126 (L 0) E))))) (C 81 (F (C 52 (R 2 11) (C 112 (L 2) (C 123 (L 0) (C 126 (L 0) E))))) (C 90 (L 0) E))))) E))) E)))) E)))) (C 54 (R 1 30) E)))) (C 38 (BS (C 173 (B (C 131 (B (C 89 (L 2) (C 106 (R 11 4) (C 196 (R 10 10) E)))) (C 142 (F (C 15 (F (C 22 (L 0) (C 46 (R 0 3) (C 57 (L 0) (C 76 (L 1) (C 90 (L 1) E)))))) (C 45 (FS (C 16 (F (C 23 (L 1) (C 53 (R 0 2) (C 58 (L 0) (C 77 (L 0) (C 90 (L 2) E)))))) (C 76 (R 2 6) (C 84 (F (C 22 (L 0) (C 91 (F (C 28 (L 0) (C 98 (L 2) (C 122 (L 2) (C 132 (L 2) E))))) (C 121 (F (C 22 (L 0) (C 92 (L 1) (C 158 (F (C 22 (L 0) (C 93 (L 1) (C 195 (L 0) (C 198 (L 1) E))))) (C 162 (L 2) E))))) (C 126 (FS (C 28 (L 0) (C 97 (L 2) (C 157 (L 2) E)))) E))))) E)))) (C 75 (FS (C 16 (L 1) (C 46 (R 2 6) (C 116 (L 1) (C 120 (FS (C 22 (L 1) (C 127 (L 2) (C 152 (L 1) (C 157 (L 1) (C 162 (L 1) E)))))) E))))) (C 80 (FS (C 15 (FS (C 22 (L 0) (C 52 (F (C 23 (L 0) (C 89 (L 0) (C 93 (L 1) (C 126 (L 0) E))))) (C 57 (L 1) (C 126 (L 1) E))))) (C 111 (L 1) (C 120 (F (C 21 (L 0) (C 127 (L 2) (C 147 (L 0) (C 157 (FS (C 21 (L 0) (C 128 (L 2) (C 183 (L 0) (C 194 (R 3 16) (C 198 (L 1) E)))))) (C 162 (L 2) E)))))) E)))) (C 84 (F (C 21 (L 0) (C 91 (F (C 27 (L 0) (C 98 (L 2) (C 111 (L 2) (C 116 (L 2) (C 132 (L 2) E)))))) (C 111 (R 0 33) (C 116 (R 5 28) (C 121 (F (C 21 (L 0) (C 92 (L 2) (C 147 (L 0) (C 152 (R 3 18) (C 162 (L 2) E)))))) (C 126 (F (C 27 (L 0) (C 97 (L 2) (C 147 (L 1) (C 152 (L 2) (C 157 (L 2) E)))))) E))))))) E)))))) (C 202 (FS (C 15 (R 2 34) (C 45 (R 2 32) (C 75 (F (C 16 (L 0) (C 46 (R 2 3) (C 112 (L 1) (C 116 (F (C 16 (L 0) (C 123 (L 0) (C 148 (L 1) (C 153 (L 1) (C 156 (L 0) E)))))) (C 120 (B (C 141 (L 2) (C 160 (L 2) (C 165 (L 2) (C 195 (L 0) E))))) E)))))) (C 80 (BS (C 125 (L 2) (C 141 (L 1) (C 160 (L 1) (C 165 (L 2) (C 195 (L 0) E)))))) (C 84 (F (C 21 (L 0) (C 91 (F (C 27 (L 0) (C 98 (R 2 36) (C 111 (R 4 25) (C 116 (L 2) (C 132 (B (C 141 (L 2) (C 160 (L 2) (C 165 (L 1) (C 195 (L 2) E))))) E)))))) (C 111 (L 0) (C 116 (R 5 22) (C 121 (BS (C 141 (L 1) (C 160 (L 2) (C 165 (L 2) (C 195 (L 0) E))))) (C 126 (FS (C 27 (L 0) (C 97 (BS (C 141 (L 2) (C 160 (L 2) (C 165 (L 2) (C 195 (L 2) E))))) (C 147 (L 1) (C 152 (L 2) (C 157 (L 2) E)))))) E))))))) E)))))) E)))) (C 178 (B (C 137 (R 9 42) (C 141 (B (C 101 (R 9 8) (C 104 (L 1) (C 206 (R 8 19) E)))) (C 207 (F (C 15 (F (C 22 (L 0) (C 46 (R 0 15) (C 57 (L 0) (C 76 (R 0 17) (C 90 (R 4 35) E)))))) (C 45 (FS (C 16 (F (C 23 (L 0) (C 53 (R 0 12) (C 58 (L 0) (C 77 (R 4 36) (C 90 (R 0 14) E)))))) (C 76 (F (C 17 (R 4 36) (C 83 (R 2 24) (C 113 (L 0) (C 118 (L 1) (C 120 (R 2 25) E)))))) (C 84 (F (C 22 (R 3 40) (C 91 (F (C 98 (L 0) (C 112 (L 0) (C 122 (L 0) (C 132 (L 1) E))))) (C 112 (R 1 40) (C 121 (L 1) (C 126 (FS (C 97 (L 1) (C 157 (L 0) (C 168 (L 2) E)))) E)))))) E)))) (C 75 (FS (C 16 (R 2 27) (C 46 (R 2 26) (C 112 (L 1) (C 116 (L 1) (C 120 (B (C 131 (L 1) (C 140 (L 1) (C 165 (L 2) (C 170 (L 1) (C 200 (L 0) E)))))) E)))))) (C 80 (F (C 15 (FS (C 22 (L 0) (C 52 (FS (C 23 (L 0) (C 89 (R 0 16) (C 93 (L 0) (C 113 (L 0) (C 126 (L 2) E)))))) (C 57 (L 0) (C 112 (L 1) (C 126 (L 2) E)))))) (C 111 (L 1) (C 120 (F (C 21 (L 0) (C 127 (L 0) (C 147 (L 1) (C 157 (F (C 21 (L 2) (C 128 (L 0) (C 194 (L 1) (C 198 (L 2) E))))) (C 162 (L 2) E)))))) E)))) (C 84 (F (C 21 (L 0) (C 91 (F (C 98 (L 0) (C 111 (L 1) (C 116 (L 0) (C 132 (L 2) E))))) (C 111 (L 1) (C 116 (R 1 39) (C 121 (F (C 21 (L 0) (C 92 (L 0) (C 147 (L 1) (C 152 (L 1) (C 162 (L 2) E)))))) (C 126 (L 2) E))))))) E)))))) E)))) (C 208 (B (C 167 (F (C 15 (F (C 22 (L 0) (C 46 (R 0 21) (C 57 (L 0) (C 76 (L 0) (C 90 (R 4 47) E)))))) (C 45 (F (C 16 (F (C 53 (R 0 20) (C 58 (L 0) (C 77 (L 0) (C 90 (L 0) E))))) (C 76 (B (C 125 (L 1) (C 130 (L 1) (C 141 (L 2) (C 160 (L 0) (C 195 (L 0) E)))))) (C 84 (F (C 22 (L 0) (C 91 (B (C 125 (L 0) (C 130 (L 2) (C 141 (L 0) (C 160 (L 0) (C 195 (L 0) E)))))) (C 112 (L 0) (C 121 (L 2) (C 126 (R 2 31) E)))))) E)))) (C 75 (F (C 16 (L 0) (C 46 (R 2 9) (C 112 (L 1) (C 116 (F (C 16 (L 0) (C 123 (L 2) (C 148 (L 1) (C 153 (L 1) (C 156 (L 2) E)))))) (C 120 (L 2) E)))))) (C 80 (R 5 38) (C 84 (F (C 21 (L 0) (C 91 (F (C 27 (L 0) (C 98 (R 4 46) (C 111 (R 4 43) (C 116 (L 2) (C 132 (R 0 40) E)))))) (C 111 (L 1) (C 116 (R 5 7) (C 121 (L 2) (C 126 (R 0 41) E))))))) E)))))) (C 177 (F (C 15 (R 2 45) (C 45 (R 2 44) (C 75 (F (C 16 (R 2 17) (C 46 (R 2 15) (C 112 (L 1) (C 116 (L 1) (C 120 (B (C 131 (L 1) (C 135 (L 1) (C 140 (L 1) (C 170 (L 1) (C 200 (L 0) E)))))) E)))))) (C 80 (R 5 37) (C 84 (F (C 21 (L 0) (C 91 (F (C 27 (L 0) (C 98 (L 0) (C 111 (L 0) (C 116 (L 1) (C 132 (L 2) E)))))) (C 111 (L 1) (C 116 (L 1) (C 121 (F (C 21 (L 0) (C 92 (L 1) (C 152 (L 0) (C 162 (L 2) E))))) (C 126 (L 2) E))))))) E)))))) (C 201 (B (C 161 (R 7 23) (C 176 (R 6 29) (C 194 (L 0) E)))) E)))) E)))) (C 48 (R 1 48) E)))) (C 37 (R 2 49) (C 42 (R 4 49) E)))) E)) E))

lemma a2_le : a 2 ≤ 2 := a_le_of_verifyTop (by omega) (by omega) cert2 (by decide +kernel)
lemma a3_le : a 3 ≤ 5 := a_le_of_verifyTop (by omega) (by omega) cert3 (by decide +kernel)
lemma a4_le : a 4 ≤ 8 := a_le_of_verifyTop (by omega) (by omega) cert4 (by decide +kernel)
lemma a5_le : a 5 ≤ 11 := a_le_of_verifyTop (by omega) (by omega) cert5 (by decide +kernel)
lemma a6_le : a 6 ≤ 14 := a_le_of_verifyTop (by omega) (by omega) cert6 (by decide +kernel)

def s7_base : List Pt := filterPath 7 [(false, 0), (true, 342)] (allPts 7)

lemma s7_base_inBound : AllInBound 7 s7_base :=
  allInBound_filterPath (allPtsAux_inBound 7 (7 * 7 * 7) (by omega) (le_refl _))

def s7_0 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 24), (false, 53), (true, 286), (true, 230)] s7_base
def g7_0 : Grid3 := toGrid3 s7_0
open Cert Kids in
def c7_0 : Cert := (B (C 174 (L 1) (C 194 (F (C 33 (L 0) (C 61 (F (C 69 (L 1) (C 104 (L 1) (C 116 (L 1) (C 126 (L 1) E))))) (C 103 (L 1) (C 109 (L 1) (C 126 (L 1) E)))))) (C 320 (F (C 61 (F (C 69 (L 1) (C 104 (L 0) (C 116 (L 0) (C 126 (B (C 167 (L 0) (C 193 (L 0) (C 264 (L 0) (C 270 (L 0) (C 312 (L 0) E)))))) E))))) (C 103 (F (C 62 (L 1) (C 153 (L 2) (C 158 (L 1) (C 175 (L 0) E))))) (C 109 (L 0) (C 126 (B (C 167 (L 1) (C 193 (L 0) (C 264 (B (C 160 (L 1) (C 193 (L 0) (C 208 (L 0) (C 221 (L 0) (C 305 (L 0) E)))))) (C 270 (L 0) (C 312 (L 0) E)))))) E))))) E))))
lemma h7_0 : BoundedPred (fun p => grid3Get g7_0 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_0 (by decide +kernel)

def s7_1 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 24), (false, 53), (true, 286), (true, 243)] s7_base
def g7_1 : Grid3 := toGrid3 s7_1
open Cert Kids in
def c7_1 : Cert := (F (C 33 (L 0) (C 61 (F (C 34 (L 0) (C 69 (F (C 123 (F (C 131 (L 0) (C 173 (L 1) (C 175 (L 1) E)))) (C 126 (F (C 134 (F (C 142 (F (C 172 (L 1) (C 178 (L 0) E))) (C 172 (L 1) (C 177 (L 2) (C 189 (L 0) E))))) (C 172 (L 1) (C 176 (F (C 135 (L 2) (C 221 (L 1) (C 226 (L 2) (C 231 (L 0) E))))) (C 182 (L 2) E))))) E))) (C 104 (L 0) (C 116 (F (C 34 (L 1) (C 76 (L 1) (C 124 (FS (C 34 (L 0) (C 153 (L 0) (C 175 (L 0) E)))) (C 153 (L 0) (C 166 (L 1) (C 172 (L 1) (C 175 (L 0) E)))))))) (C 126 (F (C 134 (F (C 142 (F (C 153 (L 0) (C 165 (L 1) (C 178 (L 0) E)))) (C 153 (L 0) (C 165 (L 1) (C 177 (L 2) (C 189 (L 0) E)))))) (C 153 (L 0) (C 165 (L 1) (C 176 (F (C 135 (L 2) (C 214 (L 0) (C 226 (L 2) (C 231 (L 0) E))))) (C 182 (L 0) E)))))) E)))))) (C 103 (F (C 34 (L 0) (C 62 (L 0) (C 153 (L 0) (C 158 (L 1) (C 175 (L 0) E)))))) (C 109 (F (C 33 (L 0) (C 68 (F (C 34 (L 1) (C 76 (L 1) (C 118 (L 0) (C 124 (R 0 0) (C 153 (L 0) (C 172 (L 1) (C 175 (L 0) E)))))))) (C 152 (L 1) (C 165 (L 1) (C 175 (L 1) E)))))) (C 126 (B (C 181 (L 1) (C 187 (L 0) (C 193 (L 1) (C 235 (L 0) (C 326 (L 0) E)))))) E))))))
lemma h7_1 : BoundedPred (fun p => grid3Get g7_1 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_1 (by decide +kernel)

def s7_2 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 24), (false, 53), (true, 286), (true, 327)] s7_base
def g7_2 : Grid3 := toGrid3 s7_2
open Cert Kids in
def c7_2 : Cert := (F (C 61 (F (C 69 (F (C 123 (L 0) (C 126 (F (C 134 (F (C 142 (B (C 223 (L 0) (C 242 (L 0) (C 271 (L 0) (C 277 (L 0) (C 319 (L 2) E)))))) (C 172 (L 0) (C 177 (B (C 223 (L 2) (C 242 (L 1) (C 271 (B (C 242 (L 0) E)) (C 277 (L 0) (C 319 (L 1) E)))))) (C 189 (L 0) E))))) (C 172 (L 0) (C 176 (F (C 135 (B (C 223 (L 0) (C 242 (L 1) (C 271 (B (C 242 (L 0) E)) (C 277 (L 0) (C 319 (L 0) E)))))) (C 221 (L 0) (C 226 (L 2) (C 231 (L 0) E))))) (C 182 (B (C 223 (L 0) (C 242 (L 2) (C 271 (L 0) (C 277 (L 0) (C 319 (L 2) E)))))) E))))) E))) (C 104 (F (C 160 (L 0) (C 165 (L 0) (C 175 (BS (C 223 (L 1) (C 242 (L 0) (C 271 (B (C 216 (L 0) (C 242 (L 0) (C 312 (L 0) E)))) (C 277 (L 0) (C 319 (L 0) E)))))) E)))) (C 116 (F (C 76 (L 0) (C 124 (L 0) (C 153 (L 0) (C 166 (F (C 76 (L 0) (C 202 (L 0) (C 221 (L 0) (C 224 (L 0) E))))) (C 172 (L 0) (C 175 (L 0) E))))))) (C 126 (F (C 134 (F (C 142 (F (C 153 (L 0) (C 165 (L 0) (C 178 (F (C 186 (L 0) (C 202 (L 0) (C 214 (L 0) (C 234 (L 2) E))))) E)))) (C 153 (L 0) (C 165 (L 0) (C 177 (B (C 223 (L 2) (C 242 (L 1) (C 271 (B (C 216 (L 2) (C 242 (L 0) (C 312 (L 0) E)))) (C 277 (L 0) (C 319 (L 0) E)))))) (C 189 (L 0) E)))))) (C 153 (L 0) (C 165 (L 0) (C 176 (F (C 135 (B (C 223 (L 2) (C 242 (L 1) (C 271 (B (C 216 (L 0) (C 242 (L 0) (C 312 (L 0) E)))) (C 277 (L 0) (C 319 (L 0) E)))))) (C 202 (L 0) (C 214 (L 0) (C 226 (L 2) (C 231 (L 0) E)))))) (C 182 (F (C 141 (F (C 191 (L 0) (C 202 (L 0) (C 214 (L 0) (C 226 (L 2) E))))) (C 202 (L 0) (C 214 (L 0) (C 225 (L 2) (C 238 (L 0) E)))))) E)))))) E))))) (C 103 (F (C 62 (F (C 118 (FS (C 172 (L 0) (C 175 (B (C 223 (L 0) (C 242 (L 0) (C 271 (L 0) (C 277 (L 0) (C 319 (B (C 241 (L 2) (C 276 (L 0) E))) E)))))) E))) (C 165 (L 0) (C 175 (R 0 0) E)))) (C 153 (L 0) (C 158 (B (C 223 (L 1) (C 242 (L 1) (C 271 (L 2) (C 277 (L 0) (C 319 (L 0) E)))))) (C 175 (L 0) E))))) (C 109 (F (C 68 (F (C 76 (L 0) (C 118 (R 0 1) (C 124 (L 0) (C 153 (L 0) (C 172 (L 0) (C 175 (L 0) E))))))) (C 152 (B (C 223 (L 1) (C 242 (L 0) (C 271 (L 1) (C 277 (L 0) (C 319 (L 0) E)))))) (C 165 (L 0) (C 175 (L 0) E))))) (C 126 (F (C 134 (B (C 223 (F (C 142 (F (C 152 (L 1) (C 158 (L 0) (C 178 (L 2) E)))) (C 152 (L 1) (C 158 (L 0) (C 177 (L 2) (C 189 (L 2) E)))))) (C 242 (L 0) (C 271 (B (C 216 (F (C 142 (L 0) (C 152 (L 1) (C 158 (L 2) (C 177 (L 2) (C 189 (L 1) E)))))) (C 242 (L 0) (C 312 (L 0) E)))) (C 277 (L 0) (C 319 (L 0) E)))))) (C 152 (L 0) (C 158 (L 0) (C 176 (F (C 135 (B (C 223 (L 2) (C 242 (L 1) (C 271 (B (C 216 (L 2) (C 242 (L 0) (C 312 (L 0) E)))) (C 277 (L 0) (C 319 (L 0) E)))))) (C 201 (L 0) (C 207 (L 0) (C 226 (L 2) (C 231 (L 0) E)))))) (C 182 (L 0) E)))))) E)))))
lemma h7_2 : BoundedPred (fun p => grid3Get g7_2 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_2 (by decide +kernel)

def s7_3 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 24), (false, 53), (true, 286)] s7_base
def g7_3 : Grid3 := toGrid3 s7_3
open Cert Kids in
def c7_3 : Cert := (B (C 230 (R 0 0) (C 243 (R 0 1) (C 327 (R 0 2) E))))
lemma h7_3 : BoundedPred (fun p => grid3Get g7_3 p = true) 11 :=
  chunk_sound (n := 7) (B := 11) (len := 3) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_2 (cacheOk_cons_pred h7_1 (cacheOk_cons_pred h7_0 cacheOk_nil))) c7_3 (by decide +kernel)

def s7_4 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 24), (false, 53), (true, 292), (true, 237)] s7_base
def g7_4 : Grid3 := toGrid3 s7_4
open Cert Kids in
def c7_4 : Cert := (F (C 33 (L 0) (C 61 (F (C 34 (L 0) (C 69 (F (C 123 (L 0) (C 126 (B (C 181 (L 1) (C 187 (L 2) (C 193 (L 1) (C 229 (L 1) (C 326 (F (C 134 (L 0) (C 172 (L 0) (C 176 (F (C 135 (L 0) (C 221 (L 0) (C 226 (L 0) E)))) (C 182 (L 0) E))))) E)))))) E))) (C 104 (L 0) (C 116 (B (C 181 (L 2) (C 187 (L 1) (C 193 (L 1) (C 229 (L 2) (C 326 (L 0) E)))))) (C 126 (F (C 134 (F (C 142 (F (C 153 (L 0) (C 165 (L 1) (C 178 (L 2) E)))) (C 153 (L 0) (C 165 (L 0) (C 177 (L 2) (C 189 (L 0) E)))))) (C 153 (L 0) (C 165 (L 1) (C 176 (F (C 135 (L 2) (C 214 (L 1) (C 226 (L 2) E)))) (C 182 (L 0) E)))))) E)))))) (C 103 (F (C 34 (L 0) (C 62 (L 0) (C 153 (L 0) (C 158 (L 1) (C 175 (L 0) E)))))) (C 109 (F (C 33 (L 0) (C 68 (F (C 34 (L 1) (C 76 (L 1) (C 118 (L 0) (C 124 (L 2) (C 153 (L 0) (C 172 (L 1) (C 175 (L 1) E)))))))) (C 152 (L 1) (C 165 (B (C 181 (L 2) (C 187 (L 1) (C 229 (L 1) (C 326 (L 0) E))))) (C 175 (L 2) E)))))) (C 126 (B (C 181 (L 2) (C 187 (L 0) (C 193 (L 1) (C 229 (L 0) (C 326 (L 0) E)))))) E))))))
lemma h7_4 : BoundedPred (fun p => grid3Get g7_4 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_4 (by decide +kernel)

def s7_5 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 24), (false, 53), (true, 292), (true, 242)] s7_base
def g7_5 : Grid3 := toGrid3 s7_5
open Cert Kids in
def c7_5 : Cert := (B (C 188 (B (C 132 (L 2) (C 138 (L 1) (C 143 (L 2) (C 180 (L 0) (C 325 (B (C 125 (L 2) (C 142 (L 2) (C 173 (L 0) (C 275 (F (C 61 (L 0) (C 103 (L 0) (C 109 (F (C 68 (L 0) (C 152 (L 0) (C 165 (L 1) (C 175 (L 0) E))))) (C 126 (L 2) E))))) E))))) E)))))) (C 192 (B (C 139 (L 1) (C 142 (L 1) (C 331 (F (C 33 (L 2) (C 61 (F (C 34 (L 2) (C 69 (F (C 123 (L 1) (C 126 (L 2) E))) (C 104 (L 1) (C 116 (L 1) (C 126 (L 2) E)))))) (C 103 (L 2) (C 109 (F (C 33 (L 2) (C 68 (F (C 34 (L 1) (C 76 (L 1) (C 118 (L 1) (C 124 (L 1) (C 175 (L 0) E)))))) (C 175 (L 0) E)))) (C 126 (L 2) E)))))) E)))) (C 332 (F (C 33 (L 0) (C 61 (F (C 34 (L 1) (C 69 (F (C 123 (FS (C 131 (L 0) (C 173 (L 1) (C 175 (L 1) E)))) (C 126 (F (C 134 (L 1) (C 172 (L 1) (C 176 (L 0) (C 182 (L 2) E))))) E))) (C 104 (F (C 160 (L 0) (C 165 (L 1) (C 175 (L 1) E)))) (C 116 (F (C 34 (L 2) (C 76 (R 0 0) (C 124 (FS (C 34 (L 2) (C 153 (L 0) (C 175 (L 1) E)))) (C 153 (L 0) (C 166 (L 1) (C 172 (L 1) (C 175 (L 1) E)))))))) (C 126 (F (C 134 (F (C 142 (L 2) (C 153 (L 0) (C 165 (L 1) (C 177 (L 0) (C 189 (L 0) E)))))) (C 153 (L 1) (C 165 (L 1) (C 176 (L 0) (C 182 (L 2) E)))))) E)))))) (C 103 (F (C 34 (L 2) (C 62 (F (C 118 (FS (C 172 (L 1) (C 175 (L 1) E))) (C 165 (L 1) (C 175 (L 1) E)))) (C 153 (L 0) (C 158 (L 1) (C 175 (L 1) E)))))) (C 109 (F (C 33 (L 0) (C 68 (F (C 34 (L 2) (C 76 (R 0 0) (C 118 (R 0 2) (C 124 (R 0 1) (C 153 (L 0) (C 172 (L 1) (C 175 (L 1) E)))))))) (C 152 (F (C 34 (L 0) (C 69 (L 1) (C 160 (L 0) (C 224 (L 0) E))))) (C 165 (L 1) (C 175 (L 1) E)))))) (C 126 (F (C 134 (L 0) (C 152 (L 0) (C 158 (L 1) (C 176 (L 0) (C 182 (L 2) E)))))) E)))))) E))))
lemma h7_5 : BoundedPred (fun p => grid3Get g7_5 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_5 (by decide +kernel)

def s7_6 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 24), (false, 53), (true, 292), (true, 333), (false, 61)] s7_base
def g7_6 : Grid3 := toGrid3 s7_6
open Cert Kids in
def c7_6 : Cert := (F (C 34 (L 0) (C 69 (F (C 123 (F (C 131 (L 0) (C 173 (F (C 132 (L 0) (C 223 (L 0) (C 224 (L 0) E)))) (C 175 (F (C 183 (F (C 191 (L 0) (C 222 (L 1) (C 226 (L 1) (C 238 (L 0) E))))) (C 222 (L 1) (C 225 (F (C 184 (L 1) (C 275 (L 2) (C 280 (L 2) E)))) (C 231 (L 2) E))))) E)))) (C 126 (F (C 134 (B (C 230 (L 0) (C 241 (L 1) (C 277 (L 0) (C 283 (B (C 230 (L 0) (C 240 (L 0) (C 324 (L 0) E)))) (C 325 (L 0) E)))))) (C 172 (F (C 180 (L 0) (C 222 (L 1) (C 225 (L 0) (C 231 (L 0) E))))) (C 176 (F (C 135 (B (C 230 (L 1) (C 241 (L 0) (C 277 (L 0) (C 283 (L 0) (C 325 (L 1) E)))))) (C 221 (L 1) (C 226 (L 1) (C 231 (L 2) E))))) (C 182 (F (C 141 (F (C 191 (L 0) (C 221 (L 1) (C 226 (L 2) E)))) (C 221 (L 1) (C 225 (L 2) (C 238 (L 0) E))))) E))))) E))) (C 104 (F (C 160 (L 0) (C 165 (F (C 173 (F (C 181 (L 0) (C 209 (L 0) (C 224 (L 0) E)))) (C 209 (L 0) (C 215 (L 1) (C 221 (L 1) (C 224 (L 0) E)))))) (C 175 (B (C 230 (L 1) (C 241 (L 1) (C 277 (L 0) (C 283 (B (C 230 (L 0) (C 240 (L 1) (C 324 (L 0) E)))) (C 325 (L 0) E)))))) E)))) (C 116 (B (C 230 (L 0) (C 241 (B (C 181 (L 0) (C 185 (L 1) (C 191 (L 1) (C 282 (B (C 181 (L 0) (C 190 (L 1) (C 226 (L 0) (C 232 (BS (C 181 (L 0) (C 189 (L 1) (C 322 (L 2) E)))) (C 323 (L 2) E)))))) (C 324 (F (C 76 (L 2) (C 124 (L 2) (C 153 (L 0) (C 166 (L 1) (C 172 (L 0) (C 175 (L 0) E))))))) E)))))) (C 277 (F (C 76 (L 0) (C 124 (L 0) (C 153 (L 0) (C 166 (L 0) (C 172 (L 0) (C 175 (L 0) E))))))) (C 283 (B (C 230 (L 0) (C 240 (B (C 181 (L 0) (C 184 (L 1) (C 190 (L 1) (C 232 (R 0 0) (C 323 (L 2) E)))))) (C 324 (F (C 76 (L 2) (C 124 (L 0) (C 153 (L 0) (C 166 (L 2) (C 172 (L 0) (C 175 (L 0) E))))))) E)))) (C 325 (B (C 223 (L 0) (C 240 (B (C 174 (L 2) (C 184 (L 1) (C 190 (L 1) (C 281 (F (C 76 (L 0) (C 124 (L 0) (C 153 (L 0) (C 166 (L 1) (C 172 (L 0) (C 175 (L 0) E))))))) E))))) (C 270 (L 0) (C 282 (F (C 76 (L 0) (C 124 (L 0) (C 153 (L 0) (C 166 (F (C 76 (L 0) (C 202 (L 0) (C 221 (L 0) (C 224 (L 2) E))))) (C 172 (L 0) (C 175 (L 0) E))))))) E))))) E)))))) (C 126 (F (C 134 (B (C 230 (L 0) (C 241 (F (C 142 (L 0) (C 153 (L 1) (C 165 (L 1) (C 177 (L 1) (C 189 (L 1) E)))))) (C 277 (L 0) (C 283 (B (C 230 (L 0) (C 240 (L 0) (C 324 (L 0) E)))) (C 325 (L 0) E)))))) (C 153 (L 0) (C 165 (B (C 230 (L 0) (C 241 (L 1) (C 277 (L 0) (C 283 (L 0) (C 325 (L 0) E)))))) (C 176 (F (C 135 (B (C 230 (L 1) (C 241 (L 0) (C 277 (L 0) (C 283 (L 0) (C 325 (L 0) E)))))) (C 202 (L 0) (C 214 (L 1) (C 226 (L 0) (C 231 (L 2) E)))))) (C 182 (F (C 141 (F (C 191 (L 0) (C 202 (L 0) (C 214 (L 1) (C 226 (L 2) E))))) (C 202 (L 0) (C 214 (L 1) (C 225 (L 2) (C 238 (L 0) E)))))) E)))))) E))))))
lemma h7_6 : BoundedPred (fun p => grid3Get g7_6 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_6 (by decide +kernel)

def s7_7 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 24), (false, 53), (true, 292), (true, 333), (false, 103)] s7_base
def g7_7 : Grid3 := toGrid3 s7_7
open Cert Kids in
def c7_7 : Cert := (F (C 34 (L 0) (C 62 (F (C 118 (F (C 172 (F (C 180 (L 0) (C 222 (L 1) (C 224 (L 0) E)))) (C 175 (F (C 183 (F (C 191 (L 0) (C 221 (L 1) (C 226 (L 2) (C 238 (L 0) E))))) (C 221 (L 1) (C 225 (F (C 184 (L 2) (C 270 (L 0) (C 275 (L 2) (C 280 (L 2) E))))) (C 231 (L 2) E))))) E))) (C 165 (FS (C 125 (L 1) (C 173 (F (C 132 (L 0) (C 216 (L 0) (C 224 (L 0) E)))) (C 215 (L 1) (C 221 (L 1) (C 224 (L 0) E)))))) (C 175 (B (C 230 (L 1) (C 241 (L 1) (C 277 (L 0) (C 283 (B (C 230 (L 0) (C 240 (L 1) (C 324 (L 0) E)))) (C 325 (L 0) E)))))) E)))) (C 153 (L 0) (C 158 (F (C 34 (L 0) (C 69 (R 0 0) (C 166 (F (C 34 (L 0) (C 76 (L 1) (C 202 (L 0) (C 221 (L 1) (C 224 (L 0) E)))))) (C 202 (L 0) (C 208 (L 1) (C 214 (L 1) (C 224 (L 0) E)))))))) (C 175 (L 0) E))))))
lemma h7_7 : BoundedPred (fun p => grid3Get g7_7 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_7 (by decide +kernel)

def s7_8 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 24), (false, 53), (true, 292), (true, 333), (false, 109)] s7_base
def g7_8 : Grid3 := toGrid3 s7_8
open Cert Kids in
def c7_8 : Cert := (F (C 33 (L 0) (C 68 (B (C 230 (L 0) (C 241 (B (C 181 (L 0) (C 185 (L 1) (C 191 (L 1) (C 282 (B (C 181 (L 0) (C 190 (L 1) (C 226 (L 0) (C 232 (BS (C 181 (L 0) (C 189 (L 1) (C 322 (L 0) E)))) (C 323 (L 0) E)))))) (C 324 (B (C 174 (L 0) (C 190 (L 1) (C 281 (L 0) E)))) E)))))) (C 277 (F (C 76 (L 0) (C 118 (L 0) (C 124 (L 0) (C 153 (L 0) (C 172 (L 0) (C 175 (L 0) E))))))) (C 283 (B (C 230 (L 0) (C 240 (B (C 181 (L 0) (C 184 (L 1) (C 190 (L 1) (C 232 (R 0 0) (C 323 (L 0) E)))))) (C 324 (F (C 76 (L 2) (C 118 (L 0) (C 124 (L 0) (C 153 (L 0) (C 172 (L 0) (C 175 (L 0) E))))))) E)))) (C 325 (F (C 76 (L 2) (C 118 (F (C 172 (L 0) (C 175 (F (C 183 (L 0) (C 221 (L 0) (C 225 (L 0) (C 231 (L 2) E))))) E))) (C 124 (F (C 153 (L 0) (C 175 (B (C 223 (L 0) (C 240 (L 0) (C 282 (L 0) E)))) E))) (C 153 (L 0) (C 172 (L 0) (C 175 (L 0) E))))))) E)))))) (C 152 (F (C 34 (L 0) (C 69 (L 1) (C 160 (L 0) (C 202 (L 0) (C 208 (L 1) (C 214 (L 1) (C 224 (L 0) E)))))))) (C 165 (F (C 33 (L 0) (C 75 (F (C 34 (L 0) (C 125 (L 1) (C 131 (L 0) (C 202 (L 0) (C 224 (L 0) E)))))) (C 201 (L 1) (C 221 (L 1) (C 224 (L 0) E)))))) (C 175 (L 0) E))))))
lemma h7_8 : BoundedPred (fun p => grid3Get g7_8 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_8 (by decide +kernel)

def s7_9 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 24), (false, 53), (true, 292), (true, 333), (false, 126)] s7_base
def g7_9 : Grid3 := toGrid3 s7_9
open Cert Kids in
def c7_9 : Cert := (F (C 134 (F (C 142 (F (C 152 (L 0) (C 158 (F (C 166 (L 0) (C 201 (L 0) (C 214 (L 1) (C 227 (L 0) E))))) (C 178 (L 0) E)))) (C 152 (L 0) (C 158 (F (C 166 (L 0) (C 201 (L 0) (C 214 (L 1) (C 226 (L 0) (C 238 (L 0) E)))))) (C 177 (L 0) (C 189 (L 0) E)))))) (C 152 (L 0) (C 158 (L 0) (C 176 (F (C 135 (L 0) (C 201 (L 0) (C 207 (L 0) (C 226 (L 0) (C 231 (L 2) E)))))) (C 182 (L 0) E))))))
lemma h7_9 : BoundedPred (fun p => grid3Get g7_9 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_9 (by decide +kernel)

def s7_10 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 24), (false, 53), (true, 292), (true, 333)] s7_base
def g7_10 : Grid3 := toGrid3 s7_10
open Cert Kids in
def c7_10 : Cert := (F (C 33 (L 0) (C 61 (R 0 0) (C 103 (R 0 1) (C 109 (R 0 2) (C 126 (R 0 3) E))))))
lemma h7_10 : BoundedPred (fun p => grid3Get g7_10 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 4) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_9 (cacheOk_cons_pred h7_8 (cacheOk_cons_pred h7_7 (cacheOk_cons_pred h7_6 cacheOk_nil)))) c7_10 (by decide +kernel)

def s7_11 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 24), (false, 53), (true, 292)] s7_base
def g7_11 : Grid3 := toGrid3 s7_11
open Cert Kids in
def c7_11 : Cert := (B (C 237 (R 0 0) (C 242 (R 0 1) (C 333 (R 0 2) E))))
lemma h7_11 : BoundedPred (fun p => grid3Get g7_11 p = true) 11 :=
  chunk_sound (n := 7) (B := 11) (len := 3) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_10 (cacheOk_cons_pred h7_5 (cacheOk_cons_pred h7_4 cacheOk_nil))) c7_11 (by decide +kernel)

def s7_12 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 24), (false, 53), (true, 334), (true, 279)] s7_base
def g7_12 : Grid3 := toGrid3 s7_12
open Cert Kids in
def c7_12 : Cert := (F (C 33 (L 0) (C 61 (F (C 69 (F (C 123 (F (C 131 (L 0) (C 173 (L 0) (C 175 (L 0) E)))) (C 126 (F (C 134 (B (C 223 (L 0) (C 229 (L 1) (C 242 (L 0) (C 271 (B (C 242 (B (C 186 (L 2) (C 192 (L 2) (C 234 (L 0) E)))) E)) (C 319 (L 0) E)))))) (C 172 (L 1) (C 176 (F (C 135 (B (C 223 (L 0) (C 229 (L 2) (C 242 (L 0) (C 271 (B (C 242 (L 0) E)) (C 319 (L 0) E)))))) (C 221 (L 2) (C 226 (L 1) (C 231 (L 1) E))))) (C 182 (F (C 141 (L 2) (C 221 (L 2) (C 225 (L 2) (C 238 (L 1) E))))) E))))) E))) (C 104 (F (C 160 (L 0) (C 165 (L 0) (C 175 (FS (C 183 (F (C 191 (L 0) (C 209 (L 1) (C 214 (L 0) (C 226 (L 2) (C 238 (L 1) E)))))) (C 209 (L 1) (C 214 (L 0) (C 225 (L 1) (C 231 (L 1) E)))))) E)))) (C 116 (B (C 223 (L 0) (C 229 (L 2) (C 242 (L 0) (C 271 (L 0) (C 319 (L 0) E)))))) (C 126 (F (C 134 (F (C 142 (F (C 153 (L 0) (C 165 (L 0) (C 178 (F (C 186 (L 0) (C 202 (L 1) (C 214 (L 0) (C 234 (L 1) E))))) E)))) (C 153 (L 0) (C 165 (L 0) (C 177 (B (C 223 (L 2) (C 229 (L 2) (C 242 (L 0) (C 271 (B (C 216 (L 2) (C 242 (L 0) (C 312 (L 0) E)))) (C 319 (L 0) E)))))) (C 189 (L 0) E)))))) (C 153 (L 0) (C 165 (L 0) (C 176 (F (C 135 (B (C 223 (L 2) (C 229 (L 2) (C 242 (L 0) (C 271 (B (C 216 (L 0) (C 242 (L 0) (C 312 (L 0) E)))) (C 319 (L 0) E)))))) (C 202 (L 1) (C 214 (L 0) (C 226 (L 2) (C 231 (L 1) E)))))) (C 182 (F (C 141 (F (C 191 (L 0) (C 202 (L 1) (C 214 (L 0) (C 226 (L 2) E))))) (C 202 (L 1) (C 214 (L 0) (C 225 (L 2) (C 238 (L 1) E)))))) E)))))) E))))) (C 103 (F (C 62 (F (C 118 (BS (C 223 (L 0) (C 229 (L 1) (C 242 (L 0) (C 271 (L 0) (C 319 (L 0) E)))))) (C 165 (L 1) (C 175 (R 0 0) E)))) (C 153 (L 0) (C 158 (B (C 223 (L 2) (C 229 (L 1) (C 242 (L 1) (C 271 (L 2) (C 319 (L 0) E)))))) (C 175 (L 0) E))))) (C 109 (F (C 33 (L 0) (C 68 (F (C 76 (L 1) (C 118 (R 0 1) (C 124 (L 0) (C 153 (L 0) (C 172 (L 0) (C 175 (L 0) E))))))) (C 152 (B (C 223 (L 1) (C 229 (L 1) (C 242 (L 0) (C 271 (L 1) (C 319 (L 0) E)))))) (C 165 (L 1) (C 175 (L 0) E)))))) (C 126 (F (C 134 (B (C 223 (F (C 142 (F (C 152 (L 1) (C 158 (L 0) (C 178 (L 2) E)))) (C 152 (L 1) (C 158 (L 0) (C 177 (L 2) (C 189 (L 2) E)))))) (C 229 (L 0) (C 242 (L 0) (C 271 (B (C 216 (F (C 142 (L 0) (C 152 (L 1) (C 158 (L 2) (C 177 (L 2) (C 189 (L 1) E)))))) (C 242 (L 0) (C 312 (L 0) E)))) (C 319 (L 0) E)))))) (C 152 (L 0) (C 158 (L 0) (C 176 (F (C 135 (B (C 223 (L 2) (C 229 (L 2) (C 242 (L 0) (C 271 (B (C 216 (L 2) (C 242 (L 0) (C 312 (L 0) E)))) (C 319 (L 0) E)))))) (C 201 (L 1) (C 207 (L 0) (C 226 (L 2) (C 231 (L 0) E)))))) (C 182 (L 0) E)))))) E))))))
lemma h7_12 : BoundedPred (fun p => grid3Get g7_12 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_12 (by decide +kernel)

def s7_13 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 24), (false, 53), (true, 334), (true, 291), (false, 61)] s7_base
def g7_13 : Grid3 := toGrid3 s7_13
open Cert Kids in
def c7_13 : Cert := (F (C 34 (L 0) (C 69 (F (C 123 (F (C 131 (L 0) (C 173 (F (C 132 (L 0) (C 223 (L 0) (C 224 (L 0) E)))) (C 175 (F (C 183 (F (C 191 (L 0) (C 222 (L 1) (C 226 (L 1) (C 238 (L 2) E))))) (C 222 (L 1) (C 225 (F (C 184 (L 1) (C 275 (L 2) (C 280 (L 2) E)))) (C 231 (L 2) E))))) E)))) (C 126 (F (C 134 (F (C 142 (B (C 230 (L 0) (C 235 (L 1) (C 241 (L 0) (C 283 (L 0) (C 325 (L 0) E)))))) (C 172 (F (C 180 (L 0) (C 222 (L 1) (C 226 (L 0) (C 238 (L 2) E))))) (C 177 (L 1) (C 189 (L 0) E))))) (C 172 (F (C 180 (L 0) (C 222 (L 1) (C 225 (L 0) (C 231 (L 2) E))))) (C 176 (B (C 230 (L 0) (C 235 (L 2) (C 241 (L 1) (C 283 (L 1) (C 325 (L 0) E)))))) (C 182 (F (C 141 (F (C 191 (L 0) (C 221 (L 1) (C 226 (L 1) E)))) (C 221 (L 1) (C 225 (L 2) (C 238 (L 0) E))))) E))))) E))) (C 104 (F (C 160 (L 0) (C 165 (F (C 173 (F (C 181 (L 0) (C 209 (L 0) (C 224 (L 0) E)))) (C 209 (L 0) (C 215 (L 1) (C 221 (L 1) (C 224 (L 0) E)))))) (C 175 (F (C 183 (F (C 191 (L 0) (C 209 (L 2) (C 214 (L 1) (C 226 (L 1) (C 238 (L 2) E)))))) (C 209 (L 0) (C 214 (L 1) (C 225 (L 1) (C 231 (L 2) E)))))) E)))) (C 116 (B (C 230 (L 0) (C 235 (B (C 181 (L 0) (C 192 (L 1) (C 325 (L 2) E)))) (C 241 (B (C 181 (L 0) (C 186 (L 1) (C 191 (L 1) (C 282 (B (C 181 (L 0) (C 190 (L 1) (C 226 (L 0) (C 232 (BS (C 181 (L 0) (C 189 (L 1) (C 322 (L 2) E)))) (C 323 (L 2) E)))))) (C 324 (F (C 76 (L 2) (C 124 (L 2) (C 153 (L 0) (C 166 (L 1) (C 172 (L 0) (C 175 (L 0) E))))))) E)))))) (C 283 (B (C 230 (L 0) (C 240 (B (C 181 (L 0) (C 184 (L 1) (C 190 (L 1) (C 232 (R 0 0) (C 323 (L 2) E)))))) (C 324 (F (C 76 (L 2) (C 124 (L 0) (C 153 (L 0) (C 166 (L 2) (C 172 (L 0) (C 175 (L 0) E))))))) E)))) (C 325 (B (C 223 (L 0) (C 240 (B (C 174 (L 2) (C 184 (L 1) (C 190 (L 1) (C 281 (F (C 76 (L 0) (C 124 (L 0) (C 153 (L 0) (C 166 (L 1) (C 172 (L 0) (C 175 (L 0) E))))))) E))))) (C 282 (F (C 76 (L 0) (C 124 (L 0) (C 153 (L 0) (C 166 (F (C 76 (L 0) (C 202 (L 0) (C 221 (L 0) (C 224 (L 2) E))))) (C 172 (L 0) (C 175 (L 0) E))))))) E)))) E)))))) (C 126 (F (C 134 (F (C 142 (F (C 153 (L 0) (C 165 (B (C 230 (L 0) (C 235 (L 1) (C 241 (L 0) (C 283 (L 0) (C 325 (L 0) E)))))) (C 178 (L 2) E)))) (C 153 (L 0) (C 165 (B (C 230 (L 0) (C 235 (L 1) (C 241 (L 1) (C 283 (B (C 230 (L 0) (C 240 (L 0) (C 324 (L 0) E)))) (C 325 (L 0) E)))))) (C 177 (B (C 230 (L 2) (C 235 (L 2) (C 241 (L 1) (C 283 (L 0) (C 325 (L 0) E)))))) (C 189 (L 0) E)))))) (C 153 (L 0) (C 165 (B (C 230 (L 0) (C 235 (L 1) (C 241 (L 1) (C 283 (L 0) (C 325 (L 0) E)))))) (C 176 (F (C 135 (B (C 230 (L 0) (C 235 (L 2) (C 241 (L 0) (C 283 (L 0) (C 325 (L 0) E)))))) (C 202 (L 0) (C 214 (L 1) (C 226 (L 1) (C 231 (L 2) E)))))) (C 182 (F (C 141 (F (C 191 (L 0) (C 202 (L 2) (C 214 (L 1) (C 226 (L 1) E))))) (C 202 (L 0) (C 214 (L 1) (C 225 (L 2) (C 238 (L 0) E)))))) E)))))) E))))))
lemma h7_13 : BoundedPred (fun p => grid3Get g7_13 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_13 (by decide +kernel)

def s7_14 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 24), (false, 53), (true, 334), (true, 291), (false, 103)] s7_base
def g7_14 : Grid3 := toGrid3 s7_14
open Cert Kids in
def c7_14 : Cert := (F (C 34 (L 0) (C 62 (F (C 118 (F (C 172 (F (C 180 (L 0) (C 222 (L 1) (C 224 (L 0) E)))) (C 175 (F (C 183 (F (C 191 (L 0) (C 221 (L 1) (C 226 (L 1) (C 238 (L 2) E))))) (C 221 (L 1) (C 225 (F (C 184 (L 1) (C 275 (L 2) (C 280 (L 2) E)))) (C 231 (L 2) E))))) E))) (C 165 (FS (C 125 (L 1) (C 173 (F (C 132 (L 0) (C 216 (L 0) (C 224 (L 0) E)))) (C 215 (L 1) (C 221 (L 1) (C 224 (L 0) E)))))) (C 175 (F (C 183 (F (C 191 (L 0) (C 214 (L 1) (C 226 (L 1) (C 238 (L 2) E))))) (C 214 (L 1) (C 225 (L 1) (C 231 (L 2) E))))) E)))) (C 153 (L 0) (C 158 (F (C 34 (L 0) (C 69 (R 0 0) (C 166 (F (C 34 (L 0) (C 76 (L 1) (C 202 (L 0) (C 221 (L 1) (C 224 (L 0) E)))))) (C 202 (L 0) (C 208 (L 1) (C 214 (L 1) (C 224 (L 0) E)))))))) (C 175 (L 0) E))))))
lemma h7_14 : BoundedPred (fun p => grid3Get g7_14 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_14 (by decide +kernel)

def s7_15 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 24), (false, 53), (true, 334), (true, 291), (false, 109)] s7_base
def g7_15 : Grid3 := toGrid3 s7_15
open Cert Kids in
def c7_15 : Cert := (F (C 33 (L 0) (C 68 (B (C 230 (L 0) (C 235 (B (C 181 (L 0) (C 192 (L 1) (C 325 (B (C 174 (L 0) (C 191 (L 2) (C 275 (L 0) E)))) E)))) (C 241 (B (C 181 (L 0) (C 186 (L 1) (C 191 (L 1) (C 282 (B (C 181 (L 0) (C 190 (L 1) (C 226 (L 0) (C 232 (BS (C 181 (L 0) (C 189 (L 1) (C 322 (L 0) E)))) (C 323 (L 0) E)))))) (C 324 (B (C 174 (L 0) (C 190 (L 1) (C 281 (L 0) E)))) E)))))) (C 283 (B (C 230 (L 0) (C 240 (B (C 181 (L 0) (C 184 (L 1) (C 190 (L 1) (C 232 (R 0 0) (C 323 (L 0) E)))))) (C 324 (F (C 76 (L 2) (C 118 (L 0) (C 124 (L 0) (C 153 (L 0) (C 172 (L 0) (C 175 (L 0) E))))))) E)))) (C 325 (B (C 223 (L 0) (C 240 (B (C 174 (L 0) (C 184 (L 1) (C 190 (L 1) (C 281 (L 0) E))))) (C 282 (F (C 76 (L 0) (C 118 (L 0) (C 124 (L 0) (C 153 (L 0) (C 172 (L 0) (C 175 (L 0) E))))))) E)))) E)))))) (C 152 (F (C 34 (L 0) (C 69 (L 1) (C 160 (L 0) (C 202 (L 0) (C 208 (L 1) (C 214 (L 1) (C 224 (L 0) E)))))))) (C 165 (F (C 33 (L 0) (C 75 (F (C 34 (L 0) (C 125 (L 1) (C 131 (L 0) (C 202 (L 0) (C 224 (L 0) E)))))) (C 201 (L 1) (C 221 (L 1) (C 224 (L 0) E)))))) (C 175 (L 0) E))))))
lemma h7_15 : BoundedPred (fun p => grid3Get g7_15 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_15 (by decide +kernel)

def s7_16 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 24), (false, 53), (true, 334), (true, 291), (false, 126)] s7_base
def g7_16 : Grid3 := toGrid3 s7_16
open Cert Kids in
def c7_16 : Cert := (F (C 134 (F (C 142 (B (C 230 (L 0) (C 235 (L 2) (C 241 (L 0) (C 283 (L 0) (C 325 (L 0) E)))))) (C 152 (L 0) (C 158 (F (C 166 (L 0) (C 201 (L 2) (C 214 (L 1) (C 226 (L 0) (C 238 (L 2) E)))))) (C 177 (L 0) (C 189 (L 0) E)))))) (C 152 (L 0) (C 158 (L 0) (C 176 (F (C 135 (L 0) (C 201 (L 0) (C 207 (L 0) (C 226 (L 1) (C 231 (L 2) E)))))) (C 182 (L 0) E))))))
lemma h7_16 : BoundedPred (fun p => grid3Get g7_16 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_16 (by decide +kernel)

def s7_17 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 24), (false, 53), (true, 334), (true, 291)] s7_base
def g7_17 : Grid3 := toGrid3 s7_17
open Cert Kids in
def c7_17 : Cert := (F (C 33 (L 0) (C 61 (R 0 0) (C 103 (R 0 1) (C 109 (R 0 2) (C 126 (R 0 3) E))))))
lemma h7_17 : BoundedPred (fun p => grid3Get g7_17 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 4) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_16 (cacheOk_cons_pred h7_15 (cacheOk_cons_pred h7_14 (cacheOk_cons_pred h7_13 cacheOk_nil)))) c7_17 (by decide +kernel)

def s7_18 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 24), (false, 53), (true, 334), (true, 326)] s7_base
def g7_18 : Grid3 := toGrid3 s7_18
open Cert Kids in
def c7_18 : Cert := (B (C 272 (F (C 61 (F (C 69 (F (C 123 (L 0) (C 126 (B (C 222 (L 0) (C 241 (F (C 134 (L 0) (C 172 (L 0) (C 176 (L 0) (C 182 (L 2) E))))) E))) E))) (C 104 (L 0) (C 116 (B (C 216 (L 0) (C 222 (L 0) (C 241 (L 0) (C 264 (L 0) E))))) (C 126 (F (C 134 (L 0) (C 153 (L 0) (C 165 (L 0) (C 176 (F (C 135 (L 0) (C 202 (L 0) (C 214 (L 2) (C 226 (L 1) (C 231 (L 1) E)))))) (C 182 (L 0) E)))))) E))))) (C 103 (F (C 62 (F (C 118 (L 0) (C 165 (L 0) (C 175 (L 0) E)))) (C 153 (L 0) (C 158 (L 0) (C 175 (L 0) E))))) (C 109 (F (C 68 (L 0) (C 152 (L 0) (C 165 (L 0) (C 175 (L 0) E))))) (C 126 (B (C 216 (L 0) (C 222 (L 0) (C 241 (L 0) (C 264 (B (C 209 (L 0) (C 221 (L 0) (C 241 (L 0) (C 256 (B (C 202 (L 0) (C 241 (F (C 134 (L 0) (C 152 (L 0) (C 176 (L 0) (C 182 (L 2) E))))) E))) E))))) E))))) E))))) (C 290 (F (C 61 (F (C 69 (F (C 123 (FS (C 173 (L 0) (C 175 (F (C 183 (L 0) (C 222 (L 0) (C 225 (L 0) (C 231 (L 2) E))))) E))) (C 126 (F (C 134 (F (C 142 (L 0) (C 172 (L 0) (C 177 (L 0) (C 189 (L 0) E))))) (C 172 (L 0) (C 176 (L 0) (C 182 (F (C 141 (L 0) (C 221 (L 0) (C 225 (L 1) (C 238 (L 0) E))))) E))))) E))) (C 104 (F (C 160 (L 0) (C 165 (L 0) (C 175 (L 0) E)))) (C 116 (F (C 76 (R 0 0) (C 124 (FS (C 153 (L 0) (C 175 (F (C 183 (L 0) (C 202 (L 0) (C 225 (L 0) (C 231 (L 2) E))))) E))) (C 153 (L 0) (C 166 (F (C 76 (L 0) (C 202 (L 0) (C 221 (L 0) (C 224 (L 0) E))))) (C 172 (L 0) (C 175 (L 0) E))))))) (C 126 (B (C 223 (L 0) (C 234 (L 0) (C 240 (L 0) (C 282 (L 0) E))))) E))))) (C 103 (F (C 62 (B (C 223 (L 0) (C 234 (L 0) (C 240 (B (C 174 (L 1) (C 185 (L 0) (C 190 (L 2) (C 281 (L 0) E))))) (C 282 (L 0) E))))) (C 153 (L 0) (C 158 (B (C 223 (L 1) (C 234 (L 1) (C 240 (L 1) (C 282 (B (C 223 (L 1) (C 227 (L 1) (C 239 (L 1) (C 274 (B (C 223 (L 1) (C 238 (L 1) E))) E))))) E))))) (C 175 (L 0) E))))) (C 109 (F (C 68 (F (C 76 (R 0 1) (C 118 (F (C 172 (L 0) (C 175 (F (C 183 (L 0) (C 221 (L 0) (C 225 (L 0) (C 231 (L 2) E))))) E))) (C 124 (R 0 1) (C 153 (L 0) (C 172 (L 0) (C 175 (L 0) E))))))) (C 152 (B (C 223 (L 1) (C 234 (L 0) (C 240 (L 2) (C 282 (L 0) E))))) (C 165 (B (C 223 (L 2) (C 234 (L 1) (C 240 (L 1) (C 282 (L 0) E))))) (C 175 (L 0) E))))) (C 126 (B (C 223 (L 0) (C 234 (L 0) (C 240 (L 0) (C 282 (B (C 223 (L 0) (C 227 (L 0) (C 239 (L 0) (C 274 (L 0) E))))) E))))) E))))) E)))
lemma h7_18 : BoundedPred (fun p => grid3Get g7_18 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_18 (by decide +kernel)

def s7_19 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 24), (false, 53), (true, 334)] s7_base
def g7_19 : Grid3 := toGrid3 s7_19
open Cert Kids in
def c7_19 : Cert := (B (C 279 (R 0 0) (C 291 (R 0 1) (C 326 (R 0 2) E))))
lemma h7_19 : BoundedPred (fun p => grid3Get g7_19 p = true) 11 :=
  chunk_sound (n := 7) (B := 11) (len := 3) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_18 (cacheOk_cons_pred h7_17 (cacheOk_cons_pred h7_12 cacheOk_nil))) c7_19 (by decide +kernel)

def s7_20 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 24), (false, 53)] s7_base
def g7_20 : Grid3 := toGrid3 s7_20
open Cert Kids in
def c7_20 : Cert := (B (C 286 (R 0 0) (C 292 (R 0 1) (C 334 (R 0 2) E))))
lemma h7_20 : BoundedPred (fun p => grid3Get g7_20 p = true) 12 :=
  chunk_sound (n := 7) (B := 12) (len := 3) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_19 (cacheOk_cons_pred h7_11 (cacheOk_cons_pred h7_3 cacheOk_nil))) c7_20 (by decide +kernel)

def s7_21 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 24)] s7_base
def g7_21 : Grid3 := toGrid3 s7_21
open Cert Kids in
def c7_21 : Cert := (F (C 32 (L 0) (C 53 (R 0 0) (C 77 (R 1 0) E))))
lemma h7_21 : BoundedPred (fun p => grid3Get g7_21 p = true) 13 :=
  chunk_sound (n := 7) (B := 13) (len := 1) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_20 cacheOk_nil) c7_21 (by decide +kernel)

def s7_22 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 286), (true, 230), (true, 174)] s7_base
def g7_22 : Grid3 := toGrid3 s7_22
open Cert Kids in
def c7_22 : Cert := (B (C 118 (L 2) (C 145 (F (C 25 (L 0) (C 60 (L 1) (C 102 (L 1) (C 108 (L 2) (C 119 (F (C 32 (L 0) (C 127 (L 2) (C 151 (L 1) (C 157 (L 2) E))))) E)))))) (C 313 (F (C 25 (L 1) (C 60 (L 0) (C 102 (L 1) (C 108 (L 2) (C 119 (F (C 32 (L 1) (C 127 (F (C 39 (L 1) (C 135 (F (C 46 (L 1) (C 143 (L 1) (C 151 (L 1) (C 157 (L 2) E))))) (C 151 (L 1) (C 157 (L 2) E))))) (C 151 (L 1) (C 157 (L 2) E))))) E)))))) E))))
lemma h7_22 : BoundedPred (fun p => grid3Get g7_22 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_22 (by decide +kernel)

def s7_23 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 286), (true, 230), (true, 194)] s7_base
def g7_23 : Grid3 := toGrid3 s7_23
open Cert Kids in
def c7_23 : Cert := (F (C 25 (L 0) (C 60 (F (C 26 (L 0) (C 68 (F (C 27 (L 0) (C 104 (L 2) (C 119 (F (C 127 (L 2) (C 169 (F (C 128 (L 2) (C 219 (L 2) E))) (C 175 (L 2) E)))) E)))) (C 103 (B (C 125 (L 1) (C 186 (L 1) (C 319 (L 2) E)))) (C 115 (L 1) (C 119 (F (C 33 (L 1) (C 127 (B (C 138 (L 2) (C 144 (L 1) (C 186 (L 2) (C 319 (L 2) E))))) (C 164 (L 1) (C 169 (F (C 33 (L 1) (C 128 (L 2) (C 213 (L 1) (C 219 (L 2) E))))) (C 175 (L 2) E)))))) E)))))) (C 102 (F (C 26 (L 0) (C 61 (F (C 27 (L 1) (C 69 (L 1) (C 111 (L 2) (C 117 (L 1) (C 164 (L 1) (C 168 (L 1) E))))))) (C 157 (L 1) (C 168 (B (C 138 (B (C 82 (L 0) (C 179 (L 0) (C 319 (L 0) E)))) (C 186 (L 1) (C 319 (L 2) E)))) E))))) (C 108 (F (C 25 (L 0) (C 67 (L 1) (C 151 (L 1) (C 164 (F (C 25 (L 2) (C 200 (L 0) (C 217 (B (C 138 (L 0) (C 144 (L 0) (C 186 (L 1) (C 319 (L 0) E))))) E)))) (C 168 (B (C 138 (F (C 32 (L 0) (C 176 (L 2) (C 200 (L 0) (C 213 (L 2) (C 218 (L 2) E)))))) (C 144 (B (C 89 (L 0) (C 185 (L 1) (C 318 (L 2) E)))) (C 186 (L 1) (C 319 (L 0) E))))) E)))))) (C 119 (B (C 138 (B (C 82 (B (C 46 (L 0) (C 319 (F (C 151 (L 0) (C 157 (L 0) (C 169 (L 0) E)))) E))) (C 95 (L 0) (C 179 (L 0) (C 319 (B (C 178 (L 2) (C 263 (L 0) (C 269 (L 0) (C 311 (L 0) E))))) E))))) (C 144 (B (C 89 (F (C 32 (L 0) (C 127 (L 2) (C 157 (L 0) (C 169 (L 2) (C 175 (L 0) E)))))) (C 185 (L 1) (C 318 (L 0) E)))) (C 186 (L 2) (C 319 (F (C 127 (F (C 135 (L 2) (C 151 (L 0) (C 157 (L 0) (C 170 (L 2) (C 182 (L 2) E)))))) (C 151 (L 0) (C 157 (L 0) (C 169 (L 2) (C 175 (L 2) E)))))) E))))) E))))))
lemma h7_23 : BoundedPred (fun p => grid3Get g7_23 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_23 (by decide +kernel)

def s7_24 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 286), (true, 230), (true, 320)] s7_base
def g7_24 : Grid3 := toGrid3 s7_24
open Cert Kids in
def c7_24 : Cert := (F (C 25 (B (C 167 (L 0) (C 193 (L 0) (C 264 (L 0) E)))) (C 60 (F (C 68 (F (C 104 (L 0) (C 119 (F (C 127 (B (C 167 (L 0) (C 193 (L 2) (C 270 (L 0) E)))) (C 153 (L 0) (C 169 (L 2) (C 175 (L 0) E))))) E))) (C 103 (B (C 167 (L 1) (C 193 (L 2) (C 264 (L 0) (C 270 (B (C 167 (L 1) (C 192 (L 2) (C 215 (L 0) (C 220 (L 0) (C 311 (L 0) E)))))) (C 312 (L 0) E)))))) (C 115 (L 0) (C 119 (F (C 127 (F (C 135 (F (C 143 (L 0) (C 152 (L 1) (C 164 (L 0) (C 189 (L 0) E))))) (C 152 (L 1) (C 164 (L 0) (C 170 (L 2) (C 182 (B (C 193 (L 2) (C 264 (L 0) (C 270 (L 0) (C 312 (L 0) E))))) E)))))) (C 152 (L 1) (C 164 (L 0) (C 169 (F (C 128 (B (C 193 (L 2) (C 264 (B (C 193 (L 0) (C 208 (L 0) (C 221 (L 2) E)))) (C 270 (L 2) (C 312 (L 0) E))))) (C 201 (L 0) (C 213 (L 0) (C 219 (L 2) E))))) (C 175 (B (C 193 (L 2) (C 264 (L 0) (C 270 (F (C 134 (L 2) (C 201 (L 1) (C 213 (L 0) (C 218 (L 2) E))))) (C 312 (L 0) E))))) E)))))) E))))) (C 102 (F (C 61 (B (C 167 (L 0) (C 193 (L 1) (C 264 (L 0) (C 270 (B (C 167 (L 0) (C 192 (L 2) (C 215 (L 0) (C 220 (L 0) (C 311 (L 2) E)))))) (C 312 (L 2) E)))))) (C 152 (L 1) (C 157 (L 0) (C 168 (L 2) E))))) (C 108 (F (C 25 (L 0) (C 67 (L 0) (C 151 (L 1) (C 164 (F (C 25 (L 0) (C 200 (L 0) (C 217 (L 0) E)))) (C 168 (B (C 193 (L 1) (C 264 (L 1) (C 270 (L 2) (C 312 (L 0) E))))) E)))))) (C 119 (B (C 167 (L 1) (C 193 (F (C 32 (L 1) (C 127 (L 2) (C 157 (L 1) (C 169 (L 2) (C 175 (L 2) E)))))) (C 264 (F (C 32 (L 0) (C 127 (F (C 39 (L 1) (C 135 (F (C 46 (L 1) (C 143 (L 2) (C 151 (L 2) (C 157 (L 2) (C 189 (L 0) E)))))) (C 151 (L 0) (C 157 (L 2) (C 170 (L 2) (C 182 (L 2) E))))))) (C 151 (L 0) (C 157 (L 1) (C 169 (F (C 32 (L 0) (C 128 (L 2) (C 200 (L 1) (C 206 (L 2) (C 219 (L 2) E)))))) (C 175 (B (C 193 (L 2) (C 208 (L 1) (C 221 (L 1) (C 305 (L 0) E))))) E))))))) (C 270 (F (C 127 (F (C 135 (F (C 143 (L 0) (C 151 (L 1) (C 157 (L 2) (C 189 (L 0) E))))) (C 151 (L 1) (C 157 (L 0) (C 170 (L 2) (C 182 (L 0) E)))))) (C 151 (L 1) (C 157 (L 0) (C 169 (L 2) (C 175 (F (C 134 (L 2) (C 200 (L 1) (C 206 (L 1) (C 218 (L 2) E))))) E)))))) (C 312 (B (C 160 (L 1) (C 192 (L 0) (C 257 (F (C 127 (L 0) (C 151 (L 0) (C 157 (L 0) (C 169 (L 0) (C 175 (L 0) E)))))) (C 269 (L 0) (C 304 (L 0) E)))))) E)))))) E))))))
lemma h7_24 : BoundedPred (fun p => grid3Get g7_24 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_24 (by decide +kernel)

def s7_25 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 286), (true, 230)] s7_base
def g7_25 : Grid3 := toGrid3 s7_25
open Cert Kids in
def c7_25 : Cert := (B (C 174 (R 0 0) (C 194 (R 0 1) (C 320 (R 0 2) E))))
lemma h7_25 : BoundedPred (fun p => grid3Get g7_25 p = true) 11 :=
  chunk_sound (n := 7) (B := 11) (len := 3) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_24 (cacheOk_cons_pred h7_23 (cacheOk_cons_pred h7_22 cacheOk_nil))) c7_25 (by decide +kernel)

def s7_26 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 286), (true, 243), (false, 25)] s7_base
def g7_26 : Grid3 := toGrid3 s7_26
open Cert Kids in
def c7_26 : Cert := (F (C 33 (L 0) (C 61 (F (C 34 (L 0) (C 69 (F (C 124 (F (C 132 (L 0) (C 174 (L 0) (C 175 (L 0) E)))) (C 126 (FS (C 134 (F (C 142 (F (C 173 (L 1) (C 178 (L 1) E))) (C 173 (L 1) (C 177 (L 2) (C 189 (L 2) E))))) (C 173 (L 1) (C 176 (F (C 135 (L 2) (C 226 (L 2) (C 231 (L 2) E)))) (C 182 (L 2) E))))) E))) (C 104 (L 0) (C 117 (F (C 34 (L 0) (C 76 (L 1) (C 153 (L 0) (C 173 (L 1) (C 175 (L 0) E)))))) (C 126 (F (C 134 (F (C 142 (L 0) (C 153 (L 2) (C 166 (L 2) (C 177 (L 2) (C 189 (L 2) E)))))) (C 153 (L 0) (C 166 (L 0) (C 176 (R 0 0) (C 182 (L 2) E)))))) E)))))) (C 81 (L 0) (C 103 (F (C 34 (L 0) (C 62 (L 0) (C 153 (L 0) (C 159 (L 1) (C 175 (L 0) E)))))) (C 126 (B (C 181 (L 0) (C 187 (L 2) (C 193 (L 1) (C 235 (L 0) (C 326 (L 0) E)))))) E))))))
lemma h7_26 : BoundedPred (fun p => grid3Get g7_26 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_26 (by decide +kernel)

def s7_27 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 286), (true, 243), (false, 60), (false, 26)] s7_base
def g7_27 : Grid3 := toGrid3 s7_27
open Cert Kids in
def c7_27 : Cert := (F (C 34 (L 1) (C 69 (F (C 125 (L 0) (C 126 (F (C 134 (F (C 142 (F (C 174 (L 2) (C 178 (L 1) E))) (C 174 (L 2) (C 177 (L 2) (C 189 (L 2) E))))) (C 174 (L 0) (C 176 (F (C 135 (L 2) (C 226 (L 2) (C 231 (L 2) E)))) (C 182 (L 2) E))))) E))) (C 82 (L 0) (C 104 (L 0) (C 126 (F (C 89 (L 0) (C 134 (F (C 142 (L 0) (C 153 (L 2) (C 177 (L 2) (C 189 (L 2) E))))) (C 153 (L 0) (C 176 (F (C 89 (L 0) (C 135 (L 2) (C 226 (L 2) (C 231 (L 2) E))))) (C 182 (L 2) E)))))) E))))))
lemma h7_27 : BoundedPred (fun p => grid3Get g7_27 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_27 (by decide +kernel)

def s7_28 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 286), (true, 243), (false, 60), (false, 68)] s7_base
def g7_28 : Grid3 := toGrid3 s7_28
open Cert Kids in
def c7_28 : Cert := (F (C 27 (F (C 83 (L 0) (C 126 (F (C 134 (F (C 142 (L 1) (C 177 (L 2) (C 189 (L 2) E)))) (C 176 (F (C 135 (L 2) (C 226 (L 2) (C 231 (L 2) E)))) (C 182 (L 2) E)))) E))) (C 104 (F (C 160 (L 0) (C 168 (F (C 176 (F (C 184 (L 2) (C 219 (F (C 185 (L 2) (C 227 (L 2) (C 269 (L 0) (C 275 (L 2) E))))) (C 231 (L 0) E)))) (C 218 (F (C 177 (F (C 185 (L 2) (C 227 (L 2) (C 233 (L 2) (C 269 (L 2) E))))) (C 268 (F (C 178 (L 2) (C 318 (L 1) (C 322 (L 0) E)))) (C 273 (L 0) E)))) (C 224 (F (C 183 (F (C 191 (L 2) (C 233 (L 2) (C 268 (L 2) E)))) (C 267 (L 2) E))) E)))) E))) (C 119 (F (C 34 (L 0) (C 127 (B (C 181 (L 2) (C 187 (L 2) (C 193 (F (C 135 (L 2) (C 170 (L 1) (C 182 (L 2) E)))) (C 235 (B (C 181 (L 1) (C 192 (L 1) (C 325 (F (C 135 (L 0) (C 153 (L 0) (C 170 (L 0) (C 182 (L 1) E))))) E)))) (C 326 (F (C 135 (L 0) (C 153 (L 0) (C 170 (F (C 136 (L 1) (C 178 (L 0) (C 220 (L 0) (C 226 (L 2) (C 231 (L 1) E)))))) (C 182 (B (C 192 (L 2) (C 234 (L 1) (C 270 (L 2) (C 276 (L 1) (C 318 (L 2) E)))))) E))))) E)))))) (C 153 (L 0) (C 169 (F (C 34 (L 0) (C 128 (F (C 136 (L 1) (C 178 (L 0) (C 184 (L 2) (C 220 (L 2) (C 231 (L 2) E)))))) (C 219 (B (C 181 (L 2) (C 187 (B (C 132 (L 0) (C 144 (L 1) (C 326 (L 1) E)))) (C 193 (L 1) (C 235 (L 1) (C 326 (L 1) E)))))) (C 224 (B (C 187 (F (C 135 (L 2) (C 268 (L 2) (C 274 (L 2) E)))) (C 193 (F (C 135 (L 2) (C 232 (L 2) (C 268 (L 1) (C 274 (L 2) E))))) (C 235 (L 2) (C 326 (F (C 135 (L 2) (C 232 (L 2) (C 268 (L 2) (C 274 (L 2) E))))) E))))) E))))) (C 175 (F (C 134 (F (C 142 (L 2) (C 184 (L 2) (C 190 (F (C 219 (B (C 235 (L 0) (C 326 (L 0) E))) E)) (C 219 (F (C 143 (L 2) (C 185 (L 2) (C 227 (L 2) (C 269 (L 1) (C 275 (L 2) E)))))) E))))) (C 218 (F (C 135 (B (C 187 (L 2) (C 193 (L 2) (C 235 (L 2) (C 326 (L 2) E))))) (C 226 (L 2) (C 268 (F (C 136 (L 2) (C 227 (L 2) (C 318 (L 2) (C 323 (L 1) E))))) (C 274 (B (C 187 (L 2) (C 193 (L 2) (C 235 (L 2) (C 326 (L 2) E))))) E))))) (C 231 (L 0) E)))) E)))))) E))))
lemma h7_28 : BoundedPred (fun p => grid3Get g7_28 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_28 (by decide +kernel)

def s7_29 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 286), (true, 243), (false, 60), (false, 103)] s7_base
def g7_29 : Grid3 := toGrid3 s7_29
open Cert Kids in
def c7_29 : Cert := (B (C 181 (L 1) (C 187 (B (C 132 (L 1) (C 326 (F (C 27 (L 0) (C 69 (F (C 125 (L 0) (C 168 (F (C 176 (L 1) (C 218 (L 1) (C 224 (L 0) E)))) E))) (C 111 (F (C 164 (F (C 172 (L 0) (C 214 (L 0) (C 217 (L 0) E)))) (C 168 (B (C 270 (L 1) (C 276 (B (C 221 (L 0) (C 226 (L 2) (C 317 (L 0) E)))) (C 318 (B (C 263 (L 0) (C 275 (L 0) E))) E)))) E))) (C 164 (L 1) (C 168 (L 0) E)))))) E))) (C 193 (B (C 132 (L 1) (C 234 (BS (C 132 (L 1) (C 178 (L 1) (C 184 (L 1) (C 324 (F (C 27 (L 2) (C 69 (F (C 125 (L 2) (C 168 (L 0) E))) (C 111 (F (C 164 (L 1) (C 168 (L 0) E))) (C 164 (L 1) (C 168 (L 0) E)))))) E))))) (C 325 (F (C 27 (L 0) (C 69 (F (C 125 (L 0) (C 168 (F (C 176 (L 0) (C 218 (L 1) (C 224 (L 2) E)))) E))) (C 111 (FS (C 164 (F (C 217 (L 2) E)) (C 168 (F (C 176 (L 0) (C 213 (L 0) (C 218 (L 0) (C 224 (L 2) E))))) E))) (C 164 (L 1) (C 168 (R 0 1) E)))))) E)))) (C 235 (B (C 181 (L 1) (C 192 (R 0 0) (C 325 (B (C 174 (L 1) (C 191 (L 2) (C 269 (B (C 167 (L 1) (C 191 (L 2) (C 213 (L 0) (C 226 (L 0) E))))) (C 275 (B (C 174 (L 1) (C 190 (L 2) (C 220 (L 0) (C 225 (B (C 174 (L 1) (C 189 (L 2) (C 315 (L 1) E)))) (C 316 (B (C 167 (L 1) (C 189 (L 2) (C 213 (L 0) (C 224 (L 0) (C 266 (L 1) E)))))) E)))))) (C 317 (B (C 167 (L 1) (C 190 (L 2) (C 262 (L 0) (C 274 (F (C 69 (L 0) (C 111 (L 0) (C 153 (L 0) (C 159 (L 1) (C 164 (L 0) (C 168 (L 0) E))))))) E))))) E)))))) E)))) (C 326 (F (C 27 (L 0) (C 69 (F (C 125 (L 0) (C 168 (F (C 176 (F (C 184 (L 2) (C 219 (L 2) (C 231 (L 2) E)))) (C 218 (F (C 177 (L 2) (C 268 (L 2) (C 273 (L 2) E)))) (C 224 (L 2) E)))) E))) (C 111 (FS (C 164 (F (C 172 (L 0) (C 214 (L 1) (C 217 (L 0) E)))) (C 168 (F (C 176 (F (C 184 (L 2) (C 213 (L 2) (C 219 (L 2) (C 231 (L 0) E))))) (C 213 (L 0) (C 218 (F (C 177 (L 2) (C 262 (L 1) (C 268 (L 2) (C 273 (L 2) E))))) (C 224 (L 2) E))))) E))) (C 153 (L 0) (C 159 (F (C 27 (L 0) (C 69 (L 1) (C 213 (L 1) (C 217 (L 0) E))))) (C 164 (L 1) (C 168 (R 0 2) E)))))))) E))))))
lemma h7_29 : BoundedPred (fun p => grid3Get g7_29 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_29 (by decide +kernel)

def s7_30 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 286), (true, 243), (false, 60), (false, 115)] s7_base
def g7_30 : Grid3 := toGrid3 s7_30
open Cert Kids in
def c7_30 : Cert := (F (C 26 (F (C 34 (L 1) (C 76 (L 1) (C 82 (L 0) (C 130 (L 0) (C 153 (L 0) (C 175 (L 1) E))))))) (C 123 (F (C 33 (L 0) (C 152 (L 2) (C 175 (L 1) E)))) (C 152 (F (C 27 (L 1) (C 160 (L 0) (C 214 (L 1) (C 217 (L 1) E))))) (C 165 (L 1) (C 168 (F (C 33 (L 1) (C 130 (L 1) (C 176 (F (C 40 (L 1) (C 137 (L 0) (C 184 (L 2) (C 214 (L 1) (C 219 (L 2) (C 231 (L 0) E))))))) (C 214 (L 1) (C 218 (F (C 33 (L 1) (C 130 (L 1) (C 177 (L 2) (C 263 (L 1) (C 268 (F (C 33 (L 1) (C 130 (L 1) (C 178 (L 2) (C 312 (L 1) (C 318 (L 1) (C 322 (L 1) E))))))) (C 273 (L 1) E))))))) (C 224 (B (C 187 (L 0) (C 193 (L 1) (C 235 (L 0) (C 326 (L 2) E))))) E))))))) E))))))
lemma h7_30 : BoundedPred (fun p => grid3Get g7_30 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_30 (by decide +kernel)

def s7_31 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 286), (true, 243), (false, 60), (false, 119)] s7_base
def g7_31 : Grid3 := toGrid3 s7_31
open Cert Kids in
def c7_31 : Cert := (B (C 181 (L 2) (C 187 (B (C 132 (L 1) (C 144 (B (C 83 (L 0) (C 136 (L 1) (C 325 (F (C 127 (L 2) (C 164 (L 1) (C 169 (L 0) (C 175 (F (C 134 (L 0) (C 213 (L 0) (C 218 (L 2) E)))) E))))) E)))) (C 326 (F (C 127 (F (C 135 (L 2) (C 164 (L 1) (C 170 (L 2) E)))) (C 164 (L 0) (C 169 (F (C 128 (L 2) (C 213 (L 0) (C 219 (L 1) (C 224 (L 0) E))))) (C 175 (F (C 134 (F (C 142 (L 2) (C 213 (L 2) (C 219 (L 1) E)))) (C 213 (L 0) (C 218 (L 2) E)))) E))))) E)))) (C 193 (F (C 33 (L 0) (C 127 (B (C 138 (L 1) (C 143 (L 1) (C 234 (L 1) (C 325 (L 0) E))))) (C 164 (L 1) (C 169 (B (C 132 (L 0) (C 138 (L 1) (C 143 (L 1) (C 234 (L 1) (C 325 (L 0) E)))))) (C 175 (B (C 138 (L 0) (C 143 (L 1) (C 234 (L 2) (C 325 (F (C 134 (L 2) (C 213 (L 0) (C 218 (L 2) (C 231 (L 2) E))))) E))))) E)))))) (C 235 (B (C 181 (L 2) (C 192 (F (C 33 (L 0) (C 127 (L 1) (C 169 (L 1) (C 175 (L 2) E))))) (C 325 (F (C 127 (L 0) (C 152 (L 0) (C 164 (L 1) (C 169 (L 0) (C 175 (L 2) E)))))) E)))) (C 326 (F (C 127 (B (C 174 (L 2) (C 192 (L 0) (C 234 (L 0) (C 270 (B (C 167 (L 0) (C 192 (L 0) (C 214 (L 0) (C 234 (L 0) (C 311 (L 0) E)))))) (C 276 (F (C 135 (L 0) (C 152 (L 0) (C 164 (L 0) (C 170 (L 0) (C 182 (L 2) E)))))) (C 318 (L 0) E))))))) (C 152 (L 0) (C 164 (L 0) (C 169 (F (C 128 (F (C 136 (L 0) (C 178 (L 0) (C 184 (L 2) (C 213 (L 2) (C 231 (L 1) E)))))) (C 213 (L 0) (C 219 (L 1) (C 224 (L 2) E))))) (C 175 (F (C 134 (F (C 142 (L 2) (C 184 (L 2) (C 190 (L 0) (C 213 (L 2) (C 219 (L 2) E)))))) (C 213 (L 0) (C 218 (L 2) (C 231 (L 0) E))))) E)))))) E))))))
lemma h7_31 : BoundedPred (fun p => grid3Get g7_31 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_31 (by decide +kernel)

def s7_32 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 286), (true, 243), (false, 60)] s7_base
def g7_32 : Grid3 := toGrid3 s7_32
open Cert Kids in
def c7_32 : Cert := (F (C 26 (R 0 0) (C 68 (R 0 1) (C 103 (R 0 2) (C 115 (R 0 3) (C 119 (R 0 4) E))))))
lemma h7_32 : BoundedPred (fun p => grid3Get g7_32 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 5) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_31 (cacheOk_cons_pred h7_30 (cacheOk_cons_pred h7_29 (cacheOk_cons_pred h7_28 (cacheOk_cons_pred h7_27 cacheOk_nil))))) c7_32 (by decide +kernel)

def s7_33 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 286), (true, 243), (false, 102)] s7_base
def g7_33 : Grid3 := toGrid3 s7_33
open Cert Kids in
def c7_33 : Cert := (F (C 26 (F (C 34 (L 1) (C 62 (L 0) (C 82 (L 0) (C 153 (L 0) (C 175 (L 1) E)))))) (C 61 (B (C 181 (B (C 125 (L 1) (C 138 (L 1) (C 173 (L 1) (C 319 (L 0) E))))) (C 187 (B (C 132 (L 1) (C 326 (B (C 125 (L 1) (C 270 (B (C 118 (L 0) (C 214 (L 0) (C 227 (L 0) (C 311 (L 0) E))))) (C 276 (B (C 125 (L 1) (C 221 (L 1) (C 226 (L 1) (C 317 (B (C 118 (L 0) (C 214 (L 0) (C 225 (L 1) (C 267 (L 0) E))))) E))))) (C 318 (B (C 118 (L 0) (C 263 (L 0) (C 275 (B (C 118 (L 0) (C 214 (L 0) (C 219 (L 0) (C 225 (L 1) (C 267 (L 0) E)))))) E)))) E))))) E))) (C 193 (B (C 132 (L 1) (C 138 (B (C 83 (L 0) (C 325 (B (C 76 (L 1) (C 269 (L 0) (C 275 (L 1) (C 317 (L 1) E))))) E))) (C 234 (BS (C 132 (L 1) (C 178 (L 1) (C 184 (L 1) (C 324 (B (C 125 (L 1) (C 171 (L 0) (C 183 (L 1) (C 268 (B (C 118 (L 0) (C 164 (L 0) (C 183 (L 0) (C 225 (L 0) E))))) (C 274 (FS (C 27 (L 2) (C 69 (L 1) (C 111 (L 0) (C 117 (L 1) (C 164 (L 1) (C 168 (L 0) E))))))) (C 316 (L 0) E))))))) E))))) (C 325 (B (C 125 (L 1) (C 233 (BS (C 125 (L 1) (C 171 (L 0) (C 177 (L 1) (C 183 (L 1) (C 274 (R 0 0) (C 316 (L 0) E))))))) (C 269 (B (C 118 (L 0) (C 213 (L 0) (C 233 (F (C 69 (L 0) (C 111 (L 0) (C 117 (L 0) (C 164 (L 0) (C 168 (L 0) E)))))) E)))) (C 275 (B (C 125 (L 1) (C 220 (L 0) (C 232 (L 1) (C 316 (L 0) E))))) (C 317 (B (C 118 (L 0) (C 232 (L 1) (C 262 (L 0) (C 274 (L 0) E))))) E)))))) E))))) (C 235 (B (C 181 (L 1) (C 192 (R 0 1) (C 325 (B (C 174 (L 1) (C 191 (R 0 2) (C 269 (F (C 69 (L 0) (C 111 (L 0) (C 117 (L 0) (C 153 (L 0) (C 164 (L 0) (C 168 (L 0) E))))))) (C 275 (B (C 174 (L 1) (C 190 (L 1) (C 220 (L 0) (C 225 (B (C 174 (L 0) (C 189 (L 1) (C 315 (L 0) E)))) (C 316 (L 0) E)))))) (C 317 (B (C 167 (L 0) (C 190 (L 2) (C 262 (L 0) (C 274 (L 0) E))))) E)))))) E)))) (C 326 (F (C 27 (L 0) (C 69 (F (C 124 (L 0) (C 168 (F (C 176 (F (C 184 (L 2) (C 219 (L 2) (C 231 (L 2) E)))) (C 218 (F (C 177 (L 2) (C 268 (L 2) (C 273 (L 2) E)))) (C 224 (L 2) E)))) E))) (C 111 (FS (C 164 (F (C 172 (L 0) (C 214 (L 1) (C 217 (L 0) E)))) (C 168 (FS (C 176 (F (C 184 (L 2) (C 213 (L 2) (C 219 (L 2) (C 231 (L 0) E))))) (C 213 (L 0) (C 218 (F (C 177 (L 2) (C 262 (L 1) (C 268 (L 2) (C 273 (L 2) E))))) (C 224 (L 2) E))))) E))) (C 117 (F (C 27 (L 0) (C 153 (L 0) (C 168 (R 0 3) E)))) (C 153 (L 0) (C 164 (L 1) (C 168 (R 0 4) E)))))))) E)))))) (C 152 (B (C 181 (L 1) (C 235 (L 1) (C 326 (F (C 27 (L 0) (C 62 (F (C 118 (L 1) (C 213 (L 1) (C 217 (L 0) E)))) (C 206 (L 1) (C 217 (L 0) E))))) E)))) (C 157 (F (C 26 (L 1) (C 68 (F (C 27 (L 1) (C 118 (F (C 172 (L 1) (C 217 (B (C 181 (L 0) (C 187 (L 1) (C 193 (B (C 234 (L 1) (C 325 (L 2) E))) (C 235 (L 1) (C 326 (L 0) E)))))) E))) (C 124 (L 1) (C 172 (L 1) (C 217 (L 1) E)))))) (C 165 (L 1) (C 207 (L 1) (C 213 (L 1) (C 217 (B (C 181 (L 0) (C 187 (B (C 132 (L 0) (C 326 (L 0) E))) (C 193 (L 1) (C 235 (L 1) (C 326 (L 0) E)))))) E))))))) (C 168 (F (C 33 (L 1) (C 176 (B (C 187 (L 0) (C 193 (B (C 138 (L 2) (C 234 (L 2) (C 325 (L 0) E)))) (C 235 (L 2) (C 326 (L 0) E))))) (C 206 (B (C 181 (L 1) (C 187 (L 1) (C 193 (L 1) (C 235 (L 1) (C 326 (L 0) E)))))) (C 218 (F (C 33 (L 1) (C 177 (L 2) (C 255 (L 1) (C 268 (F (C 33 (L 1) (C 178 (L 2) (C 304 (L 2) (C 322 (L 1) E))))) (C 273 (L 2) E)))))) (C 224 (F (C 40 (L 0) (C 183 (L 0) (C 255 (L 1) (C 267 (L 2) E))))) E)))))) E))))))
lemma h7_33 : BoundedPred (fun p => grid3Get g7_33 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_33 (by decide +kernel)

def s7_34 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 286), (true, 243), (false, 108)] s7_base
def g7_34 : Grid3 := toGrid3 s7_34
open Cert Kids in
def c7_34 : Cert := (F (C 25 (F (C 33 (L 0) (C 68 (F (C 34 (L 1) (C 76 (L 1) (C 118 (L 0) (C 124 (F (C 34 (L 0) (C 153 (L 0) (C 175 (L 0) E)))) (C 130 (L 0) (C 153 (L 0) (C 175 (L 1) E)))))))) (C 81 (L 0) (C 152 (L 1) (C 175 (L 1) E)))))) (C 67 (B (C 181 (L 0) (C 187 (B (C 132 (L 1) (C 144 (F (C 26 (L 1) (C 168 (L 1) E))) (C 326 (F (C 26 (L 0) (C 117 (F (C 27 (L 0) (C 168 (F (C 176 (L 1) (C 218 (L 1) (C 224 (L 0) E)))) E))) (C 123 (L 0) (C 168 (L 0) E))))) E)))) (C 193 (F (C 26 (F (C 34 (L 1) (C 76 (L 1) (C 82 (L 0) (C 118 (L 0) (C 130 (L 1) (C 175 (L 1) E))))))) (C 117 (F (C 27 (L 1) (C 168 (B (C 132 (L 0) (C 234 (F (C 34 (L 0) (C 176 (L 2) (C 218 (L 1) (C 224 (L 2) E))))) (C 325 (F (C 176 (L 0) (C 218 (L 1) (C 224 (L 2) E)))) E)))) E))) (C 123 (L 1) (C 168 (B (C 132 (L 0) (C 138 (L 1) (C 234 (L 1) (C 325 (L 1) E))))) E))))) (C 235 (B (C 181 (B (C 125 (L 2) (C 131 (L 1) (C 173 (L 0) (C 318 (L 0) E))))) (C 192 (B (C 132 (L 1) (C 184 (L 1) (C 324 (B (C 125 (L 2) (C 183 (L 1) (C 268 (L 0) (C 274 (L 1) (C 316 (L 0) E)))))) E)))) (C 325 (B (C 174 (L 2) (C 191 (L 1) (C 269 (L 0) (C 275 (F (C 26 (L 2) (C 117 (F (C 27 (L 2) (C 153 (L 1) (C 168 (L 0) E)))) (C 123 (L 0) (C 152 (L 1) (C 168 (L 0) E)))))) (C 317 (L 2) E)))))) E)))) (C 326 (F (C 26 (F (C 76 (L 0) (C 118 (L 0) (C 153 (L 0) (C 175 (L 2) E))))) (C 117 (FS (C 27 (L 0) (C 153 (L 0) (C 168 (F (C 176 (F (C 184 (L 2) (C 219 (L 2) (C 231 (L 2) E)))) (C 218 (F (C 177 (L 2) (C 268 (L 2) (C 273 (L 2) E)))) (C 224 (L 2) E)))) E)))) (C 123 (L 0) (C 152 (F (C 27 (L 0) (C 118 (L 1) (C 160 (L 0) (C 217 (L 0) E))))) (C 168 (R 0 0) E)))))) E)))))) (C 151 (B (C 181 (L 1) (C 187 (B (C 132 (L 1) (C 326 (F (C 26 (L 0) (C 68 (L 1) (C 207 (L 1) (C 213 (L 1) (C 217 (L 0) E)))))) E))) (C 235 (B (C 181 (L 1) (C 325 (B (C 174 (L 1) (C 269 (L 1) (C 275 (L 1) (C 317 (B (C 167 (L 2) (C 262 (L 0) (C 274 (L 1) E)))) E))))) E))) (C 326 (F (C 26 (L 0) (C 68 (F (C 27 (L 0) (C 118 (L 1) (C 124 (L 0) (C 160 (L 0) (C 217 (L 0) E)))))) (C 159 (F (C 27 (L 0) (C 69 (L 1) (C 213 (L 1) (C 217 (L 0) E))))) (C 207 (L 1) (C 213 (L 1) (C 217 (L 0) E))))))) E))))) (C 164 (F (C 25 (L 1) (C 200 (L 1) (C 217 (F (C 32 (L 0) (C 225 (L 2) (C 249 (L 0) (C 267 (FS (C 32 (L 0) (C 226 (L 2) (C 298 (L 1) (C 317 (L 1) (C 322 (L 1) E)))))) (C 273 (L 2) E)))))) E)))) (C 168 (F (C 32 (L 1) (C 176 (F (C 39 (L 1) (C 184 (L 2) (C 200 (L 2) (C 213 (L 2) (C 219 (L 2) (C 231 (L 2) E))))))) (C 200 (L 0) (C 213 (F (C 32 (L 0) (C 221 (L 1) (C 249 (L 0) (C 267 (R 0 1) (C 273 (L 2) E)))))) (C 218 (F (C 32 (L 1) (C 177 (L 2) (C 249 (L 0) (C 262 (F (C 32 (L 0) (C 270 (L 1) (C 298 (L 1) (C 317 (L 1) (C 322 (L 1) E)))))) (C 268 (F (C 32 (L 1) (C 178 (L 2) (C 298 (L 1) (C 311 (L 2) (C 322 (L 1) E)))))) (C 273 (L 2) E))))))) (C 224 (B (C 187 (L 0) (C 193 (L 1) (C 235 (L 0) (C 326 (L 2) E))))) E))))))) E))))))
lemma h7_34 : BoundedPred (fun p => grid3Get g7_34 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_34 (by decide +kernel)

def s7_35 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 286), (true, 243), (false, 119)] s7_base
def g7_35 : Grid3 := toGrid3 s7_35
open Cert Kids in
def c7_35 : Cert := (B (C 181 (B (C 138 (BS (C 82 (B (C 46 (L 0) (C 319 (F (C 151 (L 0) (C 157 (L 0) (C 169 (L 0) E)))) E))) (C 95 (L 0) (C 130 (L 0) (C 319 (B (C 129 (L 1) (C 263 (L 0) (C 269 (L 0) (C 311 (L 0) E))))) E))))) (C 144 (B (C 89 (L 0) (C 136 (L 1) (C 318 (L 2) E)))) (C 173 (L 2) (C 319 (B (C 143 (L 2) (C 166 (L 2) (C 263 (L 2) (C 269 (L 0) (C 311 (L 0) E)))))) E))))) (C 187 (B (C 132 (R 0 0) (C 144 (B (C 83 (L 0) (C 88 (BS (C 34 (L 0) (C 325 (B (C 269 (L 0) (C 275 (L 0) (C 317 (L 0) E)))) E))) (C 136 (L 1) (C 325 (FS (C 127 (L 0) (C 157 (L 0) (C 169 (L 0) (C 175 (L 0) E))))) E))))) (C 326 (F (C 127 (F (C 135 (L 2) (C 151 (L 0) (C 157 (L 0) (C 170 (L 2) E))))) (C 151 (L 0) (C 157 (L 0) (C 169 (B (C 143 (L 1) (C 270 (L 2) (C 276 (L 2) (C 318 (L 0) E))))) (C 175 (L 0) E)))))) E)))) (C 193 (B (C 132 (L 0) (C 138 (B (C 83 (L 0) (C 88 (R 0 1) (C 130 (L 0) (C 325 (R 0 2) E))))) (C 143 (L 1) (C 234 (F (C 32 (L 0) (C 127 (L 2) (C 157 (L 1) (C 169 (L 1) (C 175 (L 2) E)))))) (C 325 (F (C 127 (L 0) (C 157 (L 0) (C 169 (L 0) (C 175 (L 2) E))))) E)))))) (C 235 (B (C 181 (L 2) (C 192 (L 1) (C 325 (F (C 127 (L 0) (C 151 (L 1) (C 157 (L 1) (C 169 (L 0) (C 175 (L 2) E)))))) E)))) (C 326 (F (C 127 (F (C 135 (F (C 143 (L 1) (C 151 (F (C 159 (L 2) (C 206 (L 1) E))) (C 157 (L 2) (C 189 (L 0) E))))) (C 151 (L 0) (C 157 (L 0) (C 170 (L 0) (C 182 (L 0) E)))))) (C 151 (L 0) (C 157 (L 0) (C 169 (B (C 192 (L 1) (C 234 (L 0) (C 270 (L 2) (C 276 (L 0) (C 318 (L 0) E)))))) (C 175 (F (C 134 (B (C 192 (L 2) (C 234 (L 2) (C 270 (L 2) (C 276 (L 2) (C 318 (L 0) E)))))) (C 200 (L 0) (C 206 (L 0) (C 218 (L 2) (C 231 (L 0) E)))))) E)))))) E))))))
lemma h7_35 : BoundedPred (fun p => grid3Get g7_35 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_35 (by decide +kernel)

def s7_36 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 286), (true, 243)] s7_base
def g7_36 : Grid3 := toGrid3 s7_36
open Cert Kids in
def c7_36 : Cert := (F (C 25 (R 0 0) (C 60 (R 0 1) (C 102 (R 0 2) (C 108 (R 0 3) (C 119 (R 0 4) E))))))
lemma h7_36 : BoundedPred (fun p => grid3Get g7_36 p = true) 11 :=
  chunk_sound (n := 7) (B := 11) (len := 5) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_35 (cacheOk_cons_pred h7_34 (cacheOk_cons_pred h7_33 (cacheOk_cons_pred h7_32 (cacheOk_cons_pred h7_26 cacheOk_nil))))) c7_36 (by decide +kernel)

def s7_37 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 286), (true, 327), (false, 25)] s7_base
def g7_37 : Grid3 := toGrid3 s7_37
open Cert Kids in
def c7_37 : Cert := (F (C 61 (F (C 69 (F (C 124 (L 0) (C 126 (F (C 134 (F (C 142 (L 0) (C 173 (L 0) (C 177 (F (C 143 (L 0) (C 185 (L 0) (C 222 (L 0) (C 227 (L 2) (C 233 (L 2) (C 238 (L 0) E))))))) (C 189 (L 0) E))))) (C 173 (L 0) (C 176 (F (C 135 (F (C 143 (L 0) (C 185 (L 0) (C 191 (L 0) (C 222 (L 0) (C 227 (L 2) (C 238 (L 0) E))))))) (C 222 (L 0) (C 226 (L 2) (C 231 (L 0) E))))) (C 182 (L 0) E))))) E))) (C 104 (L 0) (C 117 (F (C 76 (L 0) (C 153 (L 0) (C 173 (L 0) (C 175 (L 0) E))))) (C 126 (F (C 134 (F (C 142 (L 0) (C 153 (L 0) (C 166 (L 0) (C 177 (L 0) (C 189 (L 0) E)))))) (C 153 (L 0) (C 166 (L 0) (C 176 (F (C 135 (L 0) (C 202 (L 0) (C 215 (L 0) (C 226 (L 2) (C 231 (L 0) E)))))) (C 182 (L 0) E)))))) E))))) (C 81 (L 0) (C 103 (L 0) (C 126 (B (C 223 (L 0) (C 242 (F (C 88 (L 0) (C 134 (L 0) (C 152 (L 0) (C 176 (L 1) (C 182 (L 2) E)))))) (C 271 (B (C 216 (L 0) (C 242 (B (C 167 (L 0) (C 186 (L 2) (C 192 (L 1) (C 234 (L 0) E))))) E))) (C 277 (L 0) E))))) E)))))
lemma h7_37 : BoundedPred (fun p => grid3Get g7_37 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_37 (by decide +kernel)

def s7_38 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 286), (true, 327), (false, 60), (false, 26)] s7_base
def g7_38 : Grid3 := toGrid3 s7_38
open Cert Kids in
def c7_38 : Cert := (F (C 69 (F (C 125 (L 0) (C 126 (B (C 223 (L 0) (C 242 (F (C 134 (F (C 142 (L 0) (C 174 (L 2) (C 177 (L 1) (C 189 (L 2) E))))) (C 174 (L 0) (C 176 (F (C 135 (L 1) (C 226 (L 2) (C 231 (L 2) E)))) (C 182 (L 2) E))))) (C 277 (B (C 223 (L 0) (C 241 (F (C 134 (L 0) (C 174 (L 0) (C 176 (L 0) (C 182 (L 2) E))))) E))) E)))) E))) (C 104 (L 0) (C 126 (B (C 223 (L 0) (C 242 (F (C 134 (L 0) (C 153 (L 0) (C 176 (L 1) (C 182 (L 2) E))))) (C 277 (B (C 223 (L 0) (C 241 (L 0) E))) E)))) E))))
lemma h7_38 : BoundedPred (fun p => grid3Get g7_38 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_38 (by decide +kernel)

def s7_39 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 286), (true, 327), (false, 60), (false, 68)] s7_base
def g7_39 : Grid3 := toGrid3 s7_39
open Cert Kids in
def c7_39 : Cert := (F (C 27 (F (C 126 (B (C 242 (B (C 186 (L 2) (C 192 (L 1) (C 234 (F (C 134 (L 1) (C 176 (L 2) (C 182 (L 2) E)))) (C 276 (L 2) E))))) (C 277 (F (C 134 (L 0) (C 176 (L 1) (C 182 (L 2) E)))) E))) E)) (C 104 (F (C 160 (L 0) (C 168 (F (C 176 (F (C 184 (F (C 192 (L 0) (C 209 (L 0) (C 220 (L 2) (C 238 (L 0) E))))) (C 209 (L 0) (C 219 (F (C 185 (L 2) (C 227 (L 2) (C 269 (L 2) (C 275 (L 2) E))))) (C 231 (L 0) E))))) (C 209 (L 0) (C 218 (F (C 177 (F (C 185 (L 0) (C 227 (L 2) (C 233 (L 2) (C 269 (L 2) E))))) (C 268 (L 2) (C 273 (L 0) E)))) (C 224 (F (C 183 (L 2) (C 267 (F (C 184 (L 2) (C 275 (L 2) (C 317 (L 2) E)))) E))) E))))) E))) (C 119 (F (C 127 (F (C 135 (F (C 143 (L 0) (C 153 (L 0) (C 171 (B (C 223 (L 2) (C 242 (L 1) (C 271 (L 0) (C 277 (L 0) (C 319 (L 0) E)))))) (C 189 (L 0) E))))) (C 153 (L 0) (C 170 (F (C 136 (L 0) (C 178 (FS (C 137 (L 0) (C 202 (L 0) (C 221 (L 0) (C 231 (L 1) E))))) (C 202 (L 0) (C 220 (L 1) (C 226 (L 2) (C 231 (L 1) E))))))) (C 182 (B (C 223 (L 0) (C 242 (L 2) (C 271 (L 0) (C 277 (B (C 223 (L 0) (C 241 (L 2) (C 318 (L 2) E)))) (C 319 (F (C 142 (L 0) (C 190 (L 0) (C 202 (L 0) (C 219 (L 2) (C 232 (L 2) (C 238 (L 0) E))))))) E)))))) E))))) (C 153 (L 0) (C 169 (F (C 128 (F (C 136 (L 0) (C 178 (R 0 0) (C 184 (FS (C 143 (L 0) (C 202 (L 0) (C 220 (L 2) (C 238 (L 0) E))))) (C 202 (L 0) (C 220 (L 1) (C 231 (L 1) E))))))) (C 202 (L 0) (C 219 (F (C 129 (L 2) (C 269 (L 2) (C 273 (L 2) E)))) (C 224 (F (C 135 (B (C 242 (L 2) (C 271 (L 1) (C 277 (L 1) (C 319 (L 0) E))))) (C 232 (L 2) (C 268 (L 2) (C 274 (FS (C 135 (B (C 242 (L 1) (C 319 (L 0) E))) (C 317 (L 1) E))) E))))) E))))) (C 175 (F (C 134 (F (C 142 (F (C 185 (L 0) (C 202 (L 0) (C 220 (L 0) E)))) (C 184 (R 0 1) (C 190 (F (C 202 (L 0) (C 219 (L 2) E))) (C 202 (L 0) (C 219 (B (C 242 (L 2) (C 271 (L 2) (C 277 (L 2) (C 319 (L 2) E))))) (C 238 (L 0) E))))))) (C 202 (L 0) (C 218 (F (C 135 (F (C 143 (L 2) (C 185 (L 1) (C 191 (L 2) (C 227 (L 2) (C 269 (L 2) E)))))) (C 226 (L 2) (C 268 (L 2) (C 274 (R 0 2) E))))) (C 231 (L 2) E))))) E))))) E))))
lemma h7_39 : BoundedPred (fun p => grid3Get g7_39 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_39 (by decide +kernel)

def s7_40 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 286), (true, 327), (false, 60), (false, 103)] s7_base
def g7_40 : Grid3 := toGrid3 s7_40
open Cert Kids in
def c7_40 : Cert := (B (C 223 (B (C 167 (L 1) (C 173 (L 1) (C 193 (L 1) (C 264 (L 0) (C 312 (L 2) E)))))) (C 242 (F (C 27 (L 0) (C 69 (F (C 125 (L 0) (C 168 (F (C 176 (F (C 184 (L 2) (C 219 (L 2) (C 231 (L 2) E)))) (C 218 (F (C 177 (L 2) (C 268 (L 2) (C 273 (L 2) E)))) (C 224 (L 2) E)))) E))) (C 111 (FS (C 164 (L 1) (C 168 (F (C 176 (F (C 184 (L 2) (C 213 (L 2) (C 219 (L 0) (C 231 (L 2) E))))) (C 213 (L 0) (C 218 (F (C 177 (L 0) (C 262 (L 0) (C 268 (L 2) (C 273 (L 2) E))))) (C 224 (L 2) E))))) E))) (C 153 (L 0) (C 159 (L 1) (C 164 (L 1) (C 168 (R 0 0) E)))))))) (C 271 (B (C 216 (L 0) (C 242 (F (C 69 (F (C 168 (F (C 176 (L 0) (C 218 (L 0) (C 224 (L 0) E)))) E)) (C 111 (FS (C 164 (L 1) (C 168 (B (C 186 (L 1) (C 192 (L 0) (C 234 (L 0) (C 311 (L 0) E))))) E))) (C 153 (L 1) (C 159 (L 1) (C 164 (L 1) (C 168 (R 0 1) E))))))) (C 312 (B (C 209 (L 0) (C 241 (B (C 160 (L 0) (C 185 (L 0) (C 191 (L 0) (C 233 (L 0) E))))) (C 262 (BS (C 209 (L 0) (C 240 (F (C 111 (F (C 168 (F (C 176 (L 1) (C 218 (L 0) (C 224 (L 0) E)))) E)) (C 153 (L 0) (C 159 (L 0) (C 168 (L 0) E))))) E))) E)))) E)))) (C 277 (B (C 223 (B (C 167 (L 1) (C 173 (L 1) (C 192 (L 2) (C 215 (L 0) (C 311 (L 0) E)))))) (C 241 (F (C 27 (L 0) (C 69 (F (C 125 (L 0) (C 168 (FS (C 176 (L 0) (C 218 (L 2) (C 224 (L 2) E)))) E))) (C 111 (F (C 164 (L 1) (C 168 (R 0 3) E))) (C 153 (L 2) (C 159 (L 2) (C 164 (L 1) (C 168 (L 0) E)))))))) (C 318 (B (C 216 (L 0) (C 240 (B (C 167 (L 1) (C 184 (L 2) (C 190 (L 2) (C 232 (B (C 167 (L 1) (C 177 (L 1) (C 189 (L 2) (C 224 (L 0) (C 266 (L 1) E)))))) (C 267 (L 0) E)))))) (C 262 (R 0 2) (C 268 (L 0) E))))) E)))) (C 319 (B (C 216 (L 0) (C 241 (F (C 69 (F (C 168 (FS (C 176 (L 0) (C 218 (L 0) (C 224 (L 2) E)))) E)) (C 111 (F (C 164 (L 0) (C 168 (R 0 4) E))) (C 153 (L 0) (C 159 (L 1) (C 164 (L 0) (C 168 (L 0) E))))))) (C 264 (B (C 209 (L 0) (C 214 (L 0) (C 241 (B (C 160 (L 0) (C 165 (L 0) (C 185 (L 0) (C 191 (L 0) (C 233 (L 0) E)))))) E)))) (C 276 (B (C 216 (L 0) (C 220 (L 0) (C 240 (B (C 167 (L 1) (C 171 (L 2) (C 184 (L 2) (C 190 (L 2) (C 232 (F (C 69 (L 0) (C 111 (L 0) (C 153 (L 2) (C 159 (L 2) (C 164 (L 2) (C 168 (L 1) E))))))) (C 267 (L 0) E))))))) (C 268 (L 0) E))))) (C 311 (F (C 111 (L 2) (C 153 (L 0) (C 159 (L 0) (C 168 (B (C 209 (L 0) (C 240 (L 2) (C 257 (L 0) (C 275 (L 0) E))))) E))))) E)))))) E))))))
lemma h7_40 : BoundedPred (fun p => grid3Get g7_40 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_40 (by decide +kernel)

def s7_41 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 286), (true, 327), (false, 60), (false, 119)] s7_base
def g7_41 : Grid3 := toGrid3 s7_41
open Cert Kids in
def c7_41 : Cert := (F (C 127 (F (C 135 (F (C 143 (F (C 152 (B (C 223 (L 1) (C 242 (L 0) (C 271 (L 2) (C 277 (L 0) (C 319 (L 0) E)))))) (C 165 (L 0) E))) (C 152 (B (C 223 (L 1) (C 242 (L 2) (C 271 (L 0) (C 277 (L 0) (C 319 (L 0) E)))))) (C 164 (F (C 144 (L 2) (C 172 (L 0) (C 201 (L 0) (C 214 (L 2) (C 220 (L 2) (C 238 (L 0) E))))))) (C 189 (L 0) E))))) (C 152 (B (C 223 (L 1) (C 242 (L 0) (C 271 (L 0) (C 277 (L 0) (C 319 (L 0) E)))))) (C 164 (F (C 137 (L 0) (C 172 (L 0) (C 201 (L 0) (C 214 (L 0) (C 219 (L 2) (C 231 (L 0) E))))))) (C 170 (B (C 223 (L 2) (C 242 (L 2) (C 271 (B (C 216 (L 0) (C 242 (B (C 186 (L 2) (C 192 (L 0) (C 234 (L 1) (C 311 (L 0) E))))) (C 312 (L 0) E)))) (C 277 (L 0) (C 319 (L 0) E)))))) (C 182 (B (C 223 (L 0) (C 242 (L 2) (C 271 (B (C 216 (L 0) (C 242 (L 2) (C 312 (L 0) E)))) (C 277 (L 0) (C 319 (B (C 216 (L 0) (C 241 (L 2) (C 264 (L 0) (C 276 (L 0) (C 311 (L 0) E)))))) E)))))) E)))))) (C 152 (B (C 223 (L 1) (C 242 (L 0) (C 271 (L 0) (C 277 (L 0) (C 319 (L 0) E)))))) (C 164 (B (C 223 (L 2) (C 242 (L 1) (C 271 (L 1) (C 277 (L 0) (C 319 (L 0) E)))))) (C 169 (F (C 128 (B (C 223 (B (C 193 (L 2) (C 264 (L 0) (C 312 (L 0) E)))) (C 242 (L 0) (C 271 (B (C 216 (L 0) (C 242 (B (C 186 (L 2) (C 192 (L 1) (C 234 (L 0) (C 311 (L 0) E))))) (C 312 (B (C 209 (L 0) (C 241 (L 0) (C 262 (L 0) E)))) E)))) (C 277 (B (C 223 (L 2) (C 241 (L 0) (C 318 (L 0) E)))) (C 319 (B (C 216 (L 0) (C 241 (L 0) (C 264 (L 0) (C 276 (L 0) (C 311 (L 0) E)))))) E)))))) (C 201 (L 0) (C 213 (L 0) (C 219 (F (C 129 (L 2) (C 250 (L 0) (C 262 (L 0) (C 273 (L 2) E))))) (C 224 (F (C 135 (B (C 242 (L 2) (C 271 (B (C 242 (L 1) (C 312 (L 0) E))) (C 277 (L 2) (C 319 (L 0) E))))) (C 232 (L 2) (C 250 (L 0) (C 262 (L 0) (C 268 (L 2) (C 274 (L 2) E))))))) E)))))) (C 175 (F (C 134 (B (C 223 (L 0) (C 242 (L 2) (C 271 (B (C 216 (L 0) (C 242 (L 2) (C 312 (B (C 209 (L 0) (C 241 (L 0) (C 262 (L 0) E)))) E)))) (C 277 (B (C 223 (L 2) (C 241 (L 2) (C 318 (L 0) E)))) (C 319 (B (C 216 (L 0) (C 241 (L 0) (C 264 (L 0) (C 276 (L 0) (C 311 (L 0) E)))))) E)))))) (C 201 (L 0) (C 213 (L 0) (C 218 (F (C 135 (L 2) (C 226 (L 2) (C 250 (L 0) (C 262 (L 0) (C 268 (L 2) (C 274 (L 2) E))))))) (C 231 (L 0) E)))))) E))))))
lemma h7_41 : BoundedPred (fun p => grid3Get g7_41 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_41 (by decide +kernel)

def s7_42 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 286), (true, 327), (false, 60)] s7_base
def g7_42 : Grid3 := toGrid3 s7_42
open Cert Kids in
def c7_42 : Cert := (F (C 26 (R 0 1) (C 68 (R 0 2) (C 103 (R 0 3) (C 115 (R 2 0) (C 119 (R 0 4) E))))))
lemma h7_42 : BoundedPred (fun p => grid3Get g7_42 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 5) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_41 (cacheOk_cons_pred h7_40 (cacheOk_cons_pred h7_39 (cacheOk_cons_pred h7_38 (cacheOk_cons_pred h7_30 cacheOk_nil))))) c7_42 (by decide +kernel)

def s7_43 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 286), (true, 327), (false, 102)] s7_base
def g7_43 : Grid3 := toGrid3 s7_43
open Cert Kids in
def c7_43 : Cert := (F (C 26 (L 0) (C 61 (B (C 223 (B (C 167 (L 0) (C 173 (L 1) (C 193 (L 1) (C 264 (L 0) (C 312 (L 2) E)))))) (C 242 (F (C 27 (L 0) (C 69 (F (C 124 (L 0) (C 168 (F (C 176 (F (C 184 (L 2) (C 219 (L 2) (C 231 (L 2) E)))) (C 218 (F (C 177 (L 2) (C 268 (L 2) (C 273 (L 2) E)))) (C 224 (L 2) E)))) E))) (C 111 (FS (C 164 (L 1) (C 168 (FS (C 176 (F (C 184 (L 2) (C 213 (L 2) (C 219 (L 0) (C 231 (L 2) E))))) (C 213 (L 0) (C 218 (F (C 177 (L 0) (C 262 (L 0) (C 268 (L 2) (C 273 (L 2) E))))) (C 224 (L 2) E))))) E))) (C 117 (F (C 27 (L 0) (C 153 (L 0) (C 168 (R 0 0) E)))) (C 153 (L 0) (C 164 (L 1) (C 168 (R 0 1) E)))))))) (C 271 (B (C 216 (L 0) (C 242 (B (C 167 (L 0) (C 186 (L 1) (C 192 (BS (C 118 (L 0) (C 233 (FS (C 69 (L 0) (C 111 (L 0) (C 117 (L 0) (C 168 (L 0) E))))) E))) (C 234 (F (C 69 (L 0) (C 111 (L 0) (C 117 (L 0) (C 153 (L 0) (C 164 (L 1) (C 168 (L 0) E))))))) (C 311 (B (C 160 (L 0) (C 191 (L 0) (C 233 (L 0) E)))) E)))))) (C 312 (B (C 209 (L 0) (C 241 (B (C 160 (L 0) (C 185 (L 0) (C 191 (L 0) (C 233 (L 0) E))))) (C 262 (BS (C 209 (L 0) (C 240 (F (C 111 (F (C 168 (F (C 176 (L 1) (C 218 (L 0) (C 224 (L 0) E)))) E)) (C 153 (L 0) (C 168 (L 0) E)))) E))) E)))) E)))) (C 277 (B (C 223 (B (C 167 (L 0) (C 173 (L 1) (C 192 (L 0) (C 215 (L 0) (C 311 (L 0) E)))))) (C 241 (F (C 27 (L 0) (C 69 (F (C 124 (L 0) (C 168 (FS (C 176 (L 0) (C 218 (L 2) (C 224 (L 2) E)))) E))) (C 111 (F (C 164 (L 1) (C 168 (R 0 5) E))) (C 117 (F (C 27 (L 0) (C 153 (L 2) (C 168 (R 0 5) E)))) (C 153 (L 2) (C 164 (L 1) (C 168 (L 0) E)))))))) (C 318 (B (C 216 (L 0) (C 240 (B (C 167 (L 0) (C 184 (R 2 2) (C 190 (L 2) (C 232 (B (C 167 (L 0) (C 177 (L 1) (C 189 (L 0) (C 224 (L 0) (C 266 (L 0) E)))))) (C 267 (L 0) E)))))) (C 262 (R 0 4) (C 268 (L 0) E))))) E)))) (C 319 (B (C 216 (L 0) (C 241 (B (C 167 (L 0) (C 185 (R 2 3) (C 191 (L 2) (C 233 (B (C 167 (L 0) (C 178 (L 1) (C 190 (L 2) (C 274 (L 0) E))))) (C 275 (F (C 69 (L 0) (C 111 (L 0) (C 117 (L 0) (C 153 (L 0) (C 164 (L 0) (C 168 (L 0) E))))))) E)))))) (C 264 (B (C 209 (L 0) (C 214 (L 0) (C 241 (B (C 160 (L 0) (C 165 (L 0) (C 185 (L 0) (C 191 (L 0) (C 233 (L 0) E)))))) E)))) (C 276 (B (C 216 (L 0) (C 220 (L 0) (C 240 (B (C 167 (L 0) (C 171 (L 0) (C 184 (R 2 2) (C 190 (L 2) (C 232 (F (C 69 (L 0) (C 111 (L 0) (C 117 (L 0) (C 153 (L 2) (C 164 (L 2) (C 168 (L 1) E))))))) (C 267 (L 0) E))))))) (C 268 (L 0) E))))) (C 311 (F (C 111 (L 2) (C 153 (L 0) (C 168 (L 2) E)))) E)))))) E)))))) (C 152 (F (C 27 (L 0) (C 62 (F (C 118 (L 1) (C 213 (L 0) (C 217 (L 0) E)))) (C 202 (L 0) (C 206 (L 1) (C 217 (L 0) E)))))) (C 157 (B (C 223 (L 2) (C 242 (L 1) (C 271 (L 1) (C 277 (B (C 223 (L 1) (C 241 (L 1) (C 318 (L 0) E)))) (C 319 (B (C 216 (L 2) (C 241 (L 1) (C 264 (L 0) (C 276 (L 0) (C 311 (L 0) E)))))) E)))))) (C 168 (F (C 176 (F (C 184 (F (C 192 (L 0) (C 201 (L 0) (C 206 (F (C 193 (L 0) (C 214 (L 0) (C 250 (L 0) (C 256 (L 1) (C 262 (L 0) E)))))) (C 238 (L 0) E))))) (C 201 (L 0) (C 206 (L 0) (C 219 (L 2) (C 231 (L 0) E)))))) (C 201 (L 0) (C 206 (L 0) (C 218 (B (C 242 (L 0) (C 271 (L 2) (C 277 (L 2) (C 319 (L 0) E))))) (C 224 (F (C 183 (L 2) (C 250 (L 0) (C 255 (L 0) (C 267 (L 2) E))))) E)))))) E))))))
lemma h7_43 : BoundedPred (fun p => grid3Get g7_43 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_43 (by decide +kernel)

def s7_44 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 286), (true, 327), (false, 108)] s7_base
def g7_44 : Grid3 := toGrid3 s7_44
open Cert Kids in
def c7_44 : Cert := (F (C 25 (F (C 68 (FS (C 76 (L 1) (C 118 (L 0) (C 124 (L 0) (C 130 (L 0) (C 153 (L 0) (C 175 (L 0) E))))))) (C 81 (L 0) (C 152 (L 0) (C 175 (L 0) E))))) (C 67 (F (C 26 (R 0 0) (C 117 (F (C 27 (L 0) (C 153 (L 0) (C 168 (F (C 176 (F (C 184 (F (C 192 (L 0) (C 202 (L 0) (C 220 (L 2) (C 238 (L 0) E))))) (C 202 (L 0) (C 219 (F (C 185 (L 2) (C 227 (L 2) (C 269 (L 2) (C 275 (L 2) E))))) (C 231 (L 0) E))))) (C 202 (L 0) (C 218 (F (C 177 (F (C 185 (L 0) (C 227 (L 2) (C 233 (L 2) (C 269 (L 2) E))))) (C 268 (L 2) (C 273 (L 0) E)))) (C 224 (F (C 183 (L 2) (C 267 (F (C 184 (L 2) (C 275 (L 2) (C 317 (L 2) E)))) E))) E))))) E)))) (C 123 (L 0) (C 152 (F (C 27 (L 0) (C 118 (L 1) (C 160 (L 0) (C 202 (L 0) (C 208 (L 1) (C 217 (L 0) E))))))) (C 168 (F (C 130 (L 0) (C 176 (F (C 137 (L 0) (C 184 (F (C 144 (L 0) (C 192 (L 0) (C 201 (L 0) (C 220 (L 2) (C 238 (L 0) E)))))) (C 201 (L 0) (C 219 (L 2) (C 231 (L 2) E)))))) (C 201 (L 0) (C 218 (F (C 130 (L 0) (C 177 (L 2) (C 250 (L 0) (C 268 (L 2) (C 273 (L 1) E)))))) (C 224 (F (C 137 (L 0) (C 183 (L 2) (C 250 (L 0) (C 267 (L 1) E))))) E)))))) E)))))) (C 151 (F (C 26 (L 0) (C 68 (F (C 27 (L 0) (C 118 (L 1) (C 124 (L 0) (C 160 (L 0) (C 202 (L 0) (C 217 (L 0) E))))))) (C 159 (F (C 27 (L 0) (C 69 (L 1) (C 202 (L 0) (C 213 (L 1) (C 217 (L 0) E)))))) (C 201 (L 1) (C 207 (L 1) (C 213 (L 0) (C 217 (L 0) E)))))))) (C 164 (F (C 25 (L 0) (C 200 (L 1) (C 217 (L 2) E)))) (C 168 (B (C 223 (L 2) (C 242 (B (C 186 (L 1) (C 192 (L 1) (C 234 (L 1) (C 276 (L 0) (C 318 (L 0) E)))))) (C 271 (B (C 216 (L 1) (C 242 (L 1) (C 312 (L 0) E)))) (C 277 (L 0) (C 319 (B (C 216 (L 0) (C 241 (L 0) (C 264 (L 0) (C 276 (L 0) (C 311 (L 0) E)))))) E)))))) E))))))
lemma h7_44 : BoundedPred (fun p => grid3Get g7_44 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_44 (by decide +kernel)

def s7_45 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 286), (true, 327), (false, 119)] s7_base
def g7_45 : Grid3 := toGrid3 s7_45
open Cert Kids in
def c7_45 : Cert := (B (C 223 (B (C 167 (L 1) (C 173 (L 2) (C 193 (L 1) (C 264 (F (C 32 (L 0) (C 127 (F (C 39 (L 1) (C 135 (F (C 46 (L 1) (C 143 (L 2) (C 151 (L 1) (C 157 (L 2) (C 189 (L 0) E)))))) (C 151 (L 1) (C 157 (L 2) (C 170 (L 2) (C 182 (L 1) E))))))) (C 151 (L 1) (C 157 (L 2) (C 169 (FS (C 32 (L 0) (C 128 (L 2) (C 200 (L 1) (C 206 (L 2) E))))) (C 175 (F (C 39 (L 0) (C 134 (L 2) (C 200 (L 1) (C 206 (L 2) E))))) E))))))) (C 312 (B (C 160 (L 1) (C 192 (L 0) (C 257 (F (C 127 (L 0) (C 151 (L 0) (C 157 (L 0) (C 169 (L 0) (C 175 (L 0) E)))))) (C 262 (L 0) (C 304 (L 0) E)))))) E)))))) (C 242 (F (C 32 (L 0) (C 127 (F (C 39 (L 0) (C 135 (L 0) (C 151 (L 0) (C 157 (L 1) (C 170 (L 2) (C 182 (L 2) E))))))) (C 151 (L 0) (C 157 (L 1) (C 169 (F (C 32 (L 1) (C 128 (L 1) (C 206 (L 1) (C 219 (L 2) (C 224 (L 2) E)))))) (C 175 (F (C 39 (L 0) (C 134 (L 2) (C 206 (L 1) (C 218 (L 2) (C 231 (L 2) E)))))) E))))))) (C 271 (B (C 216 (F (C 32 (L 0) (C 127 (B (C 160 (L 1) (C 166 (L 2) (C 193 (L 2) (C 208 (B (C 153 (L 1) (C 193 (L 2) (C 298 (L 0) E)))) (C 305 (L 0) E)))))) (C 151 (L 0) (C 157 (L 2) (C 169 (R 0 0) (C 175 (L 1) E))))))) (C 242 (B (C 167 (L 1) (C 186 (B (C 130 (L 0) (C 143 (L 1) (C 227 (L 2) (C 311 (L 2) E))))) (C 192 (L 1) (C 234 (B (C 167 (L 1) (C 179 (L 2) (C 191 (L 1) (C 226 (L 0) E))))) (C 311 (F (C 127 (L 0) (C 151 (L 0) (C 157 (L 0) (C 169 (L 0) (C 175 (L 2) E)))))) E)))))) (C 312 (F (C 127 (B (C 209 (L 0) (C 241 (L 0) (C 256 (L 0) (C 262 (L 0) (C 304 (L 0) E)))))) (C 151 (L 0) (C 157 (L 0) (C 169 (F (C 128 (B (C 209 (L 1) (C 241 (L 0) (C 256 (L 0) (C 262 (L 0) (C 304 (L 1) E)))))) (C 200 (L 1) (C 206 (L 0) (C 219 (L 2) (C 224 (L 2) E)))))) (C 175 (F (C 134 (B (C 209 (L 1) (C 241 (L 0) (C 256 (L 0) (C 262 (L 0) (C 304 (L 0) E)))))) (C 200 (L 1) (C 206 (L 0) (C 218 (L 2) (C 231 (L 2) E)))))) E)))))) E)))) (C 277 (B (C 223 (F (C 127 (F (C 135 (F (C 143 (L 0) (C 151 (L 1) (C 157 (L 2) (C 189 (L 1) E))))) (C 151 (L 1) (C 157 (L 2) (C 170 (L 2) (C 182 (L 1) E)))))) (C 151 (L 1) (C 157 (L 2) (C 169 (L 2) (C 175 (L 1) E)))))) (C 241 (F (C 127 (L 0) (C 151 (L 2) (C 157 (L 1) (C 169 (L 1) (C 175 (L 2) E)))))) (C 318 (F (C 127 (B (C 216 (L 0) (C 240 (L 0) (C 262 (L 0) (C 268 (L 0) E))))) (C 151 (L 0) (C 157 (L 0) (C 169 (L 0) (C 175 (B (C 216 (L 1) (C 240 (L 0) (C 262 (L 0) (C 268 (L 0) E))))) E)))))) E)))) (C 319 (F (C 127 (F (C 135 (F (C 143 (L 1) (C 151 (F (C 159 (L 0) (C 201 (L 1) (C 206 (L 2) (C 238 (L 0) E))))) (C 157 (F (C 165 (L 0) (C 200 (L 2) (C 213 (L 0) (C 238 (L 0) E))))) (C 189 (L 0) E))))) (C 151 (L 0) (C 157 (L 0) (C 170 (B (C 216 (L 2) (C 241 (L 1) (C 264 (L 0) (C 276 (L 0) (C 311 (L 0) E)))))) (C 182 (B (C 216 (L 1) (C 241 (L 2) (C 264 (L 0) (C 276 (L 0) (C 311 (L 0) E)))))) E)))))) (C 151 (L 0) (C 157 (L 0) (C 169 (F (C 128 (F (C 136 (L 0) (C 178 (L 0) (C 184 (FS (C 143 (L 0) (C 200 (L 0) (C 206 (L 0) (C 238 (L 0) E))))) (C 200 (L 0) (C 206 (L 0) (C 231 (L 0) E))))))) (C 200 (L 0) (C 206 (L 0) (C 219 (L 0) (C 224 (L 2) E)))))) (C 175 (F (C 134 (F (C 142 (F (C 185 (L 0) (C 200 (L 0) (C 206 (L 0) E)))) (C 184 (R 0 1) (C 190 (L 0) (C 200 (L 0) (C 206 (L 0) (C 219 (L 2) (C 238 (L 0) E)))))))) (C 200 (L 0) (C 206 (L 0) (C 218 (L 2) (C 231 (L 0) E)))))) E)))))) E))))))
lemma h7_45 : BoundedPred (fun p => grid3Get g7_45 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_45 (by decide +kernel)

def s7_46 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 286), (true, 327)] s7_base
def g7_46 : Grid3 := toGrid3 s7_46
open Cert Kids in
def c7_46 : Cert := (F (C 25 (R 0 0) (C 60 (R 0 1) (C 102 (R 0 2) (C 108 (R 0 3) (C 119 (R 0 4) E))))))
lemma h7_46 : BoundedPred (fun p => grid3Get g7_46 p = true) 11 :=
  chunk_sound (n := 7) (B := 11) (len := 5) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_45 (cacheOk_cons_pred h7_44 (cacheOk_cons_pred h7_43 (cacheOk_cons_pred h7_42 (cacheOk_cons_pred h7_37 cacheOk_nil))))) c7_46 (by decide +kernel)

def s7_47 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 286)] s7_base
def g7_47 : Grid3 := toGrid3 s7_47
open Cert Kids in
def c7_47 : Cert := (B (C 230 (R 0 0) (C 243 (R 0 1) (C 327 (R 0 2) E))))
lemma h7_47 : BoundedPred (fun p => grid3Get g7_47 p = true) 12 :=
  chunk_sound (n := 7) (B := 12) (len := 3) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_46 (cacheOk_cons_pred h7_36 (cacheOk_cons_pred h7_25 cacheOk_nil))) c7_47 (by decide +kernel)

def s7_48 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 237), (false, 25)] s7_base
def g7_48 : Grid3 := toGrid3 s7_48
open Cert Kids in
def c7_48 : Cert := (F (C 33 (L 0) (C 61 (F (C 34 (L 0) (C 69 (F (C 124 (L 0) (C 126 (B (C 181 (L 1) (C 187 (L 2) (C 193 (L 1) (C 229 (L 0) (C 326 (F (C 134 (L 0) (C 173 (L 0) (C 176 (L 2) (C 182 (L 0) E))))) E)))))) E))) (C 104 (L 0) (C 117 (F (C 34 (L 0) (C 76 (L 1) (C 153 (L 0) (C 173 (L 1) (C 175 (L 0) E)))))) (C 126 (L 0) E)))))) (C 81 (L 0) (C 103 (L 0) (C 126 (B (C 181 (L 0) (C 187 (L 2) (C 193 (L 1) (C 229 (L 0) (C 326 (L 0) E)))))) E))))))
lemma h7_48 : BoundedPred (fun p => grid3Get g7_48 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_48 (by decide +kernel)

def s7_49 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 237), (false, 60), (false, 26)] s7_base
def g7_49 : Grid3 := toGrid3 s7_49
open Cert Kids in
def c7_49 : Cert := (F (C 34 (L 1) (C 69 (F (C 125 (L 0) (C 126 (B (C 181 (L 0) (C 187 (L 2) (C 193 (L 1) (C 229 (L 0) (C 326 (B (C 174 (L 0) (C 192 (L 2) (C 276 (L 0) E)))) E)))))) E))) (C 82 (L 0) (C 104 (L 0) (C 126 (F (C 89 (L 0) (C 134 (L 0) (C 153 (L 0) (C 176 (L 1) (C 182 (L 0) E)))))) E))))))
lemma h7_49 : BoundedPred (fun p => grid3Get g7_49 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_49 (by decide +kernel)

def s7_50 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 237), (false, 60), (false, 68)] s7_base
def g7_50 : Grid3 := toGrid3 s7_50
open Cert Kids in
def c7_50 : Cert := (F (C 27 (F (C 83 (L 0) (C 126 (F (C 134 (L 1) (C 176 (F (C 135 (L 2) (C 226 (L 2) E))) (C 182 (L 0) E)))) E))) (C 104 (F (C 160 (L 0) (C 168 (F (C 176 (F (C 184 (L 1) (C 219 (F (C 185 (L 1) (C 227 (L 0) (C 269 (L 0) (C 275 (L 2) E))))) E))) (C 218 (F (C 177 (L 2) (C 268 (L 1) (C 273 (L 0) E)))) (C 224 (L 0) E)))) E))) (C 119 (F (C 34 (L 0) (C 127 (F (C 135 (F (C 143 (L 2) (C 153 (L 1) (C 171 (L 1) (C 189 (L 1) E))))) (C 153 (L 0) (C 170 (B (C 181 (L 2) (C 187 (L 2) (C 193 (L 0) (C 229 (L 2) (C 326 (L 0) E)))))) (C 182 (B (C 193 (L 2) (C 229 (L 2) (C 326 (F (C 142 (L 0) (C 190 (L 1) (C 219 (L 1) E)))) E)))) E))))) (C 153 (L 0) (C 169 (F (C 34 (L 0) (C 128 (F (C 136 (L 1) (C 178 (L 2) (C 184 (L 2) (C 220 (L 2) E))))) (C 219 (B (C 181 (L 2) (C 187 (B (C 132 (L 0) (C 144 (L 1) (C 326 (L 1) E)))) (C 193 (L 1) (C 229 (L 2) (C 326 (L 1) E)))))) (C 224 (F (C 135 (B (C 187 (L 2) (C 193 (L 2) (C 326 (L 2) E)))) (C 268 (B (C 187 (L 2) (C 193 (L 0) (C 326 (L 2) E)))) (C 274 (BS (C 187 (L 2) (C 193 (L 2) (C 326 (L 2) E)))) E)))) E))))) (C 175 (F (C 134 (F (C 142 (L 2) (C 184 (L 2) (C 190 (F (C 219 (L 1) E)) (C 219 (F (C 143 (L 2) (C 185 (L 1) (C 227 (L 2) (C 269 (L 1) (C 275 (L 2) E)))))) E))))) (C 218 (F (C 135 (B (C 187 (L 2) (C 193 (L 2) (C 229 (L 2) (C 326 (L 2) E))))) (C 226 (L 2) (C 268 (F (C 136 (L 2) (C 227 (L 2) (C 318 (L 2) (C 323 (L 0) E))))) (C 274 (R 0 0) E))))) E))) E)))))) E))))
lemma h7_50 : BoundedPred (fun p => grid3Get g7_50 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_50 (by decide +kernel)

def s7_51 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 237), (false, 60), (false, 103)] s7_base
def g7_51 : Grid3 := toGrid3 s7_51
open Cert Kids in
def c7_51 : Cert := (B (C 181 (L 1) (C 187 (B (C 132 (L 1) (C 326 (F (C 27 (L 0) (C 69 (F (C 125 (L 0) (C 168 (F (C 176 (L 1) (C 218 (L 1) (C 224 (L 0) E)))) E))) (C 111 (F (C 164 (F (C 172 (L 0) (C 214 (L 0) (C 217 (L 0) E)))) (C 168 (B (C 270 (L 1) (C 276 (B (C 221 (L 0) (C 226 (L 2) (C 317 (L 0) E)))) (C 318 (B (C 263 (L 0) (C 275 (L 0) E))) E)))) E))) (C 164 (L 1) (C 168 (L 0) E)))))) E))) (C 193 (B (C 132 (L 1) (C 185 (F (C 27 (L 1) (C 69 (L 1) (C 111 (L 1) (C 168 (L 1) E))))) (C 325 (F (C 27 (L 2) (C 69 (F (C 125 (L 2) (C 168 (L 1) E))) (C 111 (F (C 164 (L 0) (C 168 (F (C 176 (L 0) (C 213 (L 0) (C 218 (L 0) (C 224 (L 2) E))))) E))) (C 164 (L 1) (C 168 (L 1) E)))))) E)))) (C 229 (B (C 174 (L 1) (C 193 (L 2) (C 319 (B (C 167 (L 1) (C 192 (L 2) (C 263 (L 0) (C 269 (L 0) (C 311 (L 2) E)))))) E)))) (C 326 (F (C 27 (L 2) (C 69 (F (C 125 (L 2) (C 168 (F (C 176 (F (C 184 (L 0) (C 219 (L 2) E))) (C 218 (L 2) (C 224 (L 2) E)))) E))) (C 111 (F (C 164 (L 0) (C 168 (F (C 176 (B (C 192 (L 2) (C 222 (L 2) (C 270 (L 2) (C 276 (L 2) (C 318 (L 0) E)))))) (C 213 (L 0) (C 218 (F (C 177 (L 2) (C 262 (L 1) (C 268 (L 2) (C 273 (L 2) E))))) (C 224 (L 0) E))))) E))) (C 153 (L 0) (C 159 (L 1) (C 164 (L 1) (C 168 (B (C 192 (L 1) (C 222 (L 2) (C 270 (L 2) (C 276 (L 0) (C 318 (L 0) E)))))) E)))))))) E))))))
lemma h7_51 : BoundedPred (fun p => grid3Get g7_51 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_51 (by decide +kernel)

def s7_52 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 237), (false, 60), (false, 115)] s7_base
def g7_52 : Grid3 := toGrid3 s7_52
open Cert Kids in
def c7_52 : Cert := (F (C 26 (B (C 181 (L 0) (C 187 (L 0) (C 193 (L 1) (C 229 (L 0) (C 326 (L 2) E)))))) (C 123 (L 2) (C 152 (L 1) (C 165 (F (C 26 (L 1) (C 201 (L 1) (C 217 (L 1) E)))) (C 168 (B (C 181 (L 2) (C 187 (B (C 132 (L 0) (C 144 (L 1) (C 326 (L 0) E)))) (C 193 (L 1) (C 229 (L 2) (C 326 (B (C 192 (L 1) (C 222 (L 1) (C 270 (L 0) (C 276 (L 0) (C 318 (L 0) E)))))) E)))))) E))))))
lemma h7_52 : BoundedPred (fun p => grid3Get g7_52 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_52 (by decide +kernel)

def s7_53 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 237), (false, 60), (false, 119)] s7_base
def g7_53 : Grid3 := toGrid3 s7_53
open Cert Kids in
def c7_53 : Cert := (B (C 181 (L 2) (C 187 (B (C 132 (L 1) (C 144 (B (C 83 (L 0) (C 136 (L 1) (C 325 (F (C 127 (L 2) (C 164 (L 1) (C 169 (L 0) (C 175 (F (C 134 (L 0) (C 213 (L 0) (C 218 (L 2) E)))) E))))) E)))) (C 326 (F (C 127 (F (C 135 (L 2) (C 164 (L 1) (C 170 (L 2) E)))) (C 164 (L 0) (C 169 (F (C 128 (L 2) (C 213 (L 0) (C 219 (L 1) (C 224 (L 0) E))))) (C 175 (F (C 134 (F (C 142 (L 2) (C 213 (L 2) (C 219 (L 1) E)))) (C 213 (L 0) (C 218 (L 2) E)))) E))))) E)))) (C 193 (B (C 132 (L 0) (C 138 (F (C 33 (L 0) (C 127 (L 1) (C 164 (L 1) (C 169 (L 1) (C 175 (L 0) E)))))) (C 143 (L 1) (C 185 (L 1) (C 325 (L 2) E)))))) (C 229 (B (C 174 (L 2) (C 193 (F (C 127 (L 2) (C 164 (L 0) (C 169 (L 2) (C 175 (L 2) E))))) (C 319 (F (C 127 (B (C 167 (L 0) (C 192 (L 0) (C 263 (L 0) (C 269 (L 0) (C 311 (L 0) E)))))) (C 152 (L 0) (C 164 (L 0) (C 169 (L 2) (C 175 (F (C 134 (L 2) (C 213 (L 0) (C 218 (L 2) E)))) E)))))) E)))) (C 326 (F (C 127 (F (C 135 (F (C 143 (L 0) (C 152 (B (C 174 (L 0) (C 222 (L 1) (C 270 (L 0) (C 276 (L 0) (C 318 (L 0) E)))))) (C 164 (L 0) (C 189 (L 0) E))))) (C 152 (L 0) (C 164 (L 0) (C 170 (L 2) (C 182 (F (C 142 (L 2) (C 190 (L 0) (C 201 (L 0) (C 213 (L 0) (C 219 (L 1) E)))))) E)))))) (C 152 (L 0) (C 164 (L 0) (C 169 (F (C 128 (L 2) (C 201 (L 0) (C 213 (L 0) (C 219 (L 1) (C 224 (L 2) E)))))) (C 175 (F (C 134 (B (C 192 (L 2) (C 222 (L 2) (C 270 (L 2) (C 276 (L 2) (C 318 (L 0) E)))))) (C 201 (L 0) (C 213 (L 0) (C 218 (L 2) E))))) E)))))) E))))))
lemma h7_53 : BoundedPred (fun p => grid3Get g7_53 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_53 (by decide +kernel)

def s7_54 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 237), (false, 60)] s7_base
def g7_54 : Grid3 := toGrid3 s7_54
open Cert Kids in
def c7_54 : Cert := (F (C 26 (R 0 0) (C 68 (R 0 1) (C 103 (R 0 2) (C 115 (R 0 3) (C 119 (R 0 4) E))))))
lemma h7_54 : BoundedPred (fun p => grid3Get g7_54 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 5) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_53 (cacheOk_cons_pred h7_52 (cacheOk_cons_pred h7_51 (cacheOk_cons_pred h7_50 (cacheOk_cons_pred h7_49 cacheOk_nil))))) c7_54 (by decide +kernel)

def s7_55 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 237), (false, 102)] s7_base
def g7_55 : Grid3 := toGrid3 s7_55
open Cert Kids in
def c7_55 : Cert := (F (C 26 (L 0) (C 61 (B (C 181 (B (C 125 (L 1) (C 138 (L 1) (C 222 (L 1) (C 319 (L 0) E))))) (C 187 (B (C 132 (L 1) (C 326 (B (C 125 (L 1) (C 270 (B (C 118 (L 0) (C 214 (L 0) (C 227 (L 0) (C 311 (L 0) E))))) (C 276 (B (C 125 (L 1) (C 221 (L 1) (C 226 (L 1) (C 317 (B (C 118 (L 0) (C 214 (L 0) (C 225 (L 1) (C 267 (L 0) E))))) E))))) (C 318 (B (C 118 (L 0) (C 263 (L 0) (C 275 (B (C 118 (L 0) (C 214 (L 0) (C 219 (L 0) (C 225 (L 1) (C 267 (L 0) E)))))) E)))) E))))) E))) (C 193 (B (C 132 (L 1) (C 138 (B (C 83 (L 0) (C 325 (B (C 76 (L 1) (C 269 (L 0) (C 275 (L 1) (C 317 (L 1) E))))) E))) (C 185 (F (C 27 (L 1) (C 69 (L 1) (C 111 (L 1) (C 117 (L 1) (C 168 (L 1) E)))))) (C 325 (B (C 125 (L 1) (C 184 (L 1) (C 269 (F (C 69 (L 0) (C 111 (L 0) (C 117 (L 0) (C 164 (L 0) (C 168 (L 0) E)))))) (C 275 (B (C 125 (L 1) (C 183 (L 1) (C 220 (L 0) (C 225 (L 1) (C 316 (L 0) E)))))) (C 317 (B (C 118 (L 0) (C 183 (L 1) (C 262 (L 0) (C 274 (L 0) E))))) E)))))) E))))) (C 229 (F (C 27 (L 0) (C 69 (L 1) (C 111 (F (C 164 (L 0) (C 168 (L 2) E))) (C 117 (L 2) (C 153 (L 1) (C 164 (L 0) (C 168 (L 2) E)))))))) (C 326 (F (C 27 (L 2) (C 69 (F (C 124 (L 0) (C 168 (F (C 176 (F (C 184 (L 0) (C 219 (L 2) E))) (C 218 (L 2) (C 224 (L 2) E)))) E))) (C 111 (FS (C 164 (L 0) (C 168 (FS (C 176 (B (C 192 (L 2) (C 222 (L 2) (C 270 (L 2) (C 276 (L 2) (C 318 (L 0) E)))))) (C 213 (L 0) (C 218 (F (C 177 (L 2) (C 262 (L 1) (C 268 (L 2) (C 273 (L 2) E))))) (C 224 (L 0) E))))) E))) (C 117 (F (C 27 (L 2) (C 153 (L 0) (C 168 (R 0 0) E)))) (C 153 (L 0) (C 164 (L 1) (C 168 (R 0 1) E)))))))) E)))))) (C 152 (B (C 181 (L 1) (C 229 (L 1) (C 326 (F (C 27 (L 0) (C 62 (L 0) (C 206 (L 1) (C 217 (L 0) E))))) E)))) (C 157 (F (C 26 (L 1) (C 68 (F (C 27 (L 1) (C 118 (B (C 181 (L 1) (C 187 (L 1) (C 193 (L 0) (C 229 (L 0) (C 326 (L 1) E)))))) (C 124 (L 1) (C 172 (L 1) (C 217 (L 1) E)))))) (C 165 (F (C 26 (L 1) (C 201 (L 1) (C 217 (L 1) E)))) (C 201 (L 1) (C 207 (L 1) (C 213 (L 1) (C 217 (B (C 181 (L 0) (C 187 (B (C 132 (L 0) (C 326 (L 0) E))) (C 193 (L 1) (C 229 (L 0) (C 326 (L 0) E)))))) E)))))))) (C 168 (B (C 181 (F (C 33 (L 1) (C 201 (L 0) (C 206 (L 1) (C 218 (L 0) E))))) (C 187 (B (C 132 (B (C 82 (L 0) (C 319 (L 0) E))) (C 326 (L 0) E))) (C 193 (F (C 33 (L 1) (C 176 (L 2) (C 206 (L 1) (C 218 (L 1) (C 224 (L 1) E)))))) (C 229 (L 2) (C 326 (B (C 192 (L 1) (C 222 (L 2) (C 270 (L 0) (C 276 (L 2) (C 318 (L 0) E)))))) E)))))) E))))))
lemma h7_55 : BoundedPred (fun p => grid3Get g7_55 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_55 (by decide +kernel)

def s7_56 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 237), (false, 108)] s7_base
def g7_56 : Grid3 := toGrid3 s7_56
open Cert Kids in
def c7_56 : Cert := (F (C 25 (F (C 33 (L 0) (C 68 (F (C 34 (L 0) (C 76 (L 1) (C 118 (L 0) (C 124 (L 2) (C 130 (L 0) (C 153 (L 0) (C 175 (L 0) E)))))))) (C 81 (L 0) (C 152 (L 1) (C 175 (L 2) E)))))) (C 67 (F (C 26 (B (C 181 (L 0) (C 187 (L 0) (C 193 (L 1) (C 229 (L 0) (C 326 (L 2) E)))))) (C 117 (F (C 27 (L 1) (C 153 (L 0) (C 168 (F (C 34 (L 0) (C 176 (F (C 184 (L 1) (C 219 (F (C 185 (L 1) (C 227 (L 0) (C 269 (L 0) (C 275 (L 2) E))))) E))) (C 218 (F (C 34 (L 0) (C 177 (L 2) (C 268 (L 1) (C 273 (L 0) E))))) (C 224 (L 0) E))))) E)))) (C 123 (L 2) (C 152 (L 1) (C 168 (F (C 33 (L 0) (C 130 (L 0) (C 176 (L 2) (C 201 (L 1) (C 218 (F (C 33 (L 0) (C 130 (L 1) (C 177 (L 2) (C 268 (L 1) (C 273 (L 1) E)))))) (C 224 (L 1) E))))))) E)))))) (C 151 (F (C 26 (L 0) (C 68 (B (C 181 (L 1) (C 187 (L 1) (C 229 (L 1) (C 326 (L 1) E))))) (C 159 (L 1) (C 201 (L 1) (C 207 (L 1) (C 213 (L 1) (C 217 (F (C 33 (L 1) (C 225 (L 2) (C 256 (L 1) (C 262 (L 1) (C 267 (L 1) (C 273 (L 1) E))))))) E)))))))) (C 164 (F (C 25 (F (C 33 (L 0) (C 75 (L 1) (C 81 (L 2) (C 201 (L 1) (C 224 (L 1) E)))))) (C 200 (L 1) (C 217 (F (C 32 (L 0) (C 225 (L 2) (C 249 (L 1) (C 267 (F (C 32 (L 0) (C 226 (L 2) (C 298 (L 1) (C 317 (L 1) (C 322 (L 1) E)))))) (C 273 (L 0) E)))))) E)))) (C 168 (B (C 181 (B (C 138 (FS (C 32 (L 0) (C 200 (L 0) (C 213 (L 0) (C 218 (L 2) E))))) (C 144 (L 0) (C 222 (L 2) (C 319 (L 0) E))))) (C 187 (B (C 132 (R 0 0) (C 144 (F (C 32 (L 0) (C 176 (L 1) (C 213 (L 1) (C 218 (L 1) (C 224 (L 0) E)))))) (C 326 (L 0) E)))) (C 193 (B (C 132 (L 0) (C 138 (F (C 32 (L 0) (C 176 (L 1) (C 213 (L 1) (C 218 (L 1) (C 224 (L 0) E)))))) (C 185 (L 1) (C 325 (L 1) E))))) (C 229 (L 2) (C 326 (L 0) E)))))) E))))))
lemma h7_56 : BoundedPred (fun p => grid3Get g7_56 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_56 (by decide +kernel)

def s7_57 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 237), (false, 119)] s7_base
def g7_57 : Grid3 := toGrid3 s7_57
open Cert Kids in
def c7_57 : Cert := (B (C 181 (B (C 138 (BS (C 82 (B (C 46 (L 0) (C 319 (F (C 151 (L 0) (C 157 (L 0) (C 169 (L 0) E)))) E))) (C 95 (L 0) (C 130 (L 0) (C 319 (B (C 129 (L 1) (C 263 (L 0) (C 269 (L 0) (C 311 (L 0) E))))) E))))) (C 144 (B (C 89 (L 0) (C 136 (L 1) (C 318 (L 2) E)))) (C 222 (L 2) (C 319 (F (C 127 (F (C 135 (F (C 143 (L 0) (C 151 (F (C 159 (L 0) (C 201 (L 0) (C 206 (L 1) E)))) (C 157 (L 0) E)))) (C 151 (L 0) (C 157 (L 0) (C 170 (L 2) E))))) (C 151 (L 0) (C 157 (L 0) (C 169 (L 2) E))))) E))))) (C 187 (B (C 132 (R 0 0) (C 144 (B (C 83 (L 0) (C 88 (BS (C 34 (L 0) (C 325 (B (C 269 (L 0) (C 275 (L 0) (C 317 (L 0) E)))) E))) (C 136 (L 1) (C 325 (FS (C 127 (L 0) (C 157 (L 0) (C 169 (L 0) (C 175 (L 0) E))))) E))))) (C 326 (F (C 127 (F (C 135 (L 2) (C 151 (L 0) (C 157 (L 0) (C 170 (L 2) E))))) (C 151 (L 0) (C 157 (L 0) (C 169 (B (C 143 (L 1) (C 270 (L 2) (C 276 (L 2) (C 318 (L 0) E))))) (C 175 (L 0) E)))))) E)))) (C 193 (B (C 132 (L 0) (C 138 (B (C 83 (L 0) (C 88 (R 0 1) (C 130 (L 0) (C 325 (R 0 2) E))))) (C 143 (L 1) (C 185 (L 1) (C 325 (L 2) E)))))) (C 229 (B (C 174 (L 1) (C 193 (B (C 137 (L 1) (C 143 (L 1) (C 185 (L 2) (C 318 (L 0) E))))) (C 319 (B (C 167 (L 1) (C 192 (L 0) (C 263 (B (C 160 (L 1) (C 192 (L 0) (C 207 (L 0) (C 220 (L 0) (C 304 (L 0) E)))))) (C 269 (L 0) (C 311 (L 0) E)))))) E)))) (C 326 (F (C 127 (F (C 135 (F (C 143 (L 0) (C 151 (F (C 159 (L 1) (C 201 (L 0) (C 206 (L 1) E)))) (C 157 (F (C 165 (L 0) (C 200 (L 1) (C 213 (L 0) E)))) (C 189 (L 0) E))))) (C 151 (F (C 159 (L 0) (C 201 (L 0) (C 206 (L 1) (C 219 (L 0) E))))) (C 157 (L 0) (C 170 (L 2) (C 182 (F (C 142 (L 2) (C 190 (L 0) (C 200 (L 0) (C 206 (L 0) (C 219 (L 2) E)))))) E)))))) (C 151 (L 0) (C 157 (L 0) (C 169 (F (C 128 (L 2) (C 200 (L 0) (C 206 (L 0) (C 219 (L 0) (C 224 (L 2) E)))))) (C 175 (F (C 134 (B (C 192 (L 2) (C 222 (L 2) (C 270 (L 2) (C 276 (L 2) (C 318 (L 0) E)))))) (C 200 (L 0) (C 206 (L 0) (C 218 (L 2) E))))) E)))))) E))))))
lemma h7_57 : BoundedPred (fun p => grid3Get g7_57 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_57 (by decide +kernel)

def s7_58 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 237)] s7_base
def g7_58 : Grid3 := toGrid3 s7_58
open Cert Kids in
def c7_58 : Cert := (F (C 25 (R 0 0) (C 60 (R 0 1) (C 102 (R 0 2) (C 108 (R 0 3) (C 119 (R 0 4) E))))))
lemma h7_58 : BoundedPred (fun p => grid3Get g7_58 p = true) 11 :=
  chunk_sound (n := 7) (B := 11) (len := 5) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_57 (cacheOk_cons_pred h7_56 (cacheOk_cons_pred h7_55 (cacheOk_cons_pred h7_54 (cacheOk_cons_pred h7_48 cacheOk_nil))))) c7_58 (by decide +kernel)

def s7_59 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 242), (true, 192)] s7_base
def g7_59 : Grid3 := toGrid3 s7_59
open Cert Kids in
def c7_59 : Cert := (B (C 139 (B (C 83 (B (C 27 (L 0) (C 40 (L 2) (C 124 (L 2) (C 317 (L 0) E))))) (C 89 (B (C 34 (L 1) (C 39 (L 2) (C 130 (L 1) (C 324 (F (C 25 (L 1) (C 60 (L 1) (C 102 (L 1) (C 108 (L 1) (C 119 (L 1) E)))))) E))))) (C 131 (L 1) (C 324 (F (C 25 (L 2) (C 60 (F (C 26 (L 2) (C 68 (L 1) (C 103 (L 1) (C 115 (L 1) (C 119 (L 1) E)))))) (C 102 (L 1) (C 108 (L 1) (C 119 (L 1) E)))))) E))))) (C 142 (L 1) (C 331 (F (C 25 (F (C 33 (L 2) (C 61 (F (C 34 (L 2) (C 69 (F (C 124 (L 1) (C 126 (L 2) E))) (C 104 (L 1) (C 117 (L 1) (C 126 (L 2) E)))))) (C 81 (L 2) (C 103 (L 2) (C 126 (L 2) E)))))) (C 60 (B (C 132 (L 1) (C 141 (L 1) (C 275 (B (C 125 (L 0) (C 141 (L 1) (C 219 (L 0) (C 232 (F (C 26 (L 0) (C 68 (F (C 27 (L 0) (C 104 (L 1) (C 119 (L 0) E)))) (C 103 (L 1) (C 115 (L 1) (C 119 (L 0) E)))))) (C 316 (L 0) E)))))) (C 281 (F (C 26 (F (C 34 (L 2) (C 69 (L 0) (C 82 (L 2) (C 104 (L 1) (C 126 (L 0) E)))))) (C 68 (F (C 27 (L 1) (C 104 (L 1) (C 119 (L 1) E)))) (C 103 (F (C 27 (L 1) (C 69 (L 1) (C 111 (L 1) (C 168 (L 1) E))))) (C 115 (L 1) (C 119 (L 1) E)))))) (C 323 (B (C 125 (L 0) (C 140 (L 2) (C 268 (L 0) (C 280 (F (C 26 (L 2) (C 68 (L 0) (C 103 (L 0) (C 115 (L 1) (C 119 (L 0) E)))))) (C 315 (L 0) E)))))) E)))))) (C 102 (F (C 26 (B (C 132 (L 0) (C 275 (L 0) (C 281 (L 1) (C 323 (L 2) E))))) (C 61 (B (C 132 (L 1) (C 275 (B (C 125 (L 1) (C 219 (L 0) (C 232 (L 1) (C 316 (L 2) E))))) (C 281 (F (C 27 (L 1) (C 69 (L 1) (C 111 (L 1) (C 117 (L 1) (C 168 (L 1) E)))))) (C 323 (B (C 125 (L 1) (C 268 (L 0) (C 280 (L 1) (C 315 (L 0) E))))) E))))) (C 168 (L 1) E)))) (C 108 (F (C 25 (F (C 33 (L 2) (C 68 (F (C 34 (L 1) (C 76 (L 1) (C 118 (L 1) (C 124 (L 1) (C 130 (L 1) (C 175 (L 0) E))))))) (C 81 (L 2) (C 175 (L 0) E))))) (C 67 (B (C 132 (L 1) (C 275 (B (C 125 (L 2) (C 219 (L 0) (C 232 (L 1) (C 316 (L 0) E))))) (C 281 (L 1) (C 323 (L 1) E))))) (C 168 (L 1) E)))) (C 119 (L 1) E)))))) E))))
lemma h7_59 : BoundedPred (fun p => grid3Get g7_59 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_59 (by decide +kernel)

def s7_60 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 242), (true, 332), (false, 25)] s7_base
def g7_60 : Grid3 := toGrid3 s7_60
open Cert Kids in
def c7_60 : Cert := (F (C 33 (L 0) (C 61 (F (C 34 (L 1) (C 69 (F (C 124 (FS (C 132 (L 2) (C 174 (L 0) (C 175 (L 1) E)))) (C 126 (F (C 134 (L 1) (C 173 (L 1) (C 176 (L 0) (C 182 (L 2) E))))) E))) (C 104 (F (C 160 (L 0) (C 166 (L 0) (C 175 (L 1) E)))) (C 117 (F (C 34 (L 2) (C 76 (R 0 0) (C 153 (L 0) (C 173 (L 1) (C 175 (L 1) E)))))) (C 126 (F (C 134 (L 0) (C 153 (L 1) (C 166 (L 1) (C 176 (L 0) (C 182 (L 2) E)))))) E)))))) (C 81 (L 0) (C 103 (F (C 34 (L 2) (C 62 (F (C 118 (F (C 173 (L 1) (C 175 (L 1) E))) (C 166 (L 1) (C 175 (L 1) E)))) (C 153 (L 0) (C 159 (L 1) (C 175 (L 1) E)))))) (C 126 (F (C 134 (L 0) (C 152 (L 0) (C 176 (L 0) (C 182 (L 2) E))))) E))))))
lemma h7_60 : BoundedPred (fun p => grid3Get g7_60 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_60 (by decide +kernel)

def s7_61 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 242), (true, 332), (false, 60)] s7_base
def g7_61 : Grid3 := toGrid3 s7_61
open Cert Kids in
def c7_61 : Cert := (F (C 26 (F (C 34 (L 1) (C 69 (F (C 125 (F (C 175 (L 1) E)) (C 126 (FS (C 134 (L 0) (C 174 (L 1) (C 176 (L 0) (C 182 (L 2) E))))) E))) (C 82 (L 0) (C 104 (F (C 160 (L 0) (C 175 (L 1) E))) (C 126 (F (C 134 (L 0) (C 153 (L 1) (C 176 (L 0) (C 182 (L 2) E))))) E)))))) (C 68 (F (C 27 (F (C 83 (L 1) (C 126 (R 0 0) E))) (C 104 (F (C 160 (B (C 276 (L 2) (C 282 (L 1) (C 324 (L 0) E)))) (C 168 (F (C 176 (F (C 184 (L 0) (C 219 (L 0) (C 231 (L 0) E)))) (C 218 (L 0) (C 224 (F (C 183 (L 2) (C 267 (L 2) (C 280 (L 2) E)))) E)))) E))) (C 119 (F (C 34 (L 1) (C 127 (F (C 135 (L 0) (C 153 (L 0) (C 170 (L 0) (C 182 (L 2) E))))) (C 153 (L 0) (C 169 (F (C 34 (L 1) (C 128 (L 0) (C 219 (L 1) (C 224 (L 2) E))))) (C 175 (F (C 134 (L 2) (C 218 (L 1) (C 231 (L 2) E)))) E)))))) E)))) (C 103 (B (C 181 (L 1) (C 191 (B (C 132 (L 1) (C 281 (L 2) (C 323 (L 1) E)))) (C 276 (B (C 174 (L 1) (C 191 (L 2) (C 220 (L 0) (C 233 (B (C 174 (L 1) (C 177 (L 1) (C 190 (L 2) (C 225 (BS (C 174 (L 1) (C 189 (L 2) (C 315 (L 1) E)))) (C 316 (B (C 167 (L 1) (C 189 (L 2) (C 224 (L 0) (C 266 (L 1) E))))) E)))))) (C 317 (F (C 69 (L 2) (C 111 (L 0) (C 153 (L 0) (C 159 (L 2) (C 164 (L 2) (C 168 (L 0) E))))))) E)))))) (C 282 (F (C 27 (L 1) (C 69 (F (C 125 (L 1) (C 168 (L 1) E))) (C 111 (F (C 164 (L 1) (C 168 (L 0) E))) (C 153 (L 0) (C 159 (L 1) (C 164 (L 1) (C 168 (L 1) E)))))))) (C 324 (B (C 174 (L 1) (C 190 (L 1) (C 269 (L 0) (C 281 (B (C 174 (L 1) (C 189 (L 2) (C 220 (L 0) (C 225 (R 0 1) (C 231 (L 0) (C 273 (L 1) (C 315 (L 1) E)))))))) (C 316 (L 0) E)))))) E)))))) (C 115 (B (C 181 (L 1) (C 191 (L 1) (C 276 (F (C 26 (F (C 76 (L 0) (C 153 (L 0) (C 175 (L 2) E)))) (C 123 (L 0) (C 152 (L 2) (C 165 (L 1) (C 168 (L 0) E)))))) (C 282 (F (C 26 (F (C 34 (L 2) (C 76 (L 1) (C 82 (L 0) (C 130 (L 0) (C 153 (L 1) (C 175 (L 1) E))))))) (C 123 (F (C 33 (L 2) (C 152 (L 2) (C 175 (L 1) E)))) (C 152 (F (C 27 (L 1) (C 160 (L 1) (C 217 (L 1) E)))) (C 165 (L 1) (C 168 (L 1) E)))))) (C 324 (F (C 26 (L 2) (C 123 (L 0) (C 152 (F (C 27 (L 0) (C 160 (L 0) (C 217 (L 1) E)))) (C 165 (L 1) (C 168 (L 0) E)))))) E)))))) (C 119 (B (C 181 (L 2) (C 191 (L 1) (C 276 (F (C 127 (L 0) (C 152 (L 0) (C 164 (L 1) (C 169 (L 1) (C 175 (L 2) E)))))) (C 282 (F (C 33 (L 2) (C 127 (L 0) (C 152 (L 1) (C 164 (L 1) (C 169 (L 1) (C 175 (L 1) E))))))) (C 324 (F (C 127 (L 0) (C 152 (L 0) (C 164 (L 0) (C 169 (L 0) (C 175 (L 0) E)))))) E)))))) E))))))
lemma h7_61 : BoundedPred (fun p => grid3Get g7_61 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_61 (by decide +kernel)

def s7_62 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 242), (true, 332), (false, 102)] s7_base
def g7_62 : Grid3 := toGrid3 s7_62
open Cert Kids in
def c7_62 : Cert := (F (C 26 (F (C 34 (L 2) (C 62 (F (C 118 (F (C 174 (L 0) (C 175 (L 1) E))) (C 131 (L 0) (C 175 (L 1) E)))) (C 82 (L 0) (C 153 (L 0) (C 175 (L 1) E)))))) (C 61 (B (C 181 (L 1) (C 191 (F (C 27 (L 1) (C 69 (L 1) (C 111 (L 1) (C 117 (L 1) (C 168 (L 1) E)))))) (C 276 (B (C 174 (L 1) (C 191 (B (C 125 (L 1) (C 232 (L 1) (C 316 (L 2) E)))) (C 220 (L 0) (C 233 (B (C 174 (L 0) (C 177 (L 1) (C 190 (L 1) (C 225 (BS (C 174 (L 0) (C 189 (L 1) (C 315 (L 0) E)))) (C 316 (L 0) E)))))) (C 317 (F (C 69 (L 2) (C 111 (L 0) (C 117 (L 0) (C 153 (L 0) (C 164 (L 2) (C 168 (L 0) E))))))) E)))))) (C 282 (B (C 181 (L 1) (C 190 (L 1) (C 227 (B (C 174 (L 0) (C 177 (L 1) (C 190 (L 2) (C 219 (L 0) (C 316 (L 0) E)))))) (C 232 (B (C 181 (L 1) (C 189 (L 2) (C 322 (R 0 0) E)))) (C 323 (F (C 27 (L 2) (C 69 (L 0) (C 111 (L 0) (C 117 (F (C 27 (L 2) (C 153 (L 0) (C 168 (L 0) E)))) (C 153 (L 0) (C 164 (L 1) (C 168 (L 0) E)))))))) E)))))) (C 324 (B (C 174 (L 1) (C 190 (L 1) (C 269 (L 0) (C 281 (F (C 27 (L 0) (C 69 (F (C 124 (L 0) (C 168 (L 0) E))) (C 111 (F (C 164 (L 1) (C 168 (L 0) E))) (C 117 (R 8 0) (C 153 (L 0) (C 164 (L 1) (C 168 (L 0) E)))))))) (C 316 (L 0) E)))))) E)))))) (C 152 (F (C 27 (L 1) (C 62 (B (C 181 (L 0) (C 276 (L 1) (C 282 (L 1) (C 324 (B (C 174 (L 1) (C 269 (L 0) (C 281 (L 1) (C 316 (L 0) E))))) E))))) (C 206 (L 1) (C 217 (L 2) E))))) (C 157 (B (C 181 (L 1) (C 276 (L 1) (C 282 (L 1) (C 324 (B (C 174 (L 1) (C 269 (L 0) (C 281 (L 1) (C 316 (L 0) E))))) E))))) (C 168 (F (C 33 (L 1) (C 176 (L 0) (C 206 (L 1) (C 218 (L 1) (C 224 (L 2) E)))))) E))))))
lemma h7_62 : BoundedPred (fun p => grid3Get g7_62 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_62 (by decide +kernel)

def s7_63 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 242), (true, 332), (false, 108)] s7_base
def g7_63 : Grid3 := toGrid3 s7_63
open Cert Kids in
def c7_63 : Cert := (F (C 25 (F (C 33 (L 0) (C 68 (B (C 181 (L 0) (C 191 (L 1) (C 276 (FS (C 76 (L 0) (C 118 (L 0) (C 124 (L 0) (C 153 (L 0) (C 175 (L 2) E)))))) (C 282 (B (C 181 (L 0) (C 190 (L 1) (C 227 (L 0) (C 232 (B (C 181 (L 0) (C 189 (L 1) (C 322 (L 0) E)))) (C 323 (L 0) E)))))) (C 324 (B (C 174 (L 0) (C 190 (L 1) (C 281 (L 0) E)))) E)))))) (C 81 (L 0) (C 152 (F (C 34 (L 0) (C 69 (L 1) (C 160 (L 0) (C 224 (L 0) E))))) (C 175 (L 1) E)))))) (C 67 (B (C 181 (L 1) (C 191 (L 1) (C 276 (F (C 26 (R 0 0) (C 117 (F (C 27 (L 0) (C 153 (L 2) (C 168 (F (C 176 (L 0) (C 218 (L 2) (C 224 (L 2) E)))) E)))) (C 123 (L 0) (C 152 (L 2) (C 168 (L 0) E)))))) (C 282 (B (C 181 (L 1) (C 190 (L 1) (C 227 (B (C 174 (L 2) (C 177 (L 1) (C 190 (L 2) (C 219 (L 0) (C 316 (L 2) E)))))) (C 232 (B (C 181 (B (C 125 (L 2) (C 131 (L 1) (C 173 (L 0) (C 315 (L 0) E))))) (C 189 (L 1) (C 322 (B (C 174 (L 2) (C 266 (L 2) E))) E)))) (C 323 (F (C 26 (L 2) (C 117 (F (C 27 (L 2) (C 153 (L 0) (C 168 (L 0) E)))) (C 123 (L 0) (C 152 (F (C 27 (L 2) (C 118 (L 0) (C 160 (L 0) (C 217 (L 0) E))))) (C 168 (L 0) E)))))) E)))))) (C 324 (B (C 174 (L 2) (C 190 (L 1) (C 269 (L 0) (C 281 (F (C 26 (L 0) (C 117 (F (C 27 (L 0) (C 153 (L 1) (C 168 (L 0) E)))) (C 123 (L 0) (C 152 (L 1) (C 168 (L 0) E)))))) (C 316 (L 0) E)))))) E)))))) (C 151 (B (C 181 (L 1) (C 276 (B (C 174 (L 1) (C 220 (L 2) (C 233 (L 1) (C 317 (L 2) E))))) (C 282 (F (C 26 (L 1) (C 68 (F (C 27 (L 1) (C 118 (L 1) (C 124 (F (C 34 (L 0) (C 160 (L 1) (C 180 (L 0) (C 224 (L 2) E))))) (C 160 (L 1) (C 217 (L 1) E)))))) (C 159 (L 1) (C 213 (L 1) (C 217 (L 1) E)))))) (C 324 (B (C 174 (L 1) (C 269 (L 0) (C 281 (B (C 174 (L 1) (C 220 (L 2) (C 225 (L 1) (C 231 (L 2) (C 273 (L 1) (C 315 (L 1) E))))))) (C 316 (L 2) E))))) E))))) (C 164 (L 1) (C 168 (F (C 32 (L 1) (C 176 (L 0) (C 213 (L 1) (C 218 (L 1) (C 224 (L 2) E)))))) E))))))
lemma h7_63 : BoundedPred (fun p => grid3Get g7_63 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_63 (by decide +kernel)

def s7_64 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 242), (true, 332), (false, 119)] s7_base
def g7_64 : Grid3 := toGrid3 s7_64
open Cert Kids in
def c7_64 : Cert := (B (C 181 (L 2) (C 191 (L 1) (C 276 (F (C 127 (L 0) (C 151 (L 0) (C 157 (L 1) (C 169 (L 2) (C 175 (L 2) E)))))) (C 282 (B (C 181 (L 2) (C 190 (L 1) (C 227 (L 0) (C 232 (L 2) (C 323 (L 0) E)))))) (C 324 (F (C 127 (L 0) (C 151 (L 0) (C 157 (L 0) (C 169 (L 0) (C 175 (L 0) E)))))) E))))))
lemma h7_64 : BoundedPred (fun p => grid3Get g7_64 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_64 (by decide +kernel)

def s7_65 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 242), (true, 332)] s7_base
def g7_65 : Grid3 := toGrid3 s7_65
open Cert Kids in
def c7_65 : Cert := (F (C 25 (R 0 0) (C 60 (R 0 1) (C 102 (R 0 2) (C 108 (R 0 3) (C 119 (R 0 4) E))))))
lemma h7_65 : BoundedPred (fun p => grid3Get g7_65 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 5) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_64 (cacheOk_cons_pred h7_63 (cacheOk_cons_pred h7_62 (cacheOk_cons_pred h7_61 (cacheOk_cons_pred h7_60 cacheOk_nil))))) c7_65 (by decide +kernel)

def s7_66 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 242)] s7_base
def g7_66 : Grid3 := toGrid3 s7_66
open Cert Kids in
def c7_66 : Cert := (B (C 188 (R 9 0) (C 192 (R 0 1) (C 332 (R 0 2) E))))
lemma h7_66 : BoundedPred (fun p => grid3Get g7_66 p = true) 11 :=
  chunk_sound (n := 7) (B := 11) (len := 3) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_65 (cacheOk_cons_pred h7_59 (cacheOk_cons_pred h7_24 cacheOk_nil))) c7_66 (by decide +kernel)

def s7_67 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 333), (false, 25)] s7_base
def g7_67 : Grid3 := toGrid3 s7_67
open Cert Kids in
def c7_67 : Cert := (F (C 33 (L 0) (C 61 (R 0 0) (C 81 (L 0) (C 103 (R 0 1) (C 126 (R 0 2) E))))))
lemma h7_67 : BoundedPred (fun p => grid3Get g7_67 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 3) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_9 (cacheOk_cons_pred h7_7 (cacheOk_cons_pred h7_6 cacheOk_nil))) c7_67 (by decide +kernel)

def s7_68 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 333), (false, 60), (false, 26)] s7_base
def g7_68 : Grid3 := toGrid3 s7_68
open Cert Kids in
def c7_68 : Cert := (F (C 34 (L 0) (C 69 (F (C 125 (F (C 175 (B (C 230 (L 0) (C 241 (L 1) (C 277 (L 0) (C 283 (F (C 183 (L 1) (C 225 (L 2) (C 231 (L 2) E)))) (C 325 (L 2) E)))))) E)) (C 126 (F (C 134 (B (C 230 (L 0) (C 241 (L 1) (C 277 (L 0) (C 283 (L 0) (C 325 (L 0) E)))))) (C 174 (L 0) (C 176 (F (C 135 (L 0) (C 223 (L 0) (C 226 (L 1) (C 231 (L 2) E))))) (C 182 (F (C 141 (F (C 191 (L 0) (C 223 (L 0) (C 226 (L 1) E)))) (C 223 (L 0) (C 225 (L 2) (C 238 (L 0) E))))) E))))) E))) (C 82 (L 0) (C 104 (F (C 160 (L 0) (C 175 (F (C 183 (L 0) (C 209 (L 0) (C 225 (L 1) (C 231 (L 2) E))))) E))) (C 126 (F (C 134 (F (C 142 (L 0) (C 153 (L 0) (C 177 (L 0) (C 189 (L 0) E))))) (C 153 (L 0) (C 176 (F (C 135 (L 0) (C 202 (L 0) (C 226 (L 1) (C 231 (L 2) E))))) (C 182 (F (C 141 (L 0) (C 202 (L 0) (C 225 (L 2) (C 238 (L 0) E))))) E))))) E))))))
lemma h7_68 : BoundedPred (fun p => grid3Get g7_68 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_68 (by decide +kernel)

def s7_69 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 333), (false, 60), (false, 68)] s7_base
def g7_69 : Grid3 := toGrid3 s7_69
open Cert Kids in
def c7_69 : Cert := (F (C 27 (F (C 83 (L 0) (C 126 (F (C 134 (F (C 142 (L 0) (C 177 (L 1) (C 189 (L 0) E)))) (C 176 (L 1) (C 182 (B (C 230 (L 0) (C 241 (L 2) (C 277 (L 2) (C 283 (L 1) (C 325 (L 2) E)))))) E)))) E))) (C 104 (F (C 160 (F (C 216 (L 0) (C 217 (B (C 230 (L 0) (C 241 (L 2) (C 277 (L 2) (C 283 (F (C 225 (L 2) (C 267 (L 0) (C 273 (L 2) E)))) (C 325 (L 0) E)))))) E))) (C 168 (FS (C 176 (B (C 230 (L 1) (C 241 (L 0) (C 277 (B (C 223 (L 0) (C 241 (L 0) (C 318 (L 0) E)))) (C 283 (L 0) (C 325 (L 0) E)))))) (C 209 (L 0) (C 218 (B (C 230 (L 0) (C 241 (L 1) (C 277 (L 2) (C 283 (L 0) (C 325 (L 1) E)))))) (C 224 (F (C 183 (F (C 191 (L 2) (C 233 (L 2) (C 239 (L 0) (C 268 (L 2) E))))) (C 267 (F (C 184 (L 2) (C 275 (L 2) (C 317 (L 1) (C 323 (L 1) E))))) (C 280 (L 2) E)))) E))))) E))) (C 119 (F (C 34 (L 1) (C 127 (F (C 135 (F (C 143 (L 0) (C 153 (L 0) (C 171 (L 0) (C 189 (L 0) E))))) (C 153 (L 0) (C 170 (F (C 136 (L 0) (C 178 (L 0) (C 202 (L 0) (C 220 (L 1) (C 226 (L 1) (C 231 (L 1) E))))))) (C 182 (F (C 142 (F (C 192 (L 0) (C 202 (L 0) (C 220 (L 0) E)))) (C 190 (F (C 202 (L 0) (C 219 (L 0) E))) (C 202 (L 0) (C 219 (L 1) (C 232 (L 2) (C 238 (L 0) E))))))) E))))) (C 153 (R 0 0) (C 169 (F (C 34 (L 1) (C 128 (B (C 230 (L 1) (C 241 (L 0) (C 277 (B (C 223 (L 0) (C 241 (L 0) (C 318 (L 0) E)))) (C 283 (L 0) (C 325 (L 0) E)))))) (C 202 (L 0) (C 219 (L 1) (C 224 (B (C 241 (L 2) (C 277 (L 2) (C 283 (L 2) (C 325 (L 1) E))))) E)))))) (C 175 (F (C 134 (B (C 230 (L 1) (C 241 (L 1) (C 277 (B (C 223 (L 0) (C 241 (L 2) (C 318 (L 0) E)))) (C 283 (B (C 230 (L 1) (C 240 (L 0) (C 324 (L 0) E)))) (C 325 (L 0) E)))))) (C 202 (L 0) (C 218 (B (C 230 (L 2) (C 241 (L 2) (C 277 (L 2) (C 283 (L 0) (C 325 (L 1) E)))))) (C 231 (F (C 141 (L 2) (C 267 (L 2) E))) E))))) E)))))) E))))
lemma h7_69 : BoundedPred (fun p => grid3Get g7_69 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_69 (by decide +kernel)

def s7_70 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 333), (false, 60), (false, 103)] s7_base
def g7_70 : Grid3 := toGrid3 s7_70
open Cert Kids in
def c7_70 : Cert := (B (C 230 (F (C 27 (L 0) (C 69 (L 1) (C 111 (F (C 164 (L 1) (C 168 (B (C 180 (L 0) (C 192 (L 2) (C 222 (L 2) (C 270 (L 1) (C 318 (L 0) E)))))) E))) (C 153 (L 0) (C 159 (L 1) (C 164 (L 1) (C 168 (L 2) E)))))))) (C 241 (B (C 181 (L 1) (C 185 (F (C 27 (L 1) (C 69 (L 1) (C 111 (L 1) (C 168 (L 1) E))))) (C 191 (B (C 132 (L 1) (C 281 (L 2) (C 323 (L 1) E)))) (C 282 (F (C 27 (L 1) (C 69 (F (C 125 (L 1) (C 168 (L 1) E))) (C 111 (F (C 164 (L 1) (C 168 (L 0) E))) (C 153 (L 1) (C 159 (L 1) (C 164 (L 1) (C 168 (L 1) E)))))))) (C 324 (B (C 174 (L 1) (C 190 (L 1) (C 268 (L 0) (C 281 (B (C 174 (L 1) (C 189 (L 2) (C 219 (L 0) (C 225 (BS (C 174 (L 1) (C 189 (L 2) (C 315 (L 1) E)))) (C 231 (L 0) (C 273 (L 1) (C 315 (L 1) E)))))))) (C 316 (L 0) E)))))) E)))))) (C 277 (B (C 223 (B (C 167 (L 1) (C 173 (L 1) (C 192 (L 2) (C 215 (L 0) (C 311 (L 0) E)))))) (C 241 (F (C 27 (L 0) (C 69 (F (C 125 (L 0) (C 168 (FS (C 176 (L 0) (C 218 (L 2) (C 224 (L 2) E)))) E))) (C 111 (F (C 164 (L 1) (C 168 (R 0 1) E))) (C 153 (L 2) (C 159 (L 2) (C 164 (L 1) (C 168 (L 0) E)))))))) (C 318 (B (C 216 (L 0) (C 240 (B (C 167 (L 1) (C 184 (L 2) (C 190 (L 2) (C 232 (B (C 167 (L 1) (C 177 (L 1) (C 189 (L 2) (C 224 (L 0) (C 266 (L 1) E)))))) (C 267 (L 0) E)))))) (C 262 (BS (C 209 (L 0) (C 240 (F (C 111 (F (C 168 (F (C 176 (L 1) (C 218 (L 0) (C 224 (L 0) E)))) E)) (C 153 (L 0) (C 159 (L 0) (C 168 (L 0) E))))) E))) (C 268 (L 0) E))))) E)))) (C 283 (B (C 230 (B (C 174 (L 1) (C 180 (L 1) (C 191 (L 2) (C 222 (L 0) (C 317 (L 0) E)))))) (C 240 (B (C 181 (L 1) (C 184 (L 1) (C 190 (L 2) (C 232 (B (C 181 (L 1) (C 189 (L 2) (C 322 (L 1) E)))) (C 323 (B (C 174 (L 1) (C 189 (L 2) (C 231 (L 0) (C 267 (L 0) (C 273 (L 1) (C 315 (L 1) E))))))) E)))))) (C 324 (B (C 223 (L 0) (C 239 (B (C 174 (L 1) (C 183 (L 1) (C 189 (L 2) (C 231 (L 0) (C 273 (L 1) (C 315 (L 1) E))))))) (C 268 (L 0) (C 274 (BS (C 223 (L 0) (C 238 (L 0) (C 315 (L 1) E)))) (C 316 (FS (C 69 (L 2) (C 111 (L 0) (C 153 (L 0) (C 159 (L 0) (C 164 (L 0) (C 168 (L 0) E))))))) E)))))) E)))) (C 325 (B (C 223 (L 0) (C 240 (B (C 174 (L 1) (C 184 (L 1) (C 190 (L 1) (C 281 (B (C 174 (L 1) (C 177 (L 1) (C 189 (L 2) (C 225 (R 0 0) (C 231 (L 0) (C 273 (L 1) (C 315 (L 1) E)))))))) (C 316 (L 0) E)))))) (C 270 (B (C 216 (L 0) (C 220 (L 0) (C 240 (B (C 167 (L 1) (C 171 (L 2) (C 184 (L 2) (C 190 (L 2) (C 232 (L 0) E)))))) (C 262 (R 0 2) E))))) (C 282 (B (C 223 (L 0) (C 226 (F (C 27 (L 0) (C 69 (L 1) (C 111 (L 0) (C 153 (L 1) (C 159 (L 1) (C 164 (L 1) (C 168 (L 2) E)))))))) (C 239 (F (C 27 (L 1) (C 69 (L 1) (C 111 (L 0) (C 153 (L 2) (C 159 (L 1) (C 164 (L 1) (C 168 (L 1) E)))))))) (C 274 (R 0 3) (C 316 (R 0 4) E)))))) (C 317 (B (C 216 (L 0) (C 239 (L 0) (C 263 (L 0) (C 281 (F (C 69 (L 2) (C 111 (L 0) (C 153 (L 0) (C 159 (F (C 69 (L 0) (C 202 (L 0) (C 213 (L 0) (C 217 (L 1) E))))) (C 164 (L 0) (C 168 (L 0) E))))))) E))))) E)))))) E))))))
lemma h7_70 : BoundedPred (fun p => grid3Get g7_70 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_70 (by decide +kernel)

def s7_71 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 333), (false, 60), (false, 115)] s7_base
def g7_71 : Grid3 := toGrid3 s7_71
open Cert Kids in
def c7_71 : Cert := (F (C 26 (F (C 34 (L 0) (C 76 (F (C 130 (L 0) (C 175 (B (C 230 (L 0) (C 241 (L 1) (C 277 (L 0) (C 283 (FS (C 183 (L 1) (C 225 (L 2) (C 231 (L 2) E)))) (C 325 (L 2) E)))))) E))) (C 82 (L 0) (C 130 (L 0) (C 153 (L 0) (C 175 (F (C 183 (L 0) (C 202 (L 0) (C 225 (L 1) (C 231 (L 2) E))))) E))))))) (C 123 (F (C 33 (L 0) (C 152 (F (C 34 (L 0) (C 160 (L 0) (C 202 (L 0) (C 208 (L 1) (C 224 (L 0) E)))))) (C 175 (F (C 183 (L 0) (C 201 (L 0) (C 225 (L 1) (C 231 (L 2) E))))) E)))) (C 152 (F (C 27 (L 1) (C 160 (F (C 214 (L 1) (C 217 (B (C 230 (L 0) (C 241 (L 2) (C 277 (L 2) (C 283 (R 2 0) (C 325 (L 0) E)))))) E))) (C 202 (L 0) (C 208 (L 1) (C 214 (L 1) (C 217 (F (C 34 (L 0) (C 225 (L 0) (C 263 (L 1) (C 267 (L 1) (C 273 (L 2) E)))))) E))))))) (C 165 (F (C 26 (F (C 34 (L 0) (C 76 (L 1) (C 82 (L 0) (C 202 (L 0) (C 224 (L 0) E)))))) (C 201 (L 1) (C 217 (F (C 33 (L 1) (C 225 (L 0) (C 267 (L 1) (C 273 (L 2) E))))) E)))) (C 168 (F (C 33 (L 0) (C 130 (L 0) (C 176 (B (C 230 (L 2) (C 241 (L 0) (C 277 (L 0) (C 283 (L 0) (C 325 (L 0) E)))))) (C 201 (L 1) (C 214 (L 1) (C 218 (B (C 230 (L 2) (C 241 (L 1) (C 277 (L 2) (C 283 (L 1) (C 325 (L 0) E)))))) (C 224 (F (C 183 (L 2) (C 263 (L 0) (C 267 (L 2) (C 280 (L 2) E))))) E)))))))) E))))))
lemma h7_71 : BoundedPred (fun p => grid3Get g7_71 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_71 (by decide +kernel)

def s7_72 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 333), (false, 60), (false, 119)] s7_base
def g7_72 : Grid3 := toGrid3 s7_72
open Cert Kids in
def c7_72 : Cert := (B (C 230 (F (C 33 (L 0) (C 127 (F (C 135 (F (C 143 (L 0) (C 152 (L 1) (C 164 (L 2) (C 189 (L 0) E))))) (C 152 (L 1) (C 164 (L 0) (C 170 (L 2) (C 182 (B (C 192 (L 2) (C 222 (L 1) (C 270 (L 0) (C 318 (L 0) E))))) E)))))) (C 152 (L 0) (C 164 (L 2) (C 169 (L 2) (C 175 (F (C 134 (B (C 192 (L 2) (C 222 (L 2) (C 270 (L 2) (C 318 (L 0) E))))) (C 201 (L 0) (C 213 (L 0) (C 218 (L 2) E))))) E))))))) (C 241 (F (C 33 (L 0) (C 127 (L 0) (C 152 (L 2) (C 164 (L 1) (C 169 (L 1) (C 175 (L 2) E))))))) (C 277 (B (C 223 (B (C 167 (L 0) (C 173 (L 2) (C 192 (L 0) (C 215 (L 0) (C 311 (L 0) E)))))) (C 241 (F (C 127 (L 0) (C 152 (L 2) (C 164 (L 1) (C 169 (L 1) (C 175 (L 2) E)))))) (C 318 (F (C 127 (L 0) (C 152 (L 0) (C 164 (L 0) (C 169 (L 0) (C 175 (F (C 134 (L 0) (C 201 (L 0) (C 213 (L 0) (C 218 (L 2) (C 231 (L 2) E)))))) E)))))) E)))) (C 283 (B (C 230 (B (C 174 (L 0) (C 180 (L 2) (C 191 (L 1) (C 222 (L 0) (C 317 (L 0) E)))))) (C 240 (F (C 33 (L 0) (C 127 (L 0) (C 152 (L 2) (C 164 (L 1) (C 169 (L 1) (C 175 (L 2) E))))))) (C 324 (L 0) E)))) (C 325 (B (C 223 (L 0) (C 240 (F (C 127 (L 0) (C 152 (L 2) (C 164 (L 1) (C 169 (L 1) (C 175 (L 2) E)))))) (C 270 (B (C 216 (L 0) (C 220 (L 0) (C 240 (L 0) (C 262 (F (C 127 (L 0) (C 152 (L 0) (C 169 (L 0) (C 175 (F (C 134 (L 0) (C 201 (L 0) (C 218 (L 2) (C 231 (L 1) E))))) E))))) E))))) (C 282 (L 0) (C 317 (L 0) E)))))) E))))))
lemma h7_72 : BoundedPred (fun p => grid3Get g7_72 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_72 (by decide +kernel)

def s7_73 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 333), (false, 60)] s7_base
def g7_73 : Grid3 := toGrid3 s7_73
open Cert Kids in
def c7_73 : Cert := (F (C 26 (R 0 0) (C 68 (R 0 1) (C 103 (R 0 2) (C 115 (R 0 3) (C 119 (R 0 4) E))))))
lemma h7_73 : BoundedPred (fun p => grid3Get g7_73 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 5) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_72 (cacheOk_cons_pred h7_71 (cacheOk_cons_pred h7_70 (cacheOk_cons_pred h7_69 (cacheOk_cons_pred h7_68 cacheOk_nil))))) c7_73 (by decide +kernel)

def s7_74 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 333), (false, 102), (false, 26)] s7_base
def g7_74 : Grid3 := toGrid3 s7_74
open Cert Kids in
def c7_74 : Cert := (F (C 34 (L 0) (C 62 (F (C 118 (F (C 174 (L 0) (C 175 (F (C 183 (F (C 191 (L 0) (C 223 (L 0) (C 226 (L 1) (C 238 (L 0) E))))) (C 223 (L 0) (C 225 (F (C 184 (L 1) (C 275 (L 2) (C 280 (L 2) E)))) (C 231 (L 2) E))))) E))) (C 131 (L 0) (C 175 (F (C 183 (L 0) (C 216 (L 0) (C 225 (L 1) (C 231 (L 2) E))))) E)))) (C 82 (L 0) (C 153 (L 0) (C 175 (L 0) E))))))
lemma h7_74 : BoundedPred (fun p => grid3Get g7_74 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_74 (by decide +kernel)

def s7_75 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 333), (false, 102), (false, 61)] s7_base
def g7_75 : Grid3 := toGrid3 s7_75
open Cert Kids in
def c7_75 : Cert := (B (C 230 (F (C 27 (L 1) (C 69 (L 1) (C 111 (F (C 164 (L 1) (C 168 (B (C 180 (L 0) (C 192 (L 2) (C 222 (L 2) (C 270 (L 1) (C 318 (L 0) E)))))) E))) (C 117 (L 2) (C 153 (L 0) (C 164 (L 1) (C 168 (L 2) E)))))))) (C 241 (B (C 181 (L 1) (C 185 (F (C 27 (L 1) (C 69 (L 1) (C 111 (L 1) (C 117 (L 1) (C 168 (L 1) E)))))) (C 191 (F (C 27 (L 1) (C 69 (L 1) (C 111 (L 1) (C 117 (L 1) (C 168 (L 1) E)))))) (C 282 (B (C 181 (L 1) (C 190 (L 1) (C 226 (BS (C 174 (L 0) (C 190 (L 2) (C 316 (L 0) E)))) (C 232 (BS (C 181 (L 1) (C 189 (L 2) (C 322 (B (C 174 (L 0) (C 266 (L 0) E))) E)))) (C 323 (FS (C 27 (L 2) (C 69 (L 0) (C 111 (L 0) (C 117 (FS (C 27 (L 2) (C 153 (L 0) (C 168 (L 0) E)))) (C 153 (L 0) (C 164 (L 1) (C 168 (L 0) E)))))))) E)))))) (C 324 (B (C 174 (L 0) (C 190 (L 1) (C 268 (L 0) (C 281 (F (C 27 (L 0) (C 69 (F (C 124 (L 0) (C 168 (L 0) E))) (C 111 (FS (C 164 (L 1) (C 168 (L 0) E))) (C 117 (FS (C 27 (L 0) (C 153 (L 1) (C 168 (L 0) E)))) (C 153 (L 1) (C 164 (L 1) (C 168 (L 0) E)))))))) (C 316 (L 0) E)))))) E)))))) (C 277 (B (C 223 (B (C 167 (L 0) (C 173 (L 1) (C 192 (L 0) (C 215 (L 0) (C 311 (L 0) E)))))) (C 241 (F (C 27 (L 0) (C 69 (F (C 124 (L 0) (C 168 (FS (C 176 (L 0) (C 218 (L 2) (C 224 (L 2) E)))) E))) (C 111 (F (C 164 (L 1) (C 168 (R 0 6) E))) (C 117 (F (C 27 (L 0) (C 153 (L 2) (C 168 (R 0 6) E)))) (C 153 (L 2) (C 164 (L 1) (C 168 (L 0) E)))))))) (C 318 (B (C 216 (L 0) (C 240 (B (C 167 (L 0) (C 184 (B (C 118 (L 0) (C 225 (L 1) (C 267 (L 0) E)))) (C 190 (L 2) (C 232 (B (C 167 (L 0) (C 177 (L 1) (C 189 (L 0) (C 224 (L 0) (C 266 (L 0) E)))))) (C 267 (L 0) E)))))) (C 262 (B (C 209 (L 0) (C 240 (F (C 111 (F (C 168 (F (C 176 (L 1) (C 218 (L 0) (C 224 (L 0) E)))) E)) (C 153 (L 0) (C 168 (L 0) E)))) E))) (C 268 (L 0) E))))) E)))) (C 283 (B (C 230 (B (C 174 (L 0) (C 180 (L 1) (C 191 (L 2) (C 222 (L 0) (C 317 (L 0) E)))))) (C 240 (B (C 181 (L 1) (C 184 (L 1) (C 190 (L 1) (C 232 (R 0 1) (C 323 (R 0 3) E)))))) (C 324 (B (C 223 (L 0) (C 239 (F (C 27 (L 1) (C 69 (L 1) (C 111 (L 0) (C 117 (R 2 2) (C 153 (L 2) (C 164 (L 1) (C 168 (L 1) E)))))))) (C 268 (L 0) (C 274 (BS (C 223 (L 0) (C 238 (B (C 174 (L 0) (C 182 (L 1) E))) (C 315 (L 0) E)))) (C 316 (L 0) E)))))) E)))) (C 325 (B (C 223 (L 0) (C 240 (B (C 174 (L 0) (C 184 (L 1) (C 190 (L 1) (C 281 (F (C 27 (L 0) (C 69 (R 2 4) (C 111 (F (C 164 (L 1) (C 168 (L 0) E))) (C 117 (R 2 5) (C 153 (L 1) (C 164 (L 1) (C 168 (L 0) E)))))))) (C 316 (L 0) E)))))) (C 270 (F (C 69 (L 0) (C 111 (F (C 164 (L 0) (C 168 (F (C 176 (L 0) (C 213 (L 0) (C 218 (L 0) (C 224 (F (C 183 (L 0) (C 262 (L 0) E))) E))))) E))) (C 117 (L 0) (C 153 (L 0) (C 164 (L 0) (C 168 (L 0) E))))))) (C 282 (B (C 223 (L 0) (C 226 (R 0 0) (C 239 (F (C 27 (L 1) (C 69 (L 1) (C 111 (L 0) (C 117 (R 2 2) (C 153 (L 2) (C 164 (L 1) (C 168 (L 1) E)))))))) (C 274 (R 0 7) (C 316 (L 0) E)))))) (C 317 (F (C 69 (L 0) (C 111 (L 0) (C 117 (L 0) (C 153 (L 0) (C 164 (L 0) (C 168 (L 0) E))))))) E)))))) E))))))
lemma h7_75 : BoundedPred (fun p => grid3Get g7_75 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_75 (by decide +kernel)

def s7_76 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 333), (false, 102), (false, 152)] s7_base
def g7_76 : Grid3 := toGrid3 s7_76
open Cert Kids in
def c7_76 : Cert := (F (C 27 (L 1) (C 62 (F (C 118 (F (C 174 (L 0) (C 217 (F (C 181 (L 0) (C 225 (F (C 233 (L 2) (C 268 (L 0) (C 280 (L 2) E)))) (C 267 (F (C 181 (L 2) (C 226 (L 0) (C 317 (L 0) (C 322 (L 2) E))))) (C 273 (L 2) E))))) E))) (C 213 (L 1) (C 217 (B (C 230 (L 0) (C 241 (L 1) (C 277 (L 2) (C 283 (L 1) (C 325 (L 0) E)))))) E)))) (C 202 (L 0) (C 206 (L 1) (C 217 (B (C 230 (L 0) (C 241 (L 1) (C 277 (L 2) (C 283 (L 1) (C 325 (L 0) E)))))) E))))))
lemma h7_76 : BoundedPred (fun p => grid3Get g7_76 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_76 (by decide +kernel)

def s7_77 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 333), (false, 102), (false, 157)] s7_base
def g7_77 : Grid3 := toGrid3 s7_77
open Cert Kids in
def c7_77 : Cert := (B (C 230 (L 1) (C 241 (B (C 181 (L 1) (C 282 (L 1) (C 324 (BS (C 174 (L 1) (C 268 (L 0) (C 281 (L 1) (C 316 (L 0) E))))) E)))) (C 277 (B (C 223 (L 1) (C 241 (L 1) (C 318 (L 0) E)))) (C 283 (B (C 230 (B (C 174 (L 2) (C 180 (L 1) (C 222 (L 0) (C 317 (L 0) E))))) (C 240 (L 1) (C 324 (B (C 223 (L 1) (C 239 (L 1) (C 268 (L 0) (C 274 (BS (C 223 (L 1) (C 238 (L 1) (C 315 (L 1) E)))) (C 316 (L 0) E)))))) E)))) (C 325 (B (C 223 (L 1) (C 240 (R 0 0) (C 270 (L 0) (C 282 (B (C 223 (L 1) (C 226 (L 1) (C 239 (L 1) (C 274 (R 0 1) (C 316 (L 0) E)))))) (C 317 (L 0) E)))))) E))))))
lemma h7_77 : BoundedPred (fun p => grid3Get g7_77 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_77 (by decide +kernel)

def s7_78 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 333), (false, 102), (false, 168)] s7_base
def g7_78 : Grid3 := toGrid3 s7_78
open Cert Kids in
def c7_78 : Cert := (B (C 230 (L 2) (C 241 (L 1) (C 277 (L 0) (C 283 (B (C 230 (L 2) (C 240 (L 1) (C 324 (L 0) E)))) (C 325 (L 0) E))))))
lemma h7_78 : BoundedPred (fun p => grid3Get g7_78 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_78 (by decide +kernel)

def s7_79 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 333), (false, 102)] s7_base
def g7_79 : Grid3 := toGrid3 s7_79
open Cert Kids in
def c7_79 : Cert := (F (C 26 (R 0 0) (C 61 (R 0 1) (C 152 (R 0 2) (C 157 (R 0 3) (C 168 (R 0 4) E))))))
lemma h7_79 : BoundedPred (fun p => grid3Get g7_79 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 5) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_78 (cacheOk_cons_pred h7_77 (cacheOk_cons_pred h7_76 (cacheOk_cons_pred h7_75 (cacheOk_cons_pred h7_74 cacheOk_nil))))) c7_79 (by decide +kernel)

def s7_80 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 333), (false, 108), (false, 25)] s7_base
def g7_80 : Grid3 := toGrid3 s7_80
open Cert Kids in
def c7_80 : Cert := (F (C 33 (L 0) (C 68 (B (C 230 (L 0) (C 241 (B (C 181 (L 0) (C 185 (L 1) (C 191 (L 1) (C 282 (B (C 181 (L 0) (C 190 (L 1) (C 226 (L 0) (C 232 (BS (C 181 (L 0) (C 189 (L 1) (C 322 (L 0) E)))) (C 323 (L 0) E)))))) (C 324 (B (C 174 (L 0) (C 190 (L 1) (C 281 (L 0) E)))) E)))))) (C 277 (F (C 76 (L 0) (C 118 (L 0) (C 124 (L 0) (C 153 (L 0) (C 175 (L 0) E)))))) (C 283 (B (C 230 (L 0) (C 240 (B (C 181 (L 0) (C 184 (L 1) (C 190 (L 1) (C 232 (R 0 0) (C 323 (L 0) E)))))) (C 324 (F (C 76 (L 2) (C 118 (L 0) (C 124 (L 0) (C 153 (L 0) (C 175 (L 0) E)))))) E)))) (C 325 (B (C 223 (L 0) (C 240 (B (C 174 (L 0) (C 184 (L 1) (C 190 (L 1) (C 281 (L 0) E))))) (C 282 (F (C 76 (L 0) (C 118 (L 0) (C 124 (L 0) (C 153 (L 0) (C 175 (L 0) E)))))) E)))) E)))))) (C 81 (L 0) (C 152 (F (C 34 (L 0) (C 69 (L 1) (C 160 (L 0) (C 202 (L 0) (C 208 (L 1) (C 224 (L 0) E))))))) (C 175 (L 0) E))))))
lemma h7_80 : BoundedPred (fun p => grid3Get g7_80 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_80 (by decide +kernel)

def s7_81 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 333), (false, 108), (false, 67)] s7_base
def g7_81 : Grid3 := toGrid3 s7_81
open Cert Kids in
def c7_81 : Cert := (F (C 26 (F (C 34 (L 0) (C 76 (F (C 130 (L 0) (C 175 (B (C 230 (L 0) (C 241 (L 1) (C 277 (L 0) (C 283 (FS (C 183 (L 1) (C 225 (L 2) (C 231 (L 2) E)))) (C 325 (L 2) E)))))) E))) (C 82 (L 0) (C 118 (F (C 174 (L 0) (C 175 (FS (C 183 (F (C 191 (L 0) (C 223 (L 0) (C 226 (L 1) (C 238 (L 0) E))))) (C 223 (L 0) (C 225 (F (C 184 (L 1) (C 275 (L 2) (C 280 (L 2) E)))) (C 231 (L 2) E))))) E))) (C 130 (L 0) (C 153 (L 0) (C 175 (F (C 183 (L 0) (C 202 (L 0) (C 225 (L 1) (C 231 (L 2) E))))) E)))))))) (C 117 (F (C 27 (F (C 83 (L 0) (C 175 (R 0 1) E))) (C 153 (F (C 209 (L 0) (C 217 (B (C 230 (L 0) (C 241 (L 2) (C 277 (L 2) (C 283 (R 2 0) (C 325 (L 0) E)))))) E))) (C 168 (FS (C 34 (L 0) (C 176 (B (C 230 (L 1) (C 241 (L 0) (C 277 (B (C 223 (L 0) (C 241 (L 0) (C 318 (L 0) E)))) (C 283 (L 0) (C 325 (L 0) E)))))) (C 202 (L 0) (C 218 (B (C 230 (L 0) (C 241 (L 1) (C 277 (L 2) (C 283 (L 1) (C 325 (L 1) E)))))) (C 224 (F (C 183 (F (C 191 (L 2) (C 233 (L 2) (C 239 (L 0) (C 268 (L 2) E))))) (C 267 (F (C 184 (L 2) (C 275 (L 2) (C 317 (L 1) (C 323 (L 1) E))))) (C 280 (L 2) E)))) E)))))) E)))) (C 123 (F (C 33 (L 0) (C 152 (F (C 34 (L 0) (C 160 (L 0) (C 202 (L 0) (C 208 (L 1) (C 224 (L 0) E)))))) (C 175 (F (C 183 (L 0) (C 201 (L 0) (C 225 (L 1) (C 231 (L 2) E))))) E)))) (C 152 (F (C 27 (L 1) (C 118 (F (C 174 (L 0) (C 217 (FS (C 181 (L 0) (C 225 (F (C 233 (L 2) (C 268 (L 0) (C 280 (L 2) E)))) (C 267 (F (C 181 (L 2) (C 226 (L 0) (C 317 (L 0) (C 322 (L 2) E))))) (C 273 (L 2) E))))) E))) (C 160 (F (C 215 (L 1) (C 217 (R 0 3) E))) (C 202 (L 0) (C 208 (L 1) (C 217 (R 0 2) E))))))) (C 168 (F (C 33 (L 0) (C 130 (L 0) (C 176 (F (C 184 (L 0) (C 201 (L 0) (C 219 (L 0) (C 231 (L 0) E))))) (C 201 (L 1) (C 218 (F (C 33 (L 1) (C 130 (L 0) (C 177 (L 0) (C 268 (L 1) (C 273 (L 2) E)))))) (C 224 (R 0 2) E))))))) E))))))
lemma h7_81 : BoundedPred (fun p => grid3Get g7_81 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_81 (by decide +kernel)

def s7_82 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 333), (false, 108), (false, 151)] s7_base
def g7_82 : Grid3 := toGrid3 s7_82
open Cert Kids in
def c7_82 : Cert := (B (C 230 (L 1) (C 241 (B (C 181 (L 1) (C 282 (FS (C 26 (L 1) (C 68 (F (C 27 (L 1) (C 118 (L 1) (C 124 (L 2) (C 160 (L 1) (C 217 (L 1) E)))))) (C 159 (L 1) (C 217 (L 1) E))))) (C 324 (B (C 174 (L 2) (C 268 (L 2) (C 281 (B (C 174 (L 2) (C 219 (L 2) (C 225 (L 1) (C 231 (L 2) (C 273 (L 1) (C 315 (L 2) E))))))) (C 316 (L 2) E))))) E)))) (C 277 (B (C 223 (L 1) (C 241 (L 2) (C 318 (B (C 216 (L 1) (C 240 (L 2) (C 262 (L 0) (C 268 (L 0) E))))) E)))) (C 283 (B (C 230 (B (C 174 (L 2) (C 180 (L 1) (C 222 (L 1) (C 317 (L 1) E))))) (C 240 (R 0 0) (C 324 (B (C 223 (L 1) (C 239 (L 2) (C 268 (L 0) (C 274 (B (C 223 (L 1) (C 238 (L 2) (C 315 (L 1) E)))) (C 316 (F (C 68 (L 0) (C 159 (L 0) (C 201 (L 2) (C 207 (L 2) (C 213 (L 0) (C 217 (L 0) E))))))) E)))))) E)))) (C 325 (F (C 26 (B (C 223 (L 2) (C 240 (L 2) (C 282 (L 2) E)))) (C 68 (B (C 223 (L 0) (C 240 (B (C 174 (L 0) (C 281 (F (C 27 (L 0) (C 118 (L 1) (C 124 (L 0) (C 160 (L 1) (C 217 (L 1) E)))))) (C 316 (L 2) E)))) (C 270 (L 0) (C 282 (B (C 223 (L 0) (C 226 (L 1) (C 239 (L 2) (C 274 (B (C 223 (L 0) (C 238 (L 2) (C 315 (L 2) E)))) (C 316 (L 0) E)))))) (C 317 (L 0) E)))))) (C 159 (F (C 27 (L 0) (C 69 (F (C 125 (L 0) (C 217 (L 0) E))) (C 202 (L 0) (C 213 (L 1) (C 217 (L 0) E)))))) (C 201 (L 1) (C 207 (L 1) (C 213 (L 1) (C 217 (L 0) E)))))))) E))))))
lemma h7_82 : BoundedPred (fun p => grid3Get g7_82 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_82 (by decide +kernel)

def s7_83 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 333), (false, 108), (false, 164)] s7_base
def g7_83 : Grid3 := toGrid3 s7_83
open Cert Kids in
def c7_83 : Cert := (F (C 25 (F (C 33 (L 0) (C 75 (F (C 34 (L 0) (C 125 (L 1) (C 130 (L 0) (C 202 (L 0) (C 224 (L 0) E)))))) (C 81 (L 0) (C 201 (L 1) (C 224 (L 0) E)))))) (C 200 (L 1) (C 217 (F (C 32 (L 1) (C 225 (L 0) (C 249 (L 1) (C 267 (L 1) (C 273 (L 2) E)))))) E))))
lemma h7_83 : BoundedPred (fun p => grid3Get g7_83 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_83 (by decide +kernel)

def s7_84 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 333), (false, 108), (false, 168)] s7_base
def g7_84 : Grid3 := toGrid3 s7_84
open Cert Kids in
def c7_84 : Cert := (B (C 230 (L 2) (C 241 (L 1) (C 277 (L 0) (C 283 (B (C 230 (L 2) (C 240 (L 1) (C 324 (L 0) E)))) (C 325 (L 0) E))))))
lemma h7_84 : BoundedPred (fun p => grid3Get g7_84 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_84 (by decide +kernel)

def s7_85 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 333), (false, 108)] s7_base
def g7_85 : Grid3 := toGrid3 s7_85
open Cert Kids in
def c7_85 : Cert := (F (C 25 (R 0 0) (C 67 (R 0 1) (C 151 (R 0 2) (C 164 (R 0 3) (C 168 (R 0 4) E))))))
lemma h7_85 : BoundedPred (fun p => grid3Get g7_85 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 5) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_84 (cacheOk_cons_pred h7_83 (cacheOk_cons_pred h7_82 (cacheOk_cons_pred h7_81 (cacheOk_cons_pred h7_80 cacheOk_nil))))) c7_85 (by decide +kernel)

def s7_86 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 333), (false, 119)] s7_base
def g7_86 : Grid3 := toGrid3 s7_86
open Cert Kids in
def c7_86 : Cert := (B (C 230 (F (C 32 (L 0) (C 127 (F (C 135 (F (C 143 (L 0) (C 151 (F (C 159 (L 1) (C 201 (L 1) (C 206 (L 1) E)))) (C 157 (F (C 165 (L 0) (C 200 (L 1) (C 213 (L 2) E)))) (C 189 (L 0) E))))) (C 151 (F (C 159 (L 1) (C 201 (L 0) (C 206 (L 1) (C 219 (L 0) E))))) (C 157 (L 0) (C 170 (L 2) (C 182 (B (C 192 (L 2) (C 222 (L 2) (C 270 (L 0) (C 318 (L 0) E))))) E)))))) (C 151 (F (C 33 (L 0) (C 159 (L 1) (C 201 (L 0) (C 206 (L 1) (C 218 (L 1) E)))))) (C 157 (F (C 32 (L 2) (C 165 (L 2) (C 200 (L 1) (C 213 (L 2) (C 218 (L 2) E)))))) (C 169 (L 2) (C 175 (F (C 134 (B (C 192 (L 2) (C 222 (L 2) (C 270 (L 2) (C 318 (L 0) E))))) (C 200 (L 0) (C 206 (L 0) (C 218 (L 2) E))))) E))))))) (C 241 (F (C 32 (L 0) (C 127 (L 0) (C 151 (L 2) (C 157 (L 1) (C 169 (L 1) (C 175 (L 2) E))))))) (C 277 (B (C 223 (F (C 127 (F (C 135 (F (C 143 (L 0) (C 151 (L 1) (C 157 (L 2) (C 189 (L 1) E))))) (C 151 (L 1) (C 157 (L 2) (C 170 (L 2) (C 182 (L 1) E)))))) (C 151 (L 1) (C 157 (L 2) (C 169 (L 2) (C 175 (L 1) E)))))) (C 241 (F (C 127 (L 0) (C 151 (L 2) (C 157 (L 1) (C 169 (L 1) (C 175 (L 2) E)))))) (C 318 (F (C 127 (B (C 216 (L 0) (C 240 (L 0) (C 262 (L 0) (C 268 (L 0) E))))) (C 151 (L 0) (C 157 (L 0) (C 169 (L 0) (C 175 (B (C 216 (L 1) (C 240 (L 0) (C 262 (L 0) (C 268 (L 0) E))))) E)))))) E)))) (C 283 (B (C 230 (B (C 174 (B (C 131 (L 2) (C 142 (L 0) (C 215 (L 2) E)))) (C 180 (L 2) (C 191 (L 1) (C 222 (B (C 167 (L 1) (C 179 (L 0) (C 191 (L 1) (C 214 (L 0) E))))) (C 317 (L 0) E)))))) (C 240 (B (C 181 (L 2) (C 184 (L 1) (C 190 (L 1) (C 232 (L 2) (C 323 (L 0) E)))))) (C 324 (F (C 127 (L 0) (C 151 (L 0) (C 157 (L 0) (C 169 (L 0) (C 175 (L 0) E)))))) E)))) (C 325 (F (C 127 (B (C 223 (B (C 167 (L 0) (C 173 (L 2) (C 191 (L 1) (C 215 (L 0) (C 263 (L 0) E)))))) (C 240 (L 0) (C 270 (B (C 216 (L 0) (C 220 (L 0) (C 240 (L 0) (C 262 (L 0) E))))) (C 282 (L 0) (C 317 (F (C 151 (L 0) (C 157 (L 0) (C 182 (L 0) E)))) E)))))) (C 151 (L 0) (C 157 (L 0) (C 169 (L 0) (C 175 (F (C 134 (B (C 223 (L 0) (C 240 (L 0) (C 270 (L 0) (C 282 (L 0) (C 317 (L 0) E)))))) (C 200 (L 0) (C 206 (L 0) (C 218 (L 0) (C 231 (L 2) E)))))) E)))))) E))))))
lemma h7_86 : BoundedPred (fun p => grid3Get g7_86 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_86 (by decide +kernel)

def s7_87 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292), (true, 333)] s7_base
def g7_87 : Grid3 := toGrid3 s7_87
open Cert Kids in
def c7_87 : Cert := (F (C 25 (R 0 0) (C 60 (R 0 1) (C 102 (R 0 2) (C 108 (R 0 3) (C 119 (R 0 4) E))))))
lemma h7_87 : BoundedPred (fun p => grid3Get g7_87 p = true) 11 :=
  chunk_sound (n := 7) (B := 11) (len := 5) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_86 (cacheOk_cons_pred h7_85 (cacheOk_cons_pred h7_79 (cacheOk_cons_pred h7_73 (cacheOk_cons_pred h7_67 cacheOk_nil))))) c7_87 (by decide +kernel)

def s7_88 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 292)] s7_base
def g7_88 : Grid3 := toGrid3 s7_88
open Cert Kids in
def c7_88 : Cert := (B (C 237 (R 0 0) (C 242 (R 0 1) (C 333 (R 0 2) E))))
lemma h7_88 : BoundedPred (fun p => grid3Get g7_88 p = true) 12 :=
  chunk_sound (n := 7) (B := 12) (len := 3) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_87 (cacheOk_cons_pred h7_66 (cacheOk_cons_pred h7_58 cacheOk_nil))) c7_88 (by decide +kernel)

def s7_89 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 279), (false, 25)] s7_base
def g7_89 : Grid3 := toGrid3 s7_89
open Cert Kids in
def c7_89 : Cert := (F (C 33 (L 0) (C 61 (F (C 69 (F (C 124 (L 0) (C 126 (F (C 134 (F (C 142 (L 0) (C 173 (L 0) (C 177 (F (C 143 (L 0) (C 185 (L 0) (C 222 (L 0) (C 227 (L 1) (C 233 (L 1) (C 238 (L 0) E))))))) (C 189 (L 0) E))))) (C 173 (L 0) (C 176 (F (C 135 (F (C 143 (L 0) (C 185 (L 0) (C 191 (L 0) (C 222 (L 0) (C 227 (L 1) (C 238 (L 0) E))))))) (C 222 (L 0) (C 226 (L 1) (C 231 (L 0) E))))) (C 182 (L 0) E))))) E))) (C 104 (L 0) (C 117 (F (C 76 (L 0) (C 153 (L 0) (C 173 (L 0) (C 175 (L 0) E))))) (C 126 (B (C 223 (L 0) (C 229 (L 0) (C 242 (L 0) (C 271 (B (C 216 (L 0) (C 242 (B (C 167 (L 0) (C 186 (L 2) (C 192 (L 1) (C 234 (L 0) E))))) E))) E))))) E))))) (C 81 (L 0) (C 103 (L 0) (C 126 (B (C 223 (L 0) (C 229 (L 0) (C 242 (L 0) (C 271 (B (C 216 (L 0) (C 242 (B (C 167 (L 0) (C 186 (L 2) (C 192 (L 1) (C 234 (L 0) E))))) E))) E))))) E))))))
lemma h7_89 : BoundedPred (fun p => grid3Get g7_89 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_89 (by decide +kernel)

def s7_90 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 279), (false, 60), (false, 26)] s7_base
def g7_90 : Grid3 := toGrid3 s7_90
open Cert Kids in
def c7_90 : Cert := (B (C 223 (L 0) (C 229 (L 0) (C 242 (F (C 69 (F (C 125 (L 0) (C 126 (F (C 134 (L 0) (C 174 (L 0) (C 176 (L 1) (C 182 (L 2) E))))) E))) (C 82 (L 0) (C 104 (L 0) (C 126 (L 0) E))))) E))))
lemma h7_90 : BoundedPred (fun p => grid3Get g7_90 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_90 (by decide +kernel)

def s7_91 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 279), (false, 60), (false, 68)] s7_base
def g7_91 : Grid3 := toGrid3 s7_91
open Cert Kids in
def c7_91 : Cert := (F (C 27 (F (C 126 (B (C 229 (L 0) (C 242 (F (C 134 (L 0) (C 176 (L 1) (C 182 (L 2) E)))) E))) E)) (C 104 (F (C 160 (L 0) (C 168 (F (C 176 (F (C 184 (L 0) (C 209 (L 0) (C 219 (L 2) (C 231 (L 0) E))))) (C 209 (L 0) (C 218 (F (C 177 (F (C 185 (L 0) (C 227 (L 1) (C 233 (L 2) (C 269 (L 0) E))))) (C 268 (L 0) E))) (C 224 (L 0) E))))) E))) (C 119 (F (C 127 (F (C 135 (F (C 143 (F (C 153 (L 2) (C 172 (L 0) E))) (C 153 (L 0) (C 171 (B (C 223 (L 0) (C 229 (L 2) (C 242 (L 0) (C 271 (L 0) (C 319 (L 0) E)))))) (C 189 (L 0) E))))) (C 153 (L 0) (C 170 (B (C 223 (L 0) (C 229 (L 2) (C 242 (L 1) (C 271 (F (C 136 (L 0) (C 178 (L 0) (C 202 (L 0) (C 220 (L 2) (C 226 (L 1) (C 231 (L 1) E))))))) (C 319 (L 0) E)))))) (C 182 (B (C 223 (L 0) (C 229 (L 2) (C 242 (L 2) (C 271 (L 0) (C 319 (L 0) E)))))) E))))) (C 153 (L 0) (C 169 (F (C 128 (B (C 223 (L 0) (C 229 (L 2) (C 242 (L 1) (C 271 (B (C 216 (L 0) (C 242 (L 0) E))) (C 319 (B (C 216 (L 0) (C 241 (L 0) (C 269 (L 0) E)))) E)))))) (C 202 (L 0) (C 219 (F (C 129 (L 2) (C 269 (L 0) E))) (C 224 (F (C 135 (B (C 242 (L 1) (C 271 (L 1) (C 319 (L 0) E)))) (C 232 (L 2) (C 268 (L 2) E)))) E))))) (C 175 (F (C 134 (B (C 223 (L 0) (C 229 (L 2) (C 242 (L 2) (C 271 (B (C 216 (L 0) (C 242 (L 2) E))) (C 319 (B (C 216 (L 0) (C 241 (L 2) (C 269 (L 0) E)))) E)))))) (C 202 (L 0) (C 218 (F (C 135 (F (C 143 (L 2) (C 185 (L 1) (C 191 (L 2) (C 227 (L 1) (C 269 (L 2) E)))))) (C 226 (L 2) (C 268 (L 2) E)))) (C 231 (L 0) E))))) E))))) E))))
lemma h7_91 : BoundedPred (fun p => grid3Get g7_91 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_91 (by decide +kernel)

def s7_92 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 279), (false, 60), (false, 103)] s7_base
def g7_92 : Grid3 := toGrid3 s7_92
open Cert Kids in
def c7_92 : Cert := (B (C 223 (B (C 167 (L 1) (C 180 (L 1) (C 193 (L 1) (C 264 (L 0) (C 312 (L 2) E)))))) (C 229 (B (C 174 (L 1) (C 193 (L 2) (C 319 (B (C 167 (L 1) (C 192 (L 2) (C 263 (L 0) (C 269 (L 0) (C 311 (L 2) E)))))) E)))) (C 242 (F (C 27 (L 0) (C 69 (F (C 125 (L 0) (C 168 (F (C 176 (L 2) (C 218 (F (C 177 (L 2) (C 268 (L 0) E))) (C 224 (L 2) E)))) E))) (C 111 (FS (C 164 (L 1) (C 168 (B (C 180 (L 0) (C 186 (L 0) (C 192 (L 2) (C 234 (F (C 176 (L 2) (C 218 (L 0) (C 224 (L 2) E)))) (C 318 (L 0) E)))))) E))) (C 153 (L 0) (C 159 (L 1) (C 164 (L 1) (C 168 (R 0 0) E)))))))) (C 271 (B (C 216 (L 0) (C 242 (F (C 69 (F (C 168 (F (C 176 (L 0) (C 218 (L 0) (C 224 (L 0) E)))) E)) (C 111 (FS (C 164 (L 1) (C 168 (B (C 186 (L 1) (C 192 (L 0) (C 234 (L 0) (C 311 (L 0) E))))) E))) (C 153 (L 1) (C 159 (L 1) (C 164 (L 1) (C 168 (R 0 1) E))))))) (C 312 (B (C 209 (L 0) (C 241 (B (C 160 (L 0) (C 185 (L 0) (C 191 (L 0) (C 233 (L 0) E))))) (C 262 (B (C 209 (L 0) (C 240 (F (C 111 (F (C 168 (F (C 176 (L 1) (C 218 (L 0) (C 224 (L 0) E)))) E)) (C 153 (L 0) (C 159 (L 0) (C 168 (L 0) E))))) E))) E)))) E)))) (C 319 (B (C 216 (L 0) (C 241 (B (C 167 (L 1) (C 185 (F (C 69 (L 0) (C 111 (L 0) (C 168 (L 2) E)))) (C 191 (L 2) (C 233 (F (C 69 (L 0) (C 111 (L 0) (C 153 (L 2) (C 159 (L 2) (C 164 (L 2) (C 168 (L 0) E))))))) (C 268 (L 0) E)))))) (C 264 (B (C 209 (L 0) (C 214 (L 0) (C 241 (B (C 160 (L 0) (C 165 (L 0) (C 185 (L 0) (C 191 (L 0) (C 233 (L 0) E)))))) E)))) (C 269 (F (C 69 (L 0) (C 111 (L 0) (C 153 (L 0) (C 159 (L 0) (C 164 (L 0) (C 168 (L 0) E))))))) (C 311 (F (C 111 (L 2) (C 153 (L 0) (C 159 (L 0) (C 168 (L 0) E))))) E)))))) E))))))
lemma h7_92 : BoundedPred (fun p => grid3Get g7_92 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_92 (by decide +kernel)

def s7_93 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 279), (false, 60), (false, 119)] s7_base
def g7_93 : Grid3 := toGrid3 s7_93
open Cert Kids in
def c7_93 : Cert := (B (C 223 (B (C 167 (L 1) (C 180 (L 2) (C 193 (L 1) (C 264 (F (C 127 (L 0) (C 152 (L 0) (C 164 (L 0) (C 169 (FS (C 128 (L 0) (C 201 (L 0) (C 213 (L 0) E)))) (C 175 (L 0) E)))))) (C 312 (F (C 127 (L 0) (C 152 (L 1) (C 164 (L 0) (C 169 (L 0) (C 175 (L 0) E)))))) E)))))) (C 229 (B (C 174 (L 2) (C 193 (F (C 127 (L 2) (C 164 (L 0) (C 169 (L 2) (C 175 (L 2) E))))) (C 319 (F (C 127 (B (C 167 (L 0) (C 192 (L 0) (C 263 (L 0) (C 269 (L 0) (C 311 (L 0) E)))))) (C 152 (L 0) (C 164 (L 0) (C 169 (L 2) (C 175 (F (C 134 (L 2) (C 213 (L 0) (C 218 (L 2) E)))) E)))))) E)))) (C 242 (F (C 33 (L 0) (C 127 (F (C 135 (F (C 143 (L 0) (C 152 (L 2) (C 164 (L 1) (C 189 (L 2) E))))) (C 152 (L 0) (C 164 (L 1) (C 170 (L 1) (C 182 (L 2) E)))))) (C 152 (L 0) (C 164 (L 1) (C 169 (F (C 33 (L 1) (C 128 (L 0) (C 213 (L 1) (C 219 (L 2) (C 224 (L 2) E)))))) (C 175 (F (C 134 (L 2) (C 213 (L 1) (C 218 (L 2) (C 231 (L 0) E))))) E))))))) (C 271 (B (C 216 (F (C 127 (L 0) (C 152 (L 1) (C 164 (L 0) (C 169 (R 0 0) (C 175 (L 0) E)))))) (C 242 (F (C 127 (B (C 167 (L 0) (C 186 (L 2) (C 192 (L 0) (C 234 (L 0) (C 311 (L 0) E)))))) (C 152 (L 1) (C 164 (L 1) (C 169 (B (C 186 (L 2) (C 192 (L 1) (C 234 (L 0) (C 311 (L 0) E))))) (C 175 (F (C 134 (L 2) (C 213 (L 1) (C 218 (L 2) (C 231 (L 1) E))))) E)))))) (C 312 (B (C 209 (F (C 127 (L 0) (C 152 (L 0) (C 164 (L 0) (C 169 (L 0) (C 175 (L 0) E)))))) (C 241 (B (C 160 (L 0) (C 185 (F (C 127 (L 2) (C 169 (L 0) (C 175 (L 2) E)))) (C 191 (F (C 127 (L 1) (C 169 (L 1) (C 175 (L 0) E)))) (C 233 (L 0) E))))) (C 262 (F (C 127 (L 0) (C 152 (L 0) (C 169 (L 0) (C 175 (F (C 134 (L 0) (C 201 (L 0) (C 218 (L 2) (C 231 (L 1) E))))) E))))) E)))) E)))) (C 319 (F (C 127 (B (C 216 (L 0) (C 241 (L 0) (C 264 (L 0) (C 269 (L 0) (C 311 (L 0) E)))))) (C 152 (L 0) (C 164 (L 0) (C 169 (B (C 216 (L 0) (C 241 (L 1) (C 264 (F (C 128 (L 0) (C 201 (L 0) (C 213 (L 0) (C 219 (L 0) (C 224 (L 1) E)))))) (C 269 (L 0) (C 311 (L 0) E)))))) (C 175 (F (C 134 (B (C 216 (L 0) (C 241 (L 2) (C 264 (L 0) (C 269 (L 0) (C 311 (L 0) E)))))) (C 201 (L 0) (C 213 (L 0) (C 218 (L 2) (C 231 (L 0) E)))))) E)))))) E))))))
lemma h7_93 : BoundedPred (fun p => grid3Get g7_93 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_93 (by decide +kernel)

def s7_94 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 279), (false, 60)] s7_base
def g7_94 : Grid3 := toGrid3 s7_94
open Cert Kids in
def c7_94 : Cert := (F (C 26 (R 0 1) (C 68 (R 0 2) (C 103 (R 0 3) (C 115 (R 2 0) (C 119 (R 0 4) E))))))
lemma h7_94 : BoundedPred (fun p => grid3Get g7_94 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 5) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_93 (cacheOk_cons_pred h7_92 (cacheOk_cons_pred h7_91 (cacheOk_cons_pred h7_90 (cacheOk_cons_pred h7_52 cacheOk_nil))))) c7_94 (by decide +kernel)

def s7_95 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 279), (false, 102)] s7_base
def g7_95 : Grid3 := toGrid3 s7_95
open Cert Kids in
def c7_95 : Cert := (F (C 26 (L 0) (C 61 (B (C 223 (B (C 167 (L 0) (C 180 (L 1) (C 193 (L 1) (C 264 (L 0) (C 312 (L 2) E)))))) (C 229 (F (C 27 (L 0) (C 69 (L 1) (C 111 (F (C 164 (L 0) (C 168 (L 2) E))) (C 117 (L 2) (C 153 (L 1) (C 164 (L 0) (C 168 (L 2) E)))))))) (C 242 (B (C 174 (L 1) (C 180 (L 1) (C 186 (F (C 27 (L 1) (C 69 (L 1) (C 111 (L 0) (C 117 (L 1) (C 164 (L 1) (C 168 (L 0) E))))))) (C 192 (B (C 125 (L 1) (C 131 (L 1) (C 233 (FS (C 27 (L 1) (C 69 (L 1) (C 111 (L 1) (C 117 (L 1) (C 168 (L 1) E)))))) (C 317 (L 2) E))))) (C 234 (B (C 174 (L 0) (C 180 (L 1) (C 191 (R 0 0) (C 226 (B (C 174 (L 0) (C 190 (L 2) (C 316 (L 0) E)))) (C 317 (B (C 167 (L 0) (C 190 (L 2) (C 225 (L 0) (C 267 (L 0) E))))) E)))))) (C 318 (B (C 167 (L 0) (C 191 (L 2) (C 233 (B (C 167 (L 0) (C 177 (L 1) (C 190 (L 2) (C 225 (L 0) (C 267 (L 0) E)))))) (C 262 (BS (C 160 (L 0) (C 191 (L 0) (C 233 (L 0) E)))) (C 268 (L 0) E)))))) E))))))) (C 271 (B (C 216 (L 0) (C 242 (B (C 167 (L 0) (C 186 (L 1) (C 192 (B (C 118 (L 0) (C 233 (F (C 69 (L 0) (C 111 (L 0) (C 117 (L 0) (C 168 (L 0) E))))) E))) (C 234 (FS (C 69 (L 0) (C 111 (L 0) (C 117 (L 0) (C 153 (L 0) (C 164 (L 1) (C 168 (L 0) E))))))) (C 311 (R 0 1) E)))))) (C 312 (B (C 209 (L 0) (C 241 (B (C 160 (L 0) (C 185 (L 0) (C 191 (L 0) (C 233 (L 0) E))))) (C 262 (B (C 209 (L 0) (C 240 (F (C 111 (F (C 168 (F (C 176 (L 1) (C 218 (L 0) (C 224 (L 0) E)))) E)) (C 153 (L 0) (C 168 (L 0) E)))) E))) E)))) E)))) (C 319 (B (C 216 (L 0) (C 241 (B (C 167 (L 0) (C 185 (R 2 2) (C 191 (L 2) (C 233 (B (C 167 (L 0) (C 178 (L 1) (C 190 (L 2) (C 225 (L 0) (C 267 (L 0) E)))))) (C 268 (L 0) E)))))) (C 264 (B (C 209 (L 0) (C 214 (L 0) (C 241 (B (C 160 (L 0) (C 165 (L 0) (C 185 (L 0) (C 191 (L 0) (C 233 (L 0) E)))))) E)))) (C 269 (F (C 69 (L 0) (C 111 (L 0) (C 117 (L 0) (C 153 (L 0) (C 164 (L 0) (C 168 (L 0) E))))))) (C 311 (F (C 111 (L 2) (C 153 (L 0) (C 168 (L 0) E)))) E)))))) E)))))) (C 152 (F (C 27 (L 0) (C 62 (L 1) (C 202 (L 0) (C 206 (L 1) (C 217 (L 2) E)))))) (C 157 (B (C 223 (L 2) (C 229 (B (C 174 (L 1) (C 193 (L 1) (C 319 (L 1) E)))) (C 242 (L 1) (C 271 (L 1) (C 319 (B (C 216 (L 2) (C 241 (L 1) (C 264 (L 0) (C 269 (L 0) (C 311 (L 0) E)))))) E)))))) (C 168 (B (C 223 (L 1) (C 229 (L 2) (C 242 (F (C 33 (L 0) (C 176 (L 0) (C 206 (L 1) (C 218 (L 2) (C 224 (L 0) E)))))) (C 271 (B (C 216 (L 2) (C 242 (F (C 176 (L 0) (C 206 (L 2) (C 218 (L 2) (C 224 (L 0) E))))) (C 312 (F (C 176 (L 0) (C 201 (L 1) (C 206 (L 0) (C 218 (L 2) (C 224 (L 0) E)))))) E)))) (C 319 (F (C 176 (L 0) (C 201 (L 1) (C 206 (L 0) (C 218 (L 2) (C 224 (L 0) E)))))) E)))))) E))))))
lemma h7_95 : BoundedPred (fun p => grid3Get g7_95 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_95 (by decide +kernel)

def s7_96 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 279), (false, 108)] s7_base
def g7_96 : Grid3 := toGrid3 s7_96
open Cert Kids in
def c7_96 : Cert := (F (C 25 (B (C 223 (L 0) (C 229 (L 0) (C 242 (F (C 33 (L 0) (C 68 (L 0) (C 81 (L 0) (C 152 (L 0) (C 175 (L 1) E)))))) (C 271 (L 0) E))))) (C 67 (F (C 26 (L 0) (C 117 (F (C 27 (L 0) (C 153 (L 0) (C 168 (F (C 176 (F (C 184 (L 0) (C 202 (L 0) (C 219 (L 2) (C 231 (L 0) E))))) (C 202 (L 0) (C 218 (F (C 177 (F (C 185 (L 0) (C 227 (L 1) (C 233 (L 2) (C 269 (L 0) E))))) (C 268 (L 0) E))) (C 224 (L 0) E))))) E)))) (C 123 (F (C 33 (L 0) (C 152 (L 0) (C 175 (L 0) E)))) (C 152 (B (C 223 (L 1) (C 229 (L 1) (C 242 (L 2) (C 271 (L 0) (C 319 (L 0) E)))))) (C 168 (B (C 223 (L 1) (C 229 (L 2) (C 242 (B (C 180 (L 0) (C 186 (L 1) (C 192 (L 1) (C 234 (L 1) (C 318 (L 0) E)))))) (C 271 (B (C 216 (L 0) (C 242 (L 1) E))) (C 319 (L 0) E)))))) E)))))) (C 151 (B (C 223 (L 1) (C 229 (L 1) (C 242 (L 1) (C 271 (B (C 216 (L 1) (C 242 (L 1) (C 312 (L 0) E)))) (C 319 (B (C 216 (L 1) (C 241 (L 2) (C 264 (L 0) (C 269 (L 0) (C 311 (L 0) E)))))) E)))))) (C 164 (F (C 25 (L 0) (C 200 (L 1) (C 217 (L 2) E)))) (C 168 (F (C 32 (L 0) (C 176 (F (C 39 (L 0) (C 184 (F (C 46 (L 0) (C 192 (L 0) (C 200 (L 0) (C 213 (L 2) (C 238 (L 0) E)))))) (C 200 (L 0) (C 213 (L 2) (C 219 (L 2) (C 231 (L 2) E))))))) (C 200 (L 1) (C 213 (L 2) (C 218 (L 2) (C 224 (F (C 39 (L 0) (C 183 (L 2) (C 249 (L 0) (C 262 (L 1) (C 267 (L 2) E)))))) E))))))) E))))))
lemma h7_96 : BoundedPred (fun p => grid3Get g7_96 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_96 (by decide +kernel)

def s7_97 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 279), (false, 119)] s7_base
def g7_97 : Grid3 := toGrid3 s7_97
open Cert Kids in
def c7_97 : Cert := (B (C 223 (B (C 167 (L 2) (C 180 (L 2) (C 193 (L 1) (C 264 (F (C 32 (L 0) (C 127 (F (C 39 (L 1) (C 135 (F (C 46 (L 1) (C 143 (L 2) (C 151 (L 1) (C 157 (L 2) (C 189 (L 0) E)))))) (C 151 (L 1) (C 157 (L 2) (C 170 (L 2) (C 182 (L 1) E))))))) (C 151 (L 1) (C 157 (L 2) (C 169 (FS (C 32 (L 0) (C 128 (L 2) (C 200 (L 1) (C 206 (L 2) E))))) (C 175 (F (C 39 (L 0) (C 134 (L 2) (C 200 (L 1) (C 206 (L 2) E))))) E))))))) (C 312 (B (C 160 (L 1) (C 192 (L 0) (C 257 (F (C 127 (L 0) (C 151 (L 0) (C 157 (L 0) (C 169 (L 0) (C 175 (L 0) E)))))) (C 262 (L 0) (C 304 (L 0) E)))))) E)))))) (C 229 (B (C 174 (L 1) (C 193 (B (C 137 (L 1) (C 143 (L 1) (C 185 (L 2) (C 318 (L 0) E))))) (C 319 (B (C 167 (L 1) (C 192 (L 0) (C 263 (B (C 160 (L 1) (C 192 (L 0) (C 207 (L 0) (C 220 (L 0) (C 304 (L 0) E)))))) (C 269 (L 0) (C 311 (L 0) E)))))) E)))) (C 242 (B (C 174 (L 1) (C 180 (L 2) (C 186 (B (C 131 (L 0) (C 143 (L 1) (C 227 (L 2) (C 318 (L 0) E))))) (C 192 (L 1) (C 234 (B (C 174 (L 2) (C 180 (L 2) (C 191 (L 1) (C 226 (L 0) (C 317 (L 0) E)))))) (C 318 (L 0) E))))))) (C 271 (B (C 216 (F (C 32 (L 0) (C 127 (B (C 160 (L 1) (C 166 (L 2) (C 193 (L 2) (C 208 (B (C 153 (L 1) (C 193 (L 2) (C 298 (L 0) E)))) (C 305 (L 0) E)))))) (C 151 (L 0) (C 157 (L 2) (C 169 (R 0 0) (C 175 (L 1) E))))))) (C 242 (B (C 167 (L 1) (C 186 (B (C 130 (L 0) (C 143 (L 1) (C 227 (L 2) (C 311 (L 2) E))))) (C 192 (L 1) (C 234 (B (C 167 (L 1) (C 179 (L 2) (C 191 (L 1) (C 226 (L 0) E))))) (C 311 (F (C 127 (L 0) (C 151 (L 0) (C 157 (L 0) (C 169 (L 0) (C 175 (L 2) E)))))) E)))))) (C 312 (F (C 127 (B (C 209 (L 0) (C 241 (L 0) (C 256 (L 0) (C 262 (L 0) (C 304 (L 0) E)))))) (C 151 (L 0) (C 157 (L 0) (C 169 (F (C 128 (B (C 209 (L 1) (C 241 (L 0) (C 256 (L 0) (C 262 (L 0) (C 304 (L 1) E)))))) (C 200 (L 1) (C 206 (L 0) (C 219 (L 2) (C 224 (L 2) E)))))) (C 175 (F (C 134 (B (C 209 (L 1) (C 241 (L 0) (C 256 (L 0) (C 262 (L 0) (C 304 (L 0) E)))))) (C 200 (L 1) (C 206 (L 0) (C 218 (L 2) (C 231 (L 2) E)))))) E)))))) E)))) (C 319 (F (C 127 (B (C 216 (B (C 160 (L 1) (C 166 (L 2) (C 192 (L 0) (C 257 (L 0) (C 304 (L 0) E)))))) (C 241 (L 0) (C 264 (F (C 135 (F (C 143 (L 0) (C 151 (L 0) (C 157 (L 0) (C 189 (L 0) E))))) (C 151 (L 0) (C 157 (L 0) (C 170 (L 0) (C 182 (L 0) E)))))) (C 269 (L 0) (C 311 (L 0) E)))))) (C 151 (L 0) (C 157 (L 0) (C 169 (F (C 128 (F (C 136 (L 0) (C 178 (L 0) (C 184 (FS (C 143 (L 0) (C 200 (L 1) (C 206 (L 0) (C 238 (L 0) E))))) (C 200 (L 1) (C 206 (L 0) (C 231 (L 0) E))))))) (C 200 (L 1) (C 206 (L 0) (C 219 (L 2) (C 224 (L 2) E)))))) (C 175 (F (C 134 (F (C 142 (F (C 185 (L 0) (C 200 (L 1) (C 206 (L 0) E)))) (C 184 (R 0 1) (C 190 (L 0) (C 200 (L 1) (C 206 (L 0) (C 219 (L 2) (C 238 (L 0) E)))))))) (C 200 (L 1) (C 206 (L 0) (C 218 (L 2) (C 231 (L 0) E)))))) E)))))) E))))))
lemma h7_97 : BoundedPred (fun p => grid3Get g7_97 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_97 (by decide +kernel)

def s7_98 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 279)] s7_base
def g7_98 : Grid3 := toGrid3 s7_98
open Cert Kids in
def c7_98 : Cert := (F (C 25 (R 0 0) (C 60 (R 0 1) (C 102 (R 0 2) (C 108 (R 0 3) (C 119 (R 0 4) E))))))
lemma h7_98 : BoundedPred (fun p => grid3Get g7_98 p = true) 11 :=
  chunk_sound (n := 7) (B := 11) (len := 5) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_97 (cacheOk_cons_pred h7_96 (cacheOk_cons_pred h7_95 (cacheOk_cons_pred h7_94 (cacheOk_cons_pred h7_89 cacheOk_nil))))) c7_98 (by decide +kernel)

def s7_99 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 291), (false, 25)] s7_base
def g7_99 : Grid3 := toGrid3 s7_99
open Cert Kids in
def c7_99 : Cert := (F (C 33 (L 0) (C 61 (R 0 0) (C 81 (L 0) (C 103 (R 0 1) (C 126 (F (C 88 (L 0) (C 134 (L 0) (C 152 (L 0) (C 176 (F (C 88 (L 0) (C 135 (L 0) (C 201 (L 0) (C 226 (L 1) (C 231 (L 2) E)))))) (C 182 (L 0) E)))))) E))))))
lemma h7_99 : BoundedPred (fun p => grid3Get g7_99 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 2) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_14 (cacheOk_cons_pred h7_13 cacheOk_nil)) c7_99 (by decide +kernel)

def s7_100 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 291), (false, 60), (false, 26)] s7_base
def g7_100 : Grid3 := toGrid3 s7_100
open Cert Kids in
def c7_100 : Cert := (F (C 34 (L 0) (C 69 (F (C 125 (F (C 175 (B (C 230 (L 0) (C 235 (L 2) (C 241 (L 1) (C 283 (F (C 183 (L 1) (C 225 (L 2) (C 231 (L 2) E)))) (C 325 (L 2) E)))))) E)) (C 126 (F (C 134 (F (C 142 (F (C 174 (L 1) (C 178 (L 0) E))) (C 174 (L 0) (C 177 (L 1) (C 189 (L 0) E))))) (C 174 (L 0) (C 176 (B (C 230 (L 0) (C 235 (L 2) (C 241 (L 1) (C 283 (L 1) (C 325 (L 0) E)))))) (C 182 (F (C 141 (F (C 191 (L 0) (C 223 (L 2) (C 226 (L 1) E)))) (C 223 (L 0) (C 225 (L 2) (C 238 (L 0) E))))) E))))) E))) (C 82 (L 0) (C 104 (F (C 160 (L 0) (C 175 (F (C 183 (L 0) (C 209 (L 0) (C 225 (L 1) (C 231 (L 2) E))))) E))) (C 126 (F (C 134 (F (C 142 (L 0) (C 153 (L 0) (C 177 (L 0) (C 189 (L 0) E))))) (C 153 (L 0) (C 176 (F (C 135 (L 0) (C 202 (L 0) (C 226 (L 1) (C 231 (L 2) E))))) (C 182 (F (C 141 (L 0) (C 202 (L 0) (C 225 (L 2) (C 238 (L 0) E))))) E))))) E))))))
lemma h7_100 : BoundedPred (fun p => grid3Get g7_100 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_100 (by decide +kernel)

def s7_101 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 291), (false, 60), (false, 68)] s7_base
def g7_101 : Grid3 := toGrid3 s7_101
open Cert Kids in
def c7_101 : Cert := (F (C 27 (F (C 83 (L 0) (C 126 (F (C 134 (L 1) (C 176 (F (C 135 (L 1) (C 226 (L 1) (C 231 (L 2) E)))) (C 182 (B (C 230 (L 0) (C 235 (L 2) (C 241 (L 2) (C 283 (L 1) (C 325 (L 2) E)))))) E)))) E))) (C 104 (F (C 160 (F (C 216 (L 0) (C 217 (B (C 230 (L 0) (C 235 (L 0) (C 241 (L 2) (C 283 (F (C 225 (L 2) (C 267 (L 0) (C 273 (L 2) E)))) (C 325 (L 0) E)))))) E))) (C 168 (FS (C 176 (BS (C 230 (L 1) (C 235 (L 2) (C 241 (L 0) (C 283 (L 0) (C 325 (L 0) E)))))) (C 209 (L 0) (C 218 (B (C 230 (L 0) (C 235 (F (C 177 (L 2) (C 268 (L 0) (C 273 (L 2) E)))) (C 241 (L 1) (C 283 (L 0) (C 325 (L 1) E)))))) (C 224 (F (C 183 (F (C 191 (L 0) (C 233 (L 2) (C 239 (L 0) (C 268 (L 2) E))))) (C 267 (F (C 184 (L 2) (C 275 (L 2) (C 317 (L 2) (C 323 (L 1) E))))) (C 280 (L 2) E)))) E))))) E))) (C 119 (F (C 34 (L 1) (C 127 (F (C 135 (F (C 143 (L 0) (C 153 (L 0) (C 171 (L 0) (C 189 (L 0) E))))) (C 153 (R 0 0) (C 170 (B (C 230 (L 2) (C 235 (L 0) (C 241 (L 1) (C 283 (L 0) (C 325 (L 0) E)))))) (C 182 (F (C 142 (L 0) (C 190 (B (C 230 (L 1) (C 235 (L 1) (C 241 (L 2) (C 283 (L 0) (C 325 (L 0) E)))))) (C 202 (L 0) (C 219 (L 1) (C 232 (L 2) (C 238 (L 0) E))))))) E))))) (C 153 (R 0 1) (C 169 (F (C 34 (L 1) (C 128 (B (C 230 (L 1) (C 235 (L 1) (C 241 (L 1) (C 283 (L 0) (C 325 (L 0) E)))))) (C 202 (L 0) (C 219 (F (C 34 (L 1) (C 129 (L 0) (C 269 (L 1) (C 273 (L 0) E))))) (C 224 (F (C 135 (L 0) (C 232 (L 2) (C 268 (L 0) (C 274 (L 2) (C 280 (L 2) E)))))) E)))))) (C 175 (F (C 134 (B (C 230 (L 1) (C 235 (L 2) (C 241 (L 1) (C 283 (B (C 230 (L 1) (C 240 (L 0) (C 324 (L 0) E)))) (C 325 (L 0) E)))))) (C 202 (L 0) (C 218 (F (C 135 (F (C 143 (L 0) (C 185 (L 0) (C 191 (L 0) (C 227 (L 1) (C 269 (L 1) E)))))) (C 226 (L 0) (C 268 (L 1) (C 274 (L 2) (C 280 (L 2) E)))))) (C 231 (L 2) E))))) E)))))) E))))
lemma h7_101 : BoundedPred (fun p => grid3Get g7_101 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_101 (by decide +kernel)

def s7_102 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 291), (false, 60), (false, 103)] s7_base
def g7_102 : Grid3 := toGrid3 s7_102
open Cert Kids in
def c7_102 : Cert := (B (C 230 (B (C 174 (L 1) (C 180 (L 1) (C 186 (L 1) (C 192 (L 2) (C 222 (B (C 167 (L 1) (C 186 (L 1) (C 192 (L 2) (C 214 (L 0) (C 311 (L 0) E)))))) (C 318 (L 0) E))))))) (C 235 (B (C 181 (L 1) (C 192 (B (C 132 (L 1) (C 184 (L 1) (C 324 (F (C 27 (L 2) (C 69 (F (C 125 (L 2) (C 168 (L 0) E))) (C 111 (L 2) (C 168 (L 0) E))))) E)))) (C 325 (B (C 174 (L 1) (C 191 (L 2) (C 269 (B (C 167 (L 1) (C 191 (L 2) (C 213 (L 0) (C 226 (L 0) E))))) (C 275 (BS (C 174 (L 1) (C 190 (L 2) (C 220 (L 0) (C 225 (BS (C 174 (L 1) (C 189 (L 2) (C 315 (L 1) E)))) (C 316 (B (C 167 (L 1) (C 189 (L 2) (C 213 (L 0) (C 224 (L 0) (C 266 (L 1) E)))))) E)))))) (C 317 (B (C 167 (L 1) (C 190 (L 2) (C 262 (L 0) (C 274 (F (C 69 (L 0) (C 111 (L 0) (C 153 (L 0) (C 159 (L 1) (C 164 (L 0) (C 168 (L 0) E))))))) E))))) E)))))) E)))) (C 241 (B (C 181 (L 1) (C 186 (B (C 132 (L 1) (C 178 (L 1) (C 324 (F (C 27 (L 1) (C 69 (L 1) (C 111 (F (C 164 (L 1) (C 168 (L 0) E))) (C 164 (L 1) (C 168 (L 0) E)))))) E)))) (C 191 (B (C 132 (L 1) (C 281 (L 2) (C 323 (L 1) E)))) (C 282 (F (C 27 (L 1) (C 69 (F (C 125 (L 1) (C 168 (L 1) E))) (C 111 (F (C 164 (L 1) (C 168 (L 0) E))) (C 153 (L 1) (C 159 (L 1) (C 164 (L 1) (C 168 (L 1) E)))))))) (C 324 (B (C 174 (L 1) (C 190 (L 1) (C 268 (L 0) (C 281 (B (C 174 (L 1) (C 189 (L 2) (C 219 (L 0) (C 225 (R 0 0) (C 231 (L 0) (C 273 (L 1) (C 315 (L 1) E)))))))) (C 316 (L 0) E)))))) E)))))) (C 283 (B (C 230 (B (C 174 (L 1) (C 180 (L 1) (C 191 (L 2) (C 222 (L 0) (C 317 (L 0) E)))))) (C 240 (B (C 181 (L 1) (C 184 (L 1) (C 190 (L 2) (C 232 (B (C 181 (L 1) (C 189 (L 2) (C 322 (L 1) E)))) (C 323 (B (C 174 (L 1) (C 189 (L 2) (C 231 (L 0) (C 267 (L 0) (C 273 (L 1) (C 315 (L 1) E))))))) E)))))) (C 324 (B (C 223 (L 0) (C 239 (B (C 174 (L 1) (C 183 (L 1) (C 189 (L 2) (C 231 (L 0) (C 273 (L 1) (C 315 (L 1) E))))))) (C 268 (L 0) (C 274 (BS (C 223 (L 0) (C 238 (L 0) (C 315 (L 1) E)))) (C 316 (FS (C 69 (L 2) (C 111 (L 0) (C 153 (L 0) (C 159 (L 0) (C 164 (L 0) (C 168 (L 0) E))))))) E)))))) E)))) (C 325 (B (C 223 (L 0) (C 240 (B (C 174 (L 1) (C 184 (L 1) (C 190 (L 1) (C 281 (B (C 174 (L 1) (C 177 (L 1) (C 189 (L 2) (C 225 (R 0 0) (C 231 (L 0) (C 273 (L 1) (C 315 (L 1) E)))))))) (C 316 (L 0) E)))))) (C 269 (F (C 69 (L 0) (C 111 (L 0) (C 153 (L 0) (C 159 (L 0) (C 164 (L 0) (C 168 (L 0) E))))))) (C 282 (B (C 223 (L 0) (C 226 (R 0 1) (C 239 (F (C 27 (L 1) (C 69 (L 1) (C 111 (L 0) (C 153 (L 2) (C 159 (L 1) (C 164 (L 1) (C 168 (L 1) E)))))))) (C 274 (R 0 2) (C 316 (R 0 3) E)))))) (C 317 (B (C 216 (L 0) (C 239 (L 0) (C 262 (L 0) (C 281 (F (C 69 (L 2) (C 111 (L 0) (C 153 (L 0) (C 159 (F (C 69 (L 0) (C 202 (L 0) (C 213 (L 0) (C 217 (L 1) E))))) (C 164 (L 0) (C 168 (L 0) E))))))) E))))) E)))))) E))))))
lemma h7_102 : BoundedPred (fun p => grid3Get g7_102 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_102 (by decide +kernel)

def s7_103 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 291), (false, 60), (false, 119)] s7_base
def g7_103 : Grid3 := toGrid3 s7_103
open Cert Kids in
def c7_103 : Cert := (B (C 230 (B (C 174 (L 2) (C 180 (L 2) (C 186 (L 2) (C 192 (L 1) (C 222 (B (C 167 (L 0) (C 186 (L 2) (C 192 (L 0) (C 214 (L 0) (C 311 (L 0) E)))))) (C 318 (L 0) E))))))) (C 235 (B (C 181 (L 2) (C 192 (F (C 33 (L 0) (C 127 (L 1) (C 169 (L 1) (C 175 (L 2) E))))) (C 325 (F (C 127 (L 0) (C 152 (L 0) (C 164 (L 1) (C 169 (L 0) (C 175 (L 2) E)))))) E)))) (C 241 (F (C 33 (L 0) (C 127 (L 0) (C 152 (L 2) (C 164 (L 1) (C 169 (L 1) (C 175 (L 2) E))))))) (C 283 (B (C 230 (B (C 174 (L 0) (C 180 (L 2) (C 191 (L 1) (C 222 (L 0) (C 317 (L 0) E)))))) (C 240 (F (C 33 (L 0) (C 127 (L 0) (C 152 (L 2) (C 164 (L 1) (C 169 (L 1) (C 175 (L 2) E))))))) (C 324 (L 0) E)))) (C 325 (F (C 127 (L 0) (C 152 (L 0) (C 164 (L 0) (C 169 (F (C 128 (L 0) (C 201 (L 0) (C 213 (L 1) (C 219 (L 0) (C 224 (L 2) E)))))) (C 175 (F (C 134 (L 0) (C 201 (L 0) (C 213 (L 0) (C 218 (L 1) (C 231 (L 2) E)))))) E)))))) E))))))
lemma h7_103 : BoundedPred (fun p => grid3Get g7_103 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_103 (by decide +kernel)

def s7_104 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 291), (false, 60)] s7_base
def g7_104 : Grid3 := toGrid3 s7_104
open Cert Kids in
def c7_104 : Cert := (F (C 26 (R 0 1) (C 68 (R 0 2) (C 103 (R 0 3) (C 115 (R 2 0) (C 119 (R 0 4) E))))))
lemma h7_104 : BoundedPred (fun p => grid3Get g7_104 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 5) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_103 (cacheOk_cons_pred h7_102 (cacheOk_cons_pred h7_101 (cacheOk_cons_pred h7_100 (cacheOk_cons_pred h7_71 cacheOk_nil))))) c7_104 (by decide +kernel)

def s7_105 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 291), (false, 102), (false, 61)] s7_base
def g7_105 : Grid3 := toGrid3 s7_105
open Cert Kids in
def c7_105 : Cert := (B (C 230 (B (C 174 (L 2) (C 180 (L 1) (C 186 (L 1) (C 192 (L 2) (C 222 (B (C 167 (L 0) (C 186 (L 1) (C 192 (L 0) (C 214 (L 0) (C 311 (L 0) E)))))) (C 318 (L 0) E))))))) (C 235 (B (C 181 (L 1) (C 192 (B (C 132 (L 1) (C 184 (L 1) (C 324 (FS (C 27 (L 2) (C 69 (F (C 124 (L 2) (C 168 (L 0) E))) (C 111 (L 2) (C 117 (F (C 27 (L 2) (C 168 (L 0) E))) (C 168 (L 0) E)))))) E)))) (C 325 (B (C 174 (L 1) (C 191 (R 0 0) (C 269 (F (C 69 (L 0) (C 111 (L 0) (C 117 (L 0) (C 153 (L 0) (C 164 (L 0) (C 168 (L 0) E))))))) (C 275 (BS (C 174 (L 1) (C 190 (L 1) (C 220 (L 0) (C 225 (BS (C 174 (L 0) (C 189 (L 1) (C 315 (L 0) E)))) (C 316 (L 0) E)))))) (C 317 (B (C 167 (L 0) (C 190 (L 2) (C 262 (L 0) (C 274 (L 0) E))))) E)))))) E)))) (C 241 (B (C 181 (L 1) (C 186 (B (C 132 (L 1) (C 178 (L 1) (C 324 (B (C 125 (L 1) (C 171 (L 0) (C 268 (B (C 118 (L 0) (C 164 (L 0) (C 225 (L 0) E)))) (C 274 (L 1) (C 316 (L 1) E)))))) E)))) (C 191 (F (C 27 (L 1) (C 69 (L 1) (C 111 (L 1) (C 117 (L 1) (C 168 (L 1) E)))))) (C 282 (B (C 181 (L 1) (C 190 (L 1) (C 226 (R 0 2) (C 232 (BS (C 181 (L 1) (C 189 (L 2) (C 322 (R 0 1) E)))) (C 323 (FS (C 27 (L 2) (C 69 (L 0) (C 111 (L 0) (C 117 (FS (C 27 (L 2) (C 153 (L 0) (C 168 (L 0) E)))) (C 153 (L 0) (C 164 (L 1) (C 168 (L 0) E)))))))) E)))))) (C 324 (B (C 174 (L 0) (C 190 (L 1) (C 268 (L 0) (C 281 (F (C 27 (L 0) (C 69 (F (C 124 (L 0) (C 168 (L 0) E))) (C 111 (FS (C 164 (L 1) (C 168 (L 0) E))) (C 117 (R 8 1) (C 153 (L 1) (C 164 (L 1) (C 168 (L 0) E)))))))) (C 316 (L 0) E)))))) E)))))) (C 283 (B (C 230 (B (C 174 (L 0) (C 180 (L 1) (C 191 (L 2) (C 222 (L 0) (C 317 (L 0) E)))))) (C 240 (B (C 181 (L 1) (C 184 (L 1) (C 190 (L 1) (C 232 (R 0 3) (C 323 (R 0 5) E)))))) (C 324 (B (C 223 (L 0) (C 239 (F (C 27 (L 1) (C 69 (L 1) (C 111 (L 0) (C 117 (R 2 4) (C 153 (L 2) (C 164 (L 1) (C 168 (L 1) E)))))))) (C 268 (L 0) (C 274 (BS (C 223 (L 0) (C 238 (R 0 1) (C 315 (L 0) E)))) (C 316 (L 0) E)))))) E)))) (C 325 (B (C 223 (L 0) (C 240 (B (C 174 (L 0) (C 184 (L 1) (C 190 (L 1) (C 281 (F (C 27 (L 0) (C 69 (R 2 6) (C 111 (F (C 164 (L 1) (C 168 (L 0) E))) (C 117 (R 6 1) (C 153 (L 1) (C 164 (L 1) (C 168 (L 0) E)))))))) (C 316 (L 0) E)))))) (C 269 (F (C 69 (L 0) (C 111 (L 0) (C 117 (L 0) (C 153 (L 0) (C 164 (L 0) (C 168 (L 0) E))))))) (C 282 (B (C 223 (L 0) (C 226 (R 0 2) (C 239 (F (C 27 (L 1) (C 69 (L 1) (C 111 (L 0) (C 117 (R 2 4) (C 153 (L 2) (C 164 (L 1) (C 168 (L 1) E)))))))) (C 274 (R 0 7) (C 316 (L 0) E)))))) (C 317 (F (C 69 (L 0) (C 111 (L 0) (C 117 (L 0) (C 153 (L 0) (C 164 (L 0) (C 168 (L 0) E))))))) E)))))) E))))))
lemma h7_105 : BoundedPred (fun p => grid3Get g7_105 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_105 (by decide +kernel)

def s7_106 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 291), (false, 102), (false, 152)] s7_base
def g7_106 : Grid3 := toGrid3 s7_106
open Cert Kids in
def c7_106 : Cert := (F (C 27 (L 1) (C 62 (F (C 118 (F (C 174 (L 0) (C 217 (F (C 181 (L 0) (C 225 (F (C 233 (L 2) (C 268 (L 0) (C 280 (L 2) E)))) (C 267 (F (C 181 (L 0) (C 226 (L 0) (C 317 (L 1) (C 322 (L 0) E))))) (C 273 (L 2) E))))) E))) (C 213 (L 1) (C 217 (B (C 230 (L 0) (C 235 (L 1) (C 241 (L 1) (C 283 (L 1) (C 325 (L 0) E)))))) E)))) (C 202 (L 0) (C 206 (L 1) (C 217 (B (C 230 (L 0) (C 235 (L 1) (C 241 (L 1) (C 283 (L 1) (C 325 (L 0) E)))))) E))))))
lemma h7_106 : BoundedPred (fun p => grid3Get g7_106 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_106 (by decide +kernel)

def s7_107 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 291), (false, 102), (false, 157)] s7_base
def g7_107 : Grid3 := toGrid3 s7_107
open Cert Kids in
def c7_107 : Cert := (B (C 230 (B (C 174 (L 2) (C 180 (L 1) (C 186 (L 1) (C 222 (L 2) (C 318 (L 0) E)))))) (C 235 (L 1) (C 241 (F (C 26 (L 1) (C 68 (B (C 181 (L 1) (C 186 (B (C 132 (L 1) (C 324 (L 1) E))) (C 282 (L 1) (C 324 (B (C 174 (L 0) (C 268 (L 2) (C 281 (L 1) (C 316 (L 2) E))))) E))))) (C 165 (F (C 26 (L 1) (C 217 (L 1) E))) (C 217 (L 1) E))))) (C 283 (B (C 230 (B (C 174 (L 2) (C 180 (L 1) (C 222 (L 0) (C 317 (L 0) E))))) (C 240 (L 1) (C 324 (B (C 223 (L 1) (C 239 (L 1) (C 268 (L 0) (C 274 (BS (C 223 (L 1) (C 238 (L 1) (C 315 (L 1) E)))) (C 316 (L 0) E)))))) E)))) (C 325 (B (C 223 (L 1) (C 240 (B (C 174 (L 1) (C 281 (L 1) (C 316 (L 0) E)))) (C 269 (L 0) (C 282 (B (C 223 (L 1) (C 226 (L 1) (C 239 (L 1) (C 274 (R 0 0) (C 316 (L 0) E)))))) (C 317 (L 0) E)))))) E))))))
lemma h7_107 : BoundedPred (fun p => grid3Get g7_107 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_107 (by decide +kernel)

def s7_108 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 291), (false, 102), (false, 168)] s7_base
def g7_108 : Grid3 := toGrid3 s7_108
open Cert Kids in
def c7_108 : Cert := (B (C 230 (L 2) (C 235 (B (C 181 (L 0) (C 192 (L 1) (C 325 (L 0) E)))) (C 241 (L 1) (C 283 (B (C 230 (L 2) (C 240 (L 1) (C 324 (L 0) E)))) (C 325 (L 0) E))))))
lemma h7_108 : BoundedPred (fun p => grid3Get g7_108 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_108 (by decide +kernel)

def s7_109 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 291), (false, 102)] s7_base
def g7_109 : Grid3 := toGrid3 s7_109
open Cert Kids in
def c7_109 : Cert := (F (C 26 (R 2 0) (C 61 (R 0 1) (C 152 (R 0 2) (C 157 (R 0 3) (C 168 (R 0 4) E))))))
lemma h7_109 : BoundedPred (fun p => grid3Get g7_109 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 5) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_108 (cacheOk_cons_pred h7_107 (cacheOk_cons_pred h7_106 (cacheOk_cons_pred h7_105 (cacheOk_cons_pred h7_76 cacheOk_nil))))) c7_109 (by decide +kernel)

def s7_110 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 291), (false, 108), (false, 25)] s7_base
def g7_110 : Grid3 := toGrid3 s7_110
open Cert Kids in
def c7_110 : Cert := (F (C 33 (L 0) (C 68 (B (C 230 (L 0) (C 235 (B (C 181 (L 0) (C 192 (L 1) (C 325 (L 2) E)))) (C 241 (B (C 181 (L 0) (C 186 (L 1) (C 191 (L 1) (C 282 (B (C 181 (L 0) (C 190 (L 1) (C 226 (L 0) (C 232 (BS (C 181 (L 0) (C 189 (L 1) (C 322 (L 0) E)))) (C 323 (L 0) E)))))) (C 324 (B (C 174 (L 0) (C 190 (L 1) (C 281 (L 0) E)))) E)))))) (C 283 (B (C 230 (L 0) (C 240 (B (C 181 (L 0) (C 184 (L 1) (C 190 (L 1) (C 232 (R 0 0) (C 323 (L 0) E)))))) (C 324 (F (C 76 (L 2) (C 118 (L 0) (C 124 (L 0) (C 153 (L 0) (C 175 (L 0) E)))))) E)))) (C 325 (B (C 223 (L 0) (C 240 (B (C 174 (L 0) (C 184 (L 1) (C 190 (L 1) (C 281 (L 0) E))))) (C 282 (F (C 76 (L 0) (C 118 (L 0) (C 124 (L 0) (C 153 (L 0) (C 175 (L 0) E)))))) E)))) E)))))) (C 81 (L 0) (C 152 (F (C 34 (L 0) (C 69 (L 1) (C 160 (L 0) (C 202 (L 0) (C 208 (L 1) (C 224 (L 0) E))))))) (C 175 (F (C 88 (L 0) (C 183 (L 0) (C 201 (L 0) (C 225 (L 1) (C 231 (L 2) E)))))) E))))))
lemma h7_110 : BoundedPred (fun p => grid3Get g7_110 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_110 (by decide +kernel)

def s7_111 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 291), (false, 108), (false, 67)] s7_base
def g7_111 : Grid3 := toGrid3 s7_111
open Cert Kids in
def c7_111 : Cert := (F (C 26 (F (C 34 (L 1) (C 76 (F (C 130 (L 0) (C 175 (B (C 230 (L 1) (C 235 (L 2) (C 241 (L 1) (C 283 (FS (C 183 (L 1) (C 225 (L 2) (C 231 (L 2) E)))) (C 325 (L 2) E)))))) E))) (C 82 (L 0) (C 118 (F (C 174 (L 0) (C 175 (FS (C 183 (F (C 191 (L 0) (C 223 (L 2) (C 226 (L 1) (C 238 (L 2) E))))) (C 223 (L 0) (C 225 (F (C 184 (L 1) (C 275 (L 2) (C 280 (L 2) E)))) (C 231 (L 2) E))))) E))) (C 130 (L 0) (C 153 (L 0) (C 175 (F (C 137 (L 0) (C 183 (L 0) (C 202 (L 0) (C 225 (L 1) (C 231 (L 2) E)))))) E)))))))) (C 117 (F (C 27 (F (C 83 (L 0) (C 175 (R 0 1) E))) (C 153 (F (C 209 (L 0) (C 217 (B (C 230 (L 0) (C 235 (L 0) (C 241 (L 2) (C 283 (R 2 0) (C 325 (L 0) E)))))) E))) (C 168 (FS (C 34 (L 0) (C 176 (B (C 230 (L 1) (C 235 (L 2) (C 241 (L 0) (C 283 (L 0) (C 325 (L 0) E)))))) (C 202 (L 0) (C 218 (B (C 230 (L 0) (C 235 (B (C 181 (L 0) (C 192 (L 1) (C 325 (L 0) E)))) (C 241 (L 1) (C 283 (L 1) (C 325 (L 1) E)))))) (C 224 (F (C 183 (F (C 191 (L 0) (C 233 (L 2) (C 239 (L 0) (C 268 (L 2) E))))) (C 267 (F (C 184 (L 2) (C 275 (L 2) (C 317 (L 2) (C 323 (L 1) E))))) (C 280 (L 2) E)))) E)))))) E)))) (C 123 (F (C 33 (L 0) (C 152 (F (C 34 (L 0) (C 160 (L 0) (C 202 (L 0) (C 208 (L 1) (C 224 (L 0) E)))))) (C 175 (F (C 183 (L 0) (C 201 (L 0) (C 225 (L 1) (C 231 (L 2) E))))) E)))) (C 152 (F (C 27 (L 1) (C 118 (F (C 174 (L 0) (C 217 (FS (C 181 (L 0) (C 225 (F (C 233 (L 2) (C 268 (L 0) (C 280 (L 2) E)))) (C 267 (F (C 181 (L 0) (C 226 (L 0) (C 317 (L 1) (C 322 (L 0) E))))) (C 273 (L 2) E))))) E))) (C 160 (F (C 215 (L 1) (C 217 (R 0 3) E))) (C 202 (L 0) (C 208 (L 1) (C 217 (R 0 2) E))))))) (C 168 (F (C 33 (L 0) (C 130 (L 0) (C 176 (F (C 137 (L 0) (C 184 (L 0) (C 201 (L 0) (C 219 (L 1) (C 231 (L 2) E)))))) (C 201 (L 1) (C 218 (B (C 230 (L 2) (C 235 (L 1) (C 241 (L 1) (C 283 (L 1) (C 325 (L 1) E)))))) (C 224 (F (C 137 (L 0) (C 183 (L 2) (C 267 (L 2) (C 280 (L 2) E))))) E))))))) E))))))
lemma h7_111 : BoundedPred (fun p => grid3Get g7_111 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_111 (by decide +kernel)

def s7_112 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 291), (false, 108), (false, 151)] s7_base
def g7_112 : Grid3 := toGrid3 s7_112
open Cert Kids in
def c7_112 : Cert := (B (C 230 (L 1) (C 235 (B (C 181 (L 1) (C 325 (B (C 174 (L 1) (C 269 (L 1) (C 275 (L 1) (C 317 (B (C 167 (L 2) (C 262 (L 0) (C 274 (L 1) E)))) E))))) E))) (C 241 (B (C 181 (L 1) (C 282 (FS (C 26 (L 1) (C 68 (F (C 27 (L 1) (C 118 (L 1) (C 124 (L 2) (C 160 (L 1) (C 217 (L 1) E)))))) (C 159 (L 1) (C 217 (L 1) E))))) (C 324 (BS (C 174 (L 2) (C 268 (L 2) (C 281 (B (C 174 (L 2) (C 219 (L 2) (C 225 (L 1) (C 231 (L 2) (C 273 (L 1) (C 315 (L 2) E))))))) (C 316 (L 2) E))))) E)))) (C 283 (B (C 230 (B (C 174 (L 2) (C 180 (L 1) (C 222 (L 1) (C 317 (L 1) E))))) (C 240 (R 0 0) (C 324 (B (C 223 (L 1) (C 239 (L 2) (C 268 (L 0) (C 274 (BS (C 223 (L 1) (C 238 (L 2) (C 315 (L 1) E)))) (C 316 (FS (C 68 (L 0) (C 159 (L 0) (C 201 (L 2) (C 207 (L 2) (C 213 (L 0) (C 217 (L 0) E))))))) E)))))) E)))) (C 325 (B (C 223 (L 1) (C 240 (R 0 1) (C 269 (L 0) (C 282 (B (C 223 (L 1) (C 226 (L 1) (C 239 (L 2) (C 274 (R 0 2) (C 316 (R 0 3) E)))))) (C 317 (B (C 216 (L 1) (C 239 (L 2) (C 262 (L 0) (C 281 (B (C 216 (L 1) (C 225 (L 2) (C 238 (L 2) (C 273 (B (C 216 (L 1) (C 218 (L 2) E))) E))))) E))))) E)))))) E))))))
lemma h7_112 : BoundedPred (fun p => grid3Get g7_112 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_112 (by decide +kernel)

def s7_113 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 291), (false, 108), (false, 164)] s7_base
def g7_113 : Grid3 := toGrid3 s7_113
open Cert Kids in
def c7_113 : Cert := (F (C 25 (F (C 33 (L 0) (C 75 (F (C 34 (L 1) (C 125 (L 1) (C 130 (L 0) (C 202 (L 0) (C 224 (L 1) E)))))) (C 81 (L 0) (C 201 (L 1) (C 224 (L 1) E)))))) (C 200 (L 1) (C 217 (L 1) E))))
lemma h7_113 : BoundedPred (fun p => grid3Get g7_113 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_113 (by decide +kernel)

def s7_114 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 291), (false, 108), (false, 168)] s7_base
def g7_114 : Grid3 := toGrid3 s7_114
open Cert Kids in
def c7_114 : Cert := (B (C 230 (L 2) (C 235 (B (C 181 (L 0) (C 192 (L 1) (C 325 (L 0) E)))) (C 241 (L 1) (C 283 (B (C 230 (L 2) (C 240 (L 1) (C 324 (L 0) E)))) (C 325 (L 0) E))))))
lemma h7_114 : BoundedPred (fun p => grid3Get g7_114 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_114 (by decide +kernel)

def s7_115 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 291), (false, 108)] s7_base
def g7_115 : Grid3 := toGrid3 s7_115
open Cert Kids in
def c7_115 : Cert := (F (C 25 (R 0 0) (C 67 (R 0 1) (C 151 (R 0 2) (C 164 (R 0 3) (C 168 (R 0 4) E))))))
lemma h7_115 : BoundedPred (fun p => grid3Get g7_115 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 5) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_114 (cacheOk_cons_pred h7_113 (cacheOk_cons_pred h7_112 (cacheOk_cons_pred h7_111 (cacheOk_cons_pred h7_110 cacheOk_nil))))) c7_115 (by decide +kernel)

def s7_116 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 291), (false, 119)] s7_base
def g7_116 : Grid3 := toGrid3 s7_116
open Cert Kids in
def c7_116 : Cert := (B (C 230 (B (C 174 (L 2) (C 180 (L 2) (C 186 (L 2) (C 192 (L 1) (C 222 (B (C 167 (L 1) (C 186 (L 2) (C 192 (L 0) (C 214 (B (C 160 (L 0) (C 192 (L 0) (C 304 (L 0) E)))) (C 311 (L 0) E)))))) (C 318 (L 0) E))))))) (C 235 (B (C 181 (L 2) (C 192 (L 1) (C 325 (F (C 127 (L 0) (C 151 (L 1) (C 157 (L 1) (C 169 (L 0) (C 175 (L 2) E)))))) E)))) (C 241 (F (C 32 (L 0) (C 127 (B (C 181 (L 2) (C 186 (L 2) (C 191 (L 1) (C 282 (L 0) (C 324 (L 0) E)))))) (C 151 (L 2) (C 157 (L 1) (C 169 (L 1) (C 175 (L 2) E))))))) (C 283 (B (C 230 (B (C 174 (B (C 131 (L 2) (C 142 (L 0) (C 215 (L 2) E)))) (C 180 (L 2) (C 191 (L 1) (C 222 (B (C 167 (L 1) (C 179 (L 0) (C 191 (L 1) (C 214 (L 0) E))))) (C 317 (L 0) E)))))) (C 240 (B (C 181 (L 2) (C 184 (L 1) (C 190 (L 1) (C 232 (L 2) (C 323 (L 0) E)))))) (C 324 (F (C 127 (L 0) (C 151 (L 0) (C 157 (L 0) (C 169 (L 0) (C 175 (L 0) E)))))) E)))) (C 325 (F (C 127 (F (C 135 (L 0) (C 151 (L 0) (C 157 (L 0) (C 170 (L 0) (C 182 (L 0) E)))))) (C 151 (L 0) (C 157 (L 0) (C 169 (L 0) (C 175 (F (C 134 (L 0) (C 200 (L 0) (C 206 (L 0) (C 218 (L 2) (C 231 (L 2) E)))))) E)))))) E))))))
lemma h7_116 : BoundedPred (fun p => grid3Get g7_116 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_116 (by decide +kernel)

def s7_117 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 291)] s7_base
def g7_117 : Grid3 := toGrid3 s7_117
open Cert Kids in
def c7_117 : Cert := (F (C 25 (R 0 0) (C 60 (R 0 1) (C 102 (R 0 2) (C 108 (R 0 3) (C 119 (R 0 4) E))))))
lemma h7_117 : BoundedPred (fun p => grid3Get g7_117 p = true) 11 :=
  chunk_sound (n := 7) (B := 11) (len := 5) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_116 (cacheOk_cons_pred h7_115 (cacheOk_cons_pred h7_109 (cacheOk_cons_pred h7_104 (cacheOk_cons_pred h7_99 cacheOk_nil))))) c7_117 (by decide +kernel)

def s7_118 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 326), (true, 272), (false, 25)] s7_base
def g7_118 : Grid3 := toGrid3 s7_118
open Cert Kids in
def c7_118 : Cert := (F (C 61 (F (C 69 (F (C 124 (L 0) (C 126 (B (C 222 (L 0) (C 241 (F (C 134 (L 0) (C 173 (L 0) (C 176 (L 0) (C 182 (L 2) E))))) E))) E))) (C 104 (L 0) (C 117 (L 0) (C 126 (B (C 216 (L 0) (C 222 (L 0) (C 241 (L 0) (C 264 (B (C 209 (L 0) (C 241 (F (C 134 (L 0) (C 153 (L 0) (C 176 (L 0) (C 182 (L 2) E))))) E))) E))))) E))))) (C 103 (F (C 62 (F (C 118 (L 0) (C 166 (L 0) (C 175 (L 0) E)))) (C 153 (L 0) (C 159 (L 2) (C 175 (L 0) E))))) (C 126 (F (C 134 (L 0) (C 152 (L 0) (C 176 (L 0) (C 182 (L 0) E))))) E))))
lemma h7_118 : BoundedPred (fun p => grid3Get g7_118 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_118 (by decide +kernel)

def s7_119 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 326), (true, 272), (false, 60)] s7_base
def g7_119 : Grid3 := toGrid3 s7_119
open Cert Kids in
def c7_119 : Cert := (F (C 26 (B (C 216 (L 0) (C 241 (F (C 69 (B (C 185 (L 2) (C 191 (L 1) (C 233 (L 0) E)))) (C 104 (L 0) (C 126 (L 0) E)))) E))) (C 68 (F (C 104 (FS (C 160 (L 0) (C 168 (L 0) E))) (C 119 (B (C 216 (L 0) (C 222 (L 0) (C 241 (F (C 127 (L 0) (C 153 (L 0) (C 169 (F (C 128 (L 0) (C 219 (L 0) (C 224 (L 0) E)))) (C 175 (F (C 134 (L 0) (C 218 (L 0) (C 231 (L 0) E)))) E))))) E)))) E))) (C 103 (F (C 69 (R 0 0) (C 111 (F (C 164 (L 0) (C 168 (B (C 216 (L 0) (C 222 (L 2) (C 241 (L 0) (C 264 (B (C 221 (L 2) (C 241 (L 0) E))) (C 311 (L 0) E)))))) E))) (C 153 (L 0) (C 159 (L 2) (C 164 (L 0) (C 168 (B (C 216 (L 1) (C 222 (L 2) (C 241 (L 0) (C 264 (L 0) (C 311 (L 0) E)))))) E))))))) (C 115 (F (C 26 (L 0) (C 123 (L 0) (C 152 (L 0) (C 165 (L 1) (C 168 (L 0) E)))))) (C 119 (F (C 127 (F (C 135 (F (C 143 (L 0) (C 152 (L 0) (C 164 (L 0) (C 189 (L 0) E))))) (C 152 (L 0) (C 164 (L 0) (C 170 (L 0) (C 182 (L 0) E)))))) (C 152 (L 0) (C 164 (L 0) (C 169 (B (C 216 (L 0) (C 222 (L 2) (C 241 (L 0) (C 264 (F (C 128 (L 0) (C 201 (L 0) (C 213 (L 0) (C 219 (L 0) (C 224 (L 1) E)))))) (C 311 (L 0) E)))))) (C 175 (F (C 134 (B (C 216 (L 0) (C 222 (L 2) (C 241 (L 0) (C 264 (L 0) (C 311 (L 0) E)))))) (C 201 (L 1) (C 213 (L 0) (C 218 (L 2) (C 231 (L 0) E)))))) E)))))) E))))))
lemma h7_119 : BoundedPred (fun p => grid3Get g7_119 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_119 (by decide +kernel)

def s7_120 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 326), (true, 272), (false, 102)] s7_base
def g7_120 : Grid3 := toGrid3 s7_120
open Cert Kids in
def c7_120 : Cert := (F (C 26 (L 0) (C 61 (B (C 216 (L 0) (C 222 (B (C 167 (L 0) (C 172 (L 1) (C 192 (L 0) (C 263 (L 2) (C 311 (L 0) E)))))) (C 241 (B (C 167 (L 0) (C 173 (L 1) (C 185 (L 0) (C 191 (L 0) (C 233 (L 0) E)))))) (C 264 (B (C 209 (L 0) (C 221 (L 0) (C 241 (B (C 160 (L 0) (C 172 (L 0) (C 185 (L 0) (C 191 (L 0) (C 233 (L 0) E)))))) E)))) (C 311 (L 0) E)))))) (C 152 (F (C 62 (L 1) (C 202 (L 1) (C 206 (L 1) (C 217 (L 1) E))))) (C 157 (B (C 216 (L 2) (C 222 (L 1) (C 241 (L 1) (C 264 (L 0) (C 311 (L 0) E)))))) (C 168 (F (C 176 (B (C 216 (L 0) (C 222 (L 2) (C 241 (L 0) (C 264 (L 0) (C 311 (L 0) E)))))) (C 201 (L 1) (C 206 (L 2) (C 218 (L 2) (C 224 (L 0) E)))))) E))))))
lemma h7_120 : BoundedPred (fun p => grid3Get g7_120 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_120 (by decide +kernel)

def s7_121 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 326), (true, 272), (false, 108)] s7_base
def g7_121 : Grid3 := toGrid3 s7_121
open Cert Kids in
def c7_121 : Cert := (B (C 216 (B (C 160 (L 2) (C 173 (L 2) (C 192 (L 1) (C 257 (F (C 25 (L 0) (C 67 (L 1) (C 151 (L 0) (C 164 (L 2) (C 168 (L 0) E)))))) E))))) (C 222 (F (C 25 (L 0) (C 67 (L 0) (C 151 (L 1) (C 164 (L 2) (C 168 (L 2) E)))))) (C 241 (F (C 25 (L 0) (C 67 (F (C 26 (L 0) (C 117 (L 0) (C 123 (L 0) (C 152 (L 2) (C 168 (L 0) E)))))) (C 151 (L 1) (C 164 (L 1) (C 168 (L 0) E)))))) (C 264 (F (C 25 (L 0) (C 67 (F (C 123 (L 0) (C 152 (L 0) (C 168 (L 0) E)))) (C 151 (L 0) (C 164 (L 1) (C 168 (L 0) E)))))) (C 311 (L 0) E))))))
lemma h7_121 : BoundedPred (fun p => grid3Get g7_121 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_121 (by decide +kernel)

def s7_122 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 326), (true, 272), (false, 119)] s7_base
def g7_122 : Grid3 := toGrid3 s7_122
open Cert Kids in
def c7_122 : Cert := (F (C 127 (B (C 216 (B (C 160 (L 1) (C 173 (L 2) (C 192 (L 0) (C 257 (L 0) (C 304 (L 0) E)))))) (C 222 (F (C 135 (F (C 143 (L 1) (C 151 (L 1) (C 157 (L 0) (C 189 (L 2) E))))) (C 151 (L 1) (C 157 (L 0) (C 170 (L 2) (C 182 (L 2) E)))))) (C 241 (L 0) (C 264 (F (C 135 (F (C 143 (L 0) (C 151 (L 0) (C 157 (L 0) (C 189 (L 0) E))))) (C 151 (L 0) (C 157 (L 0) (C 170 (L 0) (C 182 (L 0) E)))))) (C 311 (L 0) E)))))) (C 151 (L 0) (C 157 (L 0) (C 169 (F (C 128 (F (C 136 (L 0) (C 178 (L 0) (C 184 (FS (C 143 (L 0) (C 200 (L 1) (C 206 (L 2) (C 238 (L 0) E))))) (C 200 (L 1) (C 206 (L 2) (C 231 (L 1) E))))))) (C 200 (L 1) (C 206 (L 2) (C 219 (L 2) (C 224 (L 1) E)))))) (C 175 (F (C 134 (F (C 142 (F (C 185 (L 0) (C 200 (L 1) (C 206 (L 2) E)))) (C 184 (R 0 0) (C 190 (L 0) (C 200 (L 1) (C 206 (L 2) (C 219 (L 2) (C 238 (L 0) E)))))))) (C 200 (L 1) (C 206 (L 2) (C 218 (L 2) (C 231 (L 0) E)))))) E))))))
lemma h7_122 : BoundedPred (fun p => grid3Get g7_122 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_122 (by decide +kernel)

def s7_123 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 326), (true, 272)] s7_base
def g7_123 : Grid3 := toGrid3 s7_123
open Cert Kids in
def c7_123 : Cert := (F (C 25 (R 0 0) (C 60 (R 0 1) (C 102 (R 0 2) (C 108 (R 0 3) (C 119 (R 0 4) E))))))
lemma h7_123 : BoundedPred (fun p => grid3Get g7_123 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 5) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_122 (cacheOk_cons_pred h7_121 (cacheOk_cons_pred h7_120 (cacheOk_cons_pred h7_119 (cacheOk_cons_pred h7_118 cacheOk_nil))))) c7_123 (by decide +kernel)

def s7_124 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 326), (true, 290), (false, 25)] s7_base
def g7_124 : Grid3 := toGrid3 s7_124
open Cert Kids in
def c7_124 : Cert := (F (C 61 (F (C 69 (F (C 124 (FS (C 174 (L 0) (C 175 (F (C 183 (L 0) (C 223 (L 0) (C 225 (L 0) (C 231 (L 2) E))))) E))) (C 126 (F (C 134 (F (C 142 (L 0) (C 173 (L 0) (C 177 (L 0) (C 189 (L 0) E))))) (C 173 (L 0) (C 176 (L 0) (C 182 (F (C 141 (L 0) (C 222 (L 0) (C 225 (L 1) (C 238 (L 0) E))))) E))))) E))) (C 104 (F (C 160 (L 0) (C 166 (L 0) (C 175 (L 0) E)))) (C 117 (F (C 76 (R 0 0) (C 153 (L 0) (C 173 (L 0) (C 175 (L 0) E))))) (C 126 (B (C 223 (L 0) (C 234 (L 0) (C 240 (L 0) (C 282 (L 0) E))))) E))))) (C 103 (B (C 223 (L 0) (C 234 (L 0) (C 240 (B (C 174 (L 1) (C 185 (L 0) (C 190 (L 2) (C 281 (L 0) E))))) (C 282 (L 0) E))))) (C 126 (L 0) E))))
lemma h7_124 : BoundedPred (fun p => grid3Get g7_124 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_124 (by decide +kernel)

def s7_125 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 326), (true, 290), (false, 60)] s7_base
def g7_125 : Grid3 := toGrid3 s7_125
open Cert Kids in
def c7_125 : Cert := (F (C 26 (F (C 69 (FS (C 125 (B (C 234 (L 2) (C 240 (L 1) (C 282 (L 0) E)))) (C 126 (F (C 134 (F (C 142 (L 0) (C 174 (L 0) (C 177 (L 0) (C 189 (L 0) E))))) (C 174 (L 0) (C 176 (L 0) (C 182 (F (C 141 (L 0) (C 223 (L 0) (C 225 (L 1) (C 238 (L 0) E))))) E))))) E))) (C 104 (F (C 160 (L 0) (C 175 (L 0) E))) (C 126 (F (C 134 (L 0) (C 153 (L 0) (C 176 (L 0) (C 182 (L 0) E))))) E)))) (C 68 (F (C 27 (R 0 0) (C 104 (F (C 160 (F (C 216 (L 2) (C 217 (L 0) E))) (C 168 (F (C 176 (L 0) (C 209 (L 0) (C 218 (F (C 177 (L 0) (C 268 (L 0) (C 273 (L 0) E)))) (C 224 (F (C 183 (L 2) (C 267 (L 2) (C 280 (L 2) E)))) E))))) E))) (C 119 (F (C 127 (F (C 135 (L 0) (C 153 (L 0) (C 170 (L 0) (C 182 (B (C 223 (L 1) (C 234 (L 1) (C 240 (L 2) (C 282 (L 0) (C 317 (L 0) E)))))) E))))) (C 153 (L 0) (C 169 (F (C 128 (L 0) (C 202 (L 0) (C 219 (L 1) (C 224 (L 1) E))))) (C 175 (F (C 134 (B (C 223 (L 0) (C 234 (L 2) (C 240 (L 0) (C 282 (L 0) (C 317 (L 0) E)))))) (C 202 (L 0) (C 218 (L 1) (C 231 (L 2) E))))) E))))) E)))) (C 103 (B (C 223 (L 0) (C 234 (B (C 174 (L 1) (C 178 (L 1) (C 191 (L 2) (C 275 (B (C 174 (L 1) (C 190 (L 2) (C 219 (L 0) (C 225 (BS (C 174 (L 1) (C 189 (L 2) (C 315 (L 1) E)))) (C 316 (B (C 167 (L 1) (C 189 (L 2) (C 224 (L 0) (C 266 (L 1) E))))) E)))))) (C 317 (B (C 167 (L 1) (C 190 (L 2) (C 274 (B (C 167 (L 1) (C 189 (L 2) (C 218 (L 0) (C 224 (L 0) (C 266 (L 1) E)))))) E)))) E)))))) (C 240 (B (C 174 (L 1) (C 185 (L 1) (C 190 (L 1) (C 281 (B (C 174 (L 1) (C 178 (L 1) (C 189 (L 2) (C 225 (R 0 1) (C 231 (L 0) (C 273 (L 1) (C 315 (L 1) E)))))))) (C 316 (L 0) E)))))) (C 282 (B (C 223 (L 0) (C 227 (FS (C 27 (L 0) (C 69 (L 1) (C 111 (L 0) (C 153 (L 1) (C 159 (L 1) (C 164 (L 1) (C 168 (L 2) E)))))))) (C 239 (F (C 27 (L 1) (C 69 (L 1) (C 111 (L 0) (C 153 (L 2) (C 159 (L 1) (C 164 (L 1) (C 168 (L 1) E)))))))) (C 274 (B (C 223 (L 0) (C 238 (L 0) (C 315 (L 1) E)))) (C 316 (F (C 69 (L 2) (C 111 (L 0) (C 153 (L 0) (C 159 (L 0) (C 164 (L 0) (C 168 (L 0) E))))))) E)))))) (C 317 (B (C 216 (L 0) (C 239 (L 0) (C 281 (F (C 69 (L 2) (C 111 (L 0) (C 153 (L 0) (C 159 (F (C 69 (L 0) (C 202 (L 0) (C 213 (L 0) (C 217 (L 1) E))))) (C 164 (L 0) (C 168 (L 0) E))))))) E)))) E)))))) (C 115 (B (C 223 (L 0) (C 234 (F (C 26 (L 2) (C 123 (L 0) (C 152 (F (C 27 (L 0) (C 160 (L 0) (C 217 (L 2) E)))) (C 165 (L 1) (C 168 (L 1) E)))))) (C 240 (F (C 26 (F (C 76 (L 1) (C 153 (L 0) (C 175 (L 0) E)))) (C 123 (L 0) (C 152 (L 2) (C 165 (L 1) (C 168 (L 1) E)))))) (C 282 (B (C 223 (L 0) (C 227 (F (C 26 (L 0) (C 123 (L 0) (C 152 (L 1) (C 165 (L 1) (C 168 (L 2) E)))))) (C 239 (R 6 2) (C 274 (B (C 223 (B (C 167 (L 1) (C 173 (L 2) (C 189 (L 1) (C 215 (L 0) E))))) (C 238 (L 0) (C 315 (L 0) E)))) (C 316 (L 0) E)))))) (C 317 (L 0) E)))))) (C 119 (F (C 127 (L 0) (C 152 (L 0) (C 164 (L 0) (C 169 (F (C 128 (L 0) (C 201 (L 0) (C 213 (L 1) (C 219 (L 1) (C 224 (L 1) E)))))) (C 175 (F (C 134 (L 0) (C 201 (L 0) (C 213 (L 0) (C 218 (L 1) (C 231 (L 2) E)))))) E)))))) E))))))
lemma h7_125 : BoundedPred (fun p => grid3Get g7_125 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_125 (by decide +kernel)

def s7_126 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 326), (true, 290), (false, 102)] s7_base
def g7_126 : Grid3 := toGrid3 s7_126
open Cert Kids in
def c7_126 : Cert := (F (C 26 (F (C 62 (F (C 118 (F (C 174 (L 0) (C 175 (F (C 183 (L 0) (C 223 (L 0) (C 225 (L 0) (C 231 (L 2) E))))) E))) (C 175 (L 0) E))) (C 153 (L 0) (C 175 (L 0) E)))) (C 61 (B (C 223 (L 0) (C 234 (B (C 174 (L 0) (C 178 (L 1) (C 191 (F (C 27 (L 2) (C 69 (L 1) (C 111 (L 2) (C 117 (L 1) (C 168 (L 2) E)))))) (C 275 (B (C 174 (L 0) (C 190 (L 1) (C 219 (L 0) (C 225 (BS (C 174 (L 0) (C 189 (L 1) (C 315 (L 0) E)))) (C 316 (L 0) E)))))) (C 317 (B (C 167 (L 0) (C 190 (L 2) (C 274 (L 0) E)))) E)))))) (C 240 (B (C 174 (L 0) (C 185 (L 1) (C 190 (L 1) (C 281 (F (C 27 (L 0) (C 69 (FS (C 124 (L 0) (C 168 (L 0) E))) (C 111 (FS (C 164 (L 1) (C 168 (L 0) E))) (C 117 (R 6 0) (C 153 (L 1) (C 164 (L 1) (C 168 (L 0) E)))))))) (C 316 (L 0) E)))))) (C 282 (B (C 223 (L 0) (C 227 (B (C 174 (L 0) (C 177 (L 1) (C 190 (L 2) (C 219 (L 0) (C 316 (L 0) E)))))) (C 239 (B (C 174 (L 0) (C 178 (L 1) (C 183 (L 1) (C 189 (L 1) (C 231 (R 6 2) (C 273 (R 6 1) (C 315 (L 0) E)))))))) (C 274 (B (C 223 (L 0) (C 238 (R 0 0) (C 315 (L 0) E)))) (C 316 (L 0) E)))))) (C 317 (F (C 69 (L 0) (C 111 (L 0) (C 117 (L 0) (C 153 (L 0) (C 164 (L 0) (C 168 (L 0) E))))))) E)))))) (C 152 (F (C 27 (L 0) (C 62 (F (C 118 (F (C 174 (L 0) (C 217 (L 0) E))) (C 213 (L 1) (C 217 (L 0) E)))) (C 202 (L 2) (C 206 (L 1) (C 217 (L 0) E)))))) (C 157 (B (C 223 (L 1) (C 234 (L 1) (C 240 (B (C 174 (L 1) (C 281 (L 1) (C 316 (L 0) E)))) (C 282 (B (C 223 (L 1) (C 227 (L 1) (C 239 (L 1) (C 274 (B (C 223 (L 1) (C 238 (L 1) (C 315 (L 1) E)))) (C 316 (L 0) E)))))) (C 317 (L 0) E)))))) (C 168 (L 0) E))))))
lemma h7_126 : BoundedPred (fun p => grid3Get g7_126 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_126 (by decide +kernel)

def s7_127 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 326), (true, 290), (false, 108)] s7_base
def g7_127 : Grid3 := toGrid3 s7_127
open Cert Kids in
def c7_127 : Cert := (F (C 25 (F (C 68 (B (C 223 (L 0) (C 234 (B (C 174 (L 0) (C 178 (L 0) (C 191 (L 2) (C 275 (L 0) E))))) (C 240 (B (C 174 (L 0) (C 185 (L 1) (C 190 (L 1) (C 281 (L 0) E))))) (C 282 (FS (C 76 (L 0) (C 118 (L 0) (C 124 (L 0) (C 153 (L 0) (C 175 (L 0) E)))))) E))))) (C 152 (BS (C 223 (L 1) (C 234 (L 0) (C 240 (L 2) (C 282 (L 0) E))))) (C 175 (L 0) E)))) (C 67 (B (C 223 (L 0) (C 234 (B (C 174 (L 2) (C 178 (L 1) (C 191 (L 1) (C 275 (F (C 26 (L 2) (C 117 (F (C 27 (L 2) (C 153 (L 1) (C 168 (L 2) E)))) (C 123 (L 0) (C 152 (L 1) (C 168 (L 2) E)))))) (C 317 (L 2) E)))))) (C 240 (B (C 174 (L 2) (C 185 (L 1) (C 190 (L 1) (C 281 (F (C 26 (L 0) (C 117 (F (C 27 (L 0) (C 153 (L 1) (C 168 (L 0) E)))) (C 123 (L 0) (C 152 (L 1) (C 168 (L 0) E)))))) (C 316 (L 0) E)))))) (C 282 (F (C 26 (R 0 0) (C 117 (F (C 27 (L 0) (C 153 (L 0) (C 168 (L 0) E)))) (C 123 (L 0) (C 152 (B (C 223 (L 1) (C 227 (L 1) (C 239 (L 2) (C 274 (B (C 223 (L 1) (C 238 (L 2) (C 315 (L 1) E)))) (C 316 (L 0) E)))))) (C 168 (L 0) E)))))) (C 317 (L 0) E)))))) (C 151 (F (C 26 (R 0 1) (C 68 (F (C 27 (L 0) (C 118 (F (C 173 (L 0) (C 217 (L 0) E))) (C 124 (L 0) (C 160 (F (C 216 (L 2) (C 217 (L 0) E))) (C 202 (L 2) (C 217 (L 0) E))))))) (C 159 (F (C 27 (L 0) (C 69 (F (C 125 (L 0) (C 217 (L 0) E))) (C 202 (L 2) (C 213 (L 1) (C 217 (L 0) E)))))) (C 201 (L 2) (C 207 (L 1) (C 213 (L 1) (C 217 (L 0) E)))))))) (C 164 (F (C 25 (B (C 223 (L 2) (C 234 (L 1) (C 240 (L 1) (C 282 (L 0) E))))) (C 200 (L 2) (C 217 (L 0) E)))) (C 168 (L 0) E))))))
lemma h7_127 : BoundedPred (fun p => grid3Get g7_127 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_127 (by decide +kernel)

def s7_128 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 326), (true, 290), (false, 119)] s7_base
def g7_128 : Grid3 := toGrid3 s7_128
open Cert Kids in
def c7_128 : Cert := (F (C 127 (F (C 135 (L 0) (C 151 (L 0) (C 157 (L 0) (C 170 (L 0) (C 182 (L 0) E)))))) (C 151 (L 0) (C 157 (L 0) (C 169 (F (C 128 (L 0) (C 200 (L 0) (C 206 (L 1) (C 219 (L 1) (C 224 (L 1) E)))))) (C 175 (F (C 134 (L 0) (C 200 (L 0) (C 206 (L 0) (C 218 (L 1) (C 231 (L 2) E)))))) E))))))
lemma h7_128 : BoundedPred (fun p => grid3Get g7_128 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_128 (by decide +kernel)

def s7_129 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 326), (true, 290)] s7_base
def g7_129 : Grid3 := toGrid3 s7_129
open Cert Kids in
def c7_129 : Cert := (F (C 25 (R 0 0) (C 60 (R 0 1) (C 102 (R 0 2) (C 108 (R 0 3) (C 119 (R 0 4) E))))))
lemma h7_129 : BoundedPred (fun p => grid3Get g7_129 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 5) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_128 (cacheOk_cons_pred h7_127 (cacheOk_cons_pred h7_126 (cacheOk_cons_pred h7_125 (cacheOk_cons_pred h7_124 cacheOk_nil))))) c7_129 (by decide +kernel)

def s7_130 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 326), (true, 318)] s7_base
def g7_130 : Grid3 := toGrid3 s7_130
open Cert Kids in
def c7_130 : Cert := (B (C 265 (F (C 60 (F (C 68 (F (C 104 (L 0) (C 119 (B (C 209 (L 0) (C 240 (F (C 127 (L 0) (C 153 (L 0) (C 169 (L 1) (C 175 (L 0) E))))) E))) E))) (C 103 (B (C 209 (L 0) (C 215 (L 0) (C 240 (L 0) (C 257 (L 0) E))))) (C 115 (L 0) (C 119 (F (C 127 (L 0) (C 152 (L 0) (C 164 (L 0) (C 169 (L 0) (C 175 (F (C 134 (L 0) (C 201 (L 1) (C 213 (L 0) (C 218 (L 2) (C 231 (L 2) E)))))) E)))))) E))))) (C 102 (F (C 61 (L 0) (C 152 (L 0) (C 157 (L 0) (C 168 (L 0) E))))) (C 108 (F (C 67 (F (C 117 (L 0) (C 152 (L 0) (C 168 (L 0) E)))) (C 151 (L 0) (C 164 (L 0) (C 168 (L 0) E))))) (C 119 (B (C 209 (L 0) (C 215 (L 0) (C 240 (L 0) (C 257 (B (C 202 (L 0) (C 214 (L 0) (C 240 (L 0) (C 249 (B (C 213 (L 0) (C 240 (F (C 127 (L 0) (C 157 (L 0) (C 169 (L 1) (C 175 (L 0) E))))) E))) E))))) E))))) E))))) (C 289 (F (C 60 (F (C 68 (F (C 104 (FS (C 160 (L 0) (C 168 (F (C 176 (L 0) (C 209 (L 0) (C 218 (L 1) (C 224 (L 0) E))))) E))) (C 119 (F (C 127 (F (C 135 (L 0) (C 153 (L 0) (C 170 (L 0) (C 182 (L 0) E))))) (C 153 (L 0) (C 169 (F (C 128 (L 0) (C 202 (L 0) (C 219 (L 0) (C 224 (L 1) E))))) (C 175 (L 0) E))))) E))) (C 103 (F (C 69 (R 0 0) (C 111 (FS (C 164 (L 0) (C 168 (F (C 176 (L 0) (C 213 (L 0) (C 218 (L 1) (C 224 (L 0) E))))) E))) (C 153 (L 0) (C 159 (F (C 69 (L 0) (C 202 (L 0) (C 213 (L 0) (C 217 (L 0) E))))) (C 164 (L 0) (C 168 (L 0) E))))))) (C 115 (F (C 152 (L 0) (C 165 (L 0) (C 168 (L 0) E)))) (C 119 (B (C 216 (L 0) (C 233 (L 0) (C 239 (L 0) (C 281 (L 0) E))))) E))))) (C 102 (F (C 61 (F (C 69 (R 0 1) (C 111 (R 0 1) (C 117 (F (C 153 (L 0) (C 168 (F (C 176 (L 0) (C 202 (L 0) (C 218 (L 1) (C 224 (L 0) E))))) E))) (C 153 (L 0) (C 164 (L 0) (C 168 (L 0) E))))))) (C 152 (B (C 216 (L 1) (C 233 (L 1) (C 239 (L 2) (C 281 (L 0) E))))) (C 157 (B (C 216 (L 2) (C 233 (L 1) (C 239 (L 0) (C 281 (L 0) E))))) (C 168 (L 0) E))))) (C 108 (F (C 67 (B (C 216 (L 0) (C 233 (B (C 167 (L 2) (C 177 (L 1) (C 190 (L 0) (C 274 (L 0) E))))) (C 239 (L 0) (C 281 (L 0) E))))) (C 151 (B (C 216 (L 1) (C 233 (L 2) (C 239 (L 2) (C 281 (B (C 216 (L 1) (C 226 (L 1) (C 238 (L 2) (C 273 (B (C 216 (L 1) (C 219 (L 2) E))) E))))) E))))) (C 164 (L 0) (C 168 (L 0) E))))) (C 119 (B (C 216 (L 0) (C 233 (L 0) (C 239 (L 0) (C 281 (B (C 216 (L 0) (C 226 (L 0) (C 238 (L 0) (C 273 (L 0) E))))) E))))) E))))) E)))
lemma h7_130 : BoundedPred (fun p => grid3Get g7_130 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_130 (by decide +kernel)

def s7_131 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334), (true, 326)] s7_base
def g7_131 : Grid3 := toGrid3 s7_131
open Cert Kids in
def c7_131 : Cert := (B (C 272 (R 0 0) (C 290 (R 0 1) (C 318 (R 0 2) E))))
lemma h7_131 : BoundedPred (fun p => grid3Get g7_131 p = true) 11 :=
  chunk_sound (n := 7) (B := 11) (len := 3) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_130 (cacheOk_cons_pred h7_129 (cacheOk_cons_pred h7_123 cacheOk_nil))) c7_131 (by decide +kernel)

def s7_132 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52), (true, 334)] s7_base
def g7_132 : Grid3 := toGrid3 s7_132
open Cert Kids in
def c7_132 : Cert := (B (C 279 (R 0 0) (C 291 (R 0 1) (C 326 (R 0 2) E))))
lemma h7_132 : BoundedPred (fun p => grid3Get g7_132 p = true) 12 :=
  chunk_sound (n := 7) (B := 12) (len := 3) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_131 (cacheOk_cons_pred h7_117 (cacheOk_cons_pred h7_98 cacheOk_nil))) c7_132 (by decide +kernel)

def s7_133 : List Pt := filterPath 7 [(false, 8), (false, 16), (false, 52)] s7_base
def g7_133 : Grid3 := toGrid3 s7_133
open Cert Kids in
def c7_133 : Cert := (B (C 286 (R 0 0) (C 292 (R 0 1) (C 334 (R 0 2) E))))
lemma h7_133 : BoundedPred (fun p => grid3Get g7_133 p = true) 13 :=
  chunk_sound (n := 7) (B := 13) (len := 3) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_132 (cacheOk_cons_pred h7_88 (cacheOk_cons_pred h7_47 cacheOk_nil))) c7_133 (by decide +kernel)

def s7_134 : List Pt := filterPath 7 [(false, 8), (false, 16)] s7_base
def g7_134 : Grid3 := toGrid3 s7_134
open Cert Kids in
def c7_134 : Cert := (F (C 24 (R 0 0) (C 52 (R 0 1) (C 70 (R 1 1) E))))
lemma h7_134 : BoundedPred (fun p => grid3Get g7_134 p = true) 14 :=
  chunk_sound (n := 7) (B := 14) (len := 2) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_133 (cacheOk_cons_pred h7_21 cacheOk_nil)) c7_134 (by decide +kernel)

def s7_135 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 230)] s7_base
def g7_135 : Grid3 := toGrid3 s7_135
open Cert Kids in
def c7_135 : Cert := (B (C 174 (B (C 118 (L 2) (C 145 (R 11 0) (C 313 (R 10 1) E)))) (C 194 (R 11 2) (C 320 (R 10 3) E))))
lemma h7_135 : BoundedPred (fun p => grid3Get g7_135 p = true) 12 :=
  chunk_sound (n := 7) (B := 12) (len := 4) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_58 (cacheOk_cons_pred h7_36 (cacheOk_cons_pred h7_4 (cacheOk_cons_pred h7_1 cacheOk_nil)))) c7_135 (by decide +kernel)

def s7_136 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 243), (false, 17)] s7_base
def g7_136 : Grid3 := toGrid3 s7_136
open Cert Kids in
def c7_136 : Cert := (F (C 25 (F (C 33 (L 0) (C 61 (F (C 34 (L 0) (C 69 (F (C 124 (F (C 132 (L 0) (C 174 (L 0) (C 175 (L 0) E)))) (C 126 (FS (C 134 (F (C 142 (F (C 173 (L 1) (C 178 (L 1) E))) (C 173 (L 1) (C 177 (L 2) (C 189 (L 2) E))))) (C 173 (L 1) (C 176 (F (C 135 (L 2) (C 226 (L 2) (C 231 (L 2) E)))) (C 182 (L 2) E))))) E))) (C 104 (L 0) (C 117 (F (C 34 (L 0) (C 76 (L 1) (C 153 (L 0) (C 173 (L 1) (C 175 (L 0) E)))))) (C 126 (F (C 134 (F (C 142 (L 0) (C 153 (L 2) (C 166 (L 2) (C 177 (L 2) (C 189 (L 2) E)))))) (C 153 (L 0) (C 166 (L 0) (C 176 (R 0 2) (C 182 (L 2) E)))))) E)))))) (C 80 (L 0) (C 103 (F (C 34 (L 0) (C 62 (L 0) (C 153 (L 0) (C 159 (L 1) (C 175 (L 0) E)))))) (C 126 (F (C 40 (L 0) (C 87 (L 0) (C 134 (F (C 94 (L 2) (C 142 (L 0) (C 152 (L 2) (C 177 (L 2) (C 189 (L 2) E)))))) (C 152 (L 0) (C 176 (L 1) (C 182 (L 2) E))))))) E)))))) (C 60 (R 0 0) (C 73 (F (C 32 (L 0) (C 102 (F (C 33 (L 0) (C 110 (F (C 34 (L 0) (C 118 (L 0) (C 153 (L 0) (C 165 (L 1) (C 175 (L 0) E)))))) (C 152 (L 1) (C 158 (L 1) (C 175 (L 2) E)))))) (C 126 (B (C 181 (L 1) (C 187 (L 2) (C 193 (L 1) (C 235 (L 0) (C 326 (L 0) E)))))) E)))) (C 102 (R 0 1) (C 119 (F (C 32 (L 0) (C 80 (B (C 181 (L 1) (C 187 (L 1) (C 193 (L 1) (C 235 (L 0) (C 326 (L 0) E)))))) (C 127 (B (C 181 (L 2) (C 187 (L 2) (C 193 (L 1) (C 235 (B (C 181 (L 2) (C 192 (L 1) (C 325 (L 0) E)))) (C 326 (F (C 87 (L 0) (C 135 (F (C 94 (L 1) (C 151 (L 0) (C 171 (L 0) (C 189 (L 0) E))))) (C 151 (L 0) (C 170 (L 0) (C 182 (L 2) E)))))) E)))))) (C 151 (L 1) (C 169 (B (C 181 (L 2) (C 187 (B (C 132 (L 0) (C 144 (L 1) (C 326 (B (C 143 (L 1) (C 270 (L 0) (C 276 (L 0) (C 318 (L 0) E))))) E)))) (C 193 (L 1) (C 235 (B (C 181 (L 2) (C 192 (L 1) (C 325 (L 0) E)))) (C 326 (F (C 80 (L 0) (C 128 (L 0) (C 200 (L 0) (C 219 (L 0) (C 224 (L 2) E)))))) E)))))) (C 175 (F (C 39 (L 0) (C 87 (L 0) (C 134 (B (C 187 (L 2) (C 193 (L 2) (C 235 (L 2) (C 326 (L 2) E))))) (C 200 (L 1) (C 218 (L 2) (C 231 (L 0) E))))))) E))))))) E))))))
lemma h7_136 : BoundedPred (fun p => grid3Get g7_136 p = true) 11 :=
  chunk_sound (n := 7) (B := 11) (len := 2) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_33 (cacheOk_cons_pred h7_32 cacheOk_nil)) c7_136 (by decide +kernel)

def s7_137 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 243), (false, 59), (false, 18)] s7_base
def g7_137 : Grid3 := toGrid3 s7_137
open Cert Kids in
def c7_137 : Cert := (F (C 26 (F (C 34 (L 1) (C 69 (F (C 125 (L 0) (C 126 (F (C 134 (F (C 142 (F (C 174 (L 2) (C 178 (L 1) E))) (C 174 (L 2) (C 177 (L 2) (C 189 (L 2) E))))) (C 174 (L 0) (C 176 (F (C 135 (L 2) (C 226 (L 2) (C 231 (L 2) E)))) (C 182 (L 2) E))))) E))) (C 81 (L 0) (C 104 (L 0) (C 126 (F (C 88 (L 0) (C 134 (F (C 95 (L 0) (C 142 (L 0) (C 153 (L 2) (C 177 (L 2) (C 189 (L 2) E)))))) (C 153 (L 0) (C 176 (F (C 88 (L 0) (C 135 (L 2) (C 226 (L 2) (C 231 (L 2) E))))) (C 182 (L 2) E)))))) E)))))) (C 68 (R 0 0) (C 74 (F (C 33 (L 0) (C 103 (F (C 34 (L 0) (C 111 (L 0) (C 153 (L 0) (C 159 (L 1) (C 175 (L 0) E)))))) (C 126 (F (C 40 (L 0) (C 134 (F (C 142 (L 0) (C 152 (L 2) (C 177 (L 2) (C 189 (L 2) E))))) (C 152 (L 0) (C 176 (F (C 40 (L 0) (C 135 (L 2) (C 226 (L 2) (C 231 (L 2) E))))) (C 182 (L 2) E)))))) E)))) (C 103 (R 0 1) (C 119 (B (C 181 (L 2) (C 187 (B (C 132 (L 2) (C 144 (B (C 83 (L 1) (C 88 (B (C 34 (L 1) (C 325 (F (C 127 (L 1) (C 169 (L 1) (C 175 (L 1) E)))) E))) (C 136 (L 1) (C 325 (L 2) E))))) (C 326 (F (C 127 (L 2) (C 169 (L 1) (C 175 (F (C 134 (L 1) (C 218 (L 2) E))) E)))) E)))) (C 193 (F (C 33 (L 0) (C 81 (L 1) (C 127 (L 1) (C 169 (B (C 132 (L 1) (C 138 (L 1) (C 143 (L 1) (C 234 (L 1) (C 325 (L 2) E)))))) (C 175 (B (C 138 (F (C 88 (L 0) (C 218 (L 1) E))) (C 143 (L 1) (C 234 (L 2) (C 325 (L 2) E))))) E)))))) (C 235 (B (C 181 (L 2) (C 192 (F (C 33 (L 0) (C 81 (L 0) (C 127 (L 1) (C 169 (L 1) (C 175 (L 2) E)))))) (C 325 (F (C 127 (L 0) (C 152 (L 0) (C 169 (L 0) (C 175 (L 2) E))))) E)))) (C 326 (F (C 127 (F (C 135 (L 0) (C 152 (L 0) (C 170 (L 0) (C 182 (L 2) E))))) (C 152 (L 0) (C 169 (L 2) (C 175 (F (C 134 (L 2) (C 218 (L 2) (C 231 (L 2) E)))) E))))) E)))))) E))))))
lemma h7_137 : BoundedPred (fun p => grid3Get g7_137 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 2) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_29 (cacheOk_cons_pred h7_28 cacheOk_nil)) c7_137 (by decide +kernel)

def s7_138 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 243), (false, 59), (false, 102)] s7_base
def g7_138 : Grid3 := toGrid3 s7_138
open Cert Kids in
def c7_138 : Cert := (F (C 19 (R 2 1) (C 110 (R 2 0) (C 152 (B (C 181 (L 1) (C 235 (B (C 181 (L 1) (C 325 (F (C 20 (L 1) (C 111 (F (C 167 (L 0) (C 210 (FS (C 174 (L 0) (C 218 (L 1) (C 260 (L 0) (C 266 (L 2) E))))) E))) (C 210 (L 1) E)))) E))) (C 326 (F (C 20 (L 1) (C 111 (F (C 167 (L 0) (C 210 (B (C 174 (L 0) (C 234 (R 0 2) (C 270 (L 2) (C 276 (F (C 174 (L 0) (C 218 (L 2) (C 260 (L 0) (C 266 (L 2) E))))) (C 318 (L 0) E)))))) E))) (C 207 (L 1) (C 210 (F (C 27 (L 0) (C 218 (L 0) (C 256 (L 1) (C 260 (L 1) (C 266 (L 2) E)))))) E))))) E)))) (C 158 (F (C 19 (L 1) (C 210 (F (C 26 (L 1) (C 218 (F (C 33 (L 1) (C 226 (L 2) (C 261 (L 1) (C 273 (L 1) E))))) (C 260 (F (C 26 (L 1) (C 219 (L 1) (C 310 (L 1) (C 315 (L 1) E))))) (C 266 (L 1) E))))) E))) (C 161 (F (C 26 (L 1) (C 169 (F (C 33 (L 1) (C 177 (B (C 187 (L 0) (C 193 (L 1) (C 235 (L 2) (C 326 (L 0) E))))) (C 207 (L 1) (C 212 (B (C 181 (F (C 33 (L 1) (C 220 (L 2) (C 256 (L 1) (C 262 (L 1) (C 268 (L 2) E)))))) (C 187 (F (C 33 (L 1) (C 178 (L 2) (C 220 (L 1) (C 256 (L 1) (C 262 (L 1) (C 268 (L 1) (C 273 (L 0) E)))))))) (C 193 (L 1) (C 235 (B (C 181 (L 1) (C 192 (L 1) (C 325 (L 0) E)))) (C 326 (L 0) E)))))) (C 224 (B (C 187 (L 0) (C 193 (L 2) (C 235 (L 2) (C 326 (L 2) E))))) E)))))) (C 207 (L 1) (C 211 (F (C 26 (L 1) (C 170 (B (C 181 (L 2) (C 187 (B (C 132 (L 2) (C 326 (L 0) E))) (C 193 (L 1) (C 235 (L 1) (C 326 (L 0) E)))))) (C 256 (L 1) (C 261 (F (C 26 (L 1) (C 171 (B (C 181 (L 2) (C 187 (L 1) (C 193 (L 1) (C 235 (L 1) (C 326 (L 0) E)))))) (C 305 (L 1) (C 311 (L 1) (C 315 (L 1) E)))))) (C 266 (B (C 181 (L 0) (C 187 (L 1) (C 193 (L 1) (C 235 (L 1) (C 326 (L 2) E)))))) E)))))) (C 217 (F (C 33 (L 1) (C 176 (B (C 187 (L 2) (C 193 (L 2) (C 235 (L 2) (C 326 (L 2) E))))) (C 256 (L 1) (C 260 (F (C 33 (L 1) (C 177 (L 2) (C 268 (F (C 33 (L 1) (C 178 (L 2) (C 305 (L 1) (C 311 (L 1) (C 322 (L 1) E)))))) (C 305 (L 1) (C 310 (F (C 33 (L 1) (C 178 (L 1) (C 269 (L 1) E)))) (C 316 (L 1) (C 322 (L 1) E)))))))) (C 273 (L 2) E)))))) E)))))) E))))))
lemma h7_138 : BoundedPred (fun p => grid3Get g7_138 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 2) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_40 (cacheOk_cons_pred h7_39 cacheOk_nil)) c7_138 (by decide +kernel)

def s7_139 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 243), (false, 59), (false, 112), (false, 25)] s7_base
def g7_139 : Grid3 := toGrid3 s7_139
open Cert Kids in
def c7_139 : Cert := (F (C 33 (L 0) (C 75 (F (C 34 (L 0) (C 125 (L 0) (C 127 (F (C 135 (F (C 143 (L 2) (C 153 (L 2) (C 178 (L 1) (C 189 (L 2) E))))) (C 153 (L 0) (C 177 (L 1) (C 182 (L 2) E))))) (C 153 (L 0) (C 175 (F (C 134 (L 2) (C 225 (F (C 135 (L 2) (C 275 (L 1) E))) (C 231 (L 0) E)))) E)))))) (C 81 (L 0) (C 127 (B (C 181 (L 0) (C 187 (L 2) (C 193 (L 1) (C 235 (L 0) (C 326 (L 0) E)))))) (C 152 (L 1) (C 175 (L 1) E)))))))
lemma h7_139 : BoundedPred (fun p => grid3Get g7_139 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_139 (by decide +kernel)

def s7_140 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 243), (false, 59), (false, 112), (false, 120)] s7_base
def g7_140 : Grid3 := toGrid3 s7_140
open Cert Kids in
def c7_140 : Cert := (F (C 32 (L 0) (C 128 (B (C 181 (L 2) (C 187 (L 2) (C 193 (L 1) (C 235 (L 0) (C 326 (F (C 136 (L 0) (C 151 (B (C 174 (L 1) (C 234 (L 0) (C 270 (L 0) (C 276 (L 0) (C 318 (L 0) E)))))) (C 164 (L 0) (C 182 (L 2) E))))) E)))))) (C 151 (F (C 33 (L 0) (C 159 (B (C 181 (L 0) (C 235 (F (C 34 (L 0) (C 167 (L 1) (C 212 (L 1) (C 224 (L 0) E))))) (C 326 (F (C 167 (L 0) (C 212 (L 0) (C 224 (L 0) E)))) E)))) (C 207 (L 1) (C 212 (F (C 33 (L 1) (C 173 (L 1) (C 220 (L 1) (C 256 (L 1) (C 262 (L 1) (C 268 (L 1) (C 273 (L 1) E)))))))) (C 224 (B (C 187 (L 0) (C 235 (L 0) (C 326 (L 0) E)))) E)))))) (C 163 (B (C 181 (B (C 138 (BS (C 82 (B (C 46 (L 1) (C 319 (L 0) E))) (C 95 (L 1) (C 130 (L 1) (C 319 (L 0) E))))) (C 144 (BS (C 89 (L 1) (C 136 (L 1) (C 318 (L 0) E)))) (C 173 (L 2) (C 319 (L 0) E))))) (C 187 (B (C 132 (R 0 0) (C 144 (B (C 83 (L 0) (C 88 (BS (C 34 (L 1) (C 325 (L 0) E))) (C 136 (L 1) (C 325 (L 0) E))))) (C 326 (B (C 143 (L 0) (C 270 (B (C 143 (L 0) (C 214 (L 2) (C 227 (L 1) (C 311 (L 0) E))))) (C 276 (L 0) (C 318 (L 0) E))))) E)))) (C 193 (B (C 132 (R 0 1) (C 138 (B (C 83 (L 0) (C 88 (R 0 2) (C 130 (L 1) (C 325 (L 0) E))))) (C 143 (L 1) (C 234 (L 1) (C 325 (L 0) E)))))) (C 235 (B (C 181 (L 2) (C 192 (L 1) (C 325 (L 0) E)))) (C 326 (L 0) E)))))) (C 175 (B (C 187 (F (C 39 (L 1) (C 135 (L 2) (C 200 (L 0) (C 212 (F (C 39 (L 1) (C 136 (L 2) (C 220 (L 2) (C 249 (L 0) (C 262 (L 2) (C 268 (L 2) (C 274 (L 2) E)))))))) (C 225 (L 2) E)))))) (C 193 (B (C 138 (B (C 88 (B (C 325 (F (C 212 (L 0) (C 225 (L 0) E))) E)) (C 325 (L 0) E))) (C 143 (L 1) (C 234 (L 2) (C 325 (L 2) E))))) (C 235 (L 2) (C 326 (F (C 135 (L 2) (C 183 (L 2) (C 200 (L 0) (C 212 (L 2) (C 225 (L 2) (C 231 (L 0) E))))))) E))))) E))))))
lemma h7_140 : BoundedPred (fun p => grid3Get g7_140 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_140 (by decide +kernel)

def s7_141 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 243), (false, 59), (false, 112), (false, 151)] s7_base
def g7_141 : Grid3 := toGrid3 s7_141
open Cert Kids in
def c7_141 : Cert := (F (C 26 (L 1) (C 159 (B (C 181 (L 1) (C 235 (B (C 181 (L 1) (C 325 (F (C 27 (L 0) (C 167 (L 0) (C 211 (L 1) (C 217 (L 0) E))))) E))) (C 326 (F (C 27 (L 0) (C 167 (L 0) (C 211 (F (C 27 (L 0) (C 219 (L 0) (C 261 (L 1) (C 266 (L 2) E))))) (C 217 (F (C 225 (L 0) (C 260 (L 2) (C 273 (L 0) E)))) E))))) E)))) (C 207 (L 1) (C 211 (F (C 26 (L 1) (C 219 (F (C 33 (L 1) (C 227 (L 2) (C 256 (L 1) (C 262 (L 1) (C 273 (L 1) E)))))) (C 256 (L 1) (C 261 (L 1) (C 266 (L 1) E)))))) (C 217 (B (C 181 (L 0) (C 187 (B (C 132 (L 0) (C 326 (L 0) E))) (C 235 (L 1) (C 326 (L 0) E))))) E))))))
lemma h7_141 : BoundedPred (fun p => grid3Get g7_141 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_141 (by decide +kernel)

def s7_142 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 243), (false, 59), (false, 112), (false, 162)] s7_base
def g7_142 : Grid3 := toGrid3 s7_142
open Cert Kids in
def c7_142 : Cert := (F (C 25 (F (C 33 (L 0) (C 75 (F (C 34 (L 0) (C 125 (L 1) (C 128 (F (C 136 (L 1) (C 174 (L 1) (C 178 (L 1) (C 184 (L 2) (C 231 (L 2) E)))))) (C 224 (B (C 187 (L 0) (C 193 (L 1) (C 235 (L 2) (C 326 (L 1) E))))) E))))) (C 81 (L 0) (C 128 (L 1) (C 224 (L 1) E)))))) (C 121 (B (C 181 (L 2) (C 187 (B (C 132 (L 2) (C 144 (L 1) (C 326 (B (C 143 (L 1) (C 270 (L 0) (C 276 (L 0) (C 318 (L 0) E))))) E)))) (C 193 (B (C 132 (L 1) (C 138 (L 1) (C 143 (L 1) (C 234 (L 1) (C 325 (L 0) E)))))) (C 235 (L 1) (C 326 (F (C 129 (L 0) (C 171 (L 0) (C 177 (F (C 136 (L 0) (C 200 (L 0) (C 213 (L 2) (C 231 (L 2) E))))) (C 200 (L 0) (C 213 (L 0) (C 224 (L 2) E))))))) E)))))) (C 200 (L 1) (C 212 (F (C 25 (F (C 33 (L 0) (C 75 (F (C 34 (L 1) (C 125 (L 1) (C 129 (L 1) (C 273 (L 1) E))))) (C 81 (F (C 40 (L 0) (C 124 (L 0) (C 136 (L 0) E)))) (C 129 (L 1) (C 273 (L 1) E)))))) (C 122 (F (C 32 (L 0) (C 172 (L 1) (C 178 (L 2) (C 249 (L 0) (C 273 (L 2) E)))))) (C 249 (L 1) (C 262 (F (C 25 (F (C 33 (L 0) (C 75 (F (C 34 (L 0) (C 125 (L 1) (C 130 (L 0) (C 322 (L 0) E))))) (C 81 (F (C 40 (L 0) (C 124 (L 0) (C 137 (L 0) E)))) (C 322 (L 1) E))))) (C 298 (L 1) (C 315 (L 1) E)))) (C 266 (F (C 32 (L 1) (C 129 (L 2) (C 274 (L 2) (C 298 (L 1) (C 311 (L 2) (C 316 (F (C 32 (F (C 40 (L 0) (C 82 (F (C 132 (L 0) (C 136 (L 0) E))) (C 88 (L 0) (C 136 (L 1) E))))) (C 129 (L 1) (C 275 (L 1) E)))) (C 322 (L 1) E)))))))) E)))))) (C 217 (B (C 181 (B (C 138 (B (C 82 (L 0) (C 95 (F (C 32 (L 0) (C 128 (L 0) (C 261 (L 0) (C 267 (L 0) E))))) (C 130 (L 0) (C 319 (L 0) E))))) (C 144 (B (C 89 (F (C 32 (L 0) (C 128 (L 0) (C 261 (L 1) (C 267 (L 1) E))))) (C 136 (L 0) (C 318 (L 0) E)))) (C 319 (L 2) E)))) (C 187 (B (C 132 (L 0) (C 144 (F (C 32 (L 0) (C 128 (L 2) (C 225 (L 2) (C 261 (L 1) (C 267 (L 1) (C 273 (L 1) E))))))) (C 326 (B (C 143 (L 2) (C 270 (L 2) (C 276 (L 2) (C 318 (L 2) E))))) E)))) (C 193 (F (C 32 (L 1) (C 128 (L 1) (C 225 (L 2) (C 261 (B (C 132 (B (C 89 (L 0) (C 318 (L 0) E))) (C 138 (L 1) (C 143 (L 1) (C 234 (L 1) (C 325 (L 1) E)))))) (C 267 (F (C 32 (L 1) (C 128 (L 2) (C 310 (B (C 132 (B (C 89 (L 0) (C 318 (L 0) E))) (C 138 (L 1) (C 143 (L 0) (C 234 (L 1) (C 325 (L 0) E)))))) (C 322 (L 1) E))))) (C 273 (L 2) E))))))) (C 235 (B (C 181 (B (C 131 (L 1) (C 143 (L 0) (C 318 (L 0) E)))) (C 192 (B (C 132 (L 0) (C 136 (L 1) (C 142 (L 1) (C 184 (L 1) (C 324 (L 0) E)))))) (C 325 (L 2) E)))) (C 326 (L 2) E)))))) E))))))
lemma h7_142 : BoundedPred (fun p => grid3Get g7_142 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_142 (by decide +kernel)

def s7_143 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 243), (false, 59), (false, 112), (false, 168)] s7_base
def g7_143 : Grid3 := toGrid3 s7_143
open Cert Kids in
def c7_143 : Cert := (F (C 32 (L 0) (C 127 (B (C 181 (F (C 39 (L 0) (C 135 (L 2) (C 200 (L 1) (C 212 (L 2) E))))) (C 187 (F (C 39 (L 1) (C 135 (L 2) (C 177 (L 2) (C 200 (L 0) (C 212 (L 2) E)))))) (C 193 (F (C 39 (L 0) (C 135 (L 2) (C 177 (L 1) (C 183 (L 2) (C 212 (L 2) (C 231 (L 2) E))))))) (C 235 (B (C 181 (L 2) (C 192 (L 0) (C 325 (L 2) E)))) (C 326 (B (C 192 (L 0) (C 234 (L 2) (C 270 (B (C 192 (L 0) (C 214 (L 0) (C 234 (L 2) (C 311 (L 0) E))))) (C 276 (L 2) (C 318 (L 0) E)))))) E)))))) (C 200 (L 1) (C 211 (B (C 181 (B (C 138 (FS (C 32 (L 0) (C 128 (L 2) (C 219 (L 2) (C 249 (L 0) (C 261 (B (C 82 (L 2) (C 95 (L 1) (C 130 (L 1) (C 319 (L 2) E))))) (C 267 (L 0) E))))))) (C 144 (B (C 89 (F (C 32 (L 0) (C 128 (L 1) (C 219 (L 1) (C 261 (L 1) (C 267 (L 1) E)))))) (C 136 (L 1) (C 318 (L 2) E)))) (C 319 (L 2) E)))) (C 187 (B (C 132 (R 0 0) (C 144 (F (C 32 (L 0) (C 128 (L 2) (C 219 (L 1) (C 261 (L 1) (C 267 (L 1) (C 273 (L 1) E))))))) (C 326 (B (C 143 (L 2) (C 270 (L 2) (C 276 (L 0) (C 318 (B (C 142 (L 0) (C 263 (L 2) (C 275 (L 1) (C 310 (L 0) E))))) E))))) E)))) (C 193 (F (C 32 (L 1) (C 128 (L 2) (C 219 (F (C 32 (L 0) (C 129 (L 1) (C 262 (F (C 32 (L 0) (C 318 (F (C 32 (L 0) E)) (C 322 (L 1) E)))) (C 273 (L 2) E))))) (C 261 (B (C 132 (B (C 89 (L 1) (C 318 (L 0) E))) (C 138 (L 1) (C 143 (L 1) (C 234 (L 1) (C 325 (L 1) E)))))) (C 267 (F (C 32 (L 1) (C 128 (L 2) (C 310 (B (C 132 (B (C 89 (L 0) (C 318 (L 0) E))) (C 138 (L 1) (C 143 (L 0) (C 234 (L 1) (C 325 (L 0) E)))))) (C 322 (L 1) E))))) (C 273 (L 2) E))))))) (C 235 (B (C 181 (B (C 131 (L 1) (C 143 (L 2) (C 318 (L 2) E)))) (C 192 (B (C 132 (L 0) (C 136 (L 1) (C 142 (L 1) (C 184 (L 1) (C 324 (L 0) E)))))) (C 325 (L 2) E)))) (C 326 (L 2) E)))))) (C 224 (F (C 39 (L 0) (C 134 (B (C 187 (L 2) (C 193 (L 2) (C 235 (L 2) (C 326 (L 2) E))))) (C 249 (L 1) (C 260 (B (C 187 (F (C 39 (L 1) (C 135 (L 2) (C 268 (L 2) (C 298 (L 0) (C 310 (L 2) (C 316 (L 1) E))))))) (C 193 (F (C 39 (L 0) (C 135 (L 2) (C 268 (L 2) (C 310 (L 2) (C 316 (L 2) E)))))) (C 235 (L 2) (C 326 (L 2) E))))) E))))) E))))))
lemma h7_143 : BoundedPred (fun p => grid3Get g7_143 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_143 (by decide +kernel)

def s7_144 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 243), (false, 59), (false, 112)] s7_base
def g7_144 : Grid3 := toGrid3 s7_144
open Cert Kids in
def c7_144 : Cert := (F (C 25 (R 0 0) (C 120 (R 0 1) (C 151 (R 0 2) (C 162 (R 0 3) (C 168 (R 0 4) E))))))
lemma h7_144 : BoundedPred (fun p => grid3Get g7_144 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 5) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_143 (cacheOk_cons_pred h7_142 (cacheOk_cons_pred h7_141 (cacheOk_cons_pred h7_140 (cacheOk_cons_pred h7_139 cacheOk_nil))))) c7_144 (by decide +kernel)

def s7_145 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 243), (false, 59)] s7_base
def g7_145 : Grid3 := toGrid3 s7_145
open Cert Kids in
def c7_145 : Cert := (F (C 18 (R 0 0) (C 102 (R 0 1) (C 112 (R 0 2) E))))
lemma h7_145 : BoundedPred (fun p => grid3Get g7_145 p = true) 11 :=
  chunk_sound (n := 7) (B := 11) (len := 3) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_144 (cacheOk_cons_pred h7_138 (cacheOk_cons_pred h7_137 cacheOk_nil))) c7_145 (by decide +kernel)

def s7_146 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 243), (false, 101), (false, 151)] s7_base
def g7_146 : Grid3 := toGrid3 s7_146
open Cert Kids in
def c7_146 : Cert := (F (C 19 (L 1) (C 61 (F (C 20 (L 1) (C 111 (F (C 166 (L 1) (C 210 (F (C 173 (L 1) (C 218 (F (C 180 (L 0) (C 226 (L 2) (C 261 (F (C 180 (L 0) (C 227 (L 2) (C 269 (L 0) (C 311 (L 1) (C 317 (L 1) (C 322 (L 1) E))))))) (C 273 (L 1) E))))) (C 260 (F (C 173 (L 1) (C 219 (F (C 180 (L 0) (C 227 (L 2) (C 269 (L 0) (C 275 (L 2) (C 311 (L 1) (C 322 (L 1) E))))))) (C 310 (L 1) (C 315 (L 1) E))))) (C 266 (L 1) E))))) E))) (C 117 (F (C 27 (L 1) (C 160 (L 0) (C 173 (L 1) (C 217 (L 1) E))))) (C 210 (F (C 27 (L 1) (C 124 (L 1) (C 218 (F (C 34 (L 1) (C 131 (L 0) (C 226 (L 2) (C 261 (L 1) (C 273 (L 1) E)))))) (C 260 (F (C 27 (L 1) (C 124 (L 1) (C 219 (L 1) (C 310 (L 1) (C 315 (L 1) E)))))) (C 266 (L 1) E)))))) E))))) (C 205 (L 1) (C 210 (F (C 26 (L 1) (C 218 (F (C 33 (L 1) (C 226 (L 2) (C 254 (F (C 33 (L 1) (C 227 (L 2) (C 262 (L 1) (C 304 (L 1) (C 310 (L 1) (C 322 (L 1) E))))))) (C 273 (L 1) E))))) (C 254 (L 1) (C 260 (F (C 26 (L 1) (C 219 (L 1) (C 303 (L 1) (C 315 (L 1) E))))) (C 266 (L 1) E)))))) E)))))
lemma h7_146 : BoundedPred (fun p => grid3Get g7_146 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_146 (by decide +kernel)

def s7_147 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 243), (false, 101), (false, 156), (false, 18)] s7_base
def g7_147 : Grid3 := toGrid3 s7_147
open Cert Kids in
def c7_147 : Cert := (F (C 26 (L 1) (C 68 (F (C 27 (L 1) (C 118 (F (C 171 (L 0) (C 217 (F (C 178 (L 0) (C 225 (F (C 185 (L 2) (C 233 (L 2) (C 268 (L 2) E)))) (C 267 (F (C 178 (L 0) (C 226 (L 2) (C 317 (F (C 178 (L 1) E)) (C 322 (L 0) E))))) (C 273 (L 0) E))))) E))) (C 123 (F (C 34 (L 1) (C 131 (L 0) (C 167 (L 0) (C 173 (L 1) (C 178 (L 1) (C 224 (L 1) E))))))) (C 171 (L 1) (C 217 (B (C 181 (L 0) (C 187 (B (C 132 (L 0) (C 144 (L 1) (C 326 (L 1) E)))) (C 193 (L 1) (C 235 (B (C 181 (L 0) (C 192 (L 1) (C 325 (L 0) E)))) (C 326 (L 0) E)))))) E)))))) (C 74 (F (C 33 (L 0) (C 117 (F (C 34 (L 0) (C 125 (L 0) (C 167 (L 0) (C 173 (L 1) (C 178 (L 1) (C 224 (L 0) E))))))) (C 130 (L 0) (C 178 (L 1) (C 224 (L 1) E)))))) (C 171 (L 1) (C 217 (L 1) E))))))
lemma h7_147 : BoundedPred (fun p => grid3Get g7_147 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_147 (by decide +kernel)

def s7_148 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 243), (false, 101), (false, 156), (false, 206)] s7_base
def g7_148 : Grid3 := toGrid3 s7_148
open Cert Kids in
def c7_148 : Cert := (F (C 18 (F (C 26 (F (C 34 (L 1) (C 69 (L 1) (C 81 (L 0) (C 273 (L 1) E))))) (C 68 (F (C 27 (L 1) (C 118 (L 1) (C 123 (L 1) (C 266 (L 1) E))))) (C 74 (F (C 33 (L 0) (C 117 (L 1) (C 130 (L 2) (C 273 (L 1) E))))) (C 266 (L 1) E))))) (C 249 (L 1) (C 259 (F (C 25 (F (C 33 (L 0) (C 75 (L 1) (C 81 (L 2) (C 274 (L 1) (C 322 (L 1) E)))))) (C 267 (F (C 32 (L 0) (C 275 (L 2) (C 298 (L 1) (C 310 (F (C 32 (L 0) (C 276 (L 2) (C 318 (FS (C 32 (F (C 40 (L 1) (C 82 (L 0) (C 88 (L 0) E)))) E)) E)))) (C 322 (L 1) E)))))) (C 298 (L 1) (C 309 (F (C 25 (F (C 33 (L 0) (C 75 (F (C 34 (L 0) (C 125 (L 1) (C 130 (L 0) (C 275 (L 0) E))))) (C 81 (F (C 40 (L 0) (C 124 (L 0) (C 137 (L 0) E)))) (C 275 (L 1) E))))) (C 268 (F (C 32 (L 0) (C 276 (L 2) (C 318 (R 0 0) (C 324 (L 1) E))))) E))) (C 315 (L 1) E)))))) E))))
lemma h7_148 : BoundedPred (fun p => grid3Get g7_148 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_148 (by decide +kernel)

def s7_149 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 243), (false, 101), (false, 156), (false, 210)] s7_base
def g7_149 : Grid3 := toGrid3 s7_149
open Cert Kids in
def c7_149 : Cert := (B (C 181 (B (C 125 (F (C 25 (L 0) (C 249 (L 0) (C 255 (L 0) (C 260 (L 0) E))))) (C 138 (B (C 76 (L 0) (C 82 (BS (C 27 (L 0) (C 46 (B (C 318 (L 0) E)) (C 319 (L 0) E)))) (C 95 (F (C 25 (L 0) (C 171 (L 0) (C 218 (L 0) (C 255 (L 0) (C 260 (B (C 27 (L 0) (C 33 (L 1) (C 39 (L 1) (C 318 (L 2) E))))) (C 266 (L 0) E))))))) (C 130 (L 1) (C 319 (L 0) E)))))) (C 144 (B (C 76 (L 0) (C 89 (FS (C 25 (L 1) (C 171 (L 0) (C 218 (FS (C 32 (L 0) (C 255 (L 0) (C 261 (L 0) E)))) (C 255 (L 1) (C 260 (B (C 27 (L 0) (C 33 (L 1) (C 39 (L 1) (C 81 (L 1) (C 318 (L 2) E)))))) (C 266 (L 0) E))))))) (C 318 (L 0) E)))) (C 173 (L 0) (C 319 (L 0) E)))))) (C 187 (B (C 132 (B (C 76 (L 0) (C 82 (R 0 0) (C 95 (R 0 2) (C 124 (L 0) (C 319 (L 0) E)))))) (C 144 (B (C 83 (F (C 25 (L 2) (C 171 (L 0) (C 218 (L 0) (C 255 (L 0) (C 260 (B (C 27 (L 0) (C 33 (L 1) (C 39 (L 1) (C 75 (L 0) (C 318 (L 2) E)))))) (C 266 (L 0) E))))))) (C 88 (BS (C 34 (B (C 26 (L 0) (C 318 (L 0) E))) (C 325 (B (C 27 (L 0) (C 269 (L 2) (C 275 (L 1) (C 317 (L 0) E))))) E))) (C 325 (B (C 76 (L 0) (C 269 (L 2) (C 275 (L 1) (C 317 (L 0) E))))) E)))) (C 326 (B (C 125 (L 0) (C 270 (L 2) (C 276 (L 1) (C 318 (L 0) E))))) E)))) (C 193 (B (C 132 (B (C 76 (L 0) (C 89 (F (C 25 (L 1) (C 171 (L 0) (C 218 (R 0 1) (C 255 (L 1) (C 260 (F (C 25 (L 1) (C 171 (L 0) (C 219 (L 2) (C 304 (L 1) (C 310 (L 1) (C 315 (L 0) E))))))) (C 266 (L 0) E))))))) (C 124 (L 0) (C 318 (L 0) E))))) (C 138 (B (C 83 (F (C 25 (L 2) (C 171 (L 0) (C 218 (L 0) (C 255 (L 1) (C 260 (F (C 25 (L 2) (C 171 (L 0) (C 219 (L 0) (C 304 (L 2) (C 310 (L 1) (C 315 (L 0) E))))))) (C 266 (L 0) E))))))) (C 88 (R 0 3) (C 130 (L 1) (C 325 (B (C 76 (L 0) (C 123 (L 0) (C 269 (L 2) (C 275 (L 1) (C 317 (L 0) E)))))) E))))) (C 234 (B (C 132 (L 1) (C 178 (L 1) (C 324 (L 1) E)))) (C 325 (BS (C 125 (L 0) (C 233 (L 1) (C 269 (L 2) (C 275 (L 1) (C 317 (L 0) E)))))) E))))) (C 235 (F (C 25 (L 1) (C 171 (L 1) (C 218 (B (C 181 (L 2) (C 192 (L 1) (C 325 (L 0) E)))) (C 255 (L 1) (C 260 (B (C 181 (B (C 125 (L 0) (C 131 (L 1) (C 173 (L 0) (C 318 (L 2) E))))) (C 192 (B (C 132 (L 1) (C 324 (L 1) E))) (C 325 (L 1) E)))) (C 266 (L 2) E))))))) (C 326 (B (C 174 (L 0) (C 192 (R 0 4) (C 234 (L 1) (C 270 (L 2) (C 276 (L 1) (C 318 (L 0) E))))))) E))))))
lemma h7_149 : BoundedPred (fun p => grid3Get g7_149 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_149 (by decide +kernel)

def s7_150 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 243), (false, 101), (false, 156)] s7_base
def g7_150 : Grid3 := toGrid3 s7_150
open Cert Kids in
def c7_150 : Cert := (F (C 18 (R 0 1) (C 164 (R 0 0) (C 200 (L 1) (C 206 (R 0 2) (C 210 (R 0 3) E))))))
lemma h7_150 : BoundedPred (fun p => grid3Get g7_150 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 4) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_149 (cacheOk_cons_pred h7_148 (cacheOk_cons_pred h7_147 (cacheOk_cons_pred h7_142 cacheOk_nil)))) c7_150 (by decide +kernel)

def s7_151 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 243), (false, 101), (false, 161)] s7_base
def g7_151 : Grid3 := toGrid3 s7_151
open Cert Kids in
def c7_151 : Cert := (F (C 25 (L 1) (C 169 (F (C 32 (L 1) (C 177 (B (C 187 (L 2) (C 193 (L 1) (C 235 (L 2) (C 326 (L 0) E))))) (C 200 (F (C 33 (L 1) (C 254 (F (C 33 (L 1) (C 262 (L 1) (C 304 (L 1) (C 310 (L 1) (C 322 (L 1) E)))))) (C 273 (L 1) E)))) (C 205 (FS (C 32 (L 1) (C 178 (L 2) (C 213 (FS (C 32 (L 0) (C 221 (L 1) (C 249 (L 0) (C 268 (F (C 32 (L 0) (C 276 (L 2) (C 298 (L 1) (C 318 (FS (C 32 (F (C 40 (L 1) (C 82 (L 0) (C 88 (L 0) E)))) E)) (C 322 (L 1) E)))))) (C 273 (L 2) E)))))) (C 249 (L 1) (C 255 (FS (C 32 (L 0) (C 214 (L 1) (C 298 (L 1) (C 310 (F (C 32 (L 0) (C 221 (L 1) (C 318 (R 0 0) E)))) (C 322 (L 1) E)))))) (C 261 (FS (C 32 (L 1) (C 178 (L 2) (C 220 (F (C 32 (L 0) (C 270 (L 1) (C 276 (L 2) (C 298 (L 1) (C 322 (L 1) E)))))) (C 298 (L 1) (C 304 (L 2) (C 317 (L 1) (C 322 (L 1) E)))))))) (C 273 (L 2) E)))))))) (C 224 (L 2) E)))))) (C 200 (L 1) (C 205 (F (C 25 (L 1) (C 171 (R 0 4) (C 213 (F (C 25 (FS (C 33 (L 0) (C 75 (L 1) (C 81 (L 2) (C 273 (L 1) E))))) (C 249 (L 1) (C 266 (F (C 32 (L 0) (C 274 (L 2) (C 298 (L 1) (C 316 (L 1) (C 322 (L 1) E)))))) E)))) (C 249 (L 1) (C 255 (F (C 25 (R 0 5) (C 214 (L 1) (C 298 (L 1) (C 309 (F (C 25 (FS (C 33 (L 0) (C 75 (F (C 34 (L 0) (C 125 (L 1) (C 130 (L 0) (C 324 (L 0) E))))) (C 81 (F (C 40 (L 0) (C 124 (L 0) (C 137 (L 0) E)))) (C 324 (L 1) E))))) (C 317 (L 1) E))) (C 315 (L 1) E)))))) (C 260 (F (C 25 (BS (C 181 (L 2) (C 187 (L 1) (C 193 (L 1) (C 235 (B (C 181 (L 0) (C 192 (L 1) (C 325 (L 1) E)))) (C 326 (L 0) E)))))) (C 171 (F (C 32 (L 0) (C 221 (L 1) (C 227 (L 2) (C 275 (L 2) (C 298 (L 1) (C 322 (L 1) E))))))) (C 268 (R 0 3) (C 298 (L 1) (C 304 (F (C 25 (R 0 6) (C 312 (L 1) E))) (C 310 (FS (C 25 (F (C 33 (L 0) (C 75 (F (C 34 (L 1) (C 125 (F (C 178 (L 1) E)) (C 130 (L 0) (C 178 (L 1) E))))) (C 81 (FS (C 40 (L 0) (C 124 (L 0) (C 137 (L 0) (C 185 (L 2) E))))) (C 178 (L 1) E))))) (C 171 (F (C 32 (L 0) (C 221 (L 1) (C 227 (L 2) E)))) E))) (C 315 (L 1) E)))))))) (C 266 (F (C 32 (L 1) (C 178 (L 2) (C 274 (L 2) (C 298 (L 1) (C 304 (L 2) (C 309 (L 1) (C 322 (L 1) E)))))))) E)))))))) (C 211 (F (C 25 (L 1) (C 170 (F (C 32 (L 1) (C 178 (L 2) (C 220 (R 0 1) (C 226 (L 2) (C 249 (L 0) (C 255 (R 0 2) (C 273 (L 2) E)))))))) (C 249 (L 1) (C 254 (F (C 25 (R 0 7) (C 171 (F (C 32 (L 0) (C 221 (L 1) (C 227 (L 2) (C 263 (L 1) (C 298 (L 1) (C 322 (L 1) E))))))) (C 262 (FS (C 25 (FS (C 33 (L 0) (C 75 (F (C 34 (L 0) (C 125 (L 1) (C 130 (L 0) (C 322 (L 0) E))))) (C 81 (R 0 8) (C 322 (L 1) E))))) (C 298 (L 1) (C 315 (L 1) E)))) (C 298 (L 1) (C 304 (F (C 25 (R 0 10) (C 263 (L 1) E))) (C 310 (R 0 9) (C 315 (L 1) E)))))))) (C 266 (F (C 32 (L 1) (C 177 (L 2) (C 274 (L 2) (C 298 (L 1) (C 303 (R 0 3) (C 316 (L 1) (C 322 (L 1) E)))))))) E)))))) (C 217 (F (C 32 (L 1) (C 176 (L 2) (C 249 (L 1) (C 254 (F (C 32 (L 1) (C 178 (L 2) (C 262 (R 0 11) (C 298 (L 1) (C 304 (L 2) (C 309 (R 0 3) (C 322 (L 1) E)))))))) (C 260 (F (C 32 (L 1) (C 177 (L 2) (C 268 (R 0 3) (C 298 (L 1) (C 303 (R 0 3) (C 316 (L 1) (C 322 (L 1) E)))))))) (C 273 (L 2) E))))))) E)))))))
lemma h7_151 : BoundedPred (fun p => grid3Get g7_151 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_151 (by decide +kernel)

def s7_152 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 243), (false, 101)] s7_base
def g7_152 : Grid3 := toGrid3 s7_152
open Cert Kids in
def c7_152 : Cert := (F (C 18 (R 2 1) (C 60 (R 2 0) (C 151 (R 0 2) (C 156 (R 0 3) (C 161 (R 0 4) E))))))
lemma h7_152 : BoundedPred (fun p => grid3Get g7_152 p = true) 11 :=
  chunk_sound (n := 7) (B := 11) (len := 5) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_151 (cacheOk_cons_pred h7_150 (cacheOk_cons_pred h7_146 (cacheOk_cons_pred h7_43 (cacheOk_cons_pred h7_42 cacheOk_nil))))) c7_152 (by decide +kernel)

def s7_153 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 243), (false, 107), (false, 17)] s7_base
def g7_153 : Grid3 := toGrid3 s7_153
open Cert Kids in
def c7_153 : Cert := (F (C 25 (F (C 33 (L 0) (C 68 (F (C 34 (L 1) (C 76 (FS (C 129 (L 1) (C 175 (F (C 136 (L 1) (C 183 (L 2) (C 225 (B (C 187 (L 2) (C 193 (L 2) (C 235 (L 2) (C 326 (L 2) E))))) (C 231 (L 0) E))))) E))) (C 118 (L 0) (C 124 (FS (C 34 (L 0) (C 153 (L 0) (C 175 (L 0) E)))) (C 129 (L 0) (C 153 (L 0) (C 175 (L 1) E)))))))) (C 80 (B (C 181 (L 0) (C 187 (L 1) (C 193 (L 0) (C 235 (L 0) (C 326 (L 0) E)))))) (C 152 (L 1) (C 175 (L 1) E)))))) (C 67 (F (C 26 (F (C 34 (L 1) (C 76 (R 0 0) (C 82 (L 0) (C 118 (L 0) (C 129 (L 0) (C 153 (L 0) (C 175 (L 1) E)))))))) (C 117 (F (C 27 (L 1) (C 153 (L 0) (C 168 (F (C 34 (L 0) (C 176 (F (C 184 (L 2) (C 219 (F (C 185 (L 2) (C 227 (L 2) (C 269 (L 0) (C 275 (L 2) E))))) (C 231 (L 0) E)))) (C 218 (F (C 34 (L 0) (C 177 (F (C 185 (L 2) (C 227 (L 2) (C 233 (L 2) (C 269 (L 2) E))))) (C 268 (F (C 34 (L 0) (C 178 (L 2) (C 318 (L 1) (C 322 (L 0) E))))) (C 273 (L 0) E))))) (C 224 (F (C 183 (F (C 191 (L 2) (C 233 (L 2) (C 268 (L 2) E)))) (C 267 (L 2) E))) E))))) E)))) (C 122 (F (C 33 (L 0) (C 130 (L 0) (C 152 (L 1) (C 172 (L 1) (C 175 (L 1) E)))))) (C 152 (F (C 27 (L 1) (C 118 (L 1) (C 160 (L 0) (C 217 (L 1) E))))) (C 168 (F (C 33 (L 1) (C 129 (L 1) (C 176 (F (C 40 (L 0) (C 136 (L 1) (C 184 (L 2) (C 219 (L 2) (C 231 (L 0) E)))))) (C 218 (F (C 33 (L 1) (C 129 (L 1) (C 177 (L 2) (C 268 (F (C 33 (L 1) (C 129 (L 1) (C 318 (L 1) (C 322 (L 1) E))))) (C 273 (L 1) E)))))) (C 224 (F (C 40 (L 0) (C 136 (L 1) (C 183 (L 2) (C 267 (B (C 187 (L 2) (C 193 (L 2) (C 235 (L 2) (C 326 (L 2) E))))) E))))) E)))))) E)))))) (C 73 (F (C 32 (L 0) (C 116 (F (C 33 (L 0) (C 124 (R 0 1) (C 152 (L 1) (C 172 (L 1) (C 175 (L 1) E)))))) (C 129 (L 1) (C 151 (F (C 33 (L 0) (C 117 (L 1) (C 159 (L 1) (C 207 (L 1) (C 224 (L 1) E)))))) (C 175 (B (C 187 (L 2) (C 193 (L 1) (C 235 (L 2) (C 326 (L 0) E))))) E)))))) (C 151 (F (C 26 (L 1) (C 68 (F (C 27 (L 1) (C 118 (L 1) (C 124 (L 1) (C 160 (L 0) (C 217 (L 1) E)))))) (C 159 (L 1) (C 207 (L 1) (C 217 (L 1) E)))))) (C 168 (B (C 181 (B (C 138 (L 0) (C 144 (B (C 89 (L 1) (C 94 (L 1) (C 136 (L 1) (C 318 (L 0) E))))) (C 319 (L 0) E)))) (C 187 (B (C 132 (L 0) (C 144 (F (C 32 (L 0) (C 80 (L 1) (C 176 (L 2) (C 218 (L 1) (C 224 (L 1) E)))))) (C 326 (B (C 143 (L 1) (C 270 (L 0) (C 276 (L 0) (C 318 (L 0) E))))) E)))) (C 193 (F (C 32 (L 0) (C 80 (L 1) (C 176 (L 1) (C 218 (B (C 132 (L 0) (C 138 (L 1) (C 143 (L 1) (C 234 (L 1) (C 325 (L 1) E)))))) (C 224 (L 1) E)))))) (C 235 (L 1) (C 326 (B (C 192 (L 1) (C 234 (L 1) (C 270 (B (C 192 (L 1) (C 214 (L 1) (C 234 (L 2) E)))) (C 276 (L 0) (C 318 (L 0) E)))))) E)))))) E))))))
lemma h7_153 : BoundedPred (fun p => grid3Get g7_153 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_153 (by decide +kernel)

def s7_154 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 243), (false, 107), (false, 150)] s7_base
def g7_154 : Grid3 := toGrid3 s7_154
open Cert Kids in
def c7_154 : Cert := (F (C 18 (F (C 26 (F (C 34 (L 1) (C 69 (L 1) (C 81 (L 0) (C 160 (L 0) (C 224 (L 1) E)))))) (C 68 (F (C 27 (L 1) (C 118 (F (C 172 (L 1) (C 217 (B (C 181 (L 0) (C 187 (L 1) (C 193 (B (C 234 (L 1) (C 325 (L 2) E))) (C 235 (L 1) (C 326 (L 0) E)))))) E))) (C 123 (B (C 181 (L 2) (C 187 (L 1) (C 193 (L 1) (C 235 (L 1) (C 326 (L 0) E)))))) (C 160 (L 0) (C 217 (B (C 181 (L 0) (C 187 (B (C 132 (L 0) (C 144 (L 1) (C 326 (L 0) E)))) (C 193 (L 1) (C 235 (L 1) (C 326 (L 0) E)))))) E)))))) (C 74 (F (C 33 (L 0) (C 117 (B (C 181 (L 1) (C 187 (L 1) (C 193 (L 1) (C 235 (L 1) (C 326 (L 0) E)))))) (C 130 (L 0) (C 159 (L 1) (C 224 (L 1) E)))))) (C 159 (L 1) (C 217 (L 1) E)))))) (C 158 (F (C 19 (L 1) (C 210 (F (C 26 (L 1) (C 218 (F (C 33 (L 1) (C 226 (L 2) (C 261 (L 1) (C 273 (L 1) E))))) (C 260 (F (C 26 (L 1) (C 219 (L 1) (C 310 (L 1) (C 315 (L 1) E))))) (C 266 (L 1) E))))) E))) (C 200 (L 1) (C 206 (R 0 0) (C 210 (R 0 1) E))))))
lemma h7_154 : BoundedPred (fun p => grid3Get g7_154 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 2) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_149 (cacheOk_cons_pred h7_148 cacheOk_nil)) c7_154 (by decide +kernel)

def s7_155 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 243), (false, 107), (false, 161)] s7_base
def g7_155 : Grid3 := toGrid3 s7_155
open Cert Kids in
def c7_155 : Cert := (F (C 24 (B (C 181 (L 2) (C 187 (B (C 132 (L 2) (C 144 (L 1) (C 326 (L 0) E)))) (C 193 (L 1) (C 235 (L 1) (C 326 (L 0) E)))))) (C 169 (F (C 31 (B (C 181 (L 2) (C 187 (L 2) (C 193 (L 1) (C 235 (L 0) (C 326 (L 0) E)))))) (C 177 (F (C 38 (L 2) (C 199 (L 2) (C 231 (L 2) E)))) (C 199 (F (C 32 (L 0) (C 207 (L 1) (C 249 (L 1) (C 255 (F (C 32 (L 0) (C 214 (L 1) (C 298 (L 1) (C 310 (F (C 32 (L 0) (C 221 (L 1) (C 318 (F (C 32 (F (C 40 (L 1) (C 82 (L 0) (C 88 (L 0) E)))) E)) E)))) (C 322 (L 1) E)))))) (C 261 (F (C 32 (L 0) (C 221 (L 1) (C 269 (FS (C 32 (L 0) (C 298 (L 1) (C 322 (L 1) E)))) (C 298 (L 1) (C 304 (L 2) (C 317 (L 1) (C 322 (L 1) E)))))))) (C 273 (L 2) E))))))) (C 212 (F (C 31 (F (C 39 (L 0) (C 81 (L 1) (C 87 (L 2) (C 221 (L 1) (C 249 (L 2) E)))))) (C 220 (FS (C 32 (L 0) (C 249 (L 0) (C 273 (L 0) E)))) (C 248 (FS (C 32 (L 0) (C 221 (L 1) (C 256 (L 1) (C 298 (L 1) (C 304 (L 2) (C 317 (L 1) (C 322 (L 1) E)))))))) (C 268 (FS (C 31 (F (C 39 (L 0) (C 81 (FS (C 40 (L 0) (C 131 (L 0) (C 136 (L 0) E)))) (C 87 (F (C 46 (L 0) (C 130 (L 0) (C 143 (L 2) (C 298 (L 0) E))))) (C 298 (L 1) E))))) (C 297 (L 2) (C 322 (L 1) E)))) (C 273 (L 2) E)))))) (C 224 (L 2) E)))))) (C 199 (R 5 0) (C 211 (F (C 24 (F (C 32 (F (C 40 (L 0) (C 75 (L 0) (C 87 (L 0) (C 184 (L 2) E))))) (C 74 (B (C 181 (L 1) (C 187 (L 1) (C 193 (L 1) (C 235 (L 1) (C 326 (L 0) E)))))) (C 80 (F (C 39 (L 0) (C 123 (L 1) (C 136 (L 2) (C 184 (L 2) (C 249 (L 2) E)))))) (C 177 (L 2) (C 249 (L 1) (C 273 (L 2) E))))))) (C 170 (F (C 31 (B (C 181 (L 2) (C 187 (L 2) (C 193 (L 1) (C 235 (L 0) (C 326 (L 2) E)))))) (C 220 (R 0 2) (C 226 (L 2) (C 248 (R 0 3) (C 273 (L 2) E)))))) (C 248 (F (C 25 (F (C 33 (L 0) (C 75 (L 1) (C 81 (L 2) (C 322 (L 1) E))))) (C 256 (L 1) (C 298 (L 1) (C 304 (F (C 25 (B (C 181 (L 2) (C 187 (FS (C 33 (L 0) (C 75 (L 2) (C 81 (L 0) E)))) (C 193 (L 0) (C 235 (L 1) (C 326 (L 1) E)))))) (C 263 (L 1) E))) (C 310 (F (C 25 (FS (C 33 (L 0) (C 75 (F (C 34 (L 0) (C 125 (L 1) (C 130 (L 0) (C 325 (L 0) E))))) (C 81 (F (C 40 (L 0) (C 124 (L 0) (C 137 (L 0) E)))) (C 325 (L 1) E))))) (C 318 (L 1) E))) (C 315 (L 1) E))))))) (C 261 (F (C 24 (F (C 32 (F (C 40 (L 0) (C 75 (F (C 83 (L 1) (C 125 (L 0) (C 131 (L 0) (C 136 (L 0) E))))) (C 87 (F (C 95 (L 0) (C 124 (L 0) (C 137 (L 0) (C 143 (L 0) E))))) E)))) (C 74 (B (C 181 (L 1) (C 187 (L 1) (C 193 (L 1) (C 235 (B (C 181 (L 0) (C 192 (L 1) (C 325 (L 0) E)))) (C 326 (L 0) E)))))) (C 80 (B (C 181 (L 2) (C 187 (L 2) (C 193 (L 2) (C 235 (L 0) (C 326 (L 0) E)))))) (C 298 (L 1) (C 322 (L 1) E)))))) (C 297 (F (C 25 (R 0 7) (C 305 (L 1) E))) (C 315 (R 0 5) E)))) (C 266 (F (C 31 (B (C 181 (L 0) (C 187 (L 2) (C 193 (L 1) (C 235 (L 0) (C 326 (L 1) E)))))) (C 177 (L 2) (C 274 (L 2) (C 297 (L 2) (C 310 (R 0 5) (C 316 (FS (C 31 (B (C 181 (L 0) (C 187 (R 1 6) (C 193 (L 1) (C 235 (L 0) (C 326 (L 1) E)))))) (C 177 (L 2) E))) (C 322 (L 1) E)))))))) E)))))) (C 217 (F (C 31 (B (C 181 (L 2) (C 187 (L 2) (C 193 (L 1) (C 235 (L 0) (C 326 (L 2) E)))))) (C 176 (L 2) (C 248 (F (C 32 (L 0) (C 256 (L 1) (C 298 (L 1) (C 304 (L 2) (C 309 (L 1) (C 322 (L 1) E))))))) (C 260 (F (C 31 (B (C 181 (L 2) (C 187 (L 2) (C 193 (L 1) (C 235 (L 0) (C 326 (L 1) E)))))) (C 177 (L 2) (C 268 (R 0 5) (C 297 (L 2) (C 310 (F (C 31 (F (C 39 (L 0) (C 81 (R 0 4) (C 87 (F (C 46 (L 0) (C 130 (L 0) (C 143 (L 1) (C 270 (L 0) E))))) (C 270 (L 1) E))))) (C 269 (R 0 1) E))) (C 316 (R 0 8) (C 322 (L 1) E)))))))) (C 273 (L 2) E)))))) E))))))
lemma h7_155 : BoundedPred (fun p => grid3Get g7_155 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 1) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_112 cacheOk_nil) c7_155 (by decide +kernel)

def s7_156 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 243), (false, 107)] s7_base
def g7_156 : Grid3 := toGrid3 s7_156
open Cert Kids in
def c7_156 : Cert := (F (C 17 (R 0 0) (C 150 (R 0 1) (C 161 (R 0 2) E))))
lemma h7_156 : BoundedPred (fun p => grid3Get g7_156 p = true) 11 :=
  chunk_sound (n := 7) (B := 11) (len := 3) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_155 (cacheOk_cons_pred h7_154 (cacheOk_cons_pred h7_153 cacheOk_nil))) c7_156 (by decide +kernel)

def s7_157 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 243), (false, 112), (true, 181)] s7_base
def g7_157 : Grid3 := toGrid3 s7_157
open Cert Kids in
def c7_157 : Cert := (B (C 125 (B (C 89 (FS (C 24 (L 2) (C 150 (B (C 33 (B (C 74 (L 1) (C 312 (L 1) E))) (C 46 (L 1) (C 81 (L 1) (C 312 (L 1) E))))) (C 156 (F (C 24 (L 2) (C 164 (L 2) (C 199 (B (C 33 (B (C 74 (L 0) (C 312 (L 0) E))) (C 46 (L 0) (C 81 (L 0) (C 312 (L 0) E))))) (C 211 (L 2) E))))) (C 162 (F (C 24 (L 0) (C 199 (F (C 25 (L 1) (C 207 (L 0) (C 249 (L 0) (C 254 (L 2) E))))) (C 205 (L 2) E)))) E))))) (C 95 (L 2) (C 166 (L 2) (C 312 (F (C 24 (L 2) (C 150 (L 1) (C 156 (L 2) (C 162 (L 2) E))))) E))))) (C 138 (B (C 76 (R 0 0) (C 82 (B (C 27 (B (C 312 (F (C 150 (L 1) (C 156 (F (C 164 (L 0) (C 199 (L 0) (C 211 (L 0) E)))) (C 162 (L 0) E)))) E)) (C 46 (B (C 38 (L 1) (C 318 (BS (C 262 (B (C 206 (L 0) (C 219 (L 0) (C 303 (L 0) E)))) (C 268 (B (C 213 (L 0) (C 218 (L 0) (C 309 (L 0) E)))) (C 310 (L 0) E)))) E))) (C 319 (B (C 45 (L 1) (C 263 (B (C 45 (L 1) (C 207 (L 2) (C 220 (F (C 120 (L 1) (C 150 (L 1) (C 156 (L 1) (C 162 (L 2) (C 168 (L 1) E)))))) (C 304 (F (C 120 (L 0) (C 150 (L 0) (C 156 (L 0) (C 162 (L 0) (C 168 (L 0) E)))))) E))))) (C 269 (F (C 120 (F (C 150 (L 1) (C 156 (L 2) E))) (C 150 (L 0) (C 156 (L 0) (C 162 (L 1) (C 168 (L 0) E)))))) (C 311 (B (C 256 (F (C 120 (L 0) (C 150 (L 0) (C 156 (L 0) (C 162 (L 0) (C 168 (L 0) E)))))) (C 268 (B (C 207 (L 0) (C 212 (L 0) (C 218 (L 0) (C 260 (L 0) E))))) (C 303 (L 0) E)))) E))))) E)))) (C 95 (B (C 27 (L 1) (C 33 (B (C 25 (L 1) (C 318 (R 0 1) E))) (C 39 (BS (C 129 (L 1) (C 318 (BS (C 128 (L 1) (C 262 (B (C 128 (L 0) (C 206 (L 0) (C 219 (L 0) (C 303 (L 0) E))))) (C 268 (B (C 127 (L 1) (C 213 (L 0) (C 218 (L 0) (C 309 (L 0) E))))) (C 310 (L 0) E))))) E))) (C 45 (L 2) (C 87 (L 1) (C 129 (L 1) (C 318 (R 0 3) E)))))))) (C 130 (B (C 76 (B (C 26 (L 1) (C 45 (L 1) (C 311 (L 0) E)))) (C 94 (B (C 27 (L 1) (C 38 (L 1) (C 317 (L 0) E)))) (C 318 (R 0 3) E)))) (C 319 (B (C 94 (L 2) (C 129 (L 1) (C 263 (F (C 24 (L 0) (C 120 (L 2) (C 150 (L 0) (C 156 (L 2) (C 162 (L 2) (C 168 (L 2) E))))))) (C 269 (B (C 128 (L 1) (C 214 (L 2) (C 219 (L 1) (C 310 (L 0) E))))) (C 311 (B (C 128 (L 1) (C 256 (F (C 120 (L 0) (C 150 (L 0) (C 156 (L 0) (C 162 (L 0) (C 168 (L 0) E)))))) (C 268 (L 0) (C 303 (L 0) E))))) E)))))) E)))))) (C 144 (B (C 76 (L 2) (C 89 (B (C 27 (L 1) (C 33 (B (C 74 (L 2) (C 318 (R 0 2) E))) (C 39 (R 0 3) (C 45 (L 2) (C 81 (B (C 27 (L 1) (C 45 (L 1) (C 318 (R 0 2) E)))) (C 129 (L 1) (C 318 (R 0 3) E)))))))) (C 94 (L 1) (C 136 (L 1) (C 318 (B (C 135 (L 2) (C 262 (L 2) (C 268 (L 0) (C 310 (L 0) E))))) E)))))) (C 173 (L 2) (C 319 (B (C 143 (L 1) (C 166 (L 2) (C 263 (B (C 143 (L 1) (C 159 (L 1) (C 207 (B (C 143 (L 2) (C 152 (L 1) (C 171 (L 2) (C 297 (L 2) E))))) (C 220 (L 0) (C 304 (L 0) E)))))) (C 269 (F (C 120 (L 2) (C 150 (L 1) (C 156 (L 0) (C 162 (L 0) (C 168 (L 2) E)))))) (C 311 (B (C 142 (L 2) (C 159 (L 2) (C 256 (L 0) (C 268 (L 0) (C 303 (L 0) E)))))) E)))))) E))))))
lemma h7_157 : BoundedPred (fun p => grid3Get g7_157 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_157 (by decide +kernel)

def s7_158 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 243), (false, 112), (true, 187), (true, 132)] s7_base
def g7_158 : Grid3 := toGrid3 s7_158
open Cert Kids in
def c7_158 : Cert := (B (C 76 (B (C 33 (BS (C 25 (L 1) (C 312 (F (C 24 (L 1) (C 150 (L 1) (C 156 (F (C 24 (L 0) (C 164 (L 0) (C 199 (L 0) (C 211 (L 0) E))))) (C 162 (F (C 24 (L 0) (C 199 (L 2) (C 205 (L 1) E)))) E))))) E))) (C 46 (L 2) (C 312 (F (C 24 (L 1) (C 150 (L 1) (C 156 (L 2) (C 162 (L 0) E))))) E)))) (C 82 (B (C 27 (R 0 0) (C 46 (B (C 38 (L 1) (C 318 (BS (C 262 (B (C 206 (L 0) (C 219 (L 0) (C 303 (L 0) E)))) (C 268 (B (C 213 (L 0) (C 218 (L 0) (C 309 (L 0) E)))) (C 310 (L 0) E)))) E))) (C 319 (BS (C 45 (L 1) (C 263 (B (C 45 (L 1) (C 207 (L 2) (C 220 (F (C 120 (L 1) (C 150 (L 1) (C 156 (L 1) (C 162 (L 2) (C 168 (L 1) E)))))) (C 304 (F (C 120 (L 0) (C 150 (L 0) (C 156 (L 0) (C 162 (L 0) (C 168 (L 0) E)))))) E))))) (C 269 (F (C 120 (F (C 150 (L 1) (C 156 (L 2) E))) (C 150 (L 0) (C 156 (L 0) (C 162 (L 1) (C 168 (L 0) E)))))) (C 311 (B (C 256 (F (C 120 (L 0) (C 150 (L 0) (C 156 (L 0) (C 162 (L 0) (C 168 (L 0) E)))))) (C 268 (B (C 207 (L 0) (C 212 (L 0) (C 218 (L 0) (C 260 (L 0) E))))) (C 303 (L 0) E)))) E))))) E)))) (C 95 (B (C 27 (L 1) (C 33 (B (C 25 (L 1) (C 318 (R 0 1) E))) (C 39 (BS (C 80 (L 1) (C 318 (R 0 1) E))) (C 45 (L 1) (C 87 (L 1) (C 318 (R 0 3) E))))))) (C 124 (B (C 95 (L 2) (C 312 (F (C 24 (L 2) (C 150 (L 1) (C 156 (L 2) (C 162 (L 2) E))))) E))) (C 319 (B (C 94 (L 2) (C 263 (B (C 94 (L 2) (C 207 (L 2) (C 220 (L 0) (C 304 (L 0) E))))) (C 269 (L 0) (C 311 (R 0 2) E))))) E))))))
lemma h7_158 : BoundedPred (fun p => grid3Get g7_158 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_158 (by decide +kernel)

def s7_159 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 243), (false, 112), (true, 187), (true, 144)] s7_base
def g7_159 : Grid3 := toGrid3 s7_159
open Cert Kids in
def c7_159 : Cert := (B (C 83 (B (C 27 (L 1) (C 33 (B (C 74 (L 2) (C 318 (BS (C 262 (B (C 206 (L 0) (C 219 (L 0) (C 303 (L 0) E)))) (C 268 (B (C 213 (L 0) (C 218 (L 0) (C 309 (L 0) E)))) (C 310 (L 0) E)))) E))) (C 39 (BS (C 31 (L 1) (C 318 (R 0 0) E))) (C 45 (L 1) (C 75 (L 2) (C 318 (R 0 1) E))))))) (C 88 (B (C 34 (B (C 26 (L 1) (C 318 (R 0 0) E))) (C 45 (B (C 324 (F (C 120 (L 0) (C 156 (L 0) (C 162 (F (C 121 (L 0) (C 205 (L 0) (C 217 (L 0) E)))) (C 168 (L 2) E))))) E)) (C 325 (B (C 27 (L 1) (C 269 (F (C 120 (B (C 213 (L 2) (C 226 (L 0) (C 310 (L 0) E)))) (C 150 (L 0) (C 156 (L 2) (C 162 (L 1) (C 168 (L 2) E)))))) (C 275 (B (C 27 (L 1) (C 220 (F (C 120 (L 0) (C 150 (L 1) (C 156 (L 1) (C 162 (L 2) (C 168 (L 2) E)))))) (C 225 (B (C 27 (L 0) (C 171 (L 0) (C 175 (L 1) (C 315 (L 0) E))))) (C 316 (L 0) E))))) (C 317 (B (C 262 (F (C 120 (L 0) (C 150 (L 0) (C 156 (L 0) (C 162 (L 0) (C 168 (L 0) E)))))) (C 274 (B (C 213 (L 0) (C 218 (L 0) (C 224 (L 0) (C 266 (L 0) E))))) (C 309 (L 0) E)))) E))))) E)))) (C 94 (B (C 34 (L 1) (C 39 (B (C 31 (L 1) (C 324 (B (C 24 (L 1) (C 268 (B (C 212 (L 0) (C 225 (L 0) (C 309 (L 0) E)))) (C 274 (B (C 24 (L 0) (C 219 (L 0) (C 224 (L 0) (C 315 (L 0) E))))) (C 316 (L 0) E))))) E))) (C 135 (L 1) (C 324 (F (C 24 (L 2) (C 120 (L 0) (C 156 (L 0) (C 162 (L 1) (C 168 (L 2) E)))))) E))))) (C 136 (B (C 83 (L 1) (C 324 (B (C 76 (L 1) (C 268 (L 2) (C 274 (L 1) (C 316 (L 0) E))))) E))) (C 325 (B (C 76 (L 1) (C 135 (L 1) (C 269 (B (C 135 (L 2) (C 213 (L 2) (C 226 (L 2) (C 310 (L 0) E))))) (C 275 (B (C 76 (L 1) (C 134 (L 1) (C 220 (L 0) (C 225 (L 1) (C 316 (L 0) E)))))) (C 317 (B (C 134 (L 1) (C 262 (L 0) (C 274 (L 0) (C 309 (L 0) E))))) E)))))) E))))))
lemma h7_159 : BoundedPred (fun p => grid3Get g7_159 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_159 (by decide +kernel)

def s7_160 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 243), (false, 112), (true, 187), (true, 326)] s7_base
def g7_160 : Grid3 := toGrid3 s7_160
open Cert Kids in
def c7_160 : Cert := (B (C 125 (B (C 75 (B (C 25 (L 1) (C 45 (L 1) (C 263 (F (C 24 (L 0) (C 150 (L 1) (C 156 (L 2) (C 162 (L 2) E))))) (C 311 (F (C 150 (L 0) (C 156 (L 0) (C 162 (L 0) E)))) E))))) (C 94 (L 0) (C 263 (L 2) (C 311 (L 0) E))))) (C 143 (B (C 76 (L 0) (C 87 (B (C 27 (L 1) (C 31 (L 1) (C 275 (B (C 27 (L 1) (C 219 (L 1) (C 225 (L 1) (C 316 (L 0) E))))) (C 317 (B (C 261 (L 0) (C 274 (L 0) (C 309 (L 0) E)))) E))))) (C 135 (L 1) (C 275 (F (C 24 (L 0) (C 120 (L 0) (C 156 (L 1) (C 162 (L 1) (C 168 (L 2) E)))))) (C 317 (L 2) E)))))) (C 270 (B (C 143 (FS (C 24 (L 1) (C 120 (L 1) (C 156 (L 1) (C 162 (L 1) (C 168 (L 2) E)))))) (C 214 (B (C 143 (F (C 24 (L 1) (C 120 (L 1) (C 156 (L 0) (C 162 (L 1) (C 168 (L 1) E)))))) (C 158 (L 1) (C 178 (L 2) (C 304 (L 0) E))))) (C 227 (L 2) (C 311 (B (C 142 (L 2) (C 207 (L 0) (C 226 (L 0) (C 255 (L 0) (C 261 (L 0) (C 303 (L 0) E))))))) E))))) (C 276 (B (C 125 (R 1 0) (C 142 (L 1) (C 221 (F (C 24 (L 0) (C 120 (F (C 128 (L 0) (C 150 (L 1) (C 156 (L 2) (C 175 (L 2) E))))) (C 150 (L 1) (C 156 (L 2) (C 162 (L 2) (C 168 (L 2) E))))))) (C 226 (B (C 125 (L 1) (C 141 (L 1) (C 172 (L 2) (C 176 (L 1) (C 316 (L 0) E)))))) (C 317 (L 0) E)))))) (C 318 (B (C 142 (L 2) (C 263 (F (C 120 (F (C 128 (L 2) (C 150 (L 0) (C 156 (L 0) (C 175 (L 0) E))))) (C 150 (L 0) (C 156 (L 0) (C 162 (L 0) (C 168 (L 2) E)))))) (C 275 (L 0) (C 310 (L 0) E))))) E))))))
lemma h7_160 : BoundedPred (fun p => grid3Get g7_160 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_160 (by decide +kernel)

def s7_161 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 243), (false, 112), (true, 187)] s7_base
def g7_161 : Grid3 := toGrid3 s7_161
open Cert Kids in
def c7_161 : Cert := (B (C 132 (R 0 0) (C 144 (R 0 1) (C 326 (R 0 2) E))))
lemma h7_161 : BoundedPred (fun p => grid3Get g7_161 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 3) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_160 (cacheOk_cons_pred h7_159 (cacheOk_cons_pred h7_158 cacheOk_nil))) c7_161 (by decide +kernel)

def s7_162 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 243), (false, 112), (true, 193)] s7_base
def g7_162 : Grid3 := toGrid3 s7_162
open Cert Kids in
def c7_162 : Cert := (B (C 132 (B (C 76 (L 2) (C 89 (B (C 27 (L 1) (C 33 (BS (C 123 (L 2) (C 318 (BS (C 262 (B (C 206 (L 0) (C 219 (L 0) (C 303 (L 0) E)))) (C 268 (B (C 213 (L 0) (C 218 (L 0) (C 309 (L 0) E)))) (C 310 (L 0) E)))) E))) (C 39 (B (C 80 (L 1) (C 318 (R 0 0) E))) (C 45 (L 1) (C 81 (BS (C 27 (L 1) (C 45 (L 1) (C 318 (R 0 0) E)))) (C 123 (L 2) (C 318 (R 0 2) E)))))))) (C 94 (L 1) (C 124 (L 2) (C 318 (L 0) E)))))) (C 138 (B (C 83 (B (C 27 (L 1) (C 33 (R 0 1) (C 39 (R 0 2) (C 45 (L 1) (C 75 (L 2) (C 123 (L 2) (C 318 (R 0 2) E)))))))) (C 88 (B (C 34 (R 0 2) (C 45 (B (C 324 (F (C 120 (L 0) (C 156 (L 0) (C 162 (F (C 121 (L 0) (C 205 (L 0) (C 217 (L 0) E)))) (C 168 (L 2) E))))) E)) (C 325 (BS (C 27 (L 1) (C 269 (F (C 120 (B (C 213 (L 2) (C 226 (L 0) (C 310 (L 0) E)))) (C 150 (L 0) (C 156 (L 2) (C 162 (L 1) (C 168 (L 2) E)))))) (C 275 (B (C 27 (L 1) (C 220 (F (C 120 (L 0) (C 150 (L 1) (C 156 (L 1) (C 162 (L 2) (C 168 (L 2) E)))))) (C 225 (B (C 27 (L 0) (C 171 (L 0) (C 175 (L 1) (C 315 (L 0) E))))) (C 316 (L 0) E))))) (C 317 (B (C 262 (F (C 120 (L 0) (C 150 (L 0) (C 156 (L 0) (C 162 (L 0) (C 168 (L 0) E)))))) (C 274 (B (C 213 (L 0) (C 218 (L 0) (C 224 (L 0) (C 266 (L 0) E))))) (C 309 (L 0) E)))) E))))) E)))) (C 94 (B (C 34 (L 1) (C 39 (B (C 31 (L 1) (C 324 (B (C 24 (L 1) (C 268 (BS (C 212 (L 0) (C 225 (L 0) (C 309 (L 0) E)))) (C 274 (B (C 24 (L 0) (C 219 (L 0) (C 224 (L 0) (C 315 (L 0) E))))) (C 316 (L 0) E))))) E))) (C 324 (R 0 3) E)))) (C 130 (B (C 76 (R 0 2) (C 94 (R 0 2) (C 318 (R 0 3) E)))) (C 325 (B (C 76 (L 1) (C 123 (L 2) (C 269 (R 0 3) (C 275 (B (C 76 (L 1) (C 123 (L 2) (C 220 (L 0) (C 225 (L 1) (C 316 (L 0) E)))))) (C 317 (R 0 3) E)))))) E)))))) (C 143 (B (C 83 (L 1) (C 89 (B (C 34 (L 1) (C 39 (B (C 80 (L 1) (C 324 (B (C 73 (L 1) (C 268 (R 0 4) (C 274 (B (C 73 (L 0) (C 219 (L 0) (C 224 (L 1) (C 315 (L 0) E))))) (C 316 (L 0) E))))) E))) (C 81 (R 0 2) (C 324 (F (C 24 (L 1) (C 120 (L 0) (C 156 (L 1) (C 162 (L 1) (C 168 (L 2) E)))))) E))))) (C 233 (L 1) (C 324 (F (C 24 (L 1) (C 120 (L 0) (C 156 (L 0) (C 162 (L 1) (C 168 (L 2) E)))))) E))))) (C 234 (F (C 24 (L 1) (C 120 (L 0) (C 150 (B (C 132 (F (C 25 (L 1) (C 205 (L 1) (C 211 (L 1) (C 217 (L 0) E))))) (C 324 (F (C 25 (L 0) (C 205 (L 1) (C 211 (L 1) (C 217 (L 0) E))))) E))) (C 156 (L 1) (C 162 (B (C 132 (L 1) (C 142 (L 1) (C 178 (L 0) (C 184 (L 1) (C 324 (L 1) E)))))) (C 168 (B (C 132 (L 1) (C 142 (L 1) (C 178 (L 2) (C 184 (L 0) (C 324 (L 2) E)))))) E))))))) (C 325 (F (C 24 (L 0) (C 120 (L 0) (C 150 (F (C 25 (L 0) (C 205 (L 1) (C 211 (L 0) (C 217 (L 0) E))))) (C 156 (F (C 24 (L 0) (C 164 (L 1) (C 199 (L 0) (C 211 (F (C 24 (L 0) (C 219 (L 0) (C 248 (L 0) (C 261 (L 1) (C 266 (L 2) E)))))) (C 217 (L 0) E)))))) (C 162 (F (C 24 (L 0) (C 121 (L 0) (C 199 (L 0) (C 205 (L 1) (C 217 (L 2) E)))))) (C 168 (L 2) E))))))) E))))))
lemma h7_162 : BoundedPred (fun p => grid3Get g7_162 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_162 (by decide +kernel)

def s7_163 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 243), (false, 112), (true, 235)] s7_base
def g7_163 : Grid3 := toGrid3 s7_163
open Cert Kids in
def c7_163 : Cert := (B (C 181 (B (C 125 (B (C 82 (BS (C 26 (L 1) (C 32 (L 2) (C 45 (L 1) (C 74 (L 2) (C 165 (L 2) (C 311 (L 0) E))))))) (C 94 (L 0) (C 166 (L 2) (C 311 (L 0) E))))) (C 131 (B (C 76 (R 0 0) (C 81 (B (C 27 (L 1) (C 45 (L 1) (C 318 (B (C 262 (B (C 206 (L 0) (C 219 (L 0) (C 303 (L 0) E)))) (C 268 (B (C 213 (L 0) (C 218 (L 0) (C 309 (L 0) E)))) (C 310 (L 0) E)))) E)))) (C 94 (B (C 27 (L 1) (C 32 (L 1) (C 38 (L 1) (C 317 (L 0) E))))) (C 172 (L 2) (C 318 (F (C 120 (L 1) (C 150 (L 0) (C 156 (L 0) (C 162 (L 2) (C 168 (L 0) E)))))) E)))))) (C 143 (B (C 76 (L 0) (C 82 (B (C 27 (L 1) (C 32 (L 1) (C 38 (L 1) (C 74 (L 2) (C 317 (L 0) E)))))) (C 87 (L 1) (C 135 (L 1) (C 317 (L 0) E)))))) (C 173 (L 2) (C 318 (F (C 120 (F (C 128 (L 1) (C 150 (L 1) (C 156 (L 0) E)))) (C 150 (L 1) (C 156 (L 0) (C 162 (L 2) (C 168 (L 2) E)))))) E)))))) (C 192 (F (C 24 (L 1) (C 120 (L 1) (C 156 (F (C 24 (L 1) (C 211 (BS (C 132 (B (C 76 (L 0) (C 82 (L 1) (C 87 (L 1) (C 124 (L 2) (C 317 (L 0) E)))))) (C 136 (L 1) (C 324 (L 1) E)))) (C 217 (B (C 132 (L 0) (C 136 (L 1) (C 324 (L 1) E)))) E)))) (C 162 (F (C 24 (L 1) (C 121 (L 1) (C 205 (R 0 1) (C 217 (B (C 132 (L 0) (C 136 (L 1) (C 142 (L 1) (C 184 (L 1) (C 324 (L 0) E)))))) E))))) (C 168 (F (C 31 (L 0) (C 127 (L 2) (C 205 (L 0) (C 211 (B (C 132 (L 0) (C 136 (L 1) (C 142 (L 0) (C 184 (L 1) (C 324 (L 0) E)))))) (C 224 (L 2) E)))))) E)))))) (C 325 (B (C 174 (L 2) (C 191 (L 1) (C 269 (F (C 120 (F (C 128 (L 0) (C 150 (L 1) (C 156 (L 0) (C 175 (L 2) E))))) (C 150 (L 1) (C 156 (L 0) (C 162 (L 2) (C 168 (L 2) E)))))) (C 275 (B (C 174 (L 2) (C 190 (L 1) (C 220 (L 0) (C 225 (L 2) (C 316 (L 0) E)))))) (C 317 (F (C 120 (L 0) (C 150 (L 0) (C 156 (L 0) (C 162 (L 0) (C 168 (L 0) E)))))) E)))))) E))))
lemma h7_163 : BoundedPred (fun p => grid3Get g7_163 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_163 (by decide +kernel)

def s7_164 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 243), (false, 112), (true, 326)] s7_base
def g7_164 : Grid3 := toGrid3 s7_164
open Cert Kids in
def c7_164 : Cert := (F (C 24 (B (C 174 (L 0) (C 192 (L 0) (C 234 (L 0) (C 270 (B (C 167 (L 1) (C 192 (L 1) (C 214 (L 0) (C 234 (L 0) E))))) (C 276 (L 0) E)))))) (C 120 (F (C 31 (L 0) (C 128 (F (C 38 (L 1) (C 150 (F (C 158 (L 1) (C 200 (L 1) (C 206 (L 1) (C 231 (L 0) E))))) (C 182 (L 2) E)))) (C 150 (F (C 158 (L 1) (C 200 (L 0) (C 205 (B (C 174 (L 1) (C 234 (L 1) (C 270 (L 0) (C 276 (L 1) (C 318 (L 0) E)))))) (C 224 (L 0) E))))) (C 156 (F (C 31 (L 0) (C 164 (L 0) (C 199 (L 0) (C 212 (F (C 31 (L 0) (C 171 (L 0) (C 248 (L 1) (C 268 (L 2) (C 273 (L 2) E)))))) (C 224 (L 2) E)))))) (C 175 (F (C 38 (L 0) (C 135 (L 2) (C 183 (F (C 45 (L 0) (C 142 (L 2) (C 199 (L 0) (C 205 (L 2) E))))) (C 199 (L 0) (C 205 (L 2) (C 225 (L 2) (C 231 (L 2) E)))))))) E)))))) (C 150 (B (C 174 (L 1) (C 234 (L 1) (C 270 (B (C 167 (L 1) (C 214 (L 1) (C 234 (L 1) (C 311 (L 0) E))))) (C 276 (BS (C 174 (L 1) (C 221 (L 1) (C 233 (L 1) (C 317 (L 0) E))))) (C 318 (L 0) E)))))) (C 156 (B (C 174 (L 2) (C 192 (L 1) (C 234 (L 1) (C 270 (F (C 24 (L 0) (C 164 (L 0) (C 199 (L 1) (C 211 (L 2) (C 217 (L 2) E)))))) (C 276 (BS (C 174 (L 2) (C 221 (L 1) (C 233 (L 1) (C 317 (L 0) E))))) (C 318 (L 0) E))))))) (C 162 (B (C 174 (L 2) (C 192 (R 11 0) (C 234 (R 11 1) (C 270 (B (C 192 (L 1) (C 214 (L 2) (C 234 (L 2) (C 311 (L 0) E))))) (C 276 (F (C 24 (L 0) (C 121 (L 0) (C 199 (L 1) (C 205 (L 1) (C 217 (L 2) E)))))) (C 318 (L 0) E))))))) (C 168 (B (C 192 (L 2) (C 234 (L 2) (C 270 (B (C 192 (L 2) (C 214 (L 2) (C 234 (L 2) (C 311 (B (C 191 (L 2) (C 207 (L 2) (C 233 (L 0) (C 255 (L 0) (C 261 (L 0) (C 303 (L 0) E))))))) E))))) (C 276 (L 2) (C 318 (F (C 127 (F (C 135 (L 0) (C 177 (L 0) (C 183 (L 2) (C 199 (L 0) (C 205 (L 2) (C 231 (L 0) E))))))) (C 199 (L 0) (C 205 (L 0) (C 211 (L 0) (C 224 (L 2) E)))))) E)))))) E)))))))
lemma h7_164 : BoundedPred (fun p => grid3Get g7_164 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_164 (by decide +kernel)

def s7_165 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 243), (false, 112)] s7_base
def g7_165 : Grid3 := toGrid3 s7_165
open Cert Kids in
def c7_165 : Cert := (B (C 181 (R 0 0) (C 187 (R 0 1) (C 193 (R 0 2) (C 235 (R 0 3) (C 326 (R 0 4) E))))))
lemma h7_165 : BoundedPred (fun p => grid3Get g7_165 p = true) 11 :=
  chunk_sound (n := 7) (B := 11) (len := 5) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_164 (cacheOk_cons_pred h7_163 (cacheOk_cons_pred h7_162 (cacheOk_cons_pred h7_161 (cacheOk_cons_pred h7_157 cacheOk_nil))))) c7_165 (by decide +kernel)

def s7_166 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 243)] s7_base
def g7_166 : Grid3 := toGrid3 s7_166
open Cert Kids in
def c7_166 : Cert := (F (C 17 (R 0 0) (C 59 (R 0 1) (C 101 (R 0 2) (C 107 (R 0 3) (C 112 (R 0 4) E))))))
lemma h7_166 : BoundedPred (fun p => grid3Get g7_166 p = true) 12 :=
  chunk_sound (n := 7) (B := 12) (len := 5) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_165 (cacheOk_cons_pred h7_156 (cacheOk_cons_pred h7_152 (cacheOk_cons_pred h7_145 (cacheOk_cons_pred h7_136 cacheOk_nil))))) c7_166 (by decide +kernel)

def s7_167 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 327), (false, 101)] s7_base
def g7_167 : Grid3 := toGrid3 s7_167
open Cert Kids in
def c7_167 : Cert := (F (C 18 (R 2 1) (C 60 (R 2 0) (C 151 (F (C 19 (F (C 27 (L 0) (C 62 (L 1) (C 75 (L 0) (C 202 (L 0) (C 217 (L 0) E)))))) (C 61 (F (C 20 (L 1) (C 111 (F (C 166 (F (C 174 (L 0) (C 216 (L 0) (C 217 (L 0) E)))) (C 210 (FS (C 173 (L 0) (C 218 (F (C 226 (L 2) (C 261 (L 2) (C 273 (L 2) E)))) (C 260 (F (C 173 (L 0) (C 219 (L 2) (C 310 (F (C 173 (L 0) (C 220 (L 0) E))) (C 315 (L 2) E))))) (C 266 (L 2) E))))) E))) (C 117 (F (C 27 (L 0) (C 160 (L 0) (C 173 (L 0) (C 202 (L 0) (C 217 (L 0) E)))))) (C 202 (L 0) (C 210 (F (C 27 (L 0) (C 124 (L 0) (C 218 (R 0 3) (C 260 (F (C 27 (L 2) (C 124 (L 2) (C 219 (L 2) (C 310 (L 1) (C 315 (L 2) E)))))) (C 266 (L 2) E)))))) E)))))) (C 201 (L 1) (C 205 (F (C 19 (L 1) (C 213 (L 0) (C 250 (L 1) (C 255 (L 1) (C 259 (L 1) E)))))) (C 210 (B (C 223 (L 1) (C 242 (B (C 174 (L 1) (C 234 (L 1) (C 276 (L 1) (C 318 (L 0) E))))) (C 271 (L 2) (C 277 (B (C 223 (L 1) (C 241 (L 1) (C 318 (L 0) E)))) (C 319 (L 0) E)))))) E)))))) (C 156 (F (C 18 (F (C 26 (L 0) (C 68 (F (C 27 (L 1) (C 118 (F (C 171 (L 0) (C 217 (F (C 178 (L 1) (C 225 (F (C 185 (L 0) (C 233 (L 2) (C 268 (L 2) E)))) (C 267 (L 2) (C 273 (L 0) E))))) E))) (C 123 (L 0) (C 171 (L 0) (C 202 (L 0) (C 217 (B (C 242 (L 1) (C 271 (L 0) (C 277 (L 2) (C 319 (L 1) E))))) E))))))) (C 74 (L 0) (C 171 (L 0) (C 201 (L 1) (C 217 (B (C 242 (L 1) (C 271 (L 1) (C 277 (L 2) (C 319 (L 0) E))))) E))))))) (C 164 (R 2 2) (C 200 (L 1) (C 206 (B (C 223 (F (C 18 (L 0) (C 249 (L 1) (C 259 (L 0) E)))) (C 242 (L 1) (C 271 (L 0) (C 277 (L 1) (C 319 (L 1) E)))))) (C 210 (B (C 223 (B (C 173 (L 0) (C 193 (L 0) (C 264 (L 2) (C 312 (L 0) E))))) (C 242 (F (C 25 (L 1) (C 171 (L 1) (C 218 (F (C 32 (L 1) (C 178 (L 1) (C 226 (L 2) (C 255 (L 1) (C 261 (L 2) (C 273 (L 2) E))))))) (C 255 (L 0) (C 260 (F (C 25 (L 1) (C 171 (L 1) (C 219 (L 2) (C 304 (L 0) (C 310 (L 1) (C 315 (L 1) E))))))) (C 266 (L 2) E))))))) (C 271 (L 2) (C 277 (B (C 223 (L 0) (C 241 (L 1) (C 318 (L 2) E)))) (C 319 (L 0) E)))))) E)))))) (C 161 (F (C 25 (L 0) (C 169 (F (C 32 (L 0) (C 177 (F (C 39 (L 0) (C 185 (F (C 46 (L 0) (C 200 (L 0) (C 238 (L 0) E)))) (C 200 (L 0) (C 206 (L 2) (C 231 (L 2) E)))))) (C 200 (L 0) (C 205 (BS (C 223 (L 2) (C 242 (B (C 186 (L 1) (C 192 (L 1) (C 234 (L 1) (C 276 (L 1) (C 318 (L 0) E)))))) (C 271 (B (C 216 (L 2) (C 242 (L 2) (C 312 (L 0) E)))) (C 277 (L 0) (C 319 (L 0) E)))))) (C 224 (L 2) E)))))) (C 200 (L 1) (C 205 (F (C 25 (L 0) (C 171 (R 0 4) (C 213 (L 0) (C 249 (L 1) (C 255 (F (C 25 (L 0) (C 214 (L 1) (C 298 (L 1) (C 309 (L 1) (C 315 (L 1) E)))))) (C 260 (F (C 25 (L 0) (C 171 (L 2) (C 268 (L 2) (C 298 (L 1) (C 304 (L 2) (C 310 (BS (C 223 (L 0) (C 242 (L 1) (C 271 (L 2) (C 277 (L 2) (C 319 (L 2) E)))))) (C 315 (L 1) E)))))))) (C 266 (L 2) E)))))))) (C 211 (F (C 25 (B (C 223 (L 0) (C 242 (L 0) (C 271 (L 1) (C 277 (L 0) E))))) (C 170 (B (C 223 (L 2) (C 242 (L 1) (C 271 (L 2) (C 277 (L 0) (C 319 (L 0) E)))))) (C 249 (L 1) (C 254 (F (C 25 (L 0) (C 171 (L 2) (C 262 (L 0) (C 298 (L 2) (C 304 (L 2) (C 310 (R 0 5) (C 315 (L 2) E)))))))) (C 266 (L 2) E)))))) (C 217 (F (C 32 (L 0) (C 176 (L 2) (C 249 (L 1) (C 254 (L 2) (C 260 (B (C 242 (L 2) (C 271 (L 2) (C 277 (L 2) (C 319 (L 2) E))))) (C 273 (L 1) E))))))) E))))))) E))))))
lemma h7_167 : BoundedPred (fun p => grid3Get g7_167 p = true) 11 :=
  chunk_sound (n := 7) (B := 11) (len := 3) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_140 (cacheOk_cons_pred h7_33 (cacheOk_cons_pred h7_32 cacheOk_nil))) c7_167 (by decide +kernel)

def s7_168 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 327), (false, 107), (false, 17)] s7_base
def g7_168 : Grid3 := toGrid3 s7_168
open Cert Kids in
def c7_168 : Cert := (F (C 25 (F (C 68 (FS (C 76 (L 1) (C 118 (L 0) (C 124 (L 0) (C 129 (L 0) (C 153 (L 0) (C 175 (F (C 136 (L 0) (C 183 (L 0) (C 202 (L 0) (C 222 (L 0) (C 225 (L 1) (C 231 (L 0) E))))))) E))))))) (C 80 (L 0) (C 152 (L 0) (C 175 (F (C 87 (L 0) (C 183 (L 0) (C 201 (L 0) (C 225 (L 2) (C 231 (L 0) E)))))) E))))) (C 67 (F (C 26 (R 0 0) (C 117 (F (C 27 (L 0) (C 153 (L 0) (C 168 (F (C 176 (F (C 184 (F (C 192 (L 0) (C 202 (L 0) (C 220 (L 2) (C 238 (L 0) E))))) (C 202 (L 0) (C 219 (F (C 185 (L 2) (C 227 (L 2) (C 269 (L 2) (C 275 (L 2) E))))) (C 231 (L 0) E))))) (C 202 (L 0) (C 218 (F (C 177 (F (C 185 (L 0) (C 227 (L 2) (C 233 (L 2) (C 269 (L 2) E))))) (C 268 (L 2) (C 273 (L 0) E)))) (C 224 (F (C 183 (L 2) (C 267 (F (C 184 (L 2) (C 275 (L 2) (C 317 (L 2) E)))) E))) E))))) E)))) (C 122 (B (C 223 (L 0) (C 242 (L 0) (C 271 (L 0) (C 277 (L 0) (C 319 (L 0) E)))))) (C 152 (F (C 27 (L 0) (C 118 (L 1) (C 160 (L 0) (C 202 (L 0) (C 208 (L 1) (C 217 (L 0) E))))))) (C 168 (F (C 129 (L 0) (C 176 (F (C 136 (L 0) (C 184 (F (C 143 (L 0) (C 201 (L 0) (C 220 (L 2) (C 238 (L 0) E))))) (C 201 (L 0) (C 219 (L 2) (C 231 (L 2) E)))))) (C 201 (L 0) (C 218 (F (C 129 (B (C 242 (L 2) (C 271 (L 0) (C 277 (L 0) (C 319 (L 0) E))))) (C 177 (L 2) (C 250 (L 0) (C 268 (L 2) (C 273 (L 1) E)))))) (C 224 (F (C 136 (L 0) (C 183 (L 2) (C 250 (L 0) (C 267 (L 1) E))))) E)))))) E)))))) (C 73 (F (C 32 (L 0) (C 116 (F (C 124 (L 0) (C 152 (L 0) (C 172 (L 0) (C 175 (L 0) E))))) (C 129 (F (C 39 (L 0) (C 151 (F (C 159 (L 0) (C 201 (L 1) (C 207 (L 2) (C 231 (L 0) E))))) (C 182 (F (C 46 (L 0) (C 190 (L 0) (C 200 (L 0) (C 232 (L 2) (C 238 (L 0) E)))))) E)))) (C 151 (F (C 117 (L 0) (C 159 (F (C 118 (L 0) (C 202 (L 0) (C 214 (L 1) (C 224 (L 0) E))))) (C 201 (L 1) (C 207 (L 1) (C 224 (L 0) E)))))) (C 175 (F (C 39 (L 0) (C 136 (F (C 46 (L 0) (C 186 (L 0) (C 190 (L 0) (C 200 (L 0) (C 238 (L 0) E)))))) (C 183 (FS (C 46 (L 0) (C 143 (L 2) (C 191 (L 0) (C 200 (L 0) (C 226 (L 2) (C 238 (L 0) E))))))) (C 200 (L 0) (C 225 (L 2) (C 231 (L 2) E))))))) E)))))) (C 151 (F (C 26 (L 0) (C 68 (F (C 27 (L 0) (C 118 (L 1) (C 124 (L 0) (C 160 (L 0) (C 202 (L 0) (C 217 (L 0) E))))))) (C 159 (F (C 27 (L 0) (C 69 (L 1) (C 202 (L 0) (C 214 (L 1) (C 217 (L 0) E)))))) (C 201 (L 1) (C 207 (L 1) (C 217 (L 0) E))))))) (C 168 (F (C 32 (L 1) (C 80 (F (C 39 (L 0) (C 130 (L 0) (C 136 (F (C 46 (L 0) (C 179 (L 0) (C 190 (L 0) (C 200 (L 0) (C 238 (L 0) E)))))) (C 183 (R 0 1) (C 200 (L 0) (C 231 (L 2) E))))))) (C 176 (F (C 39 (L 0) (C 87 (F (C 46 (L 0) (C 137 (L 0) (C 143 (L 2) (C 191 (L 0) (C 200 (L 0) (C 238 (L 0) E))))))) (C 184 (F (C 46 (L 0) (C 94 (L 2) (C 200 (L 0) (C 220 (L 2) (C 238 (L 0) E)))))) (C 200 (L 0) (C 219 (L 2) (C 231 (L 2) E))))))) (C 200 (L 0) (C 218 (F (C 32 (L 2) (C 80 (F (C 39 (L 2) (C 130 (L 0) (C 136 (L 2) (C 184 (L 2) (C 249 (L 0) E)))))) (C 177 (L 2) (C 249 (L 0) (C 268 (L 2) (C 273 (L 2) E))))))) (C 224 (F (C 39 (L 0) (C 87 (L 2) (C 183 (L 2) (C 249 (L 0) (C 267 (L 2) E)))))) E))))))) E))))))
lemma h7_168 : BoundedPred (fun p => grid3Get g7_168 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_168 (by decide +kernel)

def s7_169 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 327), (false, 107), (false, 150)] s7_base
def g7_169 : Grid3 := toGrid3 s7_169
open Cert Kids in
def c7_169 : Cert := (F (C 18 (F (C 26 (L 0) (C 68 (F (C 27 (L 1) (C 118 (L 1) (C 123 (L 0) (C 160 (L 0) (C 202 (L 0) (C 217 (L 1) E))))))) (C 74 (L 0) (C 159 (F (C 27 (L 0) (C 69 (L 1) (C 202 (L 0) (C 215 (L 1) (C 217 (L 0) E)))))) (C 201 (L 1) (C 217 (L 2) E))))))) (C 158 (F (C 19 (F (C 27 (L 0) (C 69 (L 1) (C 75 (L 0) (C 202 (L 0) (C 217 (L 0) E)))))) (C 201 (L 1) (C 210 (F (C 26 (L 1) (C 218 (F (C 226 (L 2) (C 250 (L 0) (C 261 (L 2) (C 273 (L 2) E))))) (C 250 (L 1) (C 260 (F (C 26 (L 2) (C 219 (L 2) (C 310 (L 1) (C 315 (L 2) E))))) (C 266 (L 2) E)))))) E)))) (C 200 (L 1) (C 206 (B (C 223 (F (C 18 (L 0) (C 249 (L 1) (C 259 (L 0) E)))) (C 242 (L 1) (C 271 (L 0) (C 277 (L 1) (C 319 (L 1) E)))))) (C 210 (B (C 223 (L 0) (C 242 (B (C 174 (L 0) (C 186 (B (C 125 (L 0) (C 130 (L 1) (C 276 (L 1) (C 318 (L 0) E))))) (C 234 (L 1) (C 276 (L 1) (C 318 (L 0) E)))))) (C 271 (L 2) (C 277 (B (C 223 (L 1) (C 241 (L 1) (C 318 (L 2) E)))) (C 319 (L 0) E)))))) E))))))
lemma h7_169 : BoundedPred (fun p => grid3Get g7_169 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_169 (by decide +kernel)

def s7_170 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 327), (false, 107), (false, 161)] s7_base
def g7_170 : Grid3 := toGrid3 s7_170
open Cert Kids in
def c7_170 : Cert := (F (C 24 (B (C 223 (B (C 173 (L 2) (C 193 (L 0) (C 264 (BS (C 193 (L 1) (C 208 (B (C 193 (B (C 137 (L 0) (C 143 (L 1) (C 185 (L 1) E)))) (C 298 (L 1) E))) (C 214 (L 1) (C 305 (L 1) E))))) (C 312 (L 1) E))))) (C 242 (B (C 174 (L 0) (C 186 (L 0) (C 192 (L 1) (C 234 (L 0) (C 276 (L 0) E)))))) (C 271 (B (C 216 (R 0 0) (C 242 (L 1) (C 312 (R 5 0) E)))) (C 277 (L 0) (C 319 (B (C 216 (L 1) (C 241 (L 1) (C 264 (R 5 0) (C 276 (L 0) E))))) E)))))) (C 169 (F (C 31 (F (C 39 (L 0) (C 81 (L 0) (C 87 (F (C 46 (L 0) (C 130 (L 0) (C 143 (L 2) (C 191 (L 0) (C 200 (L 0) (C 238 (L 0) E))))))) (C 184 (F (C 46 (L 0) (C 94 (L 2) (C 200 (L 0) (C 234 (L 2) (C 238 (L 0) E)))))) (C 200 (L 0) (C 231 (L 2) E))))))) (C 177 (F (C 38 (F (C 46 (L 0) (C 88 (L 0) (C 94 (L 2) (C 200 (L 0) (C 238 (L 0) E)))))) (C 199 (F (C 39 (L 2) (C 207 (L 0) (C 249 (L 1) (C 255 (L 2) E))))) (C 231 (L 2) E)))) (C 199 (F (C 32 (L 2) (C 207 (L 0) (C 249 (L 1) (C 255 (F (C 32 (L 1) (C 214 (L 0) (C 298 (L 1) (C 310 (L 1) E))))) (C 261 (L 2) (C 273 (L 2) E))))))) (C 212 (F (C 31 (L 2) (C 220 (L 1) (C 248 (L 2) (C 268 (L 2) (C 273 (L 2) E)))))) (C 224 (L 2) E)))))) (C 199 (B (C 223 (B (C 173 (L 2) (C 193 (L 0) (C 264 (L 2) (C 312 (L 0) E))))) (C 242 (L 1) (C 271 (B (C 216 (L 2) (C 242 (L 0) (C 312 (L 0) E)))) (C 277 (L 1) (C 319 (L 0) E)))))) (C 211 (F (C 24 (F (C 32 (B (C 223 (L 2) (C 242 (L 0) (C 271 (L 1) E)))) (C 74 (B (C 223 (L 0) (C 242 (F (C 124 (L 0) (C 129 (L 0) (C 177 (L 0) (C 273 (L 1) E))))) (C 271 (L 1) (C 277 (L 0) E))))) (C 80 (F (C 39 (L 0) (C 123 (L 0) (C 136 (L 2) (C 184 (L 2) (C 249 (L 2) E)))))) (C 177 (L 2) (C 249 (L 2) (C 273 (L 2) E))))))) (C 170 (F (C 31 (B (C 223 (L 2) (C 242 (L 1) (C 271 (L 2) (C 277 (L 1) (C 319 (L 1) E)))))) (C 220 (L 1) (C 226 (L 2) (C 248 (L 2) (C 273 (L 2) E)))))) (C 248 (B (C 223 (L 2) (C 242 (L 0) (C 271 (L 2) (C 277 (L 1) (C 319 (L 1) E)))))) (C 261 (F (C 24 (F (C 32 (L 1) (C 74 (F (C 124 (L 0) (C 129 (F (C 137 (L 0) (C 173 (L 0) (C 179 (L 0) (C 185 (L 0) E))))) E))) (C 80 (F (C 39 (L 1) (C 123 (L 0) (C 136 (L 2) (C 298 (L 1) E))))) (C 298 (L 1) E))))) (C 297 (L 2) (C 315 (L 1) E)))) (C 266 (F (C 31 (L 2) (C 177 (L 2) (C 274 (L 2) (C 297 (L 2) (C 310 (L 2) (C 316 (L 1) E))))))) E)))))) (C 217 (F (C 31 (F (C 39 (L 0) (C 81 (L 0) (C 87 (L 2) (C 183 (L 2) (C 249 (L 0) E)))))) (C 176 (L 2) (C 248 (L 1) (C 260 (F (C 31 (F (C 39 (L 1) (C 81 (L 1) (C 87 (L 2) (C 184 (L 2) (C 270 (L 0) (C 298 (L 0) E))))))) (C 177 (L 2) (C 268 (L 2) (C 297 (L 2) (C 310 (L 2) (C 316 (L 1) E))))))) (C 273 (L 1) E)))))) E))))))
lemma h7_170 : BoundedPred (fun p => grid3Get g7_170 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_170 (by decide +kernel)

def s7_171 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 327), (false, 107)] s7_base
def g7_171 : Grid3 := toGrid3 s7_171
open Cert Kids in
def c7_171 : Cert := (F (C 17 (R 0 0) (C 150 (R 0 1) (C 161 (R 0 2) E))))
lemma h7_171 : BoundedPred (fun p => grid3Get g7_171 p = true) 11 :=
  chunk_sound (n := 7) (B := 11) (len := 3) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_170 (cacheOk_cons_pred h7_169 (cacheOk_cons_pred h7_168 cacheOk_nil))) c7_171 (by decide +kernel)

def s7_172 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 327), (false, 112), (false, 120)] s7_base
def g7_172 : Grid3 := toGrid3 s7_172
open Cert Kids in
def c7_172 : Cert := (F (C 31 (R 4 1) (C 128 (R 4 0) (C 150 (F (C 32 (L 0) (C 158 (F (C 166 (L 0) (C 201 (L 1) (C 212 (L 0) (C 224 (L 0) E))))) (C 200 (L 1) (C 205 (B (C 223 (B (C 167 (L 2) (C 173 (L 2) (C 193 (L 1) (C 264 (L 2) (C 312 (L 1) E)))))) (C 242 (L 1) (C 271 (B (C 216 (L 2) (C 242 (L 1) (C 312 (L 0) E)))) (C 277 (B (C 223 (L 1) (C 241 (L 1) (C 318 (L 0) E)))) (C 319 (L 0) E)))))) (C 224 (L 2) E)))))) (C 156 (F (C 31 (F (C 39 (L 0) (C 81 (L 0) (C 87 (F (C 46 (L 2) (C 130 (L 0) (C 143 (F (C 165 (L 0) (C 200 (F (C 166 (L 2) (C 208 (L 1) (C 250 (L 0) (C 256 (L 1) E))))) E))) (C 165 (L 0) (C 200 (L 2) (C 238 (L 0) E))))))) (C 165 (L 0) (C 200 (L 2) (C 231 (L 2) E))))))) (C 164 (B (C 223 (L 2) (C 242 (L 1) (C 271 (L 1) (C 277 (L 0) (C 319 (L 0) E)))))) (C 199 (F (C 32 (L 2) (C 165 (L 0) (C 207 (L 1) (C 249 (L 1) (C 255 (F (C 32 (L 1) (C 165 (L 0) (C 298 (L 1) (C 310 (L 1) E))))) (C 261 (L 2) (C 273 (L 2) E)))))))) (C 212 (F (C 31 (L 2) (C 171 (F (C 32 (L 2) (C 221 (L 0) (C 227 (L 2) (C 249 (L 0) (C 273 (L 2) E)))))) (C 248 (L 2) (C 268 (L 2) (C 273 (L 2) E)))))) (C 224 (L 2) E)))))) (C 175 (B (C 223 (B (C 193 (L 2) (C 264 (BS (C 193 (L 2) (C 208 (L 1) (C 214 (L 2) (C 305 (B (C 192 (L 2) (C 201 (L 1) (C 213 (L 1) (C 249 (L 2) (C 255 (L 0) (C 297 (L 2) E))))))) E))))) (C 312 (B (C 192 (L 1) (C 257 (F (C 38 (L 1) (C 135 (L 2) (C 183 (L 2) (C 199 (L 2) (C 205 (L 2) E)))))) (C 262 (L 1) (C 304 (L 0) E))))) E)))) (C 242 (B (C 186 (L 2) (C 192 (L 2) (C 234 (L 2) (C 276 (L 2) (C 318 (L 2) E)))))) (C 271 (B (C 216 (R 0 2) (C 242 (B (C 186 (L 2) (C 192 (L 2) (C 234 (L 2) (C 311 (L 2) E))))) (C 312 (B (C 209 (L 1) (C 241 (L 2) (C 256 (B (C 202 (L 1) (C 241 (L 2) (C 297 (L 0) E)))) (C 262 (BS (C 209 (L 1) (C 240 (L 0) (C 303 (L 0) E)))) (C 304 (L 0) E)))))) E)))) (C 277 (B (C 223 (B (C 192 (L 1) (C 215 (L 2) (C 311 (L 1) E)))) (C 241 (L 2) (C 318 (B (C 216 (L 1) (C 240 (L 0) (C 262 (R 0 3) (C 268 (L 0) (C 310 (L 0) E)))))) E)))) (C 319 (F (C 38 (B (C 216 (L 1) (C 241 (L 1) (C 264 (L 1) E)))) (C 135 (F (C 45 (L 0) (C 185 (L 0) (C 190 (F (C 199 (L 0) (C 240 (L 0) E))) (C 199 (L 0) (C 238 (L 0) E)))))) (C 183 (F (C 45 (L 0) (C 142 (F (C 192 (L 0) (C 199 (L 0) E))) (C 199 (L 0) (C 205 (L 2) (C 238 (L 0) E)))))) (C 199 (L 0) (C 205 (L 2) (C 225 (L 2) (C 231 (L 2) E)))))))) E)))))) E))))))
lemma h7_172 : BoundedPred (fun p => grid3Get g7_172 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 2) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_112 (cacheOk_cons_pred h7_111 cacheOk_nil)) c7_172 (by decide +kernel)

def s7_173 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 327), (false, 112), (false, 150)] s7_base
def g7_173 : Grid3 := toGrid3 s7_173
open Cert Kids in
def c7_173 : Cert := (F (C 25 (L 0) (C 158 (R 2 0) (C 200 (L 1) (C 205 (B (C 223 (B (C 167 (L 2) (C 173 (L 2) (C 193 (L 0) (C 264 (L 2) (C 312 (L 1) E)))))) (C 242 (L 1) (C 271 (B (C 216 (L 0) (C 242 (L 1) (C 312 (L 0) E)))) (C 277 (B (C 223 (L 1) (C 241 (L 1) (C 318 (L 1) E)))) (C 319 (L 0) E)))))) (C 211 (F (C 25 (L 0) (C 219 (B (C 242 (L 1) (C 271 (L 2) (C 277 (L 2) (C 319 (L 0) E))))) (C 249 (L 1) (C 254 (F (C 25 (L 0) (C 220 (L 2) (C 262 (L 0) (C 298 (L 2) (C 304 (L 2) (C 310 (L 1) (C 315 (L 1) E)))))))) (C 266 (L 2) E)))))) (C 217 (F (C 32 (L 0) (C 225 (L 2) (C 249 (L 1) (C 254 (L 2) (C 260 (L 2) (C 273 (L 2) E))))))) E)))))))
lemma h7_173 : BoundedPred (fun p => grid3Get g7_173 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 1) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_139 cacheOk_nil) c7_173 (by decide +kernel)

def s7_174 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 327), (false, 112), (false, 162)] s7_base
def g7_174 : Grid3 := toGrid3 s7_174
open Cert Kids in
def c7_174 : Cert := (F (C 24 (B (C 223 (B (C 173 (L 2) (C 193 (L 0) (C 264 (BS (C 193 (L 1) (C 208 (B (C 193 (B (C 137 (L 2) (C 143 (L 1) (C 185 (L 0) E)))) (C 298 (L 0) E))) (C 214 (L 0) (C 305 (F (C 80 (L 1) (C 128 (L 1) (C 200 (L 0) E)))) E))))) (C 312 (BS (C 192 (L 1) (C 257 (BS (C 192 (L 1) (C 201 (L 0) (C 207 (L 0) (C 249 (L 0) E))))) E))) E))))) (C 242 (F (C 32 (L 0) (C 74 (L 0) (C 80 (L 0) (C 128 (L 1) (C 224 (L 1) E)))))) (C 271 (B (C 216 (R 0 0) (C 242 (L 1) (C 312 (F (C 80 (L 1) (C 128 (F (C 87 (L 1) (C 178 (L 0) (C 184 (L 1) (C 200 (L 1) (C 231 (L 1) E)))))) (C 200 (L 1) (C 224 (L 1) E))))) E)))) (C 277 (L 0) (C 319 (B (C 216 (R 0 2) (C 241 (L 1) (C 264 (B (C 209 (R 0 1) (C 214 (L 0) (C 241 (L 1) (C 256 (B (C 202 (L 0) (C 241 (L 1) E))) E))))) (C 276 (L 0) E))))) E)))))) (C 121 (F (C 31 (F (C 39 (L 0) (C 81 (L 0) (C 87 (F (C 46 (L 2) (C 130 (L 0) (C 143 (L 2) (C 172 (L 0) (C 191 (L 0) (C 200 (L 2) (C 238 (L 0) E)))))))) (C 172 (L 0) (C 184 (F (C 46 (L 0) (C 94 (L 2) (C 200 (L 0) (C 234 (L 2) (C 238 (L 0) E)))))) (C 200 (L 2) (C 231 (L 2) E)))))))) (C 171 (F (C 32 (L 0) (C 200 (L 0) (C 224 (L 2) E)))) (C 177 (F (C 38 (F (C 46 (L 0) (C 88 (L 0) (C 94 (L 2) (C 200 (L 0) (C 238 (L 0) E)))))) (C 199 (F (C 39 (L 2) (C 207 (L 0) (C 249 (L 1) (C 255 (L 2) E))))) (C 231 (L 2) E)))) (C 199 (B (C 223 (L 2) (C 242 (L 1) (C 271 (L 2) (C 277 (L 1) (C 319 (L 0) E)))))) (C 224 (L 2) E)))))) (C 199 (F (C 25 (L 0) (C 207 (L 1) (C 249 (L 1) (C 254 (F (C 25 (L 0) (C 214 (L 1) (C 262 (L 0) (C 298 (L 1) (C 304 (L 2) (C 310 (L 1) (C 315 (L 1) E)))))))) (C 266 (L 2) E)))))) (C 205 (F (C 24 (F (C 32 (L 2) (C 74 (L 0) (C 80 (F (C 39 (L 2) (C 123 (L 0) (C 136 (L 2) (C 214 (L 2) (C 249 (L 1) E)))))) (C 214 (L 0) (C 249 (L 1) (C 273 (L 2) E))))))) (C 213 (L 0) (C 248 (B (C 223 (L 2) (C 242 (L 0) (C 271 (L 1) (C 277 (L 1) (C 319 (L 1) E)))))) (C 261 (F (C 24 (F (C 32 (L 1) (C 74 (F (C 124 (L 0) (C 129 (F (C 137 (L 0) (C 173 (L 0) (C 179 (L 0) (C 185 (L 0) E))))) E))) (C 80 (F (C 39 (L 1) (C 123 (L 0) (C 136 (L 2) (C 298 (L 1) E))))) (C 298 (L 1) E))))) (C 297 (L 2) (C 315 (L 1) E)))) (C 266 (L 2) E)))))) (C 217 (B (C 242 (F (C 31 (L 1) (C 128 (L 2) (C 225 (L 2) (C 248 (L 1) (C 254 (L 2) (C 267 (L 2) (C 273 (L 2) E)))))))) (C 271 (F (C 31 (B (C 242 (L 1) (C 312 (L 1) E))) (C 128 (L 2) (C 225 (L 2) (C 248 (L 2) (C 254 (L 2) E)))))) (C 277 (L 2) (C 319 (F (C 31 (L 1) (C 128 (L 2) (C 225 (L 2) (C 248 (L 1) (C 254 (L 2) (C 267 (L 2) (C 273 (L 2) E)))))))) E))))) E))))))
lemma h7_174 : BoundedPred (fun p => grid3Get g7_174 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_174 (by decide +kernel)

def s7_175 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 327), (false, 112), (false, 168)] s7_base
def g7_175 : Grid3 := toGrid3 s7_175
open Cert Kids in
def c7_175 : Cert := (F (C 31 (R 4 0) (C 127 (B (C 223 (B (C 193 (L 2) (C 264 (FS (C 38 (L 2) (C 135 (F (C 45 (L 2) (C 178 (L 2) (C 190 (L 1) (C 199 (L 2) E))))) (C 177 (L 2) (C 183 (L 2) (C 199 (L 2) (C 205 (L 2) E))))))) (C 312 (BS (C 192 (L 2) (C 257 (FS (C 38 (L 1) (C 135 (L 2) (C 177 (L 2) (C 183 (L 2) (C 199 (L 2) (C 205 (L 2) E))))))) (C 262 (L 1) (C 304 (L 0) E))))) E)))) (C 242 (B (C 186 (L 2) (C 192 (L 0) (C 234 (L 0) (C 276 (L 2) (C 318 (L 2) E)))))) (C 271 (B (C 216 (R 0 1) (C 242 (B (C 186 (L 2) (C 192 (L 2) (C 234 (L 2) (C 311 (L 0) E))))) (C 312 (B (C 209 (R 0 2) (C 241 (L 2) (C 256 (BS (C 202 (L 1) (C 241 (L 2) (C 297 (L 0) E)))) (C 262 (BS (C 209 (L 0) (C 240 (L 0) (C 303 (L 0) E)))) (C 304 (L 0) E)))))) E)))) (C 277 (B (C 223 (B (C 192 (L 2) (C 215 (L 2) (C 311 (F (C 135 (L 1) (C 177 (L 1) (C 183 (L 1) (C 199 (L 1) (C 205 (L 0) E)))))) E)))) (C 241 (L 2) (C 318 (B (C 216 (L 1) (C 240 (L 0) (C 262 (R 0 5) (C 268 (L 0) (C 310 (L 0) E)))))) E)))) (C 319 (B (C 216 (R 0 3) (C 241 (L 2) (C 264 (B (C 209 (R 0 2) (C 214 (L 2) (C 241 (L 2) (C 256 (R 0 4) (C 304 (L 0) E)))))) (C 276 (B (C 216 (L 1) (C 220 (L 2) (C 240 (L 0) (C 268 (L 0) (C 310 (L 0) E)))))) (C 311 (B (C 209 (L 0) (C 240 (L 0) (C 257 (L 0) (C 275 (L 0) (C 303 (L 0) E)))))) E)))))) E)))))) (C 199 (B (C 223 (L 1) (C 242 (L 1) (C 271 (B (C 216 (L 1) (C 242 (L 1) (C 312 (L 0) E)))) (C 277 (L 1) (C 319 (L 0) E)))))) (C 205 (F (C 31 (L 2) (C 213 (L 0) (C 248 (B (C 223 (L 1) (C 242 (L 1) (C 271 (L 1) (C 277 (L 1) (C 319 (L 1) E)))))) (C 260 (B (C 223 (L 2) (C 242 (L 2) (C 271 (L 2) (C 277 (B (C 223 (L 2) (C 241 (L 1) (C 318 (L 2) E)))) (C 319 (L 2) E)))))) (C 273 (L 2) E)))))) (C 211 (F (C 31 (F (C 39 (L 0) (C 81 (L 0) (C 87 (L 2) (C 135 (L 2) (C 221 (L 0) (C 249 (L 0) E))))))) (C 128 (L 2) (C 219 (F (C 31 (L 2) (C 248 (L 2) (C 273 (L 2) E)))) (C 248 (L 1) (C 254 (B (C 223 (B (C 193 (L 2) (C 264 (L 2) (C 312 (L 2) E)))) (C 242 (L 2) (C 271 (L 2) (C 277 (L 1) (C 319 (L 2) E)))))) (C 267 (B (C 242 (L 2) (C 277 (L 2) (C 319 (L 2) E)))) (C 273 (L 2) E)))))))) (C 224 (L 2) E)))))))
lemma h7_175 : BoundedPred (fun p => grid3Get g7_175 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 1) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_112 cacheOk_nil) c7_175 (by decide +kernel)

def s7_176 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 327), (false, 112)] s7_base
def g7_176 : Grid3 := toGrid3 s7_176
open Cert Kids in
def c7_176 : Cert := (F (C 24 (R 2 1) (C 120 (R 0 2) (C 150 (R 0 3) (C 156 (R 5 0) (C 162 (R 0 4) (C 168 (R 0 5) E)))))))
lemma h7_176 : BoundedPred (fun p => grid3Get g7_176 p = true) 11 :=
  chunk_sound (n := 7) (B := 11) (len := 6) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_175 (cacheOk_cons_pred h7_174 (cacheOk_cons_pred h7_173 (cacheOk_cons_pred h7_172 (cacheOk_cons_pred h7_154 (cacheOk_cons_pred h7_96 cacheOk_nil)))))) c7_176 (by decide +kernel)

def s7_177 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286), (true, 327)] s7_base
def g7_177 : Grid3 := toGrid3 s7_177
open Cert Kids in
def c7_177 : Cert := (F (C 17 (R 2 1) (C 59 (R 2 0) (C 101 (R 0 2) (C 107 (R 0 3) (C 112 (R 0 4) E))))))
lemma h7_177 : BoundedPred (fun p => grid3Get g7_177 p = true) 12 :=
  chunk_sound (n := 7) (B := 12) (len := 5) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_176 (cacheOk_cons_pred h7_171 (cacheOk_cons_pred h7_167 (cacheOk_cons_pred h7_152 (cacheOk_cons_pred h7_145 cacheOk_nil))))) c7_177 (by decide +kernel)

def s7_178 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 286)] s7_base
def g7_178 : Grid3 := toGrid3 s7_178
open Cert Kids in
def c7_178 : Cert := (B (C 230 (R 0 0) (C 243 (R 0 1) (C 327 (R 0 2) E))))
lemma h7_178 : BoundedPred (fun p => grid3Get g7_178 p = true) 13 :=
  chunk_sound (n := 7) (B := 13) (len := 3) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_177 (cacheOk_cons_pred h7_166 (cacheOk_cons_pred h7_135 cacheOk_nil))) c7_178 (by decide +kernel)

def s7_179 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 292), (true, 242)] s7_base
def g7_179 : Grid3 := toGrid3 s7_179
open Cert Kids in
def c7_179 : Cert := (B (C 188 (R 9 2) (C 192 (B (C 139 (R 9 0) (C 142 (L 1) (C 331 (R 8 1) E)))) (C 332 (R 8 3) E))))
lemma h7_179 : BoundedPred (fun p => grid3Get g7_179 p = true) 12 :=
  chunk_sound (n := 7) (B := 12) (len := 4) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_87 (cacheOk_cons_pred h7_46 (cacheOk_cons_pred h7_10 (cacheOk_cons_pred h7_2 cacheOk_nil)))) c7_179 (by decide +kernel)

def s7_180 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 292), (true, 333), (false, 17)] s7_base
def g7_180 : Grid3 := toGrid3 s7_180
open Cert Kids in
def c7_180 : Cert := (F (C 25 (F (C 33 (L 0) (C 61 (R 0 0) (C 80 (L 0) (C 103 (R 0 1) (C 126 (B (C 230 (L 0) (C 241 (F (C 87 (L 0) (C 134 (L 0) (C 152 (L 0) (C 176 (L 1) (C 182 (L 2) E)))))) (C 277 (B (C 223 (L 0) (C 241 (L 0) E))) (C 283 (L 0) (C 325 (L 0) E)))))) E)))))) (C 60 (R 0 2) (C 73 (R 4 5) (C 102 (R 0 3) (C 119 (R 4 4) E))))))
lemma h7_180 : BoundedPred (fun p => grid3Get g7_180 p = true) 11 :=
  chunk_sound (n := 7) (B := 11) (len := 6) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_154 (cacheOk_cons_pred h7_153 (cacheOk_cons_pred h7_79 (cacheOk_cons_pred h7_73 (cacheOk_cons_pred h7_7 (cacheOk_cons_pred h7_6 cacheOk_nil)))))) c7_180 (by decide +kernel)

def s7_181 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 292), (true, 333), (false, 59), (false, 18)] s7_base
def g7_181 : Grid3 := toGrid3 s7_181
open Cert Kids in
def c7_181 : Cert := (F (C 26 (F (C 34 (L 0) (C 69 (F (C 125 (F (C 175 (B (C 230 (L 0) (C 241 (L 1) (C 277 (L 0) (C 283 (F (C 183 (L 1) (C 225 (L 2) (C 231 (L 2) E)))) (C 325 (L 2) E)))))) E)) (C 126 (F (C 134 (B (C 230 (L 0) (C 241 (L 1) (C 277 (L 0) (C 283 (L 0) (C 325 (L 0) E)))))) (C 174 (L 0) (C 176 (F (C 135 (L 0) (C 223 (L 0) (C 226 (L 1) (C 231 (L 2) E))))) (C 182 (F (C 141 (F (C 191 (L 0) (C 223 (L 0) (C 226 (L 1) E)))) (C 223 (L 0) (C 225 (L 2) (C 238 (L 0) E))))) E))))) E))) (C 81 (L 0) (C 104 (F (C 160 (L 0) (C 175 (F (C 183 (L 0) (C 209 (L 0) (C 225 (L 1) (C 231 (L 2) E))))) E))) (C 126 (F (C 134 (F (C 142 (L 0) (C 153 (L 0) (C 177 (L 0) (C 189 (L 0) E))))) (C 153 (L 0) (C 176 (F (C 135 (L 0) (C 202 (L 0) (C 226 (L 1) (C 231 (L 2) E))))) (C 182 (F (C 141 (L 0) (C 202 (L 0) (C 225 (L 2) (C 238 (L 0) E))))) E))))) E)))))) (C 68 (R 0 0) (C 74 (R 4 2) (C 103 (R 0 1) (C 119 (F (C 33 (L 0) (C 81 (L 0) (C 127 (B (C 230 (L 0) (C 241 (L 0) (C 277 (B (C 223 (L 0) (C 241 (L 0) (C 318 (L 0) E)))) (C 283 (L 0) (C 325 (L 0) E)))))) (C 152 (B (C 230 (L 0) (C 241 (L 2) (C 277 (L 0) (C 283 (B (C 230 (L 0) (C 240 (L 2) (C 324 (L 0) E)))) (C 325 (L 0) E)))))) (C 169 (F (C 33 (L 2) (C 81 (L 0) (C 128 (B (C 230 (L 2) (C 241 (L 0) (C 277 (B (C 223 (L 0) (C 241 (L 0) (C 318 (L 0) E)))) (C 283 (L 0) (C 325 (L 0) E)))))) (C 201 (L 1) (C 219 (L 1) (C 224 (L 2) E))))))) (C 175 (F (C 134 (B (C 230 (L 2) (C 241 (L 1) (C 277 (B (C 223 (L 0) (C 241 (L 2) (C 318 (L 0) E)))) (C 283 (L 0) (C 325 (L 0) E)))))) (C 201 (L 0) (C 218 (F (C 135 (L 0) (C 226 (L 1) (C 268 (L 0) (C 274 (L 2) (C 280 (L 2) E)))))) (C 231 (L 2) E))))) E))))))) E))))))
lemma h7_181 : BoundedPred (fun p => grid3Get g7_181 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 3) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_148 (cacheOk_cons_pred h7_70 (cacheOk_cons_pred h7_69 cacheOk_nil))) c7_181 (by decide +kernel)

def s7_182 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 292), (true, 333), (false, 59), (false, 102)] s7_base
def g7_182 : Grid3 := toGrid3 s7_182
open Cert Kids in
def c7_182 : Cert := (F (C 19 (R 2 1) (C 110 (R 2 0) (C 152 (F (C 20 (F (C 76 (L 1) (C 217 (F (C 83 (L 0) (C 225 (L 0) (C 267 (L 1) (C 273 (L 2) E))))) E))) (C 111 (F (C 167 (F (C 217 (B (C 230 (L 0) (C 241 (L 2) (C 277 (L 2) (C 283 (F (C 225 (L 2) (C 267 (L 0) (C 273 (L 2) E)))) (C 325 (L 0) E)))))) E)) (C 210 (F (C 174 (L 0) (C 218 (B (C 230 (L 0) (C 241 (L 0) (C 277 (L 2) (C 283 (L 0) (C 325 (L 0) E)))))) (C 260 (F (C 174 (L 0) (C 219 (L 0) (C 310 (F (C 174 (L 0) (C 220 (L 1) E))) (C 315 (L 1) E))))) (C 266 (F (C 181 (L 0) (C 225 (L 2) (C 309 (F (C 181 (L 2) (C 226 (L 0) (C 317 (L 0) E)))) (C 322 (L 0) E))))) E))))) E))) (C 202 (L 0) (C 207 (L 1) (C 210 (F (C 27 (L 1) (C 218 (F (C 34 (L 0) (C 226 (L 0) (C 256 (L 1) (C 261 (L 1) (C 273 (L 2) E)))))) (C 256 (L 1) (C 260 (F (C 27 (L 1) (C 219 (L 1) (C 310 (L 1) (C 315 (L 1) E))))) (C 266 (F (C 34 (L 0) (C 225 (L 2) (C 309 (L 1) (C 322 (L 0) E))))) E)))))) E)))))) (C 158 (F (C 19 (F (C 27 (L 1) (C 69 (F (C 124 (FS (C 132 (L 0) (C 174 (F (C 224 (F (C 232 (L 2) (C 274 (L 2) (C 280 (L 0) E)))) E)) (C 180 (L 0) (C 224 (L 0) E))))) (C 217 (F (C 131 (L 0) (C 225 (F (C 233 (L 2) (C 268 (L 0) (C 280 (L 2) E)))) (C 267 (F (C 131 (L 2) (C 226 (L 0) (C 317 (L 1) (C 322 (L 2) E))))) (C 273 (L 2) E))))) E))) (C 75 (F (C 34 (L 0) (C 118 (R 0 2) (C 131 (L 0) (C 202 (L 0) (C 224 (L 0) E)))))) (C 202 (L 0) (C 217 (F (C 34 (L 0) (C 82 (L 1) (C 225 (L 0) (C 267 (L 1) (C 273 (L 2) E)))))) E)))))) (C 201 (L 1) (C 210 (F (C 26 (L 1) (C 218 (F (C 33 (L 1) (C 226 (L 0) (C 261 (L 1) (C 273 (L 2) E))))) (C 260 (F (C 26 (L 1) (C 219 (L 1) (C 310 (L 1) (C 315 (L 1) E))))) (C 266 (F (C 33 (L 1) (C 225 (L 2) (C 309 (L 1) (C 322 (L 0) E))))) E))))) E)))) (C 161 (F (C 26 (F (C 34 (L 0) (C 76 (F (C 131 (L 0) (C 176 (L 1) (C 224 (F (C 183 (L 2) (C 274 (L 2) (C 280 (L 0) E)))) E)))) (C 82 (L 0) (C 176 (L 0) (C 202 (L 0) (C 224 (L 0) E))))))) (C 169 (F (C 33 (L 0) (C 177 (L 0) (C 201 (B (C 230 (L 0) (C 277 (L 0) (C 283 (L 1) (C 325 (L 0) E))))) (C 207 (L 1) (C 212 (B (C 230 (L 2) (C 241 (L 1) (C 277 (L 0) (C 283 (L 1) (C 325 (L 0) E)))))) (C 224 (L 2) E))))))) (C 201 (L 1) (C 207 (L 1) (C 211 (F (C 26 (B (C 230 (L 0) (C 241 (L 1) (C 277 (L 2) (C 283 (L 1) (C 325 (L 1) E)))))) (C 170 (B (C 230 (L 2) (C 241 (L 1) (C 277 (L 0) (C 283 (L 1) (C 325 (L 0) E)))))) (C 256 (L 1) (C 261 (L 1) (C 266 (B (C 230 (L 1) (C 241 (L 1) (C 277 (L 2) (C 283 (L 1) (C 325 (L 2) E)))))) E)))))) (C 217 (F (C 33 (L 1) (C 176 (B (C 230 (L 2) (C 241 (L 0) (C 277 (L 2) (C 283 (L 0) (C 325 (L 0) E)))))) (C 256 (L 1) (C 260 (B (C 230 (L 2) (C 241 (L 1) (C 277 (L 2) (C 283 (L 1) (C 325 (L 0) E)))))) (C 273 (L 2) E)))))) E))))))) E))))))
lemma h7_182 : BoundedPred (fun p => grid3Get g7_182 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 2) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_102 (cacheOk_cons_pred h7_101 cacheOk_nil)) c7_182 (by decide +kernel)

def s7_183 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 292), (true, 333), (false, 59), (false, 112), (false, 25)] s7_base
def g7_183 : Grid3 := toGrid3 s7_183
open Cert Kids in
def c7_183 : Cert := (F (C 33 (L 0) (C 75 (F (C 34 (L 1) (C 125 (F (C 175 (B (C 230 (L 0) (C 241 (L 1) (C 277 (L 0) (C 283 (F (C 183 (L 1) (C 225 (L 2) (C 231 (L 2) E)))) (C 325 (L 2) E)))))) E)) (C 127 (F (C 135 (L 0) (C 153 (L 0) (C 177 (L 0) (C 182 (F (C 142 (L 0) (C 190 (L 0) (C 202 (L 0) (C 226 (L 1) (C 232 (L 2) (C 238 (L 0) E))))))) E))))) (C 153 (L 0) (C 175 (F (C 134 (B (C 230 (L 0) (C 241 (L 1) (C 277 (L 0) (C 283 (L 0) (C 325 (L 0) E)))))) (C 202 (L 0) (C 225 (L 1) (C 231 (L 2) E))))) E)))))) (C 81 (L 0) (C 127 (F (C 135 (L 0) (C 152 (L 0) (C 177 (L 0) (C 182 (L 0) E))))) (C 152 (F (C 34 (L 0) (C 76 (L 1) (C 160 (L 0) (C 202 (L 0) (C 208 (L 1) (C 224 (L 0) E))))))) (C 175 (F (C 134 (B (C 230 (L 0) (C 241 (L 1) (C 277 (L 0) (C 283 (L 0) (C 325 (L 0) E)))))) (C 201 (L 0) (C 225 (L 1) (C 231 (L 2) E))))) E)))))))
lemma h7_183 : BoundedPred (fun p => grid3Get g7_183 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_183 (by decide +kernel)

def s7_184 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 292), (true, 333), (false, 59), (false, 112), (false, 120)] s7_base
def g7_184 : Grid3 := toGrid3 s7_184
open Cert Kids in
def c7_184 : Cert := (F (C 32 (L 0) (C 128 (F (C 136 (L 0) (C 151 (F (C 159 (F (C 167 (L 0) (C 202 (L 0) (C 213 (L 1) (C 231 (L 0) E))))) (C 201 (L 0) (C 207 (F (C 166 (L 1) (C 262 (L 1) (C 280 (L 0) E)))) (C 213 (B (C 230 (L 0) (C 277 (L 1) (C 283 (L 0) (C 325 (L 0) E))))) (C 231 (L 0) E)))))) (C 164 (B (C 230 (L 2) (C 241 (L 0) (C 277 (L 0) (C 283 (L 0) (C 325 (L 0) E)))))) (C 182 (F (C 143 (L 0) (C 190 (L 0) (C 200 (L 0) (C 213 (L 0) (C 232 (L 2) (C 238 (L 0) E))))))) E))))) (C 151 (F (C 33 (L 0) (C 159 (F (C 34 (L 0) (C 167 (F (C 219 (L 0) (C 224 (F (C 232 (F (C 240 (L 0) (C 268 (L 0) E))) (C 268 (L 0) (C 274 (L 2) (C 280 (L 0) E))))) E))) (C 202 (L 0) (C 212 (B (C 230 (L 1) (C 241 (L 1) (C 277 (L 0) (C 283 (L 1) (C 325 (L 0) E)))))) (C 224 (F (C 232 (L 2) (C 261 (L 0) (C 274 (L 2) (C 280 (L 0) E))))) E)))))) (C 201 (B (C 230 (L 0) (C 277 (L 1) (C 283 (L 1) (C 325 (L 0) E))))) (C 207 (L 1) (C 212 (B (C 230 (L 1) (C 241 (L 1) (C 277 (L 0) (C 283 (L 1) (C 325 (L 0) E)))))) (C 224 (L 0) E))))))) (C 163 (B (C 230 (L 2) (C 241 (L 1) (C 277 (L 0) (C 283 (B (C 230 (L 2) (C 240 (L 1) (C 324 (L 0) E)))) (C 325 (L 0) E)))))) (C 175 (F (C 135 (F (C 143 (L 0) (C 185 (L 0) (C 190 (L 0) (C 200 (L 0) (C 213 (L 0) (C 238 (L 0) E))))))) (C 183 (F (C 142 (F (C 192 (L 0) (C 200 (L 0) (C 213 (L 0) E)))) (C 200 (B (C 230 (L 0) (C 277 (L 1) (C 283 (L 0) (C 325 (L 0) E))))) (C 212 (F (C 143 (L 0) (C 220 (L 0) (C 249 (L 1) (C 262 (L 1) (C 268 (L 0) E)))))) (C 238 (L 0) E))))) (C 200 (L 0) (C 212 (B (C 230 (L 2) (C 241 (L 1) (C 277 (L 0) (C 283 (L 1) (C 325 (L 0) E)))))) (C 225 (L 2) (C 231 (L 2) E))))))) E))))))
lemma h7_184 : BoundedPred (fun p => grid3Get g7_184 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_184 (by decide +kernel)

def s7_185 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 292), (true, 333), (false, 59), (false, 112), (false, 151)] s7_base
def g7_185 : Grid3 := toGrid3 s7_185
open Cert Kids in
def c7_185 : Cert := (F (C 26 (F (C 34 (L 0) (C 76 (L 1) (C 82 (L 0) (C 160 (L 0) (C 202 (L 0) (C 224 (L 0) E))))))) (C 159 (F (C 27 (L 1) (C 167 (F (C 217 (B (C 230 (L 0) (C 241 (L 2) (C 277 (L 2) (C 283 (F (C 225 (L 2) (C 267 (L 0) (C 273 (L 2) E)))) (C 325 (L 0) E)))))) E)) (C 202 (L 0) (C 211 (F (C 27 (L 1) (C 219 (L 1) (C 261 (F (C 27 (L 1) (C 220 (L 1) (C 311 (L 1) (C 315 (L 1) E))))) (C 266 (F (C 34 (L 0) (C 226 (L 0) (C 274 (L 2) (C 310 (L 1) (C 316 (L 1) (C 322 (L 0) E))))))) E))))) (C 217 (B (C 230 (L 0) (C 241 (L 2) (C 277 (L 2) (C 283 (B (C 230 (L 0) (C 240 (L 2) (C 324 (L 0) E)))) (C 325 (L 0) E)))))) E)))))) (C 201 (L 1) (C 207 (L 1) (C 211 (F (C 26 (L 1) (C 219 (L 1) (C 256 (L 1) (C 261 (L 1) (C 266 (L 1) E)))))) (C 217 (F (C 33 (L 1) (C 225 (L 0) (C 256 (L 1) (C 260 (B (C 230 (L 1) (C 241 (L 1) (C 277 (L 2) (C 283 (L 1) (C 325 (L 0) E)))))) (C 273 (L 2) E)))))) E)))))))
lemma h7_185 : BoundedPred (fun p => grid3Get g7_185 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_185 (by decide +kernel)

def s7_186 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 292), (true, 333), (false, 59), (false, 112), (false, 162)] s7_base
def g7_186 : Grid3 := toGrid3 s7_186
open Cert Kids in
def c7_186 : Cert := (F (C 25 (F (C 33 (B (C 230 (L 0) (C 241 (L 0) (C 283 (L 0) E)))) (C 75 (F (C 34 (L 1) (C 125 (F (C 177 (L 0) (C 224 (F (C 184 (L 1) (C 232 (L 2) (C 274 (L 2) (C 280 (L 0) E))))) E))) (C 128 (B (C 230 (L 0) (C 241 (L 0) (C 277 (L 0) (C 283 (L 0) (C 325 (L 0) E)))))) (C 202 (L 0) (C 224 (L 1) E)))))) (C 81 (L 0) (C 128 (L 0) (C 201 (L 1) (C 224 (L 1) E))))))) (C 121 (B (C 230 (L 2) (C 241 (L 1) (C 277 (B (C 223 (L 2) (C 241 (L 1) (C 318 (L 0) E)))) (C 283 (B (C 230 (L 2) (C 240 (L 1) (C 324 (L 0) E)))) (C 325 (L 0) E)))))) (C 200 (L 1) (C 212 (F (C 25 (L 1) (C 122 (F (C 32 (L 1) (C 172 (L 1) (C 178 (L 0) (C 249 (L 1) (C 273 (L 1) E)))))) (C 249 (L 1) (C 262 (L 1) (C 266 (L 1) E)))))) (C 217 (B (C 230 (L 2) (C 241 (B (C 181 (L 0) (C 185 (B (C 132 (L 0) (C 142 (L 1) (C 324 (L 0) E)))) (C 191 (L 1) (C 282 (L 1) (C 324 (L 0) E)))))) (C 277 (L 2) (C 283 (B (C 230 (L 0) (C 240 (L 1) (C 324 (L 0) E)))) (C 325 (L 0) E)))))) E))))))
lemma h7_186 : BoundedPred (fun p => grid3Get g7_186 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_186 (by decide +kernel)

def s7_187 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 292), (true, 333), (false, 59), (false, 112), (false, 168)] s7_base
def g7_187 : Grid3 := toGrid3 s7_187
open Cert Kids in
def c7_187 : Cert := (F (C 32 (L 0) (C 127 (B (C 230 (F (C 135 (F (C 143 (L 2) (C 178 (L 0) (C 190 (L 0) (C 200 (L 1) (C 213 (L 2) E)))))) (C 177 (L 2) (C 183 (F (C 142 (L 2) (C 200 (L 0) (C 212 (L 2) E)))) (C 200 (L 0) (C 212 (L 2) E)))))) (C 241 (L 0) (C 277 (B (C 223 (B (C 192 (L 2) (C 215 (L 0) (C 311 (L 2) E)))) (C 241 (L 2) (C 318 (B (C 216 (L 0) (C 240 (L 0) (C 262 (L 0) (C 268 (L 0) (C 310 (L 0) E)))))) E)))) (C 283 (BS (C 230 (L 2) (C 240 (L 0) (C 324 (L 0) E)))) (C 325 (FS (C 135 (L 0) (C 177 (L 0) (C 183 (F (C 142 (L 0) (C 200 (L 0) (C 212 (L 0) (C 238 (L 0) E))))) (C 200 (L 0) (C 212 (L 0) (C 231 (L 2) E))))))) E)))))) (C 200 (L 1) (C 211 (B (C 230 (L 2) (C 241 (R 2 1) (C 277 (B (C 223 (L 2) (C 241 (L 2) (C 318 (L 0) E)))) (C 283 (R 2 0) (C 325 (L 0) E)))))) (C 224 (L 2) E))))))
lemma h7_187 : BoundedPred (fun p => grid3Get g7_187 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_187 (by decide +kernel)

def s7_188 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 292), (true, 333), (false, 59), (false, 112)] s7_base
def g7_188 : Grid3 := toGrid3 s7_188
open Cert Kids in
def c7_188 : Cert := (F (C 25 (R 0 0) (C 120 (R 0 1) (C 151 (R 0 2) (C 162 (R 0 3) (C 168 (R 0 4) E))))))
lemma h7_188 : BoundedPred (fun p => grid3Get g7_188 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 5) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_187 (cacheOk_cons_pred h7_186 (cacheOk_cons_pred h7_185 (cacheOk_cons_pred h7_184 (cacheOk_cons_pred h7_183 cacheOk_nil))))) c7_188 (by decide +kernel)

def s7_189 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 292), (true, 333), (false, 59)] s7_base
def g7_189 : Grid3 := toGrid3 s7_189
open Cert Kids in
def c7_189 : Cert := (F (C 18 (R 0 0) (C 102 (R 0 1) (C 112 (R 0 2) E))))
lemma h7_189 : BoundedPred (fun p => grid3Get g7_189 p = true) 11 :=
  chunk_sound (n := 7) (B := 11) (len := 3) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_188 (cacheOk_cons_pred h7_182 (cacheOk_cons_pred h7_181 cacheOk_nil))) c7_189 (by decide +kernel)

def s7_190 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 292), (true, 333), (false, 101)] s7_base
def g7_190 : Grid3 := toGrid3 s7_190
open Cert Kids in
def c7_190 : Cert := (F (C 18 (R 2 3) (C 60 (R 2 2) (C 151 (F (C 19 (R 2 1) (C 61 (R 2 0) (C 201 (L 1) (C 205 (L 1) (C 210 (F (C 26 (L 1) (C 218 (F (C 33 (L 1) (C 226 (L 0) (C 254 (L 1) (C 273 (L 2) E))))) (C 254 (L 1) (C 260 (F (C 26 (L 1) (C 219 (L 1) (C 303 (L 1) (C 315 (L 1) E))))) (C 266 (F (C 33 (L 1) (C 225 (L 2) (C 303 (L 2) (C 309 (L 1) (C 322 (L 0) E)))))) E)))))) E)))))) (C 156 (F (C 18 (F (C 26 (F (C 34 (L 1) (C 69 (L 1) (C 81 (L 0) (C 178 (L 0) (C 202 (L 0) (C 224 (L 1) E))))))) (C 68 (F (C 27 (L 1) (C 118 (F (C 171 (F (C 179 (L 0) (C 221 (L 1) (C 224 (L 0) E)))) (C 217 (F (C 178 (L 0) (C 225 (F (C 185 (L 0) (C 233 (L 2) (C 268 (L 0) (C 280 (L 2) E))))) (C 267 (F (C 178 (L 0) (C 226 (L 0) (C 317 (L 0) (C 322 (L 1) E))))) (C 273 (L 2) E))))) E))) (C 123 (F (C 34 (L 1) (C 131 (L 0) (C 167 (L 0) (C 173 (FS (C 34 (L 0) (C 202 (L 0) (C 224 (L 0) E)))) (C 178 (L 0) (C 202 (L 0) (C 224 (L 1) E)))))))) (C 171 (F (C 34 (L 0) (C 130 (L 0) (C 202 (L 0) (C 221 (L 1) (C 224 (L 0) E)))))) (C 202 (L 0) (C 217 (B (C 230 (L 0) (C 241 (L 1) (C 277 (L 2) (C 283 (B (C 230 (L 0) (C 240 (L 1) (C 324 (L 0) E)))) (C 325 (L 0) E)))))) E))))))) (C 74 (F (C 33 (L 0) (C 117 (F (C 34 (L 1) (C 125 (L 1) (C 167 (L 0) (C 173 (R 0 6) (C 178 (L 0) (C 202 (L 0) (C 224 (L 1) E)))))))) (C 130 (L 0) (C 178 (L 0) (C 201 (L 1) (C 224 (L 1) E))))))) (C 171 (F (C 33 (L 2) (C 81 (L 0) (C 201 (L 1) (C 221 (L 1) (C 224 (L 0) E)))))) (C 201 (L 1) (C 217 (L 1) E))))))) (C 164 (R 0 5) (C 200 (L 1) (C 206 (F (C 18 (B (C 230 (L 1) (C 277 (L 1) (C 283 (B (C 230 (F (C 26 (L 0) (C 68 (L 1) (C 74 (L 2) (C 266 (L 1) E))))) (C 324 (L 1) E))) (C 325 (L 1) E))))) (C 249 (L 1) (C 259 (L 1) E)))) (C 210 (F (C 25 (L 1) (C 171 (F (C 32 (L 0) (C 221 (L 1) (C 225 (L 0) (C 249 (L 1) (C 273 (L 2) E)))))) (C 218 (B (C 230 (L 2) (C 241 (L 1) (C 277 (L 2) (C 283 (L 0) (C 325 (L 0) E)))))) (C 249 (L 1) (C 255 (L 1) (C 260 (FS (C 25 (B (C 230 (L 0) (C 241 (L 1) (C 277 (L 0) (C 283 (B (C 230 (L 1) (C 240 (L 1) (C 324 (L 1) E)))) (C 325 (L 2) E)))))) (C 171 (L 1) (C 219 (B (C 230 (L 2) (C 241 (L 1) (C 277 (L 2) (C 283 (L 1) (C 325 (L 0) E)))))) (C 304 (L 1) (C 310 (FS (C 25 (B (C 230 (L 0) (C 241 (B (C 181 (L 0) (C 185 (L 1) E))) (C 277 (L 0) (C 283 (L 1) (C 325 (L 1) E)))))) (C 171 (L 1) E))) (C 315 (L 1) E))))))) (C 266 (B (C 230 (L 2) (C 241 (L 1) (C 277 (L 2) (C 283 (L 1) (C 325 (L 2) E)))))) E)))))))) E)))))) (C 161 (F (C 25 (R 0 4) (C 169 (F (C 32 (L 0) (C 177 (L 0) (C 200 (F (C 33 (L 0) (C 208 (L 1) (C 254 (L 1) (C 273 (L 0) E))))) (C 205 (BS (C 230 (L 2) (C 241 (L 1) (C 277 (L 0) (C 283 (L 1) (C 325 (L 0) E)))))) (C 224 (L 2) E)))))) (C 200 (L 1) (C 205 (F (C 25 (L 1) (C 171 (R 0 9) (C 213 (F (C 25 (L 1) (C 249 (L 1) (C 266 (L 1) E)))) (C 249 (L 1) (C 255 (L 1) (C 260 (R 0 8) (C 266 (L 1) E)))))))) (C 211 (F (C 25 (B (C 230 (L 0) (C 241 (L 1) (C 277 (L 0) (C 283 (L 1) (C 325 (L 1) E)))))) (C 170 (B (C 230 (L 2) (C 241 (L 1) (C 277 (L 0) (C 283 (L 1) (C 325 (L 0) E)))))) (C 249 (L 1) (C 254 (F (C 25 (L 1) (C 171 (L 1) (C 262 (L 1) (C 304 (L 2) (C 310 (R 0 7) (C 315 (L 1) E))))))) (C 266 (F (C 32 (L 1) (C 177 (L 0) (C 274 (L 2) (C 303 (L 2) (C 316 (L 1) (C 322 (L 1) E))))))) E)))))) (C 217 (B (C 230 (L 2) (C 241 (F (C 32 (L 1) (C 176 (L 0) (C 254 (L 0) (C 260 (B (C 181 (L 2) (C 185 (L 1) (C 191 (L 0) (C 282 (L 1) (C 324 (L 1) E)))))) (C 273 (L 2) E)))))) (C 277 (L 2) (C 283 (B (C 230 (L 2) (C 240 (L 1) (C 324 (L 2) E)))) (C 325 (L 2) E)))))) E))))))) E))))))
lemma h7_190 : BoundedPred (fun p => grid3Get g7_190 p = true) 11 :=
  chunk_sound (n := 7) (B := 11) (len := 6) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_186 (cacheOk_cons_pred h7_183 (cacheOk_cons_pred h7_109 (cacheOk_cons_pred h7_104 (cacheOk_cons_pred h7_14 (cacheOk_cons_pred h7_13 cacheOk_nil)))))) c7_190 (by decide +kernel)

def s7_191 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 292), (true, 333), (false, 107), (false, 17), (false, 25)] s7_base
def g7_191 : Grid3 := toGrid3 s7_191
open Cert Kids in
def c7_191 : Cert := (F (C 33 (L 0) (C 68 (B (C 230 (L 0) (C 241 (B (C 181 (L 0) (C 185 (L 1) (C 191 (L 1) (C 282 (B (C 181 (L 0) (C 190 (L 1) (C 226 (L 0) (C 232 (BS (C 181 (L 0) (C 189 (L 1) (C 322 (L 0) E)))) (C 323 (L 0) E)))))) (C 324 (B (C 174 (L 0) (C 190 (L 1) (C 281 (L 0) E)))) E)))))) (C 277 (F (C 76 (L 1) (C 118 (L 0) (C 124 (L 0) (C 129 (L 0) (C 153 (L 0) (C 175 (L 0) E))))))) (C 283 (B (C 230 (L 0) (C 240 (B (C 181 (L 0) (C 184 (L 1) (C 190 (L 1) (C 232 (R 0 0) (C 323 (L 0) E)))))) (C 324 (F (C 76 (L 2) (C 118 (L 0) (C 124 (L 0) (C 153 (L 0) (C 175 (L 0) E)))))) E)))) (C 325 (B (C 223 (L 0) (C 240 (B (C 174 (L 0) (C 184 (L 1) (C 190 (L 1) (C 281 (L 0) E))))) (C 282 (F (C 76 (L 0) (C 118 (L 0) (C 124 (L 0) (C 153 (L 0) (C 175 (L 0) E)))))) E)))) E)))))) (C 80 (L 0) (C 152 (F (C 34 (L 0) (C 69 (L 1) (C 160 (L 0) (C 202 (L 0) (C 208 (L 1) (C 224 (L 0) E))))))) (C 175 (B (C 230 (L 0) (C 241 (L 1) (C 277 (L 0) (C 283 (L 0) (C 325 (L 0) E)))))) E))))))
lemma h7_191 : BoundedPred (fun p => grid3Get g7_191 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_191 (by decide +kernel)

def s7_192 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 292), (true, 333), (false, 107), (false, 17), (false, 67)] s7_base
def g7_192 : Grid3 := toGrid3 s7_192
open Cert Kids in
def c7_192 : Cert := (F (C 26 (F (C 34 (L 1) (C 76 (F (C 129 (L 0) (C 175 (B (C 230 (L 1) (C 241 (L 1) (C 277 (L 1) (C 283 (FS (C 183 (L 1) (C 225 (L 2) (C 231 (L 2) E)))) (C 325 (L 2) E)))))) E))) (C 82 (L 0) (C 118 (F (C 174 (L 0) (C 175 (FS (C 183 (F (C 191 (L 0) (C 223 (L 0) (C 226 (L 1) (C 238 (L 0) E))))) (C 223 (L 0) (C 225 (F (C 184 (L 1) (C 275 (L 2) (C 280 (L 2) E)))) (C 231 (L 2) E))))) E))) (C 129 (L 0) (C 153 (L 0) (C 175 (B (C 230 (L 1) (C 241 (L 1) (C 277 (L 0) (C 283 (L 0) (C 325 (L 0) E)))))) E)))))))) (C 117 (F (C 27 (F (C 83 (L 0) (C 175 (R 0 1) E))) (C 153 (F (C 209 (L 0) (C 217 (B (C 230 (L 0) (C 241 (L 2) (C 277 (L 2) (C 283 (R 2 0) (C 325 (L 0) E)))))) E))) (C 168 (FS (C 34 (L 0) (C 176 (B (C 230 (L 1) (C 241 (L 0) (C 277 (B (C 223 (L 0) (C 241 (L 0) (C 318 (L 0) E)))) (C 283 (L 0) (C 325 (L 0) E)))))) (C 202 (L 0) (C 218 (B (C 230 (L 0) (C 241 (L 1) (C 277 (L 2) (C 283 (L 1) (C 325 (L 1) E)))))) (C 224 (F (C 183 (F (C 191 (L 2) (C 233 (L 2) (C 239 (L 0) (C 268 (L 2) E))))) (C 267 (F (C 184 (L 2) (C 275 (L 2) (C 317 (L 1) (C 323 (L 1) E))))) (C 280 (L 2) E)))) E)))))) E)))) (C 122 (F (C 33 (L 0) (C 130 (L 0) (C 152 (F (C 34 (L 0) (C 160 (L 0) (C 202 (L 0) (C 208 (L 1) (C 221 (L 1) (C 224 (L 0) E))))))) (C 172 (F (C 33 (L 2) (C 201 (L 1) (C 224 (L 0) E)))) (C 175 (B (C 230 (L 0) (C 241 (L 1) (C 277 (L 0) (C 283 (L 0) (C 325 (L 0) E)))))) E)))))) (C 152 (F (C 27 (L 1) (C 118 (F (C 174 (L 0) (C 217 (FS (C 181 (L 0) (C 225 (F (C 233 (L 2) (C 268 (L 0) (C 280 (L 2) E)))) (C 267 (F (C 181 (L 2) (C 226 (L 0) (C 317 (L 0) (C 322 (L 2) E))))) (C 273 (L 2) E))))) E))) (C 160 (F (C 215 (L 1) (C 217 (R 0 3) E))) (C 202 (L 0) (C 208 (L 1) (C 217 (R 0 2) E))))))) (C 168 (F (C 33 (L 0) (C 129 (L 0) (C 176 (F (C 136 (L 0) (C 184 (F (C 143 (L 0) (C 201 (L 0) (C 220 (L 0) (C 238 (L 0) E))))) (C 201 (L 0) (C 219 (L 1) (C 231 (L 2) E)))))) (C 201 (L 1) (C 218 (F (C 33 (L 1) (C 129 (L 0) (C 177 (L 1) (C 268 (L 1) (C 273 (L 2) E)))))) (C 224 (F (C 136 (L 0) (C 183 (L 2) (C 267 (L 2) (C 280 (L 2) E))))) E))))))) E))))))
lemma h7_192 : BoundedPred (fun p => grid3Get g7_192 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_192 (by decide +kernel)

def s7_193 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 292), (true, 333), (false, 107), (false, 17), (false, 73)] s7_base
def g7_193 : Grid3 := toGrid3 s7_193
open Cert Kids in
def c7_193 : Cert := (F (C 32 (L 0) (C 116 (F (C 33 (L 0) (C 124 (F (C 34 (L 0) (C 153 (L 0) (C 175 (F (C 183 (F (C 191 (L 0) (C 202 (L 0) (C 226 (L 1) (C 238 (L 0) E))))) (C 202 (L 0) (C 225 (F (C 184 (L 1) (C 275 (L 2) (C 280 (L 2) E)))) (C 231 (L 2) E))))) E)))) (C 152 (F (C 34 (L 0) (C 125 (L 1) (C 160 (L 0) (C 202 (L 0) (C 208 (L 1) (C 221 (L 1) (C 224 (L 0) E)))))))) (C 172 (F (C 33 (L 2) (C 201 (L 1) (C 224 (L 0) E)))) (C 175 (B (C 230 (L 0) (C 241 (L 1) (C 277 (L 0) (C 283 (L 0) (C 325 (L 0) E)))))) E)))))) (C 129 (L 0) (C 151 (F (C 33 (L 0) (C 117 (F (C 34 (L 0) (C 125 (L 1) (C 160 (L 0) (C 173 (F (C 34 (L 0) (C 202 (L 0) (C 224 (L 0) E)))) (C 202 (L 0) (C 221 (L 1) (C 224 (L 0) E)))))))) (C 159 (F (C 34 (L 0) (C 118 (F (C 174 (F (C 224 (F (C 232 (L 2) (C 274 (L 2) (C 280 (L 0) E)))) E)) (C 221 (L 1) (C 224 (L 0) E)))) (C 202 (L 0) (C 214 (L 1) (C 224 (L 0) E)))))) (C 201 (L 1) (C 207 (L 1) (C 224 (L 0) E))))))) (C 175 (B (C 230 (L 0) (C 241 (L 1) (C 277 (L 0) (C 283 (L 0) (C 325 (L 0) E)))))) E))))))
lemma h7_193 : BoundedPred (fun p => grid3Get g7_193 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_193 (by decide +kernel)

def s7_194 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 292), (true, 333), (false, 107), (false, 17), (false, 168)] s7_base
def g7_194 : Grid3 := toGrid3 s7_194
open Cert Kids in
def c7_194 : Cert := (B (C 230 (L 2) (C 241 (L 1) (C 277 (B (C 223 (L 1) (C 241 (L 1) (C 318 (L 0) E)))) (C 283 (B (C 230 (L 2) (C 240 (L 1) (C 324 (L 0) E)))) (C 325 (L 0) E))))))
lemma h7_194 : BoundedPred (fun p => grid3Get g7_194 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_194 (by decide +kernel)

def s7_195 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 292), (true, 333), (false, 107), (false, 17)] s7_base
def g7_195 : Grid3 := toGrid3 s7_195
open Cert Kids in
def c7_195 : Cert := (F (C 25 (R 0 1) (C 67 (R 0 2) (C 73 (R 0 3) (C 151 (R 0 0) (C 168 (R 0 4) E))))))
lemma h7_195 : BoundedPred (fun p => grid3Get g7_195 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 5) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_194 (cacheOk_cons_pred h7_193 (cacheOk_cons_pred h7_192 (cacheOk_cons_pred h7_191 (cacheOk_cons_pred h7_82 cacheOk_nil))))) c7_195 (by decide +kernel)

def s7_196 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 292), (true, 333), (false, 107), (false, 150)] s7_base
def g7_196 : Grid3 := toGrid3 s7_196
open Cert Kids in
def c7_196 : Cert := (F (C 18 (F (C 26 (F (C 34 (L 0) (C 69 (L 1) (C 81 (L 0) (C 160 (L 0) (C 202 (L 0) (C 224 (L 0) E))))))) (C 68 (B (C 230 (L 1) (C 241 (B (C 181 (L 1) (C 282 (FS (C 27 (L 1) (C 118 (L 1) (C 123 (B (C 181 (L 2) (C 226 (L 0) (C 232 (L 2) (C 323 (L 0) E))))) (C 160 (L 1) (C 217 (L 1) E)))))) (C 324 (BS (C 174 (L 0) (C 268 (L 2) (C 281 (F (C 27 (L 0) (C 118 (L 1) (C 123 (L 0) (C 160 (L 1) (C 217 (L 1) E)))))) (C 316 (L 2) E))))) E)))) (C 277 (F (C 27 (L 0) (C 118 (L 1) (C 123 (L 0) (C 160 (L 0) (C 202 (L 0) (C 217 (L 2) E))))))) (C 283 (B (C 230 (B (C 174 (L 0) (C 180 (L 1) (C 222 (L 0) (C 317 (L 2) E))))) (C 240 (R 0 0) (C 324 (F (C 27 (L 2) (C 118 (F (C 172 (L 0) (C 217 (L 0) E))) (C 123 (L 0) (C 160 (L 0) (C 202 (L 0) (C 217 (L 0) E))))))) E)))) (C 325 (B (C 223 (L 0) (C 240 (R 0 1) (C 270 (L 0) (C 282 (F (C 27 (L 0) (C 118 (F (C 172 (L 0) (C 217 (L 0) E))) (C 123 (L 0) (C 160 (L 0) (C 202 (L 2) (C 217 (L 0) E))))))) (C 317 (L 0) E)))))) E)))))) (C 74 (F (C 33 (L 0) (C 117 (F (C 34 (L 0) (C 125 (L 1) (C 160 (L 0) (C 173 (F (C 34 (L 0) (C 202 (L 0) (C 224 (L 0) E)))) (C 179 (L 0) (C 202 (L 0) (C 224 (L 0) E)))))))) (C 130 (L 0) (C 159 (F (C 34 (L 0) (C 118 (F (C 174 (FS (C 224 (F (C 232 (L 2) (C 274 (L 2) (C 280 (L 0) E)))) E)) (C 222 (L 1) (C 224 (L 0) E)))) (C 202 (L 0) (C 215 (L 1) (C 224 (L 0) E)))))) (C 201 (L 1) (C 224 (L 0) E))))))) (C 159 (F (C 27 (L 1) (C 69 (F (C 125 (L 1) (C 217 (F (C 132 (L 0) (C 225 (FS (C 233 (L 2) (C 268 (L 0) (C 280 (L 2) E)))) (C 267 (F (C 132 (L 2) (C 226 (L 0) (C 317 (L 1) (C 322 (L 2) E))))) (C 273 (L 2) E))))) E))) (C 202 (L 0) (C 215 (L 1) (C 217 (F (C 34 (L 0) (C 225 (L 0) (C 267 (L 1) (C 273 (L 2) E))))) E)))))) (C 201 (L 1) (C 217 (L 1) E))))))) (C 158 (F (C 19 (F (C 27 (L 1) (C 69 (F (C 124 (FS (C 132 (L 0) (C 174 (R 0 2) (C 180 (L 0) (C 224 (L 0) E))))) (C 217 (F (C 131 (L 0) (C 225 (R 0 3) (C 267 (F (C 131 (L 2) (C 226 (L 0) (C 317 (L 1) (C 322 (L 2) E))))) (C 273 (L 2) E))))) E))) (C 75 (F (C 34 (L 0) (C 118 (R 0 4) (C 131 (L 0) (C 202 (L 0) (C 224 (L 0) E)))))) (C 202 (L 0) (C 217 (F (C 34 (L 0) (C 82 (L 1) (C 225 (L 0) (C 267 (L 1) (C 273 (L 2) E)))))) E)))))) (C 201 (L 1) (C 210 (F (C 26 (L 1) (C 218 (F (C 33 (L 1) (C 226 (L 0) (C 261 (L 1) (C 273 (L 2) E))))) (C 260 (F (C 26 (L 1) (C 219 (L 1) (C 310 (L 1) (C 315 (L 1) E))))) (C 266 (F (C 33 (L 1) (C 225 (L 2) (C 309 (L 1) (C 322 (L 0) E))))) E))))) E)))) (C 200 (L 1) (C 206 (F (C 18 (B (C 230 (L 1) (C 277 (L 1) (C 283 (B (C 230 (F (C 26 (L 0) (C 68 (L 1) (C 74 (L 2) (C 266 (L 1) E))))) (C 324 (L 1) E))) (C 325 (L 1) E))))) (C 249 (L 1) (C 259 (L 1) E)))) (C 210 (F (C 25 (L 1) (C 218 (B (C 230 (L 2) (C 241 (L 1) (C 277 (L 2) (C 283 (L 0) (C 325 (L 0) E)))))) (C 249 (L 1) (C 255 (L 1) (C 260 (B (C 230 (L 1) (C 241 (B (C 181 (L 1) (C 282 (L 1) (C 324 (L 1) E)))) (C 277 (L 2) (C 283 (B (C 230 (L 1) (C 240 (L 1) (C 324 (L 1) E)))) (C 325 (L 0) E)))))) (C 266 (F (C 32 (L 1) (C 225 (L 2) (C 304 (L 1) (C 309 (L 1) (C 322 (L 0) E)))))) E))))))) E))))))
lemma h7_196 : BoundedPred (fun p => grid3Get g7_196 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_196 (by decide +kernel)

def s7_197 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 292), (true, 333), (false, 107), (false, 161)] s7_base
def g7_197 : Grid3 := toGrid3 s7_197
open Cert Kids in
def c7_197 : Cert := (F (C 24 (F (C 32 (F (C 75 (L 0) (C 87 (L 0) (C 183 (L 0) (C 201 (L 0) (C 231 (L 1) E)))))) (C 74 (F (C 33 (L 0) (C 124 (F (C 34 (L 0) (C 174 (L 0) (C 176 (F (C 184 (L 0) (C 202 (L 0) (C 226 (L 1) (C 231 (L 2) E))))) (C 202 (L 0) (C 224 (F (C 183 (L 2) (C 274 (L 2) (C 280 (L 0) E)))) E)))))) (C 129 (L 0) (C 176 (F (C 136 (L 0) (C 184 (L 0) (C 201 (L 0) (C 226 (L 1) (C 231 (L 2) E)))))) (C 201 (L 1) (C 224 (L 1) E))))))) (C 80 (L 0) (C 176 (B (C 230 (L 1) (C 241 (L 1) (C 277 (L 0) (C 283 (L 0) (C 325 (L 0) E)))))) (C 200 (L 1) (C 224 (L 2) E))))))) (C 169 (F (C 31 (L 0) (C 177 (F (C 38 (L 1) (C 199 (L 0) (C 231 (L 2) E)))) (C 199 (B (C 230 (L 2) (C 277 (L 1) (C 283 (L 1) (C 325 (L 0) E))))) (C 212 (F (C 31 (L 0) (C 220 (L 2) (C 248 (L 1) (C 268 (L 0) (C 273 (L 2) E)))))) (C 224 (L 2) E)))))) (C 199 (F (C 25 (L 1) (C 207 (L 1) (C 249 (L 1) (C 255 (L 1) (C 260 (B (C 230 (L 1) (C 277 (L 1) (C 283 (L 1) (C 325 (L 1) E))))) (C 266 (L 1) E))))))) (C 211 (F (C 24 (F (C 32 (B (C 230 (L 0) (C 241 (L 1) (C 283 (L 1) E)))) (C 74 (F (C 33 (L 1) (C 124 (F (C 34 (L 1) (C 174 (L 0) (C 177 (L 0) (C 273 (L 1) E))))) (C 129 (L 0) (C 177 (L 0) (C 273 (L 1) E)))))) (C 80 (L 0) (C 177 (L 0) (C 249 (L 1) (C 273 (L 1) E))))))) (C 170 (F (C 31 (L 0) (C 220 (L 2) (C 226 (L 2) (C 248 (L 1) (C 273 (L 2) E)))))) (C 248 (L 1) (C 261 (F (C 24 (F (C 32 (L 1) (C 74 (F (C 33 (L 1) (C 124 (L 1) (C 129 (L 0) (C 322 (L 1) E))))) (C 80 (F (C 123 (F (C 131 (L 0) (C 173 (L 0) (C 179 (L 0) (C 185 (L 0) E))))) (C 136 (L 0) E))) (C 322 (L 1) E))))) (C 297 (L 1) (C 315 (L 1) E)))) (C 266 (F (C 31 (L 0) (C 177 (L 2) (C 274 (L 2) (C 297 (L 1) (C 310 (L 2) (C 316 (BS (C 230 (L 0) (C 241 (L 1) (C 277 (L 2) (C 283 (L 1) (C 325 (L 2) E)))))) (C 322 (L 1) E)))))))) E)))))) (C 217 (F (C 31 (L 0) (C 176 (B (C 230 (L 2) (C 241 (L 2) (C 277 (L 2) (C 283 (L 0) (C 325 (L 0) E)))))) (C 248 (L 1) (C 260 (F (C 31 (L 0) (C 177 (L 2) (C 268 (L 0) (C 297 (L 2) (C 310 (L 2) (C 316 (R 0 0) (C 322 (L 1) E)))))))) (C 273 (L 2) E)))))) E))))))
lemma h7_197 : BoundedPred (fun p => grid3Get g7_197 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_197 (by decide +kernel)

def s7_198 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 292), (true, 333), (false, 107)] s7_base
def g7_198 : Grid3 := toGrid3 s7_198
open Cert Kids in
def c7_198 : Cert := (F (C 17 (R 0 0) (C 150 (R 0 1) (C 161 (R 0 2) E))))
lemma h7_198 : BoundedPred (fun p => grid3Get g7_198 p = true) 11 :=
  chunk_sound (n := 7) (B := 11) (len := 3) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_197 (cacheOk_cons_pred h7_196 (cacheOk_cons_pred h7_195 cacheOk_nil))) c7_198 (by decide +kernel)

def s7_199 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 292), (true, 333), (false, 112), (false, 120)] s7_base
def g7_199 : Grid3 := toGrid3 s7_199
open Cert Kids in
def c7_199 : Cert := (F (C 31 (F (C 81 (L 0) (C 87 (L 0) (C 135 (F (C 94 (L 0) (C 151 (L 0) (C 185 (L 0) (C 189 (L 0) E))))) (C 151 (L 0) (C 182 (L 0) E)))))) (C 128 (R 4 0) (C 150 (R 4 2) (C 156 (R 4 1) (C 175 (F (C 38 (L 0) (C 135 (F (C 45 (L 0) (C 185 (L 0) (C 190 (L 0) (C 199 (L 0) (C 238 (L 0) E)))))) (C 183 (F (C 45 (L 0) (C 142 (L 2) (C 199 (F (C 207 (F (C 215 (L 0) (C 261 (L 1) E))) (C 249 (L 0) (C 254 (L 1) E)))) (C 205 (F (C 45 (L 0) (C 213 (L 0) (C 248 (L 1) (C 261 (F (C 45 (L 1) (C 220 (L 0) (C 297 (L 1) (C 317 (L 1) E))))) E))))) (C 238 (L 0) E)))))) (C 199 (L 0) (C 205 (B (C 230 (L 2) (C 241 (L 1) (C 277 (L 2) (C 283 (L 1) (C 325 (L 0) E)))))) (C 225 (L 2) (C 231 (L 2) E)))))))) E))))))
lemma h7_199 : BoundedPred (fun p => grid3Get g7_199 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 3) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_143 (cacheOk_cons_pred h7_140 (cacheOk_cons_pred h7_30 cacheOk_nil))) c7_199 (by decide +kernel)

def s7_200 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 292), (true, 333), (false, 112), (false, 162)] s7_base
def g7_200 : Grid3 := toGrid3 s7_200
open Cert Kids in
def c7_200 : Cert := (F (C 24 (B (C 230 (F (C 32 (L 0) (C 74 (L 0) (C 80 (L 0) (C 128 (L 0) (C 200 (L 2) E)))))) (C 241 (B (C 181 (L 0) (C 185 (L 1) (C 191 (L 1) (C 282 (L 1) (C 324 (L 0) E)))))) (C 277 (L 0) (C 283 (B (C 230 (B (C 174 (L 2) (C 180 (L 0) (C 191 (L 0) (C 222 (L 0) E))))) (C 240 (L 1) (C 324 (L 2) E)))) (C 325 (L 0) E)))))) (C 121 (B (C 230 (L 2) (C 241 (L 1) (C 277 (B (C 223 (L 2) (C 241 (L 1) (C 318 (L 0) E)))) (C 283 (B (C 230 (L 2) (C 240 (L 1) (C 324 (L 0) E)))) (C 325 (L 0) E)))))) (C 199 (B (C 230 (F (C 25 (L 2) (C 207 (L 1) (C 249 (L 1) (C 254 (L 1) (C 266 (L 1) E)))))) (C 277 (L 1) (C 283 (L 1) (C 325 (L 1) E))))) (C 205 (F (C 24 (B (C 230 (B (C 174 (L 2) (C 180 (L 0) (C 192 (L 0) (C 222 (L 2) (C 270 (L 0) E)))))) (C 241 (L 1) (C 277 (L 0) (C 283 (B (C 230 (L 2) (C 324 (L 1) E))) (C 325 (L 0) E)))))) (C 213 (F (C 25 (L 1) (C 249 (L 1) (C 266 (L 1) E)))) (C 248 (L 1) (C 261 (F (C 24 (F (C 32 (L 1) (C 74 (F (C 33 (L 1) (C 124 (L 1) (C 129 (L 0) (C 322 (L 1) E))))) (C 80 (F (C 123 (F (C 131 (L 0) (C 173 (L 0) (C 179 (L 0) (C 185 (L 0) E))))) (C 136 (L 0) E))) (C 322 (L 1) E))))) (C 297 (L 1) (C 315 (L 1) E)))) (C 266 (B (C 230 (L 0) (C 241 (L 1) (C 277 (L 2) (C 283 (L 1) (C 325 (L 2) E)))))) E)))))) (C 217 (B (C 230 (L 2) (C 241 (B (C 181 (L 0) (C 185 (B (C 132 (L 0) (C 142 (L 1) (C 324 (L 0) E)))) (C 191 (L 1) (C 282 (L 1) (C 324 (L 0) E)))))) (C 277 (L 2) (C 283 (B (C 230 (L 0) (C 240 (L 1) (C 324 (L 0) E)))) (C 325 (L 0) E)))))) E))))))
lemma h7_200 : BoundedPred (fun p => grid3Get g7_200 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_200 (by decide +kernel)

def s7_201 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 292), (true, 333), (false, 112), (false, 168)] s7_base
def g7_201 : Grid3 := toGrid3 s7_201
open Cert Kids in
def c7_201 : Cert := (F (C 31 (L 0) (C 127 (B (C 230 (F (C 38 (L 0) (C 135 (F (C 45 (L 2) (C 178 (L 0) (C 190 (L 0) (C 199 (L 1) E))))) (C 177 (L 2) (C 183 (F (C 45 (L 0) (C 142 (L 2) (C 199 (F (C 207 (L 1) (C 249 (L 0) (C 254 (L 1) E)))) (C 205 (F (C 45 (L 0) (C 213 (L 0) (C 248 (L 1) (C 261 (L 2) E))))) E))))) (C 199 (L 2) (C 205 (L 2) E))))))) (C 241 (L 1) (C 277 (B (C 223 (B (C 192 (L 2) (C 215 (L 2) (C 311 (F (C 135 (L 1) (C 177 (L 1) (C 183 (L 1) (C 199 (L 1) (C 205 (L 0) E)))))) E)))) (C 241 (L 2) (C 318 (B (C 216 (L 1) (C 240 (L 0) (C 262 (B (C 209 (L 0) (C 240 (L 0) (C 303 (L 0) E)))) (C 268 (L 0) (C 310 (L 0) E)))))) E)))) (C 283 (B (C 230 (L 1) (C 240 (L 0) (C 324 (L 0) E)))) (C 325 (F (C 135 (L 0) (C 177 (L 0) (C 183 (F (C 142 (L 0) (C 199 (L 1) (C 205 (L 0) (C 238 (L 0) E))))) (C 199 (L 1) (C 205 (L 0) (C 231 (L 2) E))))))) E)))))) (C 199 (F (C 32 (L 0) (C 207 (L 1) (C 249 (L 1) (C 254 (L 1) (C 260 (L 1) (C 273 (L 2) E))))))) (C 205 (F (C 31 (L 0) (C 213 (B (C 230 (L 2) (C 277 (L 1) (C 283 (L 1) (C 325 (L 0) E))))) (C 248 (L 1) (C 260 (F (C 31 (L 0) (C 220 (L 1) (C 268 (L 0) (C 297 (L 1) (C 310 (L 2) (C 316 (L 1) (C 322 (L 1) E)))))))) (C 273 (L 2) E)))))) (C 211 (B (C 230 (L 2) (C 241 (B (C 181 (L 0) (C 185 (B (C 132 (L 0) (C 142 (L 1) (C 324 (L 0) E)))) (C 191 (L 1) (C 282 (L 1) (C 324 (L 2) E)))))) (C 277 (B (C 223 (L 2) (C 241 (L 2) (C 318 (L 2) E)))) (C 283 (B (C 230 (L 2) (C 240 (L 0) (C 324 (L 0) E)))) (C 325 (L 0) E)))))) (C 224 (L 2) E)))))))
lemma h7_201 : BoundedPred (fun p => grid3Get g7_201 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_201 (by decide +kernel)

def s7_202 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 292), (true, 333), (false, 112)] s7_base
def g7_202 : Grid3 := toGrid3 s7_202
open Cert Kids in
def c7_202 : Cert := (F (C 24 (R 4 0) (C 120 (R 0 3) (C 150 (R 1 2) (C 156 (R 1 1) (C 162 (R 0 4) (C 168 (R 0 5) E)))))))
lemma h7_202 : BoundedPred (fun p => grid3Get g7_202 p = true) 11 :=
  chunk_sound (n := 7) (B := 11) (len := 6) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_201 (cacheOk_cons_pred h7_200 (cacheOk_cons_pred h7_199 (cacheOk_cons_pred h7_175 (cacheOk_cons_pred h7_174 (cacheOk_cons_pred h7_154 cacheOk_nil)))))) c7_202 (by decide +kernel)

def s7_203 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 292), (true, 333)] s7_base
def g7_203 : Grid3 := toGrid3 s7_203
open Cert Kids in
def c7_203 : Cert := (F (C 17 (R 0 0) (C 59 (R 0 1) (C 101 (R 0 2) (C 107 (R 0 3) (C 112 (R 0 4) E))))))
lemma h7_203 : BoundedPred (fun p => grid3Get g7_203 p = true) 12 :=
  chunk_sound (n := 7) (B := 12) (len := 5) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_202 (cacheOk_cons_pred h7_198 (cacheOk_cons_pred h7_190 (cacheOk_cons_pred h7_189 (cacheOk_cons_pred h7_180 cacheOk_nil))))) c7_203 (by decide +kernel)

def s7_204 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 292)] s7_base
def g7_204 : Grid3 := toGrid3 s7_204
open Cert Kids in
def c7_204 : Cert := (B (C 237 (R 9 0) (C 242 (R 0 1) (C 333 (R 0 2) E))))
lemma h7_204 : BoundedPred (fun p => grid3Get g7_204 p = true) 13 :=
  chunk_sound (n := 7) (B := 13) (len := 3) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_203 (cacheOk_cons_pred h7_179 (cacheOk_cons_pred h7_177 cacheOk_nil))) c7_204 (by decide +kernel)

def s7_205 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 334), (true, 279), (false, 17)] s7_base
def g7_205 : Grid3 := toGrid3 s7_205
open Cert Kids in
def c7_205 : Cert := (F (C 25 (F (C 33 (L 0) (C 61 (F (C 69 (F (C 124 (L 0) (C 126 (F (C 134 (F (C 142 (L 0) (C 173 (L 0) (C 177 (F (C 143 (L 0) (C 185 (L 0) (C 222 (L 0) (C 227 (L 1) (C 233 (L 1) (C 238 (L 0) E))))))) (C 189 (L 0) E))))) (C 173 (L 0) (C 176 (F (C 135 (F (C 143 (L 0) (C 185 (L 0) (C 191 (L 0) (C 222 (L 0) (C 227 (L 1) (C 238 (L 0) E))))))) (C 222 (L 0) (C 226 (L 1) (C 231 (L 0) E))))) (C 182 (L 0) E))))) E))) (C 104 (L 0) (C 117 (F (C 76 (L 0) (C 153 (L 0) (C 173 (L 0) (C 175 (L 0) E))))) (C 126 (B (C 223 (L 0) (C 229 (L 0) (C 242 (L 0) (C 271 (B (C 216 (L 0) (C 242 (B (C 167 (L 0) (C 186 (L 2) (C 192 (L 1) (C 234 (L 0) E))))) E))) E))))) E))))) (C 80 (L 0) (C 103 (L 0) (C 126 (B (C 223 (B (C 167 (L 1) (C 180 (L 0) (C 193 (L 1) (C 264 (L 1) E))))) (C 229 (L 0) (C 242 (L 0) (C 271 (B (C 216 (B (C 160 (L 1) (C 166 (L 0) (C 193 (L 1) (C 208 (L 1) E))))) (C 242 (B (C 167 (L 0) (C 186 (L 1) (C 192 (L 1) (C 234 (L 0) E))))) E))) E))))) E)))))) (C 60 (R 0 0) (C 73 (R 4 3) (C 102 (R 0 1) (C 119 (R 4 2) E))))))
lemma h7_205 : BoundedPred (fun p => grid3Get g7_205 p = true) 11 :=
  chunk_sound (n := 7) (B := 11) (len := 4) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_196 (cacheOk_cons_pred h7_195 (cacheOk_cons_pred h7_95 (cacheOk_cons_pred h7_94 cacheOk_nil)))) c7_205 (by decide +kernel)

def s7_206 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 334), (true, 279), (false, 59), (false, 18)] s7_base
def g7_206 : Grid3 := toGrid3 s7_206
open Cert Kids in
def c7_206 : Cert := (F (C 26 (B (C 223 (L 0) (C 229 (L 0) (C 242 (F (C 69 (F (C 125 (L 0) (C 126 (F (C 134 (L 0) (C 174 (L 0) (C 176 (L 1) (C 182 (L 2) E))))) E))) (C 81 (L 0) (C 104 (L 0) (C 126 (F (C 88 (L 0) (C 134 (L 0) (C 153 (L 0) (C 176 (L 1) (C 182 (L 2) E)))))) E))))) E)))) (C 68 (R 0 0) (C 74 (F (C 33 (L 0) (C 103 (L 0) (C 126 (B (C 223 (L 0) (C 229 (L 0) (C 242 (L 0) (C 271 (B (C 216 (L 0) (C 242 (F (C 134 (L 0) (C 152 (L 0) (C 176 (L 1) (C 182 (L 2) E))))) E))) E))))) E)))) (C 103 (R 0 1) (C 119 (F (C 33 (L 0) (C 81 (L 0) (C 127 (F (C 88 (L 0) (C 135 (F (C 95 (L 0) (C 143 (L 0) (C 152 (L 0) (C 171 (B (C 223 (L 2) (C 229 (L 2) (C 242 (L 0) (C 271 (L 0) (C 319 (L 0) E)))))) (C 189 (L 0) E)))))) (C 152 (L 0) (C 170 (B (C 223 (L 2) (C 229 (L 2) (C 242 (L 1) (C 271 (B (C 216 (L 2) (C 242 (L 1) E))) (C 319 (L 0) E)))))) (C 182 (B (C 223 (L 0) (C 229 (L 2) (C 242 (L 2) (C 271 (L 0) (C 319 (L 0) E)))))) E)))))) (C 152 (L 0) (C 169 (F (C 33 (L 0) (C 81 (L 0) (C 128 (B (C 223 (F (C 88 (L 0) (C 136 (L 0) (C 178 (L 2) (C 184 (L 2) (C 201 (L 0) E)))))) (C 229 (L 2) (C 242 (L 1) (C 271 (F (C 88 (L 0) (C 136 (L 0) (C 178 (L 0) (C 184 (L 0) (C 201 (L 0) (C 220 (L 2) (C 231 (L 1) E)))))))) (C 319 (L 0) E)))))) (C 201 (L 0) (C 219 (L 2) (C 224 (B (C 242 (L 1) (C 271 (L 1) (C 319 (L 2) E)))) E))))))) (C 175 (F (C 88 (L 0) (C 134 (B (C 223 (L 0) (C 229 (L 2) (C 242 (L 2) (C 271 (B (C 216 (L 0) (C 242 (L 2) E))) (C 319 (L 0) E)))))) (C 201 (L 0) (C 218 (L 2) (C 231 (L 2) E)))))) E))))))) E))))))
lemma h7_206 : BoundedPred (fun p => grid3Get g7_206 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 2) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_92 (cacheOk_cons_pred h7_91 cacheOk_nil)) c7_206 (by decide +kernel)

def s7_207 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 334), (true, 279), (false, 59), (false, 102)] s7_base
def g7_207 : Grid3 := toGrid3 s7_207
open Cert Kids in
def c7_207 : Cert := (F (C 19 (R 2 1) (C 110 (R 2 0) (C 152 (F (C 20 (L 1) (C 111 (F (C 167 (L 0) (C 210 (B (C 223 (L 0) (C 229 (L 1) (C 242 (B (C 174 (L 0) (C 234 (L 1) (C 318 (L 2) E)))) (C 271 (L 2) (C 319 (L 0) E)))))) E))) (C 202 (L 0) (C 207 (L 1) (C 210 (F (C 27 (L 0) (C 218 (L 0) (C 256 (L 1) (C 260 (L 2) (C 266 (L 0) E)))))) E)))))) (C 158 (B (C 223 (L 0) (C 229 (L 1) (C 242 (L 1) (C 271 (L 2) (C 319 (F (C 19 (L 2) (C 201 (L 1) (C 210 (L 0) E)))) E)))))) (C 161 (F (C 26 (L 0) (C 169 (F (C 33 (L 0) (C 177 (B (C 223 (L 2) (C 229 (L 2) (C 242 (L 0) (C 271 (L 0) (C 319 (L 0) E)))))) (C 201 (L 0) (C 207 (L 1) (C 212 (L 2) (C 224 (B (C 242 (L 2) (C 271 (L 0) (C 319 (B (C 241 (L 2) (C 264 (L 0) (C 269 (L 1) (C 311 (L 0) E))))) E)))) E))))))) (C 201 (L 1) (C 207 (L 1) (C 211 (B (C 223 (L 2) (C 229 (B (C 174 (L 1) (C 193 (L 1) (C 319 (L 2) E)))) (C 242 (B (C 174 (L 1) (C 180 (L 1) (C 186 (L 1) (C 192 (L 1) (C 234 (L 1) (C 318 (L 0) E))))))) (C 271 (L 2) (C 319 (L 0) E)))))) (C 217 (F (C 33 (L 0) (C 176 (F (C 184 (B (C 229 (L 2) (C 242 (L 2) (C 271 (L 0) (C 319 (L 0) E))))) (C 226 (L 2) (C 232 (L 0) (C 250 (L 0) (C 256 (L 1) (C 261 (L 2) E))))))) (C 250 (L 0) (C 256 (L 1) (C 260 (F (C 33 (L 0) (C 177 (L 2) (C 268 (L 2) (C 305 (L 2) (C 310 (L 2) (C 316 (L 1) E))))))) E)))))) E))))))) E))))))
lemma h7_207 : BoundedPred (fun p => grid3Get g7_207 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 2) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_51 (cacheOk_cons_pred h7_50 cacheOk_nil)) c7_207 (by decide +kernel)

def s7_208 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 334), (true, 279), (false, 59), (false, 112), (false, 25)] s7_base
def g7_208 : Grid3 := toGrid3 s7_208
open Cert Kids in
def c7_208 : Cert := (B (C 223 (B (C 167 (L 1) (C 180 (L 0) (C 193 (L 1) (C 264 (B (C 160 (L 1) (C 193 (L 1) (C 208 (BS (C 153 (L 1) (C 193 (L 1) E))) E)))) E))))) (C 229 (L 0) (C 242 (B (C 174 (L 0) (C 180 (L 0) (C 186 (L 0) (C 192 (L 1) (C 234 (B (C 174 (L 0) (C 180 (L 0) (C 191 (L 1) (C 226 (L 0) E))))) E)))))) (C 271 (B (C 216 (B (C 160 (L 1) (C 166 (L 1) (C 193 (L 1) (C 208 (R 0 0) E))))) (C 242 (F (C 81 (L 0) (C 127 (B (C 167 (L 0) (C 186 (L 2) (C 192 (L 0) (C 234 (L 0) E))))) (C 152 (L 0) (C 175 (L 1) E))))) E))) E)))))
lemma h7_208 : BoundedPred (fun p => grid3Get g7_208 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_208 (by decide +kernel)

def s7_209 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 334), (true, 279), (false, 59), (false, 112), (false, 120)] s7_base
def g7_209 : Grid3 := toGrid3 s7_209
open Cert Kids in
def c7_209 : Cert := (F (C 32 (L 0) (C 128 (F (C 39 (L 0) (C 136 (F (C 46 (L 0) (C 151 (F (C 159 (F (C 167 (L 0) (C 202 (L 1) (C 214 (L 1) (C 238 (L 1) E))))) (C 201 (L 1) (C 207 (F (C 166 (L 1) (C 250 (L 1) (C 263 (L 1) E)))) (C 238 (L 0) E))))) (C 189 (L 0) E)))) (C 151 (B (C 223 (L 2) (C 229 (L 1) (C 242 (L 0) (C 271 (L 0) (C 319 (F (C 159 (L 0) (C 201 (L 1) (C 207 (L 0) (C 213 (L 0) (C 231 (L 0) E)))))) E)))))) (C 164 (F (C 39 (L 0) (C 172 (L 0) (C 200 (L 0) (C 220 (L 2) (C 231 (L 1) E)))))) (C 182 (F (C 46 (L 0) (C 143 (L 2) (C 190 (FS (C 200 (FS (C 208 (L 1) (C 250 (L 0) (C 256 (L 1) (C 262 (L 0) E))))) (C 213 (L 0) (C 233 (L 0) E)))) (C 200 (L 0) (C 213 (L 2) (C 232 (L 2) (C 238 (L 0) E)))))))) E)))))) (C 151 (B (C 223 (L 2) (C 229 (L 1) (C 242 (L 1) (C 271 (L 0) (C 319 (F (C 159 (F (C 167 (L 0) (C 202 (L 0) (C 212 (L 0) (C 224 (L 0) E))))) (C 201 (L 1) (C 207 (L 0) (C 212 (L 0) (C 224 (L 0) E)))))) E)))))) (C 163 (B (C 223 (L 2) (C 229 (B (C 174 (L 2) (C 193 (L 2) (C 319 (L 0) E)))) (C 242 (F (C 32 (L 0) (C 129 (L 1) (C 171 (L 1) (C 213 (L 1) (C 219 (L 2) (C 224 (L 2) E))))))) (C 271 (B (C 216 (L 2) (C 242 (B (C 186 (L 1) (C 192 (L 1) (C 234 (L 1) (C 311 (L 0) E))))) (C 312 (L 0) E)))) (C 319 (B (C 216 (L 0) (C 241 (L 1) (C 264 (L 0) (C 269 (L 0) (C 311 (L 0) E)))))) E)))))) (C 175 (F (C 39 (L 0) (C 135 (F (C 46 (L 0) (C 143 (L 2) (C 185 (F (C 46 (L 0) (C 200 (L 0) (C 238 (L 0) E)))) (C 190 (R 0 1) (C 200 (L 0) (C 213 (L 2) (C 238 (L 0) E)))))))) (C 183 (F (C 46 (L 0) (C 142 (F (C 192 (F (C 200 (F (C 208 (L 1) (C 250 (L 0) (C 256 (L 1) E)))) E)) (C 200 (R 0 0) (C 213 (L 2) E)))) (C 200 (L 0) (C 212 (B (C 223 (L 2) (C 229 (L 2) (C 242 (L 2) (C 271 (L 2) (C 319 (L 2) E)))))) (C 238 (L 0) E)))))) (C 200 (L 0) (C 212 (L 2) (C 225 (L 2) (C 231 (B (C 242 (L 2) (C 271 (L 2) (C 319 (L 2) E)))) E)))))))) E))))))
lemma h7_209 : BoundedPred (fun p => grid3Get g7_209 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_209 (by decide +kernel)

def s7_210 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 334), (true, 279), (false, 59), (false, 112), (false, 151)] s7_base
def g7_210 : Grid3 := toGrid3 s7_210
open Cert Kids in
def c7_210 : Cert := (B (C 223 (L 1) (C 229 (L 1) (C 242 (B (C 174 (L 2) (C 180 (L 1) (C 234 (L 1) (C 318 (L 1) E))))) (C 271 (L 0) (C 319 (B (C 216 (L 0) (C 241 (L 1) (C 264 (L 0) (C 269 (L 0) (C 311 (L 0) E)))))) E))))))
lemma h7_210 : BoundedPred (fun p => grid3Get g7_210 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_210 (by decide +kernel)

def s7_211 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 334), (true, 279), (false, 59), (false, 112), (false, 162)] s7_base
def g7_211 : Grid3 := toGrid3 s7_211
open Cert Kids in
def c7_211 : Cert := (F (C 25 (B (C 223 (B (C 180 (L 0) (C 193 (L 0) (C 264 (BS (C 193 (L 0) (C 208 (B (C 193 (F (C 81 (L 0) (C 128 (L 0) E))) E)) E))) E)))) (C 229 (L 0) (C 242 (F (C 33 (L 1) (C 75 (L 0) (C 81 (L 0) (C 128 (L 0) (C 224 (L 1) E)))))) (C 271 (B (C 216 (R 0 0) (C 242 (L 1) E))) E))))) (C 121 (B (C 223 (B (C 180 (L 2) (C 193 (L 1) (C 264 (BS (C 193 (L 1) (C 208 (B (C 193 (L 1) (C 298 (L 0) E))) (C 214 (L 0) (C 305 (L 0) E))))) (C 312 (BS (C 192 (L 0) (C 257 (L 0) (C 262 (L 0) E)))) E))))) (C 229 (B (C 174 (L 2) (C 193 (L 1) (C 319 (L 2) E)))) (C 242 (L 1) (C 271 (B (C 216 (R 0 1) (C 242 (B (C 186 (B (C 130 (L 2) (C 143 (L 1) (C 227 (L 0) (C 311 (L 1) E))))) (C 192 (L 1) (C 234 (L 1) (C 311 (L 0) E))))) (C 312 (B (C 209 (L 0) (C 241 (L 1) (C 256 (BS (C 202 (L 0) (C 241 (L 1) E))) (C 262 (L 0) E))))) E)))) (C 319 (B (C 216 (R 0 2) (C 241 (L 1) (C 264 (B (C 209 (L 0) (C 214 (L 0) (C 241 (L 1) (C 256 (R 0 3) E))))) (C 269 (L 0) (C 311 (L 0) E)))))) E)))))) (C 200 (L 1) (C 212 (B (C 223 (F (C 25 (B (C 180 (L 0) (C 193 (L 0) (C 264 (L 0) E)))) (C 122 (L 2) (C 249 (L 1) (C 262 (L 2) E))))) (C 229 (B (C 174 (L 2) (C 193 (F (C 25 (L 0) (C 122 (L 1) (C 262 (L 0) (C 266 (L 1) E))))) (C 319 (L 0) E)))) (C 242 (F (C 25 (F (C 33 (L 0) (C 75 (L 0) (C 81 (L 0) (C 129 (L 0) E))))) (C 122 (L 1) (C 262 (L 1) (C 266 (F (C 32 (L 0) (C 129 (L 1) (C 311 (L 1) (C 316 (L 1) E))))) E))))) (C 271 (L 2) (C 319 (L 0) E)))))) (C 217 (B (C 229 (B (C 193 (F (C 32 (L 1) (C 128 (L 2) (C 261 (L 1) (C 267 (F (C 32 (L 1) (C 128 (L 2) (C 310 (L 1) E)))) E))))) (C 319 (L 2) E))) (C 242 (F (C 32 (L 1) (C 128 (L 1) (C 225 (L 2) (C 261 (F (C 32 (L 0) (C 129 (L 1) (C 269 (L 1) (C 311 (L 1) (C 316 (L 1) E)))))) (C 267 (F (C 32 (L 1) (C 128 (L 2) (C 310 (L 2) E)))) E)))))) (C 271 (F (C 32 (L 1) (C 128 (F (C 39 (L 1) (C 136 (L 2) (C 178 (L 2) (C 184 (L 2) (C 232 (L 2) (C 249 (L 0) (C 262 (L 2) E)))))))) (C 225 (L 2) (C 249 (L 0) (C 261 (L 2) E)))))) (C 319 (B (C 241 (L 2) (C 264 (R 5 0) (C 269 (L 1) (C 311 (L 0) E))))) E))))) E))))))
lemma h7_211 : BoundedPred (fun p => grid3Get g7_211 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_211 (by decide +kernel)

def s7_212 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 334), (true, 279), (false, 59), (false, 112), (false, 168)] s7_base
def g7_212 : Grid3 := toGrid3 s7_212
open Cert Kids in
def c7_212 : Cert := (F (C 32 (L 0) (C 127 (F (C 39 (L 0) (C 135 (F (C 46 (L 2) (C 143 (L 2) (C 178 (F (C 46 (L 0) (C 186 (L 0) (C 200 (L 0) (C 234 (L 2) (C 238 (L 0) E)))))) (C 190 (F (C 200 (FS (C 208 (L 1) (C 250 (L 0) (C 256 (L 1) (C 262 (L 0) E))))) (C 213 (L 0) (C 240 (L 0) E)))) (C 200 (B (C 223 (L 0) (C 229 (L 0) (C 271 (L 1) (C 319 (L 1) E))))) (C 213 (L 2) (C 238 (L 0) E)))))))) (C 177 (F (C 39 (L 0) (C 136 (F (C 46 (L 0) (C 186 (L 0) (C 192 (FS (C 200 (F (C 208 (L 1) (C 250 (L 0) (C 256 (L 1) E)))) E)) (C 200 (L 0) (C 238 (L 0) E)))))) (C 200 (L 0) (C 213 (L 2) (C 231 (B (C 242 (L 2) (C 271 (L 2) (C 319 (L 1) E)))) E)))))) (C 183 (F (C 46 (L 0) (C 142 (F (C 192 (R 0 1) (C 200 (R 0 0) (C 213 (L 2) E)))) (C 200 (L 0) (C 212 (B (C 223 (L 2) (C 229 (L 2) (C 242 (L 2) (C 271 (L 2) (C 319 (L 2) E)))))) (C 238 (L 0) E)))))) (C 200 (L 0) (C 212 (L 2) (C 231 (B (C 242 (L 2) (C 271 (L 2) (C 319 (L 2) E)))) E)))))))) (C 200 (L 1) (C 211 (F (C 32 (B (C 223 (L 0) (C 229 (L 1) (C 242 (L 1) (C 271 (L 1) E))))) (C 128 (B (C 223 (L 2) (C 229 (L 2) (C 242 (L 2) (C 271 (L 2) (C 319 (L 2) E)))))) (C 219 (L 2) (C 249 (L 1) (C 261 (F (C 32 (L 1) (C 129 (L 2) (C 220 (L 2) (C 298 (L 1) (C 311 (L 2) (C 316 (F (C 32 (L 1) (C 129 (L 2) E))) E))))))) (C 267 (B (C 229 (F (C 32 (L 1) (C 128 (L 2) (C 298 (L 0) (C 310 (L 2) E))))) (C 242 (F (C 32 (L 1) (C 128 (L 2) (C 310 (L 2) E)))) (C 319 (L 2) E)))) E))))))) (C 224 (B (C 242 (L 2) (C 271 (F (C 39 (L 1) (C 134 (F (C 46 (L 0) (C 142 (L 2) (C 184 (L 2) (C 190 (L 0) (C 249 (L 0) (C 261 (L 2) E))))))) (C 249 (L 0) (C 260 (L 2) E))))) (C 319 (F (C 134 (F (C 142 (L 2) (C 184 (L 2) (C 190 (L 2) (C 249 (L 0) (C 261 (L 2) E)))))) (C 249 (L 0) (C 260 (L 2) E)))) E)))) E))))))
lemma h7_212 : BoundedPred (fun p => grid3Get g7_212 p = true) 9 :=
  chunk_sound (n := 7) (B := 9) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_212 (by decide +kernel)

def s7_213 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 334), (true, 279), (false, 59), (false, 112)] s7_base
def g7_213 : Grid3 := toGrid3 s7_213
open Cert Kids in
def c7_213 : Cert := (F (C 25 (R 0 0) (C 120 (R 0 1) (C 151 (R 0 2) (C 162 (R 0 3) (C 168 (R 0 4) E))))))
lemma h7_213 : BoundedPred (fun p => grid3Get g7_213 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 5) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_212 (cacheOk_cons_pred h7_211 (cacheOk_cons_pred h7_210 (cacheOk_cons_pred h7_209 (cacheOk_cons_pred h7_208 cacheOk_nil))))) c7_213 (by decide +kernel)

def s7_214 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 334), (true, 279), (false, 59)] s7_base
def g7_214 : Grid3 := toGrid3 s7_214
open Cert Kids in
def c7_214 : Cert := (F (C 18 (R 0 0) (C 102 (R 0 1) (C 112 (R 0 2) E))))
lemma h7_214 : BoundedPred (fun p => grid3Get g7_214 p = true) 11 :=
  chunk_sound (n := 7) (B := 11) (len := 3) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_213 (cacheOk_cons_pred h7_207 (cacheOk_cons_pred h7_206 cacheOk_nil))) c7_214 (by decide +kernel)

def s7_215 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 334), (true, 279), (false, 101)] s7_base
def g7_215 : Grid3 := toGrid3 s7_215
open Cert Kids in
def c7_215 : Cert := (F (C 18 (R 2 1) (C 60 (R 2 0) (C 151 (F (C 19 (L 1) (C 61 (F (C 20 (L 1) (C 111 (F (C 166 (L 0) (C 210 (B (C 223 (L 0) (C 229 (L 1) (C 242 (F (C 173 (L 0) (C 218 (L 2) (C 260 (L 1) (C 266 (L 1) E))))) (C 271 (L 2) (C 319 (L 0) E)))))) E))) (C 117 (F (C 27 (L 1) (C 160 (L 0) (C 173 (L 0) (C 202 (L 0) (C 217 (L 1) E)))))) (C 202 (L 0) (C 210 (L 1) E)))))) (C 201 (L 1) (C 205 (F (C 19 (L 1) (C 213 (L 1) (C 250 (L 1) (C 255 (L 1) (C 259 (L 1) E)))))) (C 210 (F (C 26 (L 1) (C 218 (L 2) (C 250 (L 1) (C 254 (L 1) (C 260 (L 1) (C 266 (L 2) E))))))) E)))))) (C 156 (F (C 18 (B (C 223 (L 2) (C 229 (L 1) (C 242 (B (C 174 (L 2) (C 180 (L 1) (C 186 (L 1) (C 192 (F (C 26 (L 0) (C 68 (L 1) (C 74 (L 1) (C 217 (L 1) E))))) (C 234 (L 1) (C 318 (L 2) E))))))) (C 271 (L 0) (C 319 (L 0) E)))))) (C 164 (R 0 3) (C 200 (L 1) (C 206 (F (C 18 (F (C 26 (L 0) (C 68 (F (C 27 (L 0) (C 118 (L 0) (C 123 (L 0) (C 266 (L 0) E))))) (C 74 (F (C 33 (L 0) (C 117 (L 0) (C 130 (L 0) (C 250 (L 1) E))))) (C 250 (L 1) (C 266 (L 1) E)))))) (C 249 (L 1) (C 259 (F (C 25 (L 0) (C 267 (L 2) (C 298 (L 1) (C 309 (L 1) (C 315 (L 1) E)))))) E)))) (C 210 (B (C 223 (B (C 180 (B (C 124 (L 0) (C 144 (L 0) (C 172 (L 0) (C 312 (L 0) E))))) (C 193 (F (C 25 (L 0) (C 171 (L 0) (C 255 (L 1) (C 260 (F (C 25 (L 0) (C 171 (L 0) (C 304 (L 1) (C 310 (L 1) E))))) E))))) (C 264 (L 2) (C 312 (L 0) E))))) (C 229 (B (C 174 (L 0) (C 193 (B (C 125 (L 0) (C 137 (F (C 25 (L 0) (C 171 (L 1) (C 218 (L 2) (C 255 (L 0) (C 260 (L 1) (C 266 (L 1) E))))))) (C 185 (L 1) (C 318 (L 0) E))))) (C 319 (L 0) E)))) (C 242 (F (C 25 (L 1) (C 171 (L 1) (C 218 (L 2) (C 255 (L 1) (C 260 (F (C 25 (L 1) (C 171 (L 1) (C 219 (L 2) (C 304 (L 1) (C 310 (FS (C 25 (F (C 33 (L 1) (C 75 (L 0) (C 81 (L 0) (C 178 (L 1) E))))) (C 171 (L 1) E))) (C 315 (L 1) E))))))) (C 266 (L 1) E))))))) (C 271 (L 2) (C 319 (L 0) E)))))) E)))))) (C 161 (F (C 25 (R 0 2) (C 169 (F (C 32 (L 0) (C 177 (F (C 39 (L 0) (C 185 (F (C 46 (L 0) (C 200 (L 0) (C 238 (L 0) E)))) (C 200 (L 0) (C 206 (L 2) (C 231 (L 2) E)))))) (C 200 (L 1) (C 205 (B (C 223 (L 2) (C 229 (L 2) (C 242 (L 2) (C 271 (B (C 216 (L 2) (C 242 (L 2) (C 312 (L 0) E)))) (C 319 (L 0) E)))))) (C 224 (L 2) E)))))) (C 200 (L 1) (C 205 (F (C 25 (L 0) (C 171 (L 2) (C 213 (F (C 25 (L 0) (C 249 (L 1) (C 266 (L 0) E)))) (C 249 (L 1) (C 255 (F (C 25 (L 2) (C 214 (L 1) (C 298 (L 2) (C 309 (L 1) (C 315 (L 1) E)))))) (C 260 (F (C 25 (F (C 33 (L 1) (C 75 (L 0) (C 81 (L 0) (C 178 (L 1) E))))) (C 171 (L 2) (C 268 (L 2) (C 298 (L 1) (C 304 (L 2) (C 310 (BS (C 223 (L 1) (C 229 (L 1) (C 242 (R 0 4) (C 271 (L 2) (C 319 (L 2) E)))))) (C 315 (L 1) E)))))))) (C 266 (L 2) E)))))))) (C 211 (F (C 25 (B (C 223 (L 0) (C 229 (L 0) (C 242 (L 0) (C 271 (L 1) E))))) (C 170 (L 2) (C 249 (L 1) (C 254 (F (C 25 (B (C 223 (L 0) (C 229 (L 0) (C 242 (L 0) (C 271 (L 2) E))))) (C 171 (L 2) (C 262 (F (C 25 (L 0) (C 298 (L 1) (C 315 (L 1) E)))) (C 298 (L 2) (C 304 (L 2) (C 310 (R 0 5) (C 315 (L 1) E)))))))) (C 266 (F (C 32 (L 1) (C 177 (L 2) (C 298 (L 1) (C 303 (L 2) (C 316 (L 1) E)))))) E)))))) (C 217 (F (C 32 (L 0) (C 176 (L 2) (C 249 (L 1) (C 254 (L 2) (C 260 (F (C 32 (L 1) (C 177 (L 2) (C 268 (L 2) (C 298 (L 2) (C 303 (L 2) (C 316 (L 1) E))))))) E)))))) E))))))) E))))))
lemma h7_215 : BoundedPred (fun p => grid3Get g7_215 p = true) 11 :=
  chunk_sound (n := 7) (B := 11) (len := 4) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_211 (cacheOk_cons_pred h7_208 (cacheOk_cons_pred h7_55 (cacheOk_cons_pred h7_54 cacheOk_nil)))) c7_215 (by decide +kernel)

def s7_216 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 334), (true, 279), (false, 112), (false, 120)] s7_base
def g7_216 : Grid3 := toGrid3 s7_216
open Cert Kids in
def c7_216 : Cert := (F (C 31 (R 1 0) (C 128 (R 4 3) (C 150 (R 4 2) (C 156 (R 4 1) (C 175 (B (C 223 (B (C 193 (L 2) (C 264 (BS (C 193 (L 2) (C 208 (L 1) (C 214 (L 2) (C 305 (B (C 192 (L 2) (C 201 (L 1) (C 213 (L 1) (C 249 (L 2) (C 255 (L 0) (C 297 (L 2) E))))))) E))))) (C 312 (B (C 192 (L 1) (C 257 (F (C 38 (L 1) (C 135 (L 2) (C 183 (L 2) (C 199 (L 2) (C 205 (L 2) E)))))) (C 262 (L 1) (C 304 (L 0) E))))) E)))) (C 229 (B (C 193 (B (C 137 (L 2) (C 143 (L 1) (C 185 (L 2) (C 318 (L 2) E))))) (C 319 (B (C 192 (L 2) (C 263 (L 2) (C 269 (L 2) (C 311 (B (C 191 (L 1) (C 256 (L 0) (C 268 (L 0) (C 303 (L 0) E))))) E))))) E))) (C 242 (B (C 186 (L 2) (C 192 (L 1) (C 234 (L 2) (C 318 (L 2) E))))) (C 271 (B (C 216 (R 0 4) (C 242 (B (C 186 (L 2) (C 192 (L 2) (C 234 (L 2) (C 311 (L 2) E))))) (C 312 (B (C 209 (L 1) (C 241 (L 2) (C 256 (B (C 202 (L 1) (C 241 (L 2) (C 297 (L 0) E)))) (C 262 (B (C 209 (L 1) (C 240 (L 0) (C 303 (L 0) E)))) (C 304 (L 0) E)))))) E)))) (C 319 (F (C 38 (B (C 216 (L 1) (C 241 (L 1) (C 264 (L 1) E)))) (C 135 (F (C 45 (L 0) (C 185 (L 0) (C 190 (F (C 199 (L 0) (C 240 (L 0) E))) (C 199 (L 0) (C 238 (L 0) E)))))) (C 183 (F (C 45 (L 0) (C 142 (F (C 192 (L 0) (C 199 (L 0) E))) (C 199 (L 0) (C 205 (L 2) (C 238 (L 0) E)))))) (C 199 (L 0) (C 205 (L 2) (C 225 (L 2) (C 231 (L 2) E)))))))) E)))))) E))))))
lemma h7_216 : BoundedPred (fun p => grid3Get g7_216 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 4) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_192 (cacheOk_cons_pred h7_187 (cacheOk_cons_pred h7_184 (cacheOk_cons_pred h7_110 cacheOk_nil)))) c7_216 (by decide +kernel)

def s7_217 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 334), (true, 279), (false, 112), (false, 150)] s7_base
def g7_217 : Grid3 := toGrid3 s7_217
open Cert Kids in
def c7_217 : Cert := (F (C 25 (L 0) (C 158 (R 0 0) (C 200 (L 1) (C 205 (F (C 25 (L 0) (C 165 (L 0) (C 213 (F (C 25 (L 0) (C 249 (L 1) (C 266 (L 0) E)))) (C 249 (L 1) (C 255 (F (C 25 (L 2) (C 165 (L 1) (C 298 (L 2) (C 309 (L 1) (C 315 (L 1) E)))))) (C 260 (F (C 25 (L 1) (C 220 (L 2) (C 268 (L 2) (C 298 (L 1) (C 304 (L 2) (C 310 (L 1) (C 315 (L 1) E)))))))) (C 266 (L 2) E)))))))) (C 211 (F (C 25 (L 0) (C 219 (L 2) (C 249 (L 1) (C 254 (F (C 25 (L 0) (C 220 (L 2) (C 262 (F (C 25 (L 0) (C 298 (L 1) (C 315 (L 1) E)))) (C 298 (L 2) (C 304 (L 2) (C 310 (L 1) (C 315 (L 1) E)))))))) (C 266 (L 2) E)))))) (C 217 (F (C 32 (L 0) (C 225 (L 2) (C 249 (L 1) (C 254 (L 2) (C 260 (L 2) E)))))) E)))))))
lemma h7_217 : BoundedPred (fun p => grid3Get g7_217 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 1) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_210 cacheOk_nil) c7_217 (by decide +kernel)

def s7_218 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 334), (true, 279), (false, 112), (false, 162)] s7_base
def g7_218 : Grid3 := toGrid3 s7_218
open Cert Kids in
def c7_218 : Cert := (F (C 24 (R 3 1) (C 121 (R 3 0) (C 199 (F (C 25 (L 2) (C 207 (L 1) (C 249 (L 1) (C 254 (F (C 25 (L 2) (C 214 (L 1) (C 262 (F (C 25 (L 0) (C 298 (L 1) (C 315 (L 1) E)))) (C 298 (L 2) (C 304 (L 2) (C 310 (L 1) (C 315 (L 1) E)))))))) (C 266 (L 2) E)))))) (C 205 (B (C 223 (F (C 24 (B (C 180 (L 2) (C 193 (L 0) (C 264 (L 2) (C 312 (L 0) E))))) (C 213 (L 2) (C 248 (F (C 25 (L 2) (C 214 (L 2) (C 256 (L 1) (C 298 (L 2) (C 304 (L 2) (C 310 (L 1) E))))))) (C 261 (F (C 24 (B (C 180 (F (C 32 (L 0) (C 74 (L 0) (C 80 (L 2) (C 298 (L 1) E))))) (C 193 (F (C 32 (L 0) (C 74 (L 1) (C 80 (L 2) E)))) (C 312 (L 0) E)))) (C 297 (L 2) E))) E))))) (C 229 (B (C 174 (B (C 124 (L 2) (C 144 (B (C 75 (L 2) (C 88 (L 2) (C 94 (L 0) (C 136 (L 1) (C 311 (L 0) E)))))) (C 312 (L 2) E)))) (C 193 (B (C 125 (L 2) (C 137 (F (C 24 (L 0) (C 213 (L 1) (C 248 (L 0) (C 261 (F (C 24 (L 0) (C 297 (L 0) (C 315 (L 2) E)))) (C 266 (L 2) E)))))) (C 143 (L 0) (C 185 (L 1) (C 318 (L 0) E)))))) (C 319 (B (C 192 (L 1) (C 263 (L 2) (C 269 (L 1) (C 311 (L 0) E))))) E)))) (C 242 (F (C 24 (B (C 174 (L 0) (C 180 (L 0) (C 186 (L 1) (C 192 (L 0) (C 234 (L 1) E)))))) (C 213 (L 1) (C 248 (F (C 25 (L 0) (C 304 (L 1) (C 310 (L 1) (C 315 (L 1) E))))) (C 261 (F (C 24 (F (C 32 (L 0) (C 74 (F (C 33 (L 0) (C 124 (L 0) (C 129 (L 0) E)))) (C 80 (F (C 39 (L 0) (C 123 (L 0) (C 136 (L 0) E)))) E)))) (C 297 (L 1) (C 315 (L 1) E)))) (C 266 (F (C 31 (L 0) (C 297 (L 1) (C 310 (L 2) (C 316 (L 1) E))))) E)))))) (C 271 (B (C 216 (F (C 24 (L 2) (C 248 (L 2) E))) (C 242 (F (C 24 (L 1) (C 213 (L 1) (C 248 (L 0) (C 261 (F (C 24 (F (C 32 (L 1) (C 74 (L 2) (C 80 (L 2) E)))) (C 297 (L 1) E))) E))))) (C 312 (L 2) E)))) (C 319 (L 1) E)))))) (C 217 (F (C 31 (F (C 39 (L 0) (C 81 (L 0) (C 87 (L 2) (C 135 (L 2) (C 232 (L 2) (C 249 (L 2) E))))))) (C 128 (L 2) (C 225 (L 2) (C 248 (L 2) (C 254 (F (C 31 (L 2) (C 262 (L 0) (C 297 (L 2) (C 310 (L 2) (C 316 (L 1) E)))))) (C 267 (F (C 31 (F (C 39 (L 0) (C 81 (L 0) (C 87 (L 0) (C 135 (L 2) (C 298 (L 1) E)))))) (C 128 (L 2) (C 297 (L 2) (C 303 (L 2) E))))) E))))))) E))))))
lemma h7_218 : BoundedPred (fun p => grid3Get g7_218 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 2) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_143 (cacheOk_cons_pred h7_142 cacheOk_nil)) c7_218 (by decide +kernel)

def s7_219 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 334), (true, 279), (false, 112), (false, 168)] s7_base
def g7_219 : Grid3 := toGrid3 s7_219
open Cert Kids in
def c7_219 : Cert := (F (C 31 (R 4 0) (C 127 (B (C 223 (B (C 180 (B (C 144 (L 2) (C 312 (L 2) E))) (C 193 (L 2) (C 264 (FS (C 38 (L 2) (C 135 (F (C 45 (L 2) (C 178 (L 2) (C 190 (L 1) (C 199 (L 2) E))))) (C 177 (L 2) (C 183 (L 2) (C 199 (L 2) (C 205 (L 2) E))))))) (C 312 (BS (C 192 (L 2) (C 257 (FS (C 38 (L 1) (C 135 (L 2) (C 177 (L 2) (C 183 (L 2) (C 199 (L 2) (C 205 (L 2) E))))))) (C 262 (L 1) (C 304 (L 0) E))))) E))))) (C 229 (B (C 193 (B (C 137 (L 2) (C 143 (L 1) (C 185 (L 2) (C 318 (L 2) E))))) (C 319 (B (C 192 (L 2) (C 263 (L 2) (C 269 (L 2) (C 311 (B (C 191 (L 1) (C 256 (L 0) (C 268 (L 0) (C 303 (L 0) E))))) E))))) E))) (C 242 (B (C 180 (L 2) (C 186 (L 2) (C 192 (L 0) (C 234 (L 0) (C 318 (L 2) E)))))) (C 271 (B (C 216 (R 0 1) (C 242 (B (C 186 (L 2) (C 192 (L 2) (C 234 (L 2) (C 311 (L 0) E))))) (C 312 (B (C 209 (R 0 2) (C 241 (L 2) (C 256 (BS (C 202 (L 1) (C 241 (L 2) (C 297 (L 0) E)))) (C 262 (B (C 209 (L 0) (C 240 (L 0) (C 303 (L 0) E)))) (C 304 (L 0) E)))))) E)))) (C 319 (B (C 216 (R 0 3) (C 241 (L 2) (C 264 (B (C 209 (R 0 2) (C 214 (L 2) (C 241 (L 2) (C 256 (R 0 4) (C 304 (L 0) E)))))) (C 269 (B (C 216 (L 1) (C 240 (L 0) (C 310 (L 0) E)))) (C 311 (B (C 209 (L 0) (C 240 (L 0) (C 257 (L 0) (C 268 (L 0) (C 303 (L 0) E)))))) E)))))) E)))))) (C 199 (F (C 32 (L 2) (C 207 (L 1) (C 249 (L 1) (C 254 (B (C 223 (L 2) (C 229 (L 2) (C 242 (L 1) (C 271 (B (C 216 (L 2) (C 242 (L 1) (C 312 (L 2) E)))) (C 319 (L 0) E)))))) (C 260 (L 2) E)))))) (C 205 (F (C 31 (L 2) (C 213 (L 2) (C 248 (B (C 223 (L 2) (C 229 (L 2) (C 242 (L 0) (C 271 (L 1) (C 319 (L 1) E)))))) (C 260 (F (C 31 (L 2) (C 220 (L 2) (C 268 (L 2) (C 297 (L 2) (C 310 (FS (C 31 (B (C 223 (B (C 180 (L 2) (C 193 (L 0) E))) (C 229 (L 2) (C 242 (L 0) (C 271 (L 2) (C 319 (L 1) E)))))) (C 220 (L 2) E))) (C 316 (L 1) E))))))) E))))) (C 211 (F (C 31 (F (C 39 (L 0) (C 81 (L 0) (C 87 (L 2) (C 135 (L 2) (C 221 (L 2) (C 249 (L 2) E))))))) (C 128 (L 2) (C 219 (L 2) (C 248 (L 2) (C 254 (F (C 31 (L 2) (C 220 (L 2) (C 262 (F (C 32 (L 1) (C 221 (L 2) (C 298 (L 1) (C 316 (L 1) E))))) (C 297 (L 2) (C 310 (R 0 5) (C 316 (L 1) E))))))) (C 267 (F (C 31 (F (C 39 (L 0) (C 81 (L 0) (C 87 (L 0) (C 135 (L 2) (C 298 (L 1) E)))))) (C 128 (L 2) (C 297 (L 2) (C 303 (L 2) E))))) E))))))) (C 224 (L 2) E)))))))
lemma h7_219 : BoundedPred (fun p => grid3Get g7_219 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 1) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_82 cacheOk_nil) c7_219 (by decide +kernel)

def s7_220 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 334), (true, 279), (false, 112)] s7_base
def g7_220 : Grid3 := toGrid3 s7_220
open Cert Kids in
def c7_220 : Cert := (F (C 24 (R 4 1) (C 120 (R 0 2) (C 150 (R 0 3) (C 156 (R 5 0) (C 162 (R 0 4) (C 168 (R 0 5) E)))))))
lemma h7_220 : BoundedPred (fun p => grid3Get g7_220 p = true) 11 :=
  chunk_sound (n := 7) (B := 11) (len := 6) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_219 (cacheOk_cons_pred h7_218 (cacheOk_cons_pred h7_217 (cacheOk_cons_pred h7_216 (cacheOk_cons_pred h7_196 (cacheOk_cons_pred h7_44 cacheOk_nil)))))) c7_220 (by decide +kernel)

def s7_221 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 334), (true, 279)] s7_base
def g7_221 : Grid3 := toGrid3 s7_221
open Cert Kids in
def c7_221 : Cert := (F (C 17 (R 0 1) (C 59 (R 0 2) (C 101 (R 0 3) (C 107 (R 5 0) (C 112 (R 0 4) E))))))
lemma h7_221 : BoundedPred (fun p => grid3Get g7_221 p = true) 12 :=
  chunk_sound (n := 7) (B := 12) (len := 5) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_220 (cacheOk_cons_pred h7_215 (cacheOk_cons_pred h7_214 (cacheOk_cons_pred h7_205 (cacheOk_cons_pred h7_171 cacheOk_nil))))) c7_221 (by decide +kernel)

def s7_222 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 334), (true, 291), (false, 101)] s7_base
def g7_222 : Grid3 := toGrid3 s7_222
open Cert Kids in
def c7_222 : Cert := (F (C 18 (R 2 3) (C 60 (R 2 2) (C 151 (F (C 19 (R 2 1) (C 61 (R 2 0) (C 201 (L 1) (C 205 (L 1) (C 210 (F (C 26 (L 1) (C 218 (F (C 33 (L 1) (C 226 (L 0) (C 254 (L 1) (C 273 (L 2) E))))) (C 254 (L 1) (C 260 (F (C 26 (L 1) (C 219 (L 1) (C 303 (L 1) (C 315 (L 1) E))))) (C 266 (F (C 33 (L 1) (C 225 (L 2) (C 303 (L 2) (C 309 (L 1) (C 322 (L 0) E)))))) E)))))) E)))))) (C 156 (F (C 18 (R 5 4) (C 164 (R 2 6) (C 200 (L 1) (C 206 (F (C 18 (F (C 26 (L 1) (C 68 (F (C 27 (L 1) (C 118 (L 1) (C 123 (L 1) (C 266 (L 1) E))))) (C 74 (F (C 33 (L 1) (C 117 (L 1) (C 130 (L 0) (C 273 (L 1) E))))) (C 266 (L 1) E))))) (C 259 (L 1) E))) (C 210 (F (C 25 (L 1) (C 171 (L 1) (C 218 (B (C 230 (L 2) (C 235 (B (C 181 (L 2) (C 192 (L 1) (C 325 (L 0) E)))) (C 241 (L 1) (C 283 (L 0) (C 325 (L 0) E)))))) (C 255 (L 1) (C 260 (FS (C 25 (BS (C 230 (L 0) (C 235 (B (C 181 (L 0) (C 192 (L 1) (C 325 (L 1) E)))) (C 241 (L 1) (C 283 (B (C 230 (L 1) (C 240 (L 1) (C 324 (L 1) E)))) (C 325 (L 2) E)))))) (C 171 (L 1) (C 219 (FS (C 32 (L 0) (C 178 (L 1) (C 269 (L 1) (C 275 (L 2) (C 304 (L 1) (C 322 (L 1) E))))))) (C 304 (L 1) (C 310 (FS (C 25 (F (C 33 (L 0) (C 75 (F (C 34 (L 1) (C 125 (F (C 178 (L 0) E)) (C 130 (L 0) (C 178 (L 0) E))))) (C 81 (F (C 124 (L 0) (C 137 (L 0) (C 185 (L 0) E)))) (C 178 (L 1) E))))) (C 171 (L 1) E))) (C 315 (L 1) E))))))) (C 266 (BS (C 230 (L 2) (C 235 (L 2) (C 241 (L 1) (C 283 (L 1) (C 325 (L 2) E)))))) E))))))) E)))))) (C 161 (F (C 25 (R 2 5) (C 169 (F (C 32 (L 0) (C 177 (L 1) (C 200 (L 2) (C 205 (B (C 230 (L 2) (C 235 (B (C 181 (L 2) (C 192 (L 0) (C 325 (L 0) E)))) (C 241 (L 1) (C 283 (L 1) (C 325 (L 0) E)))))) (C 224 (L 2) E)))))) (C 200 (L 1) (C 205 (F (C 25 (B (C 230 (L 0) (C 235 (L 1) (C 241 (L 1) (C 283 (L 1) (C 325 (L 1) E)))))) (C 171 (L 1) (C 213 (L 1) (C 255 (L 1) (C 260 (R 0 10) (C 266 (R 0 11) E))))))) (C 211 (F (C 25 (B (C 230 (L 0) (C 235 (L 1) (C 241 (L 1) (C 283 (L 1) (C 325 (L 1) E)))))) (C 170 (B (C 230 (L 2) (C 235 (L 0) (C 241 (L 1) (C 283 (L 1) (C 325 (L 0) E)))))) (C 254 (F (C 25 (R 0 7) (C 171 (L 1) (C 262 (L 1) (C 304 (L 1) (C 310 (R 0 9) (C 315 (L 1) E))))))) (C 266 (F (C 32 (L 1) (C 177 (L 1) (C 274 (L 2) (C 303 (L 2) (C 316 (L 1) (C 322 (L 1) E))))))) E))))) (C 217 (F (C 32 (L 0) (C 176 (B (C 230 (L 2) (C 235 (L 2) (C 241 (L 2) (C 283 (L 0) (C 325 (L 2) E)))))) (C 254 (F (C 32 (L 0) (C 178 (L 1) (C 262 (L 1) (C 304 (L 1) (C 309 (L 1) (C 322 (L 1) E))))))) (C 260 (F (C 32 (L 1) (C 177 (L 2) (C 268 (R 0 8) (C 303 (L 2) (C 316 (L 1) (C 322 (L 1) E))))))) (C 273 (L 2) E)))))) E))))))) E))))))
lemma h7_222 : BoundedPred (fun p => grid3Get g7_222 p = true) 11 :=
  chunk_sound (n := 7) (B := 11) (len := 7) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_193 (cacheOk_cons_pred h7_185 (cacheOk_cons_pred h7_149 (cacheOk_cons_pred h7_79 (cacheOk_cons_pred h7_73 (cacheOk_cons_pred h7_7 (cacheOk_cons_pred h7_6 cacheOk_nil))))))) c7_222 (by decide +kernel)

def s7_223 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 334), (true, 291), (false, 112), (false, 120)] s7_base
def g7_223 : Grid3 := toGrid3 s7_223
open Cert Kids in
def c7_223 : Cert := (F (C 31 (B (C 230 (F (C 39 (L 0) (C 81 (L 0) (C 87 (L 0) (C 135 (L 0) (C 151 (L 2) (C 182 (L 0) E))))))) (C 235 (L 0) (C 241 (L 0) (C 283 (L 0) E))))) (C 128 (R 4 0) (C 150 (R 1 2) (C 156 (R 1 1) (C 175 (B (C 230 (B (C 186 (L 2) (C 192 (L 1) (C 222 (L 2) (C 318 (L 2) E))))) (C 235 (L 2) (C 241 (L 1) (C 283 (B (C 230 (L 1) (C 240 (L 1) (C 324 (L 0) E)))) (C 325 (B (C 223 (L 1) (C 240 (L 0) (C 269 (B (C 216 (L 1) (C 240 (L 0) (C 310 (L 0) E)))) (C 282 (L 0) (C 317 (L 0) E)))))) E)))))) E))))))
lemma h7_223 : BoundedPred (fun p => grid3Get g7_223 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 3) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_212 (cacheOk_cons_pred h7_211 (cacheOk_cons_pred h7_52 cacheOk_nil))) c7_223 (by decide +kernel)

def s7_224 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 334), (true, 291), (false, 112), (false, 162)] s7_base
def g7_224 : Grid3 := toGrid3 s7_224
open Cert Kids in
def c7_224 : Cert := (F (C 24 (R 5 1) (C 121 (R 5 0) (C 199 (F (C 25 (L 1) (C 207 (L 1) (C 254 (FS (C 25 (L 1) (C 214 (L 1) (C 262 (L 1) (C 304 (L 2) (C 310 (L 1) (C 315 (L 1) E))))))) (C 266 (L 1) E))))) (C 205 (F (C 24 (F (C 32 (F (C 75 (L 0) (C 87 (L 0) (C 215 (L 1) (C 280 (L 1) E))))) (C 74 (F (C 33 (L 0) (C 124 (F (C 34 (L 0) (C 174 (L 1) (C 178 (L 0) (C 216 (L 0) (C 273 (L 0) E)))))) (C 129 (L 0) (C 215 (L 1) (C 273 (L 1) E)))))) (C 80 (F (C 39 (L 2) (C 123 (L 0) (C 136 (L 0) (C 214 (L 1) (C 280 (L 1) E)))))) (C 214 (L 1) (C 273 (L 1) E)))))) (C 213 (L 1) (C 248 (R 0 2) (C 261 (F (C 24 (F (C 32 (F (C 75 (L 0) (C 87 (F (C 124 (L 0) (C 137 (L 0) (C 143 (L 0) E)))) E))) (C 74 (F (C 33 (L 0) (C 124 (F (C 34 (L 0) (C 174 (L 1) (C 178 (L 0) (C 322 (L 0) E))))) (C 129 (F (C 137 (L 0) (C 173 (L 0) (C 179 (L 0) (C 185 (L 0) E))))) (C 322 (L 1) E))))) (C 80 (F (C 39 (L 1) (C 123 (F (C 131 (L 0) (C 173 (L 0) (C 179 (L 0) (C 185 (L 0) E))))) (C 136 (L 0) E)))) (C 322 (L 1) E))))) (C 297 (L 1) (C 315 (L 1) E)))) (C 266 (F (C 31 (L 0) (C 274 (L 2) (C 297 (L 1) (C 310 (L 2) (C 316 (L 1) (C 322 (L 1) E))))))) E)))))) (C 217 (F (C 31 (L 1) (C 128 (B (C 230 (L 2) (C 235 (L 2) (C 241 (L 1) (C 283 (L 0) (C 325 (L 0) E)))))) (C 225 (L 2) (C 248 (L 0) (C 254 (F (C 31 (L 0) (C 262 (L 1) (C 297 (L 1) (C 310 (L 2) (C 316 (L 1) (C 322 (L 1) E))))))) (C 267 (F (C 31 (B (C 230 (L 0) (C 235 (L 0) (C 241 (L 0) (C 283 (L 0) E))))) (C 128 (F (C 38 (L 0) (C 178 (L 1) (C 184 (L 2) (C 297 (L 1) E))))) (C 297 (L 1) (C 303 (L 2) (C 322 (L 1) E)))))) (C 273 (L 2) E)))))))) E))))))
lemma h7_224 : BoundedPred (fun p => grid3Get g7_224 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 2) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_143 (cacheOk_cons_pred h7_140 cacheOk_nil)) c7_224 (by decide +kernel)

def s7_225 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 334), (true, 291), (false, 112), (false, 168)] s7_base
def g7_225 : Grid3 := toGrid3 s7_225
open Cert Kids in
def c7_225 : Cert := (B (C 230 (F (C 31 (L 0) (C 127 (B (C 180 (L 2) (C 186 (L 2) (C 192 (L 2) (C 222 (L 2) (C 318 (L 2) E)))))) (C 199 (F (C 32 (L 2) (C 207 (L 1) (C 254 (L 1) (C 260 (L 2) E))))) (C 205 (F (C 31 (L 2) (C 213 (L 1) (C 248 (L 1) (C 260 (F (C 31 (L 0) (C 220 (L 1) (C 268 (L 2) (C 297 (L 2) (C 310 (L 2) (C 316 (L 1) E))))))) E))))) (C 211 (F (C 31 (L 0) (C 128 (L 2) (C 219 (L 2) (C 248 (L 1) (C 254 (F (C 31 (L 0) (C 220 (L 1) (C 262 (L 1) (C 297 (L 2) (C 310 (L 2) (C 316 (L 1) E))))))) (C 267 (F (C 31 (L 0) (C 128 (L 2) (C 297 (L 1) (C 303 (L 2) E))))) E))))))) E)))))) (C 235 (B (C 181 (B (C 131 (F (C 31 (L 0) (C 199 (L 0) (C 205 (F (C 31 (L 0) (C 213 (L 1) (C 248 (L 0) (C 260 (L 2) E))))) (C 211 (L 2) E))))) (C 143 (F (C 31 (L 0) (C 127 (L 1) (C 205 (L 0) (C 211 (L 0) E))))) (C 318 (L 2) E)))) (C 192 (F (C 31 (L 0) (C 127 (L 2) (C 205 (L 0) (C 211 (B (C 132 (L 0) (C 136 (L 1) (C 142 (L 0) (C 184 (L 1) (C 324 (L 0) E)))))) (C 224 (L 2) E)))))) (C 325 (L 2) E)))) (C 241 (F (C 31 (L 1) (C 127 (L 1) (C 205 (F (C 31 (L 0) (C 260 (FS (C 31 (L 0) (C 268 (L 1) (C 310 (L 1) (C 316 (L 1) (C 322 (L 1) E)))))) (C 273 (L 2) E)))) (C 211 (F (C 31 (L 0) (C 128 (L 1) (C 219 (L 1) (C 254 (R 0 0) (C 267 (F (C 31 (L 0) (C 128 (L 1) (C 303 (L 1) (C 322 (L 1) E))))) (C 273 (L 2) E))))))) (C 224 (L 2) E)))))) (C 283 (B (C 230 (L 2) (C 240 (F (C 31 (L 0) (C 127 (L 0) (C 211 (L 0) (C 224 (L 2) E))))) (C 324 (F (C 127 (L 0) (C 199 (L 1) (C 205 (L 1) (C 211 (L 0) (C 224 (L 2) E)))))) E)))) (C 325 (F (C 127 (B (C 223 (L 2) (C 240 (L 2) (C 269 (B (C 216 (L 1) (C 240 (L 0) (C 310 (L 0) E)))) (C 282 (L 0) (C 317 (L 0) E)))))) (C 199 (L 0) (C 205 (L 0) (C 211 (L 0) (C 224 (L 2) E)))))) E))))))
lemma h7_225 : BoundedPred (fun p => grid3Get g7_225 p = true) 10 :=
  chunk_sound (n := 7) (B := 10) (len := 0) (by omega) (allInBound_filterPath s7_base_inBound) cacheOk_nil c7_225 (by decide +kernel)

def s7_226 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 334), (true, 291), (false, 112)] s7_base
def g7_226 : Grid3 := toGrid3 s7_226
open Cert Kids in
def c7_226 : Cert := (F (C 24 (R 2 0) (C 120 (R 0 3) (C 150 (R 1 2) (C 156 (R 1 1) (C 162 (R 0 4) (C 168 (R 0 5) E)))))))
lemma h7_226 : BoundedPred (fun p => grid3Get g7_226 p = true) 11 :=
  chunk_sound (n := 7) (B := 11) (len := 6) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_225 (cacheOk_cons_pred h7_224 (cacheOk_cons_pred h7_223 (cacheOk_cons_pred h7_219 (cacheOk_cons_pred h7_218 (cacheOk_cons_pred h7_196 cacheOk_nil)))))) c7_226 (by decide +kernel)

def s7_227 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 334), (true, 291)] s7_base
def g7_227 : Grid3 := toGrid3 s7_227
open Cert Kids in
def c7_227 : Cert := (F (C 17 (R 2 2) (C 59 (R 2 1) (C 101 (R 0 3) (C 107 (R 5 0) (C 112 (R 0 4) E))))))
lemma h7_227 : BoundedPred (fun p => grid3Get g7_227 p = true) 12 :=
  chunk_sound (n := 7) (B := 12) (len := 5) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_226 (cacheOk_cons_pred h7_222 (cacheOk_cons_pred h7_190 (cacheOk_cons_pred h7_189 (cacheOk_cons_pred h7_156 cacheOk_nil))))) c7_227 (by decide +kernel)

def s7_228 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 334), (true, 326)] s7_base
def g7_228 : Grid3 := toGrid3 s7_228
open Cert Kids in
def c7_228 : Cert := (B (C 272 (R 7 2) (C 290 (R 6 3) (C 318 (B (C 265 (R 7 0) (C 289 (R 6 1) (C 310 (L 0) E)))) E))))
lemma h7_228 : BoundedPred (fun p => grid3Get g7_228 p = true) 12 :=
  chunk_sound (n := 7) (B := 12) (len := 4) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_117 (cacheOk_cons_pred h7_98 (cacheOk_cons_pred h7_17 (cacheOk_cons_pred h7_12 cacheOk_nil)))) c7_228 (by decide +kernel)

def s7_229 : List Pt := filterPath 7 [(false, 8), (false, 51), (true, 334)] s7_base
def g7_229 : Grid3 := toGrid3 s7_229
open Cert Kids in
def c7_229 : Cert := (B (C 279 (R 0 0) (C 291 (R 0 1) (C 326 (R 0 2) E))))
lemma h7_229 : BoundedPred (fun p => grid3Get g7_229 p = true) 13 :=
  chunk_sound (n := 7) (B := 13) (len := 3) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_228 (cacheOk_cons_pred h7_227 (cacheOk_cons_pred h7_221 cacheOk_nil))) c7_229 (by decide +kernel)

def s7_230 : List Pt := filterPath 7 [(false, 8), (false, 51)] s7_base
def g7_230 : Grid3 := toGrid3 s7_230
open Cert Kids in
def c7_230 : Cert := (B (C 286 (R 0 0) (C 292 (R 0 1) (C 334 (R 0 2) E))))
lemma h7_230 : BoundedPred (fun p => grid3Get g7_230 p = true) 14 :=
  chunk_sound (n := 7) (B := 14) (len := 3) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_229 (cacheOk_cons_pred h7_204 (cacheOk_cons_pred h7_178 cacheOk_nil))) c7_230 (by decide +kernel)

def s7_231 : List Pt := filterPath 7 [(false, 8)] s7_base
def g7_231 : Grid3 := toGrid3 s7_231
open Cert Kids in
def c7_231 : Cert := (F (C 16 (R 0 0) (C 51 (R 0 1) (C 63 (R 1 1) E))))
lemma h7_231 : BoundedPred (fun p => grid3Get g7_231 p = true) 15 :=
  chunk_sound (n := 7) (B := 15) (len := 2) (by omega) (allInBound_filterPath s7_base_inBound) (cacheOk_cons_pred h7_230 (cacheOk_cons_pred h7_134 cacheOk_nil)) c7_231 (by decide +kernel)

def s7_232 : List Pt := s7_base
def g7_232 : Grid3 := toGrid3 s7_232
open Cert Kids in
def c7_232 : Cert := (F (C 8 (R 0 0) (C 50 (R 2 0) (C 56 (R 4 0) E))))
lemma h7_232 : BoundedPred (fun p => grid3Get g7_232 p = true) 16 :=
  chunk_sound (n := 7) (B := 16) (len := 1) (by omega) s7_base_inBound (cacheOk_cons_pred h7_231 cacheOk_nil) c7_232 (by decide +kernel)


open Cert Kids in
def cert7_top : Cert := (F (C 0 (B (C 342 (R 0 0) E)) E))

lemma a7_le : a 7 ≤ 18 :=
  a_le_of_cert_cache (by omega) (by omega) (cacheOk_cons_pred h7_232 cacheOk_nil) 1 cert7_top (by decide +kernel)

lemma a0_le : a 0 ≤ 0 := by
  refine csSup_le ⟨0, [], rfl, by simp⟩ ?_
  intro k hk
  rcases hk with ⟨l, rfl, _⟩
  cases l with
  | nil => exact le_refl 0
  | cons x _ => exact Fin.elim0 x.1

lemma a1_le : a 1 ≤ 1 := by
  refine csSup_le ⟨0, [], rfl, by simp⟩ ?_
  intro k hk
  rcases hk with ⟨l, rfl, hinc⟩
  cases l with
  | nil => exact Nat.zero_le 1
  | cons x rest =>
    cases rest with
    | nil => exact le_refl 1
    | cons y _ =>
      rw [List.pairwise_cons] at hinc
      have hxy := hinc.1 y List.mem_cons_self
      simp only [TwoLess] at hxy
      have hx1 := x.1.isLt; have hx2 := x.2.1.isLt; have hx3 := x.2.2.isLt
      have hy1 := y.1.isLt; have hy2 := y.2.1.isLt; have hy3 := y.2.2.isLt
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

theorem solution_aux : OMA.R_oeis_a341822_R1.H1 := by
  intro n hn
  match n, hn with
  | 0, _ => exact real_bound_of_a_le a0_le (by decide)
  | 1, _ => exact real_bound_of_a_le a1_le (by decide)
  | 2, _ => exact real_bound_of_a_le a2_le (by decide)
  | 3, _ => exact real_bound_of_a_le a3_le (by decide)
  | 4, _ => exact real_bound_of_a_le a4_le (by decide)
  | 5, _ => exact real_bound_of_a_le a5_le (by decide)
  | 6, _ => exact real_bound_of_a_le a6_le (by decide)
  | 7, _ => exact real_bound_of_a_le a7_le (by decide)

end OMA_A341822_H1

theorem OMA.solution : OMA.R_oeis_a341822_R1.H1 :=
  OMA_A341822_H1.solution_aux
