import OMAStatements.S_mo_301569
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open OMA.S_mo_301569

namespace OMA_mo_301569_Proof

/-! ### Section 1: Single-row Schensted bumping and reverse bumping -/

private def bumpRow (x : ℕ) : List ℕ → List ℕ × Option ℕ
  | [] => ([x], none)
  | a :: as =>
    if x < a then
      (x :: as, some a)
    else
      let res := bumpRow x as
      (a :: res.1, res.2)

private def unbumpRow (y : ℕ) : List ℕ → List ℕ × ℕ
  | [] => ([], y)
  | [a] => ([y], a)
  | a :: b :: rest =>
    if b < y then
      let res := unbumpRow y (b :: rest)
      (a :: res.1, res.2)
    else
      (y :: b :: rest, a)

private lemma bumpRow_none_iff (x : ℕ) (r : List ℕ) :
    (bumpRow x r).2 = none ↔ ∀ a ∈ r, a ≤ x := by
  induction r with
  | nil => simp [bumpRow]
  | cons a as ih =>
    simp only [bumpRow]
    split_ifs with h
    · simp only [false_iff, not_forall]
      exact ⟨a, List.mem_cons_self, not_le.mpr h⟩
    · simp only [ih, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun h2 => ⟨not_lt.mp h, h2⟩, fun h2 => h2.2⟩

private lemma bumpRow_none_fst (x : ℕ) (r : List ℕ) (h : (bumpRow x r).2 = none) :
    (bumpRow x r).1 = r ++ [x] := by
  induction r with
  | nil => simp [bumpRow]
  | cons a as ih =>
    simp only [bumpRow] at h ⊢
    split_ifs at h ⊢ with hlt
    simp [ih h]

private lemma bumpRow_some_length (x : ℕ) (r : List ℕ) (y : ℕ)
    (h : (bumpRow x r).2 = some y) : (bumpRow x r).1.length = r.length := by
  induction r with
  | nil => simp [bumpRow] at h
  | cons a as ih =>
    simp only [bumpRow] at h ⊢
    split_ifs at h ⊢ with hlt
    · simp
    · simp [ih h]

private lemma bumpRow_some_lt (x : ℕ) (r : List ℕ) (y : ℕ)
    (h : (bumpRow x r).2 = some y) : x < y := by
  induction r with
  | nil => simp [bumpRow] at h
  | cons a as ih =>
    simp only [bumpRow] at h
    split_ifs at h with hlt
    · cases h; exact hlt
    · exact ih h

private lemma bumpRow_some_mem (x : ℕ) (r : List ℕ) (y : ℕ)
    (h : (bumpRow x r).2 = some y) : y ∈ r := by
  induction r with
  | nil => simp [bumpRow] at h
  | cons a as ih =>
    simp only [bumpRow] at h
    split_ifs at h with hlt
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (ih h)

private lemma bumpRow_some_perm (x : ℕ) (r : List ℕ) (y : ℕ)
    (h : (bumpRow x r).2 = some y) : (y :: (bumpRow x r).1).Perm (x :: r) := by
  induction r with
  | nil => simp [bumpRow] at h
  | cons a as ih =>
    simp only [bumpRow] at h ⊢
    split_ifs at h ⊢ with hlt
    · cases h; exact List.Perm.swap x y as
    · have ih' := ih h
      exact (List.Perm.swap a y _).trans ((ih'.cons a).trans (List.Perm.swap x a as))

private lemma bumpRow_some_pairwise (x : ℕ) (r : List ℕ) (y : ℕ)
    (hr : r.Pairwise (· < ·)) (hx : x ∉ r) (h : (bumpRow x r).2 = some y) :
    (bumpRow x r).1.Pairwise (· < ·) := by
  induction r with
  | nil => simp [bumpRow] at h
  | cons a as ih =>
    rw [List.pairwise_cons] at hr
    simp only [List.mem_cons, not_or] at hx
    simp only [bumpRow] at h ⊢
    split_ifs at h ⊢ with hlt
    · rw [List.pairwise_cons]
      exact ⟨fun b hb => lt_trans hlt (hr.1 b hb), hr.2⟩
    · rw [List.pairwise_cons]
      refine ⟨?_, ih hr.2 hx.2 h⟩
      intro b hb
      have hperm := bumpRow_some_perm x as y h
      have hmem : b ∈ x :: as := hperm.subset (List.mem_cons_of_mem y hb)
      rcases List.mem_cons.mp hmem with rfl | hbas
      · exact lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hx.1)
      · exact hr.1 b hbas

private lemma bumpRow_some_le (x : ℕ) (r : List ℕ) (y : ℕ)
    (h : (bumpRow x r).2 = some y) :
    ∀ (j : ℕ) (hj1 : j < (bumpRow x r).1.length) (hj2 : j < r.length),
      (bumpRow x r).1[j]'hj1 ≤ r[j]'hj2 := by
  induction r with
  | nil => simp [bumpRow] at h
  | cons a as ih =>
    simp only [bumpRow] at h ⊢
    split_ifs at h ⊢ with hlt
    · intro j hj1 hj2
      cases j with
      | zero => exact le_of_lt hlt
      | succ j' => exact le_rfl
    · intro j hj1 hj2
      cases j with
      | zero => exact le_rfl
      | succ j' => exact ih h j' (Nat.lt_of_succ_lt_succ hj1) (Nat.lt_of_succ_lt_succ hj2)

private lemma bumpRow_some_pos (x : ℕ) (r : List ℕ) (y : ℕ)
    (hr : r.Pairwise (· < ·)) (hx : x ∉ r) (h : (bumpRow x r).2 = some y) :
    ∃ (j₀ : ℕ) (hj₀ : j₀ < r.length) (hj₀' : j₀ < (bumpRow x r).1.length),
      r[j₀]'hj₀ = y ∧ (bumpRow x r).1[j₀]'hj₀' = x ∧
      (∀ (j : ℕ) (hj1 : j < (bumpRow x r).1.length) (hj2 : j < r.length),
        j ≠ j₀ → (bumpRow x r).1[j]'hj1 = r[j]'hj2) ∧
      (∀ (j : ℕ) (hj : j < r.length), j < j₀ → r[j]'hj < x) := by
  induction r with
  | nil => simp [bumpRow] at h
  | cons a as ih =>
    rw [List.pairwise_cons] at hr
    simp only [List.mem_cons, not_or] at hx
    simp only [bumpRow] at h ⊢
    split_ifs at h ⊢ with hlt
    · cases h
      refine ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, rfl, rfl, ?_, ?_⟩
      · intro j hj1 hj2 hne
        cases j with
        | zero => exact absurd rfl hne
        | succ j' => rfl
      · intro j _ hj; exact absurd hj (Nat.not_lt_zero j)
    · obtain ⟨j₀, hj₀, hj₀', hry, hrx, hother, hlt_prev⟩ := ih hr.2 hx.2 h
      refine ⟨j₀ + 1, Nat.succ_lt_succ hj₀, Nat.succ_lt_succ hj₀', hry, hrx, ?_, ?_⟩
      · intro j hj1 hj2 hne
        cases j with
        | zero => rfl
        | succ j' =>
          exact hother j' (Nat.lt_of_succ_lt_succ hj1) (Nat.lt_of_succ_lt_succ hj2)
            (fun heq => hne (congrArg Nat.succ heq))
      · intro j hj hltj
        cases j with
        | zero => exact lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hx.1)
        | succ j' => exact hlt_prev j' (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hltj)

private lemma unbumpRow_bumpRow (x : ℕ) (r : List ℕ) (y : ℕ)
    (hr : r.Pairwise (· < ·)) (h : (bumpRow x r).2 = some y) :
    unbumpRow y (bumpRow x r).1 = (r, x) := by
  induction r with
  | nil => simp [bumpRow] at h
  | cons a as ih =>
    rw [List.pairwise_cons] at hr
    simp only [bumpRow] at h ⊢
    split_ifs at h ⊢ with hlt
    · cases h
      cases as with
      | nil => simp [unbumpRow]
      | cons b rest =>
        have hab : y < b := hr.1 b List.mem_cons_self
        simp [unbumpRow, not_lt.mpr (le_of_lt hab)]
    · have ih' := ih hr.2 h
      cases as with
      | nil => simp [bumpRow] at h
      | cons b rest =>
        have hlen : (bumpRow x (b :: rest)).1.length = (b :: rest).length :=
          bumpRow_some_length x (b :: rest) y h
        cases ht : (bumpRow x (b :: rest)).1 with
        | nil => simp [ht] at hlen
        | cons c cs =>
          have hcy : c < y := by
            have hle := bumpRow_some_le x (b :: rest) y h 0
              (by rw [ht]; exact Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
            simp only [ht, List.getElem_cons_zero] at hle
            have hmem : c ∈ x :: b :: rest :=
              (bumpRow_some_perm x (b :: rest) y h).subset (by rw [ht]; exact List.mem_cons_of_mem y List.mem_cons_self)
            rcases List.mem_cons.mp hmem with hcx | hcb
            · rw [hcx]; exact bumpRow_some_lt x (b :: rest) y h
            · have hcb_eq : c = b := by
                rcases List.mem_cons.mp hcb with hcb' | hcrest
                · exact hcb'
                · exfalso
                  rw [List.pairwise_cons] at hr
                  exact not_lt.mpr hle (hr.2.1 c hcrest)
              rw [hcb_eq]
              rcases lt_trichotomy b x with hbx | rfl | hxb
              · exact lt_trans hbx (bumpRow_some_lt x (b :: rest) y h)
              · exact bumpRow_some_lt b (b :: rest) y h
              · simp [bumpRow, hxb] at ht
                exact absurd (hcb_eq.symm.trans ht.1.symm) (ne_of_gt hxb)
          simp only [unbumpRow, hcy, ↓reduceIte]
          rw [← ht, ih']

private lemma unbumpRow_length (y : ℕ) (r : List ℕ) (hr : r ≠ []) :
    (unbumpRow y r).1.length = r.length := by
  induction r with
  | nil => exact absurd rfl hr
  | cons a as ih =>
    cases as with
    | nil => simp [unbumpRow]
    | cons b rest =>
      simp only [unbumpRow]
      split_ifs
      · simp [ih (List.cons_ne_nil b rest)]
      · simp

private lemma unbumpRow_lt (y : ℕ) (r : List ℕ) (hr : r ≠ [])
    (h0 : r[0]'(List.length_pos_iff.mpr hr) < y) :
    (unbumpRow y r).2 < y := by
  induction r with
  | nil => exact absurd rfl hr
  | cons a as ih =>
    cases as with
    | nil => simpa [unbumpRow] using h0
    | cons b rest =>
      simp only [unbumpRow]
      split_ifs with hby
      · exact ih (List.cons_ne_nil b rest) hby
      · simpa using h0

private lemma unbumpRow_perm (y : ℕ) (r : List ℕ) (hr : r ≠ []) :
    ((unbumpRow y r).2 :: (unbumpRow y r).1).Perm (y :: r) := by
  induction r with
  | nil => exact absurd rfl hr
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [unbumpRow]
      exact List.Perm.swap y a []
    | cons b rest =>
      simp only [unbumpRow]
      split_ifs with hby
      · have ih' := ih (List.cons_ne_nil b rest)
        exact (List.Perm.swap _ _ _).trans ((ih'.cons a).trans (List.Perm.swap _ _ _))
      · exact List.Perm.swap y a (b :: rest)

private lemma unbumpRow_pairwise (y : ℕ) (r : List ℕ) (hr : r.Pairwise (· < ·))
    (hne : r ≠ []) (hy : y ∉ r) (h0 : r[0]'(List.length_pos_iff.mpr hne) < y) :
    (unbumpRow y r).1.Pairwise (· < ·) := by
  induction r with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil => simp [unbumpRow]
    | cons b rest =>
      rw [List.pairwise_cons] at hr
      rw [List.mem_cons, not_or] at hy
      simp only [unbumpRow]
      split_ifs with hby
      · rw [List.pairwise_cons]
        refine ⟨?_, ih hr.2 (List.cons_ne_nil b rest) hy.2 hby⟩
        intro c hc
        have hmem : c ∈ y :: b :: rest :=
          (unbumpRow_perm y (b :: rest) (List.cons_ne_nil b rest)).subset (List.mem_cons_of_mem _ hc)
        rcases List.mem_cons.mp hmem with rfl | hcb
        · exact h0
        · exact hr.1 c hcb
      · rw [List.pairwise_cons]
        refine ⟨?_, hr.2⟩
        intro c hc
        have hyb : y < b := lt_of_le_of_ne (not_lt.mp hby) (fun heq => hy.2 (heq ▸ List.mem_cons_self))
        rcases List.mem_cons.mp hc with rfl | hcrest
        · exact hyb
        · rw [List.pairwise_cons] at hr
          exact lt_trans hyb (hr.2.1 c hcrest)

private lemma unbumpRow_ge (y : ℕ) (r : List ℕ) (hne : r ≠ [])
    (h0 : r[0]'(List.length_pos_iff.mpr hne) < y) :
    ∀ (j : ℕ) (hj1 : j < r.length) (hj2 : j < (unbumpRow y r).1.length),
      r[j]'hj1 ≤ (unbumpRow y r).1[j]'hj2 := by
  induction r with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil =>
      intro j hj1 hj2
      cases j with
      | zero => exact le_of_lt h0
      | succ j' => simp at hj1
    | cons b rest =>
      simp only [unbumpRow]
      split_ifs with hby
      · intro j hj1 hj2
        cases j with
        | zero => exact le_rfl
        | succ j' =>
          exact ih (List.cons_ne_nil b rest) hby j'
            (Nat.lt_of_succ_lt_succ hj1) (Nat.lt_of_succ_lt_succ hj2)
      · intro j hj1 hj2
        cases j with
        | zero => exact le_of_lt h0
        | succ j' => exact le_rfl

private lemma unbumpRow_pos (y : ℕ) (r : List ℕ) (hr : r.Pairwise (· < ·))
    (hne : r ≠ []) (hy : y ∉ r) (h0 : r[0]'(List.length_pos_iff.mpr hne) < y) :
    ∃ (j₀ : ℕ) (hj₀ : j₀ < r.length) (hj₀' : j₀ < (unbumpRow y r).1.length),
      r[j₀]'hj₀ = (unbumpRow y r).2 ∧ (unbumpRow y r).1[j₀]'hj₀' = y ∧
      (∀ (j : ℕ) (hj1 : j < r.length) (hj2 : j < (unbumpRow y r).1.length),
        j ≠ j₀ → (unbumpRow y r).1[j]'hj2 = r[j]'hj1) ∧
      (∀ (j : ℕ) (hj : j < r.length), j₀ < j → y < r[j]'hj) := by
  induction r with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil =>
      refine ⟨0, Nat.zero_lt_succ 0, Nat.zero_lt_succ 0, rfl, rfl, ?_, ?_⟩
      · intro j hj1 _ hne0
        cases j with
        | zero => exact absurd rfl hne0
        | succ j' => simp at hj1
      · intro j hj hlt; simp at hj; omega
    | cons b rest =>
      rw [List.pairwise_cons] at hr
      rw [List.mem_cons, not_or] at hy
      simp only [unbumpRow]
      split_ifs with hby
      · obtain ⟨j₀, hj₀, hj₀', hrx, hry, hother, hgt⟩ :=
          ih hr.2 (List.cons_ne_nil b rest) hy.2 hby
        refine ⟨j₀ + 1, Nat.succ_lt_succ hj₀, Nat.succ_lt_succ hj₀', hrx, hry, ?_, ?_⟩
        · intro j hj1 hj2 hne'
          cases j with
          | zero => rfl
          | succ j' =>
            exact hother j' (Nat.lt_of_succ_lt_succ hj1) (Nat.lt_of_succ_lt_succ hj2)
              (fun heq => hne' (congrArg Nat.succ heq))
        · intro j hj hlt
          cases j with
          | zero => omega
          | succ j' => exact hgt j' (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hlt)
      · refine ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, rfl, rfl, ?_, ?_⟩
        · intro j hj1 hj2 hne0
          cases j with
          | zero => exact absurd rfl hne0
          | succ j' => rfl
        · intro j hj hlt
          have hyb : y < b := lt_of_le_of_ne (not_lt.mp hby) (fun heq => hy.2 (heq ▸ List.mem_cons_self))
          cases j with
          | zero => omega
          | succ j' =>
            cases j' with
            | zero => exact hyb
            | succ j'' =>
              rw [List.pairwise_cons] at hr
              exact lt_trans hyb (hr.2.1 _ (List.getElem_mem _))

private lemma bumpRow_unbumpRow (y : ℕ) (r : List ℕ) (hr : r.Pairwise (· < ·))
    (hne : r ≠ []) (hy : y ∉ r) (h0 : r[0]'(List.length_pos_iff.mpr hne) < y) :
    bumpRow (unbumpRow y r).2 (unbumpRow y r).1 = (r, some y) := by
  induction r with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [unbumpRow, bumpRow]
      have hay : a < y := h0
      simp [hay]
    | cons b rest =>
      rw [List.pairwise_cons] at hr
      rw [List.mem_cons, not_or] at hy
      simp only [unbumpRow]
      split_ifs with hby
      · have ih' := ih hr.2 (List.cons_ne_nil b rest) hy.2 hby
        have hax : a < (unbumpRow y (b :: rest)).2 := by
          have hmem : (unbumpRow y (b :: rest)).2 ∈ y :: b :: rest :=
            (unbumpRow_perm y (b :: rest) (List.cons_ne_nil b rest)).subset List.mem_cons_self
          rcases List.mem_cons.mp hmem with heq | hmem'
          · exact absurd heq (ne_of_lt (unbumpRow_lt y (b :: rest) (List.cons_ne_nil b rest) hby))
          · exact hr.1 _ hmem'
        simp only [bumpRow, not_lt.mpr (le_of_lt hax), ↓reduceIte]
        rw [ih']
      · simp only [bumpRow]
        have hay : a < y := h0
        simp [hay]

/-! ### Section 2: Full-tableau Schensted insertion, deletion, and Type A RSK -/

private def IsTableau (T : List (List ℕ)) : Prop :=
  IsYoungShape (T.map List.length) ∧
  (∀ r ∈ T, r.Pairwise (· < ·)) ∧
  (∀ (i j : ℕ) (h1 : i < T.length) (h2 : i + 1 < T.length)
      (hj1 : j < (T[i]'h1).length) (hj2 : j < (T[i + 1]'h2).length),
      (T[i]'h1)[j]'hj1 < (T[i + 1]'h2)[j]'hj2) ∧
  T.flatten.Nodup

private lemma isTableau_cons_iff (r : List ℕ) (rs : List (List ℕ)) :
    IsTableau (r :: rs) ↔
      0 < r.length ∧
      (∀ s ∈ rs, s.length ≤ r.length) ∧
      r.Pairwise (· < ·) ∧
      (∀ (hrs : 0 < rs.length) (j : ℕ) (hj1 : j < r.length) (hj2 : j < (rs[0]'hrs).length),
        r[j]'hj1 < (rs[0]'hrs)[j]'hj2) ∧
      (∀ x ∈ r, x ∉ rs.flatten) ∧
      IsTableau rs := by
  unfold IsTableau IsYoungShape
  simp only [List.map_cons, List.pairwise_cons, List.mem_cons, forall_eq_or_imp,
    List.flatten_cons, List.nodup_append]
  constructor
  · rintro ⟨⟨⟨hlen_ge, hlen_pw⟩, hrpos, hrspos⟩, ⟨hrpw, hrspw⟩, hcol, hrnod, hrsnod, hdisj⟩
    refine ⟨hrpos, ?_, hrpw, ?_, fun x hx hxf => hdisj x hx x hxf rfl, ⟨⟨hlen_pw, hrspos⟩, hrspw, ?_, hrsnod⟩⟩
    · intro s hs
      exact hlen_ge s.length (List.mem_map_of_mem hs)
    · intro hrs j hj1 hj2
      exact hcol 0 j (Nat.zero_lt_succ _) (Nat.succ_lt_succ hrs) hj1 hj2
    · intro i j h1 h2 hj1 hj2
      exact hcol (i + 1) j (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2) hj1 hj2
  · rintro ⟨hrpos, hlen_ge, hrpw, hcol0, hdisj, ⟨⟨hlen_pw, hrspos⟩, hrspw, hcolrs, hrsnod⟩⟩
    refine ⟨⟨⟨?_, hlen_pw⟩, hrpos, hrspos⟩, ⟨hrpw, hrspw⟩, ?_, ?_, hrsnod, fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩
    · intro l hl
      rcases List.mem_map.mp hl with ⟨s, hs, rfl⟩
      exact hlen_ge s hs
    · intro i j h1 h2 hj1 hj2
      cases i with
      | zero => exact hcol0 (Nat.lt_of_succ_lt_succ h2) j hj1 hj2
      | succ i' =>
        exact hcolrs i' j (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2) hj1 hj2
    · exact hrpw.imp (fun {a b} h => ne_of_lt h)

private def rowInsert (x : ℕ) : List (List ℕ) → List (List ℕ) × ℕ
  | [] => ([[x]], 0)
  | r :: rs =>
    match bumpRow x r with
    | (r', none) => (r' :: rs, 0)
    | (r', some y) =>
      let res := rowInsert y rs
      (r' :: res.1, res.2 + 1)

private def rowDelete : ℕ → List (List ℕ) → List (List ℕ) × ℕ
  | _, [] => ([], 0)
  | 0, r :: rs =>
    match r.reverse with
    | [] => (rs, 0)
    | y :: rrev =>
      if rrev.isEmpty then (rs, y)
      else (rrev.reverse :: rs, y)
  | idx + 1, r :: rs =>
    let res := rowDelete idx rs
    let res' := unbumpRow res.2 r
    (res'.1 :: res.1, res'.2)

private def incAt : ℕ → List ℕ → List ℕ
  | 0, [] => [1]
  | 0, a :: as => (a + 1) :: as
  | _ + 1, [] => [1]
  | idx + 1, a :: as => a :: incAt idx as

private def decAt : ℕ → List ℕ → List ℕ
  | _, [] => []
  | 0, a :: as => if a ≤ 1 then as else (a - 1) :: as
  | idx + 1, a :: as => a :: decAt idx as

private def appendAtRow : ℕ → ℕ → List (List ℕ) → List (List ℕ)
  | 0, k, [] => [[k]]
  | 0, k, r :: rs => (r ++ [k]) :: rs
  | _ + 1, k, [] => [[k]]
  | idx + 1, k, r :: rs => r :: appendAtRow idx k rs

private def removeAtRow : ℕ → List (List ℕ) → List (List ℕ)
  | _, [] => []
  | 0, r :: rs => if r.length ≤ 1 then rs else r.dropLast :: rs
  | idx + 1, r :: rs => r :: removeAtRow idx rs

private def findRowOf (k : ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | r :: rs => if k ∈ r then 0 else findRowOf k rs + 1

private def IsCorner (idx : ℕ) (sh : List ℕ) : Prop :=
  ∃ h : idx < sh.length, ∀ h2 : idx + 1 < sh.length, sh[idx + 1]'h2 < sh[idx]'h

private lemma rowInsert_perm (x : ℕ) (T : List (List ℕ)) :
    (rowInsert x T).1.flatten.Perm (x :: T.flatten) := by
  induction T generalizing x with
  | nil => simp [rowInsert]
  | cons r rs ih =>
    simp only [rowInsert]
    cases hb : bumpRow x r with
    | mk r' opt =>
      cases opt with
      | none =>
        have h1 : (bumpRow x r).1 = r' := by rw [hb]
        have h2 : (bumpRow x r).2 = none := by rw [hb]
        have hr' := bumpRow_none_fst x r h2
        rw [h1] at hr'
        subst hr'
        simp only [List.flatten_cons, List.append_assoc]
        exact (List.perm_append_comm (l₁ := r) (l₂ := x :: rs.flatten)).trans
          (List.Perm.cons x List.perm_append_comm)
      | some y =>
        have h1 : (bumpRow x r).1 = r' := by rw [hb]
        have h2 : (bumpRow x r).2 = some y := by rw [hb]
        have hbp := bumpRow_some_perm x r y h2
        rw [h1] at hbp
        have ih' := ih y
        simp only [List.flatten_cons]
        exact (List.Perm.append_left r' ih').trans <|
          (List.perm_append_comm (l₁ := r') (l₂ := y :: rs.flatten)).trans <|
          (List.Perm.cons y List.perm_append_comm).trans <|
          List.Perm.append_right rs.flatten hbp

private lemma rowInsert_idx_le (x : ℕ) (T : List (List ℕ)) :
    (rowInsert x T).2 ≤ T.length := by
  induction T generalizing x with
  | nil => simp [rowInsert]
  | cons r rs ih =>
    simp only [rowInsert]
    cases hb : bumpRow x r with
    | mk r' opt =>
      cases opt with
      | none => simp
      | some y => exact Nat.succ_le_succ (ih y)

private lemma rowInsert_shape (x : ℕ) (T : List (List ℕ)) :
    (rowInsert x T).1.map List.length = incAt (rowInsert x T).2 (T.map List.length) := by
  induction T generalizing x with
  | nil => simp [rowInsert, incAt]
  | cons r rs ih =>
    simp only [rowInsert]
    cases hb : bumpRow x r with
    | mk r' opt =>
      cases opt with
      | none =>
        have h1 : (bumpRow x r).1 = r' := by rw [hb]
        have h2 : (bumpRow x r).2 = none := by rw [hb]
        have hr' := bumpRow_none_fst x r h2
        rw [h1] at hr'
        subst hr'
        simp [incAt]
      | some y =>
        have h1 : (bumpRow x r).1 = r' := by rw [hb]
        have h2 : (bumpRow x r).2 = some y := by rw [hb]
        have hlen := bumpRow_some_length x r y h2
        rw [h1] at hlen
        simp only [List.map_cons, incAt, hlen, ih y]

private lemma rowInsert_head_eq (x : ℕ) (r : List ℕ) (rs : List (List ℕ)) :
    ∃ (hrs' : 0 < (rowInsert x (r :: rs)).1.length),
      (rowInsert x (r :: rs)).1[0]'hrs' = (bumpRow x r).1 := by
  rcases hb : bumpRow x r with ⟨r', opt⟩
  cases opt <;> refine ⟨by simp [rowInsert, hb], by simp [rowInsert, hb]⟩

private lemma rowInsert_isTableau (x : ℕ) (T : List (List ℕ))
    (hT : IsTableau T) (hx : x ∉ T.flatten) :
    IsTableau (rowInsert x T).1 := by
  induction T generalizing x with
  | nil =>
    rw [rowInsert, isTableau_cons_iff]
    refine ⟨by simp, by simp, by simp, by simp, by simp, ?_⟩
    simp [IsTableau, IsYoungShape]
  | cons r rs ih =>
    rw [isTableau_cons_iff] at hT
    obtain ⟨hrpos, hlen_ge, hrpw, hcol0, hdisj, hrsT⟩ := hT
    simp only [List.flatten_cons, List.mem_append, not_or] at hx
    simp only [rowInsert]
    cases hb : bumpRow x r with
    | mk r' opt =>
      cases opt with
      | none =>
        have h1 : (bumpRow x r).1 = r' := by rw [hb]
        have h2 : (bumpRow x r).2 = none := by rw [hb]
        have hr' := bumpRow_none_fst x r h2
        have hlt_all := (bumpRow_none_iff x r).mp h2
        rw [h1] at hr'
        subst hr'
        rw [isTableau_cons_iff]
        refine ⟨by simp, ?_, ?_, ?_, ?_, hrsT⟩
        · intro s hs; exact le_trans (hlen_ge s hs) (by simp)
        · rw [List.pairwise_append]
          refine ⟨hrpw, by simp, ?_⟩
          intro a ha b hb'
          simp only [List.mem_singleton] at hb'
          subst hb'
          exact lt_of_le_of_ne (hlt_all a ha) (fun heq => hx.1 (heq ▸ ha))
        · intro hrs j hj1 hj2
          have hjr : j < r.length := lt_of_lt_of_le hj2 (hlen_ge _ (List.getElem_mem hrs))
          rw [List.getElem_append_left hjr]
          exact hcol0 hrs j hjr hj2
        · intro a ha
          simp only [List.mem_append, List.mem_singleton] at ha
          rcases ha with har | rfl
          · exact hdisj a har
          · exact hx.2
      | some y =>
        have h1 : (bumpRow x r).1 = r' := by rw [hb]
        have h2 : (bumpRow x r).2 = some y := by rw [hb]
        have hlen := bumpRow_some_length x r y h2
        have hylt := bumpRow_some_lt x r y h2
        have hymem := bumpRow_some_mem x r y h2
        have hbp := bumpRow_some_perm x r y h2
        have hr'pw := bumpRow_some_pairwise x r y hrpw hx.1 h2
        have hle := bumpRow_some_le x r y h2
        obtain ⟨j₀, hj₀, hj₀', hry, hrx, hother, hlt_prev⟩ := bumpRow_some_pos x r y hrpw hx.1 h2
        simp only [h1] at hlen hbp hr'pw hle hj₀' hrx hother
        have hy_not_rs : y ∉ rs.flatten := hdisj y hymem
        have hrs'T := ih y hrsT hy_not_rs
        rw [isTableau_cons_iff]
        refine ⟨by omega, ?_, hr'pw, ?_, ?_, hrs'T⟩
        · -- Row lengths: every row in (rowInsert y rs).1 has length ≤ r'.length
          cases rs with
          | nil =>
            intro s hs
            simp only [rowInsert, List.mem_singleton] at hs
            subst hs; simp; omega
          | cons s rest =>
            have hshape := rowInsert_shape y (s :: rest)
            intro u hu
            have hu_len : u.length ∈ (rowInsert y (s :: rest)).1.map List.length :=
              List.mem_map_of_mem hu
            rw [hshape] at hu_len
            cases hidx : (rowInsert y (s :: rest)).2 with
            | zero =>
              rw [hidx] at hu_len
              simp only [List.map_cons, incAt, List.mem_cons] at hu_len
              rcases hu_len with heq | hmem
              · -- Row 0 of rs grew by 1: bumpRow y s returned none
                rw [heq, hlen]
                have hnone : (bumpRow y s).2 = none := by
                  simp only [rowInsert] at hidx
                  cases hbs : bumpRow y s with
                  | mk s' opt' =>
                    cases opt' with
                    | none => rfl
                    | some z => simp [hbs] at hidx
                have hall := (bumpRow_none_iff y s).mp hnone
                by_contra hlt_len
                have hj₀s : j₀ < s.length := by omega
                have hcol_j₀ := hcol0 (Nat.zero_lt_succ _) j₀ hj₀ hj₀s
                simp only [List.getElem_cons_zero, hry] at hcol_j₀
                have hsy := hall (s[j₀]'hj₀s) (List.getElem_mem hj₀s)
                omega
              · rcases List.mem_map.mp hmem with ⟨v, hv, hvlen⟩
                rw [← hvlen, hlen]; exact hlen_ge v (List.mem_cons_of_mem s hv)
            | succ idx' =>
              -- Row 0 of rs did NOT grow; every later row has length ≤ s.length ≤ r.length
              have hpw_rs' := hrs'T.1.1
              have hhead_len : ((rowInsert y (s :: rest)).1[0]'(by
                rw [← List.length_map, hshape, hidx]; simp [incAt])).length = s.length := by
                have := rowInsert_head_eq y s rest
                rcases this with ⟨_, heq⟩
                rw [heq]
                have hsome : ∃ z, (bumpRow y s).2 = some z := by
                  simp only [rowInsert] at hidx
                  cases hbs : bumpRow y s with
                  | mk s' opt' =>
                    cases opt' with
                    | none => simp [hbs] at hidx
                    | some z => exact ⟨z, rfl⟩
                rcases hsome with ⟨z, hz⟩
                exact bumpRow_some_length y s z hz
              have hu_le_head : u.length ≤ s.length := by
                rcases List.getElem_of_mem hu with ⟨k, hk, rfl⟩
                cases k with
                | zero => exact le_of_eq hhead_len
                | succ k' =>
                  have hpw' := List.pairwise_iff_getElem.mp hpw_rs' 0 (k' + 1)
                    (by simp; omega) (by simp; omega) (Nat.zero_lt_succ k')
                  simp only [List.getElem_map] at hpw'
                  omega
              rw [hlen]
              exact le_trans hu_le_head (hlen_ge s List.mem_cons_self)
        · -- Column strictness between r' and (rowInsert y rs).1[0]
          intro hrs' j hj1 hj2
          cases rs with
          | nil =>
            simp only [rowInsert] at hj2 ⊢
            have hj0 : j = 0 := by simp at hj2; omega
            subst hj0
            simp only [List.getElem_cons_zero]
            by_cases h0 : 0 = j₀
            · subst h0; rw [hrx]; exact hylt
            · have h0lt : 0 < j₀ := Nat.pos_of_ne_zero (Ne.symm h0)
              have hr0 := hlt_prev 0 (by omega) h0lt
              have heq0 := hother 0 hj1 (by omega) h0
              rw [heq0]; exact lt_trans hr0 hylt
          | cons s rest =>
            obtain ⟨_, hhead⟩ := rowInsert_head_eq y s rest
            simp only [hhead] at hj2 ⊢
            cases hs2 : (bumpRow y s).2 with
            | none =>
                have hs' := bumpRow_none_fst y s hs2
                have hall := (bumpRow_none_iff y s).mp hs2
                simp only [hs'] at hj2 ⊢
                by_cases hjs : j < s.length
                · rw [List.getElem_append_left hjs]
                  exact lt_of_le_of_lt (hle j hj1 (by omega)) (hcol0 (Nat.zero_lt_succ _) j (by omega) hjs)
                · have hjeq : j = s.length := by simp at hj2; omega
                  subst hjeq
                  simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
                  have hslen_le_j₀ : s.length ≤ j₀ := by
                    by_contra hlt_s
                    have hj₀s : j₀ < s.length := Nat.lt_of_not_le hlt_s
                    have hcol_j₀ := hcol0 (Nat.zero_lt_succ _) j₀ hj₀ hj₀s
                    simp only [List.getElem_cons_zero, hry] at hcol_j₀
                    have hsy := hall (s[j₀]'hj₀s) (List.getElem_mem hj₀s)
                    omega
                  by_cases hjeq0 : s.length = j₀
                  · subst hjeq0; rw [hrx]; exact hylt
                  · have hslt : s.length < j₀ := lt_of_le_of_ne hslen_le_j₀ hjeq0
                    rw [hother s.length hj1 (by omega) hjeq0]
                    exact lt_trans (hlt_prev s.length (by omega) hslt) hylt
            | some z =>
                have hspw : s.Pairwise (· < ·) := hrsT.2.1 s List.mem_cons_self
                have hy_not_s : y ∉ s := fun h => hy_not_rs (List.mem_append_left _ h)
                obtain ⟨j₁, hj₁, hj₁', hsz, hsy, hsother, hslt_prev⟩ :=
                  bumpRow_some_pos y s z hspw hy_not_s hs2
                by_cases hjj₁ : j = j₁
                · subst j
                  rw [hsy]
                  have hj₁_le_j₀ : j₁ ≤ j₀ := by
                    by_contra hgt
                    have hj₀_lt : j₀ < j₁ := Nat.lt_of_not_le hgt
                    have hcol_j₀ := hcol0 (Nat.zero_lt_succ _) j₀ hj₀ (lt_trans hj₀_lt hj₁)
                    simp only [List.getElem_cons_zero, hry] at hcol_j₀
                    have hsj₀ := hslt_prev j₀ (lt_trans hj₀_lt hj₁) hj₀_lt
                    omega
                  by_cases heq01 : j₁ = j₀
                  · subst heq01; rw [hrx]; exact hylt
                  · have hlt01 : j₁ < j₀ := lt_of_le_of_ne hj₁_le_j₀ heq01
                    rw [hother j₁ hj1 (by omega) heq01]
                    exact lt_trans (hlt_prev j₁ (by omega) hlt01) hylt
                · have hslen := bumpRow_some_length y s z hs2
                  rw [hsother j hj2 (by omega) hjj₁]
                  exact lt_of_le_of_lt (hle j hj1 (by omega))
                    (hcol0 (Nat.zero_lt_succ _) j (by omega) (by simp only [List.getElem_cons_zero]; omega))
        · -- Disjointness of r' and (rowInsert y rs).1.flatten
          intro a har' hars'
          have hars_mem : a ∈ y :: rs.flatten := (rowInsert_perm y rs).subset hars'
          have har_mem : a ∈ x :: r := hbp.subset (List.mem_cons_of_mem y har')
          rcases List.mem_cons.mp hars_mem with hay | hars
          · have hnod_xr : (x :: r).Nodup := List.nodup_cons.mpr ⟨hx.1, hrpw.imp (fun {u v} h => ne_of_lt h)⟩
            have hnod_yr' : (y :: r').Nodup := hbp.nodup_iff.mpr hnod_xr
            exact (List.nodup_cons.mp hnod_yr').1 (hay ▸ har')
          · rcases List.mem_cons.mp har_mem with rfl | har
            · exact hx.2 hars
            · exact hdisj a har hars

private lemma rowDelete_rowInsert (x : ℕ) (T : List (List ℕ))
    (hT : IsTableau T) (hx : x ∉ T.flatten) :
    rowDelete (rowInsert x T).2 (rowInsert x T).1 = (T, x) := by
  induction T generalizing x with
  | nil => simp [rowInsert, rowDelete]
  | cons r rs ih =>
    rw [isTableau_cons_iff] at hT
    obtain ⟨hrpos, _, hrpw, _, hdisj, hrsT⟩ := hT
    simp only [List.flatten_cons, List.mem_append, not_or] at hx
    simp only [rowInsert]
    cases hb : bumpRow x r with
    | mk r' opt =>
      cases opt with
      | none =>
        have h1 : (bumpRow x r).1 = r' := by rw [hb]
        have h2 : (bumpRow x r).2 = none := by rw [hb]
        have hr' := bumpRow_none_fst x r h2
        rw [h1] at hr'
        subst hr'
        simp only [rowDelete, List.reverse_append, List.reverse_singleton, List.singleton_append]
        have hrev_ne : r.reverse.isEmpty = false := by
          cases hrev : r.reverse with
          | nil =>
            have : r.length = 0 := by simpa [List.length_reverse] using congrArg List.length hrev
            omega
          | cons _ _ => rfl
        simp [hrev_ne]
      | some y =>
        have h1 : (bumpRow x r).1 = r' := by rw [hb]
        have h2 : (bumpRow x r).2 = some y := by rw [hb]
        have hymem := bumpRow_some_mem x r y h2
        have ih' := ih y hrsT (hdisj y hymem)
        simp only [rowDelete, ih']
        have hunb := unbumpRow_bumpRow x r y hrpw h2
        rw [h1] at hunb
        simp [hunb]

private lemma rowDelete_props (idx : ℕ) (T : List (List ℕ))
    (hT : IsTableau T) (hc : IsCorner idx (T.map List.length)) :
    (rowDelete idx T).1.map List.length = decAt idx (T.map List.length) ∧
    ((rowDelete idx T).2 :: (rowDelete idx T).1.flatten).Perm T.flatten ∧
    IsTableau (rowDelete idx T).1 ∧
    rowInsert (rowDelete idx T).2 (rowDelete idx T).1 = (T, idx) ∧
    (∃ (j₁ : ℕ) (hj₁ : j₁ < (T[0]'(by rcases hc with ⟨h, _⟩; simp at h; omega)).length),
      (T[0]'(by rcases hc with ⟨h, _⟩; simp at h; omega))[j₁]'hj₁ = (rowDelete idx T).2 ∧
      (∀ (hrs' : 0 < (rowDelete idx T).1.length) (j : ℕ)
        (hj : j < ((rowDelete idx T).1[0]'hrs').length)
        (hj0 : j < (T[0]'(by rcases hc with ⟨h, _⟩; simp at h; omega)).length),
        (T[0]'(by rcases hc with ⟨h, _⟩; simp at h; omega))[j]'hj0 ≤ ((rowDelete idx T).1[0]'hrs')[j]'hj) ∧
      (∀ (hrs' : 0 < (rowDelete idx T).1.length)
        (hj₁' : j₁ < ((rowDelete idx T).1[0]'hrs').length),
        (rowDelete idx T).2 < ((rowDelete idx T).1[0]'hrs')[j₁]'hj₁')) := by
  induction T generalizing idx with
  | nil =>
    rcases hc with ⟨h, _⟩; simp at h
  | cons r rs ih =>
    rw [isTableau_cons_iff] at hT
    obtain ⟨hrpos, hlen_ge, hrpw, hcol0, hdisj, hrsT⟩ := hT
    cases idx with
    | zero =>
      rcases hc with ⟨_, hc2⟩
      cases hrev : r.reverse with
      | nil =>
        have : r.length = 0 := by simpa [List.length_reverse] using congrArg List.length hrev
        omega
      | cons y rrev =>
        have hr_eq : r = rrev.reverse ++ [y] := by
          have := congrArg List.reverse hrev
          simpa using this
        have hr_len : r.length = rrev.length + 1 := by
          rw [hr_eq]; simp
        have hrrev_pw : rrev.reverse.Pairwise (· < ·) := by
          rw [hr_eq, List.pairwise_append] at hrpw
          exact hrpw.1
        have hlt_y : ∀ a ∈ rrev.reverse, a < y := by
          rw [hr_eq, List.pairwise_append] at hrpw
          intro a ha; exact hrpw.2.2 a ha y (List.mem_singleton.mpr rfl)
        have hb_none : bumpRow y rrev.reverse = (r, none) := by
          have h2 : (bumpRow y rrev.reverse).2 = none :=
            (bumpRow_none_iff y rrev.reverse).mpr (fun a ha => le_of_lt (hlt_y a ha))
          have h1 := bumpRow_none_fst y rrev.reverse h2
          exact Prod.ext (h1.trans hr_eq.symm) h2
        by_cases hemp : rrev.isEmpty
        · have hrrev_nil : rrev = [] := List.isEmpty_iff.mp hemp
          subst hrrev_nil
          simp only [List.reverse_nil, List.nil_append] at hr_eq
          have hrs_nil : rs = [] := by
            cases rs with
            | nil => rfl
            | cons s rest =>
              have hlt := hc2 (by simp)
              simp only [List.map_cons, List.getElem_cons_succ, List.getElem_cons_zero, hr_eq,
                List.length_singleton] at hlt
              have hspos : 0 < s.length := hrsT.1.2 s.length (by simp)
              omega
          subst hrs_nil
          simp only [rowDelete, hrev, List.isEmpty_nil, ↓reduceIte]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · simp [decAt, hr_eq]
          · simp [hr_eq]
          · exact hrsT
          · simp [rowInsert, hr_eq]
          · refine ⟨0, by simp [hr_eq], by simp [hr_eq], ?_, ?_⟩
            · intro hrs'; simp at hrs'
            · intro hrs'; simp at hrs'
        · have hemp_f : rrev.isEmpty = false := by
            cases h : rrev.isEmpty <;> simp_all
          have hrrev_pos : 0 < rrev.length := by
            cases rrev with
            | nil => simp at hemp_f
            | cons _ _ => exact Nat.zero_lt_succ _
          simp only [rowDelete, hrev, hemp_f, Bool.false_eq_true, ↓reduceIte]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · simp only [List.map_cons, decAt, hr_len]
            have hnotle : ¬ (rrev.length + 1 ≤ 1) := by omega
            simp [hnotle]
          · simp only [List.flatten_cons]
            rw [hr_eq]
            exact (List.Perm.cons y (List.Perm.refl _)).trans
              (List.Perm.append_right rs.flatten (List.perm_append_comm (l₁ := [y]) (l₂ := rrev.reverse)))
          · rw [isTableau_cons_iff]
            refine ⟨by simp; omega, ?_, hrrev_pw, ?_, ?_, hrsT⟩
            · intro s hs
              cases rs with
              | nil => simp at hs
              | cons s0 rest =>
                have hlt := hc2 (by simp)
                simp only [List.map_cons, List.getElem_cons_succ, List.getElem_cons_zero, hr_len] at hlt
                have hs_le_s0 : s.length ≤ s0.length := by
                  rcases List.mem_cons.mp hs with rfl | hrest
                  · exact le_rfl
                  · have hpw_rs := hrsT.1.1
                    simp only [List.map_cons, List.pairwise_cons] at hpw_rs
                    exact hpw_rs.1 s.length (List.mem_map_of_mem hrest)
                simp; omega
            · intro hrs j hj1 hj2
              have hjr : j < r.length := by rw [hr_eq]; simp at hj1 ⊢; omega
              have hcol_j := hcol0 hrs j hjr hj2
              have heq_j : r[j]'hjr = rrev.reverse[j]'hj1 := by
                simp only [hr_eq]
                exact List.getElem_append_left (by simpa using hj1)
              rwa [← heq_j]
            · intro a ha
              exact hdisj a (by rw [hr_eq]; exact List.mem_append_left _ ha)
          · simp only [rowInsert, hb_none]
          · refine ⟨rrev.length, by simp only [List.getElem_cons_zero, hr_len]; omega, ?_, ?_, ?_⟩
            · simp only [hr_eq]
              simp
            · intro _ j hj hj0
              simp only [List.getElem_cons_zero] at hj ⊢
              simp only [hr_eq]
              rw [List.getElem_append_left (by simpa using hj)]
            · intro _ hj1'
              simp only [List.getElem_cons_zero, List.length_reverse] at hj1'
              omega
    | succ idx' =>
      have hc' : IsCorner idx' (rs.map List.length) := by
        rcases hc with ⟨h1, h2⟩
        simp only [List.map_cons, List.length_cons] at h1 h2
        refine ⟨Nat.lt_of_succ_lt_succ h1, fun h3 => ?_⟩
        exact h2 (Nat.succ_lt_succ h3)
      obtain ⟨hsh_rs, hperm_rs, hrs'T, hins_rs, ⟨j₁, hj₁, hget_j₁, hge_rs, hgt_j₁⟩⟩ := ih idx' hrsT hc'
      simp only [rowDelete]
      let rs' := (rowDelete idx' rs).1
      let y := (rowDelete idx' rs).2

      have hrs_pos : 0 < rs.length := by rcases hc' with ⟨h, _⟩; simp at h; omega
      have hr_ne : r ≠ [] := List.ne_nil_of_length_pos hrpos
      have hj₁_r : j₁ < r.length := lt_of_lt_of_le hj₁ (hlen_ge _ (List.getElem_mem hrs_pos))
      have hrj₁_lt_y : r[j₁]'hj₁_r < y := by
        dsimp only [y]; rw [← hget_j₁]; exact hcol0 hrs_pos j₁ hj₁_r hj₁
      have hr0_lt_y : r[0]'(List.length_pos_iff.mpr hr_ne) < y := by
        by_cases hj₁0 : j₁ = 0
        · subst hj₁0; exact hrj₁_lt_y
        · exact lt_trans (List.pairwise_iff_getElem.mp hrpw 0 j₁ hrpos hj₁_r (Nat.pos_of_ne_zero hj₁0)) hrj₁_lt_y
      have hy_mem_rs : y ∈ rs.flatten := hperm_rs.subset List.mem_cons_self
      have hy_not_r : y ∉ r := fun hyr => hdisj y hyr hy_mem_rs
      have hunb_len := unbumpRow_length y r hr_ne
      have hunb_lt := unbumpRow_lt y r hr_ne hr0_lt_y
      have hunb_perm := unbumpRow_perm y r hr_ne
      have hunb_pw := unbumpRow_pairwise y r hrpw hr_ne hy_not_r hr0_lt_y
      have hunb_ge := unbumpRow_ge y r hr_ne hr0_lt_y
      obtain ⟨j₀, hj₀, hj₀', hrx, hry, hother, hgt_after⟩ :=
        unbumpRow_pos y r hrpw hr_ne hy_not_r hr0_lt_y
      have hbu := bumpRow_unbumpRow y r hrpw hr_ne hy_not_r hr0_lt_y
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.map_cons, decAt]; rw [hunb_len, hsh_rs]
      · simp only [List.flatten_cons]
        exact (List.Perm.append_right rs'.flatten hunb_perm).trans <|
          (List.Perm.cons y List.perm_append_comm).trans <|
          (List.Perm.append_right r hperm_rs).trans List.perm_append_comm
      · rw [isTableau_cons_iff]
        refine ⟨by change 0 < (unbumpRow y r).1.length; omega, ?_, hunb_pw, ?_, ?_, hrs'T⟩
        · intro s hs
          have hs_len : s.length ∈ rs'.map List.length := List.mem_map_of_mem hs
          rw [hsh_rs] at hs_len
          -- Every element of decAt idx' (rs.map List.length) is ≤ some element of rs.map List.length
          have hdec_le : ∀ (k : ℕ) (l : List ℕ) (m : ℕ), m ∈ decAt k l → ∃ m' ∈ l, m ≤ m' := by
            intro k l
            induction l generalizing k with
            | nil => intro m hm; simp [decAt] at hm
            | cons a as ihl =>
              cases k with
              | zero =>
                intro m hm
                simp only [decAt] at hm
                split_ifs at hm with ha
                · exact ⟨m, List.mem_cons_of_mem a hm, le_rfl⟩
                · rcases List.mem_cons.mp hm with rfl | hmas
                  · exact ⟨_, List.mem_cons_self, Nat.sub_le _ 1⟩
                  · exact ⟨m, List.mem_cons_of_mem a hmas, le_rfl⟩
              | succ k' =>
                intro m hm
                simp only [decAt, List.mem_cons] at hm
                rcases hm with rfl | hmas
                · exact ⟨_, List.mem_cons_self, le_rfl⟩
                · obtain ⟨m', hm', hle'⟩ := ihl k' m hmas
                  exact ⟨m', List.mem_cons_of_mem a hm', hle'⟩
          obtain ⟨m', hm', hle'⟩ := hdec_le idx' (rs.map List.length) s.length hs_len
          rcases List.mem_map.mp hm' with ⟨v, hv, rfl⟩
          rw [hunb_len]
          exact le_trans hle' (hlen_ge v hv)
        · -- Column strictness between (unbumpRow y r).1 and rs'[0]
          intro hrs' j hj1 hj2
          have hj_rs0 : j < (rs[0]'hrs_pos).length := by
            -- rs'[0].length ≤ rs[0].length
            have h0_le : (rs'[0]'hrs').length ≤ (rs[0]'hrs_pos).length := by
              have hmem0 : (rs'[0]'hrs').length ∈ decAt idx' (rs.map List.length) := by
                rw [← hsh_rs]; exact List.mem_map_of_mem (List.getElem_mem hrs')
              have hdec_le : ∀ (k : ℕ) (l : List ℕ) (m : ℕ), m ∈ decAt k l → ∃ m' ∈ l, m ≤ m' := by
                intro k l
                induction l generalizing k with
                | nil => intro m hm; simp [decAt] at hm
                | cons a as ihl =>
                  cases k with
                  | zero =>
                    intro m hm
                    simp only [decAt] at hm
                    split_ifs at hm with ha
                    · exact ⟨m, List.mem_cons_of_mem a hm, le_rfl⟩
                    · rcases List.mem_cons.mp hm with rfl | hmas
                      · exact ⟨_, List.mem_cons_self, Nat.sub_le _ 1⟩
                      · exact ⟨m, List.mem_cons_of_mem a hmas, le_rfl⟩
                  | succ k' =>
                    intro m hm
                    simp only [decAt, List.mem_cons] at hm
                    rcases hm with rfl | hmas
                    · exact ⟨_, List.mem_cons_self, le_rfl⟩
                    · obtain ⟨m', hm', hle'⟩ := ihl k' m hmas
                      exact ⟨m', List.mem_cons_of_mem a hm', hle'⟩
              obtain ⟨m', hm', hle'⟩ := hdec_le idx' (rs.map List.length) _ hmem0
              cases rs with
              | nil => simp at hrs_pos
              | cons s0 rest =>
                simp only [List.map_cons, List.mem_cons] at hm'
                rcases hm' with rfl | hrest
                · exact hle'
                · have hpw_rs := hrsT.1.1
                  simp only [List.map_cons, List.pairwise_cons] at hpw_rs
                  exact le_trans hle' (hpw_rs.1 m' hrest)
            exact lt_of_lt_of_le hj2 h0_le
          by_cases hjj₀ : j = j₀
          · subst j
            rw [hry]
            have hj₁_le_j₀ : j₁ ≤ j₀ := by
              by_contra hgt
              have hj₀_lt : j₀ < j₁ := Nat.lt_of_not_le hgt
              have hy_lt_rj₁ := hgt_after j₁ hj₁_r hj₀_lt
              omega
            by_cases heq01 : j₁ = j₀
            · subst heq01; exact hgt_j₁ hrs' hj2
            · have hlt01 : j₁ < j₀ := lt_of_le_of_ne hj₁_le_j₀ heq01
              have hrs_pw : (rs[0]'hrs_pos).Pairwise (· < ·) := hrsT.2.1 _ (List.getElem_mem hrs_pos)
              have hlt_rs0 := List.pairwise_iff_getElem.mp hrs_pw j₁ j₀ hj₁ hj_rs0 hlt01
              rw [hget_j₁] at hlt_rs0
              exact lt_of_lt_of_le hlt_rs0 (hge_rs hrs' j₀ hj2 hj_rs0)
          · have hjr : j < r.length := by change j < (unbumpRow y r).1.length at hj1; omega
            rw [hother j hjr hj1 hjj₀]
            exact lt_of_lt_of_le (hcol0 hrs_pos j hjr hj_rs0) (hge_rs hrs' j hj2 hj_rs0)
        · -- Disjointness of (unbumpRow y r).1 and rs'.flatten
          intro a ha hars'
          have ha_r : a ∈ y :: r := hunb_perm.subset (List.mem_cons_of_mem _ ha)
          have hnod_rs : (y :: rs'.flatten).Nodup := hperm_rs.nodup_iff.mpr hrsT.2.2.2
          rcases List.mem_cons.mp ha_r with rfl | har
          · exact (List.nodup_cons.mp hnod_rs).1 hars'
          · exact hdisj a har (hperm_rs.subset (List.mem_cons_of_mem y hars'))
      · -- rowInsert (unbumpRow y r).2 ((unbumpRow y r).1 :: rs') = (r :: rs, idx' + 1)
        unfold rowInsert; rw [hbu]; dsimp only [y]; rw [hins_rs]
      · -- Head row properties for induction
        refine ⟨j₀, hj₀, hrx, ?_, ?_⟩
        · intro _ j hj hj0
          simp only [List.getElem_cons_zero] at hj ⊢
          exact hunb_ge j hj0 hj
        · intro _ hj₀''
          simp only [List.getElem_cons_zero] at hj₀'' ⊢
          rw [hry]; exact hunb_lt

/-! ### Section 3: Recording tableau operations and Type A RSK bijection -/

private lemma appendAtRow_shape (idx k : ℕ) (Q : List (List ℕ)) (hidx : idx ≤ Q.length) :
    (appendAtRow idx k Q).map List.length = incAt idx (Q.map List.length) := by
  induction Q generalizing idx with
  | nil =>
    have h0 : idx = 0 := by simp at hidx; omega
    subst h0; simp [appendAtRow, incAt]
  | cons r rs ih =>
    cases idx with
    | zero => simp [appendAtRow, incAt]
    | succ idx' =>
      simp only [appendAtRow, incAt, List.map_cons]
      rw [ih idx' (Nat.le_of_succ_le_succ hidx)]

private lemma appendAtRow_perm (idx k : ℕ) (Q : List (List ℕ)) (hidx : idx ≤ Q.length) :
    (appendAtRow idx k Q).flatten.Perm (k :: Q.flatten) := by
  induction Q generalizing idx with
  | nil =>
    have h0 : idx = 0 := by simp at hidx; omega
    subst h0; simp [appendAtRow]
  | cons r rs ih =>
    cases idx with
    | zero =>
      simp only [appendAtRow, List.flatten_cons, List.append_assoc]
      exact (List.perm_append_comm (l₁ := r) (l₂ := k :: rs.flatten)).trans
        (List.Perm.cons k List.perm_append_comm)
    | succ idx' =>
      simp only [appendAtRow, List.flatten_cons]
      have ih' := ih idx' (Nat.le_of_succ_le_succ hidx)
      exact (List.Perm.append_left r ih').trans <|
        (List.perm_append_comm (l₁ := r) (l₂ := k :: rs.flatten)).trans
          (List.Perm.cons k List.perm_append_comm)

private lemma incAt_sum (idx : ℕ) (sh : List ℕ) (hidx : idx ≤ sh.length) :
    (incAt idx sh).sum = sh.sum + 1 := by
  induction sh generalizing idx with
  | nil =>
    have h0 : idx = 0 := by simp at hidx; omega
    subst h0; simp [incAt]
  | cons a as ih =>
    cases idx with
    | zero => simp [incAt]; omega
    | succ idx' =>
      simp only [incAt, List.sum_cons, ih idx' (Nat.le_of_succ_le_succ hidx)]
      omega

private lemma decAt_sum (idx : ℕ) (sh : List ℕ) (hsh : IsYoungShape sh) (hidx : idx < sh.length) :
    (decAt idx sh).sum + 1 = sh.sum := by
  induction sh generalizing idx with
  | nil => simp at hidx
  | cons a as ih =>
    have hapos : 0 < a := hsh.2 a List.mem_cons_self
    cases idx with
    | zero =>
      simp only [decAt, List.sum_cons]
      split_ifs with ha
      · omega
      · simp only [List.sum_cons]; omega
    | succ idx' =>
      have has : IsYoungShape as := ⟨(List.pairwise_cons.mp hsh.1).2, fun r hr => hsh.2 r (List.mem_cons_of_mem a hr)⟩
      simp only [decAt, List.sum_cons]
      have := ih idx' has (Nat.lt_of_succ_lt_succ hidx)
      omega

private lemma appendAtRow_isSYTOn (idx m : ℕ) (Q : List (List ℕ))
    (hQsh : IsYoungShape (Q.map List.length))
    (hQ : IsSYTOn (Finset.range m) (Q.map List.length) Q)
    (hidx : idx ≤ Q.length)
    (_hsh : IsYoungShape (incAt idx (Q.map List.length))) :
    IsSYTOn (Finset.range (m + 1)) (incAt idx (Q.map List.length)) (appendAtRow idx m Q) := by
  have hQ_lt : ∀ x ∈ Q.flatten, x < m := fun x hx => Finset.mem_range.mp ((hQ.2.2.2.2 x).mp hx)
  have hQ_not_m : m ∉ Q.flatten := fun hm => Nat.lt_irrefl m (hQ_lt m hm)
  have hperm := appendAtRow_perm idx m Q hidx
  have hshape := appendAtRow_shape idx m Q hidx
  refine ⟨hshape, ?_, ?_, ?_, ?_⟩
  · -- Rows strictly increasing
    have hrows : ∀ (idx : ℕ) (Q : List (List ℕ)),
        (∀ r ∈ Q, r.Pairwise (· < ·)) → (∀ x ∈ Q.flatten, x < m) → idx ≤ Q.length →
        ∀ r ∈ appendAtRow idx m Q, r.Pairwise (· < ·) := by
      intro idx Q
      induction Q generalizing idx with
      | nil =>
        intro _ _ hle r hr
        have h0 : idx = 0 := by simp at hle; omega
        subst h0; simp only [appendAtRow, List.mem_singleton] at hr; subst hr; simp
      | cons s rest ih =>
        intro hrpw hlt hle r hr
        cases idx with
        | zero =>
          simp only [appendAtRow, List.mem_cons] at hr
          rcases hr with hreq | hrest
          · rw [hreq, List.pairwise_append]
            refine ⟨hrpw s List.mem_cons_self, by simp, ?_⟩
            intro a ha b hb
            simp only [List.mem_singleton] at hb; subst hb
            exact hlt a (List.mem_append_left _ ha)
          · exact hrpw r (List.mem_cons_of_mem s hrest)
        | succ idx' =>
          simp only [appendAtRow, List.mem_cons] at hr
          rcases hr with hreq | hrest
          · rw [hreq]; exact hrpw s List.mem_cons_self
          · exact ih idx' (fun u hu => hrpw u (List.mem_cons_of_mem s hu))
              (fun x hx => hlt x (List.mem_append_right _ hx)) (Nat.le_of_succ_le_succ hle) r hrest
    exact hrows idx Q hQ.2.1 hQ_lt hidx
  · -- Columns strictly increasing
    have hcols : ∀ (idx : ℕ) (Q : List (List ℕ)),
        (Q.map List.length).Pairwise (· ≥ ·) →
        (∀ (i j : ℕ) (h1 : i < Q.length) (h2 : i + 1 < Q.length)
          (hj1 : j < (Q[i]'h1).length) (hj2 : j < (Q[i + 1]'h2).length),
          (Q[i]'h1)[j]'hj1 < (Q[i + 1]'h2)[j]'hj2) →
        (∀ x ∈ Q.flatten, x < m) → idx ≤ Q.length →
        ∀ (i j : ℕ) (h1 : i < (appendAtRow idx m Q).length)
          (h2 : i + 1 < (appendAtRow idx m Q).length)
          (hj1 : j < ((appendAtRow idx m Q)[i]'h1).length)
          (hj2 : j < ((appendAtRow idx m Q)[i + 1]'h2).length),
          ((appendAtRow idx m Q)[i]'h1)[j]'hj1 < ((appendAtRow idx m Q)[i + 1]'h2)[j]'hj2 := by
      intro idx Q
      induction Q generalizing idx with
      | nil =>
        intro _ _ _ hle i j h1 h2
        have h0 : idx = 0 := by simp at hle; omega
        subst h0; simp [appendAtRow] at h2
      | cons s rest ih =>
        intro hlen_pw hcol hlt hle i j h1 h2 hj1 hj2
        cases idx with
        | zero =>
          simp only [appendAtRow] at h1 h2 hj1 hj2 ⊢
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hj1 hj2 ⊢
            have hjs : j < s.length := by
              simp only [List.map_cons, List.pairwise_cons] at hlen_pw
              have hle0 := hlen_pw.1 (rest[0]'(Nat.lt_of_succ_lt_succ h2)).length (List.mem_map_of_mem (List.getElem_mem _))
              omega
            rw [List.getElem_append_left hjs]
            exact hcol 0 j (Nat.zero_lt_succ _) (by simpa using h2) hjs hj2
          | succ i' =>
            exact hcol (i' + 1) j (by simpa using h1) (by simpa using h2) hj1 hj2
        | succ idx' =>
          simp only [appendAtRow] at h1 h2 hj1 hj2 ⊢
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hj1 hj2 ⊢
            cases rest with
            | nil =>
              have h0 : idx' = 0 := by simp at hle; omega
              subst h0
              simp only [appendAtRow, List.getElem_cons_zero] at hj2 ⊢
              have hj0 : j = 0 := by simp at hj2; omega
              subst hj0
              exact hlt (s[0]'hj1) (List.mem_append_left _ (List.getElem_mem hj1))
            | cons t rest' =>
              cases idx' with
              | zero =>
                simp only [appendAtRow, List.getElem_cons_zero] at hj2 ⊢
                by_cases hjt : j < t.length
                · rw [List.getElem_append_left hjt]
                  exact hcol 0 j (Nat.zero_lt_succ _) (Nat.succ_lt_succ (Nat.zero_lt_succ _)) hj1 hjt
                · have hjeq : j = t.length := by simp at hj2; omega
                  subst hjeq
                  simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
                  exact hlt (s[t.length]'hj1) (List.mem_append_left _ (List.getElem_mem hj1))
              | succ idx'' =>
                simp only [appendAtRow, List.getElem_cons_zero] at hj2 ⊢
                exact hcol 0 j (Nat.zero_lt_succ _) (Nat.succ_lt_succ (Nat.zero_lt_succ _)) hj1 hj2
          | succ i' =>
            exact ih idx' (List.pairwise_cons.mp (by simpa using hlen_pw)).2
              (fun a b ha1 ha2 hb1 hb2 => hcol (a + 1) b (Nat.succ_lt_succ ha1) (Nat.succ_lt_succ ha2) hb1 hb2)
              (fun x hx => hlt x (List.mem_append_right _ hx))
              (Nat.le_of_succ_le_succ hle)
              i' j (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2) hj1 hj2
    have hQpw : (Q.map List.length).Pairwise (· ≥ ·) := by
      -- Passed as hypothesis? Let's add hQsh : IsYoungShape (Q.map List.length) to appendAtRow_isSYTOn!
      exact hQsh.1
    exact hcols idx Q hQpw hQ.2.2.1 hQ_lt hidx
  · exact hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hQ_not_m, hQ.2.2.2.1⟩)
  · intro x
    rw [hperm.mem_iff, List.mem_cons, hQ.2.2.2.2 x, Finset.mem_range, Finset.mem_range]
    omega

private lemma findRowOf_appendAtRow (idx m : ℕ) (Q : List (List ℕ))
    (hm : m ∉ Q.flatten) (hidx : idx ≤ Q.length) :
    findRowOf m (appendAtRow idx m Q) = idx := by
  induction Q generalizing idx with
  | nil =>
    have h0 : idx = 0 := by simp at hidx; omega
    subst h0; simp [appendAtRow, findRowOf]
  | cons r rs ih =>
    simp only [List.flatten_cons, List.mem_append, not_or] at hm
    cases idx with
    | zero => simp [appendAtRow, findRowOf]
    | succ idx' =>
      simp only [appendAtRow, findRowOf, hm.1, ↓reduceIte]
      rw [ih idx' hm.2 (Nat.le_of_succ_le_succ hidx)]

private lemma removeAtRow_appendAtRow (idx m : ℕ) (Q : List (List ℕ))
    (hidx : idx ≤ Q.length) (hpos : ∀ r ∈ Q, 0 < r.length) :
    removeAtRow idx (appendAtRow idx m Q) = Q := by
  induction Q generalizing idx with
  | nil =>
    have h0 : idx = 0 := by simp at hidx; omega
    subst h0; simp [appendAtRow, removeAtRow]
  | cons r rs ih =>
    cases idx with
    | zero =>
      have hrpos : 0 < r.length := hpos r List.mem_cons_self
      simp only [appendAtRow, removeAtRow, List.length_append, List.length_singleton]
      have hnotle : ¬ (r.length + 1 ≤ 1) := by omega
      simp [hnotle, List.dropLast_append_of_ne_nil]
    | succ idx' =>
      simp only [appendAtRow, removeAtRow]
      rw [ih idx' (Nat.le_of_succ_le_succ hidx) (fun s hs => hpos s (List.mem_cons_of_mem r hs))]

private lemma findRowOf_props (m : ℕ) (Q : List (List ℕ))
    (hQsh : IsYoungShape (Q.map List.length))
    (hQ : IsSYTOn (Finset.range (m + 1)) (Q.map List.length) Q) :
    let idx := findRowOf m Q
    IsCorner idx (Q.map List.length) ∧
    (removeAtRow idx Q).map List.length = decAt idx (Q.map List.length) ∧
    IsSYTOn (Finset.range m) (decAt idx (Q.map List.length)) (removeAtRow idx Q) ∧
    appendAtRow idx m (removeAtRow idx Q) = Q := by
  have hm_mem : m ∈ Q.flatten := (hQ.2.2.2.2 m).mpr (Finset.mem_range.mpr (Nat.lt_succ_self m))
  have hQ_le : ∀ x ∈ Q.flatten, x ≤ m := fun x hx =>
    Nat.lt_succ_iff.mp (Finset.mem_range.mp ((hQ.2.2.2.2 x).mp hx))
  have hT : IsTableau Q := ⟨hQsh, hQ.2.1, hQ.2.2.1, hQ.2.2.2.1⟩
  -- Prove by induction on Q
  suffices hgen : ∀ (Q : List (List ℕ)), IsTableau Q → m ∈ Q.flatten → (∀ x ∈ Q.flatten, x ≤ m) →
      let idx := findRowOf m Q
      IsCorner idx (Q.map List.length) ∧
      (removeAtRow idx Q).map List.length = decAt idx (Q.map List.length) ∧
      (m :: (removeAtRow idx Q).flatten).Perm Q.flatten ∧
      IsTableau (removeAtRow idx Q) ∧
      appendAtRow idx m (removeAtRow idx Q) = Q by
    obtain ⟨hc, hsh, hperm, hT', happ⟩ := hgen Q hT hm_mem hQ_le
    refine ⟨hc, hsh, ⟨hsh, hT'.2.1, hT'.2.2.1, hT'.2.2.2, ?_⟩, happ⟩
    intro x
    have hnod : (m :: (removeAtRow (findRowOf m Q) Q).flatten).Nodup :=
      hperm.nodup_iff.mpr hQ.2.2.2.1
    have hm_not : m ∉ (removeAtRow (findRowOf m Q) Q).flatten := (List.nodup_cons.mp hnod).1
    constructor
    · intro hx
      have hxm : x ∈ Q.flatten := hperm.subset (List.mem_cons_of_mem m hx)
      have hle : x ≤ m := hQ_le x hxm
      have hne : x ≠ m := fun heq => hm_not (heq ▸ hx)
      exact Finset.mem_range.mpr (lt_of_le_of_ne hle hne)
    · intro hx
      have hlt : x < m := Finset.mem_range.mp hx
      have hxm : x ∈ m :: (removeAtRow (findRowOf m Q) Q).flatten :=
        hperm.symm.subset ((hQ.2.2.2.2 x).mpr (Finset.mem_range.mpr (Nat.lt_succ_of_lt hlt)))
      rcases List.mem_cons.mp hxm with hxm' | hx'
      · exact absurd (hxm' ▸ hlt) (Nat.lt_irrefl m)
      · exact hx'
  intro Q hQT hmem hle
  induction Q with
  | nil => simp at hmem
  | cons r rs ih =>
    rw [isTableau_cons_iff] at hQT
    obtain ⟨hrpos, hlen_ge, hrpw, hcol0, hdisj, hrsT⟩ := hQT
    simp only [List.flatten_cons, List.mem_append] at hmem
    by_cases hmr : m ∈ r
    · -- m is in row 0: since r is strictly increasing and all elements ≤ m, m is the last element of r
      have hr_ne : r ≠ [] := List.ne_nil_of_length_pos hrpos
      have hlast_eq : r.getLast hr_ne = m := by
        have hmem_last : r.getLast hr_ne ∈ r := List.getLast_mem hr_ne
        have hle_last : r.getLast hr_ne ≤ m := hle _ (List.mem_append_left _ hmem_last)
        rcases List.getElem_of_mem hmr with ⟨j, hj, hget⟩
        by_cases hjeq : j = r.length - 1
        · rw [List.getLast_eq_getElem]; rw [← hget]; congr 1; omega
        · have hjlt : j < r.length - 1 := by omega
          have hlt_last := List.pairwise_iff_getElem.mp hrpw j (r.length - 1) hj (by omega) hjlt
          rw [hget, ← List.getLast_eq_getElem hr_ne] at hlt_last
          omega
      have hr_eq : r = r.dropLast ++ [m] := by
        rw [← hlast_eq]
        exact (List.dropLast_append_getLast hr_ne).symm
      have hc0 : IsCorner 0 ((r :: rs).map List.length) := by
        refine ⟨Nat.zero_lt_succ _, fun h2 => ?_⟩
        simp only [List.map_cons, List.getElem_cons_succ, List.getElem_cons_zero]
        have hrs_pos : 0 < rs.length := by simpa using h2
        by_contra hge
        simp only [List.getElem_map] at hge
        have hlt_rs0 : r.length - 1 < (rs[0]'hrs_pos).length := by omega
        have hcol_last := hcol0 hrs_pos (r.length - 1) (by omega) hlt_rs0
        have hr_last : r[r.length - 1]'(by omega) = m := by
          rw [← List.getLast_eq_getElem hr_ne, hlast_eq]
        rw [hr_last] at hcol_last
        have hle_rs0 := hle _ (List.mem_append_right _ (List.mem_flatten.mpr ⟨rs[0]'hrs_pos, List.getElem_mem hrs_pos, List.getElem_mem hlt_rs0⟩))
        omega
      simp only [findRowOf, hmr, ↓reduceIte, removeAtRow]
      by_cases hr1 : r.length ≤ 1
      · have hr_sing : r = [m] := by
          have hdl : r.dropLast = [] := List.eq_nil_of_length_eq_zero (by simp; omega)
          rw [hr_eq, hdl]; rfl
        have hrs_nil : rs = [] := by
          cases rs with
          | nil => rfl
          | cons s rest =>
            have hlt := hc0.2 (by simp)
            simp only [List.map_cons, List.getElem_cons_succ, List.getElem_cons_zero, hr_sing, List.length_singleton] at hlt
            have hspos : 0 < s.length := hrsT.1.2 s.length (by simp)
            omega
        subst hrs_nil
        simp only [hr1, ↓reduceIte, List.map_cons, List.map_nil, appendAtRow]
        exact ⟨hc0, by simp [decAt, hr1], by simp [hr_sing], hrsT, by simp [hr_sing]⟩
      · simp only [hr1, ↓reduceIte, List.map_cons, List.length_dropLast, appendAtRow]
        refine ⟨hc0, by simp [decAt, hr1], ?_, ?_, by rw [← hr_eq]⟩
        · simp only [List.flatten_cons]
          conv_rhs => rw [hr_eq]
          exact List.Perm.append_right rs.flatten (List.perm_append_comm (l₁ := [m]) (l₂ := r.dropLast))
        · rw [isTableau_cons_iff]
          refine ⟨by simp; omega, ?_, ?_, ?_, ?_, hrsT⟩
          · intro s hs
            cases rs with
            | nil => simp at hs
            | cons s0 rest =>
              have hlt := hc0.2 (by simp)
              simp only [List.map_cons, List.getElem_cons_succ, List.getElem_cons_zero] at hlt
              have hs_le_s0 : s.length ≤ s0.length := by
                rcases List.mem_cons.mp hs with rfl | hrest
                · exact le_rfl
                · have hpw_rs := hrsT.1.1
                  simp only [List.map_cons, List.pairwise_cons] at hpw_rs
                  exact hpw_rs.1 s.length (List.mem_map_of_mem hrest)
              simp; omega
          · rw [hr_eq, List.pairwise_append] at hrpw
            exact hrpw.1
          · intro hrs j hj1 hj2
            have hjr : j < r.length := by simp at hj1; omega
            have hcol_j := hcol0 hrs j hjr hj2
            rwa [List.getElem_dropLast]
          · intro a ha
            exact hdisj a (by rw [hr_eq]; exact List.mem_append_left _ ha)
    · -- m is in rs
      have hm_rs : m ∈ rs.flatten := hmem.resolve_left hmr
      obtain ⟨hc', hsh', hperm', hrs'T, happ'⟩ :=
        ih hrsT hm_rs (fun x hx => hle x (List.mem_append_right _ hx))
      simp only [findRowOf, hmr, ↓reduceIte, removeAtRow, appendAtRow]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rcases hc' with ⟨h1, h2⟩
        exact ⟨Nat.succ_lt_succ (by simpa using h1), fun h3 => h2 (Nat.lt_of_succ_lt_succ (by simpa using h3))⟩
      · simp only [List.map_cons, hsh', decAt]
      · simp only [List.flatten_cons]
        exact (List.perm_append_comm (l₁ := [m]) (l₂ := r ++ (removeAtRow (findRowOf m rs) rs).flatten)).trans <|
          (by
            have h1 : (r ++ (removeAtRow (findRowOf m rs) rs).flatten) ++ [m] =
                r ++ ((removeAtRow (findRowOf m rs) rs).flatten ++ [m]) := List.append_assoc _ _ _
            rw [h1]
            exact List.Perm.append_left r ((List.perm_append_comm (l₁ := _) (l₂ := [m])).trans hperm'))
      · rw [isTableau_cons_iff]
        refine ⟨hrpos, ?_, hrpw, ?_, ?_, hrs'T⟩
        · intro s hs
          have hs_len : s.length ∈ decAt (findRowOf m rs) (rs.map List.length) := by
            rw [← hsh']; exact List.mem_map_of_mem hs
          have hdec_le : ∀ (k : ℕ) (l : List ℕ) (u : ℕ), u ∈ decAt k l → ∃ u' ∈ l, u ≤ u' := by
            intro k l
            induction l generalizing k with
            | nil => intro u hu; simp [decAt] at hu
            | cons a as ihl =>
              cases k with
              | zero =>
                intro u hu
                simp only [decAt] at hu
                split_ifs at hu with ha
                · exact ⟨u, List.mem_cons_of_mem a hu, le_rfl⟩
                · rcases List.mem_cons.mp hu with rfl | huas
                  · exact ⟨_, List.mem_cons_self, Nat.sub_le _ 1⟩
                  · exact ⟨u, List.mem_cons_of_mem a huas, le_rfl⟩
              | succ k' =>
                intro u hu
                simp only [decAt, List.mem_cons] at hu
                rcases hu with rfl | huas
                · exact ⟨_, List.mem_cons_self, le_rfl⟩
                · obtain ⟨u', hu', hle'⟩ := ihl k' u huas
                  exact ⟨u', List.mem_cons_of_mem a hu', hle'⟩
          obtain ⟨u', hu', hle'⟩ := hdec_le _ _ _ hs_len
          rcases List.mem_map.mp hu' with ⟨v, hv, rfl⟩
          exact le_trans hle' (hlen_ge v hv)
        · intro hrs' j hj1 hj2
          cases rs with
          | nil => simp at hm_rs
          | cons s0 rest =>
            by_cases hms0 : m ∈ s0
            · simp only [findRowOf, hms0, ↓reduceIte, removeAtRow] at hrs' hj2 ⊢
              by_cases hs01 : s0.length ≤ 1
              · simp only [hs01, ↓reduceIte] at hrs' hj2 ⊢
                simp only [findRowOf, hms0, ↓reduceIte] at hc'
                have hlt := hc'.2 (by simp at hrs' ⊢; omega)
                simp only [List.map_cons, List.getElem_cons_succ, List.getElem_cons_zero, List.getElem_map] at hlt
                have hrest0 : 0 < (rest[0]'hrs').length :=
                  hrsT.1.2 _ (List.mem_map_of_mem (List.mem_cons_of_mem s0 (List.getElem_mem hrs')))
                omega
              · simp only [hs01, ↓reduceIte, List.getElem_cons_zero] at hj2 ⊢
                have hjs0 : j < s0.length := by simp at hj2; omega
                have hcol_j := hcol0 (Nat.zero_lt_succ _) j hj1 hjs0
                simp only [List.getElem_cons_zero] at hcol_j
                rwa [List.getElem_dropLast]
            · simp only [findRowOf, hms0, ↓reduceIte, removeAtRow, List.getElem_cons_zero] at hj2 ⊢
              exact hcol0 (Nat.zero_lt_succ _) j hj1 hj2
        · intro a har hars'
          exact hdisj a har (hperm'.subset (List.mem_cons_of_mem m hars'))
      · rw [happ']

/-! ### Section 3b: Type A RSK bijection (`wordStep`, `sytPairStep`, `rskWord`, `rskA`) -/

private abbrev WordOn (S : Finset ℕ) :=
  { w : List ℕ // w.Nodup ∧ ∀ x, x ∈ w ↔ x ∈ S }

private abbrev ShapeOf (n : ℕ) :=
  { sh : List ℕ // IsYoungShape sh ∧ sh.sum = n }

private abbrev SYTPairOn (n : ℕ) (S : Finset ℕ) :=
  Σ sh : ShapeOf n, { P : List (List ℕ) // IsSYTOn S sh.1 P } × SYT sh.1

private lemma isSYTOn_to_isTableau {S : Finset ℕ} {sh : List ℕ} {T : List (List ℕ)}
    (hsh : IsYoungShape sh) (hT : IsSYTOn S sh T) : IsTableau T :=
  ⟨hT.1.symm ▸ hsh, hT.2.1, hT.2.2.1, hT.2.2.2.1⟩

private noncomputable def wordStep (n : ℕ) (S : Finset ℕ) (hS : S.card = n + 1) :
    WordOn S ≃ Σ x : { x : ℕ // x ∈ S }, WordOn (S.erase x.1) where
  toFun w :=
    have hwlen : w.1.length = n + 1 := by
      have hto : w.1.toFinset = S := by ext a; simp [w.2.2 a]
      rw [← List.toFinset_card_of_nodup w.2.1, hto, hS]
    have hwne : w.1 ≠ [] := List.ne_nil_of_length_pos (by omega)
    let x := w.1.getLast hwne
    have hxS : x ∈ S := (w.2.2 x).mp (List.getLast_mem hwne)
    have hw_eq : w.1 = w.1.dropLast ++ [x] := (List.dropLast_append_getLast hwne).symm
    have hw'nod : w.1.dropLast.Nodup ∧ x ∉ w.1.dropLast := by
      have h1 : (w.1.dropLast ++ [x]).Nodup := hw_eq ▸ w.2.1
      rw [List.nodup_append] at h1
      exact ⟨h1.1, fun hxw => h1.2.2 x hxw x (List.mem_singleton.mpr rfl) rfl⟩
    ⟨⟨x, hxS⟩, ⟨w.1.dropLast, hw'nod.1, fun a => by
      rw [Finset.mem_erase, ← w.2.2 a]
      constructor
      · intro ha
        refine ⟨fun heq => hw'nod.2 (by have heq' : a = x := heq; rw [← heq']; exact ha), ?_⟩
        rw [hw_eq]; exact List.mem_append_left _ ha
      · rintro ⟨hne, ha⟩
        rw [hw_eq, List.mem_append, List.mem_singleton] at ha
        exact ha.resolve_right hne⟩⟩
  invFun p :=
    ⟨p.2.1 ++ [p.1.1], by
      rw [List.nodup_append]
      refine ⟨p.2.2.1, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
      simp only [List.mem_singleton] at hb
      exact (Finset.mem_erase.mp ((p.2.2.2 a).mp ha)).1 (heq.trans hb),
    fun a => by
      rw [List.mem_append, List.mem_singleton, p.2.2.2 a, Finset.mem_erase]
      constructor
      · rintro (⟨_, haS⟩ | rfl)
        · exact haS
        · exact p.1.2
      · intro haS
        by_cases hax : a = p.1.1
        · exact Or.inr hax
        · exact Or.inl ⟨hax, haS⟩⟩
  left_inv w := by
    apply Subtype.ext
    have hwlen : w.1.length = n + 1 := by
      have hto : w.1.toFinset = S := by ext a; simp [w.2.2 a]
      rw [← List.toFinset_card_of_nodup w.2.1, hto, hS]
    exact List.dropLast_append_getLast (List.ne_nil_of_length_pos (by omega))
  right_inv p := by
    rcases p with ⟨⟨x, hxS⟩, ⟨w', hw'nod, hw'mem⟩⟩
    have hlast : (w' ++ [x]).getLast (List.append_ne_nil_of_right_ne_nil w' (List.cons_ne_nil x [])) = x :=
      List.getLast_append_singleton w'
    have hdrop : (w' ++ [x]).dropLast = w' := by
      simp [List.dropLast_append_of_ne_nil]
    have hmk : ∀ {x1 : { a // a ∈ S }} {w1 : WordOn (S.erase x1.1)},
        x1.1 = x → w1.1 = w' →
        (⟨x1, w1⟩ : Σ a : { a // a ∈ S }, WordOn (S.erase a.1)) = ⟨⟨x, hxS⟩, ⟨w', hw'nod, hw'mem⟩⟩ := by
      rintro ⟨x1, hx1⟩ ⟨w1, hw1⟩ h1 h2
      dsimp only at h1 h2; subst h1; subst h2; rfl
    exact hmk hlast hdrop

private noncomputable def sytPairStep (n : ℕ) (S : Finset ℕ) :
    SYTPairOn (n + 1) S ≃ Σ x : { x : ℕ // x ∈ S }, SYTPairOn n (S.erase x.1) where
  toFun := fun ⟨⟨sh, hsh, hsum⟩, ⟨P, hP⟩, ⟨Q, hQ⟩⟩ =>
    have hQ_syt : IsSYTOn (Finset.range (n + 1)) (Q.map List.length) Q := by
      have h1 : Q.map List.length = sh := hQ.1
      have h2 : IsSYTOn (Finset.range sh.sum) sh Q := hQ
      rw [hsum] at h2
      rwa [h1]
    have hQsh : IsYoungShape (Q.map List.length) := hQ.1.symm ▸ hsh
    let idx := findRowOf n Q
    have hQprops := findRowOf_props n Q hQsh hQ_syt
    have hc_P : IsCorner idx (P.map List.length) := by rw [hP.1, ← hQ.1]; exact hQprops.1
    have hPprops := rowDelete_props idx P (isSYTOn_to_isTableau hsh hP) hc_P
    let P' := (rowDelete idx P).1
    let x := (rowDelete idx P).2
    let Q' := removeAtRow idx Q
    have hxS : x ∈ S := (hP.2.2.2.2 x).mp (hPprops.2.1.subset List.mem_cons_self)
    have hx_not_P' : x ∉ P'.flatten :=
      (List.nodup_cons.mp (hPprops.2.1.nodup_iff.mpr hP.2.2.2.1)).1
    have hsh'_eq : P'.map List.length = decAt idx sh := by rw [hPprops.1, hP.1]
    have hsum' : (decAt idx sh).sum = n := by
      have := decAt_sum idx sh hsh (by have := hc_P.1; rwa [hP.1] at this); omega
    have hsh'_ys : IsYoungShape (decAt idx sh) := hsh'_eq ▸ hPprops.2.2.1.1
    have hP'_syt : IsSYTOn (S.erase x) (decAt idx sh) P' := by
      refine ⟨hsh'_eq, hPprops.2.2.1.2.1, hPprops.2.2.1.2.2.1, hPprops.2.2.1.2.2.2, fun a => ?_⟩
      rw [Finset.mem_erase, ← hP.2.2.2.2 a, ← hPprops.2.1.mem_iff, List.mem_cons]
      constructor
      · intro ha; exact ⟨fun heq => hx_not_P' (heq ▸ ha), Or.inr ha⟩
      · rintro ⟨hne, rfl | ha⟩
        · exact absurd rfl hne
        · exact ha
    have hQ'_syt : IsSYTOn (Finset.range (decAt idx sh).sum) (decAt idx sh) Q' := by
      rw [hsum']
      have h1 : Q.map List.length = sh := hQ.1
      rw [← h1]
      exact hQprops.2.2.1
    ⟨⟨x, hxS⟩, ⟨⟨decAt idx sh, hsh'_ys, hsum'⟩, ⟨P', hP'_syt⟩, ⟨Q', hQ'_syt⟩⟩⟩
  invFun := fun ⟨⟨x, hxS⟩, ⟨sh', hsh', hsum'⟩, ⟨P', hP'⟩, ⟨Q', hQ'⟩⟩ =>
    have hP'T : IsTableau P' := isSYTOn_to_isTableau hsh' hP'
    have hx_not_P' : x ∉ P'.flatten := fun hxP =>
      (Finset.mem_erase.mp ((hP'.2.2.2.2 x).mp hxP)).1 rfl
    let ins := rowInsert x P'
    have hPT : IsTableau ins.1 := rowInsert_isTableau x P' hP'T hx_not_P'
    have hsh_eq : ins.1.map List.length = incAt ins.2 sh' := by
      rw [rowInsert_shape, hP'.1]
    have hidx_le : ins.2 ≤ Q'.length := by
      have hlen_eq : P'.length = Q'.length := by
        have h1 := congrArg List.length hP'.1
        have h2 := congrArg List.length hQ'.1
        simp only [List.length_map] at h1 h2; omega
      rw [← hlen_eq]; exact rowInsert_idx_le x P'
    have hsum_new : (ins.1.map List.length).sum = n + 1 := by
      have hQ1 : Q'.map List.length = sh' := hQ'.1
      rw [hsh_eq, incAt_sum ins.2 sh' (by rw [← hQ1, List.length_map]; exact hidx_le), hsum']
    have hP_syt : IsSYTOn S (ins.1.map List.length) ins.1 := by
      have hperm := rowInsert_perm x P'
      refine ⟨rfl, hPT.2.1, hPT.2.2.1, hPT.2.2.2, fun a => ?_⟩
      rw [hperm.mem_iff, List.mem_cons, hP'.2.2.2.2 a, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨_, haS⟩)
        · exact hxS
        · exact haS
      · intro haS
        by_cases hax : a = x
        · exact Or.inl hax
        · exact Or.inr ⟨hax, haS⟩
    have hQ_syt : IsSYTOn (Finset.range (ins.1.map List.length).sum) (ins.1.map List.length)
        (appendAtRow ins.2 n Q') := by
      rw [hsum_new, hsh_eq]
      have hQ1 : Q'.map List.length = sh' := hQ'.1
      rw [← hQ1]
      have hQ'_syt : IsSYTOn (Finset.range n) (Q'.map List.length) Q' := by
        have h2 : IsSYTOn (Finset.range sh'.sum) sh' Q' := hQ'
        rw [hsum'] at h2
        rwa [hQ1]
      exact appendAtRow_isSYTOn ins.2 n Q' (hQ1.symm ▸ hsh') hQ'_syt hidx_le (by
        rw [hQ1, ← hsh_eq]; exact hPT.1)
    ⟨⟨ins.1.map List.length, hPT.1, hsum_new⟩, ⟨ins.1, hP_syt⟩, ⟨appendAtRow ins.2 n Q', hQ_syt⟩⟩
  left_inv := fun ⟨⟨sh, hsh, hsum⟩, ⟨P, hP⟩, ⟨Q, hQ⟩⟩ => by
    dsimp only
    have hQ_syt : IsSYTOn (Finset.range (n + 1)) (Q.map List.length) Q := by
      have h1 : Q.map List.length = sh := hQ.1
      have h2 : IsSYTOn (Finset.range sh.sum) sh Q := hQ
      rw [hsum] at h2; rwa [h1]
    have hQsh : IsYoungShape (Q.map List.length) := hQ.1.symm ▸ hsh
    have hQprops := findRowOf_props n Q hQsh hQ_syt
    have hc_P : IsCorner (findRowOf n Q) (P.map List.length) := by rw [hP.1, ← hQ.1]; exact hQprops.1
    have hPprops := rowDelete_props (findRowOf n Q) P (isSYTOn_to_isTableau hsh hP) hc_P
    have hPeq : (rowInsert (rowDelete (findRowOf n Q) P).2 (rowDelete (findRowOf n Q) P).1).1 = P :=
      congrArg Prod.fst hPprops.2.2.2.1
    have hidx_eq : (rowInsert (rowDelete (findRowOf n Q) P).2 (rowDelete (findRowOf n Q) P).1).2 = findRowOf n Q :=
      congrArg Prod.snd hPprops.2.2.2.1
    have hQeq : appendAtRow (rowInsert (rowDelete (findRowOf n Q) P).2 (rowDelete (findRowOf n Q) P).1).2 n
        (removeAtRow (findRowOf n Q) Q) = Q := by
      rw [hidx_eq]; exact hQprops.2.2.2
    have hsheq : (rowInsert (rowDelete (findRowOf n Q) P).2 (rowDelete (findRowOf n Q) P).1).1.map List.length = sh := by
      rw [hPeq, hP.1]
    have hmk : ∀ {sh1 : ShapeOf (n + 1)} {P1 : { P // IsSYTOn S sh1.1 P }} {Q1 : SYT sh1.1},
        sh1.1 = sh → P1.1 = P → Q1.1 = Q →
        (⟨sh1, P1, Q1⟩ : SYTPairOn (n + 1) S) = ⟨⟨sh, hsh, hsum⟩, ⟨P, hP⟩, ⟨Q, hQ⟩⟩ := by
      rintro ⟨sh1, hsh1⟩ ⟨P1, hP1⟩ ⟨Q1, hQ1⟩ h1 h2 h3
      dsimp only at h1 h2 h3; subst h1; subst h2; subst h3; rfl
    exact hmk hsheq hPeq hQeq
  right_inv := fun ⟨⟨x, hxS⟩, ⟨sh', hsh', hsum'⟩, ⟨P', hP'⟩, ⟨Q', hQ'⟩⟩ => by
    dsimp only
    have hP'T : IsTableau P' := isSYTOn_to_isTableau hsh' hP'
    have hx_not_P' : x ∉ P'.flatten := fun hxP =>
      (Finset.mem_erase.mp ((hP'.2.2.2.2 x).mp hxP)).1 rfl
    have hidx_le : (rowInsert x P').2 ≤ Q'.length := by
      have hlen_eq : P'.length = Q'.length := by
        have h1 := congrArg List.length hP'.1
        have h2 := congrArg List.length hQ'.1
        simp only [List.length_map] at h1 h2; omega
      rw [← hlen_eq]; exact rowInsert_idx_le x P'
    have hn_not_Q' : n ∉ Q'.flatten := fun hnQ => by
      have h2 := (hQ'.2.2.2.2 n).mp hnQ
      rw [hsum', Finset.mem_range] at h2
      exact Nat.lt_irrefl n h2
    have hfind : findRowOf n (appendAtRow (rowInsert x P').2 n Q') = (rowInsert x P').2 :=
      findRowOf_appendAtRow _ n Q' hn_not_Q' hidx_le
    have hdel : rowDelete (rowInsert x P').2 (rowInsert x P').1 = (P', x) :=
      rowDelete_rowInsert x P' hP'T hx_not_P'
    have hrem : removeAtRow (rowInsert x P').2 (appendAtRow (rowInsert x P').2 n Q') = Q' :=
      removeAtRow_appendAtRow _ n Q' hidx_le (fun r hr => hsh'.2 r.length (by have hQ1 : Q'.map List.length = sh' := hQ'.1; rw [← hQ1]; exact List.mem_map_of_mem hr))
    have hx_eq : (rowDelete (findRowOf n (appendAtRow (rowInsert x P').2 n Q')) (rowInsert x P').1).2 = x := by
      rw [hfind, hdel]
    have hP_eq : (rowDelete (findRowOf n (appendAtRow (rowInsert x P').2 n Q')) (rowInsert x P').1).1 = P' := by
      rw [hfind, hdel]
    have hQ_eq : removeAtRow (findRowOf n (appendAtRow (rowInsert x P').2 n Q'))
        (appendAtRow (rowInsert x P').2 n Q') = Q' := by
      rw [hfind, hrem]
    have hsh_eq : decAt (findRowOf n (appendAtRow (rowInsert x P').2 n Q')) ((rowInsert x P').1.map List.length) = sh' := by
      have hQ_syt : IsSYTOn (Finset.range (n + 1)) ((appendAtRow (rowInsert x P').2 n Q').map List.length)
          (appendAtRow (rowInsert x P').2 n Q') := by
        have hQ1 : Q'.map List.length = sh' := hQ'.1
        have hQ'_syt : IsSYTOn (Finset.range n) (Q'.map List.length) Q' := by
          have h2 : IsSYTOn (Finset.range sh'.sum) sh' Q' := hQ'
          rw [hsum'] at h2; rwa [hQ1]
        rw [appendAtRow_shape _ n Q' hidx_le]
        exact appendAtRow_isSYTOn _ n Q' (hQ1.symm ▸ hsh') hQ'_syt hidx_le
          (by have hP1 : P'.map List.length = sh' := hP'.1; rw [hQ1, ← hP1, ← rowInsert_shape]; exact (rowInsert_isTableau x P' hP'T hx_not_P').1)
      have hfp := findRowOf_props n (appendAtRow (rowInsert x P').2 n Q')
        (by have hQ1 : Q'.map List.length = sh' := hQ'.1; have hP1 : P'.map List.length = sh' := hP'.1; rw [appendAtRow_shape _ n Q' hidx_le, hQ1, ← hP1, ← rowInsert_shape]; exact (rowInsert_isTableau x P' hP'T hx_not_P').1)
        hQ_syt
      have hdp := rowDelete_props (rowInsert x P').2 (rowInsert x P').1
        (rowInsert_isTableau x P' hP'T hx_not_P')
        (by have hQ1 : Q'.map List.length = sh' := hQ'.1; have hP1 : P'.map List.length = sh' := hP'.1; rw [hfind, appendAtRow_shape _ n Q' hidx_le, hQ1, ← hP1, ← rowInsert_shape] at hfp; exact hfp.1)
      rw [hfind, ← hdp.1, hdel, hP'.1]
    have hmk : ∀ {x1 : { a // a ∈ S }} {sh1 : ShapeOf n}
        {P1 : { P // IsSYTOn (S.erase x1.1) sh1.1 P }} {Q1 : SYT sh1.1},
        x1.1 = x → sh1.1 = sh' → P1.1 = P' → Q1.1 = Q' →
        (⟨x1, sh1, P1, Q1⟩ : Σ x : { a // a ∈ S }, SYTPairOn n (S.erase x.1)) =
          ⟨⟨x, hxS⟩, ⟨sh', hsh', hsum'⟩, ⟨P', hP'⟩, ⟨Q', hQ'⟩⟩ := by
      rintro ⟨x1, hx1⟩ ⟨sh1, hsh1⟩ ⟨P1, hP1⟩ ⟨Q1, hQ1⟩ h0 h1 h2 h3
      dsimp only at h0 h1 h2 h3; subst h0; subst h1; subst h2; subst h3; rfl
    exact hmk hx_eq hsh_eq hP_eq hQ_eq

private noncomputable def rskWord : (n : ℕ) → (S : Finset ℕ) → S.card = n →
    WordOn S ≃ SYTPairOn n S
  | 0, S, hS =>
    { toFun := fun _ =>
        ⟨⟨[], ⟨⟨List.Pairwise.nil, by simp⟩, rfl⟩⟩,
          ⟨[], ⟨rfl, by simp, by simp, List.nodup_nil, fun x => by
            have hSe : S = ∅ := Finset.card_eq_zero.mp hS
            simp [hSe]⟩⟩,
          ⟨[], ⟨rfl, by simp, by simp, List.nodup_nil, fun x => by simp⟩⟩⟩
      invFun := fun _ =>
        ⟨[], ⟨List.nodup_nil, fun x => by
          have hSe : S = ∅ := Finset.card_eq_zero.mp hS
          simp [hSe]⟩⟩
      left_inv := fun ⟨w, hwnod, hwmem⟩ => by
        apply Subtype.ext
        cases w with
        | nil => rfl
        | cons a as =>
          have ha : a ∈ S := (hwmem a).mp List.mem_cons_self
          have hSe : S = ∅ := Finset.card_eq_zero.mp hS
          simp [hSe] at ha
      right_inv := fun ⟨⟨sh, hsh, hsum⟩, ⟨P, hP⟩, ⟨Q, hQ⟩⟩ => by
        have hsh0 : sh = [] := by
          cases sh with
          | nil => rfl
          | cons a as =>
            have ha := hsh.2 a List.mem_cons_self
            simp at hsum; omega
        have hP0 : P = [] := by
          have := congrArg List.length hP.1; simpa [hsh0] using this
        have hQ0 : Q = [] := by
          have := congrArg List.length hQ.1; simpa [hsh0] using this
        subst hsh0; subst hP0; subst hQ0; rfl }
  | n + 1, S, hS =>
    (wordStep n S hS).trans <|
      (Equiv.sigmaCongrRight fun (x : { a : ℕ // a ∈ S }) =>
        rskWord n (S.erase x.1) (by rw [Finset.card_erase_of_mem x.2, hS]; omega)).trans
        (sytPairStep n S).symm

private noncomputable def permEquivWord (n : ℕ) :
    Equiv.Perm (Fin n) ≃ WordOn (Finset.range n) where
  toFun π :=
    ⟨(List.finRange n).map (fun i => (π i).1),
      (List.nodup_finRange n).map (fun a b h => π.injective (Fin.ext h)),
      fun x => by
        simp only [List.mem_map, List.mem_finRange, true_and, Finset.mem_range]
        constructor
        · rintro ⟨i, rfl⟩; exact (π i).2
        · intro hx; exact ⟨π.symm ⟨x, hx⟩, by simp⟩⟩
  invFun w :=
    have hwlen : w.1.length = n := by
      have hto : w.1.toFinset = Finset.range n := by ext x; simp [w.2.2 x]
      rw [← List.toFinset_card_of_nodup w.2.1, hto, Finset.card_range]
    let f : Fin n → Fin n := fun i =>
      ⟨w.1[i.1]'(by omega), Finset.mem_range.mp ((w.2.2 _).mp (List.getElem_mem _))⟩
    have hfinj : Function.Injective f := fun i j hij => by
      have hval : w.1[i.1]'(by omega) = w.1[j.1]'(by omega) := congrArg Fin.val hij
      have hfin : (⟨i.1, by omega⟩ : Fin w.1.length) = ⟨j.1, by omega⟩ :=
        List.nodup_iff_injective_getElem.mp w.2.1 hval
      exact Fin.ext (Fin.mk.inj hfin)
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  left_inv π := by
    ext i
    simp [Equiv.ofBijective]
  right_inv w := by
    apply Subtype.ext
    have hwlen : w.1.length = n := by
      have hto : w.1.toFinset = Finset.range n := by ext x; simp [w.2.2 x]
      rw [← List.toFinset_card_of_nodup w.2.1, hto, Finset.card_range]
    apply List.ext_getElem (by simp [hwlen])
    intro i hi1 hi2
    simp [Equiv.ofBijective]

private noncomputable def rskA (n : ℕ) :
    Equiv.Perm (Fin n) ≃
      Σ sh : ShapeOf n, SYT sh.1 × SYT sh.1 :=
  (permEquivWord n).trans <|
    (rskWord n (Finset.range n) (Finset.card_range n)).trans <|
      Equiv.sigmaCongrRight fun sh =>
        Equiv.prodCongr
          (Equiv.subtypeEquivRight fun _ => by rw [sh.2.2])
          (Equiv.refl _)

/-! ### Section 4: Relabeling, Type B RSK, Type D subgroup, and Type D direct RSK -/

private noncomputable def relabelSYT (S : Finset ℕ) (sh : List ℕ) (hcard : S.card = sh.sum) :
    SYT sh ≃ { T : List (List ℕ) // IsSYTOn S sh T } := by
  let e : Fin sh.sum ≃o S := S.orderIsoOfFin hcard
  let f : ℕ → ℕ := fun a => if h : a < sh.sum then (e ⟨a, h⟩).1 else 0
  let g : ℕ → ℕ := fun b => if h : b ∈ S then (e.symm ⟨b, h⟩).1 else 0
  have hf_strict : ∀ a b, a < sh.sum → b < sh.sum → a < b → f a < f b := by
    intro a b ha hb hab
    simp only [f, ha, hb, ↓reduceDIte]
    exact e.strictMono (Fin.mk_lt_mk.mpr hab)
  have hg_strict : ∀ a b, a ∈ S → b ∈ S → a < b → g a < g b := by
    intro a b ha hb hab
    simp only [g, ha, hb, ↓reduceDIte]
    exact e.symm.strictMono (Subtype.mk_lt_mk.mpr hab)
  have hgf : ∀ a, a < sh.sum → g (f a) = a := by
    intro a ha
    have hmem : f a ∈ S := by simp only [f, ha, ↓reduceDIte]; exact (e ⟨a, ha⟩).2
    simp only [g, hmem, ↓reduceDIte]
    have hsub : (⟨f a, hmem⟩ : S) = e ⟨a, ha⟩ := by apply Subtype.ext; simp [f, ha]
    rw [hsub, e.symm_apply_apply]
  have hfg : ∀ b, b ∈ S → f (g b) = b := by
    intro b hb
    have hlt : g b < sh.sum := by simp only [g, hb, ↓reduceDIte]; exact (e.symm ⟨b, hb⟩).2
    simp only [f, hlt, ↓reduceDIte]
    have hfin : (⟨g b, hlt⟩ : Fin sh.sum) = e.symm ⟨b, hb⟩ := by apply Fin.ext; simp [g, hb]
    rw [hfin, e.apply_symm_apply]
  exact
    { toFun := fun ⟨T, hT⟩ =>
        ⟨T.map (List.map f), by
          have hTlt : ∀ x ∈ T.flatten, x < sh.sum := fun x hx =>
            Finset.mem_range.mp ((hT.2.2.2.2 x).mp hx)
          have hflat : (T.map (List.map f)).flatten = T.flatten.map f := by
            induction T with
            | nil => rfl
            | cons r rs _ => simp [List.flatten_cons]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [List.map_map]
            convert hT.1 using 1
            apply List.map_congr_left
            intro r _; simp
          · intro r hr
            rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
            have hpw := hT.2.1 r0 hr0
            rw [List.pairwise_map]
            exact hpw.imp_of_mem (fun {a b} ha hb hab =>
              hf_strict a b (hTlt a (List.mem_flatten.mpr ⟨r0, hr0, ha⟩))
                (hTlt b (List.mem_flatten.mpr ⟨r0, hr0, hb⟩)) hab)
          · intro i j h1 h2 hj1 hj2
            simp only [List.length_map] at h1 h2
            simp only [List.getElem_map, List.length_map] at hj1 hj2 ⊢
            exact hf_strict _ _
              (hTlt _ (List.mem_flatten.mpr ⟨T[i]'h1, List.getElem_mem h1, List.getElem_mem hj1⟩))
              (hTlt _ (List.mem_flatten.mpr ⟨T[i + 1]'h2, List.getElem_mem h2, List.getElem_mem hj2⟩))
              (hT.2.2.1 i j h1 h2 hj1 hj2)
          · rw [hflat]
            exact hT.2.2.2.1.map_on (fun a ha b hb hfab => by
              have h1 := hgf a (hTlt a ha)
              have h2 := hgf b (hTlt b hb)
              rw [← h1, ← h2, hfab])
          · intro x
            rw [hflat, List.mem_map]
            constructor
            · rintro ⟨a, ha, rfl⟩
              have hlt := hTlt a ha
              simp only [f, hlt, ↓reduceDIte]; exact (e ⟨a, hlt⟩).2
            · intro hxS
              refine ⟨g x, (hT.2.2.2.2 (g x)).mpr (Finset.mem_range.mpr ?_), hfg x hxS⟩
              simp only [g, hxS, ↓reduceDIte]; exact (e.symm ⟨x, hxS⟩).2⟩
      invFun := fun ⟨T, hT⟩ =>
        ⟨T.map (List.map g), by
          have hTmem : ∀ x ∈ T.flatten, x ∈ S := fun x hx => (hT.2.2.2.2 x).mp hx
          have hflat : (T.map (List.map g)).flatten = T.flatten.map g := by
            induction T with
            | nil => rfl
            | cons r rs _ => simp [List.flatten_cons]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [List.map_map]
            convert hT.1 using 1
            apply List.map_congr_left
            intro r _; simp
          · intro r hr
            rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
            have hpw := hT.2.1 r0 hr0
            rw [List.pairwise_map]
            exact hpw.imp_of_mem (fun {a b} ha hb hab =>
              hg_strict a b (hTmem a (List.mem_flatten.mpr ⟨r0, hr0, ha⟩))
                (hTmem b (List.mem_flatten.mpr ⟨r0, hr0, hb⟩)) hab)
          · intro i j h1 h2 hj1 hj2
            simp only [List.length_map] at h1 h2
            simp only [List.getElem_map, List.length_map] at hj1 hj2 ⊢
            exact hg_strict _ _
              (hTmem _ (List.mem_flatten.mpr ⟨T[i]'h1, List.getElem_mem h1, List.getElem_mem hj1⟩))
              (hTmem _ (List.mem_flatten.mpr ⟨T[i + 1]'h2, List.getElem_mem h2, List.getElem_mem hj2⟩))
              (hT.2.2.1 i j h1 h2 hj1 hj2)
          · rw [hflat]
            exact hT.2.2.2.1.map_on (fun a ha b hb hgab => by
              have h1 := hfg a (hTmem a ha)
              have h2 := hfg b (hTmem b hb)
              rw [← h1, ← h2, hgab])
          · intro x
            rw [hflat, List.mem_map]
            constructor
            · rintro ⟨a, ha, rfl⟩
              have hmem := hTmem a ha
              simp only [g, hmem, ↓reduceDIte]
              exact Finset.mem_range.mpr (e.symm ⟨a, hmem⟩).2
            · intro hxr
              have hlt : x < sh.sum := Finset.mem_range.mp hxr
              have hfS : f x ∈ S := by simp only [f, hlt, ↓reduceDIte]; exact (e ⟨x, hlt⟩).2
              exact ⟨f x, (hT.2.2.2.2 (f x)).mpr hfS, hgf x hlt⟩⟩
      left_inv := fun ⟨T, hT⟩ => by
        apply Subtype.ext
        dsimp only
        rw [List.map_map]
        conv_rhs => rw [← List.map_id T]
        apply List.map_congr_left
        intro r hr
        simp only [Function.comp_apply, id_eq, List.map_map]
        conv_rhs => rw [← List.map_id r]
        apply List.map_congr_left
        intro a ha
        exact hgf a (Finset.mem_range.mp ((hT.2.2.2.2 a).mp (List.mem_flatten.mpr ⟨r, hr, ha⟩)))
      right_inv := fun ⟨T, hT⟩ => by
        apply Subtype.ext
        dsimp only
        rw [List.map_map]
        conv_rhs => rw [← List.map_id T]
        apply List.map_congr_left
        intro r hr
        simp only [Function.comp_apply, id_eq, List.map_map]
        conv_rhs => rw [← List.map_id r]
        apply List.map_congr_left
        intro b hb
        exact hfg b ((hT.2.2.2.2 b).mp (List.mem_flatten.mpr ⟨r, hr, hb⟩)) }

private abbrev Bipartition (n : ℕ) :=
  { p : List ℕ × List ℕ // IsYoungShape p.1 ∧ IsYoungShape p.2 ∧ p.1.sum + p.2.sum = n }

private lemma isSYTOn_card_eq_sum {S : Finset ℕ} {sh : List ℕ} {T : List (List ℕ)}
    (hT : IsSYTOn S sh T) : S.card = sh.sum := by
  have hlen : T.flatten.length = sh.sum := by rw [List.length_flatten, hT.1]
  have hto : T.flatten.toFinset = S := by ext x; simp [hT.2.2.2.2 x]
  rw [← hto, List.toFinset_card_of_nodup hT.2.2.2.1, hlen]

private noncomputable def sybtEquiv (n : ℕ) (sh₁ sh₂ : List ℕ) (_hsum : sh₁.sum + sh₂.sum = n) :
    SYBT n sh₁ sh₂ ≃
      Σ S : { S : Finset ℕ // S ⊆ Finset.range n ∧ S.card = sh₁.sum },
        { P₁ : List (List ℕ) // IsSYTOn S.1 sh₁ P₁ } ×
        { P₂ : List (List ℕ) // IsSYTOn (Finset.range n \ S.1) sh₂ P₂ } where
  toFun := fun ⟨⟨P₁, P₂⟩, hP⟩ =>
    let S₁ : Finset ℕ := P₁.flatten.toFinset
    have hS1_eq : ∀ T1 S1 S2, Disjoint S1 S2 → S1 ∪ S2 = Finset.range n →
        IsSYTOn S1 sh₁ T1 → T1.flatten.toFinset = S1 := by
      intro T1 S1 _ _ _ h1; ext x; simp [h1.2.2.2.2 x]
    have hS1_sub : S₁ ⊆ Finset.range n := by
      rcases hP with ⟨A, B, _, hAB, hA, _⟩
      dsimp only [S₁]; rw [hS1_eq P₁ A B (by assumption) hAB hA, ← hAB]
      exact Finset.subset_union_left
    have hS1_card : S₁.card = sh₁.sum := by
      rcases hP with ⟨A, B, hdisj, hAB, hA, _⟩
      dsimp only [S₁]; rw [hS1_eq P₁ A B hdisj hAB hA]; exact isSYTOn_card_eq_sum hA
    have hP1 : IsSYTOn S₁ sh₁ P₁ := by
      rcases hP with ⟨A, B, hdisj, hAB, hA, _⟩
      dsimp only [S₁]; rwa [hS1_eq P₁ A B hdisj hAB hA]
    have hP2 : IsSYTOn (Finset.range n \ S₁) sh₂ P₂ := by
      rcases hP with ⟨A, B, hdisj, hAB, hA, hB⟩
      have hAeq := hS1_eq P₁ A B hdisj hAB hA
      have hBeq : Finset.range n \ S₁ = B := by
        dsimp only [S₁]; rw [hAeq, ← hAB, Finset.union_sdiff_cancel_left hdisj]
      rwa [hBeq]
    ⟨⟨S₁, hS1_sub, hS1_card⟩, ⟨P₁, hP1⟩, ⟨P₂, hP2⟩⟩
  invFun := fun ⟨⟨S, hSsub, _⟩, ⟨P₁, hP₁⟩, ⟨P₂, hP₂⟩⟩ =>
    ⟨(P₁, P₂), ⟨S, Finset.range n \ S, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSsub, hP₁, hP₂⟩⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
  right_inv := fun ⟨⟨S, hSsub, hScard⟩, ⟨P₁, hP₁⟩, ⟨P₂, hP₂⟩⟩ => by
    have hSeq : P₁.flatten.toFinset = S := by ext x; simp [hP₁.2.2.2.2 x]
    have hmk : ∀ {S' : { A : Finset ℕ // A ⊆ Finset.range n ∧ A.card = sh₁.sum }}
        {Q₁ : { T // IsSYTOn S'.1 sh₁ T }} {Q₂ : { T // IsSYTOn (Finset.range n \ S'.1) sh₂ T }},
        S'.1 = S → Q₁.1 = P₁ → Q₂.1 = P₂ →
        (⟨S', Q₁, Q₂⟩ : Σ A : { A : Finset ℕ // A ⊆ Finset.range n ∧ A.card = sh₁.sum },
          { T // IsSYTOn A.1 sh₁ T } × { T // IsSYTOn (Finset.range n \ A.1) sh₂ T }) =
          ⟨⟨S, hSsub, hScard⟩, ⟨P₁, hP₁⟩, ⟨P₂, hP₂⟩⟩ := by
      rintro ⟨S', hS'⟩ ⟨Q₁, hQ₁⟩ ⟨Q₂, hQ₂⟩ h1 h2 h3
      dsimp only at h1 h2 h3; subst h1; subst h2; subst h3; rfl
    exact hmk hSeq rfl rfl

private abbrev SplitSpace (n : ℕ) :=
  Σ k : { k : ℕ // k ≤ n },
    Σ S₁ : { S : Finset ℕ // S ⊆ Finset.range n ∧ S.card = k.1 },
      { S : Finset ℕ // S ⊆ Finset.range n ∧ S.card = k.1 } ×
        WordOn S₁.1 × WordOn (Finset.range n \ S₁.1)

private noncomputable def signedPermSplitTo (n : ℕ) (w : SignedPerm n) : SplitSpace n :=
  let π := w.1
  let ε := w.2
  let S₂ : Finset ℕ := (Finset.range n).filter (fun x => if h : x < n then ε ⟨x, h⟩ = true else false)
  have hS2_sub : S₂ ⊆ Finset.range n := Finset.filter_subset _ _
  have hS2_le : S₂.card ≤ n := le_trans (Finset.card_le_card hS2_sub) (by simp)
  let fπ : ℕ → ℕ := fun x => if h : x < n then (π ⟨x, h⟩).1 else 0
  have hfπ_inj : Set.InjOn fπ (Finset.range n) := by
    intro a ha b hb hab
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    simp only [fπ, ha', hb', ↓reduceDIte] at hab
    exact congrArg Fin.val (π.injective (Fin.ext hab))
  let S₁ : Finset ℕ := S₂.image fπ
  have hS1_sub : S₁ ⊆ Finset.range n := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hx' := Finset.mem_range.mp (hS2_sub hx)
    simp only [fπ, hx', ↓reduceDIte, Finset.mem_range]
    exact (π ⟨x, hx'⟩).2
  have hS1_card : S₁.card = S₂.card :=
    Finset.card_image_of_injOn (hfπ_inj.mono hS2_sub)
  let w₁ := (S₂.sort (· ≤ ·)).map fπ
  let w₂ := ((Finset.range n \ S₂).sort (· ≤ ·)).map fπ
  have hw1_nod : w₁.Nodup :=
    (S₂.sort_nodup (· ≤ ·)).map_on (fun a ha b hb hab =>
      hfπ_inj (hS2_sub ((S₂.mem_sort (· ≤ ·)).mp ha)) (hS2_sub ((S₂.mem_sort (· ≤ ·)).mp hb)) hab)
  have hw1_mem : ∀ y, y ∈ w₁ ↔ y ∈ S₁ := fun y => by
    simp only [w₁, S₁, List.mem_map, Finset.mem_sort, Finset.mem_image]
  have hw2_nod : w₂.Nodup :=
    ((Finset.range n \ S₂).sort_nodup (· ≤ ·)).map_on (fun a ha b hb hab =>
      hfπ_inj (Finset.sdiff_subset (((Finset.range n \ S₂).mem_sort (· ≤ ·)).mp ha))
        (Finset.sdiff_subset (((Finset.range n \ S₂).mem_sort (· ≤ ·)).mp hb)) hab)
  have hw2_mem : ∀ y, y ∈ w₂ ↔ y ∈ Finset.range n \ S₁ := fun y => by
    simp only [w₂, List.mem_map, Finset.mem_sort, Finset.mem_sdiff]
    constructor
    · rintro ⟨x, ⟨hxr, hx2⟩, rfl⟩
      have hx' := Finset.mem_range.mp hxr
      refine ⟨by simp only [fπ, hx', ↓reduceDIte, Finset.mem_range]; exact (π ⟨x, hx'⟩).2, ?_⟩
      intro hyS1
      rcases Finset.mem_image.mp hyS1 with ⟨z, hz2, hzeq⟩
      have hzx : z = x := hfπ_inj (hS2_sub hz2) hxr hzeq
      exact hx2 (hzx ▸ hz2)
    · rintro ⟨hyr, hy1⟩
      have hy' := Finset.mem_range.mp hyr
      let x := (π.symm ⟨y, hy'⟩).1
      have hxr : x ∈ Finset.range n := Finset.mem_range.mpr (π.symm ⟨y, hy'⟩).2
      have hfx : fπ x = y := by
        simp only [fπ, (π.symm ⟨y, hy'⟩).2, ↓reduceDIte, x, Fin.eta, Equiv.apply_symm_apply]
      exact ⟨x, ⟨hxr, fun hx2 => hy1 (Finset.mem_image.mpr ⟨x, hx2, hfx⟩)⟩, hfx⟩
  ⟨⟨S₂.card, hS2_le⟩, ⟨S₁, hS1_sub, hS1_card⟩, ⟨S₂, hS2_sub, rfl⟩, ⟨w₁, hw1_nod, hw1_mem⟩, ⟨w₂, hw2_nod, hw2_mem⟩⟩

private noncomputable def signedPermSplitInv (n : ℕ) : SplitSpace n → SignedPerm n
  | ⟨⟨k, _⟩, ⟨S₁, hS1sub, hS1card⟩, ⟨S₂, hS2sub, hS2card⟩, ⟨w₁, hw1nod, hw1mem⟩, ⟨w₂, hw2nod, hw2mem⟩⟩ =>
    have hw1_len : w₁.length = k := by
      have hto : w₁.toFinset = S₁ := by ext x; simp [hw1mem x]
      rw [← List.toFinset_card_of_nodup hw1nod, hto, hS1card]
    have hS2c_card : (Finset.range n \ S₂).card = n - k := by
      rw [Finset.card_sdiff_of_subset hS2sub, Finset.card_range, hS2card]
    have hS1c_card : (Finset.range n \ S₁).card = n - k := by
      rw [Finset.card_sdiff_of_subset hS1sub, Finset.card_range, hS1card]
    have hw2_len : w₂.length = n - k := by
      have hto : w₂.toFinset = Finset.range n \ S₁ := by ext x; simp [hw2mem x]
      rw [← List.toFinset_card_of_nodup hw2nod, hto, hS1c_card]
    let e₂ : Fin k ≃o S₂ := S₂.orderIsoOfFin hS2card
    let e₂c : Fin (n - k) ≃o (Finset.range n \ S₂ : Finset ℕ) := (Finset.range n \ S₂).orderIsoOfFin hS2c_card
    let f : Fin n → Fin n := fun i =>
      if h : i.1 ∈ S₂ then
        let idx := (e₂.symm ⟨i.1, h⟩).1
        ⟨w₁[idx]'(by omega), Finset.mem_range.mp (hS1sub ((hw1mem _).mp (List.getElem_mem _)))⟩
      else
        let idx := (e₂c.symm ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr i.2, h⟩⟩).1
        ⟨w₂[idx]'(by omega), Finset.mem_range.mp (Finset.sdiff_subset ((hw2mem _).mp (List.getElem_mem _)))⟩
    have hfinj : Function.Injective f := by
      intro i j hij
      have hval := congrArg Fin.val hij
      by_cases hi : i.1 ∈ S₂ <;> by_cases hj : j.1 ∈ S₂
      · simp only [f, hi, hj, ↓reduceDIte] at hval
        have hfin : (⟨(e₂.symm ⟨i.1, hi⟩).1, by omega⟩ : Fin w₁.length) = ⟨(e₂.symm ⟨j.1, hj⟩).1, by omega⟩ :=
          List.nodup_iff_injective_getElem.mp hw1nod hval
        have heq_idx : (e₂.symm ⟨i.1, hi⟩).1 = (e₂.symm ⟨j.1, hj⟩).1 := Fin.mk.inj hfin
        have hsub : (⟨i.1, hi⟩ : S₂) = ⟨j.1, hj⟩ := e₂.symm.injective (Fin.ext heq_idx)
        exact Fin.ext (congrArg Subtype.val hsub)
      · simp only [f, hi, hj, ↓reduceDIte] at hval
        have h1 : w₁[(e₂.symm ⟨i.1, hi⟩).1]'(by omega) ∈ S₁ := (hw1mem _).mp (List.getElem_mem _)
        have h2 : w₂[(e₂c.symm ⟨j.1, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr j.2, hj⟩⟩).1]'(by omega) ∈ Finset.range n \ S₁ :=
          (hw2mem _).mp (List.getElem_mem _)
        rw [hval] at h1
        exact absurd h1 (Finset.mem_sdiff.mp h2).2
      · simp only [f, hi, hj, ↓reduceDIte] at hval
        have h1 : w₂[(e₂c.symm ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr i.2, hi⟩⟩).1]'(by omega) ∈ Finset.range n \ S₁ :=
          (hw2mem _).mp (List.getElem_mem _)
        have h2 : w₁[(e₂.symm ⟨j.1, hj⟩).1]'(by omega) ∈ S₁ := (hw1mem _).mp (List.getElem_mem _)
        rw [hval] at h1
        exact absurd h2 (Finset.mem_sdiff.mp h1).2
      · simp only [f, hi, hj, ↓reduceDIte] at hval
        have hi' : i.1 ∈ Finset.range n \ S₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr i.2, hi⟩
        have hj' : j.1 ∈ Finset.range n \ S₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr j.2, hj⟩
        have hfin : (⟨(e₂c.symm ⟨i.1, hi'⟩).1, by omega⟩ : Fin w₂.length) =
            ⟨(e₂c.symm ⟨j.1, hj'⟩).1, by omega⟩ :=
          List.nodup_iff_injective_getElem.mp hw2nod hval
        have heq_idx : (e₂c.symm ⟨i.1, hi'⟩).1 = (e₂c.symm ⟨j.1, hj'⟩).1 := Fin.mk.inj hfin
        have hsub : (⟨i.1, hi'⟩ : (Finset.range n \ S₂ : Finset ℕ)) = ⟨j.1, hj'⟩ :=
          e₂c.symm.injective (Fin.ext heq_idx)
        exact Fin.ext (congrArg Subtype.val hsub)
    (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), fun i => decide (i.1 ∈ S₂))

private lemma sort_getElem_eq_orderIso (A : Finset ℕ) (m : ℕ) (hm : A.card = m) (idx : Fin m) :
    (A.sort (· ≤ ·))[idx.1]'(by rw [Finset.length_sort, hm]; exact idx.2) = (A.orderIsoOfFin hm idx).1 :=
  Finset.orderEmbOfFin_apply A hm idx

private lemma signedPermSplitInv_snd (n : ℕ) (z : SplitSpace n) (i : Fin n) :
    (signedPermSplitInv n z).2 i = decide (i.1 ∈ z.2.2.1.1) := by
  rcases z with ⟨⟨_, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩⟩
  rfl

private lemma signedPermSplitInv_fst_pos (n : ℕ) (z : SplitSpace n)
    (hw1len : z.2.2.2.1.1.length = z.1.1) (i : Fin n) (hi : i.1 ∈ z.2.2.1.1) :
    ((signedPermSplitInv n z).1 i).1 =
      z.2.2.2.1.1[((z.2.2.1.1.orderIsoOfFin z.2.2.1.2.2).symm ⟨i.1, hi⟩).1]'(by omega) := by
  rcases z with ⟨⟨k, hk⟩, ⟨S₁, hS1sub, hS1card⟩, ⟨S₂, hS2sub, hS2card⟩, ⟨w1, hw1nod, hw1mem⟩, ⟨w2, hw2nod, hw2mem⟩⟩
  simp only [signedPermSplitInv, Equiv.ofBijective, Equiv.coe_fn_mk, hi, ↓reduceDIte]

private lemma signedPermSplitInv_fst_neg (n : ℕ) (z : SplitSpace n)
    (hS2c : (Finset.range n \ z.2.2.1.1).card = n - z.1.1)
    (hw2len : z.2.2.2.2.1.length = n - z.1.1) (i : Fin n) (hi : i.1 ∉ z.2.2.1.1) :
    ((signedPermSplitInv n z).1 i).1 =
      z.2.2.2.2.1[(((Finset.range n \ z.2.2.1.1).orderIsoOfFin hS2c).symm
        ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr i.2, hi⟩⟩).1]'(by omega) := by
  rcases z with ⟨⟨k, hk⟩, ⟨S₁, hS1sub, hS1card⟩, ⟨S₂, hS2sub, hS2card⟩, ⟨w1, hw1nod, hw1mem⟩, ⟨w2, hw2nod, hw2mem⟩⟩
  simp only [signedPermSplitInv, Equiv.ofBijective, Equiv.coe_fn_mk, hi, ↓reduceDIte]

private noncomputable def signedPermSplit (n : ℕ) : SignedPerm n ≃ SplitSpace n where
  toFun := signedPermSplitTo n
  invFun := signedPermSplitInv n
  left_inv := fun ⟨π, ε⟩ => by
    let z := signedPermSplitTo n (π, ε)
    have hS2_def : z.2.2.1.1 = (Finset.range n).filter (fun x => if h : x < n then ε ⟨x, h⟩ = true else false) := rfl
    have hS2c : (Finset.range n \ z.2.2.1.1).card = n - z.1.1 := by
      rw [Finset.card_sdiff_of_subset z.2.2.1.2.1, Finset.card_range, z.2.2.1.2.2]
    have hw1len : z.2.2.2.1.1.length = z.1.1 := by
      simp [z, signedPermSplitTo, Finset.length_sort]
    have hw2len : z.2.2.2.2.1.length = n - z.1.1 := by
      change ((Finset.range n \ z.2.2.1.1).sort (· ≤ ·) |>.map _).length = n - z.1.1
      rw [List.length_map, Finset.length_sort, hS2c]
    have hw1_get : ∀ (idx : ℕ) (hidx : idx < z.2.2.2.1.1.length)
        (hs : idx < (z.2.2.1.1.sort (· ≤ ·)).length),
        z.2.2.2.1.1[idx]'hidx =
          (if h : (z.2.2.1.1.sort (· ≤ ·))[idx]'hs < n then
            (π ⟨(z.2.2.1.1.sort (· ≤ ·))[idx]'hs, h⟩).1 else 0) := by
      intro idx hidx hs
      exact List.getElem_map (f := fun x => if h : x < n then (π ⟨x, h⟩).1 else 0)
        (l := z.2.2.1.1.sort (· ≤ ·)) (i := idx) (h := hidx)
    have hw2_get : ∀ (idx : ℕ) (hidx : idx < z.2.2.2.2.1.length)
        (hs : idx < ((Finset.range n \ z.2.2.1.1).sort (· ≤ ·)).length),
        z.2.2.2.2.1[idx]'hidx =
          (if h : ((Finset.range n \ z.2.2.1.1).sort (· ≤ ·))[idx]'hs < n then
            (π ⟨((Finset.range n \ z.2.2.1.1).sort (· ≤ ·))[idx]'hs, h⟩).1 else 0) := by
      intro idx hidx hs
      exact List.getElem_map (f := fun x => if h : x < n then (π ⟨x, h⟩).1 else 0)
        (l := (Finset.range n \ z.2.2.1.1).sort (· ≤ ·)) (i := idx) (h := hidx)
    apply Prod.ext
    · ext i
      by_cases hi : i.1 ∈ z.2.2.1.1
      · rw [signedPermSplitInv_fst_pos n z hw1len i hi]
        have hs : ((z.2.2.1.1.orderIsoOfFin z.2.2.1.2.2).symm ⟨i.1, hi⟩).1 < (z.2.2.1.1.sort (· ≤ ·)).length := by
          rw [Finset.length_sort]
          have h1 := ((z.2.2.1.1.orderIsoOfFin z.2.2.1.2.2).symm ⟨i.1, hi⟩).2
          have h2 := z.2.2.1.2.2
          omega
        rw [hw1_get _ _ hs]
        rw [sort_getElem_eq_orderIso z.2.2.1.1 z.1.1 z.2.2.1.2.2 ((z.2.2.1.1.orderIsoOfFin z.2.2.1.2.2).symm ⟨i.1, hi⟩)]
        simp [i.2]
      · rw [signedPermSplitInv_fst_neg n z hS2c hw2len i hi]
        let idx := ((Finset.range n \ z.2.2.1.1).orderIsoOfFin hS2c).symm
          ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr i.2, hi⟩⟩
        have hs : idx.1 < ((Finset.range n \ z.2.2.1.1).sort (· ≤ ·)).length := by
          rw [Finset.length_sort, hS2c]; exact idx.2
        rw [hw2_get _ _ hs]
        rw [sort_getElem_eq_orderIso (Finset.range n \ z.2.2.1.1) (n - z.1.1) hS2c idx]
        simp [idx, i.2]
    · ext i
      rw [signedPermSplitInv_snd n z i, hS2_def]
      simp only [Finset.mem_filter, Finset.mem_range, i.2, true_and, ↓reduceDIte]
      cases ε i <;> rfl
  right_inv := fun ⟨⟨k, hk⟩, ⟨S₁, hS1sub, hS1card⟩, ⟨S₂, hS2sub, hS2card⟩, ⟨w₁, hw1nod, hw1mem⟩, ⟨w₂, hw2nod, hw2mem⟩⟩ => by
    dsimp only at hS1card hS2card
    have hS2_eq : (Finset.range n).filter (fun x => if h : x < n then decide (x ∈ S₂) = true else false) = S₂ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨hx, hx2⟩; simpa [hx] using hx2
      · intro hx2; have hx := Finset.mem_range.mp (hS2sub hx2); exact ⟨hx, by simpa [hx] using hx2⟩
    have hw1_len : w₁.length = k := by
      have hto : w₁.toFinset = S₁ := by ext x; simp [hw1mem x]
      rw [← List.toFinset_card_of_nodup hw1nod, hto, hS1card]
    have hS2c_card : (Finset.range n \ S₂).card = n - k := by
      rw [Finset.card_sdiff_of_subset hS2sub, Finset.card_range, hS2card]
    have hw2_len : w₂.length = n - k := by
      have hto : w₂.toFinset = Finset.range n \ S₁ := by ext x; simp [hw2mem x]
      rw [← List.toFinset_card_of_nodup hw2nod, hto, Finset.card_sdiff_of_subset hS1sub, Finset.card_range, hS1card]
    let z : SplitSpace n := ⟨⟨k, hk⟩, ⟨S₁, hS1sub, hS1card⟩, ⟨S₂, hS2sub, hS2card⟩, ⟨w₁, hw1nod, hw1mem⟩, ⟨w₂, hw2nod, hw2mem⟩⟩
    have hw1_eq : (S₂.sort (· ≤ ·)).map (fun x => if h : x < n then ((signedPermSplitInv n z).1 ⟨x, h⟩).1 else 0) = w₁ := by
      apply List.ext_getElem (by simp [Finset.length_sort, hS2card, hw1_len])
      intro j hj1 hj2
      simp only [List.getElem_map]
      have hjk : j < k := by omega
      have hj_sort : j < (S₂.sort (· ≤ ·)).length := by rw [Finset.length_sort, hS2card]; exact hjk
      have hxj := sort_getElem_eq_orderIso S₂ k hS2card ⟨j, hjk⟩
      have hxmem : (S₂.sort (· ≤ ·))[j]'hj_sort ∈ S₂ :=
        (S₂.mem_sort (· ≤ ·)).mp (List.getElem_mem hj_sort)
      have hxlt : (S₂.sort (· ≤ ·))[j]'hj_sort < n :=
        Finset.mem_range.mp (hS2sub hxmem)
      simp only [hxlt, ↓reduceDIte]
      rw [signedPermSplitInv_fst_pos n z hw1_len ⟨_, hxlt⟩ hxmem]
      congr 1
      have hsub : (⟨(S₂.sort (· ≤ ·))[j]'hj_sort, hxmem⟩ : S₂) =
          S₂.orderIsoOfFin hS2card ⟨j, hjk⟩ := Subtype.ext hxj
      rw [hsub, (S₂.orderIsoOfFin hS2card).symm_apply_apply]
    have hw2_eq : ((Finset.range n \ S₂).sort (· ≤ ·)).map (fun x => if h : x < n then ((signedPermSplitInv n z).1 ⟨x, h⟩).1 else 0) = w₂ := by
      apply List.ext_getElem (by simp [Finset.length_sort, hS2c_card, hw2_len])
      intro j hj1 hj2
      simp only [List.getElem_map]
      have hjnk : j < n - k := by omega
      have hj_sort : j < ((Finset.range n \ S₂).sort (· ≤ ·)).length := by
        rw [Finset.length_sort, hS2c_card]; exact hjnk
      have hxj := sort_getElem_eq_orderIso (Finset.range n \ S₂) (n - k) hS2c_card ⟨j, hjnk⟩
      have hxmem : ((Finset.range n \ S₂).sort (· ≤ ·))[j]'hj_sort ∈ Finset.range n \ S₂ :=
        ((Finset.range n \ S₂).mem_sort (· ≤ ·)).mp (List.getElem_mem hj_sort)
      have hxlt : ((Finset.range n \ S₂).sort (· ≤ ·))[j]'hj_sort < n :=
        Finset.mem_range.mp (Finset.mem_sdiff.mp hxmem).1
      have hxnot : ((Finset.range n \ S₂).sort (· ≤ ·))[j]'hj_sort ∉ S₂ :=
        (Finset.mem_sdiff.mp hxmem).2
      simp only [hxlt, ↓reduceDIte]
      rw [signedPermSplitInv_fst_neg n z hS2c_card hw2_len ⟨_, hxlt⟩ hxnot]
      congr 1
      have hsub : (⟨((Finset.range n \ S₂).sort (· ≤ ·))[j]'hj_sort, hxmem⟩ : (Finset.range n \ S₂ : Finset ℕ)) =
          (Finset.range n \ S₂).orderIsoOfFin hS2c_card ⟨j, hjnk⟩ := Subtype.ext hxj
      rw [hsub, ((Finset.range n \ S₂).orderIsoOfFin hS2c_card).symm_apply_apply]
    have hS1_eq : S₂.image (fun x => if h : x < n then ((signedPermSplitInv n z).1 ⟨x, h⟩).1 else 0) = S₁ := by
      ext y
      rw [← hw1mem y, ← hw1_eq, List.mem_map]
      simp [Finset.mem_sort, Finset.mem_image]
    have hmk : ∀ {k' : { m : ℕ // m ≤ n }}
        {A₁ : { S : Finset ℕ // S ⊆ Finset.range n ∧ S.card = k'.1 }}
        {A₂ : { S : Finset ℕ // S ⊆ Finset.range n ∧ S.card = k'.1 }}
        {u₁ : WordOn A₁.1} {u₂ : WordOn (Finset.range n \ A₁.1)},
        k'.1 = k → A₁.1 = S₁ → A₂.1 = S₂ → u₁.1 = w₁ → u₂.1 = w₂ →
        (⟨k', A₁, A₂, u₁, u₂⟩ : SplitSpace n) = z := by
      rintro ⟨k', hk'⟩ ⟨A₁, hA1⟩ ⟨A₂, hA2⟩ ⟨u₁, hu1⟩ ⟨u₂, hu2⟩ e0 e1 e2 e3 e4
      dsimp only at e0 e1 e2 e3 e4
      subst e0; subst e1; subst e2; subst e3; subst e4; rfl
    have hS2_inv : (signedPermSplitTo n (signedPermSplitInv n z)).2.2.1.1 = S₂ := hS2_eq
    refine hmk ?_ ?_ hS2_inv ?_ ?_
    · change ((Finset.range n).filter (fun x => if h : x < n then decide (x ∈ S₂) = true else false)).card = k
      rw [hS2_eq, hS2card]
    · change ((Finset.range n).filter (fun x => if h : x < n then decide (x ∈ S₂) = true else false)).image _ = S₁
      rw [hS2_eq]; exact hS1_eq
    · change (((Finset.range n).filter (fun x => if h : x < n then decide (x ∈ S₂) = true else false)).sort (· ≤ ·)).map _ = w₁
      rw [hS2_eq]; exact hw1_eq
    · change ((Finset.range n \ (Finset.range n).filter (fun x => if h : x < n then decide (x ∈ S₂) = true else false)).sort (· ≤ ·)).map _ = w₂
      rw [hS2_eq]; exact hw2_eq

private noncomputable def splitEquiv1 (n : ℕ) :
    SplitSpace n ≃
      Σ k : { m : ℕ // m ≤ n },
        Σ S₁ : { S : Finset ℕ // S ⊆ Finset.range n ∧ S.card = k.1 },
          { S : Finset ℕ // S ⊆ Finset.range n ∧ S.card = k.1 } ×
          SYTPairOn k.1 S₁.1 × SYTPairOn (n - k.1) (Finset.range n \ S₁.1) :=
  Equiv.sigmaCongrRight fun ⟨k, _⟩ =>
    Equiv.sigmaCongrRight fun ⟨S₁, hS1sub, hS1card⟩ =>
      Equiv.prodCongr (Equiv.refl _)
        (Equiv.prodCongr (rskWord k S₁ hS1card)
          (rskWord (n - k) (Finset.range n \ S₁)
            (by rw [Finset.card_sdiff_of_subset hS1sub, Finset.card_range, hS1card])))

private def splitEquiv2 (n : ℕ) :
    (Σ k : { m : ℕ // m ≤ n },
      Σ S₁ : { S : Finset ℕ // S ⊆ Finset.range n ∧ S.card = k.1 },
        { S : Finset ℕ // S ⊆ Finset.range n ∧ S.card = k.1 } ×
        SYTPairOn k.1 S₁.1 × SYTPairOn (n - k.1) (Finset.range n \ S₁.1)) ≃
    Σ p : Bipartition n,
      (Σ S₁ : { S : Finset ℕ // S ⊆ Finset.range n ∧ S.card = p.1.1.sum },
        { P₁ : List (List ℕ) // IsSYTOn S₁.1 p.1.1 P₁ } ×
        { P₂ : List (List ℕ) // IsSYTOn (Finset.range n \ S₁.1) p.1.2 P₂ }) ×
      (Σ _ : { S : Finset ℕ // S ⊆ Finset.range n ∧ S.card = p.1.1.sum },
        SYT p.1.1 × SYT p.1.2) where
  toFun := fun ⟨⟨k, hk⟩, ⟨S₁, hS1sub, hS1card⟩, ⟨S₂, hS2sub, hS2card⟩,
      ⟨⟨sh₁, hsh₁, hsum₁⟩, P₁, Q₁⟩, ⟨⟨sh₂, hsh₂, hsum₂⟩, P₂, Q₂⟩⟩ =>
    ⟨⟨(sh₁, sh₂), hsh₁, hsh₂, by dsimp only at hsum₁ hsum₂ ⊢; omega⟩,
      ⟨⟨S₁, hS1sub, by dsimp only at hS1card hsum₁ ⊢; omega⟩, P₁, P₂⟩,
      ⟨⟨S₂, hS2sub, by dsimp only at hS2card hsum₁ ⊢; omega⟩, Q₁, Q₂⟩⟩
  invFun := fun ⟨⟨⟨sh₁, sh₂⟩, hsh₁, hsh₂, hsum⟩, ⟨S₁, P₁, P₂⟩, ⟨S₂, Q₁, Q₂⟩⟩ =>
    ⟨⟨sh₁.sum, by dsimp only at hsum; omega⟩, S₁, S₂,
      ⟨⟨sh₁, hsh₁, rfl⟩, P₁, Q₁⟩,
      ⟨⟨sh₂, hsh₂, by dsimp only at hsum ⊢; omega⟩, P₂, Q₂⟩⟩
  left_inv := by
    rintro ⟨⟨k, hk⟩, ⟨S₁, hS1sub, hS1card⟩, ⟨S₂, hS2sub, hS2card⟩,
      ⟨⟨sh₁, hsh₁, hsum₁⟩, P₁, Q₁⟩, ⟨⟨sh₂, hsh₂, hsum₂⟩, P₂, Q₂⟩⟩
    dsimp only at hsum₁
    subst hsum₁
    rfl
  right_inv := by
    rintro ⟨⟨⟨sh₁, sh₂⟩, hsh₁, hsh₂, hsum⟩, ⟨⟨S₁, hS1sub, hS1card⟩, P₁, P₂⟩, ⟨⟨S₂, hS2sub, hS2card⟩, Q₁, Q₂⟩⟩
    rfl

private noncomputable def splitEquiv3 (n : ℕ) :
    (Σ p : Bipartition n,
      (Σ S₁ : { S : Finset ℕ // S ⊆ Finset.range n ∧ S.card = p.1.1.sum },
        { P₁ : List (List ℕ) // IsSYTOn S₁.1 p.1.1 P₁ } ×
        { P₂ : List (List ℕ) // IsSYTOn (Finset.range n \ S₁.1) p.1.2 P₂ }) ×
      (Σ _ : { S : Finset ℕ // S ⊆ Finset.range n ∧ S.card = p.1.1.sum },
        SYT p.1.1 × SYT p.1.2)) ≃
    Σ p : Bipartition n, SYBT n p.1.1 p.1.2 × SYBT n p.1.1 p.1.2 :=
  Equiv.sigmaCongrRight fun ⟨⟨sh₁, sh₂⟩, _, _, hsum⟩ =>
    Equiv.prodCongr (sybtEquiv n sh₁ sh₂ hsum).symm
      ((Equiv.sigmaCongrRight fun ⟨S₂, hS2sub, hS2card⟩ =>
        Equiv.prodCongr (relabelSYT S₂ sh₁ hS2card)
          (relabelSYT (Finset.range n \ S₂) sh₂
            (by rw [Finset.card_sdiff_of_subset hS2sub, Finset.card_range, hS2card]; dsimp only at hsum ⊢; omega))).trans
        (sybtEquiv n sh₁ sh₂ hsum).symm)

private noncomputable def splitToBitableaux (n : ℕ) :
    SplitSpace n ≃ Σ p : Bipartition n, SYBT n p.1.1 p.1.2 × SYBT n p.1.1 p.1.2 :=
  (splitEquiv1 n).trans ((splitEquiv2 n).trans (splitEquiv3 n))

private lemma splitToBitableaux_snd_sum (n : ℕ) (z : SplitSpace n) :
    (splitToBitableaux n z).1.1.2.sum = n - z.1.1 := by
  rcases z with ⟨⟨k, hk⟩, ⟨S₁, hS1sub, hS1card⟩, ⟨S₂, hS2sub, hS2card⟩, w₁, w₂⟩
  simp only [splitToBitableaux, Equiv.trans_apply, splitEquiv3, Equiv.sigmaCongrRight_apply,
    splitEquiv1, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply]
  rcases rskWord k S₁ hS1card w₁ with ⟨⟨sh₁, hsh₁, hsum₁⟩, P₁, Q₁⟩
  rcases rskWord (n - k) (Finset.range n \ S₁)
    (by rw [Finset.card_sdiff_of_subset hS1sub, Finset.card_range, hS1card]) w₂ with ⟨⟨sh₂, hsh₂, hsum₂⟩, P₂, Q₂⟩
  exact hsum₂

private noncomputable def rskB (n : ℕ) :
    SignedPerm n ≃ Σ p : Bipartition n, SYBT n p.1.1 p.1.2 × SYBT n p.1.1 p.1.2 :=
  (signedPermSplit n).trans (splitToBitableaux n)

private lemma rskB_snd_sum (n : ℕ) (w : SignedPerm n) :
    (rskB n w).1.1.2.sum = negCount w := by
  rw [rskB, Equiv.trans_apply, splitToBitableaux_snd_sum]
  change n - ((Finset.range n).filter (fun x => if h : x < n then w.2 ⟨x, h⟩ = true else false)).card =
    (Finset.univ.filter fun i : Fin n => w.2 i = false).card
  set S₂ : Finset ℕ := (Finset.range n).filter (fun x => if h : x < n then w.2 ⟨x, h⟩ = true else false)
  have hpos_card : S₂.card = (Finset.univ.filter fun i : Fin n => w.2 i = true).card := by
    refine Finset.card_bij (fun x hx => ⟨x, Finset.mem_range.mp (Finset.filter_subset _ _ hx)⟩) ?_ ?_ ?_
    · intro x hx
      simp only [S₂, Finset.mem_filter, Finset.mem_range] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [hx.1] using hx.2
    · intro a _ b _ hab; exact congrArg Fin.val hab
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, by simpa [i.2] using hi⟩, Fin.eta i i.2⟩
  have hcompl : (Finset.univ.filter fun i : Fin n => w.2 i = true).card +
      (Finset.univ.filter fun i : Fin n => w.2 i = false).card = n := by
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => w.2 i = true)
        (Finset.univ.filter fun i : Fin n => w.2 i = false) := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; cases h2
    have hunion : (Finset.univ.filter fun i : Fin n => w.2 i = true) ∪
        (Finset.univ.filter fun i : Fin n => w.2 i = false) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases w.2 i <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  omega

private noncomputable def rskD (n : ℕ) :
    EvenSignedPerm n ≃
      Σ p : { p : List ℕ × List ℕ //
          IsYoungShape p.1 ∧ IsYoungShape p.2 ∧ p.1.sum + p.2.sum = n ∧ Even p.2.sum },
        SYBT n p.1.1 p.1.2 × SYBT n p.1.1 p.1.2 :=
  (Equiv.subtypeEquiv (q := fun z => Even z.1.1.2.sum) (rskB n) fun w => by
    rw [rskB_snd_sum n w]).trans
    { toFun := fun ⟨⟨⟨p, hp1, hp2, hsum⟩, P, Q⟩, heven⟩ => ⟨⟨p, hp1, hp2, hsum, heven⟩, P, Q⟩
      invFun := fun ⟨⟨p, hp1, hp2, hsum, heven⟩, P, Q⟩ => ⟨⟨⟨p, hp1, hp2, hsum⟩, P, Q⟩, heven⟩
      left_inv := fun ⟨⟨⟨_, _, _, _⟩, _, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _, _, _, _⟩, _, _⟩ => rfl }

/-! ### Section 5: Cardinalities, subgroup closure, and Clifford correspondence -/

private lemma card_signedPerm (n : ℕ) : Nat.card (SignedPerm n) = 2 ^ n * n.factorial := by
  rw [SignedPerm, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simp [Fintype.card_perm, mul_comm]

private lemma even_negCount_mul {n : ℕ} (a b : EvenSignedPerm n) :
    Even (negCount (signedPermMul a.1 b.1)) := by
  let A : Finset (Fin n) := Finset.univ.filter fun i => a.1.2 (b.1.1 i) = false
  let B : Finset (Fin n) := Finset.univ.filter fun i => b.1.2 i = false
  have hAcard : A.card = negCount a.1 := by
    refine Finset.card_bij (fun i _ => b.1.1 i) ?_ ?_ ?_
    · intro i hi
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    · intro i _ j _ hij; exact b.1.1.injective hij
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨b.1.1.symm j, ?_, b.1.1.apply_symm_apply j⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply, hj]
  have hBcard : B.card = negCount b.1 := rfl
  have hsymm : Finset.univ.filter (fun i : Fin n => (signedPermMul a.1 b.1).2 i = false) =
      (A \ B) ∪ (B \ A) := by
    ext i
    simp only [signedPermMul, A, B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    cases h1 : (a : SignedPerm n).2 ((b : SignedPerm n).1 i) <;> cases h2 : (b : SignedPerm n).2 i <;> simp [h1, h2]
  have hdisj : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  have h1 : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
  have h2 : (B \ A).card + (A ∩ B).card = B.card := by
    rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter B A
  have hmul_card : negCount (signedPermMul a.1 b.1) = (A \ B).card + (B \ A).card := by
    rw [negCount, hsymm, Finset.card_union_of_disjoint hdisj]
  rcases a.2 with ⟨ka, hka⟩
  rcases b.2 with ⟨kb, hkb⟩
  refine ⟨ka + kb - (A ∩ B).card, ?_⟩
  omega

private lemma even_negCount_inv {n : ℕ} (a : EvenSignedPerm n) :
    Even (negCount (signedPermInv a.1)) := by
  have hcard : negCount (signedPermInv a.1) = negCount a.1 := by
    rw [negCount, negCount]
    refine Finset.card_bij (fun i _ => a.1.1⁻¹ i) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · intro i _ j _ hij; exact a.1.1⁻¹.injective hij
    · intro j hj
      refine ⟨a.1.1 j, ?_, by simp⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change a.1.2 (a.1.1⁻¹ (a.1.1 j)) = false
        simpa using (Finset.mem_filter.mp hj).2⟩
  rw [hcard]
  exact a.2

private lemma card_evenSignedPerm {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (EvenSignedPerm n) = 2 ^ (n - 1) * n.factorial := by
  let i0 : Fin n := ⟨0, hn⟩
  let flip : SignedPerm n → SignedPerm n := fun w => (w.1, Function.update w.2 i0 (!(w.2 i0)))
  have hflip_inv : ∀ w, flip (flip w) = w := by
    intro ⟨π, ε⟩
    refine Prod.ext rfl ?_
    ext i
    by_cases hi : i = i0
    · subst hi; simp [flip]
    · simp [flip, hi]
  have hflip_parity : ∀ w, Even (negCount (flip w)) ↔ ¬ Even (negCount w) := by
    intro ⟨π, ε⟩
    let S : Finset (Fin n) := Finset.univ.filter fun i => ε i = false
    let S' : Finset (Fin n) := Finset.univ.filter fun i => Function.update ε i0 (!(ε i0)) i = false
    change Even S'.card ↔ ¬ Even S.card
    cases h0 : ε i0
    · have heq : S' = S.erase i0 := by
        ext i
        simp only [S', S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i = i0
        · subst hi; simp [h0]
        · simp [hi]
      have hmem : i0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
      have hcard : S'.card = S.card - 1 := by
        rw [heq]; exact Finset.card_erase_of_mem hmem
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i0, hmem⟩
      rw [hcard]
      constructor
      · rintro ⟨k, hk⟩ ⟨m, hm⟩; omega
      · intro hnot
        rcases Nat.even_or_odd S.card with he | ⟨k, hk⟩
        · exact absurd he hnot
        · exact ⟨k, by omega⟩
    · have heq : S' = insert i0 S := by
        ext i
        simp only [S', S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i = i0
        · subst hi; simp [h0]
        · simp [hi]
      have hnotmem : i0 ∉ S := by simp [S, h0]
      have hcard : S'.card = S.card + 1 := by
        rw [heq]; exact Finset.card_insert_of_notMem hnotmem
      rw [hcard]
      constructor
      · rintro ⟨k, hk⟩ ⟨m, hm⟩; omega
      · intro hnot
        rcases Nat.even_or_odd S.card with he | ⟨k, hk⟩
        · exact absurd he hnot
        · exact ⟨k + 1, by omega⟩
  let eOdd : EvenSignedPerm n ≃ { w : SignedPerm n // ¬ Even (negCount w) } :=
    { toFun := fun ⟨w, hw⟩ => ⟨flip w, (hflip_parity (flip w)).mp (by rw [hflip_inv]; exact hw)⟩
      invFun := fun ⟨w, hw⟩ => ⟨flip w, (hflip_parity w).mpr hw⟩
      left_inv := fun ⟨w, _⟩ => Subtype.ext (hflip_inv w)
      right_inv := fun ⟨w, _⟩ => Subtype.ext (hflip_inv w) }
  let eSum : SignedPerm n ≃ EvenSignedPerm n ⊕ { w : SignedPerm n // ¬ Even (negCount w) } :=
    (Equiv.sumCompl (fun w : SignedPerm n => Even (negCount w))).symm
  have h2 : Nat.card (SignedPerm n) = 2 * Nat.card (EvenSignedPerm n) := by
    rw [Nat.card_congr eSum, Nat.card_sum, Nat.card_congr eOdd.symm, two_mul]
  rw [card_signedPerm] at h2
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_comm]
  rw [hpow, mul_assoc] at h2
  omega

private lemma finite_sybt (n : ℕ) (sh₁ sh₂ : List ℕ) (hsh₁ : IsYoungShape sh₁)
    (hsh₂ : IsYoungShape sh₂) (hsum : sh₁.sum + sh₂.sum = n) :
    Finite (SYBT n sh₁ sh₂) := by
  have : Finite (Σ p : Bipartition n, SYBT n p.1.1 p.1.2 × SYBT n p.1.1 p.1.2) :=
    Finite.of_equiv (SignedPerm n) (rskB n)
  refine Finite.of_injective
    (fun P : SYBT n sh₁ sh₂ =>
      (⟨⟨(sh₁, sh₂), hsh₁, hsh₂, hsum⟩, P, P⟩ :
        Σ p : Bipartition n, SYBT n p.1.1 p.1.2 × SYBT n p.1.1 p.1.2)) ?_
  intro P₁ P₂ h
  have h2 := eq_of_heq (Sigma.mk.inj h).2
  exact (Prod.mk.inj h2).1

private lemma finite_youngShape_le (n : ℕ) :
    Finite { sh : List ℕ // IsYoungShape sh ∧ sh.sum ≤ n } := by
  have hlen_le : ∀ l : List ℕ, (∀ r ∈ l, 0 < r) → l.length ≤ l.sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      have ha : 0 < a := hl a (by simp)
      have ht : t.length ≤ t.sum := ih (fun r hr => hl r (by simp [hr]))
      simp; omega
  have hmem_le : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.sum := by
    intro l x hx
    induction l with
    | nil => cases hx
    | cons a t ih =>
      simp only [List.mem_cons, List.sum_cons] at hx ⊢
      rcases hx with rfl | ht
      · omega
      · have := ih ht; omega
  let f : { sh : List ℕ // IsYoungShape sh ∧ sh.sum ≤ n } →
      Fin (n + 1) × (Fin n → Fin (n + 1)) := fun ⟨sh, hsh, hle⟩ =>
    have hlen : sh.length ≤ sh.sum := hlen_le sh hsh.2
    (⟨sh.length, by omega⟩, fun i =>
      if hi : i.1 < sh.length then
        ⟨sh[i.1]'hi, by
          have hmem : sh[i.1]'hi ≤ sh.sum := hmem_le sh _ (List.getElem_mem hi)
          omega⟩
      else ⟨0, by omega⟩)
  refine Finite.of_injective f ?_
  rintro ⟨sh₁, hsh₁, hle₁⟩ ⟨sh₂, hsh₂, hle₂⟩ h
  have hlen_eq : sh₁.length = sh₂.length := congrArg (fun x => x.1.1) h
  have hlen1 : sh₁.length ≤ n := le_trans (hlen_le sh₁ hsh₁.2) hle₁
  apply Subtype.ext
  apply List.ext_getElem hlen_eq
  intro i hi1 hi2
  have hfi := congrArg (fun x => (x.2 ⟨i, by omega⟩).1) h
  dsimp only [f] at hfi
  simp only [hi1, hi2, ↓reduceDIte] at hfi
  exact hfi

private lemma finite_bipartition (n : ℕ) : Finite (Bipartition n) := by
  have := finite_youngShape_le n
  let f : Bipartition n →
      { sh : List ℕ // IsYoungShape sh ∧ sh.sum ≤ n } ×
      { sh : List ℕ // IsYoungShape sh ∧ sh.sum ≤ n } :=
    fun ⟨⟨sh₁, sh₂⟩, h1, h2, hsum⟩ =>
      have hsum' : sh₁.sum + sh₂.sum = n := hsum
      (⟨sh₁, h1, by omega⟩, ⟨sh₂, h2, by omega⟩)
  refine Finite.of_injective f ?_
  rintro ⟨⟨a1, a2⟩, h1a, h2a, hsa⟩ ⟨⟨b1, b2⟩, h1b, h2b, hsb⟩ h
  have h1 : a1 = b1 := congrArg (fun x => x.1.1) h
  have h2 : a2 = b2 := congrArg (fun x => x.2.1) h
  subst h1; subst h2; rfl

private def swapSYBT {n : ℕ} {sh₁ sh₂ : List ℕ} : SYBT n sh₁ sh₂ ≃ SYBT n sh₂ sh₁ where
  toFun := fun ⟨⟨T₁, T₂⟩, h⟩ =>
    ⟨(T₂, T₁), by
      rcases h with ⟨S₁, S₂, hdisj, hunion, h1, h2⟩
      exact ⟨S₂, S₁, hdisj.symm, by rw [Finset.union_comm]; exact hunion, h2, h1⟩⟩
  invFun := fun ⟨⟨T₁, T₂⟩, h⟩ =>
    ⟨(T₂, T₁), by
      rcases h with ⟨S₁, S₂, hdisj, hunion, h1, h2⟩
      exact ⟨S₂, S₁, hdisj.symm, by rw [Finset.union_comm]; exact hunion, h2, h1⟩⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl

private lemma card_sybtPlus {n : ℕ} (hn : 1 ≤ n) (sh : List ℕ)
    (hsh : IsYoungShape sh) (hsum : 2 * sh.sum = n) :
    2 * Nat.card (SYBTPlus n sh) = Nat.card (SYBT n sh sh) := by
  have : Finite (SYBT n sh sh) := finite_sybt n sh sh hsh hsh (by omega)
  have h0_iff : ∀ P : SYBT n sh sh, 0 ∈ P.1.1.flatten ↔ 0 ∉ P.1.2.flatten := by
    rintro ⟨⟨T₁, T₂⟩, S₁, S₂, hdisj, hunion, h1, h2⟩
    have h0 : 0 ∈ S₁ ∪ S₂ := by rw [hunion]; exact Finset.mem_range.mpr hn
    rw [h1.2.2.2.2 0, h2.2.2.2.2 0]
    constructor
    · intro h01 h02; exact Finset.disjoint_left.mp hdisj h01 h02
    · intro hnot; rcases Finset.mem_union.mp h0 with h01 | h02
      · exact h01
      · exact absurd h02 hnot
  let eCompl : SYBTPlus n sh ≃ { P : SYBT n sh sh // 0 ∉ P.1.1.flatten } :=
    { toFun := fun ⟨P, hP⟩ => ⟨swapSYBT P, (h0_iff P).mp hP⟩
      invFun := fun ⟨P, hP⟩ => ⟨swapSYBT P, by
        by_contra hnot
        exact hP ((h0_iff P).mpr hnot)⟩
      left_inv := fun ⟨P, _⟩ => Subtype.ext ((swapSYBT (n := n) (sh₁ := sh) (sh₂ := sh)).left_inv P)
      right_inv := fun ⟨P, _⟩ => Subtype.ext ((swapSYBT (n := n) (sh₁ := sh) (sh₂ := sh)).right_inv P) }
  let eSum : SYBT n sh sh ≃ SYBTPlus n sh ⊕ { P : SYBT n sh sh // 0 ∉ P.1.1.flatten } :=
    (Equiv.sumCompl (fun P : SYBT n sh sh => 0 ∈ P.1.1.flatten)).symm
  rw [Nat.card_congr eSum, Nat.card_sum, Nat.card_congr eCompl.symm, two_mul]

private lemma list_nat_lt_trichotomy (a b : List ℕ) : a < b ∨ a = b ∨ b < a := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact Or.inr (Or.inl rfl)
    | cons y ys => exact Or.inl List.Lex.nil
  | cons x xs ih =>
    cases b with
    | nil => exact Or.inr (Or.inr List.Lex.nil)
    | cons y ys =>
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · exact Or.inl (List.Lex.rel hlt)
      · rcases ih ys with h1 | rfl | h2
        · exact Or.inl (List.Lex.cons h1)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (List.Lex.cons h2))
      · exact Or.inr (Or.inr (List.Lex.rel hgt))

private lemma list_nat_lt_irrefl (a : List ℕ) : ¬ (a < a) := by
  induction a with
  | nil => intro h; cases h
  | cons x xs ih =>
    intro h
    cases h with
    | rel hlt => exact lt_irrefl x hlt
    | cons hxs => exact ih hxs

private lemma list_nat_lt_asymm {a b : List ℕ} (h : a < b) : ¬ (b < a) := by
  induction h with
  | nil => intro h2; cases h2
  | rel hlt =>
    intro h2
    cases h2 with
    | rel hgt => exact lt_asymm hlt hgt
    | cons _ => exact lt_irrefl _ hlt
  | cons _ ih =>
    intro h2
    cases h2 with
    | rel hgt => exact lt_irrefl _ hgt
    | cons h2' => exact ih h2'

private lemma clifford_equiv {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (EvenSignedPerm n ≃ CliffordPairs n) := by
  classical
  have : Finite (Bipartition n) := finite_bipartition n
  let _ : Fintype (Bipartition n) := Fintype.ofFinite (Bipartition n)
  let _ : ∀ p : Bipartition n, Fintype (SYBT n p.1.1 p.1.2) := fun p =>
    have : Finite (SYBT n p.1.1 p.1.2) := finite_sybt n p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2
    Fintype.ofFinite (SYBT n p.1.1 p.1.2)
  let B_lt := { p : List ℕ × List ℕ //
      IsYoungShape p.1 ∧ IsYoungShape p.2 ∧ p.1.sum + p.2.sum = n ∧ p.1 < p.2 }
  let B_eq := { sh : List ℕ // IsYoungShape sh ∧ 2 * sh.sum = n }
  have : Finite B_lt := by
    refine Finite.of_injective
      (fun p : B_lt => (⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1⟩ : Bipartition n)) ?_
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    exact Subtype.ext (congrArg (fun x : Bipartition n => x.1) h)
  let _ : Fintype B_lt := Fintype.ofFinite B_lt
  have : Finite B_eq := by
    refine Finite.of_injective
      (fun sh : B_eq => (⟨(sh.1, sh.1), sh.2.1, sh.2.1, by have := sh.2.2; dsimp only; omega⟩ : Bipartition n)) ?_
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    exact Subtype.ext (congrArg (fun x : Bipartition n => x.1.1) h)
  let _ : Fintype B_eq := Fintype.ofFinite B_eq
  let _ : ∀ p : B_lt, Fintype (SYBT n p.1.1 p.1.2) := fun p =>
    have : Finite (SYBT n p.1.1 p.1.2) := finite_sybt n p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1
    Fintype.ofFinite (SYBT n p.1.1 p.1.2)
  let _ : ∀ sh : B_eq, Fintype (SYBT n sh.1 sh.1) := fun sh =>
    have : Finite (SYBT n sh.1 sh.1) := finite_sybt n sh.1 sh.1 sh.2.1 sh.2.1 (by have := sh.2.2; omega)
    Fintype.ofFinite (SYBT n sh.1 sh.1)
  let _ : ∀ sh : B_eq, Fintype (SYBTPlus n sh.1) := fun sh =>
    Fintype.ofFinite (SYBTPlus n sh.1)
  let L : Finset (Bipartition n) := Finset.univ.filter fun p => p.1.1 < p.1.2
  let G : Finset (Bipartition n) := Finset.univ.filter fun p => p.1.2 < p.1.1
  let E : Finset (Bipartition n) := Finset.univ.filter fun p => p.1.1 = p.1.2
  have hdisj_LG : Disjoint L G := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2; exact list_nat_lt_asymm h1 h2
  have hdisj_LE : Disjoint L E := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2; rw [h2] at h1; exact list_nat_lt_irrefl _ h1
  have hdisj_GE : Disjoint G E := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2; rw [h2] at h1; exact list_nat_lt_irrefl _ h1
  have hunion : L ∪ G ∪ E = Finset.univ := by
    ext p
    simp only [L, G, E, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases list_nat_lt_trichotomy p.1.1 p.1.2 with h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inr h2
    · exact Or.inl (Or.inr h3)
  let f : Bipartition n → ℕ := fun p => Nat.card (SYBT n p.1.1 p.1.2 × SYBT n p.1.1 p.1.2)
  have hB_card : Fintype.card (SignedPerm n) =
      (∑ p ∈ L, f p) + (∑ p ∈ G, f p) + (∑ p ∈ E, f p) := by
    rw [Fintype.card_congr (rskB n), Fintype.card_sigma, ← hunion]
    have hcongr : ∀ p : Bipartition n,
        Fintype.card (SYBT n p.1.1 p.1.2 × SYBT n p.1.1 p.1.2) = f p := fun p =>
      (Nat.card_eq_fintype_card (α := SYBT n p.1.1 p.1.2 × SYBT n p.1.1 p.1.2)).symm
    simp only [hcongr]
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_LE, hdisj_GE⟩)]
    rw [Finset.sum_union hdisj_LG]
  have hG_eq_L : ∑ p ∈ G, f p = ∑ p ∈ L, f p := by
    refine Finset.sum_bij (fun p _ => ⟨(p.1.2, p.1.1), p.2.2.1, p.2.1, by have := p.2.2.2; dsimp only; omega⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [G, L, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p1 _ p2 _ h
      apply Subtype.ext
      exact Prod.ext (congrArg (fun x : Bipartition n => x.1.2) h)
        (congrArg (fun x : Bipartition n => x.1.1) h)
    · intro q hq
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨⟨(q.1.2, q.1.1), q.2.2.1, q.2.1, by have := q.2.2.2; dsimp only; omega⟩, ?_, ?_⟩
      · simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]; exact hq
      · rfl
    · intro p _
      exact Nat.card_congr (Equiv.prodCongr swapSYBT swapSYBT)
  have hL_eq : ∑ p ∈ L, f p =
      Fintype.card (Σ p : B_lt, SYBT n p.1.1 p.1.2 × SYBT n p.1.1 p.1.2) := by
    rw [Fintype.card_sigma]
    symm
    refine Finset.sum_bij (fun p _ => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1⟩) ?_ ?_ ?_ ?_
    · intro p _
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]; exact p.2.2.2.2
    · intro p1 _ p2 _ h
      exact Subtype.ext (congrArg (fun x : Bipartition n => x.1) h)
    · intro q hq
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨⟨q.1, q.2.1, q.2.2.1, q.2.2.2, hq⟩, Finset.mem_univ _, rfl⟩
    · intro p _
      exact (Nat.card_eq_fintype_card (α := SYBT n p.1.1 p.1.2 × SYBT n p.1.1 p.1.2)).symm
  have hE_eq : ∑ p ∈ E, f p =
      2 * Fintype.card (Σ sh : B_eq, Bool × (SYBTPlus n sh.1 × SYBTPlus n sh.1)) := by
    rw [Fintype.card_sigma, two_mul, ← Finset.sum_add_distrib]
    symm
    refine Finset.sum_bij (fun sh _ => ⟨(sh.1, sh.1), sh.2.1, sh.2.1, by have := sh.2.2; dsimp only; omega⟩) ?_ ?_ ?_ ?_
    · intro sh _
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
    · intro s1 _ s2 _ h
      exact Subtype.ext (congrArg (fun x : Bipartition n => x.1.1) h)
    · intro q hq
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have h2s : 2 * q.1.1.sum = n := by
        have := q.2.2.2; rw [← hq] at this; omega
      refine ⟨⟨q.1.1, q.2.1, h2s⟩, Finset.mem_univ _, ?_⟩
      apply Subtype.ext
      exact Prod.ext rfl hq
    · intro sh _
      dsimp only [f]
      have hplus := card_sybtPlus hn sh.1 sh.2.1 sh.2.2
      rw [Nat.card_prod, ← hplus]
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
        ← Nat.card_eq_fintype_card (α := SYBTPlus n sh.1)]
      set m := Nat.card (SYBTPlus n sh.1)
      calc 2 * (m * m) + 2 * (m * m) = (2 + 2) * (m * m) := by rw [← add_mul]
        _ = (2 * 2) * (m * m) := rfl
        _ = (2 * m) * (2 * m) := by rw [mul_mul_mul_comm]
  have hClifford_card : 2 * Fintype.card (CliffordPairs n) = Fintype.card (SignedPerm n) := by
    rw [hB_card, hG_eq_L, hL_eq, hE_eq]
    change 2 * Fintype.card
      ((Σ p : B_lt, SYBT n p.1.1 p.1.2 × SYBT n p.1.1 p.1.2) ⊕
       (Σ sh : B_eq, Bool × (SYBTPlus n sh.1 × SYBTPlus n sh.1))) = _
    rw [Fintype.card_sum]
    omega
  have hEven_card : 2 * Fintype.card (EvenSignedPerm n) = Fintype.card (SignedPerm n) := by
    have h1 : Fintype.card (SignedPerm n) = 2 ^ n * n.factorial := by
      simpa only [Nat.card_eq_fintype_card] using card_signedPerm n
    have h2 : Fintype.card (EvenSignedPerm n) = 2 ^ (n - 1) * n.factorial := by
      simpa only [Nat.card_eq_fintype_card] using card_evenSignedPerm hn
    rw [h1, h2]
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_comm]
    rw [hpow, mul_assoc]
  exact ⟨Fintype.equivOfCardEq (by omega)⟩

end OMA_mo_301569_Proof

theorem OMA.solution : type_of% @OMA.S_mo_301569.main := by
  refine ⟨fun n => ⟨OMA_mo_301569_Proof.rskA n⟩,
    fun n => ⟨⟨OMA_mo_301569_Proof.rskB n⟩, OMA_mo_301569_Proof.card_signedPerm n⟩,
    fun n => ⟨OMA_mo_301569_Proof.even_negCount_mul,
      OMA_mo_301569_Proof.even_negCount_inv,
      OMA_mo_301569_Proof.card_evenSignedPerm,
      ⟨OMA_mo_301569_Proof.rskD n⟩⟩,
    fun n hn => ⟨fun sh hsh hsum => OMA_mo_301569_Proof.card_sybtPlus hn sh hsh hsum,
      OMA_mo_301569_Proof.clifford_equiv hn⟩⟩
