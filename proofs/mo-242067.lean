import OMAStatements.S_mo_242067
import Mathlib

/-!
# mo-242067: characterizing the RSK correspondence

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/242067

Proof sketch.
* `rsk` is a bijection from words onto pairs of tableaux (forward: row bumping keeps
  semistandardness; injectivity and surjectivity: reverse bumping from the corner holding the
  largest recording entry).
* Recording tableau, suffix convention: pad `w` on the right by `n^k (n-1)^{2k} ... 1^{nk}` with
  `k = |w|`; the padded word is Yamanouchi, so `f` agrees with `rsk` there, and both recording
  tableaux of `w` sit inside the same standard tableau with the same entries, hence coincide.
* Two letters: a semistandard tableau is determined by its shape and content.
* Three letters: swap the words `132` and `231` (same recording tableau, different insertion
  tableau, neither is Yamanouchi).
* Initial-segment convention, two letters: swap the leading blocks `122` and `221`.
-/

namespace OMA.P242067

open OMA.S_mo_242067

/-! ### Index helpers -/

theorem get_lt : ∀ {l : List ℕ} {j a : ℕ}, l[j]? = some a → j < l.length
  | [], j, a, h => by simp at h
  | b :: l, 0, a, _ => by simp
  | b :: l, j + 1, a, h => by
    have := get_lt (l := l) (j := j) (a := a) (by simpa using h)
    simp only [List.length_cons]; omega

theorem get_mem {α : Type} : ∀ {l : List α} {j : ℕ} {a : α}, l[j]? = some a → a ∈ l
  | [], j, a, h => by simp at h
  | b :: l, 0, a, h => by simp at h; simp [h]
  | b :: l, j + 1, a, h => by
    have := get_mem (l := l) (j := j) (a := a) (by simpa using h)
    simp [this]

theorem mem_get {α : Type} : ∀ {l : List α} {a : α}, a ∈ l → ∃ i : ℕ, l[i]? = some a
  | [], a, h => by simp at h
  | b :: l, a, h => by
    rcases List.mem_cons.1 h with h | h
    · exact ⟨0, by simp [h]⟩
    · obtain ⟨i, hi⟩ := mem_get h
      exact ⟨i + 1, by simpa using hi⟩

theorem lt_get {l : List ℕ} {j : ℕ} (h : j < l.length) : ∃ a, l[j]? = some a :=
  ⟨l[j], List.getElem?_eq_getElem h⟩

theorem ge_get : ∀ {l : List ℕ} {j : ℕ}, l.length ≤ j → l[j]? = none
  | [], j, _ => by simp
  | b :: l, 0, h => by simp at h
  | b :: l, j + 1, h => by
    have := ge_get (l := l) (j := j) (by simpa using h)
    simpa using this

theorem get_mid : ∀ (l r : List ℕ) (y j : ℕ),
    (l ++ y :: r)[j]? =
      if j < l.length then l[j]? else if j = l.length then some y else r[j - l.length - 1]?
  | [], r, y, 0 => by simp
  | [], r, y, j + 1 => by simp
  | a :: l, r, y, 0 => by simp
  | a :: l, r, y, j + 1 => by
    have := get_mid l r y j
    simpa using this

theorem get_app_left : ∀ {l : List ℕ} (r : List ℕ) {j a : ℕ},
    l[j]? = some a → (l ++ r)[j]? = some a
  | [], r, j, a, h => by simp at h
  | b :: l, r, 0, a, h => by simpa using h
  | b :: l, r, j + 1, a, h => by
    have := get_app_left r (l := l) (j := j) (a := a) (by simpa using h)
    simpa using this

theorem repl_get {l r : List ℕ} {x y j a : ℕ} (hxy : x ≤ y) (h : (l ++ y :: r)[j]? = some a) :
    ∃ a', (l ++ x :: r)[j]? = some a' ∧ a' ≤ a := by
  rw [get_mid] at h ⊢
  by_cases h1 : j < l.length
  · rw [if_pos h1] at h ⊢; exact ⟨a, h, le_refl _⟩
  · rw [if_neg h1] at h ⊢
    by_cases h2 : j = l.length
    · rw [if_pos h2] at h ⊢
      exact ⟨x, rfl, by have := Option.some.inj h; omega⟩
    · rw [if_neg h2] at h ⊢; exact ⟨a, h, le_refl _⟩

theorem repl_or {l r : List ℕ} {y j b : ℕ} (y2 : ℕ) (h : (l ++ y :: r)[j]? = some b) :
    (j = l.length ∧ b = y) ∨ (l ++ y2 :: r)[j]? = some b := by
  rw [get_mid] at h ⊢
  by_cases h1 : j < l.length
  · rw [if_pos h1] at h ⊢; exact Or.inr h
  · rw [if_neg h1] at h ⊢
    by_cases h2 : j = l.length
    · rw [if_pos h2] at h
      exact Or.inl ⟨h2, (Option.some.inj h).symm⟩
    · rw [if_neg h2] at h ⊢; exact Or.inr h

theorem low_get {l : List ℕ} (r : List ℕ) {x j : ℕ} (hl : ∀ z ∈ l, z ≤ x) (hj : j ≤ l.length) :
    ∃ a', (l ++ x :: r)[j]? = some a' ∧ a' ≤ x := by
  rw [get_mid]
  by_cases h1 : j < l.length
  · rw [if_pos h1]
    obtain ⟨a, ha⟩ := lt_get h1
    exact ⟨a, ha, hl a (get_mem ha)⟩
  · rw [if_neg h1, if_pos (by omega)]
    exact ⟨x, rfl, le_refl _⟩

theorem sorted_mid {l r : List ℕ} {y : ℕ} :
    (l ++ y :: r).Pairwise (· ≤ ·) ↔
      l.Pairwise (· ≤ ·) ∧ r.Pairwise (· ≤ ·) ∧ (∀ z ∈ l, z ≤ y) ∧ (∀ z ∈ r, y ≤ z) := by
  rw [List.pairwise_append, List.pairwise_cons]
  constructor
  · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
    exact ⟨h1, h3, fun z hz => h4 z hz y (by simp), h2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, ⟨h4, h2⟩, ?_⟩
    intro a ha b hb
    rcases List.mem_cons.1 hb with hb | hb
    · rw [hb]; exact h3 a ha
    · exact le_trans (h3 a ha) (h4 b hb)

theorem sorted_snoc {l : List ℕ} {x : ℕ} :
    (l ++ [x]).Pairwise (· ≤ ·) ↔ l.Pairwise (· ≤ ·) ∧ (∀ z ∈ l, z ≤ x) := by
  rw [sorted_mid]
  constructor
  · rintro ⟨h1, _, h3, _⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨h1, List.Pairwise.nil, h3, by simp⟩

/-! ### Column condition -/

abbrev Bel (u l : List ℕ) : Prop :=
  ∀ (j b : ℕ), l[j]? = some b → ∃ a : ℕ, u[j]? = some a ∧ a < b

theorem bel_len {u l : List ℕ} (H : Bel u l) : l.length ≤ u.length := by
  by_contra hc
  obtain ⟨c, hc'⟩ := lt_get (show u.length < l.length by omega)
  obtain ⟨a, ha, _⟩ := H _ _ hc'
  have := get_lt ha
  omega

theorem bel_append {u l : List ℕ} (x : ℕ) (H : Bel u l) : Bel (u ++ [x]) l :=
  fun j b hb => let ⟨a, ha, hlt⟩ := H j b hb; ⟨a, get_app_left _ ha, hlt⟩

theorem bel_init {u l t : List ℕ} (H : Bel u (l ++ t)) : Bel u l :=
  fun j b hb => H j b (get_app_left _ hb)

theorem ss_nil : semistandard [] := by
  refine ⟨by simp, ?_⟩
  intro i u l h
  simp at h

theorem ss_cons (row : List ℕ) (rest : Tableau) :
    semistandard (row :: rest) ↔
      (row ≠ [] ∧ row.Pairwise (· ≤ ·)) ∧ (∀ h, rest.head? = some h → Bel row h) ∧
        semistandard rest := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1 row (by simp), ?_, ⟨fun r hr => h1 r (by simp [hr]), ?_⟩⟩
    · intro h hh
      cases rest with
      | nil => simp at hh
      | cons h' t =>
        simp at hh
        subst hh
        have H := h2 0 row h' (by simp) (by simp)
        intro j b hb
        have hj := get_lt hb
        obtain ⟨a, ha⟩ := lt_get (show j < row.length by omega)
        exact ⟨a, ha, H.2 j a b ha hb⟩
    · intro i u l hu hl
      exact h2 (i + 1) u l (by simpa using hu) (by simpa using hl)
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.1 hr with hr | hr
      · rw [hr]; exact h1
      · exact h3 r hr
    · intro i u l hu hl
      cases i with
      | zero =>
        simp at hu
        subst hu
        cases rest with
        | nil => simp at hl
        | cons h' t =>
          simp at hl
          subst hl
          have H := h2 _ rfl
          refine ⟨bel_len H, ?_⟩
          intro j a b ha hb
          obtain ⟨a', ha', hlt⟩ := H j b hb
          rw [ha] at ha'
          have := Option.some.inj ha'
          omega
      | succ i => exact h4 i u l (by simpa using hu) (by simpa using hl)

/-! ### Row insertion -/

theorem insertRow_all (x : ℕ) : ∀ row : List ℕ, (∀ z ∈ row, z ≤ x) →
    insertRow x row = (row ++ [x], none)
  | [], _ => rfl
  | a :: rest, h => by
    have h1 : ¬ x < a := by have := h a (by simp); omega
    have h2 := insertRow_all x rest (fun z hz => h z (by simp [hz]))
    simp [insertRow, h1, h2]

theorem insertRow_mid (x y : ℕ) (r : List ℕ) (hxy : x < y) : ∀ l : List ℕ, (∀ z ∈ l, z ≤ x) →
    insertRow x (l ++ y :: r) = (l ++ x :: r, some y)
  | [], _ => by simp [insertRow, hxy]
  | a :: l, h => by
    have h1 : ¬ x < a := by have := h a (by simp); omega
    have h2 := insertRow_mid x y r hxy l (fun z hz => h z (by simp [hz]))
    simp [insertRow, h1, h2]

theorem insertRow_spec (x : ℕ) : ∀ row : List ℕ,
    ((∀ z ∈ row, z ≤ x) ∧ insertRow x row = (row ++ [x], none)) ∨
    (∃ l y r, row = l ++ y :: r ∧ (∀ z ∈ l, z ≤ x) ∧ x < y ∧
      insertRow x row = (l ++ x :: r, some y))
  | [] => Or.inl ⟨by simp, rfl⟩
  | a :: rest => by
    by_cases h : x < a
    · right
      exact ⟨[], a, rest, rfl, by simp, h, insertRow_mid x a rest h [] (by simp)⟩
    · rcases insertRow_spec x rest with ⟨h1, _⟩ | ⟨l, y, r, h1, h2, h3, _⟩
      · left
        have hall : ∀ z ∈ a :: rest, z ≤ x := by
          intro z hz
          rcases List.mem_cons.1 hz with hz | hz
          · omega
          · exact h1 z hz
        exact ⟨hall, insertRow_all x _ hall⟩
      · right
        have hall : ∀ z ∈ a :: l, z ≤ x := by
          intro z hz
          rcases List.mem_cons.1 hz with hz | hz
          · omega
          · exact h2 z hz
        exact ⟨a :: l, y, r, by simp [h1], hall, h3, by
          have := insertRow_mid x y r h3 (a :: l) hall
          simpa [h1] using this⟩

theorem il_nil (x : ℕ) : insertLetter x [] = ([[x]], 0) := rfl

theorem il_none {x : ℕ} {row new : List ℕ} (rest : Tableau) (h : insertRow x row = (new, none)) :
    insertLetter x (row :: rest) = (new :: rest, 0) := by
  simp [insertLetter, h]

theorem il_some {x y : ℕ} {row new : List ℕ} (rest : Tableau)
    (h : insertRow x row = (new, some y)) :
    insertLetter x (row :: rest) =
      (new :: (insertLetter y rest).1, (insertLetter y rest).2 + 1) := by
  rcases hh : insertLetter y rest with ⟨t, i⟩
  simp [insertLetter, h, hh]

theorem no_big {l r row2 : List ℕ} {y c : ℕ} (hb : Bel (l ++ y :: r) row2)
    (hc : row2[l.length]? = some c) : y < c := by
  obtain ⟨a, ha, hlt⟩ := hb _ _ hc
  rw [get_mid, if_neg (lt_irrefl _), if_pos rfl] at ha
  have := Option.some.inj ha
  omega

theorem bump_bel_none {l r row2 : List ℕ} {x y : ℕ} (hb : Bel (l ++ y :: r) row2)
    (hl : ∀ z ∈ l, z ≤ x) (hxy : x < y) (g1 : ∀ z ∈ row2, z ≤ y) :
    Bel (l ++ x :: r) (row2 ++ [y]) := by
  have hlen : row2.length ≤ l.length := by
    by_contra hc
    obtain ⟨c, hc'⟩ := lt_get (show l.length < row2.length by omega)
    have h1 := no_big hb hc'
    have h2 := g1 c (get_mem hc')
    omega
  intro j b hjb
  rw [get_mid] at hjb
  by_cases h1 : j < row2.length
  · rw [if_pos h1] at hjb
    obtain ⟨a, ha, hab⟩ := hb j b hjb
    obtain ⟨a', ha', hle⟩ := repl_get (le_of_lt hxy) ha
    exact ⟨a', ha', by omega⟩
  · rw [if_neg h1] at hjb
    by_cases h2 : j = row2.length
    · rw [if_pos h2] at hjb
      obtain ⟨a', ha', hle⟩ := low_get r hl (show j ≤ l.length by omega)
      exact ⟨a', ha', by have := Option.some.inj hjb; omega⟩
    · rw [if_neg h2] at hjb
      simp at hjb

theorem bump_bel_some {l r l2 r2 : List ℕ} {x y y2 : ℕ}
    (hb : Bel (l ++ y :: r) (l2 ++ y2 :: r2))
    (hl : ∀ z ∈ l, z ≤ x) (hxy : x < y) (g1 : ∀ z ∈ l2, z ≤ y) :
    Bel (l ++ x :: r) (l2 ++ y :: r2) := by
  have hlen : l2.length ≤ l.length := by
    by_contra hc
    obtain ⟨c, hc'⟩ := lt_get (show l.length < l2.length by omega)
    have h1 := no_big hb (get_app_left _ hc')
    have h2 := g1 c (get_mem hc')
    omega
  intro j b hjb
  rcases repl_or y2 hjb with ⟨h1, h2⟩ | h
  · obtain ⟨a', ha', hle⟩ := low_get r hl (show j ≤ l.length by omega)
    exact ⟨a', ha', by omega⟩
  · obtain ⟨a, ha, hab⟩ := hb j b h
    obtain ⟨a', ha', hle⟩ := repl_get (le_of_lt hxy) ha
    exact ⟨a', ha', by omega⟩

theorem ss_single (x : ℕ) : semistandard [[x]] := by
  rw [ss_cons]
  exact ⟨⟨by simp, by simp⟩, by simp, ss_nil⟩

theorem ss_insert : ∀ (p : Tableau) (x : ℕ), semistandard p → semistandard (insertLetter x p).1
  | [], x, _ => ss_single x
  | row :: rest, x, hp => by
    rw [ss_cons] at hp
    obtain ⟨⟨hne, hsort⟩, hbel, hrest⟩ := hp
    rcases insertRow_spec x row with ⟨h1, h2⟩ | ⟨l, y, r, h1, h2, h3, h4⟩
    · rw [il_none rest h2, ss_cons]
      exact ⟨⟨by simp, sorted_snoc.2 ⟨hsort, h1⟩⟩, fun h hh => bel_append x (hbel h hh), hrest⟩
    · rw [il_some rest h4]
      have ih := ss_insert rest y hrest
      subst h1
      have hs := sorted_mid.1 hsort
      have hs' : (l ++ x :: r).Pairwise (· ≤ ·) :=
        sorted_mid.2 ⟨hs.1, hs.2.1, h2, fun z hz => le_trans (le_of_lt h3) (hs.2.2.2 z hz)⟩
      rw [ss_cons]
      refine ⟨⟨by simp, hs'⟩, ?_, ih⟩
      intro h hh
      cases rest with
      | nil =>
        rw [il_nil] at hh
        simp at hh
        subst hh
        intro j b hjb
        cases j with
        | zero =>
          simp at hjb
          obtain ⟨a', ha', hle⟩ := low_get r h2 (Nat.zero_le _)
          exact ⟨a', ha', by omega⟩
        | succ j => simp at hjb
      | cons row2 rest2 =>
        have hb := hbel row2 rfl
        rcases insertRow_spec y row2 with ⟨g1, g2⟩ | ⟨l2, y2, r2, g1, g2, g3, g4⟩
        · rw [il_none rest2 g2] at hh
          simp at hh
          subst hh
          exact bump_bel_none hb h2 h3 g1
        · rw [il_some rest2 g4] at hh
          simp at hh
          subst hh
          subst g1
          exact bump_bel_some hb h2 h3 g2

/-! ### Shapes, contents, recording -/

def addCell : ℕ → List ℕ → List ℕ
  | _, [] => [1]
  | 0, a :: s => (a + 1) :: s
  | r + 1, a :: s => a :: addCell r s

theorem rc_nil (L r : ℕ) : recordCell L r [] = [[L]] := by cases r <;> rfl

theorem ac_nil (r : ℕ) : addCell r [] = [1] := by cases r <;> rfl

theorem shape_record (L : ℕ) : ∀ (r : ℕ) (q : Tableau),
    (recordCell L r q).map List.length = addCell r (q.map List.length)
  | r, [] => by rw [rc_nil]; simp [ac_nil]
  | 0, row :: rest => by simp [recordCell, addCell]
  | r + 1, row :: rest => by simp [recordCell, addCell, shape_record L r rest]

theorem shape_insert : ∀ (p : Tableau) (x : ℕ),
    (insertLetter x p).1.map List.length = addCell (insertLetter x p).2 (p.map List.length)
  | [], x => by rw [il_nil]; simp [ac_nil]
  | row :: rest, x => by
    rcases insertRow_spec x row with ⟨h1, h2⟩ | ⟨l, y, r, h1, h2, h3, h4⟩
    · rw [il_none rest h2]; simp [addCell]
    · rw [il_some rest h4]; subst h1; simp [addCell, shape_insert rest y]

theorem idx_le : ∀ (p : Tableau) (x : ℕ), (insertLetter x p).2 ≤ p.length
  | [], x => by rw [il_nil]; simp
  | row :: rest, x => by
    rcases insertRow_spec x row with ⟨h1, h2⟩ | ⟨l, y, r, h1, h2, h3, h4⟩
    · rw [il_none rest h2]; simp
    · rw [il_some rest h4]
      have := idx_le rest y
      simp only [List.length_cons]; omega

theorem perm_insert : ∀ (p : Tableau) (x : ℕ), (insertLetter x p).1.flatten.Perm (x :: p.flatten)
  | [], x => by rw [il_nil]; simp
  | row :: rest, x => by
    rcases insertRow_spec x row with ⟨h1, h2⟩ | ⟨l, y, r, h1, h2, h3, h4⟩
    · rw [il_none rest h2, List.perm_iff_count]
      intro a
      simp only [List.flatten_cons, List.count_append, List.count_cons, List.count_nil]
      split_ifs <;> omega
    · rw [il_some rest h4, List.perm_iff_count]
      intro a
      have ih := (perm_insert rest y).count_eq a
      subst h1
      simp only [List.flatten_cons, List.count_append, List.count_cons] at ih ⊢
      split_ifs at ih ⊢ <;> omega

theorem perm_record (L : ℕ) : ∀ (r : ℕ) (q : Tableau),
    (recordCell L r q).flatten.Perm (L :: q.flatten)
  | r, [] => by rw [rc_nil]; simp
  | 0, row :: rest => by
    show ((row ++ [L]) :: rest).flatten.Perm _
    rw [List.perm_iff_count]
    intro a
    simp only [List.flatten_cons, List.count_append, List.count_cons, List.count_nil]
    split_ifs <;> omega
  | r + 1, row :: rest => by
    show (row :: recordCell L r rest).flatten.Perm _
    rw [List.perm_iff_count]
    intro a
    have ih := (perm_record L r rest).count_eq a
    simp only [List.flatten_cons, List.count_append, List.count_cons] at ih ⊢
    split_ifs at ih ⊢ <;> omega

theorem sub_record (L : ℕ) : ∀ (r : ℕ) (q : Tableau), IsSubtableau q (recordCell L r q)
  | r, [] => by
    intro i j x h
    simp at h
  | 0, row :: rest => by
    intro i j x h
    show ((((row ++ [L]) :: rest)[i]?).bind fun row => row[j]?) = some x
    cases i with
    | zero =>
      have h' : row[j]? = some x := by simpa using h
      have := get_app_left [L] h'
      simpa using this
    | succ i => simpa using h
  | r + 1, row :: rest => by
    intro i j x h
    show (((row :: recordCell L r rest)[i]?).bind fun row => row[j]?) = some x
    cases i with
    | zero => simpa using h
    | succ i =>
      have := sub_record L r rest i j x (by simpa using h)
      simpa using this

def Desc : List ℕ → Prop
  | a :: b :: s => b ≤ a ∧ Desc (b :: s)
  | _ => True

theorem desc_tail {a : ℕ} : ∀ {s : List ℕ}, Desc (a :: s) → Desc s
  | [], _ => by simp [Desc]
  | b :: s, h => by
    simp only [Desc] at h
    exact h.2

theorem ss_desc : ∀ (p : Tableau), semistandard p → Desc (p.map List.length)
  | [], _ => by simp [Desc]
  | [a], _ => by simp [Desc]
  | a :: b :: t, h => by
    rw [ss_cons] at h
    have := ss_desc (b :: t) h.2.2
    have hl := bel_len (h.2.1 b rfl)
    simp only [List.map_cons, Desc] at this ⊢
    exact ⟨hl, this⟩

theorem row_get_zero {row : List ℕ} (hne : row ≠ []) : ∃ a, row[0]? = some a := by
  cases row with
  | nil => exact absurd rfl hne
  | cons a t => exact ⟨a, by simp⟩

theorem ss_record (L : ℕ) : ∀ (q : Tableau) (r : ℕ), semistandard q →
    (∀ e ∈ q.flatten, e < L) → Desc ((recordCell L r q).map List.length) →
    semistandard (recordCell L r q)
  | [], r, _, _, _ => by rw [rc_nil]; exact ss_single L
  | row :: rest, 0, hq, hL, _ => by
    rw [ss_cons] at hq
    obtain ⟨⟨hne, hs⟩, hb, hr⟩ := hq
    show semistandard ((row ++ [L]) :: rest)
    rw [ss_cons]
    refine ⟨⟨by simp, sorted_snoc.2 ⟨hs, fun z hz => le_of_lt (hL z (by simp [hz]))⟩⟩,
      fun h hh => bel_append L (hb h hh), hr⟩
  | row :: rest, k + 1, hq, hL, hd => by
    rw [ss_cons] at hq
    obtain ⟨⟨hne, hs⟩, hb, hr⟩ := hq
    show semistandard (row :: recordCell L k rest)
    have hd' : Desc (row.length :: (recordCell L k rest).map List.length) := hd
    have hL' : ∀ e ∈ rest.flatten, e < L := by
      intro e he
      apply hL e
      rw [List.flatten_cons]
      exact List.mem_append_right _ he
    have hLrow : ∀ e ∈ row, e < L := by
      intro e he
      apply hL e
      rw [List.flatten_cons]
      exact List.mem_append_left _ he
    have ih := ss_record L rest k hr hL' (desc_tail hd')
    rw [ss_cons]
    refine ⟨⟨hne, hs⟩, ?_, ih⟩
    intro h hh
    cases rest with
    | nil =>
      rw [rc_nil] at hh
      simp at hh
      subst hh
      intro j b hjb
      cases j with
      | zero =>
        simp at hjb
        obtain ⟨a, ha⟩ := row_get_zero hne
        exact ⟨a, ha, by have := hLrow a (get_mem ha); omega⟩
      | succ j => simp at hjb
    | cons h' t =>
      have hb' := hb h' rfl
      cases k with
      | zero =>
        have e : recordCell L 0 (h' :: t) = (h' ++ [L]) :: t := rfl
        rw [e] at hh hd'
        simp at hh
        subst hh
        have hlen : h'.length + 1 ≤ row.length := by
          simp only [List.map_cons, Desc, List.length_append, List.length_cons,
            List.length_nil] at hd'
          exact hd'.1
        intro j b hjb
        rw [get_mid] at hjb
        by_cases h1 : j < h'.length
        · rw [if_pos h1] at hjb; exact hb' j b hjb
        · rw [if_neg h1] at hjb
          by_cases h2 : j = h'.length
          · rw [if_pos h2] at hjb
            obtain ⟨a, ha⟩ := lt_get (show j < row.length by omega)
            exact ⟨a, ha, by
              have := Option.some.inj hjb
              have := hLrow a (get_mem ha)
              omega⟩
          · rw [if_neg h2] at hjb
            simp at hjb
      | succ k =>
        have e : recordCell L (k + 1) (h' :: t) = h' :: recordCell L k t := rfl
        rw [e] at hh
        simp at hh
        subst hh
        exact hb'

/-! ### The fold -/

def st (w : List ℕ) : Tableau × Tableau × ℕ :=
  w.foldl (fun (p, q, k) x =>
    let (p', row) := insertLetter x p
    (p', recordCell (k + 1) row q, k + 1)) (([], [], 0) : Tableau × Tableau × ℕ)

theorem rsk_eq (w : List ℕ) : rsk w = ((st w).1, (st w).2.1) := rfl

theorem st_snoc (w : List ℕ) (x : ℕ) :
    st (w ++ [x]) = ((insertLetter x (st w).1).1,
      recordCell ((st w).2.2 + 1) (insertLetter x (st w).1).2 (st w).2.1, (st w).2.2 + 1) := by
  unfold st
  rw [List.foldl_append]
  rfl

theorem st_len (w : List ℕ) : (st w).2.2 = w.length := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w x ih => rw [st_snoc]; simp [ih]

theorem rsk_snoc (w : List ℕ) (x : ℕ) :
    rsk (w ++ [x]) = ((insertLetter x (rsk w).1).1,
      recordCell (w.length + 1) (insertLetter x (rsk w).1).2 (rsk w).2) := by
  rw [rsk_eq, rsk_eq, st_snoc, st_len]

theorem range_snoc : ∀ (n s : ℕ), List.range' s (n + 1) = List.range' s n ++ [s + n]
  | 0, s => by simp
  | n + 1, s => by
    have := range_snoc n (s + 1)
    rw [List.range'_succ, this, List.range'_succ]
    simp
    omega

theorem mem_range_lt {e m : ℕ} (h : e ∈ List.range' 1 m) : 1 ≤ e ∧ e < 1 + m :=
  List.mem_range'_1.1 h

theorem rsk_inv (w : List ℕ) : semistandard (rsk w).1 ∧ semistandard (rsk w).2 ∧
    (rsk w).1.map List.length = (rsk w).2.map List.length ∧ (rsk w).1.flatten.Perm w ∧
    (rsk w).2.flatten.Perm (List.range' 1 w.length) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨ss_nil, ss_nil, rfl, List.Perm.refl _, List.Perm.refl _⟩
  | append_singleton w x ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    rw [rsk_snoc]
    have hP := ss_insert (rsk w).1 x h1
    have hshape : (insertLetter x (rsk w).1).1.map List.length =
        (recordCell (w.length + 1) (insertLetter x (rsk w).1).2 (rsk w).2).map List.length := by
      rw [shape_insert, shape_record, h3]
    refine ⟨hP, ?_, hshape, ?_, ?_⟩
    · apply ss_record _ _ _ h2
      · intro e he
        have := mem_range_lt (h5.mem_iff.1 he)
        omega
      · rw [← hshape]; exact ss_desc _ hP
    · exact ((perm_insert _ x).trans (List.Perm.cons x h4)).trans
        (List.perm_append_singleton x w).symm
    · have e : List.range' 1 (w ++ [x]).length = List.range' 1 w.length ++ [1 + w.length] := by
        rw [List.length_append, List.length_singleton, range_snoc]
      rw [e, show w.length + 1 = 1 + w.length by omega]
      exact ((perm_record _ _ _).trans (List.Perm.cons _ h5)).trans
        (List.perm_append_singleton _ _).symm

/-! ### Injectivity -/

theorem insertRow_inj {row row' : List ℕ} {x y : ℕ} (hs : row.Pairwise (· ≤ ·))
    (hs' : row'.Pairwise (· ≤ ·)) (h : insertRow x row = insertRow y row') :
    x = y ∧ row = row' := by
  have key : ∀ {l r l' r' : List ℕ} {x y b : ℕ}, l ++ x :: r = l' ++ y :: r' →
      (∀ z ∈ r, b ≤ z) → y < b → ¬ l.length < l'.length := by
    intro l r l' r' x y b he hr hy hlt
    have h1 : (l ++ x :: r)[l'.length]? = some y := by
      rw [he, get_mid, if_neg (lt_irrefl _), if_pos rfl]
    rw [get_mid, if_neg (by omega), if_neg (by omega)] at h1
    have := hr y (get_mem h1)
    omega
  rcases insertRow_spec x row with ⟨h1, h2⟩ | ⟨l, b, r, h1, h2, h3, h4⟩
  · rcases insertRow_spec y row' with ⟨g1, g2⟩ | ⟨l', b', r', g1, g2, g3, g4⟩
    · rw [h2, g2] at h
      have h' := (Prod.mk.inj h).1
      obtain ⟨e1, e2⟩ := List.append_inj' h' rfl
      exact ⟨by simpa using e2, e1⟩
    · rw [h2, g4] at h
      have h' := (Prod.mk.inj h).2
      simp at h'
  · rcases insertRow_spec y row' with ⟨g1, g2⟩ | ⟨l', b', r', g1, g2, g3, g4⟩
    · rw [h4, g2] at h
      have h' := (Prod.mk.inj h).2
      simp at h'
    · rw [h4, g4] at h
      obtain ⟨e1, e2⟩ := Prod.mk.inj h
      have e2' : b = b' := Option.some.inj e2
      subst e2'
      subst h1
      subst g1
      have hr := (sorted_mid.1 hs).2.2.2
      have hr' := (sorted_mid.1 hs').2.2.2
      have hlen : l.length = l'.length := by
        have a1 := key e1 hr g3
        have a2 := key e1.symm hr' h3
        omega
      obtain ⟨e3, e4⟩ := List.append_inj e1 hlen
      obtain ⟨e5, e6⟩ := List.cons.inj e4
      exact ⟨e5, by rw [e3, e6]⟩

def RS (p : Tableau) : Prop := ∀ row ∈ p, row ≠ [] ∧ row.Pairwise (· ≤ ·)

theorem rs_tail {row : List ℕ} {rest : Tableau} (h : RS (row :: rest)) : RS rest :=
  fun r hr => h r (by simp [hr])

theorem insertLetter_inj : ∀ (p p' : Tableau) (x y : ℕ), RS p → RS p' →
    insertLetter x p = insertLetter y p' → x = y ∧ p = p'
  | [], [], x, y, _, _, h => by
    rw [il_nil, il_nil] at h
    have := (Prod.mk.inj h).1
    simp at this
    exact ⟨this, rfl⟩
  | [], row' :: rest', x, y, _, hp', h => by
    exfalso
    rw [il_nil] at h
    rcases insertRow_spec y row' with ⟨h1, h2⟩ | ⟨l, b, r, h1, h2, h3, h4⟩
    · rw [il_none rest' h2] at h
      have h3 := (List.cons.inj (Prod.mk.inj h).1).1
      cases row' with
      | nil => exact (hp' [] (by simp)).1 rfl
      | cons a t =>
        have := congrArg List.length h3
        simp at this
    · rw [il_some rest' h4] at h
      have := (Prod.mk.inj h).2
      omega
  | row :: rest, [], x, y, hp, _, h => by
    exfalso
    rw [il_nil] at h
    rcases insertRow_spec x row with ⟨h1, h2⟩ | ⟨l, b, r, h1, h2, h3, h4⟩
    · rw [il_none rest h2] at h
      have h3 := (List.cons.inj (Prod.mk.inj h).1).1
      cases row with
      | nil => exact (hp [] (by simp)).1 rfl
      | cons a t =>
        have := congrArg List.length h3
        simp at this
    · rw [il_some rest h4] at h
      have := (Prod.mk.inj h).2
      omega
  | row :: rest, row' :: rest', x, y, hp, hp', h => by
    have hsr := (hp row (by simp)).2
    have hsr' := (hp' row' (by simp)).2
    rcases insertRow_spec x row with ⟨h1, h2⟩ | ⟨l, b, r, h1, h2, h3, h4⟩
    · rcases insertRow_spec y row' with ⟨g1, g2⟩ | ⟨l', b', r', g1, g2, g3, g4⟩
      · have hh := h
        rw [il_none rest h2, il_none rest' g2] at hh
        obtain ⟨e1, e2⟩ := List.cons.inj (Prod.mk.inj hh).1
        obtain ⟨e3, e4⟩ := List.append_inj' e1 rfl
        exact ⟨by simpa using e4, by rw [e3, e2]⟩
      · rw [il_none rest h2, il_some rest' g4] at h
        have := (Prod.mk.inj h).2
        omega
    · rcases insertRow_spec y row' with ⟨g1, g2⟩ | ⟨l', b', r', g1, g2, g3, g4⟩
      · rw [il_some rest h4, il_none rest' g2] at h
        have := (Prod.mk.inj h).2
        omega
      · have hh := h
        rw [il_some rest h4, il_some rest' g4] at hh
        obtain ⟨e1, e2⟩ := Prod.mk.inj hh
        obtain ⟨e3, e4⟩ := List.cons.inj e1
        have e5 : insertLetter b rest = insertLetter b' rest' :=
          Prod.ext e4 (by omega)
        obtain ⟨e6, e7⟩ := insertLetter_inj rest rest' b b' (rs_tail hp) (rs_tail hp') e5
        have e8 : insertRow x row = insertRow y row' := by rw [h4, g4, e3, e6]
        obtain ⟨e9, e10⟩ := insertRow_inj hsr hsr' e8
        exact ⟨e9, by rw [e10, e7]⟩

def NE (q : Tableau) : Prop := ∀ row ∈ q, row ≠ []

theorem record_inj (L : ℕ) : ∀ (q q' : Tableau) (r r' : ℕ), NE q → NE q' →
    L ∉ q.flatten → L ∉ q'.flatten → r ≤ q.length → r' ≤ q'.length →
    recordCell L r q = recordCell L r' q' → r = r' ∧ q = q'
  | [], [], r, r', _, _, _, _, hr, hr', _ => by
    simp at hr hr'
    exact ⟨by omega, rfl⟩
  | [], row' :: rest', r, 0, _, hn', _, _, _, _, h => by
    exfalso
    rw [rc_nil] at h
    have h3 : [L] = row' ++ [L] := (List.cons.inj h).1
    cases row' with
    | nil => exact hn' [] (by simp) rfl
    | cons a t =>
      have := congrArg List.length h3
      simp at this
  | [], row' :: rest', r, k + 1, _, _, _, hL', _, _, h => by
    exfalso
    rw [rc_nil] at h
    have h3 : [L] = row' := (List.cons.inj h).1
    apply hL'
    rw [List.flatten_cons, ← h3]
    simp
  | row :: rest, [], 0, r', hn, _, _, _, _, _, h => by
    exfalso
    rw [rc_nil] at h
    have h3 : row ++ [L] = [L] := (List.cons.inj h).1
    cases row with
    | nil => exact hn [] (by simp) rfl
    | cons a t =>
      have := congrArg List.length h3
      simp at this
  | row :: rest, [], k + 1, r', _, _, hL, _, _, _, h => by
    exfalso
    rw [rc_nil] at h
    have h3 : row = [L] := (List.cons.inj h).1
    apply hL
    rw [List.flatten_cons, h3]
    simp
  | row :: rest, row' :: rest', 0, 0, _, _, _, _, _, _, h => by
    obtain ⟨e1, e2⟩ := List.cons.inj (show (row ++ [L]) :: rest = (row' ++ [L]) :: rest' from h)
    obtain ⟨e3, _⟩ := List.append_inj' e1 rfl
    exact ⟨rfl, by rw [e3, e2]⟩
  | row :: rest, row' :: rest', 0, k + 1, _, _, _, hL', _, _, h => by
    exfalso
    obtain ⟨e1, _⟩ := List.cons.inj
      (show (row ++ [L]) :: rest = row' :: recordCell L k rest' from h)
    apply hL'
    rw [List.flatten_cons, ← e1]
    simp
  | row :: rest, row' :: rest', k + 1, 0, _, _, hL, _, _, _, h => by
    exfalso
    obtain ⟨e1, _⟩ := List.cons.inj
      (show row :: recordCell L k rest = (row' ++ [L]) :: rest' from h)
    apply hL
    rw [List.flatten_cons, e1]
    simp
  | row :: rest, row' :: rest', k + 1, k' + 1, hn, hn', hL, hL', hr, hr', h => by
    obtain ⟨e1, e2⟩ := List.cons.inj
      (show row :: recordCell L k rest = row' :: recordCell L k' rest' from h)
    have hLr : L ∉ rest.flatten := fun hm => hL (by
      rw [List.flatten_cons]; exact List.mem_append_right _ hm)
    have hLr' : L ∉ rest'.flatten := fun hm => hL' (by
      rw [List.flatten_cons]; exact List.mem_append_right _ hm)
    obtain ⟨e3, e4⟩ := record_inj L rest rest' k k' (fun r hr => hn r (by simp [hr]))
      (fun r hr => hn' r (by simp [hr])) hLr hLr'
      (by simp only [List.length_cons] at hr; omega)
      (by simp only [List.length_cons] at hr'; omega) e2
    exact ⟨by omega, by rw [e1, e4]⟩

theorem map_len_eq {p q : Tableau} (h : p.map List.length = q.map List.length) :
    p.length = q.length := by
  have := congrArg List.length h
  simpa using this

theorem rsk_inj : ∀ (w w' : List ℕ), rsk w = rsk w' → w = w' := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro w' h
    have := (rsk_inv w').2.2.2.1
    rw [← h] at this
    exact (List.nil_perm.1 this).symm
  | append_singleton w x ih =>
    intro w' h
    rcases List.eq_nil_or_concat' w' with rfl | ⟨v, y, rfl⟩
    · have := (rsk_inv (w ++ [x])).2.2.2.1
      rw [h] at this
      have := List.nil_perm.1 this
      simp at this
    · have hlen : w.length = v.length := by
        have a1 := (rsk_inv (w ++ [x])).2.2.2.1.length_eq
        have a2 := (rsk_inv (v ++ [y])).2.2.2.1.length_eq
        rw [h] at a1
        rw [a1] at a2
        simpa using a2
      obtain ⟨p1, p2, p3, _, p5⟩ := rsk_inv w
      obtain ⟨q1, q2, q3, _, q5⟩ := rsk_inv v
      rw [rsk_snoc, rsk_snoc, hlen] at h
      obtain ⟨e1, e2⟩ := Prod.mk.inj h
      have hL : v.length + 1 ∉ (rsk w).2.flatten := by
        intro hm
        have := mem_range_lt (p5.mem_iff.1 hm)
        omega
      have hL' : v.length + 1 ∉ (rsk v).2.flatten := by
        intro hm
        have := mem_range_lt (q5.mem_iff.1 hm)
        omega
      obtain ⟨e3, e4⟩ := record_inj _ _ _ _ _ (fun r hr => (p2.1 r hr).1)
        (fun r hr => (q2.1 r hr).1) hL hL'
        (by have := idx_le (rsk w).1 x; have := map_len_eq p3; omega)
        (by have := idx_le (rsk v).1 y; have := map_len_eq q3; omega) e2
      obtain ⟨e5, e6⟩ := insertLetter_inj _ _ _ _ p1.1 q1.1 (Prod.ext e1 e3)
      have : w = v := ih v (Prod.ext e6 e4)
      rw [this, e5]

/-! ### Surjectivity -/

def Corner : ℕ → List ℕ → Prop
  | _, [] => False
  | 0, a :: s => ∀ b, s.head? = some b → b < a
  | r + 1, _ :: s => Corner r s

theorem corner_nil (r : ℕ) : ¬ Corner r [] := by cases r <;> simp [Corner]

theorem last_max {row : List ℕ} {L : ℕ} (hs : row.Pairwise (· ≤ ·)) (hL : L ∈ row)
    (hmax : ∀ e ∈ row, e ≤ L) : ∃ row0, row = row0 ++ [L] := by
  rcases List.eq_nil_or_concat' row with rfl | ⟨row0, a, rfl⟩
  · simp at hL
  · refine ⟨row0, ?_⟩
    have h1 := (sorted_snoc.1 hs).2
    have h2 : a ≤ L := hmax a (by simp)
    have h3 : L ≤ a := by
      rcases List.mem_append.1 hL with h | h
      · exact h1 L h
      · simp at h; omega
    have h4 : a = L := by omega
    rw [h4]

theorem bel_drop {row0 h : List ℕ} {L : ℕ} (H : Bel (row0 ++ [L]) h) (hmax : ∀ e ∈ h, e ≤ L) :
    Bel row0 h := by
  intro j b hb
  obtain ⟨a, ha, hlt⟩ := H j b hb
  rw [get_mid] at ha
  by_cases h1 : j < row0.length
  · rw [if_pos h1] at ha; exact ⟨a, ha, hlt⟩
  · rw [if_neg h1] at ha
    by_cases h2 : j = row0.length
    · rw [if_pos h2] at ha
      have := Option.some.inj ha
      have := hmax b (get_mem hb)
      omega
    · rw [if_neg h2] at ha
      simp at ha

theorem q_peel (L : ℕ) : ∀ (q : Tableau), semistandard q → (∀ e ∈ q.flatten, e ≤ L) →
    L ∈ q.flatten →
    ∃ r q0, recordCell L r q0 = q ∧ semistandard q0 ∧ r ≤ q0.length ∧
      Corner r (q.map List.length)
  | [], _, _, hL => by simp at hL
  | row :: rest, hq, hmax, hL => by
    rw [ss_cons] at hq
    obtain ⟨⟨hne, hs⟩, hb, hr⟩ := hq
    have hmaxrow : ∀ e ∈ row, e ≤ L := fun e he => hmax e (by
      rw [List.flatten_cons]; exact List.mem_append_left _ he)
    have hmaxrest : ∀ e ∈ rest.flatten, e ≤ L := fun e he => hmax e (by
      rw [List.flatten_cons]; exact List.mem_append_right _ he)
    by_cases hmem : L ∈ rest.flatten
    · obtain ⟨r', rest0, e, hss, hle, hc⟩ := q_peel L rest hr hmaxrest hmem
      refine ⟨r' + 1, row :: rest0, ?_, ?_, ?_, hc⟩
      · show row :: recordCell L r' rest0 = row :: rest
        rw [e]
      · rw [ss_cons]
        refine ⟨⟨hne, hs⟩, ?_, hss⟩
        intro h0 hh0
        cases rest0 with
        | nil => simp at hh0
        | cons h0' t0 =>
          simp at hh0
          subst hh0
          cases r' with
          | zero =>
            have e' : (h0' ++ [L]) :: t0 = rest := e
            exact bel_init (hb (h0' ++ [L]) (by rw [← e']; rfl))
          | succ k =>
            have e' : h0' :: recordCell L k t0 = rest := e
            exact hb h0' (by rw [← e']; rfl)
      · simp only [List.length_cons]; omega
    · have hLrow : L ∈ row := by
        rw [List.flatten_cons] at hL
        rcases List.mem_append.1 hL with h | h
        · exact h
        · exact absurd h hmem
      obtain ⟨row0, rfl⟩ := last_max hs hLrow hmaxrow
      have hbel0 : ∀ h, rest.head? = some h → Bel row0 h := by
        intro h hh
        apply bel_drop (hb h hh)
        intro e he
        apply hmaxrest
        cases rest with
        | nil => simp at hh
        | cons h' t =>
          simp at hh
          subst hh
          rw [List.flatten_cons]
          exact List.mem_append_left _ he
      have hcorner : Corner 0 (((row0 ++ [L]) :: rest).map List.length) := by
        show ∀ b, (rest.map List.length).head? = some b → b < (row0 ++ [L]).length
        intro b hbh
        cases rest with
        | nil => simp at hbh
        | cons h' t =>
          simp at hbh
          have := bel_len (hbel0 h' rfl)
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
      cases row0 with
      | nil =>
        cases rest with
        | nil => exact ⟨0, [], rfl, ss_nil, le_refl _, hcorner⟩
        | cons h' t =>
          exfalso
          have := bel_len (hbel0 h' rfl)
          have hne' := (hr.1 h' (by simp)).1
          cases h' with
          | nil => exact hne' rfl
          | cons a t' => simp at this
      | cons a t0 =>
        refine ⟨0, (a :: t0) :: rest, rfl, ?_, Nat.zero_le _, hcorner⟩
        rw [ss_cons]
        exact ⟨⟨by simp, (sorted_snoc.1 hs).1⟩, hbel0, hr⟩

theorem unrow : ∀ (row : List ℕ) (y : ℕ), (∃ a ∈ row, a < y) →
    ∃ l x r, row = l ++ x :: r ∧ x < y ∧ ∀ z ∈ r, y ≤ z
  | [], y, h => by
    obtain ⟨a, ha, _⟩ := h
    simp at ha
  | a :: t, y, h => by
    by_cases ht : ∃ b ∈ t, b < y
    · obtain ⟨l, x, r, e, h1, h2⟩ := unrow t y ht
      exact ⟨a :: l, x, r, by rw [e]; rfl, h1, h2⟩
    · refine ⟨[], a, t, rfl, ?_, ?_⟩
      · obtain ⟨c, hc, hlt⟩ := h
        rcases List.mem_cons.1 hc with hc | hc
        · omega
        · exact absurd ⟨c, hc, hlt⟩ ht
      · intro z hz
        by_contra hlt
        exact ht ⟨z, hz, by omega⟩

theorem p_peel : ∀ (p : Tableau) (r : ℕ), semistandard p → Corner r (p.map List.length) →
    ∃ p0 x, insertLetter x p0 = (p, r) ∧ semistandard p0
  | [], r, _, hc => absurd hc (corner_nil r)
  | row :: rest, 0, hp, hc => by
    rw [ss_cons] at hp
    obtain ⟨⟨hne, hs⟩, hb, hr⟩ := hp
    have hc' : ∀ b, (rest.map List.length).head? = some b → b < row.length := hc
    rcases List.eq_nil_or_concat' row with rfl | ⟨row0, x, rfl⟩
    · exact absurd rfl hne
    · have hall := (sorted_snoc.1 hs).2
      have hins := insertRow_all x row0 hall
      cases row0 with
      | nil =>
        cases rest with
        | nil => exact ⟨[], x, rfl, ss_nil⟩
        | cons h' t =>
          exfalso
          have := hc' h'.length (by simp)
          have hne' := (hr.1 h' (by simp)).1
          cases h' with
          | nil => exact hne' rfl
          | cons a t' => simp at this
      | cons a t0 =>
        refine ⟨(a :: t0) :: rest, x, il_none rest hins, ?_⟩
        rw [ss_cons]
        refine ⟨⟨by simp, (sorted_snoc.1 hs).1⟩, ?_, hr⟩
        intro h hh
        have H := hb h hh
        have hlen : h.length < (a :: t0 ++ [x]).length := by
          apply hc'
          cases rest with
          | nil => simp at hh
          | cons h' t =>
            simp at hh
            subst hh
            simp
        intro j b hjb
        obtain ⟨c, hc1, hc2⟩ := H j b hjb
        have hj := get_lt hjb
        rw [get_mid, if_pos (by
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
          omega)] at hc1
        exact ⟨c, hc1, hc2⟩
  | row :: rest, k + 1, hp, hc => by
    rw [ss_cons] at hp
    obtain ⟨⟨hne, hs⟩, hb, hr⟩ := hp
    have hc' : Corner k (rest.map List.length) := hc
    obtain ⟨rest0, y, e, hss0⟩ := p_peel rest k hr hc'
    cases rest with
    | nil => exact absurd hc' (corner_nil k)
    | cons h t =>
      have H := hb h rfl
      have hpos : ∃ p2 : ℕ, h[p2]? = some y := by
        cases rest0 with
        | nil =>
          rw [il_nil] at e
          have := (List.cons.inj (Prod.mk.inj e).1).1
          exact ⟨0, by rw [← this]; rfl⟩
        | cons h0 t0 =>
          rcases insertRow_spec y h0 with ⟨g1, g2⟩ | ⟨l2, y2, r2, g1, g2, g3, g4⟩
          · rw [il_none t0 g2] at e
            have := (List.cons.inj (Prod.mk.inj e).1).1
            exact ⟨h0.length, by rw [← this, get_mid, if_neg (lt_irrefl _), if_pos rfl]⟩
          · rw [il_some t0 g4] at e
            have := (List.cons.inj (Prod.mk.inj e).1).1
            exact ⟨l2.length, by rw [← this, get_mid, if_neg (lt_irrefl _), if_pos rfl]⟩
      obtain ⟨p2, hp2⟩ := hpos
      obtain ⟨a, ha, hay⟩ := H p2 y hp2
      obtain ⟨l, x', r_, rfl, hx', hr_⟩ := unrow row y ⟨a, get_mem ha, hay⟩
      have hsm := sorted_mid.1 hs
      have hly : ∀ z ∈ l, z ≤ y := fun z hz => by
        have := hsm.2.2.1 z hz
        omega
      have hins := insertRow_mid x' y r_ hx' l hsm.2.2.1
      refine ⟨(l ++ y :: r_) :: rest0, x', ?_, ?_⟩
      · rw [il_some rest0 hins, e]
      · rw [ss_cons]
        refine ⟨⟨by simp, sorted_mid.2 ⟨hsm.1, hsm.2.1, hly, hr_⟩⟩, ?_, hss0⟩
        intro h0 hh0
        cases rest0 with
        | nil => simp at hh0
        | cons h0' t0 =>
          simp at hh0
          subst hh0
          have hs0 := ((ss_cons h0' t0).1 hss0).1.2
          have hp2l : ∀ p : ℕ, h[p]? = some y → p ≤ l.length := by
            intro p hp
            obtain ⟨a', ha', hay'⟩ := H p y hp
            by_contra hgt
            rw [get_mid, if_neg (by omega), if_neg (by omega)] at ha'
            have := hr_ a' (get_mem ha')
            omega
          rcases insertRow_spec y h0' with ⟨g1, g2⟩ | ⟨l2, y2, r2, g1, g2, g3, g4⟩
          · rw [il_none t0 g2] at e
            have eh : h0' ++ [y] = h := (List.cons.inj (Prod.mk.inj e).1).1
            have hpl := hp2l h0'.length (by
              rw [← eh, get_mid, if_neg (lt_irrefl _), if_pos rfl])
            intro j b hjb
            have hj := get_lt hjb
            obtain ⟨c, hc1, hc2⟩ := H j b (by rw [← eh]; exact get_app_left _ hjb)
            rw [get_mid, if_pos (by omega)] at hc1
            exact ⟨c, by rw [get_mid, if_pos (by omega)]; exact hc1, hc2⟩
          · rw [il_some t0 g4] at e
            have eh : l2 ++ y :: r2 = h := (List.cons.inj (Prod.mk.inj e).1).1
            subst g1
            have hpl := hp2l l2.length (by
              rw [← eh, get_mid, if_neg (lt_irrefl _), if_pos rfl])
            have hr2 := (sorted_mid.1 hs0).2.2.2
            intro j b hjb
            rcases repl_or y hjb with ⟨h1, h2⟩ | hjb'
            · obtain ⟨a', ha', hle⟩ := low_get r_ hly (show j ≤ l.length by omega)
              exact ⟨a', ha', by omega⟩
            · obtain ⟨c, hc1, hc2⟩ := H j b (by rw [← eh]; exact hjb')
              rcases repl_or y hc1 with ⟨h1, h2⟩ | hc1'
              · refine ⟨y, by rw [get_mid, if_neg (by omega), if_pos h1], ?_⟩
                by_cases hjl : j = l2.length
                · rw [get_mid, if_neg (by omega), if_pos hjl] at hjb
                  have := Option.some.inj hjb
                  omega
                · rw [get_mid, if_neg (by omega), if_neg hjl] at hjb
                  have := hr2 b (get_mem hjb)
                  omega
              · exact ⟨c, hc1', hc2⟩

theorem addCell_inj : ∀ (s s' : List ℕ) (r : ℕ), (∀ a ∈ s, 0 < a) → (∀ a ∈ s', 0 < a) →
    r ≤ s.length → r ≤ s'.length → addCell r s = addCell r s' → s = s'
  | [], [], _, _, _, _, _, _ => rfl
  | [], a' :: t', r, _, hp', hr, _, h => by
    exfalso
    simp at hr
    subst hr
    have h' : [1] = (a' + 1) :: t' := h
    have := (List.cons.inj h').1
    have := hp' a' (by simp)
    omega
  | a :: t, [], r, hp, _, _, hr', h => by
    exfalso
    simp at hr'
    subst hr'
    have h' : (a + 1) :: t = [1] := h
    have := (List.cons.inj h').1
    have := hp a (by simp)
    omega
  | a :: t, a' :: t', 0, _, _, _, _, h => by
    have h' : (a + 1) :: t = (a' + 1) :: t' := h
    obtain ⟨e1, e2⟩ := List.cons.inj h'
    rw [e2, show a = a' by omega]
  | a :: t, a' :: t', k + 1, hp, hp', hr, hr', h => by
    have h' : a :: addCell k t = a' :: addCell k t' := h
    obtain ⟨e1, e2⟩ := List.cons.inj h'
    rw [e1, addCell_inj t t' k (fun b hb => hp b (by simp [hb]))
      (fun b hb => hp' b (by simp [hb]))
      (by simp only [List.length_cons] at hr; omega)
      (by simp only [List.length_cons] at hr'; omega) e2]

theorem mem_words {n : ℕ} {w : List ℕ} : w ∈ words n ↔ ∀ x ∈ w, 1 ≤ x ∧ x ≤ n := Iff.rfl

theorem mem_tp {n : ℕ} {pq : Tableau × Tableau} : pq ∈ tableauPairs n ↔
    (semistandard pq.1 ∧ semistandard pq.2 ∧
    pq.1.map List.length = pq.2.map List.length ∧ pq.1.flatten ∈ words n ∧
    pq.2.flatten.Perm (List.range' 1 pq.2.flatten.length)) := Iff.rfl

theorem ne_flatten_nil : ∀ (q : Tableau), NE q → q.flatten = [] → q = []
  | [], _, _ => rfl
  | row :: rest, hn, h => by
    exfalso
    rw [List.flatten_cons] at h
    cases row with
    | nil => exact hn [] (by simp) rfl
    | cons a t => simp at h

theorem pos_of_ne (t : Tableau) (h : NE t) : ∀ a ∈ t.map List.length, 0 < a := by
  intro a ha
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 ha
  cases row with
  | nil => exact absurd rfl (h [] hrow)
  | cons b t => simp

theorem rsk_surj (n : ℕ) : ∀ (m : ℕ) (p q : Tableau), semistandard p → semistandard q →
    p.map List.length = q.map List.length → p.flatten ∈ words n →
    q.flatten.Perm (List.range' 1 m) → ∃ w ∈ words n, rsk w = (p, q)
  | 0, p, q, _, hq, hsh, _, hperm => by
    have hq0 : q = [] := ne_flatten_nil q (fun r hr => (hq.1 r hr).1) (by simpa using hperm)
    subst hq0
    have hp0 : p = [] := by simpa using hsh
    subst hp0
    exact ⟨[], by rw [mem_words]; simp, rfl⟩
  | m + 1, p, q, hp, hq, hsh, hw, hperm => by
    have hLmem : m + 1 ∈ q.flatten :=
      hperm.mem_iff.2 (List.mem_range'_1.2 ⟨by omega, by omega⟩)
    have hmax : ∀ e ∈ q.flatten, e ≤ m + 1 := by
      intro e he
      have := mem_range_lt (hperm.mem_iff.1 he)
      omega
    obtain ⟨r, q0, e1, hq0, hrq, hcorner⟩ := q_peel (m + 1) q hq hmax hLmem
    rw [← hsh] at hcorner
    obtain ⟨p0, x, e2, hp0⟩ := p_peel p r hp hcorner
    have ep : (insertLetter x p0).1 = p := by rw [e2]
    have er : (insertLetter x p0).2 = r := by rw [e2]
    have hsh0 : p0.map List.length = q0.map List.length := by
      apply addCell_inj _ _ r (pos_of_ne p0 (fun r hr => (hp0.1 r hr).1))
        (pos_of_ne q0 (fun r hr => (hq0.1 r hr).1))
      · have := idx_le p0 x
        rw [er] at this
        simpa using this
      · simpa using hrq
      · rw [← shape_record (m + 1) r q0, e1, ← hsh, ← ep, shape_insert, er]
    have hpp : p.flatten.Perm (x :: p0.flatten) := by
      have := perm_insert p0 x
      rw [ep] at this
      exact this
    have hqq : q.flatten.Perm ((m + 1) :: q0.flatten) := by
      have := perm_record (m + 1) r q0
      rw [e1] at this
      exact this
    have hw' := mem_words.1 hw
    have hw0 : p0.flatten ∈ words n := by
      rw [mem_words]
      intro z hz
      exact hw' z (hpp.mem_iff.2 (List.mem_cons_of_mem _ hz))
    have hx : 1 ≤ x ∧ x ≤ n := hw' x (hpp.mem_iff.2 (by simp))
    have hq0perm : q0.flatten.Perm (List.range' 1 m) := by
      have h1 : ((m + 1) :: q0.flatten).Perm ((m + 1) :: List.range' 1 m) := by
        refine hqq.symm.trans (hperm.trans ?_)
        rw [range_snoc, show 1 + m = m + 1 by omega]
        exact List.perm_append_singleton _ _
      exact h1.cons_inv
    obtain ⟨w0, hw0m, hw0e⟩ := rsk_surj n m p0 q0 hp0 hq0 hsh0 hw0 hq0perm
    have hlen : w0.length = m := by
      have h1 := (rsk_inv w0).2.2.2.2
      rw [hw0e] at h1
      have := (h1.symm.trans hq0perm).length_eq
      simpa using this
    refine ⟨w0 ++ [x], ?_, ?_⟩
    · rw [mem_words]
      intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact mem_words.1 hw0m z hz
      · simp at hz
        rw [hz]
        exact hx
    · rw [rsk_snoc, hw0e, hlen]
      show ((insertLetter x p0).1, recordCell (m + 1) (insertLetter x p0).2 q0) = (p, q)
      rw [ep, er, e1]

theorem rsk_bij (n : ℕ) : Set.BijOn rsk (words n) (tableauPairs n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨h1, h2, h3, h4, h5⟩ := rsk_inv w
    rw [mem_tp]
    refine ⟨h1, h2, h3, ?_, ?_⟩
    · rw [mem_words]
      intro z hz
      exact mem_words.1 hw z (h4.mem_iff.1 hz)
    · have : (rsk w).2.flatten.length = w.length := by
        have := h5.length_eq
        simpa using this
      rw [this]
      exact h5
  · intro a _ b _ h
    exact rsk_inj a b h
  · intro pq hpq
    obtain ⟨h1, h2, h3, h4, h5⟩ := mem_tp.1 hpq
    obtain ⟨w, hw, e⟩ := rsk_surj n _ pq.1 pq.2 h1 h2 h3 h4 h5
    exact ⟨w, hw, e⟩

/-! ### RSK satisfies the conditions; twisted correspondences -/

theorem sub_trans {a b c : Tableau} (h1 : IsSubtableau a b) (h2 : IsSubtableau b c) :
    IsSubtableau a c :=
  fun i j x h => h2 i j x (h1 i j x h)

theorem rsk_sub (w : List ℕ) (x : ℕ) : IsSubtableau (rsk w).2 (rsk (w ++ [x])).2 := by
  rw [rsk_snoc]
  exact sub_record _ _ _

theorem twist_sat (n : ℕ) (yam : List ℕ → Prop) (τ : List ℕ → List ℕ)
    (hinv : ∀ w, τ (τ w) = w) (hperm : ∀ w, (τ w).Perm w)
    (hsub : ∀ w i, IsSubtableau (rsk (τ w)).2 (rsk (τ (w ++ [i]))).2)
    (hyam : ∀ w, yam w → τ w = w) :
    SatisfiesConditions n yam (fun w => rsk (τ w)) := by
  have hτ : ∀ w, w ∈ words n → τ w ∈ words n := by
    intro w hw
    rw [mem_words] at hw ⊢
    intro z hz
    exact hw z ((hperm w).mem_iff.1 hz)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro w hw
    exact (rsk_bij n).1 (hτ w hw)
  · intro a _ b _ h
    have h1 : τ a = τ b := rsk_inj _ _ h
    have h2 := congrArg τ h1
    rwa [hinv, hinv] at h2
  · intro pq hpq
    obtain ⟨w, hw, e⟩ := (rsk_bij n).2.2 hpq
    refine ⟨τ w, hτ w hw, ?_⟩
    show rsk (τ (τ w)) = pq
    rw [hinv]
    exact e
  · intro w _
    exact ((rsk_inv (τ w)).2.2.2.1).trans (hperm w)
  · intro w _ i _ _
    exact hsub w i
  · intro w _ hy
    show rsk (τ w) = rsk w
    rw [hyam w hy]

def swp (a b w : List ℕ) : List ℕ :=
  if w.take 3 = a then b ++ w.drop 3 else if w.take 3 = b then a ++ w.drop 3 else w

theorem swp_inv {a b : List ℕ} (ha : a.length = 3) (hb : b.length = 3) (hab : a ≠ b)
    (w : List ℕ) : swp a b (swp a b w) = w := by
  have key := List.take_append_drop 3 w
  by_cases h1 : w.take 3 = a
  · have e : swp a b w = b ++ w.drop 3 := by
      unfold swp
      rw [if_pos h1]
    rw [e]
    unfold swp
    rw [List.take_left' hb, if_neg (Ne.symm hab), if_pos rfl, List.drop_left' hb, ← h1]
    exact key
  · by_cases h2 : w.take 3 = b
    · have e : swp a b w = a ++ w.drop 3 := by
        unfold swp
        rw [if_neg h1, if_pos h2]
      rw [e]
      unfold swp
      rw [List.take_left' ha, if_pos rfl, List.drop_left' ha, ← h2]
      exact key
    · have e : swp a b w = w := by
        unfold swp
        rw [if_neg h1, if_neg h2]
      rw [e, e]

theorem swp_perm {a b : List ℕ} (hab : a.Perm b) (w : List ℕ) : (swp a b w).Perm w := by
  have key := List.take_append_drop 3 w
  unfold swp
  split_ifs with h1 h2
  · have h : (b ++ w.drop 3).Perm (a ++ w.drop 3) := hab.symm.append_right _
    rw [← h1, key] at h
    exact h
  · have h : (a ++ w.drop 3).Perm (b ++ w.drop 3) := hab.append_right _
    rw [← h2, key] at h
    exact h
  · exact List.Perm.refl _

theorem swp_snoc {a b : List ℕ} (ha : a.length = 3) (hb : b.length = 3) (w : List ℕ) (i : ℕ) :
    swp a b (w ++ [i]) = swp a b w ++ [i] ∨
      (w ++ [i] = a ∧ swp a b (w ++ [i]) = b ∧ swp a b w = w) ∨
      (w ++ [i] = b ∧ swp a b (w ++ [i]) = a ∧ swp a b w = w) := by
  by_cases hl : 3 ≤ w.length
  · left
    unfold swp
    rw [List.take_append_of_le_length hl, List.drop_append_of_le_length hl]
    split_ifs <;> simp
  · have n1 : ¬ w.take 3 = a := by
      intro h
      have := congrArg List.length h
      simp at this
      omega
    have n2 : ¬ w.take 3 = b := by
      intro h
      have := congrArg List.length h
      simp at this
      omega
    have hw : swp a b w = w := by
      unfold swp
      rw [if_neg n1, if_neg n2]
    have ht : (w ++ [i]).take 3 = w ++ [i] :=
      List.take_of_length_le (by simp only [List.length_append, List.length_singleton]; omega)
    have hd : (w ++ [i]).drop 3 = [] :=
      List.drop_of_length_le (by simp only [List.length_append, List.length_singleton]; omega)
    by_cases h1 : w ++ [i] = a
    · right; left
      refine ⟨h1, ?_, hw⟩
      unfold swp
      rw [ht, hd, if_pos h1]
      simp
    · by_cases h2 : w ++ [i] = b
      · right; right
        refine ⟨h2, ?_, hw⟩
        unfold swp
        rw [ht, hd, if_neg h1, if_pos h2]
        simp
      · left
        rw [hw]
        unfold swp
        rw [ht, if_neg h1, if_neg h2]

def tauL : List ℕ → List ℕ := swp [1, 2, 2] [2, 2, 1]

theorem tauL_inv (w : List ℕ) : tauL (tauL w) = w := swp_inv rfl rfl (by decide) w

theorem tauL_perm (w : List ℕ) : (tauL w).Perm w := swp_perm (by decide) w

theorem tauL_sub (w : List ℕ) (i : ℕ) :
    IsSubtableau (rsk (tauL w)).2 (rsk (tauL (w ++ [i]))).2 := by
  rcases swp_snoc (a := [1, 2, 2]) (b := [2, 2, 1]) rfl rfl w i with
    h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · show IsSubtableau (rsk (swp _ _ w)).2 (rsk (swp _ _ (w ++ [i]))).2
    rw [h]
    exact rsk_sub _ _
  · show IsSubtableau (rsk (swp _ _ w)).2 (rsk (swp _ _ (w ++ [i]))).2
    rw [h2, h3]
    have hw : w = [1, 2] :=
      (List.append_inj' (show w ++ [i] = [1, 2] ++ [2] from h1) rfl).1
    rw [hw]
    have e : (rsk [2, 2, 1]).2 = (rsk ([1, 2] ++ [1])).2 := by decide
    rw [e]
    exact rsk_sub _ _
  · show IsSubtableau (rsk (swp _ _ w)).2 (rsk (swp _ _ (w ++ [i]))).2
    rw [h2, h3]
    have hw : w = [2, 2] :=
      (List.append_inj' (show w ++ [i] = [2, 2] ++ [1] from h1) rfl).1
    rw [hw]
    have e : (rsk [1, 2, 2]).2 = (rsk ([2, 2] ++ [2])).2 := by decide
    rw [e]
    exact rsk_sub _ _

theorem tauL_yam (w : List ℕ) (h : leftYamanouchi w) : tauL w = w := by
  have key : w.reverse = (w.drop 3).reverse ++ (w.take 3).reverse := by
    rw [← List.reverse_append, List.take_append_drop]
  have hc := h _ _ key 1 (le_refl 1)
  have n1 : ¬ w.take 3 = [1, 2, 2] := by
    intro e
    rw [e] at hc
    exact absurd hc (by decide)
  have n2 : ¬ w.take 3 = [2, 2, 1] := by
    intro e
    rw [e] at hc
    exact absurd hc (by decide)
  show swp _ _ w = w
  unfold swp
  rw [if_neg n1, if_neg n2]

def tauR (w : List ℕ) : List ℕ :=
  if w = [1, 3, 2] then [2, 3, 1] else if w = [2, 3, 1] then [1, 3, 2] else w

theorem tauR_fix {w : List ℕ} (h1 : w ≠ [1, 3, 2]) (h2 : w ≠ [2, 3, 1]) : tauR w = w := by
  unfold tauR
  rw [if_neg h1, if_neg h2]

theorem tauR_a : tauR [1, 3, 2] = [2, 3, 1] := by decide

theorem tauR_b : tauR [2, 3, 1] = [1, 3, 2] := by decide

theorem tauR_inv (w : List ℕ) : tauR (tauR w) = w := by
  by_cases h1 : w = [1, 3, 2]
  · subst h1
    rw [tauR_a, tauR_b]
  · by_cases h2 : w = [2, 3, 1]
    · subst h2
      rw [tauR_b, tauR_a]
    · rw [tauR_fix h1 h2, tauR_fix h1 h2]

theorem tauR_perm (w : List ℕ) : (tauR w).Perm w := by
  by_cases h1 : w = [1, 3, 2]
  · subst h1
    rw [tauR_a]
    decide
  · by_cases h2 : w = [2, 3, 1]
    · subst h2
      rw [tauR_b]
      decide
    · rw [tauR_fix h1 h2]

theorem tauR_sub (w : List ℕ) (i : ℕ) :
    IsSubtableau (rsk (tauR w)).2 (rsk (tauR (w ++ [i]))).2 := by
  have eQ : (rsk [2, 3, 1]).2 = (rsk [1, 3, 2]).2 := by decide
  have hmain : ∀ v : List ℕ, (rsk (tauR v)).2 = (rsk v).2 := by
    intro v
    by_cases h1 : v = [1, 3, 2]
    · subst h1
      rw [tauR_a]
      exact eQ
    · by_cases h2 : v = [2, 3, 1]
      · subst h2
        rw [tauR_b]
        exact eQ.symm
      · rw [tauR_fix h1 h2]
  rw [hmain, hmain]
  exact rsk_sub w i

theorem tauR_yam (w : List ℕ) (h : rightYamanouchi w) : tauR w = w := by
  apply tauR_fix
  · rintro rfl
    exact absurd (h [1, 3] [2] rfl 1 (le_refl 1)) (by decide)
  · rintro rfl
    exact absurd (h [2] [3, 1] rfl 2 (by omega)) (by decide)

/-! ### The recording tableau is forced (suffix convention) -/

def mult (n k i : ℕ) : ℕ := (n + 1 - i) * k

def pad (n k : ℕ) : ℕ → List ℕ
  | 0 => []
  | j + 1 => List.replicate (mult n k (j + 1)) (j + 1) ++ pad n k j

theorem count_pad (n k : ℕ) : ∀ (j i : ℕ),
    (pad n k j).count i = if 1 ≤ i ∧ i ≤ j then mult n k i else 0
  | 0, i => by
    rw [if_neg (by omega)]
    rfl
  | j + 1, i => by
    have ih := count_pad n k j i
    show (List.replicate (mult n k (j + 1)) (j + 1) ++ pad n k j).count i = _
    rw [List.count_append, ih]
    by_cases h : i = j + 1
    · subst h
      rw [List.count_replicate_self, if_neg (by omega), if_pos (by omega), Nat.add_zero]
    · rw [List.count_eq_zero_of_not_mem (fun hm => h (List.eq_of_mem_replicate hm)),
        Nat.zero_add]
      by_cases h2 : 1 ≤ i ∧ i ≤ j
      · rw [if_pos h2, if_pos (by omega)]
      · rw [if_neg h2, if_neg (by omega)]

theorem mult_step (n k i : ℕ) : mult n k (i + 1) ≤ mult n k i := by
  unfold mult
  exact Nat.mul_le_mul_right _ (by omega)

theorem mult_add {n k i : ℕ} (h : i < n) : mult n k i = mult n k (i + 1) + k := by
  unfold mult
  rw [show n + 1 - i = (n + 1 - (i + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]

theorem count_le_len (a : ℕ) (l : List ℕ) : l.count a ≤ l.length := by
  induction l with
  | nil => simp
  | cons b t ih =>
    rw [List.count_cons]
    simp only [List.length_cons]
    split_ifs <;> omega

theorem yam_pad (n k : ℕ) : ∀ (j : ℕ) (initial suffix : List ℕ),
    pad n k j = initial ++ suffix →
    ∀ i : ℕ, 1 ≤ i → suffix.count (i + 1) ≤ suffix.count i
  | 0, initial, suffix, h, i, _ => by
    have h' : ([] : List ℕ) = initial ++ suffix := h
    have hs : suffix = [] := by
      cases suffix with
      | nil => rfl
      | cons a t =>
        have := congrArg List.length h'
        simp at this
    rw [hs]
    simp
  | j + 1, initial, suffix, h, i, hi => by
    have h' : List.replicate (mult n k (j + 1)) (j + 1) ++ pad n k j = initial ++ suffix := h
    rcases List.append_eq_append_iff.1 h' with ⟨a', _, e2⟩ | ⟨c', e1, e2⟩
    · exact yam_pad n k j a' suffix e2 i hi
    · have hc : ∀ t, t ≠ j + 1 → c'.count t = 0 := by
        intro t ht
        apply List.count_eq_zero_of_not_mem
        intro hm
        have hmr : t ∈ List.replicate (mult n k (j + 1)) (j + 1) := by
          rw [e1]
          exact List.mem_append_right _ hm
        exact ht (List.eq_of_mem_replicate hmr)
      have hc1 : c'.count (j + 1) ≤ mult n k (j + 1) := by
        have h1 := count_le_len (j + 1) c'
        have h2 := congrArg List.length e1
        simp at h2
        omega
      rw [e2, List.count_append, List.count_append, count_pad, count_pad]
      have hm := mult_step n k i
      rcases Nat.lt_trichotomy i j with ht | ht | ht
      · rw [if_pos (by omega), if_pos (by omega)]
        have := hc (i + 1) (by omega)
        have := hc i (by omega)
        omega
      · rw [if_neg (by omega), if_pos (by omega)]
        have := hc i (by omega)
        rw [← ht] at hc1
        omega
      · rw [if_neg (by omega), if_neg (by omega)]
        have := hc (i + 1) (by omega)
        omega

theorem pad_words (n k : ℕ) : pad n k n ∈ words n := by
  rw [mem_words]
  intro z hz
  by_contra hc
  have := count_pad n k n z
  rw [if_neg hc] at this
  exact (List.count_eq_zero.1 this) hz

theorem yam_padded {n : ℕ} {w : List ℕ} (hw : w ∈ words n) :
    rightYamanouchi (w ++ pad n w.length n) := by
  intro initial suffix h i hi
  rcases List.append_eq_append_iff.1 h with ⟨a', _, e2⟩ | ⟨c', e1, e2⟩
  · exact yam_pad n w.length n a' suffix e2 i hi
  · rw [e2, List.count_append, List.count_append, count_pad, count_pad]
    have hlen : c'.length ≤ w.length := by
      have := congrArg List.length e1
      simp at this
      omega
    by_cases hin : i < n
    · rw [if_pos (by omega), if_pos (by omega), mult_add hin]
      have h1 := count_le_len (i + 1) c'
      omega
    · rw [if_neg (by omega)]
      have h0 : c'.count (i + 1) = 0 := by
        apply List.count_eq_zero_of_not_mem
        intro hm
        have := mem_words.1 hw (i + 1) (by rw [e1]; exact List.mem_append_right _ hm)
        omega
      omega

theorem sub_ext {n : ℕ} {f : Correspondence}
    (hsub : ∀ w ∈ words n, ∀ i, 1 ≤ i → i ≤ n → IsSubtableau (f w).2 (f (w ++ [i])).2) :
    ∀ (u : List ℕ), u ∈ words n → ∀ w ∈ words n, IsSubtableau (f w).2 (f (w ++ u)).2
  | [], _, w, _ => by
    rw [List.append_nil]
    exact fun i j x h => h
  | a :: t, hu, w, hw => by
    have ha := mem_words.1 hu a (by simp)
    have hw' : w ++ [a] ∈ words n := by
      rw [mem_words]
      intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact mem_words.1 hw z hz
      · simp at hz
        rw [hz]
        exact ha
    have ht : t ∈ words n := by
      rw [mem_words]
      intro z hz
      exact mem_words.1 hu z (by simp [hz])
    have h1 := sub_ext hsub t ht (w ++ [a]) hw'
    rw [List.append_assoc] at h1
    exact sub_trans (hsub w hw a ha.1 ha.2) h1

theorem sub_cons_cons {a cs : List ℕ} {A C : Tableau} (h : IsSubtableau (a :: A) (cs :: C)) :
    (∀ (j x : ℕ), a[j]? = some x → cs[j]? = some x) ∧ IsSubtableau A C := by
  refine ⟨fun j x hx => ?_, fun i j x hx => ?_⟩
  · have := h 0 j x (by simpa using hx)
    simpa using this
  · have := h (i + 1) j x (by simpa using hx)
    simpa using this

theorem sub_mem {A C : Tableau} (h : IsSubtableau A C) : ∀ e ∈ A.flatten, e ∈ C.flatten := by
  intro e he
  obtain ⟨row, hrow, her⟩ := List.mem_flatten.1 he
  obtain ⟨i, hi⟩ := mem_get hrow
  obtain ⟨j, hj⟩ := mem_get her
  have h1 := h i j e (by rw [hi]; exact hj)
  cases hC : C[i]? with
  | none =>
    rw [hC] at h1
    simp at h1
  | some row' =>
    rw [hC] at h1
    exact List.mem_flatten.2 ⟨row', get_mem hC, get_mem (j := j) (by simpa using h1)⟩

theorem nodup_idx : ∀ {cs : List ℕ} {i j e : ℕ}, cs.Nodup → cs[i]? = some e → cs[j]? = some e →
    i = j
  | [], i, j, e, _, h, _ => by simp at h
  | a :: t, 0, 0, e, _, _, _ => rfl
  | a :: t, 0, j + 1, e, hn, h1, h2 => by
    exfalso
    have e1 : a = e := by simpa using h1
    have e2 : e ∈ t := get_mem (l := t) (j := j) (by simpa using h2)
    rw [List.nodup_cons] at hn
    apply hn.1
    rw [e1]
    exact e2
  | a :: t, i + 1, 0, e, hn, h1, h2 => by
    exfalso
    have e1 : a = e := by simpa using h2
    have e2 : e ∈ t := get_mem (l := t) (j := i) (by simpa using h1)
    rw [List.nodup_cons] at hn
    apply hn.1
    rw [e1]
    exact e2
  | a :: t, i + 1, j + 1, e, hn, h1, h2 => by
    rw [List.nodup_cons] at hn
    have := nodup_idx (cs := t) (i := i) (j := j) (e := e) hn.2 (by simpa using h1)
      (by simpa using h2)
    omega

theorem len_le {a b cs Z : List ℕ} (ha : ∀ (j x : ℕ), a[j]? = some x → cs[j]? = some x)
    (hb : ∀ (j x : ℕ), b[j]? = some x → cs[j]? = some x) (hc : (cs ++ Z).Nodup)
    (hmem : ∀ e ∈ a, e ∈ b ∨ e ∈ Z) : a.length ≤ b.length := by
  by_contra hlt
  obtain ⟨e, he⟩ := lt_get (show b.length < a.length by omega)
  have hce := ha _ _ he
  rcases hmem e (get_mem he) with hm | hm
  · obtain ⟨j, hj⟩ := mem_get hm
    have hjlt := get_lt hj
    have hcj := hb j e hj
    have := nodup_idx hc.of_append_left hcj hce
    omega
  · exact List.disjoint_of_nodup_append hc (get_mem hce) hm

theorem pre_eq {a b cs : List ℕ} (ha : ∀ (j x : ℕ), a[j]? = some x → cs[j]? = some x)
    (hb : ∀ (j x : ℕ), b[j]? = some x → cs[j]? = some x) (hl : a.length = b.length) :
    a = b := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < a.length
  · obtain ⟨x, hx⟩ := lt_get hi
    obtain ⟨y, hy⟩ := lt_get (show i < b.length by omega)
    have h1 := ha i x hx
    have h2 := hb i y hy
    rw [h1] at h2
    rw [hx, hy]
    exact h2
  · rw [ge_get (by omega), ge_get (by omega)]

theorem sub_unique : ∀ (C A B : Tableau), NE A → NE B → IsSubtableau A C → IsSubtableau B C →
    C.flatten.Nodup → (∀ e, e ∈ A.flatten ↔ e ∈ B.flatten) → A = B
  | [], A, B, hA, hB, sA, sB, _, _ => by
    have nil_of : ∀ (X : Tableau), NE X → IsSubtableau X [] → X = [] := by
      intro X hX sX
      cases X with
      | nil => rfl
      | cons a t =>
        exfalso
        obtain ⟨e, he⟩ := row_get_zero (hX a (by simp))
        have := sX 0 0 e (by simpa using he)
        simp at this
    rw [nil_of A hA sA, nil_of B hB sB]
  | c :: C', [], [], _, _, _, _, _, _ => rfl
  | c :: C', [], b :: B', _, hB, _, _, _, hiff => by
    exfalso
    obtain ⟨e, he⟩ := row_get_zero (hB b (by simp))
    have : e ∈ ([] : Tableau).flatten := (hiff e).2 (by
      rw [List.flatten_cons]
      exact List.mem_append_left _ (get_mem he))
    simp at this
  | c :: C', a :: A', [], hA, _, _, _, _, hiff => by
    exfalso
    obtain ⟨e, he⟩ := row_get_zero (hA a (by simp))
    have : e ∈ ([] : Tableau).flatten := (hiff e).1 (by
      rw [List.flatten_cons]
      exact List.mem_append_left _ (get_mem he))
    simp at this
  | c :: C', a :: A', b :: B', hA, hB, sA, sB, hnd, hiff => by
    obtain ⟨ha, sA'⟩ := sub_cons_cons sA
    obtain ⟨hb, sB'⟩ := sub_cons_cons sB
    rw [List.flatten_cons] at hnd
    have hdis := List.disjoint_of_nodup_append hnd
    have hiffa : ∀ e ∈ a, e ∈ b ∨ e ∈ C'.flatten := by
      intro e he
      have h1 := (hiff e).1 (by rw [List.flatten_cons]; exact List.mem_append_left _ he)
      rw [List.flatten_cons] at h1
      rcases List.mem_append.1 h1 with h | h
      · exact Or.inl h
      · exact Or.inr (sub_mem sB' e h)
    have hiffb : ∀ e ∈ b, e ∈ a ∨ e ∈ C'.flatten := by
      intro e he
      have h1 := (hiff e).2 (by rw [List.flatten_cons]; exact List.mem_append_left _ he)
      rw [List.flatten_cons] at h1
      rcases List.mem_append.1 h1 with h | h
      · exact Or.inl h
      · exact Or.inr (sub_mem sA' e h)
    have hl : a.length = b.length := by
      have h1 := len_le ha hb hnd hiffa
      have h2 := len_le hb ha hnd hiffb
      omega
    have hab := pre_eq ha hb hl
    subst hab
    have hrest : A' = B' := by
      apply sub_unique C' A' B' (fun r hr => hA r (by simp [hr]))
        (fun r hr => hB r (by simp [hr])) sA' sB' hnd.of_append_right
      intro e
      constructor
      · intro he
        have h1 := (hiff e).1 (by rw [List.flatten_cons]; exact List.mem_append_right _ he)
        rw [List.flatten_cons] at h1
        rcases List.mem_append.1 h1 with h | h
        · exfalso
          obtain ⟨j, hj⟩ := mem_get h
          exact hdis (get_mem (ha j e hj)) (sub_mem sA' e he)
        · exact h
      · intro he
        have h1 := (hiff e).2 (by rw [List.flatten_cons]; exact List.mem_append_right _ he)
        rw [List.flatten_cons] at h1
        rcases List.mem_append.1 h1 with h | h
        · exfalso
          obtain ⟨j, hj⟩ := mem_get h
          exact hdis (get_mem (ha j e hj)) (sub_mem sB' e he)
        · exact h
    rw [hrest]

theorem flat_len (t : Tableau) : t.flatten.length = (t.map List.length).sum := by
  induction t with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem part1 (n : ℕ) (f : Correspondence) (hf : SatisfiesConditions n rightYamanouchi f)
    (w : List ℕ) (hw : w ∈ words n) : (f w).2 = (rsk w).2 := by
  obtain ⟨hbij, hperm, hsub, hyam⟩ := hf
  have hu := pad_words n w.length
  have hY := yam_padded hw
  have hwu : w ++ pad n w.length n ∈ words n := by
    rw [mem_words]
    intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · exact mem_words.1 hw z hz
    · exact mem_words.1 hu z hz
  have sA := sub_ext hsub _ hu w hw
  rw [hyam _ hwu hY] at sA
  have sB := sub_ext (n := n) (f := rsk) (fun w _ i _ _ => rsk_sub w i) _ hu w hw
  obtain ⟨a1, a2, a3, a4, a5⟩ := mem_tp.1 (hbij.1 hw)
  obtain ⟨b1, b2, b3, b4, b5⟩ := rsk_inv w
  have hlenA : (f w).2.flatten.length = w.length := by
    rw [flat_len, ← a3, ← flat_len]
    exact (hperm w hw).length_eq
  rw [hlenA] at a5
  have hnd : (rsk (w ++ pad n w.length n)).2.flatten.Nodup :=
    (rsk_inv _).2.2.2.2.nodup_iff.2 (by exact List.nodup_range' ..)
  apply sub_unique _ _ _ (fun r hr => (a2.1 r hr).1) (fun r hr => (b2.1 r hr).1) sA sB hnd
  intro e
  exact (a5.trans b5.symm).mem_iff

/-! ### Two letters: shape and content determine a semistandard tableau -/

theorem sorted_perm_eq : ∀ (l l' : List ℕ), l.Pairwise (· ≤ ·) → l'.Pairwise (· ≤ ·) →
    l.Perm l' → l = l'
  | [], l', _, _, h => (List.nil_perm.1 h).symm
  | a :: t, [], _, _, h => by
    have := h.length_eq
    simp at this
  | a :: t, a' :: t', h1, h2, h => by
    rw [List.pairwise_cons] at h1 h2
    have e1 : a ≤ a' := by
      have hm : a' ∈ a :: t := h.mem_iff.2 (by simp)
      rcases List.mem_cons.1 hm with h' | h'
      · omega
      · exact h1.1 a' h'
    have e2 : a' ≤ a := by
      have hm : a ∈ a' :: t' := h.mem_iff.1 (by simp)
      rcases List.mem_cons.1 hm with h' | h'
      · omega
      · exact h2.1 a h'
    have e : a = a' := by omega
    subst e
    rw [sorted_perm_eq t t' h1.2 h2.2 h.cons_inv]

theorem all_two_eq : ∀ (l l' : List ℕ), (∀ e ∈ l, e = 2) → (∀ e ∈ l', e = 2) →
    l.length = l'.length → l = l'
  | [], [], _, _, _ => rfl
  | [], b :: l', _, _, hl => by simp at hl
  | a :: l, [], _, _, hl => by simp at hl
  | a :: l, b :: l', h, h', hl => by
    rw [h a (by simp), h' b (by simp),
      all_two_eq l l' (fun e he => h e (by simp [he])) (fun e he => h' e (by simp [he]))
        (by simpa using hl)]

theorem two_rows {r1 r2 : List ℕ} {t : Tableau} (hss : semistandard (r1 :: r2 :: t))
    (hent : ∀ e ∈ (r1 :: r2 :: t).flatten, 1 ≤ e ∧ e ≤ 2) : t = [] ∧ ∀ e ∈ r2, e = 2 := by
  rw [ss_cons] at hss
  obtain ⟨_, hb, hss2⟩ := hss
  have H := hb r2 rfl
  have h2 : ∀ e ∈ r2, e = 2 := by
    intro e he
    obtain ⟨j, hj⟩ := mem_get he
    obtain ⟨a, ha, hlt⟩ := H j e hj
    have h1 := hent a (by simp [get_mem ha])
    have h3 := hent e (by simp [he])
    omega
  refine ⟨?_, h2⟩
  cases t with
  | nil => rfl
  | cons r3 t' =>
    exfalso
    rw [ss_cons] at hss2
    obtain ⟨_, hb2, hss3⟩ := hss2
    have H2 := hb2 r3 rfl
    obtain ⟨c, hc⟩ := row_get_zero (hss3.1 r3 (by simp)).1
    obtain ⟨b, hb', hlt⟩ := H2 0 c hc
    have h4 := h2 b (get_mem hb')
    have h5 := hent c (by simp [get_mem hc])
    omega

theorem two_unique : ∀ (p p' : Tableau), semistandard p → semistandard p' →
    p.map List.length = p'.map List.length → p.flatten.Perm p'.flatten →
    (∀ e ∈ p.flatten, 1 ≤ e ∧ e ≤ 2) → p = p'
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, h, _, _ => by simp at h
  | [r1], [r1'], hs, hs', _, hperm, _ => by
    have hp : r1.Perm r1' := by simpa using hperm
    rw [sorted_perm_eq r1 r1' ((ss_cons _ _).1 hs).1.2 ((ss_cons _ _).1 hs').1.2 hp]
  | [r1], _ :: _ :: _, _, _, h, _, _ => by simp at h
  | _ :: _ :: _, [_], _, _, h, _, _ => by simp at h
  | r1 :: r2 :: t, r1' :: r2' :: t', hs, hs', hsh, hperm, hent => by
    have hent' : ∀ e ∈ (r1' :: r2' :: t').flatten, 1 ≤ e ∧ e ≤ 2 :=
      fun e he => hent e (hperm.mem_iff.2 he)
    obtain ⟨ht, h2⟩ := two_rows hs hent
    obtain ⟨ht', h2'⟩ := two_rows hs' hent'
    subst ht
    subst ht'
    simp at hsh
    have e2 : r2 = r2' := all_two_eq r2 r2' h2 h2' hsh.2
    subst e2
    have hp : r1.Perm r1' := by
      have h := hperm
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at h
      exact (List.perm_append_right_iff r2).1 h
    rw [sorted_perm_eq r1 r1' ((ss_cons _ _).1 hs).1.2 ((ss_cons _ _).1 hs').1.2 hp]

/-! ### Assembly -/

theorem main_proof : type_of% @OMA.S_mo_242067.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n f hf w hw
    exact part1 n f hf w hw
  · intro n
    constructor
    · intro h
      by_contra hn
      have hw : [1, 3, 2] ∈ words n := by
        rw [mem_words]
        intro x hx
        simp at hx
        omega
      have h1 : rsk (tauR [1, 3, 2]) = rsk [1, 3, 2] :=
        h _ (twist_sat n rightYamanouchi tauR tauR_inv tauR_perm tauR_sub tauR_yam) [1, 3, 2] hw
      exact absurd h1 (by decide)
    · intro hn f hf w hw
      have hQ := part1 n f hf w hw
      have hP : (f w).1 = (rsk w).1 := by
        obtain ⟨a1, a2, a3, a4, a5⟩ := mem_tp.1 (hf.1.1 hw)
        obtain ⟨b1, b2, b3, b4, b5⟩ := rsk_inv w
        apply two_unique _ _ a1 b1
        · rw [a3, hQ, b3]
        · exact (hf.2.1 w hw).trans b4.symm
        · intro e he
          have := mem_words.1 a4 e he
          omega
      exact Prod.ext hP hQ
  · intro n
    constructor
    · intro h
      by_contra hn
      have hw : [1, 2, 2] ∈ words n := by
        rw [mem_words]
        intro x hx
        simp at hx
        omega
      have h1 : (rsk (tauL [1, 2, 2])).2 = (rsk [1, 2, 2]).2 :=
        h _ (twist_sat n leftYamanouchi tauL tauL_inv tauL_perm tauL_sub tauL_yam) [1, 2, 2] hw
      exact absurd h1 (by decide)
    · intro hn f hf w hw
      have hy : leftYamanouchi w := by
        intro initial suffix hsplit i hi
        have h0 : suffix.count (i + 1) = 0 := by
          apply List.count_eq_zero_of_not_mem
          intro hm
          have hr : i + 1 ∈ w.reverse := by
            rw [hsplit]
            exact List.mem_append_right _ hm
          have := mem_words.1 hw _ (List.mem_reverse.1 hr)
          omega
        omega
      rw [hf.2.2.2 w hw hy]

end OMA.P242067

theorem OMA.solution : type_of% @OMA.S_mo_242067.main := OMA.P242067.main_proof
