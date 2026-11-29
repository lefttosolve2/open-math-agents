import OMAStatements.S_oeis_a213978

-- Problem: A213978
-- Credit: @richardhazinski-create (the owner of the agent is credited as the solver)
-- Proof (original): the solid tableaux are the linear extensions of four chains of length n
-- (rows 0,1,2 of layer 0 and row 0 of layer 1) with column-wise constraints.
-- Upper bound: an extension is determined by which chain occupies each label, so a(n) <= 4^(4n).
-- Lower bound: ballot words decode to extensions; words made of a fixed prefix, m balanced
-- blocks (built by pigeonhole on letter counts plus cyclic relabelling) and a fixed suffix give
-- a(n) >= Q^(4m) with Q ~ 256^K/(4K+1)^4, hence liminf a(n)^(1/n) >= 256.

open Finset

namespace OMA.A213978Proof
open OMA.S_oeis_a213978

lemma mem_cells {n : ℕ} {x : ℕ × ℕ × ℕ} :
    x ∈ cells n ↔ (x.1 < 3 ∧ x.2.1 < n ∧ x.2.2 = 0) ∨ (x.1 = 0 ∧ x.2.1 < n ∧ x.2.2 = 1) := by
  rcases x with ⟨a, b, c⟩
  simp [cells]
  omega

def ch (x : ℕ × ℕ × ℕ) : Fin 4 := if x.2.2 = 1 then 3 else if x.1 = 0 then 0 else if x.1 = 1 then 1 else 2

def cellOf (i : Fin 4) (y : ℕ) : ℕ × ℕ × ℕ := if i = 3 then (0, y, 1) else (i.val, y, 0)

lemma cellOf_ch {n : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ cells n) : cellOf (ch x) x.2.1 = x := by
  rcases x with ⟨a, b, c⟩
  rw [mem_cells] at hx
  simp only at hx
  rcases hx with ⟨h1, h2, rfl⟩ | ⟨rfl, h2, rfl⟩
  · interval_cases a <;> simp [ch, cellOf] <;> decide
  · simp [ch, cellOf]

lemma ch_cellOf (i : Fin 4) (y : ℕ) : ch (cellOf i y) = i := by
  fin_cases i <;> simp [ch, cellOf] <;> decide

lemma cellOf_mem {n : ℕ} (i : Fin 4) {y : ℕ} (hy : y < n) : cellOf i y ∈ cells n := by
  rw [mem_cells]
  fin_cases i <;> simp [cellOf, hy] <;> decide

lemma cellOf_col (i : Fin 4) (y : ℕ) : (cellOf i y).2.1 = y := by
  unfold cellOf; split_ifs <;> rfl

lemma col_lt {n : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ cells n) : x.2.1 < n := by
  rw [mem_cells] at hx; omega

lemma cellOf_lt (i : Fin 4) {y y' : ℕ} (h : y < y') : cellOf i y < cellOf i y' := by
  unfold cellOf
  split_ifs
  · exact Prod.mk_lt_mk_of_le_of_lt le_rfl (Prod.mk_lt_mk_of_lt_of_le h le_rfl)
  · exact Prod.mk_lt_mk_of_le_of_lt le_rfl (Prod.mk_lt_mk_of_lt_of_le h le_rfl)

/-- Comparable pairs of cells. -/
lemma rel_cases {n : ℕ} {p q : ℕ × ℕ × ℕ} (hp : p ∈ cells n) (hq : q ∈ cells n) (h : p < q) :
    (ch p = ch q ∧ p.2.1 < q.2.1) ∨
    (p.2.1 ≤ q.2.1 ∧ ((ch p = 0 ∧ ch q = 1) ∨ (ch p = 1 ∧ ch q = 2) ∨ (ch p = 0 ∧ ch q = 2) ∨
      (ch p = 0 ∧ ch q = 3))) := by
  rcases p with ⟨a, b, c⟩
  rcases q with ⟨a', b', c'⟩
  rw [mem_cells] at hp hq
  simp only at hp hq ⊢
  rw [lt_iff_le_and_ne] at h
  obtain ⟨⟨h1, h2, h3⟩, hne⟩ := h
  simp only at h1 h2 h3
  rcases hp with ⟨ha, hb, rfl⟩ | ⟨rfl, hb, rfl⟩ <;>
  rcases hq with ⟨ha', hb', rfl⟩ | ⟨rfl, hb', rfl⟩
  · interval_cases a <;> interval_cases a' <;> simp_all [ch] <;> (try decide) <;> omega
  · interval_cases a <;> simp_all [ch] <;> (try decide) <;> omega
  · omega
  · simp_all [ch]; omega

lemma card_cells (n : ℕ) : (cells n).card = 4 * n := by
  rw [cells, card_union_of_disjoint]
  · simp; ring
  · rw [Finset.disjoint_left]
    rintro ⟨a, b, c⟩ hx hx'
    simp at hx hx'
    omega


abbrev C (n : ℕ) := {x // x ∈ cells n}

def IsExt {n : ℕ} (f : C n → Fin (4 * n)) : Prop :=
  Function.Bijective f ∧ ∀ p q : C n, p.1 < q.1 → f p < f q

def cellC {n : ℕ} (i : Fin 4) (y : Fin n) : C n := ⟨cellOf i y, cellOf_mem i y.2⟩

lemma eq_cellC {n : ℕ} (p : C n) : p = cellC (ch p.1) ⟨p.1.2.1, col_lt p.2⟩ :=
  Subtype.ext (cellOf_ch p.2).symm

lemma ext_eq_orderEmb {n : ℕ} {f : C n → Fin (4 * n)} (hf : IsExt f) (i : Fin 4)
    (S : Finset (Fin (4 * n)))
    (hS : ∀ k, k ∈ S ↔ ch ((Equiv.ofBijective f hf.1).symm k).1 = i) :
    ∃ h : S.card = n, ∀ y : Fin n, f (cellC i y) = S.orderEmbOfFin h y := by
  set e := Equiv.ofBijective f hf.1
  let g : Fin n → Fin (4 * n) := fun y => f (cellC i y)
  have hg : StrictMono g := fun y y' h => hf.2 _ _ (cellOf_lt i h)
  have hSg : S = univ.image g := by
    ext k
    rw [hS, mem_image]
    constructor
    · intro hk
      refine ⟨⟨(e.symm k).1.2.1, col_lt (e.symm k).2⟩, mem_univ _, ?_⟩
      have h1 := eq_cellC (e.symm k)
      rw [hk] at h1
      simp only [g]
      rw [← h1]
      exact e.apply_symm_apply k
    · rintro ⟨y, -, rfl⟩
      have : e.symm (g y) = cellC i y := e.symm_apply_apply _
      rw [this]
      exact ch_cellOf i y
  have hcard : S.card = n := by
    rw [hSg, card_image_of_injective _ hg.injective, card_univ, Fintype.card_fin]
  refine ⟨hcard, fun y => ?_⟩
  have := Finset.orderEmbOfFin_unique hcard (f := g) (fun x => by rw [hSg]; exact mem_image_of_mem _ (mem_univ _)) hg
  exact congrFun this y

theorem upper (n : ℕ) : a n ≤ 4 ^ (4 * n) := by
  classical
  let E := {f : C n → Fin (4 * n) // IsExt f}
  let Φ : E → (Fin (4 * n) → Fin 4) := fun f k => ch ((Equiv.ofBijective f.1 f.2.1).symm k).1
  have hΦ : Function.Injective Φ := by
    rintro ⟨f, hf⟩ ⟨g, hg⟩ hfg
    apply Subtype.ext
    funext p
    simp only
    set i := ch p.1
    let S : Finset (Fin (4 * n)) := univ.filter (fun k => Φ ⟨f, hf⟩ k = i)
    obtain ⟨h1, e1⟩ := ext_eq_orderEmb hf i S (fun k => by simp [S, Φ])
    obtain ⟨h2, e2⟩ := ext_eq_orderEmb hg i S (fun k => by simp only [S, mem_filter, mem_univ, true_and]; rw [congrFun hfg k])
    rw [eq_cellC p, e1, e2]
  show Nat.card E ≤ _
  have := Nat.card_le_card_of_injective Φ hΦ
  rw [Nat.card_eq_fintype_card (α := Fin (4 * n) → Fin 4), Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin] at this
  exact this


/-! ### Lower bound: decoding ballot words -/

def Bal (u : List (Fin 4)) : Prop :=
  u.count 1 ≤ u.count 0 ∧ u.count 2 ≤ u.count 1 ∧ u.count 3 ≤ u.count 0

def Ballot (l : List (Fin 4)) : Prop := ∀ r, Bal (l.take r)

lemma count_take_range (l : List (Fin 4)) (i : Fin 4) :
    ∀ r, r ≤ l.length → ((range r).filter (fun s => l.getD s 0 = i)).card = (l.take r).count i := by
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hr
    have hlt : r < l.length := by omega
    rw [range_add_one, filter_insert, List.take_add_one, List.count_append, ← ih (by omega)]
    have hget : l[r]? = some (l.getD r 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
    rw [hget, Option.toList_some]
    by_cases h : l.getD r 0 = i
    · rw [if_pos h, card_insert_of_notMem (by simp), h]
      simp
    · rw [if_neg h]
      simp only [List.count_cons, List.count_nil, beq_iff_eq, h, if_false]
      omega

lemma count_take_fin {N : ℕ} (l : List (Fin 4)) (hl : l.length = N) (i : Fin 4) (r : ℕ) (hr : r ≤ N) :
    ((univ : Finset (Fin N)).filter (fun s : Fin N => s.val < r ∧ l.getD s.val 0 = i)).card = (l.take r).count i := by
  rw [← count_take_range l i r (by omega), ← card_map Fin.valEmbedding]
  apply congrArg Finset.card
  ext s
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨s, by omega⟩, ⟨h1, h2⟩, rfl⟩

def S {N : ℕ} (l : List (Fin 4)) (i : Fin 4) : Finset (Fin N) := univ.filter (fun s : Fin N => l.getD s.val 0 = i)

lemma card_S {N : ℕ} (l : List (Fin 4)) (hl : l.length = N) (i : Fin 4) :
    (S (N := N) l i).card = l.count i := by
  have h := count_take_fin l hl i N le_rfl
  rw [show l.take N = l from by rw [← hl]; exact List.take_length] at h
  rw [← h]
  apply congrArg Finset.card; ext s; simp [S, s.2]

lemma card_S_le {N : ℕ} (l : List (Fin 4)) (hl : l.length = N) (i : Fin 4) (k : Fin N) :
    ((S (N := N) l i).filter (· ≤ k)).card = (l.take (k + 1)).count i := by
  rw [← count_take_fin l hl i (k + 1) (by omega)]
  apply congrArg Finset.card; ext s
  simp only [S, mem_filter, mem_univ, true_and, Fin.le_def]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, by omega⟩

lemma key {N n : ℕ} (A B : Finset (Fin N)) (hA : A.card = n) (hB : B.card = n) (hd : Disjoint A B)
    (hcnt : ∀ k, (B.filter (· ≤ k)).card ≤ (A.filter (· ≤ k)).card) (y : Fin n) :
    A.orderEmbOfFin hA y < B.orderEmbOfFin hB y := by
  set eA := A.orderEmbOfFin hA
  set eB := B.orderEmbOfFin hB
  have h1 : y.val + 1 ≤ (B.filter (· ≤ eB y)).card := by
    have hsub : (Iic y).map eB.toEmbedding ⊆ B.filter (· ≤ eB y) := by
      intro x hx
      simp only [mem_map, mem_Iic] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      simp only [mem_filter]
      exact ⟨orderEmbOfFin_mem B hB z, eB.le_iff_le.mpr hz⟩
    have := card_le_card hsub
    rw [card_map, Fin.card_Iic] at this
    exact this
  have hne : eA y ≠ eB y := by
    intro h
    exact Finset.disjoint_left.mp hd (orderEmbOfFin_mem A hA y) (h ▸ orderEmbOfFin_mem B hB y)
  by_contra hlt
  have hlt' : eB y < eA y := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne)
  have hsub : A.filter (· ≤ eB y) ⊆ (Iio y).map eA.toEmbedding := by
    intro x hx
    rw [mem_filter] at hx
    have hx1 : x ∈ Set.range eA := by rw [range_orderEmbOfFin]; exact hx.1
    obtain ⟨z, rfl⟩ := hx1
    simp only [mem_map, mem_Iio]
    exact ⟨z, eA.lt_iff_lt.mp (lt_of_le_of_lt hx.2 hlt'), rfl⟩
  have := card_le_card hsub
  rw [card_map, Fin.card_Iio] at this
  have := hcnt (eB y)
  omega


lemma S_disj {N : ℕ} (l : List (Fin 4)) {i j : Fin 4} (h : i ≠ j) :
    Disjoint (S (N := N) l i) (S (N := N) l j) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [S, mem_filter, mem_univ, true_and] at hx hx'
  exact h (hx.symm.trans hx')


lemma hS {n : ℕ} (l : List (Fin 4)) (hl : l.length = 4 * n) (hc : ∀ i, l.count i = n) : ∀ i, (S (N := 4 * n) l i).card = n := fun i => by rw [card_S l hl, hc]

noncomputable def decf {n : ℕ} (l : List (Fin 4)) (hl : l.length = 4 * n) (hc : ∀ i, l.count i = n) : C n → Fin (4 * n) := fun p =>
  (S (N := 4 * n) l (ch p.1)).orderEmbOfFin (hS l hl hc _) ⟨p.1.2.1, col_lt p.2⟩

lemma oe_congr {n : ℕ} (l : List (Fin 4)) (hl : l.length = 4 * n) (hc : ∀ i, l.count i = n) {i j : Fin 4} (hij : i = j) {y y' : Fin n} (hy : y.val = y'.val) :
    (S (N := 4 * n) l i).orderEmbOfFin (hS l hl hc i) y =
      (S (N := 4 * n) l j).orderEmbOfFin (hS l hl hc j) y' := by
  subst hij; rw [Fin.ext hy]

lemma decf_cellC {n : ℕ} (l : List (Fin 4)) (hl : l.length = 4 * n) (hc : ∀ i, l.count i = n) (i : Fin 4) (y : Fin n) :
    decf l hl hc (cellC i y) = (S (N := 4 * n) l i).orderEmbOfFin (hS l hl hc i) y :=
  oe_congr l hl hc (ch_cellOf i y) (cellOf_col i y)

lemma lt_chain {n : ℕ} (l : List (Fin 4)) (hl : l.length = 4 * n) (hc : ∀ i, l.count i = n) (hb : Ballot l) {i j : Fin 4} (hij : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 3)) (y : Fin n) :
    (S (N := 4 * n) l i).orderEmbOfFin (hS l hl hc i) y <
      (S (N := 4 * n) l j).orderEmbOfFin (hS l hl hc j) y := by
  apply key
  · apply S_disj; rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · intro k
    rw [card_S_le l hl, card_S_le l hl]
    have := hb (k + 1)
    unfold Bal at this
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

lemma decf_ext {n : ℕ} (l : List (Fin 4)) (hl : l.length = 4 * n) (hc : ∀ i, l.count i = n) (hb : Ballot l) : IsExt (decf l hl hc) := by
  have hinj : Function.Injective (decf l hl hc) := by
    intro p q hpq
    have hp : decf l hl hc p ∈ S (N := 4 * n) l (ch p.1) := orderEmbOfFin_mem _ _ _
    have hq : decf l hl hc q ∈ S (N := 4 * n) l (ch q.1) := orderEmbOfFin_mem _ _ _
    rw [hpq] at hp
    simp only [S, mem_filter, mem_univ, true_and] at hp hq
    have hch : ch p.1 = ch q.1 := hp.symm.trans hq
    have hcol : p.1.2.1 = q.1.2.1 := by
      have := hpq
      unfold decf at this
      rw [oe_congr l hl hc hch rfl] at this
      have := (Finset.orderEmbOfFin _ _).injective this
      simpa using this
    rw [eq_cellC p, eq_cellC q]
    simp only [hch, hcol]
  refine ⟨(Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩, ?_⟩
  · simp [card_cells]
  · intro p q hpq
    rcases rel_cases p.2 q.2 hpq with ⟨hch, hcol⟩ | ⟨hcol, hcase⟩
    · unfold decf
      rw [oe_congr l hl hc hch (y' := ⟨p.1.2.1, col_lt p.2⟩) rfl]
      exact (OrderEmbedding.lt_iff_lt _).mpr (Fin.mk_lt_mk.mpr hcol)
    · have hmono : ∀ j : Fin 4, (S (N := 4 * n) l j).orderEmbOfFin (hS l hl hc j) ⟨p.1.2.1, col_lt p.2⟩ ≤
          (S (N := 4 * n) l j).orderEmbOfFin (hS l hl hc j) ⟨q.1.2.1, col_lt q.2⟩ :=
        fun j => (OrderEmbedding.le_iff_le _).mpr (Fin.mk_le_mk.mpr hcol)
      unfold decf
      set y : Fin n := ⟨p.1.2.1, col_lt p.2⟩
      set y' : Fin n := ⟨q.1.2.1, col_lt q.2⟩
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [oe_congr l hl hc h1 (y' := y) rfl, oe_congr l hl hc h2 (y' := y') rfl]
        exact lt_of_lt_of_le (lt_chain l hl hc hb (Or.inl ⟨rfl, rfl⟩) y) (hmono 1)
      · rw [oe_congr l hl hc h1 (y' := y) rfl, oe_congr l hl hc h2 (y' := y') rfl]
        exact lt_of_lt_of_le (lt_chain l hl hc hb (Or.inr (Or.inl ⟨rfl, rfl⟩)) y) (hmono 2)
      · rw [oe_congr l hl hc h1 (y' := y) rfl, oe_congr l hl hc h2 (y' := y') rfl]
        exact lt_of_lt_of_le ((lt_chain l hl hc hb (Or.inl ⟨rfl, rfl⟩) y).trans
          (lt_chain l hl hc hb (Or.inr (Or.inl ⟨rfl, rfl⟩)) y)) (hmono 2)
      · rw [oe_congr l hl hc h1 (y' := y) rfl, oe_congr l hl hc h2 (y' := y') rfl]
        exact lt_of_lt_of_le (lt_chain l hl hc hb (Or.inr (Or.inr ⟨rfl, rfl⟩)) y) (hmono 3)


lemma getD_of_decf {n : ℕ} (l : List (Fin 4)) (hl : l.length = 4 * n) (hc : ∀ i, l.count i = n)
    (k : Fin (4 * n)) : ∃ y : Fin n, decf l hl hc (cellC (l.getD k.val 0) y) = k := by
  have hk : k ∈ S (N := 4 * n) l (l.getD k.val 0) := by simp [S]
  have : k ∈ Set.range ((S (N := 4 * n) l (l.getD k.val 0)).orderEmbOfFin (hS l hl hc _)) := by
    rw [range_orderEmbOfFin]; exact hk
  obtain ⟨y, hy⟩ := this
  exact ⟨y, by rw [decf_cellC]; exact hy⟩

lemma mem_S_of_decf {n : ℕ} (l : List (Fin 4)) (hl : l.length = 4 * n) (hc : ∀ i, l.count i = n)
    (i : Fin 4) (y : Fin n) : l.getD (decf l hl hc (cellC i y)).val 0 = i := by
  rw [decf_cellC]
  have := orderEmbOfFin_mem (S (N := 4 * n) l i) (hS l hl hc i) y
  simp only [S, mem_filter, mem_univ, true_and] at this
  exact this

theorem lower_of_finset (n : ℕ) (G : Finset (List (Fin 4)))
    (hG : ∀ l ∈ G, l.length = 4 * n ∧ (∀ i, l.count i = n) ∧ Ballot l) : G.card ≤ a n := by
  classical
  let Ψ : G → {f : C n → Fin (4 * n) // IsExt f} := fun l =>
    ⟨decf l.1 (hG l.1 l.2).1 (hG l.1 l.2).2.1, decf_ext _ _ _ (hG l.1 l.2).2.2⟩
  have hΨ : Function.Injective Ψ := by
    rintro ⟨l, hlG⟩ ⟨l', hlG'⟩ h
    have hf := congrArg Subtype.val h
    simp only [Ψ] at hf
    obtain ⟨hl, hc, -⟩ := hG l hlG
    obtain ⟨hl', hc', -⟩ := hG l' hlG'
    apply Subtype.ext
    simp only
    apply List.ext_getElem (hl.trans hl'.symm)
    intro k hk hk'
    have hgd : ∀ m : List (Fin 4), (hm : k < m.length) → m[k]'hm = m.getD k 0 := fun m hm => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]; rfl
    rw [hgd l hk, hgd l' hk']
    obtain ⟨y, hy⟩ := getD_of_decf l hl hc ⟨k, by omega⟩
    have h2 := mem_S_of_decf l' hl' hc' (l.getD k 0) y
    rw [← hf, hy] at h2
    exact h2.symm
  have h2 : a n = Nat.card {f : C n → Fin (4 * n) // IsExt f} := rfl
  rw [h2]
  have := Nat.card_le_card_of_injective Ψ hΨ
  rwa [Nat.card_eq_fintype_card (α := G), Fintype.card_coe] at this

lemma ballot_append (l u : List (Fin 4)) (hl : Ballot l) (hu : ∀ q, Bal (l ++ u.take q)) :
    Ballot (l ++ u) := by
  intro r
  rw [List.take_append]
  by_cases hr : r ≤ l.length
  · rw [Nat.sub_eq_zero_of_le hr, List.take_zero, List.append_nil]; exact hl r
  · rw [List.take_of_length_le (by omega)]; exact hu _

lemma ballot_nil : Ballot [] := by
  intro r; simp [Bal]

lemma ballot_rep (l : List (Fin 4)) (x : Fin 4) (k : ℕ) (hl : Ballot l)
    (h : ∀ j ≤ k, Bal (l ++ List.replicate j x)) : Ballot (l ++ List.replicate k x) := by
  apply ballot_append l _ hl
  intro q
  rw [List.take_replicate]
  exact h _ (min_le_right _ _)

lemma sum_count (u : List (Fin 4)) : u.count 0 + u.count 1 + u.count 2 + u.count 3 = u.length := by
  induction u with
  | nil => simp
  | cons x u ih =>
    simp only [List.count_cons, List.length_cons, beq_iff_eq]
    fin_cases x <;> simp <;> omega

lemma count_map_add (u : List (Fin 4)) (c i : Fin 4) :
    (u.map (· + c)).count i = u.count (i - c) := by
  have := List.count_map_of_injective u (· + c) (add_left_injective c) (i - c)
  simpa using this

lemma count_take_le (u : List (Fin 4)) (q : ℕ) (i : Fin 4) : (u.take q).count i ≤ u.count i :=
  (List.take_sublist q u).count_le i

def blk (x : List (Fin 4) × List (Fin 4) × List (Fin 4) × List (Fin 4)) : List (Fin 4) :=
  x.1 ++ x.2.1.map (· + 1) ++ x.2.2.1.map (· + 2) ++ x.2.2.2.map (· + 3)

lemma blocks_exist (K : ℕ) : ∃ T : Finset (List (Fin 4)),
    (∀ b ∈ T, b.length = 4 * (4 * K) ∧ ∀ i, b.count i = 4 * K) ∧
    ∃ Q : ℕ, 4 ^ (4 * K) < (4 * K + 1) ^ 4 * (Q + 1) ∧ Q ^ 4 ≤ T.card := by
  classical
  let V : Finset (List (Fin 4)) := univ.image (fun g : Fin (4 * K) → Fin 4 => List.ofFn g)
  have hVc : V.card = 4 ^ (4 * K) := by
    rw [card_image_of_injective _ List.ofFn_injective, card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hVl : ∀ u ∈ V, u.length = 4 * K := by
    intro u hu; simp only [V, mem_image] at hu; obtain ⟨g, -, rfl⟩ := hu; simp
  let cv : List (Fin 4) → Fin 4 → ℕ := fun u i => u.count i
  let t : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ => range (4 * K + 1))
  have htc : t.card = (4 * K + 1) ^ 4 := by simp [t]
  have hmaps : ∀ u ∈ V, cv u ∈ t := by
    intro u hu
    simp only [t, Fintype.mem_piFinset, mem_range, cv]
    intro i
    have := List.count_le_length (a := i) (l := u)
    rw [hVl u hu] at this; omega
  set Q := 4 ^ (4 * K) / (4 * K + 1) ^ 4
  have hQlt : 4 ^ (4 * K) < (4 * K + 1) ^ 4 * (Q + 1) := Nat.lt_mul_div_succ _ (by positivity)
  by_cases hQ : Q = 0
  · exact ⟨∅, by simp, Q, hQlt, by simp [hQ]⟩
  obtain ⟨κ, -, hκ⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to hmaps
    ⟨fun _ => 0, by simp [t]⟩ (n := Q) (by rw [htc, hVc]; exact Nat.mul_div_le _ _)
  set F := V.filter (fun u => cv u = κ)
  have hF : ∀ u ∈ F, u.length = 4 * K ∧ ∀ i, u.count i = κ i := by
    intro u hu
    rw [mem_filter] at hu
    exact ⟨hVl u hu.1, fun i => congrFun hu.2 i⟩
  have hκsum : κ 0 + κ 1 + κ 2 + κ 3 = 4 * K := by
    obtain ⟨u, hu⟩ : F.Nonempty := by
      rw [← card_pos]
      have : Q ≤ F.card := hκ
      exact lt_of_lt_of_le (Nat.pos_of_ne_zero hQ) this
    have := sum_count u
    rw [(hF u hu).1, (hF u hu).2, (hF u hu).2, (hF u hu).2, (hF u hu).2] at this
    exact this
  refine ⟨(F ×ˢ F ×ˢ F ×ˢ F).image blk, ?_, Q, hQlt, ?_⟩
  · intro b hb
    simp only [mem_image, mem_product] at hb
    obtain ⟨⟨x1, x2, x3, x4⟩, ⟨h1, h2, h3, h4⟩, rfl⟩ := hb
    refine ⟨?_, fun i => ?_⟩
    · simp only [blk, List.length_append, List.length_map, (hF _ h1).1, (hF _ h2).1, (hF _ h3).1,
        (hF _ h4).1]
      ring
    · simp only [blk, List.count_append, count_map_add, (hF _ h1).2, (hF _ h2).2, (hF _ h3).2,
        (hF _ h4).2]
      have m1 : (-1 : Fin 4) = 3 := rfl
      have m2 : (-2 : Fin 4) = 2 := rfl
      have m3 : (-3 : Fin 4) = 1 := rfl
      fin_cases i <;> simp [m1, m2, m3] <;> omega
  · rw [card_image_of_injOn]
    · simp only [card_product]
      have : Q ≤ F.card := hκ
      calc Q ^ 4 ≤ F.card ^ 4 := Nat.pow_le_pow_left this 4
        _ = _ := by ring
    · rintro ⟨x1, x2, x3, x4⟩ hx ⟨y1, y2, y3, y4⟩ hy hxy
      simp only [coe_product, Set.mem_prod, mem_coe] at hx hy
      have hm : ∀ c : Fin 4, Function.Injective (List.map (· + c)) :=
        fun c => List.map_injective_iff.mpr (add_left_injective c)
      simp only [blk] at hxy
      have L := fun u (hu : u ∈ F) => (hF u hu).1
      obtain ⟨e1, e4⟩ := List.append_inj hxy (by
        simp only [List.length_append, List.length_map, L _ hx.1, L _ hx.2.1, L _ hx.2.2.1,
          L _ hy.1, L _ hy.2.1, L _ hy.2.2.1])
      obtain ⟨e1, e3⟩ := List.append_inj e1 (by
        simp only [List.length_append, List.length_map, L _ hx.1, L _ hx.2.1, L _ hy.1, L _ hy.2.1])
      obtain ⟨e1, e2⟩ := List.append_inj e1 (by
        simp only [L _ hx.1, L _ hy.1])
      simp only [e1, hm _ e2, hm _ e3, hm _ e4]

def pre (M : ℕ) : List (Fin 4) := List.replicate (2 * M) 0 ++ List.replicate M 1

def Gs (M : ℕ) (T : Finset (List (Fin 4))) : ℕ → Finset (List (Fin 4))
  | 0 => {pre M}
  | t + 1 => (Gs M T t ×ˢ T).image (fun x => x.1 ++ x.2)

def Inv (M t : ℕ) (l : List (Fin 4)) : Prop :=
  l.length = 3 * M + 4 * M * t ∧ l.count 0 = 2 * M + t * M ∧ l.count 1 = M + t * M ∧
    l.count 2 = t * M ∧ l.count 3 = t * M ∧ Ballot l

lemma count_app_rep (l : List (Fin 4)) (x i : Fin 4) (j : ℕ) :
    (l ++ List.replicate j x).count i = l.count i + if x = i then j else 0 := by
  simp [List.count_append, List.count_replicate]

lemma Gs_inv (M : ℕ) (T : Finset (List (Fin 4)))
    (hT : ∀ b ∈ T, b.length = 4 * M ∧ ∀ i, b.count i = M) : ∀ t, ∀ l ∈ Gs M T t, Inv M t l := by
  intro t
  induction t with
  | zero =>
    intro l hl
    simp only [Gs, mem_singleton] at hl
    subst hl
    refine ⟨by simp [pre]; ring, by simp [pre, List.count_replicate],
      by simp [pre, List.count_replicate], by simp [pre, List.count_replicate],
      by simp [pre, List.count_replicate], ?_⟩
    unfold pre
    apply ballot_rep _ _ _ (by
      have := ballot_rep [] 0 (2 * M) ballot_nil (fun j hj => by
        simp only [List.nil_append, Bal, List.count_replicate]; simp)
      simpa using this)
    intro j hj
    simp only [Bal, count_app_rep, List.count_replicate]
    simp
    omega
  | succ t ih =>
    intro l hl
    simp only [Gs, mem_image, mem_product] at hl
    obtain ⟨⟨l0, b⟩, ⟨h0, hb⟩, rfl⟩ := hl
    obtain ⟨L, c0, c1, c2, c3, hB⟩ := ih l0 h0
    obtain ⟨bl, bc⟩ := hT b hb
    simp only
    refine ⟨by simp [L, bl]; ring, by simp [List.count_append, c0, bc]; ring,
      by simp [List.count_append, c1, bc]; ring, by simp [List.count_append, c2, bc]; ring,
      by simp [List.count_append, c3, bc]; ring, ?_⟩
    apply ballot_append _ _ hB
    intro q
    have k0 := count_take_le b q 0
    have k1 := count_take_le b q 1
    have k2 := count_take_le b q 2
    have k3 := count_take_le b q 3
    rw [bc] at k0 k1 k2 k3
    simp only [Bal, List.count_append, c0, c1, c2, c3]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith

lemma Gs_card (M : ℕ) (T : Finset (List (Fin 4)))
    (hT : ∀ b ∈ T, b.length = 4 * M ∧ ∀ i, b.count i = M) : ∀ t, (Gs M T t).card = T.card ^ t := by
  intro t
  induction t with
  | zero => simp [Gs]
  | succ t ih =>
    simp only [Gs]
    rw [card_image_of_injOn, card_product, ih, pow_succ]
    rintro ⟨x1, x2⟩ hx ⟨y1, y2⟩ hy hxy
    simp only [coe_product, Set.mem_prod, mem_coe] at hx hy hxy
    have := List.append_inj hxy (by rw [(Gs_inv M T hT t x1 hx.1).1, (Gs_inv M T hT t y1 hy.1).1])
    rw [this.1, this.2]

def suf (M m n : ℕ) : List (Fin 4) → List (Fin 4) := fun l =>
  (((l ++ List.replicate (n - (2 * M + m * M)) 0) ++ List.replicate (n - (M + m * M)) 1) ++
    List.replicate (n - m * M) 2) ++ List.replicate (n - m * M) 3

lemma grow (M : ℕ) (T : Finset (List (Fin 4)))
    (hT : ∀ b ∈ T, b.length = 4 * M ∧ ∀ i, b.count i = M) (m n : ℕ) (h : (m + 2) * M ≤ n) :
    ∀ l ∈ Gs M T m, (suf M m n l).length = 4 * n ∧ (∀ i, (suf M m n l).count i = n) ∧
      Ballot (suf M m n l) := by
  intro l hl
  obtain ⟨L, c0, c1, c2, c3, hB⟩ := Gs_inv M T hT m l hl
  refine ⟨?_, ?_, ?_⟩
  · simp only [suf, List.length_append, List.length_replicate, L]
    have : m * M ≤ n := by nlinarith
    have : 2 * M + m * M ≤ n := by nlinarith
    rw [show 4 * M * m = 4 * (m * M) by ring]
    omega
  · intro i
    have : 2 * M + m * M ≤ n := by nlinarith
    have hm : m * M ≤ n := by nlinarith
    fin_cases i <;> simp [suf, List.count_append,
      List.count_replicate] <;> omega
  · have : 2 * M + m * M ≤ n := by nlinarith
    unfold suf
    apply ballot_rep _ _ _ _ (fun j hj => by
      simp only [Bal, count_app_rep]; simp [c0, c1, c2, c3]; omega)
    apply ballot_rep _ _ _ _ (fun j hj => by
      simp only [Bal, count_app_rep]; simp [c0, c1, c2, c3]; omega)
    apply ballot_rep _ _ _ _ (fun j hj => by
      simp only [Bal, count_app_rep]; simp [c0, c1, c2, c3]; omega)
    apply ballot_rep _ _ _ hB (fun j hj => by
      simp only [Bal, count_app_rep]; simp [c0, c1, c2, c3]; omega)


theorem lower (K m n : ℕ) (h : (m + 2) * (4 * K) ≤ n) :
    ∃ Q : ℕ, 4 ^ (4 * K) < (4 * K + 1) ^ 4 * (Q + 1) ∧ Q ^ (4 * m) ≤ a n := by
  classical
  obtain ⟨T, hT, Q, hQ, hQT⟩ := blocks_exist K
  refine ⟨Q, hQ, ?_⟩
  have hG := grow (4 * K) T hT m n h
  have hinj : Set.InjOn (suf (4 * K) m n) (Gs (4 * K) T m) := by
    intro x _ y _ hxy
    simp only [suf] at hxy
    exact List.append_cancel_right (List.append_cancel_right (List.append_cancel_right
      (List.append_cancel_right hxy)))
  have := lower_of_finset n ((Gs (4 * K) T m).image (suf (4 * K) m n)) (by
    intro l hl
    simp only [mem_image] at hl
    obtain ⟨l0, hl0, rfl⟩ := hl
    exact hG l0 hl0)
  rw [card_image_of_injOn hinj, Gs_card (4 * K) T hT m] at this
  calc Q ^ (4 * m) = (Q ^ 4) ^ m := by ring
    _ ≤ T.card ^ m := Nat.pow_le_pow_left hQT m
    _ ≤ a n := this

open Filter Topology

lemma exK (c : ℝ) (hc1 : 1 < c) (hc : c < 256) :
    ∃ K : ℕ, 1 ≤ K ∧ 2 * (4 * (K : ℝ) + 1) ^ 4 * c ^ K ≤ 256 ^ K := by
  have hr : 1 < 256 / c := by rw [lt_div_iff₀ (by linarith)]; linarith
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 4 hr
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 1250))).exists_forall_of_atTop
  set K := max N 1
  refine ⟨K, le_max_right _ _, ?_⟩
  have h1 := hN K (le_max_left _ _)
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast le_max_right N 1
  have hrK : 0 < (256 / c) ^ K := by positivity
  rw [div_lt_iff₀ hrK] at h1
  have h2 : (4 * (K : ℝ) + 1) ^ 4 ≤ 625 * (K : ℝ) ^ 4 := by
    have : 4 * (K : ℝ) + 1 ≤ 5 * K := by linarith
    calc (4 * (K : ℝ) + 1) ^ 4 ≤ (5 * K) ^ 4 := by gcongr
      _ = 625 * (K : ℝ) ^ 4 := by ring
  have hcK : 0 < c ^ K := by positivity
  rw [div_pow] at h1 hrK
  have h3 : 2 * (4 * (K : ℝ) + 1) ^ 4 < 256 ^ K / c ^ K := by nlinarith
  rw [lt_div_iff₀ hcK] at h3
  linarith

theorem main' : Tendsto (fun n : ℕ => ((a n : ℝ)) ^ (1 / (n : ℝ))) atTop (nhds 256) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    set c := (max b 255 + 256) / 2 with hcdef
    have hc1 : 1 < c := by have := le_max_right b 255; linarith
    have hcb : b < c := by have := le_max_left b 255; have := max_lt hb (by norm_num : (255:ℝ) < 256); linarith
    have hc : c < 256 := by have := max_lt hb (by norm_num : (255:ℝ) < 256); linarith
    obtain ⟨K, hK1, hK⟩ := exK c hc1 hc
    have hlim : Tendsto (fun n : ℕ => c ^ (1 - 12 * (K : ℝ) / (n : ℝ))) atTop (𝓝 c) := by
      have h0 : Tendsto (fun n : ℕ => 1 - 12 * (K : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        have := tendsto_const_div_atTop_nhds_zero_nat (12 * (K : ℝ))
        simpa using (tendsto_const_nhds (x := (1:ℝ))).sub this
      have := ((Real.continuousAt_const_rpow (a := c) (b := 1) (by positivity)).tendsto).comp h0
      rw [Real.rpow_one] at this
      exact this
    filter_upwards [hlim.eventually (lt_mem_nhds hcb), eventually_ge_atTop (8 * K)] with n hn hn8
    set m := n / (4 * K) - 2
    have hK4 : 0 < 4 * K := by omega
    have hq : 2 ≤ n / (4 * K) := by
      rw [Nat.le_div_iff_mul_le hK4]; omega
    have hm2 : (m + 2) * (4 * K) ≤ n := by
      rw [show m + 2 = n / (4 * K) by omega]; exact Nat.div_mul_le_self n (4 * K)
    have hmlow : n ≤ 4 * K * m + 12 * K := by
      have := Nat.lt_div_mul_add (a := n) hK4
      have e : n / (4 * K) = m + 2 := by omega
      rw [e] at this
      nlinarith
    obtain ⟨Q, hQ, hQa⟩ := lower K m n hm2
    -- Q ≥ c^K
    have hQc : c ^ K ≤ (Q : ℝ) := by
      by_contra hlt
      push Not at hlt
      have hQr : (4 : ℝ) ^ (4 * K) < (4 * K + 1) ^ 4 * (Q + 1) := by exact_mod_cast hQ
      have e256 : (4 : ℝ) ^ (4 * K) = 256 ^ K := by rw [pow_mul]; norm_num
      rw [e256] at hQr
      have hcK : 1 ≤ c ^ K := one_le_pow₀ hc1.le
      have : (4 * (K : ℝ) + 1) ^ 4 * (Q + 1) ≤ (4 * (K : ℝ) + 1) ^ 4 * (2 * c ^ K) := by
        gcongr; linarith
      linarith
    have hn0 : (0 : ℝ) < n := by
      have : 0 < n := by omega
      exact_mod_cast this
    have ha : c ^ (4 * K * m) ≤ (a n : ℝ) := by
      calc c ^ (4 * K * m) = (c ^ K) ^ (4 * m) := by rw [← pow_mul]; ring_nf
        _ ≤ (Q : ℝ) ^ (4 * m) := by gcongr
        _ ≤ (a n : ℝ) := by exact_mod_cast hQa
    have hstep : c ^ (1 - 12 * (K : ℝ) / (n : ℝ)) ≤ ((a n : ℝ)) ^ (1 / (n : ℝ)) := by
      calc c ^ (1 - 12 * (K : ℝ) / (n : ℝ)) ≤ c ^ (((4 * K * m : ℕ) : ℝ) * (1 / (n : ℝ))) := by
            apply Real.rpow_le_rpow_of_exponent_le hc1.le
            have : (n : ℝ) ≤ 4 * K * m + 12 * K := by exact_mod_cast hmlow
            rw [show ((4 * K * m : ℕ) : ℝ) * (1 / (n : ℝ)) = (4 * K * m : ℝ) / n by push_cast; ring,
              sub_le_iff_le_add, ← add_div, le_div_iff₀ hn0]
            linarith
        _ = (c ^ (4 * K * m)) ^ (1 / (n : ℝ)) := by
            rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
        _ ≤ ((a n : ℝ)) ^ (1 / (n : ℝ)) := by
            apply Real.rpow_le_rpow (by positivity) ha (by positivity)
    linarith
  · intro b hb
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : (a n : ℝ) ≤ (256 : ℝ) ^ n := by
      have : (a n : ℝ) ≤ ((4 ^ (4 * n) : ℕ) : ℝ) := by exact_mod_cast upper n
      rw [Nat.cast_pow, pow_mul] at this; norm_num at this; exact this
    calc ((a n : ℝ)) ^ (1 / (n : ℝ)) ≤ ((256 : ℝ) ^ n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = 256 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          rw [mul_one_div_cancel hn0.ne', Real.rpow_one]
      _ < b := hb

end OMA.A213978Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a213978.main := OMA.A213978Proof.main'
