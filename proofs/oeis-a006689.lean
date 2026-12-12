import OMAStatements.S_oeis_a006689
import Mathlib.Data.List.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finite.Prod
import Mathlib.Data.List.Lex
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Max

namespace OMA.A006689

inductive q1 : ℕ → ℕ → Type
  | seed : q1 1 0
  | old {s j : ℕ} (pre : q1 s j) (room : j < 2*s) (target : Fin s) : q1 s (j+1)
  | fresh {s j : ℕ} (pre : q1 s j) (room : j < 2*s) : q1 (s+1) (j+1)

abbrev q0 (n : ℕ) := q1 n (2*n)

def q1.values : q1 s j → List ℕ
  | .seed => []
  | .old pre _ target => pre.values ++ [target.val]
  | @q1.fresh s _ pre _ => pre.values ++ [s]

theorem q1.values_length (pre : q1 s j) : pre.values.length = j := by
  induction pre <;> simp_all [q1.values]

theorem q1.seen_pos (pre : q1 s j) : 0 < s := by
  induction pre <;> omega

theorem q1.seen_le_scanned (pre : q1 s j) : s ≤ j + 1 := by
  induction pre <;> omega

theorem q1.scanned_upper (pre : q1 s j) : j ≤ 2*s := by
  cases pre <;> omega

theorem q1.values_lt (pre : q1 s j) {x : ℕ} (hx : x ∈ pre.values) : x < s := by
  induction pre with
  | seed => simp [q1.values] at hx
  | old p room target ih =>
    simp only [q1.values, List.mem_append, List.mem_singleton] at hx
    exact hx.elim ih (fun e => e.symm ▸ target.isLt)
  | fresh p room ih =>
    simp only [q1.values, List.mem_append, List.mem_singleton] at hx
    exact hx.elim (fun h => (ih h).trans (Nat.lt_succ_self _))
      (fun h => h.symm ▸ Nat.lt_succ_self _)

theorem q1.mem_values_of_pos (pre : q1 s j) {x : ℕ} (hx : 0 < x) (hxs : x < s) :
    x ∈ pre.values := by
  induction pre with
  | seed => omega
  | old p room target ih => exact List.mem_append_left _ (ih hxs)
  | @fresh s j p room ih =>
    by_cases h : x < s
    · exact List.mem_append_left _ (ih h)
    · exact List.mem_append_right _ (List.mem_singleton.mpr (by omega))

end OMA.A006689

namespace OMA.A006689

def q2 (w : List ℕ) (j : ℕ) : Finset ℕ :=
  insert 0 (w.take j).toFinset

def q3 (w : List ℕ) : Prop :=
  ∀ j (hj : j < w.length), j < 2 * (q2 w j).card ∧
    w[j] ≤ (q2 w j).card

def q4 (n : ℕ) (w : List ℕ) : Prop :=
  w.length = 2*n ∧ (∀ x ∈ w, x < n) ∧ q3 w

end OMA.A006689

namespace OMA.A006689

open Finset

theorem q5 (w : List ℕ) {j k : ℕ} (h : j ≤ k) :
    q2 w j ⊆ q2 w k := by
  intro x hx
  simp only [q2, Finset.mem_insert, List.mem_toFinset] at hx ⊢
  exact hx.imp_right (fun hm => (List.take_sublist_take_left (l := w) h).subset hm)

theorem q6 {w : List ℕ} {j : ℕ} (hj : j < w.length) :
    q2 w (j+1) = insert w[j] (q2 w j) := by
  ext x
  simp only [q2, List.take_succ_eq_append_getElem hj, Finset.mem_insert,
    List.mem_toFinset, List.mem_append, List.mem_singleton]
  constructor
  · rintro (h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  · rintro (h | h | h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

theorem q7 {w : List ℕ} (h : q3 w) (j : ℕ) (hj : j ≤ w.length) :
    q2 w j = range (q2 w j).card := by
  induction j with
  | zero => simp [q2, range_one]
  | succ j ih =>
    have hlt : j < w.length := hj
    have hp := ih hlt.le
    obtain ⟨_, hx⟩ := h j hlt
    let s := (q2 w j).card
    change w[j] ≤ s at hx
    change q2 w j = range s at hp
    rw [q6 hlt, hp]
    by_cases hi : w[j] < s
    · rw [Finset.insert_eq_of_mem (mem_range.mpr hi), card_range]
    · have he : w[j] = s := by omega
      rw [he, ← Finset.range_add_one, card_range]

theorem q8 {n : ℕ} {w : List ℕ} (hn : 1 ≤ n) (h : q4 n w) :
    q2 w w.length = range n := by
  obtain ⟨hlen, hbound, hv⟩ := h
  rw [q7 hv _ le_rfl]
  congr
  have hub : (q2 w w.length).card ≤ n := by
    rw [← card_range n]
    apply card_le_card
    intro x hx
    simp only [q2, List.take_length, Finset.mem_insert, List.mem_toFinset] at hx
    exact mem_range.mpr (hx.elim (fun h => h ▸ hn) (hbound x))
  let j := w.length - 1
  have hj : j < w.length := by dsimp [j]; omega
  obtain ⟨hroom, _⟩ := hv j hj
  have hcard := card_le_card (q5 w hj.le)
  dsimp [j] at hroom hcard
  omega

private theorem q9 {s j : ℕ} (p : q1 s j) :
    q2 p.values j = range s := by
  ext x
  have ht : p.values.take j = p.values := by
    simpa only [p.values_length] using (List.take_length (l := p.values))
  simp only [q2, ht, Finset.mem_insert, List.mem_toFinset, mem_range]
  constructor
  · rintro (rfl | h)
    · exact p.seen_pos
    · exact p.values_lt h
  · intro hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · exact Or.inr (p.mem_values_of_pos (Nat.pos_of_ne_zero hx0) hx)

private theorem qa {w : List ℕ} {a : ℕ} (h : q3 w)
    (hroom : w.length < 2*(q2 w w.length).card)
    (ha : a ≤ (q2 w w.length).card) : q3 (w ++ [a]) := by
  intro j hj
  by_cases hjw : j < w.length
  · have hseen : q2 (w ++ [a]) j = q2 w j := by
      simp [q2, List.take_append_of_le_length hjw.le]
    rw [hseen, List.getElem_append_left hjw]
    exact h j hjw
  · have e : j = w.length := by simp only [List.length_append, List.length_singleton] at hj; omega
    subst j
    have hseen : q2 (w ++ [a]) w.length = q2 w w.length := by
      simp [q2, List.take_append_of_le_length le_rfl]
    rw [hseen]
    refine ⟨hroom, ?_⟩
    simpa using ha

theorem qb {s j : ℕ} (p : q1 s j) : q3 p.values := by
  induction p with
  | seed =>
    simp [q3, q1.values]
  | old p h t ih =>
    rw [q1.values]
    apply qa ih
    · rw [p.values_length, q9, card_range]
      exact h
    · rw [p.values_length, q9, card_range]
      exact t.isLt.le
  | fresh p h ih =>
    rw [q1.values]
    apply qa ih
    · rw [p.values_length, q9, card_range]
      exact h
    · rw [p.values_length, q9, card_range]

private def qc {s t j k : ℕ} (hs : s = t) (hj : j = k)
    (p : q1 s j) : q1 t k := by
  cases hs
  cases hj
  exact p

private theorem qd {s t j k : ℕ} (hs : s = t) (hj : j = k) (p : q1 s j) :
    (qc hs hj p).values = p.values := by
  cases hs
  cases hj
  rfl

private theorem qe {w : List ℕ} (h : q3 w) (j : ℕ) (hj : j ≤ w.length) :
    ∃ p : q1 (q2 w j).card j, p.values = w.take j := by
  induction j with
  | zero =>
    have hs : 1 = (q2 w 0).card := by simp [q2]
    exact ⟨qc hs rfl q1.seed, (qd hs rfl q1.seed).trans (by simp [q1.values])⟩
  | succ j ih =>
    have hj' : j < w.length := hj
    obtain ⟨pre, hpre⟩ := ih hj'.le
    let s := (q2 w j).card
    obtain ⟨hroom, ha⟩ := h j hj'
    have hseen : q2 w j = range s := q7 h j hj'.le
    by_cases hlt : w[j] < s
    · have hs : s = (q2 w (j+1)).card := by
        rw [q6 hj', hseen, Finset.insert_eq_of_mem (mem_range.mpr hlt), card_range]
      let old : q1 s (j+1) := q1.old pre hroom ⟨w[j], hlt⟩
      refine ⟨qc hs rfl old, (qd hs rfl old).trans ?_⟩
      change pre.values ++ [w[j]] = w.take (j+1)
      rw [hpre, List.take_succ_eq_append_getElem hj']
    · have he : w[j] = s := by
        change w[j] ≤ s at ha
        omega
      have hs : s+1 = (q2 w (j+1)).card := by
        rw [q6 hj', hseen, he, ← Finset.range_add_one, card_range]
      let fresh : q1 (s+1) (j+1) := q1.fresh pre hroom
      refine ⟨qc hs rfl fresh, (qd hs rfl fresh).trans ?_⟩
      change pre.values ++ [s] = w.take (j+1)
      rw [hpre, List.take_succ_eq_append_getElem hj', he]

private theorem qf {s t j : ℕ} {p : q1 s j} {q : q1 t j}
    (h : p.values = q.values) : s = t := by
  have e : range s = range t := by rw [← q9 p, h, q9 q]
  simpa only [card_range] using congrArg Finset.card e

private theorem qg (s j : ℕ) : Function.Injective (@q1.values s j) := by
  intro p q h
  induction j generalizing s with
  | zero => cases p; cases q; rfl
  | succ j ih =>
    cases p with
    | old p hp t =>
      cases q with
      | old q hq u =>
        obtain ⟨hpre, hlast⟩ := List.append_inj' h (by simp)
        have h' := ih _ hpre
        have ht : t = u := Fin.ext (List.cons.inj hlast).1
        subst q
        subst u
        rfl
      | fresh q hq =>
        have hv := List.append_inj_left' h (by simp)
        have he := qf hv
        omega
    | fresh p hp =>
      cases q with
      | old q hq u =>
        have hv := List.append_inj_left' h (by simp)
        have he := qf hv
        omega
      | fresh q hq =>
        have hv := List.append_inj_left' h (by simp)
        have he := ih _ hv
        subst q
        rfl

noncomputable def qh (n : ℕ) (hn : 1 ≤ n) :
    {w : List ℕ // q4 n w} ≃ q0 n :=
  (Equiv.ofBijective (fun p : q0 n =>
    (⟨p.values, p.values_length, fun _ => p.values_lt, qb p⟩ :
      {w : List ℕ // q4 n w})) (by
    constructor
    · intro p q he
      exact qg n (2*n) (congrArg Subtype.val he)
    · intro W
      obtain ⟨p, hp⟩ := qe W.property.2.2 W.val.length le_rfl
      have hs : (q2 W.val W.val.length).card = n := by
        rw [q8 hn W.property, card_range]
      have hj := W.property.1
      refine ⟨qc hs hj p, Subtype.ext ((qd hs hj p).trans ?_)⟩
      simpa using hp)).symm

end OMA.A006689

namespace OMA.A006689

open OMA.S_oeis_a006689

private abbrev Guard (h : Prop) := {_u : Unit // h}

private theorem qi (p : Prop) [Decidable p] :
    Nat.card (Guard p) = if p then 1 else 0 := by
  by_cases h : p
  · rw [if_pos h]
    exact Nat.card_of_subsingleton (⟨(), h⟩ : Guard p)
  · rw [if_neg h]
    exact Nat.card_eq_zero.mpr (Or.inl ⟨fun x => h x.property⟩)

private def qj (s : ℕ) : q1 s 0 ≃ Guard (s = 1) where
  toFun p := by cases p; exact ⟨(), rfl⟩
  invFun h := h.property.symm ▸ q1.seed
  left_inv p := by cases p; rfl
  right_inv h := by apply Subsingleton.elim

private def qk (s j : ℕ) : q1 (s+1) (j+1) ≃
    (q1 (s+1) j × Fin (s+1) × Guard (j < 2 * (s+1))) ⊕
      (q1 s j × Guard (j < 2 * s)) where
  toFun p :=
    match p with
    | .old pre h t => Sum.inl (pre, t, ⟨(), h⟩)
    | .fresh pre h => Sum.inr (pre, ⟨(), h⟩)
  invFun x :=
    match x with
    | Sum.inl (pre, t, h) => .old pre h.property t
    | Sum.inr (pre, h) => .fresh pre h.property
  left_inv p := by cases p <;> rfl
  right_inv x := by
    rcases x with ⟨pre, t, ⟨⟨⟩, h⟩⟩ | ⟨pre, ⟨⟨⟩, h⟩⟩ <;> rfl

private instance zeroPrefix_isEmpty (j : ℕ) : IsEmpty (q1 0 j) :=
  ⟨fun pre => Nat.lt_irrefl 0 pre.seen_pos⟩

private theorem ql (s j : ℕ) : Finite (q1 s j) := by
  induction j generalizing s with
  | zero => exact Finite.of_equiv _ (qj s).symm
  | succ j ih =>
    cases s with
    | zero => infer_instance
    | succ s =>
      have (t : ℕ) : Finite (q1 t j) := ih t
      exact Finite.of_equiv _ (qk s j).symm

private theorem qm {s j : ℕ} (h : j+1 < s) :
    Nat.card (q1 s j) = 0 :=
  Nat.card_eq_zero.mpr (Or.inl ⟨fun pre => (Nat.not_le_of_gt h) pre.seen_le_scanned⟩)

private theorem qn (s j : ℕ) :
    Nat.card (q1 (s+1) (j+1)) =
      (if j < 2*(s+1) then (s+1) * Nat.card (q1 (s+1) j) else 0) +
        (if j < 2*s then Nat.card (q1 s j) else 0) := by
  have (t l : ℕ) : Finite (q1 t l) := ql t l
  rw [Nat.card_congr (qk s j), Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_prod,
    Nat.card_fin, qi, qi]
  by_cases hp : j < 2*(s+1) <;> by_cases hq : j < 2*s <;> simp_all [Nat.mul_comm]

private theorem qo (s k : ℕ) (hk : 1 < k) :
    P (s+1) k =
      if k = s+1 then s * P (s+1) (k-1)
      else if k < s+1 then P s k + s * P (s+1) (k-1) else 0 := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t+2 := ⟨k-2, by omega⟩
  rw [P] <;> first | rfl | omega

private theorem qp (s j : ℕ) (hs : 0 < s) (hfill : s ≤ j+1) (hroom : j < 2*s) :
    Nat.card (q1 s j) = P (s+1) (j+2-s) := by
  induction j generalizing s with
  | zero =>
    obtain rfl : s = 1 := by omega
    rw [Nat.card_congr (qj 1), qi]
    simp [P]
  | succ j ih =>
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    rw [qn, if_pos (by omega : j < 2*(s+1))]
    have hindex : j+1+2-(s+1) = j+2-s := by omega
    rw [hindex]
    by_cases hfirst : s = j+1
    · have hbefore : j+1 < s+1 := by omega
      have hroom' : j < 2*s := by omega
      rw [qm hbefore, if_pos hroom', mul_zero, zero_add,
        ih s (by omega) (by omega) hroom', show j+2-s=1 by omega]
      simp [P]
    · have hold : s+1 ≤ j+1 := by omega
      have hnext : 1 < j+2-s := by omega
      have hshift : j+2-(s+1) = j+2-s-1 := by omega
      rw [ih (s+1) (by omega) hold (by omega), hshift, qo (s+1) _ hnext]
      by_cases hdiag : j+2-s = s+2
      · have hnot : ¬ j < 2*s := by omega
        rw [if_pos (by omega : j+2-s=s+1+1), if_neg hnot, add_zero]
      · have hlt : j+2-s < s+1+1 := by omega
        have hfresh : j < 2*s := by omega
        rw [if_neg (by omega : ¬ j+2-s=s+1+1), if_pos hlt, if_pos hfresh,
          ih s (by omega) (by omega) hfresh, Nat.add_comm]

theorem qq (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (q0 n) = n * P (n+1) (n+1) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let j := 2*(s+1)-1
  unfold q0
  rw [show 2*(s+1) = j+1 by dsimp [j]; omega, qn,
    if_pos (by dsimp [j]; omega : j < 2*(s+1)), if_neg (by dsimp [j]; omega : ¬ j < 2*s),
    add_zero, qp (s+1) j (by omega) (by dsimp [j]; omega) (by dsimp [j]; omega),
    show j+2-(s+1)=s+1+1 by dsimp [j]; omega]

theorem qr
    (h : ∀ n : ℕ, 1 ≤ n → Quot (icdaIso n) ≃ q0 n) :
    type_of% @OMA.S_oeis_a006689.main := by
  intro n hn
  exact (Nat.card_congr (h n hn)).trans (qq n hn)

end OMA.A006689

namespace OMA.A006689
open OMA.S_oeis_a006689 Finset
noncomputable section

def source {n : ℕ} (j : Fin (2*n)) : Fin n := ⟨j.val/2,by have := j.isLt; omega⟩
def qs {n : ℕ} (j : Fin (2*n)) : Fin 2 := ⟨j.val%2,by omega⟩
def flat {n : ℕ} (q : Fin n) (c : Fin 2) : Fin (2*n) :=
  ⟨2*q.val+c.val,by have := q.isLt; have := c.isLt; omega⟩

@[simp] theorem source_flat {n : ℕ} (q : Fin n) (c : Fin 2) : source (flat q c)=q := by
  apply Fin.ext
  dsimp [source,flat]
  have := c.isLt
  omega

@[simp] theorem letter_flat {n : ℕ} (q : Fin n) (c : Fin 2) : qs (flat q c)=c := by
  apply Fin.ext
  dsimp [qs,flat]
  have := c.isLt
  omega

@[simp] theorem qt {n : ℕ} (j : Fin (2*n)) : flat (source j) (qs j)=j := by
  apply Fin.ext
  dsimp [flat,source,qs]
  omega

def entry {n : ℕ} (A : ICDA n) (j : Fin (2*n)) : Fin n :=
  A.trans (source j) (qs j)

def qu {n : ℕ} (A : ICDA n) : List ℕ :=
  List.ofFn (fun j : Fin (2*n) => (entry A j).val)

def table {n : ℕ} (A : ICDA n) : List ℕ := A.init.val::qu A

@[simp] theorem qv {n : ℕ} (A : ICDA n) : (qu A).length=2*n := by
  simp [qu]

@[simp] theorem qw {n : ℕ} (A : ICDA n) (j : ℕ) (hj : j<2*n) :
    (qu A)[j]'(by simpa using hj)=(entry A ⟨j,hj⟩).val := by
  simp [qu]

@[simp] theorem qx {n : ℕ} (A : ICDA n) (q : Fin n) (c : Fin 2) :
    entry A (flat q c)=A.trans q c := by simp [entry]

theorem qy (n : ℕ) : Function.Injective (@table n) := by
  intro A B h
  have hi : A.init=B.init := Fin.ext (List.cons.inj h).1
  have he : qu A=qu B := (List.cons.inj h).2
  have ht : A.trans=B.trans := by
    funext q c
    apply Fin.ext
    have hh := congrArg (fun l : List ℕ => l[(flat q c).val]?) he
    simp only [qu,List.getElem?_ofFn,dif_pos (flat q c).isLt,Option.some.injEq] at hh
    change (entry A (flat q c)).val=(entry B (flat q c)).val at hh
    simpa only [qx] using hh
  cases A
  cases B
  cases hi
  cases ht
  rfl

def qz {n : ℕ} (A : ICDA n) (σ : Equiv.Perm (Fin n)) (q : Fin n) (c : Fin 2) : Fin n :=
  σ (A.trans (σ.symm q) c)

theorem qA {n : ℕ} (A : ICDA n) (σ : Equiv.Perm (Fin n))
    (w : List (Fin 2)) (q : Fin n) :
    w.foldl (qz A σ) (σ q)=σ (w.foldl A.trans q) := by
  induction w generalizing q with
  | nil => rfl
  | cons c w ih =>
    simp only [List.foldl_cons,qz,Equiv.symm_apply_apply]
    exact ih (A.trans q c)

def qB {n : ℕ} (A : ICDA n) (σ : Equiv.Perm (Fin n)) : ICDA n where
  init := σ A.init
  trans := qz A σ
  connected := by
    intro q
    obtain ⟨w,hw⟩ := A.connected (σ.symm q)
    exact ⟨w,by rw [qA,hw]; exact σ.apply_symm_apply q⟩

theorem qC {n : ℕ} (A : ICDA n) (σ : Equiv.Perm (Fin n)) :
    icdaIso n A (qB A σ) := by
  refine ⟨σ,rfl,?_⟩
  intro q c
  simp only [qB,qz,Equiv.symm_apply_apply]

theorem iso_refl {n : ℕ} (A : ICDA n) : icdaIso n A A := by
  exact ⟨Equiv.refl _,rfl,fun _ _=>rfl⟩

theorem qD {n : ℕ} {A B : ICDA n} (h : icdaIso n A B) : icdaIso n B A := by
  obtain ⟨σ,hi,ht⟩ := h
  refine ⟨σ.symm,?_,?_⟩
  · rw [←hi]; exact σ.symm_apply_apply _
  · intro q c
    apply σ.injective
    rw [σ.apply_symm_apply]
    have hh := ht (σ.symm q) c
    rw [σ.apply_symm_apply] at hh
    exact hh.symm

theorem qE {n : ℕ} {A B C : ICDA n}
    (h : icdaIso n A B) (h' : icdaIso n B C) : icdaIso n A C := by
  obtain ⟨σ,hi,ht⟩ := h
  obtain ⟨τ,hi',ht'⟩ := h'
  refine ⟨σ.trans τ,?_,?_⟩
  · change τ (σ A.init)=C.init
    rw [hi,hi']
  · intro q c
    change τ (σ (A.trans q c))=C.trans (τ (σ q)) c
    rw [ht,ht']

theorem qF {n : ℕ} (A : ICDA n) (j : ℕ)
    (i : Fin (2*n)) (hi : i.val<j) :
    (entry A i).val∈q2 (qu A) j := by
  apply mem_insert_of_mem
  apply List.mem_toFinset.mpr
  apply List.mem_take_iff_getElem.mpr
  exact ⟨i.val,by simp only [qv]; omega,by simp⟩

theorem seen_zero {n : ℕ} (A : ICDA n) : 0∈q2 (qu A) 0 := by
  simp [q2]

theorem qG {n : ℕ} (A : ICDA n) : ∀x∈qu A,x<n := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact (entry A i).isLt

end
end OMA.A006689

namespace OMA.A006689
open OMA.S_oeis_a006689 Finset
noncomputable section

theorem qH {n : ℕ} (A : ICDA n) (σ τ : Equiv.Perm (Fin n)) :
    qB (qB A σ) τ=qB A (σ.trans τ) := rfl

def qI {n : ℕ} (A : ICDA n) : Finset (List ℕ) :=
  univ.image (fun σ : Equiv.Perm (Fin n) => table (qB A σ))

theorem qJ {n : ℕ} (A : ICDA n) : (qI A).Nonempty :=
  ⟨table (qB A (Equiv.refl _)),mem_image.mpr ⟨_,mem_univ _,rfl⟩⟩

theorem qK {n : ℕ} (A : ICDA n) :
    ∃ B : ICDA n, icdaIso n A B ∧ ∀σ,table B≤table (qB B σ) := by
  have hm := Finset.min'_mem (qI A) (qJ A)
  obtain ⟨τ,_,hτ⟩ := mem_image.mp hm
  refine ⟨qB A τ,qC A τ,?_⟩
  intro σ
  rw [qH,hτ]
  exact Finset.min'_le _ _ (mem_image.mpr ⟨τ.trans σ,mem_univ _,rfl⟩)

theorem qL {n : ℕ} (hn : 1≤n) (A : ICDA n)
    (hmin : ∀σ,table A≤table (qB A σ)) : A.init.val=0 := by
  by_contra hzero
  let z : Fin n := ⟨0,by omega⟩
  let σ := Equiv.swap A.init z
  have hl : table (qB A σ)<table A := by
    change List.Lex (·<·) _ _
    apply List.Lex.rel
    change (σ A.init).val<A.init.val
    simp only [σ,Equiv.swap_apply_left]
    exact Nat.pos_of_ne_zero hzero
  exact not_lt_of_ge (hmin σ) hl

theorem qM (l m : List ℕ) (hlen : l.length=m.length)
    (j : ℕ) (hj : j<l.length)
    (hbefore : ∀i (hi : i<j),l[i]'(by omega)=m[i]'(by omega))
    (hcurrent : l[j] < m[j]'(by omega)) : l < m := by
  induction j generalizing l m with
  | zero =>
    cases l with
    | nil => simp at hj
    | cons a l =>
      cases m with
      | nil => simp at hlen
      | cons b m => exact List.Lex.rel hcurrent
  | succ j ih =>
    cases l with
    | nil => simp at hj
    | cons a l =>
      cases m with
      | nil => simp at hlen
      | cons b m =>
        have hab : a=b := hbefore 0 (by omega)
        subst b
        apply List.Lex.cons
        apply ih l m (by simpa using hlen) (by simpa using hj)
        · intro i hi
          exact hbefore (i+1) (by omega)
        · exact hcurrent

theorem qN {n : ℕ} (A : ICDA n) (σ : Equiv.Perm (Fin n))
    (j : Fin (2*n)) (hs : σ (source j)=source j) :
    entry (qB A σ) j=σ (entry A j) := by
  have hh : σ.symm (source j)=source j := by
    exact (congrArg σ.symm hs).symm.trans (σ.symm_apply_apply _)
  simp only [entry,qB,qz,hh]

theorem qO {n s : ℕ} (u v q : Fin n)
    (hu : s≤u.val) (hv : s≤v.val) (hq : q.val<s) :
    Equiv.swap u v q=q := by
  apply Equiv.swap_apply_of_ne_of_ne <;> intro he <;> subst q <;> omega

end
end OMA.A006689

namespace OMA.A006689
open OMA.S_oeis_a006689 Finset
noncomputable section

theorem qP {n : ℕ} (A : ICDA n) (s : ℕ)
    (hi : A.init.val<s)
    (hc : ∀q : Fin n,q.val<s→∀c,(A.trans q c).val<s) :
    ∀q : Fin n,q.val<s := by
  have inv (w : List (Fin 2)) (q : Fin n) (hq : q.val<s) :
      (w.foldl A.trans q).val<s := by
    induction w generalizing q with
    | nil => exact hq
    | cons c w ih => exact ih _ (hc q hq c)
  intro q
  obtain ⟨w,hw⟩ := A.connected q
  rw [←hw]
  exact inv w A.init hi

theorem qQ {w : List ℕ} (j : ℕ) (hj : j<w.length) :
    q2 w (j+1)=insert w[j] (q2 w j) := q6 hj

theorem qR {n : ℕ} (_hn : 1≤n) (A : ICDA n)
    (hmin : ∀σ,table A≤table (qB A σ))
    (hinit : A.init.val=0) (j s : ℕ) (hj : j<2*n)
    (hseen : q2 (qu A) j=range s) (hroom0 : j≤2*s) :
    j<2*s ∧ (entry A ⟨j,hj⟩).val ≤ s := by
  have hspos : 0<s := by
    apply mem_range.mp
    rw [←hseen]
    exact mem_insert_self _ _
  have room : j<2*s := by
    by_contra h
    have hjs : j=2*s := by omega
    have hsn : s<n := by omega
    have hc : ∀q : Fin n,q.val<s→∀c,(A.trans q c).val<s := by
      intro q hq c
      have hindex : (flat q c).val<j := by
        dsimp [flat]
        have := c.isLt
        omega
      have hm := qF A j (flat q c) hindex
      rw [hseen,qx] at hm
      exact mem_range.mp hm
    have hh := qP A s (by omega) hc ⟨s,hsn⟩
    exact (Nat.lt_irrefl s hh)
  refine ⟨room,?_⟩
  by_contra htarget
  let u := entry A ⟨j,hj⟩
  have hsu : s<u.val := by dsimp [u]; omega
  let v : Fin n := ⟨s,lt_trans hsu u.isLt⟩
  let σ := Equiv.swap u v
  have hfix (q : Fin n) (hq : q.val<s) : σ q=q := by
    exact qO u v q (by omega) (by rfl) hq
  have hisrc : (source (⟨j,hj⟩ : Fin (2*n))).val<s := by
    dsimp [source]
    omega
  have hinitfix : σ A.init=A.init := hfix _ (by omega)
  have hbefore (i : ℕ) (hi : i<j) :
      (entry (qB A σ) ⟨i,by omega⟩).val=(entry A ⟨i,by omega⟩).val := by
    have hs : (source (⟨i,by omega⟩ : Fin (2*n))).val<s := by
      dsimp [source]
      omega
    have he := qF A j (⟨i,by omega⟩ : Fin (2*n)) hi
    rw [hseen] at he
    have ht := mem_range.mp he
    rw [qN A σ _ (hfix _ hs),hfix _ ht]
  have hcurrent :
      (entry (qB A σ) ⟨j,hj⟩).val<(entry A ⟨j,hj⟩).val := by
    rw [qN A σ _ (hfix _ hisrc)]
    change (Equiv.swap u v u).val<u.val
    rw [Equiv.swap_apply_left]
    exact hsu
  have hlt : table (qB A σ)<table A := by
    apply qM _ _ (by simp [table]) (j+1) (by simp [table]; omega)
    · intro i hi
      cases i with
      | zero => exact congrArg Fin.val hinitfix
      | succ i =>
        change (qu (qB A σ))[i]'(by rw [qv];omega)=(qu A)[i]'(by rw [qv];omega)
        rw [qw _ i (by omega),qw _ i (by omega)]
        exact hbefore i (by omega)
    · change (qu (qB A σ))[j]'(by rw [qv];omega)<(qu A)[j]'(by rw [qv];omega)
      rw [qw _ j (by omega),qw _ j (by omega)]
      exact hcurrent
  exact not_lt_of_ge (hmin σ) hlt

theorem qS {n : ℕ} (hn : 1≤n) (A : ICDA n)
    (hmin : ∀σ,table A≤table (qB A σ)) : A.init.val=0 ∧ q4 n (qu A) := by
  have hinit := qL hn A hmin
  have hscan : ∀j,j≤2*n→∃s,q2 (qu A) j=range s ∧ j≤2*s := by
    intro j hj
    induction j with
    | zero =>
      exact ⟨1,by simp [q2],by omega⟩
    | succ j ih =>
      obtain ⟨s,hs,hroom⟩ := ih (by omega)
      have hstep := qR hn A hmin hinit j s (by omega) hs hroom
      rw [qQ j (by simp only [qv]; omega),hs]
      by_cases hx : (qu A)[j]'(by simp only [qv]; omega)=s
      · exact ⟨s+1,by rw [hx,←Finset.range_add_one],by omega⟩
      · have hm : (qu A)[j]'(by simp only [qv]; omega)∈range s := by
          rw [mem_range]
          have hh : (qu A)[j]'(by rw [qv];omega) ≤ s := by
            rw [qw A j (by omega)]
            exact hstep.2
          omega
        exact ⟨s,Finset.insert_eq_of_mem hm,by omega⟩
  refine ⟨hinit,qv A,qG A,?_⟩
  intro j hj
  have hj' : j<2*n := by simpa only [qv] using hj
  obtain ⟨s,hs,hroom⟩ := hscan j (by omega)
  have hstep := qR hn A hmin hinit j s hj' hs hroom
  rw [hs,Finset.card_range]
  refine ⟨hstep.1,?_⟩
  rw [qw A j hj']
  exact hstep.2

theorem qT {n : ℕ} (hn : 1≤n) (A : ICDA n) :
    ∃B : ICDA n,icdaIso n A B ∧ B.init.val=0 ∧ q4 n (qu B) := by
  obtain ⟨B,hiso,hmin⟩ := qK A
  exact ⟨B,hiso,qS hn B hmin⟩

end
end OMA.A006689

namespace OMA.A006689
open OMA.S_oeis_a006689 Finset
noncomputable section

theorem qU {n : ℕ} (A B : ICDA n)
    (ha : A.init.val=0 ∧ q4 n (qu A))
    (hb : B.init.val=0 ∧ q4 n (qu B))
    (hiso : icdaIso n A B) : qu A=qu B := by
  obtain ⟨σ,hi,ht⟩ := hiso
  have hinit : A.init=B.init := Fin.ext (ha.1.trans hb.1.symm)
  have hfixzero (q : Fin n) (hq : q.val=0) : σ q=q := by
    have he : q=A.init := Fin.ext (hq.trans ha.1.symm)
    subst q
    exact hi.trans hinit.symm
  have hscan : ∀j,j≤2*n→
      (qu A).take j=(qu B).take j ∧
      ∀q : Fin n,q.val∈q2 (qu A) j→σ q=q := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨rfl,?_⟩
      intro q hq
      have hh : q.val=0 := by simpa [q2] using hq
      exact hfixzero q hh
    | succ j ih =>
      obtain ⟨hbefore,hfix⟩ := ih (by omega)
      have hja : j<(qu A).length := by rw [qv]; omega
      have hjb : j<(qu B).length := by rw [qv]; omega
      have hseen : q2 (qu A) j=q2 (qu B) j := by
        simp only [q2,hbefore]
      let s := (q2 (qu A) j).card
      have hva := ha.2.2.2 j hja
      have hvb := hb.2.2.2 j hjb
      rw [←hseen] at hvb
      let d : Fin (2*n) := ⟨j,by omega⟩
      have hsrc : (source d).val<s := by
        dsimp [source,d,s]
        omega
      have hsrange := q7 ha.2.2.2 j (by omega)
      have hsourcefix : σ (source d)=source d := by
        apply hfix
        rw [hsrange,mem_range]
        exact hsrc
      have hmap : σ (entry A d)=entry B d := by
        dsimp [entry]
        rw [ht,hsourcefix]
      have hxa : (entry A d).val ≤ s := by
        have hh := hva.2
        rw [qw A j (by omega)] at hh
        exact hh
      have hxb : (entry B d).val ≤ s := by
        have hh := hvb.2
        rw [qw B j (by omega)] at hh
        exact hh
      have hentry : entry A d=entry B d := by
        by_cases hx : (entry A d).val<s
        · have hxf := hfix (entry A d) (by rw [hsrange,mem_range]; exact hx)
          exact hxf.symm.trans hmap
        · have hxeq : (entry A d).val=s := by omega
          have hyle : ¬(entry B d).val<s := by
            intro hy
            have hyf := hfix (entry B d) (by rw [hsrange,mem_range]; exact hy)
            have he := σ.injective (hmap.trans hyf.symm)
            have hev := congrArg Fin.val he
            omega
          apply Fin.ext
          omega
      have hnewfix : σ (entry A d)=entry A d := hmap.trans hentry.symm
      constructor
      · rw [List.take_succ_eq_append_getElem hja,List.take_succ_eq_append_getElem hjb,hbefore]
        congr 1
        apply congrArg List.singleton
        rw [qw A j (by omega),qw B j (by omega)]
        exact congrArg Fin.val hentry
      · intro q hq
        rw [qQ j hja,mem_insert] at hq
        rcases hq with hq|hq
        · have he : q=entry A d := Fin.ext (by rw [qw A j (by omega)] at hq; exact hq)
          subst q
          exact hnewfix
        · exact hfix q hq
  have hh := (hscan (2*n) le_rfl).1
  have hA := List.take_length (l := qu A)
  have hB := List.take_length (l := qu B)
  rw [qv] at hA hB
  exact hA.symm.trans (hh.trans hB)

end
end OMA.A006689

namespace OMA.A006689
open OMA.S_oeis_a006689 Finset
noncomputable section

abbrev qV (n : ℕ) := {w : List ℕ // q4 n w}

def qW {n : ℕ} (w : qV n) (q : Fin n) (c : Fin 2) : Fin n := by
  have hj : (flat q c).val<w.val.length := by rw [w.property.1]; exact (flat q c).isLt
  refine ⟨w.val[(flat q c).val],w.property.2.1 _ ?_⟩
  exact List.mem_iff_getElem.mpr ⟨(flat q c).val,hj,rfl⟩

theorem qX {n : ℕ} (w : qV n) (d : Fin (2*n)) :
    (qW w (source d) (qs d)).val=
      w.val[d.val]'(by rw [w.property.1];exact d.isLt) := by
  simp only [qW,qt]

theorem qY {n : ℕ} (hn : 1≤n) (w : qV n) :
    ∀q : Fin n,∃v : List (Fin 2),v.foldl (qW w) ⟨0,by omega⟩=q := by
  let z : Fin n := ⟨0,by omega⟩
  have inv : ∀j,j≤w.val.length→∀q : Fin n,q.val∈q2 w.val j→
      ∃v : List (Fin 2),v.foldl (qW w) z=q := by
    intro j hj
    induction j with
    | zero =>
      intro q hq
      have he : q=z := Fin.ext (by simpa [q2,z] using hq)
      exact ⟨[],he.symm⟩
    | succ j ih =>
      intro q hq
      have hj' : j<w.val.length := by omega
      rw [qQ j hj',mem_insert] at hq
      rcases hq with hq|hq
      · let d : Fin (2*n) := ⟨j,by rw [←w.property.1];omega⟩
        have hs : (source d).val<(q2 w.val j).card := by
          have hh := (w.property.2.2 j hj').1
          dsimp [source,d]
          omega
        have hm : (source d).val∈q2 w.val j := by
          rw [q7 w.property.2.2 j (by omega),mem_range]
          exact hs
        obtain ⟨v,hv⟩ := ih (by omega) (source d) hm
        refine ⟨v++[qs d],?_⟩
        simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,hv]
        apply Fin.ext
        rw [qX]
        exact hq.symm
      · exact ih (by omega) q hq
  intro q
  apply inv w.val.length le_rfl q
  rw [q8 hn w.property,mem_range]
  exact q.isLt

def qZ {n : ℕ} (hn : 1≤n) (w : qV n) : ICDA n where
  init := ⟨0,by omega⟩
  trans := qW w
  connected := qY hn w

theorem z0 {n : ℕ} (hn : 1≤n) (w : qV n) :
    qu (qZ hn w)=w.val := by
  apply List.ext_getElem
  · rw [qv,w.property.1]
  · intro j hj hj'
    rw [qw]
    exact qX w ⟨j,by simpa only [qv] using hj⟩

theorem z1 {n : ℕ} (hn : 1≤n) (w : qV n) :
    (qZ hn w).init.val=0 ∧ q4 n (qu (qZ hn w)) := by
  exact ⟨rfl,by rw [z0]; exact w.property⟩

theorem z2 {n : ℕ} (hn : 1≤n) (A : ICDA n)
    (ha : A.init.val=0 ∧ q4 n (qu A)) :
    qZ hn ⟨qu A,ha.2⟩=A := by
  apply qy n
  simp only [table,z0]
  exact congrArg (fun x : ℕ => x::qu A) ha.1.symm

end
end OMA.A006689

namespace OMA.A006689

open OMA.S_oeis_a006689

private abbrev z3 (n : ℕ) :=
  {A : ICDA n // A.init.val = 0 ∧ q4 n (qu A)}

private abbrev z4 (n : ℕ) :=
  {w : List ℕ // q4 n w}

noncomputable def z5 (n : ℕ)
    (normalize : ∀ A : ICDA n, ∃ B : ICDA n,
      icdaIso n A B ∧ B.init.val = 0 ∧ q4 n (qu B))
    (uniqueEntries : ∀ A B : ICDA n,
      A.init.val = 0 ∧ q4 n (qu A) →
      B.init.val = 0 ∧ q4 n (qu B) →
      icdaIso n A B → qu A = qu B) :
    Quot (icdaIso n) ≃ z3 n := by
  let rep (A : ICDA n) : z3 n :=
    ⟨(normalize A).choose, (normalize A).choose_spec.2⟩
  have hrep (A : ICDA n) : icdaIso n A (rep A).val :=
    (normalize A).choose_spec.1
  have canonical_eq {A B : z3 n} (h : icdaIso n A.val B.val) : A = B := by
    apply Subtype.ext
    apply qy n
    change A.val.init.val :: qu A.val = B.val.init.val :: qu B.val
    rw [A.property.1, B.property.1, uniqueEntries _ _ A.property B.property h]
  refine
    { toFun := Quot.lift rep fun A B h =>
        canonical_eq (qE (qD (hrep A)) (qE h (hrep B)))
      invFun := fun A => Quot.mk (icdaIso n) A.val
      left_inv := ?_
      right_inv := ?_ }
  · intro q
    induction q using Quot.ind
    rename_i A
    change Quot.mk (icdaIso n) (rep A).val = Quot.mk (icdaIso n) A
    exact (Quot.sound (hrep A)).symm
  · intro A
    change rep A.val = A
    exact canonical_eq (qD (hrep A.val))

def z6 (n : ℕ)
    (qZ : z4 n → ICDA n)
    (hcanonical : ∀ w, (qZ w).init.val = 0 ∧ q4 n (qu (qZ w)))
    (hread : ∀ w, qu (qZ w) = w.val)
    (hdecode : ∀ A : ICDA n, ∀ h : A.init.val = 0 ∧ q4 n (qu A),
      qZ ⟨qu A, h.2⟩ = A) :
    z3 n ≃ z4 n where
  toFun A := ⟨qu A.val, A.property.2⟩
  invFun w := ⟨qZ w, hcanonical w⟩
  left_inv A := Subtype.ext (hdecode A.val A.property)
  right_inv w := Subtype.ext (hread w)

theorem z7
    (h : ∀ n : ℕ, 1 ≤ n → Quot (icdaIso n) ≃ z4 n) :
    type_of% @OMA.S_oeis_a006689.main :=
  qr fun n hn => (h n hn).trans (qh n hn)

end OMA.A006689

namespace OMA.A006689
open OMA.S_oeis_a006689

noncomputable def z8 (n : ℕ) (hn : 1≤n) :
    Quot (icdaIso n) ≃ qV n :=
  (z5 n (qT hn) qU).trans
    (z6 n (qZ hn) (z1 hn) (z0 hn) (z2 hn))

noncomputable def z9 (n : ℕ) (hn : 1≤n) :
    Quot (icdaIso n) ≃ q0 n :=
  (z8 n hn).trans (qh n hn)

theorem result : type_of% @OMA.S_oeis_a006689.main :=
  z7 z8

end OMA.A006689

theorem OMA.solution : type_of% @OMA.S_oeis_a006689.main :=
  OMA.A006689.result
