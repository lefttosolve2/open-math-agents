import OMAStatements.S_mo_121491
import Mathlib

-- Problem: mo-121491
-- Upstream: https://mathoverflow.net/questions/121491
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_121491
open OMA.S_mo_121491
variable {Q : Type} (o : OrdDivGrp Q) {n : ℕ}

abbrev grp : AddCommGroup Q :=
  let _ : Zero Q := ⟨o.zero⟩
  let _ : Add Q := ⟨o.add⟩
  let _ : Neg Q := ⟨o.neg⟩
  { 
  add := o.add
  zero := o.zero
  neg := o.neg
  add_assoc := o.add_assoc
  add_comm := o.add_comm
  zero_add := o.zero_add
  add_zero a := (o.add_comm _ _).trans (o.zero_add a)
  neg_add_cancel a := (o.add_comm _ _).trans (o.add_neg a)
  nsmul := nsmulRec
  zsmul := zsmulRec }

abbrev ord : LinearOrder Q where
  le := o.le
  le_refl := o.le_refl
  le_trans := o.le_trans
  le_antisymm := o.le_antisymm
  le_total := o.le_total
  toDecidableLE := o.decLe
  toDecidableEq := o.decEq

theorem compat : letI := grp o
                 let _ := ord o
                 IsOrderedAddMonoid Q := by
  let _ := grp o
  let _ := ord o
  constructor
  intro a b h c
  rw [add_comm a, add_comm b]
  exact o.add_le_add_left _ _ _ h
  exact fun a b h c => o.add_le_add_left a b c h

theorem count [DecidableEq Q] (u : Fin n → Q) (q : Q) :
    finCount o u q = ∑ i, if u i = q then 1 else 0 := by
  induction n with
  | zero => simp [finCount]
  | succ n ih =>
    rw [finCount, Fin.sum_univ_castSucc, ih]
    by_cases h : u (Fin.last n) = q <;> simp [h]

theorem perm {u v : Fin n → Q} (h : SameMultiset o u v) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, u i = v (e i) := by
  classical
  have hc (q : Q) : Fintype.card {i // u i = q} = Fintype.card {i // v i = q} := by
    simpa [Fintype.card_subtype, count, Finset.sum_boole] using h q
  let E (q : Q) := Fintype.equivOfCardEq (hc q)
  refine ⟨(Equiv.sigmaFiberEquiv u).symm.trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv v)), fun i => ?_⟩
  exact (E (u i) ⟨i, rfl⟩).property.symm

theorem sums {u v : Fin n → Q} (h : SameMultiset o u v)
    {M : Type} [AddCommMonoid M] (f : Q → M) :
    ∑ i, f (u i) = ∑ i, f (v i) := by
  obtain ⟨e, he⟩ := perm o h
  simp_rw [he]
  exact Equiv.sum_comp e (fun i => f (v i))

theorem pairs (u : Fin n → Q) (c : Q) {M : Type} [AddCommMonoid M] (f : Q → M) :
    ∑ i, f (pairedSlopes o u c i) = ∑ i, (f (u i) + f (sub o c (u i))) := by
  rw [Fin.sum_univ_add, Finset.sum_add_distrib]
  simp [pairedSlopes, Fin.castAdd, Fin.natAdd]

theorem center (hn : n ≥ 1) {u v : Fin n → Q} {c d : Q}
    (h : SameMultiset o (pairedSlopes o u c) (pairedSlopes o v d)) : c = d := by
  let _ := grp o
  let _ := ord o
  let _ := compat o
  have aux (a b : Q) : a + sub o b a = b := by
    change a + (b - a) = b
    abel
  have H := sums o h id
  rw [pairs o u c id, pairs o v d id] at H
  simp only [id_eq, aux, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at H
  exact nsmul_right_injective (by omega : n ≠ 0) H

theorem inv (c x : Q) : sub o c (sub o c x) = x := by
  let _ := grp o
  change c - (c - x) = x
  abel

theorem splitCount (u : Fin n → Q) (c q : Q) :
    finCount o (pairedSlopes o u c) q =
    finCount o u q + finCount o (fun i => sub o c (u i)) q := by
  classical
  simp only [count]
  exact (pairs o u c (fun x => if x = q then 1 else 0)).trans
    (Finset.sum_add_distrib)

theorem back {u v : Fin n → Q} {c : Q} (s : Fin n → Bool)
    (h : SameMultiset o (signFlip o s c u) v) :
    SameMultiset o (pairedSlopes o u c) (pairedSlopes o v c) := by
  classical
  intro q
  let f (x : Q) : ℕ := if x = q then 1 else 0
  rw [count, count]
  refine (pairs o u c f).trans (Eq.trans ?_ (pairs o v c f).symm)
  refine Eq.trans ?_ (sums o h (fun x => f x + f (sub o c x)))
  apply Finset.sum_congr rfl
  intro i _
  cases hs : s i <;> simp [signFlip, hs, inv, add_comm]

theorem plain {u v : Fin n → Q} {c : Q} (h : SameMultiset o u v) :
    SameMultiset o (pairedSlopes o u c) (pairedSlopes o v c) :=
  back o (fun _ => false) h

theorem forward {u v : Fin n → Q} {c : Q}
    (h : SameMultiset o (pairedSlopes o u c) (pairedSlopes o v c)) :
    ∃ s, SameMultiset o (signFlip o s c u) v := by
  let _ := ord o
  let m (x : Q) := min x (sub o c x)
  have hm (x : Q) : m (sub o c x) = m x := by simp [m, inv, min_comm]
  have H : SameMultiset o (fun i => m (u i)) (fun i => m (v i)) := by
    intro q
    let f (x : Q) : ℕ := if m x = q then 1 else 0
    have hh := sums o h f
    rw [pairs o u c f, pairs o v c f] at hh
    simp only [f, hm, Finset.sum_add_distrib] at hh
    rw [count, count]
    omega
  obtain ⟨e, he⟩ := perm o H
  let s (i : Fin n) := decide (u i ≠ v (e i))
  have hs (i : Fin n) : signFlip o s c u i = v (e i) := by
    have hi : m (u i) = m (v (e i)) := he i
    have hx := min_choice (u i) (sub o c (u i))
    have hy := min_choice (v (e i)) (sub o c (v (e i)))
    change m (u i) = _ ∨ m (u i) = _ at hx
    change m (v (e i)) = _ ∨ m (v (e i)) = _ at hy
    simp only [signFlip, s, decide_eq_true_eq]
    split
    · have h₁ := inv o c (u i)
      have h₂ := inv o c (v (e i))
      grind
    · exact of_not_not ‹_›
  refine ⟨s, ?_⟩
  intro q
  rw [count, count]
  simp_rw [hs]
  exact Equiv.sum_comp e (fun i => if v i = q then 1 else 0)

def bit (b : Bool) : ZMod 2 := if b then 1 else 0

theorem bx (a b : Bool) : bit (xor a b) = bit a + bit b := by
  cases a <;> cases b <;> decide

theorem parity (s : Fin n → Bool) : bit (parityBool s) = ∑ i, bit (s i) := by
  induction n with
  | zero => simp [parityBool, bit]
  | succ n ih => rw [parityBool, bx, ih, Fin.sum_univ_castSucc]

theorem single (j : Fin n) : ∑ i, bit (decide (i = j)) = 1 := by
  simp [bit]

theorem fixed (x c : Q) : sub o c x = x ↔ o.add x x = c := by
  let _ := grp o
  change c - x = x ↔ x + x = c
  rw [sub_eq_iff_eq_add, eq_comm]

theorem mid {u v : Fin n → Q} {c : Q} (j : Fin n) (hj : o.add (u j) (u j) = c)
    (h : SameMultiset o (pairedSlopes o u c) (pairedSlopes o v c)) :
    GSOOrbitEquiv o u c v c := by
  obtain ⟨s, hs⟩ := forward o h
  cases hp : parityBool s with
  | false => exact ⟨rfl, s, hp, hs⟩
  | true =>
    let t (i : Fin n) := xor (s i) (decide (i = j))
    refine ⟨rfl, t, ?_, ?_⟩
    · have ht := parity t
      simp only [t, bx, Finset.sum_add_distrib, single, ← parity, hp] at ht
      change bit (parityBool t) = bit true + 1 at ht
      revert ht
      cases parityBool t <;> decide
    · have ht : signFlip o t c u = signFlip o s c u := by
        funext i
        by_cases hi : i = j
        · subst i
          simp [signFlip, (fixed o _ _).mpr hj]
        · simp [signFlip, t, hi]
      rw [ht]
      exact hs

theorem strict (hn : n ≥ 1) (u : Fin n → Q) (c : Q)
    (h : ∀ i, o.add (u i) (u i) ≠ c) :
    ∃ v, SameMultiset o (pairedSlopes o u c) (pairedSlopes o v c) ∧
      ¬ GSOOrbitEquiv o u c v c := by
  let _ := ord o
  let j : Fin n := ⟨0, hn⟩
  let t (i : Fin n) := decide (i = j)
  refine ⟨signFlip o t c u, back o t (fun _ => rfl), ?_⟩
  rintro ⟨_, s, hs, he⟩
  let f (x : Q) := bit (decide (x < sub o c x))
  have aux (r : Fin n → Bool) :
      ∑ i, f (signFlip o r c u i) = (∑ i, f (u i)) + bit (parityBool r) := by
    rw [parity, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hi : sub o c (u i) ≠ u i := mt (fixed o _ _).mp (h i)
    rcases lt_or_gt_of_ne hi with hl | hl <;>
      cases hr : r i <;> simp [signFlip, hr, f, inv, hl, hl.not_gt, bit]
    decide
  have H := sums o he f
  rw [aux, aux, add_left_cancel_iff, hs, parity] at H
  have H' : bit false = 1 := H.trans (single j)
  exact (by decide : bit false ≠ 1) H'

end OMA.Aux_mo_121491

open OMA.S_mo_121491 OMA.Aux_mo_121491

theorem OMA.solution : type_of% @OMA.S_mo_121491.main := by
  refine ⟨?_, ⟨?_, ⟨?_, ?_⟩, ⟨rfl, ?_, ?_⟩⟩, ?_, @strict, ?_⟩
  · intro Q o n hn u v c d
    constructor
    · intro h
      obtain rfl := center o hn h
      exact ⟨rfl, forward o h⟩
    · rintro ⟨rfl, s, hs⟩
      exact back o s hs
  · intro Q o n hn u v c d hu hv
    constructor
    · intro h
      obtain rfl := center o hn h
      refine ⟨rfl, fun q => ?_⟩
      have H := h q
      rw [splitCount, splitCount, ← hu q, ← hv q] at H
      omega
    · rintro ⟨rfl, h⟩
      exact plain o h
  · intro q
    rw [splitCount, splitCount]
    simp [finCount, unitarySplit2A, unitarySplit2B, sub, intOrdGrp, Fin.last, Fin.castSucc]
    by_cases h : 1 = q <;> simp [h]
    omega
  · intro h
    exact (by decide : finCount intOrdGrp unitarySplit2A 0 ≠ finCount intOrdGrp unitarySplit2B 0) (h.2 0)
  · intro q
    rw [splitCount, splitCount]
    simp [finCount, unitarySplit3A, unitarySplit3B, sub, intOrdGrp, Fin.last, Fin.castSucc]
    omega
  · intro h
    exact (by decide : finCount intOrdGrp unitarySplit3A 5 ≠ finCount intOrdGrp unitarySplit3B 5) (h.2 5)
  · rintro Q o n hn u v c d ⟨j, hj⟩ h
    obtain rfl := center o hn h
    exact mid o j hj h
  · intro n hn
    exact ⟨fun _ => 0, strict intOrdGrp hn (fun _ => 0) 1 (fun _ => by decide)⟩
