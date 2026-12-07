import OMAReductions.R_mo_157894_R1
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

namespace OMA.MO157894Finite

open OMA.S_mo_157894

private instance decidableDart (m : ℕ) :
    DecidablePred (fun e : Vertex m × Vertex m => part e.1 ≠ part e.2) :=
  fun _ => inferInstance

private theorem darts_by_source {m : ℕ} (P : Dart m → Prop)
    (h : ∀ v : Vertex m, ∀ w : {w : Vertex m // part v ≠ part w},
      P ⟨(v,w.val),w.property⟩) : ∀ d, P d :=
  fun d => h d.val.1 ⟨d.val.2,d.property⟩

private def index {m : ℕ} : Vertex m → ℕ
  | .inl v => v.val
  | .inr v => m+v.val

private def vertexOf (m v : ℕ) (h : v < m+6) : Vertex m :=
  if hv : v < m then .inl ⟨v,hv⟩ else .inr ⟨v-m,by omega⟩

private def fallback (m : ℕ) : Dart m := ⟨(.inr 0,.inr 2),by change (1 : ℕ) ≠ 2; decide⟩

private def dartOf (m a b : ℕ) : Dart m :=
  if ha : a < m+6 then
    if hb : b < m+6 then
      let x := vertexOf m a ha
      let y := vertexOf m b hb
      if h : part x ≠ part y then ⟨(x,y),h⟩ else fallback m
    else fallback m
  else fallback m

private def key {m : ℕ} (d : Dart m) : ℕ := index d.val.1*(m+6)+index d.val.2

private structure Certificate where
  next : Array ℕ
  previous : Array ℕ
  vertexSteps : Array ℕ
  faceSteps : Array ℕ
  faceLabels : Array ℕ
  vertexDarts : Array (ℕ × ℕ)
  faceDarts : Array (ℕ × ℕ)
  lastFace : ℕ

private def move {m : ℕ} (table : Array ℕ) (d : Dart m) : Dart m :=
  dartOf m (index d.val.1) (table[key d]?.getD 0)

private def makeRotation {m : ℕ} (c : Certificate)
    (hl : ∀ d : Dart m, move c.previous (move c.next d) = d)
    (hr : ∀ d : Dart m, move c.next (move c.previous d) = d) : Equiv.Perm (Dart m) :=
  ⟨move c.next, move c.previous, hl, hr⟩

private def representative (m : ℕ) (t : Array (ℕ × ℕ)) (i : ℕ) : Dart m :=
  let xy := t[i]?.getD (0,0)
  dartOf m xy.1 xy.2

private def faceLabel {m : ℕ} (c : Certificate) (d : Dart m) : Fin (c.lastFace+1) :=
  ⟨c.faceLabels[key d]?.getD 0 % (c.lastFace+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

private theorem cycle_label_iff {α β : Type*} (p : Equiv.Perm α) (label : α → β)
    (rep : β → α) (steps : α → ℕ) (hstep : ∀ d, label (p d) = label d)
    (hrep : ∀ d, (p ^ steps d) d = rep (label d)) (x y : α) :
    p.SameCycle x y ↔ label x = label y := by
  have hnat (i : ℕ) (z : α) : label ((p^i) z) = label z := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨j,rfl | rfl⟩ := Int.eq_nat_or_neg j
    · simpa only [zpow_natCast] using (hnat j x).symm
    · have h := hnat j ((p^j)⁻¹ x)
      have hr : (p^j) ((p^j)⁻¹ x) = x := by simp
      rw [hr] at h
      simpa only [zpow_neg, zpow_natCast] using h
  · intro h
    have hx : p.SameCycle x (rep (label x)) :=
      ⟨(steps x : ℤ),by simpa only [zpow_natCast] using hrep x⟩
    have hy : p.SameCycle y (rep (label y)) :=
      ⟨(steps y : ℤ),by simpa only [zpow_natCast] using hrep y⟩
    rw [h] at hx
    exact hx.trans hy.symm

private theorem card_of_cycle_labels {α β : Type*} (p : Equiv.Perm α) (label : α → β)
    (hiff : ∀ x y, p.SameCycle x y ↔ label x = label y)
    (hs : Function.Surjective label) : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid p)) = Nat.card β := by
  let eval : Quotient (Equiv.Perm.SameCycle.setoid p) → β := Quotient.lift label (fun a b h => (hiff a b).mp h)
  have hi : Function.Injective eval := by
    intro a b
    induction a using Quotient.inductionOn with
    | h a =>
      induction b using Quotient.inductionOn with
      | h b =>
        exact fun h => Quotient.sound ((hiff a b).mpr h)
  have hs' : Function.Surjective eval := by
    intro b
    obtain ⟨a,ha⟩ := hs b
    exact ⟨Quotient.mk _ a,ha⟩
  exact Nat.card_congr (Equiv.ofBijective eval ⟨hi,hs'⟩)

private def checked {m : ℕ} (g : ℕ) (c : Certificate) (rot : Equiv.Perm (Dart m)) : Prop :=
  let face := (reverse m).trans rot
  (∀ d, (rot d).val.1 = d.val.1) ∧
  (∀ d, (rot ^ c.vertexSteps[key d]?.getD 0) d =
    representative m c.vertexDarts (index d.val.1)) ∧
  (∀ d, faceLabel c (face d) = faceLabel c d) ∧
  (∀ d, (face ^ c.faceSteps[key d]?.getD 0) d = representative m c.faceDarts (faceLabel c d).val) ∧
  (∀ i : Fin (c.lastFace+1), faceLabel c (representative m c.faceDarts i.val) = i) ∧
  m+6+(c.lastFace+1)+2*g = 2+(6*m+12)

private theorem checked_sound {m g : ℕ} (c : Certificate) (rot : Equiv.Perm (Dart m))
    (hc : checked g c rot) : realizes m g := by
  rcases hc with ⟨hrot,hrstep,hface,hfstep,hrep,he⟩
  refine ⟨rot, cycle_label_iff rot (fun d => d.val.1)
    (fun v => representative m c.vertexDarts (index v)) (fun d => c.vertexSteps[key d]?.getD 0)
    hrot hrstep, ?_⟩
  let face := (reverse m).trans rot
  have hf := cycle_label_iff face (faceLabel c) (fun i => representative m c.faceDarts i.val)
    (fun d => c.faceSteps[key d]?.getD 0) hface hfstep
  have hcard := card_of_cycle_labels face (faceLabel c) hf
    (fun i => ⟨representative m c.faceDarts i.val,hrep i⟩)
  change m+6+Nat.card (Quotient (Equiv.Perm.SameCycle.setoid face))+2*g = 2+(6*m+12)
  rw [hcard, Nat.card_fin]
  exact he

private def cert0 : Certificate := {
  next := #[0, 0, 4, 5, 3, 2, 0, 0, 5, 4, 2, 3, 5, 4, 0, 0, 0, 1, 4, 5, 0, 0, 1, 0, 2, 3, 1, 0, 0, 0, 3, 2, 0, 1, 0, 0]
  previous := #[0, 0, 5, 4, 2, 3, 0, 0, 4, 5, 3, 2, 4, 5, 0, 0, 1, 0, 5, 4, 0, 0, 0, 1, 3, 2, 0, 1, 0, 0, 2, 3, 1, 0, 0, 0]
  vertexSteps := #[0, 0, 1, 3, 0, 2, 0, 0, 2, 0, 3, 1, 1, 3, 0, 0, 2, 0, 0, 2, 0, 0, 3, 1, 3, 1, 2, 0, 0, 0, 1, 3, 2, 0, 0, 0]
  faceSteps := #[0, 0, 2, 2, 2, 2, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0]
  faceLabels := #[0, 0, 2, 0, 3, 1, 0, 0, 5, 7, 4, 6, 3, 6, 0, 0, 5, 2, 1, 4, 0, 0, 0, 7, 0, 5, 3, 4, 0, 0, 2, 7, 6, 1, 0, 0]
  vertexDarts := #[(0,4), (1,3), (2,5), (3,0), (4,3), (5,3)]
  faceDarts := #[(4,0), (3,0), (5,0), (2,0), (3,1), (4,1), (2,1), (5,1)]
  lastFace := 7
}

set_option maxRecDepth 3500 in
private theorem witness0 : realizes 0 0 := by
  let rot := makeRotation (m := 0) cert0 (by decide +kernel) (by decide +kernel)
  apply checked_sound cert0 rot
  unfold checked
  decide +kernel

private def cert1 : Certificate := {
  next := #[0, 6, 4, 5, 3, 1, 2, 5, 0, 0, 4, 6, 3, 0, 6, 0, 0, 5, 0, 4, 3, 1, 5, 6, 0, 0, 2, 0, 2, 0, 5, 0, 0, 6, 1, 4, 0, 3, 1, 2, 0, 0, 1, 4, 0, 2, 3, 0, 0]
  previous := #[0, 5, 6, 4, 2, 3, 1, 6, 0, 0, 5, 3, 0, 4, 4, 0, 0, 6, 5, 3, 0, 6, 0, 5, 0, 0, 1, 2, 1, 6, 0, 0, 0, 2, 5, 1, 3, 4, 2, 0, 0, 0, 2, 0, 3, 4, 1, 0, 0]
  vertexSteps := #[0, 3, 1, 5, 0, 4, 2, 2, 0, 0, 0, 4, 1, 3, 0, 0, 0, 3, 1, 2, 4, 2, 1, 4, 0, 0, 0, 3, 1, 2, 0, 0, 0, 4, 3, 1, 2, 4, 3, 0, 0, 0, 3, 2, 4, 0, 1, 0, 0]
  faceSteps := #[0, 2, 2, 3, 2, 4, 2, 0, 0, 0, 2, 1, 1, 2, 0, 0, 0, 2, 2, 2, 1, 0, 2, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 2, 0, 0, 0, 1, 3, 0, 0, 0, 1, 0, 1, 1, 0, 0]
  faceLabels := #[0, 2, 4, 0, 5, 1, 3, 3, 0, 0, 7, 0, 2, 6, 5, 0, 0, 8, 10, 9, 4, 1, 0, 9, 0, 0, 7, 8, 0, 6, 5, 0, 0, 10, 1, 2, 7, 10, 9, 1, 0, 0, 4, 3, 8, 1, 6, 0, 0]
  vertexDarts := #[(0,4), (1,3), (2,0), (3,5), (4,2), (5,4), (6,3)]
  faceDarts := #[(4,0), (3,0), (5,0), (1,0), (6,0), (2,0), (4,1), (5,1), (6,2), (3,2), (5,2)]
  lastFace := 10
}

set_option maxRecDepth 3500 in
private theorem witness1 : realizes 1 1 := by
  let rot := makeRotation (m := 1) cert1 (by decide +kernel) (by decide +kernel)
  apply checked_sound cert1 rot
  unfold checked
  decide +kernel

private def cert2 : Certificate := {
  next := #[0, 0, 6, 5, 7, 2, 4, 3, 0, 0, 4, 7, 3, 6, 2, 5, 5, 6, 0, 0, 1, 7, 0, 4, 7, 4, 0, 0, 6, 0, 5, 1, 6, 2, 7, 1, 0, 0, 3, 0, 3, 7, 0, 6, 0, 0, 1, 2, 2, 5, 1, 4, 0, 3, 0, 0, 4, 3, 5, 0, 2, 1, 0, 0]
  previous := #[0, 0, 5, 7, 6, 3, 2, 4, 0, 0, 6, 4, 2, 7, 5, 3, 6, 4, 0, 0, 7, 0, 1, 5, 5, 7, 0, 0, 1, 6, 4, 0, 7, 3, 1, 6, 0, 0, 0, 2, 2, 6, 7, 0, 0, 0, 3, 1, 4, 2, 0, 5, 3, 1, 0, 0, 3, 5, 4, 1, 0, 2, 0, 0]
  vertexSteps := #[0, 0, 0, 2, 4, 1, 5, 3, 0, 0, 2, 0, 1, 4, 3, 5, 3, 5, 0, 0, 0, 2, 4, 1, 5, 3, 0, 0, 2, 0, 1, 4, 1, 4, 3, 5, 0, 0, 0, 2, 4, 1, 5, 3, 0, 0, 2, 0, 2, 0, 1, 4, 3, 5, 0, 0, 0, 2, 4, 1, 5, 3, 0, 0]
  faceSteps := #[0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2, 1, 1, 2, 0, 0, 0, 0, 1, 2, 2, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0]
  faceLabels := #[0, 0, 5, 3, 1, 4, 0, 2, 0, 0, 9, 11, 10, 7, 8, 6, 0, 10, 0, 0, 13, 5, 9, 12, 4, 6, 0, 0, 11, 15, 14, 3, 2, 11, 10, 14, 0, 0, 1, 13, 5, 8, 12, 4, 0, 0, 15, 7, 1, 9, 0, 15, 14, 8, 0, 0, 3, 7, 13, 6, 2, 12, 0, 0]
  vertexDarts := #[(0,2), (1,3), (2,4), (3,5), (4,6), (5,7), (6,1), (7,0)]
  faceDarts := #[(2,0), (6,0), (4,0), (7,0), (3,0), (5,0), (3,1), (7,1), (5,1), (6,1), (2,1), (4,1), (5,2), (7,2), (4,3), (6,3)]
  lastFace := 15
}

set_option maxRecDepth 3500 in
private theorem witness2 : realizes 2 1 := by
  let rot := makeRotation (m := 2) cert2 (by decide +kernel) (by decide +kernel)
  apply checked_sound cert2 rot
  unfold checked
  decide +kernel

private def cert3 : Certificate := {
  next := #[0, 0, 0, 7, 6, 8, 3, 5, 4, 0, 0, 0, 5, 8, 4, 7, 3, 6, 0, 0, 0, 4, 5, 7, 8, 6, 3, 6, 7, 8, 0, 0, 1, 2, 0, 5, 8, 5, 7, 0, 0, 2, 0, 6, 1, 7, 3, 4, 8, 1, 0, 0, 2, 0, 4, 8, 3, 0, 7, 0, 0, 1, 2, 3, 6, 5, 1, 2, 0, 4, 0, 0, 5, 4, 6, 2, 0, 3, 1, 0, 0]
  previous := #[0, 0, 0, 6, 8, 7, 4, 3, 5, 0, 0, 0, 7, 5, 3, 8, 6, 4, 0, 0, 0, 8, 3, 4, 7, 5, 6, 7, 5, 6, 0, 0, 8, 0, 1, 2, 6, 8, 5, 0, 0, 1, 7, 2, 0, 8, 4, 7, 1, 2, 0, 0, 0, 3, 3, 7, 8, 2, 0, 0, 0, 4, 1, 5, 3, 4, 0, 6, 2, 1, 0, 0, 4, 6, 3, 5, 1, 0, 2, 0, 0]
  vertexSteps := #[0, 0, 0, 0, 2, 4, 1, 5, 3, 0, 0, 0, 2, 0, 1, 4, 3, 5, 0, 0, 0, 0, 5, 4, 2, 3, 1, 4, 6, 2, 0, 0, 0, 3, 5, 1, 6, 4, 2, 0, 0, 3, 0, 1, 5, 1, 4, 6, 3, 5, 0, 0, 0, 2, 4, 1, 6, 5, 3, 0, 0, 2, 0, 2, 0, 4, 1, 5, 3, 6, 0, 0, 0, 2, 4, 5, 1, 6, 3, 0, 0]
  faceSteps := #[0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 2, 5, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2, 1, 1, 1, 0, 0, 0, 0, 0, 1, 2, 4, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0]
  faceLabels := #[0, 0, 0, 5, 3, 1, 4, 0, 2, 0, 0, 0, 9, 11, 10, 7, 8, 6, 0, 0, 0, 16, 12, 13, 12, 14, 15, 0, 10, 12, 0, 0, 17, 5, 9, 16, 4, 6, 13, 0, 0, 11, 18, 12, 3, 2, 11, 14, 10, 13, 0, 0, 1, 17, 5, 8, 15, 12, 4, 0, 0, 18, 7, 1, 9, 12, 0, 18, 14, 8, 0, 0, 3, 7, 16, 17, 6, 2, 15, 0, 0]
  vertexDarts := #[(0,3), (1,4), (2,3), (3,5), (4,6), (5,7), (6,8), (7,1), (8,0)]
  faceDarts := #[(3,0), (7,0), (5,0), (8,0), (4,0), (6,0), (4,1), (8,1), (6,1), (7,1), (3,1), (5,1), (3,2), (4,2), (5,2), (6,2), (8,2), (8,3), (7,4)]
  lastFace := 18
}

set_option maxRecDepth 3500 in
private theorem witness3 : realizes 3 2 := by
  let rot := makeRotation (m := 3) cert3 (by decide +kernel) (by decide +kernel)
  apply checked_sound cert3 rot
  unfold checked
  decide +kernel

private def cert4 : Certificate := {
  next := #[0, 0, 0, 0, 8, 7, 9, 4, 6, 5, 0, 0, 0, 0, 6, 9, 5, 8, 4, 7, 0, 0, 0, 0, 5, 6, 8, 9, 7, 4, 0, 0, 0, 0, 5, 8, 4, 9, 7, 6, 7, 8, 9, 6, 0, 0, 1, 2, 0, 3, 9, 6, 8, 7, 0, 0, 2, 0, 3, 1, 8, 4, 5, 9, 3, 1, 0, 0, 2, 0, 5, 9, 4, 8, 0, 3, 0, 0, 1, 2, 4, 7, 6, 5, 1, 2, 0, 3, 0, 0, 6, 5, 7, 4, 2, 0, 3, 1, 0, 0]
  previous := #[0, 0, 0, 0, 7, 9, 8, 5, 4, 6, 0, 0, 0, 0, 8, 6, 4, 9, 7, 5, 0, 0, 0, 0, 9, 4, 5, 8, 6, 7, 0, 0, 0, 0, 6, 4, 9, 8, 5, 7, 8, 6, 7, 9, 0, 0, 3, 0, 1, 2, 7, 9, 6, 8, 0, 0, 1, 3, 2, 0, 9, 5, 8, 4, 1, 2, 0, 0, 0, 3, 4, 8, 9, 5, 2, 0, 0, 0, 3, 1, 6, 4, 5, 7, 0, 3, 2, 1, 0, 0, 5, 7, 4, 6, 3, 1, 0, 2, 0, 0]
  vertexSteps := #[0, 0, 0, 0, 0, 2, 4, 1, 5, 3, 0, 0, 0, 0, 2, 0, 1, 4, 3, 5, 0, 0, 0, 0, 0, 5, 4, 2, 3, 1, 0, 0, 0, 0, 0, 5, 1, 3, 4, 2, 5, 7, 3, 1, 0, 0, 0, 4, 6, 2, 7, 5, 3, 1, 0, 0, 4, 0, 2, 6, 1, 5, 7, 3, 4, 6, 0, 0, 0, 2, 5, 1, 7, 3, 6, 4, 0, 0, 2, 0, 2, 0, 4, 6, 1, 5, 3, 7, 0, 0, 0, 2, 4, 6, 5, 1, 7, 3, 0, 0]
  faceSteps := #[0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2, 5, 2, 2, 2, 2, 0, 0, 0, 0, 2, 5, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 4, 4, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 1, 0, 0, 1, 1, 0, 0, 3, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0]
  faceLabels := #[0, 0, 0, 0, 5, 3, 1, 4, 0, 2, 0, 0, 0, 0, 9, 11, 10, 7, 8, 6, 0, 0, 0, 0, 16, 12, 13, 12, 14, 15, 0, 0, 0, 0, 21, 17, 20, 19, 18, 17, 0, 10, 12, 17, 0, 0, 21, 5, 9, 16, 4, 6, 13, 18, 0, 0, 11, 17, 12, 3, 2, 11, 14, 21, 10, 13, 0, 0, 1, 20, 5, 8, 15, 17, 12, 4, 0, 0, 19, 7, 1, 9, 12, 19, 0, 18, 14, 8, 0, 0, 3, 7, 16, 20, 17, 6, 2, 15, 0, 0]
  vertexDarts := #[(0,4), (1,5), (2,4), (3,4), (4,6), (5,7), (6,8), (7,9), (8,1), (9,0)]
  faceDarts := #[(4,0), (8,0), (6,0), (9,0), (5,0), (7,0), (5,1), (9,1), (7,1), (8,1), (4,1), (6,1), (4,2), (5,2), (6,2), (7,2), (9,2), (4,3), (5,3), (8,3), (9,3), (6,3)]
  lastFace := 21
}

set_option maxRecDepth 3500 in
private theorem witness4 : realizes 4 3 := by
  let rot := makeRotation (m := 4) cert4 (by decide +kernel) (by decide +kernel)
  apply checked_sound cert4 rot
  unfold checked
  decide +kernel

private def cert5 : Certificate := {
  next := #[0, 0, 0, 0, 0, 6, 7, 9, 10, 8, 5, 0, 0, 0, 0, 0, 8, 5, 9, 10, 6, 7, 0, 0, 0, 0, 0, 7, 8, 10, 9, 5, 6, 0, 0, 0, 0, 0, 10, 9, 5, 6, 7, 8, 0, 0, 0, 0, 0, 9, 10, 6, 5, 7, 8, 10, 0, 9, 7, 8, 0, 0, 2, 1, 4, 3, 1, 9, 10, 8, 7, 0, 0, 0, 2, 3, 4, 6, 10, 5, 9, 1, 3, 4, 0, 0, 0, 2, 9, 5, 6, 1, 10, 4, 3, 0, 0, 2, 0, 7, 4, 8, 6, 5, 2, 1, 3, 0, 0, 0, 8, 3, 7, 5, 6, 0, 2, 1, 4, 0, 0]
  previous := #[0, 0, 0, 0, 0, 10, 5, 6, 9, 7, 8, 0, 0, 0, 0, 0, 6, 9, 10, 5, 7, 8, 0, 0, 0, 0, 0, 9, 10, 5, 6, 8, 7, 0, 0, 0, 0, 0, 7, 8, 9, 10, 6, 5, 0, 0, 0, 0, 0, 8, 7, 9, 10, 5, 6, 1, 8, 7, 10, 9, 0, 0, 3, 4, 2, 0, 7, 0, 8, 9, 10, 0, 0, 4, 3, 1, 2, 9, 4, 10, 5, 6, 2, 0, 0, 0, 3, 1, 10, 3, 9, 6, 5, 1, 2, 0, 0, 0, 4, 8, 6, 5, 7, 1, 4, 3, 0, 2, 0, 0, 5, 7, 6, 1, 8, 3, 4, 2, 0, 0, 0]
  vertexSteps := #[0, 0, 0, 0, 0, 0, 5, 4, 2, 3, 1, 0, 0, 0, 0, 0, 0, 1, 3, 5, 2, 4, 0, 0, 0, 0, 0, 0, 3, 5, 2, 1, 4, 0, 0, 0, 0, 0, 0, 3, 1, 4, 2, 5, 0, 0, 0, 0, 0, 0, 3, 4, 1, 5, 2, 0, 1, 5, 7, 3, 0, 0, 6, 2, 4, 8, 0, 8, 4, 6, 2, 0, 0, 1, 5, 7, 3, 0, 6, 4, 2, 7, 3, 8, 0, 0, 1, 5, 0, 4, 7, 5, 2, 3, 6, 0, 0, 8, 1, 0, 5, 2, 7, 4, 3, 6, 8, 1, 0, 0, 0, 3, 5, 2, 7, 1, 6, 4, 8, 0, 0]
  faceSteps := #[0, 0, 0, 0, 0, 2, 3, 2, 2, 2, 2, 0, 0, 0, 0, 0, 1, 2, 2, 2, 3, 3, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2, 2, 2, 1, 2, 2, 0, 0, 0, 0, 0, 2, 2, 1, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 2, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 2, 0, 1, 1, 1, 1, 0, 0]
  faceLabels := #[0, 0, 0, 0, 0, 5, 0, 1, 3, 2, 4, 0, 0, 0, 0, 0, 0, 10, 8, 6, 9, 7, 0, 0, 0, 0, 0, 16, 13, 11, 14, 15, 12, 0, 0, 0, 0, 0, 21, 18, 20, 7, 19, 17, 0, 0, 0, 0, 0, 26, 23, 9, 25, 22, 24, 0, 6, 11, 17, 22, 0, 0, 21, 26, 16, 5, 1, 0, 14, 19, 24, 0, 0, 23, 18, 10, 13, 2, 9, 12, 21, 23, 11, 1, 0, 0, 20, 8, 4, 7, 15, 18, 26, 6, 14, 0, 0, 3, 25, 3, 10, 16, 20, 9, 22, 19, 2, 15, 0, 0, 5, 8, 13, 7, 25, 17, 24, 12, 4, 0, 0]
  vertexDarts := #[(0,5), (1,5), (2,5), (3,5), (4,5), (5,0), (6,0), (7,0), (8,0), (9,0), (10,0)]
  faceDarts := #[(5,0), (6,0), (7,0), (9,0), (8,0), (10,0), (5,1), (8,1), (10,1), (7,1), (9,1), (5,2), (7,2), (10,2), (6,2), (8,2), (9,2), (5,3), (8,3), (6,3), (9,3), (7,3), (5,4), (7,4), (6,4), (10,4), (8,4)]
  lastFace := 26
}

set_option maxRecDepth 3500 in
private theorem left5 : ∀ d : Dart 5, move cert5.previous (move cert5.next d) = d := by
  apply darts_by_source
  intro v
  fin_cases v <;> decide +kernel

set_option maxRecDepth 3500 in
private theorem right5 : ∀ d : Dart 5, move cert5.next (move cert5.previous d) = d := by
  apply darts_by_source
  intro v
  fin_cases v <;> decide +kernel

private def rot5 := makeRotation (m := 5) cert5 left5 right5

set_option maxRecDepth 3500 in
private theorem witness5 : realizes 5 3 := by
  apply checked_sound cert5 rot5
  unfold checked
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply darts_by_source
    intro v
    fin_cases v <;> decide +kernel
  · apply darts_by_source
    intro v
    fin_cases v <;> decide +kernel
  · apply darts_by_source
    intro v
    fin_cases v <;> decide +kernel
  · apply darts_by_source
    intro v
    fin_cases v <;> decide +kernel
  · decide +kernel
  · decide +kernel

private def cert6 : Certificate := {
  next := #[0, 0, 0, 0, 0, 0, 7, 8, 9, 10, 11, 6, 0, 0, 0, 0, 0, 0, 7, 9, 6, 11, 8, 10, 0, 0, 0, 0, 0, 0, 10, 6, 9, 7, 11, 8, 0, 0, 0, 0, 0, 0, 8, 10, 11, 6, 9, 7, 0, 0, 0, 0, 0, 0, 9, 11, 7, 8, 6, 10, 0, 0, 0, 0, 0, 0, 11, 6, 10, 8, 7, 9, 11, 8, 0, 9, 10, 1, 0, 0, 3, 4, 2, 5, 2, 5, 9, 11, 8, 10, 0, 0, 0, 1, 3, 4, 7, 10, 11, 6, 2, 0, 1, 4, 0, 0, 5, 3, 5, 7, 4, 10, 6, 11, 3, 2, 0, 0, 0, 1, 9, 2, 6, 7, 0, 8, 4, 5, 1, 3, 0, 0, 4, 9, 1, 8, 7, 6, 0, 3, 2, 5, 0, 0]
  previous := #[0, 0, 0, 0, 0, 0, 11, 6, 7, 8, 9, 10, 0, 0, 0, 0, 0, 0, 8, 6, 10, 7, 11, 9, 0, 0, 0, 0, 0, 0, 7, 9, 11, 8, 6, 10, 0, 0, 0, 0, 0, 0, 9, 11, 6, 10, 7, 8, 0, 0, 0, 0, 0, 0, 10, 8, 9, 6, 11, 7, 0, 0, 0, 0, 0, 0, 7, 10, 9, 11, 8, 6, 2, 5, 10, 8, 9, 11, 0, 0, 1, 3, 4, 0, 8, 9, 0, 10, 11, 1, 0, 0, 4, 2, 5, 3, 5, 6, 4, 11, 7, 10, 3, 0, 0, 0, 1, 2, 10, 11, 7, 6, 2, 0, 4, 1, 0, 0, 3, 5, 4, 8, 1, 9, 6, 7, 2, 3, 5, 0, 0, 0, 6, 2, 8, 7, 0, 9, 5, 4, 3, 1, 0, 0]
  vertexSteps := #[0, 0, 0, 0, 0, 0, 0, 5, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0, 5, 1, 4, 2, 3, 0, 0, 0, 0, 0, 0, 0, 1, 3, 2, 5, 4, 0, 0, 0, 0, 0, 0, 0, 3, 5, 1, 2, 4, 0, 0, 0, 0, 0, 0, 0, 3, 4, 5, 1, 2, 0, 0, 0, 0, 0, 0, 0, 1, 3, 4, 2, 5, 0, 7, 1, 5, 3, 8, 0, 0, 6, 4, 2, 9, 0, 7, 9, 4, 2, 6, 0, 0, 1, 8, 5, 3, 0, 3, 7, 5, 8, 1, 4, 9, 0, 0, 2, 6, 0, 7, 5, 2, 4, 9, 3, 6, 0, 0, 1, 8, 0, 4, 3, 8, 1, 6, 2, 7, 5, 9, 0, 0, 0, 4, 5, 7, 9, 2, 1, 8, 6, 3, 0, 0]
  faceSteps := #[0, 0, 0, 0, 0, 0, 2, 3, 2, 3, 2, 3, 0, 0, 0, 0, 0, 0, 2, 3, 2, 2, 3, 2, 0, 0, 0, 0, 0, 0, 1, 2, 2, 3, 2, 1, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2, 1, 2, 1, 2, 0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 2, 0, 0, 2, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 2, 2, 1, 1, 0, 0, 1, 1, 0, 0, 2, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 2, 0, 1, 1, 1, 1, 0, 0]
  faceLabels := #[0, 0, 0, 0, 0, 0, 5, 0, 1, 2, 3, 4, 0, 0, 0, 0, 0, 0, 11, 6, 10, 7, 9, 8, 0, 0, 0, 0, 0, 0, 0, 15, 13, 14, 12, 9, 0, 0, 0, 0, 0, 0, 21, 18, 16, 20, 19, 17, 0, 0, 0, 0, 0, 0, 25, 23, 14, 22, 4, 24, 0, 0, 0, 0, 0, 0, 6, 29, 2, 27, 28, 26, 0, 6, 12, 16, 22, 26, 0, 0, 11, 21, 25, 5, 1, 7, 0, 19, 24, 6, 0, 0, 23, 15, 29, 18, 2, 11, 14, 17, 23, 28, 16, 1, 0, 0, 10, 13, 3, 8, 15, 21, 14, 2, 22, 7, 0, 0, 20, 27, 4, 10, 9, 20, 25, 29, 12, 19, 28, 3, 0, 0, 5, 9, 13, 18, 4, 27, 26, 24, 17, 8, 0, 0]
  vertexDarts := #[(0,6), (1,6), (2,6), (3,6), (4,6), (5,6), (6,0), (7,0), (8,0), (9,0), (10,0), (11,0)]
  faceDarts := #[(6,0), (7,0), (8,0), (9,0), (10,0), (11,0), (6,1), (7,1), (9,1), (11,1), (10,1), (8,1), (6,2), (11,2), (8,2), (9,2), (6,3), (8,3), (11,3), (7,3), (10,3), (9,3), (6,4), (8,4), (7,4), (10,4), (6,5), (11,5), (8,5), (10,5)]
  lastFace := 29
}

set_option maxRecDepth 3500 in
private theorem left6 : ∀ d : Dart 6, move cert6.previous (move cert6.next d) = d := by
  apply darts_by_source
  intro v
  fin_cases v <;> decide +kernel

set_option maxRecDepth 3500 in
private theorem right6 : ∀ d : Dart 6, move cert6.next (move cert6.previous d) = d := by
  apply darts_by_source
  intro v
  fin_cases v <;> decide +kernel

private def rot6 := makeRotation (m := 6) cert6 left6 right6

set_option maxRecDepth 3500 in
private theorem witness6 : realizes 6 4 := by
  apply checked_sound cert6 rot6
  unfold checked
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply darts_by_source
    intro v
    fin_cases v <;> decide +kernel
  · apply darts_by_source
    intro v
    fin_cases v <;> decide +kernel
  · apply darts_by_source
    intro v
    fin_cases v <;> decide +kernel
  · apply darts_by_source
    intro v
    fin_cases v <;> decide +kernel
  · decide +kernel
  · decide +kernel

end OMA.MO157894Finite

theorem OMA.solution : OMA.R_mo_157894_R1.H1 :=
  ⟨OMA.MO157894Finite.witness0, OMA.MO157894Finite.witness1, OMA.MO157894Finite.witness2,
    OMA.MO157894Finite.witness3, OMA.MO157894Finite.witness4, OMA.MO157894Finite.witness5,
    OMA.MO157894Finite.witness6⟩
