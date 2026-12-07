import OMAStatements.S_mo_157894

/-!
# Orientable genus of `K(m,2,2,2)`

The small rotation witnesses are due to @Interne52105110 in Left to Solve PR #218735.
Timothy Sun's triangular-embedding argument motivates the exceptional lower bound at `m = 4`.
An independent octahedral cycle census excludes that triangulation here.
The general upper bound replaces one vertex of degree six by three copies and adds six faces.
-/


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



namespace MultipartiteGenus

open OMA.S_mo_157894 Equiv Equiv.Perm
open scoped BigOperators

abbrev RightDart := {p : Fin 6 × Fin 6 // p.1.val / 2 ≠ p.2.val / 2}

def dartCases (m : ℕ) : Dart m ≃ (Fin m × Fin 6) ⊕ (Fin 6 × Fin m) ⊕ RightDart where
  toFun
    | ⟨(.inl a, .inr b), _⟩ => .inl (a,b)
    | ⟨(.inr a, .inl b), _⟩ => .inr (.inl (a,b))
    | ⟨(.inr a, .inr b), h⟩ => .inr (.inr ⟨(a,b), by simpa [part] using h⟩)
    | ⟨(.inl _, .inl _), h⟩ => False.elim (h rfl)
  invFun
    | .inl (a,b) => ⟨(.inl a, .inr b), by simp [part, Nat.add_comm 1]⟩
    | .inr (.inl (a,b)) => ⟨(.inr a, .inl b), by simp [part]⟩
    | .inr (.inr ⟨(a,b), h⟩) => ⟨(.inr a, .inr b), by simpa [part] using h⟩
  left_inv d := by
    rcases d with ⟨⟨a,b⟩,h⟩
    cases a <;> cases b
    · exact (h rfl).elim
    · rfl
    · rfl
    · rfl
  right_inv d := by
    rcases d with ⟨a,b⟩ | (⟨a,b⟩ | ⟨⟨a,b⟩,h⟩) <;> rfl

theorem dartCard (m : ℕ) : Fintype.card (Dart m) = 12 * m + 24 := by
  have hr : Fintype.card RightDart = 24 := by decide
  rw [Fintype.card_congr (dartCases m)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hr]
  omega

def isRight {m : ℕ} : Vertex m → Bool
  | .inl _ => false
  | .inr _ => true

def rightDarts (m : ℕ) : Finset (Dart m) :=
  Finset.univ.filter fun d => isRight d.val.1 && isRight d.val.2

theorem rightDarts_mem {m : ℕ} (d : Dart m) : d ∈ rightDarts m ↔
    isRight d.val.1 = true ∧ isRight d.val.2 = true := by simp [rightDarts]

theorem rightDartsCard (m : ℕ) : (rightDarts m).card = 24 := by
  have hr : Fintype.card RightDart = 24 := by decide
  rw [← hr]
  let e : ↥(rightDarts m) ≃ RightDart :=
    { toFun := fun d => by
        have hd := (rightDarts_mem d.val).mp d.property
        rcases d with ⟨⟨⟨a | a, b | b⟩, h⟩, hm⟩
        · exact (Bool.false_ne_true hd.1).elim
        · exact (Bool.false_ne_true hd.1).elim
        · exact (Bool.false_ne_true hd.2).elim
        · exact ⟨(a,b), by simpa [part] using h⟩
      invFun := fun d => ⟨(dartCases m).symm (.inr (.inr d)), by
        rcases d with ⟨⟨a,b⟩,h⟩
        exact (rightDarts_mem _).mpr ⟨rfl, rfl⟩⟩
      left_inv := fun d => by
        have hd := (rightDarts_mem d.val).mp d.property
        rcases d with ⟨⟨⟨a | a, b | b⟩, h⟩, hm⟩
        · exact (Bool.false_ne_true hd.1).elim
        · exact (Bool.false_ne_true hd.1).elim
        · exact (Bool.false_ne_true hd.2).elim
        · rfl
      right_inv := fun d => by
        rcases d with ⟨⟨a,b⟩,h⟩
        rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

def facePerm {m : ℕ} (rot : Perm (Dart m)) : Perm (Dart m) := (reverse m).trans rot

theorem face_source {m : ℕ} (rot : Perm (Dart m))
    (hrot : ∀ d e, rot.SameCycle d e ↔ d.val.1 = e.val.1) (d : Dart m) :
    (facePerm rot d).val.1 = d.val.2 := by
  exact (hrot (rot (reverse m d)) (reverse m d)).mp
    (sameCycle_apply_left.mpr (SameCycle.refl _ _))

theorem rot_ne_self {m : ℕ} (rot : Perm (Dart m))
    (hrot : ∀ d e, rot.SameCycle d e ↔ d.val.1 = e.val.1) (d : Dart m) : rot d ≠ d := by
  intro hf
  let a : Fin 6 := match d.val.1 with | .inl _ => 0 | .inr b => if b.val < 2 then 2 else 0
  let b : Fin 6 := match d.val.1 with | .inl _ => 1 | .inr b => if b.val < 2 then 3 else 1
  have h₀ : ∀ i : Fin 6, i.val / 2 ≠ ((if i.val < 2 then 2 else 0) : Fin 6).val / 2 :=
    by decide
  have h₃ : ∀ i : Fin 6, i.val / 2 ≠ ((if i.val < 2 then 3 else 1) : Fin 6).val / 2 :=
    by decide
  have ha : part d.val.1 ≠ part (Sum.inr a : Vertex m) := by
    cases h : d.val.1 with
    | inl i => simp [a, h, part]
    | inr i => simpa [a, h, part] using h₀ i
  have hb : part d.val.1 ≠ part (Sum.inr b : Vertex m) := by
    cases h : d.val.1 with
    | inl i => simp [b, h, part]
    | inr i => simpa [b, h, part] using h₃ i
  have hab : a ≠ b := by
    cases h : d.val.1 with
    | inl i => simp [a, b, h]
    | inr i => fin_cases i <;> simp [a,b,h]
  let ea : Dart m := ⟨(d.val.1,.inr a), ha⟩
  let eb : Dart m := ⟨(d.val.1,.inr b), hb⟩
  have h₁ : d = ea := ((hrot d ea).mpr rfl).eq_of_left hf
  have h₂ : d = eb := ((hrot d eb).mpr rfl).eq_of_left hf
  exact hab (Sum.inr.inj (congrArg (fun e : Dart m => e.val.2) (h₁.symm.trans h₂)))

theorem face_ne_self {m : ℕ} (rot : Perm (Dart m))
    (hrot : ∀ d e, rot.SameCycle d e ↔ d.val.1 = e.val.1) (d : Dart m) :
    facePerm rot d ≠ d := by
  intro h
  have hst := face_source rot hrot d
  rw [h] at hst
  exact d.property (congrArg part hst)

theorem face_sq_ne_self {m : ℕ} (rot : Perm (Dart m))
    (hrot : ∀ d e, rot.SameCycle d e ↔ d.val.1 = e.val.1) (d : Dart m) :
    facePerm rot (facePerm rot d) ≠ d := by
  intro h
  have h₁ := face_source rot hrot d
  have h₂ := face_source rot hrot (facePerm rot d)
  rw [h] at h₂
  have hrev : facePerm rot d = reverse m d := Subtype.ext (Prod.ext h₁ h₂.symm)
  exact rot_ne_self rot hrot (reverse m d) hrev

theorem crossRight {m : ℕ} {d : Dart m} (h : d ∉ rightDarts m) :
    isRight d.val.1 = !isRight d.val.2 := by
  rw [rightDarts_mem] at h
  rcases d with ⟨⟨a | a, b | b⟩, hd⟩
  · exact (hd rfl).elim
  · rfl
  · rfl
  · exact (h ⟨rfl,rfl⟩).elim

abbrev Face {m : ℕ} (f : Perm (Dart m)) := Quotient (SameCycle.setoid f)

def faceOf {m : ℕ} (f : Perm (Dart m)) (d : Dart m) : Face f := Quotient.mk _ d

theorem faceOf_step {m : ℕ} (f : Perm (Dart m)) (d : Dart m) : faceOf f (f d) = faceOf f d :=
  Quotient.sound (sameCycle_apply_left.mpr (SameCycle.refl _ _))

noncomputable def faceDarts {m : ℕ} {f : Perm (Dart m)} (c : Face f) : Finset (Dart m) := by
  classical exact Finset.univ.filter fun d => faceOf f d = c

theorem faceDarts_mem {m : ℕ} {f : Perm (Dart m)} (c : Face f) (d : Dart m) :
    d ∈ faceDarts c ↔ faceOf f d = c := by classical simp [faceDarts]

theorem faceDarts_total {m : ℕ} (f : Perm (Dart m)) [Fintype (Face f)] :
    ∑ c : Face f, (faceDarts c).card = 12 * m + 24 := by
  classical
  simpa only [faceDarts, Finset.mem_univ, Finset.filter_true, Finset.card_univ, dartCard] using
    Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ (faceOf f)

theorem largeFace {m : ℕ} (rot : Perm (Dart m))
    (hrot : ∀ d e, rot.SameCycle d e ↔ d.val.1 = e.val.1) :
    ∀ c : Face (facePerm rot), 3 ≤ (faceDarts c).card ∧
      4 ≤ (faceDarts c).card + ((faceDarts c) ∩ rightDarts m).card := by
  classical
  intro c
  induction c using Quotient.inductionOn with
  | _ d =>
    let f := facePerm rot
    change 3 ≤ (faceDarts (faceOf f d)).card ∧
      4 ≤ (faceDarts (faceOf f d)).card + ((faceDarts (faceOf f d)) ∩ rightDarts m).card
    let A := faceDarts (faceOf f d)
    change 3 ≤ A.card ∧ 4 ≤ A.card + (A ∩ rightDarts m).card
    have hA (e : Dart m) : e ∈ A ↔ faceOf f e = faceOf f d := faceDarts_mem _ _
    have hd : d ∈ A := (hA _).mpr rfl
    have hfd : f d ∈ A := (hA _).mpr (faceOf_step _ _)
    have hffd : f (f d) ∈ A := (hA _).mpr (by rw [faceOf_step, faceOf_step])
    have hfffd : f (f (f d)) ∈ A := (hA _).mpr (by rw [faceOf_step, faceOf_step, faceOf_step])
    have h₁ : f d ≠ d := face_ne_self rot hrot d
    have h₂ : f (f d) ≠ d := face_sq_ne_self rot hrot d
    have h₃ : f (f d) ≠ f d := fun h => h₁ (f.injective h)
    have hcard : 3 ≤ A.card := by
      have hsub : ({f (f d),f d,d} : Finset (Dart m)) ⊆ A := by
        simp [Finset.insert_subset_iff, hd, hfd, hffd]
      simpa [Finset.card_insert_of_notMem, h₁,h₂,h₃] using Finset.card_le_card hsub
    refine ⟨hcard, ?_⟩
    by_cases hright : (A ∩ rightDarts m).Nonempty
    · have := Finset.card_pos.mpr hright
      omega
    have hcross (e : Dart m) (he : e ∈ A) : isRight e.val.1 = !isRight (f e).val.1 := by
      change isRight e.val.1 = !isRight (facePerm rot e).val.1
      rw [face_source rot hrot]
      exact crossRight (fun hr => hright ⟨e, Finset.mem_inter.mpr ⟨he,hr⟩⟩)
    have h₄ : f (f (f d)) ≠ d := by
      intro h
      have h₅ := hcross d hd
      have h₆ := hcross (f d) hfd
      have h₇ := hcross (f (f d)) hffd
      rw [h] at h₇
      simp [h₆,h₇] at h₅
    have h₅ : f (f (f d)) ≠ f d := fun h => h₂ (f.injective h)
    have h₆ : f (f (f d)) ≠ f (f d) := fun h => h₁ (f.injective (f.injective h))
    have hsub : ({f (f (f d)),f (f d),f d,d} : Finset (Dart m)) ⊆ A := by
      simp [Finset.insert_subset_iff, hd, hfd, hffd, hfffd]
    have hcard' : 4 ≤ A.card := by
      simpa [Finset.card_insert_of_notMem, h₁,h₂,h₃,h₄,h₅,h₆] using Finset.card_le_card hsub
    omega

theorem faceCount_bounds {m : ℕ} (rot : Perm (Dart m))
    (hrot : ∀ d e, rot.SameCycle d e ↔ d.val.1 = e.val.1) :
    3 * Nat.card (Face (facePerm rot)) ≤ 12 * m + 24 ∧
      4 * Nat.card (Face (facePerm rot)) ≤ 12 * m + 48 := by
  classical
  let f := facePerm rot
  let _ := Fintype.ofFinite (Face f)
  have hsum := faceDarts_total f
  have hright : ∑ c : Face f, (faceDarts c ∩ rightDarts m).card = 24 := by
    have hfilter (c : Face f) : (faceDarts c ∩ rightDarts m) =
        (rightDarts m).filter (fun d => faceOf f d = c) := by
      ext d
      simp [faceDarts, and_comm]
    simpa only [hfilter, Finset.mem_univ, Finset.filter_true, rightDartsCard] using
      Finset.sum_card_fiberwise_eq_card_filter (rightDarts m) Finset.univ (faceOf f)
  have h₃ := Finset.sum_le_sum (s := (Finset.univ : Finset (Face f)))
    (fun c _ => (largeFace rot hrot c).1)
  have h₄ := Finset.sum_le_sum (s := (Finset.univ : Finset (Face f)))
    (fun c _ => (largeFace rot hrot c).2)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_add_distrib,
    hsum, hright] at h₃ h₄
  change 3 * Nat.card (Face f) ≤ 12 * m + 24 ∧ 4 * Nat.card (Face f) ≤ 12 * m + 48
  rw [Nat.card_eq_fintype_card]
  omega

def genusBound : ℕ → ℕ
  | 0 => 0
  | 1 | 2 => 1
  | 3 => 2
  | 4 => 3
  | m => m-2

/-- The sharp lower bound in every case except the genus-two triangulation question at `m = 4`. -/
theorem lower_except_four {m g : ℕ} (h : realizes m g) (hm : m ≠ 4) :
    genusBound m ≤ g := by
  obtain ⟨rot, hrot, hEuler⟩ := h
  have hf := faceCount_bounds rot hrot
  change m + 6 + Nat.card (Face (facePerm rot)) + 2*g = 2 + (6*m + 12) at hEuler
  rcases m with _ | _ | _ | _ | _ | m <;> simp_all [genusBound] <;> omega

theorem triangular_at_twenty_four_faces (rot : Perm (Dart 4))
    (hrot : ∀ d e, rot.SameCycle d e ↔ d.val.1 = e.val.1)
    (hfaces : Nat.card (Face (facePerm rot)) = 24) (d : Dart 4) :
    facePerm rot (facePerm rot (facePerm rot d)) = d := by
  classical
  let f := facePerm rot
  let _ := Fintype.ofFinite (Face f)
  change f (f (f d)) = d
  change Nat.card (Face f) = 24 at hfaces
  rw [Nat.card_eq_fintype_card] at hfaces
  by_contra h₄
  let A := faceDarts (faceOf f d)
  have hA (e : Dart 4) : e ∈ A ↔ faceOf f e = faceOf f d := faceDarts_mem _ _
  have hd : d ∈ A := (hA _).mpr rfl
  have hfd : f d ∈ A := (hA _).mpr (faceOf_step _ _)
  have hffd : f (f d) ∈ A := (hA _).mpr (by rw [faceOf_step, faceOf_step])
  have hfffd : f (f (f d)) ∈ A := (hA _).mpr (by rw [faceOf_step, faceOf_step, faceOf_step])
  have h₁ : f d ≠ d := face_ne_self rot hrot d
  have h₂ : f (f d) ≠ d := face_sq_ne_self rot hrot d
  have h₃ : f (f d) ≠ f d := fun h => h₁ (f.injective h)
  have h₅ : f (f (f d)) ≠ f d := fun h => h₂ (f.injective h)
  have h₆ : f (f (f d)) ≠ f (f d) := fun h => h₁ (f.injective (f.injective h))
  have hsub : ({f (f (f d)),f (f d),f d,d} : Finset (Dart 4)) ⊆ A := by
    simp [Finset.insert_subset_iff, hd, hfd, hffd, hfffd]
  have hcard : 4 ≤ A.card := by
    simpa [Finset.card_insert_of_notMem, h₁,h₂,h₃,h₄,h₅,h₆] using Finset.card_le_card hsub
  have hlt : (∑ _ : Face f, (3 : ℕ)) < ∑ c : Face f, (faceDarts c).card :=
    Finset.sum_lt_sum (fun c _ => (largeFace rot hrot c).1)
      ⟨faceOf f d, Finset.mem_univ _, by change 3 < A.card; omega⟩
  have hsum := faceDarts_total f
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hfaces, hsum] at hlt
  omega

end MultipartiteGenus

namespace MultipartiteGenus

abbrev OctahedronPerm := Equiv.Perm (Fin 6)

/-- A directed Hamilton cycle in the octahedral graph with opposite pairs `01`, `23`, `45`. -/
def octahedronCycle (p : OctahedronPerm) : Prop :=
  (∀ v : Fin 6, v.val / 2 ≠ (p v).val / 2) ∧
  ∀ i : Fin 5, (p ^ (i.val + 1)) 0 ≠ 0

instance (p : OctahedronPerm) : Decidable (octahedronCycle p) := by
  unfold octahedronCycle
  infer_instance

/-- Two cycles share neither a directed edge nor mutually reversed consecutive edges. -/
def fitAt (p q : OctahedronPerm) (v : Fin 6) : Prop :=
  p v ≠ q v ∧ ¬ (q (p (p v)) = p v ∧ q (p v) = v)

instance (p q : OctahedronPerm) (v : Fin 6) : Decidable (fitAt p q v) := by
  unfold fitAt
  infer_instance

def fit (p q : OctahedronPerm) : Bool := (List.finRange 6).all fun v => decide (fitAt p q v)

def octahedronOptions (v : Fin 6) : Finset OctahedronPerm :=
  Finset.univ.filter fun p => p 0 = v ∧ octahedronCycle p

def fourCover : Prop :=
  ∃ a ∈ octahedronOptions 2, ∃ b ∈ octahedronOptions 3, fit a b = true ∧
  ∃ c ∈ octahedronOptions 4, fit a c = true ∧ fit b c = true ∧
  ∃ d ∈ octahedronOptions 5, fit a d = true ∧ fit b d = true ∧ fit c d = true

instance : Decidable fourCover := by
  unfold fourCover
  infer_instance

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem no_fourCover : ¬ fourCover := by decide

theorem fit_true {p q : OctahedronPerm} (h : ∀ v, fitAt p q v) : fit p q = true := by
  simp [fit, h]

theorem options_mem {p : OctahedronPerm} {v : Fin 6}
    (hc : octahedronCycle p) (hv : p 0 = v) : p ∈ octahedronOptions v := by
  simp [octahedronOptions, hc, hv]

theorem no_octahedral_four_cover {a b c d : OctahedronPerm}
    (ha : octahedronCycle a) (hb : octahedronCycle b)
    (hc : octahedronCycle c) (hd : octahedronCycle d)
    (h₂ : a 0 = 2) (h₃ : b 0 = 3) (h₄ : c 0 = 4) (h₅ : d 0 = 5)
    (hab : ∀ v, fitAt a b v) (hac : ∀ v, fitAt a c v) (had : ∀ v, fitAt a d v)
    (hbc : ∀ v, fitAt b c v) (hbd : ∀ v, fitAt b d v) (hcd : ∀ v, fitAt c d v) : False := by
  exact no_fourCover ⟨a, options_mem ha h₂, b, options_mem hb h₃, fit_true hab,
    c, options_mem hc h₄, fit_true hac, fit_true hbc, d, options_mem hd h₅,
    fit_true had, fit_true hbd, fit_true hcd⟩

end MultipartiteGenus

namespace MultipartiteGenus

open OMA.S_mo_157894 Equiv Equiv.Perm

abbrev RotationConditions (rot : Perm (Dart 4)) :=
  ∀ d e, rot.SameCycle d e ↔ d.val.1 = e.val.1

theorem rotation_period (rot : Perm (Dart 4)) (hrot : RotationConditions rot)
    (d : Dart 4) (k : ℕ) (h : (rot ^ k) d = d) :
    (if isRight d.val.1 then 8 else 6) ∣ k := by
  classical
  have hmove := rot_ne_self rot hrot d
  have hmem : d ∈ (rot.cycleOf d).support := (mem_support_cycleOf_iff' hmove).mpr SameCycle.rfl
  have hcard : (rot.cycleOf d).support.card = if isRight d.val.1 then 8 else 6 := by
    have hs : (rot.cycleOf d).support = Finset.univ.filter (fun e : Dart 4 => d.val.1 = e.val.1) := by
      ext e
      simp [mem_support_cycleOf_iff' hmove, hrot]
    rw [hs]
    exact (show ∀ d : Dart 4, (Finset.univ.filter (fun e : Dart 4 => d.val.1 = e.val.1)).card =
      if isRight d.val.1 then 8 else 6 by decide) d
  simpa only [hcard] using ((isCycleOn_support_cycleOf rot d).pow_apply_eq hmem).mp h

def leftToRight (a : Fin 4) (u : Fin 6) : Dart 4 :=
  ⟨(.inl a, .inr u), by simp [part, Nat.add_comm 1]⟩

def rightToLeft (u : Fin 6) (a : Fin 4) : Dart 4 :=
  ⟨(.inr u, .inl a), by simp [part]⟩

def rightToRight (u v : Fin 6) (h : u.val / 2 ≠ v.val / 2) : Dart 4 :=
  ⟨(.inr u, .inr v), by simpa [part] using h⟩

def leftNeighbors (i : Fin 4) : Fin 6 ≃ {d : Dart 4 // d.val.1 = Sum.inl i} where
  toFun u := ⟨leftToRight i u, rfl⟩
  invFun d := by
    rcases d with ⟨⟨⟨a,b⟩,h⟩,ha⟩
    change a = Sum.inl i at ha
    subst a
    cases b with
    | inl j => exact (h rfl).elim
    | inr u => exact u
  left_inv _ := rfl
  right_inv d := by
    rcases d with ⟨⟨⟨a,b⟩,h⟩,ha⟩
    change a = Sum.inl i at ha
    subst a
    cases b with
    | inl j => exact (h rfl).elim
    | inr u => rfl

theorem rotSource (rot : Perm (Dart 4)) (hrot : RotationConditions rot) (d : Dart 4) :
    (rot d).val.1 = d.val.1 :=
  (hrot _ _).mp (sameCycle_apply_left.mpr (SameCycle.refl _ _))

def leftCycle (rot : Perm (Dart 4)) (hrot : RotationConditions rot) (i : Fin 4) : OctahedronPerm :=
  ((leftNeighbors i).trans (rot.subtypePerm fun d => by rw [rotSource rot hrot d])).trans
    (leftNeighbors i).symm |>.symm

theorem leftCycle_rotate (rot : Perm (Dart 4)) (hrot : RotationConditions rot)
    (i : Fin 4) (u : Fin 6) : rot (leftToRight i (leftCycle rot hrot i u)) = leftToRight i u := by
  let R := rot.subtypePerm (p := fun d => d.val.1 = Sum.inl i) (fun d => by rw [rotSource rot hrot d])
  change rot (leftToRight i ((leftNeighbors i).symm (R.symm (leftNeighbors i u)))) = leftToRight i u
  have h := (leftNeighbors i).apply_symm_apply (R.symm (leftNeighbors i u))
  exact (congrArg (fun d => rot d.val) h).trans
    (congrArg Subtype.val (R.apply_symm_apply (leftNeighbors i u)))

theorem leftCycle_period (rot : Perm (Dart 4)) (hrot : RotationConditions rot)
    (i : Fin 4) (u : Fin 6) (k : ℕ) (h : (leftCycle rot hrot i ^ k) u = u) : 6 ∣ k := by
  let p := leftCycle rot hrot i
  have hpow (n : ℕ) : (rot ^ n) (leftToRight i ((p ^ n) u)) = leftToRight i u := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        (rot ^ (n + 1)) (leftToRight i ((p ^ (n + 1)) u)) =
            (rot ^ n) (rot (leftToRight i (p ((p ^ n) u)))) := by
              rw [pow_succ rot n, pow_succ' p n, mul_apply, mul_apply]
        _ = leftToRight i u := by rw [leftCycle_rotate rot hrot, ih]
  have hfix : (rot ^ k) (leftToRight i u) = leftToRight i u := by
    simpa only [p, h] using hpow k
  exact rotation_period rot hrot (leftToRight i u) k hfix

structure TriangleLink (rot : Perm (Dart 4)) (i : Fin 4) (u v : Fin 6) : Prop where
  adjacent : u.val / 2 ≠ v.val / 2
  outward : rot (rightToLeft u i) = rightToRight u v adjacent
  inward : rot (rightToRight v u (Ne.symm adjacent)) = rightToLeft v i

theorem triangleLink (rot : Perm (Dart 4)) (hrot : RotationConditions rot)
    (htri : ∀ d, facePerm rot (facePerm rot (facePerm rot d)) = d)
    (i : Fin 4) (u : Fin 6) : TriangleLink rot i u (leftCycle rot hrot i u) := by
  let d := leftToRight i u
  let f := facePerm rot
  let e := f d
  let t := f e
  have hef : e.val.1 = Sum.inr u := face_source rot hrot d
  have hnotice : f t = d := htri d
  have htf : t.val.2 = Sum.inl i := by
    have h := face_source rot hrot t
    change (f t).val.1 = t.val.2 at h
    rw [hnotice] at h
    exact h.symm
  have htt : t.val.1 = e.val.2 := face_source rot hrot e
  have ⟨v, hv⟩ : ∃ v : Fin 6, t.val.1 = Sum.inr v := by
    cases heq : t.val.1 with
    | inl a => exact (t.property (by rw [heq, htf]; rfl)).elim
    | inr v => exact ⟨v, rfl⟩
  have ht : t = rightToLeft v i := Subtype.ext (Prod.ext hv htf)
  have hback : rot (leftToRight i v) = leftToRight i u := by
    rw [ht] at hnotice
    exact hnotice
  have hvp : v = leftCycle rot hrot i u := by
    apply Sum.inr.inj (α := Fin 4)
    exact congrArg (fun d : Dart 4 => d.val.2)
      (rot.injective (hback.trans (leftCycle_rotate rot hrot i u).symm))
  have hadj : u.val / 2 ≠ v.val / 2 := by
    have h := e.property
    rw [hef, ← htt, hv] at h
    simpa [part] using h
  have he : e = rightToRight u v hadj := Subtype.ext (Prod.ext hef (htt.symm.trans hv))
  have hout : rot (rightToLeft u i) = rightToRight u v hadj := he
  have hin : rot (rightToRight v u (Ne.symm hadj)) = rightToLeft v i := by
    have he' : f e = rightToLeft v i := ht
    rw [he] at he'
    exact he'
  rw [← hvp]
  exact ⟨hadj, hout, hin⟩

theorem fit_cycles (rot : Perm (Dart 4)) (hrot : RotationConditions rot)
    (htri : ∀ d, facePerm rot (facePerm rot (facePerm rot d)) = d)
    {i j : Fin 4} (hij : i ≠ j) (u : Fin 6) :
    fitAt (leftCycle rot hrot i) (leftCycle rot hrot j) u := by
  let p := leftCycle rot hrot i
  let q := leftCycle rot hrot j
  have a := triangleLink rot hrot htri i u
  constructor
  · intro h
    have b := triangleLink rot hrot htri j u
    change p u = q u at h
    have ex : rightToRight u (p u) a.adjacent = rightToRight u (q u) b.adjacent :=
      Subtype.ext (Prod.ext rfl (congrArg Sum.inr h))
    have he := rot.injective (a.outward.trans (ex.trans b.outward.symm))
    exact hij (Sum.inl.inj (congrArg (fun d : Dart 4 => d.val.2) he))
  · rintro ⟨hc, hd⟩
    change q (p (p u)) = p u at hc
    change q (p u) = u at hd
    let v := p u
    let w := p v
    have b := triangleLink rot hrot htri i v
    have c := triangleLink rot hrot htri j w
    have d := triangleLink rot hrot htri j v
    let X := rightToRight v u (Ne.symm a.adjacent)
    let Y := rightToRight v w b.adjacent
    have hX : rot X = rightToLeft v i := a.inward
    have hY : rot (rightToLeft v i) = Y := b.outward
    have hZ : rot Y = rightToLeft v j := by
      have he : Y = rightToRight (q w) w (Ne.symm c.adjacent) :=
        Subtype.ext (Prod.ext (congrArg Sum.inr hc.symm) rfl)
      have he' : rightToLeft (q w) j = rightToLeft v j := congrArg (fun a => rightToLeft a j) hc
      exact (congrArg rot he).trans (c.inward.trans he')
    have hW : rot (rightToLeft v j) = X := by
      have he : rightToRight v (q v) d.adjacent = X :=
        Subtype.ext (Prod.ext rfl (congrArg Sum.inr hd))
      exact d.outward.trans he
    have hp : (rot ^ 4) X = X := by
      change rot (rot (rot (rot X))) = X
      rw [hX, hY, hZ, hW]
    exact (by decide : ¬ 8 ∣ 4) (rotation_period rot hrot X 4 hp)

theorem no_triangular_rotation (rot : Perm (Dart 4)) (hrot : RotationConditions rot)
    (htri : ∀ d, facePerm rot (facePerm rot (facePerm rot d)) = d) : False := by
  let p := leftCycle rot hrot
  have hcycle (i : Fin 4) : octahedronCycle (p i) := by
    refine ⟨fun u => (triangleLink rot hrot htri i u).adjacent, ?_⟩
    intro k h
    have hdvd := leftCycle_period rot hrot i 0 (k.val + 1) h
    have hval := k.isLt
    omega
  have hval (i : Fin 4) : 2 ≤ (p i 0).val := by
    have h := (hcycle i).1 0
    change 0 ≠ (p i 0).val / 2 at h
    omega
  let choices (i : Fin 4) : Fin 4 := ⟨(p i 0).val - 2, by have := (p i 0).isLt; omega⟩
  have chooseInj : Function.Injective choices := by
    intro i j h
    by_contra hne
    have heq := congrArg Fin.val h
    change (p i 0).val - 2 = (p j 0).val - 2 at heq
    have hi := hval i
    have hj := hval j
    have he : p i 0 = p j 0 := Fin.ext (by omega)
    exact (fit_cycles rot hrot htri hne 0).1 he
  have hsurj := Finite.surjective_of_injective chooseInj
  obtain ⟨a, ha⟩ := hsurj 0
  obtain ⟨b, hb⟩ := hsurj 1
  obtain ⟨c, hc⟩ := hsurj 2
  obtain ⟨d, hd⟩ := hsurj 3
  have hnext (i k : Fin 4) (h : choices i = k) : (p i 0).val = k.val + 2 := by
    have hx := congrArg Fin.val h
    change (p i 0).val - 2 = k.val at hx
    have := hval i
    omega
  have hne {i j k l : Fin 4} (h₁ : choices i = k) (h₂ : choices j = l) (h : k ≠ l) : i ≠ j :=
    fun h' => h (h₁.symm.trans (h' ▸ h₂))
  exact no_octahedral_four_cover (hcycle a) (hcycle b) (hcycle c) (hcycle d)
    (Fin.ext (hnext a 0 ha)) (Fin.ext (hnext b 1 hb))
    (Fin.ext (hnext c 2 hc)) (Fin.ext (hnext d 3 hd))
    (fit_cycles rot hrot htri (hne ha hb (by decide)))
    (fit_cycles rot hrot htri (hne ha hc (by decide)))
    (fit_cycles rot hrot htri (hne ha hd (by decide)))
    (fit_cycles rot hrot htri (hne hb hc (by decide)))
    (fit_cycles rot hrot htri (hne hb hd (by decide)))
    (fit_cycles rot hrot htri (hne hc hd (by decide)))

theorem lower_bound {m g : ℕ} (h : realizes m g) : genusBound m ≤ g := by
  by_cases hm : m = 4
  · subst m
    obtain ⟨rot, hrot, hEuler⟩ := h
    have hCount := (faceCount_bounds rot hrot).1
    change 10 + Nat.card (Face (facePerm rot)) + 2*g = 38 at hEuler
    change 3 ≤ g
    by_contra hg
    have hfaces : Nat.card (Face (facePerm rot)) = 24 := by omega
    exact no_triangular_rotation rot hrot (triangular_at_twenty_four_faces rot hrot hfaces)
  · exact lower_except_four h hm

end MultipartiteGenus




namespace GenusCycleInsertion

open Equiv Equiv.Perm

variable {α β : Type*}

/-- A map which sends each step of a permutation into an orbit sends every orbit into an orbit. -/
theorem map_sameCycle_of_step [Finite α] {p : Equiv.Perm α} {q : Equiv.Perm β}
    (f : α → β) (step : ∀ a, q.SameCycle (f a) (f (p a))) {a b : α}
    (h : p.SameCycle a b) : q.SameCycle (f a) (f b) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, (p ^ n) a = b := by
    obtain ⟨n, _, hn⟩ := h.exists_pow_eq'
    exact ⟨n, hn⟩
  clear h
  induction n with
  | zero => simpa using SameCycle.refl q (f a)
  | succ n ih =>
    rw [pow_succ', mul_apply]
    exact ih.trans (step ((p ^ n) a))

def collapse (x : α) : α ⊕ Fin 2 → α
  | .inl a => a
  | .inr _ => x

def gamma [DecidableEq α] (x : α) : Equiv.Perm (α ⊕ Fin 2) :=
  Equiv.swap (.inl x) (.inr 1) * Equiv.swap (.inl x) (.inr 0)

def insertEven [DecidableEq α] (p : Equiv.Perm α) (x : α) : Equiv.Perm (α ⊕ Fin 2) :=
  Equiv.sumCongr p (Equiv.refl (Fin 2)) * gamma x

def insertOdd [DecidableEq α] (p : Equiv.Perm α) (x : α) : Equiv.Perm (α ⊕ Fin 2) :=
  (gamma x)⁻¹ * Equiv.sumCongr p (Equiv.refl (Fin 2))

section
variable [DecidableEq α] (p : Equiv.Perm α) (x : α)

@[simp] theorem insertEven_apply_x : insertEven p x (.inl x) = .inr 0 := by
  simp [insertEven, gamma, Equiv.swap_apply_of_ne_of_ne]

@[simp] theorem insertEven_apply_extra_zero : insertEven p x (.inr 0) = .inr 1 := by
  simp [insertEven, gamma]

@[simp] theorem insertEven_apply_extra_one : insertEven p x (.inr 1) = .inl (p x) := by
  simp [insertEven, gamma, Equiv.swap_apply_of_ne_of_ne]

theorem insertEven_apply_old_ne {a : α} (ha : a ≠ x) :
    insertEven p x (.inl a) = .inl (p a) := by
  simp [insertEven, gamma, Equiv.swap_apply_of_ne_of_ne, ha]

theorem sameCycle_insertEven_iff [Finite α] (a b : α ⊕ Fin 2) :
    (insertEven p x).SameCycle a b ↔ p.SameCycle (collapse x a) (collapse x b) := by
  have backwardStep (v : α ⊕ Fin 2) :
      p.SameCycle (collapse x v) (collapse x (insertEven p x v)) := by
    cases v with
    | inl v =>
      by_cases hv : v = x
      · subst v
        rw [insertEven_apply_x]
        exact SameCycle.refl p x
      · rw [insertEven_apply_old_ne p x hv]
        exact (SameCycle.refl p v).apply_right
    | inr i =>
      fin_cases i
      · change p.SameCycle x (collapse x (insertEven p x (.inr 0)))
        rw [insertEven_apply_extra_zero]
        exact SameCycle.refl p x
      · change p.SameCycle x (collapse x (insertEven p x (.inr 1)))
        rw [insertEven_apply_extra_one]
        exact (SameCycle.refl p x).apply_right
  have first : (insertEven p x).SameCycle (.inl x) (.inr 0) := by
    simpa only [insertEven_apply_x] using
      (SameCycle.refl (insertEven p x) (Sum.inl x)).apply_right
  have second : (insertEven p x).SameCycle (.inl x) (.inr 1) := by
    simpa only [insertEven_apply_extra_zero] using first.apply_right
  have forwardStep (v : α) : (insertEven p x).SameCycle (.inl v) (.inl (p v)) := by
    by_cases hv : v = x
    · subst v
      simpa only [insertEven_apply_extra_one] using second.apply_right
    · simpa only [insertEven_apply_old_ne p x hv] using
        (SameCycle.refl (insertEven p x) (Sum.inl v)).apply_right
  have bridge (v : α ⊕ Fin 2) : (insertEven p x).SameCycle v (.inl (collapse x v)) := by
    cases v with
    | inl v => exact SameCycle.refl _ _
    | inr i =>
      fin_cases i
      · exact first.symm
      · exact second.symm
  constructor
  · exact map_sameCycle_of_step (collapse x) backwardStep
  · intro h
    exact (bridge a).trans ((map_sameCycle_of_step Sum.inl forwardStep h).trans (bridge b).symm)

theorem insertOdd_eq_inv_even_inv : insertOdd p x = (insertEven p⁻¹ x)⁻¹ := by
  simp only [insertOdd, insertEven, mul_inv_rev]
  rfl

@[simp] theorem insertOdd_apply_extra_zero : insertOdd p x (.inr 0) = .inl x := by
  rw [insertOdd_eq_inv_even_inv]
  apply (Equiv.symm_apply_eq _).2
  exact (insertEven_apply_x p⁻¹ x).symm

@[simp] theorem insertOdd_apply_extra_one : insertOdd p x (.inr 1) = .inr 0 := by
  rw [insertOdd_eq_inv_even_inv]
  apply (Equiv.symm_apply_eq _).2
  exact (insertEven_apply_extra_zero p⁻¹ x).symm

theorem insertOdd_apply_old_eq {a : α} (ha : p a = x) :
    insertOdd p x (.inl a) = .inr 1 := by
  rw [insertOdd_eq_inv_even_inv]
  apply (Equiv.symm_apply_eq _).2
  rw [insertEven_apply_extra_one, ← ha]
  exact congrArg Sum.inl (p.symm_apply_apply a).symm

theorem insertOdd_apply_old_ne {a : α} (ha : p a ≠ x) :
    insertOdd p x (.inl a) = .inl (p a) := by
  rw [insertOdd_eq_inv_even_inv]
  apply (Equiv.symm_apply_eq _).2
  rw [insertEven_apply_old_ne p⁻¹ x ha]
  exact congrArg Sum.inl (p.symm_apply_apply a).symm

theorem sameCycle_insertOdd_iff [Finite α] (a b : α ⊕ Fin 2) :
    (insertOdd p x).SameCycle a b ↔ p.SameCycle (collapse x a) (collapse x b) := by
  rw [insertOdd_eq_inv_even_inv, sameCycle_inv, sameCycle_insertEven_iff, sameCycle_inv]

end
end GenusCycleInsertion


namespace GenusFaceCount

open Equiv Equiv.Perm

variable {α β : Type*}

abbrev Cycles (p : Equiv.Perm α) := Quotient (Equiv.Perm.SameCycle.setoid p)

/-- An equivalence commuting with the forward steps identifies the cycle quotients. -/
def cyclesEquivOfSemiconj (p : Equiv.Perm α) (q : Equiv.Perm β) (e : α ≃ β)
    (h : ∀ a, e (p a) = q (e a)) : Cycles p ≃ Cycles q := by
  have hc : e.permCongr p = q := by
    ext b
    obtain ⟨a, rfl⟩ := e.surjective b
    simpa using h a
  have hz (n : ℤ) (a : α) : e ((p ^ n) a) = (q ^ n) (e a) := by
    have hn : e.permCongr (p ^ n) = q ^ n := by
      change e.permCongrHom (p ^ n) = q ^ n
      rw [map_zpow]
      change (e.permCongr p) ^ n = _
      rw [hc]
    simpa using Equiv.congr_fun hn (e a)
  apply Quotient.congr e
  intro a b
  change p.SameCycle a b ↔ q.SameCycle (e a) (e b)
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, (hz n a).symm.trans (congrArg e hn)⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, e.injective ((hz n a).trans hn)⟩

theorem card_cycles_of_semiconj (p : Equiv.Perm α) (q : Equiv.Perm β) (e : α ≃ β)
    (h : ∀ a, e (p a) = q (e a)) : Nat.card (Cycles p) = Nat.card (Cycles q) :=
  Nat.card_congr (cyclesEquivOfSemiconj p q e h)

theorem sumCongr_zpow (p : Equiv.Perm α) (q : Equiv.Perm β) (k : ℤ) :
    Equiv.sumCongr p q ^ k = Equiv.sumCongr (p ^ k) (q ^ k) := by
  have hpq : ((p,q) ^ k) = (p ^ k, q ^ k) := Prod.ext
    (map_zpow (MonoidHom.fst (Equiv.Perm α) (Equiv.Perm β)) (p,q) k)
    (map_zpow (MonoidHom.snd (Equiv.Perm α) (Equiv.Perm β)) (p,q) k)
  simpa only [hpq, sumCongrHom_apply] using (map_zpow (sumCongrHom α β) (p,q) k).symm

theorem sameCycle_sum_left (p : Equiv.Perm α) (q : Equiv.Perm β) (a b : α) :
    SameCycle (Equiv.sumCongr p q) (.inl a) (.inl b) ↔ p.SameCycle a b := by
  simp [SameCycle, sumCongr_zpow]

theorem sameCycle_sum_right (p : Equiv.Perm α) (q : Equiv.Perm β) (a b : β) :
    SameCycle (Equiv.sumCongr p q) (.inr a) (.inr b) ↔ q.SameCycle a b := by
  simp [SameCycle, sumCongr_zpow]

theorem not_sameCycle_sum_mixed (p : Equiv.Perm α) (q : Equiv.Perm β) (a : α) (b : β) :
    ¬ SameCycle (Equiv.sumCongr p q) (.inl a) (.inr b) := by
  simp [SameCycle, sumCongr_zpow]

/-- For a permutation preserving the summands, the cycle quotient is their disjoint union. -/
def cyclesSumEquiv (p : Equiv.Perm α) (q : Equiv.Perm β) :
    Cycles (Equiv.sumCongr p q) ≃ (Cycles p ⊕ Cycles q) where
  toFun := Quotient.lift
    (fun a => a.elim (fun x => .inl (Quotient.mk'' x)) (fun y => .inr (Quotient.mk'' y)))
    (by
      intro a b h
      cases a with
      | inl a =>
        cases b with
        | inl b => exact congrArg Sum.inl (Quotient.sound ((sameCycle_sum_left p q a b).1 h))
        | inr b => exact (not_sameCycle_sum_mixed p q a b h).elim
      | inr a =>
        cases b with
        | inl b => exact (not_sameCycle_sum_mixed p q b a h.symm).elim
        | inr b => exact congrArg Sum.inr (Quotient.sound ((sameCycle_sum_right p q a b).1 h)))
  invFun := Sum.elim
    (Quotient.map Sum.inl (fun a b h => (sameCycle_sum_left p q a b).2 h))
    (Quotient.map Sum.inr (fun a b h => (sameCycle_sum_right p q a b).2 h))
  left_inv := by
    intro a
    induction a using Quotient.inductionOn with
    | _ a => cases a <;> rfl
  right_inv := by
    rintro (a | b)
    · induction a using Quotient.inductionOn with | _ a => rfl
    · induction b using Quotient.inductionOn with | _ b => rfl

/-- A permutation acting as the identity on the first factor. -/
def prodRightHom (α β : Type*) : Equiv.Perm β →* Equiv.Perm (α × β) where
  toFun f := Equiv.prodCongr (Equiv.refl α) f
  map_one' := rfl
  map_mul' _ _ := rfl

def rectangleRotate : Equiv.Perm (Fin 6 × Fin 4) := prodRightHom _ _ (finRotate 4)

@[simp] theorem rectangleRotate_apply (x : Fin 6 × Fin 4) :
    rectangleRotate x = (x.1, finRotate 4 x.2) := rfl

theorem sameCycle_rectangle_iff (a b : Fin 6 × Fin 4) :
    rectangleRotate.SameCycle a b ↔ a.1 = b.1 := by
  have hz (k : ℤ) : (rectangleRotate ^ k) a = (a.1, (finRotate 4 ^ k) a.2) := by
    change ((prodRightHom _ _ (finRotate 4)) ^ k) a = _
    rw [← map_zpow]
    rfl
  constructor
  · rintro ⟨k, hk⟩
    have hfirst := congrArg (fun x : Fin 6 × Fin 4 => x.1) ((hz k).symm.trans hk)
    exact hfirst
  · intro hab
    have moved (k : Fin 4) : finRotate 4 k ≠ k := by decide +revert
    have hc : (finRotate 4).SameCycle a.2 b.2 :=
      ((isCycle_iff_sameCycle (moved a.2)).1 (isCycle_finRotate_of_le (by decide : 2 ≤ 4))).2 (moved b.2)
    obtain ⟨k, hk⟩ := hc
    exact ⟨k, (hz k).trans (Prod.ext hab hk)⟩

/-- Each rectangle is one four-cycle. -/
def rectangleCyclesEquiv : Cycles rectangleRotate ≃ Fin 6 where
  toFun := Quotient.lift Prod.fst (fun a b h => (sameCycle_rectangle_iff a b).1 h)
  invFun j := Quotient.mk'' (j, 0)
  left_inv := by
    intro c
    induction c using Quotient.inductionOn with
    | _ c => exact Quotient.sound ((sameCycle_rectangle_iff (c.1, 0) c).2 rfl)
  right_inv _ := rfl

theorem card_cycles_sum_rectangle [Finite α] (p : Equiv.Perm α) :
    Nat.card (Cycles (Equiv.sumCongr p rectangleRotate)) = Nat.card (Cycles p) + 6 := by
  rw [Nat.card_congr (cyclesSumEquiv p rectangleRotate), Nat.card_sum,
    Nat.card_congr rectangleCyclesEquiv, Nat.card_fin]

end GenusFaceCount


namespace MultipartiteGenus.Upper

open OMA.S_mo_157894 Equiv Equiv.Perm

def goodRotation {m : ℕ} (rot : Perm (Dart m)) : Prop :=
  ∀ d e, rot.SameCycle d e ↔ d.val.1 = e.val.1

theorem source_eq {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot) (d : Dart m) :
    (rot d).val.1 = d.val.1 :=
  (h _ _).mp (sameCycle_apply_left.mpr (SameCycle.refl _ _))

def leftDart {m : ℕ} (x : Fin m) (v : Fin 6) : Dart m :=
  ⟨(.inl x, .inr v), by simp [part, Nat.add_comm 1]⟩

def rightDart {m : ℕ} (v : Fin 6) (x : Fin m) : Dart m :=
  reverse m (leftDart x v)

def leftNeighbors {m : ℕ} (x : Fin m) : Fin 6 ≃ {d : Dart m // d.val.1 = .inl x} where
  toFun v := ⟨leftDart x v, rfl⟩
  invFun d := by
    rcases d with ⟨⟨⟨a,b⟩,h⟩,ha⟩
    change a = Sum.inl x at ha
    subst a
    cases b with
    | inl j => exact (h rfl).elim
    | inr v => exact v
  left_inv _ := rfl
  right_inv d := by
    rcases d with ⟨⟨⟨a,b⟩,h⟩,ha⟩
    change a = Sum.inl x at ha
    subst a
    cases b with
    | inl j => exact (h rfl).elim
    | inr v => rfl

def leftRestriction {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot) (x : Fin m) :
    Perm {d : Dart m // d.val.1 = .inl x} :=
  rot.subtypePerm (fun d => by rw [source_eq h d])

def star {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot) (x : Fin m) : Perm (Fin 6) :=
  (leftNeighbors x).symm.permCongr (leftRestriction h x)

theorem rotate_left {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot) (x : Fin m) (v : Fin 6) :
    rot (leftDart x v) = leftDart x (star h x v) := by
  have hv := (leftNeighbors x).apply_symm_apply (leftRestriction h x (leftNeighbors x v))
  exact (congrArg Subtype.val hv).symm

theorem rotate_left_inv {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot)
    (x : Fin m) (v : Fin 6) : rot.symm (leftDart x v) = leftDart x ((star h x).symm v) := by
  apply rot.injective
  rw [rot.apply_symm_apply, rotate_left h, (star h x).apply_symm_apply]

theorem conjugate_zpow {α β : Type*} (e : α ≃ β) (p : Perm α) (n : ℤ) (a : α) :
    ((e.permCongr p) ^ n) (e a) = e ((p ^ n) a) := by
  change (e.permCongrHom p ^ n) (e a) = _
  rw [← map_zpow (Equiv.permCongrHom e)]
  simp [Equiv.permCongrHom]

theorem conjugate_sameCycle {α β : Type*} (e : α ≃ β) (p : Perm α) (a b : α) :
    (e.permCongr p).SameCycle (e a) (e b) ↔ p.SameCycle a b := by
  simp only [SameCycle, conjugate_zpow, e.injective.eq_iff]

theorem star_transitive {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot)
    (x : Fin m) (a b : Fin 6) : (star h x).SameCycle a b := by
  let e := (leftNeighbors x).symm
  let ra := leftNeighbors x a
  let rb := leftNeighbors x b
  have hr : (leftRestriction h x).SameCycle ra rb := by
    obtain ⟨k, hk⟩ := (h (leftDart x a) (leftDart x b)).mpr rfl
    refine ⟨k, Subtype.ext ?_⟩
    unfold leftRestriction
    rw [subtypePerm_zpow]
    exact hk
  have h' := (conjugate_sameCycle e (leftRestriction h x) ra rb).mpr hr
  simpa [e, ra, rb, star] using h'

theorem star_no_fixed {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot)
    (x : Fin m) (a : Fin 6) : star h x a ≠ a := by
  intro ha
  let b : Fin 6 := finRotate 6 a
  have hb := (star_transitive h x a b).eq_of_left ha
  exact (show ∀ j : Fin 6, finRotate 6 j ≠ j by decide) a hb.symm

theorem star_cycleOn {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot) (x : Fin m) :
    (star h x).IsCycleOn (Finset.univ : Finset (Fin 6)) := by
  have hc := (isCycle_iff_sameCycle (star_no_fixed h x 0)).mpr
    (fun {a} => ⟨fun _ => star_no_fixed h x a, fun _ => star_transitive h x 0 a⟩)
  simpa [star_no_fixed h x] using hc.isCycleOn

noncomputable def starOrder {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot)
    (x : Fin m) : Fin 6 ≃ Fin 6 := by
  let g (k : Fin 6) := (star h x ^ k.val) (0 : Fin 6)
  have hx := star_cycleOn h x
  have hzero : (0 : Fin 6) ∈ (Finset.univ : Finset (Fin 6)) := Finset.mem_univ _
  refine Equiv.ofBijective g ⟨?_, ?_⟩
  · intro i j hij
    have hc := (hx.pow_apply_eq_pow_apply hzero).mp hij
    change i.val % Fintype.card (Fin 6) = j.val % Fintype.card (Fin 6) at hc
    simpa only [Fintype.card_fin, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt,
      Fin.val_inj] using hc
  · intro a
    have ha : a ∈ (Finset.univ : Finset (Fin 6)) := Finset.mem_univ _
    obtain ⟨k, hk, hka⟩ := hx.exists_pow_eq hzero ha
    exact ⟨⟨k, by simpa using hk⟩, hka⟩

theorem starOrder_step {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot)
    (x : Fin m) (k : Fin 6) : star h x (starOrder h x k) = starOrder h x (finRotate 6 k) := by
  change star h x ((star h x ^ k.val) 0) = (star h x ^ (finRotate 6 k).val) 0
  rw [← mul_apply, ← pow_succ', finRotate_apply]
  have hr : (k + 1 : Fin 6).val = (k.val + 1) % 6 := rfl
  rw [hr]
  symm
  apply ((star_cycleOn h x).pow_apply_eq_pow_apply (Finset.mem_univ (0 : Fin 6))).mpr
  simp [Nat.ModEq]

noncomputable def side {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot)
    (x : Fin m) (v : Fin 6) : Bool := decide (((starOrder h x).symm v).val % 2 = 0)

theorem side_flip {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot)
    (x : Fin m) (v : Fin 6) : side h x (star h x v) = !side h x v := by
  obtain ⟨j, rfl⟩ := (starOrder h x).surjective v
  rw [starOrder_step]
  simp only [side, Equiv.symm_apply_apply]
  exact (show ∀ j : Fin 6, decide ((finRotate 6 j).val % 2 = 0) = !(decide (j.val % 2 = 0)) by decide) j

abbrev SourceFiber {α ι : Type*} (src : α → ι) (i : ι) := {a : α // src a = i}

def assembleRotation {α ι : Type*} (src : α → ι) (p : ∀ i, Perm (SourceFiber src i)) : Perm α :=
  (Equiv.sigmaFiberEquiv src).permCongr (Equiv.sigmaCongrRight p)

theorem assembleRotation_apply {α ι : Type*} (src : α → ι)
    (p : ∀ i, Perm (SourceFiber src i)) (a : α) :
    assembleRotation src p a = (p (src a) ⟨a, rfl⟩).val := rfl

theorem assembleRotation_on {α ι : Type*} (src : α → ι)
    (p : ∀ i, Perm (SourceFiber src i)) (i : ι) (a : SourceFiber src i) :
    assembleRotation src p a.val = (p i a).val := by
  obtain ⟨a, rfl⟩ := a
  rfl

theorem assembleRotation_good {α ι : Type*} [Finite α] (src : α → ι)
    (p : ∀ i, Perm (SourceFiber src i)) (h : ∀ i a b, (p i).SameCycle a b)
    (a b : α) : (assembleRotation src p).SameCycle a b ↔ src a = src b := by
  constructor
  · intro hc
    have hs (d : α) : (1 : Perm ι).SameCycle (src d) (src (assembleRotation src p d)) :=
      sameCycle_one.mpr (p (src d) ⟨d,rfl⟩).property.symm
    simpa only [sameCycle_one] using GenusCycleInsertion.map_sameCycle_of_step src hs hc
  · intro hab
    refine GenusCycleInsertion.map_sameCycle_of_step Subtype.val (fun z => ?_)
      (h (src b) ⟨a,hab⟩ ⟨b,rfl⟩)
    rw [← assembleRotation_on src p (src b) z, sameCycle_apply_right]

abbrev VertexLabel (m : ℕ) := (Fin m ⊕ Fin 2) ⊕ Fin 6

def vertexLabel (m : ℕ) : Vertex (m+2) ≃ VertexLabel m :=
  Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)

def oldLabel {m : ℕ} (v : Vertex m) : VertexLabel m := Sum.map Sum.inl id v

def extraLabel {m : ℕ} (i : Fin 2) : VertexLabel m := .inl (.inr i)

def oldVertex {m : ℕ} (v : Vertex m) : Vertex (m+2) := (vertexLabel m).symm (oldLabel v)

def extraVertex (m : ℕ) (i : Fin 2) : Fin (m+2) := finSumFinEquiv (.inr i)

@[simp] theorem vertexLabel_old {m : ℕ} (v : Vertex m) : vertexLabel m (oldVertex v) = oldLabel v :=
  (vertexLabel m).apply_symm_apply _

@[simp] theorem vertexLabel_left {m : ℕ} (i : Fin m ⊕ Fin 2) :
    vertexLabel m (.inl (finSumFinEquiv i)) = .inl i := by
  change Sum.inl (finSumFinEquiv.symm (finSumFinEquiv i)) = Sum.inl i
  rw [Equiv.symm_apply_apply]

theorem oldLabel_injective (m : ℕ) : Function.Injective (@oldLabel m) := by
  intro a b h
  cases a <;> cases b <;> simp_all [oldLabel]

theorem oldVertex_injective (m : ℕ) : Function.Injective (@oldVertex m) :=
  (vertexLabel m).symm.injective.comp (oldLabel_injective m)

@[simp] theorem oldVertex_part {m : ℕ} (v : Vertex m) : part (oldVertex v) = part v := by
  cases v <;> rfl

def oldDart {m : ℕ} (d : Dart m) : Dart (m+2) :=
  ⟨(oldVertex d.val.1, oldVertex d.val.2), by simpa using d.property⟩

theorem oldDart_injective (m : ℕ) : Function.Injective (@oldDart m) := by
  intro a b h
  apply Subtype.ext
  exact Prod.ext (oldVertex_injective m (congrArg (fun d : Dart (m+2) => d.val.1) h))
    (oldVertex_injective m (congrArg (fun d : Dart (m+2) => d.val.2) h))

def extraOutgoing (m : ℕ) (i : Fin 2) (v : Fin 6) : Dart (m+2) := leftDart (extraVertex m i) v

def extraIncoming (m : ℕ) (v : Fin 6) (i : Fin 2) : Dart (m+2) := rightDart v (extraVertex m i)

def sourceCode {m : ℕ} (d : Dart (m+2)) : VertexLabel m := vertexLabel m d.val.1

abbrev NewNeighbors {m : ℕ} (v : VertexLabel m) := SourceFiber (@sourceCode m) v

abbrev OldNeighbors {m : ℕ} (v : Vertex m) := SourceFiber (fun d : Dart m => d.val.1) v

def oldAt {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot) (v : Vertex m) :
    Perm (OldNeighbors v) := rot.subtypePerm (fun d => by
      change (rot d).val.1 = v ↔ d.val.1 = v
      rw [source_eq h d])

theorem oldAt_transitive {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot) (v : Vertex m)
    (a b : OldNeighbors v) : (oldAt h v).SameCycle a b := by
  obtain ⟨k,hk⟩ := (h a.val b.val).mpr (a.property.trans b.property.symm)
  refine ⟨k, Subtype.ext ?_⟩
  unfold oldAt
  rw [subtypePerm_zpow]
  exact hk

def leftSlots {m : ℕ} (i : Fin m ⊕ Fin 2) : Fin 6 ≃ NewNeighbors (.inl i) :=
  (leftNeighbors (finSumFinEquiv i)).trans
    (Equiv.subtypeEquivProp (by
      funext d
      apply propext
      change d.val.1 = .inl (finSumFinEquiv i) ↔ vertexLabel m d.val.1 = .inl i
      rw [← vertexLabel_left i, (vertexLabel m).injective.eq_iff]))

def rightSlotMap {m : ℕ} (v : Fin 6) : (OldNeighbors (m := m) (.inr v) ⊕ Fin 2) →
    NewNeighbors (m := m) (.inr v)
  | .inl d => ⟨oldDart d.val, by
      change vertexLabel m (oldVertex d.val.val.1) = _
      have hh : d.val.val.1 = Sum.inr v := d.property
      rw [vertexLabel_old, hh]; rfl⟩
  | .inr i => ⟨extraIncoming m v i, rfl⟩

theorem rightSlotMap_injective {m : ℕ} (v : Fin 6) : Function.Injective (@rightSlotMap m v) := by
  intro a b h
  have h₀ := congrArg Subtype.val h
  cases a with
  | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Subtype.ext (oldDart_injective m h₀))
      | inr b =>
          have ht := congrArg (fun d : Dart (m+2) => vertexLabel m d.val.2) h₀
          change vertexLabel m (oldVertex a.val.val.2) = vertexLabel m (.inl (extraVertex m b)) at ht
          rw [vertexLabel_old] at ht
          change oldLabel a.val.val.2 = vertexLabel m (.inl (finSumFinEquiv (.inr b))) at ht
          rw [vertexLabel_left] at ht
          cases hs : a.val.val.2 <;> simp [hs, oldLabel] at ht
  | inr a =>
      cases b with
      | inl b =>
          have ht := congrArg (fun d : Dart (m+2) => vertexLabel m d.val.2) h₀.symm
          change vertexLabel m (oldVertex b.val.val.2) = vertexLabel m (.inl (extraVertex m a)) at ht
          rw [vertexLabel_old] at ht
          change oldLabel b.val.val.2 = vertexLabel m (.inl (finSumFinEquiv (.inr a))) at ht
          rw [vertexLabel_left] at ht
          cases hs : b.val.val.2 <;> simp [hs, oldLabel] at ht
      | inr b =>
          have he := congrArg (fun d : Dart (m+2) => d.val.2) h₀
          change Sum.inl (extraVertex m a) = Sum.inl (extraVertex m b) at he
          exact congrArg Sum.inr (Sum.inr.inj (finSumFinEquiv.injective (Sum.inl.inj he)))

theorem rightSlotMap_surjective {m : ℕ} (v : Fin 6) : Function.Surjective (@rightSlotMap m v) := by
  intro b
  have hsrc : b.val.val.1 = Sum.inr v := (vertexLabel m).injective b.property
  cases ht : vertexLabel m b.val.val.2 with
  | inl i =>
    cases i with
    | inl i =>
      refine ⟨.inl ⟨rightDart v i, rfl⟩, Subtype.ext (Subtype.ext (Prod.ext hsrc.symm ?_))⟩
      apply (vertexLabel m).injective
      change vertexLabel m (oldVertex (.inl i)) = vertexLabel m b.val.val.2
      rw [vertexLabel_old, ht]
      rfl
    | inr i =>
      refine ⟨.inr i, Subtype.ext (Subtype.ext (Prod.ext hsrc.symm ?_))⟩
      apply (vertexLabel m).injective
      change vertexLabel m (.inl (finSumFinEquiv (.inr i))) = vertexLabel m b.val.val.2
      rw [vertexLabel_left, ht]
  | inr w =>
    have ht' : b.val.val.2 = Sum.inr w := (vertexLabel m).injective ht
    have hadj := b.val.property
    rw [hsrc, ht'] at hadj
    let d : Dart m := ⟨(.inr v,.inr w), hadj⟩
    exact ⟨.inl ⟨d,rfl⟩, Subtype.ext (Subtype.ext (Prod.ext hsrc.symm ht'.symm))⟩

noncomputable def rightSlots {m : ℕ} (v : Fin 6) : (OldNeighbors (m := m) (.inr v) ⊕ Fin 2) ≃
    NewNeighbors (m := m) (.inr v) :=
  Equiv.ofBijective (rightSlotMap v) ⟨rightSlotMap_injective v, rightSlotMap_surjective v⟩

def rightBase {m : ℕ} (x : Fin m) (v : Fin 6) : OldNeighbors (m := m) (.inr v) :=
  ⟨rightDart v x, rfl⟩

noncomputable def rightOrder {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot) (x : Fin m)
    (v : Fin 6) : Perm (OldNeighbors (m := m) (.inr v) ⊕ Fin 2) := by
  classical
  exact if side h x v then GenusCycleInsertion.insertEven (oldAt h (.inr v)) (rightBase x v)
    else GenusCycleInsertion.insertOdd (oldAt h (.inr v)) (rightBase x v)

def extraOrder {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot) (x : Fin m)
    (i : Fin 2) : Perm (Fin 6) := if i = 0 then (star h x).symm else star h x

noncomputable def newOrders {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot) (x : Fin m) :
    ∀ v : VertexLabel m, Perm (NewNeighbors v)
  | .inl (.inl i) => (leftSlots (.inl i)).permCongr (star h i)
  | .inl (.inr i) => (leftSlots (.inr i)).permCongr (extraOrder h x i)
  | .inr v => (rightSlots v).permCongr (rightOrder h x v)

noncomputable def extendedRotation {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot) (x : Fin m) :
    Perm (Dart (m+2)) := assembleRotation sourceCode (newOrders h x)

theorem extendedRotation_good {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot) (x : Fin m) :
    goodRotation (extendedRotation h x) := by
  have horders : ∀ v a b, (newOrders h x v).SameCycle a b := by
    intro v
    rcases v with (i | i) | v
    · intro a b
      obtain ⟨u,rfl⟩ := (leftSlots (.inl i)).surjective a
      obtain ⟨w,rfl⟩ := (leftSlots (.inl i)).surjective b
      exact (conjugate_sameCycle _ _ _ _).mpr (star_transitive h i u w)
    · intro a b
      obtain ⟨u,rfl⟩ := (leftSlots (.inr i)).surjective a
      obtain ⟨w,rfl⟩ := (leftSlots (.inr i)).surjective b
      apply (conjugate_sameCycle _ _ _ _).mpr
      unfold extraOrder
      split
      · exact (star_transitive h x u w).inv
      · exact star_transitive h x u w
    · intro a b
      obtain ⟨u,rfl⟩ := (rightSlots v).surjective a
      obtain ⟨w,rfl⟩ := (rightSlots v).surjective b
      apply (conjugate_sameCycle _ _ _ _).mpr
      unfold rightOrder
      split
      · apply (GenusCycleInsertion.sameCycle_insertEven_iff _ _ _ _).mpr
        exact oldAt_transitive h _ _ _
      · apply (GenusCycleInsertion.sameCycle_insertOdd_iff _ _ _ _).mpr
        exact oldAt_transitive h _ _ _
  intro a b
  exact (assembleRotation_good sourceCode (newOrders h x) horders a b).trans
    (vertexLabel m).injective.eq_iff

theorem extendedRotation_left {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot) (x : Fin m)
    (i : Fin m ⊕ Fin 2) (v : Fin 6) :
    extendedRotation h x (leftDart (finSumFinEquiv i) v) =
      leftDart (finSumFinEquiv i) (i.elim (fun j => star h j v) (fun j => extraOrder h x j v)) := by
  cases i with
  | inl i =>
    have hm := assembleRotation_on sourceCode (newOrders h x) (.inl (.inl i)) (leftSlots (.inl i) v)
    change _ = ((leftSlots (.inl i)).permCongr (star h i) (leftSlots (.inl i) v)).val at hm
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply] at hm
    exact hm
  | inr i =>
    have hm := assembleRotation_on sourceCode (newOrders h x) (.inl (.inr i)) (leftSlots (.inr i) v)
    change _ = ((leftSlots (.inr i)).permCongr (extraOrder h x i) (leftSlots (.inr i) v)).val at hm
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply] at hm
    exact hm

theorem extendedRotation_right {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot) (x : Fin m)
    (v : Fin 6) (a : OldNeighbors (m := m) (.inr v) ⊕ Fin 2) :
    extendedRotation h x (rightSlotMap v a).val = (rightSlotMap v (rightOrder h x v a)).val := by
  have hm := assembleRotation_on sourceCode (newOrders h x) (.inr v) (rightSlots v a)
  change _ = ((rightSlots v).permCongr (rightOrder h x v) (rightSlots v a)).val at hm
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply] at hm
  exact hm

def startSlot {α : Type*} [DecidableEq α] (b : Bool) (base a : α) : α ⊕ Fin 2 :=
  if b || decide (a ≠ base) then .inl a else .inr 1

def endSlot {α : Type*} [DecidableEq α] (b : Bool) (base a : α) : α ⊕ Fin 2 :=
  startSlot (!b) base a

theorem rightOrder_cross {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot) (x : Fin m)
    (v : Fin 6) (a : OldNeighbors (m := m) (.inr v)) :
    rightOrder h x v (endSlot (side h x v) (rightBase x v) a) =
    startSlot (side h x v) (rightBase x v) (oldAt h (.inr v) a) := by
  classical
  cases hv : side h x v
  · by_cases ha : oldAt h (.inr v) a = rightBase x v
    · simp [rightOrder, endSlot, startSlot, hv, ha, GenusCycleInsertion.insertOdd_apply_old_eq]
    · simp [rightOrder, endSlot, startSlot, hv, ha, GenusCycleInsertion.insertOdd_apply_old_ne]
  · by_cases ha : a = rightBase x v
    · simp [rightOrder, endSlot, startSlot, hv, ha]
    · simp [rightOrder, endSlot, startSlot, hv, ha, GenusCycleInsertion.insertEven_apply_old_ne]

theorem rightOrder_start {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot) (x : Fin m)
    (v : Fin 6) : rightOrder h x v (startSlot (side h x v) (rightBase x v) (rightBase x v)) = .inr 0 := by
  classical
  cases hv : side h x v <;> simp [rightOrder, startSlot, hv]

theorem rightOrder_middle {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot) (x : Fin m)
    (v : Fin 6) : rightOrder h x v (.inr 0) = endSlot (side h x v) (rightBase x v) (rightBase x v) := by
  classical
  cases hv : side h x v <;> simp [rightOrder, endSlot, startSlot, hv]

def startClone {m : ℕ} (b : Bool) (x : Fin m) : Fin m ⊕ Fin 2 :=
  if b then .inl x else .inr 1

def endClone {m : ℕ} (b : Bool) (x : Fin m) : Fin m ⊕ Fin 2 := startClone (!b) x

theorem startClone_other {m : ℕ} (t : Bool) (x : Fin m) :
    startClone t x ≠ endClone t x := by cases t <;> simp [startClone, endClone]

theorem extraOrder_start {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot) (x : Fin m)
    (b : Bool) (v : Fin 6) : (startClone b x).elim (fun j => star h j v)
      (fun j => extraOrder h x j v) = star h x v := by
  cases b <;> simp [startClone, extraOrder]

theorem side_flip_inv {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot) (x : Fin m)
    (v : Fin 6) : side h x ((star h x).symm v) = !side h x v := by
  have hv := side_flip h x ((star h x).symm v)
  rw [Equiv.apply_symm_apply] at hv
  rw [hv, Bool.not_not]

theorem rightSlot_rightDart {m : ℕ} (b : Bool) (x : Fin m) (v : Fin 6) :
    (rightSlotMap v (startSlot b (rightBase x v) (rightBase x v))).val =
      rightDart v (finSumFinEquiv (startClone b x)) := by
  cases b <;> simp [startSlot, startClone] <;> rfl

def dartRight {m : ℕ} (a b : Fin 6) (h : part (.inr a : Vertex m) ≠ part (.inr b : Vertex m)) : Dart m :=
  ⟨(.inr a,.inr b), h⟩

def faceLift {m : ℕ} (b : Fin 6 → Bool) (x : Fin m) : Dart m → Dart (m+2)
  | ⟨(.inl i,.inr v), _⟩ =>
      leftDart (finSumFinEquiv (if i = x then endClone (b v) x else .inl i)) v
  | ⟨(.inr v,.inl i), _⟩ =>
      rightDart v (finSumFinEquiv (if i = x then startClone (b v) x else .inl i))
  | d@⟨(.inr _, .inr _), _⟩ => oldDart d
  | ⟨(.inl _, .inl _), h⟩ => (h rfl).elim

def facePerm {m : ℕ} (r : Perm (Dart m)) : Perm (Dart m) := (reverse m).trans r

theorem faceLift_right {m : ℕ} (b : Fin 6 → Bool) (x : Fin m) (v : Fin 6)
    (a : OldNeighbors (m := m) (.inr v)) : faceLift b x a.val =
      (rightSlotMap v (startSlot (b v) (rightBase x v) a)).val := by
  rcases a with ⟨⟨⟨u,w⟩,e⟩,hu⟩
  change u = Sum.inr v at hu
  subst u
  cases w with
  | inl i =>
    by_cases hi : i = x
    · subst i
      change rightDart v (finSumFinEquiv (if x = x then startClone (b v) x else .inl x)) = _
      rw [if_pos rfl]
      exact (rightSlot_rightDart (b v) x v).symm
    · have hne : (⟨rightDart v i,rfl⟩ : OldNeighbors (.inr v)) ≠ rightBase x v := by
        intro heq
        exact hi (Sum.inl.inj (congrArg (fun z : OldNeighbors (.inr v) => z.val.val.2) heq))
      change rightDart v (finSumFinEquiv (if i = x then startClone (b v) x else .inl i)) =
        (rightSlotMap v (startSlot (b v) (rightBase x v) ⟨rightDart v i,rfl⟩)).val
      rw [if_neg hi]
      cases b v <;> simp [startSlot, hne] <;> rfl
  | inr w =>
    let d := dartRight v w e
    have hne : (⟨d,rfl⟩ : OldNeighbors (.inr v)) ≠ rightBase x v := by
      intro heq
      exact Sum.inr_ne_inl (congrArg (fun z : OldNeighbors (.inr v) => z.val.val.2) heq)
    change oldDart d = (rightSlotMap v (startSlot (b v) (rightBase x v) ⟨d,rfl⟩)).val
    cases b v <;> simp [startSlot, hne] <;> rfl

theorem faceLift_reverse {m : ℕ} (b : Fin 6 → Bool) (x : Fin m) (d : Dart m) :
    reverse (m+2) (faceLift b x d) = faceLift (fun v => !b v) x (reverse m d) := by
  rcases d with ⟨⟨u | u,v | v⟩,hadj⟩
  · exact (hadj rfl).elim
  · rfl
  · change leftDart (finSumFinEquiv (if v = x then startClone (b u) x else Sum.inl v)) u =
      leftDart (finSumFinEquiv (if v = x then endClone (!b u) x else Sum.inl v)) u
    simp [endClone]
  · rfl

theorem faceLift_step {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot) (x : Fin m)
    (d : Dart m) : facePerm (extendedRotation h x) (faceLift (side h x) x d) =
      faceLift (side h x) x (facePerm rot d) := by
  classical
  cases ht : d.val.2 with
  | inr v =>
    let a : OldNeighbors (m := m) (.inr v) := ⟨reverse m d, ht⟩
    change extendedRotation h x (reverse (m+2) (faceLift (side h x) x d)) = _
    rw [faceLift_reverse, faceLift_right (fun v => !side h x v) x v a]
    change extendedRotation h x (rightSlotMap v (endSlot (side h x v) (rightBase x v) a)).val = _
    rw [extendedRotation_right, rightOrder_cross, ← faceLift_right]
    rfl
  | inl i =>
    obtain ⟨v,hv⟩ : ∃ v : Fin 6, d.val.1 = Sum.inr v := by
      cases hs : d.val.1 with
      | inl j => exact (d.property (by rw [hs, ht]; rfl)).elim
      | inr v => exact ⟨v, rfl⟩
    have hd : d = rightDart v i := Subtype.ext (Prod.ext hv ht)
    subst d
    change extendedRotation h x
      (leftDart (finSumFinEquiv (if i = x then startClone (side h x v) x else Sum.inl i)) v) =
      faceLift (side h x) x (rot (leftDart i v))
    rw [extendedRotation_left, rotate_left h]
    change leftDart (finSumFinEquiv (if i = x then startClone (side h x v) x else Sum.inl i)) _ =
      leftDart (finSumFinEquiv (if i = x then endClone (side h x (star h i v)) x else Sum.inl i)) _
    by_cases hi : i = x
    · subst i
      rw [if_pos rfl, if_pos rfl, extraOrder_start, side_flip]
      simp [endClone]
    · rw [if_neg hi, if_neg hi]
      rfl

noncomputable def rectangleDart {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot) (x : Fin m)
    (v : Fin 6) : Fin 4 → Dart (m+2) :=
  ![leftDart (finSumFinEquiv (startClone (side h x v) x)) v,
    extraIncoming m v 0,
    extraOutgoing m 0 ((star h x).symm v),
    rightDart ((star h x).symm v) (finSumFinEquiv (startClone (side h x v) x))]

theorem rectangleDart_step {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot) (x : Fin m)
    (v : Fin 6) (k : Fin 4) : facePerm (extendedRotation h x) (rectangleDart h x v k) =
      rectangleDart h x v (finRotate 4 k) := by
  fin_cases k
  · change extendedRotation h x (rightDart v (finSumFinEquiv (startClone (side h x v) x))) =
      extraIncoming m v 0
    rw [← rightSlot_rightDart, extendedRotation_right, rightOrder_start]
    rfl
  · change extendedRotation h x (leftDart (finSumFinEquiv (.inr (0 : Fin 2))) v) =
      extraOutgoing m 0 ((star h x).symm v)
    rw [extendedRotation_left]
    rfl
  · change extendedRotation h x (extraIncoming m ((star h x).symm v) 0) =
      rightDart ((star h x).symm v) (finSumFinEquiv (startClone (side h x v) x))
    change extendedRotation h x (rightSlotMap ((star h x).symm v) (.inr 0)).val = _
    rw [extendedRotation_right, rightOrder_middle]
    unfold endSlot
    rw [rightSlot_rightDart, side_flip_inv, Bool.not_not]
  · change extendedRotation h x
      (leftDart (finSumFinEquiv (startClone (side h x v) x)) ((star h x).symm v)) =
      leftDart (finSumFinEquiv (startClone (side h x v) x)) v
    rw [extendedRotation_left, extraOrder_start, Equiv.apply_symm_apply]

def collapseVertex {m : ℕ} (x : Fin m) (v : Vertex (m+2)) : Vertex m :=
  match vertexLabel m v with
  | .inl (.inl i) => .inl i
  | .inl (.inr _) => .inl x
  | .inr j => .inr j

theorem collapseVertex_part {m : ℕ} (x : Fin m) (v : Vertex (m+2)) : part (collapseVertex x v) = part v := by
  rcases v with a | b
  · unfold collapseVertex vertexLabel
    change part (match Sum.inl (finSumFinEquiv.symm a) with
      | Sum.inl (Sum.inl i) => Sum.inl i | Sum.inl (Sum.inr _) => Sum.inl x | Sum.inr j => Sum.inr j) = 0
    cases finSumFinEquiv.symm a <;> rfl
  · rfl

def collapseDart {m : ℕ} (x : Fin m) (d : Dart (m+2)) : Dart m :=
  ⟨(collapseVertex x d.val.1, collapseVertex x d.val.2), by
    rw [collapseVertex_part, collapseVertex_part]; exact d.property⟩

@[simp] theorem collapseVertex_left {m : ℕ} (x : Fin m) (j : Fin m ⊕ Fin 2) :
    collapseVertex x (.inl (finSumFinEquiv j)) = Sum.inl (j.elim id fun _ => x) := by
  unfold collapseVertex
  rw [vertexLabel_left]
  cases j <;> rfl

@[simp] theorem collapseVertex_right {m : ℕ} (x : Fin m) (v : Fin 6) :
    collapseVertex x (.inr v) = .inr v := rfl

@[simp] theorem collapseVertex_castAdd {m : ℕ} (x i : Fin m) :
    collapseVertex x (.inl (Fin.castAdd 2 i)) = .inl i :=
  collapseVertex_left x (.inl i)

@[simp] theorem collapseVertex_natAdd {m : ℕ} (x : Fin m) (i : Fin 2) :
    collapseVertex x (.inl (Fin.natAdd m i)) = .inl x :=
  collapseVertex_left x (.inr i)

theorem collapseVertex_old {m : ℕ} (x : Fin m) (v : Vertex m) : collapseVertex x (oldVertex v) = v := by
  unfold collapseVertex
  rw [vertexLabel_old]
  cases v <;> rfl

theorem collapseFaceLift {m : ℕ} (b : Fin 6 → Bool) (x : Fin m) (d : Dart m) :
    collapseDart x (faceLift b x d) = d := by
  apply Subtype.ext
  rcases d with ⟨⟨u | u,v | v⟩,hadj⟩
  · exact (hadj rfl).elim
  · change (collapseVertex x (.inl (finSumFinEquiv (if u = x then endClone (b v) x else Sum.inl u))),
      collapseVertex x (.inr v)) = (Sum.inl u, Sum.inr v)
    by_cases hh : u = x
    · subst u
      cases b v <;> simp [endClone, startClone]
    · simp [hh]
  · change (collapseVertex x (.inr u),
      collapseVertex x (.inl (finSumFinEquiv (if v = x then startClone (b u) x else Sum.inl v)))) =
        (Sum.inr u, Sum.inl v)
    by_cases hh : v = x
    · subst v
      cases b u <;> simp [startClone]
    · simp [hh]
  · change (collapseVertex x (oldVertex (.inr u)), collapseVertex x (oldVertex (.inr v))) = _
    rw [collapseVertex_old, collapseVertex_old]

noncomputable def faceEncode {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot) (x : Fin m) :
    Dart m ⊕ (Fin 6 × Fin 4) → Dart (m+2)
  | .inl d => faceLift (side h x) x d
  | .inr (v,k) => rectangleDart h x v k

noncomputable def faceDecode {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot) (x : Fin m)
    (d : Dart (m+2)) : Dart m ⊕ (Fin 6 × Fin 4) :=
  match vertexLabel m d.val.1, vertexLabel m d.val.2 with
  | .inl i, .inr v =>
      if i = Sum.inr 0 then .inr (star h x v, 2)
      else if i = startClone (side h x v) x then .inr (v, 0)
      else .inl (collapseDart x d)
  | .inr v, .inl i =>
      if i = Sum.inr 0 then .inr (v, 1)
      else if i = endClone (side h x v) x then .inr (star h x v, 3)
      else .inl (collapseDart x d)
  | _, _ => .inl (collapseDart x d)

theorem mid_ne_start {m : ℕ} (b : Bool) (x : Fin m) : Sum.inr 0 ≠ startClone b x := by
  cases b <;> simp [startClone]

theorem faceDecode_left {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot) (x : Fin m)
    (i : Fin m ⊕ Fin 2) (v : Fin 6) : faceDecode h x (leftDart (finSumFinEquiv i) v) =
      if i = Sum.inr 0 then .inr (star h x v, 2)
      else if i = startClone (side h x v) x then .inr (v, 0)
      else .inl (collapseDart x (leftDart (finSumFinEquiv i) v)) := by
  unfold faceDecode
  change ((match vertexLabel m (.inl (finSumFinEquiv i)), (Sum.inr v : VertexLabel m) with
    | .inl j, .inr w => if j = Sum.inr 0 then .inr (star h x w, 2)
        else if j = startClone (side h x w) x then .inr (w, 0)
        else .inl (collapseDart x (leftDart (finSumFinEquiv i) v))
    | _, _ => .inl (collapseDart x (leftDart (finSumFinEquiv i) v))) : Dart m ⊕ (Fin 6 × Fin 4)) = _
  rw [vertexLabel_left]

theorem faceDecode_right {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot) (x : Fin m)
    (v : Fin 6) (i : Fin m ⊕ Fin 2) : faceDecode h x (rightDart v (finSumFinEquiv i)) =
      if i = Sum.inr 0 then .inr (v, 1)
      else if i = endClone (side h x v) x then .inr (star h x v, 3)
      else .inl (collapseDart x (rightDart v (finSumFinEquiv i))) := by
  unfold faceDecode
  change ((match (Sum.inr v : VertexLabel m), vertexLabel m (.inl (finSumFinEquiv i)) with
    | .inr w, .inl j => if j = Sum.inr 0 then .inr (w, 1)
        else if j = endClone (side h x w) x then .inr (star h x w, 3)
        else .inl (collapseDart x (rightDart v (finSumFinEquiv i)))
    | _, _ => .inl (collapseDart x (rightDart v (finSumFinEquiv i)))) : Dart m ⊕ (Fin 6 × Fin 4)) = _
  rw [vertexLabel_left]

theorem faceDecode_old {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot) (x : Fin m) (d : Dart m) :
    faceDecode h x (faceLift (side h x) x d) = .inl d := by
  have hcollapse := collapseFaceLift (side h x) x d
  rcases d with ⟨⟨u | u,v | v⟩,hadj⟩
  · exact (hadj rfl).elim
  · change faceDecode h x (leftDart (finSumFinEquiv (if u = x then endClone (side h x v) x else Sum.inl u)) v) = _
    rw [faceDecode_left]
    change (if (if u = x then endClone (side h x v) x else Sum.inl u) = Sum.inr 0 then _
      else if (if u = x then endClone (side h x v) x else Sum.inl u) = startClone (side h x v) x then _
      else Sum.inl (collapseDart x (faceLift (side h x) x ⟨(.inl u,.inr v),hadj⟩))) = _
    rw [hcollapse]
    by_cases hu : u = x
    · subst u
      have hd : startClone (!side h x v) x ≠ startClone (side h x v) x :=
        (startClone_other (side h x v) x).symm
      simp [endClone, (mid_ne_start (!side h x v) x).symm, hd]
    · cases side h x v <;> simp [hu, startClone]
  · change faceDecode h x (rightDart u (finSumFinEquiv (if v = x then startClone (side h x u) x else Sum.inl v))) = _
    rw [faceDecode_right]
    change (if (if v = x then startClone (side h x u) x else Sum.inl v) = Sum.inr 0 then _
      else if (if v = x then startClone (side h x u) x else Sum.inl v) = endClone (side h x u) x then _
      else Sum.inl (collapseDart x (faceLift (side h x) x ⟨(.inr u,.inl v),hadj⟩))) = _
    rw [hcollapse]
    by_cases hv : v = x
    · subst v
      simp [(mid_ne_start (side h x u) x).symm, startClone_other]
    · cases side h x u <;> simp [hv, endClone, startClone]
  · exact congrArg Sum.inl hcollapse

theorem faceDecode_rectangle {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot)
    (x : Fin m) (v : Fin 6) (k : Fin 4) : faceDecode h x (rectangleDart h x v k) = .inr (v,k) := by
  fin_cases k
  · change faceDecode h x (leftDart (finSumFinEquiv (startClone (side h x v) x)) v) = .inr (v,0)
    rw [faceDecode_left]
    simp [(mid_ne_start (side h x v) x).symm]
  · change faceDecode h x (rightDart v (finSumFinEquiv (.inr (0 : Fin 2)))) = .inr (v,1)
    rw [faceDecode_right, if_pos rfl]
  · change faceDecode h x (leftDart (finSumFinEquiv (.inr (0 : Fin 2))) ((star h x).symm v)) = .inr (v,2)
    rw [faceDecode_left, if_pos rfl, Equiv.apply_symm_apply]
  · change faceDecode h x (rightDart ((star h x).symm v) (finSumFinEquiv (startClone (side h x v) x))) = .inr (v,3)
    rw [faceDecode_right]
    simp [(mid_ne_start (side h x v) x).symm, endClone, side_flip_inv]

theorem faceEncode_injective {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot) (x : Fin m) :
    Function.Injective (faceEncode h x) := by
  apply Function.LeftInverse.injective (g := faceDecode h x)
  rintro (d | ⟨v,k⟩)
  · exact faceDecode_old h x d
  · exact faceDecode_rectangle h x v k

abbrev RightDart := {p : Fin 6 × Fin 6 // p.1.val / 2 ≠ p.2.val / 2}

def dartCases (m : ℕ) : Dart m ≃ (Fin m × Fin 6) ⊕ (Fin 6 × Fin m) ⊕ RightDart where
  toFun
    | ⟨(.inl a, .inr b), _⟩ => .inl (a,b)
    | ⟨(.inr a, .inl b), _⟩ => .inr (.inl (a,b))
    | ⟨(.inr a, .inr b), h⟩ => .inr (.inr ⟨(a,b), by simpa [part] using h⟩)
    | ⟨(.inl _, .inl _), h⟩ => False.elim (h rfl)
  invFun
    | .inl (a,b) => ⟨(.inl a, .inr b), by simp [part, Nat.add_comm 1]⟩
    | .inr (.inl (a,b)) => ⟨(.inr a, .inl b), by simp [part]⟩
    | .inr (.inr ⟨(a,b), h⟩) => ⟨(.inr a, .inr b), by simpa [part] using h⟩
  left_inv d := by
    rcases d with ⟨⟨a,b⟩,h⟩
    cases a <;> cases b
    · exact (h rfl).elim
    · rfl
    · rfl
    · rfl
  right_inv d := by
    rcases d with ⟨a,b⟩ | (⟨a,b⟩ | ⟨⟨a,b⟩,h⟩) <;> rfl

theorem dartCard (m : ℕ) : Fintype.card (Dart m) = 12 * m + 24 := by
  have hr : Fintype.card RightDart = 24 := by decide
  rw [Fintype.card_congr (dartCases m)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hr]
  omega

noncomputable def facePacking {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot) (x : Fin m) :
    (Dart m ⊕ (Fin 6 × Fin 4)) ≃ Dart (m+2) := by
  refine Equiv.ofBijective (faceEncode h x)
    ((Fintype.bijective_iff_injective_and_card (faceEncode h x)).mpr ⟨?_,?_⟩)
  · exact faceEncode_injective h x
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, dartCard, dartCard]
    omega

theorem extendedFaceCount {m : ℕ} {rot : Perm (Dart m)} (h : goodRotation rot) (x : Fin m) :
    Nat.card (GenusFaceCount.Cycles (facePerm (extendedRotation h x))) =
      Nat.card (GenusFaceCount.Cycles (facePerm rot)) + 6 := by
  rw [← GenusFaceCount.card_cycles_of_semiconj
    (Equiv.sumCongr (facePerm rot) GenusFaceCount.rectangleRotate) (facePerm (extendedRotation h x))
    (facePacking h x) (by
      rintro (d | ⟨v,k⟩)
      · exact (faceLift_step h x d).symm
      · exact (rectangleDart_step h x v k).symm)]
  exact GenusFaceCount.card_cycles_sum_rectangle _

/-- Replacing an independent vertex by three alternating copies adds six faces and two handles. -/
theorem extend_two {m g : ℕ} (hm : 0 < m) (hg : realizes m g) : realizes (m+2) (g+2) := by
  obtain ⟨rot,hr,heuler⟩ := hg
  let x : Fin m := ⟨0,hm⟩
  refine ⟨extendedRotation hr x, extendedRotation_good hr x, ?_⟩
  change m + 6 + Nat.card (GenusFaceCount.Cycles (facePerm rot)) + 2*g = 2 + (6*m + 12) at heuler
  change m+2 + 6 + Nat.card (GenusFaceCount.Cycles (facePerm (extendedRotation hr x))) + 2*(g+2) = _
  rw [extendedFaceCount hr x]
  omega

theorem upper_from_five_and_six (h5 : realizes 5 3) (h6 : realizes 6 4) :
    ∀ m : ℕ, 5 ≤ m → realizes m (m-2) := by
  have h (k : ℕ) : realizes (5+k) (3+k) := by
    induction k using Nat.twoStepInduction with
    | zero => exact h5
    | one => exact h6
    | more n hn _ =>
        convert extend_two (by omega) hn using 1 <;> omega
  intro m hm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hm
  convert h k using 1 <;> omega

end MultipartiteGenus.Upper



/-- The sharp genus for every size of the independent part. -/
theorem OMA.solution : type_of% @OMA.S_mo_157894.main := by
  intro m
  refine ⟨?_, ?_⟩
  · change OMA.S_mo_157894.realizes m _
    rcases m with _ | _ | _ | _ | _ | m
    · exact OMA.MO157894Finite.witness0
    · exact OMA.MO157894Finite.witness1
    · exact OMA.MO157894Finite.witness2
    · exact OMA.MO157894Finite.witness3
    · exact OMA.MO157894Finite.witness4
    · exact MultipartiteGenus.Upper.upper_from_five_and_six
        OMA.MO157894Finite.witness5 OMA.MO157894Finite.witness6 _ (by omega)
  · intro g hg
    have bound := MultipartiteGenus.lower_bound hg
    rcases m with _ | _ | _ | _ | _ | m <;> exact bound
