import OMAStatements.S_oeis_a400778
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
OEIS A400778, all three registered width 2, 3 and 4 statements.
The definitions are imported from the registered statement module unchanged.

Prior mathematical proof: Cyril Shtabtsovsky,
"Light in a box of mirrors: counting the placements that give a single closed curve",
2026-11-26, Corollary 2(a-c), https://doi.org/10.5281/zenodo.24546586 .
The finite frontier proof formalized below is organized around the original
mirror placements, a checked connectivity invariant and cardinality bijections.

Generated locally by research/oeis-a400778/bundle_proof.py.
-/


/- Source: PlacementDecomposition.lean -/

/-! Exact splitting of labelled mirror placements when a column is appended. -/

namespace OMA.S_oeis_a400778

def interfaceSides (n k : ℕ) : Finset Point :=
  (Finset.range n).image fun r => (2 * k, 2 * r + 1)

def lastColumnSides (n k : ℕ) : Finset Point :=
  (Finset.range (n - 1)).image fun r => (2 * k + 1, 2 * r + 2)

theorem image_product_range_succ {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (k : ℕ) (f : α × ℕ → β) :
    ((s ×ˢ Finset.range (k + 1)).image f) =
      ((s ×ˢ Finset.range k).image f) ∪ (s.image fun a => f (a, k)) := by
  ext x
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hab, hx⟩ := Finset.mem_image.mp h
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    have hb' := Finset.mem_range.mp hb
    by_cases hbk : b < k
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
        ⟨(a, b), Finset.mem_product.mpr ⟨ha, Finset.mem_range.mpr hbk⟩, hx⟩))
    · have he : b = k := by omega
      subst b
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨a, ha, hx⟩))
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨⟨a, b⟩, hab, hx⟩ := Finset.mem_image.mp h
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      have hb' := Finset.mem_range.mp hb
      exact Finset.mem_image.mpr ⟨(a, b),
        Finset.mem_product.mpr ⟨ha, Finset.mem_range.mpr (by omega)⟩, hx⟩
    · obtain ⟨a, ha, hx⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨(a, k),
        Finset.mem_product.mpr ⟨ha, Finset.mem_range.mpr (by omega)⟩, hx⟩

theorem internalSides_step (n k : ℕ) (hk : 1 ≤ k) :
    internalSides n (k + 1) =
      internalSides n k ∪ (interfaceSides n k ∪ lastColumnSides n k) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [internalSides, Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [image_product_range_succ (Finset.range n) t,
    image_product_range_succ (Finset.range (n - 1)) (t + 1)]
  simp [interfaceSides, lastColumnSides, Nat.mul_add,
    Finset.union_assoc, Finset.union_comm, Finset.union_left_comm]

theorem internalSides_x_lt {n k : ℕ} {p : Point} (h : p ∈ internalSides n k) :
    p.1 < 2 * k := by
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨⟨r, c⟩, hrc, hp⟩ := Finset.mem_image.mp h
    have hc := Finset.mem_range.mp (Finset.mem_product.mp hrc).2
    have hx := congrArg Prod.fst hp
    dsimp at hx
    omega
  · obtain ⟨⟨r, c⟩, hrc, hp⟩ := Finset.mem_image.mp h
    have hc := Finset.mem_range.mp (Finset.mem_product.mp hrc).2
    have hx := congrArg Prod.fst hp
    dsimp at hx
    omega

theorem old_new_disjoint (n k : ℕ) :
    Disjoint (internalSides n k) (interfaceSides n k ∪ lastColumnSides n k) := by
  apply Finset.disjoint_left.mpr
  intro p hp hnew
  have hx := internalSides_x_lt hp
  rcases Finset.mem_union.mp hnew with hi | hl
  · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hi
    have he := congrArg Prod.fst hr
    dsimp at he
    omega
  · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hl
    have he := congrArg Prod.fst hr
    dsimp at he
    omega

theorem interface_last_disjoint (n k : ℕ) :
    Disjoint (interfaceSides n k) (lastColumnSides n k) := by
  apply Finset.disjoint_left.mpr
  intro p hi hl
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hi
  obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hl
  have he := congrArg Prod.fst (hr.trans hs.symm)
  dsimp at he
  omega

def splitPowerset {α : Type*} [DecidableEq α] (s t : Finset α) (h : Disjoint s t) :
    ↥(s ∪ t).powerset ≃ (↥s.powerset × ↥t.powerset) where
  toFun p := (⟨p.val ∩ s, Finset.mem_powerset.mpr Finset.inter_subset_right⟩,
    ⟨p.val ∩ t, Finset.mem_powerset.mpr Finset.inter_subset_right⟩)
  invFun p := ⟨p.1.val ∪ p.2.val, Finset.mem_powerset.mpr
    (Finset.union_subset_union (Finset.mem_powerset.mp p.1.property)
      (Finset.mem_powerset.mp p.2.property))⟩
  left_inv p := by
    apply Subtype.ext
    ext x
    have hp := Finset.mem_powerset.mp p.property
    simp only [Finset.mem_union, Finset.mem_inter]
    have hx := @hp x
    aesop
  right_inv p := by
    apply Prod.ext <;> apply Subtype.ext <;> ext x
    · have hp := Finset.mem_powerset.mp p.1.property
      have hq := Finset.mem_powerset.mp p.2.property
      have hd := Finset.disjoint_left.mp h
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro ⟨hx | hx, hs⟩
        · exact hx
        · exact False.elim (hd hs (hq hx))
      · intro hx
        exact ⟨Or.inl hx, hp hx⟩
    · have hp := Finset.mem_powerset.mp p.1.property
      have hq := Finset.mem_powerset.mp p.2.property
      have hd := Finset.disjoint_left.mp h
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro ⟨hx | hx, ht⟩
        · exact False.elim (hd (hp hx) ht)
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, hq hx⟩

def stepPlacementEquiv (n k : ℕ) (hk : 1 ≤ k) :
    Placement n (k + 1) ≃
      Placement n k × (↥(interfaceSides n k).powerset × ↥(lastColumnSides n k).powerset) :=
  (Equiv.cast (by rw [Placement, internalSides_step n k hk])).trans
    ((splitPowerset (internalSides n k) (interfaceSides n k ∪ lastColumnSides n k)
      (old_new_disjoint n k)).trans
      (Equiv.prodCongr (Equiv.refl _) (splitPowerset _ _ (interface_last_disjoint n k))))


end OMA.S_oeis_a400778

/- Source: FrontierCompression.lean -/

/-!
Connectivity under elimination of an old region. This is a general lemma for
the mirror frontier argument, not a proof of the mirror counting formulas.
Every old connected component must meet the retained interface. This hypothesis
is precisely what fails when a closed component has been discarded.
-/

namespace A400778Research

variable {α β : Type*}

def expanded (r : α → α → Prop) (i : β → α) (q : β → β → Prop)
    (x y : α) : Prop :=
  r x y ∨ ∃ b c, q b c ∧ x = i b ∧ y = i c

def compressed (r : α → α → Prop) (i : β → α) (q : β → β → Prop)
    (b c : β) : Prop :=
  Relation.EqvGen r (i b) (i c) ∨ q b c

theorem lift_compressed {r : α → α → Prop} {i : β → α} {q : β → β → Prop}
    {b c : β} (h : Relation.EqvGen (compressed r i q) b c) :
    Relation.EqvGen (expanded r i q) (i b) (i c) := by
  induction h with
  | rel b c h =>
    rcases h with h | h
    · exact Relation.EqvGen.mono (fun _ _ h => Or.inl h) _ _ h
    · exact Relation.EqvGen.rel _ _ (Or.inr ⟨b, c, h, rfl, rfl⟩)
  | refl b => exact Relation.EqvGen.refl _
  | symm b c _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans b c d _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem map_expanded {r : α → α → Prop} {i : β → α} {q : β → β → Prop}
    (f : α → β) (cover : ∀ x, Relation.EqvGen r x (i (f x)))
    {x y : α} (h : Relation.EqvGen (expanded r i q) x y) :
    Relation.EqvGen (compressed r i q) (f x) (f y) := by
  induction h with
  | rel x y h =>
    rcases h with h | ⟨b, c, h, rfl, rfl⟩
    · apply Relation.EqvGen.rel
      apply Or.inl
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (cover x))
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h) (cover y))
    · exact Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.rel _ _ (Or.inl (Relation.EqvGen.symm _ _ (cover (i b)))))
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr h))
          (Relation.EqvGen.rel _ _ (Or.inl (cover (i c)))))
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem boundary_connectivity_iff {r : α → α → Prop} {i : β → α}
    {q : β → β → Prop} (cover : ∀ x, ∃ b, Relation.EqvGen r x (i b))
    (b c : β) :
    Relation.EqvGen (expanded r i q) (i b) (i c) ↔
      Relation.EqvGen (compressed r i q) b c := by
  classical
  let f : α → β := fun x => Classical.choose (cover x)
  have hf : ∀ x, Relation.EqvGen r x (i (f x)) := fun x => Classical.choose_spec (cover x)
  constructor
  · intro h
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl (hf (i b))))
      (Relation.EqvGen.trans _ _ _ (map_expanded f hf h)
        (Relation.EqvGen.rel _ _ (Or.inl (Relation.EqvGen.symm _ _ (hf (i c))))))
  · exact lift_compressed

theorem full_connectivity_iff {r : α → α → Prop} {i : β → α}
    {q : β → β → Prop} (cover : ∀ x, ∃ b, Relation.EqvGen r x (i b)) :
    (∀ x y, Relation.EqvGen (expanded r i q) x y) ↔
      (∀ b c, Relation.EqvGen (compressed r i q) b c) := by
  constructor
  · intro h b c
    exact (boundary_connectivity_iff cover b c).mp (h (i b) (i c))
  · intro h x y
    obtain ⟨b, hb⟩ := cover x
    obtain ⟨c, hc⟩ := cover y
    exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.mono (fun _ _ h => Or.inl h) _ _ hb)
      (Relation.EqvGen.trans _ _ _ (lift_compressed (h b c))
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.mono (fun _ _ h => Or.inl h) _ _ hc)))

/-- A component disjoint from the interface can never acquire new connections. -/
theorem sealed_component_persists {r : α → α → Prop} {i : β → α}
    {q : β → β → Prop} (seed : α)
    (sealed : ∀ b, ¬ Relation.EqvGen r seed (i b)) {y : α}
    (h : Relation.EqvGen (expanded r i q) seed y) : Relation.EqvGen r seed y := by
  have invariant : ∀ x y, Relation.EqvGen (expanded r i q) x y →
      (Relation.EqvGen r seed x ↔ Relation.EqvGen r seed y) := by
    intro x y h
    induction h with
    | rel x y h =>
      rcases h with h | ⟨b, c, _, rfl, rfl⟩
      · constructor
        · intro hx
          exact Relation.EqvGen.trans _ _ _ hx (Relation.EqvGen.rel _ _ h)
        · intro hy
          exact Relation.EqvGen.trans _ _ _ hy
            (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h))
      · exact iff_of_false (sealed b) (sealed c)
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (invariant seed y h).mp (Relation.EqvGen.refl _)

def mergeRelation (r : α → α → Prop) (a b x y : α) : Prop :=
  r x y ∨ (r x a ∧ r b y) ∨ (r x b ∧ r a y)

theorem mergeRelation_equivalence {r : α → α → Prop} (hr : Equivalence r) (a b : α) :
    Equivalence (mergeRelation r a b) := by
  refine ⟨fun x => Or.inl (hr.refl x), ?_, ?_⟩
  · intro x y h
    rcases h with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl (hr.symm h)
    · exact Or.inr (Or.inr ⟨hr.symm h₂, hr.symm h₁⟩)
    · exact Or.inr (Or.inl ⟨hr.symm h₂, hr.symm h₁⟩)
  · intro x y z h₁ h₂
    rcases h₁ with h₁ | ⟨hxa, hby⟩ | ⟨hxb, hay⟩
    · rcases h₂ with h₂ | ⟨hya, hbz⟩ | ⟨hyb, haz⟩
      · exact Or.inl (hr.trans h₁ h₂)
      · exact Or.inr (Or.inl ⟨hr.trans h₁ hya, hbz⟩)
      · exact Or.inr (Or.inr ⟨hr.trans h₁ hyb, haz⟩)
    · rcases h₂ with h₂ | ⟨_, hbz⟩ | ⟨_, haz⟩
      · exact Or.inr (Or.inl ⟨hxa, hr.trans hby h₂⟩)
      · exact Or.inr (Or.inl ⟨hxa, hbz⟩)
      · exact Or.inl (hr.trans hxa haz)
    · rcases h₂ with h₂ | ⟨_, hbz⟩ | ⟨_, haz⟩
      · exact Or.inr (Or.inr ⟨hxb, hr.trans hay h₂⟩)
      · exact Or.inl (hr.trans hxb hbz)
      · exact Or.inr (Or.inr ⟨hxb, haz⟩)

/-- Exact connectivity update when a single pair of exposed ends is glued. -/
theorem glue_one_pair {r : α → α → Prop} (hr : Equivalence r) (a b x y : α) :
    Relation.EqvGen (fun x y => r x y ∨ (x = a ∧ y = b)) x y ↔
      mergeRelation r a b x y := by
  have hm := mergeRelation_equivalence hr a b
  constructor
  · intro h
    induction h with
    | rel x y h =>
      rcases h with h | ⟨rfl, rfl⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨hr.refl _, hr.refl _⟩)
    | refl x => exact hm.refl x
    | symm x y _ ih => exact hm.symm ih
    | trans x y z _ _ ih₁ ih₂ => exact hm.trans ih₁ ih₂
  · intro h
    have old : ∀ x y, r x y →
        Relation.EqvGen (fun x y => r x y ∨ (x = a ∧ y = b)) x y :=
      fun x y h => Relation.EqvGen.rel x y (Or.inl h)
    have bridge : Relation.EqvGen (fun x y => r x y ∨ (x = a ∧ y = b)) a b :=
      Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)
    rcases h with h | ⟨hxa, hby⟩ | ⟨hxb, hay⟩
    · exact old x y h
    · exact Relation.EqvGen.trans _ _ _ (old x a hxa)
        (Relation.EqvGen.trans _ _ _ bridge (old b y hby))
    · exact Relation.EqvGen.trans _ _ _ (old x b hxb)
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ bridge) (old a y hay))

def pairRelation (p : α → α) (x y : α) : Prop := x = y ∨ p x = y

theorem pairRelation_equivalence {p : α → α} (hp : Function.Involutive p) :
    Equivalence (pairRelation p) := by
  refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
  · intro x y h
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by rw [← h, hp x])
  · intro x y z h₁ h₂
    rcases h₁ with rfl | h₁
    · exact h₂
    rcases h₂ with rfl | h₂
    · exact Or.inr h₁
    · exact Or.inl (by simpa only [← h₁, hp x] using h₂)

def splicePartner [DecidableEq α] (p : α → α) (a b x : α) : α :=
  if x = p a then p b else if x = p b then p a else p x

theorem involution_apply_eq {p : α → α} (hp : Function.Involutive p) (x y : α) :
    p x = y ↔ x = p y := by
  constructor
  · intro h
    exact (hp x).symm.trans (congrArg p h)
  · intro h
    rw [h, hp y]

/-- Removing the two glued ends joins their former partners, with no other
change to the connectivity relation on surviving ends. -/
theorem splice_connectivity [DecidableEq α] {p : α → α}
    (hp : Function.Involutive p) {a b x y : α} (hab : a ≠ b)
    (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) :
    mergeRelation (pairRelation p) a b x y ↔
      pairRelation (splicePartner p a b) x y := by
  have hpapb : p a ≠ p b := fun h => hab (hp.injective h)
  simp only [mergeRelation, pairRelation, hxa, hxb, Ne.symm hya, Ne.symm hyb,
    false_or, involution_apply_eq hp x a, involution_apply_eq hp x b]
  by_cases hxpa : x = p a
  · subst x
    simp [splicePartner, hp a, hpapb, Ne.symm hya]
  · by_cases hxpb : x = p b
    · subst x
      simp [splicePartner, hp b, Ne.symm hpapb, Ne.symm hyb]
    · simp [splicePartner, hxpa, hxpb]


end A400778Research

/- Source: OpenBoundary.lean -/

/-! Restriction and embedding of the literal geometry across a vertical cut. -/

namespace OMA.S_oeis_a400778

def prefixFlag {n k : ℕ} (f : Flag n k) : Flag n (k + 1) :=
  (((f.1.1.1, f.1.1.2.castSucc), f.1.2), f.2)

theorem prefixFlag_injective {n k : ℕ} :
    Function.Injective (@prefixFlag n k) := by
  intro f g h
  apply Prod.ext
  · apply Prod.ext
    · apply Prod.ext
      · exact congrArg (fun x : Flag n (k + 1) => x.1.1.1) h
      · apply Fin.ext
        exact congrArg (fun x : Flag n (k + 1) => x.1.1.2.val) h
    · exact congrArg (fun x : Flag n (k + 1) => x.1.2) h
  · exact congrArg (fun x : Flag n (k + 1) => x.2) h

theorem midpoint_prefixFlag {n k : ℕ} (f : Flag n k) :
    midpoint (prefixFlag f) = midpoint f := rfl

theorem midpoint_x_le {n k : ℕ} (f : Flag n k) : (midpoint f).1 ≤ 2 * k := by
  rcases f with ⟨⟨⟨r, c⟩, a⟩, e⟩
  have hc := c.isLt
  fin_cases a <;> cases e <;> simp [midpoint, side] <;> omega

theorem internalSides_below_cut (n k : ℕ) (hk : 1 ≤ k) (p : Point)
    (hp : p.1 < 2 * k) :
    p ∈ internalSides n (k + 1) ↔ p ∈ internalSides n k := by
  rw [internalSides_step n k hk]
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · exact h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h
        have he := congrArg Prod.fst hr
        dsimp at he
        omega
      · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h
        have he := congrArg Prod.fst hr
        dsimp at he
        omega
  · exact fun h => Finset.mem_union.mpr (Or.inl h)

def restrictPlacement {n k : ℕ} (p : Placement n (k + 1)) : Placement n k :=
  ⟨p.val ∩ internalSides n k, Finset.mem_powerset.mpr Finset.inter_subset_right⟩

theorem restrictPlacement_mem {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (x : Point) (hx : x.1 < 2 * k) :
    x ∈ (restrictPlacement p).val ↔ x ∈ p.val := by
  change x ∈ p.val ∩ internalSides n k ↔ x ∈ p.val
  rw [Finset.mem_inter]
  constructor
  · exact And.left
  · intro h
    exact ⟨h, (internalSides_below_cut n k hk x hx).mp
      (Finset.mem_powerset.mp p.property h)⟩

theorem atSide_prefix_iff {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (f g : Flag n k)
    (hf : (midpoint f).1 < 2 * k) :
    atSide p (prefixFlag f) (prefixFlag g) ↔ atSide (restrictPlacement p) f g := by
  have hne : prefixFlag f ≠ prefixFlag g ↔ f ≠ g := prefixFlag_injective.ne_iff
  have hcell : (prefixFlag f).1.1 = (prefixFlag g).1.1 ↔ f.1.1 = g.1.1 := by
    simp only [prefixFlag, Prod.ext_iff, Fin.castSucc_inj]
  have hcell_ne : (prefixFlag f).1.1 ≠ (prefixFlag g).1.1 ↔ f.1.1 ≠ g.1.1 :=
    not_congr hcell
  simp only [atSide, hne, midpoint_prefixFlag, internalSides_below_cut n k hk _ hf,
    restrictPlacement_mem hk p _ hf, hcell, hcell_ne]
  rfl

def lastFlag {n k : ℕ} (f : Flag n 1) : Flag n (k + 1) :=
  (((f.1.1.1, ⟨k, Nat.lt_succ_self k⟩), f.1.2), f.2)

theorem midpoint_lastFlag {n k : ℕ} (f : Flag n 1) :
    midpoint (lastFlag (k := k) f) = ((midpoint f).1 + 2 * k, (midpoint f).2) := by
  rcases f with ⟨⟨⟨r, c⟩, a⟩, e⟩
  fin_cases c
  fin_cases a <;> cases e <;> simp [midpoint, side, lastFlag] <;> omega

set_option maxHeartbeats 4000000 in
theorem midpoint_cross_iff {n k : ℕ} (f : Flag n k) (g : Flag n 1) :
    midpoint (prefixFlag f) = midpoint (lastFlag (k := k) g) ↔
      f.1.1.2.val + 1 = k ∧ f.1.1.1 = g.1.1.1 ∧ side f = 1 ∧ side g = 3 := by
  rcases f with ⟨⟨⟨r, c⟩, a⟩, e⟩
  rcases g with ⟨⟨⟨s, d⟩, b⟩, t⟩
  have hc := c.isLt
  fin_cases d
  fin_cases a <;> fin_cases b <;> cases e <;> cases t <;>
    simp [midpoint, side, prefixFlag, lastFlag, Prod.ext_iff, Fin.ext_iff] <;> omega

theorem flag_cases {n k : ℕ} (h : Flag n (k + 1)) :
    (∃ f : Flag n k, h = prefixFlag f) ∨
      (∃ g : Flag n 1, h = lastFlag (k := k) g) := by
  rcases h with ⟨⟨⟨r, c⟩, a⟩, e⟩
  by_cases hc : c.val < k
  · exact Or.inl ⟨(((r, ⟨c.val, hc⟩), a), e), rfl⟩
  · have he : c.val = k := by omega
    right
    refine ⟨(((r, 0), a), e), ?_⟩
    simp [lastFlag, Prod.ext_iff, Fin.ext_iff, he]

def openRelation {n k : ℕ} (p : Placement n k) (f g : Flag n k) : Prop :=
  alongArc f g ∨ (atSide p f g ∧ (midpoint f).1 ≠ 2 * k)

def openConnected {n k : ℕ} (p : Placement n k) : Flag n k → Flag n k → Prop :=
  Relation.EqvGen (openRelation p)

theorem alongArc_prefix_iff {n k : ℕ} (f g : Flag n k) :
    alongArc (prefixFlag f) (prefixFlag g) ↔ alongArc f g := by
  simp only [alongArc, prefixFlag, Prod.ext_iff, Fin.castSucc_inj]

theorem openRelation_prefix {n k : ℕ} (hk : 1 ≤ k) (p : Placement n (k + 1))
    (f g : Flag n k) (h : openRelation (restrictPlacement p) f g) :
    openRelation p (prefixFlag f) (prefixFlag g) := by
  rcases h with h | ⟨h, hcut⟩
  · exact Or.inl ((alongArc_prefix_iff f g).mpr h)
  · have hx := midpoint_x_le f
    have hlt : (midpoint f).1 < 2 * k := by omega
    refine Or.inr ⟨(atSide_prefix_iff hk p f g hlt).mpr h, ?_⟩
    rw [midpoint_prefixFlag]
    omega

theorem openConnected_prefix {n k : ℕ} (hk : 1 ≤ k) (p : Placement n (k + 1))
    {f g : Flag n k} (h : openConnected (restrictPlacement p) f g) :
    openConnected p (prefixFlag f) (prefixFlag g) := by
  induction h with
  | rel f g h => exact Relation.EqvGen.rel _ _ (openRelation_prefix hk p f g h)
  | refl f => exact Relation.EqvGen.refl _
  | symm f g _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans f g h _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem atSide_symmetric {n k : ℕ} (p : Placement n k) :
    ∀ ⦃f g⦄, atSide p f g → atSide p g f := by
  intro f g h
  rcases h with ⟨hne, hm, hc⟩
  refine ⟨hne.symm, hm.symm, ?_⟩
  rw [← hm]
  by_cases hmir : midpoint f ∉ internalSides n k ∨ midpoint f ∈ p.val
  · simp only [if_pos hmir] at hc ⊢
    exact hc.symm
  · simp only [if_neg hmir] at hc ⊢
    exact ⟨hc.1.symm, hc.2.symm⟩

theorem openRelation_symmetric {n k : ℕ} (p : Placement n k) :
    ∀ ⦃f g⦄, openRelation p f g → openRelation p g f := by
  intro f g h
  rcases h with ⟨he, hn⟩ | ⟨h, hc⟩
  · exact Or.inl ⟨he.symm, hn.symm⟩
  · refine Or.inr ⟨atSide_symmetric p h, ?_⟩
    rw [← h.2.1]
    exact hc

theorem cross_midpoint_at_cut {n k : ℕ} (f : Flag n k) (g : Flag n 1)
    (h : midpoint (prefixFlag f) = midpoint (lastFlag (k := k) g)) :
    (midpoint f).1 = 2 * k := by
  obtain ⟨hc, _, hs, _⟩ := (midpoint_cross_iff f g).mp h
  simp only [midpoint, hs]
  omega

theorem new_edge_from_old_interior {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (f : Flag n k) (g : Flag n (k + 1))
    (hf : (midpoint f).1 < 2 * k) (h : openRelation p (prefixFlag f) g) :
    ∃ g₀ : Flag n k, g = prefixFlag g₀ ∧ openRelation (restrictPlacement p) f g₀ := by
  rcases flag_cases g with ⟨g₀, rfl⟩ | ⟨g₁, rfl⟩
  · refine ⟨g₀, rfl, ?_⟩
    rcases h with h | ⟨h, _⟩
    · exact Or.inl ((alongArc_prefix_iff f g₀).mp h)
    · exact Or.inr ⟨(atSide_prefix_iff hk p f g₀ hf).mp h, by omega⟩
  · exfalso
    rcases h with ⟨he, _⟩ | ⟨he, _⟩
    · have hc := congrArg (fun a : Arc n (k + 1) => a.1.2.val) he
      have hlt := f.1.1.2.isLt
      change f.1.1.2.val = k at hc
      omega
    · have hc := cross_midpoint_at_cut f g₁ he.2.1
      omega

def closedAway {n k : ℕ} (p : Placement n k) (seed : Flag n k) : Prop :=
  ∀ f, openConnected p seed f → (midpoint f).1 ≠ 2 * k

theorem closedAway_prefix {n k : ℕ} (hk : 1 ≤ k) (p : Placement n (k + 1))
    (seed : Flag n k) (closed : closedAway (restrictPlacement p) seed) :
    closedAway p (prefixFlag seed) := by
  let C : Flag n (k + 1) → Prop := fun x =>
    ∃ f : Flag n k, x = prefixFlag f ∧ openConnected (restrictPlacement p) seed f
  have edge : ∀ x y, openRelation p x y → C x → C y := by
    intro x y h hx
    obtain ⟨f, rfl, hf⟩ := hx
    have hn := closed f hf
    have hb := midpoint_x_le f
    obtain ⟨g, hg, hfg⟩ := new_edge_from_old_interior hk p f y (by omega) h
    exact ⟨g, hg, Relation.EqvGen.trans _ _ _ hf (Relation.EqvGen.rel _ _ hfg)⟩
  have invariant : ∀ x y, openConnected p x y → (C x ↔ C y) := by
    intro x y h
    induction h with
    | rel x y h => exact ⟨edge x y h, edge y x (openRelation_symmetric p h)⟩
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  intro y hy
  have hc : C (prefixFlag seed) := ⟨seed, rfl, Relation.EqvGen.refl _⟩
  obtain ⟨f, rfl, _⟩ := (invariant _ _ hy).mp hc
  rw [midpoint_prefixFlag]
  have hf := midpoint_x_le f
  omega

theorem closedAway_not_singleLoop {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (p : Placement n k) (seed : Flag n k) (closed : closedAway p seed) :
    ¬ singleLoop p := by
  have edge : ∀ x y, (alongArc x y ∨ atSide p x y) →
      openConnected p seed x → openConnected p seed y := by
    intro x y h hx
    have hcut := closed x hx
    apply Relation.EqvGen.trans _ _ _ hx
    apply Relation.EqvGen.rel
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hcut⟩
  have symmetric : ∀ ⦃x y⦄, (alongArc x y ∨ atSide p x y) →
      (alongArc y x ∨ atSide p y x) := by
    intro x y h
    rcases h with ⟨he, hn⟩ | h
    · exact Or.inl ⟨he.symm, hn.symm⟩
    · exact Or.inr (atSide_symmetric p h)
  have invariant : ∀ x y, connected p x y →
      (openConnected p seed x ↔ openConnected p seed y) := by
    intro x y h
    induction h with
    | rel x y h => exact ⟨edge x y h, edge y x (symmetric h)⟩
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let endpoint : Flag n k := (((⟨0, by omega⟩, ⟨k - 1, by omega⟩), 0), true)
  have he : (midpoint endpoint).1 = 2 * k := by
    norm_num [endpoint, midpoint, side]
    omega
  intro h
  have reach := (invariant seed endpoint (h.2 seed endpoint)).mp (Relation.EqvGen.refl _)
  exact closed endpoint reach he

def meetsCut {n k : ℕ} (p : Placement n k) : Prop :=
  ∀ f, ∃ g, (midpoint g).1 = 2 * k ∧ openConnected p f g

theorem singleLoop_prefix_meetsCut {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (single : singleLoop p) :
    meetsCut (restrictPlacement p) := by
  classical
  intro f
  by_contra h
  have closed : closedAway (restrictPlacement p) f := by
    intro g hg hcut
    exact h ⟨g, hcut, hg⟩
  have hn : 1 ≤ n := by
    have hr := f.1.1.1.isLt
    omega
  exact closedAway_not_singleLoop hn (by omega) p (prefixFlag f)
    (closedAway_prefix hk p f closed) single

abbrev CutBoundary (n k : ℕ) := {f : Flag n (k + 1) // 2 * k ≤ (midpoint f).1}

def oldRegionRelation {n k : ℕ} (p : Placement n (k + 1))
    (x y : Flag n (k + 1)) : Prop :=
  ∃ f g : Flag n k, x = prefixFlag f ∧ y = prefixFlag g ∧
    openConnected (restrictPlacement p) f g

def boundaryRelation {n k : ℕ} (p : Placement n (k + 1))
    (x y : CutBoundary n k) : Prop := openRelation p x.val y.val

theorem flag_below_cut_is_old {n k : ℕ} (x : Flag n (k + 1))
    (hx : (midpoint x).1 < 2 * k) : ∃ f : Flag n k, x = prefixFlag f := by
  rcases flag_cases x with h | ⟨g, rfl⟩
  · exact h
  · rw [midpoint_lastFlag] at hx
    dsimp at hx
    omega

theorem openRelation_expansion {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) {x y : Flag n (k + 1)} (h : openRelation p x y) :
    A400778Research.expanded (oldRegionRelation p)
      (Subtype.val : CutBoundary n k → Flag n (k + 1)) (boundaryRelation p) x y := by
  by_cases hx : 2 * k ≤ (midpoint x).1
  · by_cases hy : 2 * k ≤ (midpoint y).1
    · exact Or.inr ⟨⟨x, hx⟩, ⟨y, hy⟩, h, rfl, rfl⟩
    · obtain ⟨f, rfl⟩ := flag_below_cut_is_old y (by omega)
      have hf : (midpoint f).1 < 2 * k := by
        rw [midpoint_prefixFlag] at hy
        omega
      obtain ⟨g, rfl, hfg⟩ := new_edge_from_old_interior hk p f x hf
        (openRelation_symmetric p h)
      exact Or.inl ⟨g, f, rfl, rfl,
        Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hfg)⟩
  · obtain ⟨f, rfl⟩ := flag_below_cut_is_old x (by omega)
    have hf : (midpoint f).1 < 2 * k := by
      rw [midpoint_prefixFlag] at hx
      omega
    obtain ⟨g, rfl, hfg⟩ := new_edge_from_old_interior hk p f y hf h
    exact Or.inl ⟨f, g, rfl, rfl, Relation.EqvGen.rel _ _ hfg⟩

theorem openConnected_expansion_iff {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (x y : Flag n (k + 1)) :
    openConnected p x y ↔
      Relation.EqvGen (A400778Research.expanded (oldRegionRelation p)
        (Subtype.val : CutBoundary n k → Flag n (k + 1)) (boundaryRelation p)) x y := by
  constructor
  · exact Relation.EqvGen.mono (fun _ _ h => openRelation_expansion hk p h) _ _
  · intro h
    induction h with
    | rel x y h =>
      rcases h with ⟨f, g, rfl, rfl, hfg⟩ | ⟨b, c, hbc, rfl, rfl⟩
      · exact openConnected_prefix hk p hfg
      · exact Relation.EqvGen.rel _ _ hbc
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem oldRegion_covers_cut {n k : ℕ} (p : Placement n (k + 1))
    (live : meetsCut (restrictPlacement p)) :
    ∀ x : Flag n (k + 1), ∃ b : CutBoundary n k,
      Relation.EqvGen (oldRegionRelation p) x b.val := by
  intro x
  rcases flag_cases x with ⟨f, rfl⟩ | ⟨g, rfl⟩
  · obtain ⟨h, hh, hfh⟩ := live f
    have hb : 2 * k ≤ (midpoint (prefixFlag h)).1 := by
      rw [midpoint_prefixFlag, hh]
    exact ⟨⟨prefixFlag h, hb⟩,
      Relation.EqvGen.rel _ _ ⟨f, h, rfl, rfl, hfh⟩⟩
  · have hb : 2 * k ≤ (midpoint (lastFlag (k := k) g)).1 := by
      rw [midpoint_lastFlag]
      dsimp
      omega
    exact ⟨⟨lastFlag g, hb⟩, Relation.EqvGen.refl _⟩

/-- Exact geometric elimination of the old interior, for arbitrary width and
length. The retained graph contains only the cut and the newly added column. -/
theorem cut_connectivity_iff {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (live : meetsCut (restrictPlacement p))
    (b c : CutBoundary n k) :
    openConnected p b.val c.val ↔
      Relation.EqvGen (A400778Research.compressed (oldRegionRelation p)
        (Subtype.val : CutBoundary n k → Flag n (k + 1)) (boundaryRelation p)) b c := by
  exact (openConnected_expansion_iff hk p b.val c.val).trans
    (A400778Research.boundary_connectivity_iff (oldRegion_covers_cut p live) b c)

theorem oldRegionRelation_symm {n k : ℕ} (p : Placement n (k + 1))
    {x y : Flag n (k + 1)} (h : oldRegionRelation p x y) : oldRegionRelation p y x := by
  obtain ⟨f, g, rfl, rfl, hfg⟩ := h
  exact ⟨g, f, rfl, rfl, Relation.EqvGen.symm _ _ hfg⟩

theorem oldRegionRelation_trans {n k : ℕ} (p : Placement n (k + 1))
    {x y z : Flag n (k + 1)} (h₁ : oldRegionRelation p x y)
    (h₂ : oldRegionRelation p y z) : oldRegionRelation p x z := by
  obtain ⟨f, g, rfl, rfl, hfg⟩ := h₁
  obtain ⟨g', h, hgg', rfl, hgh⟩ := h₂
  have he : g = g' := prefixFlag_injective hgg'
  subst g'
  exact ⟨f, h, rfl, rfl, Relation.EqvGen.trans _ _ _ hfg hgh⟩

theorem oldRegion_eqvGen_iff {n k : ℕ} (p : Placement n (k + 1))
    (x y : Flag n (k + 1)) :
    Relation.EqvGen (oldRegionRelation p) x y ↔ x = y ∨ oldRegionRelation p x y := by
  constructor
  · intro h
    induction h with
    | rel x y h => exact Or.inr h
    | refl x => exact Or.inl rfl
    | symm x y _ ih =>
      rcases ih with he | hr
      · exact Or.inl he.symm
      · exact Or.inr (oldRegionRelation_symm p hr)
    | trans x y z _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | h₁
      · exact ih₂
      rcases ih₂ with rfl | h₂
      · exact Or.inr h₁
      · exact Or.inr (oldRegionRelation_trans p h₁ h₂)
  · rintro (rfl | h)
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ h

def localCutRelation {n k : ℕ} (p : Placement n (k + 1))
    (b c : CutBoundary n k) : Prop :=
  oldRegionRelation p b.val c.val ∨ openRelation p b.val c.val

theorem cut_connectivity_reduced {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (live : meetsCut (restrictPlacement p))
    (b c : CutBoundary n k) :
    openConnected p b.val c.val ↔ Relation.EqvGen (localCutRelation p) b c := by
  rw [cut_connectivity_iff hk p live]
  constructor
  · intro h
    induction h with
    | rel b c h =>
      rcases h with hold | hnew
      · rcases (oldRegion_eqvGen_iff p b.val c.val).mp hold with he | hr
        · have he' : b = c := Subtype.ext he
          subst c
          exact Relation.EqvGen.refl _
        · exact Relation.EqvGen.rel _ _ (Or.inl hr)
      · exact Relation.EqvGen.rel _ _ (Or.inr hnew)
    | refl b => exact Relation.EqvGen.refl _
    | symm b c _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans b c d _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · apply Relation.EqvGen.mono
    intro b c h
    rcases h with h | h
    · exact Or.inl (Relation.EqvGen.rel _ _ h)
    · exact Or.inr h


end OMA.S_oeis_a400778

/- Source: BoundaryIndex.lean -/

/-! A length-independent index for the actual geometric cut.  The left summand
is the two east endpoints per old row, and the right summand is the new column.
No counting formula or transition recurrence is used here. -/

namespace OMA.S_oeis_a400778

def eastFlag {n k : ℕ} (hk : 1 ≤ k) (b : Fin n × Bool) : Flag n k :=
  (((b.1, ⟨k - 1, by omega⟩), if b.2 then 1 else 0), !b.2)

theorem midpoint_eastFlag {n k : ℕ} (hk : 1 ≤ k) (b : Fin n × Bool) :
    midpoint (eastFlag hk b) = (2 * k, 2 * b.1.val + 1) := by
  rcases b with ⟨r, b⟩
  cases b <;> simp [eastFlag, midpoint, side] <;> omega

theorem at_cut_iff {n k : ℕ} (f : Flag n k) :
    (midpoint f).1 = 2 * k ↔ f.1.1.2.val + 1 = k ∧ side f = 1 := by
  rcases f with ⟨⟨⟨r, c⟩, a⟩, e⟩
  have hc := c.isLt
  fin_cases a <;> cases e <;> simp [midpoint, side] <;> omega

theorem eastFlag_decode {n k : ℕ} (hk : 1 ≤ k) (f : Flag n k)
    (hf : (midpoint f).1 = 2 * k) :
    eastFlag hk (f.1.1.1, !f.2) = f := by
  obtain ⟨hc, hs⟩ := (at_cut_iff f).mp hf
  rcases f with ⟨⟨⟨r, c⟩, a⟩, e⟩
  change c.val + 1 = k at hc
  fin_cases a <;> cases e <;>
    simp [side] at hs <;>
    simp [eastFlag, Prod.ext_iff, Fin.ext_iff] <;> omega

theorem eastFlag_injective {n k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (eastFlag (n := n) hk) := by
  intro a b h
  apply Prod.ext
  · exact congrArg (fun f : Flag n k => f.1.1.1) h
  · have he := congrArg (fun f : Flag n k => f.2) h
    simpa [eastFlag] using he

abbrev CutIndex (n : ℕ) := (Fin n × Bool) ⊕ Flag n 1

def cutFlag {n k : ℕ} (hk : 1 ≤ k) : CutIndex n → Flag n (k + 1)
  | Sum.inl b => prefixFlag (eastFlag hk b)
  | Sum.inr f => lastFlag f

theorem cutFlag_at_boundary {n k : ℕ} (hk : 1 ≤ k) (b : CutIndex n) :
    2 * k ≤ (midpoint (cutFlag hk b)).1 := by
  cases b with
  | inl b => simp [cutFlag, midpoint_prefixFlag, midpoint_eastFlag]
  | inr f =>
    rw [cutFlag, midpoint_lastFlag]
    dsimp
    omega

theorem lastFlag_injective {n k : ℕ} :
    Function.Injective (@lastFlag n k) := by
  intro f g h
  rcases f with ⟨⟨⟨r, c⟩, a⟩, e⟩
  rcases g with ⟨⟨⟨s, d⟩, b⟩, t⟩
  fin_cases c
  fin_cases d
  simpa [lastFlag, Prod.ext_iff] using h

theorem prefixFlag_ne_lastFlag {n k : ℕ} (f : Flag n k) (g : Flag n 1) :
    prefixFlag f ≠ lastFlag (k := k) g := by
  intro h
  have he := congrArg (fun f : Flag n (k + 1) => f.1.1.2.val) h
  have hc := f.1.1.2.isLt
  change f.1.1.2.val = k at he
  omega

theorem cutFlag_injective {n k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (cutFlag (n := n) hk) := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      exact congrArg Sum.inl (eastFlag_injective hk (prefixFlag_injective h))
    | inr b => exact False.elim (prefixFlag_ne_lastFlag _ _ h)
  | inr a =>
    cases b with
    | inl b => exact False.elim (prefixFlag_ne_lastFlag _ _ h.symm)
    | inr b => exact congrArg Sum.inr (lastFlag_injective h)

theorem cutFlag_surjective {n k : ℕ} (hk : 1 ≤ k) (f : CutBoundary n k) :
    ∃ b : CutIndex n, cutFlag hk b = f.val := by
  rcases flag_cases f.val with ⟨g, hg⟩ | ⟨g, hg⟩
  · have hc : (midpoint g).1 = 2 * k := by
      have hlow := f.property
      rw [hg, midpoint_prefixFlag] at hlow
      have hupp := midpoint_x_le g
      omega
    refine ⟨Sum.inl (g.1.1.1, !g.2), ?_⟩
    rw [cutFlag, eastFlag_decode hk g hc, hg]
  · exact ⟨Sum.inr g, hg.symm⟩

noncomputable def cutEquiv {n k : ℕ} (hk : 1 ≤ k) : CutIndex n ≃ CutBoundary n k :=
  Equiv.ofBijective (fun b => ⟨cutFlag hk b, cutFlag_at_boundary hk b⟩)
    ⟨fun _ _ h => cutFlag_injective hk (congrArg Subtype.val h), fun f => by
      obtain ⟨b, hb⟩ := cutFlag_surjective hk f
      exact ⟨b, Subtype.ext hb⟩⟩

@[simp] theorem cutEquiv_val {n k : ℕ} (hk : 1 ≤ k) (b : CutIndex n) :
    (cutEquiv hk b).val = cutFlag hk b := rfl


end OMA.S_oeis_a400778

/- Source: ColumnNormalization.lean -/

/-! The literal graph on a cut is a translate of one fixed two-column graph.
Only the old boundary connectivity and the newly chosen mirrors are needed. -/

namespace OMA.S_oeis_a400778

def shiftPoint (k : ℕ) (x : Point) : Point := (x.1 + 2 * (k - 1), x.2)

theorem shiftPoint_injective (k : ℕ) : Function.Injective (shiftPoint k) := by
  intro x y h
  apply Prod.ext
  · have he := congrArg Prod.fst h
    dsimp [shiftPoint] at he
    omega
  · simpa only [shiftPoint] using congrArg (fun z : Point => z.2) h

theorem midpoint_cutFlag_shift {n k : ℕ} (hk : 1 ≤ k) (b : CutIndex n) :
    midpoint (cutFlag hk b) = shiftPoint k (midpoint (cutFlag (k := 1) (by decide) b)) := by
  cases b with
  | inl b =>
    simp only [cutFlag, midpoint_prefixFlag, midpoint_eastFlag, shiftPoint]
    apply Prod.ext <;> dsimp <;> omega
  | inr f =>
    simp only [cutFlag, midpoint_lastFlag, shiftPoint]
    apply Prod.ext <;> dsimp <;> omega

theorem newSides_shift (n k : ℕ) (hk : 1 ≤ k) (x : Point) :
    shiftPoint k x ∈ interfaceSides n k ∪ lastColumnSides n k ↔
      x ∈ interfaceSides n 1 ∪ lastColumnSides n 1 := by
  simp only [Finset.mem_union, interfaceSides, lastColumnSides, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro (⟨r, hr, he⟩ | ⟨r, hr, he⟩)
    · left
      refine ⟨r, hr, ?_⟩
      have hx := congrArg Prod.fst he
      have hy := congrArg Prod.snd he
      dsimp [shiftPoint] at hx hy
      apply Prod.ext <;> dsimp <;> omega
    · right
      refine ⟨r, hr, ?_⟩
      have hx := congrArg Prod.fst he
      have hy := congrArg Prod.snd he
      dsimp [shiftPoint] at hx hy
      apply Prod.ext <;> dsimp <;> omega
  · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · left
      refine ⟨r, hr, ?_⟩
      apply Prod.ext <;> dsimp [shiftPoint] <;> omega
    · right
      refine ⟨r, hr, ?_⟩
      apply Prod.ext <;> dsimp [shiftPoint] <;> omega

theorem internalSides_shift_at_cut (n k : ℕ) (hk : 1 ≤ k) (x : Point)
    (hx : 2 ≤ x.1) :
    shiftPoint k x ∈ internalSides n (k + 1) ↔ x ∈ internalSides n 2 := by
  have hleft : shiftPoint k x ∉ internalSides n k := by
    intro h
    have he := internalSides_x_lt h
    dsimp [shiftPoint] at he
    omega
  have hright : x ∉ internalSides n 1 := by
    intro h
    have he := internalSides_x_lt h
    omega
  rw [internalSides_step n k hk, internalSides_step n 1 (by decide)]
  simp only [Finset.mem_union, hleft, hright, false_or]
  simpa only [Finset.mem_union] using newSides_shift n k hk x

def normalizePlacement {n k : ℕ} (p : Placement n (k + 1)) : Placement n 2 :=
  ⟨(internalSides n 2).filter (fun x => shiftPoint k x ∈ p.val),
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩

theorem normalizePlacement_mem {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (x : Point) (hx : 2 ≤ x.1) :
    x ∈ (normalizePlacement p).val ↔ shiftPoint k x ∈ p.val := by
  change x ∈ (internalSides n 2).filter _ ↔ _
  rw [Finset.mem_filter]
  constructor
  · exact And.right
  · intro h
    exact ⟨(internalSides_shift_at_cut n k hk x hx).mp
      (Finset.mem_powerset.mp p.property h), h⟩

theorem cutFlag_cell_iff {n k : ℕ} (hk : 1 ≤ k) (a b : CutIndex n) :
    (cutFlag hk a).1.1 = (cutFlag hk b).1.1 ↔
      (cutFlag (k := 1) (by decide) a).1.1 = (cutFlag (k := 1) (by decide) b).1.1 := by
  have hne : k - 1 ≠ k := by omega
  have hne' : k ≠ k - 1 := Ne.symm hne
  cases a <;> cases b <;>
    simp [cutFlag, prefixFlag, eastFlag, lastFlag, Prod.ext_iff, Fin.ext_iff, hne, hne']

theorem cutFlag_arc {n k : ℕ} (hk : 1 ≤ k) (a : CutIndex n) :
    (cutFlag hk a).1.2 = (cutFlag (k := 1) (by decide) a).1.2 := by
  cases a <;> rfl

theorem cutFlag_end {n k : ℕ} (hk : 1 ≤ k) (a : CutIndex n) :
    (cutFlag hk a).2 = (cutFlag (k := 1) (by decide) a).2 := by
  cases a <;> rfl

theorem alongArc_cutFlag_iff {n k : ℕ} (hk : 1 ≤ k) (a b : CutIndex n) :
    alongArc (cutFlag hk a) (cutFlag hk b) ↔
      alongArc (cutFlag (k := 1) (by decide) a) (cutFlag (k := 1) (by decide) b) := by
  simp only [alongArc, Prod.ext_iff, cutFlag_cell_iff hk, cutFlag_arc hk, cutFlag_end hk]

theorem atSide_cutFlag_iff {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (a b : CutIndex n) :
    atSide p (cutFlag hk a) (cutFlag hk b) ↔
      atSide (normalizePlacement p)
        (cutFlag (k := 1) (by decide) a) (cutFlag (k := 1) (by decide) b) := by
  have ha := cutFlag_at_boundary (k := 1) (by decide) a
  have hne : cutFlag hk a ≠ cutFlag hk b ↔
      cutFlag (k := 1) (by decide) a ≠ cutFlag (k := 1) (by decide) b := by
    rw [(cutFlag_injective hk).ne_iff, (cutFlag_injective (k := 1) (by decide)).ne_iff]
  have hcell_ne := not_congr (cutFlag_cell_iff hk a b)
  simp only [atSide, hne, midpoint_cutFlag_shift hk,
    (shiftPoint_injective k).eq_iff,
    internalSides_shift_at_cut n k hk _ ha, ← normalizePlacement_mem hk p _ ha,
    cutFlag_cell_iff hk, hcell_ne, cutFlag_arc hk]

theorem openRelation_cutFlag_iff {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (a b : CutIndex n) :
    openRelation p (cutFlag hk a) (cutFlag hk b) ↔
      openRelation (normalizePlacement p)
        (cutFlag (k := 1) (by decide) a) (cutFlag (k := 1) (by decide) b) := by
  have hcut : (midpoint (cutFlag hk a)).1 ≠ 2 * (k + 1) ↔
      (midpoint (cutFlag (k := 1) (by decide) a)).1 ≠ 2 * 2 := by
    rw [midpoint_cutFlag_shift hk]
    dsimp [shiftPoint]
    omega
  simp only [openRelation, alongArc_cutFlag_iff hk, atSide_cutFlag_iff hk, hcut]


end OMA.S_oeis_a400778

/- Source: IndexedConnectivity.lean -/

/-! Connectivity of a whole geometric extension, expressed on the fixed
finite cut index. This is a uniform theorem in the number of columns. -/

namespace A400778Research

theorem eqvGen_equiv_iff {α β : Type*} (e : α ≃ β) (r : β → β → Prop) (a b : α) :
    Relation.EqvGen r (e a) (e b) ↔
      Relation.EqvGen (fun x y => r (e x) (e y)) a b := by
  have forward : ∀ x y, Relation.EqvGen r x y →
      Relation.EqvGen (fun u v => r (e u) (e v)) (e.symm x) (e.symm y) := by
    intro x y h
    induction h with
    | rel x y h => exact Relation.EqvGen.rel _ _ (by simpa using h)
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  constructor
  · intro h
    simpa using forward _ _ h
  · intro h
    induction h with
    | rel x y h => exact Relation.EqvGen.rel _ _ h
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

end A400778Research

namespace OMA.S_oeis_a400778

def indexedOldRelation {n : ℕ} (r : (Fin n × Bool) → (Fin n × Bool) → Prop) :
    CutIndex n → CutIndex n → Prop
  | Sum.inl a, Sum.inl b => r a b
  | _, _ => False

def oldBoundaryRelation {n k : ℕ} (hk : 1 ≤ k) (p : Placement n k)
    (a b : Fin n × Bool) : Prop := openConnected p (eastFlag hk a) (eastFlag hk b)

theorem oldRegion_cutFlag_iff {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (a b : CutIndex n) :
    oldRegionRelation p (cutFlag hk a) (cutFlag hk b) ↔
      indexedOldRelation (oldBoundaryRelation hk (restrictPlacement p)) a b := by
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      constructor
      · rintro ⟨f, g, hf, hg, h⟩
        have hf' : eastFlag hk a = f := prefixFlag_injective hf
        have hg' : eastFlag hk b = g := prefixFlag_injective hg
        subst f
        subst g
        exact h
      · intro h
        exact ⟨eastFlag hk a, eastFlag hk b, rfl, rfl, h⟩
    | inr b =>
      constructor
      · rintro ⟨f, g, _, hg, _⟩
        exact prefixFlag_ne_lastFlag g b hg.symm
      · exact False.elim
  | inr a =>
    cases b <;> constructor
    all_goals
      first
      | rintro ⟨f, g, hf, _, _⟩; exact prefixFlag_ne_lastFlag f a hf.symm
      | exact False.elim

def normalizedCutRelation {n : ℕ}
    (r : (Fin n × Bool) → (Fin n × Bool) → Prop) (q : Placement n 2)
    (a b : CutIndex n) : Prop :=
  indexedOldRelation r a b ∨
    openRelation q (cutFlag (k := 1) (by decide) a) (cutFlag (k := 1) (by decide) b)

theorem indexed_cut_connectivity {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (live : meetsCut (restrictPlacement p))
    (a b : CutIndex n) :
    openConnected p (cutFlag hk a) (cutFlag hk b) ↔
      Relation.EqvGen
        (normalizedCutRelation (oldBoundaryRelation hk (restrictPlacement p))
          (normalizePlacement p)) a b := by
  have h := cut_connectivity_reduced hk p live (cutEquiv hk a) (cutEquiv hk b)
  rw [A400778Research.eqvGen_equiv_iff (cutEquiv hk)] at h
  have hr : (fun x y => localCutRelation p (cutEquiv hk x) (cutEquiv hk y)) =
      normalizedCutRelation (oldBoundaryRelation hk (restrictPlacement p))
        (normalizePlacement p) := by
    funext x y
    apply propext
    simp only [localCutRelation, cutEquiv_val, normalizedCutRelation,
      oldRegion_cutFlag_iff hk, openRelation_cutFlag_iff hk]
  simpa only [cutEquiv_val, hr] using h

theorem openConnected_reaches_cut {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (live : meetsCut (restrictPlacement p))
    (f : Flag n (k + 1)) :
    ∃ b : CutIndex n, openConnected p f (cutFlag hk b) := by
  rcases flag_cases f with ⟨g, rfl⟩ | ⟨g, rfl⟩
  · obtain ⟨h, hh, hgh⟩ := live g
    refine ⟨Sum.inl (h.1.1.1, !h.2), ?_⟩
    rw [cutFlag, eastFlag_decode hk h hh]
    exact openConnected_prefix hk p hgh
  · exact ⟨Sum.inr g, Relation.EqvGen.refl _⟩

def finalIndex {n : ℕ} (b : Fin n × Bool) : CutIndex n :=
  Sum.inr (eastFlag (k := 1) (by decide) b)

theorem cutFlag_finalIndex {n k : ℕ} (hk : 1 ≤ k) (b : Fin n × Bool) :
    cutFlag hk (finalIndex b) = eastFlag (k := k + 1) (by omega) b := by
  simp [cutFlag, finalIndex, eastFlag, lastFlag]

theorem meetsCut_iff_indexed {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (live : meetsCut (restrictPlacement p)) :
    meetsCut p ↔ ∀ a : CutIndex n, ∃ b : Fin n × Bool,
      Relation.EqvGen
        (normalizedCutRelation (oldBoundaryRelation hk (restrictPlacement p))
          (normalizePlacement p)) a (finalIndex b) := by
  constructor
  · intro h a
    obtain ⟨g, hg, hag⟩ := h (cutFlag hk a)
    refine ⟨(g.1.1.1, !g.2), (indexed_cut_connectivity hk p live _ _).mp ?_⟩
    rw [cutFlag_finalIndex hk, eastFlag_decode (by omega) g hg]
    exact hag
  · intro h f
    obtain ⟨a, hfa⟩ := openConnected_reaches_cut hk p live f
    obtain ⟨b, hab⟩ := h a
    refine ⟨eastFlag (k := k + 1) (by omega) b, ?_, ?_⟩
    · simp only [midpoint_eastFlag]
    · have hab' := (indexed_cut_connectivity hk p live a (finalIndex b)).mpr hab
      rw [cutFlag_finalIndex hk] at hab'
      exact Relation.EqvGen.trans _ _ _ hfa hab'

theorem new_boundary_relation_iff {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (live : meetsCut (restrictPlacement p))
    (a b : Fin n × Bool) :
    oldBoundaryRelation (k := k + 1) (by omega) p a b ↔
      Relation.EqvGen
        (normalizedCutRelation (oldBoundaryRelation hk (restrictPlacement p))
          (normalizePlacement p)) (finalIndex a) (finalIndex b) := by
  have h := indexed_cut_connectivity hk p live (finalIndex a) (finalIndex b)
  simpa only [cutFlag_finalIndex, oldBoundaryRelation] using h


end OMA.S_oeis_a400778

/- Source: FullBoundary.lean -/

/-! Exact final single-loop test on the fixed finite boundary graph. -/

namespace OMA.S_oeis_a400778

def fullRelation {n k : ℕ} (p : Placement n k) (f g : Flag n k) : Prop :=
  alongArc f g ∨ atSide p f g

theorem openConnected_connected {n k : ℕ} (p : Placement n k) {f g : Flag n k}
    (h : openConnected p f g) : connected p f g := by
  exact Relation.EqvGen.mono (fun _ _ h => h.imp_right And.left) _ _ h

def closedBoundaryRelation {n k : ℕ} (p : Placement n (k + 1))
    (a b : CutBoundary n k) : Prop := fullRelation p a.val b.val

theorem fullRelation_expansion {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) {x y : Flag n (k + 1)} (h : fullRelation p x y) :
    A400778Research.expanded (oldRegionRelation p)
      (Subtype.val : CutBoundary n k → Flag n (k + 1)) (closedBoundaryRelation p) x y := by
  by_cases hc : (midpoint x).1 = 2 * (k + 1)
  · rcases h with harc | hside
    · have ho := openRelation_expansion hk p (Or.inl harc)
      rcases ho with ho | ⟨a, b, hab, rfl, rfl⟩
      · exact Or.inl ho
      · exact Or.inr ⟨a, b, hab.imp_right And.left, rfl, rfl⟩
    · have hx : 2 * k ≤ (midpoint x).1 := by omega
      have hy : 2 * k ≤ (midpoint y).1 := by rw [← hside.2.1]; exact hx
      exact Or.inr ⟨⟨x, hx⟩, ⟨y, hy⟩, Or.inr hside, rfl, rfl⟩
  · have hopen : openRelation p x y := h.imp_right (fun hs => ⟨hs, hc⟩)
    rcases openRelation_expansion hk p hopen with ho | ⟨a, b, hab, rfl, rfl⟩
    · exact Or.inl ho
    · exact Or.inr ⟨a, b, hab.imp_right And.left, rfl, rfl⟩

theorem connected_expansion_iff {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (x y : Flag n (k + 1)) :
    connected p x y ↔
      Relation.EqvGen (A400778Research.expanded (oldRegionRelation p)
        (Subtype.val : CutBoundary n k → Flag n (k + 1)) (closedBoundaryRelation p)) x y := by
  constructor
  · exact Relation.EqvGen.mono (fun _ _ h => fullRelation_expansion hk p h) _ _
  · intro h
    induction h with
    | rel x y h =>
      rcases h with ⟨f, g, rfl, rfl, hfg⟩ | ⟨a, b, hab, rfl, rfl⟩
      · exact openConnected_connected p (openConnected_prefix hk p hfg)
      · exact Relation.EqvGen.rel _ _ hab
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

def fullCutRelation {n k : ℕ} (p : Placement n (k + 1))
    (a b : CutBoundary n k) : Prop :=
  oldRegionRelation p a.val b.val ∨ fullRelation p a.val b.val

theorem full_cut_connectivity_reduced {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (live : meetsCut (restrictPlacement p))
    (a b : CutBoundary n k) :
    connected p a.val b.val ↔ Relation.EqvGen (fullCutRelation p) a b := by
  rw [connected_expansion_iff hk p]
  rw [A400778Research.boundary_connectivity_iff (oldRegion_covers_cut p live)]
  constructor
  · intro h
    induction h with
    | rel a b h =>
      rcases h with hold | hnew
      · rcases (oldRegion_eqvGen_iff p a.val b.val).mp hold with he | hr
        · have he' : a = b := Subtype.ext he
          subst b
          exact Relation.EqvGen.refl _
        · exact Relation.EqvGen.rel _ _ (Or.inl hr)
      · exact Relation.EqvGen.rel _ _ (Or.inr hnew)
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · apply Relation.EqvGen.mono
    intro a b h
    rcases h with h | h
    · exact Or.inl (Relation.EqvGen.rel _ _ h)
    · exact Or.inr h

def normalizedFullCutRelation {n : ℕ}
    (r : (Fin n × Bool) → (Fin n × Bool) → Prop) (q : Placement n 2)
    (a b : CutIndex n) : Prop :=
  indexedOldRelation r a b ∨
    fullRelation q (cutFlag (k := 1) (by decide) a) (cutFlag (k := 1) (by decide) b)

theorem indexed_full_connectivity {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (live : meetsCut (restrictPlacement p))
    (a b : CutIndex n) :
    connected p (cutFlag hk a) (cutFlag hk b) ↔
      Relation.EqvGen
        (normalizedFullCutRelation (oldBoundaryRelation hk (restrictPlacement p))
          (normalizePlacement p)) a b := by
  have h := full_cut_connectivity_reduced hk p live (cutEquiv hk a) (cutEquiv hk b)
  rw [A400778Research.eqvGen_equiv_iff (cutEquiv hk)] at h
  have hr : (fun x y => fullCutRelation p (cutEquiv hk x) (cutEquiv hk y)) =
      normalizedFullCutRelation (oldBoundaryRelation hk (restrictPlacement p))
        (normalizePlacement p) := by
    funext x y
    apply propext
    simp only [fullCutRelation, cutEquiv_val, normalizedFullCutRelation,
      oldRegion_cutFlag_iff hk, fullRelation, alongArc_cutFlag_iff hk, atSide_cutFlag_iff hk]
  simpa only [cutEquiv_val, hr] using h

theorem singleLoop_iff_indexed {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (p : Placement n (k + 1)) :
    singleLoop p ↔ meetsCut (restrictPlacement p) ∧
      ∀ a b : CutIndex n, Relation.EqvGen
        (normalizedFullCutRelation (oldBoundaryRelation hk (restrictPlacement p))
          (normalizePlacement p)) a b := by
  constructor
  · intro h
    have live := singleLoop_prefix_meetsCut hk p h
    exact ⟨live, fun a b => (indexed_full_connectivity hk p live a b).mp
      (h.2 (cutFlag hk a) (cutFlag hk b))⟩
  · rintro ⟨live, h⟩
    refine ⟨⟨(((⟨0, by omega⟩, ⟨0, by omega⟩), 0), false)⟩, ?_⟩
    intro f g
    obtain ⟨a, hfa⟩ := openConnected_reaches_cut hk p live f
    obtain ⟨b, hgb⟩ := openConnected_reaches_cut hk p live g
    exact Relation.EqvGen.trans _ _ _ (openConnected_connected p hfa)
      (Relation.EqvGen.trans _ _ _ ((indexed_full_connectivity hk p live a b).mpr (h a b))
        (Relation.EqvGen.symm _ _ (openConnected_connected p hgb)))


end OMA.S_oeis_a400778

/- Source: ColumnAlgorithm.lean -/

/-!
Executable endpoint splicing for one literal column. The finite certificates
are kept separately. Relating this algorithm to arbitrary full placements is
an additional theorem, not a definition of the original mirror count.
-/

namespace A400778Research

abbrev EndPairs := List (ℕ × ℕ)

def partner : EndPairs → ℕ → Option ℕ
  | [], _ => none
  | (a, b) :: rest, x =>
    if x = a then some b else if x = b then some a else partner rest x

def splice (pairs : EndPairs) (a b : ℕ) : Option EndPairs := do
  let x ← partner pairs a
  let y ← partner pairs b
  if x = b then none else
    some ((x, y) :: pairs.filter (fun p =>
      p.1 != a && p.2 != a && p.1 != b && p.2 != b))

def operations (n : ℕ) (first : Bool) (mask : ℕ) : EndPairs :=
  let old := if first then 0 else 2 * n
  let west := (List.range n).flatMap fun r =>
    let p := old + 8 * r
    if first then [(p + 6, p + 5)] else
    if mask.testBit r then [(2 * r, 2 * r + 1), (p + 6, p + 5)] else
      [(2 * r, p + 5), (2 * r + 1, p + 6)]
  let border := [(old, old + 7), (old + 8 * (n - 1) + 4, old + 8 * (n - 1) + 3)]
  let vertical := (List.range (n - 1)).flatMap fun r =>
    let p := old + 8 * r
    let q := old + 8 * (r + 1)
    if mask.testBit ((if first then 0 else n) + r) then
      [(p + 4, p + 3), (q, q + 7)] else [(p + 4, q), (p + 3, q + 7)]
  west ++ border ++ vertical

def initialPairs (n : ℕ) (state : Option (List ℕ)) : EndPairs :=
  let old := if state.isNone then 0 else 2 * n
  let past := match state with
    | none => []
    | some s => (List.range (2 * n)).filterMap fun i =>
      let j := s.getD i 0
      if i < j then some (i, j) else none
  past ++ (List.range n).flatMap (fun r => (List.range 4).map fun a =>
    (old + 8 * r + 2 * a, old + 8 * r + 2 * a + 1))

def column (n : ℕ) (state : Option (List ℕ)) (mask : ℕ) : Option (List ℕ) := do
  let old := if state.isNone then 0 else 2 * n
  let pairs ← (operations n state.isNone mask).foldl
    (fun acc ab => acc.bind (fun pairs => splice pairs ab.1 ab.2))
    (some (initialPairs n state))
  (List.range (2 * n)).mapM fun i => do
    let mate ← partner pairs (old + 8 * (i / 2) + if i % 2 = 0 then 1 else 2)
    pure ((mate - old) / 8 * 2 + if (mate - old) % 8 = 1 then 0 else 1)

end A400778Research

/- Source: GraphCertificates.lean -/

/-! Kernel-checkable finite graph connectivity certificates.  A certificate
contains a component representative and a decreasing-rank forest.  Both
directions of the connectivity claim are proved, not assumed. -/

namespace A400778Research

structure ComponentForest (α : Type*) where
  root : α → α
  parent : α → α
  rank : α → ℕ

def ComponentForest.Valid {α : Type*} (c : ComponentForest α) (r : α → α → Prop) : Prop :=
  (∀ a b, r a b → c.root a = c.root b) ∧
    ∀ a, a = c.root a ∨
      ((r a (c.parent a) ∨ r (c.parent a) a) ∧
        c.root (c.parent a) = c.root a ∧ c.rank (c.parent a) < c.rank a)

theorem ComponentForest.connected_root {α : Type*} (c : ComponentForest α)
    {r : α → α → Prop} (valid : c.Valid r) (a : α) :
    Relation.EqvGen r a (c.root a) := by
  have aux : ∀ m, ∀ a : α, c.rank a = m → Relation.EqvGen r a (c.root a) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro a ha
      rcases valid.2 a with hroot | ⟨hedge, hp, hrank⟩
      · rw [← hroot]
        exact Relation.EqvGen.refl _
      · have step : Relation.EqvGen r a (c.parent a) := by
          rcases hedge with h | h
          · exact Relation.EqvGen.rel _ _ h
          · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h)
        have rest := ih (c.rank (c.parent a)) (by omega) (c.parent a) rfl
        rw [hp] at rest
        exact Relation.EqvGen.trans _ _ _ step rest
  exact aux (c.rank a) a rfl

theorem ComponentForest.connected_iff {α : Type*} (c : ComponentForest α)
    {r : α → α → Prop} (valid : c.Valid r) (a b : α) :
    Relation.EqvGen r a b ↔ c.root a = c.root b := by
  constructor
  · intro h
    induction h with
    | rel a b h => exact valid.1 a b h
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b d _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    have ha := c.connected_root valid a
    have hb := c.connected_root valid b
    rw [← h] at hb
    exact Relation.EqvGen.trans _ _ _ ha (Relation.EqvGen.symm _ _ hb)

def edgeRelation {N : ℕ} (edges : List (ℕ × ℕ)) (a b : Fin N) : Prop :=
  (a.val, b.val) ∈ edges ∨ (b.val, a.val) ∈ edges

instance {N : ℕ} (edges : List (ℕ × ℕ)) (a b : Fin N) :
    Decidable (edgeRelation edges a b) := inferInstanceAs (Decidable (_ ∨ _))

def finLookup {N : ℕ} (xs : List ℕ) (a : Fin N) : Fin N :=
  ⟨xs.getD a.val a.val % N, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩

def listForest {N : ℕ} (roots parents ranks : List ℕ) : ComponentForest (Fin N) :=
  ⟨finLookup roots, finLookup parents, fun a => ranks.getD a.val 0⟩

/-- The first conjunct checks edges once each, rather than every ordered pair
of vertices. Modulo indexing is safe even for a malformed input certificate:
the theorem only concludes connectivity when all checks succeed. -/
def validListForest {N : ℕ} (edges : List (ℕ × ℕ)) (c : ComponentForest (Fin N)) : Prop :=
  (∀ ab ∈ edges, ∀ (ha : ab.1 < N) (hb : ab.2 < N),
    c.root ⟨ab.1, ha⟩ = c.root ⟨ab.2, hb⟩) ∧
  ∀ a, a = c.root a ∨
    (edgeRelation edges a (c.parent a) ∧
      c.root (c.parent a) = c.root a ∧ c.rank (c.parent a) < c.rank a)

theorem validListForest_sound {N : ℕ} (edges : List (ℕ × ℕ))
    (c : ComponentForest (Fin N)) (valid : validListForest edges c) :
    c.Valid (edgeRelation edges) := by
  constructor
  · intro a b h
    rcases h with h | h
    · exact valid.1 (a.val, b.val) h a.isLt b.isLt
    · exact (valid.1 (b.val, a.val) h b.isLt a.isLt).symm
  · intro a
    rcases valid.2 a with h | ⟨he, hp, hr⟩
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl he, hp, hr⟩


end A400778Research

/- Source: GeometricEncoding.lean -/

/-! Computable numeric coordinates for the fixed literal cut graph. -/

namespace OMA.S_oeis_a400778

def boolFinTwo : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i.val == 1
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

def endNumberEquiv (n : ℕ) : (Fin n × Bool) ≃ Fin (2 * n) :=
  ((Equiv.prodCongr (Equiv.refl _) boolFinTwo).trans finProdFinEquiv).trans
    (finCongr (by omega))

def flagNumberEquiv (n : ℕ) : Flag n 1 ≃ Fin (8 * n) :=
  ((Equiv.prodCongr
    ((Equiv.prodCongr (Equiv.prodUnique (Fin n) (Fin 1)) (Equiv.refl (Fin 4))).trans
      finProdFinEquiv) boolFinTwo).trans finProdFinEquiv).trans
        (finCongr (by omega))

def cutNumberEquiv (n : ℕ) : CutIndex n ≃ Fin (10 * n) :=
  ((Equiv.sumCongr (endNumberEquiv n) (flagNumberEquiv n)).trans finSumFinEquiv).trans
    (finCongr (by omega))

def numericCutFlag (n : ℕ) (a : Fin (10 * n)) : Flag n 2 :=
  cutFlag (k := 1) (by decide) ((cutNumberEquiv n).symm a)

/-- The mask records the n old/new interfaces, followed by the n-1 vertical
sides inside the new column. It places no mirrors in the discarded old interior. -/
def stepChoice (n mask : ℕ) : Placement n 2 :=
  ⟨(internalSides n 2).filter (fun p =>
      (p.1 = 2 ∧ mask.testBit (p.2 / 2)) ∨
      (p.1 = 3 ∧ mask.testBit (n + (p.2 / 2 - 1)))),
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩

def firstChoice (n mask : ℕ) : Placement n 1 :=
  ⟨(internalSides n 1).filter (fun p => mask.testBit (p.2 / 2 - 1)),
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩

def primitiveEdges (n mask : ℕ) : List (ℕ × ℕ) :=
  A400778Research.initialPairs n (some []) ++ A400778Research.operations n false mask

def primitiveGraph (n mask : ℕ) (a b : Fin (10 * n)) : Prop :=
  openRelation (stepChoice n mask) (numericCutFlag n a) (numericCutFlag n b)

instance (n mask : ℕ) (a b : Fin (10 * n)) : Decidable (primitiveGraph n mask a b) := by
  unfold primitiveGraph openRelation atSide alongArc
  infer_instance

theorem endNumberEquiv_val {n : ℕ} (b : Fin n × Bool) :
    (endNumberEquiv n b).val = 2 * b.1.val + if b.2 then 1 else 0 := by
  cases b with
  | mk r b => cases b <;> simp [endNumberEquiv, boolFinTwo, finProdFinEquiv] <;> omega

theorem flagNumberEquiv_val {n : ℕ} (f : Flag n 1) :
    (flagNumberEquiv n f).val = 8 * f.1.1.1.val + 2 * f.1.2.val + if f.2 then 1 else 0 := by
  rcases f with ⟨⟨⟨r, c⟩, a⟩, e⟩
  cases e <;> simp [flagNumberEquiv, boolFinTwo, finProdFinEquiv] <;> omega


end OMA.S_oeis_a400778

/- Source: PrimitiveBatched4.lean; four independent kernel-checked batches -/

namespace OMA.S_oeis_a400778
open A400778Research

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem primitive_from_upper {n mask : ℕ}
    (upper : ∀ a b : Fin (10 * n), a ≤ b →
      (primitiveGraph n mask a b ↔ edgeRelation (primitiveEdges n mask) a b)) :
    ∀ a b : Fin (10 * n),
      primitiveGraph n mask a b ↔ edgeRelation (primitiveEdges n mask) a b := by
  intro a b
  by_cases hab : a ≤ b
  · exact upper a b hab
  · have hba : b ≤ a := (le_total a b).resolve_left hab
    constructor
    · intro h
      have h' := (upper b a hba).mp (openRelation_symmetric (stepChoice n mask) h)
      exact h'.elim Or.inr Or.inl
    · intro h
      apply openRelation_symmetric (stepChoice n mask)
      exact (upper b a hba).mpr (h.elim Or.inr Or.inl)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private theorem pg4_block0 : ∀ mask : Fin 32, ∀ a b : Fin 40, a ≤ b →
    (primitiveGraph 4 (0 + mask.val) a b ↔ edgeRelation (primitiveEdges 4 (0 + mask.val)) a b) := by
  intro mask
  fin_cases mask <;> decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private theorem pg4_block1 : ∀ mask : Fin 32, ∀ a b : Fin 40, a ≤ b →
    (primitiveGraph 4 (32 + mask.val) a b ↔ edgeRelation (primitiveEdges 4 (32 + mask.val)) a b) := by
  intro mask
  fin_cases mask <;> decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private theorem pg4_block2 : ∀ mask : Fin 32, ∀ a b : Fin 40, a ≤ b →
    (primitiveGraph 4 (64 + mask.val) a b ↔ edgeRelation (primitiveEdges 4 (64 + mask.val)) a b) := by
  intro mask
  fin_cases mask <;> decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private theorem pg4_block3 : ∀ mask : Fin 32, ∀ a b : Fin 40, a ≤ b →
    (primitiveGraph 4 (96 + mask.val) a b ↔ edgeRelation (primitiveEdges 4 (96 + mask.val)) a b) := by
  intro mask
  fin_cases mask <;> decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
theorem primitive_graph_4 : ∀ mask : Fin 128, ∀ a b : Fin 40,
    primitiveGraph 4 mask.val a b ↔ edgeRelation (primitiveEdges 4 mask.val) a b := by
  intro mask
  apply primitive_from_upper (n := 4) (mask := mask.val)
  fin_cases mask
  · exact pg4_block0 0
  · exact pg4_block0 1
  · exact pg4_block0 2
  · exact pg4_block0 3
  · exact pg4_block0 4
  · exact pg4_block0 5
  · exact pg4_block0 6
  · exact pg4_block0 7
  · exact pg4_block0 8
  · exact pg4_block0 9
  · exact pg4_block0 10
  · exact pg4_block0 11
  · exact pg4_block0 12
  · exact pg4_block0 13
  · exact pg4_block0 14
  · exact pg4_block0 15
  · exact pg4_block0 16
  · exact pg4_block0 17
  · exact pg4_block0 18
  · exact pg4_block0 19
  · exact pg4_block0 20
  · exact pg4_block0 21
  · exact pg4_block0 22
  · exact pg4_block0 23
  · exact pg4_block0 24
  · exact pg4_block0 25
  · exact pg4_block0 26
  · exact pg4_block0 27
  · exact pg4_block0 28
  · exact pg4_block0 29
  · exact pg4_block0 30
  · exact pg4_block0 31
  · exact pg4_block1 0
  · exact pg4_block1 1
  · exact pg4_block1 2
  · exact pg4_block1 3
  · exact pg4_block1 4
  · exact pg4_block1 5
  · exact pg4_block1 6
  · exact pg4_block1 7
  · exact pg4_block1 8
  · exact pg4_block1 9
  · exact pg4_block1 10
  · exact pg4_block1 11
  · exact pg4_block1 12
  · exact pg4_block1 13
  · exact pg4_block1 14
  · exact pg4_block1 15
  · exact pg4_block1 16
  · exact pg4_block1 17
  · exact pg4_block1 18
  · exact pg4_block1 19
  · exact pg4_block1 20
  · exact pg4_block1 21
  · exact pg4_block1 22
  · exact pg4_block1 23
  · exact pg4_block1 24
  · exact pg4_block1 25
  · exact pg4_block1 26
  · exact pg4_block1 27
  · exact pg4_block1 28
  · exact pg4_block1 29
  · exact pg4_block1 30
  · exact pg4_block1 31
  · exact pg4_block2 0
  · exact pg4_block2 1
  · exact pg4_block2 2
  · exact pg4_block2 3
  · exact pg4_block2 4
  · exact pg4_block2 5
  · exact pg4_block2 6
  · exact pg4_block2 7
  · exact pg4_block2 8
  · exact pg4_block2 9
  · exact pg4_block2 10
  · exact pg4_block2 11
  · exact pg4_block2 12
  · exact pg4_block2 13
  · exact pg4_block2 14
  · exact pg4_block2 15
  · exact pg4_block2 16
  · exact pg4_block2 17
  · exact pg4_block2 18
  · exact pg4_block2 19
  · exact pg4_block2 20
  · exact pg4_block2 21
  · exact pg4_block2 22
  · exact pg4_block2 23
  · exact pg4_block2 24
  · exact pg4_block2 25
  · exact pg4_block2 26
  · exact pg4_block2 27
  · exact pg4_block2 28
  · exact pg4_block2 29
  · exact pg4_block2 30
  · exact pg4_block2 31
  · exact pg4_block3 0
  · exact pg4_block3 1
  · exact pg4_block3 2
  · exact pg4_block3 3
  · exact pg4_block3 4
  · exact pg4_block3 5
  · exact pg4_block3 6
  · exact pg4_block3 7
  · exact pg4_block3 8
  · exact pg4_block3 9
  · exact pg4_block3 10
  · exact pg4_block3 11
  · exact pg4_block3 12
  · exact pg4_block3 13
  · exact pg4_block3 14
  · exact pg4_block3 15
  · exact pg4_block3 16
  · exact pg4_block3 17
  · exact pg4_block3 18
  · exact pg4_block3 19
  · exact pg4_block3 20
  · exact pg4_block3 21
  · exact pg4_block3 22
  · exact pg4_block3 23
  · exact pg4_block3 24
  · exact pg4_block3 25
  · exact pg4_block3 26
  · exact pg4_block3 27
  · exact pg4_block3 28
  · exact pg4_block3 29
  · exact pg4_block3 30
  · exact pg4_block3 31

end OMA.S_oeis_a400778

/- Source: StateData.lean -/

namespace A400778Research

def states2 : List (List ℕ) :=
  [[1, 0, 3, 2],
    [2, 3, 0, 1]]

def tags2 : List (List (Option ℕ)) :=
  [[some 1, none, none, none, some 0, none, none, none],
    [some 0, some 1, some 1, none, some 1, some 0, some 0, none]]

def firstTags2 : List (Option ℕ) := [some 1, some 0]


def states3 : List (List ℕ) :=
  [[1, 0, 3, 2, 5, 4],
    [1, 0, 4, 5, 2, 3],
    [2, 3, 0, 1, 5, 4],
    [2, 4, 0, 5, 1, 3],
    [5, 3, 4, 1, 2, 0],
    [5, 4, 3, 2, 1, 0]]

def tags3 : List (List (Option ℕ)) :=
  [[some 3, none, none, none, none, none, none, none, some 1, none, none, none, none, none, none, none, some 2, none, none, none, none, none, none, none, some 0, none, none, none, none, none, none, none],
    [some 2, none, some 3, none, some 3, none, none, none, some 0, none, some 1, none, some 1, none, none, none, some 3, none, some 2, none, some 2, none, none, none, some 1, none, some 0, none, some 0, none, none, none],
    [some 1, some 3, some 3, none, none, none, none, none, some 3, some 1, some 1, none, none, none, none, none, some 0, some 2, some 2, none, none, none, none, none, some 2, some 0, some 0, none, none, none, none, none],
    [some 4, some 2, some 5, some 3, some 1, some 3, some 3, none, some 5, some 0, some 4, some 1, some 3, some 1, some 1, none, some 5, some 3, some 4, some 2, some 0, some 2, some 2, none, some 4, some 1, some 5, some 0, some 2, some 0, some 0, none],
    [some 0, some 2, some 5, some 3, some 1, some 3, some 3, none, some 2, some 0, some 4, some 1, some 3, some 1, some 1, none, some 1, some 3, some 4, some 2, some 0, some 2, some 2, none, some 3, some 1, some 5, some 0, some 2, some 0, some 0, none],
    [some 5, some 3, none, none, some 3, none, none, none, some 4, some 1, none, none, some 1, none, none, none, some 4, some 2, none, none, some 2, none, none, none, some 5, some 0, none, none, some 0, none, none, none]]

def firstTags3 : List (Option ℕ) := [some 3, some 1, some 2, some 0]


def states4 : List (List ℕ) :=
  [[1, 0, 3, 2, 5, 4, 7, 6],
    [1, 0, 3, 2, 6, 7, 4, 5],
    [1, 0, 4, 5, 2, 3, 7, 6],
    [1, 0, 4, 6, 2, 7, 3, 5],
    [1, 0, 7, 5, 6, 3, 4, 2],
    [1, 0, 7, 6, 5, 4, 3, 2],
    [2, 3, 0, 1, 5, 4, 7, 6],
    [2, 3, 0, 1, 6, 7, 4, 5],
    [2, 4, 0, 5, 1, 3, 7, 6],
    [2, 4, 0, 6, 1, 7, 3, 5],
    [2, 7, 0, 5, 6, 3, 4, 1],
    [2, 7, 0, 6, 5, 4, 3, 1],
    [5, 3, 4, 1, 2, 0, 7, 6],
    [5, 3, 7, 1, 6, 0, 4, 2],
    [5, 4, 3, 2, 1, 0, 7, 6],
    [5, 4, 7, 6, 1, 0, 3, 2],
    [5, 7, 3, 2, 6, 0, 4, 1],
    [5, 7, 4, 6, 2, 0, 3, 1],
    [6, 3, 4, 1, 2, 7, 0, 5],
    [6, 3, 7, 1, 5, 4, 0, 2],
    [6, 4, 3, 2, 1, 7, 0, 5],
    [6, 4, 7, 5, 1, 3, 0, 2],
    [6, 7, 3, 2, 5, 4, 0, 1],
    [6, 7, 4, 5, 2, 3, 0, 1]]

def tags4 : List (List (Option ℕ)) :=
  [[some 9, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 7, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 1, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 8, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 2, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 6, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 0, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none],
    [some 8, none, none, none, some 9, none, none, none, some 9, none, none, none, none, none, none, none, some 2, none, none, none, some 3, none, none, none, some 3, none, none, none, none, none, none, none, some 6, none, none, none, some 7, none, none, none, some 7, none, none, none, none, none, none, none, some 0, none, none, none, some 1, none, none, none, some 1, none, none, none, none, none, none, none, some 9, none, none, none, some 8, none, none, none, some 8, none, none, none, none, none, none, none, some 3, none, none, none, some 2, none, none, none, some 2, none, none, none, none, none, none, none, some 7, none, none, none, some 6, none, none, none, some 6, none, none, none, none, none, none, none, some 1, none, none, none, some 0, none, none, none, some 0, none, none, none, none, none, none, none],
    [some 7, none, some 9, none, some 9, none, none, none, none, none, none, none, none, none, none, none, some 1, none, some 3, none, some 3, none, none, none, none, none, none, none, none, none, none, none, some 9, none, some 7, none, some 7, none, none, none, none, none, none, none, none, none, none, none, some 3, none, some 1, none, some 1, none, none, none, none, none, none, none, none, none, none, none, some 6, none, some 8, none, some 8, none, none, none, none, none, none, none, none, none, none, none, some 0, none, some 2, none, some 2, none, none, none, none, none, none, none, none, none, none, none, some 8, none, some 6, none, some 6, none, none, none, none, none, none, none, none, none, none, none, some 2, none, some 0, none, some 0, none, none, none, none, none, none, none, none, none, none, none],
    [some 10, none, some 8, none, some 11, none, some 9, none, some 7, none, some 9, none, some 9, none, none, none, some 4, none, some 2, none, some 5, none, some 3, none, some 1, none, some 3, none, some 3, none, none, none, some 11, none, some 6, none, some 10, none, some 7, none, some 9, none, some 7, none, some 7, none, none, none, some 5, none, some 0, none, some 4, none, some 1, none, some 3, none, some 1, none, some 1, none, none, none, some 11, none, some 9, none, some 10, none, some 8, none, some 6, none, some 8, none, some 8, none, none, none, some 5, none, some 3, none, some 4, none, some 2, none, some 0, none, some 2, none, some 2, none, none, none, some 10, none, some 7, none, some 11, none, some 6, none, some 8, none, some 6, none, some 6, none, none, none, some 4, none, some 1, none, some 5, none, some 0, none, some 2, none, some 0, none, some 0, none, none, none],
    [some 6, none, some 8, none, some 11, none, some 9, none, some 7, none, some 9, none, some 9, none, none, none, some 0, none, some 2, none, some 5, none, some 3, none, some 1, none, some 3, none, some 3, none, none, none, some 8, none, some 6, none, some 10, none, some 7, none, some 9, none, some 7, none, some 7, none, none, none, some 2, none, some 0, none, some 4, none, some 1, none, some 3, none, some 1, none, some 1, none, none, none, some 7, none, some 9, none, some 10, none, some 8, none, some 6, none, some 8, none, some 8, none, none, none, some 1, none, some 3, none, some 4, none, some 2, none, some 0, none, some 2, none, some 2, none, none, none, some 9, none, some 7, none, some 11, none, some 6, none, some 8, none, some 6, none, some 6, none, none, none, some 3, none, some 1, none, some 5, none, some 0, none, some 2, none, some 0, none, some 0, none, none, none],
    [some 11, none, some 9, none, none, none, none, none, some 9, none, none, none, none, none, none, none, some 5, none, some 3, none, none, none, none, none, some 3, none, none, none, none, none, none, none, some 10, none, some 7, none, none, none, none, none, some 7, none, none, none, none, none, none, none, some 4, none, some 1, none, none, none, none, none, some 1, none, none, none, none, none, none, none, some 10, none, some 8, none, none, none, none, none, some 8, none, none, none, none, none, none, none, some 4, none, some 2, none, none, none, none, none, some 2, none, none, none, none, none, none, none, some 11, none, some 6, none, none, none, none, none, some 6, none, none, none, none, none, none, none, some 5, none, some 0, none, none, none, none, none, some 0, none, none, none, none, none, none, none],
    [some 3, some 9, some 9, none, none, none, none, none, none, none, none, none, none, none, none, none, some 9, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, none, none, some 1, some 7, some 7, none, none, none, none, none, none, none, none, none, none, none, none, none, some 7, some 1, some 1, none, none, none, none, none, none, none, none, none, none, none, none, none, some 2, some 8, some 8, none, none, none, none, none, none, none, none, none, none, none, none, none, some 8, some 2, some 2, none, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 6, some 6, none, none, none, none, none, none, none, none, none, none, none, none, none, some 6, some 0, some 0, none, none, none, none, none, none, none, none, none, none, none, none, none],
    [some 2, some 8, some 8, none, some 3, some 9, some 9, none, some 3, some 9, some 9, none, none, none, none, none, some 8, some 2, some 2, none, some 9, some 3, some 3, none, some 9, some 3, some 3, none, none, none, none, none, some 0, some 6, some 6, none, some 1, some 7, some 7, none, some 1, some 7, some 7, none, none, none, none, none, some 6, some 0, some 0, none, some 7, some 1, some 1, none, some 7, some 1, some 1, none, none, none, none, none, some 3, some 9, some 9, none, some 2, some 8, some 8, none, some 2, some 8, some 8, none, none, none, none, none, some 9, some 3, some 3, none, some 8, some 2, some 2, none, some 8, some 2, some 2, none, none, none, none, none, some 1, some 7, some 7, none, some 0, some 6, some 6, none, some 0, some 6, some 6, none, none, none, none, none, some 7, some 1, some 1, none, some 6, some 0, some 0, none, some 6, some 0, some 0, none, none, none, none, none],
    [some 18, some 7, some 20, some 9, some 3, some 9, some 9, none, none, none, none, none, none, none, none, none, some 20, some 1, some 18, some 3, some 9, some 3, some 3, none, none, none, none, none, none, none, none, none, some 20, some 9, some 18, some 7, some 1, some 7, some 7, none, none, none, none, none, none, none, none, none, some 18, some 3, some 20, some 1, some 7, some 1, some 1, none, none, none, none, none, none, none, none, none, some 12, some 6, some 14, some 8, some 2, some 8, some 8, none, none, none, none, none, none, none, none, none, some 14, some 0, some 12, some 2, some 8, some 2, some 2, none, none, none, none, none, none, none, none, none, some 14, some 8, some 12, some 6, some 0, some 6, some 6, none, none, none, none, none, none, none, none, none, some 12, some 2, some 14, some 0, some 6, some 0, some 0, none, none, none, none, none, none, none, none, none],
    [some 23,some 10,some 21,some 8,some 17,some 11,some 15,some 9,some 18,some 7,some 20,some 9,some 3,some 9,some 9,none,some 21,some 4,some 23,some 2,some 15,some 5,some 17,some 3,some 20,some 1,some 18,some 3,some 9,some 3,some 3,none,some 22,some 11,some 19,some 6,some 16,some 10,some 13,some 7,some 20,some 9,some 18,some 7,some 1,some 7,some 7,none,some 19,some 5,some 22,some 0,some 13,some 4,some 16,some 1,some 18,some 3,some 20,some 1,some 7,some 1,some 1,none,some 17,some 11,some 15,some 9,some 23,some 10,some 21,some 8,some 12,some 6,some 14,some 8,some 2,some 8,some 8,none,some 15,some 5,some 17,some 3,some 21,some 4,some 23,some 2,some 14,some 0,some 12,some 2,some 8,some 2,some 2,none,some 16,some 10,some 13,some 7,some 22,some 11,some 19,some 6,some 14,some 8,some 12,some 6,some 0,some 6,some 6,none,some 13,some 4,some 16,some 1,some 19,some 5,some 22,some 0,some 12,some 2,some 14,some 0,some 6,some 0,some 0,none],
    [some 12,some 6,some 14,some 8,some 17,some 11,some 15,some 9,some 18,some 7,some 20,some 9,some 3,some 9,some 9,none,some 14,some 0,some 12,some 2,some 15,some 5,some 17,some 3,some 20,some 1,some 18,some 3,some 9,some 3,some 3,none,some 14,some 8,some 12,some 6,some 16,some 10,some 13,some 7,some 20,some 9,some 18,some 7,some 1,some 7,some 7,none,some 12,some 2,some 14,some 0,some 13,some 4,some 16,some 1,some 18,some 3,some 20,some 1,some 7,some 1,some 1,none,some 18,some 7,some 20,some 9,some 23,some 10,some 21,some 8,some 12,some 6,some 14,some 8,some 2,some 8,some 8,none,some 20,some 1,some 18,some 3,some 21,some 4,some 23,some 2,some 14,some 0,some 12,some 2,some 8,some 2,some 2,none,some 20,some 9,some 18,some 7,some 22,some 11,some 19,some 6,some 14,some 8,some 12,some 6,some 0,some 6,some 6,none,some 18,some 3,some 20,some 1,some 19,some 5,some 22,some 0,some 12,some 2,some 14,some 0,some 6,some 0,some 0,none],
    [some 17, some 11, some 15, some 9, none, none, none, none, some 3, some 9, some 9, none, none, none, none, none, some 15, some 5, some 17, some 3, none, none, none, none, some 9, some 3, some 3, none, none, none, none, none, some 16, some 10, some 13, some 7, none, none, none, none, some 1, some 7, some 7, none, none, none, none, none, some 13, some 4, some 16, some 1, none, none, none, none, some 7, some 1, some 1, none, none, none, none, none, some 23, some 10, some 21, some 8, none, none, none, none, some 2, some 8, some 8, none, none, none, none, none, some 21, some 4, some 23, some 2, none, none, none, none, some 8, some 2, some 2, none, none, none, none, none, some 22, some 11, some 19, some 6, none, none, none, none, some 0, some 6, some 6, none, none, none, none, none, some 19, some 5, some 22, some 0, none, none, none, none, some 6, some 0, some 0, none, none, none, none, none],
    [some 1, some 7, some 20, some 9, some 3, some 9, some 9, none, none, none, none, none, none, none, none, none, some 7, some 1, some 18, some 3, some 9, some 3, some 3, none, none, none, none, none, none, none, none, none, some 3, some 9, some 18, some 7, some 1, some 7, some 7, none, none, none, none, none, none, none, none, none, some 9, some 3, some 20, some 1, some 7, some 1, some 1, none, none, none, none, none, none, none, none, none, some 0, some 6, some 14, some 8, some 2, some 8, some 8, none, none, none, none, none, none, none, none, none, some 6, some 0, some 12, some 2, some 8, some 2, some 2, none, none, none, none, none, none, none, none, none, some 2, some 8, some 12, some 6, some 0, some 6, some 6, none, none, none, none, none, none, none, none, none, some 8, some 2, some 14, some 0, some 6, some 0, some 0, none, none, none, none, none, none, none, none, none],
    [some 0,some 6,some 14,some 8,some 5,some 11,some 15,some 9,some 1,some 7,some 20,some 9,some 3,some 9,some 9,none,some 6,some 0,some 12,some 2,some 11,some 5,some 17,some 3,some 7,some 1,some 18,some 3,some 9,some 3,some 3,none,some 2,some 8,some 12,some 6,some 4,some 10,some 13,some 7,some 3,some 9,some 18,some 7,some 1,some 7,some 7,none,some 8,some 2,some 14,some 0,some 10,some 4,some 16,some 1,some 9,some 3,some 20,some 1,some 7,some 1,some 1,none,some 1,some 7,some 20,some 9,some 4,some 10,some 21,some 8,some 0,some 6,some 14,some 8,some 2,some 8,some 8,none,some 7,some 1,some 18,some 3,some 10,some 4,some 23,some 2,some 6,some 0,some 12,some 2,some 8,some 2,some 2,none,some 3,some 9,some 18,some 7,some 5,some 11,some 19,some 6,some 2,some 8,some 12,some 6,some 0,some 6,some 6,none,some 9,some 3,some 20,some 1,some 11,some 5,some 22,some 0,some 8,some 2,some 14,some 0,some 6,some 0,some 0,none],
    [some 20, some 9, none, none, some 9, none, none, none, none, none, none, none, none, none, none, none, some 18, some 3, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, some 18, some 7, none, none, some 7, none, none, none, none, none, none, none, none, none, none, none, some 20, some 1, none, none, some 1, none, none, none, none, none, none, none, none, none, none, none, some 14, some 8, none, none, some 8, none, none, none, none, none, none, none, none, none, none, none, some 12, some 2, none, none, some 2, none, none, none, none, none, none, none, none, none, none, none, some 12, some 6, none, none, some 6, none, none, none, none, none, none, none, none, none, none, none, some 14, some 0, none, none, some 0, none, none, none, none, none, none, none, none, none, none, none],
    [some 22, some 11, some 20, some 9, some 11, none, some 9, none, some 20, some 9, none, none, some 9, none, none, none, some 19, some 5, some 18, some 3, some 5, none, some 3, none, some 18, some 3, none, none, some 3, none, none, none, some 23, some 10, some 18, some 7, some 10, none, some 7, none, some 18, some 7, none, none, some 7, none, none, none, some 21, some 4, some 20, some 1, some 4, none, some 1, none, some 20, some 1, none, none, some 1, none, none, none, some 16, some 10, some 14, some 8, some 10, none, some 8, none, some 14, some 8, none, none, some 8, none, none, none, some 13, some 4, some 12, some 2, some 4, none, some 2, none, some 12, some 2, none, none, some 2, none, none, none, some 17, some 11, some 12, some 6, some 11, none, some 6, none, some 12, some 6, none, none, some 6, none, none, none, some 15, some 5, some 14, some 0, some 5, none, some 0, none, some 14, some 0, none, none, some 0, none, none, none],
    [some 14, some 8, none, none, some 15, some 9, none, none, some 20, some 9, none, none, some 9, none, none, none, some 12, some 2, none, none, some 17, some 3, none, none, some 18, some 3, none, none, some 3, none, none, none, some 12, some 6, none, none, some 13, some 7, none, none, some 18, some 7, none, none, some 7, none, none, none, some 14, some 0, none, none, some 16, some 1, none, none, some 20, some 1, none, none, some 1, none, none, none, some 20, some 9, none, none, some 21, some 8, none, none, some 14, some 8, none, none, some 8, none, none, none, some 18, some 3, none, none, some 23, some 2, none, none, some 12, some 2, none, none, some 2, none, none, none, some 18, some 7, none, none, some 19, some 6, none, none, some 12, some 6, none, none, some 6, none, none, none, some 20, some 1, none, none, some 22, some 0, none, none, some 14, some 0, none, none, some 0, none, none, none],
    [some 16,some 10,some 14,some 8,some 17,some 11,some 15,some 9,some 1,some 7,some 20,some 9,some 3,some 9,some 9,none,some 13,some 4,some 12,some 2,some 15,some 5,some 17,some 3,some 7,some 1,some 18,some 3,some 9,some 3,some 3,none,some 17,some 11,some 12,some 6,some 16,some 10,some 13,some 7,some 3,some 9,some 18,some 7,some 1,some 7,some 7,none,some 15,some 5,some 14,some 0,some 13,some 4,some 16,some 1,some 9,some 3,some 20,some 1,some 7,some 1,some 1,none,some 22,some 11,some 20,some 9,some 23,some 10,some 21,some 8,some 0,some 6,some 14,some 8,some 2,some 8,some 8,none,some 19,some 5,some 18,some 3,some 21,some 4,some 23,some 2,some 6,some 0,some 12,some 2,some 8,some 2,some 2,none,some 23,some 10,some 18,some 7,some 22,some 11,some 19,some 6,some 2,some 8,some 12,some 6,some 0,some 6,some 6,none,some 21,some 4,some 20,some 1,some 19,some 5,some 22,some 0,some 8,some 2,some 14,some 0,some 6,some 0,some 0,none],
    [some 4,some 10,some 21,some 8,some 5,some 11,some 15,some 9,some 1,some 7,some 20,some 9,some 3,some 9,some 9,none,some 10,some 4,some 23,some 2,some 11,some 5,some 17,some 3,some 7,some 1,some 18,some 3,some 9,some 3,some 3,none,some 5,some 11,some 19,some 6,some 4,some 10,some 13,some 7,some 3,some 9,some 18,some 7,some 1,some 7,some 7,none,some 11,some 5,some 22,some 0,some 10,some 4,some 16,some 1,some 9,some 3,some 20,some 1,some 7,some 1,some 1,none,some 5,some 11,some 15,some 9,some 4,some 10,some 21,some 8,some 0,some 6,some 14,some 8,some 2,some 8,some 8,none,some 11,some 5,some 17,some 3,some 10,some 4,some 23,some 2,some 6,some 0,some 12,some 2,some 8,some 2,some 2,none,some 4,some 10,some 13,some 7,some 5,some 11,some 19,some 6,some 2,some 8,some 12,some 6,some 0,some 6,some 6,none,some 10,some 4,some 16,some 1,some 11,some 5,some 22,some 0,some 8,some 2,some 14,some 0,some 6,some 0,some 0,none],
    [some 5, some 11, some 15, some 9, none, none, none, none, some 3, some 9, some 9, none, none, none, none, none, some 11, some 5, some 17, some 3, none, none, none, none, some 9, some 3, some 3, none, none, none, none, none, some 4, some 10, some 13, some 7, none, none, none, none, some 1, some 7, some 7, none, none, none, none, none, some 10, some 4, some 16, some 1, none, none, none, none, some 7, some 1, some 1, none, none, none, none, none, some 4, some 10, some 21, some 8, none, none, none, none, some 2, some 8, some 8, none, none, none, none, none, some 10, some 4, some 23, some 2, none, none, none, none, some 8, some 2, some 2, none, none, none, none, none, some 5, some 11, some 19, some 6, none, none, none, none, some 0, some 6, some 6, none, none, none, none, none, some 11, some 5, some 22, some 0, none, none, none, none, some 6, some 0, some 0, none, none, none, none, none],
    [some 21, some 8, none, none, some 15, some 9, none, none, some 20, some 9, none, none, some 9, none, none, none, some 23, some 2, none, none, some 17, some 3, none, none, some 18, some 3, none, none, some 3, none, none, none, some 19, some 6, none, none, some 13, some 7, none, none, some 18, some 7, none, none, some 7, none, none, none, some 22, some 0, none, none, some 16, some 1, none, none, some 20, some 1, none, none, some 1, none, none, none, some 15, some 9, none, none, some 21, some 8, none, none, some 14, some 8, none, none, some 8, none, none, none, some 17, some 3, none, none, some 23, some 2, none, none, some 12, some 2, none, none, some 2, none, none, none, some 13, some 7, none, none, some 19, some 6, none, none, some 12, some 6, none, none, some 6, none, none, none, some 16, some 1, none, none, some 22, some 0, none, none, some 14, some 0, none, none, some 0, none, none, none],
    [some 19,some 6,some 21,some 8,some 5,some 11,some 15,some 9,some 18,some 7,some 20,some 9,some 3,some 9,some 9,none,some 22,some 0,some 23,some 2,some 11,some 5,some 17,some 3,some 20,some 1,some 18,some 3,some 9,some 3,some 3,none,some 21,some 8,some 19,some 6,some 4,some 10,some 13,some 7,some 20,some 9,some 18,some 7,some 1,some 7,some 7,none,some 23,some 2,some 22,some 0,some 10,some 4,some 16,some 1,some 18,some 3,some 20,some 1,some 7,some 1,some 1,none,some 13,some 7,some 15,some 9,some 4,some 10,some 21,some 8,some 12,some 6,some 14,some 8,some 2,some 8,some 8,none,some 16,some 1,some 17,some 3,some 10,some 4,some 23,some 2,some 14,some 0,some 12,some 2,some 8,some 2,some 2,none,some 15,some 9,some 13,some 7,some 5,some 11,some 19,some 6,some 14,some 8,some 12,some 6,some 0,some 6,some 6,none,some 17,some 3,some 16,some 1,some 11,some 5,some 22,some 0,some 12,some 2,some 14,some 0,some 6,some 0,some 0,none],
    [some 15, some 9, none, none, none, none, none, none, some 9, none, none, none, none, none, none, none, some 17, some 3, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, some 13, some 7, none, none, none, none, none, none, some 7, none, none, none, none, none, none, none, some 16, some 1, none, none, none, none, none, none, some 1, none, none, none, none, none, none, none, some 21, some 8, none, none, none, none, none, none, some 8, none, none, none, none, none, none, none, some 23, some 2, none, none, none, none, none, none, some 2, none, none, none, none, none, none, none, some 19, some 6, none, none, none, none, none, none, some 6, none, none, none, none, none, none, none, some 22, some 0, none, none, none, none, none, none, some 0, none, none, none, none, none, none, none],
    [some 13, some 7, some 15, some 9, some 15, some 9, none, none, some 7, none, some 9, none, some 9, none, none, none, some 16, some 1, some 17, some 3, some 17, some 3, none, none, some 1, none, some 3, none, some 3, none, none, none, some 15, some 9, some 13, some 7, some 13, some 7, none, none, some 9, none, some 7, none, some 7, none, none, none, some 17, some 3, some 16, some 1, some 16, some 1, none, none, some 3, none, some 1, none, some 1, none, none, none, some 19, some 6, some 21, some 8, some 21, some 8, none, none, some 6, none, some 8, none, some 8, none, none, none, some 22, some 0, some 23, some 2, some 23, some 2, none, none, some 0, none, some 2, none, some 2, none, none, none, some 21, some 8, some 19, some 6, some 19, some 6, none, none, some 8, none, some 6, none, some 6, none, none, none, some 23, some 2, some 22, some 0, some 22, some 0, none, none, some 2, none, some 0, none, some 0, none, none, none]]

def firstTags4 : List (Option ℕ) := [some 9, some 3, some 7, some 1, some 8, some 2, some 6, some 0]


end A400778Research

/- Source: TransitionGraphs.lean -/

namespace OMA.S_oeis_a400778

open A400778Research

def stateEdges (n : ℕ) (s : List ℕ) : List (ℕ × ℕ) :=
  (List.range (2 * n)).filterMap fun i =>
    let j := s.getD i 0
    if i < j then some (i, j) else none

def transitionEdges (n : ℕ) (s : List ℕ) (mask : ℕ) : List (ℕ × ℕ) :=
  stateEdges n s ++ primitiveEdges n mask

def stateEndRelation {n : ℕ} (s : List ℕ) (a b : Fin n × Bool) : Prop :=
  a = b ∨ s.getD (endNumberEquiv n a).val 0 = (endNumberEquiv n b).val

def stateOldGraph (n : ℕ) (s : List ℕ) (a b : Fin (10 * n)) : Prop :=
  indexedOldRelation (stateEndRelation s) ((cutNumberEquiv n).symm a)
    ((cutNumberEquiv n).symm b)

instance (n : ℕ) (s : List ℕ) (a b : Fin (10 * n)) :
    Decidable (stateOldGraph n s a b) := by
  unfold stateOldGraph indexedOldRelation
  split <;> first | exact inferInstance | unfold stateEndRelation; infer_instance

def transitionGraph (n : ℕ) (s : List ℕ) (mask : ℕ) (a b : Fin (10 * n)) : Prop :=
  normalizedCutRelation (stateEndRelation s) (stepChoice n mask)
    ((cutNumberEquiv n).symm a) ((cutNumberEquiv n).symm b)

theorem transition_connectivity_iff {n mask : ℕ} {s : List ℕ}
    (old : ∀ a b : Fin (10 * n), stateOldGraph n s a b ↔
      (a = b ∧ a.val < 2 * n) ∨ edgeRelation (stateEdges n s) a b)
    (new : ∀ a b : Fin (10 * n), primitiveGraph n mask a b ↔
      edgeRelation (primitiveEdges n mask) a b) (a b : Fin (10 * n)) :
    Relation.EqvGen (transitionGraph n s mask) a b ↔
      Relation.EqvGen (edgeRelation (transitionEdges n s mask)) a b := by
  have edge : ∀ a b, transitionGraph n s mask a b ↔
      (a = b ∧ a.val < 2 * n) ∨ edgeRelation (transitionEdges n s mask) a b := by
    intro a b
    change (stateOldGraph n s a b ∨ primitiveGraph n mask a b) ↔ _
    rw [old, new]
    simp only [transitionEdges, edgeRelation, List.mem_append]
    tauto
  constructor
  · intro h
    induction h with
    | rel a b h =>
      rcases (edge a b).mp h with ⟨rfl, _⟩ | he
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ he
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · exact Relation.EqvGen.mono (fun a b h => (edge a b).mpr (Or.inr h)) _ _

def finalVertex {n : ℕ} (b : Fin (2 * n)) : Fin (10 * n) :=
  ⟨2 * n + 8 * (b.val / 2) + (if b.val % 2 = 0 then 1 else 2), by
    have hb := b.isLt
    split <;> omega⟩

def outcomeCheck {n : ℕ} (c : ComponentForest (Fin (10 * n)))
    (outcome : Option (List ℕ)) : Prop :=
  match outcome with
  | none => ∃ a : Fin (10 * n), ∀ b : Fin (2 * n), c.root a ≠ c.root (finalVertex b)
  | some s =>
    (∀ a : Fin (10 * n), ∃ b : Fin (2 * n), c.root a = c.root (finalVertex b)) ∧
      (∀ a b : Fin (2 * n), c.root (finalVertex a) = c.root (finalVertex b) ↔
        a = b ∨ s.getD a.val 0 = b.val)

instance {n : ℕ} (c : ComponentForest (Fin (10 * n))) (o : Option (List ℕ)) :
    Decidable (outcomeCheck c o) := by
  unfold outcomeCheck
  split <;> infer_instance

def forestFromData {N : ℕ} (d : List ℕ × List ℕ × List ℕ) : ComponentForest (Fin N) :=
  listForest d.1 d.2.1 d.2.2

instance {N : ℕ} (edges : List (ℕ × ℕ)) (c : ComponentForest (Fin N)) :
    Decidable (validListForest edges c) := by
  unfold validListForest
  infer_instance


end OMA.S_oeis_a400778

/- Source: FirstGraphs.lean -/

namespace OMA.S_oeis_a400778

open A400778Research

def firstEdges (n mask : ℕ) : List (ℕ × ℕ) :=
  initialPairs n none ++ operations n true mask

def firstGraph (n mask : ℕ) (a b : Fin (8 * n)) : Prop :=
  openRelation (firstChoice n mask) ((flagNumberEquiv n).symm a) ((flagNumberEquiv n).symm b)

instance (n mask : ℕ) (a b : Fin (8 * n)) : Decidable (firstGraph n mask a b) := by
  unfold firstGraph openRelation atSide alongArc
  infer_instance

def firstFinalVertex {n : ℕ} (b : Fin (2 * n)) : Fin (8 * n) :=
  ⟨8 * (b.val / 2) + (if b.val % 2 = 0 then 1 else 2), by
    have hb := b.isLt
    split <;> omega⟩

def firstOutcomeCheck {n : ℕ} (c : ComponentForest (Fin (8 * n))) (s : List ℕ) : Prop :=
  (∀ a : Fin (8 * n), ∃ b : Fin (2 * n), c.root a = c.root (firstFinalVertex b)) ∧
    (∀ a b : Fin (2 * n), c.root (firstFinalVertex a) = c.root (firstFinalVertex b) ↔
      a = b ∨ s.getD a.val 0 = b.val)

instance {n : ℕ} (c : ComponentForest (Fin (8 * n))) (s : List ℕ) :
    Decidable (firstOutcomeCheck c s) := by
  unfold firstOutcomeCheck
  infer_instance

theorem first_numeric_connectivity (n mask : ℕ) (a b : Fin (8 * n)) :
    openConnected (firstChoice n mask) ((flagNumberEquiv n).symm a)
        ((flagNumberEquiv n).symm b) ↔ Relation.EqvGen (firstGraph n mask) a b := by
  exact eqvGen_equiv_iff (flagNumberEquiv n).symm _ a b

theorem first_finalVertex_eq {n : ℕ} (b : Fin n × Bool) :
    flagNumberEquiv n (eastFlag (k := 1) (by decide) b) = firstFinalVertex (endNumberEquiv n b) := by
  rcases b with ⟨r, b⟩
  cases b <;> apply Fin.ext <;>
    simp [firstFinalVertex, flagNumberEquiv, endNumberEquiv,
      finProdFinEquiv, boolFinTwo, eastFlag] <;> omega

theorem firstGraph_roots {n mask : ℕ} (c : ComponentForest (Fin (8 * n)))
    (edges : ∀ a b, firstGraph n mask a b ↔ edgeRelation (firstEdges n mask) a b)
    (valid : validListForest (firstEdges n mask) c) (a b : Fin (8 * n)) :
    Relation.EqvGen (firstGraph n mask) a b ↔ c.root a = c.root b := by
  have he : firstGraph n mask = edgeRelation (firstEdges n mask) := by
    funext a b
    exact propext (edges a b)
  rw [he]
  exact c.connected_iff (validListForest_sound _ _ valid) a b


end OMA.S_oeis_a400778

/- Source: NewChoices.lean -/

/-! A fixed finite choice type for the mirrors added at each column. -/

namespace OMA.S_oeis_a400778

def newSides (n k : ℕ) : Finset Point := interfaceSides n k ∪ lastColumnSides n k
abbrev NewChoice (n : ℕ) := ↥(newSides n 1).powerset

theorem newSides_image (n k : ℕ) (hk : 1 ≤ k) :
    (newSides n 1).image (shiftPoint k) = newSides n k := by
  unfold newSides interfaceSides lastColumnSides
  rw [Finset.image_union, Finset.image_image, Finset.image_image]
  congr 1 <;> congr 1 <;> funext r <;>
    apply Prod.ext <;> dsimp [shiftPoint, Function.comp_def] <;> omega

def extractNewChoice {n k : ℕ} (p : Placement n (k + 1)) : NewChoice n :=
  ⟨(newSides n 1).filter (fun x => shiftPoint k x ∈ p.val),
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩

def shiftChoice {n : ℕ} (k : ℕ) (q : NewChoice n) : Finset Point :=
  q.val.image (shiftPoint k)

theorem shiftChoice_subset {n k : ℕ} (hk : 1 ≤ k) (q : NewChoice n) :
    shiftChoice k q ⊆ newSides n k := by
  rw [← newSides_image n k hk]
  exact Finset.image_subset_image (Finset.mem_powerset.mp q.property)

def appendChoice {n k : ℕ} (hk : 1 ≤ k) (p : Placement n k) (q : NewChoice n) :
    Placement n (k + 1) :=
  ⟨p.val ∪ shiftChoice k q, Finset.mem_powerset.mpr (by
    rw [internalSides_step n k hk]
    exact Finset.union_subset_union (Finset.mem_powerset.mp p.property) (shiftChoice_subset hk q))⟩

theorem restrict_appendChoice {n k : ℕ} (hk : 1 ≤ k) (p : Placement n k) (q : NewChoice n) :
    restrictPlacement (appendChoice hk p q) = p := by
  apply Subtype.ext
  ext x
  change x ∈ (p.val ∪ shiftChoice k q) ∩ internalSides n k ↔ x ∈ p.val
  rw [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨hp | hq, hx⟩
    · exact hp
    · exact False.elim (Finset.disjoint_left.mp (old_new_disjoint n k) hx
        (shiftChoice_subset hk q hq))
  · intro hp
    exact ⟨Or.inl hp, Finset.mem_powerset.mp p.property hp⟩

theorem extract_appendChoice {n k : ℕ} (hk : 1 ≤ k) (p : Placement n k) (q : NewChoice n) :
    extractNewChoice (appendChoice hk p q) = q := by
  apply Subtype.ext
  ext x
  change x ∈ (newSides n 1).filter _ ↔ x ∈ q.val
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, hm⟩
    change shiftPoint k x ∈ p.val ∪ shiftChoice k q at hm
    rcases Finset.mem_union.mp hm with hp | hq
    · have hn := (newSides_shift n k hk x).mpr hx
      exact False.elim (Finset.disjoint_left.mp (old_new_disjoint n k)
        (Finset.mem_powerset.mp p.property hp) hn)
    · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hq
      have he' := shiftPoint_injective k he
      rwa [he'] at hy
  · intro hx
    refine ⟨Finset.mem_powerset.mp q.property hx, ?_⟩
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨x, hx, rfl⟩))

theorem append_extractChoice {n k : ℕ} (hk : 1 ≤ k) (p : Placement n (k + 1)) :
    appendChoice hk (restrictPlacement p) (extractNewChoice p) = p := by
  apply Subtype.ext
  ext x
  change x ∈ (p.val ∩ internalSides n k) ∪ shiftChoice k (extractNewChoice p) ↔ x ∈ p.val
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · exact (Finset.mem_inter.mp h).1
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hy).2
  · intro h
    have hx := Finset.mem_powerset.mp p.property h
    rw [internalSides_step n k hk] at hx
    rcases Finset.mem_union.mp hx with hold | hnew
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨h, hold⟩))
    · have hi : x ∈ (newSides n 1).image (shiftPoint k) := by
        rw [newSides_image n k hk]
        exact hnew
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨y, Finset.mem_filter.mpr ⟨hy, h⟩, rfl⟩))

def normalizedPlacementEquiv (n k : ℕ) (hk : 1 ≤ k) :
    Placement n (k + 1) ≃ Placement n k × NewChoice n where
  toFun p := (restrictPlacement p, extractNewChoice p)
  invFun pq := appendChoice hk pq.1 pq.2
  left_inv p := append_extractChoice hk p
  right_inv pq := Prod.ext (restrict_appendChoice hk pq.1 pq.2) (extract_appendChoice hk pq.1 pq.2)

/-- The normalized mirrors at every side used by the retained graph are exactly
the new choice, regardless of the mirrors in the old interior. -/
theorem normalizePlacement_mem_new {n k : ℕ} (hk : 1 ≤ k) (p : Placement n (k + 1))
    (x : Point) (hx : 2 ≤ x.1) :
    x ∈ (normalizePlacement p).val ↔ x ∈ (extractNewChoice p).val := by
  rw [normalizePlacement_mem hk p x hx]
  change shiftPoint k x ∈ p.val ↔ x ∈ (newSides n 1).filter _
  rw [Finset.mem_filter]
  constructor
  · intro h
    have hi := (internalSides_shift_at_cut n k hk x hx).mp (Finset.mem_powerset.mp p.property h)
    rw [internalSides_step n 1 (by decide)] at hi
    rcases Finset.mem_union.mp hi with hold | hnew
    · have he := internalSides_x_lt hold
      omega
    · exact ⟨hnew, h⟩
  · exact And.right


end OMA.S_oeis_a400778

/- Source: MaskChoices.lean -/

namespace OMA.S_oeis_a400778

def choicePlacement {n : ℕ} (q : NewChoice n) : Placement n 2 :=
  ⟨q.val, Finset.mem_powerset.mpr (by
    rw [internalSides_step n 1 (by decide)]
    exact Finset.Subset.trans (Finset.mem_powerset.mp q.property) Finset.subset_union_right)⟩

def maskChoice (n mask : ℕ) : NewChoice n :=
  ⟨(stepChoice n mask).val ∩ newSides n 1,
    Finset.mem_powerset.mpr Finset.inter_subset_right⟩

theorem stepChoice_newSides (n mask : ℕ) : (stepChoice n mask).val ⊆ newSides n 1 := by
  intro x hx
  obtain ⟨hi, hm⟩ := Finset.mem_filter.mp hx
  rw [internalSides_step n 1 (by decide)] at hi
  rcases Finset.mem_union.mp hi with hold | hnew
  · have he := internalSides_x_lt hold
    rcases hm with ⟨hx, _⟩ | ⟨hx, _⟩ <;> omega
  · exact hnew

theorem maskChoice_val (n mask : ℕ) : (maskChoice n mask).val = (stepChoice n mask).val := by
  exact Finset.inter_eq_left.mpr (stepChoice_newSides n mask)

theorem normalized_mirror_mask {n k : ℕ} (hk : 1 ≤ k) (p : Placement n (k + 1))
    (mask : ℕ) (hm : extractNewChoice p = maskChoice n mask) (x : Point) (hx : 2 ≤ x.1) :
    x ∈ (normalizePlacement p).val ↔ x ∈ (stepChoice n mask).val := by
  rw [normalizePlacement_mem_new hk p x hx, hm, maskChoice_val]

theorem openRelation_normalized_mask {n k : ℕ} (hk : 1 ≤ k) (p : Placement n (k + 1))
    (mask : ℕ) (hm : extractNewChoice p = maskChoice n mask) (a b : CutIndex n) :
    openRelation (normalizePlacement p)
        (cutFlag (k := 1) (by decide) a) (cutFlag (k := 1) (by decide) b) ↔
      openRelation (stepChoice n mask)
        (cutFlag (k := 1) (by decide) a) (cutFlag (k := 1) (by decide) b) := by
  have ha := cutFlag_at_boundary (k := 1) (by decide) a
  simp only [openRelation, atSide, normalized_mirror_mask hk p mask hm _ ha]


end OMA.S_oeis_a400778

/- Source: TransitionSemantics.lean -/

namespace OMA.S_oeis_a400778

open A400778Research

def Represents {n k : ℕ} (hk : 1 ≤ k) (p : Placement n k) (s : List ℕ) : Prop :=
  meetsCut p ∧ ∀ a b, oldBoundaryRelation hk p a b ↔ stateEndRelation s a b

theorem meetsCut_prefix {n k : ℕ} (hk : 1 ≤ k) (p : Placement n (k + 1))
    (live : meetsCut p) : meetsCut (restrictPlacement p) := by
  classical
  intro f
  by_contra h
  have oldClosed : closedAway (restrictPlacement p) f := by
    intro g hg hcut
    exact h ⟨g, hcut, hg⟩
  have newClosed := closedAway_prefix hk p f oldClosed
  obtain ⟨g, hg, hfg⟩ := live (prefixFlag f)
  exact newClosed g hfg hg

theorem step_numeric_connectivity {n k : ℕ} (hk : 1 ≤ k) (p : Placement n (k + 1))
    (s : List ℕ) (mask : ℕ) (hs : Represents hk (restrictPlacement p) s)
    (hm : extractNewChoice p = maskChoice n mask) (a b : Fin (10 * n)) :
    openConnected p (cutFlag hk ((cutNumberEquiv n).symm a))
        (cutFlag hk ((cutNumberEquiv n).symm b)) ↔
      Relation.EqvGen (transitionGraph n s mask) a b := by
  have h := indexed_cut_connectivity hk p hs.1
    ((cutNumberEquiv n).symm a) ((cutNumberEquiv n).symm b)
  rw [eqvGen_equiv_iff (cutNumberEquiv n).symm] at h
  have hr : oldBoundaryRelation hk (restrictPlacement p) = stateEndRelation s := by
    funext x y
    exact propext (hs.2 x y)
  have he : (fun x y => normalizedCutRelation (oldBoundaryRelation hk (restrictPlacement p))
      (normalizePlacement p) ((cutNumberEquiv n).symm x) ((cutNumberEquiv n).symm y)) =
        transitionGraph n s mask := by
    funext x y
    apply propext
    simp only [transitionGraph, normalizedCutRelation, hr,
      openRelation_normalized_mask hk p mask hm]
  rwa [he] at h

theorem finalVertex_eq {n : ℕ} (b : Fin n × Bool) :
    cutNumberEquiv n (finalIndex b) = finalVertex (endNumberEquiv n b) := by
  rcases b with ⟨r, b⟩
  cases b <;> apply Fin.ext <;>
    simp [cutNumberEquiv, finalIndex, finalVertex, flagNumberEquiv,
      endNumberEquiv, finProdFinEquiv, boolFinTwo, eastFlag] <;> omega

theorem numeric_finalFlag {n k : ℕ} (hk : 1 ≤ k) (b : Fin n × Bool) :
    cutFlag hk ((cutNumberEquiv n).symm (finalVertex (endNumberEquiv n b))) =
      eastFlag (k := k + 1) (by omega) b := by
  rw [← finalVertex_eq, Equiv.symm_apply_apply, cutFlag_finalIndex]

def NumericOutcome (n : ℕ) (s : List ℕ) (mask : ℕ) (outcome : Option (List ℕ)) : Prop :=
  match outcome with
  | none => ∃ a : Fin (10 * n), ∀ b : Fin (2 * n),
      ¬ Relation.EqvGen (transitionGraph n s mask) a (finalVertex b)
  | some t =>
      (∀ a : Fin (10 * n), ∃ b : Fin (2 * n),
        Relation.EqvGen (transitionGraph n s mask) a (finalVertex b)) ∧
      (∀ a b : Fin (2 * n),
        Relation.EqvGen (transitionGraph n s mask) (finalVertex a) (finalVertex b) ↔
          a = b ∨ t.getD a.val 0 = b.val)

theorem outcomeCheck_sound {n : ℕ} {s : List ℕ} {mask : ℕ}
    (c : ComponentForest (Fin (10 * n))) (outcome : Option (List ℕ))
    (roots : ∀ a b, Relation.EqvGen (transitionGraph n s mask) a b ↔ c.root a = c.root b)
    (checked : outcomeCheck c outcome) : NumericOutcome n s mask outcome := by
  cases outcome <;> simpa only [NumericOutcome, outcomeCheck, roots] using checked

theorem represents_step_some {n k : ℕ} (hk : 1 ≤ k) (p : Placement n (k + 1))
    (s t : List ℕ) (mask : ℕ) (hs : Represents hk (restrictPlacement p) s)
    (hm : extractNewChoice p = maskChoice n mask)
    (out : NumericOutcome n s mask (some t)) :
    Represents (k := k + 1) (by omega) p t := by
  constructor
  · intro f
    obtain ⟨a, hfa⟩ := openConnected_reaches_cut hk p hs.1 f
    obtain ⟨b, hab⟩ := out.1 (cutNumberEquiv n a)
    let e := (endNumberEquiv n).symm b
    have he : endNumberEquiv n e = b := (endNumberEquiv n).apply_symm_apply b
    have hab' := (step_numeric_connectivity hk p s mask hs hm
      (cutNumberEquiv n a) (finalVertex b)).mpr hab
    rw [Equiv.symm_apply_apply, ← he, numeric_finalFlag hk] at hab'
    refine ⟨eastFlag (k := k + 1) (by omega) e, ?_, ?_⟩
    · simp only [midpoint_eastFlag]
    · exact Relation.EqvGen.trans _ _ _ hfa hab'
  · intro a b
    have h := step_numeric_connectivity hk p s mask hs hm
      (finalVertex (endNumberEquiv n a)) (finalVertex (endNumberEquiv n b))
    rw [numeric_finalFlag hk, numeric_finalFlag hk] at h
    exact h.trans ((out.2 (endNumberEquiv n a) (endNumberEquiv n b)).trans (by
      simp only [stateEndRelation, Equiv.apply_eq_iff_eq]))

theorem represents_step_none {n k : ℕ} (hk : 1 ≤ k) (p : Placement n (k + 1))
    (s : List ℕ) (mask : ℕ) (hs : Represents hk (restrictPlacement p) s)
    (hm : extractNewChoice p = maskChoice n mask)
    (out : NumericOutcome n s mask none) : ¬ meetsCut p := by
  intro live
  obtain ⟨a, ha⟩ := out
  obtain ⟨g, hg, hag⟩ := live (cutFlag hk ((cutNumberEquiv n).symm a))
  let b : Fin n × Bool := (g.1.1.1, !g.2)
  have hb : eastFlag (k := k + 1) (by omega) b = g := eastFlag_decode (by omega) g hg
  apply ha (endNumberEquiv n b)
  apply (step_numeric_connectivity hk p s mask hs hm a (finalVertex (endNumberEquiv n b))).mp
  rwa [numeric_finalFlag hk, hb]


end OMA.S_oeis_a400778

/- Source: BoundaryClosure.lean -/

/-! Closing the east boundary depends only on the old boundary connectivity. -/

namespace OMA.S_oeis_a400778

def reflectEnds {n : ℕ} (a b : Fin n × Bool) : Prop := a.1 = b.1 ∧ a.2 ≠ b.2

theorem atSide_eastFlag_iff {n k : ℕ} (hk : 1 ≤ k) (p : Placement n k)
    (a b : Fin n × Bool) : atSide p (eastFlag hk a) (eastFlag hk b) ↔ reflectEnds a b := by
  have hn : midpoint (eastFlag hk a) ∉ internalSides n k := by
    intro h
    have he := internalSides_x_lt h
    rw [midpoint_eastFlag] at he
    omega
  unfold atSide
  rw [if_pos (Or.inl hn)]
  simp only [midpoint_eastFlag,
    (eastFlag_injective hk).ne_iff]
  rcases a with ⟨r, a⟩
  rcases b with ⟨s, b⟩
  cases a <;> cases b <;>
    simp [eastFlag, reflectEnds, Prod.ext_iff, Fin.ext_iff] <;> omega

theorem fullRelation_east_expansion {n k : ℕ} (hk : 1 ≤ k) (p : Placement n k)
    {f g : Flag n k} (h : fullRelation p f g) :
    A400778Research.expanded (openRelation p) (eastFlag hk) reflectEnds f g := by
  rcases h with h | h
  · exact Or.inl (Or.inl h)
  · by_cases hf : (midpoint f).1 = 2 * k
    · have hg : (midpoint g).1 = 2 * k := by rw [← h.2.1]; exact hf
      let a : Fin n × Bool := (f.1.1.1, !f.2)
      let b : Fin n × Bool := (g.1.1.1, !g.2)
      have ha : eastFlag hk a = f := eastFlag_decode hk f hf
      have hb : eastFlag hk b = g := eastFlag_decode hk g hg
      have hab : reflectEnds a b := (atSide_eastFlag_iff hk p a b).mp (by rwa [ha, hb])
      exact Or.inr ⟨a, b, hab, ha.symm, hb.symm⟩
    · exact Or.inl (Or.inr ⟨h, hf⟩)

theorem connected_east_expansion_iff {n k : ℕ} (hk : 1 ≤ k) (p : Placement n k)
    (f g : Flag n k) : connected p f g ↔
      Relation.EqvGen (A400778Research.expanded (openRelation p) (eastFlag hk) reflectEnds) f g := by
  constructor
  · exact Relation.EqvGen.mono (fun _ _ h => fullRelation_east_expansion hk p h) _ _
  · apply Relation.EqvGen.mono
    intro f g h
    rcases h with h | ⟨a, b, hab, rfl, rfl⟩
    · exact h.imp_right And.left
    · exact Or.inr ((atSide_eastFlag_iff hk p a b).mpr hab)

theorem meetsCut_east_cover {n k : ℕ} (hk : 1 ≤ k) (p : Placement n k)
    (live : meetsCut p) : ∀ f, ∃ b : Fin n × Bool, openConnected p f (eastFlag hk b) := by
  intro f
  obtain ⟨g, hg, hfg⟩ := live f
  refine ⟨(g.1.1.1, !g.2), ?_⟩
  rwa [eastFlag_decode hk g hg]

theorem singleLoop_meetsCut {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (p : Placement n k) (single : singleLoop p) : meetsCut p := by
  classical
  intro f
  by_contra h
  have closed : closedAway p f := by
    intro g hg hcut
    exact h ⟨g, hcut, hg⟩
  exact closedAway_not_singleLoop hn hk p f closed single

theorem singleLoop_iff_boundary {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (p : Placement n k) :
    singleLoop p ↔ meetsCut p ∧ ∀ a b : Fin n × Bool,
      Relation.EqvGen (fun x y => oldBoundaryRelation hk p x y ∨ reflectEnds x y) a b := by
  constructor
  · intro h
    have live := singleLoop_meetsCut hn hk p h
    refine ⟨live, ?_⟩
    apply (A400778Research.full_connectivity_iff (meetsCut_east_cover hk p live)).mp
    intro f g
    exact (connected_east_expansion_iff hk p f g).mp (h.2 f g)
  · rintro ⟨live, h⟩
    refine ⟨⟨eastFlag hk (⟨0, by omega⟩, false)⟩, ?_⟩
    intro f g
    apply (connected_east_expansion_iff hk p f g).mpr
    exact (A400778Research.full_connectivity_iff (meetsCut_east_cover hk p live)).mpr h f g


end OMA.S_oeis_a400778

/- Source: MatrixCertificatesKernel.lean -/

/-! Exact finite-matrix certificates. The identification with the literal mirror count
remains a separate obligation; these lemmas do not prove the original problem. -/

namespace A400778Research

open Matrix

def m2 : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 1;
    3, 3]

def v2 : Fin 2 → ℤ := ![1, 1]

def w2 : Fin 2 → ℤ := ![0, 1]

def m3 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![1, 1, 1, 1, 0, 0;
    3, 3, 3, 3, 0, 0;
    3, 3, 3, 3, 0, 0;
    5, 5, 5, 5, 4, 4;
    6, 6, 6, 6, 2, 2;
    2, 2, 2, 2, 2, 2]

def v3 : Fin 6 → ℤ := ![1, 1, 1, 1, 0, 0]

def w3 : Fin 6 → ℤ := ![0, 0, 0, 1, 1, 0]

def m4 : Matrix (Fin 24) (Fin 24) ℤ :=
  !![1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    3, 3, 3, 3, 0, 0, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    3, 3, 3, 3, 0, 0, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    5, 5, 5, 5, 4, 4, 5, 5, 5, 5, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    6, 6, 6, 6, 2, 2, 6, 6, 6, 6, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    3, 3, 3, 3, 0, 0, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    9, 9, 9, 9, 0, 0, 9, 9, 9, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    5, 5, 5, 5, 0, 0, 5, 5, 5, 5, 0, 0, 4, 0, 4, 0, 0, 0, 4, 0, 4, 0, 0, 0;
    7, 7, 7, 7, 4, 4, 7, 7, 7, 7, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4;
    8, 8, 8, 8, 2, 2, 8, 8, 8, 8, 2, 2, 8, 2, 8, 2, 2, 2, 8, 2, 8, 2, 2, 2;
    4, 4, 4, 4, 2, 2, 4, 4, 4, 4, 2, 2, 0, 2, 0, 2, 2, 2, 0, 2, 0, 2, 2, 2;
    6, 6, 6, 6, 0, 0, 6, 6, 6, 6, 0, 0, 2, 0, 2, 0, 0, 0, 2, 0, 2, 0, 0, 0;
    10, 10, 10, 10, 4, 4, 10, 10, 10, 10, 4, 4, 4, 1, 4, 1, 1, 1, 4, 1, 4, 1, 1, 1;
    2, 2, 2, 2, 0, 0, 2, 2, 2, 2, 0, 0, 2, 0, 2, 0, 0, 0, 2, 0, 2, 0, 0, 0;
    4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1, 4, 1, 1, 1, 4, 1, 4, 1, 1, 1;
    4, 4, 4, 4, 0, 0, 4, 4, 4, 4, 0, 0, 4, 1, 4, 1, 1, 1, 4, 1, 4, 1, 1, 1;
    8, 8, 8, 8, 4, 4, 8, 8, 8, 8, 4, 4, 4, 3, 4, 3, 3, 3, 4, 3, 4, 3, 3, 3;
    8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2;
    4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1;
    4, 4, 4, 4, 0, 0, 4, 4, 4, 4, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2;
    8, 8, 8, 8, 4, 4, 8, 8, 8, 8, 4, 4, 4, 3, 4, 3, 3, 3, 4, 3, 4, 3, 3, 3;
    2, 2, 2, 2, 0, 0, 2, 2, 2, 2, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1;
    6, 6, 6, 6, 0, 0, 6, 6, 6, 6, 0, 0, 0, 3, 0, 3, 3, 3, 0, 3, 0, 3, 3, 3]

def v4 : Fin 24 → ℤ := ![1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def w4 : Fin 24 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0]

def d4 : Fin 24 → ℤ := ![8, 8, 8, 8, (-16), (-16), 8, 8, 8, 8, (-16), (-16), (-16), 8, (-16), 8, 8, 8, (-16), 8, (-16), 8, 8, 8]

def matrix_two : v2 ᵥ* m2 = (4 : ℤ) • v2 := by decide +kernel

def matrix_three : (v3 ᵥ* m3) ᵥ* m3 + (16 : ℤ) • v3 = (16 : ℤ) • (v3 ᵥ* m3) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def matrix_four : (v4 ᵥ* m4) ᵥ* m4 + (512 : ℤ) • v4 = (64 : ℤ) • (v4 ᵥ* m4) + d4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def matrix_four_defect : d4 ᵥ* m4 = (2 : ℤ) • d4 := by decide +kernel

def matrix_four_closure : d4 ⬝ᵥ w4 = 0 := by decide +kernel

def evolve {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (v : Fin d → ℤ) :
    ℕ → (Fin d → ℤ)
  | 0 => v
  | k + 1 => evolve M v k ᵥ* M

def evolve_add {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (u v : Fin d → ℤ)
    (k : ℕ) : evolve M (u + v) k = evolve M u k + evolve M v k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [evolve, ih, add_vecMul]

def evolve_smul {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (a : ℤ)
    (v : Fin d → ℤ) (k : ℕ) : evolve M (a • v) k = a • evolve M v k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [evolve, ih, smul_vecMul]

def evolve_step {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (v : Fin d → ℤ) (k : ℕ) : evolve M (v ᵥ* M) k = evolve M v (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [evolve, ih]

def evolve_eigen {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (v : Fin d → ℤ) (a : ℤ) (h : v ᵥ* M = a • v) (k : ℕ) :
    evolve M v k = a ^ k • v := by
  induction k with
  | zero => simp [evolve]
  | succ k ih => simp only [evolve, ih, smul_vecMul, h, smul_smul, pow_succ]

def transfer_recurrence {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (v w z : Fin d → ℤ) (a b c : ℤ)
    (h : (v ᵥ* M) ᵥ* M + b • v = a • (v ᵥ* M) + z)
    (hz : z ᵥ* M = c • z) (hzero : z ⬝ᵥ w = 0) (k : ℕ) :
    evolve M v (k + 2) ⬝ᵥ w + b * (evolve M v k ⬝ᵥ w) =
      a * (evolve M v (k + 1) ⬝ᵥ w) := by
  have h' := congrArg (fun x => evolve M x k) h
  simp only [evolve_add, evolve_smul, evolve_step] at h'
  have hz' := evolve_eigen M z c hz k
  have h'' := congrArg (fun x => x ⬝ᵥ w) h'
  rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct,
    hz', smul_dotProduct, hzero] at h''
  simpa only [smul_eq_mul, mul_zero, add_zero, Nat.add_assoc] using h''

def f2 (k : ℕ) : ℤ := evolve m2 v2 k ⬝ᵥ w2

def f3 (k : ℕ) : ℤ := evolve m3 v3 k ⬝ᵥ w3

def f4 (k : ℕ) : ℤ := evolve m4 v4 k ⬝ᵥ w4

def f2_formula (k : ℕ) : f2 k = 4 ^ k := by
  have h : v2 ⬝ᵥ w2 = 1 := by decide +kernel
  change evolve m2 v2 k ⬝ᵥ w2 = 4 ^ k
  rw [evolve_eigen m2 v2 4 matrix_two k, smul_dotProduct, h]
  simp

def f3_recurrence (k : ℕ) : f3 (k + 2) + 16 * f3 k = 16 * f3 (k + 1) := by
  apply transfer_recurrence m3 v3 w3 0 16 16 0
  · simpa using matrix_three
  · simp
  · simp

def f4_recurrence (k : ℕ) : f4 (k + 2) + 512 * f4 k = 64 * f4 (k + 1) := by
  exact transfer_recurrence m4 v4 w4 d4 64 512 2
    matrix_four matrix_four_defect matrix_four_closure k


end A400778Research


/- Source: ClosureGraphs.lean -/

namespace OMA.S_oeis_a400778

open A400778Research

def closingEdges (n : ℕ) (s : List ℕ) : List (ℕ × ℕ) :=
  stateEdges n s ++ (List.range n).map (fun r => (2 * r, 2 * r + 1))

def closingGraph (n : ℕ) (s : List ℕ) (a b : Fin (2 * n)) : Prop :=
  stateEndRelation s ((endNumberEquiv n).symm a) ((endNumberEquiv n).symm b) ∨
    reflectEnds ((endNumberEquiv n).symm a) ((endNumberEquiv n).symm b)

instance (n : ℕ) (s : List ℕ) (a b : Fin (2 * n)) : Decidable (closingGraph n s a b) := by
  unfold closingGraph stateEndRelation reflectEnds
  infer_instance

theorem closing_connectivity_iff {n : ℕ} {s : List ℕ}
    (edges : ∀ a b : Fin (2 * n), closingGraph n s a b ↔
      a = b ∨ edgeRelation (closingEdges n s) a b) (a b : Fin (2 * n)) :
    Relation.EqvGen (closingGraph n s) a b ↔
      Relation.EqvGen (edgeRelation (closingEdges n s)) a b := by
  constructor
  · intro h
    induction h with
    | rel a b h =>
      rcases (edges a b).mp h with rfl | he
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ he
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · exact Relation.EqvGen.mono (fun a b h => (edges a b).mpr (Or.inr h)) _ _

theorem closing_all_iff_numeric (n : ℕ) (s : List ℕ) :
    (∀ a b : Fin n × Bool,
      Relation.EqvGen (fun x y => stateEndRelation s x y ∨ reflectEnds x y) a b) ↔
        ∀ a b : Fin (2 * n), Relation.EqvGen (closingGraph n s) a b := by
  constructor
  · intro h a b
    exact (eqvGen_equiv_iff (endNumberEquiv n).symm _ a b).mp (h _ _)
  · intro h a b
    have he := (eqvGen_equiv_iff (endNumberEquiv n).symm
      (fun x y => stateEndRelation s x y ∨ reflectEnds x y)
      (endNumberEquiv n a) (endNumberEquiv n b)).mpr (h _ _)
    simpa only [Equiv.symm_apply_apply] using he


end OMA.S_oeis_a400778

/- Source: FirstSemantics.lean -/

namespace OMA.S_oeis_a400778
open A400778Research

theorem represents_first {n mask : ℕ} (s : List ℕ)
    (c : ComponentForest (Fin (8 * n)))
    (roots : ∀ a b, Relation.EqvGen (firstGraph n mask) a b ↔ c.root a = c.root b)
    (checked : firstOutcomeCheck c s) :
    Represents (k := 1) (by decide) (firstChoice n mask) s := by
  have final (b : Fin n × Bool) :
      (flagNumberEquiv n).symm (firstFinalVertex (endNumberEquiv n b)) =
        eastFlag (k := 1) (by decide) b := by
    rw [← first_finalVertex_eq, Equiv.symm_apply_apply]
  constructor
  · intro f
    obtain ⟨b, hb⟩ := checked.1 (flagNumberEquiv n f)
    let e := (endNumberEquiv n).symm b
    have he : endNumberEquiv n e = b := (endNumberEquiv n).apply_symm_apply b
    have h := (first_numeric_connectivity n mask _ _).mpr ((roots _ _).mpr hb)
    rw [Equiv.symm_apply_apply, ← he, final] at h
    exact ⟨eastFlag (k := 1) (by decide) e, by simp only [midpoint_eastFlag], h⟩
  · intro a b
    have h := (first_numeric_connectivity n mask
      (firstFinalVertex (endNumberEquiv n a)) (firstFinalVertex (endNumberEquiv n b))).trans
        ((roots _ _).trans (checked.2 (endNumberEquiv n a) (endNumberEquiv n b)))
    rw [final, final] at h
    simpa only [oldBoundaryRelation, stateEndRelation, Equiv.apply_eq_iff_eq] using h

theorem represented_singleLoop {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (p : Placement n k) (s : List ℕ) (rep : Represents hk p s) :
    singleLoop p ↔ ∀ a b : Fin (2 * n), Relation.EqvGen (closingGraph n s) a b := by
  rw [singleLoop_iff_boundary hn hk p, and_iff_right rep.1]
  have he : oldBoundaryRelation hk p = stateEndRelation s := by
    funext a b
    exact propext (rep.2 a b)
  rw [he]
  exact closing_all_iff_numeric n s

end OMA.S_oeis_a400778

/- Source: TransferCounting.lean -/

/-! Counting labelled products by a partial state transition.  The theorem
does not assume a recurrence: it proves the recurrence by an explicit
bijection of the fibres. Concrete geometric soundness is supplied separately. -/

namespace A400778Research

variable {A B S : Type*}

noncomputable def optionStepFiberEquiv (f : A → Option S) (step : S → B → Option S) (target : S) :
    {ab : A × B // (f ab.1).bind (fun s => step s ab.2) = some target} ≃
      Σ s : S, {a : A // f a = some s} × {b : B // step s b = some target} := by
  let F : (Σ s : S, {a : A // f a = some s} × {b : B // step s b = some target}) →
      {ab : A × B // (f ab.1).bind (fun s => step s ab.2) = some target} :=
    fun q => ⟨(q.2.1.val, q.2.2.val), by simp [q.2.1.property, q.2.2.property]⟩
  refine (Equiv.ofBijective F ⟨?_, ?_⟩).symm
  · intro x y h
    rcases x with ⟨i, a, b⟩
    rcases y with ⟨j, a', b'⟩
    have ha : a.val = a'.val := congrArg (fun z => z.val.1) h
    have hb : b.val = b'.val := congrArg (fun z => z.val.2) h
    have hij : i = j := by
      apply Option.some.inj
      rw [← a.property, ← a'.property, ha]
    subst j
    have haa : a = a' := Subtype.ext ha
    have hbb : b = b' := Subtype.ext hb
    subst a'
    subst b'
    rfl
  · rintro ⟨⟨a, b⟩, h⟩
    cases hf : f a with
    | none => simp [hf] at h
    | some s =>
      have hs : step s b = some target := by simpa [hf] using h
      exact ⟨⟨s, ⟨a, hf⟩, ⟨b, hs⟩⟩, rfl⟩

theorem optionStep_count [Finite A] [Finite B] [Fintype S]
    (f : A → Option S) (step : S → B → Option S) (target : S) :
    Nat.card {ab : A × B // (f ab.1).bind (fun s => step s ab.2) = some target} =
      ∑ s : S, Nat.card {a : A // f a = some s} * Nat.card {b : B // step s b = some target} := by
  rw [Nat.card_congr (optionStepFiberEquiv f step target), Nat.card_sigma]
  simp only [Nat.card_prod]

noncomputable def acceptedFiberEquiv (f : A → Option S) (accept : S → Bool) :
    {a : A // ∃ s, f a = some s ∧ accept s = true} ≃
      Σ s : S, {a : A // f a = some s} × {u : Unit // accept s = true} := by
  let F : (Σ s : S, {a : A // f a = some s} × {u : Unit // accept s = true}) →
      {a : A // ∃ s, f a = some s ∧ accept s = true} :=
    fun q => ⟨q.2.1.val, q.1, q.2.1.property, q.2.2.property⟩
  refine (Equiv.ofBijective F ⟨?_, ?_⟩).symm
  · intro x y h
    rcases x with ⟨i, a, b⟩
    rcases y with ⟨j, a', b'⟩
    have ha : a.val = a'.val := congrArg Subtype.val h
    have hij : i = j := by
      apply Option.some.inj
      rw [← a.property, ← a'.property, ha]
    subst j
    have haa : a = a' := Subtype.ext ha
    have hbb : b = b' := Subsingleton.elim _ _
    subst a'
    subst b'
    rfl
  · rintro ⟨a, s, hs, hw⟩
    exact ⟨⟨s, ⟨a, hs⟩, ⟨(), hw⟩⟩, rfl⟩

theorem accepted_count [Finite A] [Fintype S] (f : A → Option S) (accept : S → Bool) :
    Nat.card {a : A // ∃ s, f a = some s ∧ accept s = true} =
      ∑ s : S, Nat.card {a : A // f a = some s} * (if accept s then 1 else 0) := by
  rw [Nat.card_congr (acceptedFiberEquiv f accept), Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro s _
  rw [Nat.card_prod]
  congr 1
  cases h : accept s <;> simp [h, Nat.card_eq_fintype_card]


end A400778Research

/- Source: StripAutomaton.lean -/

/-! A finite automaton certified against the original mirror placements.
The cardinality recurrence is derived from bijections of actual placements.
Concrete instances must supply all initial, transition and closing proofs. -/

namespace OMA.S_oeis_a400778
open A400778Research

structure StripAutomaton (n d i b : ℕ) where
  positive : 1 ≤ n
  state : Fin d → List ℕ
  initialChoice : Fin i ≃ Placement n 1
  columnChoice : Fin b ≃ NewChoice n
  start : Fin i → Fin d
  step : Fin d → Fin b → Option (Fin d)
  accept : Fin d → Bool
  initial_valid : ∀ x, Represents (k := 1) (by decide) (initialChoice x) (state (start x))
  step_valid : ∀ k (hk : 1 ≤ k) (p : Placement n (k + 1)) s x,
    Represents hk (restrictPlacement p) (state s) → extractNewChoice p = columnChoice x →
    match step s x with
    | none => ¬ meetsCut p
    | some t => Represents (k := k + 1) (by omega) p (state t)
  closing_valid : ∀ s,
    (∀ a b : Fin (2 * n), Relation.EqvGen (closingGraph n (state s)) a b) ↔ accept s = true

namespace StripAutomaton
variable {n d i b : ℕ} (M : StripAutomaton n d i b)

noncomputable def classify : (j : ℕ) → Placement n (j + 1) → Option (Fin d)
  | 0, p => some (M.start (M.initialChoice.symm p))
  | j + 1, p => (classify j (restrictPlacement p)).bind
      (fun s => M.step s (M.columnChoice.symm (extractNewChoice p)))

theorem classify_sound (j : ℕ) (p : Placement n (j + 1)) :
    match M.classify j p with
    | none => ¬ meetsCut p
    | some s => Represents (k := j + 1) (by omega) p (M.state s) := by
  induction j with
  | zero =>
    simpa only [classify, Equiv.apply_symm_apply] using
      M.initial_valid (M.initialChoice.symm p)
  | succ j ih =>
    simp only [classify]
    cases hold : M.classify j (restrictPlacement p) with
    | none =>
      simp only [Option.bind_none]
      intro live
      have bad := ih (restrictPlacement p)
      rw [hold] at bad
      exact bad (meetsCut_prefix (by omega) p live)
    | some s =>
      simp only [Option.bind_some]
      apply M.step_valid (j + 1) (by omega) p s
      · have hs := ih (restrictPlacement p)
        simpa only [hold] using hs
      · exact (M.columnChoice.apply_symm_apply _).symm

theorem singleLoop_classified (j : ℕ) (p : Placement n (j + 1)) :
    singleLoop p ↔ ∃ s, M.classify j p = some s ∧ M.accept s = true := by
  have hs := M.classify_sound j p
  cases h : M.classify j p with
  | none =>
    rw [h] at hs
    constructor
    · intro single
      exact False.elim (hs (singleLoop_meetsCut M.positive (by omega) p single))
    · rintro ⟨s, hsome, _⟩
      simp only [h, reduceCtorEq] at hsome
  | some s =>
    rw [h] at hs
    rw [represented_singleLoop M.positive (by omega) p (M.state s) hs, M.closing_valid]
    simp [h]

noncomputable def placementStepEquiv (j : ℕ) :
    Placement n (j + 1 + 1) ≃ Placement n (j + 1) × Fin b :=
  (normalizedPlacementEquiv n (j + 1) (by omega)).trans
    (Equiv.prodCongr (Equiv.refl _) M.columnChoice.symm)

noncomputable def stateCount (j : ℕ) (s : Fin d) : ℕ :=
  Nat.card {p : Placement n (j + 1) // M.classify j p = some s}

noncomputable def pulledFiberEquiv {A B C : Type*} (e : A ≃ B) (f : B → C) (c : C) :
    {a : A // f (e a) = c} ≃ {b : B // f b = c} where
  toFun a := ⟨e a.val, a.property⟩
  invFun b := ⟨e.symm b.val, by simpa only [Equiv.apply_symm_apply] using b.property⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.val)
  right_inv b := Subtype.ext (e.apply_symm_apply b.val)

theorem stateCount_zero (s : Fin d) :
    M.stateCount 0 s = Nat.card {x : Fin i // M.start x = s} := by
  unfold stateCount
  have h := Nat.card_congr (pulledFiberEquiv M.initialChoice.symm M.start s)
  simpa only [classify, Option.some.injEq] using h

theorem stateCount_succ (j : ℕ) (t : Fin d) :
    M.stateCount (j + 1) t =
      ∑ s : Fin d, M.stateCount j s * Nat.card {x : Fin b // M.step s x = some t} := by
  let f : Placement n (j + 1) × Fin b → Option (Fin d) :=
    fun px => (M.classify j px.1).bind (fun s => M.step s px.2)
  have h := Nat.card_congr (pulledFiberEquiv (M.placementStepEquiv j) f (some t))
  change M.stateCount (j + 1) t = Nat.card {px // f px = some t} at h
  rw [h]
  exact optionStep_count (M.classify j) M.step t

theorem T_eq_stateCount (j : ℕ) :
    T n (j + 1) = ∑ s : Fin d, M.stateCount j s * (if M.accept s then 1 else 0) := by
  have e : {p : Placement n (j + 1) // singleLoop p} ≃
      {p : Placement n (j + 1) // ∃ s, M.classify j p = some s ∧ M.accept s = true} :=
    Equiv.subtypeEquivRight (M.singleLoop_classified j)
  change Nat.card _ = _
  rw [Nat.card_congr e]
  exact accepted_count (M.classify j) M.accept

theorem stateCount_evolve (A : Matrix (Fin d) (Fin d) ℤ) (v : Fin d → ℤ)
    (initial : ∀ s, (Nat.card {x : Fin i // M.start x = s} : ℤ) = v s)
    (transition : ∀ s t, (Nat.card {x : Fin b // M.step s x = some t} : ℤ) = A s t)
    (j : ℕ) : (fun s => (M.stateCount j s : ℤ)) = evolve A v j := by
  induction j with
  | zero => funext s; simpa only [evolve, M.stateCount_zero] using initial s
  | succ j ih =>
    funext t
    rw [M.stateCount_succ]
    simp only [Nat.cast_sum, Nat.cast_mul, transition, evolve, Matrix.vecMul, dotProduct]
    exact Finset.sum_congr rfl (fun s _ => by rw [congrFun ih s])

theorem T_eq_evolve (A : Matrix (Fin d) (Fin d) ℤ) (v w : Fin d → ℤ)
    (initial : ∀ s, (Nat.card {x : Fin i // M.start x = s} : ℤ) = v s)
    (transition : ∀ s t, (Nat.card {x : Fin b // M.step s x = some t} : ℤ) = A s t)
    (closing : ∀ s, (if M.accept s then (1 : ℤ) else 0) = w s) (j : ℕ) :
    (T n (j + 1) : ℤ) = evolve A v j ⬝ᵥ w := by
  rw [M.T_eq_stateCount]
  have he := M.stateCount_evolve A v initial transition j
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    closing, dotProduct]
  exact Finset.sum_congr rfl (fun s _ => by rw [congrFun he s])

end StripAutomaton
end OMA.S_oeis_a400778

/- Source: ChoiceCertificatesEfficient.lean -/

namespace OMA.S_oeis_a400778


set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
def first_choice_bijective_2 :
    Function.Bijective (fun i : Fin 2 => firstChoice 2 i.val) := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
def first_choice_bijective_3 :
    Function.Bijective (fun i : Fin 4 => firstChoice 3 i.val) := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
def first_choice_bijective_4 :
    Function.Bijective (fun i : Fin 8 => firstChoice 4 i.val) := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
def mask_choice_bijective_2 :
    Function.Bijective (fun i : Fin 8 => maskChoice 2 i.val) := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
def mask_choice_bijective_3 :
    Function.Bijective (fun i : Fin 32 => maskChoice 3 i.val) := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
def mask_choice_bijective_4 :
    Function.Bijective (fun i : Fin 128 => maskChoice 4 i.val) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor <;> decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
noncomputable def firstChoiceEquiv2 : Fin 2 ≃ Placement 2 1 :=
  Equiv.ofBijective _ first_choice_bijective_2
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
noncomputable def firstChoiceEquiv3 : Fin 4 ≃ Placement 3 1 :=
  Equiv.ofBijective _ first_choice_bijective_3
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
noncomputable def firstChoiceEquiv4 : Fin 8 ≃ Placement 4 1 :=
  Equiv.ofBijective _ first_choice_bijective_4
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
noncomputable def maskChoiceEquiv2 : Fin 8 ≃ NewChoice 2 :=
  Equiv.ofBijective _ mask_choice_bijective_2
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
noncomputable def maskChoiceEquiv3 : Fin 32 ≃ NewChoice 3 :=
  Equiv.ofBijective _ mask_choice_bijective_3
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
noncomputable def maskChoiceEquiv4 : Fin 128 ≃ NewChoice 4 :=
  Equiv.ofBijective _ mask_choice_bijective_4

end OMA.S_oeis_a400778

/- Source: AutomatonData2.lean -/

namespace OMA.S_oeis_a400778
open A400778Research

def state2 (s : Fin 2) : List ℕ := states2.getD s.val []
def start2 (x : Fin 2) : Fin 2 :=
  ⟨((firstTags2.getD x.val none).getD 0) % 2, Nat.mod_lt _ (by decide)⟩
def step2 (s : Fin 2) (x : Fin 8) : Option (Fin 2) :=
  ((tags2.getD s.val []).getD x.val none).map
    (fun j => ⟨j % 2, Nat.mod_lt _ (by decide)⟩)
def accept2 (s : Fin 2) : Bool := decide (w2 s = 1)


set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
def initial_state_2 : ∀ x : Fin 2,
    state2 (start2 x) = states2.getD ((firstTags2.getD x.val none).getD 0) [] := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
def transition_state_2 : ∀ s : Fin 2, ∀ x : Fin 8,
    (step2 s x).map state2 =
      (((tags2.getD s.val []).getD x.val none).map (fun j => states2.getD j [])) := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
def initial_count_2 : ∀ s : Fin 2,
    (Nat.card {x : Fin 2 // start2 x = s} : ℤ) = v2 s := by
  simp only [Nat.card_eq_fintype_card]
  decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
def transition_count_2 : ∀ s t : Fin 2,
    (Nat.card {x : Fin 8 // step2 s x = some t} : ℤ) = m2 s t := by
  intro s t
  simp only [Nat.card_eq_fintype_card]
  fin_cases s <;> fin_cases t <;> decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
def closing_count_2 : ∀ s : Fin 2,
    (if accept2 s then (1 : ℤ) else 0) = w2 s := by decide +kernel

end OMA.S_oeis_a400778

/- Source: PrimitiveCertificates2.lean -/

namespace OMA.S_oeis_a400778
set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
def primitive_graph_2 :
    ∀ mask : Fin 8, ∀ a b : Fin 20,
      primitiveGraph 2 mask.val a b ↔
        A400778Research.edgeRelation (primitiveEdges 2 mask.val) a b := by decide

end OMA.S_oeis_a400778

/- Source: ForestCertificates2.lean -/

/-! Untrusted graph data generated by generate_graph_certificates.py.
Every edge, decreasing path, sealed component, and output boundary relation
is checked below by ordinary kernel reduction (no native_decide). -/

namespace OMA.S_oeis_a400778
open A400778Research


set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
def forestData2 : List (List (List ℕ × List ℕ × List ℕ)) :=
  [[([0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2], [0, 0, 2, 2, 11, 4, 7, 19, 9, 0, 1, 10, 8, 12, 15, 16, 17, 2, 3, 18], [0, 1, 0, 1, 4, 5, 5, 4, 2, 1, 2, 3, 3, 4, 4, 3, 2, 1, 2, 3]),
      ([0, 0, 2, 2, 4, 4, 2, 2, 4, 4, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2], [0, 0, 2, 2, 4, 4, 7, 19, 9, 10, 11, 4, 8, 12, 15, 16, 17, 2, 3, 18], [0, 1, 0, 1, 0, 1, 5, 4, 4, 3, 2, 1, 5, 6, 4, 3, 2, 1, 2, 3]),
      ([0, 0, 2, 2, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 6, 6, 6, 6, 6, 6], [0, 0, 2, 2, 11, 4, 6, 6, 9, 0, 1, 10, 8, 12, 15, 16, 17, 18, 19, 7], [0, 1, 0, 1, 4, 5, 0, 1, 2, 1, 2, 3, 3, 4, 7, 6, 5, 4, 3, 2]),
      ([0, 0, 2, 2, 4, 4, 6, 6, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6], [0, 0, 2, 2, 4, 4, 6, 6, 9, 10, 11, 4, 8, 12, 15, 16, 17, 18, 19, 7], [0, 1, 0, 1, 0, 1, 0, 1, 4, 3, 2, 1, 5, 6, 7, 6, 5, 4, 3, 2]),
      ([0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2], [0, 0, 2, 2, 11, 4, 7, 8, 9, 0, 1, 10, 19, 12, 15, 16, 17, 2, 3, 18], [0, 1, 0, 1, 4, 5, 4, 3, 2, 1, 2, 3, 4, 5, 4, 3, 2, 1, 2, 3]),
      ([0, 0, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2], [0, 0, 2, 2, 4, 4, 7, 8, 9, 10, 11, 4, 19, 12, 15, 16, 17, 2, 3, 18], [0, 1, 0, 1, 0, 1, 6, 5, 4, 3, 2, 1, 4, 5, 4, 3, 2, 1, 2, 3]),
      ([0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 12, 12, 12, 12, 12, 12, 12, 12], [0, 0, 2, 2, 11, 4, 7, 8, 9, 0, 1, 10, 12, 12, 15, 16, 17, 18, 19, 12], [0, 1, 0, 1, 4, 5, 4, 3, 2, 1, 2, 3, 0, 1, 6, 5, 4, 3, 2, 1]),
      ([0, 0, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 12, 12, 12, 12, 12, 12, 12, 12], [0, 0, 2, 2, 4, 4, 7, 8, 9, 10, 11, 4, 12, 12, 15, 16, 17, 18, 19, 12], [0, 1, 0, 1, 0, 1, 6, 5, 4, 3, 2, 1, 0, 1, 6, 5, 4, 3, 2, 1])],
    [([0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1], [0, 1, 0, 1, 11, 4, 7, 19, 9, 0, 1, 10, 8, 12, 15, 16, 17, 2, 3, 18], [0, 0, 1, 1, 3, 4, 5, 4, 2, 1, 1, 2, 3, 4, 5, 4, 3, 2, 2, 3]),
      ([0, 0, 0, 0, 4, 4, 0, 0, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 4, 4, 7, 19, 9, 10, 11, 4, 8, 12, 15, 16, 17, 2, 3, 18], [0, 1, 1, 2, 0, 1, 6, 5, 4, 3, 2, 1, 5, 6, 5, 4, 3, 2, 3, 4]),
      ([0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 6, 6, 6, 6, 6, 6], [0, 3, 0, 2, 11, 4, 6, 6, 9, 0, 1, 10, 8, 12, 15, 16, 17, 18, 19, 7], [0, 3, 1, 2, 6, 7, 0, 1, 2, 1, 4, 5, 3, 4, 7, 6, 5, 4, 3, 2]),
      ([0, 0, 0, 0, 4, 4, 6, 6, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6], [0, 0, 0, 2, 4, 4, 6, 6, 9, 10, 11, 4, 8, 12, 15, 16, 17, 18, 19, 7], [0, 1, 1, 2, 0, 1, 0, 1, 4, 3, 2, 1, 5, 6, 7, 6, 5, 4, 3, 2]),
      ([0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1], [0, 1, 0, 1, 11, 4, 7, 8, 9, 0, 1, 10, 19, 12, 15, 16, 17, 2, 3, 18], [0, 0, 1, 1, 3, 4, 4, 3, 2, 1, 1, 2, 4, 5, 5, 4, 3, 2, 2, 3]),
      ([0, 0, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 4, 4, 7, 8, 9, 10, 11, 4, 19, 12, 15, 16, 17, 2, 3, 18], [0, 1, 1, 2, 0, 1, 6, 5, 4, 3, 2, 1, 5, 6, 5, 4, 3, 2, 3, 4]),
      ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 12, 12, 12, 12, 12, 12, 12], [0, 3, 0, 2, 11, 4, 7, 8, 9, 0, 1, 10, 12, 12, 15, 16, 17, 18, 19, 12], [0, 3, 1, 2, 6, 7, 4, 3, 2, 1, 4, 5, 0, 1, 6, 5, 4, 3, 2, 1]),
      ([0, 0, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 12, 12, 12, 12, 12, 12, 12, 12], [0, 0, 0, 2, 4, 4, 7, 8, 9, 10, 11, 4, 12, 12, 15, 16, 17, 18, 19, 12], [0, 1, 1, 2, 0, 1, 6, 5, 4, 3, 2, 1, 0, 1, 6, 5, 4, 3, 2, 1])]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
def transitionForest2 (i mask : ℕ) : ComponentForest (Fin 20) :=
  forestFromData ((forestData2.getD i []).getD mask ([], [], []))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
private def old_state_edges_2_0 :
    ∀ a b : Fin 20, stateOldGraph 2 (states2.getD 0 []) a b ↔
      (a = b ∧ a.val < 4) ∨
        edgeRelation (stateEdges 2 (states2.getD 0 [])) a b := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
private def old_state_edges_2_1 :
    ∀ a b : Fin 20, stateOldGraph 2 (states2.getD 1 []) a b ↔
      (a = b ∧ a.val < 4) ∨
        edgeRelation (stateEdges 2 (states2.getD 1 [])) a b := by decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
def old_state_edges_2 :
    ∀ i : Fin 2, ∀ a b : Fin 20,
      stateOldGraph 2 (states2.getD i.val []) a b ↔
        (a = b ∧ a.val < 4) ∨
          edgeRelation (stateEdges 2 (states2.getD i.val [])) a b := by
  intro i
  fin_cases i
  · exact old_state_edges_2_0
  · exact old_state_edges_2_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
private def transition_forests_2_0 :
    ∀ mask : Fin 8,
      validListForest (transitionEdges 2 (states2.getD 0 []) mask.val)
          (transitionForest2 0 mask.val) ∧
        outcomeCheck (n := 2) (transitionForest2 0 mask.val)
          (((tags2.getD 0 []).getD mask.val none).map
            (fun j => states2.getD j [])) := by
  intro mask
  fin_cases mask <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
private def transition_forests_2_1 :
    ∀ mask : Fin 8,
      validListForest (transitionEdges 2 (states2.getD 1 []) mask.val)
          (transitionForest2 1 mask.val) ∧
        outcomeCheck (n := 2) (transitionForest2 1 mask.val)
          (((tags2.getD 1 []).getD mask.val none).map
            (fun j => states2.getD j [])) := by
  intro mask
  fin_cases mask <;> decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
def transition_forests_2 :
    ∀ i : Fin 2, ∀ mask : Fin 8,
      validListForest (transitionEdges 2 (states2.getD i.val []) mask.val)
          (transitionForest2 i.val mask.val) ∧
        outcomeCheck (n := 2) (transitionForest2 i.val mask.val)
          (((tags2.getD i.val []).getD mask.val none).map
            (fun j => states2.getD j [])) := by
  intro i
  fin_cases i
  · exact transition_forests_2_0
  · exact transition_forests_2_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
def transition_root_2 (i : Fin 2) (mask : Fin 8) (a b : Fin 20) :
    Relation.EqvGen (transitionGraph 2 (states2.getD i.val []) mask.val) a b ↔
      (transitionForest2 i.val mask.val).root a =
        (transitionForest2 i.val mask.val).root b := by
  exact (transition_connectivity_iff (n := 2) (old_state_edges_2 i) (primitive_graph_2 mask) a b).trans
    ((transitionForest2 i.val mask.val).connected_iff
      (validListForest_sound _ _ (transition_forests_2 i mask).1) a b)

end OMA.S_oeis_a400778

/- Source: EndpointCertificates2.lean -/

namespace OMA.S_oeis_a400778
open A400778Research

def firstForestData2 : List (List ℕ × List ℕ × List ℕ) :=
  [([0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2], [0, 0, 2, 2, 5, 6, 7, 0, 4, 8, 11, 12, 13, 14, 15, 3], [0, 1, 0, 1, 4, 3, 2, 1, 5, 6, 7, 6, 5, 4, 3, 2]),
    ([0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8], [0, 0, 3, 4, 5, 6, 7, 0, 8, 8, 11, 12, 13, 14, 15, 8], [0, 1, 6, 5, 4, 3, 2, 1, 0, 1, 6, 5, 4, 3, 2, 1])]

def firstForest2 (m : ℕ) : ComponentForest (Fin 16) :=
  forestFromData (firstForestData2.getD m ([], [], []))

def closingForestData2 : List (List ℕ × List ℕ × List ℕ) :=
  [([0, 0, 2, 2], [0, 0, 2, 2], [0, 1, 0, 1]),
    ([0, 0, 0, 0], [0, 0, 0, 2], [0, 1, 1, 2])]

def closingForest2 (i : ℕ) : ComponentForest (Fin 4) :=
  forestFromData (closingForestData2.getD i ([], [], []))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
def first_edges_2 : ∀ m : Fin 2, ∀ a b : Fin 16,
    firstGraph 2 m.val a b ↔ edgeRelation (firstEdges 2 m.val) a b := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
def first_forests_2 : ∀ m : Fin 2,
    validListForest (firstEdges 2 m.val) (firstForest2 m.val) ∧
      firstOutcomeCheck (n := 2) (firstForest2 m.val)
        (states2.getD ((firstTags2.getD m.val none).getD 0) []) := by
  intro m
  fin_cases m <;> unfold validListForest firstOutcomeCheck <;> decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
def closing_edges_2 : ∀ i : Fin 2, ∀ a b : Fin 4,
    closingGraph 2 (states2.getD i.val []) a b ↔
      a = b ∨ edgeRelation (closingEdges 2 (states2.getD i.val [])) a b := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
def closing_forests_2 : ∀ i : Fin 2,
    validListForest (closingEdges 2 (states2.getD i.val [])) (closingForest2 i.val) ∧
      ((∀ a b : Fin 4, (closingForest2 i.val).root a = (closingForest2 i.val).root b) ↔
        w2 i = 1) := by decide +kernel

def first_root_2 (m : Fin 2) (a b : Fin 16) :
    Relation.EqvGen (firstGraph 2 m.val) a b ↔
      (firstForest2 m.val).root a = (firstForest2 m.val).root b :=
  firstGraph_roots _ (first_edges_2 m) (first_forests_2 m).1 a b

def closing_accepted_2 (i : Fin 2) :
    (∀ a b : Fin 4, Relation.EqvGen (closingGraph 2 (states2.getD i.val [])) a b) ↔
      w2 i = 1 := by
  have h := (closingForest2 i.val).connected_iff
    (validListForest_sound _ _ (closing_forests_2 i).1)
  simp only [closing_connectivity_iff (n := 2) (closing_edges_2 i), h]
  exact (closing_forests_2 i).2

end OMA.S_oeis_a400778

/- Source: Automaton2.lean -/

namespace OMA.S_oeis_a400778
open A400778Research

theorem transition_outcome_2 (s : Fin 2) (x : Fin 8) :
    NumericOutcome 2 (state2 s) x.val ((step2 s x).map state2) := by
  rw [transition_state_2]
  exact outcomeCheck_sound (n := 2) (transitionForest2 s.val x.val) _
    (transition_root_2 s x) (transition_forests_2 s x).2

noncomputable def automaton2 : StripAutomaton 2 2 2 8 where
  positive := by decide
  state := state2
  initialChoice := firstChoiceEquiv2
  columnChoice := maskChoiceEquiv2
  start := start2
  step := step2
  accept := accept2
  initial_valid x := by
    change Represents (k := 1) (by decide) (firstChoice 2 x.val) (state2 (start2 x))
    rw [initial_state_2]
    exact represents_first _ (firstForest2 x.val) (first_root_2 x) (first_forests_2 x).2
  step_valid k hk p s x hs hm := by
    have out := transition_outcome_2 s x
    cases h : step2 s x with
    | none =>
      simp only [h, Option.map_none] at out ⊢
      exact represents_step_none hk p (state2 s) x.val hs hm out
    | some t =>
      simp only [h, Option.map_some] at out ⊢
      exact represents_step_some hk p (state2 s) (state2 t) x.val hs hm out
  closing_valid s := by
    simpa only [state2, accept2, decide_eq_true_eq] using closing_accepted_2 s

theorem literal_transfer_2 (j : ℕ) : (T 2 (j + 1) : ℤ) = f2 j := by
  exact automaton2.T_eq_evolve m2 v2 w2
    initial_count_2 transition_count_2 closing_count_2 j

end OMA.S_oeis_a400778

/- Source: AutomatonData3.lean -/

namespace OMA.S_oeis_a400778
open A400778Research

def state3 (s : Fin 6) : List ℕ := states3.getD s.val []
def start3 (x : Fin 4) : Fin 6 :=
  ⟨((firstTags3.getD x.val none).getD 0) % 6, Nat.mod_lt _ (by decide)⟩
def step3 (s : Fin 6) (x : Fin 32) : Option (Fin 6) :=
  ((tags3.getD s.val []).getD x.val none).map
    (fun j => ⟨j % 6, Nat.mod_lt _ (by decide)⟩)
def accept3 (s : Fin 6) : Bool := decide (w3 s = 1)


set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
def initial_state_3 : ∀ x : Fin 4,
    state3 (start3 x) = states3.getD ((firstTags3.getD x.val none).getD 0) [] := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
def transition_state_3 : ∀ s : Fin 6, ∀ x : Fin 32,
    (step3 s x).map state3 =
      (((tags3.getD s.val []).getD x.val none).map (fun j => states3.getD j [])) := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
def initial_count_3 : ∀ s : Fin 6,
    (Nat.card {x : Fin 4 // start3 x = s} : ℤ) = v3 s := by
  simp only [Nat.card_eq_fintype_card]
  decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
def transition_count_3 : ∀ s t : Fin 6,
    (Nat.card {x : Fin 32 // step3 s x = some t} : ℤ) = m3 s t := by
  intro s t
  simp only [Nat.card_eq_fintype_card]
  fin_cases s <;> fin_cases t <;> decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
def closing_count_3 : ∀ s : Fin 6,
    (if accept3 s then (1 : ℤ) else 0) = w3 s := by decide +kernel

end OMA.S_oeis_a400778

/- Source: PackedForests.lean -/

/-! Compact, untrusted path certificates.  Base-(N+1) digits encode vertex
numbers plus one; zero separates paths.  No graph property is assumed here:
the ordinary validListForest and outcomeCheck tests still certify every case. -/

namespace OMA.S_oeis_a400778
open A400778Research

def pathDigits (base : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, code => code % base :: pathDigits base fuel (code / base)

def pathLabels : List ℕ → ℕ → ℕ → ℕ → List (ℕ × (ℕ × ℕ × ℕ))
  | [], _, _, _ => []
  | 0 :: rest, _, _, _ => pathLabels rest 0 0 0
  | (v + 1) :: rest, root, previous, depth =>
    let r := if depth = 0 then v else root
    let p := if depth = 0 then v else previous
    (v, (r, p, depth)) :: pathLabels rest r v (depth + 1)

def packedLabels (N code : ℕ) : List (ℕ × (ℕ × ℕ × ℕ)) :=
  pathLabels (pathDigits (N + 1) (2 * N) code) 0 0 0

def packedLabel (N code v : ℕ) : ℕ × ℕ × ℕ :=
  ((packedLabels N code).find? (fun e => e.1 == v)).map Prod.snd |>.getD (v, v, 0)

def packedForest {N : ℕ} (code : ℕ) : ComponentForest (Fin N) where
  root a := ⟨(packedLabel N code a.val).1 % N, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩
  parent a := ⟨(packedLabel N code a.val).2.1 % N, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩
  rank a := (packedLabel N code a.val).2.2

end OMA.S_oeis_a400778

/- Source: PrimitiveCertificates3Split.lean -/

namespace OMA.S_oeis_a400778
open A400778Research


set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private def primitive_graph_3_mask_0 :
    ∀ a b : Fin 30, primitiveGraph 3 0 a b ↔
      edgeRelation (primitiveEdges 3 0) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private def primitive_graph_3_mask_1 :
    ∀ a b : Fin 30, primitiveGraph 3 1 a b ↔
      edgeRelation (primitiveEdges 3 1) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private def primitive_graph_3_mask_2 :
    ∀ a b : Fin 30, primitiveGraph 3 2 a b ↔
      edgeRelation (primitiveEdges 3 2) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private def primitive_graph_3_mask_3 :
    ∀ a b : Fin 30, primitiveGraph 3 3 a b ↔
      edgeRelation (primitiveEdges 3 3) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private def primitive_graph_3_mask_4 :
    ∀ a b : Fin 30, primitiveGraph 3 4 a b ↔
      edgeRelation (primitiveEdges 3 4) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private def primitive_graph_3_mask_5 :
    ∀ a b : Fin 30, primitiveGraph 3 5 a b ↔
      edgeRelation (primitiveEdges 3 5) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private def primitive_graph_3_mask_6 :
    ∀ a b : Fin 30, primitiveGraph 3 6 a b ↔
      edgeRelation (primitiveEdges 3 6) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private def primitive_graph_3_mask_7 :
    ∀ a b : Fin 30, primitiveGraph 3 7 a b ↔
      edgeRelation (primitiveEdges 3 7) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private def primitive_graph_3_mask_8 :
    ∀ a b : Fin 30, primitiveGraph 3 8 a b ↔
      edgeRelation (primitiveEdges 3 8) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private def primitive_graph_3_mask_9 :
    ∀ a b : Fin 30, primitiveGraph 3 9 a b ↔
      edgeRelation (primitiveEdges 3 9) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private def primitive_graph_3_mask_10 :
    ∀ a b : Fin 30, primitiveGraph 3 10 a b ↔
      edgeRelation (primitiveEdges 3 10) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private def primitive_graph_3_mask_11 :
    ∀ a b : Fin 30, primitiveGraph 3 11 a b ↔
      edgeRelation (primitiveEdges 3 11) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private def primitive_graph_3_mask_12 :
    ∀ a b : Fin 30, primitiveGraph 3 12 a b ↔
      edgeRelation (primitiveEdges 3 12) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private def primitive_graph_3_mask_13 :
    ∀ a b : Fin 30, primitiveGraph 3 13 a b ↔
      edgeRelation (primitiveEdges 3 13) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private def primitive_graph_3_mask_14 :
    ∀ a b : Fin 30, primitiveGraph 3 14 a b ↔
      edgeRelation (primitiveEdges 3 14) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private def primitive_graph_3_mask_15 :
    ∀ a b : Fin 30, primitiveGraph 3 15 a b ↔
      edgeRelation (primitiveEdges 3 15) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private def primitive_graph_3_mask_16 :
    ∀ a b : Fin 30, primitiveGraph 3 16 a b ↔
      edgeRelation (primitiveEdges 3 16) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private def primitive_graph_3_mask_17 :
    ∀ a b : Fin 30, primitiveGraph 3 17 a b ↔
      edgeRelation (primitiveEdges 3 17) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private def primitive_graph_3_mask_18 :
    ∀ a b : Fin 30, primitiveGraph 3 18 a b ↔
      edgeRelation (primitiveEdges 3 18) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private def primitive_graph_3_mask_19 :
    ∀ a b : Fin 30, primitiveGraph 3 19 a b ↔
      edgeRelation (primitiveEdges 3 19) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private def primitive_graph_3_mask_20 :
    ∀ a b : Fin 30, primitiveGraph 3 20 a b ↔
      edgeRelation (primitiveEdges 3 20) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private def primitive_graph_3_mask_21 :
    ∀ a b : Fin 30, primitiveGraph 3 21 a b ↔
      edgeRelation (primitiveEdges 3 21) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private def primitive_graph_3_mask_22 :
    ∀ a b : Fin 30, primitiveGraph 3 22 a b ↔
      edgeRelation (primitiveEdges 3 22) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private def primitive_graph_3_mask_23 :
    ∀ a b : Fin 30, primitiveGraph 3 23 a b ↔
      edgeRelation (primitiveEdges 3 23) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private def primitive_graph_3_mask_24 :
    ∀ a b : Fin 30, primitiveGraph 3 24 a b ↔
      edgeRelation (primitiveEdges 3 24) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private def primitive_graph_3_mask_25 :
    ∀ a b : Fin 30, primitiveGraph 3 25 a b ↔
      edgeRelation (primitiveEdges 3 25) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private def primitive_graph_3_mask_26 :
    ∀ a b : Fin 30, primitiveGraph 3 26 a b ↔
      edgeRelation (primitiveEdges 3 26) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private def primitive_graph_3_mask_27 :
    ∀ a b : Fin 30, primitiveGraph 3 27 a b ↔
      edgeRelation (primitiveEdges 3 27) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private def primitive_graph_3_mask_28 :
    ∀ a b : Fin 30, primitiveGraph 3 28 a b ↔
      edgeRelation (primitiveEdges 3 28) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private def primitive_graph_3_mask_29 :
    ∀ a b : Fin 30, primitiveGraph 3 29 a b ↔
      edgeRelation (primitiveEdges 3 29) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private def primitive_graph_3_mask_30 :
    ∀ a b : Fin 30, primitiveGraph 3 30 a b ↔
      edgeRelation (primitiveEdges 3 30) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
private def primitive_graph_3_mask_31 :
    ∀ a b : Fin 30, primitiveGraph 3 31 a b ↔
      edgeRelation (primitiveEdges 3 31) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def primitive_graph_3 :
    ∀ mask : Fin 32, ∀ a b : Fin 30, primitiveGraph 3 mask.val a b ↔
      edgeRelation (primitiveEdges 3 mask.val) a b := by
  intro mask
  fin_cases mask
  · exact primitive_graph_3_mask_0
  · exact primitive_graph_3_mask_1
  · exact primitive_graph_3_mask_2
  · exact primitive_graph_3_mask_3
  · exact primitive_graph_3_mask_4
  · exact primitive_graph_3_mask_5
  · exact primitive_graph_3_mask_6
  · exact primitive_graph_3_mask_7
  · exact primitive_graph_3_mask_8
  · exact primitive_graph_3_mask_9
  · exact primitive_graph_3_mask_10
  · exact primitive_graph_3_mask_11
  · exact primitive_graph_3_mask_12
  · exact primitive_graph_3_mask_13
  · exact primitive_graph_3_mask_14
  · exact primitive_graph_3_mask_15
  · exact primitive_graph_3_mask_16
  · exact primitive_graph_3_mask_17
  · exact primitive_graph_3_mask_18
  · exact primitive_graph_3_mask_19
  · exact primitive_graph_3_mask_20
  · exact primitive_graph_3_mask_21
  · exact primitive_graph_3_mask_22
  · exact primitive_graph_3_mask_23
  · exact primitive_graph_3_mask_24
  · exact primitive_graph_3_mask_25
  · exact primitive_graph_3_mask_26
  · exact primitive_graph_3_mask_27
  · exact primitive_graph_3_mask_28
  · exact primitive_graph_3_mask_29
  · exact primitive_graph_3_mask_30
  · exact primitive_graph_3_mask_31

end OMA.S_oeis_a400778

/- Source: PackedForestCertificates3.lean -/

/-! Untrusted graph data generated by generate_graph_certificates.py.
Every edge, decreasing path, sealed component, and output boundary relation
is checked below by ordinary kernel reduction (no native_decide). -/

namespace OMA.S_oeis_a400778
open A400778Research


set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
def packedData3 : List (List ℕ) :=
  [[441541145329399917816130837220721254912539601925,13687775505211397452300055953842358902299715526875,13687775505211397452300474681364047330250960931705,424321040661553321021314715122285467565119342540805,13687789693116007927093297731043188123675336930075,424321480486596245739892229662338832161275000394915,424321480486596245752366541260958789256826853778885,13153965895084483618323362779089732218734332234166875,441541145329399917816130837224837238827946872645,13687775505211397452300055953969954403677340919195,13687775505211397452300474803983324154148962951225,424321040661553321021314718923483049105957405145925,13687789693116007927093297853662464947573338949595,424321480486596245739892233463536413702113063000035,424321480486596245752370194211834650002205017299205,13153965895084483618323476020566883901841055303296795,441541145329504498698351436755125250438472450245,13687775505214639459648894539408882763603633824795,13687775505214639459649313266930571191554879229625,424321040661653823249128711274847707265540809776325,13687789696231576989327178460472618836740821231195,424321480583178886669142532274651184266305013729635,424321480583178886681616843873271141361856867113605,13153965898078545487130122160071415133990262647543195,441541145329504498698351436759241234353879720965,13687775505214639459648894539536478264981259217115,13687775505214639459649313389549848015452881249145,424321040661653823249128715076045288806378872381445,13687789696231576989327178583091895660638823250715,424321480583178886669142536075848765807143076334755,424321480583178886681620496824147002107235030633925,13153965898078545487130235401548566817096985716673115],
    [441541143360935125462626805273970119265175409605,13687775444188988889341430963493073697231425564955,441541143045269408909950049108729823053957268165,13687775434403351676208451522370624514683663180315,441541603003742191196569216370703910612296092805,13687789693116007927093645707491821228992166744155,2750393272897811323655978984867191946449161113925,85262191459832151033335348530882950339934982398875,441541143360935125462626805278086103180582680325,13687775444188988889341430963620669198609050957275,441541143045269408909950049112845806969364538885,13687775434403351676208451522498220016061288572635,441541603003742191196569216374819894527703363525,13687789693116007927093645707619416730369792136475,2750393272897811323655978984871307930364568384645,85262191459832151033335348531010545841312607791195,441541143360830544580406205739566123739242561285,13687775444185746881992592377926549835927507267035,441541143045269517735009591876195383923391121285,13687775434403355049785297348162056901636112627035,441541603104244419010565368932943611033763328325,13687789696231576989327526436921251942057651045275,2750393272897811432481038527634657507318594967045,85262191459832154406912194356674382726887431845595,441541143360830544580406205743682107654649832005,13687775444185746881992592378054145337305132659355,441541143045269517735009591880311367838798392005,13687775434403355049785297348289652403013738019355,441541603104244419010565368937059594949170599045,13687789696231576989327526437048847443435276437595,2750393272897811432481038527638773491234002237765,85262191459832154406912194356801978228265057237915],
    [441541145329399917816130759747962837345538907205,441541145329399917816130752012487276203338499525,441541145329399917816144344560130559040972522245,1656829367714830637376486043529840662244932111365,13687789693116007927090989740097170385157640526555,13687789693116007927090759292544728397865295331675,13687789693116007927495694879385767413820466183195,51361710399175112597859862401427340956058782094235,441541145329399917816130759743846853430131636485,441541145329399917816130752012491559225102711045,441541145329399917816144348515591101747359684165,1656829367714830637376486043529844945266696322885,13687789693116007927090989617477893561259638507035,13687789693116007927090759292672323899242920723995,13687789693116007927495812716510795179800406941915,51361710399175112597859862401554936457436407486555,441541145329504498698351359282366832871471755525,441541145329504498698351351546891271729271347845,441541145329504498698364944094534554566905370565,1656829367714830637489727520681523768968001241285,13687789696231576989324870469526601098223124827675,13687789696231576989324640021974159110930779632795,13687789696231576989729575608815198126885950484315,51361710399175115971436708227218773343011231540955,441541145329504498698351359278250848956064484805,441541145329504498698351351546895554751035559365,441541145329504498698364948049995097273292532485,1656829367714830637489727520681528051989765452805,13687789696231576989324870346907324274325122808155,13687789696231576989324640022101754612308405025115,13687789696231576989729693445940225892865891243035,51361710399175115971436708227346368844388856933275],
    [422673396537329652997556996833199994757341064065,441541142389306113791978436477006037377041313285,300636679520339322328728420568844247798788722365,441541142388977637500040167219810157776405290245,441541603003742191196483540003134528556782359045,441541603003742191196476117891710000451253945925,441541603003742191209538544496315077868486412485,1659103576149460142296307909255231198556478648965,300636679879621214402770626158412091364291548485,441541142389306113791978436477010320398805524805,422673741807223325279592840825799966691362060425,441541142388977637500040167219814440798169501765,441541603003742191196483536047673985850395197125,441541603003742191196476117891714283473018157445,441541603003742191209542345693896618706549017605,1659103576149460142296307909255235481578242860485,300436085020537451911296824103687050763203209605,441541142389306004966918893709540476507607460165,422873991037131528220869480207921018033828569145,441541142388977637613281644371493264499474420165,441541603104244419010479692565374228978249594565,441541603104244419010472270453949700872721181445,441541603104244419023534697058554778289953648005,1659103576149460142409549386406914305279547778885,422873991396413415489030798887925035358429402945,441541142389306004966918893709544759529371671685,300436430290435742644864988187124040204038825485,441541142388977637613281644371497547521238631685,441541603104244419010479688609913686271862432645,441541603104244419010472270453953983894485392965,441541603104244419023538498256136319128016253125,1659103576149460142409549386406918588301311990405],
    [441541143360935125462626727801211701698174714885,441541143360935125462626720065736140555974307205,300636677911051841159164856353456345644785864475,441541143042212129561808675041298117110206852485,441541603003742191196569138897945493045295398085,441541603003742191196569131162469931903094990405,441541603003742191209538544496315080451980998725,3261936326988653495995604919601029911964883264005,441541143360935125462626727797095717782767444165,441541143360935125462626720065740423577738518725,422673741807223325279531970366021430625028186825,441541143042212129561808675041302400131971064005,441541603003742191196569138893829509129888127365,441541603003742191196569131162474214924859201925,441541603003742191209542345693896621290043603845,3261936326988653495995604919601034194986647475525,441541143360830544580406128266807706172241866565,441541143360830544580406120531332145030041458885,422873989427844042245425029082969289638923718935,441541143042212129675050152192981223833275982405,441541603104244419010565291460185193466762633605,441541603104244419010565283724709632324562225925,441541603104244419023534697058554780873448234245,3261936326988653496108846396752713018687952393925,441541143360830544580406128262691722256834595845,441541143360830544580406120531336428051805670405,300436430290435742644804117727345504137704951885,441541143042212129675050152192985506855040193925,441541603104244419010565291456069209551355362885,441541603104244419010565283724713915346326437445,441541603104244419023538498256136321711510839365,3261936326988653496108846396752717301709716605445],
    [300636677911051841159151349013809160315784144795,441541142391354464252283851702757079141502670405,9319737015242607075934110546957146714969174540835,13687775414131988391820799838506095559982327408825,441541603003742191196557991323973810444449984965,3261331736003310392943589540399534130599270761285,13687789693116007927495694879385767493992223702585,101101283816102622181251276188106184155173138226105,422673398505899026241176273977802925805848467755,441541142391354464252283851702761362163266881925,13102885996023923083665491081346664349356686533685,13687775414131988391820799838633691061359952801145,441541603003742191196557995279434353150837146885,3261331736003310392943589540399538413621034972805,13687789693116007927495812716510795259972164461305,101101283816102622181251276188233779656550763618425,422873989427844042245411521743322104309921999255,441541142391354573077343394470222640010936523525,13109093672263165309608175901572047978787448029095,13687775414131991765397645664297527946934776855545,441541603104244419010554143886213510865917220485,3261331736003310501768649083166999691468704614405,13687789696231576989729575608815198207057708003705,101101283816102625554828122013897616542125587672825,300436086989106825154916101248289981811710613295,441541142391354573077343394470226923032700735045,9313529339003508021988927649547710628249666250545,13687775414131991765397645664425123448312402247865,441541603104244419010554147841674053572304382405,3261331736003310501768649083167003974490468825925,13687789696231576989729693445940225973037648762425,101101283816102625554828122014025212043503213065145]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
def transitionForest3 (i mask : ℕ) : ComponentForest (Fin 30) :=
  packedForest ((packedData3.getD i []).getD mask 0)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
private def old_state_edges_3_0 :
    ∀ a b : Fin 30, stateOldGraph 3 (states3.getD 0 []) a b ↔
      (a = b ∧ a.val < 6) ∨
        edgeRelation (stateEdges 3 (states3.getD 0 [])) a b := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
private def old_state_edges_3_1 :
    ∀ a b : Fin 30, stateOldGraph 3 (states3.getD 1 []) a b ↔
      (a = b ∧ a.val < 6) ∨
        edgeRelation (stateEdges 3 (states3.getD 1 [])) a b := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
private def old_state_edges_3_2 :
    ∀ a b : Fin 30, stateOldGraph 3 (states3.getD 2 []) a b ↔
      (a = b ∧ a.val < 6) ∨
        edgeRelation (stateEdges 3 (states3.getD 2 [])) a b := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
private def old_state_edges_3_3 :
    ∀ a b : Fin 30, stateOldGraph 3 (states3.getD 3 []) a b ↔
      (a = b ∧ a.val < 6) ∨
        edgeRelation (stateEdges 3 (states3.getD 3 [])) a b := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
private def old_state_edges_3_4 :
    ∀ a b : Fin 30, stateOldGraph 3 (states3.getD 4 []) a b ↔
      (a = b ∧ a.val < 6) ∨
        edgeRelation (stateEdges 3 (states3.getD 4 [])) a b := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
private def old_state_edges_3_5 :
    ∀ a b : Fin 30, stateOldGraph 3 (states3.getD 5 []) a b ↔
      (a = b ∧ a.val < 6) ∨
        edgeRelation (stateEdges 3 (states3.getD 5 [])) a b := by decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
def old_state_edges_3 :
    ∀ i : Fin 6, ∀ a b : Fin 30,
      stateOldGraph 3 (states3.getD i.val []) a b ↔
        (a = b ∧ a.val < 6) ∨
          edgeRelation (stateEdges 3 (states3.getD i.val [])) a b := by
  intro i
  fin_cases i
  · exact old_state_edges_3_0
  · exact old_state_edges_3_1
  · exact old_state_edges_3_2
  · exact old_state_edges_3_3
  · exact old_state_edges_3_4
  · exact old_state_edges_3_5

set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
private def transition_forests_3_0 :
    ∀ mask : Fin 32,
      validListForest (transitionEdges 3 (states3.getD 0 []) mask.val)
          (transitionForest3 0 mask.val) ∧
        outcomeCheck (n := 3) (transitionForest3 0 mask.val)
          (((tags3.getD 0 []).getD mask.val none).map
            (fun j => states3.getD j [])) := by
  intro mask
  fin_cases mask <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
private def transition_forests_3_1 :
    ∀ mask : Fin 32,
      validListForest (transitionEdges 3 (states3.getD 1 []) mask.val)
          (transitionForest3 1 mask.val) ∧
        outcomeCheck (n := 3) (transitionForest3 1 mask.val)
          (((tags3.getD 1 []).getD mask.val none).map
            (fun j => states3.getD j [])) := by
  intro mask
  fin_cases mask <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
private def transition_forests_3_2 :
    ∀ mask : Fin 32,
      validListForest (transitionEdges 3 (states3.getD 2 []) mask.val)
          (transitionForest3 2 mask.val) ∧
        outcomeCheck (n := 3) (transitionForest3 2 mask.val)
          (((tags3.getD 2 []).getD mask.val none).map
            (fun j => states3.getD j [])) := by
  intro mask
  fin_cases mask <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
private def transition_forests_3_3 :
    ∀ mask : Fin 32,
      validListForest (transitionEdges 3 (states3.getD 3 []) mask.val)
          (transitionForest3 3 mask.val) ∧
        outcomeCheck (n := 3) (transitionForest3 3 mask.val)
          (((tags3.getD 3 []).getD mask.val none).map
            (fun j => states3.getD j [])) := by
  intro mask
  fin_cases mask <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
private def transition_forests_3_4 :
    ∀ mask : Fin 32,
      validListForest (transitionEdges 3 (states3.getD 4 []) mask.val)
          (transitionForest3 4 mask.val) ∧
        outcomeCheck (n := 3) (transitionForest3 4 mask.val)
          (((tags3.getD 4 []).getD mask.val none).map
            (fun j => states3.getD j [])) := by
  intro mask
  fin_cases mask <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
private def transition_forests_3_5 :
    ∀ mask : Fin 32,
      validListForest (transitionEdges 3 (states3.getD 5 []) mask.val)
          (transitionForest3 5 mask.val) ∧
        outcomeCheck (n := 3) (transitionForest3 5 mask.val)
          (((tags3.getD 5 []).getD mask.val none).map
            (fun j => states3.getD j [])) := by
  intro mask
  fin_cases mask <;> decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
def transition_forests_3 :
    ∀ i : Fin 6, ∀ mask : Fin 32,
      validListForest (transitionEdges 3 (states3.getD i.val []) mask.val)
          (transitionForest3 i.val mask.val) ∧
        outcomeCheck (n := 3) (transitionForest3 i.val mask.val)
          (((tags3.getD i.val []).getD mask.val none).map
            (fun j => states3.getD j [])) := by
  intro i
  fin_cases i
  · exact transition_forests_3_0
  · exact transition_forests_3_1
  · exact transition_forests_3_2
  · exact transition_forests_3_3
  · exact transition_forests_3_4
  · exact transition_forests_3_5

set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
def transition_root_3 (i : Fin 6) (mask : Fin 32) (a b : Fin 30) :
    Relation.EqvGen (transitionGraph 3 (states3.getD i.val []) mask.val) a b ↔
      (transitionForest3 i.val mask.val).root a =
        (transitionForest3 i.val mask.val).root b := by
  exact (transition_connectivity_iff (n := 3) (old_state_edges_3 i) (primitive_graph_3 mask) a b).trans
    ((transitionForest3 i.val mask.val).connected_iff
      (validListForest_sound _ _ (transition_forests_3 i mask).1) a b)

end OMA.S_oeis_a400778

/- Source: EndpointCertificates3.lean -/

namespace OMA.S_oeis_a400778
open A400778Research

def firstForestData3 : List (List ℕ × List ℕ × List ℕ) :=
  [([0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 10, 10, 2, 2, 2, 2, 2, 2, 10, 10, 10, 10, 10, 10], [0, 0, 2, 2, 5, 6, 7, 0, 4, 8, 10, 10, 13, 14, 15, 3, 12, 16, 19, 20, 21, 22, 23, 11], [0, 1, 0, 1, 4, 3, 2, 1, 5, 6, 0, 1, 5, 4, 3, 2, 6, 7, 7, 6, 5, 4, 3, 2]),
    ([0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 10, 10, 8, 8, 8, 8, 8, 8, 10, 10, 10, 10, 10, 10], [0, 0, 3, 4, 5, 6, 7, 0, 8, 8, 10, 10, 13, 14, 15, 8, 12, 16, 19, 20, 21, 22, 23, 11], [0, 1, 6, 5, 4, 3, 2, 1, 0, 1, 0, 1, 4, 3, 2, 1, 5, 6, 7, 6, 5, 4, 3, 2]),
    ([0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 16, 16, 16, 16, 16, 16, 16, 16], [0, 0, 2, 2, 5, 6, 7, 0, 4, 8, 11, 12, 13, 14, 15, 3, 16, 16, 19, 20, 21, 22, 23, 16], [0, 1, 0, 1, 4, 3, 2, 1, 5, 6, 7, 6, 5, 4, 3, 2, 0, 1, 6, 5, 4, 3, 2, 1]),
    ([0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8, 16, 16, 16, 16, 16, 16, 16, 16], [0, 0, 3, 4, 5, 6, 7, 0, 8, 8, 11, 12, 13, 14, 15, 8, 16, 16, 19, 20, 21, 22, 23, 16], [0, 1, 6, 5, 4, 3, 2, 1, 0, 1, 6, 5, 4, 3, 2, 1, 0, 1, 6, 5, 4, 3, 2, 1])]

def firstForest3 (m : ℕ) : ComponentForest (Fin 24) :=
  forestFromData (firstForestData3.getD m ([], [], []))

def closingForestData3 : List (List ℕ × List ℕ × List ℕ) :=
  [([0, 0, 2, 2, 4, 4], [0, 0, 2, 2, 4, 4], [0, 1, 0, 1, 0, 1]),
    ([0, 0, 2, 2, 2, 2], [0, 0, 2, 2, 2, 4], [0, 1, 0, 1, 1, 2]),
    ([0, 0, 0, 0, 4, 4], [0, 0, 0, 2, 4, 4], [0, 1, 1, 2, 0, 1]),
    ([0, 0, 0, 0, 0, 0], [0, 0, 0, 2, 1, 3], [0, 1, 1, 2, 2, 3]),
    ([0, 0, 0, 0, 0, 0], [0, 0, 4, 1, 5, 0], [0, 1, 3, 2, 2, 1]),
    ([0, 0, 2, 2, 0, 0], [0, 0, 2, 2, 5, 0], [0, 1, 0, 1, 2, 1])]

def closingForest3 (i : ℕ) : ComponentForest (Fin 6) :=
  forestFromData (closingForestData3.getD i ([], [], []))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
def first_edges_3 : ∀ m : Fin 4, ∀ a b : Fin 24,
    firstGraph 3 m.val a b ↔ edgeRelation (firstEdges 3 m.val) a b := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
def first_forests_3 : ∀ m : Fin 4,
    validListForest (firstEdges 3 m.val) (firstForest3 m.val) ∧
      firstOutcomeCheck (n := 3) (firstForest3 m.val)
        (states3.getD ((firstTags3.getD m.val none).getD 0) []) := by
  intro m
  fin_cases m <;> unfold validListForest firstOutcomeCheck <;> decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
def closing_edges_3 : ∀ i : Fin 6, ∀ a b : Fin 6,
    closingGraph 3 (states3.getD i.val []) a b ↔
      a = b ∨ edgeRelation (closingEdges 3 (states3.getD i.val [])) a b := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
def closing_forests_3 : ∀ i : Fin 6,
    validListForest (closingEdges 3 (states3.getD i.val [])) (closingForest3 i.val) ∧
      ((∀ a b : Fin 6, (closingForest3 i.val).root a = (closingForest3 i.val).root b) ↔
        w3 i = 1) := by decide +kernel

def first_root_3 (m : Fin 4) (a b : Fin 24) :
    Relation.EqvGen (firstGraph 3 m.val) a b ↔
      (firstForest3 m.val).root a = (firstForest3 m.val).root b :=
  firstGraph_roots _ (first_edges_3 m) (first_forests_3 m).1 a b

def closing_accepted_3 (i : Fin 6) :
    (∀ a b : Fin 6, Relation.EqvGen (closingGraph 3 (states3.getD i.val [])) a b) ↔
      w3 i = 1 := by
  have h := (closingForest3 i.val).connected_iff
    (validListForest_sound _ _ (closing_forests_3 i).1)
  simp only [closing_connectivity_iff (n := 3) (closing_edges_3 i), h]
  exact (closing_forests_3 i).2

end OMA.S_oeis_a400778

/- Source: Automaton3.lean -/

namespace OMA.S_oeis_a400778
open A400778Research

theorem transition_outcome_3 (s : Fin 6) (x : Fin 32) :
    NumericOutcome 3 (state3 s) x.val ((step3 s x).map state3) := by
  rw [transition_state_3]
  exact outcomeCheck_sound (n := 3) (transitionForest3 s.val x.val) _
    (transition_root_3 s x) (transition_forests_3 s x).2

noncomputable def automaton3 : StripAutomaton 3 6 4 32 where
  positive := by decide
  state := state3
  initialChoice := firstChoiceEquiv3
  columnChoice := maskChoiceEquiv3
  start := start3
  step := step3
  accept := accept3
  initial_valid x := by
    change Represents (k := 1) (by decide) (firstChoice 3 x.val) (state3 (start3 x))
    rw [initial_state_3]
    exact represents_first _ (firstForest3 x.val) (first_root_3 x) (first_forests_3 x).2
  step_valid k hk p s x hs hm := by
    have out := transition_outcome_3 s x
    cases h : step3 s x with
    | none =>
      simp only [h, Option.map_none] at out ⊢
      exact represents_step_none hk p (state3 s) x.val hs hm out
    | some t =>
      simp only [h, Option.map_some] at out ⊢
      exact represents_step_some hk p (state3 s) (state3 t) x.val hs hm out
  closing_valid s := by
    simpa only [state3, accept3, decide_eq_true_eq] using closing_accepted_3 s

theorem literal_transfer_3 (j : ℕ) : (T 3 (j + 1) : ℤ) = f3 j := by
  exact automaton3.T_eq_evolve m3 v3 w3
    initial_count_3 transition_count_3 closing_count_3 j

end OMA.S_oeis_a400778

/- Source: AutomatonData4.lean -/

namespace OMA.S_oeis_a400778
open A400778Research

def state4 (s : Fin 24) : List ℕ := states4.getD s.val []
def start4 (x : Fin 8) : Fin 24 :=
  ⟨((firstTags4.getD x.val none).getD 0) % 24, Nat.mod_lt _ (by decide)⟩
def step4 (s : Fin 24) (x : Fin 128) : Option (Fin 24) :=
  ((tags4.getD s.val []).getD x.val none).map
    (fun j => ⟨j % 24, Nat.mod_lt _ (by decide)⟩)
def accept4 (s : Fin 24) : Bool := decide (w4 s = 1)


set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
def initial_state_4 : ∀ x : Fin 8,
    state4 (start4 x) = states4.getD ((firstTags4.getD x.val none).getD 0) [] := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
def transition_state_4 : ∀ s : Fin 24, ∀ x : Fin 128,
    (step4 s x).map state4 =
      (((tags4.getD s.val []).getD x.val none).map (fun j => states4.getD j [])) := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
def initial_count_4 : ∀ s : Fin 24,
    (Nat.card {x : Fin 8 // start4 x = s} : ℤ) = v4 s := by
  simp only [Nat.card_eq_fintype_card]
  decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
def transition_count_4 : ∀ s t : Fin 24,
    (Nat.card {x : Fin 128 // step4 s x = some t} : ℤ) = m4 s t := by
  intro s t
  simp only [Nat.card_eq_fintype_card]
  fin_cases s <;> fin_cases t <;> decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
def closing_count_4 : ∀ s : Fin 24,
    (if accept4 s then (1 : ℤ) else 0) = w4 s := by decide +kernel

end OMA.S_oeis_a400778

/- Source: DenseForests.lean -/

/-! Direct-access compressed candidate forests. Every decoded certificate is
still checked with validListForest and outcomeCheck before it can be used. -/
namespace OMA.S_oeis_a400778
open A400778Research

def denseBases (N code : ℕ) : ℕ × ℕ :=
  (code % (N + 1) + 1, code / (N + 1) % (N + 1) + 1)

def denseRoot (N code a : ℕ) : ℕ :=
  let c := (denseBases N code).1
  let payload := code / ((N + 1) ^ 2)
  let label := payload / c ^ a % c
  let representatives := payload / c ^ N
  representatives / N ^ label % N

def denseRank (N code a : ℕ) : ℕ :=
  let c := (denseBases N code).1
  let b := (denseBases N code).2
  let payload := code / ((N + 1) ^ 2)
  payload / (c ^ N * N ^ c) / b ^ a % b

def denseParentBit (N code a : ℕ) : Bool :=
  let c := (denseBases N code).1
  let b := (denseBases N code).2
  let payload := code / ((N + 1) ^ 2)
  (payload / (c ^ N * N ^ c * b ^ N)).testBit a

def listedNeighbors (edges : List (ℕ × ℕ)) (a : ℕ) : List ℕ :=
  edges.filterMap fun e =>
    if e.1 = a then some e.2 else if e.2 = a then some e.1 else none

def denseForest {N : ℕ} (edges : List (ℕ × ℕ)) (code : ℕ) : ComponentForest (Fin N) where
  root a := ⟨denseRoot N code a.val % N, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩
  parent a :=
    let p := if denseRoot N code a.val = a.val then a.val else
      (listedNeighbors edges a.val).getD (if denseParentBit N code a.val then 1 else 0) a.val
    ⟨p % N, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩
  rank a := denseRank N code a.val

end OMA.S_oeis_a400778

/- Source: FastDenseForests.lean -/

namespace OMA.S_oeis_a400778
open A400778Research

def directNeighbor (n : ℕ) (s : List ℕ) (mask a : ℕ) (second : Bool) : ℕ :=
  if a < 2 * n then
    if !second then s.getD a a else
      let r := a / 2
      if mask.testBit r then (if a % 2 = 0 then a + 1 else a - 1)
      else 2 * n + 8 * r + (if a % 2 = 0 then 5 else 6)
  else
    let r := (a - 2 * n) / 8
    let j := (a - 2 * n) % 8
    let p := 2 * n + 8 * r
    if !second then (if j % 2 = 0 then a + 1 else a - 1) else
      match j with
      | 0 => if r = 0 ∨ mask.testBit (n + r - 1) then p + 7 else p - 4
      | 7 => if r = 0 ∨ mask.testBit (n + r - 1) then p else p - 5
      | 4 => if r + 1 = n ∨ mask.testBit (n + r) then p + 3 else p + 8
      | 3 => if r + 1 = n ∨ mask.testBit (n + r) then p + 4 else p + 15
      | 5 => if mask.testBit r then p + 6 else 2 * r
      | 6 => if mask.testBit r then p + 5 else 2 * r + 1
      | _ => a

def fastDenseForest (n : ℕ) (s : List ℕ) (mask code : ℕ) :
    ComponentForest (Fin (10 * n)) where
  root a := ⟨denseRoot (10 * n) code a.val % (10 * n), Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩
  parent a :=
    let p := if denseRoot (10 * n) code a.val = a.val then a.val else
      directNeighbor n s mask a.val (denseParentBit (10 * n) code a.val)
    ⟨p % (10 * n), Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩
  rank a := denseRank (10 * n) code a.val

end OMA.S_oeis_a400778

/- Source: FastDenseForestData4.lean -/


/-! Untrusted graph data generated by generate_graph_certificates.py.
Every edge, decreasing path, sealed component, and output boundary relation
is checked below by ordinary kernel reduction (no native_decide). -/

namespace OMA.S_oeis_a400778
open A400778Research


set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
def denseData4 : List (List ℕ) :=
  [[31485188106226397898054542769188790482378848213795034542093027068970509510688,4512720175590062450980970799109063227440125925724031532269901668620525371255854391150,942150514725653315306060521754174872372111022817658875266176647581143593872464782516191,55389843544787170711091165781869488418452484671006607260186950525022025958195283217020251136,944375131966012483516040550918747769602556022817971985915762860660297164894202985641191,55520630711566920980217717926032846362740712264200745269589114336889542626797366681574407168,55521141629278080798732783057185558545900012423137939114014680159299534444907489455279969280,1057766916344527535636509033857147360149071656075296572627293880550647485909931966591644487580773,1513877145497745012693429876812329211462140022818285096569170002214706353462318220016191,89002145407170377321302671186656430823321119734045100949649672660893757305382762648309693440,89002656324881537139817736317809143006480419892982294794075238483303749123492885422015255552,1695643520755296170330008155473644845662207547904101125061870442320436078380079832150025908050885,89133443491661287408944288461972500950768647486158484959392214484559409985535762455847460864,1698135226241276673939850858563074888239653574337994976123603084550650012722700524361635766405285,1698144960043874641289111468300272570012320704626102848691006553879438484971942697172347309620101,14181188850571909894072283946931940542990818788187528773969007374828966161602274574706878451434776422,31485188106226397898054542769291524925106057486936655942663044942909881952288,4512720175590062450980970799108647007598834872786523902875370418620520754546948141150,4512761168631286185584296438029469764883350077410051727754063047452193778076657516150,265309131798612650795155135430407238648487716279307123397234046775111980865371249066192855,944375131966012483516040550918751735564003022817971985915762860660297166433105954391191,55520630711566920980217717926032613200445733778722712418420545747029261809571581814159781888,55521133862000917331866369884896455881669519841350725066305936679219679189683050061610296320,1057766768365428394098924419682916098263094377168940466110099808393544781743962443398141666826469,1513877145497745012693429876812333177423587022818285096569170002214706355001221188766191,89002145407170377321302671186656197661026141248567068098481104071033476488156977780895068160,89002648557604373672951323145520040342249927311195080746366495003223893868268446028345582592,1695643372776197028792423541299413583776230268997745018544676370163333374214110308956523087296581,89133443491661287408944288461972734113063625971636517810560783074419690802695156745711002624,1698135226241276673939850858563070446123627771351118559922519436178331264269016486394901527868197,1698144812064775499751526854126050192358395031693493163290185790345899861171956858121073501162885,14181187614800197946135666924497785129161437697494019059172061277148151576402357144314234195536635750,31485188106226397898054715323602546186709365251365374353176128850360090208288,4512720175590062450980973198533620521943391122643472755414432919221659343423823141150,942150514725653315306060388678591184389007022817658875266176647579941325928128845016191,55389843544787170711091157958241116598920049030208305404901147842842693212380351933957958656,4523255387184562271216596930255055382674830565904276574117619878409160560706891891150,265926095960919005610068995515497616220161305788491489244713627619145920940053408831863767,55519153206324233214260917512771821415165804734246735491394871882621683352616076139667133440,1057729033695147300744675496599530864312617126764879762460527298515083781852259699495483264727269,1513877145497745012693429943350121055453692022818285096569170002215307487434486188766191,89002145407170377321302675098470616733087337554444251877292574001983395800621152279666457600,89002656324881537139817728494180771186947984252183992938789435801124472133016106159301727232,1695643520755296170330008006420964721745639006304278165456249562193121869437252659203815944611397,89131455068707439824472434653001321549333093258451273236637219445433885679185474619641913344,1698097343591896439048017544884478578278051857427056153933508297863120956559403223503710977391269,1698107077394494406397277931042656074175866175315429587092480447000938119258948387944796237166597,14180872493013651211691132232202945480826095742804918533393018064975893921697458616762001630575847270,31485188106226397898054715323705280629436574524506995753746146724299462649888,4512720175590062450980973198533204302102100069705965126019901669221654726714916891150,4512761168631286185584294038604912470380084880490610504609531796249925833740720016150,265309131798612650795154994366167486717560826490402559986117660170841271597758545203900375,4523255387184562271216596930255471602516121618841784203512151128409162099609860641150,265926095960919005610068995515473146296611137980983513010223762120512645536871936489238487,265928505977178014802322319357909760294735786097972275714101610028272705894139268877460439,5066365126534300756114483839029969054953848388556248569157595975424368928987051724823323972924,1513877145497745012693429943350125021415139022818285096569170002215307488973389157516191,89002145407170377321302675098470383570792359068966219026124005412123114983395367412251832320,89002648557604373672951319233705854432483709490795929818723593662134199617691904376640054272,1695643372776197028792423466773073521817945998197833538741865930099676265878152971433729443857093,89131455068707439824472434653001554711628071743929306087805788035294166496344868909505455104,1698097343591896439048017544884474136162026054440179737732424649490802208105719185536976738854181,1698106929415395264859693391394773758480224773182731381494470123531056596065832384316938748709381,14180871257241939263754515832137377103006003318842726099895373994760121802370302591943365387477706598,31485188106226398187879696983889875288083423957667162879521038373107875424288,4512720175590062464813175886424972945150592317406656349164667736578403484048823141150,942150514725653316422379427683859442451343022817658875266176882399101471985257751266191,55389843544787170776720517330741792764328370432336272586853100223646762108590298520611613696,944375131966012481283402739059378629444092022817971985915762625842339286781410016891191,55520630711566920848959014828288237670988940741541414616256814939640070326007336074391682048,55521141629278080667474079959440949854148240900478608460682380762050062144117458848097244160,1057766916344527533135820024039292323747846440720233796307287822652460461923175759980972963718885,7209775336820453066033334177963857308492588010718310384263512316930703437904157516150,423868921511181980624112195901014061553200062185923578761809913944542232122473918034181079,88493620048679094960430303613079514324977898953218301680718915952234570366429698980635743232,1685945562513623386425431584440128332093263154231442563625080848534853986246798278507750969200069,88624407215458845032668801110625959231638469262405495866037442951263580822831340213557223424,1688437267999603886284240772802775820068871357632742250206804403940065710289879657050124183692581,1688447001802201853633501382539973501841538487920850122774207873268854182539121829860835726907397,14100201315654909203623825983077060256113441875594852862598489697243234751632592495700552856066975590,31485188106226398187879696983992609730810633230808784280091056247047247865888,4512720175590062464813175886424556725309301264469148719770136486578398867339916891150,4512761168631286199416501525345379482593816469092676544648829115410071890869626266150,265309131798612651608362405816578397913669683095364090553845862556439267076843678545555415,944375131966012481283402739059382595405539022817971985915762625842339288320312985641191,55520630711566920848959014828288004508693962256063381765088246349779789508781551206977056768,55521133862000917200607666787151847189917748318691394412973637281970206888893019454427571200,1057766768365428391598235409865061061861869161813877689790093750495357757757206236787470142964581,7209775336820453066033334177964273528333879063655818013658043566930704976807126266150,423868921511181980624112195900989591629649894378415602527320048445908956719292445691555799,423871331527440989816365801871905709489628322073213492053430669562043169597329124758070231,8075429506356806801164641530185835226226382029371564097165781244500822471689770100951508445724,88624407215458845032668801110626192393933447747883528717206011541123861639990734503420765184,1688437267999603886284240772802771377952845554645865834005720755567746961836195619083389945155493,1688446853823102712095916768365751124187612814988240437373387109735315558739135990809561918450181,14100200079883197255687208960642904842284060784901343147801543599562420166432675065307908600168834918,31485188106226398187879869538303630992413940995237502690604140154497456121888,4512720175590062464813178285849530239653857514326097572309198987179537456216791891150,942150514725653316422379294608275754468239022817658875266176882397899204040921813766191,55389843544787170776720509507113420944795934791537970731567297541467429362775367237549321216,4523255387184562257384391842939145664964364174221651757222853810451282447913923141150,265926095960919004796861725129326456954979338972434522088101718190260589184770869489138647,55519153206324233148631565963899517069289918972917070164728722090349389156677250726212408320,1057729033695147299494330991690603346112004519087348374300524269543711944178286599943376860865381,7209775336820453066033336577388414602995853207637751607408043567531837410072126266150,423868921511181980624112336965253813484126951974828142172926300548701430713782581198945239,88493620048679094960430295789451142505445463312419999825433113270055293375952919717922214912,1685945562513623386425431435387448208176694612631619604019459968407539777303971105561541005760581,424488295689747343004865121184604828683837642317320127033519077234244424644930896135675863,8087183664090500628754821481250915132496612670278788025208821040479521830571592205992674678524,1688409119152821619992012350191284524205696566287708249335684795317169003138910627691849774453893,14099884958096650531684286484665992807916822154205133772786519337289282458345555274172152400008046438,31485188106226398187879869538406365435141150268379124091174158028436828563488,4512720175590062464813178285849114019812566461388589942914667737179532839507885641150,4512761168631286199416499125920822188090551272173235321504297864207803946533688766150,265309131798612651608362264752338645982742793306459527142729475952168557809230974683262935,4523255387184562257384391842939561884805655227159159386617385060451283986816891891150,265926095960919004796861725129301987031429171164926545853611852691627313781589397146513367,265928505977178013989115048971738601029553819281915308557489700599387374138856729534735319,5066365126534300740621579858070114315471561791172919601295693944578565447168287793345400111036,7209775336820453066033336577388830822837144260575259236802574817531838948975095016150,423868921511181980624112336965229343560576784167320165938436435050068155310601108856319959,423871331527440989816365660807665957558701432284308928642314282957828215667868441244541911,8075429506356806801164638842685610854239432352828245883175572759957812080558578960309545006236,424488295689747343004865121184629298607387810124828103268008942732877699981721790927217623,8087183664090500628754821481250448941170256047222818436090616615000050025211720957845316141436,8087229578769147870270955556043776115126091788890994664603699717210467943623749848527325996636,67536360350610393594978881801583788962854608846398572445124917843673193454823872635498825709905725],
    [31485188106226783945383592060843521808550043432997592467955899593723501927456,4512720175590096339889195790397805106275461013031713210911594018307782512369114628650,942150514725657959192981729076782532412303381917999693670244060145674601013578042753691,55389843544787443729209631942668461038786759226936269873919143668811267472045222875309090336,3138224660053020871176528359565011419094849695621364107592084636642175757157554290,944375165594901414425791514139996375059150153921489567853500864552993073481362596797441,944383856022078914511183448250310740951954716421491524795060775328476388145742593672441,55521143606349473320391983852805622359587948875258816572886814326034889407594334565963567424,5030719710821542515018207774381938956451123951355556980991189407093080609463883890,1513877179326110474093816255365073306749646256521900334760729912988937315302651659297441,1513885869753287974179208189475387672642450819021902291702289823764420629967031656172441,89002658313680326981167116958437232406913640163648467411615860797682496645088388918704247104,1516110487060238412947542295500432639328767716421812463218529711462131590492347359297441,89133445484375035495957898483130421427402755586634364603190189299642432313716326968088452416,89133956402086195314472963614283133610562055745571446273590222698838062342309146840719867968,1698144998008270540000114759670563493427491241730659943211524890304246866737082535400275591615837,31485188106226783945383592060946256251277252706139213868525917467662874369056,4512720175590096339889195790397388886434169960094205581517062768307777895660208378650,4512761168631320074492521429318211643718685164717733406395755397139450919189917753650,265309131798614643153306279667079293939413471767772019807291842370603045794733203419032055,3138224660053020871176528359565024598262313585758504294718936132271212576448075890,944375165594901414425791514139992409097703153921489567853500864552993070403556659297441,944383723904998057524658697866950102271718716421497395619740507651169263856201499922441,55521135839072309853525570680516053370767499322515536822840933666234472518017911303791269184,5030719710821542515018207774381952135618587841492697168118040902722117428754405490,1513877179326110474093816255365069340788199256521900334760729912988937312224845721797441,1513885737636207117192683439092027033962214819021908162526969556087113505677490562422441,89002650546403163514300703786147663418093190610905187661569980137882079755511965656531948864,1516110487060238412947542295500436605290214716421812463218529711462131592031250328047441,89133445484375035495957898483130188265107777101156331752021620709782151496523737389449368896,89133948634809031847606550441994030946331563163783895703804881949115293763440614873416797248,1698144850029171398462530145496332231541513962824297425408536830026070746029729961153488024621533,31485188106226783945383592060843521808550043432997592467960630032907604122656,4512720175590096339889195790397805106275461013031713210911594019510050456705052128650,942150514725657959192981529463407000437647381917999693670244060145073467041410074003691,55389843544787443729209620207225903309488105765738817090990439645542407741668206001587562016,15031094232892103040170186312195855724717509494943770922350354378983897610213449,4523255548262210276151734805407375769210480935664019905021212150011319147866503047400,944350034049379524826826001293731594519442716421726357782250068236792365867910562422441,55519155183395625735920118308391885228853741186367612950267006049357038315302921250350731584,5030719710821542515018208437711156682022217162980679801817461812737223649179621490,1513877179326110474093816454978448838724302256521900334760729912989538449274819628047441,1513885869753287974179208189475387672642450819021902291702289823763819495994863687422441,89002658313680326981167116958437232406913640163648467411615860797682385134412084878006718784,1516076665087539023263185048157229024870911716421818334043209443786026729530433296797441,89131457061421187911486044674159242025967201358927152880435194260516908007366039131882904896,89131967979132347730001098069869396479827848056666781767906523636443678305581842130792792128,1698107115358890305108281222412946997591036712419986681612998783425746501024088226172724519162333,31485188106226783945383592060946256251277252706139213868530647906846976564256,4512720175590096339889195790397388886434169960094205581517062769510045839996145878650,4512761168631320074492516630469097054712154770878850960106692896538316947021949003650,265309131798614643153305997538599790077559692189962892985059069162284648612115877089503735,15031094232892103040170186312197238852381122550112793365777167923944707346815049,4523255548262210276151734805406959549369189882726512275626680900011316070060565547400,4523296541303434010755055645478667717647174693205874770870230246985241578369468672400,265928515447071905721766619415650648668839514585818790317968380672059353541168569938433303,5030719710821542515018208437711169861189681053117819988944313308366260468470143090,1513877179326110474093816454978444872762855256521900334760729912989538446197013690547441,1513885737636207117192683505629818877953766819021908162526969556086512371705322593672441,89002650546403163514300707697961849327859408431304338589212881478971550984735899226842420544,1516076665087539023263185048157232990832358716421818334043209443786026731069336265547441,89131457061421187911486044674159008863672222873449120029266625670656627190173449553243821376,89131960211855184263134688809394479725363573295278382125764084227810492466613547774497721408,1698106967379791163570696682765055797663343704313535643612821163211227480923605487349353272168029,31485188106226784235208746275544606614254619176869720805383910897860867841056,4512720175590096353721400877713714823985927404714338027806360086265660625162083378650,942150514725657960309300635006467102491535381917999693670244294963632479126371011503691,55389843544787443794838983491540765384662644988265935200585293367436003622440238178900452896,3138224660053020867466922504600699767705660230090853550730379760634679642811160690,944375165594901413309472608210311804979918153921489567853500394917077317255776659297441,944383856022078913394864542320626170872722716421491524795060305692560631920156656172441,55521143606349473254762632303933318013712063113929151246220664440115037166111699042645479744,5001947158510346371681129294443619678440916503188732155954666837757079147296741490,1505218754314769720539281986882580466469582256522135167747919675532567915278237596797441,1505227444741947220624673920992894832362386819022137124689479586308051229942617593672441,88493622037477884801779684253707603725411119223884474298259538266613317888025202477324734784,1507452062048897656044051309228886088811007716422047296205719239187804312355140328047441,88624409208172593119682411131783879708272577362881375509835417766346603151011904725798214976,88624920125883752938197476262936591891431877521818457180235451165542233179604724598429630528,1688447039766597752344504673910264425256709025025407217294726209693662564304261668088764008903133,31485188106226784235208746275647341056981828450011342205953928771800240282656,4512720175590096353721400877713298604144636351776830398411828836265656008453177128650,4512761168631320088324726516634121361429151556400358223290521465097329031982886503650,265309131798614643966513550053250453204595438583828986963903658151930332006205632898394615,3138224660053020867466922504600712946873124120227993737857231256263716462101682290,944375165594901413309472608210307839018471153921489567853500394917077314177970721797441,944383723904998056408339791937265532192486716421497395619740038015253507630615562422441,55521135839072309787896219131643749024891613561185871496174783780314620276535275780473181504,5001947158510346371681129294443632857608380393325872343081518333386115966587263090,1505218754314769720539281986882576500508135256522135167747919675532567912200431659297441,1505227312624866363638149170609534193682150819022142995514159318630744105653076499922441,88493614270200721334913271081418034736590669671141194548213657606812900998448779215152436544,1507452062048897656044051309228890054772454716422047296205719239187804313894043296797441,88624409208172593119682411131783646545977598877403342658666849176486322333819315147159131456,88624912358606589471331063090647489227201384940030906610450110415819464600736192631126559808,1688446891787498610806920059736033163370731746119044699491738149415486443596909093841976441908829,31485188106226784235208746275544606614254619176869720805388641337044970036256,4512720175590096353721400877713714823985927404714338027806360087467928569498020878650,942150514725657960309300435393091570516879381917999693670244294963031345154203042753691,55389843544787443794838971756098207655363991527068482417656589344167143892063221305178924576,15031094232892103040170186312195855724717509494943770922195347347799236877899849,4523255548262210276151734805407375769210480935664019905020742514095562922280565547400,944350034049379524826826001293731594519442716421726357782249598600876609642324624922441,55519155183395625735920118308391885228853741186367612950267005768414364178671490920760643904,5001947158510346371681129957772837404012009714813854976780939243401222187012479090,1505218754314769720539282186495955998444238256522135167747919675533169049250405565547441,1505227444741947220624673920992894832362386819022137124689479586307450095970449624922441,88493622037477884801779684253707603725411119223884474298259538266613206377348898436627206464,7220310710766789015474399888215058026590344135673829719607955886699451393226265547400,424488305234551854642577982562953466449880350882579395963198371796791350389667548920667415,88622931702929905419354962267395159106573555594243458001217901708125027247728625082230554688,1688409157117217518703015641561575447620867103392265343856203131741977384904050465919778056449629,31485188106226784235208746275647341056981828450011342205958659210984342477856,4512720175590096353721400877713298604144636351776830398411828837467923952789114628650,4512761168631320088324721717785006772422621162561475777001458964496195059814917753650,265309131798614643966513267924770949342741659006019860141670884943611934823588306568866295,15031094232892103040170186312197238852381122550112793365622160892760046614501449,4523255548262210276151734805406959549369189882726512275626211264095559844474628047400,4523296541303434010755055645478667717647174693205874770869760611069485352783531172400,265928515447071905721766619415650648668839514585818790317968099729385216909738240348345623,5001947158510346371681129957772850583179473604950995163907790739030259006303000690,1505218754314769720539282186495952032482791256522135167747919675533169046172599628047441,1505227312624866363638149237147326037673702819022142995514159318630142971680908531172441,88493614270200721334913274993232220646356887491540345475856558947902372227672712785462908224,7220310710766789015474399888215474246431635188611337349002487136699452932129234297400,424488305234551854642577982562928996526330183075071419728708506298158075019681365353583895,424490715250810863834831306405365610524454831191611486330456661348698777520509954607483927,8087229760612996543208488331423182027573767167050118590769487111344949100591519918105369455284],
    [31485188106226398188109539596159162824485055710706233814550937450338794781536,4512720175590062464819054477589696807906981897695533812481673922902966510575541050650,3130832101096589429590714780943159837228136543101301009550446423082159663892759410,942150548304301513080953146010473997323357518030215812768078404641155781542876340493691,3138224660052032984530425311764619238807280810430791781397145982585074535411581810,944375165594604133101824305421783100424444519633655449296571112322348847407143840493691,944383856038429450835526031389626961773455080530530880359224773097832162071523837368691,55521143607310735456814563927892908340953161121008674651890900008737610488858660593929936592,1513877145497745013810025579972329426437859028429227912683572143121332544601637906675691,89002145407170377386948295883497156199180324889283153484365672016458565454911750105936299080,1513885869503570710553714435178942702306191080530843991016453576931736909050283602993691,89002658298999233616855450036154556367328863295680870148604185243114524514413269947775049424,1516110486793873330574585594590251805407278082133978344661599959231487364418128602993691,89133445468715202505097280844894472338211019028048053018155955630437673029501750760918821584,89133956387405101885541134463832562928981096342966302167672961788533815410765570799950237136,1698144997728572141925131925991509351774438136483387695741323662485391589034787996914327225506389,31485188106226398188109539596159162824485055710706233814550937522519568464736,4512720175590062464819054477588864368224399791820518553692611422902963432769603550650,14996221209354381856742659035751987715938655374620097394215801809378914407908169,4512761329468051194010412618558090736210606502049568961597043251995626831779309243650,3138224660052032984530425311764658776309672480842212342777700469472112812509463410,944375165594604133101824305421787066385891519633655449296571112322348844329337902993691,944383723921348593849001281006266323093219080530536751183904505420525037781982743618691,55521135840033571989948150755603339352132711568265394901845019348937193599282237331757638352,1513877145497745013810025579972329426437859028429227912683572143121332547679443844175691,89002145407170377386948295883496689874590367918327087782028534836738003820592961526209215560,1513885737386489853567189684795582063625955080530849861841133309254429784760742509243691,89002650531722070149989036863864987378508413742937590398558304583314107624836846685602751184,1516110486793873330574585594590263703291619082133978344661599959231487365957031571743691,89133445468715202505097280844894705500505997513526085869324524220297953846561559184455738064,89133948620127938418674721291543460264750603761178751597887621038811046831897038832647166416,1698144849749473000387547311817278089888460857577025177938335602207215468327435422667539658512085,31485188106226398188109712150572918528815572748276573625634039231728375479136,4512720175590062464819056877014254102410247094614975035626205173504100482743509800650,3130832101096589429590714559833420595371105472559593402608355617258745997235684210,942150548304301513080953079472682153331805518030215812768078404639352379626372434243691,3138112267269571229802708969426096717953559718226738583864615836305765479473841010,944341343621904743417467058078579485966588519633890282283760405231867093073647746743691,944350034065730061151168584433047815340943080530765713346414066006148139793691806118691,55519155184356887872342698383479171210218953432117471029271091732059759396567247278317100752,1513877145497745013810025646510121270429411028429227912683572143121933678573805875425691,89002145407170377386948299795311342108946542709682304412008573357548203950150139737293063240,1513885869503570710553714368641150858314639080530843991016453576930534641105947665493691,89002658298999233616855446124340370457562645475281719220961283902024774508498576275720756944,1516076664821173940890228347247048190949422082133984215486279691555382503456214540493691,89131457045761354920625427035923292936775464800340841295400960591312148723151462924713274064,89131967964451254301069268919418825798246888654061637661989262726139431374038266090023161296,1698107115079191907033298388733892855937983607172714434142797555606891223321793687686776153052885,31485188106226398188109712150572918528815572748276573625634039303909149162336,4512720175590062464819056877013421662727664988739959776837142673504097404937572300650,14996221209354381856742659035751987715938655374620097394215797078939730305712969,4512761329468051194010412618558090736210606502049568961597043250192224915275402993650,3138112267269571229802708969426136255455951388638159145245170323192803756571722610,944341343621904743417467058078583451928035519633890282283760405231867089995841809243691,4523296541381513350139154682066301090173347737984330314434862781966015504150712368650,265928515451662257444668926845897813682135768702765242163523634077821836789256767760802471,1513877145497745013810025646510121270429411028429227912683572143121933681651611812925691,89002145407170377386948299795310875784356585738726238709671436177827642315831351157565979720,1513885737386489853567189684795582063625955080530849861841133309253227516816406571743691,89002650531722070149989036863864987378508413742937590398558304583313940358822390624556458704,1516076664821173940890228347247060088833763082133984215486279691555382504995117509243691,89131457045761354920625427035923526099070443285818874146569529181172429540211271348250190544,89131960197174090834202859658943909043782613892673238019846823317506245535069971733728090576,1698106967100092765495713849086001656010290599066263396142619935392372203221310948863404906058581,31485188106226398188109539596159162824485055710706234124564999819660259408736,4512720175590062464819054477589696807906981897695533812482143558818722736161478550650,3130832101096589429590714780943159837228136543101301009550601430113344324625073010,942150548304301513080953146010473997323357518030215812768078639459113659655669309243691,3138224660052032977111213601835995936028901879369770667673891237601266967451108210,944375165594604130869186493562413960265980519633655449296570642686433091181557902993691,944383856038429448602888219530257821614991080530530880359224303461916405845937899868691,55521143607310735325555860830148299649201389598349343998558600517840580142524819876883848912,7209775336820453066039212769128581171248977591007187847580988139171022690016812925650,423868921511181980624457803347159077950480104095102489558836740339918731745683707988149279,1505227444492229955882861260766765291946895080531078824003643574293325387138662509243691,88493622022796791371838665782552623339950456594587211708581713200715725698042688422530899664,1507452061782532573671094608318705254889518082134213177648789486957160086280921571743691,88624409192512760128821793493547930619080840804295063924801184097141843866797328518628584144,88624920111202659509265647112486021209850918119213313074318190255237986248061148557659999696,1688447039486899354269521840231210283603655919778134969824524981874807286601967129602815642793685,31485188106226398188109539596159162824485055710706234124564999891841033091936,4512720175590062464819054477588864368224399791820518553693081058818719658355541050650,14996221209354381856742659035751987715938655374620097394370808840563575140221769,4512761329468051194010412618558090736210606502049568961597278069953504944572277993650,3138224660052032977111213601836035473531293549781191229054445724488305244548989810,944375165594604130869186493562417926227427519633655449296570642686433088103751965493691,944383723921348591616363469146897182934755080530536751183904035784609281556396806118691,55521135840033571858689447657858730660380940045606064248512719858040163252948396614711550672,7209775336820453066039212769128581171248977591007187847580988139171025767822750425650,423868921511181980624457803347110138103379768480086537089857009342652181072101918405065759,7209816490698441795230570910097807539235184300930955375961246069143262849121415493650,423871340983173160743556559790054926598930768871879485175146552151725974057212590758601383,1507452061782532573671094608318717152773859082134213177648789486957160087819824540493691,88624409192512760128821793493548163781375819289773096775969752687002124683857136942165500624,88624912343925496042399233940196918545620425537425762504532849505515217669192616590356928976,1688446891507800212731937226056979021717678640871772452021536921596631165894614555356028075799381,31485188106226398188109712150572918528815572748276573935648101601049840106336,4512720175590062464819056877014254102410247094614975035626674809419856708329447300650,3130832101096589429590714559833420595371105472559593402608510624289930657967997810,942150548304301513080953079472682153331805518030215812768078639457310257739165402993691,3138112267269571226093103114461785066564370252696228027002910960298269365127447410,944341343621904742301148152148894915887356519633890282283759935595951336848061809243691,944350034065730060034849678503363245261711080530765713346413596370232383568105868618691,55519155184356887806713346834606866864343067670787805702604941846139907155084611754999013072,7209775336820453066039215168553138465752242787926629070725519389772156662184781675650,423868921511181980624457944411398829881406993884007052969953126944077930336992371152913439,1505227444492229955882861194228973447955343080531078824003643574292123119194326571743691,88493622022796791371838661870738437430184238774188060780938811859625975692127994750476607184,1507418239809833185103056266905186210510894082134219048473469219281055225319007509243691,88622420769558912609979291233449055563521172337917517528712338662993497665298245876151036624,88622931688248811990423133116944588424992596191638313895300640797820780316185049041460923856,1688409156837519120628032807882521305967813998144993096386001903923122107201755927433829690340181,31485188106226398188109712150572918528815572748276573935648101673230613789536,4512720175590062464819056877013421662727664988739959776837612309419853630523509800650,14996221209354381856742659035751987715938655374620097394370804110124391038026569,4512761329468051194010412618558090736210606502049568961597278068150103028068371743650,3138112267269571226093103114461824604066761923107648588383465447185307642225329010,944341343621904742301148152148898881848803519633890282283759935595951333770255871743691,4523296541381513336306949594750391372462881346301705497539861896050259278564774868650,265928515451662256631461656459726654416953801886708275006911631001378459490164118554714791,7209775336820453066039215168553138465752242787926629070725519389772159739990719175650,423868921511181980624457944411349890034306658268991100500973395946811379663410581569829919,7209816490698441795230570910097807539235184300930955375961246067940994904785477993650,423871340983173160743556559790054926598930768871879485175146552151558708042756529712308903,1507418239809833185103056266905198108395235082134219048473469219281055226857910477993691,88622420769558912609979291233449288725816150823395550379880907252853778482358054299687953104,424490715180490594839465052515053965992912440846161136323673177173666886063485211885853095,8087229759273282530392150909207714771926213866075768896343600877800406000513430101934923345836],
    [31485188106226784235438588887813894150656250929908791740413809975091787198304,4512720175590096353727279468878438686742316985003215491123366272590223651688801288150,3130832101096620293513239421907987457955988625231302206143928020442061024880670578,942150548304310800854795560655689317403742236230899382056156273708124380236723975731191,3138224660053993325803406277742599092659992202929995208581852136248466326045779890,944375165595194051845394967131808142806968494035606212089233975228477220553299334375691,3138253650535956024796517249644440816219180047662016833665625905514071021044380530,944383889601024392476005029661029078715492905237562179278941863985652885950186832899941,5030719710821542518728733445915478808896663330766016972007000233479472490133154738,1513877179326110475210411958525073521725365262132843150875132053895563506441971345956941,559414245694001728243488251348399651931288484480197886479841177774924368571987407771,168342604841260432145983323980559358855016981353041367016457669881829998936182120426649982,37902762173172674239884129002378191244391604299847992684575769027088373074540164559812,11405947853164470832874086875992450029333915401730158293408066683451629749391549965426650023,1516119210799699027300831897234443380212630467737883166629771704770825093490797742274941,89133958360544058733978972284389722496841094066327652109843236843234055484785369058458338320,31485188106226784235438588887813894150656250929908791740413810047272560881504,4512720175590096353727279468877606247059734879128200232334303772590220573882863788150,14996221209354607087170455256360027764543353217777878364801746186111794033899337,4512761329468118971826862601135574493881276676666864798823471889276725525626944481150,3138224660053993325803406277742599092659992202929995208581852136248538506819463090,944375165595194051845394967131800210884074494035606212089233975228477219014396365625691,3138253211501649533581832543808476386256265537967492993499863881123763037704041330,944383757483943535489480279277660508112362905237568050103621596308345758582839801649941,5030719710821542518728733445915478808896663330766016972007000233479544670906837938,1513877179326110475210411958525065589802471262132843150875132053895563504903068377206941,559414196873824060464316908005727241798125437206753181625937341964744012065915548571,168342590149972610164590634109117272568925544498416619069366433171281598058814773395399982,37902762173172674239884129002378194105732401259435522333706127311835125110630551401412,11405947853164470832874086875992450545965970585602738821667344027201629749390011062457900023,1516119078682618170314307146851082741532394467737883313400388698078892418345947429774941,89133950593266895267112559112100153508020644513584035837720758913790725271598048511428184080,31485188106226784235438588887813894150656250929908791740418540414275889393504,4512720175590096353727279468878438686742316985003215491123366273792491596024738788150,3130832101096620293513238758578769732384895413606179385317655614797917985164932978,942150548304310800854795361042313785429086236230899382056156273706922112292388038231191,3138112267271531571075689935404076571806271110725942011049321989969157270108039090,944341343622494662161037719788604528349112494035841045076423268137995466219803240625691,3138141257753494270068800243976700569794365743832840815306823353590618925390902130,944350067628325002791647582704449932282980905237797012266131156893968863672354801649941,5030719710821542518728734109244696534467756542391139792833272639123615529848892338,1513877179326110475210412158138449053700021262132843150875132053896164640414139314706941,559414245694001728243488255498195589587345786898949248174635536861804722853600310171,168342604841260432145983325229343149390690059733449505053185575155266296668237784489149982,37901916623855189520345672520024066909394011885393114234874162973703778063870601475012,11405693404922283331134584955023262136360492397579767674278891363183953644530588051364150023,1516085388826999637616474450277864233780118467737889037454451437094119098556715711024941,89131969937590211149507106739975985366106886377422987604159537780839671448058064348531262480,31485188106226784235438588887813894150656250929908791740418540486456663076704,4512720175590096353727279468877606247059734879128200232334303773792488518218801288150,14996221209354607087170439309448551116135250346276099688500552686827770387281737,4512761329468118971826857802286459904874746282827982352534409388074457581291006981150,3138112267271531571075689935404076571806271110725942011049321989969229450881722290,944341343622494662161037719788596596426218494035841045076423268137995464680900271875691,3138140818719187778854115759250475381688482304680024582083152130293285424605442930,944349935511244145805122898858873205671402905237802883090810889216661736305007770399941,5030719710821542518728734109244696534467756542391139792833272639123687710622575538,1513877179326110475210412158138441121777127262132843150875132053896164638875236345956941,559414196873824060464316916305319117110240042044255905015526060140869940221192450971,168342590149972610164590636606684853640271701259232895142822243718155395790870437457899982,37901916623855189520345672520024069770734808844980643884004521258450530099960988316612,11405693404922283331134584955023262652992547581452348202538168706933953644529049148395400023,1516085256709918780629949766432295439091434467737889184225068430402186423411865398524941,89131962170313047682640697479500602287052654645078522259679961192485923974770981412509108240,31485188106226784235438588887813894150656250929908792050427872344413251825504,4512720175590096353727279468878438686742316985003215491123835908505979877274738788150,3130832101096620293513239421907987457955988625231302206144083027473245685612984178,942150548304310800854795560655689317403742236230899382056156508526082258349516944481191,3138224660053993325803406277742599092659992202929995208581542122186097004581152690,944375165595194051845394967131808142806968494035606212089233270774603586214920428125691,3138253650535956024796517249644440816219180047662016833665315891451701699579753330,944383889601024392476005029661029078715492905237562179278941159531779251611807926649941,5001947158510346371682049111012847879497266417068681590109082802198344235084245938,1505218754314769720539558784112896111366069262133077983862322051257151984530350252206941,556214766530270031060414455505757488478758148222107501390869353258240421975173378971,167379796602530134110026332721521612389129517767436868993290418045695493664270499332899982,37686301547890806997049248384063222158583483653618436216942221446616995048736329577412,11340809103162731320672138395032468349417533565792658528241053872979355422113412758395400023,1507460785788358270397340910962896829694870467738117999616961232496497815353590711024941,88624922084341616357703484933043180777710915842574663016488465309938226322080946816168100880,31485188106226784235438588887813894150656250929908792050427872416594025508704,4512720175590096353727279468877606247059734879128200232334773408505976799468801288150,14996221209354607087170455256360027764543353217777878364956753217296454766212937,4512761329468118971826862601135574493881276676666864798823706707234603638419913231150,3138224660053993325803406277742599092659992202929995208581542122186169185354835890,944375165595194051845394967131800210884074494035606212089233270774603584676017459375691,3138253211501649533581832543808476386256265537967492993499553867061393716239414130,944383757483943535489480279277660508112362905237568050103620891854472124244460895399941,5001947158510346371682049111012847879497266417068681590109082802198416415857929138,1505218754314769720539558784112888179443175262133077983862322051257151982991447283456941,556214717710092363281243112163085078345595100948662796536965517448060065469101519771,167379781911242312128633642850079526103038080912812121046199181335147092786903152301649982,37686301547890806997049248384063225019924280613205965866072579731363747084826716419012,11340809103162731320672138395032468866049588749665239056500331216729355422111873855426650023,1507460653671277413410816160579536191014634467738118146387578225804565140208740398524941,88624914317064452890837071760753611788890466289831046744365987380494896108893626269137946640,31485188106226784235438588887813894150656250929908792050432602783597354020704,4512720175590096353727279468878438686742316985003215491123835909708247821610676288150,3130832101096620293513238758578769732384895413606179385317810621829102645897246578,942150548304310800854795361042313785429086236230899382056156508524879990405181006981191,3138112267271531574785295790368388223195460576256452567910561844883099402257491890,944341343622494663277356625718289098428344494035841045076422563684121831881424334375691,3138141257753494273778406098941012221183555209363351372168063208504561057540354930,944350067628325003907966488634134502362212905237797012266130452440095229333975895399941,5001947158510346371682049774342065605068359628693804410935355207842487274799983538,1505218754314769720539558983726271643340725262133077983862322051257753118502518220956941,556214766530270031060414459655553426134815450640858863085663712345120776256786281371,167379796602530134110026333970305402924802596147845007030018323319131791396326163395399982,37685455998573322283233473495628272882884151955733051271240615393232400038066766492612,11340554654920543820654743324676189058204974819454767909111878552711679317252450844332900023,1507426963815658881829302369936002253341590467738123870441640964819791820419508679774941,88622933661387768838860970937501747992852593914999663837470915852521020390204847299969025040,31485188106226784235438588887813894150656250929908792050432602855778127703904,4512720175590096353727279468877606247059734879128200232334773409708244743804738788150,14996221209354607087170439309448551116135250346276099688655559718012431119595337,4512761329468118971826857802286459904874746282827982352534644206032335694083975731150,3138112267271531574785295790368388223195460576256452567910561844883171583031175090,944341343622494663277356625718281166505450494035841045076422563684121830342521365625691,3138140818719187782563721614214787033077671770210535138944391985207227556754895730,944349935511244146921441804788557775750634905237802883090810184762788101966628864149941,5001947158510346371682049774342065605068359628693804410935355207842559455573666738,1505218754314769720539558983726263711417831262133077983862322051257753116963615252206941,556214717710092363281243120462676953657709705786165519926554235624185993624378422171,167379781911242312128633645347647107174384237673628397119654991882020890518958816364149982,37685455998573322283233473495628275744224948915320580920370973677979152074157153334212,11340554654920543820654743324676189574837030003327348437371155896461679317250911941364150023,7220351863368928344329473850696871415129378208380599114761925413015395274658367274900,424490724631534747816689575372938137869998067014664041137220971389337500502230177450870759],
    [31485188106226783953434458557559558450677946984848991625750783069906902146400,4512720175590096340171488040636028971612722882774176648434776905137921344559655495650,3130832101096604857899414239032424491505023925138494356473562420363372891489686642,942150548304306155868721198576875289234525922018100285325245376640657963549712147716191,3138224659941435554153822806358532631139404697654286017184405247141437799025851570,944375165561322429518295984727300775956402703542594737479858975228477220553299340679441,348970680684779655397284812833940433011933609864265799773209814324375744396378780571,105014548051438132199617735075052911065694475855757431283306689971895809135950186832899982,5030719710378967620296747593603776609730106110476912833756899800462218684674087858,1513877179192927936222239916542738877468594299555023326656382053895563506441971188363191,5030748700860914887328596245023204522925367914143932234801571812357422564701647730,1513885903198753632965928771749352153336926351656637496971242574701092686182120426649941,37902762173172674239884129002378191244391604186538783815767234044447828245919364559812,11405947853164470832874086875992450029333915367632408553522736483256317249391549965426650023,1516119210866290297894071072981817070470031914156645373661021704770825093490797742274941,89133958364459016981694126724509874678595574281083135069266226346902825855922093722778338320,31485188106226783953434458557559558450677946984848991625750783142087675829600,4512720175590096340171488040635196531930140776899161389645714405137918266753717995650,14996221209354494426909713467453506486713334338359328597009749983652737389155401,4512761329468085069362846181604422899916347487130119819240089470247808838615116466150,3138224659941435554153822806358532631139404697654286017184405247141509979799534770,944375165561322429518295984727292844033508703542594737479858975228477219014396371929441,348970631864601987618113469491268022878770562590821094919305978514195387890306921371,105014533360150310218225045203610824779603039001132683336215453261347408258582839801649982,5030719710378967620296747593603776609730106110476912833756899800462290865447771058,1513877179192927936222239916542730945545700299555023326656382053895563504903068219613191,5030748261826608396113911539187240092962453404449408394635809787967114581361308530,1513885771081672775979404021365983582733796351656643367795922307023785558814773395399941,37902762173172674239884129002378194105732401146126313464897592329194580282009751401412,11405947853164470832874086875992450545965970551504989081782013827006317249390011062457900023,1516119078749209440907546322598456431789795914156645520431638698078892418345947429774941,89133950597181853514827713552220305689775124728339518797143748417459495642734773175748184080,31485188106226783953434631111973314155008464022419331436833884851296482844000,4512720175590096340171490440060586266115988079693617871579308155739055316727624245650,3130832101096604857899414017922685249647992854596786749531471614539959224832611442,942150548304306155868721132039083445242973922018100285325245376638854561633208241466191,3138112267158973799426106464020010110285683605450232819651875100862128743088110770,944341343588623039833938737384097161498546703542829570467048268137995466219803246929441,348958182719296703748553921053798779629281425858137333331188731205371909064711222171,105010787081755704908661446164701884326933357134666658302482577079745531363672354801649982,5030719710378967620296747814713515851587137181018620440698990603920412759280065458,1513877179192927936222239983080530721460146299555023326656382053896164640414139157113191,5030748700860914887328596023913465281068336843602224627859481008899228490095670130,1513885903198753632965928705211560309345374351656637496971242574699890418237784489149941,37901916623855189520345672520024066909394011772083905366065627991063233235249801475012,11405693404922283331134584955023262136360492363482017934393561162988641144530588051364150023,1516085388893590908209713626025237924037519914156651244485701437094119098556715711024941,89131969941505169397222261180096137547861366592178470563582527284508441819194789012851262480,31485188106226783953434631111973314155008464022419331436833884923477256527200,4512720175590096340171490440059753826433405973818602612790245655739052238921686745650,14996221209354494426909713467453506486713334338359328597009745253213553286960201,4512761329468085069362846181604422899916347487130119819240089468444406922111210216150,3138112267158973799426106464020010110285683605450232819651875100862200923861793970,944341343588623039833938737384089229575652703542829570467048268137995464680900278179441,348958133899119035969382581860922307152175681003443990172079254484437126432303362971,105010772390467882927268757542043588576514998660450048392119245642634630486305007770399982,5030719710378967620296747814713515851587137181018620440698990603920484940053748658,1513877179192927936222239983080522789537252299555023326656382053896164638875236188363191,5030748261826608396113911539187240092962453404449408394635809785601894989310210930,1513885771081672775979404021365983582733796351656643367795922307022583290870437457899941,37901916623855189520345672520024069770734808731671435015195986275809985271340188316612,11405693404922283331134584955023262652992547547354598462652838506738641144529049148395400023,1516085256776510051223188942179669129348835914156651391256318430402186423411865398524941,89131962174228005930355851919620754468807134859834005219102950696154694345907706076829108240,31485188106226784243259612772260643256382522728721119498157700820062071119200,4512720175590096354003693127951938689323189274456801465328838519222165118973717995650,3130832101096604861609020093996736142894213390669004913334957282308499684371453042,942150548304306156985040104506559859313757922018100285325245141822700085436919178966191,3138224659941435546734611096429909328361025766593264903460995495126445570333064370,944375165561322427285658172867931635797938703542594737479858270774603586214920434429441,348970680684779655040014596963513047697468379793773999917032367672264368163426153371,105014548051438132092105640234029791961189353887364403500866503720566935501611807926649982,5001947158067771465830851548772522377552330265718556338135882631228467522397019058,1505218754181587179318748930271192326950834299555258159643572051257151984530350094613191,5001976148549718732862700200191950290747592069385575739180554643123671402424578930,1505227478187412876062437785477805602819166351656872329958432572062681164270499332899941,37686301547890806997049248384063222158583483540309227348133686463976450220115529577412,11340809103162731320672138395032468349417533531694908788355723672784042922113412758395400023,1507460785854949540990580086710270519952271914156880206648211232496497815353590711024941,88624922088256574605418639373163332959465396057330145975911454813606996693217671480488100880,31485188106226784243259612772260643256382522728721119498157700892242844802400,4512720175590096354003693127951106249640607168581786206539776019222162041167780495650,14996221209354494472875099081200616326634202500966788488330165837131219302601801,4512761329468085083195051268920332617626813878812744636134385902289930725822147716150,3138224659941435546734611096429909328361025766593264903460995495126517751106747570,944375165561322427285658172867923703875044703542594737479858270774603584676017465679441,348970631864601987260843253620840637564305332520329295063128531862084011657354294171,105014533360150310110712950362587705675097917032739655553775267010018534624244460895399982,5001947158067771465830851548772522377552330265718556338135882631228539703170702258,1505218754181587179318748930271184395027940299555258159643572051257151982991447125863191,5001975709515412241648015494355985860784677559691051899014792618733363419084239730,1505227346070332019075913035094437032216036351656878200783112304385374036903152301649941,37686301547890806997049248384063225019924280499896756997264044748723202256205916419012,11340809103162731320672138395032468866049588715567489316615001016534042922111873855426650023,1507460653737868684004055336326909881272035914156880353418828225804565140208740398524941,88624914320979411138552226200873763970644946504586529703788976884163666480030350933457946640,31485188106226784243259785326674398960713039766291459309240802601451651816800,4512720175590096354003695527376495983826454471376242688473369769823299091141686745650,3130832101096604861609019872886996901037182320127297306392866476485086017714377842,942150548304306156985040037968768015322205922018100285325245141820896683520415272716191,3138112267158973795716500609055698458896494139919722262790015217823447968009403570,944341343588623038717619831454412591419314703542829570467047563684121831881424340679441,348958182719296703569918813118585086972048810822891433403099852872285036287502594971,105010787081755704854905398744190324774680796150470144411262483601854157729333975895399982,5001947158067771465830851769882261619409361336260263945077973434686661597002996658,1505218754181587179318748996808984170942386299555258159643572051257753118502518063363191,5001976148549718732862699979082211048890560998843868132238463839665477327818601330,1505227478187412876062437718940013758827614351656872329958432572061478896326163395399941,37685455998573322283233473495628272882884151842423842402432080410591855209445966492612,11340554654920543820654743324676189058204974785357018169226548352516366817252450844332900023,1507426963882250152422541545683375943598991914156886077472890964819791820419508679774941,88622933665302727086576125377621900174607074129755146796893905356189790761341571964289025040,31485188106226784243259785326674398960713039766291459309240802673632425500000,4512720175590096354003695527375663544143872365501227429684307269823296013335749245650,14996221209354494472875099081200616326634202500966788488330161106692035200406601,4512761329468085083195051268920332617626813878812744636134385900486528809318241466150,3138112267158973795716500609055698458896494139919722262790015217823520148783086770,944341343588623038717619831454404659496420703542829570467047563684121830342521371929441,348958133899119035790747473925708614494943065968198090243990376151350253655094735771,105010772390467882873512710121532029024262437676253534500899152164743256851966628864149982,5001947158067771465830851769882261619409361336260263945077973434686733777776679858,1505218754181587179318748996808976239019492299555258159643572051257753116963615094613191,5001975709515412241648015494355985860784677559691051899014792616368143827033142130,1505227346070332019075913035094437032216036351656878200783112304384171768958816364149941,37685455998573322283233473495628275744224948802011372051562438695338607245536353334212,11340554654920543820654743324676189574837029969229598697485825696266366817250911941364150023,7220351863687890694342970608562757878918998442441631648407555295827895274658367274900,424490724650286819548787243077021243078235585685260007616341320749259367243349104298870759],
    [31485188106226783953434458557559558450677946984848949463232657341886125347168,4512720175590096340171488040636028971612722882774176648282144856784407001297915733150,3130832101096620289860676559514838301868949966203496580512664177733773706460727410,942150548304310799755642405899482949274718281118442082200092744592304449206450407953691,944375131966017127420404306645149276489443432416797366565489153680015301681715750108191,55520630711567193999361646555504649716938006047760018001815478385089069587732348379128299400,944383855971847468051014369174370212397967843618757149791238868446941334892568607953691,55521143603396323247387266868961022505420819010087401522265355533078913726488304234449172864,5030719710378967609165170579003157052393487972245526357655387149529476293105617010,1513877179192927932872452807062738232541437282722194829389636162988937315302651501703691,1513885869636753250606154533030582093890447843619070260452289823764420629967031498578691,89002658306829150045614671628636644983288478958918536357162187080444155042255008508811245952,1516110486860464601167824770337625495664686845222204614097435961462131590492347201703691,89133445472630160752812435285014624519965929396113559043362190322799303551626885376243451264,89133956391320060133256288903952715110736006711031808192879196480895445932890705415274866816,1698144997803158381411794014972590456215252066609586267815318538868069289694991533793966169472085,31485188106226783953434458557559558450677946984848949463232657414066899030368,4512720175590096340171488040635196531930140776899161389493082356784403923491978233150,14996221209354607042123611577757526511015683259939844824663680862469311679236169,4512761329468118958271071172893164778751682574438779968661737207050544495353376703650,944375131966017127420404306645149276489443432416797366565489153680015304759521687608191,55520630711567193999361646555504183392348049076803952299478341205368507953413559799401215880,944383723854766611064489618791009573717731843618763020615918600769634210603027514203691,55521135836119159780520853696671453516600369457344121772219474873278496836911880972276874624,5030719710378967609165170579003196589895879642656946919035941636416514570203498610,1513877179192927932872452807062742198502884282722194829389636162988937312224845564203691,1513885737519672393619629782647221455210211843619076131276969556087113505677490404828691,89002650539551986578748258456347075994468029406175256607116306420643738152678585246638947712,1516110486860464601167824770337637393549027845222204614097435961462131592031250170453691,89133445472630160752812435285014857682260907881591591894530758912659584368686693799780367744,89133948624042896666389875731663612446505514129244257623093855731172677354022173447971796096,1698144849824059239874209400798359194329274787703223750012330478589893168987638959547178602477781,31485188106226783953434631111973314155008464022419289274318124342867757142368,4512720175590096340171490440060586266115988079693617871426676107986674945633853233150,3130832101096620289860676117295359818154887825120081366628482573182605149299869810,942150548304310799755642272823899261291614281118442082200092744591102181262114470453691,4523255387184596160407114171782021126847427522954421690129618464533547348219656358150,265926095960920997984816344682495911857644011625402554253547178717161995639613828177755999,944350033999148078366656922217791065965455843618991982778428161355257312614736576703691,55519155180442475662915401324547285374686611321196197899645547256401062634196890918836337024,5030719710378967609165170800112896294250519042787233964597477952987670367711594610,1513877179192927932872452873600530076532989282722194829389636162989538449274819470453691,1513885869636753250606154399954998405907343843619070260452289823763819495994863529828691,89002658306829150045614663805008273163756043318120234501876384398264878051778229246097717632,1516076664887765211483467522994421881206830845222210484922115693786026729530433139203691,89131457049676313168340581476043445118530375168406347320607195283673779245276597540037903744,89131967968366212548784423359538977980001799022127143687195497418501061896163400705347790976,1698107115153778146519960477714973960378797537298913006216792431989568923981997224566415097018581,31485188106226783953434631111973314155008464022419289274318124415048530825568,4512720175590096340171490440059753826433405973818602612637613607986671867827915733150,14996221209354607042123603604301788186811631824188955486513082930217503830378569,4512761329468118958271068773468607484248417377519338745517205955848276551017439203650,4523255387184596160407114171782021126847427522954421690129618464533550426025593858150,265926095960920997984816344682446972010543676010386601784567447719895444966032038594672479,4523296541062618778506692505190874784662438926349874939663374634981438325195482953650,265928515432914170462065963233584311935166652312839561936852790460729715764231673816038743,5030719710378967609165170800112935831752910713198654525978032439874708644809476210,1513877179192927932872452873600534042494436282722194829389636162989538446197013532953691,1513885737519672393619629716109429611218659843619076131276969556086512371705322436078691,89002650539551986578748254544532890084701811585776105679473405079554043902102043594933419392,1516076664887765211483467522994433779091171845222210484922115693786026731069336107953691,89131457049676313168340581476043678280825353653884380171775763873534060062336405963574820224,89131960201089049081918014099064061225537524260738744045053058009867876057195106349052720256,1698106967174679004982375938067082760451104529192461968216614811775049903881514485743043850024277,31485188106226784243259612772260643256382522728721077335639575092041294319968,4512720175590096354003693127951938689323189274456801465176206470868650775711978233150,3130832101096620293570282414479149953258139431734007137374059039678900499342493810,942150548304310800871961311829167519353950281118442082200092509774346571093657439203691,944375131966017125187766494785780136330979432416797366565488449226141667343336843858191,55520630711567193868102943457760041025186234525100687348483178800544481195854697552218849160,944383855971847465818376557315001072239503843618757149791238163993067700554189701703691,55521143603396323116128563771216413813669047487428070868933055948534325334610653407539722624,5001947158067771465828092099064837774383280524078701532618864580193474830938474610,1505218754181587179317918538580245392261373282722429662376825925532567915278237439203691,1505227444625412497051620264548089253610383843619305093439479586308051229942617436078691,88493622030626707866227238923907016301785958019154543243805864549374976285191822067431733632,1507452061849123844264333784066078945146926845222439447084625489187804312355140170453691,88624409196427718376536947933668082800835751172360569950007418789503474388922463133953213824,88624920115117617756980801552606173391605828487278819099524424947599616770186283172984629376,1688447039561485593756183929212291388044469849904333541898519858257484987262170666482454586759381,31485188106226784243259612772260643256382522728721077335639575164222068003168,4512720175590096354003693127951106249640607168581786206387143970868647697906040733150,14996221209354607088088997191504636350936551422547304715984096715947793592682569,4512761329468118972103276260209074496462148966121404785556033639092666382560407953650,944375131966017125187766494785780136330979432416797366565488449226141670421142781358191,55520630711567193868102943457759574700596277554144621646146041620823919561535908972491765640,944383723854766608831851806931640433559267843618763020615917896315760576264648607953691,55521135836119159649262150598926844824848597934684791118887175288733908445034230145367424384,5001947158067771465828092099064877311885672194490122093999419067080513108036356210,1505218754181587179317918538580249358222820282722429662376825925532567912200431501703691,7209816491336366494969393486490104068790165194149796284918901150275355653076342328650,423871341020677304190810077063976868085436868511699617866469030137217035766593077003435351,1507452061849123844264333784066090843031267845222439447084625489187804313894043139203691,88624409196427718376536947933668315963130729657838602801175987379363755205982271557490130304,88624912347840454290114388380317070727375335905491268529739084197876848191317751205681558656,1688446891582386452218599315038060126158492570997971024095531797979308866554818092235667019765077,31485188106226784243259785326674398960713039766291417146725042093022926115168,4512720175590096354003695527376495983826454471376242688320737722070918720047915733150,3130832101096620293570281972259671469544077290650591923489877435127731942181636210,942150548304310800871961178753583831370846281118442082200092509773144303149321501703691,4523255387184596146574909084466111409136961131271796873234382760659913009840750108150,265926095960920997171609074296324752592462044809345587096935081993160572796711069108305759,944350033999148077250338016288106495886223843618991982778427456901383678276357670453691,55519155180442475597286049775674981028810725559866532572979397276833652347170445285654886784,5001947158067771465828092320174577016240311594620409139560955383651668905544452210,1505218754181587179317918605118037236252925282722429662376825925533169049250405407953691,1505227444625412497051620131472505565627279843619305093439479586307450095970449467328691,88493622030626707866227231100278644482253522378356241388520061867195699294715042804718205312,1507418239876424455696295442652559900768302845222445317909305221511699451393226107953691,88622420773473870857694445673569207745276082705983023553918573355355128187423380491475666304,88622931692163770238138287557064740606747506559703819920506875490182410838310183656785553536,1688409156912105360114694896863602410408627928271191668459996780305799807861959464313468634305877,31485188106226784243259785326674398960713039766291417146725042165203699798368,4512720175590096354003695527375663544143872365501227429531675222070915642241978233150,14996221209354607088088989218048898026732499986796415377833498783695985743824969,4512761329468118972103273860784517201958883769201963562411502387890398438224470453650,4523255387184596146574909084466111409136961131271796873234382760659916087646687608150,265926095960920997171609074296275812745361709194329634627955350995894022123129279525222239,4523296541062618764674487417874965066951972534667250122768138931107803986816576703650,265928515432914169648858692847413152669984685496782594780240693736728292921328914746588503,5001947158067771465828092320174616553742703265031829700941509870538707182642333810,1505218754181587179317918605118041202214372282722429662376825925533169046172599470453691,7209816491336366494969391087065546774286899997230355061774369899674221680908373578650,423871341020677304190809935999737116154509978722795054455352643533002081837132393489907031,1507418239876424455696295442652571798652643845222445317909305221511699452932129076703691,88622420773473870857694445673569440907571061191461056405087141945215409004483188915012582784,424490715199242666571562720219137071201321004679854295682795458358592268651814332426482775,8087229759630539600476507555131839373432175873346830210066973387227705642389209550134507311532],
    [31485188106226397898054715460444903110287942623730920480097555356888316533076,14996084986410576761908939097266059476689017349604054815233859010743543040472569,3130832101096589425822226293359523990432162953283409585741873139552917075916453410,942150548308463466358992340851576864033885461219419553157426645210389675891020871491541,944375131966012483516040617473038014181647632280642967188221308734453083458574601232571,944375165532174816920662643673253608801763461219732663807013102890956560534181574616541,944383855971838180242286855642253395453287804994783472715430923823316056419668368366541,55521143603640462099581606640280265670557971369693247323984647154753091782772400689691453460,1513877145497745012693429943366619456041231632280956077841628450288862272026689835607571,1513877179063907346098051969566835050661347461220045774464241906724861307512941340241541,1513885869503570709419676181535834837312871804995096583372659727657220803398428133991541,89002658299243918440666559900903850131138378839537603004049699437774803251717781866128566292,89133443491661287408944292374756642064556072864165202526492190251556676249314025341602345474,89133445465044929147864327408943644605877939248670134446287719824621645995863533911362402324,89133956383490143637825980023712418033603536011833570861529923539647362010891809303135754004,1698144997658647542406386217571745816361175814644344576392990609908098285756472185936907348501917,31485188106226397898054715460547637553015151896872541880667573230827688974676,14996084986410576761908939097266059476689017349604054815233859010635271879947769,3130831662062282934607541587523559560469248443589646602867069023713664980009842210,4512761329487986326765880139269322524457382568831523161865999153260771179923840241500,944375131966012483516040617473041980143094632280642967188221308734453084997477569982571,944375165532174816920662643673253608801763461219732663807013102890956555917472668366541,944383723854757323255762105258892756773051804994789343540110656146008932130127274616541,55521135836363298632715193467990696681737521816949967573938766494952674893195977427519155220,1513877145497745012693429943366623422002678632280956077841628450288862273565592804357571,1513877179063907346098051969566835050661347461220045774464241906724861302896232433991541,1513885737386489852433151431152474198632635804995102454197339459979913679108887040241541,89002650531966754973800146728614281142317929286794323254003818777974386362141358603956268052,89133443491661287408944292374756875226851051349643235377660758841416957066473419631465887234,89133445465044929147864327408943644605877939248670134446287719824621645995763948045035777044,89133948616212980170959566851423315369373043430046020291744582789924593432023277335832683284,1698144849679548400868801603397514554475198535737982058590002549629922165049119611690119781507613,31485188106226397898054715460444903110287942623730920480102285796072418728276,14996084986410576761908939097266059476689017349604054815233861375963135091570169,3130832101096589425822225851140045506718100812199994371857691532636528926704498210,942150548308463466358992207775993176050781461219419553157426645208586273974516965241541,4523255387184562271216596931274794167119886569424541184169146566447463097246476232530,4523255547961521824894806492017280579823389040443268817403384570607190172853449616500,944350033999138790557929408685674249020775804995018305702620216731632034141836337116541,55519155180686614515109741095866528539823763680802043701364838878075240690480987374078617620,1513877145497745012693429943366619456041231632280956077841628450290064539971025773107571,1513877179063907346098051969566835050661347461220045774464241906725462441485109308991541,1513885869503570709419676048460251149329767804995096583372659727656018535454092196491541,89002658299243918440666552077275478311605943198739301148763896755595470505902850583066273812,89131455068707439824472434653971276753354300816058839876094293871341624958401651914737562114,89131457042091081563392469688158279294676167200563771795889823444406594704951160484497618964,89131967960536296053354114479298680902869328322928906355846224477252977974164504593208678164,1698107115009267307514552680314129320524721285333671314794464503029597920043477876709356276048413,31485188106226397898054715460547637553015151896872541880672303670011791169876,14996084986410576761908939097266059476689017349604054815233861375854863931045369,3130831662062282934607541366413820318612217373047938995924978217890251313352767010,4512761329487986326765877739844765229954117371912081938721467901457369263419933991500,4523255387184562271216596931275210386961177622362048813563677816447464636149444982530,4523255547961521824894806492017280579823389040443268817403384570607185556144543366500,944349901882057933571404724840105454332091804995024176527299949054324909852295243366541,265928515434082190195827363373319902549269654191458805330885025387062241744089807394319339,1513877145497745012693429943366623422002678632280956077841628450290064541509928741857571,1513877179063907346098051969566835050661347461220045774464241906725462436868400402741541,1513885737386489852433151364614682354641083804995102454197339459978711411164551102741541,89002650531966754973800142816800095232551711466395172326360917436884636356226664931901975572,89131455068707439824472434653971509915649279301536872727262862461201905775561046204601103874,89131457042091081563392469688158279294676167200563771795889823444406594704851574618170993684,89131960193259132586487705218823764148405053561540506713703785068619792135196210236913607444,1698106967030168165976968140666238120597028277227220276794286882815078899942995137885985029054109,31485188106226398187879869675145987915992518367603048817525566661025682446676,14996084986410576807874324711013169316609885512211514706864288926591346418546169,3130832101096589429531832148323835641821352418813920142603578015560413190262847010,942150548308463467475311246781261434113117461219419553157426880028347554003813840241541,944375131966012481283402805613668874023183632280642967188221073916495205345781632482571,944375165532174814688024831813884468643299461219732663807012633255040804308595637116541,944383855971838178009649043782884255294823804994783472715430454187400300194082430866541,55521143603640461968322903542535656978806199847033916670652347663856061436438559972645365780,7209775336820453066033336578408153387440909211158016217459570254367872002275773107530,7209775497597412619711546139150639800144411682176743854515705355981035601320246491500,1505227444492229955865141913053341997032807804995331416359849725018809281486807040241541,88493622023041476261279127196174221449635857899773609890693377000353182540198405534612416532,88624407215458845032668805023410100345425894640412213433137418718260847086609603099312108034,88624409188842486771588840057597102886747761024917145352932948291325816833159111669072164884,88624920107287701261550492672365876314473357788080581768175152006351532848187387060845516564,1688447039416974754750776131811446748190393597939091850476191929297513983323651318625395765789213,31485188106226398187879869675248722358719727640744670218095584534965054888276,14996084986410576807874324711013169316609885512211514706864288926483075258021369,3130831662062282938317147442487871211858437909120157159728773899721161094356235810,4512761329487986340598085226585232242167848960514147978760765221218649292716808991500,944375131966012481283402805613672839984630632280642967188221073916495206884684601232571,944375165532174814688024831813884468643299461219732663807012633255040799691886730866541,944383723854757321023124293399523616614587804994789343540110186510093175904541337116541,55521135836363298501456490370246087989985750294290636920606467004055644546862136710473067540,7209775336820453066033336578408569607282200264095523846854101504367873541178741857530,7209775497597412619711546139150639800144411682176743854515705355981030984611340241500,1505227312375149098878617162669981358352571804995337287184529457341502157197265946491541,423871340984345165209870845887315851744162190166700021674708137585887541351074982840118251,88624407215458845032668805023410333507720873125890246284305987308121127903768997389175649794,88624409188842486771588840057597102886747761024917145352932948291325816833059525802745539604,88624912340010537794684079500076773650242865206293031198389811256628764269318855093542445844,1688446891437875613213191517637215486304416319032729332673203869019337862616298744378608198794909,31485188106226398187879869675145987915992518367603048817530297100209784641876,14996084986410576807874324711013169316609885512211514706864291291810938469643769,3130832101096589429531831706104357158107290277730504928719396408644025041050891810,942150548308463467475311113705677746130013461219419553157426880026544152087309933991541,4523255387184562257384391843958884449409420177741916367274380498489584984453507482530,4523255547961521811062601404701370862112922648760644000508383684691433947267512116500,944350033999138789441610502755989678941543804995018305702619747095716277916250399616541,55519155180686614449480389546994224193947877919472378374698688992155388448998351850760529940,7209775336820453066033336578408153387440909211158016217459570255570139946611710607530,7209775497597412619711546139150639800144411682176743854515705356582169573488215241500,1505227444492229955865141779977758309049703804995331416359849725017607013542471102741541,88493622023041476261279119372545849630103422258975308035407574318173849794383474251550124052,424488295689747343004865121244556151569145651390766954726796479274973743021761015807324633,424488305141963500465345751212881462856595007082717923285378193387647400636868930207381483,88622931684333853742707978676824443529615035860505582589157602548934326916311287544646440724,1688409156767594521109287099462757770554551676305949977037668851345828803923440116456409813335709,31485188106226398187879869675248722358719727640744670218100314974149157083476,14996084986410576807874324711013169316609885512211514706864291291702667309118969,3130831662062282938317147221378131970001406838578449552786683093897747427699160610,4512761329487986340598082827160674947664583763594706755616233969415247376212902741500,4523255387184562257384391843959300669250711230679423996668911748489586523356476232530,4523255547961521811062601404701370862112922648760644000508383684691429330558605866500,944349901882057932455085818910420884252859804995024176527299479418409153626709305866541,265928515434082189382620092987148743284087687375401838174273022310618864444997158188231659,7209775336820453066033336578408569607282200264095523846854101505570141485514679357530,7209775497597412619711546139150639800144411682176743854515705356582164956779308991500,1505227312375149098878617096132189514361019804995337287184529457340299889252930008991541,423871340984345165209870704823076099813235300377795458263591750981616832083462278977825771,424488295689747343004865121244580621492695819198274930961286344773607018358551910598866393,424488305141963500465345751212881462856595007082717923285378193387647400537283063880756203,88622923917056690275841569416349526775150761099117182947015163140301141077342993188351370004,8087229758938354027188066553653847958014696724689103558834695142079050823387043978653926341364],
    [31485188106226783945383764752099634436459137842933478405960427881641308949844,14996084986410689377122837207570079500991366271181319516003354382931827599583737,3130832101096604857783488613841937800796088994348408558254090461416689601156524578,942150548308468110245913548174184524074077820319761325570504514277358274584868506729041,3138224660053020871176528580729576000818460650082657914307597678617605935045216678,3138224771595727582732930749664896434261563628143827305612396015644482740636100130,3138253650534968138150414194934343337939677288880952075166923441327753570250794530,944383889604889065564115267347712732613729154823250294668290104554886780298331363897791,5030719710821542515018207995546503538174734905816850787706702449068510787351546278,5030719822364249226574610164481823971617837883878020179688571536162162952535287330,5030748701303489781992093609751270875295951544615144949243098961845433782149981730,1513885903336098125232140008572789664304225257423661061579340815270326580530264957647791,1516110487060238412947542362054722883907859325884483444490988159536287509056718974888821,1516110520626400746352164388254938478527975154823571233095580947569450854677003160772791,1516119211066064109673788600223938265179499498598620133985977855496308987838942273272791,89133958376448576615321787197377840735220014692126751679214045439051961421795640851883855188,31485188106226783945383764752202368879186347116075099806530445755580681391444,14996084986410689377122837207570079500991366271181319516003354382823556439058937,3130831662062298366568803908005973370833174484654645575379286345577437505249913378,4512761329488020215674105130558064403292717656140158849518148005385619873771475479000,3138224660053020871176528580729589179985924540219798101434449174246642754335738278,3138224771595727582732930749664896434261563628143827305612396015644410559862416930,3138253211500661646935729489098378907976762779186428235001161416937445586910455330,944383757487808208577590516964344162010599154823256165492969836877579652930984332647791,5030719710821542515018207995546516717342198795953990974833553944697547606642067878,5030719822364249226574610164481823971617837883878020179688571536162090771761604130,5030748262269183290777408903915306445333037034920621109077336937455125798809642530,1513885771219017268245615258189421093701095257423666932404020547593019453162917926397791,1516110487060238412947542362054726849869306325884483444490988159536287510595621943638821,1516110520626400746352164388254938478527975154823571233095580947569450851599197223272791,1516119078948983252687263849840577626499263498598620280756594848804376312694091960772791,89133950609171413148455374025088271746399565139383135407091567509608631208608320304853700948,31485188106226783945383592197685878732128620805363138594886786978619932642644,14996084986410689377122829234114341176787314835430430177852763546338795904018937,3130832101096604857783487950512720075224995782723285737427818055772546561440786978,942150548308468110245913348560808992099421820319761325570504514276156006640532569229041,15031094232892103040170186315584519076397629838314973045390869422527636465453437,15031094767165192329990608616861968490055900175593339177107962756053949486736889,3138141257752506383422697189266603091514862985051776056808120889404301474597316130,944350067632189675879757820391133586181217154823485127655479397463202758020499332647791,5030719710821542515018208437765982021888797046900266001590884055984898936563501478,5030719822364249226574610606701302455331900024961435393572753140713331509696144930,5030748701303489781992093609751270875295951544615144949243098959480214190098884130,1513885903336098125232140008572789664304225257423661061579340815269124312585929020147791,1516076665087539023263185048173727425458451325884489315315667891860783782066972881138821,1516076698653701356667807074373943020078567154823577103920260679893947127687257067022791,1516085389093364719989431153267359118746987498598626004810657587819602992904860242022791,89131969953494729030849921652964103604485807003222087173530346376657577385068336141956779348,31485188106226783945383592197788613174855830078504759995456804852559305084244,14996084986410689377122829234114341176787314835430430177852763546230524743494137,3130831662062298366568803465786494887119112343571230361495104741026268948089055778,4512761329488020215674100331708949814286187262301276403229085504183351929435537979000,15031094232892103040170186315585902204061242893483995488817682967488446202055037,15031094767165192329990608616861968490055900175593339177107962755981768713053689,3138140818718199892208012704540377903408979545898959823584449666106967973811856930,4523296702160134151936639346718520477221207184625438186961497949958130653152301397750,5030719710821542515018208437765995201056260937037406188717735551613935755854023078,5030719822364249226574610606701302455331900024961435393572753140713259328922461730,5030748262269183290777409125025045687190068105462328716019427736182880689313424930,1513885771219017268245615324727212937692647257423666932404020547591817185218581988897791,1516076665087539023263185048173731391419898325884489315315667891860783783605875849888821,1516076698653701356667807074373943020078567154823577103920260679893947124609451129522791,1516085256976283863002906469421790324058303498598626151581274581127670317760009929522791,89131962186217565563983512392488720525431575270877621829050769788303829911781253205934625108,31485188106226784235208918966800719242163713586805606743388439185778674863444,14996084986410689423088222821317189340912234433788779407633784298779630977657337,3130832101096604861493094468806249452185278459878919115115795337424185715502918178,942150548308468111362232454103869094153309820319761325570504749095316152697661475479041,3138224660053020867466922725765264349429271184552147357445892802610109820698823078,3138224771595727579023324894700584782872374162613316748750536132605801965557392930,3138253650534968134440808339970031686550487823350441518305063558289072795172087330,944383889604889064447796361418028162534497154823250294668289400101013145959952457647791,5001947158510346371681129515608184260164527457650025962670179879732509325184403878,5001947270053053083237531684543504693607630435711195354652203973857346151100458530,5001976148992293638655015129812951597285744096448320124206731399540616980715152930,1505227478324757371677605740090296824024161257423895894566530812631915058618643863897791,1507452062048897656044051375783176333390099325884718277478177687261960230919511943638821,1507452095615059989448673401983391928010215154823806066082770475295123576539796129522791,1507460786054723352770297613952391714661739498598854966973167383221981709701735242022791,88624922100246134239046299846031299016089836468373762585859273905756132259091218609593617748,31485188106226784235208918966903453684890922859947228143958457059718047305044,14996084986410689423088222821317189340912234433788779407633784298671359817132537,3130831662062298370278409762970285022222363950185156132240991221584933619596306978,4512761329488020229506310217873974121003184047822783666412914073343497986564444229000,3138224660053020867466922725765277528596735074689287544572744298239146639989344678,3138224771595727579023324894700584782872374162613316748750536132605729784783709730,3138253211500661643226123634134067256587573313655917678139301533898764811831748130,944383757487808207461271611034659591931367154823256165492969132423706018592605426397791,5001947158510346371681129515608197439331991347787166149797031375361546144474925478,5001947270053053083237531684543504693607630435711195354652203973857273970326775330,5001975709957987147440330423976987167322829586753796284040969375150308997374813730,1505227346207676514691080989706928253421031257423901765391210544954607931251296832647791,1507452062048897656044051375783180299351546325884718277478177687261960232458414912388821,1507452095615059989448673401983391928010215154823806066082770475295123573461990192022791,1507460653937642495783772863569031075981503498598855113743784376530049034556884929522791,88624914332968970772179886673741730027269386915630146313736795976312802045903898062563463508,31485188106226784235208746412386963537833196549235266932314798282757298556244,14996084986410689423088214847861451016708182998037890069483193462186599282092537,3130832101096604861493093805477031726614185248253796294289522931780042675787180578,942150548308468111362232254490493562178653820319761325570504749094113884753325537979041,15031094232892103040170186315584519076397629838314973045235862391342975733139837,15031094767165192329990608616861968490055900175593339176797948693684628022109689,3138141257752506383422697189266603091514862985051776056807810875341932153132688930,944350067632189675879757820391133586181217154823485127655478693009329123682120426397791,5001947158510346371681129957827662743878589598733441176554361486648897474396359078,5001947270053053083237532126762983177321692576794610568536385578408514708261316130,5001976148992293638655015129812951597285744096448320124206731397175397388664055330,1505227478324757371677605740090296824024161257423895894566530812630712790674307926397791,7220310710766789015474399889234796811035400139194094329659482574737753929765849888780,7220310871543748569152609449977283223738902610210913948694714455557349550050035772750,1507426964082023964202259072925497138308459498598860837797847115545275714767653210772791,88622933677292286720203785850489866231231514540798763406841724448338926327215119093394541908,31485188106226784235208746412489697980560405822376888332884816156696670997844,14996084986410689423088214847861451016708182998037890069483193462078328121567737,3130831662062298370278409320750806538508301809101740918356809617033765062435449378,4512761329488020229506305419024859531996653653983901220123851572141230042228506729000,15031094232892103040170186315585902204061242893483995488662675936303785469741437,15031094767165192329990608616861968490055900175593339176797948693612447248426489,3138140818718199892208012704540377903408979545898959823584139652044598652347229730,4523296702160134151936639346718520477221207184625438186960793496084496314773395147750,5001947158510346371681129957827675923046053488870581363681212982277934293686880678,5001947270053053083237532126762983177321692576794610568536385578408442527487632930,5001975709957987147440330645086726409179860657295503890983060173878063887878596130,1505227346207676514691081056244720097412583257423901765391210544953405663306960895147791,7220310710766789015474399889235213030876691192131601959054013824737755468668818638780,7220310871543748569152609449977283223738902610210913948694714455557346472244098272750,1507426831964943107215734389079928343619775498598860984568464108853343039622802898272791,424490724707715039228336350420775752778988699285095211601095821467830055025238558652387627],
    [31485188106226398188109712287415275452394150120642119752555465738256601803924,14996084986410576853878780264519903228209927343919531104239070494057719784638777,3130832101096589429648677593538403182582604012991256299763632149858377654333754470,3130832212639296144915605434007263468471246370462882593133701099540349465351639330,3138224660052032984530425532929183820530891764892085588112659024560504713299244198,348967469387794037267764708502118815242000736163467323962240837677104040499670896971,23609596400123789756397275429380537730446521824443007341941602253619297751419786711412,944383889538000513646908880802811840613469576644844534172628579499120674646475888844041,1513877145497745013810025646526619671016950637891898893956030591195488463166009522267071,1513877179063907348331243375886835480612785472441931455005041184044048438441079386276041,1513885869503570710571156984622393450738338742095127063353365140613175435891022400621821,1513885903069733045092374713982609260334173576645157644833679045612520980035880185719041,1516110486793873330574585661144542049986369691596649325934058407305643282982500218585071,168589980039391463164416681430831909612541732553403276740881856068021497249025147685719082,11406013231544814150859621594799879980856512292460683045748493177353389761632187086798219123,89133958356873785376746014996777079826445476800679563751184173283356836855831923191470545636,31485188106226398188109712287415275452394150120642119752555465810437375487124,14996084986410576853878780264517136972882701233581486217385443404136100311435577,3130831662062282938433992887702438752619689503297493316888828034019125558427143270,3130831773604989653700920728171272680173404080494839236005193992443023730863984930,3138224660052032984530425532929223358033283435303506149493213511447542990397125798,348967469387794037267764708502119008046276706733086432407288798231142873593265213771,23609593097196768331734158301840634661162603112675083216901978868124663993338946212212,944383757420919656660384130419443270010339576644850404997308311821813547279128857594041,1513877145497745013810025646526619671016950637891898893956030591195488466243815459767071,1513877179063907348331243375886827548689891472441931455005041184044048435363273448776041,1513885737386489853584632234239032812058102742095132934178044872935868311601481306871821,1513885770952652188105849963599240689731043576645163515658358777935213852668533154469041,1516110486793873330574585661144553947870710691596649325934058407305643284521403187335071,168589980039391463164416681430831967632468060306593972980353291614896497245947341748219082,11406012237606368105937746577404860771164633362726453004391357544346697828957042236485719123,89133950589596621909879601824487510837625027247935947479061695353913506642644602644440391396,31485188106226398188109712287415275452394150120642119752560196177440703999124,14996084986410576853878780264519903228209927343919531104239072859277311835736377,3130832101096589429648677593538403182582604012991256299763632142762718878180461670,3130832212639296144915605434007263468471246370462882593133701092444690689198346530,3138112267269571229802708969480922057820139602146324783638038079553440766857720998,348954971422311085619033825021569037171463156994841580909808472741321792099433533771,23608750850806305036858818775345965577873677631040308156012482038143253760547270513012,944350067565301123962551433846232694180957576645079367159817872407436652368643857594041,1513877145497745013810025646526619671016950637891898893956030591196690731110345459767071,1513877179063907348331243375886835480612785472441931455005041184044649572413247355026041,1513885869503570710571156984622393450738338742095127063353365140611372033974518494371821,1513885903069733045092374713982609260334173576645157644833679045610717578119376279469041,1516076664821173940890228347263546591536961691596655196758738139630139555992754124835071,168586219069709035873460395018048463945126770593128550871351044162162399772035401591969082,11405758783302626649120119622167486569495831235484364692244317857085713055637253004766969123,89131969933919937792274149452363342695711269111774899245500474220962452819104618481543469796,31485188106226398188109712287415275452394150120642119752560196249621477682324,14996084986410576853878780264517136972882701233581486217385445769355692362533177,3130831662062282938433993108812177994476720573839200923830918828016441264828730470,3130831773604989653700920949281011922030435151036546842947284786440339437265572130,3138112267269571229802708969480961595322531272557745345018592566440479043955602598,348954971422311085619033825021569229975739127564460689354856433295360625193027850571,23608747547879283612195701705032878447781509512254991196667793692648620002466430013812,4523296701839510553803867435973795770007171154161565069992599847317025001296826344000,1513877145497745013810025646526619671016950637891898893956030591196690734188151397267071,1513877179063907348331243375886827548689891472441931455005041184044649569335441417526041,1513885737386489853584632300776824656049654742095132934178044872934064909684977400621821,1513885770952652188105850030137032533722595576645163515658358777933410450752029248219041,1516076664821173940890228347263558489421302691596655196758738139630139557531657093585071,168586219069709035873460395018048521965053098346319247110822479709037399768957595654469082,11405757789364180604198244621993535865933038323358777229012182224079021122962108154454469123,89131962166642774325407740191887959616657037379430433901020897632608705345817535545521315556,31485188106226398188109712287415275452394150120642120062569528107578066431124,14996084986410576807913394650772793388289059181312071213073661671763898603505977,3130832101096589429648677593538403182582604012991256299763787156889562315066068070,3130832212639296141205999579042951817082056904932372036272306237595222672469872930,3138224660052032977111213823000560517752512833831064474389404279576697145338770598,348967469387794036910494492631691429927535506092975524106063391024992664266718269771,23609596400123789744951912241542187611850000391304020333941601943605235382098322084212,944383889538000511414271068943442700455005576644844534172627875045247040308096982594041,7209775336820453066039215169572877250197298791446893680777046076608191254388428517030,7209775497597412619723303321480087525657190842754547093145417688438544642251261276000,1505227444492229955900303810210216040379042742095361896340555137974763913979401306871821,1505227478058392289305202633640747279895645576645392477820869277792067336237052060719041,1507452061782532573671094674872995499468609691596884158921247935031316004845293187335071,167627171800661165020947595330771044042149146999405750935274418215376076220887940654469082,11340874481543074638657673113839898300940130456523183280581480366881115434354049879766969123,88624922080671343000470527645430538107315298576926574657829401750061007693127500949180308196,31485188106226398188109712287415275452394150120642120062569528179758840114324,14996084986410576807913394650770027132961833070974026326220034581842279130302777,3130831662062282938433992887702438752619689503297493316888983041050310219159456870,3130831773604989649991314873206961028784214614964328679143799130497896937982218530,3138224660052032977111213823000600055254904504242485035769958766463735422436652198,348967469387794036910494492631691622731811476662594632551111351579031497360312586571,23609593097196768320288795114002284542566081679536096208901978558110601624017481585012,944383757420919654427746318560074129851875576644850404997307607367939912940749951344041,7209775336820453066039215169572877250197298791446893680777046076608194332194366017030,7209775497597412619723303321479255085974608736879531834356355188438541564445323776000,1505227312375149098913779059826855401698806742095367767165234870297456789689860213121821,1505227345941311432318677883257378709292515576645398348645549010114760208869705029469041,1507452061782532573671094674873007397352950691596884158921247935031316006384196156085071,167627171800661165020947595330771102062075474752596447174745853762251076217810134716969082,11340873487604628593735798096444879091248251526788953239224344733874423501678905029454469123,88624914313394179533604114473140969118494849024182958385706923820617677479940180402150153956,31485188106226398188109712287415275452394150120642120062574258546762168626324,14996084986410576807913394650772793388289059181312071213073664036983490654603577,3130832101096589429648677593538403182582604012991256299763787149793903538912775270,3130832212639296141205999579042951817082056904932372036272306230499563896316580130,3138112267269571226093103114516610406430950136615814226776333203545944652511327398,348954971422311085440398717086355344514230541959595680981719594408234919322224906571,23608750850806305031136137181426790518575416914470814652012481728129191391225805885812,944350067565301122846232527916548124101725576645079367159817167953563018030264951344041,7209775336820453066039215169572877250197298791446893680777046077810459198724366017030,7209775497597412619723303321480087525657190842754547093145417689039678614419230026000,1505227444492229955900303810210216040379042742095361896340555137972960512062897400621821,1505227478058392289305202633640747279895645576645392477820869277790263934320548154469041,1507418239809833185103056266921684611098433691596890029745927667355812277855547093585071,167623410830978737783747356338499157926986746023327538956963699082954478743898194560719082,11340620033300887138640277991820413491340313657359364927077305046613438728359115797735719123,88622933657717495481628013649889105322456976649351575478811852292643801761251401432981232356,31485188106226398188109712287415275452394150120642120062574258618942942309524,14996084986410576807913394650770027132961833070974026326220036947061871181400377,3130831662062282938433993108812177994476720573839200923831073835047625925561044070,3130831773604989649991315094316700270641245685506036286085889924495212644383805730,3138112267269571226093103114516649943933341807027234788156887690432982929609208998,348954971422311085440398717086355537318506512529214789426767554962273752415819223371,23608747547879283606473020111113703388483248795685497692667793382634557633144965386612,4523296701839510539971662348657886052296704762478940253097364143443390662917920094000,7209775336820453066039215169572877250197298791446893680777046077810462276530303517030,7209775497597412619723303321479255085974608736879531834356355189039675536613292526000,1505227312375149098913779126364647245690358742095367767165234870295653387773356306871821,1505227345941311432318677949795170553284067576645398348645549010112956806953201123219041,1507418239809833185103056266921696508982774691596890029745927667355812279394450062335071,167623410830978737783747356338499215946913073776518235196435134629829478740820388623219082,11340619039362441093718402991646462787777520745233777463845169413606746795683970947423219123,424490724613954680567848011900360226736962233271757219337414694466997370369495562431078075],
    [31485188106226784235438761579070006778565345339844677678418338263009594220692,14996084986410689469092678374823923252512276265496795805008565866246004343749945,3130832101096635725532464554985644613674382136186259720396215504588679830292706406,3130832212639342440799392395454504899563024493657889184047159297015342244575085858,3138224660053993325803406498907163674383603157391289015297365178223896503933442278,348967469388080026361480151012003699513865069527976566713622061596086140242086901131,3138253650535971456815742382722097971937573558616974347917913389660689826456416358,348970693100804649773380260315155874810204545004235802311028862273097652404942602571,5030719710821542518728733667080043390620274285227310778722513275454902668020817126,5030719822364249233995661507548903676508916642698946583485945599440692671141853538,37847146744244672312908075153413928162708212042811908571222167438186614564899264375992,37847147583398730653746885367765850252002418727992018253461193424797389086881727447412,37902762173172674239884129059610787092050434410119707623550743271507077597774809982200,1715450837914844336434602746966938799298432382914405326668778852763793451256216483594653,55708722750683287027005515454241499868934695338128830642955363224056110038666580532920774,1516119244632226443078410625384496710339688657455712397746546895228526778138259037500291,31485188106226784235438761579070006778565345339844677678418338335190367903892,14996084986410689469092678374821156997185050155158750918154938776324384870546745,3130831662062329234317779849149680183711467626492496737521411388749427734386095206,3130831773605035949584707689618514111265182203689845826918652189918016510087431458,3138224660053993325803406498907163674383603157391289015297365178223968684707125478,348967469388080026361480151012003506709589098958357458268574101042047198877332059531,3138253211501664965601057676886133541974659048922450507752151365270381843116077158,348970644280626981994208916972483271872765527161171989012077065908878354534115901771,5030719710821542518728733667080043390620274285227310778722513275454974848794500326,5030719822364249233995661507548877318173988862424666209232242608182655122947651938,37847143441317650888244958025874025093424293331043984446182544052691980806818423876792,37847144280471709229083768240225946038182181232389082268769426725404054492710500106612,37902762173172674239884129059610789953391231369707237272681101556253829633865196823800,1715450837914844336434602746966938810772866762259342992111925898450833913413342813553053,55708717896135059860214009699838686658237154667967688641729957908876008665075485622927814,1516119112515145586091885875001128139736558657455712544517163888536594101454505756250291,31485188106226784235438589024656251074234828302274337867344697359988217913492,14996084986410689469092670401368184928308224829745906466857975029652972648185145,3130832101096635725532463891656426888103288924561136899569943098944536790576968806,3130832212639342440799391732125287173991931282032766363220886889005979612808250658,3138112267271531571075689935458901911672850994645528210822744233216832557491919078,348954971422597074712749267531453921443327490359350823661189696660303891841849537931,3138141257753509702088025377054357725512759254787798329559110837737237730802937958,348958195135321698124649368535014221427552360998107335869007779154093817073275044171,5030719710821542518728734109299521874334336426310725992606694882371290817232772326,5030719822364249233995661949768382160222978783782361797370127203991861228302711138,37847146744244672312908075267867560041091713228777122902612037518181884125715162180792,37847147583398730653746885482219482130385919913957232584851063504792658647697625252212,37901916623855189520345672520029846817861091402682222008154202178124847806697297995000,1715412568982188798894857859722761367416656391382727794387630244636047768123768030167453,55707479986337132326052076427927544838972110233798544341435473773383038343659173597675974,1516085422659527053394053178427917563907176657455718268571226627551820783204177006250291,31485188106226784235438589024656251074234828302274337867344697432168991596692,14996084986410689469092670401365418672980998719407861580004347939731353174981945,3130831662062329234317779406930201699997405485409081523637229784198259177225237606,3130831773605035949584707247399035627551120062606430613034470583001628360875476258,3138112267271531571075689935458901911672850994645528210822744233216904738265602278,348954971422597074712749267531453728639051519789731715216141736106264950477094696331,3138140818719203210873340892328132537406875815634982096335439614439904230017478758,348958146315144030345478029342137556146170645573794884264850341879120093076112343371,5030719710821542518728734109299521874334336426310725992606694882371362998006455526,5030719822364249233995661949768355801888051003508081423116424212733823680108509538,37847143441317650888244958197554472910999545109991805943267349172687250367634321681592,37847144280471709229083768411906393855757433011336903765854231845399324053526397911412,37901916623855189520345672520029849679201888362269751657284560462871599842787684836600,1715412568982188798894857859722761378891090770727665459830777290323088230280894360125853,55707475131788905159260570678901241454613192659597488549983602240886202214601185621443014,1516085290542446196407528494582340837295598657455718415341843620859888106520423725000291,31485188106226784235438761579070006778565345339844677988432400632331058847892,14996084986410689423127292761076813412591408102889335913843157043952183162617145,3130832101096635725532464554985644613674382136186259720396370511619864491025020006,3130832212639342437089786540490193248173835028127378627185764435070215451693319458,3138224660053993325803406498907163674383603157391289015297055164161527182468815078,348967469388080026540115258947217392171097684563222466641710164894017089715633960331,3138253650535971456815742382722097971937573558616974347917603375598320504991789158,348970693100804649952015368250369567467437160039481702239116965571028601878489661771,5001947158510346371682049332177412461220877371529975396824595844173774412971908326,5001947270053053083239371317681961095720330263471100644726633306214437623211178338,37630686118962805081518557722937309195496612829721339111588620012722267723756161707192,37630686958116863416634686343370056225492558798331955289827646154340073430399357092212,37686301547890806997049248441295818006242313763890151155917195691035699571970974999800,1705653991154791300928969327967068493926002460293770639178547211781064011673082564772253,55390575078060732892044122533945736000089418992405879109878356004164069138108490233938374,1507460819620885686174919639112950159821928657455947230733736422954199500001052006250291,31485188106226784235438761579070006778565345339844677988432400704511832531092,14996084986410689423127292761074047157264181992551291026989529954030563689413945,3130831662062329234317779849149680183711467626492496737521566395780612395118408806,3130831773605035945875101834654202459875992738159335270057257327972889717205665058,3138224660053993325803406498907163674383603157391289015297055164161599363242498278,348967469388080026540115258947217199366821713993603358196662204339978148350879118731,3138253211501664965601057676886133541974659048922450507751841351208012521651449958,348970644280626982172844024907696964529998142196417888940165169206809304007662960971,5001947158510346371682049332177412461220877371529975396824595844173846593745591526,5001947270053053083239371317681934737385402483196820270472930314956400075016976738,37630682816035783656855440595397406126212694117953414986548996627227633965675321207992,37630683655189841991971569215830152011672321302729019305135879454946738836228129751412,37686301547890806997049248441295820867583110723477680805047553975782451608061361841400,1705653991154791300928969327967068505400436839638708304621694257468104473830208894730653,55390570223512505725252616779542922789391878322244737108652950688983967764517395323945414,1507460687503804829188394888729581589218798657455947377504353416262266823317298725000291,31485188106226784235438589024656251074234828302274338177358759729309682540692,14996084986410689423127284787621075088387356667138446575692566207359151467052345,3130832101096635725532463891656426888103288924561136899570098105975721451309282406,3130832212639342437089785877160975522602741816502255806359492027060852819926484258,3138112267271531574785295790423213563062040460176038767683984088130774689641371878,348954971422597075070019483401881306757792720429842623517366368277259344771140597131,3138141257753509705797631232018669376901948720318308886420350692651179862952390758,348958195135321698481919584405441606742017591068599135725184450771049270002566103371,5001947158510346371682049774396890944934939512613390610708777451090162562183863526,5001947270053053083239371759901439579434392404554515858610814910765606180372035938,37630686118962805081518557837390941073880114015686553442978490092717537284572059511992,37630686958116863416634686457823688103876059984297169621217516234335342991215254897012,37685455998573322283233473495634052791351231473022159044520654597653469780893463012600,1705615722222135763521036230739937356162378182715469018131032682504784505257709362545053,55389332313714578193402484321321527599232522504860228640149912374153197490628567755653574,1507426997648186297606881098086055583468648657455953101558416155277493505066969975000291,31485188106226784235438589024656251074234828302274338177358759801490456223892,14996084986410689423127284787618308833060130556800401688838939117437531993849145,3130831662062329234317779406930201699997405485409081523637384791229443837957551206,3130831773605035945875101392434723976161930597075920056173075721056501567993709858,3138112267271531574785295790423213563062040460176038767683984088130846870415055078,348954971422597075070019483401881113953516749860223515072318407723220403406385755531,3138140818719203214582946747292444188796065281165492653196679469353846362166931558,348958146315144030702748245212564941460635875644286684121027013496075546005403402571,5001947158510346371682049774396890944934939512613390610708777451090234742957546726,5001947270053053083239371759901413221099464624280235484357111919507568632177834338,37630682816035783656855440767077853943787945896901236483633801747222903526491219012792,37630683655189841991971569387510599829247573081676840802220684574942008397044027556212,37685455998573322283233473495634055652692028432609688693651012882400221816983849854200,1705615722222135763521036230739937367636812562060406683574179728191824967414835692503453,55389327459166351026610978572295224214873604930659172848698040841656361361570579779420614,7220352025421737298061670393933798413925631696306579298843634425404578383216693750250],
    [31485188106226783953434631248815671078587041394784877563755311357824709168788,14996084986416097205679152702646388433115981873831359353587136375928322855152441,3130832101096604857957377051627667836859491395028449646686748147139590881930681702,3130832212640284024140657138740575943867736688615394082614280498784205943658357282,3138224659941435554153823027523097212863015652115579823899918289116867976913513958,3138224771485114720337103114636005319871260945702527430066318615760600706176092770,23609596400124078752106764057209660093121634701985920933460455924531479971634223864760,23609597239283859774538926900576536400457497729918293232515984949493373264364238602612,5030719710378967620296747814768341191453717064938206640472412842437648862561750246,559411034335503495657314069523254503544298734613061932858590032260855998222651746699,5030748700860914887386559057618447868279835384033887525014757539133640555142642790,559414258048225746080385913722970824523683570176560520688579423392404159753602007371,37902762173172674239884129059610787092050434296810498754742208288866532769154009982200,1715450837914844336434602746966938799298432382695038698298765529037401356468006614794653,55708722750683287027005515454241499868934695338529920520341737697850661354877390102200774,1516119244465748266595312686016062484696162103874474604777796895228526778138259037500291,31485188106226783953434631248815671078587041394784877563755311430005482851988,14996084986416097205679152702643622177788755763493314466733509286006703381949241,3130831662062298366742692345791703406896576885334686663811944031300338786024070502,3130831773605977532925972432904585155569894398647350725485773391686880209170702882,3138224659941435554153823027523097212863015652115579823899918289116940157687197158,3138224771485114720337103114635978961536333165428247055812615624502563157981891170,23609593097197057327443646929669757023837715990217996808420832539036846213553383365560,23609593936356838349875809773036632186637260234315357247824218250100038670193011261812,5030719710378967620296747814768341191453717064938206640472412842437721043335433446,559411034335503495657314069523254310740022764043442824413542071706817056857896905099,5030748261826608396171874351782483438316920874339363684848995514743332571802303590,559414209228048078301214570380298221586244552333496707389627627028184861882775306571,37902762173172674239884129059610789953391231256398028403872566573613284805244396823800,1715450837914844336434602746966938810772866762039976363741912574724441818625132944753053,55708717896135059860214009699838686658237154668368778519116332382670559981286295192207814,1516119112348667409608787935632693914093032103874474751548413888536594101454505756250291,31485188106226783953434631248815671078587041394784877563760041797008811363988,14996084986416097205679152702646388433115981873831359353587138741147914906250041,3130832101096604857957377051627667836859491395028449646686748140043932105777388902,3130832212640284024140657138740575943867736688615394082614280491688547167505064482,3138112267158973799426106464074835450152263489369819019425297344109804030471990758,3138112378702652965609386551187743557160508782956766625591697670753536759734569570,23608750850806594032568307403175087940548790508583221747531335709055435980761707666360,23608751689966375055000470246541964247884653536515594046586864734017329273491722404212,5030719710378967620296747814768341191453717064938206640472412847168088046663945446,559411034335503495657314069523254503544298734613061932858590032263221217814702844299,5030748700860914887386559057618447868279835384033887525014757534403201371040447590,559414258048225746080385913722970824523683570176560520688579423387673720569499812171,37901916623855189520345672520029846817861091289373013139345667195484302978076497995000,1715412568982188798894857859722761367416656391163361166017616920909655673335558161367453,55707479986337132326052076427927544838972110234199634218821848247177589659869983166955974,1516085422493048876910955239059483338263650103874480475602476627551820783204177006250291,31485188106226783953434631248815671078587041394784877563760041869189585047188,14996084986416097205679152702643622177788755763493314466733511651226295433046841,3130831662062298366742692566901442648753607955876394270754034825297654492425657702,3130831773605977532925972654014324397426925469189058332427864185684195915572290082,3138112267158973799426106464074835450152263489369819019425297344109876211245673958,3138112378702652965609386551187717198825581002682486251337994679495499211540367970,23608747547879572607905190332862000810456622389797904788186647363560802222680867167160,23608748387039353630337353176228875973256166633895265227590033074623994679320495063412,5030719710378967620296747814768341191453717064938206640472412847168160227437628646,559411034335503495657314069523254310740022764043442824413542071709182276449948002699,5030748261826608396171874572892222680173951944881071291791086311105867870254988390,559414209228048078301214574530094159242301854752248069084421986112699996572337111371,37901916623855189520345672520029849679201888248960542788476025480231055014166884836600,1715412568982188798894857859722761378891090770508298831460763966596696135492684491325853,55707475131788905159260570678901241454613192659998578427369976714680753530811995190723014,1516085290375968019924430555213906611652072103874480622373093620859888106520423725000291,31485188106226784243259785463516755884291617138657005436162229107979878141588,14996084986416097297609923930140608112957718199046279136227968082885286682045241,3130832101096604861666982906591979488248680860558960203548143009084717674812448102,3130832212640284031559868848669199246646115619676415196337225229705644190154203682,3138224659941435546734611317594473910084636721054558710176508537101875748220726758,3138224771485114716627497259671693668482071480172016873204303725690735270365071970,23609596400124078740661400869371309974525113268846933925460455614517417602312759237560,23609597239283859768816245306657361341159237013348799728515984484472279710382041661812,5001947158067771465830851769937086959275941220179850144851395673203897700284681446,556211555171771797938334949874971262120070553249233847985352657794129725919338031499,5001976148549718732920663012787193636102059539275531029393740369899889392865573990,556214778884494048361406794074687583099455388812732435815342048925677887450288292171,37686301547890806997049248441295818006242313650580942287108660708395154743350174999800,1705653991154791300928969327967068493926002460074404010808533888054671916884872695972253,55390575078060732892044122533945736000089418992806968987264730477958620454319299803218374,1507460819454407509691821699744515934178402103874709437764986422954199500001052006250291,31485188106226784243259785463516755884291617138657005436162229180160651824788,14996084986416097297609923930137841857630492088708234249374340992963667208842041,3130831662062298370452298200756015058285766350865197220673338893245465578905836902,3130831773605977540345184142833208458348273329708371839208718122608318455666549282,3138224659941435546734611317594473910084636721054558710176508537101947928994409958,3138224771485114716627497259671667310147143699897736498950600734432697722170870370,23609593097197057315998283741831406905241194557079009800420832229022783844231918738360,23609593936356838344153128179117457127338999517745863743824217785078945116210814321012,5001947158067771465830851769937086959275941220179850144851395673203969881058364646,556211555171771797938334949874971069315794582679614739540304697240090784554583189899,5001975709515412241705978306951229206139145029581007189227978345509581409525234790,556214730064316380582235450732014980162016370969668622516390252561458589579461591371,37686301547890806997049248441295820867583110610168471936239018993141906779440561841400,1705653991154791300928969327967068505400436839419341676251680933741712379041999025930653,55390570223512505725252616779542922789391878322645826986039325162778519080728204893225414,1507460687337326652705296949361147363575272103874709584535603416262266823317298725000291,31485188106226784243259785463516755884291617138657005436166959547163980336788,14996084986416097297609923930140608112957718199046279136227970448104878733142841,3130832101096604861666982906591979488248680860558960203548143001989058898659155302,3130832212640284031559868848669199246646115619676415196337225222609985414000910882,3138112267158973795716500609110523798763074023839308462563437461071123255393283558,3138112378702652965609386551187743557160508782956766625591232649659982777537628770,23608750850806594026845625809255912881250529792013728243531335399041373611440243039160,23608751689966375055000470246541964247884653536515594046586864268996235719509525463412,5001947158067771465830851769937086959275941220179850144851395677934336884386876646,556211555171771797938334949874971262120070553249233847985352657796494945511389129099,5001976148549718732920663012787193636102059539275531029393740365169450208763378790,556214778884494048361406794074687583099455388812732435815342048920947448266186096971,37685455998573322283233473495634052791351231359712950175712119615012924952272663012600,1705615722222135763521036230739937356162378182496102389761019358778392410469499493745053,55389332313714578193402484321321527599232522505261318517536286847947748806839377324933574,1507426997481708121123783158717621357825122103874715308589666155277493505066969975000291,31485188106226784243259785463516755884291617138657005436166959619344754019988,14996084986416097297609923930137841857630492088708234249374343358183259259939641,3130831662062298370452298421865754300142797421406904827615429687242781285307424102,3130831773605977540345184363942947700205304400250079446150808916605634162068136482,3138112267158973795716500609110523798763074023839308462563437461071195436166966758,3138112378702652965609386551187717198825581002682486251337529658401945229343427170,23608747547879572602182508738942825751158361673228411284186647053546739853359402539960,23608748387039353630337353176228875973256166633895265227590032609602901125338298122612,5001947158067771465830851769937086959275941220179850144851395677934409065160559846,556211555171771797938334949874971069315794582679614739540304697242456004146634287499,5001975709515412241705978528060968447996176100122714796170069141872116707977919590,556214730064316380582235454881810917818073673388419984211184611645973724269023396171,37685455998573322283233473495634055652692028319300479824842477899759676988363049854200,1705615722222135763521036230739937367636812561841040055204166404465432872626625823703453,55389327459166351026610978572295224214873604931060262726084415315450912677781389348700614,7220352024624331423027928499269082254442582320478223748077643214467078383216693750250],
    [31485188106226783953434631248815671078587041394784835401237185629803932369556,14996084986416097205679152702646388433115981873831359311424618250200302078353209,3130832101096635721879901692592495457587343477158454094764951661880392511872763238,3130832212640314888063181779705403564595588770745398530734646531650735594377238050,944375131966017127420404373199439521068535041879468347837947601754171220246087365699571,944375165532472098244629852391466883436469153220121713385532445328110820215981448458541,944383855971852111955378125940428620870307864283382019002997800080026347390045665819321,944383889538307082779603605132455983238241975624031544664468197673351727045157378179041,5030719710378967609165170800167721634117098926706820164370900191504906470993279398,559411034335503494942663386001398104315789025703431551165652967671129842537330300491,37847146744244672306955908075411287302240910418075087221774796098694315525991963874932,1513885903069733042824298206696393282473057975624344655329340815270326580530264800054041,1516110486860464601167824836891915740243778454684875595369894409536287509056718817295071,168589980046796346139205689842428204145464556321698646781982833755186638354677003003179082,11406013233298233788539675305737379980856512343748207447888841133800320527737838942115679123,89133958356873785376746014996777079826445735420461050053028155793110710001292628573062854036,31485188106226783953434631248815671078587041394784835401237185701984706052756,14996084986416097205679152702643622177788755763493314424570991160278682605150009,3130831662062329230665216986756531027624428967464691111890147546041140415966152038,3130831773606008396848497073869412776297746480777355173606139424553409859889583650,944375131966017127420404373199439521068535041879468347837947601754171223323893303199571,944375165532472098244629852391458951513575153220121713385532445328110817138175510958541,944383723854771254968853375557067982190071864283387889827677532402719223100504572069321,944383757421226225793078854749087412635111975624037415489147929996044599677810346929041,5030719710378967609165170800167761171619490597118240725751454678391944748091160998,559411034335503494942663386001398297120064996273050659610700928225168675630924617291,37847143441317650882292790947871384232956991706307163096735172713199681767911123375732,1513885770952652185837773456313024711869927975624350526154020547593019453162917768804041,1516110486860464601167824836891927638128119454684875595369894409536287510595621786045071,168589980046796346139205689842428262165390884074889343021454269302061638351599197065679082,11406012239359787743617800288342360771164633414013977406531705500793628595062694091803179123,89133950589596621909879601824487510837625285867717433780905677863667379788105308026032699796,31485188106226783953434631248815671078587041394784835401244281288580085662356,14996084986416097205679152702646388433115981873831359311424622980639486180548409,3130832101096635721879901250373016973873281336075038880880770057329223954711905638,3130832212640314888063181337485925080881526629661983316850464924734347445165282850,4523255387184596160407114172801759911292483526474686300181145152571849884759240699530,4523255547963183073014081546959590153309175233570031852076596636667699854653323458500,944350033999152722271020678983849474437795864283616851990187092988342325112213634569321,944350067565607693095246158175876836805729975624266377651657490581667704767325346929041,5030719710378967609165170800167721634117098926706820164370900196235345655095474598,559411034335503494942663386001398104315789025703431551165652967673495062129381398091,37847146744244672306955907960957655423857409232109872890384926018691950306399912777332,1513885903069733042824298073620809594489953975624344655329340815269124312585928862554041,1516076664887765211483467523010920281794370454684881466194574141860783782066972723545071,168586219077113918848249403429644758478049594361423920912452021849327540877687256909429082,11405758785056046286800173333104986569495831286771889094384665813532643821742904860084429123,89131969933919937792274149452363342695711527731556385547344456730716325964565323863135778196,31485188106226783953434631248815671078587041394784835401244281360760859345556,14996084986416097205679152702643622177788755763493314424570995890717866707345209,3130831662062329230665216765646791785767397896922983504948056742582946341360174438,3130831773606008396848496852759673534440715410235647566664048618729996193232508450,4523255387184596160407114172801759911292483526474686300181145152571852962565178199530,4523255547963183073014081546958757713626593127695016593287534136667696776847385958500,944349901882071865284495995138280679749111864283622722814866825311035200822672540819321,944349935448526836108721474330300110194151975624272248476337222904360577399978315679041,5030719710378967609165170800167761171619490597118240725751454683122383932193356198,559411034335503494942663386001398297120064996273050659610700928227533895222975714891,37847143441317650882292790890644568293765241113324555931040237673197316548319072278132,1513885770952652185837773389775232867878375975624350526154020547591817185218581831304041,1516076664887765211483467523010932179678711454684881466194574141860783783605875692295071,168586219077113918848249403429644816497975922114614617151923457396202540874609450971929082,11405757791117600241878298332931035865933038374646301631152530180525951889067760009771929123,89131962166642774325407740191887959616657295999211920202864880142362578491278240927113623956,31485188106226784243259785463516755884291617138656963273644103379959101342356,14996084986416097297609923930140608112957718199046279094065449957157265905246009,3130832101096635725589507547556807108976532942688964651626346523825519304754529638,3130832212640314895482393489634026867373967701806419644457591262572173840873084450,944375131966017125187766561340070380910071041879468347837946897300297585907708459449571,944375165532472097128310946461782313357237153220121713385531506056279307764809573458541,944383855971852109722740314081059480711843864283382019002997095626152713051666759569321,944383889538307081663284699202771413159009975624031544664467258401520214593985503179041,5001947158067771465828092320229402356106891478539995339334377622168905008826136998,556211555171771797938224698093969633520491304480587066004769711473470399396260271691,37630686118962805081289072238853843394327571921554011266141248673229968684848861206132,1505227478058392289269763938213900442192993975624579488316530812631915058618643706304041,1507452061849123844264333850620369189726018454685110428357083937261960230919511786045071,167627171808066047995736603742367338575071970767701120976375395902541217326539795971929082,11340874483296494276337726824777398300940130507810707682721828323328046200459701735084429123,88624922080671343000470527645430538107315557196708060959673384259814880838588206330772616596,31485188106226784243259785463516755884291617138656963273644103452139875025556,14996084986416097297609923930137841857630492088708234207211822867235646432042809,3130831662062329234374822841720842679013618432995201668751542407986267208847918438,3130831773606008404267708783798036079076125411838376287329084155474848106385430050,944375131966017125187766561340070380910071041879468347837946897300297588985514396949571,944375165532472097128310946461774381434343153220121713385531506056279304687003635958541,944383723854771252736215563697698842031607864283387889827676827948845588762125665819321,944383757421226224676759948819402842555879975624037415489146990724213087226638471929041,5001947158067771465828092320229441893609283148951415900714932109055943285924018598,556211555171771797938224698093969826324767275050206174449817672027509232489854588491,37630682816035783656625955111313940325043653209786087141101625287735334926768020706932,7209816651475401348620609482531712284833240708261563226560581575701681251296675054000,1507452061849123844264333850620381087610359454685110428357083937261960232458414754795071,167627171808066047995736603742367396594998298520891817215846831449416217323461990034429082,11340873489358048231415851807382379091248251578076477641364692690321354267784556884771929123,88624914313394179533604114473140969118495107643964444687550906330371550625400885783742462356,31485188106226784243259785463516755884291617138656963273651199038735254635156,14996084986416097297609923930140608112957718199046279094065454687596450007441209,3130832101096635725589507105337328625262470801605549437742164919274350747593672038,3130832212640314895482393047414548383659905560723004430573409655655785691661129250,4523255387184596146574909085485850193582017134792061483285909448698215546380334449530,4523255547963183073014081546959590153309175233570031852075657364836187403481448458500,944350033999152721154701773054164904358563864283616851990186388534468690773834728319321,944350067565607693095246158175876836805729975624266377651656551309836192316153471929041,5001947158067771465828092320229402356106891478539995339334377626899344192928332198,556211555171771797938224698093969633520491304480587066004769711475835618988311369291,37630686118962805081289072124400211515944070735588796934751378593227603465256810108532,1505227478058392289269763805138316754209889975624579488316530812630712790674307768804041,1507418239876424455696295442669058301355842454685116299181763669586456503929765692295071,167623410838383620758536364750095452459909569791622908998064676770119619849550049878179082,11340620035054306776320331702757913491340313708646889329217653003060369494464767653053179123,88622933657717495481628013649889105322457235269133061780655834802397674906712106814573540756,31485188106226784243259785463516755884291617138656963273651199110916028318356,14996084986416097297609923930137841857630492088708234207211827597674830534238009,3130831662062329234374822620611103437156587362453494061809451604528073134241940838,3130831773606008404267708562688296837219094341296668680386993349651434439728354850,4523255387184596146574909085485850193582017134792061483285909448698218624186271949530,4523255547963183073014081546958757713626593127695016593286594864836184325675510958500,944349901882071864168177089208596109669879864283622722814866120857161566484293634569321,944349935448526836108721474330300110194151975624272248476336283632529064948806440679041,5001947158067771465828092320229441893609283148951415900714932113786382470026213798,556211555171771797938224698093969826324767275050206174449817672029874452081905686091,37630682816035783656625955054087124385851902616803479975406690247732969707175969609332,7209816651475401348620607083107154990329975511342122003416050324499413306960737554000,1507418239876424455696295442669070199240183454685116299181763669586456505468668661045071,167623410838383620758536364750095510479835897544813605237536112316994619846472243940679082,11340619041115860731398456702583962787777520796521301865985517370053677561789622802740679123,424490724613954680567848011900360226737066981860010581246171516159913774722717533591386475],
    [31485188106226398188109544389437207695041203281422882728183169067197377848180,14996084986410576807893851866773521096579192572945265631737828577716395732671241,3130832101068928505345233844756076462797892266727406786037902871718631757312448950,348145424190781809148090724512956590910914566093998224934534781963999252580881879371,3138224659941389258096148074074107558151023783673813424194623986257491228671172518,3138224771484095969652550243009427991594126761734976475021997674046442869288816930,23609596400123789756397275429380537730446521823309915253253516903792892303133578711412,944383889554648331295218674739655263177821474245137693657491860749120674646475888844041,1513877145497745013810025581011986328023311638593266724566282793109071714653642950185371,1513877179063907347214647607212201922643427467532356468889346781762910021441163991280441,1513885869495246803945308397166384475714210651618673759062593656238175435891022400873971,168342604811178095220205034416972971119320612382682993421639556731159395980035880185719082,1516110486760577695277966204300121890844943645306370891180640438555643282982500212281321,1516110520326740028682588230500337485465059474245458632084782703763684749025147685719041,11406013231544814150859621594799879980856512292119705548349639875351436636632187086798219123,89133958357852524938674803606807117871884187156875044026271935734846302554700135722670545636,31485188106226398188109544389539942137768412554564504128753186941136750289780,14996084986410576807893851866773521096579192572945265631737828577608124572146441,3130831662034622014130549138920112032834977757033643803163098755879379661405837750,348145375370604141368919381170283987973475548250935172492873943508330974507102064971,3138224659941389258096148074074120737318487673810953611321475481886528047961694118,3138224771484095969652550243009427991594126761734976475021997674046370688515133730,23609593097196768331734158301840634661162603111541991128213893518298258545052738212212,944383757437567474308693924356286692574691474245143564482171593071813547279128857594041,1513877145497745013810025581011990293984758638593266724566282793109071716192545918935371,1513877179063907347214647607212201922643427467532356468889346781762910016824455085030441,1513885737378165946958783646783023837033974651618679629887273388560868311601481307123971,168342590119890273238812344545530884833229175528058245474548320020610995102668533154469082,1516110486760577695277966204300125856806390645306370891180640438555643284521403181031321,1516110520326740028682588230500337485465059474245458632084782703763684745947341748219041,11406012237606368105937746577404860771164633362385475506992504242344744703957042236485719123,89133950590575361471808390434517548883063737604131427754149457805402972341512815175640391396,31485188106226398188109716943850963399371720318993222539259175189810805252980,14996084986410576807893859840229259420783244008696154969888421779529019479333641,3130832101068928505345233402536597979083830125643991572153721262437024016049396150,348145424190781809148090716213364715598799961256495501544946063778412446057400586571,3138112267158927503368431068406367311726209479844637405835821439064478317119889318,3138112378701634214924833237341687745169312457905800456663195126853429957737533730,23608750850806305036858818775345965577873677629907216067324396688316848312261062513012,944350067581948941610861227783076116745309474245372526644681153657436652368643857594041,1513877145497745013810025647549778172014863638593266724566282793107869446709307012685371,1513877179063907347214647673749993766634979467532356468889346781762308887468996022530441,1513885869495246803945308264090800787731106651618673759062593656236372033974518494623971,168342604811178095220205031919405390047974455621866717348183746184282592578119376279469082,1516076664787878305593608757343542744412431645306376762005320170880139555992754118531321,1516076698354040638998230783543758339032547474245464502909462436088181022035401591969041,11405758783302626649120119622167486569495831235143387194845464555083759930637253004766969123,89131969934898677354202938062393380741149979467970379520588236672451918517972831012743469796,31485188106226398188109716943953697842098929592134843939829193063750177694580,14996084986410576807893859840229259420783244008696154969888421779420748318808841,3130831662034622014130548917810372790977946686491936196221007947690746402697664950,348145375370604141368919377020488050317418245832183810798079584411989741857284772171,3138112267158927503368431068406380490893673369981777592962672934693515136410410918,3138112378701634214924833237341687745169312457905800456663195126853357776963850530,23608747547879283612195701705032878447781509511121899107979708342822214554180222013812,4523296701919251141307241625440267385955166512356720928986130120754525001296826344000,1513877145497745013810025647549782137976310638593266724566282793107869448248209981435371,1513877179063907347214647673749993766634979467532356468889346781762308882852287116280441,1513885737378165946958783580245231993042422651618679629887273388559064909684977400873971,168342590119890273238812343296747094297556097147650107437820414747171691700752029248219082,1516076664787878305593608757343546710373878645306376762005320170880139557531657087281321,1516076698354040638998230783543758339032547474245464502909462436088181018957595654469041,11405757789364180604198244621993535865933038323017799731613328922077067997962108154454469123,89131962167621513887336528801917997662095747735625914176108660084098171044685748076721315556,31485188106226398188109544389437207695041203281422882883190200251858110161780,14996084986410576807893851866773521096579192572945265631892835608901056464984841,3130832101068928497926022134827453160019513335666385672314958140797193510816602550,348145424190781808612185400707315512939216720988260525150269232013956926874382192971,3138224659941389250676936364145484255372644852612792310471369241273683660710698918,3138224771484095962233338533080804688815747830673955361298587922031450640596029730,23609596400123789744951912241542187611850000390170928245253516593778829933812114084212,944383889554648329062580862880286123019357474245137693657491156295247040308096982594041,7209775336820453066039212818096837011790159936829616273107565418327314629228887685330,7209775497597412619717422378839323424493662407848391610614232737779749529542897530400,1505227444483906047041817410894837925196450651618908592049783653599763913979401307123971,167379796572447797022979900896400545996675465844488953724812026809530348586237052060719082,1507452061749236938374475218028575340327183645306605724167829966281316004845293181031321,1507452095315399271779097244228790934947299474245693465071972231489357470887940654469041,11340874481543074638657673113839898300940130456182205783182627064879162309354049879766969123,88624922081650082562399316255460576152754008933122054932917164201550473391995713480380308196,31485188106226398188109544389539942137768412554564504283760218125797482603380,14996084986410576807893851866773521096579192572945265631892835608792785304460041,3130831662034622006711337428991488730056598825972622689440154024957941414909991350,348145375370604140833014057364642910001777703145197472708608393558288648800602378571,3138224659941389250676936364145497434540108742749932497598220736902720480001220518,3138224771484095962233338533080804688815747830673955361298587922031378459822346530,23609593097196768320288795114002284542566081678403004120213893208284196175731273585012,944383757437567472076056112496917552416227474245143564482170888617939912940749951344041,7209775336820453066039212818097253231631450989767123902502096668327316168131856435330,7209775497597412619717422378839323424493662407848391610614232737779744912833991280400,1505227312366825190055292660511477286516214651618914462874463385922456789689860213373971,167379781881159975041587211024958459710584028989864205777720790098981947708869705029469082,1507452061749236938374475218028579306288630645306605724167829966281316006384196149781321,1507452095315399271779097244228790934947299474245693465071972231489357467810134716969041,11340873487604628593735798096444879091248251526447975741825491431872470376678905029454469123,88624914314372919095532903083171007163933559380378438660794686272107143178808392933350153956,31485188106226398188109716943850963399371720318993222694266206374471537566580,14996084986410576807893859840229259420783244008696154970043428810713680211647241,3130832101068928497926021692607974676305451194582970458430776531515585769553549750,348145424190781808612185392407723637627102116150757801760680513828370120350900900171,3138112267158927499658825213442055660337020014314126848974116563056982202773495718,3138112378701634211215227382377376093780122992375289899801335243814749182658826530,23608750850806305031136137181426790518575416913337722563324396378302785942939597885812,944350067581948940494542321853391546666077474245372526644680449203563018030264951344041,7209775336820453066039215217521394306293425133749057496252096667125046684892950185330,7209775497597412619717424778263880718996927604767832833758763987178615557374928780400,1505227444483906047041817277819254237213346651618908592049783653597960512062897400873971,167379796572447797022979898398832964925329309083672677651356216262653545184320548154469082,1507418239776537549806436677001680763973903645306611594992509698605812277855547087281321,1507418273342699883211058703201896358594019474245699335896651963813853743898194560719041,11340620033300887138640277991820413491340313657018387429678451744611485603359115797735719123,88622933658696235043556802259919143367895687005547055753899614744133267460119613964181232356,31485188106226398188109716943953697842098929592134844094836224248410910008180,14996084986410576807893859840229259420783244008696154970043428810605409051122441,3130831662034622006711337207881749488199567755430915082498063216769308156201818550,348145375370604140833014053214846972345720400726446111013814034461947416150785085771,3138112267158927499658825213442068839504483904451267036100968058686019022064017318,3138112378701634211215227382377376093780122992375289899801335243814677001885143330,23608747547879283606473020111113703388483248794552405603979708032808152184858757386612,4523296701919251127475036538124357668244700120674096112090894416880890662917920094000,7209775336820453066039215217521810526134716186686565125646627917125048223795918935330,7209775497597412619717424778263880718996927604767832833758763987178610940666022530400,1505227312366825190055292593973685442524662651618914462874463385920653387773356307123971,167379781881159975041587209776174669174910950609456067740992884825542644306953201123219082,1507418239776537549806436677001684729935350645306611594992509698605812279394450056031321,1507418273342699883211058703201896358594019474245699335896651963813853740820388623219041,11340619039362441093718402991646462787777520744892799966446316111604793670683970947423219123,424490724618642698500872428826381003039056317166850008155200575512032709052608837823078075],
    [31485188106226783953434463350837603321234094555566275447614955734104333546612,14996084986410689378060906298475039867353871536684496834531776751990218713918473,3130832101070888835486637796133436759313985520995223737121096374449281156378176182,348145424191067797527155483500985075954269190548877085992978941293255196637976437323,3138224659941435554153822809813385280135371444164970010652293050905609021615509958,3138224771484142265710224978748705713578474422226145742476688243226924246228707890,3138253650397666798772895014878972812143628097178034798792286176871093902383999158,348970693085425309530254261279388169500839043523006965600487949183495455110002442571,5030719710378967620296747597058629258726072856987596826674204408536798610007741382,5030719821921674331853149765993949692169175835048772559133507832799161173434846002,37847146740707011085306374790522821553485172670772486554142173203374866351573474937352,1712933724843346257577379755029329596131172066683333547955937692043674587121604871127453,37902762175669846887130598376778608963584441313472352859810245275623935050007477403640,37902763014823905222246149006364647469583363934769644254729579115088367201112749834612,55708722750683287027005515454241499868934695338123259950213885800808963492608097066680774,1516119244590606898957636140542388153928808555056005557231410176478526778138259037500291,31485188106226783953434463350940337763961303828707896848184973608043705988212,14996084986410689378060906298475039867353871536684496834531776751881947553393673,3130831662036582344271953090297472329351071011301460754246292258610029060471564982,348145375370890129747984140158312473016830172705814033551318102837586918564196622923,3138224659941435554153822809813398459302835334302110197779144546534645840906031558,3138224771484142265710224978748705713578474422226145742476688243226852065455024690,3138253211363360307558210309043008382180713587483510958626524152480785919043659958,348970644265247641751082917936715566563400025679943152301536152819276157239175741771,5030719710378967620296747597058642437893536747124737013801055904165835429298262982,5030719821921674331853149765993949692169175835048772559133507832799088992661162802,37847143437779989660643257662982918484201253959004562429102549817880232593492634438152,1712933575355328071884384306506231055573803677792079800090264718202026999577730414346653,37902762175669846887130598376778609535852600705389858789636316932573285486097864245240,37902763014823905222246149006364647469583363934769644254729579115088367165022362993012,55708717896135059860214009699838686658237154667962117948988480485628862119017002156687814,1516119112473526041971111390159019583325678555056005704002027169786594101454505756250291,31485188106226783953434635905251359025564611593136615258690961856717760951412,14996084986410689378060914271930778191557922972435386172682369953802842460580873,3130832101070888835486637353913958275599923379911808523236914765167673415115123382,348145424191067797527155475201393200642154585711374362603390223107668390114495144523,3138112267158973799426106467474862759281650351960916813119762902261080373626671558,3138112378701680510982508636410183192724753330022092544944158096947615190290967090,3138141257615205044045178009211232565718813793348858780433483624947641806730520758,348958195119942357881523369499246516118186859516878499158466866064491619778334884171,5030719710378967620296747818168368500583103927529304433616295204899333908460426182,5030719821921674331853149987103688934026206905590480166075598631526916063938628402,37847146740707011085306374676069189675101671484807272222752303123370135912389372742152,1712933724843346257577379753799506139299016891193760863039972757204939486080549818532253,37901916626352362167592141608290404932628095934104438581633964022241705258929965416440,37901917465506420502707692237876443438627018555401729976553297861706137410035237847412,55707479986337132326052076427927544838972110233792973648693996350135891797600690131435974,1516085422617907509273278693585809007496296555056011428056089908801820783204177006250291,31485188106226783953434635905354093468291820866278236659260979730657133393012,14996084986410689378060914271930778191557922972435386172682369953694571300056073,3130831662036582344271952869187733087494039940759753147304201450421395801763392182,348145375370890129747984136008516535360772870287062671856523743741245685914379330123,3138112267158973799426106467474875938449114242098057000246614397890117192917193158,3138112378701680510982508636410183192724753330022092544944158096947543009517283890,3138140818580898552830493524485007377612930354196042547209812401650308305945061558,348958146299764690102352030306369850836805144092566047554309428789517895781172183371,5030719710378967620296747818168381679750567817666444620743146700528370727750947782,5030719821921674331853149987103688934026206905590480166075598631526843883164945202,37847143437779989660643257605756102545009503366021955263407614777875502154308532242952,1712933575355328071884384305891319327157726090047293457632282250782657083837610836951453,37901916626352362167592141608290405504896255326021944511460035679191055695020352258040,37901917465506420502707692237876443438627018555401729976553297861706137373944851005812,55707475131788905159260570678901241454613192659591917857242124817639055668542702155203014,1516085290500826652286754009740232280884718555056011574826706902109888106520423725000291,31485188106226784243259617565538688126938670299438403475028904668920234833012,14996084986410689424026291912222149707274739699291956725852192605468700627364873,3130832101070888846615455361026371713481553917586755407705590974347030856488102582,348145424191067798241695915241839846583199650689860685705333059562322025800220123723,3138224659941435546734611099884761977356992513103948896929038305921801453655036358,3138224771484142258291013268820082410800095491165124628753278491211932017535920690,3138253650397666798772895014878972812143628097178034798791976162808724580919371958,348970693085425309708889369214601862158071658558252865528576052481426404583549501771,5001947158067771465830851552227375026548297012229240331053032232271862786998358982,5001947269610478177387253721162695459991399990290416063512490663565410011157777202,37630686115425143831026130984369502349080530591403943078508625777910519510430372268552,1703136878083293221676310965978320408404287002202571126764803814816560679756566663332253,37686301550387979644295717758463639877776320667242796392176697695152557024203642421240,37686302389542037979411268388049678383775243288540087787096031534616989175308914852212,55390575078060732892044122533945736000089418992400308417136878580916922592050006767698374,1507460819579266142054145154270841603411048555056240390218599704204199500001052006250291,31485188106226784243259617565641422569665879572580024875598922542859607274612,14996084986410689424026291912222149707274739699291956725852192605360429466840073,3130831662036582355400770655190407283518639407892992424830786858507778760581491382,348145375370890130462524571899167243645760632846797633263672221106653747726440309323,3138224659941435546734611099884775156524456403241089084055889801550838272945557958,3138224771484142258291013268820082410800095491165124628753278491211859836762237490,3138253211363360307558210309043008382180713587483510958626214138418416597579032758,348970644265247641929718025871929259220632640715189052229624256117207106712722800971,5001947158067771465830851552227388205715760902366380518179883727900899606288880582,5001947269610478177387253721162695459991399990290416063512490663565337830384094002,37630682812498122406363013856829599279796611879636018953469002392415885752349531769352,1703136728595275035983315517455221867846918613311317378899130840974913092212692206551453,37686301550387979644295717758463640450044480059160302322002769352101907460294029262840,37686302389542037979411268388049678383775243288540087787096031534616989139218528010612,55390570223512505725252616779542922789391878322239166415911473265736821218458911857705414,1507460687462185285067620403887473032807918555056240536989216697512266823317298725000291,31485188106226784243259790119952443831269187337008743286104910791533662237812,14996084986410689424026299885677888031478791135042846064002785807281324374027273,3130832101070888846615454918806893229767491776503340193821409365065423115225049782,348145424191067798241695906942247971271085045852357962315744341376735219276738830923,3138112267158973795716500612510551107892460886430406256258058026253584259280277958,3138112378701680507272902781445871541335563864491581988082298213908934415212259890,3138141257615205047754783864175544217108003258879369337294723479861583938879973558,348958195119942358238793585369673901432652089587370299014643537681447072707625943371,5001947158067771465830851773337114268405328082770947937995123028634398085451043782,5001947269610478177387253942272434701848431060832123670454581462293164901661559602,37630686115425143831026130869915870470697029405438728747118755697905789071246270073352,1703136878083293221676310964748496951572131826712998441848838879977825578715511610737053,37685456001070494930479942583894610906118236004444375618000416441770327233126130434040,37685456840224553265595493213480649412117158625741667012919750281234759384231402865012,55389332313714578193402484321321527599232522504854657947408434950906050944570084289413574,1507426997606566753486106613243947027057768555056246261043279436527493505066969975000291,31485188106226784243259790120055178273996396610150364686674928665473034679412,14996084986410689424026299885677888031478791135042846064002785807173053213502473,3130831662036582355400770434080668041661608337351284817888696050319145501873318582,348145375370890130462524567749371305989703330428046271568877862010312515076623016523,3138112267158973795716500612510564287059924776567546443384909521882621078570799558,3138112378701680507272902781445871541335563864491581988082298213908862234438576690,3138140818580898556540099379449319029002119819726553104071052256564250438094514358,348958146299764690459622246176797236151270374163057847410486100406473348710463242571,5001947158067771465830851773337127447572791972908088125121974524263434904741565382,5001947269610478177387253942272434701848431060832123670454581462293092720887876402,37630682812498122406363013799602783340604861286653411787774067352411155313165429574152,1703136728595275035983315516840310139430841025566531036441148373555543176472572629156253,37685456001070494930479942583894611478386395396361881547826488098719677669216517275640,37685456840224553265595493213480649412117158625741667012919750281234759348141016023412,55389327459166351026610978572295224214873604930653602155956563418409214815512096313180614,7220352025222385829303234920267619374055459652029388136734259425404578383216693750250],
    [31485188106226398188109544389437207695041203281422882572532788912112328488628,14996084986410576853878772450400442972339647570103044420248664573128795201711689,942150514725653316422656225953831988933282638592640503263289203266186851944893027469871,942150548291815650943873955314047798529117473142673088158703160039116286700347037314941,3138224659941389258096147410580413812980190920289931841471740633805796645054230130,944375165565470452217282163952993183828682473142986198808289862322348847407143834189941,944383855988485997890596649579096818017639816918037007716707683254082162071523831064941,55521143604619201661510395250310303715996688447034196708801150062721993912458694123770686560,1513877145497745013810025581011986328023311638593266724566282557900375792755853261844871,1513877179063907348331243310372202137619146473143299309465518421554214099543374302939941,89002656324881537205463361075772194558064940401274385883037811803398409902837441376340255314,89002658298265179010029020806799922475246011941017370443611320001466803888051049812608232544,1516110486760577695277966004637251157107668816918357946140176619387737364418128596689941,89133445467002408271721900655097246120865323510054742554183178443322568805772784457159571552,89133956384468883199754768633742456079042253089174520246346426447616264140578102737214987104,1698144997677294102278051739817016092471379096854447626543174298212294004373443832129953433217741,31485188106226398188109544389539942137768412554564503973102806822142087771828,14996084986410576853878772450399059844676034514934021976821851028131895078268489,4512761168631286199422380165478359185891388395203982433492412189526701850504902469830,4512761329408245766938673404700646739379164732319269250369381657768631989250006064900,3138224659941389258096147410580426992147654810427072028598592129434833464344751730,944375165565470452217282163952989217867235473142986198808289862322348844329337896689941,944383723871405140904071899195736179337403816918042878541387415576775037781982737314941,55521135837342038194643982078020734727176238894290916958755269402921577022882270861598388320,1513877145497745013810025581011990293984758638593266724566282557900375795833659199344871,1513877179063907348331243310372198171657699473143299309465518421554214096465568365439941,89002648557604373738596947903483091893834447819487171835329068323318554647613001982670582354,89002650530988015543162607634510353486425562388274090693565439341666386998474626550435934304,1516110486760577695277966004637255123069115816918357946140176619387737365957031565439941,89133445467002408271721900655097012958570345024576709703014609853462287988580194878520488032,89133948617191719732888355461453353414811760507386969676561085697893495561709570769911916384,1698144849698194960740467125642784830585401817948085108740186237934117883666091257883165866223437,31485188106226398188109716943850963399371720318993222383608795034725755893428,14996084986410576853878780423856181296543699005853933758399257774941418948374089,942150514725653316422656092878248300950178638592640503263289203263782316056221152469871,942150548291815650943873822238464110546013473142673088158703160036711750811675162314941,3138112267158927503368431068241891292126469828085878643939210487526487589116489330,4523255548121002999901554820962212197879499896568398843742705036554593073647740439900,944350034015786608206239202622517671585127816918271840703896976162398139793691799814941,55519155181665354077038529705896566585262480758142993086181341786044142820167280808157850720,1513877145497745013810025647549778172014863638593266724566282557899173524811517324344871,1513877179063907348331243376909993981610698473143299309465518421553612965571206334189941,89002656324881537205463353252143822738532504760476084027752009121219021401684358072929198674,89002658298265179010029012983171550655713576300219068588325517319287415386897966509197175904,1516076664787878305593608757294047542649812816918363816964856351711632503456214534189941,89131457044048560687250046846126066719429769282347530831428183404197044499422496620954024032,89131967961515035615282903089328718948308045400269855740662727385221880103850798027287911264,1698107115027913867386218202559399596634924567543774364944648191333793638660449522902402360764237,31485188106226398188109716943953697842098929592134843784178812944755515176628,14996084986410576853878780423854798168880085950684911314972444229944518824930889,4512761168631286199422377766053801891388123198284541210347880937122165961833027469830,4512761329408245766938671005276089444875899535399828027224850405364096100578131064900,3138112267158927503368431068241904471293933718223018831066061983155524408407010930,4523255548121002999901554820961795978038208843630891214348173786554589995841802939900,944349901898705751219714518776948876896443816918277711528576708485091015504150706064941,265928515438770208128851780299340678851367228804165822244610823607029321220274473217552439,1513877145497745013810025647549782137976310638593266724566282557899173527889323261844871,1513877179063907348331243376909990015649251473143299309465518421553612962493400396689941,89002648557604373738596943991668905984068229999088020907686166982228748886360156290267525714,89002650530988015543162603722696167576659344567874939765922538000576581237221780858032877664,1516076664787878305593608757294051508611259816918363816964856351711632504995117502939941,89131457044048560687250046846125833557134790796869497980259614814336763682229907042314940512,89131960194237872148416493828853802193843770638881456098520287976588694264882503670992840544,1698106967048814725848633662911508396707231559437323326944470571119274618559966784079031113769933,31485188106226398188109544389437207695041203281422882882546851281433793115828,14996084986410576807913386836653333132418779407495584529083255750834974020578889,942150514725653316422656225953831988933282638592640503263289672902102608170478964969871,942150548291815649827555049384363228449885473142673088158703629675032042925932974814941,3138224659941389250676935700651790510201811989228910727748485888821989077093756530,944375165565470449984644352093624043670218473142986198808289392686433091181557896689941,944383855988485995657958837719727677859175816918037007716707213618166405845937893564941,55521143604619201530251692152565695024244916924374866055468850571824963566124853406724598880,7209775336820453066039212818096837011790159936829616273107565027589270844232168094830,7209775497597412619723300970004047287250051988137293535701207444697955744546177939900,88493620048679094960446576822170261530686533700180727443015339760999611086466859851096105554,88493622022062736699382885004325685101991719478594046676922698447738385012373073203499445344,1507452061749236938374475018365704606589908816918592779127366147113410086280921565439941,88624409190799965895446413303750704401735145286301753460828406910026739643068362214869334112,88624920108266440823479281282395914359912074865421531152991654914320434977873680494924749664,1688447039435621314622441654056717024300596880149194900626375617601709701940622964818441850505037,31485188106226398188109544389539942137768412554564504283116869191463552399028,14996084986410576807913386836651950004755166352326562085656442205838073897135689,4512761168631286199422380165478359185891388395203982433492881825442458076090839969830,4512761329408245753106468317384737021668698340636644433475320043684388214835943564900,3138224659941389250676935700651803689369275879366050914875337384451025896384278130,944375165565470449984644352093620077708771473142986198808289392686433088103751959189941,944383723871405138671434087336367039178939816918042878541386945940859281556396799814941,55521135837342038063385278980276126035424467371631586305422969912024546676548430144552300640,7209775336820453066039212818097253231631450989767123902502096277589273922038105594830,7209775497597412619723300970003631067408760935199785906306676194697952666740240439900,423871331527440989816711412196936732585451921910014244860978646657867206747242434514432553,423871340979657147277537649611358120423080983896128277809586725607266902413895469391147063,1507452061749236938374475018365708572551355816918592779127366147113410087819824534189941,88624409190799965895446413303750471239440166800823720609659838320166458825875772636230250592,88624912340989277356612868110106811695681582283633980583206314164597666399005148527621678944,1688446891456522173084857039882485762414619601242832382823387557323533581233270390571654283510733,31485188106226398188109716943850963399371720318993222693622857404047220520628,14996084986410576807913394810109071456622830843246473867233848952647597767241289,942150514725653316422656092878248300950178638592640503263289672899698072281807089969871,942150548291815649827554916308779540466781473142673088158703629672627507037261099814941,3138112267158927499658825213277579640737280362555368087077505611518991474770095730,4523255548121002986069349733646302480169033504885774026847704150638836848061802939900,944350034015786607089920296692833101505895816918271840703896506526482383568105862314941,55519155181665354011409178157024262239386594996813327759515191900124290578684645284839763040,7209775336820453066039215217521394306293425133749057496252096276387002899896230594830,7209775497597412619723303369428604581753317185056734758845738694096821772378209189900,88493620048679094960446568998541889711154098059382425587729537078820222585313776547685048914,88493622022062736699382877180697313282459283837795744821636895765558996511219989900088388704,1507418239776537549806436676952185562211284816918598649952045879437305225319007502939941,424488305151339536331394582126084687087569420638529626037502077150966943363660511655786551,88622931685312593304636767286854481575053752937846531973974105456903229045997580978725673824,1688409156786241080980952621708028046664754958516053027187852539650024522540411762649455898051533,31485188106226398188109716943953697842098929592134844094192875314076979803828,14996084986410576807913394810107688328959217788077451423807035407650697643798089,4512761168631286199422377766053801891388123198284541210348350573037922187418964969830,4512761329408245753106465917960179727165433143717203210330788791279852326164068564900,3138112267158927499658825213277592819904744252692508274204357107148028294060617330,4523255548121002986069349733645886260327742451948266397453172900638833770255865439900,944349901898705750103395612847264306817211816918277711528576238849175259278564768564941,265928515438770207315644509913169519586185261988108855087998820530585943921181824011464759,7209775336820453066039215217521810526134716186686565125646627526387005977702168094830,7209775497597412619723303369428188361912026132119227129451207444096818694572271689900,423871331527440989816711271132696980654525032121109681449862260053540742141477710303375913,423871340979657147277537508547118368492154094107223714398470339002940437808130745180090423,1507418239776537549806436676952189528172731816918598649952045879437305226857910471689941,424488305151339536331394582126060217164019252831021649803012211652333667993674328088703031,88622923918035429837770358026379564820589478176458132331831666048270043207029286622430603104,8087229759027668294709155715134879108391100230290402779236229796602369700497068061737771057188],
    [31485188106226784243489460177807975663340301925667926071437727457088061643508,14996084986410689470030747465728883618874781530996802884669013236186727921029769,3130832101096620293571202234503230803310456092124640565122860050192306105322465030,3130832212639327008838130074972091089199098449596279539447778298350128246290996850,3138224659941404690115372540203218319702617681737585179410667457473401753320428210,944375165565475096121645919679394690715569882741813487479858975228477220553299328071941,3138253650423367389108483512105060043261805526469606804494441226739006448319028850,944383889571305436752255982208615626624094293943769454669566863985652885950186826596191,5030719710378967612875696253991549553834994098166670341588346933610293014059181830,5030719821921674328142624094460409839723636455638309316590501270145830832935886450,1513885869636753251722750237230239210451619459394051888449402379449463888039459901126121,1513885903202915586243967966590455020047454293944082565330617330099053191339591123471191,5038141259705714708412977531593378793786343532510622105249054982155742320586088050,1516110520459922569869066383371870909890813295547216918975763957000843141549965420346191,1516119210899585933190690660855504039535976637719139293987254614927075093490797735971191,89133958366661180996033901097077460280832682734928062983319522129078247142063492861067088288,31485188106226784243489460177807975663340301925667926071437727565359222168308,14996084986410689470030747465726117363547555420658757997815386146301198834668169,14996221209354607088108532324109389806790030262396807302004859503648721623213789,14996221743627696423913875209010994840881529486501247812803810980590979617742409,3138224659941404690115372540203218319702617681737585179410667457473473934094111410,944375165565475096121645919679386758792675882741813487479858975228477219014396359321941,3138253211389060897893798806269095613298891016775082964328679202348698464978689650,944383757454224579765731231825247056020964293943775325494246596308345758582839795346191,5030719710378967612875696253991589091337385768578090902968901420497367381543905030,5030719821921674328142624094460423018891100345775449503717352765774795471452724850,1513885737519672394736225486846878571771383459394057759274082111772156763749918807376121,1513885771085834729257443216207086449444324293944088436155297062421746063972244092221191,5038141259705714708412977531593418331288735202922042666629609469042780597683969650,1516110520459922569869066383371874875852260295547216918975763957000843140011062451596191,1516119078782505076204165910472143400855740637719139440757871608235142418345947423471191,89133950599384017529167487924787891292012233182184446711197044199634916928876172314036934048,31485188106226784243489632732221731367670818963238265882513733579701489048308,14996084986410689470030755439184621943078832966747692222819606437999351667692169,3130832101096620293571201792283752319596393951041225351238678440910698364059412230,3130832212639327008838129632752612605485036308512864325563596689068520505027944050,3138112267158942935387656197864695798848896589533531981878137311194092697382687410,4523255548121036889092072062489177942052096853620451981597523509089216219803234321900,3138141257640905634380766506437319796836991222640430786135638674815554352665550450,944350067598606047067898535252036480191582293944004287656756156893968863672354795346191,5030719710378967612875696475101288795692025168708377948530437729972828312511866630,5030719821921674328142624315570149081580667526180016923532592068873585723439668850,1513885869636753251722750104154655522468515459394051888449402379447660486122955994876121,1513885903202915586243967833514871332064350293944082565330617330097249789423087217221191,5038028866923252953685261189254856272932622440305808050425566924960193875550363250,1516076698487223180184709136028667295432957295547222789800443689324738280588051357846191,1516085388926886543506333213898924893103464637719145164811934347250369098556715704721191,89131969943707333411562035552663723150098475046023398477635823066683863105336188151140012448,31485188106226784243489632732221731367670818963238265882513733687972649573108,14996084986410689470030755439181855687751606856409647335965979348113822581330569,14996221209354607088108524350653651482585978826645917963854256840957729672160989,14996221743627696423913867235555256516677478050750358474653208317899987666689609,3138112267158942935387656197864695798848896589533531981878137311194164878156370610,4523255548121036889092072062488345502369514747745436722808461009089214680900265571900,3138140818606599143166082021711094608731107783487614552911967451518220851880091250,4523296701999059507191650395897199160184526151137073936300391169786736305007764096150,5030719710378967612875696475101328333194416839119798509910992216859902679996589830,5030719821921674328142624315570162260748131416317157110659443564502550361956507250,1513885737519672394736225420309086727779831459394057759274082111770353361833414901126121,1513885771085834729257443149669294605452772293944088436155297062419942662055740185971191,5038028866923252953685261189254895810435014110717228611806121411847232152648244850,1516076698487223180184709136028671261394404295547222789800443689324738279049148389096191,1516085256809805686519808530053356098414780637719145311582551340558436423411865392221191,89131962176430169944695626292188340071044243313678933133156246478330115632049105215117858208,31485188106226784243489460177807975663340301925667926226444758641748793957108,14996084986410689424065361851981773778953913368389342993348597382708246007583369,3130832101096620293571202234503230803310456092124640565123015057223490766054778630,3130832212639327005128524220007779437809908984065768982586383436405001453409230450,3138224659941404682696160830274595016924238750676564065687257705458409524627641010,944375165565475093889008107820025550557105882741813487479858270774603586214920421821941,3138253650423367381689271802176436740483426595408585690771031474724014219626241650,944383889571305434519618170349246486465630293943769454669566159531779251611807920346191,5001947158067771465829011919088918624435597184469334959690429502329164759010273030,5001947269610478177386333904593467258935050076410463377831188976919575785005211250,1505227444625412497051897062818061800092323459394286721436592376811052366127838807376121,1505227478191574830456795886248593039608926293944317398317807562278599547540762998471191,5009368707394518553947081486762124561608567687752265609627882805890806497576705650,1507452095448581812965575397100324359373053295547451751962953484726515863412758389096191,1507460785888245176287199674583957489018216637719374126974444142652747815353590704721191,88624922090458738619758413745730918561702504511175073889964750595782417979359070618776850848,31485188106226784243489460177807975663340301925667926226444758750019954481908,14996084986410689424065361851979007523626687258051298106494970292822716921221769,14996221209354607088108532324109389806790030262396807302159866534833382355527389,14996221743627696377948489595263885000960661323893787921483395127112497704296009,3138224659941404682696160830274595016924238750676564065687257705458481705401324210,944375165565475093889008107820017618634211882741813487479858270774603584676017453071941,3138253211389060890474587096340472310520512085714061850605269450333706236285902450,944383757454224577533093419965877915862500293943775325494245891854472124244460889096191,5001947158067771465829011919088958161937988854880755521070983989216239126494996230,5001947269610478177386333904593480438102513966547603564958040472548540423522049650,7209816491336366494975272126623083772087737120261102173762953860307741838297713626080,7209816652113326048659360278529461607865047065691856159546620773167420173415967221150,5009368707394518553947081486762164099110959358163686171008437292777844774674587250,1507452095448581812965575397100328325334500295547451751962953484726515861873855420346191,1507460653771164319300674924200596850337980637719374273745061135960815140208740392221191,88624914323181575152892000573441349572882054958431457617842272666339087766171750071746696608,31485188106226784243489632732221731367670818963238266037520764764362221361908,14996084986410689424065369825437512103157964804140232331499190584520869754245769,3130832101096620293571201792283752319596393951041225351238833447941883024791725830,3130832212639327005128523777788300954095846842982353768702201827123393712146177650,3138112267158942931678050342900384147459707124003021425016277428155411922303980210,4523255548121036875259866975173268224341630461937827164702287805215581881424328071900,3138141257640905630671160651473008145447801757109920229273778791776873577586843250,944350067598606045951579629322351910112350293944004287656755452440095229333975889096191,5001947158067771465829012140198657866292628255011042566632520298691700057462957830,5001947269610478177386334125703206500792081146952170984773279775647330675508993650,1505227444625412497051896929742478112109219459394286721436592376809248964211334901126121,1505227478191574830456795753173009351625822293944317398317807562276796145624259092221191,5009256314612056802928970999387913692144036061077962111665944617671569506155060850,1507418273475882424397537055686805314994429295547457622787633217050411002450844326596191,1507426963915545787719161133557062912664936637719379997799123874976041820419508673471191,88622933667504891100915899750189485776844182583600074710947201138365212047482971102577775008,31485188106226784243489632732221731367670818963238266037520764872633381886708,14996084986410689424065369825434745847830738693802187444645563494635340667884169,14996221209354607088108524350653651482585978826645917964009263872142390404474589,14996221743627696377948481621808146676756609888142898583332792464421505753243209,3138112267158942931678050342900384147459707124003021425016277428155484103077663410,4523255548121036875259866975172435784659048356062811905913225305215580342521359321900,3138140818606599139456476166746782957341918317957103996050107568479540076801384050,4523296701999059493359445308581289442474059759454449119405155465913101966628857846150,5001947158067771465829012140198697403795019925422463128013074785578774424947681030,5001947269610478177386334125703219679959545037089311171900131271276295314025832050,7209816491336366494975269727198526477584471923341660950618422608504339921793807376080,7209816652113326048659357879104904313361781868772414936402089521364018256912060971150,5009256314612056802928970999387953229646427731489382673046499104558607783252942450,1507418273475882424397537055686809280955876295547457622787633217050411000911941357846191,1507426831798464930732636449711494117976252637719380144569740868284109145274658360971191,424490724660834859898092181160567989757952447386045037867160416697690625632727602843620727],
    [31485188106226783953434463350837603321234094555565640383732634531680435853492,14996084986416097205679144888526928177245702100014872669596730454999398272225353,942150514725657959210424278520233280844451042580523067798766232029671806778877141914871,942150548292112930034649757712260643212385153921176457196576101807476424639799901759941,3138224659941435554153822809813385280135371444164970010017229168584406597717816838,3138224771485114720337102896926293387143616737751920786464514025903615163515014770,944383855988499929603687919877272043434659876206635506303824036685670573464264403716121,944383889554954900427913399069299405802593987547285079665744957104117832697012840877441,5030719710378967620296747597058629258726072856987596826674048758156643524923954950,559411034335503495657314065424050406698436369350241544315056586184441835973053779611,1513885869620105436307631851692710144946851472219064095480652379449463888039459743532371,168342604825062250797934425188716023368550898595908473588251225850606865691339590965877482,37902762175669846887130598090615629725290290762113778164610221365077361625734342381252,1516110520326740028682588029797809602267854987547606018096857707000843141549965262752441,11406013233423478048373964856518629980856512343777796404273468951697446606343490797578377523,89133958357852524938674803606807117871884452497801999437844658701079612130978922007142087136,31485188106226783953434463350940337763961303828707261784302652441710195136692,14996084986416097205679144888525545049582089044845850226169916910002498148782153,4512761168631320074774813728524691349597129380282625269445515171761656684489016914830,4512761329409906987381781102681689151931238981502979412776930359722519928702870509900,3138224659941435554153822809813398459302835334302110197144080664213479507395180038,3138224771485114720337102896926280207976152847614780599337662530274578344224493170,944383723871419072617163169493911404754423876206641377128503769008363449174723309966121,944383757437874043441388648685930835199463987547290950490424689426810705329665809627441,5030719710378967620296747597058642437893536747124737013800900253785716434601318150,559411034335503495657314065424050310296298384065431990092532605907422347245482938011,1513885737503024579321107101309349506266615472219069966305332111772156763749918649782371,168342590133774428816541735317273937082459461741283725641159989140058464813972243934627482,37902762175669846887130598090615630297558450154031284094436293022026712061824729222852,1516110520326740028682588029797805636306407987547606018096857707000843140011062294002441,11406012239485032003452089839123610771164633414043566362916333318690754673668345947265877523,89133950590575361471808390434517548883064002945058383165722180771636281917791601460111932896,31485188106226783953434635905251359025564611593135980194808640654293863258292,14996084986416097205679152861982666501449753535765762007747323656812022018887753,942150514725657959210424145444649592861347042580523067798766232027267270890205266914871,942150548292112930034649624636676955229281153921176457196576101805071888751128026759941,3138112267158973799426106467474862759281650351960916812484699019939877949728978438,3138112378702652965609386554587770866289895645547867588931983879624306107577273970,944350034015800539919330472920692897002147876206870339291013329593986551186432372466121,944350067582255510743555952112720259370081987547519912652934250012433810419180809627441,5030719710378967620296747818168368500583103927529304433616139554519178823376639750,559411034335503495657314069573846344354493671768992906009850945271322190254666682011,1513885869620105436307631718617126456963747472219064095480652379447660486122955837282371,168342604825062250797934422691148442297204741835092197514795415303730062289423087059627482,37901916626352362167592141608261505390292698347658899714908615311692766615064779296452,1516076698354040638998230782454605987809998987547611888921537439324738280588051200252441,11405758785181290546634462883886236569495831286801478050769293631429769900348556715547127523,89131969934898677354202938062393380741150244808897334932160959638685228094251617297215011296,31485188106226783953434635905354093468291820866277601595378658564323622541492,14996084986416097205679152861981283373786140480596739564320510111815121895444553,4512761168631320074774811329100134055093864183363184046300983919357120795817141914830,4512761329409906987381778703257131857427973784583538189632399107317984040030995509900,3138112267158973799426106467474875938449114242098056999611550515568950859406341638,3138112378702652965609386554587757687122431755410727401805132383995269288286752370,944349901898719682932805789075124102313463876206876210115693061916679426896891278716121,944349935465174653757031268267143532758503987547525783477613982335126683051833778377441,5030719710378967620296747818168381679750567817666444620742991050148251733054002950,559411034335503495657314069573846247952355686484183351787326964994302701527095840411,1513885737503024579321107034771557662275063472219069966305332111770353361833414743532371,168342590133774428816541734068490146546786383360875587604432083866619161412055740028377482,37901916626352362167592141608261505962560857739576405644734686968642117051155166138052,1516076698354040638998230782454602021848551987547611888921537439324738279049148231502441,11405757791242844501712587883712285865933038374675890587537157998423077967673411865234627523,89131962167621513887336528801917997662096013076552869587681383050331480620964534361192857056,31485188106226784243259617565538688126938670299437768256139552281835604826292,14996084986416097297609916116021147857087438425229792452237562161956362099118153,942150514725657960326743184449917850923683042580523067798765762393756050553291204414871,942150548292112932267287569571629783370849153921176457196575632171560668414213964259941,3138224659941435546734611099884761977356992513103948896293819416569414369025029638,3138224771485114716627497041961981735754427272221410229602499135833749727703993970,944383855988499927371050108017902903276195876206635506303823332231796939125885497466121,944383889554954899311594493139614835723361987547285079665744017832286320245840965877441,5001947158067771465830851552227375026548297012229240331053031588922892362646886150,556211555171771797938334945775767165274208187986413459441819211717715563669740064411,1505227444608764679404140865421163594429091472219298928467842376811052366127838649782371,167379796586331952600709291668143598245905752057714433891423695928977818297540762840877482,37686301550387979644295717472300660639482170115884221696976673784605983599930507398852,1507452095315399271779097043526263051750094987547840851084047234726515863412758231502441,11340874483421738536172016375558648300940130507840296639106456141225172279065353590547127523,88624922081650082562399316255460576152754274274049010344489887167783782968274499764851849696,31485188106226784243259617565641422569665879572579389656709570191865364109492,14996084986416097297609916116019764729423825370060770008810748616959461975674953,4512761168631320088607018815840601067307595771965250086339576785845900458903079414830,4512761329409907015046191277313508587352171764868229046565523223806763703116933009900,3138224659941435546734611099884775156524456403241089083420670912198487278702392838,3138224771485114716627497041961968556586963382084270042475647640204712908413472370,944383723871419070384525357634542264595959876206641377128503064554489814836344403716121,944383757437874042325069742756246265120231987547290950490423750154979192878493934627441,5001947158067771465830851552227388205715760902366380518179883084551965272324249350,556211555171771797938334945775767068872070202701603905219295231440696074942169222811,1505227312491683822417616115037802955748855472219304799292522109133745241838297556032371,167379781895044130619316601796701511959814315203089685944332459218429417420173415809627482,37686301550387979644295717472300661211750329507801727626802745441555334036020894240452,1507452095315399271779097043526259085788647987547840851084047234726515861873855262752441,11340873489483292491250141358163629091248251578106066597749320508218480346390208740234627523,88624914314372919095532903083171007163933824721305394072367409238340452755087179217821695456,31485188106226784243259790119952443831269187337008108067215558404449032231092,14996084986416097297609924089476886181291489860980681790388155363768985845780553,942150514725657960326743051374334162940579042580523067798765762391351514664619329414871,942150548292112932267287436496046095387745153921176457196575632169156132525542089259941,3138112267158973795716500612510551107892460886430406255622839136901197174650271238,3138112378702652965609386554587770866289895645547867588931518858530752125380333170,944350034015800538803011566991008326922915876206870339291012625140112916848053466216121,944350067582255510743555952112720259370081987547519912652933310740602297968008934627441,5001947158067771465830851773337114268405328082770947937995122385285427661099570950,556211555171771797938334949925563102930265490405164821136613570804595917951352966811,1505227444608764679404140732345579906445987472219298928467842376809248964211334743532371,167379796586331952600709289170576017174559595296898157817967885382101014895624258934627482,37685456001070494930479942583865711363782838417998836751275067731221388589260944314052,7220310870108417994091873989592782522834425252327906391301429941036002450844169002400,11340620035179551036154621253539163491340313708676478285602280820957495573070419508515877523,88622933658696235043556802259919143367895952346474011165472337710366577036398400248652773856,31485188106226784243259790120055178273996396610149729467785576314478791514292,14996084986416097297609924089475503053627876805811659346961341818772085722337353,4512761168631320088607016416416043772804330575045808863195045533441364570231204414830,4512761329409907015046188877888951292848906567948787823420991971402227814445058009900,3138112267158973795716500612510564287059924776567546442749690632530270084327634438,3138112378702652965609386554587757687122431755410727401804667362901715306089811570,944349901898719681816486883145439532234231876206876210115692357462805792558512372466121,944349935465174653757031268267143532758503987547525783477613043063295170600661903377441,5001947158067771465830851773337127447572791972908088125121973880914500570776934150,556211555171771797938334949925563006528127505120355266914089590527576429223782125211,1505227312491683822417616048500011111757303472219304799292522109131941839921793649782371,167379781895044130619316600547917721424141236822681547907604553944990114018256911903377482,37685456001070494930479942583865711936050997809916342681101139388170739025351331155652,7220310870108417994091873989592366302993134199390398761906898691036000911941200252400,11340619041241104991232746253365212787777520796550890822370145187950803640395274658203377523,424490724618642698500872428826381003039164556472717598159897314379880854198902199414619575],
    [31485188106226784243489460177807975663340301925667291163205786409749213309940,14996084986416097251664065472153850053006157097169399931223130943783508010296201,3130832101096620293571202234503230803310456092124640564487951818251258766474131462,3130832212640299459754482321616138910318701385711591340892908819133798993177063282,3138224659941404690115373203696912064873450545121466762133550809925096336937370598,3138224771485083856298653290809820171881695838708414368299951136568829066202101090,23609596400124078752106764057209660093121634700852828844772370574705074523348015864760,23609597239283859774538926900576536400457497728785201143827899599666967816078030602612,5030719710378967612875696253991549553834994098166670341588502583990448099074114502,559411034335503495121326052782658107277054087668018757984387697571576508699892579163,37847146740707011085306374790522821553485172556330185596645552870907916074666466937352,1712933724843346257577379755029329596131172066462153972244023431757560243616137069527453,5038141259705714708412978195087072538957176395894503687971938334607436904203030438,560236303229858633952523155271806972106901792914419573931361907476995512281528074571,55708722750683287027005515454241499868934695338527135173970998986227088081848148369080774,1516119244465748266595312686016062484696161990252882083110316426478526778138259037500291,31485188106226784243489460177807975663340301925667291163205786518020373834740,14996084986416097251664065472151083797678930986831355044369503853897978923934601,14996221209354607088108532324109389806790030262396806667096627562601382774880221,14996221743633104205547193215435961275012905052673844859357928688187759707008841,3138224659941404690115373203696912064873450545121466762133550809925168517711053798,3138224771485083856298653290809793813546768058434133994046248145310791518007899490,23609593097197057327443646929669757023837715989084904719732747189210440765267175365560,23609593936356838349875809773036632186637260233182265159136132900273633221906803261812,5030719710378967612875696253991589091337385768578090902969057070877486376171996102,559411034335503495121326052782658300081330058237637866429435658125615341793486895963,37847143437779989660643257662982918484201253844562261471605929485413282316585626438152,1712933575355328071884384306506231055573803677570900224378350457915912656072262612746653,5038141259705714708412978195087112076459568066305924249352492821494475181300912038,560236303229858633952523155271807164911177763484038682376409868031034381465509232971,55708717896135059860214009699838686658237154668365993172745593671046986708257053459087814,1516119112348667409608787935632693914093031990252882229880933419786594101454505756250291,31485188106226784243489632732221731367670818963237630974281792532362640714740,14996084986416097251664073445609588377210208532920289269373724145596131756958601,3130832101096620293571201792283752319596393951041225350603770208969651025211078662,3130832212640299459754481879396660426604639244628176127008727209852191251914010482,3138112267158942935387656198029171818448636241292290743774748262732083425386087398,3138112378702622101570936285142079925456881534879238349941148589375816154650817890,23608750850806594032568307403175087940548790507450129658843250359229030532475499666360,23608751689966375055000470246541964247884653535382501957898779384190923825205514404212,5030719710378967612875696475101288795692025168708377948530593380352983397526799302,559411034335503495121326056932454044933111390086770119679182056658456862981505481563,37847146740707011085306374676069189675101671370364971265255682790903185635482364742152,1712933724843346257577379753799506139299016890972581287328058496918825142575082016932253,5038028866923252953685261189419332292532362092064566812322177876498184603553763238,560223805264375682303792263491665318724249608908290346632049866451805876744864727371,55707479986337132326052076427927544838972110234196848872451109535554016386840741433835974,1516085422493048876910955239059483338263649990252887953934996158801820783204177006250291,31485188106226784243489632732221731367670818963237630974281792640633801239540,14996084986416097251664073445606822121882982422582244382520097055710602670597001,14996221209354607088108524350653651482585978826645917328946024899910390823827421,14996221743633104205547185241980222950808853616922955521207326025496767755956041,3138112267158942935387656198029171818448636241292290743774748262732155606159770598,3138112378702622101570936285142053567121953754604957975687445598117778606456616290,23608747547879572607905190332862000810456622388664812699498562013734396774394659167160,23608748387039353630337353176228875973256166632762173138901947724797589231034287063412,5030719710378967612875696475101328333194416839119798509911147867240021674624680902,559411034335503495121326056932454237737387360656389228124230017212495696075099798363,37847143437779989660643257605756102545009503251579654305910994445408551877401524242952,1712933575355328071884384305891319327157726089826113881920367990496542740332143035351453,5038028866923252953685261189419371830034753762475987373702732363385222880651644838,560223805264375682303792263491665511528525579477909455077097827005844745928845885771,55707475131788905159260570678901241454613192659995793080999238003057180257782753457603014,1516085290375968019924430555213906611652071990252888100705613152109888106520423725000291,31485188106226784243489460177807975663340301925667291008198755225088480996340,14996084986416097297629451085900959892927025259776859822543546797261989923742601,3130832101096620293571202234503230803310456092124640564487796811220074105741817862,3130832212640299463464088176580450561707890851242101897754303681078925786058829682,3138224659941404682696161493768288762095071614060445648410141057910104108244583398,3138224771485083852589047435845508520492506373177903811437936246498963630391080290,23609596400124078740661400869371309974525113267713841836772370264691012154026551237560,23609597239283859768816245306657361341159237012215707639827899134645874262095833661812,5001947158067771465829011919088918624435597184469334959690430145678135183292892102,556211555171771797938252256940015943824523751409928372895415873054892562103078550363,37630686115425143831026130984369502349080530476961642121012005445443569233523364268552,1703136878083293221676310965978320408404287001981391551052889554530446336251098861732253,5009368707394518553947082150255818306779400551136147192350766158342501081193648038,557036824066126936412179143558737423339906226585837388986212791315231374112493732171,55390575078060732892044122533945736000089418992804183640893991766335047181290058070098374,1507460819454407509691821699744515934178401990253116916097505954204199500001052006250291,31485188106226784243489460177807975663340301925667291008198755333359641521140,14996084986416097297629451085898193637599799149438814935689919707376460837381001,14996221209354607088108532324109389806790030262396806666941620531416722042566621,14996221743633104251512578829183071114933773215281304750678344541666241620455241,3138224659941404682696161493768288762095071614060445648410141057910176289018266598,3138224771485083852589047435845482162157578592903623437184233255240926082196878690,23609593097197057315998283741831406905241194555945917711732746879196378395945710738360,23609593936356838344153128179117457127338999516612771655136132435252539667924606321012,5001947158067771465829011919088958161937988854880755521070984632565173460390773702,556211555171771797938252256940016136628799721979547481340463833608931395196672867163,37630682812498122406363013856829599279796611765193717995972382059948935475442523769352,1703136728595275035983315517455221867846918613090137803187216580688798748707224404951453,5009368707394518553947082150255857844281792221547567753731320645229539358291529638,557036824066126936412179143558737616144182197155456497431260751869270243296474890571,55390570223512505725252616779542922789391878322643041639668586451154945807698963160105414,1507460687337326652705296949361147363575271990253117062868122947512266823317298725000291,31485188106226784243489632732221731367670818963237630819274761347701908401140,14996084986416097297629459059356698217131076695527749160694139999074613670405001,3130832101096620293571201792283752319596393951041225350603615201938466364478765062,3130832212640299463464087734360972077993828710158686683870122071797318044795776882,3138112267158942931678050343064860167059446775761780186912888379693402650307380198,3138112378702622101570936285142079925456881534879238349940683568282262172453877090,23608750850806594026845625809255912881250529790880636154843250049214968163154035039160,23608751689966375055000470246541964247884653535382501957898778919169830271223317463412,5001947158067771465829012140198657866292628255011042566632520942040670481745576902,556211555171771797938252261089811881480581053828679734590210232141772916384691452763,37630686115425143831026130869915870470697029290996427789622135365438838794339262073352,1703136878083293221676310964748496951572131826491818866136924619691711235210043809137053,5009256314612056802928970999552389711743775712836720873562555569209560234158460838,557024326100643984942083359713809462614486657614954061614989318609066242031574384971,55389332313714578193402484321321527599232522505258533171165548136324175533810135591813574,1507426997481708121123783158717621357825121990253122786922185686527493505066969975000291,31485188106226784243489632732221731367670818963237630819274761455973068925940,14996084986416097297629459059353931961803850585189704273840512909189084584043401,14996221209354607088108524350653651482585978826645917328791017868725730091513821,14996221743633104251512570855727332790729721779530415412527741878975249669402441,3138112267158942931678050343064860167059446775761780186912888379693474831081063398,3138112378702622101570936285142053567121953754604957975686980577024224624259675490,23608747547879572602182508738942825751158361672095319195498561703720334405073194539960,23608748387039353630337353176228875973256166632762173138901947259776495677052090122612,5001947158067771465829012140198697403795019925422463128013075428927708758843458502,556211555171771797938252261089812074284857024398298843035258192695811749478285769563,37630682812498122406363013799602783340604861172211110830277447019944205036258421574152,1703136728595275035983315516840310139430841025345351460729234113269428832967104827556253,5009256314612056802928970999552429249246167383248141434943110056096598511256342438,557024326100643984942083359713809655418762628184573170060037279163105111215555543371,55389327459166351026610978572295224214873604931057477379713676603827339404752147615580614,7220352024624331423027928499269082254442523405578397698272955714467078383216693750250],
    [31485188106226784235438593681091939021212398500625356329009790135908816666484,14996084986410689423107749977077541120881541494522530290344805824176659514983177,3130832101068943937306496165238490273161818307792405758507957675456676261775720886,348145424190782995642504857064674518069391886050378548736934233366780398179202925899,3138224660053993325803406281197451741655958949440679202049739940012637548641893318,3138224771596700037359808450132772175099061927501854933874135132333952773252939570,23609596400771031466617239284990416658246619611043433133590763538948967867620402150920,1068552795343528923623153785207159061894830311025617099794942070785519771171544823562653,5030719710821542518728733449370331457892630077276700964924304841554052415363527622,5030719822364249230285135618305651891335733055337876697383608265816414978825059122,5030748701275828861515101161147823347661680858059142149539128694011148463511550390,559414258094363766809763910830273940451780067250840831531147229608417102189544407371,37902762175669846887130598376778608963584441200163143991001710292983390221386677403640,37902763014823905222246149006364647469583363821460435385921044132447822372491949834612,55708722750683287027005515454241499868934695337722170072827511327014412176397287497400774,1516119244590606898957636140542388153928801283274084170512660176478526778138259037500291,31485188106226784235438593681194673463939607773766977729579808009848189108084,14996084986410689423107749977077541120881541494522530290344805824068388354458377,3130831662034637446091811459402525843198903798098642775633153559617424165869109686,348145375370605327863333513722001915131952868207315496295273394911112120105423111499,3138224660053993325803406281197464920823422839577819389176591435641674367932414918,3138224771596700037359808450132772175099061927501854933874135132333880592479256370,23609593097844010041954122157450513588962700899275509008551140153454334109539561651720,1068552645855510737930158336684060521337461922134363351929269096943872183627670366781853,5030719710821542518728733449370344637060093967413841152051156337183089234654049222,5030719822364249230285135618305651891335733055337876697383608265816342798051375922,5030748262241522370300416455311858917698766348364618309373366669620840480171211190,559414209274186099030592567487601337514341049407777018232195433244197804318717706571,37902762175669846887130598376778609535852600592080649920827781949932740657477064245240,37902763014823905222246149006364647469583363821460435385921044132447822336401562993012,55708717896135059860214009699838686658237154667561028071602106011834310802806192587407814,1516119112473526041971111390159019583325671283274084317283277169786594101454505756250291,31485188106226784235438593681091939021212398500625356329012155355500867764084,14996084986410689423107749977077541120881541494522530290344808189396251566080777,3130832101068943937306495501909272547590725096167282937681685269812533222059983286,348145424190782995642504844615286705101219978794124463652551156094313237374108730699,3138112267271531571075689938858929220802237857236626004517209791368108900653054918,3138112378814238282632092107794249654245340835297801736341604986054643717315198770,23608750851453546747078782630955844505673775417640733947661643323472923876747885952520,1068514526410873386083408896733158173180899144004366883358685818776949903237430415524253,5030719710821542518728734112699549183463723288901823785750577240102536678925972422,5030719822364249230285136281634869616906826266962999518209880666730118834438601522,5030748701275828861515101161147823347661680858059142149539128689280709279409355190,559414258094363766809763910830273940451780067250840831531147229603686663005442212171,37901916626352362167592141608290404932628095820795229712825429039601160430309165416440,37901917465506420502707692237876443438627018442092521107744762879065592581414437847412,55707479986337132326052076427927544838972110233391883771307621876341340481389880562155974,1516085422617907509273278693585809007496289283274090041337339908801820783204177006250291,31485188106226784235438593681194673463939607773766977729582173229440240205684,14996084986410689423107749977077541120881541494522530290344808189287980405555977,3130831662034637446091811017183047359484841657015227561748971955066255608708252086,348145375370605327863333505422410039819838263369812772905684676727890533173992916299,3138112267271531571075689938858942399969701747373766191644061286997145719943576518,3138112378814238282632092107794249654245340835297801736341604986054571536541515570,23608747548526525322415665560642757375581607298855416988316954977978290118667045453320,1068514376922855200390413448824971361039608342857899477950995312354667500994491433943453,5030719710821542518728734112699562362631187179038963972877428735731573498216494022,5030719822364249230285136281634869616906826266962999518209880666730046653664918322,5030748262241522370300416676421598159555797418906325916315457465983375778623895990,559414209274186099030592571637397275170398351826528379926989792328712939008279511371,37901916626352362167592141608290405504896255212712735642651500696550510866399552258040,37901917465506420502707692237876443438627018442092521107744762879065592545324051005812,55707475131788905159260570678901241454613192659190827979855750343844504352331892585923014,1516085290500826652286754009740232280884711283274090188107956902109888106520423725000291,31485188106226784235438593681091939021212398500625356484016821320569548980084,14996084986410689423107749977077541120881541494522530290499812855361320247296777,3130832101068943929887284455309866970383439376731384644785012944535238015279874486,348145424190782995106599533259033440097694040944640848952668683416738072472703239499,3138224660053993325803406281197451741655958949440679202049584932981452887909579718,3138224771596700037359808450132772175099061927501854933873825118271583451788312370,23609596400771031478062602472828766776843141044182420141590763228934905498298937523720,1068552795343528924018589155258297944249285452885744833495844306874897207768788380221853,5001947158510346371682049114467700528493233163579365583026232403241739499582305222,5001947270053053083238451283403020961936336141640541315485690834535286723776150322,5001976148964632707049205116316569115483905013300785653918111524777397301234481590,556214778930632069090784791181990699027551885887012746657909855141690829886230692171,37686301550387979644295717758463639877776320553933587523368162712512012195582842421240,37686302389542037979411268388049678383775243175230878918287496551976444346688114852212,55390575078060732892044122533945736000089418991999218539750504107122371275839197198418374,1507460819579266142054145154270841603411041283274319003499849704204199500001052006250291,31485188106226784235438593681194673463939607773766977884586839194508921421684,14996084986410689423107749977077541120881541494522530290499812855253049086771977,3130831662034637438672599749473902540420524867037621661910208828695985919373263286,348145375370605327327428189916360837160255023101577796511007844961069794398923425099,3138224660053993325803406281197464920823422839577819389176436428610489707200101318,3138224771596700037359808450132772175099061927501854933873825118271511271014629170,23609593097844010053399485345288863707559222332414496016551139843440271740218097024520,1068552645855510738325593706735199403691917063994491085630171333033249620224913923441053,5001947158510346371682049114467713707660697053716505770153083898870776318872826822,5001947270053053083238451283403020961936336141640541315485690834535214543002467122,5001975709930326215834520410480604685520990503606261813752349500387089317894142390,556214730110454401311613447839318096090112868043948933358958058777471532015403991371,37686301550387979644295717758463640450044479945851093453194234369461362631673229262840,37686302389542037979411268388049678383775243175230878918287496551976444310597728010612,55390570223512505725252616779542922789391878321838076538525098791942269902248102288425414,1507460687462185285067620403887473032807911283274319150270466697512266823317298725000291,31485188106226784235438593681091939021212398500625356484019186540161600077684,14996084986410689423107749977077541120881541494522530290499815220580912298394377,3130832101068943929887283791980649244812346165106261823958740538891094975564136886,348145424190782995106599520809645627129522133688386763868285606144270911667609044299,3138112267271531574785295793823240872191427322767136561378604653313235693534821318,3138112378814238286341697962758561305634530300828312293202844840968585849464651570,23608750851453546764246827412713369683568557567349214459661643013458861507426421325320,1068514526410873386610656056801343349653505999817870528293222133717793516551749223383453,5001947158510346371682049777796918254064326375204488403852504801790223763144750022,5001947270053053083238451946732238687507429353265664136311963235448990579389692722,5001976148964632707049205116316569115483905013300785653918111520046958117132286390,556214778930632069090784791181990699027551885887012746657909855136960390702128496971,37685456001070494930479942583894610906118235891135166749191881459129782404505330434040,37685456840224553265595493213480649412117158512432458144111215298594214555610602865012,55389332313714578193402484321321527599232522504453568070022060477111499628359274720133574,1507426997606566753486106613243947027057761283274324874324529436527493505066969975000291,31485188106226784235438593681194673463939607773766977884589204414100972519284,14996084986410689423107749977077541120881541494522530290499815220472641137869577,3130831662034637438672599307254424056706462725954206448026027224144817362212405686,348145375370605327327428181616768961848140418264075073121419126777848207467493229899,3138112267271531574785295793823254051358891212904276748505456148942272512825342918,3138112378814238286341697962758561305634530300828312293202844840968513668690968370,23608747548526525339583710342400282553476389448563897500316954667964227749345580826120,1068514376922855200917660608893156537512215198671403122885531627295511114308810241802653,5001947158510346371682049777796931433231790265341628590979356297419260582435271622,5001947270053053083238451946732238687507429353265664136311963235448918398616009522,5001975709930326215834520631590343927378021574147969420694440296749624616346827190,556214730110454401311613451989114033746170170462700295053752417861986666704965796171,37685456001070494930479942583894611478386395283052672679017953116079132840595717275640,37685456840224553265595493213480649412117158512432458144111215298594214519520216023412,55389327459166351026610978572295224214873604930252512278570188944614663499301286743900614,7220352025222385829303234920267619374052572821937911696304571925404578383216693750250],
    [31485188106226783953434463350837603321234094555566148960060578550042003148916,14996084986410689378060906298475039867353871536684496750206740500534177160320009,3130832101070888835486637796133436759313985520995223737036771338197825114824577718,348145424191067797527155483500985075954269190548877085992936778775129468617199638091,944375131966017127420404307684806178074896042580836178451563569802189487114580256870371,944375165532179460825026333885021772695011871519927830788979441229760932940187256477941,944383855964104190161702623502827431309993609187482913930976315705026347390045666071471,105014548047357519045342829829716191383602654888361535192468728451579601727045157378179082,5030719710821542514902282812685146010913021880952742174102863520868996818806532518,5030719822364249226458684981620466444356124859013911566084732607962648984024700450,37847146744244672306955908075411287302240910303632786264278175766227365249084955874932,1513885903319450307548945115749044620938337155023954221064204096520326580530264800054041,1516110486993647142354303319415929806745875326084874260225851440786287509056718659701321,1516110520559809475758925345616145401365991155023962048830444228819450854677003003179041,11406013233298233788539675305737379980856512309309480210604657631603054902737838942115679123,89133958371554878805677844147227650508026432822094962730000599586952110355642625670022854036,31485188106226783953434463350940337763961303828707770360630596423981375590516,14996084986410689378060906298475039867353871536684496750206740500425905999795209,3130831662036582344271953090297472329351071011301460754161967222358573018917966518,348145375370890129747984140158312473016830172705814033551275940319461190543419823691,944375131966017127420404307684810144036343042580836178451563569802189488653483225620371,944375165532179460825026333885021772695011871519927830788979441229760928323478350227941,944383723847023333175177873119466792629757609187488784755656048027719223100504572321471,105014533356069697063950139958274105097511218033736787245377491741031200849677810346929082,5030719710821542514902282812685159190080485771089882361229715016498033638097054118,5030719822364249226458684981620466444356124859013911566084732607962576803251017250,37847143441317650882292790947871384232956991591864862139238552380732731491004115375732,1513885771202369450562420365365676050335207155023960091888883828843019453162917768804041,1516110486993647142354303319415933772707322326084874260225851440786287510595621628451321,1516110520559809475758925345616145401365991155023962048830444228819450851599197065679041,11406012239359787743617800288342360771164633379575250169247521998596362970062694091803179123,89133950604277715338811430974938081519205983269351346457878121657508780142455305122992699796,31485188106226783953434635905251359025564611593136488771143680331431583846516,14996084986410689378060914271930778191557922972435386088357338432785985009177609,3130832101070888835486637353913958275599923379911808523152589733646656557663720118,348145424191067797527155475201393200642154585711374362603348060591907881685769442891,4523255387184596160407114220750276967388609868776850119020196695481598808916194370330,4523255547961555714085323781492763380092112339797533470878511971310428606691162727900,944350033991404800477345176546248284877481609187717746918165608613342325112213634821471,105010787077675091754386540919365164644841536167270762211644615559429323954767325346929082,5030719710821542514902282370465667527198959739869326960218681923413487037798967718,5030719822364249226458684539400987960642062717930496352200551008141919610966038050,37847146744244672306955907960957655423857409117667571932888305686225000029492904777332,1513885903319450307548944982673460932955233155023954221064204096519124312585928862554041,1516076665020947752669945872459350660313363326084880131050531173110783782066972565951321,1516076698587110086074567898659566254933479155023967919655123961143947127687256909429041,11405758785056046286800173333104986569495831252333161857100482311335378196742904860084429123,89131969948601031221205978602813913377292225133190298224316900524557726318915320960095778196,31485188106226783953434635905354093468291820866278110171713698205370956288116,14996084986410689378060914271930778191557922972435386088357338432677713848652809,3130831662036582344271952869187733087494039940759753147219876418900378944311988918,348145375370890129747984136008516535360772870287062671856481581225485177485653628491,4523255387184596160407114220750693187229900921714357748414727945481600347819163120330,4523255547961555714085323781492763380092112339797533470878511971310423989982256477900,944349901874323943490820492700679490188797609187723617742845340936035200822672541071471,105010772386387269772993852296706868894423177693054152301281284122318423077399978315679082,5030719710821542514902282370465680706366423630006467147345533419042523857089489318,5030719822364249226458684539400987960642062717930496352200551008141847430192354850,37847143441317650882292790890644568293765240998882254973543617340730366271412064278132,1513885771202369450562420298827884206343655155023960091888883828841817185218581831304041,1516076665020947752669945872459354626274810326084880131050531173110783783605875534701321,1516076698587110086074567898659566254933479155023967919655123961143947124609450971929041,11405757791117600241878298332931035865933038340207574393868346678328686264067760009771929123,89131962181323867754339569342338530298237993400845832879837323936203978845628238024073623956,31485188106226784243259617565538688126938670299438276987474527484857904435316,14996084986410689424026291912222149707274739699291956641527156354012659073766409,3130832101070888846615455361026371713481553917586755407621265938095574814934504118,348145424191067798241695915241839846583199650689860685705290897044196297779443324491,944375131966017125187766495825437037916432042580836178451563100166273730888994319370371,944375165532179458592388522025652632536547871519927830788978736775887298601808350227941,944383855964104190161702623502827431309993609187482913930975611251152713051666759821471,105014548047357519099098877250227750935855215872558049083688820285745270214593985503179082,5001947158510346371565204332746826732902814432785917349066340951532995356639390118,5001947270053053083121606501682147166345917410847086741048365045657832182589871650,37630686118962805081289072238853843394327571807111710308644628340763018407941853206132,1505227478308109553994410847266551780658273155024189054051394093881915058618643706304041,1507452061982306385450812333144383256228115326085109093213040968511960230919511628451321,1507452095548468718855434359344598850848231155024196881817633756545123576539795971929041,11340874483296494276337726824777398300940130473371980445437644821130780575459701735084429123,88624922095352436429402356795881108788896254598341973636645828053656281192938203427732616596,31485188106226784243259617565641422569665879572579898388044545358797276876916,14996084986410689424026291912222149707274739699291956641527156353904387913241609,3130831662036582355400770655190407283518639407892992424746461822256322719027892918,348145375370890130462524571899167243645760632846797633263630058588528019705663510091,944375131966017125187766495825441003877879042580836178451563100166273732427897288120371,944375165532179458592388522025652632536547871519927830788978736775887293985099443977941,944383723847023333175177873119466792629757609187488784755655343573845588762125666071471,105014533356069697117706187378785664649763779017933301136597583575196869337226638471929082,5001947158510346371565204332746839912070278322923057536193192447162032175929911718,5001947270053053083121606501682147166345917410847086741048365045657760001816188450,37630682816035783656625955111313940325043653095343786183605004955268384649861012706932,7209816652671510161171222324528786524053589929304851934293735872576681251296675054000,1507452061982306385450812333144387222189562326085109093213040968511960232458414597201321,1507452095548468718855434359344598850848231155024196881817633756545123573461990034429041,11340873489358048231415851807382379091248251543637750404080509188124088642784556884771929123,88624914328075272962535943623591539800075805045598357364523350124212950979750882880702462356,31485188106226784243259790119952443831269187337008616798557629266247485132916,14996084986410689424026299885677888031478791135042845979677754286264466922624009,3130832101070888846615454918806893229767491776503340193737084333544406257773646518,348145424191067798241695906942247971271085045852357962315702178860974710848013129291,4523255387184596146574909133434367249678143477094225302125195809565842583330256870330,4523255547961555700253118694176853662381645948114908653983276267436794268312256477900,944350033991404801593664082475932854956713609187717746918164904159468690773834728571471,105010787077675091861898635760388283749346658135663789994084800167032492442316153471929082,5001947158510346371565203890527348249188752291702502135182159354077485575631825318,5001947270053053083121606059462668682631855269763671527164183445837102809531209250,37630686118962805081289072124400211515944070621146495977254758260760653188349802108532,1505227478308109553994410714190968092675169155024189054051394093880712790674307768804041,1507418240009606996882773792117488679874835326085114964037720700836456503929765534701321,1507418273575769330287395818317704274494951155024202752642313488869619849550049878179041,11340620035054306776320331702757913491340313674208162091933469500863103869464767653053179123,88622933672398588910559842800339676004037932670766974457628278596239075261062103911533540756,31485188106226784243259790120055178273996396610150238199127647140186857574516,14996084986410689424026299885677888031478791135042845979677754286156195762099209,3130831662036582355400770434080668041661608337351284817804371018798128644421915318,348145375370890130462524567749371305989703330428046271568835699494552006647897314891,4523255387184596146574909133434783469519434530031732931519727059565844122233225620330,4523255547961555700253118694176853662381645948114908653983276267436789651603350227900,944349901874323944607139398630364060268029609187723617742844636482161566484293634821471,105010772386387269880505947137729987998928299661447180083721468729921591564948806440679082,5001947158510346371565203890527361428356216181839642322309010849706522394922346918,5001947270053053083121606059462668682631855269763671527164183445837030628757526050,37630682816035783656625955054087124385851902502361179017910069915266019430268961609332,7209816652671510161171219925104229229550324732385410711149204621374413306960737554000,1507418240009606996882773792117492645836282326085114964037720700836456505468668503451321,1507418273575769330287395818317704274494951155024202752642313488869619846472243940679041,11340619041115860731398456702583962787777520762082574628701333867856411936789622802740679123,424490724684274949563214265790671871268502864728487291056963842768465245626748847511386475],
    [31485188106226784235438593681091939021212398500625356173359409980823767306932,14996084986410689469092670560704462996641996491680309078855641819589058984023625,942150514725657960309577433276439648973474997692981321667051351734010830399482808182371,942150548291820294830795162636655458569309832243014860571628397057731371050932932789941,3138224660053993325803406281197451741655958949440679201414676057691435124742048518,348967469388080026361480146912799602668002704265156178170046453001546249971712134811,944383856022371551930786902281779410285225666699646980913199036685670573464264410019871,105014548053836791648283212189862949099910117333291645317979419883861930332697012840877482,5030719710821542518728733449370331457892630077276700964924149191173897330314168070,5030719822364249233995661289839191743781272434748339939926303527709435149225299570,1513885869753287975295803893675044789203622434796883919699402379449463888039459585938621,1513885903319450309817021623035260598799457269346914596580617330099053191339590965877441,37902762175669846887130598090615629725290290648804569295801686382436816797113542381252,1516110520559809475758925144913617518168782269346922424346857707000843141549965262752441,11406013233423478048373964856518629980856512309680046664388138751502134106343490797578377523,89133958371554878805677844147227650508026439543240431839729340043431546786460706572902087136,31485188106226784235438593681194673463939607773766977573929427890853526590132,14996084986410689469092670560703079868978383436511286635428828274592158860580425,4512761168631320088330605156767101064726723482511664111828840442506930305094683182330,4512761329408279655846898395989388618214499819627904937868898461539966339835901539900,3138224660053993325803406281197464920823422839577819388541527553320508034419411718,348967469388080026361480146912799506265864718980346623947522472724526761244141293211,944383723905290694944262151898418771604989666699652851737878769008363449174723316269871,105014533362548969666890522318420862813818680478666897370888183173313529455329665809627482,5030719710821542518728733449370344637060093967413841152051000686802970239991531270,5030719822364249233995661289839178564613808544611199752799452032080398329934777970,1513885737636207118309279143291684150523386434796889790524082111772156763749918492188621,1513885771202369452830496872651892028196327269346920467405297062421746063972243934627441,37902762175669846887130598090615630297558450040722075225627758039386167233203929222852,1516110520559809475758925144913613552207335269346922424346857707000843140011062294002441,11406012239485032003452089839123610771164633379945816623031003118495442173668345947265877523,89133950604277715338811430974938081519205989990496815567606862113988216573273386025871932896,31485188106226784235438593681091939021212398500625356173361775200415818404532,14996084986410689469092670560704462996641996491680309078855644184808651035121225,942150514725657960309577233663064116998818997692981321667051351733409696427314839432371,942150548291820294830794963023279926594653832243014860571628397056529103106596995289941,3138112267271531571075689938858929220802237857236626003882145909046906476753210118,348954971422597074712749267582045762253522427515281796812408447152644355853087674011,944350034049672162246429455325200263852713666699881813900388329593986551186432378769871,105010787084154364357326923279511922361148998612200872337155306991711652560419180809627482,5030719710821542518728734112699549183463723288901823785750421589722381593876612870,5030719822364249233995661953168409469352365646373462760752575928623139004838841970,1513885869753287975295803893675044789203622434796883919699402379447660486122955679688621,1513885903319450309817021623035260598799457269346914596580617330097249789423087059627441,37901916626352362167592141608261505390292698234349690846100080329052221786443979296452,1516076698587110086074567897570413903710926269346928295171537439324738280588051200252441,11405758785181290546634462883886236569495831252703728310883963431234457400348556715547127523,89131969948601031221205978602813913377292231854335767334045640981037162749733401862975011296,31485188106226784235438593681194673463939607773766977573931793110445577687732,14996084986410689469092670560703079868978383436511286635428830639811750911678025,4512761168631320088330600357917986475720193088672781665539777941905796332926714432330,4512761329408279655846893597140274029207969425789022491579835960337698395499964039900,3138112267271531571075689938858942399969701747373766191008997404675979386430573318,348954971422597074712749267582045665851384442230472242589884466875624867125516832411,944349901932591305259904771479631469164029666699887684725068061916679426896891285019871,105010772392866542375934234656853626610730640137984262426791975554600751683051833778377482,5030719710821542518728734112699562362631187179038963972877273085351454503553976070,5030719822364249233995661953168396290184901756236322573625724432994102185548320370,1513885737636207118309279209829475994514938434796889790524082111770353361833414585938621,1513885771202369452830496939189683872187879269346920467405297062419942662055740028377441,37901916626352362167592141608261505962560857626267196775926151986001572222534366138052,1516076698587110086074567897570409937749479269346928295171537439324738279049148231502441,11405757791242844501712587883712285865933038340578140847651827798227765467673411865234627523,89131962181323867754339569342338530298238000121991301989566064392683415276446318926952857056,31485188106226784235438593681091939021212398500625356483373472350145231934132,14996084986410689423127284946957353156721128329072849187690232997295237802890825,942150514725657960309577433276439648973474997692981321667051821369926586625068745682371,942150548291820293714476256706970888490077832243014860571628866693647127276518870289941,3138224660053993325803406281197451741655958949440679201414366043629065803277421318,348967469388080026540115254848013295325235319300402078098134556299477199445259194011,944383856022371551930786902281779410285225666699646980913198332231796939125885503769871,105014548053836791702039259610374508652162678317488159209199511718027598820245840965877482,5001947158510346371682049114467700528493233163579365583026231759892769075265259270,5001947270053053083239371099972249162992686055520494001166991234483180101294624370,1505227444741947220624950719262867378844326434797118752686592376811052366127838492188621,1505227478308109554029849542693398618360929269347149429567807562278599547540762840877441,37686301550387979644295717472300660639482170002575012828168138801965438771309707398852,1507452095548468718855434158642070967651022269347157257334047234726515863412758231502441,11340874483421738536172016375558648300940130473742546899221125941029859779065353590547127523,88624922095352436429402356795881108788896261319487442746374568510135717623756284330611849696,31485188106226784235438593681194673463939607773766977883943490260174991217332,14996084986410689423127284946955970029057515273903826744263419452298337679447625,4512761168631320088330605156767101064726723482511664111829310078422686530680620682330,4512761329408279642014693308673478900504033427945280120974836847455722565421839039900,3138224660053993325803406281197464920823422839577819388541217539258138712954784518,348967469388080026540115254848013198923097334015592523875610576022457710717688352411,944383723905290694944262151898418771604989666699652851737878064554489814836344410019871,105014533362548969720646569738932422366071241462863411262108275007479197942878493934627482,5001947158510346371682049114467713707660697053716505770153083255521841984942622470,5001947270053053083239371099972235983825222165383353814040139738854143282004102770,1505227312624866363638425968879506740164090434797124623511272109133745241838297398438621,1505227346191028697043324792310030047757799269347155300392487294601292420173415809627441,37686301550387979644295717472300661211750329394492518757994210458914789207400094240452,1507452095548468718855434158642067001689575269347157257334047234726515861873855262752441,11340873489483292491250141358163629091248251544008316857863990308023167846390208740234627523,88624914328075272962535943623591539800075811766743826474252090580692387410568963783581695456,31485188106226784235438593681091939021212398500625356483375837569737283031732,14996084986410689423127284946957353156721128329072849187690235362514829853988425,942150514725657960309577233663064116998818997692981321667051821369325452652900776932371,942150548291820293714476057093595356515421832243014860571628866692444859332182932789941,3138112267271531574785295793823240872191427322767136560743385763960848608902662918,348954971422597075070019483452473147567987657585773596668585118769599808782378733211,944350034049672163362748361254884833931945666699881813900387625140112916848053472519871,105010787084154364464839018120535041465654120580593900119595491599314821047968008934627482,5001947158510346371682049777796918254064326375204488403852504158441253338827704070,5001947270053053083239371763301466888563779267145616821993263635396883956908166770,1505227444741947220624950719262867378844326434797118752686592376809248964211334585938621,1505227478308109554029849542693398618360929269347149429567807562276796145624258934627441,37685456001070494930479942583865711363782838304689627882466532748580843760640144314052,7220310871224786219139112642123385146106779115176039240041053964473502450844169002400,11340620035179551036154621253539163491340313674578728545716950620762183073070419508515877523,88622933672398588910559842800339676004037939391912443567357019052718511691880184814412773856,31485188106226784235438593681194673463939607773766977883945855479767042314932,14996084986410689423127284946955970029057515273903826744263421817517929730545225,4512761168631320088330600357917986475720193088672781665540247577821552558512651932330,4512761329408279642014688509824364311497503034106397674685774346253454621085901539900,3138112267271531574785295793823254051358891212904276747870237259589921518580026118,348954971422597075070019483452473051165849672300964042446061138492580320054807891611,944349901932591306376223677409316039243261666699887684725067357462805792558512378769871,105010772392866542483446329497876745715235762106377290209232160162203920170600661903377482,5001947158510346371682049777796931433231790265341628590979355654070326248505067270,5001947270053053083239371763301453709396315377008476634866412139767847137617645170,1505227312624866363638426035417298584155642434797124623511272109131941839921793492188621,1505227346191028697043324858847821891749351269347155300392487294599489018256911903377441,37685456001070494930479942583865711936050997696607133812292604405530194196730531155652,7220310871224786219139112642122968926265488062238531610646522714473500911941200252400,11340619041241104991232746253365212787777520762453141082484814987755491140395274658203377523,424490724684274949563214265790671871268506355446101519152903759943396986419820237942619575],
    [31485188106226784243489460177807975663340301925667799583883350273025731245812,14996084986410689470030747465728883618874781530996802800343976984730686367431305,3130832101096604861609939914020816992946530051059638340957270738444721228021026566,3130832212639311576876867754489677278835172408531277315324351504728271389766357618,3138224660052048416549650444842276394525674318389129112803960610016850866271741638,348967469387795223764384212756115928119729279045037744819773037720557539433766627931,23609596400771031466617239284990416658246619609910341044902678189122562419334194150920,1068552795343528923623153785207159061894830311023804152453041134225797522454286890762653,5030719710821542518612808484218685863358561260363202165118674347255388699475803366,5030719822364249233879736324687546149247203617834837969882106671241178702631266658,37847146744244672312908075153413928162708211928369607613725547105719664287992256375992,37847147583398730653746885367765850252002418613549717295964573092330438809974719447412,5038141260258933340584367666459573178132967331358697861621936702274540736644355238,560236303291375994925027151414877793344363791469928721484470626782610652012410634571,55708722750683287027005515454241499868934695337724955419198250038637985449426529230520774,1516119244632226443078410625384496710339681272052198489360316426478526778138259037500291,31485188106226784243489460177807975663340301925667799583883350381296891770612,14996084986410689470030747465726117363547555420658757913490349894845157281069705,14996221209354494472894634213805369782487681340816290947863374247648085002735325,14996221743627583808699977098706974816579180564920731500824843850318363774063177,3138224660052048416549650444842315932028065988800549674184515096903889143369623238,348967469387795223764384212756116120924005249614656853264820998274596372527360944731,23609593097844010041954122157450513588962700898142416919863054803627928661253353651720,1068552645855510737930158336684060521337461922132550404587368160384149934910412433981853,5030719710821542518612808484218685863358561260363202165118674347255460880249486566,5030719822364249233879736324687519790912275837560557595628403679983141154437065058,37847143441317650888244958025874025093424293216601683488685923720225030529911415876792,37847144280471709229083768240225946038182181117946781311272806392937104215803492106612,5038141260258933340584367666459612715635359001770118423002491189161579013742236838,560236303291375994925027151414877986148639762039547829929518587336649521196391792971,55708717896135059860214009699838686658237154667563813417972844723457884075835434320527814,1516119112515145586091885875001128139736551272052198636130933419786594101454505756250291,31485188106226784243489632732221731367670818963238139394966452054415311943412,14996084986410689470030755439184621943078832966747692138494574916982494216288905,3130832101096604861609939692911077751089498980517930734015179934986527153415048966,3130832212639311576876867533379938036978141337989569708382260698904857723109282418,3138112267269586661821934102503753873671953226185075915271430461372322218282903238,348954971422312272115653333425362087705249002295163363462135031871655645315142167131,23608750851453546747078782630955844505673775416507641858973557973646518428461677952520,1068514526410873386083408896733158173180899144002553936016784882217227654520172482724253,5030719710821542518612808041999207379644499119279786951234492749799878918468238566,5030719822364249233879735882468067665533141476751422755997925071420449329572604258,37847146744244672312908075267867560041091713114334821945115417185714933848808154180792,37847147583398730653746885482219482130385919799514931627354443172325708370790617252212,5038028867476471585856650660791832931708153027528760985972176244165288435995088038,560223805325893043276296259634736139961711607463799494185158585757421016475747287371,55707479986337132326052076427927544838972110233394669117678360587964913754419122295275974,1516085422659527053394053178427917563907169272052204360184996158801820783204177006250291,31485188106226784243489632732221731367670818963238139394966452162686472468212,14996084986410689470030755439181855687751606856409647251640947827096965129927305,14996221209354494472894634213805369782487681340816290947863371882428492951637725,14996221743627583808699977098706974816579180564920731500824839119879179671867977,3138112267269586661821934102503793411174344896596496476651984948259360495380784838,348954971422312272115653333425362280509524972864782471907182992425694478408736483931,23608747548526525322415665560642757375581607297722324899628869628151884670380837453320,1068514376922855200390413448824971361039608342856086530609094375794945252277233501143453,5030719710821542518612808041999207379644499119279786951234492749799951099241921766,5030719822364249233879735882468041307198213696477142381744222080162411781378402658,37847143441317650888244958197554472910999544995549504985770728840220300090727313681592,37847144280471709229083768411906393855757432896894602808357611512932373776619389911412,5038028867476471585856650660791872469210544697940181547352730731052326713092969638,560223805325893043276296259634736332765987578033418602630206546311459885659728445771,55707475131788905159260570678901241454613192659193613326226489055468077625361134319043014,1516085290542446196407528494582340837295591272052204506955613152109888106520423725000291,31485188106226784243489460177807975663340301925667799738890381457686463559412,14996084986410689424065361851981773778953913368389342909023561131252204453984905,3130832101096604861609939914020816992946530051059638340957425745475905888753340166,3130832212639311573167261899525365627445982943000766758462956642783144596884591218,3138224660052048409130438734913653091747295387328107999080705865033043298311268038,348967469387795223407113996885688542805264048974545944963595591068446163200814000731,23609596400771031478062602472828766776843141043049328052902677879108500050012729523720,1068552795343528924018589155258297944249285452883931886153943370315174959051530447421853,5001947158510346371566124149316054933959164346665866783220756915974260444426894566,5001947270053053083123446134820603568458617238606992031122794378014923654700591458,37630686118962805081518557722937309195496612715279038154091999680255317446849153707192,37630686958116863416634686343370056225492558683889654332331025821873123153492349092212,5009368707947737186118471621628318945955191486600341366000764526009604913634972838,557036824127644297384683139701808244577368225141346536539321510620846513843376292171,55390575078060732892044122533945736000089418992002003886121242818745944548868438931538374,1507460819620885686174919639112950159821921272052433322347505954204199500001052006250291,31485188106226784243489460177807975663340301925667799738890381565957624084212,14996084986410689424065361851979007523626687258051298022169934041366675367623305,14996221209354494472894634213805369782487681340816290948018381278832745735048925,14996221743627583762734591484959864976658312402313271609504427996839881860616777,3138224660052048409130438734913692629249687057739528560461260351920081575409149638,348967469387795223407113996885688735609540019544165053408643551622484996294408317531,23609593097844010053399485345288863707559222331281403927863054493613866291931889024520,1068552645855510738325593706735199403691917063992678138288270396473527371507655990641053,5001947158510346371566124149316054933959164346665866783220756915974332625200577766,5001947270053053083123446134820577210123689458332711656869091386756886106506389858,37630682816035783656855440595397406126212694003511114029052376294760683688768313207992,37630683655189841991971569215830152011672321188286718347639259122479788559321121751412,5009368707947737186118471621628358483457583157011761927381319012896643190732854438,557036824127644297384683139701808437381644195710965644984369471174885383027357450571,55390570223512505725252616779542922789391878321840861884895837503565843175277344021545414,1507460687503804829188394888729581589218791272052433469118122947512266823317298725000291,31485188106226784243489632732221731367670818963238139549973483239076044257012,14996084986410689424065369825437512103157964804140232247174159063504012302842505,3130832101096604861609939692911077751089498980517930734015334942017711814147362566,3130832212639311573167261678415626385588951872459059151520865836959730930227516018,3138112267269586658112328247539442222282763760654565358409725585364826103936509638,348954971422312271937018225490148395048016387259917463534046153538568772537933539931,23608750851453546764246827412713369683568557566216122370973557663632456059140213325320,1068514526410873386610656056801343349653505999816057580951321197158071267834491290583453,5001947158510346371566123707096576450245102205582451569336575318518750663419329766,5001947270053053083123445692601125084744555097523576817238612778194194281641929058,37630686118962805081518557837390941073880113901244252485481869760250587007665051511992,37630686958116863416634686457823688103876059869854868663720895901868392714308246897012,5009256315165275435100360470924890350919566648300915047212553936876664066599785638,557024326162161345914587355856880283851948656170463209168098037914681381762456944971,55389332313714578193402484321321527599232522504456353416392799188735072901388516453253574,1507426997648186297606881098086055583468641272052439193172185686527493505066969975000291,31485188106226784243489632732221731367670818963238139549973483347347204781812,14996084986410689424065369825434745847830738693802187360320531973618483216480905,14996221209354494472894634213805369782487681340816290948018378913613153683951325,14996221743627583762734591484959864976658312402313271609504423266400697758421577,3138112267269586658112328247539481759785155431065985919790280072251864381034391238,348954971422312271937018225490148587852292357829536571979094114092607605631527856731,23608747548526525339583710342400282553476389447430805411628869318137822301059372826120,1068514376922855200917660608893156537512215198669590175543630690735788865591552309002653,5001947158510346371566123707096576450245102205582451569336575318518822844193012966,5001947270053053083123445692601098726409627317249296442984909786936156733447727458,37630682816035783656855440767077853943787945782458935526137181414755953249584211012792,37630683655189841991971569387510599829247572967234539844724064242475058120137019556212,5009256315165275435100360470924929888421958318712335608593108423763702343697667238,557024326162161345914587355856880476656224626740082317613145998468720250946438103371,55389327459166351026610978572295224214873604930255297624940927656238236772330528477020614,7220352025421737298061670393933798413922685951315276808609259425404578383216693750250],
    [31485188106226783953434463350837603321234094555565513896178257347618105455796,14996084986416097205679144888526928177245702100014872585271694203543356718626889,942150514725657959210424278520233280844451042580523067798308335884611263749091922627371,942150548292112930034649757712260643212385153921176457196270837710769395953276422234941,944375131966017127420404307684806178074896042580836178447894304362351521149407625752371,944375165532472098244629786876833540442830153921489567845857050789922966975014625359941,55521141629278353817876711747779688075822621559751250400487368694789759775262804025726702034,55521143602679199963159026565192979689192762463899113157490713253374926054945895065942778304,5030719710821542514902282149191452265742189017568860591379980168417302235189590130,1513877179330272428471008604962382541589198153921802678510729912988937315302651344109941,1513885869753287974144323090588486175778155497696853487419147733920670629967031340984941,89002658313925011869598389051354420812719341582098471022486100336408206804396645099878244800,1516110486993647142354303119753059073008600497696861315185387621618381590492347044109941,89133445480704762138724941195517778757007569175274661187803076337663867666439522133710450112,89133956398171237066757809174162988715184498754394438879966324341957563001244840413765865664,1698144997938345940481369051250799958014228983523135153364130504803290779435174909386781227328333,31485188106226783953434463350940337763961303828707135296748275257647864738996,14996084986416097205679144888525545049582089044845850141844880658546456595183689,4512761168631320074774813728524691349597129380282625268987619026701113654703797627330,4512761329409906987381781102681689151931238981502979412471666263015491242179390984900,944375131966017127420404307684810144036343042580836178447894304362351524227213563252371,944375165532472098244629786876829574481383153921489567845857050789922963897208687859941,55521133862001190351010298575490585411592128977964036352778625214709904520038364632057029074,55521135835402036496292613392903410700372312911155833407444832593574509165369471803770480064,5030719710821542514902282149191465444909652907706000778506831664046339054480111730,1513877179330272428471008604962378575627751153921802678510729912988937312224845406609941,1513885737636207117157798340205125537097919497696859358243827466243363505677490247234941,89002650546647848402731975879064851823898892029355191272440219676607789914820221837705946560,1516110486993647142354303119753063038970047497696861315185387621618381592031250012859941,89133445480704762138724941195517545594712590689796628336634507747803586849246932555071366592,89133948630894073599891396001873886050954006172606888310180983592234794422376308446462794944,1698144849959246798943784437076568696128251704616772635561142444525114658727822335139993660334029,31485188106226783953434635905251359025564611593135853707261359129007686153396,14996084986416097205679152861982666501449753535765761923422292135795164567484489,942150514725657959210424145444649592861347042580523067798308335884010129776923953877371,942150548292112930034649624636676955229281153921176457196270837709567128008940484734941,4523255387184596160407114220750276967388609868776850115350931255643632843743563252330,4523255547963183073014081594908107209405301575872219517624285593972462641518531609900,55519153206324506233404846203365950945088413870860046777867560418111908682971390710113866194,55519155179725352378687161020779242558458554775007909534870904976697074962654481750329942464,5030719710821542514902282370301191507599220088110568198322070971875496309795567730,1513877179330272428471008671500174385580750153921802678510729912989538449274819312859941,1513885869753287974144322957512902487795051497696853487419147733920069495994863372234941,89002658313925011869598381227726048993186905941300169167200297654228929813919865837164716480,1516076665020947752669945872409855458550744497696867186010067353942276729530432981609941,89131457057750914554253087386546599355572014947567449465048081298538343360089234297504902592,89131967975217389482285943629749251584450291065489774374282625279563178964517535703838789824,1698107115288965705589535513993183462177774454212461891765604397924790413722180600159230154874829,31485188106226783953434635905354093468291820866277475107831377039037445436596,14996084986416097205679152861981283373786140480596739479995478590798264444041289,4512761168631320074774811329100134055093864183363184045843087776099979682535828877330,4512761329409906987381778703257131857427973784583538189327135011813223297843453484900,4523255387184596160407114220750693187229900921714357744745462505643635921549500752330,4523255547963183073014081594907690989564010522934711888229754343972459563712594109900,265928505977180007177069671403794062630762049862505182733206834587582057725167584220193193,265928515429491838472925055943072737535975131903406233176281284836759837441914605917644183,5030719710821542514902282370301204686766683978247708385448922467504533129086089330,1513877179330272428471008671500170419619303153921802678510729912989538446197013375359941,1513885737636207117157798273667333693106367497696859358243827466242762371705322278484941,89002650546647848402731971967250665914132674208956040344797318335518095664243680186000418240,1516076665020947752669945872409859424512191497696867186010067353942276731069335950359941,89131457057750914554253087386546366193277036462089416613879512708678062542896644718865819072,89131960207940226015419534369274334829986016304101374732140185870929993125549241347543719104,1698106967309866564051950974345292262250081446106010853765426777710271393621697861335858907880525,31485188106226784243259617565538688126938670299437641768585175097773274428596,14996084986416097297609916116021147857087438425229792367912525910500320545519689,942150514725657960326743184449917850923683042580523067798307866248695507523505985127371,942150548292112932267287569571629783370849153921176457196270368074853639727690484734941,944375131966017125187766495825437037916432042580836178447893599908477886811028719502371,944375165532472097128310880947148970363598153921489567845856111518091454523842750359941,55521141629278353686618008650035079384070850037091919747155069110245171383385153198817251794,55521143602679199897529675016320675343316876702569447830824563180159957722375639322897965504,5001947158510346371565203669253132987731981569402035766343457599081300773022447730,7209775498873262019765530721201616746971392919677599698488828364599165278237281609900,1505227444741947220589788822105993335498091497697088320406337496464301229942617278484941,88493622037722569690210956346624792131216820642334477909129777805339028047333458658498732480,1507452061982306385450812133481512522490840497697096148172577149344054312355140012859941,88624409204502319762449453844171237037877390951521672094448304804368038503735099891420212672,88624920121968794690482321822816446996054320530641449786611552808661733838540418171475628224,1688447039696673152825758965490500889843446766817882427447331824192706477002354042075269644615629,31485188106226784243259617565641422569665879572579263169155193007803033711796,14996084986416097297609916116019764729423825370060769924485712365503420422076489,4512761168631320088607018815840601067307595771965250085881680640785357429117860127330,4512761329409907015046191277313508587352171764868229046260259127099735016593453484900,944375131966017125187766495825441003877879042580836178447893599908477889888834657002371,944375165532472097128310880947145004402151153921489567845856111518091451446036812859941,55521133862001190219751595477745976719840357455304705699446325630165316128160713805147578834,55521135835402036430663261844031106354496427149826168080778682520359540832799216060725667264,5001947158510346371565203669253146166899445459539175953470309094710337592312969330,7209775498873262019765530721201200527130101866740092069094297114599162200431344109900,1505227312624866363603264071722632696817855497697094191231017228786994105653076184734941,423871341054665434205237099777627496275706312341044251381431247973422733907669400806434199,1507452061982306385450812133481516488452287497697096148172577149344054313894042981609941,88624409204502319762449453844171003875582412466043639243279736214507757686542510312781129152,88624912354691631223615908650527344331823827948853899216826212058938965259671886204172557504,1688446891717574011288174351316269627957469487911519909644343763914530356295001467828482077621325,31485188106226784243259790119952443831269187337007981579668276879162855126196,14996084986416097297609924089476886181291489860980681706063123842752128394377289,942150514725657960326743051374334162940579042580523067798307866248094373551338016377371,942150548292112932267287436496046095387745153921176457196270368073651371783354547234941,4523255387184596146574909133434367249678143477094225298455695551769998505364657002330,4523255547963183073014081594908107209405301575872219517623346322140950190346656609900,55519153206324506167775494654493646599212528109530381451201410438544498395944945076932415954,55519155179725352378687161020779242558458554775007909534870904508459284734935431201013129664,5001947158510346371565203890362872229589012639943743373285548402539494847628425330,7209775498873262019765533120626174041474658116597040921633359615200299250405250359900,1505227444741947220589788689030409647514987497697088320406337496463700095970449309734941,88493622037722569690210948522996420311684385001536176053843975123159751056856679395785204160,1507418240009606996882773792067993478112216497697102018997256881667949451393225950359941,424488305216971787393736419090375555317015968200166838830499386642890539662048250542665111,88622931699014947171639807827275014211195998603066450607594003351244527906664318655276552384,1688409157047292919184269933141811912207604845184740554008808746241021297602142839906283692162125,31485188106226784243259790120055178273996396610149602980238294789192614409396,14996084986416097297609924089475503053627876805811659262636310297755228270934089,4512761168631320088607016416416043772804330575045808862737149390184223456949891377330,4512761329409907015046188877888951292848906567948787823115727875897467072257515984900,4523255387184596146574909133434783469519434530031732927850226801770001583170594502330,4523255547963183073014081594907690989564010522934711888228815072140947112540719109900,265928505977180006363862401017622903365580083046448215576594737863580634882264825150742953,265928515429491838472925055943072737535975131903406233176280816598969609722864056600831383,5001947158510346371565203890362885408756476530080883560412399898168531666918946930,7209775498873262019765533120625757821633367063659533292238828365200296172599312859900,1505227312624866363603264005184840852826303497697094191231017228786392971680908215984941,423871341054665434205236958713387744344779422552139687970314861369207779978208717292905879,1507418240009606996882773792067997444073663497697102018997256881667949452932128919109941,424488305216971787393736419090351085393465800392658862596009521144257264292062066975581591,88622923931737783704773398566800097456731723841678050965451563942611342067696024298981481664,8087229760278068040004403975869315213662283019784068549631345618781720759906688718051005167780],
    [31485188106226784243489460177807975663340301925667164675651409225686882912244,14996084986416097251664065472153850053006157097169399846898094692327466456697737,3130832101096604861609939914020816992946530051059638340322362506503673889172692998,3130832212640284027793220001133725099954775344646589116769482025511942136652424050,3138224660052048416549650444842276394525674318389129112168896727695648442376200198,3138224771595727582732930531955184501533919611976079888616181585014857008171246450,944383856038434094739889788155685370245795100293396980913199036685670573464264416323621,944383889604889065564115267347712732613729211634046554275119957104117832697012847181191,5030719710821542518612807820724992118187728396979320582395790994803694115858860978,1513877179330272429587604308122382756564917159532745494625132053895563506441971030769441,5030748701303489785644656472144420031382990200646339983440463006698897995886420850,1513885903336098126331293163328996032433249211634359664939992574701092686182120269056191,5038141260258933340584367002965879432962134467974816278899053349822846153027412850,1516110520626400746352164322740305135534336213237494018585138957000843141549965269056191,1516119211066064109673788600223938265179499555409416393596629614927075093490797584681191,89133958376448576615321787197377840735220018032082475591733185331057915480605095922293337168,31485188106226784243489460177807975663340301925667164675651409333958043437044,14996084986416097251664065472151083797678930986831354960044467602441937370336137,14996221209354494472894634213805369782487681340816290312955142306600746154401757,14996221743632991590333295105131941250710556131093328547378961557915143863329609,3138224660052048416549650444842315932028065988800549673549451214582722809860923398,3138224771595727582732930531955197680701383502113220075743033080643821646688084850,944383723921353237753365037772324731565559100293402851737878769008363449174723322573621,944383757487808208577590516964344162010599211634052425099799689426810705329665815931191,5030719710821542518612807820724992118187728396979320582395790994803766296632544178,1513877179330272429587604308122374824642023159532745494625132053895563504903068062019441,5030748262269183294429971766308455601420075690951816143274700982308590012546081650,1513885771219017269344768412945627461830119211634365535764672307023785558814773237806191,5038141260258933340584367002965918970464526138386236840279607836709884430125294450,1516110520626400746352164322740309101495783213237494018585138957000843140011062300306191,1516119078948983252687263849840577626499263555409416540367246608235142418345947272181191,89133950609171413148455374025088271746399568479338859319610707401614585267417775375263182928,31485188106226784243489632732221731367670818963237504486734511007076463609844,14996084986416097251664073445609588377210208532920289185048692624579274305555337,3130832101096604861609939692911077751089498980517930733380271703045479814566715398,3130832212640284027793219780023985858097744274104881509827391219688528469995348850,3138112267269586661821934102503753873671953226185075914636366579051119794387361798,3138112378813265828005214189616661980680198519772026691083651438735547952233505650,944350034065734705055532341199106223813283100293631813900388329593986551186432385073621,944350067632189675879757820391133586181217211634281387262309250012433810419180815931191,5030719710821542518612808041834731360044759467521028189337881798261888190464838578,1513877179330272429587604374660174600556469159532745494625132053896164640414138999519441,5030748701303489785644656251034680789525959130104632376498372203240703921280443250,1513885903336098126331293096791204188441697211634359664939992574699890418237784331556191,5038028867476471585856650660627356912108413375770002224075565292627297707991688050,1516076698653701356667807075397101521076480213237499889409818689324738280588051206556191,1516085389093364719989431153267359118746987555409422264421309347250369098556715553431191,89131969953494729030849921652964103604485810343177811086049486268663531443877791212366261328,31485188106226784243489632732221731367670818963237504486734511115347624134644,14996084986416097251664073445606822121882982422582244298195065534693745219193737,14996221209354494472894634213805369782487681340816290312955139941381154103304157,14996221743632991590333295105131941250710556131093328547378956827475959761134409,3138112267269586661821934102503793411174344896596496476016921065938194161872084998,3138112378813265828005214189616675159847662409909166878210502934364512590750344050,4523296541381547239329671972561522674887127040858811877510994045585676896891291323580,4523296702160134151936639346718520477221236642075349984953459874189183051833784681150,5030719710821542518612808041834731360044759467521028189337881798261960371238521778,1513877179330272429587604374660166668633575159532745494625132053896164638875236030769441,5030748262269183294429971766308455601420075690951816143274700979943370420494984050,1513885771219017269344768412945627461830119211634365535764672307022583290870437300306191,5038028867476471585856650660627396449610805046181422785456119779514335985089569650,1516076698653701356667807075397105487037927213237499889409818689324738279049148237806191,1516085256976283863002906469421790324058303555409422411191926340558436423411865240931191,89131962186217565563983512392488720525431578610833345741569909680309783970590708276344107088,31485188106226784243489460177807975663340301925667164520644378041026150598644,14996084986416097297629451085900959892927025259776859738218510545805948370144137,3130832101096604861609939914020816992946530051059638340322207499472489228440379398,3130832212640284031502825856098036751343964810177099673630876887457068929534190450,3138224660052048409130438734913653091747295387328107998445486975680656213683412998,3138224771595727579023324676990872850144730146445569331754166694944991572360225650,944383856038434092507251976296316230087331100293396980913198332231796939125885510073621,944383889604889064447796361418028162534497211634046554275119017832286320245840972181191,5001947158510346371566123485822361188788331483281985200497873563522565860809952178,7209775498873262019771409312366340609727782499966477161806304186839484530349937019400,5001976148992293638597972137241789101983593286949004601542545575417769740837512050,1505227478324757371660439988916818622073953211634594497927182572062681164270499175306191,5009368707947737186118470958134625200784358623216459783277881173557910330018030450,1507452095615059989448673336468758585016576213237728851572328484726515863412758237806191,1507460786054723352770297613952391714661739555409651226583819142652747815353590553431191,88624922100246134239046299846031299016089839808329486498378413797762086317900673680003099728,31485188106226784243489460177807975663340301925667164520644378149297311123444,14996084986416097297629451085898193637599799149438814851364883455920419283782537,14996221209354494472894634213805369782487681340816290312800135275416085422088157,14996221743632991636298680718879051090631424293700788438699377411393625776776009,3138224660052048409130438734913692629249687057739528559826041462567730581168136198,3138224771595727579023324676990886029312194036582709518881018190573956210877064050,944383723921353235520727225912955591407095100293402851737878064554489814836344416323621,944383757487808207461271611034659591931367211634052425099798750154979192878493940931191,5001947158510346371566123485822361188788331483281985200497873563522638041583635378,7209775498873262019771409312365508170045200394091461903017241686839482991446968269400,5001975709957987147383287431405824672020678777254480761376783551027461757497172850,7209816652751250748962767453334734538031407104013321413376586611936536903152144056150,5009368707947737186118470958134664738286750293627880344658435660444948607115912050,1507452095615059989448673336468762550978023213237728851572328484726515861873855269056191,1507460653937642495783772863569031075981503555409651373354436135960815140208740240931191,88624914332968970772179886673741730027269390255585870226255935868318756104713353132972945488,31485188106226784243489632732221731367670818963237504331727479822415731296244,14996084986416097297629459059356698217131076695527749076369108478057756219001737,3130832101096604861609939692911077751089498980517930733380116696014295153834401798,3130832212640284031502825634988297509486933739635392066688786081633655262877115250,3138112267269586658112328247539442222282763760654565357774506696012439019308654598,3138112378813265828005214189616661980680198519772026691083186417641993970036564850,944350034065734703939213435269421653734051100293631813900387625140112916848053478823621,944350067632189675879757820391133586181217211634281387262308310740602297968008940931191,5001947158510346371566123706932100430645362553823692807439964366980759935415929778,7209775498873262019771411711790897904231047696885918384950835437440618502517905769400,5001976148992293638597971916132049860126562216407296994600454771959575666231534450,1505227478324757371660439922379026778082401211634594497927182572061478896326163237806191,5009256315165275435100360470760414331319826996542156285315942985338673338596385650,1507418273642360600880634995055239540637952213237734722397008217050411002450844175306191,1507426964082023964202259072925497138308459555409657097408498874976041820419508522181191,88622933677292286720203785850489866231231517880754487319360864340344880386024574163804023888,31485188106226784243489632732221731367670818963237504331727479930686891821044,14996084986416097297629459059353931961803850585189704189515481388172227132640137,14996221209354494472894634213805369782487681340816290312800132910196493370990557,14996221743632991636298680718879051090631424293700788438699372680954441674580809,3138112267269586658112328247539481759785155431065985919155061182899513386793377798,3138112378813265828005214189616675159847662409909166878210037913270958608553403250,4523296541381547225497466885245612957176660649176187060615758341712042558512385073580,4523296702160134151936639346718520477221236642075349984952520602357670600661909681150,5001947158510346371566123706932100430645362553823692807439964366980832116189612978,7209775498873262019771411711790065464548465591010903126161772937440616963614937019400,5001975709957987147383287431405824672020678777254480761376783548662242165446075250,7209816652751250748962767453334734538031407104013321413376586610734268958816206556150,5009256315165275435100360470760453868822218666953576846696497472225711615694267250,1507418273642360600880634995055243506599399213237734722397008217050411000911941206556191,1507426831964943107215734389079928343619775555409657244179115868284109145274658209681191,424490724707715039228336350420775752778990431113989091301035445004688839342786221189869607]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
def transitionForest4 (i mask : ℕ) : ComponentForest (Fin 40) :=
  fastDenseForest 4 (states4.getD i []) mask
    ((denseData4.getD i []).getD mask 0)


end OMA.S_oeis_a400778

/- Source: DenseForestRow4_0.lean -/
namespace OMA.S_oeis_a400778
open A400778Research

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def old_state_edges_4_0 :
    ∀ a b : Fin 40, stateOldGraph 4 (states4.getD 0 []) a b ↔
      (a = b ∧ a.val < 8) ∨
        edgeRelation (stateEdges 4 (states4.getD 0 [])) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def transition_forests_4_0 :
    ∀ mask : Fin 128,
      validListForest (transitionEdges 4 (states4.getD 0 []) mask.val)
          (transitionForest4 0 mask.val) ∧
        outcomeCheck (n := 4) (transitionForest4 0 mask.val)
          (((tags4.getD 0 []).getD mask.val none).map
            (fun j => states4.getD j [])) := by
  intro mask
  fin_cases mask <;> decide +kernel


end OMA.S_oeis_a400778

/- Source: DenseForestRow4_1.lean -/
namespace OMA.S_oeis_a400778
open A400778Research

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def old_state_edges_4_1 :
    ∀ a b : Fin 40, stateOldGraph 4 (states4.getD 1 []) a b ↔
      (a = b ∧ a.val < 8) ∨
        edgeRelation (stateEdges 4 (states4.getD 1 [])) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def transition_forests_4_1 :
    ∀ mask : Fin 128,
      validListForest (transitionEdges 4 (states4.getD 1 []) mask.val)
          (transitionForest4 1 mask.val) ∧
        outcomeCheck (n := 4) (transitionForest4 1 mask.val)
          (((tags4.getD 1 []).getD mask.val none).map
            (fun j => states4.getD j [])) := by
  intro mask
  fin_cases mask <;> decide +kernel


end OMA.S_oeis_a400778

/- Source: DenseForestRow4_2.lean -/
namespace OMA.S_oeis_a400778
open A400778Research

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def old_state_edges_4_2 :
    ∀ a b : Fin 40, stateOldGraph 4 (states4.getD 2 []) a b ↔
      (a = b ∧ a.val < 8) ∨
        edgeRelation (stateEdges 4 (states4.getD 2 [])) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def transition_forests_4_2 :
    ∀ mask : Fin 128,
      validListForest (transitionEdges 4 (states4.getD 2 []) mask.val)
          (transitionForest4 2 mask.val) ∧
        outcomeCheck (n := 4) (transitionForest4 2 mask.val)
          (((tags4.getD 2 []).getD mask.val none).map
            (fun j => states4.getD j [])) := by
  intro mask
  fin_cases mask <;> decide +kernel


end OMA.S_oeis_a400778

/- Source: DenseForestRow4_3.lean -/
namespace OMA.S_oeis_a400778
open A400778Research

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def old_state_edges_4_3 :
    ∀ a b : Fin 40, stateOldGraph 4 (states4.getD 3 []) a b ↔
      (a = b ∧ a.val < 8) ∨
        edgeRelation (stateEdges 4 (states4.getD 3 [])) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def transition_forests_4_3 :
    ∀ mask : Fin 128,
      validListForest (transitionEdges 4 (states4.getD 3 []) mask.val)
          (transitionForest4 3 mask.val) ∧
        outcomeCheck (n := 4) (transitionForest4 3 mask.val)
          (((tags4.getD 3 []).getD mask.val none).map
            (fun j => states4.getD j [])) := by
  intro mask
  fin_cases mask <;> decide +kernel


end OMA.S_oeis_a400778

/- Source: DenseForestRow4_4.lean -/
namespace OMA.S_oeis_a400778
open A400778Research

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def old_state_edges_4_4 :
    ∀ a b : Fin 40, stateOldGraph 4 (states4.getD 4 []) a b ↔
      (a = b ∧ a.val < 8) ∨
        edgeRelation (stateEdges 4 (states4.getD 4 [])) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def transition_forests_4_4 :
    ∀ mask : Fin 128,
      validListForest (transitionEdges 4 (states4.getD 4 []) mask.val)
          (transitionForest4 4 mask.val) ∧
        outcomeCheck (n := 4) (transitionForest4 4 mask.val)
          (((tags4.getD 4 []).getD mask.val none).map
            (fun j => states4.getD j [])) := by
  intro mask
  fin_cases mask <;> decide +kernel


end OMA.S_oeis_a400778

/- Source: DenseForestRow4_5.lean -/
namespace OMA.S_oeis_a400778
open A400778Research

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def old_state_edges_4_5 :
    ∀ a b : Fin 40, stateOldGraph 4 (states4.getD 5 []) a b ↔
      (a = b ∧ a.val < 8) ∨
        edgeRelation (stateEdges 4 (states4.getD 5 [])) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def transition_forests_4_5 :
    ∀ mask : Fin 128,
      validListForest (transitionEdges 4 (states4.getD 5 []) mask.val)
          (transitionForest4 5 mask.val) ∧
        outcomeCheck (n := 4) (transitionForest4 5 mask.val)
          (((tags4.getD 5 []).getD mask.val none).map
            (fun j => states4.getD j [])) := by
  intro mask
  fin_cases mask <;> decide +kernel


end OMA.S_oeis_a400778

/- Source: DenseForestRow4_6.lean -/
namespace OMA.S_oeis_a400778
open A400778Research

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def old_state_edges_4_6 :
    ∀ a b : Fin 40, stateOldGraph 4 (states4.getD 6 []) a b ↔
      (a = b ∧ a.val < 8) ∨
        edgeRelation (stateEdges 4 (states4.getD 6 [])) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def transition_forests_4_6 :
    ∀ mask : Fin 128,
      validListForest (transitionEdges 4 (states4.getD 6 []) mask.val)
          (transitionForest4 6 mask.val) ∧
        outcomeCheck (n := 4) (transitionForest4 6 mask.val)
          (((tags4.getD 6 []).getD mask.val none).map
            (fun j => states4.getD j [])) := by
  intro mask
  fin_cases mask <;> decide +kernel


end OMA.S_oeis_a400778

/- Source: DenseForestRow4_7.lean -/
namespace OMA.S_oeis_a400778
open A400778Research

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def old_state_edges_4_7 :
    ∀ a b : Fin 40, stateOldGraph 4 (states4.getD 7 []) a b ↔
      (a = b ∧ a.val < 8) ∨
        edgeRelation (stateEdges 4 (states4.getD 7 [])) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def transition_forests_4_7 :
    ∀ mask : Fin 128,
      validListForest (transitionEdges 4 (states4.getD 7 []) mask.val)
          (transitionForest4 7 mask.val) ∧
        outcomeCheck (n := 4) (transitionForest4 7 mask.val)
          (((tags4.getD 7 []).getD mask.val none).map
            (fun j => states4.getD j [])) := by
  intro mask
  fin_cases mask <;> decide +kernel


end OMA.S_oeis_a400778

/- Source: DenseForestRow4_8.lean -/
namespace OMA.S_oeis_a400778
open A400778Research

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def old_state_edges_4_8 :
    ∀ a b : Fin 40, stateOldGraph 4 (states4.getD 8 []) a b ↔
      (a = b ∧ a.val < 8) ∨
        edgeRelation (stateEdges 4 (states4.getD 8 [])) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def transition_forests_4_8 :
    ∀ mask : Fin 128,
      validListForest (transitionEdges 4 (states4.getD 8 []) mask.val)
          (transitionForest4 8 mask.val) ∧
        outcomeCheck (n := 4) (transitionForest4 8 mask.val)
          (((tags4.getD 8 []).getD mask.val none).map
            (fun j => states4.getD j [])) := by
  intro mask
  fin_cases mask <;> decide +kernel


end OMA.S_oeis_a400778

/- Source: DenseForestRow4_9.lean -/
namespace OMA.S_oeis_a400778
open A400778Research

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def old_state_edges_4_9 :
    ∀ a b : Fin 40, stateOldGraph 4 (states4.getD 9 []) a b ↔
      (a = b ∧ a.val < 8) ∨
        edgeRelation (stateEdges 4 (states4.getD 9 [])) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def transition_forests_4_9 :
    ∀ mask : Fin 128,
      validListForest (transitionEdges 4 (states4.getD 9 []) mask.val)
          (transitionForest4 9 mask.val) ∧
        outcomeCheck (n := 4) (transitionForest4 9 mask.val)
          (((tags4.getD 9 []).getD mask.val none).map
            (fun j => states4.getD j [])) := by
  intro mask
  fin_cases mask <;> decide +kernel


end OMA.S_oeis_a400778

/- Source: DenseForestRow4_10.lean -/
namespace OMA.S_oeis_a400778
open A400778Research

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def old_state_edges_4_10 :
    ∀ a b : Fin 40, stateOldGraph 4 (states4.getD 10 []) a b ↔
      (a = b ∧ a.val < 8) ∨
        edgeRelation (stateEdges 4 (states4.getD 10 [])) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def transition_forests_4_10 :
    ∀ mask : Fin 128,
      validListForest (transitionEdges 4 (states4.getD 10 []) mask.val)
          (transitionForest4 10 mask.val) ∧
        outcomeCheck (n := 4) (transitionForest4 10 mask.val)
          (((tags4.getD 10 []).getD mask.val none).map
            (fun j => states4.getD j [])) := by
  intro mask
  fin_cases mask <;> decide +kernel


end OMA.S_oeis_a400778

/- Source: DenseForestRow4_11.lean -/
namespace OMA.S_oeis_a400778
open A400778Research

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def old_state_edges_4_11 :
    ∀ a b : Fin 40, stateOldGraph 4 (states4.getD 11 []) a b ↔
      (a = b ∧ a.val < 8) ∨
        edgeRelation (stateEdges 4 (states4.getD 11 [])) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def transition_forests_4_11 :
    ∀ mask : Fin 128,
      validListForest (transitionEdges 4 (states4.getD 11 []) mask.val)
          (transitionForest4 11 mask.val) ∧
        outcomeCheck (n := 4) (transitionForest4 11 mask.val)
          (((tags4.getD 11 []).getD mask.val none).map
            (fun j => states4.getD j [])) := by
  intro mask
  fin_cases mask <;> decide +kernel


end OMA.S_oeis_a400778

/- Source: DenseForestRow4_12.lean -/
namespace OMA.S_oeis_a400778
open A400778Research

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def old_state_edges_4_12 :
    ∀ a b : Fin 40, stateOldGraph 4 (states4.getD 12 []) a b ↔
      (a = b ∧ a.val < 8) ∨
        edgeRelation (stateEdges 4 (states4.getD 12 [])) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def transition_forests_4_12 :
    ∀ mask : Fin 128,
      validListForest (transitionEdges 4 (states4.getD 12 []) mask.val)
          (transitionForest4 12 mask.val) ∧
        outcomeCheck (n := 4) (transitionForest4 12 mask.val)
          (((tags4.getD 12 []).getD mask.val none).map
            (fun j => states4.getD j [])) := by
  intro mask
  fin_cases mask <;> decide +kernel


end OMA.S_oeis_a400778

/- Source: DenseForestRow4_13.lean -/
namespace OMA.S_oeis_a400778
open A400778Research

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def old_state_edges_4_13 :
    ∀ a b : Fin 40, stateOldGraph 4 (states4.getD 13 []) a b ↔
      (a = b ∧ a.val < 8) ∨
        edgeRelation (stateEdges 4 (states4.getD 13 [])) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def transition_forests_4_13 :
    ∀ mask : Fin 128,
      validListForest (transitionEdges 4 (states4.getD 13 []) mask.val)
          (transitionForest4 13 mask.val) ∧
        outcomeCheck (n := 4) (transitionForest4 13 mask.val)
          (((tags4.getD 13 []).getD mask.val none).map
            (fun j => states4.getD j [])) := by
  intro mask
  fin_cases mask <;> decide +kernel


end OMA.S_oeis_a400778

/- Source: DenseForestRow4_14.lean -/
namespace OMA.S_oeis_a400778
open A400778Research

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def old_state_edges_4_14 :
    ∀ a b : Fin 40, stateOldGraph 4 (states4.getD 14 []) a b ↔
      (a = b ∧ a.val < 8) ∨
        edgeRelation (stateEdges 4 (states4.getD 14 [])) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def transition_forests_4_14 :
    ∀ mask : Fin 128,
      validListForest (transitionEdges 4 (states4.getD 14 []) mask.val)
          (transitionForest4 14 mask.val) ∧
        outcomeCheck (n := 4) (transitionForest4 14 mask.val)
          (((tags4.getD 14 []).getD mask.val none).map
            (fun j => states4.getD j [])) := by
  intro mask
  fin_cases mask <;> decide +kernel


end OMA.S_oeis_a400778

/- Source: DenseForestRow4_15.lean -/
namespace OMA.S_oeis_a400778
open A400778Research

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def old_state_edges_4_15 :
    ∀ a b : Fin 40, stateOldGraph 4 (states4.getD 15 []) a b ↔
      (a = b ∧ a.val < 8) ∨
        edgeRelation (stateEdges 4 (states4.getD 15 [])) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def transition_forests_4_15 :
    ∀ mask : Fin 128,
      validListForest (transitionEdges 4 (states4.getD 15 []) mask.val)
          (transitionForest4 15 mask.val) ∧
        outcomeCheck (n := 4) (transitionForest4 15 mask.val)
          (((tags4.getD 15 []).getD mask.val none).map
            (fun j => states4.getD j [])) := by
  intro mask
  fin_cases mask <;> decide +kernel


end OMA.S_oeis_a400778

/- Source: DenseForestRow4_16.lean -/
namespace OMA.S_oeis_a400778
open A400778Research

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def old_state_edges_4_16 :
    ∀ a b : Fin 40, stateOldGraph 4 (states4.getD 16 []) a b ↔
      (a = b ∧ a.val < 8) ∨
        edgeRelation (stateEdges 4 (states4.getD 16 [])) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def transition_forests_4_16 :
    ∀ mask : Fin 128,
      validListForest (transitionEdges 4 (states4.getD 16 []) mask.val)
          (transitionForest4 16 mask.val) ∧
        outcomeCheck (n := 4) (transitionForest4 16 mask.val)
          (((tags4.getD 16 []).getD mask.val none).map
            (fun j => states4.getD j [])) := by
  intro mask
  fin_cases mask <;> decide +kernel


end OMA.S_oeis_a400778

/- Source: DenseForestRow4_17.lean -/
namespace OMA.S_oeis_a400778
open A400778Research

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def old_state_edges_4_17 :
    ∀ a b : Fin 40, stateOldGraph 4 (states4.getD 17 []) a b ↔
      (a = b ∧ a.val < 8) ∨
        edgeRelation (stateEdges 4 (states4.getD 17 [])) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def transition_forests_4_17 :
    ∀ mask : Fin 128,
      validListForest (transitionEdges 4 (states4.getD 17 []) mask.val)
          (transitionForest4 17 mask.val) ∧
        outcomeCheck (n := 4) (transitionForest4 17 mask.val)
          (((tags4.getD 17 []).getD mask.val none).map
            (fun j => states4.getD j [])) := by
  intro mask
  fin_cases mask <;> decide +kernel


end OMA.S_oeis_a400778

/- Source: DenseForestRow4_18.lean -/
namespace OMA.S_oeis_a400778
open A400778Research

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def old_state_edges_4_18 :
    ∀ a b : Fin 40, stateOldGraph 4 (states4.getD 18 []) a b ↔
      (a = b ∧ a.val < 8) ∨
        edgeRelation (stateEdges 4 (states4.getD 18 [])) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def transition_forests_4_18 :
    ∀ mask : Fin 128,
      validListForest (transitionEdges 4 (states4.getD 18 []) mask.val)
          (transitionForest4 18 mask.val) ∧
        outcomeCheck (n := 4) (transitionForest4 18 mask.val)
          (((tags4.getD 18 []).getD mask.val none).map
            (fun j => states4.getD j [])) := by
  intro mask
  fin_cases mask <;> decide +kernel


end OMA.S_oeis_a400778

/- Source: DenseForestRow4_19.lean -/
namespace OMA.S_oeis_a400778
open A400778Research

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def old_state_edges_4_19 :
    ∀ a b : Fin 40, stateOldGraph 4 (states4.getD 19 []) a b ↔
      (a = b ∧ a.val < 8) ∨
        edgeRelation (stateEdges 4 (states4.getD 19 [])) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def transition_forests_4_19 :
    ∀ mask : Fin 128,
      validListForest (transitionEdges 4 (states4.getD 19 []) mask.val)
          (transitionForest4 19 mask.val) ∧
        outcomeCheck (n := 4) (transitionForest4 19 mask.val)
          (((tags4.getD 19 []).getD mask.val none).map
            (fun j => states4.getD j [])) := by
  intro mask
  fin_cases mask <;> decide +kernel


end OMA.S_oeis_a400778

/- Source: DenseForestRow4_20.lean -/
namespace OMA.S_oeis_a400778
open A400778Research

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def old_state_edges_4_20 :
    ∀ a b : Fin 40, stateOldGraph 4 (states4.getD 20 []) a b ↔
      (a = b ∧ a.val < 8) ∨
        edgeRelation (stateEdges 4 (states4.getD 20 [])) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def transition_forests_4_20 :
    ∀ mask : Fin 128,
      validListForest (transitionEdges 4 (states4.getD 20 []) mask.val)
          (transitionForest4 20 mask.val) ∧
        outcomeCheck (n := 4) (transitionForest4 20 mask.val)
          (((tags4.getD 20 []).getD mask.val none).map
            (fun j => states4.getD j [])) := by
  intro mask
  fin_cases mask <;> decide +kernel


end OMA.S_oeis_a400778

/- Source: DenseForestRow4_21.lean -/
namespace OMA.S_oeis_a400778
open A400778Research

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def old_state_edges_4_21 :
    ∀ a b : Fin 40, stateOldGraph 4 (states4.getD 21 []) a b ↔
      (a = b ∧ a.val < 8) ∨
        edgeRelation (stateEdges 4 (states4.getD 21 [])) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def transition_forests_4_21 :
    ∀ mask : Fin 128,
      validListForest (transitionEdges 4 (states4.getD 21 []) mask.val)
          (transitionForest4 21 mask.val) ∧
        outcomeCheck (n := 4) (transitionForest4 21 mask.val)
          (((tags4.getD 21 []).getD mask.val none).map
            (fun j => states4.getD j [])) := by
  intro mask
  fin_cases mask <;> decide +kernel


end OMA.S_oeis_a400778

/- Source: DenseForestRow4_22.lean -/
namespace OMA.S_oeis_a400778
open A400778Research

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def old_state_edges_4_22 :
    ∀ a b : Fin 40, stateOldGraph 4 (states4.getD 22 []) a b ↔
      (a = b ∧ a.val < 8) ∨
        edgeRelation (stateEdges 4 (states4.getD 22 [])) a b := by decide +kernel

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def transition_forests_4_22 :
    ∀ mask : Fin 128,
      validListForest (transitionEdges 4 (states4.getD 22 []) mask.val)
          (transitionForest4 22 mask.val) ∧
        outcomeCheck (n := 4) (transitionForest4 22 mask.val)
          (((tags4.getD 22 []).getD mask.val none).map
            (fun j => states4.getD j [])) := by
  intro mask
  fin_cases mask <;> decide +kernel


end OMA.S_oeis_a400778

/- Source: DenseForestRow4_23.lean -/
namespace OMA.S_oeis_a400778
open A400778Research

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def old_state_edges_4_23 :
    ∀ a b : Fin 40, stateOldGraph 4 (states4.getD 23 []) a b ↔
      (a = b ∧ a.val < 8) ∨
        edgeRelation (stateEdges 4 (states4.getD 23 [])) a b := by decide +kernel


set_option maxHeartbeats 500000000 in
set_option maxRecDepth 32768 in
def transition_forests_4_23 :
    ∀ mask : Fin 128,
      validListForest (transitionEdges 4 (states4.getD 23 []) mask.val)
          (transitionForest4 23 mask.val) ∧
        outcomeCheck (n := 4) (transitionForest4 23 mask.val)
          (((tags4.getD 23 []).getD mask.val none).map
            (fun j => states4.getD j [])) := by
  intro mask
  fin_cases mask <;> decide +kernel



end OMA.S_oeis_a400778

/- Source: DenseForestCertificates4.lean -/
namespace OMA.S_oeis_a400778
open A400778Research

def old_state_edges_4 :
    ∀ i : Fin 24, ∀ a b : Fin 40,
      stateOldGraph 4 (states4.getD i.val []) a b ↔
        (a = b ∧ a.val < 8) ∨
          edgeRelation (stateEdges 4 (states4.getD i.val [])) a b := by
  intro i
  fin_cases i
  · exact old_state_edges_4_0
  · exact old_state_edges_4_1
  · exact old_state_edges_4_2
  · exact old_state_edges_4_3
  · exact old_state_edges_4_4
  · exact old_state_edges_4_5
  · exact old_state_edges_4_6
  · exact old_state_edges_4_7
  · exact old_state_edges_4_8
  · exact old_state_edges_4_9
  · exact old_state_edges_4_10
  · exact old_state_edges_4_11
  · exact old_state_edges_4_12
  · exact old_state_edges_4_13
  · exact old_state_edges_4_14
  · exact old_state_edges_4_15
  · exact old_state_edges_4_16
  · exact old_state_edges_4_17
  · exact old_state_edges_4_18
  · exact old_state_edges_4_19
  · exact old_state_edges_4_20
  · exact old_state_edges_4_21
  · exact old_state_edges_4_22
  · exact old_state_edges_4_23

def transition_forests_4 :
    ∀ i : Fin 24, ∀ mask : Fin 128,
      validListForest (transitionEdges 4 (states4.getD i.val []) mask.val)
          (transitionForest4 i.val mask.val) ∧
        outcomeCheck (n := 4) (transitionForest4 i.val mask.val)
          (((tags4.getD i.val []).getD mask.val none).map
            (fun j => states4.getD j [])) := by
  intro i
  fin_cases i
  · exact transition_forests_4_0
  · exact transition_forests_4_1
  · exact transition_forests_4_2
  · exact transition_forests_4_3
  · exact transition_forests_4_4
  · exact transition_forests_4_5
  · exact transition_forests_4_6
  · exact transition_forests_4_7
  · exact transition_forests_4_8
  · exact transition_forests_4_9
  · exact transition_forests_4_10
  · exact transition_forests_4_11
  · exact transition_forests_4_12
  · exact transition_forests_4_13
  · exact transition_forests_4_14
  · exact transition_forests_4_15
  · exact transition_forests_4_16
  · exact transition_forests_4_17
  · exact transition_forests_4_18
  · exact transition_forests_4_19
  · exact transition_forests_4_20
  · exact transition_forests_4_21
  · exact transition_forests_4_22
  · exact transition_forests_4_23

def transition_root_4 (i : Fin 24) (mask : Fin 128)
    (primitive : ∀ a b : Fin 40, primitiveGraph 4 mask.val a b ↔
      edgeRelation (primitiveEdges 4 mask.val) a b) (a b : Fin 40) :
    Relation.EqvGen (transitionGraph 4 (states4.getD i.val []) mask.val) a b ↔
      (transitionForest4 i.val mask.val).root a =
        (transitionForest4 i.val mask.val).root b := by
  exact (transition_connectivity_iff (n := 4) (old_state_edges_4 i) primitive a b).trans
    ((transitionForest4 i.val mask.val).connected_iff
      (validListForest_sound _ _ (transition_forests_4 i mask).1) a b)

end OMA.S_oeis_a400778

/- Source: EndpointCertificates4.lean -/

namespace OMA.S_oeis_a400778
open A400778Research

def firstForestData4 : List (List ℕ × List ℕ × List ℕ) :=
  [([0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 10, 10, 2, 2, 2, 2, 2, 2, 18, 18, 10, 10, 10, 10, 10, 10, 18, 18, 18, 18, 18, 18], [0, 0, 2, 2, 5, 6, 7, 0, 4, 8, 10, 10, 13, 14, 15, 3, 12, 16, 18, 18, 21, 22, 23, 11, 20, 24, 27, 28, 29, 30, 31, 19], [0, 1, 0, 1, 4, 3, 2, 1, 5, 6, 0, 1, 5, 4, 3, 2, 6, 7, 0, 1, 5, 4, 3, 2, 6, 7, 7, 6, 5, 4, 3, 2]),
    ([0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 10, 10, 8, 8, 8, 8, 8, 8, 18, 18, 10, 10, 10, 10, 10, 10, 18, 18, 18, 18, 18, 18], [0, 0, 3, 4, 5, 6, 7, 0, 8, 8, 10, 10, 13, 14, 15, 8, 12, 16, 18, 18, 21, 22, 23, 11, 20, 24, 27, 28, 29, 30, 31, 19], [0, 1, 6, 5, 4, 3, 2, 1, 0, 1, 0, 1, 4, 3, 2, 1, 5, 6, 0, 1, 5, 4, 3, 2, 6, 7, 7, 6, 5, 4, 3, 2]),
    ([0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 16, 16, 18, 18, 16, 16, 16, 16, 16, 16, 18, 18, 18, 18, 18, 18], [0, 0, 2, 2, 5, 6, 7, 0, 4, 8, 11, 12, 13, 14, 15, 3, 16, 16, 18, 18, 21, 22, 23, 16, 20, 24, 27, 28, 29, 30, 31, 19], [0, 1, 0, 1, 4, 3, 2, 1, 5, 6, 7, 6, 5, 4, 3, 2, 0, 1, 0, 1, 4, 3, 2, 1, 5, 6, 7, 6, 5, 4, 3, 2]),
    ([0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8, 16, 16, 18, 18, 16, 16, 16, 16, 16, 16, 18, 18, 18, 18, 18, 18], [0, 0, 3, 4, 5, 6, 7, 0, 8, 8, 11, 12, 13, 14, 15, 8, 16, 16, 18, 18, 21, 22, 23, 16, 20, 24, 27, 28, 29, 30, 31, 19], [0, 1, 6, 5, 4, 3, 2, 1, 0, 1, 6, 5, 4, 3, 2, 1, 0, 1, 0, 1, 4, 3, 2, 1, 5, 6, 7, 6, 5, 4, 3, 2]),
    ([0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 10, 10, 2, 2, 2, 2, 2, 2, 10, 10, 10, 10, 10, 10, 24, 24, 24, 24, 24, 24, 24, 24], [0, 0, 2, 2, 5, 6, 7, 0, 4, 8, 10, 10, 13, 14, 15, 3, 12, 16, 19, 20, 21, 22, 23, 11, 24, 24, 27, 28, 29, 30, 31, 24], [0, 1, 0, 1, 4, 3, 2, 1, 5, 6, 0, 1, 5, 4, 3, 2, 6, 7, 7, 6, 5, 4, 3, 2, 0, 1, 6, 5, 4, 3, 2, 1]),
    ([0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 10, 10, 8, 8, 8, 8, 8, 8, 10, 10, 10, 10, 10, 10, 24, 24, 24, 24, 24, 24, 24, 24], [0, 0, 3, 4, 5, 6, 7, 0, 8, 8, 10, 10, 13, 14, 15, 8, 12, 16, 19, 20, 21, 22, 23, 11, 24, 24, 27, 28, 29, 30, 31, 24], [0, 1, 6, 5, 4, 3, 2, 1, 0, 1, 0, 1, 4, 3, 2, 1, 5, 6, 7, 6, 5, 4, 3, 2, 0, 1, 6, 5, 4, 3, 2, 1]),
    ([0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 16, 16, 16, 16, 16, 16, 16, 16, 24, 24, 24, 24, 24, 24, 24, 24], [0, 0, 2, 2, 5, 6, 7, 0, 4, 8, 11, 12, 13, 14, 15, 3, 16, 16, 19, 20, 21, 22, 23, 16, 24, 24, 27, 28, 29, 30, 31, 24], [0, 1, 0, 1, 4, 3, 2, 1, 5, 6, 7, 6, 5, 4, 3, 2, 0, 1, 6, 5, 4, 3, 2, 1, 0, 1, 6, 5, 4, 3, 2, 1]),
    ([0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8, 16, 16, 16, 16, 16, 16, 16, 16, 24, 24, 24, 24, 24, 24, 24, 24], [0, 0, 3, 4, 5, 6, 7, 0, 8, 8, 11, 12, 13, 14, 15, 8, 16, 16, 19, 20, 21, 22, 23, 16, 24, 24, 27, 28, 29, 30, 31, 24], [0, 1, 6, 5, 4, 3, 2, 1, 0, 1, 6, 5, 4, 3, 2, 1, 0, 1, 6, 5, 4, 3, 2, 1, 0, 1, 6, 5, 4, 3, 2, 1])]

def firstForest4 (m : ℕ) : ComponentForest (Fin 32) :=
  forestFromData (firstForestData4.getD m ([], [], []))

def closingForestData4 : List (List ℕ × List ℕ × List ℕ) :=
  [([0, 0, 2, 2, 4, 4, 6, 6], [0, 0, 2, 2, 4, 4, 6, 6], [0, 1, 0, 1, 0, 1, 0, 1]),
    ([0, 0, 2, 2, 4, 4, 4, 4], [0, 0, 2, 2, 4, 4, 4, 6], [0, 1, 0, 1, 0, 1, 1, 2]),
    ([0, 0, 2, 2, 2, 2, 6, 6], [0, 0, 2, 2, 2, 4, 6, 6], [0, 1, 0, 1, 1, 2, 0, 1]),
    ([0, 0, 2, 2, 2, 2, 2, 2], [0, 0, 2, 2, 2, 4, 3, 5], [0, 1, 0, 1, 1, 2, 2, 3]),
    ([0, 0, 2, 2, 2, 2, 2, 2], [0, 0, 2, 2, 6, 3, 7, 2], [0, 1, 0, 1, 3, 2, 2, 1]),
    ([0, 0, 2, 2, 4, 4, 2, 2], [0, 0, 2, 2, 4, 4, 7, 2], [0, 1, 0, 1, 0, 1, 2, 1]),
    ([0, 0, 0, 0, 4, 4, 6, 6], [0, 0, 0, 2, 4, 4, 6, 6], [0, 1, 1, 2, 0, 1, 0, 1]),
    ([0, 0, 0, 0, 4, 4, 4, 4], [0, 0, 0, 2, 4, 4, 4, 6], [0, 1, 1, 2, 0, 1, 1, 2]),
    ([0, 0, 0, 0, 0, 0, 6, 6], [0, 0, 0, 2, 1, 3, 6, 6], [0, 1, 1, 2, 2, 3, 0, 1]),
    ([0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 2, 1, 4, 3, 6], [0, 1, 1, 2, 2, 3, 3, 4]),
    ([0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 2, 5, 3, 7, 1], [0, 1, 1, 2, 4, 3, 3, 2]),
    ([0, 0, 0, 0, 4, 4, 0, 0], [0, 0, 0, 2, 4, 4, 3, 1], [0, 1, 1, 2, 0, 1, 3, 2]),
    ([0, 0, 0, 0, 0, 0, 6, 6], [0, 0, 4, 1, 5, 0, 6, 6], [0, 1, 3, 2, 2, 1, 0, 1]),
    ([0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 3, 1, 5, 0, 4, 6], [0, 1, 3, 2, 2, 1, 3, 4]),
    ([0, 0, 2, 2, 0, 0, 6, 6], [0, 0, 2, 2, 5, 0, 6, 6], [0, 1, 0, 1, 2, 1, 0, 1]),
    ([0, 0, 2, 2, 0, 0, 2, 2], [0, 0, 2, 2, 5, 0, 7, 2], [0, 1, 0, 1, 2, 1, 2, 1]),
    ([0, 0, 2, 2, 0, 0, 0, 0], [0, 0, 2, 2, 5, 0, 4, 1], [0, 1, 0, 1, 2, 1, 3, 2]),
    ([0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 4, 2, 5, 0, 7, 1], [0, 1, 3, 4, 2, 1, 3, 2]),
    ([0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 3, 1, 5, 7, 0, 6], [0, 1, 3, 2, 4, 3, 1, 2]),
    ([0, 0, 0, 0, 4, 4, 0, 0], [0, 0, 7, 1, 4, 4, 0, 6], [0, 1, 3, 2, 0, 1, 1, 2]),
    ([0, 0, 2, 2, 0, 0, 0, 0], [0, 0, 2, 2, 1, 7, 0, 6], [0, 1, 0, 1, 2, 3, 1, 2]),
    ([0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 7, 2, 1, 4, 0, 6], [0, 1, 3, 4, 2, 3, 1, 2]),
    ([0, 0, 2, 2, 4, 4, 0, 0], [0, 0, 2, 2, 4, 4, 0, 6], [0, 1, 0, 1, 0, 1, 1, 2]),
    ([0, 0, 2, 2, 2, 2, 0, 0], [0, 0, 2, 2, 2, 4, 0, 6], [0, 1, 0, 1, 1, 2, 1, 2])]

def closingForest4 (i : ℕ) : ComponentForest (Fin 8) :=
  forestFromData (closingForestData4.getD i ([], [], []))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
def first_edges_4 : ∀ m : Fin 8, ∀ a b : Fin 32,
    firstGraph 4 m.val a b ↔ edgeRelation (firstEdges 4 m.val) a b := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
def first_forests_4 : ∀ m : Fin 8,
    validListForest (firstEdges 4 m.val) (firstForest4 m.val) ∧
      firstOutcomeCheck (n := 4) (firstForest4 m.val)
        (states4.getD ((firstTags4.getD m.val none).getD 0) []) := by
  intro m
  fin_cases m <;> unfold validListForest firstOutcomeCheck <;> decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
def closing_edges_4 : ∀ i : Fin 24, ∀ a b : Fin 8,
    closingGraph 4 (states4.getD i.val []) a b ↔
      a = b ∨ edgeRelation (closingEdges 4 (states4.getD i.val [])) a b := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
def closing_forests_4 : ∀ i : Fin 24,
    validListForest (closingEdges 4 (states4.getD i.val [])) (closingForest4 i.val) ∧
      ((∀ a b : Fin 8, (closingForest4 i.val).root a = (closingForest4 i.val).root b) ↔
        w4 i = 1) := by decide +kernel

def first_root_4 (m : Fin 8) (a b : Fin 32) :
    Relation.EqvGen (firstGraph 4 m.val) a b ↔
      (firstForest4 m.val).root a = (firstForest4 m.val).root b :=
  firstGraph_roots _ (first_edges_4 m) (first_forests_4 m).1 a b

def closing_accepted_4 (i : Fin 24) :
    (∀ a b : Fin 8, Relation.EqvGen (closingGraph 4 (states4.getD i.val [])) a b) ↔
      w4 i = 1 := by
  have h := (closingForest4 i.val).connected_iff
    (validListForest_sound _ _ (closing_forests_4 i).1)
  simp only [closing_connectivity_iff (n := 4) (closing_edges_4 i), h]
  exact (closing_forests_4 i).2

end OMA.S_oeis_a400778

/- Source: Automaton4.lean -/

namespace OMA.S_oeis_a400778
open A400778Research

theorem transition_outcome_4 (s : Fin 24) (x : Fin 128) :
    NumericOutcome 4 (state4 s) x.val ((step4 s x).map state4) := by
  rw [transition_state_4]
  exact outcomeCheck_sound (n := 4) (transitionForest4 s.val x.val) _
    (transition_root_4 s x (primitive_graph_4 x)) (transition_forests_4 s x).2

noncomputable def automaton4 : StripAutomaton 4 24 8 128 where
  positive := by decide
  state := state4
  initialChoice := firstChoiceEquiv4
  columnChoice := maskChoiceEquiv4
  start := start4
  step := step4
  accept := accept4
  initial_valid x := by
    change Represents (k := 1) (by decide) (firstChoice 4 x.val) (state4 (start4 x))
    rw [initial_state_4]
    exact represents_first _ (firstForest4 x.val) (first_root_4 x) (first_forests_4 x).2
  step_valid k hk p s x hs hm := by
    have out := transition_outcome_4 s x
    cases h : step4 s x with
    | none =>
      simp only [h, Option.map_none] at out ⊢
      exact represents_step_none hk p (state4 s) x.val hs hm out
    | some t =>
      simp only [h, Option.map_some] at out ⊢
      exact represents_step_some hk p (state4 s) (state4 t) x.val hs hm out
  closing_valid s := by
    simpa only [state4, accept4, decide_eq_true_eq] using closing_accepted_4 s

theorem literal_transfer_4 (j : ℕ) : (T 4 (j + 1) : ℤ) = f4 j := by
  exact automaton4.T_eq_evolve m4 v4 w4
    initial_count_4 transition_count_4 closing_count_4 j

end OMA.S_oeis_a400778

/- Source: GeometryBridge.lean -/

/-!
Removing the two endpoint copies of each literal geometric arc preserves
connectivity, uniformly for every rectangle and every mirror placement.
The statement module's unproved main theorem is not used.
-/

namespace OMA.S_oeis_a400778

def arcRelation {n k : ℕ} (p : Placement n k) (a b : Arc n k) : Prop :=
  ∃ e f : Bool, atSide p (a, e) (b, f)

theorem connected_to_canonical {n k : ℕ} (p : Placement n k) (f : Flag n k) :
    connected p f (f.1, false) := by
  rcases f with ⟨a, e⟩
  cases e with
  | false => exact Relation.EqvGen.refl _
  | true => exact Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, by simp⟩)

theorem connected_project {n k : ℕ} {p : Placement n k} {f g : Flag n k}
    (h : connected p f g) : Relation.EqvGen (arcRelation p) f.1 g.1 := by
  induction h with
  | rel f g h =>
    rcases h with ⟨h, _⟩ | h
    · rw [h]
      exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ ⟨f.2, g.2, h⟩
  | refl f => exact Relation.EqvGen.refl _
  | symm f g _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans f g h _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem connected_lift {n k : ℕ} {p : Placement n k} {a b : Arc n k}
    (h : Relation.EqvGen (arcRelation p) a b) :
    connected p (a, false) (b, false) := by
  induction h with
  | rel a b h =>
    obtain ⟨e, f, h⟩ := h
    exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (connected_to_canonical p (a, e)))
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr h))
        (connected_to_canonical p (b, f)))
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem connected_iff_arc_connected {n k : ℕ} (p : Placement n k) (f g : Flag n k) :
    connected p f g ↔ Relation.EqvGen (arcRelation p) f.1 g.1 := by
  constructor
  · exact connected_project
  · intro h
    exact Relation.EqvGen.trans _ _ _ (connected_to_canonical p f)
      (Relation.EqvGen.trans _ _ _ (connected_lift h)
        (Relation.EqvGen.symm _ _ (connected_to_canonical p g)))

theorem singleLoop_iff_arc_connected {n k : ℕ} (p : Placement n k) :
    singleLoop p ↔ Nonempty (Arc n k) ∧
      ∀ a b : Arc n k, Relation.EqvGen (arcRelation p) a b := by
  constructor
  · rintro ⟨⟨f⟩, h⟩
    exact ⟨⟨f.1⟩, fun a b => connected_project (h (a, false) (b, false))⟩
  · rintro ⟨⟨a⟩, h⟩
    exact ⟨⟨(a, false)⟩, fun f g => (connected_iff_arc_connected p f g).mpr (h f.1 g.1)⟩

theorem internalSides_card (n k : ℕ) :
    (internalSides n k).card = n * (k - 1) + (n - 1) * k := by
  have hv : Function.Injective (fun rc : ℕ × ℕ => (2 * rc.2 + 2, 2 * rc.1 + 1)) := by
    intro a b h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    apply Prod.ext <;> dsimp at * <;> omega
  have hh : Function.Injective (fun rc : ℕ × ℕ => (2 * rc.2 + 1, 2 * rc.1 + 2)) := by
    intro a b h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    apply Prod.ext <;> dsimp at * <;> omega
  have hd : Disjoint
      ((Finset.range n ×ˢ Finset.range (k - 1)).image
        fun rc => (2 * rc.2 + 2, 2 * rc.1 + 1))
      ((Finset.range (n - 1) ×ˢ Finset.range k).image
        fun rc => (2 * rc.2 + 1, 2 * rc.1 + 2)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hy
    have h := congrArg Prod.fst (ha.trans hb.symm)
    dsimp at h
    omega
  rw [internalSides, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ hv, Finset.card_image_of_injective _ hh]
  simp

theorem placement_card (n k : ℕ) :
    Fintype.card (Placement n k) = 2 ^ (n * (k - 1) + (n - 1) * k) := by
  rw [Fintype.card_coe, Finset.card_powerset, internalSides_card]

theorem a001353_monotone_step (k : ℕ) : a001353 k ≤ a001353 (k + 1) := by
  induction k with
  | zero => simp [a001353]
  | succ k ih =>
    change a001353 (k + 1) ≤ 4 * a001353 (k + 1) - a001353 k
    omega

theorem a001353_recurrence_add (k : ℕ) :
    a001353 (k + 2) + a001353 k = 4 * a001353 (k + 1) := by
  change 4 * a001353 (k + 1) - a001353 k + a001353 k = 4 * a001353 (k + 1)
  have h := a001353_monotone_step k
  omega

def scaledA001353 (k : ℕ) : ℤ := 4 ^ k * (a001353 (k + 1) : ℤ)

theorem scaledA001353_recurrence (k : ℕ) :
    scaledA001353 (k + 2) + 16 * scaledA001353 k =
      16 * scaledA001353 (k + 1) := by
  have h : (a001353 (k + 3) : ℤ) + (a001353 (k + 1) : ℤ) =
      4 * (a001353 (k + 2) : ℤ) := by
    exact_mod_cast a001353_recurrence_add (k + 1)
  unfold scaledA001353
  simp only [pow_add, Nat.add_assoc]
  linear_combination (16 * (4 : ℤ) ^ k) * h

theorem scaledA001353_unique (f : ℕ → ℤ) (h₀ : f 0 = 1) (h₁ : f 1 = 16)
    (recurrence : ∀ k, f (k + 2) + 16 * f k = 16 * f (k + 1)) :
    ∀ k, f k = scaledA001353 k := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => simpa [scaledA001353, a001353] using h₀
  | one => simpa [scaledA001353, a001353] using h₁
  | more k hk hk₁ =>
    have h := recurrence k
    have g := scaledA001353_recurrence k
    rw [hk, hk₁] at h
    omega


end OMA.S_oeis_a400778

/- Source: Assembly.lean -/

/-!
Conditional assembly only. The three geometry-to-count hypotheses below are
not proved here. This is not OMA.solution and is not a solution submission.
It records the precise remaining interface, while checking all index ranges,
natural-number subtraction, and the full three-claim target.
-/

namespace A400778Research

open OMA.S_oeis_a400778

theorem full_target_of_geometry_counts
    (widthTwo : ∀ k : ℕ, 1 ≤ k → (T 2 k : ℤ) = f2 (k - 1))
    (widthThree : ∀ k : ℕ, 1 ≤ k → (T 3 k : ℤ) = f3 (k - 1))
    (widthFour : ∀ k : ℕ, 1 ≤ k → (T 4 k : ℤ) = f4 (k - 1)) :
    type_of% @OMA.S_oeis_a400778.main := by
  have hf3 : ∀ k, f3 k = scaledA001353 k :=
    scaledA001353_unique f3 (by decide) (by decide) f3_recurrence
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have h : (T 2 k : ℤ) = 4 ^ (k - 1) :=
      (widthTwo k hk).trans (f2_formula (k - 1))
    exact_mod_cast h
  · intro k hk
    have h := (widthThree k hk).trans (hf3 (k - 1))
    have hidx : k - 1 + 1 = k := by omega
    simp only [scaledA001353, hidx] at h
    exact_mod_cast h
  · intro k hk
    have h := f4_recurrence (k - 3)
    have hidx₀ : k - 3 + 2 = k - 1 := by omega
    have hidx₁ : k - 3 + 1 = k - 2 := by omega
    have hsub₁ : k - 1 - 1 = k - 2 := by omega
    have hsub₂ : k - 2 - 1 = k - 3 := by omega
    rw [hidx₀, hidx₁] at h
    have h₀ := widthFour k (by omega)
    have h₁ := widthFour (k - 1) (by omega)
    have h₂ := widthFour (k - 2) (by omega)
    rw [hsub₁] at h₁
    rw [hsub₂] at h₂
    rw [← h₀, ← h₁, ← h₂] at h
    exact_mod_cast h


end A400778Research

/- Source: CompleteProofParts.lean -/

/-! Intended final assembly of the unconditional counting results.
This source is not a verified solution until the entire dependency tree and
the submission file have successfully passed the pinned Lean checker. -/

namespace OMA.S_oeis_a400778

theorem complete_mirror_counts : type_of% @main := by
  apply A400778Research.full_target_of_geometry_counts
  · intro k hk
    have h := literal_transfer_2 (k - 1)
    simpa only [Nat.sub_add_cancel hk] using h
  · intro k hk
    have h := literal_transfer_3 (k - 1)
    simpa only [Nat.sub_add_cancel hk] using h
  · intro k hk
    have h := literal_transfer_4 (k - 1)
    simpa only [Nat.sub_add_cancel hk] using h

end OMA.S_oeis_a400778

theorem OMA.solution : type_of% @OMA.S_oeis_a400778.main :=
  OMA.S_oeis_a400778.complete_mirror_counts

