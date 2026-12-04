import OMAStatements.S_mo_470456
import Mathlib

namespace OMA.P_mo_470456

open SimpleGraph OMA.S_mo_470456

/-- The colouring of `V × V` used for the upper bound. -/
def col {V : Type} {k : ℕ} (c : V → Fin k) (x : V × V) :
    Fin k ⊕ {x : V × V // c x.1 < c x.2} :=
  if h : c x.1 < c x.2 then Sum.inr ⟨x, h⟩
  else if h' : c x.2 < c x.1 then Sum.inr ⟨(x.2, x.1), h'⟩
  else Sum.inl (c x.1)

lemma col_lt {V : Type} {k : ℕ} (c : V → Fin k) (a b : V) (h : c a < c b) :
    col c (a, b) = Sum.inr ⟨(a, b), h⟩ := by
  unfold col
  rw [dif_pos h]

lemma col_gt {V : Type} {k : ℕ} (c : V → Fin k) (a b : V) (h : c b < c a) :
    col c (a, b) = Sum.inr ⟨(b, a), h⟩ := by
  unfold col
  rw [dif_neg (not_lt_of_gt h), dif_pos h]

lemma col_eq {V : Type} {k : ℕ} (c : V → Fin k) (a b : V) (h : c a = c b) :
    col c (a, b) = Sum.inl (c a) := by
  unfold col
  have h1 : ¬ c (a, b).1 < c (a, b).2 := by
    show ¬ c a < c b
    rw [h]; exact lt_irrefl _
  have h2 : ¬ c (a, b).2 < c (a, b).1 := by
    show ¬ c b < c a
    rw [h]; exact lt_irrefl _
  rw [dif_neg h1, dif_neg h2]

lemma upper {V : Type} [Fintype V] (G H : SimpleGraph V) (k : ℕ) (c : V → Fin k)
    (hc : ∀ x y, (G ⊔ H).Adj x y → c x ≠ c y) :
    (crossed G H).chromaticNumber ≤ colorBound k c := by
  have hcol : ∀ {x y : V × V}, (crossed G H).Adj x y → col c x ≠ col c y := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨hne, hadj⟩ heq
    have hadj' : (G ⊔ H).Adj a b' ∨ (G ⊔ H).Adj b a' := hadj
    rcases lt_trichotomy (c a) (c b) with h1 | h1 | h1 <;>
    rcases lt_trichotomy (c a') (c b') with h2 | h2 | h2
    · rw [col_lt c a b h1, col_lt c a' b' h2] at heq
      have h3 : (a, b) = (a', b') := congrArg Subtype.val (Sum.inr.inj heq)
      exact hne h3
    · rw [col_lt c a b h1, col_eq c a' b' h2] at heq
      exact Sum.inr_ne_inl heq
    · rw [col_lt c a b h1, col_gt c a' b' h2] at heq
      have h3 : (a, b) = (b', a') := congrArg Subtype.val (Sum.inr.inj heq)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
      rcases hadj' with h | h <;> exact (G ⊔ H).irrefl h
    · rw [col_eq c a b h1, col_lt c a' b' h2] at heq
      exact Sum.inl_ne_inr heq
    · rw [col_eq c a b h1, col_eq c a' b' h2] at heq
      have h3 : c a = c a' := Sum.inl.inj heq
      rcases hadj' with h | h
      · exact hc _ _ h (h3.trans h2)
      · exact hc _ _ h (h1.symm.trans h3)
    · rw [col_eq c a b h1, col_gt c a' b' h2] at heq
      exact Sum.inl_ne_inr heq
    · rw [col_gt c a b h1, col_lt c a' b' h2] at heq
      have h3 : (b, a) = (a', b') := congrArg Subtype.val (Sum.inr.inj heq)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
      rcases hadj' with h | h <;> exact (G ⊔ H).irrefl h
    · rw [col_gt c a b h1, col_eq c a' b' h2] at heq
      exact Sum.inr_ne_inl heq
    · rw [col_gt c a b h1, col_gt c a' b' h2] at heq
      have h3 : (b, a) = (b', a') := congrArg Subtype.val (Sum.inr.inj heq)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
      exact hne rfl
  have hle := (Coloring.mk (col c) hcol).colorable.chromaticNumber_le
  rw [Fintype.card_sum, Fintype.card_fin] at hle
  unfold colorBound
  rw [Nat.card_eq_fintype_card]
  exact hle

lemma lower {V : Type} [Fintype V] (G H : SimpleGraph V) (k : ℕ) (c : V → Fin k)
    (hs : Function.Surjective c) (hc : ∀ x y, (G ⊔ H).Adj x y ↔ c x ≠ c y) :
    (colorBound k c : ℕ∞) ≤ (crossed G H).chromaticNumber := by
  have hr : ∀ i, c (Function.surjInv hs i) = i := Function.surjInv_eq hs
  have hg : ∀ {u w : Fin k ⊕ {x : V × V // c x.1 < c x.2}},
      (⊤ : SimpleGraph (Fin k ⊕ {x : V × V // c x.1 < c x.2})).Adj u w →
      (crossed G H).Adj
        (Sum.elim (fun i => (Function.surjInv hs i, Function.surjInv hs i)) (fun t => t.1) u)
        (Sum.elim (fun i => (Function.surjInv hs i, Function.surjInv hs i)) (fun t => t.1) w) := by
    intro u w huw
    have hne : u ≠ w := (top_adj u w).1 huw
    rcases u with i | ⟨⟨a, b⟩, hab⟩ <;> rcases w with j | ⟨⟨a', b'⟩, hab'⟩
    · have hij : i ≠ j := fun h => hne (by rw [h])
      refine ⟨?_, Or.inl ?_⟩
      · intro h
        have h1 : Function.surjInv hs i = Function.surjInv hs j := congrArg Prod.fst h
        apply hij
        rw [← hr i, ← hr j, h1]
      · show (G ⊔ H).Adj (Function.surjInv hs i) (Function.surjInv hs j)
        rw [hc, hr, hr]
        exact hij
    · have hlt : c a' < c b' := hab'
      refine ⟨?_, ?_⟩
      · intro h
        have h1 : Function.surjInv hs i = a' := congrArg Prod.fst h
        have h2 : Function.surjInv hs i = b' := congrArg Prod.snd h
        rw [← h1, ← h2] at hlt
        exact lt_irrefl _ hlt
      · show (G ⊔ H).Adj (Function.surjInv hs i) b' ∨ (G ⊔ H).Adj (Function.surjInv hs i) a'
        rw [hc, hc]
        by_contra hcon
        push_neg at hcon
        rw [← hcon.1, ← hcon.2] at hlt
        exact lt_irrefl _ hlt
    · have hlt : c a < c b := hab
      refine ⟨?_, ?_⟩
      · intro h
        have h1 : a = Function.surjInv hs j := congrArg Prod.fst h
        have h2 : b = Function.surjInv hs j := congrArg Prod.snd h
        rw [h1, h2] at hlt
        exact lt_irrefl _ hlt
      · show (G ⊔ H).Adj a (Function.surjInv hs j) ∨ (G ⊔ H).Adj b (Function.surjInv hs j)
        rw [hc, hc]
        by_contra hcon
        push_neg at hcon
        rw [hcon.1, hcon.2] at hlt
        exact lt_irrefl _ hlt
    · have hlt : c a < c b := hab
      have hlt' : c a' < c b' := hab'
      refine ⟨?_, ?_⟩
      · intro h
        have h1 : (a, b) = (a', b') := h
        exact hne (congrArg Sum.inr (Subtype.ext h1))
      · show (G ⊔ H).Adj a b' ∨ (G ⊔ H).Adj b a'
        rw [hc, hc]
        by_contra hcon
        push_neg at hcon
        rw [hcon.2] at hlt
        rw [← hcon.1] at hlt'
        exact lt_asymm hlt hlt'
  have hle := chromaticNumber_mono_of_hom
    (⟨_, hg⟩ : (⊤ : SimpleGraph (Fin k ⊕ {x : V × V // c x.1 < c x.2})) →g crossed G H)
  rw [chromaticNumber_top, Fintype.card_sum, Fintype.card_fin] at hle
  unfold colorBound
  rw [Nat.card_eq_fintype_card]
  exact hle

end OMA.P_mo_470456

theorem OMA.solution : type_of% @OMA.S_mo_470456.main := by
  intro V _ G H
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨⟨a, b⟩, h | h⟩
      · exact ⟨a, b, h⟩
      · exact ⟨b, a, h⟩
    · rintro ⟨a, b, h⟩
      exact ⟨(a, b), Or.inl h⟩
  · constructor
    · rintro ⟨k, f, hf⟩ ⟨a, b, h⟩
      exact hf (a, b) (a, b) (Or.inl h) rfl
    · intro hno
      refine ⟨1, fun _ => 0, ?_⟩
      rintro ⟨a, b⟩ ⟨a', b'⟩ (h | h)
      · exact absurd ⟨a, b', h⟩ hno
      · exact absurd ⟨b, a', h⟩ hno
  · exact SimpleGraph.chromaticNumber_mono_of_hom
      (⟨fun v => (v, v), fun {a b} h =>
        ⟨fun heq => (G ⊔ H).ne_of_adj h (congrArg Prod.fst heq), Or.inl h⟩⟩ :
        (G ⊔ H) →g OMA.S_mo_470456.crossed G H)
  · intro k c hc
    exact OMA.P_mo_470456.upper G H k c hc
  · intro k c hs hc
    exact le_antisymm (OMA.P_mo_470456.upper G H k c (fun x y h => (hc x y).1 h))
      (OMA.P_mo_470456.lower G H k c hs hc)
