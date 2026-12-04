import OMAStatements.S_mo_470456
import Mathlib

namespace Mo470456

open SimpleGraph OMA.S_mo_470456

def col {V : Type} {k : ℕ} (c : V → Fin k) (x : V × V) :
    Fin k ⊕ {x : V × V // c x.1 < c x.2} :=
  if h : c x.1 < c x.2 then Sum.inr ⟨x, h⟩
  else if h' : c x.2 < c x.1 then Sum.inr ⟨(x.2, x.1), h'⟩
  else Sum.inl (c x.1)

theorem col_lt {V : Type} {k : ℕ} (c : V → Fin k) {x : V × V} (h : c x.1 < c x.2) :
    col c x = Sum.inr ⟨x, h⟩ := dif_pos h

theorem col_gt {V : Type} {k : ℕ} (c : V → Fin k) {x : V × V} (h : c x.2 < c x.1) :
    col c x = Sum.inr ⟨(x.2, x.1), h⟩ := by
  unfold col
  rw [dif_neg (lt_asymm h), dif_pos h]

theorem col_eq {V : Type} {k : ℕ} (c : V → Fin k) {x : V × V} (h : c x.1 = c x.2) :
    col c x = Sum.inl (c x.1) := by
  unfold col
  rw [dif_neg (by rw [h]; exact lt_irrefl _), dif_neg (by rw [h]; exact lt_irrefl _)]

theorem col_valid {V : Type} (G H : SimpleGraph V) {k : ℕ} (c : V → Fin k)
    (hc : ∀ x y, (G ⊔ H).Adj x y → c x ≠ c y) {x y : V × V}
    (hxy : (crossed G H).Adj x y) : col c x ≠ col c y := by
  obtain ⟨hne, hraw⟩ := hxy
  intro hcol
  have irr : ∀ v, ¬ (G ⊔ H).Adj v v := fun v => (G ⊔ H).irrefl
  rcases lt_trichotomy (c x.1) (c x.2) with hx | hx | hx <;>
  rcases lt_trichotomy (c y.1) (c y.2) with hy | hy | hy
  · rw [col_lt c hx, col_lt c hy] at hcol
    exact hne (congrArg Subtype.val (Sum.inr.inj hcol))
  · rw [col_lt c hx, col_eq c hy] at hcol
    exact Sum.inr_ne_inl hcol
  · rw [col_lt c hx, col_gt c hy] at hcol
    have e : x = (y.2, y.1) := congrArg Subtype.val (Sum.inr.inj hcol)
    subst e
    rcases hraw with h | h
    · exact irr _ h
    · exact irr _ h
  · rw [col_eq c hx, col_lt c hy] at hcol
    exact Sum.inl_ne_inr hcol
  · rw [col_eq c hx, col_eq c hy] at hcol
    have hα : c x.1 = c y.1 := Sum.inl.inj hcol
    rcases hraw with h | h
    · exact hc _ _ h (hα.trans hy)
    · exact hc _ _ h (hx.symm.trans hα)
  · rw [col_eq c hx, col_gt c hy] at hcol
    exact Sum.inl_ne_inr hcol
  · rw [col_gt c hx, col_lt c hy] at hcol
    have e : (x.2, x.1) = y := congrArg Subtype.val (Sum.inr.inj hcol)
    subst e
    rcases hraw with h | h
    · exact irr _ h
    · exact irr _ h
  · rw [col_gt c hx, col_eq c hy] at hcol
    exact Sum.inr_ne_inl hcol
  · rw [col_gt c hx, col_gt c hy] at hcol
    have e : (x.2, x.1) = (y.2, y.1) := congrArg Subtype.val (Sum.inr.inj hcol)
    have e1 : x.2 = y.2 := congrArg Prod.fst e
    have e2 : x.1 = y.1 := congrArg Prod.snd e
    exact hne (Prod.ext e2 e1)

theorem part3 (V : Type) (G H : SimpleGraph V) :
    (G ⊔ H).chromaticNumber ≤ (crossed G H).chromaticNumber := by
  have f : (G ⊔ H) →g crossed G H :=
    ⟨fun v => (v, v), fun {a b} h =>
      ⟨fun e => (G ⊔ H).ne_of_adj h (congrArg Prod.fst e), Or.inl h⟩⟩
  exact chromaticNumber_mono_of_hom f

theorem part4 (V : Type) [Fintype V] (G H : SimpleGraph V) (k : ℕ) (c : V → Fin k)
    (hc : ∀ x y, (G ⊔ H).Adj x y → c x ≠ c y) :
    (crossed G H).chromaticNumber ≤ colorBound k c := by
  classical
  have C : (crossed G H).Coloring (Fin k ⊕ {x : V × V // c x.1 < c x.2}) :=
    Coloring.mk (col c) (fun {x y} hxy => col_valid G H c hc hxy)
  have h := C.colorable.chromaticNumber_le
  have hcard : Fintype.card (Fin k ⊕ {x : V × V // c x.1 < c x.2}) = colorBound k c := by
    rw [Fintype.card_sum, Fintype.card_fin]
    unfold colorBound
    rw [Nat.card_eq_fintype_card]
  rw [hcard] at h
  exact h

theorem part5_lb (V : Type) [Fintype V] (G H : SimpleGraph V) (k : ℕ) (c : V → Fin k)
    (hsurj : Function.Surjective c) (hiff : ∀ x y, (G ⊔ H).Adj x y ↔ c x ≠ c y) :
    (colorBound k c : ℕ∞) ≤ (crossed G H).chromaticNumber := by
  classical
  choose r hr using hsurj
  obtain ⟨s, hs⟩ : ∃ s : Finset (V × V), s = (Finset.univ.image (fun α : Fin k => (r α, r α)))
      ∪ (Finset.univ.filter (fun x : V × V => c x.1 < c x.2)) := ⟨_, rfl⟩
  have hmem : ∀ u ∈ s, c u.1 ≤ c u.2 ∧ (c u.1 = c u.2 → u = (r (c u.1), r (c u.1))) := by
    intro u hu
    rw [hs] at hu
    rcases Finset.mem_union.mp hu with h | h
    · obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp h
      refine ⟨le_rfl, fun _ => ?_⟩
      show (r α, r α) = (r (c (r α)), r (c (r α)))
      rw [hr]
    · have h' := (Finset.mem_filter.mp h).2
      exact ⟨h'.le, fun e => absurd e h'.ne⟩
  have hclique : (crossed G H).IsClique (s : Set (V × V)) := by
    intro u hu v hv huv
    refine ⟨huv, ?_⟩
    by_contra hraw
    have h1 : c u.1 = c v.2 := by
      by_contra hne
      exact hraw (Or.inl ((hiff _ _).mpr hne))
    have h2 : c u.2 = c v.1 := by
      by_contra hne
      exact hraw (Or.inr ((hiff _ _).mpr hne))
    obtain ⟨hu1, hu2⟩ := hmem u (Finset.mem_coe.mp hu)
    obtain ⟨hv1, hv2⟩ := hmem v (Finset.mem_coe.mp hv)
    have e1 : c u.1 = c u.2 := le_antisymm hu1 (by rw [h2, h1]; exact hv1)
    have e2 : c v.1 = c v.2 := le_antisymm hv1 (by rw [← h1, ← h2]; exact hu1)
    apply huv
    rw [hu2 e1, hv2 e2, e1, h2]
  have hdisj : Disjoint (Finset.univ.image (fun α : Fin k => (r α, r α)))
      (Finset.univ.filter (fun x : V × V => c x.1 < c x.2)) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hu1
    exact lt_irrefl _ (Finset.mem_filter.mp hu2).2
  have hinj : Function.Injective (fun α : Fin k => (r α, r α)) := by
    intro α β h
    have h3 : r α = r β := congrArg Prod.fst h
    rw [← hr α, ← hr β, h3]
  have hcard : s.card = colorBound k c := by
    rw [hs, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_fin]
    unfold colorBound
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h := hclique.card_le_chromaticNumber
  rw [hcard] at h
  exact h

theorem main' (V : Type) [Fintype V] (G H : SimpleGraph V) :
    ((∃ x, rawAdjacent G H x x) ↔ ∃ a b, (G ⊔ H).Adj a b) ∧
    ((∃ (k : ℕ) (f : V × V → Fin k),
      ∀ x y, rawAdjacent G H x y → f x ≠ f y) ↔ ¬ ∃ a b, (G ⊔ H).Adj a b) ∧
    (G ⊔ H).chromaticNumber ≤ (crossed G H).chromaticNumber ∧
    (∀ (k : ℕ) (c : V → Fin k),
      (∀ x y, (G ⊔ H).Adj x y → c x ≠ c y) →
      (crossed G H).chromaticNumber ≤ colorBound k c) ∧
    ∀ (k : ℕ) (c : V → Fin k), Function.Surjective c →
      (∀ x y, (G ⊔ H).Adj x y ↔ c x ≠ c y) →
      (crossed G H).chromaticNumber = colorBound k c := by
  refine ⟨?_, ?_, part3 V G H, part4 V G H, ?_⟩
  · constructor
    · rintro ⟨x, h | h⟩
      · exact ⟨x.1, x.2, h⟩
      · exact ⟨x.2, x.1, h⟩
    · rintro ⟨a, b, h⟩
      exact ⟨(a, b), Or.inl h⟩
  · constructor
    · rintro ⟨k, f, hf⟩ ⟨a, b, h⟩
      exact hf (a, b) (a, b) (Or.inl h) rfl
    · intro hno
      refine ⟨1, fun _ => 0, ?_⟩
      intro x y hraw
      exfalso
      rcases hraw with h | h
      · exact hno ⟨_, _, h⟩
      · exact hno ⟨_, _, h⟩
  · intro k c hsurj hiff
    apply le_antisymm
    · exact part4 V G H k c (fun x y h => (hiff x y).mp h)
    · exact part5_lb V G H k c hsurj hiff

end Mo470456

theorem OMA.solution : type_of% @OMA.S_mo_470456.main := fun V _ G H => Mo470456.main' V G H
