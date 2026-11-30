import OMAStatements.S_mo_470456
import Mathlib

/-!
# Proof for mo-470456 (MathOverflow 470456)

AI-assisted (Claude). Credit: @timlantin.

With `U = G ⊔ H`: the raw rule has a loop at `(a, b)` exactly when `U.Adj a b`.
The diagonal `v ↦ (v, v)` is a homomorphism `U → crossed G H`. For the upper
bound, colour a pair by its common `c`-value when `c x.1 = c x.2`, and otherwise
by the increasing one among `x` and its reversal. For exactness in the complete
multipartite case, two pairs with the same colour are equal or satisfy
`c x.1 = c y.2 ∧ c x.2 = c y.1`, so diagonal representatives of each class together
with all increasing pairs receive pairwise distinct colours.
-/

namespace OMA.P470456

open OMA.S_mo_470456 SimpleGraph

variable {V : Type}

theorem part1 (G H : SimpleGraph V) :
    (∃ x, rawAdjacent G H x x) ↔ ∃ a b, (G ⊔ H).Adj a b := by
  constructor
  · rintro ⟨x, h | h⟩
    · exact ⟨_, _, h⟩
    · exact ⟨_, _, h⟩
  · rintro ⟨a, b, h⟩
    exact ⟨(a, b), Or.inl h⟩

theorem part2 (G H : SimpleGraph V) :
    (∃ (k : ℕ) (f : V × V → Fin k), ∀ x y, rawAdjacent G H x y → f x ≠ f y) ↔
      ¬ ∃ a b, (G ⊔ H).Adj a b := by
  constructor
  · rintro ⟨k, f, hf⟩ ⟨a, b, h⟩
    exact hf (a, b) (a, b) (Or.inl h) rfl
  · intro hno
    refine ⟨1, fun _ => 0, ?_⟩
    rintro x y (h | h)
    · exact absurd ⟨_, _, h⟩ hno
    · exact absurd ⟨_, _, h⟩ hno

theorem part3 (G H : SimpleGraph V) :
    (G ⊔ H).chromaticNumber ≤ (crossed G H).chromaticNumber := by
  apply chromaticNumber_le_of_forall_imp
  rintro n ⟨C⟩
  refine ⟨Coloring.mk (fun v => C (v, v)) ?_⟩
  intro a b hab
  apply C.valid
  refine ⟨?_, Or.inl hab⟩
  intro h
  exact hab.ne (congrArg Prod.fst h)

/-- The colouring used for the upper bound. -/
noncomputable def col {k : ℕ} (c : V → Fin k) (x : V × V) :
    Fin k ⊕ {x : V × V // c x.1 < c x.2} :=
  if h : c x.1 < c x.2 then .inr ⟨x, h⟩
  else if h' : c x.2 < c x.1 then .inr ⟨(x.2, x.1), h'⟩
  else .inl (c x.1)

theorem col_eq {k : ℕ} (c : V → Fin k) (x y : V × V) (h : col c x = col c y) :
    x = y ∨ (c x.1 = c y.2 ∧ c x.2 = c y.1) := by
  rcases lt_trichotomy (c x.1) (c x.2) with hx | hx | hx <;>
    rcases lt_trichotomy (c y.1) (c y.2) with hy | hy | hy
  · left
    simpa [col, hx, hy] using h
  · simp [col, hx, hy] at h
  · right
    have h' : x = (y.2, y.1) := by simpa [col, hx, hy, hy.not_gt] using h
    rw [h']
    exact ⟨rfl, rfl⟩
  · simp [col, hx, hy] at h
  · right
    have h' : c x.1 = c y.1 := by simpa [col, hx, hy] using h
    exact ⟨h'.trans hy, hx.symm.trans h'⟩
  · simp [col, hx, hy, hy.not_gt] at h
  · right
    have h' : (x.2, x.1) = y := by simpa [col, hx, hy, hx.not_gt] using h
    rw [← h']
    exact ⟨rfl, rfl⟩
  · simp [col, hx, hy, hx.not_gt] at h
  · left
    have h' : (x.2, x.1) = (y.2, y.1) := by
      simpa [col, hx, hy, hx.not_gt, hy.not_gt] using h
    exact Prod.ext (congrArg Prod.snd h') (congrArg Prod.fst h')

theorem part4 [Fintype V] (G H : SimpleGraph V) (k : ℕ) (c : V → Fin k)
    (hc : ∀ x y, (G ⊔ H).Adj x y → c x ≠ c y) :
    (crossed G H).chromaticNumber ≤ colorBound k c := by
  classical
  have hval : ∀ x y, (crossed G H).Adj x y → col c x ≠ col c y := by
    rintro x y ⟨hne, hadj⟩ heq
    rcases col_eq c x y heq with h | ⟨h1, h2⟩
    · exact hne h
    · rcases hadj with h | h
      · exact hc _ _ h h1
      · exact hc _ _ h h2
  have := (Coloring.mk (col c) (fun {x y} h => hval x y h)).colorable
  have hle := this.chromaticNumber_le
  have hcard : Fintype.card (Fin k ⊕ {x : V × V // c x.1 < c x.2}) = colorBound k c := by
    rw [Fintype.card_sum, Fintype.card_fin, colorBound, Nat.card_eq_fintype_card]
  rw [hcard] at hle
  exact hle

theorem lower [Fintype V] (G H : SimpleGraph V) (k : ℕ) (c : V → Fin k)
    (hs : Function.Surjective c) (hc : ∀ x y, (G ⊔ H).Adj x y ↔ c x ≠ c y)
    (n : ℕ) (C : (crossed G H).Coloring (Fin n)) : colorBound k c ≤ n := by
  classical
  have key : ∀ x y : V × V, C x = C y → x = y ∨ (c x.1 = c y.2 ∧ c x.2 = c y.1) := by
    intro x y h
    by_contra hcon
    rw [not_or, Classical.not_and_iff_not_or_not] at hcon
    obtain ⟨hne, himp⟩ := hcon
    replace himp : c x.1 = c y.2 → c x.2 ≠ c y.1 := fun e => himp.resolve_left (not_not.2 e)
    apply C.valid (v := x) (w := y) _ h
    refine ⟨hne, ?_⟩
    by_cases h1 : c x.1 = c y.2
    · exact Or.inr ((hc _ _).2 (himp h1))
    · exact Or.inl ((hc _ _).2 h1)
  obtain ⟨g, hg⟩ := hs.hasRightInverse
  let φ : Fin k ⊕ {x : V × V // c x.1 < c x.2} → V × V :=
    fun a => Sum.elim (fun i => (g i, g i)) (fun s => s.1) a
  have hinj : Function.Injective (fun a => C (φ a)) := by
    intro a b hab
    have hk := key _ _ hab
    rcases a with i | s <;> rcases b with j | t
    · have : c (g i) = c (g j) := by
        rcases hk with h | ⟨h, -⟩
        · exact congrArg c (congrArg Prod.fst h)
        · exact h
      rw [hg i, hg j] at this
      rw [this]
    · exfalso
      have ht := t.2
      rcases hk with h | ⟨h1, h2⟩
      · have e1 : g i = t.1.1 := congrArg Prod.fst h
        have e2 : g i = t.1.2 := congrArg Prod.snd h
        rw [← e1, ← e2] at ht
        exact lt_irrefl _ ht
      · have e1 : c (g i) = c t.1.2 := h1
        have e2 : c (g i) = c t.1.1 := h2
        rw [← e1, ← e2] at ht
        exact lt_irrefl _ ht
    · exfalso
      have hs' := s.2
      rcases hk with h | ⟨h1, h2⟩
      · have e1 : s.1.1 = g j := congrArg Prod.fst h
        have e2 : s.1.2 = g j := congrArg Prod.snd h
        rw [e1, e2] at hs'
        exact lt_irrefl _ hs'
      · have e1 : c s.1.1 = c (g j) := h1
        have e2 : c s.1.2 = c (g j) := h2
        rw [e1, e2] at hs'
        exact lt_irrefl _ hs'
    · rcases hk with h | ⟨h1, h2⟩
      · exact congrArg Sum.inr (Subtype.ext h)
      · exfalso
        have hs' := s.2
        have ht := t.2
        have e1 : c s.1.1 = c t.1.2 := h1
        have e2 : c s.1.2 = c t.1.1 := h2
        rw [e1, e2] at hs'
        exact lt_asymm hs' ht
  have hle := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hle
  rw [colorBound, Nat.card_eq_fintype_card]
  exact hle

theorem part5 [Fintype V] (G H : SimpleGraph V) (k : ℕ) (c : V → Fin k)
    (hs : Function.Surjective c) (hc : ∀ x y, (G ⊔ H).Adj x y ↔ c x ≠ c y) :
    (crossed G H).chromaticNumber = colorBound k c := by
  apply le_antisymm (part4 G H k c fun x y h => (hc x y).1 h)
  rw [le_chromaticNumber_iff_colorable]
  rintro n ⟨C⟩
  exact_mod_cast lower G H k c hs hc n C

end OMA.P470456

theorem OMA.solution : type_of% @OMA.S_mo_470456.main :=
  fun _ _ G H => ⟨OMA.P470456.part1 G H, OMA.P470456.part2 G H, OMA.P470456.part3 G H,
    fun k c hc => OMA.P470456.part4 G H k c hc,
    fun k c hs hc => OMA.P470456.part5 G H k c hs hc⟩
