import OMAStatements.S_mo_470456
import Mathlib

/-!
Clauses (1) and (2) are direct: `rawAdjacent x x` is an edge between the two coordinates of `x`.
Clause (3): the diagonal `v ↦ (v, v)` is a graph homomorphism into `crossed G H`.
Clause (4): colour a pair with its colour class when both coordinates have the same colour,
and otherwise with the pair (or its swap) whose colours increase.
Clause (5): the diagonal pairs of one representative per colour together with the increasing
pairs form a clique of size `colorBound k c`.
-/

open SimpleGraph in
open OMA.S_mo_470456 in
theorem OMA.solution : type_of% @OMA.S_mo_470456.main := by
  classical
  intro V _ G H
  have hcardg : ∀ (k : ℕ) (c : V → Fin k),
      Nat.card (Fin k ⊕ {x : V × V // c x.1 < c x.2}) = colorBound k c := by
    intro k c
    rw [colorBound, Nat.card_sum, Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin]
  have h4 : ∀ (k : ℕ) (c : V → Fin k), (∀ x y, (G ⊔ H).Adj x y → c x ≠ c y) →
      (crossed G H).chromaticNumber ≤ colorBound k c := by
    intro k c hc
    obtain ⟨col, hinl, hinr⟩ : ∃ col : V × V → Fin k ⊕ {x : V × V // c x.1 < c x.2},
        (∀ x γ, col x = Sum.inl γ → c x.1 = γ ∧ c x.2 = γ) ∧
        (∀ x z, col x = Sum.inr z → x = z.1 ∨ x = (z.1.2, z.1.1)) := by
      refine ⟨fun x => if h : c x.1 < c x.2 then Sum.inr ⟨x, h⟩ else
        if h' : c x.2 < c x.1 then Sum.inr ⟨(x.2, x.1), h'⟩ else Sum.inl (c x.1), ?_, ?_⟩
      · intro x γ h
        beta_reduce at h
        split_ifs at h with h1 h2
        cases h
        exact ⟨rfl, le_antisymm (not_lt.1 h1) (not_lt.1 h2)⟩
      · intro x z h
        beta_reduce at h
        split_ifs at h with h1 h2
        · cases h
          exact Or.inl rfl
        · cases h
          exact Or.inr rfl
    have valid : ∀ x y, (crossed G H).Adj x y → col x ≠ col y := by
      rintro x y ⟨hne, hr⟩ heq
      rcases hx : col x with γ | z
      · obtain ⟨a1, a2⟩ := hinl x γ hx
        obtain ⟨b1, b2⟩ := hinl y γ (heq.symm.trans hx)
        rcases hr with h | h
        · exact hc _ _ h (a1.trans b2.symm)
        · exact hc _ _ h (a2.trans b1.symm)
      · have hzy := hinr y z (heq.symm.trans hx)
        rcases hinr x z hx with rfl | rfl <;> rcases hzy with rfl | rfl
        · exact hne rfl
        · rcases hr with h | h
          · exact h.ne rfl
          · exact h.ne rfl
        · rcases hr with h | h
          · exact h.ne rfl
          · exact h.ne rfl
        · exact hne rfl
    have hC := (Coloring.mk (G := crossed G H) col
      (fun {x y} h => valid x y h)).colorable.chromaticNumber_le
    rw [← Nat.card_eq_fintype_card, hcardg k c] at hC
    exact hC
  refine ⟨?_, ?_, ?_, h4, ?_⟩
  · constructor
    · rintro ⟨x, h | h⟩
      · exact ⟨_, _, h⟩
      · exact ⟨_, _, h⟩
    · rintro ⟨a, b, h⟩
      exact ⟨(a, b), Or.inl h⟩
  · constructor
    · rintro ⟨k, f, hf⟩ ⟨a, b, h⟩
      exact hf (a, b) (a, b) (Or.inl h) rfl
    · intro h
      refine ⟨1, fun _ => 0, ?_⟩
      rintro x y (h' | h') _ <;> exact h ⟨_, _, h'⟩
  · have φ : (G ⊔ H) →g crossed G H :=
      ⟨fun v => (v, v), fun {a b} h => ⟨fun e => h.ne (Prod.mk.inj e).1, Or.inl h⟩⟩
    exact chromaticNumber_mono_of_hom φ
  · intro k c hsurj hiff
    refine le_antisymm (h4 k c (fun x y h => (hiff x y).1 h)) ?_
    obtain ⟨r, hr⟩ : ∃ r : Fin k → V, ∀ α, c (r α) = α :=
      ⟨Function.surjInv hsurj, Function.surjInv_eq hsurj⟩
    have hmixed : ∀ α (q : {x : V × V // c x.1 < c x.2}), (crossed G H).Adj (r α, r α) q.1 := by
      intro α q
      refine ⟨fun h => ?_, ?_⟩
      · have h2 := q.2
        rw [← h] at h2
        exact lt_irrefl _ h2
      · by_cases e : c (r α) = c q.1.2
        · refine Or.inr ((hiff _ _).2 ?_)
          rw [e]
          exact (ne_of_lt q.2).symm
        · exact Or.inl ((hiff _ _).2 e)
    refine le_chromaticNumber_of_pairwise_adj (hcardg k c).ge
      (Sum.elim (fun α => (r α, r α)) (fun p : {x : V × V // c x.1 < c x.2} => p.1)) ?_
    rintro (α | p) (β | q) hij
    · have hab : α ≠ β := fun e => hij (congrArg Sum.inl e)
      refine ⟨fun h => hab ((hr α).symm.trans ((congrArg c (Prod.mk.inj h).1).trans (hr β))),
        Or.inl ((hiff _ _).2 ?_)⟩
      show c (r α) ≠ c (r β)
      rw [hr, hr]
      exact hab
    · exact hmixed α q
    · exact (hmixed β p).symm
    · refine ⟨fun h => hij (congrArg Sum.inr (Subtype.ext h)), ?_⟩
      show (G ⊔ H).Adj p.1.1 q.1.2 ∨ (G ⊔ H).Adj p.1.2 q.1.1
      by_cases h1 : c p.1.1 = c q.1.2
      · refine Or.inr ((hiff _ _).2 fun h2 => ?_)
        have hp := p.2
        rw [h1, h2] at hp
        exact lt_asymm q.2 hp
      · exact Or.inl ((hiff _ _).2 h1)
