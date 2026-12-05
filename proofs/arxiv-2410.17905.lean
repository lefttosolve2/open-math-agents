import OMAStatements.S_arxiv_2410_17905
import Mathlib

/-!
Part 1: the axioms for the circular order of a linear order follow by case analysis on the
comparisons, each case being closed by the `order` tactic.
Part 2: from the circular order axioms we derive that `R` forces distinct points and the key
fact `R z x y → R z y w → R x y w`. Then the cut order is a strict linear order, two
consecutive cut comparisons give the circular relation (lemma `E`), and conversely `R x y w`
yields a cyclic arrangement since the other arrangements contradict asymmetry. The interval
clause follows from `cutLt c d`, obtained from totality and `¬ R c z d`.
-/

open OMA.S_arxiv_2410_17905 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2410_17905.main := by
  refine ⟨?_, ?_⟩
  · intro X _
    simp only [IsCircularOrder, circOfLt]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro a b c (h | h | h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · intro a b c h h'
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> order
    · intro a b c d h h'
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        rcases lt_or_ge a b with p | p <;> rcases lt_or_ge b d with q | q <;>
        rcases lt_or_ge d a with r | r <;>
        first
        | exact Or.inl ⟨p, q⟩
        | exact Or.inr (Or.inl ⟨q, r⟩)
        | exact Or.inr (Or.inr ⟨r, p⟩)
        | (exfalso; order)
    · intro a b c hab hbc hac
      rcases lt_or_gt_of_ne hab with p | p <;> rcases lt_or_gt_of_ne hbc with q | q <;>
        rcases lt_or_gt_of_ne hac with r | r <;>
        first
        | exact Or.inl (Or.inl ⟨p, q⟩)
        | exact Or.inl (Or.inr (Or.inl ⟨q, r⟩))
        | exact Or.inl (Or.inr (Or.inr ⟨r, p⟩))
        | exact Or.inr (Or.inl ⟨r, q⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨q, p⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨p, r⟩))
  · intro X R hR z
    obtain ⟨cyc, asym, trans, tot⟩ := hR
    have H0a : ∀ a c, ¬ R a a c := fun a c h => asym a a c h h
    have H0b : ∀ a b, ¬ R a b b := fun a b h => H0a b a (cyc a b b h)
    have H0c : ∀ a b, ¬ R a b a := fun a b h => H0a a b (cyc b a a (cyc a b a h))
    have H1 : ∀ x y w, R z x y → R z y w → R x y w := by
      intro x y w h1 h2
      exact cyc w x y (cyc y w x (trans y w z x (cyc z y w h2) (cyc x y z (cyc z x y h1))))
    have hirr : ∀ a, ¬ cutLt R z a a := by
      rintro a (⟨h1, h2⟩ | ⟨_, _, h⟩)
      · exact h2 h1
      · exact H0b z a h
    have htr : ∀ a b c, cutLt R z a b → cutLt R z b c → cutLt R z a c := by
      rintro a b c (⟨ha, hb⟩ | ⟨ha, hb, hab⟩) (⟨hb', hc⟩ | ⟨_, hc, hbc⟩)
      · exact absurd hb' hb
      · exact Or.inl ⟨ha, hc⟩
      · exact absurd hb' hb
      · exact Or.inr ⟨ha, hc, trans z a b c hab hbc⟩
    have htot : ∀ a b, cutLt R z a b ∨ a = b ∨ cutLt R z b a := by
      intro a b
      by_cases ha : a = z <;> by_cases hb : b = z
      · exact Or.inr (Or.inl (ha.trans hb.symm))
      · exact Or.inl (Or.inl ⟨ha, hb⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hb, ha⟩))
      · by_cases hab : a = b
        · exact Or.inr (Or.inl hab)
        · rcases tot z a b (Ne.symm ha) hab (Ne.symm hb) with h | h
          · exact Or.inl (Or.inr ⟨ha, hb, h⟩)
          · exact Or.inr (Or.inr (Or.inr ⟨hb, ha, h⟩))
    have hz : ∀ x, x ≠ z → cutLt R z z x := fun x hx => Or.inl ⟨rfl, hx⟩
    have E : ∀ x y w, cutLt R z x y → cutLt R z y w → R x y w := by
      rintro x y w (⟨rfl, hy⟩ | ⟨_, hy, hxy⟩) (⟨hy', _⟩ | ⟨_, _, hyw⟩)
      · exact absurd hy' hy
      · exact hyw
      · exact absurd hy' hy
      · exact H1 x y w hxy hyw
    have Eback : ∀ x y w, R x y w → circOfLt (cutLt R z) x y w := by
      intro x y w h
      have hxy : x ≠ y := fun e => by subst e; exact H0a _ _ h
      have hyw : y ≠ w := fun e => by subst e; exact H0b _ _ h
      have hxw : x ≠ w := fun e => by subst e; exact H0c _ _ h
      have c1 : ¬ R y x w := asym x y w h
      have c3 : ¬ R w y x := asym y w x (cyc x y w h)
      have c2 : ¬ R x w y := fun h' => c3 (cyc x w y h')
      show (cutLt R z x y ∧ cutLt R z y w) ∨ (cutLt R z y w ∧ cutLt R z w x) ∨
        (cutLt R z w x ∧ cutLt R z x y)
      rcases htot x y with h1 | h1 | h1
      · rcases htot y w with h2 | h2 | h2
        · exact Or.inl ⟨h1, h2⟩
        · exact absurd h2 hyw
        · rcases htot w x with h3 | h3 | h3
          · exact Or.inr (Or.inr ⟨h3, h1⟩)
          · exact absurd h3 (Ne.symm hxw)
          · exact absurd (E x w y h3 h2) c2
      · exact absurd h1 hxy
      · rcases htot y w with h2 | h2 | h2
        · rcases htot w x with h3 | h3 | h3
          · exact Or.inr (Or.inl ⟨h2, h3⟩)
          · exact absurd h3 (Ne.symm hxw)
          · exact absurd (E y x w h1 h3) c1
        · exact absurd h2 hyw
        · exact absurd (E w y x h2 h1) c3
    have hf : ∀ c d, d ≠ z → ¬ R c z d → ∀ x,
        (cutLt R z c x ∧ cutLt R z x d ↔ R c x d) := by
      intro c d hd hn x
      refine ⟨fun h => E c x d h.1 h.2, fun h => ?_⟩
      have hcd' : c ≠ d := fun e => by subst e; exact H0c _ _ h
      have hcd : cutLt R z c d := by
        by_cases hc : c = z
        · exact Or.inl ⟨hc, hd⟩
        · rcases tot c z d hc (Ne.symm hd) hcd' with h' | h'
          · exact absurd h' hn
          · exact Or.inr ⟨hc, hd, cyc d z c (cyc c d z h')⟩
      rcases Eback c x d h with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h1
      · exact absurd (htr c d c hcd h2) (hirr c)
      · exact absurd (htr c d c hcd h1) (hirr c)
    refine ⟨⟨hirr, htr, htot⟩, hz, fun x y w => ⟨?_, Eback x y w⟩, hf⟩
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact E x y w h1 h2
    · exact cyc w x y (cyc y w x (E y w x h1 h2))
    · exact cyc w x y (E w x y h1 h2)
