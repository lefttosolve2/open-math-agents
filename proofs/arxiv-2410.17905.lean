import OMAStatements.S_arxiv_2410_17905
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_17905.main := by
  open OMA.S_arxiv_2410_17905 in
  constructor
  · intro X _
    refine ⟨?_,?_,?_,?_⟩
    · intro a b c
      unfold circOfLt
      tauto
    · intro a b c
      unfold circOfLt
      grind
    · intro a b c d
      unfold circOfLt
      grind
    · intro a b c hab hbc hac
      have h1 := lt_or_gt_of_ne hab
      have h2 := lt_or_gt_of_ne hbc
      have h3 := lt_or_gt_of_ne hac
      unfold circOfLt
      grind
  · intro X R ⟨cyc,asymm,tr,tot⟩ z
    have rot {a b c : X} (h : R a b c) : R c a b := cyc _ _ _ (cyc _ _ _ h)
    have distinct {a b c : X} (h : R a b c) : a ≠ b ∧ b ≠ c ∧ a ≠ c := by
      refine ⟨?_,?_,?_⟩
      · rintro rfl
        exact asymm _ _ _ h h
      · rintro rfl
        exact asymm _ _ _ (cyc _ _ _ h) (cyc _ _ _ h)
      · rintro rfl
        exact asymm _ _ _ (rot h) (rot h)
    have opp {a b c : X} (h : R a b c) : ¬ R a c b := by
      intro he
      exact asymm _ _ _ (cyc _ _ _ h) (cyc _ _ _ he)
    let L := cutLt R z
    have ir (a : X) : ¬ L a a := by
      simp only [L,cutLt]
      rintro (⟨h,h'⟩|⟨_,_,h⟩)
      · exact h' h
      · exact (distinct h).2.1 rfl
    have min (a : X) (ha : a ≠ z) : L z a := Or.inl ⟨rfl,ha⟩
    have side {a b : X} (h : L a b) : b ≠ z := by
      rcases h with ⟨_,hb⟩|⟨_,hb,_⟩ <;> exact hb
    have lt {a b : X} (ha : a ≠ z) (h : L a b) : R z a b := by
      rcases h with ⟨ah,_⟩|⟨_,_,hh⟩
      · exact (ha ah).elim
      · exact hh
    have fromR {a b : X} (h : R z a b) : L a b :=
      Or.inr ⟨(distinct h).1.symm,(distinct h).2.2.symm,h⟩
    have trans {a b c : X} (hab : L a b) (hbc : L b c) : L a c := by
      by_cases ha : a = z
      · subst a
        exact min c (side hbc)
      · exact fromR (tr _ _ _ _ (lt ha hab) (lt (side hab) hbc))
    have linear (a b : X) : L a b ∨ a = b ∨ L b a := by
      by_cases he : a = b
      · exact Or.inr (Or.inl he)
      by_cases ha : a = z
      · subst a
        exact Or.inl (min b (Ne.symm he))
      by_cases hb : b = z
      · subst b
        exact Or.inr (Or.inr (min a ha))
      rcases tot z a b (Ne.symm ha) he (Ne.symm hb) with h|h
      · exact Or.inl (fromR h)
      · exact Or.inr (Or.inr (fromR h))
    have chain {a b c : X} (hab : L a b) (hbc : L b c) : R a b c := by
      by_cases ha : a = z
      · subst a
        exact lt (side hab) hbc
      have h1 := lt ha hab
      have h2 := lt (side hab) hbc
      have hn : a ≠ c := by intro h; subst c; exact ir a (trans hab hbc)
      rcases tot a b c (distinct h1).2.1 (distinct h2).2.1 hn with h|h
      · exact h
      · have hbad := tr b z a c (rot h1) (rot h)
        exact (asymm _ _ _ h2 hbad).elim
    refine ⟨⟨ir,fun _ _ _ => trans,linear⟩,min,?_,?_⟩
    · intro a b c
      unfold circOfLt
      constructor
      · rintro (⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩)
        · exact chain h1 h2
        · exact rot (chain h1 h2)
        · exact cyc _ _ _ (chain h1 h2)
      · intro h
        have orient := distinct h
        have l1 := (linear a b).imp_right (fun t => t.resolve_left orient.1)
        have l2 := (linear b c).imp_right (fun t => t.resolve_left orient.2.1)
        have l3 := (linear a c).imp_right (fun t => t.resolve_left orient.2.2)
        rcases l1 with hab|hba <;> rcases l2 with hbc|hcb <;> rcases l3 with hac|hca
        · exact Or.inl ⟨hab,hbc⟩
        · exact Or.inl ⟨hab,hbc⟩
        · exact (opp h (chain hac hcb)).elim
        · exact Or.inr (Or.inr ⟨hca,hab⟩)
        · exact (asymm _ _ _ h (chain hba hac)).elim
        · exact Or.inr (Or.inl ⟨hbc,hca⟩)
        · exact (asymm _ _ _ h (chain hba hac)).elim
        · exact (opp h (rot (chain hcb hba))).elim
    · intro c d hd hn x
      constructor
      · exact fun h => chain h.1 h.2
      · intro h
        have hs := distinct h
        have hcd : L c d := by
          by_cases hc : c = z
          · subst c
            exact min d hd
          · rcases tot z c d (Ne.symm hc) hs.2.2 (Ne.symm hd) with t|t
            · exact fromR t
            · exact (hn (rot t)).elim
        constructor
        · rcases linear c x with t|t|t
          · exact t
          · exact (hs.1 t).elim
          · exact (asymm _ _ _ h (chain t hcd)).elim
        · rcases linear x d with t|t|t
          · exact t
          · exact (hs.2.1 t).elim
          · exact (opp h (chain hcd t)).elim
