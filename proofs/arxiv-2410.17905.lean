import OMAStatements.S_arxiv_2410_17905
import Mathlib

open OMA.S_arxiv_2410_17905

namespace OMA.P_arxiv_2410_17905

section
variable {X : Type*} {R : X → X → X → Prop}

lemma ne12 (hR : IsCircularOrder R) {a b c : X} (h : R a b c) : a ≠ b := by
  rintro rfl; exact hR.2.1 _ _ _ h h

lemma ne23 (hR : IsCircularOrder R) {a b c : X} (h : R a b c) : b ≠ c :=
  ne12 hR (hR.1 _ _ _ h)

lemma ne13 (hR : IsCircularOrder R) {a b c : X} (h : R a b c) : a ≠ c :=
  (ne12 hR (hR.1 _ _ _ (hR.1 _ _ _ h))).symm

lemma not_rev (hR : IsCircularOrder R) {a b c : X} (h : R a b c) : ¬ R a c b := by
  intro h'
  exact hR.2.1 _ _ _ h (hR.1 _ _ _ (hR.1 _ _ _ h'))

/-- Two consecutive cut-order steps give the circular relation. -/
lemma chain (hR : IsCircularOrder R) (z : X) {a b c : X} (h1 : cutLt R z a b)
    (h2 : cutLt R z b c) : R a b c := by
  rcases h1 with ⟨rfl, hb⟩ | ⟨ha, hb, hab⟩
  · rcases h2 with ⟨rfl, _⟩ | ⟨_, _, hbc⟩
    · exact absurd rfl hb
    · exact hbc
  · rcases h2 with ⟨rfl, _⟩ | ⟨_, hc, hbc⟩
    · exact absurd rfl hb
    · have hac : R z a c := hR.2.2.1 _ _ _ _ hab hbc
      have dab := ne23 hR hab
      have dbc := ne23 hR hbc
      have dac := ne23 hR hac
      rcases hR.2.2.2 a b c dab dbc dac with h | h
      · exact h
      · exfalso
        -- R a c b gives R b a c; with R b c z get R b a z, i.e. R z b a
        have h3 : R b a c := hR.1 _ _ _ (hR.1 _ _ _ h)
        have h4 : R b c z := hR.1 _ _ _ hbc
        have h5 : R b a z := hR.2.2.1 _ _ _ _ h3 h4
        have h6 : R z b a := hR.1 _ _ _ (hR.1 _ _ _ h5)
        exact not_rev hR hab h6

lemma cut_irrefl (hR : IsCircularOrder R) (z a : X) : ¬ cutLt R z a a := by
  rintro (⟨h1, h2⟩ | ⟨_, _, h⟩)
  · exact h2 h1
  · exact ne23 hR h rfl

lemma cut_trans (hR : IsCircularOrder R) (z : X) {a b c : X} (h1 : cutLt R z a b)
    (h2 : cutLt R z b c) : cutLt R z a c := by
  have hc : c ≠ z := by
    rcases h2 with ⟨_, h⟩ | ⟨_, h, _⟩ <;> exact h
  rcases h1 with ⟨rfl, _⟩ | ⟨ha, hb, hab⟩
  · exact Or.inl ⟨rfl, hc⟩
  · rcases h2 with ⟨rfl, _⟩ | ⟨_, _, hbc⟩
    · exact absurd rfl hb
    · exact Or.inr ⟨ha, hc, hR.2.2.1 _ _ _ _ hab hbc⟩

lemma cut_total (hR : IsCircularOrder R) (z a b : X) :
    cutLt R z a b ∨ a = b ∨ cutLt R z b a := by
  by_cases hab : a = b
  · exact Or.inr (Or.inl hab)
  by_cases ha : a = z
  · subst ha; exact Or.inl (Or.inl ⟨rfl, Ne.symm hab⟩)
  by_cases hb : b = z
  · subst hb; exact Or.inr (Or.inr (Or.inl ⟨rfl, ha⟩))
  rcases hR.2.2.2 z a b (Ne.symm ha) hab (Ne.symm hb) with h | h
  · exact Or.inl (Or.inr ⟨ha, hb, h⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨hb, ha, h⟩))

/-- For a strict total order, distinct points are in one of the two circular orientations. -/
lemma circ_total {lt : X → X → Prop} (htot : ∀ a b, lt a b ∨ a = b ∨ lt b a)
    {x y w : X} (hxy : x ≠ y) (hyw : y ≠ w) (hxw : x ≠ w) :
    circOfLt lt x y w ∨ circOfLt lt x w y := by
  unfold circOfLt
  rcases htot x y with h1 | h1 | h1 <;> [skip; exact absurd h1 hxy; skip] <;>
  rcases htot y w with h2 | h2 | h2 <;> [skip; exact absurd h2 hyw; skip; skip; exact absurd h2 hyw; skip] <;>
  rcases htot x w with h3 | h3 | h3 <;> first | exact absurd h3 hxw | tauto

lemma circ_iff (hR : IsCircularOrder R) (z x y w : X) :
    circOfLt (cutLt R z) x y w ↔ R x y w := by
  have fwd : ∀ x y w, circOfLt (cutLt R z) x y w → R x y w := by
    intro x y w h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact chain hR z h1 h2
    · exact hR.1 _ _ _ (hR.1 _ _ _ (chain hR z h1 h2))
    · exact hR.1 _ _ _ (chain hR z h1 h2)
  refine ⟨fwd x y w, fun h => ?_⟩
  rcases circ_total (cut_total hR z) (ne12 hR h) (ne23 hR h) (ne13 hR h) with h' | h'
  · exact h'
  · exact absurd (fwd _ _ _ h') (not_rev hR h)

end

end OMA.P_arxiv_2410_17905

open OMA.P_arxiv_2410_17905 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2410_17905.main := by
  refine ⟨?_, ?_⟩
  · intro X _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b c h; unfold circOfLt at *; tauto
    · intro a b c h h'; unfold circOfLt at *
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> order
    · intro a b c d h h'; unfold circOfLt at *
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        first
        | (exfalso; order)
        | (left; constructor <;> order)
        | (right; left; constructor <;> order)
        | (right; right; constructor <;> order)
    · intro a b c hab hbc hac
      exact circ_total (fun a b => lt_trichotomy a b) hab hbc hac
  · intro X R hR z
    refine ⟨⟨cut_irrefl hR z, fun a b c => cut_trans hR z, cut_total hR z⟩, ?_, circ_iff hR z, ?_⟩
    · intro x hx; exact Or.inl ⟨rfl, hx⟩
    · intro c d hd hczd x
      refine ⟨fun h => chain hR z h.1 h.2, fun h => ?_⟩
      have hx : x ≠ z := by rintro rfl; exact hczd h
      have hzd : cutLt R z z d := Or.inl ⟨rfl, hd⟩
      rcases (circ_iff hR z c x d).2 h with h' | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h'
      · exact absurd ((circ_iff hR z c z d).1 (Or.inr (Or.inl ⟨hzd, h2⟩))) hczd
      · exact absurd ((circ_iff hR z c z d).1 (Or.inr (Or.inl ⟨hzd, h1⟩))) hczd
