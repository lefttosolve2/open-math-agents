import OMAStatements.S_arxiv_1904_10202
import Mathlib

open OMA.S_arxiv_1904_10202

private theorem mem_pal {A : Type} [DecidableEq A] (w p : List A) :
    p ∈ palFactors w ↔ p <:+: w ∧ p.reverse = p := by
  unfold palFactors
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_sublists]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨h.1.sublist, h⟩

/-- The palindromic factors of `v ++ [a]` that are not factors of `v`. -/
private noncomputable def newPal {A : Type} [DecidableEq A] (v : List A) (a : A) :
    Finset (List A) := by
  classical
  exact (palFactors (v ++ [a])).filter (fun p => ¬ p <:+: v)

private theorem mem_new {A : Type} [DecidableEq A] (v : List A) (a : A) (p : List A) :
    p ∈ newPal v a ↔ p <:+ v ++ [a] ∧ p.reverse = p ∧ ¬ p <:+: v := by
  unfold newPal
  simp only [Finset.mem_filter, mem_pal]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rcases List.infix_concat_iff.mp h1 with h | h
    · exact ⟨h, h2, h3⟩
    · exact absurd h h3
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1.isInfix, h2⟩, h3⟩

private theorem new_card_le_one {A : Type} [DecidableEq A] (v : List A) (a : A) :
    (newPal v a).card ≤ 1 := by
  rw [Finset.card_le_one]
  -- it suffices to treat the case where `q` is not longer than `p`
  have key : ∀ p q : List A, p ∈ newPal v a → q ∈ newPal v a → q.length ≤ p.length → p = q := by
    intro p q hp hq hlen
    rw [mem_new] at hp hq
    obtain ⟨hp1, hp2, hp3⟩ := hp
    obtain ⟨hq1, hq2, hq3⟩ := hq
    have hqp : q <:+ p := List.suffix_of_suffix_length_le hq1 hp1 hlen
    by_contra hne
    have hlt : q.length < p.length := by
      rcases Nat.lt_or_ge q.length p.length with h | h
      · exact h
      · exact absurd (hqp.eq_of_length (by omega)).symm hne
    -- `q` is also a prefix of `p`
    have hpre : q <+: p := by
      have := List.reverse_prefix.mpr hqp
      rwa [hp2, hq2] at this
    -- `p` is nonempty, so it ends with `a`
    rcases List.suffix_concat_iff.mp hp1 with h | ⟨t, rfl, ht⟩
    · subst h; simp at hlt
    · rcases List.prefix_concat_iff.mp hpre with h | h
      · rw [h] at hlt; exact absurd hlt (lt_irrefl _)
      · exact hq3 (h.isInfix.trans ht.isInfix)
  intro p hp q hq
  rcases Nat.le_total q.length p.length with h | h
  · exact key p q hp hq h
  · exact (key q p hq hp h).symm

private theorem pal_concat {A : Type} [DecidableEq A] (v : List A) (a : A) :
    (palFactors (v ++ [a])).card = (palFactors v).card + (newPal v a).card := by
  classical
  have hunion : palFactors (v ++ [a]) = palFactors v ∪ newPal v a := by
    ext p
    simp only [Finset.mem_union, mem_pal, mem_new]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : p <:+: v
      · exact Or.inl ⟨h3, h2⟩
      · rcases List.infix_concat_iff.mp h1 with h | h
        · exact Or.inr ⟨h, h2, h3⟩
        · exact absurd h h3
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, _⟩)
      · exact ⟨h1.trans (List.prefix_append v [a]).isInfix, h2⟩
      · exact ⟨h1.isInfix, h2⟩
  have hdisj : Disjoint (palFactors v) (newPal v a) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    exact ((mem_new v a p).mp hq).2.2 ((mem_pal v p).mp hp).1
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private theorem new_nonempty_iff {A : Type} [DecidableEq A] (v : List A) (a : A) :
    (newPal v a).card = 1 ↔ HasUniquePalSuffix (v ++ [a]) := by
  have hle := new_card_le_one v a
  unfold HasUniquePalSuffix
  rw [List.dropLast_concat]
  constructor
  · intro h
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (newPal v a).card)
    exact ⟨p, (mem_new v a p).mp hp⟩
  · rintro ⟨p, hp⟩
    have : 0 < (newPal v a).card := Finset.card_pos.mpr ⟨p, (mem_new v a p).mpr hp⟩
    omega

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_10202.main := by
  intro A _ w
  induction w using List.reverseRecOn with
  | nil =>
    have h : palFactors ([] : List A) = {[]} := by
      ext p
      rw [mem_pal]
      simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨h, _⟩; exact List.eq_nil_of_infix_nil h
      · rintro rfl; exact ⟨List.infix_refl _, rfl⟩
    refine ⟨by simp [h], ?_⟩
    constructor
    · intro _ v hv hne
      exact absurd (List.eq_nil_of_prefix_nil hv) hne
    · intro _
      simp [h]
  | append_singleton v a ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hc := pal_concat v a
    have hn := new_card_le_one v a
    have hlen : (v ++ [a]).length = v.length + 1 := by simp
    refine ⟨by omega, ?_⟩
    constructor
    · intro heq u hu hne
      have h1 : (palFactors v).card = v.length + 1 := by omega
      have h2 : (newPal v a).card = 1 := by omega
      rcases List.prefix_concat_iff.mp hu with h | h
      · subst h; exact (new_nonempty_iff v a).mp h2
      · exact ih2.mp h1 u h hne
    · intro hall
      have h1 : (palFactors v).card = v.length + 1 :=
        ih2.mpr fun u hu hne => hall u (hu.trans (List.prefix_append v [a])) hne
      have h2 : (newPal v a).card = 1 :=
        (new_nonempty_iff v a).mpr (hall _ (List.prefix_refl _) (by simp))
      omega
