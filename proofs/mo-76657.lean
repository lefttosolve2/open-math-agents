import OMAStatements.S_mo_76657
import Mathlib

namespace OMA.X_mo_76657
open OMA.S_mo_76657

theorem uniq {n : Nat} {B : Triple n → Sign → Bool}
    (h2 : ∀ t s r, s ≠ r → B t s = false ∨ B t r = false)
    {t : Triple n} {s r : Sign} (hs : B t s = true) (hr : B t r = true) : s = r := by
  by_contra hne
  rcases h2 t s r hne with h | h <;> simp_all

end OMA.X_mo_76657

theorem OMA.solution : type_of% @OMA.S_mo_76657.main := by
  intro n rank f
  open OMA.S_mo_76657 in
  constructor
  · rintro ⟨B, h1, h2, h3, h4, h5⟩
    choose g hg using h1
    have key : ∀ t s, B t s = true → s = g t := fun t s hs =>
      OMA.X_mo_76657.uniq h2 hs (hg t)
    refine ⟨g, ?_, ?_, ?_⟩
    · intro t s hts
      exact (key t s (h3 t s hts)).symm
    · intro k a b c d ha hb hc hd
      by_contra hn
      obtain ⟨i, hi⟩ := h4 k a b c d ha hb hc hd (fun i => g (slots k a b c d i)) hn
      have := hg (slots k a b c d i)
      simp_all
    · intro hr
      obtain ⟨r1, r2, r3, ⟨t, s, hs, hts⟩⟩ := h5 hr
      have hgt : g t = s := (key t s hts).symm
      refine ⟨⟨?_, ?_, ?_⟩, t, by rw [hgt]; exact hs⟩
      · intro a b c habc
        by_contra hne
        have := r1 a b c (g (a,b,c)) habc hne
        have := hg (a,b,c)
        simp_all
      · intro a b c
        by_contra hne
        rcases r2 a b c (g (a,b,c)) (g (b,a,c)) hne with h | h
        · have := hg (a,b,c); simp_all
        · have := hg (b,a,c); simp_all
      · intro a b c
        by_contra hne
        rcases r3 a b c (g (a,b,c)) (g (a,c,b)) hne with h | h
        · have := hg (a,b,c); simp_all
        · have := hg (a,c,b); simp_all
  · rintro ⟨g, e1, e2, e3⟩
    refine ⟨fun t s => decide (g t = s), ?_, ?_, ?_, ?_, ?_⟩
    · intro t; exact ⟨g t, by simp⟩
    · intro t s r hne
      by_cases h : g t = s
      · right; simp; intro h'; exact hne (h.symm.trans h')
      · left; simp [h]
    · intro t s h; simp [e1 t s h]
    · intro k a b c d ha hb hc hd p hp
      have hq := e2 k a b c d ha hb hc hd
      have : p ≠ fun i => g (slots k a b c d i) := fun h => hp (h ▸ hq)
      obtain ⟨i, hi⟩ : ∃ i, p i ≠ g (slots k a b c d i) := by
        by_contra hall
        push_neg at hall
        exact this (funext hall)
      exact ⟨i, by simp [Ne.symm hi]⟩
    · intro hr
      obtain ⟨⟨a1, a2, a3⟩, t, ht⟩ := e3 hr
      refine ⟨?_, ?_, ?_, ⟨t, g t, ht, by simp⟩⟩
      · intro a b c s habc hs
        have := a1 a b c habc
        simp
        intro h; rw [h] at this; exact hs this
      · intro a b c s r hne
        by_cases h : g (a,b,c) = s
        · right
          have := a2 a b c
          simp
          intro h'; apply hne; rw [h', h] at this; exact this
        · left; simp [h]
      · intro a b c s r hne
        by_cases h : g (a,b,c) = s
        · right
          have := a3 a b c
          simp
          intro h'; apply hne; rw [h', h] at this; exact this
        · left; simp [h]
