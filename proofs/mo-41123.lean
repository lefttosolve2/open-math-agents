import OMAStatements.S_mo_41123
import Mathlib

/-!
Fix an edge `{a, b}`.  If every edge contains `a` (or every edge contains `b`) we have a star.
Otherwise some edge `{b, c}` misses `a` and some edge `{a, d}` misses `b`; these meet, so `c = d`.
Every edge meets `{a, b}`, `{b, c}` and `{a, c}`, and no point lies in all three, so both endpoints
of every edge are among `a, b, c`.
-/

private lemma pair_of_mem {α : Type} [DecidableEq α] {s : Finset α} {b : α} (hs : s.card = 2)
    (hb : b ∈ s) : ∃ c, c ≠ b ∧ s = {b, c} := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl
  · exact ⟨y, fun h => hxy h.symm, rfl⟩
  · exact ⟨x, hxy, Finset.pair_comm _ _⟩

theorem OMA.solution : type_of% @OMA.S_mo_41123.main := by
  intro α ι _ E hne hcard hint
  obtain ⟨i0⟩ := hne
  obtain ⟨a, b, hab, h0⟩ := Finset.card_eq_two.1 (hcard i0)
  by_cases ha : ∀ i, a ∈ E i
  · exact Or.inl ⟨a, ha⟩
  by_cases hb : ∀ i, b ∈ E i
  · exact Or.inl ⟨b, hb⟩
  push Not at ha hb
  obtain ⟨i1, hi1⟩ := ha
  obtain ⟨i2, hi2⟩ := hb
  have hb1 : b ∈ E i1 := by
    obtain ⟨p, hp⟩ := hint i0 i1
    rw [Finset.mem_inter, h0, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with ⟨rfl | rfl, hp⟩
    · exact absurd hp hi1
    · exact hp
  have ha2 : a ∈ E i2 := by
    obtain ⟨p, hp⟩ := hint i0 i2
    rw [Finset.mem_inter, h0, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with ⟨rfl | rfl, hp⟩
    · exact hp
    · exact absurd hp hi2
  obtain ⟨c, hcb, h1⟩ := pair_of_mem (hcard i1) hb1
  obtain ⟨d, hda, h2⟩ := pair_of_mem (hcard i2) ha2
  rw [h1] at hi1
  rw [h2] at hi2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi1 hi2
  have hcd : c = d := by
    obtain ⟨p, hp⟩ := hint i1 i2
    rw [h1, h2] at hp
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with ⟨rfl | rfl, rfl | rfl⟩
    · exact absurd rfl hab
    · exact absurd rfl hi2.2
    · exact absurd rfl hi1.2
    · rfl
  subst hcd
  right
  refine ⟨a, b, c, fun i => ?_⟩
  obtain ⟨x, y, hxy, hi⟩ := Finset.card_eq_two.1 (hcard i)
  have m0 := hint i i0
  have m1 := hint i i1
  have m2 := hint i i2
  rw [hi, h0] at m0
  rw [hi, h1] at m1
  rw [hi, h2] at m2
  rw [hi]
  obtain ⟨p0, hp0⟩ := m0
  obtain ⟨p1, hp1⟩ := m1
  obtain ⟨p2, hp2⟩ := m2
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hp0 hp1 hp2
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
  have hac : a ≠ c := hi1.2
  grind
