import OMAStatements.S_mo_477089
import Mathlib

def OMA.L5 : AddSubgroup (ℤ × ℤ) where
  carrier := {z | (5 : ℤ) ∣ z.1 + 2 * z.2}
  add_mem' := by
    intro a b ha hb
    have h : (a + b).1 + 2 * (a + b).2 = (a.1 + 2 * a.2) + (b.1 + 2 * b.2) := by
      simp only [Prod.fst_add, Prod.snd_add]; ring
    show (5 : ℤ) ∣ _
    rw [h]; exact dvd_add ha hb
  zero_mem' := by show (5 : ℤ) ∣ _; simp
  neg_mem' := by
    intro a ha
    have h : (-a).1 + 2 * (-a).2 = -(a.1 + 2 * a.2) := by
      simp only [Prod.fst_neg, Prod.snd_neg]; ring
    show (5 : ℤ) ∣ _
    rw [h]; exact (dvd_neg).mpr ha

def OMA.L7 : AddSubgroup (ℤ × ℤ) where
  carrier := {z | (7 : ℤ) ∣ z.1 + 2 * z.2}
  add_mem' := by
    intro a b ha hb
    have h : (a + b).1 + 2 * (a + b).2 = (a.1 + 2 * a.2) + (b.1 + 2 * b.2) := by
      simp only [Prod.fst_add, Prod.snd_add]; ring
    show (7 : ℤ) ∣ _
    rw [h]; exact dvd_add ha hb
  zero_mem' := by show (7 : ℤ) ∣ _; simp
  neg_mem' := by
    intro a ha
    have h : (-a).1 + 2 * (-a).2 = -(a.1 + 2 * a.2) := by
      simp only [Prod.fst_neg, Prod.snd_neg]; ring
    show (7 : ℤ) ∣ _
    rw [h]; exact (dvd_neg).mpr ha

open OMA.S_mo_477089 in
theorem OMA.solution : type_of% @OMA.S_mo_477089.main := by
  refine ⟨⟨OMA.L5, ?_⟩, ⟨OMA.L7, ?_⟩⟩
  · rintro ⟨x, y⟩
    have key : ∀ c0 d0 : ℤ, (c0, d0) ∈ plus → (5 : ℤ) ∣ (x - c0) + 2 * (y - d0) →
        ∃! q : (ℤ × ℤ) × (ℤ × ℤ), q.1 ∈ OMA.L5 ∧ q.2 ∈ plus ∧ q.1 + q.2 = (x, y) := by
      intro c0 d0 hp0 hd0
      refine ⟨((x - c0, y - d0), (c0, d0)), ⟨hd0, hp0, by simp⟩, ?_⟩
      rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨hL, hp, hsum⟩
      change (5 : ℤ) ∣ a + 2 * b at hL
      simp only [Prod.mk_add_mk, Prod.mk.injEq] at hsum
      obtain ⟨h1, h2⟩ := hsum
      simp only [plus, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp hp0
      simp only [Prod.mk.injEq]
      omega
    have hr : (x + 2 * y) % 5 = 0 ∨ (x + 2 * y) % 5 = 1 ∨ (x + 2 * y) % 5 = 2 ∨
        (x + 2 * y) % 5 = 3 ∨ (x + 2 * y) % 5 = 4 := by omega
    rcases hr with h | h | h | h | h
    · exact key 0 0 (by simp [plus]) (by omega)
    · exact key 1 0 (by simp [plus]) (by omega)
    · exact key 0 1 (by simp [plus]) (by omega)
    · exact key 0 (-1) (by simp [plus]) (by omega)
    · exact key (-1) 0 (by simp [plus]) (by omega)
  · rintro ⟨x, y⟩
    have key : ∀ c0 d0 : ℤ, (c0, d0) ∈ rosette → (7 : ℤ) ∣ (x - c0) + 2 * (y - d0) →
        ∃! q : (ℤ × ℤ) × (ℤ × ℤ), q.1 ∈ OMA.L7 ∧ q.2 ∈ rosette ∧ q.1 + q.2 = (x, y) := by
      intro c0 d0 hp0 hd0
      refine ⟨((x - c0, y - d0), (c0, d0)), ⟨hd0, hp0, by simp⟩, ?_⟩
      rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨hL, hp, hsum⟩
      change (7 : ℤ) ∣ a + 2 * b at hL
      simp only [Prod.mk_add_mk, Prod.mk.injEq] at hsum
      obtain ⟨h1, h2⟩ := hsum
      simp only [rosette, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp hp0
      simp only [Prod.mk.injEq]
      omega
    have hr : (x + 2 * y) % 7 = 0 ∨ (x + 2 * y) % 7 = 1 ∨ (x + 2 * y) % 7 = 2 ∨
        (x + 2 * y) % 7 = 3 ∨ (x + 2 * y) % 7 = 4 ∨ (x + 2 * y) % 7 = 5 ∨
        (x + 2 * y) % 7 = 6 := by omega
    rcases hr with h | h | h | h | h | h | h
    · exact key 0 0 (by simp [rosette]) (by omega)
    · exact key 1 0 (by simp [rosette]) (by omega)
    · exact key 0 1 (by simp [rosette]) (by omega)
    · exact key 1 1 (by simp [rosette]) (by omega)
    · exact key (-1) (-1) (by simp [rosette]) (by omega)
    · exact key 0 (-1) (by simp [rosette]) (by omega)
    · exact key (-1) 0 (by simp [rosette]) (by omega)
