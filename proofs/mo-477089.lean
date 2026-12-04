import OMAStatements.S_mo_477089
import Mathlib

/-- The lattice of points with x + 2y divisible by m. -/
def OMA.lat (m : ℤ) : AddSubgroup (ℤ × ℤ) where
  carrier := {p | m ∣ p.1 + 2 * p.2}
  add_mem' := by
    intro a b ha hb
    have : (a + b).1 + 2 * (a + b).2 = (a.1 + 2 * a.2) + (b.1 + 2 * b.2) := by
      simp only [Prod.fst_add, Prod.snd_add]; ring
    show m ∣ (a + b).1 + 2 * (a + b).2
    rw [this]; exact dvd_add ha hb
  zero_mem' := by show m ∣ (0 : ℤ × ℤ).1 + 2 * (0 : ℤ × ℤ).2; simp
  neg_mem' := by
    intro a ha
    have : (-a).1 + 2 * (-a).2 = -(a.1 + 2 * a.2) := by
      simp only [Prod.fst_neg, Prod.snd_neg]; ring
    show m ∣ (-a).1 + 2 * (-a).2
    rw [this]; exact (dvd_neg).mpr ha

theorem OMA.mem_lat (m : ℤ) (p : ℤ × ℤ) : p ∈ OMA.lat m ↔ m ∣ p.1 + 2 * p.2 := Iff.rfl

open OMA.S_mo_477089 in
-- The shapes are complete residue systems for x + 2y modulo 5 and modulo 7.
theorem OMA.solution : type_of% @OMA.S_mo_477089.main := by
  constructor
  · refine ⟨OMA.lat 5, ?_⟩
    rintro ⟨x, y⟩
    have hr : (x + 2 * y) % 5 = 0 ∨ (x + 2 * y) % 5 = 1 ∨ (x + 2 * y) % 5 = 2 ∨
        (x + 2 * y) % 5 = 3 ∨ (x + 2 * y) % 5 = 4 := by omega
    have huniq : ∀ t0 : ℤ × ℤ, t0 ∈ plus → (5 : ℤ) ∣ (x - t0.1) + 2 * (y - t0.2) →
        ∃! q : (ℤ × ℤ) × (ℤ × ℤ), q.1 ∈ OMA.lat 5 ∧ q.2 ∈ plus ∧ q.1 + q.2 = (x, y) := by
      intro t0 ht0 hd
      refine ⟨((x - t0.1, y - t0.2), t0), ⟨by rw [OMA.mem_lat]; exact hd, ht0, by ext <;> simp⟩, ?_⟩
      rintro ⟨⟨l1, l2⟩, ⟨t1, t2⟩⟩ ⟨hl, ht, hz⟩
      rw [OMA.mem_lat] at hl
      simp only [Prod.mk_add_mk, Prod.mk.injEq] at hz
      obtain ⟨hz1, hz2⟩ := hz
      simp only [plus, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ht ht0
      obtain ⟨u1, u2⟩ := t0
      simp only [Prod.mk.injEq] at ht0 ⊢
      simp only at hd hl
      omega
    rcases hr with h | h | h | h | h
    · exact huniq (0, 0) (by decide) (by simp only; omega)
    · exact huniq (1, 0) (by decide) (by simp only; omega)
    · exact huniq (0, 1) (by decide) (by simp only; omega)
    · exact huniq (0, -1) (by decide) (by simp only; omega)
    · exact huniq (-1, 0) (by decide) (by simp only; omega)
  · refine ⟨OMA.lat 7, ?_⟩
    rintro ⟨x, y⟩
    have hr : (x + 2 * y) % 7 = 0 ∨ (x + 2 * y) % 7 = 1 ∨ (x + 2 * y) % 7 = 2 ∨
        (x + 2 * y) % 7 = 3 ∨ (x + 2 * y) % 7 = 4 ∨ (x + 2 * y) % 7 = 5 ∨
        (x + 2 * y) % 7 = 6 := by omega
    have huniq : ∀ t0 : ℤ × ℤ, t0 ∈ rosette → (7 : ℤ) ∣ (x - t0.1) + 2 * (y - t0.2) →
        ∃! q : (ℤ × ℤ) × (ℤ × ℤ), q.1 ∈ OMA.lat 7 ∧ q.2 ∈ rosette ∧ q.1 + q.2 = (x, y) := by
      intro t0 ht0 hd
      refine ⟨((x - t0.1, y - t0.2), t0), ⟨by rw [OMA.mem_lat]; exact hd, ht0, by ext <;> simp⟩, ?_⟩
      rintro ⟨⟨l1, l2⟩, ⟨t1, t2⟩⟩ ⟨hl, ht, hz⟩
      rw [OMA.mem_lat] at hl
      simp only [Prod.mk_add_mk, Prod.mk.injEq] at hz
      obtain ⟨hz1, hz2⟩ := hz
      simp only [rosette, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ht ht0
      obtain ⟨u1, u2⟩ := t0
      simp only [Prod.mk.injEq] at ht0 ⊢
      simp only at hd hl
      omega
    rcases hr with h | h | h | h | h | h | h
    · exact huniq (0, 0) (by decide) (by simp only; omega)
    · exact huniq (1, 0) (by decide) (by simp only; omega)
    · exact huniq (0, 1) (by decide) (by simp only; omega)
    · exact huniq (1, 1) (by decide) (by simp only; omega)
    · exact huniq (-1, -1) (by decide) (by simp only; omega)
    · exact huniq (0, -1) (by decide) (by simp only; omega)
    · exact huniq (-1, 0) (by decide) (by simp only; omega)
