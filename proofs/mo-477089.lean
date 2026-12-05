import OMAStatements.S_mo_477089
import Mathlib

open OMA.S_mo_477089

/-- The sublattice `{p | m ∣ p.1 + 2 p.2}`. -/
def OMA.lat477089 (m : ℤ) : AddSubgroup (ℤ × ℤ) where
  carrier := {p | m ∣ p.1 + 2 * p.2}
  zero_mem' := by
    show m ∣ (0 : ℤ × ℤ).1 + 2 * (0 : ℤ × ℤ).2
    simp
  add_mem' := by
    intro a b ha hb
    show m ∣ (a + b).1 + 2 * (a + b).2
    have e : (a + b).1 + 2 * (a + b).2 = (a.1 + 2 * a.2) + (b.1 + 2 * b.2) := by
      rw [Prod.fst_add, Prod.snd_add]
      ring
    rw [e]
    exact dvd_add ha hb
  neg_mem' := by
    intro a ha
    show m ∣ (-a).1 + 2 * (-a).2
    have e : (-a).1 + 2 * (-a).2 = -(a.1 + 2 * a.2) := by
      rw [Prod.fst_neg, Prod.snd_neg]
      ring
    rw [e]
    exact (dvd_neg).2 ha

theorem OMA.tile477089 (m : ℤ) (T : Finset (ℤ × ℤ))
    (hex : ∀ z : ℤ × ℤ, ∃ p ∈ T, m ∣ (z.1 - p.1) + 2 * (z.2 - p.2))
    (huniq : ∀ p ∈ T, ∀ p' ∈ T, m ∣ (p.1 - p'.1) + 2 * (p.2 - p'.2) → p = p') :
    ∀ z : ℤ × ℤ, ∃! q : (ℤ × ℤ) × (ℤ × ℤ),
      q.1 ∈ OMA.lat477089 m ∧ q.2 ∈ T ∧ q.1 + q.2 = z := by
  intro z
  obtain ⟨p, hp, hdiv⟩ := hex z
  refine ⟨(z - p, p), ⟨?_, hp, sub_add_cancel z p⟩, ?_⟩
  · show m ∣ (z - p).1 + 2 * (z - p).2
    rw [Prod.fst_sub, Prod.snd_sub]
    exact hdiv
  · rintro ⟨l, p'⟩ ⟨hl, hp', hsum⟩
    have hl' : m ∣ l.1 + 2 * l.2 := hl
    have hsum' : l + p' = z := hsum
    have hpp : p' = p := by
      apply huniq p' hp' p hp
      have e : (p'.1 - p.1) + 2 * (p'.2 - p.2)
          = ((z.1 - p.1) + 2 * (z.2 - p.2)) - (l.1 + 2 * l.2) := by
        rw [← hsum', Prod.fst_add, Prod.snd_add]
        ring
      rw [e]
      exact dvd_sub hdiv hl'
    have hl2 : l = z - p := by
      rw [← hsum', hpp, add_sub_cancel_right]
    exact Prod.ext hl2 hpp

theorem OMA.solution : type_of% @OMA.S_mo_477089.main := by
  constructor
  · refine ⟨OMA.lat477089 5, OMA.tile477089 5 plus ?_ ?_⟩
    · rintro ⟨x, y⟩
      have hr : (x + 2 * y) % 5 = 0 ∨ (x + 2 * y) % 5 = 1 ∨ (x + 2 * y) % 5 = 2
          ∨ (x + 2 * y) % 5 = 3 ∨ (x + 2 * y) % 5 = 4 := by omega
      rcases hr with h | h | h | h | h
      · exact ⟨(0, 0), by decide, by show (5 : ℤ) ∣ (x - 0) + 2 * (y - 0); omega⟩
      · exact ⟨(1, 0), by decide, by show (5 : ℤ) ∣ (x - 1) + 2 * (y - 0); omega⟩
      · exact ⟨(0, 1), by decide, by show (5 : ℤ) ∣ (x - 0) + 2 * (y - 1); omega⟩
      · exact ⟨(0, -1), by decide, by show (5 : ℤ) ∣ (x - 0) + 2 * (y - (-1)); omega⟩
      · exact ⟨(-1, 0), by decide, by show (5 : ℤ) ∣ (x - (-1)) + 2 * (y - 0); omega⟩
    · intro p hp p' hp' h
      simp only [OMA.S_mo_477089.plus, Finset.mem_insert, Finset.mem_singleton] at hp hp'
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> rcases hp' with rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | (exfalso; revert h; decide)
  · refine ⟨OMA.lat477089 7, OMA.tile477089 7 rosette ?_ ?_⟩
    · rintro ⟨x, y⟩
      have hr : (x + 2 * y) % 7 = 0 ∨ (x + 2 * y) % 7 = 1 ∨ (x + 2 * y) % 7 = 2
          ∨ (x + 2 * y) % 7 = 3 ∨ (x + 2 * y) % 7 = 4 ∨ (x + 2 * y) % 7 = 5
          ∨ (x + 2 * y) % 7 = 6 := by omega
      rcases hr with h | h | h | h | h | h | h
      · exact ⟨(0, 0), by decide, by show (7 : ℤ) ∣ (x - 0) + 2 * (y - 0); omega⟩
      · exact ⟨(1, 0), by decide, by show (7 : ℤ) ∣ (x - 1) + 2 * (y - 0); omega⟩
      · exact ⟨(0, 1), by decide, by show (7 : ℤ) ∣ (x - 0) + 2 * (y - 1); omega⟩
      · exact ⟨(1, 1), by decide, by show (7 : ℤ) ∣ (x - 1) + 2 * (y - 1); omega⟩
      · exact ⟨(-1, -1), by decide, by show (7 : ℤ) ∣ (x - (-1)) + 2 * (y - (-1)); omega⟩
      · exact ⟨(0, -1), by decide, by show (7 : ℤ) ∣ (x - 0) + 2 * (y - (-1)); omega⟩
      · exact ⟨(-1, 0), by decide, by show (7 : ℤ) ∣ (x - (-1)) + 2 * (y - 0); omega⟩
    · intro p hp p' hp' h
      simp only [OMA.S_mo_477089.rosette, Finset.mem_insert, Finset.mem_singleton] at hp hp'
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | (exfalso; revert h; decide)
