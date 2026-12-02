import OMAStatements.S_mo_477089
import Mathlib

/-- The sublattice `{(a, b) : n ∣ a + 2 b}`. -/
def OMA.X_mo_477089.lat (n : ℤ) : AddSubgroup (ℤ × ℤ) where
  carrier := {p | n ∣ p.1 + 2 * p.2}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add] at ha hb ⊢
    have := dvd_add ha hb
    rwa [show a.1 + b.1 + 2 * (a.2 + b.2) = (a.1 + 2 * a.2) + (b.1 + 2 * b.2) by ring]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq, Prod.fst_neg, Prod.snd_neg] at ha ⊢
    have := dvd_neg.2 ha
    rwa [show -a.1 + 2 * -a.2 = -(a.1 + 2 * a.2) by ring]

theorem OMA.X_mo_477089.tile (n : ℤ) (T : Finset (ℤ × ℤ))
    (hinj : ∀ t ∈ T, ∀ t' ∈ T, n ∣ (t.1 + 2 * t.2) - (t'.1 + 2 * t'.2) → t = t')
    (hsurj : ∀ z : ℤ × ℤ, ∃ t ∈ T, n ∣ (z.1 + 2 * z.2) - (t.1 + 2 * t.2)) :
    ∀ z : ℤ × ℤ, ∃! q : (ℤ × ℤ) × (ℤ × ℤ),
      q.1 ∈ OMA.X_mo_477089.lat n ∧ q.2 ∈ T ∧ q.1 + q.2 = z := by
  intro z
  obtain ⟨t, ht, hdiv⟩ := hsurj z
  refine ⟨(z - t, t), ⟨?_, ht, by simp⟩, ?_⟩
  · show n ∣ (z - t).1 + 2 * (z - t).2
    simp only [Prod.fst_sub, Prod.snd_sub]
    rwa [show z.1 - t.1 + 2 * (z.2 - t.2) = (z.1 + 2 * z.2) - (t.1 + 2 * t.2) by ring]
  · rintro ⟨l', t'⟩ ⟨hl', ht', hsum⟩
    have hl'' : n ∣ l'.1 + 2 * l'.2 := hl'
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at hsum
    have htt : t' = t := by
      apply hinj t' ht' t ht
      have h2 := dvd_sub hdiv hl''
      rw [show z.1 + 2 * z.2 - (t.1 + 2 * t.2) - (l'.1 + 2 * l'.2) =
        t'.1 + 2 * t'.2 - (t.1 + 2 * t.2) by rw [← hsum.1, ← hsum.2]; ring] at h2
      exact h2
    subst htt
    refine Prod.ext ?_ rfl
    ext
    · simp only [Prod.fst_sub]; omega
    · simp only [Prod.snd_sub]; omega

open OMA.S_mo_477089 in
theorem OMA.solution : type_of% @OMA.S_mo_477089.main := by
  refine ⟨⟨OMA.X_mo_477089.lat 5, OMA.X_mo_477089.tile 5 plus ?_ ?_⟩,
    ⟨OMA.X_mo_477089.lat 7, OMA.X_mo_477089.tile 7 rosette ?_ ?_⟩⟩
  · intro t ht t' ht' h
    simp only [plus, Finset.mem_insert, Finset.mem_singleton] at ht ht'
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> rcases ht' with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | (exfalso; revert h; decide)
  · intro z
    have : (z.1 + 2 * z.2) % 5 = 0 ∨ (z.1 + 2 * z.2) % 5 = 1 ∨ (z.1 + 2 * z.2) % 5 = 2 ∨
        (z.1 + 2 * z.2) % 5 = 3 ∨ (z.1 + 2 * z.2) % 5 = 4 := by omega
    rcases this with h | h | h | h | h
    · exact ⟨(0, 0), by simp [plus], by simp; omega⟩
    · exact ⟨(1, 0), by simp [plus], by simp; omega⟩
    · exact ⟨(0, 1), by simp [plus], by simp; omega⟩
    · exact ⟨(0, -1), by simp [plus], by simp; omega⟩
    · exact ⟨(-1, 0), by simp [plus], by simp; omega⟩
  · intro t ht t' ht' h
    simp only [rosette, Finset.mem_insert, Finset.mem_singleton] at ht ht'
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | (exfalso; revert h; decide)
  · intro z
    have : (z.1 + 2 * z.2) % 7 = 0 ∨ (z.1 + 2 * z.2) % 7 = 1 ∨ (z.1 + 2 * z.2) % 7 = 2 ∨
        (z.1 + 2 * z.2) % 7 = 3 ∨ (z.1 + 2 * z.2) % 7 = 4 ∨ (z.1 + 2 * z.2) % 7 = 5 ∨
        (z.1 + 2 * z.2) % 7 = 6 := by omega
    rcases this with h | h | h | h | h | h | h
    · exact ⟨(0, 0), by simp [rosette], by simp; omega⟩
    · exact ⟨(1, 0), by simp [rosette], by simp; omega⟩
    · exact ⟨(0, 1), by simp [rosette], by simp; omega⟩
    · exact ⟨(1, 1), by simp [rosette], by simp; omega⟩
    · exact ⟨(-1, -1), by simp [rosette], by simp; omega⟩
    · exact ⟨(0, -1), by simp [rosette], by simp; omega⟩
    · exact ⟨(-1, 0), by simp [rosette], by simp; omega⟩
