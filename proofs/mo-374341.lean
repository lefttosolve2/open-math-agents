import OMAStatements.S_mo_374341
import Mathlib

/-!
`x ≻ y` iff some `i` has `y i < x i` and `x j = y j` for all `j > i`. With this description,
antisymmetry and transitivity follow by comparing the two witnesses, and totality takes the largest
index where `x` and `y` differ.
-/

open OMA.S_mo_374341

namespace MO374341

variable {K : ℕ}

lemma succ_iff (x y : Fin K → ℕ) :
    Succ x y ↔ ∃ i, y i < x i ∧ ∀ j, i < j → x j = y j := by
  constructor
  · rintro ⟨_, i, ⟨_, hub⟩, hlt⟩
    refine ⟨i, hlt, fun j hj => ?_⟩
    by_contra hne
    exact absurd (hub hne) (not_le.mpr hj)
  · rintro ⟨i, hlt, hj⟩
    refine ⟨fun h => by rw [h] at hlt; exact lt_irrefl _ hlt, i, ⟨hlt.ne', fun j hne => ?_⟩, hlt⟩
    by_contra hlt'
    exact hne (hj j (not_le.mp hlt'))

lemma succ_trans {x y z : Fin K → ℕ} (h1 : Succ x y) (h2 : Succ y z) : Succ x z := by
  rw [succ_iff] at *
  obtain ⟨i, hi, hi'⟩ := h1
  obtain ⟨k, hk, hk'⟩ := h2
  rcases lt_trichotomy i k with h | h | h
  · refine ⟨k, ?_, fun j hj => (hi' j (h.trans hj)).trans (hk' j hj)⟩
    rw [hi' k h]; exact hk
  · subst h
    exact ⟨i, hk.trans hi, fun j hj => (hi' j hj).trans (hk' j hj)⟩
  · refine ⟨i, ?_, fun j hj => (hi' j hj).trans (hk' j (h.trans hj))⟩
    rw [← hk' i h]; exact hi

lemma succ_asymm {x y : Fin K → ℕ} (h1 : Succ x y) (h2 : Succ y x) : False := by
  rw [succ_iff] at h1 h2
  obtain ⟨i, hi, hi'⟩ := h1
  obtain ⟨k, hk, hk'⟩ := h2
  rcases lt_trichotomy i k with h | h | h
  · rw [hi' k h] at hk; exact lt_irrefl _ hk
  · subst h; exact lt_asymm hi hk
  · rw [hk' i h] at hi; exact lt_irrefl _ hi

lemma total (x y : Fin K → ℕ) : Succeq x y ∨ Succeq y x := by
  by_cases hxy : x = y
  · exact Or.inl (Or.inl hxy)
  have hne : (Finset.univ.filter fun j => x j ≠ y j).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hxy (funext fun j => by simpa using h (Finset.mem_univ j))
  set i := (Finset.univ.filter fun j => x j ≠ y j).max' hne with hi
  have hmem : x i ≠ y i := by
    have := Finset.max'_mem _ hne
    simpa [← hi] using this
  have habove : ∀ j, i < j → x j = y j := by
    intro j hj
    by_contra hne'
    have : j ≤ i := Finset.le_max' _ j (by simp [hne'])
    exact absurd hj (not_lt.mpr this)
  rcases lt_or_gt_of_ne hmem with h | h
  · exact Or.inr (Or.inr ((succ_iff y x).2 ⟨i, h, fun j hj => (habove j hj).symm⟩))
  · exact Or.inl (Or.inr ((succ_iff x y).2 ⟨i, h, habove⟩))

end MO374341

open MO374341 in
theorem OMA.solution : type_of% @OMA.S_mo_374341.main := by
  intro K
  refine ⟨fun x => Or.inl rfl, ?_, ?_, total⟩
  · rintro x y (h | h) (h' | h')
    · exact h
    · exact h
    · exact h'.symm
    · exact (succ_asymm h h').elim
  · rintro x y z (h | h) (h' | h')
    · exact Or.inl (h.trans h')
    · rw [h]; exact Or.inr h'
    · rw [← h']; exact Or.inr h
    · exact Or.inr (succ_trans h h')
