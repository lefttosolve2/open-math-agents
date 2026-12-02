import OMAStatements.S_mo_374341
import Mathlib

open OMA.S_mo_374341 in
theorem OMA.isG_iff {K : ℕ} (x y : Fin K → ℕ) (i : Fin K) :
    IsGreatest {j | x j ≠ y j} i ↔ (x i ≠ y i ∧ ∀ l, i < l → x l = y l) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun l hl => by_contra fun h => absurd (h2 h) (not_le.2 hl)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun l hl => not_lt.1 fun h => hl (h2 l h)⟩

theorem OMA.exG {K : ℕ} (x y : Fin K → ℕ) (h : x ≠ y) :
    ∃ i, IsGreatest {j | x j ≠ y j} i := by
  have hne : (Finset.univ.filter (fun j => x j ≠ y j)).Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    exact ⟨j, by simp [hj]⟩
  refine ⟨(Finset.univ.filter (fun j => x j ≠ y j)).max' hne, ?_, ?_⟩
  · have := Finset.max'_mem _ hne
    simpa using this
  · intro l hl
    exact Finset.le_max' _ l (by simpa using hl)

theorem OMA.solution : type_of% @OMA.S_mo_374341.main := by
  intro K
  refine ⟨fun x => Or.inl rfl, ?_, ?_, ?_⟩
  · rintro x y (h | ⟨hne, i, hi, hlt⟩) (h' | ⟨hne', j, hj, hlt'⟩)
    · exact h
    · exact h
    · exact h'.symm
    · exfalso
      rw [OMA.isG_iff] at hi hj
      rcases lt_trichotomy i j with hij | hij | hij
      · exact hj.1 (hi.2 j hij).symm
      · subst hij; omega
      · exact hi.1 (hj.2 i hij).symm
  · rintro x y z (h | ⟨hne, i, hi, hlt⟩) (h' | ⟨hne', j, hj, hlt'⟩)
    · exact Or.inl (h.trans h')
    · subst h; exact Or.inr ⟨hne', j, hj, hlt'⟩
    · subst h'; exact Or.inr ⟨hne, i, hi, hlt⟩
    · right
      rw [OMA.isG_iff] at hi hj
      rcases lt_trichotomy i j with hij | hij | hij
      · have e := hi.2 j hij
        refine ⟨fun h => by rw [h] at e; omega, j, (OMA.isG_iff _ _ _).2 ⟨by omega, fun l hl => (hi.2 l (hij.trans hl)).trans (hj.2 l hl)⟩, by omega⟩
      · subst hij
        refine ⟨fun h => by rw [h] at hlt; omega, i, (OMA.isG_iff _ _ _).2 ⟨by omega, fun l hl => (hi.2 l hl).trans (hj.2 l hl)⟩, by omega⟩
      · have e := hj.2 i hij
        refine ⟨fun h => by rw [h] at hlt; omega, i, (OMA.isG_iff _ _ _).2 ⟨by omega, fun l hl => (hi.2 l hl).trans (hj.2 l (hij.trans hl))⟩, by omega⟩
  · intro x y
    by_cases h : x = y
    · exact Or.inl (Or.inl h)
    obtain ⟨i, hi⟩ := OMA.exG x y h
    have hi' := (OMA.isG_iff _ _ _).1 hi
    rcases lt_or_gt_of_ne hi'.1 with hl | hl
    · right; right
      exact ⟨Ne.symm h, i, (OMA.isG_iff _ _ _).2 ⟨Ne.symm hi'.1, fun l hl' => (hi'.2 l hl').symm⟩, hl⟩
    · left; right
      exact ⟨h, i, hi, hl⟩
