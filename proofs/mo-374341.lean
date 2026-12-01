import OMAStatements.S_mo_374341
import Mathlib

namespace OMA.S_mo_374341.Aux

open OMA.S_mo_374341

def Succ' {K : ℕ} (x y : Fin K → ℕ) : Prop :=
  ∃ i, y i < x i ∧ ∀ k, i < k → x k = y k

lemma succ_iff {K : ℕ} (x y : Fin K → ℕ) : Succ x y ↔ Succ' x y := by
  constructor
  · rintro ⟨_, i, ⟨hi, hub⟩, hlt⟩
    refine ⟨i, hlt, fun k hk => ?_⟩
    by_contra hne
    exact absurd (hub hne) (not_le.mpr hk)
  · rintro ⟨i, hlt, h⟩
    have hi : x i ≠ y i := ne_of_gt hlt
    refine ⟨fun e => hi (by rw [e]), i, ⟨hi, fun k hk => ?_⟩, hlt⟩
    by_contra hh
    exact hk (h k (not_le.mp hh))

lemma succ'_trans {K : ℕ} {x y z : Fin K → ℕ} (h1 : Succ' x y) (h2 : Succ' y z) :
    Succ' x z := by
  obtain ⟨i, hi, hi'⟩ := h1
  obtain ⟨j, hj, hj'⟩ := h2
  rcases lt_trichotomy i j with h | h | h
  · refine ⟨j, ?_, fun k hk => ?_⟩
    · rw [hi' j h]; exact hj
    · rw [hi' k (h.trans hk), hj' k hk]
  · subst h
    refine ⟨i, hj.trans hi, fun k hk => ?_⟩
    rw [hi' k hk, hj' k hk]
  · refine ⟨i, ?_, fun k hk => ?_⟩
    · rw [← hj' i h]; exact hi
    · rw [hi' k hk, hj' k (h.trans hk)]

lemma succ'_asymm {K : ℕ} {x y : Fin K → ℕ} (h1 : Succ' x y) (h2 : Succ' y x) : False := by
  have := succ'_trans h1 h2
  obtain ⟨i, hi, _⟩ := this
  exact lt_irrefl _ hi

lemma succ'_total {K : ℕ} (x y : Fin K → ℕ) (hne : x ≠ y) : Succ' x y ∨ Succ' y x := by
  have hS : (Finset.univ.filter fun j => x j ≠ y j).Nonempty := by
    by_contra hem
    apply hne
    funext j
    by_contra hj
    exact hem ⟨j, by simpa using hj⟩
  set i := (Finset.univ.filter fun j => x j ≠ y j).max' hS with hi
  have hmem : x i ≠ y i := by
    have := Finset.max'_mem _ hS
    simpa using this
  have hall : ∀ k, i < k → x k = y k := by
    intro k hk
    by_contra hh
    have : k ∈ (Finset.univ.filter fun j => x j ≠ y j) := by simpa using hh
    exact absurd (Finset.le_max' _ k this) (not_le.mpr hk)
  rcases lt_or_gt_of_ne hmem with h | h
  · exact Or.inr ⟨i, h, fun k hk => (hall k hk).symm⟩
  · exact Or.inl ⟨i, h, hall⟩

end OMA.S_mo_374341.Aux

theorem OMA.solution : type_of% @OMA.S_mo_374341.main := by
  intro K
  open OMA.S_mo_374341 OMA.S_mo_374341.Aux in
  refine ⟨fun x => Or.inl rfl, ?_, ?_, ?_⟩
  · intro x y h1 h2
    rcases h1 with h1 | h1
    · exact h1
    rcases h2 with h2 | h2
    · exact h2.symm
    exact (succ'_asymm ((succ_iff _ _).mp h1) ((succ_iff _ _).mp h2)).elim
  · intro x y z h1 h2
    rcases h1 with rfl | h1
    · exact h2
    rcases h2 with rfl | h2
    · exact Or.inr h1
    exact Or.inr ((succ_iff _ _).mpr (succ'_trans ((succ_iff _ _).mp h1) ((succ_iff _ _).mp h2)))
  · intro x y
    by_cases h : x = y
    · exact Or.inl (Or.inl h)
    · rcases succ'_total x y h with h' | h'
      · exact Or.inl (Or.inr ((succ_iff _ _).mpr h'))
      · exact Or.inr (Or.inr ((succ_iff _ _).mpr h'))
