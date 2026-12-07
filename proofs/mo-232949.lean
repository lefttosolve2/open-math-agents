import OMAStatements.S_mo_232949
import Mathlib

open OMA.S_mo_232949

namespace MO232949

theorem inter_ne {R : Type} [CommRing R] [NoZeroDivisors R] (a b : R) (ha : a ≠ 0) (hb : b ≠ 0) :
    Ideal.span {a} ⊓ Ideal.span {b} ≠ (⊥ : Ideal R) := by
  intro h
  have hm : a * b ∈ Ideal.span {a} ⊓ Ideal.span {b} := by
    refine ⟨Ideal.mul_mem_right _ _ (Ideal.subset_span rfl),
      Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)⟩
  rw [h, Ideal.mem_bot] at hm
  exact mul_ne_zero ha hb hm

theorem equiv {R : Type} [CommRing R] [Nontrivial R] :
    (∀ a b : R, a ≠ 0 → b ≠ 0 → Ideal.span {a} ⊓ Ideal.span {b} ≠ (⊥ : Ideal R)) ↔
      InfIrred (⊥ : Ideal R) := by
  constructor
  · intro H
    refine ⟨?_, ?_⟩
    · intro hmax
      exact (bot_ne_top (α := Ideal R)) (le_antisymm bot_le (hmax (bot_le : (⊥ : Ideal R) ≤ ⊤)))
    · intro I J hIJ
      by_contra hcon
      rw [not_or] at hcon
      obtain ⟨hI, hJ⟩ := hcon
      obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
      obtain ⟨b, hbJ, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
      apply H a b ha0 hb0
      rw [eq_bot_iff, ← hIJ]
      exact inf_le_inf ((Ideal.span_singleton_le_iff_mem _).2 haI)
        ((Ideal.span_singleton_le_iff_mem _).2 hbJ)
  · intro H a b ha hb hab
    rcases H.2 hab with h | h
    · exact ha (by simpa using (Ideal.span_singleton_eq_bot.mp h))
    · exact hb (by simpa using (Ideal.span_singleton_eq_bot.mp h))

end MO232949

theorem OMA.solution : type_of% @OMA.S_mo_232949.main :=
  ⟨fun _ _ _ a b ha hb => MO232949.inter_ne a b ha hb, fun _ _ _ => MO232949.equiv⟩
