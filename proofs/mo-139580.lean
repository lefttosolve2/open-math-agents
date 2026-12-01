import OMAStatements.S_mo_139580
import Mathlib

namespace OMA.Counter139580

private def mul (a b : Option ℕ) : Option ℕ :=
  if a = some 0 ∧ b = some 1 then some 2 else none

local instance : Semigroup (Option ℕ) where
  mul := mul
  mul_assoc a b c := by
    change mul (mul a b) c = mul a (mul b c)
    have h₁ : mul a b ≠ some 0 := by unfold mul; split <;> simp
    have h₂ : mul b c ≠ some 1 := by unfold mul; split <;> simp
    have e₁ : mul (mul a b) c = none := by simp [mul, h₁] 
    have e₂ : mul a (mul b c) = none := by
      change (if a = some 0 ∧ mul b c = some 1 then some 2 else none) = none
      simp [h₂]
    exact e₁.trans e₂.symm

private def col (a : Option ℕ) : Fin 2 := if a = none then 0 else 1

theorem counter : ¬ (type_of% @OMA.S_mo_139580.main) := by
  intro h
  have hn : ∃ x y : Option ℕ, x * y ≠ y * x := by
    refine ⟨some 0, some 1, ?_⟩
    change mul (some 0) (some 1) ≠ mul (some 1) (some 0)
    decide
  obtain ⟨A, c, hi, hc⟩ := h (Option ℕ) hn 2 col
  have ha : ∃ a ∈ A, a ∉ ({none, some 0} : Set (Option ℕ)) := by
    by_contra! hh
    exact hi ((Set.finite_singleton (some (0 : ℕ))).insert none |>.subset hh)
  obtain ⟨a, ha, hao⟩ := ha
  have ha' : a ≠ none ∧ a ≠ some 0 := by simpa using hao
  have hb : ∃ b ∈ A, b ≠ a := by
    by_contra! hh
    exact hi ((Set.finite_singleton a).subset (fun b hba => Set.mem_singleton_iff.mpr (hh b hba)))
  obtain ⟨b, hb, hba⟩ := hb
  have hsingle := hc a [] (by simp) (by simpa using ha)
  have hpair := hc a [b] (by simp [Ne.symm hba]) (by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb)
  change col a = c at hsingle
  change col (mul a b) = c at hpair
  have hm : mul a b = none := by simp [mul, ha'.2]
  rw [hm] at hpair
  have he := hpair.trans hsingle.symm
  simp [col, ha'.1] at he

end OMA.Counter139580

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_139580.main) :=
  OMA.Counter139580.counter
