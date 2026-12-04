import OMAStatements.S_mo_326146
import Mathlib

open OMA.S_mo_326146

theorem OMA.solution : type_of% @OMA.S_mo_326146.main := by
  intro n p hn
  let L : (Fin 10 → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun c i => ∑ j, c j * monomials (p i) j
      map_add' := by intros; funext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; funext i; simp [smul_eq_mul, mul_assoc, Finset.mul_sum] }
  by_contra h
  have hi : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm ?_ bot_le
    intro c hc
    have he : L c = 0 := hc
    by_contra hne
    exact h ⟨c, fun hz => hne ((Submodule.mem_bot ℂ).mpr hz), fun i => congrFun he i⟩
  have hdim := LinearMap.finrank_le_finrank_of_injective hi
  simp at hdim
  omega
