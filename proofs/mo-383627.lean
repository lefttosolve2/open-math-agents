import OMAStatements.S_mo_383627
import Mathlib

open Finset

namespace OMA.X_mo_383627

def count (v : Fin 4 → Fin 4) : ℕ := ∑ i, if v i = 0 then 0 else 1

set_option maxRecDepth 10000 in
theorem count_isotropic :
    Fintype.card {v : Fin 4 → Fin 4 // v ≠ 0 ∧ count v % 2 = 0} = 45 * 3 := by decide

end OMA.X_mo_383627

open OMA.X_mo_383627

theorem OMA.solution : type_of% @OMA.S_mo_383627.main := by
  classical
  intro F _ _ _ hcard
  let e₀ := Fintype.equivFinOfCardEq hcard
  let e := e₀.trans (Equiv.swap (e₀ 0) 0)
  have he₀ : e 0 = 0 := by simp [e]
  have he (x : F) : e x = 0 ↔ x = 0 := by rw [← he₀]; exact e.injective.eq_iff
  let g : (Fin 4 → F) ≃ (Fin 4 → Fin 4) := Equiv.arrowCongr (Equiv.refl _) e
  have hg (v : Fin 4 → F) (i : Fin 4) : g v i = e (v i) := rfl
  have hg₀ : g 0 = 0 := by funext i; change e (0 : F) = 0; exact he₀
  have hp (x : F) : x * x ^ 2 = if x = 0 then 0 else 1 := by
    by_cases hx : x = 0
    · simp [hx]
    · have h := FiniteField.pow_card_sub_one_eq_one x hx
      rw [hcard] at h
      simp only [if_neg hx]
      calc
        x * x ^ 2 = x ^ 3 := by ring
        _ = 1 := h
  have htwo : (2 : F) = 0 := by
    have hh := FiniteField.cast_card_eq_zero (K := F)
    rw [hcard] at hh
    have hs : (2 : F) * 2 = 0 := by norm_num; exact hh
    exact (mul_eq_zero.mp hs).elim id id
  have hform (v : Fin 4 → F) : (∑ i, v i * v i ^ 2) = (count (g v) : F) := by
    unfold count
    push_cast
    apply sum_congr rfl
    intro i _
    rw [hp, hg]
    by_cases hi : v i = 0 <;> simp [he, hi]
  have hc (v : Fin 4 → Fin 4) : count v ≤ 4 := by
    calc
      count v ≤ ∑ _i : Fin 4, (1 : ℕ) := by unfold count; exact sum_le_sum fun i _ => by split <;> omega
      _ = 4 := by simp
  have hpar (v : Fin 4 → Fin 4) : (count v : F) = 0 ↔ count v % 2 = 0 := by
    have hthree : (3 : F) = 1 := by
      calc
        (3 : F) = 2 + 1 := by norm_num
        _ = 1 := by rw [htwo, zero_add]
    have hfour : (4 : F) = 0 := by
      calc
        (4 : F) = 2 * 2 := by norm_num
        _ = 0 := by rw [htwo, mul_zero]
    have hv := hc v
    generalize count v = k at *
    interval_cases k <;> norm_num [htwo, hthree, hfour]
    · exact htwo
    · rw [hthree]; exact one_ne_zero
    · exact hfour
  have hpred (v : Fin 4 → F) : (v ≠ 0 ∧ ∑ i, v i * v i ^ 2 = 0) ↔
      g v ≠ 0 ∧ count (g v) % 2 = 0 := by
    rw [hform, hpar]
    simp only [← hg₀, ne_eq, g.injective.eq_iff]
  rw [← count_isotropic]
  exact Fintype.card_congr (Equiv.subtypeEquiv g hpred)
