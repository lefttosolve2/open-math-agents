import OMAStatements.S_mo_507706
import Mathlib

namespace MO507706

theorem final : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (K : Type) [Field K] [CharP K 3],
    (∃ x : V → K, (∀ u v, G.Adj u v → (x u - x v - 1) * (x u - x v - 2) = 0) ∧
        ∀ v, x v ^ 3 - x v = 0) ↔ G.Colorable 3 := by
  intro V _ G K _ _
  classical
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have root : ∀ y : K, y ^ 3 - y = 0 → y = 0 ∨ y = 1 ∨ y = 2 := by
    intro y hy
    have : y * (y - 1) * (y - 2) = 0 := by linear_combination hy + (y - y ^ 2) * h3
    rcases mul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (sub_eq_zero.1 h))
    · exact Or.inr (Or.inr (sub_eq_zero.1 h))
  have h10 : (1 : K) ≠ 0 := one_ne_zero
  have h20 : (2 : K) ≠ 0 := by
    intro h; exact h10 (by linear_combination h3 - h)
  have h21 : (2 : K) ≠ 1 := by
    intro h; exact h10 (by linear_combination h)
  constructor
  · rintro ⟨x, hx, hr⟩
    let c : V → Fin 3 := fun v => if x v = 0 then 0 else if x v = 1 then 1 else 2
    have hc : ∀ v, x v = (c v : ℕ) := by
      intro v
      rcases root (x v) (hr v) with h | h | h <;> simp [c, h, h10, h20, h21]
    refine ⟨SimpleGraph.Coloring.mk c fun {u v} huv => ?_⟩
    intro e
    have := hx u v huv
    rw [hc u, hc v, e, sub_self, zero_sub, zero_sub] at this
    rcases mul_eq_zero.1 this with h | h
    · exact h10 (by linear_combination -h)
    · exact h20 (by linear_combination -h)
  · rintro ⟨C⟩
    have key : ∀ a b : Fin 3, a ≠ b →
        (((a : ℕ) : K) - ((b : ℕ) : K) - 1) * (((a : ℕ) : K) - ((b : ℕ) : K) - 2) = 0 := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp at hab <;> norm_num <;>
        first | linear_combination 2 * h3 | linear_combination 4 * h3 | ring
    have key2 : ∀ a : Fin 3, ((a : ℕ) : K) ^ 3 - ((a : ℕ) : K) = 0 := by
      intro a
      fin_cases a <;> norm_num <;> first | linear_combination 2 * h3 | ring
    exact ⟨fun v => ((C v : ℕ) : K), fun u v huv => key _ _ (C.valid huv), fun v => key2 _⟩

end MO507706

theorem OMA.solution : type_of% @OMA.S_mo_507706.main := MO507706.final
