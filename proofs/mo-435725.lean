import OMAStatements.S_mo_435725
import Mathlib

/-!
# Reduced-cost edge elimination for symmetric TSP tours (MathOverflow 435725)

Sums `D x (σ x) - p x - p (σ x) ≥ 0` over all `x : V`. Using `∑ x, p (σ x) = ∑ x, p x`
via `Equiv.sum_comp`, each single term `D x (σ x) - p x - p (σ x)` is at most
`U - 2 * ∑ x, p x`, ruling out `σ u = v` and `σ v = u` (using `D v u = D u v`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_435725.main := by
  intro V _ D hD p hp U u v hgap σ hU
  have hsum_p : (∑ x : V, p (σ x)) = ∑ x : V, p x :=
    Equiv.sum_comp σ p
  have hterm : ∀ x : V, 0 ≤ D x (σ x) - p x - p (σ x) := fun x => by
    linarith [hp x (σ x)]
  have htotal : (∑ x : V, (D x (σ x) - p x - p (σ x))) ≤ U - 2 * ∑ x : V, p x := by
    have hsplit : (∑ x : V, (D x (σ x) - p x - p (σ x))) =
        (∑ x : V, D x (σ x)) - (∑ x : V, p x) - ∑ x : V, p (σ x) := by
      simp only [Finset.sum_sub_distrib]
    rw [hsplit, hsum_p]
    linarith
  have hle : ∀ y : V, D y (σ y) - p y - p (σ y) ≤ U - 2 * ∑ x : V, p x := fun y =>
    (Finset.single_le_sum (fun x _ => hterm x) (Finset.mem_univ y)).trans htotal
  refine ⟨?_, ?_⟩
  · intro hσ
    have := hle u
    rw [hσ] at this
    linarith
  · intro hσ
    have := hle v
    rw [hσ, hD v u] at this
    linarith [show D u v - p v - p u = D u v - p u - p v by ring]
