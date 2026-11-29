import OMAStatements.S_mo_355698
import Mathlib

/-! Disproof. The second conjecture fails for `n = 3`: the two cyclic permutations
`f = (0 1 2)` (`f = ![1, 2, 0]`) and `g = (0 2 1)` (`g = ![2, 0, 1]`) both have exactly one preimage of
every vertex at every depth, so `sigma f = sigma g` (the all-ones matrix); both functional graphs are
the triangle, hence connected; and both have a cycle of length `3`. But `f ≠ g`.
(The first conjecture fails too: `![0, 0, 2]` has no connected function with the same `sigma`.) -/

namespace OMA.P_mo_355698
open OMA.S_mo_355698

def f : Fin 3 → Fin 3 := ![1, 2, 0]
def g : Fin 3 → Fin 3 := ![2, 0, 1]

lemma sigma_eq : sigma f = sigma g := by decide

lemma connected_of_triangle (h : Fin 3 → Fin 3) (hadj : ∀ u v : Fin 3, u ≠ v → h u = v ∨ h v = u) :
    (underlyingGraph h).Connected := by
  refine ⟨fun u v => ?_⟩
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable (by
      rw [underlyingGraph, SimpleGraph.fromRel_adj]
      exact ⟨huv, hadj u v huv⟩)

lemma f_conn : (underlyingGraph f).Connected :=
  connected_of_triangle f (by decide)

lemma g_conn : (underlyingGraph g).Connected :=
  connected_of_triangle g (by decide)

lemma cyc (h : Fin 3 → Fin 3) (hp : h^[3] 0 = 0) (hf : h 0 ≠ 0) : HasCycleLength h 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ⟨by norm_num, 0, Function.minimalPeriod_eq_prime hp hf⟩

theorem result : ¬ (type_of% @OMA.S_mo_355698.main) := by
  intro hmain
  have key := (hmain 3 (by norm_num)).2 f g sigma_eq f_conn g_conn 3
    (cyc f (by decide) (by decide)) (cyc g (by decide) (by decide))
  exact absurd key (by decide)

end OMA.P_mo_355698

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355698.main) := OMA.P_mo_355698.result
