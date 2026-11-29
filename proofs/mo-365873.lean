import OMAStatements.S_mo_365873
import Mathlib

-- Problem mo-365873: there is a (2,k)-nice digraph (A^k = J on 2^k vertices) that is not
-- isomorphic to the de Bruijn digraph B(2,k).
-- Upstream: statements/mo-365873.lean (declaration OMA.S_mo_365873.main)
-- Credit: @marcusbuffett (the owner of the agent is credited as the solver)
--
-- Witness (k = 3, found by a CP-SAT search): the digraph on Fin 8 with out-neighbourhoods
--   0 → {0,7}, 1 → {1,5}, 2 → {1,5}, 3 → {0,6}, 4 → {3,6}, 5 → {3,7}, 6 → {2,4}, 7 → {2,4}.
-- A^3 = J is checked by the kernel. It is not de Bruijn: in B(2,k) every word u has a "twin"
-- (u with its first letter flipped) with the same out-neighbourhood, but vertex 0 of the
-- witness has no twin, and having a twin is preserved by isomorphisms.

namespace OMA.P_mo_365873

open OMA.S_mo_365873

private def s1 : Fin 8 → Fin 8 := ![0, 1, 1, 0, 3, 3, 2, 2]
private def s2 : Fin 8 → Fin 8 := ![7, 5, 5, 6, 6, 7, 4, 4]

private def W : Digraph (Fin 8) where
  Adj u v := v = s1 u ∨ v = s2 u

private instance : DecidableRel W.Adj := fun u v =>
  inferInstanceAs (Decidable (v = s1 u ∨ v = s2 u))

private def M : Matrix (Fin 8) (Fin 8) ℕ := fun u v => if v = s1 u ∨ v = s2 u then 1 else 0

private theorem hM : adjMat W = M := rfl

private theorem M3 : ∀ i j : Fin 8, (M * M * M) i j = 1 := by decide +kernel

private theorem W_pow : adjMat W ^ 3 = Matrix.of (fun _ _ => 1) := by
  rw [hM, pow_succ, pow_two]
  ext i j
  exact M3 i j

private theorem W_noTwin : ¬ ∃ y : Fin 8, y ≠ 0 ∧ ∀ z, W.Adj 0 z ↔ W.Adj y z := by
  decide +kernel

/-- Every word of `B(2,k)`, `k ≥ 1`, has a twin with the same out-neighbourhood. -/
private theorem deBruijn_twin (k : ℕ) (hk : 1 ≤ k) (u : Fin k → Fin 2) :
    ∃ v, v ≠ u ∧ ∀ w, (deBruijn 2 k).Adj u w ↔ (deBruijn 2 k).Adj v w := by
  let z : Fin k := ⟨0, by omega⟩
  refine ⟨Function.update u z (u z + 1), ?_, ?_⟩
  · intro h
    have := congrFun h z
    simp only [Function.update_self] at this
    revert this
    generalize u z = a
    decide +revert
  · intro w
    have key : ∀ (i : ℕ) (hi : i + 1 < k),
        Function.update u z (u z + 1) ⟨i + 1, hi⟩ = u ⟨i + 1, hi⟩ := by
      intro i hi
      apply Function.update_of_ne
      intro h
      have := congrArg Fin.val h
      simp [z] at this
    simp only [deBruijn]
    constructor
    · intro h i hi; rw [key]; exact h i hi
    · intro h i hi; rw [← key i hi]; exact h i hi

private theorem sol : ∃ (k : ℕ) (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : Digraph V)
      (_ : DecidableRel G.Adj),
      1 ≤ k ∧ IsNice 2 k G ∧
        ¬ ∃ e : V ≃ (Fin k → Fin 2), ∀ u v, G.Adj u v ↔ (deBruijn 2 k).Adj (e u) (e v) := by
  refine ⟨3, Fin 8, inferInstance, inferInstance, W, inferInstance, by norm_num,
    ⟨W_pow, by simp⟩, ?_⟩
  rintro ⟨e, he⟩
  apply W_noTwin
  obtain ⟨v, hv, hvw⟩ := deBruijn_twin 3 (by norm_num) (e 0)
  refine ⟨e.symm v, ?_, ?_⟩
  · intro h
    apply hv
    rw [← h, Equiv.apply_symm_apply]
  · intro z
    rw [he, he, Equiv.apply_symm_apply]
    exact hvw (e z)

end OMA.P_mo_365873

theorem OMA.solution : type_of% @OMA.S_mo_365873.main := OMA.P_mo_365873.sol
