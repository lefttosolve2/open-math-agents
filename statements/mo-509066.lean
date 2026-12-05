import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Source: https://mathoverflow.net/questions/509066

Fix the first cycle σ and absorb the statistic of στ into the weight w.
Mark any subset of points outside the orbit of a distinguished point r.
Summing the marking signs retains just the permutations consisting of one
cycle. A surgery on permutations lifts by retaining the marks whenever
they remain admissible in its partner. The formula identifies precisely
the residual fixed configurations, including incompatible markings.
-/
namespace OMA.S_mo_509066

noncomputable def outside {n} (r : Fin n) (t : Equiv.Perm (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x => ¬ t.SameCycle r x

noncomputable def liftMark {n} (r : Fin n) (F : Equiv.Perm (Fin n) → Equiv.Perm (Fin n))
    (M : Finset (Fin n)) (t : Equiv.Perm (Fin n)) :=
  if M ⊆ outside r t ∧ M ⊆ outside r (F t) then F t else t

noncomputable def marked {n} (r : Fin n) (w : Equiv.Perm (Fin n) → ℤ)
    (M : Finset (Fin n)) (t : Equiv.Perm (Fin n)) : ℤ :=
  if M ⊆ outside r t then (-1)^M.card * w t else 0

theorem main : ∀ (n : ℕ) (r : Fin n) (F : Equiv.Perm (Fin n) → Equiv.Perm (Fin n))
    (w : Equiv.Perm (Fin n) → ℤ), Function.Involutive F →
    (∀ t, F t ≠ t → w (F t) = -w t) →
    (∀ M, Function.Involutive (liftMark r F M)) ∧
    (∑ t : Equiv.Perm (Fin n), if outside r t = ∅ then w t else 0) =
      ∑ M : Finset (Fin n), ∑ t : Equiv.Perm (Fin n),
        if liftMark r F M t = t then marked r w M t else 0 := by
  sorry

end OMA.S_mo_509066
