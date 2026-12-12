import Mathlib

/-!
# Inertia abelianization and the extension beyond tame and cyclotomic

Source: https://mathoverflow.net/questions/439747 (Kenta Suzuki)
Credit: @asternberg

Use unramified degrees mₙ in a cofinal divisibility chain.
Local reciprocity presents abelianized inertia as the inverse limit
of the unit groups under norm. Its prime-to-p part is tame inertia.
For the pro-p part use principal units Uₙ. For the Galois group over
the tame-cyclotomic compositum use instead the kernel on principal
units of the norm to ℚ_p. In both cases remove torsion by qₙ:Uₙ→Vₙ.
After passing to a cofinal chain each norm kills the next torsion
subgroup. On the free quotients the transition maps have sections.

This gives the explicit topological product below. The first term
has ℤ_p-rank d*m₀ or d*m₀−1 respectively, d=[F:ℚ_p]. In *both*
cases each successive kernel has rank d*(mₙ₊₁−mₙ), so even after
the tame and cyclotomic extensions a countably infinite product of
copies of ℤ_p remains. No equivariance of the chosen splittings is
asserted. The norm-limit description retains the Frobenius action.
-/

namespace OMA.S_mo_439747

def limit {U : ℕ → Type} [∀ n, AddCommGroup (U n)] (N : ∀ n, U (n+1) →+ U n) :
    AddSubgroup (∀ n, U n) where
  carrier := {x | ∀ n, N n (x (n+1)) = x n}
  add_mem' := by
    intro x y hx hy n
    simp [hx n,hy n]
  zero_mem' := by intro n; simp
  neg_mem' := by intro x hx n; simp [hx n]

theorem main :
    ∀ (U V : ℕ → Type) [∀ n, AddCommGroup (U n)] [∀ n, AddCommGroup (V n)]
      [∀ n, TopologicalSpace (U n)] [∀ n, TopologicalSpace (V n)]
      [∀ n, CompactSpace (U n)] [∀ n, T2Space (U n)] [∀ n, T2Space (V n)]
      [∀ n, IsTopologicalAddGroup (V n)]
      (N : ∀ n, U (n+1) →+ U n) (f : ∀ n, V (n+1) →+ V n)
      (q : ∀ n, U n →+ V n) (s : ∀ n, V n →+ V (n+1)),
      (∀ n, Continuous (N n)) → (∀ n, Continuous (q n)) → (∀ n, Continuous (s n)) →
      (∀ n, Function.Surjective (q n)) →
      (∀ n x, f n (s n x) = x) →
      (∀ n x, f n (q (n+1) x) = q n (N n x)) →
      (∀ n x, q (n+1) x = 0 → N n x = 0) →
      ∃ e : limit N ≃ₜ+ (V 0 × ∀ n, (f n).ker),
        ∀ x : limit N, (e x).1 = q 0 (x.val 0) ∧
          ∀ n, ((e x).2 n).val = q (n+1) (x.val (n+1)) - s n (q n (x.val n)) := by
  sorry

end OMA.S_mo_439747
