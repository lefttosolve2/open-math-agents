import Mathlib

/-!
# Associated primes and torsion functors

Source: https://mathoverflow.net/questions/247188
Credit: @max-otc

Let `R` be a commutative ring, `a` an ideal of `R`, and `M` an `R`-module. The source states:
`Ass_R(M) ∩ Var(a) = Ass_R(Γ_a(M))` and
`Ass_R(M) \ Var(a) ⊆ Ass_R(M / Γ_a(M))`.
The second inclusion is an equality when `M` is noetherian, but not in general. It gives a
counterexample where the inclusion is strict.
-/

namespace OMA.S_mo_247188

/-- The `a`-torsion submodule `Γ_a(M)`. -/
def torsionSub {R : Type} [CommRing R] (a : Ideal R) (M : Type)
    [AddCommGroup M] [Module R M] : Submodule R M where
  carrier := {x | ∃ n : ℕ, ∀ r ∈ a ^ n, r • x = 0}
  zero_mem' := ⟨0, fun r _ => smul_zero r⟩
  add_mem' := by
    rintro x y ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, fun r hr => ?_⟩
    rw [smul_add, hn r (Ideal.pow_le_pow_right (Nat.le_add_right n m) hr),
      hm r (Ideal.pow_le_pow_right (Nat.le_add_left m n) hr), add_zero]
  smul_mem' := by
    rintro c x ⟨n, hn⟩
    exact ⟨n, fun r hr => by rw [smul_comm, hn r hr, smul_zero]⟩

/-- The assassin `Ass_R(N)`: prime ideals that are annihilators of elements of `N`. -/
def Ass (R : Type) [CommRing R] (N : Type) [AddCommGroup N] [Module R N] :
    Set (Ideal R) :=
  {p | p.IsPrime ∧ ∃ x : N, ∀ r : R, r ∈ p ↔ r • x = 0}

/-- Prime ideals containing `a`. -/
def Var {R : Type} [CommRing R] (a : Ideal R) : Set (Ideal R) :=
  {p | p.IsPrime ∧ a ≤ p}

theorem main :
    ∀ (R : Type) [CommRing R] (a : Ideal R)
      (M : Type) [AddCommGroup M] [Module R M],
      Ass R M ∩ Var a = Ass R (torsionSub a M) ∧
      Ass R M \ Var a ⊆ Ass R (M ⧸ torsionSub a M) := by
  sorry

end OMA.S_mo_247188
