import Mathlib

/-!
# The m-th symmetric product of C^n is simply connected
Source: https://mathoverflow.net/questions/134345
The asker's first question: is the m-th symmetric product of C^n simply connected?
Claim: for all m and n, the symmetric product Sym^m(C^n), i.e. the quotient of (C^n)^m by the
permutation action of the symmetric group S_m (with the quotient topology), is simply
connected. (It is in fact contractible; this is shown in the proof. The case n >= 3 asked
about is included.)
-/

namespace OMA.S_mo_134345

/-- Two m-tuples of points of `C^n` are equivalent when they differ by a permutation. -/
def symSetoid (m n : ℕ) : Setoid (Fin m → Fin n → ℂ) where
  r x y := ∃ σ : Equiv.Perm (Fin m), ∀ i, y i = x (σ i)
  iseqv :=
    { refl := fun x => ⟨1, fun i => rfl⟩
      symm := by
        rintro x y ⟨σ, hσ⟩
        refine ⟨σ⁻¹, fun i => ?_⟩
        rw [hσ (σ⁻¹ i)]
        simp
      trans := by
        rintro x y z ⟨σ, hσ⟩ ⟨τ, hτ⟩
        refine ⟨σ * τ, fun i => ?_⟩
        rw [hτ i, hσ (τ i)]
        rfl }

/-- The `m`-th symmetric product of `C^n` with the quotient topology. -/
abbrev SymProd (m n : ℕ) : Type := Quotient (symSetoid m n)

theorem main : ∀ m n : ℕ, SimplyConnectedSpace (SymProd m n) := by
  sorry

end OMA.S_mo_134345
