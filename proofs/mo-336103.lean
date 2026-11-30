import OMAStatements.S_mo_336103

namespace MO336103

/-- The three transpositions of `Fin 3`. -/
def T : Finset (Equiv.Perm (Fin 3)) := {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2}

end MO336103

open Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_336103.main := by
  constructor
  · intro X hX _
    have key : ∀ X : Finset (Equiv.Perm (Fin 3)), 3 < X.card → X * X * X = Finset.univ := by
      decide +kernel
    exact key X hX
  · intro t ht
    by_contra hlt
    have hcard : MO336103.T.card = 3 := by decide +kernel
    have hne : MO336103.T * MO336103.T * MO336103.T ≠ Finset.univ := by decide +kernel
    have hsw : ∀ x y : Fin 3, x ≠ y → Equiv.swap x y ∈ MO336103.T := by decide +kernel
    have hcl : Subgroup.closure (MO336103.T : Set (Equiv.Perm (Fin 3))) = ⊤ := by
      rw [eq_top_iff, ← Equiv.Perm.closure_isSwap]
      apply Subgroup.closure_mono
      rintro σ ⟨x, y, hxy, rfl⟩
      exact Finset.mem_coe.mpr (hsw x y hxy)
    exact hne (ht MO336103.T (by rw [hcard]; exact not_le.mp hlt) hcl)
