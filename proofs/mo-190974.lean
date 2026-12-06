import OMAStatements.S_mo_190974

namespace OMA.X_mo_190974

open Equiv Equiv.Perm OMA.S_mo_190974

/-- A 3-cycle in A5. -/
def c1 : S := ⟨swap (0 : Fin 5) 1 * swap 1 2, by
  rw [mem_alternatingGroup, map_mul, sign_swap (by decide), sign_swap (by decide)]; rfl⟩

/-- Another 3-cycle in A5. -/
def c2 : S := ⟨swap (2 : Fin 5) 3 * swap 3 4, by
  rw [mem_alternatingGroup, map_mul, sign_swap (by decide), sign_swap (by decide)]; rfl⟩

set_option maxRecDepth 100000 in
lemma key : ∀ s : Equiv.Perm (Fin 5),
    (swap (0 : Fin 5) 1 * (swap (0 : Fin 5) 1 * swap 1 2) * (swap (0 : Fin 5) 1)⁻¹
        = s * (swap (0 : Fin 5) 1 * swap 1 2) * s⁻¹ ∧
     swap (0 : Fin 5) 1 * (swap (2 : Fin 5) 3 * swap 3 4) * (swap (0 : Fin 5) 1)⁻¹
        = s * (swap (2 : Fin 5) 3 * swap 3 4) * s⁻¹) →
    s = swap 0 1 := by
  decide

end OMA.X_mo_190974

open Equiv Equiv.Perm OMA.X_mo_190974 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_190974.main) := by
  intro h
  have hk : ∀ s : Equiv.Perm (Fin 5),
      OMA.S_mo_190974.conj (swap (0 : Fin 5) 1) = OMA.S_mo_190974.conj s → s = swap 0 1 := by
    intro s hs
    apply key
    constructor
    · have := congrArg (fun f : MulAut OMA.S_mo_190974.S => (f c1).val) hs
      simpa [OMA.S_mo_190974.conj, c1] using this
    · have := congrArg (fun f : MulAut OMA.S_mo_190974.S => (f c2).val) hs
      simpa [OMA.S_mo_190974.conj, c2] using this
  have hne : OMA.S_mo_190974.conj (swap (0 : Fin 5) 1) ≠ 1 := by
    intro h1
    have h2 : OMA.S_mo_190974.conj (swap (0 : Fin 5) 1) = OMA.S_mo_190974.conj 1 := by
      rw [h1]
      ext x
      simp [OMA.S_mo_190974.conj]
    have := hk 1 h2
    revert this
    decide
  have hsq : OMA.S_mo_190974.conj (swap (0 : Fin 5) 1) ^ 2 = 1 := by
    ext x
    simp [OMA.S_mo_190974.conj, pow_two, mul_assoc]
  have hord : orderOf (OMA.S_mo_190974.conj (swap (0 : Fin 5) 1)) = 2 := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime hsq hne
  rcases h _ hord with ⟨s, hs⟩ | hs | hs
  · have h1 := hk _ hs
    have h2 := s.property
    rw [h1, mem_alternatingGroup, sign_swap (by decide)] at h2
    revert h2
    decide
  · have h1 := hk _ hs
    revert h1
    decide
  · exact hne hs
