import OMAStatements.S_mo_190974
import Mathlib

/-!
Conjugation by the odd transposition (0 1) is an automorphism of order 2 of A₅ which is
neither inner (the centraliser of the 3-cycles (0 1 2) and (2 3 4) is trivial, so it would
have to be conjugation by (0 1) itself, which is odd), nor conjugation by (2 3), nor trivial.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_190974.main) := by
  intro h
  have ha : Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2 ∈ alternatingGroup (Fin 5) := by
    rw [Equiv.Perm.mem_alternatingGroup]; decide
  have hb : Equiv.swap (2 : Fin 5) 3 * Equiv.swap 3 4 ∈ alternatingGroup (Fin 5) := by
    rw [Equiv.Perm.mem_alternatingGroup]; decide
  have hsq : OMA.S_mo_190974.conj (Equiv.swap 0 1) ^ 2 = 1 := by
    rw [sq]
    refine MulEquiv.ext fun x => Subtype.ext ?_
    change Equiv.swap (0 : Fin 5) 1 * (Equiv.swap 0 1 * x.val * (Equiv.swap 0 1)⁻¹) *
      (Equiv.swap 0 1)⁻¹ = x.val
    simp [mul_assoc]
  have hne : OMA.S_mo_190974.conj (Equiv.swap 0 1) ≠ 1 := by
    intro e
    have e1 : Equiv.swap (0 : Fin 5) 1 * (Equiv.swap 0 1 * Equiv.swap 1 2) * (Equiv.swap 0 1)⁻¹
        = Equiv.swap 0 1 * Equiv.swap 1 2 :=
      congrArg (fun f : MulAut OMA.S_mo_190974.S => (f ⟨_, ha⟩).val) e
    exact absurd e1 (by decide)
  have cen : ∀ t : Equiv.Perm (Fin 5), t * (Equiv.swap 0 1 * Equiv.swap 1 2) =
      (Equiv.swap 0 1 * Equiv.swap 1 2) * t → t * (Equiv.swap 2 3 * Equiv.swap 3 4) =
      (Equiv.swap 2 3 * Equiv.swap 3 4) * t → t = 1 := by
    decide +kernel
  rcases h _ (orderOf_eq_prime hsq hne) with ⟨s, hs⟩ | hs | hs
  · have e1 : Equiv.swap (0 : Fin 5) 1 * (Equiv.swap 0 1 * Equiv.swap 1 2) * (Equiv.swap 0 1)⁻¹
        = s.val * (Equiv.swap 0 1 * Equiv.swap 1 2) * s.val⁻¹ :=
      congrArg (fun f : MulAut OMA.S_mo_190974.S => (f ⟨_, ha⟩).val) hs
    have e2 : Equiv.swap (0 : Fin 5) 1 * (Equiv.swap 2 3 * Equiv.swap 3 4) * (Equiv.swap 0 1)⁻¹
        = s.val * (Equiv.swap 2 3 * Equiv.swap 3 4) * s.val⁻¹ :=
      congrArg (fun f : MulAut OMA.S_mo_190974.S => (f ⟨_, hb⟩).val) hs
    have comm : ∀ x : Equiv.Perm (Fin 5),
        Equiv.swap (0 : Fin 5) 1 * x * (Equiv.swap 0 1)⁻¹ = s.val * x * s.val⁻¹ →
        s.val⁻¹ * Equiv.swap 0 1 * x = x * (s.val⁻¹ * Equiv.swap 0 1) := by
      intro x e
      calc s.val⁻¹ * Equiv.swap 0 1 * x
          = s.val⁻¹ * (Equiv.swap (0 : Fin 5) 1 * x * (Equiv.swap 0 1)⁻¹) * Equiv.swap 0 1 := by
            group
        _ = s.val⁻¹ * (s.val * x * s.val⁻¹) * Equiv.swap 0 1 := by rw [e]
        _ = x * (s.val⁻¹ * Equiv.swap 0 1) := by group
    have ht := cen _ (comm _ e1) (comm _ e2)
    have hsv : s.val = Equiv.swap 0 1 := inv_mul_eq_one.mp ht
    have hs' := s.property
    rw [hsv, Equiv.Perm.mem_alternatingGroup] at hs'
    exact absurd hs' (by decide)
  · have e1 : Equiv.swap (0 : Fin 5) 1 * (Equiv.swap 0 1 * Equiv.swap 1 2) * (Equiv.swap 0 1)⁻¹
        = Equiv.swap 2 3 * (Equiv.swap 0 1 * Equiv.swap 1 2) * (Equiv.swap 2 3)⁻¹ :=
      congrArg (fun f : MulAut OMA.S_mo_190974.S => (f ⟨_, ha⟩).val) hs
    exact absurd e1 (by decide)
  · exact hne hs
