import OMAStatements.S_mo_255902
import Mathlib

theorem OMA.mo255902_mul : ∀ a b : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3),
    a ^ 4 = 1 → b ^ 4 = 1 → (a * b) ^ 4 = 1 := by decide +kernel

theorem OMA.mo255902_comm : ∀ a b : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3),
    (a * b * a⁻¹ * b⁻¹) ^ 4 = 1 := by decide +kernel

theorem OMA.mo255902_not : ∃ A : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3),
    ¬ A ^ 4 = 1 := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_255902.main) := by
  intro h
  have h3 : commutator (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = ⊤ :=
    h 3 1 Nat.prime_three (by norm_num) le_rfl
  let N : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :=
    { carrier := {a | a ^ 4 = 1}
      mul_mem' := fun {a b} ha hb => OMA.mo255902_mul a b ha hb
      one_mem' := one_pow 4
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_setOf_eq] at ha ⊢
        rw [inv_pow, ha, inv_one] }
  have hle : commutator (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) ≤ N := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [commutatorElement_def]
    exact OMA.mo255902_comm a b
  obtain ⟨A, hA⟩ := OMA.mo255902_not
  have hmem : A ∈ N := by
    apply hle
    rw [h3]
    trivial
  exact hA hmem
