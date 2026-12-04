import OMAStatements.S_mo_73004

namespace OMA.P_mo_73004

open OMA.S_mo_73004
open scoped BigOperators

theorem solution : type_of% @OMA.S_mo_73004.main := by
  constructor
  · intro n hn perms
    refine ⟨fun _ => 0, fun s => ∑ i : Fin n, if s i then (1 : ℝ) else 0, ?_, ?_, ?_⟩
    · intro _ _ _; rfl
    · intro p _ s
      exact Equiv.sum_comp p (fun i => if s i then (1 : ℝ) else 0)
    · refine ⟨fun _ => false, fun _ => true, rfl, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      exact hn0.symm
  · intro n
    let e := Fintype.equivFin (Fin n → Bool)
    let f : (Fin n → Bool) → ℝ := fun s => ((e s : ℕ) : ℝ)
    have hf_inj : Function.Injective f :=
      Nat.cast_injective.comp (Fin.val_injective.comp e.injective)
    refine ⟨f, ?_, ?_⟩
    · intro p hp s
      rw [Set.mem_singleton_iff.mp hp]
      rfl
    · intro reps hreps
      have huniv : reps = Finset.univ := by
        ext s
        simp only [Finset.mem_univ, iff_true]
        obtain ⟨t, ht, hft⟩ := hreps s
        rwa [hf_inj hft] at ht
      rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

end OMA.P_mo_73004

theorem OMA.solution : type_of% @OMA.S_mo_73004.main :=
  OMA.P_mo_73004.solution
