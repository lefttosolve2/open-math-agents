import OMAStatements.S_mo_473435

namespace OMA.P_mo_473435

open OMA.S_mo_473435

theorem solution :
    ∃ (M : Type) (R : M → M → Prop) (A : ℕ → Set M),
      (∀ n, A n ⊆ A (n + 1)) ∧ (∀ n, Sat R (A n)) ∧ ¬ Sat R (⋃ n, A n) := by
  refine ⟨ℕ, fun a b => b ≤ a, fun n => {k : ℕ | k ≤ n}, ?_, ?_, ?_⟩
  · intro n k hk
    exact Nat.le_succ_of_le hk
  · intro n
    refine ⟨n, Nat.le_refl n, fun y hy => ⟨n, Nat.le_refl n, Nat.le_refl n, hy⟩⟩
  · rintro ⟨x, _, hforall⟩
    have hx1 : x + 1 ∈ ⋃ n, {k : ℕ | k ≤ n} :=
      Set.mem_iUnion.mpr ⟨x + 1, Nat.le_refl (x + 1)⟩
    obtain ⟨z, _, hxz, hzy⟩ := hforall (x + 1) hx1
    omega

end OMA.P_mo_473435

theorem OMA.solution : type_of% @OMA.S_mo_473435.main :=
  OMA.P_mo_473435.solution
