import OMAStatements.S_mse_2329046
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2329046.main := by
  have h1 : Set.Infinite {n : ℤ | Odd n} :=
    Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (2 * k + 1 : ℤ))
      (fun a b h => by simp only at h; omega) (fun k => ⟨(k : ℤ), rfl⟩)
  have h2 : Set.Infinite {m : ℕ | ∃ k : ℕ, m = 2 ^ k} :=
    Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 ^ k)
      (Nat.pow_right_injective le_rfl) (fun k => ⟨k, rfl⟩)
  haveI := h1.to_subtype
  haveI := h2.to_subtype
  rw [Cardinal.mk_eq_aleph0, Cardinal.mk_eq_aleph0]
