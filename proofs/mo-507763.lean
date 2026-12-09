import OMAStatements.S_mo_507763
import Mathlib

-- Problem: mo-507763
-- Upstream: https://mathoverflow.net/questions/507763
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux507763
open OMA.S_mo_507763

lemma inf_of {α : Type} (h : IsInfinite α) : Infinite α := by
  by_contra hf
  rw [not_infinite_iff_finite] at hf
  exact (h (Nat.card α)).false (Finite.equivFin α)

lemma isInf_of (α : Type) [Infinite α] : IsInfinite α :=
  fun _ => ⟨fun e => not_finite_iff_infinite.2 ‹Infinite α› (Finite.of_equiv _ e.symm)⟩

lemma sum_self (α : Type) [Infinite α] : Nonempty (α ≃ α ⊕ α) := by
  apply Cardinal.eq.1
  simp [Cardinal.add_eq_self (Cardinal.aleph0_le_mk α)]

lemma prod_self (α : Type) [Infinite α] (k : ℕ) : Nonempty (α ≃ Fin (2 ^ k) × α) := by
  apply Cardinal.eq.1
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_fin]
  exact (Cardinal.mul_eq_right (Cardinal.aleph0_le_mk α) ((Cardinal.natCast_lt_aleph0).le.trans (Cardinal.aleph0_le_mk α)) (by exact_mod_cast (by positivity : (2 ^ k : ℕ) ≠ 0))).symm

lemma par {γ β : Type} [Finite γ] (e : γ ≃ β ⊕ β) : Nat.card γ = 2 * Nat.card β := by
  have : Finite β := Finite.of_injective (fun b => e.symm (Sum.inl b))
    (fun a b h => by simpa using h)
  rw [Nat.card_congr e, Nat.card_sum]; omega

lemma dedekind (α : Type) [Infinite α] : IsDedekindInfinite α :=
  ⟨Infinite.natEmbedding α, (Infinite.natEmbedding α).injective⟩

end OMA.Aux507763

open OMA.S_mo_507763 OMA.Aux507763 in
theorem OMA.solution : type_of% @OMA.S_mo_507763.main := by
  refine ⟨?_, fun _ => ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro α ⟨β, ⟨e⟩⟩ ⟨β', ⟨e'⟩⟩
    by_cases hf : Finite α
    · have h1 := par e
      have h2 := par e'
      rw [Finite.card_option] at h2
      omega
    · rw [not_finite_iff_infinite] at hf
      exact dedekind α
  · intro α h
    have := inf_of h
    exact dedekind α
  · intro α h
    have := inf_of h
    exact ⟨α, α, h, h, sum_self α⟩
  · intro α k h
    have := inf_of h
    exact ⟨α, prod_self α k⟩
  · intro n
    exact ⟨Fin n, ⟨(finCongr (two_mul n)).trans finSumFinEquiv.symm⟩⟩
  · rintro n ⟨β, ⟨e⟩⟩
    have h1 := par e
    rw [Nat.card_fin] at h1
    omega
  · exact isInf_of ℕ
  · exact ⟨ℕ, ⟨Equiv.natSumNatEquivNat.symm⟩⟩
  · exact ⟨id, Function.injective_id⟩
