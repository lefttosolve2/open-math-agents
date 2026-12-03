import OMAStatements.S_mo_331644
import Mathlib

namespace OMA.W205b

open OMA.S_mo_331644 Equiv

theorem inverseWord_inj {k : ℕ} {σ τ : Perm (Fin k)} (h : inverseWord σ = inverseWord τ) :
    σ = τ := by
  have hred : ∀ ρ : Perm (Fin k),
      FreeGroup.IsReduced (List.ofFn fun i => (ρ i, false)) := by
    intro ρ
    apply List.Pairwise.isChain
    apply List.pairwise_of_forall_mem_list
    intro a ha b hb _
    rw [List.mem_ofFn] at ha hb
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    rfl
  have h2 := congrArg FreeGroup.toWord h
  unfold inverseWord at h2
  rw [FreeGroup.toWord_mk, FreeGroup.toWord_mk, (hred σ).reduce_eq, (hred τ).reduce_eq] at h2
  have h3 := List.ofFn_injective h2
  ext i
  have := congrFun h3 i
  simp only [Prod.mk.injEq, and_true] at this
  rw [this]

theorem laurent_ne (k : ℕ) : laurent k ≠ 0 := by
  intro h
  have h2 := congrArg (fun f => f.coeff (inverseWord (1 : Perm (Fin k)))) h
  simp only [laurent, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single,
    Finsupp.coe_finsetSum, Finset.sum_apply, MonoidAlgebra.coeff_zero,
    Finsupp.coe_zero, Pi.zero_apply] at h2
  rw [Finset.sum_eq_single (1 : Perm (Fin k))] at h2
  · simp at h2
  · intro σ _ hσ
    rw [Finsupp.single_apply, if_neg]
    intro e
    exact hσ (inverseWord_inj e)
  · simp

theorem alt_zero (n : ℕ) (x : Fin (n*n+1) → Matrix (Fin n) (Fin n) ℂ) :
    alternatingProduct x = 0 := by
  have e : alternatingProduct x =
      MultilinearMap.alternatization
        (MultilinearMap.mkPiAlgebraFin ℂ (n*n+1) (Matrix (Fin n) (Fin n) ℂ)) x := by
    rw [MultilinearMap.alternatization_apply]
    unfold alternatingProduct
    rfl
  rw [e]
  apply AlternatingMap.map_linearDependent
  intro hli
  have := hli.fintype_card_le_finrank
  rw [Module.finrank_matrix] at this
  simp at this

end OMA.W205b

open OMA.S_mo_331644 in
theorem OMA.solution : type_of% @OMA.S_mo_331644.main := by
  intro n _
  refine ⟨OMA.W205b.laurent_ne _, fun X Y _ => OMA.W205b.alt_zero n _, ?_⟩
  refine ⟨fun _ => 1, fun _ => 0, fun _ => ?_⟩
  simp
