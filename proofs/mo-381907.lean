import OMAStatements.S_mo_381907
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace D8Wheel
open OMA.S_mo_381907

lemma solution : ∀ n : ℕ, 7 ≤ n → ¬ ∃ c : Fin (n+1) → Fin 4, IsEquitable4 n c := by
  rintro n hn ⟨c,hproper,heq⟩
  let f : Fin 4 → ℕ := fun i => (Finset.univ.filter fun v => c v=i).card
  have hhub : (Finset.univ.filter fun v => c v=c 0)={0} := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · intro hv
      by_contra hv0
      exact (hproper 0 v ⟨Ne.symm hv0,Or.inl rfl⟩) hv.symm
    · rintro rfl
      rfl
  have hcard : f (c 0)=1 := by
    change (Finset.univ.filter fun v => c v=c 0).card=1
    rw [hhub]
    simp
  have hb (i : Fin 4) : f i ≤ 2 := by
    have h := heq i (c 0)
    change f i ≤ f (c 0)+1 at h
    omega
  have hsum : ∑ i : Fin 4, f i=n+1 := by
    simpa [f] using Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset (Fin (n+1))) (Finset.univ : Finset (Fin 4)) c
  have hle : n+1 ≤ 7 := by
    calc
      n+1 = ∑ i : Fin 4, f i := hsum.symm
      _ = f (c 0)+∑ i ∈ Finset.univ.erase (c 0), f i :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ (c 0))).symm
      _ ≤ 1+∑ i ∈ Finset.univ.erase (c 0), 2 := by
        rw [hcard]
        exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ => hb i) 1
      _ = 7 := by simp
  omega
end D8Wheel

theorem OMA.solution : type_of% @OMA.S_mo_381907.main := D8Wheel.solution
