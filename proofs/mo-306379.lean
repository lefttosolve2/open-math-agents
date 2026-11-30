import OMAStatements.S_mo_306379
import Mathlib

namespace OMA.P_mo_306379
open OMA.S_mo_306379
open scoped Classical

theorem comp_pos {V E : Type} [Fintype V] [Nonempty V] (u v : E → V) (A : Finset E) :
    1 ≤ components u v A := by
  unfold components
  haveI : Nonempty (Quot (EdgeRel u v A)) := ⟨Quot.mk _ (Classical.arbitrary V)⟩
  exact Nat.card_pos

theorem comp_mono {V E : Type} [Fintype V] [Fintype E] (u v : E → V) (A : Finset E) :
    components u v Finset.univ ≤ components u v A := by
  unfold components
  apply Nat.card_le_card_of_surjective
    (Quot.map id (fun x y h => by
      obtain ⟨e, -, h1, h2⟩ := h
      exact ⟨e, Finset.mem_univ _, h1, h2⟩))
  intro q
  induction q using Quot.ind with
  | mk x => exact ⟨Quot.mk _ x, rfl⟩

theorem pow_mod4 (c : ℕ) (hc : 1 ≤ c) : 2 ^ c % 4 = if c = 1 then 2 else 0 := by
  split_ifs with h
  · subst h; rfl
  · obtain ⟨d, rfl⟩ : ∃ d, c = d + 2 := ⟨c - 2, by omega⟩
    rw [pow_add]; simp [Nat.mul_mod_left]

theorem pow_mod2 (c : ℕ) : 2 ^ c % 2 = if c = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; rfl
  · obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    rw [pow_succ]; simp

end OMA.P_mo_306379

open OMA.S_mo_306379 OMA.P_mo_306379 in
theorem OMA.solution : type_of% @OMA.S_mo_306379.main := by
  classical
  intro V E _ _ _ u v
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_nat_mod]
    rw [Finset.sum_congr rfl (fun A _ => pow_mod4 _ (comp_pos u v A))]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    unfold connectedSpans
    rw [mul_comm]
  · split_ifs with hk
    · unfold tutte32 connectedSpans
      rw [Finset.sum_nat_mod]
      rw [Finset.sum_congr rfl (fun A _ => pow_mod2 _)]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1
      congr 1
      apply Finset.filter_congr
      intro A _
      have := comp_pos u v A
      rw [hk]; omega
    · have hzero : connectedSpans u v = 0 := by
        unfold connectedSpans
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro A _ hA
        have h1 := comp_mono u v A
        have h2 := comp_pos u v (Finset.univ : Finset E)
        exact hk (by omega)
      simp [hzero]
