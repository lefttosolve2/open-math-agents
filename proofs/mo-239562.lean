import OMAStatements.S_mo_239562
import Mathlib

/-!
Split the powerset of `insert b s` into subsets avoiding `b` and subsets containing `b`.
The weights satisfy `w (n+1) k + w (n+1) (k+1) = w n k`, which makes the difference of
payoffs collapse termwise to the edge formula; the second claim follows by symmetry.
-/

theorem OMA.solution : type_of% @OMA.S_mo_239562.main := by
  intro P _ v s i j _ hi hj
  have W : ∀ n k : ℕ, k ≤ n → OMA.S_mo_239562.w (n+1) k + OMA.S_mo_239562.w (n+1) (k+1)
      = OMA.S_mo_239562.w n k := by
    intro n k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have e1 : k + d + 1 - k = d + 1 := by omega
    have e2 : k + d + 1 - (k + 1) = d := by omega
    have e3 : k + d - k = d := by omega
    simp only [OMA.S_mo_239562.w, e1, e2, e3]
    rw [← add_div,div_eq_div_iff (by positivity) (by positivity)]
    rw [Nat.factorial_succ (k + d + 1), Nat.factorial_succ d, Nat.factorial_succ k]
    push_cast
    ring
  have L : ∀ a b : P, b ∉ s → OMA.S_mo_239562.payoff v (insert b s) a
      - OMA.S_mo_239562.payoff v s a = ∑ t ∈ s.powerset, OMA.S_mo_239562.w (s.card+1) (t.card+1)
        * (v (insert a (insert b t)) - v (insert a t) - v (insert b t) + v t) := by
    intro a b hb
    unfold OMA.S_mo_239562.payoff
    rw [Finset.sum_powerset_insert hb, Finset.card_insert_of_notMem hb, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hts := Finset.mem_powerset.mp ht
    have hbt : b ∉ t := fun h => hb (hts h)
    rw [Finset.card_insert_of_notMem hbt]
    have hW := W s.card t.card (Finset.card_le_card hts)
    linear_combination (v (insert a t) - v t) * hW
  refine ⟨L i j hj, ?_⟩
  rw [L j i hi]
  unfold OMA.S_mo_239562.edge
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.insert_comm j i t]
  ring
