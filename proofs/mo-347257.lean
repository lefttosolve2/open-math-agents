import OMAStatements.S_mo_347257
import Mathlib

/-!
Both sides share the denominator `r ^ t`, so it suffices to compare numerators. We prove, by
induction on `t` and for every starting count vector `c`, that the number of words of length `t`
whose frequencies added to `c` reach the goal is `successfulWords k m t c`: a word of length `t + 1`
is a first letter `i` followed by a word of length `t`, and the first letter turns `c` into
`update c i`, which is exactly the recursion defining `successfulWords`. Then take `c = 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_347257.main := by
  intro r k m t _ _
  have key : ∀ (t : ℕ) (c : Fin r → ℕ),
      (Finset.univ.filter (fun word : Fin t → Fin r =>
        OMA.S_mo_347257.reached k m
          (fun i => c i + OMA.S_mo_347257.frequency word i))).card =
      OMA.S_mo_347257.successfulWords k m t c := by
    intro t
    induction t with
    | zero =>
      intro c
      rw [Finset.card_filter, Fintype.sum_unique]
      simp [OMA.S_mo_347257.frequency, OMA.S_mo_347257.successfulWords]
    | succ n ih =>
      intro c
      rw [Finset.card_filter, ← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n + 1) => Fin r),
        Fintype.sum_prod_type]
      show _ = ∑ i : Fin r, OMA.S_mo_347257.successfulWords k m n (OMA.S_mo_347257.update c i)
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← ih, Finset.card_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hf : (fun j => c j + OMA.S_mo_347257.frequency
          (Fin.consEquiv (fun _ : Fin (n + 1) => Fin r) (i, w)) j) =
          fun j => OMA.S_mo_347257.update c i j + OMA.S_mo_347257.frequency w j := by
        funext j
        simp only [Fin.consEquiv_apply, OMA.S_mo_347257.frequency, OMA.S_mo_347257.update,
          Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        ring
      rw [hf]
  have h0 := key t 0
  simp only [Pi.zero_apply, zero_add] at h0
  rw [h0]
