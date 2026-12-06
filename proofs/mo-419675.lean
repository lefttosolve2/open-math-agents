import OMAStatements.S_mo_419675
import Mathlib

def OMA.pot419675 (k x : Fin 3) : ℤ := if x = k + 2 then 1 else 0

lemma OMA.inc_pot419675 (k x y : Fin 3) (hx : x ≠ k) (hy : y ≠ k) :
    OMA.S_mo_419675.inc x y = OMA.pot419675 k y - OMA.pot419675 k x := by
  revert k x y; decide

theorem OMA.solution : type_of% @OMA.S_mo_419675.main := by
  intro D V F _ _ _ flip rot vertex face c outer _ _ hrot _ hc hout hin
  by_contra hne
  push_neg at hne
  choose k hk using hne
  have htot : (∑ d, OMA.S_mo_419675.inc (c d) (c (rot (flip d)))) =
      ∑ f, ∑ d, if face d = f then OMA.S_mo_419675.inc (c d) (c (rot (flip d))) else 0 := by
    rw [Finset.sum_comm]; simp
  have hsplit : (∑ f, ∑ d, if face d = f then OMA.S_mo_419675.inc (c d) (c (rot (flip d))) else 0) =
      ∑ d, if face d = outer then OMA.S_mo_419675.inc (c d) (c (rot (flip d))) else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ outer)]
    rw [Finset.sum_eq_zero (fun f hf => hin f (Finset.ne_of_mem_erase hf)), add_zero]
  have hzero : (∑ d, OMA.S_mo_419675.inc (c d) (c (rot (flip d)))) = 0 := by
    have e1 : (∑ d, OMA.S_mo_419675.inc (c d) (c (rot (flip d)))) =
        ∑ d, OMA.S_mo_419675.inc (c (flip d)) (c (rot (flip d))) := by
      simp [hc]
    rw [e1, Equiv.sum_comp flip (fun e => OMA.S_mo_419675.inc (c e) (c (rot e)))]
    let ψ : D → ℤ := fun e => OMA.pot419675 (k (vertex e)) (c e)
    have e2 : ∀ e, OMA.S_mo_419675.inc (c e) (c (rot e)) = ψ (rot e) - ψ e := by
      intro e
      simp only [ψ, hrot]
      exact OMA.inc_pot419675 _ _ _ (hk _ e rfl) (hk _ (rot e) (hrot e))
    simp only [e2, Finset.sum_sub_distrib, Equiv.sum_comp rot ψ, sub_self]
  exact hout (hsplit ▸ htot ▸ hzero)
