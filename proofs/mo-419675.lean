import OMAStatements.S_mo_419675

open OMA.S_mo_419675

namespace OMA.P_mo_419675

theorem inc_eq : ∀ m a b : Fin 3, a ≠ m → b ≠ m →
    inc a b = (if b = m + 2 then 1 else 0) - (if a = m + 2 then (1:ℤ) else 0) := by
  unfold inc; decide

end OMA.P_mo_419675

theorem OMA.solution : type_of% @OMA.S_mo_419675.main := by
  intro D V F _ _ _ flip rot vertex face c outer hff _ hv hface hc hout hin
  by_contra h
  push_neg at h
  choose m hm using h
  apply hout
  have total : ∑ f, (∑ d, if face d = f then inc (c d) (c (rot (flip d))) else 0)
      = ∑ d, inc (c d) (c (rot (flip d))) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    simp
  have h1 : ∑ f, (∑ d, if face d = f then inc (c d) (c (rot (flip d))) else 0)
      = ∑ d, if face d = outer then inc (c d) (c (rot (flip d))) else 0 :=
    Finset.sum_eq_single outer (fun f _ hf => hin f hf)
      (fun h => absurd (Finset.mem_univ _) h)
  rw [← h1, total]
  have h2 : ∑ d, inc (c d) (c (rot (flip d))) = ∑ e, inc (c e) (c (rot e)) := by
    rw [← Equiv.sum_comp flip (fun e => inc (c e) (c (rot e)))]
    simp only [hc]
  rw [h2]
  have h3 : ∀ e, inc (c e) (c (rot e)) =
      (if c (rot e) = m (vertex (rot e)) + 2 then (1:ℤ) else 0)
        - (if c e = m (vertex e) + 2 then (1:ℤ) else 0) := by
    intro e
    have := OMA.P_mo_419675.inc_eq (m (vertex e)) (c e) (c (rot e)) (hm _ e rfl)
      (hm _ (rot e) (hv e))
    rw [hv]; exact this
  simp only [h3, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp rot (fun e => if c e = m (vertex e) + 2 then (1:ℤ) else 0)]
  simp
