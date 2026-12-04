import OMAStatements.S_mo_419675

-- Problem: mo-419675
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_419675.main := by
  intro D V F instD instF instDec flip rot vertex face c outer hff hfne hrot hface hc hout hin
  by_contra hcon
  push_neg at hcon
  choose k hk using hcon
  have key : ∀ e, OMA.S_mo_419675.inc (c e) (c (rot e)) = (if c (rot e) = k (vertex e) + 2 then (1:ℤ) else 0) - (if c e = k (vertex e) + 2 then (1:ℤ) else 0) := by
    intro e
    have h1 := hk (vertex e) e rfl
    have h2 := hk (vertex e) (rot e) (hrot e)
    generalize c e = a at h1 ⊢
    generalize c (rot e) = b at h2 ⊢
    generalize k (vertex e) = x at h1 h2 ⊢
    revert a b x
    first
      | decide
      | (unfold OMA.S_mo_419675.inc; decide)
      | decide +kernel
  obtain ⟨G, hG⟩ : ∃ G : D → ℤ, ∀ d, G d = if c d = k (vertex d) + 2 then 1 else 0 := ⟨_, fun _ => rfl⟩
  have key' : ∀ e, OMA.S_mo_419675.inc (c e) (c (rot e)) = G (rot e) - G e := by
    intro e
    rw [hG, hG, hrot e]
    exact key e
  have hsum : ∑ e, OMA.S_mo_419675.inc (c e) (c (rot e)) = ∑ e, (G (rot e) - G e) := Finset.sum_congr rfl (fun e _ => key' e)
  have hzero : ∑ e, OMA.S_mo_419675.inc (c e) (c (rot e)) = 0 := by
    rw [hsum, Finset.sum_sub_distrib, Equiv.sum_comp rot G, sub_self]
  have hre : ∑ e, OMA.S_mo_419675.inc (c e) (c (rot e)) = ∑ d, OMA.S_mo_419675.inc (c d) (c (rot (flip d))) := by
    rw [← Equiv.sum_comp flip (fun e => OMA.S_mo_419675.inc (c e) (c (rot e)))]
    exact Finset.sum_congr rfl fun d _ => by simp only [hc d]
  have hsw : ∑ f, ∑ d, (if face d = f then OMA.S_mo_419675.inc (c d) (c (rot (flip d))) else 0) = ∑ d, OMA.S_mo_419675.inc (c d) (c (rot (flip d))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp
  have hz : ∑ f ∈ Finset.univ.erase outer, ∑ d, (if face d = f then OMA.S_mo_419675.inc (c d) (c (rot (flip d))) else 0) = 0 :=
    Finset.sum_eq_zero (fun f hf => hin f (Finset.ne_of_mem_erase hf))
  have hsplit := Finset.add_sum_erase Finset.univ (fun f => ∑ d, (if face d = f then OMA.S_mo_419675.inc (c d) (c (rot (flip d))) else 0)) (Finset.mem_univ outer)
  beta_reduce at hsplit
  rw [hz, add_zero] at hsplit
  exact hout (by rw [hsplit, hsw, ← hre, hzero])
