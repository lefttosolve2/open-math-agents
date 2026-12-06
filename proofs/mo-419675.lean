import OMAStatements.S_mo_419675

namespace OMA.Aux_mo419675

def phi (k x : Fin 3) : ℤ := if x = k + 1 then 0 else if x = k + 2 then 1 else 0

lemma phi_spec : ∀ k a b : Fin 3, a ≠ k → b ≠ k →
    OMA.S_mo_419675.inc a b = phi k b - phi k a := by
  unfold OMA.S_mo_419675.inc phi
  decide

end OMA.Aux_mo419675

theorem OMA.solution : type_of% @OMA.S_mo_419675.main := by
  intro D V F _ _ _ flip rot vertex face c outer _ _ hv _ hc hout hother
  by_contra hno
  push_neg at hno
  choose miss hmiss using hno
  have hmiss' : ∀ d, c d ≠ miss (vertex d) := fun d h => hmiss (vertex d) d rfl h
  set T : D → ℤ := fun d => OMA.S_mo_419675.inc (c d) (c (rot (flip d))) with hT
  have h1 : ∑ d, T d = ∑ d, (if face d = outer then T d else 0) := by
    have : ∑ d, T d = ∑ f, ∑ d, (if face d = f then T d else 0) := by
      rw [Finset.sum_comm]
      simp
    rw [this, Finset.sum_eq_single outer]
    · intro f _ hf
      exact hother f hf
    · simp
  have h2 : ∑ d, T d ≠ 0 := by rw [h1]; exact hout
  set U : D → ℤ := fun e => OMA.S_mo_419675.inc (c e) (c (rot e)) with hU
  have h3 : ∑ d, T d = ∑ e, U e := by
    have : ∀ d, T d = U (flip d) := by
      intro d; simp only [hT, hU, hc]
    simp only [this]
    exact Equiv.sum_comp flip U
  set psi : D → ℤ := fun d => OMA.Aux_mo419675.phi (miss (vertex d)) (c d) with hpsi
  have h4 : ∀ e, U e = psi (rot e) - psi e := by
    intro e
    simp only [hU, hpsi, hv]
    apply OMA.Aux_mo419675.phi_spec
    · exact hmiss' e
    · have := hmiss' (rot e); rwa [hv] at this
  have h5 : ∑ e, U e = 0 := by
    simp only [h4, Finset.sum_sub_distrib]
    rw [Equiv.sum_comp rot psi]; simp
  exact h2 (h3.trans h5)
