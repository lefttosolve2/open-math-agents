import OMAStatements.S_arxiv_1911_03687

/-!
Disproof. The network X -> 2X, X -> 0 (one species, both rates one) has field identically zero, so every
positive state is an equilibrium. The equilibrium 1 is Lyapunov stable (every solution is constant) but not
locally attracting (the constant solution at 1 + delta/2 stays away from 1), so the conclusion of main fails.
-/

namespace OMA.D_arxiv_1911_03687

open OMA.S_arxiv_1911_03687 Filter Topology Set

/-- X -> 2X and X -> 0, both at rate one. -/
noncomputable def net : Network 1 2 where
  input := fun _ => fun _ => 1
  output := fun i => fun _ => if i = 0 then 2 else 0
  rate := fun _ => 1
  rate_pos := fun _ => one_pos
  changes := by
    intro i h
    have h0 := congrFun h 0
    fin_cases i <;> simp at h0

lemma change_zero : change net 0 = fun _ => 1 := by
  funext j
  simp [change, net]
  norm_num

lemma field_zero (x : State 1) : field net x = 0 := by
  funext j
  simp [field, flux, change, net, Fin.sum_univ_two]
  ring

lemma stable (a : State 1) : IsStable net a := by
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro T _ u hu _ h0 t ht
  have hcont : ContinuousOn u (Icc 0 T) := fun s hs => (hu s hs).2.continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hcont (fun s hs => by
    have h1 := (hu s (Ico_subset_Icc_self hs)).2
    rw [field_zero] at h1
    exact h1.mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1)))
  rw [hconst t ht]
  exact h0

lemma not_attracting : ¬ IsLocallyAttracting net (fun _ => 1) := by
  rintro ⟨δ, hδ, h⟩
  have hx : (fun _ => 1 + δ / 2 : State 1) ∈ positiveClass net (fun _ => 1) := by
    refine ⟨fun j => by positivity, ?_⟩
    have e : ((fun _ => 1 + δ / 2 : State 1) - fun _ => 1) = (δ / 2) • change net 0 := by
      rw [change_zero]
      funext j
      simp
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  have hxd : ‖(fun _ => 1 + δ / 2 : State 1) - fun _ => 1‖ < δ := by
    rw [pi_norm_lt_iff hδ]
    intro j
    simp only [Pi.sub_apply, add_sub_cancel_left, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    linarith
  obtain ⟨_, h2⟩ := h _ hx hxd
  have hsol : IsForwardSolution net (fun _ => 1 + δ / 2 : State 1)
      (fun _ => (fun _ => 1 + δ / 2 : State 1)) := by
    refine ⟨rfl, fun t _ => ⟨fun j => by positivity, ?_⟩⟩
    rw [field_zero]
    exact hasDerivWithinAt_const _ _ _
  have ht := h2 _ hsol
  have e2 : (fun _ => 1 + δ / 2 : State 1) = fun _ => 1 := tendsto_nhds_unique tendsto_const_nhds ht
  have e3 := congrFun e2 0
  simp at e3
  linarith

end OMA.D_arxiv_1911_03687

open OMA.D_arxiv_1911_03687

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1911_03687.main) := by
  intro h
  obtain ⟨_, _, _, _, _, hatt⟩ :=
    h 1 2 one_pos two_pos net (fun _ => 1) (fun _ => one_pos) (field_zero _) (stable _)
  exact not_attracting hatt
