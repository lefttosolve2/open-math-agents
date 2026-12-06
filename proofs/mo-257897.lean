import OMAStatements.S_mo_257897
import Mathlib

/-!
Take k = 1 and kn n = k. The constant 1 is a Neumann mode for eigenvalue 0 and sin is a
Dirichlet mode for eigenvalue 1. A Dirichlet mode for eigenvalue 0 would have constant
derivative on (0, pi), hence be affine there, hence (by continuity) affine on [0, pi] and
vanishing at both ends, so zero: impossible. The constant 1 violates the Dirichlet condition,
and a limit of the zero sequence is 0, which reduces the last claim to the previous one.
-/

open Set Filter Topology OMA.S_mo_257897 in
theorem OMA.solution : type_of% @OMA.S_mo_257897.main := by
  have hp : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have Z : ¬ ∃ u, Mode (fun _ => 1) D 0 u := by
    intro ⟨u, hu⟩
    unfold Mode D at hu
    obtain ⟨hc, ⟨x0, hx0, hux0⟩, ⟨h0, hpi⟩, hd⟩ := hu
    have hd' : ∀ x ∈ Ioo 0 Real.pi, HasDerivAt (deriv u) 0 x := fun x hx => by
      simpa using (hd x hx).2
    obtain ⟨c, hcst⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx => (hd' x hx).differentiableAt.differentiableWithinAt)
      (by intro x hx; exact (hd' x hx).deriv)
    obtain ⟨e, he⟩ : ∃ e : ℝ, e = u (Real.pi / 2) - c * (Real.pi / 2) := ⟨_, rfl⟩
    have hg : ∀ x : ℝ, HasDerivAt (fun x => c * x + e) c x := fun x => by
      simpa using ((hasDerivAt_id x).const_mul c).add_const e
    have heq : EqOn u (fun x => c * x + e) (Ioo 0 Real.pi) :=
      isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
        (fun x hx => (hd x hx).1.differentiableWithinAt)
        (fun x _ => (hg x).differentiableAt.differentiableWithinAt)
        (by intro x hx; rw [hcst x hx, (hg x).deriv]) hp (by rw [he]; ring)
    have hcl := heq.of_subset_closure hc (by fun_prop) Ioo_subset_Icc_self
      (closure_Ioo Real.pi_pos.ne).symm.subset
    have h1 : e = 0 := by
      have := hcl (left_mem_Icc.2 Real.pi_pos.le)
      change u 0 = c * 0 + e at this
      linarith
    have h2 : c * Real.pi = 0 := by
      have := hcl (right_mem_Icc.2 Real.pi_pos.le)
      change u Real.pi = c * Real.pi + e at this
      linarith
    have hc0 : c = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact h
      · exact absurd h Real.pi_pos.ne'
    apply hux0
    have := heq hx0
    change u x0 = c * x0 + e at this
    rw [this, hc0, h1]
    ring
  refine ⟨fun _ => 1, fun _ => fun _ => 1, fun _ => rfl, fun _ => rfl, ?_, ?_, Z, ?_, ?_⟩
  · intro n
    unfold Mode N
    refine ⟨continuousOn_const, ⟨Real.pi / 2, hp, one_ne_zero⟩,
      ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩, fun x _ => ⟨differentiableAt_const _, ?_⟩⟩
    simpa using hasDerivAt_const x (0 : ℝ)
  · unfold Mode D
    refine ⟨Real.continuous_sin.continuousOn, ⟨Real.pi / 2, hp, by simp⟩,
      ⟨Real.sin_zero, Real.sin_pi⟩, fun x _ => ⟨Real.differentiableAt_sin, ?_⟩⟩
    simpa using Real.hasDerivAt_cos x
  · intro ⟨a, ha⟩
    unfold Mode D at ha
    exact one_ne_zero ha.2.2.1.1
  · intro ⟨a, u, hm, ht⟩
    have h := tendsto_nhds_unique tendsto_const_nhds ht
    subst h
    exact Z ⟨u, hm⟩
