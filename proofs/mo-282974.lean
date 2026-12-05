import OMAStatements.S_mo_282974

-- Problem: Semigroup cohomology of the semigroup of Hilbert polynomials
-- Upstream: formal-conjectures statements/mo-282974.lean:0 (declaration OMA.S_mo_282974.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_282974

theorem OMA.solution : type_of% @OMA.S_mo_282974.main := by
  have h0 : Hilbert (0 : Polynomial ℚ) := by
    refine ⟨0, ⊤, fun _ _ _ => trivial, 0, ?_⟩
    intro n _
    haveI hsub : Subsingleton (R 0 ⧸ (⊤ : Ideal (R 0))) := by
      refine ⟨fun a b => ?_⟩
      refine Quotient.inductionOn₂' a b (fun x y => ?_)
      exact Ideal.Quotient.eq.mpr trivial
    have hbot : (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ n).map
        (Ideal.Quotient.mkₐ ℚ (⊤ : Ideal (R 0))).toLinearMap = ⊥ := by
      rw [eq_bot_iff]
      intro x _
      rw [Submodule.mem_bot]
      exact Subsingleton.elim x 0
    rw [hbot, finrank_bot]
    simp
  let z0 : G := ⟨0, Subsemigroup.subset_closure h0⟩
  have hmulz : ∀ x : G, x * z0 = z0 := fun x => Subtype.ext (mul_zero x.val)
  intro c hc
  refine ⟨fun x => c x z0, ?_⟩
  intro x y
  have h := hc x y z0
  rw [hmulz y] at h
  rw [add_comm (c x z0) (c y z0)]
  exact eq_sub_of_add_eq h
