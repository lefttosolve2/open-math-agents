import OMAStatements.S_mo_309702

-- Problem: Relation between different versions of Bar-Natan homology
-- Upstream: formal-conjectures statements/mo-309702.lean:0 (declaration OMA.S_mo_309702.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_309702

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_309702.main) := by
  intro hmain
  let z : C2 F := fun _ a c => if a = false ∧ c = false then 1 else 0
  have hz : ∀ s, d2 0 z s = 0 := by decide
  obtain ⟨p, hp, b, hb⟩ := hmain z hz
  have h0 : d2 Polynomial.X p (fun _ => false) = 0 := hp (fun _ => false)
  have hsum : Polynomial.X * p 0 false false + Polynomial.X * p 1 false false +
      Polynomial.X * p 2 false false = 0 := by
    simpa [d2, Fin.sum_univ_three, split] using h0
  have hcoeff : (p 0 false false).coeff 0 + (p 1 false false).coeff 0 +
      (p 2 false false).coeff 0 = 0 := by
    have h1 := congrArg (fun q : R => q.coeff 1) hsum
    simpa [Polynomial.coeff_add, Polynomial.coeff_X_mul] using h1
  have heval : ∀ i : Fin 3, (p i false false).coeff 0 = 1 := by
    intro i
    have hi := hb i false false
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [z, d1, split, zero_mul, add_zero, and_self, ite_true] at hi
    exact hi.symm
  rw [heval 0, heval 1, heval 2] at hcoeff
  have hne : (1 : F) + 1 + 1 ≠ 0 := by decide
  exact hne hcoeff
