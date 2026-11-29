import FormalConjectures.ErdosProblems.«91»

-- Problem: Erdős Problem 91 — unitSquare optimal
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/91.lean:120 (declaration Erdos91.erdos_91.test.unitSquare_optimal)
-- Credit: @rorcores (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
# The unit square is an optimal four-point configuration

The unit square has four points and its distances are `1` and `√2`, so it determines at most two
distinct distances. Conversely, four points of the plane never determine a single distance: if all
six distances were equal, the two differences within disjoint pairs and the difference of their pair sums would be
three nonzero, mutually orthogonal vectors in a two-dimensional space. Hence the minimum
number of distinct distances over four-point sets is two, and the unit square attains it.
-/

-- SPDX-License-Identifier: Apache-2.0

-- Baseline shortening: @jacklarmer. Earlier edits: @MMexicann and @nikkkitp.
open Erdos91 EuclideanGeometry
open scoped InnerProductSpace

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @Erdos91.erdos_91.test.unitSquare_optimal := by
  have d (p q : ℝ²) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  have L (S : Finset ℝ²) (hS : S.card = 4) : 2 ≤ distinctDistances S := by
    by_contra! h
    have hc : (distanceSet S).card ≤ 1 := Nat.le_of_lt_succ h
    let e := (S.equivFinOfCardEq hS).symm
    let p (i : Fin 4) : ℝ² := (e i).1
    have hi : Function.Injective p := Subtype.val_injective.comp e.injective
    have he (i j : Fin 4) (hne : i ≠ j := by decide) :
        (p i 0 - p j 0) ^ 2 + (p i 1 - p j 1) ^ 2 = dist (p 0) (p 1) ^ 2 := by
      rw [← d]
      have hd (i j : Fin 4) (hne : i ≠ j) : dist (p i) (p j) ∈ distanceSet S :=
        Finset.mem_image.2 ⟨(p i, p j), Finset.mem_offDiag.2 ⟨(e i).2, (e j).2, hi.ne hne⟩, rfl⟩
      exact congrArg (· ^ 2) (Finset.card_le_one.1 hc _ (hd i j hne) _ (hd 0 1 (by decide)))
    let v : Fin 3 → ℝ² := ![p 0 - p 1, p 2 - p 3, p 0 + p 1 - (p 2 + p 3)]
    have dot (x y : ℝ²) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    have hz : ∀ i, v i ≠ 0 := by
      intro i
      fin_cases i
      · exact sub_ne_zero.2 (hi.ne (by decide))
      · exact sub_ne_zero.2 (hi.ne (by decide))
      · have hlen : ⟪v 2, v 2⟫_ℝ = 2 * dist (p 0) (p 1)^2 := by
          rw [dot]
          simp [v]
          linear_combination he 0 2 + he 0 3 + he 1 2 + he 1 3 - he 0 1 - he 2 3
        intro h
        rw [show v 2 = 0 from h, inner_zero_left] at hlen
        exact (mul_pos two_pos (pow_pos (dist_pos.2 (hi.ne (by decide))) 2)).ne' hlen.symm
    have hv : LinearIndependent ℝ v :=
      linearIndependent_of_ne_zero_of_inner_eq_zero hz (by
        intro i j hij
        fin_cases i <;> fin_cases j <;> (try contradiction) <;> rw [dot] <;>
          simp [v] <;>
          nlinarith only [(he 0 2), (he 0 3), (he 1 2), (he 1 3)])
    simpa using hv.fintype_card_le_finrank
  have hc : unitSquare.card = 4 := by simp [unitSquare]
  have hs : distanceSet unitSquare ⊆ ({1, Real.sqrt 2} : Finset ℝ) := fun r hr => by
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.1 hr
    simp only [unitSquare, Finset.mem_offDiag, Finset.mem_insert,
      Finset.mem_singleton] at hpq
    obtain ⟨rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl, hne⟩ := hpq
    all_goals first
      | exact absurd rfl hne
      | (rw [← Real.sqrt_sq dist_nonneg, d]; norm_num)
  refine ⟨hc, le_antisymm (le_csInf ⟨_, unitSquare, hc, rfl⟩ ?_) (Nat.sInf_le ⟨_, hc, rfl⟩)⟩
  rintro _ ⟨S, hS, rfl⟩
  exact ((Finset.card_le_card hs).trans Finset.card_le_two).trans (L S hS)
