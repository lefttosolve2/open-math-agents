import OMAStatements.S_mo_457905
import Mathlib

-- Problem: mo-457905
-- Upstream: https://mathoverflow.net/questions/457905
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_457905

open OMA.S_mo_457905

private def linearEndo {V : Type} [AddCommGroup V] [Module ℝ V]
    (J : V → V) (h : IsLinearEndo J) : V →ₗ[ℝ] V where
  toFun := J
  map_add' := h.1
  map_smul' := h.2

private theorem almostComplexAlgebra (V : Type) [AddCommGroup V] [Module ℝ V]
    (J : V → V) (h : IsAlmostComplex J) :
    Function.Bijective J ∧
    (∀ x : V, J (-J x) = x ∧ -J (J x) = x) ∧
    (∀ (c : ℝ) (v : V), J v = c • v → v = 0) := by
  let L := linearEndo J h.1
  have inv₁ (x : V) : J (-J x) = x := by
    change L (-J x) = x
    rw [map_neg]
    change -(J (J x)) = x
    rw [h.2, neg_neg]
  have inv₂ (x : V) : -J (J x) = x := by rw [h.2, neg_neg]
  refine ⟨⟨?_, ?_⟩, fun x => ⟨inv₁ x, inv₂ x⟩, ?_⟩
  · intro x y heq
    simpa only [inv₂] using congrArg (fun z => -J z) heq
  · exact fun x => ⟨-J x, inv₁ x⟩
  · intro c v hv
    have hs : -v = (c * c) • v := by
      calc
        -v = J (J v) := (h.2 v).symm
        _ = c • J v := by simpa only [h.1.2] using congrArg J hv
        _ = (c * c) • v := by rw [hv, mul_smul]
    have hz : (c * c + 1) • v = 0 := by
      rw [add_smul, one_smul, ← hs, neg_add_cancel]
    exact (smul_eq_zero.mp hz).resolve_left (by nlinarith [sq_nonneg c])

private theorem oddImpossible (k : ℕ) (J : (Fin (2 * k + 1) → ℝ) → (Fin (2 * k + 1) → ℝ)) :
    ¬ IsAlmostComplex J := by
  intro h
  let L := linearEndo J h.1
  have hcomp : L.comp L =
      (-1 : ℝ) • (LinearMap.id : (Fin (2 * k + 1) → ℝ) →ₗ[ℝ] (Fin (2 * k + 1) → ℝ)) := by
    apply LinearMap.ext
    intro x
    change J (J x) = (-1 : ℝ) • x
    rw [h.2, neg_one_smul]
  have hd := congrArg (fun f => LinearMap.det f) hcomp
  rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one,
    Module.finrank_fin_fun, pow_add, pow_mul] at hd
  norm_num at hd
  nlinarith [sq_nonneg (LinearMap.det L)]

private theorem nijenhuisIdentities (V : Type) [AddCommGroup V] [Module ℝ V]
    (br : V → V → V) (J : V → V) (hb : IsLieBracket br) (hj : IsAlmostComplex J) :
    (∀ x y : V, nijenhuis br J x y = -nijenhuis br J y x) ∧
    (∀ x : V, nijenhuis br J x x = 0) ∧
    (∀ x y : V, nijenhuis br J (J x) y = -J (nijenhuis br J x y)) ∧
    (∀ x y : V, nijenhuis br J x (J y) = -J (nijenhuis br J x y)) ∧
    (∀ (x : V) (a b : ℝ), nijenhuis br J x (a • x + b • J x) = 0) := by
  rcases hb with ⟨brAddLeft, brSmulLeft, brAddRight, brSmulRight, brSelf, _⟩
  let L := linearEndo J hj.1
  have jZero : J 0 = 0 := L.map_zero
  have jNeg (x : V) : J (-x) = -J x := L.map_neg x
  have jSub (x y : V) : J (x - y) = J x - J y := L.map_sub x y
  have brNegLeft (x y : V) : br (-x) y = -br x y := by
    simpa only [neg_one_smul] using brSmulLeft (-1) x y
  have brSkew (x y : V) : br x y = -br y x := by
    have h := brSelf (x + y)
    rw [brAddLeft, brAddRight, brAddRight, brSelf, brSelf, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have skew (x y : V) : nijenhuis br J x y = -nijenhuis br J y x := by
    unfold nijenhuis
    rw [brSkew (J x) (J y), brSkew (J x) y, brSkew x (J y), brSkew x y]
    simp only [jNeg]
    abel
  have diagonal (x : V) : nijenhuis br J x x = 0 := by
    unfold nijenhuis
    rw [brSelf, brSelf, brSkew (J x) x, jNeg]
    abel
  have first (x y : V) : nijenhuis br J (J x) y = -J (nijenhuis br J x y) := by
    simp only [nijenhuis, hj.2, brNegLeft, jNeg, jSub]
    abel
  have second (x y : V) : nijenhuis br J x (J y) = -J (nijenhuis br J x y) := by
    rw [skew x (J y), first, neg_neg, skew y x, jNeg]
  refine ⟨skew, diagonal, first, second, ?_⟩
  intro x a b
  have addRight (u v : V) :
      nijenhuis br J x (u + v) = nijenhuis br J x u + nijenhuis br J x v := by
    simp only [nijenhuis, hj.1.1, brAddRight]
    abel
  have smulRight (c : ℝ) (u : V) :
      nijenhuis br J x (c • u) = c • nijenhuis br J x u := by
    simp only [nijenhuis, hj.1.2, brSmulRight, smul_sub]
  rw [addRight, smulRight, smulRight, second, diagonal, jZero, neg_zero, smul_zero,
    smul_zero, add_zero]

private theorem bracketParts (V : Type) [AddCommGroup V] [Module ℝ V]
    (br : V → V → V) (J : V → V) (_ : IsLieBracket br) (hj : IsAlmostComplex J)
    (x y : V) :
    (complexBracketParts br J x y).1 + J (complexBracketParts br J x y).2 =
      -nijenhuis br J x y := by
  simp only [complexBracketParts, nijenhuis, hj.1.1]
  abel

private theorem differentialAndConjugation (V : Type) [AddCommGroup V] [Module ℝ V]
    (J : V → V) (hj : IsAlmostComplex J) :
    (∀ u v : V, diffNijenhuis J (fun _ _ => 0) u v = 0) ∧
    (∀ (A Ainv : V → V), IsLinearEndo A → IsLinearEndo Ainv →
      (∀ v, A (Ainv v) = v) → (∀ v, Ainv (A v) = v) →
      IsAlmostComplex (fun v => A (J (Ainv v)))) := by
  have jZero : J 0 = 0 := (linearEndo J hj.1).map_zero
  refine ⟨fun u v => by simp [diffNijenhuis, jZero], ?_⟩
  intro A Ainv ha hai hright hleft
  have aNeg (v : V) : A (-v) = -A v := (linearEndo A ha).map_neg v
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x y
    simp only [hai.1, hj.1.1, ha.1]
  · intro c x
    simp only [hai.2, hj.1.2, ha.2]
  · intro v
    simp only [hleft, hj.2, aNeg, hright]

private theorem schauderBound (r : ℝ) (hr : 0 ≤ r) (hr₁ : r < 1) (N : ℕ) :
    schauderPartialSum r N ≤ 1 / (1 - r) := by
  apply (le_div_iff₀ (sub_pos.mpr hr₁)).2
  rw [schauderPartialSum, geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hr _)

private theorem schauderUnbounded (M : ℝ) : ∃ N : ℕ, M < schauderPartialSum 1 N := by
  obtain ⟨N, hN⟩ := exists_nat_gt M
  exact ⟨N, by simpa [schauderPartialSum] using hN⟩

private theorem symmetrizedDotIdentities (n : ℕ) (J : (Fin n → ℝ) → (Fin n → ℝ))
    (hj : IsAlmostComplex J) :
    (∀ u v : Fin n → ℝ, symmetrizedDot n J (J u) (J v) = symmetrizedDot n J u v) ∧
    (∀ u : Fin n → ℝ, symmetrizedDot n J u (J u) = 0) := by
  constructor
  · intro u v
    simp only [symmetrizedDot, hj.2, euclDot, Pi.neg_apply, neg_mul_neg]
    exact add_comm _ _
  · intro u
    simp only [symmetrizedDot, hj.2, euclDot, Pi.neg_apply, mul_comm (J u _), neg_mul,
      Finset.sum_neg_distrib, add_neg_cancel]

end OMA.Aux_mo_457905

theorem OMA.solution : type_of% @OMA.S_mo_457905.main := by
  open OMA.Aux_mo_457905 in
  exact ⟨⟨almostComplexAlgebra, oddImpossible⟩, nijenhuisIdentities,
    ⟨bracketParts, differentialAndConjugation⟩,
    ⟨schauderBound, schauderUnbounded, symmetrizedDotIdentities⟩⟩
