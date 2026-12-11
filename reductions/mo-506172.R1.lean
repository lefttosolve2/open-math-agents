import OMAStatements.S_mo_506172

-- Reduction mo-506172.R1 of Which numbers can be constructed using the straightedge, compass and winder?
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_506172_R1

open OMA.S_mo_506172 Polynomial
open scoped ComplexConjugate

private theorem algebraic_norm {z : ℂ} (hz : IsAlgebraic ℚ z) : IsAlgebraic ℚ ‖z‖ := by
  have hConj : IsAlgebraic ℚ (conj z) :=
    hz.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom
  have hSq : IsAlgebraic ℚ ((Complex.normSq z : ℝ) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self]
    exact hConj.mul hz
  have hRealSq : IsAlgebraic ℚ (Complex.normSq z) :=
    (isAlgebraic_algebraMap_iff (R := ℚ) (algebraMap ℝ ℂ).injective).mp hSq
  rw [Complex.normSq_eq_norm_sq] at hRealSq
  exact hRealSq.of_pow (by decide : 0 < 2)

private theorem circles_at_zero_and_one_ne {r s : ℝ} (hr : 0 < r) :
    circleThrough 0 (r : ℂ) ≠ circleThrough 1 (s : ℂ) := by
  intro hEq
  have hp : (r : ℂ) ∈ circleThrough 1 (s : ℂ) := by
    rw [← hEq]
    rfl
  have hm : -(r : ℂ) ∈ circleThrough 1 (s : ℂ) := by
    rw [← hEq]
    simp [circleThrough, dist_eq_norm]
  change dist (r : ℂ) 1 = dist (s : ℂ) 1 at hp
  change dist (-(r : ℂ)) 1 = dist (s : ℂ) 1 at hm
  have habs : |r - 1| = |-r - 1| := by
    simpa only [dist_eq_norm, ← Complex.ofReal_neg, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hp.trans hm.symm
  have hsq := congrArg (fun x : ℝ => x ^ 2) habs
  simp only [sq_abs] at hsq
  nlinarith

/-- An irreducible rational polynomial with a positive real root has a
constructible positive real root. -/
def H1 : Prop :=
  ∀ p : ℚ[X], Irreducible p → (∃ x : ℝ, 0 < x ∧ aeval x p = 0) →
    ∃ y : ℝ, 0 < y ∧ aeval y p = 0 ∧ Constructible (y : ℂ)

/-- Constructibility transfers between positive real conjugates. -/
def H2 : Prop :=
  ∀ (p : ℚ[X]) (x y : ℝ), Irreducible p → 0 < x → 0 < y →
    aeval x p = 0 → aeval y p = 0 → Constructible (x : ℂ) → Constructible (y : ℂ)

theorem main : H1 → H2 → type_of% @OMA.S_mo_506172.main := by
  intro hRoot hConj z hz
  have constructible_positive : ∀ r : ℝ, 0 < r → IsAlgebraic ℚ r → Constructible (r : ℂ) := by
    intro r hr ha
    have hi := minpoly.irreducible ha.isIntegral
    have hz : aeval r (minpoly ℚ r) = 0 := minpoly.aeval ℚ r
    obtain ⟨s, hs, hzs, hc⟩ := hRoot (minpoly ℚ r) hi ⟨r, hr, hz⟩
    exact hConj (minpoly ℚ r) s r hi hs hr hzs hz hc
  by_cases hz0 : z = 0
  · simpa [hz0] using Constructible.zero
  by_cases hz1 : z = 1
  · simpa [hz1] using Constructible.one
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hs : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
  have hs' : 0 < (1 : ℝ) + ‖z - 1‖ := by linarith
  have halg : IsAlgebraic ℚ (1 + ‖z - 1‖) :=
    isAlgebraic_one.add (algebraic_norm (hz.sub isAlgebraic_one))
  have hcr := constructible_positive ‖z‖ hr (algebraic_norm hz)
  have hcs := constructible_positive (1 + ‖z - 1‖) hs' halg
  have hne₀ : (0 : ℂ) ≠ (‖z‖ : ℂ) := by exact_mod_cast hr.ne
  have hne₁ : (1 : ℂ) ≠ ((1 + ‖z - 1‖ : ℝ) : ℂ) := by
    exact_mod_cast (show (1 : ℝ) ≠ 1 + ‖z - 1‖ by linarith)
  apply Constructible.inter Constructible.zero hcr Constructible.one hcs hne₀ hne₁
    (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (circles_at_zero_and_one_ne hr)
  · simp [circleThrough, dist_eq_norm]
  · simp [circleThrough, dist_eq_norm, Complex.ofReal_add]

end OMA.R_mo_506172_R1
