import OMAStatements.S_mo_347351

-- Reduction mo-347351.R1 of Minimizing energy on $\mathbb{S}^2$ for absolutely monotonic type potentials
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_347351_R1

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace
open OMA.S_mo_347351 (Sphere energy)

/-- The contact and second-variation conditions for continuous symmetric kernels.
See Park, arXiv:2609.32973, Lemma 2.1. -/
def H1 : Prop :=
  ∀ (K : Sphere → Sphere → ℝ), Continuous (Function.uncurry K) →
    (∀ x y, K x y = K y x) →
    ∀ (μ : Measure Sphere), IsProbabilityMeasure μ →
      (∀ ν : Measure Sphere, IsProbabilityMeasure ν →
        (∫ x, (∫ y, K x y ∂μ) ∂μ) ≤ ∫ x, (∫ y, K x y ∂ν) ∂ν) →
      ∀ (E : ℝ), E = (∫ x, (∫ y, K x y ∂μ) ∂μ) →
        (∀ x, E ≤ ∫ y, K x y ∂μ) ∧
        (∀ x ∈ μ.support, (∫ y, K x y ∂μ) = E) ∧
        (∀ (n : ℕ) (x : Fin n → Sphere) (c : Fin n → ℝ),
          (∀ i, x i ∈ μ.support) →
          E * (∑ i, c i) ^ 2 ≤ ∑ i, ∑ j, c i * c j * K (x i) (x j))

/-- For a potential of positive derivative order, the contact property and
the finite quadratic tests on the centered kernel force finite support. -/
def H2 : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (f : ℝ → ℝ), ContinuousOn f (Icc (-1) 1) →
    (∀ k ≤ m, DifferentiableOn ℝ (iteratedDeriv k f) (Ioo (-1) 1)) →
    (∀ k ≤ m, ∀ t ∈ Ioo (-1) 1, 0 ≤ iteratedDeriv k f t) →
    (∀ t ∈ Ioo (-1) 1, iteratedDeriv (m + 1) f t < 0) →
    ∀ (μ : Measure Sphere), IsProbabilityMeasure μ → ∀ E : ℝ,
      (∀ x : Sphere, E ≤ ∫ y : Sphere, f (inner ℝ x.val y.val) ∂μ) →
      (∀ x ∈ μ.support, (∫ y : Sphere, f (inner ℝ x.val y.val) ∂μ) = E) →
      (∀ (n : ℕ) (x : Fin n → Sphere) (c : Fin n → ℝ),
        (∀ i, x i ∈ μ.support) →
        E * (∑ i, c i) ^ 2 ≤ ∑ i, ∑ j, c i * c j * f (inner ℝ (x i).val (x j).val)) →
      μ.support.Finite

private theorem inner_mem (x y : Sphere) : inner ℝ x.val y.val ∈ Icc (-1 : ℝ) 1 := by
  have h : |inner ℝ x.val y.val| ≤ 1 := by
    simpa using abs_real_inner_le_norm x.val y.val
  exact abs_le.mp h

private theorem inner_lt_one {x y : Sphere} (hne : x ≠ y) : inner ℝ x.val y.val < 1 := by
  have hsub : x.val - y.val ≠ 0 :=
    sub_ne_zero.mpr (fun hv => hne (Subtype.ext hv))
  have hs : 0 < ‖x.val - y.val‖ ^ 2 := pow_pos (norm_pos_iff.mpr hsub) 2
  rw [norm_sub_sq_real, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y] at hs
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_mo_347351.main := by
  intro variational finite_of_stationary m f hc hd hn hneg μ hμ hmin
  let K : Sphere → Sphere → ℝ := fun x y => f (inner ℝ x.val y.val)
  have hinner : Continuous (fun p : Sphere × Sphere => inner ℝ p.1.val p.2.val) :=
    (continuous_subtype_val.comp continuous_fst).inner
      (continuous_subtype_val.comp continuous_snd)
  have hK : Continuous (Function.uncurry K) :=
    hc.comp_continuous hinner (fun p => inner_mem p.1 p.2)
  have hsym : ∀ x y, K x y = K y x := fun x y => congrArg f (real_inner_comm _ _)
  obtain ⟨hge, hcontact, hquad⟩ := variational K hK hsym μ hμ hmin (energy f μ) rfl
  have hfin : μ.support.Finite := by
    by_cases hm : m = 0
    · subst m
      have hanti : StrictAntiOn f (Icc (-1 : ℝ) 1) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc (-1) 1) hc
        intro t ht
        rw [interior_Icc] at ht
        simpa [iteratedDeriv_one] using hneg t ht
      apply Set.Subsingleton.finite
      intro x hx y hy
      by_contra hne
      have hxy : f 1 < f (inner ℝ x.val y.val) :=
        hanti (inner_mem x y) (by norm_num) (inner_lt_one hne)
      have hcomm : inner ℝ y.val x.val = inner ℝ x.val y.val :=
        real_inner_comm x.val y.val
      have ht := hquad 2 ![x, y] ![1, -1] (fun i => by fin_cases i <;> assumption)
      simp [Fin.sum_univ_two, K, hcomm] at ht
      linarith
    · exact finite_of_stationary m (Nat.pos_of_ne_zero hm) f hc hd hn hneg
        μ hμ (energy f μ) hge hcontact hquad
  classical
  refine ⟨hfin.toFinset, ?_⟩
  simp [Measure.measure_compl_support]

end OMA.R_mo_347351_R1
