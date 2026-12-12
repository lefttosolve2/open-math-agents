import OMAStatements.S_mo_181695
import Mathlib
-- Credit: @pankajarm

theorem OMA.S_mo_181695.bound_aux {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι]
    (R S : E →L[ℝ] E) (hs : R.toLinearMap.IsSymmetric) (b : OrthonormalBasis ι ℝ E)
    (eig : ι → ℝ)
    (he : ∀ i, R (b i) = eig i • b i) (v : E) (μ δ : ℝ) (hv : ‖v‖ = 1) (hS : S v = μ • v)
    (t : Finset ι) (hd : 0 < δ) (hg : ∀ i ∈ t, δ ≤ |eig i - μ|) :
    Real.sqrt (∑ i ∈ t, (inner ℝ (b i) v) ^ 2) ≤ ‖R - S‖ / δ := by
  set w : E := (R - S) v with hw
  have hwn : ‖w‖ ≤ ‖R - S‖ := by
    have := (R - S).le_opNorm v
    rw [hv, mul_one] at this
    exact this
  have hcoord : ∀ i, inner ℝ (b i) w = (eig i - μ) * inner ℝ (b i) v := by
    intro i
    have h1 : inner ℝ (b i) (R v) = inner ℝ (R (b i)) v := (hs (b i) v).symm
    rw [hw, ContinuousLinearMap.sub_apply, inner_sub_right, hS, h1, he, inner_smul_left,
      inner_smul_right]
    simp
    ring
  have hpars : ∑ i, (inner ℝ (b i) w) ^ 2 = ‖w‖ ^ 2 := by
    have := b.sum_inner_mul_inner w w
    rw [real_inner_self_eq_norm_sq] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm w (b i)]; ring
  have hsub : ∑ i ∈ t, (inner ℝ (b i) w) ^ 2 ≤ ∑ i, (inner ℝ (b i) w) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ t)
      (fun i _ _ => sq_nonneg _)
  have hlow : δ ^ 2 * ∑ i ∈ t, (inner ℝ (b i) v) ^ 2 ≤ ∑ i ∈ t, (inner ℝ (b i) w) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [hcoord i, mul_pow]
    have h1 := hg i hi
    have h2 : δ ^ 2 ≤ (eig i - μ) ^ 2 := by
      rw [← sq_abs (eig i - μ)]
      exact pow_le_pow_left₀ hd.le h1 2
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have hn0 : 0 ≤ ‖w‖ := norm_nonneg _
  have htot : δ ^ 2 * ∑ i ∈ t, (inner ℝ (b i) v) ^ 2 ≤ ‖R - S‖ ^ 2 := by
    have : ‖w‖ ^ 2 ≤ ‖R - S‖ ^ 2 := pow_le_pow_left₀ hn0 hwn 2
    linarith
  rw [Real.sqrt_le_iff]
  refine ⟨div_nonneg (norm_nonneg _) hd.le, ?_⟩
  rw [div_pow, le_div_iff₀ (by positivity)]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_181695.main := by
  intro E ι _ _ _ R S hs b eig he v μ δ hv hS t hd hg
  exact OMA.S_mo_181695.bound_aux R S hs b eig he v μ δ hv hS t hd hg
