import OMAStatements.S_mo_181695

open OMA.S_mo_181695

theorem OMA.solution : type_of% @OMA.S_mo_181695.main := by
  intro E ι _ _ _ R S hs b eig he v μ δ hv hS t hd hg
  set w : E := (R - S) v with hw
  have hcoord : ∀ i, inner ℝ (b i) w = (eig i - μ) * inner ℝ (b i) v := by
    intro i
    have h1 : inner ℝ (b i) (R v) = inner ℝ (R (b i)) v := (hs.apply_clm (b i) v).symm
    rw [hw, sub_apply, inner_sub_right, h1, he i, hS,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have hwle : ‖w‖ ≤ ‖R - S‖ := by
    have := (R - S).le_opNorm v
    rw [hv, mul_one] at this
    exact this
  have hbessel : ∑ i ∈ t, ‖inner ℝ (b i) w‖ ^ 2 ≤ ‖w‖ ^ 2 :=
    Orthonormal.sum_inner_products_le w b.orthonormal
  have hkey : (∑ i ∈ t, (inner ℝ (b i) v) ^ 2) * δ ^ 2 ≤ ‖R - S‖ ^ 2 := by
    calc (∑ i ∈ t, (inner ℝ (b i) v) ^ 2) * δ ^ 2
        = ∑ i ∈ t, δ ^ 2 * (inner ℝ (b i) v) ^ 2 := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun i _ => by ring)
      _ ≤ ∑ i ∈ t, ‖inner ℝ (b i) w‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro i hi
          rw [Real.norm_eq_abs, sq_abs, hcoord i, mul_pow]
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          have := hg i hi
          rw [← sq_abs (eig i - μ)]
          exact pow_le_pow_left₀ hd.le this 2
      _ ≤ ‖w‖ ^ 2 := hbessel
      _ ≤ ‖R - S‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwle 2
  rw [le_div_iff₀ hd]
  have hX : 0 ≤ ∑ i ∈ t, (inner ℝ (b i) v) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  rw [← Real.sqrt_sq hd.le, ← Real.sqrt_mul hX, ← Real.sqrt_sq (norm_nonneg (R - S))]
  exact Real.sqrt_le_sqrt hkey
