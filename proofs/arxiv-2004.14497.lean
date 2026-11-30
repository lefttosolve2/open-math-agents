import OMAStatements.S_arxiv_2004_14497

-- Kennedy, Proposition 2, arXiv:2004.14497. Statement by @unbowedgod.
-- Lean proof for @my-other-github-account; Apache-2.0.
open OMA.S_arxiv_2004_14497 Filter MeasureTheory
open scoped BigOperators

private lemma norm_nn {n} (w u : Fin n → ℝ) (p : ℝ) : 0 ≤ weightedNorm w u p := by
  unfold weightedNorm weightMass
  positivity

private lemma pointwise {n} (w u v : Fin n → ℝ) {p q : ℝ} (h : p.HolderConjugate q) :
    |∑ i, w i * (u i * v i)| ≤ weightMass w * weightedNorm w u p * weightedNorm w v q := by
  let M := weightMass w
  have hm : 0 ≤ M := Finset.sum_nonneg (fun i _ => abs_nonneg (w i))
  have hi (i) : |w i| ≤ M := Finset.single_le_sum (f := fun j => |w j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  by_cases hz : M = 0
  · have hw (i) : w i = 0 := abs_eq_zero.mp (le_antisymm (hz ▸ hi i) (abs_nonneg _))
    simp [hw, weightMass]
  let a := fun i => |w i| / M
  have ha (i) : 0 ≤ a i := div_nonneg (abs_nonneg _) hm
  have fac (i) : a i ^ p⁻¹ * a i ^ q⁻¹ = a i := by
    by_cases hz' : a i = 0
    · simp [hz', Real.zero_rpow (inv_ne_zero h.pos.ne'), Real.zero_rpow (inv_ne_zero h.symm.pos.ne')]
    rw [← Real.rpow_add (lt_of_le_of_ne (ha i) (Ne.symm hz')), h.inv_add_inv_eq_one, Real.rpow_one]
  have pow_id (t : ℝ) (ht : 0 < t) (b : Fin n → ℝ) (i) :
      (a i ^ t⁻¹ * |b i|) ^ t = a i * |b i| ^ t := by
    rw [Real.mul_rpow (Real.rpow_nonneg (ha i) _) (abs_nonneg _), ← Real.rpow_mul (ha i), inv_mul_cancel₀ ht.ne', Real.rpow_one]
  have H := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
      (f := fun i => a i ^ p⁻¹ * |u i|) (g := fun i => a i ^ q⁻¹ * |v i|) h
      (fun i _ => mul_nonneg (Real.rpow_nonneg (ha i) _) (abs_nonneg _))
      (fun i _ => mul_nonneg (Real.rpow_nonneg (ha i) _) (abs_nonneg _))
  simp only [pow_id p h.pos u, pow_id q h.symm.pos v] at H
  calc
    _ ≤ ∑ i, |w i * (u i * v i)| := Finset.abs_sum_le_sum_abs _ _
    _ = M * ∑ i, (a i ^ p⁻¹ * |u i|) * (a i ^ q⁻¹ * |v i|) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
      simp only [abs_mul]; calc
        _ = M * a i * (|u i| * |v i|) := by dsimp [a]; field_simp
        _ = _ := by conv_lhs => rw [← fac i]
                    ring
    _ ≤ _ := by simpa only [mul_assoc, weightedNorm, a, M] using mul_le_mul_of_nonneg_left H hm

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_14497.main := by
  intro Ω _ μ _ c w u v p q hpq hm ε hε
  obtain ⟨C, hC, h⟩ := hm ε hε
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with n hn
  apply le_trans (measure_mono ?_) hn
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  contrapose! hω
  change |weightMass (w n ω)| ≤ C * |c n| at hω
  change |∑ i, w n ω i * (u n ω i * v n ω i)| ≤ _
  have hu := norm_nn (w n ω) (u n ω) p
  have hv := norm_nn (w n ω) (v n ω) q
  calc
    _ ≤ _ := pointwise (w n ω) (u n ω) (v n ω) hpq
    _ ≤ C * |c n| * _ * _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hω) hu) hv
    _ = _ := by simp [abs_mul, abs_of_nonneg hu, abs_of_nonneg hv, mul_assoc]
