import OMAStatements.S_mo_430060
import Mathlib

-- Problem: mo-430060
-- Upstream: https://mathoverflow.net/questions/430060
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_430060

open OMA.S_mo_430060
open Filter Finset
open scoped Topology

private theorem factor_ne_zero {t : ℝ} (ht : t ≠ 0) : 1 - Real.exp (-t) ≠ 0 := by
  intro h
  have he : Real.exp (-t) = 1 := (sub_eq_zero.mp h).symm
  exact ht (neg_eq_zero.mp (Real.exp_injective (he.trans Real.exp_zero.symm)))

private theorem todd_div {t : ℝ} (ht : t ≠ 0) :
    toddFunc t / t = (1 - Real.exp (-t))⁻¹ := by
  unfold toddFunc
  field_simp [ht, factor_ne_zero ht]

private theorem todd_difference (t : ℝ) (ht : t ≠ 0) :
    toddFunc t - toddFunc (-t) = t := by
  have h : Real.exp t ≠ 1 := fun h => ht (Real.exp_injective (h.trans Real.exp_zero.symm))
  have he := Real.exp_ne_zero t
  unfold toddFunc
  rw [neg_neg, Real.exp_neg]
  field_simp [he, sub_ne_zero.mpr h, sub_ne_zero.mpr h.symm]
  ring

private theorem eventually_nonzero : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), t ≠ 0 :=
  eventually_nhdsWithin_of_forall (fun _ ht => ht)

private theorem todd_limits :
    Tendsto toddFunc (𝓝[≠] (0 : ℝ)) (𝓝 1) ∧
      Tendsto (fun t : ℝ => (toddFunc t - 1) / t) (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 2)) := by
  let r : ℝ → ℝ := fun t => (Real.exp (-t) - (1 - t + t ^ 2 / 2)) / t ^ 2
  let q : ℝ → ℝ := fun t => (1 - Real.exp (-t)) / t
  have hTaylor := (Real.exp_sub_sum_range_succ_isLittleO_pow 2).tendsto_div_nhds_zero
  have hNeg : Tendsto (fun t : ℝ => -t) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).neg
  have hr₀ : Tendsto r (𝓝 (0 : ℝ)) (𝓝 0) := by
    refine (hTaylor.comp hNeg).congr' (Eventually.of_forall fun t => ?_)
    dsimp [r, Function.comp_def]
    norm_num [Finset.sum_range_succ, Nat.factorial, neg_sq]
    ring
  have hr := hr₀.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hr' : Tendsto (fun t => r t + 1 / 2) (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 2)) := by
    simpa only [zero_add] using hr.add (tendsto_const_nhds (x := (1 / 2 : ℝ)))
  have hq : Tendsto q (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (ht.mul hr')
    simp only [zero_mul, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_nonzero] with t hn
    dsimp [r, q]
    field_simp [hn]
    ring
  constructor
  · have h := (tendsto_const_nhds (x := (1 : ℝ))).div hq one_ne_zero
    simp only [div_one] at h
    exact h.congr' (Eventually.of_forall fun t => by simp [q, toddFunc, div_eq_mul_inv])
  · have h := hr'.div hq one_ne_zero
    simp only [div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_nonzero] with t hn
    dsimp [r, q, toddFunc]
    field_simp [hn, factor_ne_zero hn]
    ring

private noncomputable def weylMatrix {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => Real.exp (weylRho n j * x i))

private theorem det_expansion {n : ℕ} (x : Fin n → ℝ) :
    (weylMatrix x).det =
      ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * Real.exp (∑ i : Fin n, weylRho n i * x (σ i)) := by
  simp only [Matrix.det_apply', weylMatrix, Matrix.of_apply, Real.exp_sum]

private theorem det_factorization {n : ℕ} (x : Fin n → ℝ) :
    (weylMatrix x).det = Real.exp (∑ i : Fin n, weylRho n i * x i) * weylDenom x := by
  let v : Fin n → ℝ := fun i => Real.exp (-x i)
  let d : Fin n → ℝ := fun i => Real.exp ((↑(n - 1) : ℝ) * x i)
  have hm : weylMatrix x = Matrix.of (fun i j => d i * Matrix.vandermonde v i j) := by
    ext i j
    simp only [weylMatrix, Matrix.of_apply, Matrix.vandermonde_apply, d, v,
      ← Real.exp_nat_mul, ← Real.exp_add, weylRho]
    have hj : (j : ℕ) ≤ n - 1 := by omega
    rw [Nat.cast_sub hj]
    congr 1
    ring
  rw [hm, Matrix.det_mul_column, Matrix.det_vandermonde]
  have hv (i j : Fin n) : v j - v i = v j * (1 - Real.exp (-(x i - x j))) := by
    dsimp [v]
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2
    ring
  simp_rw [hv, Finset.prod_mul_distrib]
  have hprod : (∏ i : Fin n, ∏ j ∈ Ioi i, v j) =
      ∏ j : Fin n, v j ^ (j : ℕ) := by
    rw [Finset.prod_comm' (s' := Iio) (t' := univ) (by simp)]
    simp [Fin.card_Iio]
  rw [hprod, ← mul_assoc, ← Finset.prod_mul_distrib, Real.exp_sum]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [d, v, ← Real.exp_nat_mul, ← Real.exp_add, weylRho]
  have hi : (i : ℕ) ≤ n - 1 := by omega
  rw [Nat.cast_sub hi]
  congr 1
  ring

private theorem denom_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) :
    weylDenom x ≠ 0 := by
  unfold weylDenom
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  exact factor_ne_zero (sub_ne_zero.mpr (fun h => (ne_of_lt (mem_Ioi.mp hj)) (hx h)))

private theorem localization {n : ℕ} (μ x : Fin n → ℝ) (hx : Function.Injective x)
    (σ : Equiv.Perm (Fin n)) :
    toddLocalizationTerm μ x σ =
      (Equiv.Perm.sign σ : ℝ) * Real.exp (∑ i : Fin n, (μ i + weylRho n i) * x (σ i)) /
        (Real.exp (∑ i : Fin n, weylRho n i * x i) * weylDenom x) := by
  let y : Fin n → ℝ := x ∘ σ
  have hy : Function.Injective y := hx.comp σ.injective
  have hd : (weylMatrix x).det = (Equiv.Perm.sign σ : ℝ) * (weylMatrix y).det := by
    have hm : (weylMatrix y).submatrix (⇑σ⁻¹) id = weylMatrix x := by
      ext i j
      simp [weylMatrix, y]
    rw [← hm, Matrix.det_permute, Equiv.Perm.sign_inv]
  rw [det_factorization x, det_factorization y] at hd
  have hp : (∏ i : Fin n, ∏ j ∈ Ioi i,
      toddFunc (y i - y j) / (y i - y j)) = (weylDenom y)⁻¹ := by
    unfold weylDenom
    simp only [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => todd_div ?_
    exact sub_ne_zero.mpr (fun h => (ne_of_lt (mem_Ioi.mp hj)) (hy h))
  unfold toddLocalizationTerm
  change Real.exp (∑ i : Fin n, μ i * y i) *
    (∏ i : Fin n, ∏ j ∈ Ioi i, toddFunc (y i - y j) / (y i - y j)) =
      (Equiv.Perm.sign σ : ℝ) * Real.exp (∑ i : Fin n, (μ i + weylRho n i) * y i) / _
  rw [hp]
  apply (eq_div_iff (mul_ne_zero (Real.exp_ne_zero _) (denom_ne_zero hx))).mpr
  rw [hd]
  simp only [add_mul, Finset.sum_add_distrib, Real.exp_add]
  field_simp [denom_ne_zero hy]

private theorem localization_sum {n : ℕ} (μ x : Fin n → ℝ) (hx : Function.Injective x) :
    (∑ σ : Equiv.Perm (Fin n), toddLocalizationTerm μ x σ) = weylCharSum μ x := by
  simp_rw [localization μ x hx, ← Finset.sum_div, weylCharSum]

private theorem genus {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) :
    (∑ σ : Equiv.Perm (Fin n), toddLocalizationTerm (fun _ => 0) x σ) = 1 := by
  rw [localization_sum _ x hx]
  unfold weylCharSum
  simp only [zero_add]
  rw [← det_expansion, det_factorization, div_self (mul_ne_zero (Real.exp_ne_zero _) (denom_ne_zero hx))]

private theorem sl2_character (m : ℕ) (a b : ℝ) (hab : a ≠ b) :
    Real.exp ((m : ℝ) * a) * (toddFunc (a - b) / (a - b)) +
        Real.exp ((m : ℝ) * b) * (toddFunc (b - a) / (b - a)) =
      ∑ k ∈ Finset.range (m + 1), Real.exp ((k : ℝ) * a + ((m - k : ℕ) : ℝ) * b) := by
  have hExp : Real.exp a ≠ Real.exp b := fun h => hab (Real.exp_injective h)
  rw [todd_div (sub_ne_zero.mpr hab), todd_div (sub_ne_zero.mpr hab.symm)]
  simp only [neg_sub, Real.exp_sub, Real.exp_add, Real.exp_nat_mul]
  have hg := geom₂_sum hExp (m + 1)
  simp only [Nat.add_sub_cancel] at hg
  rw [hg, pow_succ, pow_succ]
  field_simp [Real.exp_ne_zero a, Real.exp_ne_zero b, sub_ne_zero.mpr hExp,
    sub_ne_zero.mpr hExp.symm]
  ring

private theorem sl2_dimension_limit (m : ℕ) :
    Tendsto (fun t : ℝ => Real.exp ((m : ℝ) * t) * (toddFunc t / t) + toddFunc (-t) / (-t))
      (𝓝[≠] (0 : ℝ)) (𝓝 ((m : ℝ) + 1)) := by
  let f : ℝ → ℝ := fun t => ∑ k ∈ Finset.range (m + 1), Real.exp ((k : ℝ) * t)
  have hc : Continuous f := by
    unfold f
    fun_prop
  have hf : f 0 = (m : ℝ) + 1 := by simp [f]
  rw [← hf]
  refine ((hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_nonzero] with t ht
  simpa [f] using (sl2_character m t 0 ht).symm

end OMA.Aux_mo_430060

theorem OMA.solution : type_of% @OMA.S_mo_430060.main := by
  open OMA.Aux_mo_430060 in
  exact ⟨⟨todd_difference, todd_limits⟩,
    fun _ μ x hx => ⟨localization μ x hx, localization_sum μ x hx⟩,
    fun _ x => (det_expansion x).symm.trans (det_factorization x),
    fun _ x hx => genus x hx,
    fun m => ⟨sl2_character m, sl2_dimension_limit m⟩⟩
