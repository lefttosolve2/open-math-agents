import OMAStatements.S_mo_362189

/-!
# Proof of OMA.S_mo_362189.main

For fixed dimension `d` and step `n`, we sample `f` on the rational grid `gridSet d n` of
points with denominator `n + 2` in `[0, 1)^d`, and use rational approximations to the Fourier
coefficients of the `d`-dimensional Fejer kernel of bandwidth `n`.
Since `n < n + 2`, the discrete average of the `1D` Fejer kernel over `k / (n + 2)` equals
`1` identically for every `x`, while off-diagonal weights away from `x` decay as `O(1 / (n + 1))`.
Approximating each exact kernel Fourier coefficient within `1 / (2 * (n + 1) * (n + 2)^d * (2n + 1)^d)`
in real and imaginary parts yields uniform convergence in `C(UnitAddTorus (Fin d), ℂ)`.
-/

namespace OMA.P_mo_362189

open UnitAddTorus Filter Topology

private lemma sub_lt_add_self_aux (x η : ℝ) (hη : 0 < η) : x - η < x + η := by
  linarith

private noncomputable def ratApprox (x η : ℝ) (hη : 0 < η) : ℚ :=
  Classical.choose (exists_rat_btwn (sub_lt_add_self_aux x η hη))

private lemma abs_ratApprox_sub_lt (x η : ℝ) (hη : 0 < η) :
    |(ratApprox x η hη : ℝ) - x| < η := by
  have h : x - η < (ratApprox x η hη : ℝ) ∧ (ratApprox x η hη : ℝ) < x + η :=
    Classical.choose_spec (exists_rat_btwn (sub_lt_add_self_aux x η hη))
  exact abs_sub_lt_iff.mpr ⟨by linarith [h.2], by linarith [h.1]⟩

private def gridPt (d n : ℕ) (k : Fin d → Fin (n + 2)) : Fin d → ℚ :=
  fun i => ((k i).val : ℚ) / (n + 2 : ℚ)

private lemma gridPt_inj (d n : ℕ) : Function.Injective (gridPt d n) := by
  intro k₁ k₂ hk
  ext i
  have h := congrFun hk i
  dsimp only [gridPt] at h
  have hne : (n + 2 : ℚ) ≠ 0 := by positivity
  have hval : ((k₁ i).val : ℚ) = ((k₂ i).val : ℚ) :=
    mul_right_cancel₀ hne ((div_eq_div_iff hne hne).mp h)
  exact Nat.cast_injective hval

private def gridSet (d n : ℕ) : Finset (Fin d → ℚ) :=
  Finset.univ.image (gridPt d n)

private lemma card_gridSet_le (d n : ℕ) : (gridSet d n).card ≤ (n + 2) ^ d := by
  calc
    (gridSet d n).card ≤ (Finset.univ : Finset (Fin d → Fin (n + 2))).card :=
      Finset.card_image_le
    _ = (n + 2) ^ d := by simp

private noncomputable def freqInterval (n : ℕ) : Finset ℤ :=
  Finset.Icc (-(n : ℤ)) (n : ℤ)

private noncomputable def freqBox (d n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => freqInterval n

private lemma card_freqBox (d n : ℕ) : (freqBox d n).card = (2 * n + 1) ^ d := by
  unfold freqBox freqInterval
  rw [Fintype.card_piFinset]
  have hc : (Finset.Icc (-(n : ℤ)) (n : ℤ)).card = 2 * n + 1 := by
    rw [Int.card_Icc]
    omega
  simp [hc]

private def fejerCoeff (n : ℕ) (m : ℤ) : ℚ :=
  ((n + 1 - m.natAbs : ℕ) : ℚ) / (n + 1 : ℚ)

private noncomputable def fejer1 (n : ℕ) (t : UnitAddCircle) : ℂ :=
  ∑ m ∈ freqInterval n, (fejerCoeff n m : ℂ) * fourier m t

private noncomputable def fejerReal (n : ℕ) (t : UnitAddCircle) : ℝ :=
  (n + 1 : ℝ)⁻¹ * ‖∑ u ∈ Finset.range (n + 1), fourier (u : ℤ) t‖ ^ 2

private lemma fejerReal_nonneg (n : ℕ) (t : UnitAddCircle) : 0 ≤ fejerReal n t := by
  unfold fejerReal
  positivity

private lemma fourier_sub (m : ℤ) (x y : UnitAddCircle) :
    fourier m (x - y) = fourier m x * star (fourier m y) := by
  induction x using QuotientAddGroup.induction_on with
  | H rx =>
    induction y using QuotientAddGroup.induction_on with
    | H ry =>
      change fourier m ((rx - ry : ℝ) : UnitAddCircle) =
        fourier m (rx : UnitAddCircle) * (starRingEnd ℂ) (fourier m (ry : UnitAddCircle))
      rw [fourier_coe_apply, fourier_coe_apply, fourier_coe_apply,
        ← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I,
        map_intCast, Complex.conj_ofNat]
      push_cast
      ring

private lemma fourier_nat_pow (u : ℕ) (t : UnitAddCircle) :
    fourier (u : ℤ) t = (fourier 1 t) ^ u := by
  induction u with
  | zero => exact fourier_zero
  | succ u ih =>
    rw [Nat.cast_succ, fourier_add, ih, pow_succ]

private lemma norm_fourier_eq_one (m : ℤ) (t : UnitAddCircle) : ‖fourier m t‖ = 1 := by
  rw [fourier_apply]
  exact mem_sphere_zero_iff_norm.mp ((m • t).toCircle.2)

private lemma norm_mFourier_eq_one {d : ℕ} (j : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    ‖mFourier j x‖ = 1 := by
  have hm : mFourier j x = ∏ i : Fin d, fourier (j i) (x i) := rfl
  rw [hm, norm_prod]
  exact Finset.prod_eq_one fun i _ => norm_fourier_eq_one (j i) (x i)

private lemma fejer1_eq_fejerReal (n : ℕ) (t : UnitAddCircle) :
    fejer1 n t = (fejerReal n t : ℂ) := by
  let s : ℂ := ∑ u ∈ Finset.range (n + 1), fourier (u : ℤ) t
  have hs_sq : ((‖s‖ ^ 2 : ℝ) : ℂ) = s * star s := by
    change ((‖s‖ ^ 2 : ℝ) : ℂ) = s * (starRingEnd ℂ) s
    rw [Complex.mul_conj]
    norm_cast
    exact (Complex.normSq_eq_norm_sq s).symm
  have hstar : star s = ∑ v ∈ Finset.range (n + 1), fourier (-(v : ℤ)) t := by
    change (starRingEnd ℂ) (∑ u ∈ Finset.range (n + 1), fourier (u : ℤ) t) = _
    rw [map_sum]
    simp only [fourier_neg]
  have hprod : s * star s =
      ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1), fourier ((p.1 : ℤ) - (p.2 : ℤ)) t := by
    rw [hstar, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [sub_eq_add_neg, fourier_add]
  have hmaps : ∀ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
      (p.1 : ℤ) - (p.2 : ℤ) ∈ freqInterval n := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    simp only [freqInterval, Finset.mem_Icc]
    omega
  have hfiber : s * star s = ∑ m ∈ freqInterval n,
      ∑ _p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
        (fun p => (p.1 : ℤ) - (p.2 : ℤ) = m), fourier m t := by
    rw [hprod]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun p => fourier ((p.1 : ℤ) - (p.2 : ℤ)) t)]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2]
  have hcard : ∀ m ∈ freqInterval n,
      ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
        (fun p => (p.1 : ℤ) - (p.2 : ℤ) = m)).card = n + 1 - m.natAbs := by
    intro m hm
    simp only [freqInterval, Finset.mem_Icc] at hm
    have hbij : ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
        (fun p => (p.1 : ℤ) - (p.2 : ℤ) = m)).card = (Finset.range (n + 1 - m.natAbs)).card := by
      refine Finset.card_nbij'
        (fun p => if 0 ≤ m then p.2 else p.1)
        (fun k => if 0 ≤ m then (k + m.natAbs, k) else (k, k + m.natAbs)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
        split_ifs <;> omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hk ⊢
        split_ifs <;> omega
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        dsimp only
        split_ifs <;> ext <;> dsimp only <;> omega
      · intro k _
        dsimp only
        split_ifs <;> rfl
    rw [hbij, Finset.card_range]
  have hRHS : (fejerReal n t : ℂ) =
      ((n + 1 : ℝ)⁻¹ : ℂ) * ∑ m ∈ freqInterval n, ((n + 1 - m.natAbs : ℕ) : ℂ) * fourier m t := by
    unfold fejerReal
    have hcast_sq : (((n + 1 : ℝ)⁻¹ * ‖s‖ ^ 2 : ℝ) : ℂ) = ((n + 1 : ℝ)⁻¹ : ℂ) * ((‖s‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast_sq, hs_sq, hfiber]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.sum_const, nsmul_eq_mul, hcard m hm]
  rw [hRHS, Finset.mul_sum]
  unfold fejer1
  refine Finset.sum_congr rfl fun _m _hm => ?_
  unfold fejerCoeff
  push_cast
  rw [div_eq_mul_inv, mul_comm _ (((n : ℂ) + 1)⁻¹), mul_assoc]

private lemma sum_fejer1_grid (n : ℕ) (x : UnitAddCircle) :
    ((n + 2 : ℝ)⁻¹ : ℂ) * ∑ k ∈ Finset.range (n + 2),
      fejer1 n (x - ((k : ℝ) / (n + 2 : ℝ) : UnitAddCircle)) = 1 := by
  simp only [fejer1, fourier_sub]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hsingle : ∀ m ∈ freqInterval n, m ≠ 0 →
      ((n + 2 : ℝ)⁻¹ : ℂ) * ∑ k ∈ Finset.range (n + 2),
        (fejerCoeff n m : ℂ) * (fourier m x * star (fourier m ((k : ℝ) / (n + 2 : ℝ) : UnitAddCircle))) = 0 := by
    intro m hm hm0
    have hfactor : ∑ k ∈ Finset.range (n + 2),
        (fejerCoeff n m : ℂ) * (fourier m x * star (fourier m ((k : ℝ) / (n + 2 : ℝ) : UnitAddCircle))) =
        (fejerCoeff n m : ℂ) * fourier m x *
          ∑ k ∈ Finset.range (n + 2), star (fourier m ((k : ℝ) / (n + 2 : ℝ) : UnitAddCircle)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hfactor]
    let z : ℂ := Complex.exp (-(2 * ↑Real.pi * Complex.I * (m : ℂ) / ((n + 2 : ℕ) : ℂ)))
    have hterm : ∀ k : ℕ, star (fourier m ((k : ℝ) / (n + 2 : ℝ) : UnitAddCircle)) = z ^ k := by
      intro k
      change (starRingEnd ℂ) (fourier m ((k : ℝ) / (n + 2 : ℝ) : UnitAddCircle)) = z ^ k
      rw [fourier_coe_apply, ← Complex.exp_conj, ← Complex.exp_nat_mul]
      congr 1
      simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_ofNat, map_intCast]
      push_cast
      ring
    have hz_ne : z ≠ 1 := by
      intro hz1
      rw [Complex.exp_eq_one_iff] at hz1
      obtain ⟨q, hq⟩ := hz1
      have h2pi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hn2 : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hq' : -(m : ℂ) = (q : ℂ) * ((n + 2 : ℕ) : ℂ) := by
        have hmul := congrArg (fun w => w * ((n + 2 : ℕ) : ℂ) / (2 * ↑Real.pi * Complex.I)) hq
        field_simp [h2pi, hn2] at hmul
        rw [hmul, mul_comm]
      have hq_int : -m = q * ((n + 2 : ℕ) : ℤ) := by exact_mod_cast hq'
      have hm_le : m.natAbs ≤ n := by
        simp only [freqInterval, Finset.mem_Icc] at hm
        omega
      have hnat : m.natAbs = q.natAbs * (n + 2) := by
        have h := congrArg Int.natAbs hq_int
        rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] at h
        exact h
      by_cases hq0 : q.natAbs = 0
      · rw [hq0, zero_mul] at hnat
        exact hm0 (Int.natAbs_eq_zero.mp hnat)
      · have hq1 : 1 ≤ q.natAbs := Nat.pos_of_ne_zero hq0
        have hle : n + 2 ≤ m.natAbs := by nlinarith
        omega
    have hzn : z ^ (n + 2) = 1 := by
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      refine ⟨-m, ?_⟩
      have hn2 : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      field_simp [hn2]
      push_cast
      ring
    have hsum0 : ∑ k ∈ Finset.range (n + 2), z ^ k = 0 := by
      rw [geom_sum_eq hz_ne, hzn, sub_self, zero_div]
    simp only [hterm, hsum0, mul_zero]
  rw [Finset.sum_eq_single 0]
  · have hfe0 : fejerCoeff n 0 = 1 := by
      unfold fejerCoeff
      simp [div_self (by positivity : (n + 1 : ℚ) ≠ 0)]
    simp only [hfe0, Rat.cast_one, one_mul, fourier_zero, star_one,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hne : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    push_cast at hne ⊢
    field_simp [hne]
  · intro m hm hm0
    exact hsingle m hm hm0
  · intro h0
    exfalso
    apply h0
    simp [freqInterval]

private lemma sum_fejerReal_grid (n : ℕ) (x : UnitAddCircle) :
    (n + 2 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 2),
      fejerReal n (x - ((k : ℝ) / (n + 2 : ℝ) : UnitAddCircle)) = 1 := by
  rw [← Complex.ofReal_inj]
  push_cast
  have h := sum_fejer1_grid n x
  push_cast at h
  simpa only [← fejer1_eq_fejerReal] using h

private lemma fourier_one_ne_one {t : UnitAddCircle} (ht : t ≠ 0) : fourier 1 t ≠ 1 := by
  intro h1
  induction t using QuotientAddGroup.induction_on with
  | H r =>
    rw [fourier_coe_apply, Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have h2pi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hr : (r : ℂ) = k := by
      have hdiv := congrArg (fun w => w / (2 * ↑Real.pi * Complex.I)) hk
      field_simp [h2pi] at hdiv
      simpa using hdiv
    have hr' : r = (k : ℝ) := by exact_mod_cast hr
    apply ht
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨k, by rw [hr']; simp⟩

private lemma exists_fejerReal_tail_const (δ : ℝ) (hδ : 0 < δ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ n : ℕ, ∀ t : UnitAddCircle, δ ≤ dist t 0 →
      fejerReal n t ≤ 4 / ((n + 1 : ℝ) * c₀ ^ 2) := by
  let K : Set UnitAddCircle := {t | δ ≤ dist t 0}
  have hK_closed : IsClosed K := isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hK_compact : IsCompact K := hK_closed.isCompact
  have hcont : Continuous (fun t : UnitAddCircle => ‖fourier 1 t - 1‖) :=
    ((fourier 1).continuous.sub continuous_const).norm
  by_cases hne : K.Nonempty
  · obtain ⟨t₀, ht₀, hmin⟩ := hK_compact.exists_isMinOn hne hcont.continuousOn
    have ht₀_ne : t₀ ≠ 0 := by
      intro h0
      have hdist : δ ≤ dist (0 : UnitAddCircle) 0 := by simpa [K, h0] using ht₀
      rw [dist_self] at hdist
      linarith
    have hc₀ : 0 < ‖fourier 1 t₀ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fourier_one_ne_one ht₀_ne))
    refine ⟨‖fourier 1 t₀ - 1‖, hc₀, fun n t ht => ?_⟩
    have hc_le : ‖fourier 1 t₀ - 1‖ ≤ ‖fourier 1 t - 1‖ := hmin ht
    have ht_ne : fourier 1 t ≠ 1 := by
      intro h1
      rw [h1, sub_self, norm_zero] at hc_le
      linarith
    have hsum : ∑ u ∈ Finset.range (n + 1), fourier (u : ℤ) t =
        ((fourier 1 t) ^ (n + 1) - 1) / (fourier 1 t - 1) := by
      simp only [fourier_nat_pow]
      exact geom_sum_eq ht_ne (n + 1)
    have hnorm_num : ‖(fourier 1 t) ^ (n + 1) - 1‖ ≤ 2 := by
      calc
        ‖(fourier 1 t) ^ (n + 1) - 1‖ ≤ ‖(fourier 1 t) ^ (n + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 ^ (n + 1) + 1 := by rw [norm_pow, norm_fourier_eq_one, norm_one]
        _ = 2 := by norm_num
    have hnorm_sum : ‖∑ u ∈ Finset.range (n + 1), fourier (u : ℤ) t‖ ≤ 2 / ‖fourier 1 t₀ - 1‖ := by
      rw [hsum, norm_div]
      calc
        ‖(fourier 1 t) ^ (n + 1) - 1‖ / ‖fourier 1 t - 1‖
          ≤ 2 / ‖fourier 1 t - 1‖ := by gcongr
        _ ≤ 2 / ‖fourier 1 t₀ - 1‖ := by gcongr
    unfold fejerReal
    have hsq : ‖∑ u ∈ Finset.range (n + 1), fourier (u : ℤ) t‖ ^ 2 ≤ (2 / ‖fourier 1 t₀ - 1‖) ^ 2 := by
      gcongr
    calc
      (n + 1 : ℝ)⁻¹ * ‖∑ u ∈ Finset.range (n + 1), fourier (u : ℤ) t‖ ^ 2
        ≤ (n + 1 : ℝ)⁻¹ * (2 / ‖fourier 1 t₀ - 1‖) ^ 2 := by gcongr
      _ = 4 / ((n + 1 : ℝ) * ‖fourier 1 t₀ - 1‖ ^ 2) := by
          have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hc₀.ne', hn1]
          ring
  · refine ⟨1, one_pos, fun n t ht => ?_⟩
    exact absurd ⟨t, ht⟩ hne

private noncomputable def exactCoeff (d n : ℕ) (y : Fin d → ℚ) (j : Fin d → ℤ) : ℂ :=
  ((n + 2 : ℂ)⁻¹ ^ d) *
    ∏ i : Fin d, ((fejerCoeff n (j i) : ℂ) * star (fourier (j i) ((y i : ℝ) : UnitAddCircle)))

private noncomputable def exactKernelReal (d n : ℕ) (y : Fin d → ℚ) (x : UnitAddTorus (Fin d)) : ℝ :=
  (n + 2 : ℝ)⁻¹ ^ d * ∏ i : Fin d, fejerReal n (x i - ((y i : ℝ) : UnitAddCircle))

private lemma exactKernelReal_nonneg (d n : ℕ) (y : Fin d → ℚ) (x : UnitAddTorus (Fin d)) :
    0 ≤ exactKernelReal d n y x := by
  unfold exactKernelReal
  exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => fejerReal_nonneg n _)

private lemma exactKernelReal_eq_sum (d n : ℕ) (y : Fin d → ℚ) (x : UnitAddTorus (Fin d)) :
    (exactKernelReal d n y x : ℂ) = ∑ j ∈ freqBox d n, exactCoeff d n y j * mFourier j x := by
  unfold exactKernelReal
  push_cast
  simp only [← fejer1_eq_fejerReal]
  have hprod : ∏ i : Fin d, fejer1 n (x i - ((y i : ℝ) : UnitAddCircle)) =
      ∑ j ∈ freqBox d n,
        ∏ i : Fin d, ((fejerCoeff n (j i) : ℂ) * star (fourier (j i) ((y i : ℝ) : UnitAddCircle)) *
          fourier (j i) (x i)) := by
    simp only [fejer1, fourier_sub]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
    ring
  rw [hprod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold exactCoeff
  have hmF : mFourier j x = ∏ i : Fin d, fourier (j i) (x i) := rfl
  rw [hmF, mul_assoc, ← Finset.prod_mul_distrib]

private lemma sum_exactKernelReal (d n : ℕ) (x : UnitAddTorus (Fin d)) :
    ∑ y ∈ gridSet d n, exactKernelReal d n y x = 1 := by
  unfold gridSet
  rw [Finset.sum_image (fun _ _ _ _ h => gridPt_inj d n h)]
  unfold exactKernelReal
  simp only [gridPt]
  rw [← Finset.mul_sum]
  have hfactor : (∑ k : Fin d → Fin (n + 2), ∏ i : Fin d,
      fejerReal n (x i - (((k i).val : ℝ) / (n + 2 : ℝ) : UnitAddCircle))) =
      ∏ i : Fin d, ∑ k ∈ Finset.range (n + 2),
        fejerReal n (x i - ((k : ℝ) / (n + 2 : ℝ) : UnitAddCircle)) := by
    have hswap : (∑ k : Fin d → Fin (n + 2), ∏ i : Fin d,
        fejerReal n (x i - ((((k i).val : ℝ) / (n + 2 : ℝ) : ℝ) : UnitAddCircle))) =
        ∏ i : Fin d, ∑ k : Fin (n + 2),
          fejerReal n (x i - (((k.val : ℝ) / (n + 2 : ℝ) : ℝ) : UnitAddCircle)) :=
      (Fintype.prod_sum (fun i (ki : Fin (n + 2)) =>
        fejerReal n (x i - (((ki.val : ℝ) / (n + 2 : ℝ) : ℝ) : UnitAddCircle)))).symm
    rw [hswap]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact Fin.sum_univ_eq_sum_range (fun k : ℕ =>
      fejerReal n (x i - ((k : ℝ) / (n + 2 : ℝ) : UnitAddCircle))) (n + 2)
  push_cast at hfactor ⊢
  rw [hfactor]
  have hpow : (n + 2 : ℝ)⁻¹ ^ d = ∏ _i : Fin d, (n + 2 : ℝ)⁻¹ := by simp
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => sum_fejerReal_grid n (x i)

private lemma sum_exactKernelReal_far (d n : ℕ) (x : UnitAddTorus (Fin d))
    (δ c₀ : ℝ) (hδ : 0 < δ) (hc₀ : 0 < c₀)
    (hfar : ∀ t : UnitAddCircle, δ ≤ dist t 0 → fejerReal n t ≤ 4 / ((n + 1 : ℝ) * c₀ ^ 2)) :
    ∑ y ∈ (gridSet d n).filter (fun y => δ ≤ dist (OMA.S_mo_362189.samplePoint y) x),
      exactKernelReal d n y x ≤ (d : ℝ) * (4 / ((n + 1 : ℝ) * c₀ ^ 2)) := by
  have hle : ∀ y ∈ gridSet d n,
      (if δ ≤ dist (OMA.S_mo_362189.samplePoint y) x then exactKernelReal d n y x else 0) ≤
        ∑ i₀ : Fin d, (if δ ≤ dist (x i₀ - ((y i₀ : ℝ) : UnitAddCircle)) 0
          then exactKernelReal d n y x else 0) := by
    intro y _
    by_cases h : δ ≤ dist (OMA.S_mo_362189.samplePoint y) x
    · rw [if_pos h]
      have hex : ∃ i₀ : Fin d, δ ≤ dist (x i₀ - ((y i₀ : ℝ) : UnitAddCircle)) 0 := by
        by_contra hno
        push Not at hno
        have hlt : dist (OMA.S_mo_362189.samplePoint y) x < δ := by
          rw [dist_pi_lt_iff hδ]
          intro i
          have hi := hno i
          dsimp only [OMA.S_mo_362189.samplePoint]
          rwa [dist_eq_norm, norm_sub_rev, ← sub_zero (x i - ((y i : ℝ) : UnitAddCircle)),
            ← dist_eq_norm]
        linarith
      obtain ⟨i₀, hi₀⟩ := hex
      have hmem : exactKernelReal d n y x =
          (if δ ≤ dist (x i₀ - ((y i₀ : ℝ) : UnitAddCircle)) 0 then exactKernelReal d n y x else 0) :=
        (if_pos hi₀).symm
      conv_lhs => rw [hmem]
      refine Finset.single_le_sum (f := fun i =>
        if δ ≤ dist (x i - ((y i : ℝ) : UnitAddCircle)) 0 then exactKernelReal d n y x else 0)
        (fun i _ => ?_) (Finset.mem_univ i₀)
      split_ifs <;> [exact exactKernelReal_nonneg d n y x; exact le_rfl]
    · rw [if_neg h]
      refine Finset.sum_nonneg fun i _ => ?_
      split_ifs <;> [exact exactKernelReal_nonneg d n y x; exact le_rfl]
  calc
    ∑ y ∈ (gridSet d n).filter (fun y => δ ≤ dist (OMA.S_mo_362189.samplePoint y) x),
        exactKernelReal d n y x
      = ∑ y ∈ gridSet d n,
          if δ ≤ dist (OMA.S_mo_362189.samplePoint y) x then exactKernelReal d n y x else 0 := by
          rw [Finset.sum_filter]
    _ ≤ ∑ y ∈ gridSet d n, ∑ i₀ : Fin d,
          (if δ ≤ dist (x i₀ - ((y i₀ : ℝ) : UnitAddCircle)) 0 then exactKernelReal d n y x else 0) :=
          Finset.sum_le_sum hle
    _ = ∑ i₀ : Fin d, ∑ y ∈ gridSet d n,
          (if δ ≤ dist (x i₀ - ((y i₀ : ℝ) : UnitAddCircle)) 0 then exactKernelReal d n y x else 0) :=
          Finset.sum_comm
    _ ≤ ∑ _i₀ : Fin d, (4 / ((n + 1 : ℝ) * c₀ ^ 2)) := by
          refine Finset.sum_le_sum fun i₀ _ => ?_
          unfold gridSet
          rw [Finset.sum_image (fun _ _ _ _ h => gridPt_inj d n h)]
          let g : Fin d → Fin (n + 2) → ℝ := fun i k =>
            (n + 2 : ℝ)⁻¹ * fejerReal n (x i - (((k.val : ℝ) / (n + 2 : ℝ) : ℝ) : UnitAddCircle))
          let g0 : Fin (n + 2) → ℝ := fun k =>
            if δ ≤ dist (x i₀ - (((k.val : ℝ) / (n + 2 : ℝ) : ℝ) : UnitAddCircle)) 0
            then g i₀ k else 0
          have hterm : ∀ k : Fin d → Fin (n + 2),
              (if δ ≤ dist (x i₀ - ((gridPt d n k i₀ : ℝ) : UnitAddCircle)) 0
               then exactKernelReal d n (gridPt d n k) x else 0) =
              g0 (k i₀) * ∏ i ∈ Finset.univ.erase i₀, g i (k i) := by
            intro k
            have hker : exactKernelReal d n (gridPt d n k) x =
                g i₀ (k i₀) * ∏ i ∈ Finset.univ.erase i₀, g i (k i) := by
              unfold exactKernelReal
              simp only [gridPt]
              have hpow : (n + 2 : ℝ)⁻¹ ^ d = ∏ _i : Fin d, (n + 2 : ℝ)⁻¹ := by simp
              rw [hpow, ← Finset.prod_mul_distrib]
              simpa [g] using (Finset.mul_prod_erase Finset.univ (fun i => g i (k i))
                (Finset.mem_univ i₀)).symm
            have hcond : ((gridPt d n k i₀ : ℝ) : UnitAddCircle) =
                (((k i₀).val : ℝ) / (n + 2 : ℝ) : ℝ) := by
              simp [gridPt]
            by_cases hc : δ ≤ dist (x i₀ - ((gridPt d n k i₀ : ℝ) : UnitAddCircle)) 0
            · have hc' : δ ≤ dist (x i₀ - (((k i₀).val : ℝ) / (n + 2 : ℝ) : ℝ)) 0 := by
                simpa [hcond] using hc
              rw [if_pos hc, hker]
              dsimp only [g0]
              rw [if_pos hc']
            · have hc' : ¬ δ ≤ dist (x i₀ - (((k i₀).val : ℝ) / (n + 2 : ℝ) : ℝ)) 0 := by
                simpa [hcond] using hc
              rw [if_neg hc]
              dsimp only [g0]
              rw [if_neg hc', zero_mul]
          simp_rw [hterm]
          have hsplit : (∑ k : Fin d → Fin (n + 2), g0 (k i₀) * ∏ i ∈ Finset.univ.erase i₀, g i (k i)) =
              (∑ k0 : Fin (n + 2), g0 k0) * ∏ i ∈ Finset.univ.erase i₀, ∑ ki : Fin (n + 2), g i ki := by
            let h : Fin d → Fin (n + 2) → ℝ := fun i ki => if i = i₀ then g0 ki else g i ki
            have hprod_eq : ∀ k : Fin d → Fin (n + 2),
                g0 (k i₀) * ∏ i ∈ Finset.univ.erase i₀, g i (k i) = ∏ i : Fin d, h i (k i) := by
              intro k
              rw [← Finset.mul_prod_erase Finset.univ (fun i => h i (k i)) (Finset.mem_univ i₀)]
              congr 1
              · simp [h]
              · refine Finset.prod_congr rfl fun i hi => ?_
                have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
                simp [h, hne]
            simp_rw [hprod_eq]
            rw [← Fintype.prod_sum]
            rw [← Finset.mul_prod_erase Finset.univ (fun i => ∑ ki : Fin (n + 2), h i ki) (Finset.mem_univ i₀)]
            congr 1
            · simp [h]
            · refine Finset.prod_congr rfl fun i hi => ?_
              have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
              simp [h, hne]
          rw [hsplit]
          have hother : ∀ i ∈ Finset.univ.erase i₀, ∑ ki : Fin (n + 2), g i ki = 1 := by
            intro i _
            dsimp only [g]
            rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k : ℕ =>
              fejerReal n (x i - (((k : ℝ) / (n + 2 : ℝ) : ℝ) : UnitAddCircle))) (n + 2)]
            exact sum_fejerReal_grid n (x i)
          rw [Finset.prod_eq_one hother, mul_one]
          have hg0_le : ∀ k0 : Fin (n + 2), g0 k0 ≤ (n + 2 : ℝ)⁻¹ * (4 / ((n + 1 : ℝ) * c₀ ^ 2)) := by
            intro k0
            dsimp only [g0, g]
            split_ifs with hk
            · exact mul_le_mul_of_nonneg_left (hfar _ hk) (by positivity)
            · positivity
          calc
            ∑ k0 : Fin (n + 2), g0 k0
              ≤ ∑ _k0 : Fin (n + 2), (n + 2 : ℝ)⁻¹ * (4 / ((n + 1 : ℝ) * c₀ ^ 2)) :=
                  Finset.sum_le_sum fun k0 _ => hg0_le k0
            _ = 4 / ((n + 1 : ℝ) * c₀ ^ 2) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
                  have hne : (n + 2 : ℝ) ≠ 0 := by positivity
                  push_cast
                  field_simp [hne]
    _ = (d : ℝ) * (4 / ((n + 1 : ℝ) * c₀ ^ 2)) := by simp

private noncomputable def etaVal (d n : ℕ) : ℝ :=
  1 / (2 * ((n + 1 : ℝ) * ((n + 2 : ℝ) ^ d) * ((2 * n + 1 : ℝ) ^ d)))

private lemma etaVal_pos (d n : ℕ) : 0 < etaVal d n := by
  unfold etaVal
  positivity

private noncomputable def approxCoeff (d n : ℕ) (y : Fin d → ℚ) (j : Fin d → ℤ) : ℚ × ℚ :=
  let z := exactCoeff d n y j
  (ratApprox z.re (etaVal d n) (etaVal_pos d n),
   ratApprox z.im (etaVal d n) (etaVal_pos d n))

private noncomputable def weightFun (d n : ℕ) (y : gridSet d n) : (Fin d → ℤ) →₀ ℚ × ℚ :=
  Finsupp.onFinset (freqBox d n) (fun j => if j ∈ freqBox d n then approxCoeff d n y.1 j else (0, 0))
    (fun j hj => by
      by_contra hnot
      exact hj (if_neg hnot))

private lemma norm_trig_sub_exact (d n : ℕ) (y : gridSet d n) (x : UnitAddTorus (Fin d)) :
    ‖OMA.S_mo_362189.trig (weightFun d n y) x - (exactKernelReal d n y.1 x : ℂ)‖ ≤
      1 / ((n + 1 : ℝ) * ((n + 2 : ℝ) ^ d)) := by
  have htrig : OMA.S_mo_362189.trig (weightFun d n y) x =
      ∑ j ∈ freqBox d n, OMA.S_mo_362189.coefficient (approxCoeff d n y.1 j) * mFourier j x := by
    unfold OMA.S_mo_362189.trig
    dsimp only [Finsupp.sum, weightFun]
    rw [ContinuousMap.coe_sum, Finset.sum_apply]
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    rw [Finset.sum_subset Finsupp.support_onFinset_subset]
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp [hj]
    · intro j _ hj_not
      have h0 : weightFun d n y j = (0, 0) := Finsupp.notMem_support_iff.mp hj_not
      dsimp only [weightFun] at h0
      rw [h0]
      simp [OMA.S_mo_362189.coefficient, Complex.equivRealProdCLM_symm_apply]
  rw [htrig, exactKernelReal_eq_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ freqBox d n,
      ‖OMA.S_mo_362189.coefficient (approxCoeff d n y.1 j) * mFourier j x -
        exactCoeff d n y.1 j * mFourier j x‖ ≤ 2 * etaVal d n := by
    intro j _
    rw [← sub_mul, norm_mul, norm_mFourier_eq_one, mul_one]
    let z := exactCoeff d n y.1 j
    have hcoeff : OMA.S_mo_362189.coefficient (approxCoeff d n y.1 j) - z =
        (((ratApprox z.re (etaVal d n) (etaVal_pos d n) : ℝ) - z.re : ℝ) : ℂ) +
          (((ratApprox z.im (etaVal d n) (etaVal_pos d n) : ℝ) - z.im : ℝ) : ℂ) * Complex.I := by
      unfold OMA.S_mo_362189.coefficient approxCoeff
      rw [Complex.equivRealProdCLM_symm_apply]
      apply Complex.ext <;> simp [z]
    rw [hcoeff]
    calc
      ‖(((ratApprox z.re (etaVal d n) (etaVal_pos d n) : ℝ) - z.re : ℝ) : ℂ) +
          (((ratApprox z.im (etaVal d n) (etaVal_pos d n) : ℝ) - z.im : ℝ) : ℂ) * Complex.I‖
        ≤ ‖(((ratApprox z.re (etaVal d n) (etaVal_pos d n) : ℝ) - z.re : ℝ) : ℂ)‖ +
            ‖(((ratApprox z.im (etaVal d n) (etaVal_pos d n) : ℝ) - z.im : ℝ) : ℂ) * Complex.I‖ :=
          norm_add_le _ _
      _ = |(ratApprox z.re (etaVal d n) (etaVal_pos d n) : ℝ) - z.re| +
            |(ratApprox z.im (etaVal d n) (etaVal_pos d n) : ℝ) - z.im| := by
          rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ etaVal d n + etaVal d n := add_le_add
          (abs_ratApprox_sub_lt z.re (etaVal d n) (etaVal_pos d n)).le
          (abs_ratApprox_sub_lt z.im (etaVal d n) (etaVal_pos d n)).le
      _ = 2 * etaVal d n := by ring
  calc
    ‖∑ j ∈ freqBox d n, (OMA.S_mo_362189.coefficient (approxCoeff d n y.1 j) * mFourier j x -
        exactCoeff d n y.1 j * mFourier j x)‖
      ≤ ∑ j ∈ freqBox d n, ‖OMA.S_mo_362189.coefficient (approxCoeff d n y.1 j) * mFourier j x -
          exactCoeff d n y.1 j * mFourier j x‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ freqBox d n, (2 * etaVal d n) := Finset.sum_le_sum hterm
    _ = ((2 * n + 1 : ℝ) ^ d) * (2 * etaVal d n) := by
          rw [Finset.sum_const, card_freqBox, nsmul_eq_mul]
          push_cast
          ring
    _ = 1 / ((n + 1 : ℝ) * ((n + 2 : ℝ) ^ d)) := by
          unfold etaVal
          have h1 : (n + 1 : ℝ) ≠ 0 := by positivity
          have h2 : (n + 2 : ℝ) ^ d ≠ 0 := by positivity
          have h3 : (2 * n + 1 : ℝ) ^ d ≠ 0 := by positivity
          field_simp [h1, h2, h3]

end OMA.P_mo_362189

theorem OMA.solution : type_of% @OMA.S_mo_362189.main := by
  intro d
  refine ⟨OMA.P_mo_362189.gridSet d, OMA.P_mo_362189.weightFun d, id, monotone_id, ?_, ?_⟩
  · intro n y j hj i
    have hmem : j ∈ OMA.P_mo_362189.freqBox d n := Finsupp.support_onFinset_subset hj
    simp only [OMA.P_mo_362189.freqBox, OMA.P_mo_362189.freqInterval,
      Fintype.mem_piFinset, Finset.mem_Icc] at hmem
    have hi := hmem i
    dsimp only [id_eq]
    omega
  · intro f
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hf_uc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuous_iff.mp hf_uc (ε / 3) (by positivity)
    obtain ⟨c₀, hc₀, hfar⟩ := OMA.P_mo_362189.exists_fejerReal_tail_const δ hδ
    let C : ℝ := ‖f‖ + 2 * ‖f‖ * (d : ℝ) * 4 / c₀ ^ 2 + 1
    have hC_pos : 0 < C := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (3 * C / ε)
    refine ⟨N, fun n hn => ?_⟩
    have hn_lt : 3 * C / ε < (n + 1 : ℝ) := by
      have h1 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    have hinv_lt : C / (n + 1 : ℝ) < ε / 3 := by
      rw [div_lt_iff₀ (by positivity)]
      have h2 := (div_lt_iff₀ hε).mp hn_lt
      nlinarith
    rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
    intro x
    rw [ContinuousMap.sub_apply, ContinuousMap.coe_sum, Finset.sum_apply]
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    have hcoe_sum :
        (∑ y : OMA.P_mo_362189.gridSet d n,
            f (OMA.S_mo_362189.samplePoint y.1) *
              OMA.S_mo_362189.trig (OMA.P_mo_362189.weightFun d n y) x) - f x =
          (∑ y : OMA.P_mo_362189.gridSet d n,
            f (OMA.S_mo_362189.samplePoint y.1) *
              (OMA.S_mo_362189.trig (OMA.P_mo_362189.weightFun d n y) x -
                (OMA.P_mo_362189.exactKernelReal d n y.1 x : ℂ))) +
          (∑ y ∈ OMA.P_mo_362189.gridSet d n,
            (OMA.P_mo_362189.exactKernelReal d n y x : ℂ) *
              (f (OMA.S_mo_362189.samplePoint y) - f x)) := by
      have hsum1 : ∑ y ∈ OMA.P_mo_362189.gridSet d n,
          (OMA.P_mo_362189.exactKernelReal d n y x : ℂ) = 1 := by
        exact_mod_cast OMA.P_mo_362189.sum_exactKernelReal d n x
      have hsort :
          ∑ y : OMA.P_mo_362189.gridSet d n,
            f (OMA.S_mo_362189.samplePoint y.1) *
              (OMA.P_mo_362189.exactKernelReal d n y.1 x : ℂ) =
          ∑ y ∈ OMA.P_mo_362189.gridSet d n,
            (OMA.P_mo_362189.exactKernelReal d n y x : ℂ) *
              f (OMA.S_mo_362189.samplePoint y) := by
        rw [Finset.sum_coe_sort (OMA.P_mo_362189.gridSet d n)
          (fun y => f (OMA.S_mo_362189.samplePoint y) *
            (OMA.P_mo_362189.exactKernelReal d n y x : ℂ))]
        refine Finset.sum_congr rfl fun y _ => mul_comm _ _
      simp only [mul_sub, Finset.sum_sub_distrib, hsort, ← Finset.sum_mul, hsum1, one_mul]
      ring
    rw [hcoe_sum]
    have hterm1 :
        ‖∑ y : OMA.P_mo_362189.gridSet d n,
            f (OMA.S_mo_362189.samplePoint y.1) *
              (OMA.S_mo_362189.trig (OMA.P_mo_362189.weightFun d n y) x -
                (OMA.P_mo_362189.exactKernelReal d n y.1 x : ℂ))‖ ≤
          ‖f‖ / (n + 1 : ℝ) := by
      calc
        ‖∑ y : OMA.P_mo_362189.gridSet d n,
            f (OMA.S_mo_362189.samplePoint y.1) *
              (OMA.S_mo_362189.trig (OMA.P_mo_362189.weightFun d n y) x -
                (OMA.P_mo_362189.exactKernelReal d n y.1 x : ℂ))‖
          ≤ ∑ y : OMA.P_mo_362189.gridSet d n,
              ‖f (OMA.S_mo_362189.samplePoint y.1)‖ *
                ‖OMA.S_mo_362189.trig (OMA.P_mo_362189.weightFun d n y) x -
                  (OMA.P_mo_362189.exactKernelReal d n y.1 x : ℂ)‖ := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
              rw [norm_mul]
        _ ≤ ∑ _y : OMA.P_mo_362189.gridSet d n,
              ‖f‖ * (1 / ((n + 1 : ℝ) * ((n + 2 : ℝ) ^ d))) := by
              refine Finset.sum_le_sum fun y _ => mul_le_mul
                (ContinuousMap.norm_coe_le_norm f _)
                (OMA.P_mo_362189.norm_trig_sub_exact d n y x)
                (norm_nonneg _) (norm_nonneg f)
        _ = ((OMA.P_mo_362189.gridSet d n).card : ℝ) *
              (‖f‖ * (1 / ((n + 1 : ℝ) * ((n + 2 : ℝ) ^ d)))) := by
              simp [Finset.card_attach, nsmul_eq_mul]
        _ ≤ ((n + 2 : ℝ) ^ d) * (‖f‖ * (1 / ((n + 1 : ℝ) * ((n + 2 : ℝ) ^ d)))) := by
              gcongr
              exact_mod_cast OMA.P_mo_362189.card_gridSet_le d n
        _ = ‖f‖ / (n + 1 : ℝ) := by
              have h2 : (n + 2 : ℝ) ^ d ≠ 0 := by positivity
              field_simp [h2]
    have hterm2 :
        ‖∑ y ∈ OMA.P_mo_362189.gridSet d n,
            (OMA.P_mo_362189.exactKernelReal d n y x : ℂ) *
              (f (OMA.S_mo_362189.samplePoint y) - f x)‖ ≤
          ε / 3 + (2 * ‖f‖ * (d : ℝ) * 4 / c₀ ^ 2) / (n + 1 : ℝ) := by
      have hsplit := Finset.sum_filter_add_sum_filter_not (OMA.P_mo_362189.gridSet d n)
        (fun y => dist (OMA.S_mo_362189.samplePoint y) x < δ)
        (fun y => ‖(OMA.P_mo_362189.exactKernelReal d n y x : ℂ) *
          (f (OMA.S_mo_362189.samplePoint y) - f x)‖)
      have hnear :
          ∑ y ∈ (OMA.P_mo_362189.gridSet d n).filter
              (fun y => dist (OMA.S_mo_362189.samplePoint y) x < δ),
            ‖(OMA.P_mo_362189.exactKernelReal d n y x : ℂ) *
              (f (OMA.S_mo_362189.samplePoint y) - f x)‖ ≤ ε / 3 := by
        calc
          ∑ y ∈ (OMA.P_mo_362189.gridSet d n).filter
              (fun y => dist (OMA.S_mo_362189.samplePoint y) x < δ),
            ‖(OMA.P_mo_362189.exactKernelReal d n y x : ℂ) *
              (f (OMA.S_mo_362189.samplePoint y) - f x)‖
            ≤ ∑ y ∈ (OMA.P_mo_362189.gridSet d n).filter
                (fun y => dist (OMA.S_mo_362189.samplePoint y) x < δ),
              OMA.P_mo_362189.exactKernelReal d n y x * (ε / 3) := by
                refine Finset.sum_le_sum fun y hy => ?_
                have hy_dist : dist (OMA.S_mo_362189.samplePoint y) x < δ :=
                  (Finset.mem_filter.mp hy).2
                have hker_nn := OMA.P_mo_362189.exactKernelReal_nonneg d n y x
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hker_nn]
                have hdiff : ‖f (OMA.S_mo_362189.samplePoint y) - f x‖ ≤ ε / 3 := by
                  rw [← dist_eq_norm]
                  exact (hδ_spec hy_dist).le
                exact mul_le_mul_of_nonneg_left hdiff hker_nn
          _ = (∑ y ∈ (OMA.P_mo_362189.gridSet d n).filter
                (fun y => dist (OMA.S_mo_362189.samplePoint y) x < δ),
                OMA.P_mo_362189.exactKernelReal d n y x) * (ε / 3) := by
                rw [← Finset.sum_mul]
          _ ≤ (∑ y ∈ OMA.P_mo_362189.gridSet d n,
                OMA.P_mo_362189.exactKernelReal d n y x) * (ε / 3) :=
                mul_le_mul_of_nonneg_right
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    fun y _ _ => OMA.P_mo_362189.exactKernelReal_nonneg d n y x)
                  (by positivity)
          _ = ε / 3 := by
                rw [OMA.P_mo_362189.sum_exactKernelReal, one_mul]
      have hfar_sum :
          ∑ y ∈ (OMA.P_mo_362189.gridSet d n).filter
              (fun y => ¬ dist (OMA.S_mo_362189.samplePoint y) x < δ),
            ‖(OMA.P_mo_362189.exactKernelReal d n y x : ℂ) *
              (f (OMA.S_mo_362189.samplePoint y) - f x)‖ ≤
            (2 * ‖f‖ * (d : ℝ) * 4 / c₀ ^ 2) / (n + 1 : ℝ) := by
        have hsub : (OMA.P_mo_362189.gridSet d n).filter
              (fun y => ¬ dist (OMA.S_mo_362189.samplePoint y) x < δ) =
            (OMA.P_mo_362189.gridSet d n).filter
              (fun y => δ ≤ dist (OMA.S_mo_362189.samplePoint y) x) := by
          ext y
          simp [not_lt]
        rw [hsub]
        calc
          ∑ y ∈ (OMA.P_mo_362189.gridSet d n).filter
              (fun y => δ ≤ dist (OMA.S_mo_362189.samplePoint y) x),
            ‖(OMA.P_mo_362189.exactKernelReal d n y x : ℂ) *
              (f (OMA.S_mo_362189.samplePoint y) - f x)‖
            ≤ ∑ y ∈ (OMA.P_mo_362189.gridSet d n).filter
                (fun y => δ ≤ dist (OMA.S_mo_362189.samplePoint y) x),
              OMA.P_mo_362189.exactKernelReal d n y x * (2 * ‖f‖) := by
                refine Finset.sum_le_sum fun y _ => ?_
                have hker_nn := OMA.P_mo_362189.exactKernelReal_nonneg d n y x
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hker_nn]
                refine mul_le_mul_of_nonneg_left ?_ hker_nn
                calc
                  ‖f (OMA.S_mo_362189.samplePoint y) - f x‖
                    ≤ ‖f (OMA.S_mo_362189.samplePoint y)‖ + ‖f x‖ := norm_sub_le _ _
                  _ ≤ ‖f‖ + ‖f‖ := add_le_add (ContinuousMap.norm_coe_le_norm f _)
                      (ContinuousMap.norm_coe_le_norm f _)
                  _ = 2 * ‖f‖ := by ring
          _ = (∑ y ∈ (OMA.P_mo_362189.gridSet d n).filter
                (fun y => δ ≤ dist (OMA.S_mo_362189.samplePoint y) x),
                OMA.P_mo_362189.exactKernelReal d n y x) * (2 * ‖f‖) := by
                rw [← Finset.sum_mul]
          _ ≤ ((d : ℝ) * (4 / ((n + 1 : ℝ) * c₀ ^ 2))) * (2 * ‖f‖) := by
                gcongr
                exact OMA.P_mo_362189.sum_exactKernelReal_far d n x δ c₀ hδ hc₀ (hfar n)
          _ = (2 * ‖f‖ * (d : ℝ) * 4 / c₀ ^ 2) / (n + 1 : ℝ) := by
                have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
                field_simp [hc₀.ne', hn1]
      calc
        ‖∑ y ∈ OMA.P_mo_362189.gridSet d n,
            (OMA.P_mo_362189.exactKernelReal d n y x : ℂ) *
              (f (OMA.S_mo_362189.samplePoint y) - f x)‖
          ≤ ∑ y ∈ OMA.P_mo_362189.gridSet d n,
              ‖(OMA.P_mo_362189.exactKernelReal d n y x : ℂ) *
                (f (OMA.S_mo_362189.samplePoint y) - f x)‖ := norm_sum_le _ _
        _ = ∑ y ∈ (OMA.P_mo_362189.gridSet d n).filter
                (fun y => dist (OMA.S_mo_362189.samplePoint y) x < δ),
              ‖(OMA.P_mo_362189.exactKernelReal d n y x : ℂ) *
                (f (OMA.S_mo_362189.samplePoint y) - f x)‖ +
            ∑ y ∈ (OMA.P_mo_362189.gridSet d n).filter
                (fun y => ¬ dist (OMA.S_mo_362189.samplePoint y) x < δ),
              ‖(OMA.P_mo_362189.exactKernelReal d n y x : ℂ) *
                (f (OMA.S_mo_362189.samplePoint y) - f x)‖ := hsplit.symm
        _ ≤ ε / 3 + (2 * ‖f‖ * (d : ℝ) * 4 / c₀ ^ 2) / (n + 1 : ℝ) :=
            add_le_add hnear hfar_sum
    calc
      ‖(∑ y : OMA.P_mo_362189.gridSet d n,
            f (OMA.S_mo_362189.samplePoint y.1) *
              (OMA.S_mo_362189.trig (OMA.P_mo_362189.weightFun d n y) x -
                (OMA.P_mo_362189.exactKernelReal d n y.1 x : ℂ))) +
          (∑ y ∈ OMA.P_mo_362189.gridSet d n,
            (OMA.P_mo_362189.exactKernelReal d n y x : ℂ) *
              (f (OMA.S_mo_362189.samplePoint y) - f x))‖
        ≤ ‖∑ y : OMA.P_mo_362189.gridSet d n,
              f (OMA.S_mo_362189.samplePoint y.1) *
                (OMA.S_mo_362189.trig (OMA.P_mo_362189.weightFun d n y) x -
                  (OMA.P_mo_362189.exactKernelReal d n y.1 x : ℂ))‖ +
            ‖∑ y ∈ OMA.P_mo_362189.gridSet d n,
              (OMA.P_mo_362189.exactKernelReal d n y x : ℂ) *
                (f (OMA.S_mo_362189.samplePoint y) - f x)‖ := norm_add_le _ _
      _ ≤ ‖f‖ / (n + 1 : ℝ) + (ε / 3 + (2 * ‖f‖ * (d : ℝ) * 4 / c₀ ^ 2) / (n + 1 : ℝ)) :=
          add_le_add hterm1 hterm2
      _ ≤ ε / 3 + C / (n + 1 : ℝ) := by
          have hnn : 0 ≤ (1 : ℝ) / (n + 1 : ℝ) := by positivity
          have hC_eq : ‖f‖ / (n + 1 : ℝ) + (2 * ‖f‖ * (d : ℝ) * 4 / c₀ ^ 2) / (n + 1 : ℝ) +
              1 / (n + 1 : ℝ) = C / (n + 1 : ℝ) := by
            dsimp only [C]
            ring
          linarith
      _ < ε / 3 + ε / 3 := by linarith
      _ < ε := by linarith
