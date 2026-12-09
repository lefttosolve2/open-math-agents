import OMAStatements.S_mo_492729

open OMA.S_mo_492729
open scoped Topology ContDiff Nat

namespace OMA.P_mo_492729

open Matrix

/-- `gfun s = ∑ s^m / (m+1)!`, so that `s * gfun s = exp s - 1`. -/
noncomputable def gfun (s : ℝ) : ℝ := ∑' m : ℕ, s ^ m / ((m + 1)! : ℝ)

lemma gfun_summable (s : ℝ) : Summable (fun m : ℕ => s ^ m / ((m + 1)! : ℝ)) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |s|) ?_
  intro m
  rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
  apply div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg s) m) (by positivity)
  exact_mod_cast Nat.factorial_le (Nat.le_succ m)

lemma gfun_zero : gfun 0 = 1 := by
  unfold gfun
  rw [tsum_eq_single 0]
  · simp
  · intro m hm
    simp [zero_pow hm]

lemma mul_gfun (s : ℝ) : s * gfun s = Real.exp s - 1 := by
  have h : HasSum (fun n : ℕ => s ^ n / (n ! : ℝ)) (Real.exp s) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp s
  have h1 : HasSum (fun m : ℕ => s ^ (m + 1) / ((m + 1)! : ℝ)) (s * gfun s) := by
    have heq : (fun m : ℕ => s ^ (m + 1) / ((m + 1)! : ℝ)) =
        fun m : ℕ => s * (s ^ m / ((m + 1)! : ℝ)) := by
      funext m
      rw [pow_succ]
      ring
    rw [heq]
    exact (gfun_summable s).hasSum.mul_left s
  have h2 := HasSum.zero_add (f := fun n : ℕ => s ^ n / (n ! : ℝ)) h1
  have h3 := h2.unique h
  simp at h3
  linarith

lemma exp_of_mul_self {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) (s : ℝ)
    (hB : B * B = s • B) : NormedSpace.exp B = 1 + gfun s • B := by
  have hpow : ∀ m : ℕ, B ^ (m + 1) = s ^ m • B := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, smul_mul_assoc, hB, smul_smul, pow_succ]
  have hs : HasSum (fun n : ℕ => ((n ! : ℝ)⁻¹) • B ^ n) (1 + gfun s • B) := by
    have h1 : HasSum (fun m : ℕ => (s ^ m / ((m + 1)! : ℝ)) • B) (gfun s • B) :=
      (gfun_summable s).hasSum.smul_const B
    have h2 : HasSum (fun m : ℕ => (((m + 1)! : ℝ)⁻¹) • B ^ (m + 1)) (gfun s • B) := by
      have heq : (fun m : ℕ => (((m + 1)! : ℝ)⁻¹) • B ^ (m + 1)) =
          fun m : ℕ => (s ^ m / ((m + 1)! : ℝ)) • B := by
        funext m
        rw [hpow, smul_smul]
        congr 1
        ring
      rw [heq]
      exact h1
    have h3 := HasSum.zero_add (f := fun n : ℕ => ((n ! : ℝ)⁻¹) • B ^ n) h2
    simpa using h3
  rw [NormedSpace.exp_eq_tsum ℝ]
  exact hs.tsum_eq

lemma vecMulVec_mul_self {ι : Type} [Fintype ι] [DecidableEq ι] (u w : ι → ℝ) :
    vecMulVec u w * vecMulVec u w = (w ⬝ᵥ u) • vecMulVec u w := by
  rw [vecMulVec_mul_vecMulVec]
  ext i j
  simp [vecMulVec_apply]
  ring

lemma exp_rank_one {ι : Type} [Fintype ι] [DecidableEq ι] (u w : ι → ℝ) (c : ℝ)
    (hc : 0 < 1 + c * (w ⬝ᵥ u)) :
    ∃ t : ℝ, NormedSpace.exp (t • vecMulVec u w) = 1 + c • vecMulVec u w := by
  set lam := w ⬝ᵥ u with hlam
  have hexp : ∀ t : ℝ, NormedSpace.exp (t • vecMulVec u w) =
      1 + (gfun (t * lam) * t) • vecMulVec u w := by
    intro t
    have hB : (t • vecMulVec u w) * (t • vecMulVec u w) = (t * lam) • (t • vecMulVec u w) := by
      rw [smul_mul_smul, vecMulVec_mul_self, smul_smul, smul_smul]
      congr 1
      ring
    rw [exp_of_mul_self _ _ hB, smul_smul]
  by_cases h0 : lam = 0
  · refine ⟨c, ?_⟩
    rw [hexp, h0, mul_zero, gfun_zero, one_mul]
  · refine ⟨Real.log (1 + c * lam) / lam, ?_⟩
    rw [hexp]
    congr 2
    have ht : Real.log (1 + c * lam) / lam * lam = Real.log (1 + c * lam) := by
      field_simp
    rw [ht]
    have key := mul_gfun (Real.log (1 + c * lam))
    rw [Real.exp_log hc] at key
    field_simp
    linarith [key]

/-- The core construction: a shear along a rank-one direction. -/
lemma flex_core {ι : Type} [Fintype ι] [DecidableEq ι] (S : Set (Matrix ι ι ℝ)) (u w : ι → ℝ)
    (hu : u ≠ 0) (hw : w ≠ 0)
    (hS : ∀ c : ℝ, 0 ≤ c * (w ⬝ᵥ u) → 1 + c • vecMulVec u w ∈ S)
    (U : Set (ι → ℝ)) (hU : IsOpen U) (p : ι → ℝ) (hp : p ∈ U) :
    ∃ f : (ι → ℝ) → ι → ℝ, ContDiff ℝ ∞ f ∧
      (∀ x, jac f x ∈ S) ∧
      f =ᶠ[𝓝 p] id ∧
      (∀ k : ℕ, iteratedFDeriv ℝ k f p = iteratedFDeriv ℝ k id p) ∧
      ∃ x ∈ U, f x ≠ x := by
  -- a point of `U` in the direction `w`
  have hcont : Continuous (fun τ : ℝ => p + τ • w) := by fun_prop
  have h0 : (0 : ℝ) ∈ (fun τ : ℝ => p + τ • w) ⁻¹' U := by simpa using hp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hcont) 0 h0
  set τ : ℝ := ε / 2 with hτ
  have hτpos : 0 < τ := by positivity
  have hx0U : p + τ • w ∈ U := by
    have : τ ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτpos]
      linarith
    exact hball this
  set N : ℝ := w ⬝ᵥ w with hN
  have hNnn : 0 ≤ N := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  have hNpos : 0 < N := lt_of_le_of_ne hNnn (fun h => hw (dotProduct_self_eq_zero.mp h.symm))
  set δ : ℝ := τ * N / 2 with hδ
  have hδpos : 0 < δ := by positivity
  set sg : ℝ := if 0 ≤ w ⬝ᵥ u then 1 else -1 with hsg
  have hsglam : 0 ≤ sg * (w ⬝ᵥ u) := by
    rw [hsg]
    split_ifs with h
    · linarith
    · push Not at h
      linarith
  have hsgne : sg ≠ 0 := by
    rw [hsg]
    split_ifs <;> norm_num
  set psi : ℝ → ℝ := fun s => Real.smoothTransition (s / δ - 1) with hpsi
  have hpsismooth : ContDiff ℝ ∞ psi :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have hpsidiff : Differentiable ℝ psi := hpsismooth.differentiable (by simp)
  have hpsimono : Monotone psi := by
    intro a b hab
    apply Real.smoothTransition.monotone
    have : a / δ ≤ b / δ := div_le_div_of_nonneg_right hab hδpos.le
    linarith
  set phi : ℝ → ℝ := fun s => sg * psi s with hphi
  have hphismooth : ContDiff ℝ ∞ phi := contDiff_const.mul hpsismooth
  have hphidiff : Differentiable ℝ phi := hphismooth.differentiable (by simp)
  have hphideriv : ∀ s, 0 ≤ deriv phi s * (w ⬝ᵥ u) := by
    intro s
    have hd : deriv phi s = sg * deriv psi s := deriv_const_mul sg (hpsidiff s)
    rw [hd]
    have := hpsimono.deriv_nonneg (x := s)
    nlinarith
  set L : (ι → ℝ) → ℝ := fun x => ∑ i, w i * (x i - p i) with hL
  have hLsmooth : ContDiff ℝ ∞ L := by
    rw [hL]
    fun_prop
  set L' : (ι → ℝ) →L[ℝ] ℝ := ∑ i, w i • ContinuousLinearMap.proj i with hL'
  have hLderiv : ∀ x, HasFDerivAt L L' x := by
    intro x
    have hproj : ∀ i : ι, HasFDerivAt (fun y : ι → ℝ => y i)
        (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ) x :=
      fun i => hasFDerivAt_apply i x
    have h := HasFDerivAt.sum (u := Finset.univ) (A := fun i (y : ι → ℝ) => w i * (y i - p i))
      (A' := fun i => w i • ContinuousLinearMap.proj i)
      (fun i _ => ((hproj i).sub_const (p i)).const_mul (w i))
    have hfun : (∑ i : ι, fun y : ι → ℝ => w i * (y i - p i)) = L := by
      funext y
      simp [hL, Finset.sum_apply]
    rw [hfun] at h
    exact h
  set f : (ι → ℝ) → ι → ℝ := fun x => x + phi (L x) • u with hf
  have hfderiv : ∀ x, HasFDerivAt f
      (ContinuousLinearMap.id ℝ (ι → ℝ) + (deriv phi (L x) • L').smulRight u) x := by
    intro x
    have h1 : HasFDerivAt (phi ∘ L) (deriv phi (L x) • L') x :=
      (hphidiff (L x)).hasDerivAt.comp_hasFDerivAt x (hLderiv x)
    exact (hasFDerivAt_id x).add (h1.smul_const u)
  have hjac : ∀ x, jac f x = 1 + deriv phi (L x) • vecMulVec u w := by
    intro x
    ext i j
    simp only [jac, Matrix.of_apply, (hfderiv x).fderiv]
    simp [hL', Matrix.one_apply, Pi.single_apply, vecMulVec_apply, eq_comm]
    ring
  have heq : f =ᶠ[𝓝 p] id := by
    have hLcont : Continuous L := hLsmooth.continuous
    have hopen : IsOpen {x : ι → ℝ | L x < δ} := isOpen_lt hLcont continuous_const
    have hpmem : p ∈ {x : ι → ℝ | L x < δ} := by
      simp [hL, hδpos]
    filter_upwards [hopen.mem_nhds hpmem] with x hx
    have hneg : L x / δ - 1 ≤ 0 := by
      have : L x / δ < 1 := (div_lt_one hδpos).mpr hx
      linarith
    simp [hf, hphi, hpsi, Real.smoothTransition.zero_of_nonpos hneg]
  refine ⟨f, ?_, ?_, heq, ?_, ?_⟩
  · exact contDiff_id.add ((hphismooth.comp hLsmooth).smul contDiff_const)
  · intro x
    rw [hjac]
    exact hS _ (hphideriv _)
  · intro k
    exact (heq.iteratedFDeriv ℝ k).eq_of_nhds
  · refine ⟨p + τ • w, hx0U, ?_⟩
    have hLx0 : L (p + τ • w) = τ * N := by
      simp only [hL, hN, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hval : phi (L (p + τ • w)) = sg := by
      simp only [hphi, hpsi, hLx0]
      have : τ * N / δ - 1 = 1 := by
        rw [hδ]
        field_simp
        norm_num
      rw [this, Real.smoothTransition.one, mul_one]
    intro h
    have h2 : phi (L (p + τ • w)) • u = 0 := by
      have := congrArg (fun y => y - (p + τ • w)) h
      simpa [hf] using this
    rw [hval] at h2
    rcases smul_eq_zero.mp h2 with h3 | h3
    · exact hsgne h3
    · exact hu h3

lemma single_ne_zero' {ι : Type} [DecidableEq ι] (i : ι) : (Pi.single i (1 : ℝ) : ι → ℝ) ≠ 0 := by
  intro h
  have := congrFun h i
  simp at this

end OMA.P_mo_492729

open OMA.P_mo_492729 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_492729.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι _ _ G u w hu hw hG U hU p hp
    refine flex_core {M | ∃ g ∈ G, (g : Matrix ι ι ℝ) = M} u w hu hw ?_ U hU p hp
    intro c hc
    obtain ⟨t, ht⟩ := exp_rank_one u w c (by linarith)
    obtain ⟨g, hg, hgt⟩ := hG t
    exact ⟨g, hg, hgt.trans ht⟩
  · intro ι _ _ hcard U hU p hp
    obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
    refine flex_core {M | M.det = 1} (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) (single_ne_zero' i)
      (single_ne_zero' j) ?_ U hU p hp
    intro c _
    show (1 + c • vecMulVec (Pi.single i (1 : ℝ)) (Pi.single j 1)).det = 1
    have h1 : 1 + c • vecMulVec (Pi.single i (1 : ℝ)) (Pi.single j 1) =
        transvection i j c := by
      ext a b
      rw [transvection, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
        Matrix.single_apply, Pi.single_apply, Pi.single_apply, smul_eq_mul]
      by_cases ha : a = i <;> by_cases hb : b = j
      · simp [ha, hb]
      · simp [ha, hb, Ne.symm hb]
      · simp [ha, hb, Ne.symm ha]
      · simp [ha, hb, Ne.symm ha]
    rw [h1, det_transvection_of_ne _ _ hij]
  · intro l _ _ _ U hU p hp
    obtain ⟨a⟩ := (inferInstance : Nonempty l)
    set u : l ⊕ l → ℝ := Pi.single (Sum.inr a) 1 with hu
    set w : l ⊕ l → ℝ := Pi.single (Sum.inl a) 1 with hw
    refine flex_core (Matrix.symplecticGroup l ℝ) u w (single_ne_zero' _) (single_ne_zero' _)
      ?_ U hU p hp
    intro c _
    set E : Matrix (l ⊕ l) (l ⊕ l) ℝ := vecMulVec u w with hE
    have hwJ : w ᵥ* J l ℝ = -u := by
      ext k
      rcases k with b | b <;>
        simp [hu, hw, vecMul, dotProduct, J, Pi.single_apply, Matrix.one_apply, eq_comm]
    have hJw : J l ℝ *ᵥ w = u := by
      ext k
      rcases k with b | b <;>
        simp [hu, hw, mulVec, dotProduct, J, Pi.single_apply, Matrix.one_apply]
    have huw : u ⬝ᵥ w = 0 := by
      simp [hu, hw, dotProduct, Pi.single_apply]
    have hEJ : E * J l ℝ = -vecMulVec u u := by
      rw [hE, vecMulVec_mul, hwJ]
      ext i j
      simp [vecMulVec_apply]
    have hJE : J l ℝ * Eᵀ = vecMulVec u u := by
      rw [hE, transpose_vecMulVec, mul_vecMulVec, hJw]
    have hEJE : E * J l ℝ * Eᵀ = 0 := by
      rw [hEJ, hE, transpose_vecMulVec, Matrix.neg_mul, vecMulVec_mul_vecMulVec, huw, zero_smul]
      ext i j
      simp
    rw [SetLike.mem_coe, SymplecticGroup.mem_iff]
    rw [transpose_add, transpose_one, transpose_smul]
    have expand : (1 + c • E) * J l ℝ * (1 + c • Eᵀ) =
        J l ℝ + c • (E * J l ℝ + J l ℝ * Eᵀ) + (c * c) • (E * J l ℝ * Eᵀ) := by
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
        smul_add, Matrix.mul_assoc]
      abel
    rw [expand, hEJE, hEJ, hJE]
    simp
