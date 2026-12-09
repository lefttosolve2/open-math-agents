import OMAStatements.S_mo_140202

open OMA.S_mo_140202

theorem mo140202_mulMem (m : ℕ → ℂ) (C : ℝ) (hm : ∀ i, ‖m i‖ ≤ C) (y : L2) :
    Memℓp (fun i => m i * y i) 2 := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hm 0)
  refine Memℓp.mono' (lp.memℓp ((C : ℂ) • y)) (fun i => ?_)
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (hm i) (norm_nonneg _)

noncomputable def mo140202_mulLin (m : ℕ → ℂ) (C : ℝ) (hm : ∀ i, ‖m i‖ ≤ C) : L2 →ₗ[ℂ] L2 where
  toFun := fun y => ⟨fun i => m i * y i, mo140202_mulMem m C hm y⟩
  map_add' := fun x y => by
    refine lp.ext (funext fun i => ?_)
    simp only [lp.coeFn_add, Pi.add_apply, mul_add]
  map_smul' := fun c x => by
    refine lp.ext (funext fun i => ?_)
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem mo140202_mulLin_bound (m : ℕ → ℂ) (C : ℝ) (hm : ∀ i, ‖m i‖ ≤ C) (y : L2) :
    ‖mo140202_mulLin m C hm y‖ ≤ C * ‖y‖ := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hm 0)
  refine le_trans (lp.norm_mono (p := 2) (by norm_num) (y := ((C : ℂ) • y : L2))
    (fun i => ?_)) ?_
  · simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hC]
    show ‖m i * y i‖ ≤ C * ‖y i‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hm i) (norm_nonneg _)
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hC]

noncomputable def mo140202_mulL (m : ℕ → ℂ) (C : ℝ) (hm : ∀ i, ‖m i‖ ≤ C) : L2 →L[ℂ] L2 :=
  LinearMap.mkContinuous (mo140202_mulLin m C hm) C (mo140202_mulLin_bound m C hm)

theorem mo140202_mulL_norm (m : ℕ → ℂ) (C : ℝ) (hm : ∀ i, ‖m i‖ ≤ C) (y : L2) :
    ‖mo140202_mulL m C hm y‖ ≤ C * ‖y‖ := mo140202_mulLin_bound m C hm y

theorem mo140202_mulL_apply (m : ℕ → ℂ) (C : ℝ) (hm : ∀ i, ‖m i‖ ≤ C) (y : L2) (i : ℕ) :
    mo140202_mulL m C hm y i = m i * y i := rfl

theorem mo140202_normLower (E : ℕ → ℝ) (c : ℝ) (i : ℕ) :
    |c| ≤ ‖((E i : ℂ) + c * Complex.I)‖ ∧ |E i| ≤ ‖((E i : ℂ) + c * Complex.I)‖ := by
  constructor
  · have := Complex.abs_im_le_norm ((E i : ℂ) + c * Complex.I)
    simpa using this
  · have := Complex.abs_re_le_norm ((E i : ℂ) + c * Complex.I)
    simpa using this

theorem mo140202_ne (E : ℕ → ℝ) (c : ℝ) (hc : c ≠ 0) (i : ℕ) :
    ((E i : ℂ) + c * Complex.I) ≠ 0 := by
  intro h
  have := (mo140202_normLower E c i).1
  rw [h, norm_zero] at this
  exact hc (abs_nonpos_iff.mp this)

theorem mo140202_rBound (E : ℕ → ℝ) (c : ℝ) (hc : c ≠ 0) (i : ℕ) :
    ‖((E i : ℂ) + c * Complex.I)⁻¹‖ ≤ 1 / |c| := by
  rw [norm_inv, one_div]
  exact inv_anti₀ (abs_pos.mpr hc) (mo140202_normLower E c i).1

theorem mo140202_sBound (E : ℕ → ℝ) (c : ℝ) (hc : c ≠ 0) (i : ℕ) :
    ‖(E i : ℂ) * ((E i : ℂ) + c * Complex.I)⁻¹‖ ≤ 1 := by
  have hpos : 0 < ‖((E i : ℂ) + c * Complex.I)‖ := norm_pos_iff.mpr (mo140202_ne E c hc i)
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, ← div_eq_mul_inv]
  exact (div_le_one hpos).2 (mo140202_normLower E c i).2

noncomputable def mo140202_R (E : ℕ → ℝ) (c : ℝ) (hc : c ≠ 0) : L2 →L[ℂ] L2 :=
  mo140202_mulL (fun i => ((E i : ℂ) + c * Complex.I)⁻¹) (1 / |c|) (mo140202_rBound E c hc)

noncomputable def mo140202_S (E : ℕ → ℝ) (c : ℝ) (hc : c ≠ 0) : L2 →L[ℂ] L2 :=
  mo140202_mulL (fun i => (E i : ℂ) * ((E i : ℂ) + c * Complex.I)⁻¹) 1 (mo140202_sBound E c hc)

theorem mo140202_R_mem (E : ℕ → ℝ) (c : ℝ) (hc : c ≠ 0) (y : L2) :
    mo140202_R E c hc y ∈ dom E := by
  have h : (fun i => (E i : ℂ) * (mo140202_R E c hc y) i) = fun i => mo140202_S E c hc y i := by
    funext i
    simp only [mo140202_R, mo140202_S, mo140202_mulL_apply]
    ring
  show Memℓp (fun i => (E i : ℂ) * (mo140202_R E c hc y) i) 2
  rw [h]
  exact lp.memℓp (mo140202_S E c hc y)

noncomputable def mo140202_Rd (E : ℕ → ℝ) (c : ℝ) (hc : c ≠ 0) : L2 →ₗ[ℂ] dom E :=
  (mo140202_R E c hc : L2 →ₗ[ℂ] L2).codRestrict (dom E) (mo140202_R_mem E c hc)

theorem mo140202_Rd_coe (E : ℕ → ℝ) (c : ℝ) (hc : c ≠ 0) (y : L2) :
    ((mo140202_Rd E c hc y : dom E) : L2) = mo140202_R E c hc y := rfl

theorem mo140202_H0_Rd (E : ℕ → ℝ) (c : ℝ) (hc : c ≠ 0) (y : L2) :
    H0 E (mo140202_Rd E c hc y) = mo140202_S E c hc y := by
  refine lp.ext (funext fun i => ?_)
  show (E i : ℂ) * (mo140202_R E c hc y) i = (mo140202_S E c hc y) i
  simp only [mo140202_R, mo140202_S, mo140202_mulL_apply]
  ring

theorem mo140202_resolvent (E : ℕ → ℝ) (c : ℝ) (hc : c ≠ 0) (y : L2) :
    H0 E (mo140202_Rd E c hc y) + ((c : ℂ) * Complex.I) • ((mo140202_Rd E c hc y : dom E) : L2)
      = y := by
  rw [mo140202_H0_Rd, mo140202_Rd_coe]
  refine lp.ext (funext fun i => ?_)
  simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    mo140202_R, mo140202_S, mo140202_mulL_apply]
  have h := mo140202_ne E c hc i
  field_simp

theorem mo140202_surj (E : ℕ → ℝ) (V : dom E →ₗ[ℂ] L2) (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hb : 0 ≤ b) (hV : ∀ x : dom E, ‖V x‖ ≤ a * ‖H0 E x‖ + b * ‖(x : L2)‖)
    (c : ℝ) (hc : c ≠ 0) (hcb : b ≤ (1 - a) / 2 * |c|) (z : L2) :
    ∃ x : dom E, H0 E x + V x + ((c : ℂ) * Complex.I) • (x : L2) = z := by
  have hcpos : 0 < |c| := abs_pos.mpr hc
  have hbound : ∀ y : L2, ‖V (mo140202_Rd E c hc y)‖ ≤ (1 + a) / 2 * ‖y‖ := by
    intro y
    have h1 := hV (mo140202_Rd E c hc y)
    rw [mo140202_H0_Rd, mo140202_Rd_coe] at h1
    have h2 : ‖mo140202_S E c hc y‖ ≤ 1 * ‖y‖ :=
      mo140202_mulL_norm _ 1 (mo140202_sBound E c hc) y
    have h3 : ‖mo140202_R E c hc y‖ ≤ 1 / |c| * ‖y‖ :=
      mo140202_mulL_norm _ _ (mo140202_rBound E c hc) y
    have h4 : b * (1 / |c|) ≤ (1 - a) / 2 := by
      rw [mul_one_div, div_le_iff₀ hcpos]
      exact hcb
    have h5 : a * ‖mo140202_S E c hc y‖ + b * ‖mo140202_R E c hc y‖
        ≤ a * (1 * ‖y‖) + b * (1 / |c| * ‖y‖) := by gcongr
    have h6 : 0 ≤ ‖y‖ := norm_nonneg y
    nlinarith
  set K : L2 →L[ℂ] L2 :=
    LinearMap.mkContinuous (V.comp (mo140202_Rd E c hc)) ((1 + a) / 2) hbound with hK
  have hKn : ‖K‖ ≤ (1 + a) / 2 := LinearMap.mkContinuous_norm_le _ (by linarith) _
  have hKy : ∀ y, K y = V (mo140202_Rd E c hc y) := fun y => rfl
  have hn : ‖-K‖ < 1 := by
    rw [norm_neg]
    linarith
  have hu' : (1 + K) * ((Units.oneSub (-K) hn)⁻¹ : (L2 →L[ℂ] L2)ˣ).val = 1 := by
    simp [Units.val_oneSub]
  have hz : (1 + K) (((Units.oneSub (-K) hn)⁻¹ : (L2 →L[ℂ] L2)ˣ).val z) = z := by
    have := congrArg (fun T : L2 →L[ℂ] L2 => T z) hu'
    simpa using this
  set y : L2 := ((Units.oneSub (-K) hn)⁻¹ : (L2 →L[ℂ] L2)ˣ).val z with hy
  refine ⟨mo140202_Rd E c hc y, ?_⟩
  rw [add_right_comm, mo140202_resolvent, ← hKy]
  simpa using hz

theorem mo140202_H0_symm (E : ℕ → ℝ) (x y : dom E) :
    inner ℂ (H0 E x) (y : L2) = inner ℂ (x : L2) (H0 E y) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr (fun i => ?_)
  show inner ℂ ((E i : ℂ) * (x : L2) i) ((y : L2) i) =
    inner ℂ ((x : L2) i) ((E i : ℂ) * (y : L2) i)
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem mo140202_single_mem (E : ℕ → ℝ) (i : ℕ) (a : ℂ) : (lp.single 2 i a : L2) ∈ dom E := by
  show Memℓp (fun j => (E j : ℂ) * (lp.single 2 i a : L2) j) 2
  have : (fun j => (E j : ℂ) * (lp.single 2 i a : L2) j) =
      ⇑(lp.single 2 i ((E i : ℂ) * a) : L2) := by
    funext j
    simp only [lp.single_apply, Pi.single_apply]
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  rw [this]
  exact lp.memℓp _

theorem mo140202_dense (E : ℕ → ℝ) : Dense ((dom E : Submodule ℂ L2) : Set L2) := by
  intro f
  have h : HasSum (fun i : ℕ => (lp.single 2 i (f i) : L2)) f :=
    lp.hasSum_single ENNReal.ofNat_ne_top f
  refine mem_closure_of_tendsto h (Filter.Eventually.of_forall fun s => ?_)
  exact Submodule.sum_mem _ (fun i _ => mo140202_single_mem E i (f i))

theorem OMA.solution : type_of% @OMA.S_mo_140202.main := by
  intro E V a b ha0 ha1 hb hV hsym
  set T : L2 →ₗ.[ℂ] L2 := LinearPMap.mk (dom E) (H0 E + V) with hT
  have hdense : Dense (T.domain : Set L2) := mo140202_dense E
  have hsymm : T.IsFormalAdjoint T := by
    intro x y
    have h1 : T x = H0 E x + V x := rfl
    have h2 : T y = H0 E y + V y := rfl
    rw [h1, h2, inner_add_left, inner_add_right, mo140202_H0_symm, hsym]
  have hle : T ≤ LinearPMap.adjoint T := hsymm.le_adjoint hdense
  have hadj := LinearPMap.adjoint_isFormalAdjoint hdense
  set c0 : ℝ := 2 * b / (1 - a) + 1 with hc0
  have hc0pos : 0 < c0 := by
    have : 0 ≤ 2 * b / (1 - a) := div_nonneg (by linarith) (by linarith)
    linarith
  have hcb : b ≤ (1 - a) / 2 * |c0| := by
    rw [abs_of_pos hc0pos, hc0]
    have h1a : (1 - a) ≠ 0 := by linarith
    have : (1 - a) / 2 * (2 * b / (1 - a) + 1) = b + (1 - a) / 2 := by
      field_simp
    rw [this]
    linarith
  have hcb' : b ≤ (1 - a) / 2 * |-c0| := by
    rw [abs_neg]
    exact hcb
  have hdom : (LinearPMap.adjoint T).domain ≤ T.domain := by
    intro y hy
    set w : L2 := (LinearPMap.adjoint T) ⟨y, hy⟩ with hw
    obtain ⟨x, hx⟩ := mo140202_surj E V a b ha0 ha1 hb hV c0 hc0pos.ne' hcb
      (w + ((c0 : ℂ) * Complex.I) • y)
    obtain ⟨v, hv⟩ := mo140202_surj E V a b ha0 ha1 hb hV (-c0) (neg_ne_zero.mpr hc0pos.ne') hcb'
      (y - (x : L2))
    have hTx : T x = H0 E x + V x := rfl
    have hTv : T v = H0 E v + V v := rfl
    have e1 : inner ℂ (T v) y = inner ℂ (v : L2) w := by
      have := hadj ⟨y, hy⟩ v
      rw [← inner_conj_symm (T v) y, ← this, inner_conj_symm]
    have e2 : inner ℂ (T v) (x : L2) = inner ℂ (v : L2) (T x) := hsymm v x
    have e3 : T x + ((c0 : ℂ) * Complex.I) • (x : L2) = w + ((c0 : ℂ) * Complex.I) • y := by
      rw [hTx]
      exact hx
    have e4 : T v + (((-c0 : ℝ) : ℂ) * Complex.I) • (v : L2) = y - (x : L2) := by
      rw [hTv]
      exact hv
    have e5 : inner ℂ (y - (x : L2)) (y - (x : L2)) = 0 := by
      have key : inner ℂ (T v + (((-c0 : ℝ) : ℂ) * Complex.I) • (v : L2)) (y - (x : L2)) = 0 := by
        have e6 : inner ℂ (v : L2) (w - T x + ((c0 : ℂ) * Complex.I) • (y - (x : L2))) = 0 := by
          have : w - T x + ((c0 : ℂ) * Complex.I) • (y - (x : L2)) = 0 := by
            rw [smul_sub]
            calc w - T x + (((c0 : ℂ) * Complex.I) • y - ((c0 : ℂ) * Complex.I) • (x : L2))
                = (w + ((c0 : ℂ) * Complex.I) • y) - (T x + ((c0 : ℂ) * Complex.I) • (x : L2)) := by
                  abel
              _ = 0 := by rw [e3]; exact sub_self _
          rw [this, inner_zero_right]
        simp only [inner_add_right, inner_sub_right, inner_smul_right] at e6
        rw [inner_add_left, inner_smul_left, inner_sub_right, e1, e2, inner_sub_right]
        simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
        linear_combination e6
      rw [e4] at key
      exact key
    have : y - (x : L2) = 0 := inner_self_eq_zero.mp e5
    have hyx : y = (x : L2) := sub_eq_zero.mp this
    rw [hyx]
    exact x.2
  have heq : T = LinearPMap.adjoint T := LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 hdom)
  exact heq.symm
