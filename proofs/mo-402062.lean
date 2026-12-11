import OMAStatements.S_mo_402062
import Mathlib

/-!
Write `a n = (D . push^n D).re`. Pushforward preserves nef classes (adjointness and
`pull_effective`), and a nef class pairs to a nonnegative real with every class in the
closure of the effective set, in particular with every nef class. Since `D ± b i` are nef,
`|b i . y| ≤ (D . y).re` for nef `y`; as the pairing is an isomorphism and the space is
finite dimensional this gives `‖y‖ ≤ C (D . y).re` for nef `y`. Applied to
`push^n (D ± b i)` and `push^n D` it gives `‖push^n‖ ≤ C' a n`, while trivially
`a n ≤ C'' ‖push^n‖`. Gelfand's formula and `C ^ (1 / n) → 1` conclude by squeezing.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_402062.main := by
  intro E ι _ _ _ _ _ basis J eff push pull D hsym hadj hpe hcl0 hD hpert
  have hN : ∀ x, OMA.S_mo_402062.Nef J.toContinuousLinearMap eff x →
      ∀ c ∈ eff, 0 ≤ (J x c).re ∧ (J x c).im = 0 := fun x h => h
  have hN' : ∀ x, (∀ c ∈ eff, 0 ≤ (J x c).re ∧ (J x c).im = 0) →
      OMA.S_mo_402062.Nef J.toContinuousLinearMap eff x := fun x h => h
  have hcl : ∀ x, OMA.S_mo_402062.Nef J.toContinuousLinearMap eff x →
      ∀ z ∈ closure eff, 0 ≤ (J x z).re ∧ (J x z).im = 0 := by
    intro x hx
    have hre : Continuous fun z : E => (J x z).re := Complex.continuous_re.comp (J x).continuous
    have him : Continuous fun z : E => (J x z).im := Complex.continuous_im.comp (J x).continuous
    have hclosed : IsClosed {z : E | 0 ≤ (J x z).re ∧ (J x z).im = 0} :=
      (isClosed_le continuous_const hre).inter (isClosed_eq him continuous_const)
    exact closure_minimal (fun c hc => hN x hx c hc) hclosed
  have hpush : ∀ x, OMA.S_mo_402062.Nef J.toContinuousLinearMap eff x →
      OMA.S_mo_402062.Nef J.toContinuousLinearMap eff (push x) := by
    intro x hx
    refine hN' _ (fun c hc => ?_)
    rw [hadj x c]
    exact hN x hx (pull c) (hpe hc)
  have hpushn : ∀ (n : ℕ) (x : E), OMA.S_mo_402062.Nef J.toContinuousLinearMap eff x →
      OMA.S_mo_402062.Nef J.toContinuousLinearMap eff ((push ^ n) x) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [pow_zero]
      exact hx
    | succ n ih =>
      intro x hx
      rw [pow_succ']
      exact hpush _ (ih x hx)
  have hb : ∀ y, OMA.S_mo_402062.Nef J.toContinuousLinearMap eff y →
      ∀ i, ‖J (basis i) y‖ ≤ (J D y).re := by
    intro y hy i
    have hyc : y ∈ closure eff := hcl0 hy
    have p := hcl _ (hpert i).1 y hyc
    have m := hcl _ (hpert i).2 y hyc
    have e1 : J (D + basis i) y = J D y + J (basis i) y := by simp
    have e2 : J (D - basis i) y = J D y - J (basis i) y := by simp
    rw [e1, Complex.add_re, Complex.add_im] at p
    rw [e2, Complex.sub_re, Complex.sub_im] at m
    have him : (J (basis i) y).im = 0 := by linarith [p.2, m.2]
    have h1 := Complex.norm_le_abs_re_add_abs_im (J (basis i) y)
    rw [him, abs_zero, add_zero] at h1
    exact h1.trans (abs_le.mpr ⟨by linarith [p.1], by linarith [m.1]⟩)
  have hfd : FiniteDimensional ℂ E := Module.Finite.of_basis basis
  obtain ⟨κ, hκ0, hK⟩ : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ i x, ‖basis.repr x i‖ ≤ κ * ‖x‖ := by
    refine ⟨∑ i, ‖LinearMap.toContinuousLinearMap (basis.coord i)‖,
      Finset.sum_nonneg (fun i _ => norm_nonneg _), ?_⟩
    intro i x
    have h1 := (LinearMap.toContinuousLinearMap (basis.coord i)).le_opNorm x
    rw [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
    exact Finset.single_le_sum
      (f := fun j => ‖LinearMap.toContinuousLinearMap (basis.coord j)‖)
      (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  obtain ⟨c0, hc0, hL⟩ : ∃ c0 : ℝ, 0 ≤ c0 ∧
      ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] (φ : E →L[ℂ] F) (m : ℝ),
      (∀ i, ‖φ (basis i)‖ ≤ m) → ∀ x, ‖φ x‖ ≤ c0 * m * ‖x‖ := by
    refine ⟨(Fintype.card ι : ℝ) * κ, mul_nonneg (Nat.cast_nonneg _) hκ0, ?_⟩
    intro F _ _ φ m h x
    have hx := congrArg φ (basis.sum_repr x).symm
    rw [map_sum] at hx
    simp only [map_smul] at hx
    rw [hx]
    calc ‖∑ i, basis.repr x i • φ (basis i)‖
        ≤ ∑ i, ‖basis.repr x i • φ (basis i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ι, κ * ‖x‖ * m := Finset.sum_le_sum (fun i _ => by
          rw [norm_smul]
          exact mul_le_mul (hK i x) (h i) (norm_nonneg _) (mul_nonneg hκ0 (norm_nonneg x)))
      _ = (Fintype.card ι : ℝ) * κ * m * ‖x‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  obtain ⟨S, hS0, hS⟩ : ∃ S : ℝ, 0 ≤ S ∧ ∀ φ : E →L[ℂ] ℂ, ‖J.symm φ‖ ≤ S * ‖φ‖ :=
    ⟨‖(J.symm : (E →L[ℂ] ℂ) →L[ℂ] E)‖,
      ContinuousLinearMap.opNorm_nonneg (J.symm : (E →L[ℂ] ℂ) →L[ℂ] E),
      fun φ => ContinuousLinearMap.le_opNorm (J.symm : (E →L[ℂ] ℂ) →L[ℂ] E) φ⟩
  obtain ⟨C₁, hC₁, hnorm⟩ : ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ y, OMA.S_mo_402062.Nef J.toContinuousLinearMap eff y → ‖y‖ ≤ C₁ * (J D y).re := by
    refine ⟨S * c0, mul_nonneg hS0 hc0, ?_⟩
    intro y hy
    have h0 := (hcl D hD y (hcl0 hy)).1
    have h1 : ‖J y‖ ≤ c0 * (J D y).re := by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc0 h0)
        (hL ℂ (J y) _ (fun i => ?_))
      rw [hsym y (basis i)]
      exact hb y hy i
    have h2 := hS (J y)
    rw [ContinuousLinearEquiv.symm_apply_apply] at h2
    calc ‖y‖ ≤ S * (c0 * (J D y).re) := h2.trans (mul_le_mul_of_nonneg_left h1 hS0)
      _ = S * c0 * (J D y).re := by ring
  have han : ∀ n : ℕ, 0 ≤ (J D ((push ^ n) D)).re := fun n =>
    (hcl D hD _ (hcl0 (hpushn n D hD))).1
  have hbn : ∀ (n : ℕ) (i : ι),
      ‖(push ^ n) (basis i)‖ ≤ 3 * C₁ * (J D ((push ^ n) D)).re := by
    intro n i
    have n1 := hnorm _ (hpushn n _ (hpert i).1)
    have n2 := hnorm _ (hpushn n D hD)
    have n3 := (hcl D hD _ (hcl0 (hpushn n _ (hpert i).2))).1
    rw [map_add, map_add, Complex.add_re] at n1
    rw [map_sub, map_sub, Complex.sub_re] at n3
    have h4 : ‖(push ^ n) (basis i)‖ ≤
        ‖(push ^ n) D + (push ^ n) (basis i)‖ + ‖(push ^ n) D‖ := by
      have h5 := norm_sub_le ((push ^ n) D + (push ^ n) (basis i)) ((push ^ n) D)
      rw [add_sub_cancel_left] at h5
      exact h5
    nlinarith [mul_nonneg hC₁ n3]
  have hC₂ : 0 < c0 * (3 * C₁) + 1 := by
    have h := mul_nonneg hc0 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hC₁)
    linarith
  have hlo : ∀ n : ℕ, (c0 * (3 * C₁) + 1)⁻¹ * ‖push ^ n‖ ≤ (J D ((push ^ n) D)).re := by
    intro n
    have h1 : ‖push ^ n‖ ≤ c0 * (3 * C₁ * (J D ((push ^ n) D)).re) :=
      ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg hc0 (mul_nonneg (mul_nonneg (by norm_num) hC₁) (han n)))
        (hL E (push ^ n) _ (hbn n))
    rw [inv_mul_le_iff₀ hC₂]
    nlinarith [han n]
  have hC₃ : 0 < ‖J D‖ * ‖D‖ + 1 := by positivity
  have hhi : ∀ n : ℕ, (J D ((push ^ n) D)).re ≤ (‖J D‖ * ‖D‖ + 1) * ‖push ^ n‖ := by
    intro n
    have h1 := Complex.re_le_norm (J D ((push ^ n) D))
    have h2 := (J D).le_opNorm ((push ^ n) D)
    have h3 := (push ^ n).le_opNorm D
    have h4 : ‖J D‖ * ‖(push ^ n) D‖ ≤ ‖J D‖ * (‖push ^ n‖ * ‖D‖) :=
      mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    nlinarith [norm_nonneg (push ^ n)]
  have hR : spectralRadius ℂ push ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (spectrum.spectralRadius_le_nnnorm push)
  have hG : Tendsto (fun n : ℕ => ‖push ^ n‖ ^ (1 / (n : ℝ))) atTop
      (𝓝 (spectralRadius ℂ push).toReal) := by
    have h1 := (ENNReal.tendsto_toReal hR).comp
      (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius push)
    refine h1.congr (fun n => ?_)
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)
  have hC : ∀ C : ℝ, 0 < C → Tendsto (fun n : ℕ => C ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    intro C hCpos
    have h : Tendsto (fun n : ℕ => C ^ (1 / (n : ℝ))) atTop (𝓝 (C ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow (a := C) (b := 0) hCpos.ne').tendsto.comp
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [Real.rpow_zero] at h
    exact h
  have hlow : Tendsto (fun n : ℕ => ((c0 * (3 * C₁) + 1)⁻¹ * ‖push ^ n‖) ^ (1 / (n : ℝ)))
      atTop (𝓝 (spectralRadius ℂ push).toReal) := by
    have h := (hC _ (inv_pos.mpr hC₂)).mul hG
    rw [one_mul] at h
    refine h.congr (fun n => ?_)
    exact (Real.mul_rpow (inv_pos.mpr hC₂).le (norm_nonneg _)).symm
  have hup : Tendsto (fun n : ℕ => ((‖J D‖ * ‖D‖ + 1) * ‖push ^ n‖) ^ (1 / (n : ℝ)))
      atTop (𝓝 (spectralRadius ℂ push).toReal) := by
    have h := (hC _ hC₃).mul hG
    rw [one_mul] at h
    refine h.congr (fun n => ?_)
    exact (Real.mul_rpow hC₃.le (norm_nonneg _)).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun n => ?_) (fun n => ?_)
  · exact Real.rpow_le_rpow (mul_nonneg (inv_pos.mpr hC₂).le (norm_nonneg _)) (hlo n)
      (by positivity)
  · exact Real.rpow_le_rpow (han n) (hhi n) (by positivity)
