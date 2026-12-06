import OMAStatements.S_mo_168909
import Mathlib

/-!
# Disproof of `C^∞(M, A) ≅ C^∞(M) ⊗ A` for infinite-dimensional C*-algebras

Disproves `OMA.S_mo_168909.main` by taking `M = ℝ` and `A = C(I, ℂ)` where `I = Set.Icc (0 : ℝ) 1`.
- Every element in the range of `canonical 𝓘(ℝ, ℝ) ℝ A` is a finite sum of pure tensors
  `f_i ⊗ a_i`, hence all its values lie in a finite-dimensional `ℝ`-subspace
  `Submodule.span ℝ (S : Set A)` of `A`.
- On the other hand, `Φ x := fun s => Complex.exp (x * s)` is smooth (`ContDiff ℝ ∞`),
  yet `{Φ 0, Φ 1, ..., Φ N}` is `ℝ`-linearly independent for every `N : ℕ` (by evaluation at
  `s_j = j / (N + 1)` and root counting of complex polynomials at `exp s_j`), exceeding any finite
  dimension `S.card`.
-/

open scoped Manifold ContDiff TensorProduct
open OMA.S_mo_168909

namespace OMA.P_mo_168909

private abbrev UnitInt := Set.Icc (0 : ℝ) 1

private abbrev AlgA := ContinuousMap UnitInt ℂ

private noncomputable def coordFn : AlgA :=
  ⟨fun s => (s.1 : ℂ), Complex.continuous_ofReal.comp continuous_subtype_val⟩

private noncomputable def phiFun (x : ℝ) : AlgA :=
  ⟨fun s => Complex.exp ((x : ℂ) * (s.1 : ℂ)), by
    refine Complex.continuous_exp.comp ?_
    exact continuous_const.mul (Complex.continuous_ofReal.comp continuous_subtype_val)⟩

private lemma phiFun_eval (x : ℝ) (s : UnitInt) :
    phiFun x s = Complex.exp ((x : ℂ) * (s.1 : ℂ)) := rfl

private lemma complex_exp_sub_one_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.exp w - 1‖ ≤ Real.exp 1 * ‖w‖ := by
  have hderiv := fun t (_ : t ∈ Set.uIcc (0 : ℝ) 1) =>
    (Complex.hasDerivAt_exp ((t : ℂ) * w)).scomp t
      ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w)
  have hint : Continuous (fun r : ℝ => (1 * w) • Complex.exp ((r : ℂ) * w)) := by
    fun_prop
  have heq : Complex.exp w - 1 = ∫ r in (0 : ℝ)..1, w * Complex.exp ((r : ℂ) * w) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint.intervalIntegrable 0 1)
    simp at h
    simpa [intervalIntegral.integral_const_mul] using h.symm
  rw [heq]
  have hbd : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      ‖w * Complex.exp ((r : ℂ) * w)‖ ≤ Real.exp 1 * ‖w‖ := by
    intro r hr
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hr
    rw [norm_mul, Complex.norm_exp]
    have hre : ((r : ℂ) * w).re ≤ 1 := by
      calc ((r : ℂ) * w).re ≤ ‖(r : ℂ) * w‖ := Complex.re_le_norm _
        _ = |r| * ‖w‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 1 * 1 := mul_le_mul (abs_le.mpr ⟨by linarith [hr.1], hr.2⟩) hw (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc ‖w‖ * Real.exp ((r : ℂ) * w).re ≤ ‖w‖ * Real.exp 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (norm_nonneg _)
      _ = Real.exp 1 * ‖w‖ := mul_comm _ _
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (fun r hr => hbd r (Set.uIoc_subset_uIcc hr))

private lemma complex_exp_sub_one_sub_id_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.exp w - 1 - w‖ ≤ Real.exp 1 * ‖w‖ ^ 2 := by
  have hderiv := fun t (_ : t ∈ Set.uIcc (0 : ℝ) 1) =>
    (((Complex.hasDerivAt_exp ((t : ℂ) * w)).scomp t
      ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w)).sub_const 1).sub
      ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w)
  have hint : Continuous (fun r : ℝ =>
      (1 * w) • Complex.exp ((r : ℂ) * w) - 1 * w) := by
    fun_prop
  have heq : Complex.exp w - 1 - w =
      ∫ r in (0 : ℝ)..1, w * (Complex.exp ((r : ℂ) * w) - 1) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint.intervalIntegrable 0 1)
    simp at h
    rw [← h]
    congr 1
    ext r
    ring
  rw [heq]
  have hbd : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      ‖w * (Complex.exp ((r : ℂ) * w) - 1)‖ ≤ Real.exp 1 * ‖w‖ ^ 2 := by
    intro r hr
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hr
    have hnorm_rw : ‖(r : ℂ) * w‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |r| * ‖w‖ ≤ 1 * 1 :=
            mul_le_mul (abs_le.mpr ⟨by linarith [hr.1], hr.2⟩) hw (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have h1 := complex_exp_sub_one_le hnorm_rw
    have h2 : ‖(r : ℂ) * w‖ ≤ ‖w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |r| * ‖w‖ ≤ 1 * ‖w‖ :=
            mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [hr.1], hr.2⟩) (norm_nonneg _)
        _ = ‖w‖ := one_mul _
    rw [norm_mul]
    calc ‖w‖ * ‖Complex.exp ((r : ℂ) * w) - 1‖
        ≤ ‖w‖ * (Real.exp 1 * ‖(r : ℂ) * w‖) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ ≤ ‖w‖ * (Real.exp 1 * ‖w‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) (norm_nonneg _)
      _ = Real.exp 1 * ‖w‖ ^ 2 := by ring
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (fun r hr => hbd r (Set.uIoc_subset_uIcc hr))

private lemma phiFun_hasDerivAt (x : ℝ) :
    HasDerivAt phiFun (coordFn * phiFun x) x := by
  rw [hasDerivAt_iff_tendsto]
  have hbound : ∀ᶠ y in nhds x,
      ‖y - x‖⁻¹ * ‖phiFun y - phiFun x - (y - x) • (coordFn * phiFun x)‖ ≤
        (Real.exp |x| * Real.exp 1) * ‖y - x‖ := by
    filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
    have hyx : |y - x| ≤ 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hy
      exact hy.le
    have hnorm_diff : ‖phiFun y - phiFun x - (y - x) • (coordFn * phiFun x)‖ ≤
        (Real.exp |x| * Real.exp 1) * |y - x| ^ 2 := by
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun s => ?_
      have hs01 : |s.1| ≤ 1 := abs_le.mpr ⟨by linarith [s.2.1], s.2.2⟩
      have hw : ‖((y - x : ℝ) : ℂ) * (s.1 : ℂ)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        calc |y - x| * |s.1| ≤ 1 * 1 := mul_le_mul hyx hs01 (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hsub : (phiFun y - phiFun x - (y - x) • (coordFn * phiFun x)) s =
          Complex.exp ((x : ℂ) * (s.1 : ℂ)) *
            (Complex.exp (((y - x : ℝ) : ℂ) * (s.1 : ℂ)) - 1 - (((y - x : ℝ) : ℂ) * (s.1 : ℂ))) := by
        simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.mul_apply,
          phiFun_eval, coordFn, ContinuousMap.coe_mk, Complex.real_smul]
        have hexp : Complex.exp ((y : ℂ) * (s.1 : ℂ)) =
            Complex.exp ((x : ℂ) * (s.1 : ℂ)) * Complex.exp (((y - x : ℝ) : ℂ) * (s.1 : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [hexp]
        ring
      rw [hsub, norm_mul, Complex.norm_exp]
      have hxre : ((x : ℂ) * (s.1 : ℂ)).re ≤ |x| := by
        calc ((x : ℂ) * (s.1 : ℂ)).re ≤ ‖(x : ℂ) * (s.1 : ℂ)‖ := Complex.re_le_norm _
          _ = |x| * |s.1| := by
            rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left hs01 (abs_nonneg _)
          _ = |x| := mul_one _
      have h1 := Real.exp_le_exp.mpr hxre
      have h2 := complex_exp_sub_one_sub_id_le hw
      have h3 : ‖((y - x : ℝ) : ℂ) * (s.1 : ℂ)‖ ^ 2 ≤ |y - x| ^ 2 := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        have hm : |y - x| * |s.1| ≤ |y - x| := by
          calc |y - x| * |s.1| ≤ |y - x| * 1 := mul_le_mul_of_nonneg_left hs01 (abs_nonneg _)
            _ = |y - x| := mul_one _
        exact pow_le_pow_left₀ (by positivity) hm 2
      calc Real.exp ((x : ℂ) * (s.1 : ℂ)).re *
            ‖Complex.exp (((y - x : ℝ) : ℂ) * (s.1 : ℂ)) - 1 - (((y - x : ℝ) : ℂ) * (s.1 : ℂ))‖
          ≤ Real.exp |x| * (Real.exp 1 * ‖((y - x : ℝ) : ℂ) * (s.1 : ℂ)‖ ^ 2) :=
            mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
        _ ≤ Real.exp |x| * (Real.exp 1 * |y - x| ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = (Real.exp |x| * Real.exp 1) * |y - x| ^ 2 := by ring
    rw [Real.norm_eq_abs]
    by_cases h0 : |y - x| = 0
    · simp [h0]
    · have hpos : 0 < |y - x| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
      calc |y - x|⁻¹ * ‖phiFun y - phiFun x - (y - x) • (coordFn * phiFun x)‖
          ≤ |y - x|⁻¹ * ((Real.exp |x| * Real.exp 1) * |y - x| ^ 2) :=
            mul_le_mul_of_nonneg_left hnorm_diff (inv_nonneg.mpr hpos.le)
        _ = (Real.exp |x| * Real.exp 1) * |y - x| := by
            field_simp [hpos.ne']
  have htend : Filter.Tendsto (fun y : ℝ => (Real.exp |x| * Real.exp 1) * ‖y - x‖)
      (nhds x) (nhds 0) := by
    have h0 : Filter.Tendsto (fun y : ℝ => ‖y - x‖) (nhds x) (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp Filter.tendsto_id
    simpa using (tendsto_const_nhds.mul h0)
  exact squeeze_zero' (Filter.Eventually.of_forall fun y => by positivity) hbound htend

private lemma phiFun_contDiff_nat (n : ℕ) : ContDiff ℝ n phiFun := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (phiFun_hasDerivAt x).continuousAt
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun x => (phiFun_hasDerivAt x).differentiableAt, fun h => ?_, ?_⟩
    · simp at h
    · have hderiv : deriv phiFun = fun x => coordFn * phiFun x := by
        funext x
        exact (phiFun_hasDerivAt x).deriv
      rw [hderiv]
      exact contDiff_const.mul ih

private lemma phiFun_contDiff : ContDiff ℝ ∞ phiFun :=
  contDiff_infty.mpr phiFun_contDiff_nat

private lemma phiFun_linearIndependent (N : ℕ) :
    LinearIndependent ℝ (fun k : Fin (N + 1) => phiFun (k : ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let sPt : Fin (N + 1) → UnitInt := fun j =>
    ⟨(j : ℝ) / ((N : ℝ) + 1), by positivity,
      div_le_one_of_le₀ (by norm_cast; omega) (by positivity)⟩
  let z : Fin (N + 1) → ℂ := fun j => Complex.exp ((sPt j).1 : ℂ)
  have hz_inj : Function.Injective z := by
    intro i j hij
    dsimp [z] at hij
    rw [← Complex.ofReal_exp, ← Complex.ofReal_exp] at hij
    have hre := Complex.ofReal_injective hij
    have hpt := Real.exp_injective hre
    dsimp [sPt] at hpt
    have hden : ((N : ℝ) + 1) ≠ 0 := by positivity
    have hnat : (i : ℝ) = (j : ℝ) := (div_left_inj' hden).mp hpt
    exact Fin.ext (Nat.cast_injective hnat)
  let P : Polynomial ℂ :=
    ∑ k : Fin (N + 1), Polynomial.C (c k : ℂ) * Polynomial.X ^ k.val
  have hdeg : P.natDegree ≤ N := by
    refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_)
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ k.isLt)
  have heval : ∀ j : Fin (N + 1), P.IsRoot (z j) := by
    intro j
    have h0 := congr_arg (fun f : AlgA => f (sPt j)) hc
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
      ContinuousMap.zero_apply] at h0
    rw [Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [← h0]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [phiFun_eval, Complex.real_smul]
    dsimp [z]
    rw [← Complex.exp_nat_mul]
  have hP0 : P = 0 := by
    by_contra hne
    have hsub : Finset.univ.image z ⊆ P.roots.toFinset := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (heval j))
    have hcard1 : (Finset.univ.image z).card = N + 1 := by
      rw [Finset.card_image_of_injective _ hz_inj, Finset.card_fin]
    have hcard2 : P.roots.toFinset.card ≤ N :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hdeg)
    have hle := Finset.card_le_card hsub
    omega
  intro k
  have hcoeff := congr_arg (fun q : Polynomial ℂ => q.coeff k.val) hP0
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single k] at hcoeff
  · simp only [↓reduceIte] at hcoeff
    exact Complex.ofReal_eq_zero.mp hcoeff
  · intro i _ hik
    have hval : k.val ≠ i.val := fun h => hik (Fin.ext h.symm)
    simp [hval]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

private lemma canonical_range_finite_span
    (t : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ), ℝ⟯ ⊗[ℝ] AlgA) :
    ∃ S : Finset AlgA, ∀ x : ℝ,
      (canonical (𝓘(ℝ, ℝ)) ℝ AlgA t) x ∈ Submodule.span ℝ (S : Set AlgA) := by
  classical
  induction t using TensorProduct.induction_on with
  | zero =>
    refine ⟨∅, fun x => ?_⟩
    simp
  | tmul f a =>
    refine ⟨{a}, fun x => ?_⟩
    simp only [canonical, TensorProduct.lift.tmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_singleton_self a)))
  | add t₁ t₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨S₁, h₁⟩
    rcases ih₂ with ⟨S₂, h₂⟩
    refine ⟨S₁ ∪ S₂, fun x => ?_⟩
    have hsub₁ : Submodule.span ℝ (S₁ : Set AlgA) ≤ Submodule.span ℝ ((S₁ ∪ S₂ : Finset AlgA) : Set AlgA) :=
      Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_left)
    have hsub₂ : Submodule.span ℝ (S₂ : Set AlgA) ≤ Submodule.span ℝ ((S₁ ∪ S₂ : Finset AlgA) : Set AlgA) :=
      Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_right)
    have hadd : (canonical (𝓘(ℝ, ℝ)) ℝ AlgA (t₁ + t₂)) x =
        (canonical (𝓘(ℝ, ℝ)) ℝ AlgA t₁) x + (canonical (𝓘(ℝ, ℝ)) ℝ AlgA t₂) x := by
      rw [map_add]
      rfl
    rw [hadd]
    exact Submodule.add_mem _ (hsub₁ (h₁ x)) (hsub₂ (h₂ x))

end OMA.P_mo_168909

open OMA.S_mo_168909 OMA.P_mo_168909 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168909.main) := by
  intro h
  have hbij := h ℝ ℝ (𝓘(ℝ, ℝ)) ℝ AlgA
  let phiSmooth : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, AlgA), AlgA⟯ :=
    ⟨phiFun, phiFun_contDiff.contMDiff⟩
  obtain ⟨t, ht⟩ := hbij.surjective phiSmooth
  obtain ⟨S, hS⟩ := canonical_range_finite_span t
  let N := S.card
  have hli := phiFun_linearIndependent N
  have hle_span :
      Submodule.span ℝ (Set.range (fun k : Fin (N + 1) => phiFun (k : ℝ))) ≤
        Submodule.span ℝ (S : Set AlgA) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hk := hS (k : ℝ)
    rw [ht] at hk
    exact hk
  have hfin1 : Module.finrank ℝ
      (Submodule.span ℝ (Set.range (fun k : Fin (N + 1) => phiFun (k : ℝ)))) = N + 1 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hfin2 : Module.finrank ℝ (Submodule.span ℝ (S : Set AlgA)) ≤ N :=
    (finrank_span_le_card (S : Set AlgA)).trans (by simp [N])
  have hmono : Module.finrank ℝ
      (Submodule.span ℝ (Set.range (fun k : Fin (N + 1) => phiFun (k : ℝ)))) ≤
      Module.finrank ℝ (Submodule.span ℝ (S : Set AlgA)) :=
    Submodule.finrank_mono hle_span
  omega
