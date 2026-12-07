import OMAStatements.S_mo_386527
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Disproof of MathOverflow 386527

We disprove bounded-operator norm convergence `lim_{α ↓ 0} Q(α) = 0` for
`Q(α) = (Z(α) - 1) / (Z(α) + 1)`, `Z(α) = T₁(α) S₂ T₁(α)`, where `S_t = e^{-t Δ}` is the
backward Dirichlet heat semigroup and `T_t(α) = e^{t (Δ + α cos x)}` is the perturbed Dirichlet
heat semigroup. On `I = [0, π]`:

1. The Dirichlet sine modes `e_k(x) = √(2/π) sin((k + 1) x)` (`λ_k = (k + 1)²`) form a complete
   Hilbert basis of `L²([0, π])` (proved via Chebyshev-cosine reduction and Stone–Weierstrass),
   and multiplication by `cos x` acts tridiagonally with nonnegative entries `1/2` on `{e_k}`.
2. The Dyson series `T_t(α) = ∑_{n ≥ 0} D_n(α, t)` yields the strongly continuous self-adjoint
   semigroup `e^{t (Δ + α cos x)}` satisfying `IsPerturbedHeatSemigroup 0 π α`, and orthogonal
   projection onto the closed graph of `S₁ T₁(α)` in `L²([0, π]) ⊕₂ ℓ²(ℕ)` yields the unique
   bounded resolvent `R(α) = (Z(α) + 1)⁻¹` and `Q(α) = 1 - 2 R(α)` satisfying
   `IsRegularizedOperator 0 π (T₁(α)) (Q(α))`.
3. For every `α > 0`, every Dyson term satisfies `⟨e_k, D_n(α, t) e_0⟩ ≥ 0` (`t ≥ 0`), and
   inductive Duhamel integration on `[1/2, 1]` yields
   `⟨e_k, T₁(α) e_0⟩ ≥ e^{-1/2} e^{-(k + 1)² / 2} (α / 4)^k / k!`,
   so `e^{2 λ_k} ⟨e_k, T₁(α) e_0⟩² ≥ 1` for all sufficiently large `k` and `T₁(α) e_0 ∉ Dom(S₁)`.
   Consequently `R(α)` is never surjective and `‖Q(α)‖ ≥ 1` for every `α > 0`, refuting
   `lim_{α ↓ 0} Q(α) = 0`.
-/

namespace MO386527

open MeasureTheory Filter Topology Set ContinuousLinearMap OMA.S_mo_386527

noncomputable section

private abbrev I0 : Set ℝ := Icc 0 Real.pi
private abbrev μ0 : Measure ℝ := volume.restrict I0
private abbrev H0 : Type := IntervalL2 0 Real.pi
private abbrev ℓ2 : Type := lp (fun _ : ℕ => ℝ) 2

private lemma lam_eq (k : ℕ) : dirichletEigenvalue 0 Real.pi k = ((k + 1 : ℕ) : ℝ) ^ 2 := by
  unfold dirichletEigenvalue
  rw [sub_zero, mul_div_cancel_right₀ _ Real.pi_ne_zero]

private lemma lam_pos (k : ℕ) : 0 < dirichletEigenvalue 0 Real.pi k := by
  rw [lam_eq]; positivity

private lemma efun_eq (k : ℕ) (x : ℝ) :
    dirichletEigenfun 0 Real.pi k x =
      Real.sqrt (2 / Real.pi) * Real.sin (((k + 1 : ℕ) : ℝ) * x) := by
  unfold dirichletEigenfun
  rw [sub_zero, sub_zero, mul_right_comm, mul_div_cancel_right₀ _ Real.pi_ne_zero]

private lemma efun_cont (k : ℕ) : Continuous (dirichletEigenfun 0 Real.pi k) :=
  (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id'))).congr
    fun x => (efun_eq k x).symm

private lemma memLp_of_cont_I0 {f : ℝ → ℝ} (hf : Continuous f) : MemLp f 2 μ0 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_Icc).mono hC)

private def eVec (k : ℕ) : H0 :=
  (memLp_of_cont_I0 (efun_cont k)).toLp (dirichletEigenfun 0 Real.pi k)

private lemma eVec_isBasis : IsDirichletEigenbasis 0 Real.pi eVec :=
  fun k => MemLp.coeFn_toLp (memLp_of_cont_I0 (efun_cont k))

private lemma integral_I0_eq_interval {f : ℝ → ℝ} :
    ∫ x in I0, f x = ∫ x in (0 : ℝ)..Real.pi, f x := by
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Icc_eq_integral_Ioc]

private lemma integral_cos_int_mul (m : ℤ) :
    ∫ x in (0 : ℝ)..Real.pi, Real.cos ((m : ℝ) * x) = if m = 0 then Real.pi else 0 := by
  split_ifs with hm
  · subst hm; simp
  · have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hd : ∀ x ∈ uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun y : ℝ => Real.sin ((m : ℝ) * y) / (m : ℝ))
          (Real.cos ((m : ℝ) * x)) x := fun x _ => by
      have h1 := HasDerivAt.comp x (Real.hasDerivAt_sin ((m : ℝ) * x))
        ((hasDerivAt_id' x).const_mul (m : ℝ))
      exact (h1.div_const (m : ℝ)).congr_deriv (by field_simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id')).intervalIntegrable _ _)]
    simp [Real.sin_int_mul_pi]

private lemma orthonormal_eVec : Orthonormal ℝ eVec := by
  rw [orthonormal_iff_ite]
  intro j k
  rw [L2.inner_def]
  have hae : ∀ᵐ x ∂μ0, inner ℝ (eVec j x) (eVec k x) =
      (2 / Real.pi) * (Real.sin (((j + 1 : ℕ) : ℝ) * x) *
        Real.sin (((k + 1 : ℕ) : ℝ) * x)) := by
    filter_upwards [eVec_isBasis j, eVec_isBasis k] with x hj hk
    rw [hj, hk, efun_eq, efun_eq, RCLike.inner_apply, conj_trivial]
    have h2 : Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi) = 2 / Real.pi :=
      Real.mul_self_sqrt (by positivity)
    calc Real.sqrt (2 / Real.pi) * Real.sin (((k + 1 : ℕ) : ℝ) * x) *
          (Real.sqrt (2 / Real.pi) * Real.sin (((j + 1 : ℕ) : ℝ) * x))
        = (Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi)) *
          (Real.sin (((j + 1 : ℕ) : ℝ) * x) * Real.sin (((k + 1 : ℕ) : ℝ) * x)) := by ring
      _ = _ := by rw [h2]
  rw [integral_congr_ae hae, integral_const_mul, integral_I0_eq_interval]
  let m1 : ℤ := (j : ℤ) - (k : ℤ)
  let m2 : ℤ := (j : ℤ) + (k : ℤ) + 2
  have htrig : ∀ x : ℝ,
      Real.sin (((j + 1 : ℕ) : ℝ) * x) * Real.sin (((k + 1 : ℕ) : ℝ) * x) =
        (1 / 2 : ℝ) * (Real.cos ((m1 : ℝ) * x) - Real.cos ((m2 : ℝ) * x)) := fun x => by
    have h := Real.cos_sub (((j + 1 : ℕ) : ℝ) * x) (((k + 1 : ℕ) : ℝ) * x)
    have h' := Real.cos_add (((j + 1 : ℕ) : ℝ) * x) (((k + 1 : ℕ) : ℝ) * x)
    have e1 : ((m1 : ℝ) * x) = ((j + 1 : ℕ) : ℝ) * x - ((k + 1 : ℕ) : ℝ) * x := by
      dsimp [m1]; push_cast; ring
    have e2 : ((m2 : ℝ) * x) = ((j + 1 : ℕ) : ℝ) * x + ((k + 1 : ℕ) : ℝ) * x := by
      dsimp [m2]; push_cast; ring
    rw [e1, e2, h, h']; ring
  have hsub : (∫ x in (0 : ℝ)..Real.pi,
        (Real.cos ((m1 : ℝ) * x) - Real.cos ((m2 : ℝ) * x))) =
      (∫ x in (0 : ℝ)..Real.pi, Real.cos ((m1 : ℝ) * x)) -
        (∫ x in (0 : ℝ)..Real.pi, Real.cos ((m2 : ℝ) * x)) :=
    intervalIntegral.integral_sub
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id')).intervalIntegrable _ _)
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id')).intervalIntegrable _ _)
  simp_rw [htrig]
  rw [intervalIntegral.integral_const_mul, hsub,
    integral_cos_int_mul m1, integral_cos_int_mul m2]
  have hm2 : m2 ≠ 0 := by dsimp [m2]; omega
  rw [if_neg hm2, sub_zero]
  by_cases hjk : j = k
  · have hm1 : m1 = 0 := by dsimp [m1]; omega
    rw [if_pos hjk, if_pos hm1]; field_simp
  · have hm1 : m1 ≠ 0 := by dsimp [m1]; omega
    rw [if_neg hjk, if_neg hm1]; ring

private lemma cosAlg_dense :
    (Subalgebra.map (ContinuousMap.compRightAlgHom ℝ ℝ
        ⟨fun x : I0 => Real.cos x.1, Real.continuous_cos.comp continuous_subtype_val⟩)
      Polynomial.toContinuousMapAlgHom.range).topologicalClosure = ⊤ := by
  refine ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ ?_
  intro x y hxy
  have hcos : Real.cos x.1 ≠ Real.cos y.1 := fun heq =>
    hxy (Subtype.ext (Real.strictAntiOn_cos.injOn x.2 y.2 heq))
  let f0 : C(ℝ, ℝ) := ⟨fun t : ℝ => t, continuous_id⟩
  refine ⟨fun z : I0 => Real.cos z.1,
    ⟨⟨fun z : I0 => Real.cos z.1, Real.continuous_cos.comp continuous_subtype_val⟩,
      ⟨f0, ⟨Polynomial.X, by ext t; simp [f0]⟩, by ext z; rfl⟩, rfl⟩, hcos⟩

private lemma eVec_complete (u : H0) (hu : ∀ k : ℕ, inner ℝ (eVec k) u = 0) : u = 0 := by
  have hint_u : Integrable u μ0 :=
    (Lp.memLp u).integrable one_le_two
  have hsin0 : ∀ k : ℕ, ∫ x in I0, Real.sin (((k + 1 : ℕ) : ℝ) * x) * u x = 0 := fun k => by
    have h0 := hu k
    rw [L2.inner_def] at h0
    have hae : ∀ᵐ x ∂μ0, inner ℝ (eVec k x) (u x) =
        Real.sqrt (2 / Real.pi) * (Real.sin (((k + 1 : ℕ) : ℝ) * x) * u x) := by
      filter_upwards [eVec_isBasis k] with x hk
      rw [hk, efun_eq, RCLike.inner_apply, conj_trivial]; ring
    rw [integral_congr_ae hae, integral_const_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by positivity)
  have hpow : ∀ n k : ℕ,
      ∫ x in I0, Real.cos x ^ n * Real.sin (((k + 1 : ℕ) : ℝ) * x) * u x = 0 := by
    intro n
    induction n with
    | zero => intro k; simpa using hsin0 k
    | succ n ih =>
      intro k
      have hbd : ∀ m : ℕ, Integrable
          (fun x : ℝ => Real.cos x ^ n * Real.sin ((m : ℝ) * x) * u x) μ0 := fun m => by
        refine Integrable.bdd_mul (c := 1) hint_u
          (((Real.continuous_cos.pow n).mul
            (Real.continuous_sin.comp (continuous_const.mul continuous_id'))).aestronglyMeasurable)
          (.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one x))
          (abs_nonneg _) (Real.abs_sin_le_one _)
      have hsplit : (fun x : ℝ =>
          Real.cos x ^ (n + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * x) * u x) =
          fun x : ℝ => (1 / 2 : ℝ) *
            (Real.cos x ^ n * Real.sin (((k + 2 : ℕ) : ℝ) * x) * u x +
             Real.cos x ^ n * Real.sin (((k : ℕ) : ℝ) * x) * u x) := by
        ext x
        have h1 := Real.sin_add (((k + 1 : ℕ) : ℝ) * x) x
        have h2 := Real.sin_sub (((k + 1 : ℕ) : ℝ) * x) x
        have e1 : ((k + 2 : ℕ) : ℝ) * x = ((k + 1 : ℕ) : ℝ) * x + x := by push_cast; ring
        have e2 : ((k : ℕ) : ℝ) * x = ((k + 1 : ℕ) : ℝ) * x - x := by push_cast; ring
        rw [e1, e2, h1, h2, pow_succ]; ring
      rw [hsplit, integral_const_mul, integral_add (hbd (k + 2)) (hbd k), ih (k + 1), zero_add]
      cases k with
      | zero => simp
      | succ m => rw [ih m, mul_zero]
  have hpoly : ∀ p : Polynomial ℝ,
      ∫ x in I0, p.eval (Real.cos x) * (Real.sin x * u x) = 0 := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have hi : ∀ r : Polynomial ℝ,
          Integrable (fun x : ℝ => r.eval (Real.cos x) * (Real.sin x * u x)) μ0 := fun r => by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
          ((r.continuous.comp Real.continuous_cos).mul Real.continuous_sin).continuousOn
        refine (hint_u.norm.const_mul C).mono'
          ((r.continuous.comp Real.continuous_cos).aestronglyMeasurable.mul
            (Real.continuous_sin.aestronglyMeasurable.mul hint_u.aestronglyMeasurable)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        rw [← mul_assoc, norm_mul]
        exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg (u x))
      simp_rw [Polynomial.eval_add, add_mul]
      rw [integral_add (hi p) (hi q), hp, hq, add_zero]
    | monomial n c =>
      have heq : (fun x : ℝ =>
          (Polynomial.monomial n c).eval (Real.cos x) * (Real.sin x * u x)) =
          fun x : ℝ => c * (Real.cos x ^ n * Real.sin (((0 + 1 : ℕ) : ℝ) * x) * u x) := by
        ext x; simp [Polynomial.eval_monomial]; ring
      rw [heq, integral_const_mul, hpow n 0, mul_zero]
  let extI : C(I0, ℝ) → ℝ → ℝ := fun h => Function.extend Subtype.val (fun y : I0 => h y) 0
  have hExt : ∀ (h : C(I0, ℝ)) {x : ℝ} (hx : x ∈ I0), extI h x = h ⟨x, hx⟩ :=
    fun h {_} hx => Subtype.val_injective.extend_apply (fun y : I0 => h y) 0 ⟨_, hx⟩
  have hcont_zero : ∀ g : C(I0, ℝ),
      ∫ x in I0, extI g x * (Real.sin x * u x) = 0 := fun g => by
    have : CompactSpace I0 := isCompact_iff_compactSpace.mp isCompact_Icc
    by_contra hne
    set val := |∫ x in I0, extI g x * (Real.sin x * u x)|
    have hval : 0 < val := abs_pos.mpr hne
    let denom : ℝ := (∫ x in I0, |u x|) + 1
    have hden : 0 < denom :=
      add_pos_of_nonneg_of_pos (integral_nonneg fun _ => abs_nonneg _) one_pos
    have hmem : g ∈ (Subalgebra.map (ContinuousMap.compRightAlgHom ℝ ℝ
        ⟨fun x : I0 => Real.cos x.1, Real.continuous_cos.comp continuous_subtype_val⟩)
        Polynomial.toContinuousMapAlgHom.range).topologicalClosure := by
      rw [cosAlg_dense]; trivial
    obtain ⟨f, hf, hfg⟩ := Metric.mem_closure_iff.mp hmem (val / denom) (div_pos hval hden)
    rcases hf with ⟨_, ⟨p, rfl⟩, hf_eq⟩
    have hpf : ∫ x in I0, extI f x * (Real.sin x * u x) = 0 := by
      have hae : ∀ᵐ x ∂μ0,
          extI f x * (Real.sin x * u x) = p.eval (Real.cos x) * (Real.sin x * u x) := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        rw [hExt f hx, ← hf_eq]; simp
      rw [integral_congr_ae hae, hpoly p]
    have h_int : ∀ h : C(I0, ℝ),
        Integrable (fun x : ℝ => extI h x * (Real.sin x * u x)) μ0 := fun h => by
      refine (hint_u.norm.const_mul ‖h‖).mono' ?_ ?_
      · let proj : ℝ → I0 := fun z =>
          ⟨max 0 (min z Real.pi),
            ⟨le_max_left _ _, max_le Real.pi_pos.le (min_le_right _ _)⟩⟩
        have hpc : Continuous proj :=
          (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _
        have hcon : ContinuousOn (extI h) I0 :=
          (h.continuous.comp hpc).continuousOn.congr fun z hz => by
            dsimp [proj]
            rw [hExt h hz]
            congr 1; ext; dsimp
            rw [min_eq_left hz.2, max_eq_right hz.1]
        exact (hcon.aestronglyMeasurable measurableSet_Icc).mul
          (Real.continuous_sin.aestronglyMeasurable.mul hint_u.aestronglyMeasurable)
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        rw [hExt h hx, norm_mul, norm_mul, Real.norm_eq_abs (Real.sin x)]
        calc ‖h ⟨x, hx⟩‖ * (|Real.sin x| * ‖u x‖)
            ≤ ‖h‖ * (1 * ‖u x‖) := mul_le_mul (h.norm_coe_le_norm _)
              (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one x) (norm_nonneg _))
              (by positivity) (norm_nonneg h)
          _ = ‖h‖ * ‖u x‖ := by ring
    have hdiff : val ≤ ‖g - f‖ * ∫ x in I0, |u x| := by
      have hsub : ∫ x in I0, extI g x * (Real.sin x * u x) =
          ∫ x in I0, (extI g x - extI f x) * (Real.sin x * u x) := by
        simp_rw [sub_mul]; rw [integral_sub (h_int g) (h_int f), hpf, sub_zero]
      dsimp only [val]; rw [hsub, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (hint_u.norm.const_mul ‖g - f‖) ?_).trans_eq ?_
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        rw [hExt g hx, hExt f hx, norm_mul, norm_mul, Real.norm_eq_abs (Real.sin x)]
        have h1 : ‖g ⟨x, hx⟩ - f ⟨x, hx⟩‖ ≤ ‖g - f‖ := (g - f).norm_coe_le_norm ⟨x, hx⟩
        calc ‖g ⟨x, hx⟩ - f ⟨x, hx⟩‖ * (|Real.sin x| * ‖u x‖)
            ≤ ‖g - f‖ * (1 * ‖u x‖) := mul_le_mul h1
              (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one x) (norm_nonneg _))
              (by positivity) (norm_nonneg _)
          _ = ‖g - f‖ * ‖u x‖ := by ring
      · rw [integral_const_mul]; simp_rw [Real.norm_eq_abs]
    rw [dist_eq_norm] at hfg
    have hlt : ‖g - f‖ * ∫ x in I0, |u x| < val := by
      calc ‖g - f‖ * ∫ x in I0, |u x|
          ≤ ‖g - f‖ * denom := mul_le_mul_of_nonneg_left
            (by dsimp [denom]; linarith) (norm_nonneg _)
        _ < (val / denom) * denom := mul_lt_mul_of_pos_right hfg hden
        _ = val := div_mul_cancel₀ val hden.ne'
    exact (hdiff.trans_lt hlt).false
  have hw_mem : MemLp (fun x : ℝ => Real.sin x * u x) 2 μ0 :=
    (Lp.memLp u).norm.mono'
      ((Real.continuous_sin.aestronglyMeasurable : AEStronglyMeasurable Real.sin μ0).mul
        (Lp.aestronglyMeasurable u))
      (.of_forall fun x => by
        rw [norm_mul, Real.norm_eq_abs (Real.sin x)]
        exact mul_le_of_le_one_left (norm_nonneg (u x)) (Real.abs_sin_le_one x))
  let w : H0 := hw_mem.toLp (fun x : ℝ => Real.sin x * u x)
  have hw0 : w = 0 := by
    have hd : DenseRange
        (BoundedContinuousFunction.toLp 2 μ0 ℝ : BoundedContinuousFunction ℝ ℝ →L[ℝ] H0) :=
      BoundedContinuousFunction.toLp_denseRange (p := 2) (μ := μ0) (𝕜 := ℝ) (E := ℝ)
        ENNReal.ofNat_ne_top
    have hperp : ∀ v : H0, inner ℝ v w = 0 := fun v =>
      hd.induction_on v (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
        fun φ => by
          rw [L2.inner_def]
          let g : C(I0, ℝ) := ⟨fun x : I0 => φ x.1, φ.continuous.comp continuous_subtype_val⟩
          have hae : ∀ᵐ x ∂μ0,
              inner ℝ ((BoundedContinuousFunction.toLp 2 μ0 ℝ φ) x) (w x) =
                extI g x * (Real.sin x * u x) := by
            filter_upwards [BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := μ0) (𝕜 := ℝ) φ,
              MemLp.coeFn_toLp hw_mem, ae_restrict_mem measurableSet_Icc] with x h1 h2 hx
            rw [h1, h2, hExt g hx, RCLike.inner_apply, conj_trivial, mul_comm]; rfl
          rw [integral_congr_ae hae, hcont_zero g]
    exact inner_self_eq_zero.mp (hperp w)
  rw [Lp.ext_iff]
  have hw_ae : ∀ᵐ x ∂μ0, Real.sin x * u x = 0 := by
    filter_upwards [MemLp.coeFn_toLp hw_mem,
      Lp.ext_iff.mp hw0, Lp.coeFn_zero ℝ 2 μ0] with x h1 h2 h3
    rw [← h1, h2, h3]; rfl
  have hIoo : ∀ᵐ x ∂μ0, x ∈ Ioo 0 Real.pi := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have h0 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ (0 : ℝ) :=
      compl_mem_ae_iff.mpr (by change volume ({(0 : ℝ)} : Set ℝ) = 0; simp)
    have hpi : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ Real.pi :=
      compl_mem_ae_iff.mpr (by change volume ({Real.pi} : Set ℝ) = 0; simp)
    filter_upwards [h0, hpi] with x hx0 hxpi hx
    exact ⟨lt_of_le_of_ne hx.1 hx0.symm, lt_of_le_of_ne hx.2 hxpi⟩
  filter_upwards [hw_ae, hIoo, Lp.coeFn_zero ℝ 2 μ0] with x hsu hx hz
  rw [hz]
  exact (mul_eq_zero.mp hsu).resolve_left (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'

private def eBasis : HilbertBasis ℕ ℝ H0 :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_eVec (by
    rw [Submodule.eq_bot_iff]
    intro u hu
    refine eVec_complete u fun k => ?_
    exact hu (eVec k) (Submodule.subset_span ⟨k, rfl⟩))

@[simp] private lemma eBasis_apply (k : ℕ) : eBasis k = eVec k := by
  simp [eBasis]

private lemma basis_eq_of_isDirichlet {e : ℕ → H0} (he : IsDirichletEigenbasis 0 Real.pi e)
    (k : ℕ) : e k = eVec k := by
  rw [Lp.ext_iff]
  filter_upwards [he k, eVec_isBasis k] with x h1 h2
  rw [h1, h2]

/-! ### Unperturbed Dirichlet heat semigroup and cosine multiplier on `L²([0, π])` -/

private def heatSeq (t : ℝ) (x : ℓ2) : ℓ2 :=
  ⟨fun k : ℕ => Real.exp (-(max t 0) * dirichletEigenvalue 0 Real.pi k) * x k, by
    refine memℓp_gen (Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      ((lp.memℓp x).summable (by norm_num : 0 < (2 : ENNReal).toReal)))
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (le_max_right t 0)) (lam_pos k).le))⟩

private def heatSeqCLM (t : ℝ) : ℓ2 →L[ℝ] ℓ2 :=
  LinearMap.mkContinuous
    { toFun := heatSeq t
      map_add' := fun x y => lp.ext (funext fun k => by
        change _ = (heatSeq t x) k + (heatSeq t y) k; simp [heatSeq, mul_add])
      map_smul' := fun c x => lp.ext (funext fun k => by simp [heatSeq]; ring) }
    1 fun x => by
      rw [one_mul]
      refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg x) fun s => ?_
      refine (Finset.sum_le_sum fun k _ => ?_).trans
        (lp.sum_rpow_le_norm_rpow (by norm_num) x s)
      have hle : ‖(heatSeq t x) k‖ ≤ ‖x k‖ := by
        change ‖Real.exp (-(max t 0) * dirichletEigenvalue 0 Real.pi k) * x k‖ ≤ ‖x k‖
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (le_max_right t 0)) (lam_pos k).le))
      exact Real.rpow_le_rpow (norm_nonneg _) hle (by norm_num)

private def heatOp (t : ℝ) : H0 →L[ℝ] H0 :=
  (eBasis.repr.symm.toLinearIsometry.toContinuousLinearMap).comp
    ((heatSeqCLM t).comp eBasis.repr.toLinearIsometry.toContinuousLinearMap)

private lemma heatOp_norm_le (t : ℝ) : ‖heatOp t‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun u => by
    rw [one_mul, heatOp, comp_apply, comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map]
    exact ((heatSeqCLM t).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _)
        (norm_nonneg _)).trans_eq (by simp))

private lemma heatOp_zero : heatOp 0 = ContinuousLinearMap.id ℝ H0 := by
  ext1 u
  apply eBasis.repr.injective
  exact lp.ext (funext fun k => by simp [heatOp, heatSeqCLM, heatSeq])

private lemma heatOp_coord (t : ℝ) (u : H0) (k : ℕ) :
    inner ℝ (eVec k) (heatOp t u) =
      Real.exp (-(max t 0) * dirichletEigenvalue 0 Real.pi k) * inner ℝ (eVec k) u := by
  rw [← eBasis_apply, ← eBasis.repr_apply_apply (heatOp t u) k,
    ← eBasis.repr_apply_apply u k]
  simp [heatOp, heatSeqCLM, heatSeq]

private lemma heatOp_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    heatOp (s + t) = (heatOp s).comp (heatOp t) := by
  ext1 u
  apply eBasis.repr.injective
  refine lp.ext (funext fun k => ?_)
  simp only [eBasis.repr_apply_apply, eBasis_apply, ContinuousLinearMap.comp_apply,
    heatOp_coord, max_eq_left hs, max_eq_left ht, max_eq_left (add_nonneg hs ht)]
  rw [← mul_assoc, ← Real.exp_add]; ring_nf

private lemma heatOp_symm (t : ℝ) (u v : H0) :
    inner ℝ (heatOp t u) v = inner ℝ u (heatOp t v) := by
  rw [← eBasis.repr.inner_map_map (heatOp t u) v, ← eBasis.repr.inner_map_map u (heatOp t v),
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  simp [heatOp, heatSeqCLM, heatSeq, RCLike.inner_apply]; ring

private lemma heatOp_strong_cont (u : H0) : Continuous (fun t : ℝ => heatOp t u) := by
  rw [continuous_iff_seqContinuous]
  intro τ t₀ hτ
  have hsq : Tendsto (fun n : ℕ => ‖heatOp (τ n) u - heatOp t₀ u‖ ^ 2) atTop (𝓝 0) := by
    have heq : ∀ n : ℕ, ‖heatOp (τ n) u - heatOp t₀ u‖ ^ 2 =
        ∑' k : ℕ, (Real.exp (-(max (τ n) 0) * dirichletEigenvalue 0 Real.pi k) -
          Real.exp (-(max t₀ 0) * dirichletEigenvalue 0 Real.pi k)) ^ 2 *
          (eBasis.repr u k) ^ 2 := fun n => by
      rw [← eBasis.repr.norm_map, map_sub]
      have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ENNReal).toReal)
        (eBasis.repr (heatOp (τ n) u) - eBasis.repr (heatOp t₀ u))
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
      rw [h]
      refine tsum_congr fun k => ?_
      simp only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs, heatOp, comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometryEquiv.apply_symm_apply, heatSeqCLM, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk, heatSeq]
      ring
    simp_rw [heq]
    have hsum : Summable (fun k : ℕ => (4 : ℝ) * (eBasis.repr u k) ^ 2) := by
      have hs := (lp.memℓp (eBasis.repr u)).summable (by norm_num : 0 < (2 : ENNReal).toReal)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hs
      exact hs.mul_left 4
    have htdc := tendsto_tsum_of_dominated_convergence (g := fun _ : ℕ => (0 : ℝ)) hsum
      (fun k => by
        have hc : Continuous (fun s : ℝ =>
            (Real.exp (-(max s 0) * dirichletEigenvalue 0 Real.pi k) -
              Real.exp (-(max t₀ 0) * dirichletEigenvalue 0 Real.pi k)) ^ 2 *
              (eBasis.repr u k) ^ 2) :=
          (((Real.continuous_exp.comp
            ((continuous_id'.max continuous_const).neg.mul continuous_const)).sub
              continuous_const).pow 2).mul continuous_const
        simpa using (hc.tendsto t₀).comp hτ)
      (Eventually.of_forall fun n k => by
        have e1 : 0 ≤ Real.exp (-(max (τ n) 0) * dirichletEigenvalue 0 Real.pi k) ∧
            Real.exp (-(max (τ n) 0) * dirichletEigenvalue 0 Real.pi k) ≤ 1 :=
          ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right _ _)) (lam_pos k).le)⟩
        have e2 : 0 ≤ Real.exp (-(max t₀ 0) * dirichletEigenvalue 0 Real.pi k) ∧
            Real.exp (-(max t₀ 0) * dirichletEigenvalue 0 Real.pi k) ≤ 1 :=
          ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right _ _)) (lam_pos k).le)⟩
        dsimp only [Function.comp_apply]
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        simp only [neg_mul] at e1 e2 ⊢
        nlinarith [e1.1, e1.2, e2.1, e2.2])
    rw [tsum_zero] at htdc
    simpa only [heq, Function.comp_apply, neg_mul] using htdc
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hrt
  exact hrt.congr fun s => Real.sqrt_sq (norm_nonneg _)

private lemma heatOp_joint_cont {g : ℝ → H0} (hg : Continuous g) {f : ℝ × ℝ → ℝ}
    (hf : Continuous f) : Continuous (fun p : ℝ × ℝ => heatOp (f p) (g p.2)) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp hg.continuousAt (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp
    ((heatOp_strong_cont (g p.2)).comp hf).continuousAt (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq => ?_⟩
  rw [dist_eq_norm]
  calc ‖heatOp (f q) (g q.2) - heatOp (f p) (g p.2)‖
      ≤ ‖heatOp (f q) (g q.2 - g p.2)‖ + ‖heatOp (f q) (g p.2) - heatOp (f p) (g p.2)‖ := by
        simpa [map_sub] using norm_add_le (heatOp (f q) (g q.2) - heatOp (f q) (g p.2))
          (heatOp (f q) (g p.2) - heatOp (f p) (g p.2))
    _ ≤ ‖g q.2 - g p.2‖ + ‖heatOp (f q) (g p.2) - heatOp (f p) (g p.2)‖ := by
        have hle := ((heatOp (f q)).le_opNorm (g q.2 - g p.2)).trans
          (mul_le_of_le_one_left (norm_nonneg _) (heatOp_norm_le (f q)))
        linarith
    _ < ε / 2 + ε / 2 := add_lt_add
        (by
          have hd2 : dist q.2 p.2 < δ₁ :=
            (le_max_right (dist q.1 p.1) (dist q.2 p.2)).trans_lt
              (by simpa only [Prod.dist_eq] using hq.trans_le (min_le_left _ _))
          simpa [dist_eq_norm] using h1 hd2)
        (by simpa [dist_eq_norm] using h2 (hq.trans_le (min_le_right _ _)))
    _ = ε := add_halves ε

private lemma memLp_cos_mul (α : ℝ) (u : H0) :
    MemLp (fun x : ℝ => α * Real.cos x * u x) 2 μ0 :=
  ((Lp.memLp u).norm.const_smul |α|).mono'
    (((continuous_const.mul Real.continuous_cos).aestronglyMeasurable :
        AEStronglyMeasurable (fun x : ℝ => α * Real.cos x) μ0).mul
      (Lp.aestronglyMeasurable u))
    (.of_forall fun x => by
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs α,
        Real.norm_eq_abs (Real.cos x)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (abs_nonneg α) (Real.abs_cos_le_one x)) (norm_nonneg (u x)))

private def cosOp (α : ℝ) : H0 →L[ℝ] H0 :=
  LinearMap.mkContinuous
    { toFun := fun u => (memLp_cos_mul α u).toLp (fun x : ℝ => α * Real.cos x * u x)
      map_add' := fun u v => by
        rw [Lp.ext_iff]
        filter_upwards [MemLp.coeFn_toLp (memLp_cos_mul α (u + v)),
          Lp.coeFn_add (memLp_cos_mul α u |>.toLp _) (memLp_cos_mul α v |>.toLp _),
          MemLp.coeFn_toLp (memLp_cos_mul α u), MemLp.coeFn_toLp (memLp_cos_mul α v),
          Lp.coeFn_add u v] with x h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5; rw [h1, h2, h3, h4, h5]; ring
      map_smul' := fun c u => by
        rw [Lp.ext_iff]
        filter_upwards [MemLp.coeFn_toLp (memLp_cos_mul α (c • u)),
          Lp.coeFn_smul c (memLp_cos_mul α u |>.toLp _),
          MemLp.coeFn_toLp (memLp_cos_mul α u), Lp.coeFn_smul c u] with x h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h4 ⊢
        rw [h1, h2, h3, h4]; ring }
    |α| fun u => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_cos_mul α u))]
      have hle : eLpNorm (fun x : ℝ => α * Real.cos x * u x) 2 μ0 ≤
          eLpNorm (|α| • (u : ℝ → ℝ)) 2 μ0 :=
        eLpNorm_mono_ae (.of_forall fun x => by
          simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs α,
            Real.norm_eq_abs (Real.cos x)]
          rw [Real.norm_of_nonneg (abs_nonneg α)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (abs_nonneg α) (Real.abs_cos_le_one x)) (norm_nonneg (u x)))
      have hfin : eLpNorm (|α| • (u : ℝ → ℝ)) 2 μ0 ≠ ⊤ :=
        ((Lp.memLp u).const_smul |α|).eLpNorm_ne_top
      refine (ENNReal.toReal_mono hfin hle).trans_eq ?_
      rw [eLpNorm_const_smul (f := (u : ℝ → ℝ)) |α|, ENNReal.toReal_mul, ← Lp.norm_def]
      simp [Real.enorm_eq_ofReal (abs_nonneg α), ENNReal.toReal_ofReal (abs_nonneg α)]

private lemma cosOp_isMult (α : ℝ) : IsCosineMultiplier 0 Real.pi α (cosOp α) :=
  fun u => MemLp.coeFn_toLp (memLp_cos_mul α u)

private lemma cosOp_norm_le (α : ℝ) : ‖cosOp α‖ ≤ |α| :=
  LinearMap.mkContinuous_norm_le _ (abs_nonneg α) _

private lemma cosOp_eq_of_isMult {α : ℝ} {V : H0 →L[ℝ] H0}
    (hV : IsCosineMultiplier 0 Real.pi α V) : V = cosOp α := by
  ext1 u; rw [Lp.ext_iff]
  filter_upwards [hV u, cosOp_isMult α u] with x h1 h2; rw [h1, h2]

private lemma cosOp_symm (α : ℝ) (u v : H0) :
    inner ℝ (cosOp α u) v = inner ℝ u (cosOp α v) := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [cosOp_isMult α u, cosOp_isMult α v] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]; ring

private lemma cosOp_eVec (α : ℝ) (k : ℕ) :
    cosOp α (eVec k) = (α / 2) • eVec (k + 1) +
      (if k = 0 then 0 else (α / 2) • eVec (k - 1)) := by
  have htrig : ∀ x : ℝ, α * Real.cos x * dirichletEigenfun 0 Real.pi k x =
      (α / 2) * dirichletEigenfun 0 Real.pi (k + 1) x +
        (if k = 0 then 0 else (α / 2) * dirichletEigenfun 0 Real.pi (k - 1) x) := fun x => by
    cases k with
    | zero =>
      simp only [efun_eq, ↓reduceIte, zero_add]
      have h := Real.sin_two_mul x
      have e2 : (((1 + 1 : ℕ) : ℝ) * x) = 2 * x := by norm_num
      rw [e2, h]; ring
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, efun_eq]
      have h1 := Real.sin_add (((m + 1 + 1 : ℕ) : ℝ) * x) x
      have h2 := Real.sin_sub (((m + 1 + 1 : ℕ) : ℝ) * x) x
      have e1 : (((m + 1 + 1 + 1 : ℕ) : ℝ) * x) = ((m + 1 + 1 : ℕ) : ℝ) * x + x := by
        push_cast; ring
      have e2 : (((m + 1 : ℕ) : ℝ) * x) = ((m + 1 + 1 : ℕ) : ℝ) * x - x := by
        push_cast; ring
      rw [e1, e2, h1, h2]; ring
  cases k with
  | zero =>
    simp only [↓reduceIte, add_zero]; rw [Lp.ext_iff]
    filter_upwards [cosOp_isMult α (eVec 0), eVec_isBasis 0,
      Lp.coeFn_smul (α / 2) (eVec 1), eVec_isBasis 1] with x h1 h2 h3 h4
    simpa [h1, h2, h3, h4] using htrig x
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; rw [Lp.ext_iff]
    filter_upwards [cosOp_isMult α (eVec (m + 1)), eVec_isBasis (m + 1),
      Lp.coeFn_add ((α / 2) • eVec (m + 2)) ((α / 2) • eVec m),
      Lp.coeFn_smul (α / 2) (eVec (m + 2)), Lp.coeFn_smul (α / 2) (eVec m),
      eVec_isBasis (m + 2), eVec_isBasis m] with x h1 h2 h3 h4 h5 h6 h7
    have ht := htrig x
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at ht
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h3 h4 h5
    rw [h1, h2, h3, h4, h5, h6, h7, ht]

/-! ### Dyson-series construction of `T_t(α) = e^{t (Δ + α cos x)}` -/

private lemma integral_pow_div_fac (a t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    ∫ s in (0 : ℝ)..t, a * ((a * s) ^ n / (n.factorial : ℝ)) =
      (a * t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun r : ℝ => (a * r) ^ (n + 1) / ((n + 1).factorial : ℝ))
        (a * ((a * s) ^ n / (n.factorial : ℝ))) s := fun s _ => by
    have h1 := ((hasDerivAt_id' s).const_mul a).pow (n + 1)
    refine (h1.div_const ((n + 1).factorial : ℝ)).congr_deriv ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hfne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp only [Nat.add_sub_cancel]; field_simp
  have _ := ht
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul (((continuous_const.mul continuous_id').pow n).div_const
      _)).intervalIntegrable _ _)]
  simp [zero_pow (Nat.succ_ne_zero n)]

private def dysonPack (α : ℝ) : (n : ℕ) →
    { D : ℝ → H0 →L[ℝ] H0 //
      (∀ u : H0, Continuous (fun t : ℝ => D t u)) ∧
      (∀ t : ℝ, ‖D t‖ ≤ (|α| * max t 0) ^ n / (n.factorial : ℝ)) }
  | 0 => ⟨heatOp, heatOp_strong_cont, fun t => by simpa using heatOp_norm_le t⟩
  | n + 1 =>
    let prev := dysonPack α n
    let raw : ℝ → H0 → H0 := fun t u =>
      ∫ s in (0 : ℝ)..(max t 0), heatOp (max t 0 - s) (cosOp α (prev.1 s u))
    have hcont_int : ∀ u : H0, Continuous
        (fun p : ℝ × ℝ => heatOp (max p.1 0 - p.2) (cosOp α (prev.1 p.2 u))) := fun u =>
      heatOp_joint_cont ((cosOp α).continuous.comp (prev.2.1 u))
        ((continuous_fst.max continuous_const).sub continuous_snd)
    have hnorm : ∀ (t : ℝ) (u : H0),
        ‖raw t u‖ ≤ ((|α| * max t 0) ^ (n + 1) / ((n + 1).factorial : ℝ)) * ‖u‖ := fun t u => by
      set τ := max t 0
      have hτ : 0 ≤ τ := le_max_right t 0
      have hpt : ∀ s ∈ Ioc (0 : ℝ) τ,
          ‖heatOp (τ - s) (cosOp α (prev.1 s u))‖ ≤
            (|α| * ((|α| * s) ^ n / (n.factorial : ℝ))) * ‖u‖ := fun s hs => by
        calc ‖heatOp (τ - s) (cosOp α (prev.1 s u))‖
            ≤ ‖cosOp α (prev.1 s u)‖ :=
              ((heatOp _).le_opNorm _).trans
                (mul_le_of_le_one_left (norm_nonneg _) (heatOp_norm_le _))
          _ ≤ |α| * ‖prev.1 s u‖ :=
              ((cosOp α).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right (cosOp_norm_le α) (norm_nonneg _))
          _ ≤ |α| * (((|α| * max s 0) ^ n / (n.factorial : ℝ)) * ‖u‖) :=
              mul_le_mul_of_nonneg_left
                (((prev.1 s).le_opNorm u).trans
                  (mul_le_mul_of_nonneg_right (prev.2.2 s) (norm_nonneg u))) (abs_nonneg α)
          _ = (|α| * ((|α| * s) ^ n / (n.factorial : ℝ))) * ‖u‖ := by
              rw [max_eq_left hs.1.le]; ring
      have hgi : IntervalIntegrable
          (fun s : ℝ => (|α| * ((|α| * s) ^ n / (n.factorial : ℝ))) * ‖u‖) volume 0 τ :=
        ((continuous_const.mul (((continuous_const.mul continuous_id').pow n).div_const
          _)).mul continuous_const).intervalIntegrable _ _
      refine (intervalIntegral.norm_integral_le_of_norm_le hτ
        (Eventually.of_forall fun s hs => hpt s hs) hgi).trans_eq ?_
      rw [intervalIntegral.integral_mul_const, integral_pow_div_fac |α| τ hτ n]
    let D : ℝ → H0 →L[ℝ] H0 := fun t =>
      LinearMap.mkContinuous
        { toFun := raw t
          map_add' := fun u v => by
            have hi : ∀ w : H0, IntervalIntegrable
                (fun s : ℝ => heatOp (max t 0 - s) (cosOp α (prev.1 s w)))
                volume 0 (max t 0) := fun w =>
              ((hcont_int w).comp (Continuous.prodMk_right t)).intervalIntegrable _ _
            dsimp only [raw]
            simp_rw [map_add]
            exact intervalIntegral.integral_add (hi u) (hi v)
          map_smul' := fun c u => by
            dsimp only [raw]
            simp_rw [map_smul, RingHom.id_apply]
            exact intervalIntegral.integral_smul c _ }
        ((|α| * max t 0) ^ (n + 1) / ((n + 1).factorial : ℝ)) (hnorm t)
    ⟨D, fun u => by
      have hc : Continuous (fun τ : ℝ =>
          ∫ s in (0 : ℝ)..τ, heatOp (max τ 0 - s) (cosOp α (prev.1 s u))) := by
        let F : ℝ → ℝ → H0 := fun τ s => heatOp (max τ 0 - s) (cosOp α (prev.1 s u))
        have hFc : Continuous (Function.uncurry F) := hcont_int u
        refine continuous_iff_continuousAt.mpr fun τ₀ => ?_
        rw [Metric.continuousAt_iff]
        intro ε hε
        have hfix : ContinuousAt (fun τ : ℝ => ∫ s in (0 : ℝ)..τ₀, F τ s) τ₀ :=
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := F) hFc 0 τ₀).continuousAt
        obtain ⟨δ₁, hδ₁, hd₁⟩ := Metric.continuousAt_iff.mp hfix (ε / 2) (half_pos hε)
        let K : Set (ℝ × ℝ) := Icc (τ₀ - 1) (τ₀ + 1) ×ˢ Icc (τ₀ - 1) (τ₀ + 1)
        obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          (hFc.continuousOn (s := K))
        let M' : ℝ := max M 0 + 1
        have hM' : 0 < M' := by positivity
        refine ⟨min (min δ₁ 1) ((ε / 2) / M'), lt_min (lt_min hδ₁ one_pos)
          (div_pos (half_pos hε) hM'), fun τ hτ => ?_⟩
        have hτ1 : |τ - τ₀| < 1 := by
          simpa [Real.dist_eq] using hτ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
        have hτδ : dist τ τ₀ < δ₁ := hτ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        have hτM : |τ - τ₀| < (ε / 2) / M' := by
          simpa [Real.dist_eq] using hτ.trans_le (min_le_right _ _)
        have hfi : ∀ a b : ℝ, IntervalIntegrable (F τ) volume a b := fun a b =>
          (hFc.comp (Continuous.prodMk_right τ)).intervalIntegrable a b
        have hsp : (∫ s in (0 : ℝ)..τ, F τ s) - (∫ s in (0 : ℝ)..τ₀, F τ₀ s) =
            ((∫ s in (0 : ℝ)..τ₀, F τ s) - (∫ s in (0 : ℝ)..τ₀, F τ₀ s)) +
              (∫ s in τ₀..τ, F τ s) := by
          rw [← intervalIntegral.integral_add_adjacent_intervals (hfi 0 τ₀) (hfi τ₀ τ)]; abel
        rw [dist_eq_norm, hsp]
        have htail : ‖∫ s in τ₀..τ, F τ s‖ ≤ M' * |τ - τ₀| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
          have hs1 : s ∈ Icc (τ₀ - 1) (τ₀ + 1) := by
            rw [uIoc_eq_union] at hs
            rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;>
              linarith [abs_lt.mp hτ1]
          have hτK : τ ∈ Icc (τ₀ - 1) (τ₀ + 1) :=
            ⟨by linarith [abs_lt.mp hτ1], by linarith [abs_lt.mp hτ1]⟩
          exact (hM (τ, s) ⟨hτK, hs1⟩).trans (by dsimp [M']; linarith [le_max_left M 0])
        have h1 : ‖(∫ s in (0 : ℝ)..τ₀, F τ s) - (∫ s in (0 : ℝ)..τ₀, F τ₀ s)‖ < ε / 2 := by
          simpa [dist_eq_norm] using hd₁ hτδ
        have h2 : M' * |τ - τ₀| < ε / 2 := by
          have := mul_lt_mul_of_pos_left hτM hM'
          rwa [mul_div_cancel₀ _ hM'.ne'] at this
        exact (norm_add_le _ _).trans_lt (by linarith)
      exact (hc.comp (continuous_id.max continuous_const)).congr fun t => by
        have hm : max (max t 0) 0 = max t 0 := max_eq_left (le_max_right t 0)
        change ∫ s in (0 : ℝ)..max t 0, heatOp (max (max t 0) 0 - s) (cosOp α (prev.1 s u)) =
          ∫ s in (0 : ℝ)..max t 0, heatOp (max t 0 - s) (cosOp α (prev.1 s u))
        simp_rw [hm],
     fun t => LinearMap.mkContinuous_norm_le _ (by positivity) _⟩

private def dyson (α : ℝ) (n : ℕ) (t : ℝ) : H0 →L[ℝ] H0 := (dysonPack α n).1 t

private lemma dyson_zero (α : ℝ) (t : ℝ) : dyson α 0 t = heatOp t := rfl

private lemma dyson_succ_apply (α : ℝ) (n : ℕ) (t : ℝ) (u : H0) :
    dyson α (n + 1) t u =
      ∫ s in (0 : ℝ)..(max t 0), heatOp (max t 0 - s) (cosOp α (dyson α n s u)) := rfl

private lemma dyson_cont (α : ℝ) (n : ℕ) (u : H0) : Continuous (fun t : ℝ => dyson α n t u) :=
  (dysonPack α n).2.1 u

private lemma dyson_norm_le (α : ℝ) (n : ℕ) (t : ℝ) :
    ‖dyson α n t‖ ≤ (|α| * max t 0) ^ n / (n.factorial : ℝ) :=
  (dysonPack α n).2.2 t

private lemma cont_slice_left {X : Type*} [TopologicalSpace X] {F : ℝ × ℝ → X}
    (hF : Continuous F) (t : ℝ) : Continuous (fun s : ℝ => F (t, s)) :=
  hF.comp (continuous_const.prodMk continuous_id)

private lemma heatOp_slice_cont (α : ℝ) {g : ℝ → H0} (hg : Continuous g) (t : ℝ) :
    Continuous (fun s : ℝ => heatOp (t - s) (cosOp α (g s))) :=
  cont_slice_left
    (heatOp_joint_cont ((cosOp α).continuous.comp hg) (continuous_fst.sub continuous_snd)) t

private lemma dyson_int_cont (α : ℝ) (n : ℕ) (t : ℝ) (u : H0) :
    Continuous (fun s : ℝ => heatOp (t - s) (cosOp α (dyson α n s u))) :=
  heatOp_slice_cont α (dyson_cont α n u) t

private lemma dyson_summable (α : ℝ) (t : ℝ) : Summable (fun n : ℕ => dyson α n t) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial (|α| * max t 0))
    (fun n => dyson_norm_le α n t)

private def pertOp (α : ℝ) (t : ℝ) : H0 →L[ℝ] H0 := ∑' n : ℕ, dyson α n t

private lemma pertOp_apply (α : ℝ) (t : ℝ) (u : H0) :
    pertOp α t u = ∑' n : ℕ, dyson α n t u :=
  (((dyson_summable α t).hasSum.map (ContinuousLinearMap.apply ℝ H0 u)
    (ContinuousLinearMap.apply ℝ H0 u).continuous).tsum_eq).symm

private lemma pertOp_zero (α : ℝ) : pertOp α 0 = ContinuousLinearMap.id ℝ H0 := by
  unfold pertOp
  rw [(dyson_summable α 0).tsum_eq_zero_add]
  have htail : ∀ n : ℕ, dyson α (n + 1) 0 = 0 := fun n => by
    ext1 u; simp [dyson_succ_apply]
  simp [htail, dyson_zero, heatOp_zero]

private lemma pertOp_norm_le (α : ℝ) (t : ℝ) :
    ‖pertOp α t‖ ≤ Real.exp (|α| * max t 0) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hsn : Summable (fun n : ℕ => ‖dyson α n t‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => dyson_norm_le α n t)
      (Real.summable_pow_div_factorial (|α| * max t 0))
  exact (norm_tsum_le_tsum_norm hsn).trans
    (Summable.tsum_le_tsum (fun n => dyson_norm_le α n t) hsn
      (Real.summable_pow_div_factorial (|α| * max t 0)))

private lemma pertOp_strong_cont (α : ℝ) (u : H0) : Continuous (fun t : ℝ => pertOp α t u) := by
  refine continuous_iff_continuousAt.mpr fun t₀ => ?_
  let R : ℝ := max (|t₀| + 1) 0
  have hcont : ContinuousOn (fun t : ℝ => ∑' n : ℕ, dyson α n t u) (Metric.closedBall t₀ 1) := by
    refine continuousOn_tsum (fun n => (dyson_cont α n u).continuousOn)
      ((Real.summable_pow_div_factorial (|α| * R)).mul_right ‖u‖) fun n t ht => ?_
    have htR : max t 0 ≤ R := by
      have h1 : |t - t₀| ≤ 1 := by simpa [Real.dist_eq] using ht
      have h2 : t ≤ |t₀| + 1 := by linarith [abs_le.mp h1, le_abs_self t₀]
      exact max_le (h2.trans (le_max_left _ _)) (le_max_right _ _)
    refine ((dyson α n t).le_opNorm u).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
    refine (dyson_norm_le α n t).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left htR (abs_nonneg α)) n
  simp_rw [pertOp_apply]
  exact hcont.continuousAt (Metric.closedBall_mem_nhds t₀ one_pos)

private lemma pertOp_duhamel (α : ℝ) {t : ℝ} (ht : 0 ≤ t) (u : H0) :
    pertOp α t u = heatOp t u +
      ∫ s in (0 : ℝ)..t, heatOp (t - s) (cosOp α (pertOp α s u)) := by
  have hsum : HasSum (fun n : ℕ => dyson α n t u) (pertOp α t u) := by
    rw [pertOp_apply]
    exact ((dyson_summable α t).hasSum.map
      (ContinuousLinearMap.apply ℝ H0 u) (ContinuousLinearMap.apply ℝ H0 u).continuous).summable
      |>.hasSum
  rw [pertOp_apply α t u, Summable.tsum_eq_zero_add hsum.summable, dyson_zero]
  congr 1
  simp_rw [dyson_succ_apply, max_eq_left ht]
  have hts : ∫ s in (0 : ℝ)..t, heatOp (t - s) (cosOp α (pertOp α s u)) =
      ∑' n : ℕ, ∫ s in (0 : ℝ)..t, heatOp (t - s) (cosOp α (dyson α n s u)) := by
    have hpt : ∀ s : ℝ, HasSum (fun n : ℕ => heatOp (t - s) (cosOp α (dyson α n s u)))
        (heatOp (t - s) (cosOp α (pertOp α s u))) := fun s => by
      have hs1 : HasSum (fun n : ℕ => dyson α n s u) (pertOp α s u) :=
        (dyson_summable α s).hasSum.map
          (ContinuousLinearMap.apply ℝ H0 u) (ContinuousLinearMap.apply ℝ H0 u).continuous
      exact hs1.map ((heatOp (t - s)).comp (cosOp α))
        ((heatOp (t - s)).comp (cosOp α)).continuous
    have hunif : TendstoUniformlyOn
        (fun N (s : ℝ) => ∑ n ∈ Finset.range N, heatOp (t - s) (cosOp α (dyson α n s u)))
        (fun s : ℝ => heatOp (t - s) (cosOp α (pertOp α s u))) atTop (uIcc 0 t) := by
      rw [uIcc_of_le ht]
      have hts_eq : (fun s : ℝ => heatOp (t - s) (cosOp α (pertOp α s u))) =
          fun s : ℝ => ∑' n : ℕ, heatOp (t - s) (cosOp α (dyson α n s u)) := by
        ext1 s
        have hs1 := ((dyson_summable α s).hasSum.map (ContinuousLinearMap.apply ℝ H0 u)
          (ContinuousLinearMap.apply ℝ H0 u).continuous).map (cosOp α) (cosOp α).continuous
          |>.map (heatOp (t - s)) (heatOp (t - s)).continuous
        exact hs1.tsum_eq.symm
      rw [hts_eq]
      refine tendstoUniformlyOn_tsum_nat
        (((Real.summable_pow_div_factorial (|α| * t)).mul_left |α|).mul_right ‖u‖)
        fun n s hs => ?_
      calc ‖heatOp (t - s) (cosOp α (dyson α n s u))‖
          ≤ |α| * ‖dyson α n s u‖ :=
            (((heatOp _).le_opNorm _).trans
              (mul_le_of_le_one_left (norm_nonneg _) (heatOp_norm_le _))).trans
              (((cosOp α).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right (cosOp_norm_le α) (norm_nonneg _)))
        _ ≤ |α| * (((|α| * t) ^ n / (n.factorial : ℝ)) * ‖u‖) := by
            refine mul_le_mul_of_nonneg_left
              (((dyson α n s).le_opNorm u).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u)))
              (abs_nonneg α)
            refine (dyson_norm_le α n s).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
            rw [max_eq_left hs.1]
            exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg α) hs.1)
              (mul_le_mul_of_nonneg_left hs.2 (abs_nonneg α)) n
        _ = |α| * ((|α| * t) ^ n / (n.factorial : ℝ)) * ‖u‖ := by ring
    let B0 : ℝ := |α| * Real.exp (|α| * t) * ‖u‖
    have hint_lim : Tendsto
        (fun N : ℕ => ∫ s in (0 : ℝ)..t,
          ∑ n ∈ Finset.range N, heatOp (t - s) (cosOp α (dyson α n s u)))
        atTop (𝓝 (∫ s in (0 : ℝ)..t, heatOp (t - s) (cosOp α (pertOp α s u)))) :=
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B0)
        (Eventually.of_forall fun N =>
          (continuous_finsetSum _ fun n _ => dyson_int_cont α n t u).aestronglyMeasurable)
        (Eventually.of_forall fun N => .of_forall fun s hs => by
          rw [uIoc_of_le ht] at hs
          refine (norm_sum_le _ _).trans ?_
          have h1 : ∑ n ∈ Finset.range N, ‖heatOp (t - s) (cosOp α (dyson α n s u))‖ ≤
              ∑ n ∈ Finset.range N, (|α| * ((|α| * t) ^ n / (n.factorial : ℝ)) * ‖u‖) :=
            Finset.sum_le_sum fun n _ => by
              calc ‖heatOp (t - s) (cosOp α (dyson α n s u))‖
                  ≤ |α| * ‖dyson α n s u‖ :=
                    (((heatOp _).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
                      (heatOp_norm_le _))).trans (((cosOp α).le_opNorm _).trans
                        (mul_le_mul_of_nonneg_right (cosOp_norm_le α) (norm_nonneg _)))
                _ ≤ |α| * (((|α| * t) ^ n / (n.factorial : ℝ)) * ‖u‖) := by
                    refine mul_le_mul_of_nonneg_left (((dyson α n s).le_opNorm u).trans
                      (mul_le_mul_of_nonneg_right ((dyson_norm_le α n s).trans
                        (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))) (norm_nonneg u)))
                      (abs_nonneg α)
                    rw [max_eq_left hs.1.le]
                    exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg α) hs.1.le)
                      (mul_le_mul_of_nonneg_left hs.2 (abs_nonneg α)) n
                _ = |α| * ((|α| * t) ^ n / (n.factorial : ℝ)) * ‖u‖ := by ring
          have h2 : ∑ n ∈ Finset.range N, ((|α| * t) ^ n / (n.factorial : ℝ)) ≤
              Real.exp (|α| * t) := by
            rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
            exact (Real.summable_pow_div_factorial (|α| * t)).sum_le_tsum _ fun _ _ => by positivity
          refine h1.trans ?_
          have h3 : ∑ n ∈ Finset.range N, (|α| * ((|α| * t) ^ n / (n.factorial : ℝ)) * ‖u‖) =
              |α| * (∑ n ∈ Finset.range N, ((|α| * t) ^ n / (n.factorial : ℝ))) * ‖u‖ := by
            simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
          rw [h3]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2 (abs_nonneg α)) (norm_nonneg u))
        intervalIntegrable_const
        (.of_forall fun s hs => hunif.tendsto_at (by
          rw [uIoc_of_le ht] at hs; rw [uIcc_of_le ht]; exact ⟨hs.1.le, hs.2⟩))
    have hfn : ∀ N : ℕ,
        (∫ s in (0 : ℝ)..t, ∑ n ∈ Finset.range N, heatOp (t - s) (cosOp α (dyson α n s u))) =
        ∑ n ∈ Finset.range N, ∫ s in (0 : ℝ)..t, heatOp (t - s) (cosOp α (dyson α n s u)) :=
      fun N => intervalIntegral.integral_finsetSum fun n _ =>
        (dyson_int_cont α n t u).intervalIntegrable _ _
    simp_rw [hfn] at hint_lim
    have _ := hpt
    exact (hasSum_iff_tendsto_nat_of_summable_norm (by
      refine Summable.of_nonneg_of_le (fun n => norm_nonneg
        (∫ s in (0 : ℝ)..t, heatOp (t - s) (cosOp α (dyson α n s u)))) (fun n => ?_)
        ((((Real.summable_pow_div_factorial (|α| * t)).mul_left |α|).mul_right ‖u‖).mul_left t)
      have hbd : ∀ s ∈ Ioc (0 : ℝ) t,
          ‖heatOp (t - s) (cosOp α (dyson α n s u))‖ ≤
            |α| * ((|α| * t) ^ n / (n.factorial : ℝ)) * ‖u‖ := fun s hs => by
        calc ‖heatOp (t - s) (cosOp α (dyson α n s u))‖
            ≤ |α| * (((|α| * max s 0) ^ n / (n.factorial : ℝ)) * ‖u‖) :=
              (((heatOp _).le_opNorm _).trans
                (mul_le_of_le_one_left (norm_nonneg _) (heatOp_norm_le _))).trans
                (((cosOp α).le_opNorm _).trans (mul_le_mul_of_nonneg_right (cosOp_norm_le α)
                  (norm_nonneg _))) |>.trans
                (mul_le_mul_of_nonneg_left (((dyson α n s).le_opNorm u).trans
                  (mul_le_mul_of_nonneg_right (dyson_norm_le α n s) (norm_nonneg u)))
                  (abs_nonneg α))
          _ ≤ |α| * ((|α| * t) ^ n / (n.factorial : ℝ)) * ‖u‖ := by
              rw [max_eq_left hs.1.le, ← mul_assoc]
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right (pow_le_pow_left₀
                  (mul_nonneg (abs_nonneg α) hs.1.le)
                  (mul_le_mul_of_nonneg_left hs.2 (abs_nonneg α)) n) (Nat.cast_nonneg _))
                (abs_nonneg α)) (norm_nonneg u)
      have hni := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
        (C := |α| * ((|α| * t) ^ n / (n.factorial : ℝ)) * ‖u‖) fun s hs => by
        rw [uIoc_of_le ht] at hs; exact hbd s hs
      rwa [sub_zero, abs_of_nonneg ht, mul_comm _ t] at hni)).mpr hint_lim |>.tsum_eq.symm
  exact hts.symm

private lemma gronwall_zero {φ : ℝ → ℝ} {a T : ℝ} (ha : 0 ≤ a) (_hT : 0 ≤ T)
    (hcont : ContinuousOn φ (Icc 0 T)) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ φ t)
    (hle : ∀ t ∈ Icc 0 T, φ t ≤ a * ∫ s in (0 : ℝ)..t, φ s) :
    ∀ t ∈ Icc 0 T, φ t = 0 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  have hind : ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      φ t ≤ max M 0 * ((a * t) ^ n / (n.factorial : ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro t ht; simp
      have hMt : |φ t| ≤ M := by simpa only [Real.norm_eq_abs] using hM t ht
      exact Or.inl ((le_abs_self (φ t)).trans hMt)
    | succ n ih =>
      intro t ht
      refine (hle t ht).trans ?_
      have h1 : ∫ s in (0 : ℝ)..t, φ s ≤
          ∫ s in (0 : ℝ)..t, max M 0 * ((a * s) ^ n / (n.factorial : ℝ)) :=
        intervalIntegral.integral_mono_on ht.1
          (hcont.mono (Icc_subset_Icc_right ht.2) |>.intervalIntegrable_of_Icc ht.1)
          ((continuous_const.mul (((continuous_const.mul continuous_id').pow n).div_const
            _)).intervalIntegrable _ _)
          fun s hs => ih s ⟨hs.1, hs.2.trans ht.2⟩
      refine (mul_le_mul_of_nonneg_left h1 ha).trans_eq ?_
      rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm a (max M 0), mul_assoc,
        ← intervalIntegral.integral_const_mul, integral_pow_div_fac a t ht.1 n]
  intro t ht
  refine le_antisymm ?_ (hnn t ht)
  have hlim : Tendsto (fun n : ℕ => max M 0 * ((a * t) ^ n / (n.factorial : ℝ)))
      atTop (𝓝 0) := by
    simpa using ((Real.summable_pow_div_factorial (a * t)).tendsto_atTop_zero).const_mul (max M 0)
  exact ge_of_tendsto' hlim fun n => hind n t ht

private lemma inner_intervalIntegral_comm {a b : ℝ} {f : ℝ → H0} (hf : Continuous f) (v : H0) :
    inner ℝ v (∫ s in a..b, f s) = ∫ s in a..b, inner ℝ v (f s) :=
  (ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ v) (hf.intervalIntegrable a b)).symm

private lemma pertOp_coord_duhamel (α : ℝ) {t : ℝ} (ht : 0 ≤ t) (u : H0) (k : ℕ) :
    inner ℝ (eVec k) (pertOp α t u) =
      Real.exp (-t * dirichletEigenvalue 0 Real.pi k) *
        (inner ℝ (eVec k) u +
          ∫ s in (0 : ℝ)..t, Real.exp (s * dirichletEigenvalue 0 Real.pi k) *
            inner ℝ (cosOp α (eVec k)) (pertOp α s u)) := by
  have hfc : Continuous (fun s : ℝ => heatOp (t - s) (cosOp α (pertOp α s u))) :=
    heatOp_slice_cont α (pertOp_strong_cont α u) t
  rw [pertOp_duhamel α ht u, inner_add_right, heatOp_coord, max_eq_left ht,
    inner_intervalIntegral_comm hfc (eVec k), mul_add, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  rw [heatOp_coord, max_eq_left (sub_nonneg.mpr hs.2), ← mul_assoc, ← Real.exp_add,
    ← cosOp_symm]
  ring_nf

private lemma pertOp_add (α : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    pertOp α (s + t) = (pertOp α s).comp (pertOp α t) := by
  ext1 u
  have hdiff : ∀ r : ℝ, 0 ≤ r →
      pertOp α (r + t) u - pertOp α r (pertOp α t u) =
        ∫ τ in (0 : ℝ)..r, heatOp (r - τ)
          (cosOp α (pertOp α (τ + t) u - pertOp α τ (pertOp α t u))) := fun r hr => by
    have hfc : ∀ g : ℝ → H0, Continuous g →
        Continuous (fun τ : ℝ => heatOp (r - τ) (cosOp α (g τ))) := fun _ hg =>
      heatOp_slice_cont α hg r
    have h1 := pertOp_duhamel α (add_nonneg hr ht) u
    have hsplit : ∫ τ in (0 : ℝ)..(r + t), heatOp (r + t - τ) (cosOp α (pertOp α τ u)) =
        (∫ τ in (0 : ℝ)..t, heatOp (r + t - τ) (cosOp α (pertOp α τ u))) +
        (∫ τ in t..(r + t), heatOp (r + t - τ) (cosOp α (pertOp α τ u))) := by
      have hc : Continuous (fun τ : ℝ => heatOp (r + t - τ) (cosOp α (pertOp α τ u))) :=
        heatOp_slice_cont α (pertOp_strong_cont α u) (r + t)
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t (r + t))).symm
    have hfirst : heatOp (r + t) u +
        (∫ τ in (0 : ℝ)..t, heatOp (r + t - τ) (cosOp α (pertOp α τ u))) =
        heatOp r (pertOp α t u) := by
      rw [pertOp_duhamel α ht u, map_add, heatOp_add hr ht, comp_apply]
      congr 1
      have hc : Continuous (fun τ : ℝ => heatOp (t - τ) (cosOp α (pertOp α τ u))) :=
        heatOp_slice_cont α (pertOp_strong_cont α u) t
      rw [← (heatOp r).intervalIntegral_comp_comm (hc.intervalIntegrable 0 t)]
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [uIcc_of_le ht] at hτ
      rw [show r + t - τ = r + (t - τ) by ring, heatOp_add hr (sub_nonneg.mpr hτ.2), comp_apply]
    have hsecond : (∫ τ in t..(r + t), heatOp (r + t - τ) (cosOp α (pertOp α τ u))) =
        ∫ τ in (0 : ℝ)..r, heatOp (r - τ) (cosOp α (pertOp α (τ + t) u)) := by
      have hsh := intervalIntegral.integral_comp_add_right
        (fun τ : ℝ => heatOp (r + t - τ) (cosOp α (pertOp α τ u))) t (a := 0) (b := r)
      rw [zero_add] at hsh
      rw [← hsh]
      exact intervalIntegral.integral_congr fun τ _ => by
        rw [show r + t - (τ + t) = r - τ by ring]
    have hsubI := (intervalIntegral.integral_sub (μ := volume)
      (f := fun τ : ℝ => heatOp (r - τ) (cosOp α (pertOp α (τ + t) u)))
      (g := fun τ : ℝ => heatOp (r - τ) (cosOp α (pertOp α τ (pertOp α t u))))
      ((hfc _ ((pertOp_strong_cont α u).comp (continuous_id.add continuous_const)))
        |>.intervalIntegrable 0 r)
      ((hfc _ (pertOp_strong_cont α (pertOp α t u))).intervalIntegrable 0 r)).symm
    rw [h1, hsplit, ← add_assoc, hfirst, hsecond, pertOp_duhamel α hr (pertOp α t u),
      add_sub_add_left_eq_sub, hsubI]
    exact intervalIntegral.integral_congr fun τ _ => by simp [map_sub]
  have hzero := gronwall_zero (a := |α|) (T := s) (abs_nonneg α) hs
    (((pertOp_strong_cont α u).comp (continuous_id'.add continuous_const)).sub
      (pertOp_strong_cont α (pertOp α t u))).norm.continuousOn
    (fun _ _ => norm_nonneg _)
    (fun r hr => by
      change ‖pertOp α (r + t) u - pertOp α r (pertOp α t u)‖ ≤ _
      rw [hdiff r hr.1]
      have hgi : IntervalIntegrable
          (fun τ : ℝ => |α| * ‖pertOp α (τ + t) u - pertOp α τ (pertOp α t u)‖) volume 0 r :=
        (continuous_const.mul (((pertOp_strong_cont α u).comp
          (continuous_id'.add continuous_const)).sub
            (pertOp_strong_cont α (pertOp α t u))).norm).intervalIntegrable _ _
      refine (intervalIntegral.norm_integral_le_of_norm_le hr.1
        (Eventually.of_forall fun τ _ => ?_) hgi).trans_eq
          (intervalIntegral.integral_const_mul _ _)
      exact (((heatOp _).le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (heatOp_norm_le _))).trans
        (((cosOp α).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (cosOp_norm_le α) (norm_nonneg _))))
    s ⟨hs, le_rfl⟩
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

private lemma pertOp_coord_deriv (α : ℝ) {t : ℝ} (ht : 0 ≤ t) (u : H0) (k : ℕ) :
    HasDerivWithinAt (fun s : ℝ => inner ℝ (eVec k) (pertOp α s u))
      (-dirichletEigenvalue 0 Real.pi k * inner ℝ (eVec k) (pertOp α t u) +
        inner ℝ (cosOp α (eVec k)) (pertOp α t u))
      (Ici 0) t := by
  let lam := dirichletEigenvalue 0 Real.pi k
  let F : ℝ → ℝ := fun s => Real.exp (s * lam) * inner ℝ (cosOp α (eVec k)) (pertOp α s u)
  have hFc : Continuous F :=
    (Real.continuous_exp.comp (continuous_id'.mul continuous_const)).mul
      (continuous_const.inner (pertOp_strong_cont α u))
  let G : ℝ → ℝ := fun s => inner ℝ (eVec k) u + ∫ r in (0 : ℝ)..s, F r
  have hGd : HasDerivAt G (F t) t := by
    simpa [G] using (intervalIntegral.integral_hasStrictDerivAt_right
      (hFc.intervalIntegrable 0 t) (hFc.stronglyMeasurableAtFilter volume (𝓝 t))
      hFc.continuousAt).hasDerivAt
  have hEd : HasDerivAt (fun s : ℝ => Real.exp (-s * lam)) (-lam * Real.exp (-t * lam)) t := by
    have h1 := Real.hasDerivAt_exp (-t * lam)
    have h2 : HasDerivAt (fun s : ℝ => -s * lam) (-lam) t :=
      ((hasDerivAt_id' t).neg.mul_const lam).congr_deriv (by simp)
    exact (HasDerivAt.exp h2).congr_deriv (by ring)
  have hprod : HasDerivWithinAt (fun s : ℝ => Real.exp (-s * lam) * G s)
      (-lam * inner ℝ (eVec k) (pertOp α t u) + inner ℝ (cosOp α (eVec k)) (pertOp α t u))
      (Ici 0) t := by
    refine (HasDerivAt.mul hEd hGd).hasDerivWithinAt.congr_deriv ?_
    dsimp only [F, G, lam]
    rw [pertOp_coord_duhamel α ht u k]
    have hexp : Real.exp (-t * dirichletEigenvalue 0 Real.pi k) *
        Real.exp (t * dirichletEigenvalue 0 Real.pi k) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc -dirichletEigenvalue 0 Real.pi k * Real.exp (-t * dirichletEigenvalue 0 Real.pi k) *
            (inner ℝ (eVec k) u + ∫ r in (0 : ℝ)..t,
              Real.exp (r * dirichletEigenvalue 0 Real.pi k) *
                inner ℝ (cosOp α (eVec k)) (pertOp α r u)) +
          Real.exp (-t * dirichletEigenvalue 0 Real.pi k) *
            (Real.exp (t * dirichletEigenvalue 0 Real.pi k) *
              inner ℝ (cosOp α (eVec k)) (pertOp α t u))
        = -dirichletEigenvalue 0 Real.pi k * (Real.exp (-t * dirichletEigenvalue 0 Real.pi k) *
            (inner ℝ (eVec k) u + ∫ r in (0 : ℝ)..t,
              Real.exp (r * dirichletEigenvalue 0 Real.pi k) *
                inner ℝ (cosOp α (eVec k)) (pertOp α r u))) +
          (Real.exp (-t * dirichletEigenvalue 0 Real.pi k) *
            Real.exp (t * dirichletEigenvalue 0 Real.pi k)) *
              inner ℝ (cosOp α (eVec k)) (pertOp α t u) := by ring
      _ = _ := by rw [hexp, one_mul]
  exact hprod.congr (fun s hs => pertOp_coord_duhamel α hs u k)
    (pertOp_coord_duhamel α ht u k)

private lemma pertOp_symm (α : ℝ) {t : ℝ} (ht : 0 ≤ t) (u v : H0) :
    inner ℝ (pertOp α t u) v = inner ℝ u (pertOp α t v) := by
  rcases eq_or_lt_of_le ht with rfl | htp
  · simp [pertOp_zero]
  let a (k : ℕ) (s : ℝ) : ℝ := inner ℝ (eVec k) (pertOp α s u)
  let b (k : ℕ) (s : ℝ) : ℝ := inner ℝ (eVec k) (pertOp α (t - s) v)
  let p (k : ℕ) (s : ℝ) : ℝ := inner ℝ (eVec k) (cosOp α (pertOp α s u))
  let q (k : ℕ) (s : ℝ) : ℝ := inner ℝ (eVec k) (cosOp α (pertOp α (t - s) v))
  have hmode : ∀ k : ℕ,
      a k t * b k t - a k 0 * b k 0 =
        ∫ s in (0 : ℝ)..t, (p k s * b k s - a k s * q k s) := fun k => by
    have hac : ContinuousOn (fun s : ℝ => a k s * b k s) (Icc 0 t) :=
      ((continuous_const.inner (pertOp_strong_cont α u)).mul
        (continuous_const.inner ((pertOp_strong_cont α v).comp
          (continuous_const.sub continuous_id')))).continuousOn
    have hder : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt (fun r : ℝ => a k r * b k r)
        (p k s * b k s - a k s * q k s) s := fun s hs => by
      have hda : HasDerivAt (a k)
          (-dirichletEigenvalue 0 Real.pi k * a k s + p k s) s := by
        have h := (pertOp_coord_deriv α hs.1.le u k).hasDerivAt (Ici_mem_nhds hs.1)
        rwa [cosOp_symm] at h
      have hdb0 : HasDerivAt (fun r : ℝ => inner ℝ (eVec k) (pertOp α r v))
          (-dirichletEigenvalue 0 Real.pi k * b k s + q k s) (t - s) := by
        have h := (pertOp_coord_deriv α (sub_pos.mpr hs.2).le v k).hasDerivAt
          (Ici_mem_nhds (sub_pos.mpr hs.2))
        rwa [cosOp_symm] at h
      have hsub : HasDerivAt (fun r : ℝ => t - r) (-1) s :=
        ((hasDerivAt_const s t).sub (hasDerivAt_id' s)).congr_deriv (by ring)
      have hdb : HasDerivAt (b k)
          (-(-dirichletEigenvalue 0 Real.pi k * b k s + q k s)) s :=
        (HasDerivAt.comp s hdb0 hsub).congr_deriv (by ring)
      exact (HasDerivAt.mul hda hdb).congr_deriv (by ring)
    have hfi : IntervalIntegrable (fun s : ℝ => p k s * b k s - a k s * q k s) volume 0 t :=
      (((continuous_const.inner ((cosOp α).continuous.comp (pertOp_strong_cont α u))).mul
        (continuous_const.inner ((pertOp_strong_cont α v).comp
          (continuous_const.sub continuous_id')))).sub
        ((continuous_const.inner (pertOp_strong_cont α u)).mul
          (continuous_const.inner ((cosOp α).continuous.comp ((pertOp_strong_cont α v).comp
            (continuous_const.sub continuous_id')))))).intervalIntegrable 0 t
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htp.le hac hder hfi).symm
  have hparseval : ∀ x y : H0,
      HasSum (fun k : ℕ => inner ℝ (eVec k) x * inner ℝ (eVec k) y) (inner ℝ x y) := fun x y => by
    refine (eBasis.hasSum_inner_mul_inner x y).congr_fun fun k => ?_
    simp only [eBasis_apply, real_inner_comm x (eVec k)]
  have hlhs : HasSum (fun k : ℕ => a k t * b k t - a k 0 * b k 0)
      (inner ℝ (pertOp α t u) v - inner ℝ u (pertOp α t v)) := by
    have h1 : HasSum (fun k : ℕ => a k t * b k t) (inner ℝ (pertOp α t u) v) := by
      simpa [a, b, pertOp_zero] using hparseval (pertOp α t u) v
    have h2 : HasSum (fun k : ℕ => a k 0 * b k 0) (inner ℝ u (pertOp α t v)) := by
      simpa [a, b, pertOp_zero] using hparseval u (pertOp α t v)
    exact h1.sub h2
  have hzero : ∑' k : ℕ, (∫ s in (0 : ℝ)..t, (p k s * b k s - a k s * q k s)) = 0 := by
    have hfin : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, (∫ s in (0 : ℝ)..t, (p k s * b k s - a k s * q k s)) =
        ∫ s in (0 : ℝ)..t, ∑ k ∈ Finset.range N, (p k s * b k s - a k s * q k s) := fun N =>
      (intervalIntegral.integral_finsetSum fun k _ =>
        (((continuous_const.inner ((cosOp α).continuous.comp (pertOp_strong_cont α u))).mul
          (continuous_const.inner ((pertOp_strong_cont α v).comp
            (continuous_const.sub continuous_id')))).sub
          ((continuous_const.inner (pertOp_strong_cont α u)).mul
            (continuous_const.inner ((cosOp α).continuous.comp ((pertOp_strong_cont α v).comp
              (continuous_const.sub continuous_id')))))).intervalIntegrable 0 t).symm
    let B : ℝ := (|α| * Real.exp (2 * (|α| * t)) * (‖u‖ ^ 2 + ‖v‖ ^ 2) + 1)
    have hdom : ∀ N : ℕ, ∀ s ∈ Ioc (0 : ℝ) t,
        ‖∑ k ∈ Finset.range N, (p k s * b k s - a k s * q k s)‖ ≤ B := fun N s hs => by
      have hsq : ∀ x y : H0,
          ‖∑ k ∈ Finset.range N, inner ℝ (eVec k) x * inner ℝ (eVec k) y‖ ≤
            (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 := fun x y => by
        rw [Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hle : ∑ k ∈ Finset.range N, |inner ℝ (eVec k) x * inner ℝ (eVec k) y| ≤
            (1 / 2 : ℝ) * (∑ k ∈ Finset.range N, (inner ℝ (eVec k) x) ^ 2 +
              ∑ k ∈ Finset.range N, (inner ℝ (eVec k) y) ^ 2) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          nlinarith [sq_nonneg (|inner ℝ (eVec k) x| - |inner ℝ (eVec k) y|),
            sq_abs (inner ℝ (eVec k) x), sq_abs (inner ℝ (eVec k) y)]
        have hbx : ∑ k ∈ Finset.range N, (inner ℝ (eVec k) x) ^ 2 ≤ ‖x‖ ^ 2 := by
          simpa using orthonormal_eVec.sum_inner_products_le (s := Finset.range N) x
        have hby : ∑ k ∈ Finset.range N, (inner ℝ (eVec k) y) ^ 2 ≤ ‖y‖ ^ 2 := by
          simpa using orthonormal_eVec.sum_inner_products_le (s := Finset.range N) y
        linarith
      rw [Finset.sum_sub_distrib]
      have hms : max s 0 ≤ t := max_le hs.2 ht
      have hmts : max (t - s) 0 ≤ t := max_le (sub_le_self t hs.1.le) ht
      have hnu : ‖pertOp α s u‖ ≤ Real.exp (|α| * t) * ‖u‖ :=
        ((pertOp α s).le_opNorm u).trans (mul_le_mul_of_nonneg_right
          ((pertOp_norm_le α s).trans (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hms (abs_nonneg α)))) (norm_nonneg u))
      have hnv : ‖pertOp α (t - s) v‖ ≤ Real.exp (|α| * t) * ‖v‖ :=
        ((pertOp α (t - s)).le_opNorm v).trans (mul_le_mul_of_nonneg_right
          ((pertOp_norm_le α (t - s)).trans (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hmts (abs_nonneg α)))) (norm_nonneg v))
      have hpu : ‖cosOp α (pertOp α s u)‖ ≤ |α| * (Real.exp (|α| * t) * ‖u‖) :=
        ((cosOp α).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (cosOp_norm_le α)
          (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left hnu (abs_nonneg α)))
      have hqv : ‖cosOp α (pertOp α (t - s) v)‖ ≤ |α| * (Real.exp (|α| * t) * ‖v‖) :=
        ((cosOp α).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (cosOp_norm_le α)
          (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left hnv (abs_nonneg α)))
      by_cases hα : α = 0
      · have hp0 : ∀ k, p k s = 0 := fun k => by
          have : ‖cosOp α (pertOp α s u)‖ = 0 :=
            le_antisymm (by simpa [hα] using hpu) (norm_nonneg _)
          simp [p, norm_eq_zero.mp this]
        have hq0 : ∀ k, q k s = 0 := fun k => by
          have : ‖cosOp α (pertOp α (t - s) v)‖ = 0 :=
            le_antisymm (by simpa [hα] using hqv) (norm_nonneg _)
          simp [q, norm_eq_zero.mp this]
        simp only [hp0, hq0, zero_mul, mul_zero, Finset.sum_const_zero, sub_self, norm_zero]
        dsimp [B]; positivity
      · have hαp : 0 < |α| := abs_pos.mpr hα
        have hr1 : ‖∑ k ∈ Finset.range N, p k s * b k s‖ ≤
            (|α| / 2) * (Real.exp (2 * (|α| * t)) * (‖u‖ ^ 2 + ‖v‖ ^ 2)) := by
          have heq : ∑ k ∈ Finset.range N, p k s * b k s = |α| *
              ∑ k ∈ Finset.range N, inner ℝ (eVec k) (|α|⁻¹ • cosOp α (pertOp α s u)) *
                inner ℝ (eVec k) (pertOp α (t - s) v) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
            simp only [p, b, inner_smul_right]; field_simp [hαp.ne']
          rw [heq, norm_mul, Real.norm_of_nonneg hαp.le]
          have h1 := hsq (|α|⁻¹ • cosOp α (pertOp α s u)) (pertOp α (t - s) v)
          have hn1 : ‖|α|⁻¹ • cosOp α (pertOp α s u)‖ ^ 2 ≤
              Real.exp (2 * (|α| * t)) * ‖u‖ ^ 2 := by
            have hle : ‖|α|⁻¹ • cosOp α (pertOp α s u)‖ ≤ Real.exp (|α| * t) * ‖u‖ := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hαp.le)]
              exact (inv_mul_le_iff₀ hαp).mpr hpu
            calc ‖|α|⁻¹ • cosOp α (pertOp α s u)‖ ^ 2
                ≤ (Real.exp (|α| * t) * ‖u‖) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) hle 2
              _ = Real.exp (2 * (|α| * t)) * ‖u‖ ^ 2 := by
                  rw [mul_pow, ← Real.exp_nat_mul]; push_cast; rfl
          have hn2 : ‖pertOp α (t - s) v‖ ^ 2 ≤ Real.exp (2 * (|α| * t)) * ‖v‖ ^ 2 := by
            calc ‖pertOp α (t - s) v‖ ^ 2
                ≤ (Real.exp (|α| * t) * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnv 2
              _ = Real.exp (2 * (|α| * t)) * ‖v‖ ^ 2 := by
                  rw [mul_pow, ← Real.exp_nat_mul]; push_cast; rfl
          have h1' : ‖∑ k ∈ Finset.range N,
              inner ℝ (eVec k) (|α|⁻¹ • cosOp α (pertOp α s u)) *
                inner ℝ (eVec k) (pertOp α (t - s) v)‖ ≤
              Real.exp (2 * (|α| * t)) * (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by linarith
          exact (mul_le_mul_of_nonneg_left h1' hαp.le).trans_eq (by ring)
        have hr2 : ‖∑ k ∈ Finset.range N, a k s * q k s‖ ≤
            (|α| / 2) * (Real.exp (2 * (|α| * t)) * (‖u‖ ^ 2 + ‖v‖ ^ 2)) := by
          have heq : ∑ k ∈ Finset.range N, a k s * q k s = |α| *
              ∑ k ∈ Finset.range N, inner ℝ (eVec k) (pertOp α s u) *
                inner ℝ (eVec k) (|α|⁻¹ • cosOp α (pertOp α (t - s) v)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
            simp only [a, q, inner_smul_right]; field_simp [hαp.ne']
          rw [heq, norm_mul, Real.norm_of_nonneg hαp.le]
          have h1 := hsq (pertOp α s u) (|α|⁻¹ • cosOp α (pertOp α (t - s) v))
          have hn1 : ‖pertOp α s u‖ ^ 2 ≤ Real.exp (2 * (|α| * t)) * ‖u‖ ^ 2 := by
            calc ‖pertOp α s u‖ ^ 2
                ≤ (Real.exp (|α| * t) * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnu 2
              _ = Real.exp (2 * (|α| * t)) * ‖u‖ ^ 2 := by
                  rw [mul_pow, ← Real.exp_nat_mul]; push_cast; rfl
          have hn2 : ‖|α|⁻¹ • cosOp α (pertOp α (t - s) v)‖ ^ 2 ≤
              Real.exp (2 * (|α| * t)) * ‖v‖ ^ 2 := by
            have hle : ‖|α|⁻¹ • cosOp α (pertOp α (t - s) v)‖ ≤ Real.exp (|α| * t) * ‖v‖ := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hαp.le)]
              exact (inv_mul_le_iff₀ hαp).mpr hqv
            calc ‖|α|⁻¹ • cosOp α (pertOp α (t - s) v)‖ ^ 2
                ≤ (Real.exp (|α| * t) * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
              _ = Real.exp (2 * (|α| * t)) * ‖v‖ ^ 2 := by
                  rw [mul_pow, ← Real.exp_nat_mul]; push_cast; rfl
          have h1' : ‖∑ k ∈ Finset.range N, inner ℝ (eVec k) (pertOp α s u) *
              inner ℝ (eVec k) (|α|⁻¹ • cosOp α (pertOp α (t - s) v))‖ ≤
              Real.exp (2 * (|α| * t)) * (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by linarith
          exact (mul_le_mul_of_nonneg_left h1' hαp.le).trans_eq (by ring)
        refine (norm_sub_le _ _).trans ?_
        simp only [B]; linarith [hr1, hr2]
    have hpt_lim : ∀ s ∈ uIoc (0 : ℝ) t,
        Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (p k s * b k s - a k s * q k s))
          atTop (𝓝 0) := fun s _ => by
      have hs1 := ((hparseval (cosOp α (pertOp α s u)) (pertOp α (t - s) v)).sub
        (hparseval (pertOp α s u) (cosOp α (pertOp α (t - s) v)))).tendsto_sum_nat
      rwa [cosOp_symm, sub_self] at hs1
    have hlim : Tendsto
        (fun N : ℕ => ∫ s in (0 : ℝ)..t, ∑ k ∈ Finset.range N, (p k s * b k s - a k s * q k s))
        atTop (𝓝 (∫ _ in (0 : ℝ)..t, (0 : ℝ))) :=
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
        (Eventually.of_forall fun N => Continuous.aestronglyMeasurable <|
          continuous_finsetSum _ fun k _ =>
            (((continuous_const.inner ((cosOp α).continuous.comp (pertOp_strong_cont α u))).mul
              (continuous_const.inner ((pertOp_strong_cont α v).comp
                (continuous_const.sub continuous_id')))).sub
              ((continuous_const.inner (pertOp_strong_cont α u)).mul
                (continuous_const.inner ((cosOp α).continuous.comp
                  ((pertOp_strong_cont α v).comp (continuous_const.sub continuous_id')))))))
        (Eventually.of_forall fun N => Eventually.of_forall fun s hs => by
          rw [uIoc_of_le htp.le] at hs; exact hdom N s hs)
        intervalIntegrable_const (Eventually.of_forall hpt_lim)
    simp only [intervalIntegral.integral_zero, ← hfin] at hlim
    have hts := hlhs.tendsto_sum_nat
    simp_rw [hmode] at hts
    exact tendsto_nhds_unique (hlhs.summable.congr hmode |>.hasSum.tendsto_sum_nat) hlim
  have heq : inner ℝ (pertOp α t u) v - inner ℝ u (pertOp α t v) = 0 := by
    rw [← hlhs.tsum_eq]; simp_rw [hmode]; exact hzero
  exact sub_eq_zero.mp heq

private lemma pertOp_isSemigroup (α : ℝ) :
    IsPerturbedHeatSemigroup 0 Real.pi α (pertOp α) :=
  ⟨fun u => (pertOp_strong_cont α u).continuousOn,
   pertOp_zero α,
   fun _ _ hs ht => pertOp_add α hs ht,
   fun _ ht u v => pertOp_symm α ht u v,
   fun e V he hV _ ht u k => by
     have hek : ∀ j, e j = eVec j := basis_eq_of_isDirichlet he
     rw [cosOp_eq_of_isMult hV, hek k]
     exact pertOp_coord_deriv α ht u k⟩

/-! ### Closed-graph orthogonal projection construction of `Q(α) = (Z(α) - 1) / (Z(α) + 1)` -/

private abbrev GraphSpace : Type := WithLp 2 (H0 × ℓ2)

private def graphSub (T₁ : H0 →L[ℝ] H0) : Submodule ℝ GraphSpace where
  carrier := { p : GraphSpace | ∀ k : ℕ,
    p.snd k = Real.exp (dirichletEigenvalue 0 Real.pi k) * inner ℝ (eVec k) (T₁ p.fst) }
  zero_mem' := by intro k; simp
  add_mem' := by
    intro p q hp hq k
    change (p.snd + q.snd) k =
      Real.exp (dirichletEigenvalue 0 Real.pi k) * inner ℝ (eVec k) (T₁ (p.fst + q.fst))
    rw [lp.coeFn_add, Pi.add_apply, hp k, hq k, map_add, inner_add_right, mul_add]
  smul_mem' := by
    intro c p hp k
    change (c • p.snd) k =
      Real.exp (dirichletEigenvalue 0 Real.pi k) * inner ℝ (eVec k) (T₁ (c • p.fst))
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hp k, map_smul, inner_smul_right]; ring

private lemma graphSub_isClosed (T₁ : H0 →L[ℝ] H0) :
    IsClosed (graphSub T₁ : Set GraphSpace) := by
  have h1 : Continuous (fun p : GraphSpace => p.fst) := WithLp.continuous_fst 2 H0 ℓ2
  have h2 : Continuous (fun p : GraphSpace => p.snd) := WithLp.continuous_snd 2 H0 ℓ2
  have hcoord : ∀ k : ℕ, Continuous (fun y : ℓ2 => y k) := fun k =>
    (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by
      simpa [dist_eq_norm] using
        lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (a - b) k).continuous
  have hset : (graphSub T₁ : Set GraphSpace) = ⋂ k : ℕ, { p : GraphSpace |
      p.snd k = Real.exp (dirichletEigenvalue 0 Real.pi k) * inner ℝ (eVec k) (T₁ p.fst) } := by
    ext p; simp only [SetLike.mem_coe, Set.mem_iInter]; rfl
  rw [hset]
  exact isClosed_iInter fun k => isClosed_eq ((hcoord k).comp h2)
    (continuous_const.mul (continuous_const.inner (T₁.continuous.comp h1)))

private def inlGraph : H0 →L[ℝ] GraphSpace :=
  LinearMap.mkContinuous
    { toFun := fun f => WithLp.toLp 2 (f, (0 : ℓ2))
      map_add' := fun f g => (WithLp.equiv 2 (H0 × ℓ2)).injective (by ext <;> simp)
      map_smul' := fun c f => (WithLp.equiv 2 (H0 × ℓ2)).injective (by ext <;> simp) }
    1 fun f => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, WithLp.prod_norm_eq_add (by norm_num : 0 < (2 : ENNReal).toReal)]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, ENNReal.toReal_ofNat, Real.rpow_two,
        norm_zero, one_div]
      have hz : (‖f‖ ^ 2 + (0 : ℝ) ^ 2) = ‖f‖ ^ 2 := by ring
      rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg f)]; norm_num

private def fstGraph : GraphSpace →L[ℝ] H0 :=
  LinearMap.mkContinuous
    { toFun := fun p => p.fst
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun p => by
      rw [one_mul]
      have h : ‖p.fst‖ ^ 2 ≤ ‖p‖ ^ 2 := by
        have hp := WithLp.prod_norm_eq_add (by norm_num : 0 < (2 : ENNReal).toReal) p
        have hsq : ‖p‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 := by
          rw [hp]; simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        linarith [sq_nonneg ‖p.snd‖]
      exact le_of_sq_le_sq h (norm_nonneg p)

private def resOp (T₁ : H0 →L[ℝ] H0) : H0 →L[ℝ] H0 :=
  haveI : CompleteSpace (graphSub T₁) := (graphSub_isClosed T₁).completeSpace_coe
  fstGraph.comp ((graphSub T₁).subtypeL.comp ((graphSub T₁).orthogonalProjectionOnto.comp inlGraph))

private def regOp (α : ℝ) : H0 →L[ℝ] H0 :=
  ContinuousLinearMap.id ℝ H0 - (2 : ℝ) • resOp (pertOp α 1)

private lemma resOp_isResolvent (T₁ : H0 →L[ℝ] H0) {e : ℕ → H0}
    (he : IsDirichletEigenbasis 0 Real.pi e) :
    IsRegularizedResolvent 0 Real.pi e T₁ (resOp T₁) := by
  have : CompleteSpace (graphSub T₁) := (graphSub_isClosed T₁).completeSpace_coe
  have heq : ∀ k : ℕ, e k = eVec k := basis_eq_of_isDirichlet he
  refine ⟨fun f => ?_, fun f v hv => ?_⟩
  · let p := (graphSub T₁).orthogonalProjectionOnto (inlGraph f)
    have hrf : resOp T₁ f = p.1.fst := rfl
    have hs := (lp.memℓp p.1.snd).summable (by norm_num : 0 < (2 : ENNReal).toReal)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hs
    refine hs.congr fun k => ?_
    rw [heq k, hrf, p.2 k, mul_pow, ← Real.exp_nat_mul]; push_cast; rfl
  · let p := (graphSub T₁).orthogonalProjectionOnto (inlGraph f)
    have hrf : resOp T₁ f = p.1.fst := rfl
    have hmem : Memℓp (fun k : ℕ =>
        Real.exp (dirichletEigenvalue 0 Real.pi k) * inner ℝ (eVec k) (T₁ v)) 2 := by
      refine memℓp_gen ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      refine hv.congr fun k => ?_
      rw [heq k, mul_pow, ← Real.exp_nat_mul]; push_cast; rfl
    let q : GraphSpace := WithLp.toLp 2 (v, ⟨_, hmem⟩)
    have hq : q ∈ graphSub T₁ := fun _ => rfl
    have horth : inner ℝ (inlGraph f - p.1) q = 0 :=
      Submodule.inner_left_of_mem_orthogonal hq
        ((graphSub T₁).sub_starProjection_mem_orthogonal (inlGraph f))
    rw [inner_sub_left, sub_eq_zero] at horth
    have hi1 : inner ℝ (inlGraph f) q = inner ℝ f v := by
      simp [inlGraph, q, WithLp.prod_inner_apply]
    have hi2 : inner ℝ p.1 q =
        inner ℝ (resOp T₁ f) v + backwardHeatForm 0 Real.pi e (T₁ (resOp T₁ f)) (T₁ v) := by
      rw [WithLp.prod_inner_apply, hrf, lp.inner_eq_tsum]
      congr 1
      unfold backwardHeatForm
      refine tsum_congr fun k => ?_
      have hpk : (p.1.ofLp.2 : ℕ → ℝ) k =
          Real.exp (dirichletEigenvalue 0 Real.pi k) * inner ℝ (eVec k) (T₁ p.1.fst) := p.2 k
      simp only [q, heq k, hpk, RCLike.inner_apply, conj_trivial]
      have hexp : Real.exp (2 * dirichletEigenvalue 0 Real.pi k) =
          Real.exp (dirichletEigenvalue 0 Real.pi k) *
            Real.exp (dirichletEigenvalue 0 Real.pi k) := by
        rw [← Real.exp_add]; ring_nf
      rw [hexp]; ring
    rw [hi1, hi2] at horth
    exact horth.symm

private lemma regOp_isRegularized (α : ℝ) :
    IsRegularizedOperator 0 Real.pi (pertOp α 1) (regOp α) :=
  fun _ he => ⟨resOp (pertOp α 1), resOp_isResolvent (pertOp α 1) he, rfl⟩

/-! ### Positivity, super-exponential backward-heat blow-up, and disproof of `main` -/

private lemma dyson_mode_nonneg {α : ℝ} (hα : 0 < α) :
    ∀ (n k j : ℕ) {t : ℝ}, 0 ≤ t → 0 ≤ inner ℝ (eVec k) (dyson α n t (eVec j))
  | 0, k, j, t, _ => by
    rw [dyson_zero, heatOp_coord, orthonormal_iff_ite.mp orthonormal_eVec]
    split_ifs <;> positivity
  | n + 1, k, j, t, ht => by
    rw [dyson_succ_apply, max_eq_left ht,
      inner_intervalIntegral_comm (dyson_int_cont α n t (eVec j)) (eVec k)]
    refine intervalIntegral.integral_nonneg ht fun s hs => ?_
    rw [heatOp_coord, ← cosOp_symm, cosOp_eVec]
    refine mul_nonneg (Real.exp_pos _).le ?_
    rw [inner_add_left, inner_smul_left, conj_trivial]
    refine add_nonneg (mul_nonneg (by positivity) (dyson_mode_nonneg hα n (k + 1) j hs.1)) ?_
    split_ifs
    · simp
    · rw [inner_smul_left, conj_trivial]
      exact mul_nonneg (by positivity) (dyson_mode_nonneg hα n (k - 1) j hs.1)

private lemma pertOp_mode_nonneg {α : ℝ} (hα : 0 < α) (k j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ inner ℝ (eVec k) (pertOp α t (eVec j)) := by
  have hs : HasSum (fun n : ℕ => inner ℝ (eVec k) (dyson α n t (eVec j)))
      (inner ℝ (eVec k) (pertOp α t (eVec j))) :=
    ((dyson_summable α t).hasSum.map (ContinuousLinearMap.apply ℝ H0 (eVec j))
      (ContinuousLinearMap.apply ℝ H0 (eVec j)).continuous).map
      (innerSL ℝ (eVec k)) (innerSL ℝ (eVec k)).continuous
  rw [← hs.tsum_eq]
  exact tsum_nonneg fun n => dyson_mode_nonneg hα n k j ht

private lemma pertOp_mode_lower {α : ℝ} (hα : 0 < α) :
    ∀ (k : ℕ) {t : ℝ}, (1 / 2 : ℝ) ≤ t →
      Real.exp (-(1 / 2 : ℝ)) *
        Real.exp (-dirichletEigenvalue 0 Real.pi k * (t - 1 / 2)) *
        ((α / 2 * (t - 1 / 2)) ^ k / (k.factorial : ℝ)) ≤
      inner ℝ (eVec k) (pertOp α t (eVec 0))
  | 0, t, ht => by
    have ht0 : 0 ≤ t := by linarith
    rw [pertOp_coord_duhamel α ht0 (eVec 0) 0, real_inner_self_eq_norm_sq,
      orthonormal_eVec.1 0, one_pow]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, lam_eq,
      zero_add, one_pow, neg_one_mul]
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t,
        Real.exp s * inner ℝ (cosOp α (eVec 0)) (pertOp α s (eVec 0)) := by
      refine intervalIntegral.integral_nonneg ht0 fun s hs =>
        mul_nonneg (Real.exp_pos _).le ?_
      rw [cosOp_eVec]; simp only [↓reduceIte, add_zero, inner_smul_left, conj_trivial]
      exact mul_nonneg (by positivity) (pertOp_mode_nonneg hα 1 0 hs.1)
    calc Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(t - 1 / 2))
        = Real.exp (-t) * 1 := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-t) * (1 + ∫ s in (0 : ℝ)..t,
          Real.exp s * inner ℝ (cosOp α (eVec 0)) (pertOp α s (eVec 0))) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  | k + 1, t, ht => by
    have ht0 : 0 ≤ t := by linarith
    let lk1 := dirichletEigenvalue 0 Real.pi (k + 1)
    let lk := dirichletEigenvalue 0 Real.pi k
    have hlk_le : lk ≤ lk1 := by
      dsimp [lk, lk1]; rw [lam_eq, lam_eq]
      exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 2
    rw [pertOp_coord_duhamel α ht0 (eVec 0) (k + 1)]
    have ho : inner ℝ (eVec (k + 1)) (eVec 0) = 0 :=
      orthonormal_eVec.2 (Nat.succ_ne_zero k)
    rw [ho, zero_add, ← intervalIntegral.integral_const_mul]
    let F : ℝ → ℝ := fun s => Real.exp (-t * lk1) *
      (Real.exp (s * lk1) * inner ℝ (cosOp α (eVec (k + 1))) (pertOp α s (eVec 0)))
    have hFc : Continuous F :=
      continuous_const.mul ((Real.continuous_exp.comp (continuous_id'.mul continuous_const)).mul
        (continuous_const.inner (pertOp_strong_cont α (eVec 0))))
    have hFnn : ∀ s : ℝ, 0 ≤ s → 0 ≤ F s := fun s hs => by
      dsimp only [F]
      refine mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le ?_)
      rw [cosOp_eVec]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, inner_add_left,
        inner_smul_left, conj_trivial]
      exact add_nonneg (mul_nonneg (by positivity) (pertOp_mode_nonneg hα (k + 2) 0 hs))
        (mul_nonneg (by positivity) (pertOp_mode_nonneg hα k 0 hs))
    have hsplit : ∫ s in (0 : ℝ)..t, F s =
        (∫ s in (0 : ℝ)..(1 / 2 : ℝ), F s) + (∫ s in (1 / 2 : ℝ)..t, F s) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hFc.intervalIntegrable _ _) (hFc.intervalIntegrable _ _)).symm
    have hhalf_nn : 0 ≤ ∫ s in (0 : ℝ)..(1 / 2 : ℝ), F s :=
      intervalIntegral.integral_nonneg (by norm_num) fun s hs => hFnn s hs.1
    let G : ℝ → ℝ := fun s =>
      (Real.exp (-(1 / 2 : ℝ)) * Real.exp (-lk1 * (t - 1 / 2))) *
        ((α / 2) * ((α / 2 * (s - 1 / 2)) ^ k / (k.factorial : ℝ)))
    have hmono : ∫ s in (1 / 2 : ℝ)..t, G s ≤ ∫ s in (1 / 2 : ℝ)..t, F s := by
      refine intervalIntegral.integral_mono_on ht
        ((continuous_const.mul (continuous_const.mul
          (((continuous_const.mul (continuous_id'.sub continuous_const)).pow k).div_const
            _))).intervalIntegrable _ _)
        (hFc.intervalIntegrable _ _) fun s hs => ?_
      have hs0 : 0 ≤ s := by linarith [hs.1]
      have hcos_ge : (α / 2) * inner ℝ (eVec k) (pertOp α s (eVec 0)) ≤
          inner ℝ (cosOp α (eVec (k + 1))) (pertOp α s (eVec 0)) := by
        rw [cosOp_eVec]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, inner_add_left,
          inner_smul_left, conj_trivial]
        linarith [mul_nonneg (half_pos hα).le (pertOp_mode_nonneg hα (k + 2) 0 hs0)]
      have hexp_ge : Real.exp (-lk1 * (t - 1 / 2)) ≤
          Real.exp (-t * lk1) * Real.exp (s * lk1) * Real.exp (-lk * (s - 1 / 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hsub : 0 ≤ s - 1 / 2 := sub_nonneg.mpr hs.1
        nlinarith
      have hih := pertOp_mode_lower hα k hs.1
      dsimp only [F, G]
      calc (Real.exp (-(1 / 2 : ℝ)) * Real.exp (-lk1 * (t - 1 / 2))) *
              (α / 2 * ((α / 2 * (s - 1 / 2)) ^ k / (k.factorial : ℝ)))
          ≤ (Real.exp (-(1 / 2 : ℝ)) *
              (Real.exp (-t * lk1) * Real.exp (s * lk1) * Real.exp (-lk * (s - 1 / 2)))) *
              (α / 2 * ((α / 2 * (s - 1 / 2)) ^ k / (k.factorial : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_ge (Real.exp_pos _).le)
              (mul_nonneg (by positivity) (div_nonneg (pow_nonneg
                (mul_nonneg (by positivity) (sub_nonneg.mpr hs.1)) _) (Nat.cast_nonneg _)))
        _ = Real.exp (-t * lk1) * (Real.exp (s * lk1) * ((α / 2) *
              (Real.exp (-(1 / 2 : ℝ)) * Real.exp (-lk * (s - 1 / 2)) *
                ((α / 2 * (s - 1 / 2)) ^ k / (k.factorial : ℝ))))) := by ring
        _ ≤ Real.exp (-t * lk1) * (Real.exp (s * lk1) *
              ((α / 2) * inner ℝ (eVec k) (pertOp α s (eVec 0)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hih (by positivity)) (Real.exp_pos _).le)
              (Real.exp_pos _).le
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcos_ge
            (Real.exp_pos _).le) (Real.exp_pos _).le
    have hG_eval : ∫ s in (1 / 2 : ℝ)..t, G s =
        Real.exp (-(1 / 2 : ℝ)) * Real.exp (-lk1 * (t - 1 / 2)) *
          ((α / 2 * (t - 1 / 2)) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
      dsimp only [G]
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hsh := intervalIntegral.integral_comp_sub_right
        (fun r : ℝ => α / 2 * ((α / 2 * r) ^ k / (k.factorial : ℝ))) (1 / 2 : ℝ)
        (a := 1 / 2) (b := t)
      rw [sub_self] at hsh
      rw [hsh, integral_pow_div_fac (α / 2) (t - 1 / 2) (sub_nonneg.mpr ht) k]
    change _ ≤ ∫ s in (0 : ℝ)..t, F s
    rw [hsplit, ← hG_eval]
    linarith

private lemma factorial_le_succ_pow (k : ℕ) : (k.factorial : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ k := by
  exact_mod_cast (show k.factorial ≤ (k + 1) ^ k from by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul (by omega) (ih.trans (Nat.pow_le_pow_left (by omega) m)))

private lemma not_inBackwardHeatDomain_eVec0 {α : ℝ} (hα : 0 < α) :
    ¬ InBackwardHeatDomain 0 Real.pi eVec (pertOp α 1 (eVec 0)) := by
  intro hsum
  have hzero := hsum.tendsto_atTop_zero
  let c : ℝ := α / 4
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (18 / c)
  have hge1 : ∀ k : ℕ, max N 1 ≤ k →
      (1 : ℝ) ≤ Real.exp (2 * dirichletEigenvalue 0 Real.pi k) *
        (inner ℝ (eVec k) (pertOp α 1 (eVec 0))) ^ 2 := fun k hk => by
    have hkN : N ≤ k := (le_max_left N 1).trans hk
    have hk1 : 1 ≤ k := (le_max_right N 1).trans hk
    have hlow := pertOp_mode_lower hα k (t := 1) (by norm_num)
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have hca : α / 2 * (1 / 2 : ℝ) = c := by dsimp [c]; ring
    rw [hhalf, hca] at hlow
    have hm : (k + 1 : ℝ) / c ≤ Real.exp ((k + 1 : ℝ) / 3) := by
      have hm_ge : 18 / c ≤ (k + 1 : ℝ) :=
        hN.trans (by exact_mod_cast (by omega : N ≤ k + 1))
      have hquad : (k + 1 : ℝ) / c ≤ ((k + 1 : ℝ) / 3) ^ 2 / 2 := by
        have h1 : 18 ≤ c * (k + 1 : ℝ) := by linarith [(div_le_iff₀ hc).mp hm_ge]
        rw [div_le_iff₀ hc]
        have hkpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
        nlinarith
      have hexp : ((k + 1 : ℝ) / 3) ^ 2 / 2 ≤ Real.exp ((k + 1 : ℝ) / 3) := by
        have h := Real.sum_le_exp_of_nonneg (x := (k + 1 : ℝ) / 3) (by positivity) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      exact hquad.trans hexp
    have hstep : Real.exp (-((k + 1 : ℝ) / 3)) ≤ c / ((k + 1 : ℕ) : ℝ) := by
      rw [Real.exp_neg]
      have hkp : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have h1 : (Real.exp ((k + 1 : ℝ) / 3))⁻¹ ≤ ((k + 1 : ℝ) / c)⁻¹ :=
        inv_anti₀ (div_pos (by positivity) hc) hm
      simpa [Nat.cast_add, Nat.cast_one, inv_div] using h1
    have hpow : Real.exp (-(k : ℝ) * ((k + 1 : ℝ) / 3)) ≤
        c ^ k / (k.factorial : ℝ) := by
      calc Real.exp (-(k : ℝ) * ((k + 1 : ℝ) / 3))
          = (Real.exp (-((k + 1 : ℝ) / 3))) ^ k := by
            rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ (c / ((k + 1 : ℕ) : ℝ)) ^ k :=
            pow_le_pow_left₀ (Real.exp_pos _).le hstep k
        _ = c ^ k / ((k + 1 : ℕ) : ℝ) ^ k := div_pow _ _ _
        _ ≤ c ^ k / (k.factorial : ℝ) :=
            div_le_div_of_nonneg_left (pow_nonneg hc.le k)
              (Nat.cast_pos.mpr (Nat.factorial_pos k)) (factorial_le_succ_pow k)
    have hprod : (1 : ℝ) ≤
        Real.exp (dirichletEigenvalue 0 Real.pi k) *
          inner ℝ (eVec k) (pertOp α 1 (eVec 0)) := by
      have h1 : Real.exp (dirichletEigenvalue 0 Real.pi k) *
          (Real.exp (-(1 / 2 : ℝ)) *
            Real.exp (-dirichletEigenvalue 0 Real.pi k * (1 / 2 : ℝ)) *
            (c ^ k / (k.factorial : ℝ))) ≤
          Real.exp (dirichletEigenvalue 0 Real.pi k) *
            inner ℝ (eVec k) (pertOp α 1 (eVec 0)) :=
        mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le
      refine le_trans ?_ h1
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (-(1 / 2 : ℝ) + ((k + 1 : ℝ) ^ 2) / 2 -
              (k : ℝ) * ((k + 1 : ℝ) / 3)) := by
            refine Real.exp_le_exp.mpr ?_
            have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            nlinarith
        _ = Real.exp (dirichletEigenvalue 0 Real.pi k) *
            (Real.exp (-(1 / 2 : ℝ)) *
              Real.exp (-dirichletEigenvalue 0 Real.pi k * (1 / 2 : ℝ)) *
              Real.exp (-(k : ℝ) * ((k + 1 : ℝ) / 3))) := by
            rw [lam_eq, Nat.cast_add, Nat.cast_one, ← Real.exp_add, ← Real.exp_add,
              ← Real.exp_add]; ring_nf
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpow (by positivity)) (Real.exp_pos _).le
    have hsq : (1 : ℝ) ^ 2 ≤
        (Real.exp (dirichletEigenvalue 0 Real.pi k) *
          inner ℝ (eVec k) (pertOp α 1 (eVec 0))) ^ 2 :=
      pow_le_pow_left₀ zero_le_one hprod 2
    simpa [mul_pow, ← Real.exp_nat_mul] using hsq
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hzero (1 / 2) (by norm_num)
  let K : ℕ := max M (max N 1)
  have hlt := hM K (le_max_left _ _)
  have hge := hge1 K (le_max_right _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)] at hlt
  linarith

private lemma neumann_surj {Q R : H0 →L[ℝ] H0} (hQ : ‖Q‖ < 1)
    (hQR : Q = ContinuousLinearMap.id ℝ H0 - (2 : ℝ) • R) (u : H0) :
    ∃ f : H0, R f = u := by
  have hsum : Summable (fun n : ℕ => Q ^ n) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg Q) hQ) fun n => by
      cases n with
      | zero => simpa only [pow_zero, ContinuousLinearMap.one_def] using
          ContinuousLinearMap.norm_id_le
      | succ m => exact norm_pow_le' Q (Nat.succ_pos m)
  let S : H0 →L[ℝ] H0 := ∑' n : ℕ, Q ^ n
  have hid : (ContinuousLinearMap.id ℝ H0 - Q).comp S = ContinuousLinearMap.id ℝ H0 := by
    have h1 : Q.comp S = ∑' n : ℕ, Q ^ (n + 1) := by
      have hs := hsum.hasSum.map (compL ℝ H0 H0 H0 Q) (compL ℝ H0 H0 H0 Q).continuous
      refine hs.tsum_eq.symm.trans (tsum_congr fun n => ?_)
      rw [pow_succ']; rfl
    have h2 : S = ContinuousLinearMap.id ℝ H0 + ∑' n : ℕ, Q ^ (n + 1) := by
      exact hsum.tsum_eq_zero_add
    rw [sub_comp, id_comp, h1, h2]; abel
  have h2R : (2 : ℝ) • R = ContinuousLinearMap.id ℝ H0 - Q := by
    rw [hQR]; abel
  refine ⟨(2 : ℝ) • S u, ?_⟩
  have happ : ((2 : ℝ) • R) (S u) = u := by
    rw [h2R]; simpa using DFunLike.congr_fun hid u
  rwa [map_smul, ← smul_apply]

theorem disproof : ¬ (type_of% @OMA.S_mo_386527.main) := by
  intro hmain
  have hlim := hmain 0 Real.pi Real.pi_pos pertOp regOp
    (fun α _ => pertOp_isSemigroup α)
    (fun α _ => regOp_isRegularized α)
  obtain ⟨s, hs, hball⟩ := (Metric.tendsto_nhds.mp hlim (1 / 2) (by norm_num)).exists_mem
  rw [mem_nhdsWithin] at hs
  rcases hs with ⟨U, hUo, h0U, hUs⟩
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hUo 0 h0U
  let α : ℝ := δ / 2
  have hα : 0 < α := half_pos hδ
  have hα_mem : α ∈ s := hUs ⟨hδU (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hα]; exact half_lt_self hδ), hα⟩
  have hnorm : ‖regOp α‖ < 1 := by
    have h := hball α hα_mem
    rw [dist_zero_right] at h
    linarith
  obtain ⟨R, hR, hQR⟩ := regOp_isRegularized α eVec eVec_isBasis
  obtain ⟨f, hf⟩ := neumann_surj hnorm hQR (eVec 0)
  have hdom := hR.1 f
  rw [hf] at hdom
  exact not_inBackwardHeatDomain_eVec0 hα hdom

end

end MO386527

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_386527.main) :=
  MO386527.disproof
