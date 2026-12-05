import OMAStatements.S_mo_322141
import Mathlib

/-!
# Proof of quartic sphere optimization stationarity (`mo-322141`)

For `0 < n`, the unit sphere `S = {x : Space n | ‖x‖^2 = 1}` is nonconvex (since
`±e₀ ∈ S` while their midpoint `0 ∉ S`) and compact (`Metric.sphere 0 1`), so the
continuous quartic `q` attains a global maximum `x ∈ S`.
At `x`, for any `v`, letting `w = v - ⟪x, v⟫_ℝ • x` (orthogonal to `x`) and taking
the spherical curve `γ(t) = (1 + t^2 ‖w‖^2)^(-1/2) • (x + t • w)` with `γ(0) = x`
and `γ'(0) = w`, Fermat's theorem yields `fderiv ℝ q x w = 0`, whence
`fderiv ℝ q x = (fderiv ℝ q x x / 2) • fderiv ℝ (normSquare n) x`.
-/

namespace OMA.P_mo_322141

open Set
open scoped InnerProductSpace

open OMA.S_mo_322141

private lemma exists_unit_vec {n : ℕ} (hn : 0 < n) : ∃ e : Space n, ‖e‖ = 1 := by
  let v₀ : Space n := (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i => if i.val = 0 then 1 else 0)
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have hc := congrArg (fun z : Space n => EuclideanSpace.equiv (Fin n) ℝ z ⟨0, hn⟩) h0
    simp [v₀] at hc
  refine ⟨(‖v₀‖)⁻¹ • v₀, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne)]

private lemma quartic_differentiable (n m : ℕ) (M : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    Differentiable ℝ (quartic n m M) := by
  let coord : Fin n → Space n →L[ℝ] ℝ := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) i).comp (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
  have hq : quartic n m M = fun x =>
      ∑ k : Fin m, (∑ i : Fin n, ∑ j : Fin n, coord i x * M k i j * coord j x) ^ 2 := by
    ext x
    rfl
  rw [hq]
  refine Differentiable.fun_sum fun k _ => ?_
  refine Differentiable.pow ?_ 2
  refine Differentiable.fun_sum fun i _ => ?_
  refine Differentiable.fun_sum fun j _ => ?_
  exact (((coord i).differentiable).mul (differentiable_const _)).mul (coord j).differentiable

private lemma normSquare_differentiable (n : ℕ) : Differentiable ℝ (normSquare n) := by
  let coord : Fin n → Space n →L[ℝ] ℝ := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) i).comp (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
  have hfn : normSquare n = fun x : Space n => ∑ i : Fin n, (coord i x) ^ 2 := by
    ext x
    dsimp [normSquare]
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    rfl
  rw [hfn]
  exact Differentiable.fun_sum fun i _ => (coord i).differentiable.pow 2

private lemma fderiv_normSquare_apply (n : ℕ) (x v : Space n) :
    fderiv ℝ (normSquare n) x v = 2 * ⟪x, v⟫_ℝ := by
  have hcurve : (fun t : ℝ => normSquare n (x + t • v)) =
      fun t : ℝ => ‖x‖ ^ 2 + 2 * ⟪x, v⟫_ℝ * t + ‖v‖ ^ 2 * t ^ 2 := by
    ext t
    dsimp [normSquare]
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    have h := (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
    rw [zero_add, one_smul] at h
    exact h
  have hd1 := (normSquare_differentiable n (x + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hline
  have h0 : x + (0 : ℝ) • v = x := by simp
  have hder1 : deriv (fun t : ℝ => normSquare n (x + t • v)) 0 = fderiv ℝ (normSquare n) x v := by
    simpa only [Function.comp_def, h0] using hd1.deriv
  have hd2 :=
    ((hasDerivAt_const (0 : ℝ) (‖x‖ ^ 2)).add
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 * ⟪x, v⟫_ℝ))).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (‖v‖ ^ 2))
  have hder2 : deriv (fun t : ℝ => ‖x‖ ^ 2 + 2 * ⟪x, v⟫_ℝ * t + ‖v‖ ^ 2 * t ^ 2) 0 =
      2 * ⟪x, v⟫_ℝ := by
    have hd2' : HasDerivAt (fun t : ℝ => ‖x‖ ^ 2 + 2 * ⟪x, v⟫_ℝ * t + ‖v‖ ^ 2 * t ^ 2)
        ((0 + (2 * ⟪x, v⟫_ℝ) * 1) + (‖v‖ ^ 2 * (↑2 * id (0 : ℝ) ^ (2 - 1) * 1))) 0 := hd2
    simpa using hd2'.deriv
  rw [← hder1, hcurve, hder2]

private lemma solve_main : ∀ (n m : ℕ), 0 < n → ∀ M : Fin m → Matrix (Fin n) (Fin n) ℝ,
  let sphere := {x : Space n | normSquare n x = 1}
  let q := quartic n m M
  ¬ Convex ℝ sphere ∧
  ∃ x ∈ sphere, IsGreatest (q '' sphere) (q x) ∧
    IsGreatest (q '' {y ∈ sphere | ∃ c : ℝ,
      fderiv ℝ q y = c • fderiv ℝ (normSquare n) y}) (q x) := by
  intro n m hn M sphere q
  obtain ⟨e₀, he₀⟩ := exists_unit_vec hn
  have he₀_mem : e₀ ∈ sphere := by
    dsimp [sphere, normSquare]
    rw [he₀, one_pow]
  have hne₀_mem : -e₀ ∈ sphere := by
    dsimp [sphere, normSquare]
    rw [norm_neg, he₀, one_pow]
  have hnonconv : ¬ Convex ℝ sphere := by
    intro hconv
    have hmid : (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • (-e₀) ∈ sphere :=
      hconv he₀_mem hne₀_mem (by norm_num) (by norm_num) (by norm_num)
    have hzero : (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • (-e₀) = 0 := by
      rw [smul_neg, add_neg_cancel]
    rw [hzero] at hmid
    dsimp [sphere, normSquare] at hmid
    simp at hmid
  have hsphere_eq : sphere = Metric.sphere (0 : Space n) 1 := by
    ext y
    simp only [sphere, normSquare, Set.mem_ofPred_eq, Metric.mem_sphere, dist_zero_right]
    constructor <;> intro h <;> nlinarith [norm_nonneg y]
  have hsphere_comp : IsCompact sphere := by
    rw [hsphere_eq]
    exact isCompact_sphere 0 1
  have hq_diff : Differentiable ℝ q := quartic_differentiable n m M
  obtain ⟨x, hx_mem, hx_max⟩ :=
    hsphere_comp.exists_isMaxOn ⟨e₀, he₀_mem⟩ hq_diff.continuous.continuousOn
  have hx_norm1 : ‖x‖ = 1 := by
    rw [hsphere_eq, Metric.mem_sphere, dist_zero_right] at hx_mem
    exact hx_mem
  have hx_inner1 : ⟪x, x⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hx_norm1, one_pow]
  have hq_greatest : IsGreatest (q '' sphere) (q x) := by
    refine ⟨⟨x, hx_mem, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hx_max hy
  have hlagrange : ∃ c : ℝ, fderiv ℝ q x = c • fderiv ℝ (normSquare n) x := by
    refine ⟨fderiv ℝ q x x / 2, ?_⟩
    ext v
    let w : Space n := v - ⟪x, v⟫_ℝ • x
    have hxw : ⟪x, w⟫_ℝ = 0 := by
      dsimp [w]
      rw [inner_sub_right, inner_smul_right, hx_inner1, mul_one, sub_self]
    let r : ℝ → ℝ := fun t => (1 + t ^ 2 * ‖w‖ ^ 2) ^ (-(1 / 2 : ℝ))
    let γ : ℝ → Space n := fun t => r t • (x + t • w)
    have hγ_sphere : ∀ t : ℝ, γ t ∈ sphere := by
      intro t
      have hpos : 0 < 1 + t ^ 2 * ‖w‖ ^ 2 := by positivity
      have hnorm_xt : ‖x + t • w‖ ^ 2 = 1 + t ^ 2 * ‖w‖ ^ 2 := by
        rw [norm_add_sq_real, hx_norm1, one_pow, inner_smul_right, hxw, mul_zero, mul_zero,
          add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      dsimp [sphere, normSquare, γ, r]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnorm_xt]
      have hr2 : ((1 + t ^ 2 * ‖w‖ ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 + t ^ 2 * ‖w‖ ^ 2)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
        norm_num
        rw [Real.rpow_neg_one]
      rw [hr2, inv_mul_cancel₀ hpos.ne']
    have hr_deriv : HasDerivAt r 0 0 := by
      have hbase := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
        (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖w‖ ^ 2))
      have h1pos : (0 : ℝ) < 1 + (0 : ℝ) ^ 2 * ‖w‖ ^ 2 := by norm_num
      have hrpow := hbase.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl h1pos.ne')
      have hrpow' : HasDerivAt r
          (((0 + ↑2 * id (0 : ℝ) ^ (2 - 1) * 1 * ‖w‖ ^ 2) * -(1 / 2 : ℝ) *
            (1 + (0 : ℝ) ^ 2 * ‖w‖ ^ 2) ^ (-(1 / 2 : ℝ) - 1))) 0 := hrpow
      convert hrpow' using 1
      simp
    have hline_deriv : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
      have h := (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const w)
      rw [zero_add, one_smul] at h
      exact h
    have hγ_deriv : HasDerivAt γ w 0 := by
      have hsm := hr_deriv.smul hline_deriv
      have hr0 : r 0 = 1 := by simp [r]
      rw [hr0, one_smul, zero_smul, add_zero] at hsm
      exact hsm
    have hγ0 : γ 0 = x := by simp [γ, r]
    have hqγ_deriv : deriv (fun t : ℝ => q (γ t)) 0 = fderiv ℝ q x w := by
      have h := ((hq_diff (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγ_deriv).deriv
      simpa only [Function.comp_def, hγ0] using h
    have hqγ_max : IsLocalMax (fun t : ℝ => q (γ t)) 0 := by
      refine Filter.Eventually.of_forall fun t => ?_
      dsimp only
      rw [hγ0]
      exact hx_max (hγ_sphere t)
    have hfqw : fderiv ℝ q x w = 0 := hqγ_deriv.symm.trans hqγ_max.deriv_eq_zero
    have hdecomp : fderiv ℝ q x v = ⟪x, v⟫_ℝ * fderiv ℝ q x x := by
      have hsub : fderiv ℝ q x (v - ⟪x, v⟫_ℝ • x) =
          fderiv ℝ q x v - ⟪x, v⟫_ℝ * fderiv ℝ q x x := by
        rw [map_sub, map_smul, smul_eq_mul]
      linarith [hfqw, hsub]
    rw [smul_apply, smul_eq_mul, fderiv_normSquare_apply, hdecomp]
    ring
  refine ⟨hnonconv, x, hx_mem, hq_greatest, ?_⟩
  refine ⟨⟨x, ⟨hx_mem, hlagrange⟩, rfl⟩, ?_⟩
  rintro _ ⟨y, ⟨hy_mem, _⟩, rfl⟩
  exact hx_max hy_mem

end OMA.P_mo_322141

theorem OMA.solution : type_of% @OMA.S_mo_322141.main :=
  OMA.P_mo_322141.solve_main
