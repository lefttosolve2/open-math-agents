import OMAStatements.S_mo_438917
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open OMA.S_mo_438917

namespace OMA.P_mo_438917

open Matrix

abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ

def J : M2 := !![0, 1; -1, 0]

lemma exp_of_sq_eq_neg_sq (M : M2) {β : ℝ} (hβ : β ≠ 0) (hsq : M ^ 2 = (-(β ^ 2)) • (1 : M2)) :
    NormedSpace.exp M = Real.cos β • (1 : M2) + (Real.sin β / β) • M := by
  have heven : ∀ n : ℕ, M ^ (2 * n) = ((-1 : ℝ) ^ n * β ^ (2 * n)) • (1 : M2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [mul_add, pow_add, ih, hsq]
      simp only [smul_mul_smul_comm, mul_one, pow_succ]
      congr 1
      ring
  have hodd : ∀ n : ℕ, M ^ (2 * n + 1) = ((-1 : ℝ) ^ n * β ^ (2 * n)) • M := by
    intro n
    rw [pow_succ, heven, smul_mul_assoc, one_mul]
  rw [NormedSpace.exp_eq_tsum ℝ]
  refine HasSum.tsum_eq ?_
  refine HasSum.even_add_odd ?_ ?_
  · have h1 : (fun n : ℕ => (((2 * n).factorial : ℝ)⁻¹) • M ^ (2 * n)) =
        (fun n : ℕ => ((-1 : ℝ) ^ n * β ^ (2 * n) / ((2 * n).factorial : ℝ)) • (1 : M2)) := by
      funext n
      rw [heven, smul_smul]
      congr 1
      ring
    rw [h1]
    exact (Real.hasSum_cos β).smul_const (1 : M2)
  · have h2 : (fun n : ℕ => (((2 * n + 1).factorial : ℝ)⁻¹) • M ^ (2 * n + 1)) =
        (fun n : ℕ => (((-1 : ℝ) ^ n * β ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) / β) • M) := by
      funext n
      rw [hodd, smul_smul]
      congr 1
      field_simp [hβ]
      ring
    rw [h2]
    exact ((Real.hasSum_sin β).div_const β).smul_const M

lemma exp_of_sq_eq_pos_sq (M : M2) {α : ℝ} (hα : α ≠ 0) (hsq : M ^ 2 = (α ^ 2) • (1 : M2)) :
    NormedSpace.exp M = Real.cosh α • (1 : M2) + (Real.sinh α / α) • M := by
  have heven : ∀ n : ℕ, M ^ (2 * n) = (α ^ (2 * n)) • (1 : M2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [mul_add, pow_add, ih, hsq]
      simp only [smul_mul_smul_comm, mul_one, pow_succ]
      congr 1
      ring
  have hodd : ∀ n : ℕ, M ^ (2 * n + 1) = (α ^ (2 * n)) • M := by
    intro n
    rw [pow_succ, heven, smul_mul_assoc, one_mul]
  rw [NormedSpace.exp_eq_tsum ℝ]
  refine HasSum.tsum_eq ?_
  refine HasSum.even_add_odd ?_ ?_
  · have h1 : (fun n : ℕ => (((2 * n).factorial : ℝ)⁻¹) • M ^ (2 * n)) =
        (fun n : ℕ => (α ^ (2 * n) / ((2 * n).factorial : ℝ)) • (1 : M2)) := by
      funext n
      rw [heven, smul_smul]
      congr 1
      ring
    rw [h1]
    exact (Real.hasSum_cosh α).smul_const (1 : M2)
  · have h2 : (fun n : ℕ => (((2 * n + 1).factorial : ℝ)⁻¹) • M ^ (2 * n + 1)) =
        (fun n : ℕ => ((α ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) / α) • M) := by
      funext n
      rw [hodd, smul_smul]
      congr 1
      field_simp [hα]
      ring
    rw [h2]
    exact ((Real.hasSum_sinh α).div_const α).smul_const M

lemma exp_of_sq_eq_zero (M : M2) (hsq : M ^ 2 = 0) :
    NormedSpace.exp M = (1 : M2) + M := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  have hzero : ∀ n ∉ Finset.range 2, ((n.factorial : ℝ)⁻¹) • M ^ n = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_add, hsq, mul_zero, smul_zero]
  rw [tsum_eq_sum hzero]
  simp [Finset.sum_range_succ]

lemma exp_neg_smul_J (c : ℝ) :
    NormedSpace.exp ((-c) • J) = Real.cos c • (1 : M2) - Real.sin c • J := by
  by_cases hc : c = 0
  · subst hc
    simp [NormedSpace.exp_zero]
  · have hsq : ((-c) • J) ^ 2 = (-(c ^ 2)) • (1 : M2) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [J, sq, Matrix.mul_apply, Fin.sum_univ_two]
    rw [exp_of_sq_eq_neg_sq _ hc hsq, smul_smul, sub_eq_add_neg]
    congr 1
    rw [← neg_smul]
    congr 1
    field_simp [hc]

lemma exp_smul_one (t : ℝ) :
    NormedSpace.exp (t • (1 : M2)) = Real.exp t • (1 : M2) := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  refine HasSum.tsum_eq ?_
  have h : (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (t • (1 : M2)) ^ n) =
      (fun n : ℕ => (((n.factorial : ℝ)⁻¹) • t ^ n) • (1 : M2)) := by
    ext n
    rw [smul_pow, one_pow, smul_smul]
    rfl
  rw [h]
  have hsum : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • t ^ n) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.exp_series_hasSum_exp' t
  exact hsum.smul_const (1 : M2)

noncomputable def uFn (s : ℝ) : ℝ :=
  if 0 ≤ s then Real.cosh s else Real.cos s

noncomputable def vFn (s : ℝ) : ℝ :=
  if 0 < s then Real.sinh s / s else if s < 0 then Real.sin s / s else 1

noncomputable def deltaFn (s : ℝ) : ℝ :=
  if 0 ≤ s then s ^ 2 else -(s ^ 2)

lemma continuous_uFn : Continuous uFn := by
  unfold uFn
  exact Continuous.if_le Real.continuous_cosh Real.continuous_cos continuous_const continuous_id
    (by intro x hx; simp [← hx])

lemma continuous_vFn : Continuous vFn := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hmem : Set.Iio (0 : ℝ) ∈ nhds x := Iio_mem_nhds hx
    have hcont : ContinuousAt (fun t => Real.sin t / t) x :=
      Real.continuous_sin.continuousAt.div continuousAt_id hx.ne
    exact hcont.congr (Filter.eventually_of_mem hmem fun t (ht : t < 0) => by
      simp [vFn, ht, not_lt.mpr ht.le])
  · rw [ContinuousAt, vFn]
    simp only [lt_irrefl, ↓reduceIte]
    have hpos : Filter.Tendsto (fun t => Real.sinh t / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h := (Real.hasDerivAt_sinh 0).tendsto_slope_zero_right
      simpa [div_eq_inv_mul] using h
    have hneg : Filter.Tendsto (fun t => Real.sin t / t) (nhdsWithin 0 (Set.Iio 0)) (nhds 1) := by
      have h := (Real.hasDerivAt_sin 0).tendsto_slope_zero_left
      simpa [div_eq_inv_mul] using h
    have hpos' : Filter.Tendsto vFn (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
      hpos.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) => by
        simp [vFn, ht])
    have hneg' : Filter.Tendsto vFn (nhdsWithin 0 (Set.Iio 0)) (nhds 1) :=
      hneg.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : t < 0) => by
        simp [vFn, ht, not_lt.mpr ht.le])
    have hzero' : Filter.Tendsto vFn (nhdsWithin 0 ({0} : Set ℝ)) (nhds 1) := by
      rw [nhdsWithin_singleton]
      simpa [vFn] using tendsto_pure_nhds vFn 0
    have hle : Filter.Tendsto vFn (nhdsWithin 0 (Set.Iic 0)) (nhds 1) := by
      have : Set.Iic (0 : ℝ) = Set.Iio 0 ∪ {0} := by ext t; simp [le_iff_lt_or_eq]
      rw [this, nhdsWithin_union]
      exact hneg'.sup hzero'
    have hall : (Set.Iic (0 : ℝ)) ∪ Set.Ioi 0 = Set.univ := Set.Iic_union_Ioi
    rw [← nhdsWithin_univ, ← hall, nhdsWithin_union]
    exact hle.sup hpos'
  · have hmem : Set.Ioi (0 : ℝ) ∈ nhds x := Ioi_mem_nhds hx
    have hcont : ContinuousAt (fun t => Real.sinh t / t) x :=
      Real.continuous_sinh.continuousAt.div continuousAt_id hx.ne'
    exact hcont.congr (Filter.eventually_of_mem hmem fun t (ht : 0 < t) => by simp [vFn, ht])

lemma vFn_pos {s : ℝ} (hs : -Real.pi < s) : 0 < vFn s := by
  unfold vFn
  rcases lt_trichotomy s 0 with h | rfl | h
  · rw [if_neg (not_lt.mpr h.le), if_pos h]
    have hsin : Real.sin s < 0 := by
      have : Real.sin (-s) > 0 := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.sin_neg] at this
      linarith
    exact div_pos_of_neg_of_neg hsin h
  · simp
  · rw [if_pos h]
    exact div_pos (Real.sinh_pos_iff.mpr h) h

lemma uFn_sq_sub_delta_vFn_sq (s : ℝ) : uFn s ^ 2 - deltaFn s * vFn s ^ 2 = 1 := by
  unfold uFn vFn deltaFn
  rcases lt_trichotomy s 0 with h | rfl | h
  · rw [if_neg (not_le.mpr h), if_neg (not_le.mpr h), if_neg (not_lt.mpr h.le), if_pos h]
    have hs : s ≠ 0 := h.ne
    have hcs := Real.cos_sq_add_sin_sq s
    field_simp [hs]
    linarith
  · simp
  · rw [if_pos h.le, if_pos h.le, if_pos h]
    have hs : s ≠ 0 := h.ne'
    have hcs := Real.cosh_sq_sub_sinh_sq s
    field_simp [hs]
    linarith

lemma exp_of_sq_eq_deltaFn (M : M2) (s : ℝ) (hsq : M ^ 2 = deltaFn s • (1 : M2)) :
    NormedSpace.exp M = uFn s • (1 : M2) + vFn s • M := by
  unfold uFn vFn deltaFn at *
  rcases lt_trichotomy s 0 with h | rfl | h
  · rw [if_neg (not_le.mpr h)] at hsq
    rw [if_neg (not_le.mpr h), if_neg (not_lt.mpr h.le), if_pos h]
    exact exp_of_sq_eq_neg_sq M h.ne hsq
  · simp only [le_refl, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_smul, Real.cosh_zero, lt_irrefl, one_smul] at hsq ⊢
    exact exp_of_sq_eq_zero M hsq
  · rw [if_pos h.le] at hsq
    rw [if_pos h.le, if_pos h]
    exact exp_of_sq_eq_pos_sq M h.ne' hsq

lemma exists_s_of_R_gt_one {R θ : ℝ} (hR_gt : 1 < R) (hθ_le : θ ≤ 0) :
    ∃ s : ℝ, -Real.pi < s ∧ uFn s ^ 2 ≤ R ^ 2 ∧
      Real.arccos (uFn s / R) - Real.sqrt (R ^ 2 - uFn s ^ 2) / vFn s = θ := by
  have hR_pos : 0 < R := by linarith
  set α₀ : ℝ := Real.log (R + Real.sqrt (R ^ 2 - 1))
  have harg_gt : 1 < R + Real.sqrt (R ^ 2 - 1) := by
    linarith [Real.sqrt_nonneg (R ^ 2 - 1)]
  have hα₀_pos : 0 < α₀ := Real.log_pos harg_gt
  have hcosh_α₀ : Real.cosh α₀ = R := by
    rw [Real.cosh_eq, Real.exp_log (by linarith), Real.exp_neg, Real.exp_log (by linarith)]
    have hprod : (R - Real.sqrt (R ^ 2 - 1)) * (R + Real.sqrt (R ^ 2 - 1)) = 1 := by
      have hsq' : Real.sqrt (R ^ 2 - 1) ^ 2 = R ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
      nlinarith
    have hinv : (R + Real.sqrt (R ^ 2 - 1))⁻¹ = R - Real.sqrt (R ^ 2 - 1) :=
      (eq_inv_of_mul_eq_one_left hprod).symm
    rw [hinv]
    ring
  let cFn : ℝ → ℝ := fun s => Real.sqrt (R ^ 2 - uFn s ^ 2) / vFn s
  let Φ : ℝ → ℝ := fun s => Real.arccos (uFn s / R) - cFn s
  have hΦ_α₀ : Φ α₀ = 0 := by
    have hu : uFn α₀ = R := by simp [uFn, hα₀_pos.le, hcosh_α₀]
    simp [Φ, cFn, hu, hR_pos.ne']
  set D : ℝ := Real.sqrt (R ^ 2 - 1)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by nlinarith)
  set ε : ℝ := min (Real.pi / 4) (Real.pi * D / (2 * (Real.pi - θ + 1)))
  have hε_pos : 0 < ε := by
    dsimp [ε]
    exact lt_min (by linarith [Real.pi_pos])
      (div_pos (mul_pos Real.pi_pos hD_pos) (by linarith [Real.pi_pos]))
  have hε_le1 : ε ≤ Real.pi / 4 := min_le_left _ _
  have hε_le2 : ε ≤ Real.pi * D / (2 * (Real.pi - θ + 1)) := min_le_right _ _
  set s₁ : ℝ := -Real.pi + ε
  have hs₁_gt : -Real.pi < s₁ := by linarith
  have hs₁_lt : s₁ < 0 := by linarith [Real.pi_pos]
  have hs₁_le : s₁ ≤ α₀ := by linarith
  have hΦ_s₁ : Φ s₁ ≤ θ := by
    have hu1 : uFn s₁ = Real.cos s₁ := by simp [uFn, not_le.mpr hs₁_lt]
    have hv1 : vFn s₁ = Real.sin s₁ / s₁ := by simp [vFn, hs₁_lt, not_lt.mpr hs₁_lt.le]
    have hsin1 : Real.sin s₁ = -Real.sin ε := by
      dsimp [s₁]
      rw [show -Real.pi + ε = -(Real.pi - ε) by ring, Real.sin_neg, Real.sin_pi_sub]
    have hsin_le : Real.sin ε ≤ ε := Real.sin_le hε_pos.le
    have hv1_pos : 0 < vFn s₁ := vFn_pos hs₁_gt
    have hv1_le : vFn s₁ ≤ 2 * ε / Real.pi := by
      rw [hv1, hsin1]
      have hden : Real.pi / 2 ≤ -s₁ := by dsimp [s₁]; linarith [Real.pi_pos]
      rw [neg_div, ← div_neg]
      calc Real.sin ε / (-s₁) ≤ ε / (-s₁) :=
            div_le_div_of_nonneg_right hsin_le (by linarith [Real.pi_pos])
        _ ≤ ε / (Real.pi / 2) :=
            div_le_div_of_nonneg_left hε_pos.le (by linarith [Real.pi_pos]) hden
        _ = 2 * ε / Real.pi := by ring
    have hnum_ge : D ≤ Real.sqrt (R ^ 2 - uFn s₁ ^ 2) := by
      apply Real.sqrt_le_sqrt
      rw [hu1]
      nlinarith [Real.cos_sq_le_one s₁]
    have hc1_ge : Real.pi - θ + 1 ≤ cFn s₁ := by
      dsimp [cFn]
      have h1 : Real.pi * D / (2 * ε) ≤ Real.sqrt (R ^ 2 - uFn s₁ ^ 2) / vFn s₁ := by
        calc Real.pi * D / (2 * ε) = D / (2 * ε / Real.pi) := by field_simp [Real.pi_ne_zero]
          _ ≤ D / vFn s₁ := div_le_div_of_nonneg_left hD_pos.le hv1_pos hv1_le
          _ ≤ Real.sqrt (R ^ 2 - uFn s₁ ^ 2) / vFn s₁ :=
              div_le_div_of_nonneg_right hnum_ge hv1_pos.le
      have h2 : Real.pi - θ + 1 ≤ Real.pi * D / (2 * ε) := by
        rw [le_div_iff₀ (by linarith)]
        have := (le_div_iff₀ (show 0 < 2 * (Real.pi - θ + 1) by linarith [Real.pi_pos])).mp hε_le2
        linarith
      linarith
    have harc_le : Real.arccos (uFn s₁ / R) ≤ Real.pi := Real.arccos_le_pi _
    dsimp [Φ]
    linarith
  have hΦ_cont : ContinuousOn Φ (Set.Icc s₁ α₀) := by
    have h1 : ContinuousOn (fun s => Real.arccos (uFn s / R)) (Set.Icc s₁ α₀) :=
      (Real.continuous_arccos.comp (continuous_uFn.div_const R)).continuousOn
    have h2 : ContinuousOn cFn (Set.Icc s₁ α₀) := by
      refine ContinuousOn.div ?_ continuous_vFn.continuousOn ?_
      · exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_uFn.pow 2))).continuousOn
      · intro s hs
        exact (vFn_pos (lt_of_lt_of_le hs₁_gt hs.1)).ne'
    exact h1.sub h2
  have hθ_mem : θ ∈ Set.Icc (Φ s₁) (Φ α₀) := ⟨hΦ_s₁, by linarith⟩
  obtain ⟨s, hs_mem, hΦs⟩ := intermediate_value_Icc hs₁_le hΦ_cont hθ_mem
  refine ⟨s, lt_of_lt_of_le hs₁_gt hs_mem.1, ?_, hΦs⟩
  dsimp [uFn]
  split_ifs with h0
  · have hcosh_le : Real.cosh s ≤ R := by
      rw [← hcosh_α₀]
      exact Real.cosh_le_cosh.mpr (by
        rw [abs_of_nonneg h0, abs_of_nonneg hα₀_pos.le]
        exact hs_mem.2)
    have hcosh_pos : 0 ≤ Real.cosh s := (Real.cosh_pos s).le
    nlinarith
  · calc Real.cos s ^ 2 ≤ 1 := Real.cos_sq_le_one s
      _ ≤ R ^ 2 := by nlinarith

lemma solve_sl2 (G : M2) (hdet : G.det = 1) :
    ∃ B : M2, G = NormedSpace.exp B * NormedSpace.exp ((1 / 2 : ℝ) • (Bᵀ - B)) := by
  set x : ℝ := (G 0 0 + G 1 1) / 2
  set y : ℝ := (G 0 1 - G 1 0) / 2
  set p : ℝ := (G 0 0 - G 1 1) / 2
  set q : ℝ := (G 0 1 + G 1 0) / 2
  have hxy : x ^ 2 + y ^ 2 = 1 + p ^ 2 + q ^ 2 := by
    have hd : G 0 0 * G 1 1 - G 0 1 * G 1 0 = 1 := by
      simpa [Matrix.det_fin_two] using hdet
    dsimp [x, y, p, q]
    linarith
  have hG : G = !![x + p, q + y; q - y, x - p] := by
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp [x, y, p, q] <;> ring
  by_cases hpq : p ^ 2 + q ^ 2 = 0
  · have hp : p = 0 := by nlinarith
    have hq : q = 0 := by nlinarith
    have hunit : x ^ 2 + y ^ 2 = 1 := by linarith
    have hx_abs : |x| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith
    have hx_mem : -x ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc]
      rw [abs_le] at hx_abs
      constructor <;> linarith
    set c : ℝ := if 0 ≤ y then 2 * Real.pi + Real.arccos (-x) else 2 * Real.pi - Real.arccos (-x)
    have hc_ge : Real.pi ≤ c := by
      dsimp [c]
      have h1 := Real.arccos_nonneg (-x)
      have h2 := Real.arccos_le_pi (-x)
      split_ifs <;> linarith [Real.pi_pos]
    have hcos_c : -Real.cos c = x := by
      dsimp [c]
      split_ifs
      · rw [Real.cos_add, Real.cos_two_pi, Real.sin_two_pi, Real.cos_arccos hx_mem.1 hx_mem.2]
        ring
      · rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi, Real.cos_arccos hx_mem.1 hx_mem.2]
        ring
    have hsin_c : Real.sin c = y := by
      dsimp [c]
      have hsq_sin : Real.sin (Real.arccos (-x)) = Real.sqrt (1 - (-x) ^ 2) :=
        Real.sin_arccos (-x)
      have hsqrt : Real.sqrt (1 - (-x) ^ 2) = |y| := by
        have : 1 - (-x) ^ 2 = y ^ 2 := by linarith
        rw [this, Real.sqrt_sq_eq_abs]
      split_ifs with hy
      · rw [Real.sin_add, Real.sin_two_pi, Real.cos_two_pi, hsq_sin, hsqrt, abs_of_nonneg hy]
        ring
      · rw [Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi, hsq_sin, hsqrt,
          abs_of_neg (not_le.mp hy)]
        ring
    set r : ℝ := Real.sqrt (c ^ 2 - Real.pi ^ 2)
    have hr_sq : r ^ 2 = c ^ 2 - Real.pi ^ 2 := Real.sq_sqrt (by nlinarith [Real.pi_pos])
    set B : M2 := !![r, c; -c, -r]
    refine ⟨B, ?_⟩
    have hBsq : B ^ 2 = (-(Real.pi ^ 2)) • (1 : M2) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [B, sq, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
    have hexpB : NormedSpace.exp B = -(1 : M2) := by
      rw [exp_of_sq_eq_neg_sq B Real.pi_ne_zero hBsq, Real.cos_pi, Real.sin_pi]
      simp
    have hskew : (1 / 2 : ℝ) • (Bᵀ - B) = (-c) • J := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [B, J] <;> ring
    rw [hexpB, hskew, exp_neg_smul_J, hG]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, hp, hq] <;> linarith
  · have hpq_pos : 0 < p ^ 2 + q ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hpq)
    set R : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
    have hR_sq : R ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
    have hR_gt : 1 < R := by
      have : (1 : ℝ) < R ^ 2 := by linarith
      nlinarith [Real.sqrt_nonneg (x ^ 2 + y ^ 2)]
    have hR_pos : 0 < R := by linarith
    have hxR_abs : |x / R| ≤ 1 := by
      rw [abs_div, abs_of_pos hR_pos, div_le_one hR_pos]
      have : x ^ 2 ≤ R ^ 2 := by nlinarith
      nlinarith [abs_nonneg x, sq_abs x]
    have hxR_mem : x / R ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc]
      rw [abs_le] at hxR_abs
      exact hxR_abs
    set θ : ℝ := if y ≤ 0 then -Real.arccos (x / R) else Real.arccos (x / R) - 2 * Real.pi
    have hθ_le : θ ≤ 0 := by
      dsimp [θ]
      have h1 := Real.arccos_nonneg (x / R)
      have h2 := Real.arccos_le_pi (x / R)
      split_ifs <;> linarith [Real.pi_pos]
    have hcos_θ : R * Real.cos θ = x := by
      dsimp [θ]
      split_ifs
      · rw [Real.cos_neg, Real.cos_arccos hxR_mem.1 hxR_mem.2]
        field_simp [hR_pos.ne']
      · rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi, Real.cos_arccos hxR_mem.1 hxR_mem.2]
        field_simp [hR_pos.ne']
        ring
    have hsin_θ : R * Real.sin θ = y := by
      dsimp [θ]
      have hsq_sin : Real.sin (Real.arccos (x / R)) = Real.sqrt (1 - (x / R) ^ 2) :=
        Real.sin_arccos (x / R)
      have hsqrt : R * Real.sqrt (1 - (x / R) ^ 2) = |y| := by
        calc R * Real.sqrt (1 - (x / R) ^ 2)
            = Real.sqrt (R ^ 2) * Real.sqrt (1 - (x / R) ^ 2) := by rw [Real.sqrt_sq hR_pos.le]
          _ = Real.sqrt (R ^ 2 * (1 - (x / R) ^ 2)) := (Real.sqrt_mul (sq_nonneg R) _).symm
          _ = Real.sqrt (y ^ 2) := by
              congr 1
              rw [div_pow, mul_sub, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 hR_pos.ne')]
              linarith
          _ = |y| := Real.sqrt_sq_eq_abs y
      split_ifs with hy
      · rw [Real.sin_neg, mul_neg, hsq_sin, hsqrt, abs_of_nonpos hy, neg_neg]
      · rw [Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi, mul_one, mul_zero, sub_zero,
          hsq_sin, hsqrt, abs_of_pos (not_le.mp hy)]
    obtain ⟨s, hs_gt, hu_sq_le, hΦs⟩ := exists_s_of_R_gt_one hR_gt hθ_le
    set u : ℝ := uFn s
    set v : ℝ := vFn s
    set c : ℝ := Real.sqrt (R ^ 2 - u ^ 2) / v
    set ψ : ℝ := Real.arccos (u / R)
    have hv_pos : 0 < v := vFn_pos hs_gt
    have hcv : c * v = Real.sqrt (R ^ 2 - u ^ 2) := by
      dsimp [c]
      exact div_mul_cancel₀ _ hv_pos.ne'
    have huR_mem : u / R ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc]
      have habs : |u| ≤ R := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR_pos.le]
        exact Real.sqrt_le_sqrt hu_sq_le
      have : |u / R| ≤ 1 := by
        rw [abs_div, abs_of_pos hR_pos, div_le_one hR_pos]
        exact habs
      exact abs_le.mp this
    have hRcos_ψ : R * Real.cos ψ = u := by
      dsimp [ψ]
      rw [Real.cos_arccos huR_mem.1 huR_mem.2, mul_div_cancel₀ _ hR_pos.ne']
    have hRsin_ψ : R * Real.sin ψ = c * v := by
      dsimp [ψ]
      rw [Real.sin_arccos (u / R), hcv]
      calc R * Real.sqrt (1 - (u / R) ^ 2)
          = Real.sqrt (R ^ 2) * Real.sqrt (1 - (u / R) ^ 2) := by rw [Real.sqrt_sq hR_pos.le]
        _ = Real.sqrt (R ^ 2 * (1 - (u / R) ^ 2)) := (Real.sqrt_mul (sq_nonneg R) _).symm
        _ = Real.sqrt (R ^ 2 - u ^ 2) := by
            congr 1
            rw [div_pow, mul_sub, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 hR_pos.ne')]
    have hX : u * Real.cos c + c * v * Real.sin c = x := by
      rw [← hRcos_ψ, ← hRsin_ψ]
      calc R * Real.cos ψ * Real.cos c + R * Real.sin ψ * Real.sin c
          = R * (Real.cos ψ * Real.cos c + Real.sin ψ * Real.sin c) := by ring
        _ = R * Real.cos (ψ - c) := by rw [Real.cos_sub]
        _ = R * Real.cos θ := by rw [show ψ - c = θ from hΦs]
        _ = x := hcos_θ
    have hY : c * v * Real.cos c - u * Real.sin c = y := by
      rw [← hRcos_ψ, ← hRsin_ψ]
      calc R * Real.sin ψ * Real.cos c - R * Real.cos ψ * Real.sin c
          = R * (Real.sin ψ * Real.cos c - Real.cos ψ * Real.sin c) := by ring
        _ = R * Real.sin (ψ - c) := by rw [Real.sin_sub]
        _ = R * Real.sin θ := by rw [show ψ - c = θ from hΦs]
        _ = y := hsin_θ
    set a : ℝ := (p * Real.cos c - q * Real.sin c) / v
    set b : ℝ := (p * Real.sin c + q * Real.cos c) / v
    set B : M2 := !![a, b + c; b - c, -a]
    refine ⟨B, ?_⟩
    have habc : a ^ 2 + b ^ 2 - c ^ 2 = deltaFn s := by
      have hab : (a ^ 2 + b ^ 2) * v ^ 2 = p ^ 2 + q ^ 2 := by
        dsimp [a, b]
        have hcs := Real.cos_sq_add_sin_sq c
        field_simp [hv_pos.ne']
        nlinarith
      have hcv2 : c ^ 2 * v ^ 2 = R ^ 2 - u ^ 2 := by
        have := congrArg (· ^ 2) hcv
        rw [mul_pow, Real.sq_sqrt (by linarith)] at this
        exact this
      have hident := uFn_sq_sub_delta_vFn_sq s
      have hmul : (a ^ 2 + b ^ 2 - c ^ 2) * v ^ 2 = deltaFn s * v ^ 2 := by
        calc (a ^ 2 + b ^ 2 - c ^ 2) * v ^ 2
            = (a ^ 2 + b ^ 2) * v ^ 2 - c ^ 2 * v ^ 2 := by ring
          _ = (p ^ 2 + q ^ 2) - (R ^ 2 - u ^ 2) := by rw [hab, hcv2]
          _ = u ^ 2 - 1 := by linarith
          _ = deltaFn s * v ^ 2 := by linarith
      exact mul_right_cancel₀ (pow_ne_zero 2 hv_pos.ne') hmul
    have hBsq : B ^ 2 = deltaFn s • (1 : M2) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [B, sq, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
    have hexpB : NormedSpace.exp B = u • (1 : M2) + v • B :=
      exp_of_sq_eq_deltaFn B s hBsq
    have hskew : (1 / 2 : ℝ) • (Bᵀ - B) = (-c) • J := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [B, J] <;> ring
    rw [hexpB, hskew, exp_neg_smul_J, hG]
    have hva : v * a = p * Real.cos c - q * Real.sin c := by
      dsimp [a]; exact mul_div_cancel₀ _ hv_pos.ne'
    have hvb : v * b = p * Real.sin c + q * Real.cos c := by
      dsimp [b]; exact mul_div_cancel₀ _ hv_pos.ne'
    have hcs := Real.cos_sq_add_sin_sq c
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, J, Matrix.mul_apply, Fin.sum_univ_two]
    · calc x + p = (u * Real.cos c + c * v * Real.sin c) + p * (Real.cos c ^ 2 + Real.sin c ^ 2) := by rw [hX, hcs]; ring
        _ = (u + v * a) * Real.cos c + (v * b + v * c) * Real.sin c := by
            rw [hva, hvb]; ring
        _ = _ := by ring
    · calc q + y = q * (Real.cos c ^ 2 + Real.sin c ^ 2) + (c * v * Real.cos c - u * Real.sin c) := by rw [hY, hcs]; ring
        _ = (u + v * a) * (-Real.sin c) + (v * b + v * c) * Real.cos c := by
            rw [hva, hvb]; ring
        _ = _ := by ring
    · calc q - y = q * (Real.cos c ^ 2 + Real.sin c ^ 2) - (c * v * Real.cos c - u * Real.sin c) := by rw [hY, hcs]; ring
        _ = (v * b - v * c) * Real.cos c + (u + -(v * a)) * Real.sin c := by
            rw [hva, hvb]; ring
        _ = _ := by ring
    · calc x - p = (u * Real.cos c + c * v * Real.sin c) - p * (Real.cos c ^ 2 + Real.sin c ^ 2) := by rw [hX, hcs]; ring
        _ = (v * b - v * c) * (-Real.sin c) + (u + -(v * a)) * Real.cos c := by
            rw [hva, hvb]; ring
        _ = _ := by ring

lemma solve_gl2 (G : M2) (hdet : 0 < G.det) :
    ∃ B : M2, G = NormedSpace.exp B * NormedSpace.exp ((1 / 2 : ℝ) • (Bᵀ - B)) := by
  set d : ℝ := Real.sqrt G.det
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hdet
  set G₁ : M2 := d⁻¹ • G
  have hdet₁ : G₁.det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin]
    have hd2 : d ^ 2 = G.det := Real.sq_sqrt hdet.le
    rw [inv_pow, hd2, inv_mul_cancel₀ hdet.ne']
  obtain ⟨B₁, hB₁⟩ := solve_sl2 G₁ hdet₁
  set t : ℝ := Real.log d
  refine ⟨t • (1 : M2) + B₁, ?_⟩
  have hcomm : Commute (t • (1 : M2)) B₁ :=
    (Commute.one_left B₁).smul_left t
  have hexp_add : NormedSpace.exp (t • (1 : M2) + B₁) = d • NormedSpace.exp B₁ := by
    rw [Matrix.exp_add_of_commute (t • (1 : M2)) B₁ hcomm, exp_smul_one, Real.exp_log hd_pos,
      smul_mul_assoc, one_mul]
  have hskew : (t • (1 : M2) + B₁)ᵀ - (t • (1 : M2) + B₁) = B₁ᵀ - B₁ := by
    simp [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]
  rw [hexp_add, hskew, smul_mul_assoc, ← hB₁]
  simp [G₁, smul_smul, mul_inv_cancel₀ hd_pos.ne']

end OMA.P_mo_438917

theorem OMA.solution : type_of% @OMA.S_mo_438917.main :=
  OMA.P_mo_438917.solve_gl2
