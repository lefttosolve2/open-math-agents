import OMAStatements.S_mo_348463
import Mathlib

open OMA.S_mo_348463 Filter MeasureTheory Set
open scoped Topology

private noncomputable def leftSum (f : ℝ → ℝ) (T : ℝ) (n : ℕ) :=
  (T / n) * ∑ i ∈ Finset.range n, f (i * (T / n))

private lemma cell_error (f : ℝ → ℝ) (hf : Continuous f) (a b ε : ℝ) (hab : a ≤ b)
    (hosc : ∀ s ∈ Icc a b, |f a - f s| ≤ ε) :
    |(b - a) * f a - ∫ s in a..b, f s| ≤ ε * (b - a) := by
  have bound : ‖∫ s in a..b, f a - f s‖ ≤ ε * |b - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [Set.uIoc_of_le hab] at hs
    exact (Real.norm_eq_abs _).trans_le (hosc s ⟨hs.1.le, hs.2⟩)
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hab)] at bound
  exact bound

private lemma error_bound {f : ℝ → ℝ} (hf : Continuous f) {T : ℝ} (hT : 0 < T)
    {n : ℕ} (hn : 0 < n) {ε : ℝ}
    (ho : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |s - t| ≤ T / n → |f s - f t| ≤ ε) :
    |leftSum f T n - ∫ s in (0 : ℝ)..T, f s| ≤ T * ε := by
  let d := T / (n : ℝ)
  let a := fun i : ℕ => i * d
  have hd : 0 < d := by unfold d; positivity
  have ha : Monotone a := fun i j hij =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hd.le
  have h0 : a 0 = 0 := by simp [a]
  have hN : a n = T := by
    dsimp [a, d]
    field_simp
  have step (i : ℕ) : a (i + 1) - a i = d := by simp [a, add_mul]
  have he (i : ℕ) (hi : i ∈ Finset.range n) :
      |d * f (a i) - ∫ s in a i..a (i+1), f s| ≤ ε * d := by
    have hu := Finset.mem_range.mp hi
    have hleft := ha (Nat.zero_le i)
    have hright := ha (Nat.succ_le_of_lt hu)
    rw [h0] at hleft
    rw [hN] at hright
    have hab := ha (Nat.le_succ i)
    have h := cell_error f hf (a i) (a (i+1)) ε hab (by
      intro s hs
      exact ho _ ⟨hleft, hab.trans hright⟩ _ ⟨hleft.trans hs.1, hs.2.trans hright⟩
        (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.1)]
            change s - a i ≤ d
            linarith [hs.2, step i]))
    rwa [step] at h
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := n)
    (μ := volume) (f := f) (fun _ _ => hf.intervalIntegrable _ _)
  rw [h0, hN] at hsum
  change |d * (∑ i ∈ Finset.range n, f (a i)) - _| ≤ _
  rw [← hsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum he).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  change n * d = T at hN
  exact le_of_eq (by linear_combination ε * hN)

private lemma quadrature {f : ℝ → ℝ} (hf : Continuous f) {T : ℝ} (hT : 0 < T) :
    Tendsto (leftSum f T) atTop (𝓝 (∫ s in (0 : ℝ)..T, f s)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 T) hf.continuousOn)
    (ε / T / 2) (by positivity)
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat T).eventually (gt_mem_nhds hδ)] with n hn hmesh
  rw [Real.dist_eq]
  have he : T * (ε / T / 2) < ε := by field_simp; linarith
  refine lt_of_le_of_lt (error_bound hf hT hn ?_) he
  intro s hs t ht hst
  simpa only [Real.dist_eq] using (h s hs t ht (by rw [Real.dist_eq]; exact hst.trans_lt hmesh)).le

theorem OMA.solution : type_of% @OMA.S_mo_348463.main := by
  intro Ω _ P W _ _ T hT A v _ hv X J hX hrn hito
  filter_upwards [hX, hrn, hito] with ω hx hr hi
  have h₁ : Continuous (fun s => deriv v (X ω s)) :=
    (contDiff_one_iff_deriv.mp hv).2.comp hx
  have h₂ : Continuous (fun s => v (X ω s) ^ 2) := (hv.continuous.comp hx).pow 2
  have hf : Continuous (correction v (X ω)) := h₁.add h₂
  let B := A (X ω T) - A (X ω 0)
  have he : (P.rnDeriv W ω).toReal =
      Real.exp (B - (∫ s in (0 : ℝ)..T, correction v (X ω) s) / 2) := by
    rw [hr]
    unfold B correction
    rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _), hi]
    congr 1
    ring
  rw [he]
  constructor
  · exact (tendsto_const_nhds (x := B) |>.sub ((quadrature hf hT).div_const 2)).rexp
  · intro n hn ε ho
    have hb := abs_le.mp (error_bound hf hT hn ho)
    change Real.exp _ * _ ≤ Real.exp (B - leftSum (correction v (X ω)) T n / 2) ∧
      Real.exp (B - leftSum (correction v (X ω)) T n / 2) ≤ Real.exp _ * _
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Real.exp_le_exp]
    constructor <;> linarith [hb.1, hb.2]
