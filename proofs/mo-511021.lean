import OMAStatements.S_mo_511021

-- Problem: mo-511021 (statement written in this run, statements/mo-511021.lean)
-- Credit: @julianibarz

open Filter
open scoped Topology

namespace OMA.Mo511021

open OMA.S_mo_511021

-- The error from using the right endpoint is bounded by a difference of reciprocals.
private lemma log_step {x y K : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≤ y) (hk : y - x ≤ K) :
    0 ≤ Real.log y - Real.log x - (y - x) / y ∧
      Real.log y - Real.log x - (y - x) / y ≤ K * (x⁻¹ - y⁻¹) := by
  have hlo := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
  have hup := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne', inv_div] at hlo
  rw [Real.log_div hy.ne' hx.ne'] at hup
  have h₁ : (y - x) / y = 1 - x / y := by
    field_simp [hy.ne']
  have h₂ : y / x - 1 - (y - x) / y = (y - x) * (x⁻¹ - y⁻¹) := by
    field_simp [hx.ne', hy.ne']
  have hinv : 0 ≤ x⁻¹ - y⁻¹ := sub_nonneg.mpr (inv_anti₀ hx hxy)
  constructor
  · rw [h₁]
    linarith
  · calc
      _ ≤ y / x - 1 - (y - x) / y := sub_le_sub_right hup _
      _ = (y - x) * (x⁻¹ - y⁻¹) := h₂
      _ ≤ _ := mul_le_mul_of_nonneg_right hk hinv

-- The reciprocal differences telescope, so the error has a finite limit.
private lemma quadrature {x y : ℕ → ℝ} {K : ℝ}
    (x0 : x 0 = 1) (y0 : y 0 = 1) (hx : ∀ n, 0 < x n) (hk : 0 ≤ K)
    (hstep : ∀ n, x n ≤ x (n + 1) ∧ x (n + 1) - x n ≤ K)
    (hy : ∀ n, y (n + 1) = y n + (x (n + 1) - x n) / x (n + 1))
    (hxTop : Tendsto x atTop atTop) :
    Tendsto y atTop atTop ∧ ∃ c : ℝ, (1 - K ≤ c ∧ c ≤ 1) ∧
      Tendsto (fun n => y n - Real.log (x n)) atTop (𝓝 c) := by
  let d : ℕ → ℝ := fun n => y n - Real.log (x n)
  have hd0 : d 0 = 1 := by simp [d, x0, y0]
  have hdstep (n : ℕ) : 0 ≤ d n - d (n + 1) ∧
      d n - d (n + 1) ≤ K * ((x n)⁻¹ - (x (n + 1))⁻¹) := by
    have heq : d n - d (n + 1) =
        Real.log (x (n + 1)) - Real.log (x n) - (x (n + 1) - x n) / x (n + 1) := by
      dsimp [d]
      rw [hy n]
      ring
    rw [heq]
    exact log_step (hx n) (hx (n + 1)) (hstep n).1 (hstep n).2
  have hant : Antitone d := antitone_nat_of_succ_le (fun n => sub_nonneg.mp (hdstep n).1)
  have hlower (n : ℕ) : 1 - K + K * (x n)⁻¹ ≤ d n := by
    induction n with
    | zero => simp [x0, hd0]
    | succ n ih =>
        have h := (hdstep n).2
        rw [mul_sub] at h
        linarith
  have hlow (n : ℕ) : 1 - K ≤ d n :=
    le_trans (le_add_of_nonneg_right (mul_nonneg hk (inv_nonneg.mpr (hx n).le))) (hlower n)
  have hb : BddBelow (Set.range d) := ⟨1 - K, by
    rintro _ ⟨n, rfl⟩
    exact hlow n⟩
  have hlim : Tendsto d atTop (𝓝 (⨅ n, d n)) := tendsto_atTop_ciInf hant hb
  refine ⟨?_, ⨅ n, d n, ⟨le_ciInf hlow, (ciInf_le hb 0).trans_eq hd0⟩, hlim⟩
  have hxlog : Tendsto (fun n => Real.log (x n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hxTop
  refine tendsto_atTop.2 (fun a => ?_)
  filter_upwards [tendsto_atTop.1 hxlog (a + K)] with n hn
  have hh := hlow n
  dsimp [d] at hh
  linarith

private noncomputable def a (r n : ℕ) : ℝ := (M r n)⁻¹

private noncomputable def row (r n : ℕ) : ℝ := partialSum r (n + 1)

private lemma row_succ (r n : ℕ) : row r (n + 1) = row r n + a r (n + 1) := by
  unfold row partialSum a
  exact Finset.sum_range_succ _ _

private lemma a_succ (r n : ℕ) : a (r + 1) n = a r n / row r n := by
  simp [a, row, M, partialSum, div_eq_mul_inv, mul_comm]

private lemma a_zero (r : ℕ) : a r 0 = 1 := by
  induction r with
  | zero => norm_num [a, M]
  | succ r ih =>
      have h : row r 0 = a r 0 := by simp [row, partialSum, a]
      rw [a_succ, h, ih, div_one]

private lemma row_zero (r : ℕ) : row r 0 = 1 := by
  simpa [row, partialSum, a] using a_zero r

private lemma a_pos (r : ℕ) : ∀ n, 0 < a r n := by
  induction r with
  | zero => intro n; simp only [a, M, inv_pos]; positivity
  | succ r ih =>
      intro n
      rw [a_succ]
      refine div_pos (ih n) ?_
      change 0 < ∑ p ∈ Finset.range (n + 1), a r p
      exact Finset.sum_pos (fun p _ => ih p) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩

private lemma row_pos (r n : ℕ) : 0 < row r n := by
  change 0 < ∑ p ∈ Finset.range (n + 1), a r p
  exact Finset.sum_pos (fun p _ => a_pos r p) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩

private lemma one_add_a_le_row (r n : ℕ) : 1 + a r (n + 1) ≤ row r (n + 1) := by
  rw [row_succ]
  apply add_le_add_left
  rw [← row_zero r]
  have hmono : Monotone (row r) :=
    monotone_nat_of_le_succ (fun k => by rw [row_succ]; exact le_add_of_nonneg_right (a_pos r _).le)
  exact hmono (Nat.zero_le n)

private lemma a_bound (r : ℕ) : ∀ n, a r (n + 1) ≤ ((r : ℝ) + 2)⁻¹ := by
  induction r with
  | zero =>
      intro n
      simp only [a, M, Nat.cast_succ, Nat.cast_zero, zero_add]
      apply inv_anti₀ (by norm_num : (0 : ℝ) < 2)
      linarith [Nat.cast_nonneg (α := ℝ) n]
  | succ r ih =>
      intro n
      rw [a_succ, Nat.cast_succ]
      have hr : 0 < (r : ℝ) + 2 := by positivity
      have hw : 0 < (r : ℝ) + 1 + 2 := by positivity
      have hmul : a r (n + 1) * ((r : ℝ) + 2) ≤ 1 :=
        (le_div_iff₀ hr).mp (by simpa [one_div] using ih n)
      apply (div_le_iff₀ (row_pos r (n + 1))).2
      rw [← div_eq_inv_mul]
      apply (le_div_iff₀ hw).2
      have hrow := one_add_a_le_row r n
      nlinarith only [hmul, hrow]

private lemma shifted_nat_top :
    Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

private lemma base_quad :
    Tendsto (row 0) atTop atTop ∧ ∃ c : ℝ, (1 - 1 ≤ c ∧ c ≤ 1) ∧
      Tendsto (fun n : ℕ => row 0 n - Real.log ((n : ℝ) + 1)) atTop (𝓝 c) := by
  refine quadrature (x := fun n : ℕ => (n : ℝ) + 1) (by norm_num) (row_zero 0)
    (fun _ => by positivity) (by norm_num) (fun n => ?_) (fun n => ?_) shifted_nat_top
  · push_cast
    constructor <;> linarith
  · rw [row_succ]
    have hd : ((n + 1 : ℕ) : ℝ) + 1 - ((n : ℝ) + 1) = 1 := by push_cast; ring
    rw [hd, one_div]
    rfl

private lemma step_quad (r : ℕ) (hr : Tendsto (row r) atTop atTop) :
    Tendsto (row (r + 1)) atTop atTop ∧
    ∃ c : ℝ, (1 - ((r : ℝ) + 2)⁻¹ ≤ c ∧ c ≤ 1) ∧
      Tendsto (fun n => row (r + 1) n - Real.log (row r n)) atTop (𝓝 c) := by
  refine quadrature (row_zero r) (row_zero (r + 1)) (row_pos r)
    (by positivity) (fun n => ?_) (fun n => ?_) hr
  · rw [row_succ, add_sub_cancel_left]
    exact ⟨le_add_of_nonneg_right (a_pos r _).le, a_bound r n⟩
  · rw [row_succ (r + 1), a_succ, row_succ r, add_sub_cancel_left]

private lemma log_gap {x y : ℕ → ℝ} {c : ℝ}
    (hx : Tendsto x atTop atTop) (hy : ∀ n, 0 < y n)
    (hgap : Tendsto (fun n => y n - x n) atTop (𝓝 c)) :
    Tendsto (fun n => Real.log (y n) - Real.log (x n)) atTop (𝓝 0) := by
  have hi : Tendsto (fun n => (x n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hx
  have hz : Tendsto (fun n => (y n - x n) * (x n)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using hgap.mul hi
  have hn : Tendsto (fun n => 1 + (y n - x n) * (x n)⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hz
  have hpos : ∀ᶠ n in atTop, 0 < x n :=
    (tendsto_atTop.1 hx 1).mono (fun n h => zero_lt_one.trans_le h)
  have hratio : Tendsto (fun n => y n / x n) atTop (𝓝 1) := by
    apply hn.congr'
    filter_upwards [hpos] with n hn'
    field_simp [hn'.ne']
    ring
  have hp : ContinuousAt Real.log (1 : ℝ) := Real.continuousAt_log one_ne_zero
  have hl : Tendsto (fun n => Real.log (y n / x n)) atTop (𝓝 0) := by
    simpa only [Real.log_one, Function.comp_def] using hp.tendsto.comp hratio
  apply hl.congr'
  filter_upwards [hpos] with n hn'
  exact Real.log_div (hy n).ne' hn'.ne'

private lemma iter_top (r : ℕ) :
    Tendsto (fun n : ℕ => iterLog r ((n : ℝ) + 1)) atTop atTop := by
  induction r with
  | zero => simpa only [iterLog] using shifted_nat_top
  | succ r ih => simpa only [iterLog, Function.comp_def] using Real.tendsto_log_atTop.comp ih

private lemma row_limits (r : ℕ) :
    Tendsto (row r) atTop atTop ∧
    ∃ c : ℝ, (1 - ((r : ℝ) + 1)⁻¹ ≤ c ∧ c ≤ 1) ∧
      Tendsto (fun n : ℕ => row r n - iterLog (r + 1) ((n : ℝ) + 1)) atTop (𝓝 c) := by
  induction r with
  | zero => simpa [iterLog] using base_quad
  | succ r ih =>
      obtain ⟨ht, c, _, hc⟩ := ih
      obtain ⟨ht', d, hd, hlim⟩ := step_quad r ht
      have hlog := log_gap (iter_top (r + 1)) (row_pos r) hc
      refine ⟨ht', d, ?_, ?_⟩
      · simpa only [Nat.cast_succ, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num] using hd
      · have hs :
            (fun n : ℕ => row (r + 1) n - iterLog (r + 1 + 1) ((n : ℝ) + 1)) =
              (fun n : ℕ => (row (r + 1) n - Real.log (row r n)) +
                (Real.log (row r n) - Real.log (iterLog (r + 1) ((n : ℝ) + 1)))) := by
          funext n
          rw [iterLog]
          ring
        rw [hs]
        simpa only [add_zero] using hlim.add hlog

end OMA.Mo511021

open OMA.Mo511021

theorem OMA.solution : type_of% @OMA.S_mo_511021.main := by
  choose C hb hc using fun r => (row_limits r).2
  refine ⟨C, ?_, ?_⟩
  · intro r _
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [row, Nat.cast_add, Nat.cast_one] using hc r
  · have hi : Tendsto (fun r : ℕ => ((r : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp shifted_nat_top
    have hlo : Tendsto (fun r : ℕ => 1 - ((r : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hi
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
      (fun r => (hb r).1) (fun r => (hb r).2)
