import OMAStatements.S_mo_53067
import Mathlib

-- Problem: mo-53067
-- Upstream: https://mathoverflow.net/questions/53067
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux53067

open Filter Topology

lemma half_two (i : ℕ) : ((1:ℝ)/2)^i * 2^i = 1 := by
  rw [← mul_pow]; norm_num

lemma term_le (s : ℝ) (hs : 0 < s) (i : ℕ) : s / (s + 2^i) ≤ s * (1/2)^i := by
  have h2 := half_two i
  rw [div_le_iff₀ (by positivity)]
  have e : s * (1/2)^i * (s + 2^i) = s * s * (1/2)^i + s * ((1/2)^i * 2^i) := by ring
  have : 0 ≤ s * s * ((1:ℝ)/2)^i := by positivity
  rw [e, h2]; linarith

lemma summ (s : ℝ) (hs : 0 < s) : Summable fun i : ℕ => s / (s + (2:ℝ)^i) :=
  Summable.of_nonneg_of_le (fun i => by positivity) (term_le s hs)
    (summable_geometric_two.mul_left s)

lemma geom_le (n : ℕ) : ∑ i ∈ Finset.range n, (2:ℝ)^i ≤ 2^n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; linarith

lemma upper (s : ℝ) (hs : 0 < s) (n : ℕ) (hn : s < 2^(n+1)) :
    ∑' i : ℕ, s / (s + (2:ℝ)^i) ≤ n + 3 := by
  have hsum := summ s hs
  rw [← hsum.sum_add_tsum_nat_add (n+1)]
  have h1 : ∑ i ∈ Finset.range (n+1), s / (s + (2:ℝ)^i) ≤ n + 1 := by
    calc _ ≤ ∑ _i ∈ Finset.range (n+1), (1:ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          rw [div_le_one (by positivity)]
          have : (0:ℝ) < 2^i := by positivity
          linarith
      _ = n + 1 := by simp
  have h2 : ∑' j : ℕ, s / (s + (2:ℝ)^(j + (n+1))) ≤ 2 := by
    have hs2 : Summable fun j : ℕ => s / (s + (2:ℝ)^(j + (n+1))) :=
      (summable_nat_add_iff (f := fun i : ℕ => s / (s + (2:ℝ)^i)) (n+1)).2 hsum
    have hle : ∀ j : ℕ, s / (s + (2:ℝ)^(j + (n+1))) ≤ ((1:ℝ)/2)^j := by
      intro j
      rw [div_le_iff₀ (by positivity)]
      have e : ((1:ℝ)/2)^j * (s + 2^(j + (n+1))) = (1/2)^j * s + ((1/2)^j * 2^j) * 2^(n+1) := by
        rw [pow_add]; ring
      have : 0 ≤ ((1:ℝ)/2)^j * s := by positivity
      rw [e, half_two, one_mul]; linarith
    have := Summable.tsum_le_tsum hle hs2 summable_geometric_two
    rw [tsum_geometric_two] at this
    exact this
  linarith

lemma lower (s : ℝ) (hs : 0 < s) (n : ℕ) (hn : 2^n ≤ s) :
    (n:ℝ) - 1 ≤ ∑' i : ℕ, s / (s + (2:ℝ)^i) := by
  have hsum := summ s hs
  have h1 : ∑ i ∈ Finset.range n, s / (s + (2:ℝ)^i) ≤ ∑' i : ℕ, s / (s + (2:ℝ)^i) :=
    hsum.sum_le_tsum _ (fun i _ => by positivity)
  have h2 : ∑ i ∈ Finset.range n, (1 - (2:ℝ)^i / s) ≤ ∑ i ∈ Finset.range n, s / (s + (2:ℝ)^i) := by
    apply Finset.sum_le_sum
    intro i _
    rw [le_div_iff₀ (by positivity)]
    have hx : (2:ℝ)^i / s * s = 2^i := div_mul_cancel₀ _ hs.ne'
    have e : (1 - (2:ℝ)^i / s) * (s + 2^i) = s - (2:ℝ)^i / s * 2^i := by
      linear_combination (-1) * hx
    have : 0 ≤ (2:ℝ)^i / s * 2^i := by positivity
    rw [e]; linarith
  have h3 : ∑ i ∈ Finset.range n, (1 - (2:ℝ)^i / s) = n - (∑ i ∈ Finset.range n, (2:ℝ)^i) / s := by
    rw [Finset.sum_sub_distrib, Finset.sum_div]; simp
  have h4 : (∑ i ∈ Finset.range n, (2:ℝ)^i) / s ≤ 1 := by
    rw [div_le_one hs]; exact (geom_le n).trans hn
  linarith

lemma key (s : ℝ) (hs : 1 ≤ s) :
    |Real.log 2 * (∑' i : ℕ, s / (s + (2:ℝ)^i)) - Real.log s| ≤ 3 := by
  have hs0 : 0 < s := by linarith
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hs (by norm_num : (1:ℝ) < 2)
  have hu := upper s hs0 n hn2
  have hl := lower s hs0 n hn1
  have l0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have a1 : (n:ℝ) * Real.log 2 ≤ Real.log s := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hn1
  have a2 : Real.log s ≤ ((n:ℝ) + 1) * Real.log 2 := by
    have := Real.log_le_log hs0 hn2.le
    rw [Real.log_pow] at this
    push_cast at this; exact this
  have b1 := mul_le_mul_of_nonneg_left hu l0.le
  have b2 := mul_le_mul_of_nonneg_left hl l0.le
  rw [abs_le]; constructor <;> nlinarith

end OMA.Aux53067

theorem OMA.solution : type_of% @OMA.S_mo_53067.main := by
  intro c hc
  have l0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨fun i => (2:ℝ)^i, fun i => c * Real.log 2 * (2:ℝ)^i,
    pow_right_strictMono₀ (by norm_num), fun i => by positivity, fun i => by positivity, ?_, ?_⟩
  · intro s hs
    have e : (fun i : ℕ => c * Real.log 2 * (2:ℝ)^i * (1 / (s + 2^i) - 1 / 2^i))
        = fun i : ℕ => (-(c * Real.log 2)) * (s / (s + (2:ℝ)^i)) := by
      funext i
      have : (0:ℝ) < 2^i := by positivity
      field_simp
      ring
    rw [e]
    exact (OMA.Aux53067.summ s hs).mul_left _
  · have h0 : Filter.Tendsto (fun s : ℝ =>
        (Real.log 2 * (∑' i : ℕ, s / (s + (2:ℝ)^i)) - Real.log s) / Real.log s)
        Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_
        (Filter.Tendsto.div_atTop (tendsto_const_nhds (x := (3:ℝ))) Real.tendsto_log_atTop)
      filter_upwards [Filter.eventually_gt_atTop (1:ℝ)] with s hs
      have hl : 0 < Real.log s := Real.log_pos hs
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hl]
      exact div_le_div_of_nonneg_right (OMA.Aux53067.key s hs.le) hl.le
    have h1 := (h0.const_mul (-c)).const_add (-c)
    simp only [mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1:ℝ)] with s hs
    have hl : 0 < Real.log s := Real.log_pos hs
    have e : (fun i : ℕ => c * Real.log 2 * (2:ℝ)^i * (1 / (s + 2^i) - 1 / 2^i))
        = fun i : ℕ => (-(c * Real.log 2)) * (s / (s + (2:ℝ)^i)) := by
      funext i
      have : (0:ℝ) < 2^i := by positivity
      field_simp
      ring
    rw [e, tsum_mul_left]
    field_simp
    ring
