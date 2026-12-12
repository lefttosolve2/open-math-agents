import OMAStatements.S_oeis_a171889
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.List.Basic

/-!
Source: https://oeis.org/A171889 and https://oeis.org/A181391
Credit: @cphysics2001

A zero after the initial term records a first appearance at the preceding
index. Two bounds on the number of distinct entries determine its growth rate.
They also force at least one new zero in every fixed relative terminal window.
-/

namespace OMA.R_oeis_a171889_R1

open OMA.S_oeis_a171889 Filter
open scoped Topology

private theorem history_cons (n : ℕ) : ∃ x, history (n + 1) = x :: history n := by
  cases h : history n with
  | nil => exact ⟨0, by rw [history, h]⟩
  | cons x xs => exact ⟨_, by rw [history, h]⟩

private theorem zeros_succ (n : ℕ) :
    (history (n + 1)).count 0 = (history n).toFinset.card + 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨x, hx⟩ := history_cons n
    rw [history, hx, List.toFinset_cons]
    change ((if x ∈ history n then (history n).idxOf x + 1 else 0) :: x :: history n).count 0 = _
    by_cases hmem : x ∈ history n
    · have hfin : x ∈ (history n).toFinset := List.mem_toFinset.mpr hmem
      rw [if_pos hmem, Finset.insert_eq_of_mem hfin]
      have hcons : (x :: history n).count 0 = (history n).toFinset.card + 1 := by
        rwa [← hx]
      simpa using hcons
    · have hfin : x ∉ (history n).toFinset := fun h => hmem (List.mem_toFinset.mp h)
      rw [if_neg hmem, Finset.card_insert_of_notMem hfin]
      have hcons : (x :: history n).count 0 = (history n).toFinset.card + 1 := by
        rwa [← hx]
      simp [hcons, Nat.add_assoc]

private theorem more_zeros_last_index (m n : ℕ) (h : m ≤ n)
    (hz : (history m).count 0 < (history n).count 0) : (history n).idxOf 0 < n - m := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    rw [hm] at hz
    exact (lt_irrefl _ hz).elim
  | succ n ih =>
    have hmn : m ≤ n := by
      by_contra hm
      have hm' : m = n + 1 := by omega
      subst m
      omega
    obtain ⟨x, hx⟩ := history_cons n
    rw [hx] at hz ⊢
    by_cases hzero : x = 0
    · rw [List.idxOf_cons_eq _ hzero]
      omega
    · rw [List.idxOf_cons_ne _ hzero]
      have hz' : (history m).count 0 < (history n).count 0 := by simpa [hzero] using hz
      have hrec := ih hmn hz'
      omega

private theorem floor_log_ratio {r : ℝ} (hr : 0 < r) :
    let m := fun n : ℕ => ⌊r * (n : ℝ)⌋₊
    Tendsto (fun n : ℕ => Real.log ((m n : ℕ) : ℝ) / Real.log (n : ℝ)) atTop (𝓝 1) := by
  intro m
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hm : Tendsto m atTop atTop := tendsto_nat_floor_mul_atTop r hr
  have hratio : Tendsto (fun n : ℕ => ((m n : ℕ) : ℝ) / n) atTop (𝓝 r) :=
    (tendsto_nat_floor_mul_div_atTop hr.le).comp hcast
  have hlog := (Real.continuousAt_log hr.ne').tendsto.comp hratio
  have hsmall := hlog.div_atTop (Real.tendsto_log_atTop.comp hcast)
  have hlim := hsmall.const_add (1 : ℝ)
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ), hm.eventually (eventually_gt_atTop (0 : ℕ))] with n hn hmn
  have hn' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hm' : 0 < ((m n : ℕ) : ℝ) := by exact_mod_cast hmn
  have hl : Real.log (n : ℝ) ≠ 0 := (Real.log_pos hn').ne'
  change 1 + Real.log (((m n : ℕ) : ℝ) / n) / Real.log (n : ℝ) = _
  rw [Real.log_div hm'.ne' (by positivity), sub_div, div_self hl]
  ring

private theorem last_index_rate (D : ℕ → ℕ)
    (hD : ∀ n, (history (n + 1)).count 0 = D n + 1)
    (hlim : Tendsto (fun n : ℕ => (D (n - 1) : ℝ) * (Real.log n / Real.log 10) / n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => ((n - 1 - (history n).idxOf 0 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    let r := (max b 0 + 1) / 2
    have hb' : b < r := by dsimp only [r]; have := le_max_left b 0; cases max_cases b 0 <;> linarith
    have hr : 0 < r := by dsimp only [r]; linarith only [le_max_right b 0]
    have hr' : r < 1 := by dsimp only [r]; linarith only [max_lt hb zero_lt_one]
    let m := fun n : ℕ => ⌊r * (n : ℝ)⌋₊
    have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hm : Tendsto m atTop atTop := tendsto_nat_floor_mul_atTop r hr
    have hratio : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 r) :=
      (tendsto_nat_floor_mul_div_atTop hr.le).comp hcast
    have hlog := floor_log_ratio hr
    have hlog' := hlog.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    simp only [inv_one] at hlog'
    have hscale := ((hlim.comp hm).mul hratio).mul hlog'
    simp only [one_mul, mul_one] at hscale
    have hscale' : Tendsto (fun n : ℕ => (D (m n - 1) : ℝ) * (Real.log n / Real.log 10) / n)
        atTop (𝓝 r) := by
      refine hscale.congr' ?_
      filter_upwards [eventually_ge_atTop (2 : ℕ), hm.eventually (eventually_ge_atTop (2 : ℕ))] with n hn hmn
      have hn' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
      have hm' : (1 : ℝ) < (m n : ℝ) := by exact_mod_cast (show 1 < m n by omega)
      have hmn' : (m n : ℝ) ≠ 0 := by positivity
      have hln : Real.log (n : ℝ) ≠ 0 := (Real.log_pos hn').ne'
      have hlm : Real.log (m n : ℝ) ≠ 0 := (Real.log_pos hm').ne'
      have h10 : Real.log (10 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
      change ((D (m n - 1) : ℝ) * (Real.log (m n : ℝ) / Real.log 10) / m n) * ((m n : ℝ) / n) *
        (Real.log (m n : ℝ) / Real.log (n : ℝ))⁻¹ = _
      rw [inv_div]
      field_simp
    have hdiff := hlim.sub hscale'
    filter_upwards [hdiff.eventually (lt_mem_nhds (sub_pos.mpr hr')),
      hratio.eventually (lt_mem_nhds hb'), eventually_ge_atTop (2 : ℕ),
      hm.eventually (eventually_ge_atTop (2 : ℕ))] with n hdiffn hratio' hn hmn
    have hn' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hlogpos : 0 < Real.log (n : ℝ) / Real.log 10 :=
      div_pos (Real.log_pos hn') (Real.log_pos (by norm_num))
    have hd : D (m n - 1) < D (n - 1) := by
      change 0 < (D (n - 1) : ℝ) * (Real.log n / Real.log 10) / n -
        (D (m n - 1) : ℝ) * (Real.log n / Real.log 10) / n at hdiffn
      by_contra! hd
      have hd' : (D (n - 1) : ℝ) ≤ D (m n - 1) := by exact_mod_cast hd
      have he := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd' hlogpos.le)
        (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      linarith only [he, hdiffn]
    have hzeros : (history (m n)).count 0 < (history n).count 0 := by
      have h₁ := hD (m n - 1)
      have h₂ := hD (n - 1)
      rw [show m n - 1 + 1 = m n by omega] at h₁
      rw [show n - 1 + 1 = n by omega] at h₂
      omega
    have hmnle : m n ≤ n := by
      have hmreal : (m n : ℝ) ≤ r * (n : ℝ) := Nat.floor_le (mul_nonneg hr.le (Nat.cast_nonneg n))
      have hle := mul_le_mul_of_nonneg_right hr'.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have hle' : (m n : ℝ) ≤ (n : ℝ) := hmreal.trans (by simpa only [one_mul] using hle)
      exact_mod_cast hle'
    have hidx := more_zeros_last_index (m n) n hmnle hzeros
    exact hratio'.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast (show m n ≤ n - 1 - (history n).idxOf 0 by omega)) (Nat.cast_nonneg n))
  · intro b hb
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hle : n - 1 - (history n).idxOf 0 ≤ n := by omega
    exact ((div_le_iff₀ hn').2 (by simpa only [one_mul] using (show ((n - 1 - (history n).idxOf 0 : ℕ) : ℝ) ≤ n by exact_mod_cast hle))).trans_lt hb

/-- The prefix range size eventually lies above every constant fraction
of `n / log₁₀ n` with fraction less than one. -/
def H1 : Prop := ∀ c : ℝ, c < 1 → ∀ᶠ n : ℕ in atTop,
  c < ((history (n - 1)).toFinset.card : ℝ) * (Real.log n / Real.log 10) / n

/-- The prefix range size eventually lies below every constant multiple
of `n / log₁₀ n` with multiplier greater than one. -/
def H2 : Prop := ∀ c : ℝ, 1 < c → ∀ᶠ n : ℕ in atTop,
  ((history (n - 1)).toFinset.card : ℝ) * (Real.log n / Real.log 10) / n < c

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a171889.main := by
  intro h₁ h₂
  let D := fun n : ℕ => (history n).toFinset.card
  have hD : Tendsto (fun n : ℕ => (D (n - 1) : ℝ) * (Real.log n / Real.log 10) / n) atTop (𝓝 1) :=
    tendsto_order.2 ⟨h₁, h₂⟩
  have hlast := last_index_rate D zeros_succ hD
  have hout := hlast.div hD (by norm_num : (1 : ℝ) ≠ 0)
  rw [div_one] at hout
  refine hout.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hz : (history n).count 0 - 1 = D (n - 1) := by
    have h := zeros_succ (n - 1)
    rw [show n - 1 + 1 = n by omega] at h
    dsimp only [D]
    omega
  simp only [Pi.div_apply, meanGap, hz]
  rw [div_div_div_cancel_right₀ hn', div_div]

end OMA.R_oeis_a171889_R1
