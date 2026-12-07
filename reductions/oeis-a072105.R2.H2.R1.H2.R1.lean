import OMAReductions.R_oeis_a072105_R2_H2_R1
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

namespace OMA.R_oeis_a072105_R2_H2_R1_H2_R1

open OMA.S_oeis_a072105 Filter Finset
open scoped Topology

private noncomputable def ratio (x n : ℕ) : ℝ := (cSeq (x : ℤ) n : ℝ) / n

private noncomputable def proxy (x k : ℕ) : ℝ :=
  let n := 2 * (k + 1)
  if Even (cSeq (x : ℤ) n) then (3 * ratio x n / 2 + 1) / 2
  else (3 * ratio x n - 1) / 2

private noncomputable def paired (x k : ℕ) : ℝ :=
  (ratio x (2 * k + 2) + ratio x (2 * k + 3)) / 2

private noncomputable def total (x n : ℕ) : ℝ := ∑ i ∈ Icc 1 n, ratio x i

private theorem next (x : ℤ) (n : ℕ) (hn : 0 < n) :
    cSeq x (n + 1) = if Even (cSeq x n) then cSeq x n / 2 + (n : ℤ)
      else 2 * cSeq x n - (n : ℤ) := by
  cases n with
  | zero => omega
  | succ n => rfl

private theorem positive_orbit (x : ℕ) (hx : 3 ≤ x) (n : ℕ) :
    3 ≤ cSeq (x : ℤ) (n + 1) ∧ (n : ℤ) + 2 ≤ cSeq (x : ℤ) (n + 1) := by
  induction n with
  | zero => simp [cSeq]; omega
  | succ n ih =>
    rw [next _ (n + 1) (by omega)]
    simp only [Nat.cast_add, Nat.cast_one, Int.even_iff]
    split_ifs <;> omega

private theorem normalized_error_tends_zero
    (cap : ∀ x : ℤ, ∃ N : ℕ, ∀ n ≥ N, 3 * cSeq x n ≤ 46 * (n : ℤ))
    (x s b : ℕ) (hx : 3 ≤ x) (hs : 0 < s) :
    Tendsto (fun m : ℕ => ratio x (2 * m + s) / (2 * ((m + b : ℕ) : ℝ))) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := cap (x : ℤ)
  have hr : ∀ᶠ m : ℕ in atTop, 0 ≤ ratio x (2 * m + s) ∧ ratio x (2 * m + s) ≤ 46 / 3 := by
    filter_upwards [eventually_ge_atTop N] with m hm
    have hn : 0 < 2 * m + s := by omega
    have hd : (0 : ℝ) < ((2 * m + s : ℕ) : ℝ) := by exact_mod_cast hn
    have hz := (positive_orbit x hx (2 * m + s - 1)).1
    rw [show 2 * m + s - 1 + 1 = 2 * m + s by omega] at hz
    have hh := hN (2 * m + s) (by omega)
    have hreal : 3 * (cSeq (x : ℤ) (2 * m + s) : ℝ) ≤ 46 * ((2 * m + s : ℕ) : ℝ) := by
      exact_mod_cast hh
    exact ⟨div_nonneg (by exact_mod_cast (show 0 ≤ cSeq (x : ℤ) (2 * m + s) by omega)) hd.le,
      (div_le_iff₀ hd).mpr (by linarith)⟩
  apply squeeze_zero' (hr.mono fun m hm => div_nonneg hm.1 (by positivity))
    (hr.mono fun m hm => div_le_div_of_nonneg_right hm.2 (by positivity))
  simpa only [Function.comp_def, div_div, mul_assoc, mul_comm, mul_left_comm] using
    (tendsto_const_div_atTop_nhds_zero_nat ((46 : ℝ) / 3 / 2)).comp (tendsto_add_atTop_nat b)

private theorem proxy_minus_paired (x k : ℕ) :
    paired x k = proxy x k - ratio x (2 * k + 3) / (2 * ((k + 1 : ℕ) : ℝ)) / 2 := by
  let n := 2 * (k + 1)
  have hn : 0 < n := by omega
  have hd : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hd' : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hs := next (x : ℤ) n hn
  have n_eq : 2 * k + 2 = n := by omega
  have n_one : 2 * k + 3 = n + 1 := by omega
  have n_cast : (2 * ((k + 1 : ℕ) : ℝ)) = (n : ℝ) := by simp [n]
  rw [paired, proxy, n_eq, n_one, n_cast]
  change (ratio x n + ratio x (n + 1)) / 2 =
    (if Even (cSeq (x : ℤ) n) then (3 * ratio x n / 2 + 1) / 2 else
      (3 * ratio x n - 1) / 2) - ratio x (n + 1) / (n : ℝ) / 2
  have cast_succ : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_num
  by_cases h : Even (cSeq (x : ℤ) n)
  · rw [if_pos h] at hs ⊢
    obtain ⟨a, ha⟩ := h
    have hi : cSeq (x : ℤ) (n + 1) = a + (n : ℤ) := by omega
    unfold ratio
    rw [hi, ha]
    push_cast
    field_simp [hd.ne', hd'.ne', ← cast_succ] <;> ring
  · rw [if_neg h] at hs ⊢
    unfold ratio
    rw [hs]
    push_cast
    field_simp [hd.ne', hd'.ne', ← cast_succ] <;> ring

private theorem total_step (x n : ℕ) : total x (n + 1) = total x n + ratio x (n + 1) := by
  have split : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  unfold total
  rw [split, sum_insert (by simp)]
  ring

private theorem total_odd (x m : ℕ) :
    total x (2 * m + 1) = (x : ℝ) + 2 * ∑ k ∈ range m, paired x k := by
  induction m with
  | zero => simp [total, ratio, cSeq]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = ((2 * m + 1) + 1) + 1 by omega, total_step, total_step,
      ih, sum_range_succ, paired]
    ring

private theorem even_limit
    (cap : ∀ x : ℤ, ∃ N : ℕ, ∀ n ≥ N, 3 * cSeq x n ≤ 46 * (n : ℤ))
    (x : ℕ) (hx : 3 ≤ x) (C : ℝ)
    (hproxy : Tendsto (fun m : ℕ => (m⁻¹ : ℝ) * ∑ k ∈ range m, proxy x k) atTop (𝓝 C)) :
    Tendsto (fun m : ℕ => total x (2 * m) / (2 * (m : ℝ))) atTop (𝓝 C) := by
  have hdiff := ((normalized_error_tends_zero cap x 3 1 hx (by decide)).div_const 2)
  simp only [zero_div] at hdiff
  have hdiffAvg := hdiff.cesaro
  have hpaired : Tendsto (fun m : ℕ => (m⁻¹ : ℝ) * ∑ k ∈ range m, paired x k) atTop (𝓝 C) := by
    have ht := hproxy.sub hdiffAvg
    rw [sub_zero] at ht
    apply ht.congr
    intro m
    rw [← mul_sub, ← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun k _ => (proxy_minus_paired x k).symm
  have hfirst : Tendsto (fun m : ℕ => (x : ℝ) / (2 * (m : ℝ))) atTop (𝓝 0) := by
    simpa only [div_div] using tendsto_const_div_atTop_nhds_zero_nat ((x : ℝ) / 2)
  have hlast := normalized_error_tends_zero cap x 1 0 hx (by decide)
  have h := (hpaired.add hfirst).sub hlast
  simp only [add_zero, sub_zero, Nat.add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hd : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hsum : total x (2 * m) = (x : ℝ) + 2 * ∑ k ∈ range m, paired x k - ratio x (2 * m + 1) := by
    exact eq_sub_of_add_eq (by simpa only [total_step] using total_odd x m)
  rw [hsum]
  field_simp [hd]
  ring

/-- A seed-independent eventual linear upper bound needed to change denominators. -/
def H1 : Prop := ∀ x : ℤ, ∃ N : ℕ, ∀ n ≥ N, 3 * cSeq x n ≤ 46 * (n : ℤ)

/-- A single Cesàro limit over even-time values and their parity-weighted slopes. -/
def H2 : Prop := ∃ C : ℝ, 4 < C ∧ C < 5 ∧ ∀ x : ℕ, (x = 3 ∨ x = 5 ∨ x > 6) →
  Tendsto (fun m : ℕ => (m⁻¹ : ℝ) * ∑ k ∈ range m, proxy x k) atTop (𝓝 C)

theorem main : H1 → H2 → OMA.R_oeis_a072105_R2_H2_R1.H2 := by
  intro cap hmean
  obtain ⟨C, hClo, hChi, mean⟩ := hmean
  refine ⟨C, hClo, hChi, ?_⟩
  intro x hx T hT hs δ hδ
  have hsmall : Tendsto (fun k : ℕ => T k / 2) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    have hbig := (hT.tendsto_atTop.eventually_ge_atTop (2 * b))
    exact hbig.mono fun k hk => by omega
  have hTlim := (even_limit cap x (by omega) C (mean x hx)).comp hsmall
  have hsamp : Tendsto (fun k => total x (T k) / (T k : ℝ)) atTop (𝓝 C) := by
    refine hTlim.congr fun k => ?_
    have he : T k = 2 * (T k / 2) := by have := (Nat.even_iff.mp (hs k).1); omega
    have hc : 2 * ((T k / 2 : ℕ) : ℝ) = (T k : ℝ) := by exact_mod_cast he.symm
    change total x (2 * (T k / 2)) / (2 * ((T k / 2 : ℕ) : ℝ)) = _
    rw [hc, ← he]
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hsamp δ hδ
  refine ⟨max K 1, fun k hk => ?_⟩
  have hpos : (0 : ℝ) < T k := by
    have ht := hT (show 0 < k by omega)
    exact_mod_cast (show 0 < T k by omega)
  have he := hK k (by omega)
  rw [Real.dist_eq] at he
  change |total x (T k) - C * (T k : ℝ)| ≤ δ * (T k : ℝ)
  have hbalance : total x (T k) - C * (T k : ℝ) =
      (total x (T k) / (T k : ℝ) - C) * (T k : ℝ) := by field_simp [hpos.ne']
  rw [hbalance, abs_mul, abs_of_nonneg hpos.le]
  exact mul_le_mul_of_nonneg_right he.le hpos.le

end OMA.R_oeis_a072105_R2_H2_R1_H2_R1
