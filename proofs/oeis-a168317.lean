import OMAStatements.S_oeis_a168317

-- Problem: oeis-a168317
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a168317.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A168317

open OMA.S_oeis_a168317
open Finset

theorem tab_len (m : ℕ) : (tab m).length = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [tab, ih]

theorem tab_lookup (m k : ℕ) (hk : k ≤ m) : (tab m).getD k 0 = a k := by
  induction m with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hk with rfl | h
    · rfl
    · unfold tab
      change ((tab m ++ _)[k]?).getD 0 = _
      rw [List.getElem?_append_left (by rw [tab_len]; omega)]
      exact ih (by omega)

theorem raw_rule (m : ℕ) :
    a (m+1) = ∑ k ∈ range (m+1), T m k * a k := by
  unfold a
  conv_lhs => unfold tab
  change ((tab m ++ _)[m+1]?).getD 0 = _
  rw [List.getElem?_append_right (by rw [tab_len]), tab_len, Nat.sub_self]
  change (∑ k ∈ range (m+1), T m k * (tab m).getD k 0) = _
  apply sum_congr rfl
  intro k hk
  rw [tab_lookup m k (by have := mem_range.mp hk; omega)]
  rfl

def window (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ j ∈ Ico ((n+1)/2) (n+1), f j

theorem band_sum (f : ℕ → ℕ) (i N : ℕ) (h : i ≤ N) :
    (∑ j ∈ range (N+1), B i j * f j) = window f i := by
  classical
  simp only [B, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, window]
  congr 1
  ext j
  simp only [mem_filter, mem_range, mem_Ico]
  omega

theorem recurrence (m : ℕ) : a (m+1) = window (window a) m := by
  rw [raw_rule]
  simp_rw [T, Finset.sum_mul]
  rw [Finset.sum_comm, ← band_sum (window a) m m le_rfl]
  apply sum_congr rfl
  intro j hj
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [band_sum a j m (by have := mem_range.mp hj; omega)]

theorem endpoint_le (f : ℕ → ℕ) (n : ℕ) : f n ≤ window f n := by
  apply Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
  apply mem_Ico.mpr
  omega

theorem row_le (n : ℕ) : window a n ≤ a (n+1) := by
  rw [recurrence]
  exact endpoint_le _ n

theorem mono_a : Monotone a :=
  monotone_nat_of_le_succ fun n => (endpoint_le a n).trans (row_le n)

theorem pos_a (n : ℕ) : 0 < a n := by
  have h : a 0 ≤ a n := mono_a (Nat.zero_le _)
  exact lt_of_lt_of_le (by decide : 0 < a 0) h

def dropped (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n % 2 = 0 then f (n/2) else 0

theorem prefix_window (f : ℕ → ℕ) (n : ℕ) :
    (∑ j ∈ range ((n+1)/2), f j) + window f n = ∑ j ∈ range (n+1), f j := by
  exact Finset.sum_range_add_sum_Ico f (by omega)

theorem window_step (f : ℕ → ℕ) (n : ℕ) :
    window f (n+1) + dropped f n = window f n + f (n+1) := by
  have hp := prefix_window f n
  have hq := prefix_window f (n+1)
  rw [sum_range_succ f (n := n+1)] at hq
  unfold dropped
  split_ifs with he
  · have h₁ : (n+1)/2 = n/2 := by omega
    have h₂ : (n+1+1)/2 = n/2+1 := by omega
    rw [h₁] at hp
    rw [h₂, sum_range_succ f (n := n/2)] at hq
    omega
  · have h₂ : (n+1+1)/2 = (n+1)/2 := by omega
    rw [h₂] at hq
    omega

theorem dropped_le (f : ℕ → ℕ) (n : ℕ) : dropped f n ≤ f (n/2) := by
  unfold dropped
  split <;> simp_all

theorem err_bound (n : ℕ) :
    |(a (n+3) : ℝ) - 3 * a (n+2) + a (n+1)| ≤ 3 * a ((n+1)/2+1) := by
  have h₁ := window_step (window a) n
  have h₂ := window_step (window a) (n+1)
  simp only [← recurrence] at h₁ h₂
  have h₃ := window_step a (n+1)
  have b₁ := (dropped_le (window a) n).trans ((row_le _).trans
    (mono_a (show n/2+1 ≤ (n+1)/2+1 by omega)))
  have b₂ := (dropped_le (window a) (n+1)).trans (row_le _)
  have b₃ := (dropped_le a (n+1)).trans
    (mono_a (Nat.le_succ ((n+1)/2)))
  change a (n+2) + dropped (window a) n = a (n+1) + window a (n+1) at h₁
  change a (n+3) + dropped (window a) (n+1) = a (n+2) + window a (n+2) at h₂
  change window a (n+2) + dropped a (n+1) = window a (n+1) + a (n+2) at h₃
  change dropped a (n+1) ≤ a ((n+1)/2+1) at b₃
  rw [abs_le]
  constructor
  · have h : 3 * a (n+2) ≤ a (n+3) + a (n+1) + 3 * a ((n+1)/2+1) := by omega
    have hr := (Nat.cast_le (α := ℝ)).mpr h
    push_cast at hr
    linarith
  · have h : a (n+3) + a (n+1) ≤ 3 * a (n+2) + 3 * a ((n+1)/2+1) := by omega
    have hr := (Nat.cast_le (α := ℝ)).mpr h
    push_cast at hr
    linarith

theorem tail_lower (n K : ℕ) (h : 2*K+6 ≤ n) : K * a (n/2+1) ≤ a n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  let b := (m+1)/2+1
  have sub : Ico b (b+K) ⊆ Ico ((m+1)/2) (m+1) := by
    intro j hj
    simp only [mem_Ico] at *
    dsimp [b] at *
    omega
  calc
    K * a b = ∑ _j ∈ Ico b (b+K), a b := by simp
    _ ≤ ∑ j ∈ Ico b (b+K), a j := by
      apply sum_le_sum
      intro j hj
      exact mono_a (mem_Ico.mp hj).1
    _ ≤ window a m := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intros
      omega
    _ ≤ a (m+1) := row_le m

end A168317

namespace A168317

open OMA.S_oeis_a168317 Filter

noncomputable def dominantRoot : ℝ := (3 + Real.sqrt 5) / 2

noncomputable def smallRoot : ℝ := (3 - Real.sqrt 5) / 2

theorem smallRoot_bounds : 0 ≤ smallRoot ∧ smallRoot ≤ 1/2 := by
  have hs := Real.sq_sqrt (by norm_num : 0 ≤ (5 : ℝ))
  have hu : Real.sqrt 5 ≤ 3 := by
    by_contra! h
    nlinarith only [hs, mul_self_lt_mul_self (by norm_num : 0 ≤ (3 : ℝ)) h]
  have hl : 2 ≤ Real.sqrt 5 := by
    by_contra! h
    nlinarith only [hs, mul_self_lt_mul_self (Real.sqrt_nonneg 5) h]
  unfold smallRoot
  constructor <;> linarith

theorem roots_product : smallRoot * dominantRoot = 1 := by
  unfold smallRoot dominantRoot
  nlinarith only [Real.sq_sqrt (by norm_num : 0 ≤ (5 : ℝ))]

noncomputable def deviation (n : ℕ) : ℝ :=
  (a (n+1) : ℝ) - dominantRoot * a n

noncomputable def deviationConst : ℝ := |deviation 1| + 6

theorem deviation_bound (n : ℕ) :
    |deviation (n+1)| ≤ deviationConst * a ((n+1)/2+1) := by
  have hC : 6 ≤ deviationConst := by
    unfold deviationConst
    linarith only [abs_nonneg (deviation 1)]
  have hC0 : 0 ≤ deviationConst := by linarith only [hC]
  induction n with
  | zero =>
    have h1nat : 1 ≤ a 1 := pos_a 1
    have h1 : (1 : ℝ) ≤ a 1 := by exact_mod_cast h1nat
    change |deviation 1| ≤ deviationConst * (a 1 : ℝ)
    calc
      |deviation 1| ≤ deviationConst := by unfold deviationConst; linarith
      _ = deviationConst * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hC0
  | succ n ih =>
    let E : ℝ := (a (n+3) : ℝ) - 3 * a (n+2) + a (n+1)
    let H : ℝ := a ((n+1)/2+1)
    have hH : 0 ≤ H := by dsimp [H]; positivity
    have hE : |E| ≤ 3 * H := err_bound n
    have hrec : deviation (n+2) = smallRoot * deviation (n+1) + E := by
      dsimp only [deviation, E]
      rw [mul_sub, ← mul_assoc smallRoot dominantRoot, roots_product, one_mul]
      rw [show smallRoot = 3 - dominantRoot by unfold smallRoot dominantRoot; ring]
      ring
    have hinc : H ≤ (a ((n+2)/2+1) : ℝ) := by
      dsimp only [H]
      exact_mod_cast mono_a (show (n+1)/2+1 ≤ (n+2)/2+1 by omega)
    change |deviation (n+2)| ≤ deviationConst * (a ((n+2)/2+1) : ℝ)
    calc
      |deviation (n+2)| ≤ |smallRoot * deviation (n+1)| + |E| := by
        rw [hrec]
        exact abs_add_le _ _
      _ = smallRoot * |deviation (n+1)| + |E| := by
        rw [abs_mul, abs_of_nonneg smallRoot_bounds.1]
      _ ≤ smallRoot * (deviationConst * H) + 3 * H :=
        add_le_add (mul_le_mul_of_nonneg_left ih smallRoot_bounds.1) hE
      _ ≤ (1/2) * (deviationConst * H) + 3 * H :=
        add_le_add (mul_le_mul_of_nonneg_right smallRoot_bounds.2 (mul_nonneg hC0 hH)) le_rfl
      _ ≤ deviationConst * H := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hC) hH]
      _ ≤ _ := mul_le_mul_of_nonneg_left hinc hC0

theorem ratio_limit : Tendsto (fun n : ℕ => (a (n+1) : ℝ) / a n) atTop
    (nhds dominantRoot) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (deviationConst / ε)
  refine ⟨2*K+6, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := by omega
  have hA : 0 < (a n : ℝ) := by exact_mod_cast pos_a n
  have hH : 0 < (a (n/2+1) : ℝ) := by exact_mod_cast pos_a (n/2+1)
  have hb : |deviation n| ≤ deviationConst * (a (n/2+1) : ℝ) := by
    simpa only [Nat.sub_add_cancel hn1] using deviation_bound (n-1)
  have ht : (K : ℝ) * (a (n/2+1) : ℝ) ≤ a n := by exact_mod_cast tail_lower n K hn
  have hK' := (div_lt_iff₀ hε).mp hK
  have hdist : (a (n+1) : ℝ) / a n - dominantRoot = deviation n / a n := by
    unfold deviation
    field_simp [hA.ne']
  rw [Real.dist_eq, hdist, abs_div, abs_of_pos hA, div_lt_iff₀ hA]
  calc
    |deviation n| ≤ deviationConst * (a (n/2+1) : ℝ) := hb
    _ < ((K : ℝ) * ε) * a (n/2+1) := mul_lt_mul_of_pos_right hK' hH
    _ = ε * ((K : ℝ) * a (n/2+1)) := by ring
    _ ≤ ε * a n := mul_le_mul_of_nonneg_left ht hε.le

end A168317

theorem OMA.solution : type_of% @OMA.S_oeis_a168317.main := by
  have h : ((1 + Real.sqrt 5) / 2) ^ 2 = A168317.dominantRoot := by
    unfold A168317.dominantRoot
    nlinarith only [Real.sq_sqrt (by norm_num : 0 ≤ (5 : ℝ))]
  simpa only [h] using A168317.ratio_limit
