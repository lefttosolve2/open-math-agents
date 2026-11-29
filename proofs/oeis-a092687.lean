import OMAStatements.S_oeis_a092687

-- Problem: A092687
-- Upstream: formal-conjectures statements/oeis-a092687.lean (declaration OMA.S_oeis_a092687.main)
-- Credit: @richardhazinski-create (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof.  Let `S n = ∑_k C(n-k,k) 2^(n-2k) 3^k`.  Pascal's rule gives
`S (n+2) = 2 S (n+1) + 3 S n`, hence `4 S n = 3^(n+1) + (-1)^n`, so `3^n ≤ 2 S n` and
`S n ≤ 3^n`.  Strong induction on the recurrence then gives `a n ≤ 3^n` and
`3^n ≤ 2 n a n` (using `n a k ≥ 2k a k ≥ 3^k` for `1 ≤ k ≤ n/2`).  Hence
`3 / (2n)^(1/n) ≤ a(n)^(1/n) ≤ 3`, and the squeeze gives the limit `3`.
-/

namespace OMA.A092687Proof

open Finset Filter
open scoped Topology

def t (n k : ℕ) : ℕ := (n-k).choose k * 2^(n-2*k) * 3^k

def S (n : ℕ) : ℕ := ∑ k ∈ range (n+1), t n k

lemma t_succ_succ (n j : ℕ) : t (n+2) (j+1) = 3 * t n j + 2 * t (n+1) (j+1) := by
  unfold t
  have e1 : n + 2 - (j+1) = n + 1 - j := by omega
  have e2 : n + 2 - 2*(j+1) = n - 2*j := by omega
  have e3 : n + 1 - (j+1) = n - j := by omega
  rw [e1, e2, e3]
  rcases le_or_gt j n with hjn | hjn
  · rw [show n + 1 - j = (n - j) + 1 by omega, Nat.choose_succ_succ']
    rcases le_or_gt (2*j+1) n with h2 | h2
    · rw [show n - 2*j = (n + 1 - 2*(j+1)) + 1 by omega, pow_succ]
      ring
    · rw [Nat.choose_eq_zero_of_lt (show n - j < j + 1 by omega)]
      ring
  · rw [Nat.choose_eq_zero_of_lt (show n + 1 - j < j + 1 by omega),
      Nat.choose_eq_zero_of_lt (show n - j < j by omega),
      Nat.choose_eq_zero_of_lt (show n - j < j + 1 by omega)]
    ring

lemma t_zero_of_lt {n k : ℕ} (h : n < 2 * k) : t n k = 0 := by
  unfold t; rw [Nat.choose_eq_zero_of_lt (by omega)]; ring

lemma S_rec (n : ℕ) : S (n+2) = 2 * S (n+1) + 3 * S n := by
  have A1 : ∑ k ∈ range (n+2+1), t (n+2) k = ∑ j ∈ range (n+2), t (n+2) (j+1) + t (n+2) 0 :=
    Finset.sum_range_succ' _ _
  have A2 : ∑ k ∈ range (n+1+1), t (n+1) k = ∑ j ∈ range (n+1), t (n+1) (j+1) + t (n+1) 0 :=
    Finset.sum_range_succ' _ _
  have A3 : ∑ j ∈ range (n+2), t (n+1) (j+1) = ∑ j ∈ range (n+1), t (n+1) (j+1) + t (n+1) (n+1+1) :=
    Finset.sum_range_succ _ _
  have A4 : ∑ j ∈ range (n+2), t n j = ∑ j ∈ range (n+1), t n j + t n (n+1) :=
    Finset.sum_range_succ _ _
  have A5 : ∑ j ∈ range (n+2), t (n+2) (j+1) = ∑ j ∈ range (n+2), (3 * t n j + 2 * t (n+1) (j+1)) :=
    Finset.sum_congr rfl (fun j _ => t_succ_succ n j)
  have Z1 : t (n+1) (n+1+1) = 0 := t_zero_of_lt (by omega)
  have Z2 : t n (n+1) = 0 := t_zero_of_lt (by omega)
  have h0 : t (n+2) 0 = 2 * t (n+1) 0 := by unfold t; simp [pow_succ]; ring
  unfold S
  rw [A1, A5, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, A3, A4, A2, Z1, Z2, h0]
  ring

lemma S_closed (n : ℕ) : (4 * S n : ℤ) = 3^(n+1) + (-1)^n := by
  have key : ∀ n, (4 * S n : ℤ) = 3^(n+1) + (-1)^n ∧ (4 * S (n+1) : ℤ) = 3^(n+2) + (-1)^(n+1) := by
    intro n
    induction n with
    | zero => refine ⟨?_, ?_⟩ <;> decide
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      rw [show m + 1 + 1 = m + 2 by ring, S_rec]
      push_cast
      have h1 := ih.1
      have h2 := ih.2
      rw [pow_succ (-1:ℤ) (m+1), pow_succ (-1:ℤ) m] at *
      rw [show m + 2 + 1 = m + 3 by ring]
      linear_combination 2 * h2 + 3 * h1
  exact (key n).1

lemma S_le (n : ℕ) : S n ≤ 3^n := by
  have h := S_closed n
  have h3 : (1:ℤ) ≤ 3^n := one_le_pow₀ (by norm_num)
  have hm : (-1:ℤ)^n ≤ 1 := by
    rcases neg_one_pow_eq_or ℤ n with h | h <;> rw [h] <;> norm_num
  have : (4 * S n : ℤ) ≤ 4 * 3^n := by rw [h, pow_succ]; linarith
  exact_mod_cast (by linarith : (S n : ℤ) ≤ 3^n)

lemma S_ge (n : ℕ) : 3^n ≤ 2 * S n := by
  have h := S_closed n
  have h3 : (1:ℤ) ≤ 3^n := one_le_pow₀ (by norm_num)
  have hm : (-1:ℤ) ≤ (-1)^n := by
    rcases neg_one_pow_eq_or ℤ n with h | h <;> rw [h] <;> norm_num
  have : (3^n : ℤ) ≤ 2 * S n := by rw [pow_succ] at h; linarith
  exact_mod_cast this

lemma sum_half (n : ℕ) : ∑ k ∈ range (n/2+1), t n k = S n := by
  unfold S
  apply Finset.sum_subset
  · intro k hk; simp only [Finset.mem_range] at *; omega
  · intro k hk hk'
    simp only [Finset.mem_range] at *
    exact t_zero_of_lt (by omega)

theorem main_thm :
    ∀ a : ℕ → ℕ, a 0 = 1 →
      (∀ n : ℕ, 0 < n →
        a n = ∑ k ∈ range (n/2+1), (n-k).choose k * 2^(n-2*k) * a k) →
      Tendsto (fun n : ℕ => (a n : ℝ)^((1:ℝ)/n)) atTop (𝓝 3) := by
  intro a h0 hrec
  -- upper bound
  have hup : ∀ n, a n ≤ 3^n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; simp [h0]
      rw [hrec n hn]
      calc ∑ k ∈ range (n/2+1), (n-k).choose k * 2^(n-2*k) * a k
          ≤ ∑ k ∈ range (n/2+1), t n k := by
            apply Finset.sum_le_sum
            intro k hk
            simp only [Finset.mem_range] at hk
            unfold t
            exact Nat.mul_le_mul_left _ (ih k (by omega))
        _ = S n := sum_half n
        _ ≤ 3^n := S_le n
  -- lower bound
  have hlow : ∀ n, 0 < n → 3^n ≤ 2 * n * a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      have hS : S n ≤ n * a n := by
        rw [hrec n hn, Finset.mul_sum, ← sum_half n]
        apply Finset.sum_le_sum
        intro k hk
        simp only [Finset.mem_range] at hk
        unfold t
        have : 3^k ≤ n * a k := by
          rcases Nat.eq_zero_or_pos k with hk0 | hk0
          · subst hk0; simp [h0]; omega
          · have := ih k (by omega) hk0
            have h2k : 2 * k ≤ n := by omega
            calc 3^k ≤ 2 * k * a k := this
              _ ≤ n * a k := Nat.mul_le_mul_right _ h2k
        calc (n - k).choose k * 2 ^ (n - 2 * k) * 3 ^ k
            ≤ (n - k).choose k * 2 ^ (n - 2 * k) * (n * a k) := Nat.mul_le_mul_left _ this
          _ = n * ((n - k).choose k * 2 ^ (n - 2 * k) * a k) := by ring
      have := S_ge n
      nlinarith
  -- squeeze
  have hlim : Tendsto (fun n : ℕ => (3:ℝ) / ((2 * n : ℝ))^((1:ℝ)/n)) atTop (𝓝 3) := by
    have h1 : Tendsto (fun x : ℝ => x ^ ((2:ℝ) / (1 * x + 0))) atTop (𝓝 1) :=
      tendsto_rpow_div_mul_add 2 1 0 zero_ne_one
    have h2 : Tendsto (fun n : ℕ => (2 * n : ℝ)) atTop atTop := by
      exact (tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
    have h3 := h1.comp h2
    have h4 : Tendsto (fun n : ℕ => ((2 * n : ℝ))^((1:ℝ)/n)) atTop (𝓝 1) := by
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      simp only [Function.comp]
      congr 1
      have : (n:ℝ) ≠ 0 := by positivity
      field_simp
      ring
    have h5 := (tendsto_const_nhds (x := (3:ℝ))).div h4 one_ne_zero
    rw [div_one] at h5
    exact h5
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hl := hlow n hn
    have hnr : (0:ℝ) < n := by exact_mod_cast hn
    have hpos : (0:ℝ) < 2 * n := by positivity
    have hle : (3:ℝ)^n / (2*n) ≤ a n := by
      rw [div_le_iff₀ hpos]
      have : ((3^n : ℕ) : ℝ) ≤ ((2 * n * a n : ℕ) : ℝ) := by exact_mod_cast hl
      push_cast at this; linarith
    have hexp : (0:ℝ) ≤ 1/n := by positivity
    calc (3:ℝ) / ((2 * n : ℝ))^((1:ℝ)/n)
        = ((3:ℝ)^n / (2*n))^((1:ℝ)/n) := by
          rw [Real.div_rpow (by positivity) hpos.le, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num), mul_one_div_cancel hnr.ne', Real.rpow_one]
      _ ≤ (a n : ℝ)^((1:ℝ)/n) := Real.rpow_le_rpow (by positivity) hle hexp
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hnr : (0:ℝ) < n := by exact_mod_cast hn
    have hu : (a n : ℝ) ≤ (3:ℝ)^n := by exact_mod_cast hup n
    calc (a n : ℝ)^((1:ℝ)/n) ≤ ((3:ℝ)^n)^((1:ℝ)/n) :=
          Real.rpow_le_rpow (by positivity) hu (by positivity)
      _ = 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hnr.ne',
            Real.rpow_one]

end OMA.A092687Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a092687.main :=
  OMA.A092687Proof.main_thm
