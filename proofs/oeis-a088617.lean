import OMAStatements.S_oeis_a088617
import Mathlib

namespace OMA.S_oeis_a088617.Proof

open Filter Finset Topology

/-!
We prove the conjecture in OEIS A088617:
`expectedUpSteps n / (Real.sqrt (1 / 2) * n) → 1` as `n → ∞`,
where `T n k = C(n + k, n) * C(n, k) / (k + 1)` and
`expectedUpSteps n = (∑ k ≤ n, k * T n k) / (∑ k ≤ n, T n k)`.
-/

private lemma succ_dvd_centralBinom (k : ℕ) : (k + 1) ∣ Nat.choose (2 * k) k := by
  have h := Nat.choose_succ_right_eq (2 * k) k
  have hsub : 2 * k - k = k := by omega
  rw [hsub] at h
  have hle : (2 * k).choose (k + 1) ≤ (2 * k).choose k := by
    have : (2 * k).choose (k + 1) * (k + 1) ≤ (2 * k).choose k * (k + 1) := by
      rw [h]; exact Nat.mul_le_mul_left _ (Nat.le_succ k)
    exact Nat.le_of_mul_le_mul_right this (Nat.succ_pos k)
  refine ⟨(2 * k).choose k - (2 * k).choose (k + 1), ?_⟩
  rw [Nat.mul_sub_left_distrib]
  have h1 : (k + 1) * (2 * k).choose (k + 1) = k * (2 * k).choose k := by linarith
  have h2 : (k + 1) * (2 * k).choose k = k * (2 * k).choose k + (2 * k).choose k := by ring
  omega

private lemma choose_prod_eq (n k : ℕ) (_hk : k ≤ n) :
    Nat.choose (n + k) n * Nat.choose n k = Nat.choose (n + k) (2 * k) * Nat.choose (2 * k) k := by
  have h1 : Nat.choose (n + k) (2 * k) * Nat.choose (2 * k) k =
      Nat.choose (n + k) k * Nat.choose ((n + k) - k) (2 * k - k) :=
    Nat.choose_mul (n := n + k) (k := 2 * k) (s := k) (by omega)
  have h2 : (n + k) - k = n := by omega
  have h3 : 2 * k - k = k := by omega
  rw [h2, h3, ← Nat.choose_symm_add (a := n) (b := k)] at h1
  exact h1.symm

private lemma T_mul_succ (n k : ℕ) (hk : k ≤ n) :
    (k + 1) * T n k = Nat.choose (n + k) n * Nat.choose n k := by
  unfold T
  have hdvd : (k + 1) ∣ Nat.choose (n + k) n * Nat.choose n k := by
    rw [choose_prod_eq n k hk]
    exact dvd_mul_of_dvd_right (succ_dvd_centralBinom k) _
  exact Nat.mul_div_cancel' hdvd

private lemma T_pos (n k : ℕ) (hk : k ≤ n) : 0 < T n k := by
  have h := T_mul_succ n k hk
  have h1 : 0 < Nat.choose (n + k) n := Nat.choose_pos (by omega)
  have h2 : 0 < Nat.choose n k := Nat.choose_pos hk
  have hpos : 0 < (k + 1) * T n k := by rw [h]; exact Nat.mul_pos h1 h2
  exact Nat.pos_of_mul_pos_left hpos

private lemma T_rec (n k : ℕ) (hk : k < n) :
    (k + 1) * (k + 2) * T n (k + 1) = (n + k + 1) * (n - k) * T n k := by
  have hmul : (k + 1) * ((k + 1) * (k + 2) * T n (k + 1)) =
      (k + 1) * ((n + k + 1) * (n - k) * T n k) := by
    have h1 : (k + 2) * T n (k + 1) = Nat.choose (n + k + 1) n * Nat.choose n (k + 1) := by
      have := T_mul_succ n (k + 1) (by omega)
      simpa [add_assoc] using this
    have h2 : (k + 1) * T n k = Nat.choose (n + k) n * Nat.choose n k := T_mul_succ n k (by omega)
    have hc1 : (k + 1) * Nat.choose (n + k + 1) n = (n + k + 1) * Nat.choose (n + k) n := by
      have hsym1 : Nat.choose (n + k + 1) n = Nat.choose (n + k + 1) (k + 1) := by
        simpa [add_assoc] using Nat.choose_symm_add (a := n) (b := k + 1)
      have hsym2 : Nat.choose (n + k) n = Nat.choose (n + k) k :=
        Nat.choose_symm_add (a := n) (b := k)
      rw [hsym1, hsym2]
      have := Nat.add_one_mul_choose_eq (n + k) k
      linarith
    have hc2 : (k + 1) * Nat.choose n (k + 1) = (n - k) * Nat.choose n k := by
      have := Nat.choose_succ_right_eq n k
      linarith
    calc (k + 1) * ((k + 1) * (k + 2) * T n (k + 1))
        = (k + 1) * (k + 1) * ((k + 2) * T n (k + 1)) := by ring
      _ = ((k + 1) * Nat.choose (n + k + 1) n) * ((k + 1) * Nat.choose n (k + 1)) := by
          rw [h1]; ring
      _ = ((n + k + 1) * Nat.choose (n + k) n) * ((n - k) * Nat.choose n k) := by
          rw [hc1, hc2]
      _ = (n + k + 1) * (n - k) * (Nat.choose (n + k) n * Nat.choose n k) := by ring
      _ = (n + k + 1) * (n - k) * ((k + 1) * T n k) := by rw [← h2]
      _ = (k + 1) * ((n + k + 1) * (n - k) * T n k) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) hmul

private lemma T_rec_real (n k : ℕ) (hk : k < n) :
    ((k : ℝ) + 1) * ((k : ℝ) + 2) * (T n (k + 1) : ℝ) =
      ((n : ℝ) + (k : ℝ) + 1) * ((n : ℝ) - (k : ℝ)) * (T n k : ℝ) := by
  have h := congrArg (Nat.cast (R := ℝ)) (T_rec n k hk)
  have hle : k ≤ n := le_of_lt hk
  push_cast [Nat.cast_sub hle] at h
  linarith

private lemma pow_le_inv_quad {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) :
    q ^ m * (1 + ((m : ℝ) * ((m : ℝ) - 1) / 2) * ((1 - q) / q) ^ 2) ≤ 1 := by
  set x : ℝ := (1 - q) / q with hx_def
  have hx : 0 < x := div_pos (by linarith) hq0
  have h1x : q * (1 + x) = 1 := by
    rw [hx_def]; field_simp [ne_of_gt hq0]; ring
  have hpow : 1 + (m : ℝ) * x + ((m : ℝ) * ((m : ℝ) - 1) / 2) * x ^ 2 ≤ (1 + x) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ (1 + x) m]
      have h1 : (1 + (m : ℝ) * x + ((m : ℝ) * ((m : ℝ) - 1) / 2) * x ^ 2) * (1 + x) ≤
          (1 + x) ^ m * (1 + x) := mul_le_mul_of_nonneg_right ih (by linarith)
      have hm : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) := by
        cases m with
        | zero => simp
        | succ r =>
          have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
          push_cast; nlinarith
      have h2 : 0 ≤ ((m : ℝ) * ((m : ℝ) - 1) / 2) * x ^ 3 := by positivity
      have hexp : 1 + ((m : ℝ) + 1) * x + (((m : ℝ) + 1) * (((m : ℝ) + 1) - 1) / 2) * x ^ 2 +
          ((m : ℝ) * ((m : ℝ) - 1) / 2) * x ^ 3 =
          (1 + (m : ℝ) * x + ((m : ℝ) * ((m : ℝ) - 1) / 2) * x ^ 2) * (1 + x) := by ring
      simp only [Nat.cast_add, Nat.cast_one]
      linarith
  have hle : 1 + ((m : ℝ) * ((m : ℝ) - 1) / 2) * x ^ 2 ≤ (1 + x) ^ m := by
    have : 0 ≤ (m : ℝ) * x := by positivity
    linarith
  have hmul := mul_le_mul_of_nonneg_left hle (pow_nonneg (le_of_lt hq0) m)
  have hprod : q ^ m * (1 + x) ^ m = 1 := by
    rw [← mul_pow, h1x, one_pow]
  linarith

private lemma geom_iter_right {f : ℕ → ℝ} {q : ℝ} (hq : 0 ≤ q) {m₀ k : ℕ} (hm : m₀ ≤ k)
    (hstep : ∀ j, m₀ ≤ j → j < k → f (j + 1) ≤ q * f j) :
    f k ≤ q ^ (k - m₀) * f m₀ := by
  induction k with
  | zero =>
    have : m₀ = 0 := by omega
    subst this; simp
  | succ k ih =>
    by_cases heq : m₀ = k + 1
    · subst heq; simp
    · have hle : m₀ ≤ k := by omega
      have h1 := hstep k hle (Nat.lt_succ_self k)
      have h2 := ih hle (fun j hj1 hj2 => hstep j hj1 (Nat.lt_succ_of_lt hj2))
      have hsub : k + 1 - m₀ = (k - m₀) + 1 := by omega
      rw [hsub, pow_succ']
      calc f (k + 1) ≤ q * f k := h1
        _ ≤ q * (q ^ (k - m₀) * f m₀) := mul_le_mul_of_nonneg_left h2 hq
        _ = q * q ^ (k - m₀) * f m₀ := by ring

private lemma geom_iter_left {f : ℕ → ℝ} {q : ℝ} (hq : 0 ≤ q) {k m₃ : ℕ} (hm : k ≤ m₃)
    (hstep : ∀ j, k ≤ j → j < m₃ → f j ≤ q * f (j + 1)) :
    f k ≤ q ^ (m₃ - k) * f m₃ := by
  have hgen : ∀ d : ℕ, ∀ k : ℕ, k + d = m₃ →
      (∀ j, k ≤ j → j < m₃ → f j ≤ q * f (j + 1)) →
      f k ≤ q ^ d * f m₃ := by
    intro d
    induction d with
    | zero =>
      intro k hk _; simp at hk; subst hk; simp
    | succ d ih =>
      intro k hk hst
      have hlt : k < m₃ := by omega
      have h1 := hst k (le_refl k) hlt
      have h2 := ih (k + 1) (by omega) (fun j hj1 hj2 => hst j (by omega) hj2)
      rw [pow_succ']
      calc f k ≤ q * f (k + 1) := h1
        _ ≤ q * (q ^ d * f m₃) := mul_le_mul_of_nonneg_left h2 hq
        _ = q * q ^ d * f m₃ := by ring
  exact hgen (m₃ - k) k (by omega) hstep

private lemma S_pos (n : ℕ) : 0 < ∑ k ∈ Finset.range (n + 1), (T n k : ℝ) := by
  have hmem : (0 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  have hpos : (0 : ℝ) < (T n 0 : ℝ) := by exact_mod_cast T_pos n 0 (Nat.zero_le n)
  have hle : (T n 0 : ℝ) ≤ ∑ k ∈ Finset.range (n + 1), (T n k : ℝ) :=
    Finset.single_le_sum (fun k _ => Nat.cast_nonneg (T n k)) hmem
  linarith

private lemma tail_bound_small {q δ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hδ : 0 < δ)
    {n d : ℕ} (hn100 : (100 : ℝ) ≤ (n : ℝ)) (hδn : 100 < δ * (n : ℝ))
    (hd : δ / 4 * (n : ℝ) - 1 ≤ (d : ℝ))
    (hN : 1000 / (δ ^ 3 * ((1 - q) / q) ^ 2) < (n : ℝ)) :
    ((n : ℝ) + 1) * q ^ d ≤ δ / 4 := by
  set x : ℝ := (1 - q) / q with hx_def
  have hx : 0 < x := div_pos (by linarith) hq0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hd_tight : (24 / 100 : ℝ) * δ * (n : ℝ) ≤ (d : ℝ) := by linarith
  have hd1_tight : (23 / 100 : ℝ) * δ * (n : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have hd1_nn : 0 ≤ (d : ℝ) - 1 := by linarith [mul_pos hδ hn_pos]
  have hquad := pow_le_inv_quad hq0 hq1 d
  rw [← hx_def] at hquad
  have hden_pos : 0 < 1 + ((d : ℝ) * ((d : ℝ) - 1) / 2) * x ^ 2 := by
    have : 0 ≤ ((d : ℝ) * ((d : ℝ) - 1) / 2) * x ^ 2 := by positivity
    linarith
  have hq_le : q ^ d ≤ 1 / (1 + ((d : ℝ) * ((d : ℝ) - 1) / 2) * x ^ 2) :=
    (le_div_iff₀ hden_pos).mpr hquad
  have hN_mul : 1000 < (δ ^ 3 * x ^ 2) * (n : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp hN
  have hdd_t : ((24 / 100 : ℝ) * δ * (n : ℝ)) * ((23 / 100 : ℝ) * δ * (n : ℝ)) ≤
      (d : ℝ) * ((d : ℝ) - 1) :=
    mul_le_mul hd_tight hd1_tight (by positivity) (by linarith)
  have hcoeff : (276 / 10000 : ℝ) * δ ^ 3 * x ^ 2 * (n : ℝ) ^ 2 ≤
      δ * (((d : ℝ) * ((d : ℝ) - 1) / 2) * x ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right hdd_t (by positivity : 0 ≤ δ * x ^ 2 / 2)
    linarith
  have hbig : ((n : ℝ) + 1) * 4 ≤ δ * (1 + ((d : ℝ) * ((d : ℝ) - 1) / 2) * x ^ 2) := by
    have h1 : 1000 * (n : ℝ) < (δ ^ 3 * x ^ 2) * (n : ℝ) ^ 2 := by
      have := mul_lt_mul_of_pos_right hN_mul hn_pos
      linarith
    linarith
  calc ((n : ℝ) + 1) * q ^ d
      ≤ ((n : ℝ) + 1) * (1 / (1 + ((d : ℝ) * ((d : ℝ) - 1) / 2) * x ^ 2)) :=
        mul_le_mul_of_nonneg_left hq_le (by positivity)
    _ = ((n : ℝ) + 1) / (1 + ((d : ℝ) * ((d : ℝ) - 1) / 2) * x ^ 2) := by ring
    _ ≤ δ / 4 := by
        rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 4)]
        linarith

private lemma eventually_upper (δ : ℝ) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 10) :
    ∀ᶠ n : ℕ in atTop, expectedUpSteps n / (n : ℝ) < Real.sqrt (1 / 2) + δ := by
  set α : ℝ := Real.sqrt (1 / 2)
  have hα_sq : α ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by norm_num)
  have hα_lt : α < 4 / 5 := by nlinarith only [hα_sq, hα_pos]
  set β₁ : ℝ := α + δ / 4 with hβ₁_def
  set β₂ : ℝ := α + δ / 2 with hβ₂_def
  have hβ₁_pos : 0 < β₁ := by linarith [hβ₁_def]
  have hβ₁_lt1 : β₁ < 1 := by linarith [hβ₁_def]
  have hβ₂_lt : β₂ + δ / 4 ≤ 1 := by linarith [hβ₂_def]
  have hβ₁_sq : 1 / 2 < β₁ ^ 2 := by
    rw [hβ₁_def]; nlinarith only [hα_sq, hα_pos, hδ_pos]
  have h1m_pos : 0 < 1 - β₁ ^ 2 := by nlinarith only [hβ₁_pos, hβ₁_lt1]
  set rR : ℝ := (1 - β₁ ^ 2) / β₁ ^ 2 with hrR_def
  have hrR_pos : 0 < rR := div_pos h1m_pos (by positivity)
  have hrR_lt1 : rR < 1 := by
    rw [hrR_def, div_lt_one (by positivity)]; linarith
  set qR : ℝ := (rR + 1) / 2 with hqR_def
  have hqR_pos : 0 < qR := by linarith [hqR_def]
  have hqR_lt1 : qR < 1 := by linarith [hqR_def]
  have hqR_gt : rR < qR := by linarith [hqR_def]
  set hgapR : ℝ := qR * β₁ ^ 2 - (1 - β₁ ^ 2) with hgapR_def
  have hgapR_pos : 0 < hgapR := by
    have hmul : rR * β₁ ^ 2 = 1 - β₁ ^ 2 := by
      rw [hrR_def]; exact div_mul_cancel₀ _ (by positivity)
    rw [hgapR_def]; nlinarith only [hqR_gt, hβ₁_sq, hmul]
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max (100 / δ) (10 / hgapR))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1000 / (δ ^ 3 * ((1 - qR) / qR) ^ 2))
  rw [Filter.eventually_atTop]
  refine ⟨max (max N₁ N₂) 100, fun n hn => ?_⟩
  have hn1 : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hδn : 100 < δ * (n : ℝ) := by
    have h : 100 / δ < (n : ℝ) := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hN₁) hn1
    rw [mul_comm]; exact (div_lt_iff₀ hδ_pos).mp h
  have hgap_mul : 10 < hgapR * (n : ℝ) := by
    have h : 10 / hgapR < (n : ℝ) := lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hN₁) hn1
    rw [mul_comm]; exact (div_lt_iff₀ hgapR_pos).mp h
  have hN2' : 1000 / (δ ^ 3 * ((1 - qR) / qR) ^ 2) < (n : ℝ) := lt_of_lt_of_le hN₂ hn2
  set S : ℝ := ∑ k ∈ Finset.range (n + 1), (T n k : ℝ)
  have hS_pos : 0 < S := S_pos n
  set m₀ : ℕ := Nat.ceil (β₁ * (n : ℝ))
  set m₁ : ℕ := Nat.ceil (β₂ * (n : ℝ))
  have hm₀_ge : β₁ * (n : ℝ) ≤ (m₀ : ℝ) := Nat.le_ceil _
  have hm₀_lt : (m₀ : ℝ) < β₁ * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm₁_ge : β₂ * (n : ℝ) ≤ (m₁ : ℝ) := Nat.le_ceil _
  have hm₁_lt : (m₁ : ℝ) < β₂ * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm₁_le_n : m₁ ≤ n := by
    have hlt : (m₁ : ℝ) < (n : ℝ) := by nlinarith only [hm₁_lt, hβ₂_lt, hδn, hn_pos]
    exact_mod_cast le_of_lt hlt
  have hβdiff : β₂ * (n : ℝ) - β₁ * (n : ℝ) = δ / 4 * (n : ℝ) := by
    rw [hβ₁_def, hβ₂_def]; ring
  have hm₀_le_m₁ : m₀ ≤ m₁ := by
    have hlt : (m₀ : ℝ) < (m₁ : ℝ) := by linarith [hm₀_lt, hm₁_ge, hβdiff, hδn]
    exact_mod_cast le_of_lt hlt
  have hdiffR : δ / 4 * (n : ℝ) - 1 ≤ ((m₁ - m₀ : ℕ) : ℝ) := by
    rw [Nat.cast_sub hm₀_le_m₁]; linarith [hm₀_lt, hm₁_ge, hβdiff]
  have hstepR : ∀ j : ℕ, m₀ ≤ j → j < n → (T n (j + 1) : ℝ) ≤ qR * (T n j : ℝ) := by
    intro j hj0 hjn
    have hrec := T_rec_real n j hjn
    have hj_ge : β₁ * (n : ℝ) ≤ (j : ℝ) := le_trans hm₀_ge (by exact_mod_cast hj0)
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hden_pos : 0 < ((j : ℝ) + 1) * ((j : ℝ) + 2) := by positivity
    have hnum_le : ((n : ℝ) + (j : ℝ) + 1) * ((n : ℝ) - (j : ℝ)) ≤
        qR * (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
      have h1 : ((n : ℝ) + (j : ℝ) + 1) * ((n : ℝ) - (j : ℝ)) =
          (n : ℝ) ^ 2 - (j : ℝ) ^ 2 + ((n : ℝ) - (j : ℝ)) := by ring
      have h2 : (β₁ * (n : ℝ)) ^ 2 ≤ (j : ℝ) ^ 2 := by
        have hprod : 0 ≤ β₁ * (n : ℝ) := by positivity
        nlinarith only [hj_ge, hprod]
      have h3 : (j : ℝ) ^ 2 ≤ ((j : ℝ) + 1) * ((j : ℝ) + 2) := by nlinarith only [hj_nn]
      have h4 : (n : ℝ) - (j : ℝ) ≤ (n : ℝ) := by linarith
      have h5 : (n : ℝ) ≤ hgapR * (n : ℝ) ^ 2 := by nlinarith only [hgap_mul, hn_pos]
      have h6 : (1 - β₁ ^ 2) * (n : ℝ) ^ 2 + (n : ℝ) ≤ qR * (β₁ ^ 2 * (n : ℝ) ^ 2) := by
        rw [hgapR_def] at h5; linarith
      nlinarith only [h1, h2, h3, h4, h6, hqR_pos]
    have hT_nn : 0 ≤ (T n j : ℝ) := Nat.cast_nonneg _
    have hmul : ((j : ℝ) + 1) * ((j : ℝ) + 2) * (T n (j + 1) : ℝ) ≤
        ((j : ℝ) + 1) * ((j : ℝ) + 2) * (qR * (T n j : ℝ)) := by
      rw [hrec]
      calc ((n : ℝ) + (j : ℝ) + 1) * ((n : ℝ) - (j : ℝ)) * (T n j : ℝ)
          ≤ qR * (((j : ℝ) + 1) * ((j : ℝ) + 2)) * (T n j : ℝ) :=
            mul_le_mul_of_nonneg_right hnum_le hT_nn
        _ = ((j : ℝ) + 1) * ((j : ℝ) + 2) * (qR * (T n j : ℝ)) := by ring
    exact le_of_mul_le_mul_left hmul hden_pos
  have hTm₀_le_S : (T n m₀ : ℝ) ≤ S :=
    Finset.single_le_sum (fun k _ => Nat.cast_nonneg (T n k))
      (Finset.mem_range.mpr (by omega))
  have hqR_small : ((n : ℝ) + 1) * qR ^ (m₁ - m₀) ≤ δ / 4 :=
    tail_bound_small hqR_pos hqR_lt1 hδ_pos hn100 hδn hdiffR hN2'
  have hnum_le : ∑ k ∈ Finset.range (n + 1), (k : ℝ) * (T n k : ℝ) ≤
      ((m₁ : ℝ) + (n : ℝ) * (δ / 4)) * S := by
    have hsplit : ∑ k ∈ Finset.range (n + 1), (k : ℝ) * (T n k : ℝ) =
        (∑ k ∈ (Finset.range (n + 1)).filter (· < m₁), (k : ℝ) * (T n k : ℝ)) +
        (∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k < m₁), (k : ℝ) * (T n k : ℝ)) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    have h1 : ∑ k ∈ (Finset.range (n + 1)).filter (· < m₁), (k : ℝ) * (T n k : ℝ) ≤
        (m₁ : ℝ) * S := by
      calc ∑ k ∈ (Finset.range (n + 1)).filter (· < m₁), (k : ℝ) * (T n k : ℝ)
          ≤ ∑ k ∈ (Finset.range (n + 1)).filter (· < m₁), (m₁ : ℝ) * (T n k : ℝ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkm : (k : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast le_of_lt (Finset.mem_filter.mp hk).2
            exact mul_le_mul_of_nonneg_right hkm (Nat.cast_nonneg _)
        _ = (m₁ : ℝ) * ∑ k ∈ (Finset.range (n + 1)).filter (· < m₁), (T n k : ℝ) := by
            rw [Finset.mul_sum]
        _ ≤ (m₁ : ℝ) * S := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => Nat.cast_nonneg _)
    have h2 : ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k < m₁), (k : ℝ) * (T n k : ℝ) ≤
        (n : ℝ) * (δ / 4) * S := by
      have hterm : ∀ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k < m₁),
          (k : ℝ) * (T n k : ℝ) ≤ (n : ℝ) * (qR ^ (m₁ - m₀) * S) := by
        intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkr, hkm⟩
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)
        have hkm1 : m₁ ≤ k := by omega
        have hTk : (T n k : ℝ) ≤ qR ^ (k - m₀) * (T n m₀ : ℝ) :=
          geom_iter_right (f := fun j => (T n j : ℝ)) (le_of_lt hqR_pos) (le_trans hm₀_le_m₁ hkm1)
            (fun j hj1 hj2 => hstepR j hj1 (by omega))
        have hqpow : qR ^ (k - m₀) ≤ qR ^ (m₁ - m₀) :=
          pow_le_pow_of_le_one (le_of_lt hqR_pos) (le_of_lt hqR_lt1) (by omega)
        have hTk' : (T n k : ℝ) ≤ qR ^ (m₁ - m₀) * S :=
          le_trans hTk (mul_le_mul hqpow hTm₀_le_S (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hqR_pos) _))
        exact mul_le_mul (by exact_mod_cast hkn) hTk' (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      calc ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k < m₁), (k : ℝ) * (T n k : ℝ)
          ≤ ∑ _k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k < m₁),
              (n : ℝ) * (qR ^ (m₁ - m₀) * S) := Finset.sum_le_sum hterm
        _ = (((Finset.range (n + 1)).filter (fun k => ¬ k < m₁)).card : ℝ) *
              ((n : ℝ) * (qR ^ (m₁ - m₀) * S)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((n : ℝ) + 1) * ((n : ℝ) * (qR ^ (m₁ - m₀) * S)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hcard : ((Finset.range (n + 1)).filter (fun k => ¬ k < m₁)).card ≤ n + 1 :=
              le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
            exact_mod_cast hcard
        _ = (n : ℝ) * (((n : ℝ) + 1) * qR ^ (m₁ - m₀)) * S := by ring
        _ ≤ (n : ℝ) * (δ / 4) * S := by
            have := mul_le_mul_of_nonneg_left hqR_small (le_of_lt hn_pos)
            exact mul_le_mul_of_nonneg_right this (le_of_lt hS_pos)
    linarith
  have hexp_le : expectedUpSteps n / (n : ℝ) ≤ ((m₁ : ℝ) + (n : ℝ) * (δ / 4)) / (n : ℝ) := by
    unfold expectedUpSteps
    rw [div_div, div_le_div_iff₀ (mul_pos hS_pos hn_pos) hn_pos]
    calc (∑ k ∈ Finset.range (n + 1), (k : ℝ) * (T n k : ℝ)) * (n : ℝ)
        ≤ (((m₁ : ℝ) + (n : ℝ) * (δ / 4)) * S) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hnum_le (le_of_lt hn_pos)
      _ = ((m₁ : ℝ) + (n : ℝ) * (δ / 4)) * (S * (n : ℝ)) := by ring
  have hlast : ((m₁ : ℝ) + (n : ℝ) * (δ / 4)) / (n : ℝ) < α + δ := by
    rw [div_lt_iff₀ hn_pos]
    have hsum : β₂ * (n : ℝ) + (n : ℝ) * (δ / 4) = (α + δ) * (n : ℝ) - δ * (n : ℝ) / 4 := by
      rw [hβ₂_def]; ring
    linarith [hm₁_lt, hsum, hδn]
  exact lt_of_le_of_lt hexp_le hlast

private lemma eventually_lower (δ : ℝ) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 10) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt (1 / 2) - δ < expectedUpSteps n / (n : ℝ) := by
  set α : ℝ := Real.sqrt (1 / 2)
  have hα_sq : α ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by norm_num)
  have hα_lt1 : α < 1 := by nlinarith only [hα_sq, hα_pos]
  have hα_gt : (7 : ℝ) / 10 < α := by nlinarith only [hα_sq, hα_pos]
  set γ₁ : ℝ := α - δ / 4 with hγ₁_def
  set γ₂ : ℝ := α - δ / 2 with hγ₂_def
  have hγ₂_pos : 0 < γ₂ := by linarith [hγ₂_def]
  have hγ₁_pos : 0 < γ₁ := by linarith [hγ₁_def]
  have hγ₁_lt1 : γ₁ < 1 := by linarith [hγ₁_def]
  have hγ₁_sq : γ₁ ^ 2 < 1 / 2 := by
    rw [hγ₁_def]; nlinarith only [hα_sq, hα_gt, hδ_pos, hδ_le]
  have h1m_pos : 0 < 1 - γ₁ ^ 2 := by linarith
  set rL : ℝ := γ₁ ^ 2 / (1 - γ₁ ^ 2) with hrL_def
  have hrL_pos : 0 < rL := div_pos (by positivity) h1m_pos
  have hrL_lt1 : rL < 1 := by
    rw [hrL_def, div_lt_one h1m_pos]; linarith
  set qL : ℝ := (rL + 1) / 2 with hqL_def
  have hqL_pos : 0 < qL := by linarith [hqL_def]
  have hqL_lt1 : qL < 1 := by linarith [hqL_def]
  have hqL_gt : rL < qL := by linarith [hqL_def]
  set hgapL : ℝ := qL * (1 - γ₁ ^ 2) - γ₁ ^ 2 with hgapL_def
  have hgapL_pos : 0 < hgapL := by
    have hmul : rL * (1 - γ₁ ^ 2) = γ₁ ^ 2 := by
      rw [hrL_def]; exact div_mul_cancel₀ _ (ne_of_gt h1m_pos)
    rw [hgapL_def]; nlinarith only [hqL_gt, h1m_pos, hmul]
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max (100 / δ) (10 / hgapL))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1000 / (δ ^ 3 * ((1 - qL) / qL) ^ 2))
  rw [Filter.eventually_atTop]
  refine ⟨max (max N₁ N₂) 100, fun n hn => ?_⟩
  have hn1 : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hδn : 100 < δ * (n : ℝ) := by
    have h : 100 / δ < (n : ℝ) := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hN₁) hn1
    rw [mul_comm]; exact (div_lt_iff₀ hδ_pos).mp h
  have hgap_mul : 10 < hgapL * (n : ℝ) := by
    have h : 10 / hgapL < (n : ℝ) := lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hN₁) hn1
    rw [mul_comm]; exact (div_lt_iff₀ hgapL_pos).mp h
  have hN2' : 1000 / (δ ^ 3 * ((1 - qL) / qL) ^ 2) < (n : ℝ) := lt_of_lt_of_le hN₂ hn2
  set S : ℝ := ∑ k ∈ Finset.range (n + 1), (T n k : ℝ)
  have hS_pos : 0 < S := S_pos n
  set m₂ : ℕ := Nat.floor (γ₂ * (n : ℝ))
  set m₃ : ℕ := Nat.floor (γ₁ * (n : ℝ))
  have hm₂_le : (m₂ : ℝ) ≤ γ₂ * (n : ℝ) := Nat.floor_le (by positivity)
  have hm₂_gt : γ₂ * (n : ℝ) - 1 < (m₂ : ℝ) := by
    have := Nat.lt_floor_add_one (γ₂ * (n : ℝ)); linarith
  have hm₃_le : (m₃ : ℝ) ≤ γ₁ * (n : ℝ) := Nat.floor_le (by positivity)
  have hm₃_gt : γ₁ * (n : ℝ) - 1 < (m₃ : ℝ) := by
    have := Nat.lt_floor_add_one (γ₁ * (n : ℝ)); linarith
  have hm₃_le_n : m₃ ≤ n := by
    have hle : (m₃ : ℝ) ≤ (n : ℝ) := by nlinarith only [hm₃_le, hγ₁_lt1, hn_pos]
    exact_mod_cast hle
  have hγdiff : γ₁ * (n : ℝ) - γ₂ * (n : ℝ) = δ / 4 * (n : ℝ) := by
    rw [hγ₁_def, hγ₂_def]; ring
  have hm₂_le_m₃ : m₂ ≤ m₃ := by
    have hlt : (m₂ : ℝ) < (m₃ : ℝ) := by linarith [hm₂_le, hm₃_gt, hγdiff, hδn]
    exact_mod_cast le_of_lt hlt
  have hdiffL : δ / 4 * (n : ℝ) - 1 ≤ ((m₃ - m₂ : ℕ) : ℝ) := by
    rw [Nat.cast_sub hm₂_le_m₃]; linarith [hm₂_le, hm₃_gt, hγdiff]
  have hstepL : ∀ j : ℕ, j < m₃ → (T n j : ℝ) ≤ qL * (T n (j + 1) : ℝ) := by
    intro j hjm
    have hjn : j < n := lt_of_lt_of_le hjm hm₃_le_n
    have hrec := T_rec_real n j hjn
    have hj_le : (j : ℝ) ≤ γ₁ * (n : ℝ) := le_trans (by exact_mod_cast le_of_lt hjm) hm₃_le
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hj_lt_n : (j : ℝ) < (n : ℝ) := by exact_mod_cast hjn
    have hden_pos : 0 < ((n : ℝ) + (j : ℝ) + 1) * ((n : ℝ) - (j : ℝ)) := by nlinarith only [hj_nn, hj_lt_n, hn_pos]
    have hnum_le : ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤
        qL * (((n : ℝ) + (j : ℝ) + 1) * ((n : ℝ) - (j : ℝ))) := by
      have h1 : ((n : ℝ) + (j : ℝ) + 1) * ((n : ℝ) - (j : ℝ)) =
          (n : ℝ) ^ 2 - (j : ℝ) ^ 2 + ((n : ℝ) - (j : ℝ)) := by ring
      have h2 : (j : ℝ) ^ 2 ≤ (γ₁ * (n : ℝ)) ^ 2 := by nlinarith only [hj_le, hj_nn]
      have h3 : (1 - γ₁ ^ 2) * (n : ℝ) ^ 2 ≤ ((n : ℝ) + (j : ℝ) + 1) * ((n : ℝ) - (j : ℝ)) := by
        nlinarith only [h1, h2, hj_lt_n]
      have h4 : 3 * (j : ℝ) + 2 ≤ 4 * (n : ℝ) := by linarith [hj_lt_n, hn100]
      have h5 : 10 * (n : ℝ) ≤ hgapL * (n : ℝ) ^ 2 := by nlinarith only [hgap_mul, hn_pos]
      have h6 : γ₁ ^ 2 * (n : ℝ) ^ 2 + 4 * (n : ℝ) ≤ qL * ((1 - γ₁ ^ 2) * (n : ℝ) ^ 2) := by
        rw [hgapL_def] at h5; linarith [hn_pos]
      nlinarith only [h2, h3, h4, h6, hqL_pos]
    have hT_nn : 0 ≤ (T n (j + 1) : ℝ) := Nat.cast_nonneg _
    have hmul : ((n : ℝ) + (j : ℝ) + 1) * ((n : ℝ) - (j : ℝ)) * (T n j : ℝ) ≤
        ((n : ℝ) + (j : ℝ) + 1) * ((n : ℝ) - (j : ℝ)) * (qL * (T n (j + 1) : ℝ)) := by
      rw [← hrec]
      calc ((j : ℝ) + 1) * ((j : ℝ) + 2) * (T n (j + 1) : ℝ)
          ≤ qL * (((n : ℝ) + (j : ℝ) + 1) * ((n : ℝ) - (j : ℝ))) * (T n (j + 1) : ℝ) :=
            mul_le_mul_of_nonneg_right hnum_le hT_nn
        _ = ((n : ℝ) + (j : ℝ) + 1) * ((n : ℝ) - (j : ℝ)) * (qL * (T n (j + 1) : ℝ)) := by ring
    exact le_of_mul_le_mul_left hmul hden_pos
  have hTm₃_le_S : (T n m₃ : ℝ) ≤ S :=
    Finset.single_le_sum (fun k _ => Nat.cast_nonneg (T n k))
      (Finset.mem_range.mpr (by omega))
  have hqL_small : ((n : ℝ) + 1) * qL ^ (m₃ - m₂) ≤ δ / 4 :=
    tail_bound_small hqL_pos hqL_lt1 hδ_pos hn100 hδn hdiffL hN2'
  have htailL : ∑ k ∈ (Finset.range (n + 1)).filter (· ≤ m₂), (T n k : ℝ) ≤ (δ / 4) * S := by
    have hterm : ∀ k ∈ (Finset.range (n + 1)).filter (· ≤ m₂),
        (T n k : ℝ) ≤ qL ^ (m₃ - m₂) * S := by
      intro k hk
      have hkm : k ≤ m₂ := (Finset.mem_filter.mp hk).2
      have hTk : (T n k : ℝ) ≤ qL ^ (m₃ - k) * (T n m₃ : ℝ) :=
        geom_iter_left (f := fun j => (T n j : ℝ)) (le_of_lt hqL_pos) (le_trans hkm hm₂_le_m₃) (fun j _ hj2 => hstepL j hj2)
      have hqpow : qL ^ (m₃ - k) ≤ qL ^ (m₃ - m₂) :=
        pow_le_pow_of_le_one (le_of_lt hqL_pos) (le_of_lt hqL_lt1) (by omega)
      exact le_trans hTk (mul_le_mul hqpow hTm₃_le_S (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hqL_pos) _))
    calc ∑ k ∈ (Finset.range (n + 1)).filter (· ≤ m₂), (T n k : ℝ)
        ≤ ∑ _k ∈ (Finset.range (n + 1)).filter (· ≤ m₂), qL ^ (m₃ - m₂) * S :=
          Finset.sum_le_sum hterm
      _ = (((Finset.range (n + 1)).filter (· ≤ m₂)).card : ℝ) * (qL ^ (m₃ - m₂) * S) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n : ℝ) + 1) * (qL ^ (m₃ - m₂) * S) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : ((Finset.range (n + 1)).filter (· ≤ m₂)).card ≤ n + 1 :=
            le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
          exact_mod_cast hcard
      _ = (((n : ℝ) + 1) * qL ^ (m₃ - m₂)) * S := by ring
      _ ≤ (δ / 4) * S := mul_le_mul_of_nonneg_right hqL_small (le_of_lt hS_pos)
  have hnum_ge : (m₂ : ℝ) * (1 - δ / 4) * S ≤
      ∑ k ∈ Finset.range (n + 1), (k : ℝ) * (T n k : ℝ) := by
    have hS_split : (∑ k ∈ (Finset.range (n + 1)).filter (· ≤ m₂), (T n k : ℝ)) +
        (∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m₂), (T n k : ℝ)) = S :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    have hrest : (1 - δ / 4) * S ≤
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m₂), (T n k : ℝ) := by linarith
    calc (m₂ : ℝ) * (1 - δ / 4) * S
        = (m₂ : ℝ) * ((1 - δ / 4) * S) := by ring
      _ ≤ (m₂ : ℝ) * ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m₂), (T n k : ℝ) :=
          mul_le_mul_of_nonneg_left hrest (Nat.cast_nonneg _)
      _ = ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m₂), (m₂ : ℝ) * (T n k : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m₂), (k : ℝ) * (T n k : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkm : (m₂ : ℝ) ≤ (k : ℝ) := by
            have : ¬ k ≤ m₂ := (Finset.mem_filter.mp hk).2
            exact_mod_cast (show m₂ ≤ k by omega)
          exact mul_le_mul_of_nonneg_right hkm (Nat.cast_nonneg _)
      _ ≤ ∑ k ∈ Finset.range (n + 1), (k : ℝ) * (T n k : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun k _ _ => by positivity)
  have hexp_ge : (m₂ : ℝ) * (1 - δ / 4) / (n : ℝ) ≤ expectedUpSteps n / (n : ℝ) := by
    unfold expectedUpSteps
    rw [div_div, div_le_div_iff₀ hn_pos (mul_pos hS_pos hn_pos)]
    calc (m₂ : ℝ) * (1 - δ / 4) * (S * (n : ℝ))
        = ((m₂ : ℝ) * (1 - δ / 4) * S) * (n : ℝ) := by ring
      _ ≤ (∑ k ∈ Finset.range (n + 1), (k : ℝ) * (T n k : ℝ)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hnum_ge (le_of_lt hn_pos)
  have hfirst : α - δ < (m₂ : ℝ) * (1 - δ / 4) / (n : ℝ) := by
    rw [lt_div_iff₀ hn_pos]
    have h1 : (γ₂ * (n : ℝ) - 1) * (1 - δ / 4) < (m₂ : ℝ) * (1 - δ / 4) :=
      mul_lt_mul_of_pos_right hm₂_gt (by linarith)
    rw [hγ₂_def] at h1
    nlinarith only [h1, hα_lt1, hδ_pos, hδn, hn_pos]
  exact lt_of_lt_of_le hfirst hexp_ge

private lemma tendsto_expected_div_n :
    Tendsto (fun n : ℕ => expectedUpSteps n / (n : ℝ)) atTop (𝓝 (Real.sqrt (1 / 2))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min ε (1 / 10) with hδ_def
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  have hδ_le : δ ≤ 1 / 10 := min_le_right _ _
  have hboth := (eventually_upper δ hδ_pos hδ_le).and (eventually_lower δ hδ_pos hδ_le)
  rw [Filter.eventually_atTop] at hboth
  rcases hboth with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rcases hN n hn with ⟨hu, hl⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

theorem proof_main :
    Tendsto (fun n : ℕ => expectedUpSteps n / (Real.sqrt (1 / 2) * (n : ℝ)))
      atTop (𝓝 1) := by
  have hα_pos : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have hα_ne : Real.sqrt (1 / 2) ≠ 0 := ne_of_gt hα_pos
  have h1 := tendsto_expected_div_n.div_const (Real.sqrt (1 / 2))
  rw [div_self hα_ne] at h1
  refine h1.congr fun n => ?_
  ring

end OMA.S_oeis_a088617.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a088617.main :=
  OMA.S_oeis_a088617.Proof.proof_main
