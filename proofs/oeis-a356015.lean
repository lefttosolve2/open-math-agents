import OMAStatements.S_oeis_a356015
import Mathlib

/-!
# Proof of OEIS A356015

We prove that `a(n) = n! * ∑_{k=1}^n 1 / (k * ⌊n/k⌋!)` satisfies `a(n) ~ c * n!`
with `c = ∑_{m=0}^∞ log((m+2)/(m+1)) / (m+1)! ∈ [0.95488757, 0.95488758]`.

The proof groups the sum by `m + 1 = ⌊n/k⌋`, applies dominated convergence to
`∑_{k ∈ Ioc (n/(m+2)) (n/(m+1))} 1/k / (m+1)!` with uniform bound `1 / (m+1)!`,
and bounds `c` numerically via the elementary derivative identity for
`log((1+u)/(1-u))` at `u = 1 / (2*m + 3)`.
-/

namespace OMA.S_oeis_a356015Proof

open OMA.S_oeis_a356015 Filter Topology

private noncomputable def S (n m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ioc (n / (m + 2)) (n / (m + 1)), (1 / (k : ℝ))

private noncomputable def f (n m : ℕ) : ℝ :=
  S n m / ((m + 1).factorial : ℝ)

private noncomputable def term (m : ℕ) : ℝ :=
  Real.log (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) / ((m + 1).factorial : ℝ)

private noncomputable def c : ℝ :=
  ∑' m : ℕ, term m

/-! ### Step 1: Regrouping `a n / n!` by `m + 1 = n / k` -/

private lemma mem_Ioc_div_iff (n m k : ℕ) :
    k ∈ Finset.Ioc (n / (m + 2)) (n / (m + 1)) ↔
      k ∈ Finset.Icc 1 n ∧ n / k = m + 1 := by
  simp only [Finset.mem_Ioc, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    have hk_pos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) h1
    have hkn : k ≤ n := le_trans h2 (Nat.div_le_self n (m + 1))
    have hle : m + 1 ≤ n / k := by
      rw [Nat.le_div_iff_mul_le hk_pos, mul_comm]
      exact (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mp h2
    have hlt : n / k < m + 2 := by
      rw [Nat.div_lt_iff_lt_mul hk_pos, mul_comm]
      exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos (m + 1))).mp h1
    exact ⟨⟨hk_pos, hkn⟩, by omega⟩
  · rintro ⟨⟨hk1, _⟩, hdiv⟩
    have hk_pos : 0 < k := by omega
    refine ⟨?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos (m + 1)), mul_comm]
      exact (Nat.div_lt_iff_lt_mul hk_pos).mp (by omega)
    · rw [Nat.le_div_iff_mul_le (Nat.succ_pos m), mul_comm]
      exact (Nat.le_div_iff_mul_le hk_pos).mp (by omega)

private lemma a_div_factorial_eq_sum (n : ℕ) :
    (a n : ℝ) / (n.factorial : ℝ) = ∑ m ∈ Finset.range n, f n m := by
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  unfold a
  push_cast
  rw [mul_div_cancel_left₀ _ hfac]
  have hmaps : ∀ k ∈ Finset.Icc 1 n, n / k - 1 ∈ Finset.range n := by
    intro k hk
    simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
    have h1 : 1 ≤ n / k := Nat.div_pos hk.2 hk.1
    have h2 : n / k ≤ n := Nat.div_le_self n k
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hfilt : (Finset.Icc 1 n).filter (fun k => n / k - 1 = m) =
      Finset.Ioc (n / (m + 2)) (n / (m + 1)) := by
    ext k
    rw [Finset.mem_filter, mem_Ioc_div_iff]
    constructor
    · rintro ⟨hk, hsub⟩
      simp only [Finset.mem_Icc] at hk
      have h1 : 1 ≤ n / k := Nat.div_pos hk.2 hk.1
      exact ⟨Finset.mem_Icc.mpr hk, by omega⟩
    · rintro ⟨hk, hdiv⟩
      exact ⟨hk, by omega⟩
  rw [hfilt, f, S, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hdiv : n / k = m + 1 := ((mem_Ioc_div_iff n m k).mp hk).2
  rw [hdiv]
  ring

private lemma f_eq_zero_of_le {n m : ℕ} (h : n ≤ m) : f n m = 0 := by
  unfold f S
  have hdiv : n / (m + 1) = 0 := Nat.div_eq_of_lt (by omega)
  rw [hdiv]
  simp

private lemma a_div_factorial_eq_tsum (n : ℕ) :
    (a n : ℝ) / (n.factorial : ℝ) = ∑' m : ℕ, f n m := by
  rw [a_div_factorial_eq_sum, tsum_eq_sum (s := Finset.range n)]
  intro m hm
  rw [Finset.mem_range, not_lt] at hm
  exact f_eq_zero_of_le hm

/-! ### Step 2: Uniform dominating bound `0 ≤ S n m ≤ 1` -/

private lemma S_nonneg (n m : ℕ) : 0 ≤ S n m := by
  unfold S
  exact Finset.sum_nonneg fun k _ => by positivity

private lemma S_le_one (n m : ℕ) : S n m ≤ 1 := by
  unfold S
  set a₀ := n / (m + 2)
  set b₀ := n / (m + 1)
  have hba : b₀ - a₀ ≤ a₀ + 1 := by
    have hlt1 : n < (a₀ + 1) * (m + 2) := by
      have h1 := Nat.div_add_mod n (m + 2)
      have h2 := Nat.mod_lt n (by omega : 0 < m + 2)
      dsimp only [a₀]
      nlinarith
    have hlt2 : n < (2 * a₀ + 2) * (m + 1) := by nlinarith
    have hb_lt : b₀ < 2 * a₀ + 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos m)]
      exact hlt2
    omega
  have hterm : ∀ k ∈ Finset.Ioc a₀ b₀, (1 / (k : ℝ)) ≤ 1 / ((a₀ + 1 : ℕ) : ℝ) := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    have hk_ge : ((a₀ + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    exact one_div_le_one_div_of_le (by positivity) hk_ge
  calc ∑ k ∈ Finset.Ioc a₀ b₀, (1 / (k : ℝ))
      ≤ ∑ _k ∈ Finset.Ioc a₀ b₀, (1 / ((a₀ + 1 : ℕ) : ℝ)) := Finset.sum_le_sum hterm
    _ = ((b₀ - a₀ : ℕ) : ℝ) / ((a₀ + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one_div]
    _ ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast hba

private lemma norm_f_le (n m : ℕ) : ‖f n m‖ ≤ 1 / ((m + 1).factorial : ℝ) := by
  unfold f
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (S_nonneg n m) (by positivity))]
  exact div_le_div_of_nonneg_right (S_le_one n m) (by positivity)

private lemma summable_inv_factorial_succ :
    Summable (fun m : ℕ => (1 : ℝ) / ((m + 1).factorial : ℝ)) := by
  have h := Real.summable_pow_div_factorial (1 : ℝ)
  simp only [one_pow] at h
  exact (summable_nat_add_iff 1).mpr h

/-! ### Step 3: Pointwise limit of `S n m` as `n → ∞` -/

private lemma log_succ_div_le_inv {k : ℕ} (hk : 1 ≤ k) :
    Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ 1 / (k : ℝ) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)) hk0)
  push_cast at h ⊢
  linarith [show ((k : ℝ) + 1) / (k : ℝ) - 1 = 1 / (k : ℝ) by field_simp; ring]

private lemma inv_le_log_div_pred {k : ℕ} (hk : 2 ≤ k) :
    1 / (k : ℝ) ≤ Real.log ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
  have hkm1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    have : 0 < k - 1 := by omega
    positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hkm1 hk0)
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hlog : Real.log ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) = -Real.log (((k - 1 : ℕ) : ℝ) / (k : ℝ)) := by
    rw [← Real.log_inv, inv_div]
  rw [hlog, hcast]
  rw [hcast] at h
  linarith [show ((k : ℝ) - 1) / (k : ℝ) - 1 = -(1 / (k : ℝ)) by field_simp; ring]

private lemma sum_Ioc_log_succ_div {a₀ b₀ : ℕ} (ha : 1 ≤ a₀) (hab : a₀ ≤ b₀) :
    ∑ k ∈ Finset.Ioc a₀ b₀, Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) =
      Real.log (((b₀ + 1 : ℕ) : ℝ) / ((a₀ + 1 : ℕ) : ℝ)) := by
  induction b₀, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ioc_succ_top (by omega : a₀ ≤ b), ih]
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    have hb1 : ((b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp

private lemma sum_Ioc_log_div_pred {a₀ b₀ : ℕ} (ha : 1 ≤ a₀) (hab : a₀ ≤ b₀) :
    ∑ k ∈ Finset.Ioc a₀ b₀, Real.log ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) =
      Real.log ((b₀ : ℝ) / (a₀ : ℝ)) := by
  induction b₀, hab using Nat.le_induction with
  | base =>
    have ha0 : (a₀ : ℝ) ≠ 0 := by positivity
    simp [div_self ha0]
  | succ b hab ih =>
    rw [Finset.sum_Ioc_succ_top (by omega : a₀ ≤ b), ih]
    simp only [Nat.add_sub_cancel]
    have hb0 : (b : ℝ) ≠ 0 := by
      have : 1 ≤ b := le_trans ha hab
      positivity
    have ha0 : (a₀ : ℝ) ≠ 0 := by positivity
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp

private lemma tendsto_div_nat_div_self (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ => ((n / d : ℕ) : ℝ) / (n : ℝ)) atTop (nhds (1 / (d : ℝ))) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ => 1 / (d : ℝ) - 1 / (n : ℝ))
    (h := fun _ : ℕ => 1 / (d : ℝ)) ?_ tendsto_const_nhds ?_ ?_
  · have h0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.sub h0
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    have hmul : (n : ℝ) < (((n / d : ℕ) : ℝ) + 1) * (d : ℝ) := by
      have h1 : n < (n / d + 1) * d := by
        have := Nat.div_add_mod n d
        have := Nat.mod_lt n (by omega : 0 < d)
        nlinarith
      exact_mod_cast h1
    rw [sub_le_iff_le_add]
    rw [div_le_iff₀ hd0]
    have : (1 : ℝ) ≤ (((n / d : ℕ) : ℝ) / (n : ℝ) + 1 / (n : ℝ)) * (d : ℝ) := by
      rw [← add_div, div_mul_eq_mul_div, le_div_iff₀ hn0, one_mul]
      exact le_of_lt hmul
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    have hmul : ((n / d : ℕ) : ℝ) * (d : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self n d
    rw [div_le_div_iff₀ hn0 hd0, one_mul]
    exact hmul

private lemma tendsto_div_nat_add_one_div_self (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ => (((n / d + 1 : ℕ) : ℝ)) / (n : ℝ)) atTop (nhds (1 / (d : ℝ))) := by
  have h1 := tendsto_div_nat_div_self d hd
  have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr fun n => ?_
  push_cast
  rw [add_div]

private lemma tendsto_S (m : ℕ) :
    Tendsto (fun n : ℕ => S n m) atTop
      (nhds (Real.log (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)))) := by
  have hratio_eq :
      (1 / ((m + 1 : ℕ) : ℝ)) / (1 / ((m + 2 : ℕ) : ℝ)) =
        ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    field_simp
  have hlim_hi_arg :
      Tendsto (fun n : ℕ => ((n / (m + 1) : ℕ) : ℝ) / ((n / (m + 2) : ℕ) : ℝ)) atTop
        (nhds (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))) := by
    have hdiv := (tendsto_div_nat_div_self (m + 1) (by omega)).div
      (tendsto_div_nat_div_self (m + 2) (by omega)) (by positivity)
    rw [hratio_eq] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ hn0]
  have hlim_lo_arg :
      Tendsto (fun n : ℕ => (((n / (m + 1) + 1 : ℕ) : ℝ)) / (((n / (m + 2) + 1 : ℕ) : ℝ))) atTop
        (nhds (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))) := by
    have hdiv := (tendsto_div_nat_add_one_div_self (m + 1) (by omega)).div
      (tendsto_div_nat_add_one_div_self (m + 2) (by omega)) (by positivity)
    rw [hratio_eq] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ hn0]
  have hcont : ContinuousAt Real.log (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) :=
    Real.continuousAt_log (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hcont.tendsto.comp hlim_lo_arg) (hcont.tendsto.comp hlim_hi_arg) ?_ ?_
  · filter_upwards [eventually_ge_atTop (m + 2)] with n hn
    have ha : 1 ≤ n / (m + 2) := Nat.div_pos hn (by omega)
    have hab : n / (m + 2) ≤ n / (m + 1) := Nat.div_le_div_left (by omega) (by omega)
    change Real.log (((n / (m + 1) + 1 : ℕ) : ℝ) / ((n / (m + 2) + 1 : ℕ) : ℝ)) ≤ S n m
    rw [← sum_Ioc_log_succ_div ha hab]
    unfold S
    refine Finset.sum_le_sum fun k hk => log_succ_div_le_inv ?_
    rw [Finset.mem_Ioc] at hk
    omega
  · filter_upwards [eventually_ge_atTop (m + 2)] with n hn
    have ha : 1 ≤ n / (m + 2) := Nat.div_pos hn (by omega)
    have hab : n / (m + 2) ≤ n / (m + 1) := Nat.div_le_div_left (by omega) (by omega)
    change S n m ≤ Real.log ((n / (m + 1) : ℕ) / (n / (m + 2) : ℕ))
    rw [← sum_Ioc_log_div_pred ha hab]
    unfold S
    refine Finset.sum_le_sum fun k hk => inv_le_log_div_pred ?_
    rw [Finset.mem_Ioc] at hk
    omega

private lemma tendsto_a_div_factorial :
    Tendsto (fun n : ℕ => (a n : ℝ) / (n.factorial : ℝ)) atTop (nhds c) := by
  have hlim : Tendsto (fun n : ℕ => ∑' m : ℕ, f n m) atTop (nhds (∑' m : ℕ, term m)) := by
    refine tendsto_tsum_of_dominated_convergence summable_inv_factorial_succ
      (fun m => ?_) (Eventually.of_forall fun n m => norm_f_le n m)
    exact (tendsto_S m).div_const ((m + 1).factorial : ℝ)
  simpa only [a_div_factorial_eq_tsum, c] using hlim

/-! ### Step 4: Numerical bounds `0.95488757 ≤ c ≤ 0.95488758` -/

private lemma term_nonneg (m : ℕ) : 0 ≤ term m := by
  unfold term
  refine div_nonneg (Real.log_nonneg ?_) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  norm_cast
  omega

private lemma term_le_inv_mul_factorial (m : ℕ) :
    term m ≤ 1 / (((m + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ)) := by
  unfold term
  have hlog : Real.log (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ 1 / ((m + 1 : ℕ) : ℝ) :=
    log_succ_div_le_inv (by omega)
  calc Real.log (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) / ((m + 1).factorial : ℝ)
      ≤ (1 / ((m + 1 : ℕ) : ℝ)) / ((m + 1).factorial : ℝ) :=
        div_le_div_of_nonneg_right hlog (by positivity)
    _ = 1 / (((m + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ)) := by rw [div_div]

private lemma summable_term : Summable term := by
  refine Summable.of_nonneg_of_le term_nonneg (fun m => ?_) summable_inv_factorial_succ
  calc term m ≤ 1 / (((m + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ)) := term_le_inv_mul_factorial m
    _ ≤ 1 / ((m + 1).factorial : ℝ) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
        nlinarith [show (0 : ℝ) < ((m + 1).factorial : ℝ) by positivity]

private lemma factorial_add_ge_mul_pow_two (a₀ k : ℕ) (ha : 2 ≤ a₀) :
    a₀.factorial * 2 ^ k ≤ (k + a₀).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + a₀ = (k + a₀) + 1 by omega, Nat.factorial_succ, pow_succ]
    have h2 : 2 ≤ k + a₀ + 1 := by omega
    nlinarith

private lemma tail_le :
    ∑' m : ℕ, term (m + 11) ≤ (2 : ℝ) / (12 * (Nat.factorial 12 : ℝ)) := by
  have hgeom : Summable (fun m : ℕ => (1 / (12 * (Nat.factorial 12 : ℝ))) * (1 / 2 : ℝ) ^ m) :=
    (summable_geometric_two).mul_left _
  have hle : ∀ m : ℕ, term (m + 11) ≤ (1 / (12 * (Nat.factorial 12 : ℝ))) * (1 / 2 : ℝ) ^ m := by
    intro m
    calc term (m + 11)
        ≤ 1 / (((m + 12 : ℕ) : ℝ) * ((m + 12).factorial : ℝ)) := term_le_inv_mul_factorial (m + 11)
      _ ≤ 1 / (12 * ((Nat.factorial 12 : ℝ) * (2 : ℝ) ^ m)) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          have h1 : (12 : ℝ) ≤ ((m + 12 : ℕ) : ℝ) := by exact_mod_cast (by omega : 12 ≤ m + 12)
          have h2 : (Nat.factorial 12 : ℝ) * (2 : ℝ) ^ m ≤ ((m + 12).factorial : ℝ) := by
            exact_mod_cast factorial_add_ge_mul_pow_two 12 m (by omega)
          nlinarith [show (0 : ℝ) < (Nat.factorial 12 : ℝ) * (2 : ℝ) ^ m by positivity]
      _ = (1 / (12 * (Nat.factorial 12 : ℝ))) * (1 / 2 : ℝ) ^ m := by
          rw [one_div_pow]; ring
  calc ∑' m : ℕ, term (m + 11)
      ≤ ∑' m : ℕ, (1 / (12 * (Nat.factorial 12 : ℝ))) * (1 / 2 : ℝ) ^ m :=
        Summable.tsum_le_tsum hle ((summable_nat_add_iff 11).mpr summable_term) hgeom
    _ = (1 / (12 * (Nat.factorial 12 : ℝ))) * ∑' m : ℕ, (1 / 2 : ℝ) ^ m := tsum_mul_left
    _ = (1 / (12 * (Nat.factorial 12 : ℝ))) * 2 := by rw [tsum_geometric_two]
    _ = (2 : ℝ) / (12 * (Nat.factorial 12 : ℝ)) := by ring

private lemma log_one_add_div_one_sub_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (K : ℕ) :
    2 * ∑ j ∈ Finset.range K, u ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) ≤
      Real.log ((1 + u) / (1 - u)) ∧
    Real.log ((1 + u) / (1 - u)) ≤
      2 * ∑ j ∈ Finset.range K, u ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) +
        2 * u ^ (2 * K + 1) / (((2 * K + 1 : ℕ) : ℝ) * (1 - u ^ 2)) := by
  let g : ℝ → ℝ := fun x =>
    Real.log ((1 + x) / (1 - x)) -
      2 * ∑ j ∈ Finset.range K, x ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)
  have hg_deriv : ∀ x ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt g (2 * x ^ (2 * K) / (1 - x ^ 2)) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 hu1
    have h1px : 1 + x ≠ 0 := by linarith
    have h1mx : 1 - x ≠ 0 := by linarith
    have h1mx2 : 1 - x ^ 2 ≠ 0 := by nlinarith
    have hlog : HasDerivAt (fun t => Real.log ((1 + t) / (1 - t))) (2 / (1 - x ^ 2)) x := by
      have hdiv : HasDerivAt (fun t => (1 + t) / (1 - t)) (2 / (1 - x) ^ 2) x := by
        have hnum : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
        have hden : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
        refine (hnum.div hden h1mx).congr_deriv ?_
        ring
      refine (hdiv.log (div_ne_zero h1px h1mx)).congr_deriv ?_
      have h1mx_sq : (1 - x) ^ 2 ≠ 0 := pow_ne_zero 2 h1mx
      rw [div_div_div_eq, div_eq_div_iff (mul_ne_zero h1mx_sq h1px) h1mx2]
      ring
    have hsum : HasDerivAt (fun t => ∑ j ∈ Finset.range K, t ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ))
        (∑ j ∈ Finset.range K, x ^ (2 * j)) x := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hpow : HasDerivAt (fun t : ℝ => t ^ (2 * j + 1))
          (((2 * j + 1 : ℕ) : ℝ) * x ^ (2 * j)) x := by
        simpa using hasDerivAt_pow (2 * j + 1) x
      refine (hpow.div_const ((2 * j + 1 : ℕ) : ℝ)).congr_deriv ?_
      have hne : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [mul_div_cancel_left₀ _ hne]
    have hgeom : (∑ j ∈ Finset.range K, x ^ (2 * j)) * (1 - x ^ 2) = 1 - x ^ (2 * K) := by
      have hsq : ∑ j ∈ Finset.range K, x ^ (2 * j) = ∑ j ∈ Finset.range K, (x ^ 2) ^ j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← pow_mul]
      rw [hsq]
      have := geom_sum_mul_neg (x ^ 2) K
      rw [← pow_mul] at this
      exact this
    refine (hlog.sub (hsum.const_mul 2)).congr_deriv ?_
    rw [eq_div_iff h1mx2, sub_mul, div_mul_cancel₀ _ h1mx2, mul_assoc, hgeom]
    ring
  have hg0 : g 0 = 0 := by simp [g]
  have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith
  constructor
  · have hmono : MonotoneOn g (Set.Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
      · exact fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        rw [(hg_deriv x hx').deriv]
        have hx0 : 0 ≤ x := hx'.1
        have hx1 : x < 1 := lt_of_le_of_lt hx'.2 hu1
        have hden : 0 < 1 - x ^ 2 := by nlinarith
        positivity
    have := hmono (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
    rw [hg0] at this
    linarith [show g u = Real.log ((1 + u) / (1 - u)) -
      2 * ∑ j ∈ Finset.range K, u ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) from rfl]
  · let h : ℝ → ℝ := fun x =>
      2 * x ^ (2 * K + 1) / (((2 * K + 1 : ℕ) : ℝ) * (1 - u ^ 2)) - g x
    have hh_deriv : ∀ x ∈ Set.Icc (0 : ℝ) u,
        HasDerivAt h (2 * x ^ (2 * K) / (1 - u ^ 2) - 2 * x ^ (2 * K) / (1 - x ^ 2)) x := by
      intro x hx
      have hpow : HasDerivAt (fun t : ℝ => t ^ (2 * K + 1))
          (((2 * K + 1 : ℕ) : ℝ) * x ^ (2 * K)) x := by
        simpa using hasDerivAt_pow (2 * K + 1) x
      have h1 : HasDerivAt (fun t : ℝ => 2 * t ^ (2 * K + 1) / (((2 * K + 1 : ℕ) : ℝ) * (1 - u ^ 2)))
          (2 * x ^ (2 * K) / (1 - u ^ 2)) x := by
        refine ((hpow.const_mul 2).div_const (((2 * K + 1 : ℕ) : ℝ) * (1 - u ^ 2))).congr_deriv ?_
        have hne1 : ((2 * K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [show 2 * (((2 * K + 1 : ℕ) : ℝ) * x ^ (2 * K)) =
            ((2 * K + 1 : ℕ) : ℝ) * (2 * x ^ (2 * K)) by ring,
          mul_div_mul_left _ _ hne1]
      exact h1.sub (hg_deriv x hx)
    have hmono : MonotoneOn h (Set.Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
      · exact fun x hx => (hh_deriv x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hh_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        rw [(hh_deriv x hx').deriv]
        have hx0 : 0 ≤ x := hx'.1
        have hx1 : x < 1 := lt_of_le_of_lt hx'.2 hu1
        have hden : 0 < 1 - x ^ 2 := by nlinarith
        have hle : 1 - u ^ 2 ≤ 1 - x ^ 2 := by nlinarith [hx'.2]
        have hdiv : 2 * x ^ (2 * K) / (1 - x ^ 2) ≤ 2 * x ^ (2 * K) / (1 - u ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) h1mu2 hle
        linarith
    have hh0 : h 0 = 0 := by simp [h, hg0]
    have := hmono (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
    rw [hh0] at this
    linarith [show h u = 2 * u ^ (2 * K + 1) / (((2 * K + 1 : ℕ) : ℝ) * (1 - u ^ 2)) - g u from rfl,
      show g u = Real.log ((1 + u) / (1 - u)) -
        2 * ∑ j ∈ Finset.range K, u ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) from rfl]

private def logLoQ (m K : ℕ) : ℚ :=
  2 * ∑ j ∈ Finset.range K, (1 / ((2 * m + 3 : ℕ) : ℚ)) ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℚ)

private def logHiQ (m K : ℕ) : ℚ :=
  logLoQ m K +
    2 * (1 / ((2 * m + 3 : ℕ) : ℚ)) ^ (2 * K + 1) /
      (((2 * K + 1 : ℕ) : ℚ) * (1 - (1 / ((2 * m + 3 : ℕ) : ℚ)) ^ 2))

private lemma term_bounds_Q (m K : ℕ) :
    ((logLoQ m K / ((m + 1).factorial : ℚ) : ℚ) : ℝ) ≤ term m ∧
    term m ≤ ((logHiQ m K / ((m + 1).factorial : ℚ) : ℚ) : ℝ) := by
  have hu0 : (0 : ℝ) ≤ 1 / ((2 * m + 3 : ℕ) : ℝ) := by positivity
  have hu1 : (1 : ℝ) / ((2 * m + 3 : ℕ) : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]
    norm_cast
    omega
  have hrat : (1 + (1 : ℝ) / ((2 * m + 3 : ℕ) : ℝ)) / (1 - (1 : ℝ) / ((2 * m + 3 : ℕ) : ℝ)) =
      ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    push_cast
    have h1 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
    have h2 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have h3 : (2 * (m : ℝ) + 3) - 1 ≠ 0 := by linarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
    rw [one_add_div h1, one_sub_div h1, div_div_div_cancel_right₀ h1, div_eq_div_iff h3 h2]
    ring
  have hlog := log_one_add_div_one_sub_bounds hu0 hu1 K
  rw [hrat] at hlog
  constructor
  · unfold term
    have hcast : ((logLoQ m K / ((m + 1).factorial : ℚ) : ℚ) : ℝ) =
        (2 * ∑ j ∈ Finset.range K,
          ((1 : ℝ) / ((2 * m + 3 : ℕ) : ℝ)) ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) /
        ((m + 1).factorial : ℝ) := by
      unfold logLoQ
      push_cast
      rfl
    rw [hcast]
    exact div_le_div_of_nonneg_right hlog.1 (by positivity)
  · unfold term
    have hcast : ((logHiQ m K / ((m + 1).factorial : ℚ) : ℚ) : ℝ) =
        (2 * ∑ j ∈ Finset.range K,
            ((1 : ℝ) / ((2 * m + 3 : ℕ) : ℝ)) ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) +
          2 * ((1 : ℝ) / ((2 * m + 3 : ℕ) : ℝ)) ^ (2 * K + 1) /
            (((2 * K + 1 : ℕ) : ℝ) * (1 - ((1 : ℝ) / ((2 * m + 3 : ℕ) : ℝ)) ^ 2))) /
        ((m + 1).factorial : ℝ) := by
      unfold logHiQ logLoQ
      push_cast
      rfl
    rw [hcast]
    exact div_le_div_of_nonneg_right hlog.2 (by positivity)

private def Klist : ℕ → ℕ
  | 0 => 10
  | 1 => 6
  | 2 => 5
  | 3 => 4
  | 4 => 4
  | 5 => 3
  | 6 => 3
  | 7 => 3
  | _ => 2

private lemma sum_lo_ge :
    (95488757 / 100000000 : ℚ) ≤
      ∑ m ∈ Finset.range 11, logLoQ m (Klist m) / ((m + 1).factorial : ℚ) := by
  norm_num [logLoQ, Klist, Finset.sum_range_succ, Nat.factorial]

private lemma sum_hi_le :
    (∑ m ∈ Finset.range 11, logHiQ m (Klist m) / ((m + 1).factorial : ℚ)) +
      (2 : ℚ) / (12 * (Nat.factorial 12 : ℚ)) ≤ (95488758 / 100000000 : ℚ) := by
  norm_num [logHiQ, logLoQ, Klist, Finset.sum_range_succ, Nat.factorial]

private lemma c_bounds : (0.95488757 : ℝ) ≤ c ∧ c ≤ 0.95488758 := by
  have hsplit : c = (∑ m ∈ Finset.range 11, term m) + ∑' m : ℕ, term (m + 11) := by
    unfold c
    exact (summable_term.sum_add_tsum_nat_add 11).symm
  have htail_nonneg : 0 ≤ ∑' m : ℕ, term (m + 11) :=
    tsum_nonneg fun m => term_nonneg (m + 11)
  constructor
  · have hsum_lo :
        ((∑ m ∈ Finset.range 11, logLoQ m (Klist m) / ((m + 1).factorial : ℚ) : ℚ) : ℝ) ≤
          ∑ m ∈ Finset.range 11, term m := by
      rw [Rat.cast_sum]
      exact Finset.sum_le_sum fun m _ => (term_bounds_Q m (Klist m)).1
    have hq : (0.95488757 : ℝ) ≤
        ((∑ m ∈ Finset.range 11, logLoQ m (Klist m) / ((m + 1).factorial : ℚ) : ℚ) : ℝ) := by
      have h := sum_lo_ge
      have h' : ((95488757 / 100000000 : ℚ) : ℝ) ≤
          ((∑ m ∈ Finset.range 11, logLoQ m (Klist m) / ((m + 1).factorial : ℚ) : ℚ) : ℝ) := by
        exact_mod_cast h
      norm_num at h' ⊢
      exact h'
    linarith
  · have hsum_hi :
        ∑ m ∈ Finset.range 11, term m ≤
          ((∑ m ∈ Finset.range 11, logHiQ m (Klist m) / ((m + 1).factorial : ℚ) : ℚ) : ℝ) := by
      rw [Rat.cast_sum]
      exact Finset.sum_le_sum fun m _ => (term_bounds_Q m (Klist m)).2
    have htail := tail_le
    have hq :
        ((∑ m ∈ Finset.range 11, logHiQ m (Klist m) / ((m + 1).factorial : ℚ) : ℚ) : ℝ) +
          (2 : ℝ) / (12 * (Nat.factorial 12 : ℝ)) ≤ 0.95488758 := by
      have h := sum_hi_le
      have h' : (((∑ m ∈ Finset.range 11, logHiQ m (Klist m) / ((m + 1).factorial : ℚ)) +
          (2 : ℚ) / (12 * (Nat.factorial 12 : ℚ)) : ℚ) : ℝ) ≤
          ((95488758 / 100000000 : ℚ) : ℝ) := by
        exact_mod_cast h
      push_cast at h'
      norm_num at h' ⊢
      exact h'
    linarith

private lemma isEquivalent_main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => c * (n.factorial : ℝ)) := by
  have hc_pos : 0 < c := lt_of_lt_of_le (by norm_num) c_bounds.1
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have h1 := tendsto_a_div_factorial.div_const c
    rw [div_self (ne_of_gt hc_pos)] at h1
    refine h1.congr fun n => ?_
    simp only [Pi.div_apply]
    rw [div_div, mul_comm]
  · exact Eventually.of_forall fun n => mul_ne_zero (ne_of_gt hc_pos)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

end OMA.S_oeis_a356015Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a356015.main := by
  exact ⟨OMA.S_oeis_a356015Proof.c, OMA.S_oeis_a356015Proof.c_bounds.1,
    OMA.S_oeis_a356015Proof.c_bounds.2, OMA.S_oeis_a356015Proof.isEquivalent_main⟩
