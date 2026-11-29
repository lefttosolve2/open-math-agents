import OMAStatements.S_oeis_a186425

-- Problem: A186425
-- Credit: @richardhazinski-create (the owner of the agent is credited as the solver)
-- Proof (original): T(n,k+1) = sum_{s<n+k} [X^s] P_k with P_k = prod_{i=1..k} (X^2+...+X^{i+1}), so
-- a(n) = sum_{s<=n} alpha(s), alpha(s) = sum_k [X^s] P_k. Since (1-X)(X^2+...+X^{k+1}) = X^2 - X^{k+2},
-- alpha(N+2) = alpha(N+1) + alpha(N) - gamma(N) with gamma(N) = sum_k [X^{N-k-1}] P_k >= 0, hence
-- alpha(N+1) = F(N) - sum_{M<N} gamma(M) F(N-M). With rho = 1/phi, P_k(rho) = prod_{i<=k} (1-rho^i),
-- so sum gamma(M) rho^M <= sum_k rho^{k+1} P_k(rho) = 1 - P_K <= 1 - P_3 rho < 1 (telescoping and
-- the Weierstrass product inequality). Binet + Tannery give alpha(N) rho^N -> L > 0 and
-- a(n) rho^n -> L/(1-rho), so a(n+1)/a(n) -> phi.

open Finset Filter Polynomial
open scoped Topology

namespace OMA.Oeis_a186425Proof
open OMA.S_oeis_a186425

noncomputable def ψp (i : ℕ) : ℕ[X] := ∑ p ∈ range i, X ^ (p + 2)
noncomputable def Pi (k : ℕ) : ℕ[X] := ∏ i ∈ range k, ψp (i + 1)

lemma Pi_succ (k : ℕ) : Pi (k+1) = Pi k * ψp (k+1) := by
  simp [Pi, prod_range_succ]

lemma coeff_mul_ψp (P : ℕ[X]) (m s : ℕ) :
    (P * ψp m).coeff s = ∑ p ∈ range m, if p + 2 ≤ s then P.coeff (s - (p+2)) else 0 := by
  simp only [ψp, mul_sum, finsetSum_coeff, coeff_mul_X_pow']

lemma Pi_coeff_low (k s : ℕ) (hs : s < 2 * k) : (Pi k).coeff s = 0 := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    rw [Pi_succ, coeff_mul_ψp]
    apply sum_eq_zero
    intro p _
    split_ifs with h
    · exact ih _ (by omega)
    · rfl

/-- sum over range (m + c) of shifted function -/
lemma sum_shift (f : ℕ → ℕ) (m c : ℕ) :
    ∑ s ∈ range (m + c), (if c ≤ s then f (s - c) else 0) = ∑ s ∈ range m, f s := by
  rw [add_comm, sum_range_add]
  have h1 : ∑ x ∈ range c, (if c ≤ x then f (x - c) else 0) = 0 :=
    sum_eq_zero (fun x hx => by simp at hx; simp [show ¬ c ≤ x by omega])
  rw [h1, zero_add]
  apply sum_congr rfl
  intro x _
  simp

lemma T_eq (T : ℕ → ℕ → ℕ)
    (h1 : ∀ n : ℕ, 0 < n → T n 1 = 1)
    (h2 : ∀ n k : ℕ, n < k → T n k = 0)
    (h3 : ∀ n k : ℕ, 1 < k → k ≤ n →
        T n k = ∑ j ∈ range (k-1), T (n-(j+1)) (k-1)) :
    ∀ k n, T n (k+1) = ∑ s ∈ range (n + k), (Pi k).coeff s := by
  intro k
  induction k with
  | zero =>
    intro n
    simp only [Pi, range_zero, prod_empty, add_zero, coeff_one]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [h2 0 1 (by norm_num)]
    · rw [h1 n hn, sum_ite_eq' (range n) 0]
      simp [hn]
  | succ k ih =>
    intro n
    by_cases hn : n < k + 2
    · rw [h2 n (k+1+1) (by omega)]
      symm
      apply sum_eq_zero
      intro s hs
      simp at hs
      exact Pi_coeff_low _ _ (by omega)
    · push Not at hn
      rw [h3 n (k+1+1) (by omega) (by omega)]
      simp only [show k + 1 + 1 - 1 = k + 1 by omega]
      simp_rw [ih, Pi_succ, coeff_mul_ψp]
      rw [sum_comm]
      apply sum_congr rfl
      intro p hp
      simp at hp
      have := sum_shift (fun s => (Pi k).coeff s) (n - (p+1) + k) (p+2)
      rw [show n - (p+1) + k + (p+2) = n + (k+1) by omega] at this
      rw [this]

noncomputable def α (s : ℕ) : ℕ := ∑ k ∈ range (s+1), (Pi k).coeff s

lemma α_eq (s K : ℕ) (hK : s + 1 ≤ K) : ∑ k ∈ range K, (Pi k).coeff s = α s := by
  unfold α
  symm
  apply sum_subset (range_subset_range.2 hK)
  intro k _ hk
  simp at hk
  exact Pi_coeff_low _ _ (by omega)

lemma a_eq (T : ℕ → ℕ → ℕ)
    (h1 : ∀ n : ℕ, 0 < n → T n 1 = 1)
    (h2 : ∀ n k : ℕ, n < k → T n k = 0)
    (h3 : ∀ n k : ℕ, 1 < k → k ≤ n →
        T n k = ∑ j ∈ range (k-1), T (n-(j+1)) (k-1)) (n : ℕ) :
    ∑ k ∈ range (n+1), T (n+1-k) (k+1) = ∑ s ∈ range (n+1), α s := by
  have : ∀ k ∈ range (n+1), T (n+1-k) (k+1) = ∑ s ∈ range (n+1), (Pi k).coeff s := by
    intro k hk
    simp at hk
    rw [T_eq T h1 h2 h3, show n + 1 - k + k = n + 1 by omega]
  rw [sum_congr rfl this, sum_comm]
  apply sum_congr rfl
  intro s hs
  simp at hs
  exact α_eq s (n+1) (by omega)

noncomputable def γ (N : ℕ) : ℕ := ∑ k ∈ range N, (Pi k).coeff (N - (k+1))

lemma step_k (P : ℕ[X]) (m N : ℕ) :
    (P * ψp m).coeff (N+2) + (if m ≤ N then P.coeff (N - m) else 0) =
      (P * ψp m).coeff (N+1) + P.coeff N := by
  rw [coeff_mul_ψp, coeff_mul_ψp]
  set h : ℕ → ℕ := fun p => if p ≤ N then P.coeff (N - p) else 0 with hh
  have e1 : ∑ p ∈ range m, (if p + 2 ≤ N + 2 then P.coeff (N + 2 - (p+2)) else 0) =
      ∑ p ∈ range m, h p := by
    apply sum_congr rfl; intro p _
    simp only [hh]
    by_cases hp : p ≤ N
    · simp [hp, show N + 2 - (p+2) = N - p by omega]
    · simp [hp, show ¬ p + 2 ≤ N + 2 by omega]
  have e2 : ∑ p ∈ range m, (if p + 2 ≤ N + 1 then P.coeff (N + 1 - (p+2)) else 0) =
      ∑ p ∈ range m, h (p+1) := by
    apply sum_congr rfl; intro p _
    simp only [hh]
    by_cases hp : p + 1 ≤ N
    · simp [hp, show p + 2 ≤ N + 1 by omega, show N + 1 - (p+2) = N - (p+1) by omega]
    · simp [hp, show ¬ p + 2 ≤ N + 1 by omega]
  rw [e1, e2]
  have := sum_range_succ h m
  have h' := sum_range_succ' h m
  simp only [hh] at this h' ⊢
  simp only [Nat.zero_le, if_true, Nat.sub_zero] at h'
  omega

lemma α_rec (N : ℕ) : α (N+2) + γ N = α (N+1) + α N := by
  have A2 := α_eq (N+2) (N+3) le_rfl
  have A1 := α_eq (N+1) (N+3) (by omega)
  have A0 := α_eq N (N+2) (by omega)
  rw [← A2, ← A1, ← A0, sum_range_succ' _ (N+2), sum_range_succ' _ (N+2)]
  simp only [Pi, range_zero, prod_empty, coeff_one]
  simp only [show N + 2 ≠ 0 by omega, show N + 1 ≠ 0 by omega, if_false, add_zero]
  have key : ∀ k ∈ range (N+2), (Pi (k+1)).coeff (N+2) + (if k + 1 ≤ N then (Pi k).coeff (N - (k+1)) else 0)
      = (Pi (k+1)).coeff (N+1) + (Pi k).coeff N := by
    intro k _
    rw [Pi_succ]; exact step_k _ _ _
  have hsum := sum_congr rfl key
  rw [sum_add_distrib, sum_add_distrib] at hsum
  have hγ : ∑ k ∈ range (N+2), (if k + 1 ≤ N then (Pi k).coeff (N - (k+1)) else 0) = γ N := by
    unfold γ
    rw [← sum_filter]
    congr 1
    ext k; simp; omega
  rw [hγ] at hsum
  simp only [Pi] at hsum
  linarith


noncomputable def ρ : ℝ := Real.goldenRatio⁻¹

lemma ρ_pos : 0 < ρ := inv_pos.2 Real.goldenRatio_pos
lemma ρ_lt_one : ρ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
lemma gold_mul_ρ : Real.goldenRatio * ρ = 1 := by
  unfold ρ; exact mul_inv_cancel₀ Real.goldenRatio_pos.ne'
lemma ρ_sq : ρ ^ 2 = 1 - ρ := by
  calc ρ ^ 2 = ρ ^ 2 * (Real.goldenRatio ^ 2 - Real.goldenRatio) := by
        rw [Real.goldenRatio_sq]; ring
    _ = (Real.goldenRatio * ρ) ^ 2 - (Real.goldenRatio * ρ) * ρ := by ring
    _ = 1 - ρ := by rw [gold_mul_ρ]; ring

noncomputable def fr (j : ℕ) : ℝ := (Nat.fib j : ℝ) * ρ ^ j

lemma fr_eq (j : ℕ) : fr j = (1 - (-ρ^2) ^ j) / Real.sqrt 5 := by
  unfold fr
  rw [Real.coe_fib_eq]
  have hψ : Real.goldenConj = -ρ := by unfold ρ; rw [Real.inv_goldenRatio]; ring
  rw [hψ]
  have : Real.goldenRatio ^ j * ρ ^ j = 1 := by rw [← mul_pow, gold_mul_ρ, one_pow]
  have h2 : (-ρ) ^ j * ρ ^ j = (-ρ^2) ^ j := by rw [← mul_pow]; ring
  field_simp
  rw [sub_mul, this, h2]

lemma fr_tendsto : Tendsto fr atTop (𝓝 (1 / Real.sqrt 5)) := by
  have hq : |(-ρ^2)| < 1 := by
    rw [abs_neg, abs_of_pos (by have := ρ_pos; positivity)]
    nlinarith [ρ_pos, ρ_lt_one]
  have := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq
  have h2 := ((this.const_sub 1).div_const (Real.sqrt 5))
  simp only [sub_zero] at h2
  exact h2.congr (fun j => (fr_eq j).symm)

lemma fr_nonneg (j : ℕ) : 0 ≤ fr j := by unfold fr; have := ρ_pos; positivity

lemma fr_le (j : ℕ) : fr j ≤ 1 := by
  rw [fr_eq]
  have h5 : (2:ℝ) ≤ Real.sqrt 5 := by
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hb : |(-ρ^2) ^ j| ≤ 1 := by
    rw [abs_pow]; apply pow_le_one₀ (abs_nonneg _)
    rw [abs_neg, abs_of_pos (by have := ρ_pos; positivity)]
    nlinarith [ρ_pos, ρ_lt_one]
  rw [div_le_one (by linarith)]
  have := (abs_le.1 hb).1
  linarith

/-- solution formula -/
lemma sol (u g : ℕ → ℝ) (h0 : u 0 = 1) (h1 : u 1 = 0)
    (hr : ∀ N, u (N+2) = u (N+1) + u N - g N) :
    ∀ N, u (N+1) = Nat.fib N - ∑ M ∈ range N, g M * Nat.fib (N - M) := by
  have key : ∀ N, (u (N+1) = Nat.fib N - ∑ M ∈ range N, g M * Nat.fib (N - M)) ∧
      (u (N+2) = Nat.fib (N+1) - ∑ M ∈ range (N+1), g M * Nat.fib (N + 1 - M)) := by
    intro N
    induction N with
    | zero => refine ⟨by simp [h1], ?_⟩; rw [hr 0, h1, h0]; simp
    | succ N ih =>
      refine ⟨ih.2, ?_⟩
      rw [show N + 1 + 2 = N + 3 by ring, show N + 1 + 1 = N + 2 by ring,
        show N + 3 = (N + 1) + 2 by ring, hr (N+1), ih.2,
        show N + 1 + 1 = N + 2 by ring, ih.1]
      simp only [sum_range_succ]
      have e : ∀ M ∈ range N, g M * (Nat.fib (N + 2 - M) : ℝ) =
          g M * Nat.fib (N + 1 - M) + g M * Nat.fib (N - M) := by
        intro M hM
        simp at hM
        rw [show N + 2 - M = (N - M) + 2 by omega, show N + 1 - M = (N - M) + 1 by omega,
          Nat.fib_add_two]
        push_cast; ring
      rw [sum_congr rfl e, sum_add_distrib]
      simp only [show N + 2 - N = 2 by omega, show N + 2 - (N+1) = 1 by omega,
        show N + 1 - N = 1 by omega, Nat.fib_add_two, show N + 1 + 1 = N + 2 by ring]
      simp [Nat.fib_add_two]
      ring
  exact fun N => (key N).1


lemma lim_u (u g : ℕ → ℝ) (hg : ∀ M, 0 ≤ g M) (hs : Summable (fun M => g M * ρ ^ M))
    (hu : ∀ N, u (N+1) = Nat.fib N - ∑ M ∈ range N, g M * Nat.fib (N - M)) :
    Tendsto (fun N => u (N+1) * ρ ^ (N+1)) atTop
      (𝓝 (ρ / Real.sqrt 5 - ∑' M, g M * ρ ^ (M+1) * (1 / Real.sqrt 5))) := by
  set f : ℕ → ℕ → ℝ := fun N M => if M < N then g M * ρ ^ (M+1) * fr (N - M) else 0 with hf
  have e : ∀ N, u (N+1) * ρ ^ (N+1) = ρ * fr N - ∑' M, f N M := by
    intro N
    have ht : ∑' M, f N M = ∑ M ∈ range N, f N M := by
      apply tsum_eq_sum
      intro M hM; simp at hM; simp [hf, show ¬ M < N by omega]
    rw [ht, hu N, sub_mul]
    congr 1
    · unfold fr; ring
    · rw [sum_mul]
      apply sum_congr rfl
      intro M hM; simp at hM
      simp only [hf, hM, if_true, fr]
      have : ρ ^ (N+1) = ρ ^ (M+1) * ρ ^ (N - M) := by
        rw [← pow_add]; congr 1; omega
      rw [this]; ring
  simp_rw [e]
  apply Tendsto.sub
  · have := fr_tendsto.const_mul ρ
    convert this using 2; ring
  · apply tendsto_tsum_of_dominated_convergence (bound := fun M => g M * ρ ^ (M+1))
    · exact (hs.mul_left ρ).congr (fun M => by ring)
    · intro M
      have h1 : Tendsto (fun N => fr (N - M)) atTop (𝓝 (1 / Real.sqrt 5)) :=
        fr_tendsto.comp (tendsto_sub_atTop_nat M)
      have h2 := h1.const_mul (g M * ρ ^ (M+1))
      apply h2.congr'
      filter_upwards [eventually_gt_atTop M] with N hN
      simp [hf, hN]
    · apply Eventually.of_forall
      intro N M
      simp only [hf]
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (by have := fr_nonneg (N-M); have := hg M; have := ρ_pos; positivity)]
        have := fr_le (N - M)
        have : 0 ≤ g M * ρ ^ (M+1) := by have := hg M; have := ρ_pos; positivity
        nlinarith
      · simp; have := hg M; have := ρ_pos; positivity


lemma main_lim (α γ : ℕ → ℕ) (h0 : α 0 = 1) (h1 : α 1 = 0)
    (hr : ∀ N, α (N+2) + γ N = α (N+1) + α N) (c : ℝ) (hc : c < 1)
    (hb : ∀ K, ∑ M ∈ range K, (γ M : ℝ) * ρ ^ M ≤ c) :
    Tendsto (fun n => ((∑ s ∈ range (n+1+1), α s : ℕ) : ℝ) / ((∑ s ∈ range (n+1), α s : ℕ) : ℝ))
      atTop (𝓝 Real.goldenRatio) := by
  have hρ := ρ_pos
  have hρ1 := ρ_lt_one
  have hgn : ∀ M, 0 ≤ (γ M : ℝ) * ρ ^ M := fun M => by positivity
  have hs : Summable (fun M => (γ M : ℝ) * ρ ^ M) := summable_of_sum_range_le hgn hb
  have hS : ∑' M, (γ M : ℝ) * ρ ^ M ≤ c := Real.tsum_le_of_sum_range_le hgn hb
  have hu := sol (fun N => (α N : ℝ)) (fun N => (γ N : ℝ)) (by simp [h0]) (by simp [h1])
    (fun N => by have := hr N; have : ((α (N+2) + γ N : ℕ) : ℝ) = ((α (N+1) + α N : ℕ) : ℝ) := by rw [this]
                 push_cast at this; linarith)
  have hl := lim_u (fun N => (α N : ℝ)) (fun N => (γ N : ℝ)) (fun M => by positivity) hs hu
  set L := ρ / Real.sqrt 5 - ∑' M, (γ M : ℝ) * ρ ^ (M+1) * (1 / Real.sqrt 5) with hL
  have hL' : L = ρ / Real.sqrt 5 * (1 - ∑' M, (γ M : ℝ) * ρ ^ M) := by
    rw [hL, show (fun M => (γ M : ℝ) * ρ ^ (M+1) * (1 / Real.sqrt 5)) =
      fun M => (ρ / Real.sqrt 5) * ((γ M : ℝ) * ρ ^ M) by ext M; ring, tsum_mul_left]
    ring
  have h5 : 0 < Real.sqrt 5 := by positivity
  have hLpos : 0 < L := by rw [hL']; apply mul_pos (by positivity); linarith
  -- β M = α M ρ^M → L
  have hβ : Tendsto (fun M => (α M : ℝ) * ρ ^ M) atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat 1).1 hl
  have hβle : ∀ M, (α M : ℝ) * ρ ^ M ≤ 1 := by
    intro M
    rcases M with _ | N
    · simp [h0]
    · have e := hu N
      rw [e]
      have : 0 ≤ ∑ M ∈ range N, (γ M : ℝ) * Nat.fib (N - M) := sum_nonneg (fun _ _ => by positivity)
      have hf := fr_le N
      unfold fr at hf
      have : ((Nat.fib N : ℝ) - ∑ M ∈ range N, (γ M : ℝ) * Nat.fib (N - M)) * ρ ^ (N+1) ≤
          (Nat.fib N : ℝ) * ρ ^ N * ρ := by
        rw [pow_succ]; nlinarith [pow_pos hρ N, pow_pos hρ (N+1), mul_pos (pow_pos hρ N) hρ]
      nlinarith
  have hβ0 : ∀ M, 0 ≤ (α M : ℝ) * ρ ^ M := fun M => by positivity
  -- A n ρ^n → L / (1 - ρ)
  have hA : Tendsto (fun n => ((∑ s ∈ range (n+1), α s : ℕ) : ℝ) * ρ ^ n) atTop
      (𝓝 (∑' i, L * ρ ^ i)) := by
    set f : ℕ → ℕ → ℝ := fun n i => if i ≤ n then (α (n - i) : ℝ) * ρ ^ (n - i) * ρ ^ i else 0 with hf
    have e : ∀ n, ((∑ s ∈ range (n+1), α s : ℕ) : ℝ) * ρ ^ n = ∑' i, f n i := by
      intro n
      have ht : ∑' i, f n i = ∑ i ∈ range (n+1), f n i := by
        apply tsum_eq_sum
        intro i hi; simp at hi; simp [hf, show ¬ i ≤ n by omega]
      rw [ht]
      push_cast
      rw [sum_mul, ← sum_range_reflect]
      apply sum_congr rfl
      intro i hi; simp at hi
      simp only [hf, show i ≤ n by omega, if_true, show n + 1 - 1 - i = n - i by omega]
      rw [mul_assoc, ← pow_add, show n - i + i = n by omega]
    simp_rw [e]
    apply tendsto_tsum_of_dominated_convergence (bound := fun i => ρ ^ i)
    · exact summable_geometric_of_lt_one hρ.le hρ1
    · intro i
      have h1 := (hβ.comp (tendsto_sub_atTop_nat i)).mul_const (ρ ^ i)
      apply h1.congr'
      filter_upwards [eventually_ge_atTop i] with n hn
      simp [hf, hn]
    · apply Eventually.of_forall
      intro n i
      simp only [hf]
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (by have := hβ0 (n-i); positivity)]
        have := hβle (n - i)
        nlinarith [pow_pos hρ i]
      · simp; positivity
  have hA' : (∑' i, L * ρ ^ i) ≠ 0 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hρ.le hρ1]
    have : 0 < (1 - ρ)⁻¹ := inv_pos.2 (by linarith)
    positivity
  have hApos : ∀ n, (0:ℝ) < ((∑ s ∈ range (n+1), α s : ℕ) : ℝ) := by
    intro n
    have : 1 ≤ ∑ s ∈ range (n+1), α s := by
      rw [sum_range_succ']; simp [h0]
    exact_mod_cast this
  have hq := ((hA.comp (tendsto_add_atTop_nat 1)).div hA hA').const_mul Real.goldenRatio
  rw [div_self hA', mul_one] at hq
  apply hq.congr
  intro n
  have hn := hApos n
  have hρn : 0 < ρ ^ n := pow_pos hρ n
  simp only [Function.comp_apply, Pi.div_apply]
  rw [pow_succ]
  set A1 : ℝ := ((∑ s ∈ range (n + 1 + 1), α s : ℕ) : ℝ)
  set A0 : ℝ := ((∑ s ∈ range (n + 1), α s : ℕ) : ℝ)
  rw [show A1 * (ρ ^ n * ρ) = (A1 * ρ) * ρ ^ n by ring, mul_div_mul_right _ _ hρn.ne',
    show Real.goldenRatio * (A1 * ρ / A0) = (Real.goldenRatio * ρ) * A1 / A0 by ring,
    gold_mul_ρ, one_mul]


lemma coef_sum_le (p : ℕ[X]) (J : ℕ) :
    ∑ j ∈ range J, (p.coeff j : ℝ) * ρ ^ j ≤ p.eval₂ (Nat.castRingHom ℝ) ρ := by
  have hρ := ρ_pos
  rw [eval₂_eq_sum_range' (Nat.castRingHom ℝ) (n := J + p.natDegree + 1) (by omega)]
  simp only [eq_natCast]
  apply sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
  intro j _ _; positivity

lemma eval_ψp (i : ℕ) : (ψp i).eval₂ (Nat.castRingHom ℝ) ρ = 1 - ρ ^ i := by
  induction i with
  | zero => simp [ψp]
  | succ i ih =>
    have : ψp (i+1) = ψp i + X ^ (i+2) := by simp [ψp, sum_range_succ]
    rw [this, eval₂_add, ih, eval₂_X_pow]
    have h := ρ_sq
    calc 1 - ρ ^ i + ρ ^ (i+2) = 1 - ρ ^ i * (1 - ρ ^ 2) := by ring
      _ = 1 - ρ ^ i * ρ := by rw [h]; ring
      _ = 1 - ρ ^ (i+1) := by ring

noncomputable def Pv (k : ℕ) : ℝ := ∏ i ∈ range k, (1 - ρ ^ (i+1))

lemma eval_Pi (k : ℕ) : (Pi k).eval₂ (Nat.castRingHom ℝ) ρ = Pv k := by
  simp only [Pi, Pv, eval₂_finsetProd, eval_ψp]

lemma γ_partial (K : ℕ) : ∑ M ∈ range K, (γ M : ℝ) * ρ ^ M ≤ ∑ k ∈ range K, ρ ^ (k+1) * Pv k := by
  have hρ := ρ_pos
  unfold γ
  push_cast
  simp_rw [sum_mul]
  rw [sum_comm' (t' := range K) (s' := fun k => Ico (k+1) K)]
  · apply sum_le_sum
    intro k hk
    rw [sum_Ico_eq_sum_range]
    have e : ∀ j ∈ range (K - (k+1)), ((Pi k).coeff (k + 1 + j - (k+1)) : ℝ) * ρ ^ (k + 1 + j) =
        ρ ^ (k+1) * (((Pi k).coeff j : ℝ) * ρ ^ j) := by
      intro j _
      rw [show k + 1 + j - (k+1) = j by omega, pow_add]; ring
    rw [sum_congr rfl e, ← mul_sum, ← eval_Pi]
    exact mul_le_mul_of_nonneg_left (coef_sum_le _ _) (by positivity)
  · intro M k
    simp only [mem_range, mem_Ico]
    omega

lemma telesc (K : ℕ) : ∑ k ∈ range K, ρ ^ (k+1) * Pv k = 1 - Pv K := by
  induction K with
  | zero => simp [Pv]
  | succ K ih =>
    rw [sum_range_succ, ih]
    simp only [Pv, prod_range_succ]
    ring

lemma Pv_nonneg (k : ℕ) : 0 ≤ Pv k := by
  unfold Pv
  apply prod_nonneg
  intro i _
  have := pow_le_one₀ ρ_pos.le ρ_lt_one.le (n := i+1)
  linarith

lemma Pv_le_one (k : ℕ) : Pv k ≤ 1 := by
  unfold Pv
  apply prod_le_one
  · intro i _
    have := pow_le_one₀ ρ_pos.le ρ_lt_one.le (n := i+1)
    linarith
  · intro i _
    have := pow_pos ρ_pos (i+1)
    linarith

lemma Pv_anti (k : ℕ) : Pv (k+1) ≤ Pv k := by
  rw [Pv, prod_range_succ, ← Pv]
  have := Pv_nonneg k
  have := pow_pos ρ_pos (k+1)
  nlinarith

lemma weier (y : ℕ → ℝ) (hy0 : ∀ i, 0 ≤ y i) (hy1 : ∀ i, y i ≤ 1) (n : ℕ) :
    1 - ∑ i ∈ range n, y i ≤ ∏ i ∈ range n, (1 - y i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, prod_range_succ]
    have hP : ∏ i ∈ range n, (1 - y i) ≤ 1 :=
      prod_le_one (fun i _ => by linarith [hy1 i]) (fun i _ => by linarith [hy0 i])
    have := hy0 n
    nlinarith

lemma Pv_lower (K : ℕ) : Pv 3 * ρ ≤ Pv K := by
  have hρ := ρ_pos
  have hρ1 := ρ_lt_one
  have h3 := Pv_nonneg 3
  rcases le_or_gt K 3 with hK | hK
  · have : Pv 3 ≤ Pv K := by
      interval_cases K
      · exact (Pv_anti 2).trans ((Pv_anti 1).trans (Pv_anti 0))
      · exact (Pv_anti 2).trans (Pv_anti 1)
      · exact Pv_anti 2
      · exact le_rfl
    nlinarith
  · obtain ⟨n, rfl⟩ : ∃ n, K = 3 + n := ⟨K - 3, by omega⟩
    have hsplit : Pv (3 + n) = Pv 3 * ∏ x ∈ range n, (1 - ρ ^ (3 + x + 1)) := by
      unfold Pv; rw [prod_range_add]
    rw [hsplit]
    have hw := weier (fun i => ρ ^ (3 + i + 1)) (fun i => by positivity)
      (fun i => pow_le_one₀ hρ.le hρ1.le) n
    have hs : ∑ i ∈ range n, ρ ^ (3 + i + 1) ≤ ρ ^ 2 := by
      have e : ∀ i ∈ range n, ρ ^ (3 + i + 1) = ρ ^ 4 * ρ ^ i := by
        intro i _; rw [← pow_add]; congr 1; omega
      rw [sum_congr rfl e, ← mul_sum]
      have hg : ∑ i ∈ range n, ρ ^ i ≤ (1 - ρ)⁻¹ := by
        have hm := geom_sum_mul_neg ρ n
        rw [← one_div, le_div_iff₀ (by linarith), hm]
        have := pow_pos hρ n
        linarith
      have h1 : (1 - ρ)⁻¹ = (ρ ^ 2)⁻¹ := by rw [ρ_sq]
      rw [h1] at hg
      calc ρ ^ 4 * ∑ i ∈ range n, ρ ^ i ≤ ρ ^ 4 * (ρ ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hg (by positivity)
        _ = ρ ^ 2 := by field_simp
    have : ρ ≤ ∏ x ∈ range n, (1 - ρ ^ (3 + x + 1)) := by
      have := ρ_sq; linarith
    nlinarith

lemma Pv3_pos : 0 < Pv 3 := by
  unfold Pv
  apply prod_pos
  intro i _
  have := pow_lt_one₀ ρ_pos.le ρ_lt_one (n := i+1) (by omega)
  linarith

lemma γ_bound (K : ℕ) : ∑ M ∈ range K, (γ M : ℝ) * ρ ^ M ≤ 1 - Pv 3 * ρ := by
  have := γ_partial K
  rw [telesc] at this
  have := Pv_lower K
  linarith


lemma α0 : α 0 = 1 := by simp [α, Pi]
lemma α1 : α 1 = 0 := by
  simp only [α, sum_range_succ, range_zero, sum_empty, zero_add]
  rw [Pi_coeff_low 1 1 (by norm_num)]
  simp [Pi, coeff_one]

theorem final :
    ∀ T : ℕ → ℕ → ℕ,
      (∀ n : ℕ, 0 < n → T n 1 = 1) →
      (∀ n k : ℕ, n < k → T n k = 0) →
      (∀ n k : ℕ, 1 < k → k ≤ n →
        T n k = ∑ j ∈ range (k-1), T (n-(j+1)) (k-1)) →
      let a n := ∑ k ∈ range (n+1), T (n+1-k) (k+1)
      Tendsto (fun n : ℕ => (a (n+1) : ℝ) / a n) atTop (𝓝 ((1+Real.sqrt 5)/2)) := by
  intro T h1 h2 h3 a
  have ha : ∀ n, a n = ∑ s ∈ range (n+1), α s := fun n => a_eq T h1 h2 h3 n
  have := main_lim α γ α0 α1 α_rec (1 - Pv 3 * ρ)
    (by have := Pv3_pos; have := ρ_pos; nlinarith) γ_bound
  simp_rw [ha]
  exact this


end OMA.Oeis_a186425Proof

open OMA.Oeis_a186425Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a186425.main := final
