import OMAStatements.S_oeis_a339931

-- Source: https://oeis.org/A339931
-- The table stability argument is adapted from @perturbedmuffin on A339930,
-- https://github.com/lefttosolve2/open-math-agents/pull/141671
-- The new argument uses only first visits and one direction of the error.

namespace OMA.R_oeis_a339931_R1
open OMA.S_oeis_a339931
open Asymptotics Filter
open scoped Topology

private theorem table_length (k : ℕ) : (table k).length = k + 4 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [table, extend, List.length_append, List.length_singleton, ih]

private theorem table_getD_stable {k l i : ℕ} (hkl : k ≤ l) (hi : i < k + 4) :
    (table l).getD i 0 = (table k).getD i 0 := by
  induction l with
  | zero =>
      have hk : k = 0 := by omega
      subst k
      rfl
  | succ l ih =>
      by_cases h : k ≤ l
      · rw [table, extend, List.getD_append _ _ _ _ (by rw [table_length]; omega)]
        exact ih h
      · have he : k = l + 1 := by omega
        subst k
        rfl

private theorem a_eq_table_getD {m k : ℕ} (hm : 1 ≤ m) (hk : m ≤ k + 4) :
    a m = (table k).getD (m - 1) 0 := by
  unfold a
  rcases le_total m k with h | h
  · exact (table_getD_stable h (by omega)).symm
  · exact table_getD_stable h (by omega)

private theorem a_eq_table_getLastD (k : ℕ) : a (k + 4) = (table k).getLastD 0 := by
  rw [a_eq_table_getD (k := k) (by omega) (by omega),
    List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, table_length]

private theorem recurrence {n : ℕ} (hn : 4 ≤ n) :
    a (n + 1) = a (max 1 (n - 3 - (a n)^2)) + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 4 := ⟨n - 4, by omega⟩
  rw [a_eq_table_getD (k := k + 1) (by omega) (by omega)]
  rw [table, extend, List.getD_append_right _ _ _ _ (by rw [table_length]; omega)]
  rw [table_length, show k + 4 + 1 - 1 - (k + 4) = 0 by omega]
  simp only [List.getD_cons_zero]
  rw [← a_eq_table_getLastD]
  rw [a_eq_table_getD (m := max 1 (k + 4 - 3 - (a (k + 4)) ^ 2))
    (k := k) (by omega) (by omega)]
  have hidx : k + 4 - 3 - (a (k + 4)) ^ 2 - 1 =
      max 1 (k + 4 - 3 - (a (k + 4)) ^ 2) - 1 := by omega
  rw [hidx]

private theorem top_height (u d : ℕ → ℕ) (g : ℕ → ℝ)
    (hg : ∀ n, 0 ≤ g n) (hc : ∀ n, g n ^ 3 = 3*(n:ℝ))
    (large : ∀ b : ℝ, ∀ᶠ n : ℕ in atTop, b ≤ g n)
    (pay : ∀ n, u n ^ 3 ≤ 3*n + 2*u n ^2 + 6*u n*d n)
    (loss : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, (d n:ℝ) ≤ δ*(g n)^2) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, (u n:ℝ) ≤ (1+δ)*g n := by
  intro δ hδ
  filter_upwards [large (4/δ), loss (δ/12) (by positivity)] with n hl hd
  have h0 := hg n
  have hp : 4 ≤ g n * δ := (div_le_iff₀ hδ).mp hl
  have he : (u n:ℝ)^3 ≤ 3*(n:ℝ) + 2*(u n:ℝ)^2 + 6*(u n:ℝ)*(d n:ℝ) := by
    exact_mod_cast pay n
  rw [← hc] at he
  by_cases hs : (u n:ℝ) ≤ g n
  · nlinarith
  push Not at hs
  have hu : 0 < (u n : ℝ) := h0.trans_lt hs
  have hk : (d n : ℝ) ≤ δ / 12 * (g n * u n) := by
    exact hd.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
  have h₁ := mul_le_mul_of_nonneg_left hk (show (0:ℝ) ≤ 6 * u n by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hp (sq_nonneg (u n:ℝ))
  have h₃ := mul_nonneg h0 (sub_nonneg.mpr (pow_le_pow_left₀ h0 hs.le 2))
  apply le_of_mul_le_mul_right _ (show 0 < (u n:ℝ)^2 by positivity)
  linarith only [he,h₁,h₂,h₃]

private theorem gap_bound {x y δ : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) (hδ : 0 < δ)
    (big : 3*(1+δ)^2 + 13 ≤ δ*x)
    (cost : x^3 ≤ y^3 + 12 + 3*(1+δ/4)^2*x^2) (small : δ ≤ 1) :
    x ≤ y + (1+δ) := by
  by_contra! bad
  have hcube := pow_le_pow_left₀ hy (show y ≤ x-(1+δ) by linarith) 3
  have he : (1+δ/4)^2 ≤ 1+δ*2/3 := by nlinarith
  have hex := mul_le_mul_of_nonneg_right he (sq_nonneg x)
  have hx' := mul_le_mul_of_nonneg_right big (show 0 ≤ x by linarith)
  have hdd : 0 ≤ (1+δ)^3 := by positivity
  linarith only [cost,hcube,hex,hx',hdd,hx]

private theorem lower_height (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n)
    (hc : ∀ n, g n ^ 3 = 3*(n:ℝ)) (hm : Monotone g)
    (large : ∀ b : ℝ, ∀ᶠ n : ℕ in atTop, b ≤ g n)
    (up : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, (a n:ℝ) ≤ (1+δ)*g n)
    (δ : ℝ) (hδ : 0 < δ) (small : δ ≤ 1) :
    ∃ C : ℝ, ∀ n : ℕ, g n ≤ (1+δ)*(a n:ℝ) + C := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 (up (δ/4) (by positivity))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (large ((3*(1+δ)^2+13)/δ))
  let B := K + N + 5
  refine ⟨g B, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hbase : n ≤ B
    · exact (hm hbase).trans (le_add_of_nonneg_left (by positivity))
    have hn : 4 ≤ n-1 := by unfold B at hbase; omega
    let p := max 1 (n-1-3-a (n-1)^2)
    have recu : a n = a p + 1 := by
      simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega), p] using recurrence hn
    have hu : (a (n-1):ℝ) ≤ (1+δ/4)*g n := by
      apply (hK (n-1) (by unfold B at hbase; omega)).trans
      exact mul_le_mul_of_nonneg_left (hm (Nat.sub_le n 1)) (by positivity)
    have lag : n ≤ p+4+a (n-1)^2 := by unfold p; omega
    have lag' : (n:ℝ) ≤ (p:ℝ)+4+(a (n-1):ℝ)^2 := by exact_mod_cast lag
    have cost : (g n)^3 ≤ (g p)^3 + 12 + 3*(1+δ/4)^2 * (g n)^2 := by
      have hs := pow_le_pow_left₀ (by positivity) hu 2
      rw [hc, hc]
      linarith only [lag',hs]
    have big : 3*(1+δ)^2+13 ≤ δ*g n := by
      rw [mul_comm δ]
      exact (div_le_iff₀ hδ).mp (hN n (by unfold B at hbase; omega))
    have h₁ : 1 ≤ g n := by
      have hh := mul_le_mul_of_nonneg_right small (hg n)
      nlinarith [sq_nonneg (1+δ)]
    have bnd := gap_bound h₁ (hg p) hδ big cost small
    have prev := ih p (by unfold p; omega)
    rw [recu, Nat.cast_add, Nat.cast_one]
    linarith only [bnd,prev]

private theorem combine (g : ℕ → ℝ)
    (large : ∀ b : ℝ, ∀ᶠ n : ℕ in atTop, b ≤ g n)
    (up : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, (a n:ℝ) ≤ (1+δ)*g n)
    (lo : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ C : ℝ, ∀ n : ℕ, g n ≤ (1+δ)*(a n:ℝ)+C) :
    IsEquivalent atTop (fun n : ℕ => (a n:ℝ)) g := by
  apply isEquivalent_of_tendsto_one
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let δ := min 1 (ε/3)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hε' : 3*δ ≤ ε := by linarith [show δ ≤ ε/3 from min_le_right _ _]
  obtain ⟨C,hC⟩ := lo δ hδ (min_le_left _ _)
  filter_upwards [up δ hδ, large 1, large (C/δ)] with n hu h1 hlim
  have hpos : 0 < g n := by linarith
  change dist ((a n:ℝ) / g n) 1 < ε
  rw [Real.dist_eq, abs_lt]
  have h₁ : C ≤ g n * δ := (div_le_iff₀ hδ).mp hlim
  have h₂ := mul_le_mul_of_nonneg_right hε' hpos.le
  have h₃ := mul_pos hδ hpos
  constructor
  · have b : (1-ε) * g n < (a n:ℝ) := by
      by_cases h : g n ≤ (a n:ℝ)
      · linarith only [h,h₂,h₃]
      · have w := mul_le_mul_of_nonneg_left (le_of_not_ge h) hδ.le
        linarith only [hC n,w,h₁,h₂,h₃]
    linarith only [(lt_div_iff₀ hpos).mpr b]
  · have b : (a n:ℝ) < (1+ε)*g n := by linarith only [hu,h₂,h₃]
    linarith only [(div_lt_iff₀ hpos).mpr b]

/-- The first visits already pay for the cubic cost, up to the total shortfall
at their predecessors. No monotonicity or nontruncation assumption is needed. -/
def H1 : Prop :=
  ∀ n : ℕ, a n ^ 3 ≤ 3*n + 2*(a n)^2 + 6*a n *
    (∑ i ∈ Finset.range (n+1), if ∀ j ∈ Finset.range i, a j ≠ a i then
      a i - 1 - a (i-1) else 0)

/-- A one-sided average condition on first visits only. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    ((∑ i ∈ Finset.range (n+1), if ∀ j ∈ Finset.range i, a j ≠ a i then
      a i - 1 - a (i-1) else 0) : ℕ) ≤ δ * ((3 * (n:ℝ)) ^ ((1:ℝ)/3))^2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a339931.main := by
  intro pay loss
  let g (n : ℕ) := (3*(n:ℝ))^((1:ℝ)/3)
  have hg : ∀ n, 0 ≤ g n := by intro n; unfold g; positivity
  have hc : ∀ n, g n ^ 3 = 3*(n:ℝ) := by
    intro n
    unfold g
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hm : Monotone g := by
    intro i j h
    exact Real.rpow_le_rpow (by positivity) (by gcongr) (by positivity)
  have large : ∀ b : ℝ, ∀ᶠ n : ℕ in atTop, b ≤ g n := by
    intro b
    obtain ⟨k,hk⟩ := exists_nat_gt (b^3)
    filter_upwards [eventually_ge_atTop k] with n hn
    have h : (k:ℝ) ≤ n := by exact_mod_cast hn
    by_contra! he
    have gt := pow_lt_pow_left₀ he (hg n) (by decide : (3:ℕ) ≠ 0)
    linarith only [h,hk,hc n,gt,Nat.cast_nonneg (α:=ℝ) n]
  let D (n : ℕ) := ∑ i ∈ Finset.range (n+1), if ∀ j ∈ Finset.range i, a j ≠ a i then
      a i - 1 - a (i-1) else 0
  have up := top_height a D g hg hc large pay loss
  exact combine g large up (lower_height g hg hc hm large up)

end OMA.R_oeis_a339931_R1
