import OMAReductions.R_Erdos400_erdos_400_parts_ii_R1

/-!
The square-root prime relaxation from the reduction of Erdős 400(i) by
@Pixelstorm44 counts the positive excess levels feasible at every prime
`p` with `p ^ 2 ≤ n`. The hypotheses concern the mean and variance of
this relaxed count divided by `log n`, and the mean discrepancy from
the true factorial excess. A Chebyshev bound and a Markov bound transfer
concentration to the original problem.
-/

namespace OMA.R_Erdos400_erdos_400_parts_ii_R1_H2_R1

open Filter Finset
open scoped Topology Classical

private theorem interval_density :
    Tendsto (fun x : ℕ => ((Icc 2 x).card : ℝ) / (x : ℝ)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hx' : (x : ℝ) ≠ 0 := by exact_mod_cast (by omega : x ≠ 0)
  have hc : (Icc 2 x).card = x - 1 := by rw [Nat.card_Icc]; omega
  rw [hc, Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_one, sub_div, div_self hx']

/-- Control bad observations by a scaled squared error and a scaled absolute discrepancy. -/
private theorem bad_density (u v m : ℕ → ℝ) {c ε : ℝ} (hε : 0 < ε)
    (hm : Tendsto m atTop (𝓝 c))
    (hvar : Tendsto (fun x : ℕ => (∑ n ∈ Icc 2 x, (u n - m x) ^ 2) / (x : ℝ)) atTop (𝓝 0))
    (hloss : Tendsto (fun x : ℕ => (∑ n ∈ Icc 2 x, |u n - v n|) / (x : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun x : ℕ =>
      (((Icc 2 x).filter fun n => ε < |v n - c|).card : ℝ) / (x : ℝ)) atTop (𝓝 0) := by
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hbound := (hvar.div_const (δ ^ 2)).add (hloss.div_const δ)
  simp only [zero_div, add_zero] at hbound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [Metric.tendsto_nhds.mp hm δ hδ] with x hx
  rw [Real.dist_eq] at hx
  let bad := (Icc 2 x).filter fun n => ε < |v n - c|
  let weight (n : ℕ) := (u n - m x) ^ 2 / δ ^ 2 + |u n - v n| / δ
  have hnonneg (n : ℕ) : 0 ≤ weight n := by dsimp [weight]; positivity
  have hone (n : ℕ) (hn : n ∈ bad) : 1 ≤ weight n := by
    have hbad := (mem_filter.mp hn).2
    have ht : |v n - c| ≤ |u n - v n| + |u n - m x| + |m x - c| := by
      calc
        |v n - c| ≤ |v n - u n| + |u n - c| := abs_sub_le _ _ _
        _ ≤ |u n - v n| + (|u n - m x| + |m x - c|) := by
          rw [abs_sub_comm (v n) (u n)]
          have hu := abs_sub_le (u n) (m x) c
          linarith
        _ = _ := by ring
    rcases le_or_gt δ |u n - v n| with hd | hd
    · have hratio : 1 ≤ |u n - v n| / δ := (le_div_iff₀ hδ).2 (by simpa using hd)
      have hsq : 0 ≤ (u n - m x) ^ 2 / δ ^ 2 := by positivity
      dsimp [weight]
      linarith
    · have hu : δ ≤ |u n - m x| := by dsimp [δ] at *; linarith
      have hs : δ ^ 2 ≤ (u n - m x) ^ 2 := by
        rw [← sq_abs (u n - m x)]
        exact pow_le_pow_left₀ hδ.le hu 2
      have hratio : 1 ≤ (u n - m x) ^ 2 / δ ^ 2 :=
        (le_div_iff₀ hδ2).2 (by simpa using hs)
      have hl : 0 ≤ |u n - v n| / δ := by positivity
      dsimp [weight]
      linarith
  have hc : (bad.card : ℝ) ≤ ∑ n ∈ Icc 2 x, weight n := calc
    (bad.card : ℝ) = ∑ n ∈ bad, (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ bad, weight n := sum_le_sum hone
    _ ≤ ∑ n ∈ Icc 2 x, weight n :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => hnonneg n)
  calc
    (bad.card : ℝ) / (x : ℝ) ≤ (∑ n ∈ Icc 2 x, weight n) / (x : ℝ) :=
      div_le_div_of_nonneg_right hc (Nat.cast_nonneg x)
    _ = ((∑ n ∈ Icc 2 x, (u n - m x) ^ 2) / (x : ℝ)) / δ ^ 2 +
        ((∑ n ∈ Icc 2 x, |u n - v n|) / (x : ℝ)) / δ := by
      simp only [weight, sum_add_distrib, ← sum_div, add_div, div_div, mul_comm]

/-- Convergence of the empirical mean with only the small-prime constraints. -/
def H1 : Prop := ∀ k : ℕ, 2 ≤ k →
  let u (n : ℕ) : ℝ :=
    ((Icc 1 (k * n)).filter (fun t => ∃ a : Fin k → ℕ,
      (∀ i, a i ≤ n) ∧ n + t = ∑ i, a i ∧
      ∀ p : ℕ, p.Prime → p ^ 2 ≤ n →
        (∑ i, (a i).factorial.factorization p) ≤ n.factorial.factorization p)).card /
    Real.log (n : ℝ)
  ∃ c : ℝ, Tendsto (fun x : ℕ => (∑ n ∈ Icc 2 x, u n) / (x : ℝ)) atTop (𝓝 c)

/-- Vanishing empirical variance with only the small-prime constraints. -/
def H2 : Prop := ∀ k : ℕ, 2 ≤ k →
  let u (n : ℕ) : ℝ :=
    ((Icc 1 (k * n)).filter (fun t => ∃ a : Fin k → ℕ,
      (∀ i, a i ≤ n) ∧ n + t = ∑ i, a i ∧
      ∀ p : ℕ, p.Prime → p ^ 2 ≤ n →
        (∑ i, (a i).factorial.factorization p) ≤ n.factorial.factorization p)).card /
    Real.log (n : ℝ)
  let m (x : ℕ) : ℝ := (∑ n ∈ Icc 2 x, u n) / (x : ℝ)
  Tendsto (fun x : ℕ => (∑ n ∈ Icc 2 x, (u n - m x) ^ 2) / (x : ℝ)) atTop (𝓝 0)

/-- The mean scaled discrepancy due to the omitted large-prime constraints vanishes. -/
def H3 : Prop := ∀ k : ℕ, 2 ≤ k →
  let u (n : ℕ) : ℝ :=
    ((Icc 1 (k * n)).filter (fun t => ∃ a : Fin k → ℕ,
      (∀ i, a i ≤ n) ∧ n + t = ∑ i, a i ∧
      ∀ p : ℕ, p.Prime → p ^ 2 ≤ n →
        (∑ i, (a i).factorial.factorization p) ≤ n.factorial.factorization p)).card /
    Real.log (n : ℝ)
  Tendsto (fun x : ℕ =>
    (∑ n ∈ Icc 2 x, |u n - (Erdos400.g k n : ℝ) / Real.log (n : ℝ)|) / (x : ℝ))
    atTop (𝓝 0)

theorem main : H1 → H2 → H3 → OMA.R_Erdos400_erdos_400_parts_ii_R1.H2 := by
  intro hmean hvar hloss k hk
  obtain ⟨c, hm⟩ := hmean k hk
  refine ⟨c, fun ε hε => ?_⟩
  let good (n : ℕ) : Prop :=
    |(Erdos400.g k n : ℝ) - c * Real.log (n : ℝ)| ≤ ε * Real.log (n : ℝ)
  have hbad := bad_density _ _ _ hε hm (hvar k hk) (hloss k hk)
  have hg : Tendsto (fun x : ℕ => ((((Icc 2 x).filter good).card : ℝ) / (x : ℝ)))
      atTop (𝓝 1) := by
    have h := interval_density.sub hbad
    rw [sub_zero] at h
    refine h.congr fun x => ?_
    have hf :
        (Icc 2 x).filter (fun n => ε < |(Erdos400.g k n : ℝ) / Real.log (n : ℝ) - c|) =
        (Icc 2 x).filter (fun n => ¬good n) := by
      ext n
      simp only [mem_filter, and_congr_right_iff]
      intro hn
      have hlog : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < n from (mem_Icc.mp hn).1))
      simp only [good, not_le]
      have he : (Erdos400.g k n : ℝ) / Real.log (n : ℝ) - c =
          ((Erdos400.g k n : ℝ) - c * Real.log (n : ℝ)) / Real.log (n : ℝ) := by
        rw [sub_div, mul_div_cancel_right₀ _ hlog.ne']
      rw [he, abs_div, abs_of_pos hlog, lt_div_iff₀ hlog]
    rw [hf, ← sub_div]
    have hc := (Icc 2 x).card_filter_add_card_filter_not good
    have hc' : (((Icc 2 x).filter good).card : ℝ) +
        (((Icc 2 x).filter fun n => ¬good n).card : ℝ) = ((Icc 2 x).card : ℝ) := by
      exact_mod_cast hc
    congr 1
    linarith
  change Tendsto (fun x : ℕ => ((((Icc 1 x).filter good).card : ℝ) / (x : ℝ)))
    atTop (𝓝 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg tendsto_const_nhds
    (Eventually.of_forall fun x => ?_) ?_
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg x)
    exact_mod_cast card_le_card (filter_subset_filter _ (Icc_subset_Icc_left (by decide : 1 ≤ 2)))
  · filter_upwards [eventually_ge_atTop 1] with x hx
    apply (div_le_iff₀ (show (0 : ℝ) < x by exact_mod_cast hx)).2
    rw [one_mul]
    have hc : (Icc 1 x).card = x := by simp [Nat.card_Icc]
    exact_mod_cast (card_filter_le (s := Icc 1 x) (p := good)).trans_eq hc

end OMA.R_Erdos400_erdos_400_parts_ii_R1_H2_R1
