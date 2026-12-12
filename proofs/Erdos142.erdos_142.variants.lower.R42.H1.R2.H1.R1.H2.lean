import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R1

import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R1.H2 := by
  classical
  intro A C hcount
  let f : ℕ → ℝ := A.indicator (fun x : ℕ => (x : ℝ)⁻¹)
  have hf : ∀ n, 0 ≤ f n := by
    intro n
    by_cases hn : n ∈ A
    · dsimp only [f]
      rw [Set.indicator_of_mem hn]
      positivity
    · dsimp only [f]
      simp [f, Set.indicator, hn]
  have hf0 : f 0 = 0 := by simp [f, Set.indicator]
  have hC : 0 ≤ C := by
    have hh := hcount 0 ∅ (Finset.empty_subset _) (by intro x hx; simp at hx)
    simpa using hh
  have hbase : (∑ n ∈ Finset.Icc 1 (2 ^ 0), f n) ≤ C := by
    by_cases h1 : 1 ∈ A
    · have hsub : (({1} : Finset ℕ) : Set ℕ) ⊆ A := by
        intro n hn
        have he : n = 1 := Finset.mem_singleton.mp hn
        simpa only [he] using h1
      have hh := hcount 0 {1} (by simp) hsub
      simpa [f, h1] using hh
    · simpa [f, h1] using hC
  have hblock (j : ℕ) :
      (∑ n ∈ Finset.Ioc (2 ^ j) (2 ^ (j + 1)), f n) ≤
        2 * C / ((j : ℝ) + 2) ^ 2 := by
    let T := (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (fun n => n ∈ A)
    have hT : T ⊆ Finset.Icc 1 (2 ^ (j + 1)) := by
      intro n hn
      have hh := (Finset.mem_filter.mp hn).1
      have hb := Finset.mem_Ioc.mp hh
      exact Finset.mem_Icc.mpr ⟨by omega, hb.2⟩
    have hTA : (T : Set ℕ) ⊆ A := fun n hn => (Finset.mem_filter.mp hn).2
    have hc : (T.card : ℝ) ≤ C * (2 : ℝ) ^ (j + 1) / ((j : ℝ) + 2) ^ 2 := by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
        hcount (j + 1) T hT hTA
    have hp : 0 < (2 : ℝ) ^ j := by positivity
    have hsum :
        (∑ n ∈ Finset.Ioc (2 ^ j) (2 ^ (j + 1)), f n) =
          ∑ n ∈ T, (n : ℝ)⁻¹ := by
      simp only [T, f, Finset.sum_filter, Set.indicator]
    calc
      _ = ∑ n ∈ T, (n : ℝ)⁻¹ := hsum
      _ ≤ ∑ n ∈ T, ((2 : ℝ) ^ j)⁻¹ := by
        apply Finset.sum_le_sum
        intro n hn
        have hb := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1.le
        have hbr : (2 : ℝ) ^ j ≤ (n : ℝ) := by exact_mod_cast hb
        simpa only [one_div] using one_div_le_one_div_of_le hp hbr
      _ = (T.card : ℝ) * ((2 : ℝ) ^ j)⁻¹ := by simp
      _ ≤ (C * (2 : ℝ) ^ (j + 1) / ((j : ℝ) + 2) ^ 2) * ((2 : ℝ) ^ j)⁻¹ :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by
        rw [pow_succ]
        field_simp
        <;> ring
  have hprefix : ∀ j : ℕ,
      (∑ n ∈ Finset.Icc 1 (2 ^ j), f n) ≤
        C + ∑ i ∈ Finset.range j, 2 * C / ((i : ℝ) + 2) ^ 2 := by
    intro j
    induction j with
    | zero => simpa using hbase
    | succ j ih =>
      have hpow : 2 ^ j ≤ 2 ^ (j + 1) := by
        rw [pow_succ]
        omega
      have hunion : Finset.Icc 1 (2 ^ (j + 1)) =
          Finset.Icc 1 (2 ^ j) ∪ Finset.Ioc (2 ^ j) (2 ^ (j + 1)) := by
        ext n
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
        omega
      have hdis : Disjoint (Finset.Icc 1 (2 ^ j))
          (Finset.Ioc (2 ^ j) (2 ^ (j + 1))) := by
        apply Finset.disjoint_left.mpr
        intro n hn hn'
        have hh := Finset.mem_Icc.mp hn
        have hh' := Finset.mem_Ioc.mp hn'
        omega
      rw [hunion, Finset.sum_union hdis, Finset.sum_range_succ]
      have hb := hblock j
      linarith
  have hpseries : Summable (fun i : ℕ => ((i : ℝ) ^ 2)⁻¹) := by
    simpa only [Real.rpow_two] using
      (Real.summable_nat_rpow_inv.mpr (by norm_num : 1 < (2 : ℝ)))
  have hshift : Summable (fun i : ℕ => ((((i + 2 : ℕ) : ℝ)) ^ 2)⁻¹) :=
    hpseries.comp_injective (show Function.Injective (fun i : ℕ => i + 2) from
      fun a b h => Nat.add_right_cancel h)
  have hs : Summable (fun i : ℕ => 2 * C / ((i : ℝ) + 2) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat, div_eq_mul_inv] using hshift.mul_left (2 * C)
  have hterms : ∀ i : ℕ, 0 ≤ 2 * C / ((i : ℝ) + 2) ^ 2 := by
    intro i
    positivity
  have hpow : ∀ n : ℕ, n ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ]
      have hp : 0 < 2 ^ n := by positivity
      omega
  have htotal : ∀ N : ℕ, (∑ n ∈ Finset.range N, f n) ≤
      C + ∑' i : ℕ, 2 * C / ((i : ℝ) + 2) ^ 2 := by
    intro N
    have hsub : Finset.range N ⊆ insert 0 (Finset.Icc 1 (2 ^ N)) := by
      intro n hn
      by_cases hn0 : n = 0
      · simp [hn0]
      · apply Finset.mem_insert_of_mem
        apply Finset.mem_Icc.mpr
        have hlt := Finset.mem_range.mp hn
        exact ⟨by omega, (by omega : n ≤ N).trans (hpow N)⟩
    have hh := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun n hn hn' => hf n)
    have hznot : 0 ∉ Finset.Icc 1 (2 ^ N) := by simp
    rw [Finset.sum_insert hznot, hf0, zero_add] at hh
    exact hh.trans ((hprefix N).trans (by
      have htail := hs.sum_le_tsum (Finset.range N) (fun i hi => hterms i)
      linarith only [htail]))
  exact summable_of_sum_range_le hf htotal
