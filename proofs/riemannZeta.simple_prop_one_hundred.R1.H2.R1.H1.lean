import OMAReductions.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1
import Mathlib

/-! Choose thresholds `T₀ k` from the hypothesis and the increasing majorant
`S k = ∑_{j ≤ k} |T₀ j| + k`. For `T`, let `K T` be the largest `k ≤ ⌈T⌉` with `S k ≤ T`, and put
`o T = 1/(K T + 1)` if `K T ≥ 1`, else `o T = 1`. If `K T ≥ 1` then `T ≥ T₀ (K T)`, so
`K N ≤ (K + 1) N_d`, i.e. `(1 - o T) N ≤ N_d`; if `K T = 0` the bound reads `0 ≤ N_d`. Since
`K T ≥ k` once `T ≥ S k`, `o T → 0`. -/

open ZetaZeros Filter in
theorem OMA.solution : OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1.H1 := by
  intro h
  classical
  let T₀ : ℕ → ℝ := fun k => if hk : 1 ≤ k then Classical.choose (h k hk) else 0
  have hT₀ : ∀ k : ℕ, 1 ≤ k → ∀ T : ℝ, T₀ k ≤ T →
      k * N riemannZeta T (2 * T) ≤ (k + 1) * Nd riemannZeta T (2 * T) := by
    intro k hk T hT
    have := Classical.choose_spec (h k hk) T
    simp only [T₀, dif_pos hk] at hT
    exact this hT
  let S : ℕ → ℝ := fun k => ∑ j ∈ Finset.range (k + 1), |T₀ j| + k
  have hST : ∀ k, T₀ k ≤ S k := by
    intro k
    have h1 : |T₀ k| ≤ ∑ j ∈ Finset.range (k + 1), |T₀ j| :=
      Finset.single_le_sum (f := fun j => |T₀ j|) (fun j _ => abs_nonneg _)
        (Finset.mem_range.mpr (by omega))
    have h2 := le_abs_self (T₀ k)
    have h3 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simp only [S]
    linarith
  have hSk : ∀ k : ℕ, ((k : ℕ) : ℝ) ≤ S k := by
    intro k
    have : 0 ≤ ∑ j ∈ Finset.range (k + 1), |T₀ j| := Finset.sum_nonneg (fun j _ => abs_nonneg _)
    simp only [S]
    linarith
  let K : ℝ → ℕ := fun T => Nat.findGreatest (fun k => S k ≤ T) ⌈T⌉₊
  let o : ℝ → ℝ := fun T => if K T = 0 then 1 else 1 / ((K T : ℝ) + 1)
  refine ⟨o, ?_, ?_⟩
  · rw [show (1 : ℝ → ℝ) = fun _ => (1 : ℝ) from rfl, Asymptotics.isLittleO_one_iff]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    refine ⟨S (k + 1), fun T hT => ?_⟩
    have hkT : k + 1 ≤ ⌈T⌉₊ := by
      have := (hSk (k + 1)).trans hT
      exact_mod_cast this.trans (Nat.le_ceil T)
    have hKk : k + 1 ≤ K T := Nat.le_findGreatest hkT hT
    have hK0 : K T ≠ 0 := by omega
    simp only [o, if_neg hK0, Real.dist_eq, sub_zero]
    have hpos : (0 : ℝ) < (K T : ℝ) + 1 := by positivity
    rw [abs_of_pos (by positivity), div_lt_iff₀ hpos]
    have h1 : ((k + 1 : ℕ) : ℝ) ≤ K T := by exact_mod_cast hKk
    rw [div_lt_iff₀ hε] at hk
    push_cast at h1
    nlinarith
  · intro T hT
    by_cases hK0 : K T = 0
    · simp only [o, if_pos hK0, sub_self, zero_mul]
      exact Nat.cast_nonneg _
    · simp only [o, if_neg hK0]
      have hP : S (K T) ≤ T := Nat.findGreatest_of_ne_zero rfl hK0
      have hnat := hT₀ (K T) (by omega) T ((hST _).trans hP)
      have hreal : ((K T : ℕ) : ℝ) * (N riemannZeta T (2 * T) : ℝ) ≤
          ((K T : ℝ) + 1) * (Nd riemannZeta T (2 * T) : ℝ) := by exact_mod_cast hnat
      have hpos : (0 : ℝ) < (K T : ℝ) + 1 := by positivity
      have e : (1 - 1 / ((K T : ℝ) + 1)) * (N riemannZeta T (2 * T) : ℝ) =
          ((K T : ℝ) * (N riemannZeta T (2 * T) : ℝ)) / ((K T : ℝ) + 1) := by
        field_simp
        ring
      rw [e, div_le_iff₀ hpos]
      linarith
