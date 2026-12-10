import OMAReductions.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Complete Proof of `RiemannHypothesis.robin_criterion.R1.H1.R1.H2.R1.H1.R1.H1`: Monge Cantilever Overhang Bound

Splits `T` into its interior projection `T ∩ Nat.primesLE N` and its exterior cantilever
`T \ Nat.primesLE N`, bounds each exterior prime fiber by the shear increment
`1 / (p - 1) - 1 / p`, and telescopes the reaction forces over `Finset.Icc (N + 1) M`.
-/

namespace V45RobinMongeHelpers

open Real Finset

lemma fiber_nonneg {p : ℕ} (hp : p.Prime) :
    0 ≤ -(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hlog := log_le_sub_one_of_pos hpos
  linarith

lemma fiber_le_telescope {p : ℕ} (hp : p.Prime) :
    -(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) ≤
      1 / (((p - 1 : ℕ) : ℝ)) - 1 / (p : ℝ) := by
  have hp1_nat : 1 ≤ p := hp.one_le
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < p := by linarith
  have hpm1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) hp1_nat
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h1_sub : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) := by field_simp
  have hlog_inv : -log (1 - 1 / (p : ℝ)) = log ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [h1_sub, ← log_inv, inv_div]
  have hbound := log_le_sub_one_of_pos (div_pos hp_pos hpm1_pos)
  have hquot : (p : ℝ) / ((p : ℝ) - 1) - 1 = 1 / ((p : ℝ) - 1) := by field_simp; ring
  rw [hpm1_cast]
  linarith

lemma sum_telescope_Icc (N k : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc (N + 1) (N + k),
      (1 / (((n - 1 : ℕ) : ℝ)) - 1 / (n : ℝ)) =
      1 / (N : ℝ) - 1 / (((N + k : ℕ) : ℝ)) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hins : Finset.Icc (N + 1) (N + (m + 1)) = insert (N + m + 1) (Finset.Icc (N + 1) (N + m)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hins, Finset.sum_insert (by simp), ih]
    have hsub : N + m + 1 - 1 = N + m := by omega
    rw [hsub]
    push_cast
    ring

end V45RobinMongeHelpers

open Real Finset V45RobinMongeHelpers in
theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro N hN T hT
  let f : ℕ → ℝ := fun p => -(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))
  let P := Nat.primesLE N
  have hsplit : ∑ p ∈ T, f p = (∑ p ∈ T ∩ P, f p) + (∑ p ∈ T \ P, f p) := by
    have h := Finset.sum_sdiff (f := f) (Finset.inter_subset_left (s₁ := T) (s₂ := P))
    have hs : T \ (T ∩ P) = T \ P := by ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [hs] at h
    linarith
  have hint_le : ∑ p ∈ T ∩ P, f p ≤ ∑ p ∈ P, f p := by
    refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right ?_
    intro p hpP _
    exact fiber_nonneg (Nat.prime_of_mem_primesLE hpP)
  let K : ℕ := (T \ P).sup id
  have hext_sub : T \ P ⊆ Finset.Icc (N + 1) (N + K) := by
    intro p hp
    obtain ⟨hpT, hpNotP⟩ := Finset.mem_sdiff.mp hp
    have hpr : p.Prime := hT p hpT
    have hgt : N < p := by
      by_contra hle
      push Not at hle
      exact hpNotP (Nat.mem_primesLE.mpr ⟨hle, hpr⟩)
    have hleK : p ≤ K := Finset.le_sup (f := id) hp
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hext_le : ∑ p ∈ T \ P, f p ≤ 1 / (N : ℝ) := by
    have h1 : ∑ p ∈ T \ P, f p ≤
        ∑ p ∈ T \ P, (1 / (((p - 1 : ℕ) : ℝ)) - 1 / (p : ℝ)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      exact fiber_le_telescope (hT p (Finset.mem_sdiff.mp hp).1)
    have h2 : ∑ p ∈ T \ P, (1 / (((p - 1 : ℕ) : ℝ)) - 1 / (p : ℝ)) ≤
        ∑ n ∈ Finset.Icc (N + 1) (N + K), (1 / (((n - 1 : ℕ) : ℝ)) - 1 / (n : ℝ)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hext_sub ?_
      intro n hn _
      have hn_lo : N + 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < n - 1 by omega)
      have hle_n : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show n - 1 ≤ n by omega)
      exact sub_nonneg.mpr (one_div_le_one_div_of_le hnm1_pos hle_n)
    have h3 := sum_telescope_Icc N K hN
    have hpos_end : 0 ≤ 1 / (((N + K : ℕ) : ℝ)) := by positivity
    linarith
  dsimp [f, P] at hsplit hint_le hext_le
  linarith
