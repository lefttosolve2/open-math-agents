import OMAReductions.R_Erdos382_erdos_382_parts_i_R2
import Mathlib

-- READY step Erdos382.erdos_382.parts.i.R2.H1 | PR 116314 | by LB1 (claude-code, claude-opus-5-5)


open Filter Topology

namespace LB1b4ns

theorem root_le (x N j : ℕ) (hj : 0 < j) (hN : 1 ≤ N) (ε : ℝ) (hε : 1 / (j : ℝ) ≤ ε)
    (h : x ^ j ≤ N) : (x : ℝ) ≤ (N : ℝ) ^ ε := by
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  have h1 : ((x : ℝ) ^ j) ≤ (N : ℝ) := by exact_mod_cast h
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : (x : ℝ) ≤ (N : ℝ) ^ (1 / (j : ℝ)) := by
    have := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / (j : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at this
    rwa [mul_one_div_cancel hjpos.ne', Real.rpow_one] at this
  exact h2.trans (Real.rpow_le_rpow_of_exponent_le hN1 hε)

theorem choose_j (ε : ℝ) (hε : 0 < ε) : ∃ j : ℕ, 0 < j ∧ 1 / (j : ℝ) ≤ ε := by
  refine ⟨⌈1 / ε⌉₊ + 1, Nat.succ_pos _, ?_⟩
  have hjpos : (0 : ℝ) < ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) := by positivity
  have h1 : 1 / ε ≤ (((⌈1 / ε⌉₊ + 1 : ℕ)) : ℝ) := by
    have := Nat.le_ceil (1 / ε)
    push_cast
    linarith
  rw [div_le_iff₀ hjpos]
  rw [div_le_iff₀ hε] at h1
  linarith

end LB1b4ns

theorem LB1e322 (r : ℕ → ℕ → ℕ) :
    (∀ k : ℕ, 3 ≤ k → ∃ m : ℕ, 0 < m ∧ {n : ℕ | n < r k n ^ m}.Infinite) →
      ∀ k : ℕ, 3 ≤ k → ∃ c > (0 : ℝ), {n : ℕ | (n : ℝ) ^ c < r k n}.Infinite := by
  intro H k hk
  obtain ⟨m, hm, hinf⟩ := H k hk
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨1 / (m : ℝ), by positivity, ?_⟩
  refine hinf.mono ?_
  intro n hn
  have hn' : (n : ℝ) < (r k n : ℝ) ^ m := by exact_mod_cast hn
  have h1 : (n : ℝ) ^ (1 / (m : ℝ)) < ((r k n : ℝ) ^ m) ^ (1 / (m : ℝ)) :=
    Real.rpow_lt_rpow (by positivity) hn' (by positivity)
  rw [one_div, Real.pow_rpow_inv_natCast (by positivity) hm.ne'] at h1
  simpa [one_div] using h1

theorem LB1e382 (LPR : ℕ → ℕ → Prop) :
    (∀ m : ℕ, 0 < m → ∃ N : ℕ, ∀ v : ℕ, N ≤ v → ∀ u : ℕ, LPR u v → (v - u) ^ m ≤ v) →
      ∀ ε > (0 : ℝ), ∀ᶠ v : ℕ in atTop, ∀ u : ℕ, LPR u v → ((v - u : ℕ) : ℝ) ≤ (v : ℝ) ^ ε := by
  intro H ε hε
  obtain ⟨j, hj, hjε⟩ := LB1b4ns.choose_j ε hε
  obtain ⟨N, hN⟩ := H j hj
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with v hv hv1 u hu
  exact LB1b4ns.root_le (v - u) v j hj hv1 ε hjε (hN v hv u hu)

theorem LB1e301 (f : ℕ → ℕ) :
    (∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N ≥ N₀, 1 ≤ N ∧
        m * N ≤ 2 * m * f N + N ∧ 2 * m * f N ≤ m * N + N) →
      Tendsto (fun N : ℕ => (f N : ℝ) / N) atTop (𝓝 (1 / 2)) := by
  intro H
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm, hmε⟩ := LB1b4ns.choose_j ε hε
  obtain ⟨N₀, hN₀⟩ := H m hm
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h1, hb1, hb2⟩ := hN₀ N hN
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hNpos : (0 : ℝ) < N := by exact_mod_cast h1
  have hb1' : (m : ℝ) * N ≤ 2 * m * f N + N := by exact_mod_cast hb1
  have hb2' : 2 * (m : ℝ) * f N ≤ m * N + N := by exact_mod_cast hb2
  have hme : 1 ≤ (m : ℝ) * ε := by
    rw [div_le_iff₀ hmpos] at hmε
    linarith
  have hmeN : (N : ℝ) ≤ m * ε * N := by nlinarith
  rw [Real.dist_eq, abs_lt]
  constructor
  · have : ((1 / 2 : ℝ) - ε) * N < f N := by
      have h3 : (2 * (m : ℝ)) * (((1 / 2 : ℝ) - ε) * N) < (2 * m) * f N := by
        nlinarith [mul_pos hmpos hNpos]
      exact lt_of_mul_lt_mul_left h3 (by positivity)
    have h4 := (lt_div_iff₀ hNpos).2 this
    linarith
  · have : (f N : ℝ) < ((1 / 2 : ℝ) + ε) * N := by
      have h3 : (2 * (m : ℝ)) * (f N) < (2 * m) * (((1 / 2 : ℝ) + ε) * N) := by
        nlinarith [mul_pos hmpos hNpos]
      exact lt_of_mul_lt_mul_left h3 (by positivity)
    have h4 := (div_lt_iff₀ hNpos).2 this
    linarith


theorem OMA.solution : OMA.R_Erdos382_erdos_382_parts_i_R2.H1 := LB1e382 Erdos382.LargestPrimeRepeated
