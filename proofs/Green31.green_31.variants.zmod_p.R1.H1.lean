import OMAReductions.R_Green31_green_31_variants_zmod_p_R1
import Mathlib

-- READY step Green31.green_31.variants.zmod_p.R1.H1 | PR 116577 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3s14x

open Filter Topology in
theorem a_key (c p : ℕ) (j : ℕ) (hp : 0 < p)
    (h : ((j + 1 : ℕ) : ℤ) * |(c : ℤ) ^ 2 - (p : ℤ)| ≤ (p : ℤ)) :
    |(c : ℝ) / Real.sqrt (p : ℝ) - 1| ≤ 1 / ((j : ℝ) + 1) := by
  have hp' : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hs : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp'
  set x : ℝ := (c : ℝ) / Real.sqrt (p : ℝ) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx2 : x ^ 2 = (c : ℝ) ^ 2 / (p : ℝ) := by
    rw [hx, div_pow, Real.sq_sqrt hp'.le]
  have h' : ((j : ℝ) + 1) * |(c : ℝ) ^ 2 - (p : ℝ)| ≤ (p : ℝ) := by
    exact_mod_cast h
  have h1 : |x ^ 2 - 1| ≤ 1 / ((j : ℝ) + 1) := by
    rw [hx2]
    have : (c : ℝ) ^ 2 / (p : ℝ) - 1 = ((c : ℝ) ^ 2 - (p : ℝ)) / (p : ℝ) := by
      field_simp
    rw [this, abs_div, abs_of_pos hp']
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ hp' hj1]
    linarith
  have h2 : |x - 1| ≤ |x ^ 2 - 1| := by
    have : x ^ 2 - 1 = (x - 1) * (x + 1) := by ring
    rw [this, abs_mul, abs_of_nonneg (by linarith : 0 ≤ x + 1)]
    have := abs_nonneg (x - 1)
    nlinarith
  linarith

open Filter Topology in
theorem a_main
    (H : (∃ S : (n : ℕ) → Finset (ZMod n),
      (∀ p, p.Prime → IsSidon (S p : Set (ZMod p))) ∧
      ∀ k : ℕ, 0 < k → ∃ P : ℕ, ∀ p, p.Prime → P ≤ p →
        (k : ℤ) * |((S p).card : ℤ) ^ 2 - (p : ℤ)| ≤ (p : ℤ))) :
    ∃ S : (n : ℕ) → Finset (ZMod n),
    ∃ o : ℕ → ℝ,
      (o =o[atTop] fun _ : ℕ ↦ (1 : ℝ)) ∧
      (∀ p, p.Prime → IsSidon (S p : Set (ZMod p))) ∧
      (∀ p, p.Prime → ((S p).card : ℝ) = (1 + o p) * Real.sqrt (p : ℝ)) := by
  obtain ⟨S, hS, hk⟩ := H
  refine ⟨S, fun n => if n.Prime then ((S n).card : ℝ) / Real.sqrt (n : ℝ) - 1 else 0,
    ?_, hS, ?_⟩
  · rw [Asymptotics.isLittleO_one_iff, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    obtain ⟨P, hP⟩ := hk (j + 1) (Nat.succ_pos j)
    refine ⟨P, fun n hn => ?_⟩
    by_cases hpr : n.Prime
    · simp only [hpr, if_true]
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt (a_key _ n j hpr.pos (hP n hpr hn)) hj
    · simp only [hpr, if_false]
      simpa using hε
  · intro p hp
    have hs : Real.sqrt (p : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      exact (Real.sqrt_pos.mpr this).ne'
    simp only [hp, if_true]
    field_simp
    ring

end LB3s14x

theorem OMA.solution : OMA.R_Green31_green_31_variants_zmod_p_R1.H1 := fun H => LB3s14x.a_main H
