import OMAStatements.S_mo_446090
import Mathlib

-- Problem: MathOverflow 446090 (integer points of A + (-A) for a rational polyhedral cone A).
-- Proof: one inclusion is clear. If x = alpha - beta is an integer point with beta = sum d_i a_i,
-- take an integer M above all d_i and g = M * sum a_i. Then x + g = alpha + sum (M - d_i) a_i is an
-- integer point of A and x = (x + g) + (-g).

open Pointwise in
open OMA.S_mo_446090 in
theorem OMA.solution : type_of% @OMA.S_mo_446090.main := by
  intro n m a hsc
  ext x
  constructor
  · rintro ⟨hx1, hx⟩
    obtain ⟨α, hα, β', hβ', rfl⟩ := Set.mem_add.mp hx1
    have hβ : -β' ∈ cone a := Set.mem_neg.mp hβ'
    obtain ⟨d, hd, hdeq⟩ := hβ
    obtain ⟨c, hc, hceq⟩ := hα
    obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ i, d i ≤ M := by
      refine ⟨⌈∑ i, d i⌉₊, fun i => ?_⟩
      calc d i ≤ ∑ j, d j := Finset.single_le_sum (fun j _ => hd j) (Finset.mem_univ i)
        _ ≤ _ := Nat.le_ceil _
    have hb : β' = fun j => -∑ i, d i * (a i j : ℝ) := by
      have h1 : β' = -(-β') := by simp
      rw [h1, hdeq]; ext j; simp
    have ha : α = fun j => ∑ i, c i * (a i j : ℝ) := by
      rw [hceq]; ext j; simp
    obtain ⟨z, hz⟩ := hx
    apply Set.mem_add.mpr
    refine ⟨fun j => α j + β' j + (M : ℝ) * ∑ i, (a i j : ℝ), ⟨?_, ?_⟩,
      fun j => -((M : ℝ) * ∑ i, (a i j : ℝ)), ⟨?_, ?_⟩, ?_⟩
    · refine ⟨fun i => c i + (M - d i), fun i => ?_, ?_⟩
      · have := hM i; have := hc i; linarith
      · ext j
        rw [ha, hb]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
    · refine ⟨fun j => z j + M * ∑ i, a i j, ?_⟩
      ext j
      have := congrFun hz j
      simp only [Pi.add_apply] at this
      rw [this]; push_cast; ring
    · apply Set.mem_neg.mpr
      refine ⟨fun _ => M, fun _ => by positivity, ?_⟩
      ext j
      simp [Finset.mul_sum]
    · refine ⟨fun j => -(M * ∑ i, a i j), ?_⟩
      ext j; push_cast; ring
    · ext j; simp
  · rintro hx
    obtain ⟨y, ⟨hy, hyi⟩, z, ⟨hz, hzi⟩, rfl⟩ := Set.mem_add.mp hx
    refine ⟨Set.mem_add.mpr ⟨y, hy, z, hz, rfl⟩, ?_⟩
    obtain ⟨p, rfl⟩ := hyi
    obtain ⟨q, rfl⟩ := hzi
    exact ⟨fun j => p j + q j, by ext j; simp⟩
