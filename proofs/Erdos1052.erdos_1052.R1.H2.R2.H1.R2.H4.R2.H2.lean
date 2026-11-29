import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H4.R2.H2: hypothesis H2 of reduction
-- Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H4.R2 (strict bounds from the unitary abundancy identity)
-- Credit: @A5omics

/-!
Write the identity as `A * X * Y = 2` with `A = 1 + 2⁻ᵃ > 1` and `X`, `Y` the two products, each a
product of factors `≥ 1`, so `X, Y ≥ 1`. Then `X * Y = 2 / A < 2`, `Y ≤ X * Y < 2`, and
`Y * ∏ p = ∏ (1 + p)` turns `Y < 2` into `∏ (1 + p) < 2 * ∏ p`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R2.H2 := by
  intro n _ S R _ h
  have hA : (1 : ℚ) < 1 + ((2 : ℚ) ^ padicValNat 2 n)⁻¹ := by
    have : (0 : ℚ) < ((2 : ℚ) ^ padicValNat 2 n)⁻¹ := by positivity
    linarith
  have hX : (1 : ℚ) ≤ ∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹) := by
    calc (1 : ℚ) = ∏ q ∈ R, (1 : ℚ) := by simp
      _ ≤ ∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹) :=
        Finset.prod_le_prod (fun _ _ => zero_le_one) (fun q _ => by
          have : (0 : ℚ) ≤ ((q : ℚ) ^ n.factorization q)⁻¹ := by positivity
          linarith)
  have hY : (1 : ℚ) ≤ ∏ p ∈ S, (1 + (p : ℚ)⁻¹) := by
    calc (1 : ℚ) = ∏ p ∈ S, (1 : ℚ) := by simp
      _ ≤ ∏ p ∈ S, (1 + (p : ℚ)⁻¹) :=
        Finset.prod_le_prod (fun _ _ => zero_le_one) (fun p _ => by
          have : (0 : ℚ) ≤ (p : ℚ)⁻¹ := by positivity
          linarith)
  set A := 1 + ((2 : ℚ) ^ padicValNat 2 n)⁻¹
  set X := ∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)
  set Y := ∏ p ∈ S, (1 + (p : ℚ)⁻¹)
  have hXY : X * Y < 2 := by nlinarith
  have hY2 : Y < 2 := by nlinarith
  refine ⟨hXY, hY2, ?_⟩
  have hpos : ∀ p ∈ S, (0 : ℚ) < p := by
    intro p hp
    have hpf : p ∈ n.primeFactors := (Finset.mem_filter.mp hp).1
    exact_mod_cast (Nat.prime_of_mem_primeFactors hpf).pos
  have hprodpos : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) := Finset.prod_pos hpos
  have hmul : Y * ∏ p ∈ S, (p : ℚ) = ∏ p ∈ S, (1 + (p : ℚ)) := by
    simp only [Y]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have := (hpos p hp).ne'
    field_simp
    ring
  have hq : (∏ p ∈ S, (1 + (p : ℚ))) < 2 * ∏ p ∈ S, (p : ℚ) := by
    rw [← hmul]
    nlinarith
  rw [← Nat.cast_lt (α := ℚ)]
  push_cast
  exact hq
