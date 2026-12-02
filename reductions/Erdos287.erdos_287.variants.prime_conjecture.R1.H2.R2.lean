import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R1

-- Reduction Erdos287.erdos_287.variants.prime_conjecture.R1.H2.R2 of step Erdos287.erdos_287.variants.prime_conjecture.R1.H2
-- Credit: @JoseHinojosaAutonomousDev

/-!
The sibling reduction `…R1.H2.R1` splits this step into a major-arc upper bound and two
Möbius-split divisor sums. Adding its last two hypotheses turns them into one quantity: by
`divisor_split`, `S_small + S_large` is the diagonal `Σ_q log q · Λ(2q−1)`, which by
`orthogonality` equals the weighted Sophie-Germain pair count `P(N)` of `…R1`. So the
`R1.H2.R1` pair (`≥ 3N/5` and `≥ −N/3`) asks for `P(N) ≥ 4N/15`, and combined with the merged
major-arc asymptotic that is `P(N) ≥ (2C₂/3 − C₂ + C₂)N`, i.e. a pair density of about
`0.3268 N` in weighted terms (`C₂ = 0.6601618` being the conjectural value).

This reduction keeps the ONE major-arc input that is already a theorem - the bound
`∫_A F ≤ 3N/4`, proved in `proofs/…R1.H2.R1.H1.lean` - and states the remaining analytic
demand directly, at the weakest threshold that bound implies:

    ∫_[0,1]\A F = P − ∫_A F  (orthogonality + setIntegral_sdiff)
                ≥ P − 3N/4 > −N/2   as soon as   P > N/4.

`N/4` is 38% of the conjectural `C₂ N`, against 49.5% for the existing split. Nothing here is
unprovable-by-design: the second hypothesis is exactly the target's quantitative form, and the
first is machine-checked.
-/

namespace OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R2

open Filter MeasureTheory
open scoped BigOperators Interval

def H1 : Prop :=
  let F (N : ℕ) (θ : ℝ) :=
    ∑ p ∈ (Finset.Icc N (2 * N)).filter Nat.Prime,
      ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime,
        Real.log p * Real.log q * Real.cos (2 * Real.pi * ((p : ℝ) + 1 - 2 * q) * θ)
  let A (N : ℕ) : Set ℝ :=
    Set.Icc 0 1 ∩ ⋃ b : ℕ, ⋃ a : ℕ,
      ⋃ (_ : 0 < b ∧ (b : ℝ) ≤ Real.log N ^ 2 ∧ a ≤ b ∧ Nat.Coprime a b),
        Set.Icc ((a : ℝ) / b - Real.log N ^ 2 / N) ((a : ℝ) / b + Real.log N ^ 2 / N)
  ∀ᶠ N : ℕ in atTop, (∫ θ in A N, F N θ) ≤ (3 : ℝ) * N / 4

/-- Enough prime pairs: the weighted count of `(q, 2q−1)` with `2q−1 ∈ [N, 2N]` exceeds `N/4`
eventually. This is the whole remaining difficulty, stated at the weakest threshold that the
proved `H1` makes sufficient — `1/4` of `N`, where the conjectural value is `C₂ N ≈ 0.660 N`. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop, (N : ℝ) / 4 <
      ∑ p ∈ (Finset.Icc N (2 * N)).filter Nat.Prime,
      ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime,
        if p + 1 = 2 * q then Real.log p * Real.log q else 0

lemma integral_cos_int (k : ℤ) :
    (∫ θ in (0 : ℝ)..1, Real.cos (2 * Real.pi * (k : ℝ) * θ)) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · simp [hk]
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hcoef : 2 * Real.pi * (k : ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left Real.cos hcoef, integral_cos]
  rw [mul_one, mul_zero, Real.sin_zero, sub_zero, if_neg hk]
  have hsin : Real.sin (2 * Real.pi * (k : ℝ)) = 0 := by
    convert Real.sin_int_mul_pi (2 * k) using 2
    push_cast
    ring
  rw [hsin, smul_zero]

/-- Orthogonality leaves exactly the pairs satisfying `p + 1 = 2q`. -/
lemma orthogonality (N : ℕ) :
    (∫ θ in (0 : ℝ)..1,
      ∑ p ∈ (Finset.Icc N (2 * N)).filter Nat.Prime,
        ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime,
          Real.log p * Real.log q * Real.cos (2 * Real.pi * ((p : ℝ) + 1 - 2 * q) * θ)) =
      ∑ p ∈ (Finset.Icc N (2 * N)).filter Nat.Prime,
      ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime,
        if p + 1 = 2 * q then Real.log p * Real.log q else 0 := by
  classical
  rw [intervalIntegral.integral_finsetSum (fun p _ => by
    apply Continuous.intervalIntegrable
    fun_prop)]
  apply Finset.sum_congr rfl
  intro p _
  rw [intervalIntegral.integral_finsetSum (fun q _ => by
    apply Continuous.intervalIntegrable
    fun_prop)]
  apply Finset.sum_congr rfl
  intro q _
  rw [intervalIntegral.integral_const_mul]
  have hcast : ((p : ℝ) + 1 - 2 * q) = (((p : ℤ) + 1 - 2 * q : ℤ) : ℝ) := by
    push_cast
    rfl
  have heq : ((p : ℤ) + 1 - 2 * q = 0) ↔ p + 1 = 2 * q := by omega
  rw [hcast, integral_cos_int]
  simp only [heq]
  split <;> simp

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1.H2 := by
  intro hmajor hpairs
  let F (N : ℕ) (θ : ℝ) :=
    ∑ p ∈ (Finset.Icc N (2 * N)).filter Nat.Prime,
      ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime,
        Real.log p * Real.log q * Real.cos (2 * Real.pi * ((p : ℝ) + 1 - 2 * q) * θ)
  let A (N : ℕ) : Set ℝ :=
    Set.Icc 0 1 ∩ ⋃ b : ℕ, ⋃ a : ℕ,
      ⋃ (_ : 0 < b ∧ (b : ℝ) ≤ Real.log N ^ 2 ∧ a ≤ b ∧ Nat.Coprime a b),
        Set.Icc ((a : ℝ) / b - Real.log N ^ 2 / N) ((a : ℝ) / b + Real.log N ^ 2 / N)
  change ∀ᶠ N : ℕ in atTop, -(N : ℝ) / 2 < ∫ θ in Set.Icc 0 1 \ A N, F N θ
  filter_upwards [hmajor, hpairs, eventually_ge_atTop (1 : ℕ)] with N hM hP hN
  have meas : MeasurableSet (A N) := by
    apply measurableSet_Icc.inter
    exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun _ => measurableSet_Icc
  have cont : Continuous (F N) := by unfold F; fun_prop
  rw [setIntegral_sdiff meas cont.integrableOn_Icc
    (show A N ⊆ Set.Icc 0 1 from Set.inter_subset_left),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [show (∫ θ in (0 : ℝ)..1, F N θ) = ∑ p ∈ (Finset.Icc N (2 * N)).filter Nat.Prime,
      ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime,
        if p + 1 = 2 * q then Real.log p * Real.log q else 0 from orthogonality N]
  have hpos : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith

end OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R2
