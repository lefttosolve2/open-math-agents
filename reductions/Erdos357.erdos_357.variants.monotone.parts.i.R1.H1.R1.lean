import OMAReductions.R_Erdos357_erdos_357_variants_monotone_parts_i_R1

namespace OMA.R_Erdos357_erdos_357_variants_monotone_parts_i_R1_H1_R1

open Filter Asymptotics Erdos357

/-- Elementary splitting step. Cut an extremizer after the entries at most n/2.
The prefix contributes at most f (n/2). The partial sums of the suffix, starting
with zero, have distinct forward differences by the interval condition. -/
def H1 : Prop :=
  ∀ n : ℕ, ∃ k : ℕ, ∃ p : Fin (k + 1) → ℤ,
    (let d := fun i : Fin k ↦ p i.succ - p i.castSucc;
       StrictMono d ∧ ∀ i : Fin k, (n : ℤ) < 2 * d i ∧ d i ≤ (n : ℤ)) ∧
    ¬ (∃ i j u v : Fin (k + 1), i < j ∧ u < v ∧ (i, j) ≠ (u, v) ∧
          p j - p i = p v - p u) ∧ f n ≤ f (n / 2) + k

/-- Local collision problem. Only paths with comparable gaps need be studied. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ,
    δ * n < (k : ℝ) → ∀ p : Fin (k + 1) → ℤ,
    (let d := fun i : Fin k ↦ p i.succ - p i.castSucc;
       StrictMono d ∧ ∀ i : Fin k, (n : ℤ) < 2 * d i ∧ d i ≤ (n : ℤ)) →
    (∃ i j u v : Fin (k + 1), i < j ∧ u < v ∧ (i, j) ≠ (u, v) ∧
          p j - p i = p v - p u)

/-- Sum the estimates over dyadic scales, absorbing all small scales in one constant. -/
theorem main : H1 → H2 → OMA.R_Erdos357_erdos_357_variants_monotone_parts_i_R1.H1 := by
  intro split collide
  apply isLittleO_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := collide (ε / 4) (by positivity)
  let C : ℝ := ∑ i ∈ Finset.range (N + 1), (f i : ℝ)
  have bound (n : ℕ) : (f n : ℝ) ≤ C + ε / 2 * n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n ≤ N
      · have small : (f n : ℝ) ≤ C :=
          Finset.single_le_sum (f := fun i : ℕ ↦ (f i : ℝ))
            (fun i _ ↦ by positivity) (Finset.mem_range.mpr (by omega : n < N + 1))
        exact small.trans (le_add_of_nonneg_right (by positivity))
      obtain ⟨k, p, hp, free, hk⟩ := split n
      have localBound : (k : ℝ) ≤ ε / 4 * n :=
        le_of_not_gt fun h ↦ free (hN n (by omega) k h p hp)
      have half : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show 2 * (n / 2) ≤ n by omega)
      have step : (f n : ℝ) ≤ (f (n / 2) : ℝ) + k := by exact_mod_cast hk
      linarith [ih (n / 2) (by omega), mul_le_mul_of_nonneg_left half hε.le]
  obtain ⟨M, hM⟩ := exists_nat_gt (C / (ε / 2))
  filter_upwards [eventually_ge_atTop M] with n hn
  have large := (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp
    (hM.trans_le (Nat.cast_le.mpr hn))
  simp only [Real.norm_natCast]
  linarith [bound n]

end OMA.R_Erdos357_erdos_357_variants_monotone_parts_i_R1_H1_R1
