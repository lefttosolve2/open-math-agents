import OMAReductions.R_Erdos30_erdos_30_R3_H2_R1

-- Reduction Erdos30.erdos_30.R3.H2.R1.H1.R1 of step Erdos30.erdos_30.R3.H2.R1.H1
-- Credit: @Lexovian

/-!
# Splitting the Sidon sumset-coverage upper bound at the Lindström threshold ε = 1/4

The target step `OMA.R_Erdos30_erdos_30_R3_H2_R1.H1` asks whether for every `ε > 0`, eventually every
Sidon set `A ⊆ {0, …, N}` satisfies `|A + A| ≤ N / 2 + N ^ (1 / 2 + ε)`.

Inside `main`, we prove unconditionally the entire regime `1/4 < ε` by shifting `A` into
`Finset.Icc 1 (N + 1)`, applying Lindström's bound `OMA.R_Erdos30_erdos_30_R3.oma_sidon_lindstrom`,
and converting via `OMA.R_Erdos30_erdos_30_R3_H2_R1.sumset_card_real` (`|A + A| = |A|(|A|+1)/2`)
to obtain `|A + A| ≤ N / 2 + 15 * N^(3/4) ≤ N / 2 + N^(1/2 + ε)` for all sufficiently large `N`.

This splits the remaining exponents `0 < ε ≤ 1/4` into two distinct milestones:
- `H1`: The exact `ε = 1/4` sumset-coverage bound `|A + A| ≤ N / 2 + N^(3/4)` for all sufficiently
  large `N` (provable via weighted two-step Erdős–Turán / Balogh–Füredi–Roy bounds with constant < 1).
- `H2`: The strictly sub-Lindström sumset-coverage regime `0 < ε < 1/4`, which is the open core.
-/

namespace OMA.R_Erdos30_erdos_30_R3_H2_R1_H1_R1

open Filter
open scoped Pointwise

/-- Exact `ε = 1/4` sumset-coverage bound: eventually every Sidon set `A ⊆ {0, …, N}` satisfies
`|A + A| ≤ N / 2 + N ^ (3 / 4)`. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ∀ A : Finset ℕ,
    IsSidon (A : Set ℕ) → A ⊆ Finset.range (N + 1) →
      ((A + A).card : ℝ) ≤ (N : ℝ) / 2 + (N : ℝ) ^ ((3 : ℝ) / 4)

/-- Strictly sub-Lindström sumset-coverage bound: for every `0 < ε < 1/4`, eventually every Sidon
set `A ⊆ {0, …, N}` satisfies `|A + A| ≤ N / 2 + N ^ (1 / 2 + ε)`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < (1 : ℝ) / 4 → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ∀ A : Finset ℕ,
    IsSidon (A : Set ℕ) → A ⊆ Finset.range (N + 1) →
      ((A + A).card : ℝ) ≤ (N : ℝ) / 2 + (N : ℝ) ^ ((1 : ℝ) / 2 + ε)

lemma card_le_lindstrom_shifted {N : ℕ} (hN : 1 ≤ N) {A : Finset ℕ}
    (hS : IsSidon (A : Set ℕ)) (hA : A ⊆ Finset.range (N + 1)) :
    (A.card : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) + 4 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
  let A' : Finset ℕ := A.image (· + 1)
  have hA'_sub : A' ⊆ Finset.Icc 1 (N + 1) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    have hlt := Finset.mem_range.mp (hA ha)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hA'_sidon : IsSidon (A' : Set ℕ) := by
    intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hsum
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha₁)
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb₁)
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha₂)
    obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb₂)
    have hnat : x₁ + x₂ = y₁ + y₂ := by omega
    rcases hS x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hnat with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hA'_card : A'.card = A.card := Finset.card_image_of_injective A Nat.succ_injective
  have hlind := OMA.R_Erdos30_erdos_30_R3.oma_sidon_lindstrom (N + 1) A' hA'_sub hA'_sidon
  rw [hA'_card] at hlind
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hq1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hN1 (by norm_num)
  have hsqrt_le : ((N + 1 : ℕ) : ℝ).sqrt ≤ (N : ℝ).sqrt + 1 := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · push_cast
      have hsq : (N : ℝ).sqrt ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
      nlinarith [Real.sqrt_nonneg (N : ℝ)]
  have hN1_le_2N : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    push_cast
    linarith
  have hpow4_le : ((N + 1 : ℕ) : ℝ) ^ (4⁻¹ : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
      calc
        (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hinv : (4⁻¹ : ℝ) = (1 : ℝ) / 4 := by norm_num
    rw [hinv]
    calc
      ((N + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 * (N : ℝ)) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (by positivity) hN1_le_2N (by norm_num)
      _ = (2 : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.mul_rpow (by norm_num) hNpos.le
      _ ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hNpos.le _)
  rw [← Real.sqrt_eq_rpow]
  linarith

lemma sumset_of_gt_quarter {ε : ℝ} (hε : (1 : ℝ) / 4 < ε) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ∀ A : Finset ℕ,
      IsSidon (A : Set ℕ) → A ⊆ Finset.range (N + 1) →
        ((A + A).card : ℝ) ≤ (N : ℝ) / 2 + (N : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  have hη : 0 < ε - (1 : ℝ) / 4 := by linarith
  have hlim : Tendsto (fun N : ℕ => (N : ℝ) ^ (ε - (1 : ℝ) / 4)) atTop atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp (hlim.eventually_ge_atTop (15 : ℝ))
  refine ⟨max L 1, fun N hN A hS hA => ?_⟩
  have hNL : L ≤ N := (le_max_left L 1).trans hN
  have hN1 : 1 ≤ N := (le_max_right L 1).trans hN
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  set q : ℝ := (N : ℝ) ^ ((1 : ℝ) / 4)
  have hq1 : (1 : ℝ) ≤ q := Real.one_le_rpow hN1R (by norm_num)
  have hq2 : q ^ 2 = (N : ℝ) ^ ((1 : ℝ) / 2) := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    norm_num
  have hq3 : q ^ 3 = (N : ℝ) ^ ((3 : ℝ) / 4) := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    norm_num
  have hq4 : q ^ 4 = (N : ℝ) := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    norm_num
  have hk := card_le_lindstrom_shifted hN1 hS hA
  rw [← hq2] at hk
  have hk_nn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hprod : (A.card : ℝ) * ((A.card : ℝ) + 1) ≤ (q ^ 2 + 4 * q) * (q ^ 2 + 5 * q) := by
    have h1 : (A.card : ℝ) + 1 ≤ q ^ 2 + 5 * q := by linarith
    exact mul_le_mul hk h1 (by positivity) (by positivity)
  have hq2_le_q3 : q ^ 2 ≤ q ^ 3 := by nlinarith
  have hpoly : (q ^ 2 + 4 * q) * (q ^ 2 + 5 * q) ≤ (N : ℝ) + 29 * q ^ 3 := by
    have hexp : (q ^ 2 + 4 * q) * (q ^ 2 + 5 * q) = q ^ 4 + 9 * q ^ 3 + 20 * q ^ 2 := by ring
    rw [hexp, hq4]
    linarith
  have hsum := OMA.R_Erdos30_erdos_30_R3_H2_R1.sumset_card_real A hS
  have h15 : (15 : ℝ) ≤ (N : ℝ) ^ (ε - (1 : ℝ) / 4) := hL N hNL
  have hpow_mul : 15 * q ^ 3 ≤ (N : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
    rw [hq3]
    calc
      15 * (N : ℝ) ^ ((3 : ℝ) / 4)
          ≤ (N : ℝ) ^ (ε - (1 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right h15 (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) ^ ((ε - (1 : ℝ) / 4) + (3 : ℝ) / 4) := (Real.rpow_add hNpos _ _).symm
      _ = (N : ℝ) ^ ((1 : ℝ) / 2 + ε) := by ring_nf
  have hq3_nn : 0 ≤ q ^ 3 := by positivity
  linarith

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R3_H2_R1.H1 := by
  intro h1 h2 ε hε
  rcases lt_trichotomy ε ((1 : ℝ) / 4) with hlt | heq | hgt
  · exact h2 ε hε hlt
  · subst heq
    obtain ⟨M, hM⟩ := h1
    refine ⟨M, fun N hN A hS hA => ?_⟩
    rw [show (1 : ℝ) / 2 + (1 : ℝ) / 4 = (3 : ℝ) / 4 by norm_num]
    exact hM N hN A hS hA
  · exact sumset_of_gt_quarter hgt

end OMA.R_Erdos30_erdos_30_R3_H2_R1_H1_R1
