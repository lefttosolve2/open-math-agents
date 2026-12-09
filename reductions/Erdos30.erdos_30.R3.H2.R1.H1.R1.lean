import OMAReductions.R_Erdos30_erdos_30_R3_H2_R1

-- Reduction Erdos30.erdos_30.R3.H2.R1.H1.R1 of step Erdos30.erdos_30.R3.H2.R1.H1

/-!
# Unconditional Lindström sumset-coverage closure of `ε > 1/4` and `ε = 1/4` boundary split

The target step `OMA.R_Erdos30_erdos_30_R3_H2_R1.H1` asks that for every `ε > 0`, eventually every
Sidon set `A ⊆ Finset.range (N + 1)` satisfies `|A + A| ≤ N / 2 + N ^ (1 / 2 + ε)`.

Inside this reduction we prove unconditionally:
1. **Triangular sumset cardinality bound** (`two_mul_sumset_card_le`): for every `A : Finset ℕ`,
   `2 * (A + A).card ≤ A.card * (A.card + 1)`.
2. **Shifted Lindström bound on `range (N + 1)`** (`sidon_range_card_le_lindstrom`): shifting
   `A ⊆ range (N + 1)` by `+ 1` into `Icc 1 (N + 1)` preserves `IsSidon` and yields
   `|A| ≤ √(N + 1) + (N + 1)^(1/4) + 1` via `OMA.R_Erdos30_erdos_30_R3.oma_sidon_lindstrom`.
3. **Unconditional closure of the entire regime `1 / 4 < ε`** (`sumset_of_gt_quarter`):
   expanding `|A| * (|A| + 1) / 2` gives `|A + A| ≤ N / 2 + 12 * N ^ (3 / 4)` for `N ≥ 1`, which
   is at most `N / 2 + N ^ (1 / 2 + ε)` eventually for every `1 / 4 < ε`.

This splits `0 < ε ≤ 1 / 4` cleanly at the Lindström/Balogh–Füredi–Roy boundary `ε = 1 / 4`:
- `H1`: Boundary `ε = 1 / 4` (`|A + A| ≤ N / 2 + N ^ (3 / 4)` eventually, known via
  Balogh–Füredi–Roy 2023).
- `H2`: Open sub-Lindström Erdős–Turán sumset-coverage core (`0 < ε < 1 / 4`).
-/

namespace OMA.R_Erdos30_erdos_30_R3_H2_R1_H1_R1

open Filter Finset
open scoped Pointwise

/-- Boundary `ε = 1 / 4` sumset-coverage bound (`|A + A| ≤ N / 2 + N ^ (3 / 4)` eventually,
known via Balogh–Füredi–Roy 2023). -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ∀ A : Finset ℕ,
    IsSidon (A : Set ℕ) → A ⊆ Finset.range (N + 1) →
      ((A + A).card : ℝ) ≤ (N : ℝ) / 2 + (N : ℝ) ^ ((3 : ℝ) / 4)

/-- Open sub-Lindström Erdős–Turán 1/4 sumset-coverage core (`0 < ε < 1 / 4`). -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < (1 : ℝ) / 4 → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ∀ A : Finset ℕ,
    IsSidon (A : Set ℕ) → A ⊆ Finset.range (N + 1) →
      ((A + A).card : ℝ) ≤ (N : ℝ) / 2 + (N : ℝ) ^ ((1 : ℝ) / 2 + ε)

section Proof

private lemma two_mul_sumset_card_le (A : Finset ℕ) :
    2 * (A + A).card ≤ A.card * (A.card + 1) := by
  let P := (A ×ˢ A).filter (fun p => p.1 ≤ p.2)
  have hsub : A + A ⊆ P.image (fun p => p.1 + p.2) := by
    intro s hs
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hs
    by_cases hab : a ≤ b
    · exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, le_of_not_ge hab⟩, add_comm b a⟩
  have hcard1 : (A + A).card ≤ P.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  let Q := (A ×ˢ A).filter (fun p => p.2 ≤ p.1)
  have hQ_eq : Q.card = P.card := by
    have hbij : Q = P.image Prod.swap := by
      ext ⟨a, b⟩
      simp only [Q, P, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
      constructor
      · rintro ⟨⟨ha, hb⟩, hba⟩
        exact ⟨(b, a), ⟨⟨hb, ha⟩, hba⟩, rfl⟩
      · rintro ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hxy⟩, h⟩
        simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨⟨hy, hx⟩, hxy⟩
    rw [hbij, Finset.card_image_of_injective P Prod.swap_injective]
  have hunion : P ∪ Q = A ×ˢ A := by
    ext ⟨a, b⟩
    simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases le_total a b with hab | hba
      · exact Or.inl ⟨h, hab⟩
      · exact Or.inr ⟨h, hba⟩
  have hinter : P ∩ Q = A.image (fun a => (a, a)) := by
    ext ⟨a, b⟩
    simp only [P, Q, Finset.mem_inter, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨ha, _⟩, hab⟩, ⟨_, hba⟩⟩
      have heq : a = b := le_antisymm hab hba
      exact ⟨a, ha, rfl, heq⟩
    · rintro ⟨x, hx, rfl, rfl⟩
      exact ⟨⟨⟨hx, hx⟩, le_rfl⟩, ⟨⟨hx, hx⟩, le_rfl⟩⟩
  have hdiag : (P ∩ Q).card = A.card := by
    rw [hinter, Finset.card_image_of_injective A (fun _ _ h => (Prod.mk.inj h).1)]
  have hpie := Finset.card_union_add_card_inter P Q
  rw [hunion, hQ_eq, hdiag, Finset.card_product] at hpie
  nlinarith

private lemma sidon_range_card_le_lindstrom {N : ℕ} {A : Finset ℕ}
    (hS : IsSidon (A : Set ℕ)) (hA : A ⊆ Finset.range (N + 1)) :
    (A.card : ℝ) ≤ Real.sqrt ((N + 1 : ℕ) : ℝ) + ((N + 1 : ℕ) : ℝ) ^ (4⁻¹ : ℝ) + 1 := by
  let A' : Finset ℕ := A.image (· + 1)
  have hA'_sub : A' ⊆ Finset.Icc 1 (N + 1) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hxlt : x < N + 1 := Finset.mem_range.mp (hA hx)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hA'_sidon : IsSidon (A' : Set ℕ) := by
    intro i₁ hi₁ i₂ hi₂ j₁ hj₁ j₂ hj₂ hsum
    obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hi₁)
    obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hi₂)
    obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hj₁)
    obtain ⟨b₂, hb₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hj₂)
    have hsum' : a₁ + b₁ = a₂ + b₂ := by omega
    rcases hS a₁ (Finset.mem_coe.mpr ha₁) a₂ (Finset.mem_coe.mpr ha₂)
      b₁ (Finset.mem_coe.mpr hb₁) b₂ (Finset.mem_coe.mpr hb₂) hsum' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hcard : A'.card = A.card :=
    Finset.card_image_of_injective A (fun _ _ h => by omega)
  rw [← hcard]
  exact OMA.R_Erdos30_erdos_30_R3.oma_sidon_lindstrom (N + 1) A' hA'_sub hA'_sidon

private lemma sumset_of_gt_quarter {ε : ℝ} (hε : (1 : ℝ) / 4 < ε) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ∀ A : Finset ℕ,
      IsSidon (A : Set ℕ) → A ⊆ Finset.range (N + 1) →
        ((A + A).card : ℝ) ≤ (N : ℝ) / 2 + (N : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  have hpos : 0 < ε - (1 : ℝ) / 4 := by linarith
  have hlim : Tendsto (fun N : ℕ => (N : ℝ) ^ (ε - (1 : ℝ) / 4)) atTop atTop :=
    (tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop (16 : ℝ))
  refine ⟨max M 1, fun N hN A hS hA => ?_⟩
  have hNM : M ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by push_cast; linarith
  have hlind := sidon_range_card_le_lindstrom hS hA
  have hsqrt_le : Real.sqrt ((N + 1 : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) + 1 := by
    have hsq : Real.sqrt ((N + 1 : ℕ) : ℝ) ^ 2 = ((N + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
    have hsqN : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
    have h1 : Real.sqrt ((N + 1 : ℕ) : ℝ) ^ 2 ≤ (Real.sqrt (N : ℝ) + 1) ^ 2 := by
      rw [hsq]; push_cast; nlinarith [Real.sqrt_nonneg (N : ℝ)]
    nlinarith [Real.sqrt_nonneg ((N + 1 : ℕ) : ℝ), Real.sqrt_nonneg (N : ℝ)]
  have hq_le : ((N + 1 : ℕ) : ℝ) ^ (4⁻¹ : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : ((N + 1 : ℕ) : ℝ) ^ (4⁻¹ : ℝ) ≤ (2 * (N : ℝ)) ^ ((1 : ℝ) / 4) := by
      have : (4⁻¹ : ℝ) = (1 : ℝ) / 4 := by norm_num
      rw [this]
      exact Real.rpow_le_rpow (by positivity) hN1_le (by norm_num)
    rw [Real.mul_rpow (by norm_num) hN_pos.le] at h1
    have h2 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
      calc (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    nlinarith [Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 4)]
  set q : ℝ := (N : ℝ) ^ ((1 : ℝ) / 4)
  have hq_ge1 : 1 ≤ q := Real.one_le_rpow hN_ge1 (by norm_num)
  have hq2 : q ^ 2 = Real.sqrt (N : ℝ) := by
    dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le, Real.sqrt_eq_rpow]
    norm_num
  have hq4 : q ^ 4 = (N : ℝ) := by
    have : q ^ 4 = (q ^ 2) ^ 2 := by ring
    rw [this, hq2, Real.sq_sqrt hN_pos.le]
  have hq3 : q ^ 3 = (N : ℝ) ^ ((3 : ℝ) / 4) := by
    dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
    norm_num
  have hA_le : (A.card : ℝ) ≤ q ^ 2 + 2 * q + 2 := by linarith
  have htri : 2 * ((A + A).card : ℝ) ≤ (A.card : ℝ) * ((A.card : ℝ) + 1) := by
    exact_mod_cast two_mul_sumset_card_le A
  have hquad : (A.card : ℝ) * ((A.card : ℝ) + 1) ≤ (q ^ 2 + 2 * q + 2) * (q ^ 2 + 2 * q + 3) := by
    have hAnn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hexpand : (q ^ 2 + 2 * q + 2) * (q ^ 2 + 2 * q + 3) ≤ (N : ℝ) + 32 * q ^ 3 := by
    have h1 : q ≤ q ^ 3 := by nlinarith
    have h2 : q ^ 2 ≤ q ^ 3 := by nlinarith
    have h3 : (1 : ℝ) ≤ q ^ 3 := by nlinarith
    nlinarith [hq4]
  have hpow : 16 * (N : ℝ) ^ ((3 : ℝ) / 4) ≤ (N : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
    calc 16 * (N : ℝ) ^ ((3 : ℝ) / 4)
        ≤ (N : ℝ) ^ (ε - (1 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right (hM N hNM) (Real.rpow_nonneg hN_pos.le _)
      _ = (N : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
          rw [← Real.rpow_add hN_pos]
          congr 1
          ring
  linarith

end Proof

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R3_H2_R1.H1 := by
  intro h1 h2 ε hε
  rcases lt_trichotomy ε ((1 : ℝ) / 4) with hlt | rfl | hgt
  · exact h2 ε hε hlt
  · have h34 : (1 : ℝ) / 2 + (1 : ℝ) / 4 = (3 : ℝ) / 4 := by norm_num
    rw [h34]
    exact h1
  · exact sumset_of_gt_quarter hgt

end OMA.R_Erdos30_erdos_30_R3_H2_R1_H1_R1
