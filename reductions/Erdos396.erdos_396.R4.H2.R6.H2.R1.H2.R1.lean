import OMAReductions.R_Erdos396_erdos_396_R4_H2_R6_H2_R1

-- Reduction Erdos396.erdos_396.R4.H2.R6.H2.R1.H2.R1 of step Erdos396.erdos_396.R4.H2.R6.H2.R1.H2
-- Credit: @TheBarLab

/-!
# Large-Prime Squarefree Sieve and First-Cofactor (`r = 0`) Digit Reduction (`Erdos396.R4.H2.R6.H2.R1.H2.R1`)

We reduce `OMA.R_Erdos396_erdos_396_R4_H2_R6_H2_R1.H2` by pruning all shifts `t < T` divisible by `p²`
for any large prime `p > Q` via the unconditional prime-square sieve (`H1`), reducing the existential
cofactor-digit condition to the single first-cofactor (`r = 0`) condition `p ≤ 2 * (((n - i) / p) % p)`
on large-prime squarefree shifts (`H2`).
-/

namespace OMA.R_Erdos396_erdos_396_R4_H2_R6_H2_R1_H2_R1

open scoped BigOperators
open Finset

/-- Large-prime square sieve (`H1`). -/
def H1 : Prop :=
  ∀ k Q M T : ℕ, k + 1 < M → 2 ≤ Q → k < Q →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ Q) →
    ∃ bad : Finset ℕ, bad.card ≤ (k + 1) * (T / Q + Nat.sqrt (M * T)) ∧
      ∀ t < T, ∀ i ≤ k, ∀ p : ℕ, p.Prime → Q < p →
        p ^ 2 ∣ M * (t + 1) - 1 - i → t ∈ bad

/-- Core: positive-density shifts `G₁ ⊆ range T` satisfying the first-cofactor (`r = 0`) digit
condition `p ≤ 2 * (((n - i) / p) % p)` on large-prime squarefree shifts. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∃ B Q T₀ : ℕ,
    2 * k + 2 ≤ B ∧ B ≤ Q ∧
    8 * ((k + 1 : ℕ) : ℝ) < δ * (B : ℝ) ∧
    let M := ∏ q ∈ (Finset.Icc 1 B).filter Nat.Prime, q ^ (k + 1)
    ∀ T : ℕ, T₀ ≤ T →
      ∃ G₁ : Finset ℕ, G₁ ⊆ Finset.range T ∧
        δ * (T : ℝ) ≤ (G₁.card : ℝ) ∧
        ∀ t ∈ G₁, ∀ i ≤ k, ∀ p : ℕ, p.Prime → Q < p →
          p ∣ M * (t + 1) - 1 - i →
          ¬ p ^ 2 ∣ M * (t + 1) - 1 - i →
          p ≤ 2 * (((M * (t + 1) - 1 - i) / p) % p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R6_H2_R1.H2 := by
  intro hsieve hcore k
  obtain ⟨δ, hδ, B, Q, T₀, hB2k, hBQ, hB_lo, hG₁⟩ := hcore k
  let M := ∏ q ∈ (Finset.Icc 1 B).filter Nat.Prime, q ^ (k + 1)
  have hMgt : k + 1 < M := OMA.R_Erdos396_erdos_396_R4_H2_R6_H2_R1.M_gt_k_add_one hB2k
  have hMp : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ Q :=
    fun p hp hd => (OMA.R_Erdos396_erdos_396_R4_H2_R6_H2_R1.prime_le_B_of_dvd_M hp hd).trans hBQ
  let T_thr : ℕ := max T₀ (Nat.ceil (16 * (((k + 1 : ℕ) : ℝ) ^ 2) * (M : ℝ) / δ ^ 2) + 1)
  refine ⟨δ / 2, by positivity, B, Q, T_thr, hB2k, hBQ, by linarith, ?_⟩
  dsimp only
  intro T hT
  have hT_pos : 0 < T := by dsimp only [T_thr] at hT; omega
  have hT_ge_T₀ : T₀ ≤ T := (le_max_left _ _).trans hT
  obtain ⟨G₁, hG₁sub, hG₁card, hG₁prop⟩ := hG₁ T hT_ge_T₀
  obtain ⟨bad, hbad_card, hbad_prop⟩ := hsieve k Q M T hMgt (by omega) (by omega) hMp
  let G₀ : Finset ℕ := G₁ \ bad
  refine ⟨G₀, Finset.sdiff_subset.trans hG₁sub, ?_, ?_⟩
  · have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
    have hT_rpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
    have hdiv_le : ((T / Q : ℕ) : ℝ) ≤ (T : ℝ) / (B : ℝ) := by
      have h1 : ((T / Q : ℕ) : ℝ) ≤ ((T / B : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.div_le_div_left hBQ (by omega))
      have h2 : ((T / B : ℕ) : ℝ) ≤ (T : ℝ) / (B : ℝ) := by
        rw [le_div_iff₀ hB_pos]
        exact_mod_cast Nat.div_mul_le_self T B
      exact h1.trans h2
    have hterm1 : ((k + 1 : ℕ) : ℝ) * ((T / Q : ℕ) : ℝ) < (δ / 4) * (T : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg (α := ℝ) (k + 1))
      have h2 : ((k + 1 : ℕ) : ℝ) * ((T : ℝ) / (B : ℝ)) < (δ / 4) * (T : ℝ) := by
        have hm := mul_lt_mul_of_pos_right hB_lo hT_rpos
        rw [mul_div_assoc', div_lt_iff₀ hB_pos]
        have ha : (8 : ℝ) * (((k + 1 : ℕ) : ℝ) * (T : ℝ)) = 8 * ((k + 1 : ℕ) : ℝ) * (T : ℝ) := by ring
        have hb : (8 : ℝ) * ((δ / 8) * (T : ℝ) * (B : ℝ)) = δ * (B : ℝ) * (T : ℝ) := by ring
        have hc : (δ / 4) * (T : ℝ) * (B : ℝ) = 2 * ((δ / 8) * (T : ℝ) * (B : ℝ)) := by ring
        have hnn : (0 : ℝ) ≤ (δ / 8) * (T : ℝ) * (B : ℝ) := by positivity
        linarith
      exact lt_of_le_of_lt h1 h2
    have hT_lo : 16 * (((k + 1 : ℕ) : ℝ) ^ 2) * (M : ℝ) ≤ δ ^ 2 * (T : ℝ) := by
      have h1 : 16 * (((k + 1 : ℕ) : ℝ) ^ 2) * (M : ℝ) / δ ^ 2 ≤ (T : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp only [T_thr] at hT; omega :
          Nat.ceil (16 * (((k + 1 : ℕ) : ℝ) ^ 2) * (M : ℝ) / δ ^ 2) ≤ T))
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ δ ^ 2)
      rwa [mul_div_cancel₀ _ (by positivity)] at hm
    have hterm2 : ((k + 1 : ℕ) : ℝ) * ((Nat.sqrt (M * T) : ℕ) : ℝ) ≤ (δ / 4) * (T : ℝ) := by
      have hsq_nat : (Nat.sqrt (M * T)) ^ 2 ≤ M * T := by rw [sq]; exact Nat.sqrt_le _
      have hsq_r : ((Nat.sqrt (M * T) : ℕ) : ℝ) ^ 2 ≤ (M : ℝ) * (T : ℝ) := by exact_mod_cast hsq_nat
      have hsq_le : (((k + 1 : ℕ) : ℝ) * ((Nat.sqrt (M * T) : ℕ) : ℝ)) ^ 2 ≤
          ((δ / 4) * (T : ℝ)) ^ 2 := by
        have h1 : (((k + 1 : ℕ) : ℝ) * ((Nat.sqrt (M * T) : ℕ) : ℝ)) ^ 2 =
            (((k + 1 : ℕ) : ℝ) ^ 2) * (((Nat.sqrt (M * T) : ℕ) : ℝ) ^ 2) := by ring
        rw [h1]
        have h2 := mul_le_mul_of_nonneg_left hsq_r (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2)
        have h3 := mul_le_mul_of_nonneg_right hT_lo hT_rpos.le
        nlinarith
      have hnn : (0 : ℝ) ≤ (δ / 4) * (T : ℝ) := by positivity
      nlinarith [Nat.cast_nonneg (α := ℝ) (k + 1), Nat.cast_nonneg (α := ℝ) (Nat.sqrt (M * T)), hnn]
    have hbad_r : (bad.card : ℝ) ≤ (δ / 2) * (T : ℝ) := by
      have h1 : (bad.card : ℝ) ≤ (((k + 1) * (T / Q + Nat.sqrt (M * T)) : ℕ) : ℝ) := by
        exact_mod_cast hbad_card
      have hexp : (((k + 1) * (T / Q + Nat.sqrt (M * T)) : ℕ) : ℝ) =
          ((k + 1 : ℕ) : ℝ) * ((T / Q : ℕ) : ℝ) +
          ((k + 1 : ℕ) : ℝ) * ((Nat.sqrt (M * T) : ℕ) : ℝ) := by push_cast; ring
      linarith
    have hG_nat : G₁.card ≤ G₀.card + bad.card := by
      have hcs := Finset.card_sdiff_add_card_inter G₁ bad
      have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := G₁) (s₂ := bad))
      dsimp only [G₀]
      omega
    have hG_real : (G₁.card : ℝ) ≤ (G₀.card : ℝ) + (bad.card : ℝ) := by exact_mod_cast hG_nat
    linarith
  · intro t ht i hik p hp hQp hdvd
    obtain ⟨htG₁, ht_not_bad⟩ := Finset.mem_sdiff.mp ht
    have ht_lt : t < T := Finset.mem_range.mp (hG₁sub htG₁)
    have hnsq : ¬ p ^ 2 ∣ M * (t + 1) - 1 - i := fun hsq =>
      ht_not_bad (hbad_prop t ht_lt i hik p hp hQp hsq)
    refine ⟨0, ?_⟩
    simpa using hG₁prop t htG₁ i hik p hp hQp hdvd hnsq

end OMA.R_Erdos396_erdos_396_R4_H2_R6_H2_R1_H2_R1
