import OMAReductions.R_Erdos647_erdos_647_variants_lim_R4

-- Proof of Erdos647.erdos_647.variants.lim.R4.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos647.erdos_647.variants.lim.R4.H1`

Proves `σ 0 m ≤ 2 * Nat.sqrt m` for all `m : ℕ`, and derives the exact equivalence for `n ≥ 1`,
`M ≥ 1`: `M ≤ ⨆ m : Fin n, σ 0 m + (m : ℕ) - n ↔ ∃ k, 1 ≤ k ∧ k < n ∧ k < 2 * Nat.sqrt n ∧ k + M ≤ σ 0 (n - k)`.
-/

namespace OMA.P_Erdos647_erdos_647_variants_lim_R4_H1

open ArithmeticFunction.sigma Finset

lemma sigma_zero_le_two_mul_sqrt (m : ℕ) : σ 0 m ≤ 2 * Nat.sqrt m := by
  have hcard : σ 0 m = m.divisors.card := by simp [ArithmeticFunction.sigma_apply]
  rw [hcard]
  by_cases hm0 : m = 0
  · subst hm0; simp
  let S : Finset ℕ := Finset.Icc 1 (Nat.sqrt m)
  have hsub : m.divisors ⊆ S ∪ S.image (fun d => m / d) := by
    intro d hd
    have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    by_cases hle : d ≤ Nat.sqrt m
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hd_pos, hle⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m / d, ?_, Nat.div_div_self hd_dvd hm0⟩)
      have hq_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd_dvd) hd_pos
      have hq_le : m / d ≤ Nat.sqrt m := by
        by_contra hq_gt
        have h1 : Nat.sqrt m + 1 ≤ d := by omega
        have h2 : Nat.sqrt m + 1 ≤ m / d := by omega
        have hmul : (Nat.sqrt m + 1) * (Nat.sqrt m + 1) ≤ d * (m / d) := Nat.mul_le_mul h1 h2
        rw [Nat.mul_div_cancel' hd_dvd] at hmul
        have hlt : m < (Nat.sqrt m + 1) * (Nat.sqrt m + 1) := Nat.lt_succ_sqrt m
        omega
      exact Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩
  calc m.divisors.card
      ≤ (S ∪ S.image (fun d => m / d)).card := Finset.card_le_card hsub
    _ ≤ S.card + (S.image (fun d => m / d)).card := Finset.card_union_le _ _
    _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * Nat.sqrt m := by simp [S, Nat.card_Icc]; omega

end OMA.P_Erdos647_erdos_647_variants_lim_R4_H1

theorem OMA.solution : OMA.R_Erdos647_erdos_647_variants_lim_R4.H1 := by
  intro n M hn1 hM1
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  constructor
  · intro hsup
    have hex : ∃ m : Fin n, M ≤ ArithmeticFunction.sigma 0 m + (m : ℕ) - n := by
      by_contra hno
      push Not at hno
      have hle : ⨆ m : Fin n, ArithmeticFunction.sigma 0 m + (m : ℕ) - n ≤ M - 1 :=
        ciSup_le fun m => by have := hno m; omega
      omega
    obtain ⟨m, hm⟩ := hex
    let k : ℕ := n - (m : ℕ)
    have hk1 : 1 ≤ k := by omega
    have hm_pos : 0 < (m : ℕ) := by
      by_contra hm0
      have h0 : (m : ℕ) = 0 := by omega
      rw [h0] at hm
      simp at hm
      omega
    have hkn : k < n := by omega
    have hnk_eq : n - k = (m : ℕ) := by omega
    have hbd : ArithmeticFunction.sigma 0 (m : ℕ) ≤ 2 * Nat.sqrt (m : ℕ) :=
      OMA.P_Erdos647_erdos_647_variants_lim_R4_H1.sigma_zero_le_two_mul_sqrt (m : ℕ)
    have hsqrt : Nat.sqrt (m : ℕ) ≤ Nat.sqrt n := Nat.sqrt_le_sqrt (by omega)
    refine ⟨k, hk1, hkn, ?_, ?_⟩
    · omega
    · rw [hnk_eq]
      omega
  · rintro ⟨k, hk1, hkn, _, hsig⟩
    let m : Fin n := ⟨n - k, by omega⟩
    have hm_ge : M ≤ ArithmeticFunction.sigma 0 m + (m : ℕ) - n := by
      dsimp only [m]
      omega
    exact hm_ge.trans (le_ciSup (f := fun m : Fin n => ArithmeticFunction.sigma 0 m + (m : ℕ) - n)
      (Set.finite_range _).bddAbove m)
