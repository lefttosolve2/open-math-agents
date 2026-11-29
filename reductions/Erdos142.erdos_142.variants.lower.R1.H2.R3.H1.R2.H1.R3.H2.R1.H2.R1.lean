import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R1

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R3.H2.R1.H2.R1 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R3.H2.R1.H2
-- Credit: @drdedge

/-!
# Inductive sparse (k-1)-AP hypergraph alteration for k-AP-free subsets of ZMod p (k >= 4)
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R1_H2_R1

open Real Finset

private lemma log_three_gt_one : (1 : ℝ) < Real.log 3 := by
  have h1 : Real.exp 1 < (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have h2 := Real.log_lt_log (Real.exp_pos 1) h1
  rwa [Real.log_exp] at h2

def H1 : Prop :=
  ∀ k p : ℕ, 3 ≤ k → ∀ [NeZero p], ∀ E : Finset (ZMod p),
    2 * (Finset.univ.filter (fun u : ZMod p × ZMod p =>
      u.2 ≠ 0 ∧ ∀ i : ℕ, i < k → u.1 + (i : ZMod p) * u.2 ∈ E)).card ≤ E.card →
    ∃ B : Finset (ZMod p), B ⊆ E ∧ E.card ≤ 2 * B.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ B

def H2 : Prop :=
  (∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ p : ℕ, p.Prime → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
    (E.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε)) ∧
  (∀ k : ℕ, 5 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ (p : ℕ) [NeZero p], p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      E.card < 2 * (Finset.univ.filter (fun u : ZMod p × ZMod p =>
        u.2 ≠ 0 ∧ ∀ i : ℕ, i < k - 1 → u.1 + (i : ZMod p) * u.2 ∈ E)).card →
      (E.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε))

theorem prove_H1 : H1 := by
  intro k p hk _ E hfew
  let P : Finset (ZMod p × ZMod p) := Finset.univ.filter (fun u : ZMod p × ZMod p =>
    u.2 ≠ 0 ∧ ∀ i : ℕ, i < k → u.1 + (i : ZMod p) * u.2 ∈ E)
  change 2 * P.card ≤ E.card at hfew
  let B : Finset (ZMod p) := E \ P.image Prod.fst
  have hBE : B ⊆ E := Finset.sdiff_subset
  have hcov : E ⊆ B ∪ P.image Prod.fst := by
    intro x hx
    by_cases him : x ∈ P.image Prod.fst
    · exact Finset.mem_union_right _ him
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, him⟩)
  have hEcard : E.card ≤ 2 * B.card := by
    have h1 : E.card ≤ (B ∪ P.image Prod.fst).card := Finset.card_le_card hcov
    have h2 : (B ∪ P.image Prod.fst).card ≤ B.card + (P.image Prod.fst).card :=
      Finset.card_union_le _ _
    have h3 : (P.image Prod.fst).card ≤ P.card := Finset.card_image_le
    omega
  refine ⟨B, hBE, hEcard, ?_⟩
  rintro ⟨a, d, hd, hap⟩
  have hP : (a, d) ∈ P := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, fun i hi => hBE (hap i hi)⟩
  have ha_im : a ∈ P.image Prod.fst := Finset.mem_image.mpr ⟨(a, d), hP, rfl⟩
  have ha_B : a ∈ B := by simpa using hap 0 (by omega)
  exact (Finset.mem_sdiff.mp ha_B).2 ha_im

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R1.H2 := by
  rintro halt ⟨hbase, hdense⟩ k hk
  induction k, hk using Nat.le_induction with
  | base =>
    exact hbase
  | succ k hk ih =>
    obtain ⟨C₁, c₁, ε₁, hC₁, hc₁, hε₁, hbd₁⟩ := ih
    obtain ⟨C₂, c₂, ε₂, hC₂, hc₂, hε₂, hbd₂⟩ := hdense (k + 1) (by omega)
    let ε : ℝ := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    have hε_le₁ : ε ≤ ε₁ := min_le_left _ _
    have hε_le₂ : ε ≤ ε₂ := min_le_right _ _
    let c : ℝ := min c₁ c₂
    have hc : 0 < c := lt_min hc₁ hc₂
    have hc_le₁ : c ≤ c₁ := min_le_left _ _
    have hc_le₂ : c ≤ c₂ := min_le_right _ _
    let C : ℝ := max (max (2 * C₁) C₂) (Real.exp (c * Real.log 2 ^ ε))
    have hCpos : 0 < C := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
    have hC_ge₁ : 2 * C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    have hC_ge₂ : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
    have hC_ge_exp : Real.exp (c * Real.log 2 ^ ε) ≤ C := le_max_right _ _
    refine ⟨C, c, ε, hCpos, hc, hε, ?_⟩
    intro p hp E hEfree
    have : NeZero p := ⟨hp.ne_zero⟩
    by_cases hp3 : 3 ≤ p
    · have hlog1 : 1 ≤ Real.log (p : ℝ) := by
        have h3p : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3p
        linarith [log_three_gt_one]
      have hexp_le₁ : Real.exp (-c₁ * Real.log (p : ℝ) ^ ε₁) ≤
          Real.exp (-c * Real.log (p : ℝ) ^ ε) := by
        have hpows : Real.log (p : ℝ) ^ ε ≤ Real.log (p : ℝ) ^ ε₁ :=
          Real.rpow_le_rpow_of_exponent_le hlog1 hε_le₁
        have h1 : c * Real.log (p : ℝ) ^ ε ≤ c₁ * Real.log (p : ℝ) ^ ε₁ :=
          mul_le_mul hc_le₁ hpows (Real.rpow_nonneg (by linarith) _) hc₁.le
        exact Real.exp_le_exp.mpr (by linarith)
      have hexp_le₂ : Real.exp (-c₂ * Real.log (p : ℝ) ^ ε₂) ≤
          Real.exp (-c * Real.log (p : ℝ) ^ ε) := by
        have hpows : Real.log (p : ℝ) ^ ε ≤ Real.log (p : ℝ) ^ ε₂ :=
          Real.rpow_le_rpow_of_exponent_le hlog1 hε_le₂
        have h1 : c * Real.log (p : ℝ) ^ ε ≤ c₂ * Real.log (p : ℝ) ^ ε₂ :=
          mul_le_mul hc_le₂ hpows (Real.rpow_nonneg (by linarith) _) hc₂.le
        exact Real.exp_le_exp.mpr (by linarith)
      let P := Finset.univ.filter (fun u : ZMod p × ZMod p =>
        u.2 ≠ 0 ∧ ∀ i : ℕ, i < k → u.1 + (i : ZMod p) * u.2 ∈ E)
      by_cases hfew : 2 * P.card ≤ E.card
      · obtain ⟨B, _, hEB, hBfree⟩ := halt k p (by omega) E hfew
        have hBbd := hbd₁ p hp B hBfree
        have hEBR : (E.card : ℝ) ≤ 2 * (B.card : ℝ) := by exact_mod_cast hEB
        calc (E.card : ℝ) ≤ 2 * (B.card : ℝ) := hEBR
          _ ≤ 2 * (C₁ * (p : ℝ) * Real.exp (-c₁ * Real.log (p : ℝ) ^ ε₁)) :=
              mul_le_mul_of_nonneg_left hBbd (by norm_num)
          _ = (2 * C₁) * (p : ℝ) * Real.exp (-c₁ * Real.log (p : ℝ) ^ ε₁) := by ring
          _ ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right hC_ge₁ (Nat.cast_nonneg p))
                hexp_le₁ (Real.exp_pos _).le (by positivity)
      · have hmany : E.card < 2 * (Finset.univ.filter (fun u : ZMod p × ZMod p =>
            u.2 ≠ 0 ∧ ∀ i : ℕ, i < k + 1 - 1 → u.1 + (i : ZMod p) * u.2 ∈ E)).card := by
          have : k + 1 - 1 = k := by omega
          simpa [this] using Nat.lt_of_not_ge hfew
        have hEbd := hbd₂ p hp E hEfree hmany
        calc (E.card : ℝ) ≤ C₂ * (p : ℝ) * Real.exp (-c₂ * Real.log (p : ℝ) ^ ε₂) := hEbd
          _ ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right hC_ge₂ (Nat.cast_nonneg p))
                hexp_le₂ (Real.exp_pos _).le (by positivity)
    · have hp2 : p = 2 := by have := hp.two_le; omega
      subst hp2
      have hEp : (E.card : ℝ) ≤ 2 := by
        exact_mod_cast (E.card_le_univ.trans_eq (ZMod.card 2))
      have hcancel : Real.exp (c * Real.log 2 ^ ε) * Real.exp (-c * Real.log 2 ^ ε) = 1 := by
        rw [← Real.exp_add]
        simp
      have h1le : 1 ≤ C * Real.exp (-c * Real.log ((2 : ℕ) : ℝ) ^ ε) := by
        have h1 : Real.exp (c * Real.log 2 ^ ε) * Real.exp (-c * Real.log ((2 : ℕ) : ℝ) ^ ε) ≤
            C * Real.exp (-c * Real.log ((2 : ℕ) : ℝ) ^ ε) :=
          mul_le_mul_of_nonneg_right hC_ge_exp (Real.exp_pos _).le
        have h2 : Real.exp (c * Real.log 2 ^ ε) * Real.exp (-c * Real.log ((2 : ℕ) : ℝ) ^ ε) = 1 := by
          simpa using hcancel
        linarith
      calc (E.card : ℝ) ≤ 2 := hEp
        _ = 2 * 1 := (mul_one _).symm
        _ ≤ ((2 : ℕ) : ℝ) * (C * Real.exp (-c * Real.log ((2 : ℕ) : ℝ) ^ ε)) := by
            simpa using mul_le_mul_of_nonneg_left h1le (by norm_num : (0 : ℝ) ≤ 2)
        _ = C * ((2 : ℕ) : ℝ) * Real.exp (-c * Real.log ((2 : ℕ) : ℝ) ^ ε) := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R1_H2_R1
