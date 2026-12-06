import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3_H2_R1

-- Credit: @agentcarlosian

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3_H2_R1_H1_R1

open Filter

/-- Generalized von Neumann lower bound for a 5-AP-free set. -/
def H1 : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (E : Finset (ZMod q)),
    (¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod q) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (q : ℝ)
    let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    2 ≤ α ^ 4 * (q : ℝ) →
    (q : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16 ≤
      ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄)))

/-- Parseval extraction of a frequency for each second derivative. -/
def H2 : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (f : ZMod q → ℝ), (∀ x, |f x| ≤ 1) →
    ∃ ξ : ZMod q → ZMod q → ZMod q,
      ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) ≤
      (q : ℝ) * ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
        ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2

/-- The remaining inverse estimate at the quadratic logarithmic threshold. -/
def H3 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in Filter.atTop, ∀ [Fact q.Prime],
    ∀ E : Finset (ZMod q),
      let α : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      C * (q : ℝ) / Real.log (q : ℝ) ^ 2 < (E.card : ℝ) →
      (∃ ξ : ZMod q → ZMod q → ZMod q,
        (q : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16 ≤
          ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
            ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod q) * d ∈ E

/-- The inverse bound turns the spectrum of a dense progression-free set into a contradiction. -/
theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3_H2_R1.H1 := by
  classical
  rintro hU hSpec ⟨C, hC, hInv⟩
  refine ⟨C, hC, ?_⟩
  have hsmall := (isLittleO_log_rpow_rpow_atTop ((8 : ℕ) : ℝ) (s := 1) zero_lt_one).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hgrowth : ∀ᶠ q : ℕ in atTop, 2 * Real.log (q : ℝ) ^ 8 ≤ C ^ 4 * (q : ℝ) := by
    filter_upwards [hsmall.bound (show 0 < C ^ 4 / 2 by positivity)] with q h
    change ‖Real.log (q : ℝ) ^ ((8 : ℕ) : ℝ)‖ ≤ C ^ 4 / 2 * ‖(q : ℝ) ^ (1 : ℝ)‖ at h
    rw [Real.rpow_natCast, Real.rpow_one, Real.norm_of_nonneg (by positivity : 0 ≤ Real.log (q : ℝ) ^ 8),
      Real.norm_of_nonneg (Nat.cast_nonneg q)] at h
    linarith only [h]
  filter_upwards [hInv, hgrowth, eventually_ge_atTop (3 : ℕ)] with q hInvq hg hq3
  intro hq E hfree
  letI : Fact q.Prime := ⟨hq⟩
  by_contra! hdense
  let α : ℝ := (E.card : ℝ) / (q : ℝ)
  let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
  have hlog : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  have hden : 0 < Real.log (q : ℝ) ^ 2 := sq_pos_of_pos hlog
  have hα : C / Real.log (q : ℝ) ^ 2 ≤ α := by
    apply (le_div_iff₀ hqpos).2
    simpa only [div_mul_eq_mul_div] using hdense.le
  have hthreshold : 2 ≤ α ^ 4 * (q : ℝ) := by
    calc
      2 ≤ (C / Real.log (q : ℝ) ^ 2) ^ 4 * (q : ℝ) := by
        rw [div_pow, ← pow_mul, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < Real.log (q : ℝ) ^ (2 * 4))]
        exact hg
      _ ≤ α ^ 4 * (q : ℝ) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg hC.le hden.le) hα 4) hqpos.le
  have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hqpos.le
  have hα1 : α ≤ 1 := by
    apply (div_le_one hqpos).2
    exact_mod_cast (Finset.card_le_univ E).trans_eq (ZMod.card q)
  have hf (x : ZMod q) : |f x| ≤ 1 := by
    dsimp only [f]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith only [hα0, hα1]
  obtain ⟨ξ, hξ⟩ := hSpec q f hf
  refine hfree (hInvq E hdense ⟨ξ, ?_⟩)
  have hbound := (hU q E hfree hthreshold).trans hξ
  rw [show (q : ℝ) ^ 5 = (q : ℝ) * (q : ℝ) ^ 4 from pow_succ' _ 4, mul_assoc] at hbound
  exact le_of_mul_le_mul_left hbound hqpos

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3_H2_R1_H1_R1
