import OMAReductions.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2

-- Reduction Erdos359.erdos_359.variants.isGoodFor_1_asymptotic.R2.H2.R1 of step Erdos359.erdos_359.variants.isGoodFor_1_asymptotic.R2.H2
-- Credit: @tylerdegroff

/-! Compare consecutive sums with constant-height rectangles by translating intervals.
The boundary error is at most 24N+1 for every strictly increasing natural sequence. -/

namespace OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2_H2_R1

open Filter Asymptotics Finset

/-- A single-term count. Each i contributes the number of lengths from 2 to
the minimum of i+1, N+1-i and N/A(i). No sums of sequence values occur. -/
def H1 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 →
    (fun N : ℕ => (((range (N+1) ×ˢ range (N+1)).filter fun p =>
      p.1 < p.2 ∧ p.2 - p.1 ≤ p.1 ∧ (p.2 - p.1 + 1) * A p.1 ≤ N).card : ℝ) / (N * Real.log 2)) ~[atTop]
      (fun N => Real.log ((N : ℝ) / ((range (N+1)).filter fun i => A i ≤ N).card))

/-- Divergence of the logarithmic inverse density. -/
def H2 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 →
    Tendsto (fun N : ℕ => Real.log ((N : ℝ) /
      ((range (N+1)).filter fun i => A i ≤ N).card)) atTop atTop

lemma compare (A : ℕ → ℕ) (ha : StrictMono A) (N : ℕ) :
    let R := ((range (N+1) ×ˢ range (N+1)).filter fun p =>
      p.1 < p.2 ∧ p.2 - p.1 ≤ p.1 ∧ (p.2 - p.1 + 1) * A p.1 ≤ N)
    let B := ((range (N+1) ×ˢ range (N+1)).filter fun p =>
      p.1 < p.2 ∧ ∑ t ∈ Icc p.1 p.2, A t ≤ N)
    R.card ≤ B.card ∧ B.card ≤ R.card + 24 * N + 1 := by
  intro R B
  constructor
  · let f : ℕ × ℕ → ℕ × ℕ := fun p => (p.1 - (p.2 - p.1), p.1)
    apply card_le_card_of_injOn f
    · rintro ⟨i,j⟩ h
      simp only [R, B, f, mem_coe, mem_filter, mem_product, mem_range] at h ⊢
      refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
      calc
        _ ≤ ∑ _t ∈ Icc (i - (j-i)) i, A i :=
          sum_le_sum fun t ht => ha.monotone (mem_Icc.mp ht).2
        _ = (j-i+1) * A i := by
          rw [sum_const, smul_eq_mul, Nat.card_Icc, show i + 1 - (i - (j-i)) = j-i+1 by omega]
        _ ≤ N := h.2.2.2
    · rintro ⟨i,j⟩ h ⟨k,l⟩ g e
      simp only [R, mem_coe, mem_filter, mem_product, mem_range, f, Prod.mk.injEq] at h g e ⊢
      omega
  · let S := range (Nat.sqrt (8*N) + 1)
    have sub : B ⊆ R ∪ (S ×ˢ S) := by
      rintro ⟨i,j⟩ h
      simp only [B, mem_filter, mem_product, mem_range] at h
      by_cases short : j-i ≤ i
      · apply mem_union_left
        simp only [R, mem_filter, mem_product, mem_range]
        refine ⟨h.1, h.2.1, short, ?_⟩
        calc
          _ = ∑ _t ∈ Icc i j, A i := by
            rw [sum_const, smul_eq_mul, Nat.card_Icc, show j+1-i = j-i+1 by omega]
          _ ≤ ∑ t ∈ Icc i j, A t := sum_le_sum fun t ht => ha.monotone (mem_Icc.mp ht).1
          _ ≤ N := h.2.2
      · have lo : (j + 1 - j/2) * (j/2) ≤ N := by
          calc
            _ = ∑ _t ∈ Icc (j/2) j, j/2 := by rw [sum_const, smul_eq_mul, Nat.card_Icc]
            _ ≤ ∑ t ∈ Icc (j/2) j, A t :=
              sum_le_sum fun t ht => (mem_Icc.mp ht).1.trans (ha.id_le t)
            _ ≤ ∑ t ∈ Icc i j, A t := by
              apply sum_le_sum_of_subset
              intro t ht
              simp only [mem_Icc] at ht ⊢
              omega
            _ ≤ N := h.2.2
        have js : j ≤ Nat.sqrt (8*N) := by
          apply Nat.le_sqrt.mpr
          by_cases small : j = 1
          · have bound : A j ≤ N := by
              exact (single_le_sum (f := A) (fun _ _ => Nat.zero_le _)
                (mem_Icc.mpr ⟨h.2.1.le, le_rfl⟩)).trans h.2.2
            have := ha.id_le j
            subst j
            omega
          have h1 : j ≤ 4 * (j/2) := by omega
          have h2 : j ≤ 2 * (j + 1 - j/2) := by omega
          nlinarith [Nat.mul_le_mul h1 h2]
        apply mem_union_right
        simp only [S, mem_product, mem_range]
        omega
    have size := Nat.sqrt_le (8*N)
    have bound := Nat.sqrt_le_self (8*N)
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    rw [card_product, show S.card = Nat.sqrt (8*N) + 1 from card_range _]
    nlinarith

theorem main : H1 → H2 → OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2.H2 := by
  intro model density A ha
  let R (N : ℕ) := ((range (N+1) ×ˢ range (N+1)).filter fun p =>
      p.1 < p.2 ∧ p.2 - p.1 ≤ p.1 ∧ (p.2 - p.1 + 1) * A p.1 ≤ N)
  let B (N : ℕ) := ((range (N+1) ×ˢ range (N+1)).filter fun p =>
      p.1 < p.2 ∧ ∑ t ∈ Icc p.1 p.2, A t ≤ N)
  let L (N : ℕ) := Real.log ((N : ℝ) / ((range (N+1)).filter fun i => A i ≤ N).card)
  let E (N : ℕ) := ((B N).card : ℝ) / (N * Real.log 2) - ((R N).card : ℝ) / (N * Real.log 2)
  have err : E =o[atTop] L := by
    apply isLittleO_iff.mpr
    intro ε hε
    have logpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have lim : Tendsto L atTop atTop := density A ha
    filter_upwards [eventually_ge_atTop 1, lim.eventually_ge_atTop (25 / Real.log 2 / ε)]
      with N hn hl
    have pos : (0 : ℝ) < N := by exact_mod_cast hn
    have cmp : (R N).card ≤ (B N).card ∧ (B N).card ≤ (R N).card + 24*N + 1 :=
      compare A ha.2.1 N
    have upper : ((B N).card : ℝ) ≤ (R N).card + 25 * (N : ℝ) := by
      exact_mod_cast (show (B N).card ≤ (R N).card + 25*N by omega)
    have lower : ((R N).card : ℝ) ≤ (B N).card := by exact_mod_cast cmp.1
    unfold E
    rw [← sub_div, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sub_nonneg.mpr lower)
      (by positivity)), Real.norm_eq_abs]
    refine le_trans ?_ ((div_le_iff₀ hε).mp (hl.trans (le_abs_self _)) |>.trans_eq (mul_comm _ _))
    rw [div_le_div_iff₀ (by positivity) logpos]
    nlinarith [mul_le_mul_of_nonneg_right upper logpos.le]
  apply ((model A ha).add_isLittleO err).congr_left
  filter_upwards with N
  change ((R N).card : ℝ) / (N * Real.log 2) + E N = ((B N).card : ℝ) / (N * Real.log 2)
  unfold E
  ring

end OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2_H2_R1
