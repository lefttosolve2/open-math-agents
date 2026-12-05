import OMAReductions.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R1

/-!
Bridge step for Erdős 359 (asymptotic variant). We show that the elementary reformulation
(interval-sum characterisation of the sequence plus, for every `M ≥ 1`, the eventual
cleared-denominator bound `|A k * log log k - k log k| * M ≤ k log k`) implies
`A k ~ k log k / log log k`. First `IsGoodFor A 1` is unfolded into the interval-sum
conditions; then, given `c > 0`, we pick `M ≥ 1/c` and divide the bound by `log log k > 0`.
-/

namespace Erdos359BridgeH1

open Filter Asymptotics

lemma one_lt_log {x : ℝ} (hx : 3 ≤ x) : 1 < Real.log x := by
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

end Erdos359BridgeH1

open Filter Asymptotics in
theorem OMA.solution : OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R1.H1 := by
  intro hP A hA
  obtain ⟨h0, hmono, hleast⟩ := hA
  have hcond : ∀ j : ℕ, (∀ a b : ℕ, a ≤ b → b ≤ j → A (j + 1) ≠ ∑ i ∈ Finset.Icc a b, A i) ∧
      ∀ m : ℕ, A j < m → m < A (j + 1) →
        ∃ a b : ℕ, a ≤ b ∧ b ≤ j ∧ m = ∑ i ∈ Finset.Icc a b, A i := by
    intro j
    refine ⟨?_, ?_⟩
    · intro a b _ hbj
      apply (hleast j).1.2 a b
      intro x hx
      simp only [Finset.mem_Icc] at hx
      simp only [Finset.mem_Iic]
      omega
    · intro m hjm hm
      by_contra hne
      push Not at hne
      have hmem : m ∈ {m : ℕ | A j < m ∧ ∀ a b, Finset.Icc a b ⊆ Finset.Iic j →
          m ≠ ∑ i ∈ Finset.Icc a b, A i} := by
        refine ⟨hjm, ?_⟩
        intro a b hsub heq
        by_cases hab : a ≤ b
        · have hb : b ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨hab, le_rfl⟩
          have hbj : b ≤ j := Finset.mem_Iic.mp (hsub hb)
          exact hne a b hab hbj heq
        · have : Finset.Icc a b = ∅ := Finset.Icc_eq_empty (by omega)
          rw [this, Finset.sum_empty] at heq
          omega
      have := (hleast j).2 hmem
      omega
  have key := hP A h0 hmono hcond
  unfold IsEquivalent
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨n, hn⟩ := exists_nat_ge (1 / c)
  obtain ⟨K₀, hK⟩ := key (n + 1) (by omega)
  filter_upwards [eventually_ge_atTop (max K₀ 3)] with k hk
  have hkK : k ≥ K₀ := le_of_max_le_left hk
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_max_le_right hk
  have hL1 : 1 < Real.log (k : ℝ) := Erdos359BridgeH1.one_lt_log hk3
  have hL : 0 < Real.log (k : ℝ) := by linarith
  have hLL : 0 < Real.log (Real.log (k : ℝ)) := Real.log_pos hL1
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hb := hK k hkK
  set L := Real.log (k : ℝ)
  set LL := Real.log L
  set X := (A k : ℝ) * LL - (k : ℝ) * L
  have hM : (1 : ℝ) ≤ c * ((n + 1 : ℕ) : ℝ) := by
    push_cast
    have : 1 / c * c = 1 := by field_simp
    nlinarith
  have hX : |X| ≤ c * ((k : ℝ) * L) := by
    have h1 : |X| ≤ |X| * (c * ((n + 1 : ℕ) : ℝ)) := by
      nlinarith [abs_nonneg X]
    calc |X| ≤ |X| * (c * ((n + 1 : ℕ) : ℝ)) := h1
      _ = c * (|X| * ((n + 1 : ℕ) : ℝ)) := by ring
      _ ≤ c * ((k : ℝ) * L) := mul_le_mul_of_nonneg_left hb hc.le
  have hv : 0 ≤ (k : ℝ) * L / LL := by positivity
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg hv]
  have heq : (A k : ℝ) - (k : ℝ) * L / LL = X / LL := by
    simp only [X]
    field_simp
  rw [heq, abs_div, abs_of_pos hLL]
  calc |X| / LL ≤ c * ((k : ℝ) * L) / LL := div_le_div_of_nonneg_right hX hLL.le
    _ = c * ((k : ℝ) * L / LL) := mul_div_assoc _ _ _
