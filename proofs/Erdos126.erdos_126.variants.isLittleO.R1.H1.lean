import OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R1

-- Credit: @Oceanswave
/-! Monotonicity and dyadic-scale bridge (`Erdos126.erdos_126.variants.isLittleO.R1.H1`). -/

open Filter Asymptotics
open scoped Classical

theorem OMA.solution : OMA.R_Erdos126_erdos_126_variants_isLittleO_R1.H1 := by
  intro h2 f hf
  have hf_mono : ∀ m n : ℕ, m ≤ n → f m ≤ f n := by
    intro m n hmn
    have hfm_mem := (hf m).1
    have hfn_ge := (hf n).2
    refine hfn_ge ?_
    intro B hBcard
    obtain ⟨A, hAB, hAcard⟩ := Finset.exists_subset_card_eq (s := B) (n := m) (by omega)
    have hfm_le : f m ≤ (∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors.card := hfm_mem A hAcard
    have hsub_off : A.offDiag ⊆ B.offDiag := Finset.offDiag_mono hAB
    have hB_ne : (∏ p ∈ B.offDiag, (p.1 + p.2)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro p hp
      have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      omega
    have hdvd : (∏ p ∈ A.offDiag, (p.1 + p.2)) ∣ (∏ p ∈ B.offDiag, (p.1 + p.2)) :=
      Finset.prod_dvd_prod_of_subset _ _ _ hsub_off
    have hpf_sub : (∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors ⊆
        (∏ p ∈ B.offDiag, (p.1 + p.2)).primeFactors :=
      Nat.primeFactors_mono hdvd hB_ne
    exact hfm_le.trans (Finset.card_le_card hpf_sub)
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨K0, hK0⟩ := eventually_atTop.mp (h2 (ε / 2) (by linarith))
  let K : ℕ := max K0 2
  refine eventually_atTop.mpr ⟨2 ^ K, fun n hn => ?_⟩
  let k : ℕ := Nat.log 2 n
  have hKk : K ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have hkK0 : K0 ≤ k + 1 := by
    have : K0 ≤ K := le_max_left K0 2
    omega
  have hk2 : 2 ≤ k := le_trans (le_max_right K0 2) hKk
  have hn_pos : 0 < n := lt_of_lt_of_le (pow_pos (by decide : 0 < 2) K) hn
  have h2k_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  obtain ⟨A, hAcard, hAbound⟩ := hK0 (k + 1) hkK0
  have hfn_le_A : f n ≤ (∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors.card :=
    (hf_mono n (2 ^ (k + 1)) hn_lt.le).trans ((hf (2 ^ (k + 1))).1 A hAcard)
  have hfn_le_R : (f n : ℝ) ≤ (ε / 2) * (2 ^ (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    have h1 : (f n : ℝ) ≤ ((∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors.card : ℝ) := by
      exact_mod_cast hfn_le_A
    exact h1.trans hAbound
  have hlogn_pos : 0 < Real.log (n : ℝ) := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
      have : 2 ^ 2 ≤ n := le_trans (Nat.pow_le_pow_right (by decide) hk2) h2k_le
      exact_mod_cast (show 2 ≤ n by omega)
    exact Real.log_pos (by linarith)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
      _ = 1 := Real.log_exp 1
  have hlogn_le : Real.log (n : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
    have h1 : Real.log (n : ℝ) ≤ Real.log ((2 ^ (k + 1) : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hn_pos) (by exact_mod_cast hn_lt.le)
    have h2 : Real.log ((2 ^ (k + 1) : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
      push_cast; rw [Real.log_pow]; push_cast; ring
    have hk1_nonneg : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h2k_leR : (2 ^ k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k_le
  have hstep : (ε / 2) * (2 ^ (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ ε * ((n : ℝ) / Real.log (n : ℝ)) := by
    have hpow : (ε / 2) * (2 ^ (k + 1) : ℝ) = ε * (2 ^ k : ℝ) := by rw [pow_succ]; ring
    rw [hpow, div_le_iff₀ hk1_pos]
    have hdiv : ε * (2 ^ k : ℝ) ≤ ε * (n : ℝ) := mul_le_mul_of_nonneg_left h2k_leR hε.le
    have hmul : ε * ((n : ℝ) / Real.log (n : ℝ)) * ((k + 1 : ℕ) : ℝ) =
        ε * (n : ℝ) * (((k + 1 : ℕ) : ℝ) / Real.log (n : ℝ)) := by ring
    rw [hmul]
    have hratio : 1 ≤ ((k + 1 : ℕ) : ℝ) / Real.log (n : ℝ) :=
      (one_le_div hlogn_pos).mpr hlogn_le
    nlinarith [mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) n)]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hlogn_pos.le)]
  exact hfn_le_R.trans hstep
