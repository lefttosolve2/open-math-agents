import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R3.H2.R3.H3.R3.H4.R1.H2

Uniform rational gap below `2` for bounded-length products `∏ (1 + 1 / q_i) < 2`.
-/

namespace OMA.Proof_Erdos1052_prod_gap

private lemma prod_ge_one (s : Finset ℕ) (q : ℕ → ℕ) (hq : ∀ i ∈ s, 0 < q i) :
    (1 : ℚ) ≤ ∏ i ∈ s, (1 + ((q i : ℚ))⁻¹) := by
  refine Finset.one_le_prod fun i hi => ?_
  have hpos : (0 : ℚ) ≤ ((q i : ℚ))⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  linarith

private lemma exists_gap : ∀ (B : ℕ) (T : ℚ), 0 < T →
    ∃ δ : ℚ, 0 < δ ∧ ∀ (s : Finset ℕ) (q : ℕ → ℕ), s.card ≤ B →
      (∀ i ∈ s, 0 < q i) →
      (∏ i ∈ s, (1 + ((q i : ℚ))⁻¹)) < T →
      (∏ i ∈ s, (1 + ((q i : ℚ))⁻¹)) + δ ≤ T := by
  intro B
  induction B with
  | zero =>
    intro T hT
    by_cases h1 : 1 < T
    · refine ⟨T - 1, by linarith, fun s q hcard _ _ => ?_⟩
      have hs0 : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst hs0
      simp
    · refine ⟨1, by norm_num, fun s q hcard hq hlt => ?_⟩
      have hge := prod_ge_one s q hq
      linarith
  | succ B ih =>
    intro T hT
    by_cases h1 : 1 < T
    · have htend : Filter.Tendsto (fun m : ℕ => (1 + ((m : ℝ))⁻¹) ^ (B + 1)) Filter.atTop (nhds 1) := by
        have hinv : Filter.Tendsto (fun m : ℕ => ((m : ℝ))⁻¹) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        have hadd := hinv.const_add (1 : ℝ)
        simpa using hadd.pow (B + 1)
      have hev : ∀ᶠ m : ℕ in Filter.atTop, (1 + ((m : ℝ))⁻¹) ^ (B + 1) < (T : ℝ) :=
        htend.eventually (gt_mem_nhds (by exact_mod_cast h1))
      rw [Filter.eventually_atTop] at hev
      obtain ⟨M₀, hM₀⟩ := hev
      set M : ℕ := max M₀ 1
      have hM_pos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
      have hM_lt_real : (1 + ((M : ℝ))⁻¹) ^ (B + 1) < (T : ℝ) := hM₀ M (le_max_left _ _)
      have hM_lt : (1 + ((M : ℚ))⁻¹) ^ (B + 1) < T := by
        have hcast : (((1 + ((M : ℚ))⁻¹) ^ (B + 1) : ℚ) : ℝ) < (T : ℝ) := by
          simpa using hM_lt_real
        exact_mod_cast hcast
      let δ_hi : ℚ := T - (1 + ((M : ℚ))⁻¹) ^ (B + 1)
      have hδ_hi_pos : 0 < δ_hi := by dsimp [δ_hi]; linarith
      have hsub_gap : ∀ k ∈ Finset.Icc 1 M, ∃ δ : ℚ, 0 < δ ∧
          ∀ (s : Finset ℕ) (q : ℕ → ℕ), s.card ≤ B → (∀ i ∈ s, 0 < q i) →
            (∏ i ∈ s, (1 + ((q i : ℚ))⁻¹)) < T / (1 + ((k : ℚ))⁻¹) →
            (∏ i ∈ s, (1 + ((q i : ℚ))⁻¹)) + δ ≤ T / (1 + ((k : ℚ))⁻¹) := by
        intro k hk
        have hkpos : (0 : ℚ) < 1 + ((k : ℚ))⁻¹ := by
          have : (0 : ℚ) ≤ ((k : ℚ))⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
          linarith
        exact ih (T / (1 + ((k : ℚ))⁻¹)) (div_pos hT hkpos)
      choose δf hδf_pos hδf_spec using hsub_gap
      have hIcc_ne : (Finset.Icc 1 M).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM_pos⟩⟩
      let δ_lo : ℚ := (Finset.Icc 1 M).inf' hIcc_ne (fun k => if hk : k ∈ Finset.Icc 1 M then δf k hk else 1)
      have hδ_lo_pos : 0 < δ_lo := by
        rw [Finset.lt_inf'_iff]
        intro k hk
        simp only [hk, ↓reduceDIte]
        exact hδf_pos k hk
      refine ⟨min δ_hi δ_lo, lt_min hδ_hi_pos hδ_lo_pos, fun s q hcard hq hlt => ?_⟩
      by_cases hallM : ∀ i ∈ s, M ≤ q i
      · have hprod_le : (∏ i ∈ s, (1 + ((q i : ℚ))⁻¹)) ≤ (1 + ((M : ℚ))⁻¹) ^ (B + 1) := by
          have hstep : (∏ i ∈ s, (1 + ((q i : ℚ))⁻¹)) ≤ ∏ _i ∈ s, (1 + ((M : ℚ))⁻¹) := by
            refine Finset.prod_le_prod (fun i _ => by
              have : (0 : ℚ) ≤ ((q i : ℚ))⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
              linarith) (fun i hi => ?_)
            have hqi : (M : ℚ) ≤ (q i : ℚ) := by exact_mod_cast hallM i hi
            have hMp : (0 : ℚ) < (M : ℚ) := by positivity
            have hinv : ((q i : ℚ))⁻¹ ≤ ((M : ℚ))⁻¹ := (inv_le_inv₀ (lt_of_lt_of_le hMp hqi) hMp).mpr hqi
            linarith
          rw [Finset.prod_const] at hstep
          have hbase : (1 : ℚ) ≤ 1 + ((M : ℚ))⁻¹ := by
            have : (0 : ℚ) ≤ ((M : ℚ))⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
            linarith
          exact hstep.trans (pow_le_pow_right₀ hbase hcard)
        have hmin : min δ_hi δ_lo ≤ δ_hi := min_le_left _ _
        dsimp [δ_hi] at hmin
        linarith
      · push Not at hallM
        obtain ⟨i₀, hi₀, hqi₀_lt⟩ := hallM
        have hqi₀_pos : 0 < q i₀ := hq i₀ hi₀
        have hk_mem : q i₀ ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hqi₀_pos, le_of_lt hqi₀_lt⟩
        have hfactor : (1 : ℚ) ≤ 1 + ((q i₀ : ℚ))⁻¹ := by
          have : (0 : ℚ) ≤ ((q i₀ : ℚ))⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
          linarith
        have hfactor_pos : (0 : ℚ) < 1 + ((q i₀ : ℚ))⁻¹ := by linarith
        have hsplit : (∏ i ∈ s, (1 + ((q i : ℚ))⁻¹)) =
            (1 + ((q i₀ : ℚ))⁻¹) * (∏ i ∈ s.erase i₀, (1 + ((q i : ℚ))⁻¹)) :=
          (Finset.mul_prod_erase s (fun i => 1 + ((q i : ℚ))⁻¹) hi₀).symm
        have herase_lt : (∏ i ∈ s.erase i₀, (1 + ((q i : ℚ))⁻¹)) < T / (1 + ((q i₀ : ℚ))⁻¹) := by
          rw [lt_div_iff₀ hfactor_pos, mul_comm]
          rwa [← hsplit]
        have herase_card : (s.erase i₀).card ≤ B := by
          rw [Finset.card_erase_of_mem hi₀]
          omega
        have herase_spec := hδf_spec (q i₀) hk_mem (s.erase i₀) q herase_card
          (fun i hi => hq i (Finset.mem_of_mem_erase hi)) herase_lt
        have hmin_le : min δ_hi δ_lo ≤ δf (q i₀) hk_mem := by
          calc
            min δ_hi δ_lo ≤ δ_lo := min_le_right _ _
            _ ≤ (if hk : q i₀ ∈ Finset.Icc 1 M then δf (q i₀) hk else 1) :=
                Finset.inf'_le _ hk_mem
            _ = δf (q i₀) hk_mem := by simp [hk_mem]
        have hmul_le : (1 + ((q i₀ : ℚ))⁻¹) * ((∏ i ∈ s.erase i₀, (1 + ((q i : ℚ))⁻¹)) + δf (q i₀) hk_mem) ≤ T := by
          have := mul_le_mul_of_nonneg_left herase_spec hfactor_pos.le
          rwa [mul_div_cancel₀ _ hfactor_pos.ne'] at this
        have hδ_mul : min δ_hi δ_lo ≤ (1 + ((q i₀ : ℚ))⁻¹) * δf (q i₀) hk_mem := by
          have hpos' : 0 ≤ δf (q i₀) hk_mem := (hδf_pos (q i₀) hk_mem).le
          calc
            min δ_hi δ_lo ≤ δf (q i₀) hk_mem := hmin_le
            _ = 1 * δf (q i₀) hk_mem := (one_mul _).symm
            _ ≤ (1 + ((q i₀ : ℚ))⁻¹) * δf (q i₀) hk_mem := mul_le_mul_of_nonneg_right hfactor hpos'
        rw [hsplit]
        linarith
    · refine ⟨1, by norm_num, fun s q _ hq hlt => ?_⟩
      have hge := prod_ge_one s q hq
      linarith

private lemma main_proof : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R1.H2 := by
  intro B
  obtain ⟨δ, hδpos, hgap⟩ := exists_gap B 2 (by norm_num)
  obtain ⟨D, hD⟩ := exists_nat_gt (1 / δ)
  refine ⟨D, fun s q hcard hq hlt => ?_⟩
  have hspec := hgap s q hcard hq hlt
  have h1le : (1 : ℚ) / ((D : ℚ) + 1) ≤ δ := by
    have hD1pos : (0 : ℚ) < (D : ℚ) + 1 := by positivity
    rw [div_le_iff₀ hD1pos]
    have h1 : (1 : ℚ) < (D : ℚ) * δ := (div_lt_iff₀ hδpos).mp hD
    linarith
  linarith

end OMA.Proof_Erdos1052_prod_gap

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R1.H2 :=
  OMA.Proof_Erdos1052_prod_gap.main_proof
