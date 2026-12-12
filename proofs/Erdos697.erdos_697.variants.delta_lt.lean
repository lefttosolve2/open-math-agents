import FormalConjectures.ErdosProblems.«697»

/-!
# Proof of `Erdos697.erdos_697.variants.delta_lt`

For any `m > 0` and `α : ℝ`, `δ m α < (m ^ α + 1) / m`.
-/

namespace OMA.Erdos697DeltaLt

open Filter Set Real
open scoped Topology

private lemma harmonic_le_one_add_log (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / k ≤ 1 + Real.log K := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    -- 1 / (k + 1) ≤ log (k + 1) - log k ↔ 1 / (k + 1) ≤ log ((k + 1) / k)
    -- Equivalently, (k : ℝ) / (k + 1) ≤ Real.exp (- 1 / (k + 1)), or 1 - 1/(k+1) ≤ exp(-1/(k+1))
    have hlog : (1 : ℝ) / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log k := by
      have h1 : 1 - (1 : ℝ) / ((k : ℝ) + 1) ≤ Real.exp (- (1 / ((k : ℝ) + 1))) := by
        linarith [Real.add_one_le_exp (- (1 / ((k : ℝ) + 1)))]
      have h2 : (k : ℝ) / ((k : ℝ) + 1) = 1 - 1 / ((k : ℝ) + 1) := by
        field_simp
        ring
      rw [← h2] at h1
      have hlog1 : Real.log ((k : ℝ) / ((k : ℝ) + 1)) ≤ - (1 / ((k : ℝ) + 1)) := by
        rw [Real.log_le_iff_le_exp (by positivity)]
        exact h1
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog1
      linarith
    push_cast
    linarith

private lemma partialDensity_dvd_le (b d : ℕ) (hb : 0 < b) (hd : 0 < d) :
    (({n : ℕ | d ∣ n}.partialDensity Set.univ b) : ℝ) ≤ 1 / d + 1 / b := by
  simp only [Set.partialDensity, Set.inter_univ]
  have hcard : ({x ∈ Finset.Iio b | d ∣ x}.card : ℝ) ≤ (b : ℝ) / d + 1 := by
    have hsub : {x ∈ Finset.Iio b | d ∣ x} ⊆ (Finset.range (b / d + 1)).image (· * d) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_Iio, Finset.mem_image, Finset.mem_range] at hx ⊢
      obtain ⟨hxlt, k, rfl⟩ := hx
      refine ⟨k, ?_, by ring⟩
      have : d * k < b := hxlt
      have : k < b / d + 1 := by
        rw [Nat.lt_succ_iff]
        exact Nat.le_div_iff_mul_le hd |>.mpr (by linarith)
      exact this
    have hle : {x ∈ Finset.Iio b | d ∣ x}.card ≤ b / d + 1 :=
      (Finset.card_le_card hsub).trans Finset.card_image_le |>.trans (by simp)
    have hdiv : ((b / d : ℕ) : ℝ) ≤ (b : ℝ) / d := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self b d
    have : ({x ∈ Finset.Iio b | d ∣ x}.card : ℝ) ≤ ((b / d + 1 : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at this
    linarith
  have hncard_univ : (Set.univ ∩ Set.Iio b : Set ℕ).ncard = b := by
    rw [Set.univ_inter, ← Finset.coe_Iio b, Set.ncard_coe_finset, Nat.card_Iio]
  have hncard_num : (({n : ℕ | d ∣ n} ∩ Set.Iio b).ncard : ℝ) =
      ({x ∈ Finset.Iio b | d ∣ x}.card : ℝ) := by
    have hset : ({n : ℕ | d ∣ n} ∩ Set.Iio b : Set ℕ) = ↑({x ∈ Finset.Iio b | d ∣ x}) := by
      ext x
      simp [Set.mem_Iio, and_comm]
    rw [hset, Set.ncard_coe_finset]
  rw [hncard_univ, hncard_num]
  have hb_pos : (0 : ℝ) < b := by positivity
  rw [div_le_iff₀ hb_pos]
  calc ({x ∈ Finset.Iio b | d ∣ x}.card : ℝ)
      ≤ (b : ℝ) / d + 1 := hcard
    _ = (1 / (d : ℝ) + 1 / (b : ℝ)) * b := by field_simp

end OMA.Erdos697DeltaLt

open scoped Topology in
theorem OMA.solution : type_of% @Erdos697.erdos_697.variants.delta_lt := by
  intro m α hm
  have hδ : Set.HasDensity {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp (m ^ α)) ∧ d ∣ n} (Erdos697.δ m α) :=
    (Erdos697.density_exists m α).choose_spec
  have hδ_le_one : Erdos697.δ m α ≤ 1 :=
    Set.HasDensity.mono (Set.subset_univ _) hδ Set.HasDensity.univ_nat_hasDensity_one
  by_cases hm1 : m = 1
  · subst hm1
    have h1 : (1 : ℝ) ^ α = 1 := Real.one_rpow α
    linarith
  · have hm2 : 2 ≤ m := by omega
    by_cases hα : α ≤ 0
    · have hexp : Real.exp ((m : ℝ) ^ α) ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ m)) hα
      have hexp3 : Real.exp ((m : ℝ) ^ α) < 3 :=
        lt_of_le_of_lt hexp (lt_trans Real.exp_one_lt_d9 (by norm_num))
      have hempty : {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp (m ^ α)) ∧ d ∣ n} = ∅ := by
        ext n
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨d, hd, hIoo, _⟩
        have hd1 : 1 < d := by exact_mod_cast hIoo.1
        have hd3 : d < 3 := by exact_mod_cast lt_trans hIoo.2 hexp3
        have hd2 : d = 2 := by omega
        subst hd2
        rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < m)] at hd
        by_cases hm2eq : m = 2
        · subst hm2eq; norm_num at hd
        · rw [Nat.mod_eq_of_lt (by omega : 2 < m)] at hd; omega
      rw [hempty] at hδ
      have hδ0 : Erdos697.δ m α = 0 := tendsto_nhds_unique hδ Set.HasDensity.empty
      rw [hδ0]
      positivity
    · push Not at hα
      set K := Nat.floor (Real.exp ((m : ℝ) ^ α)) with hK_def
      have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
      have hma_gt1 : 1 < (m : ℝ) ^ α := Real.one_lt_rpow hm_gt1 hα
      have hexp_gt2 : 2 < Real.exp ((m : ℝ) ^ α) := by
        have := Real.add_one_lt_exp (by linarith : (m : ℝ) ^ α ≠ 0)
        linarith
      have hK2 : 2 ≤ K := Nat.le_floor (le_of_lt hexp_gt2)
      let D : Finset ℕ := (Finset.Ico 2 (K + 1)).filter (fun d => d ≡ 1 [MOD m])
      have hsub : {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp (m ^ α)) ∧ d ∣ n} ⊆
          ⋃ d ∈ D, {n : ℕ | d ∣ n} := by
        intro n ⟨d, hmod, hIoo, hdvd⟩
        simp only [Set.mem_iUnion, D, Finset.mem_filter, Finset.mem_Ico]
        refine ⟨d, ⟨⟨?_, ?_⟩, hmod⟩, hdvd⟩
        · exact_mod_cast hIoo.1
        · exact Nat.lt_succ_of_le (Nat.le_floor (le_of_lt hIoo.2))
      -- Bound partialDensity by sum over D
      have hbound : Erdos697.δ m α ≤ ∑ d ∈ D, (1 : ℝ) / d := by
        have htend : Filter.Tendsto (fun b : ℕ => ∑ d ∈ D, ((1 : ℝ) / d + 1 / b)) Filter.atTop
            (𝓝 (∑ d ∈ D, (1 : ℝ) / d)) := by
          have hsum0 : ∑ d ∈ D, (1 : ℝ) / d = ∑ d ∈ D, ((1 : ℝ) / d + 0) := by simp
          rw [hsum0]
          apply tendsto_finsetSum
          intro d _
          exact tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        apply le_of_tendsto_of_tendsto hδ htend
        filter_upwards [Filter.eventually_gt_atTop 0] with b hb
        have h1 : ({n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp (m ^ α)) ∧ d ∣ n}.partialDensity Set.univ b : ℝ) ≤
            (⋃ d ∈ D, {n : ℕ | d ∣ n}).partialDensity Set.univ b := by
          simp only [Set.partialDensity, Set.inter_univ]
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _ hsub)
        have h2 : ((⋃ d ∈ D, {n : ℕ | d ∣ n}).partialDensity Set.univ b : ℝ) ≤
            ∑ d ∈ D, ({n : ℕ | d ∣ n}.partialDensity Set.univ b : ℝ) := by
          simp only [Set.partialDensity, Set.inter_univ, ← Finset.sum_div]
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          -- ncard of union ≤ sum of ncard
          have hfin : (⋃ d ∈ D, ({n : ℕ | d ∣ n} ∩ Set.Iio b)).ncard ≤
              ∑ d ∈ D, ({n : ℕ | d ∣ n} ∩ Set.Iio b).ncard := by
            induction D using Finset.induction_on with
            | empty => simp
            | @insert a s has ih =>
              rw [Finset.sum_insert has, Finset.set_biUnion_insert]
              calc (({n : ℕ | a ∣ n} ∩ Set.Iio b) ∪ ⋃ d ∈ s, ({n : ℕ | d ∣ n} ∩ Set.Iio b)).ncard
                  ≤ ({n : ℕ | a ∣ n} ∩ Set.Iio b).ncard + (⋃ d ∈ s, ({n : ℕ | d ∣ n} ∩ Set.Iio b)).ncard :=
                    Set.ncard_union_le _ _
                _ ≤ _ := Nat.add_le_add_left ih _
          calc (((⋃ d ∈ D, {n : ℕ | d ∣ n}) ∩ Set.Iio b).ncard : ℝ)
              = ((⋃ d ∈ D, ({n : ℕ | d ∣ n} ∩ Set.Iio b)).ncard : ℝ) := by
                congr 2; ext x; simp; tauto
            _ ≤ (∑ d ∈ D, ({n : ℕ | d ∣ n} ∩ Set.Iio b).ncard : ℝ) := by exact_mod_cast hfin
        have h3 : ∑ d ∈ D, ({n : ℕ | d ∣ n}.partialDensity Set.univ b : ℝ) ≤
            ∑ d ∈ D, ((1 : ℝ) / d + 1 / b) := by
          apply Finset.sum_le_sum
          intro d hd
          have hdpos : 0 < d := by
            simp only [D, Finset.mem_filter, Finset.mem_Ico] at hd
            omega
          exact OMA.Erdos697DeltaLt.partialDensity_dvd_le b d hb hdpos
        exact h1.trans (h2.trans h3)
      -- Now bound ∑ d ∈ D, 1 / d
      have hD_sub : D ⊆ (Finset.Icc 1 K).image (fun k => k * m + 1) := by
        intro d hd
        simp only [D, Finset.mem_filter, Finset.mem_Ico] at hd
        obtain ⟨⟨hd2, hdK⟩, hmod⟩ := hd
        have hdvd : m ∣ d - 1 := Nat.modEq_iff_dvd' (by omega : 1 ≤ d) |>.mp hmod.symm
        have hk_eq : (d - 1) / m * m + 1 = d := by
          have hmul := Nat.div_mul_cancel hdvd
          omega
        refine Finset.mem_image.mpr ⟨(d - 1) / m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hk_eq⟩
        · exact Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hm
        · have : (d - 1) / m ≤ d - 1 := Nat.div_le_self _ _
          omega
      have hsum_le : ∑ d ∈ D, (1 : ℝ) / d ≤ ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k * m + 1) := by
        calc ∑ d ∈ D, (1 : ℝ) / d
            ≤ ∑ d ∈ (Finset.Icc 1 K).image (fun k => k * m + 1), (1 : ℝ) / d :=
              Finset.sum_le_sum_of_subset_of_nonneg hD_sub (fun _ _ _ => by positivity)
          _ = ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k * m + 1) := by
              rw [Finset.sum_image]
              · simp
              · intro x _ y _ hxy; nlinarith
      have hsum_lt : ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k * m + 1) <
          (1 / (m : ℝ)) * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / k := by
        rw [Finset.mul_sum]
        apply Finset.sum_lt_sum
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          have hkpos : (0 : ℝ) < k := by exact_mod_cast hk.1
          have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
          rw [one_div_mul_one_div]
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith
        · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
          have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
          rw [one_div_mul_one_div]
          apply one_div_lt_one_div_of_lt (by positivity)
          norm_num
      have hharm : ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / k ≤ 1 + (m : ℝ) ^ α := by
        have h1 := OMA.Erdos697DeltaLt.harmonic_le_one_add_log K (by omega)
        have h2 : Real.log K ≤ (m : ℝ) ^ α := by
          rw [← Real.log_exp ((m : ℝ) ^ α)]
          apply Real.log_le_log (by exact_mod_cast (by omega : 0 < K))
          exact Nat.floor_le (Real.exp_pos _).le
        linarith
      have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
      calc Erdos697.δ m α
          ≤ ∑ d ∈ D, (1 : ℝ) / d := hbound
        _ ≤ ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k * m + 1) := hsum_le
        _ < (1 / (m : ℝ)) * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / k := hsum_lt
        _ ≤ (1 / (m : ℝ)) * (1 + (m : ℝ) ^ α) :=
            mul_le_mul_of_nonneg_left hharm (by positivity)
        _ = ((m : ℝ) ^ α + 1) / m := by ring
