import OMAReductions.R_Erdos1074_erdos_1074_parts_i_R1

-- Credit: @Oceanswave
/-! 1-Lipschitz count monotonicity and quadratic-subsequence bridge
(`Erdos1074.erdos_1074.parts.i.R1.H1`). -/

open Filter
open scoped Topology Classical

private noncomputable def cnt (N : ℕ) : ℕ :=
  ((Finset.range N).filter (· ∈ Erdos1074.EHSNumbers)).card

private lemma cnt_le_succ (N : ℕ) : cnt N ≤ cnt (N + 1) := by
  unfold cnt
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (Nat.le_succ N)))

private lemma cnt_succ_le (N : ℕ) : cnt (N + 1) ≤ cnt N + 1 := by
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · exact (Finset.card_insert_le _ _).trans (by omega)
  · omega

private lemma cnt_add_bounds (m : ℕ) :
    ∀ d : ℕ, cnt m ≤ cnt (m + d) ∧ cnt (m + d) ≤ cnt m + d
  | 0 => ⟨le_rfl, le_rfl⟩
  | d + 1 => by
    have ih := cnt_add_bounds m d
    have h1 := cnt_le_succ (m + d)
    have h2 := cnt_succ_le (m + d)
    have heq : m + (d + 1) = (m + d) + 1 := by omega
    rw [heq]
    exact ⟨ih.1.trans h1, by omega⟩

private lemma cnt_mono_lip {m n : ℕ} (hmn : m ≤ n) :
    cnt m ≤ cnt n ∧ cnt n ≤ cnt m + (n - m) := by
  have h := cnt_add_bounds m (n - m)
  rwa [Nat.add_sub_of_le hmn] at h

private lemma partialDensity_eq_cnt_div (N : ℕ) :
    Erdos1074.EHSNumbers.partialDensity Set.univ N = (cnt N : ℝ) / (N : ℝ) := by
  unfold Set.partialDensity cnt
  have h1 : ((Erdos1074.EHSNumbers ∩ Set.univ) ∩ Set.Iio N).ncard =
      ((Finset.range N).filter (· ∈ Erdos1074.EHSNumbers)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [Set.mem_Iio, Finset.mem_range]
    tauto
  have h2 : (Set.univ ∩ Set.Iio N).ncard = N := by
    rw [Set.univ_inter]
    have : Set.Iio N = ((Finset.range N : Finset ℕ) : Set ℕ) := by
      ext x
      simp [Set.mem_Iio]
    rw [this, Set.ncard_coe_finset, Finset.card_range]
  rw [h1, h2]

theorem OMA.solution : OMA.R_Erdos1074_erdos_1074_parts_i_R1.H1 := by
  rintro ⟨c, hc⟩
  refine ⟨c, ?_⟩
  unfold Set.HasDensity
  simp_rw [partialDensity_eq_cnt_div]
  let k : ℕ → ℕ := Nat.sqrt
  have hk_top : Tendsto k atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    exact ⟨M ^ 2, fun n hn => Nat.le_sqrt.mpr (by simpa [sq] using hn)⟩
  have hc_comp : Tendsto (fun n : ℕ => (cnt (k n ^ 2) : ℝ) / ((k n ^ 2 : ℕ) : ℝ))
      atTop (𝓝 c) := hc.comp hk_top
  have hinv_zero : Tendsto (fun n : ℕ => (2 : ℝ) / (k n : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp hk_top
  have hratio_one : Tendsto (fun n : ℕ => (1 : ℝ) / (1 + (2 : ℝ) / (k n : ℝ))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) + (2 : ℝ) / (k n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hinv_zero
    have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / (1 + (2 : ℝ) / (k n : ℝ))) atTop (𝓝 (1 / (1 + 0))) :=
      tendsto_const_nhds.div h1 (by norm_num)
    simpa using h2
  have hlo : Tendsto
      (fun n : ℕ => ((cnt (k n ^ 2) : ℝ) / ((k n ^ 2 : ℕ) : ℝ)) * ((1 : ℝ) / (1 + (2 : ℝ) / (k n : ℝ))))
      atTop (𝓝 c) := by
    simpa using hc_comp.mul hratio_one
  have hhi : Tendsto
      (fun n : ℕ => (cnt (k n ^ 2) : ℝ) / ((k n ^ 2 : ℕ) : ℝ) + (2 : ℝ) / (k n : ℝ))
      atTop (𝓝 c) := by
    simpa using hc_comp.add hinv_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hk_pos : 1 ≤ k n := Nat.le_sqrt.mpr (by omega)
    have hk_rpos : (0 : ℝ) < (k n : ℝ) := by exact_mod_cast hk_pos
    have hksq_le : k n ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
    have hn_lt : n < (k n + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n
    have hn_le : n ≤ k n ^ 2 + 2 * k n := by nlinarith
    have hf_le : (cnt (k n ^ 2) : ℝ) ≤ (cnt n : ℝ) := by
      exact_mod_cast (cnt_mono_lip hksq_le).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn_le_r : (n : ℝ) ≤ (k n : ℝ) ^ 2 + 2 * (k n : ℝ) := by exact_mod_cast hn_le
    have hdenom_eq : ((k n ^ 2 : ℕ) : ℝ) * (1 + (2 : ℝ) / (k n : ℝ)) =
        (k n : ℝ) ^ 2 + 2 * (k n : ℝ) := by
      push_cast
      field_simp
    calc
      ((cnt (k n ^ 2) : ℝ) / ((k n ^ 2 : ℕ) : ℝ)) * ((1 : ℝ) / (1 + (2 : ℝ) / (k n : ℝ)))
        = (cnt (k n ^ 2) : ℝ) / (((k n ^ 2 : ℕ) : ℝ) * (1 + (2 : ℝ) / (k n : ℝ))) := by
            rw [div_mul_div_comm, mul_one]
      _ = (cnt (k n ^ 2) : ℝ) / ((k n : ℝ) ^ 2 + 2 * (k n : ℝ)) := by rw [hdenom_eq]
      _ ≤ (cnt (k n ^ 2) : ℝ) / (n : ℝ) := by gcongr
      _ ≤ (cnt n : ℝ) / (n : ℝ) := by gcongr
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hk_pos : 1 ≤ k n := Nat.le_sqrt.mpr (by omega)
    have hk_rpos : (0 : ℝ) < (k n : ℝ) := by exact_mod_cast hk_pos
    have hksq_le : k n ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
    have hn_lt : n < (k n + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n
    have hn_le : n ≤ k n ^ 2 + 2 * k n := by nlinarith
    have hdiff_le : n - k n ^ 2 ≤ 2 * k n := by omega
    have hf_lip : cnt n ≤ cnt (k n ^ 2) + 2 * k n :=
      (cnt_mono_lip hksq_le).2.trans (Nat.add_le_add_left hdiff_le _)
    have hf_lip_r : (cnt n : ℝ) ≤ (cnt (k n ^ 2) : ℝ) + 2 * (k n : ℝ) := by exact_mod_cast hf_lip
    have hksq_rpos : (0 : ℝ) < ((k n ^ 2 : ℕ) : ℝ) := by exact_mod_cast (by positivity : 0 < k n ^ 2)
    have hksq_le_r : ((k n ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hksq_le
    calc
      (cnt n : ℝ) / (n : ℝ)
        ≤ (cnt n : ℝ) / ((k n ^ 2 : ℕ) : ℝ) := by gcongr
      _ ≤ ((cnt (k n ^ 2) : ℝ) + 2 * (k n : ℝ)) / ((k n ^ 2 : ℕ) : ℝ) := by gcongr
      _ = (cnt (k n ^ 2) : ℝ) / ((k n ^ 2 : ℕ) : ℝ) + (2 : ℝ) / (k n : ℝ) := by
          push_cast
          field_simp
