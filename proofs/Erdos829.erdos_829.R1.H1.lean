import OMAReductions.R_Erdos829_erdos_829_R1

-- Credit: @Oceanswave
/-! Cube-root injection for `sumRep Erdos829.cubes n` and `Nat.log 2 n` to `Real.log n` bridge
(`Erdos829.erdos_829.R1.H1`). -/

open AdditiveCombinatorics Asymptotics Filter
open scoped Classical

private lemma sumRep_cubes_eq_card (n : ℕ) :
    sumRep Erdos829.cubes n =
    ((Finset.range (n + 1)).filter fun a => ∃ b : ℕ, a ^ 3 + b ^ 3 = n).card := by
  have h1 : sumRep Erdos829.cubes n =
      ((Finset.range (n + 1)).filter fun x => x ∈ Erdos829.cubes ∧ n - x ∈ Erdos829.cubes).card := by
    rw [Finset.card_filter, sumRep, sumConv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Set.indicatorOne, Set.indicator, mul_ite, mul_one, mul_zero]
    split_ifs <;> tauto
  rw [h1]
  have heq :
      ((Finset.range (n + 1)).filter fun x => x ∈ Erdos829.cubes ∧ n - x ∈ Erdos829.cubes) =
      ((Finset.range (n + 1)).filter fun a => ∃ b : ℕ, a ^ 3 + b ^ 3 = n).image (fun a => a ^ 3) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hx, ha, hb⟩
      obtain ⟨a, rfl⟩ := ha
      obtain ⟨b, hb⟩ := hb
      have ha_le : a ≤ a ^ 3 := Nat.le_self_pow (by omega) a
      exact ⟨a, ⟨by omega, b, by omega⟩, rfl⟩
    · rintro ⟨a, ⟨_, b, hab⟩, rfl⟩
      exact ⟨by omega, ⟨a, rfl⟩, ⟨b, by omega⟩⟩
  rw [heq]
  refine Finset.card_image_of_injective _ ?_
  intro a b hab
  have hmono : StrictMono (fun t : ℕ => t ^ 3) := fun x y hxy => Nat.pow_lt_pow_left hxy (by omega)
  exact hmono.injective hab

theorem OMA.solution : OMA.R_Erdos829_erdos_829_R1.H1 := by
  rintro ⟨C, K, N, hN⟩
  refine ⟨C, ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨(K : ℝ) / (Real.log 2) ^ C, ?_⟩
  rw [eventually_atTop]
  refine ⟨max N 2, fun n hn => ?_⟩
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_nonneg : (0 : ℝ) ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hpow_le : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog_bound : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 n) hpow_le
    rwa [Real.log_pow] at h1
  have hnat_log_le : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).mpr hlog_bound
  have hpowC_le : ((Nat.log 2 n : ℝ) ^ C) ≤ (Real.log (n : ℝ)) ^ C / (Real.log 2) ^ C := by
    rw [← div_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hnat_log_le C
  have hcard_le : (sumRep Erdos829.cubes n : ℝ) ≤ (K : ℝ) * (Nat.log 2 n : ℝ) ^ C := by
    rw [sumRep_cubes_eq_card]
    exact_mod_cast hN n hnN
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hlogn_nonneg C)]
  calc
    (sumRep Erdos829.cubes n : ℝ) ≤ (K : ℝ) * (Nat.log 2 n : ℝ) ^ C := hcard_le
    _ ≤ (K : ℝ) * ((Real.log (n : ℝ)) ^ C / (Real.log 2) ^ C) :=
      mul_le_mul_of_nonneg_left hpowC_le (Nat.cast_nonneg K)
    _ = (K : ℝ) / (Real.log 2) ^ C * (Real.log (n : ℝ)) ^ C := by ring
