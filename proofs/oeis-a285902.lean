import OMAStatements.S_oeis_a285902

open OMA.S_oeis_a285902

private theorem divisorPrefix_mono (n : ℕ) {j k : ℕ} (h : j ≤ k) :
    divisorPrefix n j ≤ divisorPrefix n k := by
  apply Finset.card_le_card
  intro i hi
  rcases Finset.mem_filter.1 hi with ⟨hi, hd⟩
  exact Finset.mem_filter.2 ⟨Finset.mem_range.2 ((Finset.mem_range.1 hi).trans_le h), hd⟩

private theorem divisorPrefix_step (n k : ℕ) :
    divisorPrefix n (k + 1) = divisorPrefix n k + if k + 1 ∣ n then 1 else 0 := by
  unfold divisorPrefix
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases hd : k + 1 ∣ n
  · rw [if_pos hd, if_pos hd, Finset.card_insert_of_notMem]
    simp
  · rw [if_neg hd, if_neg hd, add_zero]

private theorem width_odd (n j : ℕ) : width n (2 * j) ≤ width n (2 * j + 1) := by
  unfold width
  rw [show (2 * j) / 2 = j by omega, show (2 * j + 1) / 2 = j by omega]
  exact Nat.sub_le_sub_right (divisorPrefix_mono n (by omega)) _

private theorem width_even_drop (n j : ℕ) :
    width n (2 * j + 1) - width n (2 * j + 2) =
      if j + 1 ∣ n ∧ ¬ (2 * j + 2) ∣ n then 1 else 0 := by
  have hlower := divisorPrefix_step n j
  have hupper := divisorPrefix_step n (2 * j + 1)
  rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega] at hupper
  have h₁ := divisorPrefix_mono n (show j ≤ 2 * j + 1 by omega)
  have h₂ := divisorPrefix_mono n (show j + 1 ≤ 2 * j + 2 by omega)
  unfold width
  rw [show (2 * j + 1) / 2 = j by omega, show (2 * j + 2) / 2 = j + 1 by omega]
  by_cases hd : j + 1 ∣ n <;> by_cases he : 2 * j + 2 ∣ n <;>
    simp [hd, he] at hlower hupper ⊢ <;> omega

private theorem even_partition_iff (n j : ℕ) (hn : triangular (2 * j + 2) ≤ n) :
    (∃ a : ℕ, n = triangular (2 * j + 2) + (2 * j + 2) * a) ↔
      j + 1 ∣ n ∧ ¬ (2 * j + 2) ∣ n := by
  have ht : triangular (2 * j + 2) = (j + 1) * (2 * j + 3) := by
    unfold triangular
    rw [show (2 * j + 2) * (2 * j + 2 + 1) = ((j + 1) * (2 * j + 3)) * 2 by ring]
    simp
  have hd : 0 < j + 1 := by omega
  have hk : 2 * j + 2 = (j + 1) * 2 := by ring
  constructor
  · rintro ⟨a, ha⟩
    have hh : n = (j + 1) * (2 * j + 3 + 2 * a) := by
      rw [ha, ht]
      ring
    refine ⟨⟨_, hh⟩, ?_⟩
    rw [hk, hh, Nat.mul_dvd_mul_iff_left hd]
    omega
  · rintro ⟨⟨q, rfl⟩, hq⟩
    rw [ht] at hn
    rw [hk, Nat.mul_dvd_mul_iff_left hd] at hq
    have hqmin : 2 * j + 3 ≤ q := Nat.le_of_mul_le_mul_left hn hd
    refine ⟨(q - (2 * j + 3)) / 2, ?_⟩
    have heq : q = 2 * j + 3 + 2 * ((q - (2 * j + 3)) / 2) := by omega
    calc
      (j + 1) * q = (j + 1) * (2 * j + 3 + 2 * ((q - (2 * j + 3)) / 2)) :=
        congrArg ((j + 1) * ·) heq
      _ = _ := by rw [ht]; ring

private theorem per_integer (n : ℕ) : consecutivePartitions n = subpartPairs n := by
  classical
  have hc : consecutivePartitions n =
      ∑ k ∈ halfPositions n, if Even k ∧ ∃ a : ℕ, n = triangular k + k * a then 1 else 0 := by
    simpa only [consecutivePartitions, Nat.cast_id] using
      (Finset.sum_boole (R := ℕ) (fun k => Even k ∧ ∃ a : ℕ, n = triangular k + k * a)
        (halfPositions n)).symm
  rw [hc, subpartPairs]
  apply Finset.sum_congr rfl
  intro k hk
  have hkpos : 0 < k := (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).1
  have hkn : triangular k ≤ n := (Finset.mem_filter.1 hk).2
  rw [Nat.card_Ioc]
  rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨j, rfl⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 2 := ⟨t - 1, by omega⟩
    have he : Even (2 * j + 2) := ⟨j + 1, by omega⟩
    rw [show 2 * j + 2 - 1 = 2 * j + 1 by omega, width_even_drop]
    simp only [he, true_and, even_partition_iff n j hkn]
  · have he : ¬ Even (2 * j + 1) := by
      rintro ⟨t, ht⟩
      omega
    rw [show 2 * j + 1 - 1 = 2 * j by omega, Nat.sub_eq_zero_of_le (width_odd n j)]
    simp [he]

theorem OMA.solution : type_of% @OMA.S_oeis_a285902.main := by
  intro N _
  exact Finset.sum_congr rfl fun n _ => per_integer n
