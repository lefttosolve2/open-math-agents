import OMAStatements.S_mo_97644

open OMA.S_mo_97644

namespace OMA.S_mo_97644.Aux

lemma Ioo_eq (n : ℕ) : Finset.Ioo 0 n = Finset.Ico 1 n := by
  ext m; simp only [Finset.mem_Ioo, Finset.mem_Ico]; omega

lemma inner0 (s n : ℕ) (hs : 2 ≤ s) :
    (∑ n₂ ∈ Finset.Ioo 0 n, (1 : ℂ) / ((n : ℂ) ^ s * (n₂ : ℂ) ^ (0 : ℤ))) =
      1 / (n : ℂ) ^ (s - 1) - 1 / (n : ℂ) ^ s := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
    simp
  · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [Ioo_eq]
    simp only [zpow_zero, mul_one, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    obtain ⟨u, rfl⟩ : ∃ u, n = u + 1 := ⟨n - 1, by omega⟩
    push_cast
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at *
    field_simp
    ring

lemma inner1 (n : ℕ) :
    (∑ n₂ ∈ Finset.Ioo 0 n, (1 : ℂ) / ((n : ℂ) ^ (5 : ℤ) * (n₂ : ℂ) ^ (-1 : ℤ))) =
      (1 / 2) * (1 / (n : ℂ) ^ 3 - 1 / (n : ℂ) ^ 4) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have h : ∑ m ∈ Finset.Ioo 0 n, (m : ℂ) = (n : ℂ) * ((n : ℂ) - 1) / 2 := by
      have h2 := Finset.sum_range_id_mul_two n
      have h3 : ∑ m ∈ Finset.Ioo 0 n, (m : ℂ) = ∑ m ∈ Finset.range n, (m : ℂ) := by
        rw [Ioo_eq, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn]
        simp
      rw [h3]
      have h4 : ((∑ m ∈ Finset.range n, m : ℕ) : ℂ) * 2 = ((n * (n - 1) : ℕ) : ℂ) := by
        exact_mod_cast h2
      push_cast at h4
      obtain ⟨u, rfl⟩ : ∃ u, n = u + 1 := ⟨n - 1, by omega⟩
      push_cast at h4 ⊢
      linear_combination (1/2) * h4
    have : ∀ m ∈ Finset.Ioo 0 n, (1 : ℂ) / ((n : ℂ) ^ (5 : ℤ) * (m : ℂ) ^ (-1 : ℤ)) =
        (1 / (n : ℂ) ^ 5) * m := by
      intro m _
      simp [zpow_neg, div_eq_mul_inv]
      ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, h]
    field_simp

end OMA.S_mo_97644.Aux

open OMA.S_mo_97644.Aux

theorem OMA.solution : type_of% @OMA.S_mo_97644.main := by
  have hsum : ∀ k : ℕ, 2 ≤ k → Summable (fun n : ℕ => 1 / (n : ℂ) ^ k) := by
    intro k hk
    have hk' : (1 : ℝ) < k := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have := (Complex.summable_one_div_nat_cpow (p := (k : ℂ))).2 (by simpa using hk')
    simpa [Complex.cpow_natCast] using this
  refine ⟨?_, ?_⟩
  · intro s hs
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    simp_rw [inner0 (t + 1) _ (by omega)]
    simp only [Nat.add_sub_cancel]
    rw [Summable.tsum_sub (hsum t (by omega)) (hsum (t + 1) (by omega))]
    have e : ((t + 1 : ℕ) : ℂ) - 1 = (t : ℂ) := by push_cast; ring
    rw [e, zeta_nat_eq_tsum_of_gt_one (by omega : 1 < t),
      zeta_nat_eq_tsum_of_gt_one (by omega : 1 < t + 1)]
  · simp_rw [inner1]
    exact ((hsum 3 (by norm_num)).sub (hsum 4 (by norm_num))).mul_left _
