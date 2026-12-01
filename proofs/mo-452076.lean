import OMAStatements.S_mo_452076
open ArithmeticFunction
open OMA.S_mo_452076

lemma sum_multiples (n d : ℕ) (hd : 0 < d) (c : ℚ) :
    (∑ i ∈ Finset.Icc 1 (n / d), c * (1 / (i : ℚ))) =
    ∑ k ∈ (Finset.Icc 1 n).filter (fun k => d ∣ k), (d : ℚ) * c / k := by
  apply Finset.sum_bij' (fun i _ => i * d) (fun k _ => k / d)
  · intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, dvd_mul_left d i⟩
    exact (Nat.le_div_iff_mul_le hd).mp hi2
  · intro k hk
    obtain ⟨hk, hdk⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    apply Finset.mem_Icc.mpr
    exact ⟨Nat.div_pos (Nat.le_of_dvd hk1 hdk) hd, Nat.div_le_div_right hk2⟩
  · intro i hi
    exact Nat.mul_div_cancel i hd
  · intro k hk
    exact Nat.div_mul_cancel (Finset.mem_filter.mp hk).2
  · intro i hi
    have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
    have hiq : (i : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Finset.mem_Icc.mp hi).1)
    push_cast
    field_simp
    <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_452076.main := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hg (k : ℕ) : (Nat.gcd n k).divisors = n.divisors.filter (fun d => d ∣ k) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
    have h := Nat.gcd_ne_zero_left (n := k) hn0
    tauto
  calc
    _ = ∑ d ∈ n.divisors, ∑ k ∈ (Finset.Icc 1 n).filter (fun k => d ∣ k),
        (d : ℚ) * (moebius d : ℚ) / k := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [H, Finset.mul_sum]
      exact sum_multiples n d (Nat.pos_of_mem_divisors hd) _
    _ = ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ n.divisors.filter (fun d => d ∣ k),
        (d : ℚ) * (moebius d : ℚ) / k := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [a, Int.cast_sum, Finset.sum_div, hg]
      apply Finset.sum_congr rfl
      intro d hd
      simp
