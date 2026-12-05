import OMAReductions.R_Erdos377_erdos_377_R1

-- Step Erdos377.erdos_377.R1.H1: hypothesis H1 of reduction Erdos377.erdos_377.R1
-- Credit: @xor2k

theorem OMA.solution : OMA.R_Erdos377_erdos_377_R1.H1 := by
  rintro ⟨K, hK⟩
  refine ⟨max (K : ℝ) 1, by positivity, fun n => ?_⟩
  set S := (Finset.Icc 2 n).filter (fun p => p.Prime ∧ ¬ p ∣ n.centralBinom)
  set P := ∏ p ∈ S, p
  have hP_pos : 0 < P := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.1.pos
  have hP_posR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_pos
  have hsum_eq : Erdos377.sumInvPrimesNotDvdCentralBinom n = ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
    unfold Erdos377.sumInvPrimesNotDvdCentralBinom
    rw [← Finset.sum_filter_not_add_sum_filter ((Finset.Icc 1 n).filter Nat.Prime)
      (fun p => p ∣ n.centralBinom)]
    have hzero : ∑ p ∈ ((Finset.Icc 1 n).filter Nat.Prime).filter (fun p => p ∣ n.centralBinom),
        (if p ∣ n.centralBinom then (0 : ℝ) else (1 : ℝ) / (p : ℝ)) = 0 :=
      Finset.sum_eq_zero fun p hp => if_pos (Finset.mem_filter.mp hp).2
    rw [hzero, add_zero]
    have hset : ((Finset.Icc 1 n).filter Nat.Prime).filter (fun p => ¬ p ∣ n.centralBinom) = S := by
      ext p
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨_, hpn⟩, hp⟩, hndvd⟩
        exact ⟨⟨hp.two_le, hpn⟩, hp, hndvd⟩
      · rintro ⟨⟨hp2, hpn⟩, hp, hndvd⟩
        exact ⟨⟨⟨by omega, hpn⟩, hp⟩, hndvd⟩
    rw [hset]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [if_neg (Finset.mem_filter.mp hp).2.2]
  have hmul_sum : (P : ℝ) * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) = ((∑ p ∈ S, (P / p) : ℕ) : ℝ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1.pos
    have hdvd : p ∣ P := Finset.dvd_prod_of_mem _ hp
    rw [mul_one_div, div_eq_iff hp_pos.ne']
    exact_mod_cast (Nat.div_mul_cancel hdvd).symm
  have hKn : ((∑ p ∈ S, (P / p) : ℕ) : ℝ) ≤ (K : ℝ) * (P : ℝ) := by exact_mod_cast hK n
  rw [hsum_eq]
  have hleK : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ (K : ℝ) := by
    have hmul_le : (P : ℝ) * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ (P : ℝ) * (K : ℝ) := by
      rw [hmul_sum]
      linarith
    exact le_of_mul_le_mul_left hmul_le hP_posR
  exact hleK.trans (le_max_left _ _)
