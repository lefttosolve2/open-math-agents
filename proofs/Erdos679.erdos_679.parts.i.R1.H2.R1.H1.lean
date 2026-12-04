import OMAReductions.R_Erdos679_erdos_679_parts_i_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos679_erdos_679_parts_i_R1_H2_R1.H1 := by
  intro h m hm
  obtain ⟨K,hK,h⟩ := h m hm
  refine ⟨K,hK,?_⟩
  intro N
  obtain ⟨n,hn,h⟩ := h N
  refine ⟨n,hn,?_⟩
  intro k hk hkn
  let B : ℕ := Nat.log 2 k + 1
  let w := (n-k).primeFactors.card
  have hb : 0 < B := by dsimp [B]; omega
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hp : (k : ℝ) < (2 : ℝ)^B := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) k
  have hlogk : Real.log (k : ℝ) ≤ (B : ℝ) := by
    have h := Real.log_le_log (by linarith : (0 : ℝ) < (k : ℝ)) hp.le
    rw [Real.log_pow] at h
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]
    calc
      _ ≤ _ := h
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hlog2 (show (0 : ℝ) ≤ B by positivity)
  have hll : Real.log (Real.log (k : ℝ)) ≤ Real.log (B : ℝ) :=
    Real.log_le_log (Real.log_pos hk1) hlogk
  have hab : (B : ℝ) ^ (m*w) < (k : ℝ) ^ (m+1) := by exact_mod_cast h k hk hkn
  have hh := Real.log_lt_log (by positivity : (0 : ℝ) < (B : ℝ) ^ (m*w)) hab
  rw [Real.log_pow, Real.log_pow] at hh
  have hh' : (m : ℝ) * (w : ℝ) * Real.log (B : ℝ) <
      ((m : ℝ) + 1) * Real.log (k : ℝ) := by exact_mod_cast hh
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hww := mul_le_mul_of_nonneg_left hll (show (0 : ℝ) ≤ (w : ℝ) by positivity)
  have hv : (m : ℝ) * ((w : ℝ) * Real.log (Real.log (k : ℝ))) <
      ((m : ℝ)+1)*Real.log (k : ℝ) :=
    (mul_le_mul_of_nonneg_left hww hm'.le).trans_lt (by simpa only [mul_assoc] using hh')
  change (w : ℝ) * Real.log (Real.log (k : ℝ)) < _
  have heq : (m : ℝ) * ((1 + 1 / (m : ℝ)) * Real.log (k : ℝ)) =
      ((m : ℝ) + 1) * Real.log (k : ℝ) := by field_simp [hm'.ne']
  by_contra! hno
  have hge := mul_le_mul_of_nonneg_left hno hm'.le
  rw [heq] at hge
  exact (not_lt_of_ge hge) hv
