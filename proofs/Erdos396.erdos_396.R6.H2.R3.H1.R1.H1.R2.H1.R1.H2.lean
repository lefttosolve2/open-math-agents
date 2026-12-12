import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H1_R2_H1_R1

-- Step Erdos396.erdos_396.R6.H2.R3.H1.R1.H1.R2.H1.R1.H2: hypothesis H2 of reduction Erdos396.erdos_396.R6.H2.R3.H1.R1.H1.R2.H1.R1
-- H2 := for 2d <= T at least T/(2Md) positive n < T are d times a cofactor coprime to M.
-- Proof: the numbers d (1 + M j) for j <= (T-d-1)/(dM) are distinct, below T, and 1 + Mj is coprime to M;
-- there are J = (T-d-1)/(dM) + 1 of them and J dM >= T - d >= T/2.

open scoped Classical

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H1_R2_H1_R1.H2 := by
  intro M T d hM hd hT
  set J := (T - d - 1) / (d * M) + 1 with hJ
  have hdM : 0 < d * M := Nat.mul_pos hd hM
  have hcard : J ≤ ((Finset.range T).filter fun n => 0 < n ∧ ∃ m : ℕ, n = d * m ∧ m.Coprime M).card := by
    have : (Finset.range J).card = J := Finset.card_range J
    rw [← this]
    refine Finset.card_le_card_of_injOn (fun j => d * (1 + M * j)) ?_ ?_
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_range] at hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      have hjle : j ≤ (T - d - 1) / (d * M) := by omega
      have h1 : j * (d * M) ≤ T - d - 1 := (Nat.le_div_iff_mul_le hdM).mp hjle
      refine ⟨?_, ?_, 1 + M * j, rfl, ?_⟩
      · have e : d * (1 + M * j) = d + j * (d * M) := by ring
        rw [e]; omega
      · positivity
      · exact (Nat.coprime_add_mul_left_left 1 M j).mpr (Nat.coprime_one_left M)
    · intro a _ b _ hab
      simp only at hab
      have := Nat.eq_of_mul_eq_mul_left hd hab
      have h2 : M * a = M * b := by omega
      exact Nat.eq_of_mul_eq_mul_left hM h2
  have hJd : T - d ≤ J * (d * M) := by
    have := Nat.lt_div_mul_add (a := T - d - 1) hdM
    rw [hJ, add_mul, one_mul]
    omega
  have hnat : T ≤ 2 * (J * (d * M)) := by omega
  have hreal : (T : ℝ) ≤ 2 * ((J : ℝ) * ((d : ℝ) * (M : ℝ))) := by exact_mod_cast hnat
  have hcardR : (J : ℝ) ≤ (((Finset.range T).filter fun n => 0 < n ∧ ∃ m : ℕ, n = d * m ∧ m.Coprime M).card : ℝ) := by
    exact_mod_cast hcard
  have hMd : (0 : ℝ) < 2 * (M : ℝ) * (d : ℝ) := by
    have : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    positivity
  refine le_trans ?_ hcardR
  rw [div_mul_div_comm, mul_one, div_le_iff₀ hMd]
  nlinarith
