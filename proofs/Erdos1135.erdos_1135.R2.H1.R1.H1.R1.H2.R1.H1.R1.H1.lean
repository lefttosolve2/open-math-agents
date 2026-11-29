import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H1_R1

-- Step Erdos1135.erdos_1135.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1: each subclass r (mod 16384) descends: T^[k] (2^k * x + r) = 3^t * x + T^[k] r.
-- Credit: @tugayabdulla

open Function

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  simp only [OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H1_R1.H1]
  intro n hn hmem
  have hT : ∀ x, (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2 := fun x => rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 3143
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 3143 = 1679 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 3143) = 3866 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 3143 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 5191
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 5191 = 4159 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 5191) = 10720 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 5191 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 6215
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 6215 = 4979 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 6215) = 11540 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 6215 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 7239
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 7239 = 3866 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 7239) = 6053 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 7239 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 11335
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 11335 = 6053 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 11335) = 8240 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 11335 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 13383
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 13383 = 10720 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 13383) = 17281 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 13383 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 13 14407
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] 14407 = 11540 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[13] (2 ^ 13 * 1 + 14407) = 18101 := by decide
    have hA : a = 6561 := by have := ha 1; omega
    refine ⟨13, ?_⟩
    have hn' : n = 2 ^ 13 * (2 * (n / 16384)) + 14407 := by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    omega
  · obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) hT 12 15431
    have hTr : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] 15431 = 8240 := by decide
    have hT1 : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[12] (2 ^ 12 * 1 + 15431) = 10427 := by decide
    have hA : a = 2187 := by have := ha 1; omega
    refine ⟨12, ?_⟩
    have hn' : n = 2 ^ 12 * (4 * (n / 16384)) + 15431 := by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; omega
    rw [hn', ha, hA, hTr, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    omega
