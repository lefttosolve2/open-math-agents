import OMAReductions.R_Erdos935_erdos_935_parts_i_R1_H2_R2

-- Credit: @billylubanski
open Finset UniqueFactorizationMonoid

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos935.erdos_935.parts.iii.R1.H2.R1.H2.R1.H2.lean (via LTS Wiki)
lemma local_powerful (m : ℕ) (hm : 0 < m) :
    Erdos367.B 2 m * (radical m)^2 ≤ m^2 := by
  rw [Nat.radical_eq_prod_primeFactors]
  unfold Erdos367.B
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hm.ne']
  rw [Nat.support_factorization, Finset.prod_filter, ← Finset.prod_pow,
      ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
  have h := (Nat.prime_of_mem_primeFactors hp).pos
  have he : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  rw [← pow_mul]
  split_ifs
  · rw [← pow_add]
    exact Nat.pow_le_pow_right h (by omega)
  · rw [one_mul]
    exact Nat.pow_le_pow_right h (by omega)


lemma pair_powerful (c j : ℕ) (hj : j < c) :
    Erdos367.B 2 (c-j) * radical (c^2-j^2)^2 ≤ (c^2)^2 := by
  have hm : 0 < c-j := by omega
  have hp : 0 < c+j := by omega
  have he : c^2-j^2 = (c-j)*(c+j) := by
    rw [Nat.mul_comm, Nat.sq_sub_sq]
  have hr : radical (c^2-j^2) ≤ radical (c-j)*(c+j) := by
    rw [he]
    exact (Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) (Nat.radical_pos _))
      radical_mul_dvd).trans (Nat.mul_le_mul_left _ (Nat.radical_le_self_iff.mpr hp.ne'))
  calc
    _ ≤ Erdos367.B 2 (c-j) * (radical (c-j)*(c+j))^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _)
    _ = Erdos367.B 2 (c-j) * radical (c-j)^2 * (c+j)^2 := by ring
    _ ≤ (c-j)^2 * (c+j)^2 := Nat.mul_le_mul_right _ (local_powerful _ hm)
    _ = (c^2-j^2)^2 := by rw [he, mul_pow]
    _ ≤ (c^2)^2 := Nat.pow_le_pow_left (Nat.sub_le _ _) _

theorem OMA.solution : OMA.R_Erdos935_erdos_935_parts_i_R1_H2_R2.H1 := by
  intro c k
  induction k with
  | zero =>
    intro hc
    simpa [radical_pow c (by decide : 2 ≠ 0)] using local_powerful c hc
  | succ k ih =>
    intro hc
    have hset : Icc (c-(k+1)) c = insert (c-(k+1)) (Icc (c-k) c) := by
      ext x
      simp only [mem_insert, mem_Icc]
      omega
    have hnot : c-(k+1) ∉ Icc (c-k) c := by simp only [mem_Icc]; omega
    rw [hset, prod_insert hnot, prod_range_succ, mul_pow]
    have h1 := ih (by omega)
    have h2 := pair_powerful c (k+1) hc
    have h3 := Nat.mul_le_mul h1 h2
    rw [pow_succ (c^2) k]
    convert h3 using 1 <;> ring
