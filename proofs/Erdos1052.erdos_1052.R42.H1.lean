import OMAReductions.R_Erdos1052_erdos_1052_R42

open Finset OMA.R_Erdos1052_erdos_1052_R42

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R42.H1 := by
  intro n hn
  set U := n.divisors.filter (fun d => Nat.Coprime d (n / d))
  have hcard : U.card = 2 ^ n.primeFactors.card := by
    rw [← card_powerset]
    exact card_nbij' Nat.primeFactors (fun S => ∏ p ∈ S, p ^ n.factorization p)
      (fun d hd => mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn.ne'))
      (fun S hS => ppart_mem_udiv hn.ne' (mem_powerset.mp hS))
      (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
      (fun S hS => primeFactors_ppart (mem_powerset.mp hS))
  have hsum_sq : ∑ d ∈ U, d ^ 2 = ∏ p ∈ n.primeFactors, (1 + p ^ (2 * n.factorization p)) := by
    rw [prod_one_add]
    exact sum_nbij' Nat.primeFactors (fun S => ∏ p ∈ S, p ^ n.factorization p)
      (fun d hd => mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn.ne'))
      (fun S hS => ppart_mem_udiv hn.ne' (mem_powerset.mp hS))
      (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
      (fun S hS => primeFactors_ppart (mem_powerset.mp hS))
      fun d hd => by
        conv_lhs => rw [eq_ppart_of_mem_udiv hd, ← prod_pow]
        exact prod_congr rfl fun p _ => by rw [← pow_mul, mul_comm]
  refine ⟨hcard, hsum_sq, ?_, ?_⟩
  · intro h4 hfac
    have h2m : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hn.ne').mpr (by omega), hn.ne'⟩
    set S := n.primeFactors.erase 2
    set M := max 2 (S.sup id)
    have hsub : S ⊆ Icc 3 M := fun p hp => mem_Icc.mpr
      ⟨by have := (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)).two_le
          have := (mem_erase.mp hp).1; omega,
       le_trans (le_sup (f := id) hp) (le_max_right _ _)⟩
    have htel : ∀ m, 2 ≤ m → 2 * (m + 1) * ∏ k ∈ Icc 3 m, k ^ 2 =
        3 * m * ∏ k ∈ Icc 3 m, (k ^ 2 - 1) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases h1 : m = 1
        · subst h1; simp
        · have hIcc : Icc 3 (m + 1) = insert (m + 1) (Icc 3 m) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          rw [hIcc, prod_insert (by simp), prod_insert (by simp)]
          have hsq : (m + 1) ^ 2 - 1 = m * (m + 2) := by
            zify [show 1 ≤ (m + 1) ^ 2 by nlinarith]; ring
          rw [hsq]
          linear_combination (m + 2) * (m + 1) * ih (by omega)
    have htel_le : 2 * ∏ k ∈ Icc 3 M, k ^ 2 ≤ 3 * ∏ k ∈ Icc 3 M, (k ^ 2 - 1) := by
      have h := htel M (le_max_left _ _)
      refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos M)
      calc (M + 1) * (2 * ∏ k ∈ Icc 3 M, k ^ 2)
          = 3 * M * ∏ k ∈ Icc 3 M, (k ^ 2 - 1) := by rw [← h]; ring
        _ ≤ 3 * (M + 1) * ∏ k ∈ Icc 3 M, (k ^ 2 - 1) := by gcongr; omega
        _ = (M + 1) * (3 * ∏ k ∈ Icc 3 M, (k ^ 2 - 1)) := by ring
    have hS1 : (∏ p ∈ S, (p ^ 2 - 1)) * ∏ p ∈ S, (1 + p ^ (2 * n.factorization p)) ≤
        (∏ p ∈ S, p ^ 2) * ∏ p ∈ S, p ^ (2 * n.factorization p) := by
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_le_prod' fun p hp => ?_
      have hpp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)
      have he1 : 1 ≤ n.factorization p :=
        hpp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase hp))
      have hpe : p ^ 2 ≤ p ^ (2 * n.factorization p) := Nat.pow_le_pow_right hpp.pos (by omega)
      zify [show 1 ≤ p ^ 2 by nlinarith [hpp.two_le]]; nlinarith
    have hS2 : ∏ k ∈ Icc 3 M \ S, (k ^ 2 - 1) ≤ ∏ k ∈ Icc 3 M \ S, k ^ 2 :=
      prod_le_prod' fun _ _ => Nat.sub_le _ _
    have hpos : 0 < (∏ k ∈ Icc 3 M \ S, k ^ 2) * ∏ p ∈ S, (p ^ 2 - 1) :=
      Nat.mul_pos (prod_pos fun k hk => pow_pos (by have := (mem_Icc.mp (mem_sdiff.mp hk).1).1; omega) 2)
        (prod_pos fun p hp => Nat.sub_pos_of_lt (by have := (mem_Icc.mp (hsub hp)).1; nlinarith))
    have hS_le : 2 * ∏ p ∈ S, (1 + p ^ (2 * n.factorization p)) ≤
        3 * ∏ p ∈ S, p ^ (2 * n.factorization p) := by
      refine Nat.le_of_mul_le_mul_left ?_ hpos
      calc ((∏ k ∈ Icc 3 M \ S, k ^ 2) * ∏ p ∈ S, (p ^ 2 - 1)) *
              (2 * ∏ p ∈ S, (1 + p ^ (2 * n.factorization p)))
          = 2 * (∏ k ∈ Icc 3 M \ S, k ^ 2) *
              ((∏ p ∈ S, (p ^ 2 - 1)) * ∏ p ∈ S, (1 + p ^ (2 * n.factorization p))) := by ring
        _ ≤ 2 * (∏ k ∈ Icc 3 M \ S, k ^ 2) *
              ((∏ p ∈ S, p ^ 2) * ∏ p ∈ S, p ^ (2 * n.factorization p)) := by gcongr
        _ = (2 * ∏ k ∈ Icc 3 M, k ^ 2) * ∏ p ∈ S, p ^ (2 * n.factorization p) := by
              rw [← prod_sdiff hsub]; ring
        _ ≤ (3 * ∏ k ∈ Icc 3 M, (k ^ 2 - 1)) * ∏ p ∈ S, p ^ (2 * n.factorization p) := by gcongr
        _ = 3 * (∏ k ∈ Icc 3 M \ S, (k ^ 2 - 1)) * (∏ p ∈ S, (p ^ 2 - 1)) *
              ∏ p ∈ S, p ^ (2 * n.factorization p) := by rw [← prod_sdiff hsub]; ring
        _ ≤ 3 * (∏ k ∈ Icc 3 M \ S, k ^ 2) * (∏ p ∈ S, (p ^ 2 - 1)) *
              ∏ p ∈ S, p ^ (2 * n.factorization p) := by gcongr
        _ = ((∏ k ∈ Icc 3 M \ S, k ^ 2) * ∏ p ∈ S, (p ^ 2 - 1)) *
              (3 * ∏ p ∈ S, p ^ (2 * n.factorization p)) := by ring
    have h2le : 256 * (1 + 2 ^ (2 * n.factorization 2)) ≤ 257 * 2 ^ (2 * n.factorization 2) := by
      have : 256 ≤ 2 ^ (2 * n.factorization 2) :=
        (by decide : 256 = 2 ^ 8) ▸ Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hsq : ∏ p ∈ n.primeFactors, p ^ (2 * n.factorization p) = n ^ 2 := by
      conv_rhs => rw [← hfac, ← prod_pow]
      exact prod_congr rfl fun p _ => by rw [← pow_mul, mul_comm]
    rw [hsum_sq, ← hsq, ← mul_prod_erase _ _ h2m, ← mul_prod_erase _ _ h2m]
    have := Nat.mul_le_mul h2le hS_le
    dsimp only [S] at this
    linarith
  · intro hs
    have h := sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℤ)) (fun d => (d : ℤ))
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
    have h' : (∑ d ∈ U, d) ^ 2 ≤ U.card * ∑ d ∈ U, d ^ 2 := by zify; simpa using h
    rw [hs, hcard] at h'; linarith
