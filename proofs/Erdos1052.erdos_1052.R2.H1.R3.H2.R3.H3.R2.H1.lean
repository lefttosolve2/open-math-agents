import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R2
import Mathlib

lemma h1_aux (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (h4 : 4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card) :
    3 ≤ n.factorization 2 ∧
    ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
        (1 + (p : ℚ)⁻¹)) = 2 ∧
    (16 / 9 : ℚ) ≤
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
        (1 + (p : ℚ)⁻¹)) := by
  classical
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  have hS4 : 4 ≤ S.card := h4
  have hge1 : ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    obtain ⟨hp2, hpmem⟩ := Finset.mem_erase.mp hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    obtain ⟨k, hk⟩ := (hpr.odd_of_ne_two hp2).pow (n := n.factorization p)
    have hdvd : 2 ∣ 1 + p ^ n.factorization p := ⟨k + 1, by omega⟩
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp hdvd
  have ha1 : 1 ≤ n.factorization 2 := by
    by_contra hlt
    rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn (by omega) with rfl | rfl | rfl
    · have := (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp (by omega : 2 ∣ 6); omega
    · have := (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp (by omega : 2 ∣ 60); omega
    · have := (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp (by omega : 2 ∣ 90); omega
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  rw [← Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem] at hsum
  have h2a_fac : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    obtain ⟨k, hk⟩ : ∃ k, n.factorization 2 = k + 1 := ⟨n.factorization 2 - 1, by omega⟩
    rw [hk, pow_succ]; omega
  have hprod_ne : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hf := congrArg (fun x => x.factorization 2) hsum
  rw [Nat.factorization_mul (by positivity) hprod_ne, Finsupp.add_apply, h2a_fac,
    Nat.factorization_prod (fun _ _ => by omega), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by omega) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hf
  have hunion' : n.primeFactors.erase 2 = S ∪ R := by
    ext p; simp [S, R]; tauto
  have hdisj : Disjoint S R := by
    rw [Finset.disjoint_left]
    intro p hpS hpR
    exact (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have hcard_le : S.card + R.card ≤ ∑ p ∈ n.primeFactors.erase 2,
      (1 + p ^ n.factorization p).factorization 2 := by
    rw [hunion', ← Finset.card_union_of_disjoint hdisj]
    calc (S ∪ R).card = ∑ _p ∈ S ∪ R, 1 := by simp
      _ ≤ ∑ p ∈ S ∪ R, (1 + p ^ n.factorization p).factorization 2 :=
        Finset.sum_le_sum fun p hp => hge1 p (hunion' ▸ hp)
  have h3 : 3 ≤ n.factorization 2 := by omega
  have h2notS : 2 ∉ S := by simp [S]
  have h2notR : 2 ∉ R := by simp [R]
  have hunion : n.primeFactors = insert 2 (S ∪ R) := by
    rw [← Finset.insert_erase h2mem]
    congr 1
  have hbal := OMA.R_Erdos1052_erdos_1052_R2_H1_R3.balance_weight hn
  let f : ℕ → ℚ := fun p => 1 + 1 / (p : ℚ) ^ n.factorization p
  have hbal' : ∏ p ∈ n.primeFactors, f p = 2 := by simpa [f] using hbal
  have hf2 : f 2 = (1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹ := by simp [f]
  have hsplit : f 2 * ((∏ q ∈ R, f q) * (∏ p ∈ S, f p)) = 2 := by
    calc f 2 * ((∏ q ∈ R, f q) * (∏ p ∈ S, f p))
        = f 2 * (∏ p ∈ S ∪ R, f p) := by
          rw [Finset.prod_union hdisj]; ring
      _ = ∏ p ∈ insert 2 (S ∪ R), f p := by
          rw [Finset.prod_insert (by simp [h2notS, h2notR])]
      _ = ∏ p ∈ n.primeFactors, f p := by rw [hunion]
      _ = 2 := hbal'
  have hRprod : (∏ q ∈ R, f q) =
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) := by
    refine Finset.prod_congr rfl ?_
    intro q _
    simp [f, one_div]
  have hSprod : (∏ p ∈ S, f p) = (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) := by
    refine Finset.prod_congr rfl ?_
    intro p hp
    have he : n.factorization p = 1 :=
      (Finset.mem_filter.mp (show p ∈ n.primeFactors.filter
        (fun p => p ≠ 2 ∧ n.factorization p = 1) from hp)).2.2
    simp [f, he, one_div]
  have hmain : ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) = 2 := by
    rw [← hRprod, ← hSprod]
    have h := hsplit
    rw [hf2] at h
    calc ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) * (∏ q ∈ R, f q) * (∏ p ∈ S, f p)
        = ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
            ((∏ q ∈ R, f q) * (∏ p ∈ S, f p)) := by ring
      _ = 2 := h
  have hu_pos : (0 : ℚ) < 1 + ((2 : ℚ) ^ n.factorization 2)⁻¹ := by positivity
  have hu_le : 1 + ((2 : ℚ) ^ n.factorization 2)⁻¹ ≤ 9 / 8 := by
    have hp8 : (8 : ℚ) ≤ (2 : ℚ) ^ n.factorization 2 := by
      have h := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) h3
      have h8 : (2 : ℚ) ^ 3 = 8 := by norm_num
      rw [h8] at h
      exact h
    have hinv : ((2 : ℚ) ^ n.factorization 2)⁻¹ ≤ (8 : ℚ)⁻¹ :=
      inv_anti₀ (by norm_num) hp8
    have h8 : ((8 : ℚ))⁻¹ = 1 / 8 := by norm_num
    linarith
  have hPQmul : (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) * (1 + ((2 : ℚ) ^ n.factorization 2)⁻¹) = 2 := by
    linear_combination hmain
  have h169 : (16 / 9 : ℚ) ≤
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) := by
    have h2 : (16 / 9 : ℚ) * (1 + ((2 : ℚ) ^ n.factorization 2)⁻¹) ≤
        ((∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
         (∏ p ∈ S, (1 + (p : ℚ)⁻¹))) * (1 + ((2 : ℚ) ^ n.factorization 2)⁻¹) := by
      nlinarith [hu_le, hPQmul]
    exact le_of_mul_le_mul_right h2 hu_pos
  exact ⟨h3, hmain, h169⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R2.H1 := by
  intro n hn
  dsimp only
  intro h4
  exact h1_aux n hn h4
