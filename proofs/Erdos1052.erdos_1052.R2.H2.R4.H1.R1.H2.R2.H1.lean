import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H2_R2

-- Step Erdos1052.erdos_1052.R2.H2.R4.H1.R1.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R4.H1.R1.H2.R2
-- Credit: @josusanmartin
-- Strong induction shows T n = n times the product of (1 + p) ^ e over the odd part of T n: the property is multiplicative, holds at 2, and passes from p + 1 = 2 ((p + 1) / 2) to an odd prime p via T p = p T (1 + p).

lemma oma_G_mul (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∏ p ∈ (a * b).primeFactors, (1 + p) ^ ((a * b).factorization p) =
      (∏ p ∈ a.primeFactors, (1 + p) ^ (a.factorization p)) *
        ∏ p ∈ b.primeFactors, (1 + p) ^ (b.factorization p) := by
  show (a * b).factorization.prod (fun p e => (1 + p) ^ e) =
    a.factorization.prod (fun p e => (1 + p) ^ e) * b.factorization.prod (fun p e => (1 + p) ^ e)
  rw [Nat.factorization_mul ha hb, Finsupp.prod_add_index']
  all_goals first
    | (intro p e1 e2; exact pow_add _ _ _)
    | (intro p _; exact pow_zero _)
    | (intro p; exact pow_zero _)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H2_R2.H1 := by
  intro T hT2 hTp
  have hmul : ∀ a b : ℕ, 0 < a → 0 < b →
      (0 < T a ∧ a * (∏ p ∈ (ordCompl[2] (T a)).primeFactors, (1 + p) ^ ((ordCompl[2] (T a)).factorization p)) = T a) →
      (0 < T b ∧ b * (∏ p ∈ (ordCompl[2] (T b)).primeFactors, (1 + p) ^ ((ordCompl[2] (T b)).factorization p)) = T b) →
      (0 < T (a * b) ∧ (a * b) * (∏ p ∈ (ordCompl[2] (T (a * b))).primeFactors, (1 + p) ^ ((ordCompl[2] (T (a * b))).factorization p)) = T (a * b)) := by
    intro a b _ _ ⟨h1, h2⟩ ⟨h3, h4⟩
    rw [map_mul]
    refine ⟨Nat.mul_pos h1 h3, ?_⟩
    rw [Nat.ordCompl_mul, oma_G_mul _ _ (Nat.ordCompl_pos 2 h1.ne').ne' (Nat.ordCompl_pos 2 h3.ne').ne']
    have h5 := congrArg₂ (· * ·) h2 h4
    try simp only at h5
    rw [← h5]
    ring
  have key : ∀ n : ℕ, 0 < n → (0 < T n ∧ n * (∏ p ∈ (ordCompl[2] (T n)).primeFactors, (1 + p) ^ ((ordCompl[2] (T n)).factorization p)) = T n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro hn
    rcases (show n = 1 ∨ 1 < n by omega) with rfl | hn1
    · simp [map_one]
    by_cases hp : n.Prime
    · rcases hp.eq_two_or_odd' with rfl | hodd
      · rw [hT2]
        simp [Nat.prime_two.factorization_self]
      · obtain ⟨k, hk⟩ := hodd
        have h3 : 3 ≤ n := by have := hp.two_le; omega
        have hsplit : 1 + n = 2 * ((n + 1) / 2) := by omega
        have hPn1 := hmul 2 ((n + 1) / 2) (by norm_num) (by omega) (ih 2 (by omega) (by norm_num))
          (ih ((n + 1) / 2) (by omega) (by omega))
        rw [← hsplit] at hPn1
        obtain ⟨h1', h2'⟩ := hPn1
        rw [hTp n hp h3]
        refine ⟨Nat.mul_pos hp.pos h1', ?_⟩
        rw [Nat.ordCompl_mul, oma_G_mul _ _ (Nat.ordCompl_pos 2 hp.ne_zero).ne' (Nat.ordCompl_pos 2 h1'.ne').ne']
        have h2n : ¬ 2 ∣ n := by omega
        have hon : ordCompl[2] n = n := by
          rw [Nat.factorization_eq_zero_of_not_dvd h2n]
          simp
        rw [hon, hp.primeFactors, Finset.prod_singleton, hp.factorization_self, pow_one, h2']
    · obtain ⟨b, hb⟩ := Nat.minFac_dvd n
      have hmp := Nat.minFac_prime (by omega : n ≠ 1)
      have ha1 := hmp.one_lt
      have hb0 : 0 < b := by
        rcases Nat.eq_zero_or_pos b with h | h
        · rw [h] at hb
          omega
        · exact h
      have han : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le hn) (fun h => hp (h ▸ hmp))
      have hbn : b < n := by nlinarith
      rw [hb]
      exact hmul _ b (by omega) hb0 (ih _ han (by omega)) (ih b hbn hb0)
  intro n hn
  obtain ⟨h1, h2⟩ := key n hn
  refine ⟨ordCompl[2] (T n), ?_, ?_, ?_⟩
  · exact Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two h1.ne')
  · rw [h2]
    exact (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
  · intro r _ hr2
    rw [Nat.factorization_ordCompl]
    exact Finsupp.erase_ne hr2
