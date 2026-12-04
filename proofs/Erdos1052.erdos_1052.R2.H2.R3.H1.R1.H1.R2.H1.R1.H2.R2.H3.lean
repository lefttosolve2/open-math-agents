import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H1_R1_H2_R2

theorem L1 : ∀ (n : ℕ), Odd n → ¬ 2 ∣ n := by
  intro n hn
  obtain ⟨k, hk⟩ := hn
  rw [Nat.dvd_iff_mod_eq_zero]
  omega

theorem L2 : ∀ (n k : ℕ), (¬ 2 ∣ n) → 2 ∣ 1 + n ^ k := by
  intro n k hn
  rw [Nat.dvd_iff_mod_eq_zero] at hn
  have hn1 : n % 2 = 1 := by omega
  have hk : (n ^ k) % 2 = 1 := by
    rw [Nat.pow_mod, hn1, one_pow] <;> decide
  rw [Nat.dvd_iff_mod_eq_zero]
  omega

theorem L3 : ∀ (T U : Finset ℕ) (f : ℕ → ℕ), T ⊆ U → (∀ p ∈ T, 2 ∣ f p) → 2 ^ T.card ∣ Finset.prod U f := by
  classical
  intro T U f hTU hT
  have hprod : ∀ S : Finset ℕ, (∀ p ∈ S, 2 ∣ f p) → 2 ^ S.card ∣ Finset.prod S f := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
        intro hS
        rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ']
        exact mul_dvd_mul (hS a (Finset.mem_insert_self a S))
          (ih (fun p hp => hS p (Finset.mem_insert.mpr (Or.inr hp))))
  refine (hprod T hT).trans ?_
  refine ⟨Finset.prod (U \ T) f, ?_⟩
  calc
    Finset.prod U f = Finset.prod (U \ T) f * Finset.prod T f := by
      symm
      apply Finset.prod_sdiff
      exact hTU
    _ = Finset.prod T f * Finset.prod (U \ T) f := mul_comm _ _

theorem L4 : ∀ (T : Finset ℕ) (f : ℕ → ℕ), (∀ p ∈ T, ¬ 2 ∣ f p) → ¬ 2 ∣ Finset.prod T f := by
  intro T f
  induction T using Finset.induction_on with
  | empty =>
      intro _
      rw [Finset.prod_empty]
      decide
  | @insert a s ha ih =>
      intro h hd
      rw [Finset.prod_insert ha] at hd
      rcases (Nat.Prime.dvd_mul Nat.prime_two).mp hd with hfa | hs
      · exact h a (Finset.mem_insert_self a s) hfa
      · exact ih (fun p hp => h p (Finset.mem_insert_of_mem hp)) hs

theorem L5 : ∀ (k b m : ℕ), (¬ 2 ∣ m) → 2 ^ k ∣ 2 ^ b * m → k ≤ b := by
  intro k b m hm hdiv
  by_contra hkb
  have hbk : b < k := by omega
  have he : b + 1 + (k - (b + 1)) = k := by omega
  have hpow : (2 : ℕ) ^ (b + 1) ∣ 2 ^ k := by
    refine ⟨2 ^ (k - (b + 1)), ?_⟩
    rw [← pow_add, he]
  obtain ⟨d, hd⟩ := dvd_trans hpow hdiv
  rw [pow_succ, mul_assoc] at hd
  have hne : (2 : ℕ) ^ b ≠ 0 := pow_ne_zero _ (by decide)
  exact hm ⟨d, mul_left_cancel₀ hne hd⟩

theorem L6 : ∀ (c a : ℕ), Odd c → 2 ^ c.primeFactors.card ∣ Finset.prod (2 ^ a * c).primeFactors (fun p => 1 + p ^ (2 ^ a * c).factorization p) := by
  intro c a hc
  have hcpos : 0 < c := hc.pos
  have hne : (2 : ℕ) ^ a * c ≠ 0 := by positivity
  refine L3 c.primeFactors (2 ^ a * c).primeFactors
    (fun p => 1 + p ^ (2 ^ a * c).factorization p) ?_ ?_
  · intro p hp
    obtain ⟨hpprime, hpdvd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr
      ⟨hpprime, dvd_mul_of_dvd_right hpdvd (2 ^ a), hne⟩
  · intro p hp
    have hpdvd : p ∣ c := (Nat.mem_primeFactors.mp hp).2.1
    exact L2 p ((2 ^ a * c).factorization p) (fun h => L1 c hc (h.trans hpdvd))

theorem L7 : ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) → Finset.prod (2 ^ a * c).primeFactors (fun p => 1 + p ^ (2 ^ a * c).factorization p) * Finset.prod S (fun p => 1 + p) = (2 * (2 ^ a * c)) * Finset.prod S (fun p => p) → c.primeFactors.card + S.card ≤ a + 1 := by
  intro c a S hc ha hS hbal
  have htwo : 2 ∣ 2 ^ a * c := by
    cases a with
    | zero => omega
    | succ b =>
        refine ⟨2 ^ b * c, ?_⟩
        change (2 : ℕ) ^ (b + 1) * c = 2 * (2 ^ b * c)
        rw [pow_succ', mul_assoc]
  have hoddS : ∀ p ∈ S, ¬ 2 ∣ p := by
    intro p hp hd
    rcases (Nat.dvd_prime (hS p hp).1).mp hd with h | h
    · norm_num at h
    · apply (hS p hp).2
      simpa only [← h] using htwo
  have hSdiv : 2 ^ S.card ∣ Finset.prod S (fun p => 1 + p) := by
    apply L3 S S (fun p => 1 + p) (by intro p hp; exact hp)
    intro p hp
    simpa only [pow_one] using L2 p 1 (hoddS p hp)
  have hdiv := mul_dvd_mul (L6 c a hc) hSdiv
  have hrhs :
      (2 * (2 ^ a * c)) * Finset.prod S (fun p => p) =
        2 ^ (a + 1) * (c * Finset.prod S (fun p => p)) := by
    simp only [pow_succ', mul_assoc]
  rw [← pow_add, hbal, hrhs] at hdiv
  have hoddProd : ¬ 2 ∣ c * Finset.prod S (fun p => p) := by
    intro hd
    rcases Nat.prime_two.dvd_mul.mp hd with hd | hd
    · exact L1 c hc hd
    · exact L4 S (fun p => p) hoddS hd
  exact L5 (c.primeFactors.card + S.card) (a + 1)
    (c * Finset.prod S (fun p => p)) hoddProd hdiv

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H1_R1_H2_R2.H3 := by
  intro c a S hc ha hS hbal
  exact L7 c a S hc ha hS hbal
