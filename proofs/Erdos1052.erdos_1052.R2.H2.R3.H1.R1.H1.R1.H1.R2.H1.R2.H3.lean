import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R2

theorem L1 : ∀ (s : Finset ℕ) (f : ℕ → ℕ), (∀ x ∈ s, Odd (f x)) → 2 ^ s.card ∣ ∏ x ∈ s, (1 + f x) := by
  intro s f h
  rw [← Finset.prod_const (2:ℕ)]
  apply Finset.prod_dvd_prod_of_dvd
  intro x hx
  show 2 ∣ 1 + f x
  obtain ⟨k, hk⟩ := h x hx
  exact ⟨k + 1, by omega⟩

theorem L2 : ∀ (c a : ℕ), Odd c → c.primeFactors ⊆ (2 ^ a * c).primeFactors := by
  intro c a hc
  exact Nat.primeFactors_mono (dvd_mul_left c (2 ^ a))
    (mul_ne_zero (pow_ne_zero _ two_ne_zero) hc.pos.ne')

theorem L3 : ∀ (c a : ℕ), Odd c → 2 ^ c.primeFactors.card ∣ ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) := by
  intro c a hc
  exact (L1 c.primeFactors (fun p => p ^ (2 ^ a * c).factorization p)
    (fun p hp => Odd.pow (Odd.of_dvd_nat hc (Nat.dvd_of_mem_primeFactors hp)))).trans
    (Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ (2 ^ a * c).factorization p) (L2 c a hc))

theorem L4 : ∀ (c a : ℕ) (S : Finset ℕ), 1 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) → ∀ p ∈ S, Odd p := by
  intro c a S ha h p hp
  rcases (h p hp).1.eq_two_or_odd' with h2 | ho
  · exfalso
    apply (h p hp).2
    rw [h2]
    exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c
  · exact ho

theorem L5 : ∀ (S : Finset ℕ), (∀ p ∈ S, Odd p) → 2 ^ S.card ∣ ∏ p ∈ S, (1 + p) ∧ Odd (∏ p ∈ S, p) := by
  intro S h
  refine ⟨?_, ?_⟩
  · first
      | exact L1 S (fun p => p) h
      | simpa using L1 S (fun p => p) h
  · first
      | exact Finset.prod_induction (fun p => p) Odd (fun _ _ => Odd.mul) odd_one h
      | (induction S using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha]
            exact Odd.mul (h a (Finset.mem_insert_self a s))
              (ih (fun p hp => h p (Finset.mem_insert_of_mem hp))))

theorem L6 : ∀ (k a m : ℕ), Odd m → 2 ^ k ∣ 2 ^ (a + 1) * m → k ≤ a + 1 := by
  intro k a m hm hd
  by_contra h
  push_neg at h
  have h2 : 2 ^ (a + 1) * 2 ∣ 2 ^ (a + 1) * m := by
    rw [← pow_succ]
    exact (Nat.pow_dvd_pow 2 (by omega : a + 1 + 1 ≤ k)).trans hd
  have h3 : 2 ∣ m := (Nat.mul_dvd_mul_iff_left (by positivity)).mp h2
  exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr h3)

theorem L7 : ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) → (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) → c.primeFactors.card + S.card ≤ a + 1 := by
  intro c a S hc ha hS heq
  have hodd := L4 c a S (by omega) hS
  obtain ⟨h2, hP⟩ := L5 S hodd
  have h1 := L3 c a hc
  have hm := mul_dvd_mul h1 h2
  rw [heq] at hm
  have hd : 2 ^ (c.primeFactors.card + S.card) ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    have e : 2 ^ (a + 1) * (c * ∏ p ∈ S, p) = 2 * (2 ^ a * c) * ∏ p ∈ S, p := by ring
    rw [pow_add, e]
    exact hm
  exact L6 _ a _ (hc.mul hP) hd

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R2.H3 := by
  intro c a S hc ha hS heq
  exact L7 c a S hc ha hS heq
