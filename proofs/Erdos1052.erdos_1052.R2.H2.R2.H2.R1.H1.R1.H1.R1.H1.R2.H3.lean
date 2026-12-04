import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2

theorem L1 : ∀ (s : Finset ℕ) (f : ℕ → ℕ), (∀ p ∈ s, 2 ∣ f p) → 2 ^ s.card ∣ Finset.prod s f := by
  classical
  intro s f
  induction s using Finset.induction_on with
  | empty =>
      intro _
      simp
  | @insert p s hp ih =>
      intro h
      have hs : ∀ q ∈ s, 2 ∣ f q := by
        intro q hq
        exact h q (Finset.mem_insert_of_mem hq)
      have hp' : 2 ∣ f p := h p (Finset.mem_insert_self p s)
      rw [Finset.card_insert_of_notMem hp, Finset.prod_insert hp, pow_succ,
        Nat.mul_comm (2 ^ s.card) 2]
      exact mul_dvd_mul hp' (ih hs)

theorem L2 : ∀ (n e : ℕ), Odd n → 2 ∣ 1 + n ^ e := by
  intro n e hn
  have hp : Odd (n ^ e) := by
    first
    | exact hn.pow e
    | exact hn.pow
  obtain ⟨k, hk⟩ := hp
  refine ⟨k + 1, ?_⟩
  omega

theorem L3 : ∀ (c a : ℕ), Odd c → 2 ^ c.primeFactors.card ∣ Finset.prod (2 ^ a * c).primeFactors (fun p => 1 + p ^ (2 ^ a * c).factorization p) := by
  intro c a hc
  obtain ⟨k, hk⟩ := hc
  have hc0 : c ≠ 0 := by omega
  let b : ℕ := 2 ^ a * c
  have hb0 : b ≠ 0 := by
    dsimp [b]
    exact mul_ne_zero (pow_ne_zero a (by decide)) hc0
  have hcb : c ∣ b := ⟨2 ^ a, Nat.mul_comm _ _⟩
  have hsub : c.primeFactors ⊆ b.primeFactors := by
    intro p hp
    obtain ⟨hprime, hpc, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hprime, hpc.trans hcb, hb0⟩
  let f : ℕ → ℕ := fun p => 1 + p ^ b.factorization p
  have hprod : 2 ^ c.primeFactors.card ∣ Finset.prod c.primeFactors f := by
    apply L1
    intro p hp
    obtain ⟨hprime, hpc, _⟩ := Nat.mem_primeFactors.mp hp
    have hp2 : p ≠ 2 := by
      intro he
      subst p
      obtain ⟨j, hj⟩ := hpc
      omega
    exact L2 p (b.factorization p) (hprime.odd_of_ne_two hp2)
  change 2 ^ c.primeFactors.card ∣ Finset.prod b.primeFactors f
  rw [← Finset.prod_sdiff hsub]
  obtain ⟨m, hm⟩ := hprod
  refine ⟨Finset.prod (b.primeFactors \ c.primeFactors) f * m, ?_⟩
  rw [hm]
  ac_rfl

theorem L4 : ∀ (s : Finset ℕ), (∀ p ∈ s, Odd p) → Odd (Finset.prod s (fun p => p)) := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
      intro _
      simp
  | @insert a s ha ih =>
      intro h
      rw [Finset.prod_insert ha]
      exact (h a (Finset.mem_insert_self a s)).mul
        (ih (fun p hp => h p (Finset.mem_insert_of_mem hp)))

theorem L5 : ∀ (k n m : ℕ), Odd m → 2 ^ k ∣ 2 ^ n * m → k ≤ n := by
  intro k n m hm hd
  by_contra hkn
  have hnk : n + 1 ≤ k := by omega
  have hexp : n + 1 + (k - (n + 1)) = k := by omega
  have hpow : (2 : ℕ) ^ (n + 1) ∣ 2 ^ k := by
    refine ⟨2 ^ (k - (n + 1)), ?_⟩
    rw [← pow_add, hexp]
  obtain ⟨t, ht⟩ := dvd_trans hpow hd
  have heq : (2 : ℕ) ^ n * m = 2 ^ n * (2 * t) := by
    simpa only [pow_succ, mul_assoc] using ht
  have hm' : m = 2 * t :=
    mul_left_cancel₀ (pow_ne_zero n (by decide : (2 : ℕ) ≠ 0)) heq
  obtain ⟨j, hj⟩ := hm
  omega

theorem L6 : ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) → Finset.prod (2 ^ a * c).primeFactors (fun p => 1 + p ^ (2 ^ a * c).factorization p) * Finset.prod S (fun p => 1 + p) = (2 * (2 ^ a * c)) * Finset.prod S (fun p => p) → c.primeFactors.card + S.card ≤ a + 1 := by
  intro c a S hc ha hS hbal
  have ha' : 1 + (a - 1) = a := by omega
  have hpow : 2 ∣ (2 : ℕ) ^ a := by
    refine ⟨2 ^ (a - 1), ?_⟩
    calc
      (2 : ℕ) ^ a = 2 ^ (1 + (a - 1)) := by rw [ha']
      _ = 2 * 2 ^ (a - 1) := by rw [pow_add, pow_one]
  have hdiv : 2 ∣ 2 ^ a * c := dvd_mul_of_dvd_left hpow c
  have hodd : ∀ p ∈ S, Odd p := by
    intro p hp
    obtain ⟨hprime, hnot⟩ := hS p hp
    have hne : p ≠ 2 := by
      intro he
      subst p
      exact hnot hdiv
    exact hprime.odd_of_ne_two hne
  have hprod : 2 ^ S.card ∣ Finset.prod S (fun p => 1 + p) := by
    apply L1
    intro p hp
    simpa only [pow_one] using L2 p 1 (hodd p hp)
  have hd := mul_dvd_mul (L3 c a hc) hprod
  have hr :
      (2 * (2 ^ a * c)) * Finset.prod S (fun p => p) =
        2 ^ (a + 1) * (c * Finset.prod S (fun p => p)) := by
    rw [pow_succ]
    ac_rfl
  rw [← pow_add, hbal, hr] at hd
  exact L5 _ _ _ (hc.mul (L4 S hodd)) hd

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2.H3 := by
  exact L6
