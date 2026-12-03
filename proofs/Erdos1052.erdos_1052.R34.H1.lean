import OMAReductions.R_Erdos1052_erdos_1052_R34
import Mathlib

-- READY step Erdos1052.erdos_1052.R34.H1 | PR 128701 | by LB3 (claude-code, claude-opus-5-5)


theorem LB3t.tot_le (n : ℕ) (hn : 0 < n) :
    n.totient ≤ ∏ p ∈ n.primeFactors, (p ^ n.factorization p - 1) := by
  have key : ∀ a b : ℕ, 1 ≤ a → a * (b - 1) ≤ a * b - 1 := by
    intro a b ha
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      simp
    · obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
      rw [Nat.add_sub_cancel, mul_add, mul_one]
      omega
  rw [Nat.totient_eq_prod_factorization hn.ne', Nat.prod_factorization_eq_prod_primeFactors]
  apply Finset.prod_le_prod (fun i _ => Nat.zero_le _)
  intro p hp
  show p ^ (n.factorization p - 1) * (p - 1) ≤ p ^ n.factorization p - 1
  have hmem : p ∈ n.factorization.support := by
    rw [Nat.support_factorization]
    exact hp
  have he : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hmem
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨f, hf⟩ : ∃ f, n.factorization p = f + 1 := ⟨n.factorization p - 1, by omega⟩
  rw [hf, Nat.add_sub_cancel, pow_succ]
  have hpf : 1 ≤ p ^ f := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp'.ne_zero)
  exact key (p ^ f) p hpf




theorem LB3w.t0 (q : ℕ) (h : 2 ≤ q) : 0 < (q - 1) * (1 + q) :=
  Nat.mul_pos (by omega) (by omega)

theorem LB3w.t1 (q : ℕ) (h : 2 ≤ q) : (q - 1) * (1 + q) < q * q := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  nlinarith

theorem LB3w.t2 (p e : ℕ) (hp : 2 ≤ p) (he : 1 ≤ e) : p ^ (e - 1) * (p - 1) ≤ p ^ e - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hx : 1 ≤ (k + 1) ^ m := Nat.one_le_pow _ _ (by omega)
  have h : (k + 1) ^ (m + 1) = (k + 1) ^ m * k + (k + 1) ^ m := by ring
  generalize (k + 1) ^ m = x at hx h ⊢
  generalize x * k = y at h ⊢
  omega

theorem LB3w.prod_aux (s : Finset ℕ) (q : ℕ → ℕ) (hq : ∀ i ∈ s, 2 ≤ q i) (hs : s.Nonempty) :
    (∏ i ∈ s, (q i - 1)) * (∏ i ∈ s, (1 + q i)) < (∏ i ∈ s, q i) * (∏ i ∈ s, q i) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_lt_prod_of_nonempty (fun i hi => LB3w.t0 _ (hq i hi))
    (fun i hi => LB3w.t1 _ (hq i hi)) hs

theorem LB3w.prod_aux' (s : Finset ℕ) (q : ℕ → ℕ) (hq : ∀ i ∈ s, 2 ≤ q i) :
    (∏ i ∈ s, (q i - 1)) * (∏ i ∈ s, (1 + q i)) ≤ (∏ i ∈ s, q i) * (∏ i ∈ s, q i) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i hi => (LB3w.t1 _ (hq i hi)).le)

theorem LB3w.arith (n B N M S φ : ℕ) (hB : 1 ≤ B) (hN : 0 < N)
    (h1 : n = 2 * B * N) (h2 : 2 * n = (2 * B + 1) * S) (h3 : M * S ≤ N * N)
    (h4 : φ ≤ B * M) : 4 * φ ≤ (2 * B + 1) * N := by
  have a1 : φ * S ≤ B * (N * N) :=
    calc φ * S ≤ (B * M) * S := Nat.mul_le_mul_right _ h4
      _ = B * (M * S) := by ring
      _ ≤ B * (N * N) := Nat.mul_le_mul_left _ h3
  have a3 : (B * N) * (4 * φ) ≤ (B * N) * ((2 * B + 1) * N) := by
    have e : (B * N) * (4 * φ) = φ * (2 * n) := by rw [h1]; ring
    have e2 : φ * (2 * n) = (φ * S) * (2 * B + 1) := by rw [h2]; ring
    calc (B * N) * (4 * φ) = (φ * S) * (2 * B + 1) := by rw [e, e2]
      _ ≤ (B * (N * N)) * (2 * B + 1) := Nat.mul_le_mul_right _ a1
      _ = (B * N) * ((2 * B + 1) * N) := by ring
  exact Nat.le_of_mul_le_mul_left a3 (Nat.mul_pos hB hN)

theorem LB3w.solH1 : ∀ n : ℕ, 0 < n → 1 ≤ n.factorization 2 → ∏ p ∈ n.primeFactors, p ^ n.factorization p = n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n → 2 * (∏ p ∈ n.primeFactors, (p ^ n.factorization p - 1)) < n ∧ n.totient ≤ ∏ p ∈ n.primeFactors, (p ^ n.factorization p - 1) ∧ 2 * n.totient < n ∧ (2 ≤ n.factorization 2 → 3 * n.totient < n) ∧ (4 ≤ n.factorization 2 → 15 * n.totient < 4 * n) := by
  intro n hn ha hprod hsum
  have hn0 : n ≠ 0 := hn.ne'
  have hP : ∀ p ∈ n.primeFactors, 2 ≤ p ^ n.factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpos : 0 < n.factorization p :=
      hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    exact le_trans hpp.two_le (Nat.le_self_pow (ne_of_gt hpos) p)
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.2 ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  have hne : n.primeFactors.Nonempty := ⟨2, h2mem⟩
  have h1 : 2 * (∏ p ∈ n.primeFactors, (p ^ n.factorization p - 1)) < n := by
    have h := LB3w.prod_aux n.primeFactors (fun p => p ^ n.factorization p) hP hne
    beta_reduce at h
    rw [hprod, hsum] at h
    have h' : (2 * (∏ p ∈ n.primeFactors, (p ^ n.factorization p - 1))) * n < n * n := by
      calc (2 * (∏ p ∈ n.primeFactors, (p ^ n.factorization p - 1))) * n
          = (∏ p ∈ n.primeFactors, (p ^ n.factorization p - 1)) * (2 * n) := by ring
        _ < n * n := h
    exact Nat.lt_of_mul_lt_mul_right h'
  have h2' := LB3t.tot_le n hn
  -- split off the prime 2
  have hA : 2 ^ n.factorization 2 = 2 * 2 ^ (n.factorization 2 - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hQ : ∀ p ∈ n.primeFactors.erase 2, 2 ≤ p ^ n.factorization p :=
    fun p hp => hP p (Finset.mem_of_mem_erase hp)
  have hsp1 : 2 ^ n.factorization 2 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p = n := by
    exact (Finset.mul_prod_erase _ (fun p => p ^ n.factorization p) h2mem).trans hprod
  have hsp2 : (1 + 2 ^ n.factorization 2) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 * n := by
    exact (Finset.mul_prod_erase _ (fun p => 1 + p ^ n.factorization p) h2mem).trans hsum
  have htot : n.totient = ∏ p ∈ n.primeFactors, (p ^ (n.factorization p - 1) * (p - 1)) := by
    rw [Nat.totient_eq_prod_factorization hn0, Finsupp.prod, Nat.support_factorization]
  have htot2 : n.totient = (2 ^ (n.factorization 2 - 1) * (2 - 1)) *
      ∏ p ∈ n.primeFactors.erase 2, (p ^ (n.factorization p - 1) * (p - 1)) := by
    rw [htot]; exact (Finset.mul_prod_erase _ (fun p => p ^ (n.factorization p - 1) * (p - 1)) h2mem).symm
  have hle : ∏ p ∈ n.primeFactors.erase 2, (p ^ (n.factorization p - 1) * (p - 1))
      ≤ ∏ p ∈ n.primeFactors.erase 2, (p ^ n.factorization p - 1) := by
    apply Finset.prod_le_prod (fun i _ => Nat.zero_le _)
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hpos : 0 < n.factorization p :=
      hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
    exact LB3w.t2 p _ hpp.two_le hpos
  have hM := LB3w.prod_aux' _ (fun p => p ^ n.factorization p) hQ
  beta_reduce at hM
  have hNpos : 0 < ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p :=
    Finset.prod_pos (fun p hp => by have := hQ p hp; omega)
  have hB1 : 1 ≤ 2 ^ (n.factorization 2 - 1) := Nat.one_le_two_pow
  have key := LB3w.arith n (2 ^ (n.factorization 2 - 1))
    (∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p)
    (∏ p ∈ n.primeFactors.erase 2, (p ^ n.factorization p - 1))
    (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) n.totient hB1 hNpos
    (by have := hsp1; rw [hA] at this; linarith)
    (by have := hsp2; rw [hA] at this; linarith)
    hM
    (by rw [htot2]; simp only [show 2 - 1 = 1 from rfl, mul_one]
        exact Nat.mul_le_mul_left _ hle)
  have hn2 : n = 2 * 2 ^ (n.factorization 2 - 1) * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by
    have := hsp1; rw [hA] at this; linarith
  refine ⟨h1, h2', by omega, ?_, ?_⟩
  · intro h
    have hB : 2 ≤ 2 ^ (n.factorization 2 - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hBN := Nat.mul_le_mul_right (∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p) hB
    nlinarith
  · intro h
    have hB : 8 ≤ 2 ^ (n.factorization 2 - 1) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hBN := Nat.mul_le_mul_right (∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p) hB
    nlinarith


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R34.H1 := LB3w.solH1
