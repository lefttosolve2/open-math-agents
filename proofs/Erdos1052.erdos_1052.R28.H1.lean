import OMAReductions.R_Erdos1052_erdos_1052_R28
import Mathlib

-- READY step Erdos1052.erdos_1052.R28.H1 | PR 124836 | by LB1 (claude-code, claude-opus-5-5)

lemma lb1_mod3 (n : ℕ) (hn : 0 < n)
    (hsig : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (h3 : ¬ 3 ∣ n) :
    ∀ p ∈ n.primeFactors, (p ^ n.factorization p) % 3 = 1 := by
  intro p hp
  have hdvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
  have hne0 : (p ^ n.factorization p) % 3 ≠ 0 := by
    intro h0
    apply h3
    exact dvd_trans (Nat.dvd_of_mod_eq_zero h0) hdvd
  have hne2 : (p ^ n.factorization p) % 3 ≠ 2 := by
    intro h2
    have hdiv : 1 + p ^ n.factorization p ∣ 2 * n := by
      rw [← hsig]
      exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    have h3a : 3 ∣ 1 + p ^ n.factorization p := by
      omega
    have h3b : 3 ∣ 2 * n := dvd_trans h3a hdiv
    apply h3
    omega
  omega

lemma lb1_two_pow_mod3 (e : ℕ) : 2 ^ e % 3 = if Even e then 1 else 2 := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases hk : Even k
    · have : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hk
      simp [hk, this]
    · have : Even (k + 1) := by rw [Nat.even_add_one]; exact hk
      simp [hk, this]

lemma lb1_prod_mod (s : Finset ℕ) (f : ℕ → ℕ) (c : ℕ) (h : ∀ p ∈ s, f p % 3 = c) :
    (∏ p ∈ s, f p) % 3 = c ^ s.card % 3 := by
  rw [Finset.prod_nat_mod, Finset.prod_congr rfl h, Finset.prod_const]

lemma lb1_fact2_of_mod4 (x : ℕ) (hx : x % 4 = 2) : x.factorization 2 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, x = 2 * (2 * k + 1) := ⟨x / 4, by omega⟩
  rw [Nat.factorization_mul (by norm_num) (by omega)]
  simp only [Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two]
  rw [Nat.factorization_eq_zero_of_not_dvd (by omega)]

lemma lb1_odd_pow_mod4 (p a : ℕ) (hp : p % 2 = 1) (h : Even a ∨ p % 4 = 1) : p ^ a % 4 = 1 := by
  rcases h with ⟨k, rfl⟩ | h
  · rw [← two_mul, pow_mul, Nat.pow_mod]
    have : p ^ 2 % 4 = 1 := by
      rcases Nat.even_or_odd' p with ⟨j, rfl | rfl⟩ <;> ring_nf <;> omega
    rw [this]; simp
  · rw [Nat.pow_mod, h]; simp

lemma lb1_pow3_odd (p a : ℕ) (ha : Odd a) (h : p ^ a % 3 = 1) : p % 3 = 1 := by
  rw [Nat.pow_mod] at h
  have hlt : p % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : p % 3
  · rw [zero_pow (by obtain ⟨k, rfl⟩ := ha; omega)] at h; simp at h
  · rfl
  · have := lb1_two_pow_mod3 a
    rw [if_neg (Nat.not_even_iff_odd.mpr ha)] at this
    omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R28.H1 := by
  intro n hn h2 hprod hsig h3
  have hm3 := lb1_mod3 n hn hsig h3
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), by omega⟩
  have hev2 : Even (n.factorization 2) := by
    have := hm3 2 h2mem
    rw [lb1_two_pow_mod3] at this
    by_contra hc; rw [if_neg hc] at this; omega
  have hn3 : n % 3 = 1 := by
    have := lb1_prod_mod _ _ 1 hm3
    rw [hprod, one_pow] at this; exact this
  have hpow : 2 ^ n.primeFactors.card % 3 = 2 := by
    have := lb1_prod_mod n.primeFactors (fun p => 1 + p ^ n.factorization p) 2
      (fun p hp => by have := hm3 p hp; omega)
    rw [hsig] at this; omega
  have hodd : Odd n.primeFactors.card := by
    have := lb1_two_pow_mod3 n.primeFactors.card
    by_contra hc
    rw [Nat.not_odd_iff_even] at hc
    rw [if_pos hc] at this; omega
  have hcardE : (n.primeFactors.erase 2).card + 1 = n.primeFactors.card :=
    Finset.card_erase_add_one h2mem
  have hevE : Even (n.primeFactors.erase 2).card := by
    obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
  refine ⟨hev2, fun p hp => ⟨hm3 p hp, by have := hm3 p hp; omega⟩, hn3, hpow, hodd, hevE, ?_⟩
  by_contra hne
  push_neg at hne
  set O := n.primeFactors.erase 2 with hO
  have hmod4 : ∀ p ∈ O, (1 + p ^ n.factorization p) % 4 = 2 := by
    intro p hp
    have hpf : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpf
    have hp2 : p ≠ 2 := Finset.ne_of_mem_erase hp
    have hpo : p % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two hp2)
    have : p ^ n.factorization p % 4 = 1 := by
      apply lb1_odd_pow_mod4 p _ hpo
      rcases Nat.even_or_odd (n.factorization p) with he | ho
      · exact Or.inl he
      · right
        have h31 := lb1_pow3_odd p _ ho (hm3 p hpf)
        have h12 : p % 12 ≠ 7 := fun h => hne p hp h ho
        omega
    omega
  have hsplit : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)
      = (1 + 2 ^ n.factorization 2) * ∏ p ∈ O, (1 + p ^ n.factorization p) :=
    (Finset.mul_prod_erase _ _ h2mem).symm
  have hfO : (∏ p ∈ O, (1 + p ^ n.factorization p)).factorization 2 = O.card := by
    rw [Nat.factorization_prod (fun p _ => by omega), Finset.sum_apply']
    rw [Finset.sum_congr rfl (fun p hp => lb1_fact2_of_mod4 _ (hmod4 p hp))]
    simp
  have hf1 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [Nat.dvd_add_left (dvd_pow_self 2 (by omega : n.factorization 2 ≠ 0))]; norm_num
  have hfn : (2 * n).factorization 2 = n.factorization 2 + 1 := by
    rw [Nat.factorization_mul (by norm_num) (by omega)]
    rw [Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two]; omega
  have key : ((1 + 2 ^ n.factorization 2) * ∏ p ∈ O, (1 + p ^ n.factorization p)).factorization 2
      = (2 * n).factorization 2 := by rw [← hsplit, hsig]
  rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)),
    Finsupp.add_apply, hf1, hfO, hfn] at key
  obtain ⟨a, ha⟩ := hev2
  obtain ⟨b, hb⟩ := hevE
  omega
