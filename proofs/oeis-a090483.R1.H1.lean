import OMAReductions.R_oeis_a090483_R1

-- Step oeis-a090483.R1.H1: hypothesis H1 of reduction oeis-a090483.R1
-- Credit: @rubencampanacho

open OMA.S_oeis_a090483

private lemma tau_eq_prod_primeFactors (n : ℕ) (hn : n ≠ 0) :
    tau n = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
  simpa [tau] using Nat.card_divisors hn

private lemma tau_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    tau (a * b) = tau a * tau b := by
  simpa [tau] using h.card_divisors_mul

private lemma odd_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) :
    Odd (∏ i ∈ s, f i) ↔ ∀ i ∈ s, Odd (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.odd_mul, ih]
    simp

private lemma odd_tau_iff_isSquare (n : ℕ) (hn : n ≠ 0) :
    Odd (tau n) ↔ IsSquare n := by
  rw [tau_eq_prod_primeFactors n hn]
  constructor
  · intro hodd
    have hfor : ∀ p ∈ n.primeFactors, Even (n.factorization p) := by
      intro p hp
      have h1 : Odd (n.factorization p + 1) :=
        (odd_finset_prod _ _).mp hodd p hp
      obtain ⟨c, hc⟩ := h1
      exact ⟨c, by omega⟩
    refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
    conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hn]
    rw [Finsupp.prod, Nat.support_factorization, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    rw [← pow_add]
    congr 1
    obtain ⟨c, hc⟩ := hfor p hp
    omega
  · rintro ⟨m, rfl⟩
    rw [odd_finset_prod]
    intro p _
    have hm : m ≠ 0 := by
      intro h0; subst h0; exact hn (by simp)
    have hval : (m * m).factorization p = 2 * m.factorization p := by
      rw [Nat.factorization_mul hm hm, Finsupp.add_apply, two_mul]
    rw [hval]
    exact ⟨m.factorization p, rfl⟩

private lemma tau_sq_eq (m : ℕ) (hm : m ≠ 0) :
    tau (m ^ 2) = ∏ p ∈ m.primeFactors, (2 * m.factorization p + 1) := by
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
  rw [tau_eq_prod_primeFactors (m ^ 2) hm2]
  have hpf : (m ^ 2).primeFactors = m.primeFactors := Nat.primeFactors_pow m (by decide)
  rw [hpf]
  apply Finset.prod_congr rfl
  intro p _
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]

private lemma tau_ge_three_of_even_ge_four {n : ℕ} (heven : 2 ∣ n) (h4 : 4 ≤ n) :
    3 ≤ tau n := by
  have hsub : ({1, 2, n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with rfl | rfl | rfl
    · exact ⟨one_dvd _, by omega⟩
    · exact ⟨heven, by omega⟩
    · exact ⟨dvd_refl _, by omega⟩
  have hcard : ({1, 2, n} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp; omega
    · simp; omega
  calc 3 = ({1, 2, n} : Finset ℕ).card := hcard.symm
    _ ≤ n.divisors.card := Finset.card_le_card hsub

private lemma tau_ge_four_of_even_ge_six {n : ℕ} (heven : 2 ∣ n) (h6 : 6 ≤ n) :
    4 ≤ tau n := by
  obtain ⟨k, rfl⟩ := heven
  have hsub : ({1, 2, k, 2 * k} : Finset ℕ) ⊆ (2 * k).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨one_dvd _, by omega⟩
    · exact ⟨dvd_mul_right 2 _, by omega⟩
    · exact ⟨dvd_mul_left _ 2, by omega⟩
    · exact ⟨dvd_refl _, by omega⟩
  have hcard : ({1, 2, k, 2 * k} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp; omega
    · simp; omega
    · simp; omega
  calc 4 = ({1, 2, k, 2 * k} : Finset ℕ).card := hcard.symm
    _ ≤ (2 * k).divisors.card := Finset.card_le_card hsub

private lemma eq_prime_pow_of_tau_eq_prime {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime)
    (htau : tau n = q) : ∃ p : ℕ, p.Prime ∧ n = p ^ (q - 1) := by
  rw [tau_eq_prod_primeFactors n hn] at htau
  have hfactor : ∃ p ∈ n.primeFactors, q ∣ (n.factorization p + 1) := by
    have hdvd : q ∣ ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by rw [htau]
    exact (hq.prime.dvd_finsetProd_iff _).mp hdvd
  obtain ⟨p, hp, hpdvd⟩ := hfactor
  have hp_ge : 2 ≤ n.factorization p + 1 := by
    have hpos : 0 < n.factorization p :=
      Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hn
        (Nat.dvd_of_mem_primeFactors hp)
    omega
  have hp_le : n.factorization p + 1 ≤ q := by
    rw [← htau]
    exact Finset.single_le_prod' (f := fun s => n.factorization s + 1) (fun _ _ => by omega) hp
  have hpeq : n.factorization p + 1 = q := Nat.le_antisymm hp_le (Nat.le_of_dvd (by omega) hpdvd)
  have hrest : ∀ r ∈ n.primeFactors, r = p := by
    intro r hr
    by_contra hrp
    have hsub : ({p, r} : Finset ℕ) ⊆ n.primeFactors := by
      intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> assumption
    have hprod_ge := Finset.prod_le_prod_of_subset_of_one_le' (f := fun s => n.factorization s + 1) hsub (fun _ _ _ => by omega)
    rw [Finset.prod_pair (Ne.symm hrp), htau, hpeq] at hprod_ge
    have hr_ge : 2 ≤ n.factorization r + 1 := by
      have hpos : 0 < n.factorization r :=
        Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hr) hn
          (Nat.dvd_of_mem_primeFactors hr)
      omega
    nlinarith [hq.two_le]
  have hpf_eq : n.primeFactors = {p} := by
    ext r; simp only [Finset.mem_singleton]
    exact ⟨hrest r, fun h => h ▸ hp⟩
  refine ⟨p, Nat.prime_of_mem_primeFactors hp, ?_⟩
  conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization, hpf_eq, Finset.prod_singleton]
  congr 1; omega

private lemma even_tau_sq_prime_eq {m q : ℕ} (hm : m ≠ 0) (heven : 2 ∣ m)
    (hq : q.Prime) (hoddq : Odd q) (htau : tau (m ^ 2) = q) :
    m = 2 ^ ((q - 1) / 2) := by
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
  obtain ⟨p, hp, hpeq⟩ := eq_prime_pow_of_tau_eq_prime hm2 hq htau
  have h2dvd : 2 ∣ p ^ (q - 1) := by
    rw [← hpeq]
    exact dvd_trans heven (dvd_pow_self m (by decide))
  have h2p : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow h2dvd)
  subst h2p
  have hsq : m ^ 2 = (2 ^ ((q - 1) / 2)) ^ 2 := by
    rw [hpeq, ← pow_mul]
    congr 1
    obtain ⟨c, rfl⟩ := hoddq
    omega
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq

private lemma even_tau_sq_nine {m : ℕ} (hm : m ≠ 0) (heven : 2 ∣ m) (htau : tau (m ^ 2) = 9) :
    m = 16 ∨ ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ m = 2 * q := by
  rw [tau_sq_eq m hm] at htau
  have h2mem : 2 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven, hm⟩
  have h2pos : 1 ≤ m.factorization 2 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two hm heven
  have h2dvd : (2 * m.factorization 2 + 1) ∣ 9 := by
    rw [← htau]
    exact Finset.dvd_prod_of_mem _ h2mem
  have h2le : 2 * m.factorization 2 + 1 ≤ 9 := Nat.le_of_dvd (by decide) h2dvd
  have hcases : m.factorization 2 = 4 ∨ m.factorization 2 = 1 := by
    have : 2 * m.factorization 2 + 1 = 3 ∨ 2 * m.factorization 2 + 1 = 9 := by
      have hge : 3 ≤ 2 * m.factorization 2 + 1 := by omega
      interval_cases h : 2 * m.factorization 2 + 1 <;> simp_all
    omega
  rcases hcases with h4 | h1
  · left
    have honly : ∀ r ∈ m.primeFactors, r = 2 := by
      intro r hr
      by_contra hr2
      have hsub : ({2, r} : Finset ℕ) ⊆ m.primeFactors := by
        intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl <;> assumption
      have hle := Finset.prod_le_prod_of_subset_of_one_le' (f := fun s => 2 * m.factorization s + 1) hsub (fun _ _ _ => by omega)
      rw [Finset.prod_pair (Ne.symm hr2), htau, h4] at hle
      have hrpos : 1 ≤ m.factorization r :=
        Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hr) hm
          (Nat.dvd_of_mem_primeFactors hr)
      nlinarith
    have hpf : m.primeFactors = {2} := by
      ext r; simp only [Finset.mem_singleton]
      exact ⟨honly r, fun h => h ▸ h2mem⟩
    conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hm]
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_singleton, h4]
    norm_num
  · right
    rw [← Finset.mul_prod_erase _ _ h2mem, h1] at htau
    have hprod3 : ∏ r ∈ m.primeFactors.erase 2, (2 * m.factorization r + 1) = 3 := by omega
    have hne : (m.primeFactors.erase 2).Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty] at he
      rw [he, Finset.prod_empty] at hprod3; omega
    obtain ⟨q, hqmem⟩ := hne
    have hq2 : q ≠ 2 := (Finset.mem_erase.mp hqmem).1
    have hqpf : q ∈ m.primeFactors := (Finset.mem_erase.mp hqmem).2
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqpf
    have hqpos : 1 ≤ m.factorization q :=
      Nat.Prime.factorization_pos_of_dvd hqprime hm (Nat.dvd_of_mem_primeFactors hqpf)
    have hqle : 2 * m.factorization q + 1 ≤ 3 := by
      rw [← hprod3]
      exact Finset.single_le_prod' (f := fun s => 2 * m.factorization s + 1) (fun _ _ => by omega) hqmem
    have hqfac : m.factorization q = 1 := by omega
    have honly : ∀ r ∈ m.primeFactors.erase 2, r = q := by
      intro r hr
      by_contra hrq
      have hsub : ({q, r} : Finset ℕ) ⊆ m.primeFactors.erase 2 := by
        intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl <;> assumption
      have hle := Finset.prod_le_prod_of_subset_of_one_le' (f := fun s => 2 * m.factorization s + 1) hsub (fun _ _ _ => by omega)
      rw [Finset.prod_pair (Ne.symm hrq), hprod3, hqfac] at hle
      have hrpf : r ∈ m.primeFactors := (Finset.mem_erase.mp hr).2
      have hrpos : 1 ≤ m.factorization r :=
        Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hrpf) hm
          (Nat.dvd_of_mem_primeFactors hrpf)
      nlinarith
    have hpf : m.primeFactors = {2, q} := by
      ext r
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hr
        by_cases hr2 : r = 2
        · left; exact hr2
        · right; exact honly r (Finset.mem_erase.mpr ⟨hr2, hr⟩)
      · rintro (rfl | rfl)
        · exact h2mem
        · exact hqpf
    refine ⟨q, hqprime, hq2, ?_⟩
    conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hm]
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_pair hq2.symm, h1, hqfac]
    ring

private lemma even_tau_sq_fifteen {m : ℕ} (hm : m ≠ 0) (heven : 2 ∣ m) (htau : tau (m ^ 2) = 15) :
    m = 128 ∨ ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ (m = 2 * q ^ 2 ∨ m = 4 * q) := by
  rw [tau_sq_eq m hm] at htau
  have h2mem : 2 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven, hm⟩
  have h2pos : 1 ≤ m.factorization 2 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two hm heven
  have h2dvd : (2 * m.factorization 2 + 1) ∣ 15 := by
    rw [← htau]
    exact Finset.dvd_prod_of_mem _ h2mem
  have h2le : 2 * m.factorization 2 + 1 ≤ 15 := Nat.le_of_dvd (by decide) h2dvd
  have hcases : m.factorization 2 = 7 ∨ m.factorization 2 = 2 ∨ m.factorization 2 = 1 := by
    have : 2 * m.factorization 2 + 1 = 3 ∨ 2 * m.factorization 2 + 1 = 5 ∨
        2 * m.factorization 2 + 1 = 15 := by
      have hge : 3 ≤ 2 * m.factorization 2 + 1 := by omega
      interval_cases h : 2 * m.factorization 2 + 1 <;> simp_all
    omega
  rcases hcases with h7 | h2 | h1
  · left
    have honly : ∀ r ∈ m.primeFactors, r = 2 := by
      intro r hr
      by_contra hr2
      have hsub : ({2, r} : Finset ℕ) ⊆ m.primeFactors := by
        intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl <;> assumption
      have hle := Finset.prod_le_prod_of_subset_of_one_le' (f := fun s => 2 * m.factorization s + 1) hsub (fun _ _ _ => by omega)
      rw [Finset.prod_pair (Ne.symm hr2), htau, h7] at hle
      have hrpos : 1 ≤ m.factorization r :=
        Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hr) hm
          (Nat.dvd_of_mem_primeFactors hr)
      nlinarith
    have hpf : m.primeFactors = {2} := by
      ext r; simp only [Finset.mem_singleton]
      exact ⟨honly r, fun h => h ▸ h2mem⟩
    conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hm]
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_singleton, h7]
    norm_num
  · right
    rw [← Finset.mul_prod_erase _ _ h2mem, h2] at htau
    have hprod3 : ∏ r ∈ m.primeFactors.erase 2, (2 * m.factorization r + 1) = 3 := by omega
    have hne : (m.primeFactors.erase 2).Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty] at he
      rw [he, Finset.prod_empty] at hprod3; omega
    obtain ⟨q, hqmem⟩ := hne
    have hq2 : q ≠ 2 := (Finset.mem_erase.mp hqmem).1
    have hqpf : q ∈ m.primeFactors := (Finset.mem_erase.mp hqmem).2
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqpf
    have hqpos : 1 ≤ m.factorization q :=
      Nat.Prime.factorization_pos_of_dvd hqprime hm (Nat.dvd_of_mem_primeFactors hqpf)
    have hqle : 2 * m.factorization q + 1 ≤ 3 := by
      rw [← hprod3]
      exact Finset.single_le_prod' (f := fun s => 2 * m.factorization s + 1) (fun _ _ => by omega) hqmem
    have hqfac : m.factorization q = 1 := by omega
    have honly : ∀ r ∈ m.primeFactors.erase 2, r = q := by
      intro r hr
      by_contra hrq
      have hsub : ({q, r} : Finset ℕ) ⊆ m.primeFactors.erase 2 := by
        intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl <;> assumption
      have hle := Finset.prod_le_prod_of_subset_of_one_le' (f := fun s => 2 * m.factorization s + 1) hsub (fun _ _ _ => by omega)
      rw [Finset.prod_pair (Ne.symm hrq), hprod3, hqfac] at hle
      have hrpf : r ∈ m.primeFactors := (Finset.mem_erase.mp hr).2
      have hrpos : 1 ≤ m.factorization r :=
        Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hrpf) hm
          (Nat.dvd_of_mem_primeFactors hrpf)
      nlinarith
    have hpf : m.primeFactors = {2, q} := by
      ext r
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hr
        by_cases hr2 : r = 2
        · left; exact hr2
        · right; exact honly r (Finset.mem_erase.mpr ⟨hr2, hr⟩)
      · rintro (rfl | rfl)
        · exact h2mem
        · exact hqpf
    refine ⟨q, hqprime, hq2, Or.inr ?_⟩
    conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hm]
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_pair hq2.symm, h2, hqfac]
    ring
  · right
    rw [← Finset.mul_prod_erase _ _ h2mem, h1] at htau
    have hprod5 : ∏ r ∈ m.primeFactors.erase 2, (2 * m.factorization r + 1) = 5 := by omega
    have hne : (m.primeFactors.erase 2).Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty] at he
      rw [he, Finset.prod_empty] at hprod5; omega
    obtain ⟨q, hqmem⟩ := hne
    have hq2 : q ≠ 2 := (Finset.mem_erase.mp hqmem).1
    have hqpf : q ∈ m.primeFactors := (Finset.mem_erase.mp hqmem).2
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqpf
    have hqpos : 1 ≤ m.factorization q :=
      Nat.Prime.factorization_pos_of_dvd hqprime hm (Nat.dvd_of_mem_primeFactors hqpf)
    have hqdvd : (2 * m.factorization q + 1) ∣ 5 := by
      rw [← hprod5]
      exact Finset.dvd_prod_of_mem _ hqmem
    have hqle : 2 * m.factorization q + 1 ≤ 5 := Nat.le_of_dvd (by decide) hqdvd
    have hqfac : m.factorization q = 2 := by
      have : 2 * m.factorization q + 1 = 5 := by
        have hge : 3 ≤ 2 * m.factorization q + 1 := by omega
        interval_cases h : 2 * m.factorization q + 1 <;> simp_all
      omega
    have honly : ∀ r ∈ m.primeFactors.erase 2, r = q := by
      intro r hr
      by_contra hrq
      have hsub : ({q, r} : Finset ℕ) ⊆ m.primeFactors.erase 2 := by
        intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl <;> assumption
      have hle := Finset.prod_le_prod_of_subset_of_one_le' (f := fun s => 2 * m.factorization s + 1) hsub (fun _ _ _ => by omega)
      rw [Finset.prod_pair (Ne.symm hrq), hprod5, hqfac] at hle
      have hrpf : r ∈ m.primeFactors := (Finset.mem_erase.mp hr).2
      have hrpos : 1 ≤ m.factorization r :=
        Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hrpf) hm
          (Nat.dvd_of_mem_primeFactors hrpf)
      nlinarith
    have hpf : m.primeFactors = {2, q} := by
      ext r
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hr
        by_cases hr2 : r = 2
        · left; exact hr2
        · right; exact honly r (Finset.mem_erase.mpr ⟨hr2, hr⟩)
      · rintro (rfl | rfl)
        · exact h2mem
        · exact hqpf
    refine ⟨q, hqprime, hq2, Or.inl ?_⟩
    conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hm]
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_pair hq2.symm, h1, hqfac]
    ring

theorem OMA.solution : OMA.R_oeis_a090483_R1.H1 := by
  intro p hp hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  by_cases hp2 : p = 2
  · subst hp2; have : tau (2 - 1) + tau (2 + 1) = 3 := by decide
    omega
  by_cases hp3 : p = 3
  · subst hp3; have : tau (3 - 1) + tau (3 + 1) = 5 := by decide
    omega
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    have h4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
    omega
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have h2m1 : 2 ∣ p - 1 := by obtain ⟨k, hk⟩ := hpodd; exact ⟨k, by omega⟩
  have h2p1 : 2 ∣ p + 1 := by obtain ⟨k, hk⟩ := hpodd; exact ⟨k + 1, by omega⟩
  have htau1 : 3 ≤ tau (p - 1) := tau_ge_three_of_even_ge_four h2m1 (by omega)
  have htau2 : 4 ≤ tau (p + 1) := tau_ge_four_of_even_ge_six h2p1 (by omega)
  have hsum : tau (p - 1) + tau (p + 1) = 9 ∨ tau (p - 1) + tau (p + 1) = 15 ∨
      tau (p - 1) + tau (p + 1) = 19 := by
    rcases hmem with h | h | h | h | h | h | h <;> omega
  have hodd_sum : Odd (tau (p - 1) + tau (p + 1)) := by
    rcases hsum with h | h | h <;> rw [h] <;> decide
  have hnot_sq_p1 : ¬ IsSquare (p + 1) := by
    rintro ⟨k, hk⟩
    have hk3 : 3 ≤ k := by nlinarith
    have hfac : p = (k - 1) * (k + 1) := by
      have hk1 : 1 ≤ k := by omega
      zify [hk1] at hk ⊢
      nlinarith
    have hdvd : (k - 1) ∣ p := ⟨k + 1, hfac⟩
    rcases hp.eq_one_or_self_of_dvd (k - 1) hdvd with h1 | hself
    · omega
    · nlinarith
  have heven_p1 : Even (tau (p + 1)) := by
    rw [← Nat.not_odd_iff_even]
    intro hodd
    exact hnot_sq_p1 ((odd_tau_iff_isSquare (p + 1) (by omega)).mp hodd)
  have hodd_m1 : Odd (tau (p - 1)) := by
    by_contra hnot
    have hev : Even (tau (p - 1)) := Nat.not_odd_iff_even.mp hnot
    exact Nat.not_even_iff_odd.mpr hodd_sum (hev.add heven_p1)
  have hsq_m1 : IsSquare (p - 1) := (odd_tau_iff_isSquare (p - 1) (by omega)).mp hodd_m1
  obtain ⟨m, hm_eq⟩ := hsq_m1
  have hm_sq : p - 1 = m ^ 2 := by rw [sq]; exact hm_eq
  have hp_eq : p = m ^ 2 + 1 := by omega
  have hm_ne : m ≠ 0 := by intro h0; subst h0; omega
  have hm_even : 2 ∣ m := by
    have h2sq : 2 ∣ m ^ 2 := by rw [← hm_sq]; exact h2m1
    exact Nat.prime_two.dvd_of_dvd_pow h2sq
  obtain ⟨k, rfl⟩ := hm_even
  have hk_ne : k ≠ 0 := by omega
  have hp1_eq : p + 1 = 2 * (2 * k ^ 2 + 1) := by
    have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  have hcop : Nat.Coprime 2 (2 * k ^ 2 + 1) := by
    rw [Nat.coprime_two_left]
    exact ⟨k ^ 2, rfl⟩
  have htau_p1_eq : tau (p + 1) = 2 * tau (2 * k ^ 2 + 1) := by
    rw [hp1_eq, tau_mul_coprime hcop]
    have htau2_val : tau 2 = 2 := by decide
    rw [htau2_val]
  have htau_m1_eq : tau (p - 1) = tau ((2 * k) ^ 2) := by rw [hm_sq]
  have htau_m1_le : tau ((2 * k) ^ 2) ≤ 15 := by omega
  have htau_m1_odd : Odd (tau ((2 * k) ^ 2)) := by rw [← htau_m1_eq]; exact hodd_m1
  have htau_m1_ge : 3 ≤ tau ((2 * k) ^ 2) := by omega
  have hcases_m1 : tau ((2 * k) ^ 2) = 3 ∨ tau ((2 * k) ^ 2) = 5 ∨ tau ((2 * k) ^ 2) = 7 ∨
      tau ((2 * k) ^ 2) = 9 ∨ tau ((2 * k) ^ 2) = 11 ∨ tau ((2 * k) ^ 2) = 13 ∨
      tau ((2 * k) ^ 2) = 15 := by
    obtain ⟨t, ht⟩ := htau_m1_odd
    omega
  rcases hcases_m1 with h3 | h5 | h7 | h9 | h11 | h13 | h15
  · have h2k : 2 * k = 2 := even_tau_sq_prime_eq hm_ne (dvd_mul_right 2 k) (by decide) (by decide) h3
    have hpval : p = 5 := by rw [hp_eq, h2k]; norm_num
    subst hpval
    have : tau (5 - 1) + tau (5 + 1) = 7 := by decide
    omega
  · have h2k : 2 * k = 4 := even_tau_sq_prime_eq hm_ne (dvd_mul_right 2 k) (by decide) (by decide) h5
    have hpval : p = 17 := by rw [hp_eq, h2k]; norm_num
    subst hpval
    have : tau (17 - 1) + tau (17 + 1) = 11 := by decide
    omega
  · have h2k : 2 * k = 8 := even_tau_sq_prime_eq hm_ne (dvd_mul_right 2 k) (by decide) (by decide) h7
    have hpval : p = 65 := by rw [hp_eq, h2k]; norm_num
    subst hpval
    exact Nat.not_prime_mul (a := 5) (b := 13) (by omega) (by omega) (by simpa using hp)
  · rcases even_tau_sq_nine hm_ne (dvd_mul_right 2 k) h9 with h16 | ⟨q, hqprime, hq2, h2q⟩
    · have hpval : p = 257 := by rw [hp_eq, h16]; norm_num
      subst hpval
      have ht256 : tau 256 = 9 := by
        have h : 256 = 2 ^ 8 := by norm_num
        rw [h, tau_eq_prod_primeFactors _ (by norm_num)]
        rw [Nat.primeFactors_pow 2 (by decide), Nat.Prime.primeFactors Nat.prime_two, Finset.prod_singleton]
        rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self Nat.prime_two]
        norm_num
      have ht258 : tau 258 = 8 := by
        have h1 : tau (2 * 129) = tau 2 * tau 129 := tau_mul_coprime (by decide)
        have h2 : tau (3 * 43) = tau 3 * tau 43 := tau_mul_coprime (by decide)
        have ht2 : tau 2 = 2 := by decide
        have ht3 : tau 3 = 2 := by decide
        have ht43 : tau 43 = 2 := by
          rw [tau_eq_prod_primeFactors 43 (by decide)]
          have hp43 : Nat.Prime 43 := by norm_num
          rw [hp43.primeFactors, Finset.prod_singleton, hp43.factorization_self]
        change tau (2 * 129) = 8
        rw [h1, ht2]
        have : 129 = 3 * 43 := by norm_num
        rw [this, h2, ht3, ht43]
      change tau 256 + tau 258 = 9 ∨ tau 256 + tau 258 = 15 ∨ tau 256 + tau 258 = 19 at hsum
      omega
    · have hk_eq : k = q := by omega
      rw [hk_eq] at htau_p1_eq
      have hq_odd : Odd q := hqprime.odd_of_ne_two hq2
      have htau_inner : tau (2 * q ^ 2 + 1) = 3 ∨ tau (2 * q ^ 2 + 1) = 5 := by omega
      rcases htau_inner with ht3 | ht5
      · obtain ⟨r, hrprime, hreq⟩ := eq_prime_pow_of_tau_eq_prime (Nat.add_one_ne_zero _) (by decide : Nat.Prime 3) ht3
        by_cases hq3 : q = 3
        · subst hq3
          have hr2 : r ^ 2 = 19 := by simpa using hreq.symm
          have hr5 : r < 5 := by nlinarith
          interval_cases r <;> omega
        · have h3dvd : 3 ∣ 2 * q ^ 2 + 1 := by
            have hmod : q % 3 = 1 ∨ q % 3 = 2 := by
              have hnd : ¬ 3 ∣ q := fun hd => hq3 ((Nat.prime_dvd_prime_iff_eq (by decide) hqprime).mp hd).symm
              omega
            have hdiv := Nat.div_add_mod q 3
            rcases hmod with hm1 | hm2
            · rw [hm1] at hdiv
              exact ⟨6 * (q / 3) ^ 2 + 4 * (q / 3) + 1, by clear * - hdiv; nlinarith⟩
            · rw [hm2] at hdiv
              exact ⟨6 * (q / 3) ^ 2 + 8 * (q / 3) + 3, by clear * - hdiv; nlinarith⟩
          have h3r : 3 ∣ r := (by decide : Nat.Prime 3).dvd_of_dvd_pow (hreq ▸ h3dvd)
          have hr3 : r = 3 := ((Nat.prime_dvd_prime_iff_eq (by decide) hrprime).mp h3r).symm
          subst hr3
          have : q ^ 2 = 4 := by norm_num at hreq; omega
          have : q = 2 := by nlinarith
          exact hq2 this
      · obtain ⟨r, hrprime, hreq⟩ := eq_prime_pow_of_tau_eq_prime (Nat.add_one_ne_zero _) (by decide : Nat.Prime 5) ht5
        have hr_ne2 : r ≠ 2 := by
          intro h2; subst h2; omega
        have hr_odd : Odd r := hrprime.odd_of_ne_two hr_ne2
        obtain ⟨u, rfl⟩ := hr_odd
        have hmod8 : (2 * u + 1) ^ 4 % 8 = 1 := by
          have : (2 * u + 1) ^ 4 = 8 * (2 * u ^ 4 + 4 * u ^ 3 + 3 * u ^ 2 + u) + 1 := by ring
          omega
        obtain ⟨v, rfl⟩ := hq_odd
        have hmod8' : (2 * (2 * v + 1) ^ 2 + 1) % 8 = 3 := by
          have : 2 * (2 * v + 1) ^ 2 + 1 = 8 * (v ^ 2 + v) + 3 := by ring
          omega
        have hreq' : 2 * (2 * v + 1) ^ 2 + 1 = (2 * u + 1) ^ 4 := by simpa using hreq
        rw [hreq'] at hmod8'
        exact absurd (hmod8'.symm.trans hmod8) (by decide)
  · have h2k : 2 * k = 32 := even_tau_sq_prime_eq hm_ne (dvd_mul_right 2 k) (by decide) (by decide) h11
    have hpval : p = 1025 := by rw [hp_eq, h2k]; norm_num
    subst hpval
    exact Nat.not_prime_mul (a := 5) (b := 205) (by omega) (by omega) (by simpa using hp)
  · have h2k : 2 * k = 64 := even_tau_sq_prime_eq hm_ne (dvd_mul_right 2 k) (by decide) (by decide) h13
    have hpval : p = 4097 := by rw [hp_eq, h2k]; norm_num
    subst hpval
    exact Nat.not_prime_mul (a := 17) (b := 241) (by omega) (by omega) (by simpa using hp)
  · have htau_inner : tau (2 * k ^ 2 + 1) = 2 := by omega
    obtain ⟨r, hrprime, hreq⟩ := eq_prime_pow_of_tau_eq_prime (Nat.add_one_ne_zero _) (by decide : Nat.Prime 2) htau_inner
    have hprime_inner : (2 * k ^ 2 + 1).Prime := by
      rw [hreq, pow_one]; exact hrprime
    rcases even_tau_sq_fifteen hm_ne (dvd_mul_right 2 k) h15 with h128 | ⟨q, hqprime, hq2, hqcases⟩
    · have hpval : p = 16385 := by rw [hp_eq, h128]; norm_num
      subst hpval
      exact Nat.not_prime_mul (a := 5) (b := 3277) (by omega) (by omega) (by simpa using hp)
    · by_cases hq3 : q = 3
      · subst hq3
        rcases hqcases with h18 | h12
        · have hpval : p = 325 := by rw [hp_eq, h18]; norm_num
          subst hpval; exact Nat.not_prime_mul (a := 5) (b := 65) (by omega) (by omega) (by simpa using hp)
        · have hpval : p = 145 := by rw [hp_eq, h12]; norm_num
          subst hpval; exact Nat.not_prime_mul (a := 5) (b := 29) (by omega) (by omega) (by simpa using hp)
      · have h3ndq : ¬ 3 ∣ q := fun hd => hq3 ((Nat.prime_dvd_prime_iff_eq (by decide) hqprime).mp hd).symm
        have h3ndk : ¬ 3 ∣ k := by
          rcases hqcases with hq1 | hq2'
          · have hk_eq : k = q ^ 2 := by omega
            rw [hk_eq]
            intro hd
            exact h3ndq ((by decide : Nat.Prime 3).dvd_of_dvd_pow hd)
          · have hk_eq : k = 2 * q := by omega
            rw [hk_eq]
            intro hd
            rcases (by decide : Nat.Prime 3).dvd_mul.mp hd with h32 | h3q
            · omega
            · exact h3ndq h3q
        have h3dvd : 3 ∣ 2 * k ^ 2 + 1 := by
          have hmod : k % 3 = 1 ∨ k % 3 = 2 := by clear * - h3ndk; omega
          have hdiv := Nat.div_add_mod k 3
          rcases hmod with hm1 | hm2
          · rw [hm1] at hdiv
            exact ⟨6 * (k / 3) ^ 2 + 4 * (k / 3) + 1, by clear * - hdiv; nlinarith⟩
          · rw [hm2] at hdiv
            exact ⟨6 * (k / 3) ^ 2 + 8 * (k / 3) + 3, by clear * - hdiv; nlinarith⟩
        have heq3 : 2 * k ^ 2 + 1 = 3 :=
          ((Nat.prime_dvd_prime_iff_eq (by decide) hprime_inner).mp h3dvd).symm
        have hk1 : k = 1 := by clear * - heq3; nlinarith
        have hq_ge : 3 ≤ q := by have := hqprime.two_le; omega
        clear * - hk1 hq_ge hqcases
        rcases hqcases with hq1 | hq2' <;> nlinarith
