import OMAStatements.S_oeis_a377992
import Mathlib

namespace OMA.A377992Proof

open OMA.S_oeis_a377992

/-- Each term of `D x` is divisible by `p^(k-1)` when `p^k ∣ x`, and the terms with `q ≠ p` by `p^k`. -/
lemma term_dvd {x p q k : ℕ} (hx : x ≠ 0) (hp : p.Prime) (hq : q ∈ x.primeFactors) (hk : p ^ k ∣ x)
    (hqp : q ≠ p) : p ^ k ∣ (x / q) * x.factorization q := by
  apply Dvd.dvd.mul_right
  have hqprime := Nat.prime_of_mem_primeFactors hq
  have hqd := Nat.dvd_of_mem_primeFactors hq
  have hcop : Nat.Coprime (p ^ k) q :=
    Nat.Coprime.pow_left k ((Nat.coprime_primes hp hqprime).mpr (Ne.symm hqp))
  obtain ⟨m, hm⟩ := hqd
  have : x / q = m := by rw [hm, Nat.mul_div_cancel_left _ hqprime.pos]
  rw [this]
  rw [hm] at hk
  exact hcop.dvd_of_dvd_mul_left hk

lemma D_dvd {x p k : ℕ} (hx : x ≠ 0) (hp : p.Prime) (hk : p ^ (k + 1) ∣ x) : p ^ k ∣ D x := by
  unfold D
  apply Finset.dvd_sum
  intro q hq
  by_cases hqp : q = p
  · subst hqp
    apply Dvd.dvd.mul_right
    obtain ⟨m, hm⟩ := hk
    have : x / q = q ^ k * m := by
      rw [hm, pow_succ]
      rw [show q ^ k * q * m = q * (q ^ k * m) by ring, Nat.mul_div_cancel_left _ hp.pos]
    rw [this]
    exact dvd_mul_right _ _
  · exact (pow_dvd_pow p (Nat.le_succ k)).trans (term_dvd hx hp hq hk hqp)

/-- If `p^p ∣ x` then `p^p ∣ D x`. -/
lemma D_dvd_pp {x p : ℕ} (hx : x ≠ 0) (hp : p.Prime) (hk : p ^ p ∣ x) : p ^ p ∣ D x := by
  unfold D
  apply Finset.dvd_sum
  intro q hq
  by_cases hqp : q = p
  · subst hqp
    have hv : q ≤ x.factorization q := (hp.pow_dvd_iff_le_factorization hx).mp hk
    obtain ⟨m, hm⟩ : q ^ x.factorization q ∣ x := Nat.ordProj_dvd x q
    have hxq : x / q = q ^ (x.factorization q - 1) * m := by
      conv_lhs => rw [hm]
      have h2 := hp.two_le
      obtain ⟨v, hv'⟩ : ∃ v, x.factorization q = v + 1 := ⟨x.factorization q - 1, by omega⟩
      rw [hv', pow_succ, show q ^ v * q * m = q * (q ^ v * m) by ring,
        Nat.mul_div_cancel_left _ hp.pos, Nat.add_sub_cancel]
    rw [hxq]
    rcases Nat.lt_or_ge q (x.factorization q) with hlt | hge
    · apply Dvd.dvd.mul_right
      exact (pow_dvd_pow q (by omega)).trans (dvd_mul_right _ _)
    · have he : x.factorization q = q := le_antisymm hge hv
      rw [he]
      have : q ^ (q - 1) * m * q = q ^ q * m := by
        obtain ⟨u, hu⟩ : ∃ u, q = u + 1 := ⟨q - 1, by have := hp.two_le; omega⟩
        rw [hu, Nat.add_sub_cancel, pow_succ]; ring
      rw [this]
      exact dvd_mul_right _ _
  · exact term_dvd hx hp hq hk hqp

lemma prime_prime (i : ℕ) : (prime i).Prime := Nat.prime_nth_prime _

lemma prime_inj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : prime i = prime j) : i = j := by
  unfold prime at h
  have := (Nat.nth_injective Nat.infinite_setOfPred_prime) h
  omega

/-- `P n = ∏_{i=1..n} prime i`. -/
noncomputable def P (n : ℕ) : ℕ := ∏ i ∈ Finset.Icc 1 n, prime i

/-- `P n / prime i = ∏_{k ≠ i} prime k`. -/
lemma P_div (n i : ℕ) (hi : i ∈ Finset.Icc 1 n) :
    P n / prime i = ∏ k ∈ (Finset.Icc 1 n).erase i, prime k := by
  unfold P
  rw [← Finset.mul_prod_erase _ _ hi, Nat.mul_div_cancel_left _ (prime_prime i).pos]

lemma dvd_P_div {n i j : ℕ} (hi : i ∈ Finset.Icc 1 n) (hj : j ∈ Finset.Icc 1 n) (hij : i ≠ j) :
    prime j ∣ P n / prime i := by
  rw [P_div n i hi]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩)

lemma not_dvd_P_div {n j : ℕ} (hj : j ∈ Finset.Icc 1 n) : ¬ prime j ∣ P n / prime j := by
  rw [P_div n j hj]
  intro h
  obtain ⟨k, hk, hdk⟩ := (Prime.dvd_finset_prod_iff (prime_prime j).prime _).mp h
  have hk' := Finset.mem_erase.mp hk
  have := (Nat.prime_dvd_prime_iff_eq (prime_prime j) (prime_prime k)).mp hdk
  have hk1 := (Finset.mem_Icc.mp hk'.2).1
  have hj1 := (Finset.mem_Icc.mp hj).1
  exact hk'.1 (prime_inj hk1 hj1 this.symm)

/-- `N n = Σ_{i=1..n} P n / prime i`. -/
noncomputable def Nn (n : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 n, P n / prime i

lemma not_dvd_N {n j : ℕ} (hj : j ∈ Finset.Icc 1 n) : ¬ prime j ∣ Nn n := by
  intro h
  unfold Nn at h
  rw [← Finset.add_sum_erase _ _ hj] at h
  have hrest : prime j ∣ ∑ i ∈ (Finset.Icc 1 n).erase j, P n / prime i :=
    Finset.dvd_sum (fun i hi => dvd_P_div (Finset.mem_erase.mp hi).2 hj (Finset.mem_erase.mp hi).1)
  exact not_dvd_P_div hj ((Nat.dvd_add_left hrest).mp h)

lemma coprime_N_P (n : ℕ) : Nat.Coprime (Nn n) (P n) := by
  unfold P
  apply Nat.Coprime.prod_right
  intro j hj
  exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (prime_prime j)).mpr (not_dvd_N hj)))

lemma P_pos (n : ℕ) : 0 < P n := Finset.prod_pos (fun i _ => (prime_prime i).pos)

lemma A_eq (n : ℕ) : A024451 n = Nn n := by
  unfold A024451
  have hsum : (∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / prime i) = ((Nn n : ℤ) : ℚ) / ((P n : ℤ) : ℚ) := by
    push_cast
    unfold Nn
    rw [Nat.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    have hd : prime i ∣ P n := Finset.dvd_prod_of_mem _ hi
    rw [Nat.cast_div hd (by exact_mod_cast (prime_prime i).ne_zero)]
    have h1 : ((prime i : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (prime_prime i).ne_zero
    have h2 : ((P n : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (P_pos n).ne'
    field_simp
  rw [hsum, Rat.num_div_eq_of_coprime (by exact_mod_cast P_pos n)]
  · simp
  · simpa using coprime_N_P n

lemma prime_mono {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : prime i ≤ prime j := by
  unfold prime
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)

lemma N_pos (n : ℕ) (hn : 1 ≤ n) : 0 < Nn n := by
  unfold Nn
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  have hpos : 0 < P n / prime 1 := by
    rw [P_div n 1 h1]
    exact Finset.prod_pos (fun i _ => (prime_prime i).pos)
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun i => P n / prime i)
    (fun _ _ => Nat.zero_le _) h1)

lemma N_lt (n : ℕ) (hn : 1 ≤ n) {p : ℕ} (hp : p.Prime) (hlt : prime n < p) : Nn n < p ^ p := by
  have hcard : (Finset.Icc 1 n).card = n := by simp
  have hN : Nn n ≤ n * P n := by
    unfold Nn
    calc ∑ i ∈ Finset.Icc 1 n, P n / prime i ≤ ∑ _i ∈ Finset.Icc 1 n, P n :=
          Finset.sum_le_sum (fun i _ => Nat.div_le_self _ _)
      _ = n * P n := by rw [Finset.sum_const, hcard, smul_eq_mul]
  have hP : P n ≤ prime n ^ n := by
    unfold P
    calc ∏ i ∈ Finset.Icc 1 n, prime i ≤ ∏ _i ∈ Finset.Icc 1 n, prime n :=
          Finset.prod_le_prod' (fun i hi => prime_mono (Finset.mem_Icc.mp hi).1
            (Finset.mem_Icc.mp hi).2)
      _ = prime n ^ n := by rw [Finset.prod_const, hcard]
  have hpn : n + 1 ≤ prime n := by
    have := Nat.add_two_le_nth_prime (n - 1)
    unfold prime; omega
  have h1 : prime n ^ n < p ^ n := Nat.pow_lt_pow_left hlt (by omega)
  calc Nn n ≤ n * P n := hN
    _ ≤ n * prime n ^ n := Nat.mul_le_mul_left _ hP
    _ < p * p ^ n := by
        have hpn' : 0 < p ^ n := pow_pos hp.pos n
        calc n * prime n ^ n ≤ n * p ^ n := Nat.mul_le_mul_left _ h1.le
          _ < p * p ^ n := Nat.mul_lt_mul_of_pos_right (by omega) hpn'
    _ = p ^ (n + 1) := by ring
    _ ≤ p ^ p := Nat.pow_le_pow_right hp.pos (by omega)

lemma A_not_pp (n : ℕ) (hn : 1 ≤ n) {p : ℕ} (hp : p.Prime) : ¬ p ^ p ∣ A024451 n := by
  rw [A_eq]
  have hc : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hp
  rcases Nat.lt_or_ge (Nat.count Nat.Prime p) n with hi | hi
  · have hmem : Nat.count Nat.Prime p + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hi⟩
    have hpe : prime (Nat.count Nat.Prime p + 1) = p := by simp [prime, hc]
    intro h
    apply not_dvd_N hmem
    rw [hpe]
    exact (dvd_pow_self p hp.ne_zero).trans h
  · have hlt : prime n < p := by
      rw [← hc]
      unfold prime
      exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
    intro h
    have := Nat.le_of_dvd (N_pos n hn) h
    have := N_lt n hn hp hlt
    omega

theorem main_proof :
    (∀ n, 1 ≤ n → ∀ p, p.Prime → ¬ p ^ p ∣ A024451 n) ∧
    (∀ n, 2 ≤ n → ∀ x, D x = A024451 n → ∀ p, p.Prime → ¬ p ^ p ∣ x) ∧
    ((∀ n, 1 ≤ n → Squarefree (A024451 n)) →
      ∀ n, 2 ≤ n → ∀ x, D x = A024451 n → ∀ p, p.Prime → ¬ p ^ 3 ∣ x) := by
  have hx0 : ∀ n, 2 ≤ n → ∀ x, D x = A024451 n → x ≠ 0 := by
    intro n hn x hx h0
    subst h0
    have : D 0 = 0 := by simp [D]
    rw [this, A_eq] at hx
    have := N_pos n (by omega)
    omega
  refine ⟨fun n hn p hp => A_not_pp n hn hp, ?_, ?_⟩
  · intro n hn x hx p hp h
    exact A_not_pp n (by omega) hp (hx ▸ D_dvd_pp (hx0 n hn x hx) hp h)
  · intro hsq n hn x hx p hp h
    have h2 : p ^ 2 ∣ A024451 n := hx ▸ D_dvd (hx0 n hn x hx) hp (k := 2) h
    have := Nat.isUnit_iff.mp (hsq n (by omega) p (by rwa [sq] at h2))
    have := hp.two_le
    omega

end OMA.A377992Proof

open OMA.A377992Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a377992.main := main_proof
