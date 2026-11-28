import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1.H1

Hypothesis H1 of reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1` (the exponent sieve):
if `n` is unitary perfect, `11` is its only repeated odd prime, `e = v_11(n)` is `2 mod 4` and `13 ∤ n`, then
no `k` in `3, 5, 7, 11, 13, 17, 19, 23` divides `e / 2`.

Library lemmas used (not reproved here): the balance equation `prod_eq_two_mul` of reduction
`Erdos1052.erdos_1052.R1` (@adammcarter), `simple_of_unique_repeated` of reduction `...R1.H2.R1.H1.R1.H2.R1`,
and `zmod_ne_one` of reduction `...R1.H2.R1.H1.R1`; the Lucas certificates follow the layout of the
certificates in those reductions.

Proof. `e / 2` is odd, so `k ∣ e / 2` gives `11 ^ (2 k) + 1 ∣ 11 ^ e + 1 ∣ 2 n` (balance equation). Every odd
prime `q ≠ 11` dividing `2 n` is a simple prime of `n`, so `q + 1 ∣ 2 n` (`chain`), and for two such primes
`(p + 1) (q + 1) ∣ 2 n` (`pair`). No odd prime `r ≠ 11` has `r ^ 2 ∣ 2 n` (`nosq`). Certificates:
* `k = 3`: `13 ∣ 11 ^ 6 + 1`.
* `k = 5`: `212601841 ∣ 11 ^ 10 + 1`, `149 ∣ 212601842`, `5 ^ 2 ∣ 150`.
* `k = 7`: `29 ∣ 11 ^ 14 + 1`, `5 ∣ 30`, `3 ^ 2 ∣ 6 * 30`.
* `k = 11`: `251857 ∣ 11 ^ 22 + 1`, `125929 ∣ 251858`, `7 ^ 2 ∣ 125930`.
* `k = 13`: `C = (11 ^ 26 + 1) / 122` is prime, `929 ∣ C + 1`, `5 ∣ 930`, `3 ^ 2 ∣ 6 * 930`.
* `k = 17`: `137 ∣ 11 ^ 34 + 1`, `23 ∣ 138`, `3 ^ 2 ∣ 24 * 138`.
* `k = 19`: `1990415149 ∣ 11 ^ 38 + 1`, `5 ^ 2 ∣ 1990415150`.
* `k = 23`: `201757 ∣ 11 ^ 46 + 1`, `359 ∣ 201758`, `3 ^ 2 ∣ 360`.
The six primes above `1000` are certified by Lucas' test.
-/

namespace OMA.P_Erdos1052_sieve11

theorem odd_dvd {n d : ℕ} (hd : d ∣ 2 * n) (hc : Nat.Coprime d 2) : d ∣ n :=
  hc.dvd_of_dvd_mul_left hd

theorem mem_pf {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ 2 * n) :
    q ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hq, odd_dvd hd ((Nat.coprime_primes hq Nat.prime_two).mpr hq2), hn⟩

theorem fact_one {n q : ℕ} (hn : n ≠ 0) (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2) (hq11 : q ≠ 11) : n.factorization q = 1 :=
  (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn hu).2 q hq hq2 hq11

theorem dvd11 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) : 11 ^ n.factorization 11 + 1 ∣ 2 * n := by
  have hn := h.2.ne'
  have h11 : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn hu).1, hn⟩
  have := Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) h11
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h, Nat.add_comm] at this
  exact this

theorem chain {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11) (hd : q ∣ 2 * n) : q + 1 ∣ 2 * n := by
  have hn := h.2.ne'
  have hm := mem_pf hn hq hq2 hd
  have := Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hm
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h, fact_one hn hu hm hq2 hq11, pow_one,
    Nat.add_comm] at this
  exact this

theorem pair {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11)
    (hpq : p ≠ q) (hpd : p ∣ 2 * n) (hqd : q ∣ 2 * n) : (p + 1) * (q + 1) ∣ 2 * n := by
  have hn := h.2.ne'
  have hpm := mem_pf hn hp hp2 hpd
  have hqm := mem_pf hn hq hq2 hqd
  have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hpm
    · rw [Finset.mem_singleton.mp hx]
      exact hqm
  have := Finset.prod_dvd_prod_of_subset _ _ (fun r => 1 + r ^ n.factorization r) hsub
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h, Finset.prod_pair hpq,
    fact_one hn hu hpm hp2 hp11, fact_one hn hu hqm hq2 hq11, pow_one, pow_one,
    Nat.add_comm 1 p, Nat.add_comm 1 q] at this
  exact this

theorem nosq {n r : ℕ} (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr11 : r ≠ 11) (hd : r ^ 2 ∣ 2 * n) : False :=
  hr11 ((hu r).mp ⟨hr, hr2,
    odd_dvd hd (Nat.Coprime.pow_left 2 ((Nat.coprime_primes hr Nat.prime_two).mpr hr2))⟩)

theorem pow_dvd {e k : ℕ} (he : e % 4 = 2) (hk : k ∣ e / 2) : 11 ^ (2 * k) + 1 ∣ 11 ^ e + 1 := by
  obtain ⟨j, hj⟩ := hk
  have hjodd : Odd j := by
    rcases Nat.even_or_odd j with ⟨t, ht⟩ | h
    · exfalso
      have h2 : e / 2 = 2 * (k * t) := by
        rw [hj, ht]
        ring
      omega
    · exact h
  have he2 : e = 2 * (e / 2) := by omega
  have he3 : e = 2 * k * j := by
    rw [Nat.mul_assoc, ← hj]
    exact he2
  rw [he3, pow_mul 11 (2 * k) j]
  have := Odd.nat_add_dvd_pow_add_pow (11 ^ (2 * k)) 1 hjodd
  rwa [one_pow] at this

theorem prime_251857 : Nat.Prime 251857 := by
  refine lucas_primality 251857 (13 : ZMod 251857) ?_ (fun q hq hd => ?_)
  · rw [show 251857 - 1 = 251856 from by norm_num]
    reduce_mod_char
  · have e : 251857 - 1 = [2 ^ 4, 3 ^ 3, 11 ^ 1, 53 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (251857 - 1) / 2 = 125928 from by norm_num]
      have h2 : (13 : ZMod 251857) ^ 125928 = ((251856 : ℕ) : ZMod 251857) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (251857 - 1) / 3 = 83952 from by norm_num]
      have h2 : (13 : ZMod 251857) ^ 83952 = ((212941 : ℕ) : ZMod 251857) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (251857 - 1) / 11 = 22896 from by norm_num]
      have h2 : (13 : ZMod 251857) ^ 22896 = ((28574 : ℕ) : ZMod 251857) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (251857 - 1) / 53 = 4752 from by norm_num]
      have h2 : (13 : ZMod 251857) ^ 4752 = ((247630 : ℕ) : ZMod 251857) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_125929 : Nat.Prime 125929 := by
  refine lucas_primality 125929 (13 : ZMod 125929) ?_ (fun q hq hd => ?_)
  · rw [show 125929 - 1 = 125928 from by norm_num]
    reduce_mod_char
  · have e : 125929 - 1 = [2 ^ 3, 3 ^ 3, 11 ^ 1, 53 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (125929 - 1) / 2 = 62964 from by norm_num]
      have h2 : (13 : ZMod 125929) ^ 62964 = ((125928 : ℕ) : ZMod 125929) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (125929 - 1) / 3 = 41976 from by norm_num]
      have h2 : (13 : ZMod 125929) ^ 41976 = ((4092 : ℕ) : ZMod 125929) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (125929 - 1) / 11 = 11448 from by norm_num]
      have h2 : (13 : ZMod 125929) ^ 11448 = ((45908 : ℕ) : ZMod 125929) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (125929 - 1) / 53 = 2376 from by norm_num]
      have h2 : (13 : ZMod 125929) ^ 2376 = ((122854 : ℕ) : ZMod 125929) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_201757 : Nat.Prime 201757 := by
  refine lucas_primality 201757 (5 : ZMod 201757) ?_ (fun q hq hd => ?_)
  · rw [show 201757 - 1 = 201756 from by norm_num]
    reduce_mod_char
  · have e : 201757 - 1 = [2 ^ 2, 3 ^ 1, 17 ^ 1, 23 ^ 1, 43 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (201757 - 1) / 2 = 100878 from by norm_num]
      have h2 : (5 : ZMod 201757) ^ 100878 = ((201756 : ℕ) : ZMod 201757) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (201757 - 1) / 3 = 67252 from by norm_num]
      have h2 : (5 : ZMod 201757) ^ 67252 = ((22237 : ℕ) : ZMod 201757) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (201757 - 1) / 17 = 11868 from by norm_num]
      have h2 : (5 : ZMod 201757) ^ 11868 = ((194913 : ℕ) : ZMod 201757) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (201757 - 1) / 23 = 8772 from by norm_num]
      have h2 : (5 : ZMod 201757) ^ 8772 = ((76701 : ℕ) : ZMod 201757) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (201757 - 1) / 43 = 4692 from by norm_num]
      have h2 : (5 : ZMod 201757) ^ 4692 = ((16326 : ℕ) : ZMod 201757) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_212601841 : Nat.Prime 212601841 := by
  refine lucas_primality 212601841 (34 : ZMod 212601841) ?_ (fun q hq hd => ?_)
  · rw [show 212601841 - 1 = 212601840 from by norm_num]
    reduce_mod_char
  · have e : 212601841 - 1 = [2 ^ 4, 3 ^ 1, 5 ^ 1, 11 ^ 2, 7321 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (212601841 - 1) / 2 = 106300920 from by norm_num]
      have h2 : (34 : ZMod 212601841) ^ 106300920 = ((212601840 : ℕ) : ZMod 212601841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (212601841 - 1) / 3 = 70867280 from by norm_num]
      have h2 : (34 : ZMod 212601841) ^ 70867280 = ((112283286 : ℕ) : ZMod 212601841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (212601841 - 1) / 5 = 42520368 from by norm_num]
      have h2 : (34 : ZMod 212601841) ^ 42520368 = ((1757040 : ℕ) : ZMod 212601841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (212601841 - 1) / 11 = 19327440 from by norm_num]
      have h2 : (34 : ZMod 212601841) ^ 19327440 = ((11021153 : ℕ) : ZMod 212601841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (212601841 - 1) / 7321 = 29040 from by norm_num]
      have h2 : (34 : ZMod 212601841) ^ 29040 = ((82352422 : ℕ) : ZMod 212601841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_1990415149 : Nat.Prime 1990415149 := by
  refine lucas_primality 1990415149 (2 : ZMod 1990415149) ?_ (fun q hq hd => ?_)
  · rw [show 1990415149 - 1 = 1990415148 from by norm_num]
    reduce_mod_char
  · have e : 1990415149 - 1 = [2 ^ 2, 3 ^ 1, 17 ^ 1, 19 ^ 1, 37 ^ 1, 13879 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1990415149 - 1) / 2 = 995207574 from by norm_num]
      have h2 : (2 : ZMod 1990415149) ^ 995207574 = ((1990415148 : ℕ) : ZMod 1990415149) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1990415149 - 1) / 3 = 663471716 from by norm_num]
      have h2 : (2 : ZMod 1990415149) ^ 663471716 = ((1808661697 : ℕ) : ZMod 1990415149) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1990415149 - 1) / 17 = 117083244 from by norm_num]
      have h2 : (2 : ZMod 1990415149) ^ 117083244 = ((1355872713 : ℕ) : ZMod 1990415149) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1990415149 - 1) / 19 = 104758692 from by norm_num]
      have h2 : (2 : ZMod 1990415149) ^ 104758692 = ((1294032849 : ℕ) : ZMod 1990415149) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1990415149 - 1) / 37 = 53795004 from by norm_num]
      have h2 : (2 : ZMod 1990415149) ^ 53795004 = ((644719483 : ℕ) : ZMod 1990415149) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1990415149 - 1) / 13879 = 143412 from by norm_num]
      have h2 : (2 : ZMod 1990415149) ^ 143412 = ((1794969346 : ℕ) : ZMod 1990415149) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_9768997162071483134919121 : Nat.Prime 9768997162071483134919121 := by
  refine lucas_primality 9768997162071483134919121 (47 : ZMod 9768997162071483134919121) ?_ (fun q hq hd => ?_)
  · rw [show 9768997162071483134919121 - 1 = 9768997162071483134919120 from by norm_num]
    reduce_mod_char
  · have e : 9768997162071483134919121 - 1 = [2 ^ 4, 3 ^ 2, 5 ^ 1, 7 ^ 1, 11 ^ 2, 13 ^ 1, 19 ^ 1, 37 ^ 1, 1117 ^ 1, 7321 ^ 1, 10657 ^ 1, 20113 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9768997162071483134919121 - 1) / 2 = 4884498581035741567459560 from by norm_num]
      have h2 : (47 : ZMod 9768997162071483134919121) ^ 4884498581035741567459560 = ((9768997162071483134919120 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9768997162071483134919121 - 1) / 3 = 3256332387357161044973040 from by norm_num]
      have h2 : (47 : ZMod 9768997162071483134919121) ^ 3256332387357161044973040 = ((7899993115211040913757008 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9768997162071483134919121 - 1) / 5 = 1953799432414296626983824 from by norm_num]
      have h2 : (47 : ZMod 9768997162071483134919121) ^ 1953799432414296626983824 = ((4288589357619617798532537 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9768997162071483134919121 - 1) / 7 = 1395571023153069019274160 from by norm_num]
      have h2 : (47 : ZMod 9768997162071483134919121) ^ 1395571023153069019274160 = ((5639828303218323577090712 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9768997162071483134919121 - 1) / 11 = 888090651097407557719920 from by norm_num]
      have h2 : (47 : ZMod 9768997162071483134919121) ^ 888090651097407557719920 = ((5667525756806391231117949 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9768997162071483134919121 - 1) / 13 = 751461320159344856532240 from by norm_num]
      have h2 : (47 : ZMod 9768997162071483134919121) ^ 751461320159344856532240 = ((9768997162071483134919000 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9768997162071483134919121 - 1) / 19 = 514157745372183322890480 from by norm_num]
      have h2 : (47 : ZMod 9768997162071483134919121) ^ 514157745372183322890480 = ((8391621420337878860801996 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9768997162071483134919121 - 1) / 37 = 264026950326256300943760 from by norm_num]
      have h2 : (47 : ZMod 9768997162071483134919121) ^ 264026950326256300943760 = ((6648229900347126192264501 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9768997162071483134919121 - 1) / 1117 = 8745744997378230201360 from by norm_num]
      have h2 : (47 : ZMod 9768997162071483134919121) ^ 8745744997378230201360 = ((3920510348259009007446105 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9768997162071483134919121 - 1) / 7321 = 1334380161463117488720 from by norm_num]
      have h2 : (47 : ZMod 9768997162071483134919121) ^ 1334380161463117488720 = ((4597432791321002881498076 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9768997162071483134919121 - 1) / 10657 = 916674219956036702160 from by norm_num]
      have h2 : (47 : ZMod 9768997162071483134919121) ^ 916674219956036702160 = ((956146248113630261545971 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9768997162071483134919121 - 1) / 20113 = 485705621342986284240 from by norm_num]
      have h2 : (47 : ZMod 9768997162071483134919121) ^ 485705621342986284240 = ((5059379444110412523008726 : ℕ) : ZMod 9768997162071483134919121) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu he h13 k hk hkd
  have D : 11 ^ (2 * k) + 1 ∣ 2 * n := (pow_dvd he hkd).trans (dvd11 hn hu)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h13 (odd_dvd ((by norm_num : 13 ∣ 11 ^ (2 * 3) + 1).trans D) (by norm_num))
  · have a := chain hn hu prime_212601841 (by norm_num) (by norm_num)
      ((by norm_num : 212601841 ∣ 11 ^ (2 * 5) + 1).trans D)
    have b := chain hn hu (q := 149) (by norm_num) (by norm_num) (by norm_num)
      ((by norm_num : 149 ∣ 212601841 + 1).trans a)
    exact nosq hu (r := 5) (by norm_num) (by norm_num) (by norm_num)
      ((by norm_num : 5 ^ 2 ∣ 149 + 1).trans b)
  · have a := chain hn hu (q := 29) (by norm_num) (by norm_num) (by norm_num)
      ((by norm_num : 29 ∣ 11 ^ (2 * 7) + 1).trans D)
    have b := pair hn hu (p := 5) (q := 29) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((by norm_num : 5 ∣ 29 + 1).trans a) ((by norm_num : 29 ∣ 11 ^ (2 * 7) + 1).trans D)
    exact nosq hu (r := 3) (by norm_num) (by norm_num) (by norm_num)
      ((by norm_num : 3 ^ 2 ∣ (5 + 1) * (29 + 1)).trans b)
  · have a := chain hn hu prime_251857 (by norm_num) (by norm_num)
      ((by norm_num : 251857 ∣ 11 ^ (2 * 11) + 1).trans D)
    have b := chain hn hu prime_125929 (by norm_num) (by norm_num)
      ((by norm_num : 125929 ∣ 251857 + 1).trans a)
    exact nosq hu (r := 7) (by norm_num) (by norm_num) (by norm_num)
      ((by norm_num : 7 ^ 2 ∣ 125929 + 1).trans b)
  · have c := (by norm_num : 9768997162071483134919121 ∣ 11 ^ (2 * 13) + 1).trans D
    have a := chain hn hu prime_9768997162071483134919121 (by norm_num) (by norm_num) c
    have b929 := (by norm_num : 929 ∣ 9768997162071483134919121 + 1).trans a
    have b := chain hn hu (q := 929) (by norm_num) (by norm_num) (by norm_num) b929
    have d := pair hn hu (p := 5) (q := 929) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((by norm_num : 5 ∣ 929 + 1).trans b) b929
    exact nosq hu (r := 3) (by norm_num) (by norm_num) (by norm_num)
      ((by norm_num : 3 ^ 2 ∣ (5 + 1) * (929 + 1)).trans d)
  · have c := (by norm_num : 137 ∣ 11 ^ (2 * 17) + 1).trans D
    have a := chain hn hu (q := 137) (by norm_num) (by norm_num) (by norm_num) c
    have b := pair hn hu (p := 23) (q := 137) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((by norm_num : 23 ∣ 137 + 1).trans a) c
    exact nosq hu (r := 3) (by norm_num) (by norm_num) (by norm_num)
      ((by norm_num : 3 ^ 2 ∣ (23 + 1) * (137 + 1)).trans b)
  · have a := chain hn hu prime_1990415149 (by norm_num) (by norm_num)
      ((by norm_num : 1990415149 ∣ 11 ^ (2 * 19) + 1).trans D)
    exact nosq hu (r := 5) (by norm_num) (by norm_num) (by norm_num)
      ((by norm_num : 5 ^ 2 ∣ 1990415149 + 1).trans a)
  · have a := chain hn hu prime_201757 (by norm_num) (by norm_num)
      ((by norm_num : 201757 ∣ 11 ^ (2 * 23) + 1).trans D)
    have b := chain hn hu (q := 359) (by norm_num) (by norm_num) (by norm_num)
      ((by norm_num : 359 ∣ 201757 + 1).trans a)
    exact nosq hu (r := 3) (by norm_num) (by norm_num) (by norm_num)
      ((by norm_num : 3 ^ 2 ∣ 359 + 1).trans b)

end OMA.P_Erdos1052_sieve11

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 :=
  OMA.P_Erdos1052_sieve11.step_proof
