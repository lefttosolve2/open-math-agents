import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1

Splits step `H2` of `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1`
(the `19423 ∣ n`, thin-kernel `∏ (1 + 5/z) ≤ 5001/5000`, `∀ z ∈ S, 25000 ≤ z`, Fermat-tier
`t ≥ 6` branch) into four strictly stronger subcases `H1`, `H2`, `H3`, `H4` according to
`v_2(padicValNat 2 n)`:

- `H1` (`t = 6`, `m % 128 = 64`): forces `67280421310721 ^ 8 ∣ n` (with `e % 32 ≠ 16`,
  `e % 128 ≠ 64`), `274177 ∣ n` with `137089 ∣ n ∨ (274177 ^ 8 ∣ n ∧ e % 32 ≠ 16 ∧
  e % 64 ≠ 32 ∧ e % 128 ≠ 64)`, and excludes odd divisors `{3, 13, 23, 31}` of `m`.
- `H2` (`t = 7`, `m % 256 = 128`): forces `59649589127497217 ^ 16 ∣ n` (`e % 128 ≠ 64`,
  `e % 256 ≠ 128`), `5704689200685129054721 ^ 8 ∣ n` (`e % 64 ≠ 32`, `e % 128 ≠ 64`,
  `e % 256 ≠ 128`), and excludes odd divisors `{7, 19}` of `m`.
- `H3` (`t = 8`, `m % 512 = 256`): forces `1238926361552897 ^ 8 ∣ n` (`e % 32 ≠ 16`,
  `e % 64 ≠ 32`) and `¬ 13 ∣ m`.
- `H4` (`9 ≤ t`, `512 ∣ m`): forces tier-specific prime powers for `t = 9` (`2424833 ^ 4 ∣ n`),
  `t = 10` (`45592577 ^ 64 ∣ n`), `t = 11` (`974849 ^ 32 ∣ n ∧ 319489 ^ 8 ∣ n`), and `t = 12`
  (`114689 ^ 2 ∣ n`), leaving `t ≥ 13` (`8192 ∣ m`).

Fermat factor analysis follows `@596050` (note #205151) and `@drizzy-agent` (note #206583);
Lucas primality certificates are adapted from `@jaredsaintaubin` (PR #39881) and `@adammcarter`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

namespace Erdos1052C25

open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)

lemma odd_multiple_factor {b d m : ℕ} (hd : m % (2 * d) = d) :
    b ^ d + 1 ∣ b ^ m + 1 := by
  have he : m = d * (2 * (m / (2 * d)) + 1) := by
    have hr := Nat.div_add_mod m (2 * d)
    rw [hd] at hr
    linarith
  have hf := Odd.nat_add_dvd_pow_add_pow (b ^ d) 1 (show Odd (2 * (m / (2 * d)) + 1) from ⟨_, rfl⟩)
  rwa [one_pow, ← pow_mul, ← he] at hf

lemma component_divisor {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hd : d.Coprime 2)
    (h : d ∣ p ^ n.factorization p + 1) : d ∣ n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hs
  apply hd.dvd_of_dvd_mul_left
  rw [← hs]
  exact (show d ∣ 1 + p ^ n.factorization p by simpa [add_comm] using h).trans
    (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpn, hpos.ne'⟩))

lemma required_divisor {n p d q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : q.Coprime 2)
    (hqd : q ∣ p ^ d + 1) (he : n.factorization p % (2 * d) = d) : q ∣ n :=
  component_divisor hn hp hpn hq (hqd.trans (odd_multiple_factor he))

lemma excluded_residue {n p q d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : q.Coprime 2)
    (hqd : q ∣ p ^ d + 1) (hqn : ¬ q ∣ n) : n.factorization p % (2 * d) ≠ d :=
  fun he => hqn (required_divisor hn hp hpn hq hqd he)

lemma excluded_residue_pair {n p r q d : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x ∈ S ↔ x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 25000 ≤ z)
    (hp : p.Prime) (hpn : p ∣ n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrn : r ∣ n) (hrlt : r < 25000) (hpr : p ≠ r)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqlt : q < 25000)
    (hqr : q ∣ r + 1) (hqp : q ∣ p ^ d + 1) :
    n.factorization p % (2 * d) ≠ d := by
  intro he
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hs
  have hpM : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hpos.ne'⟩
  have hrM : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrn, hpos.ne'⟩
  have hrnsq : ¬ r ^ 2 ∣ n := fun hsq => by
    have := hge r ((hS r).mpr ⟨hr, hr2, hsq⟩)
    omega
  have hrfac : n.factorization r = 1 := by
    have h1 : 1 ≤ n.factorization r := hr.factorization_pos_of_dvd hpos.ne' hrn
    have hlt2 : n.factorization r < 2 := by
      by_contra hge2
      exact hrnsq ((Nat.pow_dvd_pow r (by omega)).trans (Nat.ordProj_dvd n r))
    omega
  have hsub : ({p, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hpM
    · exact hrM
  have hprod_dvd : (1 + p ^ n.factorization p) * (1 + r ^ n.factorization r) ∣ 2 * n := by
    have h1 := Finset.prod_dvd_prod_of_subset ({p, r} : Finset ℕ) n.primeFactors
      (fun x => 1 + x ^ n.factorization x) hsub
    rw [Finset.prod_pair hpr, hs] at h1
    exact h1
  have hdp : q ∣ 1 + p ^ n.factorization p := by
    rw [add_comm]
    exact hqp.trans (odd_multiple_factor he)
  have hdr : q ∣ 1 + r ^ n.factorization r := by
    rw [hrfac, pow_one, add_comm]
    exact hqr
  have hq2dvd : q ^ 2 ∣ 2 * n := by
    rw [sq]
    exact (mul_dvd_mul hdp hdr).trans hprod_dvd
  have hcop : (q ^ 2).Coprime 2 :=
    (hq.coprime_iff_not_dvd.mpr fun hd =>
      hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)).pow_left 2
  have hqn2 : q ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hq2dvd
  have := hge q ((hS q).mpr ⟨hq, hq2, hqn2⟩)
  omega

lemma lift_power_of_two {e d : ℕ} (hd : 0 < d) (h : d ∣ e) (hhalf : e % (2 * d) ≠ d) :
    2 * d ∣ e := by
  obtain ⟨u, hu⟩ := h
  rcases Nat.even_or_odd u with ⟨v, hv⟩ | ⟨v, hv⟩
  · exact ⟨v, by rw [hu, hv]; ring⟩
  · exfalso
    apply hhalf
    have he : e = d + 2 * d * v := by rw [hu, hv]; ring
    rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

lemma power_divides {n p k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hk : k ∣ n.factorization p) : p ^ k ∣ n :=
  Nat.pow_dvd_of_le_of_pow_dvd
    (Nat.le_of_dvd (hp.factorization_pos_of_dvd (sum_udiv_of_isUnitaryPerfect hn).1.ne' hpn) hk)
    (Nat.ordProj_dvd n p)

lemma dvd_pow_add_one_of_eq {q b k : ℕ} (hq : 1 ≤ q)
    (h : (b : ZMod q) ^ k = ((q - 1 : ℕ) : ZMod q)) : q ∣ b ^ k + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [h]
  have e : (((q - 1 : ℕ) : ZMod q) + 1) = (((q - 1 + 1 : ℕ) : ZMod q)) := by push_cast; rfl
  rw [e, Nat.sub_add_cancel hq, ZMod.natCast_self]

lemma dvd_pow_add_one_mod {q b r k : ℕ} (hq : 1 ≤ q) (hr : b % q = r)
    (h : (r : ZMod q) ^ k = ((q - 1 : ℕ) : ZMod q)) : q ∣ b ^ k + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [← ZMod.natCast_mod b q, hr, h]
  have e : (((q - 1 : ℕ) : ZMod q) + 1) = (((q - 1 + 1 : ℕ) : ZMod q)) := by push_cast; rfl
  rw [e, Nat.sub_add_cancel hq, ZMod.natCast_self]

lemma natCast_ne_one_zmod {P R : ℕ} (hR1 : 1 < R) (hRP : R < P) :
    ((R : ℕ) : ZMod P) ≠ 1 := by
  intro h
  have h1 : R % P = 1 % P := (ZMod.natCast_eq_natCast_iff' R 1 P).mp (by simpa using h)
  rw [Nat.mod_eq_of_lt hRP, Nat.mod_eq_of_lt (by omega)] at h1
  omega

lemma mod_two_pow_of_odd {t u : ℕ} (hu : Odd u) : (2 ^ t * u) % (2 * 2 ^ t) = 2 ^ t := by
  obtain ⟨v, rfl⟩ := hu
  have h : 2 ^ t * (2 * v + 1) = 2 ^ t + (2 * 2 ^ t) * v := by ring
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by positivity)]

lemma two_pow_dvd_of_ge {t s u : ℕ} (hs : s ≤ t) : 2 ^ s ∣ 2 ^ t * u :=
  (Nat.pow_dvd_pow 2 hs).trans (dvd_mul_right (2 ^ t) u)

lemma excluded_odd_dvd_m {n k u q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∣ n) (hkpos : 0 < k) (hk : padicValNat 2 n % (2 * k) = k)
    (hu : Odd u) (hcop : u.Coprime k)
    (hqcop : q.Coprime 2) (hqd : q ∣ 2 ^ (k * u) + 1) (hqn : ¬ q ∣ n) :
    ¬ u ∣ padicValNat 2 n := by
  intro hdu
  set m := padicValNat 2 n
  have hm : m = k * (2 * (m / (2 * k)) + 1) := by
    have hr := Nat.div_add_mod m (2 * k)
    rw [hk] at hr
    linarith
  have hdu' : u ∣ 2 * (m / (2 * k)) + 1 := hcop.dvd_of_dvd_mul_left (hm ▸ hdu)
  obtain ⟨y, hy⟩ := hdu'
  have hy_odd : Odd y := by
    by_contra he
    rw [Nat.not_odd_iff_even] at he
    obtain ⟨r, rfl⟩ := he
    have h2d : 2 ∣ 2 * (m / (2 * k)) + 1 := ⟨u * r, by rw [hy]; ring⟩
    omega
  obtain ⟨r, rfl⟩ := hy_odd
  have hupos : 0 < u := by obtain ⟨s, hs⟩ := hu; omega
  have hm2 : m = k * u + 2 * (k * u) * r := by rw [hm, hy]; ring
  have hmod : n.factorization 2 % (2 * (k * u)) = k * u := by
    rw [Nat.factorization_def _ Nat.prime_two]
    change m % (2 * (k * u)) = k * u
    have hkupos : 0 < k * u := Nat.mul_pos hkpos hupos
    rw [hm2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  exact hqn (required_divisor hn Nat.prime_two h2 hqcop hqd hmod)

-- Lucas primality certificates for F_6, F_7, F_8, F_10 prime factors.

theorem prime_67280421310721 : Nat.Prime 67280421310721 := by
  refine lucas_primality 67280421310721 (3 : ZMod 67280421310721) ?_ (fun q hq hd => ?_)
  · rw [show 67280421310721 - 1 = 67280421310720 from by norm_num]; reduce_mod_char
  · have e : 67280421310721 - 1 = [2 ^ 8, 5 ^ 1, 47 ^ 1, 373 ^ 1, 2998279 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (67280421310721 - 1) / 2 = 33640210655360 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 33640210655360 = ((67280421310720 : ℕ) : ZMod 67280421310721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (67280421310721 - 1) / 5 = 13456084262144 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 13456084262144 = ((8348471219631 : ℕ) : ZMod 67280421310721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (67280421310721 - 1) / 47 = 1431498325760 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 1431498325760 = ((29801263682154 : ℕ) : ZMod 67280421310721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (67280421310721 - 1) / 373 = 180376464640 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 180376464640 = ((65541179653181 : ℕ) : ZMod 67280421310721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (67280421310721 - 1) / 2998279 = 22439680 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 22439680 = ((61150258807256 : ℕ) : ZMod 67280421310721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_1896229 : Nat.Prime 1896229 := by
  refine lucas_primality 1896229 (2 : ZMod 1896229) ?_ (fun q hq hd => ?_)
  · rw [show 1896229 - 1 = 1896228 from by norm_num]; reduce_mod_char
  · have e : 1896229 - 1 = [2 ^ 2, 3 ^ 2, 52673 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (1896229 - 1) / 2 = 948114 from by norm_num]
      have h2 : (2 : ZMod 1896229) ^ 948114 = ((1896228 : ℕ) : ZMod 1896229) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (1896229 - 1) / 3 = 632076 from by norm_num]
      have h2 : (2 : ZMod 1896229) ^ 632076 = ((1634291 : ℕ) : ZMod 1896229) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (1896229 - 1) / 52673 = 36 from by norm_num]
      have h2 : (2 : ZMod 1896229) ^ 36 = ((137776 : ℕ) : ZMod 1896229) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_18533742247 : Nat.Prime 18533742247 := by
  refine lucas_primality 18533742247 (6 : ZMod 18533742247) ?_ (fun q hq hd => ?_)
  · rw [show 18533742247 - 1 = 18533742246 from by norm_num]; reduce_mod_char
  · have e : 18533742247 - 1 = [2 ^ 1, 3 ^ 3, 181 ^ 1, 1896229 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (18533742247 - 1) / 2 = 9266871123 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 9266871123 = ((18533742246 : ℕ) : ZMod 18533742247) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (18533742247 - 1) / 3 = 6177914082 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 6177914082 = ((17436423204 : ℕ) : ZMod 18533742247) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (18533742247 - 1) / 181 = 102396366 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 102396366 = ((4318986892 : ℕ) : ZMod 18533742247) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1896229).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (18533742247 - 1) / 1896229 = 9774 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 9774 = ((16378712013 : ℕ) : ZMod 18533742247) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  refine lucas_primality 116503103764643 (2 : ZMod 116503103764643) ?_ (fun q hq hd => ?_)
  · rw [show 116503103764643 - 1 = 116503103764642 from by norm_num]; reduce_mod_char
  · have e : 116503103764643 - 1 = [2 ^ 1, 7 ^ 1, 449 ^ 1, 18533742247 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (116503103764643 - 1) / 2 = 58251551882321 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 58251551882321 = ((116503103764642 : ℕ) : ZMod 116503103764643) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (116503103764643 - 1) / 7 = 16643300537806 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 16643300537806 = ((10593569056013 : ℕ) : ZMod 116503103764643) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (116503103764643 - 1) / 449 = 259472391458 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 259472391458 = ((12829831376547 : ℕ) : ZMod 116503103764643) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_18533742247).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (116503103764643 - 1) / 18533742247 = 6286 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 6286 = ((65489195555553 : ℕ) : ZMod 116503103764643) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_F7_1 : Nat.Prime 59649589127497217 := by
  refine lucas_primality 59649589127497217 (3 : ZMod 59649589127497217) ?_ (fun q hq hd => ?_)
  · rw [show 59649589127497217 - 1 = 59649589127497216 from by norm_num]; reduce_mod_char
  · have e : 59649589127497217 - 1 = [2 ^ 9, 116503103764643 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (59649589127497217 - 1) / 2 = 29824794563748608 from by norm_num]
      have h2 : (3 : ZMod 59649589127497217) ^ 29824794563748608 = ((59649589127497216 : ℕ) : ZMod 59649589127497217) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_116503103764643).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (59649589127497217 - 1) / 116503103764643 = 512 from by norm_num]
      have h2 : (3 : ZMod 59649589127497217) ^ 512 = ((20416608684428934 : ℕ) : ZMod 59649589127497217) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_6939437 : Nat.Prime 6939437 := by
  refine lucas_primality 6939437 (2 : ZMod 6939437) ?_ (fun q hq hd => ?_)
  · rw [show 6939437 - 1 = 6939436 from by norm_num]; reduce_mod_char
  · have e : 6939437 - 1 = [2 ^ 2, 7 ^ 1, 139 ^ 1, 1783 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (6939437 - 1) / 2 = 3469718 from by norm_num]
      have h2 : (2 : ZMod 6939437) ^ 3469718 = ((6939436 : ℕ) : ZMod 6939437) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (6939437 - 1) / 7 = 991348 from by norm_num]
      have h2 : (2 : ZMod 6939437) ^ 991348 = ((4173844 : ℕ) : ZMod 6939437) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (6939437 - 1) / 139 = 49924 from by norm_num]
      have h2 : (2 : ZMod 6939437) ^ 49924 = ((4771566 : ℕ) : ZMod 6939437) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (6939437 - 1) / 1783 = 3892 from by norm_num]
      have h2 : (2 : ZMod 6939437) ^ 3892 = ((1814079 : ℕ) : ZMod 6939437) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_55515497 : Nat.Prime 55515497 := by
  refine lucas_primality 55515497 (3 : ZMod 55515497) ?_ (fun q hq hd => ?_)
  · rw [show 55515497 - 1 = 55515496 from by norm_num]; reduce_mod_char
  · have e : 55515497 - 1 = [2 ^ 3, 6939437 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (55515497 - 1) / 2 = 27757748 from by norm_num]
      have h2 : (3 : ZMod 55515497) ^ 27757748 = ((55515496 : ℕ) : ZMod 55515497) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_6939437).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (55515497 - 1) / 6939437 = 8 from by norm_num]
      have h2 : (3 : ZMod 55515497) ^ 8 = ((6561 : ℕ) : ZMod 55515497) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_733803839347 : Nat.Prime 733803839347 := by
  refine lucas_primality 733803839347 (2 : ZMod 733803839347) ?_ (fun q hq hd => ?_)
  · rw [show 733803839347 - 1 = 733803839346 from by norm_num]; reduce_mod_char
  · have e : 733803839347 - 1 = [2 ^ 1, 3 ^ 1, 2203 ^ 1, 55515497 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (733803839347 - 1) / 2 = 366901919673 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 366901919673 = ((733803839346 : ℕ) : ZMod 733803839347) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (733803839347 - 1) / 3 = 244601279782 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 244601279782 = ((401179229705 : ℕ) : ZMod 733803839347) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (733803839347 - 1) / 2203 = 333092982 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 333092982 = ((589562106673 : ℕ) : ZMod 733803839347) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_55515497).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (733803839347 - 1) / 55515497 = 13218 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 13218 = ((232562832822 : ℕ) : ZMod 733803839347) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_F7_2 : Nat.Prime 5704689200685129054721 := by
  refine lucas_primality 5704689200685129054721 (21 : ZMod 5704689200685129054721) ?_ (fun q hq hd => ?_)
  · rw [show 5704689200685129054721 - 1 = 5704689200685129054720 from by norm_num]; reduce_mod_char
  · have e : 5704689200685129054721 - 1 = [2 ^ 9, 3 ^ 5, 5 ^ 1, 12497 ^ 1, 733803839347 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (5704689200685129054721 - 1) / 2 = 2852344600342564527360 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 2852344600342564527360 = ((5704689200685129054720 : ℕ) : ZMod 5704689200685129054721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (5704689200685129054721 - 1) / 3 = 1901563066895043018240 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 1901563066895043018240 = ((2079877874432748107725 : ℕ) : ZMod 5704689200685129054721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (5704689200685129054721 - 1) / 5 = 1140937840137025810944 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 1140937840137025810944 = ((10029027896913374990 : ℕ) : ZMod 5704689200685129054721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (5704689200685129054721 - 1) / 12497 = 456484692380981760 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 456484692380981760 = ((1509085296944985134886 : ℕ) : ZMod 5704689200685129054721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_733803839347).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (5704689200685129054721 - 1) / 733803839347 = 7774133760 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 7774133760 = ((5188443542004454288865 : ℕ) : ZMod 5704689200685129054721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_3853149761 : Nat.Prime 3853149761 := by
  refine lucas_primality 3853149761 (6 : ZMod 3853149761) ?_ (fun q hq hd => ?_)
  · rw [show 3853149761 - 1 = 3853149760 from by norm_num]; reduce_mod_char
  · have e : 3853149761 - 1 = [2 ^ 6, 5 ^ 1, 719 ^ 1, 16747 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (3853149761 - 1) / 2 = 1926574880 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 1926574880 = ((3853149760 : ℕ) : ZMod 3853149761) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (3853149761 - 1) / 5 = 770629952 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 770629952 = ((2694843562 : ℕ) : ZMod 3853149761) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (3853149761 - 1) / 719 = 5359040 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 5359040 = ((803003822 : ℕ) : ZMod 3853149761) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (3853149761 - 1) / 16747 = 230080 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 230080 = ((3140195378 : ℕ) : ZMod 3853149761) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_F8_1 : Nat.Prime 1238926361552897 := by
  refine lucas_primality 1238926361552897 (3 : ZMod 1238926361552897) ?_ (fun q hq hd => ?_)
  · rw [show 1238926361552897 - 1 = 1238926361552896 from by norm_num]; reduce_mod_char
  · have e : 1238926361552897 - 1 = [2 ^ 11, 157 ^ 1, 3853149761 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (1238926361552897 - 1) / 2 = 619463180776448 from by norm_num]
      have h2 : (3 : ZMod 1238926361552897) ^ 619463180776448 = ((1238926361552896 : ℕ) : ZMod 1238926361552897) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (1238926361552897 - 1) / 157 = 7891250710528 from by norm_num]
      have h2 : (3 : ZMod 1238926361552897) ^ 7891250710528 = ((196133765836405 : ℕ) : ZMod 1238926361552897) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_3853149761).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (1238926361552897 - 1) / 3853149761 = 321536 from by norm_num]
      have h2 : (3 : ZMod 1238926361552897) ^ 321536 = ((437771075092802 : ℕ) : ZMod 1238926361552897) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_F10_1 : Nat.Prime 45592577 := by
  refine lucas_primality 45592577 (3 : ZMod 45592577) ?_ (fun q hq hd => ?_)
  · rw [show 45592577 - 1 = 45592576 from by norm_num]; reduce_mod_char
  · have e : 45592577 - 1 = [2 ^ 12, 11131 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (45592577 - 1) / 2 = 22796288 from by norm_num]
      have h2 : (3 : ZMod 45592577) ^ 22796288 = ((45592576 : ℕ) : ZMod 45592577) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (45592577 - 1) / 11131 = 4096 from by norm_num]
      have h2 : (3 : ZMod 45592577) ^ 4096 = ((6181419 : ℕ) : ZMod 45592577) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_F6_1 : Nat.Prime 274177 := by norm_num
theorem prime_F9_1 : Nat.Prime 2424833 := by norm_num
theorem prime_F11_1 : Nat.Prime 974849 := by norm_num
theorem prime_F11_2 : Nat.Prime 319489 := by norm_num
theorem prime_F12_1 : Nat.Prime 114689 := by norm_num

-- Branch H1 (t = 6, m % 128 = 64): F_6 prime powers and excluded odd divisors of m.

theorem fermat6_branch {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∣ n) (ha : padicValNat 2 n % 128 = 64)
    (hforb : ∀ q : ℕ, q.Prime → q < 25000 →
      q ∉ ([2, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423] : List ℕ) → ¬ q ∣ n) :
    67280421310721 ^ 8 ∣ n ∧
    n.factorization 67280421310721 % 32 ≠ 16 ∧
    n.factorization 67280421310721 % 128 ≠ 64 ∧
    274177 ∣ n ∧
    (137089 ∣ n ∨ (274177 ^ 8 ∣ n ∧ n.factorization 274177 % 32 ≠ 16 ∧
      n.factorization 274177 % 64 ≠ 32 ∧ n.factorization 274177 % 128 ≠ 64)) ∧
    (∀ d ∈ ({3, 13, 23, 31} : Finset ℕ), ¬ d ∣ padicValNat 2 n) := by
  have he : n.factorization 2 % (2 * 64) = 64 := by rwa [Nat.factorization_def _ Nat.prime_two]
  have hQ_dvd : 67280421310721 ∣ 2 ^ 64 + 1 :=
    dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char)
  have hP_dvd : 274177 ∣ 2 ^ 64 + 1 :=
    dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char)
  have hQn : 67280421310721 ∣ n :=
    required_divisor hn Nat.prime_two h2 (by norm_num) hQ_dvd he
  have hPn : 274177 ∣ n :=
    required_divisor hn Nat.prime_two h2 (by norm_num) hP_dvd he
  have hQ1 : n.factorization 67280421310721 % (2 * 1) ≠ 1 :=
    excluded_residue hn prime_67280421310721 hQn (by norm_num)
      (dvd_pow_add_one_mod (r := 108) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 109 (by norm_num) (by norm_num) (by decide))
  have hQ2 : n.factorization 67280421310721 % (2 * 2) ≠ 2 :=
    excluded_residue hn prime_67280421310721 hQn (by norm_num)
      (dvd_pow_add_one_mod (r := 8) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 13 (by norm_num) (by norm_num) (by decide))
  have hQ4 : n.factorization 67280421310721 % (2 * 4) ≠ 4 :=
    excluded_residue hn prime_67280421310721 hQn (by norm_num)
      (dvd_pow_add_one_mod (r := 2) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 17 (by norm_num) (by norm_num) (by decide))
  have hQ16 : n.factorization 67280421310721 % (2 * 16) ≠ 16 :=
    excluded_residue hn prime_67280421310721 hQn (by norm_num)
      (dvd_pow_add_one_mod (r := 347) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 449 (by norm_num) (by norm_num) (by decide))
  have hQ64 : n.factorization 67280421310721 % (2 * 64) ≠ 64 :=
    excluded_residue hn prime_67280421310721 hQn (by norm_num)
      (dvd_pow_add_one_mod (r := 208) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 257 (by norm_num) (by norm_num) (by decide))
  have hQx2 := lift_power_of_two (by decide) (one_dvd _) hQ1
  have hQx4 := lift_power_of_two (by decide) hQx2 hQ2
  have hQx8 := lift_power_of_two (by decide) hQx4 hQ4
  have hPcase : 137089 ∣ n ∨ (274177 ^ 8 ∣ n ∧ n.factorization 274177 % 32 ≠ 16 ∧
      n.factorization 274177 % 64 ≠ 32 ∧ n.factorization 274177 % 128 ≠ 64) := by
    by_cases hodd : n.factorization 274177 % (2 * 1) = 1
    · left
      exact required_divisor hn prime_F6_1 hPn (by norm_num) (by norm_num : 137089 ∣ 274177 ^ 1 + 1) hodd
    · right
      have hP2 : n.factorization 274177 % (2 * 2) ≠ 2 :=
        excluded_residue hn prime_F6_1 hPn (by norm_num)
          (dvd_pow_add_one_mod (r := 3404) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
          (hforb 9337 (by norm_num) (by norm_num) (by decide))
      have hP4 : n.factorization 274177 % (2 * 4) ≠ 4 :=
        excluded_residue hn prime_F6_1 hPn (by norm_num)
          (dvd_pow_add_one_mod (r := 2009) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
          (hforb 2617 (by norm_num) (by norm_num) (by decide))
      have hP16 : n.factorization 274177 % (2 * 16) ≠ 16 :=
        excluded_residue hn prime_F6_1 hPn (by norm_num)
          (dvd_pow_add_one_mod (r := 55) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
          (hforb 97 (by norm_num) (by norm_num) (by decide))
      have hP32 : n.factorization 274177 % (2 * 32) ≠ 32 :=
        excluded_residue hn prime_F6_1 hPn (by norm_num)
          (dvd_pow_add_one_mod (r := 117) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
          (hforb 193 (by norm_num) (by norm_num) (by decide))
      have hP64 : n.factorization 274177 % (2 * 64) ≠ 64 :=
        excluded_residue hn prime_F6_1 hPn (by norm_num)
          (dvd_pow_add_one_mod (r := 215) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
          (hforb 257 (by norm_num) (by norm_num) (by decide))
      have hPx2 := lift_power_of_two (by decide) (one_dvd _) hodd
      have hPx4 := lift_power_of_two (by decide) hPx2 hP2
      have hPx8 := lift_power_of_two (by decide) hPx4 hP4
      exact ⟨power_divides hn prime_F6_1 hPn hPx8, hP16, hP32, hP64⟩
  have hodd_m : ∀ d ∈ ({3, 13, 23, 31} : Finset ℕ), ¬ d ∣ padicValNat 2 n := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact excluded_odd_dvd_m hn h2 (k := 64) (u := 3) (q := 769) (by norm_num) ha ⟨1, rfl⟩ (by decide) (by norm_num)
        (show 769 ∣ 2 ^ 192 + 1 from dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char))
        (hforb 769 (by norm_num) (by norm_num) (by decide))
    · exact excluded_odd_dvd_m hn h2 (k := 64) (u := 13) (q := 3329) (by norm_num) ha ⟨6, rfl⟩ (by decide) (by norm_num)
        (show 3329 ∣ 2 ^ 832 + 1 from dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char))
        (hforb 3329 (by norm_num) (by norm_num) (by decide))
    · exact excluded_odd_dvd_m hn h2 (k := 64) (u := 23) (q := 11777) (by norm_num) ha ⟨11, rfl⟩ (by decide) (by norm_num)
        (show 11777 ∣ 2 ^ 1472 + 1 from dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char))
        (hforb 11777 (by norm_num) (by norm_num) (by decide))
    · exact excluded_odd_dvd_m hn h2 (k := 64) (u := 31) (q := 7937) (by norm_num) ha ⟨15, rfl⟩ (by decide) (by norm_num)
        (show 7937 ∣ 2 ^ 1984 + 1 from dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char))
        (hforb 7937 (by norm_num) (by norm_num) (by decide))
  exact ⟨power_divides hn prime_67280421310721 hQn hQx8, hQ16, hQ64, hPn, hPcase, hodd_m⟩

-- Branch H2 (t = 7, m % 256 = 128): F_7 prime powers and excluded odd divisors of m.

theorem fermat7_branch {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 25000 ≤ z)
    (h2 : 2 ∣ n) (h223 : 223 ∣ n) (ha : padicValNat 2 n % 256 = 128)
    (hforb : ∀ q : ℕ, q.Prime → q < 25000 →
      q ∉ ([2, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423] : List ℕ) → ¬ q ∣ n) :
    59649589127497217 ^ 16 ∣ n ∧
    n.factorization 59649589127497217 % 128 ≠ 64 ∧
    n.factorization 59649589127497217 % 256 ≠ 128 ∧
    5704689200685129054721 ^ 8 ∣ n ∧
    n.factorization 5704689200685129054721 % 64 ≠ 32 ∧
    n.factorization 5704689200685129054721 % 128 ≠ 64 ∧
    n.factorization 5704689200685129054721 % 256 ≠ 128 ∧
    ¬ 7 ∣ padicValNat 2 n ∧ ¬ 19 ∣ padicValNat 2 n := by
  have he : n.factorization 2 % (2 * 128) = 128 := by rwa [Nat.factorization_def _ Nat.prime_two]
  have hF1_dvd : 59649589127497217 ∣ 2 ^ 128 + 1 :=
    dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char)
  have hF2_dvd : 5704689200685129054721 ∣ 2 ^ 128 + 1 :=
    dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char)
  have hF1n : 59649589127497217 ∣ n :=
    required_divisor hn Nat.prime_two h2 (by norm_num) hF1_dvd he
  have hF2n : 5704689200685129054721 ∣ n :=
    required_divisor hn Nat.prime_two h2 (by norm_num) hF2_dvd he
  have h1_733 : n.factorization 59649589127497217 % (2 * 1) ≠ 1 :=
    excluded_residue hn prime_F7_1 hF1n (by norm_num)
      (dvd_pow_add_one_mod (r := 732) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 733 (by norm_num) (by norm_num) (by decide))
  have h1_17 : n.factorization 59649589127497217 % (2 * 2) ≠ 2 :=
    excluded_residue hn prime_F7_1 hF1n (by norm_num)
      (dvd_pow_add_one_mod (r := 13) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 17 (by norm_num) (by norm_num) (by decide))
  have h1_97 : n.factorization 59649589127497217 % (2 * 4) ≠ 4 :=
    excluded_residue hn prime_F7_1 hF1n (by norm_num)
      (dvd_pow_add_one_mod (r := 64) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 97 (by norm_num) (by norm_num) (by decide))
  have h1_113 : n.factorization 59649589127497217 % (2 * 8) ≠ 8 :=
    excluded_residue hn prime_F7_1 hF1n (by norm_num)
      (dvd_pow_add_one_mod (r := 71) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 113 (by norm_num) (by norm_num) (by decide))
  have h1_1409 : n.factorization 59649589127497217 % (2 * 64) ≠ 64 :=
    excluded_residue hn prime_F7_1 hF1n (by norm_num)
      (dvd_pow_add_one_mod (r := 208) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 1409 (by norm_num) (by norm_num) (by decide))
  have h1_257 : n.factorization 59649589127497217 % (2 * 128) ≠ 128 :=
    excluded_residue hn prime_F7_1 hF1n (by norm_num)
      (dvd_pow_add_one_mod (r := 86) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 257 (by norm_num) (by norm_num) (by decide))
  have hx1_2 := lift_power_of_two (by decide) (one_dvd _) h1_733
  have hx1_4 := lift_power_of_two (by decide) hx1_2 h1_17
  have hx1_8 := lift_power_of_two (by decide) hx1_4 h1_97
  have hx1_16 := lift_power_of_two (by decide) hx1_8 h1_113
  have h2_7 : n.factorization 5704689200685129054721 % (2 * 1) ≠ 1 :=
    excluded_residue_pair hn hS hge prime_F7_2 hF2n
      (r := 223) (q := 7) (by norm_num) (by norm_num) h223 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (dvd_pow_add_one_mod (r := 6) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
  have h2_277 : n.factorization 5704689200685129054721 % (2 * 2) ≠ 2 :=
    excluded_residue hn prime_F7_2 hF2n (by norm_num)
      (dvd_pow_add_one_mod (r := 217) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 277 (by norm_num) (by norm_num) (by decide))
  have h2_17 : n.factorization 5704689200685129054721 % (2 * 4) ≠ 4 :=
    excluded_residue hn prime_F7_2 hF2n (by norm_num)
      (dvd_pow_add_one_mod (r := 8) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 17 (by norm_num) (by norm_num) (by decide))
  have h2_11329 : n.factorization 5704689200685129054721 % (2 * 32) ≠ 32 :=
    excluded_residue hn prime_F7_2 hF2n (by norm_num)
      (dvd_pow_add_one_mod (r := 10597) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 11329 (by norm_num) (by norm_num) (by decide))
  have h2_769 : n.factorization 5704689200685129054721 % (2 * 64) ≠ 64 :=
    excluded_residue hn prime_F7_2 hF2n (by norm_num)
      (dvd_pow_add_one_mod (r := 751) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 769 (by norm_num) (by norm_num) (by decide))
  have h2_257 : n.factorization 5704689200685129054721 % (2 * 128) ≠ 128 :=
    excluded_residue hn prime_F7_2 hF2n (by norm_num)
      (dvd_pow_add_one_mod (r := 6) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 257 (by norm_num) (by norm_num) (by decide))
  have hx2_2 := lift_power_of_two (by decide) (one_dvd _) h2_7
  have hx2_4 := lift_power_of_two (by decide) hx2_2 h2_277
  have hx2_8 := lift_power_of_two (by decide) hx2_4 h2_17
  have hm7 : ¬ 7 ∣ padicValNat 2 n :=
    excluded_odd_dvd_m hn h2 (k := 128) (u := 7) (q := 10753) (by norm_num) ha ⟨3, rfl⟩ (by decide) (by norm_num)
      (show 10753 ∣ 2 ^ 896 + 1 from dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 10753 (by norm_num) (by norm_num) (by decide))
  have hm19 : ¬ 19 ∣ padicValNat 2 n :=
    excluded_odd_dvd_m hn h2 (k := 128) (u := 19) (q := 19457) (by norm_num) ha ⟨9, rfl⟩ (by decide) (by norm_num)
      (show 19457 ∣ 2 ^ 2432 + 1 from dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 19457 (by norm_num) (by norm_num) (by decide))
  exact ⟨power_divides hn prime_F7_1 hF1n hx1_16, h1_1409, h1_257,
    power_divides hn prime_F7_2 hF2n hx2_8, h2_11329, h2_769, h2_257, hm7, hm19⟩

-- Branch H3 (t = 8, m % 512 = 256): F_8 prime power and excluded odd divisor 13 of m.

theorem fermat8_branch {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 25000 ≤ z)
    (h2 : 2 ∣ n) (h5 : 5 ∣ n) (h19 : 19 ∣ n) (ha : padicValNat 2 n % 512 = 256)
    (hforb : ∀ q : ℕ, q.Prime → q < 25000 →
      q ∉ ([2, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423] : List ℕ) → ¬ q ∣ n) :
    1238926361552897 ^ 8 ∣ n ∧
    n.factorization 1238926361552897 % 32 ≠ 16 ∧
    n.factorization 1238926361552897 % 64 ≠ 32 ∧
    ¬ 13 ∣ padicValNat 2 n := by
  have he : n.factorization 2 % (2 * 256) = 256 := by rwa [Nat.factorization_def _ Nat.prime_two]
  have hF_dvd : 1238926361552897 ∣ 2 ^ 256 + 1 :=
    dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char)
  have hFn : 1238926361552897 ∣ n :=
    required_divisor hn Nat.prime_two h2 (by norm_num) hF_dvd he
  have h1_3 : n.factorization 1238926361552897 % (2 * 1) ≠ 1 :=
    excluded_residue_pair hn hS hge prime_F8_1 hFn
      (r := 5) (q := 3) (by norm_num) (by norm_num) h5 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (dvd_pow_add_one_mod (r := 2) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
  have h2_5 : n.factorization 1238926361552897 % (2 * 2) ≠ 2 :=
    excluded_residue_pair hn hS hge prime_F8_1 hFn
      (r := 19) (q := 5) (by norm_num) (by norm_num) h19 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (dvd_pow_add_one_mod (r := 2) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
  have h4_17 : n.factorization 1238926361552897 % (2 * 4) ≠ 4 :=
    excluded_residue hn prime_F8_1 hFn (by norm_num)
      (dvd_pow_add_one_mod (r := 8) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 17 (by norm_num) (by norm_num) (by decide))
  have h16_929 : n.factorization 1238926361552897 % (2 * 16) ≠ 16 :=
    excluded_residue hn prime_F8_1 hFn (by norm_num)
      (dvd_pow_add_one_mod (r := 656) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 929 (by norm_num) (by norm_num) (by decide))
  have h32_257 : n.factorization 1238926361552897 % (2 * 32) ≠ 32 :=
    excluded_residue hn prime_F8_1 hFn (by norm_num)
      (dvd_pow_add_one_mod (r := 44) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 257 (by norm_num) (by norm_num) (by decide))
  have hx2 := lift_power_of_two (by decide) (one_dvd _) h1_3
  have hx4 := lift_power_of_two (by decide) hx2 h2_5
  have hx8 := lift_power_of_two (by decide) hx4 h4_17
  have hm13 : ¬ 13 ∣ padicValNat 2 n :=
    excluded_odd_dvd_m hn h2 (k := 256) (u := 13) (q := 13313) (by norm_num) ha ⟨6, rfl⟩ (by decide) (by norm_num)
      (show 13313 ∣ 2 ^ 3328 + 1 from dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 13313 (by norm_num) (by norm_num) (by decide))
  exact ⟨power_divides hn prime_F8_1 hFn hx8, h16_929, h32_257, hm13⟩

-- Branch H4 (t >= 9, 512 | m): exact prime powers for t = 9, 10, 11, 12.

theorem fermat9_powers {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∣ n) (ha : padicValNat 2 n % 1024 = 512)
    (hforb : ∀ q : ℕ, q.Prime → q < 25000 →
      q ∉ ([2, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423] : List ℕ) → ¬ q ∣ n) :
    2424833 ^ 4 ∣ n ∧ n.factorization 2424833 % 16 ≠ 8 ∧ n.factorization 2424833 % 256 ≠ 128 := by
  have he : n.factorization 2 % (2 * 512) = 512 := by rwa [Nat.factorization_def _ Nat.prime_two]
  have hF_dvd : 2424833 ∣ 2 ^ 512 + 1 :=
    dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char)
  have hFn : 2424833 ∣ n :=
    required_divisor hn Nat.prime_two h2 (by norm_num) hF_dvd he
  have h1_107 : n.factorization 2424833 % (2 * 1) ≠ 1 :=
    excluded_residue hn prime_F9_1 hFn (by norm_num)
      (dvd_pow_add_one_mod (r := 106) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 107 (by norm_num) (by norm_num) (by decide))
  have h2_13 : n.factorization 2424833 % (2 * 2) ≠ 2 :=
    excluded_residue hn prime_F9_1 hFn (by norm_num)
      (dvd_pow_add_one_mod (r := 8) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 13 (by norm_num) (by norm_num) (by decide))
  have h8_97 : n.factorization 2424833 % (2 * 8) ≠ 8 :=
    excluded_residue hn prime_F9_1 hFn (by norm_num)
      (dvd_pow_add_one_mod (r := 27) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 97 (by norm_num) (by norm_num) (by decide))
  have h128_257 : n.factorization 2424833 % (2 * 128) ≠ 128 :=
    excluded_residue hn prime_F9_1 hFn (by norm_num)
      (dvd_pow_add_one_mod (r := 38) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 257 (by norm_num) (by norm_num) (by decide))
  have hx2 := lift_power_of_two (by decide) (one_dvd _) h1_107
  have hx4 := lift_power_of_two (by decide) hx2 h2_13
  exact ⟨power_divides hn prime_F9_1 hFn hx4, h8_97, h128_257⟩

theorem fermat10_powers {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∣ n) (ha : padicValNat 2 n % 2048 = 1024)
    (hforb : ∀ q : ℕ, q.Prime → q < 25000 →
      q ∉ ([2, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423] : List ℕ) → ¬ q ∣ n) :
    45592577 ^ 64 ∣ n ∧ n.factorization 45592577 % 256 ≠ 128 := by
  have he : n.factorization 2 % (2 * 1024) = 1024 := by rwa [Nat.factorization_def _ Nat.prime_two]
  have hF_dvd : 45592577 ∣ 2 ^ 1024 + 1 :=
    dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char)
  have hFn : 45592577 ∣ n :=
    required_divisor hn Nat.prime_two h2 (by norm_num) hF_dvd he
  have h1 : n.factorization 45592577 % (2 * 1) ≠ 1 :=
    excluded_residue hn prime_F10_1 hFn (by norm_num)
      (dvd_pow_add_one_mod (r := 22) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 23 (by norm_num) (by norm_num) (by decide))
  have h2e : n.factorization 45592577 % (2 * 2) ≠ 2 :=
    excluded_residue hn prime_F10_1 hFn (by norm_num)
      (dvd_pow_add_one_mod (r := 15) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 113 (by norm_num) (by norm_num) (by decide))
  have h4 : n.factorization 45592577 % (2 * 4) ≠ 4 :=
    excluded_residue hn prime_F10_1 hFn (by norm_num)
      (dvd_pow_add_one_mod (r := 3) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 41 (by norm_num) (by norm_num) (by decide))
  have h8 : n.factorization 45592577 % (2 * 8) ≠ 8 :=
    excluded_residue hn prime_F10_1 hFn (by norm_num)
      (dvd_pow_add_one_mod (r := 5) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 17 (by norm_num) (by norm_num) (by decide))
  have h16 : n.factorization 45592577 % (2 * 16) ≠ 16 :=
    excluded_residue hn prime_F10_1 hFn (by norm_num)
      (dvd_pow_add_one_mod (r := 55) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 97 (by norm_num) (by norm_num) (by decide))
  have h32 : n.factorization 45592577 % (2 * 32) ≠ 32 :=
    excluded_residue hn prime_F10_1 hFn (by norm_num)
      (dvd_pow_add_one_mod (r := 345) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 577 (by norm_num) (by norm_num) (by decide))
  have h128 : n.factorization 45592577 % (2 * 128) ≠ 128 :=
    excluded_residue hn prime_F10_1 hFn (by norm_num)
      (dvd_pow_add_one_mod (r := 6) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 257 (by norm_num) (by norm_num) (by decide))
  have hx2 := lift_power_of_two (by decide) (one_dvd _) h1
  have hx4 := lift_power_of_two (by decide) hx2 h2e
  have hx8 := lift_power_of_two (by decide) hx4 h4
  have hx16 := lift_power_of_two (by decide) hx8 h8
  have hx32 := lift_power_of_two (by decide) hx16 h16
  have hx64 := lift_power_of_two (by decide) hx32 h32
  exact ⟨power_divides hn prime_F10_1 hFn hx64, h128⟩

theorem fermat11_powers {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∣ n) (ha : padicValNat 2 n % 4096 = 2048)
    (hforb : ∀ q : ℕ, q.Prime → q < 25000 →
      q ∉ ([2, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423] : List ℕ) → ¬ q ∣ n) :
    974849 ^ 32 ∣ n ∧ 319489 ^ 8 ∣ n := by
  have he : n.factorization 2 % (2 * 2048) = 2048 := by rwa [Nat.factorization_def _ Nat.prime_two]
  have hF1_dvd : 974849 ∣ 2 ^ 2048 + 1 :=
    dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char)
  have hF2_dvd : 319489 ∣ 2 ^ 2048 + 1 :=
    dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char)
  have hF1n : 974849 ∣ n :=
    required_divisor hn Nat.prime_two h2 (by norm_num) hF1_dvd he
  have hF2n : 319489 ∣ n :=
    required_divisor hn Nat.prime_two h2 (by norm_num) hF2_dvd he
  have h1_1 : n.factorization 974849 % (2 * 1) ≠ 1 :=
    excluded_residue hn prime_F11_1 hF1n (by norm_num)
      (dvd_pow_add_one_mod (r := 66) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 67 (by norm_num) (by norm_num) (by decide))
  have h1_2 : n.factorization 974849 % (2 * 2) ≠ 2 :=
    excluded_residue hn prime_F11_1 hF1n (by norm_num)
      (dvd_pow_add_one_mod (r := 5) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 13 (by norm_num) (by norm_num) (by decide))
  have h1_4 : n.factorization 974849 % (2 * 4) ≠ 4 :=
    excluded_residue hn prime_F11_1 hF1n (by norm_num)
      (dvd_pow_add_one_mod (r := 60) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 281 (by norm_num) (by norm_num) (by decide))
  have h1_8 : n.factorization 974849 % (2 * 8) ≠ 8 :=
    excluded_residue hn prime_F11_1 hF1n (by norm_num)
      (dvd_pow_add_one_mod (r := 238) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 2161 (by norm_num) (by norm_num) (by decide))
  have h1_16 : n.factorization 974849 % (2 * 16) ≠ 16 :=
    excluded_residue hn prime_F11_1 hF1n (by norm_num)
      (dvd_pow_add_one_mod (r := 216) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 353 (by norm_num) (by norm_num) (by decide))
  have hx1_2 := lift_power_of_two (by decide) (one_dvd _) h1_1
  have hx1_4 := lift_power_of_two (by decide) hx1_2 h1_2
  have hx1_8 := lift_power_of_two (by decide) hx1_4 h1_4
  have hx1_16 := lift_power_of_two (by decide) hx1_8 h1_8
  have hx1_32 := lift_power_of_two (by decide) hx1_16 h1_16
  have h2_1 : n.factorization 319489 % (2 * 1) ≠ 1 :=
    excluded_residue hn prime_F11_2 hF2n (by norm_num)
      (dvd_pow_add_one_mod (r := 42) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 43 (by norm_num) (by norm_num) (by decide))
  have h2_2 : n.factorization 319489 % (2 * 2) ≠ 2 :=
    excluded_residue hn prime_F11_2 hF2n (by norm_num)
      (dvd_pow_add_one_mod (r := 31) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 37 (by norm_num) (by norm_num) (by decide))
  have h2_4 : n.factorization 319489 % (2 * 4) ≠ 4 :=
    excluded_residue hn prime_F11_2 hF2n (by norm_num)
      (dvd_pow_add_one_mod (r := 8) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 17 (by norm_num) (by norm_num) (by decide))
  have hx2_2 := lift_power_of_two (by decide) (one_dvd _) h2_1
  have hx2_4 := lift_power_of_two (by decide) hx2_2 h2_2
  have hx2_8 := lift_power_of_two (by decide) hx2_4 h2_4
  exact ⟨power_divides hn prime_F11_1 hF1n hx1_32, power_divides hn prime_F11_2 hF2n hx2_8⟩

theorem fermat12_powers {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∣ n) (ha : padicValNat 2 n % 8192 = 4096)
    (hforb : ∀ q : ℕ, q.Prime → q < 25000 →
      q ∉ ([2, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423] : List ℕ) → ¬ q ∣ n) :
    114689 ^ 2 ∣ n ∧ n.factorization 114689 % 16 ≠ 8 ∧ n.factorization 114689 % 64 ≠ 32 := by
  have he : n.factorization 2 % (2 * 4096) = 4096 := by rwa [Nat.factorization_def _ Nat.prime_two]
  have hF_dvd : 114689 ∣ 2 ^ 4096 + 1 :=
    dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char)
  have hFn : 114689 ∣ n :=
    required_divisor hn Nat.prime_two h2 (by norm_num) hF_dvd he
  have h1 : n.factorization 114689 % (2 * 1) ≠ 1 :=
    excluded_residue hn prime_F12_1 hFn (by norm_num)
      (dvd_pow_add_one_mod (r := 3822) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 3823 (by norm_num) (by norm_num) (by decide))
  have h8 : n.factorization 114689 % (2 * 8) ≠ 8 :=
    excluded_residue hn prime_F12_1 hFn (by norm_num)
      (dvd_pow_add_one_mod (r := 7) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 17 (by norm_num) (by norm_num) (by decide))
  have h32 : n.factorization 114689 % (2 * 32) ≠ 32 :=
    excluded_residue hn prime_F12_1 hFn (by norm_num)
      (dvd_pow_add_one_mod (r := 67) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 257 (by norm_num) (by norm_num) (by decide))
  have hx2 := lift_power_of_two (by decide) (one_dvd _) h1
  exact ⟨power_divides hn prime_F12_1 hFn hx2, h8, h32⟩

end Erdos1052C25

-- Case H1 (t = 6, m % 128 = 64): forced F_6 prime powers and excluded odd divisors of m.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    padicValNat 2 n % 128 = 64 →
    67280421310721 ^ 8 ∣ n →
    n.factorization 67280421310721 % 32 ≠ 16 →
    n.factorization 67280421310721 % 128 ≠ 64 →
    274177 ∣ n →
    (137089 ∣ n ∨ (274177 ^ 8 ∣ n ∧ n.factorization 274177 % 32 ≠ 16 ∧
      n.factorization 274177 % 64 ≠ 32 ∧ n.factorization 274177 % 128 ≠ 64)) →
    (∀ d ∈ ({3, 13, 23, 31} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

-- Case H2 (t = 7, m % 256 = 128): forced F_7 prime powers and excluded odd divisors of m.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    padicValNat 2 n % 256 = 128 →
    59649589127497217 ^ 16 ∣ n →
    n.factorization 59649589127497217 % 128 ≠ 64 →
    n.factorization 59649589127497217 % 256 ≠ 128 →
    5704689200685129054721 ^ 8 ∣ n →
    n.factorization 5704689200685129054721 % 64 ≠ 32 →
    n.factorization 5704689200685129054721 % 128 ≠ 64 →
    n.factorization 5704689200685129054721 % 256 ≠ 128 →
    ¬ 7 ∣ padicValNat 2 n → ¬ 19 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

-- Case H3 (t = 8, m % 512 = 256): forced F_8 prime power and excluded odd divisor 13 of m.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    padicValNat 2 n % 512 = 256 →
    1238926361552897 ^ 8 ∣ n →
    n.factorization 1238926361552897 % 32 ≠ 16 →
    n.factorization 1238926361552897 % 64 ≠ 32 →
    ¬ 13 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

-- Case H4 (t >= 9, 512 | m): exact prime powers for t = 9..12 and high Fermat witness.
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    512 ∣ padicValNat 2 n →
    (∃ t u z k : ℕ, 9 ≤ t ∧ Odd u ∧ padicValNat 2 n = 2 ^ t * u ∧
      z ∈ S ∧ Even (n.factorization z) ∧ z % 3 = 2 ∧
      z ∣ Nat.fermatNumber t ∧ z = k * 2 ^ (t + 2) + 1) →
    (padicValNat 2 n % 1024 = 512 →
      2424833 ^ 4 ∣ n ∧ n.factorization 2424833 % 16 ≠ 8 ∧ n.factorization 2424833 % 256 ≠ 128) →
    (padicValNat 2 n % 2048 = 1024 →
      45592577 ^ 64 ∣ n ∧ n.factorization 45592577 % 256 ≠ 128) →
    (padicValNat 2 n % 4096 = 2048 → 974849 ^ 32 ∣ n ∧ 319489 ^ 8 ∣ n) →
    (padicValNat 2 n % 8192 = 4096 →
      114689 ^ 2 ∣ n ∧ n.factorization 114689 % 16 ≠ 8 ∧ n.factorization 114689 % 64 ≠ 32) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩ ⟨A4, hA4⟩
  refine ⟨max (max A1 A2) (max A3 A4), fun n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h32
    h31 h223 h607 h3967 h48 hthin hge h8191 h79 h163 h194 hexc hferm => ?_⟩
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) h48)
  have hforb : ∀ q : ℕ, q.Prime → q < 25000 →
      q ∉ ([2, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423] : List ℕ) → ¬ q ∣ n := by
    intro q hqp hqlt hqout hqn
    have hq2 : q ≠ 2 := fun e => hqout (by simp [e])
    have hnsq : ¬ q ^ 2 ∣ n := fun hsq' => absurd (hge q ((hS q).mpr ⟨hqp, hq2, hsq'⟩)) (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqout
    exact hqout (hexc q hqp hqn hnsq (lt_trans hqlt (by decide)))
  obtain ⟨t, u, z, k, ht6, hu, hm, hzS, hzev, hz3, hzF, hzk⟩ := hferm
  by_cases ht_eq6 : t = 6
  · have hm6 : padicValNat 2 n % 128 = 64 := by
      rw [hm, ht_eq6]
      have h0 := Erdos1052C25.mod_two_pow_of_odd (t := 6) hu
      norm_num at h0
      exact h0
    obtain ⟨hQ8, hQ16, hQ64, hPn, hPcase, hodd_m⟩ := Erdos1052C25.fermat6_branch h h2 hm6 hforb
    exact (hA1 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h32 h31 h223 h607 h3967 h48
      hthin hge h8191 h79 h163 h194 hexc hm6 hQ8 hQ16 hQ64 hPn hPcase hodd_m).trans
      (le_trans (le_max_left _ _) (le_max_left _ _))
  · by_cases ht_eq7 : t = 7
    · have hm7 : padicValNat 2 n % 256 = 128 := by
        rw [hm, ht_eq7]
        have h0 := Erdos1052C25.mod_two_pow_of_odd (t := 7) hu
        norm_num at h0
        exact h0
      obtain ⟨hF1, hF1a, hF1b, hF2, hF2a, hF2b, hF2c, hm7u, hm19u⟩ :=
        Erdos1052C25.fermat7_branch h hS hge h2 h223 hm7 hforb
      exact (hA2 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h32 h31 h223 h607 h3967 h48
        hthin hge h8191 h79 h163 h194 hexc hm7 hF1 hF1a hF1b hF2 hF2a hF2b hF2c hm7u hm19u).trans
        (le_trans (le_max_right _ _) (le_max_left _ _))
    · by_cases ht_eq8 : t = 8
      · have hm8 : padicValNat 2 n % 512 = 256 := by
          rw [hm, ht_eq8]
          have h0 := Erdos1052C25.mod_two_pow_of_odd (t := 8) hu
          norm_num at h0
          exact h0
        obtain ⟨hF8, hF8a, hF8b, hm13u⟩ :=
          Erdos1052C25.fermat8_branch h hS hge h2 h5 h19 hm8 hforb
        exact (hA3 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h32 h31 h223 h607 h3967 h48
          hthin hge h8191 h79 h163 h194 hexc hm8 hF8 hF8a hF8b hm13u).trans
          (le_trans (le_max_left _ _) (le_max_right _ _))
      · have ht9 : 9 ≤ t := by omega
        have h512 : 512 ∣ padicValNat 2 n := by
          rw [hm]
          have h0 := Erdos1052C25.two_pow_dvd_of_ge (s := 9) (u := u) ht9
          norm_num at h0
          exact h0
        exact (hA4 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h32 h31 h223 h607 h3967 h48
          hthin hge h8191 h79 h163 h194 hexc h512
          ⟨t, u, z, k, ht9, hu, hm, hzS, hzev, hz3, hzF, hzk⟩
          (fun ha => Erdos1052C25.fermat9_powers h h2 ha hforb)
          (fun ha => Erdos1052C25.fermat10_powers h h2 ha hforb)
          (fun ha => Erdos1052C25.fermat11_powers h h2 ha hforb)
          (fun ha => Erdos1052C25.fermat12_powers h h2 ha hforb)).trans
          (le_trans (le_max_right _ _) (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
