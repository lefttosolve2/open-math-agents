import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.Fermat

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3
-- Credit: @proxical
-- uses note #228394
-- uses note #292446

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R2

-- The unitary divisor identity and the fourth and sixth layer certificates below are
-- adapted from Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R2.

open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)

lemma odd_multiple_factor {b d m : ℕ} (hd : m % (2 * d) = d) :
    b ^ d + 1 ∣ b ^ m + 1 := by
  have he : m = d * (2 * (m / (2 * d)) + 1) := by
    have hr := Nat.div_add_mod m (2 * d)
    rw [hd] at hr
    linarith
  have hf := Odd.nat_add_dvd_pow_add_pow (b ^ d) 1 (show Odd (2 * (m / (2*d)) + 1) from ⟨_, rfl⟩)
  rwa [one_pow, ← pow_mul, ← he] at hf

/-- Every odd divisor of the unitary sum of one prime power divides the perfect number. -/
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
    (hqd : q ∣ p ^ d + 1) (he : n.factorization p % (2*d) = d) : q ∣ n :=
  component_divisor hn hp hpn hq (hqd.trans (odd_multiple_factor he))

lemma excluded_residue {n p q d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : q.Coprime 2)
    (hqd : q ∣ p ^ d + 1) (hqn : ¬ q ∣ n) : n.factorization p % (2*d) ≠ d :=
  fun he => hqn (required_divisor hn hp hpn hq hqd he)

lemma power_divides {n p k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hk : k ∣ n.factorization p) : p ^ k ∣ n := by
  exact Nat.pow_dvd_of_le_of_pow_dvd
    (Nat.le_of_dvd (hp.factorization_pos_of_dvd (sum_udiv_of_isUnitaryPerfect hn).1.ne' hpn) hk)
    (Nat.ordProj_dvd n p)
lemma lift_power_of_two {e d : ℕ} (hd : 0 < d) (h : d ∣ e) (hhalf : e % (2*d) ≠ d) :
    2*d ∣ e := by
  obtain ⟨u, hu⟩ := h
  rcases Nat.even_or_odd u with ⟨v, hv⟩ | ⟨v, hv⟩
  · exact ⟨v, by rw [hu, hv]; ring⟩
  · exfalso
    apply hhalf
    have he : e = d + 2*d*v := by rw [hu, hv]; ring
    rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- A finite Lucas certificate, with repeated factors grouped into prime powers. -/
lemma lucas_certificate {p a : ℕ} (factors : List (ℕ × ℕ))
    (hf : (factors.map (fun f => f.1 ^ f.2)).prod = p-1)
    (hprime : ∀ f ∈ factors, Nat.Prime f.1)
    (hfull : (a : ZMod p) ^ (p-1) = 1)
    (hpart : ∀ f ∈ factors, (a : ZMod p) ^ ((p-1)/f.1) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p) hfull
  intro q hq hqd
  rw [← hf] at hqd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
  obtain ⟨f,hf',rfl⟩ := List.mem_map.mp hx
  have heq := (Nat.prime_dvd_prime_iff_eq hq (hprime f hf')).mp (hq.dvd_of_dvd_pow hqx)
  rw [heq]
  exact hpart f hf'

lemma prime_166571 : Nat.Prime 166571 := by
  apply lucas_certificate (a := 2) [(2,1), (5,1), (16657,1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_2998279 : Nat.Prime 2998279 := by
  apply lucas_certificate (a := 3) [(2,1), (3,2), (166571,1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_166571
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_67280421310721 : Nat.Prime 67280421310721 := by
  apply lucas_certificate (a := 3) [(2,8), (5,1), (47,1), (373,1), (2998279,1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2998279
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma next_prime {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hs : ¬ p^2 ∣ n)
    (hq : q.Coprime 2) (hdiv : q ∣ p+1) : q ∣ n := by
  have hn0 := (sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have hpos := hp.factorization_pos_of_dvd hn0 hpn
  have hlt := mt (hp.pow_dvd_iff_le_factorization hn0).mpr hs
  have he : n.factorization p = 1 := by omega
  exact component_divisor hn hp hpn hq (by simpa only [he, pow_one] using hdiv)

lemma no_second_source {n p d r s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hpr : p ≠ r) (hr : r.Prime) (hrn : r ∣ n)
    (hrsq : ¬ r^2 ∣ n) (hc : (s^2).Coprime 2) (hsr : s ∣ 1+r)
    (hssq : ¬ s^2 ∣ n) (hdiv : s ∣ p^d + 1) :
    n.factorization p % (2*d) ≠ d := by
  intro he
  obtain ⟨hpos,hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hprod
  have her : n.factorization r = 1 := by
    have hle := mt (hr.pow_dvd_iff_le_factorization hpos.ne').mpr hrsq
    have hge := hr.factorization_pos_of_dvd hpos.ne' hrn
    omega
  have hds : s ∣ 1 + p ^ n.factorization p := by
    rw [add_comm]
    exact hdiv.trans (odd_multiple_factor he)
  have hs : ({p,r} : Finset ℕ) ⊆ n.primeFactors := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp,hpn,hpos.ne'⟩, Nat.mem_primeFactors.mpr ⟨hr,hrn,hpos.ne'⟩⟩
  have hsub := Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => 1+x^n.factorization x) hs
  rw [Finset.prod_insert (by simpa using hpr), Finset.prod_singleton, her, pow_one, hprod] at hsub
  apply hssq
  apply hc.dvd_of_dvd_mul_left
  simpa only [pow_two] using (Nat.mul_dvd_mul hds hsr).trans hsub

lemma no_second_five {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hp19 : p ≠ 19) (h19 : 19 ∣ n)
    (h19sq : ¬ 19^2 ∣ n) (h5sq : ¬ 5^2 ∣ n) (hdiv : 5 ∣ p^d + 1) :
    n.factorization p % (2*d) ≠ d :=
  no_second_source hn hp hpn hp19 (by decide) h19 h19sq (by decide) (by decide) h5sq hdiv

lemma broad_fermat_four {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 32 = 16) (h19 : 19 ∣ n)
    (hsq : ∀ p ∈ ([5,19,257,641,1409] : List ℕ), ¬ p^2 ∣ n)
    (hsmall : ∀ p ∈ ([11,17,43,47,107] : List ℕ), ¬ p ∣ n) :
    65537 ^ 16 ∣ n ∧ (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega : 1 ≤ padicValNat 2 n)
  have hp : Nat.Prime 65537 := by norm_num
  have hF : 65537 ∣ n := required_divisor hn Nat.prime_two h2 (by decide) (d:=16) (by decide)
    (by rwa [Nat.factorization_def _ Nat.prime_two])
  have no257 : ¬ 257 ∣ n := fun h => hsmall _ (by decide : 43 ∈ ([11,17,43,47,107] : List ℕ))
    (next_prime hn (by norm_num : Nat.Prime 257) h (hsq _ (by decide)) (by decide) (by decide))
  have no641 : ¬ 641 ∣ n := fun h => hsmall 107 (by decide)
    (next_prime hn (by norm_num : Nat.Prime 641) h (hsq _ (by decide)) (by decide) (by decide))
  have no1409 : ¬ 1409 ∣ n := fun h => hsmall 47 (by decide)
    (next_prime hn (by norm_num : Nat.Prime 1409) h (hsq _ (by decide)) (by decide) (by decide))
  have b1 := excluded_residue hn hp hF (d:=1) (by decide) (by decide) (hsmall 11 (by decide))
  have b2 := no_second_five hn hp hF (by decide) h19 (hsq _ (by decide)) (hsq _ (by decide))
    (d:=2) (by decide)
  have b4 := excluded_residue hn hp hF (d:=4) (by decide) (by decide) (hsmall 17 (by decide))
  have b8 := excluded_residue hn hp hF (d:=8) (by decide) (by decide) no257
  have x2 := lift_power_of_two (by decide) (one_dvd _) b1
  have x4 := lift_power_of_two (by decide) x2 b2
  have x8 := lift_power_of_two (by decide) x4 b4
  have x16 := lift_power_of_two (by decide) x8 b8
  refine ⟨power_divides hn hp hF x16, ?_⟩
  by_cases h : n.factorization 65537 % 32 = 16
  · exact Or.inl h
  · have b32 := excluded_residue hn hp hF (d:=32) (by decide) (by decide) no1409
    have b64 := excluded_residue hn hp hF (d:=64) (by decide) (by decide) no641
    have x32 := lift_power_of_two (by decide) x16 h
    have x64 := lift_power_of_two (by decide) x32 b32
    exact Or.inr (lift_power_of_two (by decide) x64 b64)

lemma broad_fermat_six {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 128 = 64) (h19 : 19 ∣ n)
    (hsq : ∀ p ∈ ([5,19,157,313] : List ℕ), ¬ p^2 ∣ n)
    (hsmall : ∀ p ∈ ([13,17,79,109] : List ℕ), ¬ p ∣ n) :
    67280421310721 ^ 8 ∣ n ∧ (274177 ^ 4 ∣ n ∨ 137089 ^ 8 ∣ n) := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega : 1 ≤ padicValNat 2 n)
  have he : n.factorization 2 % (2*64) = 64 := by rwa [Nat.factorization_def _ Nat.prime_two]
  have hL : 67280421310721 ∣ n := required_divisor hn Nat.prime_two h2 (by decide) (by decide) he
  have hM : 274177 ∣ n := required_divisor hn Nat.prime_two h2 (by decide) (by decide) he
  have largeP := prime_67280421310721
  have mp : Nat.Prime 274177 := by norm_num
  have sp : Nat.Prime 137089 := by norm_num
  constructor
  · have b1 := excluded_residue hn largeP hL (d:=1) (by decide) (by decide) (hsmall 109 (by decide))
    have b2 := excluded_residue hn largeP hL (d:=2) (by decide) (by decide) (hsmall 13 (by decide))
    have b4 := excluded_residue hn largeP hL (d:=4) (by decide) (by decide) (hsmall 17 (by decide))
    have x2 := lift_power_of_two (by decide) (one_dvd _) b1
    have x4 := lift_power_of_two (by decide) x2 b2
    exact power_divides hn largeP hL (lift_power_of_two (by decide) x4 b4)
  · by_cases hodd : n.factorization 274177 % 2 = 1
    · right
      have hS : 137089 ∣ n := required_divisor hn mp hM (d:=1) (by decide) (by decide) hodd
      have no157 : ¬ 157 ∣ n := fun h => hsmall 79 (by decide)
        (next_prime hn (by norm_num : Nat.Prime 157) h (hsq _ (by decide)) (by decide) (by decide))
      have no313 : ¬ 313 ∣ n := fun h => no157
        (next_prime hn (by norm_num : Nat.Prime 313) h (hsq _ (by decide)) (by decide) (by decide))
      have b1 := no_second_five hn sp hS (by decide) h19 (hsq _ (by decide)) (hsq _ (by decide))
        (d:=1) (by decide)
      have b2 := excluded_residue hn sp hS (d:=2) (by decide) (by decide) (hsmall 109 (by decide))
      have b4 := excluded_residue hn sp hS (d:=4) (by decide) (by decide) no313
      have x2 := lift_power_of_two (by decide) (one_dvd _) b1
      have x4 := lift_power_of_two (by decide) x2 b2
      exact power_divides hn sp hS (lift_power_of_two (by decide) x4 b4)
    · left
      have b2 := no_second_five hn mp hM (by decide) h19 (hsq _ (by decide)) (hsq _ (by decide))
        (d:=2) (by decide)
      have x2 := lift_power_of_two (by decide) (one_dvd _) hodd
      exact power_divides hn mp hM (lift_power_of_two (by decide) x2 b2)

-- The thin-product cutoff and Fermat kernel lemmas come from the merged first reduction.

namespace FermatKernel

theorem mem_of_fermat_dvd {n k t p : ℕ} {S : Finset ℕ}
    (hu : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n) (h5 : 5 ∣ n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 25000 ≤ z)
    (hk : 4 ≤ k) (ha : padicValNat 2 n = 2 ^ k * t) (ht : Odd t)
    (hp : p.Prime) (hmod : p % 3 = 2) (hF : p ∣ Nat.fermatNumber k) : p ∈ S := by
  have hn : n ≠ 0 := hu.2.ne'
  have hp2 : p ≠ 2 := fun e => (Nat.odd_fermatNumber k).not_two_dvd_nat (e ▸ hF)
  have hp5 : p ≠ 5 := by
    rintro rfl
    have hc := Nat.coprime_fermatNumber_fermatNumber (show 1 ≠ k by omega)
    have h1 := Nat.eq_one_of_dvd_coprimes hc (show 5 ∣ Nat.fermatNumber 1 by decide) hF
    omega
  have hdiv : p ∣ 1 + 2 ^ n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two, ha, pow_mul, add_comm]
    exact hF.trans (by simpa [Nat.fermatNumber] using
      (Odd.nat_add_dvd_pow_add_pow (2 ^ 2 ^ k) 1 ht))
  let f (r : ℕ) := 1 + r ^ n.factorization r
  have balance : ∏ r ∈ n.primeFactors, f r = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hu
  have hpn : p ∣ n := by
    have hfg := Finset.dvd_prod_of_mem f (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn⟩)
    rw [balance] at hfg
    exact (hp.dvd_mul.mp (hdiv.trans hfg)).resolve_left fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  by_contra hnot
  have hsimp (q : ℕ) (hq : q.Prime) (hneq : q ≠ 2) (hqn : q ∣ n) (hnotS : q ∉ S) :
      n.factorization q = 1 := by
    have hpos := hq.factorization_pos_of_dvd hn hqn
    have hle : ¬ 2 ≤ n.factorization q := fun e =>
      hnotS ((hS q).mpr ⟨hq, hneq, (hq.pow_dvd_iff_le_factorization hn).mpr e⟩)
    omega
  have h5not : 5 ∉ S := fun h => by have := hge 5 h; omega
  have hf5 : f 5 = 6 := by
    simp [f, hsimp 5 (by decide) (by decide) h5 h5not]
  have hfp : f p = 1 + p := by
    simp [f, hsimp p hp hp2 hpn hnot]
  have hsub : ({p, 5} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩
    · rw [Finset.mem_singleton.mp hq]
      exact Nat.mem_primeFactors.mpr ⟨by decide, h5, hn⟩
  have hpair := Finset.prod_dvd_prod_of_subset _ _ f hsub
  rw [Finset.prod_pair hp5, hfp, hf5, balance] at hpair
  have h9 : 9 ∣ 2 * n := (mul_dvd_mul (show 3 ∣ 1 + p by omega) (show 3 ∣ 6 by decide)).trans hpair
  have h9n : 9 ∣ n := (show Nat.Coprime 9 2 by decide).dvd_of_dvd_mul_left h9
  have h3mem := (hS 3).mpr ⟨by decide, by decide, h9n⟩
  have := hge 3 h3mem
  omega

theorem exists_mem_fermat {n k t : ℕ} {S : Finset ℕ}
    (hu : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n) (h5 : 5 ∣ n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 25000 ≤ z)
    (hk : 4 ≤ k) (ha : padicValNat 2 n = 2 ^ k * t) (ht : Odd t) :
    ∃ p ∈ S, p.Prime ∧ p % 3 = 2 ∧ p ∣ Nat.fermatNumber k ∧
      ∃ j, p = j * 2 ^ (k + 2) + 1 := by
  obtain ⟨k', heq⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
  have hmod : Nat.fermatNumber k % 3 = 2 := by
    rw [heq, Nat.fermatNumber, pow_add, pow_one, mul_comm, pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  obtain ⟨p, hp, hF, hp3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 _ hmod
  exact ⟨p, mem_of_fermat_dvd hu h2 h5 hS hge hk ha ht hp hp3 hF, hp, hp3, hF,
    Nat.fermat_primeFactors_one_lt k p (by omega) hp hF⟩

end FermatKernel

theorem small_repeated_prime_of_product (S : Finset ℕ) (hcard : S.card ≤ 298)
    (hprod : (31653 / 31652 : ℚ) < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    ∃ z ∈ S, z < 47162223 := by
  by_contra! hlarge
  apply (not_le_of_gt hprod)
  calc
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ ∏ _z ∈ S, (1 + 5 / 47162223 : ℚ) := by
      apply Finset.prod_le_prod
      · intro z hz
        positivity
      · intro z hz
        have hz' : (47162223 : ℚ) ≤ z := by exact_mod_cast hlarge z hz
        exact add_le_add_right (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hz') _
    _ = (1 + 5 / 47162223 : ℚ) ^ S.card := by simp
    _ ≤ (1 + 5 / 47162223 : ℚ) ^ 298 :=
      pow_le_pow_right₀ (by norm_num) hcard
    _ ≤ 31653 / 31652 := by decide +kernel

-- In the exact sixteenth-power class of 65537, two odd factors of its
-- sixteenth power plus one force additional repeated prime powers.
lemma fourth_layer_successors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h65537 : 65537 ^ 16 ∣ n) (he : n.factorization 65537 % 32 = 16)
    (h17 : ¬ 17 ∣ n) (h29 : ¬ 29 ∣ n) (h4339 : ¬ 4339 ∣ n) :
    4365089 ^ 2 ∣ n ∧ 58689313 ^ 8 ∣ n := by
  have hp : Nat.Prime 65537 := by norm_num
  have hpn := (dvd_pow_self 65537 (by decide : 16 ≠ 0)).trans h65537
  have hq : Nat.Prime 4365089 := by
    apply lucas_certificate (a := 12) [(2,5), (7,1), (13,1), (1499,1)] (by decide)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> norm_num
    · norm_num only [Nat.reduceSub]
      reduce_mod_char
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;>
        norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
        reduce_mod_char <;> decide
  have hr : Nat.Prime 58689313 := by
    apply lucas_certificate (a := 5) [(2,5), (3,1), (11,1), (149,1), (373,1)] (by decide)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · norm_num only [Nat.reduceSub]
      reduce_mod_char
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl <;>
        norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
        reduce_mod_char <;> decide
  have hqn : 4365089 ∣ n := required_divisor hn hp hpn (d := 16) (by decide)
    (by decide +kernel) he
  have hrn : 58689313 ∣ n := required_divisor hn hp hpn (d := 16) (by decide)
    (by decide +kernel) he
  have hq1 := excluded_residue hn hq hqn (d := 1) (by decide) (by decide) h17
  have hr1 := excluded_residue hn hr hrn (d := 1) (by decide) (by decide) h4339
  have hr2 := excluded_residue hn hr hrn (d := 2) (by decide) (by decide) h29
  have hr4 := excluded_residue hn hr hrn (d := 4) (by decide) (by decide) h17
  have hq2 := lift_power_of_two (by decide) (one_dvd _) hq1
  have hr2' := lift_power_of_two (by decide) (one_dvd _) hr1
  have hr4' := lift_power_of_two (by decide) hr2' hr2
  have hr8 := lift_power_of_two (by decide) hr4' hr4
  exact ⟨power_divides hn hq hqn hq2, power_divides hn hr hrn hr8⟩

/-- The fourth Fermat layer with exact exponent class 16 at 65537. -/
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
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n →
    (126943 ∣ n → 126943 ^ 2 ∣ n) → (131071 ∣ n → 131071 ^ 2 ∣ n) →
    31653 / 31652 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 298 →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) →
    padicValNat 2 n % 32 = 16 → 65537 ^ 16 ∣ n →
    n.factorization 65537 % 32 = 16 → 4365089 ^ 2 ∣ n → 58689313 ^ 8 ∣ n →
    padicValNat 2 n ≤ A

/-- The fourth Fermat layer with exponent at 65537 divisible by 128. -/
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
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n →
    (126943 ∣ n → 126943 ^ 2 ∣ n) → (131071 ∣ n → 131071 ^ 2 ∣ n) →
    31653 / 31652 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 298 →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) →
    padicValNat 2 n % 32 = 16 → 65537 ^ 16 ∣ n →
    128 ∣ n.factorization 65537 →
    padicValNat 2 n ≤ A

/-- The sixth Fermat layer forces two distinct repeated primes. -/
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
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n →
    (126943 ∣ n → 126943 ^ 2 ∣ n) → (131071 ∣ n → 131071 ^ 2 ∣ n) →
    31653 / 31652 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 298 →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) →
    padicValNat 2 n % 128 = 64 → 67280421310721 ^ 8 ∣ n →
    (274177 ^ 4 ∣ n ∨ 137089 ^ 8 ∣ n) →
    padicValNat 2 n ≤ A

/-- Higher layers supply a prime of the Fermat factorization and a small repeated prime. -/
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
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n →
    (126943 ∣ n → 126943 ^ 2 ∣ n) → (131071 ∣ n → 131071 ^ 2 ∣ n) →
    31653 / 31652 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 298 →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) →
    ∀ k t : ℕ, 7 ≤ k → padicValNat 2 n = 2 ^ k * t → Odd t →
    (∀ z : ℕ, z.Prime → z % 3 = 2 → z ∣ Nat.fermatNumber k → z ∈ S) →
    ∀ p ∈ S, p.Prime → p % 3 = 2 → p ∣ Nat.fermatNumber k → 2 ^ (k + 2) ∣ p - 1 →
    (∃ q ∈ S, q < 47162223 ∧ (24 ≤ k → q ≠ p)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩ ⟨A4, hA4⟩
  refine ⟨max (max A1 A2) (max A3 A4), ?_⟩
  intro n hn hsq S hS hlarge hweight h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967
    h48 hthin hfloor h8191 hn7933 h16381 hn19423 h126 h131 hprod hcard hgap
  specialize hA1 n hn hsq S hS hlarge hweight h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967
    h48 hthin hfloor h8191 hn7933 h16381 hn19423 h126 h131 hprod hcard hgap
  specialize hA2 n hn hsq S hS hlarge hweight h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967
    h48 hthin hfloor h8191 hn7933 h16381 hn19423 h126 h131 hprod hcard hgap
  specialize hA3 n hn hsq S hS hlarge hweight h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967
    h48 hthin hfloor h8191 hn7933 h16381 hn19423 h126 h131 hprod hcard hgap
  specialize hA4 n hn hsq S hS hlarge hweight h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967
    h48 hthin hfloor h8191 hn7933 h16381 hn19423 h126 h131 hprod hcard hgap
  have belowFloor (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hlt : p < 25000) : ¬ p ^ 2 ∣ n :=
    fun hd => (not_lt_of_ge (hfloor p ((hS p).mpr ⟨hp, hp2, hd⟩))) hlt
  have absent (p : ℕ) (hp : p.Prime) (hlt : p < 25000)
      (hcore : p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 7 ∧ p ≠ 19 ∧ p ≠ 31 ∧ p ≠ 223 ∧
        p ≠ 607 ∧ p ≠ 3967 ∧ p ≠ 8191 ∧ p ≠ 16381) : ¬ p ∣ n := by
    intro hd
    have h := hgap p hp hd (belowFloor p hp hcore.1 hlt) (by omega)
    omega
  have absentFour : ∀ p ∈ ([11,17,43,47,107] : List ℕ), ¬ p ∣ n := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      exact absent _ (by norm_num) (by decide) (by decide)
  have absentSix : ∀ p ∈ ([13,17,79,109] : List ℕ), ¬ p ∣ n := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      exact absent _ (by norm_num) (by decide) (by decide)
  have squareFour : ∀ p ∈ ([5,19,257,641,1409] : List ℕ), ¬ p ^ 2 ∣ n := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      exact belowFloor _ (by norm_num) (by decide) (by decide)
  have squareSix : ∀ p ∈ ([5,19,157,313] : List ℕ), ¬ p ^ 2 ∣ n := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      exact belowFloor _ (by norm_num) (by decide) (by decide)
  by_cases hf : padicValNat 2 n % 32 = 16
  · obtain ⟨h65537, he | he⟩ := broad_fermat_four hn hf h19 squareFour absentFour
    · obtain ⟨hq, hr⟩ := fourth_layer_successors hn h65537 he
        (absent 17 (by norm_num) (by decide) (by decide))
        (absent 29 (by norm_num) (by decide) (by decide))
        (absent 4339 (by norm_num) (by decide) (by decide))
      exact (hA1 hf h65537 he hq hr).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (hA2 hf h65537 he).trans ((le_max_right _ _).trans (le_max_left _ _))
  by_cases hs : padicValNat 2 n % 128 = 64
  · obtain ⟨hq, hr⟩ := broad_fermat_six hn hs h19 squareSix absentSix
    exact (hA3 hs hq hr).trans ((le_max_left _ _).trans (le_max_right _ _))
  have ha : 0 < padicValNat 2 n := by omega
  obtain ⟨k, t, ht, hrep⟩ := Nat.exists_eq_two_pow_mul_odd ha.ne'
  have hk : 7 ≤ k := by
    by_contra! hsmall
    obtain ⟨u, hu⟩ := ht
    interval_cases k <;> norm_num at hrep <;> omega
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  obtain ⟨p, hpS, hp, hp3, hpF, j, hj⟩ :=
    FermatKernel.exists_mem_fermat hn h2 h5 hS hfloor (by omega) hrep ht
  have hcong : 2 ^ (k + 2) ∣ p - 1 := ⟨j, by rw [hj, Nat.add_sub_cancel, Nat.mul_comm]⟩
  obtain ⟨q, hqS, hql⟩ := small_repeated_prime_of_product S hcard hprod
  have hsep (hk24 : 24 ≤ k) : q ≠ p := by
    have hpow : 2 ^ 26 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hjpos : 1 ≤ j := by
      by_contra! hz
      have : j = 0 := by omega
      simp [this] at hj
      exact hp.ne_one hj
    have hl := Nat.mul_le_mul_right (2 ^ (k + 2)) hjpos
    norm_num at hpow hl
    omega
  exact (hA4 k t hk hrep ht
    (fun z hz hz3 hzF => FermatKernel.mem_of_fermat_dvd hn h2 h5 hS hfloor
      (by omega) hrep ht hz hz3 hzF) p hpS hp hp3 hpF hcong ⟨q, hqS, hql, hsep⟩).trans
    ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R2
