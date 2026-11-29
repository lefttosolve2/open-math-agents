import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- uses note #252007
/-! Each simple prime from the component of 2 receives its full multiplicity
there. Every prime shared with the exponent instead occurs at least twice
in the component. The two residual bounds separate these by coprimality. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1 (component_divisor no_second_source prime_gap)
open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)

lemma rootCongruence {k t p : ℕ} (pr : p.Prime) (oddPrime : p≠2) (low : 2≤k)
    (dv : p ∣ (2:ℕ)^(2^k*t)+1) : 2^(k+2)∣p-1 := by
  have : Fact p.Prime := ⟨pr⟩
  have src : p∣((2:ℕ)^t)^(2^k)+1 := by rwa [←pow_mul,Nat.mul_comm t]
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt pr oddPrime src
  have p8 : p%8=1 := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le' low
    rw [hi,add_assoc,pow_add,←mul_assoc] at hj
    omega
  obtain ⟨v,hv⟩ := (ZMod.exists_sq_eq_two_iff oddPrime).mpr (Or.inl p8)
  have vd : p∣(v^t).val^(2^(k+1))+1 := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,Nat.cast_pow] at src ⊢
    simp only [Nat.cast_pow,Nat.cast_ofNat] at src
    rw [ZMod.natCast_val,ZMod.cast_id,pow_succ',pow_mul,sq,←mul_pow,←hv]
    exact src
  obtain ⟨b,hb⟩ := Nat.pow_pow_add_primeFactors_one_lt pr oddPrime vd
  exact ⟨b,by rw [hb,Nat.add_sub_cancel,mul_comm]⟩

lemma sharedExponentSquare {a p : ℕ} (pr : p.Prime) (od : Odd p) (pa : p∣a) (pd : p∣2^a+1) :
    p^2 ∣ 2^a+1 := by
  have : Fact p.Prime := ⟨pr⟩
  obtain ⟨b,hb⟩ := pa
  let x := (2:ℕ)^b
  have eq : (2:ℕ)^a=x^p := by rw [hb,Nat.mul_comm p, pow_mul]
  have px : p∣x^p+1 := by simpa only [eq] using pd
  have base : p∣x+1 := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,Nat.cast_pow,ZMod.pow_card] at px
    simpa only [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one] using px
  have nx : ¬p∣x := fun dv=>pr.not_dvd_one ((Nat.dvd_add_right dv).mp base)
  have lte := padicValNat.pow_add_pow od base nx od
  rw [one_pow,padicValNat.self pr.one_lt] at lte
  have pos := pr.factorization_pos_of_dvd (Nat.succ_ne_zero x) base
  rw [Nat.factorization_def _ pr] at pos
  change 0<padicValNat p (x+1) at pos
  rw [eq]
  apply (pr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero (x^p))).mpr
  rw [Nat.factorization_def _ pr]
  change 2≤padicValNat p (x^p+1)
  omega

lemma simpleRootHasNoOtherSource {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∣ n) (hp : p.Prime) (hpn : p ∣ n) (hp2 : p ≠ 2)
    (hq : Odd q) (hsimple : ¬ q^2 ∣ n) (hroot : q ∣ 2^n.factorization 2 + 1) :
    ¬ q ∣ p^n.factorization p + 1 := by
  intro hpComponent
  obtain ⟨hpos, hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hprod
  have hsubset : ({p, 2} : Finset ℕ) ⊆ n.primeFactors := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hpos.ne'⟩,
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hpos.ne'⟩⟩
  have hpair := Finset.prod_dvd_prod_of_subset _ _ (fun r : ℕ => 1 + r^n.factorization r) hsubset
  rw [Finset.prod_insert (by simpa using hp2), Finset.prod_singleton, hprod] at hpair
  apply hsimple
  have hcop : (q^2).Coprime 2 := Nat.coprime_two_right.mpr (hq.pow)
  apply hcop.dvd_of_dvd_mul_left
  have hd := Nat.mul_dvd_mul hpComponent hroot
  rw [add_comm (p^n.factorization p) 1, add_comm (2^n.factorization 2) 1] at hd
  simpa only [pow_two] using hd.trans hpair

lemma excludeCofactor {n a k d q t : ℕ} (ha : a = 2^k * t)
    (hodd : Odd t) (hroot : 2^a + 1 ∣ n)
    (hdiv : q ∣ 2^(2^k*d) + 1) (hforbidden : ¬ q ∣ n) : ¬ d ∣ t := by
  rintro ⟨u, hu⟩
  have huOdd : Odd u := by
    rw [hu, Nat.odd_mul] at hodd
    exact hodd.2
  have hmultiple := huOdd.nat_add_dvd_pow_add_pow ((2 : ℕ)^(2^k*d)) 1
  have he : a = (2^k*d)*u := by rw [ha, hu, mul_assoc]
  rw [one_pow, ← pow_mul, ← he] at hmultiple
  exact hforbidden (hdiv.trans (hmultiple.trans hroot))

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let M := (2 : ℕ)^a + 1
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ a → a % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ a →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    128 ∣ a →
    (∃ k t z : ℕ, 7 ≤ k ∧ Odd t ∧ a = 2 ^ k * t ∧ z ∈ S ∧
      z % 3 = 2 ∧ z ∣ Nat.fermatNumber k ∧ 2 ^ (k + 2) ∣ z - 1) →
    (a % 256 = 128 → ∀ d ∈ ([7,9,15,19] : List ℕ), ¬ d ∣ a / 128) →
    (∀ q : ℕ, q.Prime → q ∣ M →
      (∀ k t : ℕ, 7 ≤ k → a = 2^k * t → 2^(k+2) ∣ q-1) ∧
      (q ∉ S → q % 3 = 1 ∧ ¬ q^2 ∣ M ∧
        ∀ p : ℕ, p.Prime → p ∣ n → p ≠ 2 → ¬ q ∣ p^n.factorization p + 1)) →
    (∀ t : ℕ, Odd t → a = 2^8 * t → ¬ 13 ∣ t) →
    (∀ t : ℕ, Odd t → a = 2^10 * t → ¬ 3 ∣ t) →
    a.Coprime M → a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let M := (2 : ℕ)^a + 1
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ a → a % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ a →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    128 ∣ a →
    (∃ k t z : ℕ, 7 ≤ k ∧ Odd t ∧ a = 2 ^ k * t ∧ z ∈ S ∧
      z % 3 = 2 ∧ z ∣ Nat.fermatNumber k ∧ 2 ^ (k + 2) ∣ z - 1) →
    (a % 256 = 128 → ∀ d ∈ ([7,9,15,19] : List ℕ), ¬ d ∣ a / 128) →
    (∀ q : ℕ, q.Prime → q ∣ M →
      (∀ k t : ℕ, 7 ≤ k → a = 2^k * t → 2^(k+2) ∣ q-1) ∧
      (q ∉ S → q % 3 = 1 ∧ ¬ q^2 ∣ M ∧
        ∀ p : ℕ, p.Prime → p ∣ n → p ≠ 2 → ¬ q ∣ p^n.factorization p + 1)) →
    (∀ t : ℕ, Odd t → a = 2^8 * t → ¬ 13 ∣ t) →
    (∀ t : ℕ, Odd t → a = 2^10 * t → ¬ 3 ∣ t) →
    (∃ q ∈ S, q ∣ a ∧ q^2 ∣ M) → a ≤ A

set_option maxRecDepth 10000 in
lemma cofactorEightDiv : 13313 ∣ (2 : ℕ)^(2^8*13) + 1 := by decide

set_option maxRecDepth 10000 in
lemma cofactorTenDiv : 12289 ∣ (2 : ℕ)^(2^10*3) + 1 := by decide

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hns S hS hadm rate h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 h48 hthin hge
    h8191 h7933 h19423 hgap h128 hF h7res
  let a := padicValNat 2 n
  let M := (2 : ℕ)^a + 1
  have he : n.factorization 2 = a := Nat.factorization_def _ Nat.prime_two
  have ha : 0 < a := lt_of_lt_of_le (by decide : 0 < 48) h48
  have hn2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; exact ha.ne')
  have hModd : Odd M := (even_two.pow_of_ne_zero ha.ne').add_one
  have hMcomponent : M ∣ 2^n.factorization 2 + 1 := by simpa only [he] using (dvd_refl M)
  have hMdiv : M ∣ n :=
    component_divisor hn Nat.prime_two hn2 (Nat.coprime_two_right.mpr hModd) hMcomponent
  have hSmallSimple {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hlt : p < 25000) : ¬ p^2 ∣ n :=
    fun h => (hge p ((hS p).mpr ⟨hp, hp2, h⟩)).not_gt hlt
  have h3simple := hSmallSimple Nat.prime_three (by decide) (by decide)
  have h5simple := hSmallSimple (by norm_num : Nat.Prime 5) (by decide) (by decide)
  have hProfile : ∀ q : ℕ, q.Prime → q ∣ M →
      (∀ k t : ℕ, 7 ≤ k → a = 2^k * t → 2^(k+2) ∣ q-1) ∧
      (q ∉ S → q % 3 = 1 ∧ ¬ q^2 ∣ M ∧
        ∀ p : ℕ, p.Prime → p ∣ n → p ≠ 2 → ¬ q ∣ p^n.factorization p + 1) := by
    intro q hq hqM
    have hq2 : q ≠ 2 := fun h => hModd.not_two_dvd_nat (h ▸ hqM)
    have hqOdd : Odd q := Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left hq2)
    have hqCong (k t : ℕ) (hk : 7 ≤ k) (ht : a = 2^k * t) : 2^(k+2) ∣ q-1 :=
      rootCongruence (k := k) (t := t) hq hq2 (by omega) (by simpa only [M, ht] using hqM)
    refine ⟨hqCong, ?_⟩
    intro hqNotS
    have hqLarge : 512 < q := by
      obtain ⟨k, t, z, hk, _, ht, _⟩ := hF
      have hpow : (2 : ℕ)^9 ≤ 2^(k+2) := Nat.pow_le_pow_right (by decide) (by omega)
      have hmin := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) (hqCong k t hk ht)
      norm_num at hpow
      omega
    have hqSimple : ¬ q^2 ∣ n := fun h => hqNotS ((hS q).mpr ⟨hq, hq2, h⟩)
    have hqN := hqM.trans hMdiv
    have hn0 := (sum_udiv_of_isUnitaryPerfect hn).1.ne'
    have hpos := hq.factorization_pos_of_dvd hn0 hqN
    have hmax := mt (hq.pow_dvd_iff_le_factorization hn0).mpr hqSimple
    have hOne : n.factorization q = 1 := by omega
    have hNotTwo : q % 3 ≠ 2 := by
      intro hr
      have hBlocked := no_second_source (d := 1) (s := 3) (r := 5) hn hq hqN (by omega)
        (by norm_num) h5 h5simple (by decide) (by decide) h3simple
        (by simpa only [pow_one] using (show 3 ∣ q+1 by omega))
      exact hBlocked (by rw [hOne])
    have hNotZero : q % 3 ≠ 0 := by
      intro hz
      have hq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero hz)
      omega
    refine ⟨by omega, fun h => hqSimple (h.trans hMdiv), ?_⟩
    intro p hp hpn hp2
    exact simpleRootHasNoOtherSource hn hn2 hp hpn hp2 hqOdd hqSimple (hqM.trans hMcomponent)
  have hEight (t : ℕ) (ho : Odd t) (ht : a = 2^8 * t) : ¬ 13 ∣ t :=
    excludeCofactor (k := 8) (d := 13) ht ho hMdiv (q := 13313) cofactorEightDiv
      (prime_gap hS hge hgap (by norm_num) (by decide) (by decide))
  have hTen (t : ℕ) (ho : Odd t) (ht : a = 2^10 * t) : ¬ 3 ∣ t :=
    excludeCofactor (k := 10) (d := 3) ht ho hMdiv (q := 12289) cofactorTenDiv
      (prime_gap hS hge hgap (by norm_num) (by decide) (by decide))
  by_cases hCoprime : a.Coprime M
  · exact (hA n hn hns S hS hadm rate h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 h48
      hthin hge h8191 h7933 h19423 hgap h128 hF h7res hProfile hEight hTen hCoprime).trans (le_max_left A B)
  · have hShared : ∃ q ∈ S, q ∣ a ∧ q^2 ∣ M := by
      obtain ⟨q, hq, hqa, hqM⟩ := Nat.Prime.not_coprime_iff_dvd.mp hCoprime
      have hq2 : q ≠ 2 := fun h => hModd.not_two_dvd_nat (h ▸ hqM)
      have hqOdd : Odd q := Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left hq2)
      have hsq : q^2 ∣ M := sharedExponentSquare hq hqOdd hqa hqM
      exact ⟨q, (hS q).mpr ⟨hq, hq2, hsq.trans hMdiv⟩, hqa, hsq⟩
    exact (hB n hn hns S hS hadm rate h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 h48
      hthin hge h8191 h7933 h19423 hgap h128 hF h7res hProfile hEight hTen hShared).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R2
