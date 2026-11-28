import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

/-!
Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R3 of step
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.
Credit: @DPS0340

Partitions the simple-3, even-a branch (n.factorization 3 = 1, a even, unique odd-exponent
prime q ≡ 2 mod 3 with q % 9 ≠ 8 and ¬ 3 ∣ e(q)) into four mutually disjoint structural
cases by the 2-adic valuation of a and whether q = 5, completely orthogonal to .R1 and .R2:
  * Unconditionally proves 2 ≤ a, source_of_repeated, and fermat_src (every prime c ≡ 2 mod 3
    dividing 2 ^ a + 1 satisfies c = q ∨ c ∈ S, and such a c exists).
  * H1 (a % 4 = 2, q = 5): fixes q = 5 with odd e(5) not divisible by 3; proves
    a % 12 = 6 → 13 ∣ n, a % 20 = 10 → 5 ∈ S ∧ 41 ∈ S, and a % 28 = 14 → 29 ∈ S ∧ 113 ∈ S.
  * H2 (a % 4 = 2, q ≠ 5): forces 5 ∈ S with even exponent; proves e(5) % 4 = 2 → 13 ∣ n,
    e(5) % 8 = 4 → 313 ∣ n, a % 12 = 6 → 13 ∣ n, and a % 20 = 10 → (41 = q ∨ 41 ∈ S).
  * H3 (a % 8 = 4): since 17 % 9 = 8 ≠ q % 9, forces 17 ∈ S with even exponent; proves
    e(17) % 4 = 2 → (5 = q ∨ 5 ∈ S) ∧ (29 = q ∨ 29 ∈ S), e(17) % 8 = 4 → 41761 ∣ n,
    and a % 24 = 12 → 241 ∣ n.
  * H4 (8 ∣ a): forces 8 ≤ a, a % 16 = 8 → (257 = q ∨ 257 ∈ S), a % 48 = 24 → 97 ∣ n ∧ 673 ∣ n,
    and since 65537 % 9 = 8 ≠ q % 9, a % 32 = 16 → 65537 ∈ S ∧ Even (e(65537)).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R3

namespace Erdos1052H3R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect
  one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos cop2
  dvd_of_dvd_two_mul dvd_two_mul_of_src pmod_two_even)

theorem factor_dvd_n {n p d c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hc : c.Prime) (hc2 : c ≠ 2)
    (hmod : n.factorization p % (2 * d) = d) (hdvd : c ∣ 1 + p ^ d) : c ∣ n := by
  have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, h.2.ne'⟩
  exact dvd_of_dvd_two_mul (cop2 hc hc2)
    (dvd_two_mul_of_src h hpf (hdvd.trans (one_add_pow_dvd_of_odd_mul hmod)))

theorem sq_dvd_n {n p d c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hc : c.Prime) (hc2 : c ≠ 2)
    (hmod : n.factorization p % (2 * d) = d) (hdvd : c ^ 2 ∣ 1 + p ^ d) : c ^ 2 ∣ n := by
  have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, h.2.ne'⟩
  have hcop : Nat.Coprime (c ^ 2) 2 := (cop2 hc hc2).pow_left 2
  exact hcop.dvd_of_dvd_mul_left
    (dvd_two_mul_of_src h hpf (hdvd.trans (one_add_pow_dvd_of_odd_mul hmod)))

theorem mem_S_of_ne_q {n q c : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (huniq : ∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q)
    (hcp : c.Prime) (hc2 : c ≠ 2) (hc3 : c % 3 = 2) (hcq : c ≠ q) (hcn : c ∣ n) :
    c ∈ S ∧ n.factorization c % 2 = 0 := by
  have hpf : c ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hcp, hcn, h.2.ne'⟩
  have hpos := fact_pos hpf
  have hev : n.factorization c % 2 = 0 := by
    by_contra ho
    exact hcq (huniq c hpf hc3 (by omega))
  exact ⟨(hS c).mpr ⟨hcp, hc2, (hcp.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩, hev⟩

theorem eq_q_or_mem_S {n q c : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (huniq : ∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q)
    (hcp : c.Prime) (hc2 : c ≠ 2) (hc3 : c % 3 = 2) (hcn : c ∣ n) : c = q ∨ c ∈ S := by
  by_cases hcq : c = q
  · exact Or.inl hcq
  · exact Or.inr (mem_S_of_ne_q h hS huniq hcp hc2 hc3 hcq hcn).1

theorem fermat_src {n q c : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (huniq : ∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q)
    (hcp : c.Prime) (hc3 : c % 3 = 2) (hcd : c ∣ 2 ^ padicValNat 2 n + 1) :
    c = q ∨ c ∈ S := by
  have hn : n ≠ 0 := h.2.ne'
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn⟩
  have ha1 := fact_pos h2pf
  rw [← fact2_eq n] at hcd
  have hc2 : c ≠ 2 := by
    rintro rfl
    have h2d : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    have : 2 ∣ 1 := (Nat.dvd_add_right h2d).mp hcd
    omega
  have hcn : c ∣ n := dvd_of_dvd_two_mul (cop2 hcp hc2)
    (dvd_two_mul_of_src h h2pf (by rw [add_comm]; exact hcd))
  exact eq_q_or_mem_S h hS huniq hcp hc2 hc3 hcn

theorem fermat_exists {n : ℕ} (he : padicValNat 2 n % 2 = 0) :
    ∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 := by
  have h2m : (2 ^ padicValNat 2 n + 1) % 3 = 2 := by
    have := pmod_two_even (q := 2) (e := padicValNat 2 n) (by decide) he; omega
  obtain ⟨c, hcp, hcd, hc3⟩ := exists_prime_mod3 _ h2m
  exact ⟨c, hcp, hc3, hcd⟩

theorem source_of_repeated {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hz2 : z ≠ 2)
    (hzz : z ^ 2 ∣ n) :
    z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p := by
  have hn : n ≠ 0 := h.2.ne'
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn⟩
  have E := prod_eq_two_mul h
  rw [← Finset.mul_prod_erase _ _ h2pf] at E
  by_cases hex : ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p
  · exact Or.inr hex
  · left
    have hR : ¬ z ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
      intro hd
      obtain ⟨p, hp, hzp⟩ := (Prime.dvd_finsetProd_iff hz.prime _).mp hd
      have hp1 := Finset.mem_of_mem_erase hp
      by_cases hpz : p = z
      · subst hpz
        have he := fact_pos hp1
        have h1 : p ∣ p ^ n.factorization p := dvd_pow_self p (by omega)
        have : p ∣ 1 := (Nat.dvd_add_right h1).mp (by rw [add_comm]; exact hzp)
        exact hz.one_lt.ne' (Nat.dvd_one.mp this)
      · exact hex ⟨p, hp1, Finset.ne_of_mem_erase hp, hpz, hzp⟩
    have hcop : Nat.Coprime (z ^ 2) (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hz).mpr hR)
    have hd : z ^ 2 ∣ (1 + 2 ^ n.factorization 2) *
        ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
      rw [E]; exact Dvd.dvd.mul_left hzz 2
    have := hcop.dvd_of_dvd_mul_right hd
    rwa [add_comm, fact2_eq n] at this

theorem even_a_split {a : ℕ} (ha1 : 1 ≤ a) (hev : a % 2 = 0) :
    2 ≤ a ∧ (a % 4 = 2 ∨ a % 8 = 4 ∨ (8 ∣ a ∧ 8 ≤ a)) := by
  omega

end Erdos1052H3R3

-- H1: 3 simple, a = 2 mod 4, unique odd-exponent 2-mod-3 prime is q = 5.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 4 = 2 → 2 ≤ padicValNat 2 n →
    5 ∈ n.primeFactors → n.factorization 5 % 2 = 1 → n.factorization 5 % 3 ≠ 0 →
    (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = 5) →
    (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = 5 ∨ c ∈ S) →
    (padicValNat 2 n % 12 = 6 → 13 ∣ n) →
    (padicValNat 2 n % 20 = 10 → 5 ∈ S ∧ 41 ∈ S) →
    (padicValNat 2 n % 28 = 14 → 29 ∈ S ∧ 113 ∈ S) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

-- H2: 3 simple, a = 2 mod 4, q != 5, forcing 5 in S with even exponent.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 4 = 2 → 2 ≤ padicValNat 2 n →
    5 ∈ S → n.factorization 5 % 2 = 0 →
    (n.factorization 5 % 4 = 2 → 13 ∣ n) → (n.factorization 5 % 8 = 4 → 313 ∣ n) →
    (padicValNat 2 n % 12 = 6 → 13 ∣ n) →
    (∃ q ∈ n.primeFactors, q ≠ 5 ∧ q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧ q % 9 ≠ 8 ∧
      n.factorization q % 3 ≠ 0 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 20 = 10 → 41 = q ∨ 41 ∈ S)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

-- H3: 3 simple, a = 4 mod 8, forcing 17 in S with even exponent (since 17 % 9 = 8 != q % 9).
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 8 = 4 → 4 ≤ padicValNat 2 n →
    17 ∈ S → n.factorization 17 % 2 = 0 →
    (n.factorization 17 % 8 = 4 → 41761 ∣ n) →
    (padicValNat 2 n % 24 = 12 → 241 ∣ n) →
    (∃ q ∈ n.primeFactors, q ≠ 17 ∧ q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧ q % 9 ≠ 8 ∧
      n.factorization q % 3 ≠ 0 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.factorization 17 % 4 = 2 → (5 = q ∨ 5 ∈ S) ∧ (29 = q ∨ 29 ∈ S))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

-- H4: 3 simple, 8 | a, with forced Fermat kernel clauses for 257 and 65537.
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → 8 ∣ padicValNat 2 n → 8 ≤ padicValNat 2 n →
    (padicValNat 2 n % 48 = 24 → 97 ∣ n ∧ 673 ∣ n) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S ∧ n.factorization 65537 % 2 = 0) →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧ q % 9 ≠ 8 ∧
      n.factorization q % 3 ≠ 0 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 16 = 8 → 257 = q ∨ 257 ∈ S)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.H3 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max A1 A2) (max A3 A4), fun n h S hS hc hna h3f hev hqex => ?_⟩
  obtain ⟨q, hqpf, hq3, hqo, hq9, hqe3, _, huniq⟩ := hqex
  have h2n : 2 ∣ n := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, h.2.ne'⟩
  have hf2 : n.factorization 2 = padicValNat 2 n :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact2_eq n
  have ha1 : 1 ≤ padicValNat 2 n := by
    rw [← hf2]; exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos h2pf
  have hsrc : ∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p := fun z hzm => by
    obtain ⟨hzp, hz2, hzz⟩ := (hS z).mp hzm
    exact Erdos1052H3R3.source_of_repeated h hzp hz2 hzz
  have hfsrc : ∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S :=
    fun c hcp hc3 hcd => Erdos1052H3R3.fermat_src h hS huniq hcp hc3 hcd
  obtain ⟨ha2, hsplit⟩ := Erdos1052H3R3.even_a_split ha1 hev
  rcases hsplit with ha4 | ha8 | ⟨h8d, h8le⟩
  · have h5n : 5 ∣ n := Erdos1052H3R3.factor_dvd_n (d := 2) h Nat.prime_two h2n
      (by norm_num) (by decide) (hf2 ▸ ha4) (by norm_num)
    have h12 : padicValNat 2 n % 12 = 6 → 13 ∣ n := fun hm =>
      Erdos1052H3R3.factor_dvd_n (d := 6) h Nat.prime_two h2n
        (by norm_num) (by decide) (hf2 ▸ hm) (by norm_num)
    by_cases hq5 : q = 5
    · subst hq5
      have h20 : padicValNat 2 n % 20 = 10 → 5 ∈ S ∧ 41 ∈ S := fun hm =>
        ⟨(hS 5).mpr ⟨by norm_num, by decide,
          Erdos1052H3R3.sq_dvd_n (d := 10) h Nat.prime_two h2n
            (by norm_num) (by decide) (hf2 ▸ hm) (by norm_num)⟩,
         (Erdos1052H3R3.mem_S_of_ne_q h hS huniq (by norm_num) (by decide) (by decide) (by decide)
          (Erdos1052H3R3.factor_dvd_n (d := 10) h Nat.prime_two h2n
            (by norm_num) (by decide) (hf2 ▸ hm) (by norm_num))).1⟩
      have h28 : padicValNat 2 n % 28 = 14 → 29 ∈ S ∧ 113 ∈ S := fun hm =>
        ⟨(Erdos1052H3R3.mem_S_of_ne_q h hS huniq (by norm_num) (by decide) (by decide) (by decide)
          (Erdos1052H3R3.factor_dvd_n (d := 14) h Nat.prime_two h2n
            (by norm_num) (by decide) (hf2 ▸ hm) (by norm_num))).1,
         (Erdos1052H3R3.mem_S_of_ne_q h hS huniq (by norm_num) (by decide) (by decide) (by decide)
          (Erdos1052H3R3.factor_dvd_n (d := 14) h Nat.prime_two h2n
            (by norm_num) (by decide) (hf2 ▸ hm) (by norm_num))).1⟩
      exact (h1 n h S hS hc hna h3f ha4 ha2 hqpf hqo hqe3 huniq hfsrc h12 h20 h28 hsrc).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · obtain ⟨h5S, h5ev⟩ :=
        Erdos1052H3R3.mem_S_of_ne_q h hS huniq (by norm_num) (by decide) (by decide) (Ne.symm hq5) h5n
      have h5m4 : n.factorization 5 % 4 = 2 → 13 ∣ n := fun hm =>
        Erdos1052H3R3.factor_dvd_n (d := 2) h (by norm_num) h5n (by norm_num) (by decide) hm (by norm_num)
      have h5m8 : n.factorization 5 % 8 = 4 → 313 ∣ n := fun hm =>
        Erdos1052H3R3.factor_dvd_n (d := 4) h (by norm_num) h5n (by norm_num) (by decide) hm (by norm_num)
      have h20 : padicValNat 2 n % 20 = 10 → 41 = q ∨ 41 ∈ S := fun hm =>
        Erdos1052H3R3.eq_q_or_mem_S h hS huniq (by norm_num) (by decide) (by decide)
          (Erdos1052H3R3.factor_dvd_n (d := 10) h Nat.prime_two h2n
            (by norm_num) (by decide) (hf2 ▸ hm) (by norm_num))
      exact (h2 n h S hS hc hna h3f ha4 ha2 h5S h5ev h5m4 h5m8 h12
        ⟨q, hqpf, hq5, hq3, hqo, hq9, hqe3, huniq, hfsrc, h20⟩ hsrc).trans
        ((le_max_right _ _).trans (le_max_left _ _))
  · have ha4le : 4 ≤ padicValNat 2 n := by omega
    have hq17 : q ≠ 17 := fun h17 => hq9 (by rw [h17])
    have h17n : 17 ∣ n := Erdos1052H3R3.factor_dvd_n (d := 4) h Nat.prime_two h2n
      (by norm_num) (by decide) (hf2 ▸ ha8) (by norm_num)
    obtain ⟨h17S, h17ev⟩ :=
      Erdos1052H3R3.mem_S_of_ne_q h hS huniq (by norm_num) (by decide) (by decide) (Ne.symm hq17) h17n
    have h17m8 : n.factorization 17 % 8 = 4 → 41761 ∣ n := fun hm =>
      Erdos1052H3R3.factor_dvd_n (d := 4) h (by norm_num) h17n (by norm_num) (by decide) hm (by norm_num)
    have h24 : padicValNat 2 n % 24 = 12 → 241 ∣ n := fun hm =>
      Erdos1052H3R3.factor_dvd_n (d := 12) h Nat.prime_two h2n
        (by norm_num) (by decide) (hf2 ▸ hm) (by norm_num)
    have h17m4 : n.factorization 17 % 4 = 2 → (5 = q ∨ 5 ∈ S) ∧ (29 = q ∨ 29 ∈ S) := fun hm =>
      ⟨Erdos1052H3R3.eq_q_or_mem_S h hS huniq (by norm_num) (by decide) (by decide)
        (Erdos1052H3R3.factor_dvd_n (d := 2) h (by norm_num) h17n (by norm_num) (by decide) hm (by norm_num)),
       Erdos1052H3R3.eq_q_or_mem_S h hS huniq (by norm_num) (by decide) (by decide)
        (Erdos1052H3R3.factor_dvd_n (d := 2) h (by norm_num) h17n (by norm_num) (by decide) hm (by norm_num))⟩
    exact (h3 n h S hS hc hna h3f ha8 ha4le h17S h17ev h17m8 h24
      ⟨q, hqpf, hq17, hq3, hqo, hq9, hqe3, huniq, hfsrc, h17m4⟩ hsrc).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · have h48 : padicValNat 2 n % 48 = 24 → 97 ∣ n ∧ 673 ∣ n := fun hm =>
      ⟨Erdos1052H3R3.factor_dvd_n (d := 24) h Nat.prime_two h2n
        (by norm_num) (by decide) (hf2 ▸ hm) (by norm_num),
       Erdos1052H3R3.factor_dvd_n (d := 24) h Nat.prime_two h2n
        (by norm_num) (by decide) (hf2 ▸ hm) (by norm_num)⟩
    have h65537 : padicValNat 2 n % 32 = 16 → 65537 ∈ S ∧ n.factorization 65537 % 2 = 0 := fun hm =>
      Erdos1052H3R3.mem_S_of_ne_q h hS huniq (by norm_num) (by decide) (by decide)
        (fun h65 => hq9 (by rw [← h65]))
        (Erdos1052H3R3.factor_dvd_n (d := 16) h Nat.prime_two h2n
          (by norm_num) (by decide) (hf2 ▸ hm) (by norm_num))
    have h257 : padicValNat 2 n % 16 = 8 → 257 = q ∨ 257 ∈ S := fun hm =>
      Erdos1052H3R3.eq_q_or_mem_S h hS huniq (by norm_num) (by decide) (by decide)
        (Erdos1052H3R3.factor_dvd_n (d := 8) h Nat.prime_two h2n
          (by norm_num) (by decide) (hf2 ▸ hm) (by norm_num))
    obtain ⟨c, hcp, hc3, hcd⟩ := Erdos1052H3R3.fermat_exists hev
    exact (h4 n h S hS hc hna h3f h8d h8le h48 h65537
      ⟨q, hqpf, hq3, hqo, hq9, hqe3, huniq, ⟨c, hcp, hc3, hcd, hfsrc c hcp hc3 hcd⟩, hfsrc, h257⟩ hsrc).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R3
