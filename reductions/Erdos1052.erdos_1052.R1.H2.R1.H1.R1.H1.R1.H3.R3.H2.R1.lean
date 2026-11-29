import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3

/-!
Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R3.H2.R1:
decomposes the {2, 3}-smooth terminal primes outside {5, 7} into pure Mersenne terminals
(p + 1 = 2^k, 31 <= p) and 3-divisible smooth terminals (3 | p + 1, 11 <= p, count + 1 <= e_3),
while deriving genuine balance-equation exclusions:
- not (a % 4 = 2 and e % 4 = 2) (otherwise 5^2 divides (2^a + 1) * (1 + 3^e));
- e % 48 != 24 (97 | 1 + 3^e and 7^2 | 97 + 1);
- a % 144 != 72 (97 | 2^a + 1 and 7^2 | 97 + 1);
- a % 4096 != 2048 (974849 | 2^a + 1 and 5^2 | 974849 + 1);
- e % 512 != 256 (12289 | 1 + 3^e -> 1229 in P, giving 5 | 12289 + 1 and 5 | 1229 + 1).
Credit: @rterzini
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one facts one_add_pow_dvd_of_odd_mul)

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if e = 0 then 1 % m
    else
      let h := powModFuel fuel b (e / 2) m
      if e % 2 = 0 then (h * h) % m else ((h * h) % m * (b % m)) % m

private lemma powModFuel_eq (b m : ℕ) : ∀ fuel e : ℕ, e < 2 ^ fuel → powModFuel fuel b e m = b ^ e % m
  | 0, e, he => by
    have h0 : e = 0 := by omega
    subst h0; simp [powModFuel]
  | fuel + 1, e, he => by
    unfold powModFuel
    by_cases h0 : e = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hlt : e / 2 < 2 ^ fuel := by
        have h2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
        omega
      rw [powModFuel_eq b m fuel (e / 2) hlt]
      by_cases hpar : e % 2 = 0
      · simp only [hpar, ↓reduceIte]
        have heq : e = e / 2 + e / 2 := by omega
        conv_rhs => rw [heq, pow_add]
        exact (Nat.mul_mod _ _ _).symm
      · simp only [hpar, ↓reduceIte]
        have heq : e = e / 2 + e / 2 + 1 := by omega
        conv_rhs => rw [heq, pow_add, pow_add, pow_one]
        rw [Nat.mul_mod (b ^ (e / 2) * b ^ (e / 2)) b, Nat.mul_mod (b ^ (e / 2))]

private lemma dvd_one_add_pow_of_powMod {b e p : ℕ} (hp : 1 < p) (he : e < 2 ^ 20)
    (h : powModFuel 20 b e p = p - 1) : p ∣ 1 + b ^ e := by
  rw [powModFuel_eq b p 20 e he] at h
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_comm 1, Nat.add_mod, h, Nat.mod_eq_of_lt hp]
  have h1 : p - 1 + 1 = p := by omega
  rw [h1, Nat.mod_self]

private lemma sum_v3_le_e {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hE : (2 ^ a + 1) * (1 + 3 ^ e) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 3 ^ e * (∏ p ∈ P, p)) :
    ∑ p ∈ P, (p + 1).factorization 3 ≤ e := by
  have hP_ne0 : ∀ p ∈ P, p ≠ 0 := fun p hp => (hP p hp).1.ne_zero
  have hP1_ne0 : ∀ p ∈ P, p + 1 ≠ 0 := fun p _ => by omega
  have hprodP_ne0 : (∏ p ∈ P, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hP_ne0
  have hprodP1_ne0 : (∏ p ∈ P, (p + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hP1_ne0
  have hL := congrArg (fun x => x.factorization 3) hE
  rw [Nat.factorization_mul (by positivity) hprodP1_ne0,
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) hprodP_ne0,
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_prod hP1_ne0,
      Nat.factorization_prod hP_ne0] at hL
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply] at hL
  have h2f : (2 ^ (a + 1)).factorization 3 = 0 := by
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_apply]
    simp
  have h3f : (3 ^ e).factorization 3 = e := by
    rw [Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_apply]
    simp
  have hPf : ∑ p ∈ P, p.factorization 3 = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    rw [(hP p hp).1.factorization, Finsupp.single_apply]
    simp [(hP p hp).2.2]
  rw [h2f, h3f, hPf] at hL
  omega

private lemma not_both_mod4_eq2 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hE : (2 ^ a + 1) * (1 + 3 ^ e) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 3 ^ e * (∏ p ∈ P, p)) :
    ¬ (a % 4 = 2 ∧ e % 4 = 2) := by
  rintro ⟨ha4, he4⟩
  have h5a : 5 ∣ 2 ^ a + 1 := by
    have := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 2) (e := a) ha4
    simpa only [Nat.add_comm 1, show (2 : ℕ) ^ 2 + 1 = 5 by decide] using this
  have h5e : 5 ∣ 1 + 3 ^ e :=
    (by decide : 5 ∣ 1 + 3 ^ 2).trans (one_add_pow_dvd_of_odd_mul (z := 3) (e0 := 2) (e := e) he4)
  have hP_ne0 : ∀ p ∈ P, p ≠ 0 := fun p hp => (hP p hp).1.ne_zero
  have hP1_ne0 : ∀ p ∈ P, p + 1 ≠ 0 := fun p _ => by omega
  have hprodP_ne0 : (∏ p ∈ P, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hP_ne0
  have hprodP1_ne0 : (∏ p ∈ P, (p + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hP1_ne0
  have hL := congrArg (fun x => x.factorization 5) hE
  rw [Nat.factorization_mul (by positivity) hprodP1_ne0,
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) hprodP_ne0,
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_prod hP_ne0] at hL
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply] at hL
  have hp5 : Nat.Prime 5 := by norm_num
  have hv5a : 1 ≤ (2 ^ a + 1).factorization 5 := hp5.factorization_pos_of_dvd (by positivity) h5a
  have hv5e : 1 ≤ (1 + 3 ^ e).factorization 5 := hp5.factorization_pos_of_dvd (by positivity) h5e
  have h2f : (2 ^ (a + 1)).factorization 5 = 0 := by
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_apply]; simp
  have h3f : (3 ^ e).factorization 5 = 0 := by
    rw [Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_apply]; simp
  have hPf : ∑ p ∈ P, p.factorization 5 ≤ 1 := by
    have hcongr : ∑ p ∈ P, p.factorization 5 = ∑ p ∈ P, if p = 5 then 1 else 0 := by
      refine Finset.sum_congr rfl (fun p hp => ?_)
      rw [(hP p hp).1.factorization, Finsupp.single_apply]
    rw [hcongr, Finset.sum_ite_eq']
    split_ifs <;> omega
  rw [h2f, h3f] at hL
  omega

private lemma mersenne_ge31 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hp5 : p ≠ 5) (hp7 : p ≠ 7)
    (hpf : (p + 1).primeFactors ⊆ ({2, 3} : Finset ℕ)) (hnot3 : ¬ 3 ∣ p + 1) :
    p + 1 = 2 ^ (p + 1).factorization 2 ∧ 31 ≤ p := by
  have hp1_ne : p + 1 ≠ 0 := by omega
  have hprod := Nat.prod_factorization_pow_eq_self hp1_ne
  rw [Finsupp.prod] at hprod
  have hsupp : (p + 1).factorization.support ⊆ ({2} : Finset ℕ) := by
    rw [Nat.support_factorization]
    intro r hr
    have h23 := hpf hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at h23 ⊢
    rcases h23 with rfl | rfl
    · rfl
    · exact absurd (Nat.dvd_of_mem_primeFactors hr) hnot3
  have h1 : (∏ q ∈ (p + 1).factorization.support, q ^ (p + 1).factorization q) =
      ∏ q ∈ ({2} : Finset ℕ), q ^ (p + 1).factorization q :=
    Finset.prod_subset hsupp (fun q _ hq => by
      have hz : (p + 1).factorization q = 0 := Finsupp.notMem_support_iff.mp hq
      rw [hz, pow_zero])
  rw [Finset.prod_singleton] at h1
  have hpow : p + 1 = 2 ^ (p + 1).factorization 2 := by rw [← h1]; exact hprod.symm
  refine ⟨hpow, ?_⟩
  by_contra hlt
  push Not at hlt
  have hge2 := hp.two_le
  have hlt5 : (p + 1).factorization 2 < 5 := by
    by_contra h5
    push Not at h5
    have h32 : 32 ≤ 2 ^ (p + 1).factorization 2 :=
      (by decide : 32 ≤ 2 ^ 5).trans (Nat.pow_le_pow_right (by decide) h5)
    omega
  interval_cases (p + 1).factorization 2
  · omega
  · omega
  · omega
  · omega
  · have hp15 : p = 15 := by omega
    subst hp15
    exact absurd hp (by decide)

private lemma smooth3_ge11 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hp5 : p ≠ 5) (hp7 : p ≠ 7) : 11 ≤ p := by
  have h2 := hp.two_le
  have h4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
  have h6 : p ≠ 6 := fun h => by subst h; exact absurd hp (by decide)
  have h8 : p ≠ 8 := fun h => by subst h; exact absurd hp (by decide)
  have h9 : p ≠ 9 := fun h => by subst h; exact absurd hp (by decide)
  have h10 : p ≠ 10 := fun h => by subst h; exact absurd hp (by decide)
  omega

/-- Pure Mersenne terminals p + 1 = 2^k with 31 <= p, equipped with balance exclusions. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    200 < n.factorization 3 → 35 ∣ n →
    ¬ (padicValNat 2 n % 4 = 2 ∧ n.factorization 3 % 4 = 2) →
    n.factorization 3 % 48 ≠ 24 → n.factorization 3 % 512 ≠ 256 →
    padicValNat 2 n % 144 ≠ 72 → padicValNat 2 n % 4096 ≠ 2048 →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37,
        38, 39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73,
        74, 76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116,
        118, 121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    let P := (n.primeFactors.erase 2).filter (fun r => r ≠ 3)
    (P.filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2 ∧ 31 ≤ p)).card ≤ L

/-- 3-divisible {2, 3}-smooth terminals p >= 11, equipped with balance exclusions and e_3 budget bound. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    200 < n.factorization 3 → 35 ∣ n →
    ¬ (padicValNat 2 n % 4 = 2 ∧ n.factorization 3 % 4 = 2) →
    n.factorization 3 % 48 ≠ 24 → n.factorization 3 % 512 ≠ 256 →
    padicValNat 2 n % 144 ≠ 72 → padicValNat 2 n % 4096 ≠ 2048 →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37,
        38, 39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73,
        74, 76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116,
        118, 121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    let P := (n.primeFactors.erase 2).filter (fun r => r ≠ 3)
    let T1 := P.filter (fun p => (p + 1).primeFactors ⊆ ({2, 3} : Finset ℕ) ∧ 3 ∣ p + 1 ∧ 11 ≤ p)
    T1.card + 1 ≤ n.factorization 3 → T1.card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3.H2 := by
  rintro ⟨L1, hL1⟩ ⟨L2, hL2⟩
  refine ⟨L1 + L2, ?_⟩
  intro n hn hker he200 hesieve hasieve h35
  let a := padicValNat 2 n
  let e := n.factorization 3
  have hnz : n ≠ 0 := hn.2.ne'
  have h3dvd : 3 ∣ n := Nat.dvd_of_factorization_pos (by dsimp [e]; omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3dvd, hnz⟩
  have hsimp : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hnz (Nat.dvd_of_mem_primeFactors hr)
    have hlt2 : ¬ 2 ≤ n.factorization r := fun h2 =>
      hr3 ((hker r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hnz).mpr h2⟩)
    omega
  let P0 := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  let P := (n.primeFactors.erase 2).filter (fun r => r ≠ 3)
  have hPeq : P0 = P := by
    ext r; simp only [P0, P, Finset.mem_filter, Finset.mem_singleton]
  obtain ⟨hP_odd, hbal⟩ := kernel_balance_one hn h3pf (by decide) hsimp
  have hE : (2 ^ a + 1) * (1 + 3 ^ e) * (∏ p ∈ P0, (p + 1)) =
      2 ^ (a + 1) * 3 ^ e * (∏ p ∈ P0, p) := by
    rw [Nat.factorization_def n Nat.prime_two] at hbal
    exact hbal
  have hP0 : ∀ p ∈ P0, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    intro p hp
    have h1 := hP_odd p hp
    have h3ne : p ≠ 3 := by simpa [Finset.mem_singleton] using (Finset.mem_filter.mp hp).2
    exact ⟨h1.1, h1.2, h3ne⟩
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨hcl, hseed, hun, _, _, hsqP, hfixed, _⟩ := facts hP_odd hK hE
  have hnotboth : ¬ (a % 4 = 2 ∧ e % 4 = 2) := not_both_mod4_eq2 hP0 hE
  have he48 : e % 48 ≠ 24 := by
    intro hm
    have hd : 97 ∣ 1 + 3 ^ e :=
      (dvd_one_add_pow_of_powMod (by decide) (by decide) (by decide : powModFuel 20 3 24 97 = 96)).trans
        (one_add_pow_dvd_of_odd_mul (z := 3) (e0 := 24) (e := e) hm)
    have h97P : 97 ∈ P0 := hfixed 97 (by norm_num) (by decide) (by decide) hd
    exact hsqP 7 (by norm_num) (by decide) (by decide) 97 h97P (by decide)
  have he512 : e % 512 ≠ 256 := by
    intro hm
    have hd : 12289 ∣ 1 + 3 ^ e :=
      (dvd_one_add_pow_of_powMod (by decide) (by decide) (by decide : powModFuel 20 3 256 12289 = 12288)).trans
        (one_add_pow_dvd_of_odd_mul (z := 3) (e0 := 256) (e := e) hm)
    have h12289P : 12289 ∈ P0 := hfixed 12289 (by norm_num) (by decide) (by decide) hd
    have h1229P : 1229 ∈ P0 := hcl 1229 (by norm_num) (by decide) (by decide) 12289 h12289P (by decide)
    have heq := hun 5 (by norm_num) (by decide) (by decide) 12289 h12289P 1229 h1229P (by decide) (by decide)
    omega
  have ha144 : a % 144 ≠ 72 := by
    intro hm
    have hd : 97 ∣ 2 ^ a + 1 := by
      have h1 := (dvd_one_add_pow_of_powMod (by decide) (by decide) (by decide : powModFuel 20 2 72 97 = 96)).trans
        (one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 72) (e := a) hm)
      simpa only [Nat.add_comm 1] using h1
    have h97P : 97 ∈ P0 := hseed 97 (by norm_num) (by decide) (by decide) hd
    exact hsqP 7 (by norm_num) (by decide) (by decide) 97 h97P (by decide)
  have ha4096 : a % 4096 ≠ 2048 := by
    intro hm
    have hd : 974849 ∣ 2 ^ a + 1 := by
      have h1 := (dvd_one_add_pow_of_powMod (by decide) (by decide) (by decide : powModFuel 20 2 2048 974849 = 974848)).trans
        (one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 2048) (e := a) hm)
      simpa only [Nat.add_comm 1] using h1
    have h974849P : 974849 ∈ P0 := hseed 974849 (by norm_num) (by decide) (by decide) hd
    exact hsqP 5 (by norm_num) (by decide) (by decide) 974849 h974849P (by decide)
  let T0 := P.filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2 ∧ 31 ≤ p)
  let T1 := P.filter (fun p => (p + 1).primeFactors ⊆ ({2, 3} : Finset ℕ) ∧ 3 ∣ p + 1 ∧ 11 ≤ p)
  have h5P0 : 5 ∈ P0 := by
    rw [hPeq]
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by norm_num, (by decide : 5 ∣ 35).trans h35, hnz⟩⟩, by decide⟩
  have hT1_budget : T1.card + 1 ≤ e := by
    have hT1_sub : T1 ⊆ P0.erase 5 := by
      intro p hp
      obtain ⟨hpP, _, _, h11⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_erase.mpr ⟨by omega, hPeq.symm ▸ hpP⟩
    have hv3_all := sum_v3_le_e hP0 hE
    have hsum5 := Finset.add_sum_erase P0 (fun p => (p + 1).factorization 3) h5P0
    have hv5 : 1 ≤ (5 + 1 : ℕ).factorization 3 := Nat.prime_three.factorization_pos_of_dvd (by decide) (by decide)
    have hT1_le : T1.card ≤ ∑ p ∈ T1, (p + 1).factorization 3 := by
      calc T1.card = ∑ _p ∈ T1, 1 := by simp
        _ ≤ ∑ p ∈ T1, (p + 1).factorization 3 :=
          Finset.sum_le_sum (fun p hp => Nat.prime_three.factorization_pos_of_dvd (by omega) (Finset.mem_filter.mp hp).2.2.1)
    have hT1_sum : ∑ p ∈ T1, (p + 1).factorization 3 ≤ ∑ p ∈ P0.erase 5, (p + 1).factorization 3 :=
      Finset.sum_le_sum_of_subset hT1_sub
    omega
  have hsub : ((P.filter (fun p => (p + 1).primeFactors ⊆ ({2, 3} : Finset ℕ))) \ ({5, 7} : Finset ℕ)) ⊆ T0 ∪ T1 := by
    intro p hp
    obtain ⟨hpf_mem, hnot57⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpP, hpf⟩ := Finset.mem_filter.mp hpf_mem
    have hpP0 : p ∈ P0 := hPeq.symm ▸ hpP
    obtain ⟨hpp, hp2, hp3⟩ := hP0 p hpP0
    have hp5 : p ≠ 5 := fun h => hnot57 (by subst h; decide)
    have hp7 : p ≠ 7 := fun h => hnot57 (by subst h; decide)
    rw [Finset.mem_union]
    by_cases h3 : 3 ∣ p + 1
    · exact Or.inr (Finset.mem_filter.mpr ⟨hpP, hpf, h3, smooth3_ge11 hpp hp2 hp3 hp5 hp7⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hpP, mersenne_ge31 hpp hp2 hp3 hp5 hp7 hpf h3⟩)
  have hcard_le : ((P.filter (fun p => (p + 1).primeFactors ⊆ ({2, 3} : Finset ℕ))) \ ({5, 7} : Finset ℕ)).card ≤
      T0.card + T1.card := (Finset.card_le_card hsub).trans (Finset.card_union_le T0 T1)
  have hb1 := hL1 n hn hker he200 h35 hnotboth he48 he512 ha144 ha4096 hesieve hasieve
  have hb2 := hL2 n hn hker he200 h35 hnotboth he48 he512 ha144 ha4096 hesieve hasieve hT1_budget
  exact hcard_le.trans (Nat.add_le_add hb1 hb2)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3_H2_R1
