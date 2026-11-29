import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R2

/-!
Reduction of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.
- Forces 547, 137, 23 in n.primeFactors from 1 + 3^7 = 4 * 547, 548 = 4 * 137, 138 = 6 * 23;
- Sharpens Q.card <= 6 (where Q = {p | n : p != 2, p % 3 = 2}) since Odd a forces 3 | 2^a + 1;
- Unconditionally bounds all even-v2(r + 1) chain starts by 5 via a unique-supplier injection
  into Q.erase 23 (following the even-valuation bound idea in note #288963);
- Splits remaining odd-v2(r + 1) chain starts into:
  - H1: r % 4 = 1 starts, proved to have composite squarefree odd part (2 <= ((r+1).primeFactors.erase 2).card);
  - H2: 8 | r + 1 odd-valuation starts (Odd ((r + 1).factorization 2) and 3 <= (r + 1).factorization 2).
-- uses note #288963
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)

private lemma three_dvd_two_pow_add_one {a : ℕ} (ha : a % 2 = 1) : 3 ∣ 2 ^ a + 1 := by
  have he : a = 2 * (a / 2) + 1 := by omega
  have hd : 2 + 1 ∣ 2 ^ (2 * (a / 2) + 1) + 1 := by
    simpa [one_pow] using Odd.nat_add_dvd_pow_add_pow 2 1 ⟨a / 2, rfl⟩
  rw [← he] at hd
  exact hd

private lemma sum_v3_P0_le_six {a : ℕ} {P0 : Finset ℕ} (ha : a % 2 = 1)
    (hP0 : ∀ p ∈ P0, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hE : (2 ^ a + 1) * (1 + 3 ^ 7) * (∏ p ∈ P0, (p + 1)) =
      2 ^ (a + 1) * 3 ^ 7 * (∏ p ∈ P0, p)) :
    ∑ p ∈ P0, (p + 1).factorization 3 ≤ 6 := by
  have hP_ne0 : ∀ p ∈ P0, p ≠ 0 := fun p hp => (hP0 p hp).1.ne_zero
  have hP1_ne0 : ∀ p ∈ P0, p + 1 ≠ 0 := fun _ _ => by omega
  have hprodP_ne0 : (∏ p ∈ P0, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hP_ne0
  have hprodP1_ne0 : (∏ p ∈ P0, (p + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hP1_ne0
  have hL := congrArg (fun x => x.factorization 3) hE
  rw [Nat.factorization_mul (by positivity) hprodP1_ne0,
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) hprodP_ne0,
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_prod hP1_ne0,
      Nat.factorization_prod hP_ne0] at hL
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply] at hL
  have hv3a : 1 ≤ (2 ^ a + 1).factorization 3 :=
    Nat.prime_three.factorization_pos_of_dvd (by positivity) (three_dvd_two_pow_add_one ha)
  have h2f : (2 ^ (a + 1)).factorization 3 = 0 := by
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_apply]; simp
  have h3f : (3 ^ 7).factorization 3 = 7 := by
    rw [Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_apply]; simp
  have hPf : ∑ p ∈ P0, p.factorization 3 = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    rw [(hP0 p hp).1.factorization, Finsupp.single_apply]
    simp [(hP0 p hp).2.2]
  rw [h2f, h3f, hPf] at hL
  omega

private lemma prod_mod3_eq1_of_all_mod3_eq1 {S : Finset ℕ} {f : ℕ → ℕ}
    (h : ∀ q ∈ S, f q % 3 = 1) : (∏ q ∈ S, f q) % 3 = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Nat.mul_mod, h x (Finset.mem_insert_self x s),
        ih (fun q hq => h q (Finset.mem_insert_of_mem hq))]

private lemma pow_mod3_eq1 {a k : ℕ} (ha : a % 3 = 1) : a ^ k % 3 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih, ha]

private lemma exists_prime_mod3_eq2 {u : ℕ} (hu : u % 3 = 2) :
    ∃ q, q.Prime ∧ q ∣ u ∧ q % 3 = 2 := by
  by_contra hnone
  push Not at hnone
  have hu0 : u ≠ 0 := by omega
  have hprod := Nat.prod_factorization_pow_eq_self hu0
  rw [Finsupp.prod] at hprod
  have hmod1 : (∏ q ∈ u.factorization.support, q ^ u.factorization q) % 3 = 1 := by
    apply prod_mod3_eq1_of_all_mod3_eq1
    intro q hq
    rw [Nat.support_factorization] at hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hne2 := hnone q hqp hqd
    have hne0 : q % 3 ≠ 0 := by
      intro h0
      have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
      have h3u : 3 ∣ u := h3q.trans hqd
      omega
    exact pow_mod3_eq1 (by omega)
  rw [hprod] at hmod1
  omega

private lemma even_v2_has_odd_prime_mod3_eq2 {r : ℕ} (hr3 : r % 3 = 1)
    (heven : Even ((r + 1).factorization 2)) :
    ∃ q, q.Prime ∧ q ≠ 2 ∧ q ∣ r + 1 ∧ q % 3 = 2 := by
  let k := (r + 1).factorization 2
  let u := (r + 1) / 2 ^ k
  have hdvd : 2 ^ k ∣ r + 1 := Nat.ordProj_dvd (r + 1) 2
  have hmul : 2 ^ k * u = r + 1 := Nat.mul_div_cancel' hdvd
  have h2not : ¬ 2 ∣ u := by
    intro h2u
    have hpow : 2 ^ (k + 1) ∣ r + 1 := by
      obtain ⟨t, ht⟩ := h2u
      refine ⟨t, ?_⟩
      rw [← hmul, ht, pow_succ, mul_assoc]
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : r + 1 ≠ 0)).mp hpow
    dsimp [k] at hle
    omega
  obtain ⟨m, hm⟩ := heven
  have h2kmod : 2 ^ k % 3 = 1 := by
    have hk2 : k = 2 * m := by omega
    rw [hk2, pow_mul]
    exact pow_mod3_eq1 (by decide : 2 ^ 2 % 3 = 1)
  have humod : u % 3 = 2 := by
    have h1 : (2 ^ k * u) % 3 = 2 := by rw [hmul]; omega
    rw [Nat.mul_mod, h2kmod] at h1
    omega
  obtain ⟨q, hqp, hqu, hq3⟩ := exists_prime_mod3_eq2 humod
  have hq2 : q ≠ 2 := fun h => h2not (h ▸ hqu)
  have hqr : q ∣ r + 1 := hqu.trans (Nat.div_dvd_of_dvd hdvd)
  exact ⟨q, hqp, hq2, hqr, hq3⟩

private lemma two_le_primeFactors_of_comp_sqfree {m : ℕ} (hm2 : 2 ≤ m) (hnp : ¬ m.Prime)
    (hsq : ∀ q, q.Prime → ¬ q * q ∣ m) : 2 ≤ m.primeFactors.card := by
  by_contra hlt
  push Not at hlt
  obtain ⟨q, hqp, hqm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hqmem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqm, by omega⟩
  have hcard1 : m.primeFactors.card = 1 := by
    have hpos : 0 < m.primeFactors.card := Finset.card_pos.mpr ⟨q, hqmem⟩
    omega
  obtain ⟨p, hps⟩ := Finset.card_eq_one.mp hcard1
  have hqp_eq : q = p := Finset.mem_singleton.mp (hps ▸ hqmem)
  subst hqp_eq
  have hvf1 : m.factorization q = 1 := by
    have hpos := hqp.factorization_pos_of_dvd (by omega : m ≠ 0) hqm
    have hlt2 : ¬ 2 ≤ m.factorization q := fun h2 => by
      have hqd : q ^ 2 ∣ m := (hqp.pow_dvd_iff_le_factorization (by omega)).mpr h2
      exact hsq q hqp (by simpa [sq] using hqd)
    omega
  have hprod := Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)
  rw [Finsupp.prod, Nat.support_factorization, hps, Finset.prod_singleton, hvf1, pow_one] at hprod
  exact hnp (hprod ▸ hqp)

/-- Bound on r = 1 mod 4 chain starts (proved to have composite squarefree odd part of r + 1). -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    262 ≤ padicValNat 2 n → padicValNat 2 n % 2 = 1 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4 →
    23 ∈ n.primeFactors → 137 ∈ n.primeFactors → 547 ∈ n.primeFactors →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ p % 3 = 2)).card ≤ 6 →
    let P := n.primeFactors.filter (fun p => p % 3 = 1)
    let S := P.filter (fun r => ∀ q ∈ P, 2 * q - 1 ≠ r)
    (S.filter (fun r => r % 4 = 1 ∧ 2 ≤ ((r + 1).primeFactors.erase 2).card)).card ≤ B

/-- Bound on 8 | r + 1 odd-valuation chain starts (all even-valuation starts are eliminated <= 5). -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    262 ≤ padicValNat 2 n → padicValNat 2 n % 2 = 1 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4 →
    23 ∈ n.primeFactors → 137 ∈ n.primeFactors → 547 ∈ n.primeFactors →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ p % 3 = 2)).card ≤ 6 →
    let P := n.primeFactors.filter (fun p => p % 3 = 1)
    let S := P.filter (fun r => ∀ q ∈ P, 2 * q - 1 ≠ r)
    (S.filter (fun r => Odd ((r + 1).factorization 2) ∧ 3 ≤ (r + 1).factorization 2)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R2.H1 := by
  classical
  rintro ⟨B1, hB1⟩ ⟨B2, hB2⟩
  refine ⟨B1 + B2 + 5, ?_⟩
  intro n hn hrep he hlow hodd hs hcount
  let a := padicValNat 2 n
  let P0 := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  let P := n.primeFactors.filter (fun p => p % 3 = 1)
  let Q := n.primeFactors.filter (fun p => p ≠ 2 ∧ p % 3 = 2)
  let S := P.filter (fun r => ∀ q ∈ P, 2 * q - 1 ≠ r)
  have hnz : n ≠ 0 := hn.2.ne'
  have h3dvd : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3dvd, hnz⟩
  have hsimp : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hpr := Nat.prime_of_mem_primeFactors hr
    have hpos := hpr.factorization_pos_of_dvd hnz (Nat.dvd_of_mem_primeFactors hr)
    by_contra hf
    exact hr3 ((hrep r).mp ⟨hpr, hr2, (hpr.pow_dvd_iff_le_factorization hnz).mpr (by omega)⟩)
  obtain ⟨hP_odd, hbal⟩ := kernel_balance_one hn h3pf (by decide) hsimp
  have hE : (2 ^ a + 1) * (1 + 3 ^ 7) * (∏ p ∈ P0, (p + 1)) =
      2 ^ (a + 1) * 3 ^ 7 * (∏ p ∈ P0, p) := by
    rw [Nat.factorization_def n Nat.prime_two, he] at hbal
    exact hbal
  have hP0 : ∀ p ∈ P0, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    intro p hp
    have h1 := hP_odd p hp
    have h3ne : p ≠ 3 := by simpa [Finset.mem_singleton] using (Finset.mem_filter.mp hp).2
    exact ⟨h1.1, h1.2, h3ne⟩
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) := fun c hc hdc =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hdc))
  obtain ⟨hcl, _, hun, _, _, hsqP, hfixed, _⟩ := facts hP_odd hK hE
  have h547P0 : 547 ∈ P0 := hfixed 547 (by norm_num) (by decide) (by decide) (by decide)
  have h137P0 : 137 ∈ P0 := hcl 137 (by norm_num) (by decide) (by decide) 547 h547P0 (by decide)
  have h23P0 : 23 ∈ P0 := hcl 23 (by norm_num) (by decide) (by decide) 137 h137P0 (by decide)
  have h23pf : 23 ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_filter.mp h23P0).1
  have h137pf : 137 ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_filter.mp h137P0).1
  have h547pf : 547 ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_filter.mp h547P0).1
  have h23Q : 23 ∈ Q := Finset.mem_filter.mpr ⟨h23pf, by decide, by decide⟩
  have hQsub : Q ⊆ P0 := by
    intro q hq
    obtain ⟨hqpf, hq2, hq3⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hq2, hqpf⟩, by simp [Finset.mem_singleton]; omega⟩
  have hPsub : P ⊆ P0 := by
    intro p hp
    obtain ⟨hppf, hp3⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by omega, hppf⟩, by simp [Finset.mem_singleton]; omega⟩
  have hQcard : Q.card ≤ 6 := by
    have hv3 := sum_v3_P0_le_six hodd hP0 hE
    have h1 : Q.card ≤ ∑ q ∈ Q, (q + 1).factorization 3 := by
      calc Q.card = ∑ _q ∈ Q, 1 := by simp
        _ ≤ ∑ q ∈ Q, (q + 1).factorization 3 := Finset.sum_le_sum fun q hq => by
          have hq3 := (Finset.mem_filter.mp hq).2.2
          exact Nat.prime_three.factorization_pos_of_dvd (by omega) (by omega)
    have h2 : ∑ q ∈ Q, (q + 1).factorization 3 ≤ ∑ p ∈ P0, (p + 1).factorization 3 :=
      Finset.sum_le_sum_of_subset hQsub
    omega
  let T := S.filter (fun r => Even ((r + 1).factorization 2))
  let S1 := S.filter (fun r => r % 4 = 1 ∧ 2 ≤ ((r + 1).primeFactors.erase 2).card)
  let S2 := S.filter (fun r => Odd ((r + 1).factorization 2) ∧ 3 ≤ (r + 1).factorization 2)
  have hT_ex : ∀ r ∈ T, ∃ q ∈ Q.erase 23, q ∣ r + 1 := by
    intro r hrT
    obtain ⟨hrS, heven⟩ := Finset.mem_filter.mp hrT
    obtain ⟨hrP, _⟩ := Finset.mem_filter.mp hrS
    have hrP0 : r ∈ P0 := hPsub hrP
    have hr3 : r % 3 = 1 := (Finset.mem_filter.mp hrP).2
    obtain ⟨q, hqp, hq2, hqr, hq3⟩ := even_v2_has_odd_prime_mod3_eq2 hr3 heven
    have hqnot3 : q ∉ ({3} : Finset ℕ) := by simp [Finset.mem_singleton]; omega
    have hqP0 : q ∈ P0 := hcl q hqp hq2 hqnot3 r hrP0 hqr
    have hqpf : q ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_filter.mp hqP0).1
    have hqQ : q ∈ Q := Finset.mem_filter.mpr ⟨hqpf, hq2, hq3⟩
    have hqne23 : q ≠ 23 := by
      intro hq23
      subst hq23
      have heq := hun 23 (by norm_num) (by decide) (by decide) r hrP0 137 h137P0 hqr (by decide)
      omega
    exact ⟨q, Finset.mem_erase.mpr ⟨hqne23, hqQ⟩, hqr⟩
  have hTcard : T.card ≤ 5 := by
    let f : ℕ → ℕ := fun r => if h : r ∈ T then (hT_ex r h).choose else 0
    have hmaps : Set.MapsTo f (T : Set ℕ) (Q.erase 23 : Set ℕ) := by
      intro r hr
      have hr' : r ∈ T := hr
      change f r ∈ Q.erase 23
      dsimp [f]
      rw [dif_pos hr']
      exact (hT_ex r hr').choose_spec.1
    have hinj : Set.InjOn f (T : Set ℕ) := by
      intro r1 hr1 r2 hr2 hfeq
      have hr1' : r1 ∈ T := hr1
      have hr2' : r2 ∈ T := hr2
      set q := f r1
      have hq_mem : q ∈ Q.erase 23 := by simpa [q, f, hr1'] using (hT_ex r1 hr1').choose_spec.1
      have hq1 : q ∣ r1 + 1 := by simpa [q, f, hr1'] using (hT_ex r1 hr1').choose_spec.2
      have hq2_dvd : q ∣ r2 + 1 := by
        have hspec := (hT_ex r2 hr2').choose_spec.2
        have hqeq : (hT_ex r2 hr2').choose = q := by simpa [q, f, hr1', hr2'] using hfeq.symm
        rwa [hqeq] at hspec
      have hqQ : q ∈ Q := Finset.mem_of_mem_erase hq_mem
      have hqP0 : q ∈ P0 := hQsub hqQ
      obtain ⟨hqp, hqne2, hqne3⟩ := hP0 q hqP0
      have hr1P0 : r1 ∈ P0 := hPsub (Finset.mem_filter.mp (Finset.mem_filter.mp hr1').1).1
      have hr2P0 : r2 ∈ P0 := hPsub (Finset.mem_filter.mp (Finset.mem_filter.mp hr2').1).1
      exact hun q hqp hqne2 (Finset.notMem_singleton.mpr hqne3) r1 hr1P0 r2 hr2P0 hq1 hq2_dvd
    have hle : T.card ≤ (Q.erase 23).card := Finset.card_le_card_of_injOn f hmaps hinj
    have her : (Q.erase 23).card = Q.card - 1 := Finset.card_erase_of_mem h23Q
    omega
  have hSsub : S ⊆ T ∪ (S1 ∪ S2) := by
    intro r hrS
    obtain ⟨hrP, hnostart⟩ := Finset.mem_filter.mp hrS
    have hrP0 : r ∈ P0 := hPsub hrP
    obtain ⟨hrp, hrne2, _⟩ := hP0 r hrP0
    have hr3 : r % 3 = 1 := (Finset.mem_filter.mp hrP).2
    by_cases heven : Even ((r + 1).factorization 2)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hrS, heven⟩)
    · apply Finset.mem_union_right
      have hodd_v2 : Odd ((r + 1).factorization 2) := Nat.not_even_iff_odd.mp heven
      by_cases hv1 : (r + 1).factorization 2 = 1
      · apply Finset.mem_union_left
        have h2r : 2 ∣ r + 1 := by
          obtain ⟨k, hk⟩ := hrp.odd_of_ne_two hrne2
          exact ⟨k + 1, by omega⟩
        have h4nr : ¬ 4 ∣ r + 1 := fun h4 => by
          have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : r + 1 ≠ 0)).mp (show 2 ^ 2 ∣ r + 1 from h4)
          omega
        have hr4 : r % 4 = 1 := by omega
        let m := (r + 1) / 2
        have hm2 : 2 * m = r + 1 := Nat.mul_div_cancel' h2r
        have hrge7 : 7 ≤ r := by
          have := hrp.two_le
          have h4 : r ≠ 4 := fun h => by subst h; exact absurd hrp (by decide)
          omega
        have hm_not2 : ¬ 2 ∣ m := fun h2m => h4nr (by obtain ⟨t, ht⟩ := h2m; exact ⟨t, by omega⟩)
        have hm_not3 : ¬ 3 ∣ m := by omega
        have hm_np : ¬ m.Prime := by
          intro hmp
          have hm2ne : m ≠ 2 := fun h => hm_not2 (by rw [h])
          have hm3ne : m ≠ 3 := fun h => hm_not3 (by rw [h])
          have hmP0 : m ∈ P0 := hcl m hmp hm2ne (Finset.notMem_singleton.mpr hm3ne) r hrP0 ⟨2, by omega⟩
          have hmpf : m ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_filter.mp hmP0).1
          have hmmod3 : m % 3 = 1 := by omega
          have hmP : m ∈ P := Finset.mem_filter.mpr ⟨hmpf, hmmod3⟩
          exact hnostart m hmP (by omega)
        have hm_sq : ∀ q, q.Prime → ¬ q * q ∣ m := by
          intro q hqp hqq
          have hq2 : q ≠ 2 := fun h => hm_not2 (by subst h; exact (dvd_mul_right 2 2).trans hqq)
          have hq3 : q ≠ 3 := fun h => hm_not3 (by subst h; exact (dvd_mul_right 3 3).trans hqq)
          exact hsqP q hqp hq2 (Finset.notMem_singleton.mpr hq3) r hrP0 (hqq.trans ⟨2, by omega⟩)
        have hcard_m : 2 ≤ m.primeFactors.card :=
          two_le_primeFactors_of_comp_sqfree (by omega) hm_np hm_sq
        have hmsub : m.primeFactors ⊆ (r + 1).primeFactors.erase 2 := by
          intro q hq
          have hqp := Nat.prime_of_mem_primeFactors hq
          have hqm := Nat.dvd_of_mem_primeFactors hq
          have hq2 : q ≠ 2 := fun h => hm_not2 (h ▸ hqm)
          exact Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hqp, hqm.trans ⟨2, by omega⟩, by omega⟩⟩
        exact Finset.mem_filter.mpr ⟨hrS, hr4, hcard_m.trans (Finset.card_le_card hmsub)⟩
      · apply Finset.mem_union_right
        obtain ⟨k, hk⟩ := hodd_v2
        have hv3 : 3 ≤ (r + 1).factorization 2 := by omega
        exact Finset.mem_filter.mpr ⟨hrS, ⟨k, hk⟩, hv3⟩
  have hb1 : S1.card ≤ B1 := hB1 n hn hrep he hlow hodd hs hcount h23pf h137pf h547pf hQcard
  have hb2 : S2.card ≤ B2 := hB2 n hn hrep he hlow hodd hs hcount h23pf h137pf h547pf hQcard
  have hc1 := Finset.card_le_card hSsub
  have hc2 := Finset.card_union_le T (S1 ∪ S2)
  have hc3 := Finset.card_union_le S1 S2
  change S.card ≤ B1 + B2 + 5
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1
