import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R3_H1_R1_H2_R1

/-! Counting the simple primes that consume a prime in the other residue class. -/
namespace UnitaryParity
open Finset
open scoped Classical

theorem count_exceptional (P : Finset ℕ) {root : ℕ}
    (hroot : root ∈ P) (hrootmod : root%3=2) (hroot23 : root≠23)
    (h23 : 23∈P) (h137 : 137∈P)
    (support : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q≠2 → q%3=2 → q∣p+1 → q∈P)
    (exclusive : ∀ p ∈ P, ∀ s ∈ P, ∀ q ∈ P, q∣p+1 → q∣s+1 → p=s)
    (noRoot : ∀ p∈P, ¬root∣p+1) :
    (P.filter (fun p => p%3=1 ∧ ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q%3=2 ∧ q∣p+1)).card+2 ≤
      (P.filter (fun p => p%3=2)).card := by
  classical
  let A := P.filter (fun p => p%3=1 ∧ ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q%3=2 ∧ q∣p+1)
  let B := P.filter (fun p => p%3=2)
  have witness (p : ℕ) (hp : p∈A) := (mem_filter.mp hp).2.2
  choose f hf using witness
  have dr : root∈B := mem_filter.mpr ⟨hroot,hrootmod⟩
  have dt : 23∈B.erase root := mem_erase.mpr ⟨Ne.symm hroot23,mem_filter.mpr ⟨h23,by decide⟩⟩
  have hle : A.card ≤ ((B.erase root).erase 23).card := by
    apply card_le_card_of_injOn (fun p => if h : p∈A then f p h else 0)
    · intro p hp; change p∈A at hp; simp only [dif_pos hp]
      obtain ⟨prime,h2,modu,div⟩ := hf p hp
      obtain ⟨pP,pm,_⟩ := mem_filter.mp hp
      have qP := support p pP _ prime h2 modu div
      refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_filter.mpr ⟨qP,modu⟩⟩⟩
      · intro he; rw [he] at div
        have same := exclusive p pP 137 h137 23 h23 div (by decide)
        omega
      · intro he; rw [he] at div; exact noRoot p pP div
    · intro p hp s hs he; change p∈A at hp; change s∈A at hs; simp only [dif_pos hp,dif_pos hs] at he
      obtain ⟨prime,h2,modu,div⟩ := hf p hp
      exact exclusive p (mem_filter.mp hp).1 s (mem_filter.mp hs).1 _
        (support p (mem_filter.mp hp).1 _ prime h2 modu div) div (he ▸ (hf s hs).2.2.2)
  have h₁ := card_erase_add_one dr; have h₂ := card_erase_add_one dt
  change A.card+2 ≤ B.card; omega
end UnitaryParity

open scoped BigOperators
open Nat

namespace UnitaryParity

theorem exists_prime_mod_three_eq_two_dvd {n : ℕ} (hn : n % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % 3 = 2 ∧ q ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨q, hq, ⟨m, rfl⟩⟩ := Nat.exists_prime_and_dvd (n := n) (by omega)
    by_cases hq₂ : q % 3 = 2
    · exact ⟨q, hq, hq₂, dvd_mul_right q m⟩
    have hmul : (q % 3 * (m % 3)) % 3 = 2 := (Nat.mul_mod q m 3).symm.trans hn
    have hq₁ : q % 3 = 1 := by
      by_contra h
      have hq₀ : q % 3 = 0 := by omega
      simp [hq₀] at hmul
    have hm : m % 3 = 2 := by simpa [hq₁, Nat.mod_mod] using hmul
    have hmpos : 0 < m := by omega
    have hlt : m < q * m := lt_mul_of_one_lt_left hmpos hq.one_lt
    obtain ⟨r, hr, hr₂, hrd⟩ := ih m hlt hm
    exact ⟨r, hr, hr₂, hrd.trans (dvd_mul_left m q)⟩

theorem two_pow_mod_three_of_even {a : ℕ} (ha : Even a) :
    2 ^ a % 3 = 1 := by
  rcases ha with ⟨k, rfl⟩
  rw [← two_mul, pow_mul, Nat.pow_mod]
  simp

theorem exists_odd_prime_mod_three_eq_two_dvd_succ {p : ℕ}
    (hp : p % 3 = 1) (he : Even ((p + 1).factorization 2)) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q % 3 = 2 ∧ q ∣ p + 1 := by
  let m := ordCompl[2] (p + 1)
  have hm : 2 ^ ((p + 1).factorization 2) * m = p + 1 :=
    Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
  have hmod : m % 3 = 2 := by
    have hs : (p + 1) % 3 = 2 := by omega
    rw [← hm, Nat.mul_mod, two_pow_mod_three_of_even he, one_mul, Nat.mod_mod] at hs
    exact hs
  obtain ⟨q, hq, hq₂, hqd⟩ := exists_prime_mod_three_eq_two_dvd hmod
  refine ⟨q, hq, ?_, hq₂, ?_⟩
  · rintro rfl
    exact Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero p) hqd
  · rw [← hm]
    exact hqd.trans (dvd_mul_left _ _)

theorem sum_three_factorization_eq_seven {P : Finset ℕ} {a : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hbalance : (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 2187 * (∏ p ∈ P, p)) (ha : Even a) :
    (∑ p ∈ P, (p + 1).factorization 3) = 7 := by
  have hsum : (2 ^ a + 1).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [Nat.dvd_iff_mod_eq_zero]
    have h := two_pow_mod_three_of_even ha
    omega
  have h2188 : (2188 : ℕ).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by decide)
  have h2187 : (2187 : ℕ).factorization 3 = 7 :=
    Nat.factorization_pow_self (n := 7) Nat.prime_three
  have hpow : (2 ^ (a + 1)).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h =>
      (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have hpos : ∀ p ∈ P, p ≠ 0 := fun p hp => (hP p hp).1.ne_zero
  have hprod : (∏ p ∈ P, p).factorization 3 = 0 := by
    rw [Nat.factorization_prod_apply hpos]
    apply Finset.sum_eq_zero
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact (hP p hp).2.2 ((Nat.dvd_prime_two_le (hP p hp).1 (by decide)).mp hd).symm
  have hbal := congrArg (fun n : ℕ => n.factorization 3) hbalance
  change ((2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1))).factorization 3 =
    (2 ^ (a + 1) * 2187 * (∏ p ∈ P, p)).factorization 3 at hbal
  rw [Nat.factorization_mul (by positivity)
      (Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p),
    Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hpos),
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by decide),
    Nat.factorization_mul (by positivity) (by decide),
    Finsupp.add_apply, Finsupp.add_apply,
    hsum, h2188, hpow, h2187, hprod,
    Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p)] at hbal
  simpa using hbal

theorem mem_of_prime_dvd_balance_left {P : Finset ℕ} {a q : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hbalance : (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 2187 * (∏ p ∈ P, p))
    (hq : q.Prime) (hq₂ : q ≠ 2) (hq₃ : q ≠ 3)
    (hd : q ∣ (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1))) : q ∈ P := by
  rw [hbalance, hq.dvd_mul] at hd
  rcases hd with hd | hd
  · rw [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · exact (hq₂ ((Nat.dvd_prime_two_le Nat.prime_two hq.two_le).mp
        (hq.dvd_of_dvd_pow hd))).elim
    · have hd' : q ∣ 3 ^ 7 := hd
      exact (hq₃ ((Nat.dvd_prime_two_le Nat.prime_three hq.two_le).mp
        (hq.dvd_of_dvd_pow hd'))).elim
  · obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp hd
    exact (Nat.dvd_prime_two_le (hP p hp).1 hq.two_le).mp hqp ▸ hp

theorem forced_donors_three_factorization {P : Finset ℕ} {a : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hbalance : (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 2187 * (∏ p ∈ P, p)) :
    ({137, 23} : Finset ℕ) ⊆ P ∧
      (∑ p ∈ ({137, 23} : Finset ℕ), (p + 1).factorization 3) = 2 := by
  have h547 : 547 ∈ P := mem_of_prime_dvd_balance_left hP hbalance
    (by norm_num) (by decide) (by decide)
    (((by decide : 547 ∣ 2188).mul_left (2 ^ a + 1)).mul_right _)
  have force {p q : ℕ} (hp : p ∈ P) (hq : q.Prime) (hq₂ : q ≠ 2) (hq₃ : q ≠ 3)
      (hqp : q ∣ p + 1) : q ∈ P :=
    mem_of_prime_dvd_balance_left hP hbalance hq hq₂ hq₃
      ((hqp.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r + 1) hp)).mul_left _)
  have h137 : 137 ∈ P := force h547 (by norm_num) (by decide) (by decide) (by decide)
  have h23 : 23 ∈ P := force h137 (by decide) (by decide) (by decide) (by decide)
  have hone {n : ℕ} (hn : n ≠ 0) (hd : ¬ 3 ∣ n) : (3 * n).factorization 3 = 1 := by
    rw [Nat.factorization_mul (by decide) hn, Finsupp.add_apply,
      Nat.prime_three.factorization_self, Nat.factorization_eq_zero_of_not_dvd hd, add_zero]
  have h138 : (137 + 1 : ℕ).factorization 3 = 1 := hone (n := 46) (by decide) (by decide)
  have h24 : (23 + 1 : ℕ).factorization 3 = 1 := hone (n := 8) (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact Finset.insert_subset_iff.mpr ⟨h137, Finset.singleton_subset_iff.mpr h23⟩
  · rw [Finset.sum_insert (by decide : 137 ∉ ({23} : Finset ℕ)), Finset.sum_singleton,
      h138, h24]

end UnitaryParity

open scoped BigOperators

namespace UnitaryParity

variable {a q : ℕ} {P : Finset ℕ}

private theorem not_dvd_prime_pow {q r n : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) : ¬ q ∣ r ^ n :=
  fun h => hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow h))

theorem exists_donor_of_dvd_sources (hq : q.Prime)
    (h : q ∣ (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1))) :
    q ∣ (2 ^ a + 1) * 2188 ∨ ∃ p ∈ P, q ∣ p + 1 := by
  rw [hq.dvd_mul, hq.prime.dvd_finsetProd_iff] at h
  exact h

theorem mem_of_dvd_source (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hbalance : (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 2187 * (∏ p ∈ P, p))
    (h : q ∣ (2 ^ a + 1) * 2188 ∨ ∃ p ∈ P, q ∣ p + 1) : q ∈ P := by
  have hprod : q ∣ (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1)) := by
    rcases h with h | ⟨p, hp, h⟩
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right ((hq.prime.dvd_finsetProd_iff _).mpr ⟨p, hp, h⟩) _
  have h₂ : ¬ q ∣ 2 ^ (a + 1) := not_dvd_prime_pow hq Nat.prime_two hq2
  have h₃ : ¬ q ∣ 2187 := not_dvd_prime_pow (n := 7) hq Nat.prime_three hq3
  rw [hbalance, hq.dvd_mul, hq.dvd_mul, or_iff_right h₂, or_iff_right h₃,
    hq.prime.dvd_finsetProd_iff] at hprod
  obtain ⟨p, hp, hqp⟩ := hprod
  rw [(Nat.prime_dvd_prime_iff_eq hq (hP p hp).1).mp hqp]
  exact hp

theorem exists_donor_of_mem (hq : q ∈ P) (hprime : q.Prime)
    (hbalance : (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 2187 * (∏ p ∈ P, p)) :
    q ∣ (2 ^ a + 1) * 2188 ∨ ∃ p ∈ P, q ∣ p + 1 := by
  apply exists_donor_of_dvd_sources hprime
  rw [hbalance]
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p => p) hq) _

section

variable (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
variable (hbalance : (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1)) =
  2 ^ (a + 1) * 2187 * (∏ p ∈ P, p))

include hP hbalance

theorem donor_factorization_sum (hq : q ∈ P) :
    ((2 ^ a + 1) * 2188).factorization q + ∑ p ∈ P, (p + 1).factorization q = 1 := by
  obtain ⟨hprime, hq2, hq3⟩ := hP q hq
  have h₂ : ¬ q ∣ 2 ^ (a + 1) := not_dvd_prime_pow hprime Nat.prime_two hq2
  have h₃ : ¬ q ∣ 2187 := not_dvd_prime_pow (n := 7) hprime Nat.prime_three hq3
  have hplus : ∀ p ∈ P, p + 1 ≠ 0 := fun p _ => Nat.succ_ne_zero p
  have hne : ∀ p ∈ P, p ≠ 0 := fun p hp => (hP p hp).1.ne_zero
  have hv := congrArg (fun n : ℕ => n.factorization q) hbalance
  change ((2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1))).factorization q =
    (2 ^ (a + 1) * 2187 * (∏ p ∈ P, p)).factorization q at hv
  rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hplus),
    Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hne),
    Nat.factorization_mul (a := 2 ^ (a + 1)) (b := 2187) (by positivity) (by decide),
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_prod_apply hplus, Nat.factorization_prod_apply hne,
    Nat.factorization_eq_zero_of_not_dvd h₂, Nat.factorization_eq_zero_of_not_dvd h₃,
    zero_add, zero_add] at hv
  rw [hv, Finset.sum_eq_single q]
  · exact hprime.factorization_self
  · intro p hp hpq
    by_contra h
    exact hpq ((hP p hp).1.eq_of_factorization_pos h)
  · exact fun hnq => (hnq hq).elim

theorem not_dvd_inc_and_donor (hq : q ∈ P) {p : ℕ} (hp : p ∈ P)
    (hsource : q ∣ (2 ^ a + 1) * 2188) : ¬ q ∣ p + 1 := by
  intro hd
  have hs := donor_factorization_sum hP hbalance hq
  have hv := (hP q hq).1.factorization_pos_of_dvd (by positivity) hsource
  have hw : 0 < (p + 1).factorization q :=
    (hP q hq).1.factorization_pos_of_dvd (Nat.succ_ne_zero p) hd
  have hle : (p + 1).factorization q ≤ ∑ r ∈ P, (r + 1).factorization q :=
    Finset.single_le_sum (f := fun r => (r + 1).factorization q) (fun _ _ => Nat.zero_le _) hp
  omega

theorem not_dvd_two_donors (hq : q ∈ P) {p r : ℕ} (hp : p ∈ P) (hr : r ∈ P)
    (hpr : p ≠ r) (hd : q ∣ p + 1) : ¬ q ∣ r + 1 := by
  intro he
  have hs := donor_factorization_sum hP hbalance hq
  have hv : 0 < (p + 1).factorization q :=
    (hP q hq).1.factorization_pos_of_dvd (Nat.succ_ne_zero p) hd
  have hw : 0 < (r + 1).factorization q :=
    (hP q hq).1.factorization_pos_of_dvd (Nat.succ_ne_zero r) he
  have hsub : ({p, r} : Finset ℕ) ⊆ P := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact hp
    · exact hr
  have hle : (p + 1).factorization q + (r + 1).factorization q ≤
      ∑ s ∈ P, (s + 1).factorization q := by
    simpa [Finset.sum_insert, hpr] using
      Finset.sum_le_sum_of_subset (f := fun s => (s + 1).factorization q) hsub
  omega

end

end UnitaryParity

/-! Two primes in class 2 modulo 3 are unavailable to class-1 donors. -/
namespace UnitaryParity
open Finset
open scoped Classical

theorem five (a : ℕ) (P : Finset ℕ) (apos : 0<a) (ha : Even a)
    (hP : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (bal : (2^a+1)*2188*(∏ p∈P, (p+1))=2^(a+1)*2187*(∏ p∈P, p)) :
    (P.filter (fun p => p%3=1 ∧ (Even ((p+1).factorization 2) ∨
      ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q%3=2 ∧ q∣p+1))).card ≤ 5 := by
  have mem := fun {q : ℕ} hq h2 h3 => @mem_of_dvd_source a q P hq h2 h3 hP bal
  have forced := (forced_donors_three_factorization hP bal).1
  have h137 : 137∈P := forced (by decide : 137∈({137,23} : Finset ℕ))
  have h23 : 23∈P := forced (by decide : 23∈({137,23} : Finset ℕ))
  have hs : (2^a+1)%3=2 := by
    rw [Nat.add_mod,two_pow_mod_three_of_even ha]
  obtain ⟨r,pr,mr,dr⟩ := exists_prime_mod_three_eq_two_dvd hs
  have hr2 : r≠2 := by
    intro e; subst r; have h : 2∣2^a := dvd_pow_self _ apos.ne'; omega
  have ds : r∣(2^a+1)*2188 := dvd_mul_of_dvd_left dr _
  have hr : r∈P := mem pr hr2 (by omega) (Or.inl ds)
  have nr := fun p hp => not_dvd_inc_and_donor hP bal hr (p:=p) hp ds
  have hr23 : r≠23 := fun he => nr 137 h137 (by rw [he]; decide)
  have cnt := count_exceptional P hr mr hr23 h23 h137
    (fun p hp q hq h2 hm hd => mem hq h2 (by omega) (Or.inr ⟨p,hp,hd⟩))
    (fun p hp s hss q hq hd he => by by_contra hn; exact not_dvd_two_donors hP bal hq hp hss hn hd he) nr
  have seven := sum_three_factorization_eq_seven hP bal ha
  have hB : (P.filter (fun p => p%3=2)).card ≤ 7 := by
    rw [←seven,card_eq_sum_ones]; apply sum_le_sum_of_subset_of_nonneg (s:=P.filter (fun p => p%3=2)) (t:=P) (f:=fun p => (p+1).factorization 3) (filter_subset _ _) (fun _ _ _ => Nat.zero_le _) |>.trans' _
    apply sum_le_sum; intro p hp
    have hm := (mem_filter.mp hp).2
    exact Nat.prime_three.factorization_pos_of_dvd (by omega) (by omega)
  have hsub : P.filter (fun p => p%3=1 ∧ (Even ((p+1).factorization 2) ∨
      ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q%3=2 ∧ q∣p+1)) ⊆
      P.filter (fun p => p%3=1 ∧ ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q%3=2 ∧ q∣p+1) := by
    intro p hp; obtain ⟨hp,hm,he|hb⟩ := mem_filter.mp hp
    · exact mem_filter.mpr ⟨hp,hm,exists_odd_prime_mod_three_eq_two_dvd_succ hm he⟩
    · exact mem_filter.mpr ⟨hp,hm,hb⟩
  exact (card_le_card hsub).trans (by omega)
end UnitaryParity
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R3_H1_R1_H2_R1.H1 := UnitaryParity.five
