import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1

/-!
Leaf-weight obstruction for the exponent-eleven unitary-perfect branch when
5 divides 2^a + 1. Since 5 divides 2^a + 1 and appears to at most the first
power on the right-hand side, 5 cannot divide p + 1 for any p in Q. Using a
3-adic weighted leaf-compression bound with penalty t = 95/94 per factor of 3
in p + 1 and tight parent-tree bounds on the small primes
{5, 11, 23, 31, 43, 47, 53, 61, 71, 127}, the upper bound is strictly below 2.
-/

namespace E1052FiveInBaseTwo

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private lemma path_bound_w (g : ℕ → ℕ) (α β : ℕ → ℚ) :
    ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < α p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, α p ≤ β p) →
    (∀ p ∈ P, g p ∈ P → α (g p) * β p ≤ β (g p)) →
    ∏ p ∈ P, α p ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hαpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => lt_of_lt_of_le (hαpos p hp) (hβ p hp)
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hαpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : 0 ≤ α q := (hαpos q hqP).le
    have key : α q * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, α p
        = α q * ∏ p ∈ P.erase q, α p := (Finset.mul_prod_erase P α hqP).symm
      _ ≤ α q * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q :=
          Finset.mul_prod_erase (P.filter (fun q => g q ∉ P)) β hqL

private lemma leaf_bound_t {m K K' r : ℕ} {N P : Finset ℕ} {t : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hK0 : 0 < K)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (ht : 1 ≤ t) (hrem : ∑ p ∈ P, (p + 1).factorization 3 ≤ r)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, (1 + 1 / (p : ℚ)) / t ^ ((p + 1).factorization 3) ≤ β p ∧
      β p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ ((p + 1).factorization 3))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      β c ≠ (((c : ℚ) + 1) / ((c : ℚ) - 1)) / t ^ ((c + 1).factorization 3) →
      ((1 + 1 / (c : ℚ)) / t ^ ((c + 1).factorization 3)) * β p ≤ β c) :
    ∃ L : Finset ℕ, L ⊆ P ∧ (∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * t ^ r * ∏ q ∈ L, β q := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have htpos : (0 : ℚ) < t := lt_of_lt_of_le (by norm_num) ht
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  let α : ℕ → ℚ := fun p => (1 + 1 / (p : ℚ)) / t ^ ((p + 1).factorization 3)
  have hαpos : ∀ p ∈ P, 0 < α p := fun p hp => by
    have hp0 : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    exact div_pos (by positivity) (pow_pos htpos _)
  have hpath := path_bound_w g α β P.card P rfl hαpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) =
          ((((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)) / t ^ ((g p + 1).factorization 3)
      · rw [hsp]
        have htp : (1 : ℚ) ≤ t ^ ((p + 1).factorization 3) := one_le_pow₀ ht
        have hpBnonneg : (0 : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
          have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast (hP p hp).1.two_le
          exact div_nonneg (by linarith) (by linarith)
        have hbp : β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
          (hB p hp).2.trans (div_le_self hpBnonneg htp)
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        have hstep := (mul_le_mul_of_nonneg_left hbp h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
        have hd0 : (0 : ℚ) < t ^ ((g p + 1).factorization 3) := pow_pos htpos _
        show ((1 + 1 / ((g p : ℕ) : ℚ)) / t ^ ((g p + 1).factorization 3)) * β p ≤
          ((((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)) / t ^ ((g p + 1).factorization 3)
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hstep hd0.le
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hprod_t : ∏ p ∈ P, (1 + 1 / (p : ℚ)) =
      t ^ (∑ p ∈ P, (p + 1).factorization 3) * ∏ p ∈ P, α p := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    have htd : t ^ ((p + 1).factorization 3) ≠ 0 := (pow_pos htpos _).ne'
    dsimp [α]
    field_simp
  refine ⟨P.filter (fun q => g q ∉ P), Finset.filter_subset _ _, hleaf, ?_⟩
  have hfac : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) :=
    mul_nonneg (by positivity) (div_nonneg (Nat.cast_nonneg _) hKq.le)
  have htp : t ^ (∑ p ∈ P, (p + 1).factorization 3) ≤ t ^ r := pow_le_pow_right₀ ht hrem
  have hαp : (0 : ℚ) ≤ ∏ p ∈ P, α p := Finset.prod_nonneg fun p hp => (hαpos p hp).le
  have htr : (0 : ℚ) ≤ t ^ r := (pow_pos htpos r).le
  calc (2 : ℚ) = (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) := hEq.symm
    _ = (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
          (t ^ (∑ p ∈ P, (p + 1).factorization 3) * ∏ p ∈ P, α p) := by rw [hprod_t]
    _ ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * (t ^ r * ∏ p ∈ P, α p) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htp hαp) hfac
    _ ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * (t ^ r * ∏ q ∈ P.filter (fun q => g q ∉ P), β q) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpath htr) hfac
    _ = (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * t ^ r * ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
          ring

private lemma three_budget_local {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 3)
    (E : (2 ^ a + 1) * 8192 * ∏ p ∈ Q, (p + 1) = 2 ^ (a + 1) * 6561 * ∏ p ∈ Q, p) :
    ∑ q ∈ Q, (q + 1).factorization 3 ≤ 8 := by
  have dn : (∏ p ∈ Q, (p + 1)) ∣ 2 ^ (a + 1) * 6561 * ∏ p ∈ Q, p := E ▸ dvd_mul_left _ _
  have hnq : ∀ p ∈ Q, p ≠ 0 := fun p hp => (hQ p hp).1.ne_zero
  have hnp : (∏ p ∈ Q, p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have hd : ∀ p ∈ Q, p + 1 ≠ 0 := fun p _ => by omega
  have v := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hd) (by positivity)).mpr dn 3
  have hq0 (q : ℕ) (hq : q ∈ Q) : q.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hQ q hq).2 ((Nat.prime_dvd_prime_iff_eq
      (show Nat.Prime 3 by decide) (hQ q hq).1).mp h).symm)
  have htwo : (2 ^ (a + 1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬ 3 ∣ 2) ((show Nat.Prime 3 by decide).dvd_of_dvd_pow h))
  have hkernel : Nat.factorization 6561 3 = 8 := by decide +kernel
  rw [Nat.factorization_prod_apply hd, Nat.factorization_mul (by positivity) hnp,
      Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_prod_apply hnq, htwo, hkernel] at v
  have hz : ∑ q ∈ Q, q.factorization 3 = 0 := sum_eq_zero hq0
  simpa [hz] using v

private lemma not_five_dvd_succ {a : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime)
    (E : (2 ^ a + 1) * 8192 * ∏ p ∈ Q, (p + 1) = 2 ^ (a + 1) * 6561 * ∏ p ∈ Q, p)
    (h5 : 5 ∣ 2 ^ a + 1) {p : ℕ} (hp : p ∈ Q) : ¬ 5 ∣ p + 1 := by
  intro h5p
  have hd1 : (2 ^ a + 1) * (p + 1) ∣ (2 ^ a + 1) * 8192 * ∏ q ∈ Q, (q + 1) := by
    have hpprod : p + 1 ∣ ∏ q ∈ Q, (q + 1) := Finset.dvd_prod_of_mem (fun q => q + 1) hp
    calc (2 ^ a + 1) * (p + 1)
        ∣ (2 ^ a + 1) * ∏ q ∈ Q, (q + 1) := mul_dvd_mul_left _ hpprod
      _ ∣ ((2 ^ a + 1) * 8192) * ∏ q ∈ Q, (q + 1) := by
          rw [mul_assoc, mul_comm 8192, ← mul_assoc]
          exact dvd_mul_right _ _
  have hd2 : 5 ^ 2 ∣ 2 ^ (a + 1) * 6561 * ∏ q ∈ Q, q := by
    rw [← E]
    exact (show 5 ^ 2 ∣ (2 ^ a + 1) * (p + 1) by rw [sq]; exact mul_dvd_mul h5 h5p).trans hd1
  have hnq : ∀ q ∈ Q, q ≠ 0 := fun q hq => (hQ q hq).ne_zero
  have hnp : (∏ q ∈ Q, q) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have v := (Nat.factorization_le_iff_dvd (by decide : 5 ^ 2 ≠ 0) (by positivity)).mpr hd2 5
  have h5prime : Nat.Prime 5 := by decide
  have hpow : (5 ^ 2).factorization 5 = 2 := by rw [Nat.factorization_pow_self h5prime]
  have h2 : (2 ^ (a + 1)).factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬ 5 ∣ 2) (h5prime.dvd_of_dvd_pow h))
  have hk : Nat.factorization 6561 5 = 0 := by decide +kernel
  rw [hpow, Nat.factorization_mul (by positivity) hnp,
      Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply, Finsupp.add_apply,
      h2, hk, zero_add, zero_add, Nat.factorization_prod_apply hnq] at v
  have hsum : ∑ q ∈ Q, q.factorization 5 ≤ 1 := by
    have hite : ∑ q ∈ Q, q.factorization 5 = ∑ q ∈ Q, (if q = 5 then 1 else 0) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      by_cases hq5 : q = 5
      · subst hq5; simp [Nat.Prime.factorization_self h5prime]
      · simp [hq5]
        exact Nat.factorization_eq_zero_of_not_dvd
          (fun h => hq5 ((Nat.prime_dvd_prime_iff_eq h5prime (hQ q hq)).mp h).symm)
    rw [hite, Finset.sum_ite_eq']
    split_ifs <;> omega
  omega

private lemma parent_quot_exists {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p + 1) :
    ∃ j : ℕ, 0 < j ∧ p + 1 = 2 * j * c := by
  have h2p : 2 ∣ p + 1 := by
    have := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    omega
  have hcop : Nat.Coprime 2 c := (Nat.prime_two.coprime_iff_not_dvd).mpr fun h =>
    hc2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hc).mp h).symm
  have h2c : 2 * c ∣ p + 1 := hcop.mul_dvd_of_dvd_of_dvd h2p hd
  obtain ⟨j, hj⟩ := h2c
  refine ⟨j, ?_, by linarith⟩
  by_contra h0
  have hj0 : j = 0 := by omega
  simp [hj0] at hj

private lemma parent_quot_two_pow {p c j : ℕ}
    (hj0 : 0 < j) (hjc : j < c) (heq : p + 1 = 2 * j * c)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ p + 1 → c ≤ r)
    (h3j : ¬ 3 ∣ j) :
    ∃ k : ℕ, j = 2 ^ k := by
  apply two_pow_of_no_odd_prime
  intro r hr hr2 hrj
  have hr3 : r ≠ 3 := fun h => h3j (h ▸ hrj)
  have hrp : r ∣ p + 1 := by
    rw [heq]
    exact hrj.trans ((dvd_mul_left j 2).trans (dvd_mul_right (2 * j) c))
  have hcr : c ≤ r := hmin r hr hr2 hr3 hrp
  have hrle : r ≤ j := Nat.le_of_dvd hj0 hrj
  omega

private lemma three_dvd_of_quot {p c j : ℕ}
    (heq : p + 1 = 2 * j * c) (h3j : 3 ∣ j) : 3 ∣ p + 1 := by
  rw [heq]
  exact h3j.trans ((dvd_mul_left j 2).trans (dvd_mul_right (2 * j) c))

private def tVal : ℚ := 95 / 94

private def βFun (p : ℕ) : ℚ :=
  if p = 3 then 1
  else if p = 7 then 1
  else if p = 5 then (6 / 5) / tVal
  else if p = 43 then 43 / 42
  else if p = 61 then 248 / 243
  else if p = 11 then ((12 / 11) / tVal) * (43 / 42)
  else if p = 23 then ((24 / 23) / tVal) * (368 / 366)
  else if p = 31 then (32 / 31) * (248 / 243)
  else if p = 47 then ((48 / 47) / tVal) * (752 / 750)
  else if p = 53 then ((54 / 53) / tVal ^ 3) * (212 / 210)
  else if p = 71 then ((72 / 71) / tVal ^ 2) * (284 / 282)
  else if p = 127 then 127 / 126
  else (((p : ℚ) + 1) / ((p : ℚ) - 1)) / tVal ^ ((p + 1).factorization 3)

private lemma βFun_le_of_ge {p P0 : ℕ} (hp : 2 ≤ p) (hge : P0 ≤ p) (hP0 : 2 ≤ P0)
    (hB : βFun p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / tVal ^ ((p + 1).factorization 3)) :
    βFun p ≤ ((P0 : ℚ) + 1) / ((P0 : ℚ) - 1) := by
  have ht1 : (1 : ℚ) ≤ tVal := by norm_num [tVal]
  have hpBnonneg : (0 : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp
    exact div_nonneg (by linarith) (by linarith)
  exact (hB.trans (div_le_self hpBnonneg (one_le_pow₀ ht1))).trans (B_anti hP0 hge)

private lemma βFun_le_of_ge_div3 {p P0 : ℕ} (hp : 2 ≤ p) (hge : P0 ≤ p) (hP0 : 2 ≤ P0)
    (h3 : 3 ∣ p + 1)
    (hB : βFun p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / tVal ^ ((p + 1).factorization 3)) :
    βFun p ≤ (((P0 : ℚ) + 1) / ((P0 : ℚ) - 1)) / tVal := by
  have ht1 : (1 : ℚ) ≤ tVal := by norm_num [tVal]
  have htpos : (0 : ℚ) < tVal := by norm_num [tVal]
  have hv : 1 ≤ (p + 1).factorization 3 :=
    (show Nat.Prime 3 by decide).factorization_pos_of_dvd (by omega) h3
  have hpBnonneg : (0 : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp
    exact div_nonneg (by linarith) (by linarith)
  have h1 : (((p : ℚ) + 1) / ((p : ℚ) - 1)) / tVal ^ ((p + 1).factorization 3) ≤
      (((p : ℚ) + 1) / ((p : ℚ) - 1)) / tVal := by
    have hpow : tVal ≤ tVal ^ ((p + 1).factorization 3) := by
      simpa using pow_le_pow_right₀ ht1 hv
    exact div_le_div_of_nonneg_left hpBnonneg htpos hpow
  have h2 : (((p : ℚ) + 1) / ((p : ℚ) - 1)) / tVal ≤ (((P0 : ℚ) + 1) / ((P0 : ℚ) - 1)) / tVal :=
    div_le_div_of_nonneg_right (B_anti hP0 hge) htpos.le
  exact hB.trans (h1.trans h2)

private lemma small_three_leaves :
    ∀ q : Fin 189, q.val.Prime → q.val ≠ 2 → q.val ≠ 3 → q.val ≠ 7 → q.val ≠ 17 →
    3 ∣ q.val + 1 → (∀ r ∈ (q.val + 1).primeFactors, r = 2 ∨ r = 3) →
    q.val = 5 ∨ q.val = 11 ∨ q.val = 23 ∨ q.val = 47 ∨ q.val = 53 ∨ q.val = 71 ∨ q.val = 107 := by
  decide +kernel

private lemma βFun_bounds {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp7 : p ≠ 7) :
    (1 + 1 / (p : ℚ)) / tVal ^ ((p + 1).factorization 3) ≤ βFun p ∧
    βFun p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / tVal ^ ((p + 1).factorization 3) := by
  have htpos : (0 : ℚ) < tVal := by norm_num [tVal]
  by_cases h5 : p = 5
  · subst h5
    have hv : (5 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
    rw [hv]; norm_num [βFun, tVal]
  by_cases h43 : p = 43
  · subst h43
    have hv : (43 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
    rw [hv]; norm_num [βFun, tVal]
  by_cases h61 : p = 61
  · subst h61
    have hv : (61 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
    rw [hv]; norm_num [βFun, tVal]
  by_cases h11 : p = 11
  · subst h11
    have hv : (11 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
    rw [hv]; norm_num [βFun, tVal]
  by_cases h23 : p = 23
  · subst h23
    have hv : (23 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
    rw [hv]; norm_num [βFun, tVal]
  by_cases h31 : p = 31
  · subst h31
    have hv : (31 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
    rw [hv]; norm_num [βFun, tVal]
  by_cases h47 : p = 47
  · subst h47
    have hv : (47 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
    rw [hv]; norm_num [βFun, tVal]
  by_cases h53 : p = 53
  · subst h53
    have hv : (53 + 1 : ℕ).factorization 3 = 3 := by decide +kernel
    rw [hv]; norm_num [βFun, tVal]
  by_cases h71 : p = 71
  · subst h71
    have hv : (71 + 1 : ℕ).factorization 3 = 2 := by decide +kernel
    rw [hv]; norm_num [βFun, tVal]
  by_cases h127 : p = 127
  · subst h127
    have hv : (127 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
    rw [hv]; norm_num [βFun, tVal]
  have hdef : βFun p = (((p : ℚ) + 1) / ((p : ℚ) - 1)) / tVal ^ ((p + 1).factorization 3) := by
    simp [βFun, hp3, hp7, h5, h43, h61, h11, h23, h31, h47, h53, h71, h127]
  rw [hdef]
  exact ⟨div_le_div_of_nonneg_right (one_add_le_B hp.two_le) (pow_pos htpos _).le, le_rfl⟩

private lemma two_pow_cases_lt_4 {j k : ℕ} (hj : j = 2 ^ k) (hlt : j < 4) :
    j = 1 ∨ j = 2 := by
  have hk : k < 2 := by
    by_contra h
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  interval_cases k <;> simp [hj]

private lemma two_pow_cases_lt_8 {j k : ℕ} (hj : j = 2 ^ k) (hlt : j < 8) :
    j = 1 ∨ j = 2 ∨ j = 4 := by
  have hk : k < 3 := by
    by_contra h
    have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  interval_cases k <;> simp [hj]

private lemma two_pow_cases_lt_16 {j k : ℕ} (hj : j = 2 ^ k) (hlt : j < 16) :
    j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 8 := by
  have hk : k < 4 := by
    by_contra h
    have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  interval_cases k <;> simp [hj]

private lemma two_pow_cases_lt_43 {j k : ℕ} (hj : j = 2 ^ k) (hlt : j < 43) :
    j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 8 ∨ j = 16 ∨ j = 32 := by
  have hk : k < 6 := by
    by_contra h
    have : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  interval_cases k <;> simp [hj]

private lemma two_pow_cases_lt_127 {j k : ℕ} (hj : j = 2 ^ k) (hlt : j < 127) :
    j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 8 ∨ j = 16 ∨ j = 32 ∨ j = 64 := by
  have hk : k < 7 := by
    by_contra h
    have : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  interval_cases k <;> simp [hj]

private lemma h4_step {p c : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpB : βFun p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / tVal ^ ((p + 1).factorization 3))
    (hno5 : ¬ 5 ∣ p + 1)
    (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c ≠ 3) (hc7 : c ≠ 7)
    (hd : c ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({3} : Finset ℕ) → c' ∣ p + 1 → c ≤ c')
    (hne : βFun c ≠ (((c : ℚ) + 1) / ((c : ℚ) - 1)) / tVal ^ ((c + 1).factorization 3)) :
    ((1 + 1 / (c : ℚ)) / tVal ^ ((c + 1).factorization 3)) * βFun p ≤ βFun c := by
  have hmin' : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ p + 1 → c ≤ r :=
    fun r hr hr2 hr3 hrd => hmin r hr hr2 (by simp [hr3]) hrd
  obtain ⟨j, hj0, heq⟩ := parent_quot_exists hp hp2 hc hc2 hd
  by_cases h5 : c = 5
  · subst h5; exact False.elim (hno5 hd)
  by_cases h43 : c = 43
  · subst h43
    have hv : (43 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
    rw [hv]; simp only [pow_zero, div_one]
    have hbp : βFun p ≤ (3698 : ℚ) / 3696 := by
      by_cases h3j : 3 ∣ j
      · have hj3 : 3 ≤ j := Nat.le_of_dvd hj0 h3j
        have hpge : 257 ≤ p := by omega
        have h3p := three_dvd_of_quot heq h3j
        exact (βFun_le_of_ge_div3 hp.two_le hpge (by decide) h3p hpB).trans (by norm_num [tVal])
      · by_cases hlt : j < 43
        · obtain ⟨k, hk⟩ := parent_quot_two_pow hj0 hlt heq hmin' h3j
          rcases two_pow_cases_lt_43 hk hlt with rfl | rfl | rfl | rfl | rfl | rfl
          · have hpeq : p = 85 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 171 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 343 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 687 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 1375 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 2751 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
        · have hpge : 3697 ≤ p := by omega
          exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc (1 + 1 / (43 : ℚ)) * βFun p
        ≤ (1 + 1 / (43 : ℚ)) * (3698 / 3696) := mul_le_mul_of_nonneg_left hbp (by positivity)
      _ ≤ βFun 43 := by norm_num [βFun]
  by_cases h61 : c = 61
  · subst h61
    have hv : (61 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
    rw [hv]; simp only [pow_zero, div_one]
    have hbp : βFun p ≤ (488 : ℚ) / 486 := by
      by_cases h3j : 3 ∣ j
      · have hj3 : 3 ≤ j := Nat.le_of_dvd hj0 h3j
        have hpge : 365 ≤ p := by omega
        have h3p := three_dvd_of_quot heq h3j
        exact (βFun_le_of_ge_div3 hp.two_le hpge (by decide) h3p hpB).trans (by norm_num [tVal])
      · by_cases hlt : j < 4
        · obtain ⟨k, hk⟩ := parent_quot_two_pow hj0 (by omega) heq hmin' h3j
          rcases two_pow_cases_lt_4 hk hlt with rfl | rfl
          · have hpeq : p = 121 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 243 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
        · have hpge : 487 ≤ p := by omega
          exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc (1 + 1 / (61 : ℚ)) * βFun p
        ≤ (1 + 1 / (61 : ℚ)) * (488 / 486) := mul_le_mul_of_nonneg_left hbp (by positivity)
      _ ≤ βFun 61 := by norm_num [βFun]
  by_cases h11 : c = 11
  · subst h11
    have hv : (11 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
    rw [hv]; simp only [pow_one]
    have hbp : βFun p ≤ (43 : ℚ) / 42 := by
      by_cases h3j : 3 ∣ j
      · have hj6 : 6 ≤ j := by
          obtain ⟨q, rfl⟩ := h3j
          by_cases hq1 : q = 1
          · subst hq1
            have hpeq : p = 65 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · omega
        have hpge : 131 ≤ p := by omega
        have h3p := three_dvd_of_quot heq h3j
        exact (βFun_le_of_ge_div3 hp.two_le hpge (by decide) h3p hpB).trans (by norm_num [tVal])
      · by_cases hlt : j < 11
        · obtain ⟨k, hk⟩ := parent_quot_two_pow hj0 hlt heq hmin' h3j
          rcases two_pow_cases_lt_16 hk (by omega) with rfl | rfl | rfl | rfl
          · have hpeq : p = 21 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 43 := by omega
            rw [hpeq]; norm_num [βFun]
          · have hpeq : p = 87 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 175 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
        · have hpge : 241 ≤ p := by omega
          exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc ((1 + 1 / (11 : ℚ)) / tVal) * βFun p
        ≤ ((1 + 1 / (11 : ℚ)) / tVal) * (43 / 42) :=
          mul_le_mul_of_nonneg_left hbp (by norm_num [tVal])
      _ ≤ βFun 11 := by norm_num [βFun, tVal]
  by_cases h23 : c = 23
  · subst h23
    have hv : (23 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
    rw [hv]; simp only [pow_one]
    have hbp : βFun p ≤ (368 : ℚ) / 366 := by
      by_cases h3j : 3 ∣ j
      · have hj3 : 3 ≤ j := Nat.le_of_dvd hj0 h3j
        have hpge : 137 ≤ p := by omega
        have h3p := three_dvd_of_quot heq h3j
        exact (βFun_le_of_ge_div3 hp.two_le hpge (by decide) h3p hpB).trans (by norm_num [tVal])
      · by_cases hlt : j < 8
        · obtain ⟨k, hk⟩ := parent_quot_two_pow hj0 (by omega) heq hmin' h3j
          rcases two_pow_cases_lt_8 hk hlt with rfl | rfl | rfl
          · have hpeq : p = 45 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 91 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 183 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
        · have hpge : 367 ≤ p := by omega
          exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc ((1 + 1 / (23 : ℚ)) / tVal) * βFun p
        ≤ ((1 + 1 / (23 : ℚ)) / tVal) * (368 / 366) :=
          mul_le_mul_of_nonneg_left hbp (by norm_num [tVal])
      _ ≤ βFun 23 := by norm_num [βFun, tVal]
  by_cases h31 : c = 31
  · subst h31
    have hv : (31 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
    rw [hv]; simp only [pow_zero, div_one]
    have hbp : βFun p ≤ (248 : ℚ) / 243 := by
      by_cases h3j : 3 ∣ j
      · have hj6 : 6 ≤ j := by
          obtain ⟨q, rfl⟩ := h3j
          by_cases hq1 : q = 1
          · subst hq1
            have hpeq : p = 185 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · omega
        have hpge : 371 ≤ p := by omega
        have h3p := three_dvd_of_quot heq h3j
        exact (βFun_le_of_ge_div3 hp.two_le hpge (by decide) h3p hpB).trans (by norm_num [tVal])
      · by_cases hlt : j < 16
        · obtain ⟨k, hk⟩ := parent_quot_two_pow hj0 (by omega) heq hmin' h3j
          rcases two_pow_cases_lt_16 hk hlt with rfl | rfl | rfl | rfl
          · have hpeq : p = 61 := by omega
            rw [hpeq]; norm_num [βFun]
          · have hpeq : p = 123 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 247 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 495 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
        · have hpge : 991 ≤ p := by omega
          exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc (1 + 1 / (31 : ℚ)) * βFun p
        ≤ (1 + 1 / (31 : ℚ)) * (248 / 243) := mul_le_mul_of_nonneg_left hbp (by positivity)
      _ ≤ βFun 31 := by norm_num [βFun]
  by_cases h47 : c = 47
  · subst h47
    have hv : (47 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
    rw [hv]; simp only [pow_one]
    have hbp : βFun p ≤ (752 : ℚ) / 750 := by
      by_cases h3j : 3 ∣ j
      · have hj3 : 3 ≤ j := Nat.le_of_dvd hj0 h3j
        have hpge : 281 ≤ p := by omega
        have h3p := three_dvd_of_quot heq h3j
        exact (βFun_le_of_ge_div3 hp.two_le hpge (by decide) h3p hpB).trans (by norm_num [tVal])
      · by_cases hlt : j < 8
        · obtain ⟨k, hk⟩ := parent_quot_two_pow hj0 (by omega) heq hmin' h3j
          rcases two_pow_cases_lt_8 hk hlt with rfl | rfl | rfl
          · have hpeq : p = 93 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 187 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 375 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
        · have hpge : 751 ≤ p := by omega
          exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc ((1 + 1 / (47 : ℚ)) / tVal) * βFun p
        ≤ ((1 + 1 / (47 : ℚ)) / tVal) * (752 / 750) :=
          mul_le_mul_of_nonneg_left hbp (by norm_num [tVal])
      _ ≤ βFun 47 := by norm_num [βFun, tVal]
  by_cases h53 : c = 53
  · subst h53
    have hv : (53 + 1 : ℕ).factorization 3 = 3 := by decide +kernel
    rw [hv]
    have hj2 : 2 ≤ j := by
      by_contra hlt
      have hj1 : j = 1 := by omega
      have hpeq : p = 105 := by omega
      rw [hpeq] at hp; exact False.elim (by norm_num at hp)
    have hpge : 211 ≤ p := by omega
    have hbp : βFun p ≤ (212 : ℚ) / 210 :=
      (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc ((1 + 1 / (53 : ℚ)) / tVal ^ 3) * βFun p
        ≤ ((1 + 1 / (53 : ℚ)) / tVal ^ 3) * (212 / 210) :=
          mul_le_mul_of_nonneg_left hbp (by norm_num [tVal])
      _ ≤ βFun 53 := by norm_num [βFun, tVal]
  by_cases h71 : c = 71
  · subst h71
    have hv : (71 + 1 : ℕ).factorization 3 = 2 := by decide +kernel
    rw [hv]
    have hj2 : 2 ≤ j := by
      by_contra hlt
      have hj1 : j = 1 := by omega
      have hpeq : p = 141 := by omega
      rw [hpeq] at hp; exact False.elim (by norm_num at hp)
    have hpge : 283 ≤ p := by omega
    have hbp : βFun p ≤ (284 : ℚ) / 282 :=
      (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc ((1 + 1 / (71 : ℚ)) / tVal ^ 2) * βFun p
        ≤ ((1 + 1 / (71 : ℚ)) / tVal ^ 2) * (284 / 282) :=
          mul_le_mul_of_nonneg_left hbp (by norm_num [tVal])
      _ ≤ βFun 71 := by norm_num [βFun, tVal]
  by_cases h127 : c = 127
  · subst h127
    have hv : (127 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
    rw [hv]; simp only [pow_zero, div_one]
    have hbp : βFun p ≤ (32258 : ℚ) / 32256 := by
      by_cases h3j : 3 ∣ j
      · have hj3 : 3 ≤ j := Nat.le_of_dvd hj0 h3j
        have hpge : 761 ≤ p := by omega
        have h3p := three_dvd_of_quot heq h3j
        exact (βFun_le_of_ge_div3 hp.two_le hpge (by decide) h3p hpB).trans (by norm_num [tVal])
      · by_cases hlt : j < 127
        · obtain ⟨k, hk⟩ := parent_quot_two_pow hj0 hlt heq hmin' h3j
          rcases two_pow_cases_lt_127 hk hlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · have hpeq : p = 253 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 507 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 1015 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 2031 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 4063 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 8127 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 16255 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
        · have hpge : 32257 ≤ p := by omega
          exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc (1 + 1 / (127 : ℚ)) * βFun p
        ≤ (1 + 1 / (127 : ℚ)) * (32258 / 32256) := mul_le_mul_of_nonneg_left hbp (by positivity)
      _ ≤ βFun 127 := by norm_num [βFun]
  exact False.elim (hne (by simp [βFun, hc3, hc7, h5, h43, h61, h11, h23, h31, h47, h53, h71, h127]))

private lemma three_leaves_prod_bound (T : Finset ℕ)
    (hT : ∀ q ∈ T, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 7 ∧ q ≠ 17 ∧ 3 ∣ q + 1 ∧
      ∀ r ∈ (q + 1).primeFactors, r = 2 ∨ r = 3) :
    ∏ q ∈ T, βFun q ≤ βFun 5 * βFun 11 * βFun 23 * βFun 47 := by
  classical
  have ht1 : (1 : ℚ) ≤ tVal := by norm_num [tVal]
  have htpos : (0 : ℚ) < tVal := by norm_num [tVal]
  let S : Finset ℕ := {5, 11, 23, 47}
  have hpos : ∀ q ∈ T, 0 ≤ βFun q := fun q hq => by
    obtain ⟨hp, h2, h3, h7, -, -, -⟩ := hT q hq
    have hlo := (βFun_bounds hp h2 h3 h7).1
    have hp0 : (0 : ℚ) < q := by exact_mod_cast hp.pos
    exact (div_nonneg (by positivity) (pow_pos htpos _).le).trans hlo
  have hrest : ∀ q ∈ T.filter (fun q => q ∉ S), βFun q ≤ 1 := by
    intro q hq
    obtain ⟨hqT, hnotS⟩ := Finset.mem_filter.mp hq
    obtain ⟨hp, h2, h3, h7, h17, h3d, hsm⟩ := hT q hqT
    by_cases hbig : 189 ≤ q
    · have hB := (βFun_bounds hp h2 h3 h7).2
      exact (βFun_le_of_ge_div3 hp.two_le hbig (by decide) h3d hB).trans (by norm_num [tVal])
    · have hcases := small_three_leaves ⟨q, by omega⟩ hp h2 h3 h7 h17 h3d hsm
      change q = 5 ∨ q = 11 ∨ q = 23 ∨ q = 47 ∨ q = 53 ∨ q = 71 ∨ q = 107 at hcases
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hnotS (by simp [S]))
      · exact False.elim (hnotS (by simp [S]))
      · exact False.elim (hnotS (by simp [S]))
      · exact False.elim (hnotS (by simp [S]))
      · norm_num [βFun, tVal]
      · norm_num [βFun, tVal]
      · have hv : (107 + 1 : ℕ).factorization 3 = 3 := by decide +kernel
        have hB := (βFun_bounds hp h2 h3 h7).2
        rw [hv] at hB
        exact hB.trans (by norm_num [tVal])
  have hsplit := Finset.prod_filter_mul_prod_filter_not T (fun q => q ∈ S) βFun
  have hsmall : ∏ q ∈ T.filter (fun q => q ∈ S), βFun q ≤ ∏ q ∈ S, βFun q := by
    refine Finset.prod_le_prod_of_subset_of_one_le (f := βFun)
      (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun q hq => hpos q (Finset.mem_filter.mp hq).1)
      (fun q hq _ => ?_)
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num [βFun, tVal]
  have htail : ∏ q ∈ T.filter (fun q => q ∉ S), βFun q ≤ 1 :=
    Finset.prod_le_one (fun q hq => hpos q (Finset.mem_filter.mp hq).1) hrest
  have hsmall0 : 0 ≤ ∏ q ∈ T.filter (fun q => q ∈ S), βFun q :=
    Finset.prod_nonneg fun q hq => hpos q (Finset.mem_filter.mp hq).1
  have hSval : ∏ q ∈ S, βFun q = βFun 5 * βFun 11 * βFun 23 * βFun 47 := by
    simp only [S]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
    ring
  calc ∏ q ∈ T, βFun q
      = (∏ q ∈ T.filter (fun q => q ∈ S), βFun q) * (∏ q ∈ T.filter (fun q => q ∉ S), βFun q) :=
          hsplit.symm
    _ ≤ (∏ q ∈ T.filter (fun q => q ∈ S), βFun q) * 1 :=
          mul_le_mul_of_nonneg_left htail hsmall0
    _ = ∏ q ∈ T.filter (fun q => q ∈ S), βFun q := mul_one _
    _ ≤ ∏ q ∈ S, βFun q := hsmall
    _ = βFun 5 * βFun 11 * βFun 23 * βFun 47 := hSval

end E1052FiveInBaseTwo

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 E1052FiveInBaseTwo

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1.H1 := by
  classical
  intro a Q ha hQ E h5
  have ht1 : (1 : ℚ) ≤ tVal := by norm_num [tVal]
  have htpos : (0 : ℚ) < tVal := by norm_num [tVal]
  have hB : ∀ p ∈ Q, (1 + 1 / (p : ℚ)) / tVal ^ ((p + 1).factorization 3) ≤ βFun p ∧
      βFun p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / tVal ^ ((p + 1).factorization 3) :=
    fun p hp => βFun_bounds (hQ p hp).1 (hQ p hp).2.1 (hQ p hp).2.2.1 (hQ p hp).2.2.2.1
  have bk : ∀ c : ℕ, c.Prime → c ∣ 6561 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (e := 8) (show Nat.Prime 3 by decide)
  have hrem := three_budget_local (fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.2.1⟩) E
  have hno5 : ∀ p ∈ Q, ¬ 5 ∣ p + 1 :=
    fun p hp => not_five_dvd_succ (fun q hq => (hQ q hq).1) E h5 hp
  obtain ⟨L, hL, leaf, main⟩ := leaf_bound_t
    (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.1⟩) bk (by decide) E ht1 hrem βFun hB
    (fun p hp c hc hd hmin hne =>
      h4_step (hQ p hp).1 (hQ p hp).2.1 (hB p hp).2 (hno5 p hp)
        (hQ c hc).1 (hQ c hc).2.1 (hQ c hc).2.2.1 (hQ c hc).2.2.2.1 hd hmin hne)
  let T := L.filter (fun q => 3 ∣ q + 1)
  let M := L.filter (fun q => ¬ 3 ∣ q + 1)
  have hm : ∀ q ∈ M, ∃ i, q + 1 = 2 ^ i := fun q hq => by
    obtain ⟨hql, hnd⟩ := Finset.mem_filter.mp hq
    apply two_pow_of_no_odd_prime
    intro c hcp hc2 hc
    exact hnd ((Finset.mem_singleton.mp (leaf q hql c hcp hc2 hc)) ▸ hc)
  have mB : ∏ q ∈ M, βFun q ≤ (βFun 3 * βFun 7 * βFun 31 * βFun 127) * (2048 / 2047) :=
    mersenne_bound βFun M (fun q h => (hQ q (hL (Finset.mem_filter.mp h).1)).1) hm
      (fun q h => by
        have hq := hL (Finset.mem_filter.mp h).1
        have hp0 : (0 : ℚ) < q := by exact_mod_cast (hQ q hq).1.pos
        have hpos : (0 : ℚ) < βFun q :=
          lt_of_lt_of_le (div_pos (by positivity) (pow_pos htpos _)) (hB q hq).1
        have hp2 : (2 : ℚ) ≤ q := by exact_mod_cast (hQ q hq).1.two_le
        have hle : βFun q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) :=
          (hB q hq).2.trans (div_le_self (div_nonneg (by linarith) (by linarith)) (one_le_pow₀ ht1))
        exact ⟨hpos, hle⟩)
      (by norm_num [βFun])
  have sub : T ⊆ Q := (Finset.filter_subset _ _).trans hL
  have tB : ∏ q ∈ T, βFun q ≤ βFun 5 * βFun 11 * βFun 23 * βFun 47 :=
    three_leaves_prod_bound T fun q h => by
      have p := hQ q (sub h)
      exact ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2, (Finset.mem_filter.mp h).2,
        fun t ht => or_iff_not_imp_left.mpr (fun ht2 => Finset.mem_singleton.mp
          (leaf q (Finset.mem_filter.mp h).1 t (Nat.prime_of_mem_primeFactors ht) ht2
            (Nat.dvd_of_mem_primeFactors ht)))⟩
  have eq : (∏ q ∈ T, βFun q) * (∏ q ∈ M, βFun q) = ∏ q ∈ L, βFun q :=
    Finset.prod_filter_mul_prod_filter_not _ _ _
  rw [← eq] at main
  have mpos : 0 ≤ ∏ q ∈ M, βFun q := Finset.prod_nonneg fun q h => by
    have hq := hL (Finset.mem_filter.mp h).1
    have hp0 : (0 : ℚ) < q := by exact_mod_cast (hQ q hq).1.pos
    exact (div_nonneg (by positivity) (pow_pos htpos _).le).trans (hB q hq).1
  have tpos : 0 ≤ ∏ q ∈ T, βFun q := Finset.prod_nonneg fun q h => by
    have hq := sub h
    have hp0 : (0 : ℚ) < q := by exact_mod_cast (hQ q hq).1.pos
    exact (div_nonneg (by positivity) (pow_pos htpos _).le).trans (hB q hq).1
  have powlb : (2 : ℚ) ^ 12 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha
  have ap : 1 + 1 / (2 : ℚ) ^ a ≤ 4097 / 4096 := by
    norm_num at powlb
    rw [le_div_iff₀ (by norm_num)]
    field_simp
    linarith
  have hT0 : 0 ≤ βFun 5 * βFun 11 * βFun 23 * βFun 47 := by norm_num [βFun, tVal]
  have upper : (1 + 1 / (2 : ℚ) ^ a) * ((8192 : ℚ) / 6561) * tVal ^ 8 *
      ((∏ q ∈ T, βFun q) * (∏ q ∈ M, βFun q)) < 2 := by
    calc (1 + 1 / (2 : ℚ) ^ a) * ((8192 : ℚ) / 6561) * tVal ^ 8 *
          ((∏ q ∈ T, βFun q) * (∏ q ∈ M, βFun q))
        ≤ (4097 / 4096) * ((8192 : ℚ) / 6561) * tVal ^ 8 *
          ((βFun 5 * βFun 11 * βFun 23 * βFun 47) *
            ((βFun 3 * βFun 7 * βFun 31 * βFun 127) * (2048 / 2047))) := by gcongr
      _ < 2 := by norm_num [βFun, tVal]
  exact (not_lt_of_ge main) upper
