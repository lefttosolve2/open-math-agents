import OMAStatements.S_oeis_a084653
import Mathlib

-- Credit: @para1lel

namespace OMA.R_oeis_a084653_R1

open OMA.S_oeis_a084653 (Psp)
open ArithmeticFunction

private noncomputable abbrev ord₂ (m : ℕ) : ℕ := orderOf (2 : ZMod m)

private theorem order_criterion (m e : ℕ) : ord₂ m ∣ e ↔ 2 ^ e ≡ 1 [MOD m] := by
  rw [orderOf_dvd_iff_pow_eq_one]
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
    (ZMod.natCast_eq_natCast_iff (2 ^ e) 1 m)

private theorem psp_iff_congr (n : ℕ) : Psp n ↔ 1 < n ∧ ¬ n.Prime ∧ 2 ^ (n - 1) ≡ 1 [MOD n] := by
  unfold Psp
  rw [← Nat.probablePrime_iff_modEq n (show 1 ≤ (2 : ℕ) by decide)]
  rfl

private theorem psp_odd {n : ℕ} (hn : Psp n) : Odd n := by
  have hcop := Nat.coprime_of_probablePrime (n := n) (b := 2) hn.2.2 (by have := hn.1; omega) (by decide)
  have hnd := Nat.prime_two.coprime_iff_not_dvd.1 hcop.symm
  rw [Nat.dvd_iff_mod_eq_zero] at hnd
  exact Nat.odd_iff.2 (by omega)

private theorem factor_odd {p n : ℕ} (hn : Psp n) (hpn : p ∣ n) : Odd p := by
  have hd : ¬ 2 ∣ p := fun h => (psp_odd hn).not_two_dvd_nat (h.trans hpn)
  rw [Nat.dvd_iff_mod_eq_zero] at hd
  exact Nat.odd_iff.2 (by omega)

private theorem order_dvd_prime_pred {p : ℕ} (hp : p.Prime) (ho : Odd p) : ord₂ p ∣ p - 1 := by
  have hc := Nat.prime_two.coprime_iff_not_dvd.2 ho.not_two_dvd_nat
  have h := Nat.ModEq.pow_totient hc
  rw [Nat.totient_prime hp] at h
  exact (order_criterion p (p - 1)).2 h

private theorem ord_pos {p : ℕ} (hp : p.Prime) (ho : Odd p) : 0 < ord₂ p := by
  have hd := order_dvd_prime_pred hp ho
  by_contra! h
  have hzero : ord₂ p = 0 := by omega
  rw [hzero, zero_dvd_iff] at hd
  have := hp.two_le
  omega

private theorem psp_square_of_ord {p : ℕ} (hp : p.Prime) (h : ord₂ (p ^ 2) ∣ p - 1) : Psp (p ^ 2) := by
  have hp₂ := hp.two_le
  have hlt : p < p ^ 2 := by nlinarith
  have hpn : p ∣ p ^ 2 := dvd_pow_self _ (by decide)
  apply (psp_iff_congr _).2
  refine ⟨by omega, Nat.not_prime_of_dvd_of_lt hpn hp₂ hlt, (order_criterion _ _).1 ?_⟩
  have he : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hp₂
    rw [show 2 + t - 1 = 1 + t by omega]
    have h : 1 ≤ (2 + t) ^ 2 := by nlinarith
    apply (Nat.sub_eq_iff_eq_add h).2
    ring
  rw [he]
  exact h.trans (Nat.dvd_mul_right _ _)

private theorem square_order_dvd_pred {n p : ℕ} (hn : Psp n) (hp : p.Prime) (hd : p ^ 2 ∣ n) :
    ord₂ (p ^ 2) ∣ p - 1 := by
  have hdiv : p ∣ n := (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)).trans hd
  have hodd := factor_odd hn hdiv
  have hc : (2 : ℕ).Coprime (p ^ 2) := (Nat.prime_two.coprime_iff_not_dvd.2 hodd.not_two_dvd_nat).pow_right 2
  have ht := (order_criterion (p ^ 2) (p ^ 2).totient).2 (Nat.ModEq.pow_totient hc)
  rw [Nat.totient_prime_pow hp (by decide : 0 < (2 : ℕ))] at ht
  norm_num at ht
  have ho := (order_criterion (p ^ 2) (n - 1)).2
    (Nat.ModEq.of_dvd hd ((psp_iff_congr n).1 hn).2.2)
  have hnd : ¬ p ∣ n - 1 := by
    intro hn'
    have hh := Nat.dvd_sub hdiv hn'
    have hn₁ := hn.1
    rw [show n - (n - 1) = 1 by omega] at hh
    exact hp.not_dvd_one hh
  have hcop : (ord₂ (p ^ 2)).Coprime p :=
    (hp.coprime_iff_not_dvd.2 (fun h => hnd (h.trans ho))).symm
  exact hcop.dvd_of_dvd_mul_left ht

/-- A repeated prime factor of a pseudoprime already supplies a prime-square pseudoprime. -/
theorem square_factor_psp {n p : ℕ} (hn : Psp n) (hp : p.Prime) (hd : p ^ 2 ∣ n) : Psp (p ^ 2) :=
  psp_square_of_ord hp (square_order_dvd_pred hn hp hd)

/-- The exact Wieferich congruence for a prime-square pseudoprime. -/
theorem prime_square_iff {p : ℕ} (hp : p.Prime) : Psp (p ^ 2) ↔ 2 ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
  constructor
  · intro hs
    exact (order_criterion _ _).1 (square_order_dvd_pred hs hp dvd_rfl)
  · intro h
    exact psp_square_of_ord hp ((order_criterion _ _).2 h)

private abbrev Fresh (n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, ∀ m < n, Psp m → ¬ p ∣ m

private theorem primitive_repeated {n : ℕ} (hn : Psp n) (hf : Fresh n) (hs : ¬ Squarefree n) :
    ∃ p : ℕ, p.Prime ∧ n = p ^ 2 := by
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p, hp, hd⟩ := hs
  rw [← pow_two] at hd
  have hpn : p ∣ n := (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)).trans hd
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpn, by have := hn.1; omega⟩
  have hle := Nat.le_of_dvd (by have := hn.1; omega) hd
  refine ⟨p, hp, le_antisymm ?_ hle⟩
  by_contra! hlt
  exact hf p hmem (p ^ 2) hlt (square_factor_psp hn hp hd) (dvd_pow_self p (by decide))

/-- Squarefree Fermat congruences are exactly the local divisibility tests on orders. -/
theorem squarefree_congruence {n : ℕ} (hn : Squarefree n) (hn₁ : 1 < n) :
    2 ^ (n - 1) ≡ 1 [MOD n] ↔ ∀ p ∈ n.primeFactors, ord₂ p ∣ n - 1 := by
  constructor
  · intro h p hp
    exact (order_criterion _ _).2 (h.of_dvd (Nat.dvd_of_mem_primeFactors hp))
  · intro h
    let k := 2 ^ (n - 1) - 1
    have hk : k ≠ 0 := by
      have hb : 1 < 2 ^ (n - 1) := one_lt_pow₀ (by decide) (by omega)
      dsimp [k]
      omega
    have hsub : n.primeFactors ⊆ k.primeFactors := by
      intro p hp
      have hmod := (order_criterion p (n - 1)).1 (h p hp)
      have hd : p ∣ k := by
        dsimp [k]
        have hx := hmod.symm.dvd'
        exact hx
      exact Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors hp, hd, hk⟩
    have hd := (Nat.prod_primeFactors_dvd_iff hk).2 hsub
    rw [Nat.prod_primeFactors_of_squarefree hn] at hd
    exact (Nat.probablePrime_iff_modEq n (show 1 ≤ (2 : ℕ) by decide)).1 hd

private theorem reduced_cofactor {p m : ℕ} (hp : p.Prime) (hm : Psp m) (hd : p ∣ m) :
    ∃ k : ℕ, 0 < k ∧ m = p * (1 + k * ord₂ p) := by
  obtain ⟨c, hc⟩ := hd
  have hp₂ := hp.two_le
  have hc₂ : 2 ≤ c := by
    by_contra! h
    interval_cases c <;> simp_all [Psp]
  have ho := factor_odd hm (show p ∣ m from ⟨c, hc⟩)
  have hord := order_dvd_prime_pred hp ho
  have hdiv : ord₂ p ∣ m - 1 :=
    (order_criterion _ _).2 (((psp_iff_congr m).1 hm).2.2.of_dvd ⟨c, hc⟩)
  have he : m - 1 = (p - 1) * c + (c - 1) := by
    have hp₁ : 1 ≤ p := by omega
    have hc₁ : 1 ≤ c := by omega
    have hm₁ : 1 ≤ m := by have := hm.1; omega
    have hsum := Nat.sub_add_cancel hc₁
    apply (Nat.sub_eq_iff_eq_add hm₁).2
    rw [add_assoc, hsum, hc]
    conv_rhs => arg 2; rw [← one_mul c]
    rw [← Nat.add_mul, Nat.sub_add_cancel hp₁]
  rw [he] at hdiv
  obtain ⟨k, hk⟩ := (Nat.dvd_add_iff_right (hord.trans (Nat.dvd_mul_right _ _))).2 hdiv
  have hk₀ : 0 < k := by
    by_contra! h
    have hzero : k = 0 := by omega
    rw [hzero, mul_zero] at hk
    omega
  refine ⟨k, hk₀, ?_⟩
  have hc' : c = 1 + k * ord₂ p := by rw [mul_comm k]; omega
  rw [hc, ← hc']

private noncomputable abbrev witness (p k : ℕ) : ℕ := p * (1 + k * ord₂ p)

private theorem witness_composite {p k : ℕ} (hp : p.Prime) (ho : Odd p) (hk : 0 < k) :
    1 < witness p k ∧ ¬ (witness p k).Prime := by
  have h₂ := hp.two_le
  have hpos := Nat.mul_pos hk (ord_pos hp ho)
  have hlt : p < witness p k := by
    change p < p * (1 + k * ord₂ p)
    simpa only [mul_one] using (Nat.mul_lt_mul_left hp.pos).2 (show 1 < 1 + k * ord₂ p by omega)
  exact ⟨by omega, Nat.not_prime_of_dvd_of_lt (Nat.dvd_mul_right _ _) h₂ hlt⟩

private theorem fresh_iff {n : ℕ} (hn : Psp n) : Fresh n ↔
    ∀ p ∈ n.primeFactors, ∀ k : ℕ, 0 < k → witness p k < n →
      ¬ 2 ^ (witness p k - 1) ≡ 1 [MOD witness p k] := by
  constructor
  · intro hf p hp k hk hlt hc
    have hpn := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨h₁, h₂⟩ := witness_composite (Nat.prime_of_mem_primeFactors hp) (factor_odd hn hpn) hk
    exact hf p hp (witness p k) hlt ((psp_iff_congr _).2 ⟨h₁, h₂, hc⟩) (Nat.dvd_mul_right _ _)
  · intro hf p hp m hlt hm hd
    obtain ⟨k, hk, he⟩ := reduced_cofactor (Nat.prime_of_mem_primeFactors hp) hm hd
    rw [he] at hm hlt
    exact hf p hp k hk hlt ((psp_iff_congr _).1 hm).2.2

private theorem psp_341 : Psp 341 := by unfold Psp; decide +kernel
private theorem psp_561 : Psp 561 := by unfold Psp; decide +kernel
private theorem psp_645 : Psp 645 := by unfold Psp; decide +kernel
private theorem psp_1105 : Psp 1105 := by unfold Psp; decide +kernel
private theorem psp_1387 : Psp 1387 := by unfold Psp; decide +kernel
private theorem psp_1729 : Psp 1729 := by unfold Psp; decide +kernel
private theorem psp_2047 : Psp 2047 := by unfold Psp; decide +kernel

private theorem small_prime_witness {p : ℕ} (hp : p.Prime) (ho : Odd p) (hl : p ≤ 23) :
    ∃ m ≤ 2047, Psp m ∧ p ∣ m := by
  rw [Nat.odd_iff] at ho
  have h : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 := by
    interval_cases p <;> simp_all
    all_goals exact (by decide : ¬ Nat.Prime _) hp
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨561, by decide, psp_561, by decide⟩
  · exact ⟨645, by decide, psp_645, by decide⟩
  · exact ⟨1729, by decide, psp_1729, by decide⟩
  · exact ⟨341, by decide, psp_341, by decide⟩
  · exact ⟨1105, by decide, psp_1105, by decide⟩
  · exact ⟨561, by decide, psp_561, by decide⟩
  · exact ⟨1387, by decide, psp_1387, by decide⟩
  · exact ⟨2047, by decide, psp_2047, by decide⟩

/-- Beyond 2047 none of the primes up to 23 can occur in a primitive-factor pseudoprime. -/
theorem no_small_prime {n : ℕ} (hn : Psp n) (hf : Fresh n) (hl : 2047 < n) :
    ∀ p ∈ n.primeFactors, 23 < p := by
  intro p hp
  by_contra! hs
  have hd := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨m, hm, hpsp, hpm⟩ := small_prime_witness (Nat.prime_of_mem_primeFactors hp) (factor_odd hn hd) hs
  exact hf p hp m (lt_of_le_of_lt hm hl) hpsp hpm

private theorem omega_ge_two {n : ℕ} (hn : Psp n) : 2 ≤ cardFactors n := by
  have hpos := cardFactors_pos_iff_one_lt.2 hn.1
  have hneq : cardFactors n ≠ 1 := fun h => hn.2.1 (cardFactors_eq_one_iff_prime.1 h)
  omega

/-- A smaller partner in one of the order progressions for every squarefree three-factor candidate. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → Squarefree n → cardFactors n = 3 →
  (2047 < n → ∀ p ∈ n.primeFactors, 23 < p) →
  (∀ p ∈ n.primeFactors, orderOf (2 : ZMod p) ∣ n - 1) →
  ∃ p ∈ n.primeFactors, ∃ k : ℕ, 0 < k ∧
    let m := p * (1 + k * orderOf (2 : ZMod p))
    m < n ∧ 2 ^ (m - 1) ≡ 1 [MOD m]

/-- A smaller partner in one of the order progressions for every squarefree candidate with at least four factors. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → Squarefree n → 4 ≤ cardFactors n →
  (2047 < n → ∀ p ∈ n.primeFactors, 23 < p) →
  (∀ p ∈ n.primeFactors, orderOf (2 : ZMod p) ∣ n - 1) →
  ∃ p ∈ n.primeFactors, ∃ k : ℕ, 0 < k ∧
    let m := p * (1 + k * orderOf (2 : ZMod p))
    m < n ∧ 2 ^ (m - 1) ≡ 1 [MOD m]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a084653.main := by
  intro h₁ h₂ n hn hf
  by_cases hsf : Squarefree n
  · have hloc := (squarefree_congruence hsf hn.1).1 ((psp_iff_congr _).1 hn).2.2
    have hlow := omega_ge_two hn
    by_contra he
    have hw : ∃ p ∈ n.primeFactors, ∃ k : ℕ, 0 < k ∧ witness p k < n ∧
        2 ^ (witness p k - 1) ≡ 1 [MOD witness p k] := by
      by_cases h : cardFactors n = 3
      · exact h₁ n hn.1 hsf h (no_small_prime hn hf) hloc
      · exact h₂ n hn.1 hsf (by omega) (no_small_prime hn hf) hloc
    obtain ⟨p, hp, k, hk, hlt, hm⟩ := hw
    exact (fresh_iff hn).1 hf p hp k hk hlt hm
  · obtain ⟨p, hp, rfl⟩ := primitive_repeated hn hf hsf
    exact cardFactors_apply_prime_pow hp

/-- Both squarefree progression requirements are necessary as well as sufficient. -/
theorem residual_iff : (type_of% @OMA.S_oeis_a084653.main) ↔ H1 ∧ H2 := by
  constructor
  · intro h
    have aux : ∀ n, 1 < n → Squarefree n → 3 ≤ cardFactors n →
        (∀ p ∈ n.primeFactors, ord₂ p ∣ n - 1) →
        ∃ p ∈ n.primeFactors, ∃ k : ℕ, 0 < k ∧ witness p k < n ∧
          2 ^ (witness p k - 1) ≡ 1 [MOD witness p k] := by
      intro n hn hsf hc hloc
      have hnpr : ¬ n.Prime := fun hp => by
        have := cardFactors_eq_one_iff_prime.2 hp
        omega
      have hpsp := (psp_iff_congr _).2 ⟨hn, hnpr, (squarefree_congruence hsf hn).2 hloc⟩
      have hf : ¬ Fresh n := fun hf => by have := h n hpsp hf; omega
      have hneg := mt (fresh_iff hpsp).2 hf
      push Not at hneg
      exact hneg
    constructor
    · intro n hn hs hcount _ hloc
      exact aux n hn hs (by omega) hloc
    · intro n hn hs hcount _ hloc
      exact aux n hn hs (by omega) hloc
  · rintro ⟨h₁, h₂⟩
    exact main h₁ h₂

end OMA.R_oeis_a084653_R1
