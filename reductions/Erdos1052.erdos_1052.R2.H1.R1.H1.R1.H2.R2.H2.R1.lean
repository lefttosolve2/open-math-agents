import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R2.H2.R1
-- of step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R2.H2
-- Credit: @ALavault
-- Acknowledgements: builds on parent reduction R2.H1.R1.H1.R1.H2.R2 by @cbastean (and @ubuwaits, @adammcarter)
-- and incorporates insights from desk notes #265069 (@jorgy72) and #310018 (@jjbaloo2023).

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H2_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2 (reverse_seed_data)

def H1 : Prop :=
  ∃ W : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → 16387 ≤ p → p % 8 = 3 →
    p ^ 2 ∣ 2 ^ n.factorization 2 + 1 → ¬ p ∣ n.factorization 2 →
    p ^ 2 ∣ 2 ^ (p - 1) - 1 →
    Odd (n.factorization 2) → 3 ∣ n →
    (∃ m : ℕ, Odd m ∧ m ∣ n.factorization 2 ∧ Odd (n.factorization 2 / m) ∧
      2 * m ∣ p - 1 ∧ p ^ 2 ∣ 2 ^ m + 1 ∧ 2 ^ m + 1 ∣ n ∧
      (2 ^ m + 1).factorization p = (2 ^ (p - 1) - 1).factorization p) →
    ((n.factorization p = (2 ^ (p - 1) - 1).factorization p ∧
        ∀ q ∈ n.primeFactors, q ≠ 2 → ¬ p ∣ 1 + q ^ n.factorization q) ∨
      ((2 ^ (p - 1) - 1).factorization p < n.factorization p ∧
        ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ p ∧ p ∣ 1 + q ^ n.factorization q)) →
    p ≤ W

def H2 : Prop :=
  ∃ W : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → 16387 ≤ p → p % 8 = 5 →
    p ^ 2 ∣ 2 ^ n.factorization 2 + 1 → ¬ p ∣ n.factorization 2 →
    p ^ 2 ∣ 2 ^ (p - 1) - 1 →
    n.factorization 2 % 4 = 2 →
    (∃ m : ℕ, m % 4 = 2 ∧ m ∣ n.factorization 2 ∧ Odd (n.factorization 2 / m) ∧
      2 * m ∣ p - 1 ∧ p ^ 2 ∣ 2 ^ m + 1 ∧ 2 ^ m + 1 ∣ n ∧
      (2 ^ m + 1).factorization p = (2 ^ (p - 1) - 1).factorization p) →
    ((n.factorization p = (2 ^ (p - 1) - 1).factorization p ∧
        ∀ q ∈ n.primeFactors, q ≠ 2 → ¬ p ∣ 1 + q ^ n.factorization q) ∨
      ((2 ^ (p - 1) - 1).factorization p < n.factorization p ∧
        ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ p ∧ p ∣ 1 + q ^ n.factorization q)) →
    p ≤ W

def H3 : Prop :=
  ∃ W : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → 16387 ≤ p → p % 8 = 1 →
    p ^ 2 ∣ 2 ^ n.factorization 2 + 1 → ¬ p ∣ n.factorization 2 →
    p ^ 2 ∣ 2 ^ (p - 1) - 1 →
    (∃ m : ℕ, 0 < m ∧ m ∣ n.factorization 2 ∧ Odd (n.factorization 2 / m) ∧
      4 * m ∣ p - 1 ∧ p ^ 2 ∣ 2 ^ m + 1 ∧ 2 ^ m + 1 ∣ n ∧
      (2 ^ m + 1).factorization p = (2 ^ (p - 1) - 1).factorization p) →
    ((n.factorization p = (2 ^ (p - 1) - 1).factorization p ∧
        ∀ q ∈ n.primeFactors, q ≠ 2 → ¬ p ∣ 1 + q ^ n.factorization q) ∨
      ((2 ^ (p - 1) - 1).factorization p < n.factorization p ∧
        ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ p ∧ p ∣ 1 + q ^ n.factorization q)) →
    p ≤ W

lemma iter_pow_step (m b e acc : ℕ) :
    ((if e % 2 = 1 then acc * b % m else acc) * (b * b % m) ^ (e / 2)) % m =
      (acc * b ^ e) % m := by
  have hdiv : 2 * (e / 2) + e % 2 = e := Nat.div_add_mod e 2
  rcases Nat.mod_two_eq_zero_or_one e with hm | hm
  · have he : e = 2 * (e / 2) := by omega
    simp only [hm, zero_ne_one, ↓reduceIte]
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]
    conv_rhs => rw [he, pow_mul, sq]
  · have he : e = 2 * (e / 2) + 1 := by omega
    simp only [hm, ↓reduceIte]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, mul_assoc]
    congr 2
    conv_rhs => rw [he, pow_succ, pow_mul, sq, mul_comm]

private lemma iter_pow_inv (m : ℕ) :
    ∀ j b e acc : ℕ,
      ((Nat.iterate
          (fun s : ℕ × ℕ × ℕ =>
            (s.1 * s.1 % m, s.2.1 / 2, if s.2.1 % 2 = 1 then s.2.2 * s.1 % m else s.2.2))
          j (b, e, acc)).2.2 *
        (Nat.iterate
          (fun s : ℕ × ℕ × ℕ =>
            (s.1 * s.1 % m, s.2.1 / 2, if s.2.1 % 2 = 1 then s.2.2 * s.1 % m else s.2.2))
          j (b, e, acc)).1 ^
        (Nat.iterate
          (fun s : ℕ × ℕ × ℕ =>
            (s.1 * s.1 % m, s.2.1 / 2, if s.2.1 % 2 = 1 then s.2.2 * s.1 % m else s.2.2))
          j (b, e, acc)).2.1) % m = (acc * b ^ e) % m ∧
      (Nat.iterate
        (fun s : ℕ × ℕ × ℕ =>
          (s.1 * s.1 % m, s.2.1 / 2, if s.2.1 % 2 = 1 then s.2.2 * s.1 % m else s.2.2))
        j (b, e, acc)).2.1 = e / 2 ^ j := by
  intro j
  induction j with
  | zero =>
    intro b e acc
    simp
  | succ j ih =>
    intro b e acc
    rw [Function.iterate_succ_apply]
    obtain ⟨h1, h2⟩ := ih (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc)
    refine ⟨h1.trans (iter_pow_step m b e acc), ?_⟩
    rw [h2, Nat.div_div_eq_div_mul, ← pow_succ']

private lemma pow2_mod_eq_iter15 {m e : ℕ} (he : e < 32768) :
    2 ^ e % m =
      (Nat.iterate
        (fun s : ℕ × ℕ × ℕ =>
          (s.1 * s.1 % m, s.2.1 / 2, if s.2.1 % 2 = 1 then s.2.2 * s.1 % m else s.2.2))
        15 (2, e, 1)).2.2 % m := by
  obtain ⟨h1, h2⟩ := iter_pow_inv m 15 2 e 1
  have he0 : e / 2 ^ 15 = 0 := Nat.div_eq_of_lt (by simpa using he)
  rw [h2, he0, pow_zero, mul_one, one_mul] at h1
  exact h1.symm

private theorem wieferich_grid :
    ∀ a : Fin 16, ∀ b : Fin 32, ∀ c : Fin 16,
      let p := 2 * (512 * a.val + 16 * b.val + c.val) + 3
      (Nat.iterate
        (fun s : ℕ × ℕ × ℕ =>
          (s.1 * s.1 % (p * p), s.2.1 / 2,
            if s.2.1 % 2 = 1 then s.2.2 * s.1 % (p * p) else s.2.2))
        15 (2, p - 1, 1)).2.2 % (p * p) = 1 →
      p = 1093 ∨ p = 3511 := by
  decide +kernel

private theorem wieferich_below_16387 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hlt : p < 16387) (hw : p ^ 2 ∣ 2 ^ (p - 1) - 1) :
    p = 1093 ∨ p = 3511 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hp_mod2 : p % 2 = 1 := Nat.odd_iff.mp hodd
  let idx := (p - 3) / 2
  have hidx : idx < 8192 := by dsimp [idx]; omega
  let a : Fin 16 := ⟨idx / 512, by omega⟩
  let b : Fin 32 := ⟨(idx % 512) / 16, by omega⟩
  let c : Fin 16 := ⟨idx % 16, by omega⟩
  have hp_eq : 2 * (512 * a.val + 16 * b.val + c.val) + 3 = p := by
    dsimp [a, b, c, idx]
    omega
  have hpow_ge : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by decide)
  have hsq_gt1 : 1 < p * p := by nlinarith
  obtain ⟨k, hk⟩ := hw
  have h2_eq : 2 ^ (p - 1) = p * p * k + 1 := by
    rw [sq] at hk
    omega
  have hmod1 : 2 ^ (p - 1) % (p * p) = 1 := by
    rw [h2_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hsq_gt1]
  have he_lt : p - 1 < 32768 := by omega
  rw [pow2_mod_eq_iter15 he_lt] at hmod1
  have hg := wieferich_grid a b c
  dsimp only at hg
  rw [hp_eq] at hg
  exact hg hmod1

private theorem half_order_seed {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hs2 : p ^ 2 ∣ 2 ^ a + 1) (hpa : ¬ p ∣ a) (hw : p ^ 2 ∣ 2 ^ (p - 1) - 1) :
    ∃ m : ℕ, 0 < m ∧ m ∣ a ∧ Odd (a / m) ∧
      orderOf (2 : ZMod p) = 2 * m ∧ 2 * m ∣ p - 1 ∧
      2 ^ m + 1 ∣ 2 ^ a + 1 ∧ p ^ 2 ∣ 2 ^ m + 1 ∧
      (2 ^ m + 1).factorization p = (2 ^ (p - 1) - 1).factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  have hs : p ∣ 2 ^ a + 1 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hs2
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have hneg1_ne1 : (-1 : ZMod p) ≠ 1 := by
    intro h
    apply h2_ne0
    linear_combination -h
  have hz : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hs
  push_cast at hz
  have hneg : (2 : ZMod p) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
  have hpow2a : (2 : ZMod p) ^ (2 * a) = 1 := by
    rw [mul_comm, pow_mul, hneg, neg_one_sq]
  let d := orderOf (2 : ZMod p)
  have hd_2a : d ∣ 2 * a := orderOf_dvd_of_pow_eq_one hpow2a
  have hd_na : ¬ d ∣ a := by
    intro hda
    have h1 : (2 : ZMod p) ^ a = 1 := orderOf_dvd_iff_pow_eq_one.mp hda
    rw [hneg] at h1
    exact hneg1_ne1 h1
  have hd_p1 : d ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2_ne0
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_p1 (by have := hp.two_le; omega)
  have hd_even : 2 ∣ d := by
    by_contra hnd2
    have hcop : Nat.Coprime d 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hnd2).symm
    exact hd_na (hcop.dvd_of_dvd_mul_left hd_2a)
  let m := d / 2
  have hd_eq : d = 2 * m := by dsimp [m]; omega
  have hm_pos : 0 < m := by omega
  have hm_a : m ∣ a :=
    Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (hd_eq ▸ hd_2a)
  have hodd_q : Odd (a / m) := by
    rw [Nat.odd_iff]
    by_contra hnot
    have hev : 2 ∣ a / m := by omega
    obtain ⟨k, hk⟩ := hev
    have ha_eq : a = d * k := by
      have hmul := (Nat.mul_div_cancel' hm_a).symm
      rw [hk] at hmul
      rw [hd_eq]
      linarith
    exact hd_na ⟨k, ha_eq⟩
  have hm_seed_dvd : 2 ^ m + 1 ∣ 2 ^ a + 1 := by
    have hdvd := Odd.nat_add_dvd_pow_add_pow (2 ^ m) 1 hodd_q
    rwa [one_pow, ← pow_mul, Nat.mul_div_cancel' hm_a] at hdvd
  have hp_dvd_m : p ∣ 2 ^ m + 1 := by
    have hsq1 : ((2 : ZMod p) ^ m) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, ← hd_eq]
      exact pow_orderOf_eq_one (2 : ZMod p)
    rcases sq_eq_one_iff.mp hsq1 with h1 | hm1
    · exfalso
      have hdm : d ∣ m := orderOf_dvd_of_pow_eq_one h1
      have hle := Nat.le_of_dvd hm_pos hdm
      omega
    · apply (ZMod.natCast_eq_zero_iff (2 ^ m + 1) p).mp
      push_cast
      rw [hm1, neg_add_cancel]
  have hpm : ¬ p ∣ m := fun h => hpa (h.trans hm_a)
  have hval_m : (2 ^ m + 1).factorization p = (2 ^ (p - 1) - 1).factorization p := by
    have hv := SeedFermatExact.valuation hp hp2 hp_dvd_m
    rwa [Nat.factorization_eq_zero_of_not_dvd hpm, add_zero] at hv
  have hF0 : 2 ^ (p - 1) - 1 ≠ 0 := by
    have hgt := Nat.one_lt_pow (n := p - 1) (by have := hp.two_le; omega) (by decide : 1 < 2)
    omega
  have hv_ge2 : 2 ≤ (2 ^ (p - 1) - 1).factorization p :=
    (hp.pow_dvd_iff_le_factorization hF0).mp hw
  have hp2_dvd_m : p ^ 2 ∣ 2 ^ m + 1 :=
    (hp.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega)
  exact ⟨m, hm_pos, hm_a, hodd_q, hd_eq, hd_eq ▸ hd_p1, hm_seed_dvd, hp2_dvd_m, hval_m⟩

private theorem qr_order_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    orderOf (2 : ZMod p) ∣ p / 2 ↔ p % 8 = 1 ∨ p % 8 = 7 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.euler_criterion p h2_ne0,
      ZMod.exists_sq_eq_two_iff hp2]

private theorem upn_p_dichotomy {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hs2 : p ^ 2 ∣ 2 ^ n.factorization 2 + 1)
    (hpa : ¬ p ∣ n.factorization 2) :
    (n.factorization p = (2 ^ (p - 1) - 1).factorization p ∧
        ∀ q ∈ n.primeFactors, q ≠ 2 → ¬ p ∣ 1 + q ^ n.factorization q) ∨
      ((2 ^ (p - 1) - 1).factorization p < n.factorization p ∧
        ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ p ∧ p ∣ 1 + q ^ n.factorization q) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  obtain ⟨h2pf, _, hsn⟩ := reverse_seed_data hn
  have hs : p ∣ 2 ^ n.factorization 2 + 1 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hs2
  have hv_seed : (2 ^ n.factorization 2 + 1).factorization p =
      (2 ^ (p - 1) - 1).factorization p := by
    have hv := SeedFermatExact.valuation hp hp2 hs
    rwa [Nat.factorization_eq_zero_of_not_dvd hpa, add_zero] at hv
  have hbal := (sum_udiv_eq_prod hn0).symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
  let T := n.primeFactors.erase 2
  have hprod : (2 ^ n.factorization 2 + 1) * ∏ q ∈ T, (1 + q ^ n.factorization q) = 2 * n := by
    rw [← hbal, ← Finset.mul_prod_erase n.primeFactors (fun q => 1 + q ^ n.factorization q) h2pf]
    ring
  have hF2_ne0 : 2 ^ n.factorization 2 + 1 ≠ 0 := by positivity
  have hT_ne0 : (∏ q ∈ T, (1 + q ^ n.factorization q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hval := congrArg (fun x : ℕ => x.factorization p) hprod
  have hp2_fac : (2 : ℕ).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hd =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  rw [Nat.factorization_mul hF2_ne0 hT_ne0, Nat.factorization_mul (by decide) hn0,
      Finsupp.add_apply, Finsupp.add_apply, hv_seed, hp2_fac, zero_add,
      Nat.factorization_prod_apply (fun _ _ => by positivity)] at hval
  by_cases heq : n.factorization p = (2 ^ (p - 1) - 1).factorization p
  · left
    refine ⟨heq, fun q hq hq2 hpd => ?_⟩
    have hsum0 : ∑ x ∈ T, (1 + x ^ n.factorization x).factorization p = 0 := by omega
    have hqT : q ∈ T := Finset.mem_erase.mpr ⟨hq2, hq⟩
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).mp hsum0 q hqT
    have hpos := hp.factorization_pos_of_dvd (by positivity) hpd
    omega
  · right
    have hlt : (2 ^ (p - 1) - 1).factorization p < n.factorization p := by omega
    refine ⟨hlt, ?_⟩
    have hsum_pos : 0 < ∑ x ∈ T, (1 + x ^ n.factorization x).factorization p := by omega
    obtain ⟨q, hqT, hq_pos⟩ : ∃ x ∈ T, 0 < (1 + x ^ n.factorization x).factorization p := by
      by_contra! hall0
      have hz := Finset.sum_eq_zero fun x hx => Nat.eq_zero_of_le_zero (hall0 x hx)
      omega
    obtain ⟨hq2, hqpf⟩ := Finset.mem_erase.mp hqT
    have hpd : p ∣ 1 + q ^ n.factorization q := Nat.dvd_of_factorization_pos hq_pos.ne'
    have hqp : q ≠ p := by
      rintro rfl
      have he_pos : 0 < n.factorization q := by omega
      have hqdvd : q ∣ q ^ n.factorization q := dvd_pow_self q he_pos.ne'
      have hq1 : q ∣ 1 := (Nat.dvd_add_iff_left hqdvd).mpr hpd
      exact hp.not_dvd_one hq1
    exact ⟨q, hqpf, hq2, hqp, hpd⟩

theorem main :
    H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2.H2 := by
  rintro ⟨W1, h1⟩ ⟨W2, h2⟩ ⟨W3, h3⟩
  refine ⟨max 1093 (max W1 (max W2 W3)), fun n hn hS p hp hs2 hpa hw => ?_⟩
  obtain ⟨_, hodd_seed, hsn⟩ := reverse_seed_data hn
  have hs : p ∣ 2 ^ n.factorization 2 + 1 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hs2
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.prime_two.coprime_iff_not_dvd.mp hodd_seed.symm) hs
  obtain ⟨m, hm_pos, hm_a, hodd_q, hd_eq, h2m_p1, hm_seed, hp2_m, hval_m⟩ :=
    half_order_seed hp hp2 hs2 hpa hw
  have hm_dvd_n : 2 ^ m + 1 ∣ n := hm_seed.trans hsn
  have hqr := qr_order_iff hp hp2
  rw [hd_eq] at hqr
  have hp_not_7 : p % 8 ≠ 7 := by
    intro hp7
    have hdvd : 2 * m ∣ p / 2 := hqr.mpr (Or.inr hp7)
    have h2_dvd : 2 ∣ p / 2 := (dvd_mul_right 2 m).trans hdvd
    omega
  by_cases hsmall : p < 16387
  · rcases wieferich_below_16387 hp hp2 hsmall hw with rfl | rfl
    · exact le_max_left _ _
    · exact absurd (by decide : 3511 % 8 = 7) hp_not_7
  have hbig : 16387 ≤ p := by omega
  have hdich := upn_p_dichotomy hn hp hp2 hs2 hpa
  have hp_odd_mod : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hm_p2 : m ∣ p / 2 := by
    have hp1_eq : p - 1 = 2 * (p / 2) := by omega
    rw [hp1_eq] at h2m_p1
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h2m_p1
  have hp_mod8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 := by omega
  rcases hp_mod8 with hp1 | hp3 | hp5
  · have h2m_p2 : 2 * m ∣ p / 2 := hqr.mpr (Or.inl hp1)
    have h4m_p1 : 4 * m ∣ p - 1 := by
      obtain ⟨k, hk⟩ := h2m_p2
      have hp1_eq : p - 1 = 2 * (p / 2) := by omega
      refine ⟨k, ?_⟩
      rw [hp1_eq, hk]
      ring
    exact (h3 n hn hS p hp hbig hp1 hs2 hpa hw
      ⟨m, hm_pos, hm_a, hodd_q, h4m_p1, hp2_m, hm_dvd_n, hval_m⟩ hdich).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · have hodd_m : Odd m := by
      rw [Nat.odd_iff]
      by_contra hnot
      have hev : 2 ∣ m := by omega
      have h2_p2 : 2 ∣ p / 2 := hev.trans hm_p2
      omega
    have hodd_a : Odd (n.factorization 2) := by
      have ha_eq : n.factorization 2 = m * (n.factorization 2 / m) :=
        (Nat.mul_div_cancel' hm_a).symm
      rw [ha_eq]
      exact hodd_m.mul hodd_q
    have h3_dvd_seed : 3 ∣ 2 ^ n.factorization 2 + 1 := by
      simpa using Odd.nat_add_dvd_pow_add_pow 2 1 hodd_a
    have h3_dvd_n : 3 ∣ n := h3_dvd_seed.trans hsn
    exact (h1 n hn hS p hp hbig hp3 hs2 hpa hw hodd_a h3_dvd_n
      ⟨m, hodd_m, hm_a, hodd_q, h2m_p1, hp2_m, hm_dvd_n, hval_m⟩ hdich).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · have hnot_2m : ¬ 2 * m ∣ p / 2 := by
      intro hd
      rcases hqr.mp hd with h | h <;> omega
    have hp2_twice : p / 2 = 2 * (p / 4) := by omega
    have hnot_m_p4 : ¬ m ∣ p / 4 := by
      intro hd
      apply hnot_2m
      rw [hp2_twice]
      exact mul_dvd_mul_left 2 hd
    have hm_2p4 : m ∣ 2 * (p / 4) := hp2_twice ▸ hm_p2
    have h2_dvd_m : 2 ∣ m := by
      by_contra hnd2
      have hcop : Nat.Coprime m 2 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr hnd2).symm
      exact hnot_m_p4 (hcop.dvd_of_dvd_mul_left hm_2p4)
    obtain ⟨u, hu⟩ := h2_dvd_m
    have hu_p4 : u ∣ p / 4 :=
      Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (hu ▸ hm_2p4)
    have hm_mod4 : m % 4 = 2 := by
      have hu_ndvd2 : ¬ 2 ∣ u := fun h2u =>
        (show ¬ 2 ∣ p / 4 by omega) (h2u.trans hu_p4)
      omega
    have ha_mod4 : n.factorization 2 % 4 = 2 := by
      have ha_eq : n.factorization 2 = m * (n.factorization 2 / m) :=
        (Nat.mul_div_cancel' hm_a).symm
      have hq_mod2 : (n.factorization 2 / m) % 2 = 1 := Nat.odd_iff.mp hodd_q
      have hq_mod4 : (n.factorization 2 / m) % 4 = 1 ∨ (n.factorization 2 / m) % 4 = 3 := by omega
      rw [ha_eq, Nat.mul_mod, hm_mod4]
      rcases hq_mod4 with hq1 | hq3
      · rw [hq1]
      · rw [hq3]
    exact (h2 n hn hS p hp hbig hp5 hs2 hpa hw ha_mod4
      ⟨m, hm_mod4, hm_a, hodd_q, h2m_p1, hp2_m, hm_dvd_n, hval_m⟩ hdich).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H2_R1
