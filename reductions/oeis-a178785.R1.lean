import OMAStatements.S_oeis_a178785

namespace OMA.R_oeis_a178785_R1

open OMA.S_oeis_a178785 ArithmeticFunction
open scoped BigOperators

private theorem digit_le_of_lt_base {a b : ℕ} (hab : a ≤ b) (hb : b < 12) (i : ℕ) :
    (Nat.digits 12 a).getD i 0 ≤ (Nat.digits 12 b).getD i 0 := by
  rw [Nat.getD_digits a i (by decide), Nat.getD_digits b i (by decide)]
  cases i with
  | zero => simpa [Nat.mod_eq_of_lt (hab.trans_lt hb), Nat.mod_eq_of_lt hb] using hab
  | succ i =>
    have hp : 12 ≤ 12 ^ (i + 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 12) (show 1 ≤ i + 1 by omega)
    rw [Nat.div_eq_of_lt (hab.trans_lt (hb.trans_le hp)), Nat.div_eq_of_lt (hb.trans_le hp)]

private theorem factorization_two_pow_mul {L p : ℕ} (hL : L ≠ 0) :
    (2 ^ 12 * L).factorization p = (if p = 2 then 12 else 0) + L.factorization p := by
  rw [Nat.factorization_mul (by decide) hL, Finsupp.add_apply, Nat.prime_two.factorization_pow]
  simp [Finsupp.single_apply, eq_comm]

private theorem kDiv_iff_factorization_two {L d : ℕ} (hL : L ≠ 0) (ho : ¬ 2 ∣ L)
    (hbound : ∀ p, L.factorization p ≤ 11) (hd : d ∣ 2 ^ 12 * L) :
    kDiv 11 d (2 ^ 12 * L) ↔ d.factorization 2 = 0 ∨ d.factorization 2 = 12 := by
  have hm : (2 : ℕ) ^ 12 * L ≠ 0 := mul_ne_zero (by decide) hL
  have hd0 : d ≠ 0 := by rintro rfl; exact hL (by simpa using hd)
  have hle := (Nat.factorization_le_iff_dvd hd0 hm).mpr hd
  have htwo : (2 ^ 12 * L).factorization 2 = 12 := by
    rw [factorization_two_pow_mul hL]
    simp [Nat.factorization_eq_zero_of_not_dvd ho]
  constructor
  · intro h
    have h0 := h 2 Nat.prime_two 0
    change (Nat.digits 12 (d.factorization 2)).getD 0 0 ≤
      (Nat.digits 12 ((2 ^ 12 * L).factorization 2)).getD 0 0 at h0
    rw [htwo, Nat.getD_digits _ _ (by decide), Nat.getD_digits _ _ (by decide)] at h0
    norm_num at h0
    have hle₂ := hle 2
    rw [htwo] at hle₂
    omega
  · intro h p hp i
    change (Nat.digits 12 (d.factorization p)).getD i 0 ≤
      (Nat.digits 12 ((2 ^ 12 * L).factorization p)).getD i 0
    by_cases hpt : p = 2
    · subst p
      rw [htwo]
      rcases h with h | h <;> simp [h, Nat.digits_zero]
    · have hpL : (2 ^ 12 * L).factorization p = L.factorization p := by
        rw [factorization_two_pow_mul hL, if_neg hpt, zero_add]
      rw [hpL]
      apply digit_le_of_lt_base _ (by have := hbound p; omega)
      simpa only [hpL] using hle p

open Classical in
private theorem divisor_families {L : ℕ} (hL : L ≠ 0) (ho : ¬ 2 ∣ L)
    (hbound : ∀ p, L.factorization p ≤ 11) :
    ∑ d ∈ (2 ^ 12 * L).divisors with kDiv 11 d (2 ^ 12 * L), d = 4097 * sigma 1 L := by
  classical
  let scale : ℕ ↪ ℕ := ⟨fun d => 2 ^ 12 * d, by intro a b hab; change 4096 * a = 4096 * b at hab; omega⟩
  have hm : (2 : ℕ) ^ 12 * L ≠ 0 := mul_ne_zero (by decide) hL
  have hfamilies : ((2 ^ 12 * L).divisors.filter fun d => kDiv 11 d (2 ^ 12 * L)) =
      L.divisors ∪ L.divisors.map scale := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_union, Finset.mem_map]
    constructor
    · rintro ⟨⟨hd, -⟩, hk⟩
      have hd0 : d ≠ 0 := by rintro rfl; exact hL (by simpa using hd)
      rcases (kDiv_iff_factorization_two hL ho hbound hd).mp hk with h | h
      · left
        have hnot : ¬ 2 ∣ d := by
          intro hp
          have hpos := Nat.prime_two.factorization_pos_of_dvd hd0 hp
          omega
        refine ⟨?_, hL⟩
        exact ((Nat.prime_two.coprime_iff_not_dvd.mpr hnot).symm.pow_right 12).dvd_of_dvd_mul_left hd
      · right
        obtain ⟨t, ht⟩ := (Nat.prime_two.pow_dvd_iff_le_factorization hd0).mpr h.ge
        refine ⟨t, ⟨?_, hL⟩, ht.symm⟩
        rw [ht] at hd
        exact Nat.dvd_of_mul_dvd_mul_left (by decide) hd
    · rintro (⟨hd, -⟩ | ⟨t, ⟨ht, -⟩, rfl⟩)
      · have hdm : d ∣ 2 ^ 12 * L := hd.trans (dvd_mul_left L _)
        exact ⟨⟨hdm, hm⟩, (kDiv_iff_factorization_two hL ho hbound hdm).mpr
          (Or.inl (Nat.factorization_eq_zero_of_not_dvd fun h => ho (h.trans hd)))⟩
      · change (2 ^ 12 * t ∣ 2 ^ 12 * L ∧ _) ∧ kDiv 11 (2 ^ 12 * t) (2 ^ 12 * L)
        have hdm := Nat.mul_dvd_mul (dvd_refl (2 ^ 12 : ℕ)) ht
        have ht0 : t ≠ 0 := by rintro rfl; exact hL (by simpa using ht)
        refine ⟨⟨hdm, hm⟩, (kDiv_iff_factorization_two hL ho hbound hdm).mpr (Or.inr ?_)⟩
        rw [factorization_two_pow_mul ht0]
        simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ t from fun h => ho (h.trans ht))]
  have hdisjoint : Disjoint L.divisors (L.divisors.map scale) := by
    refine Finset.disjoint_left.mpr ?_
    intro d hd hs
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.mp hs
    have htwo : 2 ∣ scale t := by
      change 2 ∣ 2 ^ 12 * t
      exact dvd_mul_of_dvd_left (by decide) _
    exact ho (htwo.trans (Nat.mem_divisors.mp hd).1)
  rw [hfamilies, Finset.sum_union hdisjoint, Finset.sum_map]
  change (∑ d ∈ L.divisors, d) + (∑ d ∈ L.divisors, 2 ^ 12 * d) = 4097 * sigma 1 L
  rw [← Finset.mul_sum, ← sigma_one_apply]
  omega

-- The ordinary divisor-sum equation is recorded in the OEIS entry and in the desk's
-- work on the odd part. The digitwise divisor classification gives a kernel-checked bridge.
private theorem sigma_equation {L : ℕ} (ho : Odd L) (hbound : ∀ p, L.factorization p ≤ 11)
    (hk : kPerfect 11 (2 ^ 12 * L)) : 4097 * sigma 1 L = 8192 * L := by
  classical
  have hL : L ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  have hnot : ¬ 2 ∣ L := by have := Nat.odd_iff.mp ho; omega
  let m := 2 ^ 12 * L
  let all := m.divisors.filter fun d => kDiv 11 d m
  have hm : m ≠ 0 := hk.1.ne'
  have hmem : m ∈ all := Finset.mem_filter.mpr ⟨Nat.mem_divisors_self _ hm, fun _ _ _ => le_rfl⟩
  have herase : all.erase m = m.divisors.filter fun d => d < m ∧ kDiv 11 d m := by
    ext d
    simp only [all, Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨hne, hd, hkd⟩
      exact ⟨hd, lt_of_le_of_ne (Nat.le_of_dvd hk.1 (Nat.mem_divisors.mp hd).1) hne, hkd⟩
    · rintro ⟨hd, hlt, hkd⟩
      exact ⟨hlt.ne, hd, hkd⟩
  have hsum := Finset.sum_erase_add all id hmem
  rw [herase] at hsum
  change (∑ d ∈ m.divisors with (d < m ∧ kDiv 11 d m), d) + m = ∑ d ∈ all, d at hsum
  have hproper : (∑ d ∈ m.divisors with (d < m ∧ kDiv 11 d m), d) = m := hk.2
  rw [hproper] at hsum
  have hall : (∑ d ∈ all, d) = 4097 * sigma 1 L := divisor_families hL hnot hbound
  change 4096 * L + 4096 * L = _ at hsum
  omega

/-- When both forced primes have exponent one, the residual odd part contains 3² and 11². -/
def H1 : Prop := ∀ t : ℕ, Odd t → (4097 : ℕ).Coprime t → 1089 ∣ t →
    (∀ p, t.factorization p ≤ 11) → 1089 * sigma 1 t ≠ 2048 * t

/-- If either forced prime repeats, it remains in the quotient by 17 * 241. -/
def H2 : Prop := ∀ t : ℕ, Odd t → (17 ∣ t ∨ 241 ∣ t) →
    (∀ p, (4097 * t).factorization p ≤ 11) → sigma 1 (4097 * t) ≠ 8192 * t

private theorem prime_241 : Nat.Prime 241 := by norm_num

private theorem sigma_seed : sigma 1 4097 = 4356 := by
  change sigma 1 (17 * 241) = 4356
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 17 241)]
  have h17 : sigma 1 17 = 18 := by
    simpa [Finset.sum_range_succ] using
      (sigma_one_apply_prime_pow (i := 1) (by decide : Nat.Prime 17))
  have h241 : sigma 1 241 = 242 := by
    simpa [Finset.sum_range_succ] using
      (sigma_one_apply_prime_pow (i := 1) prime_241)
  norm_num [h17, h241]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a178785.main := by
  intro h1 h2
  rintro ⟨L, ho, hbound, hk⟩
  have heq := sigma_equation ho hbound hk
  have hd : 4097 ∣ L := (by decide : Nat.Coprime 4097 8192).dvd_of_dvd_mul_left
    ⟨sigma 1 L, heq.symm⟩
  obtain ⟨t, rfl⟩ := hd
  have htOdd : Odd t := (Nat.odd_mul.mp ho).2
  have htSum : sigma 1 (4097 * t) = 8192 * t := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4097)
    exact heq.trans (by ring)
  by_cases hc : Nat.Coprime 4097 t
  · have ht : t ≠ 0 := by have := Nat.odd_iff.mp htOdd; omega
    have hm : 4097 * t ≠ 0 := mul_ne_zero (by decide) ht
    have hle := (Nat.factorization_le_iff_dvd ht hm).mpr (dvd_mul_left t 4097)
    have htBound : ∀ p, t.factorization p ≤ 11 := fun p => (hle p).trans (hbound p)
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, sigma_seed] at htSum
    have hsmall : 1089 * sigma 1 t = 2048 * t := by omega
    have hforced : 1089 ∣ t := (by decide : Nat.Coprime 1089 2048).dvd_of_dvd_mul_left
      ⟨sigma 1 t, hsmall.symm⟩
    exact h1 t htOdd hc hforced htBound hsmall
  · have hrep : 17 ∣ t ∨ 241 ∣ t := by
      by_contra! h
      apply hc
      change (17 * 241 : ℕ).Coprime t
      exact Nat.coprime_mul_iff_left.mpr
        ⟨(by decide : Nat.Prime 17).coprime_iff_not_dvd.mpr h.1,
         prime_241.coprime_iff_not_dvd.mpr h.2⟩
    exact h2 t htOdd hrep hbound htSum

end OMA.R_oeis_a178785_R1
