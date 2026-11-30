import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H2_R1_H2_R41
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H2.R1.H2.R41.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H2.R1.H2.R41
-- Credit: @brunopjacob

/-! Let `n` be unitary perfect and prime to 3, and write `q = p ^ e` for the prime powers exactly
dividing `n`. The balance equation `∏ (1 + q) = 2 * n` (from the unitary divisor sum formula of the
second root reduction) shows that no factor `1 + q` is divisible by 3, so every `q` is `1` modulo 3. For
`q = 2 ^ a` this makes `a` even.

For the bound `a ≥ 50`: the odd `q` are distinct numbers that are `1` modulo 6 and at least 7, and
there are at most `a + 1` of them (each contributes a factor 2 to `2 * n`). So the product of
`1 + 1 / q` over them is at most `B (a + 1)`, the product of `1 + 1 / t` over
`t = 7, 13, ..., 6 * a + 7`. The balance equation makes this product equal to
`2 ^ (a + 1) / (2 ^ a + 1)`, and `B (a + 1)` is smaller than that for every `a ≤ 49`
(a finite check; it first fails at `a = 50`). -/

namespace UnitaryFrei

/-- Product of `1 + 1 / t` over the first `k` numbers `7, 13, 19, ...`. -/
def B (k : ℕ) : ℚ := ∏ j ∈ Finset.range k, (1 + 1 / (6 * (j : ℚ) + 7))

lemma B_succ (k : ℕ) : B (k + 1) = B k * (1 + 1 / (6 * (k : ℚ) + 7)) :=
  Finset.prod_range_succ _ _

lemma B_pos (k : ℕ) : 0 < B k := Finset.prod_pos (fun j _ => by positivity)

lemma B_mono {k m : ℕ} (h : k ≤ m) : B k ≤ B m := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    rw [B_succ]
    have h0 : (0 : ℚ) ≤ 1 / (6 * (m : ℚ) + 7) := by positivity
    have h1 : (1 : ℚ) ≤ 1 + 1 / (6 * (m : ℚ) + 7) := by linarith
    calc B k ≤ B m := ih
      _ = B m * 1 := (mul_one _).symm
      _ ≤ B m * (1 + 1 / (6 * (m : ℚ) + 7)) := mul_le_mul_of_nonneg_left h1 (B_pos m).le

/-- `k` distinct numbers that are `1` modulo 6 and at least 7 give a product of `1 + 1 / t`
at most `B k`. -/
lemma prod_le_B : ∀ (k : ℕ) (T : Finset ℕ), T.card = k → (∀ t ∈ T, t % 6 = 1 ∧ 7 ≤ t) →
    ∏ t ∈ T, (1 + 1 / (t : ℚ)) ≤ B k := by
  intro k
  induction k with
  | zero =>
    intro T hT _
    rw [Finset.card_eq_zero.mp hT]
    simp [B]
  | succ k ih =>
    intro T hT hmod
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m, hmT, hmax⟩ : ∃ m ∈ T, ∀ t ∈ T, t ≤ m :=
      ⟨T.max' hne, Finset.max'_mem T hne, fun t ht => Finset.le_max' T t ht⟩
    have hmk : 6 * k + 7 ≤ m := by
      by_contra hlt
      have hsub : T ⊆ (Finset.range k).image (fun j => 6 * j + 7) := by
        intro t ht
        have h1 := hmod t ht
        have h2 : t ≤ m := hmax t ht
        rw [Finset.mem_image]
        exact ⟨(t - 7) / 6, Finset.mem_range.mpr (by omega), by omega⟩
      have hc1 := Finset.card_le_card hsub
      have hc2 : ((Finset.range k).image (fun j => 6 * j + 7)).card ≤ k := by
        have := Finset.card_image_le (s := Finset.range k) (f := fun j => 6 * j + 7)
        rwa [Finset.card_range] at this
      omega
    have hcard : (T.erase m).card = k := by
      rw [Finset.card_erase_of_mem hmT, hT]
      rfl
    have hih := ih (T.erase m) hcard (fun t ht => hmod t (Finset.mem_of_mem_erase ht))
    have hm7 : 7 ≤ m := (hmod m hmT).2
    have hm0 : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
    have hk0 : (0 : ℚ) < 6 * (k : ℚ) + 7 := by positivity
    have hle : (6 * (k : ℚ) + 7) ≤ (m : ℚ) := by exact_mod_cast hmk
    have hfac : 1 + 1 / (m : ℚ) ≤ 1 + 1 / (6 * (k : ℚ) + 7) := by
      have := one_div_le_one_div_of_le hk0 hle
      linarith
    have hfm : (0 : ℚ) ≤ 1 + 1 / (m : ℚ) := by positivity
    have hsplit : ∏ t ∈ T, (1 + 1 / (t : ℚ)) =
        (∏ t ∈ T.erase m, (1 + 1 / (t : ℚ))) * (1 + 1 / (m : ℚ)) := by
      rw [mul_comm]
      exact (Finset.mul_prod_erase T (fun t => 1 + 1 / (t : ℚ)) hmT).symm
    rw [hsplit, B_succ]
    exact mul_le_mul hih hfac hfm (B_pos k).le

lemma two_pow_odd (k : ℕ) : 2 ^ (2 * k + 1) % 3 = 2 := by
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

end UnitaryFrei

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H2_R1_H2_R41.H1 := by
  intro n hn h3
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    (by
      obtain ⟨hpos, hs⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
      rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne']
      exact hs)
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn0
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  -- every prime power exactly dividing n is 1 modulo 3
  have hmod3 : ∀ p ∈ n.primeFactors, p ^ n.factorization p % 3 = 1 := by
    intro p hp
    have hdvd : 1 + p ^ n.factorization p ∣ 2 * n := by
      rw [← hprod]
      exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hq3 : ¬ 3 ∣ p ^ n.factorization p :=
      fun h => h3 ((Nat.prime_three.dvd_of_dvd_pow h).trans hpn)
    have h13 : ¬ 3 ∣ 1 + p ^ n.factorization p := by
      intro h
      rcases (Nat.Prime.dvd_mul Nat.prime_three).mp (h.trans hdvd) with h' | h'
      · omega
      · exact h3 h'
    generalize p ^ n.factorization p = q at hq3 h13 ⊢
    omega
  refine ⟨?_, ?_, fun p hp _ => hmod3 p hp⟩
  · -- the exponent of 2 is even
    rw [← ha]
    by_cases h2 : 2 ∈ n.primeFactors
    · have h := hmod3 2 h2
      rcases Nat.even_or_odd (n.factorization 2) with he | ⟨k, hk⟩
      · exact he
      · exfalso
        rw [hk, UnitaryFrei.two_pow_odd] at h
        omega
    · have hz : n.factorization 2 = 0 := by
        by_contra hne
        exact h2 (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hne)
      rw [hz]
      exact ⟨0, rfl⟩
  · -- the exponent of 2 is at least 50
    rw [← ha]
    by_contra hlt
    have hle : n.factorization 2 ≤ 49 := by omega
    have hq : ∀ p ∈ n.primeFactors.erase 2,
        p ^ n.factorization p % 6 = 1 ∧ 7 ≤ p ^ n.factorization p := by
      intro p hp
      have hpP : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpP
      have hp2 : p ≠ 2 := Finset.ne_of_mem_erase hp
      have hodd : p % 2 = 1 := (hpp.eq_two_or_odd).resolve_left hp2
      have h3' := hmod3 p hpP
      have hqodd : p ^ n.factorization p % 2 = 1 := by
        rw [Nat.pow_mod, hodd, one_pow] <;> norm_num
      have he : n.factorization p ≠ 0 :=
        (hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hpP)).ne'
      have hge : p ≤ p ^ n.factorization p := Nat.le_self_pow he p
      have h2le := hpp.two_le
      generalize p ^ n.factorization p = x at h3' hqodd hge ⊢
      omega
    have hinj : ∀ x ∈ n.primeFactors.erase 2, ∀ y ∈ n.primeFactors.erase 2,
        x ^ n.factorization x = y ^ n.factorization y → x = y := by
      intro x hx y hy heq
      have hxP := Finset.mem_of_mem_erase hx
      have hyP := Finset.mem_of_mem_erase hy
      have hxp := Nat.prime_of_mem_primeFactors hxP
      have hyp := Nat.prime_of_mem_primeFactors hyP
      have he : n.factorization x ≠ 0 :=
        (hxp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hxP)).ne'
      have h1 : x ∣ y ^ n.factorization y := by
        rw [← heq]
        exact dvd_pow_self x he
      exact (Nat.prime_dvd_prime_iff_eq hxp hyp).mp (hxp.dvd_of_dvd_pow h1)
    have hcard : (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
      have h1 : ∏ _p ∈ n.primeFactors.erase 2, 2 ∣
          ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
        apply Finset.prod_dvd_prod_of_dvd
        intro p hp
        have h6 := (hq p hp).1
        generalize p ^ n.factorization p = x at h6 ⊢
        omega
      rw [Finset.prod_const] at h1
      have h2' : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ∣ 2 * n := by
        rw [← hprod]
        exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
      have h3' := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two
        (by omega : 2 * n ≠ 0)).mp (h1.trans h2')
      rw [Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two] at h3'
      omega
    have hbound : ∏ p ∈ n.primeFactors.erase 2, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) ≤
        UnitaryFrei.B (n.factorization 2 + 1) := by
      have h1 := UnitaryFrei.prod_le_B _ ((n.primeFactors.erase 2).image
        (fun p => p ^ n.factorization p)) rfl (by
          intro t ht
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
          exact hq p hp)
      rw [Finset.prod_image hinj, Finset.card_image_of_injOn
        (fun x hx y hy h => hinj x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) h)] at h1
      exact h1.trans (UnitaryFrei.B_mono hcard)
    have hqpos : ∀ p ∈ n.primeFactors.erase 2, ((p ^ n.factorization p : ℕ) : ℚ) ≠ 0 := by
      intro p hp
      have := (hq p hp).2
      exact_mod_cast (by omega : p ^ n.factorization p ≠ 0)
    have hratio : ∏ p ∈ n.primeFactors.erase 2, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) =
        ((∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) : ℕ) : ℚ) /
          ((∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p : ℕ) : ℚ) := by
      rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have := hqpos p hp
      rw [Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    have hBpos : ((∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p : ℕ) : ℚ) ≠ 0 := by
      rw [Nat.cast_prod]
      exact Finset.prod_ne_zero_iff.mpr hqpos
    by_cases h2 : 2 ∈ n.primeFactors
    · have hA : (1 + 2 ^ n.factorization 2) *
          ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
          2 ^ (n.factorization 2 + 1) * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by
        have e1 : (1 + 2 ^ n.factorization 2) *
            ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 * n :=
          (Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2).trans hprod
        have e2 : 2 ^ n.factorization 2 *
            ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p = n :=
          (Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2).trans hself
        calc (1 + 2 ^ n.factorization 2) *
              ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 * n := e1
          _ = 2 * (2 ^ n.factorization 2 *
              ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p) := by rw [e2]
          _ = 2 ^ (n.factorization 2 + 1) *
              ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by
            rw [pow_succ]
            ring
      have hAq := congrArg (Nat.cast : ℕ → ℚ) hA
      push_cast at hAq
      have hX : ∏ p ∈ n.primeFactors.erase 2, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) =
          (2 : ℚ) ^ (n.factorization 2 + 1) / (1 + 2 ^ n.factorization 2) := by
        rw [hratio, div_eq_div_iff hBpos (by positivity)]
        push_cast
        linarith
      rw [hX] at hbound
      have ha1 : 1 ≤ n.factorization 2 := by
        have := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 (Nat.dvd_of_mem_primeFactors h2)
        omega
      generalize n.factorization 2 = a at hbound hle ha1
      interval_cases a <;> norm_num [UnitaryFrei.B, Finset.prod_range_succ] at hbound
    · have herase : n.primeFactors.erase 2 = n.primeFactors := Finset.erase_eq_of_notMem h2
      have hz : n.factorization 2 = 0 := by
        by_contra hne
        exact h2 (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hne)
      have hAq : ((∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) : ℕ) : ℚ) =
          2 * ((∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p : ℕ) : ℚ) := by
        rw [herase, hprod, hself]
        push_cast
        ring
      have hX : ∏ p ∈ n.primeFactors.erase 2, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) = 2 := by
        rw [hratio, hAq]
        field_simp
      rw [hX, hz] at hbound
      norm_num [UnitaryFrei.B, Finset.prod_range_succ] at hbound
