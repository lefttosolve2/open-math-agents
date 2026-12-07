import OMAReductions.R_oeis_a151819_R1_H2_R1
import Mathlib.NumberTheory.Bertrand

-- uses note #1175541
-- uses note #1458983
open Nat Finset

namespace OMA.PrimeInterval

-- The one possible prime above n is n + 1. Its factor can be grouped with
-- the small primes: the interval [2, sqrt (2*n)] has one spare slot.
private theorem centralBound (n : ℕ) (hn : 512 ≤ n)
    (h : ∀ q : ℕ, q.Prime → n + 1 < q → 2 * n < q) :
    n.centralBinom ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
  let S := (Finset.range (2 * n + 1)).filter Nat.Prime
  let f (q : ℕ) := q ^ n.centralBinom.factorization q
  have hp : (∏ q ∈ S, f q) = n.centralBinom := by
    change (∏ q ∈ (Finset.range (2 * n + 1)).filter Nat.Prime, f q) = _
    rw [Finset.prod_filter_of_ne]
    · exact n.prod_pow_factorization_centralBinom
    · intro q _ hq
      by_contra hnp
      exact hq (by simp [f, Nat.factorization_eq_zero_of_not_prime _ hnp])
  let small (q : ℕ) : Prop := q ≤ Nat.sqrt (2 * n) ∨ q = n + 1
  have (q : ℕ) : Decidable (small q) := inferInstanceAs (Decidable (_ ∨ _))
  rw [← hp, ← Finset.prod_filter_mul_prod_filter_not S small]
  apply Nat.mul_le_mul
  · have hc : (S.filter small).card ≤ Nat.sqrt (2 * n) := by
      calc
        _ ≤ (insert (n + 1) (Finset.Icc 2 (Nat.sqrt (2 * n)))).card := by
          apply Finset.card_le_card
          intro q hq
          obtain ⟨hS, hs⟩ := Finset.mem_filter.mp hq
          obtain hs | rfl := hs
          · exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hS).2.two_le, hs⟩)
          · exact Finset.mem_insert_self _ _
        _ ≤ (Finset.Icc 2 (Nat.sqrt (2 * n))).card + 1 := Finset.card_insert_le _ _
        _ = Nat.sqrt (2 * n) := by
          rw [Nat.card_Icc]
          have hsqrt : 1 ≤ Nat.sqrt (2 * n) := Nat.le_sqrt.mpr (by omega)
          omega
    calc
      _ ≤ ∏ _q ∈ S.filter small, 2 * n := by
        apply Finset.prod_le_prod'
        intro q _
        exact Nat.pow_factorization_choose_le (by omega : 0 < 2 * n)
      _ ≤ _ := by
        rw [Finset.prod_const]
        exact Nat.pow_le_pow_right (by omega) hc
  · have hfactor (q : ℕ) (hq : q ∈ S.filter (fun q => ¬ small q)) : f q ≤ q := by
      have hlarge : Nat.sqrt (2 * n) < q := by
        have hs := (Finset.mem_filter.mp hq).2
        exact Nat.lt_of_not_ge (fun hq' => hs (Or.inl hq'))
      exact (pow_right_mono₀ (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.one_lt.le
        (Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp hlarge))).trans (pow_one q).le
    let T := (S.filter (fun q => ¬ small q)).filter (fun q => f q ≠ 1)
    have heq : ∏ q ∈ T, f q = ∏ q ∈ S.filter (fun q => ¬ small q), f q :=
      Finset.prod_filter_of_ne (fun _ _ hq => hq)
    rw [← heq]
    calc
      _ ≤ ∏ q ∈ T, q := Finset.prod_le_prod' fun q hq => hfactor q (Finset.mem_of_mem_filter q hq)
      _ ≤ primorial (2 * n / 3) := by
        unfold primorial
        apply Finset.prod_le_prod_of_subset_of_one_le'
        · intro q hq
          obtain ⟨hsmallq, hn1⟩ := Finset.mem_filter.mp hq
          obtain ⟨hqS, hns⟩ := Finset.mem_filter.mp hsmallq
          obtain ⟨hbound, hprime⟩ := Finset.mem_filter.mp hqS
          have hqn : q ≤ n := by
            have hqne : q ≠ n + 1 := fun e => hns (Or.inr e)
            have hql := Finset.mem_range.mp hbound
            by_contra! hgt
            have := h q hprime (by omega)
            omega
          have hupper : q ≤ 2 * n / 3 := by
            by_contra! hgt
            have hz := Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul
              (by omega : 2 < n) hqn (by simpa only [Nat.mul_comm q 3] using (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mp hgt)
            exact hn1 (by simp [f, hz])
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime⟩
        · intro q hq _
          exact (Finset.mem_filter.mp hq).2.one_lt.le
      _ ≤ _ := primorial_le_four_pow _

private theorem smallInterval (n : ℕ) (hn : 4 ≤ n) (hlt : n < 512) :
    ∃ q : ℕ, q.Prime ∧ n + 1 < q ∧ q ≤ 2 * n := by
  by_cases h7 : n + 1 < 7
  · exact ⟨7, by norm_num, h7, by omega⟩
  by_cases h11 : n + 1 < 11
  · exact ⟨11, by norm_num, h11, by omega⟩
  by_cases h19 : n + 1 < 19
  · exact ⟨19, by norm_num, h19, by omega⟩
  by_cases h31 : n + 1 < 31
  · exact ⟨31, by norm_num, h31, by omega⟩
  by_cases h59 : n + 1 < 59
  · exact ⟨59, by norm_num, h59, by omega⟩
  by_cases h113 : n + 1 < 113
  · exact ⟨113, by norm_num, h113, by omega⟩
  by_cases h223 : n + 1 < 223
  · exact ⟨223, by norm_num, h223, by omega⟩
  by_cases h443 : n + 1 < 443
  · exact ⟨443, by norm_num, h443, by omega⟩
  exact ⟨881, by norm_num, by omega, by omega⟩

theorem existsPrime (n : ℕ) (hn : 4 ≤ n) :
    ∃ q : ℕ, q.Prime ∧ n + 1 < q ∧ q ≤ 2 * n := by
  by_cases hsmall : n < 512
  · exact smallInterval n hn hsmall
  by_contra! h
  have hn' : 512 ≤ n := by omega
  have hlower := Nat.four_pow_lt_mul_centralBinom n (by omega)
  have hupper := centralBound n hn' h
  have hm := Nat.mul_le_mul_left n hupper
  rw [← mul_assoc] at hm
  exact (not_lt_of_ge (hm.trans (bertrand_main_inequality hn'))) hlower

end OMA.PrimeInterval

theorem OMA.solution : OMA.R_oeis_a151819_R1_H2_R1.H1 := by
  intro p _hp hp5
  obtain ⟨q, hq, hlo, hhi⟩ := OMA.PrimeInterval.existsPrime (p - 1) (by omega)
  exact ⟨q, hq, by omega, by omega⟩
