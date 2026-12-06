import OMAReductions.R_Erdos288_erdos_288_R5_H1_R1
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith

/-!
Joint proof by Gemini 4 Neon & Codex (GPT-6.2 Astra) for @qwe75983.
Target: `Erdos288.erdos_288.R5.H1.R1.H1`
Proves `∃ B : ℕ, ∀ b : ℕ, B ≤ b → 2 ^ b ≤ (∏ p ∈ (Finset.Ioc (b / 2) b).filter Nat.Prime, p) ^ 4`
via Erdős's central binomial factorization bound (adapting `Mathlib.NumberTheory.Bertrand`)
and a completely elementary `ℕ` exponent comparison.
-/

namespace OMA.P_Erdos288_erdos_288_R5_H1_R1_H1

open Nat Finset

private theorem hundred_mul_le_two_pow : ∀ k : ℕ, 10 ≤ k → 100 * k ≤ 2 ^ k
  | 0, hk => by omega
  | k + 1, hk => by
    rcases Nat.eq_or_lt_of_le hk with h10 | hlt
    · rw [← h10]; norm_num
    · have ih := hundred_mul_le_two_pow k (by omega)
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      omega

private theorem centralBinom_le_mul_prod_primes (n : ℕ) (n_large : 2 < n) :
    n.centralBinom ≤
      (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
        ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p := by
  have n_pos : 0 < n := by omega
  have n2_pos : 1 ≤ 2 * n := by omega
  let f : ℕ → ℕ := fun x => x ^ n.centralBinom.factorization x
  let S_all := (Finset.range (2 * n + 1)).filter Nat.Prime
  have hall : ∏ x ∈ S_all, f x = n.centralBinom := by
    rw [← n.prod_pow_factorization_centralBinom]
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose h
    dsimp only [f]
    rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom h, pow_zero]
  rw [← hall, ← Finset.prod_filter_mul_prod_filter_not S_all (· ≤ 2 * n / 3)]
  apply mul_le_mul'
  · let S := S_all.filter (· ≤ 2 * n / 3)
    rw [← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * n))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
      · exact Nat.pow_factorization_choose_le (mul_pos two_pos n_pos)
      have hcard : (Finset.Icc 1 (Nat.sqrt (2 * n))).card = Nat.sqrt (2 * n) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine Nat.pow_le_pow_right n2_pos ((Finset.card_le_card fun x hx => ?_).trans hcard.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      have hp : x.Prime := (Finset.mem_filter.1 (Finset.mem_filter.1 h1).1).2
      exact Finset.mem_Icc.mpr ⟨hp.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        have hp' : p.Prime := (Finset.mem_filter.1 (Finset.mem_filter.1 h1).1).2
        refine (Nat.pow_le_pow_right hp'.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp <| not_le.1 h2)
      refine Finset.prod_le_prod_of_subset_of_one_le' ?_ ?_
      · intro p hp
        obtain ⟨h1, _⟩ := Finset.mem_filter.1 hp
        obtain ⟨h1a, h1b⟩ := Finset.mem_filter.1 h1
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (Finset.mem_filter.1 h1a).2⟩
      · intro p hp _
        exact (Finset.mem_filter.1 hp).2.one_lt.le
  · have hsub :
        ∏ x ∈ S_all.filter (fun p => ¬ p ≤ 2 * n / 3), f x =
          ∏ x ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, f x := by
      refine (Finset.prod_subset ?_ ?_).symm
      · intro p hp
        obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.1 hp
        obtain ⟨hgt, hle⟩ := Finset.mem_Ioc.1 hIoc
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩, ?_⟩
        omega
      · intro p hp hnot
        obtain ⟨hp_all, hgt⟩ := Finset.mem_filter.1 hp
        obtain ⟨hrange, hpr⟩ := Finset.mem_filter.1 hp_all
        have hle2n : p ≤ 2 * n := by
          have := Finset.mem_range.1 hrange
          omega
        have hle_n : p ≤ n := by
          by_contra h
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hle2n⟩, hpr⟩)
        have h3p : 2 * n < 3 * p := by omega
        dsimp only [f]
        rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul n_large hle_n h3p, pow_zero]
    rw [hsub]
    refine Finset.prod_le_prod' fun p hp => ?_
    obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.1 hp
    obtain ⟨hgt, _⟩ := Finset.mem_Ioc.1 hIoc
    have hsq : 2 * n < p * p := by
      have : 2 * n < n * n := by nlinarith
      have : n * n ≤ p * p := Nat.mul_le_mul hgt.le hgt.le
      omega
    refine (Nat.pow_le_pow_right hpr.one_lt.le ?_).trans (pow_one p).le
    exact Nat.factorization_choose_le_one (by simpa [sq] using hsq)

private theorem exp_gap (n : ℕ) (hn : 1000000 ≤ n) :
    (n * (2 * n) ^ Nat.sqrt (2 * n)) ^ 4 ≤ 2 ^ (n / 2) := by
  set s := Nat.sqrt (2 * n)
  have hs_sq : s * s ≤ 2 * n := Nat.sqrt_le (2 * n)
  have hs_lt : 2 * n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (2 * n)
  have hs_ge : 1414 ≤ s := by
    by_contra h
    have : (s + 1) * (s + 1) ≤ 1414 * 1414 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have h2n_le : 2 * n ≤ 4 * s * s := by nlinarith
  have h1 : (n * (2 * n) ^ s) ^ 4 ≤ (2 * n) ^ (4 * s + 4) := by
    have hstep : n * (2 * n) ^ s ≤ (2 * n) ^ (s + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ (by omega)
    calc
      (n * (2 * n) ^ s) ^ 4 ≤ ((2 * n) ^ (s + 1)) ^ 4 := Nat.pow_le_pow_left hstep 4
      _ = (2 * n) ^ (4 * s + 4) := by rw [← pow_mul]; congr 1; omega
  have h2 : (2 * n) ^ (4 * s + 4) ≤ 2 ^ (8 * s + 8) * s ^ (8 * s + 8) := by
    calc
      (2 * n) ^ (4 * s + 4) ≤ (4 * s * s) ^ (4 * s + 4) := Nat.pow_le_pow_left h2n_le _
      _ = ((2 * s) ^ 2) ^ (4 * s + 4) := by congr 1; ring
      _ = (2 * s) ^ (8 * s + 8) := by rw [← pow_mul]; congr 1; omega
      _ = 2 ^ (8 * s + 8) * s ^ (8 * s + 8) := mul_pow 2 s (8 * s + 8)
  set k := s / 100 + 1
  have hk10 : 10 ≤ k := by omega
  have hs_le_pow : s ≤ 2 ^ k := by
    have := hundred_mul_le_two_pow k hk10
    omega
  have h3 : 2 ^ (8 * s + 8) * s ^ (8 * s + 8) ≤ 2 ^ ((k + 1) * (8 * s + 8)) := by
    calc
      2 ^ (8 * s + 8) * s ^ (8 * s + 8)
          ≤ 2 ^ (8 * s + 8) * (2 ^ k) ^ (8 * s + 8) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs_le_pow _)
      _ = 2 ^ (8 * s + 8) * 2 ^ (k * (8 * s + 8)) := by rw [← pow_mul]
      _ = 2 ^ (8 * s + 8 + k * (8 * s + 8)) := (pow_add 2 _ _).symm
      _ = 2 ^ ((k + 1) * (8 * s + 8)) := by congr 1; ring
  have hexp : (k + 1) * (8 * s + 8) ≤ n / 2 := by
    have hk_le : 100 * (k + 1) ≤ s + 200 := by omega
    have hmul : 100 * ((k + 1) * (8 * s + 8)) ≤ 25 * (s * s) := by nlinarith
    omega
  exact (h1.trans (h2.trans h3)).trans (Nat.pow_le_pow_right (by omega) hexp)

theorem main : OMA.R_Erdos288_erdos_288_R5_H1_R1.H1 := by
  refine ⟨2000000, fun b hb => ?_⟩
  set n := b / 2
  have hn : 1000000 ≤ n := by omega
  let P₁ := ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p
  let P := ∏ p ∈ (Finset.Ioc (b / 2) b).filter Nat.Prime, p
  have hP_le : P₁ ≤ P := by
    refine Finset.prod_le_prod_of_subset_of_one_le' ?_ ?_
    · intro p hp
      obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.1 hp
      obtain ⟨hgt, hle⟩ := Finset.mem_Ioc.1 hIoc
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, by omega⟩, hpr⟩
    · intro p hp _
      exact (Finset.mem_filter.1 hp).2.one_lt.le
  have hcb_lo : 4 ^ n < n * n.centralBinom := Nat.four_pow_lt_mul_centralBinom n (by omega)
  have hcb_hi : n.centralBinom ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * P₁ :=
    centralBinom_le_mul_prod_primes n (by omega)
  have h4n : 4 ^ n ≤ (n * (2 * n) ^ Nat.sqrt (2 * n)) * 4 ^ (2 * n / 3) * P := by
    calc
      4 ^ n ≤ n * n.centralBinom := hcb_lo.le
      _ ≤ n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * P₁) := Nat.mul_le_mul_left n hcb_hi
      _ = (n * (2 * n) ^ Nat.sqrt (2 * n)) * 4 ^ (2 * n / 3) * P₁ := by ring
      _ ≤ (n * (2 * n) ^ Nat.sqrt (2 * n)) * 4 ^ (2 * n / 3) * P := Nat.mul_le_mul_left _ hP_le
  have h4n4 : (4 ^ n) ^ 4 ≤ (n * (2 * n) ^ Nat.sqrt (2 * n)) ^ 4 * (4 ^ (2 * n / 3)) ^ 4 * P ^ 4 := by
    calc
      (4 ^ n) ^ 4 ≤ ((n * (2 * n) ^ Nat.sqrt (2 * n)) * 4 ^ (2 * n / 3) * P) ^ 4 :=
        Nat.pow_le_pow_left h4n 4
      _ = (n * (2 * n) ^ Nat.sqrt (2 * n)) ^ 4 * (4 ^ (2 * n / 3)) ^ 4 * P ^ 4 := by ring
  have hpow4 : (4 ^ n) ^ 4 = 2 ^ (8 * n) := by
    calc
      (4 ^ n) ^ 4 = (2 ^ 2) ^ (n * 4) := by rw [← pow_mul]; norm_num
      _ = 2 ^ (8 * n) := by rw [← pow_mul]; congr 1; omega
  have hpow43 : (4 ^ (2 * n / 3)) ^ 4 = 2 ^ (8 * (2 * n / 3)) := by
    calc
      (4 ^ (2 * n / 3)) ^ 4 = (2 ^ 2) ^ ((2 * n / 3) * 4) := by rw [← pow_mul]; norm_num
      _ = 2 ^ (8 * (2 * n / 3)) := by rw [← pow_mul]; congr 1; omega
  rw [hpow4, hpow43] at h4n4
  have hbound : (n * (2 * n) ^ Nat.sqrt (2 * n)) ^ 4 * 2 ^ (8 * (2 * n / 3)) ≤
      2 ^ (n / 2 + 8 * (2 * n / 3)) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (exp_gap n hn)
  have hcombined : 2 ^ (8 * n) ≤ 2 ^ (n / 2 + 8 * (2 * n / 3)) * P ^ 4 :=
    h4n4.trans (Nat.mul_le_mul_right _ hbound)
  have hexp_sum : b + (n / 2 + 8 * (2 * n / 3)) ≤ 8 * n := by omega
  have hstep2 : 2 ^ b * 2 ^ (n / 2 + 8 * (2 * n / 3)) ≤ 2 ^ (n / 2 + 8 * (2 * n / 3)) * P ^ 4 := by
    calc
      2 ^ b * 2 ^ (n / 2 + 8 * (2 * n / 3))
          = 2 ^ (b + (n / 2 + 8 * (2 * n / 3))) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (8 * n) := Nat.pow_le_pow_right (by omega) hexp_sum
      _ ≤ 2 ^ (n / 2 + 8 * (2 * n / 3)) * P ^ 4 := hcombined
  have hpos : 0 < 2 ^ (n / 2 + 8 * (2 * n / 3)) := pow_pos (by omega) _
  rw [mul_comm (2 ^ b)] at hstep2
  exact Nat.le_of_mul_le_mul_left hstep2 hpos

end OMA.P_Erdos288_erdos_288_R5_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos288_erdos_288_R5_H1_R1.H1 :=
  OMA.P_Erdos288_erdos_288_R5_H1_R1_H1.main
