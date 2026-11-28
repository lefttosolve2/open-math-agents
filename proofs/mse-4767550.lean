import OMAStatements.S_mse_4767550
import Mathlib

-- Problem: mse-4767550, the two lcm-closed generalizations of Frankl's conjecture.
-- Credit: @ivillar
--
-- Literal versions: a prime p above every element of M divides no element, so every p-adic
-- valuation is 0 and both inequalities read 0 ≤ (something nonnegative).
-- Restricted versions: for M = {1, 4} and M = {1, 2, 8} the only prime with ν_p(M) > 0 is 2,
-- and a direct computation shows that the inequalities fail there.

namespace MSE4767550

open OMA.S_mse_4767550

lemma big_prime (M : Finset ℕ) (hM : IsLcmClosed M) :
    ∃ p, p.Prime ∧ nu p M = 0 ∧ ∀ m ∈ M, padicValNat p m = 0 := by
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (M.sup id + 1)
  have hv : ∀ m ∈ M, padicValNat p m = 0 := by
    intro m hm
    apply padicValNat.eq_zero_of_not_dvd
    intro hdvd
    have hle : m ≤ M.sup id := Finset.le_sup (f := id) hm
    have hpos := hM.2.1 m hm
    have := Nat.le_of_dvd hpos hdvd
    omega
  refine ⟨p, hp, ?_, hv⟩
  unfold nu
  exact le_antisymm (Finset.sup_le (fun m hm => (hv m hm).le)) (Nat.zero_le _)

lemma only_two {p n : ℕ} (hp : p.Prime) (k : ℕ) (hn : n = 2 ^ k) (h : 0 < padicValNat p n) :
    p = 2 := by
  have hdvd : p ∣ n := dvd_of_one_le_padicValNat h
  rw [hn] at hdvd
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd)

end MSE4767550

open OMA.S_mse_4767550 in
theorem OMA.solution : type_of% @OMA.S_mse_4767550.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M hM
    obtain ⟨p, hp, hnu, -⟩ := MSE4767550.big_prime M hM
    refine ⟨p, hp, ?_⟩
    unfold Conj1At
    rw [hnu]
    simp
  · intro M hM
    obtain ⟨p, hp, hnu, -⟩ := MSE4767550.big_prime M hM
    refine ⟨p, hp, ?_⟩
    unfold Conj2At
    rw [hnu]
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    exact Finset.sum_nonneg (fun m _ => Nat.cast_nonneg _)
  · refine ⟨{1, 4}, ⟨⟨1, by simp⟩, by decide, by decide⟩, ?_⟩
    intro p hp hpos
    have hsup : nu p {1, 4} = padicValNat p 4 := by
      unfold nu
      rw [Finset.sup_insert, Finset.sup_singleton, padicValNat_one_right]
      simp
    rw [hsup] at hpos
    have h2 : p = 2 := MSE4767550.only_two hp 2 (by norm_num) hpos
    subst h2
    have h4 : padicValNat 2 4 = 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact padicValNat.prime_pow 2
    unfold Conj1At
    rw [hsup, h4]
    have hc : (({1, 4} : Finset ℕ).filter (fun m => 2 ∣ m)).card = 1 := by decide
    rw [hc]
    norm_num
  · refine ⟨{1, 2, 8}, ⟨⟨1, by simp⟩, by decide, by decide⟩, ?_⟩
    intro p hp hpos
    have hsup : nu p {1, 2, 8} = padicValNat p 2 ⊔ padicValNat p 8 := by
      unfold nu
      rw [Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton, padicValNat_one_right]
      simp
    have h2 : p = 2 := by
      rw [hsup] at hpos
      rcases Nat.eq_zero_or_pos (padicValNat p 2) with h0 | h0
      · rw [h0, Nat.zero_max] at hpos
        exact MSE4767550.only_two hp 3 (by norm_num) hpos
      · exact MSE4767550.only_two hp 1 (by norm_num) h0
    subst h2
    have h8 : padicValNat 2 8 = 3 := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num]; exact padicValNat.prime_pow 3
    have h22 : padicValNat 2 2 = 1 := by
      exact padicValNat_self
    unfold Conj2At
    rw [hsup, h8, h22]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      padicValNat_one_right, h22, h8]
    norm_num
