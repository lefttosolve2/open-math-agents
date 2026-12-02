import OMAStatements.S_mo_264161
import Mathlib
open OMA.S_mo_264161
namespace MyP

lemma part1 : ∀ n t : ℕ, 13 ≤ n → 1 ≤ t → t ≤ n / 2 → ∀ B : Finset (ZMod n)ˣ,
      Avoids n t B → ∀ q L : ℕ, 2 ≤ q → q.Coprime n → q ^ L ≤ t →
        (L + 1) * B.card ≤ n.totient := by
  intro n t hn ht htn B hB q L hq hc hqt
  haveI : NeZero n := ⟨by omega⟩
  set u : (ZMod n)ˣ := ZMod.unitOfCoprime q hc with hu
  have key : ∀ i j : ℕ, i < j → j ≤ L → ∀ b ∈ B, ∀ b' ∈ B, u ^ i * b ≠ u ^ j * b' := by
    intro i j hij hj b hb b' hb' h
    have h2 : b = u ^ (j - i) * b' := by
      have : u ^ i * b = u ^ i * (u ^ (j - i) * b') := by
        rw [h, ← mul_assoc, ← pow_add]; congr 2; omega
      exact mul_left_cancel this
    have h3 : (b : ZMod n) = ((q ^ (j - i) : ℕ) : ZMod n) * (b' : ZMod n) := by
      rw [h2]; simp [hu]
    apply hB b hb b' hb' (q ^ (j - i)) _ _ h3
    · calc 2 ≤ q ^ 1 := by simpa using hq
        _ ≤ q ^ (j - i) := Nat.pow_le_pow_right (by omega) (by omega)
    · exact le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hqt
  have inj : Function.Injective (fun p : Fin (L+1) × B => u ^ (p.1 : ℕ) * (p.2 : (ZMod n)ˣ)) := by
    rintro ⟨i, b, hb⟩ ⟨j, b', hb'⟩ h
    simp only at h
    rcases lt_trichotomy (i : ℕ) j with h1 | h1 | h1
    · exact absurd h (key i j h1 (by omega) b hb b' hb')
    · have hij : i = j := Fin.ext h1
      subst hij
      have := mul_left_cancel h
      subst this; rfl
    · exact absurd h.symm (key j i h1 (by omega) b' hb' b hb)
  have := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, ZMod.card_units_eq_totient] at this
  exact this


lemma primeset (J : ℕ) : ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≤ 2^J) ∧
    2^(∑ i ∈ Finset.range J, i) ≤ ∏ p ∈ S, p := by
  induction J with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ J ih =>
    obtain ⟨S, hS, hprod⟩ := ih
    obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2^J) (pow_ne_zero _ two_ne_zero)
    have hpS : p ∉ S := fun h => by have := (hS p h).2; omega
    refine ⟨insert p S, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨hp, by rw [pow_succ]; omega⟩
      · exact ⟨(hS x hx).1, le_trans (hS x hx).2 (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
    · rw [Finset.prod_insert hpS, Finset.sum_range_succ, pow_add]
      calc 2 ^ (∑ i ∈ Finset.range J, i) * 2 ^ J ≤ (∏ p ∈ S, p) * p := Nat.mul_le_mul hprod hlt.le
        _ = p * ∏ p ∈ S, p := mul_comm _ _

lemma exists_q (n J : ℕ) (hn : 0 < n) (h : n < 2^(∑ i ∈ Finset.range J, i)) :
    ∃ q, q.Prime ∧ q ≤ 2^J ∧ ¬ q ∣ n := by
  obtain ⟨S, hS, hprod⟩ := primeset J
  by_contra hcon
  push_neg at hcon
  have hd : (∏ p ∈ S, p) ∣ n := Finset.prod_primes_dvd n (fun a ha => (hS a ha).1.prime)
    (fun a ha => hcon a (hS a ha).1 (hS a ha).2)
  have := Nat.le_of_dvd hn hd
  omega

lemma part2 : ∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 13 ≤ n → ∀ B : Finset (ZMod n)ˣ,
      1 ≤ n.totient / 2 - 2 → Avoids n (n.totient / 2 - 2) B → K * B.card ≤ n := by
  intro K
  refine ⟨2^((2*K+3)^2), ?_⟩
  intro n hN h13 B ht hB
  haveI : NeZero n := ⟨by omega⟩
  have hcardB : B.card ≤ n.totient := by
    have := Finset.card_le_univ B
    simpa [ZMod.card_units_eq_totient] using this
  have htot : n.totient ≤ n := Nat.totient_le n
  by_cases hK : K * n.totient ≤ n
  · calc K * B.card ≤ K * n.totient := Nat.mul_le_mul_left _ hcardB
      _ ≤ n := hK
  push_neg at hK
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h; simp at hK
    · omega⟩
  have hs1 : 2^(Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hs2 : n < 2^(Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hsN : (2*(k+1)+3)^2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hN
  have hr1 : 2*(k+1)+3 ≤ Nat.sqrt (Nat.log 2 n) := Nat.le_sqrt'.2 hsN
  have hr2 : Nat.log 2 n < (Nat.sqrt (Nat.log 2 n) + 1)^2 := Nat.lt_succ_sqrt' _
  have hrsq : Nat.sqrt (Nat.log 2 n) ^ 2 ≤ Nat.log 2 n := Nat.sqrt_le' _
  generalize Nat.log 2 n = s at *
  generalize Nat.sqrt s = r at *
  have hsum : (∑ i ∈ Finset.range (2*r+2), i) * 2 = (2*r+2) * (2*r+2 - 1) :=
    Finset.sum_range_id_mul_two _
  have h21 : 2*r+2-1 = 2*r+1 := by omega
  rw [h21] at hsum
  have hJ : s + 1 ≤ ∑ i ∈ Finset.range (2*r+2), i := by nlinarith
  have hn_lt : n < 2^(∑ i ∈ Finset.range (2*r+2), i) :=
    lt_of_lt_of_le hs2 (Nat.pow_le_pow_right (by norm_num) hJ)
  obtain ⟨q, hq, hqJ, hqn⟩ := exists_q n (2*r+2) (by omega) hn_lt
  have hcop : q.Coprime n := (Nat.Prime.coprime_iff_not_dvd hq).2 hqn
  have hqK : q^k ≤ 2^((2*r+2)*k) := by rw [pow_mul]; exact Nat.pow_le_pow_left hqJ _
  have hexp : 3 + (k+1) + (2*r+2)*k ≤ s := by nlinarith
  have hKpow : k + 1 < 2^(k+1) := by
    first | exact Nat.lt_two_pow_self | exact Nat.lt_two_pow_self (k+1) | exact Nat.lt_two_pow (k+1)
  have hX1 : 1 ≤ 2^((2*r+2)*k) := Nat.one_le_two_pow
  have hX : 2^(3 + (k+1) + (2*r+2)*k) ≤ n :=
    le_trans (Nat.pow_le_pow_right (by norm_num) hexp) hs1
  have hX2 : 2^(3 + (k+1) + (2*r+2)*k) = 8 * 2^(k+1) * 2^((2*r+2)*k) := by
    rw [pow_add, pow_add]; norm_num
  generalize 2^((2*r+2)*k) = X at *
  generalize 2^(k+1) = P at *
  have hmain : (k+1) * (2 * (X + 3)) < (k+1) * n.totient := by nlinarith
  have hφ : 2 * (X + 3) < n.totient := Nat.lt_of_mul_lt_mul_left hmain
  have hqt : q ^ k ≤ n.totient / 2 - 2 := by omega
  have h1 := part1 n (n.totient / 2 - 2) h13 ht (by omega) B hB q k hq.two_le hcop hqt
  omega

end MyP

theorem OMA.solution : type_of% @OMA.S_mo_264161.main := ⟨MyP.part1, MyP.part2⟩
