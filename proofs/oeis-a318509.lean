import OMAStatements.S_oeis_a318509
import Mathlib

namespace OMA.S_oeis_a318509

theorem stern_even (m : ℕ) (hm : 1 ≤ m) : stern (2 * m) = stern m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [show 2 * (k + 1) = 2 * k + 2 by ring, stern]
  rw [if_pos (by omega)]
  congr 1
  omega

theorem stern_odd (m : ℕ) (hm : 1 ≤ m) : stern (2 * m + 1) = stern m + stern (m + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, stern]
  rw [if_neg (by omega)]
  have h : (2 * k + 1 + 2) / 2 = k + 1 := by omega
  rw [h]

theorem stern_parity (n : ℕ) : stern n % 2 = if n % 3 = 0 then 0 else 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · simp [stern]
      · simp [stern]
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · rw [stern_even m (by omega)]
        have h1 := ih m (by omega)
        split_ifs at h1 ⊢ <;> omega
      · rw [stern_odd m (by omega)]
        have h1 := ih m (by omega)
        have h2 := ih (m + 1) (by omega)
        rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with c | c | c
        · rw [if_pos c] at h1
          rw [if_neg (by omega)] at h2
          rw [if_neg (by omega)]
          omega
        · rw [if_neg (by omega)] at h1
          rw [if_neg (by omega)] at h2
          rw [if_pos (by omega)]
          omega
        · rw [if_neg (by omega)] at h1
          rw [if_pos (by omega)] at h2
          rw [if_neg (by omega)]
          omega

theorem stern_three : stern 3 = 2 := by
  have h : stern (2 * 1 + 1) = stern 1 + stern (1 + 1) := stern_odd 1 le_rfl
  have h2 : stern (2 * 1) = stern 1 := stern_even 1 le_rfl
  have h1 : stern 1 = 1 := by simp [stern]
  simp only [Nat.reduceMul, Nat.reduceAdd] at h h2
  omega

theorem key (l : List ℕ) (hl : ∀ p ∈ l, p.Prime) :
    (l.map stern).prod ≠ 0 ∧ padicValNat 2 ((l.map stern).prod) = l.count 3 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp : p.Prime := hl p (by simp)
    obtain ⟨h0, hv⟩ := ih (fun q hq => hl q (by simp [hq]))
    rw [List.map_cons, List.prod_cons]
    by_cases h3 : p = 3
    · subst h3
      rw [stern_three]
      refine ⟨by positivity, ?_⟩
      rw [padicValNat.mul (by norm_num) h0, hv, List.count_cons_self]
      simp
      ring
    · have hnd : ¬ 3 ∣ p := by
        intro hd
        exact h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 hd).symm
      have hodd : stern p % 2 = 1 := by
        have := stern_parity p
        rw [if_neg (by omega)] at this
        exact this
      have hne : stern p ≠ 0 := by omega
      refine ⟨mul_ne_zero hne h0, ?_⟩
      rw [padicValNat.mul hne h0, hv,
        padicValNat.eq_zero_of_not_dvd (by omega), List.count_cons_of_ne (by omega)]
      simp

end OMA.S_oeis_a318509

open OMA.S_oeis_a318509 in
theorem OMA.solution : type_of% @OMA.S_oeis_a318509.main := by
  intro n _
  rw [a, (key n.primeFactorsList (fun p hp => Nat.prime_of_mem_primeFactorsList hp)).2,
    Nat.primeFactorsList_count_eq, Nat.factorization_def n Nat.prime_three]
