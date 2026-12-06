import OMAStatements.S_mo_342000
import Mathlib

/-!
# Proof of MO 342000: Finite check of prime sums of two squares

Proves soundness of bounded trial-division primality `fastPrime` against `Nat.Prime`,
and checks the finite `List.all`/`List.any` witnesses via kernel `rfl`.
-/

private def fastPrimeAux : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, d, n =>
    if d * d > n then true
    else if d ∣ n then false
    else fastPrimeAux fuel (d + 1) n

private def fastPrime (n : ℕ) : Bool :=
  if n < 2 then false else fastPrimeAux (n + 1) 2 n

private lemma fastPrimeAux_eq_prime {fuel d n : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    (hno : ∀ k, 2 ≤ k → k < d → ¬ k ∣ n) (hfuel : n + 1 ≤ fuel + d) :
    fastPrimeAux fuel d n = true ↔ n.Prime := by
  induction fuel generalizing d with
  | zero =>
    simp only [fastPrimeAux, true_iff]
    rw [Nat.prime_def_lt']
    exact ⟨hn, fun k hk2 hklt => hno k hk2 (by omega)⟩
  | succ fuel ih =>
    simp only [fastPrimeAux]
    split_ifs with h1 h2
    · constructor
      · intro _
        rw [Nat.prime_def_lt']
        refine ⟨hn, fun k hk2 hklt => ?_⟩
        by_cases hkd : k < d
        · exact hno k hk2 hkd
        · intro hdvd
          obtain ⟨q, hq⟩ := hdvd
          have hq2 : 2 ≤ q := by
            by_contra hqlt
            have hq1 : q = 0 ∨ q = 1 := by omega
            rcases hq1 with rfl | rfl <;> omega
          have hqlt : q < d := by nlinarith
          exact hno q hq2 hqlt ⟨k, by linarith⟩
      · intro _; rfl
    · constructor
      · intro h; simp at h
      · intro hp
        exfalso
        have hdt : d = 1 ∨ d = n := hp.eq_one_or_self_of_dvd d h2
        rcases hdt with rfl | rfl
        · omega
        · nlinarith
    · refine ih (by omega) (fun k hk2 hklt => ?_) (by omega)
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hklt) with hlt | rfl
      · exact hno k hk2 hlt
      · exact h2

private lemma fastPrime_sound {n : ℕ} (h : fastPrime n = true) : n.Prime := by
  by_cases hn : n < 2
  · simp [fastPrime, hn] at h
  · simp only [fastPrime, hn, ↓reduceIte] at h
    exact (fastPrimeAux_eq_prime (by omega) (by omega) (fun _ _ _ => by omega) (by omega)).mp h

private def checkOddSplits : Bool :=
  (List.range 100).all fun n =>
    !(decide (3 ≤ n) && decide (n % 2 = 1)) ||
      (List.range n).any fun a => decide (0 < a) && fastPrime (a ^ 2 + (n - a) ^ 2)

private def checkBaseA : Bool :=
  (List.range 51).all fun a =>
    !(decide (1 ≤ a)) ||
      (List.range 14).any fun b => decide (1 ≤ b) && fastPrime (a ^ 2 + b ^ 2)

private lemma hcheck1 : checkOddSplits = true := by decide +kernel
private lemma hcheck2 : checkBaseA = true := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_342000.main := by
  refine ⟨?_, ?_⟩
  · intro n hn3 hn100 hodd
    have hall := List.all_eq_true.mp hcheck1 n (List.mem_range.mpr hn100)
    have hcond : (decide (3 ≤ n) && decide (n % 2 = 1)) = true := by
      simp [hn3, Nat.odd_iff.mp hodd]
    simp only [hcond, Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq] at hall
    obtain ⟨a, ha_lt, ha_pos, hp⟩ := hall
    exact ⟨a, n - a, ha_pos, by omega, by omega, fastPrime_sound hp⟩
  · intro a ha1 ha50
    have hall := List.all_eq_true.mp hcheck2 a (List.mem_range.mpr (by omega))
    have hcond : decide (1 ≤ a) = true := decide_eq_true ha1
    simp only [hcond, Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq] at hall
    obtain ⟨b, _, hb1, hp⟩ := hall
    exact ⟨b, hb1, fastPrime_sound hp⟩
