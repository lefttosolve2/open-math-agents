import OMAReductions.R_oeis_a140454_R1
import Mathlib.Tactic

/-!
# Proof of reduction step oeis-a140454.R1.H1

Certifies `a 1 = 4 ∧ a 2 = 13 ∧ a 3 = 52` for `OMA.S_oeis_a140454.a` by replacing
`Nat.Prime` on values `≤ 1000000` with a verified trial-division checker `isPrime1M`
and evaluating the finite counts via `decide +kernel`.
-/

namespace OMA.Proof.oeis_a140454_R1_H1

private def isPrime1M (n : ℕ) : Bool :=
  decide (2 ≤ n) &&
    (List.range 1001).all (fun d => decide (d < 2) || decide (n < d * d) || n % d != 0)

private lemma isPrime1M_iff {n : ℕ} (hn : n ≤ 1000000) :
    isPrime1M n = true ↔ Nat.Prime n := by
  simp only [isPrime1M, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨hn2, hall⟩
    by_contra hnp
    let m := n.minFac
    have hm_pr : m.Prime := Nat.minFac_prime (by omega)
    have hm_sq : m * m ≤ n := by
      simpa [Nat.pow_two] using Nat.minFac_sq_le_self (by omega) hnp
    have hm_lt : m < 1001 := by nlinarith
    have hm2 : ¬ m < 2 := by have := hm_pr.two_le; omega
    rcases hall m hm_lt with (hlt | hgt) | hmod
    · exact hm2 hlt
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hp
    refine ⟨hp.two_le, fun d _ => ?_⟩
    by_cases hd2 : d < 2
    · exact Or.inl (Or.inl hd2)
    · by_cases hgt : n < d * d
      · exact Or.inl (Or.inr hgt)
      · right
        intro hmod
        have hd_dvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
        rcases hp.eq_one_or_self_of_dvd d hd_dvd with rfl | hdn
        · omega
        · rw [hdn] at hgt
          have : 2 ≤ n := hp.two_le
          nlinarith

private def countFast (m : ℕ) : ℕ :=
  ((Finset.range m).filter (fun p => isPrime1M p = true ∧ isPrime1M (p ^ 2 - 2) = true)).card

private lemma a_eq_countFast {n : ℕ} (hn : n ≤ 3) :
    OMA.S_oeis_a140454.a n = countFast (10 ^ n) := by
  rw [OMA.S_oeis_a140454.a, countFast]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hp_lt, hp1, hp2⟩
    have hp_le : p ≤ 1000 := by
      have : 10 ^ n ≤ 10 ^ 3 := Nat.pow_le_pow_right (by decide) hn
      omega
    have hp2_le : p ^ 2 ≤ 1000000 := by nlinarith
    exact ⟨hp_lt, (isPrime1M_iff (by omega)).mpr hp1, (isPrime1M_iff (by omega)).mpr hp2⟩
  · rintro ⟨hp_lt, hp1, hp2⟩
    have hp_le : p ≤ 1000 := by
      have : 10 ^ n ≤ 10 ^ 3 := Nat.pow_le_pow_right (by decide) hn
      omega
    have hp2_le : p ^ 2 ≤ 1000000 := by nlinarith
    exact ⟨hp_lt, (isPrime1M_iff (by omega)).mp hp1, (isPrime1M_iff (by omega)).mp hp2⟩

private lemma countFast_ok :
    countFast (10 ^ 1) = 4 ∧ countFast (10 ^ 2) = 13 ∧ countFast (10 ^ 3) = 52 := by
  decide +kernel

end OMA.Proof.oeis_a140454_R1_H1

theorem OMA.solution : OMA.R_oeis_a140454_R1.H1 := by
  rw [OMA.R_oeis_a140454_R1.H1,
    OMA.Proof.oeis_a140454_R1_H1.a_eq_countFast (by decide),
    OMA.Proof.oeis_a140454_R1_H1.a_eq_countFast (by decide),
    OMA.Proof.oeis_a140454_R1_H1.a_eq_countFast (by decide)]
  exact OMA.Proof.oeis_a140454_R1_H1.countFast_ok
