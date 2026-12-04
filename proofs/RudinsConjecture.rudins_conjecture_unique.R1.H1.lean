import OMAReductions.R_RudinsConjecture_rudins_conjecture_unique_R1
import Mathlib

-- Proof of RudinsConjecture.rudins_conjecture_unique.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `RudinsConjecture.rudins_conjecture_unique.R1.H1`

Proves boundedness of `{Q N q' a' | IsNontrivial q' a'}` by `N`, monotonicity `4 = Q 6 24 1 ≤ Q N 24 1`
for `N ≥ 6`, maximality `Q N q' a' ≤ Qmax N = Q N q a`, and extraction of a coprime square root
`r ^ 2 ≡ a [MOD q]` from `4 ≤ Q N q a`.
-/

namespace OMA.P_RudinsConjecture_rudins_conjecture_unique_R1_H1

open RudinsConjecture

private lemma Q_le_N (N q a : ℕ) : Q N q a ≤ N := by
  have hsub : {n : ℕ | n < N ∧ IsSquare (q * n + a)} ⊆ ↑(Finset.range N) := by
    intro n hn
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr hn.1)
  calc Q N q a
      ≤ (↑(Finset.range N) : Set ℕ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = N := by rw [Set.ncard_coe_finset, Finset.card_range]

private lemma Q_mono {N₁ N₂ q a : ℕ} (h : N₁ ≤ N₂) : Q N₁ q a ≤ Q N₂ q a := by
  have hfin : {n : ℕ | n < N₂ ∧ IsSquare (q * n + a)}.Finite :=
    (Finset.finite_toSet (Finset.range N₂)).subset fun n hn =>
      Finset.mem_coe.mpr (Finset.mem_range.mpr hn.1)
  exact Set.ncard_le_ncard (fun n hn => ⟨lt_of_lt_of_le hn.1 h, hn.2⟩) hfin

private lemma Q_le_Qmax {N q a : ℕ} (hqa : IsNontrivial q a) : Q N q a ≤ Qmax N := by
  have hbdd : BddAbove {m : ℕ | ∃ q' a' : ℕ, IsNontrivial q' a' ∧ Q N q' a' = m} := by
    refine ⟨N, ?_⟩
    rintro m ⟨q', a', _, rfl⟩
    exact Q_le_N N q' a'
  exact le_csSup hbdd ⟨q, a, hqa, rfl⟩

theorem proof : OMA.R_RudinsConjecture_rudins_conjecture_unique_R1.H1 := by
  intro N hN q a hqa hmax
  have h4 : 4 ≤ Q N 24 1 := by
    rw [← Q_six_twentyfour_one]
    exact Q_mono hN
  have h24 : Q N 24 1 ≤ Q N q a := by
    rw [hmax]
    exact Q_le_Qmax isNontrivial_24_1
  have hall : ∀ q' a' : ℕ, IsNontrivial q' a' → Q N q' a' ≤ Q N q a := by
    intro q' a' hqa'
    rw [hmax]
    exact Q_le_Qmax hqa'
  have hqr : ∃ r : ℕ, Nat.Coprime r q ∧ r ^ 2 ≡ a [MOD q] := by
    have hpos : 0 < Q N q a := by omega
    obtain ⟨n, hn⟩ := Set.nonempty_of_ncard_ne_zero (by omega : Q N q a ≠ 0)
    obtain ⟨r, hr⟩ := hn.2
    have hsq : r ^ 2 = q * n + a := by rw [sq, ← hr]
    refine ⟨r, ?_, ?_⟩
    · rw [Nat.coprime_iff_gcd_eq_one]
      have hdg : Nat.gcd r q ∣ a := by
        have h1 : Nat.gcd r q ∣ r ^ 2 := dvd_trans (Nat.gcd_dvd_left r q) (dvd_pow_self r (by norm_num))
        have h2 : Nat.gcd r q ∣ q * n := dvd_mul_of_dvd_left (Nat.gcd_dvd_right r q) n
        rw [hsq] at h1
        exact (Nat.dvd_add_right h2).mp h1
      have hd1 : Nat.gcd r q ∣ Nat.gcd q a := Nat.dvd_gcd (Nat.gcd_dvd_right r q) hdg
      rw [hqa.2.2.1.gcd_eq_one] at hd1
      exact Nat.eq_one_of_dvd_one hd1
    · rw [hsq]
      simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right q n)).add_right a
  exact ⟨h4, h24, hall, hqr⟩

end OMA.P_RudinsConjecture_rudins_conjecture_unique_R1_H1

theorem OMA.solution : OMA.R_RudinsConjecture_rudins_conjecture_unique_R1.H1 :=
  OMA.P_RudinsConjecture_rudins_conjecture_unique_R1_H1.proof
