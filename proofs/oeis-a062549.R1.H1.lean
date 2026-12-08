import OMAReductions.R_oeis_a062549_R1
import Mathlib

/-! Step oeis-a062549.R1.H1: hypothesis H1 of reduction oeis-a062549.R1
Credit: @nunukim
`P ∣ S n ∣ (a n)!` forces `P ≤ a n`, and `S n ∣ P!` gives `a n ≤ P`. -/

open OMA.S_oeis_a062549

theorem OMA.solution : OMA.R_oeis_a062549_R1.H1 := by
  intro n hn hdiv
  have h6 : Nat.factorial 3 ≤ S n :=
    Finset.single_le_sum (f := fun k => k.factorial) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  have h6' : 6 ≤ S n := h6
  have hne : {p : ℕ | p.Prime ∧ p ∣ S n}.Nonempty :=
    ⟨(S n).minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd _⟩
  have hbdd : BddAbove {p : ℕ | p.Prime ∧ p ∣ S n} :=
    ⟨S n, fun p hp => Nat.le_of_dvd (by omega) hp.2⟩
  obtain ⟨hP, hPd⟩ : (largestPrimeFactor (S n)).Prime ∧ largestPrimeFactor (S n) ∣ S n :=
    Nat.sSup_mem hne hbdd
  have hmem : S n ∣ (a n).factorial :=
    Nat.sInf_mem (s := {m : ℕ | S n ∣ m.factorial}) ⟨_, hdiv⟩
  refine le_antisymm (Nat.sInf_le hdiv) ?_
  exact hP.dvd_factorial.1 (hPd.trans hmem)
