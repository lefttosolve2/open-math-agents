import OMAStatements.S_mo_448684
import Mathlib

/-!
`(C+2)! + k` is composite for `2 ≤ k ≤ C + 2`. Let `q` be the least prime `≥ (C+2)! + 2` and `p` the
greatest prime `≤ (C+2)! + 1`; there is no prime strictly between them and `q - p ≥ C + 2`. Take
`2n = p + q` (both odd). Any representation `2n = p' + q'` has one prime `≤ p` and the other `≥ q`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_448684.main := by
  intro C
  set F := (C + 2).factorial with hF
  have hF2 : 2 ≤ F := by
    have : (2 : ℕ).factorial ≤ (C + 2).factorial := Nat.factorial_le (by omega)
    simpa using this
  -- composite block
  have hcomp : ∀ k, 2 ≤ k → k ≤ C + 2 → ¬ (F + k).Prime := by
    intro k hk1 hk2 hp
    have hd : k ∣ F + k := by
      apply dvd_add _ (dvd_refl k)
      exact Nat.dvd_factorial (by omega) hk2
    rcases hp.eq_one_or_self_of_dvd k hd with h | h <;> omega
  have hex : ∃ q, F + 2 ≤ q ∧ q.Prime := by
    obtain ⟨q, hq1, hq2⟩ := Nat.exists_infinite_primes (F + 2)
    exact ⟨q, hq1, hq2⟩
  classical
  set q := Nat.find hex with hqdef
  have hqspec := Nat.find_spec hex
  have hqmin : ∀ r, F + 2 ≤ r → r.Prime → q ≤ r := fun r h1 h2 => Nat.find_min' hex ⟨h1, h2⟩
  have hqbig : F + C + 3 ≤ q := by
    by_contra h
    exact hcomp (q - F) (by omega) (by omega) (by
      have : F + (q - F) = q := by omega
      rw [this]; exact hqspec.2)
  set p := Nat.findGreatest (fun r => r.Prime) (F + 1) with hpdef
  have h3 : 3 ≤ p := Nat.le_findGreatest (P := fun r => r.Prime) (by omega) Nat.prime_three
  have hpprime : p.Prime := Nat.findGreatest_spec (P := fun r => r.Prime) (m := 3) (by omega)
    Nat.prime_three
  have hple : p ≤ F + 1 := Nat.findGreatest_le _
  have hgap : ∀ r, r.Prime → p < r → q ≤ r := by
    intro r hr hpr
    by_cases hrF : r ≤ F + 1
    · have := Nat.le_findGreatest (P := fun r => r.Prime) hrF hr
      omega
    · exact hqmin r (by omega) hr
  have hpodd : p % 2 = 1 := by
    rcases hpprime.eq_two_or_odd with h | h
    · omega
    · exact h
  have hqodd : q % 2 = 1 := by
    rcases hqspec.2.eq_two_or_odd with h | h
    · omega
    · exact h
  refine ⟨(p + q) / 2, ⟨p, q, hpprime, hqspec.2, by omega⟩, ?_⟩
  intro p' q' hp' hq' hsum
  have hsum' : p' + q' = p + q := by omega
  rcases le_or_gt p' p with h | h
  · have : q ≤ q' := by omega
    rw [abs_sub_comm, abs_of_nonneg (by omega)]
    omega
  · have hq'p : q ≤ p' := hgap p' hp' h
    have : q' ≤ p := by omega
    rw [abs_of_nonneg (by omega)]
    omega
