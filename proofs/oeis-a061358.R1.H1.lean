import OMAReductions.R_oeis_a061358_R1
import Mathlib

/-!
# Step H1 of reduction oeis-a061358.R1

For every `n` with `1 < n ≤ 300`, the even number `2 * n` is a sum of two primes `p + q` with
`q ≤ p`, so `a (2 * n) > 0`. Primality is checked by a structurally recursive trial-division
scan, proved sound once and then evaluated by the kernel.
-/

namespace OMA.R_oeis_a061358_R1_Proof

open OMA.S_oeis_a061358

/-- Trial scan: returns `false` as soon as some `d` with `d * d ≤ m` satisfies `P d`. -/
private def scan (P : ℕ → Bool) (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => if m < d * d then true else if P d then false else scan P m fuel (d + 1)

private lemma scan_false (P : ℕ → Bool) (m q : ℕ) (hq : q * q ≤ m) (hPq : P q = true) :
    ∀ fuel d, d ≤ q → q < d + fuel → scan P m fuel d = false := by
  intro fuel
  induction fuel with
  | zero => intro d hd hlt; omega
  | succ fuel ih =>
    intro d hd hlt
    have hdd : d * d ≤ q * q := Nat.mul_le_mul hd hd
    have hnot : ¬ m < d * d := by omega
    simp only [scan, hnot, ↓reduceIte]
    by_cases hP : P d = true
    · simp [hP]
    · have hne : d ≠ q := fun h => hP (h ▸ hPq)
      simp only [hP, Bool.false_eq_true, ↓reduceIte]
      exact ih (d + 1) (by omega) (by omega)

/-- Primality test by trial division. -/
private def isPrimeB (m : ℕ) : Bool :=
  decide (2 ≤ m) && scan (fun d => m % d == 0) m m 2

private lemma isPrimeB_sound {m : ℕ} (h : isPrimeB m = true) : m.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hm, hscan⟩ := h
  by_contra hnp
  have hq : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hq2 := hq.two_le
  have hsq : m.minFac * m.minFac ≤ m := by
    have := Nat.minFac_sq_le_self (by omega : 0 < m) hnp
    rwa [pow_two] at this
  have hqm : m.minFac ≤ m := Nat.minFac_le (by omega)
  have hP : (fun d => m % d == 0) m.minFac = true := by
    simp [Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m)]
  have := scan_false (fun d => m % d == 0) m m.minFac hsq hP m 2 hq2 (by omega)
  rw [hscan] at this
  exact absurd this (by decide)

private def hasG (n : ℕ) : Bool :=
  (List.range (n + 1)).any fun q => isPrimeB q && isPrimeB (2 * n - q)

private lemma checkAll : (List.range 299).all (fun i => hasG (i + 2)) = true := by
  decide +kernel

end OMA.R_oeis_a061358_R1_Proof

open OMA.S_oeis_a061358 OMA.R_oeis_a061358_R1_Proof

theorem OMA.solution : OMA.R_oeis_a061358_R1.H1 := by
  intro n hn1 hn300
  have hmem : n - 2 ∈ List.range 299 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp checkAll (n - 2) hmem
  rw [Nat.sub_add_cancel (by omega : 2 ≤ n)] at h
  simp only [hasG, List.any_eq_true, List.mem_range, Bool.and_eq_true] at h
  obtain ⟨q, hqn, hqp, hpp⟩ := h
  have hqp' : q.Prime := isPrimeB_sound hqp
  have hpp' : (2 * n - q).Prime := isPrimeB_sound hpp
  unfold a
  rw [Finset.card_pos]
  refine ⟨(2 * n - q, q), Finset.mem_filter.mpr ⟨?_, hpp', hqp', by omega, by omega⟩⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
