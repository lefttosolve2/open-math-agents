import OMAReductions.R_oeis_a087707_R1_H2_R1
import Mathlib

/-!
# Split `oeis-a087707.R1.H2.R1.H1` modulo 27

If `n ≡ 20 (mod 27)`, the second `g`-iterate is divisible by three, contrary to
the no-early-hit hypothesis. Thus only the residues 2 and 11 modulo 27 remain.
-/

namespace OMA.R_oeis_a087707_R1_H2_R1_H1_R1

private lemma second_iter_mod_three (r : ℕ) (h : r % 27 = 20) :
    (fun k : ℕ => (5 * k + 2) / 3)^[2] r % 3 = 0 := by
  have hr : r = 27 * (r / 27) + 20 := by
    have hd := Nat.div_add_mod r 27
    omega
  have hg1 : (fun k : ℕ => (5 * k + 2) / 3) r = 45 * (r / 27) + 34 := by
    change (5 * r + 2) / 3 = 45 * (r / 27) + 34
    omega
  have hg2 : (fun k : ℕ => (5 * k + 2) / 3)^[2] r = 75 * (r / 27) + 57 := by
    rw [Function.iterate_succ_apply']
    simp only [Function.iterate_one]
    change (5 * ((5 * r + 2) / 3) + 2) / 3 = 75 * (r / 27) + 57
    have hg1' : (5 * r + 2) / 3 = 45 * (r / 27) + 34 := hg1
    rw [hg1']
    omega
  rw [hg2]
  omega

/-- Residual branch `n ≡ 2 (mod 27)`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n →
  n % 729 ∈ ({17, 29, 38, 107, 110, 179, 188, 200, 218, 227, 233, 242, 299, 314, 353, 389, 404,
    422, 431, 443, 503, 515, 524, 542, 557, 593, 632, 647, 704, 713, 719, 728} :
      Finset ℕ) → n % 9 = 2 →
  (∀ j < 9, (fun k : ℕ => (5 * k + 2) / 3)^[j] (n % 19683) % 3 ≠ 0) →
  n % 27 = 2 →
  ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n

/-- Residual branch `n ≡ 11 (mod 27)`. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n →
  n % 729 ∈ ({17, 29, 38, 107, 110, 179, 188, 200, 218, 227, 233, 242, 299, 314, 353, 389, 404,
    422, 431, 443, 503, 515, 524, 542, 557, 593, 632, 647, 704, 713, 719, 728} :
      Finset ℕ) → n % 9 = 2 →
  (∀ j < 9, (fun k : ℕ => (5 * k + 2) / 3)^[j] (n % 19683) % 3 ≠ 0) →
  n % 27 = 11 →
  ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n

theorem main : H1 → H2 → OMA.R_oeis_a087707_R1_H2_R1.H1 := by
  intro h2branch h11branch n hn hmem h9 hall
  have hne20 : n % 27 ≠ 20 := by
    intro h20
    have hlow : (n % 19683) % 27 = 20 := by
      rw [Nat.mod_mod_of_dvd n (by norm_num : 27 ∣ 19683)]
      exact h20
    exact hall 2 (by norm_num) (second_iter_mod_three (n % 19683) hlow)
  have hcases : n % 27 = 2 ∨ n % 27 = 11 ∨ n % 27 = 20 := by omega
  rcases hcases with hmod | hmod | hmod
  · exact h2branch n hn hmem h9 hall hmod
  · exact h11branch n hn hmem h9 hall hmod
  · exact False.elim (hne20 hmod)

end OMA.R_oeis_a087707_R1_H2_R1_H1_R1
