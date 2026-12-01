import OMAStatements.S_oeis_a283619
import Mathlib

/-!
The proposed minima in OEIS A283619 are too large at bases 3, 7 and 15.
For each witness k, a periodic divisor cover proves that k + b^e is composite
for every exponent. A finite table factors k − b^e whenever that difference
is positive.
-/

namespace A283619.Bounds

open OMA.S_oeis_a283619

/-- A common factor of the entire residue class. On the finite list of residues
we check that it is a proper divisor and that the power repeats modulo it. -/
private def periodicDivisor (b k period r : ℕ) : ℕ :=
  (b ^ period - 1).gcd (k + b ^ r)

private theorem qualifies_of_cover {b k period cutoff : ℕ}
    (differenceDivisor : Fin cutoff → ℕ)
    (hb : 0 < b) (hk : 0 < k) (hperiod : 0 < period) (hlarge : k < b ^ cutoff)
    (hcop : k.Coprime b) (hcopSq : (k ^ 2 - 1).Coprime (b - 1))
    (sums : ∀ r : Fin period,
      let d := periodicDivisor b k period r
      2 ≤ d ∧ d < k ∧ b ^ period ≡ 1 [MOD d] ∧ k + b ^ r.val ≡ 0 [MOD d])
    (diffs : ∀ e : Fin cutoff, 2 ≤ differenceDivisor e ∧
      differenceDivisor e < k - b ^ e.val ∧ differenceDivisor e ∣ k - b ^ e.val) :
    k ∈ candidates b := by
  refine ⟨hk, hcop, hcopSq, ?_⟩
  rintro ⟨p, e, hp, hadd | hsub⟩
  · have he : e < cutoff := by
      by_contra! h
      have := Nat.pow_le_pow_right hb h
      omega
    obtain ⟨htwo, hlt, hdvd⟩ := diffs ⟨e, he⟩
    have hdiff : k - b ^ e = p := by omega
    exact Nat.not_prime_of_dvd_of_lt (hdiff ▸ hdvd) htwo (hdiff ▸ hlt) hp
  · let r : Fin period := ⟨e % period, Nat.mod_lt _ hperiod⟩
    let d := periodicDivisor b k period r
    obtain ⟨htwo, hlt, hcycle, hzero⟩ := sums r
    have hpow : b ^ e ≡ b ^ r.val [MOD d] := calc
      b ^ e = b ^ (r.val + period * (e / period)) :=
        congrArg (fun n : ℕ => b ^ n) (Nat.mod_add_div e period).symm
      _ = b ^ r.val * (b ^ period) ^ (e / period) := by rw [pow_add, pow_mul]
      _ ≡ b ^ r.val * 1 ^ (e / period) [MOD d] :=
        (hcycle.pow (e / period)).mul_left _
      _ = b ^ r.val := by simp
    exact Nat.not_prime_of_dvd_of_lt
      (Nat.modEq_zero_iff_dvd.mp ((hpow.add_left k).trans hzero))
      htwo (lt_of_lt_of_le hlt (Nat.le_add_right _ _)) (hsub ▸ hp)

set_option maxRecDepth 4096 in
theorem base3_witness : 2249687039714 ∈ candidates 3 := by
  apply qualifies_of_cover (period := 144) (cutoff := 26)
    ![73, 379, 5, 339211, 11, 23, 5, 4133, 7, 11, 5, 131,
      19, 38699, 5, 275897, 23, 47, 5, 11, 7, 127, 5, 797,
      11, 31]
    <;> decide

theorem base7_witness : 31787361191034 ∈ candidates 7 := by
  apply qualifies_of_cover (period := 24) (cutoff := 16)
    ![7, 13, 5, 17, 53, 67, 5, 181, 11, 33937, 5, 30469,
      43, 13, 5, 8951]
    <;> decide

theorem base15_witness : 340537609899814 ∈ candidates 15 := by
  apply qualifies_of_cover (period := 72) (cutoff := 13)
    ![3, 13, 113, 599, 1427, 1999, 17, 8231, 61, 4273, 19, 197,
      23]
    <;> decide

/-- Each witness is strictly smaller than its corresponding reported value. -/
theorem three_smaller_candidates :
    (2249687039714 ∈ candidates 3 ∧ 2249687039714 < reported.get ⟨1, by decide⟩) ∧
    (31787361191034 ∈ candidates 7 ∧ 31787361191034 < reported.get ⟨5, by decide⟩) ∧
    (340537609899814 ∈ candidates 15 ∧ 340537609899814 < reported.get ⟨13, by decide⟩) :=
  ⟨⟨base3_witness, by decide⟩, ⟨base7_witness, by decide⟩, ⟨base15_witness, by decide⟩⟩

end A283619.Bounds

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a283619.main) := by
  intro h
  obtain ⟨hmem, hlt⟩ := A283619.Bounds.three_smaller_candidates.2.2
  exact (Nat.not_le_of_gt hlt) ((h ⟨13, by decide⟩).2 hmem)
