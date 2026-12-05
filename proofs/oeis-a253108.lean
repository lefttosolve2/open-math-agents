import OMAStatements.S_oeis_a253108
import Mathlib

/-!
For `k ≥ 1` the value `P k` is at least `49`. In each excluded residue class `P k` is divisible
by `5`, `7` or `11` (explicit quotient), so a prime value would have to equal that small prime,
which is impossible.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a253108.main := by
  intro k hk hp
  have h2 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ hk
  have h3 : 1 ≤ k ^ 3 := Nat.one_le_pow _ _ hk
  have hbig : 49 ≤ OMA.S_oeis_a253108.P k := by
    unfold OMA.S_oeis_a253108.P
    linarith
  have hne : ∀ p : ℕ, p.Prime → p < 49 → ¬ p ∣ OMA.S_oeis_a253108.P k := by
    intro p pp hlt hd
    have he := (Nat.prime_dvd_prime_iff_eq pp hp).mp hd
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain ⟨q, rfl⟩ : ∃ q, k = 5 * q + 3 := ⟨k / 5, by omega⟩
    exact hne 5 (by norm_num) (by norm_num)
      ⟨100 * q ^ 3 + 250 * q ^ 2 + 212 * q + 61, by unfold OMA.S_oeis_a253108.P; ring⟩
  · intro h
    obtain ⟨q, rfl⟩ : ∃ q, k = 7 * q + 1 := ⟨k / 7, by omega⟩
    exact hne 7 (by norm_num) (by norm_num)
      ⟨196 * q ^ 3 + 182 * q ^ 2 + 60 * q + 7, by unfold OMA.S_oeis_a253108.P; ring⟩
  · intro h
    obtain ⟨q, rfl⟩ : ∃ q, k = 11 * q := ⟨k / 11, by omega⟩
    exact hne 11 (by norm_num) (by norm_num)
      ⟨484 * q ^ 3 + 154 * q ^ 2 + 20 * q + 1, by unfold OMA.S_oeis_a253108.P; ring⟩
