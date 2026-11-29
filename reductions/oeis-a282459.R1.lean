import OMAStatements.S_oeis_a282459

-- Reduction oeis-a282459.R1 of A282459: Number of composite numbers of the form 2*n - 2^k + 1 (k > 0, 2^k < 2*n + 1).
-- Credit: @samyycX
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a282459_R1

-- The small-prime sieve has a bounded certificate for this entire interval.
def H1 : Prop :=
  ∀ m : ℕ, 105 < m → m % 2 = 1 → m ≤ 1000000000 →
    ∃ k : ℕ, 0 < k ∧ 2 ^ k < m ∧ 1 < m - 2 ^ k ∧ ¬ (m - 2 ^ k).Prime

-- Above one billion the complete orbits force divisibility by 3*5*11*13*19*29.
-- The proper subgroups for the other listed primes give additional excluded residues.
def H2 : Prop :=
  ∀ m : ℕ, 1000000000 < m → m % 2 = 1 → 1181895 ∣ m →
    (∀ p ∈ ({7, 17, 23, 31, 41, 43, 47} : Finset ℕ), ∀ k : ℕ, 0 < k → k ≤ 28 →
      m % p ≠ 2 ^ k % p) →
    ∃ k : ℕ, 0 < k ∧ 2 ^ k < m ∧ 1 < m - 2 ^ k ∧ ¬ (m - 2 ^ k).Prime

private theorem witness_of_residue {m p cap k : ℕ}
    (hp : 2 ≤ p) (hk : 0 < k) (hkcap : k ≤ cap)
    (hm : 2 ^ cap + p < m) (hr : m % p = 2 ^ k % p) :
    ∃ k : ℕ, 0 < k ∧ 2 ^ k < m ∧ 1 < m - 2 ^ k ∧ ¬ (m - 2 ^ k).Prime := by
  have hpow : 2 ^ k ≤ 2 ^ cap := Nat.pow_le_pow_right (by decide) hkcap
  have hlt : 2 ^ k ≤ m := by omega
  have hd : p ∣ m - 2 ^ k := (Nat.modEq_iff_dvd' hlt).1 hr.symm
  exact ⟨k, hk, by omega, by omega, Nat.not_prime_of_dvd_of_lt hd hp (by omega)⟩

private theorem dvd_of_no_witness {m p : ℕ}
    (hp : 2 ≤ p) (hm : 2 ^ (p - 1) + p < m)
    (powers_cover : ∀ r : Fin p, 0 < r.val →
      ∃ k : Fin p, 0 < k.val ∧ r.val = 2 ^ k.val % p)
    (hno : ¬ ∃ k : ℕ, 0 < k ∧ 2 ^ k < m ∧ 1 < m - 2 ^ k ∧ ¬ (m - 2 ^ k).Prime) :
    p ∣ m := by
  by_contra h
  have hr : 0 < m % p := by
    exact Nat.pos_of_ne_zero (fun hz => h (Nat.dvd_of_mod_eq_zero hz))
  let r : Fin p := ⟨m % p, Nat.mod_lt _ (by omega)⟩
  obtain ⟨k, hk, hkr⟩ := powers_cover r hr
  have hkc : k.val ≤ p - 1 := by have := k.isLt; omega
  exact hno (witness_of_residue hp hk hkc hm hkr)

theorem a282459_large_obstruction (m : ℕ) (hm : 268435485 < m)
    (hno : ¬ ∃ k : ℕ, 0 < k ∧ 2 ^ k < m ∧ 1 < m - 2 ^ k ∧ ¬ (m - 2 ^ k).Prime) :
    1181895 ∣ m := by
  have d3 : 3 ∣ m := dvd_of_no_witness (by decide) (by norm_num; omega) (by decide) hno
  have d5 : 5 ∣ m := dvd_of_no_witness (by decide) (by norm_num; omega) (by decide) hno
  have d11 : 11 ∣ m := dvd_of_no_witness (by decide) (by norm_num; omega) (by decide) hno
  have d13 : 13 ∣ m := dvd_of_no_witness (by decide) (by norm_num; omega) (by decide) hno
  have d19 : 19 ∣ m := dvd_of_no_witness (by decide) (by norm_num; omega) (by decide) hno
  have d29 : 29 ∣ m := dvd_of_no_witness (by decide) (by norm_num; omega) (by decide) hno
  have d15 : 15 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) d3 d5
  have d165 : 165 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) d15 d11
  have d2145 : 2145 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) d165 d13
  have d40755 : 40755 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) d2145 d19
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) d40755 d29

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282459.main := by
  intro hsmall hlarge n hn
  let m := 2 * n + 1
  have hm : 105 < m := by dsimp [m]; omega
  have hodd : m % 2 = 1 := by dsimp [m]; omega
  change ∃ k : ℕ, 0 < k ∧ 2 ^ k < m ∧ 1 < m - 2 ^ k ∧ ¬ (m - 2 ^ k).Prime
  by_cases hmax : m ≤ 1000000000
  · exact hsmall m hm hodd hmax
  have hbig : 1000000000 < m := Nat.lt_of_not_ge hmax
  by_contra hno
  have hd := a282459_large_obstruction m (lt_trans (by decide) hbig) hno
  have hres : ∀ p ∈ ({7, 17, 23, 31, 41, 43, 47} : Finset ℕ),
      ∀ k : ℕ, 0 < k → k ≤ 28 → m % p ≠ 2 ^ k % p := by
    intro p hp k hk hkcap he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    have hpb : 2 ≤ p ∧ p ≤ 47 := by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hb : (2 : ℕ) ^ 28 + p < m :=
      lt_of_le_of_lt (Nat.add_le_add_left hpb.2 _) (lt_trans (by decide) hbig)
    exact hno (witness_of_residue hpb.1 hk hkcap hb he)
  exact hno (hlarge m hbig hodd hd hres)

end OMA.R_oeis_a282459_R1
