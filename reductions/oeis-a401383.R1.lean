import OMAStatements.S_oeis_a401383

namespace OMA.R_oeis_a401383_R1

open Function OMA.S_oeis_a401383

private theorem advance_encode (t : ℕ) :
    advance (3 * t + 1) =
      if (3 * (t * (t + 1)) + 1).Prime then some (3 * (t * (t + 1)) + 1) else none := by
  have h : (3 * t + 1) ^ 2 + (3 * t + 1) + 1 = 3 * (3 * (t * (t + 1)) + 1) := by ring
  simp [advance, h]

private theorem orbit_encode (k t : ℕ)
    (h : ∀ j < k, (3 * (fun x : ℕ => x * (x + 1))^[j + 1] t + 1).Prime) :
    orbitStep^[k] (some (3 * t + 1)) = some (3 * (fun x : ℕ => x * (x + 1))^[k] t + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih (fun j hj => h j (by omega))]
      change advance (3 * (fun x : ℕ => x * (x + 1))^[k] t + 1) =
        some (3 * (fun x : ℕ => x * (x + 1))^[k + 1] t + 1)
      have hp := h k (Nat.lt_succ_self k)
      rw [Function.iterate_succ_apply'] at hp
      rw [advance_encode, Function.iterate_succ_apply', if_pos hp]

private theorem iterate_modEq {p s r : ℕ} (h : s ≡ r [MOD p]) (k : ℕ) :
    3 * (fun x : ℕ => x * (x + 1))^[k] s + 1 ≡
      3 * (fun x : ℕ => x * (x + 1))^[k] r + 1 [MOD p] := by
  let g := fun x : ℕ => x * (x + 1)
  have hs : ∀ j : ℕ, g^[j] s ≡ g^[j] r [MOD p] := by
    intro j
    induction j with
    | zero => exact h
    | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact ih.mul (ih.add (Nat.ModEq.refl 1))
  exact ((hs k).mul_left 3).add (Nat.ModEq.refl 1)

private theorem iterate_zero (j : ℕ) : (fun x : ℕ => x * (x + 1))^[j] 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih]

private theorem seed_le_iterate (j t : ℕ) : t ≤ (fun x : ℕ => x * (x + 1))^[j] t := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

private theorem advance_5419 : advance 5419 = none := by
  have h : ¬ Nat.Prime 9790327 := by
    intro hp
    have hd : 31 ∣ 9790327 := ⟨315817, by decide⟩
    rcases (Nat.dvd_prime hp).1 hd with h | h <;> omega
  have hnext : 3 * (1806 * (1806 + 1)) + 1 = 9790327 := by norm_num
  have ha := advance_encode 1806
  rw [hnext, if_neg h] at ha
  exact ha

private theorem short_orbit (k : ℕ) (hk : k < 5) :
    ∃ n m : ℕ, orbitStep^[k] (some n) = some m ∧ advance m = none := by
  interval_cases k
  · exact ⟨0, 0, rfl, by simp [advance]⟩
  · refine ⟨127, 5419, ?_, advance_5419⟩
    exact orbit_encode 1 42 (by intro j hj; interval_cases j <;> norm_num [Function.iterate_succ_apply'])
  · refine ⟨19, 5419, ?_, advance_5419⟩
    exact orbit_encode 2 6 (by intro j hj; interval_cases j <;> norm_num [Function.iterate_succ_apply'])
  · refine ⟨7, 5419, ?_, advance_5419⟩
    exact orbit_encode 3 2 (by intro j hj; interval_cases j <;> norm_num [Function.iterate_succ_apply'])
  · refine ⟨4, 5419, ?_, advance_5419⟩
    exact orbit_encode 4 1 (by intro j hj; interval_cases j <;> norm_num [Function.iterate_succ_apply'])

/-- For each larger length, some residue forces the next term to be divisible by a prime
while leaving all preceding terms nonzero modulo that prime. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ q r : ℕ, q.Prime ∧
    q ∣ (3 * (fun t : ℕ => t * (t + 1))^[k + 1] r + 1) ∧
    ∀ j < k, ¬ q ∣ (3 * (fun t : ℕ => t * (t + 1))^[j + 1] r + 1)

/-- A locally admissible prime tuple from the iterates has a simultaneous prime value on
its prescribed residue class at a seed beyond the modulus. -/
def H2 : Prop :=
  ∀ k q r : ℕ, 5 ≤ k → q.Prime →
    (∀ p : ℕ, p.Prime → ∃ s : ℕ, s ≡ r [MOD q] ∧
      ∀ j < k, ¬ p ∣ (3 * (fun t : ℕ => t * (t + 1))^[j + 1] s + 1)) →
    ∃ t : ℕ, q < t ∧ t ≡ r [MOD q] ∧
      ∀ j < k, (3 * (fun t : ℕ => t * (t + 1))^[j + 1] t + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401383.main := by
  intro separation prime_tuple k
  by_cases hk : k < 5
  · exact short_orbit k hk
  have hk' : 5 ≤ k := by omega
  obtain ⟨q, r, hq, hend, hstart⟩ := separation k hk'
  have admissible : ∀ p : ℕ, p.Prime → ∃ s : ℕ, s ≡ r [MOD q] ∧
      ∀ j < k, ¬ p ∣ (3 * (fun x : ℕ => x * (x + 1))^[j + 1] s + 1) := by
    intro p hp
    by_cases he : p = q
    · subst p
      exact ⟨r, Nat.ModEq.refl r, hstart⟩
    · have hcop : q.Coprime p := (Nat.coprime_primes hq hp).2 (Ne.symm he)
      obtain ⟨s, hsr, hs0⟩ := Nat.chineseRemainder hcop r 0
      refine ⟨s, hsr, fun j _ hd => ?_⟩
      have h := iterate_modEq hs0 (j + 1)
      rw [iterate_zero] at h
      have h1 : p ∣ 1 := Nat.modEq_zero_iff_dvd.1 (h.symm.trans (Nat.modEq_zero_iff_dvd.2 hd))
      exact hp.ne_one (Nat.dvd_one.mp h1)
  obtain ⟨t, ht, htr, hprimes⟩ := prime_tuple k q r hk' hq admissible
  refine ⟨3 * t + 1, 3 * (fun x : ℕ => x * (x + 1))^[k] t + 1, orbit_encode k t hprimes, ?_⟩
  have hd : q ∣ (3 * (fun x : ℕ => x * (x + 1))^[k + 1] t + 1) :=
    Nat.modEq_zero_iff_dvd.1 ((iterate_modEq htr (k + 1)).trans (Nat.modEq_zero_iff_dvd.2 hend))
  have hlarge : q < 3 * (fun x : ℕ => x * (x + 1))^[k + 1] t + 1 := by
    have hle := seed_le_iterate (k + 1) t
    omega
  have hnp : ¬ (3 * (fun x : ℕ => x * (x + 1))^[k + 1] t + 1).Prime := by
    intro hprime
    rcases (Nat.dvd_prime hprime).1 hd with h | h
    · exact hq.ne_one h
    · exact (ne_of_lt hlarge) h
  rw [Function.iterate_succ_apply'] at hnp
  rw [advance_encode, if_neg hnp]

end OMA.R_oeis_a401383_R1
