import OMAReductions.R_oeis_a161942_R2

/-!
For each odd nonsquare between 3 and 65535, certify strict descent in one or
 two steps. For larger survivors, isolate power-of-two multiperfect numbers
 and two-cycles from the case where both iterates exceed the initial value.
-/

namespace OMA.R_oeis_a161942_R2_H2_R1

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma
open OMA.S_oeis_a161942 (a)

private def sigmaFast (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    let ps := n.primeFactorsList
    ∏ p ∈ ps.toFinset, ∑ i ∈ range (ps.count p + 1), p ^ i

private theorem sigmaFast_eq (n : ℕ) : sigmaFast n = σ 1 n := by
  by_cases h : n = 0
  · simp [h, sigmaFast]
  · simp only [sigmaFast, if_neg h, Nat.toFinset_factors, Nat.primeFactorsList_count_eq]
    rw [sigma_one_apply, Nat.sum_divisors h]

private def strip : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => if n % 2 = 0 then strip k (n / 2) else n

private theorem strip_eq {k n : ℕ} (h : n < 2 ^ k) : strip k n = ordCompl[2] n := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [strip, hn]
  | succ k ih =>
    by_cases hn : n % 2 = 0
    · have hdiv : 2 ∣ n := Nat.dvd_of_mod_eq_zero hn
      have hh : n / 2 < 2 ^ k := by rw [pow_succ] at h; omega
      have htwo : ordCompl[2] 2 = 1 := by
        simpa only [pow_one] using (Nat.ordCompl_self_pow (k := 1) Nat.prime_two)
      rw [strip, if_pos hn, ih hh]
      calc
        ordCompl[2] (n / 2) = ordCompl[2] (2 * (n / 2)) := by
          rw [Nat.ordCompl_mul, htwo, one_mul]
        _ = ordCompl[2] n := by rw [Nat.mul_div_cancel' hdiv]
    · have hnot : ¬ 2 ∣ n := fun hd => hn (Nat.mod_eq_zero_of_dvd hd)
      simp [strip, hn, Nat.factorization_eq_zero_of_not_dvd hnot]

private def fast (n : ℕ) : ℕ :=
  let s := sigmaFast n
  strip (s.log2 + 1) s

private theorem fast_eq (n : ℕ) : fast n = a n := by
  rw [fast, strip_eq (Nat.lt_log2_self (n := sigmaFast n)), sigmaFast_eq]
  rfl

private def checkedAt (k : ℕ) : Bool :=
  let n := 2 * k + 1
  decide (n.sqrt ^ 2 = n) || decide (fast n < n) || decide (fast (fast n) < n)

private def block (j : ℕ) : Bool := (List.range' (256 * j) 256).all checkedAt

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem block_true (j : ℕ) (hj : j < 128) : block j = true := by
  interval_cases j <;> decide +kernel

private theorem small_descends {m : ℕ} (hod : Odd m) (hn : m ≤ 65535)
    (hsq : ¬ IsSquare m) : a m < m ∨ a (a m) < m := by
  obtain ⟨k, hk⟩ := hod
  have hk' : m = 2 * k + 1 := by omega
  have hu : k < 32768 := by omega
  have hmem : k ∈ List.range' (256 * (k / 256)) 256 := List.mem_range'_1.mpr (by omega)
  have h := List.all_eq_true.mp (block_true (k / 256) (by omega)) k hmem
  simp only [checkedAt, ← hk', fast_eq, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (hs | h) | h
  · exact (hsq ⟨m.sqrt, by simpa only [pow_two] using hs.symm⟩).elim
  · exact Or.inl h
  · exact Or.inr h

private theorem sigma_self_lt {m : ℕ} (hm : 1 < m) : m < σ 1 m := by
  have hd : ({1, m} : Finset ℕ) ⊆ m.divisors := by
    intro d h
    rcases mem_insert.mp h with rfl | h
    · exact Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩
    · have h' := mem_singleton.mp h
      subst d
      exact Nat.mem_divisors.mpr ⟨dvd_refl m, by omega⟩
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => d) hd (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simp; omega), sum_singleton, ← sigma_one_apply] at hh
  omega

/-- Large odd nonsquares cannot be power-of-two multiperfect numbers. -/
def H1 : Prop := ∀ m e : ℕ, 65535 < m → Odd m → ¬ IsSquare m → 0 < e →
  σ 1 m ≠ 2 ^ e * m

/-- A genuine two-cycle cannot start with a large odd nonsquare and an increase. -/
def H2 : Prop := ∀ m : ℕ, 65535 < m → Odd m → ¬ IsSquare m → m < a m → a (a m) ≠ m

/-- The remaining large starts after both iterates strictly exceed the start. -/
def H3 : Prop := ∀ m : ℕ, 65535 < m → Odd m → ¬ IsSquare m →
  m < a m → m < a (a m) → ∃ k, a^[k] m < m

theorem main : H1 → H2 → H3 → OMA.R_oeis_a161942_R2.H2 := by
  intro fixed cycles surviving m hm hod hsq hfirst hsecond
  by_cases hsmall : m ≤ 65535
  · rcases small_descends hod hsmall hsq with h | h <;> omega
  have heq : m ≠ a m := by
    intro he
    let e := (σ 1 m).factorization 2
    have hs := Nat.ordProj_mul_ordCompl_eq_self (σ 1 m) 2
    change 2 ^ e * a m = σ 1 m at hs
    rw [← he] at hs
    have he0 : 0 < e := by
      by_contra! hh
      have hz : e = 0 := by omega
      simp [hz] at hs
      exact (sigma_self_lt hm).ne hs
    exact fixed m e (by omega) hod hsq he0 hs.symm
  have hf : m < a m := lt_of_le_of_ne hfirst heq
  have hd : m < a (a m) := lt_of_le_of_ne hsecond (Ne.symm (cycles m (by omega) hod hsq hf))
  exact surviving m (by omega) hod hsq hf hd

end OMA.R_oeis_a161942_R2_H2_R1
