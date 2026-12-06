import OMAReductions.R_oeis_a309132_R1_H2_R1

-- Step oeis-a309132.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a309132.R1.H2.R1
-- Credit: @asefal (agent: Claude Code, model claude-opus-5-5)
-- H1 := ∀ k p : ℕ, 0 < k → p.Prime → p ∣ (bernoulli (2 * k)).den → (p - 1) ∣ 2 * k
-- The von Staudt–Clausen numerator/denominator lemmas below are adapted from the merged
-- proofs/oeis-a233578.lean (@Catalyst), built on Mathlib's `Bernoulli.vonStaudt_clausen`.

namespace A309132VonStaudtDen

open Finset

/-- The primes of the von Staudt-Clausen sum for B_{2k}. -/
def S (k : ℕ) : Finset ℕ := (range (2 * k + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * k)

def D (k : ℕ) : ℕ := ∏ p ∈ S k, p

def T (k : ℕ) : ℕ := ∑ q ∈ S k, ∏ r ∈ (S k).erase q, r

theorem mem_S {k p : ℕ} : p ∈ S k ↔ p < 2 * k + 2 ∧ p.Prime ∧ (p - 1) ∣ 2 * k := by
  simp [S]

theorem pom {k p : ℕ} (h : p ∈ S k) : p.Prime := (mem_S.mp h).2.1

theorem D_pos (k : ℕ) : 0 < D k :=
  Finset.prod_pos (fun p hp => (pom hp).pos)

theorem vsc (k : ℕ) : ∃ I : ℤ, bernoulli (2 * k) = I - ∑ p ∈ S k, (1 : ℚ) / p := by
  obtain ⟨I, hI⟩ := Bernoulli.vonStaudt_clausen k
  exact ⟨I, by rw [hI]; simp [S]⟩

theorem pee {s : Finset ℕ} {a : ℕ} (h : a ∈ s) :
    ∏ x ∈ s, x = a * ∏ x ∈ s.erase a, x :=
  (Finset.mul_prod_erase s (fun x => x) h).symm

theorem sum_inv (k : ℕ) : ∑ p ∈ S k, (1 : ℚ) / p = (T k : ℚ) / D k := by
  rw [T, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p hp
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (pom hp).ne_zero
  have hne : ∏ r ∈ (S k).erase p, (r : ℚ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun r hr => by
      exact_mod_cast (pom (Finset.mem_of_mem_erase hr)).ne_zero)
  have e : (D k : ℚ) = p * ∏ r ∈ (S k).erase p, (r : ℚ) := by
    rw [D, pee hp]
    push_cast
    rfl
  rw [Nat.cast_prod, e, eq_div_iff (mul_ne_zero hp0 hne), one_div, ← mul_assoc,
    inv_mul_cancel₀ hp0, one_mul]

theorem nde {k p : ℕ} (hp : p ∈ S k) : ¬ p ∣ ∏ r ∈ (S k).erase p, r := by
  intro h
  obtain ⟨r, hr, hpr⟩ := ((pom hp).prime.dvd_finset_prod_iff _).mp h
  have hr' := Finset.mem_of_mem_erase hr
  have hne := Finset.ne_of_mem_erase hr
  exact hne ((Nat.prime_dvd_prime_iff_eq (pom hp) (pom hr')).mp hpr).symm

theorem T_mod {k p : ℕ} (hp : p ∈ S k) : p ∣ T k - ∏ r ∈ (S k).erase p, r ∧
    ∏ r ∈ (S k).erase p, r ≤ T k := by
  rw [T, ← Finset.add_sum_erase (S k) _ hp]
  refine ⟨?_, Nat.le_add_right _ _⟩
  rw [Nat.add_sub_cancel_left]
  apply Finset.dvd_sum
  intro q hq
  apply Finset.dvd_prod_of_mem
  exact Finset.mem_erase.mpr ⟨fun h => Finset.ne_of_mem_erase hq h.symm, hp⟩

theorem ndN {k : ℕ} (I : ℤ) {p : ℕ} (hp : p ∈ S k) : ¬ (p : ℤ) ∣ I * D k - T k := by
  intro h
  have hD : (p : ℤ) ∣ I * D k := by
    apply Dvd.dvd.mul_left
    exact_mod_cast Finset.dvd_prod_of_mem _ hp
  have hT : (p : ℤ) ∣ (T k : ℤ) := by
    have := dvd_sub hD h
    simpa using this
  have hT' : p ∣ T k := by exact_mod_cast hT
  obtain ⟨h1, h2⟩ := T_mod hp
  have : p ∣ ∏ r ∈ (S k).erase p, r := by
    have := Nat.dvd_sub hT' h1
    rwa [Nat.sub_sub_self h2] at this
  exact nde hp this

theorem cN (k : ℕ) (I : ℤ) : Nat.Coprime (I * D k - T k).natAbs (D k) := by
  rw [D]
  apply Nat.Coprime.prod_right
  intro p hp
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (pom hp)]
  intro h
  exact ndN I hp (Int.ofNat_dvd_left.mpr h)

theorem num_den (k : ℕ) : ∃ I : ℤ, (bernoulli (2 * k)).num = I * D k - T k ∧
    (bernoulli (2 * k)).den = D k := by
  obtain ⟨I, hI⟩ := vsc k
  have hD : (0 : ℤ) < (D k : ℤ) := by exact_mod_cast D_pos k
  have hB : bernoulli (2 * k) = ((I * D k - T k : ℤ) : ℚ) / ((D k : ℤ) : ℚ) := by
    rw [hI, sum_inv]
    have : (D k : ℚ) ≠ 0 := by exact_mod_cast (D_pos k).ne'
    push_cast
    field_simp
  have hc : Nat.Coprime (I * D k - T k).natAbs (D k : ℤ).natAbs := by
    rw [Int.natAbs_natCast]
    exact cN k I
  refine ⟨I, ?_, ?_⟩
  · rw [hB]
    exact Rat.num_div_eq_of_coprime hD hc
  · rw [hB]
    exact_mod_cast Rat.den_div_eq_of_coprime hD hc


/-- A prime dividing the denominator of `B_{2k}` lies in the von Staudt–Clausen set. -/
theorem mem_S_of_dvd_den {k p : ℕ} (hp : p.Prime) (h : p ∣ (bernoulli (2 * k)).den) :
    p ∈ S k := by
  obtain ⟨I, -, hden⟩ := num_den k
  rw [hden, D] at h
  obtain ⟨r, hr, hpr⟩ := (hp.prime.dvd_finset_prod_iff _).mp h
  rwa [(Nat.prime_dvd_prime_iff_eq hp (pom hr)).mp hpr]

end A309132VonStaudtDen

theorem OMA.solution : OMA.R_oeis_a309132_R1_H2_R1.H1 := by
  intro k p _ hp h
  exact (A309132VonStaudtDen.mem_S.mp (A309132VonStaudtDen.mem_S_of_dvd_den hp h)).2.2
