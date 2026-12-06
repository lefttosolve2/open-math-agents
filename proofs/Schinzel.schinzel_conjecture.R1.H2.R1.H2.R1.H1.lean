import OMAReductions.R_Schinzel_schinzel_conjecture_R1_H2_R1_H2_R1

/-!
# Proof of `OMA.R_Schinzel_schinzel_conjecture_R1_H2_R1_H2_R1.H1`

Reduces the Bunyakovsky and Schinzel conditions to residue-normalized admissibility witnesses
in `[0, p)`, derives a uniform positivity threshold via leading-term dominance, and lifts
arbitrarily large positive prime evaluations to infinitude of the target set.
-/

open Polynomial

private lemma exists_pos_tail (f : ℤ[X]) (hdeg : 1 ≤ f.natDegree) (hlc : 0 < f.leadingCoeff) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n → 0 < f.eval (n : ℤ) := by
  let d := f.natDegree
  let S : ℕ := ∑ i ∈ Finset.range d, (f.coeff i).natAbs
  refine ⟨S + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnz : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn1
  have hpow_pos : (0 : ℤ) < (n : ℤ) ^ (d - 1) := by positivity
  have hsum_bound :
      -(∑ i ∈ Finset.range d, f.coeff i * (n : ℤ) ^ i) ≤ (S : ℤ) * (n : ℤ) ^ (d - 1) := by
    rw [← Finset.sum_neg_distrib]
    have hS_cast : (S : ℤ) * (n : ℤ) ^ (d - 1) =
        ∑ i ∈ Finset.range d, ((f.coeff i).natAbs : ℤ) * (n : ℤ) ^ (d - 1) := by
      simp [S, Finset.sum_mul]
    rw [hS_cast]
    apply Finset.sum_le_sum
    intro i hi
    have hid : i ≤ d - 1 := by
      have : i < d := Finset.mem_range.mp hi
      omega
    have hpow_le : (n : ℤ) ^ i ≤ (n : ℤ) ^ (d - 1) :=
      pow_le_pow_right₀ hnz hid
    have hneg_le : -(f.coeff i) ≤ ((f.coeff i).natAbs : ℤ) := by
      rw [Int.natCast_natAbs]
      exact neg_le_abs (f.coeff i)
    have hpi_nonneg : (0 : ℤ) ≤ (n : ℤ) ^ i := by positivity
    calc
      -(f.coeff i * (n : ℤ) ^ i) = -(f.coeff i) * (n : ℤ) ^ i := by ring
      _ ≤ ((f.coeff i).natAbs : ℤ) * (n : ℤ) ^ i :=
        mul_le_mul_of_nonneg_right hneg_le hpi_nonneg
      _ ≤ ((f.coeff i).natAbs : ℤ) * (n : ℤ) ^ (d - 1) :=
        mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
  have hS_lt : (S : ℤ) * (n : ℤ) ^ (d - 1) < (n : ℤ) ^ d := by
    have hSn : (S : ℤ) < (n : ℤ) := by exact_mod_cast (show S < n by omega)
    have hpow_eq : (n : ℤ) * (n : ℤ) ^ (d - 1) = (n : ℤ) ^ d := by
      rw [← pow_succ', Nat.sub_add_cancel hdeg]
    rw [← hpow_eq]
    exact mul_lt_mul_of_pos_right hSn hpow_pos
  have hlc_ge : (1 : ℤ) ≤ f.leadingCoeff := by omega
  have hlead_ge : (n : ℤ) ^ d ≤ f.leadingCoeff * (n : ℤ) ^ d := by
    have hpow_d_nonneg : (0 : ℤ) ≤ (n : ℤ) ^ d := by positivity
    simpa using mul_le_mul_of_nonneg_right hlc_ge hpow_d_nonneg
  have heval : f.eval (n : ℤ) =
      (∑ i ∈ Finset.range d, f.coeff i * (n : ℤ) ^ i) + f.leadingCoeff * (n : ℤ) ^ d := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
    rfl
  linarith

theorem OMA.solution : OMA.R_Schinzel_schinzel_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro h fs hB hS hcard
  have hB' : ∀ f ∈ fs, 1 ≤ f.natDegree ∧ Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    obtain ⟨hdeg, hirr, hlc⟩ := hB f hf
    refine ⟨?_, hirr, hlc⟩
    rw [Polynomial.degree_eq_natDegree hirr.ne_zero] at hdeg
    exact_mod_cast hdeg
  have hS' : ∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ f ∈ fs, ¬ (p : ℤ) ∣ f.eval (r : ℤ) := by
    intro p hp
    obtain ⟨n, hn⟩ := hS p hp
    refine ⟨n % p, Nat.mod_lt n hp.pos, ?_⟩
    intro f hf hdvd_r
    apply hn f hf
    have hmod : (p : ℤ) ∣ (n : ℤ) - ((n % p : ℕ) : ℤ) := by
      refine ⟨(n / p : ℕ), ?_⟩
      have hdiv := Nat.div_add_mod n p
      omega
    have heval_sub : (p : ℤ) ∣ f.eval (n : ℤ) - f.eval ((n % p : ℕ) : ℤ) :=
      dvd_trans hmod (Polynomial.sub_dvd_eval_sub (n : ℤ) ((n % p : ℕ) : ℤ) f)
    have hsum := dvd_add heval_sub hdvd_r
    simpa [sub_add_cancel] using hsum
  have hpos : ∃ M : ℕ, ∀ f ∈ fs, ∀ n : ℕ, M ≤ n → 0 < f.eval (n : ℤ) := by
    have haux : ∀ s : Finset ℤ[X],
        (∀ f ∈ s, 1 ≤ f.natDegree ∧ Irreducible f ∧ 0 < f.leadingCoeff) →
        ∃ M : ℕ, ∀ f ∈ s, ∀ n : ℕ, M ≤ n → 0 < f.eval (n : ℤ) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨0, fun _ hf => False.elim (Finset.notMem_empty _ hf)⟩
      | @insert f s _ ih =>
        intro hs
        have hBf := hs f (Finset.mem_insert_self f s)
        obtain ⟨M₁, hM₁⟩ := exists_pos_tail f hBf.1 hBf.2.2
        obtain ⟨M₂, hM₂⟩ := ih (fun g hg => hs g (Finset.mem_insert_of_mem hg))
        refine ⟨max M₁ M₂, fun g hg n hn => ?_⟩
        rcases Finset.mem_insert.mp hg with rfl | hgs
        · exact hM₁ n (le_trans (le_max_left M₁ M₂) hn)
        · exact hM₂ g hgs n (le_trans (le_max_right M₁ M₂) hn)
    exact haux fs hB'
  have hinf := h fs hB' hS' hcard hpos
  rw [Set.infinite_coe_iff]
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn_ge, hprimes⟩ := hinf (N + 1)
  refine ⟨n, ?_, by omega⟩
  intro f hf
  obtain ⟨p, hp, hfeq⟩ := hprimes f hf
  rw [hfeq, Int.natAbs_natCast]
  exact hp
