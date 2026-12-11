import OMAStatements.S_oeis_a218465

-- Reduction oeis-a218465.R1 of A218465.
-- Credit: @para1lel

namespace OMA.R_oeis_a218465_R1

open Polynomial
open OMA.S_oeis_a218465 (S forward backward)

private theorem coeff_S {n i : ℕ} (hi : i ≤ n) : (S n).coeff i = (2 * (n - i) + 1 : ℕ) := by
  unfold S
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single_of_mem (n - i) (Finset.mem_range.mpr (by omega))]
  · simp [show n - (n - i) = i by omega]
  · intro k hk hne
    have hkn := Finset.mem_range.mp hk
    have hn : i ≠ n - k := by omega
    simp [hn]

private theorem degree_S (n : ℕ) : (S n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    simp only [S, finsetSum_coeff, coeff_C_mul_X_pow]
    exact Finset.sum_eq_zero (fun k _ => if_neg (by omega))
  · rw [coeff_S le_rfl]
    simp

private theorem monic_S (n : ℕ) : (S n).Monic := by
  change (S n).coeff (S n).natDegree = 1
  rw [degree_S, coeff_S le_rfl]
  simp

private theorem coeff_zero_S (n : ℕ) : (S n).coeff 0 = (2 * n + 1 : ℕ) := by
  simpa only [Nat.sub_zero] using coeff_S (n := n) (i := 0) (Nat.zero_le n)

private theorem reverse_degree {P : ℤ[X]} (h : P.coeff 0 ≠ 0) : P.reverse.natDegree = P.natDegree := by
  rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr h), Nat.sub_zero]

private theorem reverse_twice {P : ℤ[X]} (h : P.coeff 0 ≠ 0) : P.reverse.reverse = P := by
  unfold reverse at ⊢
  change (P.reflect P.natDegree).reflect P.reverse.natDegree = P
  rw [reverse_degree h, reflect_reflect]

private theorem unit_of_reverse_unit {P : ℤ[X]} (h : P.coeff 0 ≠ 0) (hu : IsUnit P.reverse) :
    IsUnit P := by
  obtain ⟨a, ha, heq⟩ := Polynomial.isUnit_iff.mp hu
  have her := congrArg Polynomial.reverse heq
  rw [reverse_C, reverse_twice h] at her
  exact Polynomial.isUnit_iff.mpr ⟨a, ha, her⟩

private theorem irreducible_reverse {P : ℤ[X]} (hp : Irreducible P) (h : P.coeff 0 ≠ 0) :
    Irreducible P.reverse := by
  refine ⟨fun hu => hp.not_isUnit (unit_of_reverse_unit h hu), ?_⟩
  intro A B hab
  have hcoeff : (A * B).coeff 0 ≠ 0 := by
    rw [← hab, coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr hp.ne_zero
  rw [mul_coeff_zero] at hcoeff
  have heq := congrArg Polynomial.reverse hab
  rw [reverse_twice h, reverse_mul_of_domain] at heq
  exact (hp.isUnit_or_isUnit heq).imp (unit_of_reverse_unit (left_ne_zero_of_mul hcoeff))
    (unit_of_reverse_unit (right_ne_zero_of_mul hcoeff))

private theorem S_eval (n b : ℕ) : (S n).eval (b : ℤ) = (forward n b : ℤ) := by
  simp [S, forward, eval_finsetSum, Nat.cast_sum]

private theorem S_reverse_eq (n : ℕ) : (S n).reverse =
    ∑ k ∈ Finset.range (n + 1), C ((2 * k + 1 : ℕ) : ℤ) * X ^ k := by
  rw [reverse, degree_S, S]
  let refl : ℤ[X] →+ ℤ[X] :=
    ⟨⟨reflect n, reflect_zero⟩, fun a b => reflect_add a b n⟩
  change refl (∑ k ∈ Finset.range (n + 1), C ((2 * k + 1 : ℕ) : ℤ) * X ^ (n - k)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := by simpa using Finset.mem_range.mp hk
  change reflect n (C _ * X ^ (n - k)) = _
  rw [reflect_C_mul_X_pow, revAt_le (by omega), show n - (n - k) = k by omega]

private theorem S_reverse_eval (n b : ℕ) : (S n).reverse.eval (b : ℤ) = (backward n b : ℤ) := by
  simp [S_reverse_eq, backward, eval_finsetSum, Nat.cast_sum]

private theorem odd_sum (n : ℕ) : (∑ k ∈ Finset.range n, (2 * k + 1 : ℤ)) = (n : ℤ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

/-- Either zero or one avoids simultaneous divisibility for each prime. -/
theorem local_admissibility (n p : ℕ) (hp : p.Prime) :
    ∃ x : ℤ, ¬ (p : ℤ) ∣ (S n).eval x ∧ ¬ (p : ℤ) ∣ (S n).reverse.eval x := by
  have hprime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  by_cases hd : (p : ℤ) ∣ (2 * n + 1 : ℤ)
  · have hno : ¬ (p : ℤ) ∣ ((n : ℤ) + 1) ^ 2 := by
      intro hsq
      have h1 : (p : ℤ) ∣ (n : ℤ) + 1 := by
        rw [pow_two] at hsq
        exact (hprime.dvd_mul.mp hsq).elim id id
      have h2 : (p : ℤ) ∣ 2 * ((n : ℤ) + 1) := dvd_mul_of_dvd_right h1 2
      exact hprime.not_dvd_one (by convert dvd_sub h2 hd using 1; ring)
    refine ⟨1, ?_, ?_⟩
    · simpa [S, eval_finsetSum, odd_sum, Nat.cast_succ] using hno
    · simpa [S_reverse_eq, eval_finsetSum, odd_sum, Nat.cast_succ] using hno
  · refine ⟨0, ?_, ?_⟩
    · simpa [← coeff_zero_eq_eval_zero, coeff_zero_S, Nat.cast_add, Nat.cast_mul] using hd
    · simpa [← coeff_zero_eq_eval_zero, coeff_zero_reverse, (monic_S n).leadingCoeff] using hprime.not_dvd_one

/-- Schinzel's prime-values hypothesis for a pair of integer polynomials. -/
def H1 : Prop := ∀ P Q : ℤ[X], Irreducible P → Irreducible Q →
  0 < P.leadingCoeff → 0 < Q.leadingCoeff →
  (∀ p : ℕ, p.Prime → ∃ x : ℤ, ¬ (p : ℤ) ∣ P.eval x ∧ ¬ (p : ℤ) ∣ Q.eval x) →
  Set.Infinite {b : ℕ | (P.eval (b : ℤ)).natAbs.Prime ∧ (Q.eval (b : ℤ)).natAbs.Prime}

/-- An irreducible reduction exists below the stated bound. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n →
  ∃ p : ℕ, ∃ _ : Fact p.Prime, p < (n + 1) * (n + 2) ∧
    Irreducible ((S n).map (Int.castRingHom (ZMod p)))

/-- The rational Galois group is the full symmetric group. -/
def H3 : Prop := ∀ n : ℕ, 1 ≤ n →
  Nonempty (((S n).map (Int.castRingHom ℚ)).Gal ≃* Equiv.Perm (Fin n))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a218465.main := by
  intro h₁ h₂ h₃ n hn
  obtain ⟨p, hp, hbound, hir⟩ := h₂ n hn
  have hP := (monic_S n).irreducible_of_irreducible_map (Int.castRingHom (ZMod p)) _ hir
  have hc : (S n).coeff 0 ≠ 0 := by rw [coeff_zero_S]; positivity
  have hQ := irreducible_reverse hP hc
  have hlead : 0 < (S n).reverse.leadingCoeff := by
    rw [reverse_leadingCoeff, trailingCoeff, natTrailingDegree_eq_zero.mpr (Or.inr hc), coeff_zero_S]
    positivity
  have hinf := h₁ (S n) (S n).reverse hP hQ (by simp [(monic_S n).leadingCoeff]) hlead
    (local_admissibility n)
  refine ⟨?_, ⟨p, hp, hbound, hir⟩, h₃ n hn⟩
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨b, ⟨hf, hb⟩, hlt⟩ := hinf.exists_gt (max N (2 * n + 1))
  rw [S_eval] at hf
  rw [S_reverse_eval] at hb
  exact ⟨b, ⟨lt_of_le_of_lt (le_max_right _ _) hlt, by simpa using hf, by simpa using hb⟩,
    lt_of_le_of_lt (le_max_left _ _) hlt⟩

end OMA.R_oeis_a218465_R1
