import OMAReductions.R_mo_453695_R1

-- Step mo-453695.R1.H2: hypothesis H2 of reduction mo-453695.R1
-- Credit: @moopmopper
-- H2 := ∀ L, Satisfies L → ∀ n, (∑ j ∈ range (n+1), L n j) = catalan (n+1)
-- Proof. Write a n m for the coefficient of x^n in C^m, C the Catalan series. As in step H1
-- (same lemmas, repeated here so that the file stands alone), L (n+j) j = a n (j+1). The defining
-- recurrence at j = 0 reads L (n+1) 0 = sum_{p<=n} C(p+1, p+1) L n p, i.e. the n-th row sum is
-- L (n+1) 0 = a (n+1) 1 = catalan (n+1).

namespace OMA.P_mo_453695_R1_H2

open Finset PowerSeries OMA.S_mo_453695

/-- The coefficient of `x^n` in the `m`-th power of the Catalan series. -/
noncomputable def a (n m : ℕ) : ℤ := PowerSeries.coeff n (catalanInt ^ m)

theorem catalan_eq : catalanInt = 1 + X * catalanInt ^ 2 := by
  have h2 : PowerSeries.map (Nat.castRingHom ℤ) (catalanSeries ^ 2 * X + 1)
      = PowerSeries.map (Nat.castRingHom ℤ) catalanSeries := by
    rw [catalanSeries_sq_mul_X_add_one]
  simp only [map_add, map_mul, map_pow, map_one, PowerSeries.map_X] at h2
  have h3 : catalanInt ^ 2 * X + 1 = catalanInt := h2
  calc catalanInt = catalanInt ^ 2 * X + 1 := h3.symm
    _ = 1 + X * catalanInt ^ 2 := by ring

theorem const_one : PowerSeries.constantCoeff catalanInt = 1 := by
  have h := congrArg PowerSeries.constantCoeff catalan_eq
  simp only [map_add, map_one, map_mul, PowerSeries.constantCoeff_X, zero_mul, add_zero] at h
  exact h

theorem a_zero (m : ℕ) : a 0 m = 1 := by
  unfold a
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, const_one, one_pow]

theorem a_succ_zero (n : ℕ) : a (n + 1) 0 = 0 := by
  unfold a
  rw [pow_zero, PowerSeries.coeff_one]
  simp

theorem a_rec (n m : ℕ) : a (n + 1) (m + 1) = a (n + 1) m + a n (m + 1 + 1) := by
  have hp : catalanInt ^ (m + 1) = catalanInt ^ m + X * catalanInt ^ (m + 1 + 1) := by
    calc catalanInt ^ (m + 1) = catalanInt ^ m * catalanInt := pow_succ _ _
      _ = catalanInt ^ m * (1 + X * catalanInt ^ 2) :=
        congrArg (fun t => catalanInt ^ m * t) catalan_eq
      _ = catalanInt ^ m + X * catalanInt ^ (m + 1 + 1) := by ring
  unfold a
  rw [hp, map_add, PowerSeries.coeff_succ_X_mul]

theorem hockey : ∀ n k : ℕ, a n (k + 1) = ∑ p ∈ range (n + 1), a (n - p) (k + p) := by
  intro n
  induction n with
  | zero =>
    intro k
    simp [a_zero]
  | succ n ih =>
    intro k
    rw [a_rec, ih (k + 1), Finset.sum_range_succ' _ (n + 1)]
    have hs : ∑ p ∈ range (n + 1), a (n + 1 - (p + 1)) (k + (p + 1))
        = ∑ p ∈ range (n + 1), a (n - p) (k + 1 + p) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Nat.add_sub_add_right, show k + (p + 1) = k + 1 + p by omega]
    rw [hs]
    simp only [Nat.sub_zero, Nat.add_zero]
    ring

theorem R_eq : ∀ j n k : ℕ,
    ∑ p ∈ range (n + 1), ((j + p).choose p : ℤ) * a (n - p) (p + k) = a n (j + k + 1) := by
  intro j
  induction j with
  | zero =>
    intro n k
    rw [show 0 + k + 1 = k + 1 by omega, hockey n k]
    apply Finset.sum_congr rfl
    intro p _
    rw [Nat.zero_add, Nat.choose_self, Nat.cast_one, one_mul, Nat.add_comm p k]
  | succ j ihj =>
    intro n
    induction n with
    | zero =>
      intro k
      simp [a_zero]
    | succ n ihn =>
      intro k
      rw [Finset.sum_range_succ' _ (n + 1)]
      have h1 : ∑ p ∈ range (n + 1),
            ((j + 1 + (p + 1)).choose (p + 1) : ℤ) * a (n + 1 - (p + 1)) (p + 1 + k)
          = ∑ p ∈ range (n + 1), ((j + 1 + p).choose p : ℤ) * a (n - p) (p + (k + 1))
            + ∑ p ∈ range (n + 1),
                ((j + (p + 1)).choose (p + 1) : ℤ) * a (n + 1 - (p + 1)) (p + 1 + k) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p _
        have hc : (j + 1 + (p + 1)).choose (p + 1)
            = (j + 1 + p).choose p + (j + (p + 1)).choose (p + 1) := by
          have e1 : j + 1 + (p + 1) = (j + 1 + p) + 1 := by omega
          have e2 : j + (p + 1) = j + 1 + p := by omega
          rw [e1, e2, Nat.choose_succ_succ']
        rw [hc, Nat.add_sub_add_right, show p + 1 + k = p + (k + 1) by omega]
        push_cast
        ring
      have hA : ∑ p ∈ range (n + 1), ((j + 1 + p).choose p : ℤ) * a (n - p) (p + (k + 1))
          = a n (j + 1 + (k + 1) + 1) := ihn (k + 1)
      have hB : ∑ p ∈ range (n + 1),
            ((j + (p + 1)).choose (p + 1) : ℤ) * a (n + 1 - (p + 1)) (p + 1 + k)
          + ((j + 0).choose 0 : ℤ) * a (n + 1 - 0) (0 + k) = a (n + 1) (j + k + 1) := by
        have h := ihj (n + 1) k
        rw [Finset.sum_range_succ' _ (n + 1)] at h
        exact h
      have hrec := a_rec n (j + k + 1)
      have e0 : ((j + 1 + 0).choose 0 : ℤ) = ((j + 0).choose 0 : ℤ) := by simp
      rw [h1, hA, e0, show j + 1 + k + 1 = j + k + 1 + 1 by omega, hrec,
        show j + 1 + (k + 1) + 1 = j + k + 1 + 1 + 1 by omega]
      linarith [hB]

theorem S_eq (n j : ℕ) :
    ∑ p ∈ range (n + 1), ((j + p + 1).choose (p + 1) : ℤ) * a (n - p) (p + 1)
      = a (n + 1) (j + 1) := by
  have h := R_eq j (n + 1) 0
  simp only [Nat.add_zero] at h
  rw [Finset.sum_range_succ' _ (n + 1)] at h
  have h0 : a (n + 1 - 0) 0 = 0 := a_succ_zero n
  rw [h0, mul_zero, add_zero] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro p _
  rw [Nat.add_sub_add_right, Nat.add_assoc]

end OMA.P_mo_453695_R1_H2

open OMA.P_mo_453695_R1_H2 OMA.S_mo_453695 Finset in
theorem OMA.solution : OMA.R_mo_453695_R1.H2 := by
  intro L hL
  obtain ⟨hdiag, hrec⟩ := hL
  have key : ∀ n : ℕ, ∀ j : ℕ, (L (n + j) j : ℤ) = a n (j + 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro j
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        rw [Nat.zero_add, hdiag j, a_zero]
        norm_num
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [show m + 1 + j = m + j + 1 by omega, hrec m j, ← S_eq m j]
        push_cast
        apply Finset.sum_congr rfl
        intro p hp
        have hpm : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        have hLp : (L m p : ℤ) = a (m - p) (p + 1) := by
          have h := ih (m - p) (by omega) p
          rwa [Nat.sub_add_cancel hpm] at h
        rw [hLp]
  intro n
  have h1 : L (n + 1) 0 = ∑ p ∈ range (n + 1), (0 + p + 1).choose (p + 1) * L n p := hrec n 0
  have h4 : ∑ j ∈ range (n + 1), L n j = L (n + 1) 0 := by
    rw [h1]
    apply Finset.sum_congr rfl
    intro p _
    rw [Nat.zero_add, Nat.choose_self, one_mul]
  have h2 : (L (n + 1) 0 : ℤ) = a (n + 1) (0 + 1) := key (n + 1) 0
  have h3 : a (n + 1) (0 + 1) = (catalan (n + 1) : ℤ) := by
    unfold a
    rw [zero_add, pow_one]
    unfold catalanInt
    rw [PowerSeries.coeff_map, PowerSeries.catalanSeries_coeff]
    simp
  rw [h4]
  have h5 : (L (n + 1) 0 : ℤ) = (catalan (n + 1) : ℤ) := h2.trans h3
  exact_mod_cast h5
