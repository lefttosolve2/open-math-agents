import OMAStatements.S_arxiv_1907_10868
import Mathlib

open OMA.S_arxiv_1907_10868 in

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_10868.main := by
  have hm0 : m 0 = 1 := m.eq_1
  have hm : ∀ j, m (j+1) = ∏ l : Fin (j + 1), (2 * m (l : ℕ) ^ 4 + 1) := by
    intro j
    exact m.eq_2 j
  have hodd : ∀ j, Odd (m j) := by
    intro j
    cases j with
    | zero =>
      rw [hm0]
      exact odd_one
    | succ j =>
      rw [hm j]
      apply Finset.prod_induction _ (fun n => Odd n) (fun a b ha hb => ha.mul hb) odd_one
      intro l _
      exact ⟨m (l : ℕ) ^ 4, by ring⟩
  have hmod : ∀ j, (2 * m j ^ 4 + 1) % 4 = 3 := by
    intro j
    obtain ⟨r, hr⟩ := (hodd j).pow (n := 4)
    rw [hr]
    omega
  have hsq : ∀ a : ℕ, a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
    intro a
    have h : a % 4 < 4 := Nat.mod_lt _ (by norm_num)
    rw [Nat.pow_mod]
    interval_cases (a % 4) <;> decide
  have hL3 : ∀ N : ℕ, N % 4 = 3 → ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ Odd (padicValNat q N) := by
    intro N hN
    by_contra hcon
    have hall : ∀ q ∈ N.primeFactors, q % 4 = 3 → Even (padicValNat q N) := by
      intro q hq hq3
      by_contra hne
      exact hcon ⟨q, (Nat.mem_primeFactors.mp hq).1, hq3, Nat.not_even_iff_odd.mp hne⟩
    obtain ⟨x, y, hxy⟩ := Nat.eq_sq_add_sq_iff.mpr hall
    rcases hsq x with h | h <;> rcases hsq y with h' | h' <;> omega
  have hG : ∀ (N q : ℕ), q.Prime → q % 4 = 3 → Odd (padicValNat q N) →
      ¬ ∃ x y : ℚ, x ^ 2 + y ^ 2 = (N : ℚ) := by
    intro N q hq hq3 hv
    rintro ⟨x, y, hxy⟩
    have hfact : Fact q.Prime := ⟨hq⟩
    have hN0 : N ≠ 0 := by
      rintro rfl
      simp at hv
    have hD0 : x.den * y.den ≠ 0 := Nat.mul_ne_zero x.den_nz y.den_nz
    have hZ : (x.num * y.den) ^ 2 + (y.num * x.den) ^ 2
        = (N : ℤ) * ((x.den * y.den : ℕ) : ℤ) ^ 2 := by
      have hx : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
      have hy : (y.num : ℚ) = y * y.den := (Rat.mul_den_eq_num y).symm
      have h : (((x.num * y.den) ^ 2 + (y.num * x.den) ^ 2 : ℤ) : ℚ)
          = (((N : ℤ) * ((x.den * y.den : ℕ) : ℤ) ^ 2 : ℤ) : ℚ) := by
        push_cast
        rw [hx, hy, ← hxy]
        ring
      exact_mod_cast h
    have hNat : N * (x.den * y.den) ^ 2
        = (x.num * y.den).natAbs ^ 2 + (y.num * x.den).natAbs ^ 2 := by
      have hZ' := hZ
      push_cast at hZ'
      have h3 : ((N * (x.den * y.den) ^ 2 : ℕ) : ℤ)
          = (((x.num * y.den).natAbs ^ 2 + (y.num * x.den).natAbs ^ 2 : ℕ) : ℤ) := by
        push_cast
        rw [sq_abs, sq_abs]
        exact hZ'.symm
      exact_mod_cast h3
    have hqN : q ∣ N := dvd_of_one_le_padicValNat (by
      obtain ⟨r, hr⟩ := hv
      omega)
    have hev := (Nat.eq_sq_add_sq_iff.mp ⟨_, _, hNat⟩) q (by
      rw [Nat.mem_primeFactors]
      exact ⟨hq, Dvd.dvd.mul_right hqN _, Nat.mul_ne_zero hN0 (pow_ne_zero 2 hD0)⟩) hq3
    rw [padicValNat.mul hN0 (pow_ne_zero 2 hD0), padicValNat.pow] at hev
    obtain ⟨r, hr⟩ := hv
    obtain ⟨t, ht⟩ := hev
    omega
  have hdvd : ∀ j k, j < k → (2 * m j ^ 4 + 1) ∣ m k := by
    intro j k hjk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [hm k']
    exact Finset.dvd_prod_of_mem (fun l : Fin (k' + 1) => 2 * m (l : ℕ) ^ 4 + 1)
      (Finset.mem_univ (⟨j, by omega⟩ : Fin (k' + 1)))
  have hcop : ∀ j k, j < k → Nat.gcd (2 * m j ^ 4 + 1) (2 * m k ^ 4 + 1) = 1 := by
    intro j k hjk
    have h1 : (2 * m j ^ 4 + 1) ∣ 2 * m k ^ 4 :=
      Dvd.dvd.mul_left (dvd_pow (hdvd j k hjk) (by norm_num)) 2
    have ha : Nat.gcd (2 * m j ^ 4 + 1) (2 * m k ^ 4 + 1) ∣ 2 * m k ^ 4 :=
      (Nat.gcd_dvd_left _ _).trans h1
    have hb : Nat.gcd (2 * m j ^ 4 + 1) (2 * m k ^ 4 + 1) ∣ 2 * m k ^ 4 + 1 :=
      Nat.gcd_dvd_right _ _
    exact Nat.dvd_one.mp ((Nat.dvd_add_right ha).mp hb)
  refine ⟨?_, ?_⟩
  · rintro j ⟨x, y, -, hxy⟩
    obtain ⟨q, hq, hq3, hv⟩ := hL3 _ (hmod j)
    exact hG _ q hq hq3 hv ⟨x, y, hxy⟩
  · rintro j k hjk ⟨x, y, -, hxy⟩
    have hNj : (2 * m j ^ 4 + 1) ≠ 0 := by omega
    have hNk : (2 * m k ^ 4 + 1) ≠ 0 := by omega
    have hg1 : Nat.gcd (2 * m j ^ 4 + 1) (2 * m k ^ 4 + 1) = 1 := by
      rcases Nat.lt_or_gt_of_ne hjk with h | h
      · exact hcop j k h
      · rw [Nat.gcd_comm]
        exact hcop k j h
    obtain ⟨q, hq, hq3, hv⟩ := hL3 _ (hmod j)
    have hfact : Fact q.Prime := ⟨hq⟩
    have hqj : q ∣ 2 * m j ^ 4 + 1 := dvd_of_one_le_padicValNat (by
      obtain ⟨r, hr⟩ := hv
      omega)
    have hqk : ¬ q ∣ 2 * m k ^ 4 + 1 := by
      intro h
      have h2 := Nat.dvd_gcd hqj h
      rw [hg1] at h2
      exact hq.one_lt.ne' (Nat.dvd_one.mp h2)
    have hvk : padicValNat q (2 * m k ^ 4 + 1) = 0 := padicValNat.eq_zero_of_not_dvd hqk
    have hvprod : Odd (padicValNat q ((2 * m j ^ 4 + 1) * (2 * m k ^ 4 + 1))) := by
      rw [padicValNat.mul hNj hNk, hvk, add_zero]
      exact hv
    refine hG _ q hq hq3 hvprod ⟨x * ((2 * m k ^ 4 + 1 : ℕ) : ℚ),
      y * ((2 * m k ^ 4 + 1 : ℕ) : ℚ), ?_⟩
    have hk0 : (((2 * m k ^ 4 + 1 : ℕ)) : ℚ) ≠ 0 := by exact_mod_cast hNk
    rw [mul_pow, mul_pow, ← add_mul, hxy, Nat.cast_mul, pow_two, ← mul_assoc,
      div_mul_cancel₀ _ hk0]
