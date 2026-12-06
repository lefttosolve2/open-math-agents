import OMAStatements.S_mo_165165
import Mathlib

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_165165.main := by
  intro hall
  have hd : 0 < (2 : ℕ) := by norm_num
  let a : Fin 2 → ℝ := ![0, 1]
  have ha : ∀ i, 0 ≤ a i := by
    intro i; fin_cases i <;> simp [a]
  obtain ⟨h, q, hhom, hharm, heval, hsum⟩ := hall 2 1 hd a ha
  have hh0_zero : h 0 = 0 := by
    have hdeg0 : (h 0).IsHomogeneous 0 := by simpa using hhom 0
    have hC : h 0 = C ((h 0).coeff 0) := by
      ext d
      by_cases hd0 : d = 0
      · subst hd0; simp
      · have hne : ∑ i : Fin 2, d i ≠ 0 := by
          intro h0
          apply hd0
          ext i
          have hle : d i ≤ ∑ j : Fin 2, d j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          simp only [Finsupp.zero_apply]
          omega
        have hcd : (h 0).coeff d = 0 := by
          by_contra hc
          exact hne (by simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg0 hc)
        simp [hcd, coeff_C, Ne.symm hd0]
    have hc0 : (h 0).coeff 0 = 0 := by
      have hv := heval 0
      rw [hC, eval_C] at hv
      simpa [a] using hv
    rw [hC, hc0, map_zero]
  let d20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let d11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let d02 : Fin 2 →₀ ℕ := Finsupp.single 1 2
  set c20 : ℝ := (h 1).coeff d20
  set c11 : ℝ := (h 1).coeff d11
  set c02 : ℝ := (h 1).coeff d02
  have hh1_eq : h 1 = C c20 * X 0 ^ 2 + C c11 * X 0 * X 1 + C c02 * X 1 ^ 2 := by
    ext d
    have h20 : (C c20 * X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℝ) = monomial d20 c20 := by
      rw [show (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 = monomial d20 1 by
        simp [d20, X_pow_eq_monomial], C_mul_monomial, mul_one]
    have h11 : (C c11 * X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) ℝ) = monomial d11 c11 := by
      rw [mul_assoc, show (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) * X 1 = monomial d11 1 by
        simp [d11, X, monomial_mul], C_mul_monomial, mul_one]
    have h02 : (C c02 * X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℝ) = monomial d02 c02 := by
      rw [show (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 = monomial d02 1 by
        simp [d02, X_pow_eq_monomial], C_mul_monomial, mul_one]
    rw [h20, h11, h02, coeff_add, coeff_add, coeff_monomial, coeff_monomial, coeff_monomial]
    by_cases hsum2 : d 0 + d 1 = 2
    · have hcases : d = d20 ∨ d = d11 ∨ d = d02 := by
        have h0 : d 0 = 2 ∨ d 0 = 1 ∨ d 0 = 0 := by omega
        rcases h0 with h0 | h0 | h0
        · left; ext i; fin_cases i <;> simp [d20, h0] <;> omega
        · right; left; ext i; fin_cases i <;> simp [d11, h0] <;> omega
        · right; right; ext i; fin_cases i <;> simp [d02, h0] <;> omega
      have hne1 : d20 ≠ d11 := by intro h; have := congrArg (fun f => f 0) h; simp [d20, d11] at this
      have hne2 : d20 ≠ d02 := by intro h; have := congrArg (fun f => f 0) h; simp [d20, d02] at this
      have hne3 : d11 ≠ d02 := by intro h; have := congrArg (fun f => f 0) h; simp [d11, d02] at this
      rcases hcases with rfl | rfl | rfl <;>
        simp [hne1, hne2, hne3, hne1.symm, hne2.symm, hne3.symm, c20, c11, c02]
    · have hc0 : (h 1).coeff d = 0 := by
        by_contra hc
        have hw := hhom 1 hc
        simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] at hw
        omega
      have hne1 : d20 ≠ d := by intro h; subst h; simp [d20] at hsum2
      have hne2 : d11 ≠ d := by intro h; subst h; simp [d11] at hsum2
      have hne3 : d02 ≠ d := by intro h; subst h; simp [d02] at hsum2
      simp [hc0, hne1, hne2, hne3]
  have hlap : 2 * c20 + 2 * c02 = 0 := by
    have hh := hharm 1
    rw [Fin.sum_univ_two, hh1_eq] at hh
    have hpd0 : pderiv (0 : Fin 2) (pderiv (0 : Fin 2)
        (C c20 * X 0 ^ 2 + C c11 * X 0 * X 1 + C c02 * X 1 ^ 2)) = C (2 * c20) := by
      have h1 : pderiv (0 : Fin 2) (C c20 * X 0 ^ 2 + C c11 * X 0 * X 1 + C c02 * X 1 ^ 2) =
          C (2 * c20) * X 0 + C c11 * X 1 := by
        simp [sq, map_ofNat]
        ring
      rw [h1]
      simp
    have hpd1 : pderiv (1 : Fin 2) (pderiv (1 : Fin 2)
        (C c20 * X 0 ^ 2 + C c11 * X 0 * X 1 + C c02 * X 1 ^ 2)) = C (2 * c02) := by
      have h1 : pderiv (1 : Fin 2) (C c20 * X 0 ^ 2 + C c11 * X 0 * X 1 + C c02 * X 1 ^ 2) =
          C c11 * X 0 + C (2 * c02) * X 1 := by
        simp [sq, map_ofNat]
        ring
      rw [h1]
      simp
    rw [hpd0, hpd1, ← map_add] at hh
    have := congrArg (eval (0 : Fin 2 → ℝ)) hh
    simpa using this
  have hc20_eq : c20 = 1 := by
    have hv := heval 1
    rw [hh1_eq] at hv
    simp [a, Pi.single_apply] at hv
    exact hv
  have hc02_eq : c02 = -1 := by linarith
  have hval := congrArg (eval (![0, 1] : Fin 2 → ℝ)) hsum
  have hlhs : eval (![0, 1] : Fin 2 → ℝ)
      (∑ i : Fin 2, (∑ j : Fin 2, (X j : MvPolynomial (Fin 2) ℝ) ^ 2) ^ (1 - i.val) * h i) = -1 := by
    rw [Fin.sum_univ_two, hh0_zero, hh1_eq]
    simp [hc02_eq]
  have hrhs : 0 ≤ eval (![0, 1] : Fin 2 → ℝ) ((q.map fun p => p ^ 2).sum) := by
    rw [map_list_sum]
    apply List.sum_nonneg
    intro r hr
    simp only [List.mem_map] at hr
    rcases hr with ⟨_, ⟨p, _, rfl⟩, rfl⟩
    rw [map_pow]
    exact sq_nonneg _
  linarith
