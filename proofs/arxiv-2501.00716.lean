import OMAStatements.S_arxiv_2501_00716
import Mathlib

open Polynomial OMA.S_arxiv_2501_00716 in

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_00716.main := by
  have hc0 : ∀ k, (hxi 0).coeff k = (if 1 = k then 1 else 0) - (if k = 0 then 1 else 0) := by
    intro k
    show (X - 1 : ℤ[X]).coeff k = _
    rw [coeff_sub, coeff_X, coeff_one]
  have he : ∀ n, hxi (n+1) = X^3 * derivative (hxi n) - X^2 * derivative (hxi n) := by
    intro n
    show X ^ 2 * (X - 1) * derivative (hxi n) = _
    ring
  have hcoef : ∀ n k, (hxi (n+1)).coeff k
      = (if 3 ≤ k then (derivative (hxi n)).coeff (k - 3) else 0)
        - (if 2 ≤ k then (derivative (hxi n)).coeff (k - 2) else 0) := by
    intro n k
    rw [he, coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul']
  have hlow0 : ∀ n, (hxi (n+1)).coeff 0 = 0 := by
    intro n
    rw [hcoef]
    simp
  have hlow1 : ∀ n, (hxi (n+1)).coeff 1 = 0 := by
    intro n
    rw [hcoef]
    simp
  have hlow2 : ∀ n, (hxi (n+1)).coeff 2 = -(hxi n).coeff 1 := by
    intro n
    rw [hcoef]
    simp [coeff_derivative]
  have hrec : ∀ n k, (hxi (n+1)).coeff (k+3)
      = ((k:ℤ)+1) * (hxi n).coeff (k+1) - ((k:ℤ)+2) * (hxi n).coeff (k+2) := by
    intro n k
    rw [hcoef, if_pos (show 3 ≤ k + 3 by omega), if_pos (show 2 ≤ k + 3 by omega),
      show k + 3 - 3 = k from by omega, show k + 3 - 2 = k + 1 from by omega,
      coeff_derivative, coeff_derivative, show k + 1 + 1 = k + 2 from rfl]
    push_cast
    ring
  have hV : ∀ n k, k ≤ n + 1 → (hxi (n+1)).coeff k = 0 := by
    intro n
    induction n with
    | zero =>
      intro k hk
      match k, hk with
      | 0, _ => exact hlow0 0
      | 1, _ => exact hlow1 0
      | j + 2, hj => exact absurd hj (by omega)
    | succ n ih =>
      intro k hk
      match k, hk with
      | 0, _ => exact hlow0 _
      | 1, _ => exact hlow1 _
      | 2, _ => rw [hlow2, ih 1 (by omega), neg_zero]
      | j + 3, hj =>
        rw [hrec, ih (j+1) (by omega), ih (j+2) (by omega)]
        ring
  have h4 : ∀ n, (hxi (n+1)).coeff (n+2) = (-1)^(n+1) * ((n+1).factorial : ℤ) := by
    intro n
    induction n with
    | zero =>
      show (hxi 1).coeff 2 = _
      rw [hlow2 0, hc0]
      simp
    | succ n ih =>
      have hr : (hxi (n+2)).coeff (n+3)
          = ((n:ℤ)+1) * (hxi (n+1)).coeff (n+1) - ((n:ℤ)+2) * (hxi (n+1)).coeff (n+2) :=
        hrec (n+1) n
      have hf : ((n+2).factorial : ℤ) = ((n:ℤ)+2) * ((n+1).factorial : ℤ) := by
        rw [show n + 2 = (n + 1) + 1 from rfl, Nat.factorial_succ (n+1)]
        push_cast
        ring
      show (hxi (n+2)).coeff (n+3) = (-1)^(n+2) * ((n+2).factorial : ℤ)
      rw [hr, hV n (n+1) le_rfl, ih, hf]
      ring
  have hU : ∀ n k, 2 * n + 1 < k → (hxi n).coeff k = 0 := by
    intro n
    induction n with
    | zero =>
      intro k hk
      rw [hc0, if_neg (show ¬ (1 = k) by omega), if_neg (show ¬ (k = 0) by omega), sub_zero]
    | succ n ih =>
      intro k hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
      rw [hrec, ih (j+1) (by omega), ih (j+2) (by omega)]
      ring
  have hdf : ∀ n, (2*n+1).doubleFactorial = (2*n+1) * (2*n-1).doubleFactorial := by
    intro n
    cases n with
    | zero => rfl
    | succ m =>
      have e1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by ring
      have e2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [e2, e1, Nat.doubleFactorial_add_two]
  have hL : ∀ n, (hxi n).coeff (2*n+1) = ((2*n-1).doubleFactorial : ℤ) := by
    intro n
    induction n with
    | zero =>
      show (hxi 0).coeff 1 = (((0:ℕ).doubleFactorial : ℕ) : ℤ)
      rw [hc0]
      simp [Nat.doubleFactorial]
    | succ n ih =>
      have hr := hrec n (2*n)
      rw [ih, hU n (2*n+2) (by omega)] at hr
      have i1 : 2 * (n + 1) + 1 = 2 * n + 3 := by ring
      have i2 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
      rw [i1, i2, hr, hdf n]
      push_cast
      ring
  have h3 : ∀ n, 3 * (hxi (n+1)).coeff (2*(n+1)) = -((2*(n+1)+1).doubleFactorial : ℤ) := by
    intro n
    induction n with
    | zero =>
      have d3 : (3:ℕ).doubleFactorial = 3 := rfl
      show 3 * (hxi 1).coeff 2 = -(((3:ℕ).doubleFactorial : ℕ) : ℤ)
      rw [hlow2 0, hc0, d3]
      simp
    | succ n ih =>
      have hr := hrec (n+1) (2*n+1)
      have j1 : 2 * n + 1 + 1 = 2 * (n + 1) := by ring
      have j2 : 2 * n + 1 + 2 = 2 * (n + 1) + 1 := by ring
      have j3 : 2 * n + 1 + 3 = 2 * (n + 1 + 1) := by ring
      rw [j1, j2, j3, hL (n+1)] at hr
      have d1 := hdf (n+1)
      have d2 := hdf (n+1+1)
      have i4 : 2 * (n + 1 + 1) - 1 = 2 * (n + 1) + 1 := by omega
      rw [i4] at d2
      rw [hr, d2, d1]
      rw [d1] at ih
      push_cast at ih ⊢
      linear_combination (2 * (n:ℤ) + 2) * ih
  have h6 : ∀ j : ℕ, (hxi (j+2)).coeff (j+4)
      = -((((j+2 : ℕ) : ℤ) + 1) * (hxi (j+1)).coeff (j+3)
          + (-1)^(j+2) * ((j+2).factorial : ℤ)) := by
    intro j
    have hr := hrec (j+1) (j+1)
    have j1 : j + 1 + 1 = j + 2 := rfl
    have j2 : j + 1 + 2 = j + 3 := rfl
    have j3 : j + 1 + 3 = j + 4 := rfl
    rw [j1, j2, j3, h4 j] at hr
    have hf : ((j+2).factorial : ℤ) = ((j:ℤ)+2) * ((j+1).factorial : ℤ) := by
      rw [show j + 2 = (j + 1) + 1 from rfl, Nat.factorial_succ (j+1)]
      push_cast
      ring
    rw [hr, hf]
    push_cast
    ring
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨?_, hL (m+1), h3 m, h4 m, fun k hk => hV m k hk, ?_⟩
  · apply le_antisymm
    · exact natDegree_le_iff_coeff_eq_zero.mpr (fun N hN => hU (m+1) N hN)
    · apply le_natDegree_of_ne_zero
      rw [hL (m+1)]
      exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  · intro h2
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    exact h6 j
