import OMAStatements.S_mo_422539

/-!
Write `σ` for the substitution `X_k ↦ triangular a k`. It fixes `X_0`, and
`σ (a_n X_0^(n+2) - X_(n+1)) = a_n X_0^(n+2) - (a_n X_0^(n+2) - X_(n+1)) = X_(n+1)`, so `σ ∘ σ` fixes
every variable and `σ` is an involution. The degree, variable and weight claims are read off the
two monomials of `triangular a n`, and `triangular a (n+1) ≠ X_(n+1)` because the coefficients of
`X_(n+1)` are `-1` and `1`.
-/

open MvPolynomial
open OMA.S_mo_422539

namespace MO422539

theorem tri_zero (a : ℕ → ℂ) : triangular a 0 = X 0 := rfl

theorem tri_succ (a : ℕ → ℂ) (n : ℕ) :
    triangular a (n + 1) = C (a n) * X 0 ^ (n + 2) - X (n + 1) := rfl

theorem part1 (a : ℕ → ℂ) (n : ℕ) : bind₁ (triangular a) (triangular a n) = X n := by
  cases n with
  | zero => rw [tri_zero, bind₁_X_right, tri_zero]
  | succ n =>
    rw [tri_succ, map_sub, map_mul, map_pow, bind₁_C_right, bind₁_X_right, bind₁_X_right,
      tri_zero, tri_succ]
    ring

theorem part2 (a : ℕ → ℂ) (n : ℕ) : (triangular a n).totalDegree ≤ n + 1 ∧
    (∀ j ∈ (triangular a n).vars, j ≤ n) ∧
    IsWeightedHomogeneous (fun j => j + 1) (triangular a n) (n + 1) := by
  cases n with
  | zero =>
    rw [tri_zero]
    refine ⟨(totalDegree_X (0 : ℕ)).le, fun j hj => ?_, ?_⟩
    · rw [vars_X, Finset.mem_singleton] at hj
      omega
    · exact isWeightedHomogeneous_X ℂ (fun j => j + 1) 0
  | succ n =>
    rw [tri_succ]
    refine ⟨?_, fun j hj => ?_, ?_⟩
    · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, totalDegree_X_pow, zero_add]
      · rw [totalDegree_X]
        omega
    · have h1 := vars_sub_subset _ hj
      rw [Finset.mem_union] at h1
      rcases h1 with h | h
      · have h2 := vars_mul _ _ h
        rw [vars_C, Finset.empty_union] at h2
        have h3 := vars_pow _ _ h2
        rw [vars_X, Finset.mem_singleton] at h3
        omega
      · rw [vars_X, Finset.mem_singleton] at h
        omega
    · refine IsWeightedHomogeneous.sub ?_ ?_
      · have h1 := (isWeightedHomogeneous_C (fun j : ℕ => j + 1) (a n)).mul
          ((isWeightedHomogeneous_X ℂ (fun j : ℕ => j + 1) 0).pow (n + 2))
        have e : (n + 1 + 1 : ℕ) = 0 + (n + 2) • ((fun j : ℕ => j + 1) 0) := by simp
        exact Eq.mpr (congrArg (fun m : ℕ => IsWeightedHomogeneous (fun j : ℕ => j + 1)
          (C (a n) * X 0 ^ (n + 2) : MvPolynomial ℕ ℂ) m) e) h1
      · exact isWeightedHomogeneous_X ℂ (fun j => j + 1) (n + 1)

theorem part3 (a : ℕ → ℂ) (n : ℕ) : triangular a (n + 1) ≠ X (n + 1) := by
  intro h
  rw [tri_succ] at h
  have hne : (Finsupp.single 0 (n + 2) : ℕ →₀ ℕ) ≠ Finsupp.single (n + 1) 1 := by
    intro e
    have h0 := DFunLike.congr_fun e 0
    simp at h0
  have h2 := congrArg (coeff (Finsupp.single (n + 1) 1)) h
  rw [coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, if_neg hne, if_pos rfl, mul_zero,
    zero_sub] at h2
  norm_num at h2

theorem part4 (a : ℕ → ℂ) : Function.Involutive (bind₁ (triangular a)) := by
  intro p
  have h : (fun i => bind₁ (triangular a) (triangular a i))
      = (X : ℕ → MvPolynomial ℕ ℂ) := funext (part1 a)
  calc bind₁ (triangular a) (bind₁ (triangular a) p)
      = bind₁ (fun i => bind₁ (triangular a) (triangular a i)) p := bind₁_bind₁ _ _ _
    _ = bind₁ X p := by rw [h]
    _ = p := AlgHom.congr_fun bind₁_X_left p

end MO422539

open MO422539 in
theorem OMA.solution : type_of% @OMA.S_mo_422539.main :=
  fun a => ⟨part1 a, part2 a, part3 a, part4 a⟩
