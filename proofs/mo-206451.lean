import OMAStatements.S_mo_206451
import Mathlib

open MvPolynomial

private theorem prodDegree (k : ℕ) :
    ((X 1 : MvPolynomial (Fin 3) ℂ) ^ k * X 2).totalDegree = k + 1 := by
  rw [X_pow_eq_monomial, X, monomial_mul, one_mul, totalDegree_monomial _ one_ne_zero,
    Finsupp.sum_add_index]
  · simp [Finsupp.sum_single_index]
  · simp
  · simp

theorem OMA.solution : type_of% @OMA.S_mo_206451.main := by
  intro n hn
  let k := n - 1
  have hk : k + 1 = n := by dsimp [k]; omega
  let P : MvPolynomial (Fin 3) ℂ := X 0 - X 1 ^ k * X 2
  let A : ℂ → Fin 3 → ℂ := fun t => ![0, t, 0]
  let B : ℂ → ℂ → Fin 3 → ℂ := fun a t => ![a ^ k * t, a, t]
  have hB0 (a : ℂ) : B a 0 = A a := by
    funext i
    fin_cases i <;> simp [B, A]
  refine ⟨P, Set.range A, fun a => Set.range (B a), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [P]
    rw [sub_eq_add_neg, totalDegree_add_eq_right_of_totalDegree_lt,
      totalDegree_neg, prodDegree, hk]
    rw [totalDegree_X, totalDegree_neg, prodDegree, hk]
    omega
  · apply (MulEquiv.irreducible_iff (finSuccEquiv ℂ 2)).mp
    change Irreducible (finSuccEquiv ℂ 2 (X 0 - X 1 ^ k * X 2))
    rw [map_sub, map_mul, map_pow, finSuccEquiv_X_zero]
    change Irreducible (Polynomial.X -
      finSuccEquiv ℂ 2 (X (0 : Fin 2).succ) ^ k * finSuccEquiv ℂ 2 (X (1 : Fin 2).succ))
    rw [finSuccEquiv_X_succ, finSuccEquiv_X_succ, ← map_pow, ← map_mul]
    exact Polynomial.irreducible_X_sub_C _
  · intro p hp
    refine ⟨0, ?_⟩
    simp [P, Derivation.leibniz, pderiv_X]
  · refine ⟨0, ![0, 1, 0], ?_, ?_⟩
    · intro h
      have hh := congrFun h 1
      simp at hh
    · apply congrArg Set.range
      funext t i
      fin_cases i <;> simp [A]
  · rintro p ⟨t, rfl⟩
    simp [P, A]
  · intro a b h
    change Set.range (B a) = Set.range (B b) at h
    have hmem : B a 0 ∈ Set.range (B b) := by rw [← h]; exact Set.mem_range_self 0
    obtain ⟨t, ht⟩ := hmem
    have hh := congrFun ht 1
    exact (show b = a by simpa [B] using hh).symm
  · intro a
    refine ⟨⟨A a, ![a ^ k, 0, 1], ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro h
      have hh := congrFun h 2
      simp at hh
    · apply congrArg Set.range
      funext t i
      fin_cases i <;> simp [B, A, mul_comm]
    · intro h
      change Set.range (B a) = Set.range A at h
      have hmem : B a 1 ∈ Set.range A := by rw [← h]; exact Set.mem_range_self 1
      obtain ⟨t, ht⟩ := hmem
      have hh := congrFun ht 2
      simp [B, A] at hh
    · rintro p ⟨t, rfl⟩
      simp [P, B]
    · exact ⟨B a 0, Set.mem_range_self 0, ⟨a, (hB0 a).symm⟩⟩
