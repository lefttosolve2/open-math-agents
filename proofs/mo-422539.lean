import OMAStatements.S_mo_422539

open MvPolynomial
open OMA.S_mo_422539

namespace Mo422539Proof

lemma bind_triangular (a : ℕ → ℂ) (n : ℕ) :
    bind₁ (triangular a) (triangular a n) = X n := by
  cases n with
  | zero =>
      simp [triangular]
  | succ n =>
      simp [triangular]

lemma involutive_bind_triangular (a : ℕ → ℂ) :
    Function.Involutive (bind₁ (triangular a)) := by
  intro p
  have hcomp : (bind₁ (triangular a)).comp (bind₁ (triangular a)) =
      AlgHom.id ℂ (MvPolynomial ℕ ℂ) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [bind_triangular a i]
  exact AlgHom.congr_fun hcomp p

lemma totalDegree_triangular_le (a : ℕ → ℂ) (n : ℕ) :
    (triangular a n).totalDegree ≤ n + 1 := by
  cases n with
  | zero =>
      simp [triangular, totalDegree_X]
  | succ n =>
      change (C (a n) * X 0 ^ (n + 2) - X (n + 1) : MvPolynomial ℕ ℂ).totalDegree ≤ n + 2
      have hpow : (X 0 ^ (n + 2) : MvPolynomial ℕ ℂ).totalDegree = n + 2 :=
        totalDegree_X_pow 0 (n + 2)
      have hmul : (C (a n) * X 0 ^ (n + 2) : MvPolynomial ℕ ℂ).totalDegree ≤ n + 2 := by
        calc
          (C (a n) * X 0 ^ (n + 2) : MvPolynomial ℕ ℂ).totalDegree
              ≤ (C (a n) : MvPolynomial ℕ ℂ).totalDegree +
                (X 0 ^ (n + 2) : MvPolynomial ℕ ℂ).totalDegree :=
            totalDegree_mul _ _
          _ = 0 + (n + 2) := by rw [totalDegree_C, hpow]
          _ = n + 2 := by omega
      have hx : (X (n + 1) : MvPolynomial ℕ ℂ).totalDegree = 1 := totalDegree_X _
      have hmax : max (C (a n) * X 0 ^ (n + 2) : MvPolynomial ℕ ℂ).totalDegree
          (X (n + 1) : MvPolynomial ℕ ℂ).totalDegree ≤ n + 2 := by
        rw [hx]
        exact max_le hmul (by omega)
      exact le_trans (totalDegree_sub _ _) hmax

lemma triangular_vars_le (a : ℕ → ℂ) (n : ℕ) :
    ∀ j ∈ (triangular a n).vars, j ≤ n := by
  cases n with
  | zero =>
      intro j hj
      simp [triangular, vars_X] at hj
      omega
  | succ n =>
      intro j hj
      change j ∈ (C (a n) * X 0 ^ (n + 2) - X (n + 1) : MvPolynomial ℕ ℂ).vars at hj
      have hu : j ∈ (C (a n) * X 0 ^ (n + 2) : MvPolynomial ℕ ℂ).vars ∪
          (X (n + 1) : MvPolynomial ℕ ℂ).vars :=
        vars_sub_subset (C (a n) * X 0 ^ (n + 2) : MvPolynomial ℕ ℂ) hj
      rw [Finset.mem_union] at hu
      rcases hu with hleft | hright
      · have hmul : j ∈ (C (a n) : MvPolynomial ℕ ℂ).vars ∪
            (X 0 ^ (n + 2) : MvPolynomial ℕ ℂ).vars :=
          vars_mul (C (a n) : MvPolynomial ℕ ℂ)
            (X 0 ^ (n + 2) : MvPolynomial ℕ ℂ) hleft
        rw [vars_C] at hmul
        simp at hmul
        have hx0 : j ∈ (X 0 : MvPolynomial ℕ ℂ).vars :=
          vars_pow (X 0 : MvPolynomial ℕ ℂ) (n + 2) hmul
        rw [vars_X] at hx0
        simp at hx0
        omega
      · rw [vars_X] at hright
        simp at hright
        omega

lemma weighted_triangular (a : ℕ → ℂ) (n : ℕ) :
    IsWeightedHomogeneous (fun j : ℕ => j + 1) (triangular a n) (n + 1) := by
  cases n with
  | zero =>
      simpa [triangular] using
        (isWeightedHomogeneous_X ℂ (fun j : ℕ => j + 1) 0)
  | succ n =>
      let w : ℕ → ℕ := fun j => j + 1
      have h0 : IsWeightedHomogeneous w (X 0 : MvPolynomial ℕ ℂ) 1 := by
        simpa [w] using isWeightedHomogeneous_X ℂ w 0
      have hpow : IsWeightedHomogeneous w (X 0 ^ (n + 2) : MvPolynomial ℕ ℂ) (n + 2) := by
        simpa using h0.pow (n + 2)
      have hfirst : IsWeightedHomogeneous w
          (C (a n) * X 0 ^ (n + 2) : MvPolynomial ℕ ℂ) (n + 2) :=
        hpow.C_mul (a n)
      have hsecond : IsWeightedHomogeneous w (X (n + 1) : MvPolynomial ℕ ℂ) (n + 2) := by
        simpa [w] using isWeightedHomogeneous_X ℂ w (n + 1)
      simpa [triangular, w] using hfirst.sub hsecond

lemma triangular_succ_ne_X (a : ℕ → ℂ) (n : ℕ) :
    triangular a (n + 1) ≠ X (n + 1) := by
  intro h
  let d : ℕ →₀ ℕ := Finsupp.single (n + 1) 1
  have hsingle : (Finsupp.single 0 (n + 2) : ℕ →₀ ℕ) ≠ Finsupp.single (n + 1) 1 := by
    intro hs
    rw [Finsupp.single_eq_single_iff] at hs
    rcases hs with hcase | hcase
    · omega
    · omega
  have hcoeff := congrArg (fun p : MvPolynomial ℕ ℂ => coeff d p) h
  simp only [triangular, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, d] at hcoeff
  rw [if_neg hsingle] at hcoeff
  have hcoeffone : (-1 : ℂ) = 1 := by
    simpa using hcoeff
  have hneone : (-1 : ℂ) ≠ 1 := by
    norm_num
  exact hneone hcoeffone

end Mo422539Proof

theorem OMA.solution : type_of% @OMA.S_mo_422539.main := by
  intro a
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    exact Mo422539Proof.bind_triangular a n
  · intro n
    exact ⟨Mo422539Proof.totalDegree_triangular_le a n,
      Mo422539Proof.triangular_vars_le a n,
      Mo422539Proof.weighted_triangular a n⟩
  · intro n
    exact Mo422539Proof.triangular_succ_ne_X a n
  · exact Mo422539Proof.involutive_bind_triangular a
