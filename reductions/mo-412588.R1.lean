import OMAStatements.S_mo_412588

-- Reduction mo-412588.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_412588_R1

open OMA.S_mo_412588

def H1 : Prop := -- Part 1: Exact 2×2 Routh–Hurwitz criterion and 2×2 interval matrix vertex theorem
    ((∀ A : Matrix (Fin 2) (Fin 2) ℝ,
        IsHurwitz A ↔ A 0 0 + A 1 1 < 0 ∧ 0 < A 0 0 * A 1 1 - A 0 1 * A 1 0) ∧
      (∀ L U : Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, L i j ≤ U i j) →
        ((∀ A, InIntervalBox L U A → IsHurwitz A) ↔
          (∀ V, IsBoxVertex L U V → IsHurwitz V))))

def H2 : Prop := -- Part 2: Failure of vertex testing for 1-parameter affine segments and 3×3 interval matrices
    ((IsHurwitz segA0 ∧ IsHurwitz segA1 ∧
        ¬ IsHurwitz ((1 - (1 / 2 : ℝ)) • segA0 + (1 / 2 : ℝ) • segA1)) ∧
      (∀ A : Matrix (Fin 3) (Fin 3) ℝ,
        IsHurwitz A ↔
          0 < -A.trace ∧ 0 < -A.det ∧ -A.det < (-A.trace) * minorSum3 A) ∧
      ((∀ i j, boxL3 i j ≤ boxU3 i j) ∧
        (∀ V, IsBoxVertex boxL3 boxU3 V → IsHurwitz V) ∧
        InIntervalBox boxL3 boxU3 boxM3 ∧
        ¬ IsHurwitz boxM3))

def H3 : Prop := -- Part 3: Positive Kharitonov theorem for symmetric matrices and symmetric affine polytopes
    ((∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ), A.IsSymm →
        (IsHurwitz A ↔ (-A).PosDef)) ∧
      (∀ {n m : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (w : Fin m → ℝ),
        (∀ k, (A k).IsSymm) → (∀ k, IsHurwitz (A k)) →
        (∀ k, 0 ≤ w k) → (∑ k : Fin m, w k = 1) →
        IsHurwitz (∑ k : Fin m, w k • A k)) ∧
      (∀ {n m : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℝ) (B : Fin m → Matrix (Fin n) (Fin n) ℝ),
        A₀.IsSymm → (∀ k, (B k).IsSymm) →
        ((∀ u : Fin m → ℝ, (∀ k, 0 ≤ u k ∧ u k ≤ 1) → IsHurwitz (affinePolytope A₀ B u)) ↔
          (∀ e : Fin m → Bool, IsHurwitz (affinePolytope A₀ B (boolCorner e))))))

def H4 : Prop := -- Part 4: Common quadratic Lyapunov function LMI criterion for all affine polytopes
    ((∀ {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℝ),
        P.PosDef → (-(Aᵀ * P + P * A)).PosDef → IsHurwitz A) ∧
      (∀ {n m : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℝ) (B : Fin m → Matrix (Fin n) (Fin n) ℝ)
          (P : Matrix (Fin n) (Fin n) ℝ),
        P.PosDef →
        (∀ e : Fin m → Bool,
          (-((affinePolytope A₀ B (boolCorner e))ᵀ * P +
            P * affinePolytope A₀ B (boolCorner e))).PosDef) →
        ∀ u : Fin m → ℝ, (∀ k, 0 ≤ u k ∧ u k ≤ 1) → IsHurwitz (affinePolytope A₀ B u))) ∧ -- Part 5: Positive Kharitonov theorem for Metzler interval matrices
    ((∀ {n : ℕ} (L U : Matrix (Fin n) (Fin n) ℝ),
        (∀ i j, L i j ≤ U i j) → IsMetzler L →
        (∀ A, InIntervalBox L U A → IsMetzler A) ∧
        ((∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ (∀ i, (U *ᵥ v) i < 0)) →
          ∀ A, InIntervalBox L U A → IsHurwitz A) ∧
        ((∀ A, InIntervalBox L U A → IsHurwitz A) → IsHurwitz U)) ∧
      (∀ U : Matrix (Fin 2) (Fin 2) ℝ, IsMetzler U →
        (IsHurwitz U ↔ ∃ v : Fin 2 → ℝ, (∀ i, 0 < v i) ∧ (∀ i, (U *ᵥ v) i < 0))))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_412588.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_412588_R1
