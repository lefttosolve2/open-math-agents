import FormalConjectures.ErdosProblems.«687»

-- Reduction Erdos687.erdos_687.parts.iii.R6 of Erdős Problem 687 (part iii)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# CRT Shift-Coprime (Jacobsthal `j(P_x)`) Reduction of Erdős Problem 687 (part iii)

Reduces Erdős Problem 687 part (iii) (`∀ ε > 0, Erdos687.Y x =O[atTop] x ^ (1 + ε)`) to the
classical **Jacobsthal consecutive-non-coprime-run formulation** for the primorial `primorial x`:

1. `H1`: **Exact CRT Shift-Coprime Equivalence** — for all `x y : ℕ`, `[1, y]` is covered by
   residue classes `a p (mod p)` for primes `p ≤ x` (`Green46.IsCoveredByResidues x y`) if and
   only if there exists a single shift `M < primorial x` such that every integer in
   `M + 1, ..., M + y` shares a prime factor with `primorial x` (`¬ Nat.Coprime (M + m) (primorial x)`).
   This eliminates the arbitrary residue-class map `a : ℕ → ℕ` in favor of one modulus shift `M`.
2. `H2`: **Jacobsthal Primorial Run Power Bound** — for every `k ≥ 1`, eventually every run
   `M + 1, ..., M + y` (`M < primorial x`) of integers not coprime to `primorial x` satisfies
   `y ^ k ≤ x ^ (k + 1)`.

`main` performs the `sSup` elimination (`Erdos687.lt_primorial_of_isCoveredByResidues`),
`Real.rpow` lifting, and `Asymptotics.isBigO_iff` assembly from `H1` and `H2`.
-/

namespace OMA.R_Erdos687_erdos_687_parts_iii_R6

open Filter

/-- Exact CRT shift-coprime equivalence: `Green46.IsCoveredByResidues x y` holds if and only if
some shift `M < primorial x` makes `M + m` non-coprime to `primorial x` for every `m ∈ [1, y]`. -/
def H1 : Prop :=
  ∀ x y : ℕ, Green46.IsCoveredByResidues x y ↔
    ∃ M < primorial x, ∀ m ∈ Finset.Icc 1 y, ¬ Nat.Coprime (M + m) (primorial x)

/-- Jacobsthal primorial run power bound: for every `k ≥ 1`, for all sufficiently large `x`,
any consecutive run `M + 1, ..., M + y` (`M < primorial x`) of integers sharing a prime factor
with `primorial x` satisfies `y ^ k ≤ x ^ (k + 1)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ X : ℕ, ∀ x ≥ X, ∀ y : ℕ,
    (∃ M < primorial x, ∀ m ∈ Finset.Icc 1 y, ¬ Nat.Coprime (M + m) (primorial x)) →
    y ^ k ≤ x ^ (k + 1)

theorem main : H1 → H2 → type_of% @Erdos687.erdos_687.parts.iii := by
  intro h1 h2 ε hε
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (1 / ε)
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    have hpos : (0 : ℝ) < 1 / ε := div_pos one_pos hε
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hinv_le : (1 : ℝ) / (k : ℝ) ≤ ε := by
    rw [div_le_iff₀ hk_pos]
    have h1' : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk_gt
    linarith [mul_comm (k : ℝ) ε]
  obtain ⟨X, hX⟩ := h2 k hk1
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop (max X 1)] with x hx
  have hxX : X ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have h0_mem : 0 ∈ {y : ℕ | Green46.IsCoveredByResidues x y} := by
    refine ⟨fun _ => 0, fun m hm => ?_⟩
    simp at hm
  have hbdd : BddAbove {y : ℕ | Green46.IsCoveredByResidues x y} :=
    ⟨primorial x, fun y hy => (Erdos687.lt_primorial_of_isCoveredByResidues hy).le⟩
  have hY_mem : Erdos687.Y x ∈ {y : ℕ | Green46.IsCoveredByResidues x y} := by
    rw [Erdos687.Y]
    exact Nat.sSup_mem ⟨0, h0_mem⟩ hbdd
  have hY_pow : (Erdos687.Y x) ^ k ≤ x ^ (k + 1) :=
    hX x hxX (Erdos687.Y x) ((h1 x (Erdos687.Y x)).mp hY_mem)
  have hxR1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
  have hY_rpow_k : ((Erdos687.Y x : ℝ)) ^ k ≤ ((x : ℝ) ^ (1 + 1 / (k : ℝ))) ^ k := by
    rw [← Real.rpow_natCast ((x : ℝ) ^ _) k, ← Real.rpow_mul (Nat.cast_nonneg x)]
    have hexp : (1 + 1 / (k : ℝ)) * (k : ℝ) = ((k + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp [hk_pos.ne']
    rw [hexp, Real.rpow_natCast]
    exact_mod_cast hY_pow
  have hY_le_inv : (Erdos687.Y x : ℝ) ≤ (x : ℝ) ^ (1 + 1 / (k : ℝ)) :=
    le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (Real.rpow_nonneg (Nat.cast_nonneg x) _) hY_rpow_k
  have hY_le : (Erdos687.Y x : ℝ) ≤ (x : ℝ) ^ (1 + ε) :=
    hY_le_inv.trans (Real.rpow_le_rpow_of_exponent_le hxR1 (by linarith))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), one_mul]
  exact hY_le

end OMA.R_Erdos687_erdos_687_parts_iii_R6
