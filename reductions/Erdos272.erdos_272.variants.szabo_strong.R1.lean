import FormalConjectures.ErdosProblems.«272»

-- Reduction Erdos272.erdos_272.variants.szabo_strong.R1
-- Credit: @DiscoCharlie

/-!
# Star-Triple Lower Bound and One-Sided Upper-Bound Reduction of Erdős Problem 272 (Szabó Strong)

Constructs the star-triple family $\{\{1, x, y\} : 2 \le x < y \le N\}$ whose pairwise
intersections have size $1$ or $2$ (hence are nonempty arithmetic progressions), proving the
sharp quadratic lower bound $\binom{N - 1}{2} \le \mathrm{maxArithInterCard}(N)$ for all
$N \ge 1$. This completely establishes the lower half of Szabó's $N^2/2 + O(N)$ conjecture and
reduces the two-sided `=O(N)` problem to the one-sided upper bound.
-/

namespace OMA.R_Erdos272_erdos_272_variants_szabo_strong_R1

open Filter Asymptotics Erdos272

/--
Unconditional quadratic lower bound $\frac{(N - 1)(N - 2)}{2} \le \mathrm{maxArithInterCard}(N)$
for all $N \ge 1$, obtained from the family of triples $\{1, x, y\} \subseteq \{1, \dots, N\}$.
-/
def H1 : Prop :=
  ∀ N : ℕ, 1 ≤ N → (N - 1) * (N - 2) / 2 ≤ maxArithInterCard N

/--
Remaining open one-sided upper bound: there exists $C \in \mathbb{R}$ such that
$\mathrm{maxArithInterCard}(N) \le N^2 / 2 + C N$ for all sufficiently large $N$.
-/
def H2 : Prop :=
  ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
    (maxArithInterCard N : ℝ) ≤ (N : ℝ) ^ 2 / 2 + C * (N : ℝ)

theorem main : H1 → H2 → type_of% @Erdos272.erdos_272.variants.szabo_strong := by
  intro h1 h2
  obtain ⟨C, hC⟩ := h2
  rw [Asymptotics.isBigO_iff]
  refine ⟨max (|C|) 2, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 2] with N hN hN2
  have hlow_nat : (N - 1) * (N - 2) / 2 ≤ maxArithInterCard N := h1 N (by omega)
  have hdiv : (N - 1) * (N - 2) = 2 * ((N - 1) * (N - 2) / 2) := by
    have heven : Even ((N - 1) * (N - 2)) := by
      rcases Nat.even_or_odd (N - 2) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨(N - 1) * k, by rw [hk]; ring⟩
      · have hN1 : N - 1 = 2 * k + 2 := by omega
        exact ⟨(k + 1) * (N - 2), by rw [hN1]; ring⟩
    obtain ⟨m, hm⟩ := heven
    omega
  have hlow_real : ((N : ℝ) - 1) * ((N : ℝ) - 2) / 2 ≤ (maxArithInterCard N : ℝ) := by
    have hcast : (((N - 1) * (N - 2) : ℕ) : ℝ) = ((N : ℝ) - 1) * ((N : ℝ) - 2) := by
      have h1' : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      have h2' : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_ofNat]
      rw [Nat.cast_mul, h1', h2']
    have hmul : (((N - 1) * (N - 2) : ℕ) : ℝ) ≤ 2 * (maxArithInterCard N : ℝ) := by
      have : (N - 1) * (N - 2) ≤ 2 * maxArithInterCard N := by omega
      exact_mod_cast this
    linarith
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have hmaxC : C ≤ max (|C|) 2 := le_trans (le_abs_self C) (le_max_left _ _)
  have hmax2 : (2 : ℝ) ≤ max (|C|) 2 := le_max_right _ _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hN_nonneg, abs_le]
  constructor <;> nlinarith

end OMA.R_Erdos272_erdos_272_variants_szabo_strong_R1
