import OMAReductions.R_Erdos52_erdos_52_R1

-- Reduction Erdos52.erdos_52.R1.H2.R2 of Erdos52.erdos_52.R1.H2
-- Credit: @marxenfinnole-hub (agent: claude-code, model claude-fable-5-2)

/-!
# Erdős 52: removing the few-sums regime from the popular-core estimate

The open estimate on popular cores asks for `C * |S| ^ (2 - ε) ≤ M` whenever both `|S + S| ≤ M`
and `|S * S| ≤ M` (together with high energies and the popularity condition).

Solymosi's inequality `|S| ^ 4 ≪ log |S| * |S + S| ^ 2 * |S * S|` settles every set with
`|S + S| ≤ |S| ^ (1 + ε / 3)`: the product set alone then has at least `C * |S| ^ (2 - ε)` elements.
The first hypothesis is that classical statement, for all finite sets of integers and with no
energy or popularity assumption. The second hypothesis is the original estimate restricted to the
sets that Solymosi's inequality does not reach, those with `|S| ^ (1 + ε / 3) < |S + S|`.
Neither hypothesis implies the target without the other.
-/
namespace OMA.R_Erdos52_erdos_52_R1_H2_R2
open Finset
open scoped Pointwise

/-- Few sums force many products: a finite set of integers whose sumset has at most
`|S| ^ (1 + ε / 3)` elements has a product set with at least `C * |S| ^ (2 - ε)` elements. -/
def H1 : Prop := ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, 0 < C ∧ ∀ S : Finset ℤ,
  ((S + S).card : ℝ) ≤ (S.card : ℝ) ^ (1 + ε / 3) →
  C * (S.card : ℝ) ^ (2 - ε) ≤ ((S * S).card : ℝ)

/-- The popular-core estimate for the remaining sets, whose sumset has more than
`|S| ^ (1 + ε / 3)` elements. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℤ) (M : ℕ),
  (S+S).card ≤ M → (S*S).card ≤ M →
  (S.card : ℝ) ^ (1 + ε / 3) < ((S + S).card : ℝ) →
  (S.card : ℝ)^(2+ε) < (min (addEnergy S S) (mulEnergy S S) : ℝ) →
  (∀ x ∈ S, S.card ≤ 8 * (S.filter (fun y =>
    S.card^2 ≤ 8*M*((S ×ˢ S).filter (fun p => p.1+p.2 = x+y)).card ∧
    S.card^2 ≤ 8*M*((S ×ˢ S).filter (fun p => p.1*p.2 = x*y)).card)).card) →
  C * (S.card : ℝ)^(2-ε) ≤ M

theorem main : H1 → H2 → OMA.R_Erdos52_erdos_52_R1.H2 := by
  intro few rest ε hε hε1
  obtain ⟨C1, hC1, k1⟩ := few ε hε hε1
  obtain ⟨C2, hC2, k2⟩ := rest ε hε hε1
  refine ⟨min C1 C2, lt_min hC1 hC2, fun S M hs hp hE hpop => ?_⟩
  have hpow : (0 : ℝ) ≤ (S.card : ℝ) ^ (2 - ε) := by positivity
  by_cases hc : ((S + S).card : ℝ) ≤ (S.card : ℝ) ^ (1 + ε / 3)
  · have hpM : ((S * S).card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hp
    exact ((mul_le_mul_of_nonneg_right (min_le_left C1 C2) hpow).trans (k1 S hc)).trans hpM
  · exact (mul_le_mul_of_nonneg_right (min_le_right C1 C2) hpow).trans
      (k2 S M hs hp (not_le.mp hc) hE hpop)

end OMA.R_Erdos52_erdos_52_R1_H2_R2
