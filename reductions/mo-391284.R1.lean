import OMAStatements.S_mo_391284

-- Reduction mo-391284.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_391284_R1

open OMA.S_mo_391284

def H1 : Prop := -- Part 1: Exact 1D Phuc–Torres & Williams–Ziemer characterizations + oscillatory witness
    ((∀ (ν : ℝ → ℝ) (M : ℝ), Continuous ν → 0 ≤ M →
        ((∀ u : ℝ → ℝ, IsC1Compact1D u →
            |∫ x : ℝ, u x * ν x| ≤ M * ∫ x : ℝ, |deriv u x|) ↔
          (∃ c : ℝ, ∀ x : ℝ, |prim1D ν x - c| ≤ M)) ∧
        ((∃ c : ℝ, ∀ x : ℝ, |prim1D ν x - c| ≤ M) ↔
          (∀ a b : ℝ, a ≤ b → |∫ x in a..b, ν x| ≤ 2 * M))) ∧
     (∀ (μ : ℝ → ℝ) (M : ℝ), Continuous μ → (∀ x, 0 ≤ μ x) → 0 ≤ M →
        ((∀ u : ℝ → ℝ, IsC1Compact1D u →
            |∫ x : ℝ, u x * μ x| ≤ M * ∫ x : ℝ, |deriv u x|) ↔
          (Integrable μ ∧ ∫ x : ℝ, μ x ≤ 2 * M))) ∧
     (ContDiff ℝ 1 oscDensity ∧
      ¬ Integrable (fun x : ℝ => |oscDensity x|) ∧
      (∀ B : ℝ, ∃ R : ℝ, 0 < R ∧ B < ∫ x in (0 : ℝ)..R, |oscDensity x|) ∧
      (∀ x : ℝ, |prim1D oscDensity x| ≤ 2) ∧
      (∀ u : ℝ → ℝ, IsC1Compact1D u →
        |∫ x : ℝ, u x * oscDensity x| ≤ 2 * ∫ x : ℝ, |deriv u x|) ∧
      (∀ a b : ℝ, a ≤ b → |∫ x in a..b, oscDensity x| ≤ 4)))

def H2 : Prop := -- Part 2: General d-dimensional Phuc–Torres sufficiency & box-perimeter bound
    (∀ (d : ℕ) (F : (Fin d → ℝ) → (Fin d → ℝ)) (M : ℝ),
        ContDiff ℝ 1 F → 0 ≤ M → (∀ x, euclidNorm (F x) ≤ M) →
        (∀ u : (Fin d → ℝ) → ℝ, IsC1Compact d u →
          |∫ x : Fin d → ℝ, u x * divergence F x| ≤
            M * ∫ x : Fin d → ℝ, euclidNorm (grad u x)) ∧
        (∀ a b : Fin d → ℝ, (∀ i, a i ≤ b i) →
          |∫ x in axisBox a b, divergence F x| ≤ M * boxPerimeter a b))

def H3 : Prop := -- Part 3: General d-dimensional Williams–Ziemer necessity & product cutoffs
    (∀ (d : ℕ), 1 ≤ d →
        (∀ (x : Fin d → ℝ) (r : ℝ), 0 < r →
          ∃ φ : (Fin d → ℝ) → ℝ,
            IsC1Compact d φ ∧
            (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) ∧
            (∀ y ∈ axisBox (fun i => x i - r) (fun i => x i + r), φ y = 1) ∧
            (∀ y, (∃ i, 2 * r ≤ |y i - x i|) → φ y = 0) ∧
            ∫ y : Fin d → ℝ, euclidNorm (grad φ y) ≤
              2 * (d : ℝ) * (4 : ℝ) ^ (d - 1) * r ^ (d - 1)) ∧
        (∀ (μ : Measure (Fin d → ℝ)) (K : ℝ), 0 ≤ K →
          (∀ φ : (Fin d → ℝ) → ℝ, IsC1Compact d φ → (∀ y, 0 ≤ φ y) →
            ∫⁻ y, ENNReal.ofReal (φ y) ∂μ ≤
              ENNReal.ofReal (K * ∫ y : Fin d → ℝ, euclidNorm (grad φ y))) →
          ∀ (x : Fin d → ℝ) (r : ℝ), 0 < r →
            μ {y | euclidNorm (y - x) ≤ r} ≤
              μ (axisBox (fun i => x i - r) (fun i => x i + r)) ∧
            μ (axisBox (fun i => x i - r) (fun i => x i + r)) ≤
              ENNReal.ofReal (2 * (d : ℝ) * (4 : ℝ) ^ (d - 1) * K * r ^ (d - 1))))

def H4 : Prop := -- Part 4: Exact discrete coarea formula & three-way discrete Phuc–Torres equivalence
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ u : V → ℝ,
          let vals := (Finset.univ.image u).sort (· ≤ ·)
          graphTV G u =
            ∑ m ∈ Finset.range (vals.length - 1),
              (vals.getD (m + 1) 0 - vals.getD m 0) *
                graphPerim G (Finset.univ.filter (fun v => vals.getD m 0 < u v))) ∧
        (∀ (ν : V → ℝ) (M : ℝ), (∑ v : V, ν v = 0) → 0 ≤ M →
          ((∀ u : V → ℝ, |∑ v : V, u v * ν v| ≤ M * graphTV G u) ↔
            (∃ F : V → V → ℝ, IsBoundedFlow G M F ∧ graphDiv G F = ν)) ∧
          ((∃ F : V → V → ℝ, IsBoundedFlow G M F ∧ graphDiv G F = ν) ↔
            (∀ X : Finset V, |∑ v ∈ X, ν v| ≤ M * graphPerim G X))))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_391284.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_391284_R1
