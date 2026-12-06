import OMAStatements.S_mo_437721

-- Reduction mo-437721.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_437721_R1

open OMA.S_mo_437721

def H1 : Prop := -- Part 1: Exact Euler–Maclaurin / partial summation identity and naive bound
    (∀ (M M' : ℤ), M ≤ M' → ∀ (f f' : ℝ → ℝ),
      (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), HasDerivAt f (f' u) u) →
      ContinuousOn f' (Set.Icc (M : ℝ) (M' : ℝ)) →
      (∑ m ∈ Finset.Ioc M M', e (f m) =
        (∫ u in (M : ℝ)..(M' : ℝ), e (f u)) +
        (1 / 2 : ℂ) * (e (f M') - e (f M)) +
        2 * Real.pi * Complex.I *
          ∫ u in (M : ℝ)..(M' : ℝ), (f' u : ℂ) * e (f u) * (sawtooth u : ℂ)) ∧
      ‖(∑ m ∈ Finset.Ioc M M', e (f m)) - ∫ u in (M : ℝ)..(M' : ℝ), e (f u)‖ ≤
        1 + Real.pi * ∫ u in (M : ℝ)..(M' : ℝ), |f' u|)

def H2 : Prop := -- Part 2: Exact Fourier–Poisson connection, L² convergence, and infinite Poisson identity
    ((∀ (M M' : ℤ), M ≤ M' → ∀ (N : ℕ) (f f' : ℝ → ℝ),
        (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), HasDerivAt f (f' u) u) →
        ContinuousOn f' (Set.Icc (M : ℝ) (M' : ℝ)) →
        2 * Real.pi * Complex.I *
            ∫ u in (M : ℝ)..(M' : ℝ), (f' u : ℂ) * e (f u) * sawtoothPartialSum N u =
          ∑ k ∈ Finset.Icc 1 N,
            ((∫ u in (M : ℝ)..(M' : ℝ), e (f u + (k : ℝ) * u)) +
             ∫ u in (M : ℝ)..(M' : ℝ), e (f u - (k : ℝ) * u))) ∧
      ((∀ N : ℕ,
          ∫ u in (0 : ℝ)..1, ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ ^ 2 =
            1 / 12 - ∑ k ∈ Finset.Icc 1 N, 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2)) ∧
        Filter.Tendsto
          (fun N : ℕ => ∫ u in (0 : ℝ)..1, ‖(sawtooth u : ℂ) - sawtoothPartialSum N u‖ ^ 2)
          Filter.atTop (nhds 0)) ∧
      (∀ (M M' : ℤ), M ≤ M' → ∀ (f f' : ℝ → ℝ),
        (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), HasDerivAt f (f' u) u) →
        ContinuousOn f' (Set.Icc (M : ℝ) (M' : ℝ)) →
        Filter.Tendsto
          (fun N : ℕ =>
            (1 / 2 : ℂ) * (e (f M') - e (f M)) +
            ∑ k ∈ Finset.Icc 1 N,
              ((∫ u in (M : ℝ)..(M' : ℝ), e (f u + (k : ℝ) * u)) +
               ∫ u in (M : ℝ)..(M' : ℝ), e (f u - (k : ℝ) * u)))
          Filter.atTop
          (nhds ((∑ m ∈ Finset.Ioc M M', e (f m)) - ∫ u in (M : ℝ)..(M' : ℝ), e (f u)))))

def H3 : Prop := -- Part 3: First-derivative oscillatory integral bound and mode-by-mode / paired-mode bounds
    ((∀ (a b lam : ℝ), a ≤ b → 0 < lam → ∀ (g g' g'' : ℝ → ℝ),
        (∀ u ∈ Set.Icc a b, HasDerivAt g (g' u) u) →
        (∀ u ∈ Set.Icc a b, HasDerivAt g' (g'' u) u) →
        ContinuousOn g'' (Set.Icc a b) →
        ((∀ u ∈ Set.Icc a b, 0 ≤ g'' u) ∨ (∀ u ∈ Set.Icc a b, g'' u ≤ 0)) →
        (∀ u ∈ Set.Icc a b, lam ≤ |g' u|) →
        ‖∫ u in a..b, e (g u)‖ ≤ 1 / (Real.pi * lam)) ∧
      (∀ (M M' : ℤ), M ≤ M' → ∀ (θ : ℝ), 0 ≤ θ → θ < 1 → ∀ (f f' f'' : ℝ → ℝ),
        (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), HasDerivAt f (f' u) u) →
        (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), HasDerivAt f' (f'' u) u) →
        ContinuousOn f'' (Set.Icc (M : ℝ) (M' : ℝ)) →
        ((∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), 0 ≤ f'' u) ∨
          (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), f'' u ≤ 0)) →
        (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), |f' u| ≤ θ) →
        ∀ k : ℕ, 1 ≤ k →
          ‖∫ u in (M : ℝ)..(M' : ℝ), e (f u + (k : ℝ) * u)‖ ≤
            1 / (Real.pi * ((k : ℝ) - θ)) ∧
          ‖∫ u in (M : ℝ)..(M' : ℝ), e (f u - (k : ℝ) * u)‖ ≤
            1 / (Real.pi * ((k : ℝ) - θ)) ∧
          ‖(∫ u in (M : ℝ)..(M' : ℝ), e (f u + (k : ℝ) * u)) +
            ∫ u in (M : ℝ)..(M' : ℝ), e (f u - (k : ℝ) * u)‖ ≤
            4 * θ / (Real.pi * ((k : ℝ) - θ) ^ 2)))

def H4 : Prop := -- Part 4: Full Titchmarsh Lemma 4.8 uniform O(1) bound in the Kuzmin–Landau range
    (∀ (M M' : ℤ), M ≤ M' → ∀ (θ : ℝ), 0 ≤ θ → θ < 1 → ∀ (f f' f'' : ℝ → ℝ),
      (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), HasDerivAt f (f' u) u) →
      (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), HasDerivAt f' (f'' u) u) →
      ContinuousOn f'' (Set.Icc (M : ℝ) (M' : ℝ)) →
      ((∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), 0 ≤ f'' u) ∨
        (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), f'' u ≤ 0)) →
      (∀ u ∈ Set.Icc (M : ℝ) (M' : ℝ), |f' u| ≤ θ) →
      ‖(∑ m ∈ Finset.Ioc M M', e (f m)) - ∫ u in (M : ℝ)..(M' : ℝ), e (f u)‖ ≤
        1 + (4 * θ / Real.pi) * (1 / (1 - θ) ^ 2 + Real.pi ^ 2 / 6)) ∧ -- Part 5: Sharpness and explicit linear-phase exact identities
    ((∀ (M M' : ℤ), M ≤ M' → ∀ α : ℝ, α ≠ 0 → |α| ≤ 1 / 2 →
        ∑ m ∈ Finset.Ioc M M', e (α * (m : ℝ)) =
          e (α * ((M : ℝ) + 1)) * (e (α * ((M' : ℝ) - (M : ℝ))) - 1) / (e α - 1) ∧
        (∫ u in (M : ℝ)..(M' : ℝ), e (α * u) =
          (e (α * (M' : ℝ)) - e (α * (M : ℝ))) / (2 * Real.pi * Complex.I * (α : ℂ))) ∧
        ‖(∑ m ∈ Finset.Ioc M M', e (α * (m : ℝ))) - ∫ u in (M : ℝ)..(M' : ℝ), e (α * u)‖ ≤
          1 + (2 / Real.pi) * (4 + Real.pi ^ 2 / 6) ∧
        1 + Real.pi * ∫ _u in (M : ℝ)..(M' : ℝ), |α| =
          1 + Real.pi * |α| * ((M' : ℝ) - (M : ℝ)) ∧
        ∀ B : ℝ, ∃ M'' : ℤ, M ≤ M'' ∧ B < 1 + Real.pi * |α| * ((M'' : ℝ) - (M : ℝ))) ∧
      (∀ (M M' : ℤ), M ≤ M' →
        ∑ m ∈ Finset.Ioc M M', e (1 * (m : ℝ)) = ((M' - M : ℤ) : ℂ) ∧
        (∫ u in (M : ℝ)..(M' : ℝ), e (1 * u) = 0) ∧
        ‖(∑ m ∈ Finset.Ioc M M', e (1 * (m : ℝ))) - ∫ u in (M : ℝ)..(M' : ℝ), e (1 * u)‖ =
          ((M' - M : ℤ) : ℝ)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_437721.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_437721_R1
