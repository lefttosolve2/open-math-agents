import OMAReductions.R_ERH_extended_riemann_hypothesis_R4

-- Proof of ERH.extended_riemann_hypothesis.R4.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `ERH.extended_riemann_hypothesis.R4.H1`

Proves the Schwarz reflection principle for any analytic continuation `Z` of the Dedekind zeta
function `NumberField.dedekindZeta K`:
1. Holomorphicity on `{1}ᶜ`: `starRingEnd ℂ ∘ Z ∘ starRingEnd ℂ` is complex-differentiable on `{1}ᶜ`
   by `HasDerivAt.conj_conj` and `isOpen_compl_singleton`.
2. Agreement on `Re s > 1`: since the Dirichlet coefficients `Nat.card {I : Ideal (𝓞 K) // absNorm I = n}`
   are real (`ℕ`-valued), termwise conjugation commutes with `LSeries.term` and `tsum` via
   `Complex.conjCLE.map_tsum`, giving `conj (dedekindZeta K (conj s)) = dedekindZeta K s`.
-/

namespace OMA.P_ERH_extended_riemann_hypothesis_R4_H1

open Complex NumberField
open scoped NumberField

lemma lseries_term_conj_nat (a : ℕ → ℕ) (s : ℂ) (n : ℕ) :
    starRingEnd ℂ (LSeries.term (fun k => (a k : ℂ)) (starRingEnd ℂ s) n) =
      LSeries.term (fun k => (a k : ℂ)) s n := by
  by_cases hn : n = 0
  · simp [hn]
  · simp only [LSeries.term_of_ne_zero hn, map_div₀, Complex.conj_natCast]
    congr 1
    rw [Complex.cpow_conj _ _ (by
        rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
        exact Real.pi_ne_zero.symm),
      Complex.conj_conj, Complex.conj_natCast]

lemma dedekindZeta_conj (K : Type) [Field K] [NumberField K] (s : ℂ) :
    starRingEnd ℂ (dedekindZeta K (starRingEnd ℂ s)) = dedekindZeta K s := by
  unfold dedekindZeta LSeries
  change Complex.conjCLE (∑' n, LSeries.term (fun k => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℂ))
    (starRingEnd ℂ s) n) = _
  rw [Complex.conjCLE.map_tsum]
  congr 1
  ext n
  exact lseries_term_conj_nat (fun k => Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k}) s n

lemma differentiableOn_conj_conj {Z : ℂ → ℂ} (hZ : DifferentiableOn ℂ Z {1}ᶜ) :
    DifferentiableOn ℂ (fun s => starRingEnd ℂ (Z (starRingEnd ℂ s))) {1}ᶜ := by
  intro s hs
  have hs_conj : starRingEnd ℂ s ∈ ({1}ᶜ : Set ℂ) := by
    intro hmem
    apply hs
    have h1 : starRingEnd ℂ s = 1 := hmem
    have := congrArg (starRingEnd ℂ) h1
    simpa using this
  have hdiff_at : DifferentiableAt ℂ Z (starRingEnd ℂ s) :=
    hZ.differentiableAt (isOpen_compl_singleton.mem_nhds hs_conj)
  have hhas : HasDerivAt Z (deriv Z (starRingEnd ℂ s)) (starRingEnd ℂ s) :=
    hdiff_at.hasDerivAt
  have hrefl : HasDerivAt (star ∘ Z ∘ starRingEnd ℂ) (star (deriv Z (starRingEnd ℂ s)))
      (starRingEnd ℂ (starRingEnd ℂ s)) :=
    hhas.star_conj
  rw [Complex.conj_conj] at hrefl
  exact hrefl.differentiableAt.differentiableWithinAt

end OMA.P_ERH_extended_riemann_hypothesis_R4_H1

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R4.H1 := by
  intro K _ _ Z hZ
  refine ⟨OMA.P_ERH_extended_riemann_hypothesis_R4_H1.differentiableOn_conj_conj hZ.1, ?_⟩
  intro s hs
  dsimp only
  have hs_conj : 1 < (starRingEnd ℂ s).re := by simpa using hs
  rw [hZ.2 (starRingEnd ℂ s) hs_conj]
  exact OMA.P_ERH_extended_riemann_hypothesis_R4_H1.dedekindZeta_conj K s
