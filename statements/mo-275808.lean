import Mathlib

/-!
# Interchanging limit and infinite product in Euler product for Dedekind function s=1

Source: https://mathoverflow.net/questions/275808
Credit: @SirMacke

Let `K` be a quartic, non-Galois CM field with maximal totally real subfield `K⁺`.
For a rational prime `p` and real `s`, the Euler factor at `p` of `ζ_K(s) / ζ_{K⁺}(s)` is
  `f_p(s) = ∏_{𝔓 ∣ p, 𝔓 ⊂ 𝓞_K} (1 - N(𝔓)^{-s})⁻¹ / ∏_{𝔭 ∣ p, 𝔭 ⊂ 𝓞_{K⁺}} (1 - N(𝔭)^{-s})⁻¹`,
and `v_p = f_p(1)`. The question asks whether
  `∏_{p prime} v_p = ∏_p lim_{s → 1} f_p(s) = lim_{s → 1} ∏_p f_p(s) = lim_{s → 1} ζ_K(s)/ζ_{K⁺}(s)`,
i.e. whether the limit `s → 1` and the infinite product over primes can be interchanged.

Reading conventions (the source's displays have misplaced parentheses / inverses):
* we use the standard Euler factors `(1 - N(𝔓)^{-s})⁻¹`, so that for `s > 1` the product over all
  primes is `ζ_K(s) / ζ_{K⁺}(s)`, the right-hand side named in the question;
* `N` is the absolute norm `Ideal.absNorm`; primes above `p` are `Ideal.primesOver`;
* `s → 1` is the real limit from the right (`s > 1`, where the Euler product converges);
* `∏_{p prime} v_p` at `s = 1` is not absolutely convergent, so it is read as the limit of the
  partial products over the primes `p ≤ N`, as `N → ∞`.
"Can I do this?" is stated as: both sides exist and are equal.
-/

namespace OMA.S_mo_275808

open NumberField Filter Topology

/-- The Euler factor `∏_{𝔓 ∣ p} (1 - N(𝔓)^{-s})⁻¹` of the Dedekind zeta function of `F` at the
rational prime `p`. -/
noncomputable def eulerFactor (F : Type*) [Field F] [NumberField F] (p : ℕ) (s : ℝ) : ℝ :=
  ∏ᶠ (P : Ideal (𝓞 F)) (_ : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 F)),
    (1 - (Ideal.absNorm P : ℝ) ^ (-s))⁻¹

/-- The Euler factor at `p` of `ζ_K(s) / ζ_{K⁺}(s)`. -/
noncomputable def relFactor (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (p : ℕ) (s : ℝ) : ℝ :=
  eulerFactor K p s / eulerFactor (maximalRealSubfield K) p s

theorem main :
    ∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
      Module.finrank ℚ K = 4 → ¬ IsGalois ℚ K →
      ∃ L : ℝ,
        Tendsto (fun N : ℕ => ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, relFactor K p 1)
          atTop (𝓝 L) ∧
        Tendsto (fun s : ℝ => ∏' p : Nat.Primes, relFactor K p s) (𝓝[>] 1) (𝓝 L) := by
  sorry

end OMA.S_mo_275808
