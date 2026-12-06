import OMAStatements.S_mo_291948

-- Reduction mo-291948.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_291948_R1

open OMA.S_mo_291948

def H1 : Prop := -- (1) Gradient, strong concavity, existence/uniqueness, optimality, a posteriori & sublevel bounds
    (∀ {d n : ℕ} (lam : Fin n → ℝ) (theta : Fin n → Fin d → ℝ)
        (alpha : Fin d → ℝ) (Gamma : Matrix (Fin d) (Fin d) ℝ),
        (∀ i, 0 ≤ lam i) → Gamma.PosDef →
        (∀ t v : Fin d → ℝ,
          HasDerivAt (fun s : ℝ => expQuadObj lam theta alpha Gamma (t + s • v))
            (dotProduct (expQuadGrad lam theta alpha Gamma t) v) 0) ∧
        (∀ t s : Fin d → ℝ,
          expQuadObj lam theta alpha Gamma t ≤
            expQuadObj lam theta alpha Gamma s +
              dotProduct (expQuadGrad lam theta alpha Gamma s) (t - s) -
              (1 / 2 : ℝ) * quadNormSq Gamma (t - s)) ∧
        (∀ t : Fin d → ℝ, (expQuadNegHess lam theta Gamma t).PosDef) ∧
        (∃! tStar : Fin d → ℝ,
          ∀ t : Fin d → ℝ, expQuadObj lam theta alpha Gamma t ≤
            expQuadObj lam theta alpha Gamma tStar) ∧
        (∀ tStar : Fin d → ℝ,
          (expQuadGrad lam theta alpha Gamma tStar = 0 ↔
            ∀ t : Fin d → ℝ, expQuadObj lam theta alpha Gamma t ≤
              expQuadObj lam theta alpha Gamma tStar)) ∧
        (∀ tStar : Fin d → ℝ, expQuadGrad lam theta alpha Gamma tStar = 0 →
          (∀ t : Fin d → ℝ,
            quadNormSq Gamma (t - tStar) ≤
              quadNormSq Gamma⁻¹ (expQuadGrad lam theta alpha Gamma t)) ∧
          let t0 := Gamma⁻¹ *ᵥ alpha
          quadNormSq Gamma (tStar - t0) ≤
            2 * ∑ i : Fin n, lam i * Real.exp (dotProduct (theta i) t0)))

def H2 : Prop := -- (2) Lambert W principal branch and exact n = 1 closed-form maximizer
    (((∀ z : ℝ, 0 ≤ z → 0 ≤ lambertW z ∧ lambertW z * Real.exp (lambertW z) = z) ∧
        (∀ z w : ℝ, 0 ≤ z → 0 ≤ w → w * Real.exp w = z → w = lambertW z) ∧
        StrictMonoOn lambertW (Set.Ici 0)) ∧
      (∀ {d : ℕ} (lam : ℝ) (theta alpha : Fin d → ℝ) (Gamma : Matrix (Fin d) (Fin d) ℝ),
        0 ≤ lam → Gamma.PosDef →
        let tTilde := lambertWMaximizer lam theta alpha Gamma
        expQuadGrad (fun _ : Fin 1 => lam) (fun _ : Fin 1 => theta) alpha Gamma tTilde = 0 ∧
        ∀ t : Fin d → ℝ,
          expQuadObj (fun _ : Fin 1 => lam) (fun _ : Fin 1 => theta) alpha Gamma t ≤
            expQuadObj (fun _ : Fin 1 => lam) (fun _ : Fin 1 => theta) alpha Gamma tTilde))

def H3 : Prop := -- (3) Exact Fenchel/Gibbs weak & strong duality, gap certificate, and multi-term warm starts
    (∀ {d n : ℕ} (lam : Fin n → ℝ) (theta : Fin n → Fin d → ℝ)
        (alpha : Fin d → ℝ) (Gamma : Matrix (Fin d) (Fin d) ℝ) (tStar : Fin d → ℝ),
        (∀ i, 0 ≤ lam i) → Gamma.PosDef →
        expQuadGrad lam theta alpha Gamma tStar = 0 →
        (∀ (t : Fin d → ℝ) (u : Fin n → ℝ),
          (∀ i, 0 ≤ u i ∧ (lam i = 0 → u i = 0)) →
          expQuadObj lam theta alpha Gamma t ≤ expQuadDual lam theta alpha Gamma u ∧
          quadNormSq Gamma (t - tStar) ≤
            2 * (expQuadDual lam theta alpha Gamma u - expQuadObj lam theta alpha Gamma t)) ∧
        (∃ uStar : Fin n → ℝ,
          (∀ i, 0 ≤ uStar i ∧ (lam i = 0 → uStar i = 0)) ∧
          expQuadDual lam theta alpha Gamma uStar = expQuadObj lam theta alpha Gamma tStar) ∧
        (∀ j : Fin n,
          let tj := lambertWMaximizer (lam j) (theta j) alpha Gamma
          let hj : (Fin d → ℝ) → ℝ := fun t =>
            -(lam j * Real.exp (dotProduct (theta j) t)) + dotProduct alpha t -
              (1 / 2 : ℝ) * dotProduct t (Gamma *ᵥ t)
          expQuadObj lam theta alpha Gamma tj ≤ expQuadObj lam theta alpha Gamma tStar ∧
          expQuadObj lam theta alpha Gamma tStar ≤ hj tj ∧
          quadNormSq Gamma (tj - tStar) ≤
            2 * ∑ i ∈ Finset.univ.erase j, lam i * Real.exp (dotProduct (theta i) tj)))

def H4 : Prop := -- (4a) Global monotone 1D Newton-Raphson convergence with quadratic error bound
    ((∀ {n : ℕ} (lam theta : Fin n → ℝ) (alpha gamma tStar : ℝ),
        (∀ i, 0 ≤ lam i) → (∀ i, 0 ≤ theta i) → 0 < gamma →
        expQuadGrad1D lam theta alpha gamma tStar = 0 →
        tStar ≤ alpha / gamma ∧
        ∀ t0 : ℝ, tStar ≤ t0 →
          let seq : ℕ → ℝ := fun k => (newtonStep1D lam theta alpha gamma)^[k] t0
          let M3 : ℝ := ∑ i : Fin n, lam i * (theta i) ^ 3 * Real.exp (theta i * t0)
          (∀ k : ℕ, tStar ≤ seq (k + 1) ∧ seq (k + 1) ≤ seq k) ∧
          (∀ k : ℕ, seq (k + 1) - tStar ≤ (M3 / (2 * gamma)) * (seq k - tStar) ^ 2) ∧
          Tendsto seq atTop (nhds tStar)) ∧
    -- (4b) Explicit local quadratic Newton-Raphson convergence in ℝ^d in the Gamma-norm
      (∀ {d n : ℕ} (lam : Fin n → ℝ) (theta : Fin n → Fin d → ℝ)
        (alpha : Fin d → ℝ) (Gamma : Matrix (Fin d) (Fin d) ℝ) (tStar : Fin d → ℝ) (R : ℝ),
        (∀ i, 0 ≤ lam i) → Gamma.PosDef →
        expQuadGrad lam theta alpha Gamma tStar = 0 → 0 < R →
        let K : ℝ := (1 / 2 : ℝ) * ∑ i : Fin n,
          lam i * Real.exp (dotProduct (theta i) tStar +
            R * Real.sqrt (quadNormSq Gamma⁻¹ (theta i))) *
            (Real.sqrt (quadNormSq Gamma⁻¹ (theta i))) ^ 3
        (∀ t : Fin d → ℝ, Real.sqrt (quadNormSq Gamma (t - tStar)) ≤ R →
          Real.sqrt (quadNormSq Gamma (newtonStep lam theta alpha Gamma t - tStar)) ≤
            K * quadNormSq Gamma (t - tStar)) ∧
        (∀ t0 : Fin d → ℝ,
          Real.sqrt (quadNormSq Gamma (t0 - tStar)) ≤ min R (1 / (2 * (K + 1))) →
          let seq : ℕ → Fin d → ℝ := fun k => (newtonStep lam theta alpha Gamma)^[k] t0
          (∀ k : ℕ, Real.sqrt (quadNormSq Gamma (seq (k + 1) - tStar)) ≤
            K * quadNormSq Gamma (seq k - tStar)) ∧
          (∀ k : ℕ, Real.sqrt (quadNormSq Gamma (seq k - tStar)) ≤
            ((1 / 2 : ℝ) ^ (2 ^ k - 1)) * Real.sqrt (quadNormSq Gamma (t0 - tStar))) ∧
          Tendsto seq atTop (nhds tStar))))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_291948.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_291948_R1
