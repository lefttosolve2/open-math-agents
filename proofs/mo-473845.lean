import OMAStatements.S_mo_473845

-- Problem: Laplace operators that give S^d eigenvalues that are perfect squares
-- Upstream: formal-conjectures statements/mo-473845.lean:0 (declaration OMA.S_mo_473845.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
The spectral multiplier `symbol d` is injective on `[0, ∞)`, so the point spectrum of the
multiplication operator by `symbol d ∘ s` is the image of the point spectrum of `s`
(an eigenvector of one is an eigenvector of the other, supported where `s` is constant).
On the sphere, `symbol d (k (k + d - 1)) = k ^ 2` because
`k (k + d - 1) + ((d - 1) / 2) ^ 2 = (k + (d - 1) / 2) ^ 2`.
-/

namespace OMA.MO473845

open MeasureTheory OMA.S_mo_473845

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace X] {μ : Measure X}

theorem key (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 μ) (g : X → ℝ) (t : ℝ) (u : H) :
    graph U g u (t • u) ↔ ∀ᵐ x ∂μ, t * (U u) x = g x * (U u) x := by
  unfold graph
  have h1 : U (t • u) = t • U u := map_smul U t u
  rw [h1]
  have h2 := Lp.coeFn_smul t (U u)
  constructor
  · intro h
    filter_upwards [h, h2] with x hx h2x
    rw [← hx, h2x, Pi.smul_apply, smul_eq_mul]
  · intro h
    filter_upwards [h, h2] with x hx h2x
    rw [h2x, Pi.smul_apply, smul_eq_mul, hx]

theorem not_ae_zero (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 μ) {u : H} (hu : u ≠ 0) :
    ¬ ((U u : X → ℝ) =ᵐ[μ] 0) := by
  intro h
  apply hu
  apply U.injective
  rw [map_zero]
  exact (Lp.eq_zero_iff_ae_eq_zero).mpr h

theorem symbol_inj (d : ℕ) (hd : 1 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : symbol d a = symbol d b) : a = b := by
  unfold symbol at h
  set c : ℝ := ((d : ℝ) - 1) / 2 with hc_def
  have hc : 0 ≤ c := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    rw [hc_def]; linarith
  have hca : c ≤ Real.sqrt (a + c ^ 2) := by
    calc c = Real.sqrt (c ^ 2) := (Real.sqrt_sq hc).symm
      _ ≤ Real.sqrt (a + c ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hcb : c ≤ Real.sqrt (b + c ^ 2) := by
    calc c = Real.sqrt (c ^ 2) := (Real.sqrt_sq hc).symm
      _ ≤ Real.sqrt (b + c ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hpq : Real.sqrt (a + c ^ 2) = Real.sqrt (b + c ^ 2) := by
    rcases lt_trichotomy (Real.sqrt (a + c ^ 2)) (Real.sqrt (b + c ^ 2)) with hlt | heq | hgt
    · nlinarith
    · exact heq
    · nlinarith
  have := (Real.sqrt_inj (by positivity) (by positivity)).mp hpq
  linarith

theorem symbol_k (d : ℕ) (hd : 1 ≤ d) (k : ℕ) :
    symbol d ((k : ℝ) * ((k : ℝ) + d - 1)) = (k : ℝ) ^ 2 := by
  unfold symbol
  have hc : (0 : ℝ) ≤ ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have e : (k : ℝ) * ((k : ℝ) + d - 1) + (((d : ℝ) - 1) / 2) ^ 2
      = ((k : ℝ) + ((d : ℝ) - 1) / 2) ^ 2 := by ring
  rw [e, Real.sqrt_sq (by positivity)]
  ring

end OMA.MO473845

open MeasureTheory OMA.S_mo_473845 OMA.MO473845 in
theorem OMA.solution : type_of% @OMA.S_mo_473845.main := by
  intro H X _ _ _ μ d hd U s _ hs
  have E : eigenvalues (graph U (symbol d ∘ s)) = symbol d '' eigenvalues (graph U s) := by
    ext l
    constructor
    · rintro ⟨u, hu, hg⟩
      rw [key] at hg
      have hne := not_ae_zero U hu
      obtain ⟨x0, hx0, hgx0, hsx0⟩ : ∃ x, (U u) x ≠ 0 ∧
          l * (U u) x = (symbol d ∘ s) x * (U u) x ∧ 0 ≤ s x := by
        by_contra hcon
        push_neg at hcon
        apply hne
        filter_upwards [hg, hs] with x h1 h2
        by_contra h3
        exact (not_lt.mpr h2) (hcon x h3 h1)
      have hl : l = symbol d (s x0) := mul_right_cancel₀ hx0 hgx0
      refine ⟨s x0, ⟨u, hu, ?_⟩, hl.symm⟩
      rw [key]
      filter_upwards [hg, hs] with x h1 h2
      by_cases hf : (U u) x = 0
      · simp [hf]
      · have h3 : symbol d (s x) = symbol d (s x0) := by
          rw [← hl]; exact (mul_right_cancel₀ hf h1).symm
        rw [symbol_inj d hd h2 hsx0 h3]
    · rintro ⟨t, ⟨u, hu, hg⟩, rfl⟩
      refine ⟨u, hu, ?_⟩
      rw [key] at hg ⊢
      filter_upwards [hg] with x h
      by_cases hf : (U u) x = 0
      · simp [hf]
      · have h3 := mul_right_cancel₀ hf h
        simp only [Function.comp_apply, ← h3]
  refine ⟨E, fun h => ?_⟩
  rw [E, h, ← Set.range_comp]
  congr 1
  funext k
  exact symbol_k d hd k
