import OMAReductions.R_Mandelbrot_density_of_hyperbolicity_R1

open Mandelbrot Topology

private noncomputable def mandelIterDeriv (c : ℂ) : ℕ → ℂ → ℂ
  | 0, _ => 1
  | m + 1, z => 2 * ((fun w : ℂ => w ^ 2 + c)^[m] z) * mandelIterDeriv c m z

private lemma mandelIter_hasDerivAt (c : ℂ) :
    ∀ (m : ℕ) (z : ℂ), HasDerivAt (fun w : ℂ => (fun u : ℂ => u ^ 2 + c)^[m] w) (mandelIterDeriv c m z) z
  | 0, z => by simpa [mandelIterDeriv] using hasDerivAt_id' z
  | m + 1, z => by
    have ih := mandelIter_hasDerivAt c m z
    have houter : HasDerivAt (fun u : ℂ => u ^ 2 + c) (2 * ((fun u : ℂ => u ^ 2 + c)^[m] z))
        ((fun u : ℂ => u ^ 2 + c)^[m] z) := by
      simpa using ((hasDerivAt_pow 2 ((fun u : ℂ => u ^ 2 + c)^[m] z)).add_const c)
    have hcomp := houter.comp z ih
    have heq : (fun w : ℂ => ((fun u : ℂ => u ^ 2 + c)^[m] w) ^ 2 + c) =
        (fun w : ℂ => (fun u : ℂ => u ^ 2 + c)^[m + 1] w) := by
      ext w
      exact (Function.iterate_succ_apply' (fun u : ℂ => u ^ 2 + c) m w).symm
    change HasDerivAt (fun w : ℂ => ((fun u : ℂ => u ^ 2 + c)^[m] w) ^ 2 + c) _ z at hcomp
    rw [heq] at hcomp
    simpa [mandelIterDeriv] using hcomp

private lemma mandelIter_conj (c : ℂ) :
    ∀ (m : ℕ) (z : ℂ),
      (fun u : ℂ => u ^ 2 + starRingEnd ℂ c)^[m] (starRingEnd ℂ z) =
      starRingEnd ℂ ((fun u : ℂ => u ^ 2 + c)^[m] z)
  | 0, z => rfl
  | m + 1, z => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mandelIter_conj c m z]
    simp

private lemma mandelIterDeriv_conj (c : ℂ) :
    ∀ (m : ℕ) (z : ℂ),
      mandelIterDeriv (starRingEnd ℂ c) m (starRingEnd ℂ z) =
      starRingEnd ℂ (mandelIterDeriv c m z)
  | 0, _ => by simp [mandelIterDeriv]
  | m + 1, z => by
    simp only [mandelIterDeriv, mandelIter_conj, mandelIterDeriv_conj c m z, map_mul, map_ofNat]

private lemma isAttractingCycle_conj (c : ℂ) (m : ℕ) (z : ℂ)
    (h : IsAttractingCycle (fun w : ℂ => w ^ 2 + c) m z) :
    IsAttractingCycle (fun w : ℂ => w ^ 2 + starRingEnd ℂ c) m (starRingEnd ℂ z) := by
  obtain ⟨hm, hper, _, hnorm⟩ := h
  refine ⟨hm, ?_, ?_, ?_⟩
  · change (fun w : ℂ => w ^ 2 + starRingEnd ℂ c)^[m] (starRingEnd ℂ z) = starRingEnd ℂ z
    rw [mandelIter_conj]
    exact congrArg (starRingEnd ℂ) hper
  · exact (mandelIter_hasDerivAt (starRingEnd ℂ c) m (starRingEnd ℂ z)).differentiableAt
  · have hd1 : deriv (fun w : ℂ => w ^ 2 + c)^[m] z = mandelIterDeriv c m z :=
      (mandelIter_hasDerivAt c m z).deriv
    have hd2 : deriv (fun w : ℂ => w ^ 2 + starRingEnd ℂ c)^[m] (starRingEnd ℂ z) =
        mandelIterDeriv (starRingEnd ℂ c) m (starRingEnd ℂ z) :=
      (mandelIter_hasDerivAt (starRingEnd ℂ c) m (starRingEnd ℂ z)).deriv
    rw [hd2, mandelIterDeriv_conj, Complex.norm_conj, ← hd1]
    exact hnorm

private lemma mandelbrotSet_conj {c : ℂ} (hc : c ∈ mandelbrotSet) :
    starRingEnd ℂ c ∈ mandelbrotSet := by
  rw [Mandelbrot.mandelbrotSet_eq] at hc ⊢
  intro k
  have h0 : starRingEnd ℂ (0 : ℂ) = 0 := map_zero _
  have := mandelIter_conj c k 0
  rw [h0] at this
  rw [this, Complex.norm_conj]
  exact hc k

theorem OMA.solution : OMA.R_Mandelbrot_density_of_hyperbolicity_R1.H1 := by
  intro h c hc
  set S : Set ℂ := {c' | ∃ m z, IsAttractingCycle (fun z ↦ z ^ 2 + c') m z}
  have h_upper : ∀ c₀ : ℂ, c₀ ∈ mandelbrotSet → 0 ≤ c₀.im → c₀ ∈ closure S := by
    intro c₀ hc₀ him
    have hnorm : ‖c₀‖ ≤ 2 := by
      have h1 := (Mandelbrot.mandelbrotSet_eq ▸ hc₀) 1
      simpa using h1
    by_cases hcard : ∃ μ : ℂ, ‖μ‖ < 1 ∧ c₀ = μ / 2 - μ ^ 2 / 4
    · obtain ⟨μ, hμ, rfl⟩ := hcard
      refine subset_closure ⟨1, μ / 2, by decide, ?_, ?_, ?_⟩
      · change (μ / 2) ^ 2 + (μ / 2 - μ ^ 2 / 4) = μ / 2
        ring
      · exact (mandelIter_hasDerivAt (μ / 2 - μ ^ 2 / 4) 1 (μ / 2)).differentiableAt
      · rw [(mandelIter_hasDerivAt (μ / 2 - μ ^ 2 / 4) 1 (μ / 2)).deriv]
        have hd : mandelIterDeriv (μ / 2 - μ ^ 2 / 4) 1 (μ / 2) = μ := by
          simp [mandelIterDeriv]; ring
        rw [hd]
        exact hμ
    · push_neg at hcard
      by_cases hbulb : ‖c₀ + 1‖ < 1 / 4
      · obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (-4 * c₀ - 3) (by decide : 0 < 2)
        set z : ℂ := (-1 + w) / 2
        have hquad : z ^ 2 + z + c₀ + 1 = 0 := by
          dsimp only [z]
          linear_combination (1 / 4 : ℂ) * hw
        have hfz : z ^ 2 + c₀ = -z - 1 := by linear_combination hquad
        refine subset_closure ⟨2, z, by decide, ?_, ?_, ?_⟩
        · change (z ^ 2 + c₀) ^ 2 + c₀ = z
          rw [hfz]
          linear_combination hquad
        · exact (mandelIter_hasDerivAt c₀ 2 z).differentiableAt
        · rw [(mandelIter_hasDerivAt c₀ 2 z).deriv]
          have hd : mandelIterDeriv c₀ 2 z = 4 * (c₀ + 1) := by
            simp only [mandelIterDeriv, Function.iterate_one, Function.iterate_zero_apply]
            rw [hfz]
            linear_combination -4 * hquad
          rw [hd, norm_mul]
          have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
          rw [h4]
          linarith
      · rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨c', hdist, hcyc⟩ := h c₀ hc₀ him hnorm hcard hbulb ε hε
        exact ⟨c', hcyc, by rwa [dist_comm, Complex.dist_eq]⟩
  by_cases him : 0 ≤ c.im
  · exact h_upper c hc him
  · have him' : 0 ≤ (starRingEnd ℂ c).im := by simp; linarith
    have hcl := h_upper (starRingEnd ℂ c) (mandelbrotSet_conj hc) him'
    rw [Metric.mem_closure_iff] at hcl ⊢
    intro ε hε
    obtain ⟨c', ⟨m, z, hcyc⟩, hdist⟩ := hcl ε hε
    refine ⟨starRingEnd ℂ c', ⟨m, starRingEnd ℂ z, isAttractingCycle_conj c' m z hcyc⟩, ?_⟩
    rw [Complex.dist_eq] at hdist ⊢
    have hsub : c - starRingEnd ℂ c' = starRingEnd ℂ (starRingEnd ℂ c - c') := by simp
    rw [hsub, Complex.norm_conj]
    exact hdist
