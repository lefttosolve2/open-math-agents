import OMAStatements.S_mo_323390
import Mathlib.Topology.Order.IntermediateValue

private lemma circle_exp_ne_of_lt {t₁ t₂ : ℝ} (h1 : t₁ < t₂) (h2 : t₂ - t₁ < 2 * Real.pi) :
    Circle.exp t₁ ≠ Circle.exp t₂ := by
  intro heq
  have hc : Complex.exp (t₁ * Complex.I) = Complex.exp (t₂ * Complex.I) :=
    congrArg Subtype.val heq
  rw [Complex.exp_eq_exp_iff_exists_int] at hc
  rcases hc with ⟨n, hn⟩
  have him := congrArg Complex.im hn
  have hdiff : t₁ = t₂ + (n : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_im, Complex.add_im] using him
  have hpi : 0 < Real.pi := Real.pi_pos
  have hn_neg : (n : ℝ) < 0 := by nlinarith
  have hn_gt : (-1 : ℝ) < (n : ℝ) := by nlinarith
  have hn_lt0 : n < 0 := by exact_mod_cast hn_neg
  have hn_gt1 : (-1 : ℤ) < n := by exact_mod_cast hn_gt
  omega

theorem OMA.solution : type_of% @OMA.S_mo_323390.main := by
  intro M hM ⟨u, v, huv⟩
  -- WLOG M u < M v
  have hlt : ∃ a b : Circle, M a < M b := by
    rcases lt_or_gt_of_ne huv with h | h
    · exact ⟨u, v, h⟩
    · exact ⟨v, u, h⟩
  rcases hlt with ⟨a, b, hab⟩
  -- Lift a and b to angles θ₁ < θ₂ < θ₁ + 2π
  obtain ⟨θ₁, hθ₁⟩ := Circle.exp_surjective a
  obtain ⟨θ₂', hθ₂'⟩ := Circle.exp_surjective b
  -- Shift θ₂' by integer multiples of 2π into [θ₁, θ₁ + 2π)
  let k : ℤ := ⌊(θ₂' - θ₁) / (2 * Real.pi)⌋
  let θ₂ : ℝ := θ₂' - (k : ℝ) * (2 * Real.pi)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hθ₂_ge : θ₁ ≤ θ₂ := by
    dsimp only [θ₂, k]
    have hfl : (⌊(θ₂' - θ₁) / (2 * Real.pi)⌋ : ℝ) ≤ (θ₂' - θ₁) / (2 * Real.pi) :=
      Int.floor_le _
    have hmul := mul_le_mul_of_nonneg_right hfl (le_of_lt h2pi)
    rw [div_mul_cancel₀ _ (ne_of_gt h2pi)] at hmul
    linarith
  have hθ₂_lt : θ₂ < θ₁ + 2 * Real.pi := by
    dsimp only [θ₂, k]
    have hfl : (θ₂' - θ₁) / (2 * Real.pi) < (⌊(θ₂' - θ₁) / (2 * Real.pi)⌋ : ℝ) + 1 :=
      Int.lt_floor_add_one _
    have hmul := mul_lt_mul_of_pos_right hfl h2pi
    rw [div_mul_cancel₀ _ (ne_of_gt h2pi)] at hmul
    linarith
  have hθ₂_exp : Circle.exp θ₂ = b := by
    rw [← hθ₂']
    apply Subtype.ext
    change Complex.exp (θ₂ * Complex.I) = Complex.exp (θ₂' * Complex.I)
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-k, ?_⟩
    dsimp only [θ₂]
    push_cast
    ring
  have hθ₁_lt : θ₁ < θ₂ := by
    apply lt_of_le_of_ne hθ₂_ge
    intro heq
    have : a = b := by rw [← hθ₁, heq, hθ₂_exp]
    rw [this] at hab
    exact lt_irrefl _ hab
  let f : ℝ → ℝ := fun t => M (Circle.exp t)
  have hf_cont : Continuous f := hM.comp Circle.exp.continuous
  have hf1 : f θ₁ = M a := by dsimp only [f]; rw [hθ₁]
  have hf2 : f θ₂ = M b := by dsimp only [f]; rw [hθ₂_exp]
  have hf3 : f (θ₁ + 2 * Real.pi) = M a := by
    dsimp only [f]
    have hexp : Circle.exp (θ₁ + 2 * Real.pi) = Circle.exp θ₁ := by
      apply Subtype.ext
      change Complex.exp ((θ₁ + 2 * Real.pi : ℝ) * Complex.I) = Complex.exp (θ₁ * Complex.I)
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨1, by push_cast; ring⟩
    rw [hexp, hθ₁]
  -- Every y ∈ (M a, M b) is a double point of M
  have hsub : Set.Ioo (M a) (M b) ⊆ {p : ℝ | OMA.S_mo_323390.IsDoublePoint M p} := by
    intro y hy
    have hy1 : y ∈ Set.Icc (f θ₁) (f θ₂) := by rw [hf1, hf2]; exact ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ :=
      intermediate_value_Icc (le_of_lt hθ₁_lt) hf_cont.continuousOn hy1
    have hy2 : y ∈ Set.Icc (f (θ₁ + 2 * Real.pi)) (f θ₂) := by
      rw [hf3, hf2]; exact ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    obtain ⟨t₂, ht₂_mem, ht₂_eq⟩ :=
      intermediate_value_Icc' (le_of_lt hθ₂_lt) hf_cont.continuousOn hy2
    have ht₁_gt : θ₁ < t₁ := by
      apply lt_of_le_of_ne ht₁_mem.1
      intro h0
      rw [← h0, hf1] at ht₁_eq
      linarith [hy.1]
    have ht₁_lt : t₁ < θ₂ := by
      apply lt_of_le_of_ne ht₁_mem.2
      intro h0
      rw [h0, hf2] at ht₁_eq
      linarith [hy.2]
    have ht₂_gt : θ₂ < t₂ := by
      apply lt_of_le_of_ne ht₂_mem.1
      intro h0
      rw [← h0, hf2] at ht₂_eq
      linarith [hy.2]
    have ht₂_lt : t₂ < θ₁ + 2 * Real.pi := by
      apply lt_of_le_of_ne ht₂_mem.2
      intro h0
      rw [h0, hf3] at ht₂_eq
      linarith [hy.1]
    refine ⟨Circle.exp t₁, Circle.exp t₂, ?_, ht₁_eq, ht₂_eq⟩
    exact circle_exp_ne_of_lt (by linarith) (by linarith)
  have hioo_inf : (Set.Ioo (M a) (M b)).Infinite := by
    let g : ℕ → ℝ := fun n => M a + (M b - M a) / ((n : ℝ) + 2)
    have hginj : Function.Injective g := by
      intro m n hmn
      have h1 : (M b - M a) / ((m : ℝ) + 2) = (M b - M a) / ((n : ℝ) + 2) := by
        dsimp only [g] at hmn; linarith
      have hne : M b - M a ≠ 0 := by linarith
      have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h2 : (m : ℝ) + 2 = (n : ℝ) + 2 := by
        have hmne : (m : ℝ) + 2 ≠ 0 := ne_of_gt hm_pos
        have hnne : (n : ℝ) + 2 ≠ 0 := ne_of_gt hn_pos
        have h3 : (M b - M a) * ((n : ℝ) + 2) = (M b - M a) * ((m : ℝ) + 2) :=
          (div_eq_div_iff hmne hnne).mp h1
        have h4 := mul_left_cancel₀ hne h3
        linarith
      exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))
    have hgrange : Set.range g ⊆ Set.Ioo (M a) (M b) := by
      rintro _ ⟨n, rfl⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiff_pos : 0 < M b - M a := by linarith
      have hdiv_pos : 0 < (M b - M a) / ((n : ℝ) + 2) := div_pos hdiff_pos hn_pos
      have hdiv_lt : (M b - M a) / ((n : ℝ) + 2) < M b - M a := by
        rw [div_lt_iff₀ hn_pos]; nlinarith
      exact ⟨by dsimp only [g]; linarith, by dsimp only [g]; linarith⟩
    exact (Set.infinite_range_of_injective hginj).mono hgrange
  exact hioo_inf.mono hsub
