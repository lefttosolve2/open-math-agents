import OMAStatements.S_mo_476434

open scoped NNReal

namespace OMA.X_mo_476434

open OMA.S_mo_476434

theorem chain {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X} {f : X → ℝ}
    (hs : Convex ℝ s) {δ B : ℝ} (h : scaleBound s f δ B) {x y : X} (hx : x ∈ s) (hy : y ∈ s)
    (N : ℕ) (hN : 0 < N) (hd : dist x y ≤ N * δ) : dist (f x) (f y) ≤ N * B := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let p : ℕ → X := fun i ↦ x + ((i : ℝ) / N) • (y - x)
  have hp0 : p 0 = x := by simp [p]
  have hpN : p N = y := by simp [p, hN'.ne']
  have hmem : ∀ i ≤ N, p i ∈ s := by
    intro i hi
    refine hs.add_smul_sub_mem hx hy ⟨by positivity, ?_⟩
    rw [div_le_one hN']
    exact_mod_cast hi
  have hstep : ∀ i, dist (p i) (p (i + 1)) ≤ δ := by
    intro i
    have e : p i - p (i + 1) = (-(1 / (N : ℝ))) • (y - x) := by
      simp only [p, add_sub_add_left_eq_sub, ← sub_smul]
      congr 1
      push_cast
      field_simp
      ring
    rw [dist_eq_norm, e, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity),
      ← dist_eq_norm, dist_comm]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hN']
    linarith
  calc dist (f x) (f y) = dist (f (p 0)) (f (p N)) := by rw [hp0, hpN]
    _ ≤ ∑ i ∈ Finset.range N, dist (f (p i)) (f (p (i + 1))) :=
        dist_le_range_sum_dist (fun i ↦ f (p i)) N
    _ ≤ ∑ i ∈ Finset.range N, B := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi' := Finset.mem_range.1 hi
        exact h _ (hmem i hi'.le) _ (hmem (i + 1) hi') (hstep i)
    _ = N * B := by simp

theorem chain' {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X} {f : X → ℝ}
    (hs : Convex ℝ s) {δ K : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K) (h : scaleBound s f δ (K * δ))
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) : dist (f x) (f y) ≤ K * (dist x y + 2 * δ) := by
  set N := ⌈dist x y / δ⌉₊ + 1
  have hN : 0 < N := Nat.succ_pos _
  have h1 : dist x y / δ ≤ ⌈dist x y / δ⌉₊ := Nat.le_ceil _
  have h2 : (⌈dist x y / δ⌉₊ : ℝ) < dist x y / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hNd : dist x y ≤ N * δ := by
    have : dist x y ≤ (⌈dist x y / δ⌉₊ : ℝ) * δ := by rwa [← div_le_iff₀ hδ]
    simp only [N]; push_cast; nlinarith
  have := chain hs h hx hy N hN hNd
  have hN2 : (N : ℝ) * δ ≤ dist x y + 2 * δ := by
    simp only [N]; push_cast
    have : (⌈dist x y / δ⌉₊ : ℝ) * δ < dist x y + δ := by
      have := mul_lt_mul_of_pos_right h2 hδ
      rwa [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul] at this
    nlinarith
  calc dist (f x) (f y) ≤ N * (K * δ) := this
    _ = K * (N * δ) := by ring
    _ ≤ K * (dist x y + 2 * δ) := mul_le_mul_of_nonneg_left hN2 hK

theorem X_main :
    ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (s : Set X) (f : X → ℝ),
      Convex ℝ s →
      ((∀ K > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ δ, 0 < δ → δ < ε →
          scaleBound s f δ (K * δ)) ↔ ∀ x ∈ s, ∀ y ∈ s, f x = f y) ∧
      ((∀ K > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ δ, 0 < δ → δ < ε →
          ¬ scaleBound s f δ (K * δ)) ↔ ¬ ∃ K : ℝ≥0, LipschitzOnWith K f s) := by
  intro X _ _ s f hs
  constructor
  · constructor
    · intro h x hx y hy
      have hle : ∀ K > (0 : ℝ), dist (f x) (f y) ≤ K * (3 * dist x y) := by
        intro K hK
        obtain ⟨ε, hε, hδ⟩ := h K hK
        rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist x y) with hxy | hxy
        · rw [← hxy, dist_eq_zero.1 hxy.symm]; simp
        · set δ := min (ε / 2) (dist x y) with hδdef
          have hδ0 : 0 < δ := lt_min (half_pos hε) hxy
          have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
          have := chain' hs hδ0 hK.le (hδ _ hδ0 hδε) hx hy
          have hδd : δ ≤ dist x y := min_le_right _ _
          calc dist (f x) (f y) ≤ K * (dist x y + 2 * δ) := this
            _ ≤ K * (3 * dist x y) := mul_le_mul_of_nonneg_left (by linarith) hK.le
      have h0 : dist (f x) (f y) ≤ 0 := by
        by_contra hc
        push_neg at hc
        rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist x y) with hxy | hxy
        · rw [dist_eq_zero.1 hxy.symm, dist_self] at hc; exact lt_irrefl _ hc
        · have hK : 0 < dist (f x) (f y) / (6 * dist x y) := by positivity
          have := hle _ hK
          rw [div_mul_eq_mul_div] at this
          have e : dist (f x) (f y) * (3 * dist x y) / (6 * dist x y) = dist (f x) (f y) / 2 := by
            field_simp; ring
          rw [e] at this
          linarith
      exact dist_le_zero.1 h0
    · intro h K hK
      refine ⟨1, one_pos, fun δ hδ _ x hx y hy _ ↦ ?_⟩
      rw [h x hx y hy, dist_self]
      positivity
  · constructor
    · rintro h ⟨K₀, hK₀⟩
      obtain ⟨ε, hε, hδ⟩ := h ((K₀ : ℝ) + 1) (by positivity)
      apply hδ (ε / 2) (half_pos hε) (half_lt_self hε)
      intro x hx y hy hxy
      calc dist (f x) (f y) ≤ K₀ * dist x y := hK₀.dist_le_mul x hx y hy
        _ ≤ K₀ * (ε / 2) := mul_le_mul_of_nonneg_left hxy K₀.2
        _ ≤ ((K₀ : ℝ) + 1) * (ε / 2) := by nlinarith
    · intro hnot
      by_contra h
      push Not at h
      obtain ⟨K, hK, hK'⟩ := h
      apply hnot
      refine ⟨⟨K, hK.le⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
      show dist (f x) (f y) ≤ K * dist x y
      refine le_of_forall_pos_lt_add fun e he ↦ ?_
      obtain ⟨δ, hδ0, hδε, hsb⟩ := hK' (e / (2 * K + 1) / 2) (by positivity)
      have := chain' hs hδ0 hK.le hsb hx hy
      have h3 : K * (2 * δ) < e := by
        have h4 : 2 * δ < e / (2 * K + 1) := by linarith
        calc K * (2 * δ) ≤ (2 * K + 1) * (2 * δ) := by nlinarith
          _ < (2 * K + 1) * (e / (2 * K + 1)) := mul_lt_mul_of_pos_left h4 (by positivity)
          _ = e := by field_simp
      nlinarith

end OMA.X_mo_476434

theorem OMA.solution : type_of% @OMA.S_mo_476434.main := OMA.X_mo_476434.X_main
