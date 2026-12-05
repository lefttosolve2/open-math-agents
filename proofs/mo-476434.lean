import OMAStatements.S_mo_476434
open OMA.S_mo_476434
open scoped NNReal
namespace OMAAux_S_mo_476434
open scoped NNReal
theorem main_aux :
    ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (s : Set X) (f : X → ℝ),
      Convex ℝ s →
      ((∀ K > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ δ, 0 < δ → δ < ε →
          scaleBound s f δ (K * δ)) ↔ ∀ x ∈ s, ∀ y ∈ s, f x = f y) ∧
      ((∀ K > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ δ, 0 < δ → δ < ε →
          ¬ scaleBound s f δ (K * δ)) ↔ ¬ ∃ K : ℝ≥0, LipschitzOnWith K f s)  := by
  intro X _ _ s f hs
  have chain : ∀ x ∈ s, ∀ y ∈ s, ∀ (N : ℕ), 0 < N → ∀ (δ B : ℝ), dist x y / N ≤ δ →
      OMA.S_mo_476434.scaleBound s f δ B → dist (f x) (f y) ≤ N * B := by
    intro x hx y hy N hN δ B hd hsb
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    let z : ℕ → X := fun i => AffineMap.lineMap x y ((i : ℝ) / N)
    have hz : ∀ i ≤ N, z i ∈ s := by
      intro i hi
      refine hs.lineMap_mem hx hy ⟨by positivity, ?_⟩
      exact (div_le_one (by exact_mod_cast hN)).2 (by exact_mod_cast hi)
    have hstep : ∀ i : ℕ, dist (z i) (z (i + 1)) = dist x y / N := by
      intro i
      rw [dist_lineMap_lineMap, Real.dist_eq]
      have : (i : ℝ) / N - ((i + 1 : ℕ) : ℝ) / N = -(1 / N) := by
        push_cast
        ring
      rw [this, abs_neg, abs_of_nonneg (by positivity)]
      ring
    have h := dist_le_range_sum_dist (fun i => f (z i)) N
    have h0 : z 0 = x := by simp [z]
    have h1 : z N = y := by simp [z, div_self hN']
    simp only [h0, h1] at h
    refine h.trans ?_
    have := Finset.sum_le_card_nsmul (Finset.range N) (fun i => dist (f (z i)) (f (z (i + 1)))) B
      (fun i hi => by
        have hi' : i < N := Finset.mem_range.1 hi
        exact hsb _ (hz i hi'.le) _ (hz (i + 1) hi') (by rw [hstep]; exact hd))
    simpa using this
  refine ⟨⟨fun h x hx y hy => ?_, fun h K hK => ?_⟩, ⟨fun h => ?_, fun h K hK => ?_⟩⟩
  · refine dist_le_zero.1 (le_of_forall_pos_le_add fun η hη => ?_)
    rw [zero_add]
    set d := dist x y with hd
    have hd0 : 0 ≤ d := dist_nonneg
    set K := η / (d + 1) with hKdef
    have hK : 0 < K := div_pos hη (by linarith)
    obtain ⟨ε, hε, hh⟩ := h K hK
    rcases hd0.eq_or_lt with h0 | h0
    · have : x = y := dist_eq_zero.1 (hd ▸ h0.symm)
      rw [this, dist_self]
      exact hη.le
    · obtain ⟨N, hN⟩ := exists_nat_gt (d / ε)
      have hN0 : (0 : ℝ) < N := lt_trans (div_pos h0 hε) hN
      have hδ : d / N < ε := by
        rw [div_lt_iff₀ hN0]
        rw [div_lt_iff₀ hε] at hN
        linarith
      have := chain x hx y hy N (by exact_mod_cast hN0) (d / N) (K * (d / N)) le_rfl
        (hh _ (div_pos h0 hN0) hδ)
      have e : (N : ℝ) * (K * (d / N)) = K * d := by
        field_simp
      rw [e] at this
      refine this.trans ?_
      rw [hKdef, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
  · refine ⟨1, one_pos, fun δ hδ _ x hx y hy _ => ?_⟩
    rw [h x hx y hy, dist_self]
    positivity
  · rintro ⟨K, hK⟩
    obtain ⟨ε, hε, hh⟩ := h ((K : ℝ) + 1) (by positivity)
    refine hh (ε / 2) (by linarith) (by linarith) fun x hx y hy hxy => ?_
    refine (hK.dist_le_mul x hx y hy).trans ?_
    exact mul_le_mul (by linarith) hxy dist_nonneg (by positivity)
  · by_contra hcon
    refine h ⟨Real.toNNReal (2 * K), LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
    rw [Real.coe_toNNReal _ (by positivity)]
    set d := dist x y with hd
    have hd0 : 0 ≤ d := dist_nonneg
    rcases hd0.eq_or_lt with h0 | h0
    · have : x = y := dist_eq_zero.1 (hd ▸ h0.symm)
      rw [this, dist_self]
      positivity
    · have : ∃ δ, 0 < δ ∧ δ < d ∧ OMA.S_mo_476434.scaleBound s f δ (K * δ) := by
        by_contra hno
        exact hcon ⟨d, h0, fun δ h1 h2 h3 => hno ⟨δ, h1, h2, h3⟩⟩
      obtain ⟨δ, hδ0, hδd, hsb⟩ := this
      set N := ⌈d / δ⌉₊ with hNdef
      have hq : 1 < d / δ := by rwa [lt_div_iff₀ hδ0, one_mul]
      have hN1 : d / δ ≤ N := Nat.le_ceil _
      have hN2 : (N : ℝ) < d / δ + 1 := Nat.ceil_lt_add_one (by positivity)
      have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (lt_trans one_pos hq) hN1
      have hdN : d / N ≤ δ := by
        rw [div_le_iff₀ hN0]
        rw [div_le_iff₀ hδ0] at hN1
        linarith
      have := chain x hx y hy N (by exact_mod_cast hN0) δ (K * δ) hdN hsb
      refine this.trans ?_
      have h4 : (N : ℝ) * δ ≤ 2 * d := by
        have : (N : ℝ) * δ ≤ (d / δ + 1) * δ := mul_le_mul_of_nonneg_right hN2.le hδ0.le
        have e : (d / δ + 1) * δ = d + δ := by field_simp
        linarith
      calc (N : ℝ) * (K * δ) = K * (N * δ) := by ring
        _ ≤ K * (2 * d) := mul_le_mul_of_nonneg_left h4 hK.le
        _ = 2 * K * d := by ring
end OMAAux_S_mo_476434

theorem OMA.solution : type_of% @OMA.S_mo_476434.main := by exact @OMAAux_S_mo_476434.main_aux
