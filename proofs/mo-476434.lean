import OMAStatements.S_mo_476434

namespace OMA.P_mo_476434

open OMA.S_mo_476434
open scoped NNReal

theorem solution : ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (s : Set X) (f : X → ℝ),
      Convex ℝ s →
      ((∀ K > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ δ, 0 < δ → δ < ε →
          scaleBound s f δ (K * δ)) ↔ ∀ x ∈ s, ∀ y ∈ s, f x = f y) ∧
      ((∀ K > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ δ, 0 < δ → δ < ε →
          ¬ scaleBound s f δ (K * δ)) ↔ ¬ ∃ K : ℝ≥0, LipschitzOnWith K f s) := by
  intro X _ _ s f hs
  have hsubdiv : ∀ (K δ : ℝ), 0 < K → 0 < δ → scaleBound s f δ (K * δ) →
      ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ K * dist x y + K * δ := by
    intro K δ hK hδ hsb x hx y hy
    by_cases hxy : dist x y = 0
    · have h1 : dist (f x) (f y) ≤ K * δ := hsb x hx y hy (by linarith)
      rw [hxy, mul_zero, zero_add]
      exact h1
    · have hdpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
      set m : ℕ := Nat.ceil (dist x y / δ)
      have hmpos : 0 < m := Nat.ceil_pos.mpr (div_pos hdpos hδ)
      have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hmpos
      have hm_ge : dist x y / δ ≤ (m : ℝ) := Nat.le_ceil _
      have hm_lt : (m : ℝ) < dist x y / δ + 1 := Nat.ceil_lt_add_one (le_of_lt (div_pos hdpos hδ))
      let p : ℕ → X := fun j => (1 - (j : ℝ) / (m : ℝ)) • x + ((j : ℝ) / (m : ℝ)) • y
      have hp_mem : ∀ j ≤ m, p j ∈ s := by
        intro j hj
        have hj0 : (0 : ℝ) ≤ (j : ℝ) / (m : ℝ) := by positivity
        have hj1 : (j : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_real_pos).mpr (by exact_mod_cast hj)
        exact hs hx hy (by linarith) hj0 (by ring)
      have hp_step : ∀ j < m, dist (p j) (p (j + 1)) ≤ δ := by
        intro j _
        have hdiff : p j - p (j + 1) = (1 / (m : ℝ)) • (x - y) := by
          dsimp only [p]
          push_cast
          rw [smul_sub, sub_smul, sub_smul]
          module
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
        rw [one_div_mul_eq_div, div_le_iff₀ hm_real_pos]
        exact (div_le_iff₀ hδ).mp hm_ge |>.trans (by linarith)
      have htele : ∀ k ≤ m, dist (f (p 0)) (f (p k)) ≤ (k : ℝ) * (K * δ) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          have hstep : dist (f (p k)) (f (p (k + 1))) ≤ K * δ :=
            hsb (p k) (hp_mem k (by omega)) (p (k + 1)) (hp_mem (k + 1) hk) (hp_step k (by omega))
          have htri := dist_triangle (f (p 0)) (f (p k)) (f (p (k + 1)))
          have ih' := ih (by omega)
          push_cast
          linarith
      have h0 : p 0 = x := by simp [p]
      have hm_eq : p m = y := by
        simp [p, div_self (ne_of_gt hm_real_pos)]
      have hbound := htele m le_rfl
      rw [h0, hm_eq] at hbound
      have hmK : (m : ℝ) * (K * δ) ≤ K * dist x y + K * δ := by
        have : (m : ℝ) * δ < dist x y + δ := by
          have := mul_lt_mul_of_pos_right hm_lt hδ
          rwa [add_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hδ)] at this
        nlinarith
      linarith
  constructor
  · constructor
    · intro h x hx y hy
      by_contra hne
      have hd : 0 < dist (f x) (f y) := dist_pos.mpr hne
      have hle_all : ∀ K > (0 : ℝ), dist (f x) (f y) ≤ K * (dist x y + 1) := by
        intro K hK
        obtain ⟨ε, hε, hεb⟩ := h K hK
        set δ := min (ε / 2) 1
        have hδ0 : 0 < δ := lt_min (half_pos hε) zero_lt_one
        have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
        have hδ1 : δ ≤ 1 := min_le_right _ _
        have h1 := hsubdiv K δ hK hδ0 (hεb δ hδ0 hδε) x hx y hy
        nlinarith
      have hden : 0 < dist x y + 1 := by linarith [dist_nonneg (x := x) (y := y)]
      have hK := hle_all (dist (f x) (f y) / (2 * (dist x y + 1))) (by positivity)
      have hsimp : dist (f x) (f y) / (2 * (dist x y + 1)) * (dist x y + 1) =
          dist (f x) (f y) / 2 := by
        field_simp [ne_of_gt hden]
      linarith
    · intro hconst K hK
      refine ⟨1, zero_lt_one, fun δ hδ _ x hx y hy _ => ?_⟩
      rw [hconst x hx y hy, dist_self]
      positivity
  · constructor
    · intro h ⟨K, hK⟩
      obtain ⟨ε, hε, hεb⟩ := h ((K : ℝ) + 1) (by positivity)
      have hδ0 : 0 < ε / 2 := half_pos hε
      have hδε : ε / 2 < ε := half_lt_self hε
      apply hεb (ε / 2) hδ0 hδε
      intro x hx y hy hxy
      have h1 := lipschitzOnWith_iff_dist_le_mul.mp hK x hx y hy
      nlinarith
    · intro hnot
      by_contra h
      push Not at h
      obtain ⟨K, hK, hεall⟩ := h
      apply hnot
      refine ⟨Real.toNNReal K, ?_⟩
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro x hx y hy
      rw [Real.coe_toNNReal K (le_of_lt hK)]
      by_contra hgt
      push Not at hgt
      set η := dist (f x) (f y) - K * dist x y
      have hη : 0 < η := sub_pos.mpr hgt
      obtain ⟨δ, hδ0, hδε, hsb⟩ := hεall (η / K) (div_pos hη hK)
      have h1 := hsubdiv K δ hK hδ0 hsb x hx y hy
      have hKδ : K * δ < η := (lt_div_iff₀' hK).mp hδε
      linarith

end OMA.P_mo_476434

theorem OMA.solution : type_of% @OMA.S_mo_476434.main := OMA.P_mo_476434.solution
