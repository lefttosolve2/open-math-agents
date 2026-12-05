import OMAStatements.S_mo_476434

open OMA.S_mo_476434
open scoped NNReal

private theorem bound_along_segment {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set X} (hs : Convex ℝ s) {f : X → ℝ} {δ K : ℝ} (hδ : 0 < δ) (hK : 0 < K)
    (h : scaleBound s f δ (K * δ)) {x y : X} (hx : x ∈ s) (hy : y ∈ s)
    (hd : δ ≤ dist x y) : dist (f x) (f y) ≤ (2 * K) * dist x y := by
  let D := dist x y
  let N := ⌈D / δ⌉₊
  have hD : 0 < D := hδ.trans_le hd
  have hN : 0 < (N : ℝ) := (div_pos hD hδ).trans_le (Nat.le_ceil _)
  have hlarge : D / δ ≤ (N : ℝ) := Nat.le_ceil _
  have hsmall : (N : ℝ) ≤ 2 * (D / δ) := by
    have h₁ : 1 ≤ D / δ := (le_div_iff₀ hδ).mpr (by simpa using hd)
    have h₂ := Nat.ceil_lt_add_one (div_nonneg hD.le hδ.le)
    change (N : ℝ) < D / δ + 1 at h₂
    linarith
  let z (i : ℕ) := AffineMap.lineMap x y ((i : ℝ) / N)
  have hz (i : ℕ) (hi : i ≤ N) : z i ∈ s :=
    hs.lineMap_mem hx hy ⟨by positivity, (div_le_one hN).mpr (by exact_mod_cast hi)⟩
  have hstep (i : ℕ) : dist (z i) (z (i + 1)) = D / N := by
    rw [dist_comm]
    simp only [z, AffineMap.lineMap_apply_module', dist_eq_norm, add_sub_add_right_eq_sub,
      ← sub_smul, Nat.cast_add, Nat.cast_one]
    rw [show ((i : ℝ) + 1) / N - (i : ℝ) / N = 1 / N by ring,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / (N : ℝ)),
      ← dist_eq_norm, dist_comm y x]
    ring
  have hδstep : D / N ≤ δ := by
    apply (div_le_iff₀ hN).mpr
    simpa [mul_comm] using (div_le_iff₀ hδ).mp hlarge
  have hsum := dist_le_range_sum_of_dist_le (f := fun i => f (z i)) N
    (d := fun _ => K * δ)
    (fun {i} hi => h (z i) (hz i hi.le) (z (i + 1)) (hz (i + 1) hi) (by
      rw [hstep]; exact hδstep))
  have hz0 : z 0 = x := by simp [z]
  have hzN : z N = y := by simp [z, hN.ne']
  simp only [hz0, hzN, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hK.le hδ.le)
  have hcalc : (2 * (D / δ)) * (K * δ) = (2 * K) * D := by field_simp
  exact hsum.trans (hcalc ▸ hmul)

theorem OMA.solution : type_of% @OMA.S_mo_476434.main := by
  intro X _ _ s f hs
  constructor
  · constructor
    · intro h x hx y hy
      by_contra hxy
      have hdist : 0 < dist (f x) (f y) := dist_pos.mpr hxy
      have hD : 0 < dist x y := dist_pos.mpr (fun e => hxy (congrArg f e))
      let K := dist (f x) (f y) / (4 * dist x y)
      have hK : 0 < K := by dsimp [K]; positivity
      obtain ⟨ε, hε, hb⟩ := h K hK
      let δ := min (ε / 2) (dist x y)
      have hδ : 0 < δ := lt_min (half_pos hε) hD
      have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
      have hc := bound_along_segment hs hδ hK (hb δ hδ hδε) hx hy (min_le_right _ _)
      have he : (2 * K) * dist x y = dist (f x) (f y) / 2 := by
        dsimp [K]
        field_simp
        <;> ring
      linarith [hc, he]
    · intro h K hK
      refine ⟨1, one_pos, ?_⟩
      intro δ hδ _ x hx y hy _
      rw [h x hx y hy, dist_self]
      positivity
  · constructor
    · intro h ⟨K, hK⟩
      obtain ⟨ε, hε, hb⟩ := h ((K : ℝ) + 1) (by positivity)
      apply hb (ε / 2) (half_pos hε) (half_lt_self hε)
      intro x hx y hy hxy
      exact (hK.dist_le_mul x hx y hy).trans (by calc
        (K : ℝ) * dist x y ≤ (K : ℝ) * (ε / 2) := mul_le_mul_of_nonneg_left hxy K.2
        _ ≤ ((K : ℝ) + 1) * (ε / 2) := by nlinarith)
    · intro h K hK
      let C : ℝ≥0 := ⟨2 * K, by positivity⟩
      have hn : ¬ LipschitzOnWith C f s := fun hC => h ⟨C, hC⟩
      rw [lipschitzOnWith_iff_dist_le_mul] at hn
      push Not at hn
      obtain ⟨x, hx, y, hy, hxy⟩ := hn
      have hD : 0 < dist x y := by
        by_contra! hh
        have he := dist_eq_zero.mp (le_antisymm hh dist_nonneg)
        subst y
        simp at hxy
      exact ⟨dist x y, hD, fun δ hδ hlt hb =>
        (not_lt_of_ge (bound_along_segment hs hδ hK hb hx hy hlt.le)) hxy⟩
