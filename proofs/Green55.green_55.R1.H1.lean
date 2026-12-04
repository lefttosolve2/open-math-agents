import OMAReductions.R_Green55_green_55_R1

-- Credit: @Oceanswave
/-! Reciprocal-scale `C(δ)` synthesis and matrix-to-bilinear-map bridge (`Green55.green_55.R1.H1`). -/

open scoped BigOperators Classical
open Complex

private def q1 {p n : ℕ} (M : Fin n → Fin n → ZMod p) :
    𝔽 p n →ₗ[ZMod p] 𝔽 p n →ₗ[ZMod p] ZMod p :=
  LinearMap.mk₂ (ZMod p)
    (fun x y => ∑ i : Fin n, ∑ j : Fin n, x i * M i j * y j)
    (fun x₁ x₂ y => by
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun r x y => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun x y₁ y₂ => by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun r x y => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring)

theorem OMA.solution : OMA.R_Green55_green_55_R1.H1 := by
  intro h2 p _ hp
  let z0 : ℕ → ℝ := fun k =>
    if hk : 1 ≤ k then Classical.choose (h2 p hp k hk) else 1
  let C : ℝ → ℝ := fun δ =>
    if _hδ : 0 < δ then z0 (max 1 ⌈1 / δ⌉₊) else 1
  refine ⟨C, ?_, ?_⟩
  · intro δ hδ
    have hk : 1 ≤ max 1 ⌈1 / δ⌉₊ := le_max_left _ _
    have z1 : C δ = Classical.choose (h2 p hp (max 1 ⌈1 / δ⌉₊) hk) := by
      dsimp only [C, z0]
      rw [dif_pos hδ, dif_pos hk]
    rw [z1]
    exact (Classical.choose_spec (h2 p hp (max 1 ⌈1 / δ⌉₊) hk)).1
  · intro δ hδ n hn f hf z10 z3
    set k : ℕ := max 1 ⌈1 / δ⌉₊ with hk_def
    have z5 : 1 ≤ k := le_max_left _ _
    have z6 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have z4 : 1 / (k : ℝ) ≤ δ := by
      have z7 : 1 / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil (1 / δ)
      have z9 : (⌈1 / δ⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right 1 ⌈1 / δ⌉₊
      have h1 : 1 / δ ≤ (k : ℝ) := z7.trans z9
      rw [div_le_iff₀ z6]
      rw [div_le_iff₀ hδ] at h1
      linarith
    have z2 : (1 / (p ^ n : ℝ)) *
        ∑ h : 𝔽 p n, Green55.boxNorm4 (multiplicativeDerivative (h, h) f) ≥ 1 / (k : ℝ) :=
      z4.trans z3
    have z8 := (Classical.choose_spec (h2 p hp k z5)).2 n hn f hf z2
    obtain ⟨a, b, g, M, ha, hb, hg, hcorr⟩ := z8
    have z1 : C δ = Classical.choose (h2 p hp k z5) := by
      dsimp only [C, z0]
      rw [dif_pos hδ, ← hk_def, dif_pos z5]
    rw [← z1] at hcorr
    refine ⟨a, b, g, q1 M, ha, hb, hg, hcorr⟩
