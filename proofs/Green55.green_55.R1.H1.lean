import OMAReductions.R_Green55_green_55_R1
import Mathlib

/-! From the threshold `1/k` version to the `δ` version: take `k = ⌈1/δ⌉`, and turn the matrix
`M` into the bilinear form `B x y = ∑ i, ∑ j, x i * M i j * y j`. -/

namespace G55

open scoped BigOperators Classical

/-- The bilinear form of a matrix. -/
noncomputable def bil (p n : ℕ) (M : Fin n → Fin n → ZMod p) :
    (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
  LinearMap.mk₂ (ZMod p) (fun x y => ∑ i : Fin n, ∑ j : Fin n, x i * M i j * y j)
    (fun x x' y => by
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c x y => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
    (fun x y y' => by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c x y => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)

lemma bil_apply (p n : ℕ) (M : Fin n → Fin n → ZMod p) (x y : Fin n → ZMod p) :
    bil p n M x y = ∑ i : Fin n, ∑ j : Fin n, x i * M i j * y j := rfl

end G55

theorem OMA.solution : OMA.R_Green55_green_55_R1.H1 := by
  intro h p _ hp
  have hk : ∀ δ : ℝ, 0 < δ → 1 ≤ ⌈1 / δ⌉₊ := fun δ hδ =>
    Nat.one_le_iff_ne_zero.mpr (by
      rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)
  let c : ℝ → ℝ := fun δ =>
    if hδ : 0 < δ then Classical.choose (h p hp ⌈1 / δ⌉₊ (hk δ hδ)) else 1
  refine ⟨c, fun δ hδ => ?_, ?_⟩
  · simp only [c, dif_pos hδ]
    exact (Classical.choose_spec (h p hp ⌈1 / δ⌉₊ (hk δ hδ))).1
  · intro δ hδ n hn f hf _ hbound
    have hspec := (Classical.choose_spec (h p hp ⌈1 / δ⌉₊ (hk δ hδ))).2
    have hthr : 1 / ((⌈1 / δ⌉₊ : ℕ) : ℝ) ≤ δ := by
      have hc : 1 / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil _
      have hpos : (0 : ℝ) < (⌈1 / δ⌉₊ : ℝ) := by
        exact_mod_cast (hk δ hδ)
      rw [div_le_iff₀ hpos]
      rw [div_le_iff₀ hδ] at hc
      linarith
    obtain ⟨a, b, g, M, ha, hb, hg, hcor⟩ := hspec n hn f hf (le_trans hthr hbound)
    refine ⟨a, b, g, G55.bil p n M, ha, hb, hg, ?_⟩
    simp only [c, dif_pos hδ, G55.bil_apply]
    exact hcor
