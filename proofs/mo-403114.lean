import OMAStatements.S_mo_403114
import Mathlib

open Filter Topology
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_403114.main) := by
  intro h
  obtain ⟨p, q, a, b, c, d, -, -, hc, hd, hne, hev⟩ :=
    h (fun z : ℝ × ℝ => expNegInvGlue (z.2 - z.1))
      (expNegInvGlue.contDiff.comp (contDiff_snd.sub contDiff_fst))
  -- the denominator is continuous, hence nonzero near the origin
  have hcont : Continuous (fun z : ℝ × ℝ => ∑ i, c i z.1 * d i z.2) := by
    refine continuous_finset_sum _ fun i _ => ?_
    exact ((hc i).continuous.comp continuous_fst).mul ((hd i).continuous.comp continuous_snd)
  have hne' : ∀ᶠ z in 𝓝 ((0, 0) : ℝ × ℝ), (∑ i, c i z.1 * d i z.2) ≠ 0 :=
    hcont.continuousAt.eventually_ne hne
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hev.and hne')
  -- grid points
  set δ : ℝ := ε / (p + 1) with hδdef
  have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hp1
  have hδε : δ * ((p : ℝ) + 1) = ε := by rw [hδdef]; field_simp
  let x : Fin (p + 1) → ℝ := fun j => (j : ℝ) * δ
  let y : Fin (p + 1) → ℝ := fun k => (k : ℝ) * δ + δ / 2
  have hin : ∀ j k : Fin (p + 1), dist ((x j, y k) : ℝ × ℝ) (0, 0) < ε := by
    intro j k
    have hj : ((j : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.lt_succ_iff.1 j.2
    have hk : ((k : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.lt_succ_iff.1 k.2
    have hj0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
    have hk0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [Prod.dist_eq]
    simp only [Real.dist_eq, sub_zero, x, y]
    rw [max_lt_iff, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    constructor <;> nlinarith
  -- the matrix of values of the numerator
  let P : Matrix (Fin (p + 1)) (Fin p) ℝ := Matrix.of fun j i => a i (x j)
  let Q : Matrix (Fin p) (Fin (p + 1)) ℝ := Matrix.of fun i k => b i (y k)
  have hM : ∀ j k, (P * Q) j k =
      expNegInvGlue (y k - x j) * ∑ i, c i (x j) * d i (y k) := by
    intro j k
    rw [Matrix.mul_apply]
    exact ((hball (hin j k)).1).symm
  have htri : (P * Q).BlockTriangular id := by
    intro j k hkj
    rw [hM, expNegInvGlue.zero_of_nonpos, zero_mul]
    have hkj' : ((k : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.1 hkj)
    simp only [x, y]
    nlinarith
  have hdet : (P * Q).det ≠ 0 := by
    rw [Matrix.det_of_upperTriangular htri, Finset.prod_ne_zero_iff]
    intro j _
    rw [hM]
    refine mul_ne_zero (expNegInvGlue.pos_of_pos ?_).ne' (hball (hin j j)).2
    simp only [x, y]
    linarith
  have hrank : (P * Q).rank = p + 1 := by
    have := Matrix.rank_of_isUnit (P * Q)
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet))
    simpa using this
  have hle : (P * Q).rank ≤ p := by
    have h1 := Matrix.rank_mul_le_left P Q
    have h2 := Matrix.rank_le_card_width P
    simp only [Fintype.card_fin] at h2
    exact h1.trans h2
  omega
